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

public import Papers.arxiv_2403_18956.ConstrainedVolume

/-!
# Sufficient Rank Condition for Zero Controllability Loss (Section 4.3 & Appendices A–B)

This module formalizes Section 4.3, Appendices A–B, and Remark 1 of Lauren Conger, Yiheng Lin,
Adam Wierman, and Eric Mazumdar, *Characterizing Controllability and Observability for Systems with
Locality, Communication, and Actuation Constraints* (`arXiv:2403.18956v1`):

1. **Particular and homogeneous SLS solution operators (`Z_p`, `Z_h`) and joint support matrix**:
   `slsParticularOperator` ($Z_p = Z_{AB0}^\dagger [I; 0]$), `slsHomogeneousOperator`
   ($Z_h = I - Z_{AB0}^\dagger Z_{AB0}$), `slsJointSupportMatrix` encoding
   $S_x \vec{\phi}_x = 0$ and $S_u \vec{\phi}_u = 0$, per-column projected constraint blocks
   `slsColHomConstraintMatrix` ($Z_h[R_i]$), column null-space projectors
   `slsColHomNullProj` ($H_i = I - Z_h[R_i]^\dagger Z_h[R_i]$), and horizontal concatenation
   `slsRankConditionMatrix` ($Z_h H = [Z_h H_1, \dots, Z_h H_{N_x}]$).
2. **Feasible state-input trajectory spaces $\mathcal{S}(x_0)$ and $\mathcal{T}(x_0)$
   (Lemmas 3–4)**: `unconstrainedTrajectorySet` ($\mathcal{S}(x_0)$) and `constrainedTrajectorySet`
   ($\mathcal{T}(x_0)$), subspace characterization `unconstrainedTrajectorySet_eq_affine_range` and
   dimension formula `dim_unconstrainedTrajectorySet`
   ($\dim \mathcal{S}(x_0) = \mathrm{rank}(Z_h)$ for $x_0 \ne 0$, Lemma 3), and constrained
   subspace characterization `constrainedTrajectorySet_eq_affine_range_and_dim` and dimension
   formula ($\dim \mathcal{T}(x_0) = \mathrm{rank}(Z_h X_0 (I - F^\dagger F))$, Lemma 4).
3. **Zero-loss optimality theorem and rank condition (Theorem 2 & Corollary 1)**:
   `constrainedTrajectorySet_eq_unconstrainedTrajectorySet_of_coord_ne_zero` and
   `ae_constrainedTrajectorySet_eq_unconstrainedTrajectorySet` (Theorem 2: feasibility and
   $\mathrm{rank}(Z_h) = \mathrm{rank}(Z_h H)$ imply $\mathcal{S}(x_0) =
   \mathcal{T}(x_0)$ for almost every $x_0$), equality of optimal constrained and unconstrained
   costs for any objective $f(\mathbf{x}, \mathbf{u})$
   (`sInf_cost_constrainedTrajectorySet_eq_unconstrained`), preservation of constrained
   controllability volume `constrainedControllability_eq_unconstrained_of_rank_eq`, and
   `constrainedControllability_sq_eq_classical_of_rank_eq` ($Y_c^2 = V_c$, Corollary 1).
4. **Tridiagonal quadratic objective separability (Remark 1)**: `sum_sq_mulVec_tridiagonal`.

## Main declarations

- `slsParticularOperator`, `slsParticularOperator_def`, `slsHomogeneousOperator`,
  `slsHomogeneousOperator_def`, `slsDynamicsMatrix_mul_slsParticularOperator`,
  `slsDynamicsMatrix_mul_slsHomogeneousOperator`, `slsDynamicsMatrix_mul_eq_iff_exists_hom`.
- `slsJointSupportMatrix`, `slsJointSupportMatrix_def`, `slsJointSupportMatrix_mulVec_eq_zero_iff`,
  `jointSupportRowCol`, `slsColHomConstraintMatrix`, `slsColHomNullProj`,
  `slsRankConditionMatrix`, `slsRankConditionMatrix_def`, `slsScaledRankConditionMatrix`.
- `unconstrainedTrajectorySet`, `unconstrainedTrajectorySet_def`, `constrainedTrajectorySet`,
  `constrainedTrajectorySet_def`, `constrainedTrajectorySet_subset_unconstrainedTrajectorySet`,
  `unconstrainedTrajectorySet_eq_affine_range`, `dim_unconstrainedTrajectorySet`,
  `constrainedTrajectorySet_eq_affine_range`, `dim_constrainedTrajectorySet`.
- `constrainedTrajectorySet_eq_unconstrainedTrajectorySet_of_coord_ne_zero`,
  `ae_constrainedTrajectorySet_eq_unconstrainedTrajectorySet`,
  `sInf_cost_constrainedTrajectorySet_eq_unconstrained`,
  `ae_constrainedControllabilityCost_eq_unconstrained`,
  `constrainedControllability_eq_unconstrained_of_rank_eq`,
  `constrainedControllability_sq_eq_classical_of_rank_eq`.
- `sum_sq_mulVec_tridiagonal`.

## Source correspondence

Formalizes `output.tex` (`arXiv:2403.18956v1`):
- Section 4.3 and Appendix A, Lemma 3: `slsParticularOperator`,
  `slsHomogeneousOperator`, `unconstrainedTrajectorySet`, `dim_unconstrainedTrajectorySet`.
- Section 4.3 and Appendix B, Lemma 4: `slsJointSupportMatrix`,
  `slsColHomConstraintMatrix`, `slsColHomNullProj`, `constrainedTrajectorySet`,
  `dim_constrainedTrajectorySet`.
- Section 4.3, Theorem 2:
  `constrainedTrajectorySet_eq_unconstrainedTrajectorySet_of_coord_ne_zero`,
  `ae_constrainedTrajectorySet_eq_unconstrainedTrajectorySet`.
- Section 4.3, Corollary 1:
  `sInf_cost_constrainedTrajectorySet_eq_unconstrained`,
  `constrainedControllability_eq_unconstrained_of_rank_eq`,
  `constrainedControllability_sq_eq_classical_of_rank_eq`.
- Section 4.3, Remark 1: `sum_sq_mulVec_tridiagonal`.

## Formalization Notes

- In Lemma 3, under the paper's alternative parameterization
  $\{[x_0[1]I, \dots, x_0[N_x]I]\vec{\phi} : Z_{AB0}\phi = [I; 0]\}$, $x_0 = 0$ collapses to $\{0\}$
  of dimension $0$, whereas `dim_unconstrainedTrajectorySet` proves $\mathcal{S}(x_0) =
  \{\mathbf{s} : Z_{AB0}\mathbf{s} = [x_0; 0]\} = Z_p x_0 + \mathrm{range}(Z_h)$ has direction
  space dimension $\mathrm{rank}(Z_h)$ for every $x_0 \in \mathbb{R}^{N_x}$.
- In Theorem 2 and Corollary 1, the almost-everywhere conclusion requires $N_x \ge 1$ (or holds
  everywhere off the coordinate hyperplanes $\{x_0 \mid \forall i, x_0(i) \ne 0\}$), and
  $Y_c^2 = V_c$ additionally requires `IsUnit A` from Theorem 1.
-/

@[expose] public section

namespace Papers.arxiv_2403_18956

open Matrix

/-! ### Particular and Homogeneous Operators (`Z_p`, `Z_h`) and Joint Support Matrix -/

section HomOperators
variable {N_x N_u T : ℕ} {r_x r_u : Type*}

/-- Particular SLS solution operator $Z_p = Z_{AB0}^\dagger [I; 0]$. -/
noncomputable def slsParticularOperator (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) :
    Matrix ((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u)) (Fin N_x) ℝ :=
  (slsDynamicsMatrix A B T).pinv * slsInitialTarget N_x T

/-- Defining formula for `slsParticularOperator`. -/
theorem slsParticularOperator_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) :
    slsParticularOperator A B T = (slsDynamicsMatrix A B T).pinv * slsInitialTarget N_x T := rfl

/-- Homogeneous SLS null-space projector $Z_h = I - Z_{AB0}^\dagger Z_{AB0}$. -/
noncomputable def slsHomogeneousOperator (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) :
    Matrix ((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u))
      ((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u)) ℝ :=
  (slsDynamicsMatrix A B T).nullSpaceProj

/-- Defining formula for `slsHomogeneousOperator`. -/
theorem slsHomogeneousOperator_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) :
    slsHomogeneousOperator A B T = (slsDynamicsMatrix A B T).nullSpaceProj := rfl

/-- When the unconstrained terminal-state problem is feasible, $Z_{AB0} Z_p = [I; 0]$. -/
theorem slsDynamicsMatrix_mul_slsParticularOperator {A : Matrix (Fin N_x) (Fin N_x) ℝ}
    {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T : ℕ}
    (hfeas : IsSLSInputFeasible A B T
      (0 : Matrix (Fin 0) (Fin N_x × (Fin T × Fin N_x)) ℝ)
      (0 : Matrix (Fin 0) (Fin N_x × (Fin T × Fin N_u)) ℝ)) :
    slsDynamicsMatrix A B T * slsParticularOperator A B T = slsInitialTarget N_x T := by
  obtain ⟨ϕ_u, hterm⟩ := (isSLSInputFeasible_zero_zero_iff A B T).mp hfeas
  have hcl : slsDynamicsMatrix A B T *
      Matrix.fromRows (slsRolloutState A B T ϕ_u) ϕ_u = slsInitialTarget N_x T :=
    (slsDynamicsMatrix_mul_fromRows_eq_iff A B _ _).mpr
      ⟨isSLSClosedLoop_slsRolloutState A B T ϕ_u, hterm⟩
  rw [slsParticularOperator_def, ← hcl, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_pinv_mul_self]

/-- $Z_{AB0} Z_h = 0$ unconditionally. -/
@[simp]
theorem slsDynamicsMatrix_mul_slsHomogeneousOperator (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) :
    slsDynamicsMatrix A B T * slsHomogeneousOperator A B T = 0 :=
  mul_nullSpaceProj_eq_zero _

/-- Affine parameterization $Z_{AB0} \phi = [I; 0] \iff \exists \Lambda,\, \phi = Z_p + Z_h \Lambda$
whenever the unconstrained terminal-state system is feasible. -/
theorem slsDynamicsMatrix_mul_eq_iff_exists_hom {A : Matrix (Fin N_x) (Fin N_x) ℝ}
    {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T : ℕ}
    (hfeas : IsSLSInputFeasible A B T
      (0 : Matrix (Fin 0) (Fin N_x × (Fin T × Fin N_x)) ℝ)
      (0 : Matrix (Fin 0) (Fin N_x × (Fin T × Fin N_u)) ℝ))
    (ϕ : Matrix ((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u)) (Fin N_x) ℝ) :
    slsDynamicsMatrix A B T * ϕ = slsInitialTarget N_x T ↔
      ∃ Λ : Matrix ((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u)) (Fin N_x) ℝ,
        ϕ = slsParticularOperator A B T + slsHomogeneousOperator A B T * Λ := by
  have hZp := slsDynamicsMatrix_mul_slsParticularOperator hfeas
  refine ⟨fun hϕ ↦ ⟨ϕ, ?_⟩, fun ⟨Λ, hΛ⟩ ↦ ?_⟩
  · rw [slsParticularOperator_def, slsHomogeneousOperator_def, nullSpaceProj_def,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hϕ]
    abel
  · rw [hΛ, Matrix.mul_add, hZp, ← Matrix.mul_assoc,
      slsDynamicsMatrix_mul_slsHomogeneousOperator, Matrix.zero_mul, add_zero]

/-- Joint support constraint matrix $\mathrm{blkdiag}(S_x, S_u)$ acting on $\vec{\phi}$. -/
def slsJointSupportMatrix (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) :
    Matrix (r_x ⊕ r_u) (Fin N_x × ((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u))) ℝ :=
  Matrix.of fun row icol ↦
    match row, icol.2 with
    | Sum.inl kx, Sum.inl tx => S_x kx (icol.1, tx)
    | Sum.inr ku, Sum.inr ta => S_u ku (icol.1, ta)
    | _, _ => 0

/-- Defining formula for `slsJointSupportMatrix`. -/
theorem slsJointSupportMatrix_def (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) :
    slsJointSupportMatrix S_x S_u =
      Matrix.of fun row icol ↦
        match row, icol.2 with
        | Sum.inl kx, Sum.inl tx => S_x kx (icol.1, tx)
        | Sum.inr ku, Sum.inr ta => S_u ku (icol.1, ta)
        | _, _ => 0 := rfl

/-- `slsJointSupportMatrix S_x S_u *ᵥ vec (fromRows ϕ_x ϕ_u) = 0` holds iff $S_x \vec{\phi}_x = 0$
and $S_u \vec{\phi}_u = 0$. -/
theorem slsJointSupportMatrix_mulVec_eq_zero_iff
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)
    (ϕ_x : Matrix (Fin T × Fin N_x) (Fin N_x) ℝ)
    (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) :
    slsJointSupportMatrix S_x S_u *ᵥ Matrix.vec (Matrix.fromRows ϕ_x ϕ_u) = 0 ↔
      S_x *ᵥ Matrix.vec ϕ_x = 0 ∧ S_u *ᵥ Matrix.vec ϕ_u = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext kx
      have hkx := congrFun h (Sum.inl kx)
      simpa [slsJointSupportMatrix_def, mulVec, dotProduct, Fintype.sum_prod_type,
        Fintype.sum_sum_type] using hkx
    · ext ku
      have hku := congrFun h (Sum.inr ku)
      simpa [slsJointSupportMatrix_def, mulVec, dotProduct, Fintype.sum_prod_type,
        Fintype.sum_sum_type] using hku
  · rintro ⟨hx, hu⟩
    ext (kx | ku)
    · have hkx := congrFun hx kx
      simpa [slsJointSupportMatrix_def, mulVec, dotProduct, Fintype.sum_prod_type,
        Fintype.sum_sum_type] using hkx
    · have hku := congrFun hu ku
      simpa [slsJointSupportMatrix_def, mulVec, dotProduct, Fintype.sum_prod_type,
        Fintype.sum_sum_type] using hku

/-- Owner column index $i \in \mathrm{Fin}\,N_x$ for each row of `slsJointSupportMatrix`. -/
noncomputable def jointSupportRowCol {S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ}
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ}
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) : r_x ⊕ r_u → Fin N_x
  | Sum.inl kx => (isRowSelector_iff.mp hSx kx).choose.1
  | Sum.inr ku => (isRowSelector_iff.mp hSu ku).choose.1

private lemma slsJointSupportMatrix_eq_zero_of_ne_col
    {S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ}
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ}
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u)
    (k : r_x ⊕ r_u) {j : Fin N_x} (hj : j ≠ jointSupportRowCol hSx hSu k)
    (v : (Fin T × Fin N_x) ⊕ (Fin T × Fin N_u)) :
    slsJointSupportMatrix S_x S_u k (j, v) = 0 := by
  rcases k with kx | ku <;> rcases v with tx | ta
  · exact (isRowSelector_iff.mp hSx kx).choose_spec (j, tx) fun h ↦ hj (congrArg Prod.fst h)
  · rfl
  · rfl
  · exact (isRowSelector_iff.mp hSu ku).choose_spec (j, ta) fun h ↦ hj (congrArg Prod.fst h)

/-- Column-$i$ block $F_i = Z_h[R_i]$ of the projected support constraint matrix
$\mathrm{blkdiag}(S_x, S_u) \hat{Z}_h$. -/
noncomputable def slsColHomConstraintMatrix (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) (i : Fin N_x) :
    Matrix {k : r_x ⊕ r_u // jointSupportRowCol hSx hSu k = i}
      ((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u)) ℝ :=
  Matrix.of fun k col ↦
    ((slsJointSupportMatrix S_x S_u * hatMul (slsHomogeneousOperator A B T) (Fin N_x))
      k.1 (i, col))

/-- Column-$i$ null-space projector $H_i = I - F_i^\dagger F_i$. -/
noncomputable def slsColHomNullProj [Fintype r_x] [Fintype r_u]
    (A : Matrix (Fin N_x) (Fin N_x) ℝ) (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) (i : Fin N_x) :
    Matrix ((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u))
      ((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u)) ℝ := by
  classical
  exact (slsColHomConstraintMatrix A B T S_x S_u hSx hSu i).nullSpaceProj

/-- Rank-condition matrix $Z_h H = [Z_h H_1, \dots, Z_h H_{N_x}]$. -/
noncomputable def slsRankConditionMatrix [Fintype r_x] [Fintype r_u]
    (A : Matrix (Fin N_x) (Fin N_x) ℝ) (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) :
    Matrix ((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u))
      (Fin N_x × ((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u))) ℝ :=
  colBlockConcat fun i ↦ slsHomogeneousOperator A B T * slsColHomNullProj A B T S_x S_u hSx hSu i

/-- Defining formula for `slsRankConditionMatrix`. -/
theorem slsRankConditionMatrix_def [Fintype r_x] [Fintype r_u]
    (A : Matrix (Fin N_x) (Fin N_x) ℝ) (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) :
    slsRankConditionMatrix A B T S_x S_u hSx hSu =
      colBlockConcat fun i ↦
        slsHomogeneousOperator A B T * slsColHomNullProj A B T S_x S_u hSx hSu i := rfl

/-- Initial-state-weighted matrix $Z_h X_0 (I - F^\dagger F) = [x_0(1) Z_h H_1, \dots, x_0(N_x)
Z_h H_{N_x}]$. -/
noncomputable def slsScaledRankConditionMatrix [Fintype r_x] [Fintype r_u]
    (A : Matrix (Fin N_x) (Fin N_x) ℝ) (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) (x₀ : Fin N_x → ℝ) :
    Matrix ((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u))
      (Fin N_x × ((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u))) ℝ :=
  colBlockConcat fun i ↦
    x₀ i • (slsHomogeneousOperator A B T * slsColHomNullProj A B T S_x S_u hSx hSu i)

end HomOperators

/-! ### Feasible Trajectory Subspaces `S(x_0)` and `T(x_0)` (Lemmas 3 and 4) -/

section TrajectorySubspaces
variable {N_x N_u T : ℕ} {r_x r_u : Type*}

/-- Unconstrained feasible state-input trajectory set $\mathcal{S}(x_0) = \{\mathbf{s} =
[\mathbf{x}; \mathbf{u}] : Z_{AB0} \mathbf{s} = [x_0; 0]\}$. -/
noncomputable def unconstrainedTrajectorySet (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) (x₀ : Fin N_x → ℝ) :
    Set (((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u)) → ℝ) :=
  {s | slsDynamicsMatrix A B T *ᵥ s = slsInitialVec T x₀}

/-- Defining formula for `unconstrainedTrajectorySet`. -/
theorem unconstrainedTrajectorySet_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) (x₀ : Fin N_x → ℝ) :
    unconstrainedTrajectorySet A B T x₀ =
      {s | slsDynamicsMatrix A B T *ᵥ s = slsInitialVec T x₀} := rfl

/-- Constrained feasible state-input trajectory set $\mathcal{T}(x_0) = \{\phi x_0 : \phi \in
\mathcal{S},\, Z_{AB0} \phi = [I; 0]\}$. -/
noncomputable def constrainedTrajectorySet (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) (x₀ : Fin N_x → ℝ) :
    Set (((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u)) → ℝ) :=
  {s | ∃ (ϕ_x : Matrix (Fin T × Fin N_x) (Fin N_x) ℝ)
      (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ),
    slsDynamicsMatrix A B T * Matrix.fromRows ϕ_x ϕ_u = slsInitialTarget N_x T ∧
      S_x *ᵥ Matrix.vec ϕ_x = 0 ∧
      S_u *ᵥ Matrix.vec ϕ_u = 0 ∧
      Matrix.fromRows ϕ_x ϕ_u *ᵥ x₀ = s}

/-- Defining formula for `constrainedTrajectorySet`. -/
theorem constrainedTrajectorySet_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) (x₀ : Fin N_x → ℝ) :
    constrainedTrajectorySet A B T S_x S_u x₀ =
      {s | ∃ (ϕ_x : Matrix (Fin T × Fin N_x) (Fin N_x) ℝ)
          (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ),
        slsDynamicsMatrix A B T * Matrix.fromRows ϕ_x ϕ_u = slsInitialTarget N_x T ∧
          S_x *ᵥ Matrix.vec ϕ_x = 0 ∧
          S_u *ᵥ Matrix.vec ϕ_u = 0 ∧
          Matrix.fromRows ϕ_x ϕ_u *ᵥ x₀ = s} := rfl

/-- Every constrained feasible trajectory lies in the unconstrained feasible trajectory set
$\mathcal{T}(x_0) \subseteq \mathcal{S}(x_0)$. -/
theorem constrainedTrajectorySet_subset_unconstrainedTrajectorySet
    (A : Matrix (Fin N_x) (Fin N_x) ℝ) (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) (x₀ : Fin N_x → ℝ) :
    constrainedTrajectorySet A B T S_x S_u x₀ ⊆ unconstrainedTrajectorySet A B T x₀ := by
  rintro s ⟨ϕ_x, ϕ_u, hdyn, _, _, rfl⟩
  rw [unconstrainedTrajectorySet_def, Set.mem_ofPred_eq, mulVec_mulVec, hdyn,
    slsInitialTarget_mulVec]

/-- **Lemma 3 (`lem:Sx0`, subspace representation)**: When the unconstrained terminal-state system
is feasible, for every $x_0 \in \mathbb{R}^{N_x}$, $\mathcal{S}(x_0)$ equals the affine translate
$Z_p x_0 + \mathrm{range}(Z_h)$. -/
theorem unconstrainedTrajectorySet_eq_affine_range {A : Matrix (Fin N_x) (Fin N_x) ℝ}
    {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T : ℕ}
    (hfeas : IsSLSInputFeasible A B T
      (0 : Matrix (Fin 0) (Fin N_x × (Fin T × Fin N_x)) ℝ)
      (0 : Matrix (Fin 0) (Fin N_x × (Fin T × Fin N_u)) ℝ))
    (x₀ : Fin N_x → ℝ) :
    unconstrainedTrajectorySet A B T x₀ =
      {s | ∃ v ∈ LinearMap.range (slsHomogeneousOperator A B T).mulVecLin,
        s = slsParticularOperator A B T *ᵥ x₀ + v} := by
  have hZp := slsDynamicsMatrix_mul_slsParticularOperator hfeas
  ext s
  simp only [unconstrainedTrajectorySet_def, Set.mem_ofPred_eq, LinearMap.mem_range,
    mulVecLin_apply]
  refine ⟨fun hs ↦ ?_, ?_⟩
  · refine ⟨s - slsParticularOperator A B T *ᵥ x₀, ⟨s - slsParticularOperator A B T *ᵥ x₀, ?_⟩,
      (add_sub_cancel _ _).symm⟩
    rw [slsHomogeneousOperator_def, nullSpaceProj_def, sub_mulVec, one_mulVec, ← mulVec_mulVec,
      mulVec_sub, hs, mulVec_mulVec, hZp, slsInitialTarget_mulVec, sub_self, mulVec_zero,
      sub_zero]
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    rw [mulVec_add, mulVec_mulVec, hZp, slsInitialTarget_mulVec, mulVec_mulVec,
      slsDynamicsMatrix_mul_slsHomogeneousOperator, zero_mulVec, add_zero]

/-- **Lemma 3 (`lem:Sx0`, dimension)**: When the unconstrained terminal-state system is feasible,
the direction space of the affine subspace $\mathcal{S}(x_0)$ has dimension
$\dim \mathcal{S}(x_0) = \mathrm{rank}(Z_h)$. -/
theorem dim_unconstrainedTrajectorySet {A : Matrix (Fin N_x) (Fin N_x) ℝ}
    {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T : ℕ}
    (hfeas : IsSLSInputFeasible A B T
      (0 : Matrix (Fin 0) (Fin N_x × (Fin T × Fin N_x)) ℝ)
      (0 : Matrix (Fin 0) (Fin N_x × (Fin T × Fin N_u)) ℝ))
    (x₀ : Fin N_x → ℝ) :
    ∃ (p₀ : ((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u)) → ℝ)
      (W : Submodule ℝ (((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u)) → ℝ)),
      unconstrainedTrajectorySet A B T x₀ = {s | ∃ v ∈ W, s = p₀ + v} ∧
        Module.finrank ℝ W = (slsHomogeneousOperator A B T).rank :=
  ⟨slsParticularOperator A B T *ᵥ x₀, LinearMap.range (slsHomogeneousOperator A B T).mulVecLin,
    unconstrainedTrajectorySet_eq_affine_range hfeas x₀, rfl⟩

/-- **Lemma 4 (`lem:Tx0`, subspace representation and dimension)**: Under `IsSLSInputFeasible`,
for every $x_0 \in \mathbb{R}^{N_x}$, $\mathcal{T}(x_0)$ is a nonempty affine subspace whose
direction space has dimension $\mathrm{rank}(Z_h X_0 (I - F^\dagger F))$. -/
theorem constrainedTrajectorySet_eq_affine_range_and_dim [Fintype r_x] [Fintype r_u]
    {A : Matrix (Fin N_x) (Fin N_x) ℝ} {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T : ℕ}
    {S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ}
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ}
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u)
    (hfeas : IsSLSInputFeasible A B T S_x S_u) (x₀ : Fin N_x → ℝ) :
    ∃ (p₀ : ((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u)) → ℝ)
      (W : Submodule ℝ (((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u)) → ℝ)),
      constrainedTrajectorySet A B T S_x S_u x₀ = {s | ∃ v ∈ W, s = p₀ + v} ∧
        W ≤ LinearMap.range (slsHomogeneousOperator A B T).mulVecLin ∧
        Module.finrank ℝ W = (slsScaledRankConditionMatrix A B T S_x S_u hSx hSu x₀).rank := by
  classical
  obtain ⟨ϕ_u₀, hϕ_u₀⟩ := (isSLSInputFeasible_iff A B T S_x S_u).mp hfeas
  obtain ⟨hSu₀, hSx₀, hterm₀⟩ := (slsConstraintMatrix_mulVec_add_eq_zero_iff A B T S_x S_u
    ϕ_u₀).mp hϕ_u₀
  let ϕ₀ : Matrix ((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u)) (Fin N_x) ℝ :=
    Matrix.fromRows (slsRolloutState A B T ϕ_u₀) ϕ_u₀
  have hϕ₀_dyn : slsDynamicsMatrix A B T * ϕ₀ = slsInitialTarget N_x T :=
    (slsDynamicsMatrix_mul_fromRows_eq_iff A B _ _).mpr
      ⟨isSLSClosedLoop_slsRolloutState A B T ϕ_u₀, hterm₀⟩
  have hϕ₀_sup : slsJointSupportMatrix S_x S_u *ᵥ Matrix.vec ϕ₀ = 0 :=
    (slsJointSupportMatrix_mulVec_eq_zero_iff S_x S_u _ _).mpr ⟨hSx₀, hSu₀⟩
  let Z_h := slsHomogeneousOperator A B T
  let K_mat := slsScaledRankConditionMatrix A B T S_x S_u hSx hSu x₀
  refine ⟨ϕ₀ *ᵥ x₀, LinearMap.range K_mat.mulVecLin, ?_, ?_, rfl⟩
  · ext s
    simp only [constrainedTrajectorySet_def, Set.mem_ofPred_eq, LinearMap.mem_range,
      mulVecLin_apply]
    constructor
    · rintro ⟨ϕ_x, ϕ_u, hdyn, hSx_eq, hSu_eq, rfl⟩
      let ϕ := Matrix.fromRows ϕ_x ϕ_u
      have hϕ_sup : slsJointSupportMatrix S_x S_u *ᵥ Matrix.vec ϕ = 0 :=
        (slsJointSupportMatrix_mulVec_eq_zero_iff S_x S_u ϕ_x ϕ_u).mpr ⟨hSx_eq, hSu_eq⟩
      have hdiff_dyn : slsDynamicsMatrix A B T * (ϕ - ϕ₀) = 0 := by
        rw [Matrix.mul_sub, hdyn, hϕ₀_dyn, sub_self]
      have hZh_diff : Z_h * (ϕ - ϕ₀) = ϕ - ϕ₀ := by
        rw [show Z_h = slsHomogeneousOperator A B T from rfl, slsHomogeneousOperator_def,
          nullSpaceProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hdiff_dyn,
          Matrix.mul_zero, sub_zero]
      have hF_col : ∀ i : Fin N_x,
          slsColHomConstraintMatrix A B T S_x S_u hSx hSu i *ᵥ (fun u ↦ (ϕ - ϕ₀) u i) = 0 := by
        intro i
        ext ⟨k, hk⟩
        have hk0 : (slsJointSupportMatrix S_x S_u *ᵥ Matrix.vec (ϕ - ϕ₀)) k = 0 := by
          rw [vec_sub, mulVec_sub, hϕ_sup, hϕ₀_sup, sub_self, Pi.zero_apply]
        have hhat : (slsJointSupportMatrix S_x S_u * hatMul Z_h (Fin N_x)) *ᵥ
              Matrix.vec (ϕ - ϕ₀) =
            slsJointSupportMatrix S_x S_u *ᵥ Matrix.vec (ϕ - ϕ₀) := by
          rw [← mulVec_mulVec, hatMul_mulVec_vec, hZh_diff]
        have hk1 := congrFun hhat k
        rw [hk0] at hk1
        dsimp only [Z_h] at hk1
        simp only [slsColHomConstraintMatrix, of_apply, mulVec, dotProduct, Pi.zero_apply]
        rw [← hk1, mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
        · rfl
        · intro j _ hj
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          have hzero : (slsJointSupportMatrix S_x S_u * hatMul Z_h (Fin N_x)) k (j, v) = 0 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            refine Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
            by_cases hjj : j' = j
            · subst hjj
              have hs0 := slsJointSupportMatrix_eq_zero_of_ne_col hSx hSu k
                (fun h ↦ hj (h.trans hk)) w
              rw [hs0, zero_mul]
            · simp [hatMul_apply, hjj]
          rw [hzero, zero_mul]
        · exact fun h ↦ (h (Finset.mem_univ _)).elim
      refine ⟨K_mat *ᵥ (fun iu ↦ (ϕ - ϕ₀) iu.2 iu.1),
        ⟨fun iu ↦ (ϕ - ϕ₀) iu.2 iu.1, rfl⟩, ?_⟩
      have hcol_i : ∀ i : Fin N_x,
          slsColHomNullProj A B T S_x S_u hSx hSu i *ᵥ (fun v ↦ (ϕ - ϕ₀) v i) =
            fun v ↦ (ϕ - ϕ₀) v i := fun i ↦
        (nullSpaceProj_mulVec_eq_self_iff _ _).mpr (hF_col i)
      have hvec_eq : K_mat *ᵥ (fun iu ↦ (ϕ - ϕ₀) iu.2 iu.1) = (Z_h * (ϕ - ϕ₀)) *ᵥ x₀ := by
        ext u'
        simp only [K_mat, slsScaledRankConditionMatrix, colBlockConcat_apply, mulVec, dotProduct,
          Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hhi := congrFun (hcol_i i)
        have hsum_i : (∑ v, (∑ w, Z_h u' w * slsColHomNullProj A B T S_x S_u hSx hSu i w v) *
            (ϕ - ϕ₀) v i) = ∑ w, Z_h u' w * (ϕ - ϕ₀) w i := by
          calc ∑ v, (∑ w, Z_h u' w * slsColHomNullProj A B T S_x S_u hSx hSu i w v) *
                (ϕ - ϕ₀) v i
              = ∑ w, Z_h u' w *
                  (slsColHomNullProj A B T S_x S_u hSx hSu i *ᵥ (fun v ↦ (ϕ - ϕ₀) v i)) w := by
                simp only [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
            _ = ∑ w, Z_h u' w * (ϕ - ϕ₀) w i := by
                refine Finset.sum_congr rfl fun w _ ↦ by rw [hhi w]
        calc ∑ v, x₀ i * (∑ w, Z_h u' w * slsColHomNullProj A B T S_x S_u hSx hSu i w v) *
              (ϕ - ϕ₀) v i
            = x₀ i * ∑ v, (∑ w, Z_h u' w * slsColHomNullProj A B T S_x S_u hSx hSu i w v) *
                (ϕ - ϕ₀) v i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by ring
          _ = (∑ w, Z_h u' w * (ϕ - ϕ₀) w i) * x₀ i := by rw [hsum_i, mul_comm]
      rw [hvec_eq, hZh_diff, sub_mulVec]
      exact (add_sub_cancel _ _).symm
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      let Λ : Matrix ((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u)) (Fin N_x) ℝ :=
        Matrix.of fun u i ↦ (slsColHomNullProj A B T S_x S_u hSx hSu i *ᵥ (fun v ↦ w (i, v))) u
      let ϕ : Matrix ((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u)) (Fin N_x) ℝ := ϕ₀ + Z_h * Λ
      let ϕ_x : Matrix (Fin T × Fin N_x) (Fin N_x) ℝ := Matrix.of fun tx i ↦ ϕ (Sum.inl tx) i
      let ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ := Matrix.of fun ta i ↦ ϕ (Sum.inr ta) i
      have hfrom : Matrix.fromRows ϕ_x ϕ_u = ϕ := by
        ext (tx | ta) i <;> rfl
      have hdyn : slsDynamicsMatrix A B T * Matrix.fromRows ϕ_x ϕ_u = slsInitialTarget N_x T := by
        rw [hfrom]
        dsimp [ϕ]
        rw [Matrix.mul_add, hϕ₀_dyn, ← Matrix.mul_assoc,
          slsDynamicsMatrix_mul_slsHomogeneousOperator, Matrix.zero_mul, add_zero]
      have hsup : slsJointSupportMatrix S_x S_u *ᵥ Matrix.vec (Matrix.fromRows ϕ_x ϕ_u) = 0 := by
        rw [hfrom]
        dsimp [ϕ]
        rw [mulVec_add, hϕ₀_sup, zero_add, ← hatMul_mulVec_vec, mulVec_mulVec]
        ext k
        let i := jointSupportRowCol hSx hSu k
        have hk_row : ((slsJointSupportMatrix S_x S_u * hatMul Z_h (Fin N_x)) *ᵥ
              Matrix.vec Λ) k =
            (slsColHomConstraintMatrix A B T S_x S_u hSx hSu i *ᵥ
              (slsColHomNullProj A B T S_x S_u hSx hSu i *ᵥ (fun v ↦ w (i, v)))) ⟨k, rfl⟩ := by
          conv_lhs => rw [mulVec, dotProduct, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single i]
          · rfl
          · intro j _ hj
            refine Finset.sum_eq_zero fun v _ ↦ ?_
            have hzero : (slsJointSupportMatrix S_x S_u * hatMul Z_h (Fin N_x)) k (j, v) = 0 := by
              rw [Matrix.mul_apply, Fintype.sum_prod_type]
              refine Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun u' _ ↦ ?_
              by_cases hjj : j' = j
              · subst hjj
                rw [slsJointSupportMatrix_eq_zero_of_ne_col hSx hSu k hj u', zero_mul]
              · simp [hatMul_apply, hjj]
            rw [hzero, zero_mul]
          · exact fun h ↦ (h (Finset.mem_univ _)).elim
        rw [hk_row, mulVec_mulVec]
        dsimp only [slsColHomNullProj]
        rw [mul_nullSpaceProj_eq_zero, zero_mulVec, Pi.zero_apply, Pi.zero_apply]
      obtain ⟨hSx_eq, hSu_eq⟩ := (slsJointSupportMatrix_mulVec_eq_zero_iff S_x S_u ϕ_x ϕ_u).mp hsup
      refine ⟨ϕ_x, ϕ_u, hdyn, hSx_eq, hSu_eq, ?_⟩
      rw [hfrom]
      dsimp [ϕ]
      rw [add_mulVec]
      congr 1
      ext u
      simp only [K_mat, slsScaledRankConditionMatrix, colBlockConcat_apply, mulVec, dotProduct,
        Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, Λ, Matrix.mul_apply, of_apply,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun w' _ ↦ ?_
      dsimp only [Z_h]
      ring
  · rintro _ ⟨w, rfl⟩
    refine ⟨colBlockConcat (fun i ↦ x₀ i • slsColHomNullProj A B T S_x S_u hSx hSu i) *ᵥ w, ?_⟩
    ext u
    simp only [K_mat, slsScaledRankConditionMatrix, mulVecLin_apply, colBlockConcat_apply,
      mulVec, dotProduct, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w' _ ↦ by ring

end TrajectorySubspaces

/-! ### Optimality of Constrained Systems and Sufficient Rank Condition (Theorem 2 & Corollary 1) -/

section OptimalityAndRankCondition
variable {N_x N_u T : ℕ} {r_x r_u : Type*} [Fintype r_x] [Fintype r_u]

/-- **Theorem 2 (`thm:optimality_constrained_systems`, off coordinate hyperplanes)**:
If the constrained SLS problem is feasible and $\mathrm{rank}(Z_h) = \mathrm{rank}(Z_h H)$,
then $\mathcal{T}(x_0) = \mathcal{S}(x_0)$ for every $x_0$ with all coordinates nonzero. -/
theorem constrainedTrajectorySet_eq_unconstrainedTrajectorySet_of_coord_ne_zero
    {A : Matrix (Fin N_x) (Fin N_x) ℝ} {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T : ℕ}
    {S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ}
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ}
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u)
    (hfeas : IsSLSInputFeasible A B T S_x S_u)
    (hrank : (slsHomogeneousOperator A B T).rank =
      (slsRankConditionMatrix A B T S_x S_u hSx hSu).rank)
    {x₀ : Fin N_x → ℝ} (hx₀ : ∀ i : Fin N_x, x₀ i ≠ 0) :
    constrainedTrajectorySet A B T S_x S_u x₀ = unconstrainedTrajectorySet A B T x₀ := by
  obtain ⟨p₀, W, hT_eq, hW_le, hW_dim⟩ :=
    constrainedTrajectorySet_eq_affine_range_and_dim hSx hSu hfeas x₀
  have hscaled_rank : (slsScaledRankConditionMatrix A B T S_x S_u hSx hSu x₀).rank =
      (slsRankConditionMatrix A B T S_x S_u hSx hSu).rank :=
    rank_colBlockConcat_smul hx₀ _
  have hW_eq : W = LinearMap.range (slsHomogeneousOperator A B T).mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hW_le (by rw [hW_dim, hscaled_rank, ← hrank]; rfl)
  refine Set.Subset.antisymm
    (constrainedTrajectorySet_subset_unconstrainedTrajectorySet A B T S_x S_u x₀) ?_
  have hp₀_mem : p₀ ∈ unconstrainedTrajectorySet A B T x₀ :=
    constrainedTrajectorySet_subset_unconstrainedTrajectorySet A B T S_x S_u x₀
      (by rw [hT_eq]; exact ⟨0, W.zero_mem, (add_zero p₀).symm⟩)
  rintro s hs
  rw [hT_eq, hW_eq, Set.mem_ofPred_eq]
  have hdiff : s - p₀ ∈ LinearMap.range (slsHomogeneousOperator A B T).mulVecLin := by
    refine ⟨s - p₀, ?_⟩
    rw [slsHomogeneousOperator_def, mulVecLin_apply, nullSpaceProj_def, sub_mulVec, one_mulVec,
      ← mulVec_mulVec, mulVec_sub, hs, hp₀_mem, sub_self, mulVec_zero, sub_zero]
  exact ⟨s - p₀, hdiff, (add_sub_cancel p₀ s).symm⟩

/-- **Theorem 2 (`thm:optimality_constrained_systems`, almost everywhere)**:
Under `IsSLSInputFeasible` and $\mathrm{rank}(Z_h) = \mathrm{rank}(Z_h H)$,
$\mathcal{S}(x_0) = \mathcal{T}(x_0)$ holds for Lebesgue-almost-every
$x_0 \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,N_x)$. -/
theorem ae_constrainedTrajectorySet_eq_unconstrainedTrajectorySet
    {A : Matrix (Fin N_x) (Fin N_x) ℝ} {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T : ℕ}
    {S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ}
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ}
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u)
    (hfeas : IsSLSInputFeasible A B T S_x S_u)
    (hrank : (slsHomogeneousOperator A B T).rank =
      (slsRankConditionMatrix A B T S_x S_u hSx hSu).rank) :
    ∀ᵐ x₀ : EuclideanSpace ℝ (Fin N_x) ∂MeasureTheory.volume,
      unconstrainedTrajectorySet A B T x₀.ofLp =
        constrainedTrajectorySet A B T S_x S_u x₀.ofLp := by
  filter_upwards [ae_forall_coord_ne_zero N_x] with x₀ hx₀
  exact (constrainedTrajectorySet_eq_unconstrainedTrajectorySet_of_coord_ne_zero hSx hSu hfeas
    hrank hx₀).symm

/-- **Corollary 1 (`cor:rank_condition`, general cost function)**: Under `IsSLSInputFeasible` and
$\mathrm{rank}(Z_h) = \mathrm{rank}(Z_h H)$, for any objective function
$f(\mathbf{x}, \mathbf{u})$ and every $x_0$ with all coordinates nonzero (hence almost
everywhere), the infimal constrained cost equals the infimal unconstrained cost. -/
theorem sInf_cost_constrainedTrajectorySet_eq_unconstrained
    {A : Matrix (Fin N_x) (Fin N_x) ℝ} {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T : ℕ}
    {S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ}
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ}
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u)
    (hfeas : IsSLSInputFeasible A B T S_x S_u)
    (hrank : (slsHomogeneousOperator A B T).rank =
      (slsRankConditionMatrix A B T S_x S_u hSx hSu).rank)
    (f : (((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u)) → ℝ) → ℝ)
    {x₀ : Fin N_x → ℝ} (hx₀ : ∀ i : Fin N_x, x₀ i ≠ 0) :
    sInf (f '' constrainedTrajectorySet A B T S_x S_u x₀) =
      sInf (f '' unconstrainedTrajectorySet A B T x₀) := by
  rw [constrainedTrajectorySet_eq_unconstrainedTrajectorySet_of_coord_ne_zero
    hSx hSu hfeas hrank hx₀]

omit [Fintype r_x] [Fintype r_u] in
private lemma constrainedControllabilityCost_eq_sInf_trajectory
    {A : Matrix (Fin N_x) (Fin N_x) ℝ} {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T : ℕ}
    {S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ}
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ} (x₀ : Fin N_x → ℝ) :
    constrainedControllabilityCost A B T S_x S_u x₀ =
      sInf ((fun s : ((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u)) → ℝ ↦
        (fun ta ↦ s (Sum.inr ta)) ⬝ᵥ (fun ta ↦ s (Sum.inr ta))) ''
        constrainedTrajectorySet A B T S_x S_u x₀) := by
  let costFn : (((Fin T × Fin N_x) ⊕ (Fin T × Fin N_u)) → ℝ) → ℝ :=
    fun s ↦ (fun ta ↦ s (Sum.inr ta)) ⬝ᵥ (fun ta ↦ s (Sum.inr ta))
  have hset : {v : ℝ | ∃ ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ,
      slsConstraintMatrix A B T S_x S_u *ᵥ Matrix.vec ϕ_u + slsConstraintVector A T S_x = 0 ∧
        v = slsControlEffort ϕ_u x₀} =
      costFn '' constrainedTrajectorySet A B T S_x S_u x₀ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_image, slsConstraintMatrix_mulVec_add_eq_zero_iff,
      slsControlEffort_eq_dotProduct, constrainedTrajectorySet_def]
    constructor
    · rintro ⟨ϕ_u, ⟨hSu, hSx, hterm⟩, rfl⟩
      let ϕ_x := slsRolloutState A B T ϕ_u
      refine ⟨Matrix.fromRows ϕ_x ϕ_u *ᵥ x₀,
        ⟨ϕ_x, ϕ_u, (slsDynamicsMatrix_mul_fromRows_eq_iff A B ϕ_x ϕ_u).mpr
          ⟨isSLSClosedLoop_slsRolloutState A B T ϕ_u, hterm⟩, hSx, hSu, rfl⟩, ?_⟩
      have hu_eq : (fun ta ↦ (Matrix.fromRows ϕ_x ϕ_u *ᵥ x₀) (Sum.inr ta)) = ϕ_u *ᵥ x₀ := by
        ext ta; simp [fromRows_mulVec]
      dsimp [costFn]
      rw [hu_eq]
    · rintro ⟨s, ⟨ϕ_x, ϕ_u, hdyn, hSx, hSu, rfl⟩, rfl⟩
      obtain ⟨hCL, hterm⟩ := (slsDynamicsMatrix_mul_fromRows_eq_iff A B ϕ_x ϕ_u).mp hdyn
      have hroll : ϕ_x = slsRolloutState A B T ϕ_u :=
        (isSLSClosedLoop_iff_eq_slsRolloutState A B T ϕ_x ϕ_u).mp hCL
      refine ⟨ϕ_u, ⟨hSu, hroll ▸ hSx, hterm⟩, ?_⟩
      have hu_eq : (fun ta ↦ (Matrix.fromRows ϕ_x ϕ_u *ᵥ x₀) (Sum.inr ta)) = ϕ_u *ᵥ x₀ := by
        ext ta; simp [fromRows_mulVec]
      dsimp [costFn]
      rw [hu_eq]
  rw [constrainedControllabilityCost_def, hset]

/-- Off the coordinate hyperplanes ($\forall i, x_0(i) \ne 0$), feasibility and
$\mathrm{rank}(Z_h) = \mathrm{rank}(Z_h H)$ imply
$h_c^{\mathrm{constrained}}(x_0) = h_c^{\mathrm{unconstrained}}(x_0)$. -/
theorem constrainedControllabilityCost_eq_unconstrained_of_coord_ne_zero
    {A : Matrix (Fin N_x) (Fin N_x) ℝ} {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T : ℕ}
    {S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ}
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ}
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u)
    (hfeas : IsSLSInputFeasible A B T S_x S_u)
    (hrank : (slsHomogeneousOperator A B T).rank =
      (slsRankConditionMatrix A B T S_x S_u hSx hSu).rank)
    {x₀ : Fin N_x → ℝ} (hx₀ : ∀ i : Fin N_x, x₀ i ≠ 0) :
    constrainedControllabilityCost A B T S_x S_u x₀ =
      constrainedControllabilityCost A B T
        (0 : Matrix (Fin 0) (Fin N_x × (Fin T × Fin N_x)) ℝ)
        (0 : Matrix (Fin 0) (Fin N_x × (Fin T × Fin N_u)) ℝ) x₀ := by
  obtain ⟨ϕ_u₀, hϕ_u₀⟩ := (isSLSInputFeasible_iff A B T S_x S_u).mp hfeas
  obtain ⟨_, _, hterm₀⟩ := (slsConstraintMatrix_mulVec_add_eq_zero_iff A B T S_x S_u ϕ_u₀).mp hϕ_u₀
  have hfeas₀ : IsSLSInputFeasible A B T
      (0 : Matrix (Fin 0) (Fin N_x × (Fin T × Fin N_x)) ℝ)
      (0 : Matrix (Fin 0) (Fin N_x × (Fin T × Fin N_u)) ℝ) :=
    (isSLSInputFeasible_zero_zero_iff A B T).mpr ⟨ϕ_u₀, hterm₀⟩
  rcases Nat.eq_zero_or_pos N_x with rfl | hNx
  · have hx0 : x₀ = 0 := Subsingleton.elim _ _
    have hcost1 : constrainedControllabilityCost A B T S_x S_u x₀ = 0 := by
      refine le_antisymm ?_ (constrainedControllabilityCost_nonneg A B T S_x S_u x₀)
      refine (constrainedControllabilityCost_le_of_feasible hϕ_u₀).trans ?_
      simp [hx0, slsControlEffort_eq_dotProduct]
    have hcost2 : constrainedControllabilityCost A B T
        (0 : Matrix (Fin 0) (Fin 0 × (Fin T × Fin 0)) ℝ)
        (0 : Matrix (Fin 0) (Fin 0 × (Fin T × Fin N_u)) ℝ) x₀ = 0 := by
      obtain ⟨ϕ₀, hϕ₀⟩ := (isSLSInputFeasible_iff A B T
        (0 : Matrix (Fin 0) (Fin 0 × (Fin T × Fin 0)) ℝ)
        (0 : Matrix (Fin 0) (Fin 0 × (Fin T × Fin N_u)) ℝ)).mp hfeas₀
      refine le_antisymm ?_ (constrainedControllabilityCost_nonneg A B T _ _ x₀)
      refine (constrainedControllabilityCost_le_of_feasible hϕ₀).trans ?_
      simp [hx0, slsControlEffort_eq_dotProduct]
    rw [hcost1, hcost2]
  · rw [constrainedControllabilityCost_eq_sInf_trajectory x₀,
      constrainedControllabilityCost_eq_sInf_trajectory x₀]
    congr 2
    rw [constrainedTrajectorySet_eq_unconstrainedTrajectorySet_of_coord_ne_zero
      hSx hSu hfeas hrank hx₀]
    have huncon : constrainedTrajectorySet A B T
        (0 : Matrix (Fin 0) (Fin N_x × (Fin T × Fin N_x)) ℝ)
        (0 : Matrix (Fin 0) (Fin N_x × (Fin T × Fin N_u)) ℝ) x₀ =
        unconstrainedTrajectorySet A B T x₀ := by
      refine Set.Subset.antisymm
        (constrainedTrajectorySet_subset_unconstrainedTrajectorySet A B T _ _ x₀) ?_
      rintro s hs
      have hZ := (slsDynamicsMatrix_mulVec_eq_iff A B (fun tx ↦ s (Sum.inl tx))
        (fun ta ↦ s (Sum.inr ta)) x₀).mp (by
          have hsum : Sum.elim (fun tx ↦ s (Sum.inl tx)) (fun ta ↦ s (Sum.inr ta)) = s := by
            ext (tx | ta) <;> rfl
          rwa [hsum])
      obtain ⟨ϕ_u₁, hterm₁⟩ := (isSLSInputFeasible_zero_zero_iff A B T).mp hfeas₀
      let i₀ : Fin N_x := ⟨0, hNx⟩
      have hi₀ : x₀ i₀ ≠ 0 := hx₀ i₀
      let u_vec : Fin T × Fin N_u → ℝ := fun ta ↦ s (Sum.inr ta)
      let δ : Fin T × Fin N_u → ℝ :=
        fun ta ↦ (x₀ i₀)⁻¹ * (u_vec ta - (ϕ_u₁ *ᵥ x₀) ta)
      let Δ : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ :=
        Matrix.of fun ta i ↦ if i = i₀ then δ ta else 0
      let D := horizonControllabilityMatrix A B T
      have hDu : D *ᵥ u_vec = -(A ^ T) *ᵥ x₀ := by
        have hctrl := controlTrajectory_eq_pow_add_horizonControllabilityMatrix A B x₀
          (fun k ↦ if hk : k < T then fun a ↦ u_vec (⟨k, hk⟩, a) else 0) T
        rw [hZ.2] at hctrl
        have heq : (fun tu : Fin T × Fin N_u ↦
            (if hk : tu.1.1 < T then fun a ↦ u_vec (⟨tu.1.1, hk⟩, a) else 0) tu.2) = u_vec := by
          ext ⟨t, a⟩; simp [t.2]
        rw [heq] at hctrl
        rw [neg_mulVec]
        exact show horizonControllabilityMatrix A B T *ᵥ u_vec = -(A ^ T *ᵥ x₀) from
          eq_neg_of_add_eq_zero_right hctrl.symm
      have hDΔ : D * Δ = 0 := by
        ext j i
        by_cases hi : i = i₀
        · subst hi
          have hsub : D *ᵥ (u_vec - ϕ_u₁ *ᵥ x₀) = 0 := by
            rw [mulVec_sub, hDu, mulVec_mulVec]
            rw [slsTerminalState_def] at hterm₁
            have hDϕ₁ : D * ϕ_u₁ = -(A ^ T) := eq_neg_of_add_eq_zero_right hterm₁
            rw [hDϕ₁, neg_mulVec, sub_self]
          have hδ_eq : δ = (x₀ i₀)⁻¹ • (u_vec - ϕ_u₁ *ᵥ x₀) := by
            ext ta; simp only [δ, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
          have hDδ := congrFun (by rw [hδ_eq, mulVec_smul, hsub, smul_zero] : D *ᵥ δ = 0) j
          simpa [Matrix.mul_apply, Δ, mulVec, dotProduct] using hDδ
        · simp [Matrix.mul_apply, Δ, hi]
      let ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ := ϕ_u₁ + Δ
      have hterm : slsTerminalState A B T ϕ_u = 0 := by
        rw [slsTerminalState_def]
        change A ^ T + D * (ϕ_u₁ + Δ) = 0
        rw [Matrix.mul_add, hDΔ, add_zero]
        exact hterm₁
      have hϕux : ϕ_u *ᵥ x₀ = u_vec := by
        ext ta
        rw [add_mulVec, Pi.add_apply]
        have hΔx : (Δ *ᵥ x₀) ta = u_vec ta - (ϕ_u₁ *ᵥ x₀) ta := by
          rw [mulVec, dotProduct, Finset.sum_eq_single i₀]
          · simp only [Δ, of_apply, ↓reduceIte, δ]
            rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul]
          · intro i _ hi; simp [Δ, hi]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hΔx, add_sub_cancel]
      refine ⟨slsRolloutState A B T ϕ_u, ϕ_u,
        (slsDynamicsMatrix_mul_fromRows_eq_iff A B _ _).mpr
          ⟨isSLSClosedLoop_slsRolloutState A B T ϕ_u, hterm⟩,
        by simp, by simp, ?_⟩
      ext (tx | ta)
      · simp only [fromRows_mulVec, Sum.elim_inl]
        have hst := congrFun (hZ.1 tx.1) tx.2
        have hroll := congrFun (controlTrajectory_eq_slsStateBlock
          (isSLSClosedLoop_slsRolloutState A B T ϕ_u) x₀ tx.1) tx.2
        have hu_match : (fun k ↦ if hk : k < T then fun a ↦ u_vec (⟨k, hk⟩, a) else 0) =
            (fun k ↦ if hk : k < T then slsInputBlock ϕ_u ⟨k, hk⟩ *ᵥ x₀ else 0) := by
          ext k a
          by_cases hk : k < T
          · simp only [hk, ↓reduceDIte]
            have := congrFun hϕux (⟨k, hk⟩, a)
            simpa [u_vec, mulVec, dotProduct, slsInputBlock_apply] using this.symm
          · simp [hk]
        rw [hu_match, hroll] at hst
        simpa [mulVec, dotProduct, slsStateBlock_apply] using hst.symm
      · simp [fromRows_mulVec, hϕux, u_vec]
    exact huncon.symm

/-- **Corollary 1 (`cor:rank_condition`, controllability volume)**: Under `IsSLSInputFeasible`
and $\mathrm{rank}(Z_h) = \mathrm{rank}(Z_h H)$, adding the system-level constraints
does not change the controllability volume:
$Y_c(A, B, T, S_x, S_u) = Y_c(A, B, T, 0, 0)$. -/
theorem constrainedControllability_eq_unconstrained_of_rank_eq
    {A : Matrix (Fin N_x) (Fin N_x) ℝ} {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T : ℕ}
    {S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ}
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ}
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u)
    (hfeas : IsSLSInputFeasible A B T S_x S_u)
    (hrank : (slsHomogeneousOperator A B T).rank =
      (slsRankConditionMatrix A B T S_x S_u hSx hSu).rank) :
    constrainedControllability A B T S_x S_u =
      constrainedControllability A B T
        (0 : Matrix (Fin 0) (Fin N_x × (Fin T × Fin N_x)) ℝ)
        (0 : Matrix (Fin 0) (Fin N_x × (Fin T × Fin N_u)) ℝ) := by
  obtain ⟨ϕ_u₀, hϕ_u₀⟩ := (isSLSInputFeasible_iff A B T S_x S_u).mp hfeas
  obtain ⟨_, _, hterm₀⟩ := (slsConstraintMatrix_mulVec_add_eq_zero_iff A B T S_x S_u ϕ_u₀).mp hϕ_u₀
  have hfeas₀ : IsSLSInputFeasible A B T
      (0 : Matrix (Fin 0) (Fin N_x × (Fin T × Fin N_x)) ℝ)
      (0 : Matrix (Fin 0) (Fin N_x × (Fin T × Fin N_u)) ℝ) :=
    (isSLSInputFeasible_zero_zero_iff A B T).mpr ⟨ϕ_u₀, hterm₀⟩
  rw [constrainedControllability_def, constrainedControllabilitySet_def,
    constrainedControllability_def, constrainedControllabilitySet_def]
  refine normalizedVolume_image_congr_off_coord_hyperplanes (A ^ T).toEuclideanLin fun x₀ hx₀ ↦ ?_
  simp only [Set.mem_ofPred_eq, hfeas, hfeas₀, true_and,
    constrainedControllabilityCost_eq_unconstrained_of_coord_ne_zero hSx hSu hfeas hrank hx₀]

/-- **Corollary 1 (`cor:rank_condition`, classical identity $Y_c^2 = V_c$)**: When `IsUnit A`,
`IsSLSInputFeasible`, and $\mathrm{rank}(Z_h) = \mathrm{rank}(Z_h H)$, the constrained
controllability satisfies $Y_c^2 = V_c = \det W_c(A, B, T)$. -/
theorem constrainedControllability_sq_eq_classical_of_rank_eq
    {A : Matrix (Fin N_x) (Fin N_x) ℝ} {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T : ℕ}
    {S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ}
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ}
    (hA : IsUnit A) (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u)
    (hfeas : IsSLSInputFeasible A B T S_x S_u)
    (hrank : (slsHomogeneousOperator A B T).rank =
      (slsRankConditionMatrix A B T S_x S_u hSx hSu).rank) :
    constrainedControllability A B T S_x S_u ^ 2 = classicalControllability A B T := by
  rw [constrainedControllability_eq_unconstrained_of_rank_eq hSx hSu hfeas hrank,
    constrainedControllability_zero_zero_sq A B T hA]

end OptimalityAndRankCondition

/-! ### Row-Separable Quadratic Objective for Tridiagonal Closed-Loop Maps (Remark 1) -/

section TridiagonalSeparability

/-- **Remark 1**: For a tridiagonal matrix $\phi_u \in \mathbb{R}^{(n + 2) \times (n + 2)}$
vanishing whenever $|j - i| > 1$, the squared Euclidean norm $\sum_j ((\phi_u x_0)_j)^2$
decomposes into two boundary two-neighbor terms and $n$ interior three-neighbor terms depending
only on adjacent entries of $x_0$. -/
theorem sum_sq_mulVec_tridiagonal {n : ℕ}
    (ϕ_u : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (x₀ : Fin (n + 2) → ℝ)
    (htri : ∀ j i : Fin (n + 2), 1 < |(j : ℤ) - (i : ℤ)| → ϕ_u j i = 0) :
    ∑ j : Fin (n + 2), ((ϕ_u *ᵥ x₀) j) ^ 2 =
      (ϕ_u 0 0 * x₀ 0 + ϕ_u 0 1 * x₀ 1) ^ 2 +
        (∑ m : Fin n,
          (ϕ_u m.succ.castSucc m.castSucc.castSucc * x₀ m.castSucc.castSucc +
            ϕ_u m.succ.castSucc m.succ.castSucc * x₀ m.succ.castSucc +
            ϕ_u m.succ.castSucc m.succ.succ * x₀ m.succ.succ) ^ 2) +
        (ϕ_u (Fin.last (n + 1)) (Fin.castSucc (Fin.last n)) * x₀ (Fin.castSucc (Fin.last n)) +
          ϕ_u (Fin.last (n + 1)) (Fin.last (n + 1)) * x₀ (Fin.last (n + 1))) ^ 2 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.castSucc_zero]
  congr 2
  · congr 1
    rw [mulVec, dotProduct,
      ← Finset.sum_subset (s₁ := {(0 : Fin (n + 2)), (1 : Fin (n + 2))}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair]
      intro h01
      have : (0 : ℕ) = 1 := by simpa [Fin.val_one'] using congrArg Fin.val h01
      omega
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, Fin.val_zero,
        Fin.val_one', Nat.mod_eq_of_lt (show 1 < n + 2 by omega)] at hi
      have hgt : 1 < |((0 : Fin (n + 2)) : ℤ) - (i : ℤ)| := by
        rw [Fin.val_zero, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg i.1)]
        exact_mod_cast (show 1 < i.1 by omega)
      rw [htri 0 i hgt, zero_mul]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    let a : Fin (n + 2) := m.castSucc.castSucc
    let b : Fin (n + 2) := m.succ.castSucc
    let c : Fin (n + 2) := m.succ.succ
    have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this
    have hac : a ≠ c := by intro h; have := congrArg Fin.val h; simp [a, c] at this; omega
    have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; simp [b, c] at this
    rw [mulVec, dotProduct, ← Finset.sum_subset (s₁ := {a, b, c}) (Finset.subset_univ _)]
    · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, a, b, c,
        Fin.val_castSucc, Fin.val_succ] at hi
      have hgt : 1 < |(b : ℤ) - (i : ℤ)| := by
        have hbval : (b : ℕ) = m.1 + 1 := by simp [b]
        rw [hbval, lt_abs]
        rcases lt_or_gt_of_ne hi.1 with hlt | hgt'
        · left; omega
        · rcases lt_or_gt_of_ne hi.2.1 with hlt2 | hgt2
          · omega
          · rcases lt_or_gt_of_ne hi.2.2 with hlt3 | hgt3
            · omega
            · right; omega
      rw [htri b i hgt, zero_mul]
  · let p : Fin (n + 2) := Fin.castSucc (Fin.last n)
    let q : Fin (n + 2) := Fin.last (n + 1)
    have hpq : p ≠ q := by intro h; have := congrArg Fin.val h; simp [p, q] at this
    rw [mulVec, dotProduct, ← Finset.sum_subset (s₁ := {p, q}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hpq]
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, p, q,
        Fin.val_castSucc, Fin.val_last] at hi
      have hi_lt := i.2
      have hgt : 1 < |(q : ℤ) - (i : ℤ)| := by
        have hqval : (q : ℕ) = n + 1 := by simp [q]
        rw [hqval, lt_abs]
        left; omega
      rw [htri q i hgt, zero_mul]

end TridiagonalSeparability

end Papers.arxiv_2403_18956
