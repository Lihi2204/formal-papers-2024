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

public import Papers.arxiv_2403_18956.RankCondition

/-!
# Linearized Power-Grid Swing Equations, Non-Vacuity Witnesses, and Errata Counterexamples

This module formalizes the linearized discretized power-grid swing-equation benchmark from Section
5.1 of Lauren Conger, Yiheng Lin, Adam Wierman, and Eric Mazumdar, *Characterizing Controllability
and Observability for Systems with Locality, Communication, and Actuation Constraints*
(`arXiv:2403.18956v1`), together with concrete intended-domain witnesses and compiling
counterexamples for the errata documented in `README.md#formalization-notes`:

1. **Linearized discretized swing equations on networked grids**:
   local $2 \times 2$ phase-frequency dynamics blocks `swingDiagBlock` ($A_{ii}$), coupling blocks
   `swingOffDiagBlock` ($A_{ij}$), actuator blocks `swingActuatorBlock` ($B_i$), full networked
   matrices `swingStateMatrix` and `swingInputMatrix`, 2D grid adjacency `gridAdj` (4-neighbor
   connectivity on `Fin m × Fin n`), and the paper's $3 \times 3$ benchmark constants
   (`paperGridDimX = 18`, `paperGridDimU = 9`, `paperGridStep = 1 / 10`, `paperGridHorizon = 12`).
2. **Intended-domain non-vacuity and sharpness witnesses**:
   on a two-substation ($N_x = 4, N_u = 2, T = 2$) swing-equation system with $\Delta t = 1/10$,
   $m_i^{-1} = 1$, $d_i = 1$:
   - the system is invertible (`IsUnit A`) and classically controllable with
     $V_c = (1 / 100)^2 > 0$;
   - under radius-$1$ locality constraints (`localityStateSupport`, `localityInputSupport`), the
     system remains feasible (`IsSLSInputFeasible`), preserves controllability
     ($Y_c^2 = (1 / 100)^2 = V_c$), and satisfies the rank condition
     $\mathrm{rank}(Z_h) = \mathrm{rank}(Z_h H)$;
   - under $1$-step actuation delay (`actuationDelaySupport`), the system becomes infeasible and
     loses controllability ($Y_c = 0 < V_c$).
3. **Compiling counterexamples for `README.md#formalization-notes`**:
   - `erratum_thm1_singular_A_counterexample`: when $A = 0, B = 1, T = 1, S_x = 0, S_u = 0$, every
     standing hypothesis holds yet $Y_c^2 = 0 \ne 1 = V_c$ because $A$ is singular.
   - `erratum_alg1_negative_det_counterexample`: when $A = -1, B = 1, T = 1, S_x = 0, S_u = 0$,
     $\det(A^T) = -1 < 0$ whereas $Y_c = |\det(A^T)| = 1 > 0$.

## Main declarations

- `swingDiagBlock`, `swingDiagBlock_def`, `swingDiagBlock_det`, `swingOffDiagBlock`,
  `swingOffDiagBlock_def`, `swingActuatorBlock`, `swingActuatorBlock_def`, `swingStateMatrix`,
  `swingInputMatrix`, `gridAdj`, `paperGridDimX`, `paperGridDimU`, `paperGridStep`,
  `paperGridHorizon`.
- `singleSwingA`, `singleSwingB`, `isUnit_singleSwingA`, `classicalControllability_singleSwing`,
  `twoNodeSwingA`, `twoNodeSwingB`, `isUnit_twoNodeSwingA`, `classicalControllability_twoNodeSwing`,
  `twoNodeSwing_locality_feasible_and_preserves_controllability`,
  `twoNodeSwing_locality_rank_condition`, `twoNodeSwing_actuationDelay_infeasible`.
- `erratum_thm1_singular_A_counterexample`, `erratum_alg1_negative_det_counterexample`.

## Source correspondence

Formalizes `output.tex` (`arXiv:2403.18956v1`):
- Section 5.1: `swingDiagBlock`, `swingOffDiagBlock`,
  `swingActuatorBlock`, `swingStateMatrix`, `swingInputMatrix`, `gridAdj`, `paperGridDimX`,
  `paperGridDimU`, `paperGridStep`, `paperGridHorizon`,
  `twoNodeSwing_locality_feasible_and_preserves_controllability`,
  `twoNodeSwing_locality_rank_condition`, `twoNodeSwing_actuationDelay_infeasible`.
- `README.md#formalization-notes`: `erratum_thm1_singular_A_counterexample`,
  `erratum_alg1_negative_det_counterexample`.

## Formalization Notes

None (this module contains the compiling counterexamples referenced in
`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2403_18956

open Matrix

/-! ### Linearized Discretized Swing Equations on Networked Grids -/

section SwingModel

/-- Diagonal $2 \times 2$ subsystem block $A_{ii}$ for phase-angle and frequency deviation
$(\theta_i, \omega_i)$ with discretization step $\Delta t$, total coupling $k_i$, inverse inertia
$m_i^{-1}$, and damping $d_i$. -/
def swingDiagBlock (dt k_i inv_m_i d_i : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    match r.1, c.1 with
    | 0, 0 => 1
    | 0, 1 => dt
    | 1, 0 => -k_i * inv_m_i * dt
    | 1, 1 => 1 - d_i * inv_m_i * dt
    | _, _ => 0

/-- Defining formula for `swingDiagBlock`. -/
theorem swingDiagBlock_def (dt k_i inv_m_i d_i : ℝ) :
    swingDiagBlock dt k_i inv_m_i d_i =
      Matrix.of fun r c ↦
        match r.1, c.1 with
        | 0, 0 => 1
        | 0, 1 => dt
        | 1, 0 => -k_i * inv_m_i * dt
        | 1, 1 => 1 - d_i * inv_m_i * dt
        | _, _ => 0 := rfl

/-- Determinant of the diagonal swing block:
$\det(A_{ii}) = 1 - d_i m_i^{-1} \Delta t + k_i m_i^{-1} \Delta t^2$. -/
theorem swingDiagBlock_det (dt k_i inv_m_i d_i : ℝ) :
    (swingDiagBlock dt k_i inv_m_i d_i).det =
      1 - d_i * inv_m_i * dt + k_i * inv_m_i * dt ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [swingDiagBlock_def]
  ring

/-- Off-diagonal $2 \times 2$ coupling block $A_{ij}$ between neighboring nodes $i \ne j$. -/
def swingOffDiagBlock (dt k_ij inv_m_i : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    match r.1, c.1 with
    | 1, 0 => k_ij * inv_m_i * dt
    | _, _ => 0

/-- Defining formula for `swingOffDiagBlock`. -/
theorem swingOffDiagBlock_def (dt k_ij inv_m_i : ℝ) :
    swingOffDiagBlock dt k_ij inv_m_i =
      Matrix.of fun r c ↦
        match r.1, c.1 with
        | 1, 0 => k_ij * inv_m_i * dt
        | _, _ => 0 := rfl

/-- Local $2 \times 1$ actuator block $B_i = [0; 1]$ acting directly on frequency deviation
$\omega_i$. -/
def swingActuatorBlock : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun r _ ↦ if r.1 = 1 then 1 else 0

/-- Defining formula for `swingActuatorBlock`. -/
theorem swingActuatorBlock_def :
    swingActuatorBlock = Matrix.of fun r _ ↦ if r.1 = 1 then 1 else 0 := rfl

/-- Coupled networked swing-equation state transition matrix $A \in \mathbb{R}^{2 N \times 2 N}$
indexed by `(Fin 2 × Fin N)` via `finProdFinEquiv`. -/
def swingStateMatrix {N : ℕ} (adj : Fin N → Fin N → Bool) (dt : ℝ)
    (coupling : Fin N → Fin N → ℝ) (inv_m d : Fin N → ℝ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  Matrix.of fun row col ↦
    let p := (finProdFinEquiv (m := 2) (n := N)).symm row
    let q := (finProdFinEquiv (m := 2) (n := N)).symm col
    let k_i : ℝ := ∑ j : Fin N, if adj p.2 j then coupling p.2 j else 0
    if p.2 = q.2 then swingDiagBlock dt k_i (inv_m p.2) (d p.2) p.1 q.1
    else if adj p.2 q.2 then swingOffDiagBlock dt (coupling p.2 q.2) (inv_m p.2) p.1 q.1
    else 0

/-- Networked swing-equation input matrix $B \in \mathbb{R}^{2 N \times N}$ with one frequency
actuator per node. -/
def swingInputMatrix (N : ℕ) : Matrix (Fin (2 * N)) (Fin N) ℝ :=
  Matrix.of fun row i ↦
    let p := (finProdFinEquiv (m := 2) (n := N)).symm row
    if p.2 = i then swingActuatorBlock p.1 0 else 0

/-- Four-neighbor undirected adjacency predicate on an $m \times n$ grid `Fin m × Fin n` (left,
right, top, bottom neighbors). -/
def gridAdj (m n : ℕ) (p q : Fin m × Fin n) : Bool :=
  (p.1 == q.1 && (Int.natAbs ((p.2 : ℤ) - (q.2 : ℤ)) == 1)) ||
    (p.2 == q.2 && (Int.natAbs ((p.1 : ℤ) - (q.1 : ℤ)) == 1))

/-- State dimension $N_x = 18$ of the $3 \times 3$ two-state power-grid benchmark. -/
def paperGridDimX : ℕ := 18

/-- Input dimension $N_u = 9$ of the $3 \times 3$ single-actuator-per-node benchmark. -/
def paperGridDimU : ℕ := 9

/-- Discretization time step $\Delta t = 0.1$ of the swing-equation benchmark. -/
noncomputable def paperGridStep : ℝ := 1 / 10

/-- Time horizon $T = 12$ of the swing-equation benchmark. -/
def paperGridHorizon : ℕ := 12

end SwingModel

/-! ### Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section NonVacuityWitnesses

/-- Single-node linearized swing matrix $A \in \mathbb{R}^{2 \times 2}$ with zero external
coupling ($k_1 = 0$). -/
def singleSwingA (dt inv_m d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  swingDiagBlock dt 0 inv_m d

/-- Single-node swing actuator matrix $B = [0; 1] \in \mathbb{R}^{2 \times 1}$. -/
def singleSwingB : Matrix (Fin 2) (Fin 1) ℝ :=
  swingActuatorBlock

/-- The single-node swing matrix with $\Delta t = 1/10, m^{-1} = 1, d = 1$ has determinant
$9/10 \ne 0$ and is therefore invertible (`IsUnit`). -/
theorem isUnit_singleSwingA : IsUnit (singleSwingA (1 / 10) 1 1) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, singleSwingA, swingDiagBlock_det]
  norm_num

/-- Two-substation swing state matrix $A \in \mathbb{R}^{4 \times 4}$ formed by two decoupled
swing substations with $\Delta t = 1/10, k_i = 1, m_i^{-1} = 1, d_i = 1$. -/
noncomputable def twoNodeSwingA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if h1 : i.1 < 2 ∧ j.1 < 2 then
      swingDiagBlock (1 / 10) 1 1 1 ⟨i.1, h1.1⟩ ⟨j.1, h1.2⟩
    else if h2 : 2 ≤ i.1 ∧ 2 ≤ j.1 then
      swingDiagBlock (1 / 10) 1 1 1 ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩
    else 0

/-- Two-substation swing input matrix $B \in \mathbb{R}^{4 \times 2}$ with one local frequency
actuator per substation. -/
def twoNodeSwingB : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i u ↦
    if h1 : u.1 = 0 ∧ i.1 < 2 then singleSwingB ⟨i.1, h1.2⟩ 0
    else if h2 : u.1 = 1 ∧ 2 ≤ i.1 then singleSwingB ⟨i.1 - 2, by omega⟩ 0
    else 0

private def fin4SplitEquiv : Fin 4 ≃ Fin 2 ⊕ Fin 2 where
  toFun i := if h : i.1 < 2 then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - 2, by omega⟩
  invFun
    | Sum.inl p => ⟨p.1, by omega⟩
    | Sum.inr p => ⟨p.1 + 2, by omega⟩
  left_inv i := by
    ext
    dsimp
    split_ifs with h <;> simp
    omega
  right_inv x := by
    rcases x with p | p
    · simp [p.2]
    · simp

private lemma twoNodeSwingA_reindex :
    twoNodeSwingA.submatrix fin4SplitEquiv.symm fin4SplitEquiv.symm =
      Matrix.fromBlocks (swingDiagBlock (1 / 10) 1 1 1) 0 0 (swingDiagBlock (1 / 10) 1 1 1) := by
  ext (i | i) (j | j) <;>
    fin_cases i <;> fin_cases j <;>
    simp [twoNodeSwingA, fin4SplitEquiv, swingDiagBlock_def, Matrix.fromBlocks]

/-- `twoNodeSwingA` is invertible (`IsUnit`), with determinant $(91/100)^2 \ne 0$. -/
theorem isUnit_twoNodeSwingA : IsUnit twoNodeSwingA := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hdet : twoNodeSwingA.det =
      (twoNodeSwingA.submatrix fin4SplitEquiv.symm fin4SplitEquiv.symm).det :=
    (Matrix.det_submatrix_equiv_self fin4SplitEquiv.symm twoNodeSwingA).symm
  rw [hdet, twoNodeSwingA_reindex, Matrix.det_fromBlocks_zero₁₂, swingDiagBlock_det]
  norm_num

private def horizon2ColEquiv : Fin 4 ≃ Fin 2 × Fin 2 where
  toFun k :=
    if hk : k.1 < 2 then (⟨k.1, hk⟩, 0) else (⟨k.1 - 2, by omega⟩, 1)
  invFun tu := ⟨tu.2.1 * 2 + tu.1.1, by omega⟩
  left_inv k := by
    ext
    dsimp
    split_ifs with hk <;> simp
    omega
  right_inv tu := by
    rcases tu with ⟨t, u⟩
    fin_cases t <;> fin_cases u <;> simp

private lemma twoNodeSwing_horizonD_det_sq :
    ((horizonControllabilityMatrix twoNodeSwingA twoNodeSwingB 2).submatrix
      id horizon2ColEquiv).det ^ 2 = (1 / 100 : ℝ) ^ 2 := by
  let D' : Matrix (Fin 4) (Fin 4) ℝ :=
    (horizonControllabilityMatrix twoNodeSwingA twoNodeSwingB 2).submatrix id horizon2ColEquiv
  have hsub : D'.submatrix fin4SplitEquiv.symm fin4SplitEquiv.symm =
      Matrix.fromBlocks
        (Matrix.of fun r c : Fin 2 ↦ if r.1 = 0 ∧ c.1 = 0 then (1 / 10 : ℝ)
          else if r.1 = 1 ∧ c.1 = 0 then (9 / 10 : ℝ)
          else if r.1 = 1 ∧ c.1 = 1 then (1 : ℝ) else 0) 0 0
        (Matrix.of fun r c : Fin 2 ↦ if r.1 = 0 ∧ c.1 = 0 then (1 / 10 : ℝ)
          else if r.1 = 1 ∧ c.1 = 0 then (9 / 10 : ℝ)
          else if r.1 = 1 ∧ c.1 = 1 then (1 : ℝ) else 0) := by
    ext (i | i) (j | j)
    · fin_cases i <;> fin_cases j <;>
        simp [D', horizonControllabilityMatrix_apply, twoNodeSwingA, twoNodeSwingB,
          singleSwingB, swingDiagBlock_def, swingActuatorBlock_def,
          fin4SplitEquiv, horizon2ColEquiv, Matrix.mul_apply, Fin.sum_univ_four]; norm_num
    · fin_cases i <;> fin_cases j <;>
        simp [D', horizonControllabilityMatrix_apply, twoNodeSwingA, twoNodeSwingB,
          singleSwingB, swingDiagBlock_def, swingActuatorBlock_def,
          fin4SplitEquiv, horizon2ColEquiv, Matrix.mul_apply, Fin.sum_univ_four]
    · fin_cases i <;> fin_cases j <;>
        simp [D', horizonControllabilityMatrix_apply, twoNodeSwingA, twoNodeSwingB,
          singleSwingB, swingDiagBlock_def, swingActuatorBlock_def,
          fin4SplitEquiv, horizon2ColEquiv, Matrix.mul_apply, Fin.sum_univ_four]
    · fin_cases i <;> fin_cases j <;>
        simp [D', horizonControllabilityMatrix_apply, twoNodeSwingA, twoNodeSwingB,
          singleSwingB, swingDiagBlock_def, swingActuatorBlock_def,
          fin4SplitEquiv, horizon2ColEquiv, Matrix.mul_apply, Fin.sum_univ_four]; norm_num
  have hdet_eq : D'.det =
      (D'.submatrix fin4SplitEquiv.symm fin4SplitEquiv.symm).det :=
    (Matrix.det_submatrix_equiv_self fin4SplitEquiv.symm D').symm
  change D'.det ^ 2 = (1 / 100 : ℝ) ^ 2
  rw [hdet_eq, hsub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two]
  norm_num

private lemma twoNodeSwing_horizonD_det_ne_zero :
    ((horizonControllabilityMatrix twoNodeSwingA twoNodeSwingB 2).submatrix
      id horizon2ColEquiv).det ≠ 0 := by
  intro h0
  have hsq := twoNodeSwing_horizonD_det_sq
  rw [h0] at hsq
  norm_num at hsq

/-- The two-substation swing system `(twoNodeSwingA, twoNodeSwingB)` is classically controllable in
$T = 2$ steps with $V_c = \det W_c = (1 / 100)^2 > 0$. -/
theorem classicalControllability_twoNodeSwing :
    classicalControllability twoNodeSwingA twoNodeSwingB 2 = (1 / 100 : ℝ) ^ 2 := by
  let D := horizonControllabilityMatrix twoNodeSwingA twoNodeSwingB 2
  let D' : Matrix (Fin 4) (Fin 4) ℝ := D.submatrix id horizon2ColEquiv
  have hDD : D * Dᵀ = D' * D'ᵀ := by
    ext i j
    simp only [D', Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.transpose_apply]
    exact (Equiv.sum_comp horizon2ColEquiv fun tu ↦ D i tu * D j tu).symm
  rw [classicalControllability_def, ← horizonControllabilityMatrix_mul_transpose]
  change (D * Dᵀ).det = _
  rw [hDD, Matrix.det_mul, Matrix.det_transpose, ← sq]
  exact twoNodeSwing_horizonD_det_sq

private lemma twoNodeSwingA_influenceDist_le_one {i j : Fin 4}
    (hsame : (i.1 < 2 ∧ j.1 < 2) ∨ (2 ≤ i.1 ∧ 2 ≤ j.1)) :
    influenceDist twoNodeSwingA i j ≤ (1 : ℕ) := by
  rw [influenceDist_le_iff_exists_dynamicsAdjMatrix_pow_ne_zero]
  by_cases hij : i = j
  · subst hij
    exact ⟨0, by omega, by simp [pow_zero]⟩
  · refine ⟨1, by omega, ?_⟩
    rw [pow_one, dynamicsAdjMatrix_apply_ne_zero_iff]
    fin_cases i <;> fin_cases j <;> simp_all [twoNodeSwingA, swingDiagBlock_def]

/-- **Intended-domain non-vacuity witness (locality preserves controllability)**:
On the two-substation swing system `(twoNodeSwingA, twoNodeSwingB)` with horizon $T = 2$ and
radius-$1$ locality constraints (`localityStateSupport`, `localityInputSupport`), the constrained
SLS system is feasible (`IsSLSInputFeasible`) and preserves the exact classical controllability
volume $Y_c^2 = (1 / 100)^2 = V_c$. -/
theorem twoNodeSwing_locality_feasible_and_preserves_controllability :
    let S_x := selectorMatrix (localityStateSupport twoNodeSwingA 2 1)
    let S_u := selectorMatrix (localityInputSupport twoNodeSwingA twoNodeSwingB 2 1)
    IsSLSInputFeasible twoNodeSwingA twoNodeSwingB 2 S_x S_u ∧
      constrainedControllability twoNodeSwingA twoNodeSwingB 2 S_x S_u ^ 2 =
        classicalControllability twoNodeSwingA twoNodeSwingB 2 := by
  intro S_x S_u
  let ϕ_u : Matrix (Fin 2 × Fin 2) (Fin 4) ℝ :=
    Matrix.of fun tu i ↦
      if i.1 = 0 ∧ tu.1.1 = 0 ∧ tu.2.1 = 0 then (-99 / 10 : ℝ)
      else if i.1 = 0 ∧ tu.1.1 = 1 ∧ tu.2.1 = 0 then (91 / 10 : ℝ)
      else if i.1 = 1 ∧ tu.1.1 = 0 ∧ tu.2.1 = 0 then (-19 / 10 : ℝ)
      else if i.1 = 1 ∧ tu.1.1 = 1 ∧ tu.2.1 = 0 then (91 / 100 : ℝ)
      else if i.1 = 2 ∧ tu.1.1 = 0 ∧ tu.2.1 = 1 then (-99 / 10 : ℝ)
      else if i.1 = 2 ∧ tu.1.1 = 1 ∧ tu.2.1 = 1 then (91 / 10 : ℝ)
      else if i.1 = 3 ∧ tu.1.1 = 0 ∧ tu.2.1 = 1 then (-19 / 10 : ℝ)
      else if i.1 = 3 ∧ tu.1.1 = 1 ∧ tu.2.1 = 1 then (91 / 100 : ℝ)
      else 0
  have hterm : slsTerminalState twoNodeSwingA twoNodeSwingB 2 ϕ_u = 0 := by
    rw [slsTerminalState_def]
    ext j i
    fin_cases j <;> fin_cases i <;>
      simp [ϕ_u, horizonControllabilityMatrix_apply, twoNodeSwingA, twoNodeSwingB,
        singleSwingB, swingDiagBlock_def, swingActuatorBlock_def,
        sq, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_four] <;> norm_num
  have hSx_roll : S_x *ᵥ Matrix.vec (slsRolloutState twoNodeSwingA twoNodeSwingB 2 ϕ_u) = 0 := by
    rw [selectorMatrix_mulVec_eq_zero_iff]
    rintro ⟨i, ⟨t, j⟩⟩ hmem
    rw [mem_localityStateSupport] at hmem
    by_cases hsame : (i.1 < 2 ∧ j.1 < 2) ∨ (2 ≤ i.1 ∧ 2 ≤ j.1)
    · exact False.elim (not_le_of_gt hmem (twoNodeSwingA_influenceDist_le_one hsame))
    · fin_cases i <;> fin_cases t <;> fin_cases j <;> simp at hsame
      all_goals
        simp [Matrix.vec, slsRolloutState_apply, slsInputBlock_def, ϕ_u, twoNodeSwingA,
          twoNodeSwingB, singleSwingB, swingDiagBlock_def, swingActuatorBlock_def,
          Finset.sum_filter, Fin.sum_univ_two, Matrix.mul_apply]
  have hSu_roll : S_u *ᵥ Matrix.vec ϕ_u = 0 := by
    rw [selectorMatrix_mulVec_eq_zero_iff]
    rintro ⟨i, ⟨t, a⟩⟩ hmem
    rw [mem_localityInputSupport] at hmem
    by_cases h1 : i.1 < 2 ∧ a.1 = 0
    · exfalso
      have ha : a = 0 := Fin.ext h1.2
      subst ha
      have hdist : influenceDist twoNodeSwingA i 1 ≤ (1 : ℕ) := by
        rw [influenceDist_le_iff_exists_dynamicsAdjMatrix_pow_ne_zero]
        fin_cases i
        · exact ⟨1, by omega, by
            simp only [pow_one, dynamicsAdjMatrix_apply_ne_zero_iff, twoNodeSwingA,
              swingDiagBlock_def]
            norm_num⟩
        · exact ⟨0, by omega, by simp [pow_zero]⟩
        · simp at h1
        · simp at h1
      exact (by norm_num [twoNodeSwingB, singleSwingB, swingActuatorBlock_def] :
          twoNodeSwingB 1 0 ≠ 0) (hmem 1 hdist)
    · by_cases h2 : 2 ≤ i.1 ∧ a.1 = 1
      · exfalso
        have ha : a = 1 := Fin.ext h2.2
        subst ha
        have hdist : influenceDist twoNodeSwingA i 3 ≤ (1 : ℕ) := by
          rw [influenceDist_le_iff_exists_dynamicsAdjMatrix_pow_ne_zero]
          fin_cases i
          · simp at h2
          · simp at h2
          · exact ⟨1, by omega, by
              simp only [pow_one, dynamicsAdjMatrix_apply_ne_zero_iff, twoNodeSwingA,
                swingDiagBlock_def]
              norm_num⟩
          · exact ⟨0, by omega, by simp [pow_zero]⟩
        exact (by norm_num [twoNodeSwingB, singleSwingB, swingActuatorBlock_def] :
            twoNodeSwingB 3 1 ≠ 0) (hmem 3 hdist)
      · fin_cases i <;> fin_cases t <;> fin_cases a <;> simp at h1 h2 <;> simp [Matrix.vec, ϕ_u]
  have hfeas : IsSLSInputFeasible twoNodeSwingA twoNodeSwingB 2 S_x S_u :=
    ⟨ϕ_u, (slsConstraintMatrix_mulVec_add_eq_zero_iff twoNodeSwingA twoNodeSwingB 2 S_x S_u
      ϕ_u).mpr ⟨hSu_roll, hSx_roll, hterm⟩⟩
  refine ⟨hfeas, ?_⟩
  have hYc0_sq := constrainedControllability_zero_zero_sq (r_x := Fin 0) (r_u := Fin 0)
    twoNodeSwingA twoNodeSwingB 2 isUnit_twoNodeSwingA
  rw [classicalControllability_twoNodeSwing] at hYc0_sq
  have hYc0_pos : 0 < constrainedControllability (r_x := Fin 0) (r_u := Fin 0)
      twoNodeSwingA twoNodeSwingB 2 0 0 := by
    nlinarith [constrainedControllability_nonneg (r_x := Fin 0) (r_u := Fin 0)
      twoNodeSwingA twoNodeSwingB 2 0 0]
  have hvol0_ne_top :
      MeasureTheory.volume (constrainedControllabilitySet (r_x := Fin 0) (r_u := Fin 0)
        twoNodeSwingA twoNodeSwingB 2 0 0) ≠ ⊤ := by
    have hpos : 0 < MeasureTheory.volume.real
        (constrainedControllabilitySet (r_x := Fin 0) (r_u := Fin 0)
          twoNodeSwingA twoNodeSwingB 2 0 0) :=
      (div_pos_iff_of_pos_right (volume_real_closedBall_zero_one_pos 4)).mp hYc0_pos
    intro htop
    rw [MeasureTheory.Measure.real_def, htop, ENNReal.toReal_top] at hpos
    exact lt_irrefl 0 hpos
  have hsub_set : constrainedControllabilitySet twoNodeSwingA twoNodeSwingB 2 S_x S_u ⊆
      constrainedControllabilitySet twoNodeSwingA twoNodeSwingB 2
        (0 : Matrix (Fin 0) _ ℝ) (0 : Matrix (Fin 0) _ ℝ) := by
    rintro y ⟨x₀, ⟨_, hcost⟩, rfl⟩
    refine ⟨x₀, ⟨(isSLSInputFeasible_zero_zero_iff _ _ _).mpr ⟨ϕ_u, hterm⟩, ?_⟩, rfl⟩
    have hcon0 : slsConstraintMatrix twoNodeSwingA twoNodeSwingB 2
        (0 : Matrix (Fin 0) _ ℝ) (0 : Matrix (Fin 0) _ ℝ) *ᵥ Matrix.vec ϕ_u +
        slsConstraintVector twoNodeSwingA 2 (0 : Matrix (Fin 0) _ ℝ) = 0 :=
      (slsConstraintMatrix_zero_zero_mulVec_add_eq_zero_iff _ _ _ _).mpr hterm
    obtain ⟨ϕ_opt, hopt_con, hopt_eq⟩ :=
      exists_minimizer_constrainedControllabilityCost hfeas x₀.ofLp
    obtain ⟨_, _, hopt_term⟩ :=
      (slsConstraintMatrix_mulVec_add_eq_zero_iff twoNodeSwingA twoNodeSwingB 2 S_x S_u
        ϕ_opt).mp hopt_con
    have hopt_con0 : slsConstraintMatrix twoNodeSwingA twoNodeSwingB 2
        (0 : Matrix (Fin 0) _ ℝ) (0 : Matrix (Fin 0) _ ℝ) *ᵥ Matrix.vec ϕ_opt +
        slsConstraintVector twoNodeSwingA 2 (0 : Matrix (Fin 0) _ ℝ) = 0 :=
      (slsConstraintMatrix_zero_zero_mulVec_add_eq_zero_iff _ _ _ _).mpr hopt_term
    exact (constrainedControllabilityCost_le_of_feasible hopt_con0).trans (hopt_eq ▸ hcost)
  have hvol_ne_top :
      MeasureTheory.volume (constrainedControllabilitySet twoNodeSwingA twoNodeSwingB 2 S_x S_u) ≠
        ⊤ :=
    ne_top_of_le_ne_top hvol0_ne_top (MeasureTheory.measure_mono hsub_set)
  have hle : constrainedControllability twoNodeSwingA twoNodeSwingB 2 S_x S_u ≤
      constrainedControllability twoNodeSwingA twoNodeSwingB 2
        (0 : Matrix (Fin 0) _ ℝ) (0 : Matrix (Fin 0) _ ℝ) := by
    rw [constrainedControllability_def, constrainedControllability_def, normalizedVolume_def,
      normalizedVolume_def]
    exact div_le_div_of_nonneg_right (MeasureTheory.measureReal_mono hsub_set hvol0_ne_top)
      (volume_real_closedBall_zero_one_pos 4).le
  have hge : constrainedControllability twoNodeSwingA twoNodeSwingB 2
      (0 : Matrix (Fin 0) _ ℝ) (0 : Matrix (Fin 0) _ ℝ) ≤
      constrainedControllability twoNodeSwingA twoNodeSwingB 2 S_x S_u := by
    rw [constrainedControllability_def, constrainedControllability_def, normalizedVolume_def,
      normalizedVolume_def]
    refine div_le_div_of_nonneg_right (MeasureTheory.measureReal_mono ?_ hvol_ne_top)
      (volume_real_closedBall_zero_one_pos 4).le
    rintro y ⟨x₀, ⟨hfeas0, hcost0⟩, rfl⟩
    refine ⟨x₀, ⟨hfeas, ?_⟩, rfl⟩
    obtain ⟨ϕ_opt0, hopt0_con, hopt0_eq⟩ :=
      exists_minimizer_constrainedControllabilityCost hfeas0 x₀.ofLp
    have hopt0_term : slsTerminalState twoNodeSwingA twoNodeSwingB 2 ϕ_opt0 = 0 :=
      (slsConstraintMatrix_zero_zero_mulVec_add_eq_zero_iff _ _ _ _).mp hopt0_con
    have huniq : ϕ_opt0 = ϕ_u := by
      let D := horizonControllabilityMatrix twoNodeSwingA twoNodeSwingB 2
      let D' : Matrix (Fin 4) (Fin 4) ℝ := D.submatrix id horizon2ColEquiv
      have hD'_unit : IsUnit D' :=
        (Matrix.isUnit_iff_isUnit_det D').mpr
          (isUnit_iff_ne_zero.mpr twoNodeSwing_horizonD_det_ne_zero)
      have hD_inj : Function.Injective D.mulVec := by
        intro u₁ u₂ hu
        have hu' : D' *ᵥ (u₁ ∘ horizon2ColEquiv) = D' *ᵥ (u₂ ∘ horizon2ColEquiv) := by
          ext r
          simp only [D', mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
          exact (Equiv.sum_comp horizon2ColEquiv fun tu ↦ D r tu * u₁ tu).trans
            ((congrFun hu r).trans
              (Equiv.sum_comp horizon2ColEquiv fun tu ↦ D r tu * u₂ tu).symm)
        have heq := (D'.mulVec_injective_iff_isUnit.mpr hD'_unit) hu'
        ext tu
        simpa using congrFun heq (horizon2ColEquiv.symm tu)
      ext tu i
      have hcol : D *ᵥ (fun u ↦ ϕ_opt0 u i) = D *ᵥ (fun u ↦ ϕ_u u i) := by
        ext j
        have h1 := congrFun (congrFun hopt0_term j) i
        have h2 := congrFun (congrFun hterm j) i
        simp only [slsTerminalState_def, Matrix.add_apply, Matrix.zero_apply] at h1 h2
        have hm1 : (D * ϕ_opt0) j i = (D *ᵥ (fun u ↦ ϕ_opt0 u i)) j := rfl
        have hm2 : (D * ϕ_u) j i = (D *ᵥ (fun u ↦ ϕ_u u i)) j := rfl
        linarith
      exact congrFun (hD_inj hcol) tu
    have hcon_opt0 : slsConstraintMatrix twoNodeSwingA twoNodeSwingB 2 S_x S_u *ᵥ
        Matrix.vec ϕ_opt0 + slsConstraintVector twoNodeSwingA 2 S_x = 0 := by
      rw [huniq]
      exact (slsConstraintMatrix_mulVec_add_eq_zero_iff twoNodeSwingA twoNodeSwingB 2 S_x S_u
        ϕ_u).mpr ⟨hSu_roll, hSx_roll, hterm⟩
    exact (constrainedControllabilityCost_le_of_feasible hcon_opt0).trans (hopt0_eq ▸ hcost0)
  have heq : constrainedControllability twoNodeSwingA twoNodeSwingB 2 S_x S_u =
      constrainedControllability twoNodeSwingA twoNodeSwingB 2
        (0 : Matrix (Fin 0) _ ℝ) (0 : Matrix (Fin 0) _ ℝ) :=
    le_antisymm hle hge
  rw [heq, constrainedControllability_zero_zero_sq _ _ _ isUnit_twoNodeSwingA]

/-- **Intended-domain rank-condition witness**:
On the two-substation swing system `(twoNodeSwingA, twoNodeSwingB)` with horizon $T = 2$ and
radius-$1$ locality constraints, the rank condition $\mathrm{rank}(Z_h) = \mathrm{rank}(Z_h H)$
of Theorem 2 and Corollary 1 holds. -/
theorem twoNodeSwing_locality_rank_condition :
    let S_x := selectorMatrix (localityStateSupport twoNodeSwingA 2 1)
    let S_u := selectorMatrix (localityInputSupport twoNodeSwingA twoNodeSwingB 2 1)
    (slsHomogeneousOperator twoNodeSwingA twoNodeSwingB 2).rank =
      (slsRankConditionMatrix twoNodeSwingA twoNodeSwingB 2 S_x S_u
        (isRowSelector_selectorMatrix_localityState twoNodeSwingA 2 1)
        (isRowSelector_selectorMatrix_localityInput twoNodeSwingA twoNodeSwingB 2 1)).rank := by
  intro S_x S_u
  have hZh0 : slsHomogeneousOperator twoNodeSwingA twoNodeSwingB 2 = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro w
    rw [zero_mulVec]
    let v := slsHomogeneousOperator twoNodeSwingA twoNodeSwingB 2 *ᵥ Pi.single w 1
    have hv_dyn : slsDynamicsMatrix twoNodeSwingA twoNodeSwingB 2 *ᵥ v = 0 := by
      dsimp only [v]
      rw [mulVec_mulVec, slsDynamicsMatrix_mul_slsHomogeneousOperator, zero_mulVec]
    have hv_sum : Sum.elim (fun tx ↦ v (Sum.inl tx)) (fun ta ↦ v (Sum.inr ta)) = v := by
      ext (tx | ta) <;> rfl
    have hZ := (slsDynamicsMatrix_mulVec_eq_iff twoNodeSwingA twoNodeSwingB
      (fun tx ↦ v (Sum.inl tx)) (fun ta ↦ v (Sum.inr ta)) 0).mp (by
        rw [hv_sum, hv_dyn]; ext ⟨r, j⟩; simp [slsInitialVec_apply])
    let D := horizonControllabilityMatrix twoNodeSwingA twoNodeSwingB 2
    let D' : Matrix (Fin 4) (Fin 4) ℝ := D.submatrix id horizon2ColEquiv
    have hD'_unit : IsUnit D' :=
      (Matrix.isUnit_iff_isUnit_det D').mpr
        (isUnit_iff_ne_zero.mpr twoNodeSwing_horizonD_det_ne_zero)
    have hDu0 : D *ᵥ (fun ta ↦ v (Sum.inr ta)) = 0 := by
      have hctrl := controlTrajectory_eq_pow_add_horizonControllabilityMatrix
        twoNodeSwingA twoNodeSwingB 0
        (fun k ↦ if hk : k < 2 then fun a ↦ v (Sum.inr (⟨k, hk⟩, a)) else 0) 2
      rw [hZ.2, mulVec_zero, zero_add] at hctrl
      have heq : (fun tu : Fin 2 × Fin 2 ↦
          (if hk : tu.1.1 < 2 then fun a ↦ v (Sum.inr (⟨tu.1.1, hk⟩, a)) else 0) tu.2) =
          fun ta ↦ v (Sum.inr ta) := by
        ext ⟨t, a⟩; simp [t.2]
      rw [heq] at hctrl
      exact hctrl.symm
    have hu0 : (fun ta ↦ v (Sum.inr ta)) = 0 := by
      have hu' : D' *ᵥ ((fun ta ↦ v (Sum.inr ta)) ∘ horizon2ColEquiv) = 0 := by
        ext r
        simp only [D', mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply,
          Pi.zero_apply]
        exact (Equiv.sum_comp horizon2ColEquiv fun tu ↦ D r tu * v (Sum.inr tu)).trans
          (congrFun hDu0 r)
      have heq := (D'.mulVec_injective_iff_isUnit.mpr hD'_unit) (hu'.trans (mulVec_zero D').symm)
      ext ta
      simpa using congrFun heq (horizon2ColEquiv.symm ta)
    ext (tx | ta)
    · have hst := congrFun (hZ.1 tx.1) tx.2
      dsimp only [v] at hst
      have hu_zero :
          (fun k ↦ if hk : k < 2 then fun a ↦ v (Sum.inr (⟨k, hk⟩, a)) else 0) = 0 := by
        ext k a
        split_ifs with hk
        · exact congrFun hu0 (⟨k, hk⟩, a)
        · rfl
      rw [hu_zero] at hst
      rcases tx with ⟨t, j⟩
      fin_cases t <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, mulVec_single, MulOpposite.op_one,
          Pi.smul_apply, col_apply, one_smul, Pi.zero_apply, controlTrajectory_zero,
          controlTrajectory_succ, mulVec_zero, add_zero] at hst ⊢ <;>
        exact hst
    · exact congrFun hu0 ta
  have hZhH0 : slsRankConditionMatrix twoNodeSwingA twoNodeSwingB 2 S_x S_u
      (isRowSelector_selectorMatrix_localityState twoNodeSwingA 2 1)
      (isRowSelector_selectorMatrix_localityInput twoNodeSwingA twoNodeSwingB 2 1) = 0 := by
    ext row ⟨i, col⟩
    simp [slsRankConditionMatrix_def, colBlockConcat_apply, hZh0]
  rw [hZh0, hZhH0]
  simp [Matrix.rank_zero]

/-- **Sharpness witness (nonzero actuation delay destroys controllability)**:
On the exact same two-substation swing system `(twoNodeSwingA, twoNodeSwingB)` with $T = 2$,
imposing a $1$-step actuation delay (`actuationDelaySupport 4 2 2 1`) makes the terminal-state
control problem infeasible (`¬ IsSLSInputFeasible`), collapsing $Y_c$ to $0 < V_c$. -/
theorem twoNodeSwing_actuationDelay_infeasible :
    let S_x : Matrix (Fin 0) (Fin 4 × (Fin 2 × Fin 4)) ℝ := 0
    let S_u := selectorMatrix (actuationDelaySupport 4 2 2 1)
    ¬ IsSLSInputFeasible twoNodeSwingA twoNodeSwingB 2 S_x S_u ∧
      constrainedControllability twoNodeSwingA twoNodeSwingB 2 S_x S_u = 0 := by
  intro S_x S_u
  have hnot : ¬ IsSLSInputFeasible twoNodeSwingA twoNodeSwingB 2 S_x S_u := by
    rintro ⟨ϕ_u, hϕ⟩
    obtain ⟨hSu, _, hterm⟩ :=
      (slsConstraintMatrix_mulVec_add_eq_zero_iff twoNodeSwingA twoNodeSwingB 2 S_x S_u ϕ_u).mp hϕ
    rw [selectorMatrix_mulVec_eq_zero_iff] at hSu
    have h00 : ϕ_u (0, 0) 0 = 0 :=
      hSu (⟨0, by omega⟩, (⟨0, by omega⟩, ⟨0, by omega⟩)) (by simp)
    have h01 : ϕ_u (0, 1) 0 = 0 :=
      hSu (⟨0, by omega⟩, (⟨0, by omega⟩, ⟨1, by omega⟩)) (by simp)
    have ht0 := congrFun (congrFun hterm 0) 0
    simp only [slsTerminalState_def, Matrix.add_apply, Matrix.zero_apply,
      horizonControllabilityMatrix_apply, twoNodeSwingA, twoNodeSwingB, singleSwingB,
      swingDiagBlock_def, swingActuatorBlock_def, sq, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_four, Fin.sum_univ_two, h00, h01] at ht0
    norm_num at ht0
  exact ⟨hnot, constrainedControllability_eq_zero_of_not_feasible hnot⟩

end NonVacuityWitnesses

/-! ### Compiling Counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

/-- **Compiling counterexample 1 (`README.md#formalization-notes`, Theorem 1)**:
With $N_x = 1, N_u = 1, T = 1$, $A = 0$, $B = 1$, and $S_x = 0, S_u = 0$, every standing
assumption holds, yet $V_c = \det(B B^\top) = 1$ while $Y_c = \mathrm{volume}\{A^1 x_0\} =
0$, so $Y_c^2 = 0 \ne 1 = V_c$. -/
theorem erratum_thm1_singular_A_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S_x : Matrix (Fin 0) (Fin 1 × (Fin 1 × Fin 1)) ℝ := 0
    let S_u : Matrix (Fin 0) (Fin 1 × (Fin 1 × Fin 1)) ℝ := 0
    IsSLSInputFeasible A B 1 S_x S_u ∧
      classicalControllability A B 1 = 1 ∧
      constrainedControllability A B 1 S_x S_u = 0 ∧
      constrainedControllability A B 1 S_x S_u ^ 2 ≠ classicalControllability A B 1 := by
  intro A B S_x S_u
  have hfeas : IsSLSInputFeasible A B 1 S_x S_u := by
    rw [isSLSInputFeasible_zero_zero_iff]
    refine ⟨0, ?_⟩
    simp [slsTerminalState_def, A]
  have hVc : classicalControllability A B 1 = 1 := by
    simp [classicalControllability_def, controllabilityGramian_def, A, B]
  have hYc : constrainedControllability A B 1 S_x S_u = 0 := by
    apply constrainedControllability_eq_zero_of_not_isUnit_pow
    simp [A]
  exact ⟨hfeas, hVc, hYc, by rw [hYc, hVc]; norm_num⟩

/-- **Compiling counterexample 2 (`README.md#formalization-notes`, Algorithm 1 Step 5)**:
With $N_x = 1, N_u = 1, T = 1$, $A = -1$, $B = 1$, and $S_x = 0, S_u = 0$, the determinant
$\det(A^T) = -1 < 0$ is strictly negative, whereas $Y_c = 1 = |\det(A^T)| > 0$. -/
theorem erratum_alg1_negative_det_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := -1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S_x : Matrix (Fin 0) (Fin 1 × (Fin 1 × Fin 1)) ℝ := 0
    let S_u : Matrix (Fin 0) (Fin 1 × (Fin 1 × Fin 1)) ℝ := 0
    (A ^ 1).det = -1 ∧
      constrainedControllability A B 1 S_x S_u = 1 ∧
      constrainedControllability A B 1 S_x S_u ≠ (A ^ 1).det := by
  intro A B S_x S_u
  have hdet : (A ^ 1).det = -1 := by simp [A]
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [A]
  have hYc_sq : constrainedControllability A B 1 S_x S_u ^ 2 = 1 := by
    rw [constrainedControllability_zero_zero_sq A B 1 hA]
    simp [classicalControllability_def, controllabilityGramian_def, A, B]
  have hYc : constrainedControllability A B 1 S_x S_u = 1 := by
    nlinarith [constrainedControllability_nonneg A B 1 S_x S_u]
  exact ⟨hdet, hYc, by rw [hYc, hdet]; norm_num⟩

end ErrataCounterexamples

end Papers.arxiv_2403_18956
