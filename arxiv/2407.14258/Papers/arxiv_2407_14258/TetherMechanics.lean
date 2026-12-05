module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omid Heydarnia, Jolan Wauters, Tom Lefebvre,
   Guillaume Crevecoeur, "Optimal Path Planning of Airborne Wind Energy Systems with a Flexible
   Tether", arXiv:2407.14258, https://arxiv.org/abs/2407.14258. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical models, statements, and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Quasi-Static Flexible and Rigid Tether Mechanics (`arXiv:2407.14258`)

Formalization of the wind-frame quasi-static flexible tether model (Section 2.5) and rigid tether
ablation model (Section 4.1) from Omid Heydarnia, Jolan Wauters, Tom Lefebvre, and Guillaume
Crevecoeur, *Optimal Path Planning of Airborne Wind Energy Systems with a Flexible Tether*
(`arXiv:2407.14258`, <https://arxiv.org/abs/2407.14258>), in `EuclideanSpace ℝ (Fin 3)`:

1. **Physical tether parameters and lumped-mass discretization**:
   `Papers.arxiv_2407_14258.TetherParams`, `Papers.arxiv_2407_14258.tetherLength`,
   `Papers.arxiv_2407_14258.segmentNomLength`, `Papers.arxiv_2407_14258.nodeMass`, and
   `Papers.arxiv_2407_14258.sum_nodeMass_eq_totalMass` establishing
   $\sum_{j=0}^{N} m_j = \rho_{\mathrm{tether}} l_{\mathrm{tether}}$.
2. **Instantaneous rigid-body tether kinematics**:
   `Papers.arxiv_2407_14258.tetherRadialVel`, `Papers.arxiv_2407_14258.tetherAngVel`,
   `Papers.arxiv_2407_14258.tetherNodeVel`, `Papers.arxiv_2407_14258.tetherNodeAccel`,
   aircraft velocity recovery `Papers.arxiv_2407_14258.tetherNodeVel_at_aircraft`, orthogonality
   and Pythagorean
   velocity decomposition, and collinearity of centrifugal acceleration
   (`Papers.arxiv_2407_14258.tetherNodeAccel_collinear`).
3. **Segment relative wind velocity, aerodynamic drag, and Hooke's law**:
   `Papers.arxiv_2407_14258.relWindVel`, `Papers.arxiv_2407_14258.velParallel`,
   `Papers.arxiv_2407_14258.velNormal`, `Papers.arxiv_2407_14258.segmentDragForce`,
   `Papers.arxiv_2407_14258.hookeStrainedLength`, `Papers.arxiv_2407_14258.nextTetherNodePos`,
   orthogonal velocity splitting, and
   dissipativity (`Papers.arxiv_2407_14258.inner_segmentDragForce_vel_nonpos`).
4. **Winch boundary parameterization and causal shooting recursion**:
   `Papers.arxiv_2407_14258.winchUnitDir`, `Papers.arxiv_2407_14258.winchForceN`,
   `Papers.arxiv_2407_14258.winchNodePosN`, lower-segment shooting recursion
   `Papers.arxiv_2407_14258.tetherShootStep` / `Papers.arxiv_2407_14258.tetherShootState` /
   `Papers.arxiv_2407_14258.tetherShootChain`, algebraic root
   residual `Papers.arxiv_2407_14258.tetherAlgebraicResidual`, and global telescoping force
   balance
   `Papers.arxiv_2407_14258.tetherForceZero_eq_sum_forces`.
5. **Rigid tether ablation and continuous virtual-work drag integral**:
   `Papers.arxiv_2407_14258.rigidTetherShoot`, the collinearity and centrifugal tension theorem
   `Papers.arxiv_2407_14258.rigidTetherShoot_collinear`, the massless closed-form tip position and
   unique algebraic
   tension solution (`Papers.arxiv_2407_14258.masslessTetherNodeTipPos_eq_closedForm`,
   `Papers.arxiv_2407_14258.existsUnique_masslessTetherNodeTipPos_eq`),
   `Papers.arxiv_2407_14258.rigidTetherWholeDrag`,
   `Papers.arxiv_2407_14258.rigidTetherWholeGravity`, and the continuous virtual-work integral
   theorems
   `Papers.arxiv_2407_14258.integral_virtualWork_tetherDrag_eq_rigidTetherWholeDrag` and
   `Papers.arxiv_2407_14258.integral_virtualWork_tetherGravity_eq_rigidTetherWholeGravity`.

## Main declarations

- `Papers.arxiv_2407_14258.TetherParams`, `Papers.arxiv_2407_14258.tetherLength`,
  `Papers.arxiv_2407_14258.segmentNomLength`, `Papers.arxiv_2407_14258.nodeMass`,
  `Papers.arxiv_2407_14258.sum_nodeMass_eq_totalMass`,
  `Papers.arxiv_2407_14258.sampleTetherParams`.
- `Papers.arxiv_2407_14258.tetherRadialVel`, `Papers.arxiv_2407_14258.tetherAngVel`,
  `Papers.arxiv_2407_14258.tetherNodeVel`, `Papers.arxiv_2407_14258.tetherNodeAccel`,
  `Papers.arxiv_2407_14258.tetherNodeVel_at_aircraft`,
  `Papers.arxiv_2407_14258.inner_tetherAngVel_self`,
  `Papers.arxiv_2407_14258.inner_tetherRadialVel_tangential`,
  `Papers.arxiv_2407_14258.normSq_tetherVel_split`,
  `Papers.arxiv_2407_14258.tetherNodeAccel_collinear`.
- `Papers.arxiv_2407_14258.relWindVel`, `Papers.arxiv_2407_14258.velParallel`,
  `Papers.arxiv_2407_14258.velNormal`, `Papers.arxiv_2407_14258.segmentDragForce`,
  `Papers.arxiv_2407_14258.hookeStrainedLength`, `Papers.arxiv_2407_14258.nextTetherNodePos`,
  `Papers.arxiv_2407_14258.inner_velNormal_self`,
  `Papers.arxiv_2407_14258.normSq_vel_split`,
  `Papers.arxiv_2407_14258.inner_segmentDragForce_dir`,
  `Papers.arxiv_2407_14258.inner_segmentDragForce_vel_nonpos`.
- `Papers.arxiv_2407_14258.winchUnitDir`, `Papers.arxiv_2407_14258.norm_winchUnitDir_eq_one`,
  `Papers.arxiv_2407_14258.winchForceN`, `Papers.arxiv_2407_14258.winchNodePosN`,
  `Papers.arxiv_2407_14258.norm_winchForceN`.
- `Papers.arxiv_2407_14258.tetherNodeDrag`, `Papers.arxiv_2407_14258.tetherShootStep`,
  `Papers.arxiv_2407_14258.tetherShootState`, `Papers.arxiv_2407_14258.tetherShootChain`,
  `Papers.arxiv_2407_14258.tetherAlgebraicResidual`,
  `Papers.arxiv_2407_14258.tetherForceZero_eq_sum_forces`,
  `Papers.arxiv_2407_14258.literalUpperStepForceRhs`,
  `Papers.arxiv_2407_14258.erratum_tether_drag_causal_coupling`.
- `Papers.arxiv_2407_14258.rigidTetherShootStep`,
  `Papers.arxiv_2407_14258.rigidTetherShootState`, `Papers.arxiv_2407_14258.rigidTetherShoot`,
  `Papers.arxiv_2407_14258.rigidCollinearTensionPos`,
  `Papers.arxiv_2407_14258.rigidTetherShoot_collinear`,
  `Papers.arxiv_2407_14258.masslessTetherPosSeq`,
  `Papers.arxiv_2407_14258.masslessTetherNodeTipPos`,
  `Papers.arxiv_2407_14258.masslessTetherNodeTipPos_eq_closedForm`,
  `Papers.arxiv_2407_14258.existsUnique_masslessTether_radial_tension`,
  `Papers.arxiv_2407_14258.masslessTether_tension_eq_of_tipPos_eq`,
  `Papers.arxiv_2407_14258.existsUnique_masslessTetherNodeTipPos_eq`,
  `Papers.arxiv_2407_14258.rigidTetherWholeDrag`,
  `Papers.arxiv_2407_14258.integral_virtualWork_tetherDrag_eq_rigidTetherWholeDrag`,
  `Papers.arxiv_2407_14258.rigidTetherWholeGravity`,
  `Papers.arxiv_2407_14258.integral_virtualWork_tetherGravity_eq_rigidTetherWholeGravity`.

## Source correspondence

- Section 2.5 (`\label{eq:theta_winch}`, unstrained tether length and lumped mass discretization):
  `Papers.arxiv_2407_14258.tetherLength`, `Papers.arxiv_2407_14258.segmentNomLength`,
  `Papers.arxiv_2407_14258.nodeMass`, `Papers.arxiv_2407_14258.sum_nodeMass_eq_totalMass`.
- Section 2.5 (`\label{eq:tether_forces}` and rigid-body tether kinematics):
  `Papers.arxiv_2407_14258.tetherRadialVel`, `Papers.arxiv_2407_14258.tetherAngVel`,
  `Papers.arxiv_2407_14258.tetherNodeVel`, `Papers.arxiv_2407_14258.tetherNodeAccel`,
  `Papers.arxiv_2407_14258.tetherShootStep`,
  `Papers.arxiv_2407_14258.tetherForceZero_eq_sum_forces`.
- Section 2.5 (`\label{eq:v_prep}`, aerodynamic drag, Hooke's law):
  `Papers.arxiv_2407_14258.relWindVel`, `Papers.arxiv_2407_14258.velParallel`,
  `Papers.arxiv_2407_14258.velNormal`, `Papers.arxiv_2407_14258.segmentDragForce`,
  `Papers.arxiv_2407_14258.hookeStrainedLength`, `Papers.arxiv_2407_14258.nextTetherNodePos`.
- Section 2.5:
  `Papers.arxiv_2407_14258.tetherAlgebraicResidual`, `Papers.arxiv_2407_14258.winchUnitDir`,
  `Papers.arxiv_2407_14258.winchForceN`, `Papers.arxiv_2407_14258.winchNodePosN`.
- Section 4.1 (`\label{eq:tether_forces_ablation}`, line 464):
  `Papers.arxiv_2407_14258.rigidTetherShoot`,
  `Papers.arxiv_2407_14258.rigidTetherShoot_collinear`,
  `Papers.arxiv_2407_14258.masslessTetherNodeTipPos`,
  `Papers.arxiv_2407_14258.rigidTetherWholeDrag`,
  `Papers.arxiv_2407_14258.integral_virtualWork_tetherDrag_eq_rigidTetherWholeDrag`,
  `Papers.arxiv_2407_14258.rigidTetherWholeGravity`,
  `Papers.arxiv_2407_14258.integral_virtualWork_tetherGravity_eq_rigidTetherWholeGravity`.

## Formalization Notes

- **Section 2.5 causal drag-coupling discrepancy**: under the literal segment difference
  $\Delta \mathbf{p}_j = \mathbf{p}_{j-1} - \mathbf{p}_j$ printed after `\label{eq:v_parr}`,
  $\Delta \mathbf{p}_j = l_{j-1} \mathbf{f}_{j-1} / \|\mathbf{f}_{j-1}\|$ depends on the unknown
  next constraint force $\mathbf{f}_{j-1}$, so the force-balance equation `\label{eq:tether_forces}`
  is implicitly coupled in $\mathbf{f}_{j-1}$ rather than an explicit manipulation from
  $(\mathbf{f}_j, \mathbf{p}_j)$ alone
  (`Papers.arxiv_2407_14258.erratum_tether_drag_causal_coupling`). Using the
  lower-segment direction $\Delta \mathbf{p}_j = \mathbf{p}_j - \mathbf{p}_{j+1}$ with
  $\mathbf{p}_{N+1} = 0$ restores an explicit causal recursion
  (`Papers.arxiv_2407_14258.tetherShootStep`).
-/

namespace Papers.arxiv_2407_14258

@[expose] public section

open InnerProductGeometry WithLp
open scoped RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section ParamsAndDiscretization

/-- Physical material, geometric, and gravitational parameters of a discretized flexible tether. -/
@[ext]
structure TetherParams where
  /-- Number of shooting steps $N$, corresponding to $N + 1$ lumped masses indexed $0, \dots, N$. -/
  numInternalNodes : ℕ
  /-- Linear mass density $\rho_{\mathrm{tether}}$ of the tether ($\mathrm{kg}/\mathrm{m}$). -/
  density : ℝ
  /-- Tether cable diameter $d_{\mathrm{tether}}$ ($\mathrm{m}$). -/
  diameter : ℝ
  /-- Normal aerodynamic drag coefficient $C_D$ of the tether segment. -/
  dragCoeff : ℝ
  /-- Young's modulus $E_{\mathrm{tether}}$ of the tether material ($\mathrm{Pa}$). -/
  youngModulus : ℝ
  /-- Cross-sectional area $A_{\mathrm{tether}}$ of the tether cable ($\mathrm{m}^2$). -/
  area : ℝ
  /-- Gravitational acceleration $g$ ($\mathrm{m}/\mathrm{s}^2$). -/
  gravity : ℝ
  /-- Positivity of linear mass density. -/
  density_pos : 0 < density
  /-- Positivity of tether diameter. -/
  diameter_pos : 0 < diameter
  /-- Nonnegativity of aerodynamic drag coefficient. -/
  dragCoeff_nonneg : 0 ≤ dragCoeff
  /-- Positivity of Young's modulus. -/
  youngModulus_pos : 0 < youngModulus
  /-- Positivity of tether cross-sectional area. -/
  area_pos : 0 < area
  /-- Nonnegativity of gravitational acceleration. -/
  gravity_nonneg : 0 ≤ gravity
  /-- At least one internal shooting step ($N \ge 1$, giving $N + 1 \ge 2$ lumped masses from
  aircraft $\mathbf{p}_0$ to winch $\mathbf{p}_N$). -/
  numInternalNodes_pos : 1 ≤ numInternalNodes

/-- Total unstrained tether length
$l_{\mathrm{tether}} = r_{\mathrm{winch}} \theta_{\mathrm{winch}}$ reeled out from the winch. -/
def tetherLength (rWinch thetaWinch : ℝ) : ℝ := rWinch * thetaWinch

/-- Definitional unfolding of `Papers.arxiv_2407_14258.tetherLength`. -/
lemma tetherLength_def (rWinch thetaWinch : ℝ) :
    tetherLength rWinch thetaWinch = rWinch * thetaWinch := rfl

/-- Zero winch radius yields zero tether length. -/
@[simp] lemma tetherLength_zero_left (thetaWinch : ℝ) : tetherLength 0 thetaWinch = 0 := by
  rw [tetherLength_def, zero_mul]

/-- Zero winch angle yields zero tether length. -/
@[simp] lemma tetherLength_zero_right (rWinch : ℝ) : tetherLength rWinch 0 = 0 := by
  rw [tetherLength_def, mul_zero]

/-- Strict positivity of tether length when winch radius and winch angle are positive. -/
lemma tetherLength_pos {rWinch thetaWinch : ℝ} (hr : 0 < rWinch) (hθ : 0 < thetaWinch) :
    0 < tetherLength rWinch thetaWinch := by
  rw [tetherLength_def]
  exact mul_pos hr hθ

/-- Nominal unstrained length $L_s = l_{\mathrm{tether}} / (N + 1)$ of each of the $N + 1$
discretized tether segments. -/
noncomputable def segmentNomLength (p : TetherParams) (lTether : ℝ) : ℝ :=
  lTether / ((p.numInternalNodes : ℝ) + 1)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.segmentNomLength`. -/
lemma segmentNomLength_def (p : TetherParams) (lTether : ℝ) :
    segmentNomLength p lTether = lTether / ((p.numInternalNodes : ℝ) + 1) := rfl

/-- Zero tether length yields zero nominal segment length. -/
@[simp] lemma segmentNomLength_zero (p : TetherParams) : segmentNomLength p 0 = 0 := by
  rw [segmentNomLength_def, zero_div]

/-- Nominal segment length is strictly positive whenever the total tether length is positive. -/
lemma segmentNomLength_pos (p : TetherParams) {lTether : ℝ} (hl : 0 < lTether) :
    0 < segmentNomLength p lTether := by
  rw [segmentNomLength_def]; positivity

/-- Lumped mass $m_j = \rho_{\mathrm{tether}} L_s$ assigned to each of the $N + 1$ tether nodes. -/
noncomputable def nodeMass (p : TetherParams) (lTether : ℝ) : ℝ :=
  p.density * segmentNomLength p lTether

/-- Definitional unfolding of `Papers.arxiv_2407_14258.nodeMass`. -/
lemma nodeMass_def (p : TetherParams) (lTether : ℝ) :
    nodeMass p lTether = p.density * segmentNomLength p lTether := rfl

/-- Zero tether length yields zero lumped node mass. -/
@[simp] lemma nodeMass_zero (p : TetherParams) : nodeMass p 0 = 0 := by
  rw [nodeMass_def, segmentNomLength_zero, mul_zero]

/-- Conservation of total discretized cable mass across all $N + 1$ lumped nodes:
$\sum_{j=0}^{N} m_j = \rho_{\mathrm{tether}} l_{\mathrm{tether}}$. -/
theorem sum_nodeMass_eq_totalMass (p : TetherParams) (lTether : ℝ) :
    (∑ _ ∈ (Finset.univ : Finset (Fin (p.numInternalNodes + 1))), nodeMass p lTether) =
      p.density * lTether := by
  have hden : (p.numInternalNodes : ℝ) + 1 ≠ 0 := by positivity
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, nodeMass_def, segmentNomLength_def]
  field_simp [hden]

end ParamsAndDiscretization

section RigidBodyKinematics

/-- Radial velocity vector $\mathbf{v}_{\mathrm{tether}} =
\frac{\langle \mathbf{p}_a, \mathbf{v}_a \rangle}{\|\mathbf{p}_a\|^2} \mathbf{p}_a$ induced by the
aircraft position $\mathbf{p}_a$ and velocity $\mathbf{v}_a$ in the wind frame. -/
noncomputable def tetherRadialVel (p_a v_a : ℝ³) : ℝ³ :=
  (⟪p_a, v_a⟫ / ‖p_a‖ ^ 2) • p_a

/-- Definitional unfolding of `Papers.arxiv_2407_14258.tetherRadialVel`. -/
lemma tetherRadialVel_def (p_a v_a : ℝ³) :
    tetherRadialVel p_a v_a = (⟪p_a, v_a⟫ / ‖p_a‖ ^ 2) • p_a := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.tetherRadialVel`. -/
@[simp] lemma tetherRadialVel_apply (p_a v_a : ℝ³) (i : Fin 3) :
    (tetherRadialVel p_a v_a).ofLp i = (⟪p_a, v_a⟫ / ‖p_a‖ ^ 2) * p_a.ofLp i := rfl

/-- Zero aircraft position yields zero radial tether velocity. -/
@[simp] lemma tetherRadialVel_zero_left (v_a : ℝ³) : tetherRadialVel 0 v_a = 0 := by
  rw [tetherRadialVel_def, smul_zero]

/-- Zero aircraft velocity yields zero radial tether velocity. -/
@[simp] lemma tetherRadialVel_zero_right (p_a : ℝ³) : tetherRadialVel p_a 0 = 0 := by
  rw [tetherRadialVel_def, inner_zero_right, zero_div, zero_smul]

/-- Effective rigid-body angular velocity vector $\boldsymbol{\omega}_{\mathrm{tether}} =
\frac{1}{\|\mathbf{p}_a\|^2} (\mathbf{p}_a \times \mathbf{v}_a)$ of the tether. -/
noncomputable def tetherAngVel (p_a v_a : ℝ³) : ℝ³ :=
  (1 / ‖p_a‖ ^ 2) • cross3 p_a v_a

/-- Definitional unfolding of `Papers.arxiv_2407_14258.tetherAngVel`. -/
lemma tetherAngVel_def (p_a v_a : ℝ³) :
    tetherAngVel p_a v_a = (1 / ‖p_a‖ ^ 2) • cross3 p_a v_a := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.tetherAngVel`. -/
@[simp] lemma tetherAngVel_apply (p_a v_a : ℝ³) (i : Fin 3) :
    (tetherAngVel p_a v_a).ofLp i = (1 / ‖p_a‖ ^ 2) * (cross3 p_a v_a).ofLp i := rfl

/-- Zero aircraft position yields zero tether angular velocity. -/
@[simp] lemma tetherAngVel_zero_left (v_a : ℝ³) : tetherAngVel 0 v_a = 0 := by
  rw [tetherAngVel_def, cross3_zero_left, smul_zero]

/-- Zero aircraft velocity yields zero tether angular velocity. -/
@[simp] lemma tetherAngVel_zero_right (p_a : ℝ³) : tetherAngVel p_a 0 = 0 := by
  rw [tetherAngVel_def, cross3_zero_right, smul_zero]

/-- Instantaneous rigid-body velocity $\dot{\mathbf{p}}_j = \mathbf{v}_{\mathrm{tether}} +
\boldsymbol{\omega}_{\mathrm{tether}} \times \mathbf{p}_j$ of a tether lumped mass at position
$\mathbf{p}_j$. -/
noncomputable def tetherNodeVel (p_a v_a p_j : ℝ³) : ℝ³ :=
  tetherRadialVel p_a v_a + cross3 (tetherAngVel p_a v_a) p_j

/-- Definitional unfolding of `Papers.arxiv_2407_14258.tetherNodeVel`. -/
lemma tetherNodeVel_def (p_a v_a p_j : ℝ³) :
    tetherNodeVel p_a v_a p_j = tetherRadialVel p_a v_a + cross3 (tetherAngVel p_a v_a) p_j := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.tetherNodeVel`. -/
@[simp] lemma tetherNodeVel_apply (p_a v_a p_j : ℝ³) (i : Fin 3) :
    (tetherNodeVel p_a v_a p_j).ofLp i =
      (tetherRadialVel p_a v_a).ofLp i + (cross3 (tetherAngVel p_a v_a) p_j).ofLp i := rfl

/-- Centrifugal rigid-body acceleration
$\ddot{\mathbf{p}}_j = \boldsymbol{\omega}_{\mathrm{tether}} \times
(\boldsymbol{\omega}_{\mathrm{tether}} \times \mathbf{p}_j)$ of a tether lumped mass at position
$\mathbf{p}_j$. -/
noncomputable def tetherNodeAccel (p_a v_a p_j : ℝ³) : ℝ³ :=
  cross3 (tetherAngVel p_a v_a) (cross3 (tetherAngVel p_a v_a) p_j)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.tetherNodeAccel`. -/
lemma tetherNodeAccel_def (p_a v_a p_j : ℝ³) :
    tetherNodeAccel p_a v_a p_j =
      cross3 (tetherAngVel p_a v_a) (cross3 (tetherAngVel p_a v_a) p_j) := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.tetherNodeAccel`. -/
@[simp] lemma tetherNodeAccel_apply (p_a v_a p_j : ℝ³) (i : Fin 3) :
    (tetherNodeAccel p_a v_a p_j).ofLp i =
      (cross3 (tetherAngVel p_a v_a) (cross3 (tetherAngVel p_a v_a) p_j)).ofLp i := rfl

/-- Centrifugal acceleration vanishes at the origin. -/
@[simp] lemma tetherNodeAccel_zero_right (p_a v_a : ℝ³) : tetherNodeAccel p_a v_a 0 = 0 := by
  rw [tetherNodeAccel_def, cross3_zero_right, cross3_zero_right]

/-- Evaluating the rigid-body tether velocity field at a nonzero aircraft position
$\mathbf{p}_a \neq 0$ recovers the aircraft velocity $\mathbf{v}_a$. -/
theorem tetherNodeVel_at_aircraft {p_a : ℝ³} (hp : p_a ≠ 0) (v_a : ℝ³) :
    tetherNodeVel p_a v_a p_a = v_a := by
  have hnorm : ‖p_a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
  rw [tetherNodeVel_def, tetherRadialVel_def, tetherAngVel_def, cross3_smul_left,
    cross3_cross3_left, real_inner_self_eq_norm_sq, real_inner_comm v_a p_a, smul_sub, smul_smul,
    smul_smul, one_div_mul_cancel hnorm, one_smul, one_div_mul_eq_div]
  abel

/-- The tether angular velocity $\boldsymbol{\omega}_{\mathrm{tether}}$ is orthogonal to the
aircraft position vector $\mathbf{p}_a$. -/
theorem inner_tetherAngVel_self (p_a v_a : ℝ³) : ⟪tetherAngVel p_a v_a, p_a⟫ = 0 := by
  rw [tetherAngVel_def, real_inner_smul_left, inner_cross3_left_self, mul_zero]

/-- The tether angular velocity $\boldsymbol{\omega}_{\mathrm{tether}}$ is orthogonal to the
aircraft velocity vector $\mathbf{v}_a$. -/
theorem inner_tetherAngVel_vel (p_a v_a : ℝ³) : ⟪tetherAngVel p_a v_a, v_a⟫ = 0 := by
  rw [tetherAngVel_def, real_inner_smul_left, inner_cross3_right_self, mul_zero]

/-- At any point $c \mathbf{p}_a$ along the aircraft ray, the radial tether velocity is orthogonal
to the tangential velocity $\boldsymbol{\omega}_{\mathrm{tether}} \times (c \mathbf{p}_a)$. -/
theorem inner_tetherRadialVel_tangential (p_a v_a : ℝ³) (c : ℝ) :
    ⟪tetherRadialVel p_a v_a, cross3 (tetherAngVel p_a v_a) (c • p_a)⟫ = 0 := by
  rw [tetherRadialVel_def, cross3_smul_right, real_inner_smul_left, real_inner_smul_right,
    inner_cross3_self, mul_zero, mul_zero]

/-- Pythagorean squared-norm decomposition of `Papers.arxiv_2407_14258.tetherNodeVel` along the
aircraft ray
$c \mathbf{p}_a$ into radial and tangential components. -/
theorem normSq_tetherVel_split (p_a v_a : ℝ³) (c : ℝ) :
    ‖tetherNodeVel p_a v_a (c • p_a)‖ ^ 2 =
      ‖tetherRadialVel p_a v_a‖ ^ 2 + ‖cross3 (tetherAngVel p_a v_a) (c • p_a)‖ ^ 2 := by
  rw [tetherNodeVel_def, norm_add_sq_real, inner_tetherRadialVel_tangential, mul_zero, add_zero]

/-- At a nonzero aircraft position $\mathbf{p}_a \neq 0$, the squared aircraft speed decomposes
orthogonally into radial and tangential tether velocity contributions. -/
theorem normSq_aircraftVel_split {p_a : ℝ³} (hp : p_a ≠ 0) (v_a : ℝ³) :
    ‖v_a‖ ^ 2 = ‖tetherRadialVel p_a v_a‖ ^ 2 + ‖cross3 (tetherAngVel p_a v_a) p_a‖ ^ 2 := by
  have h := normSq_tetherVel_split p_a v_a 1
  rw [one_smul, tetherNodeVel_at_aircraft hp v_a] at h
  exact h

/-- For any position $\mathbf{p}_j$ orthogonal to $\boldsymbol{\omega}_{\mathrm{tether}}$,
centrifugal acceleration is $-\|\boldsymbol{\omega}_{\mathrm{tether}}\|^2 \mathbf{p}_j$. -/
theorem tetherNodeAccel_of_inner_angVel_eq_zero {p_a v_a p_j : ℝ³}
    (h : ⟪tetherAngVel p_a v_a, p_j⟫ = 0) :
    tetherNodeAccel p_a v_a p_j = (-‖tetherAngVel p_a v_a‖ ^ 2) • p_j := by
  rw [tetherNodeAccel_def, cross3_cross3_right, h, zero_smul, zero_sub, real_inner_self_eq_norm_sq,
    neg_smul]

/-- Along the aircraft ray $c \mathbf{p}_a$, the centrifugal acceleration is collinear with
$\mathbf{p}_a$: $\ddot{\mathbf{p}}(c \mathbf{p}_a) =
-\|\boldsymbol{\omega}_{\mathrm{tether}}\|^2 c \mathbf{p}_a$. -/
theorem tetherNodeAccel_collinear (p_a v_a : ℝ³) (c : ℝ) :
    tetherNodeAccel p_a v_a (c • p_a) = (-‖tetherAngVel p_a v_a‖ ^ 2 * c) • p_a := by
  have horth : ⟪tetherAngVel p_a v_a, c • p_a⟫ = 0 := by
    rw [real_inner_smul_right, inner_tetherAngVel_self, mul_zero]
  rw [tetherNodeAccel_of_inner_angVel_eq_zero horth, smul_smul]

/-- Along any fixed direction $\mathbf{u}$, when $\mathbf{p}_a = r_a \mathbf{u}$ and
$\mathbf{p}_j = r_j \mathbf{u}$, the centrifugal acceleration is collinear with $\mathbf{u}$. -/
theorem tetherNodeAccel_along_dir (u : ℝ³) (r_a r_j : ℝ) (v_a : ℝ³) :
    tetherNodeAccel (r_a • u) v_a (r_j • u) =
      (-‖tetherAngVel (r_a • u) v_a‖ ^ 2 * r_j) • u := by
  have horth : ⟪tetherAngVel (r_a • u) v_a, r_j • u⟫ = 0 := by
    rw [tetherAngVel_def, cross3_smul_left, smul_smul, real_inner_smul_left, real_inner_smul_right,
      inner_cross3_left_self, mul_zero, mul_zero]
  rw [tetherNodeAccel_of_inner_angVel_eq_zero horth, smul_smul]

end RigidBodyKinematics

section DragAndHooke

/-- Relative wind velocity $\mathbf{v}_j = \dot{\mathbf{p}}_j - \mathbf{v}_{j,\mathrm{wind}}$ of a
tether segment with respect to the local wind velocity. -/
def relWindVel (pDot vWind : ℝ³) : ℝ³ := pDot - vWind

/-- Definitional unfolding of `Papers.arxiv_2407_14258.relWindVel`. -/
lemma relWindVel_def (pDot vWind : ℝ³) : relWindVel pDot vWind = pDot - vWind := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.relWindVel`. -/
@[simp] lemma relWindVel_apply (pDot vWind : ℝ³) (i : Fin 3) :
    (relWindVel pDot vWind).ofLp i = pDot.ofLp i - vWind.ofLp i := rfl

/-- Component of a relative velocity vector $\mathbf{v}$ parallel to $\Delta \mathbf{p}$:
$\mathbf{v}_\parallel = \frac{\langle \Delta\mathbf{p}, \mathbf{v} \rangle}{\|\Delta\mathbf{p}\|^2}
\Delta\mathbf{p}$. -/
noncomputable def velParallel (dp v : ℝ³) : ℝ³ := (⟪dp, v⟫ / ‖dp‖ ^ 2) • dp

/-- Definitional unfolding of `Papers.arxiv_2407_14258.velParallel`. -/
lemma velParallel_def (dp v : ℝ³) : velParallel dp v = (⟪dp, v⟫ / ‖dp‖ ^ 2) • dp := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.velParallel`. -/
@[simp] lemma velParallel_apply (dp v : ℝ³) (i : Fin 3) :
    (velParallel dp v).ofLp i = (⟪dp, v⟫ / ‖dp‖ ^ 2) * dp.ofLp i := rfl

/-- Zero segment direction yields zero parallel velocity component. -/
@[simp] lemma velParallel_zero_left (v : ℝ³) : velParallel 0 v = 0 := by
  rw [velParallel_def, smul_zero]

/-- Zero velocity vector yields zero parallel velocity component. -/
@[simp] lemma velParallel_zero_right (dp : ℝ³) : velParallel dp 0 = 0 := by
  rw [velParallel_def, inner_zero_right, zero_div, zero_smul]

/-- Normal component $\mathbf{v}_\perp = \mathbf{v} - \mathbf{v}_\parallel$ of a relative wind
velocity vector with respect to a tether segment $\Delta \mathbf{p}$. -/
noncomputable def velNormal (dp v : ℝ³) : ℝ³ := v - velParallel dp v

/-- Definitional unfolding of `Papers.arxiv_2407_14258.velNormal`. -/
lemma velNormal_def (dp v : ℝ³) : velNormal dp v = v - velParallel dp v := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.velNormal`. -/
@[simp] lemma velNormal_apply (dp v : ℝ³) (i : Fin 3) :
    (velNormal dp v).ofLp i = v.ofLp i - (velParallel dp v).ofLp i := rfl

/-- Zero velocity vector yields zero normal velocity component. -/
@[simp] lemma velNormal_zero_right (dp : ℝ³) : velNormal dp 0 = 0 := by
  rw [velNormal_def, velParallel_zero_right, sub_zero]

/-- For a nonzero segment vector $\Delta \mathbf{p} \neq 0$, the normal velocity component
$\mathbf{v}_\perp$ is orthogonal to $\Delta \mathbf{p}$. -/
theorem inner_velNormal_self {dp : ℝ³} (hdp : dp ≠ 0) (v : ℝ³) :
    ⟪velNormal dp v, dp⟫ = 0 := by
  have hnorm : ‖dp‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hdp)
  rw [velNormal_def, velParallel_def, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm, real_inner_comm v dp, sub_self]

/-- Pythagorean squared-norm decomposition of a relative wind velocity vector into parallel and
normal components along a nonzero segment vector $\Delta \mathbf{p} \neq 0$. -/
theorem normSq_vel_split {dp : ℝ³} (hdp : dp ≠ 0) (v : ℝ³) :
    ‖v‖ ^ 2 = ‖velParallel dp v‖ ^ 2 + ‖velNormal dp v‖ ^ 2 := by
  have hsplit : v = velParallel dp v + velNormal dp v := by
    rw [velNormal_def, add_sub_cancel]
  have horth : ⟪velParallel dp v, velNormal dp v⟫ = 0 := by
    rw [velParallel_def, real_inner_smul_left]
    have hcomm : ⟪dp, velNormal dp v⟫ = ⟪velNormal dp v, dp⟫ := real_inner_comm _ _
    rw [hcomm, inner_velNormal_self hdp v, mul_zero]
  conv_lhs => rw [hsplit]
  rw [norm_add_sq_real, horth, mul_zero, add_zero]

/-- Aerodynamic drag force acting on a lumped tether segment: $\mathbf{f}_{\mathrm{drag}} =
-\frac{1}{2} \rho d_{\mathrm{tether}} l_j C_D \|\mathbf{v}_\perp\| \mathbf{v}_\perp$. -/
noncomputable def segmentDragForce (p : TetherParams) (airDensity segLen : ℝ)
    (vNormal : ℝ³) : ℝ³ :=
  (-(1 / 2 : ℝ) * airDensity * p.diameter * segLen * p.dragCoeff * ‖vNormal‖) • vNormal

/-- Definitional unfolding of `Papers.arxiv_2407_14258.segmentDragForce`. -/
lemma segmentDragForce_def (p : TetherParams) (airDensity segLen : ℝ) (vNormal : ℝ³) :
    segmentDragForce p airDensity segLen vNormal =
      (-(1 / 2 : ℝ) * airDensity * p.diameter * segLen * p.dragCoeff * ‖vNormal‖) • vNormal := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.segmentDragForce`. -/
@[simp] lemma segmentDragForce_apply (p : TetherParams) (airDensity segLen : ℝ) (vNormal : ℝ³)
    (i : Fin 3) :
    (segmentDragForce p airDensity segLen vNormal).ofLp i =
      (-(1 / 2 : ℝ) * airDensity * p.diameter * segLen * p.dragCoeff * ‖vNormal‖) *
        vNormal.ofLp i := rfl

/-- Zero normal velocity yields zero segment drag force. -/
@[simp] lemma segmentDragForce_zero (p : TetherParams) (airDensity segLen : ℝ) :
    segmentDragForce p airDensity segLen 0 = 0 := by
  rw [segmentDragForce_def, smul_zero]

/-- Segment drag force is orthogonal to any nonzero segment direction $\Delta \mathbf{p} \neq 0$. -/
theorem inner_segmentDragForce_dir (p : TetherParams) (airDensity segLen : ℝ)
    {dp : ℝ³} (hdp : dp ≠ 0) (v : ℝ³) :
    ⟪segmentDragForce p airDensity segLen (velNormal dp v), dp⟫ = 0 := by
  rw [segmentDragForce_def, real_inner_smul_left, inner_velNormal_self hdp v, mul_zero]

/-- Segment drag force is dissipative with respect to the relative wind velocity $\mathbf{v}$
for nonnegative air density, nonnegative segment length, and $\Delta \mathbf{p} \neq 0$. -/
theorem inner_segmentDragForce_vel_nonpos (p : TetherParams) {airDensity segLen : ℝ}
    (hρ : 0 ≤ airDensity) (hl : 0 ≤ segLen) {dp : ℝ³} (hdp : dp ≠ 0) (v : ℝ³) :
    ⟪segmentDragForce p airDensity segLen (velNormal dp v), v⟫ ≤ 0 := by
  have hsplit : v = velParallel dp v + velNormal dp v := by
    rw [velNormal_def, add_sub_cancel]
  have horth : ⟪velNormal dp v, velParallel dp v⟫ = 0 := by
    rw [velParallel_def, real_inner_smul_right, inner_velNormal_self hdp v, mul_zero]
  have hinner : ⟪velNormal dp v, v⟫ = ‖velNormal dp v‖ ^ 2 := by
    nth_rw 2 [hsplit]
    rw [inner_add_right, horth, zero_add, real_inner_self_eq_norm_sq]
  rw [segmentDragForce_def, real_inner_smul_left, hinner]
  have hd : 0 ≤ p.diameter := le_of_lt p.diameter_pos
  have hcd : 0 ≤ p.dragCoeff := p.dragCoeff_nonneg
  have hc : 0 ≤ (1 / 2 : ℝ) * airDensity * p.diameter * segLen * p.dragCoeff *
      ‖velNormal dp v‖ := by
    positivity
  have hsq : 0 ≤ ‖velNormal dp v‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Hooke's law strained segment length $l_{j-1} = L_s (1 + \|\mathbf{f}_{j-1}\| /
(E_{\mathrm{tether}} A_{\mathrm{tether}}))$. -/
noncomputable def hookeStrainedLength (p : TetherParams) (lTether : ℝ) (f : ℝ³) : ℝ :=
  segmentNomLength p lTether * (1 + ‖f‖ / (p.youngModulus * p.area))

/-- Definitional unfolding of `Papers.arxiv_2407_14258.hookeStrainedLength`. -/
lemma hookeStrainedLength_def (p : TetherParams) (lTether : ℝ) (f : ℝ³) :
    hookeStrainedLength p lTether f =
      segmentNomLength p lTether * (1 + ‖f‖ / (p.youngModulus * p.area)) := rfl

/-- At zero tension, Hooke's strained length equals the nominal segment length. -/
@[simp] lemma hookeStrainedLength_zero (p : TetherParams) (lTether : ℝ) :
    hookeStrainedLength p lTether 0 = segmentNomLength p lTether := by
  rw [hookeStrainedLength_def, norm_zero, zero_div, add_zero, mul_one]

/-- Hooke's strained segment length is strictly positive whenever the total tether length is
positive. -/
lemma hookeStrainedLength_pos (p : TetherParams) {lTether : ℝ} (hl : 0 < lTether) (f : ℝ³) :
    0 < hookeStrainedLength p lTether f := by
  rw [hookeStrainedLength_def]
  have hls : 0 < segmentNomLength p lTether := segmentNomLength_pos p hl
  have hea : 0 < p.youngModulus * p.area := mul_pos p.youngModulus_pos p.area_pos
  positivity

/-- Next lumped-mass position along the constraint force direction:
$\mathbf{p}_{j-1} = \mathbf{p}_j + l_{j-1} \frac{\mathbf{f}_{j-1}}{\|\mathbf{f}_{j-1}\|}$. -/
noncomputable def nextTetherNodePos (p : TetherParams) (lTether : ℝ) (pCurr fNext : ℝ³) : ℝ³ :=
  pCurr + (hookeStrainedLength p lTether fNext / ‖fNext‖) • fNext

/-- Definitional unfolding of `Papers.arxiv_2407_14258.nextTetherNodePos`. -/
lemma nextTetherNodePos_def (p : TetherParams) (lTether : ℝ) (pCurr fNext : ℝ³) :
    nextTetherNodePos p lTether pCurr fNext =
      pCurr + (hookeStrainedLength p lTether fNext / ‖fNext‖) • fNext := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.nextTetherNodePos`. -/
@[simp] lemma nextTetherNodePos_apply (p : TetherParams) (lTether : ℝ) (pCurr fNext : ℝ³)
    (i : Fin 3) :
    (nextTetherNodePos p lTether pCurr fNext).ofLp i =
      pCurr.ofLp i + (hookeStrainedLength p lTether fNext / ‖fNext‖) * fNext.ofLp i := rfl

end DragAndHooke

section WinchBoundary

/-- Unit vector $(\sin\theta_N \cos\phi_N,\; \sin\phi_N,\; \cos\theta_N \cos\phi_N)^\top$ in
the wind frame pointing along the first tether segment leaving the winch. -/
noncomputable def winchUnitDir (φ_N θ_N : ℝ) : ℝ³ :=
  toLp 2 ![Real.sin θ_N * Real.cos φ_N, Real.sin φ_N, Real.cos θ_N * Real.cos φ_N]

/-- Definitional unfolding of `Papers.arxiv_2407_14258.winchUnitDir`. -/
lemma winchUnitDir_def (φ_N θ_N : ℝ) :
    winchUnitDir φ_N θ_N =
      toLp 2 ![Real.sin θ_N * Real.cos φ_N, Real.sin φ_N, Real.cos θ_N * Real.cos φ_N] := rfl

/-- First coordinate of `Papers.arxiv_2407_14258.winchUnitDir`. -/
@[simp] lemma winchUnitDir_apply_zero (φ_N θ_N : ℝ) :
    (winchUnitDir φ_N θ_N).ofLp 0 = Real.sin θ_N * Real.cos φ_N := rfl

/-- Second coordinate of `Papers.arxiv_2407_14258.winchUnitDir`. -/
@[simp] lemma winchUnitDir_apply_one (φ_N θ_N : ℝ) :
    (winchUnitDir φ_N θ_N).ofLp 1 = Real.sin φ_N := rfl

/-- Third coordinate of `Papers.arxiv_2407_14258.winchUnitDir`. -/
@[simp] lemma winchUnitDir_apply_two (φ_N θ_N : ℝ) :
    (winchUnitDir φ_N θ_N).ofLp 2 = Real.cos θ_N * Real.cos φ_N := rfl

/-- The winch boundary direction vector `Papers.arxiv_2407_14258.winchUnitDir` has unit Euclidean
norm for all
angles $\phi_N, \theta_N \in \mathbb{R}$. -/
theorem norm_winchUnitDir_eq_one (φ_N θ_N : ℝ) : ‖winchUnitDir φ_N θ_N‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, winchUnitDir_apply_zero, winchUnitDir_apply_one,
    winchUnitDir_apply_two]
  calc
    (Real.sin θ_N * Real.cos φ_N) ^ 2 + Real.sin φ_N ^ 2 + (Real.cos θ_N * Real.cos φ_N) ^ 2
      = (Real.sin θ_N ^ 2 + Real.cos θ_N ^ 2) * Real.cos φ_N ^ 2 + Real.sin φ_N ^ 2 := by ring
    _ = 1 * Real.cos φ_N ^ 2 + Real.sin φ_N ^ 2 := by rw [Real.sin_sq_add_cos_sq]
    _ = Real.cos φ_N ^ 2 + Real.sin φ_N ^ 2 := by ring
    _ = 1 := Real.cos_sq_add_sin_sq φ_N

/-- The winch boundary direction vector `Papers.arxiv_2407_14258.winchUnitDir` is always nonzero.
-/
lemma winchUnitDir_ne_zero (φ_N θ_N : ℝ) : winchUnitDir φ_N θ_N ≠ 0 := by
  intro h
  have h1 := norm_winchUnitDir_eq_one φ_N θ_N
  rw [h, norm_zero] at h1
  norm_num at h1

/-- Constraint force $\mathbf{f}_N = z_2 \, \mathbf{u}(\phi_N, \theta_N)$ at the $N$-th lumped
mass nearest the winch for algebraic state $\mathbf{z} = (\phi_N, \theta_N, T)^\top$. -/
noncomputable def winchForceN (z : Fin 3 → ℝ) : ℝ³ := z 2 • winchUnitDir (z 0) (z 1)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.winchForceN`. -/
lemma winchForceN_def (z : Fin 3 → ℝ) : winchForceN z = z 2 • winchUnitDir (z 0) (z 1) := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.winchForceN`. -/
@[simp] lemma winchForceN_apply (z : Fin 3 → ℝ) (i : Fin 3) :
    (winchForceN z).ofLp i = z 2 * (winchUnitDir (z 0) (z 1)).ofLp i := rfl

/-- Position $\mathbf{p}_N = L_s \, \mathbf{u}(\phi_N, \theta_N)$ of the $N$-th lumped mass nearest
the winch. -/
noncomputable def winchNodePosN (L_s : ℝ) (z : Fin 3 → ℝ) : ℝ³ := L_s • winchUnitDir (z 0) (z 1)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.winchNodePosN`. -/
lemma winchNodePosN_def (L_s : ℝ) (z : Fin 3 → ℝ) :
    winchNodePosN L_s z = L_s • winchUnitDir (z 0) (z 1) := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.winchNodePosN`. -/
@[simp] lemma winchNodePosN_apply (L_s : ℝ) (z : Fin 3 → ℝ) (i : Fin 3) :
    (winchNodePosN L_s z).ofLp i = L_s * (winchUnitDir (z 0) (z 1)).ofLp i := rfl

/-- For nonnegative tension parameter $0 \le z_2$, the Euclidean norm of the winch constraint force
equals $z_2$. -/
theorem norm_winchForceN {z : Fin 3 → ℝ} (hT : 0 ≤ z 2) : ‖winchForceN z‖ = z 2 := by
  rw [winchForceN_def, norm_smul, norm_winchUnitDir_eq_one, mul_one, Real.norm_eq_abs,
    abs_of_nonneg hT]

end WinchBoundary

section QuasiStaticShooting

/-- Lower-segment aerodynamic drag force at node $\mathbf{p}_j$ using the lower segment vector
$\Delta \mathbf{p}_j = \mathbf{p}_j - \mathbf{p}_{j+1}$ (repairing causal coupling). -/
noncomputable def tetherNodeDrag (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (airDensity : ℝ → ℝ) (windVel : ℝ → ℝ³) (pCurr pPrev : ℝ³) : ℝ³ :=
  segmentDragForce p (airDensity (pCurr.ofLp 2)) (segmentNomLength p lTether)
    (velNormal (pCurr - pPrev)
      (relWindVel (tetherNodeVel p_a v_a pCurr) (windVel (pCurr.ofLp 2))))

/-- Definitional unfolding of `Papers.arxiv_2407_14258.tetherNodeDrag`. -/
lemma tetherNodeDrag_def (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (airDensity : ℝ → ℝ) (windVel : ℝ → ℝ³) (pCurr pPrev : ℝ³) :
    tetherNodeDrag p lTether p_a v_a airDensity windVel pCurr pPrev =
      segmentDragForce p (airDensity (pCurr.ofLp 2)) (segmentNomLength p lTether)
        (velNormal (pCurr - pPrev)
          (relWindVel (tetherNodeVel p_a v_a pCurr) (windVel (pCurr.ofLp 2)))) := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.tetherNodeDrag`. -/
@[simp] lemma tetherNodeDrag_apply (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (airDensity : ℝ → ℝ) (windVel : ℝ → ℝ³) (pCurr pPrev : ℝ³) (i : Fin 3) :
    (tetherNodeDrag p lTether p_a v_a airDensity windVel pCurr pPrev).ofLp i =
      (segmentDragForce p (airDensity (pCurr.ofLp 2)) (segmentNomLength p lTether)
        (velNormal (pCurr - pPrev)
          (relWindVel (tetherNodeVel p_a v_a pCurr) (windVel (pCurr.ofLp 2))))).ofLp i := rfl

/-- One causal upward shooting step from $(\mathbf{f}_j, \mathbf{p}_j, \mathbf{p}_{j+1})$ to
$(\mathbf{f}_{j-1}, \mathbf{p}_{j-1}, \mathbf{p}_j)$ along the discretized tether. -/
noncomputable def tetherShootStep (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (airDensity : ℝ → ℝ) (windVel : ℝ → ℝ³) (state : ℝ³ × ℝ³ × ℝ³) : ℝ³ × ℝ³ × ℝ³ :=
  let m := nodeMass p lTether
  let fDrag := tetherNodeDrag p lTether p_a v_a airDensity windVel state.2.1 state.2.2
  let e3 := EuclideanSpace.basisFun (Fin 3) ℝ 2
  let fNext := state.1 + m • tetherNodeAccel p_a v_a state.2.1 - fDrag + (m * p.gravity) • e3
  (fNext, nextTetherNodePos p lTether state.2.1 fNext, state.2.1)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.tetherShootStep`. -/
lemma tetherShootStep_def (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (airDensity : ℝ → ℝ) (windVel : ℝ → ℝ³) (state : ℝ³ × ℝ³ × ℝ³) :
    tetherShootStep p lTether p_a v_a airDensity windVel state =
      (state.1 + nodeMass p lTether • tetherNodeAccel p_a v_a state.2.1 -
          tetherNodeDrag p lTether p_a v_a airDensity windVel state.2.1 state.2.2 +
          (nodeMass p lTether * p.gravity) • EuclideanSpace.basisFun (Fin 3) ℝ 2,
        nextTetherNodePos p lTether state.2.1
          (state.1 + nodeMass p lTether • tetherNodeAccel p_a v_a state.2.1 -
            tetherNodeDrag p lTether p_a v_a airDensity windVel state.2.1 state.2.2 +
            (nodeMass p lTether * p.gravity) • EuclideanSpace.basisFun (Fin 3) ℝ 2),
        state.2.1) := rfl

/-- Force component produced by `Papers.arxiv_2407_14258.tetherShootStep`. -/
@[simp] lemma fst_tetherShootStep (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (airDensity : ℝ → ℝ) (windVel : ℝ → ℝ³) (state : ℝ³ × ℝ³ × ℝ³) :
    (tetherShootStep p lTether p_a v_a airDensity windVel state).1 =
      state.1 + nodeMass p lTether • tetherNodeAccel p_a v_a state.2.1 -
        tetherNodeDrag p lTether p_a v_a airDensity windVel state.2.1 state.2.2 +
        (nodeMass p lTether * p.gravity) • EuclideanSpace.basisFun (Fin 3) ℝ 2 := rfl

/-- Next node position produced by `Papers.arxiv_2407_14258.tetherShootStep`. -/
@[simp] lemma fst_snd_tetherShootStep (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (airDensity : ℝ → ℝ) (windVel : ℝ → ℝ³) (state : ℝ³ × ℝ³ × ℝ³) :
    (tetherShootStep p lTether p_a v_a airDensity windVel state).2.1 =
      nextTetherNodePos p lTether state.2.1
        (tetherShootStep p lTether p_a v_a airDensity windVel state).1 := rfl

/-- Previous node position shifted forward by `Papers.arxiv_2407_14258.tetherShootStep`. -/
@[simp] lemma snd_snd_tetherShootStep (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (airDensity : ℝ → ℝ) (windVel : ℝ → ℝ³) (state : ℝ³ × ℝ³ × ℝ³) :
    (tetherShootStep p lTether p_a v_a airDensity windVel state).2.2 = state.2.1 := rfl

/-- Intermediate shooting triple $(\mathbf{f}_{N-k}, \mathbf{p}_{N-k}, \mathbf{p}_{N-k+1})$
after $k$ steps from the winch ($\mathbf{p}_{N+1} = 0$). -/
noncomputable def tetherShootState (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (airDensity : ℝ → ℝ) (windVel : ℝ → ℝ³) (z : Fin 3 → ℝ) : ℕ → ℝ³ × ℝ³ × ℝ³
  | 0 => (winchForceN z, winchNodePosN (segmentNomLength p lTether) z, 0)
  | k + 1 =>
      tetherShootStep p lTether p_a v_a airDensity windVel
        (tetherShootState p lTether p_a v_a airDensity windVel z k)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.tetherShootState`. -/
lemma tetherShootState_def (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (airDensity : ℝ → ℝ) (windVel : ℝ → ℝ³) (z : Fin 3 → ℝ) (k : ℕ) :
    tetherShootState p lTether p_a v_a airDensity windVel z k =
      Nat.rec
        (winchForceN z, winchNodePosN (segmentNomLength p lTether) z, 0)
        (fun _ prev ↦ tetherShootStep p lTether p_a v_a airDensity windVel prev) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [tetherShootState, ih]

/-- Initial winch state ($k = 0$, corresponding to node $N$ with $\mathbf{p}_{N+1} = 0$). -/
@[simp] lemma tetherShootState_zero (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (airDensity : ℝ → ℝ) (windVel : ℝ → ℝ³) (z : Fin 3 → ℝ) :
    tetherShootState p lTether p_a v_a airDensity windVel z 0 =
      (winchForceN z, winchNodePosN (segmentNomLength p lTether) z, 0) := rfl

/-- Recursive step of `Papers.arxiv_2407_14258.tetherShootState`. -/
@[simp] lemma tetherShootState_succ (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (airDensity : ℝ → ℝ) (windVel : ℝ → ℝ³) (z : Fin 3 → ℝ) (k : ℕ) :
    tetherShootState p lTether p_a v_a airDensity windVel z (k + 1) =
      tetherShootStep p lTether p_a v_a airDensity windVel
        (tetherShootState p lTether p_a v_a airDensity windVel z k) := rfl

/-- Aircraft-end force and position $(\mathbf{f}_0, \mathbf{p}_0)$ produced by iterating the
lower-segment quasi-static shooting chain for $N = p.\mathrm{numInternalNodes}$ steps. -/
noncomputable def tetherShootChain (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (airDensity : ℝ → ℝ) (windVel : ℝ → ℝ³) (z : Fin 3 → ℝ) : ℝ³ × ℝ³ :=
  let s := tetherShootState p lTether p_a v_a airDensity windVel z p.numInternalNodes
  (s.1, s.2.1)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.tetherShootChain`. -/
lemma tetherShootChain_def (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (airDensity : ℝ → ℝ) (windVel : ℝ → ℝ³) (z : Fin 3 → ℝ) :
    tetherShootChain p lTether p_a v_a airDensity windVel z =
      ((tetherShootState p lTether p_a v_a airDensity windVel z p.numInternalNodes).1,
        (tetherShootState p lTether p_a v_a airDensity windVel z p.numInternalNodes).2.1) := rfl

/-- Aircraft-end constraint force $\mathbf{f}_0$ output by
`Papers.arxiv_2407_14258.tetherShootChain`. -/
@[simp] lemma fst_tetherShootChain (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (airDensity : ℝ → ℝ) (windVel : ℝ → ℝ³) (z : Fin 3 → ℝ) :
    (tetherShootChain p lTether p_a v_a airDensity windVel z).1 =
      (tetherShootState p lTether p_a v_a airDensity windVel z p.numInternalNodes).1 := rfl

/-- Aircraft-end tether position $\mathbf{p}_0$ output by
`Papers.arxiv_2407_14258.tetherShootChain`. -/
@[simp] lemma snd_tetherShootChain (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (airDensity : ℝ → ℝ) (windVel : ℝ → ℝ³) (z : Fin 3 → ℝ) :
    (tetherShootChain p lTether p_a v_a airDensity windVel z).2 =
      (tetherShootState p lTether p_a v_a airDensity windVel z p.numInternalNodes).2.1 := rfl

/-- Algebraic consistency residual $\mathbf{p}_a^{\mathcal{W}} - \mathbf{p}_0$ for the
quasi-static tether boundary value problem. -/
noncomputable def tetherAlgebraicResidual (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (airDensity : ℝ → ℝ) (windVel : ℝ → ℝ³) (z : Fin 3 → ℝ) : ℝ³ :=
  p_a - (tetherShootChain p lTether p_a v_a airDensity windVel z).2

/-- Definitional unfolding of `Papers.arxiv_2407_14258.tetherAlgebraicResidual`. -/
lemma tetherAlgebraicResidual_def (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (airDensity : ℝ → ℝ) (windVel : ℝ → ℝ³) (z : Fin 3 → ℝ) :
    tetherAlgebraicResidual p lTether p_a v_a airDensity windVel z =
      p_a - (tetherShootChain p lTether p_a v_a airDensity windVel z).2 := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.tetherAlgebraicResidual`. -/
@[simp] lemma tetherAlgebraicResidual_apply (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (airDensity : ℝ → ℝ) (windVel : ℝ → ℝ³) (z : Fin 3 → ℝ) (i : Fin 3) :
    (tetherAlgebraicResidual p lTether p_a v_a airDensity windVel z).ofLp i =
      p_a.ofLp i - (tetherShootChain p lTether p_a v_a airDensity windVel z).2.ofLp i := rfl

/-- Vanishing of the tether algebraic residual is equivalent to matching the aircraft position. -/
theorem tetherAlgebraicResidual_eq_zero_iff (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (airDensity : ℝ → ℝ) (windVel : ℝ → ℝ³) (z : Fin 3 → ℝ) :
    tetherAlgebraicResidual p lTether p_a v_a airDensity windVel z = 0 ↔
      (tetherShootChain p lTether p_a v_a airDensity windVel z).2 = p_a := by
  rw [tetherAlgebraicResidual_def, sub_eq_zero, eq_comm]

private lemma tetherShootState_fst_eq_sum (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (airDensity : ℝ → ℝ) (windVel : ℝ → ℝ³) (z : Fin 3 → ℝ) (n : ℕ) :
    (tetherShootState p lTether p_a v_a airDensity windVel z n).1 =
      winchForceN z +
        ∑ k : Fin n,
          (nodeMass p lTether •
              tetherNodeAccel p_a v_a
                (tetherShootState p lTether p_a v_a airDensity windVel z k).2.1 -
            tetherNodeDrag p lTether p_a v_a airDensity windVel
              (tetherShootState p lTether p_a v_a airDensity windVel z k).2.1
              (tetherShootState p lTether p_a v_a airDensity windVel z k).2.2 +
            (nodeMass p lTether * p.gravity) • EuclideanSpace.basisFun (Fin 3) ℝ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [tetherShootState_succ, fst_tetherShootStep, ih, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      abel

/-- **Global telescoping force balance along the quasi-static shooting chain**:
the aircraft-end constraint force $\mathbf{f}_0$ equals the winch force $\mathbf{f}_N$ plus the
sum of inertial, negative aerodynamic drag, and gravitational forces over all $N$ shooting nodes. -/
theorem tetherForceZero_eq_sum_forces (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (airDensity : ℝ → ℝ) (windVel : ℝ → ℝ³) (z : Fin 3 → ℝ) :
    (tetherShootChain p lTether p_a v_a airDensity windVel z).1 =
      winchForceN z +
        ∑ k : Fin p.numInternalNodes,
          (nodeMass p lTether •
              tetherNodeAccel p_a v_a
                (tetherShootState p lTether p_a v_a airDensity windVel z k).2.1 -
            tetherNodeDrag p lTether p_a v_a airDensity windVel
              (tetherShootState p lTether p_a v_a airDensity windVel z k).2.1
              (tetherShootState p lTether p_a v_a airDensity windVel z k).2.2 +
            (nodeMass p lTether * p.gravity) • EuclideanSpace.basisFun (Fin 3) ℝ 2) := by
  rw [fst_tetherShootChain]
  exact tetherShootState_fst_eq_sum p lTether p_a v_a airDensity windVel z p.numInternalNodes

/-- Right-hand side of the literal upper-segment force balance equation using
$\Delta \mathbf{p}_j = \mathbf{p}_{j-1}(\mathbf{f}_{\mathrm{cand}}) - \mathbf{p}_j$ as a
function of a candidate next constraint force $\mathbf{f}_{\mathrm{cand}}$. -/
noncomputable def literalUpperStepForceRhs (p : TetherParams) (lTether airDensity : ℝ)
    (p_a v_a vWind f_j p_j f_cand : ℝ³) : ℝ³ :=
  let dp := nextTetherNodePos p lTether p_j f_cand - p_j
  let vRel := relWindVel (tetherNodeVel p_a v_a p_j) vWind
  let fDrag := segmentDragForce p airDensity (segmentNomLength p lTether) (velNormal dp vRel)
  let m := nodeMass p lTether
  f_j + m • tetherNodeAccel p_a v_a p_j - fDrag +
    (m * p.gravity) • EuclideanSpace.basisFun (Fin 3) ℝ 2

/-- Definitional unfolding of `Papers.arxiv_2407_14258.literalUpperStepForceRhs`. -/
lemma literalUpperStepForceRhs_def (p : TetherParams) (lTether airDensity : ℝ)
    (p_a v_a vWind f_j p_j f_cand : ℝ³) :
    literalUpperStepForceRhs p lTether airDensity p_a v_a vWind f_j p_j f_cand =
      f_j + nodeMass p lTether • tetherNodeAccel p_a v_a p_j -
        segmentDragForce p airDensity (segmentNomLength p lTether)
          (velNormal (nextTetherNodePos p lTether p_j f_cand - p_j)
            (relWindVel (tetherNodeVel p_a v_a p_j) vWind)) +
        (nodeMass p lTether * p.gravity) • EuclideanSpace.basisFun (Fin 3) ℝ 2 := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.literalUpperStepForceRhs`. -/
@[simp] lemma literalUpperStepForceRhs_apply (p : TetherParams) (lTether airDensity : ℝ)
    (p_a v_a vWind f_j p_j f_cand : ℝ³) (i : Fin 3) :
    (literalUpperStepForceRhs p lTether airDensity p_a v_a vWind f_j p_j f_cand).ofLp i =
      f_j.ofLp i + nodeMass p lTether * (tetherNodeAccel p_a v_a p_j).ofLp i -
        (segmentDragForce p airDensity (segmentNomLength p lTether)
          (velNormal (nextTetherNodePos p lTether p_j f_cand - p_j)
            (relWindVel (tetherNodeVel p_a v_a p_j) vWind))).ofLp i +
        (nodeMass p lTether * p.gravity) * (EuclideanSpace.basisFun (Fin 3) ℝ 2).ofLp i := rfl

/-- Concrete non-degenerate `Papers.arxiv_2407_14258.TetherParams` instance with $N = 2$ shooting
steps ($3$ lumped
masses) and strictly positive physical parameters. -/
def sampleTetherParams : TetherParams where
  numInternalNodes := 2
  density := 1
  diameter := 1
  dragCoeff := 2
  youngModulus := 1
  area := 1
  gravity := 10
  density_pos := by norm_num
  diameter_pos := by norm_num
  dragCoeff_nonneg := by norm_num
  youngModulus_pos := by norm_num
  area_pos := by norm_num
  gravity_nonneg := by norm_num
  numInternalNodes_pos := by norm_num

/-- Definitional unfolding of `Papers.arxiv_2407_14258.sampleTetherParams`. -/
lemma sampleTetherParams_def :
    sampleTetherParams =
      { numInternalNodes := 2, density := 1, diameter := 1, dragCoeff := 2, youngModulus := 1,
        area := 1, gravity := 10, density_pos := by norm_num, diameter_pos := by norm_num,
        dragCoeff_nonneg := by norm_num, youngModulus_pos := by norm_num,
        area_pos := by norm_num, gravity_nonneg := by norm_num,
        numInternalNodes_pos := by norm_num } := rfl

/-- Number of internal shooting steps in `Papers.arxiv_2407_14258.sampleTetherParams`. -/
@[simp] lemma sampleTetherParams_numInternalNodes : sampleTetherParams.numInternalNodes = 2 := rfl
/-- Linear density in `Papers.arxiv_2407_14258.sampleTetherParams`. -/
@[simp] lemma sampleTetherParams_density : sampleTetherParams.density = 1 := rfl
/-- Cable diameter in `Papers.arxiv_2407_14258.sampleTetherParams`. -/
@[simp] lemma sampleTetherParams_diameter : sampleTetherParams.diameter = 1 := rfl
/-- Drag coefficient in `Papers.arxiv_2407_14258.sampleTetherParams`. -/
@[simp] lemma sampleTetherParams_dragCoeff : sampleTetherParams.dragCoeff = 2 := rfl
/-- Young's modulus in `Papers.arxiv_2407_14258.sampleTetherParams`. -/
@[simp] lemma sampleTetherParams_youngModulus : sampleTetherParams.youngModulus = 1 := rfl
/-- Cross-sectional area in `Papers.arxiv_2407_14258.sampleTetherParams`. -/
@[simp] lemma sampleTetherParams_area : sampleTetherParams.area = 1 := rfl
/-- Gravitational acceleration in `Papers.arxiv_2407_14258.sampleTetherParams`. -/
@[simp] lemma sampleTetherParams_gravity : sampleTetherParams.gravity = 10 := rfl

/-- **Causal drag-coupling witness**: under the literal upper-segment difference
$\Delta \mathbf{p}_j = \mathbf{p}_{j-1} - \mathbf{p}_j$, the right-hand side of the node force
balance produces strictly distinct values on two nonzero candidate vectors $\mathbf{e}_0$ and
$\mathbf{e}_1$, showing that the literal equations form an implicit coupled relation in
$\mathbf{f}_{j-1}$ rather than an explicit update from $(\mathbf{f}_j, \mathbf{p}_j)$ alone. -/
theorem erratum_tether_drag_causal_coupling :
    let e0 := EuclideanSpace.basisFun (Fin 3) ℝ 0
    let e1 := EuclideanSpace.basisFun (Fin 3) ℝ 1
    literalUpperStepForceRhs sampleTetherParams 3 1 e0 e1 0 e0 e0 e0 ≠
      literalUpperStepForceRhs sampleTetherParams 3 1 e0 e1 0 e0 e0 e1 := by
  intro e0 e1 h
  have hon := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal
  have he0_norm : ‖e0‖ = 1 := hon.1 0
  have he1_norm : ‖e1‖ = 1 := hon.1 1
  have he01 : ⟪e0, e1⟫ = 0 := hon.2 (by decide)
  have hvel : tetherNodeVel e0 e1 e0 = e1 :=
    tetherNodeVel_at_aircraft (hon.ne_zero 0) e1
  have hseg : segmentNomLength sampleTetherParams 3 = 1 := by
    rw [segmentNomLength_def, sampleTetherParams_numInternalNodes]; norm_num
  have hhooke0 : hookeStrainedLength sampleTetherParams 3 e0 = 2 := by
    rw [hookeStrainedLength_def, hseg, he0_norm, sampleTetherParams_youngModulus,
      sampleTetherParams_area]; norm_num
  have hhooke1 : hookeStrainedLength sampleTetherParams 3 e1 = 2 := by
    rw [hookeStrainedLength_def, hseg, he1_norm, sampleTetherParams_youngModulus,
      sampleTetherParams_area]; norm_num
  have hdp0 : nextTetherNodePos sampleTetherParams 3 e0 e0 - e0 = (2 : ℝ) • e0 := by
    rw [nextTetherNodePos_def, add_sub_cancel_left, hhooke0, he0_norm, div_one]
  have hdp1 : nextTetherNodePos sampleTetherParams 3 e0 e1 - e0 = (2 : ℝ) • e1 := by
    rw [nextTetherNodePos_def, add_sub_cancel_left, hhooke1, he1_norm, div_one]
  have hv0 : velNormal ((2 : ℝ) • e0) e1 = e1 := by
    rw [velNormal_def, velParallel_def, real_inner_smul_left, he01, mul_zero, zero_div,
      zero_smul, sub_zero]
  have hv1 : velNormal ((2 : ℝ) • e1) e1 = 0 := by
    rw [velNormal_def, velParallel_def, real_inner_smul_left, real_inner_self_eq_norm_sq,
      he1_norm, one_pow, mul_one, norm_smul, he1_norm, mul_one, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), smul_smul]
    have hcoeff : (2 : ℝ) / 2 ^ 2 * 2 = 1 := by norm_num
    rw [hcoeff, one_smul, sub_self]
  have hdrag0 :
      segmentDragForce sampleTetherParams 1 (segmentNomLength sampleTetherParams 3) e1 = -e1 := by
    rw [segmentDragForce_def, hseg, he1_norm, sampleTetherParams_diameter,
      sampleTetherParams_dragCoeff]; norm_num
  have hdrag1 :
      segmentDragForce sampleTetherParams 1 (segmentNomLength sampleTetherParams 3) 0 = 0 :=
    segmentDragForce_zero _ _ _
  have h1 := congrArg (fun v : ℝ³ ↦ v.ofLp 1) h
  simp only [literalUpperStepForceRhs_apply, hvel, relWindVel_def, sub_zero, hdp0, hdp1, hv0, hv1,
    hdrag0, hdrag1] at h1
  have hneg : (-e1).ofLp 1 = -1 := by simp [e1, EuclideanSpace.basisFun_apply]
  rw [hneg, PiLp.zero_apply] at h1
  linarith

end QuasiStaticShooting


end

end Papers.arxiv_2407_14258
