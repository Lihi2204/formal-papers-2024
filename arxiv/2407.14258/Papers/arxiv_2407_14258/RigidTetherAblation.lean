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

public import Papers.arxiv_2407_14258.TetherMechanics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Rigid Tether Ablation and Virtual-Work Integrals (`arXiv:2407.14258`)

Formalization of the Section 4.1 simplified rigid-tether ablation model from Omid Heydarnia,
Jolan Wauters, Tom Lefebvre, and Guillaume Crevecoeur, *Optimal Path Planning of Airborne Wind
Energy Systems with a Flexible Tether* (`arXiv:2407.14258`, <https://arxiv.org/abs/2407.14258>),
in `EuclideanSpace ℝ (Fin 3)`:

1. **Rigid-tether ablation shooting recursion**:
   `rigidTetherShootStep`, `rigidTetherShootState`, `rigidTetherShoot`, and reduction from the
   full quasi-static step under zero air density and gravity
   (`tetherShootStep_of_zero_drag_gravity`).
2. **Collinearity and massless closed-form tension solution**:
   `rigidTetherShootState_collinear`, `rigidTetherShoot_collinear`, `masslessTetherNodeTipPos`,
   `masslessTetherNodeTipPos_eq_closedForm`, and `existsUnique_masslessTetherNodeTipPos_eq`.
3. **Continuous virtual-work aerodynamic drag and gravity integrals**
   (`\label{eq:tether_drag_ablation}`, `clean_main.tex:464`):
   `rigidTetherWholeDrag`, `rigidTetherWholeGravity`,
   `integral_virtualWork_tetherDrag_eq_rigidTetherWholeDrag`, and
   `integral_virtualWork_tetherGravity_eq_rigidTetherWholeGravity`.

## Main declarations

- `Papers.arxiv_2407_14258.rigidTetherShootStep`, `Papers.arxiv_2407_14258.rigidTetherShoot`.
- `Papers.arxiv_2407_14258.rigidTetherShoot_collinear`,
  `Papers.arxiv_2407_14258.masslessTetherNodeTipPos`,
  `Papers.arxiv_2407_14258.masslessTetherNodeTipPos_eq_closedForm`,
  `Papers.arxiv_2407_14258.existsUnique_masslessTetherNodeTipPos_eq`.
- `Papers.arxiv_2407_14258.rigidTetherWholeDrag`,
  `Papers.arxiv_2407_14258.integral_virtualWork_tetherDrag_eq_rigidTetherWholeDrag`,
  `Papers.arxiv_2407_14258.rigidTetherWholeGravity`,
  `Papers.arxiv_2407_14258.integral_virtualWork_tetherGravity_eq_rigidTetherWholeGravity`.

## Source correspondence

- Section 4.1 (`\label{eq:tether_forces_ablation}`,
  `clean_main.tex:449-465`): `rigidTetherShoot`, `rigidTetherShoot_collinear`,
  `masslessTetherNodeTipPos`, `rigidTetherWholeDrag`, `rigidTetherWholeGravity`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2407_14258

@[expose] public section

open InnerProductGeometry WithLp
open scoped RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section RigidTetherAblation

/-- One rigid-tether shooting step obtained by dropping aerodynamic drag and gravity from
`Papers.arxiv_2407_14258.tetherShootStep`. -/
noncomputable def rigidTetherShootStep (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (state : ℝ³ × ℝ³) : ℝ³ × ℝ³ :=
  let fNext := state.1 + nodeMass p lTether • tetherNodeAccel p_a v_a state.2
  (fNext, nextTetherNodePos p lTether state.2 fNext)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.rigidTetherShootStep`. -/
lemma rigidTetherShootStep_def (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (state : ℝ³ × ℝ³) :
    rigidTetherShootStep p lTether p_a v_a state =
      (state.1 + nodeMass p lTether • tetherNodeAccel p_a v_a state.2,
        nextTetherNodePos p lTether state.2
          (state.1 + nodeMass p lTether • tetherNodeAccel p_a v_a state.2)) := rfl

/-- Force component produced by `Papers.arxiv_2407_14258.rigidTetherShootStep`. -/
@[simp] lemma fst_rigidTetherShootStep (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (state : ℝ³ × ℝ³) :
    (rigidTetherShootStep p lTether p_a v_a state).1 =
      state.1 + nodeMass p lTether • tetherNodeAccel p_a v_a state.2 := rfl

/-- Position component produced by `Papers.arxiv_2407_14258.rigidTetherShootStep`. -/
@[simp] lemma snd_rigidTetherShootStep (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (state : ℝ³ × ℝ³) :
    (rigidTetherShootStep p lTether p_a v_a state).2 =
      nextTetherNodePos p lTether state.2
        (rigidTetherShootStep p lTether p_a v_a state).1 := rfl

/-- When air density and gravity vanish, `Papers.arxiv_2407_14258.tetherShootStep` reduces exactly
to
`Papers.arxiv_2407_14258.rigidTetherShootStep`. -/
theorem tetherShootStep_of_zero_drag_gravity (p : TetherParams) (hg : p.gravity = 0)
    (lTether : ℝ) (p_a v_a : ℝ³) (windVel : ℝ → ℝ³) (fCurr pCurr pPrev : ℝ³) :
    let step := tetherShootStep p lTether p_a v_a (fun _ ↦ 0) windVel (fCurr, pCurr, pPrev)
    (step.1, step.2.1) = rigidTetherShootStep p lTether p_a v_a (fCurr, pCurr) := by
  ext i <;>
    simp [tetherShootStep_def, tetherNodeDrag_def, segmentDragForce_def, hg,
      rigidTetherShootStep_def]

/-- Intermediate rigid-tether state $(\mathbf{f}_{N-k}, \mathbf{p}_{N-k})$ after $k$ shooting
steps from the winch. -/
noncomputable def rigidTetherShootState (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (z : Fin 3 → ℝ) : ℕ → ℝ³ × ℝ³
  | 0 => (winchForceN z, winchNodePosN (segmentNomLength p lTether) z)
  | k + 1 =>
      rigidTetherShootStep p lTether p_a v_a (rigidTetherShootState p lTether p_a v_a z k)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.rigidTetherShootState`. -/
lemma rigidTetherShootState_def (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (z : Fin 3 → ℝ) (k : ℕ) :
    rigidTetherShootState p lTether p_a v_a z k =
      Nat.rec
        (winchForceN z, winchNodePosN (segmentNomLength p lTether) z)
        (fun _ prev ↦ rigidTetherShootStep p lTether p_a v_a prev) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rigidTetherShootState, ih]

/-- Initial rigid-tether winch state at $k = 0$. -/
@[simp] lemma rigidTetherShootState_zero (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (z : Fin 3 → ℝ) :
    rigidTetherShootState p lTether p_a v_a z 0 =
      (winchForceN z, winchNodePosN (segmentNomLength p lTether) z) := rfl

/-- Recursive step of `Papers.arxiv_2407_14258.rigidTetherShootState`. -/
@[simp] lemma rigidTetherShootState_succ (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (z : Fin 3 → ℝ) (k : ℕ) :
    rigidTetherShootState p lTether p_a v_a z (k + 1) =
      rigidTetherShootStep p lTether p_a v_a (rigidTetherShootState p lTether p_a v_a z k) := rfl

/-- Aircraft-end force and position $(\mathbf{f}_0, \mathbf{p}_0)$ produced by the rigid-tether
ablation shooting chain. -/
noncomputable def rigidTetherShoot (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (z : Fin 3 → ℝ) : ℝ³ × ℝ³ :=
  rigidTetherShootState p lTether p_a v_a z p.numInternalNodes

/-- Definitional unfolding of `Papers.arxiv_2407_14258.rigidTetherShoot`. -/
lemma rigidTetherShoot_def (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³) (z : Fin 3 → ℝ) :
    rigidTetherShoot p lTether p_a v_a z =
      rigidTetherShootState p lTether p_a v_a z p.numInternalNodes := rfl

/-- Aircraft-end force of `Papers.arxiv_2407_14258.rigidTetherShoot`. -/
@[simp] lemma fst_rigidTetherShoot (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (z : Fin 3 → ℝ) :
    (rigidTetherShoot p lTether p_a v_a z).1 =
      (rigidTetherShootState p lTether p_a v_a z p.numInternalNodes).1 := rfl

/-- Aircraft-end position of `Papers.arxiv_2407_14258.rigidTetherShoot`. -/
@[simp] lemma snd_rigidTetherShoot (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (z : Fin 3 → ℝ) :
    (rigidTetherShoot p lTether p_a v_a z).2 =
      (rigidTetherShootState p lTether p_a v_a z p.numInternalNodes).2 := rfl

/-- Scalar radial tension and position recurrence $(T_k, r_k)$ along a straight rigid tether in
direction $\mathbf{u}$ with aircraft position $r_a \mathbf{u}$. -/
noncomputable def rigidCollinearTensionPos (p : TetherParams) (lTether r_a : ℝ) (u v_a : ℝ³)
    (T0 : ℝ) : ℕ → ℝ × ℝ
  | 0 => (T0, segmentNomLength p lTether)
  | k + 1 =>
      let prev := rigidCollinearTensionPos p lTether r_a u v_a T0 k
      let Tnext := prev.1 - nodeMass p lTether * ‖tetherAngVel (r_a • u) v_a‖ ^ 2 * prev.2
      (Tnext, prev.2 + segmentNomLength p lTether * (1 + Tnext / (p.youngModulus * p.area)))

/-- Definitional unfolding of `Papers.arxiv_2407_14258.rigidCollinearTensionPos`. -/
lemma rigidCollinearTensionPos_def (p : TetherParams) (lTether r_a : ℝ) (u v_a : ℝ³) (T0 : ℝ)
    (k : ℕ) :
    rigidCollinearTensionPos p lTether r_a u v_a T0 k =
      Nat.rec (T0, segmentNomLength p lTether)
        (fun _ prev ↦
          let Tnext :=
            prev.1 - nodeMass p lTether * ‖tetherAngVel (r_a • u) v_a‖ ^ 2 * prev.2
          (Tnext, prev.2 + segmentNomLength p lTether * (1 + Tnext / (p.youngModulus * p.area))))
        k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rigidCollinearTensionPos, ih]

/-- Initial scalar tension and position at the winch node ($k = 0$). -/
@[simp] lemma rigidCollinearTensionPos_zero (p : TetherParams) (lTether r_a : ℝ) (u v_a : ℝ³)
    (T0 : ℝ) :
    rigidCollinearTensionPos p lTether r_a u v_a T0 0 = (T0, segmentNomLength p lTether) := rfl

/-- Recursive step of `Papers.arxiv_2407_14258.rigidCollinearTensionPos`. -/
@[simp] lemma rigidCollinearTensionPos_succ (p : TetherParams) (lTether r_a : ℝ) (u v_a : ℝ³)
    (T0 : ℝ) (k : ℕ) :
    rigidCollinearTensionPos p lTether r_a u v_a T0 (k + 1) =
      let prev := rigidCollinearTensionPos p lTether r_a u v_a T0 k
      let Tnext := prev.1 - nodeMass p lTether * ‖tetherAngVel (r_a • u) v_a‖ ^ 2 * prev.2
      (Tnext, prev.2 + segmentNomLength p lTether * (1 + Tnext / (p.youngModulus * p.area))) := rfl

/-- **Collinearity & Centrifugal Tension Theorem (intermediate nodes)**: when $\mathbf{u}$ is the
winch unit direction, $\mathbf{p}_a = r_a \mathbf{u}$ is parallel to $\mathbf{u}$, $l > 0$, and
positive radial tension persists through step $k$, both the force and position at step $k$ are
strictly positive scalar multiples of $\mathbf{u}$. -/
theorem rigidTetherShootState_collinear (p : TetherParams) {lTether r_a : ℝ} (hl : 0 < lTether)
    (v_a : ℝ³) (z : Fin 3 → ℝ) (k : ℕ)
    (hpos : ∀ j ≤ k, 0 < (rigidCollinearTensionPos p lTether r_a
      (winchUnitDir (z 0) (z 1)) v_a (z 2) j).1) :
    let u := winchUnitDir (z 0) (z 1)
    let tr := rigidCollinearTensionPos p lTether r_a u v_a (z 2) k
    rigidTetherShootState p lTether (r_a • u) v_a z k = (tr.1 • u, tr.2 • u) ∧
      0 < tr.1 ∧ 0 < tr.2 := by
  induction k with
  | zero =>
      refine ⟨?_, hpos 0 (le_refl 0), segmentNomLength_pos p hl⟩
      simp [winchForceN_def, winchNodePosN_def]
  | succ k ih =>
      have hpos_k : ∀ j ≤ k, 0 < (rigidCollinearTensionPos p lTether r_a
          (winchUnitDir (z 0) (z 1)) v_a (z 2) j).1 :=
        fun j hj ↦ hpos j (Nat.le_succ_of_le hj)
      rcases ih hpos_k with ⟨hstate, -, _⟩
      set u := winchUnitDir (z 0) (z 1)
      set prev := rigidCollinearTensionPos p lTether r_a u v_a (z 2) k
      set Tnext := prev.1 - nodeMass p lTether * ‖tetherAngVel (r_a • u) v_a‖ ^ 2 * prev.2
      have hTnext : 0 < Tnext := hpos (k + 1) (le_refl (k + 1))
      have hu_norm : ‖u‖ = 1 := norm_winchUnitDir_eq_one (z 0) (z 1)
      have hfnext :
          (rigidTetherShootState p lTether (r_a • u) v_a z (k + 1)).1 = Tnext • u := by
        rw [rigidTetherShootState_succ, hstate, fst_rigidTetherShootStep,
          tetherNodeAccel_along_dir u r_a prev.2 v_a, smul_smul, ← add_smul]
        congr 1; ring
      have hnorm_fnext : ‖Tnext • u‖ = Tnext := by
        rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_of_pos hTnext]
      have hpnext :
          (rigidTetherShootState p lTether (r_a • u) v_a z (k + 1)).2 =
            (prev.2 + segmentNomLength p lTether *
              (1 + Tnext / (p.youngModulus * p.area))) • u := by
        rw [rigidTetherShootState_succ, snd_rigidTetherShootStep, ← rigidTetherShootState_succ,
          hfnext, hstate, nextTetherNodePos_def, hookeStrainedLength_def, hnorm_fnext, smul_smul,
          div_mul_cancel₀ _ (ne_of_gt hTnext), ← add_smul]
      have hrnext :
          0 < prev.2 + segmentNomLength p lTether * (1 + Tnext / (p.youngModulus * p.area)) := by
        have hls := segmentNomLength_pos p hl
        have hea := mul_pos p.youngModulus_pos p.area_pos
        positivity
      refine ⟨?_, hTnext, hrnext⟩
      ext1 <;> [exact hfnext; exact hpnext]

/-- **Collinearity & Centrifugal Tension Theorem**: when $\mathbf{p}_a = r_a \mathbf{u}$ is parallel
to the winch direction $\mathbf{u} = \mathrm{winchUnitDir}(\phi_N, \theta_N)$, $l > 0$, and positive
radial tension persists at every node, every intermediate force $\mathbf{f}_j$ and position
$\mathbf{p}_j$ is a positive scalar multiple of $\mathbf{u}$, and for $r_a > 0$, the winch force
$\mathbf{f}_N$ points directly toward $\mathbf{p}_a$. -/
theorem rigidTetherShoot_collinear (p : TetherParams) {lTether r_a : ℝ} (hl : 0 < lTether)
    (v_a : ℝ³) (z : Fin 3 → ℝ)
    (hpos : ∀ j ≤ p.numInternalNodes, 0 < (rigidCollinearTensionPos p lTether r_a
      (winchUnitDir (z 0) (z 1)) v_a (z 2) j).1) :
    let u := winchUnitDir (z 0) (z 1)
    (∀ j ≤ p.numInternalNodes,
      let tr := rigidCollinearTensionPos p lTether r_a u v_a (z 2) j
      rigidTetherShootState p lTether (r_a • u) v_a z j = (tr.1 • u, tr.2 • u) ∧
        0 < tr.1 ∧ 0 < tr.2) ∧
    (0 < r_a → winchForceN z = (z 2 / ‖r_a • u‖) • (r_a • u)) := by
  intro u
  refine ⟨fun j hj ↦ ?_, fun hr ↦ ?_⟩
  · exact rigidTetherShootState_collinear p hl v_a z j (fun i hi ↦ hpos i (le_trans hi hj))
  · have hu : ‖u‖ = 1 := norm_winchUnitDir_eq_one (z 0) (z 1)
    have hnorm : ‖r_a • u‖ = r_a := by
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    rw [winchForceN_def, hnorm, smul_smul, div_mul_cancel₀ _ (ne_of_gt hr)]

/-- Sequence of massless rigid-tether node positions obtained by advancing $k$ segments from the
winch with constant force $\mathbf{f}_N$. -/
noncomputable def masslessTetherPosSeq (p : TetherParams) (lTether : ℝ) (z : Fin 3 → ℝ) :
    ℕ → ℝ³
  | 0 => winchNodePosN (segmentNomLength p lTether) z
  | k + 1 => nextTetherNodePos p lTether (masslessTetherPosSeq p lTether z k) (winchForceN z)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.masslessTetherPosSeq`. -/
lemma masslessTetherPosSeq_def (p : TetherParams) (lTether : ℝ) (z : Fin 3 → ℝ) (k : ℕ) :
    masslessTetherPosSeq p lTether z k =
      Nat.rec (winchNodePosN (segmentNomLength p lTether) z)
        (fun _ prev ↦ nextTetherNodePos p lTether prev (winchForceN z)) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [masslessTetherPosSeq, ih]

/-- Initial node position of `Papers.arxiv_2407_14258.masslessTetherPosSeq` at the winch. -/
@[simp] lemma masslessTetherPosSeq_zero (p : TetherParams) (lTether : ℝ) (z : Fin 3 → ℝ) :
    masslessTetherPosSeq p lTether z 0 = winchNodePosN (segmentNomLength p lTether) z := rfl

/-- Recursive step of `Papers.arxiv_2407_14258.masslessTetherPosSeq`. -/
@[simp] lemma masslessTetherPosSeq_succ (p : TetherParams) (lTether : ℝ) (z : Fin 3 → ℝ)
    (k : ℕ) :
    masslessTetherPosSeq p lTether z (k + 1) =
      nextTetherNodePos p lTether (masslessTetherPosSeq p lTether z k) (winchForceN z) := rfl

/-- Aircraft-end position $\mathbf{p}_0$ of a massless rigid tether ($m_j = 0$) after
$N = p.\mathrm{numInternalNodes}$ Hooke-elastic segments from the winch. -/
noncomputable def masslessTetherNodeTipPos (p : TetherParams) (lTether : ℝ)
    (z : Fin 3 → ℝ) : ℝ³ :=
  masslessTetherPosSeq p lTether z p.numInternalNodes

/-- Definitional unfolding of `Papers.arxiv_2407_14258.masslessTetherNodeTipPos`. -/
lemma masslessTetherNodeTipPos_def (p : TetherParams) (lTether : ℝ) (z : Fin 3 → ℝ) :
    masslessTetherNodeTipPos p lTether z =
      masslessTetherPosSeq p lTether z p.numInternalNodes := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.masslessTetherNodeTipPos`. -/
@[simp] lemma masslessTetherNodeTipPos_apply (p : TetherParams) (lTether : ℝ) (z : Fin 3 → ℝ)
    (i : Fin 3) :
    (masslessTetherNodeTipPos p lTether z).ofLp i =
      (masslessTetherPosSeq p lTether z p.numInternalNodes).ofLp i := rfl

/-- At zero aircraft velocity $\mathbf{v}_a = 0$ (where centrifugal acceleration vanishes),
`Papers.arxiv_2407_14258.rigidTetherShoot` yields the exact same tip position as
`Papers.arxiv_2407_14258.masslessTetherNodeTipPos`. -/
theorem rigidTetherShoot_zero_vel_snd_eq_massless (p : TetherParams) (lTether : ℝ)
    (p_a : ℝ³) (z : Fin 3 → ℝ) :
    (rigidTetherShoot p lTether p_a 0 z).2 = masslessTetherNodeTipPos p lTether z := by
  have hseq : ∀ k : ℕ,
      rigidTetherShootState p lTether p_a 0 z k =
        (winchForceN z, masslessTetherPosSeq p lTether z k) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        simp only [rigidTetherShootState_succ, ih, rigidTetherShootStep_def, tetherNodeAccel_def,
          tetherAngVel_zero_right, cross3_zero_left, smul_zero, add_zero,
          masslessTetherPosSeq_succ]
  rw [snd_rigidTetherShoot, hseq, masslessTetherNodeTipPos_def]

private lemma masslessTetherPosSeq_eq_closedForm (p : TetherParams) (lTether : ℝ)
    {z : Fin 3 → ℝ} (hT : 0 < z 2) (k : ℕ) :
    masslessTetherPosSeq p lTether z k =
      (segmentNomLength p lTether +
        (k : ℝ) * segmentNomLength p lTether * (1 + z 2 / (p.youngModulus * p.area))) •
        winchUnitDir (z 0) (z 1) := by
  induction k with
  | zero => simp [winchNodePosN_def]
  | succ k ih =>
      have hnorm : ‖winchForceN z‖ = z 2 := norm_winchForceN (le_of_lt hT)
      rw [masslessTetherPosSeq_succ, ih, nextTetherNodePos_def, hookeStrainedLength_def, hnorm,
        winchForceN_def, smul_smul, div_mul_cancel₀ _ (ne_of_gt hT), ← add_smul]
      congr 1; push_cast; ring

/-- **Closed-form tip position for a massless rigid tether**: for strictly positive winch tension
$z_2 > 0$, $\mathbf{p}_0 = (L_s + N L_s (1 + z_2 / (E A))) \mathbf{u}(\phi_N, \theta_N)$. -/
theorem masslessTetherNodeTipPos_eq_closedForm (p : TetherParams) (lTether : ℝ)
    {z : Fin 3 → ℝ} (hT : 0 < z 2) :
    masslessTetherNodeTipPos p lTether z =
      (segmentNomLength p lTether +
        (p.numInternalNodes : ℝ) * segmentNomLength p lTether *
          (1 + z 2 / (p.youngModulus * p.area))) •
        winchUnitDir (z 0) (z 1) := by
  rw [masslessTetherNodeTipPos_def]
  exact masslessTetherPosSeq_eq_closedForm p lTether hT p.numInternalNodes

/-- Algebraic closed-form tension formula
$T = E A (\|\mathbf{p}_a\| - l_{\mathrm{tether}}) / (N L_s)$ solving the radial massless Hooke
length equation. -/
theorem masslessTether_radial_eq_iff (p : TetherParams) {lTether : ℝ} (hl : 0 < lTether)
    (p_a : ℝ³) (T : ℝ) :
    segmentNomLength p lTether +
        (p.numInternalNodes : ℝ) * segmentNomLength p lTether *
          (1 + T / (p.youngModulus * p.area)) = ‖p_a‖ ↔
      T = p.youngModulus * p.area * (‖p_a‖ - lTether) /
        ((p.numInternalNodes : ℝ) * segmentNomLength p lTether) := by
  have hN_pos : (0 : ℝ) < (p.numInternalNodes : ℝ) := by
    exact_mod_cast p.numInternalNodes_pos
  have hden1 : (p.numInternalNodes : ℝ) + 1 ≠ 0 := by positivity
  have hls : 0 < segmentNomLength p lTether := segmentNomLength_pos p hl
  have hea : 0 < p.youngModulus * p.area := mul_pos p.youngModulus_pos p.area_pos
  have hNls : (p.numInternalNodes : ℝ) * segmentNomLength p lTether ≠ 0 :=
    mul_ne_zero (ne_of_gt hN_pos) (ne_of_gt hls)
  have htotal :
      segmentNomLength p lTether + (p.numInternalNodes : ℝ) * segmentNomLength p lTether =
        lTether := by
    rw [segmentNomLength_def]; field_simp [hden1]; ring
  let c := (p.numInternalNodes : ℝ) * segmentNomLength p lTether / (p.youngModulus * p.area)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hrewrite :
      segmentNomLength p lTether +
          (p.numInternalNodes : ℝ) * segmentNomLength p lTether *
            (1 + T / (p.youngModulus * p.area)) = lTether + c * T := by
    dsimp [c]
    calc
      segmentNomLength p lTether +
          (p.numInternalNodes : ℝ) * segmentNomLength p lTether *
            (1 + T / (p.youngModulus * p.area))
        = (segmentNomLength p lTether +
            (p.numInternalNodes : ℝ) * segmentNomLength p lTether) +
            ((p.numInternalNodes : ℝ) * segmentNomLength p lTether /
              (p.youngModulus * p.area)) * T := by ring
      _ = lTether +
            ((p.numInternalNodes : ℝ) * segmentNomLength p lTether /
              (p.youngModulus * p.area)) * T := by rw [htotal]
  rw [hrewrite]
  have hsub : lTether + c * T = ‖p_a‖ ↔ c * T = ‖p_a‖ - lTether := by
    constructor <;> intro h <;> linarith
  have hdiv : c * T = ‖p_a‖ - lTether ↔ T = (‖p_a‖ - lTether) / c := by
    rw [mul_comm, eq_div_iff hc]
  have hrhs :
      (‖p_a‖ - lTether) / c =
        p.youngModulus * p.area * (‖p_a‖ - lTether) /
          ((p.numInternalNodes : ℝ) * segmentNomLength p lTether) := by
    dsimp [c]; field_simp [hNls, ne_of_gt hea]
  rw [hsub, hdiv, hrhs]

/-- **Unique algebraic radial tension for a massless tether**: for
$l_{\mathrm{tether}} > 0$ and $\|\mathbf{p}_a\| \ge l_{\mathrm{tether}}$, there exists a unique
nonnegative tension $T \ge 0$ solving the radial Hooke length equation, given by
$T = E A (\|\mathbf{p}_a\| - l_{\mathrm{tether}}) / (N L_s)$. -/
theorem existsUnique_masslessTether_radial_tension (p : TetherParams)
    {lTether : ℝ} (hl : 0 < lTether) {p_a : ℝ³} (hpa : lTether ≤ ‖p_a‖) :
    ∃! T : ℝ, 0 ≤ T ∧
      segmentNomLength p lTether +
        (p.numInternalNodes : ℝ) * segmentNomLength p lTether *
          (1 + T / (p.youngModulus * p.area)) = ‖p_a‖ := by
  let Tstar :=
    p.youngModulus * p.area * (‖p_a‖ - lTether) /
      ((p.numInternalNodes : ℝ) * segmentNomLength p lTether)
  have hN_pos : (0 : ℝ) < (p.numInternalNodes : ℝ) := by
    exact_mod_cast p.numInternalNodes_pos
  have hls : 0 < segmentNomLength p lTether := segmentNomLength_pos p hl
  have hea : 0 < p.youngModulus * p.area := mul_pos p.youngModulus_pos p.area_pos
  have hTstar_nonneg : 0 ≤ Tstar := by
    dsimp [Tstar]
    have hdiff : 0 ≤ ‖p_a‖ - lTether := sub_nonneg.mpr hpa
    positivity
  refine ⟨Tstar, ⟨hTstar_nonneg, ?_⟩, ?_⟩
  · exact (masslessTether_radial_eq_iff p hl p_a Tstar).mpr rfl
  · rintro T ⟨-, hT⟩; exact (masslessTether_radial_eq_iff p hl p_a T).mp hT

/-- Whenever `Papers.arxiv_2407_14258.masslessTetherNodeTipPos` equals $\mathbf{p}_a$ at positive
winch tension
$z_2 > 0$ (for $l_{\mathrm{tether}} > 0$), the tension is necessarily
$z_2 = E A (\|\mathbf{p}_a\| - l_{\mathrm{tether}}) / (N L_s)$. -/
theorem masslessTether_tension_eq_of_tipPos_eq (p : TetherParams)
    {lTether : ℝ} (hl : 0 < lTether) {p_a : ℝ³} {z : Fin 3 → ℝ} (hT : 0 < z 2)
    (htip : masslessTetherNodeTipPos p lTether z = p_a) :
    z 2 = p.youngModulus * p.area * (‖p_a‖ - lTether) /
      ((p.numInternalNodes : ℝ) * segmentNomLength p lTether) := by
  have hcf := masslessTetherNodeTipPos_eq_closedForm p lTether hT
  rw [htip] at hcf
  have hN_pos : (0 : ℝ) < (p.numInternalNodes : ℝ) := by
    exact_mod_cast p.numInternalNodes_pos
  have hls : 0 < segmentNomLength p lTether := segmentNomLength_pos p hl
  have hea : 0 < p.youngModulus * p.area := mul_pos p.youngModulus_pos p.area_pos
  have hrad_pos :
      0 < segmentNomLength p lTether + (p.numInternalNodes : ℝ) * segmentNomLength p lTether *
        (1 + z 2 / (p.youngModulus * p.area)) := by positivity
  have hnorm :
      ‖p_a‖ = segmentNomLength p lTether + (p.numInternalNodes : ℝ) * segmentNomLength p lTether *
        (1 + z 2 / (p.youngModulus * p.area)) := by
    rw [hcf, norm_smul, norm_winchUnitDir_eq_one, mul_one, Real.norm_eq_abs,
      abs_of_pos hrad_pos]
  exact (masslessTether_radial_eq_iff p hl p_a (z 2)).mp hnorm.symm

/-- **Unique positive tension solving the massless tip boundary condition**: for
$l_{\mathrm{tether}} > 0$, $\|\mathbf{p}_a\| > l_{\mathrm{tether}}$, and
$\mathbf{p}_a = \|\mathbf{p}_a\| \mathbf{u}(\phi_N, \theta_N)$, there exists a unique positive
tension $T > 0$ such that `Papers.arxiv_2407_14258.masslessTetherNodeTipPos` matches
$\mathbf{p}_a$, equal to
$E A (\|\mathbf{p}_a\| - l_{\mathrm{tether}}) / (N L_s)$. -/
theorem existsUnique_masslessTetherNodeTipPos_eq (p : TetherParams)
    {lTether : ℝ} (hl : 0 < lTether) {p_a : ℝ³} (hpa : lTether < ‖p_a‖) {φ_N θ_N : ℝ}
    (hdir : p_a = ‖p_a‖ • winchUnitDir φ_N θ_N) :
    ∃! T : ℝ, 0 < T ∧ masslessTetherNodeTipPos p lTether ![φ_N, θ_N, T] = p_a := by
  let Tstar :=
    p.youngModulus * p.area * (‖p_a‖ - lTether) /
      ((p.numInternalNodes : ℝ) * segmentNomLength p lTether)
  have hN_pos : (0 : ℝ) < (p.numInternalNodes : ℝ) := by
    exact_mod_cast p.numInternalNodes_pos
  have hls : 0 < segmentNomLength p lTether := segmentNomLength_pos p hl
  have hea : 0 < p.youngModulus * p.area := mul_pos p.youngModulus_pos p.area_pos
  have hTstar_pos : 0 < Tstar := by
    dsimp [Tstar]
    have hdiff : 0 < ‖p_a‖ - lTether := sub_pos.mpr hpa
    positivity
  have hu_ne : winchUnitDir φ_N θ_N ≠ 0 := winchUnitDir_ne_zero φ_N θ_N
  refine ⟨Tstar, ⟨hTstar_pos, ?_⟩, ?_⟩
  · have hcf := masslessTetherNodeTipPos_eq_closedForm p lTether (z := ![φ_N, θ_N, Tstar])
      (by simpa using hTstar_pos)
    have hrad := (masslessTether_radial_eq_iff p hl p_a Tstar).mpr rfl
    simpa [hrad, ← hdir] using hcf
  · rintro T ⟨hTpos, hTeq⟩
    have hcf := masslessTetherNodeTipPos_eq_closedForm p lTether (z := ![φ_N, θ_N, T])
      (by simpa using hTpos)
    rw [hcf, hdir] at hTeq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hTeq
    exact (masslessTether_radial_eq_iff p hl p_a T).mp (smul_left_injective ℝ hu_ne hTeq)

/-- Equivalent whole-tether aerodynamic drag force applied at the aircraft in the rigid-tether
ablation model: $\mathbf{f}_{\mathrm{tether}}^{\mathrm{drag}} =
-\frac{1}{8} \rho C_D l_{\mathrm{tether}} d_{\mathrm{tether}} \|\mathbf{v}_{a,\perp}\|
\mathbf{v}_{a,\perp}$. -/
noncomputable def rigidTetherWholeDrag (ρ C_D l d : ℝ) (v_a_perp : ℝ³) : ℝ³ :=
  (-(1 / 8 : ℝ) * ρ * C_D * l * d * ‖v_a_perp‖) • v_a_perp

/-- Definitional unfolding of `Papers.arxiv_2407_14258.rigidTetherWholeDrag`. -/
lemma rigidTetherWholeDrag_def (ρ C_D l d : ℝ) (v_a_perp : ℝ³) :
    rigidTetherWholeDrag ρ C_D l d v_a_perp =
      (-(1 / 8 : ℝ) * ρ * C_D * l * d * ‖v_a_perp‖) • v_a_perp := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.rigidTetherWholeDrag`. -/
@[simp] lemma rigidTetherWholeDrag_apply (ρ C_D l d : ℝ) (v_a_perp : ℝ³) (i : Fin 3) :
    (rigidTetherWholeDrag ρ C_D l d v_a_perp).ofLp i =
      (-(1 / 8 : ℝ) * ρ * C_D * l * d * ‖v_a_perp‖) * v_a_perp.ofLp i := rfl

/-- Zero normal aircraft velocity yields zero whole-tether drag force. -/
@[simp] lemma rigidTetherWholeDrag_zero (ρ C_D l d : ℝ) :
    rigidTetherWholeDrag ρ C_D l d 0 = 0 := by
  rw [rigidTetherWholeDrag_def, smul_zero]

/-- **Continuous Virtual-Work Integral Theorem**: for $l > 0$, integrating the virtual-work moment
fraction $(s / l)$ times the local normal aerodynamic drag force per unit length along a straight
rigid tether $s \in [0, l]$ yields `Papers.arxiv_2407_14258.rigidTetherWholeDrag`. -/
theorem integral_virtualWork_tetherDrag_eq_rigidTetherWholeDrag
    {l : ℝ} (hl : 0 < l) (ρ C_D d : ℝ) (v_a_perp : ℝ³) :
    ∫ s in (0 : ℝ)..l,
      (s / l) •
        ((-(1 / 2 : ℝ) * ρ * d * C_D * ‖(s / l) • v_a_perp‖) • ((s / l) • v_a_perp)) =
      rigidTetherWholeDrag ρ C_D l d v_a_perp := by
  have hcongr :
      Set.EqOn
        (fun s : ℝ ↦
          (s / l) •
            ((-(1 / 2 : ℝ) * ρ * d * C_D * ‖(s / l) • v_a_perp‖) • ((s / l) • v_a_perp)))
        (fun s : ℝ ↦
          ((-(1 / 2 : ℝ) * ρ * d * C_D * ‖v_a_perp‖ / l ^ 3) * s ^ 3) • v_a_perp)
        (Set.uIcc 0 l) := by
    intro s hs
    rw [Set.uIcc_of_le (le_of_lt hl)] at hs
    have hsl : 0 ≤ s / l := div_nonneg hs.1 (le_of_lt hl)
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsl, smul_smul, smul_smul]
    congr 1
    field_simp [ne_of_gt hl]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_const_mul, integral_pow, rigidTetherWholeDrag_def]
  congr 1
  rw [zero_pow (by decide : 4 ≠ 0), sub_zero]
  norm_num
  field_simp [ne_of_gt hl]
  ring

/-- Equivalent whole-tether gravitational force applied at the aircraft in the wind frame
$\mathcal{W}$ for the Section 4.1 rigid-tether ablation model:
$\mathbf{f}_{\mathrm{tether}}^{\mathrm{grav},\mathcal{W}} =
-\frac{1}{2} \rho_{\mathrm{tether}} l_{\mathrm{tether}} g \mathbf{E}_3^{\mathcal{W}}$. -/
noncomputable def rigidTetherWholeGravity (ρ_tether l g : ℝ) : ℝ³ :=
  (-(1 / 2 : ℝ) * ρ_tether * l * g) • EuclideanSpace.basisFun (Fin 3) ℝ 2

/-- Definitional unfolding of `Papers.arxiv_2407_14258.rigidTetherWholeGravity`. -/
lemma rigidTetherWholeGravity_def (ρ_tether l g : ℝ) :
    rigidTetherWholeGravity ρ_tether l g =
      (-(1 / 2 : ℝ) * ρ_tether * l * g) • EuclideanSpace.basisFun (Fin 3) ℝ 2 := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.rigidTetherWholeGravity`. -/
@[simp] lemma rigidTetherWholeGravity_apply (ρ_tether l g : ℝ) (i : Fin 3) :
    (rigidTetherWholeGravity ρ_tether l g).ofLp i =
      if i = 2 then -(1 / 2 : ℝ) * ρ_tether * l * g else 0 := by
  rw [rigidTetherWholeGravity_def, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply,
    PiLp.ofLp_single, Pi.single_apply]
  fin_cases i <;> simp

/-- Zero tether length yields zero rigid-tether gravitational force. -/
@[simp] lemma rigidTetherWholeGravity_zero_length (ρ_tether g : ℝ) :
    rigidTetherWholeGravity ρ_tether 0 g = 0 := by
  rw [rigidTetherWholeGravity_def, mul_zero, zero_mul, zero_smul]

/-- **Continuous Virtual-Work Gravitational Integral Theorem**: for $l > 0$, integrating the
virtual-work moment fraction $(s / l)$ times the local tether weight per unit length
$-\rho_{\mathrm{tether}} g \mathbf{E}_3^{\mathcal{W}}$ over $s \in [0, l]$ yields
`Papers.arxiv_2407_14258.rigidTetherWholeGravity`. -/
theorem integral_virtualWork_tetherGravity_eq_rigidTetherWholeGravity
    {l : ℝ} (hl : 0 < l) (ρ_tether g : ℝ) :
    ∫ s in (0 : ℝ)..l,
      (s / l) • ((-(ρ_tether * g)) • EuclideanSpace.basisFun (Fin 3) ℝ 2) =
      rigidTetherWholeGravity ρ_tether l g := by
  have hcongr :
      Set.EqOn
        (fun s : ℝ ↦
          (s / l) • ((-(ρ_tether * g)) • EuclideanSpace.basisFun (Fin 3) ℝ 2))
        (fun s : ℝ ↦
          ((-(ρ_tether * g) / l) * s) • EuclideanSpace.basisFun (Fin 3) ℝ 2)
        (Set.uIcc 0 l) := by
    intro s _
    dsimp only
    rw [smul_smul]
    congr 1
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_const_mul, integral_id, rigidTetherWholeGravity_def]
  congr 1
  norm_num
  field_simp [ne_of_gt hl]

end RigidTetherAblation

end

end Papers.arxiv_2407_14258
