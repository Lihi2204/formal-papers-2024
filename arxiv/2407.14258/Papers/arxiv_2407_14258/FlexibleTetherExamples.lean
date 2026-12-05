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

public import Papers.arxiv_2407_14258.MegawesExamples

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Flexible-Tether MegAWES Equilibrium Non-Vacuity (`arXiv:2407.14258`)

Joint non-vacuity proof for the original periodic optimal control problem (`\label{eq:ocp}`,
$\mathbf{\Phi} = 0$) in full quasi-static flexible-tether mode (`TetherMode.flexible`, $N = 10$
tether segments / $11$ lumped masses) under $15\,\mathrm{m/s}$ logarithmic wind shear from Omid
Heydarnia, Jolan Wauters, Tom Lefebvre, and Guillaume Crevecoeur, *Optimal Path Planning of
Airborne Wind Energy Systems with a Flexible Tether* (`arXiv:2407.14258`,
<https://arxiv.org/abs/2407.14258>):

- **10-segment quasi-static shooting chain**: `Papers.arxiv_2407_14258.megawesFlexibleEqAlg`,
  `Papers.arxiv_2407_14258.megawesFlexibleF0`, `Papers.arxiv_2407_14258.megawesFlexibleP0`
  evaluate the causal shooting recursion
  `Papers.arxiv_2407_14258.tetherShootChain` across all $N = 10$ internal tether nodes at
  $40\,\mathrm{kN}$ winch
  tension under logarithmic wind shear (`Papers.arxiv_2407_14258.megawesWindSpec`).
- **Flexible-tether MegAWES plant and steady equilibrium feasibility**:
  `Papers.arxiv_2407_14258.megawesFlexiblePlant`,
  `Papers.arxiv_2407_14258.megawesFlexibleEqState`,
  `Papers.arxiv_2407_14258.megawesFlexibleEqInput`, and
  `Papers.arxiv_2407_14258.megawesFlexibleEq_isOcpFeasible` prove exact semi-explicit DAE
  feasibility, strictly
  positive tension, strict ground clearance, and body-frame tether collision safety at
  $\mathbf{\Phi} = 0$.

## Main declarations

- `Papers.arxiv_2407_14258.megawesFlexibleEqAlg`, `Papers.arxiv_2407_14258.megawesFlexibleF0`,
  `Papers.arxiv_2407_14258.megawesFlexibleP0`,
  `Papers.arxiv_2407_14258.megawesFlexibleF0_def`,
  `Papers.arxiv_2407_14258.megawesFlexibleP0_def`.
- `Papers.arxiv_2407_14258.megawesFlexibleQDyn`, `Papers.arxiv_2407_14258.megawesFlexibleCD0`,
  `Papers.arxiv_2407_14258.megawesFlexibleCL0`,
  `Papers.arxiv_2407_14258.megawesFlexibleWingAero`,
  `Papers.arxiv_2407_14258.megawesFlexibleAeroSpec`,
  `Papers.arxiv_2407_14258.megawesFlexiblePlant`.
- `Papers.arxiv_2407_14258.megawesFlexibleEqState`,
  `Papers.arxiv_2407_14258.megawesFlexibleEqInput`,
  `Papers.arxiv_2407_14258.megawesFlexibleEq_isOcpFeasible`.

## Source correspondence

- `clean_main.tex` lines 224–251, 285–297, 330–354, 424–426, and 435–445:
  `Papers.arxiv_2407_14258.megawesFlexiblePlant`,
  `Papers.arxiv_2407_14258.megawesFlexibleEq_isOcpFeasible`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2407_14258

@[expose] public section

open InnerProductGeometry Matrix MeasureTheory WithLp
open scoped EuclideanSpace RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section FlexibleTetherWitness

/-- Steady equilibrium algebraic state $\mathbf{z}_{\mathrm{flex}} = (0, \arcsin(4/5),
40000)^\top$ for the $N = 10$ flexible-tether MegAWES equilibrium witness. -/
noncomputable def megawesFlexibleEqAlg : AlgState :=
  ![0, megawesThetaNEq, 40000]

/-- $k$-step quasi-static shooting state $(\mathbf{f}_{10-k}, \mathbf{p}_{10-k}, \mathbf{p}_{11-k})$
for the $N = 10$ flexible-tether MegAWES equilibrium witness. -/
noncomputable irreducible_def megawesFlexShootState (k : ℕ) : ℝ³ × ℝ³ × ℝ³ :=
  tetherShootState megawesTetherParams 399 0 0 (fun _ ↦ 49 / 40)
    (logWindVelW megawesWindSpec) megawesFlexibleEqAlg k

/-- $N = 10$ quasi-static shooting output $(\mathbf{f}_0, \mathbf{p}_0)$ for the flexible-tether
MegAWES equilibrium witness. -/
noncomputable irreducible_def megawesFlexibleChain : ℝ³ × ℝ³ :=
  tetherShootChain megawesTetherParams 399 0 0 (fun _ ↦ 49 / 40)
    (logWindVelW megawesWindSpec) megawesFlexibleEqAlg

/-- Aircraft-end tether constraint force $\mathbf{f}_0$ produced by the $N = 10$ flexible-tether
shooting chain at `megawesFlexibleEqAlg`. -/
noncomputable def megawesFlexibleF0 : ℝ³ := megawesFlexibleChain.1

/-- Aircraft-end tether position $\mathbf{p}_0$ produced by the $N = 10$ flexible-tether shooting
chain at `megawesFlexibleEqAlg`. -/
noncomputable def megawesFlexibleP0 : ℝ³ := megawesFlexibleChain.2

/-- Definitional unfolding of `Papers.arxiv_2407_14258.megawesFlexibleF0`. -/
theorem megawesFlexibleF0_def :
    megawesFlexibleF0 =
      (tetherShootChain megawesTetherParams 399 0 0 (fun _ ↦ 49 / 40)
        (logWindVelW megawesWindSpec) megawesFlexibleEqAlg).1 := by
  rw [megawesFlexibleF0, megawesFlexibleChain_def]

/-- Definitional unfolding of `Papers.arxiv_2407_14258.megawesFlexibleP0`. -/
theorem megawesFlexibleP0_def :
    megawesFlexibleP0 =
      (tetherShootChain megawesTetherParams 399 0 0 (fun _ ↦ 49 / 40)
        (logWindVelW megawesWindSpec) megawesFlexibleEqAlg).2 := by
  rw [megawesFlexibleP0, megawesFlexibleChain_def]

private lemma megawesFlexibleF0_eq :
    megawesFlexibleF0 = (megawesFlexShootState 10).1 := by
  have hn : megawesTetherParams.numInternalNodes = 10 := rfl
  rw [megawesFlexibleF0_def, megawesFlexShootState_def, tetherShootChain_def, hn]

private lemma megawesFlexibleP0_eq :
    megawesFlexibleP0 = (megawesFlexShootState 10).2.1 := by
  have hn : megawesTetherParams.numInternalNodes = 10 := rfl
  rw [megawesFlexibleP0_def, megawesFlexShootState_def, tetherShootChain_def, hn]

private lemma tetherShootState_indep_pa (p : TetherParams) (lTether : ℝ) (p_a : ℝ³)
    (airDensity : ℝ → ℝ) (windVel : ℝ → ℝ³) (z : Fin 3 → ℝ) (k : ℕ) :
    tetherShootState p lTether p_a 0 airDensity windVel z k =
      tetherShootState p lTether 0 0 airDensity windVel z k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [tetherShootState_succ, tetherShootState_succ, ih]
      simp only [tetherShootStep_def, tetherNodeAccel_def, tetherNodeDrag_def, tetherNodeVel_def,
        tetherAngVel_zero_right, tetherRadialVel_zero_right, cross3_zero_left]

private lemma tetherShootChain_indep_pa (p : TetherParams) (lTether : ℝ) (p_a : ℝ³)
    (airDensity : ℝ → ℝ) (windVel : ℝ → ℝ³) (z : Fin 3 → ℝ) :
    tetherShootChain p lTether p_a 0 airDensity windVel z =
      tetherShootChain p lTether 0 0 airDensity windVel z := by
  simp only [tetherShootChain_def, tetherShootState_indep_pa]

private lemma megawesLogWindSpeed_le_thirty {z : ℝ} (hz : z ≤ 440) :
    logWindSpeed megawesWindSpec z ≤ 30 := by
  rw [logWindSpeed_def]
  have hrefH : megawesWindSpec.refHeight = 240 := rfl
  have hrough : megawesWindSpec.roughnessLength = 1 / 10 := rfl
  have hden_val : megawesWindSpec.refHeight / megawesWindSpec.roughnessLength = 2400 := by
    rw [hrefH, hrough]; norm_num
  have hden_pos : 0 < Real.log (megawesWindSpec.refHeight / megawesWindSpec.roughnessLength) := by
    rw [hden_val]; exact Real.log_pos (by norm_num)
  have hnum_pos : 0 < max z megawesWindSpec.roughnessLength / megawesWindSpec.roughnessLength := by
    have : 0 < megawesWindSpec.roughnessLength := megawesWindSpec.roughnessLength_pos
    positivity
  have hnum_le : max z megawesWindSpec.roughnessLength / megawesWindSpec.roughnessLength ≤
      (megawesWindSpec.refHeight / megawesWindSpec.roughnessLength) ^ 2 := by
    rw [hden_val, hrough]
    have hmax : max z (1 / 10 : ℝ) ≤ 440 := max_le hz (by norm_num)
    linarith
  have hlog : Real.log (max z megawesWindSpec.roughnessLength / megawesWindSpec.roughnessLength) ≤
      2 * Real.log (megawesWindSpec.refHeight / megawesWindSpec.roughnessLength) := by
    calc Real.log (max z megawesWindSpec.roughnessLength / megawesWindSpec.roughnessLength)
        ≤ Real.log ((megawesWindSpec.refHeight / megawesWindSpec.roughnessLength) ^ 2) :=
          Real.log_le_log hnum_pos hnum_le
      _ = 2 * Real.log (megawesWindSpec.refHeight / megawesWindSpec.roughnessLength) :=
          Real.log_pow _ 2
  have hdiv : Real.log (max z megawesWindSpec.roughnessLength / megawesWindSpec.roughnessLength) /
      Real.log (megawesWindSpec.refHeight / megawesWindSpec.roughnessLength) ≤ 2 :=
    (div_le_iff₀ hden_pos).mpr (by linarith)
  have href : megawesWindSpec.refSpeed = 15 := rfl
  rw [href]
  linarith

private lemma flex_step_drag_bounds {pCurr pPrev : ℝ³}
    (hpCurr_y : pCurr.ofLp 1 = 0) (hpPrev_y : pPrev.ofLp 1 = 0)
    (hpCurr_z_hi : pCurr.ofLp 2 ≤ 440)
    (hdp_x : 0 < (pCurr - pPrev).ofLp 0) (hdp_z : 0 < (pCurr - pPrev).ofLp 2) :
    let fDrag := tetherNodeDrag megawesTetherParams 399 0 0 (fun _ ↦ 49 / 40)
      (logWindVelW megawesWindSpec) pCurr pPrev
    0 ≤ fDrag.ofLp 0 ∧ fDrag.ofLp 0 ≤ 600 ∧
    fDrag.ofLp 1 = 0 ∧
    -600 ≤ fDrag.ofLp 2 ∧ fDrag.ofLp 2 ≤ 0 := by
  intro fDrag
  let dp := pCurr - pPrev
  let vw := logWindSpeed megawesWindSpec (pCurr.ofLp 2)
  let vRel := relWindVel (tetherNodeVel 0 0 pCurr) (logWindVelW megawesWindSpec (pCurr.ofLp 2))
  let vN := velNormal dp vRel
  have hvw_nonneg : 0 ≤ vw := logWindSpeed_nonneg megawesWindSpec (pCurr.ofLp 2)
  have hvw_le : vw ≤ 30 := megawesLogWindSpeed_le_thirty hpCurr_z_hi
  have hvRel_eq : vRel = (-vw) • EuclideanSpace.basisFun (Fin 3) ℝ 0 := by
    dsimp only [vRel, vw]
    rw [relWindVel_def, tetherNodeVel_def, tetherRadialVel_zero_right, tetherAngVel_zero_right,
      cross3_zero_left, add_zero, zero_sub, logWindVelW_def, neg_smul]
  have hvRel_norm : ‖vRel‖ = vw := by
    rw [hvRel_eq, norm_smul, (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0, mul_one,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg hvw_nonneg]
  have hdp_ne : dp ≠ 0 := by
    intro h0
    have hx := congrArg (fun v : ℝ³ ↦ v.ofLp 0) h0
    simp only [PiLp.zero_apply] at hx
    linarith
  have hvN_norm_nonneg : 0 ≤ ‖vN‖ := norm_nonneg _
  have hvN_norm_le : ‖vN‖ ≤ 30 := by
    have hsplit := normSq_vel_split hdp_ne vRel
    have hsq : ‖vN‖ ^ 2 ≤ 30 ^ 2 := by
      have h1 : ‖vN‖ ^ 2 ≤ ‖vRel‖ ^ 2 := by
        dsimp only [vN]
        linarith [sq_nonneg ‖velParallel dp vRel‖]
      rw [hvRel_norm] at h1
      nlinarith
    nlinarith
  have hdpy : dp.ofLp 1 = 0 := by
    dsimp only [dp]; simp [hpCurr_y, hpPrev_y]
  have hvRel_0 : vRel.ofLp 0 = -vw := by rw [hvRel_eq]; simp [EuclideanSpace.basisFun_apply]
  have hvRel_1 : vRel.ofLp 1 = 0 := by rw [hvRel_eq]; simp [EuclideanSpace.basisFun_apply]
  have hvRel_2 : vRel.ofLp 2 = 0 := by rw [hvRel_eq]; simp [EuclideanSpace.basisFun_apply]
  have hdp_norm_sq : ‖dp‖ ^ 2 = dp.ofLp 0 ^ 2 + dp.ofLp 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, hdpy, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
  have hdp_norm_sq_pos : 0 < ‖dp‖ ^ 2 := by rw [hdp_norm_sq]; positivity
  have hinn : ⟪dp, vRel⟫ = -vw * dp.ofLp 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
      hvRel_0, hvRel_1, hvRel_2]
    ring
  have hvN_0_nonpos : vN.ofLp 0 ≤ 0 := by
    dsimp only [vN]
    rw [velNormal_apply, velParallel_apply, hvRel_0, hinn]
    have hnum : -vw - -vw * dp.ofLp 0 / ‖dp‖ ^ 2 * dp.ofLp 0 =
        -(vw * dp.ofLp 2 ^ 2 / ‖dp‖ ^ 2) := by
      rw [hdp_norm_sq]
      field_simp [ne_of_gt (by positivity : 0 < dp.ofLp 0 ^ 2 + dp.ofLp 2 ^ 2)]
      ring
    rw [hnum]
    exact neg_nonpos.mpr (by positivity)
  have hvN_0_ge : -30 ≤ vN.ofLp 0 := by
    have habs : |vN.ofLp 0| ≤ ‖vN‖ := by simpa using PiLp.norm_apply_le vN 0
    linarith [(abs_le.mp habs).1]
  have hvN_1 : vN.ofLp 1 = 0 := by
    dsimp only [vN]; rw [velNormal_apply, velParallel_apply, hvRel_1, hdpy]; ring
  have hvN_2_nonneg : 0 ≤ vN.ofLp 2 := by
    dsimp only [vN]
    rw [velNormal_apply, velParallel_apply, hvRel_2, hinn]
    have hnum : 0 - -vw * dp.ofLp 0 / ‖dp‖ ^ 2 * dp.ofLp 2 =
        vw * dp.ofLp 0 * dp.ofLp 2 / ‖dp‖ ^ 2 := by ring
    rw [hnum]; positivity
  have hvN_2_le : vN.ofLp 2 ≤ 30 := by
    have habs : |vN.ofLp 2| ≤ ‖vN‖ := by simpa using PiLp.norm_apply_le vN 2
    linarith [(abs_le.mp habs).2]
  have hn : megawesTetherParams.numInternalNodes = 10 := rfl
  have hd : megawesTetherParams.diameter = 3 / 100 := rfl
  have hc : megawesTetherParams.dragCoeff = 1 := rfl
  have hseg : segmentNomLength megawesTetherParams 399 = 399 / 11 := by
    rw [segmentNomLength_def, hn]; norm_num
  let kDrag := (1 / 2 : ℝ) * (49 / 40) * megawesTetherParams.diameter * (399 / 11) *
    megawesTetherParams.dragCoeff * ‖vN‖
  have hk_nonneg : 0 ≤ kDrag := by dsimp only [kDrag]; rw [hd, hc]; positivity
  have hk_le : kDrag ≤ 20 := by dsimp only [kDrag]; rw [hd, hc]; nlinarith
  have hfDrag_eq : ∀ i : Fin 3, fDrag.ofLp i = -kDrag * vN.ofLp i := by
    intro i
    dsimp only [fDrag, kDrag, vN, dp]
    rw [tetherNodeDrag_apply, hseg, segmentDragForce_apply]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hfDrag_eq 0]; nlinarith
  · rw [hfDrag_eq 0]; nlinarith
  · rw [hfDrag_eq 1, hvN_1, mul_zero]
  · rw [hfDrag_eq 2]; nlinarith
  · rw [hfDrag_eq 2]; nlinarith

private lemma flex_step_bounds {fCurr pCurr pPrev : ℝ³} {k : ℕ} (hk : k ≤ 9)
    (hfy : fCurr.ofLp 1 = 0) (hpy : pCurr.ofLp 1 = 0) (hppy : pPrev.ofLp 1 = 0)
    (hfx_lo : 32000 - 600 * (k : ℝ) ≤ fCurr.ofLp 0) (hfx_hi : fCurr.ofLp 0 ≤ 32000)
    (hfz_lo : 24000 ≤ fCurr.ofLp 2) (hfz_hi : fCurr.ofLp 2 ≤ 24000 + 673 * (k : ℝ))
    (hpx_lo : (399 / 11 : ℝ) * (4 / 5) + 18 * (k : ℝ) ≤ pCurr.ofLp 0)
    (hpx_hi : pCurr.ofLp 0 ≤ (399 / 11 : ℝ) * (4 / 5) + 40 * (k : ℝ))
    (hcone_lo : (3 / 4 : ℝ) * pCurr.ofLp 0 ≤ pCurr.ofLp 2)
    (hcone_hi : pCurr.ofLp 2 ≤ (3 / 2 : ℝ) * pCurr.ofLp 0)
    (hpz_hi : pCurr.ofLp 2 ≤ 40 * ((k : ℝ) + 1))
    (hdp_x : 0 < (pCurr - pPrev).ofLp 0) (hdp_z : 0 < (pCurr - pPrev).ofLp 2) :
    let s := tetherShootStep megawesTetherParams 399 0 0 (fun _ ↦ 49 / 40)
      (logWindVelW megawesWindSpec) (fCurr, pCurr, pPrev)
    s.1.ofLp 1 = 0 ∧ s.2.1.ofLp 1 = 0 ∧ s.2.2.ofLp 1 = 0 ∧
    32000 - 600 * ((k + 1 : ℕ) : ℝ) ≤ s.1.ofLp 0 ∧ s.1.ofLp 0 ≤ 32000 ∧
    24000 ≤ s.1.ofLp 2 ∧ s.1.ofLp 2 ≤ 24000 + 673 * ((k + 1 : ℕ) : ℝ) ∧
    (399 / 11 : ℝ) * (4 / 5) + 18 * ((k + 1 : ℕ) : ℝ) ≤ s.2.1.ofLp 0 ∧
    s.2.1.ofLp 0 ≤ (399 / 11 : ℝ) * (4 / 5) + 40 * ((k + 1 : ℕ) : ℝ) ∧
    (3 / 4 : ℝ) * s.2.1.ofLp 0 ≤ s.2.1.ofLp 2 ∧
    s.2.1.ofLp 2 ≤ (3 / 2 : ℝ) * s.2.1.ofLp 0 ∧
    s.2.1.ofLp 2 ≤ 40 * (((k + 1 : ℕ) : ℝ) + 1) ∧
    0 < (s.2.1 - s.2.2).ofLp 0 ∧ 0 < (s.2.1 - s.2.2).ofLp 2 := by
  have hk_real : (k : ℝ) ≤ 9 := by exact_mod_cast hk
  have hpz_440 : pCurr.ofLp 2 ≤ 440 := by linarith
  rcases flex_step_drag_bounds hpy hppy hpz_440 hdp_x hdp_z with
    ⟨hdx_lo, hdx_hi, hdy, hdz_lo, hdz_hi⟩
  have hacc : tetherNodeAccel 0 0 pCurr = 0 := by
    rw [tetherNodeAccel_def, tetherAngVel_zero_right, cross3_zero_left]
  have hn : megawesTetherParams.numInternalNodes = 10 := rfl
  have hdens : megawesTetherParams.density = 1 / 5 := rfl
  have harea : megawesTetherParams.area = 1 := rfl
  have hgrav : megawesTetherParams.gravity = 10 := rfl
  have hy : megawesTetherParams.youngModulus = megawesEA := rfl
  have hmg : nodeMass megawesTetherParams 399 * megawesTetherParams.gravity = 798 / 11 := by
    rw [nodeMass_def, segmentNomLength_def, hn, hdens, hgrav]; norm_num
  let fDrag := tetherNodeDrag megawesTetherParams 399 0 0 (fun _ ↦ 49 / 40)
    (logWindVelW megawesWindSpec) pCurr pPrev
  let fNext := fCurr + nodeMass megawesTetherParams 399 • tetherNodeAccel 0 0 pCurr -
    fDrag + (nodeMass megawesTetherParams 399 * megawesTetherParams.gravity) •
      EuclideanSpace.basisFun (Fin 3) ℝ 2
  have hfNext_0 : fNext.ofLp 0 = fCurr.ofLp 0 - fDrag.ofLp 0 := by
    dsimp only [fNext]; rw [hacc, smul_zero, add_zero]; simp [EuclideanSpace.basisFun_apply]
  have hfNext_1 : fNext.ofLp 1 = 0 := by
    have hdy' : fDrag.ofLp 1 = 0 := hdy
    dsimp only [fNext]; rw [hacc, smul_zero, add_zero]
    simp [hfy, hdy', EuclideanSpace.basisFun_apply]
  have hfNext_2 : fNext.ofLp 2 = fCurr.ofLp 2 - fDrag.ofLp 2 + 798 / 11 := by
    dsimp only [fNext]; rw [hacc, smul_zero, add_zero, hmg]; simp [EuclideanSpace.basisFun_apply]
  have hfNext_x_lo : 26000 ≤ fNext.ofLp 0 := by
    rw [hfNext_0]; linarith only [hfx_lo, hdx_hi, hk_real]
  have hfNext_x_hi : fNext.ofLp 0 ≤ 32000 := by rw [hfNext_0]; linarith only [hfx_hi, hdx_lo]
  have hfNext_z_lo : 24000 ≤ fNext.ofLp 2 := by rw [hfNext_2]; linarith only [hfz_lo, hdz_hi]
  have hfNext_z_hi : fNext.ofLp 2 ≤ 30730 := by
    rw [hfNext_2]; linarith only [hfz_hi, hdz_lo, hk_real]
  have hfNext_norm_sq : ‖fNext‖ ^ 2 = fNext.ofLp 0 ^ 2 + fNext.ofLp 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, hfNext_1, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
  have hfNext_norm_pos : 0 < ‖fNext‖ := by
    have hsq : 0 < ‖fNext‖ ^ 2 := by rw [hfNext_norm_sq]; positivity
    exact norm_pos_iff.mpr (by intro h0; rw [h0] at hsq; simp at hsq)
  have hfNext_norm_le_sum : ‖fNext‖ ≤ fNext.ofLp 0 + fNext.ofLp 2 := by
    have hsq : ‖fNext‖ ^ 2 ≤ (fNext.ofLp 0 + fNext.ofLp 2) ^ 2 := by
      rw [hfNext_norm_sq]; nlinarith only [hfNext_x_lo, hfNext_z_lo]
    nlinarith only [hsq, hfNext_norm_pos, hfNext_x_lo, hfNext_z_lo]
  have hfNext_norm_le_two_x : ‖fNext‖ ≤ 2 * fNext.ofLp 0 := by
    have hsq : ‖fNext‖ ^ 2 ≤ (2 * fNext.ofLp 0) ^ 2 := by
      rw [hfNext_norm_sq]; nlinarith only [hfNext_x_lo, hfNext_z_lo, hfNext_z_hi]
    nlinarith only [hsq, hfNext_norm_pos, hfNext_x_lo]
  have hnom : segmentNomLength megawesTetherParams 399 = 399 / 11 := by
    rw [segmentNomLength_def, hn]; norm_num
  have hl_lo : 36 ≤ hookeStrainedLength megawesTetherParams 399 fNext := by
    rw [hookeStrainedLength_def, hnom]
    have hea : 0 < megawesTetherParams.youngModulus * megawesTetherParams.area :=
      mul_pos megawesTetherParams.youngModulus_pos megawesTetherParams.area_pos
    have hdiv : 0 ≤ ‖fNext‖ / (megawesTetherParams.youngModulus * megawesTetherParams.area) :=
      div_nonneg (norm_nonneg _) (le_of_lt hea)
    linarith only [hdiv]
  have hl_hi : hookeStrainedLength megawesTetherParams 399 fNext ≤ 40 := by
    rw [hookeStrainedLength_def, hnom]
    have hea_eq : megawesTetherParams.youngModulus * megawesTetherParams.area = megawesEA := by
      rw [hy, harea, mul_one]
    rw [hea_eq]
    have hdiv_le : ‖fNext‖ / megawesEA ≤ 1 / 10 := by
      have hEA : 900000 ≤ megawesEA := megawesEA_ge_bound
      rw [div_le_iff₀ megawesEA_pos]
      linarith only [hfNext_norm_le_sum, hfNext_x_hi, hfNext_z_hi, hEA]
    linarith only [hdiv_le]
  have hstep_x_lo : 18 ≤ (hookeStrainedLength megawesTetherParams 399 fNext / ‖fNext‖) *
      fNext.ofLp 0 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hfNext_norm_pos]
    nlinarith only [hl_lo, hfNext_norm_le_two_x, hfNext_x_lo]
  have hstep_x_hi : (hookeStrainedLength megawesTetherParams 399 fNext / ‖fNext‖) *
      fNext.ofLp 0 ≤ 40 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hfNext_norm_pos]
    have hx_le : fNext.ofLp 0 ≤ ‖fNext‖ := by
      have : |fNext.ofLp 0| ≤ ‖fNext‖ := by simpa using PiLp.norm_apply_le fNext 0
      linarith only [(abs_le.mp this).2]
    nlinarith only [hl_lo, hl_hi, hx_le, hfNext_x_lo, hfNext_norm_pos]
  have hstep_z_hi : (hookeStrainedLength megawesTetherParams 399 fNext / ‖fNext‖) *
      fNext.ofLp 2 ≤ 40 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hfNext_norm_pos]
    have hz_le : fNext.ofLp 2 ≤ ‖fNext‖ := by
      have : |fNext.ofLp 2| ≤ ‖fNext‖ := by simpa using PiLp.norm_apply_le fNext 2
      linarith only [(abs_le.mp this).2]
    nlinarith only [hl_lo, hl_hi, hz_le, hfNext_z_lo, hfNext_norm_pos]
  have hsc : 0 ≤ hookeStrainedLength megawesTetherParams 399 fNext / ‖fNext‖ :=
    div_nonneg (by linarith only [hl_lo]) (le_of_lt hfNext_norm_pos)
  have hstep_ratio_lo : (3 / 4 : ℝ) *
      ((hookeStrainedLength megawesTetherParams 399 fNext / ‖fNext‖) * fNext.ofLp 0) ≤
      (hookeStrainedLength megawesTetherParams 399 fNext / ‖fNext‖) * fNext.ofLp 2 := by
    have hrat : (3 / 4 : ℝ) * fNext.ofLp 0 ≤ fNext.ofLp 2 := by
      linarith only [hfNext_x_hi, hfNext_z_lo]
    nlinarith only [hsc, hrat]
  have hstep_ratio_hi : (hookeStrainedLength megawesTetherParams 399 fNext / ‖fNext‖) *
      fNext.ofLp 2 ≤ (3 / 2 : ℝ) *
      ((hookeStrainedLength megawesTetherParams 399 fNext / ‖fNext‖) * fNext.ofLp 0) := by
    have hrat : fNext.ofLp 2 ≤ (3 / 2 : ℝ) * fNext.ofLp 0 := by
      linarith only [hfNext_x_lo, hfNext_z_hi]
    nlinarith only [hsc, hrat]
  have hstep_x_pos : 0 < (hookeStrainedLength megawesTetherParams 399 fNext / ‖fNext‖) *
      fNext.ofLp 0 := by positivity
  have hstep_z_pos : 0 < (hookeStrainedLength megawesTetherParams 399 fNext / ‖fNext‖) *
      fNext.ofLp 2 := by positivity
  dsimp only
  rw [tetherShootStep_def]
  change fNext.ofLp 1 = 0 ∧ (nextTetherNodePos megawesTetherParams 399 pCurr fNext).ofLp 1 = 0 ∧
    pCurr.ofLp 1 = 0 ∧ _
  refine ⟨hfNext_1, ?_, hpy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextTetherNodePos_apply, hpy, hfNext_1, mul_zero, add_zero]
  · rw [hfNext_0]; push_cast; linarith only [hfx_lo, hdx_hi]
  · exact hfNext_x_hi
  · exact hfNext_z_lo
  · rw [hfNext_2]; push_cast; linarith only [hfz_hi, hdz_lo]
  · rw [nextTetherNodePos_apply]; push_cast; linarith only [hpx_lo, hstep_x_lo]
  · rw [nextTetherNodePos_apply]; push_cast; linarith only [hpx_hi, hstep_x_hi]
  · rw [nextTetherNodePos_apply, nextTetherNodePos_apply]
    linarith only [hcone_lo, hstep_ratio_lo]
  · rw [nextTetherNodePos_apply, nextTetherNodePos_apply]
    linarith only [hcone_hi, hstep_ratio_hi]
  · rw [nextTetherNodePos_apply]; push_cast; linarith only [hpz_hi, hstep_z_hi]
  · simp only [PiLp.sub_apply, nextTetherNodePos_apply, add_sub_cancel_left]; exact hstep_x_pos
  · simp only [PiLp.sub_apply, nextTetherNodePos_apply, add_sub_cancel_left]; exact hstep_z_pos

private lemma flex_shoot_bounds : ∀ k : ℕ, k ≤ 10 →
    let s := megawesFlexShootState k
    s.1.ofLp 1 = 0 ∧ s.2.1.ofLp 1 = 0 ∧ s.2.2.ofLp 1 = 0 ∧
    32000 - 600 * (k : ℝ) ≤ s.1.ofLp 0 ∧ s.1.ofLp 0 ≤ 32000 ∧
    24000 ≤ s.1.ofLp 2 ∧ s.1.ofLp 2 ≤ 24000 + 673 * (k : ℝ) ∧
    (399 / 11 : ℝ) * (4 / 5) + 18 * (k : ℝ) ≤ s.2.1.ofLp 0 ∧
    s.2.1.ofLp 0 ≤ (399 / 11 : ℝ) * (4 / 5) + 40 * (k : ℝ) ∧
    (3 / 4 : ℝ) * s.2.1.ofLp 0 ≤ s.2.1.ofLp 2 ∧
    s.2.1.ofLp 2 ≤ (3 / 2 : ℝ) * s.2.1.ofLp 0 ∧
    s.2.1.ofLp 2 ≤ 40 * ((k : ℝ) + 1) ∧
    0 < (s.2.1 - s.2.2).ofLp 0 ∧ 0 < (s.2.1 - s.2.2).ofLp 2 := by
  intro k hk
  induction k with
  | zero =>
      rw [megawesFlexShootState_def, tetherShootState_zero]
      have hn : megawesTetherParams.numInternalNodes = 10 := rfl
      have hseg : segmentNomLength megawesTetherParams 399 = 399 / 11 := by
        rw [segmentNomLength_def, hn]; norm_num
      have hf : winchForceN megawesFlexibleEqAlg = toLp 2 ![32000, 0, 24000] := by
        rw [winchForceN_def]
        change (40000 : ℝ) • winchUnitDir 0 megawesThetaNEq = _
        rw [winchUnitDir_zero_thetaNEq]
        ext i; fin_cases i <;> simp <;> norm_num
      have hp : winchNodePosN (segmentNomLength megawesTetherParams 399) megawesFlexibleEqAlg =
          (399 / 11 : ℝ) • toLp 2 ![4 / 5, 0, 3 / 5] := by
        rw [winchNodePosN_def, hseg]
        change (399 / 11 : ℝ) • winchUnitDir 0 megawesThetaNEq = _
        rw [winchUnitDir_zero_thetaNEq]
      rw [hf, hp]
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp <;> norm_num
  | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with
        ⟨hfy, hpy, hppy, hfx_lo, hfx_hi, hfz_lo, hfz_hi, hpx_lo, hpx_hi,
          hcone_lo, hcone_hi, hpz_hi, hdp_x, hdp_z⟩
      have hstep := flex_step_bounds (Nat.lt_succ_iff.mp hk)
        hfy hpy hppy hfx_lo hfx_hi hfz_lo hfz_hi hpx_lo hpx_hi hcone_lo hcone_hi hpz_hi
        hdp_x hdp_z
      have hsucc : megawesFlexShootState (k + 1) =
          tetherShootStep megawesTetherParams 399 0 0 (fun _ ↦ 49 / 40)
            (logWindVelW megawesWindSpec) (megawesFlexShootState k) := by
        rw [megawesFlexShootState_def, megawesFlexShootState_def, tetherShootState_succ]
      dsimp only at hstep ⊢
      rw [hsucc]
      exact hstep

private lemma megawesFlexible_f0_p0_props :
    megawesFlexibleF0.ofLp 1 = 0 ∧
    26000 ≤ megawesFlexibleF0.ofLp 0 ∧
    24000 ≤ megawesFlexibleF0.ofLp 2 ∧
    megawesFlexibleP0.ofLp 1 = 0 ∧
    198 ≤ megawesFlexibleP0.ofLp 0 ∧
    megawesFlexibleP0.ofLp 0 ≤ 440 ∧
    (3 / 4 : ℝ) * megawesFlexibleP0.ofLp 0 ≤ megawesFlexibleP0.ofLp 2 ∧
    megawesFlexibleP0.ofLp 2 ≤ (3 / 2 : ℝ) * megawesFlexibleP0.ofLp 0 ∧
    140 ≤ megawesFlexibleP0.ofLp 2 ∧
    megawesFlexibleP0.ofLp 2 ≤ 440 := by
  have hb := flex_shoot_bounds 10 (le_refl 10)
  dsimp only at hb
  rcases hb with ⟨hfy, hpy, -, hfx_lo, -, hfz_lo, -, hpx_lo, hpx_hi, hcone_lo, hcone_hi,
    hpz_hi, -, -⟩
  rw [megawesFlexibleF0_eq, megawesFlexibleP0_eq]
  refine ⟨hfy, by norm_num at hfx_lo; linarith, hfz_lo, hpy,
    by norm_num at hpx_lo; linarith, by norm_num at hpx_hi; linarith,
    hcone_lo, hcone_hi, by norm_num at hpx_lo; linarith, by norm_num at hpz_hi; linarith⟩

private lemma megawesFlexible_windSpeed_pos :
    0 < logWindSpeed megawesWindSpec (megawesFlexibleP0.ofLp 2) := by
  rw [logWindSpeed_def]
  have hpz : 140 ≤ megawesFlexibleP0.ofLp 2 := megawesFlexible_f0_p0_props.2.2.2.2.2.2.2.2.1
  have hrough : megawesWindSpec.roughnessLength = 1 / 10 := rfl
  have hgt : 1 < max (megawesFlexibleP0.ofLp 2) megawesWindSpec.roughnessLength /
      megawesWindSpec.roughnessLength := by
    rw [hrough, max_eq_left (by linarith)]
    linarith
  have hden : 0 < Real.log (megawesWindSpec.refHeight / megawesWindSpec.roughnessLength) :=
    Real.log_pos ((one_lt_div megawesWindSpec.roughnessLength_pos).mpr
      megawesWindSpec.roughness_lt_refHeight)
  have hnum : 0 < Real.log (max (megawesFlexibleP0.ofLp 2) megawesWindSpec.roughnessLength /
      megawesWindSpec.roughnessLength) := Real.log_pos hgt
  have href : megawesWindSpec.refSpeed = 15 := rfl
  rw [href]; positivity

/-- Reference dynamic pressure at the flexible-tether equilibrium height $(\mathbf{p}_0)_z$. -/
noncomputable def megawesFlexibleQDyn : ℝ :=
  (1 / 2 : ℝ) * (49 / 40) * logWindSpeed megawesWindSpec (megawesFlexibleP0.ofLp 2) ^ 2

private lemma megawesFlexibleQDyn_pos : 0 < megawesFlexibleQDyn := by
  have hv := megawesFlexible_windSpeed_pos
  dsimp only [megawesFlexibleQDyn]
  positivity

/-- Zero-angle-of-attack wing drag coefficient balancing the flexible tether horizontal pull. -/
noncomputable def megawesFlexibleCD0 : ℝ :=
  megawesFlexibleF0.ofLp 0 / (megawesFlexibleQDyn * 150)

/-- Zero-angle-of-attack wing lift coefficient balancing the flexible tether vertical pull and
aircraft weight. -/
noncomputable def megawesFlexibleCL0 : ℝ :=
  (megawesFlexibleF0.ofLp 2 + megawesMassVal * 10) / (megawesFlexibleQDyn * 150)

/-- Static aerodynamic polynomials for the flexible-tether MegAWES equilibrium instantiation. -/
noncomputable def megawesFlexibleWingAero : WingAeroModel where
  wingLift := { c2 := 0, c1 := 5, c0 := megawesFlexibleCL0 }
  wingDrag := { c2 := 1, c1 := 0, c0 := megawesFlexibleCD0 }
  wingPitchMoment := { c2 := 0, c1 := -1, c0 := 0 }
  elevLift := { c2 := 0, c1 := 1, c0 := 0 }
  elevDrag := { c2 := 1, c1 := 0, c0 := 0 }
  rudderLift := { c2 := 0, c1 := 1, c0 := 0 }
  rudderDrag := { c2 := 1, c1 := 0, c0 := 0 }

/-- Aerodynamic surface geometry for the $42.5\,\mathrm{m}$ wingspan flexible-tether MegAWES
plant. -/
noncomputable def megawesFlexibleAeroSpec : AeroSurfaceSpec where
  wing := megawesFlexibleWingAero
  wingArea := 150
  wingSpan := 42.5
  meanChord := 4
  elevAreaRatio := 1 / 5
  rudderAreaRatio := 1 / 10
  aileronRollGain := 1
  elevatorPitchGain := 1
  rudderYawGain := 1
  wingArea_pos := by norm_num
  wingSpan_pos := by norm_num
  meanChord_pos := by norm_num
  elevAreaRatio_nonneg := by norm_num
  rudderAreaRatio_nonneg := by norm_num

/-- Megawatt-scale MegAWES plant instance configured for the $N = 10$ quasi-static flexible-tether
model (`TetherMode.flexible`), sharing `megawesAircraftParams`, `megawesWinchParams`,
`megawesTetherParams`, and `megawesWindSpec`. -/
noncomputable def megawesFlexiblePlant : AWESPlant where
  aircraft := megawesAircraftParams
  aero := megawesFlexibleAeroSpec
  winch := megawesWinchParams
  tether := megawesTetherParams
  wind := megawesWindSpec
  airDensity := fun _ ↦ 49 / 40

/-- Steady equilibrium differential state $\mathbf{x}_{\mathrm{flex}}$ anchored at the $N = 10$
flexible-tether aircraft-end position $\mathbf{p}_0$. -/
noncomputable def megawesFlexibleEqState : DiffState where
  thetaWinch := 798
  thetaWinchDot := 0
  velB := 0
  omegaB := 0
  eulerAngles := toLp 2 ![0, 0, Real.pi]
  sphericalCoords := toLp 2 ![0, Real.arcsin (megawesFlexibleP0.ofLp 2 / ‖megawesFlexibleP0‖),
    ‖megawesFlexibleP0‖]

/-- Steady equilibrium control input $\mathbf{u}_{\mathrm{flex}}$ holding the stationary winch
drum against the $40\,\mathrm{kN}$ flexible-tether winch tension. -/
noncomputable def megawesFlexibleEqInput : CtrlInput where
  tauGen := 20000
  deltaAileron := 0
  deltaElevator := 0
  deltaRudder := 0

private lemma megawesFlexibleEqState_radialDist :
    megawesFlexibleEqState.radialDist = ‖megawesFlexibleP0‖ := rfl

private lemma megawesFlexibleEqState_elevation :
    megawesFlexibleEqState.elevation =
      Real.arcsin (megawesFlexibleP0.ofLp 2 / ‖megawesFlexibleP0‖) := rfl

private lemma megawesFlexibleP0_norm_sq :
    ‖megawesFlexibleP0‖ ^ 2 = megawesFlexibleP0.ofLp 0 ^ 2 + megawesFlexibleP0.ofLp 2 ^ 2 := by
  have hpy := megawesFlexible_f0_p0_props.2.2.2.1
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, hpy, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]

private lemma megawesFlexibleP0_norm_bounds :
    198 ≤ ‖megawesFlexibleP0‖ ∧ ‖megawesFlexibleP0‖ ≤ 880 ∧ 0 < ‖megawesFlexibleP0‖ := by
  have hp := megawesFlexible_f0_p0_props
  have hpx_lo := hp.2.2.2.2.1
  have hpx_hi := hp.2.2.2.2.2.1
  have hpz_lo := hp.2.2.2.2.2.2.2.2.1
  have hpz_hi := hp.2.2.2.2.2.2.2.2.2
  have hnsq := megawesFlexibleP0_norm_sq
  have hnorm_pos : 0 < ‖megawesFlexibleP0‖ := by
    have hsq : 0 < ‖megawesFlexibleP0‖ ^ 2 := by rw [hnsq]; positivity
    exact norm_pos_iff.mpr (by intro h0; rw [h0] at hsq; simp at hsq)
  have hlo : 198 ≤ ‖megawesFlexibleP0‖ := by
    have hsq : (198 : ℝ) ^ 2 ≤ ‖megawesFlexibleP0‖ ^ 2 := by rw [hnsq]; nlinarith
    nlinarith
  have hhi : ‖megawesFlexibleP0‖ ≤ 880 := by
    have hsq : ‖megawesFlexibleP0‖ ^ 2 ≤ 880 ^ 2 := by rw [hnsq]; nlinarith
    nlinarith
  exact ⟨hlo, hhi, hnorm_pos⟩

private lemma megawesFlexible_eta_bounds :
    1 / 10 ≤ Real.arcsin (megawesFlexibleP0.ofLp 2 / ‖megawesFlexibleP0‖) ∧
    Real.arcsin (megawesFlexibleP0.ofLp 2 / ‖megawesFlexibleP0‖) ≤ Real.pi / 3 := by
  have hp := megawesFlexible_f0_p0_props
  have hpx_lo := hp.2.2.2.2.1
  have hcone_lo := hp.2.2.2.2.2.2.1
  have hcone_hi := hp.2.2.2.2.2.2.2.1
  have hpz_lo := hp.2.2.2.2.2.2.2.2.1
  have hnorm_pos := megawesFlexibleP0_norm_bounds.2.2
  have hnsq := megawesFlexibleP0_norm_sq
  have hlo_arg : 3 / 5 ≤ megawesFlexibleP0.ofLp 2 / ‖megawesFlexibleP0‖ := by
    rw [le_div_iff₀ hnorm_pos]
    have hsq : (3 / 5 * ‖megawesFlexibleP0‖) ^ 2 ≤ megawesFlexibleP0.ofLp 2 ^ 2 := by
      rw [mul_pow, hnsq]; nlinarith only [hpx_lo, hpz_lo, hcone_lo]
    nlinarith only [hsq, hnorm_pos, hpz_lo]
  have hhi_arg : megawesFlexibleP0.ofLp 2 / ‖megawesFlexibleP0‖ ≤ √3 / 2 := by
    rw [div_le_iff₀ hnorm_pos]
    have hsq : (megawesFlexibleP0.ofLp 2 * 2) ^ 2 ≤ (√3 * ‖megawesFlexibleP0‖) ^ 2 := by
      have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      calc (megawesFlexibleP0.ofLp 2 * 2) ^ 2
          = 4 * megawesFlexibleP0.ofLp 2 ^ 2 := by ring
        _ ≤ 3 * (megawesFlexibleP0.ofLp 0 ^ 2 + megawesFlexibleP0.ofLp 2 ^ 2) := by
            nlinarith only [hpx_lo, hpz_lo, hcone_hi]
        _ = √3 ^ 2 * ‖megawesFlexibleP0‖ ^ 2 := by rw [h3, hnsq]
        _ = (√3 * ‖megawesFlexibleP0‖) ^ 2 := by ring
    by_contra hlt
    push Not at hlt
    have hlt2 : √3 * ‖megawesFlexibleP0‖ < megawesFlexibleP0.ofLp 2 * 2 := by linarith only [hlt]
    nlinarith only [hsq, hlt2, mul_nonneg (Real.sqrt_nonneg 3) (le_of_lt hnorm_pos), hpz_lo]
  have hlo : 1 / 10 ≤ Real.arcsin (megawesFlexibleP0.ofLp 2 / ‖megawesFlexibleP0‖) := by
    calc (1 / 10 : ℝ) ≤ megawesEtaEq := megawesEtaEq_bounds.1
      _ = Real.arcsin (3 / 5) := rfl
      _ ≤ Real.arcsin (megawesFlexibleP0.ofLp 2 / ‖megawesFlexibleP0‖) :=
          Real.arcsin_le_arcsin hlo_arg
  have hhi : Real.arcsin (megawesFlexibleP0.ofLp 2 / ‖megawesFlexibleP0‖) ≤ Real.pi / 3 := by
    have hsin : Real.arcsin (√3 / 2) = Real.pi / 3 := by
      rw [← Real.sin_pi_div_three, Real.arcsin_sin (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])]
    calc Real.arcsin (megawesFlexibleP0.ofLp 2 / ‖megawesFlexibleP0‖)
        ≤ Real.arcsin (√3 / 2) := Real.arcsin_le_arcsin hhi_arg
      _ = Real.pi / 3 := hsin
  exact ⟨hlo, hhi⟩

private lemma megawesFlexibleEqState_posW :
    megawesFlexibleEqState.posW = megawesFlexibleP0 := by
  have hp := megawesFlexible_f0_p0_props
  have hpy := hp.2.2.2.1
  have hpx_lo := hp.2.2.2.2.1
  have hpz_lo := hp.2.2.2.2.2.2.2.2.1
  have hnorm_pos := megawesFlexibleP0_norm_bounds.2.2
  have hnsq := megawesFlexibleP0_norm_sq
  let r := megawesFlexibleP0.ofLp 2 / ‖megawesFlexibleP0‖
  have hr_lo : -1 ≤ r := by
    have : 0 ≤ r := div_nonneg (by linarith) (le_of_lt hnorm_pos)
    linarith
  have hr_hi : r ≤ 1 := by
    rw [div_le_one hnorm_pos]
    have : |megawesFlexibleP0.ofLp 2| ≤ ‖megawesFlexibleP0‖ := by
      simpa using PiLp.norm_apply_le megawesFlexibleP0 2
    exact (abs_le.mp this).2
  have hsin : Real.sin (Real.arcsin r) = r := Real.sin_arcsin hr_lo hr_hi
  have hcos : Real.cos (Real.arcsin r) = megawesFlexibleP0.ofLp 0 / ‖megawesFlexibleP0‖ := by
    have hnonneg : 0 ≤ Real.cos (Real.arcsin r) := Real.cos_arcsin_nonneg r
    have hsq : Real.cos (Real.arcsin r) ^ 2 =
        (megawesFlexibleP0.ofLp 0 / ‖megawesFlexibleP0‖) ^ 2 := by
      have h1 := Real.cos_sq_add_sin_sq (Real.arcsin r)
      rw [hsin] at h1
      dsimp only [r] at h1
      have hnorm_ne : ‖megawesFlexibleP0‖ ≠ 0 := ne_of_gt hnorm_pos
      calc Real.cos (Real.arcsin r) ^ 2
          = 1 - (megawesFlexibleP0.ofLp 2 / ‖megawesFlexibleP0‖) ^ 2 := by linarith
        _ = (‖megawesFlexibleP0‖ ^ 2 - megawesFlexibleP0.ofLp 2 ^ 2) /
              ‖megawesFlexibleP0‖ ^ 2 := by field_simp [hnorm_ne]
        _ = megawesFlexibleP0.ofLp 0 ^ 2 / ‖megawesFlexibleP0‖ ^ 2 := by rw [hnsq]; ring
        _ = (megawesFlexibleP0.ofLp 0 / ‖megawesFlexibleP0‖) ^ 2 := by ring
    have hrhs_pos : 0 ≤ megawesFlexibleP0.ofLp 0 / ‖megawesFlexibleP0‖ :=
      div_nonneg (by linarith) (le_of_lt hnorm_pos)
    nlinarith
  have haz : megawesFlexibleEqState.azimuth = 0 := rfl
  rw [DiffState.posW_def, haz, megawesFlexibleEqState_elevation,
    megawesFlexibleEqState_radialDist, sphericalPosW_def, sphericalDir_def]
  change ‖megawesFlexibleP0‖ • toLp 2 ![Real.cos 0 * Real.cos (Real.arcsin r),
      Real.sin 0 * Real.cos (Real.arcsin r), Real.sin (Real.arcsin r)] = megawesFlexibleP0
  rw [hsin, hcos, Real.cos_zero, Real.sin_zero]
  have hnorm_ne : ‖megawesFlexibleP0‖ ≠ 0 := ne_of_gt hnorm_pos
  ext i
  fin_cases i
  · suffices ‖megawesFlexibleP0‖ * (megawesFlexibleP0.ofLp 0 / ‖megawesFlexibleP0‖) =
        megawesFlexibleP0.ofLp 0 by simpa
    exact mul_div_cancel₀ _ hnorm_ne
  · simp [hpy]
  · suffices ‖megawesFlexibleP0‖ * (megawesFlexibleP0.ofLp 2 / ‖megawesFlexibleP0‖) =
        megawesFlexibleP0.ofLp 2 by simpa [r]
    exact mul_div_cancel₀ _ hnorm_ne

private lemma megawesFlexibleEqState_velW : megawesFlexibleEqState.velW 0 = 0 := by
  rw [DiffState.velW_def]
  change so3LinearIsometryEquiv _ (0 : ℝ³) = 0
  exact map_zero _

private lemma megawesFlexibleEqState_apparentVelB :
    plantApparentVelB megawesFlexiblePlant megawesFlexibleEqState =
      toLp 2 ![logWindSpeed megawesWindSpec (megawesFlexibleP0.ofLp 2), 0, 0] := by
  rw [plantApparentVelB_def, apparentVelB_def, apparentVelW_def, DiffState.roll_def,
    DiffState.pitch_def, DiffState.yaw_def]
  change so3LinearIsometryEquiv ((attitudeOB 0 0 Real.pi)⁻¹ * windFrameOW 0)
      (megawesFlexibleEqState.velW 0 -
        logWindVelW megawesWindSpec (megawesFlexibleEqState.posW.ofLp 2)) = _
  rw [megawesFlexibleEqState_velW, megawesFlexibleEqState_posW, logWindVelW_def, zero_sub,
    map_neg, so3_inv_attitudeOB_pi_mul_windFrameOW]
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

private lemma megawesFlexibleEqState_tetherRes :
    plantTetherEndForceAndResidual megawesFlexiblePlant .flexible
      megawesFlexibleEqState megawesFlexibleEqAlg = (megawesFlexibleF0, 0) := by
  rw [plantTetherEndForceAndResidual_flexible]
  have hwr : megawesWinchParams.radius = 1 / 2 := rfl
  have hlen : tetherLength megawesFlexiblePlant.winch.radius
      megawesFlexibleEqState.thetaWinch = 399 := by
    rw [tetherLength_def]
    change megawesWinchParams.radius * 798 = 399
    rw [hwr]; norm_num
  have haz : megawesFlexiblePlant.wind.windDirAzimuth = 0 := rfl
  have hpt : megawesFlexiblePlant.tether = megawesTetherParams := rfl
  have hpd : megawesFlexiblePlant.airDensity = fun _ ↦ 49 / 40 := rfl
  have hpw : megawesFlexiblePlant.wind = megawesWindSpec := rfl
  rw [haz, hlen, megawesFlexibleEqState_velW, megawesFlexibleEqState_posW,
    tetherShootChain_indep_pa, hpt, hpd, hpw, ← megawesFlexibleChain_def]
  dsimp only
  change (megawesFlexibleF0, megawesFlexibleP0 - megawesFlexibleP0) = _
  rw [sub_self]

/-- **Joint Non-Vacuity Theorem (Original MegAWES OCP, $\mathbf{\Phi} = 0$, Flexible Tether)**:
the $42.5\,\mathrm{m}$ MegAWES plant under $15\,\mathrm{m/s}$ logarithmic wind shear and the full
$N = 10$ quasi-static flexible tether model (`TetherMode.flexible`) admits a concrete steady
equilibrium periodic trajectory solving `\label{eq:ocp}` (`Papers.arxiv_2407_14258.IsOcpFeasible`)
with strictly
positive tension, strict ground clearance, and tether collision safety. -/
theorem megawesFlexibleEq_isOcpFeasible :
    IsOcpFeasible megawesFlexiblePlant .flexible megawesPathBounds megawesCostWeights
      megawesFlexibleP0 megawesHorizonSec
      (fun _ ↦ megawesFlexibleEqState) (fun _ ↦ megawesFlexibleEqInput)
      (fun _ ↦ megawesFlexibleEqAlg) := by
  let v0 := logWindSpeed megawesWindSpec (megawesFlexibleP0.ofLp 2)
  have hv0_pos : 0 < v0 := megawesFlexible_windSpeed_pos
  have hq_pos : 0 < megawesFlexibleQDyn := megawesFlexibleQDyn_pos
  have haero : aeroForceTorqueB megawesFlexibleAeroSpec (49 / 40)
      (toLp 2 ![v0, 0, 0]) megawesFlexibleEqInput =
      (toLp 2 ![-megawesFlexibleF0.ofLp 0, 0,
        -(megawesFlexibleF0.ofLp 2 + megawesMassVal * 10)], 0) := by
    have hvnorm : ‖(toLp 2 ![v0, 0, 0] : ℝ³)‖ = v0 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, Real.sqrt_sq (le_of_lt hv0_pos)]
    have hα : angleOfAttack (toLp 2 ![v0, 0, 0]) = 0 := by rw [angleOfAttack_def]; simp
    have hβ : sideslipAngle (toLp 2 ![v0, 0, 0]) = 0 := by rw [sideslipAngle_def]; simp
    have hv0_ne : v0 ≠ 0 := ne_of_gt hv0_pos
    have hq_ne : megawesFlexibleQDyn * 150 ≠ 0 := ne_of_gt (by positivity)
    rw [aeroForceTorqueB_def, hvnorm, hα, hβ]
    simp only [aeroPolyEval_zero, Real.sin_zero, Real.cos_zero, neg_zero, hv0_ne, ↓reduceIte]
    have hq_eq : (1 / 2 : ℝ) * (49 / 40) * v0 ^ 2 = megawesFlexibleQDyn := rfl
    ext1
    · ext i
      fin_cases i
      · simp [megawesFlexibleAeroSpec, megawesFlexibleWingAero, EuclideanSpace.basisFun_apply,
          megawesFlexibleCD0]
        field_simp [hq_ne]; rw [← hq_eq]; ring
      · simp [megawesFlexibleAeroSpec, megawesFlexibleWingAero, EuclideanSpace.basisFun_apply]
      · simp [megawesFlexibleAeroSpec, megawesFlexibleWingAero, EuclideanSpace.basisFun_apply,
          megawesFlexibleCL0]
        field_simp [hq_ne]; rw [← hq_eq]; ring
    · ext i
      fin_cases i <;> simp [megawesFlexibleAeroSpec, megawesFlexibleWingAero,
        megawesFlexibleEqInput]
  have hfTetherB : aircraftTetherForceB megawesFlexibleEqState.roll megawesFlexibleEqState.pitch
      megawesFlexibleEqState.yaw megawesFlexiblePlant.wind.windDirAzimuth megawesFlexibleF0 =
      toLp 2 ![megawesFlexibleF0.ofLp 0, 0, megawesFlexibleF0.ofLp 2] := by
    rw [aircraftTetherForceB_def, DiffState.roll_def, DiffState.pitch_def, DiffState.yaw_def]
    change -(so3LinearIsometryEquiv ((attitudeOB 0 0 Real.pi)⁻¹ * windFrameOW 0)
      megawesFlexibleF0) = _
    rw [so3_inv_attitudeOB_pi_mul_windFrameOW]
    have hfy := megawesFlexible_f0_p0_props.1
    ext i; fin_cases i <;> simp [hfy]
  have heff : plantEffectiveAeroAndTetherB megawesFlexiblePlant .flexible 0
      megawesFlexibleEqState ⟨megawesFlexibleEqInput, 0⟩ megawesFlexibleEqAlg =
      ((toLp 2 ![-megawesFlexibleF0.ofLp 0, 0,
          -(megawesFlexibleF0.ofLp 2 + megawesMassVal * 10)], 0),
        toLp 2 ![megawesFlexibleF0.ofLp 0, 0, megawesFlexibleF0.ofLp 2]) := by
    rw [plantEffectiveAeroAndTetherB_def, megawesFlexibleEqState_apparentVelB,
      megawesFlexibleEqState_tetherRes]
    dsimp only
    change (((1 - (0 : ℝ)) • (aeroForceTorqueB megawesFlexibleAeroSpec (49 / 40)
          (toLp 2 ![v0, 0, 0]) megawesFlexibleEqInput).1 + (0 : ℝ) • 0 + ((0 : ℝ) * 0) • _,
        (1 - (0 : ℝ)) • (aeroForceTorqueB megawesFlexibleAeroSpec (49 / 40)
          (toLp 2 ![v0, 0, 0]) megawesFlexibleEqInput).2 + (0 : ℝ) • 0), _) = _
    rw [haero, hfTetherB]
    ext1
    · ext1 <;> simp
    · rfl
  have hdiff : awesDiffRhs megawesFlexiblePlant .flexible 0 megawesFlexibleEqState
      ⟨megawesFlexibleEqInput, 0⟩ megawesFlexibleEqAlg = 0 := by
    rw [awesDiffRhs_def, heff]
    dsimp only
    have hwinchNorm : ‖winchForceN megawesFlexibleEqAlg‖ = 40000 := by
      change ‖winchForceN ![0, megawesThetaNEq, 40000]‖ = 40000
      rw [norm_winchForceN (by norm_num)]; rfl
    have hm : megawesFlexiblePlant.aircraft.mass = megawesMassVal := rfl
    have hg : megawesFlexiblePlant.tether.gravity = 10 := rfl
    have hftot : totalAircraftForceB
        (toLp 2 ![-megawesFlexibleF0.ofLp 0, 0,
          -(megawesFlexibleF0.ofLp 2 + megawesMassVal * 10)])
        (toLp 2 ![megawesFlexibleF0.ofLp 0, 0, megawesFlexibleF0.ofLp 2])
        megawesFlexiblePlant.aircraft.mass megawesFlexiblePlant.tether.gravity
        megawesFlexibleEqState.roll megawesFlexibleEqState.pitch
        megawesFlexibleEqState.yaw = 0 := by
      rw [totalAircraftForceB_def, gravityForceB_def, DiffState.roll_def, DiffState.pitch_def,
        DiffState.yaw_def, hm, hg]
      have hgrav : so3LinearIsometryEquiv (attitudeOB 0 0 Real.pi)⁻¹
          ((megawesMassVal * 10) • EuclideanSpace.basisFun (Fin 3) ℝ 2) =
          toLp 2 ![0, 0, megawesMassVal * 10] := by
        rw [so3LinearIsometryEquiv_apply]
        ext i; fin_cases i <;>
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            EuclideanSpace.basisFun_apply]
      change _ + _ + so3LinearIsometryEquiv (attitudeOB 0 0 Real.pi)⁻¹
        ((megawesMassVal * 10) • EuclideanSpace.basisFun (Fin 3) ℝ 2) = 0
      rw [hgrav]
      ext i; fin_cases i <;> simp
    have haz : megawesFlexiblePlant.wind.windDirAzimuth = 0 := rfl
    have hwi : megawesWinchParams.inertia = 50 := rfl
    have hwr : megawesWinchParams.radius = 1 / 2 := rfl
    have hwd : megawesWinchParams.damping = 1 := rfl
    rw [hwinchNorm, hftot, haz, megawesFlexibleEqState_velW]
    ext1 <;> simp [megawesFlexibleEqState, megawesFlexiblePlant, megawesFlexibleEqInput,
      hwi, hwr, hwd]; norm_num
  have halg : awesAlgResidual megawesFlexiblePlant .flexible megawesFlexibleEqState
      megawesFlexibleEqAlg = 0 := by
    rw [awesAlgResidual_def, megawesFlexibleEqState_tetherRes]
  have hadm : IsPathAdmissible megawesFlexiblePlant .flexible megawesPathBounds
      megawesFlexibleEqState megawesFlexibleEqInput megawesFlexibleEqAlg := by
    rw [isPathAdmissible_iff, megawesFlexibleEqState_tetherRes]
    have hθpos : 0 < megawesFlexibleEqState.thetaWinch := by change (0 : ℝ) < 798; norm_num
    have hvappx : 0 < (plantApparentVelB megawesFlexiblePlant megawesFlexibleEqState).ofLp 0 := by
      rw [megawesFlexibleEqState_apparentVelB]; simpa using hv0_pos
    have hTpos : 0 < megawesFlexibleEqAlg 2 := by change (0 : ℝ) < 40000; norm_num
    have hTmax_b : megawesPathBounds.maxTension = 1000000 := rfl
    have hTmax : megawesFlexibleEqAlg 2 ≤ megawesPathBounds.maxTension := by
      rw [hTmax_b]; change (40000 : ℝ) ≤ 1000000; norm_num
    have hwr : megawesWinchParams.radius = 1 / 2 := rfl
    have hn : megawesTetherParams.numInternalNodes = 10 := rfl
    have hground : 0 < (winchNodePosN (segmentNomLength megawesFlexiblePlant.tether
        (tetherLength megawesFlexiblePlant.winch.radius megawesFlexibleEqState.thetaWinch))
        megawesFlexibleEqAlg).ofLp 2 := by
      rw [winchNodePosN_apply, segmentNomLength_def, tetherLength_def]
      change 0 < megawesWinchParams.radius * 798 /
        ((megawesTetherParams.numInternalNodes : ℝ) + 1) * (winchUnitDir 0 megawesThetaNEq).ofLp 2
      rw [hwr, hn, winchUnitDir_zero_thetaNEq]; norm_num
    have hpitch : Real.cos megawesFlexibleEqState.pitch ≠ 0 := by
      rw [DiffState.pitch_def]; change Real.cos 0 ≠ 0; simp
    have hcoll : IsTetherCollisionSafe megawesPathBounds.thetaTLow megawesPathBounds.thetaTHigh
        (aircraftTetherForceB megawesFlexibleEqState.roll megawesFlexibleEqState.pitch
          megawesFlexibleEqState.yaw megawesFlexiblePlant.wind.windDirAzimuth
          megawesFlexibleF0) := by
      rw [hfTetherB, isTetherCollisionSafe_iff]
      refine ⟨?_, (tetherBodyElevationAngle_mem_Icc _).1, (tetherBodyElevationAngle_mem_Icc _).2⟩
      intro h0
      have h2 := congrArg (fun v : ℝ³ ↦ v.ofLp 2) h0
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, PiLp.zero_apply] at h2
      linarith [megawesFlexible_f0_p0_props.2.2.1]
    have hrmin : megawesPathBounds.rMin = 100 := rfl
    have hrmax : megawesPathBounds.rMax = 1000 := rfl
    have hetamin : megawesPathBounds.etaMin = 1 / 10 := rfl
    have hetamax : megawesPathBounds.etaMax = Real.pi / 3 := rfl
    have hws : megawesPathBounds.maxWinchSpeed = 50 := rfl
    have htau : megawesPathBounds.maxTauGen = 1000000 := rfl
    have hdef : megawesPathBounds.maxDeflection = 1 := rfl
    refine ⟨hθpos, hvappx, hTpos, hTmax, hground, hpitch, hcoll,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [megawesFlexibleEqState_radialDist, hrmin]
      linarith [megawesFlexibleP0_norm_bounds.1]
    · rw [megawesFlexibleEqState_radialDist, hrmax]
      linarith [megawesFlexibleP0_norm_bounds.2.1]
    · rw [megawesFlexibleEqState_elevation, hetamin]; exact megawesFlexible_eta_bounds.1
    · rw [megawesFlexibleEqState_elevation, hetamax]; exact megawesFlexible_eta_bounds.2
    · rw [hws]; simp [megawesFlexibleEqState]
    · rw [htau]; simp [megawesFlexibleEqInput]; norm_num
    · rw [hdef]; simp [megawesFlexibleEqInput]
    · rw [hdef]; simp [megawesFlexibleEqInput]
    · rw [hdef]; simp [megawesFlexibleEqInput]
  have hhor : megawesHorizonSec = 90 := rfl
  rw [isOcpFeasible_iff]
  refine ⟨by rw [hhor]; norm_num, fun t _ ↦ ⟨?_, halg, hadm⟩, ?_, ?_, ?_⟩
  · rw [isDiffStateDerivAt_iff, hdiff]
    exact (hasDerivAt_const t megawesFlexibleEqState.toEuclidean).congr_deriv (by
      ext i; fin_cases i <;> rfl)
  · simp
  · rw [coldStartResidual_eq_zero_iff]
    exact ⟨halg, megawesFlexibleEqState_posW⟩
  · exact intervalIntegrable_const
      (c := ocpStageCost megawesFlexiblePlant .flexible megawesCostWeights
        megawesFlexibleEqState megawesFlexibleEqInput megawesFlexibleEqAlg)

end FlexibleTetherWitness

end

end Papers.arxiv_2407_14258
