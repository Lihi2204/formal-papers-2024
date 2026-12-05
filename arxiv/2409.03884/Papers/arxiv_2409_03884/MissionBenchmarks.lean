module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praveen Jawaharlal Ayyanathan, Ehsan
   Taheri, "Time-Triggered Reduced Desensitization Formulation For Solving Optimal Control
   Problems", arXiv:2409.03884, https://arxiv.org/abs/2409.03884. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03884.FuelOptimalOCP
public import Papers.arxiv_2409_03884.TriggerFactors
public import Papers.arxiv_2409_03884.ReducedDesensitization
public import Papers.arxiv_2409_03884.OrbitRaisingRDF

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section 5: Mission Benchmarks and Numerical Verification

Formalization under standard Lean axioms of Section 5 (`\label{sec:results}`, lines 213–375)
of Praveen Jawaharlal Ayyanathan and Ehsan Taheri, *"Time-Triggered Reduced Desensitization
Formulation For Solving Optimal Control Problems"* (`arXiv:2409.03884`):

- **Subsection 5.1 — Earth–Comet 67P/Churyumov–Gerasimenko Rendezvous (`\ref{tab:EC_260}`)**:
  initial and target 3D position/velocity vectors (`earthComet67PInitPos`,
  `earthComet67PInitVel`, `earthComet67PTargetPos`, `earthComet67PTargetVel`), mission parameters
  (`earthComet67PMass₀`, `earthComet67PThrust₀`, `earthComet67PIsp`, `earthComet67PTfDays`,
  `earthComet67PT2Days`, `earthComet67PQ`), `±5%` thrust perturbations
  (`earthComet67P_thrust_perturbations`), concrete active-thrust bang-off trajectory and thrust
  costate witness (`earthComet67P_trajectory_witness`), and final-mass improvement and table
  dispersion verification (`earthComet67P_mass_gain_and_table_discrepancy`).
- **Subsection 5.2 — Earth–Dionysus Rendezvous (`\ref{tab:ED_1950}`)**:
  initial and target 3D position/velocity vectors (`earthDionysusInitPos`,
  `earthDionysusInitVel`, `earthDionysusTargetPos`, `earthDionysusTargetVel`), mission parameters
  (`earthDionysusMass₀`, `earthDionysusThrust₀`, `earthDionysusIsp`, `earthDionysusTfDays`,
  `earthDionysusT2Days`, `earthDionysusQ`), `±2%` thrust perturbations
  (`earthDionysus_thrust_perturbations`), concrete active-thrust bang-off trajectory and thrust
  costate witness (`earthDionysus_trajectory_witness`), and final-mass improvement and table
  dispersion verification (`earthDionysus_mass_gain_and_table_checks`).
- **Subsection 5.3 — Orbit-Raising Benchmark (`\ref{tab:OR_2p12}`)**:
  scaled boundary conditions and parameters (`orbitRaisingR₀`, `orbitRaisingU₀`,
  `orbitRaisingV₀`, `orbitRaisingM₀`, `orbitRaisingThrust₀`, `orbitRaisingTf`,
  `orbitRaisingMDot`, `orbitRaisingQ`, `orbitRaisingT2`), thrust perturbations
  (`orbitRaising_thrust_perturbations`), strict mass positivity across `[0, 3.32]`
  (`orbitRaising_benchmark_mass_pos`), closed-form constant-steering thrust costate witness
  (`orbitRaising_benchmark_thrustCostate_witness`), joint Picard–Lindelöf ODE and thrust costate
  witness (`orbitRaising_benchmark_joint_witness`), and final-radius gains and dispersion checks
  (`orbitRaising_table_dispersion_and_radius_gain`).

## Main declarations

- `standardGravity`, `secondsPerDay`, `stateVec6`
- `earthComet67PInitPos`, `earthComet67PInitVel`, `earthComet67PTargetPos`,
  `earthComet67PTargetVel`, `earthComet67PMass₀`, `earthComet67PMass₀_def`,
  `earthComet67PThrust₀`, `earthComet67PThrust₀_def`, `earthComet67PIsp`, `earthComet67PTfDays`,
  `earthComet67PT2Days`, `earthComet67PQ`, `earthComet67P_thrust_perturbations`,
  `earthComet67P_trajectory_witness`, `earthComet67P_mass_gain_and_table_discrepancy`
- `earthDionysusInitPos`, `earthDionysusInitVel`, `earthDionysusTargetPos`,
  `earthDionysusTargetVel`, `earthDionysusMass₀`, `earthDionysusMass₀_def`,
  `earthDionysusThrust₀`, `earthDionysusThrust₀_def`, `earthDionysusIsp`, `earthDionysusTfDays`,
  `earthDionysusT2Days`, `earthDionysusQ`, `earthDionysus_thrust_perturbations`,
  `earthDionysus_trajectory_witness`, `earthDionysus_mass_gain_and_table_checks`
- `orbitRaisingR₀`, `orbitRaisingR₀_def`, `orbitRaisingU₀`, `orbitRaisingU₀_def`,
  `orbitRaisingV₀`, `orbitRaisingV₀_def`, `orbitRaisingM₀`, `orbitRaisingM₀_def`,
  `orbitRaisingThrust₀`, `orbitRaisingThrust₀_def`, `orbitRaisingTf`, `orbitRaisingMDot`,
  `orbitRaisingQ`, `orbitRaisingT2`, `orbitRaising_thrust_perturbations`,
  `orbitRaising_benchmark_mass_pos`, `orbitRaising_benchmark_thrustCostate_witness`,
  `orbitRaising_benchmark_joint_witness`, `orbitRaising_table_dispersion_and_radius_gain`

## Source correspondence

- `MainAASCO.tex`, Section 5 (`\label{sec:results}`, lines
  213–375): Subsections 5.1–5.3 and Tables `\ref{tab:EC_260}`, `\ref{tab:ED_1950}`, and
  `\ref{tab:OR_2p12}`.

## Formalization Notes

- In Table `\ref{tab:EC_260}` (lines 233–251), the printed dispersion column `d` swaps the
  `t_2 = 260` days block (`1.1649` and `0.4937` printed) with the `t_2 = 1776` days block (`0.4512`
  and `0.6797` printed): `|2049.6331 - 2049.1819| = 0.4512` and `|2049.8615 - 2049.1819| = 0.6796`
  belong to `t_2 = 260` days, whereas `|1999.3869 - 2000.5518| = 1.1649` and
  `|2000.0582 - 2000.5518| = 0.4936` belong to `t_2 = 1776` days.
- In Table `\ref{tab:ED_1950}` (lines 287–306), for `t_2 = 1950` days, the printed dispersions
  `0.650` and `0.857` differ from `|2574.3378 - 2573.9745| = 0.3633` and
  `|2573.1139 - 2573.9745| = 0.8606`, while the `t_2 = 3534` days entries `0.837` and `0.863`
  match `|2558.9599 - 2558.1230| = 0.8369` and `|2557.2601 - 2558.1230| = 0.8629` rounded to
  three decimal places; also the `t_2 = 1950` rows print `Q = 0` whereas the text states
  `Q = 0.0001` (and Subsection 5.1 prose line 219 prints `Q = 0.001` while Table
  `\ref{tab:EC_260}` prints `Q = 0.0001`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2409_03884

/-! ### Common mission constants and bang-off trajectory witness construction -/

section CommonConstantsAndWitness

/-- Standard sea-level gravitational acceleration `g₀ = 9.80665` m/s². -/
def standardGravity : ℝ := 9.80665

/-- Definitional unfolding of `standardGravity`. -/
lemma standardGravity_def : standardGravity = 9.80665 := rfl

/-- Pointwise evaluation of `standardGravity`. -/
@[simp, grind =]
lemma standardGravity_apply : standardGravity = 9.80665 := rfl

/-- Number of seconds per solar day (`86400` s/day). -/
def secondsPerDay : ℝ := 86400

/-- Definitional unfolding of `secondsPerDay`. -/
lemma secondsPerDay_def : secondsPerDay = 86400 := rfl

/-- Pointwise evaluation of `secondsPerDay`. -/
@[simp, grind =]
lemma secondsPerDay_apply : secondsPerDay = 86400 := rfl

/-- Concatenation of 3D position `r` and 3D velocity `v` into a 6D Cartesian state vector. -/
noncomputable def stateVec6 (r v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![r 0, r 1, r 2, v 0, v 1, v 2]

/-- Definitional unfolding of `stateVec6`. -/
lemma stateVec6_def (r v : EuclideanSpace ℝ (Fin 3)) :
    stateVec6 r v = WithLp.toLp 2 ![r 0, r 1, r 2, v 0, v 1, v 2] := rfl

/-- Pointwise evaluation of `stateVec6`. -/
@[simp, grind =]
lemma stateVec6_apply (r v : EuclideanSpace ℝ (Fin 3)) :
    stateVec6 r v = WithLp.toLp 2 ![r 0, r 1, r 2, v 0, v 1, v 2] := rfl

private lemma hasDerivAt_toLp_fin6 {f : ℝ → Fin 6 → ℝ} (df : Fin 6 → ℝ) {t : ℝ}
    (hf : ∀ i : Fin 6, HasDerivAt (fun s ↦ f s i) (df i) t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 (f s)) (WithLp.toLp 2 df) t := by
  have hpi := hasFDerivAt_pi.mpr fun i ↦ (hf i).hasFDerivAt
  have hcomp :=
    ((EuclideanSpace.equiv (Fin 6) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp
      t hpi).hasDerivAt
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  ext i
  simp

private lemma exists_bangOff_mission_witness
    (T c m₀ m_f tf : ℝ) (x₀ xT : EuclideanSpace ℝ (Fin 6))
    (hT : 0 < T) (hc : 0 < c) (hmf : 0 < m_f) (hm : m_f < m₀)
    (htb : (c / T) * (m₀ - m_f) < tf) :
    ∃ (A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6))
      (B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
      (x : ℝ → EuclideanSpace ℝ (Fin 6))
      (m δ lamT : ℝ → ℝ)
      (uHat : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsFuelOptimalTrajectory A B T c 0 tf x₀ xT x m δ uHat ∧
        IsThrustCostateSolution 1 1 1 1 c 0 tf m δ lamT uHat ∧
        m 0 = m₀ ∧
        m tf = m_f ∧
        directRdfResidual xT x lamT tf = 0 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) ((c / T) * (m₀ - m_f)), δ t = 1) ∧
        (∀ t ∈ Set.Ioc ((c / T) * (m₀ - m_f)) tf, δ t = 0) := by
  let tb : ℝ := (c / T) * (m₀ - m_f)
  have htb_pos : 0 < tb := mul_pos (div_pos hc hT) (sub_pos.mpr hm)
  have htf_pos : 0 < tf := htb_pos.trans htb
  have hm₀_pos : 0 < m₀ := hmf.trans hm
  have hmtb : m₀ - (T / c) * tb = m_f := by
    dsimp only [tb]
    field_simp [hT.ne', hc.ne']
    ring
  let dv : ℝ := c * Real.log (m₀ / m_f)
  let e₃ : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![0, 0, 0, dv, 0, 0]
  let a₀ : EuclideanSpace ℝ (Fin 6) := (1 / tf) • (xT - x₀ - e₃)
  let A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6) := fun _ _ ↦ a₀
  let B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ := fun _ _ ↦
    Matrix.of ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  let uHat : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ WithLp.toLp 2 ![1, 0, 0]
  let δ : ℝ → ℝ := fun t ↦ if t ≤ tb then 1 else 0
  let m : ℝ → ℝ := fun t ↦ if t ≤ tb then m₀ - (T / c) * t else m_f
  let xArc1 : ℝ → EuclideanSpace ℝ (Fin 6) := fun t ↦
    x₀ + t • a₀ + WithLp.toLp 2 ![0, 0, 0, c * (Real.log m₀ - Real.log (m₀ - (T / c) * t)), 0, 0]
  let xArc2 : ℝ → EuclideanSpace ℝ (Fin 6) := fun t ↦ x₀ + t • a₀ + e₃
  let x : ℝ → EuclideanSpace ℝ (Fin 6) := fun t ↦ if t ≤ tb then xArc1 t else xArc2 t
  let lamTArc1 : ℝ → ℝ := fun t ↦
    (t - tb) / c + (c / T) * (Real.log (m₀ - (T / c) * t) - Real.log m_f)
  let lamT : ℝ → ℝ := fun t ↦ if t ≤ tb then lamTArc1 t else 0
  have hlog_cd : ContDiffOn ℝ 1 (fun t : ℝ ↦ Real.log (m₀ - (T / c) * t)) (Set.Icc 0 tb) := by
    intro t ht
    have hm_pos : 0 < m₀ - (T / c) * t := by
      have hle : (T / c) * t ≤ (T / c) * tb :=
        mul_le_mul_of_nonneg_left ht.2 (div_pos hT hc).le
      linarith
    exact ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).log
      hm_pos.ne').contDiffWithinAt
  have hx_pw : TauCeti.IsPiecewiseC1On x 0 tf := by
    have hx1_cd : ContDiffOn ℝ 1 xArc1 (Set.uIcc 0 tb) := by
      rw [Set.uIcc_of_le htb_pos.le]
      have hlin : ContDiffOn ℝ 1 (fun t : ℝ ↦ x₀ + t • a₀) (Set.Icc 0 tb) :=
        contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const)
      have hvec : ContDiffOn ℝ 1
          (fun t : ℝ ↦ WithLp.toLp 2
            ![(0 : ℝ), 0, 0, c * (Real.log m₀ - Real.log (m₀ - (T / c) * t)), 0, 0])
          (Set.Icc 0 tb) := by
        refine (WithLp.linearEquiv 2 ℝ
          (Fin 6 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
          (contDiffOn_pi.mpr fun i ↦ ?_)
        fin_cases i
        · exact contDiffOn_const
        · exact contDiffOn_const
        · exact contDiffOn_const
        · exact contDiffOn_const.mul (contDiffOn_const.sub hlog_cd)
        · exact contDiffOn_const
        · exact contDiffOn_const
      exact hlin.add hvec
    have hx2_cd : ContDiffOn ℝ 1 xArc2 (Set.uIcc tb tf) :=
      (contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const)).add contDiffOn_const
    have hx_match : xArc1 tb = xArc2 tb := by
      dsimp only [xArc1, xArc2, e₃, dv]
      rw [hmtb, Real.log_div hm₀_pos.ne' hmf.ne']
    exact (TauCeti.IsPiecewiseC1On.of_contDiffOn hx1_cd).if_le
      (TauCeti.IsPiecewiseC1On.of_contDiffOn hx2_cd) htb_pos.le htb.le hx_match
  have hm_pw : TauCeti.IsPiecewiseC1On m 0 tf :=
    (TauCeti.IsPiecewiseC1On.of_contDiffOn
      (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id))).if_le
      (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const) htb_pos.le htb.le hmtb
  have hlam_pw : TauCeti.IsPiecewiseC1On lamT 0 tf := by
    have hlam1_cd : ContDiffOn ℝ 1 lamTArc1 (Set.uIcc 0 tb) := by
      rw [Set.uIcc_of_le htb_pos.le]
      exact ((contDiffOn_id.sub contDiffOn_const).div_const c).add
        (contDiffOn_const.mul (hlog_cd.sub contDiffOn_const))
    have hlam_match : lamTArc1 tb = 0 := by
      dsimp only [lamTArc1]
      rw [hmtb]
      ring
    exact (TauCeti.IsPiecewiseC1On.of_contDiffOn hlam1_cd).if_le
      (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const) htb_pos.le htb.le hlam_match
  have hx₀_eq : x 0 = x₀ := by
    dsimp only [x, xArc1]
    rw [ite_eq_left htb_pos.le]
    ext i
    fin_cases i <;> simp
  have hxtf_eq : x tf = xT := by
    dsimp only [x, xArc2]
    rw [ite_eq_right (not_le.mpr htb)]
    have hsmul : tf • a₀ = xT - x₀ - e₃ := by
      dsimp only [a₀]
      rw [smul_smul, mul_one_div_cancel htf_pos.ne', one_smul]
    rw [hsmul]
    abel
  have hlam_tf : lamT tf = 0 := by
    dsimp only [lamT]
    exact ite_eq_right (not_le.mpr htb)
  have hode_both : ∀ t ∈ Set.Ioo (0 : ℝ) tf \ (({tb} : Finset ℝ) : Set ℝ),
      (HasDerivAt x (stateRhs A B T (x t) (m t) (δ t) (uHat t) t) t ∧
        HasDerivAt m (massRhs T c (δ t)) t) ∧
      HasDerivAt lamT (thrustCostateRhs 1 1 1 1 c (m t) (δ t) (uHat t)) t := by
    intro t ht
    have hne : t ≠ tb := fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_singleton.mpr h))
    have hxa_d : HasDerivAt (fun s : ℝ ↦ x₀ + s • a₀) a₀ t :=
      ((hasDerivAt_const t x₀).add ((hasDerivAt_id t).smul_const a₀)).congr_deriv (by simp)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm_pos : 0 < m₀ - (T / c) * t := by
        have hlt_mul : (T / c) * t < (T / c) * tb := mul_lt_mul_of_pos_left hlt (div_pos hT hc)
        linarith
      have hlin_d : HasDerivAt (fun s : ℝ ↦ m₀ - (T / c) * s) (-(T / c)) t := by
        have hd := (hasDerivAt_const t m₀).sub ((hasDerivAt_id t).const_mul (T / c))
        refine hd.congr_deriv ?_
        ring
      have hlog_d : HasDerivAt (fun s : ℝ ↦ Real.log (m₀ - (T / c) * s))
          (-(T / c) / (m₀ - (T / c) * t)) t :=
        hlin_d.log hm_pos.ne'
      have hvec_d : HasDerivAt
          (fun s : ℝ ↦ WithLp.toLp 2
            ![(0 : ℝ), 0, 0, c * (Real.log m₀ - Real.log (m₀ - (T / c) * s)), 0, 0])
          (WithLp.toLp 2 ![0, 0, 0, T / (m₀ - (T / c) * t), 0, 0]) t := by
        refine hasDerivAt_toLp_fin6 ![0, 0, 0, T / (m₀ - (T / c) * t), 0, 0] fun i ↦ ?_
        fin_cases i
        · exact hasDerivAt_const t (0 : ℝ)
        · exact hasDerivAt_const t (0 : ℝ)
        · exact hasDerivAt_const t (0 : ℝ)
        · have hd := ((hasDerivAt_const t (Real.log m₀)).sub hlog_d).const_mul c
          refine hd.congr_deriv ?_
          field_simp [hc.ne', hm_pos.ne']
          simp
          ring
        · exact hasDerivAt_const t (0 : ℝ)
        · exact hasDerivAt_const t (0 : ℝ)
      have hx1_d : HasDerivAt xArc1 (stateRhs A B T (x t) (m t) (δ t) (uHat t) t) t := by
        refine (hxa_d.add hvec_d).congr_deriv ?_
        rw [stateRhs_apply, controlAccel_apply]
        ext i
        fin_cases i <;> simp [A, B, m, δ, uHat, hlt.le, Matrix.toLpLin_apply]
      have hx_d : HasDerivAt x (stateRhs A B T (x t) (m t) (δ t) (uHat t) t) t := by
        refine hx1_d.congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hlt] with s hs
        simp [x, hs.le]
      have hm_d : HasDerivAt m (massRhs T c (δ t)) t := by
        have hm1 : HasDerivAt (fun s : ℝ ↦ m₀ - (T / c) * s) (massRhs T c (δ t)) t := by
          rw [massRhs_apply]
          simp only [δ, hlt.le, ↓reduceIte, mul_one]
          exact hlin_d
        refine hm1.congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hlt] with s hs
        simp [m, hs.le]
      have hlam_d : HasDerivAt lamT (thrustCostateRhs 1 1 1 1 c (m t) (δ t) (uHat t)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s - tb) / c) (1 / c) t := by
          simpa using ((hasDerivAt_id t).sub_const tb).div_const c
        have h2 : HasDerivAt
            (fun s : ℝ ↦ (c / T) * (Real.log (m₀ - (T / c) * s) - Real.log m_f))
            ((c / T) * (-(T / c) / (m₀ - (T / c) * t))) t :=
          (hlog_d.sub_const (Real.log m_f)).const_mul (c / T)
        have hlam1 : HasDerivAt lamTArc1
            (thrustCostateRhs 1 1 1 1 c (m t) (δ t) (uHat t)) t := by
          refine (h1.add h2).congr_deriv ?_
          rw [thrustCostateRhs_apply]
          simp only [m, δ, uHat, hlt.le, ↓reduceIte, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have hcm_ne : c * m₀ - T * t ≠ 0 := by
            have hmul_c : 0 < c * (m₀ - (T / c) * t) := mul_pos hc hm_pos
            have hrew : c * (m₀ - (T / c) * t) = c * m₀ - T * t := by
              field_simp [hc.ne']
            linarith
          field_simp [hT.ne', hc.ne', hm_pos.ne', hcm_ne]
          ring
        refine hlam1.congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hlt] with s hs
        simp [lamT, hs.le]
      exact ⟨⟨hx_d, hm_d⟩, hlam_d⟩
    · have hnot : ¬ t ≤ tb := not_le.mpr hgt
      have hx2_d : HasDerivAt xArc2 (stateRhs A B T (x t) (m t) (δ t) (uHat t) t) t := by
        refine (hxa_d.add (hasDerivAt_const t e₃)).congr_deriv ?_
        rw [stateRhs_apply, controlAccel_apply]
        simp [A, δ, hnot]
      have hx_d : HasDerivAt x (stateRhs A B T (x t) (m t) (δ t) (uHat t) t) t := by
        refine hx2_d.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        simp [x, not_le.mpr hs]
      have hm_d : HasDerivAt m (massRhs T c (δ t)) t := by
        have hm2 : HasDerivAt (fun _ : ℝ ↦ m_f) (massRhs T c (δ t)) t := by
          rw [massRhs_apply]
          simp only [δ, hnot, ↓reduceIte, mul_zero]
          exact hasDerivAt_const t m_f
        refine hm2.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        simp [m, not_le.mpr hs]
      have hlam_d : HasDerivAt lamT (thrustCostateRhs 1 1 1 1 c (m t) (δ t) (uHat t)) t := by
        have hlam2 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ))
            (thrustCostateRhs 1 1 1 1 c (m t) (δ t) (uHat t)) t := by
          rw [thrustCostateRhs_apply]
          simp only [δ, hnot, ↓reduceIte, zero_div, neg_zero, zero_mul]
          exact hasDerivAt_const t (0 : ℝ)
        refine hlam2.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        simp [lamT, not_le.mpr hs]
      exact ⟨⟨hx_d, hm_d⟩, hlam_d⟩
  refine ⟨A, B, x, m, δ, lamT, uHat, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine isFuelOptimalTrajectory_iff.mpr
      ⟨hx_pw, hm_pw, ?_, ?_, ?_, ⟨{tb}, fun t ht ↦ (hode_both t ht).1⟩, hx₀_eq, hxtf_eq⟩
    · intro t _
      dsimp only [m]
      split_ifs with hle
      · have hmul : (T / c) * t ≤ (T / c) * tb :=
          mul_le_mul_of_nonneg_left hle (div_pos hT hc).le
        linarith
      · exact hmf
    · intro t _
      dsimp only [δ]
      split_ifs <;> norm_num
    · intro t _
      rw [EuclideanSpace.norm_eq]
      simp [uHat, Fin.sum_univ_three]
  · exact isThrustCostateSolution_iff.mpr
      ⟨hlam_pw, ⟨{tb}, fun t ht ↦ (hode_both t ht).2⟩, hlam_tf⟩
  · dsimp only [m]
    rw [ite_eq_left htb_pos.le]
    ring
  · dsimp only [m]
    exact ite_eq_right (not_le.mpr htb)
  · rw [directRdfResidual_eq_zero_iff]
    exact ⟨hxtf_eq, hlam_tf⟩
  · intro t ht
    exact ite_eq_left ht.2
  · intro t ht
    exact ite_eq_right (not_le.mpr ht.1)

end CommonConstantsAndWitness

/-! ### Subsection 5.1: Earth–Comet 67P/Churyumov–Gerasimenko Rendezvous Benchmark -/

section EarthComet67P

/-- Initial heliocentric position vector (km) for the Earth–Comet 67P rendezvous benchmark. -/
noncomputable def earthComet67PInitPos : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-10687809.15, -151602518.3, 8676.494013]

/-- Definitional unfolding of `earthComet67PInitPos`. -/
lemma earthComet67PInitPos_def :
    earthComet67PInitPos = WithLp.toLp 2 ![-10687809.15, -151602518.3, 8676.494013] := rfl

/-- Pointwise evaluation of `earthComet67PInitPos`. -/
@[simp, grind =]
lemma earthComet67PInitPos_apply :
    earthComet67PInitPos = WithLp.toLp 2 ![-10687809.15, -151602518.3, 8676.494013] := rfl

/-- Initial heliocentric velocity vector (km/s) for the Earth–Comet 67P rendezvous benchmark. -/
noncomputable def earthComet67PInitVel : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![29.22497601, -2.197707221, 0.000972199]

/-- Definitional unfolding of `earthComet67PInitVel`. -/
lemma earthComet67PInitVel_def :
    earthComet67PInitVel = WithLp.toLp 2 ![29.22497601, -2.197707221, 0.000972199] := rfl

/-- Pointwise evaluation of `earthComet67PInitVel`. -/
@[simp, grind =]
lemma earthComet67PInitVel_apply :
    earthComet67PInitVel = WithLp.toLp 2 ![29.22497601, -2.197707221, 0.000972199] := rfl

/-- Target heliocentric position vector (km) for the Earth–Comet 67P rendezvous benchmark. -/
noncomputable def earthComet67PTargetPos : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-536251927.7, -126576922.3, 14541016.26]

/-- Definitional unfolding of `earthComet67PTargetPos`. -/
lemma earthComet67PTargetPos_def :
    earthComet67PTargetPos = WithLp.toLp 2 ![-536251927.7, -126576922.3, 14541016.26] := rfl

/-- Pointwise evaluation of `earthComet67PTargetPos`. -/
@[simp, grind =]
lemma earthComet67PTargetPos_apply :
    earthComet67PTargetPos = WithLp.toLp 2 ![-536251927.7, -126576922.3, 14541016.26] := rfl

/-- Target heliocentric velocity vector (km/s) for the Earth–Comet 67P rendezvous benchmark. -/
noncomputable def earthComet67PTargetVel : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-6.858900316, -13.35248149, -0.453167946]

/-- Definitional unfolding of `earthComet67PTargetVel`. -/
lemma earthComet67PTargetVel_def :
    earthComet67PTargetVel = WithLp.toLp 2 ![-6.858900316, -13.35248149, -0.453167946] := rfl

/-- Pointwise evaluation of `earthComet67PTargetVel`. -/
@[simp, grind =]
lemma earthComet67PTargetVel_apply :
    earthComet67PTargetVel = WithLp.toLp 2 ![-6.858900316, -13.35248149, -0.453167946] := rfl

/-- Initial spacecraft mass `m₀ = 3000` kg for the Earth–Comet 67P benchmark. -/
def earthComet67PMass₀ : ℝ := 3000

/-- Definitional unfolding of `earthComet67PMass₀`. -/
lemma earthComet67PMass₀_def : earthComet67PMass₀ = 3000 := rfl

/-- Pointwise evaluation of `earthComet67PMass₀`. -/
@[simp, grind =]
lemma earthComet67PMass₀_apply : earthComet67PMass₀ = 3000 := rfl

/-- Nominal thrust `T₀ = 0.6` N for the Earth–Comet 67P benchmark. -/
def earthComet67PThrust₀ : ℝ := 0.6

/-- Definitional unfolding of `earthComet67PThrust₀`. -/
lemma earthComet67PThrust₀_def : earthComet67PThrust₀ = 0.6 := rfl

/-- Pointwise evaluation of `earthComet67PThrust₀`. -/
@[simp, grind =]
lemma earthComet67PThrust₀_apply : earthComet67PThrust₀ = 0.6 := rfl

/-- Constant specific impulse `I_{\mathrm{sp}} = 3000` s for the Earth–Comet 67P benchmark. -/
def earthComet67PIsp : ℝ := 3000

/-- Definitional unfolding of `earthComet67PIsp`. -/
lemma earthComet67PIsp_def : earthComet67PIsp = 3000 := rfl

/-- Pointwise evaluation of `earthComet67PIsp`. -/
@[simp, grind =]
lemma earthComet67PIsp_apply : earthComet67PIsp = 3000 := rfl

/-- Total mission flight time `t_f = 1776` days for the Earth–Comet 67P benchmark. -/
def earthComet67PTfDays : ℝ := 1776

/-- Definitional unfolding of `earthComet67PTfDays`. -/
lemma earthComet67PTfDays_def : earthComet67PTfDays = 1776 := rfl

/-- Pointwise evaluation of `earthComet67PTfDays`. -/
@[simp, grind =]
lemma earthComet67PTfDays_apply : earthComet67PTfDays = 1776 := rfl

/-- Representative partial-horizon desensitization cutoff `t_2 = 260` days for Earth–Comet 67P. -/
def earthComet67PT2Days : ℝ := 260

/-- Definitional unfolding of `earthComet67PT2Days`. -/
lemma earthComet67PT2Days_def : earthComet67PT2Days = 260 := rfl

/-- Pointwise evaluation of `earthComet67PT2Days`. -/
@[simp, grind =]
lemma earthComet67PT2Days_apply : earthComet67PT2Days = 260 := rfl

/-- Tabulated desensitization penalty weight `Q = 0.0001` for Earth–Comet 67P. -/
def earthComet67PQ : ℝ := 0.0001

/-- Definitional unfolding of `earthComet67PQ`. -/
lemma earthComet67PQ_def : earthComet67PQ = 0.0001 := rfl

/-- Pointwise evaluation of `earthComet67PQ`. -/
@[simp, grind =]
lemma earthComet67PQ_apply : earthComet67PQ = 0.0001 := rfl

/-- Exact `±5%` thrust perturbation levels `0.63` N and `0.57` N around `T₀ = 0.6` N for the
Earth–Comet 67P rendezvous dispersion study. -/
theorem earthComet67P_thrust_perturbations :
    earthComet67PThrust₀ * (1 + 5 / 100) = 0.63 ∧
      earthComet67PThrust₀ * (1 - 5 / 100) = 0.57 := by
  rw [earthComet67PThrust₀_apply]
  norm_num

/-- Concrete active-thrust bang-off piecewise-`C¹` trajectory and thrust costate witness on
`[0, 1776 * 86400]` for the Earth–Comet 67P benchmark with `T = 0.6` N, `m(0) = 3000` kg, and
`m(1776 * 86400) = 2049.1819` kg. -/
theorem earthComet67P_trajectory_witness :
    let c : ℝ := exhaustVelocity earthComet67PIsp standardGravity
    let tf : ℝ := earthComet67PTfDays * secondsPerDay
    let x₀ : EuclideanSpace ℝ (Fin 6) := stateVec6 earthComet67PInitPos earthComet67PInitVel
    let xT : EuclideanSpace ℝ (Fin 6) := stateVec6 earthComet67PTargetPos earthComet67PTargetVel
    ∃ (A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6))
      (B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
      (x : ℝ → EuclideanSpace ℝ (Fin 6))
      (m δ lamT : ℝ → ℝ)
      (uHat : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsFuelOptimalTrajectory A B earthComet67PThrust₀ c 0 tf x₀ xT x m δ uHat ∧
        IsThrustCostateSolution 1 1 1 1 c 0 tf m δ lamT uHat ∧
        m 0 = earthComet67PMass₀ ∧
        m tf = 2049.1819 ∧
        directRdfResidual xT x lamT tf = 0 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) ((c / earthComet67PThrust₀) * (earthComet67PMass₀ - 2049.1819)),
          δ t = 1) ∧
        (∀ t ∈ Set.Ioc ((c / earthComet67PThrust₀) * (earthComet67PMass₀ - 2049.1819)) tf,
          δ t = 0) := by
  refine exists_bangOff_mission_witness earthComet67PThrust₀
    (exhaustVelocity earthComet67PIsp standardGravity) earthComet67PMass₀ 2049.1819
    (earthComet67PTfDays * secondsPerDay) _ _
    (by simp; norm_num) (by simp; norm_num) (by norm_num) (by simp; norm_num) (by simp; norm_num)

/-- Exact final-mass gain (`48.6301` kg, strictly between `48` kg and `49` kg) for `t_2 = 260` days
over full-mission desensitization (`t_2 = 1776` days), together with the exact dispersion
transposition identities (`0.4512` and `0.6796` at `t_2 = 260` days vs. `1.1649` and `0.4936` at
`t_2 = 1776` days) in the Earth–Comet 67P benchmark. -/
theorem earthComet67P_mass_gain_and_table_discrepancy :
    2049.1819 - 2000.5518 = (48.6301 : ℝ) ∧
      (48 < (2049.1819 : ℝ) - 2000.5518 ∧ (2049.1819 : ℝ) - 2000.5518 < 49) ∧
      |(2049.6331 : ℝ) - 2049.1819| = 0.4512 ∧
      |(2049.8615 : ℝ) - 2049.1819| = 0.6796 ∧
      |(1999.3869 : ℝ) - 2000.5518| = 1.1649 ∧
      |(2000.0582 : ℝ) - 2000.5518| = 0.4936 ∧
      (|(2049.6331 : ℝ) - 2049.1819| ≠ 1.1649 ∧
        |(2049.8615 : ℝ) - 2049.1819| ≠ 0.4937) ∧
      earthComet67PT2Days < earthComet67PTfDays := by
  rw [earthComet67PT2Days_apply, earthComet67PTfDays_apply]
  norm_num

end EarthComet67P

/-! ### Subsection 5.2: Earth–Dionysus Rendezvous Benchmark -/

section EarthDionysus

/-- Initial heliocentric position vector (km) for the Earth–Dionysus rendezvous benchmark. -/
noncomputable def earthDionysusInitPos : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-3637871.081, 147099798.784, -2261.441]

/-- Definitional unfolding of `earthDionysusInitPos`. -/
lemma earthDionysusInitPos_def :
    earthDionysusInitPos = WithLp.toLp 2 ![-3637871.081, 147099798.784, -2261.441] := rfl

/-- Pointwise evaluation of `earthDionysusInitPos`. -/
@[simp, grind =]
lemma earthDionysusInitPos_apply :
    earthDionysusInitPos = WithLp.toLp 2 ![-3637871.081, 147099798.784, -2261.441] := rfl

/-- Initial heliocentric velocity vector (km/s) for the Earth–Dionysus rendezvous benchmark. -/
noncomputable def earthDionysusInitVel : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-30.265097, -0.8486854, 0.0000505]

/-- Definitional unfolding of `earthDionysusInitVel`. -/
lemma earthDionysusInitVel_def :
    earthDionysusInitVel = WithLp.toLp 2 ![-30.265097, -0.8486854, 0.0000505] := rfl

/-- Pointwise evaluation of `earthDionysusInitVel`. -/
@[simp, grind =]
lemma earthDionysusInitVel_apply :
    earthDionysusInitVel = WithLp.toLp 2 ![-30.265097, -0.8486854, 0.0000505] := rfl

/-- Target heliocentric position vector (km) for the Earth–Dionysus rendezvous benchmark. -/
noncomputable def earthDionysusTargetPos : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-302452014.884, 316097179.632, 82872290.075]

/-- Definitional unfolding of `earthDionysusTargetPos`. -/
lemma earthDionysusTargetPos_def :
    earthDionysusTargetPos = WithLp.toLp 2 ![-302452014.884, 316097179.632, 82872290.075] := rfl

/-- Pointwise evaluation of `earthDionysusTargetPos`. -/
@[simp, grind =]
lemma earthDionysusTargetPos_apply :
    earthDionysusTargetPos = WithLp.toLp 2 ![-302452014.884, 316097179.632, 82872290.075] := rfl

/-- Target heliocentric velocity vector (km/s) for the Earth–Dionysus rendezvous benchmark. -/
noncomputable def earthDionysusTargetVel : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-4.53347379984, -13.1103098008, 0.65616382602]

/-- Definitional unfolding of `earthDionysusTargetVel`. -/
lemma earthDionysusTargetVel_def :
    earthDionysusTargetVel =
      WithLp.toLp 2 ![-4.53347379984, -13.1103098008, 0.65616382602] := rfl

/-- Pointwise evaluation of `earthDionysusTargetVel`. -/
@[simp, grind =]
lemma earthDionysusTargetVel_apply :
    earthDionysusTargetVel =
      WithLp.toLp 2 ![-4.53347379984, -13.1103098008, 0.65616382602] := rfl

/-- Initial spacecraft mass `m₀ = 4000` kg for the Earth–Dionysus benchmark. -/
def earthDionysusMass₀ : ℝ := 4000

/-- Definitional unfolding of `earthDionysusMass₀`. -/
lemma earthDionysusMass₀_def : earthDionysusMass₀ = 4000 := rfl

/-- Pointwise evaluation of `earthDionysusMass₀`. -/
@[simp, grind =]
lemma earthDionysusMass₀_apply : earthDionysusMass₀ = 4000 := rfl

/-- Nominal thrust `T₀ = 0.32` N for the Earth–Dionysus benchmark. -/
def earthDionysusThrust₀ : ℝ := 0.32

/-- Definitional unfolding of `earthDionysusThrust₀`. -/
lemma earthDionysusThrust₀_def : earthDionysusThrust₀ = 0.32 := rfl

/-- Pointwise evaluation of `earthDionysusThrust₀`. -/
@[simp, grind =]
lemma earthDionysusThrust₀_apply : earthDionysusThrust₀ = 0.32 := rfl

/-- Constant specific impulse `I_{\mathrm{sp}} = 3000` s for the Earth–Dionysus benchmark. -/
def earthDionysusIsp : ℝ := 3000

/-- Definitional unfolding of `earthDionysusIsp`. -/
lemma earthDionysusIsp_def : earthDionysusIsp = 3000 := rfl

/-- Pointwise evaluation of `earthDionysusIsp`. -/
@[simp, grind =]
lemma earthDionysusIsp_apply : earthDionysusIsp = 3000 := rfl

/-- Total mission flight time `t_f = 3534` days for the Earth–Dionysus benchmark. -/
def earthDionysusTfDays : ℝ := 3534

/-- Definitional unfolding of `earthDionysusTfDays`. -/
lemma earthDionysusTfDays_def : earthDionysusTfDays = 3534 := rfl

/-- Pointwise evaluation of `earthDionysusTfDays`. -/
@[simp, grind =]
lemma earthDionysusTfDays_apply : earthDionysusTfDays = 3534 := rfl

/-- Representative partial-horizon desensitization cutoff `t_2 = 1950` days for Earth–Dionysus. -/
def earthDionysusT2Days : ℝ := 1950

/-- Definitional unfolding of `earthDionysusT2Days`. -/
lemma earthDionysusT2Days_def : earthDionysusT2Days = 1950 := rfl

/-- Pointwise evaluation of `earthDionysusT2Days`. -/
@[simp, grind =]
lemma earthDionysusT2Days_apply : earthDionysusT2Days = 1950 := rfl

/-- Fixed desensitization penalty weight `Q = 0.0001` for Earth–Dionysus. -/
def earthDionysusQ : ℝ := 0.0001

/-- Definitional unfolding of `earthDionysusQ`. -/
lemma earthDionysusQ_def : earthDionysusQ = 0.0001 := rfl

/-- Pointwise evaluation of `earthDionysusQ`. -/
@[simp, grind =]
lemma earthDionysusQ_apply : earthDionysusQ = 0.0001 := rfl

/-- Exact `±2%` thrust perturbation levels `0.3264` N and `0.3136` N around `T₀ = 0.32` N for the
Earth–Dionysus rendezvous dispersion study. -/
theorem earthDionysus_thrust_perturbations :
    earthDionysusThrust₀ * (1 + 2 / 100) = 0.3264 ∧
      earthDionysusThrust₀ * (1 - 2 / 100) = 0.3136 := by
  rw [earthDionysusThrust₀_apply]
  norm_num

/-- Concrete active-thrust bang-off piecewise-`C¹` trajectory and thrust costate witness on
`[0, 3534 * 86400]` for the Earth–Dionysus benchmark with `T = 0.32` N, `m(0) = 4000` kg, and
`m(3534 * 86400) = 2573.9745` kg. -/
theorem earthDionysus_trajectory_witness :
    let c : ℝ := exhaustVelocity earthDionysusIsp standardGravity
    let tf : ℝ := earthDionysusTfDays * secondsPerDay
    let x₀ : EuclideanSpace ℝ (Fin 6) := stateVec6 earthDionysusInitPos earthDionysusInitVel
    let xT : EuclideanSpace ℝ (Fin 6) := stateVec6 earthDionysusTargetPos earthDionysusTargetVel
    ∃ (A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6))
      (B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
      (x : ℝ → EuclideanSpace ℝ (Fin 6))
      (m δ lamT : ℝ → ℝ)
      (uHat : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsFuelOptimalTrajectory A B earthDionysusThrust₀ c 0 tf x₀ xT x m δ uHat ∧
        IsThrustCostateSolution 1 1 1 1 c 0 tf m δ lamT uHat ∧
        m 0 = earthDionysusMass₀ ∧
        m tf = 2573.9745 ∧
        directRdfResidual xT x lamT tf = 0 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) ((c / earthDionysusThrust₀) * (earthDionysusMass₀ - 2573.9745)),
          δ t = 1) ∧
        (∀ t ∈ Set.Ioc ((c / earthDionysusThrust₀) * (earthDionysusMass₀ - 2573.9745)) tf,
          δ t = 0) := by
  refine exists_bangOff_mission_witness earthDionysusThrust₀
    (exhaustVelocity earthDionysusIsp standardGravity) earthDionysusMass₀ 2573.9745
    (earthDionysusTfDays * secondsPerDay) _ _
    (by simp; norm_num) (by simp; norm_num) (by norm_num) (by simp; norm_num) (by simp; norm_num)

/-- Exact final-mass gain (`15.8515` kg) for `t_2 = 1950` days over full-mission desensitization
(`t_2 = 3534` days), together with the exact dispersion checks (`0.8369` and `0.8629` at
`t_2 = 3534` days, and `0.3633 ≠ 0.650` and `0.8606 ≠ 0.857` at `t_2 = 1950` days) in the
Earth–Dionysus benchmark. -/
theorem earthDionysus_mass_gain_and_table_checks :
    2573.9745 - 2558.1230 = (15.8515 : ℝ) ∧
      |(2558.9599 : ℝ) - 2558.1230| = 0.8369 ∧
      |(2557.2601 : ℝ) - 2558.1230| = 0.8629 ∧
      (|(2574.3378 : ℝ) - 2573.9745| = 0.3633 ∧
        |(2574.3378 : ℝ) - 2573.9745| ≠ 0.650) ∧
      (|(2573.1139 : ℝ) - 2573.9745| = 0.8606 ∧
        |(2573.1139 : ℝ) - 2573.9745| ≠ 0.857) ∧
      0 < earthDionysusQ ∧
      earthDionysusT2Days < earthDionysusTfDays := by
  rw [earthDionysusQ_apply, earthDionysusT2Days_apply, earthDionysusTfDays_apply]
  norm_num

end EarthDionysus

/-! ### Subsection 5.3: Orbit-Raising Benchmark -/

section OrbitRaisingBenchmark

/-- Scaled initial radial coordinate `r₀ = 1` for the orbit-raising benchmark. -/
def orbitRaisingR₀ : ℝ := 1

/-- Definitional unfolding of `orbitRaisingR₀`. -/
lemma orbitRaisingR₀_def : orbitRaisingR₀ = 1 := rfl

/-- Pointwise evaluation of `orbitRaisingR₀`. -/
@[simp, grind =]
lemma orbitRaisingR₀_apply : orbitRaisingR₀ = 1 := rfl

/-- Scaled initial radial velocity `u₀ = 0` for the orbit-raising benchmark. -/
def orbitRaisingU₀ : ℝ := 0

/-- Definitional unfolding of `orbitRaisingU₀`. -/
lemma orbitRaisingU₀_def : orbitRaisingU₀ = 0 := rfl

/-- Pointwise evaluation of `orbitRaisingU₀`. -/
@[simp, grind =]
lemma orbitRaisingU₀_apply : orbitRaisingU₀ = 0 := rfl

/-- Scaled initial transverse velocity `v₀ = 1` for the orbit-raising benchmark. -/
def orbitRaisingV₀ : ℝ := 1

/-- Definitional unfolding of `orbitRaisingV₀`. -/
lemma orbitRaisingV₀_def : orbitRaisingV₀ = 1 := rfl

/-- Pointwise evaluation of `orbitRaisingV₀`. -/
@[simp, grind =]
lemma orbitRaisingV₀_apply : orbitRaisingV₀ = 1 := rfl

/-- Scaled initial spacecraft mass `m₀ = 1` for the orbit-raising benchmark. -/
def orbitRaisingM₀ : ℝ := 1

/-- Definitional unfolding of `orbitRaisingM₀`. -/
lemma orbitRaisingM₀_def : orbitRaisingM₀ = 1 := rfl

/-- Pointwise evaluation of `orbitRaisingM₀`. -/
@[simp, grind =]
lemma orbitRaisingM₀_apply : orbitRaisingM₀ = 1 := rfl

/-- Scaled nominal thrust `T₀ = 0.1405` for the orbit-raising benchmark. -/
def orbitRaisingThrust₀ : ℝ := 0.1405

/-- Definitional unfolding of `orbitRaisingThrust₀`. -/
lemma orbitRaisingThrust₀_def : orbitRaisingThrust₀ = 0.1405 := rfl

/-- Pointwise evaluation of `orbitRaisingThrust₀`. -/
@[simp, grind =]
lemma orbitRaisingThrust₀_apply : orbitRaisingThrust₀ = 0.1405 := rfl

/-- Scaled total flight time `t_f = 3.32` for the orbit-raising benchmark. -/
def orbitRaisingTf : ℝ := 3.32

/-- Definitional unfolding of `orbitRaisingTf`. -/
lemma orbitRaisingTf_def : orbitRaisingTf = 3.32 := rfl

/-- Pointwise evaluation of `orbitRaisingTf`. -/
@[simp, grind =]
lemma orbitRaisingTf_apply : orbitRaisingTf = 3.32 := rfl

/-- Scaled constant mass-flow rate `\dot{m} = -0.0749` for the orbit-raising benchmark. -/
def orbitRaisingMDot : ℝ := -0.0749

/-- Definitional unfolding of `orbitRaisingMDot`. -/
lemma orbitRaisingMDot_def : orbitRaisingMDot = -0.0749 := rfl

/-- Pointwise evaluation of `orbitRaisingMDot`. -/
@[simp, grind =]
lemma orbitRaisingMDot_apply : orbitRaisingMDot = -0.0749 := rfl

/-- Fixed desensitization penalty weight `Q = 0.0004` for the orbit-raising benchmark. -/
def orbitRaisingQ : ℝ := 0.0004

/-- Definitional unfolding of `orbitRaisingQ`. -/
lemma orbitRaisingQ_def : orbitRaisingQ = 0.0004 := rfl

/-- Pointwise evaluation of `orbitRaisingQ`. -/
@[simp, grind =]
lemma orbitRaisingQ_apply : orbitRaisingQ = 0.0004 := rfl

/-- Representative partial-horizon desensitization cutoff `t_2 = 2.12` for the orbit-raising
benchmark. -/
def orbitRaisingT2 : ℝ := 2.12

/-- Definitional unfolding of `orbitRaisingT2`. -/
lemma orbitRaisingT2_def : orbitRaisingT2 = 2.12 := rfl

/-- Pointwise evaluation of `orbitRaisingT2`. -/
@[simp, grind =]
lemma orbitRaisingT2_apply : orbitRaisingT2 = 2.12 := rfl

/-- Exact perturbed thrust levels `0.1505` and `0.1305` around `T₀ = 0.1405` for the
orbit-raising dispersion study. -/
theorem orbitRaising_thrust_perturbations :
    orbitRaisingThrust₀ + 0.01 = 0.1505 ∧ orbitRaisingThrust₀ - 0.01 = 0.1305 := by
  rw [orbitRaisingThrust₀_apply]
  norm_num

/-- Across the entire scaled flight interval `[0, 3.32]`, the orbit-raising benchmark spacecraft
mass `m(t) = 1 - 0.0749 t` remains bounded below by `0.751332 > 0`. -/
theorem orbitRaising_benchmark_mass_pos :
    ∀ t ∈ Set.Icc (0 : ℝ) orbitRaisingTf,
      0.751332 ≤ orbitMass orbitRaisingM₀ orbitRaisingMDot 0 t ∧
        0 < orbitMass orbitRaisingM₀ orbitRaisingMDot 0 t := by
  intro t ht
  rw [orbitMass_apply, orbitRaisingM₀_apply, orbitRaisingMDot_apply]
  rw [orbitRaisingTf_apply] at ht
  refine ⟨by linarith [ht.2], by linarith [ht.2]⟩

/-- For any constant steering angle `\phi₀`, the closed-form thrust costate
`orbitRaisingThrustCostateConst 1 (-0.0749) 0 3.32 \phi₀` vanishes at `t_f = 3.32` and solves
the orbit-raising thrust costate ODE everywhere on `[0, 3.32]`. -/
theorem orbitRaising_benchmark_thrustCostate_witness (φ₀ : ℝ) :
    orbitRaisingThrustCostateConst orbitRaisingM₀ orbitRaisingMDot 0 orbitRaisingTf φ₀
        orbitRaisingTf = 0 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) orbitRaisingTf,
        HasDerivAt
          (orbitRaisingThrustCostateConst orbitRaisingM₀ orbitRaisingMDot 0 orbitRaisingTf φ₀)
          (orbitRaisingThrustCostateRhs orbitRaisingM₀ orbitRaisingMDot 0 φ₀ t) t := by
  have hm_pos : ∀ s ∈ Set.Icc (0 : ℝ) orbitRaisingTf,
      0 < orbitMass orbitRaisingM₀ orbitRaisingMDot 0 s :=
    fun s hs ↦ (orbitRaising_benchmark_mass_pos s hs).2
  have htf_mem : orbitRaisingTf ∈ Set.Icc (0 : ℝ) orbitRaisingTf :=
    ⟨by simp [orbitRaisingTf_apply]; norm_num, le_rfl⟩
  have hmtf_pos : 0 < orbitMass orbitRaisingM₀ orbitRaisingMDot 0 orbitRaisingTf :=
    hm_pos orbitRaisingTf htf_mem
  refine ⟨orbitRaisingThrustCostateConst_terminal hmtf_pos.ne', fun t ht ↦ ?_⟩
  exact hasDerivAt_orbitRaisingThrustCostateConst
    (by simp [orbitRaisingMDot_apply]; norm_num) (hm_pos t ht) hmtf_pos

/-- Joint Picard–Lindelöf local ODE existence and closed-form thrust costate witness from the
exact orbit-raising benchmark initial state `(r₀, u₀, v₀) = (1, 0, 1)` with `T = 0.1405`,
`m₀ = 1`, `\dot{m} = -0.0749`, and constant steering `\phi₀`. -/
theorem orbitRaising_benchmark_joint_witness (φ₀ : ℝ) :
    ∃ tf > (0 : ℝ), ∃ r u v : ℝ → ℝ,
      IsOrbitRaisingTrajectory 1 orbitRaisingThrust₀ orbitRaisingM₀ orbitRaisingMDot 0 tf
          orbitRaisingR₀ orbitRaisingV₀ r u v (fun _ ↦ φ₀) ∧
        u 0 = orbitRaisingU₀ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) tf,
          HasDerivAt (fun s ↦ orbitRaisingVec (r s) (u s) (v s))
            (orbitRaisingRhs 1 orbitRaisingThrust₀ orbitRaisingM₀ orbitRaisingMDot 0
              (orbitRaisingVec (r t) (u t) (v t)) φ₀ t) t) ∧
        orbitRaisingThrustCostateConst orbitRaisingM₀ orbitRaisingMDot 0 tf φ₀ tf = 0 ∧
        ∀ t ∈ Set.Icc (0 : ℝ) tf,
          HasDerivAt (orbitRaisingThrustCostateConst orbitRaisingM₀ orbitRaisingMDot 0 tf φ₀)
            (orbitRaisingThrustCostateRhs orbitRaisingM₀ orbitRaisingMDot 0 φ₀ t) t := by
  obtain ⟨tf, htf, r, u, v, htraj, hode⟩ :=
    exists_local_orbitRaising_solution (μ := 1) (T := orbitRaisingThrust₀)
      (m₀ := orbitRaisingM₀) (mDot := orbitRaisingMDot) (t₀ := 0)
      (r₀ := orbitRaisingR₀) (v₀ := orbitRaisingV₀) (φ₀ := φ₀)
      (by simp [orbitRaisingR₀_apply]) (by simp [orbitRaisingM₀_apply])
  obtain ⟨-, hm_pos, -, -, hu₀, -⟩ := isOrbitRaisingTrajectory_iff.mp htraj
  have hmtf_pos : 0 < orbitMass orbitRaisingM₀ orbitRaisingMDot 0 tf :=
    hm_pos tf ⟨htf.le, le_rfl⟩
  refine ⟨tf, htf, r, u, v, htraj, by simpa [orbitRaisingU₀_apply] using hu₀, hode,
    orbitRaisingThrustCostateConst_terminal hmtf_pos.ne', fun t ht ↦ ?_⟩
  exact hasDerivAt_orbitRaisingThrustCostateConst
    (by simp [orbitRaisingMDot_apply]; norm_num) (hm_pos t ht) hmtf_pos

/-- Exact final-radius improvements across all three thrust levels (`0.0024 > 0` at `T₀ = 0.1405`,
`0.0020 > 0` at `T₀ = 0.1505`, and `0.0023 > 0` at `T₀ = 0.1305`) for `t_2 = 2.12` over full-mission
desensitization (`t_2 = 3.32`), together with the exact radius dispersions (`0.0289` and `0.0275`
at `t_2 = 2.12`; `0.0293` and `0.0274` at `t_2 = 3.32`). -/
theorem orbitRaising_table_dispersion_and_radius_gain :
    (1.3158 - 1.3134 = (0.0024 : ℝ) ∧ 0 < (1.3158 : ℝ) - 1.3134) ∧
      (1.3447 - 1.3427 = (0.0020 : ℝ) ∧ 0 < (1.3447 : ℝ) - 1.3427) ∧
      (1.2883 - 1.2860 = (0.0023 : ℝ) ∧ 0 < (1.2883 : ℝ) - 1.2860) ∧
      |(1.3447 : ℝ) - 1.3158| = 0.0289 ∧
      |(1.2883 : ℝ) - 1.3158| = 0.0275 ∧
      |(1.3427 : ℝ) - 1.3134| = 0.0293 ∧
      |(1.2860 : ℝ) - 1.3134| = 0.0274 ∧
      0 < orbitRaisingQ ∧
      orbitRaisingT2 < orbitRaisingTf := by
  rw [orbitRaisingQ_apply, orbitRaisingT2_apply, orbitRaisingTf_apply]
  norm_num

end OrbitRaisingBenchmark

end Papers.arxiv_2409_03884
