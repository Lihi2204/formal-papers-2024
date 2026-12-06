module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sushil Chhetri, Krishna Kiran Vamsi Dasu, K
   N Kavya, Sharath B N, Uma Shankar S, Somashekar N, Vineet Kumar Chadda, "Optimal Intervention
   Strategies and Cost-effectiveness Analysis study of Tuberculosis with reference to TPT,
   Malnutrition and Diabetes Management", arXiv:2405.16500, https://arxiv.org/abs/2405.16500.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16500.Defs
public import Papers.arxiv_2405_16500.Model
public import PaperLib.Analysis.ODE.Caratheodory

import PaperLib.Optimization.Control.TrajectoryCompactness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Optimal Control Well-Posedness and Existence for the Tuberculosis Model

Formalization of Section 3.1 of Chhetri et al. (`arXiv:2405.16500v1`): admissible controlled
processes for `(3.1)`–`(3.5)`, forward invariance of the nonnegative orthant and feasible region,
finite-horizon box bounds, Carathéodory well-posedness, convexity and coercivity of the running
Lagrangian, and existence of optimal controls (Theorem 4).

## Main declarations

- **Admissible processes & Carathéodory well-posedness**: `IsAdmissibleTBProcess`,
  `tbControlledVF_inward`, `tbControlledVF_sum_le`, `tbControlDirLin`,
  `lipschitzWith_tbControlDirections`, `tbControlledVF_mem_nonnegOrthant`,
  `tbControlledVF_totalPop_le`, `tbControlledVF_mem_tbFeasibleRegion`,
  `existsUnique_tbControlledSolution`, `tbCostFunctional_nonneg`.
- **Fleming–Rishel conditions & existence of optimal controls**: `convexOn_tbLagrangian`,
  `tbLagrangian_coercive_lower_bound`, `exists_tbOptimalControl`,
  `exists_tbOptimalControl_feasibleRegion`.

## Source correspondence

- Section 3 (`(3.1)`–`(3.5)`, `U_c`, `(3.6)`–`(3.12)`): `IsAdmissibleTBProcess`,
  `existsUnique_tbControlledSolution`, `tbCostFunctional_nonneg`.
- Section 3.1 (Theorem 4 and proof conditions 1–3): `convexOn_tbLagrangian`,
  `tbLagrangian_coercive_lower_bound`, `exists_tbOptimalControl`,
  `exists_tbOptimalControl_feasibleRegion`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2405_16500

private lemma fin5_cases {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (i : Fin 5) : P i := by
  fin_cases i <;> assumption

private lemma fin9_cases {P : Fin 9 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (k : Fin 9) : P k := by
  fin_cases k <;> assumption

private lemma sum_fin9 (f : Fin 9 → ℝ) :
    (∑ k : Fin 9, f k) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  change f 0 + (f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8) = _
  ring

private noncomputable def sumFin5CLM : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
  ∑ i : Fin 5, EuclideanSpace.proj i

private lemma sumFin5CLM_apply (z : EuclideanSpace ℝ (Fin 5)) :
    sumFin5CLM z = ∑ i : Fin 5, z i := by
  simp [sumFin5CLM]

private lemma intervalIntegrable_of_integrableOn_Icc {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b c d : ℝ} (hg : IntegrableOn g (Icc a b))
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d) :
    IntervalIntegrable g volume c d :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr (hg.mono_set (Icc_subset_Icc hc.1 hd.2))

/-! ## §3.1 Admissible Controlled Processes, Vector Field Bounds, and Well-Posedness -/

section AdmissibleAndWellPosedness

/-- An **admissible controlled TB process** on `[0, T]` starting at `x₀`: measurable control `u`
taking values in `admissibleControlSet B` a.e. on `[0, T]`, continuous nonnegative trajectory `x`
with `x 0 = x₀`, and integral solution of `(3.1)`–`(3.5)` on `[0, T]`. -/
@[expose] def IsAdmissibleTBProcess (p : TBParams) (B : ControlBounds) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 5)) (x : ℝ → EuclideanSpace ℝ (Fin 5))
    (u : ℝ → Fin 9 → ℝ) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ admissibleControlSet B) ∧
    ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
    (∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 5)) ∧
    ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, tbControlledVF p (u s) (x s)

/-- Defining equality for `IsAdmissibleTBProcess`. -/
theorem isAdmissibleTBProcess_def (p : TBParams) (B : ControlBounds) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 5)) (x : ℝ → EuclideanSpace ℝ (Fin 5))
    (u : ℝ → Fin 9 → ℝ) :
    IsAdmissibleTBProcess p B T x₀ x u =
      (AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ admissibleControlSet B) ∧
        ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
        (∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 5)) ∧
        ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, tbControlledVF p (u s) (x s)) := rfl

/-- Unfolding equivalence for `IsAdmissibleTBProcess`. -/
@[grind =]
theorem isAdmissibleTBProcess_iff {p : TBParams} {B : ControlBounds} {T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 5)} {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    {u : ℝ → Fin 9 → ℝ} :
    IsAdmissibleTBProcess p B T x₀ x u ↔
      AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ admissibleControlSet B) ∧
        ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
        (∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 5)) ∧
        ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, tbControlledVF p (u s) (x s) :=
  Iff.rfl

/-- Continuous linear map corresponding to the `k`-th control direction `tbControlDirections k`. -/
@[expose] noncomputable def tbControlDirLin (k : Fin 9) :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  if k.val % 3 = 0 then
    ContinuousLinearMap.smulRight (-EuclideanSpace.proj 1) (EuclideanSpace.single 1 1)
  else if k.val % 3 = 1 then
    ContinuousLinearMap.smulRight (-EuclideanSpace.proj 2) (EuclideanSpace.single 2 1)
  else
    ContinuousLinearMap.smulRight (-EuclideanSpace.proj 3) (EuclideanSpace.single 3 1)

/-- Defining equality for `tbControlDirLin`. -/
theorem tbControlDirLin_def (k : Fin 9) :
    tbControlDirLin k =
      if k.val % 3 = 0 then
        ContinuousLinearMap.smulRight (-EuclideanSpace.proj 1) (EuclideanSpace.single 1 1)
      else if k.val % 3 = 1 then
        ContinuousLinearMap.smulRight (-EuclideanSpace.proj 2) (EuclideanSpace.single 2 1)
      else
        ContinuousLinearMap.smulRight (-EuclideanSpace.proj 3) (EuclideanSpace.single 3 1) := rfl

/-- `tbControlDirLin k` agrees pointwise with `tbControlDirections k`. -/
@[simp, grind =]
theorem tbControlDirLin_apply (k : Fin 9) (x : EuclideanSpace ℝ (Fin 5)) :
    tbControlDirLin k x = tbControlDirections k x := by
  rw [tbControlDirLin_def, tbControlDirections_def]
  split_ifs <;> simp

/-- Norm bound `‖tbControlDirections k x‖ ≤ ‖x‖` for every `k : Fin 9`. -/
theorem norm_tbControlDirections_le (k : Fin 9) (x : EuclideanSpace ℝ (Fin 5)) :
    ‖tbControlDirections k x‖ ≤ ‖x‖ := by
  have hsingle (j : Fin 5) : ‖-(x j) • EuclideanSpace.single j (1 : ℝ)‖ ≤ ‖x‖ := by
    have hns : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
      rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
        EuclideanSpace.real_norm_sq_eq]
      simp
    rw [norm_smul, Real.norm_eq_abs, abs_neg, hns, mul_one]
    have hi := PiLp.norm_apply_le x j
    rwa [Real.norm_eq_abs] at hi
  rw [tbControlDirections_def]
  split_ifs
  · exact hsingle 1
  · exact hsingle 2
  · exact hsingle 3

/-- Operator-norm bound `‖tbControlDirLin k‖ ≤ 1`. -/
theorem norm_tbControlDirLin_le_one (k : Fin 9) : ‖tbControlDirLin k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [tbControlDirLin_apply, one_mul]
  exact norm_tbControlDirections_le k x

/-- Each control direction `tbControlDirections k` is globally `1`-Lipschitz. -/
theorem lipschitzWith_tbControlDirections (k : Fin 9) :
    LipschitzWith 1 (tbControlDirections k) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul,
    ← tbControlDirLin_apply k x, ← tbControlDirLin_apply k y, ← map_sub]
  have hle := ((tbControlDirLin k).le_opNorm (x - y)).trans
    (mul_le_mul_of_nonneg_right (norm_tbControlDirLin_le_one k) (norm_nonneg (x - y)))
  rwa [one_mul] at hle

/-- On `closedBall 0 M` (`0 ≤ M`), `‖tbControlDirections k x‖ ≤ M`. -/
theorem norm_tbControlDirections_le_of_mem_closedBall (k : Fin 9) {M : ℝ}
    {x : EuclideanSpace ℝ (Fin 5)} (hx : x ∈ closedBall 0 M) :
    ‖tbControlDirections k x‖ ≤ M :=
  (norm_tbControlDirections_le k x).trans (by simpa only [mem_closedBall_zero_iff] using hx)

/-- `tbControlDirections k` is continuous on `EuclideanSpace ℝ (Fin 5)`. -/
theorem continuous_tbControlDirections (k : Fin 9) : Continuous (tbControlDirections k) :=
  (lipschitzWith_tbControlDirections k).continuous

/-- On the boundary planes of `ODE.nonnegOrthant (Fin 5)`, `tbControlledVF p u` points inward
whenever `p.Nonneg`, for any control vector `u : Fin 9 → ℝ`. -/
theorem tbControlledVF_inward {p : TBParams} (hp : p.Nonneg) (u : Fin 9 → ℝ)
    {y : EuclideanSpace ℝ (Fin 5)} (hy : y ∈ ODE.nonnegOrthant (Fin 5))
    (i : Fin 5) (hyi : y i = 0) : 0 ≤ tbControlledVF p u y i := by
  have heq : tbControlledVF p u y i = tbDriftVF p y i := by
    induction i using fin5_cases
    · rw [tbControlledVF_apply_0, tbDriftVF_apply_0]
    · rw [tbControlledVF_apply_1, tbDriftVF_apply_1]; simp [hyi]
    · rw [tbControlledVF_apply_2, tbDriftVF_apply_2]; simp [hyi]
    · rw [tbControlledVF_apply_3, tbDriftVF_apply_3]; simp [hyi]
    · rw [tbControlledVF_apply_4, tbDriftVF_apply_4]
  rw [heq]
  exact tbDriftVF_inward hp hy i hyi

/-- Sum of controlled compartment rates is bounded above by the drift sum and by `p.b - p.omega * N`
(and by `p.b` when `p.Nonneg`) for nonnegative states and nonnegative controls. -/
theorem tbControlledVF_sum_le {p : TBParams} (hp : p.Nonneg) {u : Fin 9 → ℝ}
    (hu : ∀ k, 0 ≤ u k) {x : EuclideanSpace ℝ (Fin 5)} (hx : x ∈ ODE.nonnegOrthant (Fin 5)) :
    ∑ i, tbControlledVF p u x i ≤ ∑ i, tbDriftVF p x i ∧
      ∑ i, tbControlledVF p u x i ≤ p.b - p.omega * ∑ i, x i ∧
      ∑ i, tbControlledVF p u x i ≤ p.b := by
  rw [ODE.mem_nonnegOrthant_iff] at hx
  have hsum_ctrl : ∑ i, tbControlledVF p u x i = ∑ i, tbDriftVF p x i -
      ((u 0 + u 3 + u 6) * x 1 + (u 1 + u 4 + u 7) * x 2 + (u 2 + u 5 + u 8) * x 3) := by
    simp only [Fin.sum_univ_five, tbControlledVF_apply_0, tbControlledVF_apply_1,
      tbControlledVF_apply_2, tbControlledVF_apply_3, tbControlledVF_apply_4,
      tbDriftVF_apply_0, tbDriftVF_apply_1, tbDriftVF_apply_2, tbDriftVF_apply_3,
      tbDriftVF_apply_4]
    ring
  have hcorr : 0 ≤ (u 0 + u 3 + u 6) * x 1 + (u 1 + u 4 + u 7) * x 2 +
      (u 2 + u 5 + u 8) * x 3 := by
    have h0 := hu 0; have h1 := hu 1; have h2 := hu 2; have h3 := hu 3; have h4 := hu 4
    have h5 := hu 5; have h6 := hu 6; have h7 := hu 7; have h8 := hu 8
    have hx1 := hx 1; have hx2 := hx 2; have hx3 := hx 3
    positivity
  have hle_drift : ∑ i, tbControlledVF p u x i ≤ ∑ i, tbDriftVF p x i := by linarith
  have hle_omega : ∑ i, tbControlledVF p u x i ≤ p.b - p.omega * ∑ i, x i :=
    hle_drift.trans (tbDriftVF_sum_le (ODE.mem_nonnegOrthant_iff.mpr hx))
  have hωx : 0 ≤ p.omega * ∑ i, x i :=
    mul_nonneg hp.omega_nonneg (Finset.sum_nonneg fun i _ ↦ hx i)
  exact ⟨hle_drift, hle_omega, by linarith⟩

/-- Explicit uniform Lipschitz constant for `tbControlledVF p v` over `v ∈ admissibleControlSet B`
on any box bounded in coordinate norm by `M`. -/
@[expose] def tbControlledLipConst (p : TBParams) (B : ControlBounds) (M : ℝ) : ℝ :=
  4 * tbBoxLipConst p (3 * M) + ∑ k : Fin 9, B.umax k

/-- Defining equality for `tbControlledLipConst`. -/
theorem tbControlledLipConst_def (p : TBParams) (B : ControlBounds) (M : ℝ) :
    tbControlledLipConst p B M = 4 * tbBoxLipConst p (3 * M) + ∑ k : Fin 9, B.umax k := rfl

/-- Nonnegativity of `tbControlledLipConst p B M` when `0 ≤ M`. -/
theorem tbControlledLipConst_nonneg (p : TBParams) (B : ControlBounds) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ tbControlledLipConst p B M := by
  rw [tbControlledLipConst_def]
  exact add_nonneg (mul_nonneg (by norm_num) (tbBoxLipConst_nonneg p (by positivity)))
    (Finset.sum_nonneg fun k _ ↦ B.nonneg k)

/-- For every `v ∈ admissibleControlSet B`, `tbControlledVF p v` is uniformly Lipschitz on
`ODE.boxCube (Fin 5) l u` (when `|l|, |u| ≤ M`) with constant `tbControlledLipConst p B M`. -/
theorem lipschitzOnWith_tbControlledVF_boxCube (p : TBParams) (B : ControlBounds)
    {l u M : ℝ} (hlM : |l| ≤ M) (huM : |u| ≤ M) {v : Fin 9 → ℝ}
    (hv : v ∈ admissibleControlSet B) :
    LipschitzOnWith (tbControlledLipConst p B M).toNNReal (tbControlledVF p v)
      (ODE.boxCube (Fin 5) l u) := by
  have hM : 0 ≤ M := (abs_nonneg l).trans hlM
  have hK_nn : 0 ≤ tbControlledLipConst p B M := tbControlledLipConst_nonneg p B hM
  have hdrift := lipschitzOnWith_tbDriftVF_boxCube p hlM huM
  have hdrift_nn : 0 ≤ 4 * tbBoxLipConst p (3 * M) :=
    mul_nonneg (by norm_num) (tbBoxLipConst_nonneg p (by positivity))
  rw [mem_admissibleControlSet_iff] at hv
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK_nn, tbControlledVF_def, tbControlledVF_def]
  have h1 : ‖tbDriftVF p x - tbDriftVF p y‖ ≤ (4 * tbBoxLipConst p (3 * M)) * ‖x - y‖ := by
    simpa only [dist_eq_norm, Real.coe_toNNReal _ hdrift_nn] using hdrift.dist_le_mul x hx y hy
  have h2 : ‖∑ k : Fin 9, v k • tbControlDirections k x -
      ∑ k : Fin 9, v k • tbControlDirections k y‖ ≤ (∑ k : Fin 9, B.umax k) * ‖x - y‖ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hv k).1]
    have hdir := (lipschitzWith_tbControlDirections k).norm_sub_le x y
    simp only [NNReal.coe_one, one_mul] at hdir
    exact mul_le_mul (hv k).2 hdir (norm_nonneg _) (B.nonneg k)
  calc ‖(tbDriftVF p x + ∑ k : Fin 9, v k • tbControlDirections k x) -
        (tbDriftVF p y + ∑ k : Fin 9, v k • tbControlDirections k y)‖
    _ = ‖(tbDriftVF p x - tbDriftVF p y) +
          (∑ k : Fin 9, v k • tbControlDirections k x -
            ∑ k : Fin 9, v k • tbControlDirections k y)‖ := by abel_nf
    _ ≤ ‖tbDriftVF p x - tbDriftVF p y‖ +
          ‖∑ k : Fin 9, v k • tbControlDirections k x -
            ∑ k : Fin 9, v k • tbControlDirections k y‖ := norm_add_le _ _
    _ ≤ (4 * tbBoxLipConst p (3 * M) + ∑ k : Fin 9, B.umax k) * ‖x - y‖ := by linarith
    _ = tbControlledLipConst p B M * ‖x - y‖ := by rw [tbControlledLipConst_def]

/-- Clamping an a.e. admissible measurable control `u` pointwise onto `admissibleControlSet B`. -/
@[expose] noncomputable def clampTBControl (B : ControlBounds) (u : ℝ → Fin 9 → ℝ) :
    ℝ → Fin 9 → ℝ :=
  fun t k ↦ (Set.projIcc 0 (B.umax k) (B.nonneg k) (u t k) : ℝ)

private lemma clampTBControl_mem (B : ControlBounds) (u : ℝ → Fin 9 → ℝ) (t : ℝ) :
    clampTBControl B u t ∈ admissibleControlSet B := by
  rw [mem_admissibleControlSet_iff]
  exact fun k ↦ (Set.projIcc 0 (B.umax k) (B.nonneg k) (u t k)).property

private lemma clampTBControl_aestronglyMeasurable {B : ControlBounds} {T : ℝ}
    {u : ℝ → Fin 9 → ℝ} (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    AEStronglyMeasurable (clampTBControl B u) (volume.restrict (Icc 0 T)) := by
  have hcont : Continuous (fun (v : Fin 9 → ℝ) (k : Fin 9) ↦
      (Set.projIcc 0 (B.umax k) (B.nonneg k) (v k) : ℝ)) :=
    continuous_pi fun k ↦ continuous_subtype_val.comp
      ((LipschitzWith.projIcc (B.nonneg k)).continuous.comp (continuous_apply k))
  exact hcont.comp_aestronglyMeasurable hu

private lemma clampTBControl_ae_eq {B : ControlBounds} {T : ℝ} {u : ℝ → Fin 9 → ℝ}
    (hu_mem : ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ admissibleControlSet B) :
    clampTBControl B u =ᵐ[volume.restrict (Icc 0 T)] u := by
  filter_upwards [hu_mem] with t ht
  ext k
  rw [clampTBControl, Set.projIcc_of_mem (B.nonneg k) ((mem_admissibleControlSet_iff.mp ht) k)]

private lemma norm_tbControlledVF_le {p : TBParams} {B : ControlBounds} {M₀ R : ℝ}
    (hM₀ : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 5)) R, ‖tbDriftVF p x‖ ≤ M₀)
    {u : Fin 9 → ℝ} (hu : u ∈ admissibleControlSet B)
    {y : EuclideanSpace ℝ (Fin 5)} (hy : ‖y‖ ≤ R) :
    ‖tbControlledVF p u y‖ ≤ max M₀ 0 + (∑ k : Fin 9, B.umax k) * R := by
  rw [mem_admissibleControlSet_iff] at hu
  have hy_ball : y ∈ closedBall 0 R := by rw [mem_closedBall_zero_iff]; exact hy
  have hsum : ‖∑ k : Fin 9, u k • tbControlDirections k y‖ ≤ (∑ k : Fin 9, B.umax k) * R := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hu k).1]
    exact mul_le_mul (hu k).2 (norm_tbControlDirections_le_of_mem_closedBall k hy_ball)
      (norm_nonneg _) (B.nonneg k)
  rw [tbControlledVF_def]
  exact (norm_add_le _ _).trans (add_le_add ((hM₀ _ hy_ball).trans (le_max_left _ _)) hsum)

private lemma integrableOn_tbControlledVF_comp {p : TBParams} {B : ControlBounds} {T : ℝ}
    {u : ℝ → Fin 9 → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ admissibleControlSet B)
    (hy_cont : ContinuousOn y (Icc 0 T)) :
    IntegrableOn (fun t ↦ tbControlledVF p (u t) (y t)) (Icc 0 T) := by
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  set R : ℝ := max R₀ 0
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 5)) R).exists_bound_of_continuousOn
      (fun x _ ↦ (tbDriftVF_hasFDerivAt p x).continuousAt.continuousWithinAt)
  have hdrift_cont : ContinuousOn (fun t ↦ tbDriftVF p (y t)) (Icc 0 T) :=
    Continuous.comp_continuousOn (continuous_iff_continuousAt.mpr fun x ↦
      (tbDriftVF_hasFDerivAt p x).continuousAt) hy_cont
  have hmeas : AEStronglyMeasurable (fun t ↦ tbControlledVF p (u t) (y t))
      (volume.restrict (Icc 0 T)) := by
    simp_rw [tbControlledVF_def]
    refine (hdrift_cont.aestronglyMeasurable measurableSet_Icc).add
      (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        ((continuous_apply k).comp_aestronglyMeasurable hu_meas).smul
          (((continuous_tbControlDirections k).comp_continuousOn hy_cont).aestronglyMeasurable
            measurableSet_Icc))
  refine (integrableOn_const (hs := measure_Icc_lt_top.ne)
    (C := max M₀ 0 + (∑ k : Fin 9, B.umax k) * R)).mono' hmeas ?_
  filter_upwards [hu_mem, ae_restrict_mem measurableSet_Icc] with t htu ht
  exact norm_tbControlledVF_le hM₀ htu ((hR₀ t ht).trans (le_max_left R₀ 0))

/-- **Orthant invariance via negative-part energy**: any continuous integral solution of
`x'(t) = tbControlledVF p (u t) (clampCube hM (x t))` (or unclamped `tbControlledVF p (u t) (x t)`)
starting in `ODE.nonnegOrthant (Fin 5)` stays in `ODE.nonnegOrthant (Fin 5)` on `[0, T]`. -/
private theorem tbControlled_mem_nonnegOrthant_aux {p : TBParams} (hp : p.Nonneg)
    {B : ControlBounds} {T : ℝ} (hT : 0 ≤ T) {u : ℝ → Fin 9 → ℝ}
    (hu_mem : ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ admissibleControlSet B)
    {φ : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5)}
    (hφ_lip : ∃ K : ℝ≥0, LipschitzWith K φ)
    (hφ_nn : ∀ y ∈ ODE.nonnegOrthant (Fin 5),
      φ y ∈ ODE.nonnegOrthant (Fin 5) ∧ ∀ i, y i = 0 → φ y i = 0)
    {x : ℝ → EuclideanSpace ℝ (Fin 5)} (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_0 : x 0 ∈ ODE.nonnegOrthant (Fin 5))
    (hx_int : IntegrableOn (fun s ↦ tbControlledVF p (u s) (φ (x s))) (Icc 0 T))
    (hx_eq : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, tbControlledVF p (u s) (φ (x s))) :
    ∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 5) := by
  obtain ⟨K_φ, hK_φ⟩ := hφ_lip
  have hx_ac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT hx_int).mpr hx_eq
  let E : ℝ → ℝ := fun t ↦ ∑ i : Fin 5, (min (x t i) 0) ^ 2
  have hE_ac : AbsolutelyContinuousOnInterval E 0 T := by
    have hmin_lip : LipschitzWith 1 (fun s : ℝ ↦ min s 0) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        simp only [Real.dist_eq, NNReal.coe_one, one_mul]
        rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
        · simp [min_eq_left ha, min_eq_left hb]
        · rw [min_eq_left ha, min_eq_right hb, sub_zero, abs_of_nonpos ha,
            abs_of_nonpos (by linarith)]; linarith
        · rw [min_eq_right ha, min_eq_left hb, zero_sub, abs_neg,
            abs_of_nonpos hb, abs_of_nonneg (by linarith)]; linarith
        · simp [min_eq_right ha, min_eq_right hb]
    have hterm (i : Fin 5) :
        AbsolutelyContinuousOnInterval (fun t ↦ (min (x t i) 0) ^ 2) 0 T := by
      have hi : AbsolutelyContinuousOnInterval (fun t ↦ min (x t i) 0) 0 T :=
        hmin_lip.comp_absolutelyContinuousOnInterval
          ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ
            ).lipschitzWith.comp_absolutelyContinuousOnInterval hx_ac.1)
      have hmul : AbsolutelyContinuousOnInterval (fun t ↦ min (x t i) 0 * min (x t i) 0) 0 T :=
        hi.mul hi
      simpa only [sq] using hmul
    have h0123 := (((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)
    convert h0123.add (hterm 4) using 1
    ext t; simp [E, Fin.sum_univ_five]
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  set R : ℝ := max R₀ 0
  set M : ℝ := ‖φ 0‖ + (K_φ : ℝ) * R
  have hM : 0 ≤ M := by positivity
  have hφ_box_of_norm : ∀ z : EuclideanSpace ℝ (Fin 5), ‖z‖ ≤ R →
      φ z ∈ ODE.boxCube (Fin 5) (-M) M := fun z hz i ↦ by
    have hnorm : ‖φ z‖ ≤ M := by
      calc ‖φ z‖ ≤ ‖φ z - φ 0‖ + ‖φ 0‖ := norm_le_norm_sub_add (φ z) (φ 0)
        _ ≤ (K_φ : ℝ) * ‖z‖ + ‖φ 0‖ := by
            gcongr; simpa only [dist_eq_norm, sub_zero] using hK_φ.dist_le_mul z 0
        _ ≤ M := (add_le_add (mul_le_mul_of_nonneg_left hz K_φ.2) le_rfl).trans_eq (add_comm _ _)
    have hi := PiLp.norm_apply_le (φ z) i; rw [Real.norm_eq_abs] at hi
    exact abs_le.mp (hi.trans hnorm)
  set L : ℝ := ((tbControlledLipConst p B M).toNNReal : ℝ)
  have hL_nn : 0 ≤ L := NNReal.coe_nonneg _
  have hd_min : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := fun r ↦ by
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · rw [min_eq_left hr.le]
      exact ((hasDerivAt_pow 2 r).congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.mono (Iio_mem_nhds hr) fun s hs ↦ by simp [min_eq_left hs.le])
    · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
      refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_
        ((continuous_abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans
          (by rw [abs_zero]))
      filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
        Real.norm_eq_abs]
      have hm : |min h 0| ≤ |h| := by
        rcases le_total h 0 with h0 | h0
        · rw [min_eq_left h0]
        · rw [min_eq_right h0, abs_zero]; exact abs_nonneg h
      calc |h|⁻¹ * (|min h 0| * |min h 0|)
        _ ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
            (mul_le_mul hm hm (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
        _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
    · rw [min_eq_right hr.le, mul_zero]
      exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds hr) fun s hs ↦ by simp [min_eq_right hs.le])
  have hE_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), deriv E t ≤ (2 * (L * (K_φ : ℝ))) * E t := by
    filter_upwards [hx_ac.2, hu_mem, ae_restrict_mem measurableSet_Icc] with t hxt htu ht
    have hEd : HasDerivAt E (2 * ∑ i : Fin 5, min (x t i) 0 *
        tbControlledVF p (u t) (φ (x t)) i) t := by
      have hs : HasDerivAt E (∑ i : Fin 5, 2 * min (x t i) 0 *
          tbControlledVF p (u t) (φ (x t)) i) t :=
        HasDerivAt.fun_sum fun i _ ↦ by
          have hc := (hd_min (x t i)).comp t
            ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ
              ).hasFDerivAt.comp_hasDerivAt t hxt)
          exact hc
      simpa only [Finset.mul_sum, mul_assoc] using hs
    rw [hEd.deriv]
    let yPos : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 (fun i ↦ max (x t i) 0)
    have hdiff_apply (i : Fin 5) : (x t - yPos) i = min (x t i) 0 := by
      change x t i - max (x t i) 0 = min (x t i) 0
      rcases le_total (x t i) 0 with hle | hge
      · rw [max_eq_right hle, min_eq_left hle, sub_zero]
      · rw [max_eq_left hge, min_eq_right hge, sub_self]
    have hnorm_sq : ‖x t - yPos‖ ^ 2 = E t := by
      rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hdiff_apply]
    have hnorm_xt : ‖x t‖ ≤ R := (hR₀ t ht).trans (le_max_left R₀ 0)
    have hnorm_yPos : ‖yPos‖ ≤ R := by
      have hsq : ‖yPos‖ ≤ ‖x t‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_le_sum fun i _ ↦ sq_le_sq.mpr ?_
        change |max (x t i) 0| ≤ |x t i|
        rcases le_total (x t i) 0 with hle | hge
        · rw [max_eq_right hle, abs_zero]; exact abs_nonneg _
        · rw [max_eq_left hge]
      exact hsq.trans hnorm_xt
    have hφy := hφ_nn yPos (fun i ↦ le_max_right _ _)
    let diff_vf : EuclideanSpace ℝ (Fin 5) :=
      tbControlledVF p (u t) (φ (x t)) - tbControlledVF p (u t) (φ yPos)
    have hsum_le : ∑ i : Fin 5, min (x t i) 0 * tbControlledVF p (u t) (φ (x t)) i ≤
        inner ℝ (x t - yPos) diff_vf := by
      calc ∑ i : Fin 5, min (x t i) 0 * tbControlledVF p (u t) (φ (x t)) i
        _ ≤ ∑ i : Fin 5, min (x t i) 0 * diff_vf i :=
            Finset.sum_le_sum fun i _ ↦ by
              have hterm : min (x t i) 0 * tbControlledVF p (u t) (φ yPos) i ≤ 0 := by
                rcases lt_or_ge (x t i) 0 with hlt | hge
                · exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _)
                    (tbControlledVF_inward hp (u t) hφy.1 i (hφy.2 i (max_eq_right hlt.le)))
                · rw [min_eq_right hge, zero_mul]
              change min (x t i) 0 * tbControlledVF p (u t) (φ (x t)) i ≤
                min (x t i) 0 * (tbControlledVF p (u t) (φ (x t)) i -
                  tbControlledVF p (u t) (φ yPos) i)
              linarith
        _ = inner ℝ (x t - yPos) diff_vf := by
            rw [PiLp.inner_apply]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [RCLike.inner_apply, conj_trivial, hdiff_apply i, mul_comm]
    have hlip_box := lipschitzOnWith_tbControlledVF_boxCube p B (l := -M) (u := M) (M := M)
      (by rw [abs_neg, abs_of_nonneg hM]) (by rw [abs_of_nonneg hM]) htu
    have hvf_sub : ‖diff_vf‖ ≤ L * ‖φ (x t) - φ yPos‖ := by
      simpa only [dist_eq_norm, L, diff_vf] using
        hlip_box.dist_le_mul _ (hφ_box_of_norm _ hnorm_xt) _ (hφ_box_of_norm _ hnorm_yPos)
    have hcs : inner ℝ (x t - yPos) diff_vf ≤ L * (K_φ : ℝ) * E t := by
      calc inner ℝ (x t - yPos) diff_vf
        _ ≤ ‖x t - yPos‖ * ‖diff_vf‖ := real_inner_le_norm _ _
        _ ≤ ‖x t - yPos‖ * (L * ((K_φ : ℝ) * ‖x t - yPos‖)) := by
            gcongr
            exact hvf_sub.trans (mul_le_mul_of_nonneg_left (by
              simpa only [dist_eq_norm] using hK_φ.dist_le_mul (x t) yPos) hL_nn)
        _ = L * (K_φ : ℝ) * E t := by rw [← hnorm_sq]; ring
    linarith
  have hE_0 : E 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [min_eq_right (hx_0 i), zero_pow two_ne_zero]
  have hE_int : ∀ t ∈ Icc 0 T, E t ≤ 0 + ∫ s in (0 : ℝ)..t, (2 * (L * (K_φ : ℝ))) * E s := by
    intro t ht
    have hE_t := hE_ac.mono
      (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
    have hle_int : (∫ s in (0 : ℝ)..t, deriv E s) ≤
        ∫ s in (0 : ℝ)..t, (2 * (L * (K_φ : ℝ))) * E s :=
      intervalIntegral.integral_mono_ae_restrict ht.1 hE_t.intervalIntegrable_deriv
        ((uIcc_of_le ht.1 ▸ (ContinuousOn.mul continuousOn_const hE_t.continuousOn')
          ).intervalIntegrable_of_Icc ht.1)
        (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hE_ae)
    linarith [hE_t.integral_deriv_eq_sub]
  have hE_gr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    (u := E) (k := fun _ ↦ 2 * (L * (K_φ : ℝ))) (C := 0)
    (uIcc_of_le hT ▸ hE_ac.continuousOn') (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ by positivity) hE_int
  intro t ht i
  have hle0 : E t ≤ 0 := by simpa only [zero_mul] using hE_gr t ht
  have hsq0 : (min (x t i) 0) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp
      (le_antisymm hle0 (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)) i (Finset.mem_univ i)
  exact min_eq_right_iff.mp (sq_eq_zero_iff.mp hsq0)

/-- **Orthant invariance for any continuous controlled integral solution on `[0, T]`**:
if `p.Nonneg`, `0 ≤ T`, `x 0 ∈ ODE.nonnegOrthant (Fin 5)`, `u` is measurable and takes values
in `admissibleControlSet B` a.e., and `x` is continuous and solves the integral equation
`(3.1)`–`(3.5)` on `[0, T]`, then `x t ∈ ODE.nonnegOrthant (Fin 5)` for all `t ∈ [0, T]`. -/
theorem tbControlledVF_mem_nonnegOrthant {p : TBParams} (hp : p.Nonneg) {B : ControlBounds}
    {T : ℝ} (hT : 0 ≤ T) {u : ℝ → Fin 9 → ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ admissibleControlSet B)
    {x : ℝ → EuclideanSpace ℝ (Fin 5)} (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_0 : x 0 ∈ ODE.nonnegOrthant (Fin 5))
    (hx_eq : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, tbControlledVF p (u s) (x s)) :
    ∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 5) :=
  tbControlled_mem_nonnegOrthant_aux hp hT hu_mem (φ := id) ⟨1, LipschitzWith.id⟩
    (fun _ hy ↦ ⟨hy, fun _ h ↦ h⟩) hx_cont hx_0
    (integrableOn_tbControlledVF_comp (p := p) hu_meas hu_mem hx_cont) hx_eq

/-- **Finite-horizon total-population and box bound** for any continuous controlled solution on
`[0, T]`: `∑ i, x t i ≤ ∑ i, x 0 i + p.b * t ≤ ∑ i, x 0 i + p.b * T`, hence
`x t ∈ ODE.boxCube (Fin 5) 0 (∑ i, x 0 i + p.b * T)`. -/
theorem tbControlledVF_totalPop_le {p : TBParams} (hp : p.Nonneg) {B : ControlBounds}
    {T : ℝ} (hT : 0 ≤ T) {u : ℝ → Fin 9 → ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ admissibleControlSet B)
    {x : ℝ → EuclideanSpace ℝ (Fin 5)} (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_0 : x 0 ∈ ODE.nonnegOrthant (Fin 5))
    (hx_eq : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, tbControlledVF p (u s) (x s)) :
    ∀ t ∈ Icc 0 T,
      ∑ i, x t i ≤ ∑ i, x 0 i + p.b * T ∧
        x t ∈ ODE.boxCube (Fin 5) 0 (∑ i, x 0 i + p.b * T) := by
  have hx_nn := tbControlledVF_mem_nonnegOrthant hp hT hu_meas hu_mem hx_cont hx_0 hx_eq
  have hx_int := integrableOn_tbControlledVF_comp (p := p) hu_meas hu_mem hx_cont
  intro t ht
  have hint_t : IntervalIntegrable (fun s ↦ tbControlledVF p (u s) (x s)) volume 0 t :=
    intervalIntegrable_of_integrableOn_Icc hx_int (left_mem_Icc.mpr hT) ht ht.1
  have hSt : ∑ i, x t i =
      (∑ i, x 0 i) + ∫ s in (0 : ℝ)..t, ∑ i, tbControlledVF p (u s) (x s) i := by
    have h1 := congrArg sumFin5CLM (hx_eq t ht)
    rw [map_add, ← sumFin5CLM.intervalIntegral_comp_comm hint_t] at h1
    simpa only [sumFin5CLM_apply] using h1
  have hle_b :
      (∫ s in (0 : ℝ)..t, ∑ i, tbControlledVF p (u s) (x s) i) ≤ ∫ _s in (0 : ℝ)..t, p.b := by
    refine intervalIntegral.integral_mono_ae_restrict ht.1
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (sumFin5CLM.integrable_comp (hx_int.mono_set (Icc_subset_Icc_right ht.2))))
      intervalIntegrable_const ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hu_mem,
      ae_restrict_mem measurableSet_Icc] with s hsu hs
    have hsb : s ∈ Icc 0 T := Icc_subset_Icc_right ht.2 hs
    rw [mem_admissibleControlSet_iff] at hsu
    exact (tbControlledVF_sum_le hp (fun k ↦ (hsu k).1) (hx_nn s hsb)).2.2
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle_b
  have hpop : ∑ i, x t i ≤ ∑ i, x 0 i + p.b * T :=
    calc ∑ i, x t i = ∑ i, x 0 i + ∫ s in (0 : ℝ)..t, ∑ i, tbControlledVF p (u s) (x s) i := hSt
      _ ≤ ∑ i, x 0 i + t * p.b := by linarith
      _ ≤ ∑ i, x 0 i + T * p.b := by nlinarith [hp.b_nonneg, ht.2]
      _ = ∑ i, x 0 i + p.b * T := by ring
  refine ⟨hpop, fun i ↦ ⟨hx_nn t ht i, ?_⟩⟩
  exact (Finset.single_le_sum (fun j _ ↦ hx_nn t ht j) (Finset.mem_univ i)).trans hpop

/-- **Feasible region invariance for controlled solutions**: when `p.Nonneg`, `0 < p.omega`, and
`x 0 ∈ tbFeasibleRegion p`, any continuous controlled integral solution on `[0, T]` remains in
`tbFeasibleRegion p` throughout `[0, T]`. -/
theorem tbControlledVF_mem_tbFeasibleRegion {p : TBParams} (hp : p.Nonneg) (hω : 0 < p.omega)
    {B : ControlBounds} {T : ℝ} (hT : 0 ≤ T) {u : ℝ → Fin 9 → ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ admissibleControlSet B)
    {x : ℝ → EuclideanSpace ℝ (Fin 5)} (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_0 : x 0 ∈ tbFeasibleRegion p)
    (hx_eq : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, tbControlledVF p (u s) (x s)) :
    ∀ t ∈ Icc 0 T, x t ∈ tbFeasibleRegion p := by
  have hx_nn := tbControlledVF_mem_nonnegOrthant hp hT hu_meas hu_mem hx_cont
    (tbFeasibleRegion_subset_nonnegOrthant p hx_0) hx_eq
  have hx_int := integrableOn_tbControlledVF_comp (p := p) hu_meas hu_mem hx_cont
  have hx_ac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT hx_int).mpr hx_eq
  let f : ℝ → ℝ := fun s ↦ (∑ i : Fin 5, x s i) - p.b / p.omega
  have hf_ac : AbsolutelyContinuousOnInterval f 0 T :=
    (sumFin5CLM.lipschitzWith.comp_absolutelyContinuousOnInterval hx_ac.1).sub
      (LipschitzWith.const (p.b / p.omega)).lipschitzOnWith.absolutelyContinuousOnInterval
  let Φ : ℝ → ℝ := fun s ↦ f s * Real.exp (p.omega * s)
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 T :=
    hf_ac.mul ((LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).comp_of_contDiffAt
      (φ := fun s : ℝ ↦ Real.exp (p.omega * s)) fun _ _ ↦
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt)
  have hΦ_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 T), deriv Φ s ≤ 0 := by
    filter_upwards [hx_ac.2, hu_mem, ae_restrict_mem measurableSet_Icc] with s hxs hsu hs
    have hfs : HasDerivAt f (∑ i : Fin 5, tbControlledVF p (u s) (x s) i) s := by
      have hsum_d := sumFin5CLM.hasFDerivAt.comp_hasDerivAt s hxs
      change HasDerivAt (fun r ↦ ∑ i : Fin 5, x r i) _ s at hsum_d
      simpa only [sumFin5CLM_apply] using hsum_d.sub_const (p.b / p.omega)
    have hexp_d : HasDerivAt (fun r ↦ Real.exp (p.omega * r))
        (p.omega * Real.exp (p.omega * s)) s := by
      simpa only [mul_one, mul_comm (Real.exp (p.omega * s))] using
        ((hasDerivAt_id' s).const_mul p.omega).exp
    have hΦd : HasDerivAt Φ
        ((∑ i : Fin 5, tbControlledVF p (u s) (x s) i + p.omega * f s) *
          Real.exp (p.omega * s)) s := (hfs.mul hexp_d).congr_deriv (by ring)
    rw [hΦd.deriv, mem_admissibleControlSet_iff] at *
    have hle := (tbControlledVF_sum_le hp (fun k ↦ (hsu k).1) (hx_nn s hs)).2.1
    have hid : p.b - p.omega * ∑ i, x s i = -(p.omega * f s) := by
      dsimp only [f]; field_simp [hω.ne']; ring
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg _)
  intro t ht
  rw [mem_tbFeasibleRegion_iff]
  refine ⟨ODE.mem_nonnegOrthant_iff.mp (hx_nn t ht), ?_⟩
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
  have hΦ_t := hΦ_ac.mono hsub
  have hint_le : Φ t - Φ 0 ≤ 0 := by
    have h0 : (∫ _s in (0 : ℝ)..t, (0 : ℝ)) = 0 := intervalIntegral.integral_zero
    have hm : (∫ s in (0 : ℝ)..t, deriv Φ s) ≤ ∫ _s in (0 : ℝ)..t, (0 : ℝ) :=
      intervalIntegral.integral_mono_ae_restrict ht.1 hΦ_t.intervalIntegrable_deriv
        intervalIntegrable_const
        (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hΦ_deriv)
    linarith [hΦ_t.integral_deriv_eq_sub]
  have hΦ0 : Φ 0 ≤ 0 := by
    dsimp only [Φ, f]
    rw [mul_zero, Real.exp_zero, mul_one]
    exact sub_nonpos.mpr (mem_tbFeasibleRegion_iff.mp hx_0).2
  have hft_le : f t * Real.exp (p.omega * t) ≤ 0 := by linarith
  have hft : f t ≤ 0 := nonpos_of_mul_nonpos_left hft_le (Real.exp_pos _)
  exact sub_nonpos.mp hft

/-- **Carathéodory existence and uniqueness for `(3.1)`–`(3.5)`**: for any `p.Nonneg`, `0 ≤ T`,
`x₀ ∈ ODE.nonnegOrthant (Fin 5)`, and measurable control `u` valued in `admissibleControlSet B`
a.e. on `[0, T]`, there exists a unique continuous solution `x` on `[0, T]` starting at `x₀`.
Moreover `(x, u)` is an `IsAdmissibleTBProcess`, `x` is absolutely continuous on `[0, T]`, stays in
`ODE.boxCube (Fin 5) 0 (∑ i, x₀ i + p.b * T)`, and solves `(3.1)`–`(3.5)` a.e. on `[0, T]`. -/
theorem existsUnique_tbControlledSolution {p : TBParams} (hp : p.Nonneg) {B : ControlBounds}
    {T : ℝ} (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 5)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 5))
    {u : ℝ → Fin 9 → ℝ} (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ admissibleControlSet B) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 5),
      IsAdmissibleTBProcess p B T x₀ x u ∧
      (∀ t ∈ Icc 0 T, x t ∈ ODE.boxCube (Fin 5) 0 (∑ i, x₀ i + p.b * T)) ∧
      AbsolutelyContinuousOnInterval x 0 T ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (tbControlledVF p (u t) (x t)) t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 5), ContinuousOn y (Icc 0 T) →
        (∀ t ∈ Icc 0 T, y t = x₀ + ∫ s in (0 : ℝ)..t, tbControlledVF p (u s) (y s)) →
        EqOn y x (Icc 0 T) := by
  let M : ℝ := ∑ i, x₀ i + p.b * T
  have hx₀_sum : 0 ≤ ∑ i, x₀ i := Finset.sum_nonneg fun i _ ↦ hx₀ i
  have hM : 0 ≤ M := add_nonneg hx₀_sum (mul_nonneg hp.b_nonneg hT)
  let uc : ℝ → Fin 9 → ℝ := clampTBControl B u
  have huc_meas : AEStronglyMeasurable uc (volume.restrict (Icc 0 T)) :=
    clampTBControl_aestronglyMeasurable hu_meas
  have huc_mem : ∀ t, uc t ∈ admissibleControlSet B := clampTBControl_mem B u
  have huc_ae : uc =ᵐ[volume.restrict (Icc 0 T)] u := clampTBControl_ae_eq hu_mem
  let L : ℝ := ((tbControlledLipConst p B M).toNNReal : ℝ)
  have hL_nn : 0 ≤ L := NNReal.coe_nonneg _
  let f : ℝ → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) :=
    fun t y ↦ tbControlledVF p (uc t) (ODE.clampCube hM y)
  have hf_lip : ∀ t y z, ‖f t y - f t z‖ ≤ L * ‖y - z‖ := fun t y z ↦ by
    have hbox := lipschitzOnWith_tbControlledVF_boxCube p B (l := 0) (u := M) (M := M)
      (by simpa only [abs_zero] using hM) (by rw [abs_of_nonneg hM]) (huc_mem t)
    have h1 : ‖tbControlledVF p (uc t) (ODE.clampCube hM y) -
        tbControlledVF p (uc t) (ODE.clampCube hM z)‖ ≤
        L * ‖ODE.clampCube hM y - ODE.clampCube hM z‖ := by
      simpa only [dist_eq_norm, L] using
        hbox.dist_le_mul _ (ODE.clampCube_mem_boxCube hM y) _ (ODE.clampCube_mem_boxCube hM z)
    have h2 : ‖ODE.clampCube hM y - ODE.clampCube hM z‖ ≤ ‖y - z‖ := by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
        (ODE.lipschitzWith_one_clampCube (ι := Fin 5) hM).dist_le_mul y z
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hL_nn)
  have hf_meas : ∀ y, AEStronglyMeasurable (fun t ↦ f t y) (volume.restrict (Icc 0 T)) := fun y ↦ by
    simp only [f, tbControlledVF_def]
    refine aestronglyMeasurable_const.add ?_
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      ((continuous_apply k).comp_aestronglyMeasurable huc_meas).smul aestronglyMeasurable_const
  have hf_int0 : IntegrableOn (fun t ↦ f t 0) (Icc 0 T) := by
    have hclamp0 := ODE.clampCube_mem_boxCube hM (0 : EuclideanSpace ℝ (Fin 5))
    have hc0 : ‖ODE.clampCube hM (0 : EuclideanSpace ℝ (Fin 5))‖ ≤ 5 * M := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin 5, (ODE.clampCube hM (0 : EuclideanSpace ℝ (Fin 5)) i) ^ 2
        _ ≤ ∑ _i : Fin 5, M ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (hclamp0 i).1 (hclamp0 i).2 2
        _ ≤ (5 * M) ^ 2 := by simp [Finset.sum_const]; nlinarith [sq_nonneg M]
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne)
      (C := ‖tbDriftVF p (ODE.clampCube hM 0)‖ + (∑ k : Fin 9, B.umax k) * (5 * M))).mono'
      (hf_meas 0) (Eventually.of_forall fun t ↦ ?_)
    have hu_t := mem_admissibleControlSet_iff.mp (huc_mem t)
    have hsum : ‖∑ k : Fin 9, uc t k • tbControlDirections k (ODE.clampCube hM 0)‖ ≤
        (∑ k : Fin 9, B.umax k) * (5 * M) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hu_t k).1]
      exact mul_le_mul (hu_t k).2 ((norm_tbControlDirections_le k _).trans hc0)
        (norm_nonneg _) (B.nonneg k)
    rw [show f t 0 = tbDriftVF p (ODE.clampCube hM 0) +
        ∑ k : Fin 9, uc t k • tbControlDirections k (ODE.clampCube hM 0) by
      dsimp only [f]; rw [tbControlledVF_def]]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hsum)
  have hcara : ODE.IsCaratheodoryLipschitzOn f 0 T (fun _ ↦ L) :=
    ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ hL_nn, hf_meas, hf_int0, Eventually.of_forall hf_lip⟩
  let x : ℝ → EuclideanSpace ℝ (Fin 5) := hcara.forwardSol x₀
  have hx_cont : ContinuousOn x (Icc 0 T) := hcara.continuousOn_forwardSol x₀
  have hx_0 : x 0 = x₀ := hcara.forwardSol_initial x₀
  have hx_feq : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, f s (x s) := fun t ht ↦ by
    rw [hx_0]; exact hcara.forwardSol_eq_add_intervalIntegral x₀ t ht
  have hx_fint : IntegrableOn (fun s ↦ f s (x s)) (Icc 0 T) := hcara.integrableOn_comp hx_cont
  have hx_nn : ∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 5) :=
    tbControlled_mem_nonnegOrthant_aux hp hT (Eventually.of_forall huc_mem)
      (φ := ODE.clampCube hM) ⟨1, ODE.lipschitzWith_one_clampCube hM⟩
      (fun y _ ↦ ⟨fun j ↦ (ODE.clampCube_mem_boxCube hM y j).1,
        fun j hj ↦ ODE.clampCube_apply_eq_left_of_le hM hj.le⟩)
      hx_cont (hx_0 ▸ hx₀) hx_fint hx_feq
  have hx_box : ∀ t ∈ Icc 0 T, x t ∈ ODE.boxCube (Fin 5) 0 M := fun t ht ↦ by
    have hint_t := intervalIntegrable_of_integrableOn_Icc hx_fint (left_mem_Icc.mpr hT) ht ht.1
    have hSt : ∑ i, x t i = ∑ i, x₀ i + ∫ s in (0 : ℝ)..t, ∑ i, f s (x s) i := by
      have h1 := congrArg sumFin5CLM (hcara.forwardSol_eq_add_intervalIntegral x₀ t ht)
      rw [map_add, ← sumFin5CLM.intervalIntegral_comp_comm hint_t] at h1
      simpa only [sumFin5CLM_apply] using h1
    have hle_b : (∫ s in (0 : ℝ)..t, ∑ i, f s (x s) i) ≤ ∫ _s in (0 : ℝ)..t, p.b := by
      refine intervalIntegral.integral_mono_ae_restrict ht.1
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (sumFin5CLM.integrable_comp (hx_fint.mono_set (Icc_subset_Icc_right ht.2))))
        intervalIntegrable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
      exact (tbControlledVF_sum_le hp (fun k ↦ (mem_admissibleControlSet_iff.mp (huc_mem s) k).1)
        (fun j ↦ (ODE.clampCube_mem_boxCube hM (x s) j).1)).2.2
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle_b
    have hsum_le : ∑ i, x t i ≤ M := by dsimp only [M]; nlinarith [hp.b_nonneg, ht.2]
    exact fun i ↦ ⟨hx_nn t ht i,
      (Finset.single_le_sum (fun j _ ↦ hx_nn t ht j) (Finset.mem_univ i)).trans hsum_le⟩
  have hcongr (z : ℝ → EuclideanSpace ℝ (Fin 5))
      (hz : ∀ s ∈ Icc 0 T, z s ∈ ODE.boxCube (Fin 5) 0 M) (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ s in (0 : ℝ)..t, f s (z s)) = ∫ s in (0 : ℝ)..t, tbControlledVF p (u s) (z s) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le ht.1]
    have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp huc_ae] with s hsu hs
    dsimp only [f]; rw [ODE.clampCube_eq_self hM (hz s (hsub hs)), hsu (hsub hs)]
  have hx_orig : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, tbControlledVF p (u s) (x s) :=
    fun t ht ↦ by
      rw [← hcongr x hx_box t ht]; exact hcara.forwardSol_eq_add_intervalIntegral x₀ t ht
  have hx_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt x (tbControlledVF p (u t) (x t)) t := by
    filter_upwards [hcara.ae_hasDerivAt_forwardSol x₀, huc_ae,
      ae_restrict_mem measurableSet_Icc] with t hdt htu ht
    dsimp only [x, f] at hdt
    rwa [ODE.clampCube_eq_self hM (hx_box t ht), htu] at hdt
  refine ⟨x, ⟨hu_meas, hu_mem, hx_cont, hx_0, hx_nn, hx_orig⟩, hx_box,
    hcara.absolutelyContinuousOnInterval_forwardSol x₀, hx_deriv, fun y hy_cont hy_eq ↦ ?_⟩
  have hy0 : y 0 = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hy_eq 0 (left_mem_Icc.mpr hT)
  have hy_box : ∀ t ∈ Icc 0 T, y t ∈ ODE.boxCube (Fin 5) 0 M := fun t ht ↦ by
    have hpop := (tbControlledVF_totalPop_le hp hT hu_meas hu_mem hy_cont (hy0 ▸ hx₀)
      (fun s hs ↦ by rw [hy0]; exact hy_eq s hs) t ht).2
    simpa only [hy0] using hpop
  exact hcara.eqOn_forwardSol_of_eq_add_intervalIntegral hy_cont fun t ht ↦ by
    rw [hcongr y hy_box t ht]; exact hy_eq t ht

private lemma integrableOn_tbLagrangian {p : TBParams} {B : ControlBounds} {w : CostWeights}
    {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 5)} {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    {u : ℝ → Fin 9 → ℝ} (hadm : IsAdmissibleTBProcess p B T x₀ x u) :
    IntegrableOn (fun t ↦ tbLagrangian w (x t) (u t)) (Icc 0 T) := by
  obtain ⟨hu_meas, hu_mem, hx_cont, -, -, -⟩ := hadm
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  set R : ℝ := max R₀ 0
  have hmeas : AEStronglyMeasurable (fun t ↦ tbLagrangian w (x t) (u t))
      (volume.restrict (Icc 0 T)) := by
    simp_rw [tbLagrangian_eq_sum]
    refine (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ aestronglyMeasurable_const.mul
      (((continuous_apply k).comp_aestronglyMeasurable hu_meas).pow 2)).add ?_
    exact ((((EuclideanSpace.proj 1).continuous.comp_continuousOn hx_cont).add
      ((EuclideanSpace.proj 2).continuous.comp_continuousOn hx_cont)).add
      ((EuclideanSpace.proj 3).continuous.comp_continuousOn hx_cont)).aestronglyMeasurable
      measurableSet_Icc
  refine (integrableOn_const (hs := measure_Icc_lt_top.ne)
    (C := (∑ k : Fin 9, w.weightAt k * B.umax k ^ 2) + 3 * R)).mono' hmeas ?_
  filter_upwards [hu_mem, ae_restrict_mem measurableSet_Icc] with t htu ht
  rw [mem_admissibleControlSet_iff] at htu
  have hcoord (i : Fin 5) : |x t i| ≤ R := by
    have hi := PiLp.norm_apply_le (x t) i; rw [Real.norm_eq_abs] at hi
    exact hi.trans ((hR₀ t ht).trans (le_max_left R₀ 0))
  rw [Real.norm_eq_abs, tbLagrangian_eq_sum]
  have hctrl : |∑ k : Fin 9, w.weightAt k * u t k ^ 2| ≤
      ∑ k : Fin 9, w.weightAt k * B.umax k ^ 2 := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (w.weightAt_pos k).le (sq_nonneg _))]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (htu k).1 (htu k).2 2) (w.weightAt_pos k).le
  have hst : |x t 1 + x t 2 + x t 3| ≤ 3 * R :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans
      (by linarith [hcoord 1, hcoord 2, hcoord 3])
  exact (abs_add_le _ _).trans (add_le_add hctrl hst)

/-- **Nonnegativity of the objective cost functional** for any admissible TB process on `[0, T]`
(`0 ≤ T`). -/
theorem tbCostFunctional_nonneg {p : TBParams} {B : ControlBounds} {w : CostWeights} {T : ℝ}
    (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 5)} {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    {u : ℝ → Fin 9 → ℝ} (hadm : IsAdmissibleTBProcess p B T x₀ x u) :
    0 ≤ tbCostFunctional w T x u := by
  rw [tbCostFunctional_apply, intervalIntegral.integral_of_le hT]
  refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_
  have ht_Icc : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
  have hx_t := ODE.mem_nonnegOrthant_iff.mp (hadm.2.2.2.2.1 t ht_Icc)
  rw [tbLagrangian_apply]
  have hA1 := w.A1_pos.le; have hA2 := w.A2_pos.le; have hA3 := w.A3_pos.le
  have h1 := hx_t 1; have h2 := hx_t 2; have h3 := hx_t 3
  positivity

end AdmissibleAndWellPosedness

/-! ## §3.1 Existence of Optimal Controls (Theorem 4) -/

section OptimalControlExistence

private lemma intervalIntegrable_admissible_sq {B : ControlBounds} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → Fin 9 → ℝ} (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ admissibleControlSet B) (k : Fin 9) :
    IntervalIntegrable (fun t ↦ u t k ^ 2) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := B.umax k ^ 2)).mono'
    (((continuous_apply k).comp_aestronglyMeasurable hu_meas).pow 2) ?_
  filter_upwards [hu_mem] with t htu
  have hk := (mem_admissibleControlSet_iff.mp htu) k
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ hk.1 hk.2 2

private lemma tbCostFunctional_eq_sum {p : TBParams} {B : ControlBounds} {w : CostWeights}
    {T : ℝ} (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 5)}
    {x : ℝ → EuclideanSpace ℝ (Fin 5)} {u : ℝ → Fin 9 → ℝ}
    (hadm : IsAdmissibleTBProcess p B T x₀ x u) :
    tbCostFunctional w T x u =
      (∑ k : Fin 9, w.weightAt k * ∫ t in (0 : ℝ)..T, u t k ^ 2) +
        ∫ t in (0 : ℝ)..T, (x t 1 + x t 2 + x t 3) := by
  obtain ⟨hu_meas, hu_mem, hx_cont, -, -, -⟩ := hadm
  have hsq (k : Fin 9) : IntervalIntegrable (fun t ↦ w.weightAt k * u t k ^ 2) volume 0 T :=
    (intervalIntegrable_admissible_sq hT hu_meas hu_mem k).const_mul (w.weightAt k)
  have hsum : IntervalIntegrable (fun t ↦ ∑ k : Fin 9, w.weightAt k * u t k ^ 2) volume 0 T := by
    rw [show (fun t ↦ ∑ k : Fin 9, w.weightAt k * u t k ^ 2) =
        ∑ k : Fin 9, (fun t ↦ w.weightAt k * u t k ^ 2) by ext t; simp]
    exact IntervalIntegrable.sum Finset.univ fun k _ ↦ hsq k
  have hst : IntervalIntegrable (fun t ↦ x t 1 + x t 2 + x t 3) volume 0 T :=
    ((((EuclideanSpace.proj 1).continuous.comp_continuousOn hx_cont).add
      ((EuclideanSpace.proj 2).continuous.comp_continuousOn hx_cont)).add
      ((EuclideanSpace.proj 3).continuous.comp_continuousOn hx_cont)).intervalIntegrable_of_Icc hT
  rw [tbCostFunctional_apply]
  simp_rw [tbLagrangian_eq_sum]
  rw [intervalIntegral.integral_add hsum hst,
    intervalIntegral.integral_finsetSum fun k _ ↦ hsq k]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _

/-- **Existence of an optimal control (Theorem 4)**: for any `p.Nonneg`,
`B : ControlBounds`, `w : CostWeights`, `0 ≤ T`, and `x₀ ∈ ODE.nonnegOrthant (Fin 5)`, there
exists an admissible optimal process `(x_star, u_star)` on `[0, T]` with
`u_star t ∈ admissibleControlSet B` everywhere on `[0, T]`, `x_star` absolutely continuous solving
`(3.1)`–`(3.5)` a.e., and `tbCostFunctional w T x_star u_star ≤ tbCostFunctional w T x u` for
every admissible process `(x, u)`. -/
theorem exists_tbOptimalControl (p : TBParams) (hp : p.Nonneg) (B : ControlBounds)
    (w : CostWeights) {T : ℝ} (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 5)}
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 5)) :
    ∃ (x_star : ℝ → EuclideanSpace ℝ (Fin 5)) (u_star : ℝ → Fin 9 → ℝ),
      IsAdmissibleTBProcess p B T x₀ x_star u_star ∧
      (∀ t ∈ Icc 0 T, u_star t ∈ admissibleControlSet B) ∧
      AbsolutelyContinuousOnInterval x_star 0 T ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt x_star (tbControlledVF p (u_star t) (x_star t)) t) ∧
      ∀ x u, IsAdmissibleTBProcess p B T x₀ x u →
        tbCostFunctional w T x_star u_star ≤ tbCostFunctional w T x u := by
  classical
  rcases hT.eq_or_lt with rfl | hT_pos
  · refine ⟨fun _ ↦ x₀, 0,
      ⟨aestronglyMeasurable_zero, Eventually.of_forall fun _ ↦ zero_mem_admissibleControlSet B,
        continuousOn_const, rfl, fun _ _ ↦ hx₀, fun t ht ↦ ?_⟩,
      fun _ _ ↦ zero_mem_admissibleControlSet B,
      (LipschitzWith.const x₀).lipschitzOnWith.absolutelyContinuousOnInterval, ?_, fun x u _ ↦ ?_⟩
    · have ht0 : t = 0 := le_antisymm ht.2 ht.1; simp [ht0]
    · have hμ0 : volume.restrict (Icc (0 : ℝ) 0) = 0 := by simp [Icc_self]
      rw [hμ0]; simp [Filter.eventually_bot]
    · simp [tbCostFunctional_apply]
  let J_set : Set ℝ :=
    {J | ∃ x u, IsAdmissibleTBProcess p B T x₀ x u ∧ J = tbCostFunctional w T x u}
  have hJ_ne : J_set.Nonempty := by
    obtain ⟨x_z, hadm_z, -⟩ := existsUnique_tbControlledSolution hp hT_pos.le hx₀ (u := 0)
      aestronglyMeasurable_zero (Eventually.of_forall fun _ ↦ zero_mem_admissibleControlSet B)
    exact ⟨tbCostFunctional w T x_z 0, x_z, 0, hadm_z, rfl⟩
  have hJ_bdd : BddBelow J_set :=
    ⟨0, by rintro _ ⟨x, u, hadm, rfl⟩; exact tbCostFunctional_nonneg hT_pos.le hadm⟩
  set J_inf : ℝ := sInf J_set
  have hmin_ex : ∀ j : ℕ, ∃ x u, IsAdmissibleTBProcess p B T x₀ x u ∧
      tbCostFunctional w T x u < J_inf + 1 / ((j : ℝ) + 1) := fun j ↦ by
    obtain ⟨_, ⟨x, u, hadm, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt hJ_ne (lt_add_of_pos_right J_inf (by positivity :
        (0 : ℝ) < 1 / ((j : ℝ) + 1)))
    exact ⟨x, u, hadm, hlt⟩
  choose x_seq u_seq hadm_seq hcost_seq using hmin_ex
  let M : ℝ := ∑ i, x₀ i + p.b * T
  have hM_nn : 0 ≤ M :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ hx₀ i) (mul_nonneg hp.b_nonneg hT_pos.le)
  let R : ℝ := 5 * M
  have hR_nn : 0 ≤ R := by positivity
  have hx_box : ∀ j, ∀ t ∈ Icc 0 T, x_seq j t ∈ ODE.boxCube (Fin 5) 0 M := fun j t ht ↦ by
    obtain ⟨hm, hmem, hc, h0, _, heq⟩ := hadm_seq j
    have hpop := (tbControlledVF_totalPop_le hp hT_pos.le hm hmem hc (h0 ▸ hx₀)
      (fun s hs ↦ by rw [h0]; exact heq s hs) t ht).2
    simpa only [h0] using hpop
  have hx_bdd : ∀ j, ∀ t ∈ Icc 0 T, ‖x_seq j t‖ ≤ R := fun j t ht ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) hR_nn, EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin 5, (x_seq j t i) ^ 2
      _ ≤ ∑ _i : Fin 5, M ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (hx_box j t ht i).1 (hx_box j t ht i).2 2
      _ ≤ (5 * M) ^ 2 := by simp [Finset.sum_const]; nlinarith [sq_nonneg M]
  have hdrift_cont : Continuous (tbDriftVF p) :=
    continuous_iff_continuousAt.mpr fun z ↦ (tbDriftVF_hasFDerivAt p z).continuousAt
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 5)) R).exists_bound_of_continuousOn
      hdrift_cont.continuousOn
  set L_v : ℝ := max M₀ 0 + (∑ k : Fin 9, B.umax k) * R
  have hvf_bdd : ∀ j, ∀ᵐ s ∂volume.restrict (Icc 0 T),
      ‖tbControlledVF p (u_seq j s) (x_seq j s)‖ ≤ L_v := fun j ↦ by
    filter_upwards [(hadm_seq j).2.1, ae_restrict_mem measurableSet_Icc] with s hsu hs
    exact norm_tbControlledVF_le hM₀ hsu (hx_bdd j s hs)
  have hx_lip : ∀ j, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖x_seq j t - x_seq j s‖ ≤ L_v * |t - s| := by
    intro j s hs t ht
    wlog hst : s ≤ t generalizing s t
    · rw [norm_sub_rev, abs_sub_comm]; exact this t ht s hs (le_of_not_ge hst)
    obtain ⟨hm, hmem, hc, -, -, heq⟩ := hadm_seq j
    have hint := integrableOn_tbControlledVF_comp (p := p) hm hmem hc
    have hsub_eq : x_seq j t - x_seq j s =
        ∫ τ in s..t, tbControlledVF p (u_seq j τ) (x_seq j τ) := by
      rw [heq t ht, heq s hs, add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_of_integrableOn_Icc hint (left_mem_Icc.mpr hT_pos.le) ht ht.1)
        (intervalIntegrable_of_integrableOn_Icc hint (left_mem_Icc.mpr hT_pos.le) hs hs.1)]
    rw [hsub_eq]
    have hle := intervalIntegral.norm_integral_le_of_norm_le hst
      ((ae_restrict_iff' measurableSet_Ioc).mp (ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2)) (hvf_bdd j)))
      (intervalIntegrable_const (c := L_v))
    simpa only [intervalIntegral.integral_const, smul_eq_mul, abs_of_nonneg (sub_nonneg.mpr hst),
      mul_comm (t - s) L_v] using hle
  -- Arzelà–Ascoli uniform trajectory subsequence on `[0, T]`.
  let X (j : ℕ) : BoundedContinuousFunction (Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin 5)) :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t : Icc (0 : ℝ) T ↦ x_seq j t.1,
        (hadm_seq j).2.2.1.comp_continuous continuous_subtype_val Subtype.prop⟩
  have hX_comp : IsCompact (closure (range X)) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : EuclideanSpace ℝ (Fin 5)) R)
      (isCompact_closedBall 0 R) (range X)
      (by rintro _ t ⟨j, rfl⟩; rw [mem_closedBall_zero_iff]; exact hx_bdd j t.1 t.2) ?_
    rw [Equicontinuous]; intro t₀; rw [Metric.equicontinuousAt_iff_pair]
    intro ε hε
    set δ : ℝ := ε / (2 * (L_v + 1))
    have hLv : 0 ≤ L_v :=
      add_nonneg (le_max_right _ _) (mul_nonneg (Finset.sum_nonneg fun k _ ↦ B.nonneg k) hR_nn)
    refine ⟨ball t₀ δ, ball_mem_nhds t₀ (div_pos hε (by positivity)),
      fun t₁ ht₁ t₂ ht₂ ⟨_, j, rfl⟩ ↦ ?_⟩
    change dist (x_seq j t₁.1) (x_seq j t₂.1) < ε
    rw [dist_eq_norm]
    have h1 : |t₁.1 - t₀.1| < δ := by simpa [mem_ball, Subtype.dist_eq, Real.dist_eq] using ht₁
    have h2 : |t₂.1 - t₀.1| < δ := by simpa [mem_ball, Subtype.dist_eq, Real.dist_eq] using ht₂
    have hdist : |t₁.1 - t₂.1| < 2 * δ := by
      have htri := abs_sub (t₁.1 - t₀.1) (t₂.1 - t₀.1)
      rw [sub_sub_sub_cancel_right] at htri; linarith
    calc ‖x_seq j t₁.1 - x_seq j t₂.1‖ ≤ L_v * |t₁.1 - t₂.1| := hx_lip j t₂.1 t₂.2 t₁.1 t₁.2
      _ ≤ (L_v + 1) * |t₁.1 - t₂.1| := by nlinarith [abs_nonneg (t₁.1 - t₂.1)]
      _ < (L_v + 1) * (2 * δ) := mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := by dsimp only [δ]; field_simp
  obtain ⟨X_lim, _, ψ, hψ_mono, hψ_lim⟩ :=
    hX_comp.isSeqCompact fun j ↦ subset_closure (mem_range_self j)
  let x_star : ℝ → EuclideanSpace ℝ (Fin 5) := IccExtend hT_pos.le X_lim.toContinuousMap
  have hψ_unif : TendstoUniformlyOn (fun r ↦ x_seq (ψ r)) x_star atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hψ_lim ε hε
    refine eventually_atTop.mpr ⟨N, fun r hr t ht ↦ ?_⟩
    rw [dist_comm]
    calc dist (x_seq (ψ r) t) (x_star t) = dist (X (ψ r) ⟨t, ht⟩) (X_lim ⟨t, ht⟩) := by
          simp [X, x_star, IccExtend_of_mem hT_pos.le _ ht]
      _ ≤ dist (X (ψ r)) X_lim := BoundedContinuousFunction.dist_coe_le_dist _
      _ < ε := hN r hr
  -- Weak-L² control subsequence and projection onto `admissibleControlSet B`.
  obtain ⟨η, u_lim, hη_mono, hu_lim_meas, hu_lim_mem, hweak_lim⟩ :=
    Dynamics.exists_subseq_weak_tendsto_mem_convex hT_pos.le (isCompact_admissibleControlSet B)
      (convex_admissibleControlSet B) (fun r ↦ (hadm_seq (ψ r)).1)
      (fun r ↦ (hadm_seq (ψ r)).2.1)
  let φ : ℕ → ℕ := ψ ∘ η
  let u_star : ℝ → Fin 9 → ℝ := clampTBControl B u_lim
  have hu_star_mem : ∀ t, u_star t ∈ admissibleControlSet B := clampTBControl_mem B u_lim
  have hu_star_ae : u_star =ᵐ[volume.restrict (Icc 0 T)] u_lim := clampTBControl_ae_eq hu_lim_mem
  have hu_star_meas : AEStronglyMeasurable u_star (volume.restrict (Icc 0 T)) :=
    clampTBControl_aestronglyMeasurable hu_lim_meas
  have hweak : ∀ (k : Fin 9) (f : ℝ → ℝ), IntegrableOn f (Icc 0 T) →
      Tendsto (fun r ↦ ∫ t in (0 : ℝ)..T, u_seq (φ r) t k * f t) atTop
        (𝓝 (∫ t in (0 : ℝ)..T, u_star t k * f t)) := fun k f hf ↦ by
    have heq : (∫ t in (0 : ℝ)..T, u_star t k * f t) = ∫ t in (0 : ℝ)..T, u_lim t k * f t := by
      refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le hT_pos.le]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_star_ae] with t ht htm
      rw [ht (Ioc_subset_Icc_self htm)]
    exact heq ▸ hweak_lim k f hf
  have hφ_unif : TendstoUniformlyOn (fun r ↦ x_seq (φ r)) x_star atTop (Icc 0 T) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      hη_mono.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hψ_unif ε hε)
  have hx_star_cont : ContinuousOn x_star (Icc 0 T) :=
    hφ_unif.continuousOn (Eventually.of_forall fun r ↦ (hadm_seq (φ r)).2.2.1).frequently
  have hx_star_bdd : ∀ t ∈ Icc 0 T, ‖x_star t‖ ≤ R := fun t ht ↦
    le_of_tendsto (hφ_unif.tendsto_at ht).norm (Eventually.of_forall fun r ↦ hx_bdd (φ r) t ht)
  have hx_star_0 : x_star 0 = x₀ := by
    have h0 := hφ_unif.tendsto_at (left_mem_Icc.mpr hT_pos.le)
    simp only [fun r ↦ (hadm_seq (φ r)).2.2.2.1] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  -- Pass to the limit in the controlled integral equation on `[0, T]`.
  have hx_star_eq : ∀ t ∈ Icc 0 T,
      x_star t = x₀ + ∫ s in (0 : ℝ)..t, tbControlledVF p (u_star s) (x_star s) := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hsub_ioc : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans hsub
    have hctrl_i (k : Fin 9) (z : ℝ → EuclideanSpace ℝ (Fin 5)) (v : ℝ → Fin 9 → ℝ)
        (hz_cont : ContinuousOn z (Icc 0 T))
        (hv_meas : AEStronglyMeasurable v (volume.restrict (Icc 0 T)))
        (hv_mem : ∀ᵐ s ∂volume.restrict (Icc 0 T), v s ∈ admissibleControlSet B) :
        IntervalIntegrable (fun s ↦ v s k • tbControlDirections k (z s)) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      obtain ⟨Rz, hRz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont
      refine (integrableOn_const (hs := measure_Icc_lt_top.ne)
        (C := B.umax k * max Rz 0)).mono_set hsub |>.mono'
        ((((continuous_apply k).comp_aestronglyMeasurable hv_meas).smul
          (((continuous_tbControlDirections k).comp_continuousOn hz_cont).aestronglyMeasurable
            measurableSet_Icc)).mono_measure (Measure.restrict_mono hsub le_rfl)) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hv_mem,
        ae_restrict_mem measurableSet_Icc] with s hsv hs
      have hk := (mem_admissibleControlSet_iff.mp hsv) k
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk.1]
      exact mul_le_mul hk.2 ((norm_tbControlDirections_le k _).trans
        ((hRz s (hsub hs)).trans (le_max_left _ _))) (norm_nonneg _) (B.nonneg k)
    have h_split (z : ℝ → EuclideanSpace ℝ (Fin 5)) (v : ℝ → Fin 9 → ℝ)
        (hz_cont : ContinuousOn z (Icc 0 T))
        (hv_meas : AEStronglyMeasurable v (volume.restrict (Icc 0 T)))
        (hv_mem : ∀ᵐ s ∂volume.restrict (Icc 0 T), v s ∈ admissibleControlSet B) :
        (∫ s in (0 : ℝ)..t, tbControlledVF p (v s) (z s)) =
          (∫ s in (0 : ℝ)..t, tbDriftVF p (z s)) +
            ∑ k : Fin 9, ∫ s in (0 : ℝ)..t, v s k • tbControlDirections k (z s) := by
      have hdrift_i : IntervalIntegrable (fun s ↦ tbDriftVF p (z s)) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((hdrift_cont.comp_continuousOn hz_cont).integrableOn_Icc.mono_set hsub)
      have hsum_i :
          IntervalIntegrable (fun s ↦ ∑ k : Fin 9, v s k • tbControlDirections k (z s))
            volume 0 t := by
        rw [show (fun s ↦ ∑ k : Fin 9, v s k • tbControlDirections k (z s)) =
            ∑ k : Fin 9, (fun s ↦ v s k • tbControlDirections k (z s)) by ext s; simp]
        exact IntervalIntegrable.sum Finset.univ fun k _ ↦ hctrl_i k z v hz_cont hv_meas hv_mem
      simp_rw [tbControlledVF_def]
      rw [intervalIntegral.integral_add hdrift_i hsum_i,
        intervalIntegral.integral_finsetSum fun k _ ↦ hctrl_i k z v hz_cont hv_meas hv_mem]
    have hdrift_tend : Tendsto (fun r ↦ ∫ s in (0 : ℝ)..t, tbDriftVF p (x_seq (φ r) s)) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, tbDriftVF p (x_star s))) := by
      simp_rw [intervalIntegral.integral_of_le ht.1]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ max M₀ 0)
        (fun r ↦ (((hdrift_cont.comp_continuousOn (hadm_seq (φ r)).2.2.1).aestronglyMeasurable
          measurableSet_Icc).mono_measure (Measure.restrict_mono hsub_ioc le_rfl)))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (fun r ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact (hM₀ _ (by rw [mem_closedBall_zero_iff]; exact hx_bdd (φ r) s (hsub_ioc hs))).trans
            (le_max_left _ _))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact (hdrift_cont.tendsto (x_star s)).comp (hφ_unif.tendsto_at (hsub_ioc hs)))
    have hctrl_tend (k : Fin 9) :
        Tendsto (fun r ↦ ∫ s in (0 : ℝ)..t, u_seq (φ r) s k • tbControlDirections k (x_seq (φ r) s))
          atTop (𝓝 (∫ s in (0 : ℝ)..t, u_star s k • tbControlDirections k (x_star s))) := by
      have hweak_k := Dynamics.tendsto_intervalIntegral_smul_of_tendsto_mul
        (R := B.umax k) hT_pos.le (left_mem_Icc.mpr hT_pos.le) ht ht.1
        (fun r ↦ (continuous_apply k).comp_aestronglyMeasurable (hadm_seq (φ r)).1)
        (fun r ↦ ((hadm_seq (φ r)).2.1).mono fun s hsu ↦ by
          have hk := (mem_admissibleControlSet_iff.mp hsu) k
          rw [abs_of_nonneg hk.1]; exact hk.2)
        ((continuous_apply k).comp_aestronglyMeasurable hu_star_meas)
        (Eventually.of_forall fun s ↦ by
          have hk := (mem_admissibleControlSet_iff.mp (hu_star_mem s)) k
          rw [abs_of_nonneg hk.1]; exact hk.2)
        (hweak k)
        (((continuous_tbControlDirections k).comp_continuousOn hx_star_cont).integrableOn_Icc)
      have hdiff_tend : Tendsto (fun r ↦ ∫ s in (0 : ℝ)..t, u_seq (φ r) s k •
          (tbControlDirections k (x_seq (φ r) s) - tbControlDirections k (x_star s)))
          atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        have hden : 0 < (B.umax k + 1) * (T + 1) := by nlinarith [B.nonneg k]
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hφ_unif)
          (ε / ((B.umax k + 1) * (T + 1))) (div_pos hε hden))
        refine ⟨N, fun r hr ↦ ?_⟩
        rw [dist_zero_right]
        have hae_bd : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
            ‖u_seq (φ r) s k •
              (tbControlDirections k (x_seq (φ r) s) - tbControlDirections k (x_star s))‖ ≤
              B.umax k * (ε / ((B.umax k + 1) * (T + 1))) := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_ioc (hadm_seq (φ r)).2.1,
            ae_restrict_mem measurableSet_Ioc] with s hsu hs
          have hk := (mem_admissibleControlSet_iff.mp hsu) k
          have hdir := (lipschitzWith_tbControlDirections k).norm_sub_le
            (x_seq (φ r) s) (x_star s)
          simp only [NNReal.coe_one, one_mul] at hdir
          have hdst : ‖x_seq (φ r) s - x_star s‖ < ε / ((B.umax k + 1) * (T + 1)) := by
            rw [← dist_eq_norm, dist_comm]; exact hN r hr s (hsub_ioc hs)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk.1]
          exact mul_le_mul hk.2 (hdir.trans hdst.le) (norm_nonneg _) (B.nonneg k)
        have hle := intervalIntegral.norm_integral_le_of_norm_le ht.1
          ((ae_restrict_iff' measurableSet_Ioc).mp hae_bd) intervalIntegrable_const
        simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
        refine hle.trans_lt ?_
        rw [← mul_assoc, mul_div_assoc', div_lt_iff₀ hden]
        have hlt_fac : t * B.umax k < (B.umax k + 1) * (T + 1) := by
          nlinarith [B.nonneg k, ht.1, ht.2]
        nlinarith [hlt_fac, hε]
      have hcomb := hdiff_tend.add hweak_k
      rw [zero_add] at hcomb
      refine hcomb.congr fun r ↦ ?_
      have hi1 := hctrl_i k (x_seq (φ r)) (u_seq (φ r)) (hadm_seq (φ r)).2.2.1
        (hadm_seq (φ r)).1 (hadm_seq (φ r)).2.1
      have hi2 := hctrl_i k x_star (u_seq (φ r)) hx_star_cont
        (hadm_seq (φ r)).1 (hadm_seq (φ r)).2.1
      have hfn : (fun s ↦ u_seq (φ r) s k •
          (tbControlDirections k (x_seq (φ r) s) - tbControlDirections k (x_star s))) =
          fun s ↦ u_seq (φ r) s k • tbControlDirections k (x_seq (φ r) s) -
            u_seq (φ r) s k • tbControlDirections k (x_star s) := by
        ext s i; simp [smul_sub]
      rw [hfn, intervalIntegral.integral_sub hi1 hi2]
      dsimp only [Function.comp_apply]; rw [sub_add_cancel]
    have hrhs : Tendsto (fun r ↦ x₀ + ∫ s in (0 : ℝ)..t,
        tbControlledVF p (u_seq (φ r) s) (x_seq (φ r) s)) atTop
        (𝓝 (x₀ + ∫ s in (0 : ℝ)..t, tbControlledVF p (u_star s) (x_star s))) := by
      simp_rw [h_split (x_seq (φ _)) (u_seq (φ _)) (hadm_seq (φ _)).2.2.1
          (hadm_seq (φ _)).1 (hadm_seq (φ _)).2.1,
        h_split x_star u_star hx_star_cont hu_star_meas (Eventually.of_forall hu_star_mem)]
      exact tendsto_const_nhds.add (hdrift_tend.add (tendsto_finsetSum _ fun k _ ↦ hctrl_tend k))
    have hlhs : Tendsto (fun r ↦ x_seq (φ r) t) atTop (𝓝 (x_star t)) := hφ_unif.tendsto_at ht
    have hseq_eq : (fun r ↦ x_seq (φ r) t) = fun r ↦
        x₀ + ∫ s in (0 : ℝ)..t, tbControlledVF p (u_seq (φ r) s) (x_seq (φ r) s) :=
      funext fun r ↦ (hadm_seq (φ r)).2.2.2.2.2 t ht
    rw [hseq_eq] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  have hx_star_nn : ∀ t ∈ Icc 0 T, x_star t ∈ ODE.nonnegOrthant (Fin 5) :=
    tbControlledVF_mem_nonnegOrthant hp hT_pos.le hu_star_meas (Eventually.of_forall hu_star_mem)
      hx_star_cont (hx_star_0 ▸ hx₀) (fun t ht ↦ by rw [hx_star_0]; exact hx_star_eq t ht)
  have hadm_star : IsAdmissibleTBProcess p B T x₀ x_star u_star :=
    ⟨hu_star_meas, Eventually.of_forall hu_star_mem, hx_star_cont, hx_star_0,
      hx_star_nn, hx_star_eq⟩
  have hx_star_ac :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := x_star) hT_pos.le
      (integrableOn_tbControlledVF_comp (p := p) hu_star_meas (Eventually.of_forall hu_star_mem)
        hx_star_cont)).mpr (fun t ht ↦ by rw [hx_star_0]; exact hx_star_eq t ht)
  -- Weak-L² lower semicontinuity of `tbCostFunctional w T` via `ge_of_tendsto`.
  have hcost_inf : tbCostFunctional w T x_star u_star ≤ J_inf := by
    have hu_star_int (k : Fin 9) : IntegrableOn (fun t ↦ u_star t k) (Icc 0 T) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := B.umax k)).mono'
        ((continuous_apply k).comp_aestronglyMeasurable hu_star_meas)
        (Eventually.of_forall fun t ↦ by
          have hk := (mem_admissibleControlSet_iff.mp (hu_star_mem t)) k
          rw [Real.norm_eq_abs, abs_of_nonneg hk.1]; exact hk.2)
    have hst_fn (z : ℝ → EuclideanSpace ℝ (Fin 5)) (hz : ContinuousOn z (Icc 0 T)) :
        IntervalIntegrable (fun t ↦ z t 1 + z t 2 + z t 3) volume 0 T :=
      ((((EuclideanSpace.proj 1).continuous.comp_continuousOn hz).add
        ((EuclideanSpace.proj 2).continuous.comp_continuousOn hz)).add
        ((EuclideanSpace.proj 3).continuous.comp_continuousOn hz)).intervalIntegrable_of_Icc
        hT_pos.le
    have hst_tend : Tendsto (fun r ↦
        (∫ t in (0 : ℝ)..T, (x_star t 1 + x_star t 2 + x_star t 3)) -
          (∫ t in (0 : ℝ)..T, (x_seq (φ r) t 1 + x_seq (φ r) t 2 + x_seq (φ r) t 3)))
        atTop (𝓝 0) := by
      have hid (r : ℕ) : (∫ t in (0 : ℝ)..T, (x_star t 1 + x_star t 2 + x_star t 3)) -
          (∫ t in (0 : ℝ)..T, (x_seq (φ r) t 1 + x_seq (φ r) t 2 + x_seq (φ r) t 3)) =
          ∫ t in Ioc (0 : ℝ) T, (x_star t 1 - x_seq (φ r) t 1) +
            (x_star t 2 - x_seq (φ r) t 2) + (x_star t 3 - x_seq (φ r) t 3) := by
        rw [← intervalIntegral.integral_sub (hst_fn x_star hx_star_cont)
          (hst_fn (x_seq (φ r)) (hadm_seq (φ r)).2.2.1), intervalIntegral.integral_of_le hT_pos.le]
        congr 1; ext t; ring
      simp_rw [hid]
      conv_rhs => rw [show (0 : ℝ) = ∫ _t in Ioc (0 : ℝ) T, (0 : ℝ) by simp]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 6 * R) (fun r ↦ ?_)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun r ↦ ?_) ?_
      · exact ((hst_fn x_star hx_star_cont).sub
          (hst_fn (x_seq (φ r)) (hadm_seq (φ r)).2.2.1)).1.aestronglyMeasurable.congr
          (Eventually.of_forall fun t ↦ by simp; ring)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hI := Ioc_subset_Icc_self ht
        have hc (z : EuclideanSpace ℝ (Fin 5)) (hz : ‖z‖ ≤ R) (i : Fin 5) : |z i| ≤ R := by
          have h := PiLp.norm_apply_le z i; rw [Real.norm_eq_abs] at h; exact h.trans hz
        rw [Real.norm_eq_abs]
        have h1 := abs_sub (x_star t 1) (x_seq (φ r) t 1)
        have h2 := abs_sub (x_star t 2) (x_seq (φ r) t 2)
        have h3 := abs_sub (x_star t 3) (x_seq (φ r) t 3)
        have ha1 := abs_add_le ((x_star t 1 - x_seq (φ r) t 1) + (x_star t 2 - x_seq (φ r) t 2))
          (x_star t 3 - x_seq (φ r) t 3)
        have ha2 := abs_add_le (x_star t 1 - x_seq (φ r) t 1) (x_star t 2 - x_seq (φ r) t 2)
        linarith [hc _ (hx_star_bdd t hI) 1, hc _ (hx_bdd (φ r) t hI) 1,
          hc _ (hx_star_bdd t hI) 2, hc _ (hx_bdd (φ r) t hI) 2,
          hc _ (hx_star_bdd t hI) 3, hc _ (hx_bdd (φ r) t hI) 3]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hpt := hφ_unif.tendsto_at (Ioc_subset_Icc_self ht)
        have hc (i : Fin 5) : Tendsto (fun r ↦ x_star t i - x_seq (φ r) t i) atTop (𝓝 0) := by
          have hsub := (tendsto_const_nhds (x := x_star t i)).sub
            (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ
              ).continuous.tendsto (x_star t)).comp hpt)
          simpa only [Function.comp_def, PiLp.proj_apply, sub_self] using hsub
        simpa only [add_zero] using ((hc 1).add (hc 2)).add (hc 3)
    have hctrl_le (r : ℕ) (k : Fin 9) :
        (w.weightAt k * ∫ t in (0 : ℝ)..T, u_star t k ^ 2) -
          w.weightAt k * ∫ t in (0 : ℝ)..T, u_seq (φ r) t k ^ 2 ≤
          2 * w.weightAt k * ((∫ t in (0 : ℝ)..T, u_star t k ^ 2) -
            ∫ t in (0 : ℝ)..T, u_seq (φ r) t k * u_star t k) := by
      have hi_seq := intervalIntegrable_admissible_sq hT_pos.le (hadm_seq (φ r)).1
        (hadm_seq (φ r)).2.1 k
      have hi_star := intervalIntegrable_admissible_sq hT_pos.le hu_star_meas
        (Eventually.of_forall hu_star_mem) k
      have hi_prod : IntervalIntegrable (fun t ↦ u_seq (φ r) t k * u_star t k) volume 0 T := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT_pos.le]
        refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := B.umax k ^ 2)).mono'
          (((continuous_apply k).comp_aestronglyMeasurable (hadm_seq (φ r)).1).mul
            ((continuous_apply k).comp_aestronglyMeasurable hu_star_meas)) ?_
        filter_upwards [(hadm_seq (φ r)).2.1] with t htu
        have h1 := (mem_admissibleControlSet_iff.mp htu) k
        have h2 := (mem_admissibleControlSet_iff.mp (hu_star_mem t)) k
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg h2.1, sq]
        exact mul_le_mul h1.2 h2.2 h2.1 (B.nonneg k)
      have hsq_nn : 0 ≤ ∫ t in (0 : ℝ)..T, (u_seq (φ r) t k - u_star t k) ^ 2 := by
        rw [intervalIntegral.integral_of_le hT_pos.le]
        exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
      have hexp : (∫ t in (0 : ℝ)..T, (u_seq (φ r) t k - u_star t k) ^ 2) =
          (∫ t in (0 : ℝ)..T, u_seq (φ r) t k ^ 2) -
            2 * (∫ t in (0 : ℝ)..T, u_seq (φ r) t k * u_star t k) +
            (∫ t in (0 : ℝ)..T, u_star t k ^ 2) := by
        have hid : (fun t ↦ (u_seq (φ r) t k - u_star t k) ^ 2) = fun t ↦
            (u_seq (φ r) t k ^ 2 - 2 * (u_seq (φ r) t k * u_star t k)) + u_star t k ^ 2 := by
          ext t; ring
        rw [hid, intervalIntegral.integral_add (hi_seq.sub (hi_prod.const_mul 2)) hi_star,
          intervalIntegral.integral_sub hi_seq (hi_prod.const_mul 2),
          intervalIntegral.integral_const_mul]
      have hdiff : (∫ t in (0 : ℝ)..T, u_star t k ^ 2) -
          ∫ t in (0 : ℝ)..T, u_seq (φ r) t k ^ 2 ≤
          2 * ((∫ t in (0 : ℝ)..T, u_star t k ^ 2) -
            ∫ t in (0 : ℝ)..T, u_seq (φ r) t k * u_star t k) := by linarith
      have hw := (w.weightAt_pos k).le
      nlinarith
    have hctrl_tend : Tendsto (fun r ↦ ∑ k : Fin 9, 2 * w.weightAt k *
        ((∫ t in (0 : ℝ)..T, u_star t k ^ 2) -
          ∫ t in (0 : ℝ)..T, u_seq (φ r) t k * u_star t k)) atTop (𝓝 0) := by
      conv_rhs => rw [show (0 : ℝ) = ∑ _k : Fin 9, (0 : ℝ) by simp]
      refine tendsto_finsetSum _ fun k _ ↦ ?_
      have hk := (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..T, u_star t k ^ 2)).sub
        (hweak k (fun t ↦ u_star t k) (hu_star_int k))
      simp_rw [← sq] at hk
      rw [sub_self] at hk
      simpa only [mul_zero] using hk.const_mul (2 * w.weightAt k)
    have htail_tend : Tendsto (fun r ↦ (1 : ℝ) / ((φ r : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (hψ_mono.comp hη_mono).tendsto_atTop
    have hrhs_tend : Tendsto (fun r ↦ J_inf + (1 / ((φ r : ℝ) + 1) +
        ((∫ t in (0 : ℝ)..T, (x_star t 1 + x_star t 2 + x_star t 3)) -
          ∫ t in (0 : ℝ)..T, (x_seq (φ r) t 1 + x_seq (φ r) t 2 + x_seq (φ r) t 3)) +
        ∑ k : Fin 9, 2 * w.weightAt k * ((∫ t in (0 : ℝ)..T, u_star t k ^ 2) -
          ∫ t in (0 : ℝ)..T, u_seq (φ r) t k * u_star t k))) atTop (𝓝 J_inf) := by
      simpa only [add_zero] using tendsto_const_nhds.add ((htail_tend.add hst_tend).add hctrl_tend)
    refine ge_of_tendsto hrhs_tend (Eventually.of_forall fun r ↦ ?_)
    have hc := hcost_seq (φ r)
    rw [tbCostFunctional_eq_sum hT_pos.le hadm_star]
    rw [tbCostFunctional_eq_sum hT_pos.le (hadm_seq (φ r))] at hc
    have hsum_le :
        (∑ k : Fin 9, w.weightAt k * ∫ t in (0 : ℝ)..T, u_star t k ^ 2) -
          ∑ k : Fin 9, w.weightAt k * ∫ t in (0 : ℝ)..T, u_seq (φ r) t k ^ 2 ≤
          ∑ k : Fin 9, 2 * w.weightAt k * ((∫ t in (0 : ℝ)..T, u_star t k ^ 2) -
            ∫ t in (0 : ℝ)..T, u_seq (φ r) t k * u_star t k) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun k _ ↦ hctrl_le r k
    linarith
  refine ⟨x_star, u_star, hadm_star, fun t _ ↦ hu_star_mem t, hx_star_ac.1, hx_star_ac.2,
    fun x u hadm ↦ hcost_inf.trans (csInf_le hJ_bdd ⟨x, u, hadm, rfl⟩)⟩

/-- **Existence of an optimal control staying in `tbFeasibleRegion p`**: whenever `p.Nonneg`,
`0 < p.omega`, `0 ≤ T`, and `x₀ ∈ tbFeasibleRegion p`, the optimal trajectory from
`exists_tbOptimalControl` remains in `tbFeasibleRegion p` throughout `[0, T]`. -/
theorem exists_tbOptimalControl_feasibleRegion (p : TBParams) (hp : p.Nonneg) (hω : 0 < p.omega)
    (B : ControlBounds) (w : CostWeights) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 5)} (hx₀ : x₀ ∈ tbFeasibleRegion p) :
    ∃ (x_star : ℝ → EuclideanSpace ℝ (Fin 5)) (u_star : ℝ → Fin 9 → ℝ),
      IsAdmissibleTBProcess p B T x₀ x_star u_star ∧
      (∀ t ∈ Icc 0 T, x_star t ∈ tbFeasibleRegion p) ∧
      (∀ t ∈ Icc 0 T, u_star t ∈ admissibleControlSet B) ∧
      AbsolutelyContinuousOnInterval x_star 0 T ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt x_star (tbControlledVF p (u_star t) (x_star t)) t) ∧
      ∀ x u, IsAdmissibleTBProcess p B T x₀ x u →
        tbCostFunctional w T x_star u_star ≤ tbCostFunctional w T x u := by
  obtain ⟨x_star, u_star, hadm, hu, hac, hd, hopt⟩ :=
    exists_tbOptimalControl p hp B w hT (tbFeasibleRegion_subset_nonnegOrthant p hx₀)
  refine ⟨x_star, u_star, hadm, ?_, hu, hac, hd, hopt⟩
  refine tbControlledVF_mem_tbFeasibleRegion hp hω hT hadm.1 hadm.2.1 hadm.2.2.1
    (hadm.2.2.2.1.symm ▸ hx₀) (fun t ht ↦ ?_)
  rw [hadm.2.2.2.1]; exact hadm.2.2.2.2.2 t ht

/-- **Convexity of the running Lagrangian in the control** (Fleming–Rishel condition 3): for every
`w : CostWeights`, `B : ControlBounds`, and state `x : EuclideanSpace ℝ (Fin 5)`, the function
`u ↦ tbLagrangian w x u` is convex on `admissibleControlSet B`. -/
theorem convexOn_tbLagrangian (w : CostWeights) (B : ControlBounds)
    (x : EuclideanSpace ℝ (Fin 5)) :
    ConvexOn ℝ (admissibleControlSet B) (fun u ↦ tbLagrangian w x u) := by
  refine ⟨convex_admissibleControlSet B, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, tbLagrangian_eq_sum]
  have hsum :
      ∑ k : Fin 9, w.weightAt k * ((a • u + b • v) k) ^ 2 ≤
        a * ∑ k : Fin 9, w.weightAt k * u k ^ 2 + b * ∑ k : Fin 9, w.weightAt k * v k ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hsq : (a * u k + b * v k) ^ 2 ≤ a * u k ^ 2 + b * v k ^ 2 := by
      have hid : a * u k ^ 2 + b * v k ^ 2 - (a * u k + b * v k) ^ 2 =
          a * b * (u k - v k) ^ 2 := by
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq]; ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u k - v k))]
    have hwk := (w.weightAt_pos k).le
    change w.weightAt k * (a * u k + b * v k) ^ 2 ≤
      a * (w.weightAt k * u k ^ 2) + b * (w.weightAt k * v k ^ 2)
    nlinarith
  have hlin : a * (x 1 + x 2 + x 3) + b * (x 1 + x 2 + x 3) = x 1 + x 2 + x 3 := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- **Quadratic coercivity of the running Lagrangian** (Fleming–Rishel condition 3): on nonnegative
states `x ∈ ODE.nonnegOrthant (Fin 5)`, `tbLagrangian w x u` is bounded below by
`κ * ∑ k, u k ^ 2` where `κ = min w.A1 (min w.A2 w.A3) > 0`. -/
theorem tbLagrangian_coercive_lower_bound (w : CostWeights)
    {x : EuclideanSpace ℝ (Fin 5)} (hx : x ∈ ODE.nonnegOrthant (Fin 5)) (u : Fin 9 → ℝ) :
    0 < min w.A1 (min w.A2 w.A3) ∧
      min w.A1 (min w.A2 w.A3) * ∑ k : Fin 9, u k ^ 2 ≤ tbLagrangian w x u := by
  refine ⟨lt_min w.A1_pos (lt_min w.A2_pos w.A3_pos), ?_⟩
  rw [tbLagrangian_eq_sum, Finset.mul_sum]
  have hst : 0 ≤ x 1 + x 2 + x 3 := by
    have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; positivity
  have hctrl : ∑ k : Fin 9, min w.A1 (min w.A2 w.A3) * u k ^ 2 ≤
      ∑ k : Fin 9, w.weightAt k * u k ^ 2 := by
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [CostWeights.weightAt_def]
    split_ifs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  linarith

end OptimalControlExistence

attribute [nolint defsWithUnderscore]
  IsAdmissibleTBProcess tbControlDirLin tbControlledLipConst clampTBControl

end Papers.arxiv_2405_16500

