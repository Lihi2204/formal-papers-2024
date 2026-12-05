module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, C. Yalçın Kaya, Walaa
   M. Moursi, "Infeasible and Critically Feasible Optimal Control", arXiv:2401.08176 (v1),
   https://arxiv.org/abs/2401.08176. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08176.BestApproximation
public import Papers.arxiv_2401_08176.CriticalFeasibility
public import Papers.arxiv_2401_08176.Examples

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Double Integrator Problem (PDI), Bang-Bang Switching, and Repaired Theorem 5

Formalizes Section 4.3 (`infeas_OC.tex`, lines 620--825) of Burachik, Kaya, and Moursi,
*Infeasible and Critically Feasible Optimal Control* (`arXiv:2401.08176v1`): Problem~(PDI) boundary
and moment characterization, the unconstrained minimum-energy affine control and superfluous bound
$a \ge 4$, repaired Corollaries 1 and 2 on bang-bang controls with at most one switch, full
repaired Theorem 5 (`control_crit`) with $L^2$ uniqueness, and Remark 5 (`control_crit_ex`).

## Main declarations

- `diBoundaryPhi`, `diBoundaryPhi_eq_zero_iff`, `diBoundaryPhi_example_eq_zero_iff`,
  `mem_setA_di_iff`, `isFeasible_di_iff`: affine boundary map and moment characterization of
  $\mathcal{A}$ for Problem~(PDI).
- `diUnconstrainedOptimalControl`, `diUnconstrainedOptimalControl_mem_setA`,
  `diUnconstrainedOptimalControl_unique_min`, `di_example_a_ge_four_optimal`: minimum-energy
  unconstrained affine control and superfluous box bound $a \ge 4$.
- `di_criticallyFeasible_bangBang_atMostOneSwitch`, `di_bestApprox_bangBang_atMostOneSwitch`:
  repaired Corollaries 1 (`cor:crit_DI`) and 2 (`cor: infeas_DI`) with initial sign
  $\sigma \in \{1, -1\}$.
- `diCriticalQuadratic`, `diPiecewiseControl`, `di_critical_case_ai`, `di_critical_case_aii`,
  `di_critical_case_b`, `di_example_criticalBound`: repaired Theorem 5 (`control_crit`) with $L^2$
  uniqueness and Remark 5 (`control_crit_ex`).

## Formalization Notes

Corollaries 1 (`\eqref{u_crit}`) and 2 (`\eqref{u_B}`) omit the initial sign
$\sigma \in \{1, -1\}$ (contradicted by Remark 5 `\eqref{u_crit_ex}`). Theorem 5(b)
(`\eqref{u_crit2}`) writes $v_0 - v_f$ on the $t_c = 0$ branch instead of
$-(v_0 - v_f) = v_f - v_0$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2401_08176

/-! ### 1. Problem (PDI) boundary map, transition matrix, and integral characterization -/

section SetupAndMoments

private lemma isFiniteMeasure_unitIoo_di :
    IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩

private def diLinearPart : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun p k := match k.1 with | 0 => p.1 0 | 1 => p.1 1 | 2 => p.2 0 | _ => p.2 1
  map_add' _ _ := by ext k; fin_cases k <;> rfl
  map_smul' _ _ := by ext k; fin_cases k <;> rfl

/-- Affine boundary map $\varphi(x_0, x_1) = (x_0(0) - s_0, x_0(1) - v_0, x_1(0) - s_f,
x_1(1) - v_f)$ for the double integrator Problem~(PDI). -/
def diBoundaryPhi (s₀ s_f v₀ v_f : ℝ) :
    ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →ᵃ[ℝ] (Fin 4 → ℝ) where
  toFun p k := match k.1 with
    | 0 => p.1 0 - s₀ | 1 => p.1 1 - v₀ | 2 => p.2 0 - s_f | _ => p.2 1 - v_f
  linear := diLinearPart
  map_vadd' _ _ := by ext k; fin_cases k <;> simp [diLinearPart, vadd_eq_add] <;> ring

/-- Definitional formula for `diBoundaryPhi`. -/
theorem diBoundaryPhi_def (s₀ s_f v₀ v_f : ℝ) :
    (diBoundaryPhi s₀ s_f v₀ v_f : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 4 → ℝ) = fun p k ↦
      match k.1 with
      | 0 => p.1 0 - s₀ | 1 => p.1 1 - v₀ | 2 => p.2 0 - s_f | _ => p.2 1 - v_f := by rfl

/-- Coordinate evaluation of `diBoundaryPhi`. -/
@[simp, grind =] theorem diBoundaryPhi_apply (s₀ s_f v₀ v_f : ℝ)
    (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (k : Fin 4) :
    diBoundaryPhi s₀ s_f v₀ v_f p k = match k.1 with
      | 0 => p.1 0 - s₀ | 1 => p.1 1 - v₀ | 2 => p.2 0 - s_f | _ => p.2 1 - v_f := by rfl

/-- Vanishing of `diBoundaryPhi` characterizes the endpoint states $x_0 = (s_0, v_0)$ and
$x_1 = (s_f, v_f)$. -/
theorem diBoundaryPhi_eq_zero_iff (s₀ s_f v₀ v_f : ℝ) (x₀ x₁ : Fin 2 → ℝ) :
    diBoundaryPhi s₀ s_f v₀ v_f (x₀, x₁) = 0 ↔ x₀ = ![s₀, v₀] ∧ x₁ = ![s_f, v_f] := by
  refine ⟨fun h ↦ ?_, fun ⟨hx₀, hx₁⟩ ↦ by subst hx₀ hx₁; ext k; fin_cases k <;> simp⟩
  have h0 := congrFun h 0; have h1 := congrFun h 1
  have h2 := congrFun h 2; have h3 := congrFun h 3
  exact ⟨by ext i; fin_cases i <;> simp at h0 h1 ⊢ <;> linarith,
    by ext i; fin_cases i <;> simp at h2 h3 ⊢ <;> linarith⟩

/-- For $(s_0, s_f, v_0, v_f) = (0, 0, 1, 0)$, `diBoundaryPhi 0 0 1 0` matches the numerical
example boundary states `doubleIntegratorX0` and `doubleIntegratorXf` from `Examples.lean`. -/
theorem diBoundaryPhi_example_eq_zero_iff (x₀ x₁ : Fin 2 → ℝ) :
    diBoundaryPhi 0 0 1 0 (x₀, x₁) = 0 ↔
      x₀ = doubleIntegratorX0 ∧ x₁ = doubleIntegratorXf := by
  rw [diBoundaryPhi_eq_zero_iff,
    show (![(0 : ℝ), 1] : Fin 2 → ℝ) = doubleIntegratorX0 from
      by ext i; fin_cases i <;> simp [doubleIntegratorX0_apply],
    show (![(0 : ℝ), 0] : Fin 2 → ℝ) = doubleIntegratorXf from
      by ext i; fin_cases i <;> simp [doubleIntegratorXf_apply]]

private def diPropagatorMat (δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else δ) else (if j = 0 then 0 else 1)

private lemma stateTransitionMatrix_doubleIntegrator (t s : ℝ) :
    Matrix.stateTransitionMatrix (fun _ ↦ doubleIntegratorA) t s = diPropagatorMat (t - s) := by
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun τ ↦ diPropagatorMat (τ - s)
  let G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun τ ↦
    Matrix.stateTransitionMatrix (fun _ ↦ doubleIntegratorA) s τ * M τ
  have hM_deriv : ∀ τ : ℝ, HasDerivAt M (doubleIntegratorA * M τ) τ := fun τ ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [M, diPropagatorMat, Matrix.mul_apply, doubleIntegratorA_apply] using
        hasDerivAt_const τ (1 : ℝ)
    · simpa [M, diPropagatorMat, Matrix.mul_apply, doubleIntegratorA_apply] using
        (hasDerivAt_id τ).sub_const s
    · simpa [M, diPropagatorMat, Matrix.mul_apply, doubleIntegratorA_apply] using
        hasDerivAt_const τ (0 : ℝ)
    · simpa [M, diPropagatorMat, Matrix.mul_apply, doubleIntegratorA_apply] using
        hasDerivAt_const τ (1 : ℝ)
  have hG_deriv : ∀ (i j : Fin 2) (τ : ℝ), HasDerivAt (fun r ↦ G r i j) 0 τ := fun i j τ ↦ by
    have hΦ := Matrix.hasDerivAt_stateTransitionMatrix_right
      (continuous_const : Continuous fun _ : ℝ ↦ doubleIntegratorA) s τ
    rw [show (fun r ↦ G r i j) = fun r ↦
        ∑ k : Fin 2, Matrix.stateTransitionMatrix (fun _ ↦ doubleIntegratorA) s r i k * M r k j
      from by ext r; simp [G, Matrix.mul_apply]]
    refine (HasDerivAt.fun_sum fun k _ ↦
      ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hΦ i) k).mul
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hM_deriv τ) k) j))).congr_deriv ?_
    simp only [Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two, doubleIntegratorA_apply]
    ring
  have hGt : G t = G s := by
    ext i j; exact is_const_of_deriv_eq_zero (fun τ ↦ (hG_deriv i j τ).differentiableAt)
      (fun τ ↦ (hG_deriv i j τ).deriv) t s
  have hGs : G s = 1 := by
    dsimp only [G, M]; rw [Matrix.stateTransitionMatrix_self continuous_const s, sub_self,
      Matrix.one_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [diPropagatorMat]
  have hmul := congrArg (fun N ↦ Matrix.stateTransitionMatrix (fun _ ↦ doubleIntegratorA) t s * N)
    (hGt.trans hGs)
  dsimp only [G, M] at hmul
  rw [← Matrix.mul_assoc, Matrix.stateTransitionMatrix_mul_swap continuous_const t s,
    Matrix.one_mul, Matrix.mul_one] at hmul
  exact hmul.symm

private lemma intervalIntegrable_control_coord (u : ControlSpace 1) :
    IntervalIntegrable (fun s ↦ u s 0) volume 0 1 := by
  have _ := isFiniteMeasure_unitIoo_di
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    ((proj0.comp_memLp' (Lp.memLp u)).integrable one_le_two)

private lemma intervalIntegrable_cont_mul_control {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) (u : ControlSpace 1) :
    IntervalIntegrable (fun s ↦ g s * u s 0) volume 0 1 := by
  have hg' : ContinuousOn g (Set.uIcc (0 : ℝ) 1) := by rwa [Set.uIcc_of_le zero_le_one]
  simpa only [smul_eq_mul] using (intervalIntegrable_control_coord u).continuousOn_smul hg'

private lemma duhamelTerminalState_doubleIntegrator (u : ControlSpace 1) :
    duhamelTerminalState (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB) u =
      ![∫ s in (0 : ℝ)..1, (1 - s) * u s 0, ∫ s in (0 : ℝ)..1, u s 0] := by
  have hvec : ∀ s : ℝ, Matrix.stateTransitionMatrix (fun _ ↦ doubleIntegratorA) 1 s *ᵥ
      (doubleIntegratorB *ᵥ ⇑(u s)) = ![(1 - s) * u s 0, u s 0] := fun s ↦ by
    rw [stateTransitionMatrix_doubleIntegrator 1 s]
    ext i; fin_cases i <;> simp [diPropagatorMat, Matrix.mulVec, dotProduct,
      doubleIntegratorB_apply]
  have hint : IntervalIntegrable (fun s : ℝ ↦ (![(1 - s) * u s 0, u s 0] : Fin 2 → ℝ))
      volume 0 1 := by
    have h0 := intervalIntegrable_cont_mul_control (g := fun s : ℝ ↦ 1 - s)
      (continuous_const.sub continuous_id).continuousOn u
    have h1 := intervalIntegrable_control_coord u
    rw [show (fun s : ℝ ↦ (![(1 - s) * u s 0, u s 0] : Fin 2 → ℝ)) =
        fun s ↦ Pi.single 0 ((1 - s) * u s 0) + Pi.single 1 (u s 0) from
      by ext s i; fin_cases i <;> simp]
    let s0 := (LinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 0).toContinuousLinearMap
    let s1 := (LinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 1).toContinuousLinearMap
    exact IntervalIntegrable.add ⟨s0.integrable_comp h0.1, s0.integrable_comp h0.2⟩
      ⟨s1.integrable_comp h1.1, s1.integrable_comp h1.2⟩
  rw [duhamelTerminalState_def, funext hvec]
  ext i
  have hcomm := ((ContinuousLinearMap.proj (R := ℝ) i).intervalIntegral_comp_comm hint).symm
  fin_cases i <;> simpa using hcomm

/-- Integral moment characterization of $\mathcal{A}$ for the double integrator Problem~(PDI):
$u \in \mathcal{A}$ iff $\int_0^1 u(s)\,ds = v_f - v_0$ and
$\int_0^1 (1 - s) u(s)\,ds = s_f - s_0 - v_0$. -/
theorem mem_setA_di_iff (s₀ s_f v₀ v_f : ℝ) (u : ControlSpace 1) :
    u ∈ setA (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
        (diBoundaryPhi s₀ s_f v₀ v_f) ↔
      (∫ s in (0 : ℝ)..1, u s 0) = v_f - v₀ ∧
        (∫ s in (0 : ℝ)..1, (1 - s) * u s 0) = s_f - s₀ - v₀ := by
  rw [mem_setA_iff_exists_duhamel continuous_const continuous_const,
    duhamelTerminalState_doubleIntegrator, stateTransitionMatrix_doubleIntegrator 1 0]
  have hmul : ∀ x₀ : Fin 2 → ℝ, diPropagatorMat (1 - 0) *ᵥ x₀ = ![x₀ 0 + x₀ 1, x₀ 1] :=
    fun x₀ ↦ by ext i; fin_cases i <;> simp [diPropagatorMat, Matrix.mulVec, dotProduct]
  constructor
  · rintro ⟨x₀, hφ⟩
    obtain ⟨hx₀, hx₁⟩ := (diBoundaryPhi_eq_zero_iff s₀ s_f v₀ v_f _ _).mp hφ
    rw [hmul x₀, hx₀] at hx₁
    have hx₁_0 := congrFun hx₁ 0; have hx₁_1 := congrFun hx₁ 1
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hx₁_0 hx₁_1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hm1, hm2⟩
    refine ⟨![s₀, v₀], (diBoundaryPhi_eq_zero_iff s₀ s_f v₀ v_f _ _).mpr ⟨rfl, ?_⟩⟩
    rw [hmul]; ext i; fin_cases i <;> simp [hm1, hm2]

/-- Feasibility characterization for Problem~(PDI) with symmetric control bound $a$. -/
theorem isFeasible_di_iff (s₀ s_f v₀ v_f a : ℝ) :
    IsFeasible (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
        (diBoundaryPhi s₀ s_f v₀ v_f) (fun _ _ ↦ -a) (fun _ _ ↦ a) ↔
      (setA (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
        (diBoundaryPhi s₀ s_f v₀ v_f) ∩ symmBox a).Nonempty := by
  rw [isFeasible_iff, symmBox_def]

end SetupAndMoments

/-! ### 2. Unconstrained minimum-energy control and $a \ge 4$ superfluous bound -/

section UnconstrainedAndSuperfluousBound

private abbrev scalarToEuc1 (y : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ y)

private lemma memLp_scalar_of_bound {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ}
    (hb : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |f t| ≤ M) :
    MemLp (fun t ↦ scalarToEuc1 (f t)) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have _ := isFiniteMeasure_unitIoo_di
  have hmeas : Measurable (fun t ↦ scalarToEuc1 (f t)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ hf)
  refine MemLp.of_bound hmeas.aestronglyMeasurable (max M 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  refine (sq_le_sq₀ (norm_nonneg _) (le_max_right M 0)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
  change ‖f t‖ ^ 2 ≤ (max M 0) ^ 2
  rw [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((hb t ht).trans (le_max_left M 0)) 2

private def diUnconstrainedFun (s₀ s_f v₀ v_f t : ℝ) : ℝ :=
  (6 * (s_f - s₀) - 4 * v₀ - 2 * v_f) + (-12 * (s_f - s₀) + 6 * (v₀ + v_f)) * t

private lemma memLp_diUnconstrainedFun (s₀ s_f v₀ v_f : ℝ) :
    MemLp (fun t ↦ scalarToEuc1 (diUnconstrainedFun s₀ s_f v₀ v_f t)) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  let c₀ : ℝ := 6 * (s_f - s₀) - 4 * v₀ - 2 * v_f
  let c₁ : ℝ := -12 * (s_f - s₀) + 6 * (v₀ + v_f)
  refine memLp_scalar_of_bound (measurable_const.add (measurable_const.mul measurable_id))
    (M := |c₀| + |c₁|) fun t ht ↦ ?_
  change |c₀ + c₁ * t| ≤ |c₀| + |c₁|
  refine (abs_add_le c₀ (c₁ * t)).trans (add_le_add_right ?_ _)
  rw [abs_mul, abs_of_pos ht.1]
  exact mul_le_of_le_one_right (abs_nonneg c₁) ht.2.le

/-- Unconstrained minimum-energy optimal control $u^*(t) = (6(s_f - s_0) - 4v_0 - 2v_f) +
(-12(s_f - s_0) + 6(v_0 + v_f))t$ in $L^2((0, 1); \mathbb{R}^1)$ for Problem~(PDI). -/
def diUnconstrainedOptimalControl (s₀ s_f v₀ v_f : ℝ) : ControlSpace 1 :=
  (memLp_diUnconstrainedFun s₀ s_f v₀ v_f).toLp
    (fun t ↦ scalarToEuc1 (diUnconstrainedFun s₀ s_f v₀ v_f t))

/-- Almost-everywhere pointwise formula for `diUnconstrainedOptimalControl`. -/
theorem coeFn_diUnconstrainedOptimalControl (s₀ s_f v₀ v_f : ℝ) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      diUnconstrainedOptimalControl s₀ s_f v₀ v_f t 0 =
        (6 * (s_f - s₀) - 4 * v₀ - 2 * v_f) + (-12 * (s_f - s₀) + 6 * (v₀ + v_f)) * t := by
  filter_upwards [(memLp_diUnconstrainedFun s₀ s_f v₀ v_f).coeFn_toLp] with t ht
  exact congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) ht

/-- Unique characterization of `diUnconstrainedOptimalControl` by its a.e. affine formula. -/
theorem diUnconstrainedOptimalControl_def (s₀ s_f v₀ v_f : ℝ) :
    ∀ u : ControlSpace 1, u = diUnconstrainedOptimalControl s₀ s_f v₀ v_f ↔
      ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
        u t 0 = (6 * (s_f - s₀) - 4 * v₀ - 2 * v_f) +
          (-12 * (s_f - s₀) + 6 * (v₀ + v_f)) * t := by
  intro u; refine ⟨fun h ↦ h ▸ coeFn_diUnconstrainedOptimalControl s₀ s_f v₀ v_f, fun hu ↦ ?_⟩
  refine MeasureTheory.Lp.ext ?_
  filter_upwards [hu, coeFn_diUnconstrainedOptimalControl s₀ s_f v₀ v_f] with t h1 h2
  ext i; fin_cases i; exact h1.trans h2.symm

private lemma ae_uIoc_of_ae_Ioo {P : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), P t) :
    ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → P t := by
  rwa [← ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le zero_le_one,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

private lemma integral_affine_ab (a b c₀ c₁ : ℝ) :
    (∫ s in a..b, (c₀ + c₁ * s)) = c₀ * (b - a) + c₁ * ((b ^ 2 - a ^ 2) / 2) := by
  have hi : IntervalIntegrable (fun s : ℝ ↦ c₁ * s) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  rw [intervalIntegral.integral_add intervalIntegrable_const hi, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

private lemma integral_one_sub_mul_affine_zero_one (c₀ c₁ : ℝ) :
    (∫ s in (0 : ℝ)..1, (1 - s) * (c₀ + c₁ * s)) = c₀ / 2 + c₁ / 6 := by
  simp_rw [show ∀ s : ℝ, (1 - s) * (c₀ + c₁ * s) = (c₀ + (c₁ - c₀) * s) - c₁ * s ^ 2 from
    fun s ↦ by ring]
  have h1 : IntervalIntegrable (fun s : ℝ ↦ c₀ + (c₁ - c₀) * s) volume 0 1 :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun s : ℝ ↦ c₁ * s ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub h1 h2, integral_affine_ab,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num; ring

/-- The unconstrained optimal control `diUnconstrainedOptimalControl` belongs to $\mathcal{A}$. -/
theorem diUnconstrainedOptimalControl_mem_setA (s₀ s_f v₀ v_f : ℝ) :
    diUnconstrainedOptimalControl s₀ s_f v₀ v_f ∈
      setA (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
        (diBoundaryPhi s₀ s_f v₀ v_f) := by
  rw [mem_setA_di_iff]
  let c₀ : ℝ := 6 * (s_f - s₀) - 4 * v₀ - 2 * v_f
  let c₁ : ℝ := -12 * (s_f - s₀) + 6 * (v₀ + v_f)
  have hae := coeFn_diUnconstrainedOptimalControl s₀ s_f v₀ v_f
  refine ⟨by rw [intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_Ioo hae),
      integral_affine_ab 0 1 c₀ c₁]; dsimp only [c₀, c₁]; ring, ?_⟩
  have hc : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) 1 →
      (1 - s) * diUnconstrainedOptimalControl s₀ s_f v₀ v_f s 0 = (1 - s) * (c₀ + c₁ * s) := by
    filter_upwards [ae_uIoc_of_ae_Ioo hae] with s hs hmem; rw [hs hmem]
  rw [intervalIntegral.integral_congr_ae hc, integral_one_sub_mul_affine_zero_one c₀ c₁]
  dsimp only [c₀, c₁]; ring

/-- Minimum-norm and $L^2$ uniqueness theorem for `diUnconstrainedOptimalControl`: for every
$u \in \mathcal{A}$, $\|u^*\|_{L^2} \le \|u\|_{L^2}$, with equality iff $u = u^*$. -/
theorem diUnconstrainedOptimalControl_unique_min (s₀ s_f v₀ v_f : ℝ)
    {u : ControlSpace 1}
    (hu : u ∈ setA (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
      (diBoundaryPhi s₀ s_f v₀ v_f)) :
    ‖diUnconstrainedOptimalControl s₀ s_f v₀ v_f‖ ≤ ‖u‖ ∧
      (‖diUnconstrainedOptimalControl s₀ s_f v₀ v_f‖ = ‖u‖ ↔
        u = diUnconstrainedOptimalControl s₀ s_f v₀ v_f) := by
  let uStar := diUnconstrainedOptimalControl s₀ s_f v₀ v_f
  obtain ⟨hu1, hu2⟩ := (mem_setA_di_iff s₀ s_f v₀ v_f u).mp hu
  obtain ⟨hs1, hs2⟩ := (mem_setA_di_iff s₀ s_f v₀ v_f uStar).mp
    (diUnconstrainedOptimalControl_mem_setA s₀ s_f v₀ v_f)
  let c₀ : ℝ := 6 * (s_f - s₀) - 4 * v₀ - 2 * v_f
  let c₁ : ℝ := -12 * (s_f - s₀) + 6 * (v₀ + v_f)
  have h1s : ContinuousOn (fun s : ℝ ↦ 1 - s) (Set.Icc 0 1) :=
    (continuous_const.sub continuous_id).continuousOn
  have hdiff0 : (∫ s in (0 : ℝ)..1, (u s 0 - uStar s 0)) = 0 := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_control_coord u)
      (intervalIntegrable_control_coord uStar), hu1, hs1, sub_self]
  have hdiff1 : (∫ s in (0 : ℝ)..1, (1 - s) * (u s 0 - uStar s 0)) = 0 := by
    rw [show (fun s ↦ (1 - s) * (u s 0 - uStar s 0)) =
        fun s ↦ (1 - s) * u s 0 - (1 - s) * uStar s 0 from funext fun s ↦ mul_sub _ _ _,
      intervalIntegral.integral_sub (intervalIntegrable_cont_mul_control h1s u)
        (intervalIntegrable_cont_mul_control h1s uStar), hu2, hs2, sub_self]
  have horth : ⟪uStar, u - uStar⟫_ℝ = 0 := by
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun t ↦ ⟪uStar t, (u - uStar) t⟫_ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun t ↦ (c₀ + c₁) * (u t 0 - uStar t 0) - c₁ * ((1 - t) * (u t 0 - uStar t 0)) := by
      filter_upwards [coeFn_diUnconstrainedOptimalControl s₀ s_f v₀ v_f,
        Lp.coeFn_sub u uStar] with t hst hsub
      have hsub0 : (u - uStar) t 0 = u t 0 - uStar t 0 := by
        simpa [Pi.sub_apply, PiLp.sub_apply] using
          congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) hsub
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_one]
      change ((u - uStar) t 0) * (uStar t 0) = _
      have hst' : uStar t 0 = c₀ + c₁ * t := hst
      rw [hsub0, hst']; ring
    rw [integral_congr_ae hae, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hi1 := ((intervalIntegrable_control_coord u).sub
      (intervalIntegrable_control_coord uStar)).const_mul (c₀ + c₁)
    have hi2 := (((intervalIntegrable_cont_mul_control h1s u).sub
      (intervalIntegrable_cont_mul_control h1s uStar)).congr
        fun s _ ↦ (mul_sub (1 - s) (u s 0) (uStar s 0)).symm).const_mul c₁
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hdiff0, hdiff1, mul_zero, mul_zero, sub_self]
  have hpyth : ‖u‖ ^ 2 = ‖uStar‖ ^ 2 + ‖u - uStar‖ ^ 2 := by
    conv_lhs => rw [(add_sub_cancel uStar u).symm]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖u - uStar‖]),
    ⟨fun heq ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by linarith [congrArg (fun x : ℝ ↦ x ^ 2) heq, hpyth]))), fun h ↦ by rw [h]⟩⟩

/-- Superfluous control bound for $a \ge 4$ on the example $(s_0, s_f, v_0, v_f) = (0, 0, 1, 0)$:
the unconstrained optimal control $u^*(t) = -4 + 6t$ a.e. lies in $\mathcal{A} \cap \mathcal{B}_a$
and uniquely minimizes $\frac{1}{2}\|u\|_{L^2}^2$ over $\mathcal{A} \cap \mathcal{B}_a$ and over
all of $\mathcal{A}$. -/
theorem di_example_a_ge_four_optimal {a : ℝ} (ha : 4 ≤ a) :
    let uStar := diUnconstrainedOptimalControl 0 0 1 0
    let A_set := setA (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
      (diBoundaryPhi 0 0 1 0)
    (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), uStar t 0 = -4 + 6 * t) ∧
    uStar ∈ A_set ∩ symmBox a ∧
    (∀ u ∈ A_set, (1 / 2 : ℝ) * ‖uStar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 ∧
      ((1 / 2 : ℝ) * ‖uStar‖ ^ 2 = (1 / 2 : ℝ) * ‖u‖ ^ 2 ↔ u = uStar)) ∧
    (∀ u ∈ A_set ∩ symmBox a, (1 / 2 : ℝ) * ‖uStar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 ∧
      ((1 / 2 : ℝ) * ‖uStar‖ ^ 2 = (1 / 2 : ℝ) * ‖u‖ ^ 2 ↔ u = uStar)) := by
  intro uStar A_set
  have hae : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), uStar t 0 = -4 + 6 * t := by
    filter_upwards [coeFn_diUnconstrainedOptimalControl 0 0 1 0] with t ht; rw [ht]; ring
  have hmemB : uStar ∈ symmBox a := by
    rw [mem_symmBox_iff]
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht htIoo i
    rw [Subsingleton.elim i 0, ht]; exact ⟨by linarith [htIoo.1], by linarith [htIoo.2]⟩
  have hall : ∀ u ∈ A_set, (1 / 2 : ℝ) * ‖uStar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 ∧
      ((1 / 2 : ℝ) * ‖uStar‖ ^ 2 = (1 / 2 : ℝ) * ‖u‖ ^ 2 ↔ u = uStar) := fun u hu ↦ by
    obtain ⟨hle, heq_iff⟩ := diUnconstrainedOptimalControl_unique_min 0 0 1 0 hu
    have hsq_le : ‖uStar‖ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    exact ⟨by linarith, ⟨fun h ↦ heq_iff.mp ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith)), fun h ↦ by rw [h]⟩⟩
  exact ⟨hae, ⟨diUnconstrainedOptimalControl_mem_setA 0 0 1 0, hmemB⟩, hall,
    fun u hu ↦ hall u hu.1⟩

end UnconstrainedAndSuperfluousBound

/-! ### 3. Repaired Corollaries 1 (`cor:crit_DI`) and 2 (`cor: infeas_DI`) -/

section BangBangCorollaries

private lemma isControllable_replicateCol_di :
    Matrix.IsControllable doubleIntegratorA
      (Matrix.replicateCol (Fin 1) (fun k ↦ doubleIntegratorB k 0)) := by
  have heq : Matrix.replicateCol (Fin 1) (fun k ↦ doubleIntegratorB k 0) = doubleIntegratorB := by
    ext k j; fin_cases j; rfl
  rw [heq]; exact isControllable_doubleIntegrator

private lemma is_const_on_unitIcc {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f 0 (Set.Icc (0 : ℝ) 1) t)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : f t = f 1 :=
  (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableWithinAt)
    (fun s hs ↦ by
      rw [(hf s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
      ext; simp) ht (Set.right_mem_Icc.mpr zero_le_one)

private lemma adjointSolution_doubleIntegrator_affine {lmd : ℝ → Fin 2 → ℝ}
    (hlmd : IsAdjointSolution (fun _ ↦ doubleIntegratorA) lmd) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (doubleIntegratorBᵀ *ᵥ lmd t) 0 = lmd t 1 ∧ lmd t 1 = (1 - t) * lmd 1 0 + lmd 1 1 := by
  obtain ⟨_, hlmd_deriv⟩ := (isAdjointSolution_iff _ lmd).mp hlmd
  have hf₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ lmd s 0) 0 (Set.Icc (0 : ℝ) 1) t := fun t ht ↦
    (hasDerivWithinAt_pi.mp (hlmd_deriv t ht) 0).congr_deriv
      (by simp [Matrix.mulVec, dotProduct, doubleIntegratorA_apply])
  have hf₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ lmd s 1 + s * lmd s 0) 0 (Set.Icc (0 : ℝ) 1) t := fun t ht ↦
    ((hasDerivWithinAt_pi.mp (hlmd_deriv t ht) 1).add
      ((hasDerivWithinAt_id t _).mul (hasDerivWithinAt_pi.mp (hlmd_deriv t ht) 0))).congr_deriv
      (by simp [Matrix.mulVec, dotProduct, doubleIntegratorA_apply])
  intro t ht
  have h0 : lmd t 0 = lmd 1 0 := is_const_on_unitIcc hf₀ ht
  have h1 : lmd t 1 + t * lmd t 0 = lmd 1 1 + 1 * lmd 1 0 := is_const_on_unitIcc hf₁ ht
  rw [h0] at h1
  exact ⟨by simp [Matrix.mulVec, dotProduct, doubleIntegratorB_apply], by linarith⟩

private lemma ae_ne_point (x : ℝ) : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), t ≠ x := by
  have hfin : ({t : ℝ | t = x}).Finite := (Set.finite_singleton x).subset fun _ ht ↦ ht
  exact ae_restrict_of_ae (ae_iff.mpr (by simpa only [not_not] using hfin.measure_zero volume))

private lemma adjoint_terminal_coeffs_ne_zero {lmd : ℝ → Fin 2 → ℝ}
    (hlmd_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, lmd t ≠ 0) :
    -lmd 1 0 ≠ 0 ∨ lmd 1 0 + lmd 1 1 ≠ 0 := by
  by_contra hboth; push Not at hboth
  refine hlmd_ne 1 (Set.right_mem_Icc.mpr zero_le_one) ?_
  ext i; fin_cases i <;> simp <;> linarith [hboth.1, hboth.2]

private lemma affine_sign_switch_ae {c₁ c₀ : ℝ} (hc : c₁ ≠ 0 ∨ c₀ ≠ 0) (M : ℝ) :
    ∃ (σ t_c : ℝ), (σ = 1 ∨ σ = -1) ∧ t_c ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        (if c₁ * t + c₀ ≤ 0 then M else -M) = if t < t_c then σ * M else -σ * M := by
  by_cases hc1 : c₁ = 0
  · rcases lt_or_gt_of_ne (hc.resolve_left (not_not.mpr hc1)) with hneg | hpos
    · refine ⟨1, 1, Or.inl rfl, ⟨zero_le_one, le_rfl⟩, ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simp only [hc1, zero_mul, zero_add, hneg.le, ht.2, ↓reduceIte, one_mul]
    · refine ⟨-1, 1, Or.inr rfl, ⟨zero_le_one, le_rfl⟩, ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simp only [hc1, zero_mul, zero_add, not_le.mpr hpos, ht.2, ↓reduceIte, neg_one_mul]
  · let r₀ : ℝ := -c₀ / c₁
    let t_c : ℝ := min 1 (max 0 r₀)
    let σ : ℝ := if 0 < c₁ then 1 else -1
    have hσ : σ = 1 ∨ σ = -1 := by dsimp only [σ]; split_ifs <;> simp
    have ht_lt_iff : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t < t_c ↔ t < r₀ := fun t ht ↦ by
      dsimp only [t_c]; rw [lt_min_iff, lt_max_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.resolve_left (not_lt.mpr ht.1.le), fun h ↦ ⟨ht.2, Or.inr h⟩⟩
    have hr : r₀ * c₁ = -c₀ := div_mul_cancel₀ (-c₀) hc1
    refine ⟨σ, t_c, hσ, ⟨le_min zero_le_one (le_max_left 0 r₀), min_le_left 1 _⟩, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_ne_point r₀] with t ht hne
    rcases lt_or_gt_of_ne hc1 with hneg | hpos <;> by_cases htr : t < r₀
    · have hgt : 0 < c₁ * t + c₀ := by linarith [mul_lt_mul_of_neg_right htr hneg]
      simp only [not_le.mpr hgt, (ht_lt_iff t ht).mpr htr, σ, not_lt.mpr hneg.le, ↓reduceIte]
      ring
    · have hlt : c₁ * t + c₀ < 0 := by
        linarith [mul_lt_mul_of_neg_right (lt_of_le_of_ne (not_lt.mp htr) hne.symm) hneg]
      simp only [hlt.le, mt (ht_lt_iff t ht).mp htr, σ, not_lt.mpr hneg.le, ↓reduceIte]; ring
    · have hlt : c₁ * t + c₀ < 0 := by linarith [mul_lt_mul_of_pos_right htr hpos]
      simp only [hlt.le, (ht_lt_iff t ht).mpr htr, σ, hpos, ↓reduceIte]; ring
    · have hgt : 0 < c₁ * t + c₀ := by
        linarith [mul_lt_mul_of_pos_right (lt_of_le_of_ne (not_lt.mp htr) hne.symm) hpos]
      simp only [not_le.mpr hgt, mt (ht_lt_iff t ht).mp htr, σ, hpos, ↓reduceIte]; ring

/-- **Single-switch bang-bang property of critically feasible double-integrator controls**: every
critically feasible control $u_c$ for Problem~(PDI) is bang-bang with at most one switch on
$[0, 1]$ and initial sign $\sigma \in \{1, -1\}$. -/
theorem di_criticallyFeasible_bangBang_atMostOneSwitch {s₀ s_f v₀ v_f a_c : ℝ}
    {u_c : ControlSpace 1}
    (hu_c : IsCriticallyFeasible (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
      (diBoundaryPhi s₀ s_f v₀ v_f) a_c u_c) :
    ∃ (σ t_c : ℝ), (σ = 1 ∨ σ = -1) ∧ t_c ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
        u_c t 0 = if t < t_c then σ * a_c else -σ * a_c := by
  obtain ⟨rfl, _, _⟩ := (isCriticallyFeasible_iff _ _ _ a_c u_c).mp hu_c
  obtain ⟨lmd, hlmd_sol, hlmd_ne, _, hbang⟩ :=
    criticallyFeasible_bangBang_ae_lti doubleIntegratorA doubleIntegratorB (by decide) hu_c 0
      isControllable_replicateCol_di
  have haff := adjointSolution_doubleIntegrator_affine hlmd_sol
  obtain ⟨σ, t_c, hσ, htc, hsw⟩ := affine_sign_switch_ae
    (adjoint_terminal_coeffs_ne_zero hlmd_ne)
    (criticalBound (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
      (diBoundaryPhi s₀ s_f v₀ v_f))
  refine ⟨σ, t_c, hσ, htc, ?_⟩
  filter_upwards [hbang, hsw, ae_restrict_mem measurableSet_Ioo] with t hb hs htIoo
  obtain ⟨hb0, hl1⟩ := haff t (Ioo_subset_Icc_self htIoo)
  rw [hb, show (doubleIntegratorBᵀ *ᵥ lmd t) 0 = (-lmd 1 0) * t + (lmd 1 0 + lmd 1 1) from
    by rw [hb0, hl1]; ring, hs]

/-- **Single-switch bang-bang property of infeasible double-integrator best approximation
controls**: when Problem~(PDI) is infeasible at symmetric bound $a$, for any best approximation
pair $(u_{\mathcal{A}}, u_{\mathcal{B}})$, the box control $u_{\mathcal{B}}$ is bang-bang with at
most one switch on $[0, 1]$ and initial sign $\sigma \in \{1, -1\}$. -/
theorem di_bestApprox_bangBang_atMostOneSwitch {s₀ s_f v₀ v_f a : ℝ}
    {uA uB : ControlSpace 1}
    (hInfeas : ¬ IsFeasible (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
      (diBoundaryPhi s₀ s_f v₀ v_f) (fun _ _ ↦ -a) (fun _ _ ↦ a))
    (hBest : IsBestApproxPair (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
      (diBoundaryPhi s₀ s_f v₀ v_f) (fun _ _ ↦ -a) (fun _ _ ↦ a) uA uB) :
    ∃ (σ t_s : ℝ), (σ = 1 ∨ σ = -1) ∧ t_s ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
        uB t 0 = if t < t_s then σ * a else -σ * a := by
  obtain ⟨lmd, hlmd_sol, hlmd_ne, hgap_ae, _, hbang⟩ :=
    bestApprox_bangBang_ae_lti (i := 0) continuousOn_const continuousOn_const hInfeas hBest
      isControllable_replicateCol_di
  have haff := adjointSolution_doubleIntegrator_affine hlmd_sol
  obtain ⟨σ, t_s, hσ, hts, hsw⟩ :=
    affine_sign_switch_ae (adjoint_terminal_coeffs_ne_zero hlmd_ne) a
  refine ⟨σ, t_s, hσ, hts, ?_⟩
  filter_upwards [hbang, hgap_ae, hsw, ae_restrict_mem measurableSet_Ioo]
    with t hb hg hs htIoo
  obtain ⟨hb0, hl1⟩ := haff t (Ioo_subset_Icc_self htIoo)
  have hiff : (0 ≤ -(doubleIntegratorBᵀ *ᵥ lmd t) 0) ↔
      (-lmd 1 0) * t + (lmd 1 0 + lmd 1 1) ≤ 0 := by
    rw [hb0, hl1]; constructor <;> intro h <;> linarith
  rw [hb, hg 0]
  by_cases hle : (-lmd 1 0) * t + (lmd 1 0 + lmd 1 1) ≤ 0
  · simpa only [hiff.mpr hle, ↓reduceIte] using (by simpa only [hle, ↓reduceIte] using hs)
  · simpa only [mt hiff.mp hle, ↓reduceIte] using (by simpa only [hle, ↓reduceIte] using hs)

end BangBangCorollaries

/-! ### 4. Full Repaired Theorem 5 (`control_crit`) and Remark 5 (`control_crit_ex`) -/

section FullCriticalSolution

/-- Critical switching-time quadratic polynomial
$Q(t) = (v_f - v_0) t^2 + 2(s_f - s_0 - v_f) t + \frac{v_0 + v_f}{2} - (s_f - s_0)$ for
Problem~(PDI). -/
def diCriticalQuadratic (s₀ s_f v₀ v_f t : ℝ) : ℝ :=
  (v_f - v₀) * t ^ 2 + 2 * (s_f - s₀ - v_f) * t + (v₀ + v_f) / 2 - (s_f - s₀)

/-- Definitional formula for `diCriticalQuadratic`. -/
theorem diCriticalQuadratic_def (s₀ s_f v₀ v_f : ℝ) : diCriticalQuadratic s₀ s_f v₀ v_f =
    fun t ↦ (v_f - v₀) * t ^ 2 + 2 * (s_f - s₀ - v_f) * t + (v₀ + v_f) / 2 - (s_f - s₀) := by rfl

/-- Pointwise evaluation of `diCriticalQuadratic`. -/
@[simp, grind =] theorem diCriticalQuadratic_apply (s₀ s_f v₀ v_f t : ℝ) :
    diCriticalQuadratic s₀ s_f v₀ v_f t =
      (v_f - v₀) * t ^ 2 + 2 * (s_f - s₀ - v_f) * t + (v₀ + v_f) / 2 - (s_f - s₀) := by rfl

private lemma memLp_diPiecewise (r t_c : ℝ) :
    MemLp (fun t ↦ scalarToEuc1 (if t < t_c then r else -r)) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  memLp_scalar_of_bound (Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const) (M := |r|) fun _ _ ↦ by split_ifs <;> simp

/-- Piecewise-constant bang-bang control $u(t) = r$ for $t < t_c$ and $u(t) = -r$ for $t \ge t_c$
in $L^2((0, 1); \mathbb{R}^1)$. -/
def diPiecewiseControl (r t_c : ℝ) : ControlSpace 1 :=
  (memLp_diPiecewise r t_c).toLp (fun t ↦ scalarToEuc1 (if t < t_c then r else -r))

/-- Almost-everywhere pointwise formula for `diPiecewiseControl`. -/
theorem coeFn_diPiecewiseControl (r t_c : ℝ) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      diPiecewiseControl r t_c t 0 = if t < t_c then r else -r := by
  filter_upwards [(memLp_diPiecewise r t_c).coeFn_toLp] with t ht
  exact congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) ht

/-- Unique characterization of `diPiecewiseControl` by its a.e. piecewise-constant formula. -/
theorem diPiecewiseControl_def (r t_c : ℝ) :
    ∀ u : ControlSpace 1, u = diPiecewiseControl r t_c ↔
      ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
        u t 0 = if t < t_c then r else -r := by
  intro u; refine ⟨fun h ↦ h ▸ coeFn_diPiecewiseControl r t_c, fun hu ↦ ?_⟩
  refine MeasureTheory.Lp.ext ?_
  filter_upwards [hu, coeFn_diPiecewiseControl r t_c] with t h1 h2
  ext i; fin_cases i; exact h1.trans h2.symm

private lemma diPiecewiseControl_mem_symmBox (r t_c : ℝ) :
    diPiecewiseControl r t_c ∈ symmBox |r| := by
  rw [mem_symmBox_iff]
  filter_upwards [coeFn_diPiecewiseControl r t_c] with t ht i
  rw [Subsingleton.elim i 0, ht]; split_ifs
  · exact ⟨neg_abs_le r, le_abs_self r⟩
  · exact ⟨by linarith [le_abs_self r], by linarith [neg_abs_le r]⟩

private lemma diPiecewiseControl_moments {r t_c : ℝ} (ht_c : t_c ∈ Set.Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..1, diPiecewiseControl r t_c s 0) = r * (2 * t_c - 1) ∧
    (∫ s in (0 : ℝ)..1, (1 - s) * diPiecewiseControl r t_c s 0) =
      r * (-t_c ^ 2 + 2 * t_c - 1 / 2) := by
  let f : ℝ → ℝ := fun s ↦ if s < t_c then r else -r
  have hae := ae_uIoc_of_ae_Ioo (coeFn_diPiecewiseControl r t_c)
  have hf_int : ∀ a b : ℝ, a ≤ b → IntervalIntegrable f volume a b := fun a b hab ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hmeas : Measurable f := Measurable.ite
      (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
    have _ : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := ⟨by simp⟩
    exact (MemLp.of_bound hmeas.aestronglyMeasurable |r|
      (Eventually.of_forall fun s ↦ by dsimp [f]; split_ifs <;> simp)).integrable one_le_two
  have hg_int : ∀ a b : ℝ, a ≤ b →
      IntervalIntegrable (fun s ↦ (1 - s) * f s) volume a b := fun a b hab ↦ by
    simpa only [smul_eq_mul] using (hf_int a b hab).continuousOn_smul
      (f := fun s : ℝ ↦ 1 - s) (continuous_const.sub continuous_id).continuousOn
  have hae_lt : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 t_c → f s = r := by
    rw [Set.uIoc_of_le ht_c.1, ← ae_restrict_iff' measurableSet_Ioc,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; simp only [f, hs.2, ↓reduceIte]
  have hae_ge : ∀ᵐ s ∂volume, s ∈ Set.uIoc t_c 1 → f s = -r := by
    rw [Set.uIoc_of_le ht_c.2, ← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp only [f, not_lt.mpr hs.1.le, ↓reduceIte]
  have hg1 : (∫ s in (0 : ℝ)..t_c, (1 - s) * f s) = r * (t_c - t_c ^ 2 / 2) := by
    have hc : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 t_c → (1 - s) * f s = r + (-r) * s := by
      filter_upwards [hae_lt] with s hs hm; rw [hs hm]; ring
    rw [intervalIntegral.integral_congr_ae hc, integral_affine_ab]; ring
  have hg2 : (∫ s in t_c..1, (1 - s) * f s) = -r * ((1 - t_c) ^ 2 / 2) := by
    have hc : ∀ᵐ s ∂volume, s ∈ Set.uIoc t_c 1 → (1 - s) * f s = (-r) + r * s := by
      filter_upwards [hae_ge] with s hs hm; rw [hs hm]; ring
    rw [intervalIntegral.integral_congr_ae hc, integral_affine_ab]; ring
  refine ⟨by
    rw [intervalIntegral.integral_congr_ae hae,
      ← intervalIntegral.integral_add_adjacent_intervals (hf_int 0 t_c ht_c.1)
        (hf_int t_c 1 ht_c.2),
      intervalIntegral.integral_congr_ae hae_lt, intervalIntegral.integral_congr_ae hae_ge,
      intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
    ring, ?_⟩
  have hae_g : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) 1 →
      (1 - s) * diPiecewiseControl r t_c s 0 = (1 - s) * f s := by
    filter_upwards [hae] with s hs hmem; rw [hs hmem]
  rw [intervalIntegral.integral_congr_ae hae_g,
    ← intervalIntegral.integral_add_adjacent_intervals (hg_int 0 t_c ht_c.1)
      (hg_int t_c 1 ht_c.2), hg1, hg2]
  ring

private lemma integral_abs_sub_Ioo {t_c : ℝ} (ht_c : t_c ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..1, |t_c - s|) = (t_c ^ 2 + (1 - t_c) ^ 2) / 2 := by
  have hc : Continuous (fun s : ℝ ↦ |t_c - s|) := (continuous_const.sub continuous_id).abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 t_c) (hc.intervalIntegrable t_c 1)]
  have hcongr1 : Set.EqOn (fun s ↦ |t_c - s|) (fun s ↦ t_c + (-1) * s) (Set.uIcc 0 t_c) :=
    fun s hs ↦ by
      rw [Set.uIcc_of_le ht_c.1.le] at hs; change |t_c - s| = t_c + (-1) * s
      rw [abs_of_nonneg (by linarith [hs.2])]; ring
  have hcongr2 : Set.EqOn (fun s ↦ |t_c - s|) (fun s ↦ (-t_c) + 1 * s) (Set.uIcc t_c 1) :=
    fun s hs ↦ by
      rw [Set.uIcc_of_le ht_c.2.le] at hs; change |t_c - s| = (-t_c) + 1 * s
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.1])]; ring
  rw [intervalIntegral.integral_congr hcongr1, intervalIntegral.integral_congr hcongr2,
    integral_affine_ab, integral_affine_ab]
  ring

private lemma sign_of_real (x : ℝ) :
    let σ := if 0 ≤ x then (1 : ℝ) else -1
    σ * x = |x| ∧ |σ| = 1 ∧ σ * σ = 1 := by
  intro σ
  refine ⟨?_, by dsimp only [σ]; split_ifs <;> norm_num,
    by dsimp only [σ]; split_ifs <;> norm_num⟩
  dsimp only [σ]; split_ifs with hx
  · rw [one_mul, abs_of_nonneg hx]
  · push Not at hx; rw [neg_one_mul, abs_of_neg hx]

private lemma criticalBound_di_eq_of_mem_and_lower {s₀ s_f v₀ v_f b : ℝ} {u_c : ControlSpace 1}
    (hb : 0 ≤ b)
    (hu_cA : u_c ∈ setA (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
      (diBoundaryPhi s₀ s_f v₀ v_f))
    (hu_cB : u_c ∈ symmBox b)
    (hbound : ∀ {a : ℝ}, 0 ≤ a →
      (setA (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
        (diBoundaryPhi s₀ s_f v₀ v_f) ∩ symmBox a).Nonempty → b ≤ a) :
    criticalBound (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
      (diBoundaryPhi s₀ s_f v₀ v_f) = b ∧
    IsCriticallyFeasible (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
      (diBoundaryPhi s₀ s_f v₀ v_f) b u_c := by
  have hac : criticalBound (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
      (diBoundaryPhi s₀ s_f v₀ v_f) = b := by
    rw [criticalBound_def]
    exact le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hb, u_c, hu_cA, hu_cB⟩)
      (le_csInf ⟨b, hb, u_c, hu_cA, hu_cB⟩ fun a ha ↦ hbound ha.1 ha.2)
  exact ⟨hac, (isCriticallyFeasible_iff _ _ _ b u_c).mpr ⟨hac.symm, hu_cA, hu_cB⟩⟩

private lemma dual_certificate_interior {s₀ s_f v₀ v_f r t_c : ℝ}
    (ht_c : t_c ∈ Set.Ioo (0 : ℝ) 1)
    (hu_cA : diPiecewiseControl r t_c ∈
      setA (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
        (diBoundaryPhi s₀ s_f v₀ v_f)) :
    criticalBound (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
      (diBoundaryPhi s₀ s_f v₀ v_f) = |r| ∧
    IsCriticallyFeasible (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
      (diBoundaryPhi s₀ s_f v₀ v_f) |r| (diPiecewiseControl r t_c) ∧
    ∀ u ∈ setA (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
        (diBoundaryPhi s₀ s_f v₀ v_f) ∩ symmBox |r|,
      u = diPiecewiseControl r t_c := by
  have _ := isFiniteMeasure_unitIoo_di
  let A_set := setA (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
    (diBoundaryPhi s₀ s_f v₀ v_f)
  let u_c := diPiecewiseControl r t_c
  let σ : ℝ := if 0 ≤ r then 1 else -1
  obtain ⟨hσ_r, hσ_abs, hσ_sq⟩ := sign_of_real r
  have htcs_cont : ContinuousOn (fun s : ℝ ↦ t_c - s) (Set.Icc 0 1) :=
    (continuous_const.sub continuous_id).continuousOn
  have habs_int : IntervalIntegrable (fun s ↦ |t_c - s|) volume 0 1 :=
    (continuous_const.sub continuous_id).abs.intervalIntegrable 0 1
  have hpair_eq : ∀ u ∈ A_set,
      (∫ s in (0 : ℝ)..1, (t_c - s) * u s 0) = ∫ s in (0 : ℝ)..1, (t_c - s) * u_c s 0 := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := (mem_setA_di_iff s₀ s_f v₀ v_f u).mp hu
    obtain ⟨hc1, hc2⟩ := (mem_setA_di_iff s₀ s_f v₀ v_f u_c).mp hu_cA
    have hlin : ∀ w : ControlSpace 1, (∫ s in (0 : ℝ)..1, (t_c - s) * w s 0) =
        (t_c - 1) * (∫ s in (0 : ℝ)..1, w s 0) + ∫ s in (0 : ℝ)..1, (1 - s) * w s 0 := fun w ↦ by
      rw [show (fun s : ℝ ↦ (t_c - s) * w s 0) =
          fun s ↦ (t_c - 1) * w s 0 + (1 - s) * w s 0 from funext fun s ↦ by ring,
        intervalIntegral.integral_add ((intervalIntegrable_control_coord w).const_mul (t_c - 1))
          (intervalIntegrable_cont_mul_control (g := fun s : ℝ ↦ 1 - s)
            (continuous_const.sub continuous_id).continuousOn w),
        intervalIntegral.integral_const_mul]
    rw [hlin u, hlin u_c, hu1, hu2, hc1, hc2]
  have huc_eval : (∫ s in (0 : ℝ)..1, σ * ((t_c - s) * u_c s 0)) =
      |r| * ∫ s in (0 : ℝ)..1, |t_c - s| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_uIoc_of_ae_Ioo (coeFn_diPiecewiseControl r t_c),
      ae_uIoc_of_ae_Ioo (ae_ne_point t_c)] with s hs hne hmem
    rw [hs hmem]
    by_cases hlt : s < t_c
    · simp only [hlt, ↓reduceIte, abs_of_nonneg (by linarith : 0 ≤ t_c - s), ← hσ_r]; ring
    · have hgt : t_c < s := lt_of_le_of_ne (not_lt.mp hlt) (hne hmem).symm
      simp only [hlt, ↓reduceIte, abs_of_neg (by linarith : t_c - s < 0), ← hσ_r]; ring
  have hint_pos : 0 < ∫ s in (0 : ℝ)..1, |t_c - s| := by
    rw [integral_abs_sub_Ioo ht_c]; nlinarith [ht_c.1, ht_c.2]
  have hpt_le : ∀ {a : ℝ} {u : ControlSpace 1}, u ∈ symmBox a →
      ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1), σ * ((t_c - s) * u s 0) ≤ a * |t_c - s| := by
    intro a u huB
    filter_upwards [(mem_symmBox_iff a u).mp huB] with s hs
    calc σ * ((t_c - s) * u s 0) ≤ |σ * ((t_c - s) * u s 0)| := le_abs_self _
      _ = |t_c - s| * |u s 0| := by rw [abs_mul, abs_mul, hσ_abs, one_mul]
      _ ≤ a * |t_c - s| := by
          rw [mul_comm a]; exact mul_le_mul_of_nonneg_left (abs_le.mpr (hs 0)) (abs_nonneg _)
  have hbound : ∀ {a : ℝ}, 0 ≤ a → (A_set ∩ symmBox a).Nonempty → |r| ≤ a := by
    rintro a _ ⟨u, huA, huB⟩
    have h1 : |r| * (∫ s in (0 : ℝ)..1, |t_c - s|) =
        ∫ s in (0 : ℝ)..1, σ * ((t_c - s) * u s 0) := by
      rw [← huc_eval, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hpair_eq u huA]
    have h2 : (∫ s in (0 : ℝ)..1, σ * ((t_c - s) * u s 0)) ≤
        a * ∫ s in (0 : ℝ)..1, |t_c - s| := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
          ((intervalIntegrable_cont_mul_control htcs_cont u).const_mul σ))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (habs_int.const_mul a))
        (hpt_le huB)
    nlinarith
  obtain ⟨hac_eq, hcrit⟩ := criticalBound_di_eq_of_mem_and_lower (abs_nonneg r) hu_cA
    (diPiecewiseControl_mem_symmBox r t_c) hbound
  refine ⟨hac_eq, hcrit, fun u ⟨huA, huB⟩ ↦ ?_⟩
  have hint1 := habs_int.const_mul |r|
  have hint2 := (intervalIntegrable_cont_mul_control htcs_cont u).const_mul σ
  have hdiff_int0 : ∫ s in Set.Ioo (0 : ℝ) 1,
      (|r| * |t_c - s| - σ * ((t_c - s) * u s 0)) = 0 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
      ← huc_eval, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hpair_eq u huA, sub_self]
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun s ↦ |r| * |t_c - s| - σ * ((t_c - s) * u s 0) := by
    filter_upwards [hpt_le huB] with s hs; exact sub_nonneg.mpr hs
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn
    (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint1).sub
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint2))).mp hdiff_int0
  rw [diPiecewiseControl_def]
  filter_upwards [hae0, ae_ne_point t_c] with s hs0 hs_ne
  have hs0' : |r| * |t_c - s| - σ * ((t_c - s) * u s 0) = 0 := hs0
  have hcancel : ∀ (c d : ℝ), c ≠ 0 → c * d = 0 → d = 0 := fun _ _ hc h ↦
    (mul_eq_zero.mp h).resolve_left hc
  by_cases hlt : s < t_c
  · have hpos : 0 < t_c - s := by linarith
    rw [abs_of_pos hpos] at hs0'
    have h1 : σ * u s 0 = |r| := by
      linarith [hcancel (t_c - s) (|r| - σ * u s 0) hpos.ne' (by linarith)]
    simp only [hlt, ↓reduceIte, show u s 0 = r from by
      calc u s 0 = σ * (σ * u s 0) := by rw [← mul_assoc, hσ_sq, one_mul]
        _ = r := by rw [h1, ← hσ_r, ← mul_assoc, hσ_sq, one_mul]]
  · have hneg : t_c - s < 0 := by linarith [lt_of_le_of_ne (not_lt.mp hlt) hs_ne.symm]
    rw [abs_of_neg hneg] at hs0'
    have h1 : σ * u s 0 = -|r| := by
      linarith [hcancel (t_c - s) (|r| + σ * u s 0) hneg.ne (by linarith)]
    simp only [hlt, ↓reduceIte, show u s 0 = -r from by
      calc u s 0 = σ * (σ * u s 0) := by rw [← mul_assoc, hσ_sq, one_mul]
        _ = -r := by rw [h1, mul_neg, ← hσ_r, ← mul_assoc, hσ_sq, one_mul]]

/-- **Full critically feasible double-integrator solution for unequal boundary velocities and
interior switch**: when $s_f - s_0 \neq (v_0 + v_f) / 2$ and $v_0 \neq v_f$, there exists a unique
switching time $t_c \in (0, 1)$ solving `diCriticalQuadratic s₀ s_f v₀ v_f t_c = 0`; moreover
$2 t_c - 1 \neq 0$, and with $r = (v_f - v_0) / (2 t_c - 1)$, `criticalBound = |r|` and
`diPiecewiseControl r t_c` is the unique control in $\mathcal{A} \cap \mathcal{B}_{|r|}$. -/
theorem di_critical_case_ai {s₀ s_f v₀ v_f : ℝ}
    (hneq_s : s_f - s₀ ≠ (v₀ + v_f) / 2) (hneq_v : v₀ ≠ v_f) :
    ∃! t_c : ℝ, t_c ∈ Set.Ioo (0 : ℝ) 1 ∧ diCriticalQuadratic s₀ s_f v₀ v_f t_c = 0 ∧
      2 * t_c - 1 ≠ 0 ∧
      let r := (v_f - v₀) / (2 * t_c - 1)
      criticalBound (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
        (diBoundaryPhi s₀ s_f v₀ v_f) = |r| ∧
      IsCriticallyFeasible (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
        (diBoundaryPhi s₀ s_f v₀ v_f) |r| (diPiecewiseControl r t_c) ∧
      ∀ u ∈ setA (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
          (diBoundaryPhi s₀ s_f v₀ v_f) ∩ symmBox |r|,
        u = diPiecewiseControl r t_c := by
  let Q : ℝ → ℝ := diCriticalQuadratic s₀ s_f v₀ v_f
  let Δ : ℝ := s_f - s₀ - (v₀ + v_f) / 2
  have hΔ_ne : Δ ≠ 0 := sub_ne_zero.mpr hneq_s
  have hv_ne : v_f - v₀ ≠ 0 := sub_ne_zero.mpr hneq_v.symm
  have hQ0 : Q 0 = -Δ := by simp only [Q, Δ, diCriticalQuadratic_apply]; ring
  have hQ1 : Q 1 = Δ := by simp only [Q, Δ, diCriticalQuadratic_apply]; ring
  have hQ_cont : ContinuousOn Q (Set.Icc (0 : ℝ) 1) := by
    dsimp only [Q]; rw [diCriticalQuadratic_def]
    exact (((continuous_const.mul (continuous_pow 2)).add
      (continuous_const.mul continuous_id)).add continuous_const).sub continuous_const
      |>.continuousOn
  obtain ⟨t_c, ht_c, hQt_c⟩ : ∃ t_c ∈ Set.Ioo (0 : ℝ) 1, Q t_c = 0 := by
    rcases lt_or_gt_of_ne hΔ_ne with hneg | hpos
    · exact intermediate_value_Ioo' zero_le_one hQ_cont
        (by rw [hQ1, hQ0]; exact ⟨hneg, by linarith⟩)
    · exact intermediate_value_Ioo zero_le_one hQ_cont
        (by rw [hQ0, hQ1]; exact ⟨by linarith, hpos⟩)
  have hroot_unique : ∀ t' ∈ Set.Ioo (0 : ℝ) 1, Q t' = 0 → t' = t_c := by
    intro t' ht' hQt'
    by_contra hne
    have hdiff : Q t_c - Q t' = 0 := by rw [hQt_c, hQt', sub_self]
    have h1 : Q t_c = 0 := hQt_c
    simp only [Q, diCriticalQuadratic_apply] at hdiff h1
    have hlin : (v_f - v₀) * (t_c + t') + 2 * (s_f - s₀ - v_f) = 0 :=
      (mul_eq_zero.mp (show (t_c - t') * ((v_f - v₀) * (t_c + t') + 2 * (s_f - s₀ - v_f)) = 0
        by linarith)).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
    have hvieta : (v_f - v₀) * (t_c * t' + (1 - t_c) * (1 - t')) = 0 := by
      calc (v_f - v₀) * (t_c * t' + (1 - t_c) * (1 - t'))
          = -2 * ((v_f - v₀) * t_c ^ 2 + 2 * (s_f - s₀ - v_f) * t_c +
              (v₀ + v_f) / 2 - (s_f - s₀)) +
            (2 * t_c - 1) * ((v_f - v₀) * (t_c + t') + 2 * (s_f - s₀ - v_f)) := by ring
        _ = 0 := by rw [h1, hlin]; ring
    exact hv_ne ((mul_eq_zero.mp hvieta).resolve_right
      (by nlinarith [ht_c.1, ht_c.2, ht'.1, ht'.2]))
  have h2tc_ne : 2 * t_c - 1 ≠ 0 := fun h0 ↦ hv_ne (by
    have hQ_half : Q (1 / 2) = -(v_f - v₀) / 4 := by
      simp only [Q, diCriticalQuadratic_apply]; ring
    rw [show t_c = 1 / 2 by linarith, hQ_half] at hQt_c; linarith)
  let r : ℝ := (v_f - v₀) / (2 * t_c - 1)
  have hu_cA : diPiecewiseControl r t_c ∈
      setA (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
        (diBoundaryPhi s₀ s_f v₀ v_f) := by
    rw [mem_setA_di_iff]
    obtain ⟨hm1, hm2⟩ := diPiecewiseControl_moments (Ioo_subset_Icc_self ht_c) (r := r)
    have hr_mul : r * (2 * t_c - 1) = v_f - v₀ := div_mul_cancel₀ (v_f - v₀) h2tc_ne
    rw [hm1, hm2]; refine ⟨hr_mul, ?_⟩
    have hQt_c' : (v_f - v₀) * t_c ^ 2 + 2 * (s_f - s₀ - v_f) * t_c +
        (v₀ + v_f) / 2 - (s_f - s₀) = 0 := hQt_c
    have hmul2 : (r * (-t_c ^ 2 + 2 * t_c - 1 / 2) - (s_f - s₀ - v₀)) * (2 * t_c - 1) = 0 := by
      calc (r * (-t_c ^ 2 + 2 * t_c - 1 / 2) - (s_f - s₀ - v₀)) * (2 * t_c - 1)
          = (r * (2 * t_c - 1)) * (-t_c ^ 2 + 2 * t_c - 1 / 2) -
              (s_f - s₀ - v₀) * (2 * t_c - 1) := by ring
        _ = -((v_f - v₀) * t_c ^ 2 + 2 * (s_f - s₀ - v_f) * t_c +
              (v₀ + v_f) / 2 - (s_f - s₀)) := by rw [hr_mul]; ring
        _ = 0 := by rw [hQt_c', neg_zero]
    linarith [(mul_eq_zero.mp hmul2).resolve_right h2tc_ne]
  obtain ⟨hac, hcrit, huniq⟩ := dual_certificate_interior ht_c hu_cA
  exact ⟨t_c, ⟨ht_c, hQt_c, h2tc_ne, hac, hcrit, huniq⟩,
    fun t' ⟨ht', hQt', _⟩ ↦ hroot_unique t' ht' hQt'⟩

/-- **Full critically feasible double-integrator solution for equal boundary velocities**: when
$v_0 = v_f$, setting $r = 4(s_f - s_0 - v_0)$ and $t_c = 1 / 2$ yields `criticalBound = |r|`,
critical feasibility of `diPiecewiseControl r (1 / 2)`, and $L^2$ uniqueness in
$\mathcal{A} \cap \mathcal{B}_{|r|}$. -/
theorem di_critical_case_aii {s₀ s_f v₀ v_f : ℝ}
    (heq_v : v₀ = v_f) :
    let r := 4 * (s_f - s₀ - v₀)
    criticalBound (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
      (diBoundaryPhi s₀ s_f v₀ v_f) = |r| ∧
    IsCriticallyFeasible (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
      (diBoundaryPhi s₀ s_f v₀ v_f) |r| (diPiecewiseControl r (1 / 2)) ∧
    ∀ u ∈ setA (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
        (diBoundaryPhi s₀ s_f v₀ v_f) ∩ symmBox |r|,
      u = diPiecewiseControl r (1 / 2) := by
  intro r
  refine dual_certificate_interior ⟨by norm_num, by norm_num⟩ ((mem_setA_di_iff _ _ _ _ _).mpr ?_)
  obtain ⟨hm1, hm2⟩ := diPiecewiseControl_moments (t_c := 1 / 2) ⟨by norm_num, by norm_num⟩
    (r := r)
  rw [hm1, hm2, heq_v]; dsimp only [r]; subst heq_v; constructor <;> ring

/-- **Full critically feasible double-integrator solution on the constant-acceleration locus**:
when $s_f - s_0 = (v_0 + v_f) / 2$, the critical bound is $|v_f - v_0|$ and the constant control
$u_c = \mathrm{diPiecewiseControl}\ (v_f - v_0)\ 1 = \mathrm{diPiecewiseControl}\ (v_0 - v_f)\ 0$
(equal to $v_f - v_0$ a.e.) is the unique control in
$\mathcal{A} \cap \mathcal{B}_{|v_f - v_0|}$. -/
theorem di_critical_case_b {s₀ s_f v₀ v_f : ℝ}
    (heq_s : s_f - s₀ = (v₀ + v_f) / 2) :
    let u_c := diPiecewiseControl (v_f - v₀) 1
    u_c = diPiecewiseControl (v₀ - v_f) 0 ∧
    (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), u_c t 0 = v_f - v₀) ∧
    criticalBound (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
      (diBoundaryPhi s₀ s_f v₀ v_f) = |v_f - v₀| ∧
    IsCriticallyFeasible (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
      (diBoundaryPhi s₀ s_f v₀ v_f) |v_f - v₀| u_c ∧
    ∀ u ∈ setA (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
        (diBoundaryPhi s₀ s_f v₀ v_f) ∩ symmBox |v_f - v₀|,
      u = u_c := by
  have _ := isFiniteMeasure_unitIoo_di
  intro u_c
  have hu_c_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), u_c t 0 = v_f - v₀ := by
    filter_upwards [coeFn_diPiecewiseControl (v_f - v₀) 1, ae_restrict_mem measurableSet_Ioo]
      with t ht htIoo
    rw [ht]; simp only [htIoo.2, ↓reduceIte]
  have hu_c_eq0 : u_c = diPiecewiseControl (v₀ - v_f) 0 := by
    rw [diPiecewiseControl_def]
    filter_upwards [hu_c_ae, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
    rw [ht]; simp only [not_lt.mpr htIoo.1.le, ↓reduceIte]; ring
  have hu_cA : u_c ∈ setA (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
      (diBoundaryPhi s₀ s_f v₀ v_f) := by
    rw [mem_setA_di_iff]
    obtain ⟨hm1, hm2⟩ := diPiecewiseControl_moments (t_c := 1) ⟨zero_le_one, le_rfl⟩
      (r := v_f - v₀)
    change (∫ s in (0 : ℝ)..1, diPiecewiseControl (v_f - v₀) 1 s 0) = _ ∧
      (∫ s in (0 : ℝ)..1, (1 - s) * diPiecewiseControl (v_f - v₀) 1 s 0) = _
    rw [hm1, hm2]; exact ⟨by ring, by linarith⟩
  have hbound : ∀ {a : ℝ}, 0 ≤ a →
      (setA (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
        (diBoundaryPhi s₀ s_f v₀ v_f) ∩ symmBox a).Nonempty → |v_f - v₀| ≤ a := by
    rintro a _ ⟨u, huA, huB⟩
    obtain ⟨hu1, _⟩ := (mem_setA_di_iff s₀ s_f v₀ v_f u).mp huA
    rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hu1
    have hint_u := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegrable_control_coord u)
    have hle_abs : |v_f - v₀| ≤ ∫ s in Set.Ioo (0 : ℝ) 1, |u s 0| :=
      hu1 ▸ abs_integral_le_integral_abs
    have hle_a : (∫ s in Set.Ioo (0 : ℝ) 1, |u s 0|) ≤ ∫ _ in Set.Ioo (0 : ℝ) 1, a := by
      refine integral_mono_ae hint_u.abs (integrable_const a) ?_
      filter_upwards [(mem_symmBox_iff a u).mp huB] with s hs; exact abs_le.mpr (hs 0)
    linarith [show (∫ _ in Set.Ioo (0 : ℝ) 1, a) = a by simp]
  obtain ⟨hac, hcrit⟩ := criticalBound_di_eq_of_mem_and_lower (abs_nonneg _) hu_cA
    (diPiecewiseControl_mem_symmBox (v_f - v₀) 1) hbound
  refine ⟨hu_c_eq0, hu_c_ae, hac, hcrit, fun u ⟨huA, huB⟩ ↦ ?_⟩
  obtain ⟨hu1, _⟩ := (mem_setA_di_iff s₀ s_f v₀ v_f u).mp huA
  rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hu1
  have hint_u := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (intervalIntegrable_control_coord u)
  let σ : ℝ := if 0 ≤ v_f - v₀ then 1 else -1
  obtain ⟨hσ_val, _, hσ_sq⟩ := sign_of_real (v_f - v₀)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun s ↦ |v_f - v₀| - σ * u s 0 := by
    filter_upwards [(mem_symmBox_iff |v_f - v₀| u).mp huB] with s hs
    obtain ⟨hlo, hhi⟩ := hs 0; change 0 ≤ |v_f - v₀| - σ * u s 0
    dsimp only [σ]; split_ifs <;> linarith
  have hint0 : ∫ s in Set.Ioo (0 : ℝ) 1, (|v_f - v₀| - σ * u s 0) = 0 := by
    rw [integral_sub (integrable_const _) (hint_u.const_mul σ), integral_const_mul, hu1, hσ_val]
    simp
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn
    ((integrable_const _).sub (hint_u.const_mul σ))).mp hint0
  refine MeasureTheory.Lp.ext ?_
  filter_upwards [hae0, hu_c_ae] with s hs0 huc_s
  ext i; fin_cases i
  have hsu : σ * u s 0 = |v_f - v₀| := by linarith [show |v_f - v₀| - σ * u s 0 = 0 from hs0]
  exact (calc u s 0 = σ * (σ * u s 0) := by rw [← mul_assoc, hσ_sq, one_mul]
    _ = v_f - v₀ := by rw [hsu, ← hσ_val, ← mul_assoc, hσ_sq, one_mul]).trans huc_s.symm

/-- **Exact critical bound and switching time for the benchmark double integrator**: for
$(s_0, s_f, v_0, v_f) = (0, 0, 1, 0)$, $a_c = 1 + \sqrt{2} \in (2.414, 2.415)$,
$t_c = 1 / \sqrt{2} \in (0.707, 0.708)$, and
`diPiecewiseControl (-(1 + Real.sqrt 2)) (1 / Real.sqrt 2)` is the unique critically feasible
control in $\mathcal{A} \cap \mathcal{B}_{1 + \sqrt{2}}$. -/
theorem di_example_criticalBound :
    let ac := criticalBound (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
      (diBoundaryPhi 0 0 1 0)
    let u_c := diPiecewiseControl (-(1 + Real.sqrt 2)) (1 / Real.sqrt 2)
    ac = 1 + Real.sqrt 2 ∧
    ((2414 / 1000 : ℝ) < ac ∧ ac < (2415 / 1000 : ℝ)) ∧
    ((707 / 1000 : ℝ) < 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 < (708 / 1000 : ℝ)) ∧
    IsCriticallyFeasible (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
      (diBoundaryPhi 0 0 1 0) (1 + Real.sqrt 2) u_c ∧
    ∀ u ∈ setA (fun _ ↦ doubleIntegratorA) (fun _ ↦ doubleIntegratorB)
        (diBoundaryPhi 0 0 1 0) ∩ symmBox (1 + Real.sqrt 2),
      u = u_c := by
  intro ac u_c
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_lo : (1414 / 1000 : ℝ) < Real.sqrt 2 :=
    lt_of_pow_lt_pow_left₀ 2 hsqrt2_pos.le (by rw [hsqrt2_sq]; norm_num)
  have hsqrt2_hi : Real.sqrt 2 < (1415 / 1000 : ℝ) :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hsqrt2_sq]; norm_num)
  have htc_lo : (707 / 1000 : ℝ) < 1 / Real.sqrt 2 := (lt_div_iff₀ hsqrt2_pos).mpr
    (lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [mul_pow, hsqrt2_sq]; norm_num))
  have htc_hi : 1 / Real.sqrt 2 < (708 / 1000 : ℝ) := (div_lt_iff₀ hsqrt2_pos).mpr
    (lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [mul_pow, hsqrt2_sq]; norm_num))
  obtain ⟨t_c, ⟨ht_c, hQt_c, h2tc_ne, hac, hcrit, huniq⟩, _⟩ :=
    di_critical_case_ai (s₀ := 0) (s_f := 0) (v₀ := 1) (v_f := 0) (by norm_num) (by norm_num)
  have htc_eq : (1 / Real.sqrt 2 : ℝ) = t_c := by
    simp only [diCriticalQuadratic_apply] at hQt_c
    exact ((sq_eq_sq₀ ht_c.1.le (by positivity)).mp
      (by rw [div_pow, one_pow, hsqrt2_sq]; linarith)).symm
  subst htc_eq
  have hr_eq : ((0 : ℝ) - 1) / (2 * (1 / Real.sqrt 2) - 1) = -(1 + Real.sqrt 2) := by
    rw [div_eq_iff h2tc_ne, show 2 * (1 / Real.sqrt 2) = Real.sqrt 2 from by
      rw [← mul_div_assoc, mul_one, div_eq_iff hsqrt2_pos.ne']; linarith [hsqrt2_sq]]
    linarith [hsqrt2_sq]
  rw [hr_eq, show |-(1 + Real.sqrt 2)| = 1 + Real.sqrt 2 from by
    rw [abs_neg, abs_of_pos (by linarith)]] at hac hcrit huniq
  have hac' : ac = 1 + Real.sqrt 2 := hac
  exact ⟨hac', ⟨by rw [hac']; linarith, by rw [hac']; linarith⟩, ⟨htc_lo, htc_hi⟩, hcrit, huniq⟩

end FullCriticalSolution

end Papers.arxiv_2401_08176
