module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Bespalov, Dirk Praetorius, Thomas
   Round, Andrey Savinov, "Goal-Oriented Error Estimation and Adaptivity for Stochastic
   Collocation FEM", arXiv:2406.05028, https://arxiv.org/abs/2406.05028. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2406_05028.ProblemFormulation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuously Gâteaux Differentiable Goal Functionals and Nonlinear Dual Problems

Continuously Gâteaux differentiable goal functionals and continuous nonlinear dual-weighted
residual error estimation from Sections 4.1, 5.1, and 5.2 of Bespalov, Praetorius, Round, and
Savinov (`arXiv:2406.05028`), proved under standard Lean axioms.

## Source correspondence
* Section 4.1 (`\eqref{eq:goal:approx}`): `ParamEllipticProblem.correctedGoal`,
  `ParamEllipticProblem.correctedGoal_eq_add_combinedBilin_sub`,
  `ParamEllipticProblem.abs_sub_correctedGoal_strongDual_le`.
* Section 5.1 (`\label{sec:dual:problems:nl}`, `\eqref{eq:sample:dual:nl}`,
  `\eqref{eq:weak:dual:nl}`): `IsGateauxC1`, `IsGateauxC1.sub_eq_intervalIntegral`,
  `secantFunctional`, `tendsto_secantFunctional_sub_nhds`, `liftedGateauxDeriv`,
  `isGateauxC1_goalFunctional`, `exists_gateauxC1_not_lifted_on_L2`,
  `ParamEllipticProblem.samplewiseNonlinearDual`, `ParamEllipticProblem.combinedNonlinearDual`.
* Section 5.2 (`\label{sec:error:estimation:nl}`, `\eqref{ineq:gateaux}`,
  `\eqref{ineq:goal:error:nl}`, Remark 5): `SatisfiesGateauxLip`, `isGateauxC1_strongDual`,
  `satisfiesGateauxLip_liftedGateauxDeriv`, `satisfiesGateauxLip_const`, `quadGoalDeriv`,
  `isGateauxC1_quadGoal`, `satisfiesGateauxLip_quadGoalDeriv`,
  `ParamEllipticProblem.sub_correctedGoal_eq`, `ParamEllipticProblem.abs_sub_correctedGoal_le`.

## Formalization notes
* In `goascfem_revised.tex` (`arXiv:2406.05028`, Section 5 intro), `Q_Γ(v) = ∫_Γ Q(v(y)) dπ(y)`
  on `V = L^2_π(Γ; X)` is claimed to inherit continuous Gâteaux differentiability from `Q` without
  growth bounds; `exists_gateauxC1_not_lifted_on_L2` disproves this for `Q(w) = ⟪φ, w⟫_X^4`, while
  `isGateauxC1_goalFunctional` establishes the lift under global Lipschitz continuity of `Q'`.
-/

public section
noncomputable section
namespace Papers.arxiv_2406_05028
open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

local notation:max "H10(" D ")" => DirichletH10 D
local notation:max "H10Dual(" D ")" => StrongDual ℝ (DirichletH10 D)
local notation:max "CombS(" D ", " π ")" => CombinedSpace D π
local notation:max "CombV(" D ", " P ")" =>
  CombinedSpace D (paramMeasure (ParamEllipticProblem.π_m P))

section GateauxCalculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : E → ℝ} {J' : E → StrongDual ℝ E}

/-- Continuous Gâteaux differentiability of `J : E → ℝ` with derivative `J' : E → E^*`. -/
def IsGateauxC1 (J : E → ℝ) (J' : E → StrongDual ℝ E) : Prop :=
  (∀ u v : E, HasDerivAt (fun t : ℝ ↦ J (u + t • v)) (J' u v) 0) ∧ Continuous J'
/-- Characterization of `IsGateauxC1`. -/
@[simp] theorem isGateauxC1_iff : IsGateauxC1 J J' ↔
    (∀ u v : E, HasDerivAt (fun t : ℝ ↦ J (u + t • v)) (J' u v) 0) ∧ Continuous J' := by rfl
private lemma hasDerivAt_affine (a b t : ℝ) : HasDerivAt (fun s : ℝ ↦ a + s * b) b t := by
  simpa only [one_mul] using ((hasDerivAt_id' t).mul_const b).const_add a

/-- Line-segment derivative of an `IsGateauxC1` functional at any scalar parameter `t : ℝ`. -/
theorem IsGateauxC1.hasDerivAt_line (hJ : IsGateauxC1 J J') (u v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ J (u + s • v)) (J' (u + t • v) v) t := by
  let shift : ℝ → ℝ := fun s ↦ s - t
  have hg : HasDerivAt (fun h ↦ J ((u + t • v) + h • v)) (J' (u + t • v) v) (shift t) := by
    dsimp only [shift]; rw [sub_self]; exact hJ.1 (u + t • v) v
  have hcomp := HasDerivAt.comp t hg ((hasDerivAt_id' t).sub_const t); rw [mul_one] at hcomp
  exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    change J (u + s • v) = J ((u + t • v) + (s - t) • v)
    rw [add_assoc, ← add_smul, add_sub_cancel])
/-- Continuity of `t ↦ J' (u + t • v) w` along any affine line in `E`. -/
theorem IsGateauxC1.continuous_line_deriv (hJ : IsGateauxC1 J J') (u v w : E) :
    Continuous (fun t : ℝ ↦ J' (u + t • v) w) :=
  (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
    (hJ.2.comp (continuous_const.add (continuous_id.smul continuous_const)))
/-- Fundamental theorem of calculus for `IsGateauxC1` along the segment from `w` to `u` (`0..1`). -/
theorem IsGateauxC1.sub_eq_intervalIntegral (hJ : IsGateauxC1 J J') (u w : E) :
    J u - J w = ∫ t in (0 : ℝ)..1, J' (w + t • (u - w)) (u - w) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun t : ℝ ↦ J (w + t • (u - w))) (f' := fun t : ℝ ↦ J' (w + t • (u - w)) (u - w))
    (fun t _ ↦ hJ.hasDerivAt_line w (u - w) t)
    ((hJ.continuous_line_deriv w (u - w) (u - w)).intervalIntegrable 0 1)
  simpa only [one_smul, add_sub_cancel, zero_smul, add_zero] using hftc.symm
/-- Fundamental theorem of calculus for `IsGateauxC1` as a set integral over `Set.Icc (0 : ℝ) 1`. -/
theorem IsGateauxC1.sub_eq_setIntegral_Icc (hJ : IsGateauxC1 J J') (u w : E) :
    J u - J w = ∫ t in Set.Icc (0 : ℝ) 1, J' (w + t • (u - w)) (u - w) := by
  rw [hJ.sub_eq_intervalIntegral u w, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- The secant functional `Q^*_u(w) ∈ E^*` defined by `v ↦ ∫_0^1 J'(w + t • (u - w)) v dt`. -/
def secantFunctional (hJ : IsGateauxC1 J J') (u w : E) : StrongDual ℝ E :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ t in (0 : ℝ)..1, J' (w + t • (u - w)) v
      map_add' := fun v₁ v₂ ↦ by
        simpa only [map_add] using intervalIntegral.integral_add
          ((hJ.continuous_line_deriv w (u - w) v₁).intervalIntegrable (μ := volume) 0 1)
          ((hJ.continuous_line_deriv w (u - w) v₂).intervalIntegrable (μ := volume) 0 1)
      map_smul' := fun c v ↦ by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, intervalIntegral.integral_const_mul] }
    (∫ t in (0 : ℝ)..1, ‖J' (w + t • (u - w))‖) fun v ↦ by
      have hc : Continuous (fun t : ℝ ↦ ‖J' (w + t • (u - w))‖) :=
        (hJ.2.comp (continuous_const.add (continuous_id.smul continuous_const))).norm
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_mono_on zero_le_one
        ((hJ.continuous_line_deriv w (u - w) v).norm.intervalIntegrable 0 1)
        ((hc.mul continuous_const).intervalIntegrable 0 1) fun _ _ ↦ (J' _).le_opNorm v
/-- Evaluation of `secantFunctional` on `v : E`. -/
@[simp] theorem secantFunctional_apply (hJ : IsGateauxC1 J J') (u w v : E) :
    secantFunctional hJ u w v = ∫ t in (0 : ℝ)..1, J' (w + t • (u - w)) v := by rfl
/-- Exact secant identity `J u - J w = secantFunctional hJ u w (u - w)`. -/
theorem IsGateauxC1.sub_eq_secantFunctional (hJ : IsGateauxC1 J J') (u w : E) :
    J u - J w = secantFunctional hJ u w (u - w) := hJ.sub_eq_intervalIntegral u w
/-- Operator-norm convergence `‖secantFunctional hJ u w - J' w‖ → 0` as `w → u`. -/
theorem tendsto_secantFunctional_sub_nhds (hJ : IsGateauxC1 J J') (u : E) :
    Tendsto (fun w ↦ secantFunctional hJ u w - J' w) (𝓝 u) (𝓝 0) := by
  rw [Metric.tendsto_nhds_nhds]; intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hJ.2.continuousAt (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun {w} hw ↦ ?_⟩; rw [dist_zero_right]
  have hw_u : ‖J' w - J' u‖ < ε / 3 := by simpa only [dist_eq_norm] using hcont hw
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖J' (w + t • (u - w)) - J' w‖ ≤ 2 * (ε / 3) := fun t ht ↦ by
    have hpt_dist : dist (w + t • (u - w)) u < δ := by
      rw [dist_eq_norm, show w + t • (u - w) - u = (1 - t) • (w - u) by
        simp only [smul_sub, sub_smul, one_smul]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans_lt
        (by simpa only [dist_eq_norm] using hw)
    have htri := norm_sub_le_norm_sub_add_norm_sub (J' (w + t • (u - w))) (J' u) (J' w)
    rw [norm_sub_rev (J' u) (J' w)] at htri
    linarith [show ‖J' (w + t • (u - w)) - J' u‖ < ε / 3 by
      simpa only [dist_eq_norm] using hcont hpt_dist]
  have hbd : ‖secantFunctional hJ u w - J' w‖ ≤ 2 * (ε / 3) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hsub : (secantFunctional hJ u w - J' w) v =
        ∫ t in (0 : ℝ)..1, (J' (w + t • (u - w)) v - J' w v) := by
      rw [intervalIntegral.integral_sub
        ((hJ.continuous_line_deriv w (u - w) v).intervalIntegrable (μ := volume) 0 1)
        (intervalIntegrable_const (μ := volume))]; simp [sub_apply]
    rw [hsub]; refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    have hc : Continuous (fun t : ℝ ↦ ‖J' (w + t • (u - w)) v - J' w v‖) :=
      ((hJ.continuous_line_deriv w (u - w) v).sub continuous_const).norm
    have hm := intervalIntegral.integral_mono_on zero_le_one
      (hc.intervalIntegrable (μ := volume) 0 1)
      (intervalIntegrable_const (μ := volume) (c := 2 * (ε / 3) * ‖v‖)) fun t ht ↦
      ((J' (w + t • (u - w)) - J' w).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hseg t ht) (norm_nonneg v))
    simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using hm
  linarith

/-- Every bounded linear functional `g ∈ E^*` satisfies `IsGateauxC1 g (fun _ ↦ g)`. -/
theorem isGateauxC1_strongDual (g : StrongDual ℝ E) : IsGateauxC1 g (fun _ ↦ g) :=
  ⟨fun u v ↦ (hasDerivAt_affine (g u) (g v) 0).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [map_add, map_smul, smul_eq_mul]), continuous_const⟩
/-- Gâteaux derivative `v ↦ b v + b.flip v` of the quadratic functional `u ↦ b u u`. -/
def quadGoalDeriv (b : E →L[ℝ] E →L[ℝ] ℝ) (v : E) : StrongDual ℝ E := b v + b.flip v
/-- Definitional unfolding of `quadGoalDeriv`. -/
theorem quadGoalDeriv_def (b : E →L[ℝ] E →L[ℝ] ℝ) (v : E) :
    quadGoalDeriv b v = b v + b.flip v := by rfl
/-- Evaluation of `quadGoalDeriv b v` on `z : E`. -/
@[simp] theorem quadGoalDeriv_apply (b : E →L[ℝ] E →L[ℝ] ℝ) (v z : E) :
    quadGoalDeriv b v z = b v z + b z v := by rfl
/-- Exact bilinearity difference identity for `quadGoalDeriv`. -/
theorem quadGoalDeriv_sub_apply (b : E →L[ℝ] E →L[ℝ] ℝ) (v w z : E) :
    (quadGoalDeriv b v - quadGoalDeriv b w) z = b (v - w) z + b z (v - w) := by
  simp only [sub_apply, quadGoalDeriv_apply, map_sub]; ring
/-- Operator-norm Lipschitz bound `‖quadGoalDeriv b v - quadGoalDeriv b w‖ ≤ 2 * ‖b‖ * ‖v - w‖`. -/
theorem norm_quadGoalDeriv_sub_le (b : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    ‖quadGoalDeriv b v - quadGoalDeriv b w‖ ≤ 2 * ‖b‖ * ‖v - w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  rw [quadGoalDeriv_sub_apply]; exact (norm_add_le _ _).trans (by
    linarith [b.le_opNorm₂ (v - w) z, b.le_opNorm₂ z (v - w),
      show ‖b‖ * ‖v - w‖ * ‖z‖ + ‖b‖ * ‖z‖ * ‖v - w‖ = 2 * ‖b‖ * ‖v - w‖ * ‖z‖ by ring])
/-- Every continuous bilinear quadratic functional `u ↦ b u u` satisfies `IsGateauxC1`. -/
theorem isGateauxC1_quadGoal (b : E →L[ℝ] E →L[ℝ] ℝ) :
    IsGateauxC1 (fun u ↦ b u u) (quadGoalDeriv b) := by
  refine ⟨fun u v ↦ ?_, (b + b.flip).continuous⟩
  have hsum := (hasDerivAt_affine (b u u) (b u v + b v u) 0).add
    (by simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (b v v) :
      HasDerivAt (fun t : ℝ ↦ t ^ 2 * b v v) 0 0)
  rw [add_zero, ← quadGoalDeriv_apply] at hsum
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    change b (u + t • v) (u + t • v) = (b u u + t * (b u v + b v u)) + t ^ 2 * b v v
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]; ring)
end GateauxCalculus

section BochnerLift
variable {D : Opens (EuclideanSpace ℝ (Fin 2))}
  [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))] {M : ℕ}

private lemma integral_norm_sq_eq_lp_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (π : Measure (ParamDomain M)) (v : Lp E 2 π) : ∫ y, ‖v y‖ ^ 2 ∂π = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ (real_inner_self_eq_norm_sq _).symm)
private lemma norm_sub_sub_deriv_le {Q : H10(D) → ℝ} {Q' : H10(D) → H10Dual(D)} {L_Q : ℝ}
    (hJ : IsGateauxC1 Q Q') (hLip : ∀ w₁ w₂ : H10(D), ‖Q' w₁ - Q' w₂‖ ≤ L_Q * ‖w₁ - w₂‖)
    (w d : H10(D)) :
    ‖Q (w + d) - Q w - Q' w d‖ ≤ max L_Q 0 * ‖d‖ ^ 2 := by
  have hsub : Q (w + d) - Q w - Q' w d = ∫ s in (0 : ℝ)..1, (Q' (w + s • d) d - Q' w d) := by
    rw [intervalIntegral.integral_sub ((hJ.continuous_line_deriv w d d).intervalIntegrable 0 1)
      intervalIntegrable_const, hJ.sub_eq_intervalIntegral (w + d) w]; simp
  rw [hsub]; refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  have hc : Continuous (fun s : ℝ ↦ ‖Q' (w + s • d) d - Q' w d‖) :=
    ((hJ.continuous_line_deriv w d d).sub continuous_const).norm
  have hm := intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable (μ := volume) 0 1)
    (intervalIntegrable_const (μ := volume) (c := max L_Q 0 * ‖d‖ ^ 2)) fun s hs ↦ ?_
  · simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using hm
  · have hlip_s : ‖Q' (w + s • d) - Q' w‖ ≤ max L_Q 0 * ‖w + s • d - w‖ :=
      (hLip (w + s • d) w).trans (mul_le_mul_of_nonneg_right (le_max_left L_Q 0) (norm_nonneg _))
    have hb := ((Q' (w + s • d) - Q' w).le_opNorm d).trans
      (mul_le_mul_of_nonneg_right hlip_s (norm_nonneg d))
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs s, abs_of_nonneg hs.1] at hb
    exact hb.trans ((show max L_Q 0 * (s * ‖d‖) * ‖d‖ = s * (max L_Q 0 * ‖d‖ ^ 2) by ring).le.trans
      (mul_le_of_le_one_left (by positivity) hs.2))
private lemma abs_sub_le_of_lipschitz {Q : H10(D) → ℝ} {Q' : H10(D) → H10Dual(D)} {L_Q : ℝ}
    (hJ : IsGateauxC1 Q Q') (hLip : ∀ w₁ w₂ : H10(D), ‖Q' w₁ - Q' w₂‖ ≤ L_Q * ‖w₁ - w₂‖)
    (u w : H10(D)) :
    |Q u - Q w| ≤ ‖Q' w‖ * ‖u - w‖ + max L_Q 0 * ‖u - w‖ ^ 2 := by
  have h1 := norm_sub_sub_deriv_le hJ hLip w (u - w); rw [add_sub_cancel, Real.norm_eq_abs] at h1
  have h2 : |Q u - Q w| ≤ |Q' w (u - w)| + |Q u - Q w - Q' w (u - w)| := by
    simpa only [add_sub_cancel] using abs_add_le (Q' w (u - w)) (Q u - Q w - Q' w (u - w))
  linarith [show |Q' w (u - w)| ≤ ‖Q' w‖ * ‖u - w‖ from (Q' w).le_opNorm (u - w)]

/-- Integrability of `y ↦ Q (v y)` on `CombinedSpace D π` when `Q'` is globally Lipschitz. -/
theorem integrable_goalFunctional_of_lipschitz (π : Measure (ParamDomain M))
    [IsProbabilityMeasure π] {Q : H10(D) → ℝ} {Q' : H10(D) → H10Dual(D)} {L_Q : ℝ}
    (hJ : IsGateauxC1 Q Q') (hLip : ∀ w₁ w₂ : H10(D), ‖Q' w₁ - Q' w₂‖ ≤ L_Q * ‖w₁ - w₂‖)
    (v : CombS(D, π)) : Integrable (fun y ↦ Q (v y)) π := by
  have hQ_cont : Continuous Q := by
    rw [continuous_iff_continuousAt]; intro w; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hc : Continuous (fun u : H10(D) ↦ ‖Q' w‖ * ‖u - w‖ + max L_Q 0 * ‖u - w‖ ^ 2) :=
      (continuous_const.mul (continuous_id.sub continuous_const).norm).add
        (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun u ↦ by simpa only [Real.norm_eq_abs] using abs_sub_le_of_lipschitz hJ hLip u w) ?_
    simpa only [sub_self, norm_zero, sq, mul_zero, add_zero] using hc.tendsto w
  refine (((integrable_const |Q 0|).add (((Lp.memLp v).integrable one_le_two).norm.const_mul
    ‖Q' 0‖)).add ((Lp.memLp v).norm.integrable_sq.const_mul (max L_Q 0))).mono'
    (hQ_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v))
    (Eventually.of_forall fun y ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  have htri : |Q (v y)| ≤ |Q 0| + |Q (v y) - Q 0| := by
    simpa only [add_sub_cancel] using abs_add_le (Q 0) (Q (v y) - Q 0)
  linarith [show |Q (v y) - Q 0| ≤ ‖Q' 0‖ * ‖v y‖ + max L_Q 0 * ‖v y‖ ^ 2 by
    simpa only [sub_zero] using abs_sub_le_of_lipschitz hJ hLip (v y) 0]
private lemma memLp_rieszGateaux (π : Measure (ParamDomain M)) [IsProbabilityMeasure π]
    {Q : H10(D) → ℝ} (Q' : H10(D) → H10Dual(D)) {L_Q : ℝ} (hJ : IsGateauxC1 Q Q')
    (hLip : ∀ w₁ w₂ : H10(D), ‖Q' w₁ - Q' w₂‖ ≤ L_Q * ‖w₁ - w₂‖) (v : CombS(D, π)) :
    MemLp (fun y ↦ (InnerProductSpace.toDual ℝ H10(D)).symm (Q' (v y))) 2 π := by
  let rieszInv := (InnerProductSpace.toDual ℝ H10(D)).symm
  have haesm :=
    (rieszInv.continuous.comp hJ.2).comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)
  refine (memLp_two_iff_integrable_sq_norm haesm).mpr (((integrable_const (2 * ‖Q' 0‖ ^ 2)).add
    ((Lp.memLp v).norm.integrable_sq.const_mul (2 * max L_Q 0 ^ 2))).mono' (haesm.norm.pow 2)
    (Eventually.of_forall fun y ↦ ?_))
  simp only [Pi.add_apply, Function.comp_apply, rieszInv.norm_map,
    Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖Q' (v y)‖ ≤ ‖Q' 0‖ + ‖Q' (v y) - Q' 0‖ := by
    simpa only [add_sub_cancel] using norm_add_le (Q' 0) (Q' (v y) - Q' 0)
  have h2 : ‖Q' (v y) - Q' 0‖ ≤ max L_Q 0 * ‖v y‖ :=
    (show ‖Q' (v y) - Q' 0‖ ≤ L_Q * ‖v y‖ by simpa only [sub_zero] using hLip (v y) 0).trans
      (mul_le_mul_of_nonneg_right (le_max_left L_Q 0) (norm_nonneg _))
  nlinarith [norm_nonneg (Q' (v y)), sq_nonneg (‖Q' 0‖ - max L_Q 0 * ‖v y‖)]

/-- Bochner `L^2_π` Gâteaux derivative `v ↦ (h ↦ ∫_Γ Q'(v y)(h y) dπ(y))`. -/
def liftedGateauxDeriv (π : Measure (ParamDomain M)) [IsProbabilityMeasure π]
    {Q : H10(D) → ℝ} (Q' : H10(D) → H10Dual(D)) {L_Q : ℝ} (hJ : IsGateauxC1 Q Q')
    (hLip : ∀ w₁ w₂ : H10(D), ‖Q' w₁ - Q' w₂‖ ≤ L_Q * ‖w₁ - w₂‖) (v : CombS(D, π)) :
    StrongDual ℝ CombS(D, π) :=
  InnerProductSpace.toDual ℝ CombS(D, π) ((memLp_rieszGateaux π Q' hJ hLip v).toLp _)
/-- Evaluation formula for `liftedGateauxDeriv`. -/
@[simp] theorem liftedGateauxDeriv_apply (π : Measure (ParamDomain M)) [IsProbabilityMeasure π]
    {Q : H10(D) → ℝ} (Q' : H10(D) → H10Dual(D)) {L_Q : ℝ} (hJ : IsGateauxC1 Q Q')
    (hLip : ∀ w₁ w₂ : H10(D), ‖Q' w₁ - Q' w₂‖ ≤ L_Q * ‖w₁ - w₂‖) (v h : CombS(D, π)) :
    liftedGateauxDeriv π Q' hJ hLip v h = ∫ y, Q' (v y) (h y) ∂π := by
  rw [liftedGateauxDeriv, InnerProductSpace.toDual_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_; filter_upwards [(memLp_rieszGateaux π Q' hJ hLip v).coeFn_toLp]
    with y hy; rw [hy, InnerProductSpace.toDual_symm_apply]
/-- Lipschitz bound `‖liftedGateauxDeriv ... v₁ - liftedGateauxDeriv ... v₂‖ ≤ L_Q * ‖v₁ - v₂‖`. -/
theorem norm_liftedGateauxDeriv_sub_le (π : Measure (ParamDomain M)) [IsProbabilityMeasure π]
    {Q : H10(D) → ℝ} (Q' : H10(D) → H10Dual(D)) {L_Q : ℝ} (hL : 0 ≤ L_Q) (hJ : IsGateauxC1 Q Q')
    (hLip : ∀ w₁ w₂ : H10(D), ‖Q' w₁ - Q' w₂‖ ≤ L_Q * ‖w₁ - w₂‖) (v₁ v₂ : CombS(D, π)) :
    ‖liftedGateauxDeriv π Q' hJ hLip v₁ - liftedGateauxDeriv π Q' hJ hLip v₂‖ ≤
      L_Q * ‖v₁ - v₂‖ := by
  let g₁ := (memLp_rieszGateaux π Q' hJ hLip v₁).toLp _
  let g₂ := (memLp_rieszGateaux π Q' hJ hLip v₂).toLp _
  rw [liftedGateauxDeriv, liftedGateauxDeriv, ← map_sub,
    (InnerProductSpace.toDual ℝ CombS(D, π)).norm_map]
  refine le_of_sq_le_sq ?_ (mul_nonneg hL (norm_nonneg _))
  rw [← integral_norm_sq_eq_lp_sq π (g₁ - g₂), mul_pow, ← integral_norm_sq_eq_lp_sq π (v₁ - v₂),
    ← integral_const_mul]
  refine integral_mono_ae (Lp.memLp (g₁ - g₂)).norm.integrable_sq
    ((Lp.memLp (v₁ - v₂)).norm.integrable_sq.const_mul (L_Q ^ 2)) ?_
  filter_upwards [Lp.coeFn_sub g₁ g₂, (memLp_rieszGateaux π Q' hJ hLip v₁).coeFn_toLp,
    (memLp_rieszGateaux π Q' hJ hLip v₂).coeFn_toLp, Lp.coeFn_sub v₁ v₂] with y hg hv₁ hv₂ hv
  dsimp only [g₁, g₂] at hg; rw [hg, Pi.sub_apply, hv₁, hv₂, ← map_sub,
    (InnerProductSpace.toDual ℝ H10(D)).symm.norm_map]
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (by rw [hv, Pi.sub_apply]; exact hLip (v₁ y) (v₂ y)) 2).trans_eq (mul_pow L_Q _ 2)
/-- **Bochner `L^2` Gâteaux Lift Theorem**: if `IsGateauxC1 Q Q'` and `Q'` is globally Lipschitz,
then `IsGateauxC1 (goalFunctional π Q) (liftedGateauxDeriv π Q' hJ hLip)`. -/
theorem isGateauxC1_goalFunctional (π : Measure (ParamDomain M)) [IsProbabilityMeasure π]
    {Q : H10(D) → ℝ} {Q' : H10(D) → H10Dual(D)} {L_Q : ℝ} (hJ : IsGateauxC1 Q Q')
    (hLip : ∀ w₁ w₂ : H10(D), ‖Q' w₁ - Q' w₂‖ ≤ L_Q * ‖w₁ - w₂‖) :
    IsGateauxC1 (goalFunctional π Q) (liftedGateauxDeriv π Q' hJ hLip) := by
  let M_L : ℝ := max L_Q 0
  have hLipM : ∀ w₁ w₂ : H10(D), ‖Q' w₁ - Q' w₂‖ ≤ M_L * ‖w₁ - w₂‖ := fun w₁ w₂ ↦
    (hLip w₁ w₂).trans (mul_le_mul_of_nonneg_right (le_max_left L_Q 0) (norm_nonneg _))
  refine ⟨fun v h ↦ ?_, ?_⟩
  · rw [hasDerivAt_iff_tendsto]
    have hc : Continuous (fun t : ℝ ↦ M_L * ‖h‖ ^ 2 * |t|) := continuous_const.mul continuous_abs
    refine squeeze_zero (g := fun t : ℝ ↦ M_L * ‖h‖ ^ 2 * |t|)
      (fun _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) (fun t ↦ ?_)
      (by simpa only [abs_zero, mul_zero] using hc.tendsto 0)
    simp only [sub_zero, zero_smul, add_zero, smul_eq_mul, Real.norm_eq_abs t]
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · have hint_vt := integrable_goalFunctional_of_lipschitz π hJ hLip (v + t • h)
      have hint_v := integrable_goalFunctional_of_lipschitz π hJ hLip v
      have hint_sub : Integrable (fun y ↦ Q ((v + t • h) y) - Q (v y)) π := hint_vt.sub hint_v
      have hint_d : Integrable (fun y ↦ t * Q' (v y) (h y)) π :=
        ((L2.integrable_inner ((memLp_rieszGateaux π Q' hJ hLip v).toLp _) h).const_mul t).congr
          (by filter_upwards [(memLp_rieszGateaux π Q' hJ hLip v).coeFn_toLp] with y hy
              rw [hy, InnerProductSpace.toDual_symm_apply])
      have hae_rem : (fun y ↦ Q ((v + t • h) y) - Q (v y) - t * Q' (v y) (h y)) =ᵐ[π]
          fun y ↦ Q (v y + t • h y) - Q (v y) - t * Q' (v y) (h y) := by
        filter_upwards [Lp.coeFn_add v (t • h), Lp.coeFn_smul t h] with y hadd hsmul
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply]
      have hpt : ∀ y : ParamDomain M,
          ‖Q (v y + t • h y) - Q (v y) - t * Q' (v y) (h y)‖ ≤ M_L * t ^ 2 * ‖h y‖ ^ 2 := fun y ↦ by
        have h1 := norm_sub_sub_deriv_le hJ hLip (v y) (t • h y)
        rw [map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs t, mul_pow, sq_abs] at h1
        exact h1.trans_eq (by dsimp only [M_L]; ring)
      have hint_bd : ‖goalFunctional π Q (v + t • h) - goalFunctional π Q v -
          t * liftedGateauxDeriv π Q' hJ hLip v h‖ ≤ M_L * ‖h‖ ^ 2 * t ^ 2 := by
        rw [goalFunctional_def, goalFunctional_def, liftedGateauxDeriv_apply, ← integral_const_mul,
          ← integral_sub hint_vt hint_v, ← integral_sub hint_sub hint_d, integral_congr_ae hae_rem]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hm := integral_mono_ae ((hint_sub.sub hint_d).congr hae_rem).norm
          ((Lp.memLp h).norm.integrable_sq.const_mul (M_L * t ^ 2)) (Eventually.of_forall hpt)
        rw [integral_const_mul, integral_norm_sq_eq_lp_sq π h] at hm
        linarith [show M_L * t ^ 2 * ‖h‖ ^ 2 = M_L * ‖h‖ ^ 2 * t ^ 2 by ring]
      have hpos : 0 < |t| := abs_pos.mpr ht
      calc |t|⁻¹ * ‖goalFunctional π Q (v + t • h) - goalFunctional π Q v -
            t * liftedGateauxDeriv π Q' hJ hLip v h‖
          ≤ |t|⁻¹ * (M_L * ‖h‖ ^ 2 * |t| ^ 2) := by
            rw [sq_abs]; exact mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr hpos.le)
        _ = M_L * ‖h‖ ^ 2 * |t| := by field_simp [hpos.ne']
  · rw [Metric.continuous_iff]; intro v ε hε
    refine ⟨ε / (M_L + 1), div_pos hε (by positivity), fun {w} hw ↦ ?_⟩; rw [dist_eq_norm] at hw ⊢
    exact (norm_liftedGateauxDeriv_sub_le π Q' (le_max_right L_Q 0) hJ hLipM w v).trans_lt
      ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_left hw (by positivity)).trans_eq
          (mul_div_cancel₀ ε (by positivity : (0 : ℝ) < M_L + 1).ne')))

private def localUniformIcc : Measure (Set.Icc (-1 : ℝ) 1) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.comap Subtype.val volume
private instance instIsProbabilityMeasureLocalUniformIcc :
    IsProbabilityMeasure localUniformIcc := by
  refine ⟨?_⟩; rw [localUniformIcc, smul_apply, smul_eq_mul,
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, Subtype.coe_image_univ,
    Real.volume_Icc, show ((1 : ℝ) - -1) = 2 by norm_num, ENNReal.ofReal_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
private def dyadicSlice (k : ℕ) : Set (ParamDomain 1) :=
  {y | (y 0 : ℝ) ∈ Set.Ioc ((1 / 1024 : ℝ) ^ (k + 1)) ((1 / 1024 : ℝ) ^ k)}
private lemma measurableSet_dyadicSlice (k : ℕ) : MeasurableSet (dyadicSlice k) :=
  measurableSet_Ioc.preimage (measurable_subtype_coe.comp (measurable_pi_apply 0))
private lemma pairwise_disjoint_dyadicSlice : Pairwise (Function.onFun Disjoint dyadicSlice) := by
  intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro y ⟨hyi1, hyi2⟩ ⟨hyj1, hyj2⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · linarith [show (1 / 1024 : ℝ) ^ j ≤ (1 / 1024 : ℝ) ^ (i + 1) from
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hlt)]
  · linarith [show (1 / 1024 : ℝ) ^ i ≤ (1 / 1024 : ℝ) ^ (j + 1) from
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hgt)]
private lemma measureReal_dyadicSlice (k : ℕ) :
    (paramMeasure (fun _ : Fin 1 ↦ localUniformIcc)).real (dyadicSlice k) =
      (1023 / 2048 : ℝ) * (1 / 1024 : ℝ) ^ k := by
  let a : ℝ := (1 / 1024 : ℝ) ^ (k + 1); let b : ℝ := (1 / 1024 : ℝ) ^ k
  let A : Set (Set.Icc (-1 : ℝ) 1) := {x | (x : ℝ) ∈ Set.Ioc a b}
  have hslice : dyadicSlice k = Set.univ.pi (fun _ : Fin 1 ↦ A) := by
    ext y; simp [dyadicSlice, A, a, b]
  have himg : Subtype.val '' A = Set.Ioc a b := by
    ext t; refine ⟨fun ⟨_, hx, htx⟩ ↦ htx ▸ hx, fun ht ↦ ⟨⟨t, by
      linarith [ht.1, show 0 < a by positivity],
      ht.2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩, ht, rfl⟩⟩
  have hba : 0 ≤ b - a := by
    dsimp only [a, b]; rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 1024) k]
  rw [measureReal_def, paramMeasure_def, hslice, Measure.pi_pi, Fin.prod_univ_one, localUniformIcc,
    smul_apply, smul_eq_mul, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, himg,
    Real.volume_Ioc, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal hba]
  dsimp only [a, b]; rw [pow_succ]; ring
private lemma integrable_of_dyadicSlice_const {π : Measure (ParamDomain 1)} [IsFiniteMeasure π]
    {g : ParamDomain 1 → ℝ} {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    (hg_on : ∀ k, ∀ y ∈ dyadicSlice k, g y = c k)
    (hg_off : ∀ y, (∀ k, y ∉ dyadicSlice k) → g y = 0)
    (hsum : Summable (fun k : ℕ ↦ c k * π.real (dyadicSlice k))) : Integrable g π := by
  let U : Set (ParamDomain 1) := ⋃ k : ℕ, dyadicSlice k
  have h_on_k : ∀ k : ℕ, IntegrableOn g (dyadicSlice k) π := fun k ↦
    (integrableOn_const (C := c k)).congr_fun (fun y hy ↦ (hg_on k y hy).symm)
      (measurableSet_dyadicSlice k)
  have h_int_norm : ∀ k : ℕ, ∫ y in dyadicSlice k, ‖g y‖ ∂π = c k * π.real (dyadicSlice k) := by
    intro k; rw [setIntegral_congr_fun (measurableSet_dyadicSlice k) fun y hy ↦ by
      rw [hg_on k y hy, Real.norm_of_nonneg (hc k)], setIntegral_const, smul_eq_mul, mul_comm]
  have hind : U.indicator g = g := funext fun y ↦ by
    by_cases hy : y ∈ U
    · exact Set.indicator_of_mem hy g
    · rw [Set.indicator_of_notMem hy, hg_off y (fun k hk ↦ hy (Set.mem_iUnion.mpr ⟨k, hk⟩))]
  exact hind ▸ (integrable_indicator_iff (MeasurableSet.iUnion measurableSet_dyadicSlice)).mpr
    (integrableOn_iUnion_of_summable_integral_norm h_on_k (by simpa only [h_int_norm] using hsum))
private lemma summable_pow_dyadicSlice {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1024) :
    Summable (fun k : ℕ ↦
      r ^ k * (paramMeasure (fun _ : Fin 1 ↦ localUniformIcc)).real (dyadicSlice k)) := by
  have heq : (fun k : ℕ ↦
      r ^ k * (paramMeasure (fun _ : Fin 1 ↦ localUniformIcc)).real (dyadicSlice k)) =
      fun k : ℕ ↦ (1023 / 2048 : ℝ) * (r / 1024) ^ k := funext fun k ↦ by
    rw [measureReal_dyadicSlice k, show (1023 / 2048 : ℝ) * (r / 1024) ^ k =
      (1023 / 2048 : ℝ) * (r ^ k * (1 / 1024 : ℝ) ^ k) by congr 1; rw [← mul_pow]; congr 1; ring]
    ring
  rw [heq]; exact (summable_geometric_of_lt_one (div_nonneg hr0 (by norm_num))
    ((div_lt_one (by norm_num)).mpr hr)).mul_left _

/-- **Quartic Non-Lifting Counterexample**: on any nonempty bounded open domain `D ⊆ ℝ^2`, there
exist a marginal probability measure on `[-1, 1]` (`M = 1`), an `IsGateauxC1` functional `Q` on
`DirichletH10 D`, and `v ∈ CombinedSpace D π` with `Q ∘ v` genuinely `π`-integrable, yet
`goalFunctional π Q` admits no `IsGateauxC1` derivative on `CombinedSpace D π`. -/
theorem exists_gateauxC1_not_lifted_on_L2
    (hD_ne : (D : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) :
    ∃ (π_m : Fin 1 → Measure (Set.Icc (-1 : ℝ) 1)) (_ : ∀ m, IsProbabilityMeasure (π_m m))
      (Q : H10(D) → ℝ) (Q' : H10(D) → H10Dual(D)),
      IsGateauxC1 Q Q' ∧ ∃ v : CombinedSpace D (paramMeasure π_m),
        Integrable (fun y ↦ Q (v y)) (paramMeasure π_m) ∧
          ¬ ∃ G' : CombinedSpace D (paramMeasure π_m) →
              StrongDual ℝ (CombinedSpace D (paramMeasure π_m)),
            IsGateauxC1 (goalFunctional (paramMeasure π_m) Q) G' := by
  classical
  obtain ⟨w₁, w₂, hne⟩ := dirichletH10_nontrivial hD_ne
  have hu₀_pos : 0 < ‖w₁ - w₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let φ : H10(D) := ‖w₁ - w₂‖⁻¹ • (w₁ - w₂)
  have hφ_norm : ‖φ‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu₀_pos), inv_mul_cancel₀ hu₀_pos.ne']
  let f₀ : H10Dual(D) := InnerProductSpace.toDual ℝ H10(D) φ
  have hf₀_φ : f₀ φ = 1 := by change ⟪φ, φ⟫_ℝ = 1; rw [real_inner_self_eq_norm_sq, hφ_norm, one_pow]
  let Q : H10(D) → ℝ := fun w ↦ (f₀ w) ^ 4
  let Q' : H10(D) → H10Dual(D) := fun w ↦ (4 * (f₀ w) ^ 3) • f₀
  have hQ_c1 : IsGateauxC1 Q Q' := by
    refine ⟨fun u w ↦ ?_, (continuous_const.mul (f₀.continuous.pow 3)).smul continuous_const⟩
    have hpow := (hasDerivAt_affine (f₀ u) (f₀ w) 0).pow 4
    rw [show (4 : ℕ) * (f₀ u + 0 * f₀ w) ^ (4 - 1) * f₀ w = Q' u w by
      simp [Q', smul_apply, smul_eq_mul]] at hpow
    exact hpow.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp [Q, map_add, map_smul, smul_eq_mul])
  let π_m : Fin 1 → Measure (Set.Icc (-1 : ℝ) 1) := fun _ ↦ localUniformIcc
  let π : Measure (ParamDomain 1) := paramMeasure π_m
  let s_raw : ParamDomain 1 → ℝ :=
    fun y ↦ if h : ∃ k : ℕ, y ∈ dyadicSlice k then (4 : ℝ) ^ h.choose else 0
  have hs_on : ∀ k : ℕ, ∀ y ∈ dyadicSlice k, s_raw y = (4 : ℝ) ^ k := fun k y hy ↦ by
    dsimp only [s_raw]; split_ifs with hex
    · congr 1; by_contra hjk
      exact Set.disjoint_left.mp (pairwise_disjoint_dyadicSlice hjk) hex.choose_spec hy
    · exact False.elim (hex ⟨k, hy⟩)
  have hs_off : ∀ y, (∀ k : ℕ, y ∉ dyadicSlice k) → s_raw y = 0 := fun y hy ↦ by
    dsimp only [s_raw]; split_ifs with hex
    · exact False.elim (hy hex.choose hex.choose_spec)
    · rfl
  have hs_nonneg : ∀ y, 0 ≤ s_raw y := fun y ↦ by dsimp only [s_raw]; split_ifs <;> positivity
  have hs_pow : ∀ {m : ℕ}, m ≠ 0 → (4 : ℝ) ^ m < 1024 → Integrable (fun y ↦ s_raw y ^ m) π :=
    fun {m} hm h4 ↦ integrable_of_dyadicSlice_const (g := fun y ↦ s_raw y ^ m)
      (c := fun k ↦ ((4 : ℝ) ^ m) ^ k) (fun _ ↦ by positivity)
      (fun k y hy ↦ by rw [hs_on k y hy, pow_right_comm])
      (fun y hy ↦ by rw [hs_off y hy, zero_pow hm]) (summable_pow_dyadicSlice (by positivity) h4)
  let v_raw : ParamDomain 1 → H10(D) := fun y ↦ s_raw y • φ
  have hs_aesm : AEStronglyMeasurable s_raw π := by
    simpa only [pow_one] using (hs_pow one_ne_zero (by norm_num)).aestronglyMeasurable
  have hv_memLp : MemLp v_raw 2 π :=
    (memLp_two_iff_integrable_sq_norm (hs_aesm.smul_const φ)).mpr
      ((hs_pow two_ne_zero (by norm_num)).congr (Eventually.of_forall fun y ↦ by
        dsimp only [v_raw]; rw [norm_smul, hφ_norm, mul_one, Real.norm_of_nonneg (hs_nonneg y)]))
  let v : CombS(D, π) := hv_memLp.toLp v_raw
  have hQv_int : Integrable (fun y ↦ Q (v y)) π :=
    (hs_pow (by decide : 4 ≠ 0) (by norm_num)).congr (by
      filter_upwards [hv_memLp.coeFn_toLp] with y hy
      dsimp only [v, v_raw, Q] at hy ⊢; rw [hy, map_smul, hf₀_φ, smul_eq_mul, mul_one])
  refine ⟨π_m, inferInstance, Q, Q', hQ_c1, v, hQv_int, ?_⟩; rintro ⟨G', hG'⟩
  let k : ℕ := Nat.ceil ‖G' v‖ + 1
  let hk : CombS(D, π) :=
    indicatorConstLp 2 (measurableSet_dyadicSlice k) (measure_ne_top π _) ((32 : ℝ) ^ k • φ)
  have hhk_coe : (hk : ParamDomain 1 → H10(D)) =ᵐ[π]
      (dyadicSlice k).indicator (fun _ ↦ (32 : ℝ) ^ k • φ) := indicatorConstLp_coeFn
  have hhk_norm : ‖hk‖ ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one; rw [← integral_norm_sq_eq_lp_sq π hk]
    have heq : ∫ y, ‖hk y‖ ^ 2 ∂π =
        ∫ y, (dyadicSlice k).indicator (fun _ ↦ (1024 : ℝ) ^ k) y ∂π := by
      refine integral_congr_ae ?_; filter_upwards [hhk_coe] with y hy; rw [hy]
      by_cases hmem : y ∈ dyadicSlice k
      · simp only [Set.indicator_of_mem hmem, norm_smul, hφ_norm, mul_one, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < 32 ^ k)]
        rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
      · simp [Set.indicator_of_notMem hmem]
    rw [heq, integral_indicator (measurableSet_dyadicSlice k), setIntegral_const, smul_eq_mul,
      measureReal_dyadicSlice k]
    linarith [show (1024 : ℝ) ^ k * (1 / 1024 : ℝ) ^ k = 1 by rw [← mul_pow]; norm_num,
      show (1023 / 2048 : ℝ) * (1 / 1024 : ℝ) ^ k * 1024 ^ k =
        (1023 / 2048 : ℝ) * ((1024 : ℝ) ^ k * (1 / 1024 : ℝ) ^ k) by ring]
  have hgoal_line : ∀ t : ℝ, goalFunctional π Q (v + t • hk) =
      goalFunctional π Q v + (((4 : ℝ) ^ k + t * (32 : ℝ) ^ k) ^ 4 - ((4 : ℝ) ^ k) ^ 4) *
        π.real (dyadicSlice k) := fun t ↦ by
    let δt : ℝ := ((4 : ℝ) ^ k + t * (32 : ℝ) ^ k) ^ 4 - ((4 : ℝ) ^ k) ^ 4
    rw [goalFunctional_def, goalFunctional_def]
    have hae : (fun y ↦ Q ((v + t • hk) y)) =ᵐ[π]
        fun y ↦ Q (v y) + (dyadicSlice k).indicator (fun _ ↦ δt) y := by
      filter_upwards [hv_memLp.coeFn_toLp, Lp.coeFn_add v (t • hk), Lp.coeFn_smul t hk,
        hhk_coe] with y hv_y hadd hsmul hhk_y
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hhk_y]; dsimp only [v, v_raw] at hv_y ⊢
      rw [hv_y]
      by_cases hmem : y ∈ dyadicSlice k
      · simp only [Set.indicator_of_mem hmem, hs_on k y hmem, Q, map_add, map_smul, hf₀_φ,
          smul_eq_mul, mul_one, δt]; ring
      · simp [Set.indicator_of_notMem hmem]
    rw [integral_congr_ae hae, integral_add hQv_int
      ((integrable_indicator_iff (measurableSet_dyadicSlice k)).mpr integrableOn_const),
      integral_indicator (measurableSet_dyadicSlice k), setIntegral_const, smul_eq_mul, mul_comm]
  have hpoly : HasDerivAt (fun t : ℝ ↦ goalFunctional π Q (v + t • hk))
      ((1023 / 512 : ℝ) * (2 : ℝ) ^ k) 0 := by
    have hd := (hasDerivAt_const (0 : ℝ) (goalFunctional π Q v)).add
      ((((hasDerivAt_affine ((4 : ℝ) ^ k) ((32 : ℝ) ^ k) 0).pow 4).sub_const
        (((4 : ℝ) ^ k) ^ 4)).mul_const (π.real (dyadicSlice k)))
    have hval : 0 + (4 : ℕ) * ((4 : ℝ) ^ k + 0 * (32 : ℝ) ^ k) ^ (4 - 1) * (32 : ℝ) ^ k *
        π.real (dyadicSlice k) = (1023 / 512 : ℝ) * (2 : ℝ) ^ k := by
      rw [measureReal_dyadicSlice k, zero_add, zero_mul, add_zero, Nat.cast_ofNat]
      have hexp : ((4 : ℝ) ^ k) ^ 3 * (32 : ℝ) ^ k * (1 / 1024 : ℝ) ^ k = (2 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm k 3, pow_mul, ← mul_pow, ← mul_pow]; norm_num
      linarith [show (4 : ℝ) * ((4 : ℝ) ^ k) ^ 3 * (32 : ℝ) ^ k *
        ((1023 / 2048 : ℝ) * (1 / 1024 : ℝ) ^ k) =
        (1023 / 512 : ℝ) * (((4 : ℝ) ^ k) ^ 3 * (32 : ℝ) ^ k * (1 / 1024 : ℝ) ^ k) by ring]
    rw [hval] at hd; exact hd.congr_of_eventuallyEq (Eventually.of_forall hgoal_line)
  have hG_eq : G' v hk = (1023 / 512 : ℝ) * (2 : ℝ) ^ k := (hG'.1 v hk).unique hpoly
  have hle : G' v hk ≤ ‖G' v‖ := ((le_abs_self _).trans ((G' v).le_opNorm hk)).trans
    (mul_le_of_le_one_right (norm_nonneg _) hhk_norm)
  have hk_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ m ih =>
      rw [Nat.cast_succ, pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]
  have hk_gt : ‖G' v‖ < (2 : ℝ) ^ k := (show ‖G' v‖ < (k : ℝ) by
    dsimp only [k]; rw [Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil ‖G' v‖]).trans_le hk_pow
  linarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
end BochnerLift

section GateauxLipschitz
variable {D : Opens (EuclideanSpace ℝ (Fin 2))}
  [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))] {M : ℕ}

/-- Energy-norm Lipschitz continuity condition on `Q' : V → V^*`. -/
def SatisfiesGateauxLip (P : ParamEllipticProblem D M)
    (Q' : CombV(D, P) → StrongDual ℝ CombV(D, P)) (cGoal : ℝ) : Prop :=
  ∀ v w z : CombV(D, P), |Q' v z - Q' w z| ≤ cGoal * P.energyNorm (v - w) * P.energyNorm z
/-- Characterization of `SatisfiesGateauxLip`. -/
@[simp] theorem satisfiesGateauxLip_iff (P : ParamEllipticProblem D M)
    (Q' : CombV(D, P) → StrongDual ℝ CombV(D, P)) (cGoal : ℝ) : SatisfiesGateauxLip P Q' cGoal ↔
      ∀ v w z : CombV(D, P), |Q' v z - Q' w z| ≤ cGoal * P.energyNorm (v - w) * P.energyNorm z := by
  rfl
private lemma satisfiesGateauxLip_of_opNorm_lip (P : ParamEllipticProblem D M)
    {Q' : CombV(D, P) → StrongDual ℝ CombV(D, P)} {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ v w : CombV(D, P), ‖Q' v - Q' w‖ ≤ C * ‖v - w‖) :
    SatisfiesGateauxLip P Q' (C / P.aMin) := fun v w z ↦ by
  refine ((Q' v - Q' w).le_opNorm z).trans ?_
  have henonneg : 0 ≤ P.energyNorm (v - w) := by rw [P.energyNorm_def]; exact Real.sqrt_nonneg _
  have hprod := mul_le_mul (P.sqrt_aMin_mul_norm_le_energyNorm (v - w))
    (P.sqrt_aMin_mul_norm_le_energyNorm z) (by positivity) henonneg
  have heq : (Real.sqrt P.aMin * ‖v - w‖) * (Real.sqrt P.aMin * ‖z‖) =
      P.aMin * (‖v - w‖ * ‖z‖) := by
    rw [show (Real.sqrt P.aMin * ‖v - w‖) * (Real.sqrt P.aMin * ‖z‖) =
      (Real.sqrt P.aMin) ^ 2 * (‖v - w‖ * ‖z‖) by ring, Real.sq_sqrt P.aMin_pos.le]
  have hnorm : ‖v - w‖ * ‖z‖ ≤ (P.energyNorm (v - w) * P.energyNorm z) / P.aMin := by
    rw [le_div_iff₀ P.aMin_pos, mul_comm]; linarith
  linarith [mul_le_mul_of_nonneg_right (hLip v w) (norm_nonneg z),
    mul_le_mul_of_nonneg_left hnorm hC,
    show (C * ‖v - w‖) * ‖z‖ = C * (‖v - w‖ * ‖z‖) by ring,
    show C * ((P.energyNorm (v - w) * P.energyNorm z) / P.aMin) =
      (C / P.aMin) * P.energyNorm (v - w) * P.energyNorm z by ring]
/-- Spatial `L_Q`-Lipschitz continuity implies `SatisfiesGateauxLip` with `L_Q / P.aMin`. -/
theorem satisfiesGateauxLip_liftedGateauxDeriv (P : ParamEllipticProblem D M)
    {Q : H10(D) → ℝ} (Q' : H10(D) → H10Dual(D)) {L_Q : ℝ} (hL : 0 ≤ L_Q) (hJ : IsGateauxC1 Q Q')
    (hLip : ∀ w₁ w₂ : H10(D), ‖Q' w₁ - Q' w₂‖ ≤ L_Q * ‖w₁ - w₂‖) :
    SatisfiesGateauxLip P (liftedGateauxDeriv (paramMeasure P.π_m) Q' hJ hLip) (L_Q / P.aMin) :=
  satisfiesGateauxLip_of_opNorm_lip P hL
    (norm_liftedGateauxDeriv_sub_le (paramMeasure P.π_m) Q' hL hJ hLip)
/-- A constant Gâteaux derivative `fun _ ↦ g` satisfies `SatisfiesGateauxLip` with `cGoal = 0`. -/
theorem satisfiesGateauxLip_const (P : ParamEllipticProblem D M) (g : StrongDual ℝ CombV(D, P)) :
    SatisfiesGateauxLip P (fun _ ↦ g) 0 := by intro _ _ _; simp
/-- `quadGoalDeriv b` satisfies `SatisfiesGateauxLip` with constant `2 * ‖b‖ / P.aMin`. -/
theorem satisfiesGateauxLip_quadGoalDeriv (P : ParamEllipticProblem D M)
    (b : CombV(D, P) →L[ℝ] CombV(D, P) →L[ℝ] ℝ) :
    SatisfiesGateauxLip P (quadGoalDeriv b) (2 * ‖b‖ / P.aMin) :=
  satisfiesGateauxLip_of_opNorm_lip P (by positivity) (norm_quadGoalDeriv_sub_le b)
end GateauxLipschitz

namespace ParamEllipticProblem
variable {D : Opens (EuclideanSpace ℝ (Fin 2))}
  [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))] {M : ℕ}
  (P : ParamEllipticProblem D M)

/-- Nonnegativity of `P.energyNorm v`. -/
theorem energyNorm_nonneg (v : CombV(D, P)) : 0 ≤ P.energyNorm v := by
  rw [P.energyNorm_def]; exact Real.sqrt_nonneg _
/-- Positive homogeneity `P.energyNorm (c • v) = |c| * P.energyNorm v`. -/
theorem energyNorm_smul (c : ℝ) (v : CombV(D, P)) :
    P.energyNorm (c • v) = |c| * P.energyNorm v := by
  simp only [energyNorm_def, map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
/-- Samplewise continuous nonlinear dual solution `z_{ybar} ∈ DirichletH10 D`. -/
def samplewiseNonlinearDual (ybar : ParamDomain M) (hybar : P.IsSampleAdmissible ybar)
    (Q' : H10(D) → H10Dual(D)) (u_b : H10(D)) : H10(D) :=
  (P.isCoercive_samplewiseBilin ybar hybar).flip.solutionOfFunctional (Q' u_b)
/-- Variational identity characterizing `samplewiseNonlinearDual`. -/
theorem samplewiseBilin_samplewiseNonlinearDual_eq (ybar : ParamDomain M)
    (hybar : P.IsSampleAdmissible ybar) (Q' : H10(D) → H10Dual(D)) (u_b v : H10(D)) :
    P.samplewiseBilin ybar hybar v (P.samplewiseNonlinearDual ybar hybar Q' u_b) = Q' u_b v :=
  (P.isCoercive_samplewiseBilin ybar hybar).flip.apply_solutionOfFunctional_eq (Q' u_b) v
/-- Uniqueness of the samplewise continuous nonlinear dual solution. -/
theorem eq_samplewiseNonlinearDual (ybar : ParamDomain M) (hybar : P.IsSampleAdmissible ybar)
    (Q' : H10(D) → H10Dual(D)) (u_b : H10(D)) {z : H10(D)}
    (hz : ∀ v : H10(D), P.samplewiseBilin ybar hybar v z = Q' u_b v) :
    z = P.samplewiseNonlinearDual ybar hybar Q' u_b :=
  (P.isCoercive_samplewiseBilin ybar hybar).flip.eq_solutionOfFunctional hz
/-- Existence and uniqueness of the samplewise continuous nonlinear dual solution. -/
theorem existsUnique_samplewiseNonlinearDual (ybar : ParamDomain M)
    (hybar : P.IsSampleAdmissible ybar) (Q' : H10(D) → H10Dual(D)) (u_b : H10(D)) :
    ∃! z : H10(D), ∀ v : H10(D), P.samplewiseBilin ybar hybar v z = Q' u_b v :=
  (P.isCoercive_samplewiseBilin ybar hybar).flip.existsUnique_forall_eq (Q' u_b)

/-- Combined spatial-parametric continuous nonlinear dual solution `z ∈ V`. -/
def combinedNonlinearDual (Q'_comb : CombV(D, P) → StrongDual ℝ CombV(D, P)) : CombV(D, P) :=
  P.isCoercive_combinedBilin.flip.solutionOfFunctional (Q'_comb P.combinedSolution)
/-- Variational identity characterizing `combinedNonlinearDual`. -/
@[simp] theorem combinedBilin_combinedNonlinearDual_eq
    (Q'_comb : CombV(D, P) → StrongDual ℝ CombV(D, P)) (v : CombV(D, P)) :
    P.combinedBilin v (P.combinedNonlinearDual Q'_comb) = Q'_comb P.combinedSolution v :=
  P.isCoercive_combinedBilin.flip.apply_solutionOfFunctional_eq (Q'_comb P.combinedSolution) v
/-- Uniqueness of the combined spatial-parametric continuous nonlinear dual solution. -/
theorem eq_combinedNonlinearDual (Q'_comb : CombV(D, P) → StrongDual ℝ CombV(D, P))
    {z : CombV(D, P)} (hz : ∀ v : CombV(D, P), P.combinedBilin v z = Q'_comb P.combinedSolution v) :
    z = P.combinedNonlinearDual Q'_comb :=
  P.isCoercive_combinedBilin.flip.eq_solutionOfFunctional hz
/-- Existence and uniqueness of the combined spatial-parametric nonlinear dual solution. -/
theorem existsUnique_combinedNonlinearDual (Q'_comb : CombV(D, P) → StrongDual ℝ CombV(D, P)) :
    ∃! z : CombV(D, P), ∀ v : CombV(D, P), P.combinedBilin v z = Q'_comb P.combinedSolution v :=
  P.isCoercive_combinedBilin.flip.existsUnique_forall_eq (Q'_comb P.combinedSolution)
/-- For a constant derivative `fun _ ↦ g`, `combinedNonlinearDual` reduces to the linear dual. -/
theorem combinedNonlinearDual_const (g : StrongDual ℝ CombV(D, P)) :
    P.combinedNonlinearDual (fun _ ↦ g) =
      P.isCoercive_combinedBilin.flip.solutionOfFunctional g := by rfl

/-- Residual-corrected goal approximation `Q̄(v, w) := Q_comb v + ℱ(w) - ℬ(v, w)`. -/
def correctedGoal (Q_comb : CombV(D, P) → ℝ) (v w : CombV(D, P)) : ℝ :=
  Q_comb v + P.combinedRHS w - P.combinedBilin v w
/-- Definitional unfolding of `correctedGoal`. -/
theorem correctedGoal_def (Q_comb : CombV(D, P) → ℝ) (v w : CombV(D, P)) :
    P.correctedGoal Q_comb v w = Q_comb v + P.combinedRHS w - P.combinedBilin v w := by rfl
/-- Primal-residual representation `Q̄(v, w) = Q_comb v + ℬ(u - v, w)`. -/
theorem correctedGoal_eq_add_combinedBilin_sub (Q_comb : CombV(D, P) → ℝ) (v w : CombV(D, P)) :
    P.correctedGoal Q_comb v w = Q_comb v + P.combinedBilin (P.combinedSolution - v) w := by
  rw [correctedGoal_def, map_sub, sub_apply, P.combinedBilin_combinedSolution_eq]; ring
/-- Exact integral-duality remainder decomposition for `Q_comb u - Q̄(u_sc, z_sc)`. -/
theorem sub_correctedGoal_eq {Q_comb : CombV(D, P) → ℝ}
    {Q'_comb : CombV(D, P) → StrongDual ℝ CombV(D, P)} (hQ : IsGateauxC1 Q_comb Q'_comb)
    (u_sc z_sc : CombV(D, P)) :
    Q_comb P.combinedSolution - P.correctedGoal Q_comb u_sc z_sc =
      (∫ t in (0 : ℝ)..1,
        (Q'_comb (u_sc + t • (P.combinedSolution - u_sc)) - Q'_comb P.combinedSolution)
          (P.combinedSolution - u_sc)) +
      P.combinedBilin (P.combinedSolution - u_sc) (P.combinedNonlinearDual Q'_comb - z_sc) := by
  set e : CombV(D, P) := P.combinedSolution - u_sc
  have hint_sub : ∫ t in (0 : ℝ)..1, (Q'_comb (u_sc + t • e) - Q'_comb P.combinedSolution) e =
      (Q_comb P.combinedSolution - Q_comb u_sc) - Q'_comb P.combinedSolution e := by
    change ∫ t in (0 : ℝ)..1, (Q'_comb (u_sc + t • e) e - Q'_comb P.combinedSolution e) = _
    rw [intervalIntegral.integral_sub ((hQ.continuous_line_deriv u_sc e e).intervalIntegrable 0 1)
      intervalIntegrable_const, ← hQ.sub_eq_intervalIntegral P.combinedSolution u_sc]; simp
  rw [P.correctedGoal_eq_add_combinedBilin_sub Q_comb u_sc z_sc, hint_sub,
    ← P.combinedBilin_combinedNonlinearDual_eq Q'_comb e, map_sub (P.combinedBilin e)]; ring
/-- **Core Nonlinear Goal-Oriented Energy Error Bound**: under `IsGateauxC1` and
`SatisfiesGateauxLip`, `|Q_comb u - Q̄(u_sc, z_sc)| ≤ (1/2) cGoal |||u - u_sc|||^2 +
|||u - u_sc||| * |||z - z_sc|||`. -/
theorem abs_sub_correctedGoal_le {Q_comb : CombV(D, P) → ℝ}
    {Q'_comb : CombV(D, P) → StrongDual ℝ CombV(D, P)} {cGoal : ℝ}
    (hQ : IsGateauxC1 Q_comb Q'_comb) (hLip : SatisfiesGateauxLip P Q'_comb cGoal)
    (u_sc z_sc : CombV(D, P)) :
    |Q_comb P.combinedSolution - P.correctedGoal Q_comb u_sc z_sc| ≤
      (1 / 2 : ℝ) * cGoal * P.energyNorm (P.combinedSolution - u_sc) ^ 2 +
        P.energyNorm (P.combinedSolution - u_sc) *
          P.energyNorm (P.combinedNonlinearDual Q'_comb - z_sc) := by
  rw [P.sub_correctedGoal_eq hQ u_sc z_sc]
  refine (abs_add_le _ _).trans (add_le_add ?_ (P.abs_combinedBilin_le_energyNorm_mul
    (P.combinedSolution - u_sc) (P.combinedNonlinearDual Q'_comb - z_sc)))
  have hhalf : ∫ t in (0 : ℝ)..1, (1 - t) = (1 / 2 : ℝ) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t := by
      intro t _; have hsq := ((hasDerivAt_id' t).pow 2).div_const (2 : ℝ)
      rw [show ((2 : ℕ) * t ^ (2 - 1) * 1 / 2 : ℝ) = t by ring] at hsq
      exact (hasDerivAt_id' t).sub hsq
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]; norm_num
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  let e : CombV(D, P) := P.combinedSolution - u_sc
  have hf_c : Continuous (fun t : ℝ ↦ ‖(Q'_comb (u_sc + t • e) - Q'_comb P.combinedSolution) e‖) :=
    ((hQ.continuous_line_deriv u_sc e e).sub continuous_const).norm
  have hg_c : Continuous (fun t : ℝ ↦ cGoal * P.energyNorm e ^ 2 * (1 - t)) :=
    continuous_const.mul (continuous_const.sub continuous_id)
  have hm := intervalIntegral.integral_mono_on zero_le_one
    (hf_c.intervalIntegrable (μ := volume) 0 1) (hg_c.intervalIntegrable (μ := volume) 0 1)
    fun t ht ↦ ?_
  · rw [intervalIntegral.integral_const_mul, hhalf] at hm
    exact hm.trans_eq (by dsimp only [e]; ring)
  · rw [Real.norm_eq_abs]
    have hseg : u_sc + t • e - P.combinedSolution = (t - 1) • e := by
      dsimp only [e]; simp only [smul_sub, sub_smul, one_smul]; abel
    have hen : P.energyNorm (u_sc + t • e - P.combinedSolution) = (1 - t) * P.energyNorm e := by
      rw [hseg, P.energyNorm_smul, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
    exact (hLip (u_sc + t • e) P.combinedSolution e).trans_eq (by rw [hen]; ring)
/-- Linear goal error bound `|g u - Q̄(u_sc, z_sc)| ≤ |||u - u_sc||| * |||z - z_sc|||`. -/
theorem abs_sub_correctedGoal_strongDual_le (g : StrongDual ℝ CombV(D, P))
    (u_sc z_sc : CombV(D, P)) :
    |g P.combinedSolution - P.correctedGoal g u_sc z_sc| ≤
      P.energyNorm (P.combinedSolution - u_sc) *
        P.energyNorm (P.combinedNonlinearDual (fun _ ↦ g) - z_sc) := by
  simpa using P.abs_sub_correctedGoal_le (isGateauxC1_strongDual g)
    (satisfiesGateauxLip_const P g) u_sc z_sc
end ParamEllipticProblem
end Papers.arxiv_2406_05028
