module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basil M. Idrees, Shivangi Dubey Sharma,
   Ketan Rajawat, "Analysis of Decentralized Stochastic Successive Convex Approximation for
   composite non-convex problems", arXiv:2405.07100 (v4), https://arxiv.org/abs/2405.07100.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07100.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Intended-Domain Non-Vacuity Witness for D-MSSCA

Constructs a non-degenerate decentralized stochastic composite optimization instance on a
connected 3-node path network (`W` non-complete doubly stochastic symmetric mixing matrix,
dimension `d = 1`, non-smooth regularizer `h(x) = ‖x‖`, closed ball constraint `‖x‖^2 ≤ 1`,
Rademacher stochastic oracle with `σ_i = 1`, and prox-linear surrogate `μ = 2`) and proves that
all standing assumptions `A1`–`A7`, surrogate regularity, feasibility, and `0 < α, β < 1` hold
simultaneously.

## Main declarations

* `nonvacuity_dmsca_witness`: joint satisfiability witness of `A1`–`A7`, surrogate regularity,
  and feasible stepsizes on a connected 3-node path graph.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2405_07100

private def path3Graph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp_all⟩

private def path3W : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 / 3, 1 / 3, 0; 1 / 3, 1 / 3, 1 / 3; 0, 1 / 3, 2 / 3]

private lemma path3_isCommunicationNetwork : IsCommunicationNetwork path3Graph path3W := by
  have hconn : path3Graph.Connected := ⟨fun i j ↦ by
    have h01 : path3Graph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
    have h12 : path3Graph.Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    fin_cases i <;> fin_cases j <;> first
      | exact SimpleGraph.Reachable.refl _ | exact h01.reachable | exact h12.reachable
      | exact h01.symm.reachable | exact h12.symm.reachable
      | exact h01.reachable.trans h12.reachable | exact (h01.reachable.trans h12.reachable).symm⟩
  refine ⟨hconn, mem_doublyStochastic_iff_sum.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩, ?_,
    fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [path3W]
  · fin_cases i <;> norm_num [path3W, Fin.sum_univ_three]
  · fin_cases j <;> norm_num [path3W, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [path3W]
  · fin_cases i <;> norm_num [path3W]
  · fin_cases i <;> fin_cases j <;> simp [path3W, path3Graph] at hij ⊢

/-- Joint non-vacuity witness: on a connected 3-node path network with non-complete `W`,
`d = 1`, non-smooth `h(x) = ‖x‖`, ball constraint `g(x) = ‖x‖² - 1 ≤ 0`, Rademacher oracle
with nonzero variance `σ_i = 1`, and prox-linear surrogate `μ = 2`, every standing assumption
`A1`–`A7`, surrogate regularity, feasibility, and `0 < α, β < 1` is simultaneously satisfied. -/
theorem nonvacuity_dmsca_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ν : Fin 3 → Measure ℝ) (G : SimpleGraph (Fin 3)) (cfg : DMsscaMethod Ω ℝ 3 1 1)
      (f : Fin 3 → StateSpace 1 → ℝ → ℝ) (u : Fin 3 → StateSpace 1 → ℝ)
      (gradU : Fin 3 → StateSpace 1 → StateSpace 1) (σ : Fin 3 → ℝ) (L μ : ℝ),
      IsCommunicationNetwork G cfg.W ∧ IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep ∧
      IsStochasticOracleMeasurable f cfg.gradF ∧ IsObjectiveBoundedBelow u cfg.h ∧
      (∀ i x, HasFDerivAt (u i) (innerSL ℝ (gradU i x)) x) ∧
      IsUnbiasedGrad cfg.gradF gradU ν ∧ IsBoundedVariance cfg.gradF gradU ν σ ∧
      (∀ i, σ i = 1) ∧ IsMeanSquaredSmooth L cfg.gradF ν ∧
      IsSurrogateDiff cfg.fHat cfg.gradFHat ∧ IsTangentMatching cfg.gradF cfg.gradFHat ∧
      IsStronglyConvexSurrogate μ cfg.fHat ∧ IsSmoothSurrogate μ cfg.gradFHat ∧
      IsSurrogateMeasurable cfg.fHat cfg.gradFHat ∧ ConvexOn ℝ Set.univ cfg.h ∧
      ConvexOn ℝ Set.univ cfg.g ∧ cfg.xInit ∈ feasibleSet cfg.g ∧
      0 < cfg.α ∧ cfg.α < 1 ∧ 0 < cfg.β ∧ cfg.β < 1 := by
  let Ω := SampleIndex 1 3 → ℝ
  let ν : Fin 3 → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  let P : Measure Ω := Measure.infinitePi fun _ ↦ TauCeti.Probability.rademacherMeasure
  let e0 : StateSpace 1 := EuclideanSpace.single 0 1
  let f : Fin 3 → StateSpace 1 → ℝ → ℝ := fun i x ξ ↦ ((i : ℝ) + 1) / 2 * ‖x‖ ^ 2 + ξ * x 0
  let gradF : Fin 3 → StateSpace 1 → ℝ → StateSpace 1 := fun i x ξ ↦ ((i : ℝ) + 1) • x + ξ • e0
  let u : Fin 3 → StateSpace 1 → ℝ := fun i x ↦ ((i : ℝ) + 1) / 2 * ‖x‖ ^ 2
  let gradU : Fin 3 → StateSpace 1 → StateSpace 1 := fun i x ↦ ((i : ℝ) + 1) • x
  let cfg : DMsscaMethod Ω ℝ 3 1 1 :=
    { W := path3W, α := 1 / 2, β := 1 / 4, xInit := 0, gradF := gradF,
      fHat := proxLinearSurrogate f gradF 2, gradFHat := proxLinearSurrogateGrad gradF 2,
      h := fun x ↦ ‖x‖, g := fun x ↦ ‖x‖ ^ 2 - 1,
      ξInit := fun i r ω ↦ ω (Sum.inl (i, r)), ξStep := fun k i ω ↦ ω (Sum.inr (k, i)) }
  have hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep := by
    refine ⟨?_, fun _ _ ↦ measurable_pi_apply _, fun _ _ ↦ measurable_pi_apply _,
      fun i r ↦ (measurePreserving_eval_infinitePi _ (Sum.inl (i, r))).map_eq,
      fun k i ↦ (measurePreserving_eval_infinitePi _ (Sum.inr (k, i))).map_eq⟩
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun idx ↦ by
      rcases idx with ⟨i, r⟩ | ⟨k, i⟩ <;> exact measurable_pi_apply _)]
    simp_rw [show (fun a idx ↦ sampleProcess cfg.ξInit cfg.ξStep idx a) = id from
      funext fun a ↦ funext fun idx ↦ by rcases idx with ⟨i, r⟩ | ⟨k, i⟩ <;> rfl, Measure.map_id]
    have hmap : (fun idx ↦ Measure.map (sampleProcess cfg.ξInit cfg.ξStep idx) P) =
        fun _ ↦ TauCeti.Probability.rademacherMeasure := funext fun idx ↦ by
      simpa [show sampleProcess cfg.ξInit cfg.ξStep idx = Function.eval idx from funext fun ω ↦ by
        rcases idx with ⟨a, b⟩ | ⟨a, b⟩ <;> rfl] using
        (measurePreserving_eval_infinitePi
          (fun _ ↦ TauCeti.Probability.rademacherMeasure) idx).map_eq
    rw [hmap]
  have hMeas : IsStochasticOracleMeasurable f cfg.gradF := ⟨fun i ↦
    (((continuous_norm.comp (continuous_fst (X := StateSpace 1))).pow 2 |>.const_mul _).add
      (continuous_snd.mul ((PiLp.continuous_apply 2 _ 0).comp continuous_fst))).measurable,
    fun i ↦ (((continuous_fst (X := StateSpace 1)).const_smul ((i : ℝ) + 1)).add
      (continuous_snd.smul continuous_const)).measurable⟩
  have hBdd : IsObjectiveBoundedBelow u cfg.h := ⟨0, fun y ⟨x, hx⟩ ↦ by
    rw [← hx, globalObjective_def, globalSmooth_def]
    positivity [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 3)))
      fun i _ ↦ show 0 ≤ u i x by dsimp [u]; positivity]⟩
  have huDeriv : ∀ i x, HasFDerivAt (u i) (innerSL ℝ (gradU i x)) x := fun i x ↦
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (((i : ℝ) + 1) / 2)).congr_fderiv
      (by ext v; simp [gradU]; ring)
  have hMem : ∀ i x, MemLp (cfg.gradF i x) 2 (ν i) := fun i x ↦ by
    have hc : Continuous fun ξ : ℝ ↦ ((i : ℝ) + 1) • x + ξ • e0 :=
      continuous_const.add (continuous_id.smul continuous_const)
    refine MemLp.mono' (memLp_const (max ‖gradF i x 1‖ ‖gradF i x (-1)‖))
      hc.measurable.aestronglyMeasurable ?_
    have hae : ∀ᵐ ξ ∂TauCeti.Probability.rademacherMeasure, ξ = 1 ∨ ξ = -1 :=
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id
    filter_upwards [hae] with ξ hξ
    rcases hξ with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hUnb : IsUnbiasedGrad cfg.gradF gradU ν := ⟨hMem, fun i x ↦ by
    rw [show ν i = TauCeti.Probability.rademacherMeasure from rfl,
      TauCeti.Probability.integral_rademacherMeasure]; dsimp [gradF, gradU]; module⟩
  have hVar : IsBoundedVariance cfg.gradF gradU ν (fun _ ↦ 1) :=
    ⟨fun _ ↦ zero_le_one, hMem, fun i x ↦ by
      have hsub : ∀ ξ : ℝ, ‖gradF i x ξ - gradU i x‖ ^ 2 = ξ ^ 2 := fun ξ ↦ by
        have he1 : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.single]
        dsimp only [gradF, gradU]; rw [add_sub_cancel_left, norm_smul, he1, mul_one]
        exact sq_abs ξ
      rw [show (fun ξ ↦ ‖gradF i x ξ - gradU i x‖ ^ 2) = fun ξ : ℝ ↦ ξ ^ 2 from funext hsub]
      rw [show ν i = TauCeti.Probability.rademacherMeasure from rfl,
        TauCeti.Probability.integral_rademacherMeasure]; norm_num⟩
  have hSm : IsSamplewiseSmooth 3 f cfg.gradF := ⟨by norm_num, fun i ξ ↦ ⟨by norm_num, fun x ↦ by
    have h1 : HasFDerivAt (fun z : StateSpace 1 ↦ ((i : ℝ) + 1) / 2 * ‖z‖ ^ 2)
        (innerSL ℝ (((i : ℝ) + 1) • x)) x :=
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (((i : ℝ) + 1) / 2)).congr_fderiv
        (by ext v; simp; ring)
    have h2 : HasFDerivAt (fun z : StateSpace 1 ↦ ξ * z 0) (innerSL ℝ (ξ • e0)) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.const_mul ξ).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [e0, EuclideanSpace.inner_single_left])
    refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    change (innerSL ℝ (((i : ℝ) + 1) • x) + innerSL ℝ (ξ • e0)) v = innerSL ℝ (gradF i x ξ) v
    rw [← map_add], fun x y ↦ by
    have hi : (i : ℝ) + 1 ≤ 3 := by fin_cases i <;> norm_num
    dsimp only [gradF]; rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (show 0 ≤ (i : ℝ) + 1 by positivity)]
    exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)⟩⟩
  have hgg : ConvexOn ℝ Set.univ cfg.g := ((strongConvexOn_iff_convex.mpr (by
    simpa using (convexOn_const (0 : ℝ) convex_univ :
      ConvexOn ℝ Set.univ (fun _ : StateSpace 1 ↦ (0 : ℝ)))) :
    StrongConvexOn Set.univ 2 (fun x : StateSpace 1 ↦ ‖x‖ ^ 2)).convexOn
    (fun _ ↦ by positivity)).sub (concaveOn_const 1 convex_univ)
  refine ⟨Ω, inferInstance, P, inferInstance, ν, path3Graph, cfg, f, u, gradU, fun _ ↦ 1, 3, 2,
    path3_isCommunicationNetwork, hOra, hMeas, hBdd, huDeriv, hUnb, hVar, fun _ ↦ rfl,
    hSm.isMeanSquaredSmooth hMem, isSurrogateDiff_proxLinearSurrogate f gradF 2,
    isTangentMatching_proxLinearSurrogate gradF 2,
    isStronglyConvexSurrogate_proxLinearSurrogate f gradF (by norm_num),
    isSmoothSurrogate_proxLinearSurrogate gradF (by norm_num),
    isSurrogateMeasurable_proxLinearSurrogate hMeas, convexOn_norm convex_univ, hgg,
    by rw [mem_feasibleSet_iff]; norm_num [cfg], by norm_num, by norm_num, by norm_num, by norm_num⟩

end Papers.arxiv_2405_07100
