module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Bian, Jeroen S. W. Lamb, Tiago
   Pereira, "Mean-field and Fluctuations for Hub Dynamics in Heterogeneous Random Networks",
   arXiv:2408.11178, https://arxiv.org/abs/2408.11178, DOI:
   https://doi.org/10.1007/s00220-025-05335-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11178.ContractionShadowing
public import Papers.arxiv_2408_11178.PowerLawGraph
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.UniformOn

import PaperLib.Dynamics.Ergodic.RandomDynamicalSystem.ContractionErgodic
import PaperLib.Dynamics.Ergodic.RandomDynamicalSystem.Product
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2408_11178.LocallyStarLikeReduction
import Papers.arxiv_2408_11178.SineBerryEsseen

/-!
# Main Theorems on Star and Power-Law Network Hub Dynamics (`arXiv:2408.11178v2`)

Formalizes the canonical Example 1.2 coupled network random dynamical system (`eq:network_dynamics`,
`eq:star_dynamics`), proves Theorem A(i)–(iii) on the star network (`sec:intro_informal_star`,
`sec:proof_theorem_A`), proves Theorem C(i)–(iii) on locally star-like networks together with its
asymptotic composition with Theorem B on Chung--Lu power-law random graphs (`sec:intro_informa_PL`,
`sec:proof_theorem_C`), and constructs joint intended-domain witnesses under standard Lean axioms.
-/

public section

open scoped Real NNReal Topology ENNReal

namespace Papers.arxiv_2408_11178

open MeasureTheory ProbabilityTheory Filter
open SimpleGraph (starGraph)

/-! ## Section 1: Canonical Example 1.2 Network Probability Space & Per-Node Coupled Orbit -/

/-- Canonical i.i.d. uniform Bernoulli noise measure on `(V × ℕ) → Fin 4` (`arXiv:2408.11178v2`). -/
noncomputable def exampleNoiseMeasure (V : Type*) : Measure ((V × ℕ) → Fin 4) :=
  Measure.infinitePi fun _ : V × ℕ ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))

theorem exampleNoiseMeasure_def (V : Type*) : exampleNoiseMeasure V =
    Measure.infinitePi fun _ : V × ℕ ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4)) := by
  rfl

instance instIsProbabilityMeasureExampleNoiseMeasure (V : Type*) :
    IsProbabilityMeasure (exampleNoiseMeasure V) := by rw [exampleNoiseMeasure_def]; infer_instance

/-- Canonical time-shift `θ` on `(V × ℕ) → Fin 4` advancing the time coordinate at every node. -/
def exampleNoiseShift (V : Type*) (ω : (V × ℕ) → Fin 4) (p : V × ℕ) : Fin 4 := ω (p.1, p.2 + 1)

@[simp, grind =] theorem exampleNoiseShift_apply (V : Type*) (ω : (V × ℕ) → Fin 4) (p : V × ℕ) :
    exampleNoiseShift V ω p = ω (p.1, p.2 + 1) := by rfl

@[simp, grind =] theorem iterate_exampleNoiseShift (V : Type*) (t : ℕ) (ω : (V × ℕ) → Fin 4)
    (p : V × ℕ) : (exampleNoiseShift V)^[t] ω p = ω (p.1, p.2 + t) := by
  induction t generalizing ω with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply, ih]; simp [exampleNoiseShift_apply, Nat.add_assoc]

/-- Product probability measure `Prob` on `((V × ℕ) → Fin 4) × (V → UnitAddCircle)` (L365). -/
noncomputable def exampleProbMeasure (V : Type*) [Fintype V] :
    Measure (((V × ℕ) → Fin 4) × (V → UnitAddCircle)) :=
  (exampleNoiseMeasure V).prod (Measure.pi fun _ : V ↦ AddCircle.haarAddCircle)

theorem exampleProbMeasure_def (V : Type*) [Fintype V] : exampleProbMeasure V =
    (exampleNoiseMeasure V).prod (Measure.pi fun _ : V ↦ AddCircle.haarAddCircle) := by rfl

instance instIsProbabilityMeasureExampleProbMeasure (V : Type*) [Fintype V] :
    IsProbabilityMeasure (exampleProbMeasure V) := by rw [exampleProbMeasure_def]; infer_instance

section CoupledOrbit

variable {V : Type*}

/-- One-step coupled network map of Example 1.2 with per-node noise (`eq:network_dynamics`). -/
noncomputable def exampleNetworkStep [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) (ω : (V × ℕ) → Fin 4) (x : V → UnitAddCircle) (i : V) : UnitAddCircle :=
  exampleContraction (ω (i, 0)) (x i) + (((α / (G.maxDegree : ℝ)) *
    ∑ j ∈ G.neighborFinset i, exampleCoupling (ω (i, 0)) (x i) (x j) : ℝ) : UnitAddCircle)

theorem exampleNetworkStep_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) (ω : (V × ℕ) → Fin 4) (x : V → UnitAddCircle) (i : V) :
    exampleNetworkStep G α ω x i = exampleContraction (ω (i, 0)) (x i) + (((α / (G.maxDegree : ℝ)) *
      ∑ j ∈ G.neighborFinset i, exampleCoupling (ω (i, 0)) (x i) (x j) : ℝ) : UnitAddCircle) := by
  rfl

/-- Coupled network trajectory of Example 1.2 driven by `exampleNoiseShift V` (L214). -/
noncomputable def exampleNetworkOrbit [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    ℕ → ((V × ℕ) → Fin 4) → (V → UnitAddCircle) → (V → UnitAddCircle)
  | 0, _, x => x
  | t + 1, ω, x => exampleNetworkStep G α ((exampleNoiseShift V)^[t] ω)
      (exampleNetworkOrbit G α t ω x)

@[simp, grind =] theorem exampleNetworkOrbit_zero [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) (ω : (V × ℕ) → Fin 4) (x : V → UnitAddCircle) :
    exampleNetworkOrbit G α 0 ω x = x := by rfl

@[simp, grind =] theorem exampleNetworkOrbit_succ [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) (t : ℕ) (ω : (V × ℕ) → Fin 4) (x : V → UnitAddCircle) :
    exampleNetworkOrbit G α (t + 1) ω x =
      exampleNetworkStep G α ((exampleNoiseShift V)^[t] ω) (exampleNetworkOrbit G α t ω x) := by rfl

/-- Mean-field fluctuation `ξ_i^t(ω, x)` at node `i` for `exampleNetworkOrbit` (L503). -/
noncomputable def exampleHubFluctuation [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (δ : ℕ) (α : ℝ) (t : ℕ) (ω : (V × ℕ) → Fin 4) (x : V → UnitAddCircle)
    (i : V) : ℝ :=
  hubFluctuation G δ AddCircle.haarAddCircle (fun u : (V × ℕ) → Fin 4 ↦ exampleCoupling (u (i, 0)))
    α ((exampleNoiseShift V)^[t] ω) (exampleNetworkOrbit G α t ω x) i

theorem exampleHubFluctuation_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (δ : ℕ) (α : ℝ) (t : ℕ) (ω : (V × ℕ) → Fin 4) (x : V → UnitAddCircle)
    (i : V) : exampleHubFluctuation G δ α t ω x i = hubFluctuation G δ AddCircle.haarAddCircle
      (fun u : (V × ℕ) → Fin 4 ↦ exampleCoupling (u (i, 0))) α
      ((exampleNoiseShift V)^[t] ω) (exampleNetworkOrbit G α t ω x) i := by rfl

/-- Mean-field fluctuation `ξ^t(ω, x)` at hub `0` of `starGraph (0 : Fin (L + 1))` (L306). -/
noncomputable def exampleStarFluctuation (L : ℕ) (α : ℝ) (t : ℕ)
    (ω : (Fin (L + 1) × ℕ) → Fin 4) (x : Fin (L + 1) → UnitAddCircle) : ℝ :=
  starFluctuation L AddCircle.haarAddCircle
    (fun u : (Fin (L + 1) × ℕ) → Fin 4 ↦ exampleCoupling (u (0, 0))) α
    ((exampleNoiseShift (Fin (L + 1)))^[t] ω)
    (exampleNetworkOrbit (starGraph (0 : Fin (L + 1))) α t ω x)

theorem exampleStarFluctuation_def (L : ℕ) (α : ℝ) (t : ℕ) (ω : (Fin (L + 1) × ℕ) → Fin 4)
    (x : Fin (L + 1) → UnitAddCircle) : exampleStarFluctuation L α t ω x =
      starFluctuation L AddCircle.haarAddCircle
        (fun u : (Fin (L + 1) × ℕ) → Fin 4 ↦ exampleCoupling (u (0, 0))) α
        ((exampleNoiseShift (Fin (L + 1)))^[t] ω)
        (exampleNetworkOrbit (starGraph (0 : Fin (L + 1))) α t ω x) := by rfl

/-- Isolated single-node random cocycle iterating `exampleContraction` along `t ↦ ω (i, t)`. -/
noncomputable def exampleNodeCocycle (i : V) : ℕ → ((V × ℕ) → Fin 4) → UnitAddCircle → UnitAddCircle
  | 0, _, x => x
  | t + 1, ω, x => exampleContraction (ω (i, t)) (exampleNodeCocycle i t ω x)

@[simp, grind =] theorem exampleNodeCocycle_zero (i : V) (ω : (V × ℕ) → Fin 4) (x : UnitAddCircle) :
    exampleNodeCocycle i 0 ω x = x := by rfl

@[simp, grind =] theorem exampleNodeCocycle_succ (i : V) (t : ℕ) (ω : (V × ℕ) → Fin 4)
    (x : UnitAddCircle) : exampleNodeCocycle i (t + 1) ω x =
      exampleContraction (ω (i, t)) (exampleNodeCocycle i t ω x) := by rfl

/-- One-step decomposition into `reducedHubStep` plus `exampleHubFluctuation` mod `1` (L497–503). -/
theorem exampleNetworkOrbit_succ_eq_reducedHubStep_add_exampleHubFluctuation [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ) (α : ℝ) (t : ℕ)
    (ω : (V × ℕ) → Fin 4) (x : V → UnitAddCircle) (i : V) :
    exampleNetworkOrbit G α (t + 1) ω x i =
      reducedHubStep (fun u : (V × ℕ) → Fin 4 ↦ exampleContraction (u (i, 0)))
        AddCircle.haarAddCircle (fun u : (V × ℕ) → Fin 4 ↦ exampleCoupling (u (i, 0)))
        (effCoupling G δ α i) ((exampleNoiseShift V)^[t] ω) (exampleNetworkOrbit G α t ω x i) +
      ((exampleHubFluctuation G δ α t ω x i : ℝ) : UnitAddCircle) := by
  rw [exampleNetworkOrbit_succ, exampleNetworkStep_def, reducedHubStep_def,
    exampleHubFluctuation_def, hubFluctuation_def, add_assoc]
  congr 1; rw [← QuotientAddGroup.mk_add, add_sub_cancel]

/-- One-step decomposition at hub `0` of `starGraph (0 : Fin (L + 1))` (`1 ≤ L`, L298–306). -/
theorem exampleNetworkOrbit_starGraph_succ_zero {L : ℕ} (hL : 1 ≤ L) (α : ℝ) (t : ℕ)
    (ω : (Fin (L + 1) × ℕ) → Fin 4) (x : Fin (L + 1) → UnitAddCircle) :
    exampleNetworkOrbit (starGraph (0 : Fin (L + 1))) α (t + 1) ω x 0 =
      reducedHubStep (fun u : (Fin (L + 1) × ℕ) → Fin 4 ↦ exampleContraction (u (0, 0)))
        AddCircle.haarAddCircle (fun u : (Fin (L + 1) × ℕ) → Fin 4 ↦ exampleCoupling (u (0, 0))) α
        ((exampleNoiseShift (Fin (L + 1)))^[t] ω)
        (exampleNetworkOrbit (starGraph (0 : Fin (L + 1))) α t ω x 0) +
      ((exampleStarFluctuation L α t ω x : ℝ) : UnitAddCircle) := by
  have h1 := exampleNetworkOrbit_succ_eq_reducedHubStep_add_exampleHubFluctuation
    (starGraph (0 : Fin (L + 1))) 1 α t ω x 0
  rwa [effCoupling_starGraph_zero hL α, exampleHubFluctuation_def,
    hubFluctuation_starGraph_zero_eq_starFluctuation hL, ← exampleStarFluctuation_def] at h1

/-- For `1 ≤ L`, `exampleStarFluctuation` equals the leaf ensemble average of `circleSin` (L306). -/
theorem exampleStarFluctuation_eq_avg_circleSin {L : ℕ} (hL : 1 ≤ L) (α : ℝ) (t : ℕ)
    (ω : (Fin (L + 1) × ℕ) → Fin 4) (x : Fin (L + 1) → UnitAddCircle) :
    exampleStarFluctuation L α t ω x = (α / (L : ℝ)) * ∑ j : Fin L,
      circleSin (exampleNetworkOrbit (starGraph (0 : Fin (L + 1))) α t ω x j.succ) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [exampleStarFluctuation_def, starFluctuation_def, integral_exampleCoupling_haarAddCircle]
  simp_rw [exampleCoupling_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; field_simp [hL0]; ring

/-- Geometric-series low-degree shadowing: any node `j` of degree `≤ δ` (`1 ≤ G.maxDegree`, `0 ≤ α`)
stays within `17 * α * δ / (3 * G.maxDegree)` of `exampleNodeCocycle j` (L1700, L1707). -/
theorem dist_exampleNetworkOrbit_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {δ : ℕ} {j : V} (hdeg : G.degree j ≤ δ) (hGmax : 1 ≤ G.maxDegree) {α : ℝ} (hα : 0 ≤ α)
    (t : ℕ) (ω : (V × ℕ) → Fin 4) (x : V → UnitAddCircle) :
    dist (exampleNetworkOrbit G α t ω x j) (exampleNodeCocycle j t ω (x j)) ≤
      17 * α * (δ : ℝ) / (3 * (G.maxDegree : ℝ)) := by
  have hmax : (0 : ℝ) < (G.maxDegree : ℝ) := Nat.cast_pos.mpr hGmax
  induction t with
  | zero => rw [exampleNetworkOrbit_zero, exampleNodeCocycle_zero, _root_.dist_self]; positivity
  | succ t ih =>
    let xt := exampleNetworkOrbit G α t ω x
    let c : ℝ := (α / (G.maxDegree : ℝ)) *
      ∑ k ∈ G.neighborFinset j, exampleCoupling (ω (j, t)) (xt j) (xt k)
    rw [exampleNetworkOrbit_succ, exampleNetworkStep_def, exampleNodeCocycle_succ]
    simp only [iterate_exampleNoiseShift, zero_add]
    have htri : dist (exampleContraction (ω (j, t)) (xt j) + (c : UnitAddCircle))
          (exampleContraction (ω (j, t)) (exampleNodeCocycle j t ω (x j))) ≤
        dist (exampleContraction (ω (j, t)) (xt j))
          (exampleContraction (ω (j, t)) (exampleNodeCocycle j t ω (x j))) +
          ‖(c : UnitAddCircle)‖ := by
      rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm]; exact norm_add_le _ _
    have h1 := (dist_exampleContraction_le (ω (j, t)) (xt j) _).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))
    have hsum : |∑ k ∈ G.neighborFinset j, exampleCoupling (ω (j, t)) (xt j) (xt k)| ≤
        (δ : ℝ) * (17 / 6 : ℝ) :=
      ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k _ ↦ abs_exampleCoupling_le (ω (j, t)) (xt j) (xt k))).trans
        (by rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdeg) (by norm_num))
    have h2 : ‖(c : UnitAddCircle)‖ ≤ 17 * α * (δ : ℝ) / (6 * (G.maxDegree : ℝ)) := by
      refine (by rw [UnitAddCircle.norm_eq]; simpa using round_le c 0 : _ ≤ |c|).trans ?_
      dsimp only [c]; rw [abs_mul, abs_of_nonneg (div_nonneg hα hmax.le)]
      exact (mul_le_mul_of_nonneg_left hsum (div_nonneg hα hmax.le)).trans_eq (by ring)
    exact htri.trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Star-leaf shadowing bound `≤ 17 * α / (3 * L)` for `exampleNetworkOrbit` (`1 ≤ L`, L1700). -/
theorem dist_exampleNetworkOrbit_starGraph_succ_le {L : ℕ} (hL : 1 ≤ L) {α : ℝ} (hα : 0 ≤ α)
    (t : ℕ) (ω : (Fin (L + 1) × ℕ) → Fin 4) (x : Fin (L + 1) → UnitAddCircle) (j : Fin L) :
    dist (exampleNetworkOrbit (starGraph (0 : Fin (L + 1))) α t ω x j.succ)
        (exampleNodeCocycle j.succ t ω (x j.succ)) ≤ 17 * α / (3 * (L : ℝ)) := by
  have hGmax : 1 ≤ (starGraph (0 : Fin (L + 1))).maxDegree := by rwa [maxDegree_starGraph_zero hL]
  have hdeg : (starGraph (0 : Fin (L + 1))).degree j.succ ≤ 1 := by rw [degree_starGraph_succ]
  refine (dist_exampleNetworkOrbit_le (starGraph (0 : Fin (L + 1))) hdeg hGmax hα t ω x).trans_eq ?_
  rw [maxDegree_starGraph_zero hL]; ring

private lemma iIndepFun_exampleNoiseEval (V : Type*) :
    iIndepFun (fun q : V × ℕ ↦ fun ω : (V × ℕ) → Fin 4 ↦ ω q) (exampleNoiseMeasure V) := by
  let ν := ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))
  rw [exampleNoiseMeasure_def]
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map fun q ↦ measurable_pi_apply q).mpr ?_
  rw [show (fun (ω : (V × ℕ) → Fin 4) q ↦ ω q) = id from rfl, Measure.map_id]
  exact (congrArg Measure.infinitePi
    (funext fun q ↦ Measure.infinitePi_map_eval (μ := fun _ ↦ ν) q)).symm

/-- `exampleNodeCocycle i` is a uniform contraction RDS with rate `1 / 2` over `exampleNoiseShift`.
-/
theorem isUniformContractionRDS_exampleNodeCocycle (i : V) :
    Dynamics.IsUniformContractionRDS (exampleNoiseMeasure V) (exampleNoiseShift V)
      (exampleNodeCocycle i) (1 / 2) := by
  have hmp : MeasurePreserving (exampleNoiseShift V)
      (exampleNoiseMeasure V) (exampleNoiseMeasure V) := by
    rw [exampleNoiseMeasure_def]
    exact ⟨measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (p.1, p.2 + 1),
      Measure.map_infinitePi_infinitePi_of_inj fun p₁ p₂ h ↦
        Prod.ext (Prod.mk.inj h).1 (Nat.succ.inj (Prod.mk.inj h).2)⟩
  have hmeas1 : Measurable fun q : Fin 4 × UnitAddCircle ↦ exampleContraction q.1 q.2 :=
    (continuous_prod_of_discrete_left.mpr continuous_exampleContraction).measurable
  have hcoc : Dynamics.IsRandomCocycle (exampleNoiseShift V) (exampleNodeCocycle i) :=
    ⟨fun t ↦ by induction t with
      | zero => exact measurable_snd
      | succ t ih =>
        exact hmeas1.comp (((measurable_pi_apply (i, t)).comp measurable_fst).prodMk ih),
     fun _ _ ↦ rfl, fun t s ω x ↦ by induction t with
      | zero => simp
      | succ t ih => rw [Nat.succ_add, exampleNodeCocycle_succ, exampleNodeCocycle_succ, ih,
          iterate_exampleNoiseShift]⟩
  have hcont1 : ∀ ω : (V × ℕ) → Fin 4, Continuous (exampleNodeCocycle i 1 ω) :=
    fun ω ↦ continuous_exampleContraction (ω (i, 0))
  let stepOfFin4 : Fin 4 → C(UnitAddCircle, UnitAddCircle) :=
    fun a ↦ ⟨exampleContraction a, continuous_exampleContraction a⟩
  have hcomp : Dynamics.rdsStepMap (exampleNoiseShift V) (exampleNodeCocycle i) hcont1 =
      fun t ↦ stepOfFin4 ∘ (fun ω : (V × ℕ) → Fin 4 ↦ ω (i, t)) := by
    ext t ω x; simp [Dynamics.rdsStepMap_apply, stepOfFin4, exampleNodeCocycle]
  exact ⟨⟨hmp, hcoc, hcont1, hcomp ▸ ((iIndepFun_exampleNoiseEval V).precomp
    (g := fun t : ℕ ↦ (i, t)) fun _ _ h ↦ (Prod.mk.inj h).2).comp (fun _ ↦ stepOfFin4)
    (fun _ ↦ measurable_of_countable _)⟩, by norm_num, by norm_num,
    fun ω x y ↦ dist_exampleContraction_le (ω (i, 0)) x y⟩

/-- The Letac coding map of `exampleNodeCocycle i` pushes `exampleNoiseMeasure V` forward to
`AddCircle.haarAddCircle`. -/
theorem map_rdsCodingMap_exampleNodeCocycle (i : V) :
    (exampleNoiseMeasure V).map
      (Dynamics.rdsCodingMap (exampleNoiseShift V) (exampleNodeCocycle i) 0) =
    AddCircle.haarAddCircle := by
  let hφ := isUniformContractionRDS_exampleNodeCocycle i
  let ν := ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))
  symm; refine Dynamics.stationary_eq_map_rdsCodingMap hφ 0 ?_
  rw [Dynamics.invariant_rdsTransitionKernel_iff_forall_integral_eq]; intro g
  have hmarg : (exampleNoiseMeasure V).map (fun ω ↦ ω (i, 0)) = ν := by
    rw [exampleNoiseMeasure_def]; exact Measure.infinitePi_map_eval (μ := fun _ ↦ ν) (i, 0)
  have hν_real : ∀ a : Fin 4, ν.real {a} = (4 : ℝ)⁻¹ := fun a ↦ by
    have h1 : ν {a} = (1 : ℝ≥0∞) / 4 := by simp [ν, ProbabilityTheory.uniformOn_univ]
    simp [Measure.real, h1]
  have hker : ∀ x : UnitAddCircle, ∫ y, g y ∂(Dynamics.rdsTransitionKernel (exampleNoiseMeasure V)
      (exampleNodeCocycle i) (hφ.isIIDContinuousRDS.isRandomCocycle.measurable 1) x) =
      (4 : ℝ)⁻¹ * ∑ a : Fin 4, g (exampleContraction a x) := fun x ↦ by
    rw [Dynamics.integral_rdsTransitionKernel _ g g.continuous x]
    have hmap := integral_map (μ := exampleNoiseMeasure V)
      (measurable_pi_apply (i, 0)).aemeasurable (f := fun a : Fin 4 ↦ g (exampleContraction a x))
      (measurable_of_countable _).aestronglyMeasurable
    rw [hmarg] at hmap
    change ∫ ω, g (exampleContraction (ω (i, 0)) x) ∂exampleNoiseMeasure V = _
    rw [← hmap, integral_fintype .of_finite]; simp_rw [smul_eq_mul, hν_real, ← Finset.mul_sum]
  simp_rw [hker]
  have hint : ∀ a : Fin 4, Integrable (fun x : UnitAddCircle ↦ g (exampleContraction a x))
      AddCircle.haarAddCircle := fun a ↦
    (g.continuous.comp (continuous_exampleContraction a)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h01 := integral_add (hint 0) (hint 1)
  have h012 := integral_add ((hint 0).add (hint 1)) (hint 2)
  have h0123 := integral_add (((hint 0).add (hint 1)).add (hint 2)) (hint 3)
  dsimp only [Pi.add_apply] at h01 h012 h0123
  rw [integral_const_mul, show ∫ x : UnitAddCircle, (∑ a : Fin 4, g (exampleContraction a x))
      ∂AddCircle.haarAddCircle = ∑ a : Fin 4, ∫ x : UnitAddCircle, g (exampleContraction a x)
      ∂AddCircle.haarAddCircle by simp_rw [Fin.sum_univ_four]; rw [h0123, h012, h01]]
  exact exampleContraction_haar_stationary (g.integrable (μ := AddCircle.haarAddCircle))

private lemma rdsPi_exampleNodeCocycle_stat {ι : Type*} [Fintype ι] [Nonempty ι] (emb : ι ↪ V) :
    Dynamics.IsUniformContractionRDS (exampleNoiseMeasure V) (exampleNoiseShift V)
      (Dynamics.rdsPi fun j : ι ↦ exampleNodeCocycle (emb j)) (1 / 2) ∧
    (exampleNoiseMeasure V).map (Dynamics.rdsCodingMap (exampleNoiseShift V)
      (Dynamics.rdsPi fun j : ι ↦ exampleNodeCocycle (emb j)) 0) =
      Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle := by
  let stepOfFin4 : Fin 4 → C(UnitAddCircle, UnitAddCircle) :=
    fun a ↦ ⟨exampleContraction a, continuous_exampleContraction a⟩
  let hφ := fun j : ι ↦ isUniformContractionRDS_exampleNodeCocycle (emb j)
  have hcomp : (fun p : ι × ℕ ↦ Dynamics.rdsStepMap (exampleNoiseShift V)
      (exampleNodeCocycle (emb p.1)) (hφ p.1).isIIDContinuousRDS.continuous_one p.2) =
      fun p : ι × ℕ ↦ stepOfFin4 ∘ fun ω ↦ ω (emb p.1, p.2) := by
    ext p ω x; simp [Dynamics.rdsStepMap_apply, stepOfFin4, exampleNodeCocycle]
  have hind : iIndepFun (fun p : ι × ℕ ↦ Dynamics.rdsStepMap (exampleNoiseShift V)
      (exampleNodeCocycle (emb p.1)) (hφ p.1).isIIDContinuousRDS.continuous_one p.2)
      (exampleNoiseMeasure V) := hcomp ▸ ((iIndepFun_exampleNoiseEval V).precomp
    (g := fun p : ι × ℕ ↦ (emb p.1, p.2))
    fun p₁ p₂ h ↦ Prod.ext (emb.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2).comp
    (fun _ ↦ stepOfFin4) (fun _ ↦ measurable_of_countable _)
  refine ⟨Dynamics.isUniformContractionRDS_pi hφ hind, ?_⟩
  rw [Pi.zero_def, Dynamics.map_rdsCodingMap_pi_eq_pi hφ hind 0,
    funext fun j ↦ map_rdsCodingMap_exampleNodeCocycle (emb j)]

private lemma ae_tendsto_cesaro_emb {ι : Type*} [Fintype ι] [Nonempty ι] (emb : ι ↪ V) :
    ∀ᵐ ω ∂exampleNoiseMeasure V, ∀ y : ι → UnitAddCircle, ∀ f : C(ι → UnitAddCircle, ℝ),
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          f (fun j : ι ↦ exampleNodeCocycle (emb j) t ω (y j)))
        atTop (𝓝 (∫ z, f z ∂(Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle))) := by
  obtain ⟨hpi, hstat⟩ := rdsPi_exampleNodeCocycle_stat emb
  obtain ⟨Ω₀, hΩ₀_meas, hΩ₀_prob, hΩ₀_typ⟩ :=
    Dynamics.exists_ae_forall_tendsto_discreteEmpirical_of_isUniformContractionRDS hpi 0
  have hae : ∀ᵐ ω ∂exampleNoiseMeasure V, ω ∈ Ω₀ := by
    rw [ae_iff]; change (exampleNoiseMeasure V) Ω₀ᶜ = 0
    rw [measure_compl hΩ₀_meas (measure_ne_top _ Ω₀), hΩ₀_prob, measure_univ, tsub_self]
  filter_upwards [hae] with ω hω y f
  have h1 := tendsto_cesaro_of_tendsto_discreteEmpiricalProbMeasure (hΩ₀_typ ω hω y) f
  rwa [ProbabilityMeasure.coe_mk, hstat] at h1

/-- Almost-sure uniform-in-initial-state `Haar^S`-typicality over any nonempty `S : Finset V`. -/
theorem ae_tendsto_cesaro_exampleNodeCocycle {S : Finset V} (hS : S.Nonempty) :
    ∀ᵐ ω ∂exampleNoiseMeasure V, ∀ x : V → UnitAddCircle, ∀ f : C(↥S → UnitAddCircle, ℝ),
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          f (fun j : ↥S ↦ exampleNodeCocycle j.1 t ω (x j.1)))
        atTop (𝓝 (∫ z, f z ∂(Measure.pi fun _ : ↥S ↦ AddCircle.haarAddCircle))) := by
  have : Nonempty ↥S := hS.to_subtype
  filter_upwards [ae_tendsto_cesaro_emb (Function.Embedding.subtype (· ∈ S))] with ω hω x f
  exact hω (fun j : ↥S ↦ x j.1) f

private lemma measurePreserving_pi_emb {ι : Type*} [Fintype V] [Fintype ι] (emb : ι ↪ V) :
    MeasurePreserving (fun (x : V → UnitAddCircle) (j : ι) ↦ x (emb j))
      (Measure.pi fun _ : V ↦ AddCircle.haarAddCircle)
      (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle) := by
  classical
  let m0 : Measure UnitAddCircle := AddCircle.haarAddCircle
  let P : V → Prop := fun v ↦ ∃ j : ι, emb j = v
  let e : ι ≃ {v : V // P v} :=
    ⟨fun j ↦ ⟨emb j, j, rfl⟩, fun q ↦ q.2.choose,
      fun j ↦ emb.injective (Exists.choose_spec (⟨j, rfl⟩ : P (emb j))),
      fun ⟨_, hv⟩ ↦ Subtype.ext hv.choose_spec⟩
  have hfst : MeasurePreserving Prod.fst
      ((Measure.pi fun _ : {v : V // P v} ↦ m0).prod (Measure.pi fun _ : {v : V // ¬ P v} ↦ m0))
      (Measure.pi fun _ : {v : V // P v} ↦ m0) :=
    ⟨measurable_fst, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have heq : (fun (x : V → UnitAddCircle) (j : ι) ↦ x (emb j)) =
      (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ UnitAddCircle) e.symm) ∘ Prod.fst ∘
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V ↦ UnitAddCircle) P) := by
    ext x j; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply,
      MeasurableEquiv.piEquivPiSubtypeProd, e]
  rw [heq]
  exact (MeasureTheory.measurePreserving_piCongrLeft (fun _ : ι ↦ m0) e.symm).comp
    (hfst.comp (MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : V ↦ m0) P))

private lemma measurePreserving_exampleNodeCocycle_emb {ι : Type*} [Fintype V] [Fintype ι]
    [Nonempty ι] (emb : ι ↪ V) (t : ℕ) :
    MeasurePreserving
      (fun (p : ((V × ℕ) → Fin 4) × (V → UnitAddCircle)) (j : ι) ↦
        exampleNodeCocycle (emb j) t p.1 (p.2 (emb j)))
      (exampleProbMeasure V) (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle) := by
  obtain ⟨hpi, hstat⟩ := rdsPi_exampleNodeCocycle_stat emb
  let Φ := Dynamics.rdsPi fun j : ι ↦ exampleNodeCocycle (emb j)
  have hinv := hstat ▸ Dynamics.invariant_map_rdsCodingMap hpi 0
  have hmp_pi : MeasurePreserving
      (fun q : ((V × ℕ) → Fin 4) × (ι → UnitAddCircle) ↦ Φ t q.1 q.2)
      ((exampleNoiseMeasure V).prod (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle))
      (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle) :=
    ⟨hpi.isIIDContinuousRDS.isRandomCocycle.measurable t,
      Dynamics.map_rds_eq_of_invariant hpi.isIIDContinuousRDS hinv t⟩
  rw [exampleProbMeasure_def]
  exact hmp_pi.comp ((MeasurePreserving.id _).prod (measurePreserving_pi_emb emb))

/-- At every `t : ℕ` and nonempty `S : Finset V`, `(ω, x) ↦ fun j : S ↦ exampleNodeCocycle j.1 t …`
is measure-preserving from `exampleProbMeasure V` to `Measure.pi fun _ : S ↦ haarAddCircle`. -/
theorem measurePreserving_exampleNodeCocycle [Fintype V] {S : Finset V} (hS : S.Nonempty)
    (t : ℕ) : MeasurePreserving
      (fun (p : ((V × ℕ) → Fin 4) × (V → UnitAddCircle)) (j : ↥S) ↦
        exampleNodeCocycle j.1 t p.1 (p.2 j.1))
      (exampleProbMeasure V) (Measure.pi fun _ : ↥S ↦ AddCircle.haarAddCircle) := by
  have : Nonempty ↥S := hS.to_subtype
  exact measurePreserving_exampleNodeCocycle_emb (Function.Embedding.subtype (· ∈ S)) t

private lemma kolmogorov_avg_circleSin_exampleNodeCocycle [Fintype V] {S : Finset V}
    (hS : 1 ≤ S.card) {α : ℝ} (hα : 0 < α) (t : ℕ) (u : ℝ) :
    |(exampleProbMeasure V).real {p | (α / (S.card : ℝ)) *
        ∑ j ∈ S, circleSin (exampleNodeCocycle j t p.1 (p.2 j)) ≤ u} -
      cdf (gaussianReal 0 ⟨α ^ 2 / (2 * (S.card : ℝ)), by positivity⟩) u| ≤ 8 / √(S.card : ℝ) := by
  have hmp := measurePreserving_exampleNodeCocycle
    (Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hS)) t
  let X : V → ((V × ℕ) → Fin 4) × (V → UnitAddCircle) → UnitAddCircle :=
    fun v p ↦ exampleNodeCocycle v t p.1 (p.2 v)
  have hX_meas : ∀ j ∈ S, Measurable (X j) := fun j hj ↦
    (measurable_pi_apply (a := (⟨j, hj⟩ : ↥S))).comp hmp.measurable
  have hX_law : ∀ j ∈ S, (exampleProbMeasure V).map (X j) = AddCircle.haarAddCircle := fun j hj ↦ by
    rw [show X j = (fun y : ↥S → UnitAddCircle ↦ y ⟨j, hj⟩) ∘
        (fun p (q : ↥S) ↦ exampleNodeCocycle q.1 t p.1 (p.2 q.1)) from rfl,
      ← Measure.map_map (measurable_pi_apply ⟨j, hj⟩) hmp.measurable, hmp.map_eq]
    exact (MeasureTheory.measurePreserving_eval
      (fun _ : ↥S ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) ⟨j, hj⟩).map_eq
  have hX_ind : iIndepFun (S.restrict X) (exampleProbMeasure V) := by
    change iIndepFun (fun (j : ↥S) p ↦ X j.1 p) (exampleProbMeasure V)
    rw [iIndepFun_iff_map_fun_eq_pi_map fun j : ↥S ↦ (hX_meas j.1 j.2).aemeasurable]
    simp_rw [hX_law _ (Subtype.prop _)]; exact hmp.map_eq
  exact abs_measureReal_avg_circleSin_sub_cdf_gaussianReal_le hS hX_meas hX_ind hX_law hα u

end CoupledOrbit

private lemma probReal_eq_one_of_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {S : Set X} (h : ∀ᵐ p ∂μ, p ∈ S) : μ.real S = 1 := by
  have h0 : μ Sᶜ = 0 := ae_iff.mp h
  have hge : (1 : ℝ≥0∞) ≤ μ S := by
    calc (1 : ℝ≥0∞) = μ (S ∪ Sᶜ) := by rw [Set.union_compl_self, measure_univ]
      _ ≤ μ S + μ Sᶜ := measure_union_le S Sᶜ
      _ = μ S := by rw [h0, add_zero]
  simp [Measure.real, le_antisymm prob_le_one hge]

private lemma one_sub_measureReal_le_compl {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (A : Set X) : 1 - μ.real A ≤ μ.real Aᶜ := by
  have h1 : (1 : ℝ≥0∞) ≤ μ Aᶜ + μ A := by
    rw [← measure_univ (μ := μ), ← Set.compl_union_self A]; exact measure_union_le Aᶜ A
  have h2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ Aᶜ, measure_ne_top μ A⟩) h1
  rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top μ Aᶜ) (measure_ne_top μ A)] at h2
  linarith [show μ.real Aᶜ = (μ Aᶜ).toReal from rfl, show μ.real A = (μ A).toReal from rfl]

/-! ## Section 2: Theorem A(i)–(iii) on the Star Network (`sec:intro_informal_star`) -/

private lemma rpow_mul_sq_neg_kappa {x : ℝ} (hx : 0 < x) (κ : ℝ) :
    x * (x ^ (-κ)) ^ 2 = x ^ (1 - 2 * κ) := by
  rw [← Real.rpow_natCast (x ^ (-κ)) 2, ← Real.rpow_mul hx.le]
  calc x * x ^ (-κ * (2 : ℕ)) = x ^ (1 : ℝ) * x ^ (-κ * (2 : ℕ)) := by rw [Real.rpow_one]
    _ = x ^ ((1 : ℝ) + -κ * (2 : ℕ)) := (Real.rpow_add hx _ _).symm
    _ = x ^ (1 - 2 * κ) := by congr 1; push_cast; ring

/-- **Theorem A(i) (`sec:intro_informal_star` L371–374, `sec:proof_theorem_A` L1700)**:
on `starGraph (0 : Fin (L + 1))` (`1 ≤ L`) with `0 < α` and `68 * π * α ^ 2 / (3 * L) ≤ ε`,
almost every `ω` admits `ε`-reduction across all `x` with frequency `≤ 2 * exp (-L*ε^2/(8*α^2))`;
if `72 * log 2 ≤ L * ε ^ 2 / α ^ 2`, the asymptotic small-fluctuation frequency is at least
`1 - exp (-L * ε ^ 2 * α⁻¹ ^ 2 / 9)` with `exampleProbMeasure (Fin (L + 1))` probability `1`. -/
theorem theoremA_asymptotic_reduction {L : ℕ} (hL : 1 ≤ L) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hε_ge : 68 * Real.pi * α ^ 2 / (3 * (L : ℝ)) ≤ ε) :
    (∀ᵐ ω ∂exampleNoiseMeasure (Fin (L + 1)), ∀ x : Fin (L + 1) → UnitAddCircle,
      AdmitsEpsReductionWithFreq (fun t ↦ exampleStarFluctuation L α t ω x) ε
        (2 * Real.exp (-(L : ℝ) * ε ^ 2 / (8 * α ^ 2)))) ∧
    (72 * Real.log 2 ≤ (L : ℝ) * ε ^ 2 / α ^ 2 →
      (exampleProbMeasure (Fin (L + 1))).real
        {p | 1 - Real.exp (-(L : ℝ) * ε ^ 2 * α⁻¹ ^ 2 / 9) ≤
          liminf (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
            {t' : ℕ | |exampleStarFluctuation L α t' p.1 p.2| ≤ ε}.indicator (1 : ℕ → ℝ) t)
            atTop} = 1) := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have hae : ∀ᵐ ω ∂exampleNoiseMeasure (Fin (L + 1)), ∀ x : Fin (L + 1) → UnitAddCircle,
      AdmitsEpsReductionWithFreq (fun t ↦ exampleStarFluctuation L α t ω x) ε
        (2 * Real.exp (-(L : ℝ) * ε ^ 2 / (8 * α ^ 2))) := by
    filter_upwards [ae_tendsto_cesaro_emb ⟨Fin.succ, Fin.succ_injective L⟩] with ω hω x
    exact star_singleMode_reduction_theorem (ωof := fun u : (Fin (L + 1) × ℕ) → Fin 4 ↦ u (0, 0))
      (θ := exampleNoiseShift (Fin (L + 1))) (xs := fun t i ↦ exampleNodeCocycle i t ω (x i))
      hL hα hε (fun t j ↦ dist_exampleNetworkOrbit_starGraph_succ_le hL hα.le t ω x j)
      (fun f ↦ hω (fun j ↦ x j.succ) f) ((le_of_eq (by ring)).trans hε_ge)
  refine ⟨hae, fun hlog ↦ probReal_eq_one_of_ae ?_⟩
  have hρ : 2 * Real.exp (-(L : ℝ) * ε ^ 2 / (8 * α ^ 2)) ≤
      Real.exp (-(L : ℝ) * ε ^ 2 * α⁻¹ ^ 2 / 9) := by
    rw [← Real.exp_log zero_lt_two, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    rw [show -(L : ℝ) * ε ^ 2 * α⁻¹ ^ 2 / 9 = -((L : ℝ) * ε ^ 2 / α ^ 2) / 9 by
      field_simp [hα.ne']]
    linarith [show -(L : ℝ) * ε ^ 2 / (8 * α ^ 2) = -((L : ℝ) * ε ^ 2 / α ^ 2) / 8 by ring]
  rw [exampleProbMeasure_def]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae] with p hp
  simpa only [visitFreq_def, id_eq, Pi.one_def] using ((hp p.2).mono le_rfl hρ).one_sub_le_liminf

/-- **Theorem A(ii) (`sec:intro_informal_star` L376–381, `sec:proof_theorem_A` L1702, repaired
window `(T : ℝ) ≤ exp (L ^ (1 - 2 * κ))`)**: if `72 * α ≤ L ^ (1 - κ)` and `log 2 ≤ L ^ (1 - 2*κ)`,
`|exampleStarFluctuation| ≤ 3 * L ^ (-κ) * α` holds on `[t₀, t₀ + T)` with probability at least
`1 - exp (-L ^ (1 - 2 * κ))`. -/
theorem theoremA_long_window {L : ℕ} (hL : 1 ≤ L) {κ α : ℝ} (hα : 0 < α)
    (hαL : 72 * α ≤ (L : ℝ) ^ (1 - κ)) (hLκ : Real.log 2 ≤ (L : ℝ) ^ (1 - 2 * κ))
    (t₀ T : ℕ) (hT : (T : ℝ) ≤ Real.exp ((L : ℝ) ^ (1 - 2 * κ))) :
    1 - Real.exp (-(L : ℝ) ^ (1 - 2 * κ)) ≤ (exampleProbMeasure (Fin (L + 1))).real
      {p | ∀ t ∈ Finset.Ico t₀ (t₀ + T),
        |exampleStarFluctuation L α t p.1 p.2| ≤ 3 * (L : ℝ) ^ (-κ) * α} := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let δs : ℝ := 17 * α / (3 * (L : ℝ))
  let εb : ℝ := (L : ℝ) ^ (-κ) * √6
  let ε : ℝ := 3 * (L : ℝ) ^ (-κ) * α
  have hsqrt6 : √(6 : ℝ) ≤ 5 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hα_div : 36 * α / (L : ℝ) ≤ (1 / 2 : ℝ) * (L : ℝ) ^ (-κ) := by
    rw [div_le_iff₀ hLpos]; refine (by linarith : 36 * α ≤ (1 / 2 : ℝ) * (L : ℝ) ^ (1 - κ)).trans ?_
    rw [mul_assoc, ← Real.rpow_add_one hLpos.ne']; exact le_of_eq (by congr 2; ring)
  have hε_bd : 2 * Real.pi * α * δs + α * εb ≤ ε := by
    have h1 : 2 * Real.pi * α * δs ≤ (1 / 2 : ℝ) * (L : ℝ) ^ (-κ) * α := by
      calc 2 * Real.pi * α * δs = (34 * Real.pi / 3) * (α / (L : ℝ) * α) := by dsimp [δs]; ring
        _ ≤ 36 * (α / (L : ℝ) * α) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) (by positivity)
        _ = (36 * α / (L : ℝ)) * α := by ring
        _ ≤ (1 / 2 : ℝ) * (L : ℝ) ^ (-κ) * α := mul_le_mul_of_nonneg_right hα_div hα.le
    have h2 : α * εb ≤ (5 / 2 : ℝ) * (L : ℝ) ^ (-κ) * α :=
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsqrt6 (Real.rpow_nonneg hLpos.le _)) hα.le).trans_eq (by ring)
    dsimp only [ε]; linarith
  have hbad := star_singleMode_window_measureReal_le (μ := exampleProbMeasure (Fin (L + 1)))
    (ωof := Prod.fst) (sym := fun u : (Fin (L + 1) × ℕ) → Fin 4 ↦ u (0, 0))
    (θ := exampleNoiseShift (Fin (L + 1)))
    (x := fun p t ↦ exampleNetworkOrbit (starGraph (0 : Fin (L + 1))) α t p.1 p.2)
    (xs := fun p t i ↦ exampleNodeCocycle i t p.1 (p.2 i)) hL hα (by positivity : 0 ≤ εb) t₀ T
    (fun p t _ j ↦ dist_exampleNetworkOrbit_starGraph_succ_le hL hα.le t p.1 p.2 j)
    (fun t _ ↦ measurePreserving_exampleNodeCocycle_emb ⟨Fin.succ, Fin.succ_injective L⟩ t) hε_bd
  have hexp_εb : -(L : ℝ) * 2⁻¹ * εb ^ 2 = -3 * (L : ℝ) ^ (1 - 2 * κ) := by
    dsimp only [εb]; rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    rw [show -(L : ℝ) * 2⁻¹ * (((L : ℝ) ^ (-κ)) ^ 2 * 6) = -3 * ((L : ℝ) * ((L : ℝ) ^ (-κ)) ^ 2)
      by ring, rpow_mul_sq_neg_kappa hLpos κ]
  have h2_le : (2 : ℝ) ≤ Real.exp ((L : ℝ) ^ (1 - 2 * κ)) :=
    (Real.exp_log zero_lt_two).symm.trans_le (Real.exp_le_exp.mpr hLκ)
  have hbad_le : (exampleProbMeasure (Fin (L + 1))).real
      {p | ∃ t ∈ Finset.Ico t₀ (t₀ + T), ε < |exampleStarFluctuation L α t p.1 p.2|} ≤
      Real.exp (-(L : ℝ) ^ (1 - 2 * κ)) := by
    refine hbad.trans ?_; rw [hexp_εb]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul h2_le hT (Nat.cast_nonneg T)
      (Real.exp_nonneg _)) (Real.exp_nonneg _)).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hcompl : {p : ((Fin (L + 1) × ℕ) → Fin 4) × (Fin (L + 1) → UnitAddCircle) |
        ∀ t ∈ Finset.Ico t₀ (t₀ + T), |exampleStarFluctuation L α t p.1 p.2| ≤ ε} =
      {p | ∃ t ∈ Finset.Ico t₀ (t₀ + T), ε < |exampleStarFluctuation L α t p.1 p.2|}ᶜ := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_exists, not_and, not_lt]
  rw [hcompl]; linarith [one_sub_measureReal_le_compl (μ := exampleProbMeasure (Fin (L + 1)))
    {p | ∃ t ∈ Finset.Ico t₀ (t₀ + T), ε < |exampleStarFluctuation L α t p.1 p.2|}]

/-- **Theorem A(iii) (`sec:intro_informal_star` L382–387, `sec:proof_theorem_A` L1704)**:
for every `1 ≤ L`, `0 < α`, `t : ℕ`, and `s : ℝ`, the time-`t` CDF of `exampleStarFluctuation`
lies in `[F_L(s - c₁) - c₂, F_L(s + c₁) + c₂]` for `F_L = cdf N(0, α^2 / (2 * L))`,
`c₁ = 36 * α ^ 2 * L⁻¹`, and `c₂ = 8 * L ^ (-1/2)`. -/
theorem theoremA_gaussian_fluctuation {L : ℕ} (hL : 1 ≤ L) {α : ℝ} (hα : 0 < α) (t : ℕ) (s : ℝ) :
    (exampleProbMeasure (Fin (L + 1))).real {p | exampleStarFluctuation L α t p.1 p.2 ≤ s} ∈
      Set.Icc
        (cdf (gaussianReal 0 ⟨α ^ 2 / (2 * (L : ℝ)), by positivity⟩)
          (s - 36 * α ^ 2 * (L : ℝ)⁻¹) - 8 * (L : ℝ) ^ (-(1 / 2 : ℝ)))
        (cdf (gaussianReal 0 ⟨α ^ 2 / (2 * (L : ℝ)), by positivity⟩)
          (s + 36 * α ^ 2 * (L : ℝ)⁻¹) + 8 * (L : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let S : Finset (Fin (L + 1)) := Finset.univ.image Fin.succ
  have hS_card : S.card = L := by
    rw [Finset.card_image_of_injective _ (Fin.succ_injective L), Finset.card_univ, Fintype.card_fin]
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let Y := fun p : ((Fin (L + 1) × ℕ) → Fin 4) × (Fin (L + 1) → UnitAddCircle) ↦
    (α / (S.card : ℝ)) * ∑ v ∈ S, circleSin (exampleNodeCocycle v t p.1 (p.2 v))
  have hpert : ∀ᵐ p ∂exampleProbMeasure (Fin (L + 1)),
      |exampleStarFluctuation L α t p.1 p.2 - Y p| ≤ 36 * α ^ 2 * (L : ℝ)⁻¹ := by
    refine ae_of_all _ fun p ↦ ?_
    have hY_eq : Y p = (α / (L : ℝ)) *
        ∑ j : Fin L, circleSin (exampleNodeCocycle j.succ t p.1 (p.2 j.succ)) := by
      dsimp only [Y, S]; rw [hS_card, Finset.sum_image fun _ _ _ _ h ↦ Fin.succ_injective L h]
    rw [exampleStarFluctuation_eq_avg_circleSin hL, hY_eq, ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_of_pos (div_pos hα hLpos)]
    have hpi : 34 * Real.pi / 3 ≤ 36 := by linarith [Real.pi_lt_d2]
    have hterm : ∀ j : Fin L,
        |circleSin (exampleNetworkOrbit (starGraph (0 : Fin (L + 1))) α t p.1 p.2 j.succ) -
          circleSin (exampleNodeCocycle j.succ t p.1 (p.2 j.succ))| ≤ 36 * α / (L : ℝ) := fun j ↦
      ((abs_circleSin_sub_le _ _).trans (mul_le_mul_of_nonneg_left
        (dist_exampleNetworkOrbit_starGraph_succ_le hL hα.le t p.1 p.2 j) (by positivity))).trans
        (by calc 2 * Real.pi * (17 * α / (3 * (L : ℝ)))
              = (34 * Real.pi / 3) * (α / (L : ℝ)) := by ring
            _ ≤ 36 * (α / (L : ℝ)) := mul_le_mul_of_nonneg_right hpi (by positivity)
            _ = 36 * α / (L : ℝ) := by ring)
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ hterm j)) (div_pos hα hLpos).le).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hLpos.ne']
  have hc₂ : 8 / √(L : ℝ) = 8 * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hLpos.le]
  exact measureReal_le_mem_Icc_of_perturbation_and_kolmogorov hpert (fun u ↦ by
    simpa only [Y, hS_card, hc₂] using
      kolmogorov_avg_circleSin_exampleNodeCocycle (S := S) (by omega) hα t u) s

/-! ## Section 3: Theorem C(i)–(iii) & Theorem B+C Power-Law Composition (`sec:intro_informa_PL`) -/

section LocallyStarLike

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma lowDegFilter_card_eq' (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ) (i : V) :
    (Finset.univ.filter fun j : ↥(lowDegSet G δ) ↦ j.1 ∈ G.neighborFinset i).card =
      (G.neighborFinset i ∩ lowDegSet G δ).card :=
  Finset.card_bij (fun j _ ↦ j.1) (fun j hj ↦ Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hj).2,
    j.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦ ⟨⟨j, (Finset.mem_inter.mp hj).2⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hj).1⟩, rfl⟩)

private lemma lowDegFilter_sum_eq' (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ) (i : V)
    (φ : UnitAddCircle → ℝ) (u : V → UnitAddCircle) :
    ∑ j ∈ Finset.univ.filter (fun j : ↥(lowDegSet G δ) ↦ j.1 ∈ G.neighborFinset i), φ (u j.1) =
      ∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ, φ (u j) :=
  Finset.sum_bij (fun j _ ↦ j.1) (fun j hj ↦ Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hj).2,
    j.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦ ⟨⟨j, (Finset.mem_inter.mp hj).2⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hj).1⟩, rfl⟩) (fun _ _ ↦ rfl)

private lemma abs_exampleHubFluctuation_sub_avg_circleSin_le (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ δ : ℕ} {ν α : ℝ} (hG : IsLocallyStarLike G Δ δ ν) (hΔ : 1 ≤ Δ)
    (hν : 0 < ν) {i : V} (hi : i ∈ hubSet G Δ) (hα : 0 ≤ α) (t : ℕ) (ω : (V × ℕ) → Fin 4)
    (x : V → UnitAddCircle) :
    |exampleHubFluctuation G δ α t ω x i -
        (effCoupling G δ α i / ((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ)) *
          ∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ, circleSin (exampleNodeCocycle j t ω (x j))| ≤
      effCoupling G δ α i * (2 * Real.pi) * (17 * α * (δ : ℝ) / (3 * (G.maxDegree : ℝ))) +
        α * (G.maxDegree : ℝ)⁻¹ * (1 - starLikeIndexAt G δ i) * (G.degree i : ℝ) * (17 / 6) := by
  let S : Finset V := G.neighborFinset i ∩ lowDegSet G δ
  have hS_ne : S.Nonempty := inter_lowDegSet_nonempty hG hΔ hν hi
  have hk_pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hdeg_pos : 0 < G.degree i := lt_of_lt_of_le hΔ (mem_hubSet.mp hi)
  have hGmax : 1 ≤ G.maxDegree := hΔ.trans ((mem_hubSet.mp hi).trans (G.degree_le_maxDegree i))
  have hmax_pos : (0 : ℝ) < (G.maxDegree : ℝ) := Nat.cast_pos.mpr hGmax
  let hi_c : ((V × ℕ) → Fin 4) → UnitAddCircle → UnitAddCircle → ℝ :=
    fun v ↦ exampleCoupling (v (i, 0))
  let orb := fun r ↦ exampleNetworkOrbit G α r ω x
  let xs : ℕ → V → UnitAddCircle := fun r k ↦ exampleNodeCocycle k r ω (x k)
  have hdecomp := hubFluctuation_eq_zetaD_add_zetaC_add_shadow G δ AddCircle.haarAddCircle
    hi_c (exampleNoiseShift V) α ω orb xs hS_ne t
  have hshad_avg : effCoupling G δ α i * ((S.card : ℝ)⁻¹ * ∑ j ∈ S,
        hi_c ((exampleNoiseShift V)^[t] ω) (orb t i) (xs t j) -
      ∫ y, hi_c ((exampleNoiseShift V)^[t] ω) (orb t i) y ∂AddCircle.haarAddCircle) =
      (effCoupling G δ α i / (S.card : ℝ)) * ∑ j ∈ S, circleSin (xs t j) := by
    rw [integral_exampleCoupling_haarAddCircle]
    simp only [hi_c, exampleCoupling_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp [hk_pos.ne']; ring
  have hD_le : |lslZetaD G δ hi_c (exampleNoiseShift V) α ω orb xs i t| ≤
      effCoupling G δ α i * (2 * Real.pi) * (17 * α * (δ : ℝ) / (3 * (G.maxDegree : ℝ))) := by
    rw [lslZetaD_def, abs_mul, abs_of_nonneg (div_nonneg hα hmax_pos.le)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j hj ↦ (abs_exampleCoupling_sub_le _ _ _ _).trans
        (mul_le_mul_of_nonneg_left (dist_exampleNetworkOrbit_le G
          (mem_lowDegSet.mp (Finset.mem_inter.mp hj).2) hGmax hα t ω x) (by positivity))))
      (div_nonneg hα hmax_pos.le)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, effCoupling_def]; ring
  have hC_le : |lslZetaC G δ hi_c (exampleNoiseShift V) α ω orb i t| ≤
      α * (G.maxDegree : ℝ)⁻¹ * (1 - starLikeIndexAt G δ i) * (G.degree i : ℝ) * (17 / 6) := by
    rw [lslZetaC_def, abs_mul, abs_of_nonneg (div_nonneg hα hmax_pos.le)]
    have hpart : ((G.neighborFinset i \ lowDegSet G δ).card : ℝ) + (S.card : ℝ) =
        (G.degree i : ℝ) := by
      exact_mod_cast (Finset.card_sdiff_add_card_inter (G.neighborFinset i)
        (lowDegSet G δ)).trans (G.card_neighborFinset_eq_degree i)
    have hsdiff : ((G.neighborFinset i \ lowDegSet G δ).card : ℝ) =
        (1 - starLikeIndexAt G δ i) * (G.degree i : ℝ) := by
      linarith [starLikeIndexAt_mul_degree (G := G) (δ := δ) hdeg_pos]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ abs_exampleCoupling_le _ _ _))
      (div_nonneg hα hmax_pos.le)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, hsdiff]; ring
  have hdiff : exampleHubFluctuation G δ α t ω x i -
      (effCoupling G δ α i / (S.card : ℝ)) * ∑ j ∈ S, circleSin (xs t j) =
      lslZetaD G δ hi_c (exampleNoiseShift V) α ω orb xs i t +
      lslZetaC G δ hi_c (exampleNoiseShift V) α ω orb i t := by
    rw [exampleHubFluctuation_def, hdecomp]; dsimp only [S] at hshad_avg; linarith
  rw [hdiff]; exact (abs_add_le _ _).trans (add_le_add hD_le hC_le)

private lemma s1_hub_le_of_isLocallyStarLike (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ δ : ℕ} {ν α : ℝ} (hG : IsLocallyStarLike G Δ δ ν) (hΔ : 1 ≤ Δ) {i : V}
    (hi : i ∈ hubSet G Δ) (hα : 0 ≤ α) :
    effCoupling G δ α i * (2 * Real.pi) * (17 * α * (δ : ℝ) / (3 * (G.maxDegree : ℝ))) +
      α * (G.maxDegree : ℝ)⁻¹ * (1 - starLikeIndexAt G δ i) * (G.degree i : ℝ) * (17 / 6) ≤
    (34 * Real.pi * α ^ 2 / 3) * ((δ : ℝ) / (Δ : ℝ)) + (17 / 6 : ℝ) * α * (1 - ν) := by
  have hΔ_max : (Δ : ℝ) ≤ (G.maxDegree : ℝ) :=
    Nat.cast_le.mpr ((mem_hubSet.mp hi).trans (G.degree_le_maxDegree i))
  have hmax_pos : (0 : ℝ) < G.maxDegree := lt_of_lt_of_le (Nat.cast_pos.mpr hΔ) hΔ_max
  have hd : 17 * α * (δ : ℝ) / (3 * (G.maxDegree : ℝ)) ≤ 17 * α * (δ : ℝ) / (3 * (Δ : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have ht1 := (mul_le_mul (mul_le_mul_of_nonneg_right (effCoupling_le (G := G) δ hα i)
    (by positivity)) hd (by positivity) (by positivity)).trans_eq
    (show α * (2 * Real.pi) * (17 * α * (δ : ℝ) / (3 * (Δ : ℝ))) =
      (34 * Real.pi * α ^ 2 / 3) * ((δ : ℝ) / (Δ : ℝ)) by ring)
  have hdeg_div : (G.maxDegree : ℝ)⁻¹ * (G.degree i : ℝ) ≤ 1 := by
    rw [inv_mul_le_iff₀ hmax_pos, mul_one]; exact_mod_cast G.degree_le_maxDegree i
  have h1sub_nn : 0 ≤ 1 - starLikeIndexAt G δ i := sub_nonneg.mpr (starLikeIndexAt_le_one G δ i)
  have h1sub_le : 1 - starLikeIndexAt G δ i ≤ 1 - ν := by
    linarith [(isLocallyStarLike_def G Δ δ ν).mp hG i hi]
  have ht2 : α * (G.maxDegree : ℝ)⁻¹ * (1 - starLikeIndexAt G δ i) * (G.degree i : ℝ) * (17 / 6) ≤
      (17 / 6 : ℝ) * α * (1 - ν) := by
    calc α * (G.maxDegree : ℝ)⁻¹ * (1 - starLikeIndexAt G δ i) * (G.degree i : ℝ) * (17 / 6)
        = (17 / 6 : ℝ) * α * ((G.maxDegree : ℝ)⁻¹ * (G.degree i : ℝ)) *
            (1 - starLikeIndexAt G δ i) := by ring
      _ ≤ (17 / 6 : ℝ) * α * 1 * (1 - ν) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdeg_div (by positivity)) h1sub_le h1sub_nn
            (by positivity)
      _ = (17 / 6 : ℝ) * α * (1 - ν) := by ring
  exact add_le_add ht1 ht2

/-- **Theorem C(i) (`sec:intro_informa_PL` L603–609, `sec:proof_theorem_C` L1707)**:
on any `(Δ, δ, ν)`-locally star-like graph `G` with nonempty hub set (`1 ≤ Δ`, `0 < ν`), for
`0 < α` and `max ((17/2) * α * (1 - ν)) (34 * π * α ^ 2 * δ / Δ) ≤ ε`, almost every `ω` admits
simultaneous `ε`-reduction across all hubs and all `x`; if
`log (2 * #(hubSet G Δ)) ≤ ν * Δ * ε ^ 2 / (342 * α ^ 2)`, the simultaneous small-fluctuation
frequency is at least `1 - exp (-ν * Δ * ε ^ 2 * α⁻¹ ^ 2 / 19)` with probability `1`. -/
theorem theoremC_asymptotic_reduction (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ δ : ℕ} {ν α ε : ℝ} (hG : IsLocallyStarLike G Δ δ ν) (hHub : (hubSet G Δ).Nonempty)
    (hΔ : 1 ≤ Δ) (hν0 : 0 < ν) (hα : 0 < α) (hε_pos : 0 < ε)
    (hε_ge : max ((17 / 2 : ℝ) * α * (1 - ν)) (34 * Real.pi * α ^ 2 * (δ : ℝ) / (Δ : ℝ)) ≤ ε) :
    (∀ᵐ ω ∂exampleNoiseMeasure V, ∀ x : V → UnitAddCircle,
      AdmitsEpsReductionWithFreq
        (fun t ↦ (hubSet G Δ).sup' hHub fun i ↦ |exampleHubFluctuation G δ α t ω x i|) ε
        (2 * ((hubSet G Δ).card : ℝ) * Real.exp (-ν * (Δ : ℝ) * ε ^ 2 / (18 * α ^ 2)))) ∧
    (Real.log (2 * ((hubSet G Δ).card : ℝ)) ≤ ν * (Δ : ℝ) * ε ^ 2 / (342 * α ^ 2) →
      (exampleProbMeasure V).real
        {p | 1 - Real.exp (-ν * (Δ : ℝ) * ε ^ 2 * α⁻¹ ^ 2 / 19) ≤
          liminf (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
            {t' : ℕ | ∀ i ∈ hubSet G Δ, |exampleHubFluctuation G δ α t' p.1 p.2 i| ≤ ε}.indicator
              (1 : ℕ → ℝ) t) atTop} = 1) := by
  obtain ⟨i₀, hi₀⟩ := id hHub
  obtain ⟨v₀, hv₀⟩ := inter_lowDegSet_nonempty hG hΔ hν0 hi₀
  have h23 : (34 * Real.pi * α ^ 2 / 3) * ((δ : ℝ) / (Δ : ℝ)) + (17 / 6 : ℝ) * α * (1 - ν) ≤
      2 * ε / 3 := by
    linarith [(le_max_left _ _).trans hε_ge, (le_max_right _ _).trans hε_ge,
      show (34 * Real.pi * α ^ 2 / 3) * ((δ : ℝ) / (Δ : ℝ)) =
        (34 * Real.pi * α ^ 2 * (δ : ℝ) / (Δ : ℝ)) / 3 by ring]
  have hsin1 : ∀ y : UnitAddCircle, fourierSin 1 y = circleSin y := fun y ↦ by
    rw [fourierSin_apply, circleSin_def]; norm_cast
  have hae : ∀ᵐ ω ∂exampleNoiseMeasure V, ∀ x : V → UnitAddCircle,
      AdmitsEpsReductionWithFreq
        (fun t ↦ (hubSet G Δ).sup' hHub fun i ↦ |exampleHubFluctuation G δ α t ω x i|) ε
        (2 * ((hubSet G Δ).card : ℝ) * Real.exp (-ν * (Δ : ℝ) * ε ^ 2 / (18 * α ^ 2))) := by
    filter_upwards [ae_tendsto_cesaro_exampleNodeCocycle ⟨v₀, (Finset.mem_inter.mp hv₀).2⟩]
      with ω hω x
    rw [admitsEpsReductionWithFreq_iff]
    let u : ℕ → ↥(lowDegSet G δ) → UnitAddCircle := fun t j ↦ exampleNodeCocycle j.1 t ω (x j.1)
    let εb : ℝ := ε / (3 * α)
    have hεb : 0 < εb := by positivity
    let Slow : V → Finset ↥(lowDegSet G δ) :=
      fun i ↦ Finset.univ.filter fun j : ↥(lowDegSet G δ) ↦ j.1 ∈ G.neighborFinset i
    let B : V → Set (↥(lowDegSet G δ) → UnitAddCircle) :=
      fun i ↦ badSet (Slow i) AddCircle.haarAddCircle εb (fourierSin 1)
    let maxFluct : ℕ → ℝ := fun t ↦
      (hubSet G Δ).sup' hHub fun i ↦ |exampleHubFluctuation G δ α t ω x i|
    have hsub : ∀ T : ℕ, visitFreq {t : ℕ | ε < |maxFluct t|} id T ≤
        visitFreq (⋃ i ∈ hubSet G Δ, B i) u T := fun T ↦ by
      rw [visitFreq_def, visitFreq_def]; gcongr with t
      by_cases ht : ε < |maxFluct t|
      · have hnn : 0 ≤ maxFluct t := (abs_nonneg _).trans
          (Finset.le_sup' (fun i ↦ |exampleHubFluctuation G δ α t ω x i|) hi₀)
        have ht' : ε < (hubSet G Δ).sup' hHub fun i ↦ |exampleHubFluctuation G δ α t ω x i| := by
          rwa [abs_of_nonneg hnn] at ht
        rw [Finset.lt_sup'_iff] at ht'; rcases ht' with ⟨i, hi, hgt⟩
        have hu_mem : u t ∈ ⋃ k ∈ hubSet G Δ, B k := by
          refine Set.mem_iUnion₂.mpr ⟨i, hi, ?_⟩; by_contra hnot
          have hsin_bd : |((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ)⁻¹ *
              ∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ,
                circleSin (exampleNodeCocycle j t ω (x j))| ≤ εb := by
            dsimp only [B, Slow, u] at hnot
            rw [mem_badSet, not_lt, lowDegFilter_card_eq',
              lowDegFilter_sum_eq' G δ i _ (fun k ↦ exampleNodeCocycle k t ω (x k))] at hnot
            simpa only [hsin1, integral_circleSin_haarAddCircle, sub_zero] using hnot
          have hpert := (abs_exampleHubFluctuation_sub_avg_circleSin_le G hG hΔ hν0 hi hα.le t ω
            x).trans ((s1_hub_le_of_isLocallyStarLike G hG hΔ hi hα.le).trans h23)
          have havg : |(effCoupling G δ α i / ((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ)) *
              ∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ,
                circleSin (exampleNodeCocycle j t ω (x j))| ≤ ε / 3 := by
            rw [div_eq_mul_inv, mul_assoc, abs_mul,
              abs_of_nonneg (effCoupling_nonneg (G := G) δ hα.le i)]
            exact (mul_le_mul (effCoupling_le (G := G) δ hα.le i) hsin_bd (abs_nonneg _)
              hα.le).trans_eq (by dsimp only [εb]; field_simp [hα.ne'])
          linarith [abs_sub_abs_le_abs_sub (exampleHubFluctuation G δ α t ω x i)
            ((effCoupling G δ α i / ((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ)) *
              ∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ,
                circleSin (exampleNodeCocycle j t ω (x j)))]
        simp only [Set.mem_ofPred_eq, id_eq, ht, Set.indicator_of_mem, hu_mem, le_rfl]
      · simp only [Set.mem_ofPred_eq, id_eq, ht, not_false_eq_true, Set.indicator_of_notMem]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hnorm1 : ‖fourierSin 1‖ = 1 := norm_fourierSin_eq_one le_rfl
    have heach : ∀ i ∈ hubSet G Δ, limsup (fun T ↦ visitFreq (B i) u T) atTop ≤
        2 * Real.exp (-ν * (Δ : ℝ) * ε ^ 2 / (18 * α ^ 2)) := fun i hi ↦ by
      have hSlow_ne : (Slow i).Nonempty := Finset.card_pos.mp
        ((lowDegFilter_card_eq' G δ i).symm ▸ (inter_lowDegSet_nonempty hG hΔ hν0 hi).card_pos)
      have hlim := limsup_visitFreq_badSet_le (m := AddCircle.haarAddCircle) hSlow_ne
        (fourierSin 1) (by rw [hnorm1]; exact zero_lt_one) hεb (hω x)
      have hexp : -((Slow i).card : ℝ) * 2⁻¹ * ‖fourierSin 1‖⁻¹ ^ 2 * εb ^ 2 ≤
          -ν * (Δ : ℝ) * ε ^ 2 / (18 * α ^ 2) := by
        rw [hnorm1, inv_one, one_pow, mul_one,
          show -ν * (Δ : ℝ) * ε ^ 2 / (18 * α ^ 2) = -((ν * (Δ : ℝ)) * (2⁻¹ * εb ^ 2)) by
            dsimp only [εb]; field_simp [hα.ne']; ring]
        have hcard : ν * (Δ : ℝ) ≤ ((Slow i).card : ℝ) := by
          rw [lowDegFilter_card_eq']; exact card_inter_lowDegSet_ge hG hΔ hν0.le hi
        linarith [mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 2⁻¹ * εb ^ 2)]
      exact hlim.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) zero_le_two)
    exact (limsup_le_limsup (Eventually.of_forall hsub)
      (isCoboundedUnder_le_of_le atTop (visitFreq_nonneg _ id))
      (isBoundedUnder_of ⟨1, visitFreq_le_one _ u⟩)).trans
      ((limsup_visitFreq_biUnion_le (hubSet G Δ) B u).trans
        ((Finset.sum_le_sum heach).trans_eq (by simp [nsmul_eq_mul]; ring)))
  refine ⟨hae, fun hlog ↦ probReal_eq_one_of_ae ?_⟩
  have hM_pos : (0 : ℝ) < 2 * ((hubSet G Δ).card : ℝ) := by have := hHub.card_pos; positivity
  have hρ : 2 * ((hubSet G Δ).card : ℝ) * Real.exp (-ν * (Δ : ℝ) * ε ^ 2 / (18 * α ^ 2)) ≤
      Real.exp (-ν * (Δ : ℝ) * ε ^ 2 * α⁻¹ ^ 2 / 19) := by
    rw [← Real.exp_log hM_pos, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    rw [show -ν * (Δ : ℝ) * ε ^ 2 * α⁻¹ ^ 2 / 19 = -(ν * (Δ : ℝ) * ε ^ 2 / α ^ 2) / 19 by
      field_simp [hα.ne']]
    linarith [show -ν * (Δ : ℝ) * ε ^ 2 / (18 * α ^ 2) =
      -(ν * (Δ : ℝ) * ε ^ 2 / α ^ 2) / 18 by ring,
      show ν * (Δ : ℝ) * ε ^ 2 / (342 * α ^ 2) = (ν * (Δ : ℝ) * ε ^ 2 / α ^ 2) / 342 by ring]
  rw [exampleProbMeasure_def]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae] with p hp
  have hset : {t' : ℕ | ∀ i ∈ hubSet G Δ, |exampleHubFluctuation G δ α t' p.1 p.2 i| ≤ ε} =
      {t' : ℕ | |((hubSet G Δ).sup' hHub fun i ↦ |exampleHubFluctuation G δ α t' p.1 p.2 i|)| ≤
        ε} := by
    ext t'
    have hnn : 0 ≤ (hubSet G Δ).sup' hHub fun i ↦ |exampleHubFluctuation G δ α t' p.1 p.2 i| :=
      (abs_nonneg _).trans
        (Finset.le_sup' (fun i ↦ |exampleHubFluctuation G δ α t' p.1 p.2 i|) hi₀)
    simp only [Set.mem_ofPred_eq, abs_of_nonneg hnn, Finset.sup'_le_iff]
  rw [hset]
  simpa only [visitFreq_def, id_eq, Pi.one_def] using ((hp p.2).mono le_rfl hρ).one_sub_le_liminf

/-- **Theorem C(ii) (`sec:intro_informa_PL` L612–617, `sec:proof_theorem_C` L1709, repaired
window `(T : ℝ) ≤ exp (Δ ^ (1 - 2 * κ))`)**: on any `(Δ, δ, ν)`-locally star-like graph `G` with
nonempty hub set (`1 ≤ Δ`, `3 / 4 ≤ ν`, `0 < α`), under the exponent-`κ` shadowing, non-low-degree,
and hub-count bounds, `|exampleHubFluctuation … i| ≤ 3 * α * Δ ^ (-κ)` holds across all hubs and all
`t ∈ [t₀, t₀ + T)` with probability at least `1 - exp (-Δ ^ (1 - 2 * κ))`. -/
theorem theoremC_long_window (G : SimpleGraph V) [DecidableRel G.Adj] {Δ δ : ℕ} {ν κ α : ℝ}
    (hG : IsLocallyStarLike G Δ δ ν) (hHub : (hubSet G Δ).Nonempty) (hΔ : 1 ≤ Δ)
    (hν : 3 / 4 ≤ ν) (hα : 0 < α)
    (hshad_bd : 34 * Real.pi * α * (δ : ℝ) / (3 * (Δ : ℝ)) ≤ (1 / 4 : ℝ) * (Δ : ℝ) ^ (-κ))
    (hnonldn_bd : (17 / 6 : ℝ) * (1 - ν) ≤ (1 / 4 : ℝ) * (Δ : ℝ) ^ (-κ))
    (hcard_bd : Real.log (2 * ((hubSet G Δ).card : ℝ)) ≤ (1 / 4 : ℝ) * (Δ : ℝ) ^ (1 - 2 * κ))
    (t₀ T : ℕ) (hT : (T : ℝ) ≤ Real.exp ((Δ : ℝ) ^ (1 - 2 * κ))) :
    1 - Real.exp (-(Δ : ℝ) ^ (1 - 2 * κ)) ≤ (exampleProbMeasure V).real
      {p | ∀ i ∈ hubSet G Δ, ∀ t ∈ Finset.Ico t₀ (t₀ + T),
        |exampleHubFluctuation G δ α t p.1 p.2 i| ≤ 3 * α * (Δ : ℝ) ^ (-κ)} := by
  have hν0 : 0 < ν := by linarith
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  obtain ⟨i₀, hi₀⟩ := id hHub
  have hΔ_max : Δ ≤ G.maxDegree := (mem_hubSet.mp hi₀).trans (G.degree_le_maxDegree i₀)
  obtain ⟨v₀, hv₀⟩ := inter_lowDegSet_nonempty hG hΔ hν0 hi₀
  let δs : ℝ := 17 * α * (δ : ℝ) / (3 * (G.maxDegree : ℝ))
  let εb : ℝ := (Δ : ℝ) ^ (-κ) * √6
  let ε : ℝ := 3 * α * (Δ : ℝ) ^ (-κ)
  have hsqrt6 : √(6 : ℝ) ≤ 5 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hδs_le : δs ≤ 17 * α * (δ : ℝ) / (3 * (Δ : ℝ)) := div_le_div_of_nonneg_left (by positivity)
    (by positivity) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hΔ_max) (by norm_num))
  have hε_bd : 2 * Real.pi * α * δs + (17 / 6 : ℝ) * α * (1 - ν) + α * εb ≤ ε := by
    have h1 := (mul_le_mul_of_nonneg_left hδs_le (by positivity : 0 ≤ 2 * Real.pi * α)).trans
      ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hshad_bd hα.le))
    have h2 := (le_of_eq (by ring : (17 / 6 : ℝ) * α * (1 - ν) = α * ((17 / 6) * (1 - ν)))).trans
      (mul_le_mul_of_nonneg_left hnonldn_bd hα.le)
    have h3 : α * εb ≤ α * ((5 / 2 : ℝ) * (Δ : ℝ) ^ (-κ)) :=
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsqrt6 (Real.rpow_nonneg hΔpos.le _)) hα.le).trans_eq (by ring)
    dsimp only [ε]; linarith
  have hbad := locallyStarLike_singleMode_window_measureReal_le (μ := exampleProbMeasure V)
    (ωof := Prod.fst) (sym := fun (u : (V × ℕ) → Fin 4) i ↦ u (i, 0)) (θ := exampleNoiseShift V)
    (x := fun p t ↦ exampleNetworkOrbit G α t p.1 p.2)
    (xs := fun p t k ↦ exampleNodeCocycle k t p.1 (p.2 k))
    G hG hΔ hν0 hα (by positivity : 0 ≤ δs) (by positivity : 0 ≤ εb) t₀ T
    (fun p t _ j hj ↦ dist_exampleNetworkOrbit_le G (mem_lowDegSet.mp hj) (hΔ.trans hΔ_max)
      hα.le t p.1 p.2)
    (fun t _ ↦ measurePreserving_exampleNodeCocycle ⟨v₀, (Finset.mem_inter.mp hv₀).2⟩ t) hε_bd
  have hexp_εb : -ν * (Δ : ℝ) * 2⁻¹ * εb ^ 2 ≤ -(9 / 4 : ℝ) * (Δ : ℝ) ^ (1 - 2 * κ) := by
    have heq : -ν * (Δ : ℝ) * 2⁻¹ * εb ^ 2 = -3 * ν * (Δ : ℝ) ^ (1 - 2 * κ) := by
      dsimp only [εb]; rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      rw [show -ν * (Δ : ℝ) * 2⁻¹ * (((Δ : ℝ) ^ (-κ)) ^ 2 * 6) =
        -3 * ν * ((Δ : ℝ) * ((Δ : ℝ) ^ (-κ)) ^ 2) by ring, rpow_mul_sq_neg_kappa hΔpos κ]
    rw [heq]; nlinarith [Real.rpow_nonneg hΔpos.le (1 - 2 * κ)]
  have hM_pos : (0 : ℝ) < 2 * ((hubSet G Δ).card : ℝ) := by have := hHub.card_pos; positivity
  have h2M_le := (Real.exp_log hM_pos).symm.trans_le (Real.exp_le_exp.mpr hcard_bd)
  have hbad_le : (exampleProbMeasure V).real {p | ∃ t ∈ Finset.Ico t₀ (t₀ + T),
      ∃ i ∈ hubSet G Δ, ε < |exampleHubFluctuation G δ α t p.1 p.2 i|} ≤
      Real.exp (-(Δ : ℝ) ^ (1 - 2 * κ)) :=
    hbad.trans ((mul_le_mul (mul_le_mul h2M_le hT (Nat.cast_nonneg T) (Real.exp_nonneg _))
      (Real.exp_le_exp.mpr hexp_εb) (Real.exp_nonneg _) (by positivity)).trans_eq
      (by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring))
  have hcompl : {p : ((V × ℕ) → Fin 4) × (V → UnitAddCircle) |
        ∀ i ∈ hubSet G Δ, ∀ t ∈ Finset.Ico t₀ (t₀ + T),
          |exampleHubFluctuation G δ α t p.1 p.2 i| ≤ ε} =
      {p | ∃ t ∈ Finset.Ico t₀ (t₀ + T), ∃ i ∈ hubSet G Δ,
        ε < |exampleHubFluctuation G δ α t p.1 p.2 i|}ᶜ := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_exists, not_and, not_lt]
    exact ⟨fun h t ht i hi ↦ h i hi t ht, fun h i hi t ht ↦ h t ht i hi⟩
  rw [hcompl]; linarith [one_sub_measureReal_le_compl (μ := exampleProbMeasure V)
    {p | ∃ t ∈ Finset.Ico t₀ (t₀ + T), ∃ i ∈ hubSet G Δ,
      ε < |exampleHubFluctuation G δ α t p.1 p.2 i|}]

/-- **Theorem C(iii) (`sec:intro_informa_PL` L618–620, `sec:proof_theorem_C` L1711–1718)**:
for every hub `i ∈ hubSet G Δ` of a `(Δ, δ, ν)`-locally star-like graph (`1 ≤ Δ`, `0 < ν`),
`0 < α`, `t : ℕ`, and `s : ℝ`, the time-`t` CDF of `exampleHubFluctuation G δ α t · · i` lies in
`[F_i(s - s₁) - s₂, F_i(s + s₁) + s₂]` for `F_i = cdf N(0, α_i^2 / (2 * k_low))`, exact L1714
perturbation `s₁`, and Kolmogorov error `s₂ = 8 / √k_low`. -/
theorem theoremC_gaussian_fluctuation (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ δ : ℕ} {ν α : ℝ} (hG : IsLocallyStarLike G Δ δ ν) (hΔ : 1 ≤ Δ) (hν : 0 < ν) {i : V}
    (hi : i ∈ hubSet G Δ) (hα : 0 < α) (t : ℕ) (s : ℝ) :
    let k_low := ((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ)
    let α_i := effCoupling G δ α i
    let s₁ := α_i * (2 * Real.pi) * (17 * α * (δ : ℝ) / (3 * (G.maxDegree : ℝ))) +
      α * (G.maxDegree : ℝ)⁻¹ * (1 - starLikeIndexAt G δ i) * (G.degree i : ℝ) * (17 / 6)
    let s₂ := 8 / √k_low
    (exampleProbMeasure V).real {p | exampleHubFluctuation G δ α t p.1 p.2 i ≤ s} ∈
      Set.Icc
        (cdf (gaussianReal 0 ⟨α_i ^ 2 / (2 * k_low), by positivity⟩) (s - s₁) - s₂)
        (cdf (gaussianReal 0 ⟨α_i ^ 2 / (2 * k_low), by positivity⟩) (s + s₁) + s₂) := by
  intro k_low α_i s₁ s₂
  have hS_ne : (G.neighborFinset i ∩ lowDegSet G δ).Nonempty :=
    inter_lowDegSet_nonempty hG hΔ hν hi
  have hk_pos : 0 < k_low := Nat.cast_pos.mpr hS_ne.card_pos
  have hmax_pos : (0 : ℝ) < (G.maxDegree : ℝ) :=
    Nat.cast_pos.mpr (hΔ.trans ((mem_hubSet.mp hi).trans (G.degree_le_maxDegree i)))
  have hα_i_pos : 0 < α_i := by dsimp only [α_i]; rw [effCoupling_def]; positivity
  exact measureReal_le_mem_Icc_of_perturbation_and_kolmogorov
    (Y := fun p : ((V × ℕ) → Fin 4) × (V → UnitAddCircle) ↦
      (α_i / k_low) * ∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ,
        circleSin (exampleNodeCocycle j t p.1 (p.2 j)))
    (ae_of_all _ fun p ↦ abs_exampleHubFluctuation_sub_avg_circleSin_le G hG hΔ hν hi hα.le t
      p.1 p.2)
    (fun u ↦ kolmogorov_avg_circleSin_exampleNodeCocycle (Finset.one_le_card.mpr hS_ne) hα_i_pos t
      u) s

end LocallyStarLike

private lemma tendsto_log_div_natCast_rpow' {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ) ^ r) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

private lemma tendsto_const_mul_rpow_neg' (c : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ (-r)) atTop (𝓝 0) := by
  simpa using ((tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop).const_mul c

private lemma log_two_mul_le_two_mul_log {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx0 : 0 < x)
    (hxn : x ≤ n) : Real.log (2 * x) ≤ 2 * Real.log n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  calc Real.log (2 * x) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
    _ ≤ 2 * Real.log n := by
        rw [Real.log_mul two_ne_zero hn0.ne', two_mul]
        linarith [Real.log_le_log zero_lt_two (Nat.ofNat_le_cast.mpr hn)]

/-- **Asymptotic Theorem B + Theorem C composition on Chung--Lu power-law random graphs**
(`sec:intro_informa_PL` L578–621, `sec:proof_theorem_C` L1707–1719): under the Theorem B scaling
assumptions with `lamLdn * (β - 2) < 1` and `0 < α`, there exist `ν : ℕ → ℝ` (`ν n → 1`),
`C_ν, C₁, C₂ > 0`, and events `E n` of `chungLuMeasure` probability `≥ 1 - 2 * n ^ (-1 / 5)` on
which `(hubSet G (Δ n)).Nonempty`, `IsLocallyStarLike`, and Theorem C(i)–(iii) hold simultaneously
(with repaired `(β - 2)/(β - 1)` exponent in `s₁` and window `T ≤ exp (Δ n ^ (1 - 2 * κ))`). -/
theorem theoremC_powerLaw_network {β cHub lamHub cLdn lamLdn w₀ α : ℝ}
    (hβ : 2 < β) (hcHub : 0 < cHub) (hlamHub0 : 0 < lamHub) (hlamHub1 : lamHub < 1)
    (hcLdn : 0 < cLdn) (hlamLdn0 : 0 < lamLdn) (hlamLdn1 : lamLdn < 1)
    (hlam_lt : lamLdn * (β - 2) < 1) (hw₀ : 0 < w₀) (hα : 0 < α)
    {w m : ℕ → ℝ} (hw_ge : ∀ᶠ n in atTop, w₀ ≤ w n)
    (hw_o : Tendsto (fun n : ℕ ↦ w n / (n : ℝ) ^ (lamLdn / (β - 1))) atTop (𝓝 0))
    (hm_eq : ∀ᶠ n in atTop, m n = cHub * (n : ℝ) ^ (1 / (β - 1)))
    (hadm : ∀ᶠ n in atTop, IsChungLuAdmissible (powerLawWeight n β (w n) (m n)))
    {Δ δ : ℕ → ℕ} (hΔ : Tendsto (fun n : ℕ ↦ (Δ n : ℝ) / (lamHub * m n)) atTop (𝓝 1))
    (hδ : Tendsto (fun n : ℕ ↦ (δ n : ℝ) / (cLdn * m n ^ lamLdn)) atTop (𝓝 1)) :
    ∃ (ν : ℕ → ℝ) (C_ν C₁ C₂ : ℝ) (E : ∀ n : ℕ, Set (SimpleGraph (Fin n))),
      0 < C_ν ∧ 0 < C₁ ∧ 0 < C₂ ∧ Tendsto ν atTop (𝓝 1) ∧
      (∀ᶠ n : ℕ in atTop,
        1 ≤ Δ n ∧ 3 / 4 ≤ ν n ∧ ν n ≤ 1 ∧
        1 - C_ν * (n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * (w n) ^ (β - 2) ≤ ν n ∧
        1 - 2 * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤
          (chungLuMeasure (powerLawWeight n β (w n) (m n))).real (E n) ∧
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G ∈ E n →
          (hubSet G (Δ n)).Nonempty ∧ IsLocallyStarLike G (Δ n) (δ n) (ν n) ∧
          (∀ ε : ℝ, 0 < ε →
            max ((17 / 2 : ℝ) * α * (1 - ν n))
              (34 * Real.pi * α ^ 2 * (δ n : ℝ) / (Δ n : ℝ)) ≤ ε →
            Real.log (2 * (n : ℝ)) ≤ ν n * (Δ n : ℝ) * ε ^ 2 / (342 * α ^ 2) →
            (exampleProbMeasure (Fin n)).real
              {p | 1 - Real.exp (-ν n * (Δ n : ℝ) * ε ^ 2 * α⁻¹ ^ 2 / 19) ≤
                liminf (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
                  {t' : ℕ | ∀ i ∈ hubSet G (Δ n),
                    |exampleHubFluctuation G (δ n) α t' p.1 p.2 i| ≤ ε}.indicator
                    (1 : ℕ → ℝ) t) atTop} = 1) ∧
          (∀ i ∈ hubSet G (Δ n), ∀ (t : ℕ) (s : ℝ),
            let k_low := ((G.neighborFinset i ∩ lowDegSet G (δ n)).card : ℝ)
            let α_i := effCoupling G (δ n) α i
            let s₁ := C₁ * ((n : ℝ) ^ (-(1 - lamLdn) / (β - 1)) +
              (n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * (w n) ^ (β - 2))
            let s₂ := C₂ * (n : ℝ) ^ (-1 / (2 * β - 2))
            (exampleProbMeasure (Fin n)).real
              {p | exampleHubFluctuation G (δ n) α t p.1 p.2 i ≤ s} ∈
              Set.Icc
                (cdf (gaussianReal 0 ⟨α_i ^ 2 / (2 * k_low), by positivity⟩) (s - s₁) - s₂)
                (cdf (gaussianReal 0 ⟨α_i ^ 2 / (2 * k_low), by positivity⟩) (s + s₁) + s₂))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        max ((17 / 2 : ℝ) * α * (1 - ν n)) (34 * Real.pi * α ^ 2 * (δ n : ℝ) / (Δ n : ℝ)) ≤ ε ∧
        Real.log (2 * (n : ℝ)) ≤ ν n * (Δ n : ℝ) * ε ^ 2 / (342 * α ^ 2)) ∧
      (∀ w₁ : ℝ, (∀ᶠ n in atTop, w n ≤ w₁) →
        ∀ κ ∈ Set.Ioo (0 : ℝ) (min (1 / 2) (min (1 - lamLdn) (lamLdn * (β - 2) / (β - 1)))),
          ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G ∈ E n →
            ∀ t₀ T : ℕ,
              (T : ℝ) ≤ Real.exp ((Δ n : ℝ) ^ (1 - 2 * κ)) →
              1 - Real.exp (-(Δ n : ℝ) ^ (1 - 2 * κ)) ≤
                (exampleProbMeasure (Fin n)).real
                  {p | ∀ i ∈ hubSet G (Δ n), ∀ t ∈ Finset.Ico t₀ (t₀ + T),
                    |exampleHubFluctuation G (δ n) α t p.1 p.2 i| ≤ 3 * α * (Δ n : ℝ) ^ (-κ)}) := by
  obtain ⟨M₁, M₂, L, ν, c₁, c₂, C_L, C_ν, hc₁, _, _, hC_ν, _, hν_lim, hev⟩ :=
    powerLaw_locallyStarLike_of_mul_lt_one hβ hcHub hlamHub0 hlamHub1 hcLdn hlamLdn0 hlamLdn1
      hlam_lt hw₀ hw_ge hw_o hm_eq hadm hΔ hδ
  have hβ1 : 0 < β - 1 := by linarith
  have hβ2 : 0 < β - 2 := by linarith
  let aΔ : ℝ := (1 / 2 : ℝ) * (lamHub * cHub)
  let bΔ : ℝ := 2 * (lamHub * cHub)
  let bδ : ℝ := 2 * (cLdn * cHub ^ lamLdn)
  have haΔ : 0 < aΔ := by dsimp only [aΔ]; positivity
  have hbΔ : 0 < bΔ := by dsimp only [bΔ]; positivity
  let c₁_a : ℝ := (34 * Real.pi * α ^ 2 / 3) * (bδ / aΔ)
  let c₁_b : ℝ := (17 / 6 : ℝ) * α * C_ν
  let C₁ : ℝ := max c₁_a c₁_b
  let C₂ : ℝ := 8 / √((3 / 4 : ℝ) * aΔ)
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (by dsimp only [c₁_b]; positivity) (le_max_right _ _)
  let E : ∀ n : ℕ, Set (SimpleGraph (Fin n)) := fun n ↦
    {G | ∀ [DecidableRel G.Adj],
      (hubSet G (Δ n)).Nonempty ∧ ((hubSet G (Δ n)).card : ℝ) ≤ (n : ℝ) ∧
      IsLocallyStarLike G (Δ n) (δ n) (ν n)}
  have hΔ_bounds : ∀ᶠ n : ℕ in atTop, 1 ≤ Δ n ∧ aΔ * (n : ℝ) ^ (1 / (β - 1)) ≤ (Δ n : ℝ) ∧
      (Δ n : ℝ) ≤ bΔ * (n : ℝ) ^ (1 / (β - 1)) := by
    have hn_top : Tendsto (fun n : ℕ ↦ aΔ * (n : ℝ) ^ (1 / (β - 1))) atTop atTop :=
      Tendsto.const_mul_atTop haΔ
        ((tendsto_rpow_atTop (div_pos zero_lt_one hβ1)).comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1, hm_eq,
      hΔ.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hΔ.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      hn_top.eventually_ge_atTop 1] with n hn hmn hgt hlt hge1
    have hmn_pos : 0 < lamHub * m n := by
      rw [hmn]; have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity
    have hlo : aΔ * (n : ℝ) ^ (1 / (β - 1)) ≤ (Δ n : ℝ) := by
      have h1 := ((lt_div_iff₀ hmn_pos).mp hgt).le; rw [hmn] at h1; dsimp only [aΔ]; linarith
    have hhi : (Δ n : ℝ) ≤ bΔ * (n : ℝ) ^ (1 / (β - 1)) := by
      have h1 := ((div_lt_iff₀ hmn_pos).mp hlt).le; rw [hmn] at h1; dsimp only [bΔ]; linarith
    exact ⟨by exact_mod_cast hge1.trans hlo, hlo, hhi⟩
  have hδ_div_Δ : ∀ᶠ n : ℕ in atTop,
      (δ n : ℝ) / (Δ n : ℝ) ≤ (bδ / aΔ) * (n : ℝ) ^ (-(1 - lamLdn) / (β - 1)) := by
    filter_upwards [eventually_ge_atTop 1, hm_eq, hΔ_bounds,
      hδ.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with n hn hmn ⟨_, hΔ_lo, _⟩ hlt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hm_rp : m n ^ lamLdn = cHub ^ lamLdn * (n : ℝ) ^ (lamLdn / (β - 1)) := by
      rw [hmn, Real.mul_rpow hcHub.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
        one_div, div_eq_mul_inv, mul_comm lamLdn]
    have hδ_hi : (δ n : ℝ) ≤ bδ * (n : ℝ) ^ (lamLdn / (β - 1)) := by
      have h1 := ((div_lt_iff₀ (by rw [hm_rp]; positivity : 0 < cLdn * m n ^ lamLdn)).mp hlt).le
      rw [hm_rp] at h1; dsimp only [bδ]; linarith
    refine (div_le_div₀ (by positivity) hδ_hi (by positivity) hΔ_lo).trans_eq ?_
    rw [show (bδ * (n : ℝ) ^ (lamLdn / (β - 1))) / (aΔ * (n : ℝ) ^ (1 / (β - 1))) =
      (bδ / aΔ) * ((n : ℝ) ^ (lamLdn / (β - 1)) * ((n : ℝ) ^ (1 / (β - 1)))⁻¹) by ring,
      ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
    congr 2; field_simp [hβ1.ne']; ring
  refine ⟨ν, C_ν, C₁, C₂, E, hC_ν, hC₁_pos, by dsimp only [C₂]; positivity, hν_lim, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1, hw_ge, hev, hΔ_bounds, hδ_div_Δ,
      hν_lim.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))]
      with n hn1 hwn_ge ⟨_, hM₂_le_n, _, hc₁_M₁, _, _, hν_le1, hν_rate, hprob⟩
        ⟨hΔ1, hΔ_lo, _⟩ hδΔ hν_gt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hwn_pos : 0 < w n := lt_of_lt_of_le hw₀ hwn_ge
    have hν0 : 0 < ν n := by linarith
    have hprobE : 1 - 2 * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤
        (chungLuMeasure (powerLawWeight n β (w n) (m n))).real (E n) := by
      refine hprob.trans (measureReal_mono (fun G hG inst ↦ ?_) (measure_ne_top _ _))
      rcases @hG inst with ⟨hhub_in, _, _, hcard_M₂, _, _, hlsl⟩
      exact ⟨⟨⟨0, hn1⟩, hhub_in ⟨0, hn1⟩ (Nat.succ_le_of_lt (Nat.cast_pos.mp
        (lt_of_lt_of_le (by positivity) hc₁_M₁)))⟩,
        hcard_M₂.trans (Nat.cast_le.mpr hM₂_le_n), hlsl⟩
    refine ⟨hΔ1, hν_gt.le, hν_le1, hν_rate, hprobE, fun G inst hGE ↦ ?_⟩
    rcases @hGE inst with ⟨hHub_ne, hcard_n, hlsl⟩
    refine ⟨hHub_ne, hlsl, fun ε hε hε_ge hlog_n ↦ (theoremC_asymptotic_reduction G hlsl hHub_ne hΔ1
      hν0 hα hε hε_ge).2 ((Real.log_le_log (by have := hHub_ne.card_pos; positivity)
        (by linarith)).trans hlog_n), fun i hi t s ↦ ?_⟩
    intro k_low α_i s₁ s₂
    let s₁_raw := α_i * (2 * Real.pi) * (17 * α * (δ n : ℝ) / (3 * (G.maxDegree : ℝ))) +
      α * (G.maxDegree : ℝ)⁻¹ * (1 - starLikeIndexAt G (δ n) i) * (G.degree i : ℝ) * (17 / 6)
    rcases theoremC_gaussian_fluctuation G hlsl hΔ1 hν0 hi hα t s with ⟨hg1, hg2⟩
    have hs₁_le : s₁_raw ≤ s₁ := by
      have hraw := s1_hub_le_of_isLocallyStarLike G hlsl hΔ1 hi hα.le
      have ht1 : (34 * Real.pi * α ^ 2 / 3) * ((δ n : ℝ) / (Δ n : ℝ)) ≤
          C₁ * (n : ℝ) ^ (-(1 - lamLdn) / (β - 1)) :=
        ((mul_le_mul_of_nonneg_left hδΔ (by positivity)).trans_eq (by dsimp [c₁_a]; ring)).trans
          (mul_le_mul_of_nonneg_right (le_max_left c₁_a c₁_b) (by positivity))
      have h1sub : 1 - ν n ≤ C_ν * (n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * (w n) ^ (β - 2) := by
        linarith
      have ht2 : (17 / 6 : ℝ) * α * (1 - ν n) ≤
          C₁ * ((n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) * (w n) ^ (β - 2)) :=
        ((mul_le_mul_of_nonneg_left h1sub (by positivity)).trans_eq (by dsimp [c₁_b]; ring)).trans
          (mul_le_mul_of_nonneg_right (le_max_right c₁_a c₁_b) (by positivity))
      dsimp only [s₁_raw, s₁]; linarith
    have hs₂_le : 8 / √k_low ≤ s₂ := by
      have hk_ge : ((3 / 4 : ℝ) * aΔ) * (n : ℝ) ^ (1 / (β - 1)) ≤ k_low :=
        ((le_of_eq (by ring)).trans (mul_le_mul hν_gt.le hΔ_lo (by positivity) hν0.le)).trans
          (card_inter_lowDegSet_ge hlsl hΔ1 hν0.le hi)
      have hsq_rpow : √((n : ℝ) ^ (1 / (β - 1))) = (n : ℝ) ^ (1 / (2 * β - 2)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; congr 1; field_simp [hβ1.ne']
      have hsqrt_ge : √((3 / 4 : ℝ) * aΔ) * (n : ℝ) ^ (1 / (2 * β - 2)) ≤ √k_low := by
        rw [← hsq_rpow, ← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hk_ge
      calc 8 / √k_low ≤ 8 / (√((3 / 4 : ℝ) * aΔ) * (n : ℝ) ^ (1 / (2 * β - 2))) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_ge
        _ = C₂ * ((n : ℝ) ^ (1 / (2 * β - 2)))⁻¹ := by dsimp only [C₂]; ring
        _ = s₂ := by dsimp only [s₂]; rw [← Real.rpow_neg hn_pos.le, neg_div]
    have hmono := monotone_cdf (gaussianReal 0 ⟨α_i ^ 2 / (2 * k_low), by positivity⟩)
    exact ⟨by linarith [hg1, hmono (by linarith : s - s₁ ≤ s - s₁_raw)],
      by linarith [hg2, hmono (by linarith : s + s₁_raw ≤ s + s₁)]⟩
  · intro ε hε
    have ht_ν : Tendsto (fun n : ℕ ↦ (17 / 2 : ℝ) * α * (1 - ν n)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hν_lim).const_mul ((17 / 2 : ℝ) * α)
    have ht_δΔ : Tendsto (fun n : ℕ ↦ 34 * Real.pi * α ^ 2 * (δ n : ℝ) / (Δ n : ℝ))
        atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
        (tendsto_const_mul_rpow_neg' (34 * Real.pi * α ^ 2 * (bδ / aΔ))
          (div_pos (by linarith : 0 < 1 - lamLdn) hβ1))
      filter_upwards [hδ_div_Δ] with n hle
      calc 34 * Real.pi * α ^ 2 * (δ n : ℝ) / (Δ n : ℝ)
          = 34 * Real.pi * α ^ 2 * ((δ n : ℝ) / (Δ n : ℝ)) := by ring
        _ ≤ 34 * Real.pi * α ^ 2 * ((bδ / aΔ) * (n : ℝ) ^ (-(1 - lamLdn) / (β - 1))) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (34 * Real.pi * α ^ 2 * (bδ / aΔ)) * (n : ℝ) ^ (-((1 - lamLdn) / (β - 1))) := by
            rw [neg_div]; ring
    have ht_log := (tendsto_log_div_natCast_rpow' (div_pos zero_lt_one hβ1)).const_mul 2
    rw [mul_zero] at ht_log
    filter_upwards [eventually_ge_atTop 2, ht_ν.eventually (Iio_mem_nhds hε),
      ht_δΔ.eventually (Iio_mem_nhds hε), hΔ_bounds,
      hν_lim.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)),
      ht_log.eventually (Iio_mem_nhds
        (by positivity : 0 < (3 / 4 : ℝ) * aΔ * ε ^ 2 / (342 * α ^ 2)))]
      with n hn2 h1 h2 ⟨_, hΔ_lo, _⟩ hν_gt hlog_lt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_le := ((div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp
      (by rwa [← mul_div_assoc] at hlog_lt)).le
    refine ⟨max_le h1.le h2.le, ((log_two_mul_le_two_mul_log hn2 hn_pos le_rfl).trans
      hlog_le).trans ?_⟩
    calc (3 / 4 : ℝ) * aΔ * ε ^ 2 / (342 * α ^ 2) * (n : ℝ) ^ (1 / (β - 1))
        = ((3 / 4 : ℝ) * (aΔ * (n : ℝ) ^ (1 / (β - 1)))) * (ε ^ 2 / (342 * α ^ 2)) := by ring
      _ ≤ (ν n * (Δ n : ℝ)) * (ε ^ 2 / (342 * α ^ 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hν_gt.le hΔ_lo (by positivity) (by linarith))
            (by positivity)
      _ = ν n * (Δ n : ℝ) * ε ^ 2 / (342 * α ^ 2) := by ring
  · intro w₁ hw_le κ hκ
    have hκ0 : 0 < κ := hκ.1
    have hκ_half : κ < 1 / 2 := hκ.2.trans_le (min_le_left _ _)
    have hκ_ldn : κ < 1 - lamLdn := (hκ.2.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have hκ_pl' : κ < lamLdn * (β - 2) := ((hκ.2.trans_le (min_le_right _ _)).trans_le
      (min_le_right _ _)).trans (div_lt_self (by positivity) (by linarith))
    obtain ⟨n₀, hn₀⟩ := (hw_ge.and hw_le).exists
    have hw₁_pos : 0 < w₁ := lt_of_lt_of_le hw₀ (hn₀.1.trans hn₀.2)
    have ht1 := tendsto_const_mul_rpow_neg' ((34 * Real.pi * α / 3) * (bδ / aΔ))
      (div_pos (by linarith : 0 < 1 - lamLdn - κ) hβ1)
    have ht2 := tendsto_const_mul_rpow_neg' ((17 / 6 : ℝ) * C_ν * w₁ ^ (β - 2))
      (div_pos (by linarith : 0 < lamLdn * (β - 2) - κ) hβ1)
    have ht3 := (tendsto_log_div_natCast_rpow'
      (div_pos (by linarith : 0 < 1 - 2 * κ) hβ1)).const_mul 2
    rw [mul_zero] at ht3
    filter_upwards [eventually_ge_atTop 2, hw_ge, hw_le, hev, hΔ_bounds, hδ_div_Δ,
      hν_lim.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)),
      ht1.eventually (Iio_mem_nhds (by positivity : 0 < (1 / 4 : ℝ) * bΔ ^ (-κ))),
      ht2.eventually (Iio_mem_nhds (by positivity : 0 < (1 / 4 : ℝ) * bΔ ^ (-κ))),
      ht3.eventually (Iio_mem_nhds (by positivity : 0 < (1 / 4 : ℝ) * aΔ ^ (1 - 2 * κ)))]
      with n hn2 hwn_ge hwn_le ⟨_, _, _, _, _, _, _, hν_rate, _⟩
        ⟨hΔ1, hΔ_lo, hΔ_hi⟩ hδΔ hν_gt ht1_n ht2_n ht3_n G inst hGE t₀ T hT
    rcases @hGE inst with ⟨hHub_ne, hcard_n, hlsl⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hwn_pos : 0 < w n := lt_of_lt_of_le hw₀ hwn_ge
    have hΔ_neg_κ : bΔ ^ (-κ) * (n : ℝ) ^ (-κ / (β - 1)) ≤ (Δ n : ℝ) ^ (-κ) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hΔ1) hΔ_hi (neg_nonpos.mpr hκ0.le)
      rwa [Real.mul_rpow hbΔ.le (by positivity), ← Real.rpow_mul hn_pos.le,
        show (1 / (β - 1)) * -κ = -κ / (β - 1) by ring] at h1
    have hshad_bd : 34 * Real.pi * α * (δ n : ℝ) / (3 * (Δ n : ℝ)) ≤
        (1 / 4 : ℝ) * (Δ n : ℝ) ^ (-κ) := by
      have hsp : (n : ℝ) ^ (-(1 - lamLdn) / (β - 1)) =
          (n : ℝ) ^ (-((1 - lamLdn - κ) / (β - 1))) * (n : ℝ) ^ (-κ / (β - 1)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      calc 34 * Real.pi * α * (δ n : ℝ) / (3 * (Δ n : ℝ))
          ≤ (34 * Real.pi * α / 3) * ((bδ / aΔ) * (n : ℝ) ^ (-(1 - lamLdn) / (β - 1))) :=
            (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hδΔ (by positivity))
        _ = ((34 * Real.pi * α / 3) * (bδ / aΔ) * (n : ℝ) ^ (-((1 - lamLdn - κ) / (β - 1)))) *
              (n : ℝ) ^ (-κ / (β - 1)) := by rw [hsp]; ring
        _ ≤ ((1 / 4 : ℝ) * bΔ ^ (-κ)) * (n : ℝ) ^ (-κ / (β - 1)) :=
            mul_le_mul_of_nonneg_right ht1_n.le (by positivity)
        _ ≤ (1 / 4 : ℝ) * (Δ n : ℝ) ^ (-κ) :=
            (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hΔ_neg_κ (by norm_num))
    have hnonldn_bd : (17 / 6 : ℝ) * (1 - ν n) ≤ (1 / 4 : ℝ) * (Δ n : ℝ) ^ (-κ) := by
      have h1sub : 1 - ν n ≤ C_ν * w₁ ^ (β - 2) * (n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) :=
        (by linarith : 1 - ν n ≤ C_ν * (n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) *
          (w n) ^ (β - 2)).trans ((mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hwn_pos.le hwn_le hβ2.le) (by positivity)).trans_eq (by ring))
      have hsp : (n : ℝ) ^ (-lamLdn * (β - 2) / (β - 1)) =
          (n : ℝ) ^ (-((lamLdn * (β - 2) - κ) / (β - 1))) * (n : ℝ) ^ (-κ / (β - 1)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      calc (17 / 6 : ℝ) * (1 - ν n)
          ≤ (((17 / 6 : ℝ) * C_ν * w₁ ^ (β - 2)) *
              (n : ℝ) ^ (-((lamLdn * (β - 2) - κ) / (β - 1)))) * (n : ℝ) ^ (-κ / (β - 1)) :=
            (mul_le_mul_of_nonneg_left h1sub (by norm_num)).trans_eq (by rw [hsp]; ring)
        _ ≤ ((1 / 4 : ℝ) * bΔ ^ (-κ)) * (n : ℝ) ^ (-κ / (β - 1)) :=
            mul_le_mul_of_nonneg_right ht2_n.le (by positivity)
        _ ≤ (1 / 4 : ℝ) * (Δ n : ℝ) ^ (-κ) :=
            (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hΔ_neg_κ (by norm_num))
    have hcard_bd : Real.log (2 * ((hubSet G (Δ n)).card : ℝ)) ≤
        (1 / 4 : ℝ) * (Δ n : ℝ) ^ (1 - 2 * κ) := by
      have hΔ_12κ : aΔ ^ (1 - 2 * κ) * (n : ℝ) ^ ((1 - 2 * κ) / (β - 1)) ≤
          (Δ n : ℝ) ^ (1 - 2 * κ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hΔ_lo (by linarith : 0 ≤ 1 - 2 * κ)
        rwa [Real.mul_rpow haΔ.le (by positivity), ← Real.rpow_mul hn_pos.le,
          show (1 / (β - 1)) * (1 - 2 * κ) = (1 - 2 * κ) / (β - 1) by ring] at h1
      have h3_le := ((div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp
        (by rwa [← mul_div_assoc] at ht3_n)).le
      exact ((log_two_mul_le_two_mul_log hn2 (Nat.cast_pos.mpr hHub_ne.card_pos) hcard_n).trans
        h3_le).trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hΔ_12κ (by norm_num)))
    exact theoremC_long_window G hlsl hHub_ne hΔ1 hν_gt.le hα hshad_bd hnonldn_bd hcard_bd t₀ T hT

/-! ## Section 4: Joint Intended-Domain Non-Vacuity Witnesses -/

private lemma tendsto_natFloor_div' {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n : ℕ ↦ ((⌊f n⌋₊ : ℕ) : ℝ) / f n) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hf.inv_tendsto_atTop) tendsto_const_nhds ?_ ?_
  · filter_upwards [hf.eventually_gt_atTop 0] with n hfn
    rw [show 1 - (f n)⁻¹ = (f n - 1) / f n by field_simp]
    exact (div_le_div_iff_of_pos_right hfn).mpr (Nat.sub_one_lt_floor (f n)).le
  · filter_upwards [hf.eventually_gt_atTop 0] with n hfn
    exact (div_le_one hfn).mpr (Nat.floor_le hfn.le)

/-- **Joint intended-domain non-vacuity witness for Theorem A (`sec:intro_informal_star`)**:
at `L = 10000`, `α = 9 / 10` (`0.9` in Section 1.2), `κ = 1 / 4`, `ε = 1 / 10`, and `T = 1000`,
all hypotheses and conclusions of `theoremA_asymptotic_reduction`, `theoremA_long_window`, and
`theoremA_gaussian_fluctuation` hold simultaneously with strictly positive probability bounds. -/
theorem exists_theoremA_witness :
    let L : ℕ := 10000; let α : ℝ := 9 / 10; let κ : ℝ := 1 / 4; let ε : ℝ := 1 / 10
    let T : ℕ := 1000
    1 ≤ L ∧ κ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ 72 * α ≤ √(L : ℝ) ∧
    0 < 1 - Real.exp (-(L : ℝ) * ε ^ 2 * α⁻¹ ^ 2 / 9) ∧
    (exampleProbMeasure (Fin (L + 1))).real {p | 1 - Real.exp (-(L : ℝ) * ε ^ 2 * α⁻¹ ^ 2 / 9) ≤
      liminf (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
        {t' : ℕ | |exampleStarFluctuation L α t' p.1 p.2| ≤ ε}.indicator (1 : ℕ → ℝ) t) atTop} = 1 ∧
    0 < 1 - Real.exp (-(L : ℝ) ^ (1 - 2 * κ)) ∧
    (∀ t₀ : ℕ, 1 - Real.exp (-(L : ℝ) ^ (1 - 2 * κ)) ≤ (exampleProbMeasure (Fin (L + 1))).real
      {p | ∀ t ∈ Finset.Ico t₀ (t₀ + T),
        |exampleStarFluctuation L α t p.1 p.2| ≤ 3 * (L : ℝ) ^ (-κ) * α}) ∧
    (∀ (t : ℕ) (s : ℝ),
      (exampleProbMeasure (Fin (L + 1))).real {p | exampleStarFluctuation L α t p.1 p.2 ≤ s} ∈
        Set.Icc
          (cdf (gaussianReal 0 ⟨α ^ 2 / (2 * (L : ℝ)), by positivity⟩)
            (s - 36 * α ^ 2 * (L : ℝ)⁻¹) - 8 * (L : ℝ) ^ (-(1 / 2 : ℝ)))
          (cdf (gaussianReal 0 ⟨α ^ 2 / (2 * (L : ℝ)), by positivity⟩)
            (s + 36 * α ^ 2 * (L : ℝ)⁻¹) + 8 * (L : ℝ) ^ (-(1 / 2 : ℝ)))) := by
  dsimp only
  have hL : 1 ≤ (10000 : ℕ) := by decide
  have hsqrt : √((10000 : ℕ) : ℝ) = 100 := by
    rw [show ((10000 : ℕ) : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrpow_half : ((10000 : ℕ) : ℝ) ^ (1 - 2 * (1 / 4 : ℝ)) = 100 := by
    rw [show (1 : ℝ) - 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, hsqrt]
  have hrpow_34 : ((10000 : ℕ) : ℝ) ^ (1 - (1 / 4 : ℝ)) = 1000 := by
    rw [show ((10000 : ℕ) : ℝ) = (10 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hε_ge : 68 * Real.pi * (9 / 10 : ℝ) ^ 2 / (3 * ((10000 : ℕ) : ℝ)) ≤ 1 / 10 := by
    push_cast; linarith [Real.pi_lt_d2]
  have hT_le : ((1000 : ℕ) : ℝ) ≤ Real.exp (((10000 : ℕ) : ℝ) ^ (1 - 2 * (1 / 4 : ℝ))) := by
    rw [hrpow_half, show (100 : ℝ) = (10 : ℕ) * (10 : ℝ) by norm_num, Real.exp_nat_mul]
    have h11 : (11 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
    exact (by norm_num : ((1000 : ℕ) : ℝ) ≤ 11 ^ 10).trans (pow_le_pow_left₀ (by norm_num) h11 10)
  refine ⟨hL, ⟨by norm_num, by norm_num⟩, by rw [hsqrt]; norm_num,
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)),
    (theoremA_asymptotic_reduction hL (by norm_num) (by norm_num) hε_ge).2 (by push_cast; linarith),
    by rw [hrpow_half]; exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)),
    fun t₀ ↦ theoremA_long_window hL (by norm_num) (by rw [hrpow_34]; norm_num)
      (by rw [hrpow_half]; linarith) t₀ 1000 hT_le,
    fun t s ↦ theoremA_gaussian_fluctuation hL (by norm_num) t s⟩

/-- **Joint intended-domain non-vacuity witness for Theorems B + C (`sec:intro_informa_PL`)**:
at `β = 3`, `w n = 2`, `α = 9 / 10`, `κ = 1 / 8`, `ε = 1 / 10`, `lamLdn = 1 / 2`, `lamHub = 1 / 2`,
`cHub = 1`, `cLdn = 1`, `m n = √n`, `Δ n = ⌊√n / 2⌋₊`, and `δ n = ⌊n ^ (1 / 4)⌋₊`, eventually in
`n` with `chungLuMeasure` probability `≥ 1 - 2 * n ^ (-1 / 5) > 0`, `(hubSet G (Δ n)).Nonempty`,
`IsLocallyStarLike G (Δ n) (δ n) (ν n)`, and Theorem C(i)–(iii) hold simultaneously. -/
theorem exists_theoremBC_powerLaw_witness :
    let m : ℕ → ℝ := fun n ↦ 1 * (n : ℝ) ^ (1 / (3 - 1 : ℝ))
    let Δ : ℕ → ℕ := fun n ↦ ⌊(1 / 2 : ℝ) * m n⌋₊
    let δ : ℕ → ℕ := fun n ↦ ⌊1 * m n ^ (1 / 2 : ℝ)⌋₊
    let α : ℝ := 9 / 10; let κ : ℝ := 1 / 8; let ε : ℝ := 1 / 10
    ∃ (ν : ℕ → ℝ) (C₁ C₂ : ℝ) (E : ∀ n : ℕ, Set (SimpleGraph (Fin n))),
      0 < C₁ ∧ 0 < C₂ ∧ Tendsto ν atTop (𝓝 1) ∧
      ∀ᶠ n : ℕ in atTop,
        IsChungLuAdmissible (powerLawWeight n 3 2 (m n)) ∧
        0 < 1 - 2 * (n : ℝ) ^ (-(1 / 5 : ℝ)) ∧
        1 - 2 * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤
          (chungLuMeasure (powerLawWeight n 3 2 (m n))).real (E n) ∧
        0 < 1 - Real.exp (-(Δ n : ℝ) ^ (1 - 2 * κ)) ∧
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G ∈ E n →
          (hubSet G (Δ n)).Nonempty ∧ IsLocallyStarLike G (Δ n) (δ n) (ν n) ∧
          (exampleProbMeasure (Fin n)).real
            {p | 1 - Real.exp (-ν n * (Δ n : ℝ) * ε ^ 2 * α⁻¹ ^ 2 / 19) ≤
              liminf (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
                {t' : ℕ | ∀ i ∈ hubSet G (Δ n),
                  |exampleHubFluctuation G (δ n) α t' p.1 p.2 i| ≤ ε}.indicator
                  (1 : ℕ → ℝ) t) atTop} = 1 ∧
          (∀ t₀ T : ℕ, (T : ℝ) ≤ Real.exp ((Δ n : ℝ) ^ (1 - 2 * κ)) →
            1 - Real.exp (-(Δ n : ℝ) ^ (1 - 2 * κ)) ≤
              (exampleProbMeasure (Fin n)).real
                {p | ∀ i ∈ hubSet G (Δ n), ∀ t ∈ Finset.Ico t₀ (t₀ + T),
                  |exampleHubFluctuation G (δ n) α t p.1 p.2 i| ≤ 3 * α * (Δ n : ℝ) ^ (-κ)}) ∧
          (∀ i ∈ hubSet G (Δ n), ∀ (t : ℕ) (s : ℝ),
            let k_low := ((G.neighborFinset i ∩ lowDegSet G (δ n)).card : ℝ)
            let α_i := effCoupling G (δ n) α i
            let s₁ := C₁ * ((n : ℝ) ^ (-(1 / 4 : ℝ)) + (n : ℝ) ^ (-(1 / 4 : ℝ)) * 2)
            let s₂ := C₂ * (n : ℝ) ^ (-(1 / 4 : ℝ))
            (exampleProbMeasure (Fin n)).real
              {p | exampleHubFluctuation G (δ n) α t p.1 p.2 i ≤ s} ∈
              Set.Icc
                (cdf (gaussianReal 0 ⟨α_i ^ 2 / (2 * k_low), by positivity⟩) (s - s₁) - s₂)
                (cdf (gaussianReal 0 ⟨α_i ^ 2 / (2 * k_low), by positivity⟩) (s + s₁) + s₂)) := by
  intro m Δ δ α κ ε
  have hwo : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ) ^ ((1 / 2 : ℝ) / (3 - 1))) atTop (𝓝 0) :=
    (tendsto_const_mul_rpow_neg' 2 (by norm_num : (0 : ℝ) < 1 / 4)).congr' <| by
      filter_upwards [eventually_ge_atTop 1] with n _
      rw [Real.rpow_neg (Nat.cast_nonneg n), show ((1 / 2 : ℝ) / (3 - 1)) = 1 / 4 by norm_num]; ring
  have hm_eq : ∀ᶠ n : ℕ in atTop, m n = 1 * (n : ℝ) ^ (1 / (3 - 1 : ℝ)) :=
    Eventually.of_forall fun _ ↦ rfl
  have hw_ge : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ 2 := Eventually.of_forall fun _ ↦ le_rfl
  have hadm := eventually_isChungLuAdmissible_powerLawWeight_of_three_le (le_refl 3) zero_lt_one
    (by norm_num : (1 / 2 : ℝ) ≤ 1) zero_lt_two (by norm_num) hw_ge hm_eq hwo
  have hm_top : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * m n) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / (3 - 1))).comp
        tendsto_natCast_atTop_atTop).congr fun n ↦ by dsimp [m]; ring)
  have hδ_top : Tendsto (fun n : ℕ ↦ 1 * m n ^ (1 / 2 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / (3 - 1))).comp
        tendsto_natCast_atTop_atTop)).congr fun n ↦ by dsimp [m]; simp only [one_mul]
  obtain ⟨ν, _, C₁, C₂, E, _, hC₁, hC₂, hν_lim, hev_main, hev_i, hev_ii⟩ :=
    theoremC_powerLaw_network (w := fun _ ↦ 2) (m := m) (Δ := Δ) (δ := δ) (α := α)
      (by norm_num : (2 : ℝ) < 3) zero_lt_one (by norm_num) (by norm_num) zero_lt_one
      (by norm_num) (by norm_num) (by norm_num) zero_lt_two (by norm_num : (0 : ℝ) < α)
      hw_ge hwo hm_eq hadm (tendsto_natFloor_div' hm_top) (tendsto_natFloor_div' hδ_top)
  have hprob_pos : ∀ᶠ n : ℕ in atTop, 0 < 1 - 2 * (n : ℝ) ^ (-(1 / 5 : ℝ)) :=
    (show Tendsto (fun n : ℕ ↦ 1 - 2 * (n : ℝ) ^ (-(1 / 5 : ℝ))) atTop (𝓝 1) by
      simpa using tendsto_const_nhds.sub (tendsto_const_mul_rpow_neg' 2 (by norm_num))).eventually
      (Ioi_mem_nhds zero_lt_one)
  refine ⟨ν, C₁, C₂, E, hC₁, hC₂, hν_lim, ?_⟩
  filter_upwards [hadm, hprob_pos, hev_main, hev_i ε (by norm_num),
    hev_ii 2 (Eventually.of_forall fun _ ↦ le_rfl) κ ⟨by norm_num, by norm_num⟩]
    with n hadm_n hp_pos ⟨hΔ1, _, _, _, hprob, hG_all⟩ ⟨hε_th, hlog_th⟩ hwin_n
  refine ⟨hadm_n, hp_pos, hprob, sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hΔ1) _))), fun G inst hGE ↦ ?_⟩
  rcases hG_all G hGE with ⟨hHub_ne, hlsl, hi_part, hiii_part⟩
  refine ⟨hHub_ne, hlsl, hi_part ε (by norm_num) hε_th hlog_th, hwin_n G hGE, fun i hi t s ↦ ?_⟩
  simpa only [show (-(1 - (1 / 2 : ℝ)) / (3 - 1 : ℝ)) = -(1 / 4 : ℝ) by norm_num,
    show (-(1 / 2 : ℝ) * (3 - 2 : ℝ) / (3 - 1 : ℝ)) = -(1 / 4 : ℝ) by norm_num,
    show ((2 : ℝ) ^ (3 - 2 : ℝ)) = (2 : ℝ) by norm_num,
    show (-1 / (2 * 3 - 2 : ℝ)) = -(1 / 4 : ℝ) by norm_num] using hiii_part i hi t s

end Papers.arxiv_2408_11178
