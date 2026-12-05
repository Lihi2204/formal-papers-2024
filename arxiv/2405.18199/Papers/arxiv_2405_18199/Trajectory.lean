module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ashok Cutkosky, "Adam with
   model exponential moving average is effective for nonconvex optimization", arXiv:2405.18199
   (v1), https://arxiv.org/abs/2405.18199v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18199.Setting
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Online-to-Nonconvex Product Space, Causal Trajectory, and Empirical EMA Law

This module defines the i.i.d. `(Exp(1), ν)` product probability space, the causal execution of
Algorithm 1, and the empirical exponential moving average (EMA) law `y_t` from
Ahn and Cutkosky (`arXiv:2405.18199v1`), under standard Lean axioms.

## Main declarations

* `o2ncMeasure`, `o2ncPast`, `o2ncMeasure_map_past_pair`, `integral_past_prod_exp_noise`,
  `integral_past_alpha_noise`: infinite product probability space for i.i.d. `(Exp(1), ν)` draws
  and causal past-vs-current disintegration / Fubini identities.
* `o2ncPrefix`, `o2ncX`, `o2ncZ`, `o2ncG`, `o2ncXBar`: causal online-to-nonconvex trajectory and
  model EMA iterates, together with recursive/closed-form identities, measurability, and causal
  factorizations.
* `emaWeight`, `emaPointMeasure`, `emaPointMeasure_mem_admissibleMeasures`,
  `regStationNorm_o2ncXBar_le`: empirical EMA law `y_t` and admissibility for `(λ, ε)`-stationarity.

## Source correspondence

From `main_neurips.tex` (`arXiv:2405.18199v1`):

* Section 3, `\label{alg:o2nc}`: `o2ncMeasure`, `o2ncPrefix`, `o2ncX`, `o2ncZ`, `o2ncG`,
  `o2ncXBar`.
* Section 3 & Appendix A, `\label{lem:o2nc}` & `\label{pf:lem:o2nc}`: `emaWeight`,
  `emaPointMeasure`, `emaPointMeasure_mem_admissibleMeasures`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_18199

/-! ### Product Probability Space and Causal Disintegration -/

section ProbabilitySpace

/-- Product probability law on infinite trajectories `ω : ℕ → ℝ × 𝒵` with independent i.i.d.
stepsize-noise pairs `(α_k, r_k) ~ (expMeasure 1).prod ν`. -/
def o2ncMeasure {𝒵 : Type*} [MeasurableSpace 𝒵] (ν : Measure 𝒵) : Measure (ℕ → ℝ × 𝒵) :=
  Measure.infinitePi (fun _ : ℕ ↦ (expMeasure 1).prod ν)

/-- Definitional formula for `o2ncMeasure`. -/
theorem o2ncMeasure_def {𝒵 : Type*} [MeasurableSpace 𝒵] (ν : Measure 𝒵) :
    o2ncMeasure ν = Measure.infinitePi (fun _ : ℕ ↦ (expMeasure 1).prod ν) :=
  rfl

/-- `o2ncMeasure ν` is a probability measure whenever `ν` is a probability measure. -/
instance instIsProbabilityMeasureO2ncMeasure {𝒵 : Type*} [MeasurableSpace 𝒵] (ν : Measure 𝒵)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (o2ncMeasure ν) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [o2ncMeasure_def]
  infer_instance

/-- Causal prefix projection extracting the first `k` pairs `j ↦ ω j.1` for `j : Fin k`. -/
def o2ncPast {𝒵 : Type*} (k : ℕ) (ω : ℕ → ℝ × 𝒵) : Fin k → ℝ × 𝒵 :=
  fun j ↦ ω j.1

/-- Definitional formula for `o2ncPast`. -/
theorem o2ncPast_def {𝒵 : Type*} (k : ℕ) (ω : ℕ → ℝ × 𝒵) :
    o2ncPast k ω = fun j ↦ ω j.1 :=
  rfl

/-- `o2ncPast k` is measurable. -/
theorem measurable_o2ncPast {𝒵 : Type*} [MeasurableSpace 𝒵] (k : ℕ) :
    Measurable (o2ncPast k : (ℕ → ℝ × 𝒵) → Fin k → ℝ × 𝒵) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply j.1

private lemma o2ncPast_succ_init {𝒵 : Type*} (k : ℕ) (ω : ℕ → ℝ × 𝒵) :
    Fin.init (o2ncPast (k + 1) ω) = o2ncPast k ω := by
  funext j
  simp [o2ncPast_def, Fin.init]

private lemma o2ncPast_succ_last {𝒵 : Type*} (k : ℕ) (ω : ℕ → ℝ × 𝒵) :
    o2ncPast (k + 1) ω (Fin.last k) = ω k := by
  simp [o2ncPast_def]

/-- Independence of the `k`-th sample `ω k` from the causal past `o2ncPast k ω`: the joint law
splits as the product of the past marginal and `(expMeasure 1).prod ν`. -/
theorem o2ncMeasure_map_past_pair {𝒵 : Type*} [MeasurableSpace 𝒵] (ν : Measure 𝒵)
    [IsProbabilityMeasure ν] (k : ℕ) :
    (o2ncMeasure ν).map (fun ω ↦ (o2ncPast k ω, ω k)) =
      ((o2ncMeasure ν).map (o2ncPast k)).prod ((expMeasure 1).prod ν) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let P : ℕ → Measure (ℝ × 𝒵) := fun _ ↦ (expMeasure 1).prod ν
  let e : Fin k → ℕ := Fin.val
  let g : Unit → ℕ := fun _ ↦ k
  have hg : Function.Injective g := fun _ _ _ ↦ rfl
  have heg : Disjoint (Set.range e) (Set.range g) := by
    rw [Set.disjoint_left]
    rintro n ⟨j, rfl⟩ ⟨_, hjk⟩
    exact absurd hjk.symm j.isLt.ne
  have hpair := TauCeti.Probability.infinitePi_map_pair_comp P hg heg
  have he_eq : (fun (x : ℕ → ℝ × 𝒵) (a : Fin k) ↦ x (e a)) = o2ncPast k := rfl
  rw [he_eq] at hpair
  let proj : (Fin k → ℝ × 𝒵) × (Unit → ℝ × 𝒵) → (Fin k → ℝ × 𝒵) × (ℝ × 𝒵) :=
    Prod.map id (fun f ↦ f ())
  have hproj_meas : Measurable proj :=
    measurable_id.prodMap (measurable_pi_apply ())
  have hcomp : (fun ω : ℕ → ℝ × 𝒵 ↦ (o2ncPast k ω, ω k)) =
      proj ∘ (fun ω : ℕ → ℝ × 𝒵 ↦ (fun j : Fin k ↦ ω (e j), fun _ : Unit ↦ ω k)) := rfl
  have hunit : (Measure.infinitePi (fun b : Unit ↦ P (g b))).map (fun f : Unit → ℝ × 𝒵 ↦ f ()) =
      (expMeasure 1).prod ν := by
    simpa [P, g] using Measure.infinitePi_map_eval (fun b : Unit ↦ P (g b)) ()
  rw [o2ncMeasure_def, hcomp, ← Measure.map_map hproj_meas
    ((Measurable.of_eval fun j : Fin k ↦ measurable_pi_apply (e j)).prodMk
      (Measurable.of_eval fun _ : Unit ↦ measurable_pi_apply k)), hpair]
  change (((Measure.infinitePi P).map (o2ncPast k)).prod
      (Measure.infinitePi fun b : Unit ↦ P (g b))).map (Prod.map id (fun f ↦ f ())) = _
  rw [← Measure.map_prod_map ((Measure.infinitePi P).map (o2ncPast k))
    (Measure.infinitePi fun b : Unit ↦ P (g b)) measurable_id (measurable_pi_apply ()),
    Measure.map_id, hunit]

/-- Marginal law of a single coordinate `ω k` under `o2ncMeasure ν` is `(expMeasure 1).prod ν`. -/
theorem o2ncMeasure_map_eval {𝒵 : Type*} [MeasurableSpace 𝒵] (ν : Measure 𝒵)
    [IsProbabilityMeasure ν] (k : ℕ) :
    (o2ncMeasure ν).map (fun ω ↦ ω k) = (expMeasure 1).prod ν := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [o2ncMeasure_def]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ (expMeasure 1).prod ν) k

/-- Marginal law of the scalar stepsize `(ω k).1` under `o2ncMeasure ν` is `expMeasure 1`. -/
theorem o2ncMeasure_map_eval_fst {𝒵 : Type*} [MeasurableSpace 𝒵] (ν : Measure 𝒵)
    [IsProbabilityMeasure ν] (k : ℕ) :
    (o2ncMeasure ν).map (fun ω ↦ (ω k).1) = expMeasure 1 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hcomp : (fun ω : ℕ → ℝ × 𝒵 ↦ (ω k).1) = Prod.fst ∘ (fun ω ↦ ω k) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply k), o2ncMeasure_map_eval,
    ← Measure.fst, Measure.fst_prod]

/-- Joint marginal law of two distinct scalar stepsizes `((ω j).1, (ω k).1)` under
`o2ncMeasure ν` is `(expMeasure 1).prod (expMeasure 1)`. -/
theorem o2ncMeasure_map_eval_pair_fst {𝒵 : Type*} [MeasurableSpace 𝒵] (ν : Measure 𝒵)
    [IsProbabilityMeasure ν] {j k : ℕ} (hjk : j ≠ k) :
    (o2ncMeasure ν).map (fun ω ↦ ((ω j).1, (ω k).1)) =
      (expMeasure 1).prod (expMeasure 1) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hcomp : (fun ω : ℕ → ℝ × 𝒵 ↦ ((ω j).1, (ω k).1)) =
      Prod.map Prod.fst Prod.fst ∘ (fun ω ↦ (ω j, ω k)) := rfl
  have hpair : (o2ncMeasure ν).map (fun ω ↦ (ω j, ω k)) =
      ((expMeasure 1).prod ν).prod ((expMeasure 1).prod ν) := by
    rw [o2ncMeasure_def]
    exact Measure.infinitePi_map_eval_prod hjk
  rw [hcomp, ← Measure.map_map (measurable_fst.prodMap measurable_fst)
    ((measurable_pi_apply j).prodMk (measurable_pi_apply k)), hpair,
    ← Measure.map_prod_map ((expMeasure 1).prod ν) ((expMeasure 1).prod ν)
      measurable_fst measurable_fst,
    ← Measure.fst, Measure.fst_prod]

/-- Equivalence between integrability of `(o2ncPast k ω, ω k) ↦ f ...` under `o2ncMeasure ν`
and integrability of `Function.uncurry f` under the factorized product measure. -/
theorem integrable_past_prod_exp_noise_iff {𝒵 F : Type*} [MeasurableSpace 𝒵]
    [NormedAddCommGroup F] {ν : Measure 𝒵} [IsProbabilityMeasure ν]
    (k : ℕ) {f : (Fin k → ℝ × 𝒵) → ℝ × 𝒵 → F}
    (hm : AEStronglyMeasurable (Function.uncurry f)
      (((o2ncMeasure ν).map (o2ncPast k)).prod ((expMeasure 1).prod ν))) :
    Integrable (fun ω ↦ f (o2ncPast k ω) (ω k)) (o2ncMeasure ν) ↔
      Integrable (Function.uncurry f)
        (((o2ncMeasure ν).map (o2ncPast k)).prod ((expMeasure 1).prod ν)) := by
  have hmeas : AEMeasurable (fun ω : ℕ → ℝ × 𝒵 ↦ (o2ncPast k ω, ω k)) (o2ncMeasure ν) :=
    ((measurable_o2ncPast k).prodMk (measurable_pi_apply k)).aemeasurable
  have hm' : AEStronglyMeasurable (Function.uncurry f)
      ((o2ncMeasure ν).map (fun ω ↦ (o2ncPast k ω, ω k))) := by
    rwa [o2ncMeasure_map_past_pair ν k]
  simpa [Function.comp_def, o2ncMeasure_map_past_pair ν k] using
    (integrable_map_measure hm' hmeas).symm

/-- Disintegration / Fubini identity splitting the expectation of a function of
`(o2ncPast k ω, ω k)` over the new sample `ω k ~ (expMeasure 1).prod ν` and the causal trajectory
`ω ~ o2ncMeasure ν`. -/
theorem integral_past_prod_exp_noise {𝒵 F : Type*} [MeasurableSpace 𝒵]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ν : Measure 𝒵} [IsProbabilityMeasure ν]
    (k : ℕ) {f : (Fin k → ℝ × 𝒵) → ℝ × 𝒵 → F}
    (hm : AEStronglyMeasurable (Function.uncurry f)
      (((o2ncMeasure ν).map (o2ncPast k)).prod ((expMeasure 1).prod ν)))
    (hf : Integrable (fun ω ↦ f (o2ncPast k ω) (ω k)) (o2ncMeasure ν)) :
    ∫ ω, f (o2ncPast k ω) (ω k) ∂(o2ncMeasure ν) =
      ∫ ω, (∫ p, f (o2ncPast k ω) p ∂((expMeasure 1).prod ν)) ∂(o2ncMeasure ν) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hf_prod : Integrable (Function.uncurry f)
      (((o2ncMeasure ν).map (o2ncPast k)).prod ((expMeasure 1).prod ν)) :=
    (integrable_past_prod_exp_noise_iff k hm).1 hf
  have hmeas_pair : AEMeasurable (fun ω : ℕ → ℝ × 𝒵 ↦ (o2ncPast k ω, ω k)) (o2ncMeasure ν) :=
    ((measurable_o2ncPast k).prodMk (measurable_pi_apply k)).aemeasurable
  have hm_map : AEStronglyMeasurable (Function.uncurry f)
      ((o2ncMeasure ν).map (fun ω ↦ (o2ncPast k ω, ω k))) := by
    rwa [o2ncMeasure_map_past_pair ν k]
  have hm_outer : AEStronglyMeasurable (fun h ↦ ∫ p, f h p ∂((expMeasure 1).prod ν))
      ((o2ncMeasure ν).map (o2ncPast k)) :=
    hm.integral_prod_right'
  calc ∫ ω, f (o2ncPast k ω) (ω k) ∂(o2ncMeasure ν)
      = ∫ q, Function.uncurry f q ∂((o2ncMeasure ν).map (fun ω ↦ (o2ncPast k ω, ω k))) :=
          (integral_map hmeas_pair hm_map).symm
    _ = ∫ q, Function.uncurry f q
          ∂(((o2ncMeasure ν).map (o2ncPast k)).prod ((expMeasure 1).prod ν)) := by
          rw [o2ncMeasure_map_past_pair ν k]
    _ = ∫ h, (∫ p, f h p ∂((expMeasure 1).prod ν)) ∂((o2ncMeasure ν).map (o2ncPast k)) :=
          integral_prod _ hf_prod
    _ = ∫ ω, (∫ p, f (o2ncPast k ω) p ∂((expMeasure 1).prod ν)) ∂(o2ncMeasure ν) :=
          integral_map (measurable_o2ncPast k).aemeasurable hm_outer

/-- Sequential Fubini identity integrating any function of `(o2ncPast k ω, (ω k).1, (ω k).2)`
first over `r_k ~ ν`, then over `α_k ~ expMeasure 1`, and finally over `ω ~ o2ncMeasure ν`. -/
theorem integral_past_alpha_noise {𝒵 F : Type*} [MeasurableSpace 𝒵]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ν : Measure 𝒵} [IsProbabilityMeasure ν]
    (k : ℕ) {f : (Fin k → ℝ × 𝒵) → ℝ → 𝒵 → F}
    (hm : AEStronglyMeasurable (fun p : (Fin k → ℝ × 𝒵) × ℝ × 𝒵 ↦ f p.1 p.2.1 p.2.2)
      (((o2ncMeasure ν).map (o2ncPast k)).prod ((expMeasure 1).prod ν)))
    (hf : Integrable (fun ω ↦ f (o2ncPast k ω) (ω k).1 (ω k).2) (o2ncMeasure ν)) :
    ∫ ω, f (o2ncPast k ω) (ω k).1 (ω k).2 ∂(o2ncMeasure ν) =
      ∫ ω, (∫ α, (∫ r, f (o2ncPast k ω) α r ∂ν) ∂(expMeasure 1)) ∂(o2ncMeasure ν) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let g : (Fin k → ℝ × 𝒵) → ℝ × 𝒵 → F := fun h p ↦ f h p.1 p.2
  have hf_prod : Integrable (Function.uncurry g)
      (((o2ncMeasure ν).map (o2ncPast k)).prod ((expMeasure 1).prod ν)) :=
    (integrable_past_prod_exp_noise_iff k hm).1 hf
  have hmeas_pair : AEMeasurable (fun ω : ℕ → ℝ × 𝒵 ↦ (o2ncPast k ω, ω k)) (o2ncMeasure ν) :=
    ((measurable_o2ncPast k).prodMk (measurable_pi_apply k)).aemeasurable
  have hm_map : AEStronglyMeasurable (Function.uncurry g)
      ((o2ncMeasure ν).map (fun ω ↦ (o2ncPast k ω, ω k))) := by
    rwa [o2ncMeasure_map_past_pair ν k]
  have hm_mid : AEStronglyMeasurable
      (fun p : (Fin k → ℝ × 𝒵) × ℝ ↦ ∫ r, f p.1 p.2 r ∂ν)
      (((o2ncMeasure ν).map (o2ncPast k)).prod (expMeasure 1)) := by
    have hm_assoc : AEStronglyMeasurable
        (fun q : ((Fin k → ℝ × 𝒵) × ℝ) × 𝒵 ↦ f q.1.1 q.1.2 q.2)
        ((((o2ncMeasure ν).map (o2ncPast k)).prod (expMeasure 1)).prod ν) := by
      have hmp : MeasurePreserving
          (MeasurableEquiv.prodAssoc : ((Fin k → ℝ × 𝒵) × ℝ) × 𝒵 ≃ᵐ
            (Fin k → ℝ × 𝒵) × ℝ × 𝒵)
          ((((o2ncMeasure ν).map (o2ncPast k)).prod (expMeasure 1)).prod ν)
          (((o2ncMeasure ν).map (o2ncPast k)).prod ((expMeasure 1).prod ν)) :=
        MeasureTheory.measurePreserving_prodAssoc _ _ _
      exact hm.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
    exact hm_assoc.integral_prod_right'
  have hm_outer : AEStronglyMeasurable
      (fun h : Fin k → ℝ × 𝒵 ↦ ∫ α, (∫ r, f h α r ∂ν) ∂(expMeasure 1))
      ((o2ncMeasure ν).map (o2ncPast k)) :=
    hm_mid.integral_prod_right'
  have hinner_congr :
      ∫ h, (∫ p : ℝ × 𝒵, f h p.1 p.2 ∂((expMeasure 1).prod ν))
          ∂((o2ncMeasure ν).map (o2ncPast k)) =
        ∫ h, (∫ α, (∫ r, f h α r ∂ν) ∂(expMeasure 1))
          ∂((o2ncMeasure ν).map (o2ncPast k)) := by
    refine integral_congr_ae ?_
    filter_upwards [hf_prod.prod_right_ae] with h hh
    exact integral_prod (fun p : ℝ × 𝒵 ↦ f h p.1 p.2) hh
  calc ∫ ω, f (o2ncPast k ω) (ω k).1 (ω k).2 ∂(o2ncMeasure ν)
      = ∫ q, Function.uncurry g q ∂((o2ncMeasure ν).map (fun ω ↦ (o2ncPast k ω, ω k))) :=
          (integral_map hmeas_pair hm_map).symm
    _ = ∫ q, Function.uncurry g q
          ∂(((o2ncMeasure ν).map (o2ncPast k)).prod ((expMeasure 1).prod ν)) := by
          rw [o2ncMeasure_map_past_pair ν k]
    _ = ∫ h, (∫ p : ℝ × 𝒵, f h p.1 p.2 ∂((expMeasure 1).prod ν))
          ∂((o2ncMeasure ν).map (o2ncPast k)) :=
          integral_prod _ hf_prod
    _ = ∫ h, (∫ α, (∫ r, f h α r ∂ν) ∂(expMeasure 1))
          ∂((o2ncMeasure ν).map (o2ncPast k)) := hinner_congr
    _ = ∫ ω, (∫ α, (∫ r, f (o2ncPast k ω) α r ∂ν) ∂(expMeasure 1)) ∂(o2ncMeasure ν) :=
          integral_map (measurable_o2ncPast k).aemeasurable hm_outer

end ProbabilitySpace

/-! ### Discounted-to-Nonconvex Conversion Trajectory (`alg:o2nc`) -/

section Trajectory

/-- Causal prefix execution of Algorithm 1 over the first `k` sample pairs
`h : Fin k → ℝ × 𝒵`, returning `(x_k, (g_0, ..., g_{k-1}))`. -/
def o2ncPrefix {d : ℕ} {𝒵 : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) :
    (k : ℕ) → (Fin k → ℝ × 𝒵) → EuclideanSpace ℝ (Fin d) × (Fin k → EuclideanSpace ℝ (Fin d))
  | 0 => fun _ ↦ (x₀, Fin.elim0)
  | k + 1 => fun h ↦
      let prev := o2ncPrefix x₀ stoGrad β alg k (Fin.init h)
      let z := alg k (fun s : Fin k ↦ (β ^ ((s : ℕ) + 1))⁻¹ • prev.2 s)
      let xNext := prev.1 + (h (Fin.last k)).1 • z
      (xNext, Fin.snoc prev.2 (stoGrad xNext (h (Fin.last k)).2))

/-- Iterate `x_k` of Algorithm 1 along trajectory `ω : ℕ → ℝ × 𝒵` (`o2ncX ... 0 ω = x₀`). -/
def o2ncX {d : ℕ} {𝒵 : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : ℕ → ℝ × 𝒵) : EuclideanSpace ℝ (Fin d) :=
  (o2ncPrefix x₀ stoGrad β alg k (o2ncPast k ω)).1

/-- Increment `z_k` produced by online learner `alg` before round `k` (`z_{k+1}` in 1-based
indexing). -/
def o2ncZ {d : ℕ} {𝒵 : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : ℕ → ℝ × 𝒵) : EuclideanSpace ℝ (Fin d) :=
  alg k (fun s : Fin k ↦ (β ^ ((s : ℕ) + 1))⁻¹ •
    (o2ncPrefix x₀ stoGrad β alg k (o2ncPast k ω)).2 s)

/-- Stochastic gradient `g_k = stoGrad (x_{k+1}) (ω k).2` (`g_{k+1}` in 1-based indexing). -/
def o2ncG {d : ℕ} {𝒵 : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : ℕ → ℝ × 𝒵) : EuclideanSpace ℝ (Fin d) :=
  stoGrad (o2ncX x₀ stoGrad β alg (k + 1) ω) (ω k).2

/-- Exponential moving average (EMA) iterate `x̄_k` maintained by Algorithm 1. -/
def o2ncXBar {d : ℕ} {𝒵 : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) :
    ℕ → (ℕ → ℝ × 𝒵) → EuclideanSpace ℝ (Fin d)
  | 0 => fun _ ↦ x₀
  | k + 1 => fun ω ↦
      ((β - β ^ (k + 1)) / (1 - β ^ (k + 1))) • o2ncXBar x₀ stoGrad β alg k ω +
        ((1 - β) / (1 - β ^ (k + 1))) • o2ncX x₀ stoGrad β alg (k + 1) ω

/-- Initial iterate `o2ncX ... 0 ω = x₀`. -/
@[simp, grind =]
theorem o2ncX_zero {d : ℕ} {𝒵 : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → ℝ × 𝒵) :
    o2ncX x₀ stoGrad β alg 0 ω = x₀ :=
  rfl

/-- Recursive update `x_{k+1} = x_k + α_k • z_k`. -/
theorem o2ncX_succ {d : ℕ} {𝒵 : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : ℕ → ℝ × 𝒵) :
    o2ncX x₀ stoGrad β alg (k + 1) ω =
      o2ncX x₀ stoGrad β alg k ω + (ω k).1 • o2ncZ x₀ stoGrad β alg k ω := by
  simp only [o2ncX, o2ncZ, o2ncPrefix, o2ncPast_succ_init, o2ncPast_succ_last]

/-- Definitional formula for `o2ncG`. -/
theorem o2ncG_eq {d : ℕ} {𝒵 : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : ℕ → ℝ × 𝒵) :
    o2ncG x₀ stoGrad β alg k ω = stoGrad (o2ncX x₀ stoGrad β alg (k + 1) ω) (ω k).2 :=
  rfl

/-- The second component of `o2ncPrefix ... k (o2ncPast k ω)` stores `(g_0, ..., g_{k-1})`. -/
theorem o2ncPrefix_snd_eq_o2ncG {d : ℕ} {𝒵 : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) :
    ∀ (k : ℕ) (ω : ℕ → ℝ × 𝒵) (s : Fin k),
      (o2ncPrefix x₀ stoGrad β alg k (o2ncPast k ω)).2 s =
        o2ncG x₀ stoGrad β alg s.1 ω
  | 0, _, s => Fin.elim0 s
  | k + 1, ω, s => by
      refine Fin.lastCases ?_ ?_ s
      · simp only [o2ncPrefix, o2ncPast_succ_init, o2ncPast_succ_last, Fin.snoc_last,
          Fin.val_last, o2ncG_eq, o2ncX_succ]
        rfl
      · intro j
        simp only [o2ncPrefix, o2ncPast_succ_init, Fin.snoc_castSucc, Fin.val_castSucc]
        exact o2ncPrefix_snd_eq_o2ncG x₀ stoGrad β alg k ω j

/-- Closed-form expression for `o2ncZ k ω` in terms of the discounted stochastic gradients
`s ↦ (β ^ (s + 1))⁻¹ • o2ncG s ω`. -/
theorem o2ncZ_eq {d : ℕ} {𝒵 : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : ℕ → ℝ × 𝒵) :
    o2ncZ x₀ stoGrad β alg k ω =
      alg k (fun s : Fin k ↦ (β ^ ((s : ℕ) + 1))⁻¹ • o2ncG x₀ stoGrad β alg s.1 ω) := by
  simp only [o2ncZ, o2ncPrefix_snd_eq_o2ncG]

/-- Initial EMA iterate `o2ncXBar ... 0 ω = x₀`. -/
@[simp, grind =]
theorem o2ncXBar_zero {d : ℕ} {𝒵 : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → ℝ × 𝒵) :
    o2ncXBar x₀ stoGrad β alg 0 ω = x₀ :=
  rfl

/-- Recursive EMA update formula for `o2ncXBar (k + 1)`. -/
theorem o2ncXBar_succ {d : ℕ} {𝒵 : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : ℕ → ℝ × 𝒵) :
    o2ncXBar x₀ stoGrad β alg (k + 1) ω =
      ((β - β ^ (k + 1)) / (1 - β ^ (k + 1))) • o2ncXBar x₀ stoGrad β alg k ω +
        ((1 - β) / (1 - β ^ (k + 1))) • o2ncX x₀ stoGrad β alg (k + 1) ω :=
  rfl

/-- At `k = 1`, `o2ncXBar ... 1 ω = o2ncX ... 1 ω` for `0 < β < 1`. -/
theorem o2ncXBar_one {d : ℕ} {𝒵 : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → ℝ × 𝒵) :
    o2ncXBar x₀ stoGrad β alg 1 ω = o2ncX x₀ stoGrad β alg 1 ω := by
  have _ := hβ0
  have hne : 1 - β ≠ 0 := sub_ne_zero.2 hβ1.ne'
  rw [o2ncXBar_succ, pow_one, sub_self, zero_div, zero_smul, zero_add, div_self hne, one_smul]

/-- Closed-form exponential moving average representation for `o2ncXBar (k + 1)`. -/
theorem o2ncXBar_succ_eq_sum {d : ℕ} {𝒵 : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) :
    ∀ (k : ℕ) (ω : ℕ → ℝ × 𝒵),
      o2ncXBar x₀ stoGrad β alg (k + 1) ω =
        ((1 - β) / (1 - β ^ (k + 1))) •
          ∑ s ∈ Finset.range (k + 1), β ^ (k - s) • o2ncX x₀ stoGrad β alg (s + 1) ω
  | 0, ω => by
      have hne : 1 - β ≠ 0 := sub_ne_zero.2 hβ1.ne'
      rw [o2ncXBar_one x₀ stoGrad hβ0 hβ1, Finset.sum_range_one, Nat.sub_self, pow_zero,
        one_smul, pow_one, div_self hne, one_smul]
  | k + 1, ω => by
      have ih := o2ncXBar_succ_eq_sum x₀ stoGrad hβ0 hβ1 alg k ω
      have hk1_lt : β ^ (k + 1) < 1 := pow_lt_one₀ hβ0.le hβ1 (Nat.succ_ne_zero k)
      have hk2_lt : β ^ (k + 2) < 1 := pow_lt_one₀ hβ0.le hβ1 (Nat.succ_ne_zero (k + 1))
      have hne1 : 1 - β ^ (k + 1) ≠ 0 := sub_ne_zero.2 hk1_lt.ne'
      have hne2 : 1 - β ^ (k + 2) ≠ 0 := sub_ne_zero.2 hk2_lt.ne'
      have hcoef :
          ((β - β ^ (k + 2)) / (1 - β ^ (k + 2))) * ((1 - β) / (1 - β ^ (k + 1))) =
            ((1 - β) / (1 - β ^ (k + 2))) * β := by
        have hfac : β - β ^ (k + 2) = β * (1 - β ^ (k + 1)) := by
          rw [pow_succ' β (k + 1)]
          ring
        rw [hfac]
        field_simp [hne1, hne2]
      have hsum_step :
          β • ∑ s ∈ Finset.range (k + 1), β ^ (k - s) • o2ncX x₀ stoGrad β alg (s + 1) ω +
              o2ncX x₀ stoGrad β alg (k + 2) ω =
            ∑ s ∈ Finset.range (k + 2),
              β ^ (k + 1 - s) • o2ncX x₀ stoGrad β alg (s + 1) ω := by
        rw [Finset.smul_sum]
        conv_rhs => rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_smul]
        refine congrArg (· + o2ncX x₀ stoGrad β alg (k + 2) ω)
          (Finset.sum_congr rfl fun s hs ↦ ?_)
        have hsk : s ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
        rw [smul_smul, ← pow_succ' β (k - s), show k - s + 1 = k + 1 - s by omega]
      rw [o2ncXBar_succ, ih, smul_smul, show k + 1 + 1 = k + 2 from rfl, hcoef,
        ← smul_smul, ← smul_add, hsum_step]

/-- Telescoping difference `x_k - x_j = ∑ m ∈ [j, k), α_m • z_m` for `j ≤ k`. -/
theorem o2ncX_sub_o2ncX_eq_sum {d : ℕ} {𝒵 : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    {j k : ℕ} (hjk : j ≤ k) (ω : ℕ → ℝ × 𝒵) :
    o2ncX x₀ stoGrad β alg k ω - o2ncX x₀ stoGrad β alg j ω =
      ∑ m ∈ Finset.Ico j k, (ω m).1 • o2ncZ x₀ stoGrad β alg m ω := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hjk ih =>
      rw [Finset.sum_Ico_succ_top hjk, ← ih, o2ncX_succ]
      abel

/-- Joint Borel measurability of `o2ncPrefix k` when `alg` and `stoGrad` are measurable. -/
theorem measurable_o2ncPrefix {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (hsto : Measurable (Function.uncurry stoGrad)) :
    ∀ k : ℕ, Measurable (o2ncPrefix x₀ stoGrad β alg k)
  | 0 => measurable_const
  | k + 1 => by
      have hinit : Measurable (Fin.init : (Fin (k + 1) → ℝ × 𝒵) → Fin k → ℝ × 𝒵) :=
        Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc
      have hprev : Measurable (fun h : Fin (k + 1) → ℝ × 𝒵 ↦
          o2ncPrefix x₀ stoGrad β alg k (Fin.init h)) :=
        (measurable_o2ncPrefix x₀ stoGrad β alg halg hsto k).comp hinit
      have hscaled : Measurable (fun h : Fin (k + 1) → ℝ × 𝒵 ↦
          fun s : Fin k ↦ (β ^ ((s : ℕ) + 1))⁻¹ •
            (o2ncPrefix x₀ stoGrad β alg k (Fin.init h)).2 s) :=
        Measurable.of_eval fun s ↦ (continuous_const_smul _).measurable.comp
          ((measurable_pi_apply s).comp (measurable_snd.comp hprev))
      have hz : Measurable (fun h : Fin (k + 1) → ℝ × 𝒵 ↦
          alg k (fun s : Fin k ↦ (β ^ ((s : ℕ) + 1))⁻¹ •
            (o2ncPrefix x₀ stoGrad β alg k (Fin.init h)).2 s)) :=
        (halg k).comp hscaled
      have hlast : Measurable (fun h : Fin (k + 1) → ℝ × 𝒵 ↦ h (Fin.last k)) :=
        measurable_pi_apply (Fin.last k)
      have hxNext : Measurable (fun h : Fin (k + 1) → ℝ × 𝒵 ↦
          (o2ncPrefix x₀ stoGrad β alg k (Fin.init h)).1 +
            (h (Fin.last k)).1 • alg k (fun s : Fin k ↦ (β ^ ((s : ℕ) + 1))⁻¹ •
              (o2ncPrefix x₀ stoGrad β alg k (Fin.init h)).2 s)) :=
        (measurable_fst.comp hprev).add ((measurable_fst.comp hlast).smul hz)
      have hsg : Measurable (fun h : Fin (k + 1) → ℝ × 𝒵 ↦
          stoGrad ((o2ncPrefix x₀ stoGrad β alg k (Fin.init h)).1 +
            (h (Fin.last k)).1 • alg k (fun s : Fin k ↦ (β ^ ((s : ℕ) + 1))⁻¹ •
              (o2ncPrefix x₀ stoGrad β alg k (Fin.init h)).2 s)) (h (Fin.last k)).2) :=
        hsto.comp (hxNext.prodMk (measurable_snd.comp hlast))
      have hvec : Measurable (fun h : Fin (k + 1) → ℝ × 𝒵 ↦
          Fin.snoc (α := fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin d))
            (o2ncPrefix x₀ stoGrad β alg k (Fin.init h)).2
            (stoGrad ((o2ncPrefix x₀ stoGrad β alg k (Fin.init h)).1 +
              (h (Fin.last k)).1 • alg k (fun s : Fin k ↦ (β ^ ((s : ℕ) + 1))⁻¹ •
                (o2ncPrefix x₀ stoGrad β alg k (Fin.init h)).2 s))
              (h (Fin.last k)).2)) := by
        refine Measurable.of_eval fun s ↦ ?_
        refine Fin.lastCases ?_ ?_ s
        · simpa [Function.comp_def] using hsg
        · intro j
          simpa [Function.comp_def] using (measurable_pi_apply j).comp (measurable_snd.comp hprev)
      exact hxNext.prodMk hvec

/-- Measurability of `o2ncX k`. -/
theorem measurable_o2ncX {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (hsto : Measurable (Function.uncurry stoGrad)) (k : ℕ) :
    Measurable (o2ncX x₀ stoGrad β alg k) :=
  measurable_fst.comp ((measurable_o2ncPrefix x₀ stoGrad β alg halg hsto k).comp
    (measurable_o2ncPast k))

/-- Measurability of `o2ncZ k`. -/
theorem measurable_o2ncZ {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (hsto : Measurable (Function.uncurry stoGrad)) (k : ℕ) :
    Measurable (o2ncZ x₀ stoGrad β alg k) := by
  have hsnd : Measurable (fun ω : ℕ → ℝ × 𝒵 ↦
      (o2ncPrefix x₀ stoGrad β alg k (o2ncPast k ω)).2) :=
    measurable_snd.comp ((measurable_o2ncPrefix x₀ stoGrad β alg halg hsto k).comp
      (measurable_o2ncPast k))
  have hscaled : Measurable (fun ω : ℕ → ℝ × 𝒵 ↦
      fun s : Fin k ↦ (β ^ ((s : ℕ) + 1))⁻¹ •
        (o2ncPrefix x₀ stoGrad β alg k (o2ncPast k ω)).2 s) :=
    Measurable.of_eval fun s ↦
      (continuous_const_smul _).measurable.comp ((measurable_pi_apply s).comp hsnd)
  exact (halg k).comp hscaled

/-- Measurability of `o2ncG k`. -/
theorem measurable_o2ncG {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (hsto : Measurable (Function.uncurry stoGrad)) (k : ℕ) :
    Measurable (o2ncG x₀ stoGrad β alg k) :=
  hsto.comp ((measurable_o2ncX x₀ stoGrad β alg halg hsto (k + 1)).prodMk
    (measurable_snd.comp (measurable_pi_apply k)))

/-- Measurability of `o2ncXBar k`. -/
theorem measurable_o2ncXBar {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (hsto : Measurable (Function.uncurry stoGrad)) :
    ∀ k : ℕ, Measurable (o2ncXBar x₀ stoGrad β alg k)
  | 0 => measurable_const
  | k + 1 =>
      ((continuous_const_smul _).measurable.comp
          (measurable_o2ncXBar x₀ stoGrad β alg halg hsto k)).add
        ((continuous_const_smul _).measurable.comp
          (measurable_o2ncX x₀ stoGrad β alg halg hsto (k + 1)))

/-- Causal past expression for `o2ncZ k ω` as a function of `o2ncPast k ω`. -/
def o2ncZPast {d : ℕ} {𝒵 : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (h : Fin k → ℝ × 𝒵) : EuclideanSpace ℝ (Fin d) :=
  alg k (fun s : Fin k ↦ (β ^ ((s : ℕ) + 1))⁻¹ •
    (o2ncPrefix x₀ stoGrad β alg k h).2 s)

/-- `o2ncZPast k` is measurable. -/
theorem measurable_o2ncZPast {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (hsto : Measurable (Function.uncurry stoGrad)) (k : ℕ) :
    Measurable (o2ncZPast x₀ stoGrad β alg k) := by
  have hsnd : Measurable (fun h : Fin k → ℝ × 𝒵 ↦ (o2ncPrefix x₀ stoGrad β alg k h).2) :=
    measurable_snd.comp (measurable_o2ncPrefix x₀ stoGrad β alg halg hsto k)
  exact (halg k).comp (Measurable.of_eval fun s ↦
    (continuous_const_smul _).measurable.comp ((measurable_pi_apply s).comp hsnd))

/-- Causal factorization of `o2ncZ k ω` through `o2ncPast k ω`. -/
theorem o2ncZ_eq_factor {d : ℕ} {𝒵 : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : ℕ → ℝ × 𝒵) :
    o2ncZ x₀ stoGrad β alg k ω = o2ncZPast x₀ stoGrad β alg k (o2ncPast k ω) :=
  rfl

/-- Causal factorization of `o2ncX (k + 1) ω` through `(o2ncPast k ω, (ω k).1)`. -/
theorem o2ncX_succ_eq_factor {d : ℕ} {𝒵 : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : ℕ → ℝ × 𝒵) :
    o2ncX x₀ stoGrad β alg (k + 1) ω =
      (o2ncPrefix x₀ stoGrad β alg k (o2ncPast k ω)).1 +
        (ω k).1 • o2ncZPast x₀ stoGrad β alg k (o2ncPast k ω) :=
  o2ncX_succ x₀ stoGrad β alg k ω

/-- Causal factorization of `o2ncG s ω` (`s < k`) through `o2ncPast k ω`. -/
theorem o2ncG_eq_factor {d : ℕ} {𝒵 : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    {s k : ℕ} (hs : s < k) (ω : ℕ → ℝ × 𝒵) :
    o2ncG x₀ stoGrad β alg s ω =
      (o2ncPrefix x₀ stoGrad β alg k (o2ncPast k ω)).2 ⟨s, hs⟩ :=
  (o2ncPrefix_snd_eq_o2ncG x₀ stoGrad β alg k ω ⟨s, hs⟩).symm

/-- Causal factorization of `o2ncX m ω` (`m ≤ k`) through `o2ncPast k ω`. -/
theorem o2ncX_le_eq_factor {d : ℕ} {𝒵 : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    {m k : ℕ} (hm : m ≤ k) (ω : ℕ → ℝ × 𝒵) :
    o2ncX x₀ stoGrad β alg m ω =
      (o2ncPrefix x₀ stoGrad β alg m
        (fun j : Fin m ↦ o2ncPast k ω ⟨j.1, lt_of_lt_of_le j.2 hm⟩)).1 := by
  rfl

end Trajectory

/-! ### Empirical EMA Law `y_t` (`emaWeight`, `emaPointMeasure`) -/

section EMALaw

/-- Normalized EMA weight `((1 - β) / (1 - β ^ n)) * β ^ (n - 1 - s)` at index `s < n`. -/
def emaWeight (β : ℝ) (n s : ℕ) : ℝ :=
  ((1 - β) / (1 - β ^ n)) * β ^ (n - 1 - s)

/-- Definitional formula for `emaWeight`. -/
theorem emaWeight_def (β : ℝ) (n s : ℕ) :
    emaWeight β n s = ((1 - β) / (1 - β ^ n)) * β ^ (n - 1 - s) :=
  rfl

/-- Discrete empirical EMA law `y_n` assigning mass `emaWeight β n s` to `xs (s + 1)` for
`s ∈ Finset.range n`. -/
def emaPointMeasure {E : Type*} [MeasurableSpace E] (β : ℝ) (xs : ℕ → E) (n : ℕ) : Measure E :=
  ∑ s ∈ Finset.range n, ENNReal.ofReal (emaWeight β n s) • Measure.dirac (xs (s + 1))

/-- Definitional formula for `emaPointMeasure`. -/
theorem emaPointMeasure_def {E : Type*} [MeasurableSpace E] (β : ℝ) (xs : ℕ → E) (n : ℕ) :
    emaPointMeasure β xs n =
      ∑ s ∈ Finset.range n, ENNReal.ofReal (emaWeight β n s) • Measure.dirac (xs (s + 1)) :=
  rfl

/-- Nonnegativity of `emaWeight β n s` for `0 < β < 1` and `0 < n`. -/
theorem emaWeight_nonneg {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {n : ℕ} (hn : 0 < n) (s : ℕ) :
    0 ≤ emaWeight β n s := by
  have h1 : 0 < 1 - β := sub_pos.2 hβ1
  have h2 : 0 < 1 - β ^ n := sub_pos.2 (pow_lt_one₀ hβ0.le hβ1 hn.ne')
  rw [emaWeight_def]
  positivity

/-- The EMA weights over `Finset.range n` sum to `1` for `0 < β < 1` and `0 < n`. -/
theorem sum_emaWeight_eq_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {n : ℕ} (hn : 0 < n) :
    ∑ s ∈ Finset.range n, emaWeight β n s = 1 := by
  have hne1 : 1 - β ≠ 0 := sub_ne_zero.2 hβ1.ne'
  have hne1' : β - 1 ≠ 0 := sub_ne_zero.2 hβ1.ne
  have hne_n : 1 - β ^ n ≠ 0 := sub_ne_zero.2 (pow_lt_one₀ hβ0.le hβ1 hn.ne').ne'
  have hsum : ∑ s ∈ Finset.range n, β ^ (n - 1 - s) = (1 - β ^ n) / (1 - β) := by
    have hrev :
        ∑ s ∈ Finset.range n, β ^ (n - 1 - s) = ∑ j ∈ Finset.range n, β ^ j := by
      simpa using Finset.sum_range_reflect (fun j ↦ β ^ j) n
    rw [hrev, geom_sum_eq hβ1.ne]
    field_simp [hne1, hne1']
    ring
  simp_rw [emaWeight_def]
  rw [← Finset.mul_sum, hsum]
  field_simp [hne1, hne_n]

private lemma measure_finset_sum_apply {E : Type*} [MeasurableSpace E] (I : Finset ℕ)
    (μ : ℕ → Measure E) (A : Set E) :
    (∑ s ∈ I, μ s) A = ∑ s ∈ I, μ s A := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma integrable_finset_sum_measure_aux {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] (I : Finset ℕ) (μ : ℕ → Measure E) (f : E → F)
    (hf : ∀ s ∈ I, Integrable f (μ s)) :
    Integrable f (∑ s ∈ I, μ s) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a I ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a I)).add_measure
        (ih fun s hs ↦ hf s (Finset.mem_insert_of_mem hs))

private lemma integral_finset_sum_measure_aux {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (I : Finset ℕ) (μ : ℕ → Measure E) (f : E → F)
    (hf : ∀ s ∈ I, Integrable f (μ s)) :
    ∫ y, f y ∂(∑ s ∈ I, μ s) = ∑ s ∈ I, ∫ y, f y ∂(μ s) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
      have h1 := hf a (Finset.mem_insert_self a I)
      have h2 := integrable_finset_sum_measure_aux I μ f
        (fun s hs ↦ hf s (Finset.mem_insert_of_mem hs))
      rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure h1 h2,
        ih fun s hs ↦ hf s (Finset.mem_insert_of_mem hs)]

/-- `emaPointMeasure β xs n` is a probability measure whenever `0 < β < 1` and `0 < n`. -/
theorem isProbabilityMeasure_emaPointMeasure {E : Type*} [MeasurableSpace E] {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (xs : ℕ → E) {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (emaPointMeasure β xs n) := by
  refine ⟨?_⟩
  rw [emaPointMeasure_def, measure_finset_sum_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ emaWeight_nonneg hβ0 hβ1 hn s),
    sum_emaWeight_eq_one hβ0 hβ1 hn, ENNReal.ofReal_one]

/-- Every function into a normed additive group is integrable against `emaPointMeasure β xs n`. -/
theorem integrable_emaPointMeasure {E F : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [NormedAddCommGroup F] (β : ℝ) (xs : ℕ → E) (n : ℕ) (f : E → F) :
    Integrable f (emaPointMeasure β xs n) := by
  rw [emaPointMeasure_def]
  refine integrable_finset_sum_measure_aux _ _ f fun s _ ↦ ?_
  exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_lt_top.ne

/-- Integration formula against `emaPointMeasure β xs n`: weighted finite sum over `range n`. -/
theorem integral_emaPointMeasure {E F : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (xs : ℕ → E) {n : ℕ} (hn : 0 < n) (f : E → F) :
    ∫ y, f y ∂(emaPointMeasure β xs n) =
      ∑ s ∈ Finset.range n, emaWeight β n s • f (xs (s + 1)) := by
  rw [emaPointMeasure_def, integral_finset_sum_measure_aux]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
      (emaWeight_nonneg hβ0 hβ1 hn s)]
  · intro s _
    exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_lt_top.ne

/-- The mean of the empirical EMA law along `o2ncX` equals `o2ncXBar`. -/
theorem integral_id_emaPointMeasure_o2nc {d : ℕ} {𝒵 : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : ℕ → ℝ × 𝒵) :
    ∫ y, y ∂(emaPointMeasure β (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1)) =
      o2ncXBar x₀ stoGrad β alg (k + 1) ω := by
  rw [integral_emaPointMeasure hβ0 hβ1 _ (Nat.succ_pos k) (fun y ↦ y),
    o2ncXBar_succ_eq_sum x₀ stoGrad hβ0 hβ1 alg k ω, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [emaWeight_def, smul_smul]
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]

/-- The empirical EMA law `y_{k+1}` belongs to `admissibleMeasures F (x̄_{k+1})`. -/
theorem emaPointMeasure_mem_admissibleMeasures {d : ℕ} {𝒵 : Type*}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : ℕ → ℝ × 𝒵) :
    emaPointMeasure β (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1) ∈
      admissibleMeasures F (o2ncXBar x₀ stoGrad β alg (k + 1) ω) :=
  ⟨isProbabilityMeasure_emaPointMeasure hβ0 hβ1 _ (Nat.succ_pos k),
    integrable_emaPointMeasure β _ (k + 1) _,
    integrable_emaPointMeasure β _ (k + 1) _,
    integral_id_emaPointMeasure_o2nc x₀ stoGrad hβ0 hβ1 alg k ω⟩

/-- Upper bound on the `(λ, ε)`-stationarity norm `regStationNorm lam F (x̄_{k+1})` in terms of
the EMA gradient norm and EMA variance. -/
theorem regStationNorm_o2ncXBar_le {d : ℕ} {𝒵 : Type*} {lam β : ℝ} (hlam : 0 ≤ lam)
    (hβ0 : 0 < β) (hβ1 : β < 1) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : ℕ → ℝ × 𝒵) :
    regStationNorm lam F (o2ncXBar x₀ stoGrad β alg (k + 1) ω) ≤
      ‖∫ y, gradient F y ∂(emaPointMeasure β
        (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1))‖ +
        lam * ∫ y, ‖y - o2ncXBar x₀ stoGrad β alg (k + 1) ω‖ ^ 2
          ∂(emaPointMeasure β (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1)) :=
  regStationNorm_le_of_mem hlam
    (emaPointMeasure_mem_admissibleMeasures F x₀ stoGrad hβ0 hβ1 alg k ω)

end EMALaw

end Papers.arxiv_2405_18199

end
