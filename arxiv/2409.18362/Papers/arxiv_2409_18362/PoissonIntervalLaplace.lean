module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinlong Du, Harsha Honnappa, "Renewal
   Processes Represented as Doubly Stochastic Poisson Processes", arXiv:2409.18362,
   https://arxiv.org/abs/2409.18362v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.ArrivalTimeChange
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2409_18362.CompetingClocks
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative

import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.Renewal.ArrivalMeasure

/-!
# Infinite-Product Head-Tail Splitting and Homogeneous Poisson Interval Laplace Functional

This module establishes the foundational product-measure and Poisson-process identities used in
Section 4.2 of Xinlong Du and Harsha Honnappa, *Renewal Processes Represented as Doubly Stochastic
Poisson Processes* (`arXiv:2409.18362v1`):

* `infinitePi_map_head_tail`: pushing an i.i.d. product measure `Measure.infinitePi (fun _ ↦ μ)`
  forward under `(x 0, fun m ↦ x (m + 1))` yields `μ.prod (Measure.infinitePi (fun _ ↦ μ))`.
* `poisson_Iio_laplace`: the Laplace functional of a homogeneous rate-`lam` Poisson process
  (`TauCeti.Probability.renewalArrivalMeasure` with i.i.d. `Exp(lam)` inter-arrival times)
  evaluated on `(Set.Iio u).indicator q` equals
  `ENNReal.expNeg (ENNReal.ofReal lam * ∫⁻ s in Set.Iio u, (1 - ENNReal.expNeg (q s)) ∂nnvolume)`.

## Main declarations

* `Papers.arxiv_2409_18362.infinitePi_map_head_tail`
* `Papers.arxiv_2409_18362.poisson_Iio_laplace`

## Source correspondence

* Section 4.2 of `main.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_18362

section PoissonIntervalLaplace

/-- Splitting an i.i.d. sequence on `ℕ` into its head `x 0` and shifted tail `fun m ↦ x (m + 1)`
pushes `Measure.infinitePi (fun _ ↦ μ)` forward to `μ.prod (Measure.infinitePi (fun _ ↦ μ))`. -/
theorem infinitePi_map_head_tail {β : Type*} [MeasurableSpace β] (μ : Measure β)
    [IsProbabilityMeasure μ] :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun x : ℕ → β ↦ (x 0, fun m ↦ x (m + 1))) =
      μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  have h := TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ μ)
    (e := fun _ : Unit ↦ (0 : ℕ)) (g := Nat.succ) Nat.succ_injective
    (Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rcases hx₁ with ⟨_, rfl⟩
      rcases hx₂ with ⟨m, hm⟩
      exact Nat.succ_ne_zero m hm)
  let φ : (Unit → β) × (ℕ → β) → β × (ℕ → β) := fun p ↦ (p.1 (), p.2)
  have hφ : Measurable φ := (measurable_pi_apply ()).comp measurable_fst |>.prodMk measurable_snd
  have hcongr := congrArg (fun m : Measure ((Unit → β) × (ℕ → β)) ↦ m.map φ) h
  have hlhs : ((Measure.infinitePi fun _ : ℕ ↦ μ).map
      (fun x : ℕ → β ↦ (fun _ : Unit ↦ x 0, fun m ↦ x (m + 1)))).map φ =
      (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun x : ℕ → β ↦ (x 0, fun m ↦ x (m + 1))) := by
    rw [Measure.map_map hφ ((Measurable.of_eval fun _ ↦ measurable_pi_apply 0).prodMk
      (Measurable.of_eval fun m ↦ measurable_pi_apply (m + 1)))]
    rfl
  have hrhs : (((Measure.infinitePi fun _ : ℕ ↦ μ).map fun x (_ : Unit) ↦ x 0).prod
      (Measure.infinitePi fun _ : ℕ ↦ μ)).map φ =
      μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ) := by
    have h2 : ((Measure.infinitePi fun _ : ℕ ↦ μ).map fun x (_ : Unit) ↦ x 0).map
        (fun f : Unit → β ↦ f ()) = μ :=
      (Measure.map_map (measurable_pi_apply ())
        (Measurable.of_eval fun _ ↦ measurable_pi_apply 0)).trans
        (Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) 0)
    have hprod := Measure.map_prod_map
      ((Measure.infinitePi fun _ : ℕ ↦ μ).map fun x (_ : Unit) ↦ x 0)
      (Measure.infinitePi fun _ : ℕ ↦ μ) (measurable_pi_apply ()) measurable_id
    have hφ_eq : Prod.map (fun f : Unit → β ↦ f ()) (id : (ℕ → β) → (ℕ → β)) = φ := rfl
    rw [hφ_eq, h2, Measure.map_id] at hprod
    exact hprod.symm
  rw [hlhs, hrhs] at hcongr
  exact hcongr

private lemma map_nnrealExpMeasure_coe (r : ℝ) :
    (TauCeti.Probability.nnrealExpMeasure r).map NNReal.toReal = expMeasure r := by
  rw [TauCeti.Probability.nnrealExpMeasure_def, Measure.map_map (by fun_prop)
    measurable_real_toNNReal]
  have hae : (fun x : ℝ ↦ ((Real.toNNReal x : ℝ≥0) : ℝ)) =ᵐ[expMeasure r] id := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx
    exact Real.coe_toNNReal x hx.le
  have hcomp : NNReal.toReal ∘ Real.toNNReal = fun x : ℝ ↦ ((Real.toNNReal x : ℝ≥0) : ℝ) := rfl
  rw [hcomp, Measure.map_congr hae, Measure.map_id]

/-- Laplace functional of a homogeneous rate-`lam` Poisson arrival process on `[0, u)`: for any
measurable `q : ℝ≥0 → ℝ≥0∞` and `u : ℝ≥0`, integrating `ENNReal.expNeg (∑' m, (Iio u).indicator q
(S_{m+1}))` over i.i.d. `Exp(lam)` inter-arrival times equals
`ENNReal.expNeg (ENNReal.ofReal lam * ∫⁻ s in Set.Iio u, (1 - ENNReal.expNeg (q s)) ∂nnvolume)`. -/
theorem poisson_Iio_laplace {lam : ℝ} (hlam : 0 < lam) {q : ℝ≥0 → ℝ≥0∞}
    (hq : Measurable q) (u : ℝ≥0) :
    ∫⁻ e : ℕ → ℝ≥0,
      ENNReal.expNeg (∑' m : ℕ, (Set.Iio u).indicator q
        (TauCeti.Probability.arrival (fun j (w : ℕ → ℝ≥0) ↦ w j) (m + 1) e))
      ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure lam) =
    ENNReal.expNeg (ENNReal.ofReal lam *
      ∫⁻ s in Set.Iio u, (1 - (ENNReal.expNeg (q s) : ℝ≥0∞)) ∂TauCeti.nnvolume) := by
  let μ := TauCeti.Probability.nnrealExpMeasure lam
  let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hlam
  let P_E := Measure.infinitePi fun _ : ℕ ↦ μ
  let E : ℕ → (ℕ → ℝ≥0) → ℝ≥0 := fun j e ↦ e j
  have hE_meas : ∀ j, Measurable (E j) := fun j ↦ measurable_pi_apply j
  have hE_law : ∀ j, HasLaw (fun e ↦ (E j e : ℝ)) (expMeasure lam) P_E := fun j ↦ by
    have h1 : HasLaw (E j) μ P_E := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) j).hasLaw
    have h2 := (hasLaw_map (P := μ) (X := NNReal.toReal) (by fun_prop)).fun_comp h1
    rwa [map_nnrealExpMeasure_coe lam] at h2
  have hE_indep : iIndepFun E P_E := TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hPois := TauCeti.Probability.isPoissonRandomMeasure_renewalArrivalMeasure
    hlam hE_meas hE_indep hE_law
  have hlap := hPois.laplaceFunctional_eq_expNeg (f := (Set.Iio u).indicator q)
    (hq.indicator measurableSet_Iio)
  rw [Measure.laplaceFunctional_def] at hlap
  have hlhs_congr :
      (∫⁻ e : ℕ → ℝ≥0, ENNReal.expNeg (∑' m : ℕ, (Set.Iio u).indicator q
        (TauCeti.Probability.arrival E (m + 1) e)) ∂P_E) =
      ∫⁻ e : ℕ → ℝ≥0, ENNReal.expNeg (∫⁻ x : ℝ≥0, (Set.Iio u).indicator q x
        ∂TauCeti.Probability.renewalArrivalMeasure E e) ∂P_E := by
    refine lintegral_congr fun e ↦ ?_
    rw [TauCeti.Probability.lintegral_renewalArrivalMeasure]
  rw [hlhs_congr, hlap]
  congr 1
  rw [lintegral_smul_measure, smul_eq_mul]
  congr 1
  have hind : (fun x : ℝ≥0 ↦ 1 - (ENNReal.expNeg ((Set.Iio u).indicator q x) : ℝ≥0∞)) =
      (Set.Iio u).indicator (fun x : ℝ≥0 ↦ 1 - (ENNReal.expNeg (q x) : ℝ≥0∞)) := by
    ext x; by_cases hx : x ∈ Set.Iio u <;> simp [hx]
  rw [hind, lintegral_indicator measurableSet_Iio]

end PoissonIntervalLaplace

end Papers.arxiv_2409_18362

end

end
