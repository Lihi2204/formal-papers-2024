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

public import Papers.arxiv_2409_18362.KingmanTransform
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Failure-Cycle Random Sums and Canonical Inter-Arrival Law (Section 4.1)

This module formalizes the geometric compound-sum calculation in Section 4.1 of
Xinlong Du and Harsha Honnappa, *Renewal Processes Represented as Doubly Stochastic Poisson
Processes* (`arXiv:2409.18362v1`):

* For `N ~ Geom(lam / (lam + k))`, `X_i ~ Exp(lam + k)`, and `Y_i ~ G` all mutually independent,
  the inter-arrival waiting time `T = X_0 + ∑ i ∈ Finset.range N, (X_{i+1} + Y_i)` has
  Laplace–Stieltjes transform `kingmanLST lam k G θ` on `[0, ∞)` (and on `[-h₀, ∞)` when `G` has
  an exponential moment) and expected value `(1 + k * ∫ z, z dG) / lam`.
* `randomFailureLaw lam k G` defines the resulting canonical probability measure on `ℝ≥0` and
  proves that it reduces to `TauCeti.Probability.nnrealExpMeasure lam` when `G = Measure.dirac 0`.

## Main declarations

* `Papers.arxiv_2409_18362.randomFailureSum`, `randomFailureSum_def`,
  `randomFailureSum_const_zero`, `measurable_randomFailureSum`, `laplace_randomFailureSum`,
  `integrable_exp_neg_mul_randomFailureSum`, `laplace_randomFailureSum_of_integrable_exp`,
  `integrable_randomFailureSum`, `integral_randomFailureSum`, `exists_randomFailureSum_model`.
* `Papers.arxiv_2409_18362.randomFailureLaw`, `randomFailureLaw_def`,
  `isProbabilityMeasure_randomFailureLaw`, `integral_exp_randomFailureLaw`,
  `integral_coe_randomFailureLaw`, `integral_coe_randomFailureLaw_pos`,
  `randomFailureLaw_dirac_zero`.

## Source correspondence

* Section 4.1 of `main.tex`:
  `randomFailureSum`, `laplace_randomFailureSum`, `integrable_randomFailureSum`,
  `integral_randomFailureSum`, `exists_randomFailureSum_model`, `randomFailureLaw`.
* Section 2 of `main.tex`:
  `laplace_randomFailureSum_of_integrable_exp`.
* Section 5 of `main.tex`: `randomFailureLaw_dirac_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_18362

/-! ### Failure-cycle random sum and Section 4.1 transform -/

section RandomFailureSum

/-- The random failure-cycle sum `X 0 + ∑ i ∈ Finset.range N, (X (i + 1) + Y i)` representing the
inter-arrival waiting time in the alternating DSPP representation. -/
def randomFailureSum {Ω : Type*} (X Y : ℕ → Ω → ℝ≥0) (N : Ω → ℕ) (ω : Ω) : ℝ≥0 :=
  X 0 ω + ∑ i ∈ Finset.range (N ω), (X (i + 1) ω + Y i ω)

/-- Defining formula for `randomFailureSum`. -/
theorem randomFailureSum_def {Ω : Type*} (X Y : ℕ → Ω → ℝ≥0) (N : Ω → ℕ) (ω : Ω) :
    randomFailureSum X Y N ω =
      X 0 ω + ∑ i ∈ Finset.range (N ω), (X (i + 1) ω + Y i ω) := by rfl

/-- When the failure count is identically zero, `randomFailureSum` reduces to `X 0`. -/
@[simp, grind =]
theorem randomFailureSum_const_zero {Ω : Type*} (X Y : ℕ → Ω → ℝ≥0) (ω : Ω) :
    randomFailureSum X Y (fun _ ↦ 0) ω = X 0 ω := by
  simp [randomFailureSum_def]

/-- Measurability of `randomFailureSum` when all `X n`, `Y n`, and `N` are measurable. -/
@[fun_prop]
theorem measurable_randomFailureSum {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℕ → Ω → ℝ≥0} {N : Ω → ℕ}
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n)) (hN : Measurable N) :
    Measurable (randomFailureSum X Y N) := by
  have hpair : Measurable fun z : ℕ × Ω ↦ ∑ i ∈ Finset.range z.1, (X (i + 1) z.2 + Y i z.2) :=
    measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun i _ ↦ (hX (i + 1)).add (hY i)
  have heq : randomFailureSum X Y N =
      fun ω ↦ X 0 ω + (fun z : ℕ × Ω ↦ ∑ i ∈ Finset.range z.1, (X (i + 1) z.2 + Y i z.2))
        (N ω, ω) := by
    ext ω
    rfl
  rw [heq]
  exact (hX 0).fun_add (hpair.comp (hN.prodMk measurable_id))

private lemma map_nnrealExpMeasure_coe (r : ℝ) :
    (TauCeti.Probability.nnrealExpMeasure r).map NNReal.toReal = expMeasure r := by
  rw [TauCeti.Probability.nnrealExpMeasure_def, Measure.map_map (by fun_prop)
    measurable_real_toNNReal]
  have hae : (fun x : ℝ ↦ ((Real.toNNReal x : ℝ≥0) : ℝ)) =ᵐ[expMeasure r] id := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx
    exact Real.coe_toNNReal x hx.le
  have hcomp : NNReal.toReal ∘ Real.toNNReal = fun x : ℝ ↦ ((Real.toNNReal x : ℝ≥0) : ℝ) := rfl
  rw [hcomp, Measure.map_congr hae, Measure.map_id]

private lemma nnrealExpMeasure_laplace {r θ : ℝ} (hr : 0 < r) (hθ : -r < θ) :
    Integrable (fun x : ℝ≥0 ↦ Real.exp (-θ * (x : ℝ))) (TauCeti.Probability.nnrealExpMeasure r) ∧
      ∫ x : ℝ≥0, Real.exp (-θ * (x : ℝ)) ∂(TauCeti.Probability.nnrealExpMeasure r) =
        r / (r + θ) := by
  have hlt : -θ < r := by linarith
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (-θ * x)) (expMeasure r) :=
    (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hr).mpr hlt
  have hae : (fun x : ℝ ↦ Real.exp (-θ * ((Real.toNNReal x : ℝ≥0) : ℝ))) =ᵐ[expMeasure r]
      fun x : ℝ ↦ Real.exp (-θ * x) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx
    rw [Real.coe_toNNReal x hx.le]
  have hint_map : Integrable (fun x : ℝ ↦ Real.exp (-θ * ((Real.toNNReal x : ℝ≥0) : ℝ)))
      (expMeasure r) := hint_exp.congr hae.symm
  have hint_nn : Integrable (fun x : ℝ≥0 ↦ Real.exp (-θ * (x : ℝ)))
      (TauCeti.Probability.nnrealExpMeasure r) := by
    rw [TauCeti.Probability.nnrealExpMeasure_def,
      integrable_map_measure (by fun_prop) measurable_real_toNNReal.aemeasurable]
    exact hint_map
  refine ⟨hint_nn, ?_⟩
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    integral_map measurable_real_toNNReal.aemeasurable (by fun_prop),
    integral_congr_ae hae]
  have hmgf := TauCeti.Probability.mgf_id_expMeasure hr hlt
  simp only [mgf, id_eq] at hmgf
  rw [hmgf]
  ring

private lemma nnrealExpMeasure_mean {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) (TauCeti.Probability.nnrealExpMeasure r) ∧
      ∫ x : ℝ≥0, (x : ℝ) ∂(TauCeti.Probability.nnrealExpMeasure r) = r⁻¹ := by
  have hint_exp : Integrable (fun x : ℝ ↦ x) (expMeasure r) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure hr 1
  have hae : (fun x : ℝ ↦ ((Real.toNNReal x : ℝ≥0) : ℝ)) =ᵐ[expMeasure r] fun x : ℝ ↦ x := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx
    exact Real.coe_toNNReal x hx.le
  have hint_nn : Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) (TauCeti.Probability.nnrealExpMeasure r) := by
    rw [TauCeti.Probability.nnrealExpMeasure_def,
      integrable_map_measure (by fun_prop) measurable_real_toNNReal.aemeasurable]
    exact hint_exp.congr hae.symm
  refine ⟨hint_nn, ?_⟩
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    integral_map measurable_real_toNNReal.aemeasurable (by fun_prop),
    integral_congr_ae hae]
  exact TauCeti.Probability.integral_id_expMeasure hr

private lemma hasLaw_nnrealExpMeasure_of_coe {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ} {X : Ω → ℝ≥0} (hX : HasLaw (fun ω ↦ (X ω : ℝ)) (expMeasure r) P) :
    HasLaw X (TauCeti.Probability.nnrealExpMeasure r) P := by
  have hX_aem : AEMeasurable X P := by
    have h := measurable_real_toNNReal.comp_aemeasurable hX.aemeasurable
    simpa only [Function.comp_def, Real.toNNReal_coe] using h
  refine ⟨hX_aem, ?_⟩
  have hcomp : X = Real.toNNReal ∘ (fun ω ↦ (X ω : ℝ)) := by
    ext ω
    simp
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_real_toNNReal.aemeasurable
      hX.aemeasurable, hX.map_eq, TauCeti.Probability.nnrealExpMeasure_def]

private abbrev failureProb {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k) : unitInterval :=
  ⟨lam / (lam + k), div_nonneg hlam.le (add_pos hlam hk).le,
    div_le_one_of_le₀ (le_add_of_nonneg_right hk.le) (add_pos hlam hk).le⟩

private abbrev failureExpSeq (lam k : ℝ) : Measure (ℕ → ℝ≥0) :=
  Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure (lam + k)

private abbrev failureBaseMeasure {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k) (G : Measure ℝ≥0) :
    Measure (ℕ × ((ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0))) :=
  (geometricMeasure (failureProb hlam hk)).prod
    (((TauCeti.Probability.nnrealExpMeasure (lam + k)).prod (failureExpSeq lam k)).prod
      (Measure.infinitePi fun _ : ℕ ↦ G))

private def failureSumCanonicalMap :
    ℕ × ((ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0)) → ℝ≥0 :=
  fun z ↦ z.2.1.1 + ∑ i ∈ Finset.range z.1, (z.2.1.2 i + z.2.2 i)

private lemma measurable_failureSumCanonicalMap : Measurable failureSumCanonicalMap := by
  refine (measurable_fst.comp (measurable_fst.comp measurable_snd)).add ?_
  refine measurable_from_prod_countable_right fun n ↦ ?_
  exact Finset.measurable_sum (Finset.range n) fun i _ ↦
    ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).add
      ((measurable_pi_apply i).comp measurable_snd)

private lemma isProb_nnrealExp {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k) :
    IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure (lam + k)) :=
  TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure (add_pos hlam hk)

private lemma hasLaw_failureSumCanonical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G] {X Y : ℕ → Ω → ℝ≥0} {N : Ω → ℕ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure (lam + k)) P)
    (hY_indep : iIndepFun Y P) (hY_law : ∀ n, HasLaw (Y n) G P)
    (hN_law : HasLaw N (geometricMeasure (failureProb hlam hk)) P)
    (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P)
    (hN_indep : IndepFun N (fun ω ↦ (fun i ↦ X i ω, fun i ↦ Y i ω)) P) :
    HasLaw (randomFailureSum X Y N)
      ((failureBaseMeasure hlam hk G).map failureSumCanonicalMap) P := by
  let _ := isProb_nnrealExp hlam hk
  let μX := TauCeti.Probability.nnrealExpMeasure (lam + k)
  let P_X : Measure (ℕ → ℝ≥0) := failureExpSeq lam k
  let P_Y := Measure.infinitePi fun _ : ℕ ↦ G
  have hX_nn : ∀ n, HasLaw (X n) μX P := fun n ↦ hasLaw_nnrealExpMeasure_of_coe (hX_law n)
  have hX_pi := hX_indep.hasLaw_infinitePi hX_nn
    (aemeasurable_pi_iff.2 fun i ↦ (hX_nn i).aemeasurable)
  have hY_pi := hY_indep.hasLaw_infinitePi hY_law
    (aemeasurable_pi_iff.2 fun i ↦ (hY_law i).aemeasurable)
  have hNXY_prod := hN_indep.hasLaw_prod hN_law (hXY.hasLaw_prod hX_pi hY_pi)
  let splitX : (ℕ → ℝ≥0) → ℝ≥0 × (ℕ → ℝ≥0) := fun x ↦ (x 0, fun i ↦ x (i + 1))
  have hsplitX_meas : Measurable splitX :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i + 1))
  have hsplitX_map : P_X.map splitX = μX.prod P_X := by
    have hind_eval : iIndepFun (fun i (x : ℕ → ℝ≥0) ↦ x i) P_X :=
      iIndepFun_infinitePi (X := fun _ ↦ (id : ℝ≥0 → ℝ≥0)) (fun _ ↦ measurable_id)
    have hind_set := hind_eval.indepFun_set {0} (Set.Ici 1)
      (Set.disjoint_singleton_left.2 (by simp)) (fun _ ↦ measurable_pi_apply _)
    have hind_pair : IndepFun (fun x : ℕ → ℝ≥0 ↦ x 0)
        (fun x : ℕ → ℝ≥0 ↦ fun i ↦ x (i + 1)) P_X :=
      hind_set.comp (by fun_prop : Measurable (fun f : ({0} : Set ℕ) → ℝ≥0 ↦ f ⟨0, rfl⟩))
        (measurable_pi_iff.mpr fun i ↦
          measurable_pi_apply (⟨i + 1, Nat.le_add_left 1 i⟩ : Set.Ici 1))
    exact (hind_pair.hasLaw_prod
      ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μX) 0).hasLaw)
      ⟨(measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i + 1)).aemeasurable,
        Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective⟩).map_eq
  let splitAll : ℕ × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) → ℕ × ((ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0)) :=
    Prod.map id (Prod.map splitX id)
  have hsplitAll_meas : Measurable splitAll :=
    measurable_id.prodMap (hsplitX_meas.prodMap measurable_id)
  have hsplitAll_map : ((geometricMeasure (failureProb hlam hk)).prod (P_X.prod P_Y)).map splitAll =
      failureBaseMeasure hlam hk G := by
    dsimp only [splitAll]
    rw [← Measure.map_prod_map (geometricMeasure (failureProb hlam hk)) (P_X.prod P_Y)
        measurable_id (hsplitX_meas.prodMap measurable_id),
      Measure.map_id, ← Measure.map_prod_map P_X P_Y hsplitX_meas measurable_id, Measure.map_id,
      hsplitX_map]
  have hlaw_split : HasLaw (fun ω ↦ (N ω, ((X 0 ω, fun i ↦ X (i + 1) ω), fun i ↦ Y i ω)))
      (failureBaseMeasure hlam hk G) P := by
    have h1 := (hasLaw_map (P := (geometricMeasure (failureProb hlam hk)).prod (P_X.prod P_Y))
      hsplitAll_meas.aemeasurable).fun_comp hNXY_prod
    rwa [hsplitAll_map] at h1
  have hcomp : randomFailureSum X Y N =
      failureSumCanonicalMap ∘ fun ω ↦ (N ω, ((X 0 ω, fun i ↦ X (i + 1) ω), fun i ↦ Y i ω)) := by
    ext ω; rfl
  rw [hcomp]
  exact (hasLaw_map (P := failureBaseMeasure hlam hk G)
    measurable_failureSumCanonicalMap.aemeasurable).comp hlaw_split

private lemma lintegral_prod_range_infinitePi {μ : Measure ℝ≥0} [IsProbabilityMeasure μ]
    (f : ℝ≥0 → ℝ≥0∞) (hf : Measurable f) (n : ℕ) :
    ∫⁻ x : ℕ → ℝ≥0, ∏ i ∈ Finset.range n, f (x i) ∂(Measure.infinitePi fun _ : ℕ ↦ μ) =
      (∫⁻ z : ℝ≥0, f z ∂μ) ^ n := by
  let P_μ : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hind : iIndepFun (fun i (x : ℕ → ℝ≥0) ↦ f (x i)) P_μ :=
    (iIndepFun_infinitePi (X := fun _ ↦ (id : ℝ≥0 → ℝ≥0)) (fun _ ↦ measurable_id)).comp
      (fun _ ↦ f) (fun _ ↦ hf)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range n) _ hind
    (fun i ↦ hf.comp (measurable_pi_apply i))]
  have heach : ∀ i, ∫⁻ x : ℕ → ℝ≥0, f (x i) ∂P_μ = ∫⁻ z : ℝ≥0, f z ∂μ := fun i ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i).lintegral_comp hf
  simp_rw [heach, Finset.prod_const, Finset.card_range]

private lemma laplace_randomFailureSum_of_conditions {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G] {X Y : ℕ → Ω → ℝ≥0} {N : Ω → ℕ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure (lam + k)) P)
    (hY_indep : iIndepFun Y P) (hY_law : ∀ n, HasLaw (Y n) G P)
    (hN_law : HasLaw N (geometricMeasure (failureProb hlam hk)) P)
    (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P)
    (hN_indep : IndepFun N (fun ω ↦ (fun i ↦ X i ω, fun i ↦ Y i ω)) P)
    {θ : ℝ} (hθ_gt : -(lam + k) < θ)
    (hG_int : Integrable (fun z : ℝ≥0 ↦ Real.exp (-θ * (z : ℝ))) G)
    (hden_pos : k * ∫ z : ℝ≥0, Real.exp (-θ * (z : ℝ)) ∂G < lam + k + θ) :
    Integrable (fun ω ↦ Real.exp (-θ * (randomFailureSum X Y N ω : ℝ))) P ∧
      ∫ ω, Real.exp (-θ * (randomFailureSum X Y N ω : ℝ)) ∂P = kingmanLST lam k G θ := by
  let _ := isProb_nnrealExp hlam hk
  let μX := TauCeti.Probability.nnrealExpMeasure (lam + k)
  let P_X : Measure (ℕ → ℝ≥0) := failureExpSeq lam k
  let P_Y := Measure.infinitePi fun _ : ℕ ↦ G
  let M_can := failureBaseMeasure hlam hk G
  let p := failureProb hlam hk
  have hlaw_sum := hasLaw_failureSumCanonical hlam hk hX_indep hX_law hY_indep hY_law hN_law hXY
    hN_indep
  let e : ℝ≥0 → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (Real.exp (-θ * (u : ℝ)))
  have he_meas : Measurable e := by fun_prop
  have hl_eq : ∫⁻ ω, e (randomFailureSum X Y N ω) ∂P =
      ∫⁻ z, e (failureSumCanonicalMap z) ∂M_can := by
    rw [hlaw_sum.lintegral_comp he_meas.aemeasurable,
      lintegral_map he_meas measurable_failureSumCanonicalMap]
  have hX_lap := nnrealExpMeasure_laplace (add_pos hlam hk) hθ_gt
  let rX : ℝ := (lam + k) / (lam + k + θ)
  let rG : ℝ := ∫ z : ℝ≥0, Real.exp (-θ * (z : ℝ)) ∂G
  have hqX : ∫⁻ x : ℝ≥0, e x ∂μX = ENNReal.ofReal rX := by
    rw [← ofReal_integral_eq_lintegral_ofReal hX_lap.1 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      hX_lap.2]
  have hqG : ∫⁻ z : ℝ≥0, e z ∂G = ENNReal.ofReal rG := by
    rw [← ofReal_integral_eq_lintegral_ofReal hG_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  have hrX_pos : 0 < rX := div_pos (add_pos hlam hk) (by linarith)
  have hrG_nonneg : 0 ≤ rG := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hsplit_inner : ∀ n : ℕ,
      ∫⁻ w : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0), e (failureSumCanonicalMap (n, w))
        ∂((μX.prod P_X).prod P_Y) =
      ENNReal.ofReal rX * (ENNReal.ofReal rX * ENNReal.ofReal rG) ^ n := by
    intro n
    have hfun : (fun w : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0) ↦ e (failureSumCanonicalMap (n, w))) =
        fun w ↦ (e w.1.1 * ∏ i ∈ Finset.range n, e (w.1.2 i)) *
          ∏ i ∈ Finset.range n, e (w.2 i) := by
      ext ⟨⟨x₀, x'⟩, y⟩
      simp only [failureSumCanonicalMap, e, NNReal.coe_add, NNReal.coe_sum, Finset.sum_add_distrib,
        mul_add, Finset.mul_sum, Real.exp_add, Real.exp_sum]
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Finset.prod_nonneg
          fun _ _ ↦ (Real.exp_pos _).le),
        ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le),
        ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), mul_assoc]
    rw [hfun]
    have hm1 : Measurable fun u : ℝ≥0 × (ℕ → ℝ≥0) ↦ e u.1 * ∏ i ∈ Finset.range n, e (u.2 i) :=
      (he_meas.comp measurable_fst).mul
        (Finset.measurable_prod (Finset.range n) fun i _ ↦
          he_meas.comp ((measurable_pi_apply i).comp measurable_snd))
    have hm2 : Measurable fun y : ℕ → ℝ≥0 ↦ ∏ i ∈ Finset.range n, e (y i) :=
      Finset.measurable_prod (Finset.range n) fun i _ ↦ he_meas.comp (measurable_pi_apply i)
    rw [lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable,
      lintegral_prod_mul (f := e) (g := fun u : ℕ → ℝ≥0 ↦ ∏ i ∈ Finset.range n, e (u i))
        he_meas.aemeasurable
        (Finset.measurable_prod (Finset.range n) fun i _ ↦
          he_meas.comp (measurable_pi_apply i)).aemeasurable,
      hqX, lintegral_prod_range_infinitePi e he_meas n,
      lintegral_prod_range_infinitePi e he_meas n, hqX, hqG, mul_pow, mul_assoc]
  have hl_prod : ∫⁻ z, e (failureSumCanonicalMap z) ∂M_can =
      ENNReal.ofReal rX * ∫⁻ n : ℕ, (ENNReal.ofReal rX * ENNReal.ofReal rG) ^ n
        ∂geometricMeasure p := by
    dsimp only [M_can]
    rw [lintegral_prod (fun z ↦ e (failureSumCanonicalMap z))
        (he_meas.comp measurable_failureSumCanonicalMap).aemeasurable,
      lintegral_congr hsplit_inner]
    exact lintegral_const_mul _ Measurable.of_discrete
  have hp_ne : p ≠ 0 := by
    intro h0
    have hp0 : (p : ℝ) = 0 := by simp [h0]
    have hpos : 0 < (p : ℝ) := div_pos hlam (add_pos hlam hk)
    linarith
  have hp_val : (p : ℝ) = lam / (lam + k) := rfl
  have h1mp : 1 - (p : ℝ) = k / (lam + k) := by
    rw [hp_val]
    have hne : lam + k ≠ 0 := (add_pos hlam hk).ne'
    field_simp
    ring
  let ratio : ℝ := k * rG / (lam + k + θ)
  have hratio_eq : (1 - (p : ℝ)) * (rX * rG) = ratio := by
    dsimp only [ratio, rX]
    rw [h1mp]
    have hne1 : lam + k ≠ 0 := (add_pos hlam hk).ne'
    have hne2 : lam + k + θ ≠ 0 := by linarith
    field_simp
  have hratio_nonneg : 0 ≤ ratio := div_nonneg (mul_nonneg hk.le hrG_nonneg) (by linarith)
  have hratio_lt : ratio < 1 := (div_lt_one (by linarith)).mpr hden_pos
  have hhasSum : HasSum (fun n : ℕ ↦ ratio ^ n * (p : ℝ)) ((p : ℝ) / (1 - ratio)) := by
    have hgeo := (hasSum_geometric_of_lt_one hratio_nonneg hratio_lt).mul_right (p : ℝ)
    simpa only [div_eq_mul_inv, mul_comm] using hgeo
  have hl_geom : ∫⁻ n : ℕ, (ENNReal.ofReal rX * ENNReal.ofReal rG) ^ n ∂geometricMeasure p =
      ENNReal.ofReal ((p : ℝ) / (1 - ratio)) := by
    rw [geometricMeasure_eq hp_ne, lintegral_sum_measure]
    have hterm_eq : ∀ n : ℕ,
        ∫⁻ x : ℕ, (ENNReal.ofReal rX * ENNReal.ofReal rG) ^ x
          ∂(ENNReal.ofReal ((1 - (p : ℝ)) ^ n * (p : ℝ)) • Measure.dirac n) =
        ENNReal.ofReal (ratio ^ n * (p : ℝ)) := by
      intro n
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac, ← ENNReal.ofReal_mul hrX_pos.le,
        ← ENNReal.ofReal_pow (mul_nonneg hrX_pos.le hrG_nonneg),
        ← ENNReal.ofReal_mul (geometricMeasure_nonneg p n), ← hratio_eq]
      congr 1
      simp only [mul_pow]
      ring
    simp_rw [hterm_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ mul_nonneg (pow_nonneg hratio_nonneg n) p.2.1) hhasSum.summable,
      hhasSum.tsum_eq]
  have hval_eq : rX * ((p : ℝ) / (1 - ratio)) = kingmanLST lam k G θ := by
    rw [kingmanLST_eq_div_integral_exp_of_integrable lam k hG_int]
    dsimp only [rX, ratio, rG]
    rw [hp_val]
    have hne1 : lam + k ≠ 0 := (add_pos hlam hk).ne'
    have hne2 : lam + k + θ ≠ 0 := by linarith
    have hne3 : lam + k + θ - k * rG ≠ 0 := by linarith [hden_pos]
    field_simp
  have hking_nonneg : 0 ≤ kingmanLST lam k G θ := by
    rw [kingmanLST_eq_div_integral_exp_of_integrable lam k hG_int]
    exact div_nonneg hlam.le (by linarith)
  have hl_final : ∫⁻ ω, ENNReal.ofReal (Real.exp (-θ * (randomFailureSum X Y N ω : ℝ))) ∂P =
      ENNReal.ofReal (kingmanLST lam k G θ) := by
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (-θ * (randomFailureSum X Y N ω : ℝ))) ∂P
        = ∫⁻ z, e (failureSumCanonicalMap z) ∂M_can := hl_eq
      _ = ENNReal.ofReal rX * ENNReal.ofReal ((p : ℝ) / (1 - ratio)) := by rw [hl_prod, hl_geom]
      _ = ENNReal.ofReal (rX * ((p : ℝ) / (1 - ratio))) := (ENNReal.ofReal_mul hrX_pos.le).symm
      _ = ENNReal.ofReal (kingmanLST lam k G θ) := by rw [hval_eq]
  have haes : AEStronglyMeasurable (fun ω ↦ Real.exp (-θ * (randomFailureSum X Y N ω : ℝ))) P :=
    ((continuous_exp.comp (continuous_const_mul (-θ))).comp
      NNReal.continuous_coe).aestronglyMeasurable.comp_aemeasurable hlaw_sum.aemeasurable
  have hint : Integrable (fun ω ↦ Real.exp (-θ * (randomFailureSum X Y N ω : ℝ))) P := by
    refine ⟨haes, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    rw [hl_final]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) haes,
    hl_final, ENNReal.toReal_ofReal hking_nonneg]

private lemma laplace_randomFailureSum_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G] {X Y : ℕ → Ω → ℝ≥0} {N : Ω → ℕ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure (lam + k)) P)
    (hY_indep : iIndepFun Y P) (hY_law : ∀ n, HasLaw (Y n) G P)
    (hN_law : HasLaw N (geometricMeasure ⟨lam / (lam + k),
      div_nonneg hlam.le (add_pos hlam hk).le,
      div_le_one_of_le₀ (le_add_of_nonneg_right hk.le) (add_pos hlam hk).le⟩) P)
    (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P)
    (hN_indep : IndepFun N (fun ω ↦ (fun i ↦ X i ω, fun i ↦ Y i ω)) P)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun ω ↦ Real.exp (-θ * (randomFailureSum X Y N ω : ℝ))) P ∧
      ∫ ω, Real.exp (-θ * (randomFailureSum X Y N ω : ℝ)) ∂P = kingmanLST lam k G θ := by
  have hG_int : Integrable (fun z : ℝ≥0 ↦ Real.exp (-θ * (z : ℝ))) G := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) z.coe_nonneg
  have hG_le : ∫ z : ℝ≥0, Real.exp (-θ * (z : ℝ)) ∂G ≤ 1 := by
    have hle : ∫ z : ℝ≥0, Real.exp (-θ * (z : ℝ)) ∂G ≤ ∫ _ : ℝ≥0, (1 : ℝ) ∂G :=
      integral_mono hG_int (integrable_const 1) fun z ↦ by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) z.coe_nonneg
    simpa [integral_const] using hle
  have hden_pos : k * ∫ z : ℝ≥0, Real.exp (-θ * (z : ℝ)) ∂G < lam + k + θ := by
    have hk_le : k * ∫ z : ℝ≥0, Real.exp (-θ * (z : ℝ)) ∂G ≤ k * 1 :=
      mul_le_mul_of_nonneg_left hG_le hk.le
    linarith
  exact laplace_randomFailureSum_of_conditions hlam hk hX_indep hX_law hY_indep hY_law hN_law
    hXY hN_indep (by linarith) hG_int hden_pos

/-- Section 4.1 random-sum formula: for every `θ ≥ 0`, the Laplace–Stieltjes transform of
`randomFailureSum X Y N` equals `kingmanLST lam k G θ`. -/
theorem laplace_randomFailureSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G] {X Y : ℕ → Ω → ℝ≥0} {N : Ω → ℕ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure (lam + k)) P)
    (hY_indep : iIndepFun Y P) (hY_law : ∀ n, HasLaw (Y n) G P)
    (hN_law : HasLaw N (geometricMeasure ⟨lam / (lam + k),
      div_nonneg hlam.le (add_pos hlam hk).le,
      div_le_one_of_le₀ (le_add_of_nonneg_right hk.le) (add_pos hlam hk).le⟩) P)
    (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P)
    (hN_indep : IndepFun N (fun ω ↦ (fun i ↦ X i ω, fun i ↦ Y i ω)) P)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ ω, Real.exp (-θ * (randomFailureSum X Y N ω : ℝ)) ∂P = kingmanLST lam k G θ :=
  (laplace_randomFailureSum_of_nonneg hlam hk hX_indep hX_law hY_indep hY_law hN_law
    hXY hN_indep hθ).2

/-- Integrability of `exp (-θ * randomFailureSum X Y N)` for `θ ≥ 0`. -/
theorem integrable_exp_neg_mul_randomFailureSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G] {X Y : ℕ → Ω → ℝ≥0} {N : Ω → ℕ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure (lam + k)) P)
    (hY_indep : iIndepFun Y P) (hY_law : ∀ n, HasLaw (Y n) G P)
    (hN_law : HasLaw N (geometricMeasure ⟨lam / (lam + k),
      div_nonneg hlam.le (add_pos hlam hk).le,
      div_le_one_of_le₀ (le_add_of_nonneg_right hk.le) (add_pos hlam hk).le⟩) P)
    (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P)
    (hN_indep : IndepFun N (fun ω ↦ (fun i ↦ X i ω, fun i ↦ Y i ω)) P)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun ω ↦ Real.exp (-θ * (randomFailureSum X Y N ω : ℝ))) P :=
  (laplace_randomFailureSum_of_nonneg hlam hk hX_indep hX_law hY_indep hY_law hN_law
    hXY hN_indep hθ).1

/-- Section 2 exponential-moment extension of the Section 4.1 random-sum transform: when `G` has
a positive exponential moment at `h > 0`, there exists `h₀ > 0` such that the Laplace–Stieltjes
transform of `randomFailureSum X Y N` is finite, positive, and equal to `kingmanLST lam k G θ` on
`[-h₀, ∞)`. -/
theorem laplace_randomFailureSum_of_integrable_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam k h : ℝ} (hlam : 0 < lam) (hk : 0 < k) (hh : 0 < h)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hG_exp : Integrable (fun z : ℝ≥0 ↦ Real.exp (h * (z : ℝ))) G)
    {X Y : ℕ → Ω → ℝ≥0} {N : Ω → ℕ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure (lam + k)) P)
    (hY_indep : iIndepFun Y P) (hY_law : ∀ n, HasLaw (Y n) G P)
    (hN_law : HasLaw N (geometricMeasure ⟨lam / (lam + k),
      div_nonneg hlam.le (add_pos hlam hk).le,
      div_le_one_of_le₀ (le_add_of_nonneg_right hk.le) (add_pos hlam hk).le⟩) P)
    (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P)
    (hN_indep : IndepFun N (fun ω ↦ (fun i ↦ X i ω, fun i ↦ Y i ω)) P) :
    ∃ h₀ > 0, ∀ θ ∈ Set.Ici (-h₀),
      Integrable (fun ω ↦ Real.exp (-θ * (randomFailureSum X Y N ω : ℝ))) P ∧
      ∫ ω, Real.exp (-θ * (randomFailureSum X Y N ω : ℝ)) ∂P = kingmanLST lam k G θ ∧
      0 < kingmanLST lam k G θ := by
  obtain ⟨h₀, hh₀, hh₀_h, hh₀_lk, hprop⟩ :=
    exists_pos_kingmanLST_window hlam hk.le hh hG_exp
  refine ⟨h₀, hh₀, fun θ hθ ↦ ?_⟩
  have hθ_ge : -h₀ ≤ θ := hθ
  have hG_int : Integrable (fun z : ℝ≥0 ↦ Real.exp (-θ * (z : ℝ))) G := by
    refine hG_exp.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) z.coe_nonneg)
  have ⟨hden, hpos⟩ := hprop θ hθ
  have hden' : k * ∫ z : ℝ≥0, Real.exp (-θ * (z : ℝ)) ∂G < lam + k + θ := by
    have hsub : ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G =
        1 - ∫ z : ℝ≥0, Real.exp (-θ * (z : ℝ)) ∂G := by
      rw [integral_sub (integrable_const 1) hG_int, integral_const, probReal_univ, smul_eq_mul,
        mul_one]
    linarith [hsub ▸ hden]
  obtain ⟨hint, heq⟩ := laplace_randomFailureSum_of_conditions hlam hk hX_indep hX_law hY_indep
    hY_law hN_law hXY hN_indep (by linarith) hG_int hden'
  exact ⟨hint, heq, hpos⟩

private lemma randomFailureSum_lintegral_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hG_int : Integrable (fun z : ℝ≥0 ↦ (z : ℝ)) G)
    {X Y : ℕ → Ω → ℝ≥0} {N : Ω → ℕ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure (lam + k)) P)
    (hY_indep : iIndepFun Y P) (hY_law : ∀ n, HasLaw (Y n) G P)
    (hN_law : HasLaw N (geometricMeasure ⟨lam / (lam + k),
      div_nonneg hlam.le (add_pos hlam hk).le,
      div_le_one_of_le₀ (le_add_of_nonneg_right hk.le) (add_pos hlam hk).le⟩) P)
    (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P)
    (hN_indep : IndepFun N (fun ω ↦ (fun i ↦ X i ω, fun i ↦ Y i ω)) P) :
    ∫⁻ ω, ENNReal.ofReal (randomFailureSum X Y N ω : ℝ) ∂P =
      ENNReal.ofReal ((1 + k * ∫ z : ℝ≥0, (z : ℝ) ∂G) / lam) := by
  let _ := isProb_nnrealExp hlam hk
  let μX := TauCeti.Probability.nnrealExpMeasure (lam + k)
  let P_X : Measure (ℕ → ℝ≥0) := failureExpSeq lam k
  let P_Y := Measure.infinitePi fun _ : ℕ ↦ G
  let M_can := failureBaseMeasure hlam hk G
  let p := failureProb hlam hk
  have hlaw_sum := hasLaw_failureSumCanonical hlam hk hX_indep hX_law hY_indep hY_law hN_law hXY
    hN_indep
  let c : ℝ≥0 → ℝ≥0∞ := fun u ↦ (u : ℝ≥0∞)
  have hc_meas : Measurable c := measurable_coe_nnreal_ennreal
  have hl_eq : ∫⁻ ω, ENNReal.ofReal (randomFailureSum X Y N ω : ℝ) ∂P =
      ∫⁻ z, c (failureSumCanonicalMap z) ∂M_can := by
    have hof : (fun ω ↦ ENNReal.ofReal (randomFailureSum X Y N ω : ℝ)) =
        fun ω ↦ c (randomFailureSum X Y N ω) := funext fun _ ↦ ENNReal.ofReal_coe_nnreal
    rw [hof, hlaw_sum.lintegral_comp hc_meas.aemeasurable,
      lintegral_map hc_meas measurable_failureSumCanonicalMap]
  have hX_mean := nnrealExpMeasure_mean (add_pos hlam hk)
  have hqX : ∫⁻ x : ℝ≥0, c x ∂μX = ENNReal.ofReal ((lam + k)⁻¹) := by
    have hof : (fun x : ℝ≥0 ↦ c x) = fun x : ℝ≥0 ↦ ENNReal.ofReal (x : ℝ) :=
      funext fun _ ↦ ENNReal.ofReal_coe_nnreal.symm
    rw [hof, ← ofReal_integral_eq_lintegral_ofReal hX_mean.1 (ae_of_all _ fun x ↦ x.coe_nonneg),
      hX_mean.2]
  let μG : ℝ := ∫ z : ℝ≥0, (z : ℝ) ∂G
  have hμG_nonneg : 0 ≤ μG := integral_nonneg fun z ↦ z.coe_nonneg
  have hqG : ∫⁻ z : ℝ≥0, c z ∂G = ENNReal.ofReal μG := by
    have hof : (fun z : ℝ≥0 ↦ c z) = fun z : ℝ≥0 ↦ ENNReal.ofReal (z : ℝ) :=
      funext fun _ ↦ ENNReal.ofReal_coe_nnreal.symm
    rw [hof, ← ofReal_integral_eq_lintegral_ofReal hG_int (ae_of_all _ fun z ↦ z.coe_nonneg)]
  have hinner : ∀ n : ℕ,
      ∫⁻ w : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0), c (failureSumCanonicalMap (n, w))
        ∂((μX.prod P_X).prod P_Y) =
      ENNReal.ofReal ((lam + k)⁻¹) +
        (n : ℝ≥0∞) * (ENNReal.ofReal ((lam + k)⁻¹) + ENNReal.ofReal μG) := by
    intro n
    have hfun : (fun w : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0) ↦ c (failureSumCanonicalMap (n, w))) =
        fun w ↦ c w.1.1 + ∑ i ∈ Finset.range n, (c (w.1.2 i) + c (w.2 i)) := by
      ext ⟨⟨x₀, x'⟩, y⟩; simp only [failureSumCanonicalMap, c]; push_cast; rfl
    rw [hfun, lintegral_add_left (f := fun w : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0) ↦ c w.1.1)
      (by fun_prop)]
    have h0 : ∫⁻ w : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0), c w.1.1 ∂((μX.prod P_X).prod P_Y) =
        ENNReal.ofReal ((lam + k)⁻¹) := by
      rw [lintegral_prod (fun w : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0) ↦ c w.1.1) (by fun_prop)]
      simp_rw [lintegral_const, measure_univ, mul_one]
      rw [lintegral_prod (fun u : ℝ≥0 × (ℕ → ℝ≥0) ↦ c u.1) (by fun_prop)]
      simp_rw [lintegral_const, measure_univ, mul_one, hqX]
    have hsum : ∫⁻ w : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
          ∑ i ∈ Finset.range n, (c (w.1.2 i) + c (w.2 i)) ∂((μX.prod P_X).prod P_Y) =
        (n : ℝ≥0∞) * (ENNReal.ofReal ((lam + k)⁻¹) + ENNReal.ofReal μG) := by
      rw [lintegral_finsetSum (Finset.range n)
        (f := fun i (w : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0)) ↦ c (w.1.2 i) + c (w.2 i))
        (fun i _ ↦ (by fun_prop))]
      have hterm : ∀ i : ℕ,
          ∫⁻ w : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0), (c (w.1.2 i) + c (w.2 i))
            ∂((μX.prod P_X).prod P_Y) =
          ENNReal.ofReal ((lam + k)⁻¹) + ENNReal.ofReal μG := by
        intro i
        rw [lintegral_add_left
          (f := fun w : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0) ↦ c (w.1.2 i)) (by fun_prop)]
        have hi1 : ∫⁻ w : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0), c (w.1.2 i)
            ∂((μX.prod P_X).prod P_Y) = ENNReal.ofReal ((lam + k)⁻¹) := by
          rw [lintegral_prod (fun w : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0) ↦ c (w.1.2 i)) (by fun_prop)]
          simp_rw [lintegral_const, measure_univ, mul_one]
          rw [lintegral_prod_symm (fun u : ℝ≥0 × (ℕ → ℝ≥0) ↦ c (u.2 i)) (by fun_prop)]
          simp_rw [lintegral_const, measure_univ, mul_one]
          rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μX) i).lintegral_comp hc_meas, hqX]
        have hi2 : ∫⁻ w : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0), c (w.2 i)
            ∂((μX.prod P_X).prod P_Y) = ENNReal.ofReal μG := by
          rw [lintegral_prod_symm (fun w : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0) ↦ c (w.2 i))
            (by fun_prop)]
          simp_rw [lintegral_const, measure_univ, mul_one]
          rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ G) i).lintegral_comp hc_meas, hqG]
        rw [hi1, hi2]
      simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h0, hsum]
  have hp_val : (p : ℝ) = lam / (lam + k) := rfl
  have hN_mean : ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂geometricMeasure p = ENNReal.ofReal (k / lam) := by
    have hmean_N : ∫ n : ℕ, (n : ℝ) ∂geometricMeasure p = k / lam := by
      have hmap' : ∫ n : ℕ, (n : ℝ) ∂geometricMeasure p =
          ∫ x : ℝ, x ∂((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) :=
        (integral_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
          aestronglyMeasurable_id).symm
      rw [hmap', TauCeti.Probability.integral_id_map_cast_geometricMeasure (p := p), hp_val]
      have hne1 : lam + k ≠ 0 := (add_pos hlam hk).ne'
      have hne2 : lam ≠ 0 := hlam.ne'
      field_simp; ring
    have hof : (fun n : ℕ ↦ (n : ℝ≥0∞)) = fun n : ℕ ↦ ENNReal.ofReal (n : ℝ) :=
      funext fun n ↦ (ENNReal.ofReal_natCast n).symm
    rw [hof, ← ofReal_integral_eq_lintegral_ofReal
      (TauCeti.Probability.integrable_cast_geometricMeasure (p := p))
      (ae_of_all _ fun n ↦ Nat.cast_nonneg n), hmean_N]
  calc ∫⁻ ω, ENNReal.ofReal (randomFailureSum X Y N ω : ℝ) ∂P
      = ∫⁻ z, c (failureSumCanonicalMap z) ∂M_can := hl_eq
    _ = ∫⁻ n : ℕ, (ENNReal.ofReal ((lam + k)⁻¹) +
            (n : ℝ≥0∞) * (ENNReal.ofReal ((lam + k)⁻¹) + ENNReal.ofReal μG))
          ∂geometricMeasure p := by
        dsimp only [M_can]
        rw [lintegral_prod (fun z ↦ c (failureSumCanonicalMap z))
            (hc_meas.comp measurable_failureSumCanonicalMap).aemeasurable]
        exact lintegral_congr hinner
    _ = ENNReal.ofReal ((lam + k)⁻¹) + (∫⁻ n : ℕ, (n : ℝ≥0∞) ∂geometricMeasure p) *
            (ENNReal.ofReal ((lam + k)⁻¹) + ENNReal.ofReal μG) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_mul_const _ (Measurable.of_discrete)]
    _ = ENNReal.ofReal ((lam + k)⁻¹) +
          ENNReal.ofReal (k / lam) * ENNReal.ofReal ((lam + k)⁻¹ + μG) := by
        rw [hN_mean, ENNReal.ofReal_add (inv_nonneg.mpr (add_pos hlam hk).le) hμG_nonneg]
    _ = ENNReal.ofReal ((lam + k)⁻¹ + (k / lam) * ((lam + k)⁻¹ + μG)) := by
        rw [← ENNReal.ofReal_mul (div_nonneg hk.le hlam.le),
          ← ENNReal.ofReal_add (inv_nonneg.mpr (add_pos hlam hk).le)
            (mul_nonneg (div_nonneg hk.le hlam.le)
              (add_nonneg (inv_nonneg.mpr (add_pos hlam hk).le) hμG_nonneg))]
    _ = ENNReal.ofReal ((1 + k * μG) / lam) := by
        congr 1
        have hne1 : lam + k ≠ 0 := (add_pos hlam hk).ne'
        have hne2 : lam ≠ 0 := hlam.ne'
        field_simp; ring

/-- Integrability of the random failure-cycle sum when `G` has finite first moment. -/
theorem integrable_randomFailureSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hG_int : Integrable (fun z : ℝ≥0 ↦ (z : ℝ)) G)
    {X Y : ℕ → Ω → ℝ≥0} {N : Ω → ℕ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure (lam + k)) P)
    (hY_indep : iIndepFun Y P) (hY_law : ∀ n, HasLaw (Y n) G P)
    (hN_law : HasLaw N (geometricMeasure ⟨lam / (lam + k),
      div_nonneg hlam.le (add_pos hlam hk).le,
      div_le_one_of_le₀ (le_add_of_nonneg_right hk.le) (add_pos hlam hk).le⟩) P)
    (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P)
    (hN_indep : IndepFun N (fun ω ↦ (fun i ↦ X i ω, fun i ↦ Y i ω)) P) :
    Integrable (fun ω ↦ (randomFailureSum X Y N ω : ℝ)) P := by
  have hlaw_sum := hasLaw_failureSumCanonical hlam hk hX_indep hX_law hY_indep hY_law hN_law hXY
    hN_indep
  refine ⟨NNReal.continuous_coe.aestronglyMeasurable.comp_aemeasurable hlaw_sum.aemeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ (randomFailureSum X Y N ω).coe_nonneg),
    randomFailureSum_lintegral_mean hlam hk hG_int hX_indep hX_law hY_indep hY_law hN_law hXY
      hN_indep]
  exact ENNReal.ofReal_lt_top

/-- Expected inter-arrival time of the alternating DSPP representation when `G` has finite first
moment: `∫ ω, randomFailureSum X Y N ω dP = (1 + k * ∫ z, z dG) / lam`. -/
theorem integral_randomFailureSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hG_int : Integrable (fun z : ℝ≥0 ↦ (z : ℝ)) G)
    {X Y : ℕ → Ω → ℝ≥0} {N : Ω → ℕ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure (lam + k)) P)
    (hY_indep : iIndepFun Y P) (hY_law : ∀ n, HasLaw (Y n) G P)
    (hN_law : HasLaw N (geometricMeasure ⟨lam / (lam + k),
      div_nonneg hlam.le (add_pos hlam hk).le,
      div_le_one_of_le₀ (le_add_of_nonneg_right hk.le) (add_pos hlam hk).le⟩) P)
    (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P)
    (hN_indep : IndepFun N (fun ω ↦ (fun i ↦ X i ω, fun i ↦ Y i ω)) P) :
    ∫ ω, (randomFailureSum X Y N ω : ℝ) ∂P =
      (1 + k * ∫ z : ℝ≥0, (z : ℝ) ∂G) / lam := by
  have hlaw_sum := hasLaw_failureSumCanonical hlam hk hX_indep hX_law hY_indep hY_law hN_law hXY
    hN_indep
  have hμG_nonneg : 0 ≤ ∫ z : ℝ≥0, (z : ℝ) ∂G := integral_nonneg fun z ↦ z.coe_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ (randomFailureSum X Y N ω).coe_nonneg)
      (NNReal.continuous_coe.aestronglyMeasurable.comp_aemeasurable hlaw_sum.aemeasurable),
    randomFailureSum_lintegral_mean hlam hk hG_int hX_indep hX_law hY_indep hY_law hN_law hXY
      hN_indep,
    ENNReal.toReal_ofReal (div_nonneg (by linarith [mul_nonneg hk.le hμG_nonneg]) hlam.le)]

private abbrev FailureModelSpace := ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) × ℕ

private abbrev failureModelMeasure {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    (G : Measure ℝ≥0) : Measure FailureModelSpace :=
  ((failureExpSeq lam k).prod (Measure.infinitePi fun _ : ℕ ↦ G)).prod
    (geometricMeasure (failureProb hlam hk))

private lemma failureModel_properties {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] :
    let P := failureModelMeasure hlam hk G
    let X : ℕ → FailureModelSpace → ℝ≥0 := fun n ω ↦ ω.1.1 n
    let Y : ℕ → FailureModelSpace → ℝ≥0 := fun n ω ↦ ω.1.2 n
    let N : FailureModelSpace → ℕ := fun ω ↦ ω.2
    IsProbabilityMeasure P ∧
      (∀ n, Measurable (X n)) ∧ (∀ n, Measurable (Y n)) ∧ Measurable N ∧
      iIndepFun X P ∧
      (∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure (lam + k)) P) ∧
      iIndepFun Y P ∧ (∀ n, HasLaw (Y n) G P) ∧
      HasLaw N (geometricMeasure (failureProb hlam hk)) P ∧
      IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P ∧
      IndepFun N (fun ω ↦ (fun i ↦ X i ω, fun i ↦ Y i ω)) P := by
  let _ := isProb_nnrealExp hlam hk
  let μX := TauCeti.Probability.nnrealExpMeasure (lam + k)
  let P_X : Measure (ℕ → ℝ≥0) := failureExpSeq lam k
  let P_Y := Measure.infinitePi fun _ : ℕ ↦ G
  let P := failureModelMeasure hlam hk G
  let X : ℕ → FailureModelSpace → ℝ≥0 := fun n ω ↦ ω.1.1 n
  let Y : ℕ → FailureModelSpace → ℝ≥0 := fun n ω ↦ ω.1.2 n
  let N : FailureModelSpace → ℕ := fun ω ↦ ω.2
  have hX_meas : ∀ n, Measurable (X n) := fun n ↦ by fun_prop
  have hY_meas : ∀ n, Measurable (Y n) := fun n ↦ by fun_prop
  have hmp_X : MeasurePreserving (fun ω : FailureModelSpace ↦ ω.1.1) P P_X :=
    measurePreserving_fst.comp measurePreserving_fst
  have hmp_Y : MeasurePreserving (fun ω : FailureModelSpace ↦ ω.1.2) P P_Y :=
    measurePreserving_snd.comp measurePreserving_fst
  have hX_nn : ∀ n, HasLaw (X n) μX P := fun n ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μX) n).comp hmp_X).hasLaw
  have hX_law : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure (lam + k)) P := fun n ↦ by
    have hmap := (hasLaw_map (P := μX) (X := NNReal.toReal) (by fun_prop)).fun_comp (hX_nn n)
    rwa [map_nnrealExpMeasure_coe (lam + k)] at hmap
  have hY_law : ∀ n, HasLaw (Y n) G P := fun n ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ G) n).comp hmp_Y).hasLaw
  have hX_indep : iIndepFun X P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hX_meas]
    change P.map (fun ω : FailureModelSpace ↦ ω.1.1) = _
    rw [hmp_X.map_eq]
    exact congrArg Measure.infinitePi (funext fun n ↦ (hX_nn n).map_eq.symm)
  have hY_indep : iIndepFun Y P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hY_meas]
    change P.map (fun ω : FailureModelSpace ↦ ω.1.2) = _
    rw [hmp_Y.map_eq]
    exact congrArg Measure.infinitePi (funext fun n ↦ (hY_law n).map_eq.symm)
  have hXY : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
    change P.map Prod.fst =
      (P.map (fun ω : FailureModelSpace ↦ ω.1.1)).prod
        (P.map (fun ω : FailureModelSpace ↦ ω.1.2))
    rw [measurePreserving_fst.map_eq, hmp_X.map_eq, hmp_Y.map_eq]
  exact ⟨inferInstance, hX_meas, hY_meas, measurable_snd, hX_indep, hX_law, hY_indep, hY_law,
    measurePreserving_snd.hasLaw, hXY, (indepFun_prod measurable_id measurable_id).symm⟩

/-- Canonical product-space witness inhabiting all hypotheses of `laplace_randomFailureSum` for
any `lam > 0`, `k > 0`, and probability measure `G` on `ℝ≥0`. -/
theorem exists_randomFailureSum_model {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y : ℕ → Ω → ℝ≥0) (N : Ω → ℕ),
      (∀ n, Measurable (X n)) ∧ (∀ n, Measurable (Y n)) ∧ Measurable N ∧
      iIndepFun X P ∧
      (∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure (lam + k)) P) ∧
      iIndepFun Y P ∧ (∀ n, HasLaw (Y n) G P) ∧
      HasLaw N (geometricMeasure ⟨lam / (lam + k),
        div_nonneg hlam.le (add_pos hlam hk).le,
        div_le_one_of_le₀ (le_add_of_nonneg_right hk.le) (add_pos hlam hk).le⟩) P ∧
      IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P ∧
      IndepFun N (fun ω ↦ (fun i ↦ X i ω, fun i ↦ Y i ω)) P := by
  obtain ⟨hP, hXm, hYm, hNm, hXi, hXl, hYi, hYl, hNl, hXY, hNi⟩ :=
    failureModel_properties hlam hk G
  exact ⟨FailureModelSpace, inferInstance, failureModelMeasure hlam hk G, hP,
    fun n ω ↦ ω.1.1 n, fun n ω ↦ ω.1.2 n, fun ω ↦ ω.2,
    hXm, hYm, hNm, hXi, hXl, hYi, hYl, hNl, hXY, hNi⟩

/-- Canonical probability law on `ℝ≥0` of the failure-cycle waiting time `randomFailureSum` for
parameters `lam > 0`, `k > 0`, and off-time distribution `G` (totalized to `0` off
`0 < lam ∧ 0 < k`). -/
def randomFailureLaw (lam k : ℝ) (G : Measure ℝ≥0) : Measure ℝ≥0 :=
  if h : 0 < lam ∧ 0 < k then
    (((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure (lam + k)).prod
      (Measure.infinitePi fun _ : ℕ ↦ G)).prod
      (geometricMeasure ⟨lam / (lam + k), div_nonneg h.1.le (add_pos h.1 h.2).le,
        div_le_one_of_le₀ (le_add_of_nonneg_right h.2.le) (add_pos h.1 h.2).le⟩)).map
      (randomFailureSum (fun n (ω : ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) × ℕ) ↦ ω.1.1 n)
        (fun n (ω : ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) × ℕ) ↦ ω.1.2 n) (fun ω ↦ ω.2))
  else 0

/-- Defining equation for `randomFailureLaw` when `0 < lam` and `0 < k`. -/
theorem randomFailureLaw_def {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k) (G : Measure ℝ≥0) :
    randomFailureLaw lam k G =
      (((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure (lam + k)).prod
        (Measure.infinitePi fun _ : ℕ ↦ G)).prod
        (geometricMeasure ⟨lam / (lam + k), div_nonneg hlam.le (add_pos hlam hk).le,
          div_le_one_of_le₀ (le_add_of_nonneg_right hk.le) (add_pos hlam hk).le⟩)).map
        (randomFailureSum (fun n (ω : ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) × ℕ) ↦ ω.1.1 n)
          (fun n (ω : ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) × ℕ) ↦ ω.1.2 n) (fun ω ↦ ω.2)) := by
  simp [randomFailureLaw, hlam, hk]

/-- For `0 < lam`, `0 < k`, and any probability measure `G` on `ℝ≥0`, `randomFailureLaw lam k G` is
a probability measure on `ℝ≥0`. -/
theorem isProbabilityMeasure_randomFailureLaw {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] :
    IsProbabilityMeasure (randomFailureLaw lam k G) := by
  obtain ⟨hP, hXm, hYm, hNm, _⟩ := failureModel_properties hlam hk G
  rw [randomFailureLaw_def hlam hk G]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_randomFailureSum hXm hYm hNm).aemeasurable).mpr hP

/-- The Laplace–Stieltjes transform of `randomFailureLaw lam k G` at `θ ≥ 0` equals
`kingmanLST lam k G θ`. -/
theorem integral_exp_randomFailureLaw {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G] {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ z : ℝ≥0, Real.exp (-θ * (z : ℝ)) ∂randomFailureLaw lam k G = kingmanLST lam k G θ := by
  obtain ⟨hP, hXm, hYm, hNm, hXi, hXl, hYi, hYl, hNl, hXY, hNi⟩ :=
    failureModel_properties hlam hk G
  rw [randomFailureLaw_def hlam hk G,
    integral_map (measurable_randomFailureSum hXm hYm hNm).aemeasurable (by fun_prop)]
  exact laplace_randomFailureSum hlam hk hXi hXl hYi hYl hNl hXY hNi hθ

/-- Expected value under `randomFailureLaw lam k G` when `G` has finite first moment. -/
theorem integral_coe_randomFailureLaw {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hG_int : Integrable (fun z : ℝ≥0 ↦ (z : ℝ)) G) :
    ∫ z : ℝ≥0, (z : ℝ) ∂randomFailureLaw lam k G =
      (1 + k * ∫ z : ℝ≥0, (z : ℝ) ∂G) / lam := by
  obtain ⟨hP, hXm, hYm, hNm, hXi, hXl, hYi, hYl, hNl, hXY, hNi⟩ :=
    failureModel_properties hlam hk G
  rw [randomFailureLaw_def hlam hk G,
    integral_map (measurable_randomFailureSum hXm hYm hNm).aemeasurable (by fun_prop)]
  exact integral_randomFailureSum hlam hk hG_int hXi hXl hYi hYl hNl hXY hNi

/-- Strictly positive mean of `randomFailureLaw lam k G` when `G` has finite first moment. -/
theorem integral_coe_randomFailureLaw_pos {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hG_int : Integrable (fun z : ℝ≥0 ↦ (z : ℝ)) G) :
    0 < ∫ z : ℝ≥0, (z : ℝ) ∂randomFailureLaw lam k G := by
  rw [integral_coe_randomFailureLaw hlam hk hG_int]
  have hnn : 0 ≤ ∫ z : ℝ≥0, (z : ℝ) ∂G := integral_nonneg fun z ↦ z.coe_nonneg
  exact div_pos (by linarith [mul_nonneg hk.le hnn]) hlam

/-- When `G = Measure.dirac 0`, `randomFailureLaw lam k G` coincides with
`TauCeti.Probability.nnrealExpMeasure lam`. -/
theorem randomFailureLaw_dirac_zero {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k) :
    randomFailureLaw lam k (Measure.dirac 0) = TauCeti.Probability.nnrealExpMeasure lam := by
  let _ := isProbabilityMeasure_randomFailureLaw hlam hk (Measure.dirac 0)
  let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hlam
  refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun θ hθ ↦ ?_
  rw [integral_exp_randomFailureLaw hlam hk hθ, kingmanLST_dirac_zero,
    (nnrealExpMeasure_laplace hlam (by linarith)).2]

end RandomFailureSum

end Papers.arxiv_2409_18362

end

end
