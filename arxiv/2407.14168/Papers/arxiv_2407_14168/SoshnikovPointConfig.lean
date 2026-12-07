module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaofeng Lin, Yanqi Qiu, Kai Wang, "Number
   rigid determinantal point processes induced by generalized Cantor sets", arXiv:2407.14168v1,
   https://arxiv.org/abs/2407.14168. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.Determinantal.Basic
public import PaperLib.Probability.PointProcess.DeterminantalExistence

import PaperLib.Probability.PointProcess.ComplexProjectionDPP
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Bridging Soshnikov's Law to `PointConfig` Factorial Moments

This module pushes forward the Macchi–Soshnikov–Shirai–Takahashi determinantal law
`ProbabilityTheory.soshnikovDeterminantalLaw` on `LocallyFiniteMeasure X` to `PointConfig X` and
derives exponential-moment bounds, measurability of factorial integrals, and the diagonal `n`-point
factorial moment identity for product observables `∏ i, h (x i)` via power-series coefficient
comparison against the probability generating functional.

## Main declarations

- `Papers.arxiv_2407_14168.soshnikovPointConfigLaw`: pushforward of
  `ProbabilityTheory.soshnikovDeterminantalLaw hK` along `ProbabilityTheory.PointConfig.ofMeasure`.
- `Papers.arxiv_2407_14168.isProbabilityMeasure_soshnikovPointConfigLaw`: probability measure
  instance/theorem for `soshnikovPointConfigLaw hK`.
- `Papers.arxiv_2407_14168.factorial_moment_diag_of_soshnikovPointConfigLaw`: diagonal `n`-point
  factorial moment formula for `soshnikovPointConfigLaw hK`.
-/

public section

namespace Papers.arxiv_2407_14168

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

universe u

private lemma measurable_ofMeasure_toMeasure
    {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] :
    Measurable (fun η : LocallyFiniteMeasure X ↦ PointConfig.ofMeasure (η : Measure X)) :=
  PointConfig.measurable_ofMeasure.comp LocallyFiniteMeasure.measurable_toMeasure

/-- Canonical `PointConfig` probability measure obtained by pushing forward
`ProbabilityTheory.soshnikovDeterminantalLaw hK` along `ProbabilityTheory.PointConfig.ofMeasure`. -/
noncomputable def soshnikovPointConfigLaw
    {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) : Measure (PointConfig X) :=
  Measure.map (fun η : LocallyFiniteMeasure X ↦ PointConfig.ofMeasure (η : Measure X))
    ((soshnikovDeterminantalLaw hK : ProbabilityMeasure (LocallyFiniteMeasure X)) :
      Measure (LocallyFiniteMeasure X))

/-- Unfolding identity for `soshnikovPointConfigLaw`. -/
theorem soshnikovPointConfigLaw_def
    {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) :
    soshnikovPointConfigLaw hK =
      Measure.map (fun η : LocallyFiniteMeasure X ↦ PointConfig.ofMeasure (η : Measure X))
        ((soshnikovDeterminantalLaw hK : ProbabilityMeasure (LocallyFiniteMeasure X)) :
          Measure (LocallyFiniteMeasure X)) := by
  unfold soshnikovPointConfigLaw; rfl

/-- `soshnikovPointConfigLaw hK` is a probability measure on `PointConfig X`. -/
theorem isProbabilityMeasure_soshnikovPointConfigLaw
    {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) :
    IsProbabilityMeasure (soshnikovPointConfigLaw hK) := by
  unfold soshnikovPointConfigLaw
  exact (Measure.isProbabilityMeasure_map_iff measurable_ofMeasure_toMeasure.aemeasurable).mpr
    inferInstance

private lemma soshnikovPointConfigLaw_pgf
    {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) {g : X → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) (hbdd : IsBounded (Function.support g)) :
    Integrable (fun ω : PointConfig X ↦
        ∏ x ∈ (ω.finite_inter hbdd).toFinset, (1 - g x)) (soshnikovPointConfigLaw hK) ∧
      ((∫ ω : PointConfig X,
          ∏ x ∈ (ω.finite_inter hbdd).toFinset, (1 - g x)
        ∂(soshnikovPointConfigLaw hK) : ℝ) : ℂ) =
        measureFredholmDetC μ (fun u v ↦ (g u : ℂ) * K u v) := by
  let F : PointConfig X → ℝ := fun ω ↦ ∏ x ∈ (ω.finite_inter hbdd).toFinset, (1 - g x)
  have hF_meas : Measurable F :=
    PaperLib.ProbabilityTheory.measurable_pgf_pointConfig hg_meas hg_bdd hbdd
  have hspec := (soshnikovDeterminantalLaw_spec hK).2 g hg_meas hg_bdd hbdd
  have hint : Integrable F (soshnikovPointConfigLaw hK) := by
    rw [soshnikovPointConfigLaw_def]
    exact (integrable_map_measure hF_meas.aestronglyMeasurable
      measurable_ofMeasure_toMeasure.aemeasurable).mpr hspec.1
  have heq : ∫ ω : PointConfig X, F ω ∂(soshnikovPointConfigLaw hK) =
      ∫ η : LocallyFiniteMeasure X,
        F (PointConfig.ofMeasure (η : Measure X))
      ∂((soshnikovDeterminantalLaw hK : ProbabilityMeasure (LocallyFiniteMeasure X)) :
        Measure (LocallyFiniteMeasure X)) := by
    rw [soshnikovPointConfigLaw_def]
    exact integral_map measurable_ofMeasure_toMeasure.aemeasurable hF_meas.aestronglyMeasurable
  exact ⟨hint, by rw [heq]; exact hspec.2⟩

private lemma prod_one_sub_eq_of_support_subset_pc {X : Type*} [Bornology X]
    (ω : PointConfig X) {g : X → ℝ} {B : Set X} (hbdd : IsBounded (Function.support g))
    (hB : IsBounded B) (hsub : Function.support g ⊆ B) :
    ∏ x ∈ (ω.finite_inter hB).toFinset, (1 - g x) =
      ∏ x ∈ (ω.finite_inter hbdd).toFinset, (1 - g x) := by
  refine (Finset.prod_subset
    (fun x hx ↦ (ω.finite_inter hB).mem_toFinset.mpr
      ⟨((ω.finite_inter hbdd).mem_toFinset.mp hx).1,
        hsub ((ω.finite_inter hbdd).mem_toFinset.mp hx).2⟩) ?_).symm
  intro x hx hxn
  have hgx : g x = 0 := Function.notMem_support.mp fun hsup ↦
    hxn ((ω.finite_inter hbdd).mem_toFinset.mpr ⟨((ω.finite_inter hB).mem_toFinset.mp hx).1, hsup⟩)
  simp [hgx]

private lemma integrable_exp_mul_ncard_soshnikovPointConfigLaw
    {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) {B : Set X} (hBb : IsBounded B)
    (hBm : MeasurableSet B) (R : ℝ) :
    Integrable (fun ω : PointConfig X ↦ Real.exp (R * ((ω.pts ∩ B).ncard : ℝ)))
      (soshnikovPointConfigLaw hK) := by
  let g : X → ℝ := B.indicator (fun _ ↦ 1 - Real.exp R)
  have hg_meas : Measurable g := measurable_const.indicator hBm
  have hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C := ⟨|1 - Real.exp R|, fun x ↦ by
    by_cases hx : x ∈ B <;> simp [g, hx]⟩
  have hsupp_sub : Function.support g ⊆ B := by
    intro x hx; by_contra hxn; simp [g, hxn] at hx
  have hbdd : IsBounded (Function.support g) := hBb.subset hsupp_sub
  have hint := (soshnikovPointConfigLaw_pgf hK hg_meas hg_bdd hbdd).1
  refine hint.congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [← prod_one_sub_eq_of_support_subset_pc ω hbdd hBb hsupp_sub]
  have hprod : ∏ x ∈ (ω.finite_inter hBb).toFinset, (1 - g x) =
      (Real.exp R) ^ (ω.finite_inter hBb).toFinset.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hxB : x ∈ B := ((ω.finite_inter hBb).mem_toFinset.mp hx).2
    simp [g, hxB]
  rw [hprod, ← Real.exp_nat_mul, mul_comm (R : ℝ)]
  congr 2
  exact congrArg Nat.cast (Set.ncard_eq_toFinset_card (ω.pts ∩ B) (ω.finite_inter hBb)).symm

/-- All polynomial moments of the particle count `#(ω ∩ B)` are finite under
`soshnikovPointConfigLaw hK` for bounded Borel sets `B`. -/
theorem integrable_ncard_pow_soshnikovPointConfigLaw
    {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) {B : Set X} (hBb : IsBounded B)
    (hBm : MeasurableSet B) (k : ℕ) :
    Integrable (fun ω : PointConfig X ↦ ((ω.pts ∩ B).ncard : ℝ) ^ k)
      (soshnikovPointConfigLaw hK) := by
  have hexp := integrable_exp_mul_ncard_soshnikovPointConfigLaw hK hBb hBm 1
  have hm : Measurable (fun ω : PointConfig X ↦ ((ω.pts ∩ B).ncard : ℝ) ^ k) :=
    ((measurable_from_top.comp (measurable_ncard_inter_of_isBounded hBb hBm) :
      Measurable fun ω : PointConfig X ↦ ((ω.pts ∩ B).ncard : ℝ))).pow_const k
  refine Integrable.mono' (hexp.const_mul (k.factorial : ℝ)) hm.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hn : 0 ≤ ((ω.pts ∩ B).ncard : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg (pow_nonneg hn _), one_mul]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < k.factorial)).mp
    (Real.pow_div_factorial_le_exp ((ω.pts ∩ B).ncard : ℝ) hn k) |>.trans_eq (mul_comm _ _)

private lemma pointConfig_toMeasure_restrict_eq_finsetSum
    {X : Type*} [Bornology X] [MeasurableSpace X] (ω : PointConfig X) {B : Set X}
    (hBb : IsBounded B) (hBm : MeasurableSet B) :
    ω.toMeasure.restrict B = ∑ x ∈ (ω.finite_inter hBb).toFinset, Measure.dirac x := by
  classical
  let t : Finset X := (ω.finite_inter hBb).toFinset
  ext U hU
  have hsum_dirac : (∑ x ∈ t, Measure.dirac x) U = ∑ x ∈ t, Measure.dirac x U := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [Measure.restrict_apply hU, ω.toMeasure_apply (hU.inter hBm), hsum_dirac]
  simp_rw [Measure.dirac_apply' _ hU]
  have hset : ω.pts ∩ (U ∩ B) = (t.filter (· ∈ U) : Set X) := by
    ext x
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, t, (ω.finite_inter hBb).mem_toFinset,
      mem_inter_iff]
    tauto
  rw [hset, encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ U <;> simp [hx]

private lemma factorialLIntegral_zero_fun {X : Type*} [MeasurableSpace X] :
    ∀ (q : ℕ) (ξ : Measure X), MeasureTheory.factorialLIntegral q ξ (fun _ ↦ 0) = 0
  | 0, _ => rfl
  | q + 1, ξ => by
    rw [MeasureTheory.factorialLIntegral_succ]
    simp [factorialLIntegral_zero_fun q]

private lemma factorialLIntegral_eq_restrict {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {B : Set X} (hBm : MeasurableSet B) :
    ∀ (q : ℕ) (ξ : Measure X) (g : (Fin q → X) → ℝ≥0∞),
      (∀ z : Fin q → X, (∃ i, z i ∉ B) → g z = 0) →
      MeasureTheory.factorialLIntegral q ξ g =
        MeasureTheory.factorialLIntegral q (ξ.restrict B) g
  | 0, _, _, _ => rfl
  | q + 1, ξ, g, hg => by
    simp only [MeasureTheory.factorialLIntegral_succ]
    rw [← lintegral_indicator hBm]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, factorialLIntegral_eq_restrict hBm q _ _
        (fun y ⟨i, hi⟩ ↦ hg (Fin.cons x y) ⟨i.succ, hi⟩),
        Measure.restrict_restrict hBm, Measure.restrict_restrict (measurableSet_singleton x).compl,
        Set.inter_comm B {x}ᶜ]
    · rw [indicator_of_notMem hx]
      have hzero : (fun y : Fin q → X ↦ g (Fin.cons x y)) = fun _ ↦ 0 := by
        ext y; exact hg (Fin.cons x y) ⟨0, hx⟩
      simp only [hzero, factorialLIntegral_zero_fun]

/-- On a bounded measurable set `B`, the `q`-th `ℝ≥0∞`-valued factorial integral of `ω.toMeasure`
for functions supported inside `B^q` reduces to a finite sum over `Fin q ↪ (ω ∩ B)`. -/
theorem factorialLIntegral_eq_sum_emb_of_support_subset {X : Type*} [Bornology X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (q : ℕ) (ω : PointConfig X) {B : Set X}
    (hBb : IsBounded B) (hBm : MeasurableSet B) (g : (Fin q → X) → ℝ≥0∞)
    (hg : ∀ z : Fin q → X, (∃ i, z i ∉ B) → g z = 0) :
    MeasureTheory.factorialLIntegral q ω.toMeasure g =
      ∑ e : Fin q ↪ (ω.finite_inter hBb).toFinset, g (fun i ↦ (e i).1) := by
  rw [factorialLIntegral_eq_restrict hBm q ω.toMeasure g hg,
    pointConfig_toMeasure_restrict_eq_finsetSum ω hBb hBm]
  exact MeasureTheory.factorialLIntegral_finsetSum_dirac q (fun _ _ _ _ h ↦ h) g

/-- On a bounded measurable set `B`, the `q`-th real factorial integral of `ω.toMeasure` for
functions supported inside `B^q` reduces to a finite sum over `Fin q ↪ (ω ∩ B)`. -/
theorem factorialIntegral_eq_sum_emb_of_support_subset {X : Type*} [Bornology X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (q : ℕ) (ω : PointConfig X) {B : Set X}
    (hBb : IsBounded B) (hBm : MeasurableSet B) (f : (Fin q → X) → ℝ)
    (hf : ∀ z : Fin q → X, (∃ i, z i ∉ B) → f z = 0) :
    MeasureTheory.factorialIntegral q ω.toMeasure f =
      ∑ e : Fin q ↪ (ω.finite_inter hBb).toFinset, f (fun i ↦ (e i).1) := by
  rw [MeasureTheory.factorialIntegral_def,
    factorialLIntegral_eq_sum_emb_of_support_subset q ω hBb hBm _ (fun z hz ↦ by simp [hf z hz]),
    factorialLIntegral_eq_sum_emb_of_support_subset q ω hBb hBm _ (fun z hz ↦ by simp [hf z hz]),
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases le_total 0 (f (fun i ↦ (e i).1)) with h | h
  · simp [ENNReal.toReal_ofReal h, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h)]
  · simp [ENNReal.ofReal_eq_zero.mpr h, ENNReal.toReal_ofReal (neg_nonneg.mpr h)]

private lemma sum_emb_eq_factorial_mul_sum_powersetCard {α : Type*} (S : Finset α)
    (k : ℕ) (h : α → ℝ) :
    ∑ e : Fin k ↪ S, (∏ i : Fin k, h (e i).1) =
      (k.factorial : ℝ) * ∑ T ∈ S.powersetCard k, ∏ x ∈ T, h x := by
  classical
  let img : (Fin k ↪ S) → Finset α := fun e ↦ Finset.univ.image (fun i ↦ (e i).1)
  have himg_mem (e : Fin k ↪ S) : img e ∈ S.powersetCard k := by
    refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (e i).2
    · rw [Finset.card_image_of_injective _ fun i j hij ↦ e.injective (Subtype.ext hij),
        Finset.card_fin]
  have hfib : ∑ e : Fin k ↪ S, (∏ i : Fin k, h (e i).1) =
      ∑ T ∈ S.powersetCard k,
        ∑ e ∈ Finset.univ.filter (fun e : Fin k ↪ S ↦ img e = T), ∏ i : Fin k, h (e i).1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S.powersetCard k)
      (g := img) (fun e _ ↦ himg_mem e) (fun e ↦ ∏ i : Fin k, h (e i).1)]
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hT_sub : T ⊆ S := (Finset.mem_powersetCard.mp hT).1
  have hT_card : T.card = k := (Finset.mem_powersetCard.mp hT).2
  have hprod (e : Fin k ↪ S) (he : img e = T) : ∏ i : Fin k, h (e i).1 = ∏ x ∈ T, h x := by
    rw [← he, Finset.prod_image fun i _ j _ hij ↦ e.injective (Subtype.ext hij)]
  have hsum_const :
      ∑ e ∈ Finset.univ.filter (fun e : Fin k ↪ S ↦ img e = T), ∏ i : Fin k, h (e i).1 =
        ((Finset.univ.filter (fun e : Fin k ↪ S ↦ img e = T)).card : ℝ) * ∏ x ∈ T, h x := by
    rw [Finset.sum_congr rfl fun e he ↦ hprod e (Finset.mem_filter.mp he).2,
      Finset.sum_const, nsmul_eq_mul]
  rw [hsum_const]
  congr 1
  have eqv : {e : Fin k ↪ S // img e = T} ≃ (Fin k ≃ T) :=
    { toFun := fun ⟨e, he⟩ ↦ by
        refine Equiv.ofBijective
          (fun i ↦ ⟨(e i).1, he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦
            e.injective (Subtype.ext (congrArg (Subtype.val : T → α) hij)), by
            rw [Fintype.card_fin, Fintype.card_coe, hT_card]⟩)
      invFun := fun φ ↦
        ⟨{ toFun := fun i ↦ ⟨(φ i).1, hT_sub (φ i).2⟩
           inj' := fun i j hij ↦
            φ.injective (Subtype.ext (congrArg (Subtype.val : S → α) hij)) }, by
          ext x
          simp only [img, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (φ i).2,
            fun hx ↦ ⟨φ.symm ⟨x, hx⟩, congrArg Subtype.val (φ.apply_symm_apply ⟨x, hx⟩)⟩⟩⟩
      left_inv := fun ⟨e, _⟩ ↦ by ext i; rfl
      right_inv := fun φ ↦ by ext i; rfl }
  have hcard_filt : (Finset.univ.filter (fun e : Fin k ↪ S ↦ img e = T)).card = k.factorial := by
    rw [← Fintype.card_subtype (fun e : Fin k ↪ S ↦ img e = T), Fintype.card_congr eqv]
    have hT_c : Fintype.card T = Fintype.card (Fin k) := by
      rw [Fintype.card_coe, Fintype.card_fin, hT_card]
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k)) (Fintype.equivOfCardEq hT_c)),
      Fintype.card_perm, Fintype.card_fin]
  exact_mod_cast hcard_filt

private lemma prod_one_sub_mul_eq_tsum_factorialIntegral
    {X : Type*} [Bornology X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (ω : PointConfig X) {B : Set X} (hBb : IsBounded B) (hBm : MeasurableSet B)
    {h : X → ℝ} (hsupp : Function.support h ⊆ B) (t : ℝ) :
    ∏ x ∈ (ω.finite_inter hBb).toFinset, (1 - t * h x) =
      ∑' k : ℕ, ((-1 : ℝ) ^ k / (k.factorial : ℝ) *
        MeasureTheory.factorialIntegral k ω.toMeasure (fun z : Fin k → X ↦ ∏ i, h (z i))) *
        t ^ k := by
  classical
  let S := (ω.finite_inter hBb).toFinset
  have hprod : ∏ x ∈ S, (1 - t * h x) =
      ∑ T ∈ S.powerset, (-t) ^ T.card * ∏ x ∈ T, h x := by
    have h1 : (fun x ↦ 1 - t * h x) = fun x ↦ 1 + (-t) * h x := by ext x; ring
    rw [h1, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hsplit : ∑ T ∈ S.powerset, (-t) ^ T.card * ∏ x ∈ T, h x =
      ∑ k ∈ Finset.range (S.card + 1),
        (-t) ^ k * ∑ T ∈ S.powersetCard k, ∏ x ∈ T, h x := by
    have hpart : S.powerset = (Finset.range (S.card + 1)).biUnion (fun k ↦ S.powersetCard k) := by
      ext T
      simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · intro hTS
        exact ⟨T.card, Nat.lt_succ_of_le (Finset.card_le_card hTS), hTS, rfl⟩
      · rintro ⟨_, _, hTS, _⟩
        exact hTS
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [(Finset.mem_powersetCard.mp hT).2]
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_iff_ne]
      intro T₁ hT₁ T₂ hT₂ h
      subst h
      exact hij ((Finset.mem_powersetCard.mp hT₁).2.symm.trans (Finset.mem_powersetCard.mp hT₂).2)
  have hterm (k : ℕ) :
      ((-1 : ℝ) ^ k / (k.factorial : ℝ) *
        MeasureTheory.factorialIntegral k ω.toMeasure (fun z : Fin k → X ↦ ∏ i, h (z i))) *
        t ^ k =
      (-t) ^ k * ∑ T ∈ S.powersetCard k, ∏ x ∈ T, h x := by
    by_cases hk0 : k = 0
    · subst hk0
      simp [S, Finset.powersetCard_zero]
    · have hf_supp : ∀ z : Fin k → X, (∃ i, z i ∉ B) → (∏ i : Fin k, h (z i)) = 0 := by
        rintro z ⟨i, hi⟩
        have hzi : h (z i) = 0 := Function.notMem_support.mp fun hs ↦ hi (hsupp hs)
        exact Finset.prod_eq_zero (Finset.mem_univ i) hzi
      rw [factorialIntegral_eq_sum_emb_of_support_subset k ω hBb hBm _ hf_supp,
        sum_emb_eq_factorial_mul_sum_powersetCard S k h]
      have hk_ne : (k.factorial : ℝ) ≠ 0 := by positivity
      calc
        ((-1 : ℝ) ^ k / (k.factorial : ℝ) *
            ((k.factorial : ℝ) * ∑ T ∈ S.powersetCard k, ∏ x ∈ T, h x)) * t ^ k
          = ((-1 : ℝ) ^ k * t ^ k) * ∑ T ∈ S.powersetCard k, ∏ x ∈ T, h x := by
            field_simp [hk_ne]
        _ = (-t) ^ k * ∑ T ∈ S.powersetCard k, ∏ x ∈ T, h x := by
            rw [← mul_pow]; ring_nf
  simp_rw [hterm]
  rw [hprod, hsplit]
  refine (tsum_eq_sum (s := Finset.range (S.card + 1)) fun k hk ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hk
  rw [Finset.powersetCard_eq_empty.mpr hk, Finset.sum_empty, mul_zero]

private lemma tsum_mul_pow_eq_coeff {a b : ℕ → ℂ} (ha : Summable (fun k ↦ ‖a k‖))
    (hb : Summable (fun k ↦ ‖b k‖))
    (heq : ∀ t : ℝ, |t| ≤ 1 → ∑' k : ℕ, a k * (t : ℂ) ^ k = ∑' k : ℕ, b k * (t : ℂ) ^ k) :
    ∀ k : ℕ, a k = b k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have h_tail (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
        a n + (t : ℂ) * ∑' m : ℕ, a (m + (n + 1)) * (t : ℂ) ^ m =
          b n + (t : ℂ) * ∑' m : ℕ, b (m + (n + 1)) * (t : ℂ) ^ m := by
      have h_norm_le : ‖(t : ℂ)‖ ≤ 1 := by
        simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0] using ht1.le
      have ha_sum : Summable (fun k : ℕ ↦ a k * (t : ℂ) ^ k) :=
        Summable.of_norm_bounded ha fun k ↦ by
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h_norm_le)
      have hb_sum : Summable (fun k : ℕ ↦ b k * (t : ℂ) ^ k) :=
        Summable.of_norm_bounded hb fun k ↦ by
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h_norm_le)
      have ht_eq := heq t (by rw [abs_of_pos ht0]; exact ht1.le)
      rw [← ha_sum.sum_add_tsum_nat_add n, ← hb_sum.sum_add_tsum_nat_add n] at ht_eq
      have hpre : ∑ k ∈ Finset.range n, a k * (t : ℂ) ^ k =
          ∑ k ∈ Finset.range n, b k * (t : ℂ) ^ k :=
        Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk)]
      rw [hpre] at ht_eq
      have h_tsum_eq := add_left_cancel ht_eq
      have ha_shift : Summable (fun m : ℕ ↦ a (m + n) * (t : ℂ) ^ m) := by
        have ha_s : Summable (fun m : ℕ ↦ ‖a (m + n)‖) := (summable_nat_add_iff n).mpr ha
        exact Summable.of_norm_bounded ha_s fun m ↦ by
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h_norm_le)
      have hb_shift : Summable (fun m : ℕ ↦ b (m + n) * (t : ℂ) ^ m) := by
        have hb_s : Summable (fun m : ℕ ↦ ‖b (m + n)‖) := (summable_nat_add_iff n).mpr hb
        exact Summable.of_norm_bounded hb_s fun m ↦ by
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h_norm_le)
      have h_fac_a : (∑' m : ℕ, a (m + n) * (t : ℂ) ^ (m + n)) =
          (t : ℂ) ^ n * ∑' m : ℕ, a (m + n) * (t : ℂ) ^ m := by
        rw [← tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        rw [pow_add]; ring
      have h_fac_b : (∑' m : ℕ, b (m + n) * (t : ℂ) ^ (m + n)) =
          (t : ℂ) ^ n * ∑' m : ℕ, b (m + n) * (t : ℂ) ^ m := by
        rw [← tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        rw [pow_add]; ring
      rw [h_fac_a, h_fac_b] at h_tsum_eq
      have htn_ne : (t : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr ht0.ne')
      have h_div := mul_left_cancel₀ htn_ne h_tsum_eq
      rw [← ha_shift.sum_add_tsum_nat_add 1, ← hb_shift.sum_add_tsum_nat_add 1] at h_div
      simp only [Finset.sum_range_one, zero_add, pow_zero, mul_one] at h_div
      have h_fac_a1 : (∑' m : ℕ, a (m + 1 + n) * (t : ℂ) ^ (m + 1)) =
          (t : ℂ) * ∑' m : ℕ, a (m + (n + 1)) * (t : ℂ) ^ m := by
        rw [← tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        have hidx : m + 1 + n = m + (n + 1) := by omega
        rw [hidx, pow_add, pow_one]; ring
      have h_fac_b1 : (∑' m : ℕ, b (m + 1 + n) * (t : ℂ) ^ (m + 1)) =
          (t : ℂ) * ∑' m : ℕ, b (m + (n + 1)) * (t : ℂ) ^ m := by
        rw [← tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        have hidx : m + 1 + n = m + (n + 1) := by omega
        rw [hidx, pow_add, pow_one]; ring
      simpa only [h_fac_a1, h_fac_b1] using h_div
    let A : ℝ := ∑' k : ℕ, ‖a k‖
    let B : ℝ := ∑' k : ℕ, ‖b k‖
    have h_diff (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) : ‖a n - b n‖ ≤ t * (A + B) := by
      have h_eq := h_tail t ht0 ht1
      have h_sub : a n - b n =
          (t : ℂ) * (∑' m : ℕ, b (m + (n + 1)) * (t : ℂ) ^ m -
            ∑' m : ℕ, a (m + (n + 1)) * (t : ℂ) ^ m) := by
        linear_combination h_eq
      rw [h_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      refine mul_le_mul_of_nonneg_left ?_ ht0.le
      have h_norm_le : ‖(t : ℂ)‖ ≤ 1 := by
        simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0] using ht1.le
      have ha_tail : ‖∑' m : ℕ, a (m + (n + 1)) * (t : ℂ) ^ m‖ ≤ A := by
        have h_s1 : Summable (fun m : ℕ ↦ ‖a (m + (n + 1))‖) :=
          (summable_nat_add_iff (n + 1)).mpr ha
        have h_s2 : Summable (fun m : ℕ ↦ ‖a (m + (n + 1)) * (t : ℂ) ^ m‖) :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (fun m ↦ by
              rw [norm_mul, norm_pow]
              exact mul_le_of_le_one_right (norm_nonneg _)
                (pow_le_one₀ (norm_nonneg _) h_norm_le))
            h_s1
        calc
          ‖∑' m : ℕ, a (m + (n + 1)) * (t : ℂ) ^ m‖
            ≤ ∑' m : ℕ, ‖a (m + (n + 1)) * (t : ℂ) ^ m‖ := norm_tsum_le_tsum_norm h_s2
          _ ≤ ∑' m : ℕ, ‖a (m + (n + 1))‖ :=
            h_s2.tsum_le_tsum (fun m ↦ by
              rw [norm_mul, norm_pow]
              exact mul_le_of_le_one_right (norm_nonneg _)
                (pow_le_one₀ (norm_nonneg _) h_norm_le))
              h_s1
          _ ≤ ∑' k : ℕ, ‖a k‖ := by
            have h := (ha.sum_add_tsum_nat_add (n + 1)).symm
            have h0 : 0 ≤ ∑ k ∈ Finset.range (n + 1), ‖a k‖ :=
              Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
            linarith
      have hb_tail : ‖∑' m : ℕ, b (m + (n + 1)) * (t : ℂ) ^ m‖ ≤ B := by
        have h_s1 : Summable (fun m : ℕ ↦ ‖b (m + (n + 1))‖) :=
          (summable_nat_add_iff (n + 1)).mpr hb
        have h_s2 : Summable (fun m : ℕ ↦ ‖b (m + (n + 1)) * (t : ℂ) ^ m‖) :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (fun m ↦ by
              rw [norm_mul, norm_pow]
              exact mul_le_of_le_one_right (norm_nonneg _)
                (pow_le_one₀ (norm_nonneg _) h_norm_le))
            h_s1
        calc
          ‖∑' m : ℕ, b (m + (n + 1)) * (t : ℂ) ^ m‖
            ≤ ∑' m : ℕ, ‖b (m + (n + 1)) * (t : ℂ) ^ m‖ := norm_tsum_le_tsum_norm h_s2
          _ ≤ ∑' m : ℕ, ‖b (m + (n + 1))‖ :=
            h_s2.tsum_le_tsum (fun m ↦ by
              rw [norm_mul, norm_pow]
              exact mul_le_of_le_one_right (norm_nonneg _)
                (pow_le_one₀ (norm_nonneg _) h_norm_le))
              h_s1
          _ ≤ ∑' k : ℕ, ‖b k‖ := by
            have h := (hb.sum_add_tsum_nat_add (n + 1)).symm
            have h0 : 0 ≤ ∑ k ∈ Finset.range (n + 1), ‖b k‖ :=
              Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
            linarith
      exact (norm_sub_le _ _).trans ((add_le_add hb_tail ha_tail).trans_eq (add_comm B A))
    have hzero : ‖a n - b n‖ ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hAB : 0 ≤ A + B :=
        add_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)
      let t : ℝ := min (1 / 2) (‖a n - b n‖ / (2 * (A + B + 1)))
      have ht0 : 0 < t := lt_min (by norm_num) (div_pos hpos (by linarith))
      have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have h1 := h_diff t ht0 ht1
      have h2 : t * (A + B) ≤ (‖a n - b n‖ / (2 * (A + B + 1))) * (A + B) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hAB
      have h3 : (‖a n - b n‖ / (2 * (A + B + 1))) * (A + B) < ‖a n - b n‖ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

/-- A Mercer contraction kernel `K` with respect to `μ` is uniformly bounded on `(B ∩ μ.support)^2`
for every compact `B`. -/
theorem mercerKernel_compact_bound
    {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ} (hK : IsMercerContractionKernel μ K)
    {B : Set X} (hB : IsCompact B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ B ∩ μ.support, ∀ v ∈ B ∩ μ.support, ‖K u v‖ ≤ M := by
  let S : Set X := B ∩ μ.support
  have hS_comp : IsCompact S := hB.inter_right Measure.isClosed_support
  have hK_cont : ContinuousOn (fun x : X ↦ (K x x).re) μ.support :=
    Complex.continuous_re.comp_continuousOn <|
      (isMercerContractionKernel_iff.mp hK).2.1.comp
        (continuous_id.prodMk continuous_id).continuousOn fun x hx ↦ ⟨hx, hx⟩
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S, (K x x).re ≤ M := by
    by_cases hne : S.Nonempty
    · obtain ⟨x₀, _, hx₀⟩ := hS_comp.exists_isMaxOn hne (hK_cont.mono Set.inter_subset_right)
      exact ⟨max (K x₀ x₀).re 0, le_max_right _ _, fun x hx ↦ (hx₀ hx).trans (le_max_left _ _)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, le_rfl, fun x hx ↦ by simp [hne] at hx⟩
  refine ⟨M, hM0, fun u hu v hv ↦ ?_⟩
  have hcs := hK.norm_sq_le_re_diag_mul hu.2 hv.2
  have hsq : ‖K u v‖ ^ 2 ≤ M ^ 2 := by
    calc
      ‖K u v‖ ^ 2 ≤ (K u u).re * (K v v).re := hcs
      _ ≤ M * M := mul_le_mul (hM u hu) (hM v hv) (hK.re_diag_nonneg hv.2) hM0
      _ = M ^ 2 := (sq M).symm
  exact (abs_of_nonneg (norm_nonneg (K u v))) ▸
    (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg hM0)

/-- Almost every tuple `x : Fin k → X` under `μ^⊗k` lies in `(μ.support)^k`. -/
theorem ae_pi_mem_support {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [SecondCountableTopology X] {μ : Measure X} [SigmaFinite μ] (k : ℕ) :
    ∀ᵐ x : Fin k → X ∂(Measure.pi fun _ : Fin k ↦ μ), ∀ i : Fin k, x i ∈ μ.support := by
  rw [ae_all_iff]
  intro i
  have hpre : (fun x : Fin k → X ↦ x i) ⁻¹' (μ.support)ᶜ =
      Set.pi Set.univ (Function.update (fun _ ↦ Set.univ) i (μ.support)ᶜ) := by
    ext x
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro hx j
      by_cases hj : j = i
      · subst hj; simpa
      · simp [hj]
    · intro hx
      simpa using hx i
  have hnull : (Measure.pi fun _ : Fin k ↦ μ) {x : Fin k → X | ¬ x i ∈ μ.support} = 0 := by
    change (Measure.pi fun _ : Fin k ↦ μ) ((fun x : Fin k → X ↦ x i) ⁻¹' (μ.support)ᶜ) = 0
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [μ.measure_compl_support]
  exact ae_iff.mpr hnull

private noncomputable def truncSetLIntegralPC {X : Type u} [MeasurableSpace X] (B : Set X) :
    (q : ℕ) → ∀ {α : Type u}, (α × (Fin q → X) → ℝ≥0∞) → α × Measure X → ℝ≥0∞
  | 0, _, h, p => h (p.1, Fin.elim0)
  | q + 1, α, h, p =>
      {r : α × Measure X | r.2 B < ∞}.indicator
        (fun r ↦ ∫⁻ x in B, truncSetLIntegralPC B q
          (fun s : (α × X) × (Fin q → X) ↦ h (s.1.1, Fin.cons s.1.2 s.2))
          ((r.1, x), r.2) ∂r.2) p

private lemma measurable_truncSetLIntegralPC {X : Type u} [MeasurableSpace X]
    {B : Set X} (hB : MeasurableSet B) :
    ∀ (q : ℕ) {α : Type u} [MeasurableSpace α] {h : α × (Fin q → X) → ℝ≥0∞},
      Measurable h → Measurable (truncSetLIntegralPC B q h)
  | 0, α, _, h, hh => by
      change Measurable (h ∘ fun p : α × Measure X ↦ (p.1, Fin.elim0))
      exact hh.comp (measurable_fst.prodMk measurable_const)
  | q + 1, α, _, h, hh => by
      have hcons : Measurable fun p : X × (Fin q → X) ↦
          (Fin.cons p.1 p.2 : Fin (q + 1) → X) :=
        measurable_pi_iff.mpr (Fin.cases measurable_fst
          fun i ↦ (measurable_pi_apply i).comp measurable_snd)
      have hm_cons : Measurable fun s : (α × X) × (Fin q → X) ↦
          (s.1.1, (Fin.cons s.1.2 s.2 : Fin (q + 1) → X)) :=
        (measurable_fst.comp measurable_fst).prodMk
          (hcons.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hm_ih : Measurable (truncSetLIntegralPC B q
          (fun s : (α × X) × (Fin q → X) ↦ h (s.1.1, Fin.cons s.1.2 s.2))) :=
        measurable_truncSetLIntegralPC hB q (by simpa [Function.comp_def] using hh.comp hm_cons)
      change Measurable fun p : α × Measure X ↦
        {r : α × Measure X | r.2 B < ∞}.indicator
          (fun r ↦ ∫⁻ x in B, truncSetLIntegralPC B q
            (fun s : (α × X) × (Fin q → X) ↦ h (s.1.1, Fin.cons s.1.2 s.2))
            ((r.1, x), r.2) ∂r.2) p
      exact Measure.measurable_indicator_lt_top_setLIntegral_param hB
        (hm_ih.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)))

private noncomputable def iteratedLIntegralPC {X : Type*} [MeasurableSpace X] :
    (q : ℕ) → Measure X → ((Fin q → X) → ℝ≥0∞) → ℝ≥0∞
  | 0, _, g => g Fin.elim0
  | q + 1, ξ, g => ∫⁻ x, iteratedLIntegralPC q ξ (fun y ↦ g (Fin.cons x y)) ∂ξ

private lemma iteratedLIntegralPC_zero_fun {X : Type*} [MeasurableSpace X]
    (q : ℕ) (ξ : Measure X) :
    iteratedLIntegralPC q ξ (fun _ ↦ 0) = 0 := by
  induction q with
  | zero => rfl
  | succ q ih => simp [iteratedLIntegralPC, ih]

private lemma truncSetLIntegralPC_eq_iteratedLIntegralPC {X : Type u} [MeasurableSpace X]
    {B : Set X} (hB : MeasurableSet B) :
    ∀ (q : ℕ) {α : Type u} (h : α × (Fin q → X) → ℝ≥0∞)
      (_hsupp : ∀ a y, h (a, y) ≠ 0 → ∀ i, y i ∈ B) (a : α) (ξ : Measure X) (_hξ : ξ B < ∞),
      truncSetLIntegralPC B q h (a, ξ) = iteratedLIntegralPC q ξ (fun y ↦ h (a, y))
  | 0, _, _, _, _, _, _ => rfl
  | q + 1, α, h, hsupp, a, ξ, hξ => by
    dsimp only [truncSetLIntegralPC, iteratedLIntegralPC]
    rw [indicator_of_mem (show (a, ξ) ∈ {r : α × Measure X | r.2 B < ∞} from hξ)]
    have hsupp' : ∀ ax : α × X, ∀ y : Fin q → X,
        h (ax.1, Fin.cons ax.2 y) ≠ 0 → ∀ i, y i ∈ B :=
      fun ⟨a', x'⟩ y hne i ↦ hsupp a' (Fin.cons x' y) hne i.succ
    have hcongr : ∫⁻ x in B, truncSetLIntegralPC B q
          (fun s : (α × X) × (Fin q → X) ↦ h (s.1.1, Fin.cons s.1.2 s.2))
          ((a, x), ξ) ∂ξ =
        ∫⁻ x in B, iteratedLIntegralPC q ξ (fun y ↦ h (a, Fin.cons x y)) ∂ξ :=
      setLIntegral_congr_fun hB fun x _ ↦
        truncSetLIntegralPC_eq_iteratedLIntegralPC hB q
          (fun s ↦ h (s.1.1, Fin.cons s.1.2 s.2)) hsupp' (a, x) ξ hξ
    rw [hcongr, ← lintegral_indicator hB]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have hzero : (fun y : Fin q → X ↦ h (a, Fin.cons x y)) = fun _ ↦ 0 := by
        ext y; by_contra hne
        exact hx (hsupp a (Fin.cons x y) hne 0)
      rw [hzero, iteratedLIntegralPC_zero_fun]

private lemma factorialLIntegral_eq_iteratedLIntegralPC {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] :
    ∀ (q : ℕ) (ξ : Measure X) (f : (Fin q → X) → ℝ≥0∞),
      MeasureTheory.factorialLIntegral q ξ f =
        iteratedLIntegralPC q ξ ({y : Fin q → X | Function.Injective y}.indicator f)
  | 0, _, f => by
    simp only [MeasureTheory.factorialLIntegral_zero, iteratedLIntegralPC]
    rw [indicator_of_mem (Function.injective_of_subsingleton _)]
  | q + 1, ξ, f => by
    simp only [MeasureTheory.factorialLIntegral_succ, iteratedLIntegralPC]
    refine lintegral_congr fun x ↦ ?_
    rw [factorialLIntegral_eq_iteratedLIntegralPC q]
    suffices hgen : ∀ (m : ℕ) (η : Measure X) (g : (Fin m → X) → ℝ≥0∞),
        iteratedLIntegralPC m (η.restrict {x}ᶜ) g =
          iteratedLIntegralPC m η ({y : Fin m → X | ∀ i, y i ≠ x}.indicator g) by
      rw [hgen q ξ _]
      congr 1; ext y
      by_cases hy : Function.Injective (Fin.cons x y)
      · have hy' : (∀ i, y i ≠ x) ∧ Function.Injective y :=
          ⟨fun i hix ↦ absurd (Fin.succ_ne_zero i)
            (fun _ ↦ absurd (hy (by simpa using hix)) (Fin.succ_ne_zero i)),
            fun i j hij ↦ Fin.succ_inj.mp (hy (by simpa using hij))⟩
        simp [hy, hy'.1, hy'.2]
      · have hnot : ¬ ((∀ i, y i ≠ x) ∧ Function.Injective y) := by
          rintro ⟨h1, h2⟩
          refine hy (fun i j hij ↦ ?_)
          cases i using Fin.cases <;> cases j using Fin.cases
          · rfl
          · exact absurd hij.symm (h1 _)
          · exact absurd hij (h1 _)
          · exact congrArg Fin.succ (h2 hij)
        by_cases h1 : ∀ i, y i ≠ x
        · have h2 : ¬ Function.Injective y := fun h2' ↦ hnot ⟨h1, h2'⟩
          simp [hy, h1, h2]
        · simp [hy, h1]
    intro m η g
    induction m generalizing η with
    | zero =>
      simp only [iteratedLIntegralPC]
      rw [indicator_of_mem (fun i ↦ Fin.elim0 i)]
    | succ m ih =>
      simp only [iteratedLIntegralPC]
      rw [← lintegral_indicator (measurableSet_singleton x).compl]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z = x
      · subst hz
        simp only [mem_compl_iff, mem_singleton_iff, not_true_eq_false, not_false_eq_true,
          indicator_of_notMem]
        have hzero : (fun y : Fin m → X ↦
            ({w : Fin (m + 1) → X | ∀ i, w i ≠ z}.indicator g) (Fin.cons z y)) =
            fun _ ↦ 0 := by
          ext y
          rw [indicator_of_notMem (by intro h; exact absurd rfl (h 0))]
        rw [hzero, iteratedLIntegralPC_zero_fun]
      · have hz_mem : z ∈ ({x}ᶜ : Set X) := by simpa using hz
        rw [indicator_of_mem hz_mem, ih η (fun y ↦ g (Fin.cons z y))]
        congr 1; ext y
        by_cases hy : ∀ i : Fin m, y i ≠ x
        · have hy' : ∀ i : Fin (m + 1), (Fin.cons z y : Fin (m + 1) → X) i ≠ x := by
            intro i
            cases i using Fin.cases with
            | zero => exact hz
            | succ j => exact hy j
          simp [hy, hy']
        · have hnot : ¬ ∀ i : Fin (m + 1), (Fin.cons z y : Fin (m + 1) → X) i ≠ x := by
            intro h
            exact hy fun i ↦ by simpa using h i.succ
          simp [hy, hnot]

private lemma measurableSet_injective_finPC {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (q : ℕ) : MeasurableSet {y : Fin q → X | Function.Injective y} := by
  have heq : {y : Fin q → X | Function.Injective y} =
      ⋂ (i : Fin q), ⋂ (j : Fin q),
        if i = j then Set.univ else {y : Fin q → X | y i ≠ y j} := by
    ext y
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro hy i j
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte, mem_ofPred_eq]
        exact fun heq' ↦ hij (hy heq')
    · intro h i j hij
      by_contra hne
      have h' := h i j
      simp only [hne, ↓reduceIte, mem_ofPred_eq] at h'
      exact h' hij
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

/-- Measurability of `ω ↦ factorialLIntegral n ω.toMeasure f` on `PointConfig X` for measurable
`f` supported in `B^n` with `B` bounded measurable. -/
theorem measurable_factorialLIntegral_pointConfig_of_support_subset
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableEq X]
    {n : ℕ} {f : (Fin n → X) → ℝ≥0∞} (hf_meas : Measurable f) {B : Set X}
    (hBb : IsBounded B) (hBm : MeasurableSet B)
    (hf_supp : ∀ z : Fin n → X, f z ≠ 0 → ∀ k, z k ∈ B) :
    Measurable fun ω : PointConfig X ↦ MeasureTheory.factorialLIntegral n ω.toMeasure f := by
  let h₀ : (Fin 0 → X) × (Fin n → X) → ℝ≥0∞ :=
    fun p ↦ {y : Fin n → X | Function.Injective y}.indicator f p.2
  have hh₀_meas : Measurable h₀ :=
    (hf_meas.indicator (measurableSet_injective_finPC n)).comp measurable_snd
  have hh₀_supp : ∀ a : Fin 0 → X, ∀ y : Fin n → X, h₀ (a, y) ≠ 0 → ∀ k, y k ∈ B := by
    intro _ y hne
    by_cases hy : Function.Injective y
    · rw [show h₀ _ = f y from indicator_of_mem hy f] at hne
      exact hf_supp y hne
    · rw [show h₀ _ = 0 from indicator_of_notMem hy f] at hne
      exact False.elim (hne rfl)
  have htrunc_meas : Measurable (truncSetLIntegralPC B n h₀) :=
    measurable_truncSetLIntegralPC hBm n hh₀_meas
  have hcomp_meas : Measurable fun ω : PointConfig X ↦
      truncSetLIntegralPC B n h₀ (Fin.elim0, ω.toMeasure) :=
    htrunc_meas.comp (measurable_const.prodMk PointConfig.measurable_toMeasure)
  have heq : (fun ω : PointConfig X ↦ MeasureTheory.factorialLIntegral n ω.toMeasure f) =
      fun ω : PointConfig X ↦ truncSetLIntegralPC B n h₀ (Fin.elim0, ω.toMeasure) := by
    ext ω
    have hω_lt : ω.toMeasure B < ∞ := by
      rw [ω.toMeasure_apply hBm]
      exact ENat.toENNReal_lt_top.mpr (encard_lt_top_iff.mpr (ω.finite_inter hBb))
    rw [factorialLIntegral_eq_iteratedLIntegralPC,
      truncSetLIntegralPC_eq_iteratedLIntegralPC hBm n h₀ hh₀_supp Fin.elim0 ω.toMeasure hω_lt]
  rwa [heq]

/-- Measurability of `ω ↦ factorialIntegral n ω.toMeasure f` on `PointConfig X` for measurable
`f` supported in `B^n` with `B` bounded measurable. -/
theorem measurable_factorialIntegral_pointConfig_of_support_subset
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableEq X]
    {n : ℕ} {f : (Fin n → X) → ℝ} (hf_meas : Measurable f) {B : Set X}
    (hBb : IsBounded B) (hBm : MeasurableSet B)
    (hf_supp : ∀ z : Fin n → X, f z ≠ 0 → ∀ k, z k ∈ B) :
    Measurable fun ω : PointConfig X ↦ MeasureTheory.factorialIntegral n ω.toMeasure f := by
  have hm_pos := measurable_factorialLIntegral_pointConfig_of_support_subset
    hf_meas.ennreal_ofReal hBb hBm fun z hz ↦ hf_supp z (fun h0 ↦ hz (by simp [h0]))
  have hm_neg := measurable_factorialLIntegral_pointConfig_of_support_subset
    hf_meas.neg.ennreal_ofReal hBb hBm fun z hz ↦ hf_supp z (fun h0 ↦ hz (by simp [h0]))
  change Measurable fun ω : PointConfig X ↦
    (MeasureTheory.factorialLIntegral n ω.toMeasure (fun y ↦ ENNReal.ofReal (f y))).toReal -
      (MeasureTheory.factorialLIntegral n ω.toMeasure (fun y ↦ ENNReal.ofReal (-f y))).toReal
  exact hm_pos.ennreal_toReal.sub hm_neg.ennreal_toReal

/-- Measurability of `ω ↦ complexFactorialIntegral n ω.toMeasure ψ` on `PointConfig X` for
compactly supported measurable `ψ : (Fin n → X) → ℂ`. -/
theorem measurable_complexFactorialIntegral_pointConfig_pc
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableEq X]
    {n : ℕ} {ψ : (Fin n → X) → ℂ} (hψm : Measurable ψ) (hψs : HasCompactSupport ψ) :
    Measurable fun ω : PointConfig X ↦ complexFactorialIntegral n ω.toMeasure ψ := by
  let K₀ : Set X := ⋃ k : Fin n, (fun z : Fin n → X ↦ z k) '' tsupport ψ
  have hK₀_comp : IsCompact K₀ :=
    isCompact_iUnion fun k ↦ hψs.image (continuous_apply k)
  have hK₀_bdd : IsBounded K₀ := hK₀_comp.isBounded
  have hK₀_meas : MeasurableSet K₀ := hK₀_comp.measurableSet
  have hre_supp : ∀ z : Fin n → X, (ψ z).re ≠ 0 → ∀ k, z k ∈ K₀ := fun z hz k ↦
    mem_iUnion.mpr ⟨k, z, subset_tsupport ψ (fun h0 ↦ hz (by simp [h0])), rfl⟩
  have him_supp : ∀ z : Fin n → X, (ψ z).im ≠ 0 → ∀ k, z k ∈ K₀ := fun z hz k ↦
    mem_iUnion.mpr ⟨k, z, subset_tsupport ψ (fun h0 ↦ hz (by simp [h0])), rfl⟩
  have hm_re := measurable_factorialIntegral_pointConfig_of_support_subset
    (Complex.measurable_re.comp hψm) hK₀_bdd hK₀_meas hre_supp
  have hm_im := measurable_factorialIntegral_pointConfig_of_support_subset
    (Complex.measurable_im.comp hψm) hK₀_bdd hK₀_meas him_supp
  change Measurable fun ω : PointConfig X ↦
    ((MeasureTheory.factorialIntegral n ω.toMeasure (fun z ↦ (ψ z).re) : ℝ) : ℂ) +
      Complex.I * ((MeasureTheory.factorialIntegral n ω.toMeasure (fun z ↦ (ψ z).im) : ℝ) : ℂ)
  exact (Complex.measurable_ofReal.comp hm_re).add
    (measurable_const.mul (Complex.measurable_ofReal.comp hm_im))

/-- Diagonal `n`-point factorial moment identity for `soshnikovPointConfigLaw hK` evaluated on
product test functions `z ↦ ∏ i, h (z i)`. -/
theorem factorial_moment_diag_of_soshnikovPointConfigLaw
    {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableEq X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) {B : Set X} (hBc : IsCompact B)
    {h : X → ℝ} (hh_meas : Measurable h) (hh_bdd : ∃ C : ℝ, ∀ x, |h x| ≤ C)
    (hh_supp : Function.support h ⊆ B) (n : ℕ) :
    ((∫ ω : PointConfig X,
        MeasureTheory.factorialIntegral n ω.toMeasure (fun z : Fin n → X ↦ ∏ i, h (z i))
      ∂(soshnikovPointConfigLaw hK) : ℝ) : ℂ) =
      ∫ x : Fin n → X,
        (∏ i : Fin n, (h (x i) : ℂ)) * (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det
        ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  obtain ⟨C₀, hC₀⟩ := hh_bdd
  let C := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right C₀ 0
  have hC (x : X) : |h x| ≤ C := (hC₀ x).trans (le_max_left C₀ 0)
  have hBb : IsBounded B := hBc.isBounded
  have hBm : MeasurableSet B := hBc.isClosed.measurableSet
  have : IsProbabilityMeasure (soshnikovPointConfigLaw hK) :=
    isProbabilityMeasure_soshnikovPointConfigLaw hK
  let P := soshnikovPointConfigLaw hK
  let a : ℕ → ℂ := fun k ↦ ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
    ((∫ ω : PointConfig X,
        MeasureTheory.factorialIntegral k ω.toMeasure (fun z : Fin k → X ↦ ∏ i, h (z i))
      ∂P : ℝ) : ℂ)
  let b : ℕ → ℂ := fun k ↦ ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
    ∫ x : Fin k → X,
      (∏ i : Fin k, (h (x i) : ℂ)) * (Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det
      ∂(Measure.pi fun _ : Fin k ↦ μ)
  have h_fact_int (k : ℕ) :
      Integrable (fun ω : PointConfig X ↦
        MeasureTheory.factorialIntegral k ω.toMeasure (fun z : Fin k → X ↦ ∏ i, h (z i))) P := by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hsupp : ∀ z : Fin k → X, (∏ i, h (z i)) ≠ 0 → ∀ i, z i ∈ B := fun z hz i ↦
        hh_supp (Function.mem_support.mpr fun h0 ↦ hz (Finset.prod_eq_zero (Finset.mem_univ i) h0))
      have hm := measurable_factorialIntegral_pointConfig_of_support_subset
        (Finset.univ.measurable_prod fun i _ ↦ hh_meas.comp (measurable_pi_apply i))
        hBb hBm hsupp
      have hpow_int := integrable_ncard_pow_soshnikovPointConfigLaw hK hBb hBm k
      refine Integrable.mono' (hpow_int.const_mul (C ^ k)) hm.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      have hf_supp : ∀ z : Fin k → X, (∃ i, z i ∉ B) → (∏ i, h (z i)) = 0 := by
        rintro z ⟨i, hi⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          (Function.notMem_support.mp fun hs ↦ hi (hh_supp hs))
      rw [factorialIntegral_eq_sum_emb_of_support_subset k ω hBb hBm _ hf_supp, Real.norm_eq_abs]
      calc
        |∑ e : Fin k ↪ (ω.finite_inter hBb).toFinset, ∏ i : Fin k, h (e i).1|
          ≤ ∑ e : Fin k ↪ (ω.finite_inter hBb).toFinset, |∏ i : Fin k, h (e i).1| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e : Fin k ↪ (ω.finite_inter hBb).toFinset, C ^ k := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            rw [Finset.abs_prod]
            exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
              (fun i _ ↦ hC (e i).1)).trans_eq (by simp)
        _ = (Fintype.card (Fin k ↪ (ω.finite_inter hBb).toFinset) : ℝ) * C ^ k := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((ω.finite_inter hBb).toFinset.card : ℝ) ^ k) * C ^ k := by
            gcongr
            rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
            exact_mod_cast Nat.descFactorial_le_pow _ _
        _ = C ^ k * ((ω.pts ∩ B).ncard : ℝ) ^ k := by
            rw [mul_comm, Set.ncard_eq_toFinset_card (ω.pts ∩ B) (ω.finite_inter hBb)]
  have ha_bound (k : ℕ) :
      ‖a k‖ ≤ (C ^ k / (k.factorial : ℝ)) *
        ∫ ω : PointConfig X, ((ω.pts ∩ B).ncard : ℝ) ^ k ∂P := by
    have hf_supp : ∀ z : Fin k → X, (∃ i, z i ∉ B) → (∏ i, h (z i)) = 0 := by
      rintro z ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Function.notMem_support.mp fun hs ↦ hi (hh_supp hs))
    have hpt (ω : PointConfig X) :
        |MeasureTheory.factorialIntegral k ω.toMeasure (fun z : Fin k → X ↦ ∏ i, h (z i))| ≤
          C ^ k * ((ω.pts ∩ B).ncard : ℝ) ^ k := by
      by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [factorialIntegral_eq_sum_emb_of_support_subset k ω hBb hBm _ hf_supp]
        calc
          |∑ e : Fin k ↪ (ω.finite_inter hBb).toFinset, ∏ i : Fin k, h (e i).1|
            ≤ ∑ e : Fin k ↪ (ω.finite_inter hBb).toFinset, |∏ i : Fin k, h (e i).1| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _e : Fin k ↪ (ω.finite_inter hBb).toFinset, C ^ k := by
              refine Finset.sum_le_sum fun e _ ↦ ?_
              rw [Finset.abs_prod]
              exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
                (fun i _ ↦ hC (e i).1)).trans_eq (by simp)
          _ = (Fintype.card (Fin k ↪ (ω.finite_inter hBb).toFinset) : ℝ) * C ^ k := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (((ω.finite_inter hBb).toFinset.card : ℝ) ^ k) * C ^ k := by
              gcongr
              rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
              exact_mod_cast Nat.descFactorial_le_pow _ _
          _ = C ^ k * ((ω.pts ∩ B).ncard : ℝ) ^ k := by
              rw [mul_comm, Set.ncard_eq_toFinset_card (ω.pts ∩ B) (ω.finite_inter hBb)]
    dsimp only [a]
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs]
    have hint_le : |∫ ω, MeasureTheory.factorialIntegral k ω.toMeasure
        (fun z : Fin k → X ↦ ∏ i, h (z i)) ∂P| ≤
        ∫ ω, C ^ k * ((ω.pts ∩ B).ncard : ℝ) ^ k ∂P :=
      (abs_integral_le_integral_abs).trans
        (integral_mono (h_fact_int k).abs
          ((integrable_ncard_pow_soshnikovPointConfigLaw hK hBb hBm k).const_mul _) hpt)
    rw [integral_const_mul] at hint_le
    calc
      1 / (k.factorial : ℝ) * |∫ ω, MeasureTheory.factorialIntegral k ω.toMeasure
          (fun z : Fin k → X ↦ ∏ i, h (z i)) ∂P|
        ≤ (1 / (k.factorial : ℝ)) * (C ^ k * ∫ ω, ((ω.pts ∩ B).ncard : ℝ) ^ k ∂P) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (C ^ k / (k.factorial : ℝ)) * ∫ ω, ((ω.pts ∩ B).ncard : ℝ) ^ k ∂P := by ring
  have ha_sum : Summable (fun k ↦ ‖a k‖) := by
    have hexp := integrable_exp_mul_ncard_soshnikovPointConfigLaw hK hBb hBm C
    have h_tsum : Summable (fun k : ℕ ↦
        (C ^ k / (k.factorial : ℝ)) * ∫ ω : PointConfig X, ((ω.pts ∩ B).ncard : ℝ) ^ k ∂P) := by
      have heq_f (k : ℕ) :
          (C ^ k / (k.factorial : ℝ)) * ∫ ω : PointConfig X, ((ω.pts ∩ B).ncard : ℝ) ^ k ∂P =
            ∫ ω : PointConfig X, (C * ((ω.pts ∩ B).ncard : ℝ)) ^ k / (k.factorial : ℝ) ∂P := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        ring
      simp_rw [heq_f]
      refine summable_of_sum_range_le
        (c := ∫ ω : PointConfig X, Real.exp (C * ((ω.pts ∩ B).ncard : ℝ)) ∂P)
        (fun k ↦ integral_nonneg fun _ ↦ by positivity) fun N ↦ ?_
      have hterm_int (k : ℕ) : Integrable
          (fun ω : PointConfig X ↦ (C * ((ω.pts ∩ B).ncard : ℝ)) ^ k / (k.factorial : ℝ)) P := by
        have h_eq : (fun ω : PointConfig X ↦ (C * ((ω.pts ∩ B).ncard : ℝ)) ^ k /
              (k.factorial : ℝ)) =
            fun ω ↦ (C ^ k / (k.factorial : ℝ)) * ((ω.pts ∩ B).ncard : ℝ) ^ k := by
          ext ω; rw [mul_pow, div_mul_eq_mul_div]
        rw [h_eq]
        exact (integrable_ncard_pow_soshnikovPointConfigLaw hK hBb hBm k).const_mul _
      rw [← integral_finsetSum _ fun k _ ↦ hterm_int k]
      refine integral_mono (integrable_finsetSum _ fun k _ ↦ hterm_int k) hexp fun ω ↦ ?_
      exact Real.sum_le_exp_of_nonneg (mul_nonneg hC0 (Nat.cast_nonneg _)) N
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ha_bound h_tsum
  obtain ⟨M, hM0, hM⟩ := mercerKernel_compact_bound hK hBc
  classical
  let K' : X → X → ℂ :=
    fun u v ↦ if u ∈ B ∩ μ.support ∧ v ∈ B ∩ μ.support then K u v else 0
  have hK'_meas : Measurable (Function.uncurry K') := by
    have hS_meas : MeasurableSet (B ∩ μ.support) :=
      hBm.inter Measure.isClosed_support.measurableSet
    have hprod_meas : MeasurableSet ((B ∩ μ.support) ×ˢ (B ∩ μ.support)) := hS_meas.prod hS_meas
    change Measurable (fun p : X × X ↦ if p ∈ (B ∩ μ.support) ×ˢ (B ∩ μ.support) then
      Function.uncurry K p else 0)
    exact Measurable.ite hprod_meas (isMercerContractionKernel_iff.mp hK).1 measurable_const
  let w₁ : X → ℝ := B.indicator (fun _ ↦ C * M)
  let w₂ : X → ℝ := B.indicator (fun _ ↦ 1)
  have hw₁_nn : ∀ u, 0 ≤ w₁ u := fun u ↦ indicator_nonneg (fun _ _ ↦ by positivity) u
  have hw₂_nn : ∀ v, 0 ≤ w₂ v := fun v ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) v
  have hB_fin : μ B < ∞ := hBc.measure_lt_top
  have hw_int : Integrable (fun u ↦ w₁ u * w₂ u) μ := by
    have heq : (fun u ↦ w₁ u * w₂ u) = B.indicator (fun _ ↦ C * M) := by
      ext u; by_cases hu : u ∈ B <;> simp [w₁, w₂, hu]
    rw [heq]
    exact (integrableOn_const hB_fin.ne).integrable_indicator hBm
  have hK'_bound : ∀ u v, ‖(h u : ℂ) * K' u v‖ ≤ w₁ u * w₂ v := by
    intro u v
    by_cases hu : u ∈ B ∩ μ.support
    · by_cases hv : v ∈ B ∩ μ.support
      · simp only [K', hu, hv, and_self, ↓reduceIte, w₁, w₂, indicator_of_mem hu.1,
          indicator_of_mem hv.1, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hC u) (hM u hu v hv) (norm_nonneg _) hC0
      · have h0 : K' u v = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h.2 hv
        rw [h0, mul_zero, norm_zero]
        exact mul_nonneg (hw₁_nn u) (hw₂_nn v)
    · have h0 : K' u v = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h.1 hu
      rw [h0, mul_zero, norm_zero]
      exact mul_nonneg (hw₁_nn u) (hw₂_nn v)
  have hK'_eq (t : ℝ) :
      measureFredholmDetC μ (fun u v ↦ ((t * h u : ℝ) : ℂ) * K u v) =
        measureFredholmDetC μ (fun u v ↦ ((t * h u : ℝ) : ℂ) * K' u v) := by
    simp only [measureFredholmDetC_def, measureFredholmTermC_def]
    refine tsum_congr fun k ↦ ?_
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_pi_mem_support (μ := μ) k] with x hx
    by_cases hall : ∀ i : Fin k, x i ∈ B
    · refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
      simp [K', hall i, hx i, hall j, hx j]
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have h0 : h (x i₀) = 0 := Function.notMem_support.mp fun hs ↦ hi₀ (hh_supp hs)
      have hdet1 :
          (Matrix.of fun i j : Fin k ↦ ((t * h (x i) : ℝ) : ℂ) * K (x i) (x j)).det = 0 :=
        Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦ by simp [h0]
      have hdet2 :
          (Matrix.of fun i j : Fin k ↦ ((t * h (x i) : ℝ) : ℂ) * K' (x i) (x j)).det = 0 :=
        Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦ by simp [h0]
      rw [hdet1, hdet2]
  have hb_eq (k : ℕ) :
      b k = ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
        ∫ x : Fin k → X,
          (∏ i : Fin k, (h (x i) : ℂ)) * (Matrix.of fun i j : Fin k ↦ K' (x i) (x j)).det
          ∂(Measure.pi fun _ : Fin k ↦ μ) := by
    dsimp only [b]; congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_pi_mem_support (μ := μ) k] with x hx
    by_cases hall : ∀ i : Fin k, x i ∈ B
    · congr 1
      refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
      simp [K', hall i, hx i, hall j, hx j]
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have h0 : h (x i₀) = 0 := Function.notMem_support.mp fun hs ↦ hi₀ (hh_supp hs)
      simp [Finset.prod_eq_zero (Finset.mem_univ i₀), h0]
  have hb_sum : Summable (fun k ↦ ‖b k‖) := by
    have hKm : Measurable (Function.uncurry (fun u v : X ↦ (h u : ℂ) * K' u v)) :=
      (Complex.measurable_ofReal.comp hh_meas).comp measurable_fst |>.mul hK'_meas
    have h_had := fun k ↦ norm_measureFredholmTermC_le hKm hw₁_nn hw₂_nn hK'_bound hw_int k
    have h_maj : Summable (fun k : ℕ ↦
        |∫ x, w₁ x * w₂ x ∂μ| ^ k * (k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ)) :=
      summable_pow_mul_rpow_div_factorial _
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h_maj
    rw [hb_eq k]
    have hdet_eq (x : Fin k → X) :
        (∏ i : Fin k, (h (x i) : ℂ)) * (Matrix.of fun i j : Fin k ↦ K' (x i) (x j)).det =
          (Matrix.of fun i j : Fin k ↦ (h (x i) : ℂ) * K' (x i) (x j)).det := by
      have hmat : (Matrix.of fun i j : Fin k ↦ (h (x i) : ℂ) * K' (x i) (x j)) =
          Matrix.diagonal (fun i : Fin k ↦ (h (x i) : ℂ)) *
            Matrix.of (fun i j : Fin k ↦ K' (x i) (x j)) := by
        ext i j; simp [Matrix.mul_apply, Matrix.diagonal]
      rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
    simp_rw [hdet_eq]
    rw [← measureFredholmTermC_def μ (fun u v ↦ (h u : ℂ) * K' u v) k]
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
    have h_nn : 0 ≤ ∫ x, w₁ x * w₂ x ∂μ :=
      integral_nonneg fun x ↦ mul_nonneg (hw₁_nn x) (hw₂_nn x)
    calc
      1 / (k.factorial : ℝ) * ‖measureFredholmTermC μ (fun u v ↦ (h u : ℂ) * K' u v) k‖
        ≤ 1 / (k.factorial : ℝ) * ((k : ℝ) ^ ((k : ℝ) / 2) * (∫ x, w₁ x * w₂ x ∂μ) ^ k) :=
          mul_le_mul_of_nonneg_left (h_had k) (by positivity)
      _ = |∫ x, w₁ x * w₂ x ∂μ| ^ k * (k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ) := by
          rw [abs_of_nonneg h_nn]; ring
  have h_series_eq (t : ℝ) (ht : |t| ≤ 1) :
      ∑' k : ℕ, a k * (t : ℂ) ^ k = ∑' k : ℕ, b k * (t : ℂ) ^ k := by
    let g : X → ℝ := fun x ↦ t * h x
    have hg_meas : Measurable g := measurable_const.mul hh_meas
    have hg_bdd : ∃ C', ∀ x, |g x| ≤ C' := ⟨|t| * C, fun x ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg t)⟩
    have hg_supp : Function.support g ⊆ B := fun x hx ↦
      hh_supp (Function.mem_support.mpr fun h0 ↦ hx (by simp [g, h0]))
    have hbdd : IsBounded (Function.support g) := hBb.subset hg_supp
    have hpgf := (soshnikovPointConfigLaw_pgf hK hg_meas hg_bdd hbdd).2
    have h_norm_le : ‖(t : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using ht
    have ha_sum_t : Summable (fun k : ℕ ↦ a k * (t : ℂ) ^ k) :=
      Summable.of_norm_bounded ha_sum fun k ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h_norm_le)
    have hlhs : ((∫ ω : PointConfig X,
          ∏ x ∈ (ω.finite_inter hbdd).toFinset, (1 - g x) ∂P : ℝ) : ℂ) =
        ∑' k : ℕ, a k * (t : ℂ) ^ k := by
      have hprod_eq (ω : PointConfig X) :
          ∏ x ∈ (ω.finite_inter hbdd).toFinset, (1 - g x) =
            ∏ x ∈ (ω.finite_inter hBb).toFinset, (1 - t * h x) :=
        (prod_one_sub_eq_of_support_subset_pc ω hbdd hBb hg_supp).symm
      simp_rw [hprod_eq, prod_one_sub_mul_eq_tsum_factorialIntegral _ hBb hBm hh_supp t]
      let F : ℕ → PointConfig X → ℝ := fun k ω ↦
        ((-1 : ℝ) ^ k / (k.factorial : ℝ) *
          MeasureTheory.factorialIntegral k ω.toMeasure (fun z : Fin k → X ↦ ∏ i, h (z i))) *
          t ^ k
      have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) P :=
        ((h_fact_int k).aestronglyMeasurable.const_mul _).mul_const _
      have hF_norm_sum : (∑' k : ℕ, ∫⁻ ω : PointConfig X, ‖F k ω‖ₑ ∂P) ≠ ⊤ := by
        have hexp := integrable_exp_mul_ncard_soshnikovPointConfigLaw hK hBb hBm (C * |t|)
        have hle (k : ℕ) (ω : PointConfig X) :
            ‖F k ω‖ₑ ≤ ENNReal.ofReal ((C * |t| * ((ω.pts ∩ B).ncard : ℝ)) ^ k /
              (k.factorial : ℝ)) := by
          have hf_supp : ∀ z : Fin k → X, (∃ i, z i ∉ B) → (∏ i : Fin k, h (z i)) = 0 := by
            rintro z ⟨i, hi⟩
            exact Finset.prod_eq_zero (Finset.mem_univ i)
              (Function.notMem_support.mp fun hs ↦ hi (hh_supp hs))
          have hbound : ‖F k ω‖ ≤ (C * |t| * ((ω.pts ∩ B).ncard : ℝ)) ^ k / (k.factorial : ℝ) := by
            dsimp only [F]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one,
              one_pow, Nat.abs_cast, abs_pow]
            by_cases hk0 : k = 0
            · subst hk0; simp
            · rw [factorialIntegral_eq_sum_emb_of_support_subset k ω hBb hBm _ hf_supp]
              have h_emb : |∑ e : Fin k ↪ (ω.finite_inter hBb).toFinset, ∏ i : Fin k, h (e i).1| ≤
                  C ^ k * ((ω.pts ∩ B).ncard : ℝ) ^ k := by
                calc
                  |∑ e : Fin k ↪ (ω.finite_inter hBb).toFinset, ∏ i : Fin k, h (e i).1|
                    ≤ ∑ e : Fin k ↪ (ω.finite_inter hBb).toFinset, |∏ i : Fin k, h (e i).1| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ _e : Fin k ↪ (ω.finite_inter hBb).toFinset, C ^ k := by
                      refine Finset.sum_le_sum fun e _ ↦ ?_
                      rw [Finset.abs_prod]
                      exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
                        (fun i _ ↦ hC (e i).1)).trans_eq (by simp)
                  _ ≤ ((ω.pts ∩ B).ncard : ℝ) ^ k * C ^ k := by
                      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                      gcongr
                      rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin,
                        Set.ncard_eq_toFinset_card (ω.pts ∩ B) (ω.finite_inter hBb)]
                      exact_mod_cast Nat.descFactorial_le_pow _ _
                  _ = C ^ k * ((ω.pts ∩ B).ncard : ℝ) ^ k := mul_comm _ _
              calc
                1 / (k.factorial : ℝ) *
                    |∑ e : Fin k ↪ (ω.finite_inter hBb).toFinset, ∏ i : Fin k, h (e i).1| *
                    |t| ^ k
                  ≤ 1 / (k.factorial : ℝ) * (C ^ k * ((ω.pts ∩ B).ncard : ℝ) ^ k) * |t| ^ k := by
                    gcongr
                _ = (C * |t| * ((ω.pts ∩ B).ncard : ℝ)) ^ k / (k.factorial : ℝ) := by
                    rw [mul_pow, mul_pow]; ring
          simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hbound
        have hsum_le : ∑' k : ℕ, ∫⁻ ω : PointConfig X, ‖F k ω‖ₑ ∂P ≤
            ∫⁻ ω : PointConfig X,
              ENNReal.ofReal (Real.exp (C * |t| * ((ω.pts ∩ B).ncard : ℝ))) ∂P := by
          calc
            ∑' k : ℕ, ∫⁻ ω, ‖F k ω‖ₑ ∂P
              ≤ ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal
                  ((C * |t| * ((ω.pts ∩ B).ncard : ℝ)) ^ k / (k.factorial : ℝ)) ∂P :=
                _root_.tsum_le_tsum (fun k ↦ lintegral_mono (hle k))
            _ = ∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal
                  ((C * |t| * ((ω.pts ∩ B).ncard : ℝ)) ^ k / (k.factorial : ℝ)) ∂P := by
                refine (lintegral_tsum fun k ↦ ?_).symm
                have hm_nc : Measurable (fun ω : PointConfig X ↦ ((ω.pts ∩ B).ncard : ℝ)) :=
                  measurable_from_top.comp (measurable_ncard_inter_of_isBounded hBb hBm)
                exact ((hm_nc.const_mul (C * |t|)).pow_const k |>.div_const _).ennreal_ofReal
                  |>.aemeasurable
            _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (C * |t| * ((ω.pts ∩ B).ncard : ℝ))) ∂P := by
                refine lintegral_congr fun ω ↦ ?_
                have h_sum_real : HasSum (fun k : ℕ ↦
                    (C * |t| * ((ω.pts ∩ B).ncard : ℝ)) ^ k / (k.factorial : ℝ))
                    (Real.exp (C * |t| * ((ω.pts ∩ B).ncard : ℝ))) := by
                  rw [Real.exp_eq_exp_ℝ]
                  simpa [div_eq_mul_inv, mul_comm] using
                    (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ)
                      (C * |t| * ((ω.pts ∩ B).ncard : ℝ)))
                rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) h_sum_real.summable,
                  h_sum_real.tsum_eq]
        exact (lt_of_le_of_lt hsum_le hexp.lintegral_lt_top).ne
      rw [integral_tsum hF_meas hF_norm_sum]
      have ha_re (k : ℕ) : (a k * (t : ℂ) ^ k).re = ∫ ω : PointConfig X, F k ω ∂P := by
        dsimp only [a, F]
        rw [integral_mul_const, integral_const_mul]
        have heq : ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
            ((∫ ω : PointConfig X, MeasureTheory.factorialIntegral k ω.toMeasure
                (fun z : Fin k → X ↦ ∏ i, h (z i)) ∂P : ℝ) : ℂ) * (t : ℂ) ^ k =
            (((((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
              ∫ ω : PointConfig X, MeasureTheory.factorialIntegral k ω.toMeasure
                (fun z : Fin k → X ↦ ∏ i, h (z i)) ∂P) * t ^ k : ℝ) : ℂ) := by
          push_cast; rfl
        rw [heq, Complex.ofReal_re]
      have h_real_sum : Summable (fun k : ℕ ↦ ∫ ω : PointConfig X, F k ω ∂P) :=
        (Complex.reCLM.summable ha_sum_t).congr ha_re
      exact (Complex.ofRealCLM.map_tsum h_real_sum).trans (tsum_congr fun k ↦ by
        dsimp only [F, a]
        rw [Complex.ofRealCLM_apply, integral_mul_const, integral_const_mul]
        push_cast; rfl)
    have hrhs : measureFredholmDetC μ (fun u v ↦ (g u : ℂ) * K u v) =
        ∑' k : ℕ, b k * (t : ℂ) ^ k := by
      have hg_eq : (fun u v ↦ (g u : ℂ) * K u v) =
          fun u v ↦ ((t * h u : ℝ) : ℂ) * K u v := rfl
      rw [hg_eq, hK'_eq t, measureFredholmDetC_def]
      refine tsum_congr fun k ↦ ?_
      rw [hb_eq k, measureFredholmTermC_def]
      have hdet_eq (x : Fin k → X) :
          (Matrix.of fun i j : Fin k ↦ ((t * h (x i) : ℝ) : ℂ) * K' (x i) (x j)).det =
            (t : ℂ) ^ k *
              ((∏ i : Fin k, (h (x i) : ℂ)) *
                (Matrix.of fun i j : Fin k ↦ K' (x i) (x j)).det) := by
        have hmat : (Matrix.of fun i j : Fin k ↦ ((t * h (x i) : ℝ) : ℂ) * K' (x i) (x j)) =
            Matrix.diagonal (fun i : Fin k ↦ (t : ℂ) * (h (x i) : ℂ)) *
              Matrix.of (fun i j : Fin k ↦ K' (x i) (x j)) := by
          ext i j; simp [Matrix.mul_apply, Matrix.diagonal]
        rw [hmat, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_fin, mul_assoc]
      simp_rw [hdet_eq, integral_const_mul]
      ring
    rw [← hlhs, hpgf, hrhs]
  have h_coeff := tsum_mul_pow_eq_coeff ha_sum hb_sum h_series_eq n
  dsimp only [a, b] at h_coeff
  have h_pre_ne : (-1 : ℂ) ^ n / (n.factorial : ℂ) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  exact mul_left_cancel₀ h_pre_ne h_coeff

end Papers.arxiv_2407_14168
