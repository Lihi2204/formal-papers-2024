module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kiwerski, Paweł Kolwicz, "Direct
   sums and abstract Kadets--Klee properties", arXiv:2411.09430,
   https://arxiv.org/abs/2411.09430, DOI: https://doi.org/10.1016/j.bulsci.2025.103587. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2411_09430.BanachFunctionSpaces

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Order-Ideal Weak Topologies on Direct Sums of Banach Function Spaces

Section 4.c (`main.tex` lines 1817--1907) of `arXiv:2411.09430`: order ideals in `X^×`,
simple-function closures `funSimpleClosure` (`Λ_{X^×}`), `seqSimpleClosure` (`Λ_{E^×}`), and
`directSumCoordSimpleClosure` (`Λ^⊕_{𝔛^×}`), weak order-ideal topologies `σ(X, 𝓙)`, Lemma 4.c.2
for `σ(𝔛, 𝔛^×)`, §4.c errata counterexamples (`errata_directSum_not_mem_indicator`,
`errata_directSum_not_exists_integral_le`, `errata_lemma_4_c_2_funSimpleClosure_counterexample`),
and sharp repairs.

## Source correspondence

- `main.tex` §4.c (lines 1817--1907).

## Formalization notes

- `main.tex` lines 1807--1815: `(⨁_γ X_γ)_E` on `(Δ, m)` need not satisfy global (P4) or (P5)
  when `m(Δ) < ∞` (`errata_directSum_not_mem_indicator`,
  `errata_directSum_not_exists_integral_le`).
- `main.tex` line 1854 (Lemma 4.c.2): `σ(𝔛, Λ_{𝔛^×})` is NOT `⊕`-compatible in general
  (`errata_lemma_4_c_2_funSimpleClosure_counterexample`); sharp repairs hold for `Λ^⊕_{𝔛^×}`,
  when `Λ_{E^×} = E^×`, and wrt `σ(E, E^×)`.
-/

public noncomputable section
namespace Papers.arxiv_2411_09430
open Filter MeasureTheory Metric TopologicalSpace Topology
open Set hiding ext
open scoped ENNReal NNReal

/-! ### 1. Order Ideals and Simple-Function Closures -/

/-- An order ideal submodule `𝓙 ⊆ X^×` (solid under a.e. modulus domination). -/
def IsOrderIdealSubmodule {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {V : Type*}
    (eval : V → Ω → ℝ) (J : Submodule ℝ (FunctionKotheDualOn μ eval)) : Prop :=
  ∀ ⦃g h : FunctionKotheDualOn μ eval⦄, g ∈ J → (∀ᵐ ω ∂μ, |h ω| ≤ |g ω|) → h ∈ J
/-- Simple functions in `FunctionKotheDualOn μ eval` supported on finite-measure sets. -/
def funSimpleSubmodule {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {V : Type*}
    (eval : V → Ω → ℝ) : Submodule ℝ (FunctionKotheDualOn μ eval) :=
  Submodule.span ℝ { g : FunctionKotheDualOn μ eval |
    ∃ s : Set Ω, MeasurableSet s ∧ μ s < ∞ ∧ (g : Ω → ℝ) =ᵐ[μ] s.indicator 1 }
/-- Norm closure `Λ_{X^×}` of simple functions in `FunctionKotheDualOn μ eval`. -/
def funSimpleClosure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {V : Type*}
    (eval : V → Ω → ℝ) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [IsKotheFunctionSpaceOn μ V eval] [HasFullSupportOn μ eval] :
    Submodule ℝ (FunctionKotheDualOn μ eval) :=
  (funSimpleSubmodule μ eval).topologicalClosure
/-- Norm closure `Λ_{X^×}` on a concrete Banach function space `X`. -/
abbrev funBfsSimpleClosure (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [CoeFun X (fun _ ↦ Ω → ℝ)]
    [IsBanachFunctionSpace Ω μ X] [SigmaFinite μ] : Submodule ℝ (FunctionKotheDual Ω μ X) :=
  funSimpleClosure μ (fun x : X ↦ ⇑x)
/-- Submodule of finitely supported scalar sequences in `KotheDual Γ E`. -/
def seqSimpleSubmodule (Γ E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E] : Submodule ℝ (KotheDual Γ E) :=
  Submodule.span ℝ { φ : KotheDual Γ E | ∃ F : Finset Γ, ∀ γ, φ γ = (F : Set Γ).indicator 1 γ }
/-- Norm closure `Λ_{E^×}` of finitely supported sequences in `KotheDual Γ E`. -/
def seqSimpleClosure (Γ E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E] : Submodule ℝ (KotheDual Γ E) :=
  (seqSimpleSubmodule Γ E).topologicalClosure

/-- The full Köthe dual `⊤` is an order ideal submodule. -/
theorem isOrderIdealSubmodule_top {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {V : Type*}
    (eval : V → Ω → ℝ) : IsOrderIdealSubmodule μ eval ⊤ :=
  fun _ _ _ _ ↦ trivial

section FunSimpleIdealHelpers
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {eval : V → Ω → ℝ}
  [IsKotheFunctionSpaceOn μ V eval]

private def dualOfDominated (u : FunctionKotheDualOn μ eval) (w : Ω → ℝ)
    (hwm : AEStronglyMeasurable w μ) (hwle : ∀ᵐ ω ∂μ, |w ω| ≤ |u ω|) :
    FunctionKotheDualOn μ eval :=
  ⟨AEEqFun.mk w hwm, fun f ↦
    (u.integrable_mul f).mono
      ((AEEqFun.mk w hwm).aestronglyMeasurable.mul
        (IsKotheFunctionSpaceOn.aestronglyMeasurable f))
      (by
        filter_upwards [AEEqFun.coeFn_mk w hwm, hwle] with ω hω hleω
        rw [Real.norm_eq_abs, Real.norm_eq_abs, hω, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right hleω (abs_nonneg _))⟩

private lemma dualOfDominated_ae (u : FunctionKotheDualOn μ eval) (w : Ω → ℝ)
    (hwm : AEStronglyMeasurable w μ) (hwle : ∀ᵐ ω ∂μ, |w ω| ≤ |u ω|) :
    (dualOfDominated u w hwm hwle : Ω → ℝ) =ᵐ[μ] w :=
  AEEqFun.coeFn_mk w hwm

private lemma funKotheDual_norm_le_of_ae_abs_le [HasFullSupportOn μ eval]
    {f₁ f₂ : FunctionKotheDualOn μ eval} (hle : ∀ᵐ ω ∂μ, |f₁ ω| ≤ |f₂ ω|) : ‖f₁‖ ≤ ‖f₂‖ := by
  rw [FunctionKotheDualOn.norm_def]
  refine csSup_le ⟨0, 0, by simp, (integral_eq_zero_of_ae <|
    (kotheFun_ae_zero (μ := μ) eval).mono fun _ h ↦ by simp [h]).symm⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  have hint : ∀ᵐ ω ∂μ, |f₁ ω * eval v ω| ≤ |f₂ ω * eval v ω| :=
    hle.mono fun ω hω ↦ by rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right hω (abs_nonneg _)
  exact (integral_mono_ae (f₁.integrable_mul v).abs (f₂.integrable_mul v).abs hint).trans
    ((integral_abs_mul_le_norm_funKotheDual f₂ v).trans
      (mul_le_of_le_one_right (norm_nonneg f₂) hv))

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [IsKotheFunctionSpaceOn μ V eval] in
private lemma funKotheDual_coe_sum {ι : Type*} (s : Finset ι)
    (f : ι → FunctionKotheDualOn μ eval) :
    (⇑(∑ i ∈ s, f i) : Ω → ℝ) =ᵐ[μ] fun ω ↦ ∑ i ∈ s, f i ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (FunctionKotheDualOn.coe_zero (μ := μ) (eval := eval)).mono fun _ hω ↦ by simp [hω]
  | insert a s ha ih =>
    filter_upwards [FunctionKotheDualOn.coe_add (f a) (∑ i ∈ s, f i), ih] with ω h1 h2
    simp [Finset.sum_insert ha, h1, h2]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [IsKotheFunctionSpaceOn μ V eval] in
private lemma funKotheDual_coe_sub (f₁ f₂ : FunctionKotheDualOn μ eval) :
    (⇑(f₁ - f₂) : Ω → ℝ) =ᵐ[μ] fun ω ↦ f₁ ω - f₂ ω := by
  have hsub : f₁ - f₂ = f₁ + (-1 : ℝ) • f₂ := by rw [sub_eq_add_neg, ← neg_one_smul ℝ f₂]
  rw [hsub]
  filter_upwards [FunctionKotheDualOn.coe_add f₁ ((-1 : ℝ) • f₂),
    FunctionKotheDualOn.coe_smul (-1 : ℝ) f₂] with ω h1 h2
  rw [show (⇑(f₁ + (-1 : ℝ) • f₂) : Ω → ℝ) ω = _ from h1, Pi.add_apply,
    show (⇑((-1 : ℝ) • f₂) : Ω → ℝ) ω = _ from h2, Pi.smul_apply, smul_eq_mul,
    neg_one_mul, sub_eq_add_neg]

private lemma funSimpleSubmodule_mem_props {s : FunctionKotheDualOn μ eval}
    (hs : s ∈ funSimpleSubmodule μ eval) :
    ∃ (S : Set Ω) (_ : MeasurableSet S) (_ : μ S < ∞) (M : ℝ) (_ : 0 ≤ M)
      (uS : FunctionKotheDualOn μ eval),
      (uS : Ω → ℝ) =ᵐ[μ] S.indicator 1 ∧ (∀ᵐ ω ∂μ, ω ∉ S → s ω = 0) ∧
        (∀ᵐ ω ∂μ, |s ω| ≤ M) := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, hAfin, hxA⟩ := hx
    exact ⟨A, hA, hAfin, 1, zero_le_one, x, hxA,
      hxA.mono fun ω hω hnm ↦ by simp [hω, hnm],
      hxA.mono fun ω hω ↦ by rw [hω]; by_cases h : ω ∈ A <;> simp [h]⟩
  | zero =>
    exact ⟨∅, MeasurableSet.empty, by simp, 0, le_rfl, 0,
      (FunctionKotheDualOn.coe_zero (μ := μ) (eval := eval)).trans
        (Eventually.of_forall fun _ ↦ by simp),
      (FunctionKotheDualOn.coe_zero (μ := μ) (eval := eval)).mono fun _ hω _ ↦ by simp [hω],
      (FunctionKotheDualOn.coe_zero (μ := μ) (eval := eval)).mono fun _ hω ↦ by simp [hω]⟩
  | add a b _ _ iha ihb =>
    obtain ⟨S₁, hS₁, hfin₁, M₁, hM₁, u₁, hu₁, hsupp₁, hbd₁⟩ := iha
    obtain ⟨S₂, hS₂, hfin₂, M₂, hM₂, u₂, hu₂, hsupp₂, hbd₂⟩ := ihb
    have hS : MeasurableSet (S₁ ∪ S₂) := hS₁.union hS₂
    have hfin : μ (S₁ ∪ S₂) < ∞ :=
      (measure_union_le S₁ S₂).trans_lt (ENNReal.add_lt_top.mpr ⟨hfin₁, hfin₂⟩)
    have hule : ∀ᵐ ω ∂μ, |(S₁ ∪ S₂).indicator (1 : Ω → ℝ) ω| ≤ |(u₁ + u₂) ω| := by
      filter_upwards [hu₁, hu₂, FunctionKotheDualOn.coe_add u₁ u₂] with ω h1 h2 hadd
      rw [hadd, Pi.add_apply, h1, h2]
      by_cases ha : ω ∈ S₁ <;> by_cases hb : ω ∈ S₂ <;> simp [ha, hb]; norm_num
    refine ⟨S₁ ∪ S₂, hS, hfin, M₁ + M₂, add_nonneg hM₁ hM₂,
      dualOfDominated (u₁ + u₂) ((S₁ ∪ S₂).indicator 1)
        (measurable_const.indicator hS).aestronglyMeasurable hule,
      dualOfDominated_ae _ _ _ _, ?_, ?_⟩
    · filter_upwards [hsupp₁, hsupp₂, FunctionKotheDualOn.coe_add a b] with ω h1 h2 hadd hω
      rw [hadd, Pi.add_apply, h1 fun h ↦ hω (.inl h), h2 fun h ↦ hω (.inr h), add_zero]
    · filter_upwards [hbd₁, hbd₂, FunctionKotheDualOn.coe_add a b] with ω h1 h2 hadd
      rw [hadd, Pi.add_apply]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
  | smul c a _ iha =>
    obtain ⟨S, hS, hfin, M, hM, uS, huS, hsupp, hbd⟩ := iha
    refine ⟨S, hS, hfin, |c| * M, mul_nonneg (abs_nonneg c) hM, uS, huS, ?_, ?_⟩
    · filter_upwards [hsupp, FunctionKotheDualOn.coe_smul c a] with ω h1 hsmul hω
      rw [hsmul, Pi.smul_apply, smul_eq_mul, h1 hω, mul_zero]
    · filter_upwards [hbd, FunctionKotheDualOn.coe_smul c a] with ω h1 hsmul
      rw [hsmul, Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg c)

private lemma real_trunc_le_and_sub_le (x y z : ℝ) (hxy : |x| ≤ |y|) :
    let r := if |y| = 0 then 0 else if |x| ≤ |z| then x else x * (|z| / |y|)
    |r| ≤ |z| ∧ |x - r| ≤ |y - z| := by
  dsimp only
  by_cases hy0 : |y| = 0
  · have hx0 : x = 0 := abs_eq_zero.mp (le_antisymm (hxy.trans_eq hy0) (abs_nonneg x))
    have hy0' : y = 0 := abs_eq_zero.mp hy0
    simp [hx0, hy0']
  · have hy_pos : 0 < |y| := lt_of_le_of_ne (abs_nonneg y) (Ne.symm hy0)
    by_cases hxz : |x| ≤ |z|
    · simp [hy0, hxz]
    · have hzx : |z| < |x| := not_le.mp hxz
      simp only [hy0, ↓reduceIte, hxz]
      refine ⟨?_, ?_⟩
      · rw [abs_mul, abs_div, abs_abs, abs_abs]
        calc |x| * (|z| / |y|) = |z| * (|x| / |y|) := by ring
          _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left ((div_le_one hy_pos).mpr hxy) (abs_nonneg z)
          _ = |z| := mul_one _
      · have hsub_eq : x - x * (|z| / |y|) = x * ((|y| - |z|) / |y|) := by field_simp [hy0]
        have hyz_nn : 0 ≤ |y| - |z| := sub_nonneg.mpr (hzx.le.trans hxy)
        rw [hsub_eq, abs_mul, abs_div, abs_of_nonneg hyz_nn, abs_of_pos hy_pos]
        calc |x| * ((|y| - |z|) / |y|) = (|x| / |y|) * (|y| - |z|) := by ring
          _ ≤ 1 * (|y| - |z|) :=
              mul_le_mul_of_nonneg_right ((div_le_one hy_pos).mpr hxy) hyz_nn
          _ = |y| - |z| := one_mul _
          _ ≤ |y - z| := abs_sub_abs_le_abs_sub y z

private lemma exists_funSimpleSubmodule_dist_lt [HasFullSupportOn μ eval]
    (r : FunctionKotheDualOn μ eval) {S : Set Ω} (hS : MeasurableSet S) (hS_fin : μ S < ∞)
    {M : ℝ} (hM : 0 ≤ M) (uS : FunctionKotheDualOn μ eval)
    (huS : (uS : Ω → ℝ) =ᵐ[μ] S.indicator 1) (hr_supp : ∀ᵐ ω ∂μ, ω ∉ S → r ω = 0)
    (hr_bd : ∀ᵐ ω ∂μ, |r ω| ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ funSimpleSubmodule μ eval, ‖t - r‖ < δ := by
  let r₀ : Ω → ℝ := r.aestronglyMeasurable.mk r
  have hr₀_meas : Measurable r₀ := r.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hr₀_ae : (r : Ω → ℝ) =ᵐ[μ] r₀ := r.aestronglyMeasurable.ae_eq_mk
  classical
  let r₁ : Ω → ℝ := fun ω ↦ if ω ∈ S ∧ |r₀ ω| ≤ M then r₀ ω else 0
  have hr₁_supp : ∀ ω, ω ∉ S → r₁ ω = 0 := fun ω hω ↦ by simp [r₁, hω]
  have hr₁_bd : ∀ ω, |r₁ ω| ≤ M := fun ω ↦ by
    dsimp only [r₁]; split_ifs with h; exacts [h.2, by simpa using hM]
  have hr₁_ae : (r : Ω → ℝ) =ᵐ[μ] r₁ := by
    filter_upwards [hr₀_ae, hr_supp, hr_bd] with ω h0 hs hb
    by_cases hω : ω ∈ S
    · have hb0 : |r₀ ω| ≤ M := h0 ▸ hb
      simp [r₁, hω, hb0, h0]
    · simp [r₁, hω, hs hω]
  let C : ℝ := ‖uS‖ + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * M + 1) * C / δ)
  let K : ℕ := N + 1
  have hK_pos : (0 : ℝ) < K := by positivity
  let hstep : ℝ := (2 * M + 1) / (K : ℝ)
  have hstep_pos : 0 < hstep := div_pos (by positivity) hK_pos
  have hstep_mul : hstep * ‖uS‖ < δ := by
    have h1 : (2 * M + 1) * C / δ < (K : ℝ) := hN.trans (by exact_mod_cast Nat.lt_succ_self N)
    have h2 : (2 * M + 1) * C < δ * (K : ℝ) :=
      ((div_lt_iff₀ hδ).mp h1).trans_eq (mul_comm _ _)
    have h3 : hstep * C < δ := by
      rw [show hstep * C = ((2 * M + 1) * C) / (K : ℝ) by dsimp only [hstep]; ring]
      exact (div_lt_iff₀ hK_pos).mpr h2
    exact (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg uS] : ‖uS‖ ≤ C)
      hstep_pos.le).trans_lt h3
  let lo : ℕ → ℝ := fun k ↦ -M + (k : ℝ) * hstep
  let hi : ℕ → ℝ := fun k ↦ -M + ((k + 1 : ℕ) : ℝ) * hstep
  let E : ℕ → Set Ω := fun k ↦ S ∩ r₁ ⁻¹' Set.Ico (lo k) (hi k)
  have hE_meas (k : ℕ) : MeasurableSet (E k) := by
    refine hS.inter (MeasurableSet.preimage measurableSet_Ico ?_)
    exact hr₀_meas.ite
      (hS.inter (measurableSet_le (continuous_abs.measurable.comp hr₀_meas) measurable_const))
      measurable_const
  have hE_fin (k : ℕ) : μ (E k) < ∞ := (measure_mono Set.inter_subset_left).trans_lt hS_fin
  have hE_le (k : ℕ) : ∀ᵐ ω ∂μ, |(E k).indicator (1 : Ω → ℝ) ω| ≤ |uS ω| :=
    huS.mono fun ω hω ↦ by
      rw [hω]; by_cases h : ω ∈ E k
      · simp [h, h.1]
      · simp [h]
  let uE : ℕ → FunctionKotheDualOn μ eval := fun k ↦
    dualOfDominated uS ((E k).indicator 1)
      (measurable_const.indicator (hE_meas k)).aestronglyMeasurable (hE_le k)
  have huE_mem (k : ℕ) : uE k ∈ funSimpleSubmodule μ eval :=
    Submodule.subset_span ⟨E k, hE_meas k, hE_fin k, dualOfDominated_ae _ _ _ _⟩
  let t : FunctionKotheDualOn μ eval := ∑ k ∈ Finset.range K, lo k • uE k
  refine ⟨t, Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (huE_mem k), ?_⟩
  have ht_ae : (t : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ ∑ k ∈ Finset.range K, lo k * (E k).indicator (1 : Ω → ℝ) ω := by
    have hterm (k : ℕ) : (⇑(lo k • uE k) : Ω → ℝ) =ᵐ[μ]
        fun ω ↦ lo k * (E k).indicator (1 : Ω → ℝ) ω := by
      filter_upwards [FunctionKotheDualOn.coe_smul (lo k) (uE k),
        dualOfDominated_ae uS ((E k).indicator 1)
          (measurable_const.indicator (hE_meas k)).aestronglyMeasurable (hE_le k)] with ω h1 h2
      dsimp only [uE] at h1 h2 ⊢
      simp [h1, h2]
    filter_upwards [funKotheDual_coe_sum (Finset.range K) (fun k ↦ lo k • uE k),
      ae_all_iff.mpr hterm] with ω hsum ht'
    rw [hsum]; exact Finset.sum_congr rfl fun k _ ↦ ht' k
  have hpt (ω : Ω) :
      |(∑ k ∈ Finset.range K, lo k * (E k).indicator (1 : Ω → ℝ) ω) - r₁ ω| ≤
        hstep * S.indicator (1 : Ω → ℝ) ω := by
    by_cases hω : ω ∈ S
    · have hr₁_lo : -M ≤ r₁ ω := (abs_le.mp (hr₁_bd ω)).1
      have hr₁_hi : r₁ ω ≤ M := (abs_le.mp (hr₁_bd ω)).2
      let k₀ : ℕ := Nat.floor ((r₁ ω + M) / hstep)
      have hk₀_le : (k₀ : ℝ) ≤ (r₁ ω + M) / hstep :=
        Nat.floor_le (div_nonneg (by linarith) hstep_pos.le)
      have hk₀_lt : (r₁ ω + M) / hstep < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hdiv_lt : (r₁ ω + M) / hstep < (K : ℝ) := by
        rw [div_lt_iff₀ hstep_pos, show (K : ℝ) * hstep = 2 * M + 1 by
          dsimp only [hstep]; field_simp [hK_pos.ne']]
        linarith
      have hk₀_mem : k₀ ∈ Finset.range K :=
        Finset.mem_range.mpr (Nat.cast_lt.mp (hk₀_le.trans_lt hdiv_lt))
      have hlo_le : lo k₀ ≤ r₁ ω := by
        have h1 : (k₀ : ℝ) * hstep ≤ r₁ ω + M := (le_div_iff₀ hstep_pos).mp hk₀_le
        dsimp only [lo]; linarith
      have hr₁_lt : r₁ ω < hi k₀ := by
        have h1 : r₁ ω + M < ((k₀ + 1 : ℕ) : ℝ) * hstep := by
          push_cast; exact (div_lt_iff₀ hstep_pos).mp hk₀_lt
        dsimp only [hi]; linarith
      have hωk₀ : ω ∈ E k₀ := ⟨hω, hlo_le, hr₁_lt⟩
      have hsum_eq :
          (∑ k ∈ Finset.range K, lo k * (E k).indicator (1 : Ω → ℝ) ω) = lo k₀ := by
        rw [Finset.sum_eq_single k₀]
        · simp [hωk₀]
        · intro k _ hkk₀
          have hnot : ω ∉ E k := fun ⟨_, hlo_k, hhi_k⟩ ↦ by
            rcases lt_or_gt_of_ne hkk₀ with hlt | hgt
            · have hle1 : ((k + 1 : ℕ) : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hlt
              have hle2 : hi k ≤ lo k₀ := by
                dsimp only [hi, lo]
                linarith [mul_le_mul_of_nonneg_right hle1 hstep_pos.le]
              linarith
            · have hle1 : ((k₀ + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
              have hle2 : hi k₀ ≤ lo k := by
                dsimp only [hi, lo]
                linarith [mul_le_mul_of_nonneg_right hle1 hstep_pos.le]
              linarith
          simp [hnot]
        · intro h; exact absurd hk₀_mem h
      rw [hsum_eq, Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      have hdiff : hi k₀ - lo k₀ = hstep := by
        dsimp only [hi, lo]; push_cast; ring
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo_le)]
      linarith
    · have hzero : (∑ k ∈ Finset.range K, lo k * (E k).indicator (1 : Ω → ℝ) ω) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [show ω ∉ E k from fun h ↦ hω h.1]
      rw [hzero, hr₁_supp ω hω, Set.indicator_of_notMem hω, sub_zero, abs_zero, mul_zero]
  have hdom : ∀ᵐ ω ∂μ, |(t - r) ω| ≤ |(hstep • uS) ω| := by
    filter_upwards [funKotheDual_coe_sub t r, ht_ae, hr₁_ae,
      FunctionKotheDualOn.coe_smul hstep uS, huS] with ω hsub ht' hr' hsm hu
    rw [hsub, ht', hr', hsm, Pi.smul_apply, smul_eq_mul, hu, abs_mul,
      abs_of_pos hstep_pos]
    exact (hpt ω).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hstep_pos.le)
  exact (funKotheDual_norm_le_of_ae_abs_le hdom).trans_lt
    ((norm_smul hstep uS).trans_lt (by rwa [Real.norm_of_nonneg hstep_pos.le]))
end FunSimpleIdealHelpers

/-- The simple-function norm closure `funSimpleClosure` (`Λ_{X^×}`) is an order ideal submodule. -/
theorem isOrderIdealSubmodule_funSimpleClosure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {V : Type*} (eval : V → Ω → ℝ) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [IsKotheFunctionSpaceOn μ V eval] [HasFullSupportOn μ eval] :
    IsOrderIdealSubmodule μ eval (funSimpleClosure μ eval) := by
  intro g h hg hle
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨s, hs_mem, hgs⟩ := Metric.mem_closure_iff.mp hg (ε / 2) (half_pos hε)
  obtain ⟨S, hS, hS_fin, M, hM, uS, huS, hs_supp, hs_bd⟩ := funSimpleSubmodule_mem_props hs_mem
  let gm : Ω → ℝ := g.aestronglyMeasurable.mk g
  let hm : Ω → ℝ := h.aestronglyMeasurable.mk h
  let sm : Ω → ℝ := s.aestronglyMeasurable.mk s
  have hgm : Measurable gm := g.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hhm : Measurable hm := h.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hsm : Measurable sm := s.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let rFun : Ω → ℝ := fun ω ↦
    if |gm ω| = 0 then 0 else if |hm ω| ≤ |sm ω| then hm ω else hm ω * (|sm ω| / |gm ω|)
  have hrFun_meas : AEStronglyMeasurable rFun μ :=
    (Measurable.ite (continuous_abs.measurable.comp hgm (measurableSet_singleton 0))
      measurable_const (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hhm)
        (continuous_abs.measurable.comp hsm)) hhm
        (hhm.mul ((continuous_abs.measurable.comp hsm).div
          (continuous_abs.measurable.comp hgm))))).aestronglyMeasurable
  have hrFun_ae : ∀ᵐ ω ∂μ, |rFun ω| ≤ |s ω| ∧ |h ω - rFun ω| ≤ |g ω - s ω| := by
    filter_upwards [g.aestronglyMeasurable.ae_eq_mk, h.aestronglyMeasurable.ae_eq_mk,
      s.aestronglyMeasurable.ae_eq_mk, hle] with ω hgω hhω hsω hleω
    have hle' : |hm ω| ≤ |gm ω| := by
      change |h.aestronglyMeasurable.mk h ω| ≤ |g.aestronglyMeasurable.mk g ω|
      rw [← hgω, ← hhω]; exact hleω
    have htr := real_trunc_le_and_sub_le (hm ω) (gm ω) (sm ω) hle'
    simpa [rFun, gm, hm, sm, hgω, hhω, hsω] using htr
  let r : FunctionKotheDualOn μ eval :=
    dualOfDominated s rFun hrFun_meas (hrFun_ae.mono fun _ h ↦ h.1)
  have hr_ae : (r : Ω → ℝ) =ᵐ[μ] rFun :=
    dualOfDominated_ae s rFun hrFun_meas (hrFun_ae.mono fun _ h ↦ h.1)
  have hhr_norm : ‖h - r‖ ≤ ‖g - s‖ := by
    refine funKotheDual_norm_le_of_ae_abs_le ?_
    filter_upwards [funKotheDual_coe_sub h r, funKotheDual_coe_sub g s, hr_ae,
      hrFun_ae] with ω h1 h2 h3 h4
    rw [h1, h2, h3]; exact h4.2
  have hhr_lt : ‖h - r‖ < ε / 2 := hhr_norm.trans_lt (by simpa [dist_eq_norm] using hgs)
  have hr_supp : ∀ᵐ ω ∂μ, ω ∉ S → r ω = 0 := by
    filter_upwards [hr_ae, hrFun_ae, hs_supp] with ω h1 h2 h3 hω
    exact abs_eq_zero.mp (le_antisymm ((h1 ▸ h2.1).trans (by simp [h3 hω])) (abs_nonneg _))
  have hr_bd : ∀ᵐ ω ∂μ, |r ω| ≤ M := by
    filter_upwards [hr_ae, hrFun_ae, hs_bd] with ω h1 h2 h3
    exact (h1 ▸ h2.1).trans h3
  obtain ⟨t, ht_mem, htr_lt⟩ :=
    exists_funSimpleSubmodule_dist_lt r hS hS_fin hM uS huS hr_supp hr_bd (half_pos hε)
  refine ⟨t, ht_mem, ?_⟩
  rw [dist_eq_norm, show h - t = (h - r) - (t - r) by abel]
  exact (norm_sub_le (h - r) (t - r)).trans_lt ((add_lt_add hhr_lt htr_lt).trans_eq (add_halves ε))

/-- The simple-function norm closure `funBfsSimpleClosure` on a Banach function space is an order
ideal submodule. -/
theorem isOrderIdealSubmodule_funBfsSimpleClosure (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [CoeFun X (fun _ ↦ Ω → ℝ)] [IsBanachFunctionSpace Ω μ X] [SigmaFinite μ] :
    IsOrderIdealSubmodule μ (fun x : X ↦ ⇑x) (funBfsSimpleClosure Ω μ X) :=
  isOrderIdealSubmodule_funSimpleClosure μ (fun x : X ↦ ⇑x)

section DirectSumSimpleClosure
variable {Γ E : Type*} {Ω : Γ → Type*} {X : Γ → Type*} [Countable Γ]
  [∀ γ, MeasurableSpace (Ω γ)] (μ : ∀ γ, Measure (Ω γ)) [∀ γ, SigmaFinite (μ γ)]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [CoeFun E (fun _ ↦ Γ → ℝ)]
  [IsBanachSequenceSpace Γ E] [∀ γ, NormedAddCommGroup (X γ)] [∀ γ, NormedSpace ℝ (X γ)]
  [∀ γ, CompleteSpace (X γ)] [∀ γ, CoeFun (X γ) (fun _ ↦ Ω γ → ℝ)]
  [∀ γ, IsBanachFunctionSpace (Ω γ) (μ γ) (X γ)]
private def dualCoordEmbed (γ : Γ) : FunctionKotheDual (Ω γ) (μ γ) (X γ) →L[ℝ]
    FunctionKotheDualOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X)) :=
  (directSumKotheDualEquiv (μ := μ) (E := E) (X := X)).symm.toLinearIsometry.toContinuousLinearMap
    |>.comp (coordEmbed (E := KotheDual Γ E)
      (X := fun γ' ↦ FunctionKotheDual (Ω γ') (μ γ') (X γ')) γ)
private lemma dualCoordEmbed_apply (γ : Γ) (h : FunctionKotheDual (Ω γ) (μ γ) (X γ)) :
    dualCoordEmbed (E := E) (X := X) μ γ h =
      (directSumKotheDualEquiv (μ := μ) (E := E) (X := X)).symm (coordEmbed γ h) := by rfl
private lemma dualCoordEmbed_ae_self (γ : Γ) (h : FunctionKotheDual (Ω γ) (μ γ) (X γ)) :
    (fun ω ↦ (dualCoordEmbed (E := E) (X := X) μ γ h : (Σ γ', Ω γ') → ℝ) ⟨γ, ω⟩) =ᵐ[μ γ] h :=
  (directSumKotheDualEquiv_symm_apply_ae _ γ).trans
    (Eventually.of_forall fun ω ↦ by simp [coordEmbed_apply_self])
private lemma dualCoordEmbed_ae_ne {γ γ' : Γ} (h : FunctionKotheDual (Ω γ) (μ γ) (X γ))
    (hne : γ' ≠ γ) :
    (fun ω ↦ (dualCoordEmbed (E := E) (X := X) μ γ h : (Σ γ'', Ω γ'') → ℝ) ⟨γ', ω⟩) =ᵐ[μ γ']
      0 :=
  (directSumKotheDualEquiv_symm_apply_ae _ γ').trans <|
    have h0 := coordEmbed_apply_ne (E := KotheDual Γ E)
      (X := fun γ'' ↦ FunctionKotheDual (Ω γ'') (μ γ'') (X γ'')) h hne
    (FunctionKotheDualOn.coe_zero (μ := μ γ') (eval := fun x : X γ' ↦ ⇑x)).mono fun ω hω ↦ by
      change ⇑(coordEmbed (E := KotheDual Γ E)
        (X := fun γ'' ↦ FunctionKotheDual (Ω γ'') (μ γ'') (X γ'')) γ h γ') ω = 0
      rw [h0]; exact hω

/-- Submodule of finite-coordinate simple functions in `(⨁ X_γ)_E^×`. -/
def directSumCoordSimpleSubmodule : Submodule ℝ
    (FunctionKotheDualOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X))) :=
  ⨆ γ : Γ, (funSimpleSubmodule (μ γ) (fun x : X γ ↦ ⇑x)).map
    (dualCoordEmbed (E := E) (X := X) μ γ).toLinearMap
/-- Norm closure `Λ^⊕_{𝔛^×}` of finite-coordinate simple functions in `(⨁ X_γ)_E^×`. -/
def directSumCoordSimpleClosure : Submodule ℝ
    (FunctionKotheDualOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X))) :=
  (directSumCoordSimpleSubmodule μ (E := E) (X := X)).topologicalClosure
theorem directSumCoordSimpleSubmodule_le_funSimpleSubmodule :
    directSumCoordSimpleSubmodule μ (E := E) (X := X) ≤
      funSimpleSubmodule (disjointUnionMeasure μ) (directSumEval (E := E) (X := X)) := by
  refine iSup_le fun γ ↦ Submodule.map_le_iff_le_comap.mpr <| Submodule.span_le.mpr ?_
  rintro h ⟨s, hs, hfin, h_ae⟩
  refine Submodule.subset_span ⟨Sigma.mk γ '' s,
    (measurableEmbedding_sigmaMk γ).measurableSet_image.mpr hs,
    (disjointUnionMeasure_image_sigmaMk μ γ hs).symm ▸ hfin, (ae_disjointUnion_iff μ).mpr fun γ' ↦
      ?_⟩
  by_cases hEq : γ' = γ
  · subst hEq; filter_upwards [dualCoordEmbed_ae_self (E := E) (X := X) μ γ' h, h_ae] with ω h1 h2
    classical simp [h1, h2, Set.indicator, sigma_mk_injective.eq_iff]
  · filter_upwards [dualCoordEmbed_ae_ne (E := E) (X := X) μ h hEq] with ω h1
    have hnm : (⟨γ', ω⟩ : Σ γ', Ω γ') ∉ Sigma.mk γ '' s :=
      fun ⟨_, _, hq⟩ ↦ hEq (congrArg Sigma.fst hq).symm
    exact h1.trans (by simp [hnm])
theorem directSumCoordSimpleClosure_le_funSimpleClosure :
    directSumCoordSimpleClosure μ (E := E) (X := X) ≤
      funSimpleClosure (disjointUnionMeasure μ) (directSumEval (E := E) (X := X)) :=
  Submodule.topologicalClosure_mono (directSumCoordSimpleSubmodule_le_funSimpleSubmodule μ)
end DirectSumSimpleClosure

/-! ### 2. Weak Order-Ideal Topologies, Lemma 4.c.2, and Sharp Repairs -/

section WeakIdealTopologies
/-- Weak order-ideal topology `σ(V, 𝓙)` on `(V, eval)` over `(Ω, μ)`. -/
@[instance_reducible] def weakIdealTopOn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {V : Type*} (eval : V → Ω → ℝ) (J : Submodule ℝ (FunctionKotheDualOn μ eval)) :
    TopologicalSpace V :=
  ⨅ g : J, induced (fun f : V ↦ ∫ ω, eval f ω * g.1 ω ∂μ) inferInstance
/-- Weak order-ideal topology `σ(X, 𝓙)` on a Banach function space `X`. -/
abbrev weakIdealTop (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Type*) [CoeFun X (fun _ ↦ Ω → ℝ)] (J : Submodule ℝ (FunctionKotheDual Ω μ X)) :
    TopologicalSpace X := weakIdealTopOn μ (fun x : X ↦ ⇑x) J
/-- Weak order-ideal topology `σ(E, 𝓙)` on a Banach sequence space `E` for `𝓙 ⊆ E^×`. -/
@[instance_reducible] def weakSeqIdealTop (Γ E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
    (J : Submodule ℝ (KotheDual Γ E)) : TopologicalSpace E :=
  ⨅ φ : J, induced (fun x : E ↦ ∑' γ, x γ * φ.1 γ) inferInstance
theorem tendsto_weakIdealTopOn_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {V : Type*} {eval : V → Ω → ℝ} {J : Submodule ℝ (FunctionKotheDualOn μ eval)}
    {ι : Type*} {l : Filter ι} {u : ι → V} {v : V} :
    Tendsto u l (@nhds V (weakIdealTopOn μ eval J) v) ↔
      ∀ g ∈ J, Tendsto (fun i ↦ ∫ ω, eval (u i) ω * g ω ∂μ) l (𝓝 (∫ ω, eval v ω * g ω ∂μ)) := by
  simp [nhds_iInf, nhds_induced, tendsto_iInf, tendsto_comap_iff]; rfl
theorem tendsto_weakSeqIdealTop_iff {Γ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
    {J : Submodule ℝ (KotheDual Γ E)} {ι : Type*} {l : Filter ι} {u : ι → E} {x : E} :
    Tendsto u l (@nhds E (weakSeqIdealTop Γ E J) x) ↔
      ∀ φ ∈ J, Tendsto (fun i ↦ ∑' γ, u i γ * φ γ) l (𝓝 (∑' γ, x γ * φ γ)) := by
  simp [nhds_iInf, nhds_induced, tendsto_iInf, tendsto_comap_iff]; rfl

private lemma isLinearCoarserTopology_iInf_clm {A ι : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] (L : ι → A →L[ℝ] ℝ) (hsep : ∀ x : A, (∀ i, L i x = 0) → x = 0) :
    IsLinearCoarserTopology A (⨅ i, induced (L i) inferInstance) := by
  let φ : A →ₗ[ℝ] (ι → ℝ) := ⟨⟨fun x i ↦ L i x, fun x y ↦ funext fun i ↦ (L i).map_add x y⟩,
    fun c x ↦ funext fun i ↦ (L i).map_smul c x⟩
  have htop : (⨅ i, induced (L i) inferInstance) =
      induced φ (@Pi.topologicalSpace ι (fun _ ↦ ℝ) _) := by
    rw [Pi.topologicalSpace, induced_iInf]; refine iInf_congr fun i ↦ ?_
    rw [induced_compose]; rfl
  have ht2 : @T2Space A (⨅ i, induced (L i) inferInstance) := by
    let _ : TopologicalSpace A := ⨅ i, induced (L i) inferInstance
    exact (Topology.IsEmbedding.mk ⟨htop⟩ fun x y h ↦ sub_eq_zero.mp <| hsep _ fun i ↦ by
      simpa [φ] using sub_eq_zero.mpr (congrFun h i)).t2Space
  exact isLinearCoarserTopology_iff.mpr ⟨htop ▸ isTopologicalAddGroup_induced φ,
    htop ▸ continuousSMul_induced φ, ht2, le_iInf fun i ↦ continuous_iff_le_induced.mp (L i).2⟩
private def pairingCLMOn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (eval : V → Ω → ℝ)
    [IsKotheFunctionSpaceOn μ V eval]
    (g : FunctionKotheDualOn μ eval) : V →L[ℝ] ℝ :=
  ({ toFun := fun f ↦ ∫ ω, eval f ω * g ω ∂μ
     map_add' := fun f₁ f₂ ↦ (integral_congr_ae <| (IsKotheFunctionSpaceOn.ae_add (μ := μ)
       (eval := eval) f₁ f₂).mono fun _ h ↦ by rw [h, Pi.add_apply, add_mul]).trans
         (integral_add (g.integrable_eval_mul f₁) (g.integrable_eval_mul f₂))
     map_smul' := fun c f ↦ by
       simp only [RingHom.id_apply, smul_eq_mul]; rw [← integral_const_mul]
       exact integral_congr_ae <| (IsKotheFunctionSpaceOn.ae_smul (μ := μ) (eval := eval)
         c f).mono fun _ h ↦ by dsimp only; rw [h, Pi.smul_apply, smul_eq_mul, mul_assoc] } :
    V →ₗ[ℝ] ℝ).mkContinuous ‖g‖ fun f ↦ by
      rw [Real.norm_eq_abs]; change |∫ ω, eval f ω * g ω ∂μ| ≤ ‖g‖ * ‖f‖
      rw [show (∫ ω, eval f ω * g ω ∂μ) = ∫ ω, g ω * eval f ω ∂μ from
        integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)]
      exact abs_integral_le_integral_abs.trans (integral_abs_mul_le_norm_funKotheDual g f)
theorem isLinearCoarserTopology_weakIdealTopOn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (eval : V → Ω → ℝ)
    [IsKotheFunctionSpaceOn μ V eval]
    (J : Submodule ℝ (FunctionKotheDualOn μ eval))
    (hsep : ∀ f : V, (∀ g ∈ J, ∫ ω, eval f ω * g ω ∂μ = 0) → f = 0) :
    IsLinearCoarserTopology V (weakIdealTopOn μ eval J) :=
  isLinearCoarserTopology_iInf_clm (fun g : J ↦ pairingCLMOn μ eval g.1) fun f hf ↦
    hsep f fun g hg ↦ hf ⟨g, hg⟩
private lemma hasSeparatingIdeal_of_simple {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SigmaFinite μ] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {eval : V → Ω → ℝ} [IsKotheFunctionSpaceOn μ V eval]
    {J : Submodule ℝ (FunctionKotheDualOn μ eval)}
    (hmem : ∀ s : Set Ω, MeasurableSet s → μ s < ∞ → ∃ g ∈ J, (g : Ω → ℝ) =ᵐ[μ] s.indicator 1) :
    ∀ f : V, (∀ g ∈ J, ∫ ω, eval f ω * g ω ∂μ = 0) → f = 0 := fun f hf ↦ by
  refine IsKotheFunctionSpaceOn.ae_ext (μ := μ) (eval := eval) f 0 ?_
  have hpart (s : Set Ω) (hs : MeasurableSet s) (hfin : μ s < ∞) (c : ℝ)
      (hnn : ∀ᵐ ω ∂μ, ω ∈ s → 0 ≤ c * eval f ω) : ∀ᵐ ω ∂μ, ω ∈ s → c * eval f ω = 0 := by
    obtain ⟨g, hgJ, hg⟩ := hmem s hs hfin
    have hz := (integral_eq_zero_iff_of_nonneg_ae (by
      filter_upwards [hnn, hg, FunctionKotheDualOn.coe_smul c g] with ω h1 h2 h3
      rw [h3, Pi.smul_apply, smul_eq_mul, h2]
      by_cases hω : ω ∈ s; exacts [by simpa [hω, mul_comm] using h1 hω, by simp [hω]])
      ((c • g).integrable_eval_mul f)).mp (hf (c • g) (J.smul_mem c hgJ))
    filter_upwards [hz, hg, FunctionKotheDualOn.coe_smul c g] with ω h1 h2 h3 hω
    rw [h3, Pi.smul_apply, smul_eq_mul, h2, Set.indicator_of_mem hω, Pi.one_apply, mul_one,
      Pi.zero_apply] at h1; linarith
  have huniv (k) : ∀ᵐ ω ∂μ, ω ∈ spanningSets μ k → eval f ω = 0 := by
    let hm := IsKotheFunctionSpaceOn.aestronglyMeasurable (μ := μ) (eval := eval) f
    let h := hm.mk (eval f); have heq := hm.ae_eq_mk
    have hfin (p : Ω → Prop) := (measure_mono (inter_subset_left (s := spanningSets μ k)
      (t := {ω | p ω}))).trans_lt (measure_spanningSets_lt_top μ k)
    have h₁ := hpart _ ((measurableSet_spanningSets μ k).inter
      (hm.stronglyMeasurable_mk.measurable measurableSet_Ici)) (hfin _) 1
      (heq.mono fun _ hω ⟨_, (hle : 0 ≤ h _)⟩ ↦ by rw [one_mul, hω]; exact hle)
    have h₂ := hpart _ ((measurableSet_spanningSets μ k).inter
      (hm.stronglyMeasurable_mk.measurable measurableSet_Iio)) (hfin _) (-1)
      (heq.mono fun _ hω ⟨_, (hlt : h _ < 0)⟩ ↦ by rw [hω]; linarith)
    filter_upwards [h₁, h₂] with ω a1 a2 hk
    rcases le_or_gt 0 (h ω) with h0 | h0
    exacts [by linarith [a1 ⟨hk, h0⟩], by linarith [a2 ⟨hk, h0⟩]]
  filter_upwards [ae_all_iff.mpr huniv, kotheFun_ae_zero (μ := μ) eval] with ω hω hz
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ((iUnion_spanningSets μ).symm ▸ Set.mem_univ ω)
  exact (hω k hk).trans (hz.trans (Pi.zero_apply ω)).symm
theorem isLinearCoarserTopology_weakIdealTop {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SigmaFinite μ] (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [CoeFun X (fun _ ↦ Ω → ℝ)] [IsBanachFunctionSpace Ω μ X]
    {J : Submodule ℝ (FunctionKotheDual Ω μ X)}
    (hsimple : funSimpleSubmodule μ (fun x : X ↦ ⇑x) ≤ J) :
    IsLinearCoarserTopology X (weakIdealTop Ω μ X J) :=
  isLinearCoarserTopology_weakIdealTopOn _ J <| hasSeparatingIdeal_of_simple fun s hs hfin ↦
    let ⟨g, hg⟩ := funKotheDual_mem_indicator (μ := μ) (X := X) s hs hfin
    ⟨g, hsimple (Submodule.subset_span ⟨s, hs, hfin, hg⟩), hg⟩
private lemma seqSingle_mem_seqSimpleSubmodule {Γ E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
    (γ : Γ) : seqSingle Γ (KotheDual Γ E) γ ∈ seqSimpleSubmodule Γ E := by
  classical exact Submodule.subset_span ⟨{γ}, fun γ' ↦ by
    change CoeFun.coe (seqSingle Γ (KotheDual Γ E) γ) γ' = _
    rw [seqSingle_apply (Γ := Γ) (E := KotheDual Γ E) γ γ']; simp [Pi.single_apply]⟩
theorem isLinearCoarserTopology_weakSeqIdealTop (Γ E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
    {J : Submodule ℝ (KotheDual Γ E)} (hsimple : seqSimpleSubmodule Γ E ≤ J) :
    IsLinearCoarserTopology E (weakSeqIdealTop Γ E J) := by
  let L : KotheDual Γ E → E →L[ℝ] ℝ := fun φ ↦
    ({ toFun := fun x ↦ ∑' γ, x γ * φ γ
       map_add' := fun x y ↦ by
         simp_rw [coe_add, add_mul]
         exact ((φ.summable_abs_mul x).of_abs.congr fun _ ↦ mul_comm _ _).tsum_add
           ((φ.summable_abs_mul y).of_abs.congr fun _ ↦ mul_comm _ _)
       map_smul' := fun c x ↦ by
         simp_rw [coe_smul, mul_assoc, RingHom.id_apply, smul_eq_mul]; exact tsum_mul_left } :
      E →ₗ[ℝ] ℝ).mkContinuous ‖φ‖ fun x ↦ (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm
        ((φ.summable_abs_mul x).congr fun _ ↦ by rw [Real.norm_eq_abs, mul_comm])).trans
        ((tsum_congr fun _ ↦ by rw [Real.norm_eq_abs, mul_comm]).trans_le
          (tsum_abs_mul_le_norm_kotheDual φ x))
  refine isLinearCoarserTopology_iInf_clm (fun φ : J ↦ L φ.1) fun x hx ↦
    IsBanachSequenceSpace.ext (Γ := Γ) x 0 fun γ ↦ ?_
  let eγ := seqSingle Γ (KotheDual Γ E) γ
  have hsum : L eγ x = x γ := (tsum_eq_single γ fun _ hne ↦ by
    rw [show eγ _ = 0 from seqSingle_apply_ne (Γ := Γ) (E := KotheDual Γ E) hne, mul_zero]).trans
      (by rw [show eγ γ = 1 from seqSingle_apply_self (Γ := Γ) (E := KotheDual Γ E) γ, mul_one])
  simpa [hsum, coe_zero (Γ := Γ) (E := E) γ] using
    hx ⟨eγ, hsimple (seqSingle_mem_seqSimpleSubmodule γ)⟩

section DirectSumWeakCompat
variable {Γ E : Type*} {Ω : Γ → Type*} {X : Γ → Type*} [Countable Γ]
  [∀ γ, MeasurableSpace (Ω γ)] {μ : ∀ γ, Measure (Ω γ)} [∀ γ, SigmaFinite (μ γ)]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [CoeFun E (fun _ ↦ Γ → ℝ)]
  [IsBanachSequenceSpace Γ E] [∀ γ, NormedAddCommGroup (X γ)] [∀ γ, NormedSpace ℝ (X γ)]
  [∀ γ, CompleteSpace (X γ)] [∀ γ, CoeFun (X γ) (fun _ ↦ Ω γ → ℝ)]
  [∀ γ, IsBanachFunctionSpace (Ω γ) (μ γ) (X γ)]
private lemma integral_directSumEval_coordEmbed (γ : Γ) (f : DirectSumSeq Γ E X)
    (h : FunctionKotheDual (Ω γ) (μ γ) (X γ)) :
    ∫ q, directSumEval f q * dualCoordEmbed (E := E) (X := X) μ γ h q ∂disjointUnionMeasure μ =
      ∫ ω, f γ ω * h ω ∂(μ γ) := by
  rw [integral_directSumEval_mul_eq_tsum, dualCoordEmbed_apply,
    LinearIsometryEquiv.apply_symm_apply, tsum_eq_single γ]
  · simp [coordEmbed_apply_self]
  · intro γ' hne; have h0 := coordEmbed_apply_ne (E := KotheDual Γ E)
      (X := fun γ'' ↦ FunctionKotheDual (Ω γ'') (μ γ'') (X γ'')) h hne
    exact integral_eq_zero_of_ae <| (FunctionKotheDualOn.coe_zero (μ := μ γ')
      (eval := fun x : X γ' ↦ ⇑x)).mono fun _ hω ↦ by
        change f γ' _ * ⇑(coordEmbed (E := KotheDual Γ E)
          (X := fun γ'' ↦ FunctionKotheDual (Ω γ'') (μ γ'') (X γ'')) γ h γ') _ = 0
        rw [h0, hω]; simp
theorem isLinearCoarserTopology_directSumWeakIdealTop_of_coordSimple_le
    {J : Submodule ℝ (FunctionKotheDualOn (disjointUnionMeasure μ)
      (directSumEval (E := E) (X := X)))}
    (hcoord : directSumCoordSimpleSubmodule μ (E := E) (X := X) ≤ J) :
    IsLinearCoarserTopology (DirectSumSeq Γ E X)
      (weakIdealTopOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X)) J) :=
  isLinearCoarserTopology_weakIdealTopOn (directSumEval (E := E) (X := X)) J
    fun f hf ↦ DirectSumSeq.ext (funext fun γ ↦ hasSeparatingIdeal_of_simple (μ := μ γ)
      (J := Submodule.comap (dualCoordEmbed (E := E) (X := X) μ γ).toLinearMap J)
      (fun s hs hfin ↦ let ⟨g, hg⟩ := funKotheDual_mem_indicator (μ := μ γ) (X := X γ) s hs hfin
        ⟨g, hcoord (le_iSup (fun γ ↦ (funSimpleSubmodule (μ γ) (fun x : X γ ↦ ⇑x)).map
          (dualCoordEmbed (E := E) (X := X) μ γ).toLinearMap) γ
          ⟨g, Submodule.subset_span ⟨s, hs, hfin, hg⟩, rfl⟩), hg⟩)
      (f γ) fun h hh ↦ by rw [← integral_directSumEval_coordEmbed γ f h]; exact hf _ hh)
omit [Countable Γ] in
private lemma normProfile_dual_toFun_mul_abs
    (G : DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ FunctionKotheDual (Ω γ) (μ γ) (X γ)))
    (a : E) (γ : Γ) : |normProfile G γ * a γ| = ‖G γ‖ * |a γ| := by
  rw [abs_mul, show (normProfile G).toFun γ = ‖G γ‖ from normProfile_apply G γ,
    abs_of_nonneg (norm_nonneg _)]
private lemma abs_fiber_integral_mul_le (u : ∀ γ, X γ) (hu : ∀ γ, ‖u γ‖ = 1)
    (g : FunctionKotheDualOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X)))
    (a : E) (γ : Γ) : |(∫ ω, u γ ω * (directSumKotheDualEquiv g γ) ω ∂(μ γ)) * a γ| ≤
      |normProfile (directSumKotheDualEquiv g) γ * a γ| := by
  have h2 : ∫ ω, |u γ ω * (directSumKotheDualEquiv g γ) ω| ∂(μ γ) ≤
      ‖directSumKotheDualEquiv g γ‖ := (integral_congr_ae (Eventually.of_forall fun ω ↦
        congrArg abs (mul_comm (u γ ω) _))).trans_le <| (integral_abs_mul_le_norm_funKotheDual
          (directSumKotheDualEquiv g γ) (u γ)).trans_eq (by rw [hu γ, mul_one])
  rw [normProfile_dual_toFun_mul_abs (directSumKotheDualEquiv g) a γ, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_integral_le_integral_abs.trans h2) (abs_nonneg _)
/-- Contractive dual retraction `𝔛^× →L[ℝ] E^×` induced by unit fiber vectors `u`. -/
def seqDualRetract (u : ∀ γ, X γ) (hu : ∀ γ, ‖u γ‖ = 1) :
    FunctionKotheDualOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X)) →L[ℝ]
      KotheDual Γ E :=
  let toFun (g : FunctionKotheDualOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X))) :
      KotheDual Γ E :=
    ⟨fun γ ↦ ∫ ω, u γ ω * (directSumKotheDualEquiv g γ) ω ∂(μ γ), fun a ↦
      ((normProfile (directSumKotheDualEquiv g)).summable_abs_mul a).of_nonneg_of_le
        (fun _ ↦ abs_nonneg _) fun γ ↦ abs_fiber_integral_mul_le u hu g a γ⟩
  ({ toFun := toFun
     map_add' := fun g₁ g₂ ↦ KotheDual.ext (funext fun γ ↦ by
       change ∫ ω, u γ ω * (directSumKotheDualEquiv (g₁ + g₂) γ) ω ∂(μ γ) = _
       rw [map_add, DirectSumSeq.add_apply]
       exact (integral_congr_ae ((FunctionKotheDualOn.coe_add (directSumKotheDualEquiv g₁ γ)
         (directSumKotheDualEquiv g₂ γ)).mono fun _ hω ↦ by simp [hω, mul_add])).trans
           (integral_add ((directSumKotheDualEquiv g₁ γ).integrable_eval_mul (u γ))
             ((directSumKotheDualEquiv g₂ γ).integrable_eval_mul (u γ))))
     map_smul' := fun c g ↦ KotheDual.ext (funext fun γ ↦ by
       change ∫ ω, u γ ω * (directSumKotheDualEquiv (c • g) γ) ω ∂(μ γ) = _
       rw [map_smul, DirectSumSeq.smul_apply]
       exact (integral_congr_ae ((FunctionKotheDualOn.coe_smul c
         (directSumKotheDualEquiv g γ)).mono fun _ hω ↦ by simp [hω, mul_left_comm])).trans
         (integral_const_mul c _)) } :
    _ →ₗ[ℝ] _).mkContinuous 1 fun g ↦ by
      rw [one_mul, KotheDual.norm_def]
      refine csSup_le ⟨0, 0, by simp, by simp [coe_zero (Γ := Γ) (E := E)]⟩ fun _ ⟨a, ha, hr⟩ ↦
        hr ▸ (((toFun g).summable_abs_mul a).tsum_le_tsum (abs_fiber_integral_mul_le u hu g a)
          ((normProfile (directSumKotheDualEquiv g)).summable_abs_mul a)).trans
          ((tsum_abs_mul_le_norm_kotheDual _ a).trans (by
            rw [norm_normProfile, LinearIsometryEquiv.norm_map]
            exact mul_le_of_le_one_right (norm_nonneg _) ha))
@[simp, grind =] theorem seqDualRetract_apply (u : ∀ γ, X γ) (hu : ∀ γ, ‖u γ‖ = 1)
    (g : FunctionKotheDualOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X)))
    (γ : Γ) :
    seqDualRetract u hu g γ = ∫ ω, u γ ω * (directSumKotheDualEquiv g γ) ω ∂(μ γ) := by rfl
theorem integral_seqEmbed_mul_eq (u : ∀ γ, X γ) (hu : ∀ γ, ‖u γ‖ = 1) (a : E)
    (g : FunctionKotheDualOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X))) :
    ∫ q, directSumEval (seqEmbed (E := E) u hu a) q * g q ∂disjointUnionMeasure μ =
      ∑' γ, a γ * seqDualRetract u hu g γ :=
  (integral_directSumEval_mul_eq_tsum _ g).trans <| tsum_congr fun γ ↦ by
    rw [seqDualRetract_apply, ← integral_const_mul]
    exact integral_congr_ae ((IsKotheFunctionSpace.coe_smul (a γ) (u γ)).mono fun _ hω ↦ by
      dsimp only; rw [seqEmbed_apply, hω, Pi.smul_apply, smul_eq_mul, mul_assoc])
theorem isDirectSumCompatible_directSumWeakIdealTop_of (JE : Submodule ℝ (KotheDual Γ E))
    (JX : ∀ γ, Submodule ℝ (FunctionKotheDual (Ω γ) (μ γ) (X γ)))
    (J : Submodule ℝ (FunctionKotheDualOn (disjointUnionMeasure μ)
      (directSumEval (E := E) (X := X))))
    (hJ_coord : directSumCoordSimpleSubmodule μ (E := E) (X := X) ≤ J)
    (hC2 : ∀ γ (h : FunctionKotheDual (Ω γ) (μ γ) (X γ)), h ∈ JX γ →
      (directSumKotheDualEquiv (μ := μ) (E := E) (X := X)).symm (coordEmbed (E := KotheDual Γ E)
        (X := fun γ' ↦ FunctionKotheDual (Ω γ') (μ γ') (X γ')) γ h) ∈ J)
    (hC3 : ∀ g ∈ J, ∀ γ, directSumKotheDualEquiv g γ ∈ JX γ)
    (hC4 : ∀ (u : ∀ γ, X γ) (hu : ∀ γ, ‖u γ‖ = 1)
      (g : FunctionKotheDualOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X))),
      g ∈ J → seqDualRetract u hu g ∈ JE) :
    IsDirectSumCompatible (weakSeqIdealTop Γ E JE)
      (fun γ ↦ weakIdealTop (Ω γ) (μ γ) (X γ) (JX γ))
      (weakIdealTopOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X)) J) := by
  refine isDirectSumCompatible_iff.mpr
    ⟨isLinearCoarserTopology_directSumWeakIdealTop_of_coordSimple_le hJ_coord,
     fun γ ↦ isSeqContinuousWRT_iff.mpr fun _ _ hxs ↦ tendsto_weakIdealTopOn_iff.mpr fun h hh ↦
       by simpa only [coordProj_apply, ← integral_directSumEval_coordEmbed γ _ h,
            dualCoordEmbed_apply] using tendsto_weakIdealTopOn_iff.mp hxs _ (hC2 γ h hh),
     fun γ ↦ isSeqContinuousWRT_iff.mpr fun _ _ hvs ↦ tendsto_weakIdealTopOn_iff.mpr
       fun g hg ↦ ?_,
     fun u hu ↦ isSeqContinuousWRT_iff.mpr fun _ _ has ↦ tendsto_weakIdealTopOn_iff.mpr
       fun g hg ↦ by simpa [integral_seqEmbed_mul_eq] using
         tendsto_weakSeqIdealTop_iff.mp has _ (hC4 u hu g hg)⟩
  have heq (w : X γ) :
      ∫ q, directSumEval (coordEmbed (E := E) (X := X) γ w) q * g q ∂disjointUnionMeasure μ =
        ∫ ω, w ω * (directSumKotheDualEquiv g γ) ω ∂(μ γ) :=
    (integral_directSumEval_mul_eq_tsum _ g).trans <| (tsum_eq_single γ fun γ' hne ↦
      integral_eq_zero_of_ae <| (kotheFun_ae_zero (μ := μ γ')
        (fun x : X γ' ↦ ⇑x)).mono fun _ hω ↦ by
          rw [coordEmbed_apply_ne _ hne, hω, Pi.zero_apply, zero_mul]).trans
      (by simp [coordEmbed_apply_self])
  simpa [heq] using tendsto_weakIdealTopOn_iff.mp hvs _ (hC3 _ hg γ)
/-- **Lemma 4.c.2** (`σ(𝔛, 𝔛^×)`): compatible with `(σ(E, E^×), σ(X_γ, X_γ^×))`. -/
theorem isDirectSumCompatible_directSumWeakKotheDualTop :
    IsDirectSumCompatible (weakSeqIdealTop Γ E ⊤)
      (fun γ ↦ weakIdealTop (Ω γ) (μ γ) (X γ) ⊤)
      (weakIdealTopOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X)) ⊤) :=
  isDirectSumCompatible_directSumWeakIdealTop_of ⊤ (fun _ ↦ ⊤) ⊤ le_top
    (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
private lemma topologicalClosure_map_mem {A B : Type*} [TopologicalSpace A] [AddCommMonoid A]
    [Module ℝ A] [ContinuousAdd A] [ContinuousConstSMul ℝ A] [TopologicalSpace B]
    [AddCommMonoid B] [Module ℝ B] [ContinuousAdd B] [ContinuousConstSMul ℝ B]
    {S : Submodule ℝ A} {T : Submodule ℝ B} (f : A →L[ℝ] B) (hf : ∀ x ∈ S, f x ∈ T) {x : A}
    (hx : x ∈ S.topologicalClosure) : f x ∈ T.topologicalClosure :=
  ((T.isClosed_topologicalClosure.preimage f.continuous).closure_subset_iff.mpr fun _ hy ↦
    Submodule.le_topologicalClosure _ (hf _ hy)) hx
private lemma coordProj_directSumKotheDual_mem_funSimpleClosure
    {g : FunctionKotheDualOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X))}
    (hg : g ∈ funSimpleClosure (disjointUnionMeasure μ) (directSumEval (E := E) (X := X)))
    (γ : Γ) : directSumKotheDualEquiv g γ ∈ funSimpleClosure (μ γ) (fun x : X γ ↦ ⇑x) := by
  let T := (coordProj (E := KotheDual Γ E)
    (X := fun γ' ↦ FunctionKotheDual (Ω γ') (μ γ') (X γ')) γ).comp
    (directSumKotheDualEquiv (μ := μ) (E := E) (X := X)).toLinearIsometry.toContinuousLinearMap
  have hT (x) : T x = directSumKotheDualEquiv x γ := coordProj_apply γ _
  rw [← hT g]; refine topologicalClosure_map_mem
    (S := funSimpleSubmodule (disjointUnionMeasure μ) _) (T := funSimpleSubmodule (μ γ) _)
    T (fun h hh ↦ ?_) hg
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, hfin, hae⟩ := hx
    refine Submodule.subset_span ⟨Sigma.mk γ ⁻¹' s, (measurableEmbedding_sigmaMk γ).measurable hs,
      ((le_tsum (f := fun γ' ↦ μ γ' (Sigma.mk γ' ⁻¹' s)) γ).trans_eq
        (disjointUnionMeasure_apply μ hs).symm).trans_lt hfin, ?_⟩
    rw [hT x]; filter_upwards [directSumKotheDualEquiv_apply_ae x γ,
      (ae_disjointUnion_iff μ).mp hae γ] with ω hω ha; rw [hω, ha]; rfl
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih
private lemma coordEmbed_funSimpleClosure_mem (γ : Γ) {h : FunctionKotheDual (Ω γ) (μ γ) (X γ)}
    (hh : h ∈ funSimpleClosure (μ γ) (fun x : X γ ↦ ⇑x)) :
    (directSumKotheDualEquiv (μ := μ) (E := E) (X := X)).symm (coordEmbed (E := KotheDual Γ E)
      (X := fun γ' ↦ FunctionKotheDual (Ω γ') (μ γ') (X γ')) γ h) ∈
        directSumCoordSimpleClosure μ (E := E) (X := X) :=
  topologicalClosure_map_mem (S := funSimpleSubmodule (μ γ) _)
    (dualCoordEmbed (E := E) (X := X) μ γ) (fun k hk ↦ le_iSup (fun γ ↦ (funSimpleSubmodule
      (μ γ) (fun x : X γ ↦ ⇑x)).map (dualCoordEmbed (E := E) (X := X) μ γ).toLinearMap)
      γ ⟨k, hk, rfl⟩) hh
/-- **Repair A**: `σ(𝔛, Λ^⊕_{𝔛^×})` is unconditionally `⊕`-compatible. -/
theorem isDirectSumCompatible_directSumWeakCoordSimpleClosureTop :
    IsDirectSumCompatible (weakSeqIdealTop Γ E (seqSimpleClosure Γ E))
      (fun γ ↦ weakIdealTop (Ω γ) (μ γ) (X γ) (funSimpleClosure (μ γ) (fun x : X γ ↦ ⇑x)))
      (weakIdealTopOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X))
        (directSumCoordSimpleClosure μ)) := by
  refine isDirectSumCompatible_directSumWeakIdealTop_of (seqSimpleClosure Γ E)
    (fun γ ↦ funSimpleClosure (μ γ) (fun x : X γ ↦ ⇑x)) (directSumCoordSimpleClosure μ)
    (Submodule.le_topologicalClosure _) (fun γ _ hh ↦ coordEmbed_funSimpleClosure_mem γ hh)
    (fun _ hg γ ↦ coordProj_directSumKotheDual_mem_funSimpleClosure
      (directSumCoordSimpleClosure_le_funSimpleClosure μ hg) γ) fun u hu g hg ↦ ?_
  refine topologicalClosure_map_mem (S := directSumCoordSimpleSubmodule μ) (seqDualRetract u hu)
    ((iSup_le fun γ ↦ Submodule.map_le_iff_le_comap.mpr fun h _ ↦ ?_) :
      directSumCoordSimpleSubmodule μ (E := E) (X := X) ≤
        Submodule.comap (seqDualRetract u hu).toLinearMap (seqSimpleSubmodule Γ E)) hg
  have heq : seqDualRetract u hu (dualCoordEmbed (E := E) (X := X) μ γ h) =
      (∫ ω, u γ ω * h ω ∂(μ γ)) • seqSingle Γ (KotheDual Γ E) γ := by
    refine KotheDual.ext (funext fun γ' ↦ ?_)
    have h2 : ((∫ ω, u γ ω * h ω ∂(μ γ)) • seqSingle Γ (KotheDual Γ E) γ) γ' =
        (∫ ω, u γ ω * h ω ∂(μ γ)) * CoeFun.coe (seqSingle Γ (KotheDual Γ E) γ) γ' :=
      coe_smul (Γ := Γ) (E := KotheDual Γ E) _ _ γ'
    change seqDualRetract u hu (dualCoordEmbed (E := E) (X := X) μ γ h) γ' = _
    rw [seqDualRetract_apply, h2, dualCoordEmbed_apply, LinearIsometryEquiv.apply_symm_apply]
    by_cases hγ : γ' = γ
    · subst hγ; rw [show CoeFun.coe (seqSingle Γ (KotheDual Γ E) γ') γ' = 1 from
        seqSingle_apply_self (Γ := Γ) (E := KotheDual Γ E) γ', coordEmbed_apply_self, mul_one]
    · rw [show CoeFun.coe (seqSingle Γ (KotheDual Γ E) γ) γ' = 0 from
        seqSingle_apply_ne (Γ := Γ) (E := KotheDual Γ E) hγ, mul_zero]
      have h0 := coordEmbed_apply_ne (E := KotheDual Γ E)
        (X := fun γ'' ↦ FunctionKotheDual (Ω γ'') (μ γ'') (X γ'')) h hγ
      exact integral_eq_zero_of_ae <| (FunctionKotheDualOn.coe_zero (μ := μ γ')
        (eval := fun x : X γ' ↦ ⇑x)).mono fun ω hω ↦ by
          change _ * ⇑(coordEmbed (E := KotheDual Γ E)
            (X := fun γ'' ↦ FunctionKotheDual (Ω γ'') (μ γ'') (X γ'')) γ h γ') ω = 0
          rw [h0, hω]; simp
  change seqDualRetract u hu (dualCoordEmbed (E := E) (X := X) μ γ h) ∈ seqSimpleSubmodule Γ E
  rw [heq]; exact Submodule.smul_mem _ _ (seqSingle_mem_seqSimpleSubmodule γ)
private lemma isDirectSumCompatible_directSumWeakFunSimpleClosureTop_of
    (JE : Submodule ℝ (KotheDual Γ E))
    (hC4 : ∀ (u : ∀ γ, X γ) (hu : ∀ γ, ‖u γ‖ = 1)
      (g : FunctionKotheDualOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X))),
      g ∈ funSimpleClosure (disjointUnionMeasure μ) (directSumEval (E := E) (X := X)) →
        seqDualRetract u hu g ∈ JE) :
    IsDirectSumCompatible (weakSeqIdealTop Γ E JE)
      (fun γ ↦ weakIdealTop (Ω γ) (μ γ) (X γ) (funSimpleClosure (μ γ) (fun x : X γ ↦ ⇑x)))
      (weakIdealTopOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X))
        (funSimpleClosure (disjointUnionMeasure μ) (directSumEval (E := E) (X := X)))) :=
  isDirectSumCompatible_directSumWeakIdealTop_of JE
    (fun γ ↦ funSimpleClosure (μ γ) (fun x : X γ ↦ ⇑x))
    (funSimpleClosure (disjointUnionMeasure μ) (directSumEval (E := E) (X := X)))
    ((directSumCoordSimpleSubmodule_le_funSimpleSubmodule μ).trans
      (Submodule.le_topologicalClosure _))
    (fun γ _ hh ↦ directSumCoordSimpleClosure_le_funSimpleClosure μ
      (coordEmbed_funSimpleClosure_mem γ hh))
    (fun _ hg γ ↦ coordProj_directSumKotheDual_mem_funSimpleClosure hg γ) hC4
/-- **Repair B**: If `Λ_{E^×} = E^×`, then `σ(𝔛, Λ_{𝔛^×})` is `⊕`-compatible with
`(σ(E, Λ_{E^×}), σ(X_γ, Λ_{X_γ^×}))`. -/
theorem isDirectSumCompatible_directSumWeakFunSimpleClosureTop_of_seqSimpleClosure_eq_top
    (hE : seqSimpleClosure Γ E = ⊤) :
    IsDirectSumCompatible (weakSeqIdealTop Γ E (seqSimpleClosure Γ E))
      (fun γ ↦ weakIdealTop (Ω γ) (μ γ) (X γ) (funSimpleClosure (μ γ) (fun x : X γ ↦ ⇑x)))
      (weakIdealTopOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X))
        (funSimpleClosure (disjointUnionMeasure μ) (directSumEval (E := E) (X := X)))) :=
  isDirectSumCompatible_directSumWeakFunSimpleClosureTop_of (seqSimpleClosure Γ E)
    fun _ _ _ _ ↦ by rw [hE]; trivial
/-- **Repair C**: `σ(𝔛, Λ_{𝔛^×})` is unconditionally `⊕`-compatible with
`(σ(E, E^×), σ(X_γ, Λ_{X_γ^×}))`. -/
theorem isDirectSumCompatible_directSumWeakFunSimpleClosureTop_kotheDual :
    IsDirectSumCompatible (weakSeqIdealTop Γ E ⊤)
      (fun γ ↦ weakIdealTop (Ω γ) (μ γ) (X γ) (funSimpleClosure (μ γ) (fun x : X γ ↦ ⇑x)))
      (weakIdealTopOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X))
        (funSimpleClosure (disjointUnionMeasure μ) (directSumEval (E := E) (X := X)))) :=
  isDirectSumCompatible_directSumWeakFunSimpleClosureTop_of ⊤ fun _ _ _ _ ↦ trivial
end DirectSumWeakCompat

/-- For `E = ℓ²(ℕ)`, every element of `E^×` is norm-approximated by finitely supported
sequences: `seqSimpleClosure ℕ (lp (fun _ : ℕ ↦ ℝ) 2) = ⊤`. -/
theorem seqSimpleClosure_lp_two_eq_top :
    seqSimpleClosure ℕ (lp (fun _ : ℕ ↦ ℝ) 2) = ⊤ := by
  classical
  rw [eq_top_iff]; intro φ _
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  have h2_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h2_eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hN_le (N : ℕ) : ∑ n ∈ Finset.range N, (φ n) ^ 2 ≤ ‖φ‖ ^ 2 := by
    let y : lp (fun _ : ℕ ↦ ℝ) 2 :=
      ∑ n ∈ Finset.range N, φ n • lp.single (2 : ℝ≥0∞) n (1 : ℝ)
    have hy_coe (k : ℕ) : (y : ℕ → ℝ) k = if k ∈ Finset.range N then φ k else 0 := by
      have hterm (n : ℕ) :
          (⇑(φ n • lp.single (2 : ℝ≥0∞) n (1 : ℝ)) : ℕ → ℝ) k =
            if k = n then φ n else 0 := by
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
        by_cases h : k = n <;> simp [h]
      change (⇑(∑ n ∈ Finset.range N, φ n • lp.single (2 : ℝ≥0∞) n (1 : ℝ)) : ℕ → ℝ) k = _
      rw [lp.coeFn_sum, Finset.sum_apply]
      simp_rw [hterm]
      by_cases hk : k ∈ Finset.range N
      · rw [Finset.sum_eq_single k]
        · simp [hk]
        · intro n _ hnk; simp [hnk.symm]
        · intro h; exact absurd hk h
      · simp only [hk, ↓reduceIte]
        exact Finset.sum_eq_zero fun n hn ↦ by
          have hnk : k ≠ n := fun h ↦ hk (h ▸ hn)
          simp [hnk]
    have hy_norm_sq : ‖y‖ ^ 2 = ∑ n ∈ Finset.range N, (φ n) ^ 2 := by
      have h1 := lp.norm_rpow_eq_tsum h2_pos y
      rw [h2_eq, Real.rpow_two] at h1
      rw [h1, tsum_eq_sum (s := Finset.range N) fun k hk ↦ by simp [hy_coe k, hk]]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [hy_coe k, hk, Real.norm_eq_abs]
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun n _ ↦ sq_nonneg (φ n)) with h0 | hpos
    · rw [← h0]; exact sq_nonneg _
    · have hy_pos : 0 < ‖y‖ := by
        by_contra! hle
        have hy0 : ‖y‖ = 0 := le_antisymm hle (norm_nonneg y)
        rw [hy0] at hy_norm_sq; norm_num at hy_norm_sq; linarith
      have hpair : ∑ n ∈ Finset.range N, (φ n) ^ 2 ≤ ‖φ‖ * ‖y‖ := by
        calc ∑ n ∈ Finset.range N, (φ n) ^ 2
            = ∑ n ∈ Finset.range N, |φ n * y n| := Finset.sum_congr rfl fun n hn ↦ by
                rw [hy_coe n, ite_eq_left_iff.mpr fun h ↦ absurd hn h, ← sq,
                  abs_of_nonneg (sq_nonneg _)]
          _ ≤ ∑' n, |φ n * y n| := (φ.summable_abs_mul y).sum_le_tsum (Finset.range N)
              fun _ _ ↦ abs_nonneg _
          _ ≤ ‖φ‖ * ‖y‖ := tsum_abs_mul_le_norm_kotheDual φ y
      have hy_le : ‖y‖ ≤ ‖φ‖ := by nlinarith
      rw [← hy_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg y) hy_le 2
  have hφ_sum : Summable (fun n : ℕ ↦ (φ n) ^ 2) :=
    summable_of_sum_le (fun n ↦ sq_nonneg (φ n)) fun s ↦ by
      obtain ⟨N, hN⟩ := s.exists_nat_subset_range
      exact (Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ ↦ sq_nonneg _).trans (hN_le N)
  let ψ : ℕ → KotheDual ℕ (lp (fun _ : ℕ ↦ ℝ) 2) := fun N ↦
    ∑ n ∈ Finset.range N, φ n • seqSingle ℕ (KotheDual ℕ (lp (fun _ : ℕ ↦ ℝ) 2)) n
  have hψ_mem (N : ℕ) : ψ N ∈ seqSimpleSubmodule ℕ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (seqSingle_mem_seqSimpleSubmodule n)
  have hψ_coe (N k : ℕ) :
      (φ - ψ N) k = if k ∈ Finset.range N then 0 else φ k := by
    change φ k - CoeFun.coe (ψ N) k = _
    simp only [ψ, coe_sum, coe_smul, seqSingle_apply]
    by_cases hk : k ∈ Finset.range N
    · rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro n _ hnk; simp [hnk.symm]
      · intro h; exact absurd hk h
    · simp only [hk, ↓reduceIte, sub_eq_self]
      exact Finset.sum_eq_zero fun n hn ↦ by
        have hnk : k ≠ n := fun h ↦ hk (h ▸ hn)
        simp [hnk]
  have htail_sum (N : ℕ) : Summable (fun n : ℕ ↦ ((φ - ψ N) n) ^ 2) :=
    hφ_sum.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ by
      rw [hψ_coe N n]; split_ifs <;> simp [sq_nonneg]
  have hnorm_le (N : ℕ) : ‖φ - ψ N‖ ≤ Real.sqrt (∑' n : ℕ, ((φ - ψ N) n) ^ 2) := by
    rw [KotheDual.norm_def]
    refine csSup_le ⟨0, 0, by simp, by
      simp [coe_zero (Γ := ℕ) (E := lp (fun _ : ℕ ↦ ℝ) 2)]⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz_sum : Summable (fun n : ℕ ↦ ‖z n‖ ^ 2) := by
      simpa [h2_eq, Real.rpow_two] using (lp.memℓp z).summable h2_pos
    have hz_tsum : ∑' n : ℕ, ‖z n‖ ^ 2 ≤ 1 := by
      have h1 : ‖z‖ ^ 2 = ∑' n : ℕ, ‖z n‖ ^ 2 := by
        simpa [h2_eq, Real.rpow_two] using lp.norm_rpow_eq_tsum h2_pos z
      rw [← h1]
      exact (pow_le_pow_left₀ (norm_nonneg z) hz 2).trans_eq (one_pow 2)
    refine ((φ - ψ N).summable_abs_mul z).tsum_le_of_sum_le fun s ↦ ?_
    obtain ⟨M, hM⟩ := s.exists_nat_subset_range
    refine (Finset.sum_le_sum_of_subset_of_nonneg hM fun _ _ _ ↦ abs_nonneg _).trans ?_
    calc ∑ n ∈ Finset.range M, |(φ - ψ N) n * z n|
        = ∑ n ∈ Finset.range M, |(φ - ψ N) n| * ‖z n‖ :=
            Finset.sum_congr rfl fun n _ ↦ by rw [abs_mul, Real.norm_eq_abs]
      _ ≤ Real.sqrt (∑ n ∈ Finset.range M, |(φ - ψ N) n| ^ 2) *
            Real.sqrt (∑ n ∈ Finset.range M, ‖z n‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = Real.sqrt (∑ n ∈ Finset.range M, ((φ - ψ N) n) ^ 2) *
            Real.sqrt (∑ n ∈ Finset.range M, ‖z n‖ ^ 2) := by simp_rw [sq_abs]
      _ ≤ Real.sqrt (∑' n : ℕ, ((φ - ψ N) n) ^ 2) * Real.sqrt 1 :=
          mul_le_mul (Real.sqrt_le_sqrt ((htail_sum N).sum_le_tsum _ fun _ _ ↦ sq_nonneg _))
            (Real.sqrt_le_sqrt ((hz_sum.sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans hz_tsum))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (∑' n : ℕ, ((φ - ψ N) n) ^ 2) := by simp
  have htend : Tendsto (fun N : ℕ ↦ Real.sqrt (∑' n : ℕ, ((φ - ψ N) n) ^ 2)) atTop (𝓝 0) := by
    have hsub : ∀ N : ℕ,
        ∑' n : ℕ, ((φ - ψ N) n) ^ 2 = (∑' n : ℕ, (φ n) ^ 2) - ∑ n ∈ Finset.range N, (φ n) ^ 2 :=
      fun N ↦ by
        have h1 : (∑ n ∈ Finset.range N, (φ n) ^ 2) + ∑' n : ℕ, ((φ - ψ N) n) ^ 2 =
            ∑' n : ℕ, (φ n) ^ 2 := by
          rw [← (htail_sum N).sum_add_tsum_nat_add N]
          have hpart1 : ∑ n ∈ Finset.range N, ((φ - ψ N) n) ^ 2 = 0 :=
            Finset.sum_eq_zero fun n hn ↦ by simp [hψ_coe N n, hn]
          have hpart2 : ∑' k : ℕ, ((φ - ψ N) (k + N)) ^ 2 =
              ∑' k : ℕ, (φ (k + N)) ^ 2 :=
            tsum_congr fun k ↦ by
              have hk : k + N ∉ Finset.range N := by simp
              rw [hψ_coe N (k + N), ite_eq_right_iff.mpr fun h ↦ absurd h hk]
          rw [hpart1, zero_add, hpart2, hφ_sum.sum_add_tsum_nat_add N]
        linarith
    simp_rw [hsub]
    have hlim : Tendsto (fun N : ℕ ↦ (∑' n : ℕ, (φ n) ^ 2) - ∑ n ∈ Finset.range N, (φ n) ^ 2)
        atTop (𝓝 0) :=
      sub_self (∑' n : ℕ, (φ n) ^ 2) ▸
        (tendsto_const_nhds (x := ∑' n : ℕ, (φ n) ^ 2)).sub hφ_sum.hasSum.tendsto_sum_nat
    exact Real.sqrt_zero ▸ (Real.continuous_sqrt.tendsto 0).comp hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨ψ N, hψ_mem N, ?_⟩
  rw [dist_eq_norm]
  have hN' := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hN'
  exact (hnorm_le N).trans_lt hN'

/-- Unconditional non-degenerate witness of `σ(𝔛, Λ_{𝔛^×})` direct-sum compatibility on
`E = ℓ²(ℕ)` and `X_n = L²([0, 1])`. -/
theorem isDirectSumCompatible_directSumWeakFunSimpleClosureTop_lp_two_Lp_two :
    IsDirectSumCompatible
      (weakSeqIdealTop ℕ (lp (fun _ : ℕ ↦ ℝ) 2)
        (seqSimpleClosure ℕ (lp (fun _ : ℕ ↦ ℝ) 2)))
      (fun _ : ℕ ↦ weakIdealTop ℝ (volume.restrict (Icc (0 : ℝ) 1))
        (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)))
        (funBfsSimpleClosure ℝ (volume.restrict (Icc (0 : ℝ) 1))
          (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)))))
      (weakIdealTopOn (disjointUnionMeasure (fun _ : ℕ ↦ volume.restrict (Icc (0 : ℝ) 1)))
        (directSumEval (E := lp (fun _ : ℕ ↦ ℝ) 2)
          (X := fun _ : ℕ ↦ Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))))
        (funSimpleClosure (disjointUnionMeasure (fun _ : ℕ ↦ volume.restrict (Icc (0 : ℝ) 1)))
          (directSumEval (E := lp (fun _ : ℕ ↦ ℝ) 2)
            (X := fun _ : ℕ ↦ Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)))))) :=
  isDirectSumCompatible_directSumWeakFunSimpleClosureTop_of_seqSimpleClosure_eq_top
    (Ω := fun _ : ℕ ↦ ℝ)
    (μ := fun _ : ℕ ↦ volume.restrict (Icc (0 : ℝ) 1))
    (X := fun _ : ℕ ↦ Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)))
    seqSimpleClosure_lp_two_eq_top
end WeakIdealTopologies

/-! ### 3. Errata Counterexamples for §4.c -/

section Errata4c
/-- Weighted Lebesgue measure `2^{-(n+1)} · vol|_{[0,1]}` on `ℝ` (`m(Δ) = 1`). -/
def weightedUnitIccMeasure (n : ℕ) : Measure ℝ :=
  ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • volume.restrict (Icc (0 : ℝ) 1)
theorem weightedUnitIccMeasure_Icc (n : ℕ) :
    weightedUnitIccMeasure n (Icc (0 : ℝ) 1) = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
  simp [weightedUnitIccMeasure, Real.volume_Icc]
instance instIsFiniteMeasureWeightedUnitIccMeasure (n : ℕ) :
    IsFiniteMeasure (weightedUnitIccMeasure n) :=
  ⟨by simp [weightedUnitIccMeasure, Real.volume_Icc]⟩
theorem disjointUnionMeasure_weightedUnitIccMeasure_univ :
    disjointUnionMeasure weightedUnitIccMeasure Set.univ = 1 := by
  rw [disjointUnionMeasure_apply weightedUnitIccMeasure MeasurableSet.univ]
  simp_rw [show ∀ n : ℕ, weightedUnitIccMeasure n (@Sigma.mk ℕ (fun _ ↦ ℝ) n ⁻¹' Set.univ) =
      (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ n from fun n ↦ by
    simp [weightedUnitIccMeasure, Real.volume_Icc, pow_succ'], ENNReal.tsum_mul_left,
    ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
private abbrev μw := weightedUnitIccMeasure
private abbrev mΔ := disjointUnionMeasure weightedUnitIccMeasure
private abbrev ℓ1 : Type := lp (fun _ : ℕ ↦ ℝ) 1
private abbrev ℓinf : Type := lp (fun _ : ℕ ↦ ℝ) ∞
private abbrev L1w (n : ℕ) : Type := Lp ℝ 1 (μw n)
private lemma μw_Icc_ne_top (n : ℕ) : μw n (Icc (0 : ℝ) 1) ≠ ∞ :=
  weightedUnitIccMeasure_Icc n ▸ ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)
private def unitWeightedIccL1 (n : ℕ) : L1w n :=
  (2 : ℝ) ^ (n + 1) • indicatorConstLp 1 measurableSet_Icc (μw_Icc_ne_top n) 1
private lemma unitWeightedIccL1_ae (n : ℕ) : (⇑(unitWeightedIccL1 n) : ℝ → ℝ) =ᵐ[μw n]
    (Icc (0 : ℝ) 1).indicator fun _ ↦ (2 : ℝ) ^ (n + 1) := by
  filter_upwards [Lp.coeFn_smul ((2 : ℝ) ^ (n + 1)) (indicatorConstLp 1 measurableSet_Icc
    (μw_Icc_ne_top n) (1 : ℝ)), indicatorConstLp_coeFn (μ := μw n) (p := 1)
    (s := Icc (0 : ℝ) 1) (c := (1 : ℝ))] with ω h1 h2
  rw [show ⇑(unitWeightedIccL1 n) ω = _ from h1, Pi.smul_apply, smul_eq_mul, h2]
  by_cases h : ω ∈ Icc (0 : ℝ) 1 <;> simp [h]
private lemma norm_unitWeightedIccL1 (n : ℕ) : ‖unitWeightedIccL1 n‖ = 1 := by
  rw [unitWeightedIccL1, norm_smul, Real.norm_of_nonneg (by positivity), norm_indicatorConstLp
    (by norm_num) (by norm_num), norm_one, one_mul, Measure.real_def, weightedUnitIccMeasure_Icc,
    ENNReal.toReal_one, div_one, Real.rpow_one, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ← mul_pow]; norm_num
private lemma integral_abs_lp_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Lp ℝ 1 μ) : ∫ ω, |(⇑f) ω| ∂μ = ‖f‖ := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (memLp_one_iff_integrable.mp (Lp.memLp f)).abs.aestronglyMeasurable]
  simp_rw [Real.eNorm_eq_ofReal_abs]
private lemma lp_one_summable (z : ℓ1) : Summable fun n ↦ ‖z n‖ := by
  simpa [ENNReal.toReal_one, Real.rpow_one] using (lp.memℓp z).summable (by simp)
/-- Global (P4) fails for `(⨁_n L^∞(μ_n))_{ℓ¹}` even with `m(Δ) = 1 < ∞`. -/
theorem errata_directSum_not_mem_indicator :
    (disjointUnionMeasure weightedUnitIccMeasure Set.univ < ∞) ∧
      ¬ ∃ e : DirectSumSeq ℕ (lp (fun _ : ℕ ↦ ℝ) 1)
          (fun n ↦ Lp ℝ ∞ (weightedUnitIccMeasure n)),
        directSumEval e =ᵐ[disjointUnionMeasure weightedUnitIccMeasure]
          (Set.univ : Set (Σ _ : ℕ, ℝ)).indicator 1 := by
  refine ⟨disjointUnionMeasure_weightedUnitIccMeasure_univ.symm ▸ ENNReal.one_lt_top,
    fun ⟨e, he⟩ ↦ (by norm_num : ¬ (1 : ℝ) ≤ 0) <| ge_of_tendsto (lp_one_summable
      (normProfile (E := ℓ1) e)).tendsto_atTop_zero (Eventually.of_forall fun n ↦ ?_)⟩
  change 1 ≤ ‖CoeFun.coe (normProfile e) n‖
  rw [Real.norm_eq_abs, normProfile_apply e n, abs_of_nonneg (norm_nonneg _)]
  let ind : Lp ℝ ∞ (μw n) := indicatorConstLp ∞ measurableSet_Icc (μw_Icc_ne_top n) 1
  refine (by rw [norm_indicatorConstLp_top (by simp [weightedUnitIccMeasure_Icc]), norm_one] :
    ‖ind‖ = 1) ▸ kotheFun_norm_le_of_ae_coe_le (μ := μw n) (f := ind) (g := e n) ?_
  filter_upwards [(ae_disjointUnion_iff μw).mp he n, indicatorConstLp_coeFn (μ := μw n)
    (p := ∞) (s := Icc (0 : ℝ) 1) (c := (1 : ℝ))] with ω h1 h2
  have h1' : (⇑(e n) : ℝ → ℝ) ω = 1 := by
    rw [directSumEval_apply, Set.indicator_univ, Pi.one_apply] at h1; exact h1
  change |(⇑ind : ℝ → ℝ) ω| ≤ |(⇑(e n) : ℝ → ℝ) ω|; rw [h2, h1']
  by_cases h : ω ∈ Icc (0 : ℝ) 1 <;> simp [h]
/-- Global (P5) fails for `(⨁_n L¹(μ_n))_{ℓ^∞}` even with `m(Δ) = 1 < ∞`. -/
theorem errata_directSum_not_exists_integral_le :
    (disjointUnionMeasure weightedUnitIccMeasure Set.univ < ∞) ∧
      ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ f : DirectSumSeq ℕ (lp (fun _ : ℕ ↦ ℝ) ∞)
          (fun n ↦ Lp ℝ 1 (weightedUnitIccMeasure n)),
        ∫ q in Set.univ, |directSumEval f q| ∂disjointUnionMeasure weightedUnitIccMeasure ≤
          C * ‖f‖ := by
  refine ⟨disjointUnionMeasure_weightedUnitIccMeasure_univ.symm ▸ ENNReal.one_lt_top,
    fun ⟨C, hC0, hC⟩ ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt C; let ind := seqFinsetIndicator ℕ ℓinf (Finset.range N)
  let f := seqEmbed (E := ℓinf) unitWeightedIccL1 norm_unitWeightedIccL1 ind
  have h_ind (n) : CoeFun.coe ind n = if n ∈ Finset.range N then (1 : ℝ) else 0 :=
    seqFinsetIndicator_apply (E := ℓinf) _ n
  have hf_norm : ‖f‖ ≤ 1 := ((seqEmbed (E := ℓinf) unitWeightedIccL1
    norm_unitWeightedIccL1).norm_map _).trans_le (lp.norm_le_of_forall_le (by norm_num) fun n ↦ by
      change |CoeFun.coe ind n| ≤ 1; rw [h_ind n]; split_ifs <;> norm_num)
  have hm : Integrable (fun q ↦ |directSumEval f q|) mΔ :=
    (integrable_disjointUnion_iff μw _).mpr
      ⟨fun n ↦ by simp_rw [directSumEval_apply]; exact ((Lp.memLp (f n)).integrable le_rfl).abs,
      summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ integral_eq_zero_of_ae <|
        (Lp.coeFn_zero ℝ 1 _).mono fun ω hω ↦ by
          have hf0 : f n = 0 := by simp [f, seqEmbed_apply, h_ind n, hn]
          dsimp only; rw [directSumEval_apply, hf0]
          change ‖|(⇑(0 : L1w n) : ℝ → ℝ) ω|‖ = 0; rw [hω]; simp⟩
  have hint : ∫ q in Set.univ, |directSumEval f q| ∂mΔ = (N : ℝ) := by
    rw [Measure.restrict_univ, integral_disjointUnion μw hm]
    simp_rw [directSumEval_apply]
    rw [tsum_congr fun n ↦ (by
      change ∫ ω, |(⇑(f n) : ℝ → ℝ) ω| ∂(μw n) = _
      rw [integral_abs_lp_one, seqEmbed_apply, norm_smul, norm_unitWeightedIccL1 n, mul_one,
        Real.norm_eq_abs, h_ind n]; split_ifs <;> simp :
      ∫ ω, |CoeFun.coe (f.toFun n) ω| ∂(μw n) = if n ∈ Finset.range N then 1 else 0),
      tsum_eq_sum (s := Finset.range N) fun _ hn ↦ by simp [hn], Finset.sum_congr rfl fun _ hn ↦
        ite_eq_left_iff.mpr fun h ↦ absurd hn h, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  exact hN.not_ge ((hint.ge.trans (hC f)).trans (mul_le_of_le_one_right hC0 hf_norm))
private lemma lp1_single_coe (k n : ℕ) :
    CoeFun.coe (lp.single 1 k (1 : ℝ) : ℓ1) n = if n = k then 1 else 0 := by
  change (lp.single 1 k (1 : ℝ) : ℕ → ℝ) n = _; by_cases h : n = k <;> simp [lp.single_apply, h]
private lemma lp1_hasFatouProperty : HasFatouProperty ℕ ℓ1 := by
  rw [hasFatouProperty_iff_def]; intro u x hu_nn hu_mono hu_pt hbdd; let M : ℝ := ⨆ n, ‖u n‖
  have hnorm (z : ℓ1) : ‖z‖ = ∑' n, ‖z n‖ := by
    simpa [ENNReal.toReal_one, Real.rpow_one] using lp.norm_rpow_eq_tsum (by simp) z
  have hsum (F : Finset ℕ) : ∑ n ∈ F, ‖x n‖ ≤ M := le_of_tendsto (tendsto_sum_finset F fun n _ ↦
    (hu_pt n).norm) (Eventually.of_forall fun k ↦ ((lp_one_summable (u k)).sum_le_tsum F
      fun _ _ ↦ norm_nonneg _).trans ((hnorm (u k)).symm ▸ le_ciSup hbdd k))
  refine ⟨⟨x, memℓp_gen' (C := M) fun F ↦ by simpa using hsum F⟩, fun _ ↦ rfl, le_antisymm
    (hnorm _ ▸ (lp_one_summable _).tsum_le_of_sum_le hsum) (ciSup_le fun k ↦
      norm_le_of_seqNonneg_of_seqLe (hu_nn k) (seqLe_iff.mpr fun n ↦ ge_of_tendsto (hu_pt n)
        (eventually_atTop.mpr ⟨k, fun m hm ↦ seqLe_iff.mp (hu_mono k m hm) n⟩)))⟩
private lemma lp1_single_tendsto_weakSeqIdeal :
    Tendsto (fun k : ℕ ↦ (lp.single 1 k (1 : ℝ) : ℓ1)) atTop
      (@nhds ℓ1 (weakSeqIdealTop ℕ ℓ1 (seqSimpleClosure ℕ ℓ1)) 0) := by
  rw [tendsto_weakSeqIdealTop_iff]; intro φ hφ; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨ψ, hψ_mem, hψ_dist⟩ := Metric.mem_closure_iff.mp hφ ε hε
  have hsupp : ∃ N : ℕ, ∀ k ≥ N, ψ k = 0 := by
    clear hψ_dist; induction hψ_mem using Submodule.span_induction with
    | mem _ hx => obtain ⟨F, hF⟩ := hx; exact ⟨F.sup id + 1, fun k hk ↦ by
        rw [hF k, Set.indicator_of_notMem fun h ↦
          (Nat.lt_succ_of_le (Finset.le_sup (f := id) h)).not_ge hk]⟩
    | zero => exact ⟨0, fun _ _ ↦ rfl⟩
    | add a b _ _ i₁ i₂ => obtain ⟨N₁, h₁⟩ := i₁; obtain ⟨N₂, h₂⟩ := i₂; exact ⟨max N₁ N₂,
        fun k hk ↦ show a k + b k = 0 by rw [h₁ k ((le_max_left _ _).trans hk),
          h₂ k ((le_max_right _ _).trans hk), add_zero]⟩
    | smul c _ _ i => obtain ⟨N, h₁⟩ := i; exact ⟨N, fun k hk ↦ show c * _ = 0 by simp [h₁ k hk]⟩
  obtain ⟨N, hN⟩ := hsupp; refine ⟨N, fun k hk ↦ ?_⟩; let ek : ℓ1 := lp.single 1 k (1 : ℝ)
  have hk1 : CoeFun.coe ek k = 1 := by simpa using lp1_single_coe k k
  have hle : |(φ - ψ) k| ≤ ‖φ - ψ‖ := by
    simpa [abs_mul, hk1] using (Summable.le_tsum ((φ - ψ).summable_abs_mul ek) k
      fun _ _ ↦ abs_nonneg _).trans ((tsum_abs_mul_le_norm_kotheDual (φ - ψ) ek).trans_eq
        (by rw [show ‖ek‖ = 1 by simp [ek, lp.norm_single], mul_one]))
  have hsum_ek : ∑' n, CoeFun.coe ek n * φ n = (φ - ψ) k := by
    rw [tsum_eq_single k fun n hne ↦ by
      rw [show CoeFun.coe ek n = 0 by simpa [hne] using lp1_single_coe k n, zero_mul]]
    change CoeFun.coe ek k * φ.toFun k = φ.toFun k - ψ.toFun k
    rw [hk1, one_mul, hN k hk, sub_zero]
  change dist (∑' n, CoeFun.coe ek n * φ n) (∑' n, CoeFun.coe (0 : ℓ1) n * φ n) < ε
  rw [hsum_ek, show ∑' n, CoeFun.coe (0 : ℓ1) n * φ n = 0 by simp [coe_zero (Γ := ℕ) (E := ℓ1)],
    Real.dist_eq, sub_zero]
  exact hle.trans_lt (by simpa [dist_eq_norm, norm_sub_rev] using hψ_dist)
/-- **Errata Counterexample to Lemma 4.c.2 for `σ(𝔛, Λ_{𝔛^×})`**:
for `E = ℓ¹(ℕ)` and `X_n = L¹(weightedUnitIccMeasure n)` (`m(Δ) = 1 < ∞`), `σ(𝔛, Λ_{𝔛^×})`
is NOT `⊕`-compatible wrt `(σ(E, Λ_{E^×}), σ(X_n, Λ_{X_n^×}))` (`main.tex` line 1854). -/
theorem errata_lemma_4_c_2_funSimpleClosure_counterexample :
    HasFatouProperty ℕ (lp (fun _ : ℕ ↦ ℝ) 1) ∧
      (∀ n, HasFunctionFatouProperty ℝ (weightedUnitIccMeasure n)
        (Lp ℝ 1 (weightedUnitIccMeasure n))) ∧
      HasFunctionFatouPropertyOn (disjointUnionMeasure weightedUnitIccMeasure)
        (directSumEval (E := lp (fun _ : ℕ ↦ ℝ) 1)
          (X := fun n ↦ Lp ℝ 1 (weightedUnitIccMeasure n))) ∧
      ¬ IsDirectSumCompatible
        (weakSeqIdealTop ℕ (lp (fun _ : ℕ ↦ ℝ) 1) (seqSimpleClosure ℕ (lp (fun _ : ℕ ↦ ℝ) 1)))
        (fun n ↦ weakIdealTop ℝ (weightedUnitIccMeasure n) (Lp ℝ 1 (weightedUnitIccMeasure n))
          (funBfsSimpleClosure ℝ (weightedUnitIccMeasure n) (Lp ℝ 1 (weightedUnitIccMeasure n))))
        (weakIdealTopOn (disjointUnionMeasure weightedUnitIccMeasure)
          (directSumEval (E := lp (fun _ : ℕ ↦ ℝ) 1)
            (X := fun n ↦ Lp ℝ 1 (weightedUnitIccMeasure n)))
          (funSimpleClosure (disjointUnionMeasure weightedUnitIccMeasure) directSumEval)) := by
  have hFX (n) : HasFunctionFatouProperty ℝ (μw n) (L1w n) :=
    hasFunctionFatouProperty_lp_one (μw n)
  refine ⟨lp1_hasFatouProperty, hFX, hasFunctionFatouPropertyOn_directSumSeq
    lp1_hasFatouProperty hFX, fun hCompat ↦ ?_⟩
  let g : FunctionKotheDualOn mΔ (directSumEval (E := ℓ1) (X := L1w)) :=
    ⟨AEEqFun.mk (fun _ ↦ 1) aestronglyMeasurable_const, fun f ↦
      ((integrable_disjointUnion_iff μw (fun q ↦ directSumEval f q)).mpr
        ⟨fun n ↦ by
          simp_rw [directSumEval_apply]; exact memLp_one_iff_integrable.mp (Lp.memLp (f n)),
          (lp_one_summable (normProfile f)).congr fun n ↦ by
            change ‖CoeFun.coe (normProfile f) n‖ = _
            rw [Real.norm_eq_abs, normProfile_apply f n, abs_of_nonneg (norm_nonneg _),
              ← integral_abs_lp_one]
            simp_rw [directSumEval_apply]
            exact integral_congr_ae (Eventually.of_forall fun ω ↦
              (Real.norm_eq_abs (⇑(f n) ω)).symm)⟩).congr ((ae_disjointUnion_iff μw).mpr fun n ↦
        ((ae_disjointUnion_iff μw).mp (AEEqFun.coeFn_mk (fun _ : (Σ _ : ℕ, ℝ) ↦ (1 : ℝ))
          aestronglyMeasurable_const) n).mono fun _ hω ↦ by dsimp only at hω ⊢; rw [hω, one_mul])⟩
  have hbad := tendsto_weakIdealTopOn_iff.mp (isSeqContinuousWRT_iff.mp
    ((isDirectSumCompatible_iff.mp hCompat).2.2.2 unitWeightedIccL1 norm_unitWeightedIccL1)
    lp1_single_tendsto_weakSeqIdeal) g (Submodule.le_topologicalClosure _ <|
      Submodule.subset_span ⟨Set.univ, MeasurableSet.univ,
        disjointUnionMeasure_weightedUnitIccMeasure_univ.symm ▸ ENNReal.one_lt_top,
        (AEEqFun.coeFn_mk (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const).trans
          (Eventually.of_forall fun _ ↦ by simp)⟩)
  have hval (k : ℕ) : ∫ q, directSumEval (seqEmbed (E := ℓ1) unitWeightedIccL1
      norm_unitWeightedIccL1 (lp.single 1 k 1)) q * g q ∂mΔ = 1 := by
    let yk := seqEmbed (E := ℓ1) unitWeightedIccL1 norm_unitWeightedIccL1 (lp.single 1 k 1)
    rw [show ∫ q, directSumEval yk q * g q ∂mΔ = _ from integral_directSumEval_mul_eq_tsum yk g,
      tsum_eq_single k fun n hne ↦ by
        change ∫ ω, (⇑(yk n) : ℝ → ℝ) ω * (directSumKotheDualEquiv g n) ω ∂_ = 0
        have hy0 : yk n = 0 := by
          dsimp only [yk]
          rw [seqEmbed_apply, lp1_single_coe, ite_eq_right_iff.mpr (by simp [hne]), zero_smul]
        exact integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 1 _).mono fun _ hω ↦ by
          change (⇑(yk n) : ℝ → ℝ) _ * _ = 0; rw [hy0, hω, Pi.zero_apply, zero_mul])]
    have hprod : (fun ω ↦ ⇑(yk k) ω * (directSumKotheDualEquiv g k) ω) =ᵐ[μw k]
        (Icc (0 : ℝ) 1).indicator fun _ ↦ (2 : ℝ) ^ (k + 1) := by
      have hyk : (⇑(yk k) : ℝ → ℝ) =ᵐ[μw k]
          (Icc (0 : ℝ) 1).indicator fun _ ↦ (2 : ℝ) ^ (k + 1) := by
        dsimp only [yk]; rw [seqEmbed_apply, lp1_single_coe, ite_eq_left_iff.mpr (by simp),
          one_smul]; exact unitWeightedIccL1_ae k
      filter_upwards [hyk, (directSumKotheDualEquiv_apply_ae g k).trans
        ((ae_disjointUnion_iff μw).mp (AEEqFun.coeFn_mk (fun _ ↦ (1 : ℝ))
          aestronglyMeasurable_const) k)] with ω hs hg
      rw [hs, hg, mul_one]
    change ∫ ω, ⇑(yk k) ω * (directSumKotheDualEquiv g k) ω ∂_ = 1
    rw [integral_congr_ae hprod, MeasureTheory.integral_indicator measurableSet_Icc,
      setIntegral_const, smul_eq_mul, Measure.real_def, weightedUnitIccMeasure_Icc,
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← mul_pow]; norm_num
  have h0 : ∫ q, directSumEval (0 : DirectSumSeq ℕ ℓ1 L1w) q * g q ∂mΔ = 0 :=
    integral_eq_zero_of_ae <| (kotheFun_ae_zero (μ := mΔ) (directSumEval (E := ℓ1)
      (X := L1w))).mono fun q hq ↦ by dsimp only; rw [hq, Pi.zero_apply, zero_mul]
  rw [map_zero] at hbad; simp_rw [hval, h0] at hbad
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hbad)
end Errata4c
end Papers.arxiv_2411_09430
