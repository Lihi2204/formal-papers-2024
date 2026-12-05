module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenrui Yu, Qiongxiu Li, Milan
   Lopuhaä-Zwakenberg, Mads Græsbøll Christensen, Richard Heusdens, "Provable Privacy Advantages
   of Decentralized Federated Learning via Distributed Optimization", arXiv:2407.09324 (v1),
   https://arxiv.org/abs/2407.09324v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2407_09324.LinearNoiseLemma

import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Multi-Letter AWGN Mutual Information Upper Bounds

Formalizes finite-variance Gaussian AWGN mutual information upper bounds and large-variance
vanishing (`I_P(T; (B, S + √v • N_unit)) → I_P(T; B)` as `v → ∞`) on finite-dimensional real
vectors, supporting `\label{thm_pas2}` `(b)` and `\label{rm.graNoisy}` from
`main.tex` under standard Lean axioms.

## Source correspondence

* `\label{thm_pas2}` `(b)` / `\label{pf.thm_pas2}` / `\label{rm.graNoisy}`
  (`main.tex:398-426, 751-760`): `hasLaw_smul_pi_gaussianReal`, `mutualInfoRV_add_gaussian_le`,
  `condMutualInfoRV_add_gaussian_le`, `tendsto_mutualInfoRV_add_gaussian`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2407_09324

section GaussianAWGNBounds

/-- Scaling an i.i.d. `N(0, 1)` random vector by `√v` yields an i.i.d. `N(0, v)` random
vector. -/
theorem hasLaw_smul_pi_gaussianReal {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {N_unit : Ω → ι → ℝ}
    (hN_meas : Measurable N_unit)
    (hN_law : HasLaw N_unit (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) (v : ℝ≥0) :
    HasLaw (fun ω i ↦ √(v : ℝ) * N_unit ω i)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 v) P := by
  refine ⟨by fun_prop, ?_⟩
  have hcomp : (fun ω i ↦ √(v : ℝ) * N_unit ω i) = (fun x i ↦ √(v : ℝ) * x i) ∘ N_unit := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) hN_meas, hN_law.map_eq]
  rw [Measure.pi_map_pi (f := fun (_ : ι) r ↦ √(v : ℝ) * r) (fun _ ↦ by fun_prop)]
  refine congrArg Measure.pi (funext fun _ ↦ ?_)
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1; ext; simp [Real.sq_sqrt v.coe_nonneg]

/-- Multi-letter scalar AWGN mutual information upper bound on random vectors
`S, N : Ω → ι → ℝ`: if `S ⟂ᵢ[P] N`, `N` has i.i.d. `N(0, v)` coordinates (`v ≠ 0`), and every
coordinate of `S` has finite second moment and variance `≤ M`, then
`I_P(S; S + N) ≤ (|ι| / 2) * log (1 + M / v)`. -/
theorem mutualInfoRV_add_gaussian_le {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {S N : Ω → ι → ℝ} (hS : Measurable S) (hN : Measurable N) (hind : S ⟂ᵢ[P] N)
    {v : ℝ≥0} (hv : v ≠ 0) (hN_law : HasLaw N (Measure.pi fun _ : ι ↦ gaussianReal 0 v) P)
    {M : ℝ} (hM : 0 ≤ M) (hmem : ∀ i : ι, MemLp (fun ω ↦ S ω i) 2 P)
    (hvar : ∀ i : ι, Var[fun ω ↦ S ω i; P] ≤ M) :
    mutualInfoRV S (fun ω ↦ S ω + N ω) P ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) / 2 * Real.log (1 + M / (v : ℝ))) := by
  let μ : Measure (ι → ℝ) := P.map S
  have hμ : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hS MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hjoint : P.map (fun ω ↦ (S ω, N ω)) = μ.prod (Measure.pi fun _ : ι ↦ gaussianReal 0 v) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hS.aemeasurable hN.aemeasurable).1 hind,
      hN_law.map_eq]
  have hadd : Measurable fun p : (ι → ℝ) × (ι → ℝ) ↦ (p.1, p.1 + p.2) := by fun_prop
  have hcomp : P.map (fun ω ↦ (S ω, S ω + N ω)) = μ ⊗ₘ awgnKernel ι v := by
    have hmap : P.map (fun ω ↦ (S ω, S ω + N ω)) =
        (P.map fun ω ↦ (S ω, N ω)).map (fun p ↦ (p.1, p.1 + p.2)) := by
      rw [Measure.map_map hadd (hS.prodMk hN)]; rfl
    rw [hmap, hjoint]
    ext E hE
    rw [Measure.map_apply hadd hE, Measure.prod_apply (hadd hE), Measure.compProd_apply hE]
    refine lintegral_congr fun x ↦ ?_
    have hshift : ((Measure.pi fun _ : ι ↦ gaussianReal 0 v).map (fun n ↦ x + n)) =
        awgnKernel ι v x := by
      have heq : (fun n : ι → ℝ ↦ x + n) = fun n i ↦ x i + n i := rfl
      have hawgn : awgnKernel ι v x = Measure.pi fun i : ι ↦ gaussianReal (x i) v := rfl
      rw [heq, Measure.pi_map_pi (f := fun i r ↦ x i + r) (fun _ ↦ by fun_prop), hawgn]
      refine congrArg Measure.pi (funext fun i ↦ ?_)
      rw [gaussianReal_map_const_add, zero_add]
    rw [← hshift, Measure.map_apply (by fun_prop) (measurable_prodMk_left hE)]
    rfl
  rw [mutualInfoRV_def]
  change mutualInfo (P.map fun ω ↦ (S ω, S ω + N ω)) ≤ _
  rw [hcomp, ← channelMutualInfo_def]
  refine channelMutualInfo_pi_gaussianReal_le μ hv hM (fun i ↦ ?_) (fun i ↦ ?_)
  · exact (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
      hS.aemeasurable).2 (hmem i)
  · rw [variance_map (measurable_pi_apply i).aemeasurable hS.aemeasurable]
    exact hvar i

/-- Conditional AWGN bound: when `N` is independent of `(T, B, S)` and has i.i.d. `N(0, v)`
coordinates (`v ≠ 0`), `I_P(T; S + N | B) ≤ (|ι| / 2) * log (1 + M / v)`. -/
theorem condMutualInfoRV_add_gaussian_le {Ω α β ι : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → α} {B : Ω → β} {S N : Ω → ι → ℝ}
    (hT : Measurable T) (hB : Measurable B) (hS : Measurable S) (hN : Measurable N)
    (hind : N ⟂ᵢ[P] (fun ω ↦ (T ω, B ω, S ω)))
    {v : ℝ≥0} (hv : v ≠ 0) (hN_law : HasLaw N (Measure.pi fun _ : ι ↦ gaussianReal 0 v) P)
    {M : ℝ} (hM : 0 ≤ M) (hmem : ∀ i : ι, MemLp (fun ω ↦ S ω i) 2 P)
    (hvar : ∀ i : ι, Var[fun ω ↦ S ω i; P] ≤ M) :
    condMutualInfoRV T (fun ω ↦ S ω + N ω) B P ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) / 2 * Real.log (1 + M / (v : ℝ))) := by
  have hSN : Measurable (fun ω ↦ S ω + N ω) := hS.add hN
  have h1 : condMutualInfoRV T (fun ω ↦ S ω + N ω) B P ≤
      mutualInfoRV (fun ω ↦ (T ω, B ω)) (fun ω ↦ S ω + N ω) P := by
    rw [mutualInfoRV_prod_left_eq_add hT.aemeasurable hSN.aemeasurable hB.aemeasurable]
    exact le_add_self
  have h2 : mutualInfoRV (fun ω ↦ (T ω, B ω)) (fun ω ↦ S ω + N ω) P ≤
      mutualInfoRV (fun ω ↦ ((T ω, B ω), S ω)) (fun ω ↦ S ω + N ω) P :=
    mutualInfoRV_comp_le ((hT.prodMk hB).prodMk hS).aemeasurable hSN.aemeasurable
      measurable_fst measurable_id
  have h3 : mutualInfoRV (fun ω ↦ ((T ω, B ω), S ω)) (fun ω ↦ S ω + N ω) P =
      mutualInfoRV S (fun ω ↦ S ω + N ω) P +
        condMutualInfoRV (fun ω ↦ (T ω, B ω)) (fun ω ↦ S ω + N ω) S P :=
    mutualInfoRV_prod_left_eq_add (hT.prodMk hB).aemeasurable hSN.aemeasurable hS.aemeasurable
  have h4 : condMutualInfoRV (fun ω ↦ (T ω, B ω)) (fun ω ↦ S ω + N ω) S P = 0 := by
    let assoc : α × β × (ι → ℝ) → (α × β) × (ι → ℝ) := fun p ↦ ((p.1, p.2.1), p.2.2)
    have hassoc : Measurable assoc :=
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)
    have hind' : N ⟂ᵢ[P] (fun ω ↦ ((T ω, B ω), S ω)) := hind.comp measurable_id hassoc
    exact condMutualInfoRV_eq_zero_of_indepFun_of_comp (hT.prodMk hB).aemeasurable
      hS.aemeasurable hN.aemeasurable (g := fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 + p.2)
      (by fun_prop) hind'
  have hindSN : S ⟂ᵢ[P] N := by
    let projS : α × β × (ι → ℝ) → ι → ℝ := fun p ↦ p.2.2
    exact (hind.comp measurable_id (measurable_snd.comp measurable_snd : Measurable projS)).symm
  calc condMutualInfoRV T (fun ω ↦ S ω + N ω) B P
      ≤ mutualInfoRV (fun ω ↦ ((T ω, B ω), S ω)) (fun ω ↦ S ω + N ω) P := h1.trans h2
    _ = mutualInfoRV S (fun ω ↦ S ω + N ω) P := by rw [h3, h4, add_zero]
    _ ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) / 2 * Real.log (1 + M / (v : ℝ))) :=
        mutualInfoRV_add_gaussian_le hS hN hindSN hv hN_law hM hmem hvar

/-- Large-variance AWGN vanishing theorem: if `N_unit` is i.i.d. `N(0, 1)` independent of
`(T, B, S)` and each coordinate of `S` has finite second moment, then as `v → ∞`,
`I_P(T; (B, S + √v • N_unit)) → I_P(T; B)`. -/
theorem tendsto_mutualInfoRV_add_gaussian {Ω α β ι : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → α} {B : Ω → β} {S N_unit : Ω → ι → ℝ}
    (hT : Measurable T) (hB : Measurable B) (hS : Measurable S) (hN : Measurable N_unit)
    (hind : N_unit ⟂ᵢ[P] (fun ω ↦ (T ω, B ω, S ω)))
    (hN_law : HasLaw N_unit (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P)
    (hmem : ∀ i : ι, MemLp (fun ω ↦ S ω i) 2 P) :
    Tendsto (fun v : ℝ≥0 ↦
        mutualInfoRV T (fun ω ↦ (B ω, fun i ↦ S ω i + √(v : ℝ) * N_unit ω i)) P)
      atTop (𝓝 (mutualInfoRV T B P)) := by
  let M : ℝ := ∑ i : ι, Var[fun ω ↦ S ω i; P]
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ variance_nonneg _ _
  have hvar : ∀ i : ι, Var[fun ω ↦ S ω i; P] ≤ M := fun i ↦
    Finset.single_le_sum (f := fun j ↦ Var[fun ω ↦ S ω j; P])
      (fun j _ ↦ variance_nonneg _ _) (Finset.mem_univ i)
  let upper : ℝ≥0 → ℝ≥0∞ := fun v ↦
    mutualInfoRV T B P + ENNReal.ofReal ((Fintype.card ι : ℝ) / 2 * Real.log (1 + M / (v : ℝ)))
  have hle_low : ∀ v : ℝ≥0, mutualInfoRV T B P ≤
      mutualInfoRV T (fun ω ↦ (B ω, fun i ↦ S ω i + √(v : ℝ) * N_unit ω i)) P := fun v ↦ by
    have hNv : Measurable fun ω i ↦ √(v : ℝ) * N_unit ω i := by fun_prop
    exact mutualInfoRV_comp_le hT.aemeasurable (hB.prodMk (hS.add hNv)).aemeasurable
      measurable_id measurable_fst
  have hle_high : ∀ᶠ v : ℝ≥0 in atTop,
      mutualInfoRV T (fun ω ↦ (B ω, fun i ↦ S ω i + √(v : ℝ) * N_unit ω i)) P ≤ upper v := by
    refine Filter.eventually_atTop.2 ⟨(1 : ℝ≥0), fun v hv1 ↦ ?_⟩
    have hv : v ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos hv1)
    let Nv : Ω → ι → ℝ := fun ω i ↦ √(v : ℝ) * N_unit ω i
    have hNv : Measurable Nv := by fun_prop
    have hSNv : Measurable fun ω ↦ S ω + Nv ω := hS.add hNv
    have hind_v : Nv ⟂ᵢ[P] (fun ω ↦ (T ω, B ω, S ω)) := by
      have hcomp : Nv = (fun x i ↦ √(v : ℝ) * x i) ∘ N_unit := rfl
      rw [hcomp]
      exact hind.comp (by fun_prop) measurable_id
    have hlaw_v : HasLaw Nv (Measure.pi fun _ : ι ↦ gaussianReal 0 v) P :=
      hasLaw_smul_pi_gaussianReal hN hN_law v
    have hswap : (fun ω ↦ (B ω, fun i ↦ S ω i + √(v : ℝ) * N_unit ω i)) =
        Prod.swap ∘ (fun ω ↦ (S ω + Nv ω, B ω)) := rfl
    rw [hswap, mutualInfoRV_comp_right_eq hT.aemeasurable (hSNv.prodMk hB).aemeasurable
        measurable_swap measurable_swap Prod.swap_leftInverse,
      mutualInfoRV_prod_right_eq_add hT.aemeasurable hSNv.aemeasurable hB.aemeasurable]
    exact add_le_add_right
      (condMutualInfoRV_add_gaussian_le hT hB hS hNv hind_v hv hlaw_v hM hmem hvar) _
  have hlog : Tendsto (fun v : ℝ≥0 ↦
      ENNReal.ofReal ((Fintype.card ι : ℝ) / 2 * Real.log (1 + M / (v : ℝ)))) atTop (𝓝 0) := by
    have hcoe : Tendsto (fun v : ℝ≥0 ↦ (v : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mpr tendsto_id
    have hdiv : Tendsto (fun v : ℝ≥0 ↦ M / (v : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hcoe
    have harg : Tendsto (fun v : ℝ≥0 ↦ 1 + M / (v : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hdiv
    have hln : Tendsto (fun v : ℝ≥0 ↦ Real.log (1 + M / (v : ℝ))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp harg
    have hmul : Tendsto (fun v : ℝ≥0 ↦
        (Fintype.card ι : ℝ) / 2 * Real.log (1 + M / (v : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hln
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmul
  have hup_tend : Tendsto upper atTop (𝓝 (mutualInfoRV T B P)) := by
    simpa [upper] using tendsto_const_nhds.add hlog
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tend
    (Filter.Eventually.of_forall hle_low) hle_high

end GaussianAWGNBounds

end Papers.arxiv_2407_09324
