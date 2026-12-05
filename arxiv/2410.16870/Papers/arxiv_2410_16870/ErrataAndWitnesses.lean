module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Khellaf, Aurélien Bellet, Julie Josse,
   "Federated Causal Inference: Multi-Study ATE Estimation beyond Meta-Analysis",
   arXiv:2410.16870 (v1), https://arxiv.org/abs/2410.16870. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2410_16870.AsymptoticATE
public import Papers.arxiv_2410_16870.UnbiasednessAndBias
public import Papers.arxiv_2410_16870.VarianceComparisons

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FinCases

/-!
# Concrete Multi-Study Witnesses and Compiled-Source Discrepancies Analysis

Constructs infinite-product probability spaces inhabiting `MultiStudySample`, proves intended-domain
non-vacuity for `arXiv:2410.16870v1`, and gives counterexamples and repaired theorems for four
compiled-source discrepancies:
1. Witnesses: `mkDiscreteMultiStudySample`, `exists_hetero_multiStudySample_witness`,
   `exists_homog_studyEffect_multiStudySample_witness`, `exists_finite_localFullRank_witness`.
2. Discrepancy 1 (`prop:sw_ivw_same_weights`, `main_aistats.tex:658`, `appendix.tex:358-520`):
   `trueFedLocalAVar`, `trueFedAggAVar`, `erratum1_*`.
3. Discrepancy 2 (`tab:taus_var`, `main_aistats.tex:819`): `table1PrintedMetaIVW`, `erratum2_*`.
4. Discrepancy 3 (`subsec:diff_means`, `main_aistats.tex:1149-1176`, `appendix.tex:724`):
   `erratum3a_betweenStudyCov_pos`, `erratum3b_pooledHetero_gt_homog`.
5. Discrepancy 4 (`def:GD_adj`, `main_aistats.tex:1291`, `appendix.tex:920-926`): `erratum4_*`.
-/

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2410_16870

/-! ### 1. Finite-Support Product Measure and Concrete `MultiStudySample` Constructor -/

@[expose] public section ConcreteMeasures

/-- Single-unit observation type `(H, W, X, ε)` for concrete $K = 2, d = 2$ witnesses. -/
abbrev DiscObs : Type := Fin 2 × Bool × (Fin 2 → ℝ) × ℝ

/-- Centered Rademacher covariate atom around `μ k` with diagonal variance `d k`. -/
noncomputable def discAtomX (μ d : Fin 2 → Fin 2 → ℝ) (k : Fin 2) (s : Bool × Bool) (j : Fin 2) :
    ℝ := μ k j + (if (if j = 0 then s.1 else s.2) then (1 : ℝ) else -1) * Real.sqrt (d k j)

/-- Discrete 16-atom joint law of `(H, W, X)` for $K = 2, d = 2$. -/
noncomputable def discreteHWXMeasure (ρ p : Fin 2 → ℝ) (μ d : Fin 2 → Fin 2 → ℝ) :
    Measure (Fin 2 × Bool × (Fin 2 → ℝ)) :=
  ∑ q : Fin 2 × Bool × Bool × Bool, ENNReal.ofReal (ρ q.1 * armProb (p q.1) q.2.1 / 4) •
    Measure.dirac (q.1, q.2.1, discAtomX μ d q.1 q.2.2)

/-- Symmetric two-point Rademacher noise law with variance `σ ^ 2`. -/
noncomputable def discreteEpsMeasure (σ : ℝ) : Measure ℝ :=
  ∑ b : Bool, ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac ((if b then (1 : ℝ) else -1) * σ)

/-- Single-observation product law on `DiscObs` with independent `(H, W, X)` and `ε`. -/
noncomputable def discreteObsMeasure (ρ p : Fin 2 → ℝ) (μ d : Fin 2 → Fin 2 → ℝ) (σ : ℝ) :
    Measure DiscObs :=
  ((discreteHWXMeasure ρ p μ d).prod (discreteEpsMeasure σ)).map
    fun p : (Fin 2 × Bool × (Fin 2 → ℝ)) × ℝ ↦ (p.1.1, p.1.2.1, p.1.2.2, p.2)

/-- Infinite-product probability measure on `ℕ → DiscObs` for i.i.d. multi-study sampling. -/
noncomputable def discreteSampleMeasure (ρ p : Fin 2 → ℝ) (μ d : Fin 2 → Fin 2 → ℝ) (σ : ℝ) :
    Measure (ℕ → DiscObs) :=
  Measure.infinitePi fun _ : ℕ ↦ discreteObsMeasure ρ p μ d σ

/-- Scaled asymptotic normality $\sqrt{n}(Z_n - \tau) \xrightarrow{d} \mathcal{N}(0, v)$. -/
abbrev ScaledGaussianCLT {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (τ v : ℝ) : Prop :=
  TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n * (Z n ω - τ)) atTop (id : ℝ → ℝ)
    (fun _ ↦ P) (gaussianReal 0 (Real.toNNReal v))

end ConcreteMeasures

public section ConcreteSampleBuilder

private lemma isProbabilityMeasure_finsetSum_dirac {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (w : ι → ℝ) (a : ι → α) (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    IsProbabilityMeasure (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (a i)) := by
  have huniv : ∀ t : Finset ι, (∑ i ∈ t, ENNReal.ofReal (w i) • Measure.dirac (a i)) Set.univ =
      ∑ i ∈ t, ENNReal.ofReal (w i) := fun t ↦ by
    classical induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, FunLike.coe_add, Pi.add_apply, smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, ih]
  exact ⟨by rw [huniv, ← ENNReal.ofReal_sum_of_nonneg hw, hsum, ENNReal.ofReal_one]⟩
private lemma memLp_finsetSum_dirac {α ι : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : ℝ≥0∞) (s : Finset ι) (w : ι → ℝ) (a : ι → α) {f : α → ℝ} :
    MemLp f p (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (a i)) := by
  classical induction s using Finset.induction_on with
  | empty => simp [MemLp]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((memLp_dirac (p := p) (by simp : ‖f (a i)‖ₑ < ∞)).smul_measure
      ENNReal.ofReal_ne_top).add_measure ih
private lemma integral_finsetSum_dirac {α ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset ι) (w : ι → ℝ) (a : ι → α)
    (hw : ∀ i ∈ s, 0 ≤ w i) {f : α → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (a i)) = ∑ i ∈ s, w i * f (a i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      integral_add_measure
        ((integrable_dirac (by simp : ‖f (a i)‖ₑ < ∞)).smul_measure ENNReal.ofReal_ne_top)
        (memLp_one_iff_integrable.mp (memLp_finsetSum_dirac 1 s w a)),
      integral_smul_measure, ENNReal.toReal_ofReal (hw i (Finset.mem_insert_self i s)),
      smul_eq_mul, integral_dirac' f (a i) hf.stronglyMeasurable,
      ih fun j hj ↦ hw j (Finset.mem_insert_of_mem hj)]
private lemma discreteHWX_weight_nonneg {ρ p : Fin 2 → ℝ} (hρ : ∀ k, 0 < ρ k) (hp0 : ∀ k, 0 < p k)
    (hp1 : ∀ k, p k < 1) (q : Fin 2 × Bool × Bool × Bool) :
    0 ≤ ρ q.1 * armProb (p q.1) q.2.1 / 4 := by
  have hpk : 0 < armProb (p q.1) q.2.1 := by
    cases q.2.1 with | true => exact hp0 q.1 | false => exact sub_pos.mpr (hp1 q.1)
  have := hρ q.1; positivity
private lemma isProbabilityMeasure_discreteHWX {ρ p : Fin 2 → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hρsum : ∑ k : Fin 2, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (μ d : Fin 2 → Fin 2 → ℝ) : IsProbabilityMeasure (discreteHWXMeasure ρ p μ d) := by
  refine isProbabilityMeasure_finsetSum_dirac Finset.univ _ _
    (fun q _ ↦ discreteHWX_weight_nonneg hρ hp0 hp1 q) ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, armProb_true, armProb_false]
  have ht : ∀ k : Fin 2, (ρ k * p k / 4 + ρ k * p k / 4 + (ρ k * p k / 4 + ρ k * p k / 4)) +
      (ρ k * (1 - p k) / 4 + ρ k * (1 - p k) / 4 + (ρ k * (1 - p k) / 4 + ρ k * (1 - p k) / 4)) =
      ρ k := fun k ↦ by ring
  simpa [ht] using hρsum
private lemma isProbabilityMeasure_discreteEps (σ : ℝ) :
    IsProbabilityMeasure (discreteEpsMeasure σ) :=
  isProbabilityMeasure_finsetSum_dirac Finset.univ _ _ (fun _ _ ↦ by norm_num)
    (by simp only [Fintype.sum_bool]; norm_num)

/-- The single-observation measure `discreteObsMeasure` is a probability measure. -/
lemma isProbabilityMeasure_discreteObsMeasure {ρ p : Fin 2 → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hρsum : ∑ k : Fin 2, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (μ d : Fin 2 → Fin 2 → ℝ) (σ : ℝ) : IsProbabilityMeasure (discreteObsMeasure ρ p μ d σ) := by
  have := isProbabilityMeasure_discreteHWX hρ hρsum hp0 hp1 μ d
  have := isProbabilityMeasure_discreteEps σ; rw [discreteObsMeasure]; infer_instance

/-- The infinite-product sample measure `discreteSampleMeasure` is a probability measure. -/
lemma isProbabilityMeasure_discreteSampleMeasure {ρ p : Fin 2 → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hρsum : ∑ k : Fin 2, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (μ d : Fin 2 → Fin 2 → ℝ) (σ : ℝ) :
    IsProbabilityMeasure (discreteSampleMeasure ρ p μ d σ) := by
  have := isProbabilityMeasure_discreteObsMeasure hρ hρsum hp0 hp1 μ d σ
  rw [discreteSampleMeasure]; infer_instance

private lemma map_eval0_comp {α : Type*} [MeasurableSpace α] {ρ p : Fin 2 → ℝ}
    (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : Fin 2, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (μ d : Fin 2 → Fin 2 → ℝ) (σ : ℝ) {f : DiscObs → α} (hf : Measurable f) :
    (discreteSampleMeasure ρ p μ d σ).map (fun ω ↦ f (ω 0)) =
      ((discreteHWXMeasure ρ p μ d).prod (discreteEpsMeasure σ)).map
        (fun p ↦ f (p.1.1, p.1.2.1, p.1.2.2, p.2)) := by
  have := isProbabilityMeasure_discreteObsMeasure hρ hρsum hp0 hp1 μ d σ
  rw [show (fun ω : ℕ → DiscObs ↦ f (ω 0)) = f ∘ (· 0) from rfl,
    ← Measure.map_map hf (measurable_pi_apply 0), discreteSampleMeasure,
    Measure.infinitePi_map_eval, discreteObsMeasure, Measure.map_map hf (by fun_prop)]; rfl
private lemma discAtomX_secondMoment {μ d : Fin 2 → Fin 2 → ℝ} (hd : ∀ k j, 0 < d k j)
    (k : Fin 2) (a b : Option (Fin 2)) :
    (4 : ℝ)⁻¹ * ∑ s : Bool × Bool,
        augmentVec (discAtomX μ d k s) a * augmentVec (discAtomX μ d k s) b =
      augmentedSecondMomentMatrix (μ k) (Matrix.diagonal (d k)) a b := by
  cases a <;> cases b
  · simp only [augmentVec_none, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool, nsmul_eq_mul, augmentedSecondMomentMatrix_none_none]; norm_num
  · rename_i j; fin_cases j <;>
      simp only [augmentVec_none, augmentVec_some, one_mul, discAtomX, Fintype.sum_prod_type,
        Fintype.sum_bool, augmentedSecondMomentMatrix_none_some] <;> norm_num <;> ring
  · rename_i i; fin_cases i <;>
      simp only [augmentVec_none, augmentVec_some, mul_one, discAtomX, Fintype.sum_prod_type,
        Fintype.sum_bool, augmentedSecondMomentMatrix_some_none] <;> norm_num <;> ring
  · rename_i i j; fin_cases i <;> fin_cases j <;>
      simp only [augmentVec_some, discAtomX, Fintype.sum_prod_type, Fintype.sum_bool,
        augmentedSecondMomentMatrix_some_some, Matrix.diagonal_apply] <;> norm_num
    · nlinarith [Real.mul_self_sqrt (hd k 0).le]
    · ring
    · ring
    · nlinarith [Real.mul_self_sqrt (hd k 1).le]

/-- Concrete `MultiStudySample` constructor on `(ℕ → DiscObs, discreteSampleMeasure ρ p μ d σ)`
with diagonal study covariances `Matrix.diagonal (d k)`. -/
noncomputable def mkDiscreteMultiStudySample
    (ρ p : Fin 2 → ℝ) (μ d : Fin 2 → Fin 2 → ℝ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : Fin 2, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (hd : ∀ k j, 0 < d k j) [IsProbabilityMeasure (discreteSampleMeasure ρ p μ d σ)] :
    MultiStudySample (ℕ → DiscObs) (Fin 2) (Fin 2) (discreteSampleMeasure ρ p μ d σ) := by
  have := isProbabilityMeasure_discreteObsMeasure hρ hρsum hp0 hp1 μ d σ
  have := isProbabilityMeasure_discreteHWX hρ hρsum hp0 hp1 μ d
  have := isProbabilityMeasure_discreteEps σ
  have hm_e : Measurable (fun z : DiscObs ↦ z.2.2.2) := by fun_prop
  have hm_h : Measurable (fun z : DiscObs ↦ (z.1, z.2.1, z.2.2.1)) := by fun_prop
  have hm_e0 : Measurable (fun ω : ℕ → DiscObs ↦ (ω 0).2.2.2) := hm_e.comp (measurable_pi_apply 0)
  have hm_h0 : Measurable (fun ω : ℕ → DiscObs ↦ ((ω 0).1, (ω 0).2.1, (ω 0).2.2.1)) :=
    hm_h.comp (measurable_pi_apply 0)
  have hmap_e : (discreteSampleMeasure ρ p μ d σ).map (fun ω ↦ (ω 0).2.2.2) =
      discreteEpsMeasure σ := by
    rw [map_eval0_comp hρ hρsum hp0 hp1 μ d σ hm_e]
    simp [Measure.map_snd_prod]
  have hmap_h : (discreteSampleMeasure ρ p μ d σ).map
      (fun ω ↦ ((ω 0).1, (ω 0).2.1, (ω 0).2.2.1)) = discreteHWXMeasure ρ p μ d := by
    rw [map_eval0_comp hρ hρsum hp0 hp1 μ d σ hm_h]
    simp [Measure.map_fst_prod]
  have heps : ∀ {f : ℝ → ℝ}, Measurable f → ∫ ω, f (ω 0).2.2.2 ∂discreteSampleMeasure ρ p μ d σ =
      (1 / 2 : ℝ) * f σ + (1 / 2) * f (-σ) := fun {f} hf ↦ by
    have h := integral_map (μ := discreteSampleMeasure ρ p μ d σ) hm_e0.aemeasurable
      hf.aestronglyMeasurable
    rw [hmap_e, discreteEpsMeasure,
      integral_finsetSum_dirac Finset.univ _ _ (fun _ _ ↦ by norm_num) hf] at h
    exact h.symm.trans (by simp only [Fintype.sum_bool]; norm_num)
  refine
    { obs := fun n ω ↦ ω n, meas_obs := measurable_pi_apply,
      indep_obs := iIndepFun_infinitePi (X := fun _ z ↦ z) (fun _ ↦ measurable_id),
      ident_obs := fun n ↦ ⟨(measurable_pi_apply n).aemeasurable,
        (measurable_pi_apply 0).aemeasurable,
        by simp only [discreteSampleMeasure, Measure.infinitePi_map_eval]⟩,
      indep_eps := by
        rw [indepFun_iff_map_prod_eq_prod_map_map hm_e0.aemeasurable hm_h0.aemeasurable,
          hmap_e, hmap_h, map_eval0_comp hρ hρsum hp0 hp1 μ d σ (hm_e.prodMk hm_h)]
        exact Measure.prod_swap,
      memLp_eps := (memLp_map_measure_iff aestronglyMeasurable_id hm_e0.aemeasurable).mp <| by
        rw [hmap_e]; exact memLp_finsetSum_dirac 2 Finset.univ _ _,
      memLp_X := fun j ↦ (memLp_map_measure_iff (g := fun u : Fin 2 × Bool × (Fin 2 → ℝ) ↦ u.2.2 j)
        (by fun_prop) hm_h0.aemeasurable).mp <| by
        rw [hmap_h]; exact memLp_finsetSum_dirac 2 Finset.univ _ _,
      σ := σ, hσ_nonneg := hσ,
      mean_eps := (heps (f := fun e : ℝ ↦ e) measurable_id).trans (by ring),
      sq_eps := (heps (f := fun e : ℝ ↦ e ^ 2) (by fun_prop)).trans (by ring),
      ρ := ρ, hρ_pos := hρ, hρ_sum := hρsum, p := p, hp_pos := hp0, hp_lt_one := hp1,
      μ := μ, S := fun k ↦ Matrix.diagonal (d k),
      hS_posDef := fun k ↦ Matrix.posDef_diagonal_iff.mpr (hd k),
      integral_ind_arm_augment_mul := fun k w a b ↦ ?_ }
  let F : Fin 2 × Bool × (Fin 2 → ℝ) → ℝ := fun u ↦
    if u.1 = k ∧ u.2.1 = w then augmentVec u.2.2 a * augmentVec u.2.2 b else 0
  have hm_aug (o : Option (Fin 2)) :
      Measurable (fun u : Fin 2 × Bool × (Fin 2 → ℝ) ↦ augmentVec u.2.2 o) := by
    cases o with | none => exact measurable_const | some j => simp only [augmentVec_some]; fun_prop
  have hmF : Measurable F := Measurable.ite
    ((measurable_fst (MeasurableSet.of_discrete (s := {k}))).inter
      ((measurable_fst.comp measurable_snd) (MeasurableSet.of_discrete (s := {w}))))
    ((hm_aug a).mul (hm_aug b)) measurable_const
  have h := integral_map (μ := discreteSampleMeasure ρ p μ d σ) hm_h0.aemeasurable
    (f := F) hmF.aestronglyMeasurable
  rw [hmap_h, discreteHWXMeasure, integral_finsetSum_dirac Finset.univ _ _
    (fun q _ ↦ discreteHWX_weight_nonneg hρ hp0 hp1 q) hmF] at h
  refine h.symm.trans ?_; simp only [F, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk]) (fun h ↦ absurd (mem_univ k) h),
    Finset.sum_eq_single w (fun w' _ hw' ↦ by simp [hw']) (fun h ↦ absurd (mem_univ w) h)]
  simp only [and_self, ↓reduceIte, ← discAtomX_secondMoment hd k a b, Fintype.sum_prod_type,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end ConcreteSampleBuilder

/-! ### 2. Shared Witness & Evaluation Helpers -/

@[expose] public section MainWitnessesAndErrata

private lemma scaledCLT_of_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {τ v : ℝ} {hv : 0 ≤ v}
    (h : TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n * (Z n ω - τ)) atTop (id : ℝ → ℝ)
      (fun _ ↦ P) (gaussianReal 0 (NNReal.mk v hv))) : ScaledGaussianCLT P Z τ v := by
  rwa [show NNReal.mk v hv = Real.toNNReal v from
    NNReal.coe_injective (Real.coe_toNNReal v hv).symm] at h
private lemma dotProduct_inv_mulVec_eq {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α ℝ}
    (hM : M.PosDef) {u v : α → ℝ} (h : M *ᵥ v = u) : u ⬝ᵥ (M⁻¹ *ᵥ u) = u ⬝ᵥ v := by
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_of_posDef hM),
    Matrix.one_mulVec]
private lemma dotProduct_diagonal_inv_mulVec {γ : Type*} [Fintype γ] [DecidableEq γ] {d : γ → ℝ}
    (hd : ∀ j, 0 < d j) (u : γ → ℝ) :
    u ⬝ᵥ ((Matrix.diagonal d)⁻¹ *ᵥ u) = ∑ j : γ, (u j) ^ 2 / d j := by
  have hs : Matrix.diagonal d *ᵥ (fun j ↦ u j / d j) = u := by
    ext j; simp [Matrix.mulVec_diagonal, mul_div_cancel₀ _ (hd j).ne']
  rw [dotProduct_inv_mulVec_eq (Matrix.posDef_diagonal_iff.mpr hd) hs, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
private lemma quadForm_diag_fin2 (d v : Fin 2 → ℝ) :
    quadForm (Matrix.diagonal d) v = d 0 * v 0 ^ 2 + d 1 * v 1 ^ 2 := by
  simp only [quadForm_def, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]; ring
private lemma mixtureCov_fin2 (w : Fin 2 → ℝ) (μ d : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) :
    mixtureCov w μ (fun k ↦ Matrix.diagonal (d k)) i j =
      w 0 * Matrix.diagonal (d 0) i j + w 1 * Matrix.diagonal (d 1) i j +
      w 0 * ((μ 0 i - (w 0 * μ 0 i + w 1 * μ 1 i)) * (μ 0 j - (w 0 * μ 0 j + w 1 * μ 1 j))) +
      w 1 * ((μ 1 i - (w 0 * μ 0 i + w 1 * μ 1 i)) * (μ 1 j - (w 0 * μ 0 j + w 1 * μ 1 j))) := by
  simp only [mixtureCov_def, withinStudyCov_def, betweenStudyCov_def, mixtureMean_apply,
    outerProd_apply, Matrix.add_apply, Matrix.smul_apply, Fin.sum_univ_two, smul_eq_mul,
    Pi.sub_apply]; ring
private lemma aVarPooledHetero_eval_of_solve {κ γ : Type*} [Fintype κ] [Nonempty κ] [Fintype γ]
    [DecidableEq γ] (σ : ℝ) {ρ p : κ → ℝ} (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : κ, ρ k = 1)
    (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) (μ : κ → γ → ℝ) {S : κ → Matrix γ γ ℝ}
    (hS : ∀ k, (S k).PosDef) (dβ vt vf : γ → ℝ)
    (hvt : mixtureCov (armStudyWeight ρ p true) μ S *ᵥ vt =
      mixtureMean ρ μ - mixtureMean (armStudyWeight ρ p true) μ)
    (hvf : mixtureCov (armStudyWeight ρ p false) μ S *ᵥ vf =
      mixtureMean ρ μ - mixtureMean (armStudyWeight ρ p false) μ) :
    aVarPooledHetero σ ρ p μ S dβ = aVarPooledHomog σ (pooledTreatProb ρ p) (mixtureCov ρ μ S) dβ +
      (σ ^ 2 / pooledTreatProb ρ p) * ((mixtureMean ρ μ - mixtureMean (armStudyWeight ρ p true) μ)
        ⬝ᵥ vt) + (σ ^ 2 / (1 - pooledTreatProb ρ p)) *
          ((mixtureMean ρ μ - mixtureMean (armStudyWeight ρ p false) μ) ⬝ᵥ vf) := by
  rw [aVarPooledHetero_eq_homog_add_shift σ hρ hρsum hp0 hp1 μ hS dβ,
    dotProduct_inv_mulVec_eq (mixtureCov_posDef (armStudyWeight_pos hρ hρsum hp0 hp1 true) μ hS)
      hvt, dotProduct_inv_mulVec_eq (mixtureCov_posDef
      (armStudyWeight_pos hρ hρsum hp0 hp1 false) μ hS) hvf]
private lemma exists_discSample_of_check {ρ p : Fin 2 → ℝ} (μ d : Fin 2 → Fin 2 → ℝ)
    (h : 0 < ρ 0 ∧ 0 < ρ 1 ∧ ρ 0 + ρ 1 = 1 ∧ 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1 ∧
      0 < d 0 0 ∧ 0 < d 0 1 ∧ 0 < d 1 0 ∧ 0 < d 1 1) :
    ∃ (_ : IsProbabilityMeasure (discreteSampleMeasure ρ p μ d 1))
      (ms : MultiStudySample (ℕ → DiscObs) (Fin 2) (Fin 2) (discreteSampleMeasure ρ p μ d 1)),
      ms.σ = 1 ∧ ms.ρ = ρ ∧ ms.p = p ∧ ms.μ = μ ∧ ms.S = fun k ↦ Matrix.diagonal (d k) := by
  rcases h with ⟨r0, r1, rs, p00, p01, p10, p11, d00, d01, d10, d11⟩
  have hρ : ∀ k : Fin 2, 0 < ρ k := Fin.forall_fin_two.mpr ⟨r0, r1⟩
  have hρs : ∑ k : Fin 2, ρ k = 1 := by rw [Fin.sum_univ_two]; exact rs
  have hp0 : ∀ k : Fin 2, 0 < p k := Fin.forall_fin_two.mpr ⟨p00, p10⟩
  have hp1 : ∀ k : Fin 2, p k < 1 := Fin.forall_fin_two.mpr ⟨p01, p11⟩
  have hd : ∀ k j : Fin 2, 0 < d k j :=
    Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨d00, d01⟩, Fin.forall_fin_two.mpr ⟨d10, d11⟩⟩
  have := isProbabilityMeasure_discreteSampleMeasure hρ hρs hp0 hp1 μ d 1
  exact ⟨inferInstance, mkDiscreteMultiStudySample ρ p μ d 1 zero_le_one hρ hρs hp0 hp1 hd,
    rfl, rfl, rfl, rfl, rfl⟩
private lemma exists_homogDiscSample {ρ p : Fin 2 → ℝ} (μ₀ d₀ : Fin 2 → ℝ)
    (h : 0 < ρ 0 ∧ 0 < ρ 1 ∧ ρ 0 + ρ 1 = 1 ∧ 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1 ∧
      0 < d₀ 0 ∧ 0 < d₀ 1) :
    ∃ (_ : IsProbabilityMeasure (discreteSampleMeasure ρ p (fun _ ↦ μ₀) (fun _ ↦ d₀) 1))
      (ms : MultiStudySample (ℕ → DiscObs) (Fin 2) (Fin 2)
        (discreteSampleMeasure ρ p (fun _ ↦ μ₀) (fun _ ↦ d₀) 1)),
      ms.σ = 1 ∧ ms.ρ = ρ ∧ ms.p = p ∧ (∀ k, ms.μ k = μ₀) ∧ (∀ k, ms.S k = Matrix.diagonal d₀) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨hP, ms, hσ, hρe, hpe, hμe, hSe⟩ := exists_discSample_of_check (ρ := ρ) (p := p)
    (fun _ ↦ μ₀) (fun _ ↦ d₀) ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h8, h9⟩
  exact ⟨hP, ms, hσ, hρe, hpe, fun k ↦ congr_fun hμe k, fun k ↦ congr_fun hSe k⟩
private lemma ivwWeights_def' {κ : Type*} [Fintype κ] (v : κ → ℝ) (k : κ) :
    ivwWeights v k = (v k)⁻¹ / ∑ l : κ, (v l)⁻¹ := rfl
private lemma oneHotArmDesign_apply' {ι κ γ : Type*} [DecidableEq κ] (H : ι → κ) (W : ι → Bool)
    (X : ι → γ → ℝ) (w : Bool) (i : {i : ι // W i = w}) (o : κ ⊕ γ) :
    oneHotArmDesign H W X w i o = oneHotStudyVec (H i.1) (X i.1) o := rfl
private lemma oneHotStudyVec_inl' {κ γ : Type*} [DecidableEq κ] (h : κ) (x : γ → ℝ) (k : κ) :
    oneHotStudyVec h x (Sum.inl k) = if h = k then 1 else 0 := rfl
private lemma oneHotStudyVec_inr' {κ γ : Type*} [DecidableEq κ] (h : κ) (x : γ → ℝ) (j : γ) :
    oneHotStudyVec h x (Sum.inr j) = x j := rfl

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Heterogeneous witness ($K = 2, d = 2$): inhabits `MultiStudySample` with `μ 0 ≠ μ 1`,
`S 0 ≠ S 1`, `p 0 ≠ p 1`, simultaneous CLTs for Pooled, One-Shot SW, and Meta-SW ATEs, and strict
dominance `aVarPooledHetero < aVarOneShotSWHetero` and `< aVarMetaSW`. -/
theorem exists_hetero_multiStudySample_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ms : MultiStudySample Ω (Fin 2) (Fin 2) P) (c : Bool → ℝ) (β : Bool → Fin 2 → ℝ),
      let Δβ := β true - β false
      let τ := (c true - c false) + mixtureMean ms.ρ ms.μ ⬝ᵥ Δβ
      ms.μ 0 ≠ ms.μ 1 ∧ ms.S 0 ≠ ms.S 1 ∧ ms.p 0 ≠ ms.p 1 ∧
      ScaledGaussianCLT P (fun n ω ↦ pooledATE (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω))
        τ (aVarPooledHetero ms.σ ms.ρ ms.p ms.μ ms.S Δβ) ∧
      ScaledGaussianCLT P (fun n ω ↦ oneShotSWATE (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω)
        (ms.model1Y c β n ω)) τ (aVarOneShotSWHetero ms.σ ms.ρ ms.p ms.μ ms.S Δβ) ∧
      ScaledGaussianCLT P (fun n ω ↦ metaSWATE (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω)
        (ms.model2Y c 0 β n ω)) τ (aVarMetaSW ms.σ ms.ρ ms.p (mixtureCov ms.ρ ms.μ ms.S) Δβ) ∧
      aVarPooledHetero ms.σ ms.ρ ms.p ms.μ ms.S Δβ <
        aVarOneShotSWHetero ms.σ ms.ρ ms.p ms.μ ms.S Δβ ∧
      aVarPooledHetero ms.σ ms.ρ ms.p ms.μ ms.S Δβ <
        aVarMetaSW ms.σ ms.ρ ms.p (mixtureCov ms.ρ ms.μ ms.S) Δβ := by
  let ρ : Fin 2 → ℝ := ![3 / 4, 1 / 4]; let p : Fin 2 → ℝ := ![4 / 5, 1 / 5]
  let μ : Fin 2 → Fin 2 → ℝ := ![![1, -1], ![-2, 3]]
  let d : Fin 2 → Fin 2 → ℝ := ![![1, 2], ![3, 1]]
  let c : Bool → ℝ := fun w ↦ if w then 3 else 1
  let β : Bool → Fin 2 → ℝ := fun w ↦ if w then ![2, -1] else ![1, 0]
  obtain ⟨hP, ms, hσ, hρe, hpe, hμe, hSe⟩ :=
    exists_discSample_of_check (ρ := ρ) (p := p) μ d (by norm_num [ρ, p, d])
  have hPool : aVarPooledHetero ms.σ ms.ρ ms.p ms.μ ms.S (β true - β false) =
      33769201 / 1862384 := by
    rw [aVarPooledHetero_eval_of_solve ms.σ ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one ms.μ
      ms.hS_posDef _ ![-585 / 2788, 117 / 697] ![63 / 668, -63 / 334]
      (by ext j; fin_cases j <;> norm_num [hρe, hpe, hμe, hSe, mulVec, dotProduct, Fin.sum_univ_two,
          mixtureCov_fin2, armStudyWeight_def, pooledTreatProb_def, ρ, p, μ, d])
      (by ext j; fin_cases j <;> norm_num [hρe, hpe, hμe, hSe, mulVec, dotProduct, Fin.sum_univ_two,
          mixtureCov_fin2, armStudyWeight_def, pooledTreatProb_def, ρ, p, μ, d])]
    norm_num [hσ, hρe, hpe, hμe, hSe, aVarPooledHomog_def, quadForm_def, mulVec, dotProduct,
      Fin.sum_univ_two, mixtureCov_fin2, armStudyWeight_def, pooledTreatProb_def, ρ, p, μ, d, β]
  have h1S : aVarOneShotSWHetero ms.σ ms.ρ ms.p ms.μ ms.S (β true - β false) = 726017 / 18928 := by
    rw [aVarOneShotSWHetero_def]
    have hd : ∀ k j, 0 < d k j := fun k j ↦ by fin_cases k <;> fin_cases j <;> norm_num [d]
    have hdot (w : Bool) : augmentVec (mixtureMean ms.ρ ms.μ) ⬝ᵥ ((∑ k : Fin 2, armStudyWeight ms.ρ
        ms.p w k • (augmentedSecondMomentMatrix (ms.μ k) (ms.S k))⁻¹) *ᵥ
          augmentVec (mixtureMean ms.ρ ms.μ)) = ∑ k : Fin 2, armStudyWeight ms.ρ ms.p w k *
            (1 + ∑ j : Fin 2, (mixtureMean ms.ρ ms.μ j - ms.μ k j) ^ 2 / d k j) := by
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dotProduct_augmentedSecondMomentMatrix_inv (ms.μ k) _ (ms.hS_posDef k),
        congr_fun hSe k, dotProduct_diagonal_inv_mulVec (hd k)]; rfl
    rw [hdot true, hdot false]
    norm_num [hσ, hρe, hpe, hμe, hSe, quadForm_def, mulVec, dotProduct, Fin.sum_univ_two,
      mixtureCov_fin2, armStudyWeight_def, pooledTreatProb_def, ρ, p, μ, d, β]
  have hMeta : aVarMetaSW ms.σ ms.ρ ms.p (mixtureCov ms.ρ ms.μ ms.S) (β true - β false) =
      299 / 16 := by norm_num [hσ, hρe, hpe, hμe, hSe, aVarMetaSW_def, quadForm_def, mulVec,
    dotProduct, Fin.sum_univ_two, mixtureCov_fin2, ρ, p, μ, d, β]
  refine ⟨ℕ → DiscObs, inferInstance, discreteSampleMeasure ρ p μ d 1, hP, ms, c, β,
    fun h ↦ by have h0 := congr_fun h 0; norm_num [hμe, μ] at h0,
    fun h ↦ by have h0 := congr_fun (congr_fun h 0) 0; norm_num [hSe, d] at h0,
    by norm_num [hpe, p],
    scaledCLT_of_tendsto (ms.tendstoInDistribution_pooledATE c β),
    scaledCLT_of_tendsto (ms.tendstoInDistribution_oneShotSWATE c β),
    scaledCLT_of_tendsto (ms.tendstoInDistribution_metaSWATE c 0 β),
    by rw [hPool, h1S]; norm_num, by rw [hPool, hMeta]; norm_num⟩

/-- Homogeneous-covariate study-effect witness ($K = 2, d = 2$): inhabits `MultiStudySample` with
`μ 0 = μ 1`, `S 0 = S 1`, `h 0 ≠ h 1`, simultaneous CLTs for Pooled, Meta-IVW, Adjusted Pooled, and
Federated Local ATEs, and strict Theorem 2 chain `aVarPooledHomog < aVarMetaIVW < aVarMetaSW`. -/
theorem exists_homog_studyEffect_multiStudySample_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ms : MultiStudySample Ω (Fin 2) (Fin 2) P) (c : Bool → ℝ) (h : Fin 2 → ℝ)
      (β : Bool → Fin 2 → ℝ) (μ₀ : Fin 2 → ℝ) (S₀ : Matrix (Fin 2) (Fin 2) ℝ),
      let Δβ := β true - β false; let τ := (c true - c false) + μ₀ ⬝ᵥ Δβ
      (∀ k, ms.μ k = μ₀) ∧ (∀ k, ms.S k = S₀) ∧ h 0 ≠ h 1 ∧
      ScaledGaussianCLT P (fun n ω ↦ pooledATE (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω))
        τ (aVarPooledHomog ms.σ (pooledTreatProb ms.ρ ms.p) S₀ Δβ) ∧
      ScaledGaussianCLT P (fun n ω ↦ metaIVWATE (fun k ↦ (ms.ρ k)⁻¹ * aVarLocal ms.σ (ms.p k) S₀ Δβ)
        (fun k ↦ localATE (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c h β n ω) k))
        τ (aVarMetaIVW ms.σ ms.ρ ms.p S₀ Δβ) ∧
      ScaledGaussianCLT P (fun n ω ↦ adjustedPooledATE 0 (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω)
        (ms.model2Y c h β n ω)) τ (aVarAdjustedPooled ms.σ ms.ρ ms.p μ₀ S₀ Δβ) ∧
      (∀ k : Fin 2, ScaledGaussianCLT P (fun n ω ↦ fedLocalATE (ms.Hn n ω) (ms.Xn n ω)
        (pooledOlsTheta (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω)) k) τ
        (ms.σ ^ 2 / (pooledTreatProb ms.ρ ms.p * (1 - pooledTreatProb ms.ρ ms.p)) +
          (ms.ρ k)⁻¹ * quadForm S₀ Δβ)) ∧
      aVarPooledHomog ms.σ (pooledTreatProb ms.ρ ms.p) S₀ Δβ < aVarMetaIVW ms.σ ms.ρ ms.p S₀ Δβ ∧
      aVarMetaIVW ms.σ ms.ρ ms.p S₀ Δβ < aVarMetaSW ms.σ ms.ρ ms.p S₀ Δβ := by
  let ρ : Fin 2 → ℝ := ![3 / 4, 1 / 4]; let p : Fin 2 → ℝ := ![4 / 5, 1 / 2]
  let μ₀ : Fin 2 → ℝ := ![1, -1]; let d₀ : Fin 2 → ℝ := ![1, 2]; let h : Fin 2 → ℝ := ![0, 5]
  let c : Bool → ℝ := fun w ↦ if w then 3 else 1
  let β : Bool → Fin 2 → ℝ := fun w ↦ if w then ![2, -1] else ![1, 0]
  obtain ⟨hP, ms, hσ, _, hpe, hμ, hS⟩ :=
    exists_homogDiscSample (ρ := ρ) (p := p) μ₀ d₀ (by norm_num [ρ, p, d₀])
  have hS₀_psd : (Matrix.diagonal d₀).PosSemidef := (hS 0 ▸ ms.hS_posDef 0).posSemidef
  exact ⟨ℕ → DiscObs, inferInstance, discreteSampleMeasure ρ p (fun _ ↦ μ₀) (fun _ ↦ d₀) 1, hP,
    ms, c, h, β, μ₀, Matrix.diagonal d₀, hμ, hS, by norm_num [h],
    scaledCLT_of_tendsto (ms.tendstoInDistribution_pooledATE_homog c β hμ hS),
    scaledCLT_of_tendsto (ms.tendstoInDistribution_metaIVWATE_homog c h β (by linarith) hμ hS),
    scaledCLT_of_tendsto (ms.tendstoInDistribution_adjustedPooledATE 0 c h β hμ hS),
    fun k ↦ scaledCLT_of_tendsto (ms.tendstoInDistribution_fedLocalATE_pooled c β hμ hS k),
    aVarPooledHomog_lt_aVarMetaIVW ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one (by linarith)
      hS₀_psd _ ⟨0, 1, by norm_num [hpe, p]⟩,
    aVarMetaIVW_lt_aVarMetaSW ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one (by linarith)
      hS₀_psd _ ⟨0, 1, by norm_num [hpe, p]⟩⟩

/-- Finite-sample full-rank witness on `Fin 12` ($K = 2, d = 2$, 3 units per `(k, w)` cell):
satisfies `IsLocalFullRank`, `IsFederatedFullRank`, `localCenteredGram_posDef`, `oneHotArmDesign`
injectivity, Theorem 1, and `adjustedPooledATE_eq_oneHotPooledATE`. -/
theorem exists_finite_localFullRank_witness :
    ∃ (H : Fin 12 → Fin 2) (W : Fin 12 → Bool) (X : Fin 12 → Fin 2 → ℝ),
      IsLocalFullRank H W X ∧ IsFederatedFullRank W X ∧
      (∀ k w, (localCenteredGram H W X k w).PosDef) ∧
      (∀ w, Function.Injective (oneHotArmDesign H W X w).mulVec) ∧
      (∀ (Y : Fin 12 → ℝ) {σ : ℝ}, σ ≠ 0 → ∀ w,
        oneShotIVWTheta H W X Y σ w = pooledOlsTheta W X Y w) ∧
      (∀ (k₀ : Fin 2) (Y : Fin 12 → ℝ),
        adjustedPooledATE k₀ H W X Y = oneHotPooledATE H W X Y) := by
  let H : Fin 12 → Fin 2 := fun i ↦ if i.1 < 6 then 0 else 1
  let W : Fin 12 → Bool := fun i ↦ decide (i.1 % 6 < 3)
  let X : Fin 12 → Fin 2 → ℝ := fun i ↦
    if i.1 % 3 = 0 then ![0, 0] else if i.1 % 3 = 1 then ![1, 0] else ![0, 1]
  have hcell : ∀ (k : Fin 2) (w : Bool), ∃ a b c : Fin 12, (H a = k ∧ W a = w) ∧
      (H b = k ∧ W b = w) ∧ (H c = k ∧ W c = w) ∧ X a = ![0, 0] ∧ X b = ![1, 0] ∧ X c = ![0, 1] :=
    fun k w ↦ by
      fin_cases k <;> cases w
      · exact ⟨3, 4, 5, by decide, by decide, by decide, by simp [X], by simp [X], by simp [X]⟩
      · exact ⟨0, 1, 2, by decide, by decide, by decide, by simp [X], by simp [X], by simp [X]⟩
      · exact ⟨9, 10, 11, by decide, by decide, by decide, by simp [X], by simp [X], by simp [X]⟩
      · exact ⟨6, 7, 8, by decide, by decide, by decide, by simp [X], by simp [X], by simp [X]⟩
  have hloc : IsLocalFullRank H W X := fun k w u v huv ↦ by
    obtain ⟨a, b, c, ha, hb, hc, hXa, hXb, hXc⟩ := hcell k w
    have h0 := congr_fun huv ⟨a, ha⟩; have h1 := congr_fun huv ⟨b, hb⟩
    have h2 := congr_fun huv ⟨c, hc⟩
    simp only [mulVec, dotProduct, Fintype.sum_option, Fin.sum_univ_two, localArmDesign_apply,
      augmentVec_none, augmentVec_some, hXa, hXb, hXc, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1 h2
    ext o; cases o with
    | none => linarith
    | some j => fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  have hoh : ∀ w, Function.Injective (oneHotArmDesign H W X w).mulVec := fun w u v huv ↦ by
    obtain ⟨a0, b0, c0, ha0, hb0, hc0, hXa0, hXb0, hXc0⟩ := hcell 0 w
    obtain ⟨a1, _, _, ha1, _, _, hXa1, _, _⟩ := hcell 1 w
    have h0 := congr_fun huv ⟨a0, ha0.2⟩; have h1 := congr_fun huv ⟨b0, hb0.2⟩
    have h2 := congr_fun huv ⟨c0, hc0.2⟩; have h3 := congr_fun huv ⟨a1, ha1.2⟩
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, oneHotArmDesign_apply',
      oneHotStudyVec_inl', oneHotStudyVec_inr', ha0.1, hb0.1, hc0.1, ha1.1, hXa0, hXb0, hXc0,
      hXa1, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    ext s; cases s with
    | inl k => fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
    | inr j => fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  exact ⟨H, W, X, hloc, hloc.isFederatedFullRank, fun k w ↦ localCenteredGram_posDef hloc k w,
    hoh, fun Y _ hσ w ↦ oneShotIVWTheta_eq_pooledOlsTheta Y hσ hloc w,
    fun k₀ Y ↦ adjustedPooledATE_eq_oneHotPooledATE k₀ Y hoh⟩

/-! ### 4. Discrepancy 1: Federated Local ATE Marginal Variance and SW vs. IVW Weights -/

/-- True $\sqrt{n}$-scaled marginal asymptotic variance of `fedLocalATE k` under Model (1) with
$X \perp\!\!\!\perp H$ (`tendstoInDistribution_fedLocalATE_pooled`). -/
noncomputable def trueFedLocalAVar {κ γ : Type*} [Fintype κ] [Fintype γ] (ρ p : κ → ℝ)
    (S : Matrix γ γ ℝ) (σ : ℝ) (Δβ : γ → ℝ) (k : κ) : ℝ :=
  σ ^ 2 / (pooledTreatProb ρ p * (1 - pooledTreatProb ρ p)) + (ρ k)⁻¹ * quadForm S Δβ

lemma trueFedLocalAVar_def {κ γ : Type*} [Fintype κ] [Fintype γ] (ρ p : κ → ℝ) (S : Matrix γ γ ℝ)
    (σ : ℝ) (Δβ : γ → ℝ) (k : κ) : trueFedLocalAVar ρ p S σ Δβ k =
    σ ^ 2 / (pooledTreatProb ρ p * (1 - pooledTreatProb ρ p)) + (ρ k)⁻¹ * quadForm S Δβ := rfl

/-- True $\sqrt{n}$-scaled asymptotic variance of $\sum_k u_k \hat\tau_k^{\mathrm{fed}}$
($\sum_k u_k = 1$), accounting for the shared cross-study covariance $\sigma^2 / (p(1 - p))$. -/
noncomputable def trueFedAggAVar {κ γ : Type*} [Fintype κ] [Fintype γ] (ρ p : κ → ℝ)
    (S : Matrix γ γ ℝ) (σ : ℝ) (Δβ : γ → ℝ) (u : κ → ℝ) : ℝ :=
  σ ^ 2 / (pooledTreatProb ρ p * (1 - pooledTreatProb ρ p)) +
    (∑ k : κ, (u k) ^ 2 / ρ k) * quadForm S Δβ

lemma trueFedAggAVar_def {κ γ : Type*} [Fintype κ] [Fintype γ] (ρ p : κ → ℝ) (S : Matrix γ γ ℝ)
    (σ : ℝ) (Δβ : γ → ℝ) (u : κ → ℝ) : trueFedAggAVar ρ p S σ Δβ u =
    σ ^ 2 / (pooledTreatProb ρ p * (1 - pooledTreatProb ρ p)) +
      (∑ k : κ, (u k) ^ 2 / ρ k) * quadForm S Δβ := rfl

/-- **Repaired Theorem 1A (`prop:sw_ivw_same_weights`)**: among all normalized weights
`∑ k, u k = 1`, sample-size weights `ρ` uniquely minimize `trueFedAggAVar` when
`0 < quadForm S Δβ`. -/
theorem erratum1_sw_unique_minimizer_fedAgg {κ γ : Type*} [Fintype κ] [Nonempty κ] [Fintype γ]
    {ρ p : κ → ℝ} {S : Matrix γ γ ℝ} (σ : ℝ) {Δβ : γ → ℝ} {u : κ → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hρsum : ∑ k : κ, ρ k = 1) (hu : ∑ k : κ, u k = 1) (hq : 0 < quadForm S Δβ) :
    trueFedAggAVar ρ p S σ Δβ ρ ≤ trueFedAggAVar ρ p S σ Δβ u ∧
      (trueFedAggAVar ρ p S σ Δβ u = trueFedAggAVar ρ p S σ Δβ ρ ↔ u = ρ) := by
  let v : κ → ℝ := fun k ↦ (ρ k)⁻¹
  have hv : ∀ k, 0 < v k := fun k ↦ inv_pos.mpr (hρ k)
  have hinv : (∑ k : κ, (v k)⁻¹) = 1 := by simpa [v] using hρsum
  have hivw : ivwWeights v = ρ := by ext k; simp only [ivwWeights_def', v, inv_inv, hρsum, div_one]
  have hsr : ∑ k : κ, (ρ k) ^ 2 / ρ k = 1 := by
    rw [← hρsum]; exact Finset.sum_congr rfl fun k _ ↦ by field_simp [(hρ k).ne']
  have hsu : ∑ k : κ, (u k) ^ 2 / ρ k = ∑ k : κ, (u k) ^ 2 * v k :=
    Finset.sum_congr rfl fun _ _ ↦ div_eq_mul_inv _ _
  have hge : 1 ≤ ∑ k : κ, (u k) ^ 2 / ρ k := by
    rw [hsu]; simpa [hinv] using sum_sq_mul_ge_inv_sum_inv hv hu
  have heq : ∑ k : κ, (u k) ^ 2 / ρ k = 1 ↔ u = ρ := by
    rw [hsu, ← hivw]; simpa [hinv] using sum_sq_mul_eq_inv_sum_inv_iff hv hu
  rw [trueFedAggAVar_def, trueFedAggAVar_def, hsr]
  exact ⟨by nlinarith, ⟨fun h ↦ heq.mp (mul_right_cancel₀ hq.ne' (by linarith)),
    fun h ↦ by subst h; rw [hsr]⟩⟩

/-- **Repaired Theorem 1B (`prop:sw_ivw_same_weights`)**: marginal IVW weights from
`trueFedLocalAVar` equal `ρ` iff all studies have equal proportions. -/
theorem erratum1_ivwWeights_eq_rho_iff {κ γ : Type*} [Fintype κ] [Nonempty κ] [Fintype γ]
    {ρ p : κ → ℝ} {S : Matrix γ γ ℝ} {σ : ℝ} {Δβ : γ → ℝ} (hσ : 0 < σ) (hq : 0 ≤ quadForm S Δβ)
    (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) :
    ivwWeights (trueFedLocalAVar ρ p S σ Δβ) = ρ ↔ ∀ k l : κ, ρ k = ρ l := by
  set a : ℝ := σ ^ 2 / (pooledTreatProb ρ p * (1 - pooledTreatProb ρ p))
  have ha : 0 < a := div_pos (sq_pos_of_pos hσ) (mul_pos (pooledTreatProb_pos hρ hp0)
    (sub_pos.mpr (pooledTreatProb_lt_one hρ hρsum hp1)))
  have hv : ∀ k, 0 < trueFedLocalAVar ρ p S σ Δβ k := fun k ↦
    add_pos_of_pos_of_nonneg ha (mul_nonneg (inv_nonneg.mpr (hρ k).le) hq)
  set D : ℝ := ∑ l : κ, (trueFedLocalAVar ρ p S σ Δβ l)⁻¹
  have hD : 0 < D := Finset.sum_pos (fun l _ ↦ inv_pos.mpr (hv l)) Finset.univ_nonempty
  constructor
  · intro heq k l
    have hprod : ∀ m, ρ m * trueFedLocalAVar ρ p S σ Δβ m = D⁻¹ := fun m ↦ by
      have hm := (congr_fun heq m).symm
      rw [ivwWeights_def'] at hm
      change ρ m = (trueFedLocalAVar ρ p S σ Δβ m)⁻¹ / D at hm
      rw [hm]; field_simp [(hv m).ne', hD.ne']
    have hlin : ∀ m, ρ m * trueFedLocalAVar ρ p S σ Δβ m = a * ρ m + quadForm S Δβ := fun m ↦ by
      rw [trueFedLocalAVar_def, mul_add, ← mul_assoc, mul_inv_cancel₀ (hρ m).ne', one_mul]; ring
    exact mul_left_cancel₀ ha.ne' (by linarith [hprod k, hprod l, hlin k, hlin l])
  · intro hconst; obtain ⟨k₀⟩ := ‹Nonempty κ›
    have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hρk : ∀ k, ρ k = (Fintype.card κ : ℝ)⁻¹ := fun k ↦ eq_inv_of_mul_eq_one_right <| by
      simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        (Finset.sum_congr rfl fun l _ ↦ hconst l k).symm.trans hρsum
    ext k; rw [ivwWeights_def', hρk k]
    simp_rw [show ∀ l, trueFedLocalAVar ρ p S σ Δβ l = trueFedLocalAVar ρ p S σ Δβ k₀ from
      fun l ↦ by simp only [trueFedLocalAVar_def, hconst l k₀]]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hcard, (hv k₀).ne']

/-- **Counterexample to `prop:sw_ivw_same_weights`** (`main_aistats.tex:658`,
`appendix.tex:358-520`): for `ρ = ![3/4, 1/4]`, `trueFedLocalAVar` (`16/3`, `8`) differs from
`(ρ k)⁻¹ * aVarPooledHomog`, marginal IVW gives `3/5 ≠ 3/4`, and SW strictly beats marginal IVW
(`5 < 128/25`). -/
theorem erratum1_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ms : MultiStudySample Ω (Fin 2) (Fin 2) P) (c : Bool → ℝ) (β : Bool → Fin 2 → ℝ)
      (μ₀ : Fin 2 → ℝ) (S₀ : Matrix (Fin 2) (Fin 2) ℝ),
      let Δβ := β true - β false
      (∀ k, ms.μ k = μ₀) ∧ (∀ k, ms.S k = S₀) ∧
      (∀ k : Fin 2, ScaledGaussianCLT P (fun n ω ↦ fedLocalATE (ms.Hn n ω) (ms.Xn n ω)
        (pooledOlsTheta (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω)) k)
        ((c true - c false) + μ₀ ⬝ᵥ Δβ) (trueFedLocalAVar ms.ρ ms.p S₀ ms.σ Δβ k)) ∧
      trueFedLocalAVar ms.ρ ms.p S₀ ms.σ Δβ 0 = 16 / 3 ∧
      trueFedLocalAVar ms.ρ ms.p S₀ ms.σ Δβ 1 = 8 ∧
      (∀ k : Fin 2, trueFedLocalAVar ms.ρ ms.p S₀ ms.σ Δβ k ≠
        (ms.ρ k)⁻¹ * aVarPooledHomog ms.σ (pooledTreatProb ms.ρ ms.p) S₀ Δβ) ∧
      ivwWeights (trueFedLocalAVar ms.ρ ms.p S₀ ms.σ Δβ) 0 = 3 / 5 ∧
      ivwWeights (trueFedLocalAVar ms.ρ ms.p S₀ ms.σ Δβ) 0 ≠ ms.ρ 0 ∧
      trueFedAggAVar ms.ρ ms.p S₀ ms.σ Δβ ms.ρ <
        trueFedAggAVar ms.ρ ms.p S₀ ms.σ Δβ
          (ivwWeights (trueFedLocalAVar ms.ρ ms.p S₀ ms.σ Δβ)) := by
  let ρ : Fin 2 → ℝ := ![3 / 4, 1 / 4]; let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let μ₀ : Fin 2 → ℝ := ![0, 0]; let d₀ : Fin 2 → ℝ := ![1, 1]
  let c : Bool → ℝ := fun _ ↦ 0; let β : Bool → Fin 2 → ℝ := fun w ↦ if w then ![1, 0] else ![0, 0]
  obtain ⟨hP, ms, hσ, hρe, hpe, hμ, hS⟩ :=
    exists_homogDiscSample (ρ := ρ) (p := p) μ₀ d₀ (by norm_num [ρ, p, d₀])
  have hv0 : trueFedLocalAVar ms.ρ ms.p (Matrix.diagonal d₀) ms.σ (β true - β false) 0 = 16 / 3 :=
    by norm_num [hσ, hρe, hpe, trueFedLocalAVar_def, pooledTreatProb_def, quadForm_diag_fin2,
      Fin.sum_univ_two, ρ, p, d₀, β]
  have hv1 : trueFedLocalAVar ms.ρ ms.p (Matrix.diagonal d₀) ms.σ (β true - β false) 1 = 8 := by
    norm_num [hσ, hρe, hpe, trueFedLocalAVar_def, pooledTreatProb_def, quadForm_diag_fin2,
      Fin.sum_univ_two, ρ, p, d₀, β]
  have hw0 : ivwWeights (trueFedLocalAVar ms.ρ ms.p (Matrix.diagonal d₀) ms.σ (β true - β false))
      0 = 3 / 5 := by rw [ivwWeights_def', Fin.sum_univ_two, hv0, hv1]; norm_num
  have hw1 : ivwWeights (trueFedLocalAVar ms.ρ ms.p (Matrix.diagonal d₀) ms.σ (β true - β false))
      1 = 2 / 5 := by rw [ivwWeights_def', Fin.sum_univ_two, hv0, hv1]; norm_num
  have hneq : ∀ k : Fin 2, trueFedLocalAVar ms.ρ ms.p (Matrix.diagonal d₀) ms.σ
      (β true - β false) k ≠ (ms.ρ k)⁻¹ * aVarPooledHomog ms.σ
        (pooledTreatProb ms.ρ ms.p) (Matrix.diagonal d₀) (β true - β false) := fun k ↦ by
    fin_cases k
    · simp only [Fin.zero_eta, hv0]; norm_num [hσ, hρe, hpe, aVarPooledHomog_def,
        pooledTreatProb_def, quadForm_diag_fin2, Fin.sum_univ_two, ρ, p, d₀, β]
    · simp only [Fin.mk_one, hv1]; norm_num [hσ, hρe, hpe, aVarPooledHomog_def,
        pooledTreatProb_def, quadForm_diag_fin2, Fin.sum_univ_two, ρ, p, d₀, β]
  refine ⟨ℕ → DiscObs, inferInstance, discreteSampleMeasure ρ p (fun _ ↦ μ₀) (fun _ ↦ d₀) 1, hP,
    ms, c, β, μ₀, Matrix.diagonal d₀, hμ, hS,
    fun k ↦ scaledCLT_of_tendsto (ms.tendstoInDistribution_fedLocalATE_pooled c β hμ hS k),
    hv0, hv1, hneq, hw0, by rw [hw0]; norm_num [hρe, ρ], ?_⟩
  rw [trueFedAggAVar_def, trueFedAggAVar_def, Fin.sum_univ_two, Fin.sum_univ_two, hw0, hw1]
  norm_num [hσ, hρe, hpe, pooledTreatProb_def, quadForm_diag_fin2, Fin.sum_univ_two, ρ, p, d₀, β]

/-! ### 5. Discrepancy 2: Table 1 Meta-IVW Asymptotic Variance Formula -/

/-- Meta-IVW variance formula printed in Table 1 (`main_aistats.tex:819`, `tab:taus_var`). -/
noncomputable def table1PrintedMetaIVW {κ γ : Type*} [Fintype κ] [Fintype γ] (n : ℝ)
    (ρ p : κ → ℝ) (S : Matrix γ γ ℝ) (σ : ℝ) (Δβ : γ → ℝ) : ℝ :=
  (∑ k : κ, (σ ^ 2 * (n * ρ k / (p k * (1 - p k))) + (n * ρ k)⁻¹ * quadForm S Δβ)⁻¹)⁻¹

lemma table1PrintedMetaIVW_def {κ γ : Type*} [Fintype κ] [Fintype γ] (n : ℝ) (ρ p : κ → ℝ)
    (S : Matrix γ γ ℝ) (σ : ℝ) (Δβ : γ → ℝ) : table1PrintedMetaIVW n ρ p S σ Δβ =
    (∑ k : κ, (σ ^ 2 * (n * ρ k / (p k * (1 - p k))) + (n * ρ k)⁻¹ * quadForm S Δβ)⁻¹)⁻¹ := rfl

/-- **Repaired Table 1 Meta-IVW variance** (`appendix.tex:498, 533, 645`): `n⁻¹ * aVarMetaIVW`
satisfies Theorem 2 and single-RCT equality with `n⁻¹ * aVarPooledHomog`. -/
theorem erratum2_table1_metaIVW_repaired {κ γ : Type*} [Fintype κ] [Nonempty κ] [Fintype γ]
    {n σ : ℝ} {ρ p : κ → ℝ} {S : Matrix γ γ ℝ} (hn : 0 < n) (hσ : 0 < σ) (hρ : ∀ k, 0 < ρ k)
    (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) (hS : S.PosSemidef)
    (Δβ : γ → ℝ) :
    n⁻¹ * aVarPooledHomog σ (pooledTreatProb ρ p) S Δβ ≤ n⁻¹ * aVarMetaIVW σ ρ p S Δβ ∧
      n⁻¹ * aVarMetaIVW σ ρ p S Δβ ≤ n⁻¹ * aVarMetaSW σ ρ p S Δβ ∧
      (∀ p₀, (∀ k, p k = p₀) →
        n⁻¹ * aVarMetaIVW σ ρ p S Δβ = n⁻¹ * aVarPooledHomog σ p₀ S Δβ) := by
  obtain ⟨h1, h2⟩ := theorem2_homog_aVar_chain hρ hρsum hp0 hp1 hσ hS Δβ
  exact ⟨mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn.le),
    mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hn.le),
    fun p₀ hp ↦ by rw [(single_rct_aVar_eq σ hρsum hp S Δβ).1]⟩

/-- **Counterexample to Table 1 Meta-IVW row** (`main_aistats.tex:819`, `tab:taus_var`): for a
balanced single-RCT `MultiStudySample` at `n = 10`, the printed formula gives `101 / 10` whereas
the true unscaled variance `10⁻¹ * aVarMetaIVW` is `1 / 2`. -/
theorem erratum2_table1_metaIVW_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ms : MultiStudySample Ω (Fin 2) (Fin 2) P) (c : Bool → ℝ) (β : Bool → Fin 2 → ℝ)
      (μ₀ : Fin 2 → ℝ) (S₀ : Matrix (Fin 2) (Fin 2) ℝ),
      let Δβ := β true - β false
      (∀ k, ms.μ k = μ₀) ∧ (∀ k, ms.S k = S₀) ∧ (∀ k, ms.p k = 1 / 2) ∧
      ScaledGaussianCLT P (fun n ω ↦ metaIVWATE (fun k ↦ (ms.ρ k)⁻¹ * aVarLocal ms.σ (ms.p k) S₀ Δβ)
        (fun k ↦ localATE (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c 0 β n ω) k))
        ((c true - c false) + μ₀ ⬝ᵥ Δβ) (aVarMetaIVW ms.σ ms.ρ ms.p S₀ Δβ) ∧
      table1PrintedMetaIVW 10 ms.ρ ms.p S₀ ms.σ Δβ = 101 / 10 ∧
      (10 : ℝ)⁻¹ * aVarMetaIVW ms.σ ms.ρ ms.p S₀ Δβ = 1 / 2 ∧
      (10 : ℝ)⁻¹ * aVarPooledHomog ms.σ (pooledTreatProb ms.ρ ms.p) S₀ Δβ = 1 / 2 ∧
      table1PrintedMetaIVW 10 ms.ρ ms.p S₀ ms.σ Δβ ≠
        (10 : ℝ)⁻¹ * aVarMetaIVW ms.σ ms.ρ ms.p S₀ Δβ ∧
      10 * ((10 : ℝ)⁻¹ * aVarMetaIVW ms.σ ms.ρ ms.p S₀ Δβ) <
        table1PrintedMetaIVW 10 ms.ρ ms.p S₀ ms.σ Δβ := by
  let ρ : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let μ₀ : Fin 2 → ℝ := ![0, 0]; let d₀ : Fin 2 → ℝ := ![1, 1]
  let c : Bool → ℝ := fun _ ↦ 0; let β : Bool → Fin 2 → ℝ := fun w ↦ if w then ![1, 0] else ![0, 0]
  obtain ⟨hP, ms, hσ, hρe, hpe, hμ, hS⟩ :=
    exists_homogDiscSample (ρ := ρ) (p := p) μ₀ d₀ (by norm_num [ρ, p, d₀])
  have hpr : table1PrintedMetaIVW 10 ms.ρ ms.p (Matrix.diagonal d₀) ms.σ (β true - β false) =
      101 / 10 := by norm_num [hσ, hρe, hpe, table1PrintedMetaIVW_def, quadForm_diag_fin2,
    Fin.sum_univ_two, ρ, p, d₀, β]
  have htr : (10 : ℝ)⁻¹ * aVarMetaIVW ms.σ ms.ρ ms.p (Matrix.diagonal d₀) (β true - β false) =
      1 / 2 := by norm_num [hσ, hρe, hpe, aVarMetaIVW_def, aVarLocal_def, quadForm_diag_fin2,
    Fin.sum_univ_two, ρ, p, d₀, β]
  have hpo : (10 : ℝ)⁻¹ * aVarPooledHomog ms.σ (pooledTreatProb ms.ρ ms.p) (Matrix.diagonal d₀)
      (β true - β false) = 1 / 2 := by norm_num [hσ, hρe, hpe, aVarPooledHomog_def,
    pooledTreatProb_def, quadForm_diag_fin2, Fin.sum_univ_two, ρ, p, d₀, β]
  exact ⟨ℕ → DiscObs, inferInstance, discreteSampleMeasure ρ p (fun _ ↦ μ₀) (fun _ ↦ d₀) 1, hP,
    ms, c, β, μ₀, Matrix.diagonal d₀, hμ, hS, fun k ↦ by fin_cases k <;> norm_num [hpe, p],
    scaledCLT_of_tendsto (ms.tendstoInDistribution_metaIVWATE_homog c 0 β (by linarith) hμ hS),
    hpr, htr, hpo, by rw [hpr, htr]; norm_num, by rw [hpr, htr]; norm_num⟩

/-! ### 6. Discrepancy 3: Covariate-Shift Total Covariance and Pooled Variance Penalty -/

/-- **Discrepancy 3A (`main_aistats.tex:1149`)**: when `0 < ρ k` and study means differ along `Δβ`,
`quadForm (withinStudyCov ρ S) Δβ < quadForm (mixtureCov ρ μ S) Δβ`. -/
theorem erratum3a_betweenStudyCov_pos {κ γ : Type*} [Fintype κ] [Fintype γ] {ρ : κ → ℝ}
    (hρ : ∀ k, 0 < ρ k) (μ : κ → γ → ℝ) (S : κ → Matrix γ γ ℝ) (Δβ : γ → ℝ)
    (hne : ∃ k l : κ, (μ k - μ l) ⬝ᵥ Δβ ≠ 0) :
    quadForm (withinStudyCov ρ S) Δβ < quadForm (mixtureCov ρ μ S) Δβ := by
  have hsplit : quadForm (mixtureCov ρ μ S) Δβ = quadForm (withinStudyCov ρ S) Δβ +
      ∑ k : κ, ρ k * ((μ k - mixtureMean ρ μ) ⬝ᵥ Δβ) ^ 2 := by
    simp only [quadForm_def, mixtureCov_def, betweenStudyCov_def, Matrix.add_mulVec, dotProduct_add,
      Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [dotProduct_outerProd_mulVec, dotProduct_comm Δβ, sq]
  obtain ⟨k, l, hkl⟩ := hne
  obtain ⟨m, hm⟩ : ∃ m : κ, (μ m - mixtureMean ρ μ) ⬝ᵥ Δβ ≠ 0 := by
    by_cases hkm : (μ k - mixtureMean ρ μ) ⬝ᵥ Δβ = 0
    · exact ⟨l, fun hlm ↦ hkl <| by
        rw [show μ k - μ l = (μ k - mixtureMean ρ μ) - (μ l - mixtureMean ρ μ) by ext; simp,
          sub_dotProduct, hkm, hlm, sub_self]⟩
    · exact ⟨k, hkm⟩
  have hm_pos : 0 < ρ m * ((μ m - mixtureMean ρ μ) ⬝ᵥ Δβ) ^ 2 :=
    mul_pos (hρ m) (sq_pos_of_ne_zero hm)
  have hm_le := Finset.single_le_sum (f := fun i ↦ ρ i * ((μ i - mixtureMean ρ μ) ⬝ᵥ Δβ) ^ 2)
    (fun i _ ↦ mul_nonneg (hρ i).le (sq_nonneg _)) (Finset.mem_univ m)
  linarith

/-- **Discrepancy 3B (`main_aistats.tex:1176`, `appendix.tex:724`)**: under covariate shift with
unequal treatment probabilities (`ρ = ![1/2, 1/2], p = ![4/5, 1/5], μ = ![![0,0], ![2,0]]`),
`aVarPooledHomog(within) = 5 < aVarPooledHomog(mixture) = 6 < aVarPooledHetero = 282/41 <
aVarMetaSW = 33/4`. -/
theorem erratum3b_pooledHetero_gt_homog :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ms : MultiStudySample Ω (Fin 2) (Fin 2) P) (c : Bool → ℝ) (β : Bool → Fin 2 → ℝ),
      let Δβ := β true - β false
      ScaledGaussianCLT P (fun n ω ↦ pooledATE (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω))
        ((c true - c false) + mixtureMean ms.ρ ms.μ ⬝ᵥ Δβ)
        (aVarPooledHetero ms.σ ms.ρ ms.p ms.μ ms.S Δβ) ∧
      aVarPooledHomog ms.σ (pooledTreatProb ms.ρ ms.p) (withinStudyCov ms.ρ ms.S) Δβ = 5 ∧
      aVarPooledHomog ms.σ (pooledTreatProb ms.ρ ms.p) (mixtureCov ms.ρ ms.μ ms.S) Δβ = 6 ∧
      aVarPooledHetero ms.σ ms.ρ ms.p ms.μ ms.S Δβ = 282 / 41 ∧
      aVarMetaSW ms.σ ms.ρ ms.p (mixtureCov ms.ρ ms.μ ms.S) Δβ = 33 / 4 ∧
      aVarPooledHomog ms.σ (pooledTreatProb ms.ρ ms.p) (withinStudyCov ms.ρ ms.S) Δβ <
        aVarPooledHomog ms.σ (pooledTreatProb ms.ρ ms.p) (mixtureCov ms.ρ ms.μ ms.S) Δβ ∧
      aVarPooledHomog ms.σ (pooledTreatProb ms.ρ ms.p) (mixtureCov ms.ρ ms.μ ms.S) Δβ <
        aVarPooledHetero ms.σ ms.ρ ms.p ms.μ ms.S Δβ ∧
      aVarPooledHetero ms.σ ms.ρ ms.p ms.μ ms.S Δβ <
        aVarMetaSW ms.σ ms.ρ ms.p (mixtureCov ms.ρ ms.μ ms.S) Δβ := by
  let ρ : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let p : Fin 2 → ℝ := ![4 / 5, 1 / 5]
  let μ : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![2, 0]]; let d : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![1, 1]]
  let c : Bool → ℝ := fun _ ↦ 0; let β : Bool → Fin 2 → ℝ := fun w ↦ if w then ![1, 0] else ![0, 0]
  obtain ⟨hP, ms, hσ, hρe, hpe, hμe, hSe⟩ :=
    exists_discSample_of_check (ρ := ρ) (p := p) μ d (by norm_num [ρ, p, d])
  have hwin : aVarPooledHomog ms.σ (pooledTreatProb ms.ρ ms.p) (withinStudyCov ms.ρ ms.S)
      (β true - β false) = 5 := by norm_num [hσ, hρe, hpe, hSe, aVarPooledHomog_def,
    pooledTreatProb_def, quadForm_def, withinStudyCov_def, mulVec, dotProduct, Fin.sum_univ_two,
    ρ, p, d, β]
  have hmix : aVarPooledHomog ms.σ (pooledTreatProb ms.ρ ms.p) (mixtureCov ms.ρ ms.μ ms.S)
      (β true - β false) = 6 := by norm_num [hσ, hρe, hpe, hμe, hSe, aVarPooledHomog_def,
    pooledTreatProb_def, quadForm_def, mulVec, dotProduct, Fin.sum_univ_two, mixtureCov_fin2,
    ρ, p, μ, d, β]
  have hhet : aVarPooledHetero ms.σ ms.ρ ms.p ms.μ ms.S (β true - β false) = 282 / 41 := by
    rw [aVarPooledHetero_eval_of_solve ms.σ ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one ms.μ
      ms.hS_posDef _ ![15 / 41, 0] ![-15 / 41, 0]
      (by ext j; fin_cases j <;> norm_num [hρe, hpe, hμe, hSe, mulVec, dotProduct, Fin.sum_univ_two,
          mixtureCov_fin2, armStudyWeight_def, pooledTreatProb_def, ρ, p, μ, d])
      (by ext j; fin_cases j <;> norm_num [hρe, hpe, hμe, hSe, mulVec, dotProduct, Fin.sum_univ_two,
          mixtureCov_fin2, armStudyWeight_def, pooledTreatProb_def, ρ, p, μ, d]), hmix]
    norm_num [hσ, hρe, hpe, hμe, armStudyWeight_def, pooledTreatProb_def, dotProduct,
      Fin.sum_univ_two, ρ, p, μ]
  have hmeta : aVarMetaSW ms.σ ms.ρ ms.p (mixtureCov ms.ρ ms.μ ms.S) (β true - β false) = 33 / 4 :=
    by norm_num [hσ, hρe, hpe, hμe, hSe, aVarMetaSW_def, quadForm_def, mulVec, dotProduct,
      Fin.sum_univ_two, mixtureCov_fin2, ρ, p, μ, d, β]
  exact ⟨ℕ → DiscObs, inferInstance, discreteSampleMeasure ρ p μ d 1, hP, ms, c, β,
    scaledCLT_of_tendsto (ms.tendstoInDistribution_pooledATE c β), hwin, hmix, hhet, hmeta,
    by rw [hwin, hmix]; norm_num, by rw [hmix, hhet]; norm_num, by rw [hhet, hmeta]; norm_num⟩

/-! ### 7. Discrepancy 4: Study-Effect Adjusted Pooled Asymptotic Variance -/

/-- **Repaired Theorem 4 (`main_aistats.tex:1291`, `appendix.tex:920-926`)**: under Model (2) with
$X \perp\!\!\!\perp H$, `aVarAdjustedPooled = aVarMetaSW`, strictly exceeding `aVarPooledHomog`
whenever `∃ k l, p k ≠ p l`, with equality iff all treatment probabilities agree. -/
theorem erratum4_adjustedPooled_gt_unadjusted {κ γ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] [Fintype γ] [DecidableEq γ] {σ : ℝ} {ρ p : κ → ℝ} (μ : γ → ℝ)
    {S : Matrix γ γ ℝ} (hσ : 0 < σ) (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : κ, ρ k = 1)
    (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) (hS : S.PosDef) (Δβ : γ → ℝ) :
    aVarAdjustedPooled σ ρ p μ S Δβ = aVarMetaSW σ ρ p S Δβ ∧
      ((∃ k l : κ, p k ≠ p l) →
        aVarPooledHomog σ (pooledTreatProb ρ p) S Δβ < aVarAdjustedPooled σ ρ p μ S Δβ) ∧
      (aVarPooledHomog σ (pooledTreatProb ρ p) S Δβ = aVarAdjustedPooled σ ρ p μ S Δβ ↔
        ∀ k l : κ, p k = p l) := by
  have heq := aVarAdjustedPooled_eq_aVarMetaSW σ hρ hρsum hp0 hp1 μ hS Δβ
  have hlt : (∃ k l : κ, p k ≠ p l) → aVarPooledHomog σ (pooledTreatProb ρ p) S Δβ <
      aVarAdjustedPooled σ ρ p μ S Δβ := fun hne ↦ by
    rw [heq]; exact (aVarPooledHomog_lt_aVarMetaIVW hρ hρsum hp0 hp1 hσ hS.posSemidef Δβ
      hne).trans_le (aVarMetaIVW_le_aVarMetaSW hρ hρsum hp0 hp1 hσ hS.posSemidef Δβ)
  refine ⟨heq, hlt, ⟨fun hsame k l ↦ by by_contra hne; exact (hlt ⟨k, l, hne⟩).ne hsame,
    fun hall ↦ ?_⟩⟩
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  rw [heq, aVarMetaSW_eq_aVarPooledHomog_of_const_p σ hρsum (fun k ↦ hall k k₀)]

/-- **Counterexample to `main_aistats.tex:1291` / `appendix.tex:920-926`**: on a homogeneous
study-effect `MultiStudySample` (`ρ = ![3/4, 1/4], p = ![4/5, 1/5], h = ![0, 5]`),
`aVarAdjustedPooled = 37/4` strictly exceeds `aVarPooledHomog = 673/91`. -/
theorem erratum4_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ms : MultiStudySample Ω (Fin 2) (Fin 2) P) (c : Bool → ℝ) (h : Fin 2 → ℝ)
      (β : Bool → Fin 2 → ℝ) (μ₀ : Fin 2 → ℝ) (S₀ : Matrix (Fin 2) (Fin 2) ℝ),
      let Δβ := β true - β false
      (∀ k, ms.μ k = μ₀) ∧ (∀ k, ms.S k = S₀) ∧ h 0 ≠ h 1 ∧
      ScaledGaussianCLT P (fun n ω ↦ adjustedPooledATE 0 (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω)
        (ms.model2Y c h β n ω)) ((c true - c false) + μ₀ ⬝ᵥ Δβ)
        (aVarAdjustedPooled ms.σ ms.ρ ms.p μ₀ S₀ Δβ) ∧
      aVarAdjustedPooled ms.σ ms.ρ ms.p μ₀ S₀ Δβ = aVarMetaSW ms.σ ms.ρ ms.p S₀ Δβ ∧
      aVarPooledHomog ms.σ (pooledTreatProb ms.ρ ms.p) S₀ Δβ = 673 / 91 ∧
      aVarAdjustedPooled ms.σ ms.ρ ms.p μ₀ S₀ Δβ = 37 / 4 ∧
      aVarPooledHomog ms.σ (pooledTreatProb ms.ρ ms.p) S₀ Δβ <
        aVarAdjustedPooled ms.σ ms.ρ ms.p μ₀ S₀ Δβ := by
  let ρ : Fin 2 → ℝ := ![3 / 4, 1 / 4]; let p : Fin 2 → ℝ := ![4 / 5, 1 / 5]
  let μ₀ : Fin 2 → ℝ := ![1, -1]; let d₀ : Fin 2 → ℝ := ![1, 2]; let h : Fin 2 → ℝ := ![0, 5]
  let c : Bool → ℝ := fun w ↦ if w then 3 else 1
  let β : Bool → Fin 2 → ℝ := fun w ↦ if w then ![2, -1] else ![1, 0]
  obtain ⟨hP, ms, hσ, hρe, hpe, hμ, hS⟩ :=
    exists_homogDiscSample (ρ := ρ) (p := p) μ₀ d₀ (by norm_num [ρ, p, d₀])
  have heq := aVarAdjustedPooled_eq_aVarMetaSW ms.σ ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one μ₀
    (hS 0 ▸ ms.hS_posDef 0) (β true - β false)
  have hhom : aVarPooledHomog ms.σ (pooledTreatProb ms.ρ ms.p) (Matrix.diagonal d₀)
      (β true - β false) = 673 / 91 := by norm_num [hσ, hρe, hpe, aVarPooledHomog_def,
    pooledTreatProb_def, quadForm_diag_fin2, Fin.sum_univ_two, ρ, p, d₀, β]
  have hadj : aVarAdjustedPooled ms.σ ms.ρ ms.p μ₀ (Matrix.diagonal d₀) (β true - β false) =
      37 / 4 := by rw [heq]; norm_num [hσ, hρe, hpe, aVarMetaSW_def, quadForm_diag_fin2,
    Fin.sum_univ_two, ρ, p, d₀, β]
  exact ⟨ℕ → DiscObs, inferInstance, discreteSampleMeasure ρ p (fun _ ↦ μ₀) (fun _ ↦ d₀) 1, hP,
    ms, c, h, β, μ₀, Matrix.diagonal d₀, hμ, hS, by norm_num [h],
    scaledCLT_of_tendsto (ms.tendstoInDistribution_adjustedPooledATE 0 c h β hμ hS),
    heq, hhom, hadj, by rw [hhom, hadj]; norm_num⟩

end MainWitnessesAndErrata

end Papers.arxiv_2410_16870
