module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Chowdhury, Subhajit Dutta, Marc G.
   Genton, "Uniform-over-dimension convergence with application to location tests for
   high-dimensional data", arXiv:2403.16328, https://arxiv.org/abs/2403.16328. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2403_16328.Basic
public import Papers.arxiv_2403_16328.EigenWeights
public import Papers.arxiv_2403_16328.MultiSampleSetup
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Counterexamples for Multi-Sample Kernel Location Tests

Counterexamples on `MultiSampleSpace`, `multiSampleMeasure`, `multiSampleStat`, and
`centeredMultiSampleStat` witnessing statement discrepancies in `\label{thm:1}` and
`\label{thm:2}`(b) of Chowdhury--Dutta--Genton (`arXiv:2403.16328`).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_16328

private lemma not_tendsto_zero_of_eventually_ge {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ n, c ≤ a n) : ¬ Tendsto a atTop (𝓝 0) := fun ht ↦ by
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall h)]

private lemma map_sum_pi_stdGaussian (n : ℕ) :
    (Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1)).map (fun z ↦ ∑ i, z i) =
      gaussianReal 0 ((n + 1 : ℕ) : ℝ≥0) := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_); rw [charFun_map_sum_pi_eq_prod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Pi.pow_apply,
    charFun_gaussianReal, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma map_stdSum_pi_stdGaussian (n : ℕ) (hn : 0 < n) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
      (fun x : Fin n → ℝ ↦ (√(n : ℝ))⁻¹ * ∑ i, x i) = gaussianReal 0 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [show (fun x : Fin (m + 1) → ℝ ↦ (√((m + 1 : ℕ) : ℝ))⁻¹ * ∑ i, x i) =
      ((√((m + 1 : ℕ) : ℝ))⁻¹ * ·) ∘ (fun x ↦ ∑ i, x i) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), map_sum_pi_stdGaussian,
    gaussianReal_map_const_mul, mul_zero]; congr 1; apply NNReal.coe_injective
  simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, inv_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))]; push_cast; field_simp

private lemma hm_toLp (d : ℕ) :
    Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable
private lemma hc_coord {d : ℕ} (r : Fin d) :
    Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ (z r : ℝ)) := (EuclideanSpace.proj r).continuous
private def basisVec {d : ℕ} (r : Fin d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ if i = r then 1 else 0
private lemma basisVec_apply {d : ℕ} (r i : Fin d) : basisVec r i = if i = r then 1 else 0 := rfl
private lemma euclid_sum_apply {d : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin d)) (r : Fin d) : (∑ i ∈ s, g i) r = ∑ i ∈ s, g i r :=
  map_sum (EuclideanSpace.proj r) g s

private lemma bddAbove_abs_measureReal_sub_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E : ℕ → Set Ω) : BddAbove (range fun p ↦ |μ.real (E p) - 1|) := by
  refine ⟨1, ?_⟩; rintro _ ⟨p, rfl⟩; rw [abs_le]
  exact ⟨by linarith [measureReal_nonneg (μ := μ) (s := E p)],
    by linarith [measureReal_le_one (μ := μ) (s := E p)]⟩

private lemma real_preimage_Ioi {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f : Ω → ℝ}
    (hf : Measurable f) (c : ℝ) : μ.real {x | c < f x} = (μ.map f).real (Ioi c) := by
  simp only [Measure.real, Measure.map_apply hf measurableSet_Ioi]; rfl

private lemma int_id_gauss : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl
private lemma int_prod_fst_gauss :
    ∫ p : ℝ × ℝ, p.1 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 0 := by
  rw [integral_prod _ (int_id_gauss.comp_fst _)]; simp
private lemma int_prod_snd_gauss :
    ∫ p : ℝ × ℝ, p.2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 0 := by
  rw [integral_prod _ (int_id_gauss.comp_snd _)]; simp

private lemma groupMeanRankVec_coord {d K : ℕ} (nk : Fin K → ℕ)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Y : MultiSampleSpace d K nk) (k : Fin K) (r : Fin d) :
    groupMeanRankVec nk h Y k r = (nk k : ℝ)⁻¹ * ((∑ l : Fin K, nk l : ℕ) : ℝ)⁻¹ *
      ∑ i : Fin (nk k), ∑ l : Fin K, ∑ j : Fin (nk l), h (Y k i) (Y l j) r := by
  rw [groupMeanRankVec_def, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply]
  simp_rw [empRankVec_def, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply]
  rw [← Finset.mul_sum, ← mul_assoc]

private lemma measurable_multiSampleStat_of_continuous {d K : ℕ} (nk : Fin K → ℕ)
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hh : Continuous fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ h z.1 z.2) :
    Measurable (multiSampleStat nk h) := by
  have hc_ev k i : Continuous fun Y : MultiSampleSpace d K nk ↦ Y k i :=
    (continuous_apply i).comp (continuous_apply k)
  have hc_emp k i : Continuous fun Y : MultiSampleSpace d K nk ↦ empRankVec nk h Y (Y k i) := by
    simp_rw [funext fun Y ↦ empRankVec_def nk h Y (Y k i)]
    exact (continuous_finsetSum _ fun l _ ↦ continuous_finsetSum _ fun j _ ↦
      hh.comp ((hc_ev k i).prodMk (hc_ev l j))).const_smul (((∑ l : Fin K, nk l : ℕ) : ℝ)⁻¹)
  have hc_grp k : Continuous fun Y : MultiSampleSpace d K nk ↦ groupMeanRankVec nk h Y k := by
    simp_rw [funext fun Y ↦ groupMeanRankVec_def nk h Y k]
    exact (continuous_finsetSum _ fun i _ ↦ hc_emp k i).const_smul ((nk k : ℝ)⁻¹)
  refine Continuous.measurable ?_; simp_rw [funext (multiSampleStat_def nk h)]
  exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul ((hc_grp k).norm.pow 2)

private lemma shiftedMeasure_zero_eq {E : Type*} [AddZeroClass E] [MeasurableSpace E]
    (μ : Measure E) : shiftedMeasure μ 0 = μ := by rw [shiftedMeasure_def]; simp [add_zero]

/-! ### 1. Counterexample to Theorem `thm:1` with unbounded degenerate remainder -/
section Thm1Counterexample

private def thm1Nu0 (p : ℕ) : Measure (EuclideanSpace ℝ (Fin (p + 2))) :=
  (Measure.pi fun _ : Fin (p + 2) ↦ gaussianReal 0 1).map (WithLp.toLp 2)
private instance instIsProbThm1Nu0 (p : ℕ) : IsProbabilityMeasure (thm1Nu0 p) :=
  (Measure.isProbabilityMeasure_map_iff (hm_toLp (p + 2)).aemeasurable).mpr inferInstance
private def thm1Kernel (p : ℕ) (x y : EuclideanSpace ℝ (Fin (p + 2))) :
    EuclideanSpace ℝ (Fin (p + 2)) := WithLp.toLp 2 fun i : Fin (p + 2) ↦
  if i.1 = 0 then ((p : ℝ) + 1) ^ 2 * (x 0 * y ⟨1, by omega⟩ - y 0 * x ⟨1, by omega⟩)
  else if i.1 = 1 then x 0 - y 0 else 0

private lemma thm1Kernel_eq_basis (p : ℕ) (x y : EuclideanSpace ℝ (Fin (p + 2))) :
    thm1Kernel p x y = (((p : ℝ) + 1) ^ 2 * (x 0 * y ⟨1, by omega⟩ - y 0 * x ⟨1, by omega⟩)) •
      basisVec 0 + (x 0 - y 0) • basisVec ⟨1, by omega⟩ := by
  ext i; simp only [thm1Kernel, WithLp.ofLp_add, Pi.add_apply, PiLp.smul_apply, smul_eq_mul,
    WithLp.ofLp_toLp, basisVec_apply, Fin.ext_iff, Fin.val_zero]
  by_cases h0 : i.1 = 0 <;> [simp [h0]; (by_cases h1 : i.1 = 1 <;> simp [h0, h1])]

private lemma isAntisymmetric_thm1Kernel (p : ℕ) : IsAntisymmetricKernel (thm1Kernel p) := by
  rw [isAntisymmetricKernel_def]; intro x y; simp_rw [thm1Kernel_eq_basis, neg_add, ← neg_smul]
  congr 2 <;> ring

private lemma continuous_thm1Kernel (p : ℕ) : Continuous fun
    z : EuclideanSpace ℝ (Fin (p + 2)) × EuclideanSpace ℝ (Fin (p + 2)) ↦ thm1Kernel p z.1 z.2 := by
  let Z := EuclideanSpace ℝ (Fin (p + 2)) × EuclideanSpace ℝ (Fin (p + 2))
  let r0 : Fin (p + 2) := 0; let r1 : Fin (p + 2) := ⟨1, by omega⟩; simp_rw [thm1Kernel_eq_basis]
  have c01 := (hc_coord r0).comp (continuous_fst : Continuous fun z : Z ↦ z.1)
  have c02 := (hc_coord r0).comp (continuous_snd : Continuous fun z : Z ↦ z.2)
  have c11 := (hc_coord r1).comp (continuous_fst : Continuous fun z : Z ↦ z.1)
  have c12 := (hc_coord r1).comp (continuous_snd : Continuous fun z : Z ↦ z.2)
  exact ((continuous_const.mul ((c01.mul c12).sub (c02.mul c11))).smul continuous_const).add
    ((c01.sub c02).smul continuous_const)

private lemma mp_proj01_thm1 (p : ℕ) :
    MeasurePreserving (fun z : EuclideanSpace ℝ (Fin (p + 2)) ↦ (z 0, z ⟨1, by omega⟩))
      (thm1Nu0 p) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let r0 : Fin (p + 2) := 0; let r1 : Fin (p + 2) := ⟨1, by omega⟩
  have hind := (iIndepFun_pi (μ := fun _ : Fin (p + 2) ↦ gaussianReal 0 1)
    fun _ ↦ measurable_id.aemeasurable).indepFun (by simp [r0, r1] : r0 ≠ r1)
  have hm : Measurable fun z : EuclideanSpace ℝ (Fin (p + 2)) ↦ (z r0, z r1) :=
    (hc_coord r0).measurable.prodMk (hc_coord r1).measurable
  refine ⟨hm, ?_⟩; rw [thm1Nu0, Measure.map_map hm (hm_toLp (p + 2)),
    show ((fun z : EuclideanSpace ℝ (Fin (p + 2)) ↦ (z r0, z r1)) ∘ WithLp.toLp 2) =
      fun u : Fin (p + 2) → ℝ ↦ (u r0, u r1) from rfl,
    hind.map_prod_eq_prod_map_map (measurable_pi_apply r0).aemeasurable
      (measurable_pi_apply r1).aemeasurable,
    (measurePreserving_eval _ r0).map_eq, (measurePreserving_eval _ r1).map_eq]

private lemma mp_coord_thm1 (p : ℕ) (r : Fin (p + 2)) :
    MeasurePreserving (fun z : EuclideanSpace ℝ (Fin (p + 2)) ↦ (z r : ℝ))
      (thm1Nu0 p) (gaussianReal 0 1) := ⟨(hc_coord r).measurable, by
  rw [thm1Nu0, Measure.map_map (hc_coord r).measurable (hm_toLp (p + 2))]
  exact (measurePreserving_eval (fun _ : Fin (p + 2) ↦ gaussianReal 0 1) r).map_eq⟩

private lemma memLp_coord_thm1 (p : ℕ) (r : Fin (p + 2)) :
    MemLp (fun z : EuclideanSpace ℝ (Fin (p + 2)) ↦ (z r : ℝ)) 2 (thm1Nu0 p) :=
  (memLp_id_gaussianReal 2).comp_measurePreserving (mp_coord_thm1 p r)

private lemma memLp_thm1Kernel (p : ℕ) : MemLp (fun z : EuclideanSpace ℝ (Fin (p + 2)) ×
    EuclideanSpace ℝ (Fin (p + 2)) ↦ thm1Kernel p z.1 z.2) 2 ((thm1Nu0 p).prod (thm1Nu0 p)) := by
  let E := EuclideanSpace ℝ (Fin (p + 2)); let r0 : Fin (p + 2) := 0
  let r1 : Fin (p + 2) := ⟨1, by omega⟩
  have hprod a b : MemLp (fun z : E × E ↦ z.1 a * z.2 b) 2 ((thm1Nu0 p).prod (thm1Nu0 p)) := by
    have hc : Continuous fun z : E × E ↦ z.1 a * z.2 b :=
      ((hc_coord a).comp continuous_fst).mul ((hc_coord b).comp continuous_snd)
    rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
    simpa only [Pi.pow_apply, mul_pow] using
      (memLp_coord_thm1 p a).integrable_sq.mul_prod (memLp_coord_thm1 p b).integrable_sq
  simp_rw [thm1Kernel_eq_basis]
  exact (((1 : ℝ →L[ℝ] ℝ).smulRight (basisVec r0)).comp_memLp' ((((hprod r0 r1).sub
      ((hprod r1 r0).ae_eq (ae_of_all _ fun z ↦ mul_comm (z.1 r1) (z.2 r0)))).const_mul
    (((p : ℝ) + 1) ^ 2)))).add (((1 : ℝ →L[ℝ] ℝ).smulRight (basisVec r1)).comp_memLp'
      (((memLp_coord_thm1 p r0).comp_fst (thm1Nu0 p)).sub
        ((memLp_coord_thm1 p r0).comp_snd (thm1Nu0 p))))

private lemma thm1_condAndDegenerate (p : ℕ) :
    let ν : Fin 2 → Measure (EuclideanSpace ℝ (Fin (p + 2))) := fun _ ↦ thm1Nu0 p
    (∀ (k l : Fin 2) (z : EuclideanSpace ℝ (Fin (p + 2))),
      condKernelLeft ν (thm1Kernel p) k l z = (z 0) • basisVec ⟨1, by omega⟩) ∧
    (∀ (k l : Fin 2) (z : EuclideanSpace ℝ (Fin (p + 2))),
      condKernelRight ν (thm1Kernel p) k l z = -(z 0) • basisVec ⟨1, by omega⟩) ∧
    (∀ k l : Fin 2, ∫ z, ‖degenerateKernel ν (thm1Kernel p) k l z.1 z.2‖ ^ 2
      ∂((ν k).prod (ν l)) = 2 * ((p : ℝ) + 1) ^ 4) := by
  intro ν; let E := EuclideanSpace ℝ (Fin (p + 2)); have hanti := isAntisymmetric_thm1Kernel p
  have hpm k l : pairKernelMean ν (thm1Kernel p) k l = 0 := pairKernelMean_def ν _ k l ▸
    integral_antisymm_self_prod (thm1Nu0 p) ((isAntisymmetricKernel_def _).mp hanti)
  let r0 : Fin (p + 2) := 0; let r1 : Fin (p + 2) := ⟨1, by omega⟩
  have hint0 r : ∫ z, z r ∂(thm1Nu0 p) = 0 := by
    have h := mp_coord_thm1 p r
    rw [← integral_map (f := fun t : ℝ ↦ t) h.measurable.aemeasurable
      continuous_id.aestronglyMeasurable, h.map_eq]; simp
  have hint_sq r : ∫ z, (z r) ^ 2 ∂(thm1Nu0 p) = 1 := by
    have h := mp_coord_thm1 p r
    rw [← integral_map (f := fun t : ℝ ↦ t ^ 2) h.measurable.aemeasurable
        (continuous_pow 2).aestronglyMeasurable, h.map_eq,
      ← integral_map (f := fun w : ℝ ↦ w) (by fun_prop : Measurable fun t : ℝ ↦ t ^ 2).aemeasurable
        continuous_id.aestronglyMeasurable, TauCeti.Probability.gaussianReal_map_sq]
    exact (TauCeti.Probability.integral_id_chiSquaredMeasure zero_le_one).trans (by ring)
  have hleft k l (z : E) : condKernelLeft ν (thm1Kernel p) k l z = (z 0) • basisVec r1 := by
    rw [condKernelLeft_def]
    simp_rw [show ∀ y, centeredKernel ν (thm1Kernel p) k l z y = (((p : ℝ) + 1) ^ 2 *
        (z r0 * y r1 - y r0 * z r1)) • basisVec r0 + (z r0 - y r0) • basisVec r1 from fun y ↦ by
      rw [centeredKernel_def, hpm k l, sub_zero, thm1Kernel_eq_basis]]; dsimp only [ν]
    have hm1 r := (memLp_coord_thm1 p r).integrable one_le_two
    have hi0 : Integrable (fun y : E ↦ (((p : ℝ) + 1) ^ 2 *
        (z r0 * y r1 - y r0 * z r1)) • basisVec r0) (thm1Nu0 p) :=
      ((((hm1 r1).const_mul (z r0)).sub ((hm1 r0).mul_const (z r1))).const_mul _).smul_const _
    have hi1 : Integrable (fun y : E ↦ (z r0 - y r0) • basisVec r1) (thm1Nu0 p) :=
      ((integrable_const (z r0)).sub (hm1 r0)).smul_const _
    rw [integral_add hi0 hi1, integral_smul_const, integral_smul_const, integral_const_mul,
      integral_sub ((hm1 r1).const_mul _) ((hm1 r0).mul_const _), integral_const_mul,
      integral_mul_const, integral_sub (integrable_const _) (hm1 r0), integral_const,
      probReal_univ, one_smul, hint0, hint0]; simp [r0]
  have hright k l (z : E) : condKernelRight ν (thm1Kernel p) k l z = -(z 0) • basisVec r1 := by
    rw [condKernelRight_eq_neg_condKernelLeft ν hanti k l z, hleft l k z, neg_smul]
  refine ⟨hleft, hright, fun k l ↦ ?_⟩
  have hdeg x y : degenerateKernel ν (thm1Kernel p) k l x y =
      (((p : ℝ) + 1) ^ 2 * (x r0 * y r1 - y r0 * x r1)) • basisVec r0 := by
    rw [degenerateKernel_def, centeredKernel_def, hpm k l, sub_zero, hleft k l x, hright k l y,
      thm1Kernel_eq_basis]; ext i; simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply,
        Pi.sub_apply, PiLp.smul_apply, smul_eq_mul, r0]; ring
  have hnsq c : ‖c • basisVec r0‖ ^ 2 = c ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq]
    simp_rw [show ∀ i : Fin (p + 2), ‖basisVec r0 i‖ ^ 2 = if i = r0 then 1 else 0 from
      fun i ↦ by rw [basisVec_apply]; split_ifs <;> simp]; simp
  simp_rw [hdeg, hnsq, mul_pow, ← pow_mul]; dsimp only [ν]; rw [integral_const_mul]
  have hsq_p a b :=
    (memLp_coord_thm1 p a).integrable_sq.mul_prod (memLp_coord_thm1 p b).integrable_sq
  have hmp := mp_proj01_thm1 p
  have h1 : Integrable (fun x : E ↦ x r0 * x r1) (thm1Nu0 p) :=
    hmp.integrable_comp_of_integrable (int_id_gauss.mul_prod int_id_gauss)
  have hcross0 : ∫ x : E, x r0 * x r1 ∂(thm1Nu0 p) = 0 := by
    refine (integral_map (f := fun q : ℝ × ℝ ↦ q.1 * q.2) hmp.measurable.aemeasurable
      (continuous_fst.mul continuous_snd).aestronglyMeasurable).symm.trans ?_
    rw [hmp.map_eq, integral_prod_mul (f := fun t : ℝ ↦ t) (g := fun t : ℝ ↦ t)]; simp
  rw [show (fun z : E × E ↦ (z.1 r0 * z.2 r1 - z.2 r0 * z.1 r1) ^ 2) = fun z ↦
        ((z.1 r0) ^ 2 * (z.2 r1) ^ 2 + (z.1 r1) ^ 2 * (z.2 r0) ^ 2) -
          2 * ((z.1 r0 * z.1 r1) * (z.2 r0 * z.2 r1)) by ext z; ring,
    integral_sub (f := fun z : E × E ↦ (z.1 r0) ^ 2 * (z.2 r1) ^ 2 + (z.1 r1) ^ 2 * (z.2 r0) ^ 2)
      ((hsq_p r0 r1).add (hsq_p r1 r0)) ((h1.mul_prod h1).const_mul 2),
    integral_add (f := fun z : E × E ↦ (z.1 r0) ^ 2 * (z.2 r1) ^ 2)
      (hsq_p r0 r1) (hsq_p r1 r0), integral_const_mul,
    integral_prod_mul (f := fun x : E ↦ (x r0) ^ 2) (g := fun y : E ↦ (y r1) ^ 2),
    integral_prod_mul (f := fun x : E ↦ (x r1) ^ 2) (g := fun y : E ↦ (y r0) ^ 2),
    integral_prod_mul (f := fun x : E ↦ x r0 * x r1) (g := fun y : E ↦ y r0 * y r1),
    hint_sq, hint_sq, hcross0]; ring

private def fourSums (m p : ℕ) (Y : MultiSampleSpace (p + 2) 2 (fun _ ↦ m + 1)) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  ((∑ i : Fin (m + 1), Y 0 i 0, ∑ i : Fin (m + 1), Y 0 i ⟨1, by omega⟩),
   (∑ j : Fin (m + 1), Y 1 j 0, ∑ j : Fin (m + 1), Y 1 j ⟨1, by omega⟩))

private lemma map_fourSums_eq (m p : ℕ) :
    let gv : Measure ℝ := gaussianReal 0 ((m + 1 : ℕ) : ℝ≥0)
    (multiSampleMeasure (fun _ : Fin 2 ↦ m + 1) (fun _ : Fin 2 ↦ thm1Nu0 p)).map (fourSums m p) =
      (gv.prod gv).prod (gv.prod gv) := by
  intro gv; let E := EuclideanSpace ℝ (Fin (p + 2))
  let r0 : Fin (p + 2) := 0; let r1 : Fin (p + 2) := ⟨1, by omega⟩
  let grpSum (s : Fin (m + 1) → E) : ℝ × ℝ := (∑ i, s i r0, ∑ i, s i r1)
  have hm_grp : Measurable grpSum :=
    (Finset.measurable_sum _ fun i _ ↦ (hc_coord r0).measurable.comp (measurable_pi_apply i)).prodMk
      (Finset.measurable_sum _ fun i _ ↦ (hc_coord r1).measurable.comp (measurable_pi_apply i))
  let μ_grp := Measure.pi fun _ : Fin (m + 1) ↦ thm1Nu0 p
  have hgrp_law : μ_grp.map grpSum = gv.prod gv := by
    have hmp01 := mp_proj01_thm1 p
    let f1 (s : Fin (m + 1) → E) (i : Fin (m + 1)) := (s i 0, s i r1)
    let f2 := ⇑(MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin (m + 1)))
    let sumFn (u : Fin (m + 1) → ℝ) : ℝ := ∑ i, u i
    have hsum_m : Measurable sumFn := Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
    have hf1 : Measurable f1 :=
      measurable_pi_iff.mpr fun i ↦ hmp01.measurable.comp (measurable_pi_apply i)
    have hf2 : Measurable f2 := (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ _).measurable
    have h1 : μ_grp.map f1 =
        Measure.pi fun _ : Fin (m + 1) ↦ (gaussianReal 0 1).prod (gaussianReal 0 1) := by
      rw [Measure.pi_map_pi fun _ ↦ hmp01.measurable.aemeasurable]; simp_rw [hmp01.map_eq]
    let π1 := Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1
    rw [show grpSum = Prod.map sumFn sumFn ∘ f2 ∘ f1 by ext s <;> rfl,
      ← Measure.map_map (hsum_m.prodMap hsum_m) (hf2.comp hf1), ← Measure.map_map hf2 hf1, h1,
      (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin (m + 1))
        (fun _ ↦ gaussianReal 0 1) (fun _ ↦ gaussianReal 0 1)).map_eq,
      ← Measure.map_prod_map π1 π1 hsum_m hsum_m, map_sum_pi_stdGaussian]
  rw [multiSampleMeasure_def, show fourSums m p = Prod.map grpSum grpSum ∘
      ⇑(MeasurableEquiv.finTwoArrow (α := Fin (m + 1) → E)) from rfl,
    ← Measure.map_map (hm_grp.prodMap hm_grp)
      (MeasurableEquiv.finTwoArrow (α := Fin (m + 1) → E)).measurable,
    (measurePreserving_finTwoArrow μ_grp).map_eq,
    ← Measure.map_prod_map μ_grp μ_grp hm_grp hm_grp, hgrp_law]

private lemma thm1_diverge_prob (m : ℕ) (R : ℝ) :
    Tendsto (fun p : ℕ ↦ (multiSampleMeasure (fun _ : Fin 2 ↦ m + 1) (fun _ ↦ thm1Nu0 p)).real
      {Y | R ≤ multiSampleStat (fun _ : Fin 2 ↦ m + 1) (thm1Kernel p) Y / √2}) atTop (𝓝 1) := by
  let nk : Fin 2 → ℕ := fun _ ↦ m + 1; let cm : ℝ := (4 * ((m : ℝ) + 1) ^ 3 * √2)⁻¹
  have hstat_lb (p : ℕ) (Y : MultiSampleSpace (p + 2) 2 nk) :
      cm * ((p : ℝ) + 1) ^ 4 * ((fourSums m p Y).1.1 * (fourSums m p Y).2.2 -
        (fourSums m p Y).1.2 * (fourSums m p Y).2.1) ^ 2 ≤
          multiSampleStat nk (thm1Kernel p) Y / √2 := by
    have hr0 : groupMeanRankVec nk (thm1Kernel p) Y 0 0 = (2 * ((m : ℝ) + 1) ^ 2)⁻¹ *
        ((p : ℝ) + 1) ^ 2 * ((fourSums m p Y).1.1 * (fourSums m p Y).2.2 -
          (fourSums m p Y).1.2 * (fourSums m p Y).2.1) := by
      rw [groupMeanRankVec_coord]
      have heval (i j : Fin (m + 1)) (k : Fin 2) : thm1Kernel p (Y 0 i) (Y k j) 0 =
          ((p : ℝ) + 1) ^ 2 * (Y 0 i 0 * Y k j ⟨1, by omega⟩ - Y k j 0 * Y 0 i ⟨1, by omega⟩) := by
        simp [thm1Kernel]
      have hbilin (u₀ u₁ v₀ v₁ : Fin (m + 1) → ℝ) : (∑ i, ∑ j, (u₀ i * v₁ j - v₀ j * u₁ i)) =
          (∑ i, u₀ i) * (∑ j, v₁ j) - (∑ i, u₁ i) * (∑ j, v₀ j) := by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]; ring
      simp only [nk, Fin.sum_univ_two, heval, ← Finset.mul_sum, Finset.sum_add_distrib, hbilin,
        fourSums]; push_cast; field_simp; ring
    have hnorm_ge : (groupMeanRankVec nk (thm1Kernel p) Y 0 0) ^ 2 ≤
        ‖groupMeanRankVec nk (thm1Kernel p) Y 0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simpa [Real.norm_eq_abs, sq_abs] using Finset.single_le_sum
        (fun i _ ↦ sq_nonneg ‖groupMeanRankVec nk (thm1Kernel p) Y 0 i‖) (Finset.mem_univ 0)
    have hstat_ge : ((m : ℝ) + 1) * (groupMeanRankVec nk (thm1Kernel p) Y 0 0) ^ 2 ≤
        multiSampleStat nk (thm1Kernel p) Y := by
      rw [multiSampleStat_def, Fin.sum_univ_two]; dsimp only [nk]; push_cast
      linarith [mul_le_mul_of_nonneg_left hnorm_ge (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1),
        show 0 ≤ ((m : ℝ) + 1) * ‖groupMeanRankVec nk (thm1Kernel p) Y 1‖ ^ 2 by positivity]
    have hlhs : ((m : ℝ) + 1) * (groupMeanRankVec nk (thm1Kernel p) Y 0 0) ^ 2 / √2 =
        cm * ((p : ℝ) + 1) ^ 4 * ((fourSums m p Y).1.1 * (fourSums m p Y).2.2 -
          (fourSums m p Y).1.2 * (fourSums m p Y).2.1) ^ 2 := by
      dsimp only [cm]; rw [hr0]; field_simp; ring
    exact hlhs ▸ div_le_div_of_nonneg_right hstat_ge (Real.sqrt_nonneg 2)
  let gv : Measure ℝ := gaussianReal 0 ((m + 1 : ℕ) : ℝ≥0); let Q := (gv.prod gv).prod (gv.prod gv)
  have hae_det : ∀ᵐ q : (ℝ × ℝ) × (ℝ × ℝ) ∂Q, q.1.1 * q.2.2 - q.1.2 * q.2.1 ≠ 0 := by
    let _ : NullSingletonClass gv := nullSingletonClass_gaussianReal (by positivity)
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (by fun_prop) measurable_const).compl).mpr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne gv 0)] with a ha
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (by fun_prop) measurable_const).compl).mpr (ae_of_all _ fun b₁ ↦ ?_)
    exact (Measure.ae_ne gv ((a.2 * b₁) / a.1)).mono fun b₂ hb₂ h0 ↦
      hb₂ ((eq_div_iff ha).mpr (by have hmem : a.1 * b₂ - a.2 * b₁ = 0 := h0; linarith))
  let S (p : ℕ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {q | R ≤ cm * ((p : ℝ) + 1) ^ 4 * (q.1.1 * q.2.2 - q.1.2 * q.2.1) ^ 2}
  have hS_ms (p : ℕ) : MeasurableSet (S p) := measurableSet_le measurable_const (by fun_prop)
  have hQ_lim : Tendsto (fun p : ℕ ↦ Q.real (S p)) atTop (𝓝 1) := by
    simp_rw [show ∀ p, Q.real (S p) = ∫ q, (S p).indicator (fun _ ↦ (1 : ℝ)) q ∂Q from fun p ↦ by
      simp [integral_indicator (hS_ms p), Measure.real]]
    have hae_lim : ∀ᵐ q ∂Q,
        Tendsto (fun p : ℕ ↦ (S p).indicator (fun _ ↦ (1 : ℝ)) q) atTop (𝓝 1) := by
      filter_upwards [hae_det] with q hq
      have ht : Tendsto (fun p : ℕ ↦
          ((p : ℝ) + 1) ^ 4 * (cm * (q.1.1 * q.2.2 - q.1.2 * q.2.1) ^ 2)) atTop atTop :=
        ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atTop_mul_const
            (mul_pos (by dsimp [cm]; positivity) (sq_pos_of_ne_zero hq))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ht.eventually_ge_atTop R] with p hp
      exact (Set.indicator_of_mem (by dsimp [S]; linarith) (fun _ ↦ (1 : ℝ))).symm
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun p ↦ aestronglyMeasurable_const.indicator (hS_ms p)) (integrable_const 1)
      (fun p ↦ ae_of_all _ fun q ↦ by by_cases hq : q ∈ S p <;> simp [hq]) hae_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    hQ_lim tendsto_const_nhds (fun p ↦ ?_) (fun _ ↦ measureReal_le_one)
  have hm4 : Measurable (fourSums m p) := by
    let r0 : Fin (p + 2) := 0; let r1 : Fin (p + 2) := ⟨1, by omega⟩
    have hc k r : Measurable fun Y : MultiSampleSpace (p + 2) 2 (fun _ ↦ m + 1) ↦ ∑ i, Y k i r :=
      Finset.measurable_sum _ fun i _ ↦
        (hc_coord r).measurable.comp ((measurable_pi_apply i).comp (measurable_pi_apply k))
    exact ((hc 0 r0).prodMk (hc 0 r1)).prodMk ((hc 1 r0).prodMk (hc 1 r1))
  rw [show Q.real (S p) = (multiSampleMeasure nk (fun _ ↦ thm1Nu0 p)).real (fourSums m p ⁻¹' S p)
    by dsimp only [Q, nk]; rw [Measure.real, ← map_fourSums_eq m p,
      Measure.map_apply hm4 (hS_ms p), ← Measure.real]]
  exact measureReal_mono fun Y hY ↦ (mem_preimage.mp hY).trans (hstat_lb p Y)

private lemma thm1_not_tendstoUniformly (γ : (p : ℕ) → Fin (2 * (p + 2)) → ℝ)
    (hγ : ∀ p i, γ p i = if i.1 = 0 then 1 else 0)
    (hsum_γ : ∀ p, ∑ i : Fin (2 * (p + 2)), (γ p i) ^ 2 = 1) :
    ¬ TendstoUniformlyInDistributionRV
      (fun m p ↦ multiSampleMeasure (fun _ : Fin 2 ↦ m + 1) (fun _ ↦ thm1Nu0 p))
      (fun p ↦ Measure.pi fun _ : Fin (2 * (p + 2)) ↦ TauCeti.Probability.chiSquaredMeasure 1)
      (fun m p Y ↦ multiSampleStat (fun _ : Fin 2 ↦ m + 1) (thm1Kernel p) Y / √2)
      (fun p U ↦ ∑ i : Fin (2 * (p + 2)), normalizedWeights (γ p) i * U i) := by
  intro hunif; rw [tendstoUniformlyInDistributionRV_def] at hunif
  let P m p := multiSampleMeasure (fun _ : Fin 2 ↦ m + 1) (fun _ ↦ thm1Nu0 p)
  let X m p Y := multiSampleStat (fun _ : Fin 2 ↦ m + 1) (thm1Kernel p) Y / √2
  have hm_stat m p : Measurable (X m p) :=
    (measurable_multiSampleStat_of_continuous _ (continuous_thm1Kernel p)).div_const _
  let _ m p : IsProbabilityMeasure ((P m p).map (X m p)) :=
    (Measure.isProbabilityMeasure_map_iff (hm_stat m p).aemeasurable).mpr inferInstance
  let _ p : IsProbabilityMeasure ((Measure.pi fun _ : Fin (2 * (p + 2)) ↦
      TauCeti.Probability.chiSquaredMeasure 1).map
      (fun U ↦ ∑ i : Fin (2 * (p + 2)), normalizedWeights (γ p) i * U i)) := by
    rw [← weightedChiSqLaw_def]; infer_instance
  rw [tendstoUniformlyInDistribution_iff_forall_eps] at hunif
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ max 0 (min 1 (1 - x / 2))) (by fun_prop) 1 fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)
  have hf_apply (x : ℝ) : f x = max 0 (min 1 (1 - x / 2)) := rfl
  obtain ⟨M, hM⟩ := hunif f (1 / 8) (by norm_num)
  have hlim_ge (p : ℕ) : (1 / 2 : ℝ) ≤ ∫ x, f x ∂weightedChiSqLaw (normalizedWeights (γ p)) := by
    let χ1 := TauCeti.Probability.chiSquaredMeasure 1
    let _ : IsProbabilityMeasure χ1 :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
    let _ : NeZero (2 * (p + 2)) := ⟨by omega⟩
    have hw_eq : weightedChiSqLaw (normalizedWeights (γ p)) = χ1.map (· / √2) := by
      rw [weightedChiSqLaw_def, show (fun U : Fin (2 * (p + 2)) → ℝ ↦
          ∑ i, normalizedWeights (γ p) i * U i) = (· / √2) ∘ Function.eval 0 from by
        ext U; rw [Function.comp_apply]
        have hpt i : normalizedWeights (γ p) i * U i = if i = 0 then U 0 / √2 else 0 := by
          rw [normalizedWeights_def, hsum_γ p, mul_one, hγ p i]
          rcases eq_or_ne i 0 with rfl | hi; · simp [div_eq_inv_mul]
          · simp [hi, show i.1 ≠ 0 from fun h0 ↦ hi (Fin.ext h0)]
        simp_rw [hpt]; simp,
        ← Measure.map_map (by fun_prop : Measurable fun x : ℝ ↦ x / √2) (measurable_pi_apply 0),
        (measurePreserving_eval (fun _ : Fin (2 * (p + 2)) ↦ χ1) 0).map_eq]
    rw [hw_eq, integral_map (by fun_prop) f.continuous.aestronglyMeasurable]
    have hid_int : Integrable (fun w : ℝ ↦ w) χ1 := by
      simpa using
        (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff zero_lt_one 1).mpr (by norm_num)
    have hsub_int : Integrable (fun w : ℝ ↦ 1 - w / (2 * √2)) χ1 :=
      (integrable_const 1).sub (hid_int.div_const (2 * √2))
    have hmono := integral_mono_ae hsub_int
      (Integrable.of_bound
        (f.continuous.comp (by fun_prop : Continuous fun w : ℝ ↦ w / √2)).aestronglyMeasurable
        ‖f‖ (ae_of_all _ fun _ ↦ f.norm_coe_le_norm _))
      ((TauCeti.Probability.ae_nonneg_chiSquaredMeasure 1).mono fun w hw ↦ by
        change 1 - w / (2 * √2) ≤ f (w / √2)
        rw [hf_apply, show (w / √2) / 2 = w / (2 * √2) by ring,
          min_eq_right (sub_le_self 1 (by positivity))]
        exact le_max_right _ _)
    rw [integral_sub (integrable_const 1) (hid_int.div_const (2 * √2)), integral_const,
      probReal_univ, one_smul, integral_div,
      TauCeti.Probability.integral_id_chiSquaredMeasure zero_le_one] at hmono
    have h12 : (1 : ℝ) / (2 * √2) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one zero_lt_two
      (by linarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)])
    dsimp only [Function.comp_apply] at hmono; linarith
  obtain ⟨p₀, hp₀⟩ := ((tendsto_order.mp (thm1_diverge_prob M 2)).1 (7 / 8) (by norm_num)).exists
  have hstat_le : ∫ x, f x ∂((P M p₀).map (X M p₀)) ≤ 1 / 8 := by
    rw [integral_map (hm_stat M p₀).aemeasurable f.continuous.aestronglyMeasurable]
    let small := {Y | X M p₀ Y < 2}
    have hsmall_ms : MeasurableSet small := measurableSet_lt (hm_stat M p₀) measurable_const
    have hpt_le Y : f (X M p₀ Y) ≤ small.indicator (fun _ ↦ (1 : ℝ)) Y := by
      by_cases hY : Y ∈ small
      · rw [Set.indicator_of_mem hY, hf_apply]; exact max_le zero_le_one (min_le_left _ _)
      · have hge : 2 ≤ X M p₀ Y := le_of_not_gt hY
        rw [Set.indicator_of_notMem hY, hf_apply, min_eq_right (by linarith),
          max_eq_left (by linarith)]
    have hcompl : (P M p₀).real small ≤ 1 / 8 := by
      rw [show small = ({Y | 2 ≤ X M p₀ Y})ᶜ by ext; simp [small],
        measureReal_compl (measurableSet_le measurable_const (hm_stat M p₀)), probReal_univ]
      dsimp only [P, X]; linarith
    exact (integral_mono (Integrable.of_bound (f.continuous.aestronglyMeasurable.comp_measurable
        (hm_stat M p₀)) ‖f‖ (ae_of_all _ fun _ ↦ f.norm_coe_le_norm _))
      ((integrable_const (1 : ℝ)).indicator hsmall_ms) hpt_le).trans
      ((by simp [integral_indicator hsmall_ms, Measure.real] :
        ∫ Y, small.indicator (fun _ ↦ (1 : ℝ)) Y ∂_ = _).trans_le hcompl)
  have hclose := hM M le_rfl p₀; rw [← weightedChiSqLaw_def] at hclose
  dsimp only [P, X] at hstat_le; linarith [abs_lt.mp hclose, hlim_ge p₀]

/-- Under `H₀` (`a = 0`), an antisymmetric `L²` kernel on standard Gaussian distributions can have
`p`-independent Hájek conditional expectations and constant positive asymptotic Hájek Frobenius
norm `σ = √2` (satisfying `IsUniformEigenvalueTail`), while `E[‖degenerateKernel‖²]` grows as
`2 * (p + 1) ^ 4` and causes `centeredMultiSampleStat / σ` to diverge in probability to `+∞` as
`p → ∞` for every fixed `m`, refuting uniform-over-`p` convergence to `weightedChiSqLaw`. -/
theorem exists_counterexample_thm1_unbounded_degenerate_remainder :
    let nk (m : ℕ) : Fin 2 → ℕ := fun _ ↦ m + 1
    let ν₀ (p : ℕ) : Measure (EuclideanSpace ℝ (Fin (p + 2))) :=
      (Measure.pi fun _ : Fin (p + 2) ↦ gaussianReal 0 1).map (WithLp.toLp 2)
    let a (p : ℕ) : Fin 2 → EuclideanSpace ℝ (Fin (p + 2)) := 0
    let ν (p : ℕ) (k : Fin 2) : Measure (EuclideanSpace ℝ (Fin (p + 2))) :=
      shiftedMeasure (ν₀ p) (a p k)
    let h (p : ℕ) (x y : EuclideanSpace ℝ (Fin (p + 2))) : EuclideanSpace ℝ (Fin (p + 2)) :=
      WithLp.toLp 2 fun i : Fin (p + 2) ↦
        if i.1 = 0 then ((p : ℝ) + 1) ^ 2 * (x 0 * y ⟨1, by omega⟩ - y 0 * x ⟨1, by omega⟩)
        else if i.1 = 1 then x 0 - y 0 else 0
    let γ (p : ℕ) : Fin (2 * (p + 2)) → ℝ := fun i ↦ if i.1 = 0 then 1 else 0
    let σ : ℝ := √2
    (∀ (m : ℕ) (k : Fin 2), (nk m k : ℝ) / ((∑ r : Fin 2, nk m r : ℕ) : ℝ) = 1 / 2) ∧
    (∀ p : ℕ, NullLocationHyp (ν₀ p) (a p)) ∧ (∀ p : ℕ, IsAntisymmetricKernel (h p)) ∧
    (∀ (p : ℕ) (k l : Fin 2), MemLp (fun z : EuclideanSpace ℝ (Fin (p + 2)) ×
      EuclideanSpace ℝ (Fin (p + 2)) ↦ h p z.1 z.2) 2 ((ν p k).prod (ν p l))) ∧
    (∀ (m p : ℕ) (Y : MultiSampleSpace (p + 2) 2 (nk m)),
      centeredMultiSampleStat (nk m) (ν p) (h p) Y = multiSampleStat (nk m) (h p) Y) ∧
    (∀ (p : ℕ) (k l : Fin 2) (z : EuclideanSpace ℝ (Fin (p + 2))) (i : Fin (p + 2)),
      (condKernelLeft (ν p) (h p) k l z i = if i.1 = 1 then z 0 else 0) ∧
      (condKernelRight (ν p) (h p) k l z i = if i.1 = 1 then -z 0 else 0)) ∧
    (0 < σ ∧ (∀ p : ℕ, √(2 * ∑ i : Fin (2 * (p + 2)), (γ p i) ^ 2) = σ) ∧
      IsUniformEigenvalueTail (fun p : ℕ ↦ 2 * (p + 2)) γ) ∧
    (∀ (p : ℕ) (k l : Fin 2), ∫ z, ‖degenerateKernel (ν p) (h p) k l z.1 z.2‖ ^ 2
      ∂((ν p k).prod (ν p l)) = 2 * ((p : ℝ) + 1) ^ 4) ∧
    (∀ (m : ℕ) (R : ℝ), Tendsto (fun p : ℕ ↦ (multiSampleMeasure (nk m) (ν p)).real
      {Y | R ≤ multiSampleStat (nk m) (h p) Y / σ}) atTop (𝓝 1)) ∧
    ¬ TendstoUniformlyInDistributionRV (fun m p ↦ multiSampleMeasure (nk m) (ν p))
      (fun p ↦ Measure.pi fun _ : Fin (2 * (p + 2)) ↦ TauCeti.Probability.chiSquaredMeasure 1)
      (fun m p Y ↦ centeredMultiSampleStat (nk m) (ν p) (h p) Y / σ)
      (fun p U ↦ ∑ i : Fin (2 * (p + 2)), normalizedWeights (γ p) i * U i) := by
  intro nk ν₀ a ν h γ σ
  have hν_eq p : ν p = fun _ ↦ thm1Nu0 p := funext fun _ ↦ shiftedMeasure_zero_eq _
  have hh_eq p : h p = thm1Kernel p := rfl
  have hnull p : NullLocationHyp (ν₀ p) (a p) := by rw [nullLocationHyp_def]; intro _ _; rfl
  have hanti p : IsAntisymmetricKernel (h p) := isAntisymmetric_thm1Kernel p
  have hmem p k l : MemLp (fun z : EuclideanSpace ℝ (Fin (p + 2)) ×
      EuclideanSpace ℝ (Fin (p + 2)) ↦ h p z.1 z.2) 2 ((ν p k).prod (ν p l)) := by
    rw [hh_eq p, hν_eq p]; exact memLp_thm1Kernel p
  have hcent_eq m p Y :
      centeredMultiSampleStat (nk m) (ν p) (h p) Y = multiSampleStat (nk m) (h p) Y := by
    let _ : IsProbabilityMeasure (ν₀ p) := instIsProbThm1Nu0 p
    exact centeredMultiSampleStat_eq_multiSampleStat_of_null (fun _ ↦ Nat.succ_pos m) (hnull p)
      (fun k l ↦ (hmem p k l).integrable one_le_two) (hanti p) Y
  have hsum_γ p : ∑ i : Fin (2 * (p + 2)), (γ p i) ^ 2 = 1 := by
    let _ : NeZero (2 * (p + 2)) := ⟨by omega⟩
    simp_rw [show ∀ i : Fin (2 * (p + 2)), (γ p i) ^ 2 = if i = 0 then 1 else 0 from fun i ↦ by
      rcases eq_or_ne i 0 with rfl | hi; · simp [γ]
      · simp [γ, hi]]; simp
  refine ⟨fun m k ↦ by simp only [nk, Fin.sum_univ_two]; push_cast; field_simp; ring,
    hnull, hanti, hmem, hcent_eq, fun p k l z i ↦ ?_,
    ⟨by positivity, fun p ↦ by rw [hsum_γ p, mul_one], ?_⟩,
    fun p k l ↦ by rw [hν_eq p, hh_eq p]; exact (thm1_condAndDegenerate p).2.2 k l,
    fun m R ↦ by simpa [hν_eq, hh_eq] using thm1_diverge_prob m R, ?_⟩
  · have hc := thm1_condAndDegenerate p; rw [hν_eq p, hh_eq p, hc.1 k l z, hc.2.1 k l z]
    simp only [PiLp.smul_apply, smul_eq_mul, basisVec_apply]
    by_cases hi : i.1 = 1 <;> simp [Fin.ext_iff, hi]
  · refine isUniformEigenvalueTail_of_le_summable (ρ := fun k ↦ if k = 0 then 1 else 0)
      (summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
        simp only [Finset.mem_singleton] at hk; simp [hk]) fun p i ↦ ?_
    rw [hsum_γ p, Real.sqrt_one, div_one]
  · simp_rw [hcent_eq, hν_eq, hh_eq]; exact thm1_not_tendstoUniformly γ (fun _ _ ↦ rfl) hsum_γ

end Thm1Counterexample

/-! ### 2. Counterexamples to Theorem `thm:2`(b): Group Cancellation and Diminishing Shift -/

/-- Counterexample to the universal group quantifier in `\label{thm:2}`(b): with `K = 3`, equal
proportions `λ = (1/3, 1/3, 1/3)`, linear kernel `h x y = x - y`, `ν₀ = gaussianReal 0 1`, and
shifts `a = ![-1, 0, 1]`, `H₀` fails and pairwise non-degeneracy holds, yet for `k = 1` the
weighted shift expectation vanishes identically. -/
theorem exists_counterexample_thm2_every_k :
    let ν₀ : Measure ℝ := gaussianReal 0 1
    let h : ℝ → ℝ → ℝ := fun x y ↦ x - y
    let lam : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
    let a : Fin 3 → ℝ := ![-1, 0, 1]
    IsProbabilityMeasure ν₀ ∧
    (∀ x y, h x y = -h y x) ∧ (∀ k, 0 < lam k) ∧ (∑ k, lam k = 1) ∧ (a 0 ≠ a 1) ∧
    (∀ b₁ b₂ : ℝ, b₁ ≠ b₂ → ∫ p : ℝ × ℝ, h (b₁ + p.1) (b₂ + p.2) ∂(ν₀.prod ν₀) ≠ 0) ∧
    (∃ k : Fin 3, ∑ l : Fin 3, lam l * ∫ p : ℝ × ℝ, h (a k + p.1) (a l + p.2)
      ∂(ν₀.prod ν₀) = 0) := by
  intro ν₀ h lam a
  have hint_shift b₁ b₂ : ∫ p : ℝ × ℝ, h (b₁ + p.1) (b₂ + p.2) ∂(ν₀.prod ν₀) = b₁ - b₂ := by
    have hp1 := int_id_gauss.comp_fst ν₀; have hp2 := int_id_gauss.comp_snd ν₀
    rw [show (fun p : ℝ × ℝ ↦ h (b₁ + p.1) (b₂ + p.2)) = fun p ↦ (b₁ - b₂) + (p.1 - p.2)
        by ext p; dsimp [h]; ring,
      integral_add (f := fun _ : ℝ × ℝ ↦ b₁ - b₂) (g := fun p : ℝ × ℝ ↦ p.1 - p.2)
        (integrable_const _) (hp1.sub hp2),
      integral_sub hp1 hp2, integral_const, int_prod_fst_gauss, int_prod_snd_gauss]; simp [ν₀]
  refine ⟨inferInstance, fun _ _ ↦ by simp [h], fun _ ↦ by norm_num [lam], by simp [lam],
    by simp [a], fun b₁ b₂ hne ↦ by rw [hint_shift]; exact sub_ne_zero.mpr hne, ⟨1, ?_⟩⟩
  simp_rw [hint_shift]; simp [lam, a, Fin.sum_univ_three]

private lemma map_twoSample_linear_stat_gaussian (m : ℕ) (δ : ℝ) :
    let μ1 : Measure (Fin (m + 1) → ℝ) := Measure.pi (fun _ ↦ gaussianReal 0 1)
    let S : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ := fun xy ↦
      let n : ℝ := 2 * ((m : ℝ) + 1)
      let xbar : ℝ := ((m : ℝ) + 1)⁻¹ * ∑ i, xy.1 i
      let ybar : ℝ := ((m : ℝ) + 1)⁻¹ * ∑ j, (xy.2 j + δ)
      ((m : ℝ) + 1) * ((((m : ℝ) + 1) / n) * (xbar - ybar)) ^ 2 +
        ((m : ℝ) + 1) * ((((m : ℝ) + 1) / n) * (ybar - xbar)) ^ 2
    (μ1.prod μ1).map S =
      (gaussianReal 0 1).map (fun z : ℝ ↦ (z - √(((m : ℝ) + 1) / 2) * δ) ^ 2) := by
  intro μ1 S; let F := Fin (m + 1) → ℝ; let v : ℝ≥0 := ((m + 1 : ℕ) : ℝ≥0)⁻¹
  let φ (x : F) : ℝ := ((m : ℝ) + 1)⁻¹ * ∑ i, x i
  have hmean : μ1.map φ = gaussianReal 0 v := by
    rw [show φ = (((m : ℝ) + 1)⁻¹ * ·) ∘ (fun x : F ↦ ∑ i, x i) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), map_sum_pi_stdGaussian,
      gaussianReal_map_const_mul, mul_zero]; congr 1; apply NNReal.coe_injective
    simp only [v, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_inv]; push_cast; field_simp
  let c : ℝ := √(((m : ℝ) + 1) / 2)
  have hc_sq : c ^ 2 = ((m : ℝ) + 1) / 2 := Real.sq_sqrt (by positivity)
  have hdiff : (μ1.prod μ1).map (fun xy : F × F ↦ c * (φ xy.1 - φ xy.2)) = gaussianReal 0 1 := by
    rw [show (fun xy : F × F ↦ c * (φ xy.1 - φ xy.2)) =
        (fun ab : ℝ × ℝ ↦ c * (ab.1 - ab.2)) ∘ Prod.map φ φ from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_prod_map μ1 μ1 (by fun_prop) (by fun_prop), hmean,
      show ((gaussianReal 0 v).prod (gaussianReal 0 v)).map (fun ab : ℝ × ℝ ↦ c * (ab.1 - ab.2)) =
        ((gaussianReal 0 v).map (c * ·)) ∗ ((gaussianReal 0 v).map ((-c) * ·)) from by
        rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
          Measure.map_map (by fun_prop) (by fun_prop)]
        congr 1; ext ⟨a, b⟩; simp only [Function.comp_apply, Prod.map_apply]; ring,
      gaussianReal_map_const_mul, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal]
    simp only [mul_zero, add_zero]; congr 1; apply NNReal.coe_injective
    simp only [v, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_inv, NNReal.coe_one,
      neg_sq, hc_sq]; push_cast; field_simp; ring
  have hS_eq : S = (fun z : ℝ ↦ (z - c * δ) ^ 2) ∘ (fun xy : F × F ↦ c * (φ xy.1 - φ xy.2)) := by
    ext xy; simp only [S, φ, Function.comp_apply]
    have hsum_add : ((m : ℝ) + 1)⁻¹ * ∑ j : Fin (m + 1), (xy.2 j + δ) =
        ((m : ℝ) + 1)⁻¹ * ∑ j : Fin (m + 1), xy.2 j + δ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_add]; push_cast; field_simp
    rw [hsum_add, show ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1)) = 1 / 2 by field_simp]
    set d : ℝ := ((m : ℝ) + 1)⁻¹ * ∑ i, xy.1 i - ((m : ℝ) + 1)⁻¹ * ∑ j, xy.2 j
    rw [show ((m : ℝ) + 1)⁻¹ * ∑ i, xy.1 i - (((m : ℝ) + 1)⁻¹ * ∑ j, xy.2 j + δ) = d - δ
        by simp [d]; ring,
      show (((m : ℝ) + 1)⁻¹ * ∑ j, xy.2 j + δ) - ((m : ℝ) + 1)⁻¹ * ∑ i, xy.1 i = -(d - δ)
        by simp [d]; ring,
      show ((m : ℝ) + 1) * ((1 / 2) * (d - δ)) ^ 2 +
        ((m : ℝ) + 1) * ((1 / 2) * -(d - δ)) ^ 2 = (((m : ℝ) + 1) / 2) * (d - δ) ^ 2 by ring,
      ← hc_sq]; ring
  rw [hS_eq, ← Measure.map_map (by fun_prop) (by fun_prop), hdiff]

/-- Counterexample to uniform-over-`p` asymptotic consistency in `\label{thm:2}`(b): with `K = 2`,
`n₁ = n₂ = m + 1`, `h x y = x - y`, `ν₀ = gaussianReal 0 1`, and diminishing alternatives
`a_{p,1} = 0`, `a_{p,2} = (p + 1)⁻¹`, for every threshold `c > 0` the power fails to converge
to `1` uniformly over `p`. -/
theorem exists_counterexample_thm2_nonuniform_power (c : ℝ) (hc : 0 < c) :
    ∃ (δ : ℝ), 0 < δ ∧
      let μ (m : ℕ) : Measure ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
        (Measure.pi (fun _ : Fin (m + 1) ↦ gaussianReal 0 1)).prod
          (Measure.pi (fun _ : Fin (m + 1) ↦ gaussianReal 0 1))
      let S (m p : ℕ) (xy : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) : ℝ :=
        let n : ℝ := 2 * ((m : ℝ) + 1)
        let xbar : ℝ := ((m : ℝ) + 1)⁻¹ * ∑ i, xy.1 i
        let ybar : ℝ := ((m : ℝ) + 1)⁻¹ * ∑ j, (xy.2 j + ((p : ℝ) + 1)⁻¹)
        let R1 : ℝ := (((m : ℝ) + 1) / n) * (xbar - ybar)
        let R2 : ℝ := (((m : ℝ) + 1) / n) * (ybar - xbar)
        ((m : ℝ) + 1) * R1 ^ 2 + ((m : ℝ) + 1) * R2 ^ 2
      (∀ m : ℕ, ∃ p : ℕ, (μ m).real {xy | c < S m p xy} ≤ 1 - δ) ∧
      (∀ m : ℕ, δ ≤ ⨆ p : ℕ, |(μ m).real {xy | c < S m p xy} - 1|) ∧
      ¬ Tendsto (fun m : ℕ ↦ ⨆ p : ℕ, |(μ m).real {xy | c < S m p xy} - 1|) atTop (𝓝 0) := by
  let δ : ℝ := (gaussianReal 0 1).real (Icc (-(√c / 2)) (√c / 2))
  have hrc_pos : 0 < √c / 2 := half_pos (Real.sqrt_pos.mpr hc)
  have hδ_pos : 0 < δ := by
    simp only [δ, Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero]
    have hsupp : Function.support (gaussianPDFReal 0 1) = univ := by
      ext x; simp [(gaussianPDFReal_pos 0 1 x one_ne_zero).ne']
    have hint_pos : 0 < ∫ x in Icc (-(√c / 2)) (√c / 2), gaussianPDFReal 0 1 x := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (gaussianPDFReal_nonneg 0 1))
        (integrable_gaussianPDFReal 0 1).restrict, hsupp, univ_inter, Real.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    rw [ENNReal.toReal_ofReal hint_pos.le]; exact hint_pos
  refine ⟨δ, hδ_pos, ?_⟩; intro μ S
  have hex (m : ℕ) : ∃ p : ℕ, (μ m).real {xy | c < S m p xy} ≤ 1 - δ := by
    let α : ℝ := √(((m : ℝ) + 1) / 2); obtain ⟨p, hp⟩ := exists_nat_gt (α / (√c / 2))
    refine ⟨p, ?_⟩
    have hshift_le : α * ((p : ℝ) + 1)⁻¹ ≤ √c / 2 :=
      (mul_inv_le_iff₀ (by positivity)).mpr (by nlinarith [hrc_pos, (div_lt_iff₀ hrc_pos).mp hp])
    rw [real_preimage_Ioi (μ m) (by dsimp only [S]; fun_prop),
      map_twoSample_linear_stat_gaussian m ((p : ℝ) + 1)⁻¹,
      ← real_preimage_Ioi (gaussianReal 0 1) (by fun_prop)]
    have hcomp_ge := measureReal_mono (μ := gaussianReal 0 1) (show Icc (-(√c / 2)) (√c / 2) ⊆
        ({z : ℝ | c < (z - α * ((p : ℝ) + 1)⁻¹) ^ 2})ᶜ from fun z hz hlt ↦ by
      have habs : |z - α * ((p : ℝ) + 1)⁻¹| ≤ √c := abs_le.mpr ⟨by
          have : 0 ≤ α * ((p : ℝ) + 1)⁻¹ := by positivity
          linarith [hz.1, hz.2, hshift_le],
        by have : 0 ≤ α * ((p : ℝ) + 1)⁻¹ := by positivity
           linarith [hz.1, hz.2, hshift_le]⟩
      have hle := (sq_abs _).symm.trans_le
        ((pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (Real.sq_sqrt hc.le))
      have hgt : c < (z - α * ((p : ℝ) + 1)⁻¹) ^ 2 := hlt; linarith)
    rw [measureReal_compl (measurableSet_lt measurable_const (by fun_prop)), probReal_univ]
      at hcomp_ge
    linarith
  have hsup (m : ℕ) : δ ≤ ⨆ p : ℕ, |(μ m).real {xy | c < S m p xy} - 1| := by
    obtain ⟨p, hp⟩ := hex m
    exact ((by linarith : δ ≤ -((μ m).real {xy | c < S m p xy} - 1)).trans (neg_le_abs _)).trans
      (le_ciSup (bddAbove_abs_measureReal_sub_one (μ m) fun q ↦ {xy | c < S m q xy}) p)
  exact ⟨hex, hsup, not_tendsto_zero_of_eventually_ge hδ_pos hsup⟩

/-! ### 3. Counterexample to Theorem `thm:2`(b) with unbounded pairwise kernel expectation -/

section Thm2UnboundedPairMean

private def thm2Nk (m : ℕ) : Fin 3 → ℕ := ![m + 1, m + 2, m + 3]
private def thm2Nu0 : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ((Measure.dirac (0 : ℝ)).prod (gaussianReal 0 1)).map (fun q : ℝ × ℝ ↦ WithLp.toLp 2 ![q.1, q.2])
private lemma measurable_vec2 : Measurable (fun q : ℝ × ℝ ↦ WithLp.toLp 2 ![q.1, q.2]) :=
  (hm_toLp 2).comp
    (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> [exact measurable_fst; exact measurable_snd])
private lemma measurable_vec0 : Measurable (fun t : ℝ ↦ WithLp.toLp 2 ![0, t]) :=
  measurable_vec2.comp (by fun_prop : Measurable fun t : ℝ ↦ ((0 : ℝ), t))
private lemma measurable_shiftVec0 (b : EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun t : ℝ ↦ b + WithLp.toLp 2 ![0, t]) := measurable_const.add measurable_vec0

private lemma thm2Nu0_eq_map :
    thm2Nu0 = (gaussianReal 0 1).map (fun t : ℝ ↦ WithLp.toLp 2 ![0, t]) := by
  have hm_p0 : Measurable (fun t : ℝ ↦ ((0 : ℝ), t)) := by fun_prop
  have hprod : (Measure.dirac (0 : ℝ)).prod (gaussianReal 0 1) =
      (gaussianReal 0 1).map (fun t : ℝ ↦ ((0 : ℝ), t)) := Measure.prod_eq fun s t hs ht ↦ by
    rw [Measure.map_apply hm_p0 (hs.prod ht), Measure.dirac_apply' 0 hs]
    by_cases h0 : (0 : ℝ) ∈ s
    · rw [Set.indicator_of_mem h0, show ((fun u : ℝ ↦ ((0 : ℝ), u)) ⁻¹' (s ×ˢ t)) = t by
        ext u; simp [h0], Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem h0, show ((fun u : ℝ ↦ ((0 : ℝ), u)) ⁻¹' (s ×ˢ t)) = ∅ by
        ext u; simp [h0], measure_empty, zero_mul]
  rw [thm2Nu0, hprod, Measure.map_map measurable_vec2 hm_p0]; rfl

private instance instIsProbThm2Nu0 : IsProbabilityMeasure thm2Nu0 := by
  rw [thm2Nu0_eq_map]
  exact (Measure.isProbabilityMeasure_map_iff measurable_vec0.aemeasurable).mpr inferInstance

private def thm2Shifts : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, √3], WithLp.toLp 2 ![2, 0]]
private def thm2Kernel (p : ℕ) (x y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(x 0 - y 0) / ((p : ℝ) + 1) ^ 2,
    (x 1 - y 1) + 2 * ((p : ℝ) + 1) * Real.sin (2 * Real.pi * (x 0 - y 0) / 3)]

private lemma thm2Kernel_add_coord1 (p : ℕ) (x y : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    thm2Kernel p (x + WithLp.toLp 2 ![0, s]) (y + WithLp.toLp 2 ![0, t]) =
      thm2Kernel p x y + (s - t) • basisVec 1 := by
  ext i; fin_cases i <;>
    [simp [thm2Kernel, basisVec]; (dsimp [thm2Kernel, basisVec]; simp; ring_nf)]

private lemma continuous_thm2Kernel (p : ℕ) :
    Continuous fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      thm2Kernel p z.1 z.2 := by
  let Z := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  let c01 := (hc_coord 0).comp (continuous_fst : Continuous fun z : Z ↦ z.1)
  let c02 := (hc_coord 0).comp (continuous_snd : Continuous fun z : Z ↦ z.2)
  let c11 := (hc_coord 1).comp (continuous_fst : Continuous fun z : Z ↦ z.1)
  let c12 := (hc_coord 1).comp (continuous_snd : Continuous fun z : Z ↦ z.2)
  simp_rw [show ∀ z : Z, thm2Kernel p z.1 z.2 = ((z.1 0 - z.2 0) / ((p : ℝ) + 1) ^ 2) • basisVec 0 +
      ((z.1 1 - z.2 1) + 2 * ((p : ℝ) + 1) * Real.sin (2 * Real.pi * (z.1 0 - z.2 0) / 3)) •
        basisVec 1 from fun z ↦ by ext i; fin_cases i <;> simp [thm2Kernel, basisVec]]
  exact (((c01.sub c02).div_const _).smul continuous_const).add
    (((c11.sub c12).add (continuous_const.mul (Real.continuous_sin.comp
      (((c01.sub c02).const_mul _).div_const _)))).smul continuous_const)

private lemma shifted_thm2Nu0_eq_map (b : EuclideanSpace ℝ (Fin 2)) :
    shiftedMeasure thm2Nu0 b = (gaussianReal 0 1).map (fun t : ℝ ↦ b + WithLp.toLp 2 ![0, t]) := by
  have hm_add : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x + b) :=
    (continuous_id.add continuous_const).measurable
  rw [shiftedMeasure_def, thm2Nu0_eq_map, Measure.map_map hm_add measurable_vec0]
  exact congrArg (Measure.map · (gaussianReal 0 1)) (funext fun _ ↦ add_comm _ b)

private lemma ae_coord0_shifted_thm2Nu0 (b : EuclideanSpace ℝ (Fin 2)) :
    ∀ᵐ x ∂shiftedMeasure thm2Nu0 b, x 0 = b 0 := by
  rw [shifted_thm2Nu0_eq_map b, ae_map_iff (measurable_shiftVec0 b).aemeasurable
    (measurableSet_eq_fun (hc_coord (0 : Fin 2)).measurable measurable_const)]
  exact ae_of_all _ fun _ ↦ by simp

private lemma integral_thm2Kernel_shift (p : ℕ) (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) :
    ∫ z, thm2Kernel p (b₁ + z.1) (b₂ + z.2) ∂(thm2Nu0.prod thm2Nu0) = thm2Kernel p b₁ b₂ := by
  have hc : Continuous fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      thm2Kernel p (b₁ + z.1) (b₂ + z.2) := (continuous_thm2Kernel p).comp
    ((continuous_const.add continuous_fst).prodMk (continuous_const.add continuous_snd))
  have hdiff_int : Integrable (fun uv : ℝ × ℝ ↦ uv.1 - uv.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (int_id_gauss.comp_fst _).sub (int_id_gauss.comp_snd _)
  rw [thm2Nu0_eq_map, Measure.map_prod_map _ _ measurable_vec0 measurable_vec0,
    integral_map (measurable_vec0.prodMap measurable_vec0).aemeasurable hc.aestronglyMeasurable]
  refine (integral_congr_ae (ae_of_all _ fun uv : ℝ × ℝ ↦
    thm2Kernel_add_coord1 p b₁ b₂ uv.1 uv.2)).trans ?_
  rw [integral_add (integrable_const _) (hdiff_int.smul_const _), integral_const, probReal_univ,
    one_smul, integral_smul_const, integral_sub (int_id_gauss.comp_fst _)
      (int_id_gauss.comp_snd _), int_prod_fst_gauss, int_prod_snd_gauss, sub_self, zero_smul,
    add_zero]

private lemma thm2Kernel_shifts_coord1_sum (p : ℕ) (w : Fin 3 → ℝ) (k : Fin 3) :
    ∑ l : Fin 3, w l * thm2Kernel p (thm2Shifts k) (thm2Shifts l) 1 = √3 * match k with
      | 0 => -(((p : ℝ) + 2) * w 1) + ((p : ℝ) + 1) * w 2
      | 1 => ((p : ℝ) + 2) * w 0 - (p : ℝ) * w 2
      | 2 => -(((p : ℝ) + 1) * w 0) + (p : ℝ) * w 1 := by
  have hs2 : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hs4 : Real.sin (4 * Real.pi / 3) = -(√3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  rw [Fin.sum_univ_three]; fin_cases k <;> dsimp [thm2Kernel, thm2Shifts]
  · rw [show 2 * Real.pi * (0 - 0) / 3 = 0 by ring, Real.sin_zero,
      show 2 * Real.pi * (0 - 1) / 3 = -(2 * Real.pi / 3) by ring, Real.sin_neg, hs2,
      show 2 * Real.pi * (0 - 2) / 3 = -(4 * Real.pi / 3) by ring, Real.sin_neg, hs4]; ring
  · rw [show 2 * Real.pi * (1 - 0) / 3 = 2 * Real.pi / 3 by ring, hs2,
      show 2 * Real.pi * (1 - 1) / 3 = 0 by ring, Real.sin_zero,
      show 2 * Real.pi * (1 - 2) / 3 = -(2 * Real.pi / 3) by ring, Real.sin_neg, hs2]; ring
  · rw [show 2 * Real.pi * (2 - 0) / 3 = 4 * Real.pi / 3 by ring, hs4,
      show 2 * Real.pi * (2 - 1) / 3 = 2 * Real.pi / 3 by ring, hs2,
      show 2 * Real.pi * (2 - 2) / 3 = 0 by ring, Real.sin_zero]; ring

private lemma thm2_sum_shifts_m1 (m : ℕ) (k : Fin 3) :
    ∑ l : Fin 3, (thm2Nk m l : ℝ) * thm2Kernel (m + 1) (thm2Shifts k) (thm2Shifts l) 1 = 0 := by
  rw [thm2Kernel_shifts_coord1_sum]; fin_cases k <;> dsimp [thm2Nk] <;> push_cast <;> ring

private lemma map_threeGroup_centered_sq_gaussian (nk : Fin 3 → ℕ) (hnk : ∀ k, 0 < nk k) :
    (Measure.pi fun k : Fin 3 ↦ Measure.pi fun _ : Fin (nk k) ↦ gaussianReal 0 1).map
      (fun g : (k : Fin 3) → Fin (nk k) → ℝ ↦ ∑ k : Fin 3, (nk k : ℝ) *
        ((nk k : ℝ)⁻¹ * ∑ i : Fin (nk k), g k i -
          ((∑ r : Fin 3, nk r : ℕ) : ℝ)⁻¹ * ∑ l : Fin 3, ∑ j : Fin (nk l), g l j) ^ 2) =
      TauCeti.Probability.chiSquaredMeasure 2 := by
  let _ : ∀ k, NeZero (nk k) := fun k ↦ ⟨(hnk k).ne'⟩
  have hnk_pos k : (0 : ℝ) < (nk k : ℝ) := Nat.cast_pos.mpr (hnk k)
  let stdGrp (k : Fin 3) (x : Fin (nk k) → ℝ) : ℝ := (√(nk k : ℝ))⁻¹ * ∑ i, x i
  have hm_std : Measurable (fun g : (k : Fin 3) → Fin (nk k) → ℝ ↦ fun k ↦ stdGrp k (g k)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_const.mul
      (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp (measurable_pi_apply k))
  have hstd_law : (Measure.pi fun k : Fin 3 ↦ Measure.pi fun _ : Fin (nk k) ↦ gaussianReal 0 1).map
      (fun g k ↦ stdGrp k (g k)) = Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1 := by
    rw [Measure.pi_map_pi (f := stdGrp) fun k ↦ (measurable_const.mul
      (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)).aemeasurable]
    exact congrArg Measure.pi (funext fun k ↦ map_stdSum_pi_stdGaussian (nk k) (hnk k))
  let N : ℝ := ((∑ r : Fin 3, nk r : ℕ) : ℝ)
  have hN_eq : N = (nk 0 : ℝ) + (nk 1 : ℝ) + (nk 2 : ℝ) := by
    dsimp [N]; rw [Fin.sum_univ_three]; push_cast; rfl
  have hN_pos : 0 < N := by rw [hN_eq]; linarith [hnk_pos 0, hnk_pos 1, hnk_pos 2]
  let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun k ↦ √((nk k : ℝ) / N)
  have hu_norm : ‖u‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg u) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs, show ∀ k, u k ^ 2 = (nk k : ℝ) / N from fun k ↦
      Real.sq_sqrt (by positivity), ← Finset.sum_div, Fin.sum_univ_three, ← hN_eq,
      div_self hN_pos.ne']
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := (ℝ ∙ u)ᗮ
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hrank : Module.finrank ℝ U = 2 := Submodule.finrank_orthogonal_span_singleton hu_ne
  have hquad (g : (k : Fin 3) → Fin (nk k) → ℝ) :
      (∑ k : Fin 3, (nk k : ℝ) * ((nk k : ℝ)⁻¹ * ∑ i : Fin (nk k), g k i -
          N⁻¹ * ∑ l : Fin 3, ∑ j : Fin (nk l), g l j) ^ 2) =
        ‖U.starProjection (WithLp.toLp 2 fun k ↦ stdGrp k (g k))‖ ^ 2 := by
    set X : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun k ↦ stdGrp k (g k)
    have hproj : ‖(ℝ ∙ u).starProjection X‖ ^ 2 = ⟪u, X⟫ ^ 2 := by
      rw [Submodule.starProjection_unit_singleton ℝ hu_norm X, norm_smul, hu_norm, mul_one,
        Real.norm_eq_abs, sq_abs]
    have hX_sq : ‖X‖ ^ 2 = ∑ k : Fin 3, stdGrp k (g k) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [X, Real.norm_eq_abs, sq_abs]
    have hdot : ⟪u, X⟫ = (√N)⁻¹ * ∑ l : Fin 3, ∑ j : Fin (nk l), g l j := by
      rw [PiLp.inner_apply]; simp_rw [RCLike.inner_apply, conj_trivial, show ∀ k : Fin 3,
        X k * u k = (√N)⁻¹ * ∑ i : Fin (nk k), g k i from fun k ↦ by
          dsimp [X, u, stdGrp]; rw [Real.sqrt_div (hnk_pos k).le]
          field_simp [(Real.sqrt_pos.mpr (hnk_pos k)).ne', (Real.sqrt_pos.mpr hN_pos).ne']]
      rw [← Finset.mul_sum]
    let t := N⁻¹ * ∑ l : Fin 3, ∑ j : Fin (nk l), g l j
    have hterm k : (nk k : ℝ) * ((nk k : ℝ)⁻¹ * ∑ i : Fin (nk k), g k i - t) ^ 2 =
        stdGrp k (g k) ^ 2 - 2 * t * (∑ i : Fin (nk k), g k i) + (nk k : ℝ) * t ^ 2 := by
      dsimp [stdGrp]; rw [mul_pow, inv_pow, Real.sq_sqrt (hnk_pos k).le]
      field_simp [(hnk_pos k).ne']; ring
    have hlhs : ∑ k : Fin 3, (nk k : ℝ) * ((nk k : ℝ)⁻¹ * ∑ i : Fin (nk k), g k i -
          N⁻¹ * ∑ l : Fin 3, ∑ j : Fin (nk l), g l j) ^ 2 =
        (∑ k : Fin 3, stdGrp k (g k) ^ 2) - N * t ^ 2 := by
      simp_rw [show N⁻¹ * ∑ l : Fin 3, ∑ j : Fin (nk l), g l j = t from rfl, hterm,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        show ∑ k : Fin 3, (nk k : ℝ) = N by dsimp [N]; push_cast; rfl,
        show ∑ k : Fin 3, ∑ i : Fin (nk k), g k i = N * t by dsimp [t]; field_simp [hN_pos.ne']]
      ring
    have hdot_sq : ⟪u, X⟫ ^ 2 = N * t ^ 2 := by
      rw [hdot, mul_pow, inv_pow, Real.sq_sqrt hN_pos.le]; dsimp [t]; field_simp [hN_pos.ne']
    linarith [Submodule.norm_sq_eq_add_norm_sq_starProjection X (ℝ ∙ u),
      hproj, hX_sq, hdot_sq, hlhs]
  have hm_proj : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖U.starProjection x‖ ^ 2) :=
    (U.starProjection.continuous.norm.pow 2).measurable
  have hcomp : (fun g : (k : Fin 3) → Fin (nk k) → ℝ ↦ ∑ k : Fin 3, (nk k : ℝ) *
      ((nk k : ℝ)⁻¹ * ∑ i : Fin (nk k), g k i -
        ((∑ r : Fin 3, nk r : ℕ) : ℝ)⁻¹ * ∑ l : Fin 3, ∑ j : Fin (nk l), g l j) ^ 2) =
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖U.starProjection x‖ ^ 2) ∘
        (WithLp.toLp 2 ∘ fun g k ↦ stdGrp k (g k)) := funext hquad
  rw [hcomp, ← Measure.map_map hm_proj ((hm_toLp 3).comp hm_std),
    ← Measure.map_map (hm_toLp 3) hm_std, hstd_law, map_pi_eq_stdGaussian,
    U.map_norm_sq_starProjection_stdGaussian, hrank]; norm_num

private lemma thm2_law_of_vanish_coord1 (m p : ℕ) (b : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (h0 : ∀ k : Fin 3, ∑ l : Fin 3, (thm2Nk m l : ℝ) * thm2Kernel p (b k) (b l) 1 = 0) :
    let δ : ℝ := ∑ k : Fin 3, (thm2Nk m k : ℝ) * (((∑ r : Fin 3, thm2Nk m r : ℕ) : ℝ)⁻¹ *
      ∑ l : Fin 3, (thm2Nk m l : ℝ) * ((b k 0 - b l 0) / ((p : ℝ) + 1) ^ 2)) ^ 2
    (multiSampleMeasure (thm2Nk m) (fun k ↦ shiftedMeasure thm2Nu0 (b k))).map
        (multiSampleStat (thm2Nk m) (thm2Kernel p)) =
      (TauCeti.Probability.chiSquaredMeasure 2).map (· + δ) := by
  intro δ; have hnk_pos k : 0 < thm2Nk m k := by fin_cases k <;> dsimp [thm2Nk] <;> omega
  have hN_eq : ((∑ r : Fin 3, thm2Nk m r : ℕ) : ℝ) = 3 * ((m : ℝ) + 2) := by
    rw [Fin.sum_univ_three]; dsimp [thm2Nk]; push_cast; ring
  let P₁ := Measure.pi fun k : Fin 3 ↦ Measure.pi fun _ : Fin (thm2Nk m k) ↦ gaussianReal 0 1
  let S₁ (g : (k : Fin 3) → Fin (thm2Nk m k) → ℝ) : ℝ := ∑ k : Fin 3, (thm2Nk m k : ℝ) *
    ((thm2Nk m k : ℝ)⁻¹ * ∑ i : Fin (thm2Nk m k), g k i -
      ((∑ r : Fin 3, thm2Nk m r : ℕ) : ℝ)⁻¹ * ∑ l : Fin 3, ∑ j : Fin (thm2Nk m l), g l j) ^ 2
  let lift (g : (k : Fin 3) → Fin (thm2Nk m k) → ℝ) : MultiSampleSpace 2 3 (thm2Nk m) :=
    fun k i ↦ b k + WithLp.toLp 2 ![0, g k i]
  have hm_lift : Measurable lift := measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun i ↦
    (measurable_shiftVec0 (b k)).comp ((measurable_pi_apply i).comp (measurable_pi_apply k))
  have hmap_lift :
      P₁.map lift = multiSampleMeasure (thm2Nk m) (fun k ↦ shiftedMeasure thm2Nu0 (b k)) := by
    rw [multiSampleMeasure_def, show lift = fun g k i ↦ (fun t : ℝ ↦ b k + WithLp.toLp 2 ![0, t])
        (g k i) from rfl, Measure.pi_map_pi (f := fun k (s : Fin (thm2Nk m k) → ℝ) i ↦
        (fun t : ℝ ↦ b k + WithLp.toLp 2 ![0, t]) (s i)) fun k ↦ (measurable_pi_iff.mpr fun i ↦
          (measurable_shiftVec0 (b k)).comp (measurable_pi_apply i)).aemeasurable]
    refine congrArg Measure.pi (funext fun k ↦ ?_)
    rw [Measure.pi_map_pi (f := fun _ (t : ℝ) ↦ b k + WithLp.toLp 2 ![0, t])
      fun _ ↦ (measurable_shiftVec0 (b k)).aemeasurable]
    exact congrArg Measure.pi (funext fun _ ↦ (shifted_thm2Nu0_eq_map (b k)).symm)
  have hstat_eq : multiSampleStat (thm2Nk m) (thm2Kernel p) ∘ lift = fun g ↦ S₁ g + δ := by
    ext g; simp only [Function.comp_apply, multiSampleStat_def, S₁, δ]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnk_ne : (thm2Nk m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hnk_pos k).ne'
    have hN_ne : ((∑ r : Fin 3, thm2Nk m r : ℕ) : ℝ) ≠ 0 := by rw [hN_eq]; positivity
    have hvec : groupMeanRankVec (thm2Nk m) (thm2Kernel p) (lift g) k = WithLp.toLp 2
        ![((∑ r : Fin 3, thm2Nk m r : ℕ) : ℝ)⁻¹ *
            ∑ l : Fin 3, (thm2Nk m l : ℝ) * ((b k 0 - b l 0) / ((p : ℝ) + 1) ^ 2),
          (thm2Nk m k : ℝ)⁻¹ * ∑ i : Fin (thm2Nk m k), g k i -
            ((∑ r : Fin 3, thm2Nk m r : ℕ) : ℝ)⁻¹ *
              ∑ l : Fin 3, ∑ j : Fin (thm2Nk m l), g l j] := by
      ext r; rw [groupMeanRankVec_coord]; fin_cases r <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      · simp_rw [show ∀ i l j, thm2Kernel p (lift g k i) (lift g l j) 0 =
            (b k 0 - b l 0) / ((p : ℝ) + 1) ^ 2 from fun i l j ↦ by
          rw [show lift g k i = b k + WithLp.toLp 2 ![0, g k i] from rfl,
            show lift g l j = b l + WithLp.toLp 2 ![0, g l j] from rfl, thm2Kernel_add_coord1]
          simp [thm2Kernel, basisVec], Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; field_simp [hnk_ne]
      · simp_rw [show ∀ i l j, thm2Kernel p (lift g k i) (lift g l j) 1 =
            (g k i - g l j) + thm2Kernel p (b k) (b l) 1 from fun i l j ↦ by
          rw [show lift g k i = b k + WithLp.toLp 2 ![0, g k i] from rfl,
            show lift g l j = b l + WithLp.toLp 2 ![0, g l j] from rfl, thm2Kernel_add_coord1]
          simp [basisVec]; ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum,
          h0 k, mul_zero, add_zero]; push_cast; field_simp [hnk_ne, hN_ne]
    rw [hvec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; ring
  rw [← hmap_lift, Measure.map_map (measurable_multiSampleStat_of_continuous (thm2Nk m)
    (continuous_thm2Kernel p)) hm_lift, hstat_eq, show (fun g ↦ S₁ g + δ) = (· + δ) ∘ S₁ from rfl,
    ← Measure.map_map (by fun_prop) (by dsimp [S₁]; fun_prop),
    map_threeGroup_centered_sq_gaussian (thm2Nk m) hnk_pos]

private lemma thm2_power_subseq_failure {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    let ν : Fin 3 → Measure (EuclideanSpace ℝ (Fin 2)) :=
      fun k ↦ shiftedMeasure thm2Nu0 (thm2Shifts k)
    let cα : ℝ := -2 * Real.log α
    (∀ m p : ℕ, (multiSampleMeasure (thm2Nk m) (fun _ ↦ thm2Nu0)).real
        {Y | cα < multiSampleStat (thm2Nk m) (thm2Kernel p) Y} = α) ∧
    Tendsto (fun m : ℕ ↦ (multiSampleMeasure (thm2Nk m) ν).real
        {Y | cα < multiSampleStat (thm2Nk m) (thm2Kernel (m + 1)) Y}) atTop (𝓝 α) ∧
    ¬ Tendsto (fun m : ℕ ↦ ⨆ p : ℕ, |(multiSampleMeasure (thm2Nk m) ν).real
        {Y | cα < multiSampleStat (thm2Nk m) (thm2Kernel p) Y} - 1|) atTop (𝓝 0) := by
  intro ν cα; have hcα_pos : 0 < cα := by dsimp [cα]; linarith [Real.log_neg hα.1 hα.2]
  have hchi2_tail (x : ℝ) (hx : 0 ≤ x) :
      (TauCeti.Probability.chiSquaredMeasure 2).real (Ioi x) = Real.exp (-(x / 2)) := by
    rw [TauCeti.Probability.chiSquaredMeasure_two]
    let _ : IsProbabilityMeasure (expMeasure (1 / 2)) :=
      isProbabilityMeasure_expMeasure (by norm_num)
    have hcdf := cdf_expMeasure_eq (r := 1 / 2) (by norm_num) x
    rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim] at hcdf
    rw [show (Ioi x : Set ℝ) = (Iic x)ᶜ from compl_Iic.symm, measureReal_compl measurableSet_Iic,
      probReal_univ, ← cdf_eq_real (expMeasure (1 / 2)) x, hcdf]; ring_nf
  have hm_stat m p : Measurable (multiSampleStat (thm2Nk m) (thm2Kernel p)) :=
    measurable_multiSampleStat_of_continuous (thm2Nk m) (continuous_thm2Kernel p)
  have hnull_size m p : (multiSampleMeasure (thm2Nk m) (fun _ ↦ thm2Nu0)).real
      {Y | cα < multiSampleStat (thm2Nk m) (thm2Kernel p) Y} = α := by
    have hlaw := thm2_law_of_vanish_coord1 m p 0 (fun _ ↦ by simp [thm2Kernel])
    simp only [Pi.zero_apply, show (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 from rfl, sub_self,
      zero_div, mul_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, Measure.map_id'] at hlaw
    rw [show (fun _ : Fin 3 ↦ thm2Nu0) = fun _ ↦ shiftedMeasure thm2Nu0 0 from
        funext fun _ ↦ (shiftedMeasure_zero_eq _).symm,
      real_preimage_Ioi _ (hm_stat m p), hlaw, hchi2_tail cα hcα_pos.le]
    dsimp [cα]; rw [show -(-2 * Real.log α / 2) = Real.log α by ring, Real.exp_log hα.1]
  let δ m : ℝ := ∑ k : Fin 3, (thm2Nk m k : ℝ) * (((∑ r : Fin 3, thm2Nk m r : ℕ) : ℝ)⁻¹ *
    ∑ l : Fin 3, (thm2Nk m l : ℝ) *
      ((thm2Shifts k 0 - thm2Shifts l 0) / (((m + 1 : ℕ) : ℝ) + 1) ^ 2)) ^ 2
  have hδ_le m : δ m ≤ 24 / ((m : ℝ) + 2) ^ 3 := by
    dsimp only [δ]; simp_rw [Fin.sum_univ_three]; dsimp [thm2Nk, thm2Shifts]; push_cast
    rw [← sub_nonneg, show 24 / ((m : ℝ) + 2) ^ 3 - _ =
      (198 * (m : ℝ) ^ 3 + 1188 * (m : ℝ) ^ 2 + 2388 * (m : ℝ) + 1608) /
        (9 * ((m : ℝ) + 2) ^ 6) by field_simp; ring]; positivity
  have hδ_tend : Tendsto δ atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun m ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hδ_le <| by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).const_mul (24 : ℝ)
  let rej m p := {Y | cα < multiSampleStat (thm2Nk m) (thm2Kernel p) Y}
  have halt_tend :
      Tendsto (fun m : ℕ ↦ (multiSampleMeasure (thm2Nk m) ν).real (rej m (m + 1))) atTop (𝓝 α) := by
    have hev : ∀ᶠ m in atTop,
        α * Real.exp (δ m / 2) = (multiSampleMeasure (thm2Nk m) ν).real (rej m (m + 1)) := by
      filter_upwards [(tendsto_order.mp hδ_tend).2 cα hcα_pos] with m hm
      have hprob : (multiSampleMeasure (thm2Nk m) ν).real (rej m (m + 1)) =
          (TauCeti.Probability.chiSquaredMeasure 2).real (Ioi (cα - δ m)) := by
        have hlaw := thm2_law_of_vanish_coord1 m (m + 1) thm2Shifts (thm2_sum_shifts_m1 m)
        rw [real_preimage_Ioi _ (hm_stat m (m + 1)),
          show ν = fun k ↦ shiftedMeasure thm2Nu0 (thm2Shifts k) from rfl, hlaw,
          Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ioi, ← Measure.real]
        congr 2; ext x; simp only [mem_preimage, mem_Ioi]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [hprob, hchi2_tail (cα - δ m) (by linarith)]
      dsimp [cα]; rw [show -((-2 * Real.log α - δ m) / 2) = Real.log α + δ m / 2 by ring,
        Real.exp_add, Real.exp_log hα.1]
    have hmul : Tendsto (fun m : ℕ ↦ α * Real.exp (δ m / 2)) atTop (𝓝 (α * Real.exp (0 / 2))) :=
      tendsto_const_nhds.mul ((Real.continuous_exp.tendsto _).comp (hδ_tend.div_const 2))
    rw [zero_div, Real.exp_zero, mul_one] at hmul; exact hmul.congr' hev
  refine ⟨hnull_size, halt_tend, fun htend ↦ ?_⟩
  have h0 : Tendsto (fun m : ℕ ↦ |(multiSampleMeasure (thm2Nk m) ν).real (rej m (m + 1)) - 1|)
      atTop (𝓝 0) := squeeze_zero (fun _ ↦ abs_nonneg _)
    (fun m ↦ le_ciSup (bddAbove_abs_measureReal_sub_one (multiSampleMeasure (thm2Nk m) ν)
      (rej m)) (m + 1)) htend
  exact (ne_of_lt hα.2) (sub_eq_zero.mp (abs_eq_zero.mp
    (tendsto_nhds_unique (halt_tend.sub_const 1).abs h0)))

/-- Counterexample to uniform-over-`p` asymptotic consistency in `\label{thm:2}`(b) caused by
unbounded pairwise kernel expectations `pairKernelMean`: on `EuclideanSpace ℝ (Fin 2)` with `K = 3`,
`nk m = ![m + 1, m + 2, m + 3]`, fixed non-null shifts `a = ![(0, 0), (1, √3), (2, 0)]`, pairwise
non-degeneracy holds for all `b₁ ≠ b₂`, `degenerateKernel = 0` a.e., `condKernelRight` is
`p`-independent a.e., and the asymptotic signal satisfies `∑ k, ‖∑ l, (1/3) • μ_{p,k,l}‖² ≥ 4 / 3`
uniformly in `p`, yet at `p = m + 1` coordinate `1` of `E[groupMeanRankVec]` vanishes identically
for all `k ∈ Fin 3`, so the level-`α` rejection probability converges to `α < 1` along `p = m + 1`
instead of `1`. -/
theorem exists_counterexample_thm2_unbounded_pair_mean :
    let nk (m : ℕ) : Fin 3 → ℕ := ![m + 1, m + 2, m + 3]
    let ν₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ((Measure.dirac (0 : ℝ)).prod (gaussianReal 0 1)).map
        (fun q : ℝ × ℝ ↦ WithLp.toLp 2 ![q.1, q.2])
    let a : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, √3], WithLp.toLp 2 ![2, 0]]
    let ν : Fin 3 → Measure (EuclideanSpace ℝ (Fin 2)) := fun k ↦ shiftedMeasure ν₀ (a k)
    let h (p : ℕ) (x y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![(x 0 - y 0) / ((p : ℝ) + 1) ^ 2,
        (x 1 - y 1) + 2 * ((p : ℝ) + 1) * Real.sin (2 * Real.pi * (x 0 - y 0) / 3)]
    (∀ k : Fin 3, Tendsto (fun m : ℕ ↦
      (nk m k : ℝ) / ((∑ r : Fin 3, nk m r : ℕ) : ℝ)) atTop (𝓝 (1 / 3))) ∧
    (∀ p : ℕ, IsAntisymmetricKernel (h p)) ∧ ¬ NullLocationHyp ν₀ a ∧
    (∀ (p : ℕ) (b₁ b₂ : EuclideanSpace ℝ (Fin 2)), b₁ ≠ b₂ →
      ∫ z, h p (b₁ + z.1) (b₂ + z.2) ∂(ν₀.prod ν₀) ≠ 0) ∧
    (∀ (p : ℕ) (k l : Fin 3),
      ∀ᵐ z ∂((ν k).prod (ν l)), degenerateKernel ν (h p) k l z.1 z.2 = 0) ∧
    (∀ (p : ℕ) (k l : Fin 3),
      ∀ᵐ z ∂(ν l), condKernelRight ν (h p) k l z = WithLp.toLp 2 ![0, -(z 1 - a l 1)]) ∧
    (∀ p : ℕ, 4 / 3 ≤ ∑ k : Fin 3, ‖∑ l : Fin 3, (1 / 3 : ℝ) • pairKernelMean ν (h p) k l‖ ^ 2) ∧
    (∀ (m : ℕ) (k : Fin 3),
      (∫ Y, groupMeanRankVec (nk m) (h (m + 1)) Y k ∂multiSampleMeasure (nk m) ν) 1 = 0) ∧
    (∀ α ∈ Ioo (0 : ℝ) 1,
      let cα : ℝ := -2 * Real.log α
      (∀ m p : ℕ, (multiSampleMeasure (nk m) (fun _ ↦ ν₀)).real
        {Y | cα < multiSampleStat (nk m) (h p) Y} = α) ∧
      Tendsto (fun m : ℕ ↦ (multiSampleMeasure (nk m) ν).real
        {Y | cα < multiSampleStat (nk m) (h (m + 1)) Y}) atTop (𝓝 α) ∧
      ¬ Tendsto (fun m : ℕ ↦ ⨆ p : ℕ, |(multiSampleMeasure (nk m) ν).real
        {Y | cα < multiSampleStat (nk m) (h p) Y} - 1|) atTop (𝓝 0)) := by
  intro nk ν₀ a ν h; let E2 := EuclideanSpace ℝ (Fin 2)
  let _ : IsProbabilityMeasure ν₀ := instIsProbThm2Nu0
  have hh_eq : h = thm2Kernel := rfl; have ha_eq : a = thm2Shifts := rfl
  have hnk_lim k :
      Tendsto (fun m : ℕ ↦ (nk m k : ℝ) / ((∑ r : Fin 3, nk m r : ℕ) : ℝ)) atTop (𝓝 (1 / 3)) := by
    simp_rw [show ∀ m, ((∑ r : Fin 3, nk m r : ℕ) : ℝ) = 3 * ((m : ℝ) + 2) by
      intro m; rw [Fin.sum_univ_three]; dsimp [nk]; push_cast; ring]
    have hinv0 : Tendsto (fun m : ℕ ↦ (3 * ((m : ℝ) + 2))⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
    fin_cases k <;> dsimp [nk]
    · rw [show (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / (3 * ((m : ℝ) + 2))) =
          fun m : ℕ ↦ (1 / 3 : ℝ) - (3 * ((m : ℝ) + 2))⁻¹ by ext m; push_cast; field_simp; ring]
      simpa using tendsto_const_nhds.sub hinv0
    · rw [show (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) / (3 * ((m : ℝ) + 2))) = fun _ : ℕ ↦ (1 / 3 : ℝ)
          by ext m; push_cast; field_simp]; exact tendsto_const_nhds
    · rw [show (fun m : ℕ ↦ ((m + 3 : ℕ) : ℝ) / (3 * ((m : ℝ) + 2))) =
          fun m : ℕ ↦ (1 / 3 : ℝ) + (3 * ((m : ℝ) + 2))⁻¹ by ext m; push_cast; field_simp; ring]
      simpa using tendsto_const_nhds.add hinv0
  have hanti p : IsAntisymmetricKernel (h p) := by
    rw [isAntisymmetricKernel_def]; intro x y; ext i; fin_cases i; · dsimp [h]; ring
    · dsimp [h]; rw [show 2 * Real.pi * (y 0 - x 0) / 3 =
        -(2 * Real.pi * (x 0 - y 0) / 3) by ring, Real.sin_neg]; ring
  have hnot_null : ¬ NullLocationHyp ν₀ a := by
    rw [nullLocationHyp_def]; intro hall
    have h01 := congrArg (fun v : E2 ↦ v 0) (hall 0 1); simp [a] at h01
  have hnondeg p b₁ b₂ (hne : b₁ ≠ b₂) :
      ∫ z, h p (b₁ + z.1) (b₂ + z.2) ∂(ν₀.prod ν₀) ≠ 0 := fun h0 ↦ by
    change ∫ z, thm2Kernel p (b₁ + z.1) (b₂ + z.2) ∂(thm2Nu0.prod thm2Nu0) = 0 at h0
    rw [integral_thm2Kernel_shift p b₁ b₂] at h0
    have hc0 := congrArg (fun v : E2 ↦ v 0) h0; have hc1 := congrArg (fun v : E2 ↦ v 1) h0
    dsimp [thm2Kernel] at hc0 hc1
    have hb0 : b₁ 0 = b₂ 0 :=
      sub_eq_zero.mp ((div_eq_zero_iff.mp hc0).resolve_right (by positivity))
    rw [hb0, sub_self, mul_zero, zero_div, Real.sin_zero, mul_zero, add_zero] at hc1
    exact hne (by ext i; fin_cases i <;> [exact hb0; exact sub_eq_zero.mp hc1])
  have hh_int p k l : Integrable (fun z : E2 × E2 ↦ h p z.1 z.2) ((ν k).prod (ν l)) := by
    change Integrable (fun z ↦ thm2Kernel p z.1 z.2)
      ((shiftedMeasure thm2Nu0 (a k)).prod (shiftedMeasure thm2Nu0 (a l)))
    rw [shifted_thm2Nu0_eq_map (a k), shifted_thm2Nu0_eq_map (a l),
      Measure.map_prod_map _ _ (measurable_shiftVec0 (a k)) (measurable_shiftVec0 (a l)),
      integrable_map_measure (continuous_thm2Kernel p).aestronglyMeasurable
        ((measurable_shiftVec0 (a k)).prodMap (measurable_shiftVec0 (a l))).aemeasurable,
      show ((fun z ↦ thm2Kernel p z.1 z.2) ∘
          Prod.map (fun t ↦ a k + WithLp.toLp 2 ![0, t]) (fun t ↦ a l + WithLp.toLp 2 ![0, t])) =
        fun z : ℝ × ℝ ↦ thm2Kernel p (a k) (a l) + (z.1 - z.2) • basisVec 1 from funext fun z ↦
          thm2Kernel_add_coord1 p (a k) (a l) z.1 z.2]
    exact (integrable_const _).add
      (((int_id_gauss.comp_fst _).sub (int_id_gauss.comp_snd _)).smul_const _)
  have hpkm_eq p k l : pairKernelMean ν (h p) k l = h p (a k) (a l) := by
    have hm_sh b : Measurable (fun x : E2 ↦ x + b) :=
      (continuous_id.add continuous_const).measurable
    rw [pairKernelMean_def]; change ∫ z, thm2Kernel p z.1 z.2 ∂((shiftedMeasure thm2Nu0 (a k)).prod
      (shiftedMeasure thm2Nu0 (a l))) = thm2Kernel p (a k) (a l)
    rw [shiftedMeasure_def, shiftedMeasure_def, Measure.map_prod_map _ _ (hm_sh _) (hm_sh _),
      integral_map ((hm_sh _).prodMap (hm_sh _)).aemeasurable
        (continuous_thm2Kernel p).aestronglyMeasurable]
    exact (integral_congr_ae (ae_of_all _ fun z ↦ by simp [add_comm])).trans
      (integral_thm2Kernel_shift p (a k) (a l))
  have hcond_left p k l x (hx0 : x 0 = a k 0) :
      condKernelLeft ν (h p) k l x = WithLp.toLp 2 ![0, x 1 - a k 1] := by
    rw [condKernelLeft_def]
    change ∫ y, centeredKernel ν (h p) k l x y ∂shiftedMeasure thm2Nu0 (a l) = _
    have hcont : Continuous fun y : E2 ↦ centeredKernel ν (h p) k l x y := by
      simp_rw [centeredKernel_def]
      exact ((continuous_thm2Kernel p).comp (continuous_const.prodMk continuous_id)).sub
        continuous_const
    rw [shifted_thm2Nu0_eq_map (a l),
      integral_map (measurable_shiftVec0 (a l)).aemeasurable hcont.aestronglyMeasurable]
    refine (integral_congr_ae (ae_of_all _ fun t : ℝ ↦
      show centeredKernel ν (h p) k l x (a l + WithLp.toLp 2 ![0, t]) =
          (x 1 - a k 1 - t) • basisVec 1 by
        ext i; simp only [centeredKernel_def, hpkm_eq p k l]
        fin_cases i <;> simp [h, basisVec, hx0]; ring)).trans ?_
    rw [integral_smul_const, integral_sub (integrable_const _) int_id_gauss, integral_const,
      probReal_univ, one_smul, show ∫ t : ℝ, t ∂gaussianReal 0 1 = 0 by simp, sub_zero]
    ext i; fin_cases i <;> simp [basisVec]
  refine ⟨hnk_lim, hanti, hnot_null, hnondeg, fun p k l ↦ ?_, fun p k l ↦ ?_, fun p ↦ ?_,
    fun m k ↦ ?_, fun α hα ↦ thm2_power_subseq_failure hα⟩
  · filter_upwards [(Measure.quasiMeasurePreserving_fst.ae (ae_coord0_shifted_thm2Nu0 (a k))).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_coord0_shifted_thm2Nu0 (a l)))] with z ⟨hx0, hy0⟩
    rw [degenerateKernel_def, centeredKernel_def, hpkm_eq p k l, hcond_left p k l z.1 hx0,
      condKernelRight_eq_neg_condKernelLeft ν (hanti p) k l z.2, hcond_left p l k z.2 hy0]
    ext i; fin_cases i <;> simp [h, hx0, hy0]; ring
  · filter_upwards [ae_coord0_shifted_thm2Nu0 (a l)] with z hz0
    rw [condKernelRight_eq_neg_condKernelLeft ν (hanti p) k l z, hcond_left p l k z hz0]
    ext i; fin_cases i <;> simp
  · have hge1 (v : E2) : (v 1) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (v 0)]
    have heval1 k : (∑ l : Fin 3, (1 / 3 : ℝ) • pairKernelMean ν (h p) k l) 1 =
        (1 / 3 : ℝ) * ∑ l : Fin 3, 1 * thm2Kernel p (thm2Shifts k) (thm2Shifts l) 1 := by
      rw [euclid_sum_apply]
      simp_rw [PiLp.smul_apply, smul_eq_mul, hpkm_eq, one_mul, ← Finset.mul_sum]; rw [hh_eq, ha_eq]
    have hlb : ((∑ l : Fin 3, (1 / 3 : ℝ) • pairKernelMean ν (h p) 0 l) 1) ^ 2 +
        ((∑ l : Fin 3, (1 / 3 : ℝ) • pairKernelMean ν (h p) 1 l) 1) ^ 2 +
        ((∑ l : Fin 3, (1 / 3 : ℝ) • pairKernelMean ν (h p) 2 l) 1) ^ 2 = 2 := by
      simp_rw [heval1, thm2Kernel_shifts_coord1_sum]
      have hsq3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num); ring_nf; rw [hsq3]; norm_num
    rw [Fin.sum_univ_three]
    linarith [hge1 (∑ l, (1 / 3 : ℝ) • pairKernelMean ν (h p) 0 l),
      hge1 (∑ l, (1 / 3 : ℝ) • pairKernelMean ν (h p) 1 l),
      hge1 (∑ l, (1 / 3 : ℝ) • pairKernelMean ν (h p) 2 l)]
  · have hnk_pos r : 0 < nk m r := by fin_cases r <;> dsimp [nk] <;> omega
    rw [integral_groupMeanRankVec hnk_pos (hh_int (m + 1)) (hanti (m + 1)) k]
    simp_rw [← pairKernelMean_def, hpkm_eq]; rw [PiLp.smul_apply, smul_eq_mul, euclid_sum_apply]
    simp_rw [PiLp.smul_apply, smul_eq_mul]; rw [hh_eq, ha_eq]
    exact mul_eq_zero_of_right _ (thm2_sum_shifts_m1 m k)

end Thm2UnboundedPairMean

end Papers.arxiv_2403_16328
