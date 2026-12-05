module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Itoh, "Narayana numbers in
   "explicit sufficient invariants for an interacting particle system ( by Itoh, Mallows, and
   Shepp)"", arXiv:2412.14777 (v1), https://arxiv.org/abs/2412.14777v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.StochasticCalculus.ItoProcess
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import PaperLib.Probability.StochasticDifferentialEquation.GlobalLipschitzPicard
import Papers.arxiv_2412_14777.SDEHittingHelpers

/-!
# Wright–Fisher Half Diffusion Witness
-/

public section

namespace Papers.arxiv_2412_14777

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

noncomputable section

/-! ### Section 1: Clamped Wright–Fisher diffusion coefficient -/

private def clampIcc (ε y : ℝ) : ℝ :=
  min (1 - ε) (max ε y)

private def wfSigma (ε y : ℝ) : ℝ :=
  Real.sqrt (clampIcc ε y * (1 - clampIcc ε y))

private lemma wfSigma_nonneg (ε y : ℝ) : 0 ≤ wfSigma ε y :=
  Real.sqrt_nonneg _

private lemma clampIcc_mem_Icc {ε : ℝ} (hε1 : ε < 1 / 2) (y : ℝ) :
    clampIcc ε y ∈ Set.Icc ε (1 - ε) :=
  ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩

private lemma clampIcc_eq_self_of_mem_Icc {ε y : ℝ} (hy : y ∈ Set.Icc ε (1 - ε)) :
    clampIcc ε y = y := by
  simp only [clampIcc, max_eq_right hy.1, min_eq_right hy.2]

private lemma wfSigma_eq_of_mem_Icc {ε y : ℝ} (hy : y ∈ Set.Icc ε (1 - ε)) :
    wfSigma ε y = Real.sqrt (y * (1 - y)) := by
  rw [wfSigma, clampIcc_eq_self_of_mem_Icc hy]

private lemma abs_clampIcc_sub_le (ε x y : ℝ) :
    |clampIcc ε x - clampIcc ε y| ≤ |x - y| := by
  have hmax : |max ε x - max ε y| ≤ |x - y| := by
    rw [abs_le]
    constructor <;> rcases le_total ε x with hx | hx <;> rcases le_total ε y with hy | hy <;>
      simp only [max_eq_left, max_eq_right, hx, hy] <;>
      linarith [le_abs_self (x - y), neg_le_abs (x - y),
        le_abs_self (y - x), neg_le_abs (y - x)]
  have hmin : |min (1 - ε) (max ε x) - min (1 - ε) (max ε y)| ≤ |max ε x - max ε y| := by
    rw [abs_le]
    constructor <;> rcases le_total (1 - ε) (max ε x) with hx | hx <;>
      rcases le_total (1 - ε) (max ε y) with hy | hy <;>
      simp only [min_eq_left, min_eq_right, hx, hy] <;>
      linarith [le_abs_self (max ε x - max ε y), neg_le_abs (max ε x - max ε y)]
  exact hmin.trans hmax

private lemma wfSigma_ge_sqrt {ε : ℝ} (hε1 : ε < 1 / 2) (y : ℝ) :
    Real.sqrt (ε * (1 - ε)) ≤ wfSigma ε y := by
  have hc := clampIcc_mem_Icc hε1 y
  refine Real.sqrt_le_sqrt ?_
  have hdiff : clampIcc ε y * (1 - clampIcc ε y) - ε * (1 - ε) =
      (clampIcc ε y - ε) * (1 - ε - clampIcc ε y) := by ring
  have hnonneg : 0 ≤ (clampIcc ε y - ε) * (1 - ε - clampIcc ε y) :=
    mul_nonneg (sub_nonneg.mpr hc.1) (sub_nonneg.mpr hc.2)
  linarith

private lemma wfSigma_le_half (ε y : ℝ) : wfSigma ε y ≤ 1 / 2 := by
  have hhalf : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [wfSigma, hhalf]
  refine Real.sqrt_le_sqrt ?_
  nlinarith [sq_nonneg (clampIcc ε y - 1 / 2)]

private lemma abs_wfSigma_sub_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (x y : ℝ) :
    |wfSigma ε x - wfSigma ε y| ≤ (1 / (2 * Real.sqrt (ε * (1 - ε)))) * |x - y| := by
  have hpos_prod : 0 < ε * (1 - ε) := mul_pos hε0 (by linarith)
  have hpos_sqrt : 0 < Real.sqrt (ε * (1 - ε)) := Real.sqrt_pos.mpr hpos_prod
  have hcx := clampIcc_mem_Icc hε1 x
  have hcy := clampIcc_mem_Icc hε1 y
  have ha_nn : 0 ≤ clampIcc ε x * (1 - clampIcc ε x) :=
    mul_nonneg (hε0.le.trans hcx.1) (by linarith [hcx.2])
  have hb_nn : 0 ≤ clampIcc ε y * (1 - clampIcc ε y) :=
    mul_nonneg (hε0.le.trans hcy.1) (by linarith [hcy.2])
  have hsum_ge : 2 * Real.sqrt (ε * (1 - ε)) ≤ wfSigma ε x + wfSigma ε y := by
    linarith [wfSigma_ge_sqrt hε1 x, wfSigma_ge_sqrt hε1 y]
  have hsum_nn : 0 ≤ wfSigma ε x + wfSigma ε y := by linarith
  have hsq_diff : (wfSigma ε x - wfSigma ε y) * (wfSigma ε x + wfSigma ε y) =
      (clampIcc ε x - clampIcc ε y) * (1 - clampIcc ε x - clampIcc ε y) := by
    have h1 : wfSigma ε x ^ 2 = clampIcc ε x * (1 - clampIcc ε x) := Real.sq_sqrt ha_nn
    have h2 : wfSigma ε y ^ 2 = clampIcc ε y * (1 - clampIcc ε y) := Real.sq_sqrt hb_nn
    nlinarith
  have h1c : |1 - clampIcc ε x - clampIcc ε y| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hcx.1, hcx.2, hcy.1, hcy.2, hε0]
  have hmul_le : |wfSigma ε x - wfSigma ε y| * (2 * Real.sqrt (ε * (1 - ε))) ≤ |x - y| := by
    calc |wfSigma ε x - wfSigma ε y| * (2 * Real.sqrt (ε * (1 - ε)))
        ≤ |wfSigma ε x - wfSigma ε y| * (wfSigma ε x + wfSigma ε y) :=
          mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
      _ = |wfSigma ε x - wfSigma ε y| * |wfSigma ε x + wfSigma ε y| := by
          rw [abs_of_nonneg hsum_nn]
      _ = |(wfSigma ε x - wfSigma ε y) * (wfSigma ε x + wfSigma ε y)| := (abs_mul _ _).symm
      _ = |(clampIcc ε x - clampIcc ε y) * (1 - clampIcc ε x - clampIcc ε y)| := by
          rw [hsq_diff]
      _ = |clampIcc ε x - clampIcc ε y| * |1 - clampIcc ε x - clampIcc ε y| := abs_mul _ _
      _ ≤ |clampIcc ε x - clampIcc ε y| * 1 :=
          mul_le_mul_of_nonneg_left h1c (abs_nonneg _)
      _ = |clampIcc ε x - clampIcc ε y| := mul_one _
      _ ≤ |x - y| := abs_clampIcc_sub_le ε x y
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact hmul_le

private lemma continuous_wfSigma (ε : ℝ) : Continuous (wfSigma ε) := by
  have hc : Continuous (clampIcc ε) :=
    continuous_const.min (continuous_const.max continuous_id)
  exact Real.continuous_sqrt.comp (hc.mul (continuous_const.sub hc))

/-! ### Section 2: General Brownian Itô process helpers and SDE approximations -/

private lemma brownianIntegrable_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] :
    BrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ)) := by
  refine ⟨(stronglyAdapted_const ℱ (0 : ℝ)).isStronglyPredictable_of_continuous
    (fun _ ↦ continuous_const), fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  exact memLp_const (0 : ℝ)

private lemma brownianIntegrable_of_stronglyAdapted_cont_bound {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {F : ℝ≥0 → Ω → ℝ} (hsa : StronglyAdapted ℱ F) (hc : ∀ ω, Continuous (fun t ↦ F t ω))
    (C : ℝ) (hC : ∀ t ω, |F t ω| ≤ C) :
    BrownianIntegrable ℱ P F := by
  have hpred := hsa.isStronglyPredictable_of_continuous hc
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  exact MemLp.of_bound (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable C
    (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hC p.1 p.2)

private lemma isBrownianItoProcess_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (c : ℝ) :
    IsBrownianItoProcess hW (fun _ ↦ c) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ c) := by
  refine isBrownianItoProcess_iff.mpr ⟨stronglyMeasurable_const, memLp_const c,
    brownianIntegrable_zero, brownianIntegrable_zero, stronglyAdapted_const ℱ c,
    .of_forall fun _ ↦ continuous_const, fun t ↦ ?_⟩
  filter_upwards [hW.itoIntegral_zero_indist hcW] with ω hω
  have h0 : hW.itoIntegral 0 t ω = 0 := hω t
  simp only [integral_zero, add_zero]
  exact (add_zero c).symm.trans (congrArg (c + ·) h0.symm)

private lemma isBrownianItoProcess_sub_same_init {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {σ₁ σ₂ X₁ X₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsBrownianItoProcess hW X₀ (fun _ _ ↦ 0) σ₁ X₁)
    (h₂ : IsBrownianItoProcess hW X₀ (fun _ _ ↦ 0) σ₂ X₂) :
    IsBrownianItoProcess hW (fun _ ↦ 0) (fun _ _ ↦ 0)
      (fun s ω ↦ σ₁ s ω - σ₂ s ω) (fun t ω ↦ X₁ t ω - X₂ t ω) := by
  have hsub := h₁.sub hcW h₂
  have h0 : X₀ - X₀ = fun _ ↦ 0 := by ext _; simp
  have hb0 : (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) - (fun _ _ ↦ 0) = fun _ _ ↦ 0 := by
    ext _ _; simp
  rw [h0, hb0] at hsub
  exact hsub

private lemma isBrownianItoProcess_stoppedProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {σ X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ (fun _ _ ↦ 0) σ X)
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    IsBrownianItoProcess hW X₀ (fun _ _ ↦ 0)
      (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then σ s ω else 0) (stoppedProcess X τ) := by
  refine isBrownianItoProcess_iff.mpr ⟨hX.stronglyMeasurable_init, hX.memLp_init,
    brownianIntegrable_zero, hX.brownianIntegrable_diffusion.ite_le hτ,
    hX.stronglyAdapted.stoppedProcess hX_cont hτ,
    .of_forall (fun ω ↦ continuous_stoppedProcess (hX_cont ω) τ), fun t ↦ ?_⟩
  have hind := hX.indist_itoProcess hcW
  have hstop := hW.stoppedProcess_itoIntegral_indist hcW hX.brownianIntegrable_diffusion hτ
  filter_upwards [hind, hstop.ae_eq_eval t] with ω hω hst
  have hst_val : stoppedProcess X τ t ω =
      stoppedProcess (hW.itoProcess X₀ (fun _ _ ↦ 0) σ) τ t ω := by
    rcases le_or_gt (t : WithTop ℝ≥0) (τ ω) with ht | ht
    · rw [stoppedProcess_eq_of_le ht, stoppedProcess_eq_of_le ht, hω t]
    · rw [stoppedProcess_eq_of_ge ht.le, stoppedProcess_eq_of_ge ht.le, hω _]
  have hito_stop : stoppedProcess (hW.itoProcess X₀ (fun _ _ ↦ 0) σ) τ t ω =
      X₀ ω + stoppedProcess (hW.itoIntegral σ) τ t ω := by
    rcases le_or_gt (t : WithTop ℝ≥0) (τ ω) with ht | ht
    · rw [stoppedProcess_eq_of_le ht, stoppedProcess_eq_of_le ht,
        hW.itoProcess_apply, integral_zero, add_zero]
    · rw [stoppedProcess_eq_of_ge ht.le, stoppedProcess_eq_of_ge ht.le,
        hW.itoProcess_apply, integral_zero, add_zero]
  rw [hst_val, hito_stop, hst, integral_zero, add_zero]

private lemma martingale_of_isBrownianItoProcess_zero_drift {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} {hW : IsFilteredPreBrownianReal ℱ W P}
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {σ X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ (fun _ _ ↦ 0) σ X) :
    Martingale X ℱ P := by
  refine ⟨hX.stronglyAdapted, fun s t hst ↦ ?_⟩
  have hsub := hX.condExp_sub_ae_eq hcW hst
  have hint_t : Integrable (X t) P := (hX.memLp hcW t).integrable one_le_two
  have hint_s : Integrable (X s) P := (hX.memLp hcW s).integrable one_le_two
  have hzero : (fun (_ : Ω) ↦ ∫ u in Set.Ioc s t, (0 : ℝ) ∂timeMeasure t) = (0 : Ω → ℝ) := by
    ext _; simp
  rw [hzero, condExp_zero] at hsub
  have hce_sub : P[X t - X s | ℱ s] =ᵐ[P] P[X t | ℱ s] - P[X s | ℱ s] :=
    condExp_sub hint_t hint_s (ℱ s)
  have hce_s : P[X s | ℱ s] = X s :=
    condExp_of_stronglyMeasurable (ℱ.le s) (hX.stronglyAdapted s) hint_s
  filter_upwards [hsub, hce_sub] with ω h1 h2
  have hsub_ω : P[X t | ℱ s] ω - X s ω = 0 := by
    have h2' : P[X t - X s | ℱ s] ω = P[X t | ℱ s] ω - P[X s | ℱ s] ω := h2
    rw [hce_s] at h2'
    exact h2'.symm.trans h1
  linarith

private lemma norm_fin1_sub (x y : EuclideanSpace ℝ (Fin 1)) :
    ‖x - y‖ = |x.ofLp 0 - y.ofLp 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma norm_toLp_fin1 (a : ℝ) :
    ‖WithLp.toLp 2 ![a]‖ = |a| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma exists_wf_sde_vec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ Z_vec : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1),
      SolvesItoSDE hW (fun _ _ _ ↦ 0)
        (fun _ _ x ↦ WithLp.toLp 2 ![wfSigma ε (x.ofLp 0)])
        (fun _ _ ↦ 0) (fun _ ↦ WithLp.toLp 2 ![1 / 2]) Z_vec := by
  let b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
  let σ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ x ↦ WithLp.toLp 2 ![wfSigma ε (x.ofLp 0)]
  let A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let Lσ : ℝ := 1 / (2 * Real.sqrt (ε * (1 - ε)))
  have hLσ_nn : 0 ≤ Lσ := by positivity
  have hA_lp : ∀ T : ℝ≥0,
      MemLp (fun ω ↦ sSup ((fun s ↦ ‖A s ω‖) '' Set.Icc 0 T)) 2 P := by
    intro T
    have heq : (fun ω ↦ sSup ((fun s ↦ ‖A s ω‖) '' Set.Icc 0 T)) = fun _ ↦ (0 : ℝ) := by
      ext ω
      have him : ((fun s ↦ ‖A s ω‖) '' Set.Icc 0 T) = {0} := by
        ext r
        simp only [A, norm_zero, Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨0, ⟨le_rfl, zero_le⟩, hr.symm⟩⟩
      rw [him, csSup_singleton]
    rw [heq]
    exact memLp_const 0
  have hb_lip : ∀ (t : ℝ≥0) (ω : Ω) (x y : EuclideanSpace ℝ (Fin 1)),
      ‖b t ω x - b t ω y‖ ≤ 0 * ‖x - y‖ := fun _ _ _ _ ↦ by simp [b]
  have hσ_lip : ∀ (t : ℝ≥0) (ω : Ω) (x y : EuclideanSpace ℝ (Fin 1)),
      ‖σ t ω x - σ t ω y‖ ≤ Lσ * ‖x - y‖ := by
    intro _ _ x y
    rw [norm_fin1_sub, norm_fin1_sub]
    dsimp only [σ, Lσ]
    rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_zero]
    exact abs_wfSigma_sub_le hε0 hε1 (x.ofLp 0) (y.ofLp 0)
  have hb₀_lp : ∀ T : ℝ≥0,
      MemLp (fun p : ℝ≥0 × Ω ↦ ‖b p.1 p.2 0‖) 2 ((timeMeasure T).prod P) := by
    intro T
    have heq : (fun p : ℝ≥0 × Ω ↦ ‖b p.1 p.2 0‖) = fun _ ↦ (0 : ℝ) := by
      ext p; simp [b]
    rw [heq]
    exact memLp_const 0
  have hσ₀_lp : ∀ T : ℝ≥0,
      MemLp (fun p : ℝ≥0 × Ω ↦ ‖σ p.1 p.2 0‖) 2 ((timeMeasure T).prod P) := by
    intro T
    have heq : (fun p : ℝ≥0 × Ω ↦ ‖σ p.1 p.2 0‖) = fun _ ↦ |wfSigma ε 0| := by
      ext p
      dsimp only [σ]
      rw [norm_toLp_fin1]
      rfl
    rw [heq]
    exact memLp_const _
  exact exists_solvesItoSDE_of_lipschitz hW hcW
    stronglyMeasurable_const (memLp_const _) (stronglyAdapted_const _ _)
    (.of_forall fun _ ↦ continuous_const) hA_lp
    (fun _ ↦ (stronglyAdapted_const _ _).isStronglyPredictable_of_continuous
      fun _ ↦ continuous_const)
    (fun _ ↦ (stronglyAdapted_const _ _).isStronglyPredictable_of_continuous
      fun _ ↦ continuous_const)
    le_rfl hLσ_nn hb_lip hσ_lip hb₀_lp hσ₀_lp

private lemma clamped_wf_of_solvesItoSDE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hNull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (ε : ℝ) {Z_vec : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hZ_sol : SolvesItoSDE hW (fun _ _ _ ↦ 0)
      (fun _ _ x ↦ WithLp.toLp 2 ![wfSigma ε (x.ofLp 0)])
      (fun _ _ ↦ 0) (fun _ ↦ WithLp.toLp 2 ![1 / 2]) Z_vec) :
    ∃ Z : ℝ≥0 → Ω → ℝ,
      StronglyAdapted ℱ Z ∧
      (∀ ω, Continuous (fun t ↦ Z t ω)) ∧
      (∀ ω, Z 0 ω = 1 / 2) ∧
      IsBrownianItoProcess hW (fun _ ↦ 1 / 2) (fun _ _ ↦ 0)
        (fun s ω ↦ wfSigma ε (Z s ω)) Z := by
  classical
  obtain ⟨hZ_sa, hZ_cont, _, hZ_bi, _, hZ_ae⟩ := solvesItoSDE_iff.mp hZ_sol
  let Z_raw : ℝ≥0 → Ω → ℝ := fun t ω ↦ (Z_vec t ω).ofLp 0
  have hZ_raw_sa : StronglyAdapted ℱ Z_raw := fun t ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp_stronglyMeasurable (hZ_sa t))
  have hZ_raw_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z_raw t ω) :=
    hZ_cont.mono fun ω hω ↦ (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp hω
  have h_raw_ito_zero :
      hW.itoIntegral (fun s ω' ↦ wfSigma ε (Z_raw s ω')) 0 =ᵐ[P] 0 :=
    hW.itoIntegral_zero_ae_eq hcW ((brownianIntegrableVec_iff.mp hZ_bi) 0)
  have hZ_raw_ae : ∀ t : ℝ≥0,
      Z_raw t =ᵐ[P] fun ω ↦ 1 / 2 + hW.itoIntegral (fun s ω' ↦ wfSigma ε (Z_raw s ω')) t ω := by
    intro t
    filter_upwards [hZ_ae] with ω hω
    have hωt : Z_raw t ω =
        (((WithLp.toLp 2 ![1 / 2] + ∫ (s : ℝ) in 0..(t : ℝ), (0 : EuclideanSpace ℝ (Fin 1))) +
          ((0 : EuclideanSpace ℝ (Fin 1)) - 0)) +
          itoIntegralVec hW (fun s ω' ↦ WithLp.toLp 2 ![wfSigma ε ((Z_vec s ω').ofLp 0)]) t ω).ofLp
          0 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) (hω t)
    rw [hωt, intervalIntegral.integral_zero, add_zero, sub_self, add_zero]
    change (WithLp.toLp 2 ![1 / 2] : EuclideanSpace ℝ (Fin 1)).ofLp 0 +
      (itoIntegralVec hW
        (fun s ω' ↦ WithLp.toLp 2 ![wfSigma ε ((Z_vec s ω').ofLp 0)]) t ω).ofLp 0 = _
    rw [WithLp.ofLp_toLp, Matrix.cons_val_zero, itoIntegralVec_apply_coord]
    rfl
  have hZ_raw_zero : Z_raw 0 =ᵐ[P] fun _ ↦ (1 / 2 : ℝ) := by
    filter_upwards [hZ_raw_ae 0, h_raw_ito_zero] with ω hω h0
    have h0' : hW.itoIntegral (fun s ω' ↦ wfSigma ε (Z_raw s ω')) 0 ω = 0 := h0
    linarith
  let E : Set Ω := {ω | ¬ (Continuous (fun t ↦ Z_raw t ω) ∧ Z_raw 0 ω = 1 / 2)}
  have hE_null : P E = 0 := by
    rw [← ae_iff]
    exact hZ_raw_cont.and hZ_raw_zero
  obtain ⟨N, hEN, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hE_null
  have hN_filt (t : ℝ≥0) : MeasurableSet[ℱ t] N :=
    ℱ.mono (bot_le : 0 ≤ t) N (hNull N hN_meas hN_null)
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N then 1 / 2 else Z_raw t ω
  have hZ_sa' : StronglyAdapted ℱ Z := fun t ↦
    stronglyMeasurable_const.ite (hN_filt t) (hZ_raw_sa t)
  have hZ_cont' : ∀ ω, Continuous (fun t ↦ Z t ω) := fun ω ↦ by
    by_cases hω : ω ∈ N
    · simpa [Z, hω] using continuous_const
    · have hok : Continuous (fun t ↦ Z_raw t ω) ∧ Z_raw 0 ω = 1 / 2 := by
        by_contra hbad; exact hω (hEN hbad)
      simpa [Z, hω] using hok.1
  have hZ_zero' : ∀ ω, Z 0 ω = 1 / 2 := fun ω ↦ by
    by_cases hω : ω ∈ N
    · simp only [Z, hω, ↓reduceIte]
    · have hok : Continuous (fun t ↦ Z_raw t ω) ∧ Z_raw 0 ω = 1 / 2 := by
        by_contra hbad; exact hω (hEN hbad)
      simp only [Z, hω, ↓reduceIte, hok.2]
  have hsig_sa : StronglyAdapted ℱ (fun s ω ↦ wfSigma ε (Z s ω)) := fun t ↦
    (continuous_wfSigma ε).comp_stronglyMeasurable (hZ_sa' t)
  have hsig_cont : ∀ ω, Continuous (fun t ↦ wfSigma ε (Z t ω)) := fun ω ↦
    (continuous_wfSigma ε).comp (hZ_cont' ω)
  have hsig_pred : IsStronglyPredictable ℱ (fun s ω ↦ wfSigma ε (Z s ω)) :=
    hsig_sa.isStronglyPredictable_of_continuous hsig_cont
  have hsig_bi : BrownianIntegrable ℱ P (fun s ω ↦ wfSigma ε (Z s ω)) :=
    brownianIntegrable_of_stronglyAdapted_cont_bound hsig_sa hsig_cont (1 / 2) fun s ω ↦ by
      rw [abs_of_nonneg (wfSigma_nonneg ε (Z s ω))]
      exact wfSigma_le_half ε (Z s ω)
  have hNc : ∀ᵐ ω ∂P, ω ∉ N := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hN_null
  have h_raw_eq_sig : ∀ T : ℝ≥0,
      Function.uncurry (fun s ω' ↦ wfSigma ε (Z_raw s ω')) =ᵐ[(timeMeasure T).prod P]
        Function.uncurry (fun s ω' ↦ wfSigma ε (Z s ω')) := fun T ↦ by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hNc] with p hp
    have hZ_eq : Z p.1 p.2 = Z_raw p.1 p.2 := ite_eq_right_iff.mpr fun h ↦ (hp h).elim
    exact congrArg (wfSigma ε) hZ_eq.symm
  have hito_eq := hW.itoIntegral_congr_indist hcW ((brownianIntegrableVec_iff.mp hZ_bi) 0)
    hsig_pred h_raw_eq_sig
  refine ⟨Z, hZ_sa', hZ_cont', hZ_zero', isBrownianItoProcess_iff.mpr
    ⟨stronglyMeasurable_const, memLp_const _, brownianIntegrable_zero, hsig_bi,
      hZ_sa', .of_forall hZ_cont', fun t ↦ ?_⟩⟩
  filter_upwards [hZ_raw_ae t, hito_eq, hNc] with ω hω hitoω hωN
  have hitoωt : hW.itoIntegral (fun s ω' ↦ wfSigma ε (Z_raw s ω')) t ω =
      hW.itoIntegral (fun s ω' ↦ wfSigma ε (Z s ω')) t ω := hitoω t
  have hZωt : Z t ω = Z_raw t ω := ite_eq_right_iff.mpr fun h ↦ (hωN h).elim
  rw [hZωt, hω, integral_zero, add_zero, hitoωt]

private lemma exists_clamped_wf_sde {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hNull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ Z : ℝ≥0 → Ω → ℝ,
      StronglyAdapted ℱ Z ∧
      (∀ ω, Continuous (fun t ↦ Z t ω)) ∧
      (∀ ω, Z 0 ω = 1 / 2) ∧
      IsBrownianItoProcess hW (fun _ ↦ 1 / 2) (fun _ _ ↦ 0)
        (fun s ω ↦ wfSigma ε (Z s ω)) Z := by
  obtain ⟨Z_vec, hZ_sol⟩ := exists_wf_sde_vec hW hcW hε0 hε1
  exact clamped_wf_of_solvesItoSDE hNull hW hcW ε hZ_sol

/-! ### Section 3: Stopped approximations, Gronwall coincidence, and L² Cauchy bound -/

private def wfEps (n : ℕ) : ℝ :=
  1 / (4 : ℝ) ^ (n + 2)

private lemma wfEps_pos (n : ℕ) : 0 < wfEps n := by
  dsimp [wfEps]; positivity

private lemma wfEps_lt_half (n : ℕ) : wfEps n < 1 / 2 := by
  dsimp [wfEps]
  rw [one_div, one_div, inv_lt_inv₀ (by positivity) (by norm_num)]
  have h16 : (16 : ℝ) ≤ (4 : ℝ) ^ (n + 2) := by
    calc (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
      _ ≤ (4 : ℝ) ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

private lemma wfEps_antitone : Antitone wfEps := fun m n hmn ↦ by
  dsimp [wfEps]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hmn 2))

private lemma wfEps_strictAnti : StrictAnti wfEps := fun m n hmn ↦ by
  dsimp [wfEps]
  exact one_div_lt_one_div_of_lt (by positivity)
    (pow_lt_pow_right₀ (by norm_num) (Nat.add_lt_add_right hmn 2))

private lemma four_mul_wfEps (n : ℕ) : 4 * wfEps n = (1 / (2 : ℝ) ^ (n + 1)) ^ 2 := by
  dsimp [wfEps]
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  field_simp
  rw [show 2 * (n + 2) = (n + 1) + (n + 1) + 2 by ring, pow_add, pow_add]
  ring

private lemma wfEps_tendsto : Tendsto wfEps atTop (𝓝 (0 : ℝ)) := by
  have heq : wfEps = fun n : ℕ ↦ ((4 : ℝ) ^ (n + 2))⁻¹ := by
    ext n; simp [wfEps]
  rw [heq]
  exact tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).comp (tendsto_add_atTop_nat 2))

private def wfApproxZ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hNull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  (exists_clamped_wf_sde hNull hW hcW (wfEps_pos n) (wfEps_lt_half n)).choose

private lemma wfApproxZ_spec {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hNull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (n : ℕ) :
    StronglyAdapted ℱ (wfApproxZ hNull hW hcW n) ∧
    (∀ ω, Continuous (fun t ↦ wfApproxZ hNull hW hcW n t ω)) ∧
    (∀ ω, wfApproxZ hNull hW hcW n 0 ω = 1 / 2) ∧
    IsBrownianItoProcess hW (fun _ ↦ 1 / 2) (fun _ _ ↦ 0)
      (fun s ω ↦ wfSigma (wfEps n) (wfApproxZ hNull hW hcW n s ω))
      (wfApproxZ hNull hW hcW n) :=
  (exists_clamped_wf_sde hNull hW hcW (wfEps_pos n) (wfEps_lt_half n)).choose_spec

private def wfApproxTau {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hNull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (n : ℕ) : Ω → WithTop ℝ≥0 :=
  hittingAfter (wfApproxZ hNull hW hcW n) (Set.Iic (wfEps n) ∪ Set.Ici (1 - wfEps n)) 0

private def wfApproxY {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hNull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  stoppedProcess (wfApproxZ hNull hW hcW n) (wfApproxTau hNull hW hcW n)

private def wfApproxSigma {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hNull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  if (s : WithTop ℝ≥0) ≤ wfApproxTau hNull hW hcW n ω then
    Real.sqrt (wfApproxY hNull hW hcW n s ω * (1 - wfApproxY hNull hW hcW n s ω))
  else 0

private lemma wfApproxTau_isStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hNull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (n : ℕ) :
    IsStoppingTime ℱ (wfApproxTau hNull hW hcW n) := by
  have hs := wfApproxZ_spec hNull hW hcW n
  exact hs.1.adapted.isStoppingTime_hittingAfter_of_isClosed hs.2.1
    (isClosed_Iic_union_Ici (wfEps n) (1 - wfEps n)) 0

private lemma wfApproxY_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hNull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (n : ℕ) (ω : Ω) :
    Continuous (fun t ↦ wfApproxY hNull hW hcW n t ω) :=
  continuous_stoppedProcess ((wfApproxZ_spec hNull hW hcW n).2.1 ω) _

private lemma wfApproxY_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hNull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (n : ℕ) :
    StronglyAdapted ℱ (wfApproxY hNull hW hcW n) := by
  have hs := wfApproxZ_spec hNull hW hcW n
  exact hs.1.stoppedProcess hs.2.1 (wfApproxTau_isStoppingTime hNull hW hcW n)

private lemma wfApproxY_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hNull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    wfApproxY hNull hW hcW n t ω ∈ Set.Icc (wfEps n) (1 - wfEps n) := by
  have hs := wfApproxZ_spec hNull hW hcW n
  have h0 : wfApproxZ hNull hW hcW n 0 ω ∈ Set.Ioo (wfEps n) (1 - wfEps n) := by
    rw [hs.2.2.1]
    exact ⟨wfEps_lt_half n, by linarith [wfEps_lt_half n]⟩
  exact stoppedProcess_mem_Icc_of_hittingAfter_of_continuous (hs.2.1 ω) h0 t

private lemma wfApproxY_mem_Icc_zero_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hNull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    wfApproxY hNull hW hcW n t ω ∈ Set.Icc (0 : ℝ) 1 := by
  have h := wfApproxY_mem_Icc hNull hW hcW n t ω
  exact ⟨(wfEps_pos n).le.trans h.1, h.2.trans (by linarith [wfEps_pos n])⟩

private lemma wfApproxY_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hNull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (n : ℕ) (ω : Ω) :
    wfApproxY hNull hW hcW n 0 ω = 1 / 2 := by
  dsimp only [wfApproxY]
  rw [stoppedProcess_eq_of_le (le_hittingAfter ω)]
  exact (wfApproxZ_spec hNull hW hcW n).2.2.1 ω

private lemma wfApproxSigma_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hNull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (n : ℕ) (s : ℝ≥0) (ω : Ω) :
    wfApproxSigma hNull hW hcW n s ω =
      if (s : WithTop ℝ≥0) ≤ wfApproxTau hNull hW hcW n ω then
        wfSigma (wfEps n) (wfApproxZ hNull hW hcW n s ω)
      else 0 := by
  dsimp only [wfApproxSigma]
  split_ifs with hs
  · have hy : wfApproxY hNull hW hcW n s ω = wfApproxZ hNull hW hcW n s ω :=
      stoppedProcess_eq_of_le hs
    have hmem := wfApproxY_mem_Icc hNull hW hcW n s ω
    rw [hy] at hmem ⊢
    exact (wfSigma_eq_of_mem_Icc hmem).symm
  · rfl

private lemma wfApproxY_isBrownianItoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hNull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (n : ℕ) :
    IsBrownianItoProcess hW (fun _ ↦ 1 / 2) (fun _ _ ↦ 0)
      (wfApproxSigma hNull hW hcW n) (wfApproxY hNull hW hcW n) := by
  have hs := wfApproxZ_spec hNull hW hcW n
  have hτ := wfApproxTau_isStoppingTime hNull hW hcW n
  have heq : wfApproxSigma hNull hW hcW n =
      fun (s : ℝ≥0) (ω : Ω) ↦ if (s : WithTop ℝ≥0) ≤ wfApproxTau hNull hW hcW n ω then
        wfSigma (wfEps n) (wfApproxZ hNull hW hcW n s ω) else 0 := by
    ext s ω
    exact wfApproxSigma_eq hNull hW hcW n s ω
  rw [heq]
  exact isBrownianItoProcess_stoppedProcess hcW hs.2.2.2 hs.2.1 hτ

private lemma stopped_coincidence_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hNull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {n m : ℕ} (hnm : n ≤ m) :
    wfApproxY hNull hW hcW n ≡ᵐ[P]
      stoppedProcess (wfApproxZ hNull hW hcW m) (wfApproxTau hNull hW hcW n) := by
  let Zn := wfApproxZ hNull hW hcW n
  let Zm := wfApproxZ hNull hW hcW m
  let τn := wfApproxTau hNull hW hcW n
  let U := wfApproxY hNull hW hcW n
  let V := stoppedProcess Zm τn
  have hsn := wfApproxZ_spec hNull hW hcW n
  have hsm := wfApproxZ_spec hNull hW hcW m
  have hτn := wfApproxTau_isStoppingTime hNull hW hcW n
  have hU_ito := wfApproxY_isBrownianItoProcess hNull hW hcW n
  have hV_ito := isBrownianItoProcess_stoppedProcess hcW hsm.2.2.2 hsm.2.1 hτn
  let σV : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τn ω then
    wfSigma (wfEps m) (Zm s ω) else 0
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ wfApproxSigma hNull hW hcW n s ω - σV s ω
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ U t ω - V t ω
  have hD_ito : IsBrownianItoProcess hW (fun _ ↦ 0) (fun _ _ ↦ 0) H D :=
    isBrownianItoProcess_sub_same_init hcW hU_ito hV_ito
  let Lm : ℝ := 1 / (2 * Real.sqrt (wfEps m * (1 - wfEps m)))
  have hH_lip : ∀ s ω, |H s ω| ≤ Lm * |D s ω| := by
    intro s ω
    dsimp only [H, σV, D, U, V, wfApproxY]
    rw [wfApproxSigma_eq hNull hW hcW n s ω]
    by_cases hs : (s : WithTop ℝ≥0) ≤ τn ω
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hs).elim, ite_eq_left_iff.mpr fun h ↦ (h hs).elim,
        stoppedProcess_eq_of_le hs, stoppedProcess_eq_of_le hs]
      have hmem_n : Zn s ω ∈ Set.Icc (wfEps n) (1 - wfEps n) := by
        have hmem := wfApproxY_mem_Icc hNull hW hcW n s ω
        rwa [wfApproxY, stoppedProcess_eq_of_le hs] at hmem
      have hεle : wfEps m ≤ wfEps n := wfEps_antitone hnm
      have hmem_m : Zn s ω ∈ Set.Icc (wfEps m) (1 - wfEps m) :=
        ⟨hεle.trans hmem_n.1, hmem_n.2.trans (by linarith)⟩
      rw [wfSigma_eq_of_mem_Icc hmem_n, ← wfSigma_eq_of_mem_Icc hmem_m]
      exact abs_wfSigma_sub_le (wfEps_pos m) (wfEps_lt_half m) (Zn s ω) (Zm s ω)
    · rw [ite_eq_right_iff.mpr fun h ↦ (hs h).elim, ite_eq_right_iff.mpr fun h ↦ (hs h).elim,
        sub_self, abs_zero]
      exact mul_nonneg (by positivity) (abs_nonneg _)
  let u : ℝ → ℝ := fun t ↦ ∫ ω, (D t.toNNReal ω) ^ 2 ∂P
  have hu_eq : ∀ t : ℝ≥0,
      u (t : ℝ) = ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
    intro t
    have hmul := hD_ito.integral_mul_eq hcW hD_ito t
    have ht_nn : (t : ℝ).toNNReal = t := Real.toNNReal_coe
    dsimp only [u]
    rw [ht_nn]
    have hlhs : ∫ ω, D t ω * D t ω ∂P = ∫ ω, (D t ω) ^ 2 ∂P := by
      refine integral_congr_ae (.of_forall fun ω ↦ by ring)
    have h0 : ∫ (_ : Ω), (0 : ℝ) * 0 ∂P = 0 := by simp
    have hrhs : ∫ p : ℝ≥0 × Ω,
        D p.1 p.2 * 0 + 0 * D p.1 p.2 + H p.1 p.2 * H p.1 p.2 ∂((timeMeasure t).prod P) =
        ∫ p : ℝ≥0 × Ω, (H p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
      refine integral_congr_ae (.of_forall fun p ↦ by ring)
    rw [← hlhs, hmul, h0, zero_add, hrhs]
  have hu_le : ∀ T : ℝ≥0, ∀ t ∈ Set.Icc (0 : ℝ) T, u t = 0 := by
    intro T
    have hu_mono : MonotoneOn u (Set.Icc (0 : ℝ) T) := by
      intro t₁ ht₁ t₂ ht₂ ht₁₂
      rw [← Real.coe_toNNReal t₁ ht₁.1, ← Real.coe_toNNReal t₂ ht₂.1]
      rw [hu_eq t₁.toNNReal, hu_eq t₂.toNNReal]
      have hmeas_le : (timeMeasure t₁.toNNReal).prod P ≤ (timeMeasure t₂.toNNReal).prod P :=
        Measure.prod_mono (timeMeasure_mono (Real.toNNReal_mono ht₁₂)) le_rfl
      have hH_int : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2)
          ((timeMeasure t₂.toNNReal).prod P) :=
        (hD_ito.brownianIntegrable_diffusion.memLp_timeMeasure t₂.toNNReal).integrable_sq
      exact integral_mono_measure hmeas_le (.of_forall fun _ ↦ sq_nonneg _) hH_int
    have hu_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ u t := fun t _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _
    have hu_gron : ∀ t ∈ Set.Icc (0 : ℝ) T, u t ≤ 0 + Lm ^ 2 * ∫ s in (0 : ℝ)..t, u s := by
      intro t ht
      rw [← Real.coe_toNNReal t ht.1, hu_eq t.toNNReal, Real.coe_toNNReal t ht.1]
      have hH_int : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2)
          ((timeMeasure t.toNNReal).prod P) :=
        (hD_ito.brownianIntegrable_diffusion.memLp_timeMeasure t.toNNReal).integrable_sq
      have hD_cont : ∀ ω, Continuous (fun s ↦ D s ω) := fun ω ↦
        (wfApproxY_continuous hNull hW hcW n ω).sub (continuous_stoppedProcess (hsm.2.1 ω) _)
      have hD_sup_int : Integrable
          (fun p : ℝ≥0 × Ω ↦ (sSup ((fun s ↦ |D s p.2|) '' Set.Icc 0 t.toNNReal)) ^ 2)
          ((timeMeasure t.toNNReal).prod P) :=
        ((hD_ito.memLp_sSup_abs_Icc hcW t.toNNReal).integrable_sq).comp_snd _
      have hD_prod_int : Integrable (fun p : ℝ≥0 × Ω ↦ (D p.1 p.2) ^ 2)
          ((timeMeasure t.toNNReal).prod P) := by
        have hD_pred := hD_ito.stronglyAdapted.isStronglyPredictable_of_continuous hD_cont
        have hD_sm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ (D p.1 p.2) ^ 2)
            ((timeMeasure t.toNNReal).prod P) :=
          ((hD_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable).pow 2
        refine hD_sup_int.mono' hD_sm ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae
          (ae_mem_Ioc_timeMeasure t.toNNReal)] with p hp
        have hcompact : IsCompact ((fun s ↦ |D s p.2|) '' Set.Icc 0 t.toNNReal) :=
          isCompact_Icc.image (continuous_abs.comp (hD_cont p.2))
        have hle_sup : |D p.1 p.2| ≤ sSup ((fun s ↦ |D s p.2|) '' Set.Icc 0 t.toNNReal) :=
          le_csSup hcompact.bddAbove ⟨p.1, ⟨hp.1.le, hp.2⟩, rfl⟩
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hle_sup 2
      have h_le_prod : ∀ p : ℝ≥0 × Ω, (H p.1 p.2) ^ 2 ≤ Lm ^ 2 * (D p.1 p.2) ^ 2 := by
        intro p
        calc (H p.1 p.2) ^ 2 = |H p.1 p.2| ^ 2 := (sq_abs _).symm
          _ ≤ (Lm * |D p.1 p.2|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hH_lip p.1 p.2) 2
          _ = Lm ^ 2 * (D p.1 p.2) ^ 2 := by rw [mul_pow, sq_abs]
      have hint_mono : ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure t.toNNReal).prod P) ≤
          Lm ^ 2 * ∫ p, (D p.1 p.2) ^ 2 ∂((timeMeasure t.toNNReal).prod P) := by
        rw [← integral_const_mul]
        exact integral_mono hH_int (hD_prod_int.const_mul (Lm ^ 2)) h_le_prod
      have hfubini : ∫ p, (D p.1 p.2) ^ 2 ∂((timeMeasure t.toNNReal).prod P) =
          ∫ s in (0 : ℝ)..t, u s := by
        rw [integral_prod _ hD_prod_int, integral_timeMeasure_eq_setIntegral,
          Real.coe_toNNReal t ht.1, intervalIntegral.integral_of_le ht.1]
      rw [hfubini] at hint_mono
      linarith
    intro t ht
    have hT0 : (0 : ℝ) ≤ (T : ℝ) := NNReal.coe_nonneg T
    have hgr := gronwall_integral_le_of_monotoneOn hT0 (sq_nonneg Lm)
      hu_mono hu_nonneg hu_gron t ht
    rw [zero_mul] at hgr
    exact le_antisymm hgr (hu_nonneg t ht)
  have hcont_U : ∀ᵐ ω ∂P, Continuous (fun t ↦ U t ω) :=
    .of_forall (wfApproxY_continuous hNull hW hcW n)
  have hcont_V : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω) :=
    .of_forall fun ω ↦ continuous_stoppedProcess (hsm.2.1 ω) _
  refine (indist_iff_forall_ae_eq hcont_U hcont_V).mpr fun t ↦ ?_
  have hu0 : ∫ ω, (D t ω) ^ 2 ∂P = 0 := by
    have h := hu_le t (t : ℝ) ⟨NNReal.coe_nonneg t, le_rfl⟩
    simpa only [u, Real.toNNReal_coe] using h
  have hD_int : Integrable (fun ω ↦ (D t ω) ^ 2) P :=
    (hD_ito.memLp hcW t).integrable_sq
  have hae0 : (fun ω ↦ (D t ω) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hD_int).mp hu0
  filter_upwards [hae0] with ω hω
  have hsq0 : (U t ω - V t ω) ^ 2 = 0 := hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

private lemma wfApproxTau_ae_le_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hNull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {n m : ℕ} (hnm : n ≤ m) :
    ∀ᵐ ω ∂P, wfApproxTau hNull hW hcW n ω ≤ wfApproxTau hNull hW hcW m ω := by
  rcases eq_or_lt_of_le hnm with rfl | hlt
  · exact .of_forall fun _ ↦ le_rfl
  have hcoinc := stopped_coincidence_of_le hNull hW hcW hnm
  have hsn := wfApproxZ_spec hNull hW hcW n
  have hsm := wfApproxZ_spec hNull hW hcW m
  filter_upwards [hcoinc] with ω hω
  by_contra hlt_tau
  rw [not_le] at hlt_tau
  have hfin : wfApproxTau hNull hW hcW m ω ≠ ⊤ := ne_top_of_lt hlt_tau
  obtain ⟨u, hu_eq, _, hu_mem⟩ :=
    (isClosed_Iic_union_Ici (wfEps m) (1 - wfEps m)).exists_hittingAfter_eq (hsm.2.1 ω) hfin
  have hτm : wfApproxTau hNull hW hcW m ω = u := hu_eq
  have hu_lt : (u : WithTop ℝ≥0) ≤ wfApproxTau hNull hW hcW n ω := (hτm ▸ hlt_tau).le
  have hZu_eq : wfApproxZ hNull hW hcW n u ω = wfApproxZ hNull hW hcW m u ω := by
    have hstop := hω u
    dsimp only [wfApproxY] at hstop
    rwa [stoppedProcess_eq_of_le hu_lt, stoppedProcess_eq_of_le hu_lt] at hstop
  have hZu_icc : wfApproxZ hNull hW hcW n u ω ∈ Set.Icc (wfEps n) (1 - wfEps n) := by
    have hmem := wfApproxY_mem_Icc hNull hW hcW n u ω
    rwa [wfApproxY, stoppedProcess_eq_of_le hu_lt] at hmem
  have hε_lt : wfEps m < wfEps n := wfEps_strictAnti hlt
  rw [← hZu_eq] at hu_mem
  rcases hu_mem with hle | hge
  · exact (hε_lt.trans_le hZu_icc.1).not_ge hle
  · exact (hZu_icc.2.trans_lt (by linarith)).not_ge hge

private lemma wfApproxY_eq_stoppedProcess_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hNull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {n m : ℕ} (hnm : n ≤ m) :
    wfApproxY hNull hW hcW n ≡ᵐ[P]
      stoppedProcess (wfApproxY hNull hW hcW m) (wfApproxTau hNull hW hcW n) := by
  have hcoinc := stopped_coincidence_of_le hNull hW hcW hnm
  have htau := wfApproxTau_ae_le_of_le hNull hW hcW hnm
  filter_upwards [hcoinc, htau] with ω hω hτω t
  rcases le_or_gt (t : WithTop ℝ≥0) (wfApproxTau hNull hW hcW n ω) with ht | ht
  · rw [stoppedProcess_eq_of_le ht, hω t, stoppedProcess_eq_of_le ht,
      wfApproxY, stoppedProcess_eq_of_le (ht.trans hτω)]
  · have hfin : wfApproxTau hNull hW hcW n ω ≠ ⊤ := ne_top_of_lt ht
    obtain ⟨u, hu_eq⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hτu : wfApproxTau hNull hW hcW n ω = u := hu_eq.symm
    have hu_le_n : (u : WithTop ℝ≥0) ≤ wfApproxTau hNull hW hcW n ω := hτu ▸ le_rfl
    have hu_le_m : (u : WithTop ℝ≥0) ≤ wfApproxTau hNull hW hcW m ω := hu_le_n.trans hτω
    have hstop_u := hω u
    rw [wfApproxY, stoppedProcess_eq_of_le hu_le_n, stoppedProcess_eq_of_le hu_le_n] at hstop_u
    rw [stoppedProcess_eq_of_ge ht.le, wfApproxY, stoppedProcess_eq_of_ge ht.le]
    have hun : (wfApproxTau hNull hW hcW n ω).untopA = u := by rw [hτu]; rfl
    rw [hun, wfApproxY, stoppedProcess_eq_of_le hu_le_m, ← hstop_u]

private lemma integral_sq_wfApproxY_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hNull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {n m : ℕ} (hnm : n ≤ m) (T : ℝ≥0) :
    ∫ ω, (wfApproxY hNull hW hcW m T ω - wfApproxY hNull hW hcW n T ω) ^ 2 ∂P ≤ wfEps n := by
  let Yn := wfApproxY hNull hW hcW n
  let Ym := wfApproxY hNull hW hcW m
  let σn := wfApproxSigma hNull hW hcW n
  let σm := wfApproxSigma hNull hW hcW m
  let τn := wfApproxTau hNull hW hcW n
  have hYn := wfApproxY_isBrownianItoProcess hNull hW hcW n
  have hYm := wfApproxY_isBrownianItoProcess hNull hW hcW m
  have hc_half := isBrownianItoProcess_const (hW := hW) hcW (1 / 2 : ℝ)
  have hD : IsBrownianItoProcess hW (fun _ ↦ 0) (fun _ _ ↦ 0)
      (fun s ω ↦ σm s ω - σn s ω) (fun t ω ↦ Ym t ω - Yn t ω) :=
    isBrownianItoProcess_sub_same_init hcW hYm hYn
  have hN₀ : IsBrownianItoProcess hW (fun _ ↦ 0) (fun _ _ ↦ 0) σn
      (fun t ω ↦ Yn t ω - 1 / 2) := by
    have hsub := isBrownianItoProcess_sub_same_init hcW hYn hc_half
    have hs0 : (fun s ω ↦ σn s ω - 0) = σn := by ext _ _; simp
    rwa [hs0] at hsub
  have htau := wfApproxTau_ae_le_of_le hNull hW hcW hnm
  have hstop := wfApproxY_eq_stoppedProcess_of_le hNull hW hcW hnm
  have hprod_ae : ∀ᵐ p ∂((timeMeasure T).prod P),
      (σm p.1 p.2 - σn p.1 p.2) * σn p.1 p.2 = 0 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (htau.and hstop)] with p ⟨hτ, hst⟩
    by_cases hs : (p.1 : WithTop ℝ≥0) ≤ τn p.2
    · have hYm_eq : wfApproxY hNull hW hcW m p.1 p.2 = wfApproxY hNull hW hcW n p.1 p.2 := by
        have hp1 := hst p.1
        rw [stoppedProcess_eq_of_le hs] at hp1
        exact hp1.symm
      have hσ_eq : σm p.1 p.2 = σn p.1 p.2 := by
        dsimp only [σm, σn, wfApproxSigma]
        rw [ite_eq_left_iff.mpr fun h ↦ (h (hs.trans hτ)).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hs).elim, hYm_eq]
      rw [hσ_eq, sub_self, zero_mul]
    · have hσn0 : σn p.1 p.2 = 0 := by
        dsimp only [σn, wfApproxSigma]
        exact ite_eq_right_iff.mpr fun h ↦ (hs h).elim
      rw [hσn0, mul_zero]
  have horth_half : ∫ ω, (Ym T ω - Yn T ω) * (Yn T ω - 1 / 2) ∂P = 0 := by
    have hmul := hD.integral_mul_eq hcW hN₀ T
    have hprod0 : ∫ p : ℝ≥0 × Ω,
        (Ym p.1 p.2 - Yn p.1 p.2) * 0 + 0 * (Yn p.1 p.2 - 1 / 2) +
          (σm p.1 p.2 - σn p.1 p.2) * σn p.1 p.2 ∂((timeMeasure T).prod P) = 0 := by
      have hae0 : (fun p : ℝ≥0 × Ω ↦
          (Ym p.1 p.2 - Yn p.1 p.2) * 0 + 0 * (Yn p.1 p.2 - 1 / 2) +
            (σm p.1 p.2 - σn p.1 p.2) * σn p.1 p.2) =ᵐ[(timeMeasure T).prod P]
          fun _ ↦ (0 : ℝ) :=
        hprod_ae.mono fun p hp ↦ by simp [hp]
      rw [integral_congr_ae hae0, integral_zero]
    have h0 : ∫ (_ : Ω), (0 : ℝ) * 0 ∂P = 0 := by simp
    rw [h0, zero_add, hprod0] at hmul
    exact hmul
  have hint_diff : ∫ ω, (Ym T ω - Yn T ω) ∂P = 0 := by
    have heq := hD.integral_eq hcW T
    have h0 : ∫ (_ : Ω), (0 : ℝ) ∂P = 0 := by simp
    have hb0 : ∫ (_ : ℝ≥0 × Ω), (0 : ℝ) ∂((timeMeasure T).prod P) = 0 := by simp
    rw [h0, hb0, add_zero] at heq
    exact heq
  have hYn_int : Integrable (Yn T) P := (hYn.memLp hcW T).integrable one_le_two
  have hYm_int : Integrable (Ym T) P := (hYm.memLp hcW T).integrable one_le_two
  have hYn_sq_int : Integrable (fun ω ↦ Yn T ω ^ 2) P := (hYn.memLp hcW T).integrable_sq
  have hYm_sq_int : Integrable (fun ω ↦ Ym T ω ^ 2) P := (hYm.memLp hcW T).integrable_sq
  have hmul_int : Integrable (fun ω ↦ (Ym T ω - Yn T ω) * (Yn T ω - 1 / 2)) P := by
    have h1 : Integrable (fun ω ↦ (Ym T ω - Yn T ω) * Yn T ω) P := by
      refine Integrable.of_bound
        (((hYm_int.sub hYn_int).aestronglyMeasurable).mul hYn_int.aestronglyMeasurable)
        2 (.of_forall fun ω ↦ ?_)
      have hmn := wfApproxY_mem_Icc_zero_one hNull hW hcW n T ω
      have hmm := wfApproxY_mem_Icc_zero_one hNull hW hcW m T ω
      rw [Real.norm_eq_abs, abs_mul]
      have ha1 : |Ym T ω - Yn T ω| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hmm.1, hmn.2], by linarith [hmm.2, hmn.1]⟩
      have ha2 : |Yn T ω| ≤ 1 := abs_le.mpr ⟨by linarith [hmn.1], hmn.2⟩
      linarith [mul_le_mul ha1 ha2 (abs_nonneg _) (by norm_num)]
    have h2 : Integrable (fun ω ↦ (Ym T ω - Yn T ω) * (1 / 2 : ℝ)) P :=
      (hYm_int.sub hYn_int).mul_const _
    exact (h1.sub h2).congr (.of_forall fun ω ↦ by dsimp only [Pi.sub_apply]; ring)
  have horth : ∫ ω, (Ym T ω - Yn T ω) * Yn T ω ∂P = 0 := by
    have h2 : Integrable (fun ω ↦ (Ym T ω - Yn T ω) * (1 / 2 : ℝ)) P :=
      (hYm_int.sub hYn_int).mul_const _
    have hadd := integral_add hmul_int h2
    have heq_sum : (fun ω ↦ (Ym T ω - Yn T ω) * (Yn T ω - 1 / 2) +
        (Ym T ω - Yn T ω) * (1 / 2 : ℝ)) = fun ω ↦ (Ym T ω - Yn T ω) * Yn T ω := by
      ext ω; ring
    have h2_zero : ∫ ω, (Ym T ω - Yn T ω) * (1 / 2 : ℝ) ∂P = 0 := by
      rw [integral_mul_const, hint_diff, zero_mul]
    rw [heq_sum, horth_half, h2_zero, zero_add] at hadd
    exact hadd
  have hvar_eq : ∫ ω, (Ym T ω - Yn T ω) ^ 2 ∂P =
      ∫ ω, (Yn T ω * (1 - Yn T ω) - Ym T ω * (1 - Ym T ω)) ∂P := by
    have hL : (fun ω ↦ (Ym T ω - Yn T ω) ^ 2) =
        fun ω ↦ (Ym T ω ^ 2 - Yn T ω ^ 2) - 2 * ((Ym T ω - Yn T ω) * Yn T ω) := by
      ext ω; ring
    have hR : (fun ω ↦ Yn T ω * (1 - Yn T ω) - Ym T ω * (1 - Ym T ω)) =
        fun ω ↦ (Yn T ω - Ym T ω) + (Ym T ω ^ 2 - Yn T ω ^ 2) := by
      ext ω; ring
    have hmul_yn : Integrable (fun ω ↦ (Ym T ω - Yn T ω) * Yn T ω) P := by
      have h2 : Integrable (fun ω ↦ (Ym T ω - Yn T ω) * (1 / 2 : ℝ)) P :=
        (hYm_int.sub hYn_int).mul_const _
      exact (hmul_int.add h2).congr (.of_forall fun ω ↦ by dsimp only [Pi.add_apply]; ring)
    have hdiff_sq : Integrable (fun ω ↦ Ym T ω ^ 2 - Yn T ω ^ 2) P :=
      hYm_sq_int.sub hYn_sq_int
    have hdiff_lin : Integrable (fun ω ↦ Yn T ω - Ym T ω) P :=
      hYn_int.sub hYm_int
    rw [hL, integral_sub hdiff_sq (hmul_yn.const_mul 2), integral_const_mul, horth,
      mul_zero, sub_zero, hR, integral_add hdiff_lin hdiff_sq]
    have hsub0 : ∫ ω, (Yn T ω - Ym T ω) ∂P = 0 := by
      rw [show (fun ω ↦ Yn T ω - Ym T ω) = fun ω ↦ -(Ym T ω - Yn T ω) by ext ω; ring,
        integral_neg, hint_diff, neg_zero]
    rw [hsub0, zero_add]
  rw [hvar_eq]
  have hrhs_int : Integrable (fun ω ↦ Yn T ω * (1 - Yn T ω) - Ym T ω * (1 - Ym T ω)) P :=
    (hYn_int.sub hYn_sq_int).sub (hYm_int.sub hYm_sq_int) |>.congr
      (.of_forall fun ω ↦ by dsimp only [Pi.sub_apply]; ring)
  have hrhs_ae : ∀ᵐ ω ∂P,
      Yn T ω * (1 - Yn T ω) - Ym T ω * (1 - Ym T ω) ≤ wfEps n := by
    filter_upwards [htau, hstop] with ω _ hst
    by_cases hT : (T : WithTop ℝ≥0) < τn ω
    · have hTeq : Yn T ω = Ym T ω := by
        have h1 := hst T
        rw [stoppedProcess_eq_of_le hT.le] at h1
        exact h1
      rw [hTeq, sub_self]
      exact (wfEps_pos n).le
    · rw [not_lt] at hT
      have hfin : τn ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hT
      obtain ⟨u, hu_eq, _, hu_mem⟩ :=
        (isClosed_Iic_union_Ici (wfEps n) (1 - wfEps n)).exists_hittingAfter_eq
          ((wfApproxZ_spec hNull hW hcW n).2.1 ω) hfin
      have hτu : τn ω = u := hu_eq
      have hYnT_eq : Yn T ω = wfApproxZ hNull hW hcW n u ω := by
        dsimp only [Yn, wfApproxY]
        rw [stoppedProcess_eq_of_ge hT]
        have hun : (τn ω).untopA = u := by rw [hτu]; rfl
        rw [hun]
      have hYnT_icc : Yn T ω ∈ Set.Icc (wfEps n) (1 - wfEps n) :=
        wfApproxY_mem_Icc hNull hW hcW n T ω
      rw [hYnT_eq] at hYnT_icc
      have hprod_n : Yn T ω * (1 - Yn T ω) = wfEps n * (1 - wfEps n) := by
        rw [hYnT_eq]
        rcases hu_mem with hle | hge
        · have heq : wfApproxZ hNull hW hcW n u ω = wfEps n := le_antisymm hle hYnT_icc.1
          rw [heq]
        · have heq : wfApproxZ hNull hW hcW n u ω = 1 - wfEps n := le_antisymm hYnT_icc.2 hge
          rw [heq]; ring
      have hmm := wfApproxY_mem_Icc_zero_one hNull hW hcW m T ω
      have hprod_m : 0 ≤ Ym T ω * (1 - Ym T ω) := mul_nonneg hmm.1 (sub_nonneg.mpr hmm.2)
      have hprod_n_le : wfEps n * (1 - wfEps n) ≤ wfEps n := by
        nlinarith [wfEps_pos n]
      linarith
  have hmono := integral_mono_ae hrhs_int (integrable_const (wfEps n)) hrhs_ae
  simpa only [integral_const, smul_eq_mul, Measure.real_def, measure_univ,
    ENNReal.toReal_one, one_mul] using hmono

/-! ### Section 4: Doob maximal inequality, Borel–Cantelli, and limit construction -/

private lemma eLpNorm_two_eq_ofReal_sqrt_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    eLpNorm f 2 P = ENNReal.ofReal (Real.sqrt (∫ ω, (f ω) ^ 2 ∂P)) := by
  let a : ℝ := Real.sqrt (∫ ω, (f ω) ^ 2 ∂P)
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have hint_nn : 0 ≤ ∫ ω, (f ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hsq : ∫ ω, (f ω) ^ 2 ∂P = ∫ (_ : Ω), a ^ 2 ∂P := by
    rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
      one_mul, Real.sq_sqrt hint_nn]
  have hnorm : eLpNorm f 2 P = eLpNorm (fun _ : Ω ↦ a) 2 P :=
    (eLpNorm_two_eq_iff_integral_sq_eq hf (memLp_const a)).mpr hsq
  rw [hnorm, eLpNorm_const a (by norm_num) (IsProbabilityMeasure.ne_zero P)]
  simp only [measure_univ, ENNReal.toReal_ofNat, one_div, ENNReal.one_rpow, mul_one,
    Real.eNorm_of_nonneg ha_nn]
  rfl

private lemma lintegral_enorm_sSup_wfApproxY_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hNull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (T n : ℕ) :
    ∫⁻ ω, ‖sSup ((fun t ↦ |wfApproxY hNull hW hcW (n + 1) t ω -
      wfApproxY hNull hW hcW n t ω|) '' Set.Icc 0 (T : ℝ≥0))‖ₑ ∂P ≤
      ENNReal.ofReal (1 / (2 : ℝ) ^ (n + 1)) := by
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦
    wfApproxY hNull hW hcW (n + 1) t ω - wfApproxY hNull hW hcW n t ω
  have hM_ito : IsBrownianItoProcess hW (fun _ ↦ 0) (fun _ _ ↦ 0)
      (wfApproxSigma hNull hW hcW (n + 1) - wfApproxSigma hNull hW hcW n) M :=
    isBrownianItoProcess_sub_same_init hcW (wfApproxY_isBrownianItoProcess hNull hW hcW (n + 1))
      (wfApproxY_isBrownianItoProcess hNull hW hcW n)
  have hM_mart : Martingale M ℱ P := martingale_of_isBrownianItoProcess_zero_drift hcW hM_ito
  have hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω) := .of_forall fun ω ↦
    (wfApproxY_continuous hNull hW hcW (n + 1) ω).sub
      (wfApproxY_continuous hNull hW hcW n ω)
  let S : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 (T : ℝ≥0))
  have hS_lp : MemLp S 2 P := hM_mart.memLp_sSup_abs_Icc hM_cont T (hM_ito.memLp hcW T)
  have hS_doob : ∫ ω, (S ω) ^ 2 ∂P ≤ 4 * ∫ ω, (M T ω) ^ 2 ∂P :=
    hM_mart.integral_sq_sSup_abs_Icc_le hM_cont T (hM_ito.memLp hcW T)
  have h_cauchy := integral_sq_wfApproxY_sub_le hNull hW hcW (Nat.le_succ n) T
  have hS_sq_le : ∫ ω, (S ω) ^ 2 ∂P ≤ (1 / (2 : ℝ) ^ (n + 1)) ^ 2 := by
    calc ∫ ω, (S ω) ^ 2 ∂P ≤ 4 * ∫ ω, (M T ω) ^ 2 ∂P := hS_doob
      _ ≤ 4 * wfEps n := mul_le_mul_of_nonneg_left h_cauchy (by norm_num)
      _ = (1 / (2 : ℝ) ^ (n + 1)) ^ 2 := four_mul_wfEps n
  have hL1_eq : ∫⁻ ω, ‖S ω‖ₑ ∂P = eLpNorm S 1 P :=
    (eLpNorm_one_eq_lintegral_eNorm hS_lp.aestronglyMeasurable).symm
  have hL1_L2 : eLpNorm S 1 P ≤ eLpNorm S 2 P :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hL2_le : eLpNorm S 2 P ≤ ENNReal.ofReal (1 / (2 : ℝ) ^ (n + 1)) := by
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq hS_lp]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 : ℝ) ^ (n + 1))]
    exact Real.sqrt_le_sqrt hS_sq_le
  exact hL1_eq.le.trans (hL1_L2.trans hL2_le)

private lemma ae_summable_sSup_wfApproxY_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hNull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    ∀ᵐ ω ∂P, ∀ T : ℕ, Summable (fun n ↦ sSup ((fun t ↦ |wfApproxY hNull hW hcW (n + 1) t ω -
      wfApproxY hNull hW hcW n t ω|) '' Set.Icc 0 (T : ℝ≥0))) := by
  rw [ae_all_iff]
  intro T
  let S : ℕ → Ω → ℝ := fun n ω ↦ sSup ((fun t ↦ |wfApproxY hNull hW hcW (n + 1) t ω -
    wfApproxY hNull hW hcW n t ω|) '' Set.Icc 0 (T : ℝ≥0))
  have hS_aem (n : ℕ) : AEMeasurable (fun ω ↦ ‖S n ω‖ₑ) P := by
    have hM_ito : IsBrownianItoProcess hW (fun _ ↦ 0) (fun _ _ ↦ 0)
        (wfApproxSigma hNull hW hcW (n + 1) - wfApproxSigma hNull hW hcW n)
        (wfApproxY hNull hW hcW (n + 1) - wfApproxY hNull hW hcW n) :=
      isBrownianItoProcess_sub_same_init hcW (wfApproxY_isBrownianItoProcess hNull hW hcW (n + 1))
        (wfApproxY_isBrownianItoProcess hNull hW hcW n)
    have hM_mart := martingale_of_isBrownianItoProcess_zero_drift hcW hM_ito
    have hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦
        wfApproxY hNull hW hcW (n + 1) t ω - wfApproxY hNull hW hcW n t ω) := .of_forall fun ω ↦
      (wfApproxY_continuous hNull hW hcW (n + 1) ω).sub
        (wfApproxY_continuous hNull hW hcW n ω)
    exact (hM_mart.memLp_sSup_abs_Icc hM_cont T (hM_ito.memLp hcW T)).aestronglyMeasurable.eNorm
  have htsum_lt : ∫⁻ ω, ∑' n : ℕ, ‖S n ω‖ₑ ∂P < ⊤ := by
    rw [lintegral_tsum hS_aem]
    have hle : ∑' n : ℕ, ∫⁻ ω, ‖S n ω‖ₑ ∂P ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
      refine tsum_le_tsum fun n ↦ ?_
      have h1 := lintegral_enorm_sSup_wfApproxY_sub_le hNull hW hcW T n
      have heq : ENNReal.ofReal (1 / (2 : ℝ) ^ (n + 1)) = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
        rw [one_div, ← inv_pow, ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      rwa [← heq]
    have hgeom : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) < ⊤ := by
      rw [show (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1)) = fun n ↦ 2⁻¹ * (2⁻¹ : ℝ≥0∞) ^ n by
        ext n; rw [pow_succ']]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
        show (1 - 2⁻¹ : ℝ≥0∞) = 2⁻¹ by norm_num]
      exact ENNReal.mul_lt_top (by norm_num) (by norm_num)
    exact hle.trans_lt hgeom
  have hae_lt : ∀ᵐ ω ∂P, ∑' n : ℕ, ‖S n ω‖ₑ < ⊤ := by
    have htsum_eq : (fun ω ↦ ∑' n : ℕ, ‖S n ω‖ₑ) =
        fun ω ↦ ⨆ N : ℕ, ∑ n ∈ Finset.range N, ‖S n ω‖ₑ := by
      ext ω; exact ENNReal.tsum_eq_iSup_nat
    have hae_meas : AEMeasurable (fun ω ↦ ∑' n : ℕ, ‖S n ω‖ₑ) P := by
      rw [htsum_eq]
      exact AEMeasurable.iSup fun N ↦ Finset.aemeasurable_fun_sum _ fun n _ ↦ hS_aem n
    exact ae_lt_top' hae_meas htsum_lt.ne
  filter_upwards [hae_lt] with ω hω
  have hS_nn (n : ℕ) : 0 ≤ S n ω := by
    have hcont : Continuous (fun t ↦ |wfApproxY hNull hW hcW (n + 1) t ω -
        wfApproxY hNull hW hcW n t ω|) :=
      continuous_abs.comp ((wfApproxY_continuous hNull hW hcW (n + 1) ω).sub
        (wfApproxY_continuous hNull hW hcW n ω))
    have hbdd : BddAbove ((fun t ↦ |wfApproxY hNull hW hcW (n + 1) t ω -
        wfApproxY hNull hW hcW n t ω|) '' Set.Icc 0 (T : ℝ≥0)) :=
      (isCompact_Icc.image hcont).bddAbove
    exact (abs_nonneg _).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  let g : ℕ → ℝ≥0 := fun n ↦ (S n ω).toNNReal
  have htsum_coe : ∑' n : ℕ, (g n : ℝ≥0∞) ≠ ⊤ := by
    have heq : (fun n ↦ (g n : ℝ≥0∞)) = fun n ↦ ‖S n ω‖ₑ := by
      ext n
      dsimp only [g]
      rw [Real.eNorm_of_nonneg (hS_nn n)]
      rfl
    rw [heq]
    exact hω.ne
  have hsum_nn := (ENNReal.tsum_coe_ne_top_iff_summable).mp htsum_coe
  simpa only [g, Real.coe_toNNReal _ (hS_nn _)] using NNReal.summable_coe.mpr hsum_nn

private lemma exists_wrightFisher_of_filteredPreBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hNull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    ∃ Y : ℝ≥0 → Ω → ℝ,
      Adapted ℱ Y ∧
      (∀ ω, Continuous (fun t ↦ Y t ω)) ∧
      (∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ ω, Y 0 ω = 1 / 2) ∧
      IsBrownianItoProcess hW (fun _ ↦ (1 / 2 : ℝ)) (fun _ _ ↦ (0 : ℝ))
        (fun s ω ↦ Real.sqrt (Y s ω * (1 - Y s ω))) Y ∧
      ∃ t : ℝ≥0, ∃ ω : Ω, Y t ω ≠ 1 / 2 := by
  classical
  let Ya := wfApproxY hNull hW hcW
  let τa := wfApproxTau hNull hW hcW
  let σa := wfApproxSigma hNull hW hcW
  have hae_sum := ae_summable_sSup_wfApproxY_sub hNull hW hcW
  have hae_tau : ∀ᵐ ω ∂P, ∀ n m : ℕ, n ≤ m → τa n ω ≤ τa m ω := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro m
    by_cases hnm : n ≤ m
    · exact (wfApproxTau_ae_le_of_le hNull hW hcW hnm).mono fun _ h _ ↦ h
    · exact .of_forall fun _ h ↦ (hnm h).elim
  have hae_all : ∀ᵐ ω ∂P,
      (∀ T : ℕ, Summable (fun n ↦ sSup ((fun t ↦ |Ya (n + 1) t ω - Ya n t ω|) ''
        Set.Icc 0 (T : ℝ≥0)))) ∧
      (∀ n m : ℕ, n ≤ m → τa n ω ≤ τa m ω) :=
    hae_sum.and hae_tau
  let E : Set Ω := {ω | ¬ ((∀ T : ℕ, Summable (fun n ↦
      sSup ((fun t ↦ |Ya (n + 1) t ω - Ya n t ω|) '' Set.Icc 0 (T : ℝ≥0)))) ∧
      (∀ n m : ℕ, n ≤ m → τa n ω ≤ τa m ω))}
  have hE_null : P E = 0 := by
    rw [← ae_iff]
    exact hae_all
  obtain ⟨N, hEN, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hE_null
  have hN_filt (t : ℝ≥0) : MeasurableSet[ℱ t] N :=
    ℱ.mono (bot_le : 0 ≤ t) N (hNull N hN_meas hN_null)
  have hNc : ∀ᵐ ω ∂P, ω ∉ N := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hN_null
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦
    if ω ∈ N then 1 / 2 else Ya 0 t ω + ∑' n : ℕ, (Ya (n + 1) t ω - Ya n t ω)
  have h_unif : ∀ ω, ω ∉ N → ∀ T : ℕ,
      TendstoUniformlyOn (fun k t ↦ Ya k t ω) (fun t ↦ Y t ω) atTop (Set.Icc 0 (T : ℝ≥0)) := by
    intro ω hω T
    have hgood : (∀ T' : ℕ, Summable (fun n ↦ sSup ((fun t ↦ |Ya (n + 1) t ω - Ya n t ω|) ''
        Set.Icc 0 (T' : ℝ≥0)))) ∧ (∀ n m : ℕ, n ≤ m → τa n ω ≤ τa m ω) := by
      by_contra hbad
      exact hω (hEN hbad)
    have hsum_T := hgood.1 T
    have hbound : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
        ‖Ya (n + 1) t ω - Ya n t ω‖ ≤
          sSup ((fun s ↦ |Ya (n + 1) s ω - Ya n s ω|) '' Set.Icc 0 (T : ℝ≥0)) := by
      intro n t ht
      have hcont : Continuous (fun s ↦ |Ya (n + 1) s ω - Ya n s ω|) :=
        continuous_abs.comp ((wfApproxY_continuous hNull hW hcW (n + 1) ω).sub
          (wfApproxY_continuous hNull hW hcW n ω))
      have hbdd : BddAbove ((fun s ↦ |Ya (n + 1) s ω - Ya n s ω|) '' Set.Icc 0 (T : ℝ≥0)) :=
        (isCompact_Icc.image hcont).bddAbove
      exact le_csSup hbdd ⟨t, ht, rfl⟩
    have ht_unif := tendstoUniformlyOn_tsum_nat hsum_T hbound
    have ht_const : TendstoUniformlyOn (fun (_ : ℕ) t ↦ Ya 0 t ω) (fun t ↦ Ya 0 t ω) atTop
        (Set.Icc 0 (T : ℝ≥0)) :=
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
        Filter.Eventually.of_forall fun _ _ _ ↦ by simpa using hε
    have ht_shift := ht_const.add ht_unif
    have heq_partial :
        (fun (_ : ℕ) t ↦ Ya 0 t ω) +
          (fun k t ↦ ∑ n ∈ Finset.range k, (Ya (n + 1) t ω - Ya n t ω)) =
        fun k t ↦ Ya k t ω := by
      ext k t
      dsimp only [Pi.add_apply]
      rw [Finset.sum_range_sub (fun n ↦ Ya n t ω)]
      ring
    have heq_lim :
        (fun (t : ℝ≥0) ↦ Ya 0 t ω) + (fun t ↦ ∑' n : ℕ, (Ya (n + 1) t ω - Ya n t ω)) =
        fun t ↦ Y t ω := by
      ext t
      dsimp only [Pi.add_apply]
      exact (ite_eq_right_iff.mpr fun h ↦ (hω h).elim).symm
    rwa [heq_partial, heq_lim] at ht_shift
  have hY_tendsto : ∀ ω, ω ∉ N → ∀ t : ℝ≥0,
      Tendsto (fun k ↦ Ya k t ω) atTop (𝓝 (Y t ω)) := by
    intro ω hω t
    obtain ⟨T, hT⟩ := exists_nat_ge (t : ℝ)
    have ht_mem : t ∈ Set.Icc (0 : ℝ≥0) (T : ℝ≥0) :=
      ⟨zero_le, by exact_mod_cast hT⟩
    exact (h_unif ω hω T).tendsto_at ht_mem
  have hY_cont : ∀ ω, Continuous (fun t ↦ Y t ω) := by
    intro ω
    by_cases hω : ω ∈ N
    · have heq : (fun t ↦ Y t ω) = fun _ ↦ (1 / 2 : ℝ) := by
        ext t; exact ite_eq_left_iff.mpr fun h ↦ (h hω).elim
      rw [heq]
      exact continuous_const
    · rw [continuous_iff_continuousAt]
      intro t
      obtain ⟨T, hT⟩ := exists_nat_gt (t : ℝ)
      have hT_nn : t < (T : ℝ≥0) := by exact_mod_cast hT
      have hconOn : ContinuousOn (fun s ↦ Y s ω) (Set.Icc 0 (T : ℝ≥0)) :=
        (h_unif ω hω T).continuousOn ((Filter.Eventually.of_forall (f := (atTop : Filter ℕ))
          fun k ↦ (wfApproxY_continuous hNull hW hcW k ω).continuousOn).frequently)
      have hnhds : Set.Icc (0 : ℝ≥0) (T : ℝ≥0) ∈ 𝓝 t := by
        refine mem_nhds_iff.mpr ⟨Set.Iio (T : ℝ≥0), fun s hs ↦ ⟨zero_le, hs.le⟩,
          isOpen_Iio, hT_nn⟩
      exact hconOn.continuousAt hnhds
  have hY_ad : Adapted ℱ Y := by
    intro t
    let F : ℕ → Ω → ℝ := fun k ω ↦ if ω ∈ N then 1 / 2 else Ya k t ω
    have hF_meas (k : ℕ) : Measurable[ℱ t] (F k) :=
      Measurable.ite (hN_filt t) measurable_const
        (wfApproxY_stronglyAdapted hNull hW hcW k t).measurable
    have hF_lim : Tendsto F atTop (𝓝 (Y t)) := by
      rw [tendsto_pi_nhds]
      intro ω
      by_cases hω : ω ∈ N
      · simp only [F, Y, ite_eq_left_iff.mpr fun h ↦ (h hω).elim]
        exact tendsto_const_nhds
      · have heq : (fun k ↦ F k ω) = fun k ↦ Ya k t ω := by
          ext k; exact ite_eq_right_iff.mpr fun h ↦ (hω h).elim
        rw [heq]
        exact hY_tendsto ω hω t
    exact @measurable_of_tendsto_metrizable Ω ℝ (ℱ t) _ _ _ _ F (Y t) hF_meas hF_lim
  have hY_mem : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro t ω
    by_cases hω : ω ∈ N
    · have heq : Y t ω = 1 / 2 := ite_eq_left_iff.mpr fun h ↦ (h hω).elim
      rw [heq]
      constructor <;> norm_num
    · exact isClosed_Icc.mem_of_tendsto (hY_tendsto ω hω t)
        (Eventually.of_forall fun k ↦ wfApproxY_mem_Icc_zero_one hNull hW hcW k t ω)
  have hY_zero : ∀ ω, Y 0 ω = 1 / 2 := by
    intro ω
    by_cases hω : ω ∈ N
    · exact ite_eq_left_iff.mpr fun h ↦ (h hω).elim
    · have hY0k (k : ℕ) : Ya k 0 ω = 1 / 2 := wfApproxY_zero hNull hW hcW k ω
      have heq : (fun n ↦ Ya (n + 1) 0 ω - Ya n 0 ω) = fun _ ↦ 0 := by
        ext n
        rw [hY0k (n + 1), hY0k n, sub_self]
      have hY0 : Y 0 ω = Ya 0 0 ω + ∑' n : ℕ, (Ya (n + 1) 0 ω - Ya n 0 ω) :=
        ite_eq_right_iff.mpr fun h ↦ (hω h).elim
      rw [hY0, heq, tsum_zero, add_zero, hY0k 0]
  let σ_lim : ℝ≥0 → Ω → ℝ := fun s ω ↦ Real.sqrt (Y s ω * (1 - Y s ω))
  have hσ_lim_sa : StronglyAdapted ℱ σ_lim := fun t ↦
    (Real.continuous_sqrt.comp
      (continuous_id.mul (continuous_const.sub continuous_id))).comp_stronglyMeasurable
      (hY_ad.stronglyAdapted t)
  have hσ_lim_cont : ∀ ω, Continuous (fun t ↦ σ_lim t ω) := fun ω ↦
    (Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id))).comp
      (hY_cont ω)
  have hσ_lim_bd : ∀ s ω, |σ_lim s ω| ≤ 1 / 2 := fun s ω ↦ by
    have hm := hY_mem s ω
    have hnn : 0 ≤ σ_lim s ω := Real.sqrt_nonneg _
    rw [abs_of_nonneg hnn]
    have hhalf : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp only [σ_lim]
    rw [hhalf]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Y s ω - 1 / 2)])
  have hσ_lim_bi : BrownianIntegrable ℱ P σ_lim :=
    brownianIntegrable_of_stronglyAdapted_cont_bound hσ_lim_sa hσ_lim_cont (1 / 2) hσ_lim_bd
  have hσ_tendsto : ∀ ω, ω ∉ N → ∀ s : ℝ≥0,
      Tendsto (fun n ↦ σa n s ω) atTop (𝓝 (σ_lim s ω)) := by
    intro ω hω s
    have hgood : (∀ T' : ℕ, Summable (fun n ↦ sSup ((fun t ↦ |Ya (n + 1) t ω - Ya n t ω|) ''
        Set.Icc 0 (T' : ℝ≥0)))) ∧ (∀ n m : ℕ, n ≤ m → τa n ω ≤ τa m ω) := by
      by_contra hbad
      exact hω (hEN hbad)
    by_cases hex : ∃ n₀ : ℕ, (s : WithTop ℝ≥0) ≤ τa n₀ ω
    · obtain ⟨n₀, hn₀⟩ := hex
      have h_ult : (fun n ↦ σa n s ω) =ᶠ[atTop]
          fun n ↦ Real.sqrt (Ya n s ω * (1 - Ya n s ω)) := by
        filter_upwards [eventually_ge_atTop n₀] with n hn
        have hsn : (s : WithTop ℝ≥0) ≤ τa n ω := hn₀.trans (hgood.2 n₀ n hn)
        dsimp only [σa, wfApproxSigma]
        exact ite_eq_left_iff.mpr fun h ↦ (h hsn).elim
      have ht_sqrt : Tendsto (fun n ↦ Real.sqrt (Ya n s ω * (1 - Ya n s ω))) atTop
          (𝓝 (σ_lim s ω)) :=
        (Real.continuous_sqrt.comp
          (continuous_id.mul (continuous_const.sub continuous_id))).continuousAt.tendsto.comp
          (hY_tendsto ω hω s)
      exact ht_sqrt.congr' h_ult.symm
    · push Not at hex
      have hσ0 : ∀ n : ℕ, σa n s ω = 0 := fun n ↦ by
        dsimp only [σa, wfApproxSigma]
        exact ite_eq_right_iff.mpr fun h ↦ ((hex n).not_ge h).elim
      have hprod_eq : ∀ n : ℕ, Ya n s ω * (1 - Ya n s ω) = wfEps n * (1 - wfEps n) := by
        intro n
        have hlt := hex n
        have hfin : τa n ω ≠ ⊤ := ne_top_of_lt hlt
        obtain ⟨u, hu_eq, _, hu_mem⟩ :=
          (isClosed_Iic_union_Ici (wfEps n) (1 - wfEps n)).exists_hittingAfter_eq
            ((wfApproxZ_spec hNull hW hcW n).2.1 ω) hfin
        have hτu : τa n ω = u := hu_eq
        have hYa_eq : Ya n s ω = wfApproxZ hNull hW hcW n u ω := by
          dsimp only [Ya, wfApproxY]
          rw [stoppedProcess_eq_of_ge hlt.le]
          have hun : (τa n ω).untopA = u := by rw [hτu]; rfl
          rw [hun]
        have hYa_icc : Ya n s ω ∈ Set.Icc (wfEps n) (1 - wfEps n) :=
          wfApproxY_mem_Icc hNull hW hcW n s ω
        rw [hYa_eq] at hYa_icc ⊢
        rcases hu_mem with hle | hge
        · rw [le_antisymm hle hYa_icc.1]
        · rw [le_antisymm hYa_icc.2 hge]; ring
      have ht_prod : Tendsto (fun n ↦ Ya n s ω * (1 - Ya n s ω)) atTop
          (𝓝 (Y s ω * (1 - Y s ω))) :=
        (hY_tendsto ω hω s).mul (tendsto_const_nhds.sub (hY_tendsto ω hω s))
      have ht_eps : Tendsto (fun n ↦ wfEps n * (1 - wfEps n)) atTop (𝓝 (0 : ℝ)) := by
        simpa only [mul_one, sub_zero] using
          wfEps_tendsto.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub wfEps_tendsto)
      have ht_eps' : Tendsto (fun n ↦ Ya n s ω * (1 - Ya n s ω)) atTop (𝓝 (0 : ℝ)) := by
        simpa only [hprod_eq] using ht_eps
      have hY_prod_0 : Y s ω * (1 - Y s ω) = 0 := tendsto_nhds_unique ht_prod ht_eps'
      have hσ_lim_0 : σ_lim s ω = 0 := by simp [σ_lim, hY_prod_0]
      simp_rw [hσ0, hσ_lim_0]
      exact tendsto_const_nhds
  have hY_ito : IsBrownianItoProcess hW (fun _ ↦ (1 / 2 : ℝ)) (fun _ _ ↦ (0 : ℝ)) σ_lim Y := by
    refine isBrownianItoProcess_iff.mpr ⟨stronglyMeasurable_const, memLp_const _,
      brownianIntegrable_zero, hσ_lim_bi, hY_ad.stronglyAdapted, .of_forall hY_cont, fun T ↦ ?_⟩
    let f : ℕ → Ω → ℝ := fun n ω ↦ 1 / 2 + hW.itoIntegral (σa n) T ω
    have hf_lp (n : ℕ) : MemLp (f n) 2 P :=
      (memLp_const (1 / 2 : ℝ)).add (hW.memLp_itoIntegral hcW
        (wfApproxY_isBrownianItoProcess hNull hW hcW n).brownianIntegrable_diffusion T)
    have hYT_lp : MemLp (Y T) 2 P := MemLp.of_bound
      ((hY_ad.stronglyAdapted T).mono (ℱ.le T)).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
        have hm := hY_mem T ω; rw [Real.norm_of_nonneg hm.1]; exact hm.2)
    let g₂ : Ω → ℝ := fun ω ↦ 1 / 2 + hW.itoIntegral σ_lim T ω
    have hg₂_lp : MemLp g₂ 2 P :=
      (memLp_const (1 / 2 : ℝ)).add (hW.memLp_itoIntegral hcW hσ_lim_bi T)
    have ht1 : Tendsto (fun n ↦ eLpNorm (f n - Y T) 2 P) atTop (𝓝 0) := by
      have hsq_tendsto : Tendsto (fun n ↦ ∫ ω, (Ya n T ω - Y T ω) ^ 2 ∂P) atTop (𝓝 0) := by
        have hF_meas (n : ℕ) : AEStronglyMeasurable (fun ω ↦ (Ya n T ω - Y T ω) ^ 2) P :=
          (((wfApproxY_stronglyAdapted hNull hW hcW n T).mono (ℱ.le T)).sub
            ((hY_ad.stronglyAdapted T).mono (ℱ.le T))).aestronglyMeasurable.pow 2
        have hF_bd (n : ℕ) : ∀ᵐ ω ∂P, ‖(Ya n T ω - Y T ω) ^ 2‖ ≤ (1 : ℝ) :=
          .of_forall fun ω ↦ by
            have h1 := wfApproxY_mem_Icc_zero_one hNull hW hcW n T ω
            have h2 := hY_mem T ω
            have habs : |Ya n T ω - Y T ω| ≤ 1 :=
              abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            calc (Ya n T ω - Y T ω) ^ 2 = |Ya n T ω - Y T ω| ^ 2 := (sq_abs _).symm
              _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
              _ = 1 := one_pow 2
        have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (Ya n T ω - Y T ω) ^ 2) atTop (𝓝 (0 : ℝ)) := by
          filter_upwards [hNc] with ω hω
          simpa only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
            ((hY_tendsto ω hω T).sub (tendsto_const_nhds (x := Y T ω))).pow 2
        simpa only [integral_zero] using
          tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hF_meas
            (integrable_const 1) hF_bd hF_lim
      have heq_norm (n : ℕ) : eLpNorm (f n - Y T) 2 P =
          ENNReal.ofReal (Real.sqrt (∫ ω, (Ya n T ω - Y T ω) ^ 2 ∂P)) := by
        have hae_fn : f n =ᵐ[P] Ya n T := by
          have hdec := (wfApproxY_isBrownianItoProcess hNull hW hcW n).ae_eq_decomp T
          filter_upwards [hdec] with ω hω
          have hω' : Ya n T ω = 1 / 2 + (∫ s, (0 : ℝ) ∂timeMeasure T) +
              hW.itoIntegral (σa n) T ω := hω
          rw [integral_zero, add_zero] at hω'
          exact hω'.symm
        have hdiff_ae : f n - Y T =ᵐ[P] fun ω ↦ Ya n T ω - Y T ω :=
          hae_fn.mono fun ω hω ↦ by dsimp only [Pi.sub_apply]; rw [hω]
        have hYa_lp : MemLp (fun ω ↦ Ya n T ω - Y T ω) 2 P :=
          ((wfApproxY_isBrownianItoProcess hNull hW hcW n).memLp hcW T).sub hYT_lp
        rw [eLpNorm_congr_ae hdiff_ae, eLpNorm_two_eq_ofReal_sqrt_integral_sq hYa_lp]
      simp_rw [heq_norm]
      have hsqrt_t : Tendsto (fun n ↦ Real.sqrt (∫ ω, (Ya n T ω - Y T ω) ^ 2 ∂P))
          atTop (𝓝 0) := by
        have hc := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tendsto
        rw [Real.sqrt_zero] at hc
        exact hc
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hsqrt_t
    have ht2 : Tendsto (fun n ↦ eLpNorm (f n - g₂) 2 P) atTop (𝓝 0) := by
      have hsq_tendsto : Tendsto (fun n ↦
          ∫ p : ℝ≥0 × Ω, (σa n p.1 p.2 - σ_lim p.1 p.2) ^ 2 ∂((timeMeasure T).prod P))
          atTop (𝓝 0) := by
        have hF_meas (n : ℕ) : AEStronglyMeasurable
            (fun p : ℝ≥0 × Ω ↦ (σa n p.1 p.2 - σ_lim p.1 p.2) ^ 2) ((timeMeasure T).prod P) :=
          have hσn_bi :=
            (wfApproxY_isBrownianItoProcess hNull hW hcW n).brownianIntegrable_diffusion
          ((hσn_bi.isStronglyPredictable.mono ℱ.predictable_le_prod).sub
            (hσ_lim_bi.isStronglyPredictable.mono ℱ.predictable_le_prod)).aestronglyMeasurable.pow
            2
        have hF_bd (n : ℕ) : ∀ᵐ p ∂((timeMeasure T).prod P),
            ‖(σa n p.1 p.2 - σ_lim p.1 p.2) ^ 2‖ ≤ (1 : ℝ) := .of_forall fun p ↦ by
          have h1 : |σa n p.1 p.2| ≤ 1 / 2 := by
            dsimp only [σa, wfApproxSigma]
            split_ifs
            · have hm := wfApproxY_mem_Icc_zero_one hNull hW hcW n p.1 p.2
              rw [abs_of_nonneg (Real.sqrt_nonneg _),
                show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
                  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
              exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Ya n p.1 p.2 - 1 / 2)])
            · norm_num
          have h2 := hσ_lim_bd p.1 p.2
          have habs : |σa n p.1 p.2 - σ_lim p.1 p.2| ≤ 1 :=
            (abs_sub _ _).trans (by linarith)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          calc (σa n p.1 p.2 - σ_lim p.1 p.2) ^ 2 =
              |σa n p.1 p.2 - σ_lim p.1 p.2| ^ 2 := (sq_abs _).symm
            _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ = 1 := one_pow 2
        have hF_lim : ∀ᵐ p ∂((timeMeasure T).prod P),
            Tendsto (fun n ↦ (σa n p.1 p.2 - σ_lim p.1 p.2) ^ 2) atTop (𝓝 (0 : ℝ)) := by
          filter_upwards [Measure.quasiMeasurePreserving_snd.ae hNc] with p hp
          simpa only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
            ((hσ_tendsto p.2 hp p.1).sub (tendsto_const_nhds (x := σ_lim p.1 p.2))).pow 2
        simpa only [integral_zero] using
          tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hF_meas
            (integrable_const 1) hF_bd hF_lim
      have heq_norm (n : ℕ) : eLpNorm (f n - g₂) 2 P =
          ENNReal.ofReal (Real.sqrt
            (∫ p : ℝ≥0 × Ω, (σa n p.1 p.2 - σ_lim p.1 p.2) ^ 2 ∂((timeMeasure T).prod P))) := by
        have hbi_n := (wfApproxY_isBrownianItoProcess hNull hW hcW n).brownianIntegrable_diffusion
        have hdiff_sub : f n - g₂ =ᵐ[P] hW.itoIntegral (σa n - σ_lim) T := by
          have hind := (hW.itoIntegral_sub_indist hcW hbi_n hσ_lim_bi).ae_eq_eval T
          filter_upwards [hind] with ω hω
          have h1 : f n ω - g₂ ω = hW.itoIntegral (σa n) T ω - hW.itoIntegral σ_lim T ω := by
            dsimp only [f, g₂, Pi.sub_apply]; ring
          exact h1.trans hω.symm
        have h_lp : MemLp (hW.itoIntegral (σa n - σ_lim) T) 2 P :=
          hW.memLp_itoIntegral hcW (hbi_n.sub hσ_lim_bi) T
        rw [eLpNorm_congr_ae hdiff_sub, eLpNorm_two_eq_ofReal_sqrt_integral_sq h_lp,
          hW.integral_sq_itoIntegral hcW (hbi_n.sub hσ_lim_bi) T]
        rfl
      simp_rw [heq_norm]
      have hsqrt_t : Tendsto (fun n ↦ Real.sqrt
          (∫ p : ℝ≥0 × Ω, (σa n p.1 p.2 - σ_lim p.1 p.2) ^ 2 ∂((timeMeasure T).prod P)))
          atTop (𝓝 0) := by
        have hc := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tendsto
        rw [Real.sqrt_zero] at hc
        exact hc
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hsqrt_t
    have hae_fin := ae_eq_of_tendsto_eLpNorm_two hf_lp hYT_lp hg₂_lp ht1 ht2
    filter_upwards [hae_fin] with ω hω
    simpa only [g₂, integral_zero, add_zero] using hω
  have hnonconst : ∃ t : ℝ≥0, ∃ ω : Ω, Y t ω ≠ 1 / 2 := by
    by_contra hconst
    push Not at hconst
    have hY_eq_half : ∀ t ω, Y t ω = 1 / 2 := hconst
    let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ Y t ω - 1 / 2
    have hD_ito : IsBrownianItoProcess hW (fun _ ↦ 0) (fun _ _ ↦ 0) σ_lim D := by
      have hsub := isBrownianItoProcess_sub_same_init hcW hY_ito
        (isBrownianItoProcess_const (hW := hW) hcW (1 / 2 : ℝ))
      have hs0 : (fun s ω ↦ σ_lim s ω - 0) = σ_lim := by ext _ _; simp
      rwa [hs0] at hsub
    have hmul := hD_ito.integral_mul_eq hcW hD_ito 1
    have hlhs : ∫ ω, D 1 ω * D 1 ω ∂P = 0 := by
      simp [D, hY_eq_half 1]
    have hσ_val : ∀ s ω, σ_lim s ω = 1 / 2 := fun s ω ↦ by
      dsimp only [σ_lim]
      rw [hY_eq_half s ω, show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hrhs : ∫ p : ℝ≥0 × Ω,
        D p.1 p.2 * 0 + 0 * D p.1 p.2 + σ_lim p.1 p.2 * σ_lim p.1 p.2
        ∂((timeMeasure 1).prod P) = 1 / 4 := by
      have heq : (fun p : ℝ≥0 × Ω ↦
          D p.1 p.2 * 0 + 0 * D p.1 p.2 + σ_lim p.1 p.2 * σ_lim p.1 p.2) =
          fun _ ↦ (1 / 4 : ℝ) := by
        ext p
        simp only [mul_zero, zero_mul, add_zero, zero_add, hσ_val p.1 p.2]
        norm_num
      rw [heq, integral_const, smul_eq_mul, Measure.real_def, ← Set.univ_prod_univ,
        Measure.prod_prod, timeMeasure_univ, measure_univ, mul_one, ENNReal.coe_toReal,
        NNReal.coe_one, one_mul]
    have h0' : ∫ (_ : Ω), (0 : ℝ) * 0 ∂P = 0 := by simp
    rw [hlhs, h0', zero_add, hrhs] at hmul
    norm_num at hmul
  exact ⟨Y, hY_ad, hY_cont, hY_mem, hY_zero, hY_ito, hnonconst⟩

theorem exists_wrightFisher_half_itoProcess {ι : Type*} [Fintype ι] (e₀ : ι) :
    let Ω := ι → ℕ → C(unitInterval, ℝ)
    let P := piGluedWienerMeasure ι
    let B := piGluedWienerProcess ι
    let ℱ₀ := Filtration.natural (fun u ω (i : ι) ↦ B i u ω) fun u ↦
      (Measurable.of_eval fun i ↦
        (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
    let ℱ := ℱ₀.ambientNullAugmentation P
    ∃ (hB : IsFilteredIndepPreBrownian ℱ B P) (Y : ℝ≥0 → Ω → ℝ),
      (∀ᵐ ω ∂P, ∀ i : ι, Continuous (fun t ↦ B i t ω)) ∧
      Adapted ℱ Y ∧
      (∀ ω, Continuous (fun t ↦ Y t ω)) ∧
      (∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ ω, Y 0 ω = 1 / 2) ∧
      IsBrownianItoProcess (hB.coord_isFilteredPreBrownianReal e₀)
        (fun _ ↦ (1 / 2 : ℝ)) (fun _ _ ↦ (0 : ℝ))
        (fun s ω ↦ Real.sqrt (Y s ω * (1 - Y s ω))) Y ∧
      ∃ t : ℝ≥0, ∃ ω : Ω, Y t ω ≠ 1 / 2 := by
  intro Ω P B ℱ₀ ℱ
  have hB : IsFilteredIndepPreBrownian ℱ B P :=
    (isFilteredIndepPreBrownian_piGluedWienerProcess ι).ambientNullAugmentation
  have hcB : ∀ᵐ ω ∂P, ∀ i : ι, Continuous (fun t ↦ B i t ω) :=
    .of_forall fun ω i ↦ by
      dsimp only [B]
      simp_rw [piGluedWienerProcess_apply]
      exact continuous_gluedWienerProcess (ω i)
  have hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ B e₀ t ω) := hcB.mono fun _ h ↦ h e₀
  have hNull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s :=
    fun s hs hP ↦ ℱ₀.measurableSet_ambientNullAugmentation_of_null P 0 hs hP
  obtain ⟨Y, hY_ad, hY_cont, hY_mem, hY_zero, hY_ito, hnonconst⟩ :=
    exists_wrightFisher_of_filteredPreBrownian hNull
      (hB.coord_isFilteredPreBrownianReal e₀) hcW
  exact ⟨hB, Y, hcB, hY_ad, hY_cont, hY_mem, hY_zero, hY_ito, hnonconst⟩

end

end Papers.arxiv_2412_14777
