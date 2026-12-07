module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Valdeira, João Xavier, Cláudia
   Soares, Yuejie Chi, "Communication-efficient Vertical Federated Learning via Compressed Error
   Feedback", arXiv:2406.14420 (v3), https://arxiv.org/abs/2406.14420. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14420.Filtration

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Measurability and Inductive $L^2(\mathbb{P})$ Regularity of EF-VFL Trajectories

Borel strong measurability and $L^2(\mathbb{P})$ integrability of public-label and private-label
surrogate gradients, objective values, compression distortions, and inductively generated EF-VFL
iterates $(\bm{x}^t, \bm{G}^t)$ (`arXiv:2406.14420v3`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2406.14420».HasBoundedTensorDeriv.continuous`,
  `Papers.«arxiv-2406.14420».HasBoundedTensorDeriv.memLp_two_comp`: continuity and $L^2(\mathbb{P})$
  composition stability for maps with bounded third-order tensor derivatives.
* `Papers.«arxiv-2406.14420».stronglyMeasurable_surrogateGrad_comp`,
  `Papers.«arxiv-2406.14420».stronglyMeasurable_privateSurrogateGrad_comp`,
  `Papers.«arxiv-2406.14420».memLp_surrogateGrad_comp`,
  `Papers.«arxiv-2406.14420».memLp_privateSurrogateGrad_comp`,
  `Papers.«arxiv-2406.14420».integrable_obj_and_memLp_grad_of_smooth`: strong measurability and
  $L^2(\mathbb{P})$ / $L^1(\mathbb{P})$ regularity of surrogate gradients and smooth objectives.
* `Papers.«arxiv-2406.14420».efvflTraj_stronglyMeasurable_and_memLp`,
  `Papers.«arxiv-2406.14420».efvflSigma_le`, `Papers.«arxiv-2406.14420».efvflPostStepSigma_le`,
  `Papers.«arxiv-2406.14420».integrable_totalDistortion_of_memLp`,
  `Papers.«arxiv-2406.14420».integrable_totalDistortion_efvfl`,
  `Papers.«arxiv-2406.14420».integral_totalDistortion_zero_of_alpha_one`: inductive trajectory
  regularity, sub-$\sigma$-algebra bounds, distortion integrability, and uncompressed initial
  distortion vanishing.

## Source correspondence

* `training_method.tex:43-65, 146-185` (`\label{eq:grad_surrogate}`, `\label{alg:efvfl}`,
  `\label{eq:private_label_surrogate}`, `\label{alg:efvfl_private_labels}`):
  `stronglyMeasurable_surrogateGrad_comp`, `stronglyMeasurable_privateSurrogateGrad_comp`,
  `memLp_surrogateGrad_comp`, `memLp_privateSurrogateGrad_comp`,
  `efvflTraj_stronglyMeasurable_and_memLp`.
* `convergence_guarantees.tex:8-45, 110-114`, `proof.tex:51-66`:
  `efvflSigma_le`, `efvflPostStepSigma_le`, `integrable_obj_and_memLp_grad_of_smooth`,
  `integrable_totalDistortion_of_memLp`, `integrable_totalDistortion_efvfl`,
  `integral_totalDistortion_zero_of_alpha_one`.
-/

public section

namespace Papers.arxiv_2406_14420

open Filter MeasureTheory Metric Set Topology WithLp
open scoped RealInnerProductSpace ENNReal

section TrajectoryRegularity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {K N : ℕ} {d E : Fin (K + 1) → ℕ}

private lemma stronglyMeasurable_toLp_pi {ι : Type*} [Finite ι] {𝒢 : MeasurableSpace Ω}
    {X : ι → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    {f : ∀ i, Ω → X i} (hf : ∀ i, StronglyMeasurable[𝒢] (f i)) :
    StronglyMeasurable[𝒢] (fun ω ↦ WithLp.toLp 2 fun i ↦ f i ω) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : MeasurableSpace Ω := 𝒢
  refine Measurable.stronglyMeasurable ?_
  exact (WithLp.measurable_toLp 2 (∀ i, X i)).comp
    (measurable_pi_iff.mpr fun i ↦ stronglyMeasurable_iff_measurable.mp (hf i))

private lemma stronglyMeasurable_coord_piLp {ι : Type*} [Finite ι] {𝒢 : MeasurableSpace Ω}
    {X : ι → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    {f : Ω → PiLp 2 X} (hf : StronglyMeasurable[𝒢] f) (i : ι) :
    StronglyMeasurable[𝒢] (fun ω ↦ f ω i) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  exact (PiLp.proj (𝕜 := ℝ) 2 X i).continuous.comp_stronglyMeasurable hf

private lemma memLp_two_toLp_pi {ι : Type*} [Fintype ι] {ℙ : Measure[mΩ] Ω}
    {X : ι → Type*} [∀ i, NormedAddCommGroup (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [∀ i, SecondCountableTopology (X i)]
    {f : ∀ i, Ω → X i} (hf_sm : ∀ i, StronglyMeasurable[mΩ] (f i))
    (hf_mem : ∀ i, MemLp (f i) 2 ℙ) :
    MemLp (fun ω ↦ WithLp.toLp 2 fun i ↦ f i ω) 2 ℙ := by
  have hsm : StronglyMeasurable[mΩ] (fun ω ↦ WithLp.toLp 2 fun i ↦ f i ω) :=
    stronglyMeasurable_toLp_pi hf_sm
  rw [memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable]
  have heq : (fun ω ↦ ‖(WithLp.toLp 2 fun i ↦ f i ω : PiLp 2 X)‖ ^ 2) =
      fun ω ↦ ∑ i : ι, ‖f i ω‖ ^ 2 := by
    ext ω
    exact PiLp.norm_sq_eq_of_L2 X (WithLp.toLp 2 fun i ↦ f i ω)
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (memLp_two_iff_integrable_sq_norm (hf_sm i).aestronglyMeasurable).mp (hf_mem i)

private lemma memLp_two_coord_piLp {ι : Type*} [Fintype ι] {ℙ : Measure[mΩ] Ω}
    {X : ι → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    {f : Ω → PiLp 2 X} (hf : MemLp f 2 ℙ) (i : ι) :
    MemLp (fun ω ↦ f ω i) 2 ℙ :=
  hf.continuousLinearMap_comp (PiLp.proj (𝕜 := ℝ) 2 X i)

/-- Every map satisfying `HasBoundedTensorDeriv` is globally continuous. -/
theorem HasBoundedTensorDeriv.continuous {p₁ p₂ p₃ : ℕ}
    {F : EuclideanSpace ℝ (Fin p₁) → EuclideanSpace ℝ (Fin p₂ × Fin p₃)}
    {DF : EuclideanSpace ℝ (Fin p₁) →
      (EuclideanSpace ℝ (Fin p₁) →L[ℝ] EuclideanSpace ℝ (Fin p₂ × Fin p₃))}
    {H_bound : ℝ} (hF : HasBoundedTensorDeriv F DF H_bound) :
    Continuous F := by
  have hdiff : Differentiable ℝ F := fun x ↦ (hF.hasFDerivAt x).differentiableAt
  exact hdiff.continuous

/-- Composing a map satisfying `HasBoundedTensorDeriv` with an $L^2(\mathbb{P})$ random vector on a
finite measure space preserves $L^2(\mathbb{P})$ membership. -/
theorem HasBoundedTensorDeriv.memLp_two_comp {ℙ : Measure[mΩ] Ω} [IsFiniteMeasure ℙ]
    {p₁ p₂ p₃ : ℕ}
    {F : EuclideanSpace ℝ (Fin p₁) → EuclideanSpace ℝ (Fin p₂ × Fin p₃)}
    {DF : EuclideanSpace ℝ (Fin p₁) →
      (EuclideanSpace ℝ (Fin p₁) →L[ℝ] EuclideanSpace ℝ (Fin p₂ × Fin p₃))}
    {H_bound : ℝ}
    (hF : HasBoundedTensorDeriv F DF H_bound)
    {u : Ω → EuclideanSpace ℝ (Fin p₁)}
    (hu_sm : StronglyMeasurable[mΩ] u) (hu_mem : MemLp u 2 ℙ) :
    MemLp (fun ω ↦ F (u ω)) 2 ℙ := by
  have hsm : StronglyMeasurable[mΩ] (fun ω ↦ F (u ω)) :=
    hF.continuous.comp_stronglyMeasurable hu_sm
  have hdom_mem : MemLp (fun ω ↦ H_bound • u ω) 2 ℙ := hu_mem.const_smul H_bound
  have hsub_mem : MemLp (fun ω ↦ F (u ω) - F 0) 2 ℙ := by
    refine hdom_mem.of_le (hsm.sub stronglyMeasurable_const).aestronglyMeasurable ?_
    refine ae_of_all _ fun ω ↦ ?_
    simpa [norm_smul, Real.norm_of_nonneg hF.nonneg] using hF.norm_sub_le (u ω) 0
  have hadd : (fun ω ↦ F (u ω)) = fun ω ↦ (F (u ω) - F 0) + F 0 := by
    funext ω
    exact (sub_add_cancel (F (u ω)) (F 0)).symm
  rw [hadd]
  exact hsub_mem.add (memLp_const (F 0))

private lemma measurable_deriv_apply_coord {p₁ p₂ p₃ : ℕ}
    {F : EuclideanSpace ℝ (Fin p₁) → EuclideanSpace ℝ (Fin p₂ × Fin p₃)}
    {DF : EuclideanSpace ℝ (Fin p₁) →
      (EuclideanSpace ℝ (Fin p₁) →L[ℝ] EuclideanSpace ℝ (Fin p₂ × Fin p₃))}
    {H_bound : ℝ} (hF : HasBoundedTensorDeriv F DF H_bound)
    (m : Fin p₁) (ij : Fin p₂ × Fin p₃) :
    Measurable (fun x : EuclideanSpace ℝ (Fin p₁) ↦
      DF x (EuclideanSpace.single m 1) ij) := by
  let pr : EuclideanSpace ℝ (Fin p₂ × Fin p₃) →L[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin p₂ × Fin p₃ ↦ ℝ) ij
  let em : EuclideanSpace ℝ (Fin p₁) := EuclideanSpace.single m (1 : ℝ)
  let fn : ℕ → EuclideanSpace ℝ (Fin p₁) → ℝ := fun n x ↦
    ((n + 1 : ℝ)) * (pr (F (x + ((n + 1 : ℝ))⁻¹ • em)) - pr (F x))
  have hfn_meas : ∀ n : ℕ, Measurable (fn n) := by
    intro n
    have hcont : Continuous (fn n) := by
      refine continuous_const.mul (Continuous.sub ?_ ?_)
      · exact pr.continuous.comp (hF.continuous.comp (continuous_id.add continuous_const))
      · exact pr.continuous.comp hF.continuous
    exact hcont.measurable
  refine measurable_of_tendsto_metrizable hfn_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
  have hd : HasFDerivAt (fun y ↦ pr (F y)) (pr.comp (DF x)) x :=
    ContinuousLinearMap.hasFDerivAt pr |>.comp x (hF.hasFDerivAt x)
  have ho := hd.isLittleO
  have htn_pos : ∀ n : ℕ, (0 : ℝ) < ((n + 1 : ℝ))⁻¹ := fun n ↦ by positivity
  have htn_tendsto : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hy_tendsto : Tendsto (fun n : ℕ ↦ x + ((n + 1 : ℝ))⁻¹ • em) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add (htn_tendsto.smul_const em)
  have ho_seq := ho.comp_tendsto hy_tendsto
  have hdiv : Tendsto
      (fun n : ℕ ↦
        ((n + 1 : ℝ)) *
          (pr (F (x + ((n + 1 : ℝ))⁻¹ • em)) - pr (F x) -
            (pr.comp (DF x)) (x + ((n + 1 : ℝ))⁻¹ • em - x)))
      atTop (𝓝 0) := by
    rw [Asymptotics.isLittleO_iff] at ho_seq
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hε_pos : 0 < ε / (‖em‖ + 1) := div_pos hε (by positivity)
    filter_upwards [ho_seq hε_pos] with n hn
    have hpos := htn_pos n
    have hne : ((n + 1 : ℝ)) ≠ 0 := by positivity
    rw [Real.dist_0_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ))]
    have hnorm_rhs : ‖x + ((n + 1 : ℝ))⁻¹ • em - x‖ = ((n + 1 : ℝ))⁻¹ * ‖em‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hpos.le]
    simp only [Function.comp_apply, Real.norm_eq_abs, hnorm_rhs] at hn
    have hmul : (n + 1 : ℝ) * |pr (F (x + ((n + 1 : ℝ))⁻¹ • em)) - pr (F x) -
        (pr.comp (DF x)) (x + ((n + 1 : ℝ))⁻¹ • em - x)| ≤
        (ε / (‖em‖ + 1)) * ‖em‖ := by
      have := mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))
      have hrhs_eq :
          (n + 1 : ℝ) * (ε / (‖em‖ + 1) * (((n + 1 : ℝ))⁻¹ * ‖em‖)) =
            (ε / (‖em‖ + 1)) * ‖em‖ := by
        field_simp [hne]
      linarith
    have hlt : (ε / (‖em‖ + 1)) * ‖em‖ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      linarith [norm_nonneg em]
    exact lt_of_le_of_lt hmul hlt
  have hadd := hdiv.add (tendsto_const_nhds (x := DF x em ij))
  rw [zero_add] at hadd
  refine hadd.congr fun n ↦ ?_
  have hne : ((n + 1 : ℝ)) ≠ 0 := by positivity
  have hlin : (pr.comp (DF x)) (x + ((n + 1 : ℝ))⁻¹ • em - x) =
      ((n + 1 : ℝ))⁻¹ * DF x em ij := by
    rw [add_sub_cancel_left, map_smul, ContinuousLinearMap.comp_apply, smul_eq_mul]
    rfl
  rw [hlin]
  dsimp only [fn]
  field_simp [hne]
  ring

private lemma stronglyMeasurable_adjoint_comp {𝒢 : MeasurableSpace Ω} {p₁ p₂ p₃ : ℕ}
    {F : EuclideanSpace ℝ (Fin p₁) → EuclideanSpace ℝ (Fin p₂ × Fin p₃)}
    {DF : EuclideanSpace ℝ (Fin p₁) →
      (EuclideanSpace ℝ (Fin p₁) →L[ℝ] EuclideanSpace ℝ (Fin p₂ × Fin p₃))}
    {H_bound : ℝ} (hF : HasBoundedTensorDeriv F DF H_bound)
    {u : Ω → EuclideanSpace ℝ (Fin p₁)} {v : Ω → EuclideanSpace ℝ (Fin p₂ × Fin p₃)}
    (hu : StronglyMeasurable[𝒢] u) (hv : StronglyMeasurable[𝒢] v) :
    StronglyMeasurable[𝒢] (fun ω ↦ (DF (u ω)).adjoint (v ω)) := by
  have heq : (fun ω ↦ (DF (u ω)).adjoint (v ω)) =
      fun ω ↦ WithLp.toLp 2 fun m : Fin p₁ ↦
        ∑ i : Fin p₂, ∑ j : Fin p₃,
          v ω (i, j) * DF (u ω) (EuclideanSpace.single m 1) (i, j) := by
    ext ω m
    exact adjoint_apply_coord (DF (u ω)) (v ω) m
  rw [heq]
  refine stronglyMeasurable_toLp_pi fun m ↦ ?_
  let _ : MeasurableSpace Ω := 𝒢
  refine Measurable.stronglyMeasurable ?_
  refine Finset.univ.measurable_sum fun i _ ↦ ?_
  refine Finset.univ.measurable_sum fun j _ ↦ ?_
  have hv_ij : Measurable (fun ω ↦ v ω (i, j)) :=
    stronglyMeasurable_iff_measurable.mp <|
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin p₂ × Fin p₃ ↦ ℝ)
        (i, j)).continuous.comp_stronglyMeasurable hv
  have hDF_ij : Measurable (fun ω ↦ DF (u ω) (EuclideanSpace.single m 1) (i, j)) :=
    (measurable_deriv_apply_coord hF m (i, j)).comp (stronglyMeasurable_iff_measurable.mp hu)
  exact hv_ij.mul hDF_ij

private lemma stronglyMeasurable_surrogateInput_comp {𝒢 : MeasurableSpace Ω}
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {H_bound : ℝ}
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    {x : Ω → ParamSpace K d} {G : Ω → JointEmbed K N E}
    (hx : StronglyMeasurable[𝒢] x) (hG : StronglyMeasurable[𝒢] G) (k : Fin (K + 1)) :
    StronglyMeasurable[𝒢] (fun ω ↦ surrogateInput H (G ω) (x ω) k) := by
  have heq : (fun ω ↦ surrogateInput H (G ω) (x ω) k) =
      fun ω ↦ WithLp.toLp 2 fun j ↦ surrogateInput H (G ω) (x ω) k j := rfl
  rw [heq]
  refine stronglyMeasurable_toLp_pi fun j ↦ ?_
  by_cases hjk : j = k
  · subst hjk
    simp only [surrogateInput_same]
    exact (hH j).continuous.comp_stronglyMeasurable (stronglyMeasurable_coord_piLp hx j)
  · simp only [surrogateInput_ne H _ _ hjk]
    exact stronglyMeasurable_coord_piLp hG j

/-- Joint $\mathcal{G}$-strong measurability of `surrogateGrad H DH grad_Φ` composed with
$\mathcal{G}$-strongly measurable processes `(x, G)`. -/
theorem stronglyMeasurable_surrogateGrad_comp {𝒢 : MeasurableSpace Ω}
    {Φ : JointEmbed K N E → ℝ} {grad_Φ : JointEmbed K N E → JointEmbed K N E}
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {L_Φ H_bound : ℝ}
    (hΦ : TauCeti.HasLipschitzGrad L_Φ Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    {x : Ω → ParamSpace K d} {G : Ω → JointEmbed K N E}
    (hx : StronglyMeasurable[𝒢] x) (hG : StronglyMeasurable[𝒢] G) :
    StronglyMeasurable[𝒢] (fun ω ↦ surrogateGrad H DH grad_Φ (x ω) (G ω)) := by
  have heq : (fun ω ↦ surrogateGrad H DH grad_Φ (x ω) (G ω)) =
      fun ω ↦ WithLp.toLp 2 fun k ↦
        (DH k (x ω k)).adjoint (grad_Φ (surrogateInput H (G ω) (x ω) k) k) := by
    funext ω
    exact surrogateGrad_def H DH grad_Φ (x ω) (G ω)
  rw [heq]
  refine stronglyMeasurable_toLp_pi fun k ↦ ?_
  have hZ : StronglyMeasurable[𝒢] (fun ω ↦ surrogateInput H (G ω) (x ω) k) :=
    stronglyMeasurable_surrogateInput_comp H hH hx hG k
  have hgZ : StronglyMeasurable[𝒢] (fun ω ↦ grad_Φ (surrogateInput H (G ω) (x ω) k) k) :=
    stronglyMeasurable_coord_piLp (hΦ.continuous_grad.comp_stronglyMeasurable hZ) k
  exact stronglyMeasurable_adjoint_comp (hH k) (stronglyMeasurable_coord_piLp hx k) hgZ

/-- Joint $\mathcal{G}$-strong measurability of `privateSurrogateGrad H DH grad_Φ` composed with
$\mathcal{G}$-strongly measurable processes `(x, G)`. -/
theorem stronglyMeasurable_privateSurrogateGrad_comp {𝒢 : MeasurableSpace Ω}
    {Φ : JointEmbed K N E → ℝ} {grad_Φ : JointEmbed K N E → JointEmbed K N E}
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {L_Φ H_bound : ℝ}
    (hΦ : TauCeti.HasLipschitzGrad L_Φ Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    {x : Ω → ParamSpace K d} {G : Ω → JointEmbed K N E}
    (hx : StronglyMeasurable[𝒢] x) (hG : StronglyMeasurable[𝒢] G) :
    StronglyMeasurable[𝒢] (fun ω ↦ privateSurrogateGrad H DH grad_Φ (x ω) (G ω)) := by
  have heq : (fun ω ↦ privateSurrogateGrad H DH grad_Φ (x ω) (G ω)) =
      fun ω ↦ WithLp.toLp 2 fun k ↦
        (DH k (x ω k)).adjoint (grad_Φ (surrogateInput H (G ω) (x ω) 0) k) := by
    refine funext fun ω ↦ PiLp.ext fun k ↦ ?_
    simp [privateSurrogateGrad_apply, privateSurrogateInput_eq_surrogateInput_zero]
  rw [heq]
  refine stronglyMeasurable_toLp_pi fun k ↦ ?_
  have hZ : StronglyMeasurable[𝒢] (fun ω ↦ surrogateInput H (G ω) (x ω) 0) :=
    stronglyMeasurable_surrogateInput_comp H hH hx hG 0
  have hgZ : StronglyMeasurable[𝒢] (fun ω ↦ grad_Φ (surrogateInput H (G ω) (x ω) 0) k) :=
    stronglyMeasurable_coord_piLp (hΦ.continuous_grad.comp_stronglyMeasurable hZ) k
  exact stronglyMeasurable_adjoint_comp (hH k) (stronglyMeasurable_coord_piLp hx k) hgZ

private lemma memLp_two_lipschitzGrad_comp {ℙ : Measure[mΩ] Ω} [IsFiniteMeasure ℙ]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : ℝ} {f : V → ℝ} {grad_f : V → V}
    (hf : TauCeti.HasLipschitzGrad L f grad_f)
    {z : Ω → V} (hz_sm : StronglyMeasurable[mΩ] z) (hz_mem : MemLp z 2 ℙ) :
    MemLp (fun ω ↦ grad_f (z ω)) 2 ℙ := by
  have hsm : StronglyMeasurable[mΩ] (fun ω ↦ grad_f (z ω)) :=
    hf.continuous_grad.comp_stronglyMeasurable hz_sm
  have hdom : MemLp (fun ω ↦ L • z ω) 2 ℙ := hz_mem.const_smul L
  have hsub : MemLp (fun ω ↦ grad_f (z ω) - grad_f 0) 2 ℙ := by
    refine hdom.of_le (hsm.sub stronglyMeasurable_const).aestronglyMeasurable ?_
    refine ae_of_all _ fun ω ↦ ?_
    simpa [norm_smul, Real.norm_of_nonneg hf.nonneg] using hf.lipschitz (z ω) 0
  have hadd : (fun ω ↦ grad_f (z ω)) = fun ω ↦ (grad_f (z ω) - grad_f 0) + grad_f 0 := by
    funext ω
    exact (sub_add_cancel (grad_f (z ω)) (grad_f 0)).symm
  rw [hadd]
  exact hsub.add (memLp_const (grad_f 0))

/-- $L^2(\mathbb{P})$ membership of `surrogateGrad H DH grad_Φ` composed with $L^2(\mathbb{P})$
processes `(x, G)`. -/
theorem memLp_surrogateGrad_comp {ℙ : Measure[mΩ] Ω} [IsFiniteMeasure ℙ]
    {Φ : JointEmbed K N E → ℝ} {grad_Φ : JointEmbed K N E → JointEmbed K N E}
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {L_Φ H_bound : ℝ}
    (hΦ : TauCeti.HasLipschitzGrad L_Φ Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    {x : Ω → ParamSpace K d} {G : Ω → JointEmbed K N E}
    (hx_sm : StronglyMeasurable[mΩ] x) (hx_mem : MemLp x 2 ℙ)
    (hG_sm : StronglyMeasurable[mΩ] G) (hG_mem : MemLp G 2 ℙ) :
    MemLp (fun ω ↦ surrogateGrad H DH grad_Φ (x ω) (G ω)) 2 ℙ := by
  have hsm_all : StronglyMeasurable[mΩ] (fun ω ↦ surrogateGrad H DH grad_Φ (x ω) (G ω)) :=
    stronglyMeasurable_surrogateGrad_comp hΦ hH hx_sm hG_sm
  refine memLp_two_toLp_pi (fun k ↦ stronglyMeasurable_coord_piLp hsm_all k) fun k ↦ ?_
  have hZ_sm : StronglyMeasurable[mΩ] (fun ω ↦ surrogateInput H (G ω) (x ω) k) :=
    stronglyMeasurable_surrogateInput_comp H hH hx_sm hG_sm k
  have hZ_mem : MemLp (fun ω ↦ surrogateInput H (G ω) (x ω) k) 2 ℙ := by
    refine memLp_two_toLp_pi (fun j ↦ stronglyMeasurable_coord_piLp hZ_sm j) fun j ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      simp only [surrogateInput_same]
      exact (hH j).memLp_two_comp
        (stronglyMeasurable_coord_piLp hx_sm j) (memLp_two_coord_piLp hx_mem j)
    · simp only [surrogateInput_ne H _ _ hjk]
      exact memLp_two_coord_piLp hG_mem j
  have hgZ_mem : MemLp (fun ω ↦ grad_Φ (surrogateInput H (G ω) (x ω) k) k) 2 ℙ :=
    memLp_two_coord_piLp (memLp_two_lipschitzGrad_comp hΦ hZ_sm hZ_mem) k
  have hdom : MemLp (fun ω ↦ H_bound • grad_Φ (surrogateInput H (G ω) (x ω) k) k) 2 ℙ :=
    hgZ_mem.const_smul H_bound
  refine hdom.of_le (stronglyMeasurable_coord_piLp hsm_all k).aestronglyMeasurable ?_
  refine ae_of_all _ fun ω ↦ ?_
  simpa [surrogateGrad_apply, norm_smul, Real.norm_of_nonneg (hH k).nonneg] using
    (hH k).norm_adjoint_apply_le (x ω k) (grad_Φ (surrogateInput H (G ω) (x ω) k) k)

/-- $L^2(\mathbb{P})$ membership of `privateSurrogateGrad H DH grad_Φ` composed with
$L^2(\mathbb{P})$ processes `(x, G)`. -/
theorem memLp_privateSurrogateGrad_comp {ℙ : Measure[mΩ] Ω} [IsFiniteMeasure ℙ]
    {Φ : JointEmbed K N E → ℝ} {grad_Φ : JointEmbed K N E → JointEmbed K N E}
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {L_Φ H_bound : ℝ}
    (hΦ : TauCeti.HasLipschitzGrad L_Φ Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    {x : Ω → ParamSpace K d} {G : Ω → JointEmbed K N E}
    (hx_sm : StronglyMeasurable[mΩ] x) (hx_mem : MemLp x 2 ℙ)
    (hG_sm : StronglyMeasurable[mΩ] G) (hG_mem : MemLp G 2 ℙ) :
    MemLp (fun ω ↦ privateSurrogateGrad H DH grad_Φ (x ω) (G ω)) 2 ℙ := by
  have hsm_all : StronglyMeasurable[mΩ] (fun ω ↦ privateSurrogateGrad H DH grad_Φ (x ω) (G ω)) :=
    stronglyMeasurable_privateSurrogateGrad_comp hΦ hH hx_sm hG_sm
  have heq : (fun ω ↦ privateSurrogateGrad H DH grad_Φ (x ω) (G ω)) =
      fun ω ↦ WithLp.toLp 2 fun k ↦ privateSurrogateGrad H DH grad_Φ (x ω) (G ω) k := rfl
  rw [heq]
  refine memLp_two_toLp_pi (fun k ↦ stronglyMeasurable_coord_piLp hsm_all k) fun k ↦ ?_
  have hZ_sm : StronglyMeasurable[mΩ] (fun ω ↦ surrogateInput H (G ω) (x ω) 0) :=
    stronglyMeasurable_surrogateInput_comp H hH hx_sm hG_sm 0
  have hZ_mem : MemLp (fun ω ↦ surrogateInput H (G ω) (x ω) 0) 2 ℙ := by
    refine memLp_two_toLp_pi (fun j ↦ stronglyMeasurable_coord_piLp hZ_sm j) fun j ↦ ?_
    by_cases hj0 : j = 0
    · subst hj0
      simp only [surrogateInput_same]
      exact (hH 0).memLp_two_comp
        (stronglyMeasurable_coord_piLp hx_sm 0) (memLp_two_coord_piLp hx_mem 0)
    · simp only [surrogateInput_ne H _ _ hj0]
      exact memLp_two_coord_piLp hG_mem j
  have hgZ_mem : MemLp (fun ω ↦ grad_Φ (surrogateInput H (G ω) (x ω) 0) k) 2 ℙ :=
    memLp_two_coord_piLp (memLp_two_lipschitzGrad_comp hΦ hZ_sm hZ_mem) k
  have hdom : MemLp (fun ω ↦ H_bound • grad_Φ (surrogateInput H (G ω) (x ω) 0) k) 2 ℙ :=
    hgZ_mem.const_smul H_bound
  refine hdom.of_le (stronglyMeasurable_coord_piLp hsm_all k).aestronglyMeasurable ?_
  refine ae_of_all _ fun ω ↦ ?_
  simpa [privateSurrogateGrad_apply, privateSurrogateInput_eq_surrogateInput_zero, norm_smul,
    Real.norm_of_nonneg (hH k).nonneg] using
    (hH k).norm_adjoint_apply_le (x ω k) (grad_Φ (surrogateInput H (G ω) (x ω) 0) k)

/-- Integrability of $f(\bm{x}(\omega))$ and $L^2(\mathbb{P})$ membership of
$\nabla f(\bm{x}(\omega))$ along any strongly measurable $L^2(\mathbb{P})$ iterate `x` when $f$
satisfies `TauCeti.HasLipschitzGrad`. -/
theorem integrable_obj_and_memLp_grad_of_smooth {ℙ : Measure[mΩ] Ω} [IsFiniteMeasure ℙ]
    {f : ParamSpace K d → ℝ} {grad_f : ParamSpace K d → ParamSpace K d} {L_f : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f)
    {x : Ω → ParamSpace K d} (hx_sm : StronglyMeasurable[mΩ] x) (hx_mem : MemLp x 2 ℙ) :
    Integrable (fun ω ↦ f (x ω)) ℙ ∧
      MemLp (fun ω ↦ grad_f (x ω)) 2 ℙ ∧
      Integrable (fun ω ↦ ‖grad_f (x ω)‖ ^ 2) ℙ := by
  have hg_mem : MemLp (fun ω ↦ grad_f (x ω)) 2 ℙ :=
    memLp_two_lipschitzGrad_comp hf hx_sm hx_mem
  have hg_sq : Integrable (fun ω ↦ ‖grad_f (x ω)‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm
      (hf.continuous_grad.comp_stronglyMeasurable hx_sm).aestronglyMeasurable).mp hg_mem
  have hx_int : Integrable (fun ω ↦ ‖x ω‖) ℙ :=
    (memLp_one_iff_integrable.mp (hx_mem.mono_exponent one_le_two)).norm
  have hx_sq : Integrable (fun ω ↦ ‖x ω‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm hx_sm.aestronglyMeasurable).mp hx_mem
  have hdom : Integrable (fun ω ↦ |f 0| + ‖grad_f 0‖ * ‖x ω‖ + L_f / 2 * ‖x ω‖ ^ 2) ℙ :=
    ((integrable_const |f 0|).add (hx_int.const_mul ‖grad_f 0‖)).add (hx_sq.const_mul (L_f / 2))
  have hf_int : Integrable (fun ω ↦ f (x ω)) ℙ := by
    refine hdom.mono' (hf.continuous.comp_stronglyMeasurable hx_sm).aestronglyMeasurable ?_
    refine ae_of_all _ fun ω ↦ ?_
    have hquad := hf.abs_sub_sub_inner_le 0 (x ω)
    have hcs : |⟪grad_f 0, x ω - 0⟫| ≤ ‖grad_f 0‖ * ‖x ω‖ := by
      simpa using abs_real_inner_le_norm (grad_f 0) (x ω)
    have htri : |f (x ω)| ≤
        |f 0| + |⟪grad_f 0, x ω - 0⟫| + |f (x ω) - f 0 - ⟪grad_f 0, x ω - 0⟫| := by
      have hid :
          f (x ω) = f 0 + ⟪grad_f 0, x ω - 0⟫ + (f (x ω) - f 0 - ⟪grad_f 0, x ω - 0⟫) := by
        ring
      calc
        |f (x ω)| = |f 0 + ⟪grad_f 0, x ω - 0⟫ + (f (x ω) - f 0 - ⟪grad_f 0, x ω - 0⟫)| := by
          rw [← hid]
        _ ≤ |f 0 + ⟪grad_f 0, x ω - 0⟫| + |f (x ω) - f 0 - ⟪grad_f 0, x ω - 0⟫| :=
          abs_add_le _ _
        _ ≤ |f 0| + |⟪grad_f 0, x ω - 0⟫| + |f (x ω) - f 0 - ⟪grad_f 0, x ω - 0⟫| := by
          gcongr
          exact abs_add_le _ _
    rw [Real.norm_eq_abs]
    have hq' : |f (x ω) - f 0 - ⟪grad_f 0, x ω - 0⟫| ≤ L_f / 2 * ‖x ω‖ ^ 2 := by
      simpa using hquad
    linarith
  exact ⟨hf_int, hg_mem, hg_sq⟩

/-- Inductive strong measurability and $L^2(\mathbb{P})$ regularity of the EF-VFL trajectory
`(efvflParam, efvflSurrogate)` at every step `r ≤ t`. -/
theorem efvflTraj_stronglyMeasurable_and_memLp
    {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {H_bound : ℝ}
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (x₀ : ParamSpace K d) (η : ℝ)
    (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    {gFull : ParamSpace K d → JointEmbed K N E → ParamSpace K d}
    {α : ℝ}
    (hInit_meas : ∀ k : Fin (K + 1), StronglyMeasurable[mΩ] (fun ω ↦ initComp k ω (H k (x₀ k))))
    (hInit : ∀ k : Fin (K + 1), Optimization.IsContractiveCompressor (initComp k) ℙ α)
    {t : ℕ}
    (hStep_unb : ∀ s < t,
      IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp s)
        (fun ω ↦ gTilde s ω (efvflParam H x₀ η initComp gTilde stepComp s ω)
          (efvflSurrogate H x₀ η initComp gTilde stepComp s ω))
        (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp s ω)
          (efvflSurrogate H x₀ η initComp gTilde stepComp s ω)))
    (hStep_meas : ∀ s < t, ∀ k : Fin (K + 1),
      StronglyMeasurable[mΩ] (fun ω ↦
        stepComp s k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (s + 1) ω k) -
          efvflSurrogate H x₀ η initComp gTilde stepComp s ω k)))
    (hStep_comp : ∀ s < t, ∀ k : Fin (K + 1),
      Optimization.IsCondContractiveCompressor
        (efvflPostStepSigma H x₀ η initComp gTilde stepComp s) ℙ (stepComp s k) α) :
    ∀ r ≤ t,
      StronglyMeasurable[mΩ] (efvflParam H x₀ η initComp gTilde stepComp r) ∧
      MemLp (efvflParam H x₀ η initComp gTilde stepComp r) 2 ℙ ∧
      StronglyMeasurable[mΩ] (efvflSurrogate H x₀ η initComp gTilde stepComp r) ∧
      MemLp (efvflSurrogate H x₀ η initComp gTilde stepComp r) 2 ℙ := by
  induction t with
  | zero =>
    intro r hr
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    have hx0_eq : efvflParam H x₀ η initComp gTilde stepComp 0 = fun _ ↦ x₀ := by
      ext ω k m
      simp
    have hG0_eq : efvflSurrogate H x₀ η initComp gTilde stepComp 0 =
        fun ω ↦ WithLp.toLp 2 fun k ↦ initComp k ω (H k (x₀ k)) := by
      ext ω k p
      simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hx0_eq]; exact stronglyMeasurable_const
    · rw [hx0_eq]; exact memLp_const x₀
    · rw [hG0_eq]; exact stronglyMeasurable_toLp_pi hInit_meas
    · rw [hG0_eq]
      exact memLp_two_toLp_pi hInit_meas fun k ↦ (hInit k).memLp_apply (H k (x₀ k))
  | succ t ih =>
    have hprev := ih
      (fun s hs ↦ hStep_unb s (Nat.lt_succ_of_lt hs))
      (fun s hs ↦ hStep_meas s (Nat.lt_succ_of_lt hs))
      (fun s hs ↦ hStep_comp s (Nat.lt_succ_of_lt hs))
    intro r hr
    rcases Nat.of_le_succ hr with hrt | rfl
    · exact hprev r hrt
    · rcases hprev t le_rfl with ⟨hxt_sm, hxt_mem, hGt_sm, hGt_mem⟩
      rcases isUnbiasedUpdate_iff.mp (hStep_unb t (Nat.lt_succ_self t)) with
        ⟨hgHat_sm, hgHat_mem, _⟩
      have hxNext_eq : efvflParam H x₀ η initComp gTilde stepComp (t + 1) =
          fun ω ↦ efvflParam H x₀ η initComp gTilde stepComp t ω -
            η • gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
              (efvflSurrogate H x₀ η initComp gTilde stepComp t ω) := by
        funext ω
        exact efvflParam_succ H x₀ η initComp gTilde stepComp t ω
      have hxNext_sm :
          StronglyMeasurable[mΩ] (efvflParam H x₀ η initComp gTilde stepComp (t + 1)) := by
        rw [hxNext_eq]
        exact hxt_sm.sub (hgHat_sm.const_smul η)
      have hxNext_mem :
          MemLp (efvflParam H x₀ η initComp gTilde stepComp (t + 1)) 2 ℙ := by
        rw [hxNext_eq]
        exact hxt_mem.sub (hgHat_mem.const_smul η)
      have hGNext_eq : efvflSurrogate H x₀ η initComp gTilde stepComp (t + 1) =
          fun ω ↦ WithLp.toLp 2 fun k ↦
            efvflSurrogate H x₀ η initComp gTilde stepComp t ω k +
              stepComp t k ω
                (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
                  efvflSurrogate H x₀ η initComp gTilde stepComp t ω k) := by
        refine funext fun ω ↦ PiLp.ext fun k ↦ ?_
        simp
      have hGNext_coord_sm : ∀ k : Fin (K + 1),
          StronglyMeasurable[mΩ] (fun ω ↦
            efvflSurrogate H x₀ η initComp gTilde stepComp t ω k +
              stepComp t k ω
                (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
                  efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)) := fun k ↦
        (stronglyMeasurable_coord_piLp hGt_sm k).add (hStep_meas t (Nat.lt_succ_self t) k)
      have hGNext_sm :
          StronglyMeasurable[mΩ] (efvflSurrogate H x₀ η initComp gTilde stepComp (t + 1)) := by
        rw [hGNext_eq]
        exact stronglyMeasurable_toLp_pi hGNext_coord_sm
      have hGNext_mem :
          MemLp (efvflSurrogate H x₀ η initComp gTilde stepComp (t + 1)) 2 ℙ := by
        rw [hGNext_eq]
        refine memLp_two_toLp_pi hGNext_coord_sm fun k ↦ ?_
        have hGt_k_mem : MemLp (fun ω ↦
            efvflSurrogate H x₀ η initComp gTilde stepComp t ω k) 2 ℙ :=
          memLp_two_coord_piLp hGt_mem k
        have hHx_mem : MemLp (fun ω ↦
            H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k)) 2 ℙ :=
          (hH k).memLp_two_comp
            (stronglyMeasurable_coord_piLp hxNext_sm k) (memLp_two_coord_piLp hxNext_mem k)
        have hdiff_sm_post :
            StronglyMeasurable[efvflPostStepSigma H x₀ η initComp gTilde stepComp t]
              (fun ω ↦ H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
                efvflSurrogate H x₀ η initComp gTilde stepComp t ω k) := by
          have hHx_sm_post :
              StronglyMeasurable[efvflPostStepSigma H x₀ η initComp gTilde stepComp t]
                (fun ω ↦ H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k)) :=
            (hH k).continuous.comp_stronglyMeasurable
              (stronglyMeasurable_coord_piLp
                (stronglyMeasurable_efvflParam_succ_postStepSigma
                  H x₀ η initComp gTilde stepComp t) k)
          have hGt_sm_post :
              StronglyMeasurable[efvflPostStepSigma H x₀ η initComp gTilde stepComp t]
                (fun ω ↦ efvflSurrogate H x₀ η initComp gTilde stepComp t ω k) :=
            stronglyMeasurable_coord_piLp
              (stronglyMeasurable_efvflSurrogate_postStepSigma
                H x₀ η initComp gTilde stepComp t) k
          exact hHx_sm_post.sub hGt_sm_post
        have hcomp_mem : MemLp (fun ω ↦
            stepComp t k ω
              (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
                efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)) 2 ℙ :=
          (hStep_comp t (Nat.lt_succ_self t) k).memLp_comp hdiff_sm_post (hHx_mem.sub hGt_k_mem)
        exact hGt_k_mem.add hcomp_mem
      exact ⟨hxNext_sm, hxNext_mem, hGNext_sm, hGNext_mem⟩

/-- Sub-$\sigma$-algebra bound `efvflSigma ... t ≤ mΩ` from strong measurability of the iterates
up to step $t$. -/
theorem efvflSigma_le
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {x₀ : ParamSpace K d} {η : ℝ}
    {initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k)}
    {gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d}
    {stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k)}
    {t : ℕ}
    (hx_sm : ∀ s ≤ t, StronglyMeasurable[mΩ] (efvflParam H x₀ η initComp gTilde stepComp s))
    (hG_sm : ∀ s ≤ t, StronglyMeasurable[mΩ] (efvflSurrogate H x₀ η initComp gTilde stepComp s)) :
    efvflSigma H x₀ η initComp gTilde stepComp t ≤ mΩ := by
  rw [efvflSigma_def]
  refine iSup₂_le fun s hs ↦ ?_
  have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  exact sup_le
    (stronglyMeasurable_iff_measurable.mp (hx_sm s hst)).comap_le
    (stronglyMeasurable_iff_measurable.mp (hG_sm s hst)).comap_le

/-- Sub-$\sigma$-algebra bound `efvflPostStepSigma ... t ≤ mΩ` from strong measurability up to
`x (t + 1)`. -/
theorem efvflPostStepSigma_le
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {x₀ : ParamSpace K d} {η : ℝ}
    {initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k)}
    {gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d}
    {stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k)}
    {t : ℕ}
    (hx_sm : ∀ s ≤ t + 1, StronglyMeasurable[mΩ] (efvflParam H x₀ η initComp gTilde stepComp s))
    (hG_sm : ∀ s ≤ t, StronglyMeasurable[mΩ] (efvflSurrogate H x₀ η initComp gTilde stepComp s)) :
    efvflPostStepSigma H x₀ η initComp gTilde stepComp t ≤ mΩ := by
  rw [efvflPostStepSigma_def]
  exact sup_le
    (efvflSigma_le (fun s hs ↦ hx_sm s (hs.trans (Nat.le_succ t))) hG_sm)
    (stronglyMeasurable_iff_measurable.mp (hx_sm (t + 1) le_rfl)).comap_le

/-- Integrability of `blockDistortion` and `totalDistortion` along any strongly measurable
$L^2(\mathbb{P})$ pair `(x, G)`. -/
theorem integrable_totalDistortion_of_memLp {ℙ : Measure[mΩ] Ω} [IsFiniteMeasure ℙ]
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {H_bound : ℝ}
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    {x : Ω → ParamSpace K d} {G : Ω → JointEmbed K N E}
    (hx_sm : StronglyMeasurable[mΩ] x) (hx_mem : MemLp x 2 ℙ)
    (hG_mem : MemLp G 2 ℙ) :
    (∀ k : Fin (K + 1), Integrable (fun ω ↦ blockDistortion H (x ω) (G ω) k) ℙ) ∧
      Integrable (fun ω ↦ totalDistortion H (x ω) (G ω)) ℙ := by
  have hblk : ∀ k : Fin (K + 1), Integrable (fun ω ↦ blockDistortion H (x ω) (G ω) k) ℙ := by
    intro k
    have hdiff_mem : MemLp (fun ω ↦ G ω k - H k (x ω k)) 2 ℙ :=
      (memLp_two_coord_piLp hG_mem k).sub
        ((hH k).memLp_two_comp
          (stronglyMeasurable_coord_piLp hx_sm k) (memLp_two_coord_piLp hx_mem k))
    simpa [blockDistortion_apply] using
      (memLp_two_iff_integrable_sq_norm hdiff_mem.aestronglyMeasurable).mp hdiff_mem
  refine ⟨hblk, ?_⟩
  simp_rw [totalDistortion_apply]
  exact integrable_finsetSum Finset.univ fun k _ ↦ hblk k

/-- Integrability of `totalDistortion` at step `t` of the EF-VFL trajectory. -/
theorem integrable_totalDistortion_efvfl
    {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {H_bound α : ℝ}
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (x₀ : ParamSpace K d) (η : ℝ)
    (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    {gFull : ParamSpace K d → JointEmbed K N E → ParamSpace K d}
    (hInit_meas : ∀ k : Fin (K + 1), StronglyMeasurable[mΩ] (fun ω ↦ initComp k ω (H k (x₀ k))))
    (hInit : ∀ k : Fin (K + 1), Optimization.IsContractiveCompressor (initComp k) ℙ α)
    {t : ℕ}
    (hStep_unb : ∀ s < t,
      IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp s)
        (fun ω ↦ gTilde s ω (efvflParam H x₀ η initComp gTilde stepComp s ω)
          (efvflSurrogate H x₀ η initComp gTilde stepComp s ω))
        (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp s ω)
          (efvflSurrogate H x₀ η initComp gTilde stepComp s ω)))
    (hStep_meas : ∀ s < t, ∀ k : Fin (K + 1),
      StronglyMeasurable[mΩ] (fun ω ↦
        stepComp s k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (s + 1) ω k) -
          efvflSurrogate H x₀ η initComp gTilde stepComp s ω k)))
    (hStep_comp : ∀ s < t, ∀ k : Fin (K + 1),
      Optimization.IsCondContractiveCompressor
        (efvflPostStepSigma H x₀ η initComp gTilde stepComp s) ℙ (stepComp s k) α) :
    Integrable (fun ω ↦
      totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) ℙ := by
  rcases efvflTraj_stronglyMeasurable_and_memLp hH x₀ η initComp gTilde stepComp
    hInit_meas hInit hStep_unb hStep_meas hStep_comp t le_rfl with
    ⟨hxt_sm, hxt_mem, _, hGt_mem⟩
  exact (integrable_totalDistortion_of_memLp hH hxt_sm hxt_mem hGt_mem).2

/-- When the initial compressors are contractive with parameter $\alpha = 1$ (no initial
compression), the initial expected total distortion $\mathbb{E} D^{(0)}$ vanishes. -/
theorem integral_totalDistortion_zero_of_alpha_one
    {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x₀ : ParamSpace K d) (η : ℝ)
    (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (hInit : ∀ k : Fin (K + 1), Optimization.IsContractiveCompressor (initComp k) ℙ 1) :
    ∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp 0 ω)
      (efvflSurrogate H x₀ η initComp gTilde stepComp 0 ω) ∂ℙ = 0 := by
  have hnonneg : 0 ≤ ∫ ω, totalDistortion H
      (efvflParam H x₀ η initComp gTilde stepComp 0 ω)
      (efvflSurrogate H x₀ η initComp gTilde stepComp 0 ω) ∂ℙ :=
    integral_nonneg fun ω ↦ totalDistortion_nonneg H _ _
  have hblk_int : ∀ k : Fin (K + 1),
      Integrable (fun ω ↦ ‖initComp k ω (H k (x₀ k)) - H k (x₀ k)‖ ^ 2) ℙ := by
    intro k
    have hsub := (hInit k).memLp_sub (H k (x₀ k))
    exact (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
  have hblk_le : ∀ k : Fin (K + 1),
      ∫ ω, ‖initComp k ω (H k (x₀ k)) - H k (x₀ k)‖ ^ 2 ∂ℙ ≤ 0 := by
    intro k
    simpa using (hInit k).integral_norm_sub_sq_le (H k (x₀ k))
  have heq :
      (fun ω ↦ totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp 0 ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp 0 ω)) =
        fun ω ↦ ∑ k : Fin (K + 1), ‖initComp k ω (H k (x₀ k)) - H k (x₀ k)‖ ^ 2 := by
    ext ω
    simp [totalDistortion_apply, blockDistortion_apply]
  have hle : ∫ ω, totalDistortion H
      (efvflParam H x₀ η initComp gTilde stepComp 0 ω)
      (efvflSurrogate H x₀ η initComp gTilde stepComp 0 ω) ∂ℙ ≤ 0 := by
    rw [heq, integral_finsetSum Finset.univ fun k _ ↦ hblk_int k]
    exact Finset.sum_nonpos fun k _ ↦ hblk_le k
  exact le_antisymm hle hnonneg

end TrajectoryRegularity

end Papers.arxiv_2406_14420
