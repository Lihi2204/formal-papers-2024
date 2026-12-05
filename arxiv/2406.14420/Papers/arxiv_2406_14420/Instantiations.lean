module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Valdeira, João Xavier, Cláudia
   Soares, Yuejie Chi, "Communication-efficient Vertical Federated Learning via Compressed Error
   Feedback", arXiv:2406.14420 (v1), https://arxiv.org/abs/2406.14420. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14420.InfinitePiBridges
public import Papers.arxiv_2406_14420.Nonconvex
public import Papers.arxiv_2406_14420.PolyakLojasiewicz

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Joint Non-Vacuity Instantiations for Nonconvex and Polyak-Łojasiewicz EF-VFL

Explicit multi-client, multi-sample, `Measure.infinitePi` joint non-vacuity witnesses for Theorem 1
(`efvfl_nonconvex_convergence`) using deterministic Top-$k$ compression and for repaired Theorem 2
(`efvfl_pl_convergence`) using stochastic QSGD quantization (`arXiv:2406.14420v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2406.14420».exists_efvfl_nonconvex_instantiation`: concrete two-client,
  four-sample, proper mini-batch ($B = 2 < 4$) VFL instance on `infinitePiMeasure` with
  `Optimization.randKMeasure` batch sampling, deterministic Top-$k$ compression ($\alpha = 1 / 2$),
  nonconvex coupled cosine loss, nonzero initial gradient, and positive noise variance $\sigma = 4$,
  jointly satisfying all hypotheses and conclusions of `efvfl_nonconvex_convergence`.
* `Papers.«arxiv-2406.14420».exists_efvfl_pl_instantiation`: concrete two-client, two-sample,
  proper mini-batch ($B = 1 < 2$) VFL instance on `infinitePiMeasure` with
  `Optimization.randKMeasure` batch sampling, stochastic QSGD compression ($\alpha = 1 / 2$) under
  `Optimization.unitCubeMeasure`, non-quadratic coupled Polyak-Łojasiewicz loss ($\mu = 1 / 6$),
  strictly positive suboptimality gap at initialization, and positive noise variance $\sigma = 3$,
  jointly satisfying all hypotheses and conclusions of repaired `efvfl_pl_convergence`.

## Source correspondence

* `convergence_guarantees.tex:83-104, 128-165`, `experiments.tex:5-27`:
  `exists_efvfl_nonconvex_instantiation`, `exists_efvfl_pl_instantiation`.
-/

public section

namespace Papers.arxiv_2406_14420

open Filter MeasureTheory Metric Set Topology WithLp
open scoped RealInnerProductSpace ENNReal

section JointInstantiations

/-! ### Nonconvex EF-VFL joint instantiation (`Top-k` + `randKMeasure`) -/

private abbrev ncD : Fin 3 → ℕ := fun _ ↦ 1
private abbrev ncEClient : Fin 2 → ℕ := fun _ ↦ 1
private abbrev ncE : Fin 3 → ℕ := Fin.cons (α := fun _ ↦ ℕ) (ncD 0) ncEClient
private lemma ncE_eq (k : Fin 3) : ncE k = 1 := Fin.cases rfl (fun _ ↦ rfl) k
private def nc0 (k : Fin 3) : Fin (ncE k) := ⟨0, by rw [ncE_eq]; decide⟩

private lemma fin_ncE_eq (k : Fin 3) (i : Fin (ncE k)) : i = nc0 k :=
  Fin.ext <| by have hlt : (i : ℕ) < 1 := (ncE_eq k) ▸ i.isLt; simp only [nc0]; omega

private lemma sum_fin_ncE {k : Fin 3} (f : Fin (ncE k) → ℝ) :
    ∑ i : Fin (ncE k), f i = f (nc0 k) :=
  Finset.sum_eq_single (nc0 k) (fun i _ hi ↦ (hi (fin_ncE_eq k i)).elim) (by simp)

private def ncClientMap (j : Fin 2) (n : Fin 4) (x : ParamBlock 1) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ (-1 : ℝ) ^ (j.1 + n.1) * x 0

private noncomputable def ncLin (k : Fin 3) (n : Fin 4) :
    ParamBlock (ncD k) →L[ℝ] EuclideanSpace ℝ (Fin (ncE k)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (ncE k) ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin (ncE k) ↦
      (if k = 0 then (1 : ℝ) else (-1 : ℝ) ^ (k.1 - 1 + n.1)) •
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0)

private lemma ncLin_apply (k : Fin 3) (n : Fin 4) (u : ParamBlock (ncD k)) (i : Fin (ncE k)) :
    ncLin k n u i = (if k = 0 then (1 : ℝ) else (-1 : ℝ) ^ (k.1 - 1 + n.1)) * u 0 := by
  by_cases hk : k = 0 <;> simp [ncLin, hk]

private noncomputable def ncDH (k : Fin 3) (n : Fin 4) (_ : ParamBlock (ncD k)) :
    ParamBlock (ncD k) →L[ℝ] EuclideanSpace ℝ (Fin (ncE k)) := ncLin k n

private noncomputable def ncSumCLM : SampleEmbed 2 ncE →L[ℝ] ℝ :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (ncE 0) ↦ ℝ) (nc0 0)).comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun j : Fin 3 ↦ EuclideanSpace ℝ (Fin (ncE j))) 0) +
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (ncE 1) ↦ ℝ) (nc0 1)).comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun j : Fin 3 ↦ EuclideanSpace ℝ (Fin (ncE j))) 1) +
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (ncE 2) ↦ ℝ) (nc0 2)).comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun j : Fin 3 ↦ EuclideanSpace ℝ (Fin (ncE j))) 2)

private noncomputable def ncPhi (_ : Fin 4) (z : SampleEmbed 2 ncE) : ℝ :=
  1 - Real.cos (ncSumCLM z)

private noncomputable def ncGradPhi (_ : Fin 4) (z : SampleEmbed 2 ncE) : SampleEmbed 2 ncE :=
  WithLp.toLp 2 fun k ↦ WithLp.toLp 2 fun _ : Fin (ncE k) ↦ Real.sin (ncSumCLM z)

private lemma ncMap_eq_ncLin (k : Fin 3) (n : Fin 4) (x : ParamBlock (ncD k)) :
    withServerId (d := ncD) ncClientMap k n x = ncLin k n x := by
  induction k using Fin.cases with
  | zero =>
    ext i; rw [ncLin_apply, fin_ncE_eq 0 i]
    change (withServerId (d := ncD) ncClientMap 0 n x : EuclideanSpace ℝ (Fin 1)) (0 : Fin 1) =
      (if (0 : Fin 3) = 0 then (1 : ℝ) else (-1 : ℝ) ^ ((0 : Fin 3).1 - 1 + n.1)) * x 0
    simp [withServerId_zero]
  | succ j =>
    ext i; rw [ncLin_apply, withServerId_succ]; simp [ncClientMap]

private lemma ncLin_adjoint_apply (k : Fin 3) (n : Fin 4)
    (u : EuclideanSpace ℝ (Fin (ncE k))) :
    (ncLin k n).adjoint u 0 =
      (if k = 0 then (1 : ℝ) else (-1 : ℝ) ^ (k.1 - 1 + n.1)) * u (nc0 k) := by
  have hsingle : ⟪(ncLin k n).adjoint u, EuclideanSpace.single (0 : Fin (ncD k)) (1 : ℝ)⟫ =
      (ncLin k n).adjoint u 0 := by
    simpa using EuclideanSpace.inner_single_right (0 : Fin (ncD k)) (1 : ℝ) ((ncLin k n).adjoint u)
  rw [← hsingle, ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_fin_ncE,
    RCLike.inner_apply, conj_trivial, ncLin_apply]
  simp [EuclideanSpace.single]

private lemma ncPhi_smooth (n : Fin 4) :
    TauCeti.HasLipschitzGrad 3 (ncPhi n) (ncGradPhi n) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by norm_num, fun z ↦ ?_, fun z w ↦ ?_⟩
  · have hd := (hasFDerivAt_const (1 : ℝ) z).sub
      ((Real.hasDerivAt_cos (ncSumCLM z)).comp_hasFDerivAt z ncSumCLM.hasFDerivAt)
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun V ↦ ?_)
    rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [sub_apply, zero_apply, smul_apply, smul_eq_mul, sum_fin_ncE, ncGradPhi, ncSumCLM,
      add_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    ring
  · have hL : ‖ncGradPhi n z - ncGradPhi n w‖ ^ 2 =
        3 * (Real.sin (ncSumCLM z) - Real.sin (ncSumCLM w)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun k ↦ EuclideanSpace ℝ (Fin (ncE k))), Fin.sum_univ_three]
      simp_rw [EuclideanSpace.real_norm_sq_eq, sum_fin_ncE]; simp [ncGradPhi]; ring
    have hR : ‖z - w‖ ^ 2 = (z 0 (nc0 0) - w 0 (nc0 0)) ^ 2 +
        (z 1 (nc0 1) - w 1 (nc0 1)) ^ 2 + (z 2 (nc0 2) - w 2 (nc0 2)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun k ↦ EuclideanSpace ℝ (Fin (ncE k))), Fin.sum_univ_three]
      simp_rw [EuclideanSpace.real_norm_sq_eq, sum_fin_ncE]; simp
    have hsin := sq_le_sq.mpr (Real.abs_sin_sub_sin_le (ncSumCLM z) (ncSumCLM w))
    have hdiff : ncSumCLM z - ncSumCLM w =
        (z 0 (nc0 0) - w 0 (nc0 0)) + (z 1 (nc0 1) - w 1 (nc0 1)) +
          (z 2 (nc0 2) - w 2 (nc0 2)) := by simp [ncSumCLM]; ring
    have hsum3 : (z 0 (nc0 0) - w 0 (nc0 0) + (z 1 (nc0 1) - w 1 (nc0 1)) +
        (z 2 (nc0 2) - w 2 (nc0 2))) ^ 2 ≤
        3 * ((z 0 (nc0 0) - w 0 (nc0 0)) ^ 2 + (z 1 (nc0 1) - w 1 (nc0 1)) ^ 2 +
          (z 2 (nc0 2) - w 2 (nc0 2)) ^ 2) := by
      linarith [sq_nonneg ((z 0 (nc0 0) - w 0 (nc0 0)) - (z 1 (nc0 1) - w 1 (nc0 1))),
        sq_nonneg ((z 1 (nc0 1) - w 1 (nc0 1)) - (z 2 (nc0 2) - w 2 (nc0 2))),
        sq_nonneg ((z 0 (nc0 0) - w 0 (nc0 0)) - (z 2 (nc0 2) - w 2 (nc0 2)))]
    rw [hdiff] at hsin
    have hsq : ‖ncGradPhi n z - ncGradPhi n w‖ ^ 2 ≤ (3 * ‖z - w‖) ^ 2 := by
      rw [hL, mul_pow, hR]; linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma ncFusion_smooth :
    TauCeti.HasLipschitzGrad (3 / 4 : ℝ) (fusionObj ncPhi) (fusionGrad ncGradPhi) :=
  (hasLipschitzGrad_fusionObj (by decide) ncPhi_smooth).mono (by norm_num)

/-- Joint non-vacuity of Theorem 1 (`efvfl_nonconvex_convergence`): constructs an explicit
two-client (`K = 2`), four-sample (`N = 4`), proper mini-batch (`B = 2`) VFL instance on
`infinitePiMeasure` with `Optimization.randKMeasure` batch sampling, `Optimization.topKApply`
contractive compression (`α = 1 / 2`), coupled nonconvex cosine loss (`L = 3`, `H_bound = 2`,
`σ = 4 > 0`, `grad_f x₀ ≠ 0`), jointly satisfying every hypothesis of
`efvfl_nonconvex_convergence` and concluding the convergence bound for all `T ≥ 1`. -/
theorem exists_efvfl_nonconvex_instantiation :
    ∃ (d : Fin 3 → ℕ) (E_client : Fin 2 → ℕ)
      (φ : Fin 4 → SampleEmbed 2 (Fin.cons (α := fun _ ↦ ℕ) (d 0) E_client) → ℝ)
      (h_client : ∀ j : Fin 2,
        Fin 4 → ParamBlock (d j.succ) → EuclideanSpace ℝ (Fin (E_client j)))
      (dh : ∀ k : Fin 3, Fin 4 → ParamBlock (d k) →
        (ParamBlock (d k) →L[ℝ]
          EuclideanSpace ℝ (Fin (Fin.cons (α := fun _ ↦ ℕ) (d 0) E_client k))))
      (grad_φ : Fin 4 → SampleEmbed 2 (Fin.cons (α := fun _ ↦ ℕ) (d 0) E_client) →
        SampleEmbed 2 (Fin.cons (α := fun _ ↦ ℕ) (d 0) E_client))
      (grad_f : ParamSpace 2 d → ParamSpace 2 d)
      (L H_bound α η σ fStar : ℝ) (x₀ : ParamSpace 2 d),
      let E := Fin.cons (α := fun _ ↦ ℕ) (d 0) E_client
      let h := withServerId h_client; let H := blockMap h; let DH := blockDeriv dh
      let f := vflObj φ h; let Φ := fusionObj φ; let grad_Φ := fusionGrad grad_φ
      let μ_comp : ∀ _k : Fin 3, Measure Unit := fun _ ↦ Measure.dirac ()
      let C : ∀ k : Fin 3, Unit → BlockEmbed 4 (E k) → BlockEmbed 4 (E k) :=
        fun k _ u ↦ Optimization.topKApply (Fin 4 × Fin (E k)) 2 u
      let hBN : 2 ≤ 4 := by decide
      let ℙ := infinitePiMeasure hBN μ_comp
      let initComp := infinitePiInitComp C
      let gTilde := infinitePiMiniBatch h dh grad_φ
      let stepComp := infinitePiStepComp C
      IsProbabilityMeasure ℙ ∧ α ∈ Set.Ioo 0 1 ∧ 0 < L ∧ 0 < H_bound ∧ 0 < σ ∧ 0 < η ∧
      η ≤ 1 / (Real.sqrt (rhoAlpha1 2 H_bound α) * L + L) ∧ grad_f x₀ ≠ 0 ∧
      TauCeti.HasLipschitzGrad L f grad_f ∧ TauCeti.HasLipschitzGrad L Φ grad_Φ ∧
      (∀ k, HasBoundedTensorDeriv (H k) (DH k) H_bound) ∧ (∀ x : ParamSpace 2 d, fStar ≤ f x) ∧
      (∀ k, StronglyMeasurable (fun ω ↦ initComp k ω (H k (x₀ k)))) ∧
      (∀ k, Optimization.IsContractiveCompressor (initComp k) ℙ α) ∧
      (∀ t : ℕ, IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
        (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
          (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
        (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
          (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))) ∧
      (∀ t : ℕ, HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
        (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
          (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
        (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
          (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ 2) ∧
      (∀ t : ℕ, ∀ k, StronglyMeasurable (fun ω ↦
        stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
          efvflSurrogate H x₀ η initComp gTilde stepComp t ω k))) ∧
      (∀ t : ℕ, ∀ k, Optimization.IsCondContractiveCompressor
        (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) α) ∧
      (∀ T : ℕ, 1 ≤ T →
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖grad_f (efvflParam H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ ≤
          2 * (f x₀ - fStar) / (η * (T : ℝ)) +
            (1 + η * L * rhoAlpha1 2 H_bound α) * (η * L * σ ^ 2 / (2 : ℝ)) +
            rhoAlpha2 2 H_bound L α *
              ((∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp 0 ω)
                  (efvflSurrogate H x₀ η initComp gTilde stepComp 0 ω) ∂ℙ) / (T : ℝ))) := by
  let h := withServerId (d := ncD) ncClientMap
  let H := blockMap h; let DH := blockDeriv ncDH
  let grad_f := exactGrad H DH (fusionGrad ncGradPhi)
  let x₀ : ParamSpace 2 ncD := WithLp.toLp 2 fun k : Fin 3 ↦
    WithLp.toLp 2 fun _ : Fin 1 ↦ if k = 0 then (1 : ℝ) else 0
  let η : ℝ := 1 / (Real.sqrt (rhoAlpha1 2 2 (1 / 2)) * 3 + 3)
  have hη_pos : 0 < η := by positivity
  refine ⟨ncD, ncEClient, ncPhi, ncClientMap, ncDH, ncGradPhi, grad_f, 3, 2, 1 / 2, η, 4, 0,
    x₀, ?_⟩
  have hH : ∀ k : Fin 3, HasBoundedTensorDeriv (H k) (DH k) 2 := fun k ↦ by
    refine hasBoundedTensorDeriv_of_const_lin k h ncDH (ncLin k) (ncMap_eq_ncLin k)
      (fun _ _ ↦ rfl) (by norm_num) ?_
    simp only [Fintype.sum_prod_type, sum_fin_ncE, Fin.sum_univ_one, ncLin_apply,
      EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, mul_one]
    by_cases hk : k = 0
    · simp [hk]; norm_num
    · simp only [hk, ↓reduceIte, ← pow_mul]
      have hsq : ∀ n : Fin 4, ((-1 : ℝ) ^ ((k.1 - 1 + n.1) * 2)) = 1 := fun n ↦ by
        rw [mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
      simp_rw [hsq]; norm_num
  have hΦ : TauCeti.HasLipschitzGrad 3 (fusionObj ncPhi) (fusionGrad ncGradPhi) :=
    ncFusion_smooth.mono (by norm_num)
  have hf_eq : vflObj ncPhi h = fun x ↦ fusionObj ncPhi (jointMap H x) :=
    funext (vflObj_eq_fusionObj_jointMap ncPhi h)
  have hf : TauCeti.HasLipschitzGrad 3 (vflObj ncPhi h) grad_f := by
    simpa [show (3 / 4 : ℝ) * 2 ^ 2 = 3 by norm_num] using
      hasLipschitzGrad_exactGrad_of_const_deriv ncFusion_smooth hH
        (fun k x y ↦ ContinuousLinearMap.ext fun u ↦ PiLp.ext fun p ↦ by
          rw [blockDeriv_apply, blockDeriv_apply]; rfl) hf_eq
  have hfStar : ∀ x : ParamSpace 2 ncD, (0 : ℝ) ≤ vflObj ncPhi h x := fun x ↦ by
    rw [vflObj_apply]; exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ sub_nonneg.mpr (Real.cos_le_one _))
  have hgrad_x0 : grad_f x₀ ≠ 0 := by
    intro hzero
    have h0 : grad_f x₀ 0 0 = 0 := by rw [hzero]; simp
    have hval : grad_f x₀ 0 0 = Real.sin 1 := by
      have hs : ∀ n : Fin 4, ncSumCLM (sampleMap (withServerId ncClientMap) n x₀) = 1 := fun n ↦ by
        simp only [ncSumCLM, add_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
          sampleMap_apply, x₀]
        have h10 : (withServerId (d := ncD) ncClientMap 1 n (WithLp.toLp 2 fun _ ↦ (0 : ℝ)))
            (nc0 1) = 0 := by
          rw [ncMap_eq_ncLin, ncLin_apply]; simp
        have h20 : (withServerId (d := ncD) ncClientMap 2 n (WithLp.toLp 2 fun _ ↦ (0 : ℝ)))
            (nc0 2) = 0 := by
          rw [ncMap_eq_ncLin, ncLin_apply]; simp
        have h00 : (withServerId (d := ncD) ncClientMap 0 n (WithLp.toLp 2 fun _ ↦ (1 : ℝ)))
            (nc0 0) = 1 := by
          rw [ncMap_eq_ncLin, ncLin_apply]; simp
        simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
        rw [h00, h10, h20]; ring
      dsimp only [grad_f, H, DH, h]
      rw [exactGrad_apply_coord]
      simp only [fusionGrad_apply_apply, sampleRow_jointMap_blockMap, blockDeriv_apply, ncDH,
        ncLin_apply, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, mul_one, ncGradPhi]
      simp_rw [hs]; norm_num [Fin.sum_univ_four]; ring
    have hsin : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
    linarith
  have hBatch_meas : ∀ S : Finset (Fin 4),
      Measurable (fun z : ParamSpace 2 ncD × JointEmbed 2 4 ncE ↦
        miniBatchSurrogateGrad ncDH h ncGradPhi S z.1 z.2) :=
    measurable_miniBatchSurrogateGrad ncDH h ncGradPhi (fun _ _ _ _ ↦ rfl)
      (fun k n ↦ by rw [show h k n = ncLin k n from funext (ncMap_eq_ncLin k n)]
                    exact (ncLin k n).continuous)
      (fun _ ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
          Real.continuous_sin.comp ncSumCLM.continuous)))
  have hVar : ∀ (x' : ParamSpace 2 ncD) (G' : JointEmbed 2 4 ncE) (n : Fin 4),
      ‖(WithLp.toLp 2 fun k : Fin 3 ↦ (ncDH k n (x' k)).adjoint
          (ncGradPhi n (sampleRow (surrogateInput H G' x' k) n) k) : ParamSpace 2 ncD) -
        surrogateGrad H DH (fusionGrad ncGradPhi) x' G'‖ ≤ 4 := by
    intro x' G' n
    let v : Fin 4 → ParamSpace 2 ncD := fun m ↦ WithLp.toLp 2 fun k ↦
      (ncDH k m (x' k)).adjoint (ncGradPhi m (sampleRow (surrogateInput H G' x' k) m) k)
    have hvn : ∀ m : Fin 4, ‖v m‖ ≤ 2 := fun m ↦ by
      have hsq : ‖v m‖ ^ 2 ≤ 2 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2 (fun k ↦ ParamBlock (ncD k)), Fin.sum_univ_three]
        have hc (k : Fin 3) : ‖v m k‖ ^ 2 ≤ 1 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
          refine (sq_le_one_iff_abs_le_one _).mpr ?_
          change |(ncLin k m).adjoint
            (ncGradPhi m (sampleRow (surrogateInput H G' x' k) m) k) 0| ≤ 1
          rw [ncLin_adjoint_apply]
          by_cases hk : k = 0 <;> simp [hk, ncGradPhi, abs_mul, Real.abs_sin_le_one]
        linarith [hc 0, hc 1, hc 2]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hbar : surrogateGrad H DH (fusionGrad ncGradPhi) x' G' = (4 : ℝ)⁻¹ • ∑ m : Fin 4, v m := by
      dsimp only [H, DH]
      rw [← miniBatchSurrogateGrad_univ ncDH h ncGradPhi x' G', miniBatchSurrogateGrad_eq_sampleAvg,
        Finset.card_univ, Fintype.card_fin]
      norm_cast
    have hbar_norm : ‖surrogateGrad H DH (fusionGrad ncGradPhi) x' G'‖ ≤ 2 := by
      rw [hbar, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (4 : ℝ)⁻¹ * ‖∑ m : Fin 4, v m‖
        _ ≤ (4 : ℝ)⁻¹ * ∑ m : Fin 4, ‖v m‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (4 : ℝ)⁻¹ * ∑ _m : Fin 4, (2 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hvn m) (by positivity)
        _ = 2 := by norm_num
    exact (norm_sub_le (v n) _).trans (by linarith [hvn n, hbar_norm])
  have hC : ∀ k : Fin 3, Optimization.IsContractiveCompressor (H := BlockEmbed 4 (ncE k))
      (fun (_ : Unit) u ↦ Optimization.topKApply (Fin 4 × Fin (ncE k)) 2 u)
      (Measure.dirac ()) (1 / 2) := fun k ↦ by
    have hc := (isDetContractiveCompressor_topK_blockEmbed (N := 4) (E_k := ncE k)
      (k_keep := 2) (by norm_num) (by rw [ncE_eq]; decide)).1
    have hα : ((2 : ℕ) : ℝ) / (((4 : ℕ) : ℝ) * (ncE k : ℝ)) = 1 / 2 := by rw [ncE_eq]; norm_num
    exact (hα ▸ hc).isContractiveCompressor (Measure.dirac ())
  have hC_meas : ∀ k : Fin 3, StronglyMeasurable (Function.uncurry
      (fun (_ : Unit) u ↦ Optimization.topKApply (Fin 4 × Fin (ncE k)) 2 u)) := fun k ↦
    ((Optimization.measurable_topKApply (Fin 4 × Fin (ncE k)) 2).comp
      measurable_snd).stronglyMeasurable
  let μ_comp : ∀ _k : Fin 3, Measure Unit := fun _ ↦ Measure.dirac ()
  let C : ∀ k : Fin 3, Unit → BlockEmbed 4 (ncE k) → BlockEmbed 4 (ncE k) :=
    fun k _ u ↦ Optimization.topKApply (Fin 4 × Fin (ncE k)) 2 u
  let hBN : 2 ≤ 4 := by decide
  have hInit := infinitePi_initComp_contractive (B := 2) hBN μ_comp C hC hC_meas H x₀
  have hUnb := infinitePi_miniBatch_unbiased_and_var (K := 2) (N := 4) (B := 2)
    (by norm_num) hBN μ_comp C hC hC_meas h ncDH ncPhi ncGradPhi hΦ hH
    (by norm_num) hBatch_meas hVar x₀ η
  have hStep := infinitePi_stepComp_meas_and_contractive (K := 2) (N := 4) (B := 2)
    (by norm_num) hBN μ_comp C hC hC_meas h ncDH ncPhi ncGradPhi hΦ hH
    (by norm_num) hBatch_meas hVar x₀ η
  have : IsProbabilityMeasure (infinitePiMeasure hBN μ_comp) := hInit.1
  exact ⟨hInit.1, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num, hη_pos,
    le_rfl, hgrad_x0, hf, hΦ, hH, hfStar, hInit.2.1, hInit.2.2,
    fun t ↦ (hUnb t).1, fun t ↦ (hUnb t).2,
    fun t k ↦ (hStep t k).1, fun t k ↦ (hStep t k).2,
    fun T hT ↦ efvfl_nonconvex_convergence (N := 4) (B := 2) (L := 3) (H_bound := 2)
      (α := 1 / 2) (η := η) (σ := 4) (fStar := 0) (T := T)
      ⟨by norm_num, by norm_num⟩ hT (by norm_num) hη_pos le_rfl hf hΦ hH hf_eq hfStar x₀ _ _ _
      hInit.2.1 hInit.2.2 (fun t _ ↦ (hUnb t).1) (fun t _ ↦ (hUnb t).2)
      (fun t _ k ↦ (hStep t k).1) (fun t _ k ↦ (hStep t k).2)⟩

/-! ### Polyak-Łojasiewicz EF-VFL joint instantiation (`QSGD` + `randKMeasure`) -/

private abbrev plD : Fin 3 → ℕ := fun _ ↦ 2
private abbrev plEClient : Fin 2 → ℕ := fun _ ↦ 2
private abbrev plE : Fin 3 → ℕ := Fin.cons (α := fun _ ↦ ℕ) (plD 0) plEClient
private lemma plE_eq (k : Fin 3) : plE k = 2 := Fin.cases rfl (fun _ ↦ rfl) k
private def pl0 (k : Fin 3) : Fin (plE k) := ⟨0, by rw [plE_eq]; decide⟩
private def pl1 (k : Fin 3) : Fin (plE k) := ⟨1, by rw [plE_eq]; decide⟩

private lemma pl0_zero : pl0 0 = (0 : Fin 2) := rfl
private lemma pl1_zero : pl1 0 = (1 : Fin 2) := rfl
private lemma pl0_succ (j : Fin 2) : pl0 j.succ = (0 : Fin 2) := rfl
private lemma pl1_succ (j : Fin 2) : pl1 j.succ = (1 : Fin 2) := rfl

private lemma pl0_ne_pl1 (k : Fin 3) : pl0 k ≠ pl1 k := by
  intro h; have := congrArg Fin.val h; simp [pl0, pl1] at this

private lemma fin_plE_cases {k : Fin 3} (i : Fin (plE k)) : i = pl0 k ∨ i = pl1 k := by
  have hlt : (i : ℕ) < 2 := (plE_eq k) ▸ i.isLt
  rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h | h <;> [left; right] <;> exact Fin.ext h

private lemma sum_fin_plE {k : Fin 3} (f : Fin (plE k) → ℝ) :
    ∑ i : Fin (plE k), f i = f (pl0 k) + f (pl1 k) := by
  have huniv : (Finset.univ : Finset (Fin (plE k))) = insert (pl0 k) {pl1 k} := by
    ext i; simp [fin_plE_cases i]
  rw [huniv, Finset.sum_insert (by simp [pl0_ne_pl1]), Finset.sum_singleton]

private def plClientMap (j : Fin 2) (n : Fin 2) (x : ParamBlock 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x 0 else (-1 : ℝ) ^ (j.1 + n.1) * x 1

private noncomputable def plLin (k : Fin 3) (n : Fin 2) :
    ParamBlock (plD k) →L[ℝ] EuclideanSpace ℝ (Fin (plE k)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (plE k) ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin (plE k) ↦
      if i = pl0 k then PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
      else (if k = 0 then (1 : ℝ) else (-1 : ℝ) ^ (k.1 - 1 + n.1)) •
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1)

private lemma plLin_apply (k : Fin 3) (n : Fin 2) (u : ParamBlock (plD k)) (i : Fin (plE k)) :
    plLin k n u i =
      if i = pl0 k then u 0
      else (if k = 0 then (1 : ℝ) else (-1 : ℝ) ^ (k.1 - 1 + n.1)) * u 1 := by
  by_cases hi : i = pl0 k <;> by_cases hk : k = 0 <;> simp [plLin, hi, hk]

private noncomputable def plDH (k : Fin 3) (n : Fin 2) (_ : ParamBlock (plD k)) :
    ParamBlock (plD k) →L[ℝ] EuclideanSpace ℝ (Fin (plE k)) := plLin k n

private noncomputable def plSumCLM : SampleEmbed 2 plE →L[ℝ] ℝ :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (plE 0) ↦ ℝ) (pl0 0)).comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun j : Fin 3 ↦ EuclideanSpace ℝ (Fin (plE j))) 0) +
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (plE 1) ↦ ℝ) (pl0 1)).comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun j : Fin 3 ↦ EuclideanSpace ℝ (Fin (plE j))) 1) +
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (plE 2) ↦ ℝ) (pl0 2)).comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun j : Fin 3 ↦ EuclideanSpace ℝ (Fin (plE j))) 2)

private noncomputable def plPhi (n : Fin 2) (z : SampleEmbed 2 plE) : ℝ :=
  (1 / 2 : ℝ) * ‖z‖ ^ 2 + (1 / 12 : ℝ) * (Real.sin (plSumCLM z)) ^ 2 +
    (-1 : ℝ) ^ n.1 * (plSumCLM z)

private noncomputable def plGradPhi (n : Fin 2) (z : SampleEmbed 2 plE) : SampleEmbed 2 plE :=
  WithLp.toLp 2 fun k ↦ WithLp.toLp 2 fun i : Fin (plE k) ↦
    if i = pl0 k then z k i + (1 / 12 : ℝ) * Real.sin (2 * plSumCLM z) + (-1 : ℝ) ^ n.1 else z k i

private lemma plMap_eq_plLin (k : Fin 3) (n : Fin 2) (x : ParamBlock (plD k)) :
    withServerId (d := plD) plClientMap k n x = plLin k n x := by
  induction k using Fin.cases with
  | zero =>
    ext i; rw [plLin_apply]
    rcases fin_plE_cases i with rfl | rfl
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), pl0_zero]
      exact congrArg (fun u : ParamBlock (plD 0) ↦ u 0) (withServerId_zero plClientMap n x)
    · rw [ite_eq_right_iff.mpr (fun h ↦ ((pl0_ne_pl1 0).symm h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), one_mul, pl1_zero]
      exact congrArg (fun u : ParamBlock (plD 0) ↦ u 1) (withServerId_zero plClientMap n x)
  | succ j =>
    ext i; rw [plLin_apply]
    rcases fin_plE_cases i with rfl | rfl
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), withServerId_succ, pl0_succ]
      simp [plClientMap]
    · rw [ite_eq_right_iff.mpr (fun h ↦ ((pl0_ne_pl1 j.succ).symm h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (Fin.succ_ne_zero j h).elim),
        withServerId_succ, pl1_succ]
      simp [plClientMap]

private lemma plH_pl0 (n : Fin 2) (k : Fin 3) (x : ParamBlock (plD k)) :
    withServerId (d := plD) plClientMap k n x (pl0 k) = x 0 := by
  induction k using Fin.cases with
  | zero =>
    change (withServerId (d := plD) plClientMap 0 n x : EuclideanSpace ℝ (Fin 2)) (pl0 0) = x 0
    simp [withServerId_zero, pl0_zero]
  | succ j => simp [withServerId_succ, plClientMap, pl0_succ]

private lemma plH_pl1 (n : Fin 2) (k : Fin 3) (x : ParamBlock (plD k)) :
    withServerId (d := plD) plClientMap k n x (pl1 k) =
      (if k = 0 then (1 : ℝ) else (-1 : ℝ) ^ (k.1 - 1 + n.1)) * x 1 := by
  induction k using Fin.cases with
  | zero =>
    change (withServerId (d := plD) plClientMap 0 n x : EuclideanSpace ℝ (Fin 2)) (pl1 0) =
      (if (0 : Fin 3) = 0 then (1 : ℝ) else (-1 : ℝ) ^ ((0 : Fin 3).1 - 1 + n.1)) * x 1
    simp [withServerId_zero, pl1_zero]
  | succ j => simp [withServerId_succ, plClientMap, pl1_succ]

private lemma plLin_adjoint_apply (k : Fin 3) (n : Fin 2)
    (u : EuclideanSpace ℝ (Fin (plE k))) (m : Fin 2) :
    (plLin k n).adjoint u m =
      if m = 0 then u (pl0 k)
      else (if k = 0 then (1 : ℝ) else (-1 : ℝ) ^ (k.1 - 1 + n.1)) * u (pl1 k) := by
  have hsingle : ⟪(plLin k n).adjoint u, EuclideanSpace.single m (1 : ℝ)⟫ =
      (plLin k n).adjoint u m := by
    simpa using EuclideanSpace.inner_single_right m (1 : ℝ) ((plLin k n).adjoint u)
  rw [← hsingle, ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_fin_plE]
  simp only [RCLike.inner_apply, conj_trivial, plLin_apply, (pl0_ne_pl1 k).symm, ↓reduceIte]
  have hm : m = 0 ∨ m = 1 := by rcases m with ⟨_ | _ | _, _⟩ <;> [left; right; omega] <;> rfl
  rcases hm with rfl | rfl <;> simp [EuclideanSpace.single]

private lemma plPhi_smooth (n : Fin 2) :
    TauCeti.HasLipschitzGrad (3 / 2 : ℝ) (plPhi n) (plGradPhi n) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by norm_num, fun z ↦ ?_, fun z w ↦ ?_⟩
  · have h1 := ((hasFDerivAt_id z).norm_sq).const_mul (1 / 2 : ℝ)
    have h2 := (((Real.hasDerivAt_sin (plSumCLM z)).comp_hasFDerivAt z
      plSumCLM.hasFDerivAt).pow 2).const_mul (1 / 12 : ℝ)
    have h3 := (plSumCLM.hasFDerivAt (x := z)).const_mul ((-1 : ℝ) ^ n.1)
    refine ((h1.add h2).add h3).congr_fderiv (ContinuousLinearMap.ext fun V ↦ ?_)
    have hsin2 : 2 * Real.sin (plSumCLM z) * Real.cos (plSumCLM z) =
        Real.sin (2 * plSumCLM z) := (Real.sin_two_mul _).symm
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, id_eq, Function.comp_apply]
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [sum_fin_plE, plGradPhi, PiLp.inner_apply, (pl0_ne_pl1 _).symm, ↓reduceIte,
      RCLike.inner_apply, conj_trivial, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one,
      pow_one]
    rw [← hsin2]
    simp only [plSumCLM, add_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
    rw [Fin.sum_univ_three]
    ring
  · let δ : ℝ := (1 / 12 : ℝ) * (Real.sin (2 * plSumCLM z) - Real.sin (2 * plSumCLM w))
    let a (k : Fin 3) : ℝ := z k (pl0 k) - w k (pl0 k)
    let b (k : Fin 3) : ℝ := z k (pl1 k) - w k (pl1 k)
    have hL : ‖plGradPhi n z - plGradPhi n w‖ ^ 2 =
        ((a 0 + δ) ^ 2 + (a 1 + δ) ^ 2 + (a 2 + δ) ^ 2) + (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) := by
      rw [PiLp.norm_sq_eq_of_L2 (fun k ↦ EuclideanSpace ℝ (Fin (plE k))), Fin.sum_univ_three]
      simp_rw [EuclideanSpace.real_norm_sq_eq, sum_fin_plE]
      simp [plGradPhi, (pl0_ne_pl1 _).symm, δ, a, b]; ring
    have hR : ‖z - w‖ ^ 2 = (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) + (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) := by
      rw [PiLp.norm_sq_eq_of_L2 (fun k ↦ EuclideanSpace ℝ (Fin (plE k))), Fin.sum_univ_three]
      simp_rw [EuclideanSpace.real_norm_sq_eq, sum_fin_plE]; simp [a, b]; ring
    have hdiff : 2 * plSumCLM z - 2 * plSumCLM w = 2 * (a 0 + a 1 + a 2) := by
      simp [plSumCLM, a]; ring
    have hsin := sq_le_sq.mpr (Real.abs_sin_sub_sin_le (2 * plSumCLM z) (2 * plSumCLM w))
    rw [hdiff] at hsin
    have hδ_sq : δ ^ 2 ≤ (1 / 36 : ℝ) * (a 0 + a 1 + a 2) ^ 2 := by dsimp only [δ]; linarith
    have hcross : |δ * (a 0 + a 1 + a 2)| ≤ (1 / 6 : ℝ) * (a 0 + a 1 + a 2) ^ 2 := by
      have h1 := Real.abs_sin_sub_sin_le (2 * plSumCLM z) (2 * plSumCLM w)
      rw [hdiff] at h1
      have h2 : |δ| ≤ (1 / 6 : ℝ) * |a 0 + a 1 + a 2| := by
        dsimp only [δ]; rw [abs_mul, abs_of_nonneg (by norm_num)]
        have h2' : |2 * (a 0 + a 1 + a 2)| = 2 * |a 0 + a 1 + a 2| := by
          rw [abs_mul, abs_of_nonneg (by norm_num)]
        linarith
      calc |δ * (a 0 + a 1 + a 2)| = |δ| * |a 0 + a 1 + a 2| := abs_mul _ _
        _ ≤ ((1 / 6 : ℝ) * |a 0 + a 1 + a 2|) * |a 0 + a 1 + a 2| :=
            mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
        _ = (1 / 6 : ℝ) * (a 0 + a 1 + a 2) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
    have hsq : ‖plGradPhi n z - plGradPhi n w‖ ^ 2 ≤ ((3 / 2 : ℝ) * ‖z - w‖) ^ 2 := by
      rw [hL, mul_pow, hR]
      have hsum3 : (a 0 + a 1 + a 2) ^ 2 ≤ 3 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) := by
        linarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 1 - a 2), sq_nonneg (a 0 - a 2)]
      have h1 : (a 0 + δ) ^ 2 + (a 1 + δ) ^ 2 + (a 2 + δ) ^ 2 =
          (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) + 2 * (δ * (a 0 + a 1 + a 2)) + 3 * δ ^ 2 := by ring
      have h2 : δ * (a 0 + a 1 + a 2) ≤ (1 / 6 : ℝ) * (a 0 + a 1 + a 2) ^ 2 :=
        (abs_le.mp hcross).2
      linarith [h1, h2, hδ_sq, hsum3, sq_nonneg (b 0), sq_nonneg (b 1), sq_nonneg (b 2)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma plFusion_smooth :
    TauCeti.HasLipschitzGrad (3 / 4 : ℝ) (fusionObj plPhi) (fusionGrad plGradPhi) :=
  (hasLipschitzGrad_fusionObj (by decide) plPhi_smooth).mono (by norm_num)

/-- Joint non-vacuity of repaired Theorem 2 (`efvfl_pl_convergence`): constructs an explicit
two-client (`K = 2`), two-sample (`N = 2`), proper mini-batch (`B = 1 < 2`) VFL instance on
`infinitePiMeasure` with `Optimization.randKMeasure` batch sampling, stochastic QSGD compression
`Optimization.qsgdApply` (`α = 1 / 2`) under `Optimization.unitCubeMeasure`, and non-quadratic
coupled loss satisfying `IsPolyakLojasiewicz (1 / 6) 0`, `HasLipschitzGrad 3`,
`HasBoundedTensorDeriv` (`H_bound = 2`), `σ = 3 > 0`, and `0 = fStar < f x₀`, jointly satisfying
every hypothesis of `efvfl_pl_convergence` and concluding linear convergence for all `T : ℕ`. -/
theorem exists_efvfl_pl_instantiation :
    ∃ (d : Fin 3 → ℕ) (E_client : Fin 2 → ℕ)
      (φ : Fin 2 → SampleEmbed 2 (Fin.cons (α := fun _ ↦ ℕ) (d 0) E_client) → ℝ)
      (h_client : ∀ j : Fin 2,
        Fin 2 → ParamBlock (d j.succ) → EuclideanSpace ℝ (Fin (E_client j)))
      (dh : ∀ k : Fin 3, Fin 2 → ParamBlock (d k) →
        (ParamBlock (d k) →L[ℝ]
          EuclideanSpace ℝ (Fin (Fin.cons (α := fun _ ↦ ℕ) (d 0) E_client k))))
      (grad_φ : Fin 2 → SampleEmbed 2 (Fin.cons (α := fun _ ↦ ℕ) (d 0) E_client) →
        SampleEmbed 2 (Fin.cons (α := fun _ ↦ ℕ) (d 0) E_client))
      (grad_f : ParamSpace 2 d → ParamSpace 2 d)
      (L μ fStar H_bound α η σ : ℝ) (x₀ : ParamSpace 2 d),
      let E := Fin.cons (α := fun _ ↦ ℕ) (d 0) E_client
      let h := withServerId h_client; let H := blockMap h; let DH := blockDeriv dh
      let f := vflObj φ h; let Φ := fusionObj φ; let grad_Φ := fusionGrad grad_φ
      let μ_comp := fun k : Fin 3 ↦ Optimization.unitCubeMeasure (Fin 2 × Fin (E k))
      let C := fun k : Fin 3 ↦ Optimization.qsgdApply (ι := Fin 2 × Fin (E k)) 2
      let hBN : 1 ≤ 2 := by decide
      let ℙ := infinitePiMeasure hBN μ_comp
      let initComp := infinitePiInitComp C
      let gTilde := infinitePiMiniBatch h dh grad_φ
      let stepComp := infinitePiStepComp C
      IsProbabilityMeasure ℙ ∧ 0 < L ∧ 0 < μ ∧ 0 < H_bound ∧ α ∈ Set.Ioo 0 1 ∧ 0 < σ ∧ 0 < η ∧
      η * μ < α ^ 2 ∧
      η ^ 2 * L ^ 2 * (betaStarPL α * (2 : ℝ) * H_bound ^ 4 - μ / L) +
        η * (μ + α ^ 2 * L) ≤ α ^ 2 ∧
      fStar < f x₀ ∧ TauCeti.HasLipschitzGrad L f grad_f ∧ TauCeti.HasLipschitzGrad L Φ grad_Φ ∧
      (∀ k, HasBoundedTensorDeriv (H k) (DH k) H_bound) ∧
      TauCeti.IsPolyakLojasiewicz μ fStar f grad_f ∧
      (∀ k, StronglyMeasurable (fun ω ↦ initComp k ω (H k (x₀ k)))) ∧
      (∀ k, Optimization.IsContractiveCompressor (initComp k) ℙ α) ∧
      (∀ t : ℕ, IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
        (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
          (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
        (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
          (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))) ∧
      (∀ t : ℕ, HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
        (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
          (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
        (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
          (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ 1) ∧
      (∀ t : ℕ, ∀ k, StronglyMeasurable (fun ω ↦
        stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
          efvflSurrogate H x₀ η initComp gTilde stepComp t ω k))) ∧
      (∀ t : ℕ, ∀ k, Optimization.IsCondContractiveCompressor
        (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) α) ∧
      0 < plLyapunovWeight α (optEpsPL α) η μ (2 : ℝ) H_bound L ∧
      (∀ T : ℕ,
        lyapunovVal ℙ f fStar (plLyapunovWeight α (optEpsPL α) η μ (2 : ℝ) H_bound L) H
            (efvflParam H x₀ η initComp gTilde stepComp T)
            (efvflSurrogate H x₀ η initComp gTilde stepComp T) ≤
          (1 - η * μ) ^ T *
              lyapunovVal ℙ f fStar (plLyapunovWeight α (optEpsPL α) η μ (2 : ℝ) H_bound L) H
                (efvflParam H x₀ η initComp gTilde stepComp 0)
                (efvflSurrogate H x₀ η initComp gTilde stepComp 0) +
            σ ^ 2 / (2 * (1 : ℝ) * μ)) := by
  let h := withServerId (d := plD) plClientMap
  let H := blockMap h; let DH := blockDeriv plDH
  let grad_f := exactGrad H DH (fusionGrad plGradPhi)
  let x₀ : ParamSpace 2 plD := WithLp.toLp 2 fun k : Fin 3 ↦
    WithLp.toLp 2 fun i : Fin 2 ↦ if k = 0 ∧ i = 0 then (1 : ℝ) else 0
  obtain ⟨η_max, hη_max, hη_all⟩ := efvfl_pl_stepsize_nonempty 2 (L := 3) (μ := 1 / 6)
    (H_bound := 2) (α := 1 / 2) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
  let η : ℝ := η_max / 2
  have hη_mem : η ∈ Set.Ioo 0 η_max := ⟨half_pos hη_max, half_lt_self hη_max⟩
  have hη_spec := hη_all η hη_mem
  refine ⟨plD, plEClient, plPhi, plClientMap, plDH, plGradPhi, grad_f,
    3, 1 / 6, 0, 2, 1 / 2, η, 3, x₀, ?_⟩
  have hH : ∀ k : Fin 3, HasBoundedTensorDeriv (H k) (DH k) 2 := fun k ↦ by
    refine hasBoundedTensorDeriv_of_const_lin k h plDH (plLin k) (plMap_eq_plLin k)
      (fun _ _ ↦ rfl) (by norm_num) ?_
    simp only [Fintype.sum_prod_type, sum_fin_plE, Fin.sum_univ_two, plLin_apply,
      (pl0_ne_pl1 k).symm, ↓reduceIte, EuclideanSpace.single, PiLp.single_apply,
      zero_ne_one, one_ne_zero, mul_one, mul_zero]
    by_cases hk : k = 0
    · simp [hk]; norm_num
    · simp only [hk, ↓reduceIte, ← pow_mul]
      have hsq : ∀ n : Fin 2, ((-1 : ℝ) ^ ((k.1 - 1 + n.1) * 2)) = 1 := fun n ↦ by
        rw [mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
      simp_rw [hsq]; norm_num
  have hΦ : TauCeti.HasLipschitzGrad 3 (fusionObj plPhi) (fusionGrad plGradPhi) :=
    plFusion_smooth.mono (by norm_num)
  have hf_eq : vflObj plPhi h = fun x ↦ fusionObj plPhi (jointMap H x) :=
    funext (vflObj_eq_fusionObj_jointMap plPhi h)
  have hf : TauCeti.HasLipschitzGrad 3 (vflObj plPhi h) grad_f := by
    simpa [show (3 / 4 : ℝ) * 2 ^ 2 = 3 by norm_num] using
      hasLipschitzGrad_exactGrad_of_const_deriv plFusion_smooth hH
        (fun k x y ↦ ContinuousLinearMap.ext fun u ↦ PiLp.ext fun p ↦ by
          rw [blockDeriv_apply, blockDeriv_apply]; rfl) hf_eq
  have hnorm_sq (x : ParamSpace 2 plD) :
      ‖x‖ ^ 2 = (x 0 0 ^ 2 + x 0 1 ^ 2) + (x 1 0 ^ 2 + x 1 1 ^ 2) +
        (x 2 0 ^ 2 + x 2 1 ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2 (fun k ↦ ParamBlock (plD k)), Fin.sum_univ_three]
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hf_val : ∀ x : ParamSpace 2 plD,
      vflObj plPhi h x = (1 / 2 : ℝ) * ‖x‖ ^ 2 +
        (1 / 12 : ℝ) * (Real.sin (x 0 0 + x 1 0 + x 2 0)) ^ 2 := fun x ↦ by
    have hsn : ∀ n : Fin 2, ‖sampleMap h n x‖ ^ 2 = ‖x‖ ^ 2 := fun n ↦ by
      dsimp only [h]
      rw [hnorm_sq, PiLp.norm_sq_eq_of_L2 (fun k ↦ EuclideanSpace ℝ (Fin (plE k))),
        Fin.sum_univ_three]
      simp_rw [EuclideanSpace.real_norm_sq_eq, sum_fin_plE]
      simp only [sampleMap_apply, plH_pl0, plH_pl1, Fin.isValue, ↓reduceIte]
      have hne1 : (1 : Fin 3) ≠ 0 := by decide
      have hne2 : (2 : Fin 3) ≠ 0 := by decide
      have hsq (a : ℕ) (r : ℝ) : ((-1 : ℝ) ^ a * r) ^ 2 = r ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]
      simp only [hne1, hne2, ↓reduceIte, one_mul]
      rw [hsq, hsq]
    have hs : ∀ n : Fin 2, plSumCLM (sampleMap h n x) = x 0 0 + x 1 0 + x 2 0 := fun n ↦ by
      dsimp only [h]; simp only [plSumCLM, add_apply, ContinuousLinearMap.comp_apply,
        PiLp.proj_apply, sampleMap_apply]
      rw [plH_pl0 n 0, plH_pl0 n 1, plH_pl0 n 2]
    simp only [vflObj_apply, Fin.sum_univ_two, plPhi, hsn, hs, Fin.val_zero, pow_zero,
      Fin.val_one, pow_one]
    ring
  have hg_val : ∀ (x : ParamSpace 2 plD) (k : Fin 3) (m : Fin 2), grad_f x k m =
      if m = 0 then x k 0 + (1 / 12 : ℝ) * Real.sin (2 * (x 0 0 + x 1 0 + x 2 0)) else x k 1 := by
    intro x k m; dsimp only [grad_f, H, DH, h]; rw [exactGrad_apply_coord]
    have hs : ∀ n : Fin 2, plSumCLM (sampleMap (withServerId plClientMap) n x) =
        x 0 0 + x 1 0 + x 2 0 := fun n ↦ by
      simp only [plSumCLM, add_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
        sampleMap_apply]
      rw [plH_pl0 n 0, plH_pl0 n 1, plH_pl0 n 2]
    simp only [sum_fin_plE, fusionGrad_apply_apply, sampleRow_jointMap_blockMap, blockDeriv_apply,
      plDH, plGradPhi, ↓reduceIte, (pl0_ne_pl1 _).symm, hs, plLin_apply, EuclideanSpace.single,
      PiLp.single_apply, sampleMap_apply, plH_pl0, plH_pl1]
    have hm : m = 0 ∨ m = 1 := by rcases m with ⟨_ | _ | _, _⟩ <;> [left; right; omega] <;> rfl
    rcases hm with rfl | rfl
    · norm_num; ring
    · by_cases hk : k = 0
      · subst hk; norm_num; ring
      · have hsq0 : ((-1 : ℝ) ^ (k.1 - 1 + 0)) * ((-1 : ℝ) ^ (k.1 - 1 + 0)) = 1 := by
          rw [← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
        have hsq1 : ((-1 : ℝ) ^ (k.1 - 1 + 1)) * ((-1 : ℝ) ^ (k.1 - 1 + 1)) = 1 := by
          rw [← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
        simp only [hk, ↓reduceIte]; norm_num
        linear_combination (1 / 2 : ℝ) * x k 1 * hsq0 + (1 / 2 : ℝ) * x k 1 * hsq1
  have hpl : TauCeti.IsPolyakLojasiewicz (1 / 6) 0 (vflObj plPhi h) grad_f := by
    rw [TauCeti.isPolyakLojasiewicz_iff]
    refine ⟨by norm_num, fun x ↦ ⟨by rw [hf_val]; positivity, ?_⟩⟩
    let s := x 0 0 + x 1 0 + x 2 0
    have hsin_s : Real.sin s ^ 2 ≤ s ^ 2 := sq_le_sq.mpr Real.abs_sin_le_abs
    have hs_sq : s ^ 2 ≤ 3 * ‖x‖ ^ 2 := by
      rw [hnorm_sq]; nlinarith [sq_nonneg (x 0 0 - x 1 0), sq_nonneg (x 1 0 - x 2 0),
        sq_nonneg (x 0 0 - x 2 0), sq_nonneg (x 0 1), sq_nonneg (x 1 1), sq_nonneg (x 2 1)]
    have hf_ub : vflObj plPhi h x ≤ (3 / 4 : ℝ) * ‖x‖ ^ 2 := by rw [hf_val]; nlinarith
    have hsin2 : |Real.sin (2 * s)| ≤ 2 * |s| := by
      simpa [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
        Real.abs_sin_le_abs (x := 2 * s)
    have hprod : |s * Real.sin (2 * s)| ≤ 2 * s ^ 2 := by
      rw [abs_mul]; nlinarith [mul_le_mul_of_nonneg_left hsin2 (abs_nonneg s), sq_abs s]
    have hinner : (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ ⟪grad_f x, x⟫ := by
      have hid : ⟪grad_f x, x⟫ = ‖x‖ ^ 2 + (1 / 12 : ℝ) * s * Real.sin (2 * s) := by
        rw [PiLp.inner_apply, Fin.sum_univ_three, hnorm_sq]
        simp only [PiLp.inner_apply, Fin.sum_univ_two, hg_val, Fin.isValue, ↓reduceIte,
          one_ne_zero, RCLike.inner_apply, conj_trivial]
        dsimp only [s]; ring
      linarith [(abs_le.mp hprod).1]
    have hcs : (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ ‖grad_f x‖ * ‖x‖ := hinner.trans (real_inner_le_norm _ _)
    have hgrad_lb : (1 / 4 : ℝ) * ‖x‖ ^ 2 ≤ ‖grad_f x‖ ^ 2 := by
      by_cases hx0 : ‖x‖ = 0
      · rw [hx0]; norm_num
      · have hsq : ((1 / 2 : ℝ) * ‖x‖ ^ 2) ^ 2 ≤ (‖grad_f x‖ * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hcs 2
        have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_ne_zero hx0
        nlinarith
    nlinarith
  have hx0_gt : (0 : ℝ) < vflObj plPhi h x₀ := by
    rw [hf_val]
    have hnorm : ‖x₀‖ ^ 2 = 1 := by rw [hnorm_sq]; simp [x₀]
    rw [hnorm]; positivity
  have hBatch_meas : ∀ S : Finset (Fin 2),
      Measurable (fun z : ParamSpace 2 plD × JointEmbed 2 2 plE ↦
        miniBatchSurrogateGrad plDH h plGradPhi S z.1 z.2) :=
    measurable_miniBatchSurrogateGrad plDH h plGradPhi (fun _ _ _ _ ↦ rfl)
      (fun k n ↦ by rw [show h k n = plLin k n from funext (plMap_eq_plLin k n)]
                    exact (plLin k n).continuous)
      (fun _ ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
          by_cases hi : i = pl0 k
          · simp only [hi, ↓reduceIte]
            have hpl0_c : Continuous fun z : SampleEmbed 2 plE ↦ z k (pl0 k) :=
              (PiLp.proj (𝕜 := ℝ) 2 _ (pl0 k)).continuous.comp
                (PiLp.proj (𝕜 := ℝ) 2 (fun j ↦ EuclideanSpace ℝ (Fin (plE j))) k).continuous
            have hsin_c : Continuous fun z : SampleEmbed 2 plE ↦
                (1 / 12 : ℝ) * Real.sin (2 * plSumCLM z) :=
              continuous_const.mul (Real.continuous_sin.comp
                (continuous_const.mul plSumCLM.continuous))
            exact (hpl0_c.add hsin_c).add continuous_const
          · simp only [hi, ↓reduceIte]
            exact (PiLp.proj (𝕜 := ℝ) 2 _ i).continuous.comp
              (PiLp.proj (𝕜 := ℝ) 2 (fun j ↦ EuclideanSpace ℝ (Fin (plE j))) k).continuous)))
  have hVar : ∀ (x' : ParamSpace 2 plD) (G' : JointEmbed 2 2 plE) (n : Fin 2),
      ‖(WithLp.toLp 2 fun k : Fin 3 ↦ (plDH k n (x' k)).adjoint
          (plGradPhi n (sampleRow (surrogateInput H G' x' k) n) k) : ParamSpace 2 plD) -
        surrogateGrad H DH (fusionGrad plGradPhi) x' G'‖ ≤ 3 := by
    intro x' G' n
    let v : Fin 2 → ParamSpace 2 plD := fun m ↦ WithLp.toLp 2 fun k ↦
      (plDH k m (x' k)).adjoint (plGradPhi m (sampleRow (surrogateInput H G' x' k) m) k)
    let s (k : Fin 3) (m : Fin 2) : ℝ := plSumCLM (sampleRow (surrogateInput H G' x' k) m)
    have hvm0 (m : Fin 2) (k : Fin 3) :
        v m k 0 = x' k 0 + (1 / 12 : ℝ) * Real.sin (2 * s k m) + (-1 : ℝ) ^ m.1 := by
      change (plLin k m).adjoint (plGradPhi m (sampleRow (surrogateInput H G' x' k) m) k) 0 = _
      rw [plLin_adjoint_apply]
      simp only [plGradPhi, ↓reduceIte, sampleRow_apply_apply, surrogateInput_same]
      change (H k (x' k)) (m, pl0 k) +
          (1 / 12 : ℝ) * Real.sin (2 * s k m) + (-1) ^ m.1 = _
      rw [blockMap_apply, plH_pl0]
    have hvm1 (m : Fin 2) (k : Fin 3) : v m k 1 = x' k 1 := by
      change (plLin k m).adjoint (plGradPhi m (sampleRow (surrogateInput H G' x' k) m) k) 1 = _
      dsimp only [H, h]; rw [plLin_adjoint_apply]
      simp only [one_ne_zero, ↓reduceIte, plGradPhi, sampleRow_apply_apply,
        surrogateInput_same, blockMap_apply, (pl0_ne_pl1 k).symm, plH_pl1]
      have hsq : (if k = 0 then (1 : ℝ) else (-1 : ℝ) ^ (k.1 - 1 + m.1)) ^ 2 = 1 := by
        split_ifs
        · norm_num
        · rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
      linear_combination x' k 1 * hsq
    have hbar : surrogateGrad H DH (fusionGrad plGradPhi) x' G' = (2 : ℝ)⁻¹ • ∑ m : Fin 2, v m := by
      dsimp only [H, DH]
      rw [← miniBatchSurrogateGrad_univ plDH h plGradPhi x' G', miniBatchSurrogateGrad_eq_sampleAvg,
        Finset.card_univ, Fintype.card_fin]
      norm_cast
    have hsq : ‖v n - surrogateGrad H DH (fusionGrad plGradPhi) x' G'‖ ^ 2 ≤ 3 ^ 2 := by
      rw [hbar, PiLp.norm_sq_eq_of_L2 (fun k ↦ ParamBlock (plD k)), Fin.sum_univ_three]
      have hblk (k : Fin 3) : ‖v n k - ((2 : ℝ)⁻¹ • (v 0 + v 1)) k‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        have h1 : (v n - (2 : ℝ)⁻¹ • (v 0 + v 1)) k 1 = 0 := by
          simp [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, hvm1]; ring
        change ((v n - (2 : ℝ)⁻¹ • (v 0 + v 1)) k 0) ^ 2 +
            ((v n - (2 : ℝ)⁻¹ • (v 0 + v 1)) k 1) ^ 2 ≤ (3 / 2 : ℝ) ^ 2
        rw [h1, zero_pow (by norm_num), add_zero]
        have h0_eq : (v n - (2 : ℝ)⁻¹ • (v 0 + v 1)) k 0 =
            ((1 / 12 : ℝ) * Real.sin (2 * s k n) - (2 : ℝ)⁻¹ *
              ((1 / 12 : ℝ) * Real.sin (2 * s k 0) + (1 / 12 : ℝ) * Real.sin (2 * s k 1))) +
              (-1 : ℝ) ^ n.1 := by
          simp [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, hvm0]; ring
        have habs : |(v n - (2 : ℝ)⁻¹ • (v 0 + v 1)) k 0| ≤ 3 / 2 := by
          rw [h0_eq]
          have hsin_n := abs_le.mp (Real.abs_sin_le_one (2 * s k n))
          have hsin_0 := abs_le.mp (Real.abs_sin_le_one (2 * s k 0))
          have hsin_1 := abs_le.mp (Real.abs_sin_le_one (2 * s k 1))
          have h2 : |(1 / 12 : ℝ) * Real.sin (2 * s k n) - (2 : ℝ)⁻¹ *
              ((1 / 12 : ℝ) * Real.sin (2 * s k 0) + (1 / 12 : ℝ) * Real.sin (2 * s k 1))| ≤
              1 / 6 := by rw [abs_le]; constructor <;> linarith
          have hpow : |(-1 : ℝ) ^ n.1| = 1 := by simp
          linarith [abs_add_le ((1 / 12 : ℝ) * Real.sin (2 * s k n) - (2 : ℝ)⁻¹ *
            ((1 / 12 : ℝ) * Real.sin (2 * s k 0) + (1 / 12 : ℝ) * Real.sin (2 * s k 1)))
            ((-1 : ℝ) ^ n.1)]
        exact (sq_le_sq.mpr (by rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)])).trans_eq rfl
      simp only [Fin.sum_univ_two, PiLp.sub_apply] at hblk ⊢; linarith [hblk 0, hblk 1, hblk 2]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hC : ∀ k : Fin 3, Optimization.IsContractiveCompressor (H := BlockEmbed 2 (plE k))
      (Optimization.qsgdApply (ι := Fin 2 × Fin (plE k)) 2)
      (Optimization.unitCubeMeasure (Fin 2 × Fin (plE k))) (1 / 2) := fun k ↦ by
    have hc := (isContractiveCompressor_qsgd_blockEmbed (N := 2) (E_k := plE k)
      (s := 2) (by norm_num)).1
    have hα : (Optimization.qsgdScale (2 * plE k) 2)⁻¹ = 1 / 2 := by
      have hcard : 2 * plE k = 4 := by rw [plE_eq]
      have hsqrt : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hcard, Optimization.qsgdScale_def]
      norm_num [hsqrt]
    rwa [hα] at hc
  have hC_meas : ∀ k : Fin 3, StronglyMeasurable (Function.uncurry
      (Optimization.qsgdApply (ι := Fin 2 × Fin (plE k)) 2)) := fun k ↦
    (isContractiveCompressor_qsgd_blockEmbed (N := 2) (E_k := plE k) (s := 2) (by norm_num)).2
  let μ_comp := fun k : Fin 3 ↦ Optimization.unitCubeMeasure (Fin 2 × Fin (plE k))
  let C := fun k : Fin 3 ↦ Optimization.qsgdApply (ι := Fin 2 × Fin (plE k)) 2
  let hBN : 1 ≤ 2 := by decide
  have hInit := infinitePi_initComp_contractive (B := 1) hBN μ_comp C hC hC_meas H x₀
  have hUnb := infinitePi_miniBatch_unbiased_and_var (K := 2) (N := 2) (B := 1)
    (by norm_num) hBN μ_comp C hC hC_meas h plDH plPhi plGradPhi hΦ hH
    (by norm_num) hBatch_meas hVar x₀ η
  have hStep := infinitePi_stepComp_meas_and_contractive (K := 2) (N := 2) (B := 1)
    (by norm_num) hBN μ_comp C hC hC_meas h plDH plPhi plGradPhi hΦ hH
    (by norm_num) hBatch_meas hVar x₀ η
  have : IsProbabilityMeasure (infinitePiMeasure hBN μ_comp) := hInit.1
  have hPL (T : ℕ) := efvfl_pl_convergence (N := 2) (B := 1) (L := 3) (μ := 1 / 6) (fStar := 0)
    (H_bound := 2) (α := 1 / 2) (η := η) (σ := 3) (T := T)
    (ℙ := infinitePiMeasure hBN μ_comp)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ hf hΦ hH hf_eq hpl
    hη_mem.1 hη_spec.1 hη_spec.2 x₀ (infinitePiInitComp C) (infinitePiMiniBatch h plDH plGradPhi)
    (infinitePiStepComp C) hInit.2.1 hInit.2.2 (fun t _ ↦ (hUnb t).1) (fun t _ ↦ (hUnb t).2)
    (fun t _ k ↦ (hStep t k).1) (fun t _ k ↦ (hStep t k).2)
  exact ⟨hInit.1, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num,
    hη_mem.1, hη_spec.1, hη_spec.2, hx0_gt, hf, hΦ, hH, hpl, hInit.2.1, hInit.2.2,
    fun t ↦ (hUnb t).1, fun t ↦ (hUnb t).2,
    fun t k ↦ (hStep t k).1, fun t k ↦ (hStep t k).2,
    by simpa using (hPL 0).1, fun T ↦ by simpa using (hPL T).2⟩

end JointInstantiations

end Papers.arxiv_2406_14420
