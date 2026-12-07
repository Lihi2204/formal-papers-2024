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

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2406_14420.Defs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Surrogate Offset Bounds, Generated Filtrations, and Conditional Moment Calculus

Deterministic public-label and private-label surrogate gradient offset bounds, natural generated
filtrations $\mathcal{F}_t$ and $\mathcal{F}'_t$ of the EF-VFL stochastic process, and conditional
expectation / second-moment calculus under unbiased bounded-variance stochastic updates for
Vertical Federated Learning with Compressed Error Feedback (`arXiv:2406.14420v3`), proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2406.14420».surrogate_offset_bound`,
  `Papers.«arxiv-2406.14420».private_surrogate_offset_bound_client`,
  `Papers.«arxiv-2406.14420».private_surrogate_offset_bound`,
  `Papers.«arxiv-2406.14420».grad_eq_exactGrad_of_comp`: deterministic public-label and
  private-label surrogate gradient offset bounds in terms of compression distortion, plus Fréchet
  gradient chain-rule uniqueness.
* `Papers.«arxiv-2406.14420».efvflSigma`, `Papers.«arxiv-2406.14420».efvflPostStepSigma`,
  `Papers.«arxiv-2406.14420».isCondContractiveCompressor_mono_measurableSpace`: natural generated
  filtrations $\mathcal{F}_t$ and $\mathcal{F}'_t$ of the EF-VFL trajectory and sub-$\sigma$-algebra
  antitonicity of conditional contractive compressors.
* `Papers.«arxiv-2406.14420».IsUnbiasedUpdate`, `Papers.«arxiv-2406.14420».HasBoundedUpdateVar`,
  `Papers.«arxiv-2406.14420».condExp_inner_eq_of_isUnbiasedUpdate`,
  `Papers.«arxiv-2406.14420».integral_inner_eq_of_isUnbiasedUpdate`,
  `Papers.«arxiv-2406.14420».condExp_norm_sq_le_of_unbiased_boundedVar`,
  `Papers.«arxiv-2406.14420».integral_norm_sq_le_of_unbiased_boundedVar`: conditional unbiasedness,
  bounded conditional variance, inner-product pull-out, and conditional/unconditional second-moment
  bounds.

## Source correspondence

* `convergence_guarantees.tex:47-55` (`\label{lemma:surrogate_offset_bound}`,
  `\label{eq:surrogate_offset_bound}`), `proof.tex:72-120` (`\label{app:lemma1_proof}`):
  `surrogate_offset_bound`, `private_surrogate_offset_bound_client`,
  `private_surrogate_offset_bound`, `grad_eq_exactGrad_of_comp`.
* `convergence_guarantees.tex:8-43` (`\label{ass:unbiased_grad}`, `\label{ass:bounded_var}`),
  `proof.tex:57-66, 167-171, 215-226`: `efvflSigma`, `efvflPostStepSigma`,
  `isCondContractiveCompressor_mono_measurableSpace`, `IsUnbiasedUpdate`, `HasBoundedUpdateVar`,
  `condExp_inner_eq_of_isUnbiasedUpdate`, `integral_inner_eq_of_isUnbiasedUpdate`,
  `condExp_norm_sq_le_of_unbiased_boundedVar`, `integral_norm_sq_le_of_unbiased_boundedVar`.
-/

public section

namespace Papers.arxiv_2406_14420

open Filter MeasureTheory Metric Set Topology WithLp
open scoped RealInnerProductSpace ENNReal

/-! ### Deterministic surrogate offset bounds and gradient chain-rule uniqueness -/

section SurrogateOffset

variable {K N : ℕ} {d E : Fin (K + 1) → ℕ}

private lemma sum_sum_erase_eq_mul_sum (f : Fin (K + 1) → ℝ) :
    (∑ k : Fin (K + 1), ∑ j ∈ Finset.univ.erase k, f j) = (K : ℝ) * ∑ j : Fin (K + 1), f j := by
  have h1 : ∀ k : Fin (K + 1),
      f k + ∑ j ∈ Finset.univ.erase k, f j = ∑ j : Fin (K + 1), f j := fun k ↦
    Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)
  have h2 : (∑ k : Fin (K + 1), f k) + ∑ k : Fin (K + 1), ∑ j ∈ Finset.univ.erase k, f j =
      ((K + 1 : ℕ) : ℝ) * ∑ j : Fin (K + 1), f j := by
    rw [← Finset.sum_add_distrib]
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast at h2
  linarith

private lemma norm_coord_le_norm_jointEmbed (Z : JointEmbed K N E) (k : Fin (K + 1)) :
    ‖Z k‖ ≤ ‖Z‖ := by
  have hsq : ‖Z k‖ ^ 2 ≤ ‖Z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun j : Fin (K + 1) ↦ BlockEmbed N (E j)) Z]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖Z j‖) (Finset.mem_univ k)
  nlinarith [norm_nonneg (Z k), norm_nonneg Z]

/-- Deterministic public-label surrogate offset bound: under $L$-smoothness of $\Phi$ and
$H_{\mathrm{bound}}$-bounded tensor derivatives of $\{\bm{H}_k\}_{k=0}^K$, the squared Euclidean
offset between `surrogateGrad` and `exactGrad` is at most
$K H_{\mathrm{bound}}^2 L^2 D$. -/
theorem surrogate_offset_bound
    {Φ : JointEmbed K N E → ℝ} {grad_Φ : JointEmbed K N E → JointEmbed K N E}
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {L H_bound : ℝ}
    (hΦ : TauCeti.HasLipschitzGrad L Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (x : ParamSpace K d) (G : JointEmbed K N E) :
    ‖surrogateGrad H DH grad_Φ x G - exactGrad H DH grad_Φ x‖ ^ 2 ≤
      (K : ℝ) * H_bound ^ 2 * L ^ 2 * totalDistortion H x G := by
  have hHb : 0 ≤ H_bound := (hH 0).nonneg
  have hblock : ∀ k : Fin (K + 1),
      ‖surrogateGrad H DH grad_Φ x G k - exactGrad H DH grad_Φ x k‖ ^ 2 ≤
        H_bound ^ 2 * L ^ 2 * ∑ j ∈ Finset.univ.erase k, blockDistortion H x G j := by
    intro k
    rw [surrogateGrad_apply, exactGrad_apply, ← map_sub]
    have hadj := (hH k).norm_adjoint_apply_le (x k)
      (grad_Φ (surrogateInput H G x k) k - grad_Φ (jointMap H x) k)
    have hcoord :
        ‖grad_Φ (surrogateInput H G x k) k - grad_Φ (jointMap H x) k‖ ≤
          L * ‖surrogateInput H G x k - jointMap H x‖ :=
      (norm_coord_le_norm_jointEmbed
        (grad_Φ (surrogateInput H G x k) - grad_Φ (jointMap H x)) k).trans
        (hΦ.lipschitz (surrogateInput H G x k) (jointMap H x))
    have hnorm := hadj.trans (mul_le_mul_of_nonneg_left hcoord hHb)
    calc
      ‖(DH k (x k)).adjoint
          (grad_Φ (surrogateInput H G x k) k - grad_Φ (jointMap H x) k)‖ ^ 2
        ≤ (H_bound * (L * ‖surrogateInput H G x k - jointMap H x‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = H_bound ^ 2 * L ^ 2 * ‖surrogateInput H G x k - jointMap H x‖ ^ 2 := by ring
      _ = H_bound ^ 2 * L ^ 2 * ∑ j ∈ Finset.univ.erase k, blockDistortion H x G j := by
          rw [norm_surrogateInput_sub_jointMap_sq]
  calc
    ‖surrogateGrad H DH grad_Φ x G - exactGrad H DH grad_Φ x‖ ^ 2
      = ∑ k : Fin (K + 1), ‖surrogateGrad H DH grad_Φ x G k - exactGrad H DH grad_Φ x k‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        rfl
    _ ≤ ∑ k : Fin (K + 1),
          H_bound ^ 2 * L ^ 2 * ∑ j ∈ Finset.univ.erase k, blockDistortion H x G j :=
        Finset.sum_le_sum fun k _ ↦ hblock k
    _ = H_bound ^ 2 * L ^ 2 *
          ∑ k : Fin (K + 1), ∑ j ∈ Finset.univ.erase k, blockDistortion H x G j := by
        rw [← Finset.mul_sum]
    _ = (K : ℝ) * H_bound ^ 2 * L ^ 2 * totalDistortion H x G := by
        rw [sum_sum_erase_eq_mul_sum, totalDistortion_def]
        ring

/-- Tighter deterministic private-label surrogate offset bound retaining only client block
distortions $\sum_{j=1}^K D_j$. -/
theorem private_surrogate_offset_bound_client
    {Φ : JointEmbed K N E → ℝ} {grad_Φ : JointEmbed K N E → JointEmbed K N E}
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {L H_bound : ℝ}
    (hΦ : TauCeti.HasLipschitzGrad L Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (x : ParamSpace K d) (G : JointEmbed K N E) :
    ‖privateSurrogateGrad H DH grad_Φ x G - exactGrad H DH grad_Φ x‖ ^ 2 ≤
      ((K + 1 : ℕ) : ℝ) * H_bound ^ 2 * L ^ 2 * ∑ j : Fin K, blockDistortion H x G j.succ := by
  have hHb : 0 ≤ H_bound := (hH 0).nonneg
  have hblock : ∀ k : Fin (K + 1),
      ‖privateSurrogateGrad H DH grad_Φ x G k - exactGrad H DH grad_Φ x k‖ ^ 2 ≤
        H_bound ^ 2 * L ^ 2 * ∑ j : Fin K, blockDistortion H x G j.succ := by
    intro k
    rw [privateSurrogateGrad_apply, exactGrad_apply, ← map_sub]
    have hadj := (hH k).norm_adjoint_apply_le (x k)
      (grad_Φ (privateSurrogateInput H G x) k - grad_Φ (jointMap H x) k)
    have hcoord :
        ‖grad_Φ (privateSurrogateInput H G x) k - grad_Φ (jointMap H x) k‖ ≤
          L * ‖privateSurrogateInput H G x - jointMap H x‖ :=
      (norm_coord_le_norm_jointEmbed
        (grad_Φ (privateSurrogateInput H G x) - grad_Φ (jointMap H x)) k).trans
        (hΦ.lipschitz (privateSurrogateInput H G x) (jointMap H x))
    have hnorm := hadj.trans (mul_le_mul_of_nonneg_left hcoord hHb)
    calc
      ‖(DH k (x k)).adjoint
          (grad_Φ (privateSurrogateInput H G x) k - grad_Φ (jointMap H x) k)‖ ^ 2
        ≤ (H_bound * (L * ‖privateSurrogateInput H G x - jointMap H x‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = H_bound ^ 2 * L ^ 2 * ‖privateSurrogateInput H G x - jointMap H x‖ ^ 2 := by ring
      _ = H_bound ^ 2 * L ^ 2 * ∑ j : Fin K, blockDistortion H x G j.succ := by
          rw [norm_privateSurrogateInput_sub_jointMap_sq]
  calc
    ‖privateSurrogateGrad H DH grad_Φ x G - exactGrad H DH grad_Φ x‖ ^ 2
      = ∑ k : Fin (K + 1),
          ‖privateSurrogateGrad H DH grad_Φ x G k - exactGrad H DH grad_Φ x k‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        rfl
    _ ≤ ∑ _k : Fin (K + 1),
          H_bound ^ 2 * L ^ 2 * ∑ j : Fin K, blockDistortion H x G j.succ :=
        Finset.sum_le_sum fun k _ ↦ hblock k
    _ = ((K + 1 : ℕ) : ℝ) * H_bound ^ 2 * L ^ 2 *
          ∑ j : Fin K, blockDistortion H x G j.succ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Deterministic private-label surrogate offset bound in terms of `totalDistortion`:
`‖privateSurrogateGrad ... - exactGrad ...‖ ^ 2 ≤ (K + 1) * H_bound ^ 2 * L ^ 2 * D`. -/
theorem private_surrogate_offset_bound
    {Φ : JointEmbed K N E → ℝ} {grad_Φ : JointEmbed K N E → JointEmbed K N E}
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {L H_bound : ℝ}
    (hΦ : TauCeti.HasLipschitzGrad L Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (x : ParamSpace K d) (G : JointEmbed K N E) :
    ‖privateSurrogateGrad H DH grad_Φ x G - exactGrad H DH grad_Φ x‖ ^ 2 ≤
      ((K + 1 : ℕ) : ℝ) * H_bound ^ 2 * L ^ 2 * totalDistortion H x G := by
  refine (private_surrogate_offset_bound_client hΦ hH x G).trans ?_
  have hle : (∑ j : Fin K, blockDistortion H x G j.succ) ≤ totalDistortion H x G := by
    rw [totalDistortion_def, Fin.sum_univ_succ]
    linarith [blockDistortion_nonneg H x G 0]
  have hnonneg : 0 ≤ ((K + 1 : ℕ) : ℝ) * H_bound ^ 2 * L ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_left hle hnonneg

/-- Exact gradient identification: whenever $f(\bm{z}) = \Phi(\bm{H}(\bm{z}))$ and $f$ has
Fréchet gradient `grad_f`, uniqueness of Fréchet derivatives forces
`grad_f z = exactGrad H DH grad_Φ z`. -/
theorem grad_eq_exactGrad_of_comp
    {f : ParamSpace K d → ℝ} {grad_f : ParamSpace K d → ParamSpace K d}
    {Φ : JointEmbed K N E → ℝ} {grad_Φ : JointEmbed K N E → JointEmbed K N E}
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {L_f L_Φ H_bound : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f)
    (hΦ : TauCeti.HasLipschitzGrad L_Φ Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (hf_eq : f = fun z ↦ Φ (jointMap H z))
    (z : ParamSpace K d) :
    grad_f z = exactGrad H DH grad_Φ z := by
  have hd₁ : HasFDerivAt (fun y ↦ Φ (jointMap H y)) (innerSL ℝ (grad_f z)) z := by
    simpa [hf_eq] using hf.hasFDerivAt z
  have hd₂ : HasFDerivAt (fun y ↦ Φ (jointMap H y))
      (innerSL ℝ (exactGrad H DH grad_Φ z)) z :=
    hasFDerivAt_comp_jointMap_of_smooth hΦ hH z
  exact innerSL_inj.mp (hd₁.unique hd₂)

end SurrogateOffset

/-! ### Generated filtrations and sub-sigma-algebra contraction antitonicity -/

section Filtrations

variable {Ω : Type*} {K N : ℕ} {d E : Fin (K + 1) → ℕ}

/-- Natural history $\sigma$-algebra $\mathcal{F}_t = \sigma(\bm{G}^0, \bm{x}^1, \bm{G}^1, \dots,
\bm{x}^t, \bm{G}^t)$ generated by the EF-VFL iterates and compression states up to step $t$. -/
@[instance_reducible]
noncomputable def efvflSigma
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x₀ : ParamSpace K d) (η : ℝ)
    (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (t : ℕ) : MeasurableSpace Ω :=
  ⨆ s ∈ Finset.range (t + 1),
    (MeasurableSpace.comap (efvflParam H x₀ η initComp gTilde stepComp s) inferInstance ⊔
      MeasurableSpace.comap (efvflSurrogate H x₀ η initComp gTilde stepComp s) inferInstance)

theorem efvflSigma_def
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x₀ : ParamSpace K d) (η : ℝ)
    (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (t : ℕ) :
    efvflSigma H x₀ η initComp gTilde stepComp t =
      ⨆ s ∈ Finset.range (t + 1),
        (MeasurableSpace.comap (efvflParam H x₀ η initComp gTilde stepComp s) inferInstance ⊔
          MeasurableSpace.comap
            (efvflSurrogate H x₀ η initComp gTilde stepComp s) inferInstance) := by
  rfl

/-- Post-parameter-step $\sigma$-algebra
$\mathcal{F}'_t = \sigma(\mathcal{F}_t, \bm{x}^{t+1})$ conditioning the step-$t$ compression
operators. -/
@[instance_reducible]
noncomputable def efvflPostStepSigma
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x₀ : ParamSpace K d) (η : ℝ)
    (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (t : ℕ) : MeasurableSpace Ω :=
  efvflSigma H x₀ η initComp gTilde stepComp t ⊔
    MeasurableSpace.comap (efvflParam H x₀ η initComp gTilde stepComp (t + 1)) inferInstance

theorem efvflPostStepSigma_def
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x₀ : ParamSpace K d) (η : ℝ)
    (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (t : ℕ) :
    efvflPostStepSigma H x₀ η initComp gTilde stepComp t =
      efvflSigma H x₀ η initComp gTilde stepComp t ⊔
        MeasurableSpace.comap
          (efvflParam H x₀ η initComp gTilde stepComp (t + 1)) inferInstance := by
  rfl

/-- Monotonicity of `efvflSigma`: for $s \le t$, $\mathcal{F}_s \le \mathcal{F}_t$. -/
theorem efvflSigma_mono
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x₀ : ParamSpace K d) (η : ℝ)
    (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    {s t : ℕ} (hst : s ≤ t) :
    efvflSigma H x₀ η initComp gTilde stepComp s ≤
      efvflSigma H x₀ η initComp gTilde stepComp t := by
  rw [efvflSigma_def, efvflSigma_def]
  exact biSup_mono (Finset.range_mono (Nat.add_le_add_right hst 1))

/-- Inclusion $\mathcal{F}_t \le \mathcal{F}'_t$. -/
theorem efvflSigma_le_postStepSigma
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x₀ : ParamSpace K d) (η : ℝ)
    (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (t : ℕ) :
    efvflSigma H x₀ η initComp gTilde stepComp t ≤
      efvflPostStepSigma H x₀ η initComp gTilde stepComp t :=
  le_sup_left

/-- Inclusion $\mathcal{F}'_t \le \mathcal{F}_{t+1}$. -/
theorem efvflPostStepSigma_le_succ
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x₀ : ParamSpace K d) (η : ℝ)
    (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (t : ℕ) :
    efvflPostStepSigma H x₀ η initComp gTilde stepComp t ≤
      efvflSigma H x₀ η initComp gTilde stepComp (t + 1) := by
  rw [efvflPostStepSigma_def]
  refine sup_le (efvflSigma_mono H x₀ η initComp gTilde stepComp (Nat.le_succ t)) ?_
  rw [efvflSigma_def]
  have hmem : t + 1 ∈ Finset.range (t + 1 + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
  exact le_sup_left.trans (le_biSup
    (fun s ↦ MeasurableSpace.comap (efvflParam H x₀ η initComp gTilde stepComp s) inferInstance ⊔
      MeasurableSpace.comap (efvflSurrogate H x₀ η initComp gTilde stepComp s) inferInstance)
    hmem)

/-- `efvflParam ... s` is $\mathcal{F}_t$-strongly measurable whenever $s \le t$. -/
theorem stronglyMeasurable_efvflParam_sigma
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x₀ : ParamSpace K d) (η : ℝ)
    (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    {s t : ℕ} (hst : s ≤ t) :
    StronglyMeasurable[efvflSigma H x₀ η initComp gTilde stepComp t]
      (efvflParam H x₀ η initComp gTilde stepComp s) := by
  let _ : MeasurableSpace Ω := efvflSigma H x₀ η initComp gTilde stepComp t
  refine Measurable.stronglyMeasurable ?_
  refine (comap_measurable _).mono ?_ le_rfl
  rw [efvflSigma_def]
  have hmem : s ∈ Finset.range (t + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hst)
  exact le_sup_left.trans (le_biSup
    (fun r ↦ MeasurableSpace.comap (efvflParam H x₀ η initComp gTilde stepComp r) inferInstance ⊔
      MeasurableSpace.comap (efvflSurrogate H x₀ η initComp gTilde stepComp r) inferInstance)
    hmem)

/-- `efvflSurrogate ... s` is $\mathcal{F}_t$-strongly measurable whenever $s \le t$. -/
theorem stronglyMeasurable_efvflSurrogate_sigma
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x₀ : ParamSpace K d) (η : ℝ)
    (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    {s t : ℕ} (hst : s ≤ t) :
    StronglyMeasurable[efvflSigma H x₀ η initComp gTilde stepComp t]
      (efvflSurrogate H x₀ η initComp gTilde stepComp s) := by
  let _ : MeasurableSpace Ω := efvflSigma H x₀ η initComp gTilde stepComp t
  refine Measurable.stronglyMeasurable ?_
  refine (comap_measurable _).mono ?_ le_rfl
  rw [efvflSigma_def]
  have hmem : s ∈ Finset.range (t + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hst)
  exact le_sup_right.trans (le_biSup
    (fun r ↦ MeasurableSpace.comap (efvflParam H x₀ η initComp gTilde stepComp r) inferInstance ⊔
      MeasurableSpace.comap (efvflSurrogate H x₀ η initComp gTilde stepComp r) inferInstance)
    hmem)

/-- `efvflParam ... (t + 1)` is $\mathcal{F}'_t$-strongly measurable. -/
theorem stronglyMeasurable_efvflParam_succ_postStepSigma
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x₀ : ParamSpace K d) (η : ℝ)
    (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (t : ℕ) :
    StronglyMeasurable[efvflPostStepSigma H x₀ η initComp gTilde stepComp t]
      (efvflParam H x₀ η initComp gTilde stepComp (t + 1)) := by
  let _ : MeasurableSpace Ω := efvflPostStepSigma H x₀ η initComp gTilde stepComp t
  exact Measurable.stronglyMeasurable ((comap_measurable _).mono le_sup_right le_rfl)

/-- `efvflSurrogate ... t` is $\mathcal{F}'_t$-strongly measurable. -/
theorem stronglyMeasurable_efvflSurrogate_postStepSigma
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x₀ : ParamSpace K d) (η : ℝ)
    (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (t : ℕ) :
    StronglyMeasurable[efvflPostStepSigma H x₀ η initComp gTilde stepComp t]
      (efvflSurrogate H x₀ η initComp gTilde stepComp t) :=
  (stronglyMeasurable_efvflSurrogate_sigma H x₀ η initComp gTilde stepComp le_rfl).mono
    (efvflSigma_le_postStepSigma H x₀ η initComp gTilde stepComp t)

/-- Sub-$\sigma$-algebra antitonicity of `Optimization.IsCondContractiveCompressor`: if $C$ is
conditionally $\alpha$-contractive given $\mathcal{G}'$ and $\mathcal{G} \le \mathcal{G}' \le
m_\Omega$, then $C$ is conditionally $\alpha$-contractive given $\mathcal{G}$. -/
theorem isCondContractiveCompressor_mono_measurableSpace
    {Ω V : Type*} {𝒢 𝒢' mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω}
    [NormedAddCommGroup V] [IsFiniteMeasure ℙ]
    {C : Ω → V → V} {α : ℝ}
    (hle : 𝒢 ≤ 𝒢') (h𝒢' : 𝒢' ≤ mΩ)
    (hC : Optimization.IsCondContractiveCompressor 𝒢' ℙ C α) :
    Optimization.IsCondContractiveCompressor 𝒢 ℙ C α := by
  rw [Optimization.isCondContractiveCompressor_iff]
  intro v hv_sm hv_mem
  have hv_sm' : StronglyMeasurable[𝒢'] v := hv_sm.mono hle
  have hmem : MemLp (fun ω ↦ C ω (v ω)) 2 ℙ := hC.memLp_comp hv_sm' hv_mem
  refine ⟨hmem, ?_⟩
  have hv_int : Integrable (fun ω ↦ (1 - α) * ‖v ω‖ ^ 2) ℙ :=
    ((memLp_two_iff_integrable_sq_norm hv_mem.aestronglyMeasurable).mp hv_mem).const_mul (1 - α)
  have hce := hC.condExp_norm_sub_sq_ae_le hv_sm' hv_mem
  have hmono :
      ℙ[ℙ[fun ω ↦ ‖C ω (v ω) - v ω‖ ^ 2 | 𝒢'] | 𝒢] ≤ᵐ[ℙ]
        ℙ[fun ω ↦ (1 - α) * ‖v ω‖ ^ 2 | 𝒢] :=
    condExp_mono integrable_condExp hv_int hce
  have htower :
      ℙ[fun ω ↦ ‖C ω (v ω) - v ω‖ ^ 2 | 𝒢] =ᵐ[ℙ]
        ℙ[ℙ[fun ω ↦ ‖C ω (v ω) - v ω‖ ^ 2 | 𝒢'] | 𝒢] :=
    (condExp_condExp_of_le hle h𝒢').symm
  have hrhs :
      ℙ[fun ω ↦ (1 - α) * ‖v ω‖ ^ 2 | 𝒢] = fun ω ↦ (1 - α) * ‖v ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable (hle.trans h𝒢') ((hv_sm.norm.pow 2).const_mul (1 - α)) hv_int
  exact htower.trans_le (hrhs ▸ hmono)

end Filtrations

/-! ### Conditional unbiasedness, bounded variance, and second-moment calculus -/

section StochasticAssumptions

variable {K : ℕ} {d : Fin (K + 1) → ℕ}

/-- Conditional unbiasedness assumption ($\mathbb{E}[\tilde{\bm{g}} \mid \mathcal{G}] = \bm{g}$)
bundled with ambient $m_\Omega$-strong measurability and $L^2(\mathbb{P})$ integrability of the
stochastic update vector `gHat`. -/
def IsUnbiasedUpdate {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℙ : Measure[mΩ] Ω) (𝒢 : MeasurableSpace Ω)
    (gHat gDet : Ω → ParamSpace K d) : Prop :=
  StronglyMeasurable[mΩ] gHat ∧ MemLp gHat 2 ℙ ∧ ℙ[gHat | 𝒢] =ᵐ[ℙ] gDet

theorem isUnbiasedUpdate_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℙ : Measure[mΩ] Ω) (𝒢 : MeasurableSpace Ω)
    (gHat gDet : Ω → ParamSpace K d) :
    IsUnbiasedUpdate ℙ 𝒢 gHat gDet =
      (StronglyMeasurable[mΩ] gHat ∧ MemLp gHat 2 ℙ ∧ ℙ[gHat | 𝒢] =ᵐ[ℙ] gDet) := by
  rfl

@[simp, grind =]
theorem isUnbiasedUpdate_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℙ : Measure[mΩ] Ω} {𝒢 : MeasurableSpace Ω}
    {gHat gDet : Ω → ParamSpace K d} :
    IsUnbiasedUpdate ℙ 𝒢 gHat gDet ↔
      StronglyMeasurable[mΩ] gHat ∧ MemLp gHat 2 ℙ ∧ ℙ[gHat | 𝒢] =ᵐ[ℙ] gDet := by
  rfl

/-- Conditional bounded-variance assumption
($\mathbb{E}[\|\tilde{\bm{g}} - \bm{g}\|^2 \mid \mathcal{G}] \le \sigma^2 / B$ almost surely, with
$\sigma \ge 0$ and mini-batch size $B \ge 1$). -/
def HasBoundedUpdateVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℙ : Measure[mΩ] Ω) (𝒢 : MeasurableSpace Ω)
    (gHat gDet : Ω → ParamSpace K d) (σ : ℝ) (B : ℕ) : Prop :=
  0 ≤ σ ∧ 1 ≤ B ∧
    (ℙ[fun ω ↦ ‖gHat ω - gDet ω‖ ^ 2 | 𝒢] ≤ᵐ[ℙ] fun _ ↦ σ ^ 2 / (B : ℝ))

theorem hasBoundedUpdateVar_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℙ : Measure[mΩ] Ω) (𝒢 : MeasurableSpace Ω)
    (gHat gDet : Ω → ParamSpace K d) (σ : ℝ) (B : ℕ) :
    HasBoundedUpdateVar ℙ 𝒢 gHat gDet σ B =
      (0 ≤ σ ∧ 1 ≤ B ∧
        (ℙ[fun ω ↦ ‖gHat ω - gDet ω‖ ^ 2 | 𝒢] ≤ᵐ[ℙ] fun _ ↦ σ ^ 2 / (B : ℝ))) := by
  rfl

@[simp, grind =]
theorem hasBoundedUpdateVar_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℙ : Measure[mΩ] Ω} {𝒢 : MeasurableSpace Ω}
    {gHat gDet : Ω → ParamSpace K d} {σ : ℝ} {B : ℕ} :
    HasBoundedUpdateVar ℙ 𝒢 gHat gDet σ B ↔
      0 ≤ σ ∧ 1 ≤ B ∧
        (ℙ[fun ω ↦ ‖gHat ω - gDet ω‖ ^ 2 | 𝒢] ≤ᵐ[ℙ] fun _ ↦ σ ^ 2 / (B : ℝ)) := by
  rfl

private noncomputable def paramCoordCLM (k : Fin (K + 1)) (m : Fin (d k)) :
    ParamSpace K d →L[ℝ] ℝ :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (d k) ↦ ℝ) m).comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun j : Fin (K + 1) ↦ ParamBlock (d j)) k)

private lemma paramSpace_inner_eq_sum_coords (x y : ParamSpace K d) :
    ⟪x, y⟫ =
      ∑ k : Fin (K + 1), ∑ m : Fin (d k), paramCoordCLM k m x * paramCoordCLM k m y := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [paramCoordCLM, mul_comm]

/-- Conditional inner-product pull-out under `IsUnbiasedUpdate`: for any $\mathcal{G}$-strongly
measurable $L^2(\mathbb{P})$ random vector `u`,
$\mathbb{E}[\langle u, \tilde{\bm{g}} \rangle \mid \mathcal{G}] = \langle u, \bm{g} \rangle$
almost surely. -/
theorem condExp_inner_eq_of_isUnbiasedUpdate
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω} {𝒢 : MeasurableSpace Ω}
    [IsProbabilityMeasure ℙ]
    {u gHat gDet : Ω → ParamSpace K d}
    (hu_sm : StronglyMeasurable[𝒢] u) (hu_mem : MemLp u 2 ℙ)
    (hunb : IsUnbiasedUpdate ℙ 𝒢 gHat gDet) :
    ℙ[fun ω ↦ ⟪u ω, gHat ω⟫ | 𝒢] =ᵐ[ℙ] fun ω ↦ ⟪u ω, gDet ω⟫ := by
  rcases isUnbiasedUpdate_iff.mp hunb with ⟨_, hgHat_mem, hgHat_ce⟩
  have hgHat_int : Integrable gHat ℙ :=
    memLp_one_iff_integrable.mp (hgHat_mem.mono_exponent one_le_two)
  have hterm : ∀ (k : Fin (K + 1)) (m : Fin (d k)),
      ℙ[fun ω ↦ paramCoordCLM k m (u ω) * paramCoordCLM k m (gHat ω) | 𝒢] =ᵐ[ℙ]
        fun ω ↦ paramCoordCLM k m (u ω) * paramCoordCLM k m (gDet ω) := by
    intro k m
    let L := paramCoordCLM (d := d) k m
    have hu_c_sm : StronglyMeasurable[𝒢] (fun ω ↦ L (u ω)) :=
      L.continuous.comp_stronglyMeasurable hu_sm
    have hu_c_mem : MemLp (fun ω ↦ L (u ω)) 2 ℙ := hu_mem.continuousLinearMap_comp L
    have hg_c_mem : MemLp (fun ω ↦ L (gHat ω)) 2 ℙ := hgHat_mem.continuousLinearMap_comp L
    have hg_c_int : Integrable (fun ω ↦ L (gHat ω)) ℙ := L.integrable_comp hgHat_int
    have hmul_int : Integrable ((fun ω ↦ L (u ω)) * (fun ω ↦ L (gHat ω))) ℙ :=
      hu_c_mem.integrable_mul hg_c_mem
    have hpull :
        ℙ[(fun ω ↦ L (u ω)) * (fun ω ↦ L (gHat ω)) | 𝒢] =ᵐ[ℙ]
          (fun ω ↦ L (u ω)) * ℙ[fun ω ↦ L (gHat ω) | 𝒢] :=
      condExp_mul_of_stronglyMeasurable_left hu_c_sm hmul_int hg_c_int
    have hcomm : (L ∘ ℙ[gHat | 𝒢]) =ᵐ[ℙ] ℙ[L ∘ gHat | 𝒢] :=
      L.comp_condExp_comm hgHat_int
    filter_upwards [hpull, hcomm, hgHat_ce] with ω h1 h2 h3
    change ℙ[(fun ω' ↦ L (u ω') * L (gHat ω')) | 𝒢] ω = L (u ω) * L (gDet ω)
    rw [show (fun ω' ↦ L (u ω') * L (gHat ω')) = (fun ω' ↦ L (u ω')) * (fun ω' ↦ L (gHat ω'))
      from rfl, h1]
    simp only [Pi.mul_apply]
    change L (u ω) * ℙ[⇑L ∘ gHat | 𝒢] ω = L (u ω) * L (gDet ω)
    rw [← h2]
    simp only [Function.comp_apply, h3]
  have hterm_int : ∀ (k : Fin (K + 1)) (m : Fin (d k)),
      Integrable (fun ω ↦ paramCoordCLM k m (u ω) * paramCoordCLM k m (gHat ω)) ℙ := by
    intro k m
    let L := paramCoordCLM (d := d) k m
    exact (hu_mem.continuousLinearMap_comp L).integrable_mul (hgHat_mem.continuousLinearMap_comp L)
  have hsum_k : ∀ k : Fin (K + 1),
      ℙ[fun ω ↦ ∑ m : Fin (d k), paramCoordCLM k m (u ω) * paramCoordCLM k m (gHat ω) | 𝒢] =ᵐ[ℙ]
        fun ω ↦ ∑ m : Fin (d k), paramCoordCLM k m (u ω) * paramCoordCLM k m (gDet ω) := by
    intro k
    have hs := condExp_finsetSum (s := Finset.univ)
      (f := fun (m : Fin (d k)) ω ↦ paramCoordCLM k m (u ω) * paramCoordCLM k m (gHat ω))
      (fun m _ ↦ hterm_int k m) 𝒢
    have heq :
        (∑ m : Fin (d k),
            ℙ[fun ω ↦ paramCoordCLM k m (u ω) * paramCoordCLM k m (gHat ω) | 𝒢]) =ᵐ[ℙ]
          fun ω ↦ ∑ m : Fin (d k), paramCoordCLM k m (u ω) * paramCoordCLM k m (gDet ω) := by
      have hall : ∀ᵐ ω ∂ℙ, ∀ m : Fin (d k),
          ℙ[fun ω' ↦ paramCoordCLM k m (u ω') * paramCoordCLM k m (gHat ω') | 𝒢] ω =
            paramCoordCLM k m (u ω) * paramCoordCLM k m (gDet ω) :=
        ae_all_iff.mpr fun m ↦ hterm k m
      filter_upwards [hall] with ω hω
      simp [Finset.sum_apply, hω]
    have hfun :
        (fun ω ↦ ∑ m : Fin (d k), paramCoordCLM k m (u ω) * paramCoordCLM k m (gHat ω)) =
          ∑ m : Fin (d k), fun ω ↦ paramCoordCLM k m (u ω) * paramCoordCLM k m (gHat ω) := by
      ext ω
      simp [Finset.sum_apply]
    rw [hfun]
    exact hs.trans heq
  have hsum_all := condExp_finsetSum (s := Finset.univ)
    (f := fun (k : Fin (K + 1)) ω ↦
      ∑ m : Fin (d k), paramCoordCLM k m (u ω) * paramCoordCLM k m (gHat ω))
    (fun k _ ↦ integrable_finsetSum Finset.univ fun m _ ↦ hterm_int k m) 𝒢
  have hall_k : ∀ᵐ ω ∂ℙ, ∀ k : Fin (K + 1),
      ℙ[fun ω' ↦ ∑ m : Fin (d k), paramCoordCLM k m (u ω') * paramCoordCLM k m (gHat ω') | 𝒢] ω =
        ∑ m : Fin (d k), paramCoordCLM k m (u ω) * paramCoordCLM k m (gDet ω) :=
    ae_all_iff.mpr hsum_k
  have hinner_eq :
      (fun ω ↦ ⟪u ω, gHat ω⟫) =
        ∑ k : Fin (K + 1), fun ω ↦
          ∑ m : Fin (d k), paramCoordCLM k m (u ω) * paramCoordCLM k m (gHat ω) := by
    ext ω
    rw [paramSpace_inner_eq_sum_coords]
    simp [Finset.sum_apply]
  rw [hinner_eq]
  refine hsum_all.trans ?_
  filter_upwards [hall_k] with ω hω
  rw [paramSpace_inner_eq_sum_coords]
  simp [Finset.sum_apply, hω]

/-- Unconditional expectation corollary of `condExp_inner_eq_of_isUnbiasedUpdate`. -/
theorem integral_inner_eq_of_isUnbiasedUpdate
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω} {𝒢 : MeasurableSpace Ω}
    [IsProbabilityMeasure ℙ] (h𝒢 : 𝒢 ≤ mΩ)
    {u gHat gDet : Ω → ParamSpace K d}
    (hu_sm : StronglyMeasurable[𝒢] u) (hu_mem : MemLp u 2 ℙ)
    (hunb : IsUnbiasedUpdate ℙ 𝒢 gHat gDet) :
    ∫ ω, ⟪u ω, gHat ω⟫ ∂ℙ = ∫ ω, ⟪u ω, gDet ω⟫ ∂ℙ := by
  rw [← integral_condExp h𝒢]
  exact integral_congr_ae (condExp_inner_eq_of_isUnbiasedUpdate hu_sm hu_mem hunb)

/-- Conditional second-moment bound under `IsUnbiasedUpdate` and `HasBoundedUpdateVar`:
$\mathbb{E}[\|\tilde{\bm{g}}\|^2 \mid \mathcal{G}] \le \|\bm{g}\|^2 + \sigma^2 / B$
almost surely. -/
theorem condExp_norm_sq_le_of_unbiased_boundedVar
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω} {𝒢 : MeasurableSpace Ω}
    [IsProbabilityMeasure ℙ] (h𝒢 : 𝒢 ≤ mΩ)
    {gHat gDet : Ω → ParamSpace K d} {σ : ℝ} {B : ℕ}
    (hgDet_sm : StronglyMeasurable[𝒢] gDet) (hgDet_mem : MemLp gDet 2 ℙ)
    (hunb : IsUnbiasedUpdate ℙ 𝒢 gHat gDet)
    (hvar : HasBoundedUpdateVar ℙ 𝒢 gHat gDet σ B) :
    ℙ[fun ω ↦ ‖gHat ω‖ ^ 2 | 𝒢] ≤ᵐ[ℙ] fun ω ↦ ‖gDet ω‖ ^ 2 + σ ^ 2 / (B : ℝ) := by
  rcases isUnbiasedUpdate_iff.mp hunb with ⟨_, hgHat_mem, _⟩
  rcases hasBoundedUpdateVar_iff.mp hvar with ⟨_, _, hvar_ce⟩
  have hsub_mem : MemLp (fun ω ↦ gHat ω - gDet ω) 2 ℙ := hgHat_mem.sub hgDet_mem
  have hsub_int : Integrable (fun ω ↦ ‖gHat ω - gDet ω‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm hsub_mem.aestronglyMeasurable).mp hsub_mem
  have hdet_int : Integrable (fun ω ↦ ‖gDet ω‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm hgDet_mem.aestronglyMeasurable).mp hgDet_mem
  have hinner_int : Integrable (fun ω ↦ ⟪gDet ω, gHat ω - gDet ω⟫) ℙ :=
    @MemLp.integrable_inner _ ℝ _ mΩ ℙ _ _ _ _ _ hgDet_mem hsub_mem
  have htwo_inner_int : Integrable (fun ω ↦ 2 * ⟪gDet ω, gHat ω - gDet ω⟫) ℙ :=
    hinner_int.const_mul 2
  have hdecomp :
      (fun ω ↦ ‖gHat ω‖ ^ 2) =
        ((fun ω ↦ ‖gDet ω‖ ^ 2) + (fun ω ↦ 2 * ⟪gDet ω, gHat ω - gDet ω⟫)) +
          fun ω ↦ ‖gHat ω - gDet ω‖ ^ 2 := by
    ext ω
    have h1 : gHat ω = gDet ω + (gHat ω - gDet ω) := by abel
    calc
      ‖gHat ω‖ ^ 2 = ‖gDet ω + (gHat ω - gDet ω)‖ ^ 2 := by rw [← h1]
      _ = ‖gDet ω‖ ^ 2 + 2 * ⟪gDet ω, gHat ω - gDet ω⟫ + ‖gHat ω - gDet ω‖ ^ 2 :=
        norm_add_sq_real (gDet ω) (gHat ω - gDet ω)
      _ = (((fun ω' ↦ ‖gDet ω'‖ ^ 2) + (fun ω' ↦ 2 * ⟪gDet ω', gHat ω' - gDet ω'⟫)) +
            fun ω' ↦ ‖gHat ω' - gDet ω'‖ ^ 2) ω := rfl
  have hce_det : ℙ[fun ω ↦ ‖gDet ω‖ ^ 2 | 𝒢] = fun ω ↦ ‖gDet ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable h𝒢 (hgDet_sm.norm.pow 2) hdet_int
  have hce_in1 :
      ℙ[fun ω ↦ ⟪gDet ω, gHat ω - gDet ω⟫ | 𝒢] =ᵐ[ℙ] fun _ ↦ (0 : ℝ) := by
    have hsplit :
        (fun ω ↦ ⟪gDet ω, gHat ω - gDet ω⟫) =
          (fun ω ↦ ⟪gDet ω, gHat ω⟫) - fun ω ↦ ‖gDet ω‖ ^ 2 := by
      ext ω
      simp [inner_sub_right]
    rw [hsplit]
    have hsub_ce := condExp_sub
      (@MemLp.integrable_inner _ ℝ _ mΩ ℙ _ _ _ _ _ hgDet_mem hgHat_mem) hdet_int 𝒢
    have hin_ce := condExp_inner_eq_of_isUnbiasedUpdate hgDet_sm hgDet_mem hunb
    filter_upwards [hsub_ce, hin_ce] with ω h1 h2
    rw [h1, Pi.sub_apply, h2, hce_det]
    simp
  have hce_two_in :
      ℙ[fun ω ↦ 2 * ⟪gDet ω, gHat ω - gDet ω⟫ | 𝒢] =ᵐ[ℙ] fun _ ↦ (0 : ℝ) := by
    have hsm := condExp_smul (μ := ℙ) (2 : ℝ) (fun ω ↦ ⟪gDet ω, gHat ω - gDet ω⟫) 𝒢
    filter_upwards [hsm, hce_in1] with ω h1 h2
    change ℙ[((2 : ℝ) • fun ω' ↦ ⟪gDet ω', gHat ω' - gDet ω'⟫) | 𝒢] ω = 0
    rw [h1, Pi.smul_apply, h2, smul_zero]
  have hadd1 := condExp_add (hdet_int.add htwo_inner_int) hsub_int 𝒢
  have hadd2 := condExp_add hdet_int htwo_inner_int 𝒢
  rw [hdecomp]
  filter_upwards [hadd1, hadd2, hce_two_in, hvar_ce] with ω ha1 ha2 h0 hv
  rw [ha1]
  simp only [Pi.add_apply] at ha1 ha2 ⊢
  rw [ha2, hce_det, h0, add_zero]
  linarith

/-- Unconditional expected squared-norm bound under `IsUnbiasedUpdate` and `HasBoundedUpdateVar`:
$\mathbb{E}\|\tilde{\bm{g}}\|^2 \le \mathbb{E}\|\bm{g}\|^2 + \sigma^2 / B$. -/
theorem integral_norm_sq_le_of_unbiased_boundedVar
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω} {𝒢 : MeasurableSpace Ω}
    [IsProbabilityMeasure ℙ] (h𝒢 : 𝒢 ≤ mΩ)
    {gHat gDet : Ω → ParamSpace K d} {σ : ℝ} {B : ℕ}
    (hgDet_sm : StronglyMeasurable[𝒢] gDet) (hgDet_mem : MemLp gDet 2 ℙ)
    (hunb : IsUnbiasedUpdate ℙ 𝒢 gHat gDet)
    (hvar : HasBoundedUpdateVar ℙ 𝒢 gHat gDet σ B) :
    ∫ ω, ‖gHat ω‖ ^ 2 ∂ℙ ≤ (∫ ω, ‖gDet ω‖ ^ 2 ∂ℙ) + σ ^ 2 / (B : ℝ) := by
  have hdet_int : Integrable (fun ω ↦ ‖gDet ω‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm hgDet_mem.aestronglyMeasurable).mp hgDet_mem
  have hrhs_int : Integrable (fun ω ↦ ‖gDet ω‖ ^ 2 + σ ^ 2 / (B : ℝ)) ℙ :=
    hdet_int.add (integrable_const _)
  rw [← integral_condExp h𝒢]
  calc
    ∫ ω, ℙ[fun ω' ↦ ‖gHat ω'‖ ^ 2 | 𝒢] ω ∂ℙ
      ≤ ∫ ω, (‖gDet ω‖ ^ 2 + σ ^ 2 / (B : ℝ)) ∂ℙ :=
        integral_mono_ae integrable_condExp hrhs_int
          (condExp_norm_sq_le_of_unbiased_boundedVar h𝒢 hgDet_sm hgDet_mem hunb hvar)
    _ = (∫ ω, ‖gDet ω‖ ^ 2 ∂ℙ) + σ ^ 2 / (B : ℝ) := by
        rw [integral_add hdet_int (integrable_const _), integral_const]
        simp

end StochasticAssumptions

end Papers.arxiv_2406_14420
