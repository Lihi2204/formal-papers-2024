module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianhao Zhang, Zhecheng Sheng, Zhexiao Lin,
   Chen Jiang, Dongyeop Kang, "BBScoreV2: Learning Time-Evolution and Latent Alignment from
   Stochastic Representation", arXiv:2405.17764 (v4), https://arxiv.org/abs/2405.17764. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.DiscreteBridge
public import PaperLib.Statistics.Multivariate.MatrixNormalMLE

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Brownian Bridge Sequence Model Setup (`arXiv:2405.17764v4`, Sections 3.1 and 3.3)

This module formalizes the stochastic-process sequence representation of Sections 3.1 and 3.3 of
Zhang, Sheng, Lin, Jiang, and Kang (`arXiv:2405.17764v4`):

1. **Univariate general Brownian bridge (`generalBridgeProcess`)**: for endpoints `a, b : ℝ`,
   volatility `σ : ℝ`, and horizon `T : ℝ≥0`, the shifted and scaled Brownian bridge
   `t ↦ a + (t / T) * (b - a) + σ * brownianBridge T W t`, together with its Gaussian marginal
   law `N(a + (t / T) * (b - a), σ^2 * t * (T - t) / T)` and covariance `σ^2 * s * (T - t) / T`
   for `0 ≤ s ≤ t ≤ T`.
2. **Vector sequence representations (`seqMeanAt`, `seqInteriorMatrix`, `seqMeanMatrixOf`,
   `seqMeanMatrix`, `seqCenteredMatrix`)**: given a discrete trajectory
   `barS : Fin (T + 1) → Fin d → ℝ` in `ℝ^d`, the linear endpoint interpolant
   `μ_t = s_0 + (t / T) * (s_T - s_0)`, the interior matrix
   `s = (s_1, ..., s_{T-1}) ∈ ℝ^{d × (T - 1)}`, the interior mean matrix
   `μ = (μ_1, ..., μ_{T-1}) ∈ ℝ^{d × (T - 1)}`, and the centered residual matrix `s - μ`.
3. **Multivariate Brownian bridge generative model (`bridgeSeqProcess`)**: given `d` independent
   standard Brownian bridges `B_1, ..., B_d` and a spatial transformation matrix `Wmat ∈ ℝ^{d × d}`,
   the trajectory `s_t = μ_t + Wmat (B_1(t), ..., B_d(t))ᵀ` satisfies `s_0 = s₀` (`P`-a.s., and
   identically when `W q 0 ω = 0`), `s_T = sT`, and has interior matrix-normal law
   `MN_{d, T - 1}(μ, Wmat * Wmatᵀ, bridgeCovMatrix T)` and vectorized centered Gaussian law
   `N(0, bridgeCovMatrix T ⊗ (Wmat * Wmatᵀ))`.

## Main declarations

* `Papers.«arxiv-2405.17764».generalBridgeProcess`
* `Papers.«arxiv-2405.17764».hasLaw_generalBridgeProcess_of_le`
* `Papers.«arxiv-2405.17764».covariance_generalBridgeProcess_of_le`
* `Papers.«arxiv-2405.17764».seqMeanAt`
* `Papers.«arxiv-2405.17764».seqInteriorMatrix`
* `Papers.«arxiv-2405.17764».seqMeanMatrixOf`
* `Papers.«arxiv-2405.17764».seqMeanMatrix`
* `Papers.«arxiv-2405.17764».seqCenteredMatrix`
* `Papers.«arxiv-2405.17764».bridgeSeqProcess`
* `Papers.«arxiv-2405.17764».hasLaw_seqInteriorMatrix_bridgeSeqProcess`
* `Papers.«arxiv-2405.17764».hasLaw_seqCenteredMatrix_bridgeSeqProcess`
* `Papers.«arxiv-2405.17764».hasLaw_vec_seqCenteredMatrix_bridgeSeqProcess`

## Source correspondence

* `acl_latex.tex` (`arXiv:2405.17764v4`, EMNLP 2025, Section 3.1 `Brownian bridge process`,
  Section 3.3 `Alignment in latent space`, and Appendix C.1).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Kronecker Matrix NNReal

namespace Papers.arxiv_2405_17764

/-! ### Univariate General Brownian Bridge -/

section UnivariateBridge

variable {Ω : Type*}

/-- General Brownian bridge on `[0, T]` with endpoints `a, b : ℝ` and scale `σ : ℝ`, defined by
`a + (t / T) * (b - a) + σ * brownianBridge T W t ω`. -/
def generalBridgeProcess (a b σ : ℝ) (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  a + ((t : ℝ) / (T : ℝ)) * (b - a) + σ * brownianBridge T W t ω

/-- Unfolding lemma for `generalBridgeProcess`. -/
theorem generalBridgeProcess_def (a b σ : ℝ) (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    generalBridgeProcess a b σ T W t ω =
      a + ((t : ℝ) / (T : ℝ)) * (b - a) + σ * brownianBridge T W t ω := rfl

/-- At `t = 0`, `generalBridgeProcess a b σ T W 0` equals `a` `P`-almost surely. -/
theorem ae_generalBridgeProcess_zero {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (a b σ : ℝ) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, generalBridgeProcess a b σ T W 0 ω = a := by
  filter_upwards [ae_brownianBridge_zero hW T] with ω h0
  simp [generalBridgeProcess_def, h0]

/-- At `t = T` with `0 < T`, `generalBridgeProcess a b σ T W T` equals `b` identically. -/
@[simp, grind =]
theorem generalBridgeProcess_self (a b σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    generalBridgeProcess a b σ T W T ω = b := by
  have hT_ne : (T : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
  simp [generalBridgeProcess_def, div_self hT_ne]

/-- Marginal Gaussian law of `generalBridgeProcess a b σ T W t` for `0 < T` and `t ≤ T`:
`N(a + (t / T) * (b - a), σ^2 * t * (T - t) / T)`. -/
theorem hasLaw_generalBridgeProcess_of_le {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (a b σ : ℝ) {T t : ℝ≥0}
    (hT : 0 < T) (ht : t ≤ T) :
    HasLaw (generalBridgeProcess a b σ T W t)
      (gaussianReal (a + ((t : ℝ) / (T : ℝ)) * (b - a))
        ⟨σ ^ 2 * ((t : ℝ) * ((T : ℝ) - (t : ℝ)) / (T : ℝ)),
          mul_nonneg (sq_nonneg σ)
            (div_nonneg (mul_nonneg t.coe_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht)))
              T.coe_nonneg)⟩) P := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  let v₀ : ℝ≥0 := ⟨(t : ℝ) * (1 - (t : ℝ) / (T : ℝ)),
    mul_nonneg t.coe_nonneg
      (sub_nonneg.mpr ((div_le_one hT_pos).mpr (NNReal.coe_le_coe.mpr ht)))⟩
  have hbridge : HasLaw (brownianBridge T W t) (gaussianReal 0 v₀) P :=
    hasLaw_brownianBridge_of_le hW hT ht
  have hmul : HasLaw (fun x : ℝ ↦ σ * x)
      (gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ * v₀)) (gaussianReal 0 v₀) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero]
    rfl
  have hadd : HasLaw (fun x : ℝ ↦ (a + ((t : ℝ) / (T : ℝ)) * (b - a)) + x)
      (gaussianReal (a + ((t : ℝ) / (T : ℝ)) * (b - a)) (⟨σ ^ 2, sq_nonneg σ⟩ * v₀))
      (gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ * v₀)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_add, zero_add]
  have hcomp := hadd.fun_comp (hmul.fun_comp hbridge)
  have hvar : ⟨σ ^ 2, sq_nonneg σ⟩ * v₀ =
      (⟨σ ^ 2 * ((t : ℝ) * ((T : ℝ) - (t : ℝ)) / (T : ℝ)),
        mul_nonneg (sq_nonneg σ)
          (div_nonneg (mul_nonneg t.coe_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht)))
            T.coe_nonneg)⟩ : ℝ≥0) := by
    ext
    change σ ^ 2 * ((t : ℝ) * (1 - (t : ℝ) / (T : ℝ))) =
      σ ^ 2 * ((t : ℝ) * ((T : ℝ) - (t : ℝ)) / (T : ℝ))
    field_simp [hT_ne]
  rw [hvar] at hcomp
  exact hcomp

/-- Covariance of `generalBridgeProcess a b σ T W` for `0 < T` and `s ≤ t ≤ T`:
`cov[X_s, X_t; P] = σ^2 * s * (T - t) / T`. -/
theorem covariance_generalBridgeProcess_of_le {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (a b σ : ℝ) {T s t : ℝ≥0}
    (hT : 0 < T) (hst : s ≤ t) (ht : t ≤ T) :
    cov[generalBridgeProcess a b σ T W s, generalBridgeProcess a b σ T W t; P] =
      σ ^ 2 * ((s : ℝ) * ((T : ℝ) - (t : ℝ)) / (T : ℝ)) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hT_ne : (T : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
  have hs : s ≤ T := hst.trans ht
  have hL2s : MemLp (fun ω ↦ σ * brownianBridge T W s ω) 2 P :=
    (memLp_brownianBridge hW T s ENNReal.coe_ne_top).const_mul σ
  have hL2t : MemLp (fun ω ↦ σ * brownianBridge T W t ω) 2 P :=
    (memLp_brownianBridge hW T t ENNReal.coe_ne_top).const_mul σ
  have hfun_s : generalBridgeProcess a b σ T W s =
      fun ω ↦ (a + ((s : ℝ) / (T : ℝ)) * (b - a)) + σ * brownianBridge T W s ω := rfl
  have hfun_t : generalBridgeProcess a b σ T W t =
      fun ω ↦ (a + ((t : ℝ) / (T : ℝ)) * (b - a)) + σ * brownianBridge T W t ω := rfl
  rw [hfun_s, hfun_t, covariance_const_add_left, covariance_const_add_right,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_brownianBridge_of_le hW hT hs ht,
    min_eq_left (NNReal.coe_le_coe.mpr hst)]
  · calc
      σ * (σ * ((s : ℝ) - (s : ℝ) * (t : ℝ) / (T : ℝ)))
          = σ ^ 2 * (((s : ℝ) * (T : ℝ) - (s : ℝ) * (t : ℝ)) / (T : ℝ)) := by
            rw [sq, mul_assoc]
            congr 1
            field_simp [hT_ne]
      _ = σ ^ 2 * ((s : ℝ) * ((T : ℝ) - (t : ℝ)) / (T : ℝ)) := by ring
  · exact hL2t.integrable one_le_two
  · exact hL2s.integrable one_le_two

end UnivariateBridge

/-! ### Discrete Sequence Representations and Matrix-Normal Trajectory Model -/

section SequenceModel

/-- Linear endpoint mean interpolant `μ_t = s₀ + (t / T) * (sT - s₀)` in `ℝ^d`. -/
def seqMeanAt {d : ℕ} (s₀ sT : Fin d → ℝ) (T : ℕ) (t : ℝ) : Fin d → ℝ :=
  fun r ↦ s₀ r + (t / (T : ℝ)) * (sT r - s₀ r)

/-- Unfolding lemma for `seqMeanAt`. -/
theorem seqMeanAt_def {d : ℕ} (s₀ sT : Fin d → ℝ) (T : ℕ) (t : ℝ) :
    seqMeanAt s₀ sT T t = fun r ↦ s₀ r + (t / (T : ℝ)) * (sT r - s₀ r) := rfl

/-- Entrywise evaluation of `seqMeanAt`. -/
@[simp, grind =]
theorem seqMeanAt_apply {d : ℕ} (s₀ sT : Fin d → ℝ) (T : ℕ) (t : ℝ) (r : Fin d) :
    seqMeanAt s₀ sT T t r = s₀ r + (t / (T : ℝ)) * (sT r - s₀ r) := rfl

/-- At `t = 0`, `seqMeanAt` equals the start vector `s₀`. -/
@[simp]
theorem seqMeanAt_zero {d : ℕ} (s₀ sT : Fin d → ℝ) (T : ℕ) :
    seqMeanAt s₀ sT T 0 = s₀ := by
  ext r; simp [seqMeanAt_apply]

/-- At `t = T` (`T ≠ 0`), `seqMeanAt` equals the terminal vector `sT`. -/
@[simp]
theorem seqMeanAt_self {d : ℕ} (s₀ sT : Fin d → ℝ) {T : ℕ} (hT : T ≠ 0) :
    seqMeanAt s₀ sT T (T : ℝ) = sT := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
  ext r; simp [seqMeanAt_apply, div_self hT_ne]

/-- Convex-combination form `s₀ + (t / T) * (sT - s₀) = (1 - t / T) * s₀ + (t / T) * sT`. -/
theorem seqMeanAt_eq_convex {d : ℕ} (s₀ sT : Fin d → ℝ) (T : ℕ) (t : ℝ) (r : Fin d) :
    seqMeanAt s₀ sT T t r = (1 - t / (T : ℝ)) * s₀ r + (t / (T : ℝ)) * sT r := by
  simp only [seqMeanAt_apply]
  ring

/-- Interior matrix `s = (s_1, ..., s_{T-1}) ∈ ℝ^{d × (T - 1)}` extracted from a full sequence
`barS : Fin (T + 1) → Fin d → ℝ`. -/
def seqInteriorMatrix {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ) :
    Matrix (Fin d) (Fin (T - 1)) ℝ :=
  Matrix.of fun r j ↦ barS ⟨j.1 + 1, by omega⟩ r

/-- Unfolding lemma for `seqInteriorMatrix`. -/
theorem seqInteriorMatrix_def {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ) :
    seqInteriorMatrix barS = Matrix.of fun r j ↦ barS ⟨j.1 + 1, by omega⟩ r := rfl

/-- Entrywise evaluation of `seqInteriorMatrix`. -/
@[simp, grind =]
theorem seqInteriorMatrix_apply {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    (r : Fin d) (j : Fin (T - 1)) :
    seqInteriorMatrix barS r j = barS ⟨j.1 + 1, by omega⟩ r := rfl

/-- Interior mean matrix `μ = (μ_1, ..., μ_{T-1}) ∈ ℝ^{d × (T - 1)}` formed from prescribed
endpoints `s₀, sT : Fin d → ℝ`. -/
def seqMeanMatrixOf {d : ℕ} (s₀ sT : Fin d → ℝ) (T : ℕ) :
    Matrix (Fin d) (Fin (T - 1)) ℝ :=
  Matrix.of fun r j ↦ seqMeanAt s₀ sT T ((j.1 + 1 : ℕ) : ℝ) r

/-- Unfolding lemma for `seqMeanMatrixOf`. -/
theorem seqMeanMatrixOf_def {d : ℕ} (s₀ sT : Fin d → ℝ) (T : ℕ) :
    seqMeanMatrixOf s₀ sT T =
      Matrix.of fun r j ↦ seqMeanAt s₀ sT T ((j.1 + 1 : ℕ) : ℝ) r := rfl

/-- Entrywise evaluation of `seqMeanMatrixOf`. -/
@[simp, grind =]
theorem seqMeanMatrixOf_apply {d : ℕ} (s₀ sT : Fin d → ℝ) (T : ℕ)
    (r : Fin d) (j : Fin (T - 1)) :
    seqMeanMatrixOf s₀ sT T r j = seqMeanAt s₀ sT T ((j.1 + 1 : ℕ) : ℝ) r := rfl

/-- Interior mean matrix `μ = (μ_1, ..., μ_{T-1}) ∈ ℝ^{d × (T - 1)}` determined by the endpoints
`s_0 = barS 0` and `s_T = barS (Fin.last T)` of a sequence `barS`. -/
def seqMeanMatrix {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ) :
    Matrix (Fin d) (Fin (T - 1)) ℝ :=
  seqMeanMatrixOf (barS 0) (barS (Fin.last T)) T

/-- Unfolding lemma for `seqMeanMatrix`. -/
theorem seqMeanMatrix_def {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ) :
    seqMeanMatrix barS = seqMeanMatrixOf (barS 0) (barS (Fin.last T)) T := rfl

/-- Entrywise evaluation of `seqMeanMatrix`. -/
@[simp, grind =]
theorem seqMeanMatrix_apply {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    (r : Fin d) (j : Fin (T - 1)) :
    seqMeanMatrix barS r j = seqMeanAt (barS 0) (barS (Fin.last T)) T ((j.1 + 1 : ℕ) : ℝ) r := rfl

/-- Centered interior residual matrix `s - μ ∈ ℝ^{d × (T - 1)}`. -/
def seqCenteredMatrix {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ) :
    Matrix (Fin d) (Fin (T - 1)) ℝ :=
  seqInteriorMatrix barS - seqMeanMatrix barS

/-- Unfolding lemma for `seqCenteredMatrix`. -/
theorem seqCenteredMatrix_def {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ) :
    seqCenteredMatrix barS = seqInteriorMatrix barS - seqMeanMatrix barS := rfl

/-- Entrywise evaluation of `seqCenteredMatrix`. -/
@[simp, grind =]
theorem seqCenteredMatrix_apply {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    (r : Fin d) (j : Fin (T - 1)) :
    seqCenteredMatrix barS r j = seqInteriorMatrix barS r j - seqMeanMatrix barS r j := rfl

/-- Stochastic Brownian bridge sequence model `s_t = μ_t + Wmat (B_1(t), ..., B_d(t))ᵀ` on
`t ∈ {0, ..., T}`. -/
def bridgeSeqProcess {Ω : Type*} (T d : ℕ) (s₀ sT : Fin d → ℝ)
    (Wmat : Matrix (Fin d) (Fin d) ℝ) (W : Fin d → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Fin (T + 1) → Fin d → ℝ :=
  fun t r ↦ seqMeanAt s₀ sT T (t.1 : ℝ) r + ∑ q : Fin d, Wmat r q * brownianBridge T (W q) t.1 ω

/-- Unfolding lemma for `bridgeSeqProcess`. -/
theorem bridgeSeqProcess_def {Ω : Type*} (T d : ℕ) (s₀ sT : Fin d → ℝ)
    (Wmat : Matrix (Fin d) (Fin d) ℝ) (W : Fin d → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    bridgeSeqProcess T d s₀ sT Wmat W ω =
      fun t r ↦ seqMeanAt s₀ sT T (t.1 : ℝ) r +
        ∑ q : Fin d, Wmat r q * brownianBridge T (W q) t.1 ω := rfl

/-- At `t = 0`, `bridgeSeqProcess` equals `s₀` whenever `W q 0 ω = 0` for all `q`. -/
theorem bridgeSeqProcess_zero_of_eval_zero {Ω : Type*} (T d : ℕ) (s₀ sT : Fin d → ℝ)
    (Wmat : Matrix (Fin d) (Fin d) ℝ) (W : Fin d → ℝ≥0 → Ω → ℝ) (ω : Ω)
    (h0 : ∀ q : Fin d, W q 0 ω = 0) :
    bridgeSeqProcess T d s₀ sT Wmat W ω 0 = s₀ := by
  ext r
  have hb0 (q : Fin d) : brownianBridge (T : ℝ≥0) (W q) 0 ω = 0 := by
    rcases Nat.eq_zero_or_pos T with rfl | hpos
    · simp
    · simp [brownianBridge_of_lt (Nat.cast_pos.mpr hpos), h0 q]
  simp [bridgeSeqProcess_def, hb0]

/-- At `t = 0`, `bridgeSeqProcess` equals `s₀` `P`-almost surely under
`IsIndepPreBrownian W P`. -/
theorem ae_bridgeSeqProcess_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {T d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepPreBrownian W P)
    (s₀ sT : Fin d → ℝ) (Wmat : Matrix (Fin d) (Fin d) ℝ) :
    ∀ᵐ ω ∂P, bridgeSeqProcess T d s₀ sT Wmat W ω 0 = s₀ := by
  have hall : ∀ᵐ ω ∂P, ∀ q : Fin d, W q 0 ω = 0 :=
    Filter.eventually_all.mpr fun q ↦ (hW.coord q).eval_zero_ae_eq_zero
  filter_upwards [hall] with ω h0
  exact bridgeSeqProcess_zero_of_eval_zero T d s₀ sT Wmat W ω h0

/-- At `t = Fin.last T` (`1 ≤ T`), `bridgeSeqProcess` equals the terminal vector `sT`
identically. -/
@[simp, grind =]
theorem bridgeSeqProcess_last {Ω : Type*} {T : ℕ} (hT : 1 ≤ T) (d : ℕ) (s₀ sT : Fin d → ℝ)
    (Wmat : Matrix (Fin d) (Fin d) ℝ) (W : Fin d → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    bridgeSeqProcess T d s₀ sT Wmat W ω (Fin.last T) = sT := by
  ext r
  have hT_ne : T ≠ 0 := by omega
  have hbT (q : Fin d) : brownianBridge (T : ℝ≥0) (W q) (T : ℝ≥0) ω = 0 :=
    brownianBridge_self (T : ℝ≥0) (W q) ω
  simp only [bridgeSeqProcess_def, Fin.val_last, hbT, mul_zero,
    Finset.sum_const_zero, add_zero]
  exact congrFun (seqMeanAt_self s₀ sT hT_ne) r

/-- The interior matrix of `bridgeSeqProcess` decomposes identically as
`seqMeanMatrixOf s₀ sT T + Wmat * indepBrownianBridgeMatrix T d W ω`. -/
theorem seqInteriorMatrix_bridgeSeqProcess {Ω : Type*} (T d : ℕ)
    (s₀ sT : Fin d → ℝ) (Wmat : Matrix (Fin d) (Fin d) ℝ) (W : Fin d → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    seqInteriorMatrix (bridgeSeqProcess T d s₀ sT Wmat W ω) =
      seqMeanMatrixOf s₀ sT T + Wmat * indepBrownianBridgeMatrix T d W ω := by
  ext r j
  simp [seqInteriorMatrix_apply, seqMeanMatrixOf_apply, bridgeSeqProcess_def, Matrix.mul_apply,
    indepBrownianBridgeMatrix_apply]

/-- For `1 ≤ T` and `∀ q, W q 0 ω = 0`, the interior mean matrix of `bridgeSeqProcess` equals
`seqMeanMatrixOf s₀ sT T`. -/
theorem seqMeanMatrix_bridgeSeqProcess_of_eval_zero {Ω : Type*} {T : ℕ} (hT : 1 ≤ T) (d : ℕ)
    (s₀ sT : Fin d → ℝ) (Wmat : Matrix (Fin d) (Fin d) ℝ) (W : Fin d → ℝ≥0 → Ω → ℝ) (ω : Ω)
    (h0 : ∀ q : Fin d, W q 0 ω = 0) :
    seqMeanMatrix (bridgeSeqProcess T d s₀ sT Wmat W ω) = seqMeanMatrixOf s₀ sT T := by
  ext r j
  simp [seqMeanMatrix_apply, seqMeanMatrixOf_apply,
    bridgeSeqProcess_zero_of_eval_zero T d s₀ sT Wmat W ω h0, bridgeSeqProcess_last hT]

/-- For `1 ≤ T` and `∀ q, W q 0 ω = 0`, the centered residual matrix `s - μ` of
`bridgeSeqProcess` equals `Wmat * indepBrownianBridgeMatrix T d W ω`. -/
theorem seqCenteredMatrix_bridgeSeqProcess_of_eval_zero {Ω : Type*} {T : ℕ} (hT : 1 ≤ T) (d : ℕ)
    (s₀ sT : Fin d → ℝ) (Wmat : Matrix (Fin d) (Fin d) ℝ) (W : Fin d → ℝ≥0 → Ω → ℝ) (ω : Ω)
    (h0 : ∀ q : Fin d, W q 0 ω = 0) :
    seqCenteredMatrix (bridgeSeqProcess T d s₀ sT Wmat W ω) =
      Wmat * indepBrownianBridgeMatrix T d W ω := by
  rw [seqCenteredMatrix_def, seqInteriorMatrix_bridgeSeqProcess,
    seqMeanMatrix_bridgeSeqProcess_of_eval_zero hT d s₀ sT Wmat W ω h0, add_sub_cancel_left]

/-- **Matrix-normal law of the interior sequence `s`**: under `IsIndepPreBrownian W P` and
`2 ≤ T`, `seqInteriorMatrix (bridgeSeqProcess T d s₀ sT Wmat W)` has law
`matrixNormalMeasure (seqMeanMatrixOf s₀ sT T) (Wmat * Wmatᵀ) (bridgeCovMatrix T)`. -/
theorem hasLaw_seqInteriorMatrix_bridgeSeqProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) (hT : 2 ≤ T) (s₀ sT : Fin d → ℝ)
    (Wmat : Matrix (Fin d) (Fin d) ℝ) :
    HasLaw (fun ω ↦ seqInteriorMatrix (bridgeSeqProcess T d s₀ sT Wmat W ω))
      (matrixNormalMeasure (seqMeanMatrixOf s₀ sT T)
        (Wmat * Wmatᵀ) (bridgeCovMatrix T)) P := by
  have heq : (fun ω ↦ seqInteriorMatrix (bridgeSeqProcess T d s₀ sT Wmat W ω)) =
      fun ω ↦ seqMeanMatrixOf s₀ sT T + Wmat * indepBrownianBridgeMatrix T d W ω :=
    funext fun ω ↦ seqInteriorMatrix_bridgeSeqProcess T d s₀ sT Wmat W ω
  rw [heq]
  exact hasLaw_affine_indepBrownianBridgeMatrix hW hT _ Wmat

/-- **Centered matrix-normal law of `s - μ`**: under `IsIndepPreBrownian W P` and `2 ≤ T`,
`seqCenteredMatrix (bridgeSeqProcess T d s₀ sT Wmat W)` has law
`matrixNormalMeasure 0 (Wmat * Wmatᵀ) (bridgeCovMatrix T)`. -/
theorem hasLaw_seqCenteredMatrix_bridgeSeqProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) (hT : 2 ≤ T) (s₀ sT : Fin d → ℝ)
    (Wmat : Matrix (Fin d) (Fin d) ℝ) :
    HasLaw (fun ω ↦ seqCenteredMatrix (bridgeSeqProcess T d s₀ sT Wmat W ω))
      (matrixNormalMeasure 0 (Wmat * Wmatᵀ) (bridgeCovMatrix T)) P := by
  have h1 : 1 ≤ T := by omega
  have haff := hasLaw_affine_indepBrownianBridgeMatrix hW hT 0 Wmat
  have hae : (fun ω ↦ (0 : Matrix (Fin d) (Fin (T - 1)) ℝ) +
        Wmat * indepBrownianBridgeMatrix T d W ω) =ᵐ[P]
      fun ω ↦ seqCenteredMatrix (bridgeSeqProcess T d s₀ sT Wmat W ω) := by
    have hall : ∀ᵐ ω ∂P, ∀ q : Fin d, W q 0 ω = 0 :=
      Filter.eventually_all.mpr fun q ↦ (hW.coord q).eval_zero_ae_eq_zero
    filter_upwards [hall] with ω h0
    rw [zero_add, seqCenteredMatrix_bridgeSeqProcess_of_eval_zero h1 d s₀ sT Wmat W ω h0]
  exact haff.congr hae.symm

/-- **Kronecker vectorized Gaussian law of `vec(s - μ)`**: under `IsIndepPreBrownian W P` and
`2 ≤ T`, `WithLp.toLp 2 (seqCenteredMatrix (bridgeSeqProcess T d s₀ sT Wmat W ω)).vec` has law
`multivariateGaussian 0 (bridgeCovMatrix T ⊗ₖ (Wmat * Wmatᵀ))`. -/
theorem hasLaw_vec_seqCenteredMatrix_bridgeSeqProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) (hT : 2 ≤ T) (s₀ sT : Fin d → ℝ)
    (Wmat : Matrix (Fin d) (Fin d) ℝ) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (seqCenteredMatrix (bridgeSeqProcess T d s₀ sT Wmat W ω)).vec)
      (multivariateGaussian 0 (bridgeCovMatrix T ⊗ₖ (Wmat * Wmatᵀ))) P := by
  have hmat := hasLaw_seqCenteredMatrix_bridgeSeqProcess hW hT s₀ sT Wmat
  have hW_psd : (Wmat * Wmatᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
      Matrix.PosSemidef.one.mul_mul_conjTranspose_same Wmat
  have hcov_psd : (bridgeCovMatrix T).PosSemidef := (bridgeCovMatrix_posDef hT).posSemidef
  have hmeas : Measurable (fun X : Matrix (Fin d) (Fin (T - 1)) ℝ ↦
      (WithLp.toLp 2 X.vec : EuclideanSpace ℝ (Fin (T - 1) × Fin d))) := by fun_prop
  have hmap := (HasLaw.mk hmeas.aemeasurable
    (map_vec_matrixNormalMeasure 0 hW_psd hcov_psd)).fun_comp hmat
  have h0 : WithLp.toLp 2 (0 : Matrix (Fin d) (Fin (T - 1)) ℝ).vec = 0 := by ext; simp
  rwa [h0] at hmap

end SequenceModel

end Papers.arxiv_2405_17764

end
