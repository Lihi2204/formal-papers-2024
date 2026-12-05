module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyup Seong, Juha Park, Dong-Hyun Jung,
   Jeonghun Park, Wonjae Shin, "Rate-Splitting for Joint Unicast and Multicast Transmission in
   LEO Satellite Networks with Non-Uniform Traffic Demand", arXiv:2408.02872 (v1),
   https://arxiv.org/abs/2408.02872v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2408_02872.ChannelModel

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# RSMA Signal Model and Jensen Ergodic Rate Bounds for LEO SATCOM

Formalization of Section II-B ("Signal Model for RSMA-Based NOUM Transmission", equations (15)–(18)
and Footnote 1) of Jaehyup Seong, Juha Park, Dong-Hyun Jung, Jeonghun Park, and Wonjae Shin,
*Rate-Splitting for Joint Unicast and Multicast Transmission in LEO Satellite Networks with
Non-Uniform Traffic Demand* (`arXiv:2408.02872v1`).

## Main declarations

- **RSMA NOUM signal superposition and received signal model (Section II-B, equations (15)–(16))**:
  - `Papers.arxiv_2408_02872.rsmaTransmitSignal`,
    `Papers.arxiv_2408_02872.rsmaTotalPrecoderPower`,
    `Papers.arxiv_2408_02872.rsmaReceivedSignal`,
    `Papers.arxiv_2408_02872.rsmaReceivedSignal_sync`,
    `Papers.arxiv_2408_02872.star_leoSyncChannelVec_dotProduct`,
    `Papers.arxiv_2408_02872.dotProduct_rsmaTransmitSignal`,
    `Papers.arxiv_2408_02872.norm_sq_star_leoSyncChannelVec_dotProduct`.
- **Concavity of fractional SINR rate and Jensen ergodic rate upper bounds (Section II-B,
  equations (17)–(18) and Footnote 1)**:
  - `Papers.arxiv_2408_02872.rsmaSinrLogRate`,
    `Papers.arxiv_2408_02872.continuousOn_rsmaSinrLogRate`,
    `Papers.arxiv_2408_02872.concaveOn_rsmaSinrLogRate`,
    `Papers.arxiv_2408_02872.rsmaSinrLogRate_integral_le`.
  - `Papers.arxiv_2408_02872.rsmaInstCommonRate`,
    `Papers.arxiv_2408_02872.rsmaUpperCommonRate`,
    `Papers.arxiv_2408_02872.rsmaInstPrivateRate`,
    `Papers.arxiv_2408_02872.rsmaUpperPrivateRate`,
    `Papers.arxiv_2408_02872.rsmaErgodicCommonRate_le_upper`,
    `Papers.arxiv_2408_02872.rsmaErgodicPrivateRate_le_upper`,
    `Papers.arxiv_2408_02872.rsmaErgodicCommonRate_eq_upper_of_ae_const`,
    `Papers.arxiv_2408_02872.rsmaErgodicPrivateRate_eq_upper_of_ae_const`.

## Source correspondence

In `arXiv.tex` (Section II-B, lines 700–777):
- : `rsmaTransmitSignal`, `rsmaTransmitSignal_apply`, `rsmaTotalPrecoderPower`,
  `rsmaTotalPrecoderPower_def`, `rsmaTotalPrecoderPower_nonneg`.
- : `rsmaReceivedSignal`, `rsmaReceivedSignal_def`,
  `star_leoSyncChannelVec_dotProduct`, `dotProduct_rsmaTransmitSignal`, `rsmaReceivedSignal_sync`.
-  and Footnote 1: `rsmaSinrLogRate`, `rsmaSinrLogRate_def`,
  `rsmaSinrLogRate_nonneg`, `continuousOn_rsmaSinrLogRate`, `concaveOn_rsmaSinrLogRate`,
  `rsmaSinrLogRate_integral_le`, `norm_sq_star_leoSyncChannelVec_dotProduct`,
  `rsmaInstCommonRate`, `rsmaInstCommonRate_def`, `rsmaInstCommonRate_eq_rsmaSinrLogRate`,
  `rsmaUpperCommonRate`, `rsmaUpperCommonRate_def`, `rsmaUpperCommonRate_eq_rsmaInstCommonRate`,
  `rsmaErgodicCommonRate_le_upper`, `rsmaErgodicCommonRate_eq_upper_of_ae_const`.
- : `rsmaInstPrivateRate`, `rsmaInstPrivateRate_def`,
  `rsmaInstPrivateRate_eq_rsmaSinrLogRate`, `rsmaUpperPrivateRate`, `rsmaUpperPrivateRate_def`,
  `rsmaUpperPrivateRate_eq_rsmaInstPrivateRate`, `rsmaErgodicPrivateRate_le_upper`,
  `rsmaErgodicPrivateRate_eq_upper_of_ae_const`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02872

open scoped BigOperators
open MeasureTheory

/-! ### RSMA Signal Model for Non-Orthogonal Unicast and Multicast Transmission -/

/-- Rate-splitting multiple access (RSMA) linear transmit signal vector
$$\mathbf{x} = \mathbf{f}_{\mathrm{c}} s_{\mathrm{c}} + \sum_{j=1}^K \mathbf{f}_j s_j$$
combining the common stream $s_{\mathrm{c}}$ with precoder $\mathbf{f}_{\mathrm{c}}$ and the $K$
private streams $s_1, \dots, s_K$ with precoders $\mathbf{f}_1, \dots, \mathbf{f}_K$. -/
def rsmaTransmitSignal {K : ℕ} {ι : Type*} (fc : ι → ℂ) (f : Fin K → ι → ℂ) (sc : ℂ)
    (s : Fin K → ℂ) : ι → ℂ :=
  fun i ↦ fc i * sc + ∑ j : Fin K, f j i * s j

@[simp, grind =]
lemma rsmaTransmitSignal_apply {K : ℕ} {ι : Type*} (fc : ι → ℂ) (f : Fin K → ι → ℂ) (sc : ℂ)
    (s : Fin K → ℂ) (i : ι) :
    rsmaTransmitSignal fc f sc s i = fc i * sc + ∑ j : Fin K, f j i * s j := by
  rfl

/-- Normalized total precoder power
$\lVert \mathbf{f}_{\mathrm{c}}\rVert^2 + \sum_{j=1}^K \lVert \mathbf{f}_j\rVert^2$. -/
noncomputable def rsmaTotalPrecoderPower {K : ℕ} {ι : Type*} [Fintype ι] (fc : ι → ℂ)
    (f : Fin K → ι → ℂ) : ℝ :=
  (∑ i : ι, ‖fc i‖ ^ 2) + ∑ j : Fin K, ∑ i : ι, ‖f j i‖ ^ 2

lemma rsmaTotalPrecoderPower_def {K : ℕ} {ι : Type*} [Fintype ι] (fc : ι → ℂ)
    (f : Fin K → ι → ℂ) :
    rsmaTotalPrecoderPower fc f =
      (∑ i : ι, ‖fc i‖ ^ 2) + ∑ j : Fin K, ∑ i : ι, ‖f j i‖ ^ 2 := by
  rfl

/-- The total precoder power is non-negative. -/
theorem rsmaTotalPrecoderPower_nonneg {K : ℕ} {ι : Type*} [Fintype ι] (fc : ι → ℂ)
    (f : Fin K → ι → ℂ) :
    0 ≤ rsmaTotalPrecoderPower fc f := by
  rw [rsmaTotalPrecoderPower_def]
  positivity

/-- Baseband signal received at a user with spatial channel vector $\mathbf{h}$ and additive noise
$n_k$:
$$y_k = \mathbf{h}^{\mathrm{H}} \mathbf{x} + n_k.$$ -/
def rsmaReceivedSignal {K : ℕ} {ι : Type*} [Fintype ι] (h fc : ι → ℂ) (f : Fin K → ι → ℂ)
    (sc : ℂ) (s : Fin K → ℂ) (nk : ℂ) : ℂ :=
  (star h ⬝ᵥ rsmaTransmitSignal fc f sc s) + nk

lemma rsmaReceivedSignal_def {K : ℕ} {ι : Type*} [Fintype ι] (h fc : ι → ℂ) (f : Fin K → ι → ℂ)
    (sc : ℂ) (s : Fin K → ℂ) (nk : ℂ) :
    rsmaReceivedSignal h fc f sc s nk = (star h ⬝ᵥ rsmaTransmitSignal fc f sc s) + nk := by
  rfl

/-- Hermitian inner product of the synchronized channel vector $\mathbf{h}_k = g_k \mathbf{a}_k$
with a beamforming vector $\mathbf{v}$ factors out the conjugate channel gain $g_k^*$. -/
theorem star_leoSyncChannelVec_dotProduct {ι : Type*} [Fintype ι] (gk : ℂ) (ak v : ι → ℂ) :
    star (leoSyncChannelVec gk ak) ⬝ᵥ v = star gk * (star ak ⬝ᵥ v) := by
  simp only [dotProduct, Pi.star_apply, leoSyncChannelVec_apply, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Linearity of the spatial inner product over the RSMA transmit signal superposition. -/
theorem dotProduct_rsmaTransmitSignal {K : ℕ} {ι : Type*} [Fintype ι] (w fc : ι → ℂ)
    (f : Fin K → ι → ℂ) (sc : ℂ) (s : Fin K → ℂ) :
    w ⬝ᵥ rsmaTransmitSignal fc f sc s =
      (w ⬝ᵥ fc) * sc + ∑ j : Fin K, (w ⬝ᵥ f j) * s j := by
  simp only [dotProduct, rsmaTransmitSignal_apply, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- For the synchronized satellite channel $\mathbf{h}_k = g_k \mathbf{a}_k$, the received signal
expands as
$$y_k = (g_k \mathbf{a}_k)^{\mathrm{H}}
  \left(\mathbf{f}_{\mathrm{c}} s_{\mathrm{c}} + \sum_{j=1}^K \mathbf{f}_j s_j\right) + n_k
  = g_k^* \left((\mathbf{a}_k^{\mathrm{H}} \mathbf{f}_{\mathrm{c}}) s_{\mathrm{c}} +
    \sum_{j=1}^K (\mathbf{a}_k^{\mathrm{H}} \mathbf{f}_j) s_j\right) + n_k.$$ -/
theorem rsmaReceivedSignal_sync {K : ℕ} {ι : Type*} [Fintype ι] (gk : ℂ) (ak fc : ι → ℂ)
    (f : Fin K → ι → ℂ) (sc : ℂ) (s : Fin K → ℂ) (nk : ℂ) :
    rsmaReceivedSignal (leoSyncChannelVec gk ak) fc f sc s nk =
      star gk * ((star ak ⬝ᵥ fc) * sc + ∑ j : Fin K, (star ak ⬝ᵥ f j) * s j) + nk := by
  rw [rsmaReceivedSignal_def, star_leoSyncChannelVec_dotProduct, dotProduct_rsmaTransmitSignal]

/-- For the synchronized channel vector $\mathbf{h}_k = g_k \mathbf{a}_k$ and any beamformer
$\mathbf{v}$, the effective power satisfies
$\lvert \mathbf{h}_k^{\mathrm{H}} \mathbf{v}\rvert^2 =
  \lvert g_k\rvert^2 \, \lvert \mathbf{a}_k^{\mathrm{H}} \mathbf{v}\rvert^2$. -/
theorem norm_sq_star_leoSyncChannelVec_dotProduct {ι : Type*} [Fintype ι] (gk : ℂ) (ak v : ι → ℂ) :
    ‖star (leoSyncChannelVec gk ak) ⬝ᵥ v‖ ^ 2 = ‖gk‖ ^ 2 * ‖star ak ⬝ᵥ v‖ ^ 2 := by
  rw [star_leoSyncChannelVec_dotProduct, norm_mul, mul_pow, norm_star]

/-! ### Concavity of the Fractional SINR Rate Function and Jensen Ergodic Rate Bounds -/

/-- Fractional signal-to-interference-plus-noise logarithm rate function
$$r(x) = \log_2\!\left(1 + \frac{a x}{b x + c}\right).$$ -/
noncomputable def rsmaSinrLogRate (a b c x : ℝ) : ℝ :=
  Real.logb 2 (1 + a * x / (b * x + c))

lemma rsmaSinrLogRate_def (a b c x : ℝ) :
    rsmaSinrLogRate a b c x = Real.logb 2 (1 + a * x / (b * x + c)) := by
  rfl

/-- For non-negative parameters $a, b \ge 0$, $c > 0$, and $x \ge 0$, the fractional SINR rate
$\log_2(1 + a x / (b x + c))$ is non-negative. -/
theorem rsmaSinrLogRate_nonneg {a b c x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hx : 0 ≤ x) :
    0 ≤ rsmaSinrLogRate a b c x := by
  rw [rsmaSinrLogRate_def]
  apply Real.logb_nonneg (by norm_num)
  have hfrac : 0 ≤ a * x / (b * x + c) := by positivity
  linarith

/-- Instantaneous achievable common-stream rate at user $k$ as a function of the instantaneous
channel power gain $G = \lvert g_k\rvert^2$:
$$R_{\mathrm{c},k}^{\mathrm{ins}}(G) = \log_2\!\left(1 +
  \frac{G\,\lvert \mathbf{a}_k^{\mathrm{H}} \mathbf{f}_{\mathrm{c}}\rvert^2}
    {\sum_{j=1}^K G\,\lvert \mathbf{a}_k^{\mathrm{H}} \mathbf{f}_j\rvert^2 +
      \sigma_n^2 / P}\right).$$ -/
noncomputable def rsmaInstCommonRate {K : ℕ} {ι : Type*} [Fintype ι] (ak fc : ι → ℂ)
    (f : Fin K → ι → ℂ) (σnSq P G : ℝ) : ℝ :=
  Real.logb 2
    (1 + G * ‖star ak ⬝ᵥ fc‖ ^ 2 / (∑ j : Fin K, G * ‖star ak ⬝ᵥ f j‖ ^ 2 + σnSq / P))

lemma rsmaInstCommonRate_def {K : ℕ} {ι : Type*} [Fintype ι] (ak fc : ι → ℂ)
    (f : Fin K → ι → ℂ) (σnSq P G : ℝ) :
    rsmaInstCommonRate ak fc f σnSq P G =
      Real.logb 2
        (1 + G * ‖star ak ⬝ᵥ fc‖ ^ 2 / (∑ j : Fin K, G * ‖star ak ⬝ᵥ f j‖ ^ 2 + σnSq / P)) := by
  rfl

/-- The instantaneous common rate is an instance of `rsmaSinrLogRate` with signal coefficient
$a = \lvert \mathbf{a}_k^{\mathrm{H}} \mathbf{f}_{\mathrm{c}}\rvert^2$, interference coefficient
$b = \sum_{j=1}^K \lvert \mathbf{a}_k^{\mathrm{H}} \mathbf{f}_j\rvert^2$, and normalized noise
power $c = \sigma_n^2 / P$. -/
theorem rsmaInstCommonRate_eq_rsmaSinrLogRate {K : ℕ} {ι : Type*} [Fintype ι] (ak fc : ι → ℂ)
    (f : Fin K → ι → ℂ) (σnSq P G : ℝ) :
    rsmaInstCommonRate ak fc f σnSq P G =
      rsmaSinrLogRate (‖star ak ⬝ᵥ fc‖ ^ 2) (∑ j : Fin K, ‖star ak ⬝ᵥ f j‖ ^ 2)
        (σnSq / P) G := by
  rw [rsmaInstCommonRate_def, rsmaSinrLogRate_def, ← Finset.mul_sum]
  ring_nf

/-- Statistical-CSIT Jensen upper bound $\bar{R}_{\mathrm{c},k}$ on the ergodic common rate of
user $k$ with average channel power $\gamma_k = \mathbb{E}[\lvert g_k\rvert^2]$:
$$\bar{R}_{\mathrm{c},k} = \log_2\!\left(1 +
  \frac{\gamma_k\,\lvert \mathbf{a}_k^{\mathrm{H}} \mathbf{f}_{\mathrm{c}}\rvert^2}
    {\sum_{j=1}^K \gamma_k\,\lvert \mathbf{a}_k^{\mathrm{H}} \mathbf{f}_j\rvert^2 +
      \sigma_n^2 / P}\right).$$ -/
noncomputable def rsmaUpperCommonRate {K : ℕ} {ι : Type*} [Fintype ι] (ak fc : ι → ℂ)
    (f : Fin K → ι → ℂ) (σnSq P γk : ℝ) : ℝ :=
  Real.logb 2
    (1 + γk * ‖star ak ⬝ᵥ fc‖ ^ 2 / (∑ j : Fin K, γk * ‖star ak ⬝ᵥ f j‖ ^ 2 + σnSq / P))

lemma rsmaUpperCommonRate_def {K : ℕ} {ι : Type*} [Fintype ι] (ak fc : ι → ℂ)
    (f : Fin K → ι → ℂ) (σnSq P γk : ℝ) :
    rsmaUpperCommonRate ak fc f σnSq P γk =
      Real.logb 2
        (1 + γk * ‖star ak ⬝ᵥ fc‖ ^ 2 / (∑ j : Fin K, γk * ‖star ak ⬝ᵥ f j‖ ^ 2 + σnSq / P)) := by
  rfl

lemma rsmaUpperCommonRate_eq_rsmaInstCommonRate {K : ℕ} {ι : Type*} [Fintype ι] (ak fc : ι → ℂ)
    (f : Fin K → ι → ℂ) (σnSq P γk : ℝ) :
    rsmaUpperCommonRate ak fc f σnSq P γk = rsmaInstCommonRate ak fc f σnSq P γk := by
  rfl

/-- Instantaneous achievable private-stream rate at user $k$ after successive interference
cancellation of the common stream, as a function of the instantaneous channel power gain
$G = \lvert g_k\rvert^2$:
$$R_{\mathrm{p},k}^{\mathrm{ins}}(G) = \log_2\!\left(1 +
  \frac{G\,\lvert \mathbf{a}_k^{\mathrm{H}} \mathbf{f}_k\rvert^2}
    {\sum_{j \ne k} G\,\lvert \mathbf{a}_k^{\mathrm{H}} \mathbf{f}_j\rvert^2 +
      \sigma_n^2 / P}\right).$$ -/
noncomputable def rsmaInstPrivateRate {K : ℕ} {ι : Type*} [Fintype ι] (k : Fin K) (ak : ι → ℂ)
    (f : Fin K → ι → ℂ) (σnSq P G : ℝ) : ℝ :=
  Real.logb 2
    (1 + G * ‖star ak ⬝ᵥ f k‖ ^ 2 /
      (∑ j ∈ Finset.univ.erase k, G * ‖star ak ⬝ᵥ f j‖ ^ 2 + σnSq / P))

lemma rsmaInstPrivateRate_def {K : ℕ} {ι : Type*} [Fintype ι] (k : Fin K) (ak : ι → ℂ)
    (f : Fin K → ι → ℂ) (σnSq P G : ℝ) :
    rsmaInstPrivateRate k ak f σnSq P G =
      Real.logb 2
        (1 + G * ‖star ak ⬝ᵥ f k‖ ^ 2 /
          (∑ j ∈ Finset.univ.erase k, G * ‖star ak ⬝ᵥ f j‖ ^ 2 + σnSq / P)) := by
  rfl

/-- The instantaneous private rate of user $k$ is an instance of `rsmaSinrLogRate` with signal
coefficient $a = \lvert \mathbf{a}_k^{\mathrm{H}} \mathbf{f}_k\rvert^2$, inter-user interference
coefficient $b = \sum_{j \ne k} \lvert \mathbf{a}_k^{\mathrm{H}} \mathbf{f}_j\rvert^2$, and
normalized noise power $c = \sigma_n^2 / P$. -/
theorem rsmaInstPrivateRate_eq_rsmaSinrLogRate {K : ℕ} {ι : Type*} [Fintype ι] (k : Fin K)
    (ak : ι → ℂ) (f : Fin K → ι → ℂ) (σnSq P G : ℝ) :
    rsmaInstPrivateRate k ak f σnSq P G =
      rsmaSinrLogRate (‖star ak ⬝ᵥ f k‖ ^ 2)
        (∑ j ∈ Finset.univ.erase k, ‖star ak ⬝ᵥ f j‖ ^ 2) (σnSq / P) G := by
  rw [rsmaInstPrivateRate_def, rsmaSinrLogRate_def, ← Finset.mul_sum]
  ring_nf

/-- Statistical-CSIT Jensen upper bound $\bar{R}_{\mathrm{p},k}$ on the ergodic private rate of
user $k$ with average channel power $\gamma_k = \mathbb{E}[\lvert g_k\rvert^2]$:
$$\bar{R}_{\mathrm{p},k} = \log_2\!\left(1 +
  \frac{\gamma_k\,\lvert \mathbf{a}_k^{\mathrm{H}} \mathbf{f}_k\rvert^2}
    {\sum_{j \ne k} \gamma_k\,\lvert \mathbf{a}_k^{\mathrm{H}} \mathbf{f}_j\rvert^2 +
      \sigma_n^2 / P}\right).$$ -/
noncomputable def rsmaUpperPrivateRate {K : ℕ} {ι : Type*} [Fintype ι] (k : Fin K) (ak : ι → ℂ)
    (f : Fin K → ι → ℂ) (σnSq P γk : ℝ) : ℝ :=
  Real.logb 2
    (1 + γk * ‖star ak ⬝ᵥ f k‖ ^ 2 /
      (∑ j ∈ Finset.univ.erase k, γk * ‖star ak ⬝ᵥ f j‖ ^ 2 + σnSq / P))

lemma rsmaUpperPrivateRate_def {K : ℕ} {ι : Type*} [Fintype ι] (k : Fin K) (ak : ι → ℂ)
    (f : Fin K → ι → ℂ) (σnSq P γk : ℝ) :
    rsmaUpperPrivateRate k ak f σnSq P γk =
      Real.logb 2
        (1 + γk * ‖star ak ⬝ᵥ f k‖ ^ 2 /
          (∑ j ∈ Finset.univ.erase k, γk * ‖star ak ⬝ᵥ f j‖ ^ 2 + σnSq / P)) := by
  rfl

lemma rsmaUpperPrivateRate_eq_rsmaInstPrivateRate {K : ℕ} {ι : Type*} [Fintype ι] (k : Fin K)
    (ak : ι → ℂ) (f : Fin K → ι → ℂ) (σnSq P γk : ℝ) :
    rsmaUpperPrivateRate k ak f σnSq P γk = rsmaInstPrivateRate k ak f σnSq P γk := by
  rfl

/-- For $a, b \ge 0$ and $c > 0$, the fractional SINR rate function
$x \mapsto \log_2(1 + a x / (b x + c))$ is continuous on $[0, \infty)$. -/
theorem continuousOn_rsmaSinrLogRate {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    ContinuousOn (rsmaSinrLogRate a b c) (Set.Ici (0 : ℝ)) := by
  have hinner : ContinuousOn (fun x : ℝ ↦ 1 + a * x / (b * x + c)) (Set.Ici (0 : ℝ)) := by
    refine continuousOn_const.add ((continuousOn_const.mul continuousOn_id).div
      ((continuousOn_const.mul continuousOn_id).add continuousOn_const) ?_)
    intro x hx
    have hbx : 0 ≤ b * x := mul_nonneg hb hx
    linarith
  have hlog : ContinuousOn (fun x : ℝ ↦ Real.log (1 + a * x / (b * x + c))) (Set.Ici (0 : ℝ)) := by
    refine hinner.log ?_
    intro x hx
    have hhx : 0 ≤ x := hx
    have hfrac : 0 ≤ a * x / (b * x + c) := by positivity
    linarith
  have heq : rsmaSinrLogRate a b c =
      fun x : ℝ ↦ Real.log (1 + a * x / (b * x + c)) / Real.log 2 := by
    ext x
    rw [rsmaSinrLogRate_def, Real.logb]
  rw [heq]
  exact hlog.div_const (Real.log 2)

private lemma sinr_one_add_pos {a b c x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hx : 0 ≤ x) :
    0 < 1 + a * x / (b * x + c) := by
  have hfrac : 0 ≤ a * x / (b * x + c) := by positivity
  linarith

private lemma sinr_combo_le {a b c x y u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    u * (1 + a * x / (b * x + c)) + v * (1 + a * y / (b * y + c)) ≤
      1 + a * (u * x + v * y) / (b * (u * x + v * y) + c) := by
  have hX : 0 < b * x + c := by positivity
  have hY : 0 < b * y + c := by positivity
  have hZ : 0 < b * (u * x + v * y) + c := by positivity
  have hdiff :
      1 + a * (u * x + v * y) / (b * (u * x + v * y) + c) -
          (u * (1 + a * x / (b * x + c)) + v * (1 + a * y / (b * y + c))) =
        a * b * c * u * v * (x - y) ^ 2 /
          ((b * (u * x + v * y) + c) * (b * x + c) * (b * y + c)) := by
    have hXne : b * x + c ≠ 0 := ne_of_gt hX
    have hYne : b * y + c ≠ 0 := ne_of_gt hY
    have hZne : b * (u * x + v * y) + c ≠ 0 := ne_of_gt hZ
    have hv_eq : v = 1 - u := by linarith
    field_simp [hXne, hYne, hZne]
    rw [hv_eq]
    ring
  have hnonneg :
      0 ≤ a * b * c * u * v * (x - y) ^ 2 /
        ((b * (u * x + v * y) + c) * (b * x + c) * (b * y + c)) := by
    positivity
  linarith

/-- For $a, b \ge 0$ and $c > 0$, the fractional SINR rate function
$x \mapsto \log_2(1 + a x / (b x + c))$ is concave on $[0, \infty)$. -/
theorem concaveOn_rsmaSinrLogRate {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (rsmaSinrLogRate a b c) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy u v hu hv huv
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfx : 0 < 1 + a * x / (b * x + c) := sinr_one_add_pos ha hb hc hx
  have hfy : 0 < 1 + a * y / (b * y + c) := sinr_one_add_pos ha hb hc hy
  have hconv : 0 < u * (1 + a * x / (b * x + c)) + v * (1 + a * y / (b * y + c)) := by
    rcases eq_or_lt_of_le hu with rfl | hu'
    · simp only [zero_add] at huv
      subst huv
      positivity
    · have : 0 < u * (1 + a * x / (b * x + c)) := mul_pos hu' hfx
      have : 0 ≤ v * (1 + a * y / (b * y + c)) := mul_nonneg hv (le_of_lt hfy)
      linarith
  have hlog_conc :=
    strictConcaveOn_log_Ioi.concaveOn.2 hfx hfy hu hv huv
  have hlog_mono :=
    Real.log_le_log hconv (sinr_combo_le ha hb hc hx hy hu hv huv)
  have hcomb :
      u * Real.log (1 + a * x / (b * x + c)) + v * Real.log (1 + a * y / (b * y + c)) ≤
        Real.log (1 + a * (u * x + v * y) / (b * (u * x + v * y) + c)) := by
    simpa [smul_eq_mul] using le_trans hlog_conc hlog_mono
  simp only [rsmaSinrLogRate_def, Real.logb, smul_eq_mul]
  calc
    u * (Real.log (1 + a * x / (b * x + c)) / Real.log 2) +
        v * (Real.log (1 + a * y / (b * y + c)) / Real.log 2) =
      (u * Real.log (1 + a * x / (b * x + c)) + v * Real.log (1 + a * y / (b * y + c))) /
        Real.log 2 := by ring
    _ ≤ Real.log (1 + a * (u * x + v * y) / (b * (u * x + v * y) + c)) / Real.log 2 :=
      div_le_div_of_nonneg_right hcomb (le_of_lt hlog2)

/-- Jensen's inequality for the fractional SINR rate function on a probability space: for any
almost-everywhere non-negative integrable random variable $G : \Omega \to \mathbb{R}$,
$$\mathbb{E}\!\left[\log_2\!\left(1 + \frac{a G}{b G + c}\right)\right] \le
  \log_2\!\left(1 + \frac{a\,\mathbb{E}[G]}{b\,\mathbb{E}[G] + c}\right).$$ -/
theorem rsmaSinrLogRate_integral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    {G : Ω → ℝ} (hG_nonneg : ∀ᵐ ω ∂μ, 0 ≤ G ω) (hG_int : Integrable G μ)
    (hRate_int : Integrable (fun ω ↦ rsmaSinrLogRate a b c (G ω)) μ) :
    ∫ ω, rsmaSinrLogRate a b c (G ω) ∂μ ≤ rsmaSinrLogRate a b c (∫ ω, G ω ∂μ) := by
  exact (concaveOn_rsmaSinrLogRate ha hb hc).le_map_integral
    (continuousOn_rsmaSinrLogRate ha hb hc) isClosed_Ici hG_nonneg hG_int hRate_int

/-- Jensen upper bound on the ergodic common rate: if the channel power gain
$G = \lvert g_k\rvert^2$ is almost everywhere non-negative with mean $\mathbb{E}[G] = \gamma_k$,
then the ergodic common rate $R_{\mathrm{c},k} = \mathbb{E}[R_{\mathrm{c},k}^{\mathrm{ins}}(G)]$
is bounded above by $\bar{R}_{\mathrm{c},k}$. -/
theorem rsmaErgodicCommonRate_le_upper {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {K : ℕ} {ι : Type*} [Fintype ι]
    (ak fc : ι → ℂ) (f : Fin K → ι → ℂ) {σnSq P γk : ℝ} (hσ : 0 < σnSq) (hP : 0 < P)
    {G : Ω → ℝ} (hG_nonneg : ∀ᵐ ω ∂μ, 0 ≤ G ω) (hG_int : Integrable G μ)
    (hRate_int : Integrable (fun ω ↦ rsmaInstCommonRate ak fc f σnSq P (G ω)) μ)
    (hmean : ∫ ω, G ω ∂μ = γk) :
    ∫ ω, rsmaInstCommonRate ak fc f σnSq P (G ω) ∂μ ≤
      rsmaUpperCommonRate ak fc f σnSq P γk := by
  have ha : 0 ≤ ‖star ak ⬝ᵥ fc‖ ^ 2 := sq_nonneg _
  have hb : 0 ≤ ∑ j : Fin K, ‖star ak ⬝ᵥ f j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc : 0 < σnSq / P := div_pos hσ hP
  have hfun :
      (fun ω ↦ rsmaInstCommonRate ak fc f σnSq P (G ω)) =
        fun ω ↦ rsmaSinrLogRate (‖star ak ⬝ᵥ fc‖ ^ 2) (∑ j : Fin K, ‖star ak ⬝ᵥ f j‖ ^ 2)
          (σnSq / P) (G ω) := by
    ext ω
    exact rsmaInstCommonRate_eq_rsmaSinrLogRate ak fc f σnSq P (G ω)
  rw [rsmaUpperCommonRate_eq_rsmaInstCommonRate, ← hmean,
    rsmaInstCommonRate_eq_rsmaSinrLogRate]
  rw [hfun] at hRate_int ⊢
  exact rsmaSinrLogRate_integral_le μ ha hb hc hG_nonneg hG_int hRate_int

/-- Jensen upper bound on the ergodic private rate: if the channel power gain
$G = \lvert g_k\rvert^2$ is almost everywhere non-negative with mean $\mathbb{E}[G] = \gamma_k$,
then the ergodic private rate $R_{\mathrm{p},k} = \mathbb{E}[R_{\mathrm{p},k}^{\mathrm{ins}}(G)]$
is bounded above by $\bar{R}_{\mathrm{p},k}$. -/
theorem rsmaErgodicPrivateRate_le_upper {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {K : ℕ} {ι : Type*} [Fintype ι]
    (k : Fin K) (ak : ι → ℂ) (f : Fin K → ι → ℂ) {σnSq P γk : ℝ} (hσ : 0 < σnSq) (hP : 0 < P)
    {G : Ω → ℝ} (hG_nonneg : ∀ᵐ ω ∂μ, 0 ≤ G ω) (hG_int : Integrable G μ)
    (hRate_int : Integrable (fun ω ↦ rsmaInstPrivateRate k ak f σnSq P (G ω)) μ)
    (hmean : ∫ ω, G ω ∂μ = γk) :
    ∫ ω, rsmaInstPrivateRate k ak f σnSq P (G ω) ∂μ ≤
      rsmaUpperPrivateRate k ak f σnSq P γk := by
  have ha : 0 ≤ ‖star ak ⬝ᵥ f k‖ ^ 2 := sq_nonneg _
  have hb : 0 ≤ ∑ j ∈ Finset.univ.erase k, ‖star ak ⬝ᵥ f j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc : 0 < σnSq / P := div_pos hσ hP
  have hfun :
      (fun ω ↦ rsmaInstPrivateRate k ak f σnSq P (G ω)) =
        fun ω ↦ rsmaSinrLogRate (‖star ak ⬝ᵥ f k‖ ^ 2)
          (∑ j ∈ Finset.univ.erase k, ‖star ak ⬝ᵥ f j‖ ^ 2) (σnSq / P) (G ω) := by
    ext ω
    exact rsmaInstPrivateRate_eq_rsmaSinrLogRate k ak f σnSq P (G ω)
  rw [rsmaUpperPrivateRate_eq_rsmaInstPrivateRate, ← hmean,
    rsmaInstPrivateRate_eq_rsmaSinrLogRate]
  rw [hfun] at hRate_int ⊢
  exact rsmaSinrLogRate_integral_le μ ha hb hc hG_nonneg hG_int hRate_int

/-- In the deterministic line-of-sight limit ($\kappa_k \to \infty$, Footnote 1) where the channel
power gain is almost surely equal to $\gamma_k$, the ergodic common rate equals its upper bound
$\bar{R}_{\mathrm{c},k}$. -/
theorem rsmaErgodicCommonRate_eq_upper_of_ae_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {K : ℕ} {ι : Type*} [Fintype ι]
    (ak fc : ι → ℂ) (f : Fin K → ι → ℂ) (σnSq P γk : ℝ)
    {G : Ω → ℝ} (hG : ∀ᵐ ω ∂μ, G ω = γk) :
    ∫ ω, rsmaInstCommonRate ak fc f σnSq P (G ω) ∂μ =
      rsmaUpperCommonRate ak fc f σnSq P γk := by
  have hae :
      (fun ω ↦ rsmaInstCommonRate ak fc f σnSq P (G ω)) =ᵐ[μ]
        fun _ ↦ rsmaUpperCommonRate ak fc f σnSq P γk := by
    filter_upwards [hG] with ω hω
    rw [hω, rsmaUpperCommonRate_eq_rsmaInstCommonRate]
  rw [integral_congr_ae hae, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    one_smul]

/-- In the deterministic line-of-sight limit ($\kappa_k \to \infty$, Footnote 1) where the channel
power gain is almost surely equal to $\gamma_k$, the ergodic private rate equals its upper bound
$\bar{R}_{\mathrm{p},k}$. -/
theorem rsmaErgodicPrivateRate_eq_upper_of_ae_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {K : ℕ} {ι : Type*} [Fintype ι]
    (k : Fin K) (ak : ι → ℂ) (f : Fin K → ι → ℂ) (σnSq P γk : ℝ)
    {G : Ω → ℝ} (hG : ∀ᵐ ω ∂μ, G ω = γk) :
    ∫ ω, rsmaInstPrivateRate k ak f σnSq P (G ω) ∂μ =
      rsmaUpperPrivateRate k ak f σnSq P γk := by
  have hae :
      (fun ω ↦ rsmaInstPrivateRate k ak f σnSq P (G ω)) =ᵐ[μ]
        fun _ ↦ rsmaUpperPrivateRate k ak f σnSq P γk := by
    filter_upwards [hG] with ω hω
    rw [hω, rsmaUpperPrivateRate_eq_rsmaInstPrivateRate]
  rw [integral_congr_ae hae, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    one_smul]

end Papers.arxiv_2408_02872

end
