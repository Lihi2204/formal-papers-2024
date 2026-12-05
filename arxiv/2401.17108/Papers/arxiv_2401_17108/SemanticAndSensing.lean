module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yinchao Yang, Mohammad Shikh-Bahaei,
Zhaohui Yang, Chongwen Huang, Wei Xu, Zhaoyang Zhang, "Joint Semantic Communication and Target
Sensing for 6G Communication System", arXiv:2401.17108 (v1), https://arxiv.org/abs/2401.17108.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2401_17108.SignalModel

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# ISSC Semantic Communication, BLEU Lower Bound, Secrecy Rate, Power Budget, and Sensing Design

Formalization of Sections II-A through II-D and Appendix A (`\label{eq11}`–`\label{eq20}`) of
`arXiv:2401.17108v1`:

1. **Semantic Communication, BLEU Score, and Lemma 1 (`\label{eq11}`–`\label{eq14}`)**: channel
quadratic power pairing, CU interference-plus-noise and total
   received power, CU SINR, semantic transmission rate, brevity penalty, BLEU score, and Lemma 1's
   analytical lower bound on the semantic extraction ratio.
2. **Semantic Security (`\label{eq15}`–`\label{eq17}`)**: eavesdropper
   interference-plus-noise power, eavesdropper SNR and semantic rate, worst-case semantic secrecy
   rate (SSR), and the min-of-hinge to hinge-of-max reformulation.
3. **Power Budget and Sensing Performance (`\label{eq18}`–`\label{eq20}`)**: logarithmic
semantic computation power and its convexity,
   communication-and-sensing transmit power, total power budget, sensing-only convex optimization
   problem including both feasible-set convexity and objective concavity, and
   squared Frobenius beampattern mismatch constraint and its convexity.

## Main declarations

- `Papers.arxiv_2401_17108.channelQuadPower`,
  `Papers.arxiv_2401_17108.ofReal_channelQuadPower_eq_of_isHermitian`,
  `Papers.arxiv_2401_17108.cuInterferencePlusNoise`,
  `Papers.arxiv_2401_17108.cuTotalPower`,
  `Papers.arxiv_2401_17108.cuSINR`,
  `Papers.arxiv_2401_17108.semanticRate`.
- `Papers.arxiv_2401_17108.brevityPenalty`,
  `Papers.arxiv_2401_17108.bleuScoreGeneral`,
  `Papers.arxiv_2401_17108.bleuScore`,
  `Papers.arxiv_2401_17108.log_bleuScore`,
  `Papers.arxiv_2401_17108.extractionRatioLowerBound`,
  `Papers.arxiv_2401_17108.extractionRatioLowerBound_le_of_bleuScore_ge`,
  `Papers.arxiv_2401_17108.bleuScore_ge_iff_extractionRatioLowerBound_le`.
- `Papers.arxiv_2401_17108.eavesdropperInterferencePlusNoise`,
  `Papers.arxiv_2401_17108.eavesdropperSNR`,
  `Papers.arxiv_2401_17108.eavesdropperSemanticRate`,
  `Papers.arxiv_2401_17108.worstCaseSSR`,
  `Papers.arxiv_2401_17108.worstCaseSSR_eq_max_sub_sup'`.
- `Papers.arxiv_2401_17108.semanticCompPower`,
  `Papers.arxiv_2401_17108.convexOn_semanticCompPower`,
  `Papers.arxiv_2401_17108.commSensingPower`,
  `Papers.arxiv_2401_17108.satisfiesPowerBudget`,
  `Papers.arxiv_2401_17108.IsSensingOnlyFeasible`,
  `Papers.arxiv_2401_17108.convex_setOf_isSensingOnlyFeasible`,
  `Papers.arxiv_2401_17108.concaveOn_sensingOnlyObjective`,
  `Papers.arxiv_2401_17108.beampatternMismatchSq`,
  `Papers.arxiv_2401_17108.satisfiesBeampatternMismatch`,
  `Papers.arxiv_2401_17108.convex_setOf_satisfiesBeampatternMismatch`.

## Source correspondence

- `\label{eq11}`: `semanticRate`.
- `\label{eq12}`: `channelQuadPower`, `cuInterferencePlusNoise`,
  `cuInterferencePlusNoise_eq_channelQuadPower_sum`, `cuTotalPower`, `cuSINR`.
- `\label{eq13}`: `brevityPenalty`, `bleuScoreGeneral`, `bleuScore`,
  `bleuScoreGeneral_eq_bleuScore`.
- `\label{eq14}`, `\label{appendix1}` (Lemma 1): `log_bleuScore`, `extractionRatioLowerBound`,
  `extractionRatioLowerBound_le_of_bleuScore_ge`, `bleuScore_ge_iff_extractionRatioLowerBound_le`,
  `extractionRatioLowerBound_pos_of_log_le`, `extractionRatioLowerBound_le_one_of_log_le`.
- `\label{eq15}`: `eavesdropperInterferencePlusNoise`, `eavesdropperSNR`.
- `\label{eq16}`: `eavesdropperSemanticRate`.
- `\label{eq17}`, `\label{eq27}`: `worstCaseSSR`, `worstCaseSSR_eq_max_sub_sup'`.
- `\label{eq18}`: `semanticCompPower`, `convexOn_semanticCompPower`.
- `\label{eq19}`: `commSensingPower`, `commSensingPower_eq_sum_trace`,
  `ofReal_commSensingPower_eq_of_isHermitian`.
- `\label{eq20}`: `satisfiesPowerBudget`.
- `\label{eq188}`, `\label{eq188a}`–`\label{eq188e}`: `IsSensingOnlyFeasible`,
  `convex_setOf_isSensingOnlyFeasible`, `concaveOn_sensingOnlyObjective`.
- `\label{sensing_perf}`: `beampatternMismatchSq`, `satisfiesBeampatternMismatch`,
  `convex_setOf_satisfiesBeampatternMismatch`.
-/

@[expose] public section

open scoped ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2401_17108

/-! ### Section II-A & Appendix A: Semantic Communication, BLEU Score, and Lemma 1 -/

section SemanticCommunication

/-- Real quadratic channel power $\mathrm{Re}\,\mathrm{Tr}(\mathbf{h}\mathbf{h}^H \mathbf{M})$ of a
channel vector `h : Fin N → ℂ` against a beamforming matrix `M : Matrix (Fin N) (Fin N) ℂ`. -/
def channelQuadPower {N : ℕ} (h : Fin N → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  Matrix.hermTraceInner (beamRankOneMatrix h) M
lemma channelQuadPower_def {N : ℕ} (h : Fin N → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) :
    channelQuadPower h M = Matrix.hermTraceInner (beamRankOneMatrix h) M := rfl

/-- Equivalence between trace form $\mathrm{Re}\,\mathrm{Tr}(\mathbf{h}\mathbf{h}^H \mathbf{M})$
and quadratic form $\mathrm{Re}(\mathbf{h}^H \mathbf{M} \mathbf{h})$. -/
theorem channelQuadPower_eq_re_dotProduct {N : ℕ} (h : Fin N → ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) :
    channelQuadPower h M = (star h ⬝ᵥ M.mulVec h).re := by
  rw [channelQuadPower_def, Matrix.hermTraceInner_def, beamRankOneMatrix_def]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- When `M` is Hermitian, the trace $\mathrm{Tr}(\mathbf{h}\mathbf{h}^H \mathbf{M})$ is purely
real and equals the real-valued `channelQuadPower h M`. -/
theorem ofReal_channelQuadPower_eq_of_isHermitian {N : ℕ} (h : Fin N → ℂ)
    {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian) :
    (channelQuadPower h M : ℂ) = (beamRankOneMatrix h * M).trace := by
  have htr : (beamRankOneMatrix h * M).trace = star h ⬝ᵥ M.mulVec h := by
    simp only [beamRankOneMatrix_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hstar : star (star h ⬝ᵥ M.mulVec h) = star h ⬝ᵥ M.mulVec h := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : star (M j i) = M i j := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM i) j
    rw [hij]
    ring
  rw [htr, channelQuadPower_eq_re_dotProduct]
  exact Complex.conj_eq_iff_re.mp (by simpa [RCLike.star_def] using hstar)

/-- The channel quadratic power $\mathrm{Re}\,\mathrm{Tr}(\mathbf{h}\mathbf{h}^H \mathbf{M})$ is
nonnegative whenever `M` is positive semidefinite. -/
theorem channelQuadPower_nonneg {N : ℕ} (h : Fin N → ℂ)
    {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.PosSemidef) :
    0 ≤ channelQuadPower h M := by
  rw [channelQuadPower_def]
  exact (posSemidef_beamRankOneMatrix h).hermTraceInner_nonneg hM

/-- On a rank-one beamforming matrix $\mathbf{w}\mathbf{w}^H$, the channel quadratic power reduces
to $|\mathbf{h}^H \mathbf{w}|^2$. -/
theorem channelQuadPower_beamRankOneMatrix {N : ℕ} (h w : Fin N → ℂ) :
    channelQuadPower h (beamRankOneMatrix w) = Complex.normSq (star h ⬝ᵥ w) := by
  rw [channelQuadPower_eq_re_dotProduct, beamRankOneMatrix_def]
  have hquad :
      star h ⬝ᵥ (Matrix.vecMulVec w (star w)).mulVec h =
        (star h ⬝ᵥ w) * star (star h ⬝ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum,
      star_mul', star_star, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]

@[simp, grind =] lemma channelQuadPower_zero {N : ℕ} (h : Fin N → ℂ) :
    channelQuadPower h 0 = 0 := by simp [channelQuadPower_def]
@[simp, grind =] lemma channelQuadPower_add {N : ℕ} (h : Fin N → ℂ)
    (M₁ M₂ : Matrix (Fin N) (Fin N) ℂ) :
    channelQuadPower h (M₁ + M₂) = channelQuadPower h M₁ + channelQuadPower h M₂ := by
  simp [channelQuadPower_def]
@[simp, grind =] lemma channelQuadPower_sub {N : ℕ} (h : Fin N → ℂ)
    (M₁ M₂ : Matrix (Fin N) (Fin N) ℂ) :
    channelQuadPower h (M₁ - M₂) = channelQuadPower h M₁ - channelQuadPower h M₂ := by
  simp [channelQuadPower_def]
@[simp, grind =] lemma channelQuadPower_smul {N : ℕ} (h : Fin N → ℂ) (r : ℝ)
    (M : Matrix (Fin N) (Fin N) ℂ) :
    channelQuadPower h (r • M) = r * channelQuadPower h M := by simp [channelQuadPower_def]
lemma channelQuadPower_sum {N : ℕ} {ι : Type*} (s : Finset ι) (h : Fin N → ℂ)
    (f : ι → Matrix (Fin N) (Fin N) ℂ) :
    channelQuadPower h (∑ i ∈ s, f i) = ∑ i ∈ s, channelQuadPower h (f i) := by
  simp [channelQuadPower_def, Matrix.hermTraceInner_sum_right]

/-- Interference-plus-noise denominator
$B_k = \sum_{k' \neq k} \mathrm{Tr}(\mathbf{h}_k\mathbf{h}_k^H \mathbf{W}_{k'}) +
\sum_{l=1}^L \mathrm{Tr}(\mathbf{h}_k\mathbf{h}_k^H \mathbf{R}_l) + \sigma_c^2$ at the $k$-th CU. -/
def cuInterferencePlusNoise {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq : ℝ) (k : Fin K) : ℝ :=
  (∑ k' ∈ Finset.univ.erase k, channelQuadPower (h k) (W_mat k')) +
    (∑ l : Fin L, channelQuadPower (h k) (R_mat l)) + σ_c_sq
lemma cuInterferencePlusNoise_def {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq : ℝ) (k : Fin K) :
    cuInterferencePlusNoise h W_mat R_mat σ_c_sq k =
      (∑ k' ∈ Finset.univ.erase k, channelQuadPower (h k) (W_mat k')) +
        (∑ l : Fin L, channelQuadPower (h k) (R_mat l)) + σ_c_sq := rfl

/-- Exact trace-of-sum form matching `\label{eq12}`:
$B_k = \mathrm{Re}\,\mathrm{Tr}(\mathbf{h}_k\mathbf{h}_k^H \sum_{k' \neq k} \mathbf{W}_{k'}) +
\mathrm{Re}\,\mathrm{Tr}(\mathbf{h}_k\mathbf{h}_k^H \sum_{l=1}^L \mathbf{R}_l) + \sigma_c^2$. -/
theorem cuInterferencePlusNoise_eq_channelQuadPower_sum {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq : ℝ) (k : Fin K) :
    cuInterferencePlusNoise h W_mat R_mat σ_c_sq k =
      channelQuadPower (h k) (∑ k' ∈ Finset.univ.erase k, W_mat k') +
        channelQuadPower (h k) (∑ l : Fin L, R_mat l) + σ_c_sq := by
  rw [cuInterferencePlusNoise_def, channelQuadPower_sum, channelQuadPower_sum]

/-- For positive semidefinite beamforming matrices and positive noise variance $\sigma_c^2 > 0$,
the CU interference-plus-noise power $B_k$ is strictly positive. -/
theorem cuInterferencePlusNoise_pos {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    {W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ} {σ_c_sq : ℝ}
    (hW : ∀ k', (W_mat k').PosSemidef) (hR : ∀ l, (R_mat l).PosSemidef)
    (hσ : 0 < σ_c_sq) (k : Fin K) :
    0 < cuInterferencePlusNoise h W_mat R_mat σ_c_sq k := by
  rw [cuInterferencePlusNoise_def]
  have h1 : 0 ≤ ∑ k' ∈ Finset.univ.erase k, channelQuadPower (h k) (W_mat k') :=
    Finset.sum_nonneg fun k' _ ↦ channelQuadPower_nonneg (h k) (hW k')
  have h2 : 0 ≤ ∑ l : Fin L, channelQuadPower (h k) (R_mat l) :=
    Finset.sum_nonneg fun l _ ↦ channelQuadPower_nonneg (h k) (hR l)
  linarith

/-- Total received signal-plus-interference-plus-noise power
$A_k = \sum_{k'=1}^K \mathrm{Tr}(\mathbf{h}_k\mathbf{h}_k^H \mathbf{W}_{k'}) +
\sum_{l=1}^L \mathrm{Tr}(\mathbf{h}_k\mathbf{h}_k^H \mathbf{R}_l) + \sigma_c^2$ at the $k$-th CU. -/
def cuTotalPower {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq : ℝ) (k : Fin K) : ℝ :=
  (∑ k' : Fin K, channelQuadPower (h k) (W_mat k')) +
    (∑ l : Fin L, channelQuadPower (h k) (R_mat l)) + σ_c_sq
lemma cuTotalPower_def {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq : ℝ) (k : Fin K) :
    cuTotalPower h W_mat R_mat σ_c_sq k =
      (∑ k' : Fin K, channelQuadPower (h k) (W_mat k')) +
        (∑ l : Fin L, channelQuadPower (h k) (R_mat l)) + σ_c_sq := rfl

/-- Decomposition $A_k = B_k + \mathrm{Tr}(\mathbf{h}_k\mathbf{h}_k^H \mathbf{W}_k)$ of total CU
power into interference-plus-noise power plus desired signal power. -/
theorem cuTotalPower_eq_add_channelQuadPower {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq : ℝ) (k : Fin K) :
    cuTotalPower h W_mat R_mat σ_c_sq k =
      cuInterferencePlusNoise h W_mat R_mat σ_c_sq k + channelQuadPower (h k) (W_mat k) := by
  rw [cuTotalPower_def, cuInterferencePlusNoise_def,
    ← Finset.add_sum_erase Finset.univ (fun k' ↦ channelQuadPower (h k) (W_mat k'))
      (Finset.mem_univ k)]
  ring

/-- For positive semidefinite beamforming matrices and positive noise variance $\sigma_c^2 > 0$,
the total CU received power $A_k$ is strictly positive. -/
theorem cuTotalPower_pos {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    {W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ} {σ_c_sq : ℝ}
    (hW : ∀ k', (W_mat k').PosSemidef) (hR : ∀ l, (R_mat l).PosSemidef)
    (hσ : 0 < σ_c_sq) (k : Fin K) :
    0 < cuTotalPower h W_mat R_mat σ_c_sq k := by
  rw [cuTotalPower_eq_add_channelQuadPower]
  exact add_pos_of_pos_of_nonneg (cuInterferencePlusNoise_pos h hW hR hσ k)
    (channelQuadPower_nonneg (h k) (hW k))

/-- Signal-to-interference-plus-noise ratio $\gamma_k$ at the $k$-th cellular user. -/
noncomputable def cuSINR {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq : ℝ) (k : Fin K) : ℝ :=
  channelQuadPower (h k) (W_mat k) / cuInterferencePlusNoise h W_mat R_mat σ_c_sq k
lemma cuSINR_def {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq : ℝ) (k : Fin K) :
    cuSINR h W_mat R_mat σ_c_sq k =
      channelQuadPower (h k) (W_mat k) / cuInterferencePlusNoise h W_mat R_mat σ_c_sq k := rfl

/-- Under positive semidefinite beamforming matrices and $\sigma_c^2 > 0$, the CU SINR $\gamma_k$
is nonnegative. -/
theorem cuSINR_nonneg {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    {W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ} {σ_c_sq : ℝ}
    (hW : ∀ k', (W_mat k').PosSemidef) (hR : ∀ l, (R_mat l).PosSemidef)
    (hσ : 0 < σ_c_sq) (k : Fin K) :
    0 ≤ cuSINR h W_mat R_mat σ_c_sq k :=
  div_nonneg (channelQuadPower_nonneg (h k) (hW k))
    (cuInterferencePlusNoise_pos h hW hR hσ k).le

/-- Identity $1 + \gamma_k = A_k / B_k$ relating the SINR of CU $k$ to the ratio of total received
power `cuTotalPower` and interference-plus-noise power `cuInterferencePlusNoise`. -/
theorem one_add_cuSINR_eq_div {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    {W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ} {σ_c_sq : ℝ}
    (hW : ∀ k', (W_mat k').PosSemidef) (hR : ∀ l, (R_mat l).PosSemidef)
    (hσ : 0 < σ_c_sq) (k : Fin K) :
    1 + cuSINR h W_mat R_mat σ_c_sq k =
      cuTotalPower h W_mat R_mat σ_c_sq k / cuInterferencePlusNoise h W_mat R_mat σ_c_sq k := by
  have hB : cuInterferencePlusNoise h W_mat R_mat σ_c_sq k ≠ 0 :=
    (cuInterferencePlusNoise_pos h hW hR hσ k).ne'
  rw [cuSINR_def, cuTotalPower_eq_add_channelQuadPower, one_add_div hB]

/-- Semantic transmission rate $S_k = \frac{1}{\rho_k}\log_2(1 + \gamma_k)$ for semantic extraction
ratio `ρ_k` and signal-to-interference-plus-noise ratio `γ_k`. -/
noncomputable def semanticRate (ρ_k γ_k : ℝ) : ℝ := (1 / ρ_k) * Real.logb 2 (1 + γ_k)
lemma semanticRate_def (ρ_k γ_k : ℝ) :
    semanticRate ρ_k γ_k = (1 / ρ_k) * Real.logb 2 (1 + γ_k) := rfl

/-- When the semantic extraction ratio is positive (`0 < ρ_k`) and the SINR is nonnegative
(`0 ≤ γ_k`), the semantic transmission rate is nonnegative. -/
theorem semanticRate_nonneg {ρ_k γ_k : ℝ} (hρ : 0 < ρ_k) (hγ : 0 ≤ γ_k) :
    0 ≤ semanticRate ρ_k γ_k := by
  rw [semanticRate_def]
  exact mul_nonneg (one_div_nonneg.mpr hρ.le) (Real.logb_nonneg (by norm_num) (by linarith))

/-- At unit extraction ratio $\rho_k = 1$ (no semantic compression), `semanticRate` reduces to the
classical Shannon spectral efficiency $\log_2(1 + \gamma_k)$. -/
@[simp, grind =] lemma semanticRate_one (γ_k : ℝ) :
    semanticRate 1 γ_k = Real.logb 2 (1 + γ_k) := by simp [semanticRate_def]
@[simp, grind =] lemma semanticRate_zero_sinr (ρ_k : ℝ) :
    semanticRate ρ_k 0 = 0 := by simp [semanticRate_def]

/-- BLEU brevity penalty $\mathrm{BP}(\mathrm{len}(c), \mathrm{len}(m))$, equal to $1$ when
$\mathrm{len}(c) > \mathrm{len}(m)$ and $\exp(1 - \mathrm{len}(m)/\mathrm{len}(c))$ when
$\mathrm{len}(c) \leq \mathrm{len}(m)$. -/
noncomputable def brevityPenalty (len_c len_m : ℝ) : ℝ :=
  if len_m < len_c then 1 else Real.exp (1 - len_m / len_c)
lemma brevityPenalty_def (len_c len_m : ℝ) :
    brevityPenalty len_c len_m =
      if len_m < len_c then 1 else Real.exp (1 - len_m / len_c) := rfl

/-- General $G$-gram BLEU score
$\mathrm{BLEU} = \mathrm{BP} \cdot \exp(\sum_{g=1}^G w_g \ln p_g)$ for extracted message length
`len_c`, original message length `len_m`, $g$-gram weights `w : Fin G → ℝ`, and $g$-gram precision
scores `p : Fin G → ℝ`. -/
noncomputable def bleuScoreGeneral {G : ℕ} (len_c len_m : ℝ) (w p : Fin G → ℝ) : ℝ :=
  brevityPenalty len_c len_m * Real.exp (∑ g : Fin G, w g * Real.log (p g))
lemma bleuScoreGeneral_def {G : ℕ} (len_c len_m : ℝ) (w p : Fin G → ℝ) :
    bleuScoreGeneral len_c len_m w p =
      brevityPenalty len_c len_m * Real.exp (∑ g : Fin G, w g * Real.log (p g)) := rfl

/-- Semantic-compression BLEU score
$\mathrm{BLEU}_k = e^{1 - 1/\rho_k} \exp(\sum_{g=1}^G w_{g,k} \ln p_{g,k})$ in terms of the
semantic extraction ratio $\rho_k = \mathrm{len}(c_k)/\mathrm{len}(m_k) \in (0, 1]$. -/
noncomputable def bleuScore {G : ℕ} (ρ_k : ℝ) (w_k p_k : Fin G → ℝ) : ℝ :=
  Real.exp (1 - 1 / ρ_k) * Real.exp (∑ g : Fin G, w_k g * Real.log (p_k g))
lemma bleuScore_def {G : ℕ} (ρ_k : ℝ) (w_k p_k : Fin G → ℝ) :
    bleuScore ρ_k w_k p_k =
      Real.exp (1 - 1 / ρ_k) * Real.exp (∑ g : Fin G, w_k g * Real.log (p_k g)) := rfl

/-- The BLEU score `bleuScore ρ_k w_k p_k` is strictly positive for all parameters. -/
theorem bleuScore_pos {G : ℕ} (ρ_k : ℝ) (w_k p_k : Fin G → ℝ) :
    0 < bleuScore ρ_k w_k p_k :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

/-- When $0 < \mathrm{len}(c) \leq \mathrm{len}(m)$, `bleuScoreGeneral len_c len_m w p` coincides
with `bleuScore (len_c / len_m) w p`. -/
theorem bleuScoreGeneral_eq_bleuScore {G : ℕ} {len_c len_m : ℝ}
    (hc : 0 < len_c) (hcm : len_c ≤ len_m) (w p : Fin G → ℝ) :
    bleuScoreGeneral len_c len_m w p = bleuScore (len_c / len_m) w p := by
  have hnot : ¬ len_m < len_c := not_lt.mpr hcm
  have hdiv : len_m / len_c = 1 / (len_c / len_m) :=
    (div_eq_iff hc.ne').mpr (by rw [one_div, inv_div, div_mul_cancel₀ _ hc.ne'])
  simp only [bleuScoreGeneral_def, bleuScore_def, brevityPenalty_def, hnot, ↓reduceIte, hdiv]

/-- Log-BLEU identity (Appendix A):
$\ln(\mathrm{BLEU}_k) = 1 - \frac{1}{\rho_k} + \sum_{g=1}^G w_{g,k} \ln p_{g,k}$. -/
theorem log_bleuScore {G : ℕ} (ρ_k : ℝ) (w_k p_k : Fin G → ℝ) :
    Real.log (bleuScore ρ_k w_k p_k) =
      1 - 1 / ρ_k + ∑ g : Fin G, w_k g * Real.log (p_k g) := by
  rw [bleuScore_def, ← Real.exp_add, Real.log_exp]

/-- Analytical lower bound $(1 - \ln Q + \sum_{g=1}^G w_{g,k} \ln p_{g,k})^{-1}$ on the semantic
extraction ratio $\rho_k$ induced by a BLEU quality threshold $Q$. -/
noncomputable def extractionRatioLowerBound {G : ℕ} (Q : ℝ) (w_k p_k : Fin G → ℝ) : ℝ :=
  1 / (1 - Real.log Q + ∑ g : Fin G, w_k g * Real.log (p_k g))
lemma extractionRatioLowerBound_def {G : ℕ} (Q : ℝ) (w_k p_k : Fin G → ℝ) :
    extractionRatioLowerBound Q w_k p_k =
      1 / (1 - Real.log Q + ∑ g : Fin G, w_k g * Real.log (p_k g)) := rfl

/-- **Extraction-Ratio Lower Bound from BLEU Threshold**:
If $\rho_k > 0$, $Q > 0$, and $\mathrm{BLEU}_k \geq Q$, then
$\rho_k \geq (1 - \ln Q + \sum_{g=1}^G w_{g,k} \ln p_{g,k})^{-1}$. -/
theorem extractionRatioLowerBound_le_of_bleuScore_ge {G : ℕ} {ρ_k Q : ℝ}
    {w_k p_k : Fin G → ℝ} (hρ : 0 < ρ_k) (hQ : 0 < Q)
    (hBLEU : Q ≤ bleuScore ρ_k w_k p_k) :
    extractionRatioLowerBound Q w_k p_k ≤ ρ_k := by
  have hlog : Real.log Q ≤ 1 - 1 / ρ_k + ∑ g : Fin G, w_k g * Real.log (p_k g) := by
    rw [← log_bleuScore ρ_k w_k p_k]
    exact Real.log_le_log hQ hBLEU
  have hinv_le : 1 / ρ_k ≤ 1 - Real.log Q + ∑ g : Fin G, w_k g * Real.log (p_k g) := by
    linarith
  rw [extractionRatioLowerBound_def]
  simpa only [one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.mpr hρ) hinv_le

/-- Equivalence between the BLEU score lower-bound constraint $\mathrm{BLEU}_k \geq Q$ and the
extraction-ratio lower bound `extractionRatioLowerBound Q w_k p_k ≤ ρ_k` whenever $\rho_k > 0$,
$Q > 0$, and $1 - \ln Q + \sum_{g=1}^G w_{g,k} \ln p_{g,k} > 0$. -/
theorem bleuScore_ge_iff_extractionRatioLowerBound_le {G : ℕ} {ρ_k Q : ℝ}
    {w_k p_k : Fin G → ℝ} (hρ : 0 < ρ_k) (hQ : 0 < Q)
    (hdenom : 0 < 1 - Real.log Q + ∑ g : Fin G, w_k g * Real.log (p_k g)) :
    Q ≤ bleuScore ρ_k w_k p_k ↔ extractionRatioLowerBound Q w_k p_k ≤ ρ_k := by
  refine ⟨extractionRatioLowerBound_le_of_bleuScore_ge hρ hQ, fun hle ↦ ?_⟩
  rw [extractionRatioLowerBound_def] at hle
  have hinv : 1 / ρ_k ≤ 1 - Real.log Q + ∑ g : Fin G, w_k g * Real.log (p_k g) := by
    simpa only [one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.mpr hdenom) hle
  have hlog : Real.log Q ≤ Real.log (bleuScore ρ_k w_k p_k) := by rw [log_bleuScore]; linarith
  exact (Real.log_le_log_iff hQ (bleuScore_pos ρ_k w_k p_k)).mp hlog

/-- Under the compatibility condition $\ln Q \leq \sum_{g=1}^G w_{g,k} \ln p_{g,k}$, the extraction
ratio lower bound is strictly positive. -/
theorem extractionRatioLowerBound_pos_of_log_le {G : ℕ} {Q : ℝ}
    {w_k p_k : Fin G → ℝ}
    (hlog : Real.log Q ≤ ∑ g : Fin G, w_k g * Real.log (p_k g)) :
    0 < extractionRatioLowerBound Q w_k p_k := by
  rw [extractionRatioLowerBound_def]; exact one_div_pos.mpr (by linarith)

/-- Under the compatibility condition $\ln Q \leq \sum_{g=1}^G w_{g,k} \ln p_{g,k}$, the extraction
ratio lower bound is at most $1$. -/
theorem extractionRatioLowerBound_le_one_of_log_le {G : ℕ} {Q : ℝ}
    {w_k p_k : Fin G → ℝ}
    (hlog : Real.log Q ≤ ∑ g : Fin G, w_k g * Real.log (p_k g)) :
    extractionRatioLowerBound Q w_k p_k ≤ 1 := by
  rw [extractionRatioLowerBound_def]; exact div_le_one_of_le₀ (by linarith) (by linarith)

end SemanticCommunication

/-! ### Section II-B: Semantic Security -/

section SemanticSecurity

/-- Eavesdropper interference-plus-noise denominator
$\sum_{l'=1}^L \mathrm{Tr}(\mathbf{h}_l\mathbf{h}_l^H \mathbf{R}_{l'}) + \sigma_r^2$ at the $l$-th
target/eavesdropper. -/
def eavesdropperInterferencePlusNoise {N L : ℕ} (h_eav : Fin L → Fin N → ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_r_sq : ℝ) (l : Fin L) : ℝ :=
  (∑ l' : Fin L, channelQuadPower (h_eav l) (R_mat l')) + σ_r_sq
lemma eavesdropperInterferencePlusNoise_def {N L : ℕ} (h_eav : Fin L → Fin N → ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_r_sq : ℝ) (l : Fin L) :
    eavesdropperInterferencePlusNoise h_eav R_mat σ_r_sq l =
      (∑ l' : Fin L, channelQuadPower (h_eav l) (R_mat l')) + σ_r_sq := rfl

/-- Exact trace-of-sum form matching `\label{eq15}`:
$\mathrm{Re}\,\mathrm{Tr}(\mathbf{h}_l\mathbf{h}_l^H \sum_{l'=1}^L \mathbf{R}_{l'}) +
\sigma_r^2$. -/
theorem eavesdropperInterferencePlusNoise_eq_channelQuadPower_sum {N L : ℕ}
    (h_eav : Fin L → Fin N → ℂ) (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (σ_r_sq : ℝ) (l : Fin L) :
    eavesdropperInterferencePlusNoise h_eav R_mat σ_r_sq l =
      channelQuadPower (h_eav l) (∑ l' : Fin L, R_mat l') + σ_r_sq := by
  rw [eavesdropperInterferencePlusNoise_def, channelQuadPower_sum]

/-- For positive semidefinite radar beamforming matrices and $\sigma_r^2 > 0$, the eavesdropper
interference-plus-noise power is strictly positive. -/
theorem eavesdropperInterferencePlusNoise_pos {N L : ℕ} (h_eav : Fin L → Fin N → ℂ)
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ} {σ_r_sq : ℝ}
    (hR : ∀ l', (R_mat l').PosSemidef) (hσ : 0 < σ_r_sq) (l : Fin L) :
    0 < eavesdropperInterferencePlusNoise h_eav R_mat σ_r_sq l := by
  rw [eavesdropperInterferencePlusNoise_def]
  have h1 : 0 ≤ ∑ l' : Fin L, channelQuadPower (h_eav l) (R_mat l') :=
    Finset.sum_nonneg fun l' _ ↦ channelQuadPower_nonneg (h_eav l) (hR l')
  linarith

/-- Eavesdropper signal-to-noise ratio
$\Gamma_{l|k} = \frac{\mathrm{Tr}(\mathbf{h}_l\mathbf{h}_l^H \mathbf{W}_k)}
{\sum_{l'=1}^L \mathrm{Tr}(\mathbf{h}_l\mathbf{h}_l^H \mathbf{R}_{l'}) + \sigma_r^2}$ at the $l$-th
target/eavesdropper regarding the confidential message of the $k$-th CU. -/
noncomputable def eavesdropperSNR {N K L : ℕ} (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_r_sq : ℝ) (l : Fin L) (k : Fin K) : ℝ :=
  channelQuadPower (h_eav l) (W_mat k) /
    eavesdropperInterferencePlusNoise h_eav R_mat σ_r_sq l
lemma eavesdropperSNR_def {N K L : ℕ} (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_r_sq : ℝ) (l : Fin L) (k : Fin K) :
    eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k =
      channelQuadPower (h_eav l) (W_mat k) /
        eavesdropperInterferencePlusNoise h_eav R_mat σ_r_sq l := rfl

/-- For positive semidefinite beamforming matrices and $\sigma_r^2 > 0$, the eavesdropper SNR
$\Gamma_{l|k}$ is nonnegative. -/
theorem eavesdropperSNR_nonneg {N K L : ℕ} (h_eav : Fin L → Fin N → ℂ)
    {W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ} {σ_r_sq : ℝ}
    (hW : ∀ k, (W_mat k).PosSemidef) (hR : ∀ l', (R_mat l').PosSemidef)
    (hσ : 0 < σ_r_sq) (l : Fin L) (k : Fin K) :
    0 ≤ eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k :=
  div_nonneg (channelQuadPower_nonneg (h_eav l) (hW k))
    (eavesdropperInterferencePlusNoise_pos h_eav hR hσ l).le

/-- Semantic transmission rate $S_{l|k} = \frac{1}{\rho_k}\log_2(1 + \Gamma_{l|k})$ of the $l$-th
eavesdropper regarding the $k$-th CU. -/
noncomputable def eavesdropperSemanticRate (ρ_k Γ_lk : ℝ) : ℝ := semanticRate ρ_k Γ_lk
lemma eavesdropperSemanticRate_def (ρ_k Γ_lk : ℝ) :
    eavesdropperSemanticRate ρ_k Γ_lk = semanticRate ρ_k Γ_lk := rfl

/-- Worst-case semantic secrecy rate
$\mathrm{SSR}_k = \min_{l \in \mathcal{L}} [S_k - S_{l|k}]^+$ of the $k$-th CU across all $L$
potential eavesdroppers (`[NeZero L]`). -/
def worstCaseSSR {L : ℕ} [NeZero L] (S_k : ℝ) (S_eav_k : Fin L → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun l ↦ max 0 (S_k - S_eav_k l))
lemma worstCaseSSR_def {L : ℕ} [NeZero L] (S_k : ℝ) (S_eav_k : Fin L → ℝ) :
    worstCaseSSR S_k S_eav_k =
      Finset.univ.inf' Finset.univ_nonempty (fun l ↦ max 0 (S_k - S_eav_k l)) := rfl

/-- The worst-case semantic secrecy rate $\mathrm{SSR}_k$ is always nonnegative. -/
theorem worstCaseSSR_nonneg {L : ℕ} [NeZero L] (S_k : ℝ) (S_eav_k : Fin L → ℝ) :
    0 ≤ worstCaseSSR S_k S_eav_k := by
  rw [worstCaseSSR_def, Finset.le_inf'_iff]; exact fun l _ ↦ le_max_left 0 _

/-- **Worst-Case SSR Reformulation**:
$\min_{l \in \mathcal{L}} [S_k - S_{l|k}]^+ = [S_k - \max_{l \in \mathcal{L}} S_{l|k}]^+$. -/
theorem worstCaseSSR_eq_max_sub_sup' {L : ℕ} [NeZero L] (S_k : ℝ) (S_eav_k : Fin L → ℝ) :
    worstCaseSSR S_k S_eav_k =
      max 0 (S_k - Finset.univ.sup' Finset.univ_nonempty S_eav_k) := by
  rw [worstCaseSSR_def]
  apply le_antisymm
  · obtain ⟨l₀, hl₀, hsup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty S_eav_k
    rw [hsup]
    exact Finset.inf'_le (fun l ↦ max 0 (S_k - S_eav_k l)) hl₀
  · rw [Finset.le_inf'_iff]
    intro l hl
    exact max_le_max_left 0 (sub_le_sub_left (Finset.le_sup' S_eav_k hl) S_k)

end SemanticSecurity

/-! ### Section II-C & II-D: Power Budget and Sensing Performance -/

section PowerAndSensing

/-- Semantic extraction computation power $P_{\mathrm{comp}} = \sum_{k=1}^K F \ln(1/\rho_k)$ for
power conversion coefficient `F : ℝ` and extraction-ratio profile `ρ : Fin K → ℝ`. -/
noncomputable def semanticCompPower {K : ℕ} (F : ℝ) (ρ : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, F * Real.log (1 / ρ k)
lemma semanticCompPower_def {K : ℕ} (F : ℝ) (ρ : Fin K → ℝ) :
    semanticCompPower F ρ = ∑ k : Fin K, F * Real.log (1 / ρ k) := rfl

/-- When $F \geq 0$ and $0 < \rho_k \leq 1$ for all $k$, the semantic computation power
$P_{\mathrm{comp}}$ is nonnegative. -/
theorem semanticCompPower_nonneg {K : ℕ} {F : ℝ} {ρ : Fin K → ℝ}
    (hF : 0 ≤ F) (hρ : ∀ k, 0 < ρ k ∧ ρ k ≤ 1) :
    0 ≤ semanticCompPower F ρ := by
  rw [semanticCompPower_def]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg hF (Real.log_nonneg (one_le_one_div (hρ k).1 (hρ k).2))

/-- When $\rho_k = 1$ for all $k$ (no semantic compression), the semantic computation power is
zero. -/
@[simp, grind =] lemma semanticCompPower_ones {K : ℕ} (F : ℝ) :
    semanticCompPower F (fun _ : Fin K ↦ (1 : ℝ)) = 0 := by simp [semanticCompPower_def]

/-- When $F \geq 0$, the semantic computation power $P_{\mathrm{comp}}(\rho) =
\sum_{k=1}^K F \ln(1/\rho_k)$ is convex on the positive orthant $\{\rho \in \mathbb{R}^K :
\forall k, \rho_k > 0\}$. -/
theorem convexOn_semanticCompPower {K : ℕ} {F : ℝ} (hF : 0 ≤ F) :
    ConvexOn ℝ {ρ : Fin K → ℝ | ∀ k, 0 < ρ k} (semanticCompPower F) := by
  have hS : Convex ℝ {ρ : Fin K → ℝ | ∀ k, 0 < ρ k} := by
    intro x hx y hy a b ha hb hab k
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    have hmin : min (x k) (y k) ≤ a * x k + b * y k := by
      calc min (x k) (y k) = (a + b) * min (x k) (y k) := by rw [hab, one_mul]
        _ = a * min (x k) (y k) + b * min (x k) (y k) := by ring
        _ ≤ a * x k + b * y k := add_le_add
            (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
    exact (lt_min (hx k) (hy k)).trans_le hmin
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [semanticCompPower_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hconv_neg_log : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ -Real.log t) :=
    strictConcaveOn_log_Ioi.concaveOn.neg
  have hlog_ineq := hconv_neg_log.2 (hx k) (hy k) ha hb hab
  simp only [smul_eq_mul] at hlog_ineq
  rw [one_div, Real.log_inv, one_div, Real.log_inv, one_div, Real.log_inv]
  change F * -Real.log (a * x k + b * y k) ≤
    a * (F * -Real.log (x k)) + b * (F * -Real.log (y k))
  calc F * -Real.log (a * x k + b * y k)
      ≤ F * (a * -Real.log (x k) + b * -Real.log (y k)) :=
        mul_le_mul_of_nonneg_left hlog_ineq hF
    _ = a * (F * -Real.log (x k)) + b * (F * -Real.log (y k)) := by ring

/-- Communication-and-sensing transmit power
$P_{\mathrm{c\&s}} = \mathrm{Re}\,\mathrm{Tr}(\sum_{k=1}^K \mathbf{W}_k +
\sum_{l=1}^L \mathbf{R}_l)$. -/
def commSensingPower {N K L : ℕ}
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (transmitCovarianceMatrix W_mat R_mat).trace.re
lemma commSensingPower_def {N K L : ℕ}
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    commSensingPower W_mat R_mat = (transmitCovarianceMatrix W_mat R_mat).trace.re := rfl

/-- When all beamforming matrices are Hermitian, the complex trace of the transmit covariance
matrix is purely real and coincides with `commSensingPower`. -/
theorem ofReal_commSensingPower_eq_of_isHermitian {N K L : ℕ}
    {W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ}
    (hW : ∀ k, (W_mat k).IsHermitian) (hR : ∀ l, (R_mat l).IsHermitian) :
    (commSensingPower W_mat R_mat : ℂ) = (transmitCovarianceMatrix W_mat R_mat).trace := by
  have hH := isHermitian_transmitCovarianceMatrix hW hR
  have hstar :
      star (transmitCovarianceMatrix W_mat R_mat).trace =
        (transmitCovarianceMatrix W_mat R_mat).trace := by
    rw [← Matrix.trace_conjTranspose, hH]
  rw [commSensingPower_def]
  exact Complex.conj_eq_iff_re.mp (by simpa [RCLike.star_def] using hstar)

/-- Additivity of `commSensingPower` across individual communication and radar beamforming
traces. -/
theorem commSensingPower_eq_sum_trace {N K L : ℕ}
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    commSensingPower W_mat R_mat =
      (∑ k : Fin K, (W_mat k).trace.re) + (∑ l : Fin L, (R_mat l).trace.re) := by
  simp [commSensingPower_def, transmitCovarianceMatrix_def, Matrix.trace_sum, Complex.re_sum]

/-- For positive semidefinite communication and radar beamforming matrices, the transmit power
$P_{\mathrm{c\&s}}$ is nonnegative. -/
theorem commSensingPower_nonneg {N K L : ℕ}
    {W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ}
    (hW : ∀ k, (W_mat k).PosSemidef) (hR : ∀ l, (R_mat l).PosSemidef) :
    0 ≤ commSensingPower W_mat R_mat := by
  rw [commSensingPower_def]
  exact (RCLike.nonneg_iff.mp (posSemidef_transmitCovarianceMatrix hW hR).trace_nonneg).1

/-- Total BS power budget constraint $P_{\mathrm{comp}} + P_{\mathrm{c\&s}} \leq P_t$. -/
def satisfiesPowerBudget {N K L : ℕ} (F : ℝ) (ρ : Fin K → ℝ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (P_t : ℝ) : Prop :=
  semanticCompPower F ρ + commSensingPower W_mat R_mat ≤ P_t
lemma satisfiesPowerBudget_def {N K L : ℕ} (F : ℝ) (ρ : Fin K → ℝ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (P_t : ℝ) :
    satisfiesPowerBudget F ρ W_mat R_mat P_t =
      (semanticCompPower F ρ + commSensingPower W_mat R_mat ≤ P_t) := rfl
@[simp, grind =] lemma satisfiesPowerBudget_iff {N K L : ℕ} (F : ℝ) (ρ : Fin K → ℝ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (P_t : ℝ) :
    satisfiesPowerBudget F ρ W_mat R_mat P_t ↔
      semanticCompPower F ρ + commSensingPower W_mat R_mat ≤ P_t := .rfl

/-- Feasibility predicate for the sensing-only desired covariance optimization problem
(`\label{eq188b}`–`\label{eq188e}`): mainlobe-to-sidelobe margin $t$ for all targets $l$ and
sidelobe angles $\theta_m \in \Omega$, zero cross-correlation between distinct target directions,
trace power budget $\mathrm{Re}\,\mathrm{Tr}(\mathbf{R}_d) \leq P_t$, positive semidefiniteness
$\mathbf{R}_d \succeq 0$, and Hermiticity $\mathbf{R}_d = \mathbf{R}_d^H$. -/
def IsSensingOnlyFeasible {N L : ℕ} (d lam : ℝ) (θ_target : Fin L → ℝ)
    (Ω_sidelobe : Set ℝ) (P_t : ℝ) (t : ℝ) (R_d : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (∀ l : Fin L, ∀ θ_m ∈ Ω_sidelobe,
    t ≤ transmitBeampattern d lam R_d (θ_target l) - transmitBeampattern d lam R_d θ_m) ∧
  (∀ l l' : Fin L, l ≠ l' →
    star (ulaSteeringVec N d lam (θ_target l)) ⬝ᵥ
      R_d.mulVec (ulaSteeringVec N d lam (θ_target l')) = 0) ∧
  R_d.trace.re ≤ P_t ∧
  R_d.PosSemidef ∧
  R_d.IsHermitian
lemma isSensingOnlyFeasible_def {N L : ℕ} (d lam : ℝ) (θ_target : Fin L → ℝ)
    (Ω_sidelobe : Set ℝ) (P_t : ℝ) (t : ℝ) (R_d : Matrix (Fin N) (Fin N) ℂ) :
    IsSensingOnlyFeasible d lam θ_target Ω_sidelobe P_t t R_d =
      ((∀ l : Fin L, ∀ θ_m ∈ Ω_sidelobe,
        t ≤ transmitBeampattern d lam R_d (θ_target l) - transmitBeampattern d lam R_d θ_m) ∧
      (∀ l l' : Fin L, l ≠ l' →
        star (ulaSteeringVec N d lam (θ_target l)) ⬝ᵥ
          R_d.mulVec (ulaSteeringVec N d lam (θ_target l')) = 0) ∧
      R_d.trace.re ≤ P_t ∧
      R_d.PosSemidef ∧
      R_d.IsHermitian) := rfl

/-- The feasible set of the sensing-only covariance design problem is convex in
$(t, \mathbf{R}_d)$. -/
theorem convex_setOf_isSensingOnlyFeasible {N L : ℕ} (d lam : ℝ) (θ_target : Fin L → ℝ)
    (Ω_sidelobe : Set ℝ) (P_t : ℝ) :
    Convex ℝ {p : ℝ × Matrix (Fin N) (Fin N) ℂ |
      IsSensingOnlyFeasible d lam θ_target Ω_sidelobe P_t p.1 p.2} := by
  intro ⟨t₁, R₁⟩ h₁ ⟨t₂, R₂⟩ h₂ a b ha hb hab
  rcases h₁ with ⟨hmargin₁, hcorr₁, htr₁, hpsd₁, _⟩
  rcases h₂ with ⟨hmargin₂, hcorr₂, htr₂, hpsd₂, _⟩
  have hpsd : (a • R₁ + b • R₂).PosSemidef := (hpsd₁.smul ha).add (hpsd₂.smul hb)
  refine ⟨?_, ?_, ?_, hpsd, hpsd.isHermitian⟩
  · intro l θ_m hθ
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, transmitBeampattern_add,
      transmitBeampattern_smul]
    have h₁ := hmargin₁ l θ_m hθ
    have h₂ := hmargin₂ l θ_m hθ
    nlinarith
  · intro l l' hne
    simp only [Prod.smul_mk, Prod.mk_add_mk, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, hcorr₁ l l' hne, hcorr₂ l l' hne, smul_zero, add_zero]
  · simp only [Prod.smul_mk, Prod.mk_add_mk, Matrix.trace_add, Matrix.trace_smul, Complex.add_re,
      Complex.real_smul, Complex.re_ofReal_mul]
    calc a * R₁.trace.re + b * R₂.trace.re
        ≤ a * P_t + b * P_t := add_le_add
            (mul_le_mul_of_nonneg_left htr₁ ha) (mul_le_mul_of_nonneg_left htr₂ hb)
      _ = P_t := by rw [← add_mul, hab, one_mul]

/-- The maximization objective $(t, \mathbf{R}_d) \mapsto t$ of the sensing-only covariance design
problem is concave on its convex feasible set, establishing that `\label{eq188}`
is a convex optimization problem. -/
theorem concaveOn_sensingOnlyObjective {N L : ℕ} (d lam : ℝ) (θ_target : Fin L → ℝ)
    (Ω_sidelobe : Set ℝ) (P_t : ℝ) :
    ConcaveOn ℝ {p : ℝ × Matrix (Fin N) (Fin N) ℂ |
      IsSensingOnlyFeasible d lam θ_target Ω_sidelobe P_t p.1 p.2} Prod.fst :=
  (LinearMap.fst ℝ ℝ (Matrix (Fin N) (Fin N) ℂ)).concaveOn
    (convex_setOf_isSensingOnlyFeasible d lam θ_target Ω_sidelobe P_t)

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm beampattern mismatch
$\|\mathbf{R}_d - (\sum_{k=1}^K \mathbf{W}_k + \sum_{l=1}^L \mathbf{R}_l)\|_F^2$ between the
desired sensing-only covariance matrix `R_d` and the ISSC transmit covariance matrix. -/
noncomputable def beampatternMismatchSq {N K L : ℕ}
    (R_d : Matrix (Fin N) (Fin N) ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ‖R_d - transmitCovarianceMatrix W_mat R_mat‖ ^ 2

open scoped Matrix.Norms.Frobenius in
lemma beampatternMismatchSq_def {N K L : ℕ}
    (R_d : Matrix (Fin N) (Fin N) ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    beampatternMismatchSq R_d W_mat R_mat =
      ‖R_d - transmitCovarianceMatrix W_mat R_mat‖ ^ 2 := rfl

/-- The squared Frobenius beampattern mismatch is always nonnegative. -/
theorem beampatternMismatchSq_nonneg {N K L : ℕ}
    (R_d : Matrix (Fin N) (Fin N) ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ beampatternMismatchSq R_d W_mat R_mat := by
  open scoped Matrix.Norms.Frobenius in
  exact sq_nonneg _

/-- Sensing performance beampattern mismatch constraint
$\|\mathbf{R}_d - (\sum_{k=1}^K \mathbf{W}_k + \sum_{l=1}^L \mathbf{R}_l)\|_F^2 \leq \xi$. -/
def satisfiesBeampatternMismatch {N K L : ℕ}
    (R_d : Matrix (Fin N) (Fin N) ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (ξ : ℝ) : Prop :=
  beampatternMismatchSq R_d W_mat R_mat ≤ ξ
lemma satisfiesBeampatternMismatch_def {N K L : ℕ}
    (R_d : Matrix (Fin N) (Fin N) ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (ξ : ℝ) :
    satisfiesBeampatternMismatch R_d W_mat R_mat ξ =
      (beampatternMismatchSq R_d W_mat R_mat ≤ ξ) := rfl
@[simp, grind =] lemma satisfiesBeampatternMismatch_iff {N K L : ℕ}
    (R_d : Matrix (Fin N) (Fin N) ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (ξ : ℝ) :
    satisfiesBeampatternMismatch R_d W_mat R_mat ξ ↔
      beampatternMismatchSq R_d W_mat R_mat ≤ ξ := .rfl

/-- For any threshold $\xi \geq 0$, the set of beamforming tuples $(\mathbf{W}, \mathbf{R})$
satisfying the squared Frobenius beampattern mismatch constraint is
convex. -/
theorem convex_setOf_satisfiesBeampatternMismatch {N K L : ℕ}
    (R_d : Matrix (Fin N) (Fin N) ℂ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    Convex ℝ {p : (Fin K → Matrix (Fin N) (Fin N) ℂ) × (Fin L → Matrix (Fin N) (Fin N) ℂ) |
      satisfiesBeampatternMismatch R_d p.1 p.2 ξ} := by
  open scoped Matrix.Norms.Frobenius in
  intro ⟨W₁, R₁⟩ h₁ ⟨W₂, R₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, satisfiesBeampatternMismatch_iff, beampatternMismatchSq_def]
    at h₁ h₂ ⊢
  have hcov :
      transmitCovarianceMatrix (a • W₁ + b • W₂) (a • R₁ + b • R₂) =
        a • transmitCovarianceMatrix W₁ R₁ + b • transmitCovarianceMatrix W₂ R₂ := by
    simp only [transmitCovarianceMatrix_def, Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib,
      ← Finset.smul_sum, smul_add]
    abel
  have hdiff :
      R_d - transmitCovarianceMatrix (a • W₁ + b • W₂) (a • R₁ + b • R₂) =
        a • (R_d - transmitCovarianceMatrix W₁ R₁) +
          b • (R_d - transmitCovarianceMatrix W₂ R₂) := by
    rw [hcov, smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  have hn₁ : ‖R_d - transmitCovarianceMatrix W₁ R₁‖ ≤ Real.sqrt ξ :=
    Real.le_sqrt_of_sq_le h₁
  have hn₂ : ‖R_d - transmitCovarianceMatrix W₂ R₂‖ ≤ Real.sqrt ξ :=
    Real.le_sqrt_of_sq_le h₂
  have hcomb :
      ‖R_d - transmitCovarianceMatrix (a • W₁ + b • W₂) (a • R₁ + b • R₂)‖ ≤ Real.sqrt ξ := by
    rw [hdiff]
    calc ‖a • (R_d - transmitCovarianceMatrix W₁ R₁) +
          b • (R_d - transmitCovarianceMatrix W₂ R₂)‖
        ≤ ‖a • (R_d - transmitCovarianceMatrix W₁ R₁)‖ +
            ‖b • (R_d - transmitCovarianceMatrix W₂ R₂)‖ := norm_add_le _ _
      _ = a * ‖R_d - transmitCovarianceMatrix W₁ R₁‖ +
            b * ‖R_d - transmitCovarianceMatrix W₂ R₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * Real.sqrt ξ + b * Real.sqrt ξ :=
          add_le_add (mul_le_mul_of_nonneg_left hn₁ ha) (mul_le_mul_of_nonneg_left hn₂ hb)
      _ = Real.sqrt ξ := by rw [← add_mul, hab, one_mul]
  calc ‖R_d - transmitCovarianceMatrix (a • W₁ + b • W₂) (a • R₁ + b • R₂)‖ ^ 2
      ≤ Real.sqrt ξ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcomb 2
    _ = ξ := Real.sq_sqrt hξ

end PowerAndSensing

end Papers.arxiv_2401_17108
