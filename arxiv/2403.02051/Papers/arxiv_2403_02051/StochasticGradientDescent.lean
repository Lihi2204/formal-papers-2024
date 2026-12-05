/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umut Şimşekli, Mert Gürbüzbalaban, Sinan
   Yıldırım, Lingjiong Zhu, "Privacy of SGD under Gaussian or Heavy-Tailed Noise: Guarantees
   without Gradient Clipping", arXiv:2403.02051 (v1), https://arxiv.org/abs/2403.02051. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02051.GDContraction
public import Papers.arxiv_2403_02051.LargePLyapunov
public import Papers.arxiv_2403_02051.Perturbation
public import Papers.arxiv_2403_02051.RegressionExamples

/-!
# Privacy Guarantee for Heavy-Tailed Noisy Minibatch SGD

Formalizes the minibatch SGD Markov-chain stability bridge, the Appendix C small-$p$ ergodicity
and one-step sensitivity lemmas (Lemma 18, Lemma 20), the $(0, \delta)$-DP bound for noisy
minibatch SGD (Theorem 12), its $H_{1 + p} = O(d^{(\alpha + 1) / 2})$ dimension scaling, and a
concrete $d = 2, n = 4, b = 2$ non-vacuity witness on realizable ridge regression for
`arXiv:2403.02051v1`.

## Main declarations

* `Papers.«arxiv-2403.02051».sgdKernel_eq_finsetAvgKernel`,
  `Papers.«arxiv-2403.02051».integrable_lyapunovV_sgdKernel_small_p`: `finsetAvgKernel` bridge and
  small-$p$ Lyapunov integrability for `sgdKernel`.
* `Papers.«arxiv-2403.02051».lem_erg_sgd`: $V_p$-uniform ergodicity of noisy minibatch SGD
  (Lemma 18).
* `Papers.«arxiv-2403.02051».lem_tv_sgd`: $O(1 / n)$ one-step $V_p$-norm sensitivity of noisy
  minibatch SGD (Lemma 20).
* `Papers.«arxiv-2403.02051».sgdDPDelta`, `Papers.«arxiv-2403.02051».sgdDPDelta_def`,
  `Papers.«arxiv-2403.02051».sgdDPDelta_nonneg`, `Papers.«arxiv-2403.02051».thm_dp_sgd`,
  `Papers.«arxiv-2403.02051».sgdDPDelta_dimension_scaling`: explicit batch-size-independent
  privacy bound (Eq. (20)), $(0, \delta)$-differential privacy of noisy minibatch SGD
  (Theorem 12), and dimension-scaling upper bound.
* `Papers.«arxiv-2403.02051».thm_dp_sgd_d2_b2_nonvacuity`: concrete $d = 2, n = 4, b = 2$
  ($1 < b < n$) joint non-vacuity instantiation on `RealizableRidgeBall 2 0 1` with explicit
  distinct adjacent datasets.

## Source correspondence

`main.tex` (`arXiv:2403.02051v1`):
* Lemma 18 (lines 1534–1545): `lem_erg_sgd`.
* Lemma 20 (lines 1604–1623): `lem_tv_sgd`.
* Theorem 12, Eq. (20) (lines 599–613): `sgdDPDelta`, `thm_dp_sgd`,
  `sgdDPDelta_dimension_scaling`.

## Formalization notes

* In Lemma 20 (`main.tex` line 1608), the statement writes $b \ge 1$ and omits $b \le n$, which is
  required for uniform subsampling without replacement of size-$b$ minibatches from $n$ data
  points. Furthermore, line 1622 writes "replace $\nabla F$ with $\nabla F_1$" without noting that
  for a fixed batch $\Omega_1$, the minibatch sensitivity is $C_\gamma / b$ when the differing
  index $i_0 \in \Omega_1$ and $0$ when $i_0 \notin \Omega_1$; averaging over the
  $\binom{n - 1}{b - 1} / \binom{n}{b} = b / n$ fraction of batches containing $i_0$ yields
  $(b / n) \cdot (C_\gamma / b) = C_\gamma / n$.
* In Lemma 18 (`main.tex` line 1554), the proof prints exponent $1 / 2$ instead of $p / 2$ inside
  $V_p$, and the statement relies on the standing range $\alpha \in (1, 2]$ (with $p < \alpha$
  needed for $p$-th moments of $\alpha$-stable noise).
* In Theorem 12 (`main.tex` lines 599–609), the statement specifies $k \ge 1$ (whereas the bound
  also holds trivially at $k = 0$), relies on the standing conditions $\alpha \in (1, 2)$ and
  $1 \le b \le n$, and implicitly uses $V_{1 + p}$-integrability of $p_0$.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2403_02051

/-! ### 1. Minibatch SGD Kernel Bridge and Appendix C Lemmas (Lemma 18, Lemma 20) -/

section MinibatchBridge

/-- Rewrites `sgdKernel` for $1 \le b \le n$ as the uniform `finsetAvgKernel` mixture over all
size-$b$ minibatches $\Omega \subseteq \{0, \dots, n - 1\}$. -/
theorem sgdKernel_eq_finsetAvgKernel {X : Type*} {n d b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    (f : EuclideanSpace ℝ (Fin d) → X → ℝ) (hf : ∀ x : X, Differentiable ℝ (fun θ ↦ f θ x))
    (X_n : Fin n → X) (η σ α : ℝ) :
    sgdKernel f hf X_n b η σ α =
      finsetAvgKernel (Finset.powersetCard b (Finset.univ : Finset (Fin n))) fun Ω ↦
        stepKernel (minibatchDrift f X_n Ω η)
          (measurable_minibatchDrift f hf X_n Ω η) (scaledNoiseLaw d α σ) := by
  rw [sgdKernel_def, ite_eq_left ⟨hb1, hbn⟩]

/-- Small-$p$ Lyapunov integrability under the noisy minibatch SGD transition kernel `sgdKernel`
for $1 \le d$, $1 \le b \le n$, $0 < \alpha \le 2$, $0 \le p \le 1$, and $p < \alpha$. -/
theorem integrable_lyapunovV_sgdKernel_small_p {X : Type*} {n d b : ℕ} (hd : 1 ≤ d)
    (hb1 : 1 ≤ b) (hbn : b ≤ n) (f : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (hf : ∀ x : X, Differentiable ℝ (fun θ ↦ f θ x)) (X_n : Fin n → X)
    (θstar : EuclideanSpace ℝ (Fin d)) {η σ α p : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpα : p < α) (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (lyapunovV θstar p) (sgdKernel f hf X_n b η σ α θ) := by
  rw [sgdKernel_eq_finsetAvgKernel hb1 hbn]
  have hs : (Finset.powersetCard b (Finset.univ : Finset (Fin n))).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hbn)
  exact (integrable_finsetAvgKernel_iff _ hs _).mpr fun Ω _ ↦
    integrable_lyapunovV_stepKernel_small_p hd _ _ θstar hα0 hα2 hp0 hp1 hpα θ

/-- Uniform $V_p$-ergodicity for noisy minibatch SGD (Lemma 18): under
`IsPseudoLipschitzGrad`, `IsDissipativeLoss`, `HasUniversalStablePoint`, $1 \le d$,
$1 \le b \le n$, $0 < \alpha \le 2$, $\sigma > 0$, $0 < p \le 1$ with $p < \alpha$, and
$0 < \eta < \min(m / K_1^2, 1 / m)$, `sgdKernel` admits a unique invariant probability measure
and converges geometrically at rate `gdErgodicRate` with prefactor `gdErgodicConst`. -/
theorem lem_erg_sgd {X : Type*} [PseudoMetricSpace X] {n d b : ℕ} (hd : 1 ≤ d) (hb1 : 1 ≤ b)
    (hbn : b ≤ n) {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {K₁ K₂ B m K η σ α p : ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} (hf1 : IsPseudoLipschitzGrad f K₁ K₂)
    (hf2 : IsDissipativeLoss f B m K) (hstar : HasUniversalStablePoint f θstar) (hα0 : 0 < α)
    (hα2 : α ≤ 2) (hσ : 0 < σ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hpα : p < α) (hη0 : 0 < η)
    (hη : η < min (m / K₁ ^ 2) (1 / m)) (X_n : Fin n → X) :
    ∃! π : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure π ∧ (sgdKernel f hf1.differentiable X_n b η σ α).Invariant π ∧
      IsVUniformlyErgodic (sgdKernel f hf1.differentiable X_n b η σ α) π (lyapunovV θstar p)
        (gdErgodicConst d α p m K η σ) (gdErgodicRate d α p m K η σ) := by
  rw [sgdKernel_eq_finsetAvgKernel hb1 hbn]
  exact minibatchMixture_ergodic hd hb1 hbn hf1 hf2 hstar hα0 hα2 hσ hp0 hp1 hpα hη0 hη X_n

/-- One-step $V_p$-norm sensitivity bound for noisy minibatch SGD (Lemma 20):
under `IsPseudoLipschitzGrad`, `IsDissipativeLoss`, `HasUniversalStablePoint`, diameter bound $D$,
$1 \le d$, $1 \le b \le n$, $\alpha \in (1, 2)$, $0 < p < \min(1 / 2, \alpha - 1)$, $\eta > 0$,
and $\sigma > 0$, adjacent datasets satisfy
`weightedTVDist (lyapunovV θstar p) (P θ) (Phat θ) / lyapunovV θstar (1 + p) θ ≤ C_γ / n`. -/
theorem lem_tv_sgd {X : Type*} [PseudoMetricSpace X] {n d b : ℕ} (hd : 1 ≤ d) (hb1 : 1 ≤ b)
    (hbn : b ≤ n) {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {K₁ K₂ B m K D η σ α p : ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} (hf1 : IsPseudoLipschitzGrad f K₁ K₂)
    (hf2 : IsDissipativeLoss f B m K) (hstar : HasUniversalStablePoint f θstar) (hD0 : 0 ≤ D)
    (hD : ∀ x x' : X, dist x x' ≤ D) (hα1 : 1 < α) (hα2 : α < 2) (hp0 : 0 < p)
    (hp_lt : p < min (1 / 2) (α - 1)) (hη : 0 < η) (hσ : 0 < σ) {X_n Xhat_n : Fin n → X}
    (hadj : AdjacentDatasets X_n Xhat_n) (θ : EuclideanSpace ℝ (Fin d)) :
    weightedTVDist (lyapunovV θstar p)
        (sgdKernel f hf1.differentiable X_n b η σ α θ)
        (sgdKernel f hf1.differentiable Xhat_n b η σ α θ) /
      lyapunovV θstar (1 + p) θ ≤ gdGammaConst d α p K₁ K₂ m K D η σ θstar / n := by
  rw [sgdKernel_eq_finsetAvgKernel hb1 hbn, sgdKernel_eq_finsetAvgKernel hb1 hbn]
  exact minibatchMixture_weightedTVDist_div_le hd hb1 hbn hf1 hf2 hstar hD0 hD hα1 hα2 hp0 hp_lt
    hη hσ hadj θ

end MinibatchBridge

/-! ### 2. Differential Privacy Guarantee for Noisy Minibatch SGD (Theorem 12) -/

section SGDPrivacy

/-- Explicit $(0, \delta)$-differential privacy bound for noisy minibatch SGD matching
Eq. (20), independent of the minibatch size $b$. -/
def sgdDPDelta (d n : ℕ) (α p K₁ K₂ m K D η σ : ℝ) (θstar : EuclideanSpace ℝ (Fin d))
    (k : ℕ) : ℝ :=
  (1 / (n : ℝ)) *
    (gdErgodicConst d α p m K η σ * (1 - gdErgodicRate d α p m K η σ ^ k) *
      gdGammaConst d α p K₁ K₂ m K D η σ θstar *
      gdLargePDriftConst d α σ η m K (1 + p) /
      (2 * (1 - gdErgodicRate d α p m K η σ) * (1 - gdLargePBeta m (1 + p) η)))

/-- Definitional unfolding for `sgdDPDelta`. -/
theorem sgdDPDelta_def (d n : ℕ) (α p K₁ K₂ m K D η σ : ℝ) (θstar : EuclideanSpace ℝ (Fin d))
    (k : ℕ) :
    sgdDPDelta d n α p K₁ K₂ m K D η σ θstar k =
      (1 / (n : ℝ)) *
        (gdErgodicConst d α p m K η σ * (1 - gdErgodicRate d α p m K η σ ^ k) *
          gdGammaConst d α p K₁ K₂ m K D η σ θstar *
          gdLargePDriftConst d α σ η m K (1 + p) /
          (2 * (1 - gdErgodicRate d α p m K η σ) * (1 - gdLargePBeta m (1 + p) η))) := by rfl

private lemma sgdDPDelta_factor_bounds {d : ℕ} (hd : 1 ≤ d) {α p K₁ K₂ m K D η σ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hp0 : 0 < p) (hp : p < min (1 / 2) (α - 1))
    (hm : 0 < m) (hK₁ : 0 < K₁) (hmK : m ≤ K₁) (hK₂ : 0 ≤ K₂) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hη0 : 0 < η) (hη : η < min (m / K₁ ^ 2) (1 / m)) (hσ : 0 < σ)
    (θstar : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    0 < gdErgodicConst d α p m K η σ ∧
      0 ≤ 1 - gdErgodicRate d α p m K η σ ^ k ∧
      0 ≤ gdGammaConst d α p K₁ K₂ m K D η σ θstar ∧
      0 < 1 - gdErgodicRate d α p m K η σ ∧
      0 < 1 - gdLargePBeta m (1 + p) η := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  obtain ⟨hp_half, hp_α1⟩ := lt_min_iff.mp hp
  have hρ := gdErgodicRate_mem_Ioo hd hm hK₁ hmK hK hα0 hα2.le hp0 (by linarith) (by linarith)
    hη0 hη hσ
  exact ⟨gdErgodicConst_pos hd hm hK hα0 hα2.le hp0 (by linarith) hη0 hσ,
    sub_nonneg.mpr (pow_le_one₀ hρ.1.le hρ.2.le),
    gdGammaConst_nonneg (p := p) (K₁ := K₁) θstar hα0 (by linarith) hm.le hmK hK₂ hK hD
      hη0.le hσ (by linarith),
    sub_pos.mpr hρ.2, sub_pos.mpr (gdLargePBeta_lt_one hm (by linarith) hη0)⟩

/-- Nonnegativity of `sgdDPDelta` under the standing positivity and step-size hypotheses. -/
theorem sgdDPDelta_nonneg {d n : ℕ} (hd : 1 ≤ d) {α p K₁ K₂ m K D η σ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hp0 : 0 < p) (hp : p < min (1 / 2) (α - 1))
    (hm : 0 < m) (hK₁ : 0 < K₁) (hmK : m ≤ K₁) (hK₂ : 0 ≤ K₂) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hη0 : 0 < η) (hη : η < min (m / K₁ ^ 2) (1 / m)) (hσ : 0 < σ)
    (θstar : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    0 ≤ sgdDPDelta d n α p K₁ K₂ m K D η σ θstar k := by
  obtain ⟨hc, h1ρk, hγ, h1ρ, h1β⟩ := sgdDPDelta_factor_bounds hd hα1 hα2 hp0 hp hm hK₁ hmK
    hK₂ hK hD hη0 hη hσ θstar k
  have hH := gdLargePDriftConst_nonneg (p := 1 + p) hd hα1 hα2 (by linarith)
    (by linarith [(lt_min_iff.mp hp).2]) hm hK hη0 hσ
  rw [sgdDPDelta_def]
  positivity

private lemma lyapunovV_le_add_one {d : ℕ} (θstar : EuclideanSpace ℝ (Fin d)) {p : ℝ}
    (θ : EuclideanSpace ℝ (Fin d)) :
    lyapunovV θstar p θ ≤ lyapunovV θstar (1 + p) θ := by
  rw [lyapunovV_def, lyapunovV_def]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖θ - θstar‖]) (by linarith)

/-- Privacy guarantee for heavy-tailed noisy minibatch SGD (Theorem 12):
under `IsPseudoLipschitzGrad`, `IsDissipativeLoss`, `HasUniversalStablePoint`, diameter bound
$D$, $1 \le d$, $1 \le b \le n$, $\alpha \in (1, 2)$, $0 < p < \min(1 / 2, \alpha - 1)$,
$0 < \eta < \min(m / (2 K_1^2), 1 / m, 1)$, $\sigma > 0$, and initial $V_{1 + p}$-moment bound
$\int V_{1 + p} \, dp_0 \le H_{1 + p} / (1 - \beta_{1 + p})$, the $k$-step marginal
`iterLaw (sgdKernel f hf X_n b η σ α) p₀ k` has pairwise TV distance at most `sgdDPDelta` on
adjacent datasets and satisfies `(0, sgdDPDelta ...)`-differential privacy for every
$k \in \mathbb{N}$ with a bound independent of the batch size $b$. -/
theorem thm_dp_sgd {X : Type*} [PseudoMetricSpace X] {n d b : ℕ} (hd : 1 ≤ d) (hb1 : 1 ≤ b)
    (hbn : b ≤ n) {α p K₁ K₂ B m K D η σ : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hp0 : 0 < p)
    (hp : p < min (1 / 2) (α - 1)) (hη0 : 0 < η)
    (hη : η < min (m / (2 * K₁ ^ 2)) (min (1 / m) 1)) (hσ : 0 < σ) (hD0 : 0 ≤ D)
    (hD : ∀ x x' : X, dist x x' ≤ D) {f : EuclideanSpace ℝ (Fin d) → X → ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} (hf1 : IsPseudoLipschitzGrad f K₁ K₂)
    (hf2 : IsDissipativeLoss f B m K) (hstar : HasUniversalStablePoint f θstar)
    {p₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure p₀]
    (hp₀_int : Integrable (lyapunovV θstar (1 + p)) p₀)
    (hp₀_le : ∫ θ, lyapunovV θstar (1 + p) θ ∂p₀ ≤
      gdLargePDriftConst d α σ η m K (1 + p) / (1 - gdLargePBeta m (1 + p) η))
    (k : ℕ) :
    (∀ {X_n Xhat_n : Fin n → X}, AdjacentDatasets X_n Xhat_n →
      paperTV (iterLaw (sgdKernel f hf1.differentiable X_n b η σ α) p₀ k)
        (iterLaw (sgdKernel f hf1.differentiable Xhat_n b η σ α) p₀ k) ≤
        sgdDPDelta d n α p K₁ K₂ m K D η σ θstar k) ∧
      InformationTheory.IsDifferentiallyPrivate
        (fun X_n : Fin n → X ↦ iterLaw (sgdKernel f hf1.differentiable X_n b η σ α) p₀ k)
        0 (sgdDPDelta d n α p K₁ K₂ m K D η σ θstar k) := by
  have hn : 1 ≤ n := hb1.trans hbn
  have hα0 : 0 < α := zero_lt_one.trans hα1
  obtain ⟨hp_half, hp_α1⟩ := lt_min_iff.mp hp
  have hp1 : p ≤ 1 := by linarith
  have hpα : p < α := by linarith
  have h1p_ge1 : 1 ≤ 1 + p := by linarith
  have h1p_lt2 : 1 + p < 2 := by linarith
  have h1p_ltα : 1 + p < α := by linarith
  have hη_k1_half : η < m / (2 * K₁ ^ 2) := (lt_min_iff.mp hη).1
  have hη_m : η < 1 / m := (lt_min_iff.mp (lt_min_iff.mp hη).2).1
  have hη_k1 : η < m / K₁ ^ 2 := hη_k1_half.trans_le
    (div_le_div_of_nonneg_left hf2.m_pos.le (sq_pos_of_pos hf1.k1_pos)
      (by nlinarith [sq_pos_of_pos hf1.k1_pos]))
  have hη_small : η < min (m / K₁ ^ 2) (1 / m) := lt_min hη_k1 hη_m
  have hTV : ∀ {X_n Xhat_n : Fin n → X}, AdjacentDatasets X_n Xhat_n →
      paperTV (iterLaw (sgdKernel f hf1.differentiable X_n b η σ α) p₀ k)
        (iterLaw (sgdKernel f hf1.differentiable Xhat_n b η σ α) p₀ k) ≤
        sgdDPDelta d n α p K₁ K₂ m K D η σ θstar k := by
    intro X_n Xhat_n hadj
    have : Nonempty X := ⟨X_n ⟨0, hn⟩⟩
    have hmK : m ≤ K₁ := pseudoLipschitz_m_le_K1 hd hf1 hf2
    let P := sgdKernel f hf1.differentiable X_n b η σ α
    let Phat := sgdKernel f hf1.differentiable Xhat_n b η σ α
    obtain ⟨π, ⟨_, _, hErg⟩, _⟩ := lem_erg_sgd hd hb1 hbn hf1 hf2 hstar hα0 hα2.le hσ hp0 hp1
      hpα hη0 hη_small X_n
    have hβ0 := gdLargePBeta_pos hf2.m_pos h1p_ge1 h1p_lt2 hη0 hη_m
    have hβ1 := gdLargePBeta_lt_one hf2.m_pos h1p_ge1 hη0
    have hH := gdLargePDriftConst_pos hd hα1 hα2 h1p_ge1 h1p_ltα hf2.m_pos hf2.k_nonneg hη0 hσ
    have hDrift : ∀ θ, Integrable (lyapunovV θstar (1 + p)) (Phat θ) ∧
        ∫ y, lyapunovV θstar (1 + p) y ∂(Phat θ) ≤
          gdLargePBeta m (1 + p) η * lyapunovV θstar (1 + p) θ +
            gdLargePDriftConst d α σ η m K (1 + p) := fun θ ↦
      (lem_lyapunov_sgd hd hb1 hbn hα1 hα2 h1p_ge1 h1p_ltα hσ hη0 hη_small hf1 hf2 hstar X_n
        Xhat_n θ).2
    have hVp₀ : Integrable (lyapunovV θstar p) p₀ := by
      refine hp₀_int.mono' (measurable_lyapunovV θstar p).aestronglyMeasurable
        (ae_of_all _ fun θ ↦ ?_)
      rw [Real.norm_of_nonneg (lyapunovV_nonneg θstar p θ)]
      exact lyapunovV_le_add_one θstar θ
    have hVP : ∀ θ, Integrable (lyapunovV θstar p) (P θ) :=
      integrable_lyapunovV_sgdKernel_small_p hd hb1 hbn f hf1.differentiable X_n θstar
        hα0 hα2.le hp0.le hp1 hpα
    have hVPhat : ∀ θ, Integrable (lyapunovV θstar p) (Phat θ) :=
      integrable_lyapunovV_sgdKernel_small_p hd hb1 hbn f hf1.differentiable Xhat_n θstar
        hα0 hα2.le hp0.le hp1 hpα
    have hCγ_nn := gdGammaConst_nonneg (p := p) (K₁ := K₁) θstar hα0 (by linarith) hf2.m_pos.le hmK
      hf1.k2_pos.le hf2.k_nonneg hD0 hη0.le hσ (by linarith)
    have hγ0 : 0 ≤ gdGammaConst d α p K₁ K₂ m K D η σ θstar / n :=
      div_nonneg hCγ_nn (Nat.cast_nonneg n)
    have hGamma : ∀ θ, weightedTVDist (lyapunovV θstar p) (P θ) (Phat θ) ≤
        (gdGammaConst d α p K₁ K₂ m K D η σ θstar / n) * lyapunovV θstar (1 + p) θ := fun θ ↦
      (div_le_iff₀ (lyapunovV_pos θstar (1 + p) θ)).mp
        (lem_tv_sgd hd hb1 hbn hf1 hf2 hstar hD0 hD hα1 hα2 hp0 hp hη0 hσ hadj θ)
    obtain ⟨hVk, hVhatk, _, hpert⟩ := lem_perturb_new_with_integrability hErg
      (measurable_lyapunovV θstar (1 + p)) (one_le_lyapunovV θstar (by linarith))
      hβ0 hβ1 hH hDrift hVp₀ hVp₀ hp₀_int hVP hVPhat hγ0 hGamma k
    rw [weightedTVDist_self, mul_zero, zero_add, max_eq_right hp₀_le] at hpert
    refine (paperTV_le_half_weightedTVDist (one_le_lyapunovV θstar hp0.le) hVk hVhatk).trans ?_
    refine (mul_le_mul_of_nonneg_left hpert (by positivity)).trans_eq ?_
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1ρ : 0 < 1 - gdErgodicRate d α p m K η σ := sub_pos.mpr
      (gdErgodicRate_mem_Ioo hd hf2.m_pos hf1.k1_pos hmK hf2.k_nonneg hα0 hα2.le hp0 hp1
        hpα hη0 hη_small hσ).2
    rw [sgdDPDelta_def]
    field_simp [hn0, (sub_pos.mpr hβ1).ne', h1ρ.ne']
  refine ⟨hTV, ?_⟩
  by_cases hX : Nonempty X
  · have hmK := pseudoLipschitz_m_le_K1 hd hf1 hf2
    exact (prop_tv_dp _ (sgdDPDelta_nonneg hd hα1 hα2 hp0 hp hf2.m_pos hf1.k1_pos hmK
      hf1.k2_pos.le hf2.k_nonneg hD0 hη0 hη_small hσ θstar k)).mp fun S S' hAdj ↦ hTV hAdj
  · rw [isDifferentiallyPrivate_iff]
    exact fun S ↦ False.elim (hX ⟨S ⟨0, hn⟩⟩)

/-- Dimension-scaling upper bound for `sgdDPDelta` obtained by substituting the
$O(d^{(\alpha + 1) / 2})$ estimate `gdLargePDriftConst_dimension_scaling` on $H_{1 + p}$. -/
theorem sgdDPDelta_dimension_scaling {d n : ℕ} (hd : 1 ≤ d) {α p K₁ K₂ m K D η σ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hp0 : 0 < p) (hp : p < min (1 / 2) (α - 1))
    (hm : 0 < m) (hK₁ : 0 < K₁) (hmK : m ≤ K₁) (hK₂ : 0 ≤ K₂) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hη0 : 0 < η) (hη : η < min (m / K₁ ^ 2) (1 / m)) (hσ : 0 < σ)
    (θstar : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    sgdDPDelta d n α p K₁ K₂ m K D η σ θstar k ≤
      (1 / (n : ℝ)) *
        (gdErgodicConst d α p m K η σ * (1 - gdErgodicRate d α p m K η σ ^ k) *
          gdGammaConst d α p K₁ K₂ m K D η σ θstar *
          (gdLargePDimScaleConst α σ η m K p * (d : ℝ) ^ ((α + 1) / 2)) /
          (2 * (1 - gdErgodicRate d α p m K η σ) * (1 - gdLargePBeta m (1 + p) η))) := by
  obtain ⟨hc, h1ρk, hγ, h1ρ, h1β⟩ := sgdDPDelta_factor_bounds hd hα1 hα2 hp0 hp hm hK₁ hmK
    hK₂ hK hD hη0 hη hσ θstar k
  have hdim := (gdLargePDriftConst_dimension_scaling hα1 hα2 hp0 hp hm hK hη0 hσ).2 hd
  rw [sgdDPDelta_def]
  gcongr

end SGDPrivacy

/-! ### 3. Concrete `d = 2, n = 4, b = 2` Non-Vacuity Theorem -/

section SGDNonVacuity

/-- Concrete non-vacuity instantiation of `thm_dp_sgd` on `RealizableRidgeBall 2 0 1` in dimension
$d = 2$ with sample size $n = 4$, proper minibatch size $b = 2$ ($1 < 2 < 4$), ridge loss
`ridgeLoss 1`, $\alpha = 3 / 2$, $p = 1 / 4$, $\eta = 1 / 16$, $\sigma = 1$, and initial
distribution `Measure.dirac 0`: exhibits two distinct adjacent datasets of size $4$ and proves the
$(0, \delta)$-DP and TV bounds for every $k \in \mathbb{N}$. -/
theorem thm_dp_sgd_d2_b2_nonvacuity :
    let X := RealizableRidgeBall 2 0 1
    let f : EuclideanSpace ℝ (Fin 2) → X → ℝ := fun θ x ↦ ridgeLoss 1 θ x.1
    let hf : ∀ x : X, Differentiable ℝ (fun θ ↦ f θ x) :=
      fun x ↦ differentiable_ridgeLoss 1 x.1
    let δ : ℕ → ℝ := sgdDPDelta 2 4 (3 / 2) (1 / 4) 2 2 1 0 2 (1 / 16) 1 0
    (∃ X_n Xhat_n : Fin 4 → X, X_n ≠ Xhat_n ∧ AdjacentDatasets X_n Xhat_n) ∧
      ∀ k : ℕ,
        0 ≤ δ k ∧
          (∀ {X_n Xhat_n : Fin 4 → X}, AdjacentDatasets X_n Xhat_n →
            paperTV (iterLaw (sgdKernel f hf X_n 2 (1 / 16) 1 (3 / 2)) (Measure.dirac 0) k)
              (iterLaw (sgdKernel f hf Xhat_n 2 (1 / 16) 1 (3 / 2)) (Measure.dirac 0) k) ≤
              δ k) ∧
          InformationTheory.IsDifferentiallyPrivate
            (fun X_n : Fin 4 → X ↦
              iterLaw (sgdKernel f hf X_n 2 (1 / 16) 1 (3 / 2)) (Measure.dirac 0) k)
            0 (δ k) := by
  intro X f hf δ
  obtain ⟨hNontriv, hD, hf1, hf2, hstar⟩ :=
    realizableRidge_d2_nonvacuity (lam := 1) (R := 1) (K := 0) one_pos one_pos le_rfl
  rw [show (1 : ℝ) ^ 2 + 1 = 2 by norm_num] at hf1
  rw [show (2 : ℝ) * 1 = 2 by norm_num] at hf1 hD
  rw [show (1 : ℝ) ^ 2 = 1 by norm_num] at hf2
  obtain ⟨x₀, x₁, hx_ne⟩ := hNontriv.exists_pair_ne
  let X₀ : Fin 4 → X := fun _ ↦ x₀
  let X₁ : Fin 4 → X := Function.update X₀ 0 x₁
  have hne : X₀ ≠ X₁ := fun h ↦ hx_ne (by simpa [X₀, X₁] using congr_fun h 0)
  have hadj : AdjacentDatasets X₀ X₁ := adjacentDatasets_update X₀ 0 x₁
  have hp₀_int : Integrable (lyapunovV (0 : EuclideanSpace ℝ (Fin 2)) (1 + 1 / 4))
      (Measure.dirac 0) :=
    integrable_dirac' (measurable_lyapunovV 0 (1 + 1 / 4)).stronglyMeasurable (by simp)
  have h1β : 0 < 1 - gdLargePBeta 1 (1 + 1 / 4) (1 / 16) := by
    rw [gdLargePBeta_def]
    norm_num
  have hC1_pos : 0 < gdLargePC1 2 (3 / 2) 1 (1 / 16) 1 0 (1 + 1 / 4) :=
    gdLargePC1_pos (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      one_pos le_rfl (by norm_num) one_pos
  have hH_ge : (1 / 16 : ℝ) * ((1 + 1 / 4) * (1 / 2)) ≤
      gdLargePDriftConst 2 (3 / 2) 1 (1 / 16) 1 0 (1 + 1 / 4) := by
    rw [gdLargePDriftConst_def]
    have h0 := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 0) ((1 + 1 / 4) / 2)
    linarith
  have hdiv_ge : 2 ≤ gdLargePDriftConst 2 (3 / 2) 1 (1 / 16) 1 0 (1 + 1 / 4) /
      (1 - gdLargePBeta 1 (1 + 1 / 4) (1 / 16)) :=
    (le_div_iff₀ h1β).mpr (by rw [gdLargePBeta_def] at *; linarith)
  have hp₀_le : ∫ θ, lyapunovV (0 : EuclideanSpace ℝ (Fin 2)) (1 + 1 / 4) θ ∂(Measure.dirac 0) ≤
      gdLargePDriftConst 2 (3 / 2) 1 (1 / 16) 1 0 (1 + 1 / 4) /
        (1 - gdLargePBeta 1 (1 + 1 / 4) (1 / 16)) := by
    rw [integral_dirac' _ 0 (measurable_lyapunovV 0 _).stronglyMeasurable]
    simp only [lyapunovV_def, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, Real.one_rpow]
    linarith
  refine ⟨⟨X₀, X₁, hne, hadj⟩, fun k ↦ ?_⟩
  obtain ⟨hTV, hDP⟩ := thm_dp_sgd (d := 2) (n := 4) (b := 2) (α := 3 / 2) (p := 1 / 4)
    (K₁ := 2) (K₂ := 2) (B := 1) (m := 1) (K := 0) (D := 2) (η := 1 / 16) (σ := 1)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) one_pos (by norm_num) hD hf1 hf2 hstar hp₀_int hp₀_le k
  have hδ : 0 ≤ δ k := sgdDPDelta_nonneg (d := 2) (n := 4) (α := 3 / 2) (p := 1 / 4)
    (K₁ := 2) (K₂ := 2) (m := 1) (K := 0) (D := 2) (η := 1 / 16) (σ := 1)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num)
    (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) one_pos 0 k
  exact ⟨hδ, hTV, hDP⟩

end SGDNonVacuity

end Papers.arxiv_2403_02051

end
