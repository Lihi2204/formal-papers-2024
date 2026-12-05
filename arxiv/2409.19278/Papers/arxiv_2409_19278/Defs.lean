module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chikara Nakayama, Tsuyoshi Yoneda,
   "Explicit construction of recurrent neural networks effectively approximating discrete
   dynamical systems", arXiv:2409.19278 (v1), https://arxiv.org/abs/2409.19278. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Delay-Coordinate Dynamical Systems, Lyapunov Exponents, and Recurrent Neural Networks

Core definitions and elementary API for discrete-time dynamical systems in delay coordinates,
their maximum Lyapunov exponents, recursive bounded time series, and conventional recurrent neural
networks (RNNs).

## Main declarations

- `Papers.arxiv_2409_19278.DelayCube`: the closed unit hypercube $[-1, 1]^L$ in
  $\mathbb{R}^L$ (`EuclideanSpace ℝ (Fin L)`).
- `Papers.arxiv_2409_19278.IsDelayCoordMap`: delay-coordinate structure of a self-map
  $\Phi : [-1, 1]^L \to [-1, 1]^L$.
- `Papers.arxiv_2409_19278.delayVec`: delay-coordinate state vector
  $Y_t = (y(t), y(t-1), \dots, y(t-L+1))^T \in \mathbb{R}^L$.
- `Papers.arxiv_2409_19278.GeneratesTimeSeries`: generation of $y : \mathbb{Z} \to [-1, 1]$ by
  $Y_{t+1} = \Phi(Y_t)$.
- `Papers.arxiv_2409_19278.HasMaxLyapunovExp`: finite maximum Lyapunov exponent
  $\lambda \in \mathbb{R}$ defined via $e^\lambda = \sup_{W \ne W'} \|\Phi(W) - \Phi(W')\| /
  \|W - W'\| < \infty$.
- `Papers.arxiv_2409_19278.IsRecursiveTimeSeries`: backward recurrence of $Y_t$ to $Y_0$ as
  $t \to -\infty$.
- `Papers.arxiv_2409_19278.RnnParams`, `Papers.arxiv_2409_19278.RnnParams.IsValid`,
  `Papers.arxiv_2409_19278.RnnParams.state`, `Papers.arxiv_2409_19278.RnnParams.output`:
  parameters and recurrence equations of a conventional discrete-time RNN.
- `Papers.arxiv_2409_19278.ValidGrid`: non-degenerate $K$-point grid on $(-1, 1)$ with
  covering-radius bound $\delta$ and midpoint avoidance on $\{-L + 1, \dots, 0\}$.

## Source correspondence

- `main.tex` Section 1, eq. (1) (lines 73–78):
  `DelayCube`, `IsDelayCoordMap`.
- `main.tex` Section 1 (lines 84–92):
  `delayVec`, `GeneratesTimeSeries`.
- `main.tex` Section 1 (lines 94–97):
  `HasMaxLyapunovExp`.
- `main.tex` Section 1 (lines 99–105):
  `IsRecursiveTimeSeries`.
- `main.tex` Section 1, eq. (2) (lines 106–121):
  `RnnParams`, `RnnParams.IsValid`, `RnnParams.state`, `RnnParams.output`.
- `main.tex` Section 2 (lines 169–199, eq. (4)): `ValidGrid`.
-/

public section

open Filter Set

namespace Papers.arxiv_2409_19278

/-- The closed hypercube $[-1, 1]^L$ in Euclidean $L$-space `EuclideanSpace ℝ (Fin L)`. -/
@[expose] def DelayCube (L : ℕ) : Set (EuclideanSpace ℝ (Fin L)) :=
  {w | ∀ i : Fin L, w i ∈ Icc (-1 : ℝ) 1}

/-- Definitional formula for `DelayCube`. -/
lemma delayCube_def (L : ℕ) :
    DelayCube L = {w : EuclideanSpace ℝ (Fin L) | ∀ i : Fin L, w i ∈ Icc (-1 : ℝ) 1} :=
  rfl

/-- Membership in `DelayCube L` holds iff every coordinate lies in $[-1, 1]$. -/
@[simp]
lemma mem_delayCube_iff {L : ℕ} {w : EuclideanSpace ℝ (Fin L)} :
    w ∈ DelayCube L ↔ ∀ i : Fin L, w i ∈ Icc (-1 : ℝ) 1 :=
  Iff.rfl

/-- A map $\Phi : \mathbb{R}^L \to \mathbb{R}^L$ is a discrete dynamical system in delay
coordinates on $[-1, 1]^L$ if $\Phi([-1, 1]^L) \subseteq [-1, 1]^L$ and for every
$w = (w_1, \dots, w_L)^T \in [-1, 1]^L$ with $\Phi(w) = (x_1, \dots, x_L)^T$, one has
$w_1 = x_2, \dots, w_{L-1} = x_L$. -/
def IsDelayCoordMap (L : ℕ) (Φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L)) : Prop :=
  (∀ w ∈ DelayCube L, Φ w ∈ DelayCube L) ∧
    ∀ w ∈ DelayCube L, ∀ i : Fin (L - 1),
      w ⟨i.1, by omega⟩ = (Φ w) ⟨i.1 + 1, by omega⟩

/-- Definitional formula for `IsDelayCoordMap`. -/
lemma isDelayCoordMap_def (L : ℕ)
    (Φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L)) :
    IsDelayCoordMap L Φ ↔
      (∀ w ∈ DelayCube L, Φ w ∈ DelayCube L) ∧
        ∀ w ∈ DelayCube L, ∀ i : Fin (L - 1),
          w ⟨i.1, by omega⟩ = (Φ w) ⟨i.1 + 1, by omega⟩ :=
  Iff.rfl

/-- Invariance of `DelayCube L` under a delay-coordinate map. -/
lemma IsDelayCoordMap.mapsTo {L : ℕ}
    {Φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L)}
    (hΦ : IsDelayCoordMap L Φ) {w : EuclideanSpace ℝ (Fin L)} (hw : w ∈ DelayCube L) :
    Φ w ∈ DelayCube L :=
  hΦ.1 w hw

/-- Coordinate shift identity $w_i = (\Phi(w))_{i+1}$ for a delay-coordinate map. -/
lemma IsDelayCoordMap.shift_eq {L : ℕ}
    {Φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L)}
    (hΦ : IsDelayCoordMap L Φ) {w : EuclideanSpace ℝ (Fin L)} (hw : w ∈ DelayCube L)
    (i : Fin (L - 1)) :
    w ⟨i.1, by omega⟩ = (Φ w) ⟨i.1 + 1, by omega⟩ :=
  hΦ.2 w hw i

/-- The $L$-dimensional delay-coordinate vector $Y_t = (y(t), y(t-1), \dots, y(t-L+1))^T$
associated to a scalar time series $y : \mathbb{Z} \to \mathbb{R}$ at time $t \in \mathbb{Z}$. -/
@[expose] noncomputable def delayVec (L : ℕ) (y : ℤ → ℝ) (t : ℤ) : EuclideanSpace ℝ (Fin L) :=
  WithLp.toLp 2 (fun i : Fin L ↦ y (t - i.1))

/-- Definitional formula for `delayVec`. -/
lemma delayVec_def (L : ℕ) (y : ℤ → ℝ) (t : ℤ) :
    delayVec L y t = WithLp.toLp 2 (fun i : Fin L ↦ y (t - i.1)) :=
  rfl

/-- Evaluation of the $i$-th coordinate of `delayVec L y t`. -/
@[simp]
lemma delayVec_apply {L : ℕ} (y : ℤ → ℝ) (t : ℤ) (i : Fin L) :
    delayVec L y t i = y (t - i.1) :=
  rfl

/-- The leading coordinate ($i = 0$) of `delayVec L y t` is $y(t)$. -/
lemma delayVec_zero {L : ℕ} (hL : 1 ≤ L) (y : ℤ → ℝ) (t : ℤ) :
    delayVec L y t ⟨0, hL⟩ = y t := by
  simp [delayVec_apply]

/-- If $y : \mathbb{Z} \to [-1, 1]$, then `delayVec L y t` belongs to `DelayCube L`. -/
lemma delayVec_mem_delayCube {L : ℕ} {y : ℤ → ℝ} (hy : ∀ s : ℤ, y s ∈ Icc (-1 : ℝ) 1)
    (t : ℤ) :
    delayVec L y t ∈ DelayCube L :=
  fun i ↦ hy (t - i.1)

/-- For $1 \le L$, the scalar difference $|y_1(t) - y_2(t)|$ is bounded by the Euclidean norm
$\|Y_{1,t} - Y_{2,t}\|_2$. -/
lemma abs_sub_le_norm_delayVec_sub {L : ℕ} (hL : 1 ≤ L) (y₁ y₂ : ℤ → ℝ) (t : ℤ) :
    |y₁ t - y₂ t| ≤ ‖delayVec L y₁ t - delayVec L y₂ t‖ := by
  have h0 : |y₁ t - y₂ t| = ‖(delayVec L y₁ t - delayVec L y₂ t) ⟨0, hL⟩‖ := by
    simp [Real.norm_eq_abs]
  rw [h0]
  exact PiLp.norm_apply_le (delayVec L y₁ t - delayVec L y₂ t) ⟨0, hL⟩

/-- If every coordinate difference $|y_1(t - i) - y_2(t - i)|$ is at most $\delta \ge 0$, then
$\|Y_{1,t} - Y_{2,t}\|_2 \le \sqrt{L}\,\delta$. -/
lemma norm_delayVec_sub_le_of_coord_le {L : ℕ} {y₁ y₂ : ℤ → ℝ} {t : ℤ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hcoord : ∀ i : Fin L, |y₁ (t - i.1) - y₂ (t - i.1)| ≤ δ) :
    ‖delayVec L y₁ t - delayVec L y₂ t‖ ≤ Real.sqrt L * δ := by
  have hrhs : 0 ≤ Real.sqrt L * δ := mul_nonneg (Real.sqrt_nonneg L) hδ
  rw [← sq_le_sq₀ (norm_nonneg _) hrhs, EuclideanSpace.norm_sq_eq]
  calc
    ∑ i : Fin L, ‖(delayVec L y₁ t - delayVec L y₂ t) i‖ ^ 2
      = ∑ i : Fin L, |y₁ (t - i.1) - y₂ (t - i.1)| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Real.norm_eq_abs]
    _ ≤ ∑ _i : Fin L, δ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
    _ = (L : ℝ) * δ ^ 2 := by simp
    _ = (Real.sqrt L * δ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg L)]

/-- A time series $y : \mathbb{Z} \to \mathbb{R}$ is generated by $\Phi$ in delay coordinates if
$y(t) \in [-1, 1]$ and $Y_{t+1} = \Phi(Y_t)$ for all $t \in \mathbb{Z}$. -/
def GeneratesTimeSeries (L : ℕ) (Φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L))
    (y : ℤ → ℝ) : Prop :=
  (∀ t : ℤ, y t ∈ Icc (-1 : ℝ) 1) ∧
    ∀ t : ℤ, delayVec L y (t + 1) = Φ (delayVec L y t)

/-- Definitional formula for `GeneratesTimeSeries`. -/
lemma generatesTimeSeries_def (L : ℕ)
    (Φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L)) (y : ℤ → ℝ) :
    GeneratesTimeSeries L Φ y ↔
      (∀ t : ℤ, y t ∈ Icc (-1 : ℝ) 1) ∧
        ∀ t : ℤ, delayVec L y (t + 1) = Φ (delayVec L y t) :=
  Iff.rfl

/-- Value bound $y(t) \in [-1, 1]$ for a generated time series. -/
lemma GeneratesTimeSeries.mem_Icc {L : ℕ}
    {Φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L)} {y : ℤ → ℝ}
    (hy : GeneratesTimeSeries L Φ y) (t : ℤ) :
    y t ∈ Icc (-1 : ℝ) 1 :=
  hy.1 t

/-- Evolution equation $Y_{t+1} = \Phi(Y_t)$ for a generated time series. -/
lemma GeneratesTimeSeries.step {L : ℕ}
    {Φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L)} {y : ℤ → ℝ}
    (hy : GeneratesTimeSeries L Φ y) (t : ℤ) :
    delayVec L y (t + 1) = Φ (delayVec L y t) :=
  hy.2 t

/-- Every delay vector $Y_t$ of a generated time series lies in `DelayCube L`. -/
lemma GeneratesTimeSeries.delayVec_mem {L : ℕ}
    {Φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L)} {y : ℤ → ℝ}
    (hy : GeneratesTimeSeries L Φ y) (t : ℤ) :
    delayVec L y t ∈ DelayCube L :=
  delayVec_mem_delayCube hy.1 t

/-- The set of difference quotients
$\{\|\Phi(W) - \Phi(W')\| / \|W - W'\| : W \ne W' \in [-1, 1]^L\}$ defining the maximum Lyapunov
exponent of $\Phi$. -/
def lyapunovQuotientSet (L : ℕ)
    (Φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L)) : Set ℝ :=
  {q : ℝ | ∃ W ∈ DelayCube L, ∃ W' ∈ DelayCube L, W ≠ W' ∧
    q = ‖Φ W - Φ W'‖ / ‖W - W'‖}

/-- Membership characterization for `lyapunovQuotientSet`. -/
@[simp]
lemma mem_lyapunovQuotientSet_iff {L : ℕ}
    {Φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L)} {q : ℝ} :
    q ∈ lyapunovQuotientSet L Φ ↔
      ∃ W ∈ DelayCube L, ∃ W' ∈ DelayCube L, W ≠ W' ∧
        q = ‖Φ W - Φ W'‖ / ‖W - W'‖ :=
  Iff.rfl

/-- A map $\Phi : [-1, 1]^L \to [-1, 1]^L$ has finite maximum Lyapunov exponent
$\lambda \in \mathbb{R}$ if the difference quotients on $[-1, 1]^L$ are bounded above and their
supremum equals $e^\lambda$. -/
def HasMaxLyapunovExp (L : ℕ)
    (Φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L)) (lam : ℝ) : Prop :=
  BddAbove (lyapunovQuotientSet L Φ) ∧ Real.exp lam = sSup (lyapunovQuotientSet L Φ)

/-- Definitional formula for `HasMaxLyapunovExp`. -/
lemma hasMaxLyapunovExp_def (L : ℕ)
    (Φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L)) (lam : ℝ) :
    HasMaxLyapunovExp L Φ lam ↔
      BddAbove (lyapunovQuotientSet L Φ) ∧ Real.exp lam = sSup (lyapunovQuotientSet L Φ) :=
  Iff.rfl

/-- Lipschitz bound $\|\Phi(W) - \Phi(W')\| \le e^\lambda \|W - W'\|$ on $[-1, 1]^L$ derived from
`HasMaxLyapunovExp L Φ lam`. -/
lemma HasMaxLyapunovExp.norm_sub_le {L : ℕ}
    {Φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L)} {lam : ℝ}
    (hlam : HasMaxLyapunovExp L Φ lam) {W W' : EuclideanSpace ℝ (Fin L)}
    (hW : W ∈ DelayCube L) (hW' : W' ∈ DelayCube L) :
    ‖Φ W - Φ W'‖ ≤ Real.exp lam * ‖W - W'‖ := by
  by_cases hWW' : W = W'
  · subst hWW'
    simp
  · have hpos : 0 < ‖W - W'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hWW')
    have hmem : ‖Φ W - Φ W'‖ / ‖W - W'‖ ∈ lyapunovQuotientSet L Φ :=
      ⟨W, hW, W', hW', hWW', rfl⟩
    have hle : ‖Φ W - Φ W'‖ / ‖W - W'‖ ≤ Real.exp lam := by
      rw [hlam.2]
      exact le_csSup hlam.1 hmem
    exact (div_le_iff₀ hpos).mp hle

/-- A time series $y : \mathbb{Z} \to \mathbb{R}$ is recursive in $L$-dimensional delay
coordinates if for every $\varepsilon > 0$ there is a sequence $t_j \to -\infty$ in $\mathbb{Z}$
such that $\|Y_0 - Y_{t_j}\| < \varepsilon$ for all $j$. -/
def IsRecursiveTimeSeries (L : ℕ) (y : ℤ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ tSeq : ℕ → ℤ,
    Tendsto tSeq atTop atBot ∧ ∀ j : ℕ, ‖delayVec L y 0 - delayVec L y (tSeq j)‖ < ε

/-- Definitional formula for `IsRecursiveTimeSeries`. -/
lemma isRecursiveTimeSeries_def (L : ℕ) (y : ℤ → ℝ) :
    IsRecursiveTimeSeries L y ↔
      ∀ ε : ℝ, 0 < ε → ∃ tSeq : ℕ → ℤ,
        Tendsto tSeq atTop atBot ∧ ∀ j : ℕ, ‖delayVec L y 0 - delayVec L y (tSeq j)‖ < ε :=
  Iff.rfl

/-- Recursivity yields arbitrarily negative times $t \le M$ with $\|Y_0 - Y_t\| < \varepsilon$. -/
lemma IsRecursiveTimeSeries.exists_le_norm_lt {L : ℕ} {y : ℤ → ℝ}
    (hrec : IsRecursiveTimeSeries L y) {ε : ℝ} (hε : 0 < ε) (M : ℤ) :
    ∃ t : ℤ, t ≤ M ∧ ‖delayVec L y 0 - delayVec L y t‖ < ε := by
  obtain ⟨tSeq, htend, hlt⟩ := hrec ε hε
  obtain ⟨j, hj⟩ := (tendsto_atBot.mp htend M).exists
  exact ⟨tSeq j, hj, hlt j⟩

/-- Parameters of a conventional discrete-time recurrent neural network (RNN) of hidden
dimension $N$: recurrent weight matrix $W \in \mathbb{R}^{N \times N}$, input weight vector
$W^{in} \in \mathbb{R}^N$, output weight vector $W^{out} \in \mathbb{R}^N$, activation function
$h : \mathbb{R} \to \mathbb{R}$, initial hidden state $r(0) \in \mathbb{R}^N$, and initial scalar
output $\hat{y}(0) \in \mathbb{R}$. -/
@[ext]
structure RnnParams (N : ℕ) where
  /-- Recurrent weight matrix $W \in \mathbb{R}^{N \times N}$. -/
  W : Matrix (Fin N) (Fin N) ℝ
  /-- Input weight vector $W^{in} \in \mathbb{R}^N$. -/
  wIn : Fin N → ℝ
  /-- Output weight vector $W^{out} \in \mathbb{R}^N$. -/
  wOut : Fin N → ℝ
  /-- Scalar activation function $h : \mathbb{R} \to \mathbb{R}$. -/
  h : ℝ → ℝ
  /-- Initial hidden state $r(0) \in \mathbb{R}^N$. -/
  r0 : Fin N → ℝ
  /-- Initial scalar output $\hat{y}(0) \in \mathbb{R}$. -/
  yHat0 : ℝ

/-- Range conditions on an RNN parameter tuple: $h(\mathbb{R}) \subseteq [-1, 1]$ and
$\hat{y}(0) \in [-1, 1]$. -/
def RnnParams.IsValid {N : ℕ} (P : RnnParams N) : Prop :=
  (∀ x : ℝ, P.h x ∈ Icc (-1 : ℝ) 1) ∧ P.yHat0 ∈ Icc (-1 : ℝ) 1

/-- Definitional characterization of `RnnParams.IsValid`. -/
lemma RnnParams.isValid_iff {N : ℕ} (P : RnnParams N) :
    P.IsValid ↔ (∀ x : ℝ, P.h x ∈ Icc (-1 : ℝ) 1) ∧ P.yHat0 ∈ Icc (-1 : ℝ) 1 :=
  Iff.rfl

/-- Activation range bound $h(x) \in [-1, 1]$ for a valid RNN parameter tuple. -/
lemma RnnParams.IsValid.h_mem {N : ℕ} {P : RnnParams N} (hP : P.IsValid) (x : ℝ) :
    P.h x ∈ Icc (-1 : ℝ) 1 :=
  hP.1 x

/-- Initial output bound $\hat{y}(0) \in [-1, 1]$ for a valid RNN parameter tuple. -/
lemma RnnParams.IsValid.yHat0_mem {N : ℕ} {P : RnnParams N} (hP : P.IsValid) :
    P.yHat0 ∈ Icc (-1 : ℝ) 1 :=
  hP.2

/-- Joint hidden-state and scalar-output trajectory $(r(t), \hat{y}(t))$ ($t \ge 0$) generated by
the RNN recurrence $r(t+1) = h(W r(t) + W^{in} \hat{y}(t))$ and $\hat{y}(t+1) = W^{out} r(t+1)$. -/
@[expose] def RnnParams.stateOutput {N : ℕ} (P : RnnParams N) : ℕ → (Fin N → ℝ) × ℝ
  | 0 => (P.r0, P.yHat0)
  | t + 1 =>
      let prev := P.stateOutput t
      let rNext := fun i ↦ P.h ((P.W.mulVec prev.1) i + P.wIn i * prev.2)
      (rNext, dotProduct P.wOut rNext)

/-- Hidden state trajectory $r(t) \in \mathbb{R}^N$ ($t \ge 0$) generated by the RNN recurrence
$r(t+1) = h(W r(t) + W^{in} \hat{y}(t))$. -/
@[expose] def RnnParams.state {N : ℕ} (P : RnnParams N) (t : ℕ) : Fin N → ℝ :=
  (P.stateOutput t).1

/-- Scalar output trajectory $\hat{y}(t) \in \mathbb{R}$ ($t \ge 0$) generated by the RNN
readout $\hat{y}(t+1) = W^{out} r(t+1)$. -/
@[expose] def RnnParams.output {N : ℕ} (P : RnnParams N) (t : ℕ) : ℝ :=
  (P.stateOutput t).2

/-- Initial hidden state $r(0) = P.r_0$. -/
@[simp]
lemma RnnParams.state_zero {N : ℕ} (P : RnnParams N) :
    P.state 0 = P.r0 :=
  rfl

/-- One-step hidden state recurrence $r(t+1)_i = h((W r(t))_i + W^{in}_i \hat{y}(t))$. -/
@[simp]
lemma RnnParams.state_succ {N : ℕ} (P : RnnParams N) (t : ℕ) :
    P.state (t + 1) = fun i ↦ P.h ((P.W.mulVec (P.state t)) i + P.wIn i * P.output t) :=
  rfl

/-- Initial scalar output $\hat{y}(0) = P.\hat{y}_0$. -/
@[simp]
lemma RnnParams.output_zero {N : ℕ} (P : RnnParams N) :
    P.output 0 = P.yHat0 :=
  rfl

/-- One-step scalar output recurrence $\hat{y}(t+1) = W^{out} \cdot r(t+1)$. -/
@[simp]
lemma RnnParams.output_succ {N : ℕ} (P : RnnParams N) (t : ℕ) :
    P.output (t + 1) = dotProduct P.wOut (P.state (t + 1)) :=
  rfl

/-- Extension of a non-positive-time history $y_{\le 0} : \{t : \mathbb{Z} // t \le 0\} \to
\mathbb{R}$ to all of $\mathbb{Z}$ by zero on positive times. -/
def extendNonpos (yPast : {t : ℤ // t ≤ 0} → ℝ) (t : ℤ) : ℝ :=
  if ht : t ≤ 0 then yPast ⟨t, ht⟩ else 0

/-- Evaluation of `extendNonpos` at any non-positive time $t \le 0$. -/
@[simp]
lemma extendNonpos_of_nonpos (yPast : {t : ℤ // t ≤ 0} → ℝ) {t : ℤ} (ht : t ≤ 0) :
    extendNonpos yPast t = yPast ⟨t, ht⟩ := by
  simp [extendNonpos, ht]

/-- A valid $K$-point grid $-1 < a_1^K < \dots < a_K^K < 1$ on $[-1, 1]$ with non-degenerate
coordinate ratios, sharp covering-radius bound $\delta$ (half-cell width:
$a_1^K + 1 \le \delta$, $(a_{k+1}^K - a_k^K)/2 \le \delta$, $1 - a_K^K \le \delta$), and
initial midpoint avoidance on $\{-L + 1, \dots, 0\}$. -/
structure ValidGrid (L : ℕ) (y : ℤ → ℝ) (K : ℕ) (δ : ℝ) where
  /-- Ordered grid nodes $a_1^K < a_2^K < \dots < a_K^K$ in $(-1, 1)$. -/
  pts : Fin K → ℝ
  /-- Lower boundary strict inequality $-1 < a_1^K$. -/
  gt_neg_one : ∀ k : Fin K, -1 < pts k
  /-- Upper boundary strict inequality $a_K^K < 1$. -/
  lt_one : ∀ k : Fin K, pts k < 1
  /-- Strict monotonicity $a_1^K < a_2^K < \dots < a_K^K$. -/
  strictMono : StrictMono pts
  /-- Non-vanishing of all grid nodes $a_i^K \ne 0$. -/
  ne_zero : ∀ k : Fin K, pts k ≠ 0
  /-- Non-degeneracy $\sum_{\ell=1}^L a_{k'_\ell}^K / a_{k_\ell}^K \ne L$ for $k \ne k'$. -/
  sum_div_ne : ∀ k k' : Fin L → Fin K, k ≠ k' →
    ∑ l : Fin L, pts (k' l) / pts (k l) ≠ (L : ℝ)
  /-- Left boundary covering radius $a_1^K + 1 \le \delta$. -/
  left_radius : (hK : 1 ≤ K) → pts ⟨0, hK⟩ + 1 ≤ δ
  /-- Interior covering radius $(a_{k+1}^K - a_k^K) / 2 \le \delta$ for $1 \le k < K$. -/
  mid_radius : ∀ k : Fin (K - 1),
    (pts ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ -
      pts ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le _ _)⟩) / 2 ≤ δ
  /-- Right boundary covering radius $1 - a_K^K \le \delta$. -/
  right_radius : (hK : 1 ≤ K) → 1 - pts ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩ ≤ δ
  /-- Initial midpoint avoidance $y(t) \ne (a_k^K + a_{k+1}^K)/2$ for $-L + 1 \le t \le 0$. -/
  not_midpoint : ∀ t : ℤ, (-(L : ℤ) + 1 ≤ t ∧ t ≤ 0) → ∀ k : Fin (K - 1),
    y t ≠ (pts ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le _ _)⟩ +
      pts ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩) / 2

/-- If a non-positive history takes values in $[-1, 1]$, then `extendNonpos` takes values in
$[-1, 1]$ on all of $\mathbb{Z}$. -/
lemma extendNonpos_mem_Icc {yPast : {t : ℤ // t ≤ 0} → ℝ}
    (hy : ∀ t : {t : ℤ // t ≤ 0}, yPast t ∈ Icc (-1 : ℝ) 1) (t : ℤ) :
    extendNonpos yPast t ∈ Icc (-1 : ℝ) 1 := by
  unfold extendNonpos
  split_ifs with ht
  · exact hy ⟨t, ht⟩
  · exact ⟨by norm_num, by norm_num⟩

/-- Two time series agreeing on $\mathbb{Z}_{\le 0}$ have equal delay vectors at every $t \le 0$. -/
lemma delayVec_eq_of_eq_nonpos {L : ℕ} {y₁ y₂ : ℤ → ℝ}
    (heq : ∀ s : ℤ, s ≤ 0 → y₁ s = y₂ s) {t : ℤ} (ht : t ≤ 0) :
    delayVec L y₁ t = delayVec L y₂ t := by
  ext i
  simp only [delayVec_apply]
  exact heq (t - i.1) (by omega)

/-- Recursivity depends only on the non-positive history $y|_{\mathbb{Z}_{\le 0}}$. -/
lemma IsRecursiveTimeSeries.of_eq_nonpos {L : ℕ} {y₁ y₂ : ℤ → ℝ}
    (heq : ∀ s : ℤ, s ≤ 0 → y₁ s = y₂ s) (hrec : IsRecursiveTimeSeries L y₁) :
    IsRecursiveTimeSeries L y₂ := by
  intro ε hε
  obtain ⟨tSeq, htend, hlt⟩ := hrec ε hε
  obtain ⟨J, hJ⟩ := (Filter.eventually_atTop.mp (Filter.tendsto_atBot.mp htend 0))
  refine ⟨fun j ↦ tSeq (j + J), htend.comp (Filter.tendsto_add_atTop_nat J), fun j ↦ ?_⟩
  have h0 : delayVec L y₂ 0 = delayVec L y₁ 0 :=
    (delayVec_eq_of_eq_nonpos heq le_rfl).symm
  have hj : delayVec L y₂ (tSeq (j + J)) = delayVec L y₁ (tSeq (j + J)) :=
    (delayVec_eq_of_eq_nonpos heq (hJ (j + J) (Nat.le_add_left J j))).symm
  rw [h0, hj]
  exact hlt (j + J)

end Papers.arxiv_2409_19278
