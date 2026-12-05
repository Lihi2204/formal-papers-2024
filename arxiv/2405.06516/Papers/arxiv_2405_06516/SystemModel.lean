module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Zhang, Mingjie Shao, Tong Zhang,
   Gaojie Chen, Ju Liu, P. C. Ching, "An Efficient Sum-Rate Maximization Algorithm for Fluid
   Antenna-Assisted ISAC System", arXiv:2405.06516 (v1), https://arxiv.org/abs/2405.06516.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2405.06516/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fluid Antenna-Assisted ISAC System Model and Constraints

Formalization of Section II and Section III problem constraints from
Qian Zhang, Mingjie Shao, Tong Zhang, Gaojie Chen, Ju Liu, and P. C. Ching,
*An Efficient Sum-Rate Maximization Algorithm for Fluid Antenna-Assisted ISAC System*,
`arXiv:2405.06516v1`.

## Main declarations

- `Papers.«arxiv-2405.06516».wavenumber`: spatial wavenumber
  $v(\lambda, \theta) = \frac{2\pi}{\lambda} \cos \theta$.
- `Papers.«arxiv-2405.06516».steeringVec`: linear fluid-antenna array steering vector
  $\mathbf{a}(\mathbf{t}, \theta) \in \mathbb{C}^M$.
- `Papers.«arxiv-2405.06516».losChannel`: line-of-sight BS-user channel vector
  $\mathbf{h}_k(\mathbf{t})$.
- `Papers.«arxiv-2405.06516».userSinr`: multiuser downlink SINR $\gamma_k(\mathbf{w}, \mathbf{t})$.
- `Papers.«arxiv-2405.06516».sumRate`: multiuser downlink sum rate
  $\sum_{k=1}^K \log_2(1 + \gamma_k)$.
- `Papers.«arxiv-2405.06516».transmitCov` and `Papers.«arxiv-2405.06516».probingPower`:
  transmit covariance $\mathbf{R}_w = \sum_{k=1}^K \mathbf{w}_k \mathbf{w}_k^{\mathrm{H}}$ and
  directional probing power
  $P(\mathbf{w}, \mathbf{t}, \theta) = \mathbf{a}^{\mathrm{H}}\mathbf{R}_w\mathbf{a}$.
- `Papers.«arxiv-2405.06516».bsPowerSet`, `Papers.«arxiv-2405.06516».probingSet`,
  `Papers.«arxiv-2405.06516».apvRangeSet`, `Papers.«arxiv-2405.06516».apvSpacingSet`,
  and `Papers.«arxiv-2405.06516».apvFeasibleSet`: feasible sets $\mathcal{C}_{\mathsf{BS}}$,
  $\mathcal{C}_t$, $\mathcal{C}_{\mathsf{FR}}$, $\mathcal{C}_{\mathsf{AC}}$, and
  $\mathcal{C}_{\mathsf{FR}} \cap \mathcal{C}_{\mathsf{AC}}$.

## Source correspondence

- `CL2024_FA.tex:105-113`: LoS channel model and array steering vector
  $\mathbf{a}(\mathbf{t}, \theta_k)$.
- `CL2024_FA.tex:125-129`: user SINR $\gamma_k$.
- `CL2024_FA.tex:136-144` (`probing_power`): covariance matrix $\mathbf{R}_w$ and probing power
  $P(\mathbf{w}, \mathbf{t}, \theta)$.
- `CL2024_FA.tex:151-161` (`op:pri_prob`, `eq:const1`–`eq:const4`): sum-rate maximization objective
  and constraint sets $\mathcal{C}_{\mathsf{BS}}, \mathcal{C}_t, \mathcal{C}_{\mathsf{FR}},
  \mathcal{C}_{\mathsf{AC}}$.

## Formalization notes

- `CL2024_FA.tex:145`: the prose writes $\mathbf{w} = [\mathbf{w}_1^{\mathrm{T}}, \dots,
  \mathbf{w}_M^{\mathrm{T}}]^{\mathrm{T}}$ with upper index $M$ instead of $K$; we use the
  index set `Fin K` matching Eqs. (5b), (11), (16), and (18).
-/

public section

namespace Papers.arxiv_2405_06516

open scoped ComplexConjugate Matrix

/-! ### Spatial steering, LoS channels, SINR, sum rate, covariance, and feasible sets -/

/-- Spatial wavenumber $v(\lambda, \theta) = \frac{2\pi}{\lambda} \cos(\theta)$ along angle of
departure $\theta$ at wavelength $\lambda$. -/
@[expose] noncomputable def wavenumber (lam theta : ℝ) : ℝ :=
  2 * Real.pi / lam * Real.cos theta

/-- Definitional equation for `wavenumber`. -/
theorem wavenumber_def (lam theta : ℝ) :
    wavenumber lam theta = 2 * Real.pi / lam * Real.cos theta := rfl

/-- Linear fluid-antenna array steering vector
$\mathbf{a}(\mathbf{t}, \theta) =
[e^{j v t_1}, \dots, e^{j v t_M}]^{\mathrm{T}} \in \mathbb{C}^M$. -/
@[expose] noncomputable def steeringVec {M : ℕ} (lam theta : ℝ) (t : Fin M → ℝ) :
    EuclideanSpace ℂ (Fin M) :=
  (WithLp.equiv 2 (Fin M → ℂ)).symm fun m ↦
    Complex.exp (Complex.I * ((wavenumber lam theta * t m : ℝ) : ℂ))

@[simp]
theorem steeringVec_apply {M : ℕ} (lam theta : ℝ) (t : Fin M → ℝ) (m : Fin M) :
    steeringVec lam theta t m =
      Complex.exp (Complex.I * ((wavenumber lam theta * t m : ℝ) : ℂ)) := rfl

/-- Every entry of the array steering vector has unit complex modulus. -/
theorem norm_steeringVec_apply {M : ℕ} (lam theta : ℝ) (t : Fin M → ℝ) (m : Fin M) :
    ‖steeringVec lam theta t m‖ = 1 := by
  rw [steeringVec_apply, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The squared Euclidean norm of an $M$-element array steering vector equals $M$. -/
theorem normSq_steeringVec {M : ℕ} (lam theta : ℝ) (t : Fin M → ℝ) :
    ‖steeringVec lam theta t‖ ^ 2 = (M : ℝ) := by
  simp only [EuclideanSpace.norm_sq_eq, norm_steeringVec_apply, one_pow, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- For a non-empty array ($1 \le M$), the steering vector is nonzero. -/
theorem steeringVec_ne_zero {M : ℕ} (hM : 1 ≤ M) (lam theta : ℝ) (t : Fin M → ℝ) :
    steeringVec lam theta t ≠ 0 := by
  intro h0
  have hnorm := normSq_steeringVec lam theta t
  rw [h0] at hnorm
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hnorm
  have hpos : (0 : ℝ) < (M : ℝ) := by positivity
  linarith

/-- Line-of-sight BS-user channel vector
$\mathbf{h}_k(\mathbf{t}) = \delta_k \mathbf{a}(\mathbf{t}, \theta_k)$. -/
@[expose] noncomputable def losChannel {M : ℕ} (lam theta_k : ℝ) (delta_k : ℂ) (t : Fin M → ℝ) :
    EuclideanSpace ℂ (Fin M) :=
  delta_k • steeringVec lam theta_k t

/-- Definitional equation for `losChannel`. -/
theorem losChannel_def {M : ℕ} (lam theta_k : ℝ) (delta_k : ℂ) (t : Fin M → ℝ) :
    losChannel lam theta_k delta_k t = delta_k • steeringVec lam theta_k t := rfl

@[simp]
theorem losChannel_apply {M : ℕ} (lam theta_k : ℝ) (delta_k : ℂ) (t : Fin M → ℝ) (m : Fin M) :
    losChannel lam theta_k delta_k t m = delta_k * steeringVec lam theta_k t m := rfl

/-- Squared Euclidean norm of the LoS channel vector: $\|\mathbf{h}_k\|_2^2 = \|\delta_k\|^2 M$. -/
theorem normSq_losChannel {M : ℕ} (lam theta_k : ℝ) (delta_k : ℂ) (t : Fin M → ℝ) :
    ‖losChannel lam theta_k delta_k t‖ ^ 2 = ‖delta_k‖ ^ 2 * (M : ℝ) := by
  rw [losChannel, norm_smul, mul_pow, normSq_steeringVec]

/-- Downlink signal-to-interference-plus-noise ratio (SINR) $\gamma_k$ of user $k$:
$$\gamma_k = \frac{|\mathbf{h}_k^{\mathrm{H}} \mathbf{w}_k|^2}
{\sum_{i \ne k} |\mathbf{h}_k^{\mathrm{H}} \mathbf{w}_i|^2 + \sigma_k^2}.$$ -/
@[expose] noncomputable def userSinr {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    (sigmaSq : Fin K → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) (k : Fin K) : ℝ :=
  ‖inner ℂ (h k) (w k)‖ ^ 2 /
    ((∑ i ∈ Finset.univ.erase k, ‖inner ℂ (h k) (w i)‖ ^ 2) + sigmaSq k)

/-- Definitional equation for `userSinr`. -/
theorem userSinr_def {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    (sigmaSq : Fin K → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) (k : Fin K) :
    userSinr h sigmaSq w k =
      ‖inner ℂ (h k) (w k)‖ ^ 2 /
        ((∑ i ∈ Finset.univ.erase k, ‖inner ℂ (h k) (w i)‖ ^ 2) + sigmaSq k) := rfl

/-- User SINR is non-negative whenever the receiver noise variance $\sigma_k^2$ is positive. -/
theorem userSinr_nonneg {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    {sigmaSq : Fin K → ℝ} (hsigma : ∀ k, 0 < sigmaSq k)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (k : Fin K) :
    0 ≤ userSinr h sigmaSq w k := by
  rw [userSinr_def]
  refine div_nonneg (sq_nonneg _) ?_
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.erase k, ‖inner ℂ (h k) (w i)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [hsigma k]

/-- Multiuser downlink sum rate $\sum_{k=1}^K \log_2(1 + \gamma_k)$. -/
@[expose] noncomputable def sumRate {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    (sigmaSq : Fin K → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) : ℝ :=
  ∑ k : Fin K, Real.logb 2 (1 + userSinr h sigmaSq w k)

/-- Definitional equation for `sumRate`. -/
theorem sumRate_def {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    (sigmaSq : Fin K → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) :
    sumRate h sigmaSq w = ∑ k : Fin K, Real.logb 2 (1 + userSinr h sigmaSq w k) := rfl

/-- Multiuser sum rate is non-negative when all noise variances are positive. -/
theorem sumRate_nonneg {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    {sigmaSq : Fin K → ℝ} (hsigma : ∀ k, 0 < sigmaSq k)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) :
    0 ≤ sumRate h sigmaSq w := by
  rw [sumRate_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  refine Real.logb_nonneg (by norm_num) ?_
  linarith [userSinr_nonneg h hsigma w k]

/-- Transmit signal covariance matrix
$\mathbf{R}_w = \sum_{k=1}^K \mathbf{w}_k \mathbf{w}_k^{\mathrm{H}}$. -/
@[expose] noncomputable def transmitCov {M K : ℕ}
    (w : Fin K → EuclideanSpace ℂ (Fin M)) : Matrix (Fin M) (Fin M) ℂ :=
  ∑ k : Fin K, Matrix.of fun m n ↦ w k m * star (w k n)

@[simp]
theorem transmitCov_apply {M K : ℕ}
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (m n : Fin M) :
    transmitCov w m n = ∑ k : Fin K, w k m * star (w k n) := by
  dsimp [transmitCov]
  rw [Matrix.sum_apply]
  simp

/-- The transmit covariance matrix $\mathbf{R}_w$ is Hermitian. -/
theorem transmitCov_isHermitian {M K : ℕ}
    (w : Fin K → EuclideanSpace ℂ (Fin M)) :
    (transmitCov w).IsHermitian := by
  ext m n
  simp [Matrix.conjTranspose_apply, mul_comm]

/-- The transmit covariance matrix $\mathbf{R}_w$ is positive semidefinite:
$\mathscr{R}\{\mathbf{x}^{\mathrm{H}} \mathbf{R}_w \mathbf{x}\} \ge 0$
for all $\mathbf{x} \in \mathbb{C}^M$. -/
theorem transmitCov_posSemidef {M K : ℕ}
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (x : Fin M → ℂ) :
    0 ≤ (star x ⬝ᵥ (transmitCov w *ᵥ x)).re := by
  have hsum : star x ⬝ᵥ (transmitCov w *ᵥ x) =
      ∑ k : Fin K,
        (∑ m : Fin M, star (x m) * w k m) * star (∑ n : Fin M, star (x n) * w k n) := by
    simp only [dotProduct, Matrix.mulVec, transmitCov_apply, Pi.star_apply, star_sum, star_mul,
      star_star]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin M)))
      (t := (Finset.univ : Finset (Fin K)))]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hsum, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hmul :
      (∑ m : Fin M, star (x m) * w k m) * star (∑ n : Fin M, star (x n) * w k n) =
        ((Complex.normSq (∑ m : Fin M, star (x m) * w k m) : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  rw [hmul, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

/-- Directional radar probing power along AOD $\theta$:
$P(\mathbf{w}, \mathbf{t}, \theta) = \mathscr{R}\{\mathbf{a}^{\mathrm{H}}(\mathbf{t}, \theta)
\mathbf{R}_w \mathbf{a}(\mathbf{t}, \theta)\}$. -/
@[expose] noncomputable def probingPower {M K : ℕ} (lam theta : ℝ) (t : Fin M → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) : ℝ :=
  let a := steeringVec lam theta t
  (star (a : Fin M → ℂ) ⬝ᵥ (transmitCov w *ᵥ (a : Fin M → ℂ))).re

/-- Definitional equation for `probingPower`. -/
theorem probingPower_def {M K : ℕ} (lam theta : ℝ) (t : Fin M → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) :
    probingPower lam theta t w =
      (star (steeringVec lam theta t : Fin M → ℂ) ⬝ᵥ
        (transmitCov w *ᵥ (steeringVec lam theta t : Fin M → ℂ))).re := rfl

/-- Probing power decomposes as the sum of squared directional inner products:
$P(\mathbf{w}, \mathbf{t}, \theta) =
\sum_{k=1}^K |\mathbf{a}^{\mathrm{H}}(\mathbf{t}, \theta) \mathbf{w}_k|^2$. -/
theorem probingPower_eq_sum_normSq {M K : ℕ} (lam theta : ℝ) (t : Fin M → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) :
    probingPower lam theta t w =
      ∑ k : Fin K, ‖inner ℂ (steeringVec lam theta t) (w k)‖ ^ 2 := by
  let a := steeringVec lam theta t
  have hquad : star (a : Fin M → ℂ) ⬝ᵥ (transmitCov w *ᵥ (a : Fin M → ℂ)) =
      ∑ k : Fin K, (inner ℂ a (w k)) * star (inner ℂ a (w k)) := by
    simp only [dotProduct, Matrix.mulVec, transmitCov_apply, Pi.star_apply,
      PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum, star_sum, star_mul, star_star]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin M)))
      (t := (Finset.univ : Finset (Fin K)))]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [probingPower_def, hquad, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul : (inner ℂ a (w k)) * star (inner ℂ a (w k)) =
      ((‖inner ℂ a (w k)‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [hmul, Complex.ofReal_re]

/-- Base-station transmit power budget constraint set
$\mathcal{C}_{\mathsf{BS}} = \{ \mathbf{w} : \sum_{k=1}^K \|\mathbf{w}_k\|_2^2 \le P_{\max} \}$. -/
@[expose] def bsPowerSet {M K : ℕ} (P_max : ℝ) : Set (Fin K → EuclideanSpace ℂ (Fin M)) :=
  { w | ∑ k : Fin K, ‖w k‖ ^ 2 ≤ P_max }

@[simp]
theorem mem_bsPowerSet_iff {M K : ℕ} (P_max : ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) :
    w ∈ bsPowerSet P_max ↔ ∑ k : Fin K, ‖w k‖ ^ 2 ≤ P_max := Iff.rfl

/-- Radar probing power constraint set
$\mathcal{C}_t = \{ \mathbf{w} : P(\mathbf{w}, \mathbf{t}, \theta) \ge P_t \}$. -/
@[expose] def probingSet {M K : ℕ} (lam theta P_t : ℝ) (t : Fin M → ℝ) :
    Set (Fin K → EuclideanSpace ℂ (Fin M)) :=
  { w | P_t ≤ probingPower lam theta t w }

@[simp]
theorem mem_probingSet_iff {M K : ℕ} (lam theta P_t : ℝ) (t : Fin M → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) :
    w ∈ probingSet lam theta P_t t ↔ P_t ≤ probingPower lam theta t w := Iff.rfl

/-- Fluid-antenna array aperture range constraint set
$\mathcal{C}_{\mathsf{FR}} = \{ \mathbf{t} \in \mathbb{R}^M : \forall m, 0 \le t_m \le D \}$. -/
@[expose] def apvRangeSet {M : ℕ} (D : ℝ) : Set (Fin M → ℝ) :=
  { t | ∀ m : Fin M, 0 ≤ t m ∧ t m ≤ D }

@[simp]
theorem mem_apvRangeSet_iff {M : ℕ} (D : ℝ) (t : Fin M → ℝ) :
    t ∈ apvRangeSet D ↔ ∀ m : Fin M, 0 ≤ t m ∧ t m ≤ D := Iff.rfl

/-- Fluid-antenna minimum inter-element spacing constraint set
$\mathcal{C}_{\mathsf{AC}} = \{ \mathbf{t} \in \mathbb{R}^M :
\forall m \in \{1, \dots, M-1\}, t_m - t_{m-1} \ge D_0 \}$. -/
@[expose] def apvSpacingSet {M : ℕ} (D0 : ℝ) : Set (Fin M → ℝ) :=
  { t | ∀ m : Fin M, ∀ hm : 0 < (m : ℕ), D0 ≤ t m - t ⟨(m : ℕ) - 1, by omega⟩ }

@[simp]
theorem mem_apvSpacingSet_iff {M : ℕ} (D0 : ℝ) (t : Fin M → ℝ) :
    t ∈ apvSpacingSet D0 ↔
      ∀ m : Fin M, ∀ hm : 0 < (m : ℕ), D0 ≤ t m - t ⟨(m : ℕ) - 1, by omega⟩ := Iff.rfl

/-- Combined fluid-antenna position feasible set
$\mathcal{C}_{\mathsf{FR}} \cap \mathcal{C}_{\mathsf{AC}}$. -/
@[expose] def apvFeasibleSet {M : ℕ} (D D0 : ℝ) : Set (Fin M → ℝ) :=
  apvRangeSet D ∩ apvSpacingSet D0

@[simp]
theorem mem_apvFeasibleSet_iff {M : ℕ} (D D0 : ℝ) (t : Fin M → ℝ) :
    t ∈ apvFeasibleSet D D0 ↔ t ∈ apvRangeSet D ∧ t ∈ apvSpacingSet D0 := Iff.rfl

/-- For an ordered APV $\mathbf{t} \in \mathcal{C}_{\mathsf{AC}}$ with $D_0 \ge 0$ and $1 \le M$,
$\mathbf{t} \in \mathcal{C}_{\mathsf{FR}}$ holds iff $0 \le t_0$ and $t_{M-1} \le D$. -/
theorem mem_apvFeasibleSet_iff_endpoints {M : ℕ} (hM : 1 ≤ M) {D D0 : ℝ} (hD0 : 0 ≤ D0)
    (t : Fin M → ℝ) :
    t ∈ apvFeasibleSet D D0 ↔
      0 ≤ t ⟨0, hM⟩ ∧ t ⟨M - 1, by omega⟩ ≤ D ∧
        ∀ m : Fin M, ∀ hm : 0 < (m : ℕ), D0 ≤ t m - t ⟨(m : ℕ) - 1, by omega⟩ := by
  constructor
  · rintro ⟨hfr, hac⟩
    exact ⟨(hfr ⟨0, hM⟩).1, (hfr ⟨M - 1, by omega⟩).2, hac⟩
  · rintro ⟨ht0, htlast, hac⟩
    refine ⟨fun m ↦ ?_, hac⟩
    have hmono : ∀ k : ℕ, ∀ hk : k < M, t ⟨0, hM⟩ ≤ t ⟨k, hk⟩ := by
      intro k hk
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        have hk' : k < M := by omega
        have hstep := hac ⟨k + 1, hk⟩ (Nat.succ_pos k)
        dsimp at hstep
        linarith [ih hk']
    have hupper : ∀ k : ℕ, ∀ hk : k < M, t ⟨k, hk⟩ ≤ t ⟨M - 1, by omega⟩ := by
      intro k hk
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_sub_one_of_lt hk)
      have hrec : ∀ r : ℕ, ∀ hr : k + r < M, t ⟨k, hk⟩ ≤ t ⟨k + r, hr⟩ := by
        intro r hr
        induction r with
        | zero => simp
        | succ r ihr =>
          have hr' : k + r < M := by omega
          have hstep := hac ⟨k + r + 1, hr⟩ (Nat.succ_pos (k + r))
          dsimp at hstep
          have heq : (⟨k + (r + 1), hr⟩ : Fin M) = ⟨k + r + 1, hr⟩ :=
            Fin.ext (Nat.add_assoc k r 1)
          rw [heq]
          linarith [ihr hr']
      have heqLast : (⟨M - 1, by omega⟩ : Fin M) = ⟨k + d, by omega⟩ := Fin.ext hd
      rw [heqLast]
      exact hrec d (by omega)
    exact ⟨le_trans ht0 (hmono m.1 m.2), le_trans (hupper m.1 m.2) htlast⟩

/-- Uniformly spaced antenna position vector $t_m = m D_0$ ($m = 0, \dots, M-1$). -/
@[expose] def uniformApv (M : ℕ) (D0 : ℝ) : Fin M → ℝ :=
  fun m ↦ (m : ℝ) * D0

@[simp]
theorem uniformApv_apply (M : ℕ) (D0 : ℝ) (m : Fin M) :
    uniformApv M D0 m = (m : ℝ) * D0 := rfl

/-- Exact feasibility characterization for the fluid-antenna position constraints:
for $1 \le M$ and $0 \le D_0$, $\mathcal{C}_{\mathsf{FR}} \cap \mathcal{C}_{\mathsf{AC}}$ is
non-empty if and only if $(M - 1) D_0 \le D$. -/
theorem nonempty_apvFeasibleSet_iff {M : ℕ} (hM : 1 ≤ M) {D D0 : ℝ} (hD0 : 0 ≤ D0) :
    (apvFeasibleSet (M := M) D D0).Nonempty ↔ ((M - 1 : ℕ) : ℝ) * D0 ≤ D := by
  constructor
  · rintro ⟨t, hfr, hac⟩
    have hdiff : ∀ k : ℕ, ∀ hk : k < M, t ⟨0, hM⟩ + (k : ℝ) * D0 ≤ t ⟨k, hk⟩ := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k < M := by omega
        have hstep := hac ⟨k + 1, hk⟩ (Nat.succ_pos k)
        dsimp at hstep
        push_cast
        linarith [ih hk']
    have h0 := (hfr ⟨0, hM⟩).1
    have hlast := (hfr ⟨M - 1, by omega⟩).2
    linarith [hdiff (M - 1) (by omega)]
  · intro hlen
    refine ⟨uniformApv M D0, ?_, ?_⟩
    · intro m
      refine ⟨mul_nonneg (Nat.cast_nonneg _) hD0, ?_⟩
      have hm_le : ((m : ℕ) : ℝ) ≤ ((M - 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.le_sub_one_of_lt m.2)
      exact le_trans (mul_le_mul_of_nonneg_right hm_le hD0) hlen
    · intro m hm
      dsimp [uniformApv]
      have hcast : ((m : ℕ) : ℝ) = (((m : ℕ) - 1 : ℕ) : ℝ) + 1 := by
        have : (m : ℕ) = ((m : ℕ) - 1) + 1 := by omega
        exact_mod_cast this
      rw [hcast]
      linarith

/-- The BS transmit power set $\mathcal{C}_{\mathsf{BS}}$ is convex. -/
theorem convex_bsPowerSet {M K : ℕ} (P_max : ℝ) :
    Convex ℝ (bsPowerSet (M := M) (K := K) P_max) := by
  intro x hx y hy a b ha hb hab
  rw [mem_bsPowerSet_iff] at hx hy ⊢
  have hterm : ∀ k : Fin K, ‖a • x k + b • y k‖ ^ 2 ≤ a * ‖x k‖ ^ 2 + b * ‖y k‖ ^ 2 := by
    intro k
    have htri : ‖a • x k + b • y k‖ ≤ a * ‖x k‖ + b * ‖y k‖ := by
      calc ‖a • x k + b • y k‖ ≤ ‖a • x k‖ + ‖b • y k‖ := norm_add_le _ _
        _ = |a| * ‖x k‖ + |b| * ‖y k‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ = a * ‖x k‖ + b * ‖y k‖ := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
    have hsq : ‖a • x k + b • y k‖ ^ 2 ≤ (a * ‖x k‖ + b * ‖y k‖) ^ 2 := by
      nlinarith [norm_nonneg (a • x k + b • y k), norm_nonneg (x k), norm_nonneg (y k)]
    have hconv : (a * ‖x k‖ + b * ‖y k‖) ^ 2 ≤ a * ‖x k‖ ^ 2 + b * ‖y k‖ ^ 2 := by
      have hid : a * ‖x k‖ ^ 2 + b * ‖y k‖ ^ 2 - (a * ‖x k‖ + b * ‖y k‖) ^ 2 =
          a * b * (‖x k‖ - ‖y k‖) ^ 2 := by
        calc a * ‖x k‖ ^ 2 + b * ‖y k‖ ^ 2 - (a * ‖x k‖ + b * ‖y k‖) ^ 2
            = (a + b) * (a * ‖x k‖ ^ 2 + b * ‖y k‖ ^ 2) - (a * ‖x k‖ + b * ‖y k‖) ^ 2 := by
                rw [hab, one_mul]
          _ = a * b * (‖x k‖ - ‖y k‖) ^ 2 := by ring
      nlinarith [sq_nonneg (‖x k‖ - ‖y k‖), mul_nonneg ha hb]
    linarith
  calc ∑ k : Fin K, ‖(a • x + b • y) k‖ ^ 2
      ≤ ∑ k : Fin K, (a * ‖x k‖ ^ 2 + b * ‖y k‖ ^ 2) := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = a * (∑ k : Fin K, ‖x k‖ ^ 2) + b * (∑ k : Fin K, ‖y k‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * P_max + b * P_max := by nlinarith
    _ = P_max := by linear_combination P_max * hab

/-- The antenna position feasible set
$\mathcal{C}_{\mathsf{FR}} \cap \mathcal{C}_{\mathsf{AC}}$ is convex. -/
theorem convex_apvFeasibleSet {M : ℕ} (D D0 : ℝ) :
    Convex ℝ (apvFeasibleSet (M := M) D D0) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun m ↦ ?_, fun m hm ↦ ?_⟩
  · obtain ⟨hx0, hxD⟩ := hx.1 m
    obtain ⟨hy0, hyD⟩ := hy.1 m
    dsimp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨by nlinarith, ?_⟩
    calc a * x m + b * y m ≤ a * D + b * D := by nlinarith
      _ = D := by linear_combination D * hab
  · have hxstep := hx.2 m hm
    have hystep := hy.2 m hm
    dsimp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc D0 = (a + b) * D0 := by rw [hab, one_mul]
      _ = a * D0 + b * D0 := by ring
      _ ≤ a * (x m - x ⟨(m : ℕ) - 1, by omega⟩) + b * (y m - y ⟨(m : ℕ) - 1, by omega⟩) := by
          nlinarith
      _ = (a * x m + b * y m) -
            (a * x ⟨(m : ℕ) - 1, by omega⟩ + b * y ⟨(m : ℕ) - 1, by omega⟩) := by ring

end Papers.arxiv_2405_06516
