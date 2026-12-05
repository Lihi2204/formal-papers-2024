module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guojie Hu, Qingqing Wu, Donghui Xu, Kui Xu,
   Jiangbo Si, Yunlong Cai, Naofal Al-Dhahir, "Movable Antennas-Assisted Secure Transmission
   Without Eavesdroppers' Instantaneous CSI", arXiv:2404.03395 (v1),
   https://arxiv.org/abs/2404.03395. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# System Model, Secrecy Outage Formulation, and Feasible Moving Region

This module formalizes Section II and the algebraic expressions of Section III and Remark 2
from `arXiv:2404.03395v1` (*Movable Antennas-Assisted Secure Transmission Without Eavesdroppers'
Instantaneous CSI*).

## Main declarations

- `Papers.arxiv_2404_03395.steeringVec`, `mainChannel`, `ricianChannel`: far-field line-of-sight
  steering vectors and Rician wiretap channel vectors.
- `Papers.arxiv_2404_03395.beamGain`, `mainSNR`, `wiretapSNR`, `channelCapacity`, `secrecyRate`,
  `outageThreshold`: received power gains, SNRs, channel capacities, and secrecy outage threshold.
- `Papers.arxiv_2404_03395.secrecyRate_le_iff_sum_wiretapGain_ge`: exact secrecy outage event
  equivalence (Eq. (9)).
- `Papers.arxiv_2404_03395.movingLower`, `movingUpper`, `movingRegion`: movable-antenna region
  $\mathcal{C}$ with strict inter-antenna spacing guarantees (Eq. (10c), Eq. (11)), convexity,
  compactness, and nonemptiness.
- `Papers.arxiv_2404_03395.eavesTotalPower`, `eavesEffectiveK`, `nakagamiShape`, `gammaShape`,
  `gammaArg`, `approxOutageProb`: Rician/Nakagami moment-matched parameters and Gamma-approximated
  secrecy outage probability $1 - \gamma(f_1(\mathbf{w},\mathbf{x}), f_2(\mathbf{w},\mathbf{x}))$.
- `Papers.arxiv_2404_03395.one_lt_gammaShape`: Remark 2 strict lower bound $f_1(\mathbf{w},
  \mathbf{x}) > 1$ for $M \ge 2$ eavesdroppers.

## Source correspondence

- `sourcefile_two_column_revised_v1.tex` (`arXiv:2404.03395v1`):
  - Section II-A, Eqs. (1)–(7): channel model, beamforming gains, and SNRs.
  - Section II-B, Eqs. (8)–(9): `channelCapacity`, `secrecyRate`,
    `secrecyRate_le_iff_sum_wiretapGain_ge`.
  - Section II-C, Eqs. (10a)–(11): `movingLower`, `movingUpper`, `movingRegion`, and spacing/
    compactness/convexity lemmas.
  - Section III-A/B, Eqs. (13), (17), (19): `eavesTotalPower`, `eavesEffectiveK`,
    `nakagamiShape`, `gammaShape`, `gammaArg`, `approxOutageProb`.
  - Section IV-A, Remark 2, Eq. (26): `one_lt_gammaShape`.

## Formalization Notes

- Remark 2 (Eq. (26), line 465) writes strict inequality `>` in the second step (equality holds
  when all $K_i |\overline{\mathbf{h}}_i(\mathbf{x})\mathbf{w}|^2 = 0$) and ends with `> 1` after
  the self-ratio $D/D = 1$; `one_lt_gammaShape` establishes the true strict bound $f_1 > 1$ via
  `>` followed by `≥` and `= 1`.
-/

@[expose] public section

noncomputable section

namespace Optimization

/-- Coordinate hyperrectangle $\prod_i [l_i, u_i]$ in `EuclideanSpace ℝ ι`. -/
def boxSet {ι : Type*} (l u : ι → ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, l i ≤ x i ∧ x i ≤ u i}

private theorem mem_boxSet_iff {ι : Type*} {l u : ι → ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ boxSet l u ↔ ∀ i, l i ≤ x i ∧ x i ≤ u i := Iff.rfl

private theorem nonempty_boxSet_iff {ι : Type*} {l u : ι → ℝ} :
    (boxSet l u).Nonempty ↔ ∀ i, l i ≤ u i := by
  constructor
  · rintro ⟨x, hx⟩ i
    exact (hx i).1.trans (hx i).2
  · intro h
    exact ⟨(WithLp.equiv 2 (ι → ℝ)).symm l, fun i ↦ ⟨le_rfl, h i⟩⟩

private theorem convex_boxSet {ι : Type*} (l u : ι → ℝ) : Convex ℝ (boxSet l u) := by
  intro x hx y hy a b ha hb hab i
  have ⟨hxl, hxu⟩ := hx i
  have ⟨hyl, hyu⟩ := hy i
  change l i ≤ a * x i + b * y i ∧ a * x i + b * y i ≤ u i
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hxl ha
    have h2 := mul_le_mul_of_nonneg_left hyl hb
    have h3 : a * l i + b * l i = l i := by rw [← add_mul, hab, one_mul]
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hxu ha
    have h2 := mul_le_mul_of_nonneg_left hyu hb
    have h3 : a * u i + b * u i = u i := by rw [← add_mul, hab, one_mul]
    linarith

private theorem isClosed_boxSet {ι : Type*} [Finite ι] (l u : ι → ℝ) :
    IsClosed (boxSet l u) := by
  have := Fintype.ofFinite ι
  have heq : boxSet l u =
      ⋂ i : ι, (fun x : EuclideanSpace ℝ ι ↦ x i) ⁻¹' Set.Icc (l i) (u i) := by
    ext x
    simp [boxSet]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

/-- Completeness of `boxSet l u` in `EuclideanSpace ℝ ι`. -/
theorem isComplete_boxSet {ι : Type*} [Finite ι] (l u : ι → ℝ) : IsComplete (boxSet l u) :=
  (isClosed_boxSet l u).isComplete

private theorem isCompact_boxSet {ι : Type*} [Finite ι] (l u : ι → ℝ) :
    IsCompact (boxSet l u) := by
  have := Fintype.ofFinite ι
  have hsub : boxSet l u ⊆
      (WithLp.equiv 2 (ι → ℝ)).symm '' Set.pi Set.univ (fun i ↦ Set.Icc (l i) (u i)) := by
    intro x hx
    exact ⟨fun i ↦ x i, fun i _ ↦ hx i, by ext i; rfl⟩
  have hcomp : IsCompact
      ((WithLp.equiv 2 (ι → ℝ)).symm '' Set.pi Set.univ (fun i ↦ Set.Icc (l i) (u i))) :=
    (isCompact_univ_pi fun i ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ))
  exact hcomp.of_isClosed_subset (isClosed_boxSet l u) hsub

end Optimization

namespace Papers.arxiv_2404_03395

open Real Set
open scoped BigOperators ComplexOrder

/-! ### Channel model, gains, and SNRs -/

/-- Far-field line-of-sight steering vector
$\mathbf{a}(\theta, \mathbf{x}) = [e^{j \frac{2\pi}{\lambda} x_n \sin\theta}]_n$
for a linear movable-antenna array at positions `x : EuclideanSpace ℝ (Fin N)`. -/
def steeringVec {N : ℕ} (lam theta : ℝ) (x : EuclideanSpace ℝ (Fin N)) : Fin N → ℂ :=
  fun n ↦ Complex.exp (Complex.I * ↑(2 * Real.pi / lam * x n * Real.sin theta))

/-- Definitional unfolding of `steeringVec`. -/
theorem steeringVec_def {N : ℕ} (lam theta : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    steeringVec lam theta x =
      fun n ↦ Complex.exp (Complex.I * ↑(2 * Real.pi / lam * x n * Real.sin theta)) := rfl

/-- Coordinate evaluation of `steeringVec`. -/
theorem steeringVec_apply {N : ℕ} (lam theta : ℝ) (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    steeringVec lam theta x n =
      Complex.exp (Complex.I * ↑(2 * Real.pi / lam * x n * Real.sin theta)) := rfl

/-- Each entry of a steering vector has unit complex modulus. -/
@[simp]
theorem norm_steeringVec_apply {N : ℕ} (lam theta : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) : ‖steeringVec lam theta x n‖ = 1 := by
  rw [steeringVec_apply, mul_comm Complex.I]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Squared Euclidean norm of a steering vector equals `N`. -/
theorem sum_normSq_steeringVec {N : ℕ} (lam theta : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ∑ n : Fin N, ‖steeringVec lam theta x n‖ ^ 2 = (N : ℝ) := by
  simp_rw [norm_steeringVec_apply]
  simp

/-- Line-of-sight main channel vector $\mathbf{h}_0(\mathbf{x}) = \sqrt{\beta_0}\mathbf{a}(\theta_0,
\mathbf{x})$ from Alice to Bob (Eq. (3)). -/
def mainChannel {N : ℕ} (beta0 lam theta0 : ℝ) (x : EuclideanSpace ℝ (Fin N)) : Fin N → ℂ :=
  fun n ↦ (Real.sqrt beta0 : ℂ) * steeringVec lam theta0 x n

/-- Coordinate evaluation of `mainChannel`. -/
theorem mainChannel_apply {N : ℕ} (beta0 lam theta0 : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) :
    mainChannel beta0 lam theta0 x n = (Real.sqrt beta0 : ℂ) * steeringVec lam theta0 x n := rfl

/-- Squared Euclidean norm of the main channel vector equals `beta0 * N` for `0 ≤ beta0`. -/
@[simp]
theorem sum_normSq_mainChannel {N : ℕ} {beta0 : ℝ} (hb0 : 0 ≤ beta0) (lam theta0 : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    ∑ n : Fin N, ‖mainChannel beta0 lam theta0 x n‖ ^ 2 = beta0 * (N : ℝ) := by
  have h : ∀ n : Fin N, ‖mainChannel beta0 lam theta0 x n‖ ^ 2 = beta0 := fun n ↦ by
    rw [mainChannel_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_steeringVec_apply, mul_one,
      Real.sq_sqrt hb0]
  simp_rw [h]
  simp [mul_comm]

/-- Rician wiretap channel vector $\mathbf{h}_i(\mathbf{x})$ combining deterministic LoS and random
NLoS component `hTilde` (Eq. (1)). -/
def ricianChannel {N : ℕ} (K beta lam theta : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (hTilde : Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ (Real.sqrt (K * beta / (K + 1)) : ℂ) * steeringVec lam theta x n +
    (Real.sqrt (beta / (K + 1)) : ℂ) * hTilde n

/-- Coordinate evaluation of `ricianChannel`. -/
theorem ricianChannel_apply {N : ℕ} (K beta lam theta : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (hTilde : Fin N → ℂ) (n : Fin N) :
    ricianChannel K beta lam theta x hTilde n =
      (Real.sqrt (K * beta / (K + 1)) : ℂ) * steeringVec lam theta x n +
        (Real.sqrt (beta / (K + 1)) : ℂ) * hTilde n := rfl

/-- Linear beamforming power gain $|\mathbf{h}\mathbf{w}|^2$ for a row channel vector `h` and
beamforming vector `w : EuclideanSpace ℂ (Fin N)`. -/
def beamGain {N : ℕ} (h : Fin N → ℂ) (w : EuclideanSpace ℂ (Fin N)) : ℝ :=
  ‖h ⬝ᵥ (w : Fin N → ℂ)‖ ^ 2

/-- Definitional unfolding of `beamGain`. -/
theorem beamGain_def {N : ℕ} (h : Fin N → ℂ) (w : EuclideanSpace ℂ (Fin N)) :
    beamGain h w = ‖h ⬝ᵥ (w : Fin N → ℂ)‖ ^ 2 := rfl

/-- Beamforming power gain is nonnegative. -/
theorem beamGain_nonneg {N : ℕ} (h : Fin N → ℂ) (w : EuclideanSpace ℂ (Fin N)) :
    0 ≤ beamGain h w := sq_nonneg _

/-- Cauchy–Schwarz bound on `beamGain`:
$|\mathbf{h}\mathbf{w}|^2 \le (\sum_n |h_n|^2)\|\mathbf{w}\|^2$. -/
theorem beamGain_le_sum_normSq_mul_normSq {N : ℕ} (h : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) :
    beamGain h w ≤ (∑ n : Fin N, ‖h n‖ ^ 2) * ‖w‖ ^ 2 := by
  let hStar : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (fun n ↦ star (h n))
  have hdot : h ⬝ᵥ (w : Fin N → ℂ) = inner ℂ hStar w := by
    simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change h n * w n = w n * star (star (h n))
    rw [star_star, mul_comm]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) hStar w
  have hnormSq : ‖hStar‖ ^ 2 = ∑ n : Fin N, ‖h n‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq (𝕜 := ℂ)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change ‖star (h n)‖ ^ 2 = ‖h n‖ ^ 2
    rw [norm_star]
  calc
    beamGain h w = ‖inner ℂ hStar w‖ ^ 2 := by rw [beamGain_def, hdot]
    _ ≤ (‖hStar‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    _ = ‖hStar‖ ^ 2 * ‖w‖ ^ 2 := mul_pow _ _ _
    _ = (∑ n : Fin N, ‖h n‖ ^ 2) * ‖w‖ ^ 2 := by rw [hnormSq]

/-- Steering-vector gain is bounded by `N * ‖w‖^2`. -/
theorem beamGain_steeringVec_le {N : ℕ} (lam theta : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (w : EuclideanSpace ℂ (Fin N)) :
    beamGain (steeringVec lam theta x) w ≤ (N : ℝ) * ‖w‖ ^ 2 := by
  simpa only [sum_normSq_steeringVec] using
    beamGain_le_sum_normSq_mul_normSq (steeringVec lam theta x) w

/-- Main-channel gain is bounded by `beta0 * N * ‖w‖^2` for `0 ≤ beta0`. -/
theorem beamGain_mainChannel_le {N : ℕ} {beta0 : ℝ} (hb0 : 0 ≤ beta0) (lam theta0 : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (w : EuclideanSpace ℂ (Fin N)) :
    beamGain (mainChannel beta0 lam theta0 x) w ≤ beta0 * (N : ℝ) * ‖w‖ ^ 2 := by
  simpa only [sum_normSq_mainChannel hb0] using
    beamGain_le_sum_normSq_mul_normSq (mainChannel beta0 lam theta0 x) w

/-- Receiving SNR at Bob: $\gamma_0(\mathbf{w},\mathbf{x}) = P_a |\mathbf{h}_0(\mathbf{x})
\mathbf{w}|^2 / \sigma^2$ (Eq. (5)). -/
def mainSNR {N : ℕ} (Pa sigmaSq beta0 lam theta0 : ℝ) (w : EuclideanSpace ℂ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Pa * beamGain (mainChannel beta0 lam theta0 x) w / sigmaSq

/-- Effective receiving SNR of $M$ colluding eavesdroppers (Eq. (7)):
$\gamma_e(\mathbf{w}, \mathbf{x}) = P_a \sum_{i=1}^M |\mathbf{h}_i(\mathbf{x})\mathbf{w}|^2 /
\sigma^2$. -/
def wiretapSNR {N M : ℕ} (Pa sigmaSq : ℝ) (hWire : Fin M → Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) : ℝ :=
  Pa * (∑ i : Fin M, beamGain (hWire i) w) / sigmaSq

/-- Main/wiretap channel capacity $\log_2(1 + \gamma)$ in bits/s/Hz (Eq. (8)). -/
def channelCapacity (snr : ℝ) : ℝ :=
  Real.logb 2 (1 + snr)

/-- Instantaneous secrecy rate $C_s = (C_m - C_e)^+ = \max(C_m - C_e, 0)$ (Section II-B). -/
def secrecyRate (Cm Ce : ℝ) : ℝ :=
  max (Cm - Ce) 0

/-- Secrecy outage threshold for the wiretap sum $\sum_{i=1}^M |\mathbf{h}_i(\mathbf{x})
\mathbf{w}|^2$ (RHS of Eq. (9)). -/
def outageThreshold {N : ℕ} (Pa sigmaSq Rs beta0 lam theta0 : ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (sigmaSq / Pa) *
    (Pa * beamGain (mainChannel beta0 lam theta0 x) w / (sigmaSq * (2 : ℝ) ^ Rs) +
      1 / (2 : ℝ) ^ Rs - 1)

/-- Definitional unfolding of `outageThreshold`. -/
theorem outageThreshold_def {N : ℕ} (Pa sigmaSq Rs beta0 lam theta0 : ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x =
      (sigmaSq / Pa) *
        (Pa * beamGain (mainChannel beta0 lam theta0 x) w / (sigmaSq * (2 : ℝ) ^ Rs) +
          1 / (2 : ℝ) ^ Rs - 1) := rfl

/-- Exact secrecy outage event equivalence (Eq. (9)): for $P_a > 0$, $\sigma^2 > 0$, and
$R_s \ge 0$, $C_s \le R_s \iff C_e \ge C_m - R_s \iff
\sum_i |\mathbf{h}_i\mathbf{w}|^2 \ge \theta_{\mathrm{th}}$. -/
theorem secrecyRate_le_iff_sum_wiretapGain_ge {N M : ℕ} {Pa sigmaSq Rs : ℝ}
    (hPa : 0 < Pa) (hsig : 0 < sigmaSq) (hRs : 0 ≤ Rs) (beta0 lam theta0 : ℝ)
    (hWire : Fin M → Fin N → ℂ) (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    secrecyRate (channelCapacity (mainSNR Pa sigmaSq beta0 lam theta0 w x))
        (channelCapacity (wiretapSNR Pa sigmaSq hWire w)) ≤ Rs ↔
      outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x ≤
        ∑ i : Fin M, beamGain (hWire i) w := by
  have h1m : 0 < 1 + mainSNR Pa sigmaSq beta0 lam theta0 w x := by
    have : 0 ≤ mainSNR Pa sigmaSq beta0 lam theta0 w x :=
      div_nonneg (mul_nonneg hPa.le (beamGain_nonneg _ _)) hsig.le
    linarith
  have h1e : 0 < 1 + wiretapSNR Pa sigmaSq hWire w := by
    have : 0 ≤ wiretapSNR Pa sigmaSq hWire w :=
      div_nonneg (mul_nonneg hPa.le (Finset.sum_nonneg fun _ _ ↦ beamGain_nonneg _ _)) hsig.le
    linarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Rs := Real.rpow_pos_of_pos two_pos Rs
  have hlog2 : Real.logb 2 ((2 : ℝ) ^ Rs) = Rs := by
    rw [Real.logb_rpow two_pos (by norm_num : (2 : ℝ) ≠ 1)]
  rw [secrecyRate, max_le_iff, and_iff_left hRs, sub_le_iff_le_add]
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiff : channelCapacity (mainSNR Pa sigmaSq beta0 lam theta0 w x) ≤
      Rs + channelCapacity (wiretapSNR Pa sigmaSq hWire w) ↔
      (1 + mainSNR Pa sigmaSq beta0 lam theta0 w x) / (2 : ℝ) ^ Rs ≤
        1 + wiretapSNR Pa sigmaSq hWire w := by
    simp only [channelCapacity]
    conv_lhs => rw [← hlog2]
    rw [← Real.logb_mul h2pos.ne' h1e.ne', Real.logb, Real.logb,
      div_le_div_iff_of_pos_right hlog2pos, Real.log_le_log_iff h1m (mul_pos h2pos h1e),
      ← div_le_iff₀' h2pos]
  rw [hdiff]
  constructor <;> intro h
  · rw [outageThreshold]
    have h1 : (1 + mainSNR Pa sigmaSq beta0 lam theta0 w x) / (2 : ℝ) ^ Rs - 1 ≤
        wiretapSNR Pa sigmaSq hWire w := sub_le_iff_le_add'.mpr h
    have h2 : (sigmaSq / Pa) *
        ((1 + mainSNR Pa sigmaSq beta0 lam theta0 w x) / (2 : ℝ) ^ Rs - 1) ≤
        (sigmaSq / Pa) * wiretapSNR Pa sigmaSq hWire w :=
      mul_le_mul_of_nonneg_left h1 (div_nonneg hsig.le hPa.le)
    have hrhs : (sigmaSq / Pa) * wiretapSNR Pa sigmaSq hWire w =
        ∑ i : Fin M, beamGain (hWire i) w := by
      rw [wiretapSNR]
      field_simp [hPa.ne', hsig.ne']
    have hlhs : (sigmaSq / Pa) *
        ((1 + mainSNR Pa sigmaSq beta0 lam theta0 w x) / (2 : ℝ) ^ Rs - 1) =
        (sigmaSq / Pa) *
          (Pa * beamGain (mainChannel beta0 lam theta0 x) w / (sigmaSq * (2 : ℝ) ^ Rs) +
            1 / (2 : ℝ) ^ Rs - 1) := by
      rw [mainSNR]
      field_simp [hPa.ne', hsig.ne', h2pos.ne']
      ring
    linarith [h2, hrhs, hlhs]
  · rw [outageThreshold] at h
    have h1 : (Pa / sigmaSq) * ((sigmaSq / Pa) *
        (Pa * beamGain (mainChannel beta0 lam theta0 x) w / (sigmaSq * (2 : ℝ) ^ Rs) +
          1 / (2 : ℝ) ^ Rs - 1)) ≤
        (Pa / sigmaSq) * ∑ i : Fin M, beamGain (hWire i) w :=
      mul_le_mul_of_nonneg_left h (div_nonneg hPa.le hsig.le)
    have hrhs : (Pa / sigmaSq) * ∑ i : Fin M, beamGain (hWire i) w =
        wiretapSNR Pa sigmaSq hWire w := by
      rw [wiretapSNR]
      field_simp [hPa.ne', hsig.ne']
    have hlhs : (Pa / sigmaSq) * ((sigmaSq / Pa) *
        (Pa * beamGain (mainChannel beta0 lam theta0 x) w / (sigmaSq * (2 : ℝ) ^ Rs) +
          1 / (2 : ℝ) ^ Rs - 1)) =
        (1 + mainSNR Pa sigmaSq beta0 lam theta0 w x) / (2 : ℝ) ^ Rs - 1 := by
      rw [mainSNR]
      field_simp [hPa.ne', hsig.ne', h2pos.ne']
      ring
    linarith [h1, hrhs, hlhs]

/-! ### Moving region C and antenna separation guarantees (Eq. (10c), Eq. (11)) -/

/-- Lower endpoint $F_i$ of the $i$-th antenna's partitioned movement interval (0-indexed version of
Eq. (11)). -/
def movingLower {N : ℕ} (L dMin : ℝ) (i : Fin N) : ℝ :=
  (L - ((N : ℝ) - 1) * dMin) / (N : ℝ) * (i : ℝ) + (i : ℝ) * dMin

/-- Upper endpoint $G_i$ of the $i$-th antenna's partitioned movement interval (0-indexed version of
Eq. (11)). -/
def movingUpper {N : ℕ} (L dMin : ℝ) (i : Fin N) : ℝ :=
  (L - ((N : ℝ) - 1) * dMin) / (N : ℝ) * ((i : ℝ) + 1) + (i : ℝ) * dMin

/-- Definitional unfolding of `movingLower`. -/
theorem movingLower_def {N : ℕ} (L dMin : ℝ) (i : Fin N) :
    movingLower L dMin i =
      (L - ((N : ℝ) - 1) * dMin) / (N : ℝ) * (i : ℝ) + (i : ℝ) * dMin := rfl

/-- Definitional unfolding of `movingUpper`. -/
theorem movingUpper_def {N : ℕ} (L dMin : ℝ) (i : Fin N) :
    movingUpper L dMin i =
      (L - ((N : ℝ) - 1) * dMin) / (N : ℝ) * ((i : ℝ) + 1) + (i : ℝ) * dMin := rfl

/-- The first antenna's lower boundary is `0`. -/
@[simp]
theorem movingLower_zero {N : ℕ} [NeZero N] (L dMin : ℝ) :
    movingLower L dMin (0 : Fin N) = 0 := by
  simp [movingLower]

/-- The last antenna's upper boundary equals the total movement span `L`. -/
@[simp]
theorem movingUpper_last {N : ℕ} (hN : 0 < N) (L dMin : ℝ) :
    movingUpper L dMin ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ = L := by
  simp only [movingUpper]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := Nat.cast_pred hN
  rw [hcast]
  field_simp [hN0]
  ring

/-- Each antenna's interval width equals `(L - (N - 1) * dMin) / N`. -/
theorem movingUpper_sub_movingLower {N : ℕ} (L dMin : ℝ) (i : Fin N) :
    movingUpper L dMin i - movingLower L dMin i = (L - ((N : ℝ) - 1) * dMin) / (N : ℝ) := by
  simp only [movingUpper, movingLower]
  ring

/-- Consecutive intervals are separated by exact gap `dMin`: `F_{i+1} - G_i = dMin`. -/
theorem movingLower_succ_sub_movingUpper {N : ℕ} (L dMin : ℝ) (i : Fin N)
    (hi : (i : ℕ) + 1 < N) :
    movingLower L dMin ⟨(i : ℕ) + 1, hi⟩ - movingUpper L dMin i = dMin := by
  simp only [movingLower, movingUpper, Nat.cast_add, Nat.cast_one]
  ring

/-- Every lower endpoint is at most the corresponding upper endpoint when `(N - 1) * dMin ≤ L`. -/
theorem movingLower_le_movingUpper {N : ℕ} (L dMin : ℝ) (hL : ((N : ℝ) - 1) * dMin ≤ L)
    (i : Fin N) : movingLower L dMin i ≤ movingUpper L dMin i := by
  rw [← sub_nonneg, movingUpper_sub_movingLower]
  exact div_nonneg (sub_nonneg.mpr hL) (Nat.cast_nonneg N)

/-- Strict inequality $F_i < G_i$ when `(N - 1) * dMin < L` and `0 < N`. -/
theorem movingLower_lt_movingUpper {N : ℕ} (hN : 0 < N) {L dMin : ℝ}
    (hL : ((N : ℝ) - 1) * dMin < L) (i : Fin N) :
    movingLower L dMin i < movingUpper L dMin i := by
  rw [← sub_pos, movingUpper_sub_movingLower]
  exact div_pos (sub_pos.mpr hL) (Nat.cast_pos.mpr hN)

/-- Feasible moving region $\mathcal{C} = \prod_{i=1}^N [F_i, G_i]$ instantiated on
`Optimization.boxSet`. -/
def movingRegion {N : ℕ} (L dMin : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  Optimization.boxSet (movingLower L dMin) (movingUpper L dMin)

/-- Definitional unfolding of `movingRegion`. -/
theorem movingRegion_def {N : ℕ} (L dMin : ℝ) :
    movingRegion (N := N) L dMin = Optimization.boxSet (movingLower L dMin) (movingUpper L dMin) :=
  rfl

/-- Membership characterization for `movingRegion`. -/
@[simp, grind =]
theorem mem_movingRegion_iff {N : ℕ} {L dMin : ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ movingRegion L dMin ↔
      ∀ i : Fin N, movingLower L dMin i ≤ x i ∧ x i ≤ movingUpper L dMin i :=
  Optimization.mem_boxSet_iff

/-- `movingRegion` is nonempty whenever `(N - 1) * dMin ≤ L`. -/
theorem movingRegion_nonempty {N : ℕ} {L dMin : ℝ} (hL : ((N : ℝ) - 1) * dMin ≤ L) :
    (movingRegion (N := N) L dMin).Nonempty :=
  Optimization.nonempty_boxSet_iff.mpr (movingLower_le_movingUpper L dMin hL)

/-- `movingRegion` is convex in `EuclideanSpace ℝ (Fin N)`. -/
theorem convex_movingRegion {N : ℕ} (L dMin : ℝ) : Convex ℝ (movingRegion (N := N) L dMin) :=
  Optimization.convex_boxSet _ _

/-- `movingRegion` is closed in `EuclideanSpace ℝ (Fin N)`. -/
theorem isClosed_movingRegion {N : ℕ} (L dMin : ℝ) :
    IsClosed (movingRegion (N := N) L dMin) :=
  Optimization.isClosed_boxSet _ _

/-- `movingRegion` is compact in `EuclideanSpace ℝ (Fin N)`. -/
theorem isCompact_movingRegion {N : ℕ} (L dMin : ℝ) :
    IsCompact (movingRegion (N := N) L dMin) :=
  Optimization.isCompact_boxSet _ _

/-- Separation between endpoints for `i < j`: $F_j - G_i \ge d_{\min}$ whenever
$((N - 1) d_{\min}) \le L$ and $0 \le d_{\min}$. -/
theorem movingUpper_add_dMin_le_movingLower {N : ℕ} {L dMin : ℝ}
    (hL : ((N : ℝ) - 1) * dMin ≤ L) (hd : 0 ≤ dMin) {i j : Fin N} (hij : i < j) :
    movingUpper L dMin i + dMin ≤ movingLower L dMin j := by
  have hspan : 0 ≤ (L - ((N : ℝ) - 1) * dMin) / (N : ℝ) :=
    div_nonneg (sub_nonneg.mpr hL) (Nat.cast_nonneg N)
  have hji : ((i : ℕ) : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
  simp only [movingUpper, movingLower]
  nlinarith

/-- Any configuration `x ∈ movingRegion L dMin` satisfies $0 \le x_i \le L$ for all `i`,
assuming `(N - 1) * dMin ≤ L` and `0 ≤ dMin`. -/
theorem mem_movingRegion_bounds {N : ℕ} {L dMin : ℝ} (hL : ((N : ℝ) - 1) * dMin ≤ L)
    (hd : 0 ≤ dMin) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ movingRegion L dMin) (i : Fin N) :
    0 ≤ x i ∧ x i ≤ L := by
  have hN : 0 < N := Fin.pos i
  have hspan : 0 ≤ (L - ((N : ℝ) - 1) * dMin) / (N : ℝ) :=
    div_nonneg (sub_nonneg.mpr hL) (Nat.cast_nonneg N)
  have hi0 : 0 ≤ movingLower L dMin i := by
    rw [movingLower]
    positivity
  have hilast : movingUpper L dMin i ≤ L := by
    have hle : (i : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_sub_one_of_lt i.isLt
    have hstep : movingUpper L dMin i ≤ movingUpper L dMin ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
      simp only [movingUpper]
      nlinarith
    exact hstep.trans_eq (movingUpper_last hN L dMin)
  exact ⟨hi0.trans (hx i).1, (hx i).2.trans hilast⟩

/-- Any configuration `x ∈ movingRegion L dMin` enforces the coupling-avoidance separation
$|x_i - x_j| \ge d_{\min}$ for all $i \ne j$ whenever $(N - 1) d_{\min} \le L$ and $0 \le d_{\min}$.
-/
theorem min_sep_of_mem_movingRegion {N : ℕ} {L dMin : ℝ} (hL : ((N : ℝ) - 1) * dMin ≤ L)
    (hd : 0 ≤ dMin) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ movingRegion L dMin)
    {i j : Fin N} (hij : i ≠ j) : dMin ≤ |x i - x j| := by
  rcases lt_or_gt_of_ne hij with h | h
  · have hsep := movingUpper_add_dMin_le_movingLower hL hd h
    have hxi := (hx i).2
    have hxj := (hx j).1
    have hle : x i + dMin ≤ x j := by linarith
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self (x j - x i))
  · have hsep := movingUpper_add_dMin_le_movingLower hL hd h
    have hxj := (hx j).2
    have hxi := (hx i).1
    have hle : x j + dMin ≤ x i := by linarith
    exact le_trans (by linarith) (le_abs_self (x i - x j))

/-! ### Rician-to-Nakagami parameters and Gamma-approximated outage probability -/

/-- Total power $\widetilde{Z}_i = \frac{K_i \beta_i}{K_i + 1}|\overline{\mathbf{h}}_i(\mathbf{x})
\mathbf{w}|^2 + \frac{\beta_i}{K_i + 1}$ of the $i$-th wiretap channel (Eq. (13)). -/
def eavesTotalPower {N M : ℕ} (K beta : Fin M → ℝ) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) (i : Fin M) : ℝ :=
  beta i / (K i + 1) * (K i * beamGain (steeringVec lam (theta i) x) w + 1)

/-- Definitional unfolding of `eavesTotalPower`. -/
theorem eavesTotalPower_def {N M : ℕ} (K beta : Fin M → ℝ) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) (i : Fin M) :
    eavesTotalPower K beta lam theta w x i =
      beta i / (K i + 1) * (K i * beamGain (steeringVec lam (theta i) x) w + 1) := rfl

/-- Effective Rician K-factor $\widetilde{K}_i = K_i |\overline{\mathbf{h}}_i(\mathbf{x})
\mathbf{w}|^2$ (Eq. (13)). -/
def eavesEffectiveK {N M : ℕ} (K : Fin M → ℝ) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) (i : Fin M) : ℝ :=
  K i * beamGain (steeringVec lam (theta i) x) w

/-- Nakagami fading parameter $\widetilde{m}_i = (\widetilde{K}_i + 1)^2 / (2\widetilde{K}_i + 1)$
(Section III-A). -/
def nakagamiShape {N M : ℕ} (K : Fin M → ℝ) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) (i : Fin M) : ℝ :=
  (eavesEffectiveK K lam theta w x i + 1) ^ 2 /
    (2 * eavesEffectiveK K lam theta w x i + 1)

/-- Variance identity $\widetilde{Z}_i^2 / \widetilde{m}_i = \left(\frac{\beta_i}{K_i+1}\right)^2
(2 K_i |\overline{\mathbf{h}}_i(\mathbf{x})\mathbf{w}|^2 + 1)$ for `0 ≤ K i`. -/
theorem eavesTotalPower_sq_div_nakagamiShape {N M : ℕ} {K : Fin M → ℝ} (hK : ∀ i, 0 ≤ K i)
    (beta : Fin M → ℝ) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) (i : Fin M) :
    eavesTotalPower K beta lam theta w x i ^ 2 / nakagamiShape K lam theta w x i =
      (beta i / (K i + 1)) ^ 2 * (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1) := by
  simp only [eavesTotalPower, nakagamiShape, eavesEffectiveK]
  have hKi : 0 ≤ K i * beamGain (steeringVec lam (theta i) x) w :=
    mul_nonneg (hK i) (beamGain_nonneg _ _)
  have h1 : K i * beamGain (steeringVec lam (theta i) x) w + 1 ≠ 0 := by positivity
  have h2 : 2 * (K i * beamGain (steeringVec lam (theta i) x) w) + 1 ≠ 0 := by positivity
  field_simp [h1, h2]

/-- Gamma shape parameter $f_1(\mathbf{w}, \mathbf{x})$ from the Laguerre moment matching
(Eq. (19)). -/
def gammaShape {N M : ℕ} (K beta : Fin M → ℝ) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (∑ i : Fin M, eavesTotalPower K beta lam theta w x i) ^ 2 /
    (∑ i : Fin M, (beta i / (K i + 1)) ^ 2 *
      (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1))

/-- Definitional unfolding of `gammaShape`. -/
theorem gammaShape_def {N M : ℕ} (K beta : Fin M → ℝ) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    gammaShape K beta lam theta w x =
      (∑ i : Fin M, eavesTotalPower K beta lam theta w x i) ^ 2 /
        (∑ i : Fin M, (beta i / (K i + 1)) ^ 2 *
          (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1)) := rfl

/-- Gamma scale-normalized argument $f_2(\mathbf{w}, \mathbf{x})$ from Eq. (19). -/
def gammaArg {N M : ℕ} (Pa sigmaSq Rs beta0 theta0 lam : ℝ) (K beta : Fin M → ℝ)
    (theta : Fin M → ℝ) (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (∑ i : Fin M, eavesTotalPower K beta lam theta w x i) /
    (∑ i : Fin M, (beta i / (K i + 1)) ^ 2 *
      (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1)) *
    outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x

/-- Definitional unfolding of `gammaArg`. -/
theorem gammaArg_def {N M : ℕ} (Pa sigmaSq Rs beta0 theta0 lam : ℝ) (K beta : Fin M → ℝ)
    (theta : Fin M → ℝ) (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta w x =
      (∑ i : Fin M, eavesTotalPower K beta lam theta w x i) /
        (∑ i : Fin M, (beta i / (K i + 1)) ^ 2 *
          (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1)) *
        outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x := rfl

/-- Approximate secrecy outage probability $\mathrm{P}_{\mathrm{out}}(\mathbf{w},\mathbf{x})
= 1 - \gamma(f_1(\mathbf{w},\mathbf{x}), f_2(\mathbf{w},\mathbf{x}))$ via `TauCeti.regularizedGamma`
(Eq. (19)). -/
def approxOutageProb {N M : ℕ} (Pa sigmaSq Rs beta0 theta0 lam : ℝ) (K beta : Fin M → ℝ)
    (theta : Fin M → ℝ) (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  1 - TauCeti.regularizedGamma
    (gammaShape K beta lam theta w x)
    (gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta w x)

/-- Unfolding lemma for `approxOutageProb`. -/
theorem approxOutageProb_def {N M : ℕ} (Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (K beta : Fin M → ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    approxOutageProb Pa sigmaSq Rs beta0 theta0 lam K beta theta w x =
      1 - TauCeti.regularizedGamma
        (gammaShape K beta lam theta w x)
        (gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta w x) := rfl

/-- The Gamma variance denominator $\sum_i (\frac{\beta_i}{K_i+1})^2 (2 K_i |\overline{\mathbf{h}}_i
\mathbf{w}|^2 + 1)$ is strictly positive for $1 \le M$, $\beta_i > 0$, $K_i \ge 0$. -/
theorem gammaDenom_pos {N M : ℕ} (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    0 < ∑ i : Fin M, (beta i / (K i + 1)) ^ 2 *
      (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  have h1 : 0 < beta i / (K i + 1) := div_pos (hb i) (by linarith [hK i])
  have h2 : 0 < 2 * K i * beamGain (steeringVec lam (theta i) x) w + 1 := by
    have : 0 ≤ K i * beamGain (steeringVec lam (theta i) x) w :=
      mul_nonneg (hK i) (beamGain_nonneg _ _)
    linarith
  exact mul_pos (sq_pos_of_pos h1) h2

/-- Remark 2 (Eq. (26)): for $M \ge 2$ eavesdroppers with $\beta_i > 0$ and $K_i \ge 0$,
$f_1(\mathbf{w}, \mathbf{x}) > 1$ for every $(\mathbf{w}, \mathbf{x})$. -/
theorem one_lt_gammaShape {N M : ℕ} (hM : 2 ≤ M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    1 < gammaShape K beta lam theta w x := by
  rw [gammaShape]
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) hM
  have hden : 0 < ∑ i : Fin M, (beta i / (K i + 1)) ^ 2 *
      (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1) :=
    gammaDenom_pos hMpos hK hb lam theta w x
  rw [one_lt_div hden]
  let a : Fin M → ℝ := fun i ↦ eavesTotalPower K beta lam theta w x i
  have ha_pos : ∀ i : Fin M, 0 < a i := fun i ↦ by
    have h1 : 0 < beta i / (K i + 1) := div_pos (hb i) (by linarith [hK i])
    have h2 : 0 < K i * beamGain (steeringVec lam (theta i) x) w + 1 := by
      have : 0 ≤ K i * beamGain (steeringVec lam (theta i) x) w :=
        mul_nonneg (hK i) (beamGain_nonneg _ _)
      linarith
    exact mul_pos h1 h2
  have hsq_step : ∑ i : Fin M, a i ^ 2 < (∑ i : Fin M, a i) ^ 2 := by
    let i0 : Fin M := ⟨0, hMpos⟩
    let i1 : Fin M := ⟨1, lt_of_lt_of_le (by norm_num) hM⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hexp : (∑ i : Fin M, a i) ^ 2 =
        ∑ i : Fin M, a i ^ 2 + ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, a i * a j := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ a i * a j) (Finset.mem_univ i), sq]
    have hcross : 0 < ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, a i * a j := by
      refine lt_of_lt_of_le (mul_pos (ha_pos i0) (ha_pos i1)) ?_
      have hterm : a i0 * a i1 ≤ ∑ j ∈ Finset.univ.erase i0, a i0 * a j :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (ha_pos i0).le (ha_pos j).le)
          (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)
      exact hterm.trans (Finset.single_le_sum
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha_pos i).le (ha_pos j).le)
        (Finset.mem_univ i0))
    linarith
  have hmid : ∑ i : Fin M, (beta i / (K i + 1)) ^ 2 *
        (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1) ≤
      ∑ i : Fin M, a i ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [a, eavesTotalPower, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hu : 0 ≤ K i * beamGain (steeringVec lam (theta i) x) w :=
      mul_nonneg (hK i) (beamGain_nonneg _ _)
    nlinarith [sq_nonneg (K i * beamGain (steeringVec lam (theta i) x) w)]
  exact lt_of_le_of_lt hmid hsq_step

/-- For $1 \le M$ eavesdroppers with $\beta_i > 0$ and $K_i \ge 0$, $f_1(\mathbf{w}, \mathbf{x})
\ge 1$ (always positive). -/
theorem one_le_gammaShape {N M : ℕ} (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    1 ≤ gammaShape K beta lam theta w x := by
  rw [gammaShape]
  have hden := gammaDenom_pos hM hK hb lam theta w x
  rw [le_div_iff₀ hden, one_mul]
  let a : Fin M → ℝ := fun i ↦ eavesTotalPower K beta lam theta w x i
  have ha_nonneg : ∀ i, 0 ≤ a i := fun i ↦ mul_nonneg
    (div_nonneg (hb i).le (by linarith [hK i]))
    (by linarith [mul_nonneg (hK i) (beamGain_nonneg (steeringVec lam (theta i) x) w)])
  have hsq : ∑ i : Fin M, a i ^ 2 ≤ (∑ i : Fin M, a i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [sq]
    exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (ha_nonneg i) (ha_nonneg j))
      (Finset.mem_univ i)
  refine le_trans ?_ hsq
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [a, eavesTotalPower, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  nlinarith [sq_nonneg (K i * beamGain (steeringVec lam (theta i) x) w)]

/-- Positivity of `gammaShape` for $1 \le M$, $\beta_i > 0$, $K_i \ge 0$. -/
theorem gammaShape_pos {N M : ℕ} (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    0 < gammaShape K beta lam theta w x :=
  lt_of_lt_of_le zero_lt_one (one_le_gammaShape hM hK hb lam theta w x)

end Papers.arxiv_2404_03395

end

end
