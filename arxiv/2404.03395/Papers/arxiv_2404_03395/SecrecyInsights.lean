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

public import Papers.arxiv_2404_03395.SystemModel

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Secrecy Outage Insights, Problem (P2), and Zero-Forcing Asymptotics

Formalizes Section III-B (Insights 1–3 and Problem (P2)) of `arXiv:2404.03395v1`
(*Movable Antennas-Assisted Secure Transmission Without Eavesdroppers' Instantaneous CSI*).

## Main declarations

- `Papers.arxiv_2404_03395.gammaScaleFactor`, `gammaArgLimit`: moment-matching ratio and
  high-power limit of $f_2(\mathbf{w}, \mathbf{x})$ (Eqs. (20)–(21)).
- `Papers.arxiv_2404_03395.strictMonoOn_gammaArg_power`, `antitoneOn_approxOutageProb_power`,
  `strictAntiOn_approxOutageProb_power`, `tendsto_approxOutageProb_atTop_power`,
  `approxOutageProb_power_budget_le`: Insight 1 monotonicity, $P_a \to \infty$ limit, and
  full-budget optimality $P = P_a$.
- `Papers.arxiv_2404_03395.gammaShape_eq_of_K_eq_zero`, `gammaArg_eq_of_K_eq_zero`,
  `approxOutageProb_le_iff_beamGain_le_of_K_eq_zero`, `mrtBeamformer`,
  `mrtBeamformer_solves_P2`: Insight 2 Rayleigh-fading simplification ($K_i = 0$), reduction to
  (P2), and global MRT optimality for arbitrary $\mathbf{x} \in \mathcal{C}$.
- `Papers.arxiv_2404_03395.steeringEvalMap`, `exists_unit_orthogonal_steeringVec`,
  `not_secrecyRate_le_of_orthogonal_los`, `tendsto_approxOutageProb_atTop_uniformK`: Insight 3
  ZF existence ($N \ge M + 1$), LoS zero outage, and high-$K$ limit
  $\mathrm{P}_{\mathrm{out}} \to 0$.
- `Papers.arxiv_2404_03395.insight3_nonvacuity_witness`: concrete `N = 3, M = 2` witness
  verifying joint non-vacuity of Insight 3 and strict Insight 1 hypotheses.

## Source correspondence

- `sourcefile_two_column_revised_v1.tex` (`arXiv:2404.03395v1`):
  Section III-B, Insights 1–3 and Problem (P2), Eqs. (20)–(22) (lines 358–401).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_03395

open Real Set Filter
open scoped BigOperators Topology ComplexOrder

private theorem eavesTotalPower_eq {N M : ℕ} (K beta : Fin M → ℝ) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) (i : Fin M) :
    eavesTotalPower K beta lam theta w x i =
      beta i / (K i + 1) * (K i * beamGain (steeringVec lam (theta i) x) w + 1) := rfl

private theorem gammaShape_eq {N M : ℕ} (K beta : Fin M → ℝ) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    gammaShape K beta lam theta w x = (∑ i : Fin M, eavesTotalPower K beta lam theta w x i) ^ 2 /
      (∑ i : Fin M, (beta i / (K i + 1)) ^ 2 *
        (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1)) := rfl

private theorem gammaArg_eq {N M : ℕ} (Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (K beta theta : Fin M → ℝ) (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta w x =
      (∑ i : Fin M, eavesTotalPower K beta lam theta w x i) /
        (∑ i : Fin M, (beta i / (K i + 1)) ^ 2 *
          (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1)) *
        outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x := rfl

private theorem outageThreshold_eq {N : ℕ} (Pa sigmaSq Rs beta0 lam theta0 : ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x = (sigmaSq / Pa) *
      (Pa * beamGain (mainChannel beta0 lam theta0 x) w / (sigmaSq * (2 : ℝ) ^ Rs) +
        1 / (2 : ℝ) ^ Rs - 1) := rfl

/-! ### Insight 1: Power monotonicity and high-power convergence -/

/-- Ratio $\sum_i \widetilde{Z}_i / \sum_i (\widetilde{Z}_i^2 / \widetilde{m}_i)$ in
`gammaShape` and `gammaArg`. -/
def gammaScaleFactor {N M : ℕ} (K beta : Fin M → ℝ) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (∑ i : Fin M, eavesTotalPower K beta lam theta w x i) /
    (∑ i : Fin M, (beta i / (K i + 1)) ^ 2 *
      (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1))

/-- Definitional expansion of `gammaScaleFactor`. -/
theorem gammaScaleFactor_def {N M : ℕ} (K beta : Fin M → ℝ) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    gammaScaleFactor K beta lam theta w x =
      (∑ i : Fin M, eavesTotalPower K beta lam theta w x i) /
        (∑ i : Fin M, (beta i / (K i + 1)) ^ 2 *
          (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1)) := rfl

/-- `gammaScaleFactor` is positive for $M \ge 1$, $K_i \ge 0$, $\beta_i > 0$. -/
theorem gammaScaleFactor_pos {N M : ℕ} (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    0 < gammaScaleFactor K beta lam theta w x := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  refine div_pos (Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty)
    (gammaDenom_pos hM hK hb lam theta w x)
  rw [eavesTotalPower_eq]
  exact mul_pos (div_pos (hb i) (by linarith [hK i]))
    (by linarith [mul_nonneg (hK i) (beamGain_nonneg (steeringVec lam (theta i) x) w)])

/-- High-power asymptotic limit of `gammaArg` as $P_a \to \infty$ (Eq. (21)). -/
def gammaArgLimit {N M : ℕ} (Rs beta0 theta0 lam : ℝ) (K beta : Fin M → ℝ)
    (theta : Fin M → ℝ) (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  gammaScaleFactor K beta lam theta w x *
    (beamGain (mainChannel beta0 lam theta0 x) w / (2 : ℝ) ^ Rs)

/-- Definitional expansion of `gammaArgLimit`. -/
theorem gammaArgLimit_def {N M : ℕ} (Rs beta0 theta0 lam : ℝ) (K beta : Fin M → ℝ)
    (theta : Fin M → ℝ) (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    gammaArgLimit Rs beta0 theta0 lam K beta theta w x = gammaScaleFactor K beta lam theta w x *
      (beamGain (mainChannel beta0 lam theta0 x) w / (2 : ℝ) ^ Rs) := rfl

/-- Decomposition of `outageThreshold` into $P_a$-independent and $\sigma^2 / P_a$ terms. -/
theorem outageThreshold_eq_add {N : ℕ} {Pa sigmaSq : ℝ} (hPa : Pa ≠ 0) (hsig : sigmaSq ≠ 0)
    (Rs beta0 lam theta0 : ℝ) (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x =
      beamGain (mainChannel beta0 lam theta0 x) w / (2 : ℝ) ^ Rs +
        (sigmaSq / Pa) * (1 / (2 : ℝ) ^ Rs - 1) := by
  have h2 : (2 : ℝ) ^ Rs ≠ 0 := (Real.rpow_pos_of_pos two_pos Rs).ne'
  rw [outageThreshold_eq]; field_simp [hPa, hsig, h2]; ring

/-- Decomposition of $f_2(\mathbf{w}, \mathbf{x})$ (Eq. (20)); `gammaShape` is independent of
$P_a$. -/
theorem gammaArg_eq_gammaArgLimit_add {N M : ℕ} {Pa sigmaSq : ℝ} (hPa : Pa ≠ 0)
    (hsig : sigmaSq ≠ 0) (Rs beta0 theta0 lam : ℝ) (K beta theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta w x =
      gammaArgLimit Rs beta0 theta0 lam K beta theta w x +
        gammaScaleFactor K beta lam theta w x * ((sigmaSq / Pa) * (1 / (2 : ℝ) ^ Rs - 1)) := by
  rw [gammaArg_eq, ← gammaScaleFactor_def, outageThreshold_eq_add hPa hsig, gammaArgLimit_def]
  ring

/-- For $R_s > 0$, `Pa ↦ gammaArg Pa ...` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_gammaArg_power {N M : ℕ} {sigmaSq Rs : ℝ} (hsig : 0 < sigmaSq)
    (hRs : 0 < Rs) (hM : 0 < M) {K beta : Fin M → ℝ} (hK : ∀ i, 0 ≤ K i)
    (hb : ∀ i, 0 < beta i) (beta0 theta0 lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    StrictMonoOn (fun Pa ↦ gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta w x)
      (Set.Ioi 0) := fun p hp q hq hpq ↦ by
  dsimp only
  rw [gammaArg_eq_gammaArgLimit_add (ne_of_gt hp) hsig.ne',
    gammaArg_eq_gammaArgLimit_add (ne_of_gt hq) hsig.ne']
  have h1 : (1 : ℝ) < (2 : ℝ) ^ Rs := Real.one_lt_rpow (by norm_num) hRs
  have hneg : 0 < -(1 / (2 : ℝ) ^ Rs - 1) := by
    linarith [(div_lt_one (Real.rpow_pos_of_pos two_pos Rs)).mpr h1]
  have hmul := mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hsig hp hpq) hneg
  linarith [mul_lt_mul_of_pos_left (by linarith :
    (sigmaSq / p) * (1 / (2 : ℝ) ^ Rs - 1) < (sigmaSq / q) * (1 / (2 : ℝ) ^ Rs - 1))
    (gammaScaleFactor_pos hM hK hb lam theta w x)]

/-- For $R_s \ge 0$, `Pa ↦ gammaArg Pa ...` is monotonically increasing on `(0, ∞)`. -/
theorem monotoneOn_gammaArg_power {N M : ℕ} {sigmaSq Rs : ℝ} (hsig : 0 < sigmaSq)
    (hRs : 0 ≤ Rs) (hM : 0 < M) {K beta : Fin M → ℝ} (hK : ∀ i, 0 ≤ K i)
    (hb : ∀ i, 0 < beta i) (beta0 theta0 lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    MonotoneOn (fun Pa ↦ gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta w x)
      (Set.Ioi 0) := fun p hp q hq hpq ↦ by
  dsimp only
  rw [gammaArg_eq_gammaArgLimit_add (ne_of_gt hp) hsig.ne',
    gammaArg_eq_gammaArgLimit_add (ne_of_gt hq) hsig.ne']
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ Rs := Real.one_le_rpow (by norm_num) hRs
  have hnonneg : 0 ≤ -(1 / (2 : ℝ) ^ Rs - 1) := by
    linarith [(div_le_one (Real.rpow_pos_of_pos two_pos Rs)).mpr h1]
  have hmul := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hsig.le hp hpq) hnonneg
  linarith [mul_le_mul_of_nonneg_left (by linarith :
    (sigmaSq / p) * (1 / (2 : ℝ) ^ Rs - 1) ≤ (sigmaSq / q) * (1 / (2 : ℝ) ^ Rs - 1))
    (gammaScaleFactor_pos hM hK hb lam theta w x).le]

/-- Insight 1 (monotonicity): $\mathrm{P}_{\mathrm{out}}$ is antitone in $P_a > 0$ for
$R_s \ge 0$. -/
theorem antitoneOn_approxOutageProb_power {N M : ℕ} {sigmaSq Rs : ℝ} (hsig : 0 < sigmaSq)
    (hRs : 0 ≤ Rs) (hM : 0 < M) {K beta : Fin M → ℝ} (hK : ∀ i, 0 ≤ K i)
    (hb : ∀ i, 0 < beta i) (beta0 theta0 lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    AntitoneOn (fun Pa ↦ approxOutageProb Pa sigmaSq Rs beta0 theta0 lam K beta theta w x)
      (Set.Ioi 0) := fun _ hp _ hq hpq ↦ by
  simp only [approxOutageProb_def]
  linarith [TauCeti.regularizedGamma_monotone (gammaShape K beta lam theta w x)
    (monotoneOn_gammaArg_power hsig hRs hM hK hb beta0 theta0 lam theta w x hp hq hpq)]

/-- Insight 1 (strict monotonicity): for $R_s > 0$, $\mathrm{P}_{\mathrm{out}}$ is strictly
decreasing on $\{P_a > 0 \mid f_2(\mathbf{w}, \mathbf{x}) > 0\}$. -/
theorem strictAntiOn_approxOutageProb_power {N M : ℕ} {sigmaSq Rs : ℝ} (hsig : 0 < sigmaSq)
    (hRs : 0 < Rs) (hM : 0 < M) {K beta : Fin M → ℝ} (hK : ∀ i, 0 ≤ K i)
    (hb : ∀ i, 0 < beta i) (beta0 theta0 lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    StrictAntiOn (fun Pa ↦ approxOutageProb Pa sigmaSq Rs beta0 theta0 lam K beta theta w x)
      {Pa ∈ Set.Ioi 0 | 0 < gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta w x} :=
  fun _ hp _ hq hpq ↦ by
    simp only [approxOutageProb_def]
    linarith [TauCeti.strictMonoOn_regularizedGamma (gammaShape_pos hM hK hb lam theta w x)
      (le_of_lt hp.2) (le_of_lt hq.2) (strictMonoOn_gammaArg_power hsig hRs hM hK hb beta0 theta0
      lam theta w x hp.1 hq.1 hpq)]

/-- Full power budget optimality (Section II / Insight 1): $P \le P_a$ gives lower outage at
$P_a$. -/
theorem approxOutageProb_power_budget_le {N M : ℕ} {P Pa sigmaSq Rs : ℝ} (hP : 0 < P)
    (hPPa : P ≤ Pa) (hsig : 0 < sigmaSq) (hRs : 0 ≤ Rs) (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i) (beta0 theta0 lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    approxOutageProb Pa sigmaSq Rs beta0 theta0 lam K beta theta w x ≤
      approxOutageProb P sigmaSq Rs beta0 theta0 lam K beta theta w x :=
  antitoneOn_approxOutageProb_power hsig hRs hM hK hb beta0 theta0 lam theta w x
    hP (lt_of_lt_of_le hP hPPa) hPPa

/-- Convergence of $f_2(\mathbf{w}, \mathbf{x})$ to `gammaArgLimit` as $P_a \to \infty$
(Eq. (21)). -/
theorem tendsto_gammaArg_atTop_power {N M : ℕ} {sigmaSq : ℝ} (hsig : 0 < sigmaSq)
    (Rs beta0 theta0 lam : ℝ) (K beta theta : Fin M → ℝ) (w : EuclideanSpace ℂ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    Tendsto (fun Pa ↦ gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta w x)
      atTop (𝓝 (gammaArgLimit Rs beta0 theta0 lam K beta theta w x)) := by
  let c : ℝ := gammaScaleFactor K beta lam theta w x * (1 / (2 : ℝ) ^ Rs - 1)
  have hlim : Tendsto
      (fun Pa : ℝ ↦ gammaArgLimit Rs beta0 theta0 lam K beta theta w x + c * (sigmaSq / Pa))
      atTop (𝓝 (gammaArgLimit Rs beta0 theta0 lam K beta theta w x)) := by
    simpa [mul_zero, add_zero] using
      (tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_id.const_div_atTop sigmaSq)))
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with Pa hPa
  rw [gammaArg_eq_gammaArgLimit_add hPa hsig.ne']; dsimp only [c]; ring

/-- Insight 1 (high-power limit): $\mathrm{P}_{\mathrm{out}} \to
1 - \gamma(f_1(\mathbf{w}, \mathbf{x}), f_{2,\infty}(\mathbf{w}, \mathbf{x}))$ as
$P_a \to \infty$. -/
theorem tendsto_approxOutageProb_atTop_power {N M : ℕ} {sigmaSq : ℝ} (hsig : 0 < sigmaSq)
    (Rs beta0 theta0 lam : ℝ) (K beta theta : Fin M → ℝ) (w : EuclideanSpace ℂ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    Tendsto (fun Pa ↦ approxOutageProb Pa sigmaSq Rs beta0 theta0 lam K beta theta w x)
      atTop (𝓝 (1 - TauCeti.regularizedGamma (gammaShape K beta lam theta w x)
        (gammaArgLimit Rs beta0 theta0 lam K beta theta w x))) := by
  have hgamma : Tendsto (fun Pa ↦ TauCeti.regularizedGamma (gammaShape K beta lam theta w x)
      (gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta w x)) atTop
      (𝓝 (TauCeti.regularizedGamma (gammaShape K beta lam theta w x)
        (gammaArgLimit Rs beta0 theta0 lam K beta theta w x))) :=
    (TauCeti.continuous_regularizedGamma
      (gammaShape K beta lam theta w x)).continuousAt.tendsto.comp
      (tendsto_gammaArg_atTop_power hsig Rs beta0 theta0 lam K beta theta w x)
  simpa only [approxOutageProb_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub hgamma

/-! ### Insight 2 and Problem (P2): Rayleigh wiretap special case and MRT optimality -/

/-- When $K_i = 0$, $f_1(\mathbf{w}, \mathbf{x}) = (\sum_i \beta_i)^2 / \sum_i \beta_i^2$. -/
theorem gammaShape_eq_of_K_eq_zero {N M : ℕ} {K : Fin M → ℝ} (hK0 : ∀ i, K i = 0)
    (beta : Fin M → ℝ) (lam : ℝ) (theta : Fin M → ℝ) (w : EuclideanSpace ℂ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    gammaShape K beta lam theta w x = (∑ i : Fin M, beta i) ^ 2 / (∑ i : Fin M, beta i ^ 2) := by
  have hz : ∀ i, eavesTotalPower K beta lam theta w x i = beta i := fun i ↦ by
    rw [eavesTotalPower_eq, hK0 i]; norm_num
  rw [gammaShape_eq]; simp_rw [hz, hK0]; norm_num

/-- When $K_i = 0$, $f_2(\mathbf{w}, \mathbf{x}) = (\sum_i \beta_i / \sum_i \beta_i^2) \cdot
\theta_{\mathrm{th}}(\mathbf{w}, \mathbf{x})$. -/
theorem gammaArg_eq_of_K_eq_zero {N M : ℕ} (Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    {K : Fin M → ℝ} (hK0 : ∀ i, K i = 0) (beta theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta w x =
      ((∑ i : Fin M, beta i) / (∑ i : Fin M, beta i ^ 2)) *
        outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x := by
  have hz : ∀ i, eavesTotalPower K beta lam theta w x i = beta i := fun i ↦ by
    rw [eavesTotalPower_eq, hK0 i]; norm_num
  rw [gammaArg_eq]; simp_rw [hz, hK0]; norm_num

/-- Insight 2 simplification of $\mathrm{P}_{\mathrm{out}}$ under Rayleigh fading ($K_i = 0$).
-/
theorem approxOutageProb_eq_of_K_eq_zero {N M : ℕ} (Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    {K : Fin M → ℝ} (hK0 : ∀ i, K i = 0) (beta theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    approxOutageProb Pa sigmaSq Rs beta0 theta0 lam K beta theta w x =
      1 - TauCeti.regularizedGamma ((∑ i : Fin M, beta i) ^ 2 / (∑ i : Fin M, beta i ^ 2))
        (((∑ i : Fin M, beta i) / (∑ i : Fin M, beta i ^ 2)) *
          outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x) := by
  rw [approxOutageProb_def, gammaShape_eq_of_K_eq_zero hK0,
    gammaArg_eq_of_K_eq_zero _ _ _ _ _ _ hK0]

/-- Order equivalence between `outageThreshold` and $|\mathbf{h}_0(\mathbf{x})\mathbf{w}|^2$.
-/
theorem outageThreshold_le_iff_beamGain_le {N : ℕ} {Pa sigmaSq : ℝ} (hPa : 0 < Pa)
    (hsig : 0 < sigmaSq) (Rs beta0 lam theta0 : ℝ) (w w' : EuclideanSpace ℂ (Fin N))
    (x x' : EuclideanSpace ℝ (Fin N)) :
    outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x ≤
        outageThreshold Pa sigmaSq Rs beta0 lam theta0 w' x' ↔
      beamGain (mainChannel beta0 lam theta0 x) w ≤
        beamGain (mainChannel beta0 lam theta0 x') w' := by
  rw [outageThreshold_eq_add hPa.ne' hsig.ne', outageThreshold_eq_add hPa.ne' hsig.ne',
    add_le_add_iff_right]
  exact div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos two_pos Rs)

/-- Insight 2 (monotonic reduction to (P2)): when $K_i = 0$, higher main-channel gain gives
lower outage probability. -/
theorem approxOutageProb_le_of_beamGain_le_of_K_eq_zero {N M : ℕ} {Pa sigmaSq : ℝ}
    (hPa : 0 < Pa) (hsig : 0 < sigmaSq) (Rs beta0 theta0 lam : ℝ) {K beta : Fin M → ℝ}
    (hK0 : ∀ i, K i = 0) (hb : ∀ i, 0 ≤ beta i) (theta : Fin M → ℝ)
    {w w' : EuclideanSpace ℂ (Fin N)} {x x' : EuclideanSpace ℝ (Fin N)}
    (hle : beamGain (mainChannel beta0 lam theta0 x) w ≤
      beamGain (mainChannel beta0 lam theta0 x') w') :
    approxOutageProb Pa sigmaSq Rs beta0 theta0 lam K beta theta w' x' ≤
      approxOutageProb Pa sigmaSq Rs beta0 theta0 lam K beta theta w x := by
  rw [approxOutageProb_eq_of_K_eq_zero _ _ _ _ _ _ hK0,
    approxOutageProb_eq_of_K_eq_zero _ _ _ _ _ _ hK0]
  have hth := (outageThreshold_le_iff_beamGain_le hPa hsig Rs beta0 lam theta0 w w' x x').mpr hle
  have hrat : 0 ≤ (∑ i : Fin M, beta i) / (∑ i : Fin M, beta i ^ 2) :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ hb i) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (beta i))
  linarith [TauCeti.regularizedGamma_monotone
    ((∑ i : Fin M, beta i) ^ 2 / (∑ i : Fin M, beta i ^ 2)) (mul_le_mul_of_nonneg_left hth hrat)]

/-- Insight 2 (order equivalence with (P2)): when $K_i = 0$, $M \ge 1$, $\beta_i > 0$, and
$0 \le \theta_{\mathrm{th}}(\mathbf{w}', \mathbf{x}')$, minimizing $\mathrm{P}_{\mathrm{out}}$
is equivalent to maximizing $|\mathbf{h}_0(\mathbf{x})\mathbf{w}|^2$. -/
theorem approxOutageProb_le_iff_beamGain_le_of_K_eq_zero {N M : ℕ} {Pa sigmaSq : ℝ}
    (hPa : 0 < Pa) (hsig : 0 < sigmaSq) (hM : 0 < M) (Rs beta0 theta0 lam : ℝ)
    {K beta : Fin M → ℝ} (hK0 : ∀ i, K i = 0) (hb : ∀ i, 0 < beta i) (theta : Fin M → ℝ)
    {w w' : EuclideanSpace ℂ (Fin N)} {x x' : EuclideanSpace ℝ (Fin N)}
    (hth : 0 ≤ outageThreshold Pa sigmaSq Rs beta0 lam theta0 w' x') :
    approxOutageProb Pa sigmaSq Rs beta0 theta0 lam K beta theta w' x' ≤
        approxOutageProb Pa sigmaSq Rs beta0 theta0 lam K beta theta w x ↔
      beamGain (mainChannel beta0 lam theta0 x) w ≤
        beamGain (mainChannel beta0 lam theta0 x') w' := by
  refine ⟨fun hle ↦ ?_, fun hle ↦ approxOutageProb_le_of_beamGain_le_of_K_eq_zero hPa hsig Rs
    beta0 theta0 lam hK0 (fun i ↦ (hb i).le) theta hle⟩
  rw [approxOutageProb_eq_of_K_eq_zero _ _ _ _ _ _ hK0,
    approxOutageProb_eq_of_K_eq_zero _ _ _ _ _ _ hK0] at hle
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hsum : 0 < ∑ i : Fin M, beta i := Finset.sum_pos (fun i _ ↦ hb i) Finset.univ_nonempty
  have hsq : 0 < ∑ i : Fin M, beta i ^ 2 :=
    Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hb i)) Finset.univ_nonempty
  have hrat : 0 < (∑ i : Fin M, beta i) / (∑ i : Fin M, beta i ^ 2) := div_pos hsum hsq
  have harg : ((∑ i : Fin M, beta i) / (∑ i : Fin M, beta i ^ 2)) *
      outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x ≤
      ((∑ i : Fin M, beta i) / (∑ i : Fin M, beta i ^ 2)) *
        outageThreshold Pa sigmaSq Rs beta0 lam theta0 w' x' := by
    by_cases hn : 0 ≤ outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x
    · exact ((TauCeti.strictMonoOn_regularizedGamma (div_pos (sq_pos_of_pos hsum) hsq)).le_iff_le
        (mul_nonneg hrat.le hn) (mul_nonneg hrat.le hth)).mp (by linarith)
    · exact mul_le_mul_of_nonneg_left (le_trans (le_of_not_ge hn) hth) hrat.le
  rw [← outageThreshold_le_iff_beamGain_le hPa hsig Rs beta0 lam theta0 w w' x x']
  exact le_of_mul_le_mul_left harg hrat

/-- Maximum-ratio transmission (MRT) beamformer
$\mathbf{w}^*(\mathbf{x}) = \mathbf{h}_0^H(\mathbf{x}) / \|\mathbf{h}_0^H(\mathbf{x})\|$
solving Problem (P2) (Section III-B). -/
def mrtBeamformer {N : ℕ} (beta0 lam theta0 : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  ((1 / Real.sqrt (beta0 * (N : ℝ)) : ℝ) : ℂ) •
    WithLp.toLp 2 (fun n ↦ star (mainChannel beta0 lam theta0 x n))

/-- Definitional unfolding of `mrtBeamformer`. -/
theorem mrtBeamformer_def {N : ℕ} (beta0 lam theta0 : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    mrtBeamformer beta0 lam theta0 x = ((1 / Real.sqrt (beta0 * (N : ℝ)) : ℝ) : ℂ) •
      WithLp.toLp 2 (fun n ↦ star (mainChannel beta0 lam theta0 x n)) := rfl

/-- Coordinate evaluation of `mrtBeamformer`. -/
@[simp]
theorem mrtBeamformer_apply {N : ℕ} (beta0 lam theta0 : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) :
    mrtBeamformer beta0 lam theta0 x n =
      ((1 / Real.sqrt (beta0 * (N : ℝ)) : ℝ) : ℂ) * star (mainChannel beta0 lam theta0 x n) := rfl

/-- The MRT beamformer satisfies the unit-norm constraint (10b): $\|\mathbf{w}^*\| = 1$. -/
theorem norm_mrtBeamformer {N : ℕ} (hN : 0 < N) {beta0 : ℝ} (hb0 : 0 < beta0)
    (lam theta0 : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ‖mrtBeamformer beta0 lam theta0 x‖ = 1 := by
  rw [mrtBeamformer_def, norm_smul, Complex.norm_real]
  have hbn : 0 < beta0 * (N : ℝ) := mul_pos hb0 (Nat.cast_pos.mpr hN)
  have hsq : 0 < Real.sqrt (beta0 * (N : ℝ)) := Real.sqrt_pos.mpr hbn
  have hv : ‖WithLp.toLp 2 (fun n ↦ star (mainChannel beta0 lam theta0 x n))‖ =
      Real.sqrt (beta0 * (N : ℝ)) := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq (𝕜 := ℂ)]
    congr 1; simp [sum_normSq_mainChannel hb0.le]
  rw [hv, Real.norm_of_nonneg (one_div_nonneg.mpr hsq.le), one_div_mul_cancel hsq.ne']

/-- The MRT beamformer achieves $|\mathbf{h}_0(\mathbf{x})\mathbf{w}^*|^2 = \beta_0 N$ for any
$\mathbf{x}$. -/
theorem beamGain_mainChannel_mrtBeamformer {N : ℕ} (hN : 0 < N) {beta0 : ℝ} (hb0 : 0 < beta0)
    (lam theta0 : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    beamGain (mainChannel beta0 lam theta0 x) (mrtBeamformer beta0 lam theta0 x) =
      beta0 * (N : ℝ) := by
  rw [beamGain_def]
  have hbn : 0 < beta0 * (N : ℝ) := mul_pos hb0 (Nat.cast_pos.mpr hN)
  have hsq : 0 < Real.sqrt (beta0 * (N : ℝ)) := Real.sqrt_pos.mpr hbn
  have hdot : mainChannel beta0 lam theta0 x ⬝ᵥ (mrtBeamformer beta0 lam theta0 x : Fin N → ℂ) =
      ((Real.sqrt (beta0 * (N : ℝ)) : ℝ) : ℂ) := by
    simp only [dotProduct, mrtBeamformer_apply]
    have hsum : ∑ n : Fin N, mainChannel beta0 lam theta0 x n *
        (((1 / Real.sqrt (beta0 * (N : ℝ)) : ℝ) : ℂ) * star (mainChannel beta0 lam theta0 x n)) =
        ((1 / Real.sqrt (beta0 * (N : ℝ)) : ℝ) : ℂ) *
          ((∑ n : Fin N, ‖mainChannel beta0 lam theta0 x n‖ ^ 2 : ℝ) : ℂ) := by
      rw [show ((∑ n : Fin N, ‖mainChannel beta0 lam theta0 x n‖ ^ 2 : ℝ) : ℂ) =
          ∑ n : Fin N, ((‖mainChannel beta0 lam theta0 x n‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hconj := Complex.mul_conj' (mainChannel beta0 lam theta0 x n)
      rw [← Complex.ofReal_pow] at hconj
      change mainChannel beta0 lam theta0 x n *
        star (mainChannel beta0 lam theta0 x n) = _ at hconj
      rw [← hconj]
      ring
    rw [hsum, sum_normSq_mainChannel hb0.le]
    norm_cast; rw [one_div_mul_eq_div, div_eq_iff hsq.ne', Real.mul_self_sqrt hbn.le]
  rw [hdot, Complex.norm_real, Real.norm_of_nonneg hsq.le, Real.sq_sqrt hbn.le]

/-- Global optimality of MRT beamforming over unit beamformers $\mathbf{w}$ and arbitrary
$\mathbf{x}, \mathbf{x}'$. -/
theorem beamGain_mainChannel_le_mrtBeamformer {N : ℕ} (hN : 0 < N) {beta0 : ℝ} (hb0 : 0 < beta0)
    (lam theta0 : ℝ) (x x' : EuclideanSpace ℝ (Fin N)) {w : EuclideanSpace ℂ (Fin N)}
    (hw : ‖w‖ = 1) :
    beamGain (mainChannel beta0 lam theta0 x') w ≤
      beamGain (mainChannel beta0 lam theta0 x) (mrtBeamformer beta0 lam theta0 x) := by
  have hle := beamGain_mainChannel_le hb0.le lam theta0 x' w
  rw [hw, one_pow, mul_one] at hle
  exact hle.trans_eq (beamGain_mainChannel_mrtBeamformer hN hb0 lam theta0 x).symm

/-- Problem (P2) solution theorem: every $\mathbf{x} \in \mathcal{C}$ paired with
$\mathbf{w}^*(\mathbf{x})$ satisfies (10b)–(10c), globally maximizes (P2), and globally
minimizes $\mathrm{P}_{\mathrm{out}}$ when $K_i = 0$. -/
theorem mrtBeamformer_solves_P2 {N M : ℕ} (hN : 0 < N) {Pa sigmaSq Rs beta0 L dMin : ℝ}
    (hPa : 0 < Pa) (hsig : 0 < sigmaSq) (hb0 : 0 < beta0) (lam theta0 : ℝ)
    {K beta : Fin M → ℝ} (hK0 : ∀ i, K i = 0) (hb : ∀ i, 0 ≤ beta i) (theta : Fin M → ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ movingRegion L dMin) :
    ‖mrtBeamformer beta0 lam theta0 x‖ = 1 ∧ x ∈ movingRegion L dMin ∧
      ∀ ⦃x' : EuclideanSpace ℝ (Fin N)⦄, x' ∈ movingRegion L dMin →
      ∀ ⦃w' : EuclideanSpace ℂ (Fin N)⦄, ‖w'‖ = 1 →
        beamGain (mainChannel beta0 lam theta0 x') w' ≤
          beamGain (mainChannel beta0 lam theta0 x) (mrtBeamformer beta0 lam theta0 x) ∧
        approxOutageProb Pa sigmaSq Rs beta0 theta0 lam K beta theta
            (mrtBeamformer beta0 lam theta0 x) x ≤
          approxOutageProb Pa sigmaSq Rs beta0 theta0 lam K beta theta w' x' :=
  ⟨norm_mrtBeamformer hN hb0 lam theta0 x, hx, fun x' _ _ hw' ↦
    ⟨beamGain_mainChannel_le_mrtBeamformer hN hb0 lam theta0 x x' hw',
      approxOutageProb_le_of_beamGain_le_of_K_eq_zero hPa hsig Rs beta0 theta0 lam hK0 hb theta
        (beamGain_mainChannel_le_mrtBeamformer hN hb0 lam theta0 x x' hw')⟩⟩

/-! ### Insight 3: Zero-forcing existence ($N \ge M + 1$) and high-$K$ secrecy guarantee -/

/-- Complex linear evaluation map sending `w` to `(steeringVec lam (theta i) x ⬝ᵥ w)_i`. -/
def steeringEvalMap {N M : ℕ} (lam : ℝ) (theta : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℂ (Fin N) →ₗ[ℂ] (Fin M → ℂ) where
  toFun w i := steeringVec lam (theta i) x ⬝ᵥ (w : Fin N → ℂ)
  map_add' u v := by ext i; simp [dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' c w := by ext i; simp [dotProduct, Finset.mul_sum, mul_left_comm]

/-- Kernel membership characterization for `steeringEvalMap`. -/
theorem mem_ker_steeringEvalMap_iff {N M : ℕ} {lam : ℝ} {theta : Fin M → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {w : EuclideanSpace ℂ (Fin N)} :
    w ∈ LinearMap.ker (steeringEvalMap lam theta x) ↔
      ∀ i : Fin M, steeringVec lam (theta i) x ⬝ᵥ (w : Fin N → ℂ) = 0 := by
  simp [steeringEvalMap, funext_iff]

/-- Insight 3 (ZF beamformer existence): whenever $N \ge M + 1$, there exists a unit-norm
beamformer $\mathbf{w}$ orthogonal to every eavesdropper's LoS steering vector. -/
theorem exists_unit_orthogonal_steeringVec {N M : ℕ} (hMN : M + 1 ≤ N) (lam : ℝ)
    (theta : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ∃ w : EuclideanSpace ℂ (Fin N), ‖w‖ = 1 ∧
      ∀ i : Fin M, steeringVec lam (theta i) x ⬝ᵥ (w : Fin N → ℂ) = 0 := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (steeringEvalMap lam theta x)
  rw [finrank_euclideanSpace_fin] at hrk
  have hrange : Module.finrank ℂ (LinearMap.range (steeringEvalMap lam theta x)) ≤ M :=
    (Submodule.finrank_le _).trans_eq (by rw [Module.finrank_pi, Fintype.card_fin])
  have hpos : 0 < Module.finrank ℂ (LinearMap.ker (steeringEvalMap lam theta x)) := by omega
  obtain ⟨u, hu_ne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)
    (M := LinearMap.ker (steeringEvalMap lam theta x))).mp hpos
  have hu_norm : 0 < ‖(u : EuclideanSpace ℂ (Fin N))‖ :=
    norm_pos_iff.mpr fun h ↦ hu_ne (Subtype.ext h)
  refine ⟨((1 / ‖(u : EuclideanSpace ℂ (Fin N))‖ : ℝ) : ℂ) • (u : EuclideanSpace ℂ (Fin N)),
    ?_, fun i ↦ ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr hu_norm.le),
      one_div_mul_cancel hu_norm.ne']
  · simp only [dotProduct, PiLp.smul_apply, smul_eq_mul]
    rw [show ∑ n : Fin N, steeringVec lam (theta i) x n *
        (((1 / ‖(u : EuclideanSpace ℂ (Fin N))‖ : ℝ) : ℂ) * u.1 n) =
        ((1 / ‖(u : EuclideanSpace ℂ (Fin N))‖ : ℝ) : ℂ) *
          (steeringVec lam (theta i) x ⬝ᵥ (u.1 : Fin N → ℂ)) by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      mem_ker_steeringEvalMap_iff.mp u.property i, mul_zero]

/-- Orthogonality to a steering vector makes its beamforming gain zero. -/
theorem beamGain_steeringVec_eq_zero {N : ℕ} {lam theta : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    {w : EuclideanSpace ℂ (Fin N)} (hw : steeringVec lam theta x ⬝ᵥ (w : Fin N → ℂ) = 0) :
    beamGain (steeringVec lam theta x) w = 0 := by
  rw [beamGain_def, hw, norm_zero, sq, mul_zero]

/-- Under deterministic LoS wiretap channels $\mathbf{h}_i(\mathbf{x}) = \sqrt{\beta_i}
\overline{\mathbf{h}}_i(\mathbf{x})$, a ZF beamformer eliminates `wiretapSNR`. -/
theorem wiretapSNR_eq_zero_of_orthogonal_los {N M : ℕ} (Pa sigmaSq : ℝ) (beta : Fin M → ℝ)
    (lam : ℝ) (theta : Fin M → ℝ) {hWire : Fin M → Fin N → ℂ} {x : EuclideanSpace ℝ (Fin N)}
    (hLos : ∀ i n, hWire i n = (Real.sqrt (beta i) : ℂ) * steeringVec lam (theta i) x n)
    {w : EuclideanSpace ℂ (Fin N)}
    (hw : ∀ i : Fin M, steeringVec lam (theta i) x ⬝ᵥ (w : Fin N → ℂ) = 0) :
    wiretapSNR Pa sigmaSq hWire w = 0 := by
  have hgain : ∀ i : Fin M, beamGain (hWire i) w = 0 := fun i ↦ by
    rw [beamGain_def, show hWire i ⬝ᵥ (w : Fin N → ℂ) = 0 by
      simp only [dotProduct, hLos]
      rw [show ∑ n : Fin N, (Real.sqrt (beta i) : ℂ) * steeringVec lam (theta i) x n *
          (w : Fin N → ℂ) n = (Real.sqrt (beta i) : ℂ) *
          (steeringVec lam (theta i) x ⬝ᵥ (w : Fin N → ℂ)) by
        rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        hw i, mul_zero], norm_zero, sq, mul_zero]
  change Pa * (∑ i : Fin M, beamGain (hWire i) w) / sigmaSq = 0; simp [hgain]

/-- Positive outage threshold `0 < outageThreshold` is equivalent to $R_s < C_m$. -/
theorem zero_lt_outageThreshold_iff_lt_channelCapacity {N : ℕ} {Pa sigmaSq : ℝ} (hPa : 0 < Pa)
    (hsig : 0 < sigmaSq) (Rs beta0 lam theta0 : ℝ) (w : EuclideanSpace ℂ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    0 < outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x ↔
      Rs < channelCapacity (mainSNR Pa sigmaSq beta0 lam theta0 w x) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Rs := Real.rpow_pos_of_pos two_pos Rs
  have h1m : 0 < 1 + mainSNR Pa sigmaSq beta0 lam theta0 w x := by
    change 0 < 1 + Pa * beamGain (mainChannel beta0 lam theta0 x) w / sigmaSq
    linarith [div_nonneg (mul_nonneg hPa.le (beamGain_nonneg (mainChannel beta0 lam theta0 x) w))
      hsig.le]
  rw [outageThreshold_eq_add hPa.ne' hsig.ne',
    show (0 < beamGain (mainChannel beta0 lam theta0 x) w / (2 : ℝ) ^ Rs +
        (sigmaSq / Pa) * (1 / (2 : ℝ) ^ Rs - 1)) ↔
      (2 : ℝ) ^ Rs < 1 + mainSNR Pa sigmaSq beta0 lam theta0 w x by
    change _ ↔ (2 : ℝ) ^ Rs < 1 + Pa * beamGain (mainChannel beta0 lam theta0 x) w / sigmaSq
    rw [(mul_pos_iff_of_pos_left (div_pos (mul_pos hPa h2pos) hsig)).symm,
      show ((Pa * (2 : ℝ) ^ Rs) / sigmaSq) * (beamGain (mainChannel beta0 lam theta0 x) w /
        (2 : ℝ) ^ Rs + (sigmaSq / Pa) * (1 / (2 : ℝ) ^ Rs - 1)) =
        (1 + Pa * beamGain (mainChannel beta0 lam theta0 x) w / sigmaSq) - (2 : ℝ) ^ Rs by
      field_simp [hPa.ne', hsig.ne', h2pos.ne']; ring, sub_pos]]
  conv_rhs => rw [show channelCapacity (mainSNR Pa sigmaSq beta0 lam theta0 w x) =
    Real.logb 2 (1 + mainSNR Pa sigmaSq beta0 lam theta0 w x) from rfl,
    ← Real.logb_rpow two_pos (by norm_num : (2 : ℝ) ≠ 1) (x := Rs)]
  rw [Real.logb, Real.logb, div_lt_div_iff_of_pos_right (Real.log_pos (by norm_num)),
    Real.log_lt_log_iff h2pos h1m]

/-- Insight 3 (deterministic LoS zero outage): under pure LoS wiretap channels, any ZF
beamformer with $0 < \theta_{\mathrm{th}}$ yields zero wiretap SNR and guarantees $C_s > R_s$. -/
theorem not_secrecyRate_le_of_orthogonal_los {N M : ℕ} {Pa sigmaSq Rs : ℝ} (hPa : 0 < Pa)
    (hsig : 0 < sigmaSq) (hRs : 0 ≤ Rs) (beta0 lam theta0 : ℝ) (beta theta : Fin M → ℝ)
    {hWire : Fin M → Fin N → ℂ} {x : EuclideanSpace ℝ (Fin N)}
    (hLos : ∀ i n, hWire i n = (Real.sqrt (beta i) : ℂ) * steeringVec lam (theta i) x n)
    {w : EuclideanSpace ℂ (Fin N)}
    (hw : ∀ i : Fin M, steeringVec lam (theta i) x ⬝ᵥ (w : Fin N → ℂ) = 0)
    (hth : 0 < outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x) :
    wiretapSNR Pa sigmaSq hWire w = 0 ∧
      ¬ secrecyRate (channelCapacity (mainSNR Pa sigmaSq beta0 lam theta0 w x))
          (channelCapacity (wiretapSNR Pa sigmaSq hWire w)) ≤ Rs := by
  have hsnr := wiretapSNR_eq_zero_of_orthogonal_los Pa sigmaSq beta lam theta hLos hw
  refine ⟨hsnr, ?_⟩
  rw [secrecyRate_le_iff_sum_wiretapGain_ge hPa hsig hRs beta0 lam theta0 hWire w x]
  have h0 : (Pa / sigmaSq) * ∑ i : Fin M, beamGain (hWire i) w = 0 := by
    rw [← mul_div_right_comm]; exact hsnr
  have hsum := (mul_eq_zero.mp h0).resolve_left (div_pos hPa hsig).ne'
  linarith

/-- Insight 3 (uniform-$K$ limit): when $\mathbf{w}$ nulls every eavesdropper's LoS steering
vector and $0 < \theta_{\mathrm{th}}(\mathbf{w}, \mathbf{x})$, the approximate secrecy outage
probability converges to $0$ as $K \to \infty$. -/
theorem tendsto_approxOutageProb_atTop_uniformK {N M : ℕ} (hM : 0 < M)
    (Pa sigmaSq Rs beta0 theta0 lam : ℝ) {beta : Fin M → ℝ} (hb : ∀ i, 0 < beta i)
    (theta : Fin M → ℝ) {w : EuclideanSpace ℂ (Fin N)} {x : EuclideanSpace ℝ (Fin N)}
    (hw : ∀ i : Fin M, steeringVec lam (theta i) x ⬝ᵥ (w : Fin N → ℂ) = 0)
    (hth : 0 < outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x) :
    Tendsto
      (fun k : ℝ ↦ approxOutageProb Pa sigmaSq Rs beta0 theta0 lam (fun _ ↦ k) beta theta w x)
      atTop (𝓝 0) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hsum : 0 < ∑ i : Fin M, beta i := Finset.sum_pos (fun i _ ↦ hb i) Finset.univ_nonempty
  have hsq : 0 < ∑ i : Fin M, beta i ^ 2 :=
    Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hb i)) Finset.univ_nonempty
  let s0 : ℝ := (∑ i : Fin M, beta i) ^ 2 / (∑ i : Fin M, beta i ^ 2)
  let c0 : ℝ := ((∑ i : Fin M, beta i) / (∑ i : Fin M, beta i ^ 2)) *
    outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x
  have hc0 : 0 < c0 := mul_pos (div_pos hsum hsq) hth
  have hk_add : Tendsto (fun k : ℝ ↦ k + 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b - 1, fun k hk ↦ by linarith⟩
  have hk_arg : Tendsto (fun k : ℝ ↦ (k + 1) * c0) atTop atTop := by
    simpa only [mul_comm c0] using hk_add.const_mul_atTop hc0
  have hreg : Tendsto (fun k : ℝ ↦ TauCeti.regularizedGamma s0 ((k + 1) * c0)) atTop (𝓝 1) :=
    (TauCeti.tendsto_regularizedGamma_atTop (div_pos (sq_pos_of_pos hsum) hsq)).comp hk_arg
  have hlim : Tendsto (fun k : ℝ ↦ 1 - TauCeti.regularizedGamma s0 ((k + 1) * c0))
      atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hreg
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with k hk
  have hk1 : k + 1 ≠ 0 := by linarith
  have hg : ∀ i, beamGain (steeringVec lam (theta i) x) w = 0 :=
    fun i ↦ beamGain_steeringVec_eq_zero (hw i)
  have hnum : ∑ i : Fin M, eavesTotalPower (fun _ ↦ k) beta lam theta w x i =
      (1 / (k + 1)) * ∑ i : Fin M, beta i := by
    have ht : ∀ i, eavesTotalPower (fun _ ↦ k) beta lam theta w x i = (1 / (k + 1)) * beta i :=
      fun i ↦ by rw [eavesTotalPower_eq, hg i]; ring
    simp_rw [ht, ← Finset.mul_sum]
  have hden : ∑ i : Fin M, (beta i / (k + 1)) ^ 2 *
      (2 * k * beamGain (steeringVec lam (theta i) x) w + 1) =
      (1 / (k + 1)) ^ 2 * ∑ i : Fin M, beta i ^ 2 := by
    have ht : ∀ i, (beta i / (k + 1)) ^ 2 *
        (2 * k * beamGain (steeringVec lam (theta i) x) w + 1) = (1 / (k + 1)) ^ 2 * beta i ^ 2 :=
      fun i ↦ by rw [hg i]; ring
    simp_rw [ht, ← Finset.mul_sum]
  have hs : gammaShape (fun _ ↦ k) beta lam theta w x = s0 := by
    rw [gammaShape_eq, hnum, hden, mul_pow]
    have hsq1 : (1 / (k + 1)) ^ 2 ≠ 0 := pow_ne_zero 2 (one_div_ne_zero hk1)
    dsimp only [s0]; field_simp [hsq1]
  have ha : gammaArg Pa sigmaSq Rs beta0 theta0 lam (fun _ ↦ k) beta theta w x =
      (k + 1) * c0 := by
    rw [gammaArg_eq, hnum, hden]; dsimp only [c0]; field_simp [hk1]
  rw [approxOutageProb_def, hs, ha]

/-! ### Non-vacuity witness for Insight 3 and strict Insight 1 -/

/-- Concrete `N = 3, M = 2` witness verifying that `movingRegion 2 (1/2)`, unit-norm ZF
orthogonality, `0 < outageThreshold`, and `0 < gammaArg` are jointly inhabited. -/
theorem insight3_nonvacuity_witness :
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 2]
    let theta : Fin 2 → ℝ := ![Real.pi / 2, Real.pi / 6]
    let w : EuclideanSpace ℂ (Fin 3) :=
      WithLp.toLp 2 ![1 / 2, (1 + Complex.I) / 2, Complex.I / 2]
    x ∈ movingRegion 2 (1 / 2) ∧ ‖w‖ = 1 ∧
      (∀ i : Fin 2, steeringVec 2 (theta i) x ⬝ᵥ (w : Fin 3 → ℂ) = 0) ∧
      0 < outageThreshold 1 1 1 1 2 0 w x ∧
      0 < gammaArg 1 1 1 1 0 2 (fun _ ↦ 1) ![1, 1] theta w x := by
  intro x theta w
  have hx0 : x 0 = 0 := rfl; have hx1 : x 1 = 1 := rfl; have hx2 : x 2 = 2 := rfl
  have hw0 : (w : Fin 3 → ℂ) 0 = 1 / 2 := rfl
  have hw1 : (w : Fin 3 → ℂ) 1 = (1 + Complex.I) / 2 := rfl
  have hw2 : (w : Fin 3 → ℂ) 2 = Complex.I / 2 := rfl
  have hx : x ∈ movingRegion 2 (1 / 2) := fun i ↦ by
    have hlo : ∀ j, movingLower (N := 3) 2 (1 / 2) j =
        (2 - ((3 : ℝ) - 1) * (1 / 2)) / 3 * (j : ℝ) + (j : ℝ) * (1 / 2) := fun _ ↦ rfl
    have hhi : ∀ j, movingUpper (N := 3) 2 (1 / 2) j =
        (2 - ((3 : ℝ) - 1) * (1 / 2)) / 3 * ((j : ℝ) + 1) + (j : ℝ) * (1 / 2) := fun _ ↦ rfl
    fin_cases i <;> norm_num [hlo, hhi, x]
  have hw_norm : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq (𝕜 := ℂ), Fin.sum_univ_three]
      simp only [w, Complex.sq_norm]; norm_num [Complex.normSq_apply]
    nlinarith [norm_nonneg w]
  have hw_orth : ∀ i : Fin 2, steeringVec 2 (theta i) x ⬝ᵥ (w : Fin 3 → ℂ) = 0 := by
    intro i; fin_cases i
    · change steeringVec 2 (theta 0) x ⬝ᵥ (w : Fin 3 → ℂ) = 0
      have ht0 : theta 0 = Real.pi / 2 := rfl
      rw [dotProduct, Fin.sum_univ_three]
      simp only [steeringVec_apply, ht0, Real.sin_pi_div_two, hx0, hx1, hx2, hw0, hw1, hw2]
      rw [show Complex.I * ↑(2 * Real.pi / 2 * 0 * 1) = 0 by norm_num, Complex.exp_zero,
        show Complex.I * ↑(2 * Real.pi / 2 * 1 * 1) = ↑Real.pi * Complex.I by push_cast; ring,
        Complex.exp_pi_mul_I, show Complex.I * ↑(2 * Real.pi / 2 * 2 * 1) =
          2 * ↑Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]
      ring
    · change steeringVec 2 (theta 1) x ⬝ᵥ (w : Fin 3 → ℂ) = 0
      have ht1 : theta 1 = Real.pi / 6 := rfl
      rw [dotProduct, Fin.sum_univ_three]
      simp only [steeringVec_apply, ht1, Real.sin_pi_div_six, hx0, hx1, hx2, hw0, hw1, hw2]
      rw [show Complex.I * ↑(2 * Real.pi / 2 * 0 * (1 / 2)) = 0 by norm_num, Complex.exp_zero,
        show Complex.I * ↑(2 * Real.pi / 2 * 1 * (1 / 2)) = ↑Real.pi / 2 * Complex.I by
          push_cast; ring, Complex.exp_pi_div_two_mul_I,
        show Complex.I * ↑(2 * Real.pi / 2 * 2 * (1 / 2)) = ↑Real.pi * Complex.I by
          push_cast; ring, Complex.exp_pi_mul_I]
      ring_nf; simp [Complex.I_sq]
  have hgain : beamGain (mainChannel 1 2 0 x) w = 2 := by
    rw [beamGain_def, show mainChannel 1 2 0 x ⬝ᵥ (w : Fin 3 → ℂ) = 1 + Complex.I by
      rw [dotProduct, Fin.sum_univ_three]
      simp only [mainChannel_apply, steeringVec_apply, Real.sin_zero, hw0, hw1, hw2]
      norm_num; ring, Complex.sq_norm]
    norm_num [Complex.normSq_apply]
  have hth : 0 < outageThreshold 1 1 1 1 2 0 w x := by rw [outageThreshold_eq, hgain]; norm_num
  have harg : 0 < gammaArg 1 1 1 1 0 2 (fun _ ↦ 1) ![1, 1] theta w x := by
    rw [gammaArg_eq, ← gammaScaleFactor_def]
    exact mul_pos (gammaScaleFactor_pos (by norm_num) (fun _ ↦ by norm_num)
      (fun i ↦ by fin_cases i <;> norm_num) 2 theta w x) hth
  exact ⟨hx, hw_norm, hw_orth, hth, harg⟩

end Papers.arxiv_2404_03395

end

end
