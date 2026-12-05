module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianqian Zhang, Ye Hu, Minchae Jung,
   "Latency Optimization in LEO Satellite Communications with Hybrid Beam Pattern and
   Interference Control", arXiv:2411.09600 (v1), https://arxiv.org/abs/2411.09600v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Downlink Channel Model, Co-Channel Interference, and EPFD Control

Formalization of the physical-layer communication model and regulatory interference constraints
from Section II-A and Section II-B of Zhang, Hu, and Jung, *"Latency Optimization in LEO
Satellite Communications with Hybrid Beam Pattern and Interference Control"* (`arXiv:2411.09600v1`),
under standard Lean axioms.

## Main declarations

- **3D ECI geometry and off-axis angle**: `offAxisAngle`, `abs_inner_div_norm_le_one`,
  `offAxisAngle_nonneg`, `offAxisAngle_le_pi`, `offAxisAngle_aligned_eq_zero`.
- **Antenna radiation patterns (dBi and linear)**: `txGainDb`, `rxGainDb`, `dbiToLinear`,
  piecewise branch lemmas, continuity at the transition angles `(3 / 2) * phiHalf` and `psiEdge`,
  and antitonicity on `[0, phiMax]` and `[0, psiMax]` (as well as `[0, ∞)`).
- **Free-space path loss and channel gain**: `freeSpacePathLoss`, `channelGain`, positivity,
  strict monotonicity in distance, and `channelGain_eq_of_aligned` (beam-index invariance under
  perfect mainlobe alignment).
- **Co-channel interference, SINR, and downlink rate**: `intraSatelliteCci`,
  `interSatelliteCci`, `downlinkSinr`, `downlinkRate`, nonnegativity, monotonicity in signal
  power and SINR, antitonicity in interference, and positivity for active assigned links.
- **Equivalent power flux density (EPFD)**: `beamChannelEpfd`, `totalSatelliteEpfd`,
  nonnegativity, vanishing when protected channels are inactive, single-link domination, and the
  per-beam-channel transmit power cap `power_le_of_totalSatelliteEpfd_le`.

## Source correspondence (`arXiv:2411.09600v1`)

- Section II-A (Communication Model): channel gain `H_{u,s,b,m}`, free-space path loss
  `L_{u,s,m} = (4 π d_{u,s} f_m / c)^2`, off-axis angle `φ`, transmitter radiation pattern
  `G^T_{u,s,b}(φ)` (ITU-R S.1528), receiver radiation pattern `G^R_{u,s,b}(ψ)` (ITU-R S.465-6),
  downlink SINR `Γ^t_{u,s,b,m}`, intra-satellite CCI `I^t_{u,s,b,m}`, inter-satellite CCI
  `O^t_{u,s,m}`, and downlink rate `R^t_{u,s}`.
- Section II-B (Interference Control): per-beam-channel EPFD `E^t_{r,s,b,m}` and aggregate
  satellite EPFD threshold constraint `E^t_{r,s} ≤ κ`.
- Section III-A: beam-index invariance `H_{u,s,b,m} = H_{u,s,b',m}` under perfect alignment.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_09600

open scoped InnerProductSpace

/-! ### 3D ECI Geometry and Off-Axis Angle -/

/-- Off-axis angle (in radians) between a beam direction vector `b` and the line-of-sight vector
`u - s` from satellite `s` to user terminal `u` in 3D Euclidean space. -/
noncomputable def offAxisAngle (b s u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.arccos (⟪b, u - s⟫_ℝ / (‖b‖ * ‖u - s‖))

/-- Definitional unfolding lemma for `offAxisAngle`. -/
theorem offAxisAngle_def (b s u : EuclideanSpace ℝ (Fin 3)) :
    offAxisAngle b s u = Real.arccos (⟪b, u - s⟫_ℝ / (‖b‖ * ‖u - s‖)) :=
  rfl

/-- Simplification lemma for `offAxisAngle`. -/
@[simp, grind =]
theorem offAxisAngle_apply (b s u : EuclideanSpace ℝ (Fin 3)) :
    offAxisAngle b s u = Real.arccos (⟪b, u - s⟫_ℝ / (‖b‖ * ‖u - s‖)) :=
  rfl

/-- Cauchy–Schwarz bound showing that the normalized inner product between the beam vector and
the satellite-to-user vector has absolute value at most `1`. -/
theorem abs_inner_div_norm_le_one (b s u : EuclideanSpace ℝ (Fin 3)) :
    |⟪b, u - s⟫_ℝ / (‖b‖ * ‖u - s‖)| ≤ 1 :=
  abs_real_inner_div_norm_mul_norm_le_one b (u - s)

/-- The off-axis angle is always nonnegative. -/
theorem offAxisAngle_nonneg (b s u : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ offAxisAngle b s u :=
  Real.arccos_nonneg _

/-- The off-axis angle is at most `π`. -/
theorem offAxisAngle_le_pi (b s u : EuclideanSpace ℝ (Fin 3)) :
    offAxisAngle b s u ≤ Real.pi :=
  Real.arccos_le_pi _

/-- When the satellite-to-user vector `u - s` is a positive scalar multiple of a nonzero beam
direction `b`, the off-axis angle vanishes. -/
theorem offAxisAngle_aligned_eq_zero (b s u : EuclideanSpace ℝ (Fin 3)) {c : ℝ}
    (hc : 0 < c) (hb : b ≠ 0) (halign : u - s = c • b) :
    offAxisAngle b s u = 0 := by
  rw [offAxisAngle_def, halign, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_smul, Real.norm_of_nonneg hc.le]
  have hbNorm : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hratio : c * ‖b‖ ^ 2 / (‖b‖ * (c * ‖b‖)) = 1 := by
    field_simp
  rw [hratio, Real.arccos_one]

/-! ### Transmitter and Receiver Antenna Radiation Patterns -/

/-- Satellite transmitter antenna gain in dBi as a piecewise function of the off-axis angle `phi`,
with peak gain `gMax`, 3-dB half-beamwidth `phiHalf`, outer sidelobe bound `phiMax`, and far-out
sidelobe floor `farSidelobe`. -/
noncomputable def txGainDb (gMax phiHalf phiMax farSidelobe phi : ℝ) : ℝ :=
  if phi ≤ phiHalf then gMax
  else if phi ≤ (3 / 2) * phiHalf then gMax - 3 * (phi / phiHalf) ^ 2
  else if phi ≤ phiMax then gMax - 27 / 4 - 25 * Real.logb 10 (2 * phi / (3 * phiHalf))
  else farSidelobe

/-- Definitional unfolding lemma for `txGainDb`. -/
theorem txGainDb_def (gMax phiHalf phiMax farSidelobe phi : ℝ) :
    txGainDb gMax phiHalf phiMax farSidelobe phi =
      if phi ≤ phiHalf then gMax
      else if phi ≤ (3 / 2) * phiHalf then gMax - 3 * (phi / phiHalf) ^ 2
      else if phi ≤ phiMax then gMax - 27 / 4 - 25 * Real.logb 10 (2 * phi / (3 * phiHalf))
      else farSidelobe :=
  rfl

/-- Mainlobe branch of `txGainDb` for `phi ≤ phiHalf`. -/
theorem txGainDb_mainlobe {gMax phiHalf phiMax farSidelobe phi : ℝ}
    (h : phi ≤ phiHalf) :
    txGainDb gMax phiHalf phiMax farSidelobe phi = gMax := by
  rw [txGainDb_def, ite_eq_left_iff]
  intro hnot
  exact absurd h hnot

/-- Transition branch of `txGainDb` for `phiHalf < phi ≤ (3 / 2) * phiHalf`. -/
theorem txGainDb_transition {gMax phiHalf phiMax farSidelobe phi : ℝ}
    (h1 : phiHalf < phi) (h2 : phi ≤ (3 / 2) * phiHalf) :
    txGainDb gMax phiHalf phiMax farSidelobe phi = gMax - 3 * (phi / phiHalf) ^ 2 := by
  rw [txGainDb_def]
  split_ifs
  all_goals first | rfl | linarith

/-- Near-sidelobe logarithmic branch of `txGainDb` for `(3 / 2) * phiHalf < phi ≤ phiMax`. -/
theorem txGainDb_sidelobe {gMax phiHalf phiMax farSidelobe phi : ℝ}
    (h1 : phiHalf < phi) (h2 : (3 / 2) * phiHalf < phi) (h3 : phi ≤ phiMax) :
    txGainDb gMax phiHalf phiMax farSidelobe phi =
      gMax - 27 / 4 - 25 * Real.logb 10 (2 * phi / (3 * phiHalf)) := by
  rw [txGainDb_def]
  split_ifs
  all_goals first | rfl | linarith

/-- Far-out sidelobe branch of `txGainDb` beyond `phiMax`. -/
theorem txGainDb_far {gMax phiHalf phiMax farSidelobe phi : ℝ}
    (h1 : phiHalf < phi) (h2 : (3 / 2) * phiHalf < phi) (h3 : phiMax < phi) :
    txGainDb gMax phiHalf phiMax farSidelobe phi = farSidelobe := by
  rw [txGainDb_def]
  split_ifs
  all_goals first | rfl | linarith

/-- User-terminal receiver antenna gain in dBi as a piecewise function of the off-axis angle
`psi`, with peak gain `gMax`, mainlobe edge `psiEdge`, outer sidelobe bound `psiMax`, and
far-out sidelobe floor `farSidelobe`. -/
noncomputable def rxGainDb (gMax psiEdge psiMax farSidelobe psi : ℝ) : ℝ :=
  if psi ≤ psiEdge then gMax
  else if psi ≤ psiMax then gMax - 25 * Real.logb 10 (psi / psiEdge)
  else farSidelobe

/-- Definitional unfolding lemma for `rxGainDb`. -/
theorem rxGainDb_def (gMax psiEdge psiMax farSidelobe psi : ℝ) :
    rxGainDb gMax psiEdge psiMax farSidelobe psi =
      if psi ≤ psiEdge then gMax
      else if psi ≤ psiMax then gMax - 25 * Real.logb 10 (psi / psiEdge)
      else farSidelobe :=
  rfl

/-- Mainlobe branch of `rxGainDb` for `psi ≤ psiEdge`. -/
theorem rxGainDb_mainlobe {gMax psiEdge psiMax farSidelobe psi : ℝ}
    (h : psi ≤ psiEdge) :
    rxGainDb gMax psiEdge psiMax farSidelobe psi = gMax := by
  rw [rxGainDb_def, ite_eq_left_iff]
  intro hnot
  exact absurd h hnot

/-- Near-sidelobe logarithmic branch of `rxGainDb` for `psiEdge < psi ≤ psiMax`. -/
theorem rxGainDb_sidelobe {gMax psiEdge psiMax farSidelobe psi : ℝ}
    (h1 : psiEdge < psi) (h2 : psi ≤ psiMax) :
    rxGainDb gMax psiEdge psiMax farSidelobe psi =
      gMax - 25 * Real.logb 10 (psi / psiEdge) := by
  rw [rxGainDb_def]
  split_ifs
  all_goals first | rfl | linarith

/-- Far-out sidelobe branch of `rxGainDb` beyond `psiMax`. -/
theorem rxGainDb_far {gMax psiEdge psiMax farSidelobe psi : ℝ}
    (h1 : psiEdge < psi) (h2 : psiMax < psi) :
    rxGainDb gMax psiEdge psiMax farSidelobe psi = farSidelobe := by
  rw [rxGainDb_def]
  split_ifs
  all_goals first | rfl | linarith

/-- Conversion from decibels relative to isotropic (`dBi`) to linear power ratio. -/
noncomputable def dbiToLinear (gDb : ℝ) : ℝ :=
  (10 : ℝ) ^ (gDb / 10)

/-- Definitional unfolding lemma for `dbiToLinear`. -/
theorem dbiToLinear_def (gDb : ℝ) :
    dbiToLinear gDb = (10 : ℝ) ^ (gDb / 10) :=
  rfl

/-- Simplification lemma for `dbiToLinear`. -/
@[simp, grind =]
theorem dbiToLinear_apply (gDb : ℝ) :
    dbiToLinear gDb = (10 : ℝ) ^ (gDb / 10) :=
  rfl

/-- Linear antenna gain converted from dBi is strictly positive. -/
theorem dbiToLinear_pos (gDb : ℝ) :
    0 < dbiToLinear gDb :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Linear antenna gain converted from dBi is nonnegative. -/
theorem dbiToLinear_nonneg (gDb : ℝ) :
    0 ≤ dbiToLinear gDb :=
  (dbiToLinear_pos gDb).le

/-- Conversion from dBi to linear scale is strictly increasing. -/
theorem strictMono_dbiToLinear : StrictMono dbiToLinear := by
  intro a b hab
  apply Real.strictMono_rpow_of_base_gt_one (by norm_num)
  exact div_lt_div_of_pos_right hab (by norm_num)

/-- Continuity of the transmitter gain pattern `txGainDb` at the transition angle
`(3 / 2) * phiHalf` separating the quadratic roll-off and logarithmic sidelobe regions. -/
theorem continuousAt_txGainDb_transition (gMax phiHalf phiMax farSidelobe : ℝ)
    (hHalf : 0 < phiHalf) (hMax : (3 / 2) * phiHalf < phiMax) :
    ContinuousAt (txGainDb gMax phiHalf phiMax farSidelobe) ((3 / 2) * phiHalf) := by
  set x₀ : ℝ := (3 / 2) * phiHalf
  have hx₀_gt : phiHalf < x₀ := by
    dsimp [x₀]
    linarith
  have hval : txGainDb gMax phiHalf phiMax farSidelobe x₀ = gMax - 27 / 4 := by
    rw [txGainDb_transition hx₀_gt le_rfl]
    have hne : phiHalf ≠ 0 := hHalf.ne'
    have hsq : ((3 / 2) * phiHalf / phiHalf) ^ 2 = 9 / 4 := by
      field_simp
      norm_num
    rw [hsq]
    norm_num
  let f₁ : ℝ → ℝ := fun phi => gMax - 3 * (phi / phiHalf) ^ 2
  let f₂ : ℝ → ℝ := fun phi => gMax - 27 / 4 - 25 * Real.logb 10 (2 * phi / (3 * phiHalf))
  have hf₁ : ContinuousAt f₁ x₀ := by fun_prop
  have hf₂ : ContinuousAt f₂ x₀ := by
    refine ContinuousAt.sub continuousAt_const (ContinuousAt.const_mul ?_ 25)
    refine ContinuousAt.comp (g := Real.logb 10) (f := fun phi => 2 * phi / (3 * phiHalf))
      (Real.continuousAt_logb ?_) (by fun_prop)
    have hne : phiHalf ≠ 0 := hHalf.ne'
    have hone : 2 * x₀ / (3 * phiHalf) = 1 := by
      simp only [x₀]
      field_simp
    rw [hone]
    norm_num
  have hf₁_val : f₁ x₀ = txGainDb gMax phiHalf phiMax farSidelobe x₀ := by
    rw [hval]
    have hne : phiHalf ≠ 0 := hHalf.ne'
    simp only [f₁, x₀]
    field_simp
    ring
  have hf₂_val : f₂ x₀ = txGainDb gMax phiHalf phiMax farSidelobe x₀ := by
    rw [hval]
    have hne : phiHalf ≠ 0 := hHalf.ne'
    have hone : 2 * x₀ / (3 * phiHalf) = 1 := by
      simp only [x₀]
      field_simp
    simp only [f₂, hone, Real.logb_one, mul_zero, sub_zero]
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hf₁ ε hε
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp hf₂ ε hε
  refine ⟨min (min δ₁ δ₂) (min (x₀ - phiHalf) (phiMax - x₀)), ?_, ?_⟩
  · exact lt_min (lt_min hδ₁ hδ₂) (lt_min (sub_pos.mpr hx₀_gt) (sub_pos.mpr hMax))
  · intro x hx
    have hlt₁ : dist x x₀ < δ₁ :=
      lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_left _ _))
    have hlt₂ : dist x x₀ < δ₂ :=
      lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_right _ _))
    have hlt_half : dist x x₀ < x₀ - phiHalf :=
      lt_of_lt_of_le hx (le_trans (min_le_right _ _) (min_le_left _ _))
    have hlt_max : dist x x₀ < phiMax - x₀ :=
      lt_of_lt_of_le hx (le_trans (min_le_right _ _) (min_le_right _ _))
    have hx_gt_half : phiHalf < x := by
      linarith [(abs_lt.mp (Real.dist_eq x x₀ ▸ hlt_half)).1]
    have hx_lt_max : x < phiMax := by
      linarith [(abs_lt.mp (Real.dist_eq x x₀ ▸ hlt_max)).2]
    rcases le_or_gt x x₀ with hle | hgt
    · rw [txGainDb_transition hx_gt_half hle, ← hf₁_val]
      exact hball₁ hlt₁
    · rw [txGainDb_sidelobe hx_gt_half hgt hx_lt_max.le, ← hf₂_val]
      exact hball₂ hlt₂

/-- Continuity of the receiver gain pattern `rxGainDb` at `psiEdge` separating the constant
mainlobe and logarithmic sidelobe regions. -/
theorem continuousAt_rxGainDb_edge (gMax psiEdge psiMax farSidelobe : ℝ)
    (hEdge : 0 < psiEdge) (hMax : psiEdge < psiMax) :
    ContinuousAt (rxGainDb gMax psiEdge psiMax farSidelobe) psiEdge := by
  have hval : rxGainDb gMax psiEdge psiMax farSidelobe psiEdge = gMax :=
    rxGainDb_mainlobe le_rfl
  let f₂ : ℝ → ℝ := fun psi => gMax - 25 * Real.logb 10 (psi / psiEdge)
  have hf₂ : ContinuousAt f₂ psiEdge := by
    refine ContinuousAt.sub continuousAt_const (ContinuousAt.const_mul ?_ 25)
    refine ContinuousAt.comp (g := Real.logb 10) (f := fun psi => psi / psiEdge)
      (Real.continuousAt_logb ?_) (by fun_prop)
    rw [div_self hEdge.ne']
    norm_num
  have hf₂_val : f₂ psiEdge = rxGainDb gMax psiEdge psiMax farSidelobe psiEdge := by
    rw [hval]
    simp only [f₂, div_self hEdge.ne', Real.logb_one, mul_zero, sub_zero]
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp hf₂ ε hε
  refine ⟨min δ₂ (psiMax - psiEdge), lt_min hδ₂ (sub_pos.mpr hMax), ?_⟩
  intro x hx
  have hlt₂ : dist x psiEdge < δ₂ := lt_of_lt_of_le hx (min_le_left _ _)
  have hlt_max : dist x psiEdge < psiMax - psiEdge := lt_of_lt_of_le hx (min_le_right _ _)
  have hx_lt_max : x < psiMax := by
    linarith [(abs_lt.mp (Real.dist_eq x psiEdge ▸ hlt_max)).2]
  rcases le_or_gt x psiEdge with hle | hgt
  · rw [rxGainDb_mainlobe hle, hval, dist_self]
    exact hε
  · rw [rxGainDb_sidelobe hgt hx_lt_max.le, ← hf₂_val]
    exact hball₂ hlt₂

private lemma txGainDb_le_mainlobe {gMax phiHalf phiMax farSidelobe phi : ℝ}
    (hHalf : 0 < phiHalf) (hMax : phi ≤ phiMax) :
    txGainDb gMax phiHalf phiMax farSidelobe phi ≤ gMax := by
  rcases le_or_gt phi phiHalf with h1 | h1
  · rw [txGainDb_mainlobe h1]
  · rcases le_or_gt phi ((3 / 2) * phiHalf) with h2 | h2
    · rw [txGainDb_transition h1 h2]
      have hsq : 0 ≤ 3 * (phi / phiHalf) ^ 2 := by positivity
      linarith
    · rw [txGainDb_sidelobe h1 h2 hMax]
      have harg : 1 ≤ 2 * phi / (3 * phiHalf) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hlog : 0 ≤ Real.logb 10 (2 * phi / (3 * phiHalf)) :=
        Real.logb_nonneg (by norm_num) harg
      linarith

private lemma txGainDb_le_transition {gMax phiHalf phiMax farSidelobe x y : ℝ}
    (hHalf : 0 < phiHalf) (hx1 : phiHalf < x) (hx2 : x ≤ (3 / 2) * phiHalf)
    (hxy : x ≤ y) (hyMax : y ≤ phiMax) :
    txGainDb gMax phiHalf phiMax farSidelobe y ≤
      txGainDb gMax phiHalf phiMax farSidelobe x := by
  have hx0 : 0 < x := lt_trans hHalf hx1
  rw [txGainDb_transition hx1 hx2]
  rcases le_or_gt y ((3 / 2) * phiHalf) with hy2 | hy2
  · rw [txGainDb_transition (lt_of_lt_of_le hx1 hxy) hy2]
    have hdiv : x / phiHalf ≤ y / phiHalf := div_le_div_of_nonneg_right hxy hHalf.le
    have hx_nonneg : 0 ≤ x / phiHalf := by positivity
    have hsq : (x / phiHalf) ^ 2 ≤ (y / phiHalf) ^ 2 :=
      sq_le_sq' (by linarith) hdiv
    linarith
  · rw [txGainDb_sidelobe (lt_of_lt_of_le hx1 hxy) hy2 hyMax]
    have hx_nonneg : 0 ≤ x / phiHalf := by positivity
    have hx_le : x / phiHalf ≤ 3 / 2 := (div_le_iff₀ hHalf).mpr (by linarith)
    have hsq : (x / phiHalf) ^ 2 ≤ (3 / 2) ^ 2 :=
      sq_le_sq' (by linarith) hx_le
    have hquad : 3 * (x / phiHalf) ^ 2 ≤ 27 / 4 := by linarith
    have harg : 1 ≤ 2 * y / (3 * phiHalf) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hlog : 0 ≤ Real.logb 10 (2 * y / (3 * phiHalf)) :=
      Real.logb_nonneg (by norm_num) harg
    linarith

/-- Antitonicity of the transmitter antenna gain `txGainDb` on `[0, phiMax]` when `0 < phiHalf`. -/
theorem txGainDb_antitoneOn (gMax phiHalf phiMax farSidelobe : ℝ)
    (hHalf : 0 < phiHalf) :
    AntitoneOn (txGainDb gMax phiHalf phiMax farSidelobe) (Set.Icc 0 phiMax) := by
  intro x hx y hy hxy
  rcases le_or_gt x phiHalf with hx1 | hx1
  · rw [txGainDb_mainlobe hx1]
    exact txGainDb_le_mainlobe hHalf hy.2
  · rcases le_or_gt x ((3 / 2) * phiHalf) with hx2 | hx2
    · exact txGainDb_le_transition hHalf hx1 hx2 hxy hy.2
    · have hy1 : phiHalf < y := lt_of_lt_of_le hx1 hxy
      have hy2 : (3 / 2) * phiHalf < y := lt_of_lt_of_le hx2 hxy
      rw [txGainDb_sidelobe hx1 hx2 hx.2, txGainDb_sidelobe hy1 hy2 hy.2]
      have hx0 : 0 < x := lt_trans hHalf hx1
      have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
      have hxarg : 0 < 2 * x / (3 * phiHalf) := by positivity
      have hyarg : 0 < 2 * y / (3 * phiHalf) := by positivity
      have harg_le : 2 * x / (3 * phiHalf) ≤ 2 * y / (3 * phiHalf) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hlog : Real.logb 10 (2 * x / (3 * phiHalf)) ≤
          Real.logb 10 (2 * y / (3 * phiHalf)) :=
        (Real.logb_le_logb (by norm_num) hxarg hyarg).mpr harg_le
      linarith

/-- Global antitonicity of `txGainDb` on `[0, ∞)` when `0 < phiHalf`, `(3 / 2) * phiHalf ≤ phiMax`,
and the far-out sidelobe level `farSidelobe` does not exceed the sidelobe value at `phiMax`. -/
theorem txGainDb_antitoneOn_Ici (gMax phiHalf phiMax farSidelobe : ℝ)
    (hHalf : 0 < phiHalf) (hMax : (3 / 2) * phiHalf ≤ phiMax)
    (hFar : farSidelobe ≤ gMax - 27 / 4 - 25 * Real.logb 10 (2 * phiMax / (3 * phiHalf))) :
    AntitoneOn (txGainDb gMax phiHalf phiMax farSidelobe) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hPhiMax : 0 < phiMax := lt_of_lt_of_le (by positivity) hMax
  have hAtMax : farSidelobe ≤ txGainDb gMax phiHalf phiMax farSidelobe phiMax := by
    rcases eq_or_lt_of_le hMax with heq | hlt
    · rw [txGainDb_transition (by linarith) heq.symm.le]
      have harg : 2 * phiMax / (3 * phiHalf) = 1 := by
        rw [← heq]
        field_simp
      have hsq : (phiMax / phiHalf) ^ 2 = 9 / 4 := by
        rw [← heq]
        field_simp
        norm_num
      rw [harg, Real.logb_one, mul_zero, sub_zero] at hFar
      rw [hsq]
      linarith
    · rw [txGainDb_sidelobe (by linarith) hlt le_rfl]
      exact hFar
  rcases le_or_gt y phiMax with hyMax | hyMax
  · exact txGainDb_antitoneOn gMax phiHalf phiMax farSidelobe hHalf
      ⟨hx, le_trans hxy hyMax⟩ ⟨hy, hyMax⟩ hxy
  · rw [txGainDb_far (by linarith) (by linarith) hyMax]
    rcases le_or_gt x phiMax with hxMax | hxMax
    · exact le_trans hAtMax
        (txGainDb_antitoneOn gMax phiHalf phiMax farSidelobe hHalf
          ⟨hx, hxMax⟩ ⟨hPhiMax.le, le_rfl⟩ hxMax)
    · rw [txGainDb_far (by linarith) (by linarith) hxMax]

/-- Antitonicity of the receiver antenna gain `rxGainDb` on `[0, psiMax]` when `0 < psiEdge`. -/
theorem rxGainDb_antitoneOn (gMax psiEdge psiMax farSidelobe : ℝ)
    (hEdge : 0 < psiEdge) :
    AntitoneOn (rxGainDb gMax psiEdge psiMax farSidelobe) (Set.Icc 0 psiMax) := by
  intro x hx y hy hxy
  rcases le_or_gt x psiEdge with hx1 | hx1
  · rw [rxGainDb_mainlobe hx1]
    rcases le_or_gt y psiEdge with hy1 | hy1
    · rw [rxGainDb_mainlobe hy1]
    · rw [rxGainDb_sidelobe hy1 hy.2]
      have harg : 1 ≤ y / psiEdge := (one_le_div hEdge).mpr hy1.le
      have hlog : 0 ≤ Real.logb 10 (y / psiEdge) := Real.logb_nonneg (by norm_num) harg
      linarith
  · have hy1 : psiEdge < y := lt_of_lt_of_le hx1 hxy
    rw [rxGainDb_sidelobe hx1 hx.2, rxGainDb_sidelobe hy1 hy.2]
    have hx0 : 0 < x := lt_trans hEdge hx1
    have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
    have hxarg : 0 < x / psiEdge := by positivity
    have hyarg : 0 < y / psiEdge := by positivity
    have harg_le : x / psiEdge ≤ y / psiEdge := div_le_div_of_nonneg_right hxy hEdge.le
    have hlog : Real.logb 10 (x / psiEdge) ≤ Real.logb 10 (y / psiEdge) :=
      (Real.logb_le_logb (by norm_num) hxarg hyarg).mpr harg_le
    linarith

/-- Global antitonicity of `rxGainDb` on `[0, ∞)` when `0 < psiEdge`, `psiEdge ≤ psiMax`,
and `farSidelobe` does not exceed the sidelobe gain at `psiMax`. -/
theorem rxGainDb_antitoneOn_Ici (gMax psiEdge psiMax farSidelobe : ℝ)
    (hEdge : 0 < psiEdge) (hMax : psiEdge ≤ psiMax)
    (hFar : farSidelobe ≤ gMax - 25 * Real.logb 10 (psiMax / psiEdge)) :
    AntitoneOn (rxGainDb gMax psiEdge psiMax farSidelobe) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hPsiMax : 0 < psiMax := lt_of_lt_of_le hEdge hMax
  have hAtMax : farSidelobe ≤ rxGainDb gMax psiEdge psiMax farSidelobe psiMax := by
    rcases eq_or_lt_of_le hMax with heq | hlt
    · rw [rxGainDb_mainlobe heq.symm.le]
      rw [← heq, div_self hEdge.ne', Real.logb_one, mul_zero, sub_zero] at hFar
      exact hFar
    · rw [rxGainDb_sidelobe hlt le_rfl]
      exact hFar
  rcases le_or_gt y psiMax with hyMax | hyMax
  · exact rxGainDb_antitoneOn gMax psiEdge psiMax farSidelobe hEdge
      ⟨hx, le_trans hxy hyMax⟩ ⟨hy, hyMax⟩ hxy
  · rw [rxGainDb_far (lt_of_le_of_lt hMax hyMax) hyMax]
    rcases le_or_gt x psiMax with hxMax | hxMax
    · exact le_trans hAtMax
        (rxGainDb_antitoneOn gMax psiEdge psiMax farSidelobe hEdge
          ⟨hx, hxMax⟩ ⟨hPsiMax.le, le_rfl⟩ hxMax)
    · rw [rxGainDb_far (lt_of_le_of_lt hMax hxMax) hxMax]

/-! ### Free-Space Path Loss and Channel Gain -/

/-- Free-space path loss `(4 π d f / c)^2` (in linear scale) for link distance `dist`, carrier
frequency `freq`, and propagation speed `speedOfLight`. -/
noncomputable def freeSpacePathLoss (dist freq speedOfLight : ℝ) : ℝ :=
  (4 * Real.pi * dist * freq / speedOfLight) ^ 2

/-- Definitional unfolding lemma for `freeSpacePathLoss`. -/
theorem freeSpacePathLoss_def (dist freq speedOfLight : ℝ) :
    freeSpacePathLoss dist freq speedOfLight = (4 * Real.pi * dist * freq / speedOfLight) ^ 2 :=
  rfl

/-- Simplification lemma for `freeSpacePathLoss`. -/
@[simp, grind =]
theorem freeSpacePathLoss_apply (dist freq speedOfLight : ℝ) :
    freeSpacePathLoss dist freq speedOfLight = (4 * Real.pi * dist * freq / speedOfLight) ^ 2 :=
  rfl

/-- Free-space path loss is always nonnegative. -/
theorem freeSpacePathLoss_nonneg (dist freq speedOfLight : ℝ) :
    0 ≤ freeSpacePathLoss dist freq speedOfLight :=
  sq_nonneg _

/-- Free-space path loss is strictly positive when distance, frequency, and speed of light are
all strictly positive. -/
theorem freeSpacePathLoss_pos {dist freq speedOfLight : ℝ}
    (hDist : 0 < dist) (hFreq : 0 < freq) (hC : 0 < speedOfLight) :
    0 < freeSpacePathLoss dist freq speedOfLight := by
  rw [freeSpacePathLoss_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Free-space path loss is strictly increasing in nonnegative link distance when `0 < freq` and
`0 < speedOfLight`. -/
theorem freeSpacePathLoss_strictMono_dist {freq speedOfLight : ℝ}
    (hFreq : 0 < freq) (hC : 0 < speedOfLight) :
    StrictMonoOn (fun dist => freeSpacePathLoss dist freq speedOfLight) (Set.Ici 0) := by
  intro d₁ hd₁ d₂ hd₂ hlt
  simp only [freeSpacePathLoss_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnonneg : 0 ≤ 4 * Real.pi * d₁ * freq / speedOfLight := by
    have : 0 ≤ d₁ := hd₁
    positivity
  have hlt_lin : 4 * Real.pi * d₁ * freq / speedOfLight <
      4 * Real.pi * d₂ * freq / speedOfLight := by
    gcongr
  exact sq_lt_sq' (by linarith) hlt_lin

/-- Downlink channel gain `(gTx * gRx) / (atmoLoss * pathLoss)` in linear scale. -/
noncomputable def channelGain (gTx gRx atmoLoss pathLoss : ℝ) : ℝ :=
  (gTx * gRx) / (atmoLoss * pathLoss)

/-- Definitional unfolding lemma for `channelGain`. -/
theorem channelGain_def (gTx gRx atmoLoss pathLoss : ℝ) :
    channelGain gTx gRx atmoLoss pathLoss = (gTx * gRx) / (atmoLoss * pathLoss) :=
  rfl

/-- Simplification lemma for `channelGain`. -/
@[simp, grind =]
theorem channelGain_apply (gTx gRx atmoLoss pathLoss : ℝ) :
    channelGain gTx gRx atmoLoss pathLoss = (gTx * gRx) / (atmoLoss * pathLoss) :=
  rfl

/-- Downlink channel gain is nonnegative when all constituent gains and losses are nonnegative. -/
theorem channelGain_nonneg {gTx gRx atmoLoss pathLoss : ℝ}
    (hTx : 0 ≤ gTx) (hRx : 0 ≤ gRx) (hAtmo : 0 ≤ atmoLoss) (hPath : 0 ≤ pathLoss) :
    0 ≤ channelGain gTx gRx atmoLoss pathLoss := by
  rw [channelGain_def]
  positivity

/-- Downlink channel gain is strictly positive when all constituent gains and losses are
strictly positive. -/
theorem channelGain_pos {gTx gRx atmoLoss pathLoss : ℝ}
    (hTx : 0 < gTx) (hRx : 0 < gRx) (hAtmo : 0 < atmoLoss) (hPath : 0 < pathLoss) :
    0 < channelGain gTx gRx atmoLoss pathLoss := by
  rw [channelGain_def]
  positivity

/-- Beam-index invariance of the downlink channel gain under perfect mainlobe alignment: if two
beams `b₁` and `b₂` have identical peak and sidelobe antenna parameters and both point directly
toward the user terminal (`u - s` is a positive multiple of each beam vector), then they induce
the exact same channel gain. -/
theorem channelGain_eq_of_aligned (b₁ b₂ s u : EuclideanSpace ℝ (Fin 3)) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (halign₁ : u - s = c₁ • b₁) (halign₂ : u - s = c₂ • b₂)
    (gTxMax phiHalf phiMax farSidelobeTx gRx atmoLoss pathLoss : ℝ)
    (hHalf : 0 ≤ phiHalf) :
    channelGain
      (dbiToLinear (txGainDb gTxMax phiHalf phiMax farSidelobeTx (offAxisAngle b₁ s u)))
      gRx atmoLoss pathLoss =
    channelGain
      (dbiToLinear (txGainDb gTxMax phiHalf phiMax farSidelobeTx (offAxisAngle b₂ s u)))
      gRx atmoLoss pathLoss := by
  rw [offAxisAngle_aligned_eq_zero b₁ s u hc₁ hb₁ halign₁,
    offAxisAngle_aligned_eq_zero b₂ s u hc₂ hb₂ halign₂,
    txGainDb_mainlobe hHalf]

/-! ### Intra-Satellite CCI, Inter-Satellite CCI, SINR, and Downlink Rate -/

/-- Intra-satellite co-channel interference power experienced on beam `b` from all other beams
`b' ≠ b` of the same satellite sharing the same frequency channel. -/
noncomputable def intraSatelliteCci {B : ℕ} (power : Fin B → ℝ) (gain : Fin B → ℝ) (b : Fin B) :
    ℝ :=
  ∑ b' ∈ Finset.univ.erase b, power b' * (gain b') ^ 2

/-- Definitional unfolding lemma for `intraSatelliteCci`. -/
theorem intraSatelliteCci_def {B : ℕ} (power gain : Fin B → ℝ) (b : Fin B) :
    intraSatelliteCci power gain b =
      ∑ b' ∈ Finset.univ.erase b, power b' * (gain b') ^ 2 :=
  rfl

/-- Simplification lemma for `intraSatelliteCci`. -/
@[simp, grind =]
theorem intraSatelliteCci_apply {B : ℕ} (power gain : Fin B → ℝ) (b : Fin B) :
    intraSatelliteCci power gain b =
      ∑ b' ∈ Finset.univ.erase b, power b' * (gain b') ^ 2 :=
  rfl

/-- Intra-satellite co-channel interference power is nonnegative when all beam powers are
nonnegative. -/
theorem intraSatelliteCci_nonneg {B : ℕ} {power gain : Fin B → ℝ}
    (hPower : ∀ b', 0 ≤ power b') (b : Fin B) :
    0 ≤ intraSatelliteCci power gain b := by
  rw [intraSatelliteCci_def]
  exact Finset.sum_nonneg fun b' _ => mul_nonneg (hPower b') (sq_nonneg _)

/-- Inter-satellite co-channel interference power aggregated across `S'` neighboring satellites,
each with `B'` spot beams sharing the frequency channel. -/
noncomputable def interSatelliteCci {S' B' : ℕ} (nbrPower : Fin S' → Fin B' → ℝ)
    (nbrGain : Fin S' → Fin B' → ℝ) : ℝ :=
  ∑ s' : Fin S', ∑ b' : Fin B', nbrPower s' b' * (nbrGain s' b') ^ 2

/-- Definitional unfolding lemma for `interSatelliteCci`. -/
theorem interSatelliteCci_def {S' B' : ℕ} (nbrPower nbrGain : Fin S' → Fin B' → ℝ) :
    interSatelliteCci nbrPower nbrGain =
      ∑ s' : Fin S', ∑ b' : Fin B', nbrPower s' b' * (nbrGain s' b') ^ 2 :=
  rfl

/-- Simplification lemma for `interSatelliteCci`. -/
@[simp, grind =]
theorem interSatelliteCci_apply {S' B' : ℕ} (nbrPower nbrGain : Fin S' → Fin B' → ℝ) :
    interSatelliteCci nbrPower nbrGain =
      ∑ s' : Fin S', ∑ b' : Fin B', nbrPower s' b' * (nbrGain s' b') ^ 2 :=
  rfl

/-- Inter-satellite co-channel interference power is nonnegative when all neighboring beam
powers are nonnegative. -/
theorem interSatelliteCci_nonneg {S' B' : ℕ} {nbrPower nbrGain : Fin S' → Fin B' → ℝ}
    (hPower : ∀ s' b', 0 ≤ nbrPower s' b') :
    0 ≤ interSatelliteCci nbrPower nbrGain := by
  rw [interSatelliteCci_def]
  exact Finset.sum_nonneg fun s' _ =>
    Finset.sum_nonneg fun b' _ => mul_nonneg (hPower s' b') (sq_nonneg _)

/-- Downlink signal-to-interference-and-noise ratio `(pSignal * gainSq) / (noisePower + intraCci +
interCci)`. -/
noncomputable def downlinkSinr (pSignal gainSq noisePower intraCci interCci : ℝ) : ℝ :=
  (pSignal * gainSq) / (noisePower + intraCci + interCci)

/-- Definitional unfolding lemma for `downlinkSinr`. -/
theorem downlinkSinr_def (pSignal gainSq noisePower intraCci interCci : ℝ) :
    downlinkSinr pSignal gainSq noisePower intraCci interCci =
      (pSignal * gainSq) / (noisePower + intraCci + interCci) :=
  rfl

/-- Simplification lemma for `downlinkSinr`. -/
@[simp, grind =]
theorem downlinkSinr_apply (pSignal gainSq noisePower intraCci interCci : ℝ) :
    downlinkSinr pSignal gainSq noisePower intraCci interCci =
      (pSignal * gainSq) / (noisePower + intraCci + interCci) :=
  rfl

/-- Downlink SINR is nonnegative when signal power, squared channel gain, noise power, and
co-channel interference powers are nonnegative. -/
theorem downlinkSinr_nonneg {pSignal gainSq noisePower intraCci interCci : ℝ}
    (hSig : 0 ≤ pSignal) (hGain : 0 ≤ gainSq)
    (hNoise : 0 ≤ noisePower) (hIntra : 0 ≤ intraCci) (hInter : 0 ≤ interCci) :
    0 ≤ downlinkSinr pSignal gainSq noisePower intraCci interCci := by
  rw [downlinkSinr_def]
  positivity

/-- Downlink SINR is monotone nondecreasing in transmit signal power. -/
theorem downlinkSinr_mono_signal {p₁ p₂ gainSq noisePower intraCci interCci : ℝ}
    (hp : p₁ ≤ p₂) (hGain : 0 ≤ gainSq)
    (hNoise : 0 ≤ noisePower) (hIntra : 0 ≤ intraCci) (hInter : 0 ≤ interCci) :
    downlinkSinr p₁ gainSq noisePower intraCci interCci ≤
      downlinkSinr p₂ gainSq noisePower intraCci interCci := by
  rw [downlinkSinr_def, downlinkSinr_def]
  have hden : 0 ≤ noisePower + intraCci + interCci := by positivity
  gcongr

/-- Downlink SINR is antitone in intra-satellite and inter-satellite co-channel interference
when total baseline noise-plus-interference power is strictly positive. -/
theorem downlinkSinr_anti_interference
    {pSignal gainSq noisePower intra₁ intra₂ inter₁ inter₂ : ℝ}
    (hSig : 0 ≤ pSignal) (hGain : 0 ≤ gainSq)
    (hDenom : 0 < noisePower + intra₁ + inter₁)
    (hIntra : intra₁ ≤ intra₂) (hInter : inter₁ ≤ inter₂) :
    downlinkSinr pSignal gainSq noisePower intra₂ inter₂ ≤
      downlinkSinr pSignal gainSq noisePower intra₁ inter₁ := by
  rw [downlinkSinr_def, downlinkSinr_def]
  have hnum : 0 ≤ pSignal * gainSq := mul_nonneg hSig hGain
  exact div_le_div_of_nonneg_left hnum hDenom (by linarith)

/-- Aggregate downlink Shannon data rate across `B` spot beams and `M` frequency channels of
bandwidth `beta`, summing over beams assigned to the user terminal (`beamAssigned b = true`). -/
noncomputable def downlinkRate {B M : ℕ} (beta : ℝ) (beamAssigned : Fin B → Bool)
    (sinr : Fin B → Fin M → ℝ) : ℝ :=
  ∑ b : Fin B, ∑ m : Fin M, if beamAssigned b then beta * Real.logb 2 (1 + sinr b m) else 0

/-- Definitional unfolding lemma for `downlinkRate`. -/
theorem downlinkRate_def {B M : ℕ} (beta : ℝ) (beamAssigned : Fin B → Bool)
    (sinr : Fin B → Fin M → ℝ) :
    downlinkRate beta beamAssigned sinr =
      ∑ b : Fin B, ∑ m : Fin M, if beamAssigned b then beta * Real.logb 2 (1 + sinr b m) else 0 :=
  rfl

/-- Simplification lemma for `downlinkRate`. -/
@[simp, grind =]
theorem downlinkRate_apply {B M : ℕ} (beta : ℝ) (beamAssigned : Fin B → Bool)
    (sinr : Fin B → Fin M → ℝ) :
    downlinkRate beta beamAssigned sinr =
      ∑ b : Fin B, ∑ m : Fin M, if beamAssigned b then beta * Real.logb 2 (1 + sinr b m) else 0 :=
  rfl

/-- Downlink data rate is nonnegative when channel bandwidth and all SINR values are
nonnegative. -/
theorem downlinkRate_nonneg {B M : ℕ} {beta : ℝ} {beamAssigned : Fin B → Bool}
    {sinr : Fin B → Fin M → ℝ} (hBeta : 0 ≤ beta) (hSinr : ∀ b m, 0 ≤ sinr b m) :
    0 ≤ downlinkRate beta beamAssigned sinr := by
  rw [downlinkRate_def]
  refine Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun m _ => ?_
  split_ifs
  · have hlog : 0 ≤ Real.logb 2 (1 + sinr b m) :=
      Real.logb_nonneg (by norm_num) (by linarith [hSinr b m])
    exact mul_nonneg hBeta hlog
  · exact le_rfl

/-- Downlink data rate vanishes when no spot beam is assigned to the user terminal. -/
theorem downlinkRate_eq_zero_of_unassigned {B M : ℕ} (beta : ℝ)
    {beamAssigned : Fin B → Bool} (hUnassigned : ∀ b, beamAssigned b = false)
    (sinr : Fin B → Fin M → ℝ) :
    downlinkRate beta beamAssigned sinr = 0 := by
  rw [downlinkRate_def]
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => ?_
  simp [hUnassigned b]

/-- Downlink data rate is monotone nondecreasing in the per-beam-channel SINR values. -/
theorem downlinkRate_mono_sinr {B M : ℕ} {beta : ℝ} {beamAssigned : Fin B → Bool}
    {sinr₁ sinr₂ : Fin B → Fin M → ℝ} (hBeta : 0 ≤ beta)
    (hSinr₁ : ∀ b m, 0 ≤ sinr₁ b m) (hle : ∀ b m, sinr₁ b m ≤ sinr₂ b m) :
    downlinkRate beta beamAssigned sinr₁ ≤ downlinkRate beta beamAssigned sinr₂ := by
  rw [downlinkRate_def, downlinkRate_def]
  refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun m _ => ?_
  split_ifs
  · refine mul_le_mul_of_nonneg_left ?_ hBeta
    exact (Real.logb_le_logb (by norm_num) (by linarith [hSinr₁ b m])
      (by linarith [hSinr₁ b m, hle b m])).mpr (by linarith [hle b m])
  · exact le_rfl

/-- Downlink data rate is strictly positive whenever `0 < beta`, `0 < noisePower`, all powers
and interference terms are nonnegative, and at least one assigned beam-channel pair has
strictly positive signal power and nonzero channel gain. -/
theorem downlinkRate_pos_of_assigned {B M : ℕ} {beta noisePower : ℝ}
    {beamAssigned : Fin B → Bool}
    {pSignal gain intraCci interCci : Fin B → Fin M → ℝ}
    (hBeta : 0 < beta) (hNoise : 0 < noisePower)
    (hPower : ∀ b m, 0 ≤ pSignal b m)
    (hIntra : ∀ b m, 0 ≤ intraCci b m)
    (hInter : ∀ b m, 0 ≤ interCci b m)
    (hActive : ∃ b₀ m₀, beamAssigned b₀ = true ∧ 0 < pSignal b₀ m₀ ∧ gain b₀ m₀ ≠ 0) :
    0 < downlinkRate beta beamAssigned
      (fun b m => downlinkSinr (pSignal b m) (gain b m ^ 2) noisePower
        (intraCci b m) (interCci b m)) := by
  obtain ⟨b₀, m₀, hb₀, hp₀, hg₀⟩ := hActive
  let sinr : Fin B → Fin M → ℝ := fun b m =>
    downlinkSinr (pSignal b m) (gain b m ^ 2) noisePower (intraCci b m) (interCci b m)
  have hsinr_nonneg : ∀ b m, 0 ≤ sinr b m := fun b m =>
    downlinkSinr_nonneg (hPower b m) (sq_nonneg _) hNoise.le (hIntra b m) (hInter b m)
  have hterm_nonneg : ∀ b m,
      0 ≤ (if beamAssigned b then beta * Real.logb 2 (1 + sinr b m) else 0) := by
    intro b m
    split_ifs
    · exact mul_nonneg hBeta.le (Real.logb_nonneg (by norm_num) (by linarith [hsinr_nonneg b m]))
    · exact le_rfl
  have hsinr₀_pos : 0 < sinr b₀ m₀ := by
    simp only [sinr, downlinkSinr_def]
    have hg_sq : 0 < gain b₀ m₀ ^ 2 := sq_pos_of_ne_zero hg₀
    have hden : 0 < noisePower + intraCci b₀ m₀ + interCci b₀ m₀ := by
      linarith [hIntra b₀ m₀, hInter b₀ m₀]
    positivity
  have hterm₀_pos :
      0 < (if beamAssigned b₀ then beta * Real.logb 2 (1 + sinr b₀ m₀) else 0) := by
    simp only [hb₀, ↓reduceIte]
    have hlog : 0 < Real.logb 2 (1 + sinr b₀ m₀) :=
      Real.logb_pos (by norm_num) (by linarith)
    exact mul_pos hBeta hlog
  have hinner_le : (if beamAssigned b₀ then beta * Real.logb 2 (1 + sinr b₀ m₀) else 0) ≤
      ∑ m : Fin M, (if beamAssigned b₀ then beta * Real.logb 2 (1 + sinr b₀ m) else 0) :=
    Finset.single_le_sum (fun m _ => hterm_nonneg b₀ m) (Finset.mem_univ m₀)
  have houter_le :
      (∑ m : Fin M, (if beamAssigned b₀ then beta * Real.logb 2 (1 + sinr b₀ m) else 0)) ≤
      downlinkRate beta beamAssigned sinr := by
    rw [downlinkRate_def]
    exact Finset.single_le_sum
      (f := fun b => ∑ m : Fin M, if beamAssigned b then beta * Real.logb 2 (1 + sinr b m) else 0)
      (fun b _ => Finset.sum_nonneg fun m _ => hterm_nonneg b m) (Finset.mem_univ b₀)
  exact lt_of_lt_of_le hterm₀_pos (le_trans hinner_le houter_le)

/-! ### Equivalent Power Flux Density (EPFD) -/

/-- Equivalent power flux density (EPFD) induced at a protected user terminal over a single
beam-channel pair, vanishing when the protected terminal does not occupy that channel. -/
noncomputable def beamChannelEpfd (protActive : Bool)
    (power gTxProt distProt gRxProt gRxMax : ℝ) : ℝ :=
  if protActive then power * (gTxProt / (4 * Real.pi * distProt ^ 2)) * (gRxProt / gRxMax) else 0

/-- Definitional unfolding lemma for `beamChannelEpfd`. -/
theorem beamChannelEpfd_def (protActive : Bool) (power gTxProt distProt gRxProt gRxMax : ℝ) :
    beamChannelEpfd protActive power gTxProt distProt gRxProt gRxMax =
      if protActive then power * (gTxProt / (4 * Real.pi * distProt ^ 2)) * (gRxProt / gRxMax)
      else 0 :=
  rfl

/-- Simplification lemma for `beamChannelEpfd`. -/
@[simp, grind =]
theorem beamChannelEpfd_apply (protActive : Bool) (power gTxProt distProt gRxProt gRxMax : ℝ) :
    beamChannelEpfd protActive power gTxProt distProt gRxProt gRxMax =
      if protActive then power * (gTxProt / (4 * Real.pi * distProt ^ 2)) * (gRxProt / gRxMax)
      else 0 :=
  rfl

/-- Single beam-channel EPFD is nonnegative when transmit power and antenna gains are
nonnegative. -/
theorem beamChannelEpfd_nonneg {protActive : Bool} {power gTxProt distProt gRxProt gRxMax : ℝ}
    (hPower : 0 ≤ power) (hTx : 0 ≤ gTxProt) (hRx : 0 ≤ gRxProt) (hRxMax : 0 ≤ gRxMax) :
    0 ≤ beamChannelEpfd protActive power gTxProt distProt gRxProt gRxMax := by
  rw [beamChannelEpfd_def]
  split_ifs
  · have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  · exact le_rfl

/-- Total satellite EPFD at a protected user terminal summed over all `B` spot beams and `M`
frequency channels. -/
noncomputable def totalSatelliteEpfd {B M : ℕ} (protActive : Fin M → Bool)
    (power : Fin B → Fin M → ℝ) (gTxProt : Fin B → ℝ) (distProt gRxProt gRxMax : ℝ) : ℝ :=
  ∑ b : Fin B, ∑ m : Fin M,
    beamChannelEpfd (protActive m) (power b m) (gTxProt b) distProt gRxProt gRxMax

/-- Definitional unfolding lemma for `totalSatelliteEpfd`. -/
theorem totalSatelliteEpfd_def {B M : ℕ} (protActive : Fin M → Bool) (power : Fin B → Fin M → ℝ)
    (gTxProt : Fin B → ℝ) (distProt gRxProt gRxMax : ℝ) :
    totalSatelliteEpfd protActive power gTxProt distProt gRxProt gRxMax =
      ∑ b : Fin B, ∑ m : Fin M,
        beamChannelEpfd (protActive m) (power b m) (gTxProt b) distProt gRxProt gRxMax :=
  rfl

/-- Simplification lemma for `totalSatelliteEpfd`. -/
@[simp, grind =]
theorem totalSatelliteEpfd_apply {B M : ℕ} (protActive : Fin M → Bool)
    (power : Fin B → Fin M → ℝ) (gTxProt : Fin B → ℝ) (distProt gRxProt gRxMax : ℝ) :
    totalSatelliteEpfd protActive power gTxProt distProt gRxProt gRxMax =
      ∑ b : Fin B, ∑ m : Fin M,
        beamChannelEpfd (protActive m) (power b m) (gTxProt b) distProt gRxProt gRxMax :=
  rfl

/-- Total satellite EPFD is nonnegative when all transmit powers and antenna gains are
nonnegative. -/
theorem totalSatelliteEpfd_nonneg {B M : ℕ} {protActive : Fin M → Bool}
    {power : Fin B → Fin M → ℝ} {gTxProt : Fin B → ℝ} {distProt gRxProt gRxMax : ℝ}
    (hPower : ∀ b m, 0 ≤ power b m) (hTx : ∀ b, 0 ≤ gTxProt b)
    (hRx : 0 ≤ gRxProt) (hRxMax : 0 ≤ gRxMax) :
    0 ≤ totalSatelliteEpfd protActive power gTxProt distProt gRxProt gRxMax := by
  rw [totalSatelliteEpfd_def]
  exact Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun m _ => beamChannelEpfd_nonneg (hPower b m) (hTx b) hRx hRxMax

/-- Total satellite EPFD vanishes when the protected user terminal occupies none of the `M`
frequency channels. -/
theorem totalSatelliteEpfd_eq_zero_of_inactive {B M : ℕ} {protActive : Fin M → Bool}
    (hInactive : ∀ m, protActive m = false) (power : Fin B → Fin M → ℝ)
    (gTxProt : Fin B → ℝ) (distProt gRxProt gRxMax : ℝ) :
    totalSatelliteEpfd protActive power gTxProt distProt gRxProt gRxMax = 0 := by
  rw [totalSatelliteEpfd_def]
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => ?_
  simp [hInactive m]

/-- Each beam-channel EPFD contribution is bounded above by the total satellite EPFD when all
powers and antenna gains are nonnegative. -/
theorem beamChannelEpfd_le_totalSatelliteEpfd {B M : ℕ} {protActive : Fin M → Bool}
    {power : Fin B → Fin M → ℝ} {gTxProt : Fin B → ℝ} {distProt gRxProt gRxMax : ℝ}
    (hPower : ∀ b' m', 0 ≤ power b' m') (hTx : ∀ b', 0 ≤ gTxProt b')
    (hRx : 0 ≤ gRxProt) (hRxMax : 0 ≤ gRxMax) (b : Fin B) (m : Fin M) :
    beamChannelEpfd (protActive m) (power b m) (gTxProt b) distProt gRxProt gRxMax ≤
      totalSatelliteEpfd protActive power gTxProt distProt gRxProt gRxMax := by
  rw [totalSatelliteEpfd_def]
  have hinner :
      beamChannelEpfd (protActive m) (power b m) (gTxProt b) distProt gRxProt gRxMax ≤
        ∑ m' : Fin M,
          beamChannelEpfd (protActive m') (power b m') (gTxProt b) distProt gRxProt gRxMax :=
    Finset.single_le_sum
      (fun m' _ => beamChannelEpfd_nonneg (hPower b m') (hTx b) hRx hRxMax)
      (Finset.mem_univ m)
  have houter :
      (∑ m' : Fin M,
        beamChannelEpfd (protActive m') (power b m') (gTxProt b) distProt gRxProt gRxMax) ≤
      ∑ b' : Fin B, ∑ m' : Fin M,
        beamChannelEpfd (protActive m') (power b' m') (gTxProt b') distProt gRxProt gRxMax :=
    Finset.single_le_sum
      (f := fun b' => ∑ m' : Fin M,
        beamChannelEpfd (protActive m') (power b' m') (gTxProt b') distProt gRxProt gRxMax)
      (fun b' _ => Finset.sum_nonneg fun m' _ =>
        beamChannelEpfd_nonneg (hPower b' m') (hTx b') hRx hRxMax)
      (Finset.mem_univ b)
  exact le_trans hinner houter

/-- Per-beam-channel transmit power cap implied by the aggregate EPFD threshold constraint
`totalSatelliteEpfd ... ≤ kappa` on any active protected channel `m` with positive geometric
and antenna gains. -/
theorem power_le_of_totalSatelliteEpfd_le {B M : ℕ} {protActive : Fin M → Bool}
    {power : Fin B → Fin M → ℝ} {gTxProt : Fin B → ℝ} {distProt gRxProt gRxMax kappa : ℝ}
    (hEpfd : totalSatelliteEpfd protActive power gTxProt distProt gRxProt gRxMax ≤ kappa)
    (hPower : ∀ b' m', 0 ≤ power b' m') (hTx : ∀ b', 0 ≤ gTxProt b')
    (hRx : 0 < gRxProt) (hRxMax : 0 < gRxMax) (hDist : 0 < distProt)
    {b : Fin B} {m : Fin M} (hActive : protActive m = true) (hTxPos : 0 < gTxProt b) :
    power b m ≤ kappa * (4 * Real.pi * distProt ^ 2 * gRxMax) / (gTxProt b * gRxProt) := by
  have hsingle :
      beamChannelEpfd (protActive m) (power b m) (gTxProt b) distProt gRxProt gRxMax ≤ kappa :=
    le_trans
      (beamChannelEpfd_le_totalSatelliteEpfd hPower hTx hRx.le hRxMax.le b m)
      hEpfd
  simp only [beamChannelEpfd_def, hActive, ↓reduceIte] at hsingle
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < gTxProt b * gRxProt := mul_pos hTxPos hRx
  rw [le_div_iff₀ hden]
  have hmul :
      power b m * (gTxProt b * gRxProt) =
        (power b m * (gTxProt b / (4 * Real.pi * distProt ^ 2)) * (gRxProt / gRxMax)) *
          (4 * Real.pi * distProt ^ 2 * gRxMax) := by
    field_simp
  rw [hmul]
  exact mul_le_mul_of_nonneg_right hsingle (by positivity)

end Papers.arxiv_2411_09600
