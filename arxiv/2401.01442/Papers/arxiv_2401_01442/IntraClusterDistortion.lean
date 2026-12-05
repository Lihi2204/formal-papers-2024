module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Viktoria
   Fodor, "Hierarchical Over-the-Air Federated Learning with Awareness of Interference and Data
   Heterogeneity", arXiv:2401.01442 (v1), https://arxiv.org/abs/2401.01442. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_01442/README.md.
-/

public import Papers.arxiv_2401_01442.SystemModel
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intra-Cluster Transmission Decomposition, Optimal Normalization, and Distortion Scaling

This module formalizes Section IV (Equations (7)–(19), Theorem 2, and Remarks 1–2) of
Seyed Mohammad Azimi-Abarghouyi and Viktoria Fodor, *Hierarchical Over-the-Air Federated
Learning with Awareness of Interference and Data Heterogeneity* (`arXiv:2401.01442v1`),
under standard Lean axioms.

## Main declarations

- `truncatedPowerAlloc`, `uplinkReceivedSignal`, `intraDownlinkReceivedSignal`,
  `uplinkReceivedPower`, `intraClusterGradientEstimate`, `intraUplinkError`,
  `intraDownlinkError`, and `intraClusterGradientEstimate_eq_true_add_errors`:
  analog uplink/downlink received signals with truncated channel inversion and the exact
  decomposition of the recovered intra-cluster gradient into ground-truth average plus
  normalized uplink and downlink error vectors.
- `downlinkInterferenceFactor`, `integral_Ioi_rpow_one_sub_alpha`,
  `downlinkInterferenceFactor_eq_integral`, `intraUplinkMse`, `intraDownlinkMse`, and
  `intraClusterDistortion`: improper radial integral evaluation for the downlink interference
  factor $\beta = \frac{2\pi \lambda_{\mathrm{p}} \sigma_{\mathrm{d}}^2}{(\alpha - 2)
  r_0^{\alpha - 2}}$ and intra-cluster mean squared error decomposition.
- `optimalIntraNormalizingFactor`, `minIntraClusterDistortion`,
  `intraClusterDistortion_quadratic_expansion`, `deriv_intraClusterDistortion_optimal_eq_zero`,
  and `optimalIntraNormalizingFactor_isMin`: first-order stationarity and global quadratic
  optimality of the intra-cluster receive normalizing factor
  $\vartheta_{\mathrm{d}_{\mathbf{y}_0}}^{\mathbf{o}}$.
- `minIntraClusterDistortion_gap_isTheta_inv_sq`, `fixedNormIntraClusterDistortion_isTheta_sq`,
  `iidUplinkDistortion`, `iidDownlinkDistortion`, `minIntraClusterDistortion_iid_eq`,
  `iidUplinkDistortion_isBigO`, `iidDownlinkDistortion_isBigO`, and
  `minIntraClusterDistortion_iid_isBigO`: asymptotic scaling in cluster density
  $\lambda_{\mathrm{p}}$ and active cluster size $|\mathcal{A}^{\mathbf{o}}|$, together with
  the i.i.d. distortion split.

## Source correspondence

All references are to `HierOtA_conf7.tex` (`arXiv:2401.01442v1`,
Section IV, lines 193–294):
- `uplinkReceivedSignal`, `truncatedPowerAlloc`: Equation (7) (`\label{uplink}`, lines 194–200).
- `intraDownlinkReceivedSignal`: Equation (8) (`\label{intradownlink}`, line 206).
- `uplinkReceivedPower`: Equation (9) (`\label{power}`, line 211).
- `intraClusterGradientEstimate`: Equation (11) (`\label{intraestimate1}`, line 231).
- `intraClusterGradientEstimate_eq_true_add_errors`: Equation (12) (`\label{intraestimate}`,
  line 236).
- `intraUplinkError`, `intraDownlinkError`: Equations (13)–(14) (`\label{intrauplinkerror}`,
  `\label{intradownlinkerror}`, lines 242–249).
- `intraUplinkMse`, `intraDownlinkMse`, `intraClusterDistortion`: Equation (15)
  (`\label{factor_opt}`, line 252).
- `downlinkInterferenceFactor`, `integral_Ioi_rpow_one_sub_alpha`,
  `downlinkInterferenceFactor_eq_integral`: Equation (16) (`\label{downlink_error_derive}`,
  lines 258–262).
- `optimalIntraNormalizingFactor`, `deriv_intraClusterDistortion_optimal_eq_zero`,
  `optimalIntraNormalizingFactor_isMin`: Theorem 2, Equation (17) (`\label{intra_dowlik_norm}`,
  lines 266–276).
- `minIntraClusterDistortion`, `intraClusterDistortion_optimal_eq_min`: Equation (18)
  (`\label{remark}`, lines 279–281).
- `minIntraClusterDistortion_gap_isTheta_inv_sq`, `fixedNormIntraClusterDistortion_isTheta_sq`:
  Remark 1 (lines 282–284).
- `iidUplinkDistortion`, `iidDownlinkDistortion`, `minIntraClusterDistortion_iid_eq`:
  Equation (19) (lines 286–290).
- `iidUplinkDistortion_isBigO`, `iidDownlinkDistortion_isBigO`,
  `minIntraClusterDistortion_iid_isBigO`: Remark 2 (lines 291–293).
-/

namespace Papers.arxiv_2401_01442

public section

open MeasureTheory Filter Asymptotics

/-! ### Uplink and Downlink Signal Decomposition (Equations (7)–(14)) -/

/-- The all-ones vector $\mathbf{1} \in \mathbb{C}^d$ used to restore per-device data means. -/
noncomputable def allOnesVec (d : ℕ) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℂ))

/-- Truncated channel-inversion transmit precoder
$p_{\mathbf{y}}^{\mathbf{x}} = \sqrt{\rho} /
(\|\mathbf{y}\|^{-\alpha/2} f_{\mathbf{y}\mathbf{x}}^{\mathbf{x}})$
when $|f_{\mathbf{y}\mathbf{x}}^{\mathbf{x}}|^2 \ge \mathrm{th}_1$ and $0$ otherwise. -/
noncomputable def truncatedPowerAlloc (ρ th₁ : ℝ) (y : PlanarPoint) (α : ℝ) (f : ℂ) : ℂ :=
  if th₁ ≤ Complex.normSq f then
    (Real.sqrt ρ : ℂ) / ((pathLossAmp α y : ℂ) * f)
  else 0

theorem truncatedPowerAlloc_def :
    truncatedPowerAlloc = fun ρ th₁ y α f ↦
      if th₁ ≤ Complex.normSq f then
        (Real.sqrt ρ : ℂ) / ((pathLossAmp α y : ℂ) * f)
      else 0 := by
  unfold truncatedPowerAlloc
  rfl

@[simp]
theorem truncatedPowerAlloc_apply (ρ th₁ : ℝ) (y : PlanarPoint) (α : ℝ) (f : ℂ) :
    truncatedPowerAlloc ρ th₁ y α f =
      if th₁ ≤ Complex.normSq f then
        (Real.sqrt ρ : ℂ) / ((pathLossAmp α y : ℂ) * f)
      else 0 := by
  unfold truncatedPowerAlloc
  rfl

theorem truncatedPowerAlloc_of_ge {ρ th₁ : ℝ} {y : PlanarPoint} {α : ℝ} {f : ℂ}
    (hf : th₁ ≤ Complex.normSq f) :
    truncatedPowerAlloc ρ th₁ y α f =
      (Real.sqrt ρ : ℂ) / ((pathLossAmp α y : ℂ) * f) := by
  rw [truncatedPowerAlloc_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hf h

theorem truncatedPowerAlloc_of_lt {ρ th₁ : ℝ} {y : PlanarPoint} {α : ℝ} {f : ℂ}
    (hf : ¬ th₁ ≤ Complex.normSq f) :
    truncatedPowerAlloc ρ th₁ y α f = 0 := by
  rw [truncatedPowerAlloc_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hf

/-- Analog over-the-air uplink signal $\mathbf{v}_{\mathrm{u}}^{\mathbf{z}}$ received at server
$\mathbf{z}$ from intra-cluster devices $\mathcal{N}^{\mathbf{z}}$ and interfering clusters
$\Phi_{\mathrm{p}} \setminus \{\mathbf{z}\}$. -/
noncomputable def uplinkReceivedSignal {κ ι : Type*} [DecidableEq κ] {d : ℕ}
    (Φ : Finset κ) (z : κ) (posCluster : κ → PlanarPoint) (N : κ → Finset ι)
    (posDev : κ → ι → PlanarPoint) (p : κ → ι → ℂ) (f : κ → ι → κ → ℂ)
    (sBar : κ → ι → EuclideanSpace ℂ (Fin d)) (α : ℝ) : EuclideanSpace ℂ (Fin d) :=
  (∑ y ∈ N z, (p z y * (pathLossAmp α (posDev z y) : ℂ) * f z y z) • sBar z y) +
    ∑ x ∈ Φ.erase z, ∑ y ∈ N x,
      (p x y * (pathLossAmp α (posCluster x + posDev x y - posCluster z) : ℂ) * f x y z) •
        sBar x y

@[simp]
theorem uplinkReceivedSignal_apply {κ ι : Type*} [DecidableEq κ] {d : ℕ}
    (Φ : Finset κ) (z : κ) (posCluster : κ → PlanarPoint) (N : κ → Finset ι)
    (posDev : κ → ι → PlanarPoint) (p : κ → ι → ℂ) (f : κ → ι → κ → ℂ)
    (sBar : κ → ι → EuclideanSpace ℂ (Fin d)) (α : ℝ) :
    uplinkReceivedSignal Φ z posCluster N posDev p f sBar α =
      (∑ y ∈ N z, (p z y * (pathLossAmp α (posDev z y) : ℂ) * f z y z) • sBar z y) +
        ∑ x ∈ Φ.erase z, ∑ y ∈ N x,
          (p x y * (pathLossAmp α (posCluster x + posDev x y - posCluster z) : ℂ) * f x y z) •
            sBar x y := by
  unfold uplinkReceivedSignal
  rfl

/-- Uplink received signal at the origin cluster $\mathbf{o}$ under truncated channel inversion. -/
theorem uplinkReceivedSignal_truncated {κ ι : Type*} [DecidableEq κ] {d : ℕ}
    (Φ : Finset κ) (o : κ) (posCluster : κ → PlanarPoint) (N : κ → Finset ι)
    (posDev : κ → ι → PlanarPoint) (p : κ → ι → ℂ) (f : κ → ι → κ → ℂ)
    (sBar : κ → ι → EuclideanSpace ℂ (Fin d)) (ρ th₁ α : ℝ)
    (hpos₀ : posCluster o = 0)
    (hp : ∀ x y, p x y = truncatedPowerAlloc ρ th₁ (posDev x y) α (f x y x))
    (hy_pos : ∀ x y, 0 < ‖posDev x y‖)
    (hf_ne : ∀ x y, th₁ ≤ Complex.normSq (f x y x) → f x y x ≠ 0) :
    uplinkReceivedSignal Φ o posCluster N posDev p f sBar α =
      (Real.sqrt ρ : ℂ) • ∑ y ∈ activeDevices (N o) (fun y ↦ f o y o) th₁, sBar o y +
        (Real.sqrt ρ : ℂ) • ∑ x ∈ Φ.erase o,
          ∑ y ∈ activeDevices (N x) (fun y ↦ f x y x) th₁,
            (((pathLossAmp α (posCluster x + posDev x y) : ℂ) /
              (pathLossAmp α (posDev x y) : ℂ)) * (f x y o / f x y x)) • sBar x y := by
  classical
  have hterm : ∀ (x z : κ) (y : ι) (u : PlanarPoint),
      (p x y * (pathLossAmp α u : ℂ) * f x y z) • sBar x y =
        if th₁ ≤ Complex.normSq (f x y x) then
          (Real.sqrt ρ : ℂ) •
            ((((pathLossAmp α u : ℂ) / (pathLossAmp α (posDev x y) : ℂ)) *
              (f x y z / f x y x)) • sBar x y)
        else 0 := by
    intro x z y u
    rw [hp]
    by_cases hact : th₁ ≤ Complex.normSq (f x y x)
    · rw [truncatedPowerAlloc_of_ge hact, ite_eq_left_iff.mpr (fun h ↦ absurd hact h), smul_smul]
      have hamp : (pathLossAmp α (posDev x y) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pathLossAmp_pos (hy_pos x y)).ne'
      have hf0 : f x y x ≠ 0 := hf_ne x y hact
      congr 1
      field_simp [hamp, hf0]
    · rw [truncatedPowerAlloc_of_lt hact, ite_eq_right_iff.mpr (fun h ↦ absurd h hact),
        zero_mul, zero_mul, zero_smul]
  unfold uplinkReceivedSignal
  congr 1
  · rw [Finset.smul_sum, activeDevices_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hterm o o y (posDev o y)]
    split_ifs with hact
    · have hamp : (pathLossAmp α (posDev o y) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pathLossAmp_pos (hy_pos o y)).ne'
      have hf0 : f o y o ≠ 0 := hf_ne o y hact
      rw [div_self hamp, div_self hf0, one_mul, one_smul]
    · rfl
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.smul_sum, activeDevices_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hpos₀, sub_zero, hterm x o y (posCluster x + posDev x y)]

/-- Intra-cluster analog downlink signal $\mathbf{v}_{\mathrm{d}_{\mathbf{y}_0}}^{\mathbf{o}}$
received at reference device $\mathbf{y}_0$ when all servers broadcast simultaneously. -/
noncomputable def intraDownlinkReceivedSignal {κ : Type*} {d : ℕ}
    (Φ : Finset κ) (posCluster : κ → PlanarPoint) (y₀ : PlanarPoint)
    (Pd α : ℝ) (varVu : κ → ℝ) (fDown : κ → ℂ)
    (vu : κ → EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  ∑ x ∈ Φ,
    ((Real.sqrt (Pd / varVu x) : ℂ) *
      (pathLossAmp α (posCluster x + y₀) : ℂ) * fDown x) • vu x

/-- Second-moment uplink received signal power
$\mathbb{E}[\|\mathbf{v}_{\mathrm{u}}^{\mathbf{x}}\|^2] =
\rho |\mathcal{A}^{\mathbf{x}}| + \Psi$. -/
def uplinkReceivedPower (ρ Ψ : ℝ) (nA : ℕ) : ℝ :=
  ρ * (nA : ℝ) + Ψ

theorem uplinkReceivedPower_def :
    uplinkReceivedPower = fun ρ Ψ (nA : ℕ) ↦ ρ * (nA : ℝ) + Ψ := by
  unfold uplinkReceivedPower
  rfl

@[simp]
theorem uplinkReceivedPower_apply (ρ Ψ : ℝ) (nA : ℕ) :
    uplinkReceivedPower ρ Ψ nA = ρ * (nA : ℝ) + Ψ := by
  unfold uplinkReceivedPower
  rfl

/-- Denormalized intra-cluster gradient estimate $\mathbf{g}_{\mathbf{y}_0}^{\mathbf{o}}$
recovered at the reference device $\mathbf{y}_0$ with receive normalizing factor $\vartheta$. -/
noncomputable def intraClusterGradientEstimate {ι : Type*} {d : ℕ}
    (A : Finset ι) (vd : EuclideanSpace ℂ (Fin d))
    (ρ Pd varVu₀ α : ℝ) (fDown₀ : ℂ) (y₀ : PlanarPoint) (μg : ι → ℂ)
    (ϑ : ℝ) : EuclideanSpace ℂ (Fin d) :=
  ((ϑ : ℂ) / ((Real.sqrt ρ : ℂ) * (Real.sqrt (Pd / varVu₀) : ℂ) *
    (A.card : ℂ) * fDown₀ * (pathLossAmp α y₀ : ℂ))) • vd +
    ((1 : ℂ) / (A.card : ℂ)) • ∑ y ∈ A, μg y • allOnesVec d

/-- Intra-cluster uplink aggregation error vector $\boldsymbol{\epsilon}_{\mathrm{u}}^{\mathbf{o}}$
arising from heterogeneous local gradient scales and inter-cluster uplink interference. -/
noncomputable def intraUplinkError {κ ι : Type*} [DecidableEq κ] {d : ℕ}
    (Φ : Finset κ) (o : κ) (posCluster : κ → PlanarPoint) (N : κ → Finset ι)
    (posDev : κ → ι → PlanarPoint) (f : κ → ι → κ → ℂ)
    (gBar : κ → ι → EuclideanSpace ℂ (Fin d)) (σg : ι → ℝ)
    (th₁ α ϑ : ℝ) : EuclideanSpace ℂ (Fin d) :=
  (∑ y ∈ activeDevices (N o) (fun y ↦ f o y o) th₁,
    ((ϑ - σg y : ℝ) : ℂ) • gBar o y) +
    (ϑ : ℂ) • ∑ x ∈ Φ.erase o,
      ∑ y ∈ activeDevices (N x) (fun y ↦ f x y x) th₁,
        (((pathLossAmp α (posCluster x + posDev x y) : ℂ) /
          (pathLossAmp α (posDev x y) : ℂ)) * (f x y o / f x y x)) • gBar x y

/-- Intra-cluster downlink interference error vector
$\boldsymbol{\epsilon}_{\mathrm{d}_{\mathbf{y}_0}}^{\mathbf{o}}$ from simultaneous
transmissions of non-reference edge servers
$\mathbf{x} \in \Phi_{\mathrm{p}} \setminus \{\mathbf{o}\}$. -/
noncomputable def intraDownlinkError {κ : Type*} [DecidableEq κ] {d : ℕ}
    (Φ : Finset κ) (o : κ) (posCluster : κ → PlanarPoint) (y₀ : PlanarPoint)
    (ρ Pd α : ℝ) (varVu : κ → ℝ) (fDown : κ → ℂ)
    (vu : κ → EuclideanSpace ℂ (Fin d)) (ϑ : ℝ) : EuclideanSpace ℂ (Fin d) :=
  ((ϑ : ℂ) / ((Real.sqrt ρ : ℂ) * (Real.sqrt (Pd / varVu o) : ℂ) *
    fDown o * (pathLossAmp α y₀ : ℂ))) •
    ∑ x ∈ Φ.erase o,
      ((Real.sqrt (Pd / varVu x) : ℂ) *
        (pathLossAmp α (posCluster x + y₀) : ℂ) * fDown x) • vu x

/-- Exact decomposition of the recovered intra-cluster gradient estimate into the true
active-device gradient average plus scaled uplink and downlink error vectors. -/
theorem intraClusterGradientEstimate_eq_true_add_errors
    {κ ι : Type*} [DecidableEq κ] {d : ℕ}
    (Φ : Finset κ) (o : κ) (posCluster : κ → PlanarPoint) (N : κ → Finset ι)
    (posDev : κ → ι → PlanarPoint) (p : κ → ι → ℂ) (f : κ → ι → κ → ℂ)
    (g gBar : κ → ι → EuclideanSpace ℂ (Fin d)) (σg : ι → ℝ) (μg : ι → ℂ)
    (varVu : κ → ℝ) (fDown : κ → ℂ) (y₀ : PlanarPoint)
    (ρ Pd th₁ α ϑ : ℝ)
    (ho : o ∈ Φ) (hpos₀ : posCluster o = 0)
    (hA : (activeDevices (N o) (fun y ↦ f o y o) th₁).Nonempty)
    (hρ : 0 < ρ) (hPd : 0 < Pd) (hvar₀ : 0 < varVu o)
    (hf₀ : fDown o ≠ 0) (hy₀ : 0 < ‖y₀‖)
    (hy_pos : ∀ x y, 0 < ‖posDev x y‖)
    (hf_ne : ∀ x y, th₁ ≤ Complex.normSq (f x y x) → f x y x ≠ 0)
    (hp : ∀ x y, p x y = truncatedPowerAlloc ρ th₁ (posDev x y) α (f x y x))
    (hg : ∀ y ∈ activeDevices (N o) (fun y ↦ f o y o) th₁,
      g o y = (σg y : ℂ) • gBar o y + μg y • allOnesVec d) :
    let Ao := activeDevices (N o) (fun y ↦ f o y o) th₁
    let vu := fun x ↦ uplinkReceivedSignal Φ x posCluster N posDev p f gBar α
    let vd := intraDownlinkReceivedSignal Φ posCluster y₀ Pd α varVu fDown vu
    intraClusterGradientEstimate Ao vd ρ Pd (varVu o) α (fDown o) y₀ μg ϑ =
      ((1 : ℂ) / (Ao.card : ℂ)) • ∑ y ∈ Ao, g o y +
        ((1 : ℂ) / (Ao.card : ℂ)) •
          intraUplinkError Φ o posCluster N posDev f gBar σg th₁ α ϑ +
        ((1 : ℂ) / (Ao.card : ℂ)) •
          intraDownlinkError Φ o posCluster y₀ ρ Pd α varVu fDown vu ϑ := by
  intro Ao vu vd
  have hcard : (Ao.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hA)
  have hsqrt_ρ : (Real.sqrt ρ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hρ).ne'
  have hsqrt_Pd : (Real.sqrt (Pd / varVu o) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hPd hvar₀)).ne'
  have hamp₀ : (pathLossAmp α y₀ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pathLossAmp_pos hy₀).ne'
  have hvd_split :
      ((ϑ : ℂ) / ((Real.sqrt ρ : ℂ) * (Real.sqrt (Pd / varVu o) : ℂ) *
        (Ao.card : ℂ) * fDown o * (pathLossAmp α y₀ : ℂ))) • vd =
      ((1 : ℂ) / (Ao.card : ℂ)) • (((ϑ : ℂ) / (Real.sqrt ρ : ℂ)) • vu o) +
        ((1 : ℂ) / (Ao.card : ℂ)) •
          intraDownlinkError Φ o posCluster y₀ ρ Pd α varVu fDown vu ϑ := by
    have hsum : vd =
        ((Real.sqrt (Pd / varVu o) : ℂ) * (pathLossAmp α y₀ : ℂ) * fDown o) • vu o +
          ∑ x ∈ Φ.erase o,
            ((Real.sqrt (Pd / varVu x) : ℂ) *
              (pathLossAmp α (posCluster x + y₀) : ℂ) * fDown x) • vu x := by
      unfold vd intraDownlinkReceivedSignal
      rw [← Finset.add_sum_erase Φ _ ho, hpos₀, zero_add]
    rw [hsum, smul_add, smul_smul, smul_smul]
    unfold intraDownlinkError
    rw [smul_smul]
    congr 1
    · congr 1
      field_simp [hcard, hsqrt_ρ, hsqrt_Pd, hf₀, hamp₀]
    · congr 1
      field_simp [hcard, hsqrt_ρ, hsqrt_Pd, hf₀, hamp₀]
  have hvu_term :
      ((ϑ : ℂ) / (Real.sqrt ρ : ℂ)) • vu o =
        (∑ y ∈ Ao, (σg y : ℂ) • gBar o y) +
          intraUplinkError Φ o posCluster N posDev f gBar σg th₁ α ϑ := by
    have hvu : vu o =
        (Real.sqrt ρ : ℂ) • ∑ y ∈ Ao, gBar o y +
          (Real.sqrt ρ : ℂ) • ∑ x ∈ Φ.erase o,
            ∑ y ∈ activeDevices (N x) (fun y ↦ f x y x) th₁,
              (((pathLossAmp α (posCluster x + posDev x y) : ℂ) /
                (pathLossAmp α (posDev x y) : ℂ)) * (f x y o / f x y x)) • gBar x y :=
      uplinkReceivedSignal_truncated Φ o posCluster N posDev p f gBar ρ th₁ α
        hpos₀ hp hy_pos hf_ne
    rw [hvu, smul_add, smul_smul, smul_smul]
    have hdiv : ((ϑ : ℂ) / (Real.sqrt ρ : ℂ)) * (Real.sqrt ρ : ℂ) = (ϑ : ℂ) :=
      div_mul_cancel₀ _ hsqrt_ρ
    rw [hdiv]
    unfold intraUplinkError
    rw [← add_assoc]
    congr 1
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← add_smul]
    congr 1
    push_cast
    ring
  have hg_sum :
      (∑ y ∈ Ao, g o y) =
        (∑ y ∈ Ao, (σg y : ℂ) • gBar o y) + (∑ y ∈ Ao, μg y • allOnesVec d) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hg
  unfold intraClusterGradientEstimate
  rw [hvd_split, hvu_term, smul_add, hg_sum, smul_add]
  abel

/-! ### Downlink Interference Integral and Intra-Cluster MSE (Equations (15)–(16)) -/

/-- Downlink inter-cluster interference factor
$\beta = \frac{2\pi \lambda_{\mathrm{p}} \sigma_{\mathrm{d}}^2}{(\alpha - 2) r_0^{\alpha - 2}}$. -/
noncomputable def downlinkInterferenceFactor (lamP σdSq α r₀ : ℝ) : ℝ :=
  2 * Real.pi * lamP * σdSq / ((α - 2) * r₀ ^ (α - 2))

theorem downlinkInterferenceFactor_def :
    downlinkInterferenceFactor = fun lamP σdSq α r₀ ↦
      2 * Real.pi * lamP * σdSq / ((α - 2) * r₀ ^ (α - 2)) := by
  unfold downlinkInterferenceFactor
  rfl

@[simp]
theorem downlinkInterferenceFactor_apply (lamP σdSq α r₀ : ℝ) :
    downlinkInterferenceFactor lamP σdSq α r₀ =
      2 * Real.pi * lamP * σdSq / ((α - 2) * r₀ ^ (α - 2)) := by
  unfold downlinkInterferenceFactor
  rfl

/-- Improper radial integral $\int_{r_0}^{\infty} x^{1 - \alpha}\,dx =
\frac{1}{(\alpha - 2) r_0^{\alpha - 2}}$ for $r_0 > 0$ and $\alpha > 2$. -/
theorem integral_Ioi_rpow_one_sub_alpha {r₀ α : ℝ} (hr₀ : 0 < r₀) (hα : 2 < α) :
    ∫ x in Set.Ioi r₀, x ^ (1 - α) = 1 / ((α - 2) * r₀ ^ (α - 2)) := by
  have hlt : 1 - α < -1 := by linarith
  rw [integral_Ioi_rpow_of_lt hlt hr₀]
  have hexp : 1 - α + 1 = -(α - 2) := by ring
  have hden : α - 2 ≠ 0 := by linarith
  have hr_ne : r₀ ^ (α - 2) ≠ 0 := (Real.rpow_pos_of_pos hr₀ (α - 2)).ne'
  rw [hexp, Real.rpow_neg hr₀.le]
  field_simp [hden, hr_ne]

/-- Campbell's theorem radial integral identity for the downlink interference factor $\beta$. -/
theorem downlinkInterferenceFactor_eq_integral {lamP σdSq α r₀ : ℝ}
    (hr₀ : 0 < r₀) (hα : 2 < α) :
    σdSq * (2 * Real.pi * lamP * ∫ x in Set.Ioi r₀, x ^ (1 - α)) =
      downlinkInterferenceFactor lamP σdSq α r₀ := by
  rw [integral_Ioi_rpow_one_sub_alpha hr₀ hα, downlinkInterferenceFactor_apply]
  ring

/-- Unnormalized intra-cluster uplink error second moment
$\mathbb{E}[\|\boldsymbol{\epsilon}_{\mathrm{u}}^{\mathbf{o}}\|^2] =
\sum_{\mathbf{y} \in \mathcal{A}^{\mathbf{o}}}
(\vartheta - \sigma_{\mathrm{g},\mathbf{y}}^{\mathbf{o}})^2
+ \frac{\vartheta^2}{\rho} \Psi$. -/
noncomputable def intraUplinkMse {ι : Type*} (A : Finset ι) (σg : ι → ℝ)
    (ρ Ψ ϑ : ℝ) : ℝ :=
  (∑ y ∈ A, (ϑ - σg y) ^ 2) + ϑ ^ 2 / ρ * Ψ

/-- Unnormalized intra-cluster downlink error second moment
$\mathbb{E}[\|\boldsymbol{\epsilon}_{\mathrm{d}_{\mathbf{y}_0}}^{\mathbf{o}}\|^2] =
\frac{\vartheta^2 \beta}{\rho |f^{\mathbf{o}}|^2 \|\mathbf{y}_0\|^{-\alpha}}
(\rho |\mathcal{A}^{\mathbf{o}}| + \Psi)$. -/
noncomputable def intraDownlinkMse {ι : Type*} (A : Finset ι)
    (ρ Ψ β gain₀ ϑ : ℝ) : ℝ :=
  ϑ ^ 2 * β / (ρ * gain₀) * (ρ * (A.card : ℝ) + Ψ)

/-- Total intra-cluster mean squared error (distortion) as a function of the receive
normalizing factor $\vartheta$. -/
noncomputable def intraClusterDistortion {ι : Type*} (A : Finset ι) (σg : ι → ℝ)
    (ρ Ψ β gain₀ ϑ : ℝ) : ℝ :=
  ((A.card : ℝ) ^ 2)⁻¹ *
    ((∑ y ∈ A, (ϑ - σg y) ^ 2) + ϑ ^ 2 / ρ * Ψ +
      ϑ ^ 2 * β / (ρ * gain₀) * (ρ * (A.card : ℝ) + Ψ))

@[simp]
theorem intraClusterDistortion_apply {ι : Type*} (A : Finset ι) (σg : ι → ℝ)
    (ρ Ψ β gain₀ ϑ : ℝ) :
    intraClusterDistortion A σg ρ Ψ β gain₀ ϑ =
      ((A.card : ℝ) ^ 2)⁻¹ *
        ((∑ y ∈ A, (ϑ - σg y) ^ 2) + ϑ ^ 2 / ρ * Ψ +
          ϑ ^ 2 * β / (ρ * gain₀) * (ρ * (A.card : ℝ) + Ψ)) := by
  unfold intraClusterDistortion
  rfl

theorem intraClusterDistortion_eq_add_mse {ι : Type*} (A : Finset ι) (σg : ι → ℝ)
    (ρ Ψ β gain₀ ϑ : ℝ) :
    intraClusterDistortion A σg ρ Ψ β gain₀ ϑ =
      ((A.card : ℝ) ^ 2)⁻¹ *
        (intraUplinkMse A σg ρ Ψ ϑ + intraDownlinkMse A ρ Ψ β gain₀ ϑ) := by
  unfold intraClusterDistortion intraUplinkMse intraDownlinkMse
  rfl

/-! ### Optimal Intra-Cluster Normalizing Factor (Theorem 2 and Equation (18)) -/

/-- Optimal intra-cluster receive normalizing factor
$\vartheta_{\mathrm{d}_{\mathbf{y}_0}}^{\mathbf{o}*} =
\frac{\sum_{\mathbf{y} \in \mathcal{A}^{\mathbf{o}}} \sigma_{\mathrm{g},\mathbf{y}}^{\mathbf{o}}}
{(1 + \beta / \mathrm{gain}_0)(|\mathcal{A}^{\mathbf{o}}| + \Psi / \rho)}$. -/
noncomputable def optimalIntraNormalizingFactor {ι : Type*} (A : Finset ι) (σg : ι → ℝ)
    (ρ Ψ β gain₀ : ℝ) : ℝ :=
  (∑ y ∈ A, σg y) / ((1 + β / gain₀) * ((A.card : ℝ) + Ψ / ρ))

@[simp]
theorem optimalIntraNormalizingFactor_apply {ι : Type*} (A : Finset ι) (σg : ι → ℝ)
    (ρ Ψ β gain₀ : ℝ) :
    optimalIntraNormalizingFactor A σg ρ Ψ β gain₀ =
      (∑ y ∈ A, σg y) / ((1 + β / gain₀) * ((A.card : ℝ) + Ψ / ρ)) := by
  unfold optimalIntraNormalizingFactor
  rfl

/-- Minimum achievable intra-cluster mean squared error at the optimal normalizing factor. -/
noncomputable def minIntraClusterDistortion {ι : Type*} (A : Finset ι) (σg : ι → ℝ)
    (ρ Ψ β gain₀ : ℝ) : ℝ :=
  (∑ y ∈ A, (σg y) ^ 2) / ((A.card : ℝ) ^ 2) -
    (∑ y ∈ A, σg y) ^ 2 / ((1 + β / gain₀) * ((A.card : ℝ) ^ 2) * ((A.card : ℝ) + Ψ / ρ))

@[simp]
theorem minIntraClusterDistortion_apply {ι : Type*} (A : Finset ι) (σg : ι → ℝ)
    (ρ Ψ β gain₀ : ℝ) :
    minIntraClusterDistortion A σg ρ Ψ β gain₀ =
      (∑ y ∈ A, (σg y) ^ 2) / ((A.card : ℝ) ^ 2) -
        (∑ y ∈ A, σg y) ^ 2 /
          ((1 + β / gain₀) * ((A.card : ℝ) ^ 2) * ((A.card : ℝ) + Ψ / ρ)) := by
  unfold minIntraClusterDistortion
  rfl

private lemma intraCluster_denom_pos {ι : Type*} {A : Finset ι} (hA : A.Nonempty)
    {ρ Ψ β gain₀ : ℝ} (hρ : 0 < ρ) (hΨ : 0 ≤ Ψ) (hβ : 0 ≤ β) (hgain : 0 < gain₀) :
    0 < (1 + β / gain₀) * ((A.card : ℝ) + Ψ / ρ) := by
  have h1 : 0 < 1 + β / gain₀ := by
    linarith [div_nonneg hβ hgain.le]
  have hcard : (1 : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr hA
  have h2 : 0 < (A.card : ℝ) + Ψ / ρ := by
    linarith [div_nonneg hΨ hρ.le]
  exact mul_pos h1 h2

/-- Exact quadratic completion of `intraClusterDistortion` around
`optimalIntraNormalizingFactor`. -/
theorem intraClusterDistortion_quadratic_expansion {ι : Type*} (A : Finset ι) (σg : ι → ℝ)
    {ρ Ψ β gain₀ : ℝ} (hA : A.Nonempty) (hρ : 0 < ρ) (hΨ : 0 ≤ Ψ) (hβ : 0 ≤ β)
    (hgain : 0 < gain₀) (ϑ : ℝ) :
    intraClusterDistortion A σg ρ Ψ β gain₀ ϑ =
      minIntraClusterDistortion A σg ρ Ψ β gain₀ +
        ((A.card : ℝ) ^ 2)⁻¹ * ((1 + β / gain₀) * ((A.card : ℝ) + Ψ / ρ)) *
          (ϑ - optimalIntraNormalizingFactor A σg ρ Ψ β gain₀) ^ 2 := by
  have hden_pos := intraCluster_denom_pos hA hρ hΨ hβ hgain
  have hden : (1 + β / gain₀) * ((A.card : ℝ) + Ψ / ρ) ≠ 0 := hden_pos.ne'
  have hcard : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hA)
  have hsum_sq :
      (∑ y ∈ A, (ϑ - σg y) ^ 2) =
        (A.card : ℝ) * ϑ ^ 2 - 2 * (∑ y ∈ A, σg y) * ϑ + ∑ y ∈ A, (σg y) ^ 2 := by
    have hexp : ∀ y ∈ A, (ϑ - σg y) ^ 2 = ϑ ^ 2 - 2 * σg y * ϑ + (σg y) ^ 2 := fun y _ ↦ by
      ring
    have hlin : ∑ y ∈ A, 2 * σg y * ϑ = 2 * (∑ y ∈ A, σg y) * ϑ := by
      simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, hlin]
  unfold intraClusterDistortion minIntraClusterDistortion optimalIntraNormalizingFactor
  rw [hsum_sq]
  field_simp [hden, hcard, hρ.ne', hgain.ne']
  ring

/-- Evaluating `intraClusterDistortion` at `optimalIntraNormalizingFactor` yields
`minIntraClusterDistortion`. -/
theorem intraClusterDistortion_optimal_eq_min {ι : Type*} (A : Finset ι) (σg : ι → ℝ)
    {ρ Ψ β gain₀ : ℝ} (hA : A.Nonempty) (hρ : 0 < ρ) (hΨ : 0 ≤ Ψ) (hβ : 0 ≤ β)
    (hgain : 0 < gain₀) :
    intraClusterDistortion A σg ρ Ψ β gain₀
      (optimalIntraNormalizingFactor A σg ρ Ψ β gain₀) =
      minIntraClusterDistortion A σg ρ Ψ β gain₀ := by
  rw [intraClusterDistortion_quadratic_expansion A σg hA hρ hΨ hβ hgain]
  ring

/-- First-order optimality condition: the derivative of `intraClusterDistortion` vanishes at
`optimalIntraNormalizingFactor`. -/
theorem deriv_intraClusterDistortion_optimal_eq_zero {ι : Type*} (A : Finset ι) (σg : ι → ℝ)
    {ρ Ψ β gain₀ : ℝ} (hA : A.Nonempty) (hρ : 0 < ρ) (hΨ : 0 ≤ Ψ) (hβ : 0 ≤ β)
    (hgain : 0 < gain₀) :
    deriv (intraClusterDistortion A σg ρ Ψ β gain₀)
      (optimalIntraNormalizingFactor A σg ρ Ψ β gain₀) = 0 := by
  set ϑ_opt := optimalIntraNormalizingFactor A σg ρ Ψ β gain₀
  set c := ((A.card : ℝ) ^ 2)⁻¹ * ((1 + β / gain₀) * ((A.card : ℝ) + Ψ / ρ))
  have hfun : intraClusterDistortion A σg ρ Ψ β gain₀ =
      fun ϑ ↦ minIntraClusterDistortion A σg ρ Ψ β gain₀ + c * (ϑ - ϑ_opt) ^ 2 := by
    ext ϑ
    exact intraClusterDistortion_quadratic_expansion A σg hA hρ hΨ hβ hgain ϑ
  have hd_sub : HasDerivAt (fun ϑ : ℝ ↦ ϑ - ϑ_opt) 1 ϑ_opt :=
    (hasDerivAt_id ϑ_opt).sub_const ϑ_opt
  have hd_sq : HasDerivAt (fun ϑ : ℝ ↦ (ϑ - ϑ_opt) ^ 2)
      ((2 : ℕ) * (ϑ_opt - ϑ_opt) ^ (2 - 1) * 1) ϑ_opt :=
    hd_sub.pow 2
  have hd_tot : HasDerivAt
      (fun ϑ : ℝ ↦ minIntraClusterDistortion A σg ρ Ψ β gain₀ + c * (ϑ - ϑ_opt) ^ 2)
      (c * ((2 : ℕ) * (ϑ_opt - ϑ_opt) ^ (2 - 1) * 1)) ϑ_opt :=
    (hd_sq.const_mul c).const_add _
  rw [hfun, hd_tot.deriv]
  simp

/-- Global optimality of `optimalIntraNormalizingFactor`: no normalizing factor
$\vartheta \in \mathbb{R}$ achieves a smaller intra-cluster MSE. -/
theorem optimalIntraNormalizingFactor_isMin {ι : Type*} (A : Finset ι) (σg : ι → ℝ)
    {ρ Ψ β gain₀ : ℝ} (hA : A.Nonempty) (hρ : 0 < ρ) (hΨ : 0 ≤ Ψ) (hβ : 0 ≤ β)
    (hgain : 0 < gain₀) (ϑ : ℝ) :
    intraClusterDistortion A σg ρ Ψ β gain₀
      (optimalIntraNormalizingFactor A σg ρ Ψ β gain₀) ≤
      intraClusterDistortion A σg ρ Ψ β gain₀ ϑ := by
  rw [intraClusterDistortion_optimal_eq_min A σg hA hρ hΨ hβ hgain,
    intraClusterDistortion_quadratic_expansion A σg hA hρ hΨ hβ hgain ϑ]
  have hden_pos := intraCluster_denom_pos hA hρ hΨ hβ hgain
  have hcoeff : 0 ≤ ((A.card : ℝ) ^ 2)⁻¹ * ((1 + β / gain₀) * ((A.card : ℝ) + Ψ / ρ)) :=
    mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) hden_pos.le
  linarith [mul_nonneg hcoeff (sq_nonneg (ϑ - optimalIntraNormalizingFactor A σg ρ Ψ β gain₀))]

/-! ### Asymptotic Scaling with Cluster Density $\lambda_{\mathrm{p}}$ (Remark 1) -/

/-- Under optimal normalization with $\beta(\lambda_{\mathrm{p}}) = c_\beta \lambda_{\mathrm{p}}$
and $\Psi(\lambda_{\mathrm{p}}) = c_\Psi \lambda_{\mathrm{p}}$, the reduction below the constant
ceiling $\sum \sigma_{\mathrm{g},\mathbf{y}}^2 / |\mathcal{A}^{\mathbf{o}}|^2$ scales as
$\Theta(\lambda_{\mathrm{p}}^{-2})$ as $\lambda_{\mathrm{p}} \to \infty$. -/
theorem minIntraClusterDistortion_gap_isTheta_inv_sq {ι : Type*} (A : Finset ι) (σg : ι → ℝ)
    {ρ gain₀ cΨ cβ : ℝ} (hA : A.Nonempty) (hρ : 0 < ρ) (hgain : 0 < gain₀)
    (hcΨ : 0 < cΨ) (hcβ : 0 < cβ) (hsum : ∑ y ∈ A, σg y ≠ 0) :
    (fun lamP : ℝ ↦ (∑ y ∈ A, (σg y) ^ 2) / ((A.card : ℝ) ^ 2) -
      minIntraClusterDistortion A σg ρ (cΨ * lamP) (cβ * lamP) gain₀) =Θ[atTop]
      (fun lamP : ℝ ↦ lamP ^ (-2 : ℝ)) := by
  set S₁ := ∑ y ∈ A, σg y
  set n := (A.card : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hS₁_pos : 0 < S₁ ^ 2 := sq_pos_of_ne_zero hsum
  set C_lo := S₁ ^ 2 / ((1 + cβ / gain₀) * n ^ 2 * (n + cΨ / ρ))
  set C_hi := S₁ ^ 2 / ((cβ / gain₀) * n ^ 2 * (cΨ / ρ))
  have hC_lo_pos : 0 < C_lo := by
    have hd1 : 0 < 1 + cβ / gain₀ := by linarith [div_pos hcβ hgain]
    have hd2 : 0 < n + cΨ / ρ := by linarith [div_pos hcΨ hρ]
    exact div_pos hS₁_pos (mul_pos (mul_pos hd1 (sq_pos_of_pos hn_pos)) hd2)
  have hC_hi_pos : 0 < C_hi :=
    div_pos hS₁_pos (mul_pos (mul_pos (div_pos hcβ hgain) (sq_pos_of_pos hn_pos)) (div_pos hcΨ hρ))
  have hev : ∀ᶠ lamP : ℝ in atTop,
      C_lo * lamP ^ (-2 : ℝ) ≤
        (∑ y ∈ A, (σg y) ^ 2) / n ^ 2 -
          minIntraClusterDistortion A σg ρ (cΨ * lamP) (cβ * lamP) gain₀ ∧
      (∑ y ∈ A, (σg y) ^ 2) / n ^ 2 -
        minIntraClusterDistortion A σg ρ (cΨ * lamP) (cβ * lamP) gain₀ ≤
        C_hi * lamP ^ (-2 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with lamP hlam
    have hlam_pos : 0 < lamP := by linarith
    have hrpow : lamP ^ (-2 : ℝ) = (lamP ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hlam_pos.le, Real.rpow_natCast]
    have hgap :
        (∑ y ∈ A, (σg y) ^ 2) / n ^ 2 -
          minIntraClusterDistortion A σg ρ (cΨ * lamP) (cβ * lamP) gain₀ =
          S₁ ^ 2 / ((1 + cβ * lamP / gain₀) * n ^ 2 * (n + cΨ * lamP / ρ)) := by
      unfold minIntraClusterDistortion
      ring
    have hd1_lo : (cβ / gain₀) * lamP ≤ 1 + cβ * lamP / gain₀ := by
      have : (cβ / gain₀) * lamP = cβ * lamP / gain₀ := by ring
      linarith
    have hd2_lo : (cΨ / ρ) * lamP ≤ n + cΨ * lamP / ρ := by
      have : (cΨ / ρ) * lamP = cΨ * lamP / ρ := by ring
      linarith
    have hd1_hi : 1 + cβ * lamP / gain₀ ≤ (1 + cβ / gain₀) * lamP := by
      have hsub : (1 + cβ / gain₀) * lamP - (1 + cβ * lamP / gain₀) = lamP - 1 := by ring
      linarith
    have hd2_hi : n + cΨ * lamP / ρ ≤ (n + cΨ / ρ) * lamP := by
      have hsub : (n + cΨ / ρ) * lamP - (n + cΨ * lamP / ρ) = n * (lamP - 1) := by ring
      nlinarith
    have hden_lo :
        ((cβ / gain₀) * n ^ 2 * (cΨ / ρ)) * lamP ^ 2 ≤
          (1 + cβ * lamP / gain₀) * n ^ 2 * (n + cΨ * lamP / ρ) := by
      have heq : ((cβ / gain₀) * n ^ 2 * (cΨ / ρ)) * lamP ^ 2 =
          ((cβ / gain₀) * lamP) * n ^ 2 * ((cΨ / ρ) * lamP) := by ring
      rw [heq]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hd1_lo (sq_nonneg n)) hd2_lo
        (mul_nonneg (div_nonneg hcΨ.le hρ.le) hlam_pos.le)
        (mul_nonneg (by linarith [div_nonneg (mul_nonneg hcβ.le hlam_pos.le) hgain.le])
          (sq_nonneg n))
    have hden_hi :
        (1 + cβ * lamP / gain₀) * n ^ 2 * (n + cΨ * lamP / ρ) ≤
          ((1 + cβ / gain₀) * n ^ 2 * (n + cΨ / ρ)) * lamP ^ 2 := by
      have heq : ((1 + cβ / gain₀) * n ^ 2 * (n + cΨ / ρ)) * lamP ^ 2 =
          ((1 + cβ / gain₀) * lamP) * n ^ 2 * ((n + cΨ / ρ) * lamP) := by ring
      rw [heq]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hd1_hi (sq_nonneg n)) hd2_hi
        (by linarith [div_nonneg (mul_nonneg hcΨ.le hlam_pos.le) hρ.le])
        (mul_nonneg (mul_nonneg (by linarith [div_pos hcβ hgain]) hlam_pos.le) (sq_nonneg n))
    rw [hgap, hrpow]
    refine ⟨?_, ?_⟩
    · have h1 : C_lo * (lamP ^ 2)⁻¹ =
          S₁ ^ 2 / (((1 + cβ / gain₀) * n ^ 2 * (n + cΨ / ρ)) * lamP ^ 2) := by
        unfold C_lo
        rw [← div_eq_mul_inv, div_div]
      rw [h1]
      exact div_le_div_of_nonneg_left hS₁_pos.le
        (mul_pos (mul_pos (by linarith [div_nonneg (mul_nonneg hcβ.le hlam_pos.le) hgain.le])
          (sq_pos_of_pos hn_pos))
          (by linarith [div_nonneg (mul_nonneg hcΨ.le hlam_pos.le) hρ.le])) hden_hi
    · have h2 : C_hi * (lamP ^ 2)⁻¹ =
          S₁ ^ 2 / (((cβ / gain₀) * n ^ 2 * (cΨ / ρ)) * lamP ^ 2) := by
        unfold C_hi
        rw [← div_eq_mul_inv, div_div]
      rw [h2]
      exact div_le_div_of_nonneg_left hS₁_pos.le
        (mul_pos (mul_pos (mul_pos (div_pos hcβ hgain) (sq_pos_of_pos hn_pos)) (div_pos hcΨ hρ))
          (sq_pos_of_pos hlam_pos)) hden_lo
  refine ⟨IsBigO.of_bound C_hi ?_, IsBigO.of_bound C_lo⁻¹ ?_⟩
  · filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with lamP h hlam
    have hr_nonneg : 0 ≤ lamP ^ (-2 : ℝ) := Real.rpow_nonneg hlam.le _
    rw [Real.norm_of_nonneg (le_trans (mul_nonneg hC_lo_pos.le hr_nonneg) h.1),
      Real.norm_of_nonneg hr_nonneg]
    exact h.2
  · filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with lamP h hlam
    have hr_nonneg : 0 ≤ lamP ^ (-2 : ℝ) := Real.rpow_nonneg hlam.le _
    rw [Real.norm_of_nonneg hr_nonneg,
      Real.norm_of_nonneg (le_trans (mul_nonneg hC_lo_pos.le hr_nonneg) h.1),
      le_inv_mul_iff₀ hC_lo_pos]
    exact h.1

/-- Without adaptive normalization, for any fixed nonzero $\vartheta \ne 0$, the intra-cluster
distortion grows as $\Theta(\lambda_{\mathrm{p}}^2)$ as $\lambda_{\mathrm{p}} \to \infty$. -/
theorem fixedNormIntraClusterDistortion_isTheta_sq {ι : Type*} (A : Finset ι) (σg : ι → ℝ)
    {ρ gain₀ cΨ cβ ϑ : ℝ} (hA : A.Nonempty) (hρ : 0 < ρ) (hgain : 0 < gain₀)
    (hcΨ : 0 < cΨ) (hcβ : 0 < cβ) (hϑ : ϑ ≠ 0) :
    (fun lamP : ℝ ↦ intraClusterDistortion A σg ρ (cΨ * lamP) (cβ * lamP) gain₀ ϑ) =Θ[atTop]
      (fun lamP : ℝ ↦ lamP ^ (2 : ℝ)) := by
  set n := (A.card : ℝ)
  set S₀ := ∑ y ∈ A, (ϑ - σg y) ^ 2
  have hn_pos : 0 < n := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hϑ_pos : 0 < ϑ ^ 2 := sq_pos_of_ne_zero hϑ
  set C_lo := (n ^ 2)⁻¹ * (ϑ ^ 2 * cβ * cΨ / (ρ * gain₀))
  set C_hi := (n ^ 2)⁻¹ * (S₀ + ϑ ^ 2 / ρ * cΨ + ϑ ^ 2 * cβ * n / gain₀ +
    ϑ ^ 2 * cβ * cΨ / (ρ * gain₀))
  have hC_lo_pos : 0 < C_lo :=
    mul_pos (inv_pos.mpr (sq_pos_of_pos hn_pos))
      (div_pos (mul_pos (mul_pos hϑ_pos hcβ) hcΨ) (mul_pos hρ hgain))
  have hev : ∀ᶠ lamP : ℝ in atTop,
      C_lo * lamP ^ (2 : ℝ) ≤
        intraClusterDistortion A σg ρ (cΨ * lamP) (cβ * lamP) gain₀ ϑ ∧
      intraClusterDistortion A σg ρ (cΨ * lamP) (cβ * lamP) gain₀ ϑ ≤
        C_hi * lamP ^ (2 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with lamP hlam
    have hlam_pos : 0 < lamP := by linarith
    have hrpow : lamP ^ (2 : ℝ) = lamP ^ 2 := Real.rpow_natCast lamP 2
    have hlam_le_sq : lamP ≤ lamP ^ 2 := by nlinarith
    have hone_le_sq : 1 ≤ lamP ^ 2 := by nlinarith
    have hexp :
        intraClusterDistortion A σg ρ (cΨ * lamP) (cβ * lamP) gain₀ ϑ =
          (n ^ 2)⁻¹ * (S₀ + (ϑ ^ 2 / ρ * cΨ + ϑ ^ 2 * cβ * n / gain₀) * lamP +
            (ϑ ^ 2 * cβ * cΨ / (ρ * gain₀)) * lamP ^ 2) := by
      unfold intraClusterDistortion
      dsimp only [n, S₀]
      field_simp [hρ.ne', hgain.ne']
      ring
    have hS₀_nonneg : 0 ≤ S₀ := Finset.sum_nonneg fun y _ ↦ sq_nonneg _
    have hlin_nonneg : 0 ≤ ϑ ^ 2 / ρ * cΨ + ϑ ^ 2 * cβ * n / gain₀ := by
      positivity
    rw [hexp, hrpow]
    refine ⟨?_, ?_⟩
    · have h1 : C_lo * lamP ^ 2 = (n ^ 2)⁻¹ * ((ϑ ^ 2 * cβ * cΨ / (ρ * gain₀)) * lamP ^ 2) := by
        unfold C_lo; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr (sq_nonneg n))
    · have h2 : C_hi * lamP ^ 2 =
          (n ^ 2)⁻¹ * (S₀ * lamP ^ 2 + (ϑ ^ 2 / ρ * cΨ + ϑ ^ 2 * cβ * n / gain₀) * lamP ^ 2 +
            (ϑ ^ 2 * cβ * cΨ / (ρ * gain₀)) * lamP ^ 2) := by
        unfold C_hi; ring
      rw [h2]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr (sq_nonneg n))
  refine ⟨IsBigO.of_bound C_hi ?_, IsBigO.of_bound C_lo⁻¹ ?_⟩
  · filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with lamP h hlam
    have hr_nonneg : 0 ≤ lamP ^ (2 : ℝ) := Real.rpow_nonneg hlam.le _
    rw [Real.norm_of_nonneg (le_trans (mul_nonneg hC_lo_pos.le hr_nonneg) h.1),
      Real.norm_of_nonneg hr_nonneg]
    exact h.2
  · filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with lamP h hlam
    have hr_nonneg : 0 ≤ lamP ^ (2 : ℝ) := Real.rpow_nonneg hlam.le _
    rw [Real.norm_of_nonneg hr_nonneg,
      Real.norm_of_nonneg (le_trans (mul_nonneg hC_lo_pos.le hr_nonneg) h.1),
      le_inv_mul_iff₀ hC_lo_pos]
    exact h.1

/-! ### I.I.D. Data Distribution and Active Cluster Size Scaling (Equation (19) and Remark 2) -/

/-- Uplink contribution $\frac{\sigma_0^2}{|\mathcal{A}^{\mathbf{o}}| +
\rho |\mathcal{A}^{\mathbf{o}}|^2 / \Psi}$ to the minimum intra-cluster distortion under
i.i.d. local gradients ($\sigma_{\mathrm{g},\mathbf{y}}^{\mathbf{o}} = \sigma_0$). -/
noncomputable def iidUplinkDistortion (n : ℕ) (σ₀ ρ Ψ : ℝ) : ℝ :=
  σ₀ ^ 2 / ((n : ℝ) + ρ * (n : ℝ) ^ 2 / Ψ)

/-- Downlink contribution $\frac{\sigma_0^2 \beta}{(\mathrm{gain}_0 + \beta)
(|\mathcal{A}^{\mathbf{o}}| + \Psi / \rho)}$ to the minimum intra-cluster distortion under
i.i.d. local gradients. -/
noncomputable def iidDownlinkDistortion (n : ℕ) (σ₀ ρ Ψ β gain₀ : ℝ) : ℝ :=
  σ₀ ^ 2 * β / ((gain₀ + β) * ((n : ℝ) + Ψ / ρ))

/-- Under i.i.d. local gradient variance $\sigma_{\mathrm{g},\mathbf{y}}^{\mathbf{o}} = \sigma_0$,
the minimum intra-cluster distortion splits into the uplink and downlink distortion terms
of Equation (19). -/
theorem minIntraClusterDistortion_iid_eq {ι : Type*} (A : Finset ι) (σg : ι → ℝ)
    {σ₀ ρ Ψ β gain₀ : ℝ} (hA : A.Nonempty) (hσ : ∀ y ∈ A, σg y = σ₀)
    (hρ : 0 < ρ) (hΨ : 0 < Ψ) (hβ : 0 ≤ β) (hgain : 0 < gain₀) :
    minIntraClusterDistortion A σg ρ Ψ β gain₀ =
      iidUplinkDistortion A.card σ₀ ρ Ψ + iidDownlinkDistortion A.card σ₀ ρ Ψ β gain₀ := by
  have hcard : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hA)
  have hsum1 : ∑ y ∈ A, σg y = (A.card : ℝ) * σ₀ := by
    rw [Finset.sum_congr rfl hσ, Finset.sum_const, nsmul_eq_mul]
  have hsum2 : ∑ y ∈ A, (σg y) ^ 2 = (A.card : ℝ) * σ₀ ^ 2 := by
    have hsq : ∀ y ∈ A, (σg y) ^ 2 = σ₀ ^ 2 := fun y hy ↦ by rw [hσ y hy]
    rw [Finset.sum_congr rfl hsq, Finset.sum_const, nsmul_eq_mul]
  have hd1 : 1 + β / gain₀ ≠ 0 := by linarith [div_nonneg hβ hgain.le]
  have hd2 : (A.card : ℝ) + Ψ / ρ ≠ 0 := by
    have hc : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr hA
    linarith [div_nonneg hΨ.le hρ.le]
  have hd3 : (A.card : ℝ) + ρ * (A.card : ℝ) ^ 2 / Ψ ≠ 0 := by
    have hc : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr hA
    positivity
  have hd4 : gain₀ + β ≠ 0 := by linarith
  unfold minIntraClusterDistortion iidUplinkDistortion iidDownlinkDistortion
  rw [hsum1, hsum2]
  field_simp [hcard, hρ.ne', hΨ.ne', hgain.ne', hd1, hd2, hd3, hd4]
  ring

/-- The i.i.d. uplink distortion decays as $O(|\mathcal{A}^{\mathbf{o}}|^{-2})$ as
$|\mathcal{A}^{\mathbf{o}}| \to \infty$. -/
theorem iidUplinkDistortion_isBigO {σ₀ ρ Ψ : ℝ} (hρ : 0 < ρ) (hΨ : 0 < Ψ) :
    (fun n : ℕ ↦ iidUplinkDistortion n σ₀ ρ Ψ) =O[atTop]
      (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
  refine IsBigO.of_bound (σ₀ ^ 2 * Ψ / ρ) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < (n : ℝ) + ρ * (n : ℝ) ^ 2 / Ψ := by positivity
  have hden_lo : (ρ / Ψ) * (n : ℝ) ^ 2 ≤ (n : ℝ) + ρ * (n : ℝ) ^ 2 / Ψ := by
    have : (ρ / Ψ) * (n : ℝ) ^ 2 = ρ * (n : ℝ) ^ 2 / Ψ := by ring
    linarith
  unfold iidUplinkDistortion
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg σ₀) hden_pos.le),
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  have hrhs : (σ₀ ^ 2 * Ψ / ρ) * ((n : ℝ) ^ 2)⁻¹ = σ₀ ^ 2 / ((ρ / Ψ) * (n : ℝ) ^ 2) := by
    field_simp [hρ.ne', hΨ.ne', hn_pos.ne']
  rw [hrhs]
  exact div_le_div_of_nonneg_left (sq_nonneg σ₀)
    (mul_pos (div_pos hρ hΨ) (sq_pos_of_pos hn_pos)) hden_lo

/-- When $\sigma_0 \ne 0$, the i.i.d. uplink distortion scales tightly as
$\Theta(|\mathcal{A}^{\mathbf{o}}|^{-2})$ as $|\mathcal{A}^{\mathbf{o}}| \to \infty$. -/
theorem iidUplinkDistortion_isTheta {σ₀ ρ Ψ : ℝ} (hσ₀ : σ₀ ≠ 0) (hρ : 0 < ρ) (hΨ : 0 < Ψ) :
    (fun n : ℕ ↦ iidUplinkDistortion n σ₀ ρ Ψ) =Θ[atTop]
      (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
  refine ⟨iidUplinkDistortion_isBigO hρ hΨ, IsBigO.of_bound ((1 + ρ / Ψ) / σ₀ ^ 2) ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hden_pos : 0 < (n : ℝ) + ρ * (n : ℝ) ^ 2 / Ψ := by positivity
  have hden_hi : (n : ℝ) + ρ * (n : ℝ) ^ 2 / Ψ ≤ (1 + ρ / Ψ) * (n : ℝ) ^ 2 := by
    have hsub : (1 + ρ / Ψ) * (n : ℝ) ^ 2 - ((n : ℝ) + ρ * (n : ℝ) ^ 2 / Ψ) =
        (n : ℝ) * ((n : ℝ) - 1) := by ring
    nlinarith
  unfold iidUplinkDistortion
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
    Real.norm_of_nonneg (div_nonneg (sq_nonneg σ₀) hden_pos.le)]
  have hσ_pos : 0 < σ₀ ^ 2 := sq_pos_of_ne_zero hσ₀
  have hc_pos : 0 < σ₀ ^ 2 / (1 + ρ / Ψ) := div_pos hσ_pos (by linarith [div_pos hρ hΨ])
  have hinv : (1 + ρ / Ψ) / σ₀ ^ 2 = (σ₀ ^ 2 / (1 + ρ / Ψ))⁻¹ := by
    field_simp [hσ_pos.ne', (show 1 + ρ / Ψ ≠ 0 by linarith [div_pos hρ hΨ])]
  rw [hinv, le_inv_mul_iff₀ hc_pos]
  have hlhs : (σ₀ ^ 2 / (1 + ρ / Ψ)) * ((n : ℝ) ^ 2)⁻¹ =
      σ₀ ^ 2 / ((1 + ρ / Ψ) * (n : ℝ) ^ 2) := by
    field_simp [(show 1 + ρ / Ψ ≠ 0 by linarith [div_pos hρ hΨ]), hn_pos.ne']
  rw [hlhs]
  exact div_le_div_of_nonneg_left (sq_nonneg σ₀) hden_pos hden_hi

/-- The i.i.d. downlink distortion decays as $O(|\mathcal{A}^{\mathbf{o}}|^{-1})$ as
$|\mathcal{A}^{\mathbf{o}}| \to \infty$. -/
theorem iidDownlinkDistortion_isBigO {σ₀ ρ Ψ β gain₀ : ℝ}
    (hρ : 0 < ρ) (hΨ : 0 ≤ Ψ) (hβ : 0 ≤ β) (hgain : 0 < gain₀) :
    (fun n : ℕ ↦ iidDownlinkDistortion n σ₀ ρ Ψ β gain₀) =O[atTop]
      (fun n : ℕ ↦ ((n : ℝ))⁻¹) := by
  refine IsBigO.of_bound (σ₀ ^ 2 * β / (gain₀ + β)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgβ : 0 < gain₀ + β := by linarith
  have hden_pos : 0 < (gain₀ + β) * ((n : ℝ) + Ψ / ρ) :=
    mul_pos hgβ (by linarith [div_nonneg hΨ hρ.le])
  have hden_lo : (gain₀ + β) * (n : ℝ) ≤ (gain₀ + β) * ((n : ℝ) + Ψ / ρ) :=
    mul_le_mul_of_nonneg_left (by linarith [div_nonneg hΨ hρ.le]) hgβ.le
  unfold iidDownlinkDistortion
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg σ₀) hβ) hden_pos.le),
    Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  have hrhs : (σ₀ ^ 2 * β / (gain₀ + β)) * ((n : ℝ))⁻¹ =
      (σ₀ ^ 2 * β) / ((gain₀ + β) * (n : ℝ)) := by
    field_simp [hgβ.ne', hn_pos.ne']
  rw [hrhs]
  exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg σ₀) hβ)
    (mul_pos hgβ hn_pos) hden_lo

/-- When $\sigma_0 \ne 0$ and $\beta > 0$, the i.i.d. downlink distortion scales tightly as
$\Theta(|\mathcal{A}^{\mathbf{o}}|^{-1})$ as $|\mathcal{A}^{\mathbf{o}}| \to \infty$. -/
theorem iidDownlinkDistortion_isTheta {σ₀ ρ Ψ β gain₀ : ℝ}
    (hσ₀ : σ₀ ≠ 0) (hρ : 0 < ρ) (hΨ : 0 ≤ Ψ) (hβ : 0 < β) (hgain : 0 < gain₀) :
    (fun n : ℕ ↦ iidDownlinkDistortion n σ₀ ρ Ψ β gain₀) =Θ[atTop]
      (fun n : ℕ ↦ ((n : ℝ))⁻¹) := by
  have hgβ : 0 < gain₀ + β := by linarith
  have hnum_pos : 0 < σ₀ ^ 2 * β := mul_pos (sq_pos_of_ne_zero hσ₀) hβ
  have hq : 0 < 1 + Ψ / ρ := by linarith [div_nonneg hΨ hρ.le]
  have hc_pos : 0 < σ₀ ^ 2 * β / ((gain₀ + β) * (1 + Ψ / ρ)) :=
    div_pos hnum_pos (mul_pos hgβ hq)
  refine ⟨iidDownlinkDistortion_isBigO hρ hΨ hβ.le hgain,
    IsBigO.of_bound ((gain₀ + β) * (1 + Ψ / ρ) / (σ₀ ^ 2 * β)) ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hden_pos : 0 < (gain₀ + β) * ((n : ℝ) + Ψ / ρ) :=
    mul_pos hgβ (by linarith [div_nonneg hΨ hρ.le])
  have hden_hi : (gain₀ + β) * ((n : ℝ) + Ψ / ρ) ≤ (gain₀ + β) * (1 + Ψ / ρ) * (n : ℝ) := by
    have hsub : (1 + Ψ / ρ) * (n : ℝ) - ((n : ℝ) + Ψ / ρ) = (Ψ / ρ) * ((n : ℝ) - 1) := by ring
    have h1 : (n : ℝ) + Ψ / ρ ≤ (1 + Ψ / ρ) * (n : ℝ) := by
      nlinarith [div_nonneg hΨ hρ.le]
    calc
      (gain₀ + β) * ((n : ℝ) + Ψ / ρ) ≤ (gain₀ + β) * ((1 + Ψ / ρ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 hgβ.le
      _ = (gain₀ + β) * (1 + Ψ / ρ) * (n : ℝ) := by ring
  unfold iidDownlinkDistortion
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le),
    Real.norm_of_nonneg (div_nonneg hnum_pos.le hden_pos.le)]
  have hinv : (gain₀ + β) * (1 + Ψ / ρ) / (σ₀ ^ 2 * β) =
      (σ₀ ^ 2 * β / ((gain₀ + β) * (1 + Ψ / ρ)))⁻¹ := by
    field_simp [hnum_pos.ne', hgβ.ne', hq.ne']
  rw [hinv, le_inv_mul_iff₀ hc_pos]
  have hlhs : (σ₀ ^ 2 * β / ((gain₀ + β) * (1 + Ψ / ρ))) * ((n : ℝ))⁻¹ =
      (σ₀ ^ 2 * β) / ((gain₀ + β) * (1 + Ψ / ρ) * (n : ℝ)) := by
    field_simp [hgβ.ne', hq.ne', hn_pos.ne']
  rw [hlhs]
  exact div_le_div_of_nonneg_left hnum_pos.le hden_pos hden_hi

/-- Consequently, the total i.i.d. minimum intra-cluster distortion decays as
$O(|\mathcal{A}^{\mathbf{o}}|^{-1})$, attenuated by one exponent relative to uplink-only
aggregation. -/
theorem minIntraClusterDistortion_iid_isBigO {σ₀ ρ Ψ β gain₀ : ℝ}
    (hρ : 0 < ρ) (hΨ : 0 < Ψ) (hβ : 0 ≤ β) (hgain : 0 < gain₀) :
    (fun n : ℕ ↦ iidUplinkDistortion n σ₀ ρ Ψ + iidDownlinkDistortion n σ₀ ρ Ψ β gain₀) =O[atTop]
      (fun n : ℕ ↦ ((n : ℝ))⁻¹) := by
  have hsq_le : (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) =O[atTop] (fun n : ℕ ↦ ((n : ℝ))⁻¹) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
      Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), one_mul]
    exact inv_anti₀ hn_pos (by nlinarith)
  exact ((iidUplinkDistortion_isBigO hρ hΨ).trans hsq_le).add
    (iidDownlinkDistortion_isBigO hρ hΨ.le hβ hgain)

end

end Papers.arxiv_2401_01442
