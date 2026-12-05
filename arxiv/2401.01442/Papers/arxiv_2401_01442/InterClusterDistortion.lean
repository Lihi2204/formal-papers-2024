module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Viktoria
   Fodor, "Hierarchical Over-the-Air Federated Learning with Awareness of Interference and Data
   Heterogeneity", arXiv:2401.01442 (v1), https://arxiv.org/abs/2401.01442. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.01442/README.md.
-/

public import Papers.arxiv_2401_01442.IntraClusterDistortion
public import Papers.arxiv_2401_01442.MultiAirFed

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inter-Cluster Transmission Decomposition, Optimal Normalization, and Distortion Scaling

This module formalizes the inter-cluster aggregation analysis in Section IV (Equations (20)–(26),
lines 295–337) of Seyed Mohammad Azimi-Abarghouyi and Viktoria Fodor, *Hierarchical Over-the-Air
Federated Learning with Awareness of Interference and Data Heterogeneity* (`arXiv:2401.01442v1`),
under standard Lean axioms.

## Main declarations

- `interClusterUplinkPower`, `sum_uplinkReceivedPower_eq`: combined uplink signal variance
  $\sum_{\mathbf{x} \in \mathcal{C}} \mathbb{E}[\|\mathbf{v}_{\mathrm{u}}^{\mathbf{x}}\|^2] =
  \rho |\mathcal{A}| + C \Psi$ across $C = |\mathcal{C}|$ collaborating clusters.
- `interDownlinkReceivedSignal`, `interClusterModelEstimate`, `interUplinkError`,
  `interDownlinkError`, and `interClusterModelEstimate_eq_true_add_errors`:
  core-server multi-cluster broadcast reception and exact decomposition of the recovered global
  model estimate $\mathbf{w}_{\mathbf{y}_0}^{\mathbf{o}}$ into the true active-device model
  average plus normalized inter-cluster uplink and downlink error vectors.
- `interUplinkMse`, `interDownlinkMse`, `interClusterDistortion`,
  `optimalInterNormalizingFactor`, `minInterClusterDistortion`, and the sigma-indexed reduction
  identities `interClusterDistortion_eq_intraClusterDistortion`,
  `optimalInterNormalizingFactor_eq_intra`, and `minInterClusterDistortion_eq_intra`.
- `deriv_interClusterDistortion_optimal_eq_zero`, `optimalInterNormalizingFactor_isMin`,
  `interClusterDistortion_eq_min_iff`, `minInterClusterDistortion_gap_isTheta_inv_sq`,
  `fixedNormInterClusterDistortion_isTheta_sq`, `minInterClusterDistortion_iid_eq`, and
  `minInterClusterDistortion_iid_isBigO`: first-order stationarity, global optimality,
  cluster-density scaling in $\lambda_{\mathrm{p}}$, and active-device scaling in
  $|\mathcal{A}|$.

## Source correspondence

All references are to `HierOtA_conf7.tex` (`arXiv:2401.01442v1`,
Section IV, lines 295–337):
- `interDownlinkReceivedSignal`: Equation (20) (`\label{interdownlink}`, line 300).
- `interClusterModelEstimate`: Equation (21) (`\label{interestimate1}`, line 306).
- `interClusterUplinkPower`, `sum_uplinkReceivedPower_eq`: line 308.
- `interClusterModelEstimate_eq_true_add_errors`: Equation (22) (`\label{interestimate}`,
  line 311).
- `interUplinkError`, `interDownlinkError`: Equations (23)–(24) (`\label{interuplinkerror}`,
  `\label{interdownlinkerror}`, lines 315–322).
- `interUplinkMse`, `interDownlinkMse`, `interClusterDistortion`: Equation (25)
  (`\label{globaldistortion}`, line 326).
- `optimalInterNormalizingFactor`, `deriv_interClusterDistortion_optimal_eq_zero`,
  `optimalInterNormalizingFactor_isMin`: Equation (26) (`\label{inter_error_dowlink}`, line 333).
- `minInterClusterDistortion`, `interClusterDistortion_optimal_eq_min`,
  `minInterClusterDistortion_gap_isTheta_inv_sq`, `fixedNormInterClusterDistortion_isTheta_sq`,
  `minInterClusterDistortion_iid_eq`, `minInterClusterDistortion_iid_isBigO`: lines 335–336.
-/

namespace Papers.arxiv_2401_01442

public section

open Filter Asymptotics

/-! ### Inter-Cluster Downlink Signal and Model Decomposition (Equations (20)–(24)) -/

/-- Total uplink received signal power $\sum_{\mathbf{x} \in \mathcal{C}}
\mathbb{E}[\|\mathbf{v}_{\mathrm{u}}^{\mathbf{x}}\|^2] = \rho |\mathcal{A}| + C \Psi$
summed across $C$ collaborating clusters. -/
def interClusterUplinkPower (C : ℕ) (ρ Ψ : ℝ) (nTotal : ℕ) : ℝ :=
  ρ * (nTotal : ℝ) + (C : ℝ) * Ψ

theorem interClusterUplinkPower_def :
    interClusterUplinkPower = fun (C : ℕ) ρ Ψ (nTotal : ℕ) ↦
      ρ * (nTotal : ℝ) + (C : ℝ) * Ψ := by
  unfold interClusterUplinkPower
  rfl

@[simp]
theorem interClusterUplinkPower_apply (C : ℕ) (ρ Ψ : ℝ) (nTotal : ℕ) :
    interClusterUplinkPower C ρ Ψ nTotal = ρ * (nTotal : ℝ) + (C : ℝ) * Ψ := by
  unfold interClusterUplinkPower
  rfl

/-- Summing `uplinkReceivedPower ρ Ψ (A x).card` across collaborating clusters `x ∈ 𝒞` yields
`interClusterUplinkPower 𝒞.card ρ Ψ (totalActiveCount 𝒞 A)`. -/
theorem sum_uplinkReceivedPower_eq {κ ι : Type*} (𝒞 : Finset κ) (A : κ → Finset ι)
    (ρ Ψ : ℝ) :
    ∑ x ∈ 𝒞, uplinkReceivedPower ρ Ψ (A x).card =
      interClusterUplinkPower 𝒞.card ρ Ψ (totalActiveCount 𝒞 A) := by
  simp only [uplinkReceivedPower_apply, interClusterUplinkPower_apply, totalActiveCount_def,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Nat.cast_sum]

/-- Inter-cluster analog downlink signal $\mathbf{v}_{\mathrm{d}_{\mathbf{y}_0}}$ received at
reference device $\mathbf{y}_0$ when each server $\mathbf{x} \in \Phi_{\mathrm{p}}$ broadcasts
the normalized sum of signals from its collaborating task group $\mathcal{C}_{\mathbf{x}}$. -/
noncomputable def interDownlinkReceivedSignal {κ : Type*} {d : ℕ}
    (Φ : Finset κ) (collab : κ → Finset κ) (posCluster : κ → PlanarPoint)
    (y₀ : PlanarPoint) (Pd α : ℝ) (varVu : κ → ℝ) (fDown : κ → ℂ)
    (vu : κ → EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  ∑ x ∈ Φ,
    ((Real.sqrt (Pd / ∑ z ∈ collab x, varVu z) : ℂ) *
      (pathLossAmp α (posCluster x + y₀) : ℂ) * fDown x) •
      ∑ z ∈ collab x, vu z

/-- Denormalized inter-cluster global model estimate $\mathbf{w}_{\mathbf{y}_0}^{\mathbf{o}}$
recovered at the reference device $\mathbf{y}_0$ with receive normalizing factor $\vartheta$. -/
noncomputable def interClusterModelEstimate {κ ι : Type*} {d : ℕ}
    (𝒞 : Finset κ) (A : κ → Finset ι) (vd : EuclideanSpace ℂ (Fin d))
    (ρ Pd sumVarVu₀ α : ℝ) (fDown₀ : ℂ) (y₀ : PlanarPoint) (μw : κ → ι → ℂ)
    (ϑ : ℝ) : EuclideanSpace ℂ (Fin d) :=
  ((ϑ : ℂ) / ((Real.sqrt ρ : ℂ) * (Real.sqrt (Pd / sumVarVu₀) : ℂ) *
    fDown₀ * (pathLossAmp α y₀ : ℂ) * (totalActiveCount 𝒞 A : ℂ))) • vd +
    ((1 : ℂ) / (totalActiveCount 𝒞 A : ℂ)) •
      ∑ x ∈ 𝒞, ∑ y ∈ A x, μw x y • allOnesVec d

/-- Inter-cluster uplink aggregation error vector $\boldsymbol{\epsilon}_{\mathrm{u}}$
combining scale mismatch across $\mathcal{C}$ and inter-cluster uplink interference across all
collaborating servers $\mathbf{z} \in \mathcal{C}$. -/
noncomputable def interUplinkError {κ ι : Type*} [DecidableEq κ] {d : ℕ}
    (Φ 𝒞 : Finset κ) (posCluster : κ → PlanarPoint) (N : κ → Finset ι)
    (posDev : κ → ι → PlanarPoint) (f : κ → ι → κ → ℂ)
    (wBar : κ → ι → EuclideanSpace ℂ (Fin d)) (σw : κ → ι → ℝ)
    (th₁ α ϑ : ℝ) : EuclideanSpace ℂ (Fin d) :=
  (∑ z ∈ 𝒞, ∑ y ∈ activeDevices (N z) (fun y ↦ f z y z) th₁,
    ((ϑ - σw z y : ℝ) : ℂ) • wBar z y) +
    (ϑ : ℂ) • ∑ z ∈ 𝒞, ∑ x ∈ Φ.erase z,
      ∑ y ∈ activeDevices (N x) (fun y ↦ f x y x) th₁,
        (((pathLossAmp α (posCluster x + posDev x y - posCluster z) : ℂ) /
          (pathLossAmp α (posDev x y) : ℂ)) * (f x y z / f x y x)) • wBar x y

/-- Inter-cluster downlink interference error vector
$\boldsymbol{\epsilon}_{\mathrm{d}_{\mathbf{y}_0}}$ from simultaneous transmissions of
non-reference servers $\mathbf{x} \in \Phi_{\mathrm{p}} \setminus \{\mathbf{o}\}$. -/
noncomputable def interDownlinkError {κ : Type*} [DecidableEq κ] {d : ℕ}
    (Φ : Finset κ) (o : κ) (collab : κ → Finset κ) (posCluster : κ → PlanarPoint)
    (y₀ : PlanarPoint) (ρ Pd sumVarVu₀ α : ℝ) (varVu : κ → ℝ) (fDown : κ → ℂ)
    (vu : κ → EuclideanSpace ℂ (Fin d)) (ϑ : ℝ) : EuclideanSpace ℂ (Fin d) :=
  ((ϑ : ℂ) / ((Real.sqrt ρ : ℂ) * (Real.sqrt (Pd / sumVarVu₀) : ℂ) *
    fDown o * (pathLossAmp α y₀ : ℂ))) •
    ∑ x ∈ Φ.erase o,
      ((Real.sqrt (Pd / ∑ z ∈ collab x, varVu z) : ℂ) *
        (pathLossAmp α (posCluster x + y₀) : ℂ) * fDown x) •
        ∑ z ∈ collab x, vu z

private lemma uplinkReceivedSignal_truncated_general
    {κ ι : Type*} [DecidableEq κ] {d : ℕ}
    (Φ : Finset κ) (z : κ) (posCluster : κ → PlanarPoint) (N : κ → Finset ι)
    (posDev : κ → ι → PlanarPoint) (p : κ → ι → ℂ) (f : κ → ι → κ → ℂ)
    (wBar : κ → ι → EuclideanSpace ℂ (Fin d)) (ρ th₁ α : ℝ)
    (hp : ∀ x y, p x y = truncatedPowerAlloc ρ th₁ (posDev x y) α (f x y x))
    (hy_pos : ∀ x y, 0 < ‖posDev x y‖)
    (hf_ne : ∀ x y, th₁ ≤ Complex.normSq (f x y x) → f x y x ≠ 0) :
    uplinkReceivedSignal Φ z posCluster N posDev p f wBar α =
      (Real.sqrt ρ : ℂ) • ∑ y ∈ activeDevices (N z) (fun y ↦ f z y z) th₁, wBar z y +
        (Real.sqrt ρ : ℂ) • ∑ x ∈ Φ.erase z,
          ∑ y ∈ activeDevices (N x) (fun y ↦ f x y x) th₁,
            (((pathLossAmp α (posCluster x + posDev x y - posCluster z) : ℂ) /
              (pathLossAmp α (posDev x y) : ℂ)) * (f x y z / f x y x)) • wBar x y := by
  classical
  have hterm : ∀ (x : κ) (y : ι) (u : PlanarPoint),
      (p x y * (pathLossAmp α u : ℂ) * f x y z) • wBar x y =
        if th₁ ≤ Complex.normSq (f x y x) then
          (Real.sqrt ρ : ℂ) •
            ((((pathLossAmp α u : ℂ) / (pathLossAmp α (posDev x y) : ℂ)) *
              (f x y z / f x y x)) • wBar x y)
        else 0 := by
    intro x y u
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
  rw [uplinkReceivedSignal_apply]
  congr 1
  · rw [Finset.smul_sum, activeDevices_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hterm z y (posDev z y)]
    split_ifs with hact
    · have hamp : (pathLossAmp α (posDev z y) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pathLossAmp_pos (hy_pos z y)).ne'
      have hf0 : f z y z ≠ 0 := hf_ne z y hact
      rw [div_self hamp, div_self hf0, one_mul, one_smul]
    · rfl
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.smul_sum, activeDevices_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    exact hterm x y (posCluster x + posDev x y - posCluster z)

/-- Exact decomposition of the recovered inter-cluster global model estimate into the true
active-device model average plus normalized inter-cluster uplink and downlink error vectors. -/
theorem interClusterModelEstimate_eq_true_add_errors
    {κ ι : Type*} [DecidableEq κ] {d : ℕ}
    (Φ 𝒞 : Finset κ) (o : κ) (collab : κ → Finset κ)
    (posCluster : κ → PlanarPoint) (N : κ → Finset ι)
    (posDev : κ → ι → PlanarPoint) (p : κ → ι → ℂ) (f : κ → ι → κ → ℂ)
    (w wBar : κ → ι → EuclideanSpace ℂ (Fin d))
    (σw : κ → ι → ℝ) (μw : κ → ι → ℂ)
    (varVu : κ → ℝ) (fDown : κ → ℂ) (y₀ : PlanarPoint)
    (ρ Pd th₁ α ϑ : ℝ)
    (ho : o ∈ Φ) (hpos₀ : posCluster o = 0) (hcollab₀ : collab o = 𝒞)
    (hA : 0 < totalActiveCount 𝒞 (fun z ↦ activeDevices (N z) (fun y ↦ f z y z) th₁))
    (hρ : 0 < ρ) (hPd : 0 < Pd) (hvar₀ : 0 < ∑ z ∈ 𝒞, varVu z)
    (hf₀ : fDown o ≠ 0) (hy₀ : 0 < ‖y₀‖)
    (hy_pos : ∀ x y, 0 < ‖posDev x y‖)
    (hf_ne : ∀ x y, th₁ ≤ Complex.normSq (f x y x) → f x y x ≠ 0)
    (hp : ∀ x y, p x y = truncatedPowerAlloc ρ th₁ (posDev x y) α (f x y x))
    (hw : ∀ z ∈ 𝒞, ∀ y ∈ activeDevices (N z) (fun y ↦ f z y z) th₁,
      w z y = (σw z y : ℂ) • wBar z y + μw z y • allOnesVec d) :
    let A := fun z ↦ activeDevices (N z) (fun y ↦ f z y z) th₁
    let vu := fun x ↦ uplinkReceivedSignal Φ x posCluster N posDev p f wBar α
    let vd := interDownlinkReceivedSignal Φ collab posCluster y₀ Pd α varVu fDown vu
    let sumVar₀ := ∑ z ∈ 𝒞, varVu z
    interClusterModelEstimate 𝒞 A vd ρ Pd sumVar₀ α (fDown o) y₀ μw ϑ =
      ((1 : ℂ) / (totalActiveCount 𝒞 A : ℂ)) •
        ∑ z ∈ 𝒞, ∑ y ∈ A z, w z y +
        ((1 : ℂ) / (totalActiveCount 𝒞 A : ℂ)) •
          interUplinkError Φ 𝒞 posCluster N posDev f wBar σw th₁ α ϑ +
        ((1 : ℂ) / (totalActiveCount 𝒞 A : ℂ)) •
          interDownlinkError Φ o collab posCluster y₀ ρ Pd sumVar₀ α varVu fDown vu ϑ := by
  intro A vu vd sumVar₀
  have htot : (totalActiveCount 𝒞 A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  have hsqrt_ρ : (Real.sqrt ρ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hρ).ne'
  have hsqrt_Pd : (Real.sqrt (Pd / sumVar₀) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hPd hvar₀)).ne'
  have hamp₀ : (pathLossAmp α y₀ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pathLossAmp_pos hy₀).ne'
  have hvd_split :
      ((ϑ : ℂ) / ((Real.sqrt ρ : ℂ) * (Real.sqrt (Pd / sumVar₀) : ℂ) *
        fDown o * (pathLossAmp α y₀ : ℂ) * (totalActiveCount 𝒞 A : ℂ))) • vd =
      ((1 : ℂ) / (totalActiveCount 𝒞 A : ℂ)) •
        (((ϑ : ℂ) / (Real.sqrt ρ : ℂ)) • ∑ z ∈ 𝒞, vu z) +
        ((1 : ℂ) / (totalActiveCount 𝒞 A : ℂ)) •
          interDownlinkError Φ o collab posCluster y₀ ρ Pd sumVar₀ α varVu fDown vu ϑ := by
    have hsum : vd =
        ((Real.sqrt (Pd / sumVar₀) : ℂ) * (pathLossAmp α y₀ : ℂ) * fDown o) •
          ∑ z ∈ 𝒞, vu z +
          ∑ x ∈ Φ.erase o,
            ((Real.sqrt (Pd / ∑ z ∈ collab x, varVu z) : ℂ) *
              (pathLossAmp α (posCluster x + y₀) : ℂ) * fDown x) •
              ∑ z ∈ collab x, vu z := by
      unfold vd interDownlinkReceivedSignal
      rw [← Finset.add_sum_erase Φ _ ho, hpos₀, zero_add, hcollab₀]
    rw [hsum, smul_add, smul_smul, smul_smul]
    unfold interDownlinkError
    rw [smul_smul]
    congr 1
    · congr 1
      field_simp [htot, hsqrt_ρ, hsqrt_Pd, hf₀, hamp₀]
    · congr 1
      field_simp [htot, hsqrt_ρ, hsqrt_Pd, hf₀, hamp₀]
  have hvu_term :
      ((ϑ : ℂ) / (Real.sqrt ρ : ℂ)) • ∑ z ∈ 𝒞, vu z =
        (∑ z ∈ 𝒞, ∑ y ∈ A z, (σw z y : ℂ) • wBar z y) +
          interUplinkError Φ 𝒞 posCluster N posDev f wBar σw th₁ α ϑ := by
    have hvu : ∀ z : κ, vu z =
        (Real.sqrt ρ : ℂ) • ∑ y ∈ A z, wBar z y +
          (Real.sqrt ρ : ℂ) • ∑ x ∈ Φ.erase z,
            ∑ y ∈ A x,
              (((pathLossAmp α (posCluster x + posDev x y - posCluster z) : ℂ) /
                (pathLossAmp α (posDev x y) : ℂ)) * (f x y z / f x y x)) • wBar x y :=
      fun z ↦ uplinkReceivedSignal_truncated_general Φ z posCluster N posDev p f wBar
        ρ th₁ α hp hy_pos hf_ne
    have hsum_vu : ∑ z ∈ 𝒞, vu z =
        (Real.sqrt ρ : ℂ) • ∑ z ∈ 𝒞, ∑ y ∈ A z, wBar z y +
          (Real.sqrt ρ : ℂ) • ∑ z ∈ 𝒞, ∑ x ∈ Φ.erase z,
            ∑ y ∈ A x,
              (((pathLossAmp α (posCluster x + posDev x y - posCluster z) : ℂ) /
                (pathLossAmp α (posDev x y) : ℂ)) * (f x y z / f x y x)) • wBar x y := by
      simp_rw [hvu, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [hsum_vu, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hsqrt_ρ]
    unfold interUplinkError
    rw [← add_assoc]
    congr 1
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← add_smul]
    congr 1
    push_cast
    ring
  have hw_sum :
      (∑ z ∈ 𝒞, ∑ y ∈ A z, w z y) =
        (∑ z ∈ 𝒞, ∑ y ∈ A z, (σw z y : ℂ) • wBar z y) +
          (∑ z ∈ 𝒞, ∑ y ∈ A z, μw z y • allOnesVec d) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (hw z hz)
  unfold interClusterModelEstimate
  rw [hvd_split, hvu_term, smul_add, hw_sum, smul_add]
  abel

/-! ### Inter-Cluster Distortion and Sigma-Indexed Reduction to Intra-Cluster MSE -/

/-- Unnormalized inter-cluster uplink error second moment
$\mathbb{E}[\|\boldsymbol{\epsilon}_{\mathrm{u}}\|^2] =
\sum_{\mathbf{x} \in \mathcal{C}} \sum_{\mathbf{y} \in \mathcal{A}^{\mathbf{x}}}
(\vartheta - \sigma_{\mathrm{w},\mathbf{y}}^{\mathbf{x}})^2 + C \frac{\vartheta^2}{\rho} \Psi$. -/
noncomputable def interUplinkMse {κ ι : Type*} (𝒞 : Finset κ) (A : κ → Finset ι)
    (σw : κ → ι → ℝ) (ρ Ψ ϑ : ℝ) : ℝ :=
  (∑ x ∈ 𝒞, ∑ y ∈ A x, (ϑ - σw x y) ^ 2) + (𝒞.card : ℝ) * ϑ ^ 2 / ρ * Ψ

/-- Unnormalized inter-cluster downlink error second moment
$\mathbb{E}[\|\boldsymbol{\epsilon}_{\mathrm{d}_{\mathbf{y}_0}}\|^2] =
\frac{\vartheta^2 \beta}{\rho |f^{\mathbf{o}}|^2 \|\mathbf{y}_0\|^{-\alpha}}
(\rho |\mathcal{A}| + C \Psi)$. -/
noncomputable def interDownlinkMse {κ ι : Type*} (𝒞 : Finset κ) (A : κ → Finset ι)
    (ρ Ψ β gain₀ ϑ : ℝ) : ℝ :=
  ϑ ^ 2 * β / (ρ * gain₀) * (ρ * (totalActiveCount 𝒞 A : ℝ) + (𝒞.card : ℝ) * Ψ)

/-- Total inter-cluster mean squared error (distortion) as a function of $\vartheta$. -/
noncomputable def interClusterDistortion {κ ι : Type*} (𝒞 : Finset κ) (A : κ → Finset ι)
    (σw : κ → ι → ℝ) (ρ Ψ β gain₀ ϑ : ℝ) : ℝ :=
  ((totalActiveCount 𝒞 A : ℝ) ^ 2)⁻¹ *
    ((∑ x ∈ 𝒞, ∑ y ∈ A x, (ϑ - σw x y) ^ 2) + (𝒞.card : ℝ) * ϑ ^ 2 / ρ * Ψ +
      ϑ ^ 2 * β / (ρ * gain₀) * (ρ * (totalActiveCount 𝒞 A : ℝ) + (𝒞.card : ℝ) * Ψ))

theorem interClusterDistortion_eq_add_mse {κ ι : Type*} (𝒞 : Finset κ) (A : κ → Finset ι)
    (σw : κ → ι → ℝ) (ρ Ψ β gain₀ ϑ : ℝ) :
    interClusterDistortion 𝒞 A σw ρ Ψ β gain₀ ϑ =
      ((totalActiveCount 𝒞 A : ℝ) ^ 2)⁻¹ *
        (interUplinkMse 𝒞 A σw ρ Ψ ϑ + interDownlinkMse 𝒞 A ρ Ψ β gain₀ ϑ) := by
  unfold interClusterDistortion interUplinkMse interDownlinkMse
  rfl

/-- Optimal inter-cluster receive normalizing factor
$\vartheta_{\mathrm{d}_{\mathbf{y}_0}}^* =
\frac{\sum_{\mathbf{x} \in \mathcal{C}} \sum_{\mathbf{y} \in \mathcal{A}^{\mathbf{x}}}
\sigma_{\mathrm{w},\mathbf{y}}^{\mathbf{x}}}
{(1 + \beta / \mathrm{gain}_0)(|\mathcal{A}| + C \Psi / \rho)}$. -/
noncomputable def optimalInterNormalizingFactor {κ ι : Type*} (𝒞 : Finset κ) (A : κ → Finset ι)
    (σw : κ → ι → ℝ) (ρ Ψ β gain₀ : ℝ) : ℝ :=
  (∑ x ∈ 𝒞, ∑ y ∈ A x, σw x y) /
    ((1 + β / gain₀) * ((totalActiveCount 𝒞 A : ℝ) + (𝒞.card : ℝ) * Ψ / ρ))

/-- Minimum achievable inter-cluster mean squared error at `optimalInterNormalizingFactor`. -/
noncomputable def minInterClusterDistortion {κ ι : Type*} (𝒞 : Finset κ) (A : κ → Finset ι)
    (σw : κ → ι → ℝ) (ρ Ψ β gain₀ : ℝ) : ℝ :=
  (∑ x ∈ 𝒞, ∑ y ∈ A x, (σw x y) ^ 2) / ((totalActiveCount 𝒞 A : ℝ) ^ 2) -
    (∑ x ∈ 𝒞, ∑ y ∈ A x, σw x y) ^ 2 /
      ((1 + β / gain₀) * ((totalActiveCount 𝒞 A : ℝ) ^ 2) *
        ((totalActiveCount 𝒞 A : ℝ) + (𝒞.card : ℝ) * Ψ / ρ))

/-- Exact bridge reducing `interClusterDistortion` over `(𝒞, A)` to `intraClusterDistortion`
over the sigma-indexed active device set `𝒞.sigma A` with effective interference power
`𝒞.card * Ψ`. -/
theorem interClusterDistortion_eq_intraClusterDistortion {κ ι : Type*}
    (𝒞 : Finset κ) (A : κ → Finset ι) (σw : κ → ι → ℝ) (ρ Ψ β gain₀ ϑ : ℝ) :
    interClusterDistortion 𝒞 A σw ρ Ψ β gain₀ ϑ =
      intraClusterDistortion (𝒞.sigma A) (fun p ↦ σw p.1 p.2)
        ρ ((𝒞.card : ℝ) * Ψ) β gain₀ ϑ := by
  unfold interClusterDistortion
  rw [intraClusterDistortion_apply, Finset.card_sigma, totalActiveCount_def, Finset.sum_sigma]
  ring

/-- Bridge identifying `optimalInterNormalizingFactor` with `optimalIntraNormalizingFactor`
on `𝒞.sigma A` with effective interference `𝒞.card * Ψ`. -/
theorem optimalInterNormalizingFactor_eq_intra {κ ι : Type*}
    (𝒞 : Finset κ) (A : κ → Finset ι) (σw : κ → ι → ℝ) (ρ Ψ β gain₀ : ℝ) :
    optimalInterNormalizingFactor 𝒞 A σw ρ Ψ β gain₀ =
      optimalIntraNormalizingFactor (𝒞.sigma A) (fun p ↦ σw p.1 p.2)
        ρ ((𝒞.card : ℝ) * Ψ) β gain₀ := by
  unfold optimalInterNormalizingFactor
  rw [optimalIntraNormalizingFactor_apply, Finset.card_sigma, totalActiveCount_def,
    Finset.sum_sigma]

/-- Bridge identifying `minInterClusterDistortion` with `minIntraClusterDistortion` on
`𝒞.sigma A` with effective interference `𝒞.card * Ψ`. -/
theorem minInterClusterDistortion_eq_intra {κ ι : Type*}
    (𝒞 : Finset κ) (A : κ → Finset ι) (σw : κ → ι → ℝ) (ρ Ψ β gain₀ : ℝ) :
    minInterClusterDistortion 𝒞 A σw ρ Ψ β gain₀ =
      minIntraClusterDistortion (𝒞.sigma A) (fun p ↦ σw p.1 p.2)
        ρ ((𝒞.card : ℝ) * Ψ) β gain₀ := by
  unfold minInterClusterDistortion
  rw [minIntraClusterDistortion_apply, Finset.card_sigma, totalActiveCount_def, Finset.sum_sigma,
    Finset.sum_sigma]

private lemma collab_sigma_nonempty {κ ι : Type*} {𝒞 : Finset κ} {A : κ → Finset ι}
    (hA : 0 < totalActiveCount 𝒞 A) :
    (𝒞.sigma A).Nonempty := by
  rw [← Finset.card_pos, Finset.card_sigma, ← totalActiveCount_def]
  exact hA

/-! ### Global Optimality and Scaling Laws (Equation (26) and Lines 331–337) -/

/-- Evaluating `interClusterDistortion` at `optimalInterNormalizingFactor` yields
`minInterClusterDistortion`. -/
theorem interClusterDistortion_optimal_eq_min {κ ι : Type*} (𝒞 : Finset κ) (A : κ → Finset ι)
    (σw : κ → ι → ℝ) {ρ Ψ β gain₀ : ℝ} (hA : 0 < totalActiveCount 𝒞 A)
    (hρ : 0 < ρ) (hΨ : 0 ≤ Ψ) (hβ : 0 ≤ β) (hgain : 0 < gain₀) :
    interClusterDistortion 𝒞 A σw ρ Ψ β gain₀
      (optimalInterNormalizingFactor 𝒞 A σw ρ Ψ β gain₀) =
      minInterClusterDistortion 𝒞 A σw ρ Ψ β gain₀ := by
  rw [interClusterDistortion_eq_intraClusterDistortion, optimalInterNormalizingFactor_eq_intra,
    minInterClusterDistortion_eq_intra]
  exact intraClusterDistortion_optimal_eq_min (𝒞.sigma A) (fun p ↦ σw p.1 p.2)
    (collab_sigma_nonempty hA) hρ (mul_nonneg (Nat.cast_nonneg _) hΨ) hβ hgain

/-- First-order optimality condition: the derivative of `interClusterDistortion` vanishes at
`optimalInterNormalizingFactor`. -/
theorem deriv_interClusterDistortion_optimal_eq_zero {κ ι : Type*}
    (𝒞 : Finset κ) (A : κ → Finset ι) (σw : κ → ι → ℝ) {ρ Ψ β gain₀ : ℝ}
    (hA : 0 < totalActiveCount 𝒞 A) (hρ : 0 < ρ) (hΨ : 0 ≤ Ψ) (hβ : 0 ≤ β)
    (hgain : 0 < gain₀) :
    deriv (interClusterDistortion 𝒞 A σw ρ Ψ β gain₀)
      (optimalInterNormalizingFactor 𝒞 A σw ρ Ψ β gain₀) = 0 := by
  have hfun : interClusterDistortion 𝒞 A σw ρ Ψ β gain₀ =
      intraClusterDistortion (𝒞.sigma A) (fun p ↦ σw p.1 p.2)
        ρ ((𝒞.card : ℝ) * Ψ) β gain₀ := by
    ext ϑ
    exact interClusterDistortion_eq_intraClusterDistortion 𝒞 A σw ρ Ψ β gain₀ ϑ
  rw [hfun, optimalInterNormalizingFactor_eq_intra]
  exact deriv_intraClusterDistortion_optimal_eq_zero (𝒞.sigma A) (fun p ↦ σw p.1 p.2)
    (collab_sigma_nonempty hA) hρ (mul_nonneg (Nat.cast_nonneg _) hΨ) hβ hgain

/-- Global optimality of `optimalInterNormalizingFactor`: no normalizing factor
$\vartheta \in \mathbb{R}$ achieves a smaller inter-cluster MSE. -/
theorem optimalInterNormalizingFactor_isMin {κ ι : Type*} (𝒞 : Finset κ) (A : κ → Finset ι)
    (σw : κ → ι → ℝ) {ρ Ψ β gain₀ : ℝ} (hA : 0 < totalActiveCount 𝒞 A)
    (hρ : 0 < ρ) (hΨ : 0 ≤ Ψ) (hβ : 0 ≤ β) (hgain : 0 < gain₀) (ϑ : ℝ) :
    interClusterDistortion 𝒞 A σw ρ Ψ β gain₀
      (optimalInterNormalizingFactor 𝒞 A σw ρ Ψ β gain₀) ≤
      interClusterDistortion 𝒞 A σw ρ Ψ β gain₀ ϑ := by
  rw [interClusterDistortion_eq_intraClusterDistortion, optimalInterNormalizingFactor_eq_intra,
    interClusterDistortion_eq_intraClusterDistortion]
  exact optimalIntraNormalizingFactor_isMin (𝒞.sigma A) (fun p ↦ σw p.1 p.2)
    (collab_sigma_nonempty hA) hρ (mul_nonneg (Nat.cast_nonneg _) hΨ) hβ hgain ϑ

/-- Unique-minimizer characterization: `interClusterDistortion` achieves its minimum if and
only if $\vartheta$ equals `optimalInterNormalizingFactor`. -/
theorem interClusterDistortion_eq_min_iff {κ ι : Type*} (𝒞 : Finset κ) (A : κ → Finset ι)
    (σw : κ → ι → ℝ) {ρ Ψ β gain₀ : ℝ} (hA : 0 < totalActiveCount 𝒞 A)
    (hρ : 0 < ρ) (hΨ : 0 ≤ Ψ) (hβ : 0 ≤ β) (hgain : 0 < gain₀) (ϑ : ℝ) :
    interClusterDistortion 𝒞 A σw ρ Ψ β gain₀ ϑ =
      minInterClusterDistortion 𝒞 A σw ρ Ψ β gain₀ ↔
      ϑ = optimalInterNormalizingFactor 𝒞 A σw ρ Ψ β gain₀ := by
  rw [interClusterDistortion_eq_intraClusterDistortion, minInterClusterDistortion_eq_intra,
    optimalInterNormalizingFactor_eq_intra,
    intraClusterDistortion_quadratic_expansion (𝒞.sigma A) (fun p ↦ σw p.1 p.2)
      (collab_sigma_nonempty hA) hρ (mul_nonneg (Nat.cast_nonneg _) hΨ) hβ hgain ϑ,
    add_eq_left, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  have hcard_pos : 0 < ((𝒞.sigma A).card : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr (collab_sigma_nonempty hA)))
  have h1 : 0 < 1 + β / gain₀ := by linarith [div_nonneg hβ hgain.le]
  have h2 : 0 < ((𝒞.sigma A).card : ℝ) + (𝒞.card : ℝ) * Ψ / ρ := by
    have hc : (1 : ℝ) ≤ ((𝒞.sigma A).card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr (collab_sigma_nonempty hA)
    linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg 𝒞.card) hΨ) hρ.le]
  have hcoeff_ne :
      (((𝒞.sigma A).card : ℝ) ^ 2)⁻¹ *
        ((1 + β / gain₀) * (((𝒞.sigma A).card : ℝ) + (𝒞.card : ℝ) * Ψ / ρ)) ≠ 0 :=
    (mul_pos (inv_pos.mpr hcard_pos) (mul_pos h1 h2)).ne'
  simp only [hcoeff_ne, false_or]

/-- Under optimal normalization with $\beta(\lambda_{\mathrm{p}}) = c_\beta \lambda_{\mathrm{p}}$
and $\Psi(\lambda_{\mathrm{p}}) = c_\Psi \lambda_{\mathrm{p}}$ over $C = |\mathcal{C}| \ge 1$
collaborating clusters, the reduction below the constant ceiling scales as
$\Theta(\lambda_{\mathrm{p}}^{-2})$ as $\lambda_{\mathrm{p}} \to \infty$. -/
theorem minInterClusterDistortion_gap_isTheta_inv_sq {κ ι : Type*}
    (𝒞 : Finset κ) (A : κ → Finset ι) (σw : κ → ι → ℝ)
    {ρ gain₀ cΨ cβ : ℝ} (h𝒞 : 𝒞.Nonempty) (hA : 0 < totalActiveCount 𝒞 A)
    (hρ : 0 < ρ) (hgain : 0 < gain₀) (hcΨ : 0 < cΨ) (hcβ : 0 < cβ)
    (hsum : ∑ x ∈ 𝒞, ∑ y ∈ A x, σw x y ≠ 0) :
    (fun lamP : ℝ ↦
      (∑ x ∈ 𝒞, ∑ y ∈ A x, (σw x y) ^ 2) / ((totalActiveCount 𝒞 A : ℝ) ^ 2) -
        minInterClusterDistortion 𝒞 A σw ρ (cΨ * lamP) (cβ * lamP) gain₀) =Θ[atTop]
      (fun lamP : ℝ ↦ lamP ^ (-2 : ℝ)) := by
  have hC_pos : (0 : ℝ) < (𝒞.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr h𝒞)
  have hbridge :
      (fun lamP : ℝ ↦
        (∑ x ∈ 𝒞, ∑ y ∈ A x, (σw x y) ^ 2) / ((totalActiveCount 𝒞 A : ℝ) ^ 2) -
          minInterClusterDistortion 𝒞 A σw ρ (cΨ * lamP) (cβ * lamP) gain₀) =
      (fun lamP : ℝ ↦
        (∑ p ∈ 𝒞.sigma A, (σw p.1 p.2) ^ 2) / (((𝒞.sigma A).card : ℝ) ^ 2) -
          minIntraClusterDistortion (𝒞.sigma A) (fun p ↦ σw p.1 p.2)
            ρ (((𝒞.card : ℝ) * cΨ) * lamP) (cβ * lamP) gain₀) := by
    ext lamP
    rw [minInterClusterDistortion_eq_intra, Finset.card_sigma, totalActiveCount_def,
      Finset.sum_sigma, mul_assoc]
  rw [hbridge]
  refine minIntraClusterDistortion_gap_isTheta_inv_sq (𝒞.sigma A) (fun p ↦ σw p.1 p.2)
    (collab_sigma_nonempty hA) hρ hgain (mul_pos hC_pos hcΨ) hcβ ?_
  rwa [Finset.sum_sigma]

/-- Without adaptive normalization, for any fixed nonzero $\vartheta \ne 0$, the inter-cluster
distortion grows as $\Theta(\lambda_{\mathrm{p}}^2)$ as $\lambda_{\mathrm{p}} \to \infty$. -/
theorem fixedNormInterClusterDistortion_isTheta_sq {κ ι : Type*}
    (𝒞 : Finset κ) (A : κ → Finset ι) (σw : κ → ι → ℝ)
    {ρ gain₀ cΨ cβ ϑ : ℝ} (h𝒞 : 𝒞.Nonempty) (hA : 0 < totalActiveCount 𝒞 A)
    (hρ : 0 < ρ) (hgain : 0 < gain₀) (hcΨ : 0 < cΨ) (hcβ : 0 < cβ) (hϑ : ϑ ≠ 0) :
    (fun lamP : ℝ ↦
      interClusterDistortion 𝒞 A σw ρ (cΨ * lamP) (cβ * lamP) gain₀ ϑ) =Θ[atTop]
      (fun lamP : ℝ ↦ lamP ^ (2 : ℝ)) := by
  have hC_pos : (0 : ℝ) < (𝒞.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr h𝒞)
  have hbridge :
      (fun lamP : ℝ ↦ interClusterDistortion 𝒞 A σw ρ (cΨ * lamP) (cβ * lamP) gain₀ ϑ) =
      (fun lamP : ℝ ↦ intraClusterDistortion (𝒞.sigma A) (fun p ↦ σw p.1 p.2)
        ρ (((𝒞.card : ℝ) * cΨ) * lamP) (cβ * lamP) gain₀ ϑ) := by
    ext lamP
    rw [interClusterDistortion_eq_intraClusterDistortion, mul_assoc]
  rw [hbridge]
  exact fixedNormIntraClusterDistortion_isTheta_sq (𝒞.sigma A) (fun p ↦ σw p.1 p.2)
    (collab_sigma_nonempty hA) hρ hgain (mul_pos hC_pos hcΨ) hcβ hϑ

/-- Under i.i.d. local model variance $\sigma_{\mathrm{w},\mathbf{y}}^{\mathbf{x}} = \sigma_0$
across all collaborating devices, the minimum inter-cluster distortion splits into the uplink
and downlink terms with total active count $|\mathcal{A}|$ and effective interference
$C \Psi$. -/
theorem minInterClusterDistortion_iid_eq {κ ι : Type*} (𝒞 : Finset κ) (A : κ → Finset ι)
    (σw : κ → ι → ℝ) {σ₀ ρ Ψ β gain₀ : ℝ}
    (h𝒞 : 𝒞.Nonempty) (hA : 0 < totalActiveCount 𝒞 A)
    (hσ : ∀ x ∈ 𝒞, ∀ y ∈ A x, σw x y = σ₀)
    (hρ : 0 < ρ) (hΨ : 0 < Ψ) (hβ : 0 ≤ β) (hgain : 0 < gain₀) :
    minInterClusterDistortion 𝒞 A σw ρ Ψ β gain₀ =
      iidUplinkDistortion (totalActiveCount 𝒞 A) σ₀ ρ ((𝒞.card : ℝ) * Ψ) +
        iidDownlinkDistortion (totalActiveCount 𝒞 A) σ₀ ρ ((𝒞.card : ℝ) * Ψ) β gain₀ := by
  have hC_pos : (0 : ℝ) < (𝒞.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr h𝒞)
  rw [minInterClusterDistortion_eq_intra,
    minIntraClusterDistortion_iid_eq (𝒞.sigma A) (fun p ↦ σw p.1 p.2)
      (collab_sigma_nonempty hA)
      (fun p hp ↦ hσ p.1 (Finset.mem_sigma.mp hp).1 p.2 (Finset.mem_sigma.mp hp).2)
      hρ (mul_pos hC_pos hΨ) hβ hgain,
    Finset.card_sigma, totalActiveCount_def]

/-- Consequently, under i.i.d. local model variance with $C$ collaborating clusters, the
minimum inter-cluster distortion decays as $O(|\mathcal{A}|^{-1})$ as the total active device
count $|\mathcal{A}| \to \infty$. -/
theorem minInterClusterDistortion_iid_isBigO {C : ℕ} {σ₀ ρ Ψ β gain₀ : ℝ}
    (hC : 0 < C) (hρ : 0 < ρ) (hΨ : 0 < Ψ) (hβ : 0 ≤ β) (hgain : 0 < gain₀) :
    (fun nTotal : ℕ ↦
      iidUplinkDistortion nTotal σ₀ ρ ((C : ℝ) * Ψ) +
        iidDownlinkDistortion nTotal σ₀ ρ ((C : ℝ) * Ψ) β gain₀) =O[atTop]
      (fun nTotal : ℕ ↦ ((nTotal : ℝ))⁻¹) :=
  minIntraClusterDistortion_iid_isBigO hρ (mul_pos (Nat.cast_pos.mpr hC) hΨ) hβ hgain

end

end Papers.arxiv_2401_01442
