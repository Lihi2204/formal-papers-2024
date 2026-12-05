module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa S. Abbas, Zahra Mobini, Hien Quoc
   Ngo, Michail Matthaiou, "Unicast-Multicast Cell-Free Massive MIMO: Gradient-Based Resource
   Allocation", arXiv:2410.03506 (v1), https://arxiv.org/abs/2410.03506v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
public import PaperLib.Probability.Distributions.ComplexWishart.GramEnsemble

/-!
# System Model Definitions for Unicast-Multicast Cell-Free Massive MIMO

This module defines the Section II and Section IV mathematical objects for `arXiv:2410.03506v1`,
including channel vectors, orthonormal pilot books, uplink pilot signals and MMSE channel
estimates, downlink MR-precoded signals, closed-form UatF SINR/SE expressions, the canonical
product probability space for small-scale fading, uplink pilot noise, data symbols, and receiver
noise, and Section IV large-scale fading / shadowing correlation formulas.

## Source correspondence

- `Globecom.tex`, lines 301–427 and 812–828 (`arXiv:2410.03506v1`): Equations (1)–(11),
  Proposition 1, and Equation (51).
-/

public section

namespace Papers.arxiv_2410_03506

open scoped BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### Section II: Channel Model and Uplink Training -/

section SystemModel

variable {N U M : Type*} {K : M → Type*}

/-- Unicast channel vector $\mathbf{c}_{n,u} = \beta_{n,u}^{1/2} \mathbf{h}_{n,u} \in \mathbb{C}^L$
between unicast user $u$ and AP $n$. -/
noncomputable def unicastChannelVec {L : ℕ} (β_nu : ℝ) (h_nu : Fin L → ℂ) : Fin L → ℂ :=
  fun l ↦ (Real.sqrt β_nu : ℂ) * h_nu l

@[simp]
lemma unicastChannelVec_apply {L : ℕ} (β_nu : ℝ) (h_nu : Fin L → ℂ) (l : Fin L) :
    unicastChannelVec β_nu h_nu l = (Real.sqrt β_nu : ℂ) * h_nu l := by rfl

/-- Multicast channel vector
$\mathbf{t}_{n,m,k} = \lambda_{n,m,k}^{1/2} \mathbf{h}_{n,m,k} \in \mathbb{C}^L$ between user $k$
of multicast group $m$ and AP $n$. -/
noncomputable def multicastChannelVec {L : ℕ} (lam_nmk : ℝ) (h_nmk : Fin L → ℂ) : Fin L → ℂ :=
  fun l ↦ (Real.sqrt lam_nmk : ℂ) * h_nmk l

@[simp]
lemma multicastChannelVec_apply {L : ℕ} (lam_nmk : ℝ) (h_nmk : Fin L → ℂ) (l : Fin L) :
    multicastChannelVec lam_nmk h_nmk l = (Real.sqrt lam_nmk : ℂ) * h_nmk l := by rfl

/-- Hermitian inner product $\boldsymbol{\phi}^H \boldsymbol{\psi} = \sum_t \phi_t^* \psi_t$ of
two length-$\tau$ complex pilot sequences. -/
def pilotInner {τ : ℕ} (φ ψ : Fin τ → ℂ) : ℂ :=
  ∑ t : Fin τ, star (φ t) * ψ t

lemma pilotInner_def {τ : ℕ} (φ ψ : Fin τ → ℂ) :
    pilotInner φ ψ = ∑ t : Fin τ, star (φ t) * ψ t := by rfl

/-- Squared Euclidean norm $\|\mathbf{v}\|^2 = \sum_l |v_l|^2$ of a complex vector in
$\mathbb{C}^L$. -/
def complexVecNormSq {L : ℕ} (v : Fin L → ℂ) : ℝ :=
  ∑ l : Fin L, Complex.normSq (v l)

lemma complexVecNormSq_def {L : ℕ} (v : Fin L → ℂ) :
    complexVecNormSq v = ∑ l : Fin L, Complex.normSq (v l) := by rfl

/-- Mutual orthonormality of the $U$ unicast pilot sequences
$\boldsymbol{\phi}_u \in \mathbb{C}^\tau$ and the $M$ shared multicast pilot sequences
$\boldsymbol{\varphi}_m \in \mathbb{C}^\tau$. -/
structure IsOrthonormalPilotBook [DecidableEq U] [DecidableEq M] {τ : ℕ}
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ) : Prop where
  /-- Unicast pilots are orthonormal:
  $\boldsymbol{\phi}_{u'}^H \boldsymbol{\phi}_u = \delta_{u',u}$. -/
  unicast_orth : ∀ u' u : U, pilotInner (φ u') (φ u) = if u' = u then 1 else 0
  /-- Multicast pilots are orthonormal:
  $\boldsymbol{\varphi}_{m'}^H \boldsymbol{\varphi}_m = \delta_{m',m}$. -/
  multicast_orth : ∀ m' m : M, pilotInner (φ_mc m') (φ_mc m) = if m' = m then 1 else 0
  /-- Unicast and multicast pilots are mutually orthogonal:
  $\boldsymbol{\phi}_u^H \boldsymbol{\varphi}_m = 0$. -/
  cross_unicast_multicast : ∀ u : U, ∀ m : M, pilotInner (φ u) (φ_mc m) = 0
  /-- Multicast and unicast pilots are mutually orthogonal:
  $\boldsymbol{\varphi}_m^H \boldsymbol{\phi}_u = 0$. -/
  cross_multicast_unicast : ∀ m : M, ∀ u : U, pilotInner (φ_mc m) (φ u) = 0

/-- Received pilot signal matrix $\mathbf{Y}_{n,p} \in \mathbb{C}^{L \times \tau}$ at the
$n$-th AP during uplink training (Equation (1)). -/
noncomputable def receivedPilotMatrix [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    {L τ : ℕ} (p_ul : ℝ)
    (c_n : U → Fin L → ℂ) (t_n : ∀ m : M, K m → Fin L → ℂ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (W_np : Fin L → Fin τ → ℂ) : Fin L → Fin τ → ℂ :=
  fun l s ↦
    (Real.sqrt ((τ : ℝ) * p_ul) : ℂ) * ∑ u : U, c_n u l * star (φ u s) +
    (Real.sqrt ((τ : ℝ) * p_ul) : ℂ) *
      ∑ m : M, ∑ k : K m, t_n m k l * star (φ_mc m s) +
    W_np l s

@[simp]
lemma receivedPilotMatrix_apply [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    {L τ : ℕ} (p_ul : ℝ)
    (c_n : U → Fin L → ℂ) (t_n : ∀ m : M, K m → Fin L → ℂ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (W_np : Fin L → Fin τ → ℂ) (l : Fin L) (s : Fin τ) :
    receivedPilotMatrix p_ul c_n t_n φ φ_mc W_np l s =
      (Real.sqrt ((τ : ℝ) * p_ul) : ℂ) * ∑ u : U, c_n u l * star (φ u s) +
      (Real.sqrt ((τ : ℝ) * p_ul) : ℂ) *
        ∑ m : M, ∑ k : K m, t_n m k l * star (φ_mc m s) +
      W_np l s := by rfl

/-- Projection $\mathbf{\check{y}} = \mathbf{Y}_{n,p} \boldsymbol{\psi} \in \mathbb{C}^L$ of the
received pilot matrix onto $\boldsymbol{\psi} \in \mathbb{C}^\tau$ (Equation (2)). -/
def projectPilot {L τ : ℕ} (Y_np : Fin L → Fin τ → ℂ) (ψ : Fin τ → ℂ) : Fin L → ℂ :=
  fun l ↦ ∑ s : Fin τ, Y_np l s * ψ s

@[simp]
lemma projectPilot_apply {L τ : ℕ} (Y_np : Fin L → Fin τ → ℂ) (ψ : Fin τ → ℂ) (l : Fin L) :
    projectPilot Y_np ψ l = ∑ s : Fin τ, Y_np l s * ψ s := by rfl

/-- Unicast MMSE scalar filter coefficient
$\frac{\sqrt{\tau p_{\mathrm{ul}}} \beta_{n,u}}{\tau p_{\mathrm{ul}} \beta_{n,u} + 1}$. -/
noncomputable def unicastMMSECoeff (τ p_ul β_nu : ℝ) : ℝ :=
  Real.sqrt (τ * p_ul) * β_nu / (τ * p_ul * β_nu + 1)

lemma unicastMMSECoeff_def (τ p_ul β_nu : ℝ) :
    unicastMMSECoeff τ p_ul β_nu =
      Real.sqrt (τ * p_ul) * β_nu / (τ * p_ul * β_nu + 1) := by rfl

/-- MMSE estimate $\mathbf{\hat{c}}_{n,u} \in \mathbb{C}^L$ of $\mathbf{c}_{n,u}$. -/
noncomputable def unicastChannelEst {L : ℕ} (τ p_ul β_nu : ℝ)
    (y_npu : Fin L → ℂ) : Fin L → ℂ :=
  fun l ↦ (unicastMMSECoeff τ p_ul β_nu : ℂ) * y_npu l

@[simp]
lemma unicastChannelEst_apply {L : ℕ} (τ p_ul β_nu : ℝ)
    (y_npu : Fin L → ℂ) (l : Fin L) :
    unicastChannelEst τ p_ul β_nu y_npu l =
      (unicastMMSECoeff τ p_ul β_nu : ℂ) * y_npu l := by rfl

/-- Per-antenna variance $\gamma_{n,u} =
\frac{\tau p_{\mathrm{ul}} \beta_{n,u}^2}{\tau p_{\mathrm{ul}} \beta_{n,u} + 1}$
of $\mathbf{\hat{c}}_{n,u}$. -/
noncomputable def unicastEstVar (τ p_ul β_nu : ℝ) : ℝ :=
  τ * p_ul * β_nu ^ 2 / (τ * p_ul * β_nu + 1)

lemma unicastEstVar_def (τ p_ul β_nu : ℝ) :
    unicastEstVar τ p_ul β_nu =
      τ * p_ul * β_nu ^ 2 / (τ * p_ul * β_nu + 1) := by rfl

/-- Multicast user MMSE scalar filter coefficient
$\frac{\sqrt{\tau p_{\mathrm{ul}}} \lambda_{n,m,k}}
      {\tau p_{\mathrm{ul}} \sum_t \lambda_{n,m,t} + 1}$. -/
noncomputable def multicastUserMMSECoeff {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (k : K m) : ℝ :=
  Real.sqrt (τ * p_ul) * lam_nm k / (τ * p_ul * (∑ t : K m, lam_nm t) + 1)

lemma multicastUserMMSECoeff_def {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (k : K m) :
    multicastUserMMSECoeff τ p_ul lam_nm k =
      Real.sqrt (τ * p_ul) * lam_nm k / (τ * p_ul * (∑ t : K m, lam_nm t) + 1) := by rfl

/-- MMSE estimate $\mathbf{\hat{t}}_{n,m,k} \in \mathbb{C}^L$ of $\mathbf{t}_{n,m,k}$. -/
noncomputable def multicastUserChannelEst {L : ℕ} {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (k : K m) (y_npm : Fin L → ℂ) : Fin L → ℂ :=
  fun l ↦ (multicastUserMMSECoeff τ p_ul lam_nm k : ℂ) * y_npm l

@[simp]
lemma multicastUserChannelEst_apply {L : ℕ} {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (k : K m) (y_npm : Fin L → ℂ) (l : Fin L) :
    multicastUserChannelEst τ p_ul lam_nm k y_npm l =
      (multicastUserMMSECoeff τ p_ul lam_nm k : ℂ) * y_npm l := by rfl

/-- Per-antenna variance $\xi_{n,m,k} =
\frac{\tau p_{\mathrm{ul}} \lambda_{n,m,k}^2}
     {\tau p_{\mathrm{ul}} \sum_t \lambda_{n,m,t} + 1}$
of $\mathbf{\hat{t}}_{n,m,k}$. -/
noncomputable def multicastUserEstVar {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (k : K m) : ℝ :=
  τ * p_ul * (lam_nm k) ^ 2 / (τ * p_ul * (∑ t : K m, lam_nm t) + 1)

lemma multicastUserEstVar_def {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (k : K m) :
    multicastUserEstVar τ p_ul lam_nm k =
      τ * p_ul * (lam_nm k) ^ 2 / (τ * p_ul * (∑ t : K m, lam_nm t) + 1) := by rfl

/-- Aggregate multicast group MMSE scalar coefficient
$\frac{\sqrt{\tau p_{\mathrm{ul}}} \sum_k \lambda_{n,m,k}}
      {\tau p_{\mathrm{ul}} \sum_k \lambda_{n,m,k} + 1}$ (Equation (3)). -/
noncomputable def multicastGroupMMSECoeff {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) : ℝ :=
  Real.sqrt (τ * p_ul) * (∑ k : K m, lam_nm k) /
    (τ * p_ul * (∑ k : K m, lam_nm k) + 1)

lemma multicastGroupMMSECoeff_def {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) :
    multicastGroupMMSECoeff τ p_ul lam_nm =
      Real.sqrt (τ * p_ul) * (∑ k : K m, lam_nm k) /
        (τ * p_ul * (∑ k : K m, lam_nm k) + 1) := by rfl

/-- Aggregate multicast group channel estimate
$\mathbf{\hat{t}}_{n,m} = \sum_{k \in \mathcal{K}_m} \mathbf{\hat{t}}_{n,m,k} \in \mathbb{C}^L$
(Equation (3)). -/
noncomputable def multicastGroupChannelEst {L : ℕ} {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (y_npm : Fin L → ℂ) : Fin L → ℂ :=
  fun l ↦ (multicastGroupMMSECoeff τ p_ul lam_nm : ℂ) * y_npm l

@[simp]
lemma multicastGroupChannelEst_apply {L : ℕ} {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (y_npm : Fin L → ℂ) (l : Fin L) :
    multicastGroupChannelEst τ p_ul lam_nm y_npm l =
      (multicastGroupMMSECoeff τ p_ul lam_nm : ℂ) * y_npm l := by rfl

/-- Per-antenna mean square $\zeta_{n,m} =
\frac{(\sqrt{\tau p_{\mathrm{ul}}} \sum_k \lambda_{n,m,k})^2}
     {\tau p_{\mathrm{ul}} \sum_k \lambda_{n,m,k} + 1}$ of $\mathbf{\hat{t}}_{n,m}$. -/
noncomputable def multicastGroupEstVar {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) : ℝ :=
  (Real.sqrt (τ * p_ul) * (∑ k : K m, lam_nm k)) ^ 2 /
    (τ * p_ul * (∑ k : K m, lam_nm k) + 1)

lemma multicastGroupEstVar_def {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) :
    multicastGroupEstVar τ p_ul lam_nm =
      (Real.sqrt (τ * p_ul) * (∑ k : K m, lam_nm k)) ^ 2 /
        (τ * p_ul * (∑ k : K m, lam_nm k) + 1) := by rfl

/-! ### Subsection II-B: Downlink Data Transmission and SE Expressions -/

/-- Binary AP-user association predicate $x \in \{0, 1\}$ (Equations (4)–(5),
`\label{eq:anu}` and `\label{eq:anm}`). -/
def IsBinaryAssociation (a : N → U → ℝ) (a_mc : N → M → ℝ) : Prop :=
  (∀ n u, a n u = 0 ∨ a n u = 1) ∧ (∀ n m, a_mc n m = 0 ∨ a_mc n m = 1)

lemma isBinaryAssociation_iff (a : N → U → ℝ) (a_mc : N → M → ℝ) :
    IsBinaryAssociation a a_mc ↔
      (∀ n u, a n u = 0 ∨ a n u = 1) ∧ (∀ n m, a_mc n m = 0 ∨ a_mc n m = 1) := Iff.rfl

/-- Downlink transmitted signal $\boldsymbol{x}_n \in \mathbb{C}^L$ from the $n$-th AP under
maximum-ratio (MR) precoding (Equation (6)). -/
noncomputable def apTransmitSignal [Fintype U] [Fintype M] {L : ℕ} (p_dl : ℝ)
    (a_n : U → ℝ) (a_mc_n : M → ℝ) (η_n : U → ℝ) (η_mc_n : M → ℝ)
    (c_hat_n : U → Fin L → ℂ) (t_hat_n : M → Fin L → ℂ)
    (q : U → ℂ) (q_mc : M → ℂ) : Fin L → ℂ :=
  fun l ↦
    (Real.sqrt p_dl : ℂ) *
      ∑ u : U, (a_n u * Real.sqrt (η_n u) : ℂ) * star (c_hat_n u l) * q u +
    (Real.sqrt p_dl : ℂ) *
      ∑ m : M, (a_mc_n m * Real.sqrt (η_mc_n m) : ℂ) * star (t_hat_n m l) * q_mc m

@[simp]
lemma apTransmitSignal_apply [Fintype U] [Fintype M] {L : ℕ} (p_dl : ℝ)
    (a_n : U → ℝ) (a_mc_n : M → ℝ) (η_n : U → ℝ) (η_mc_n : M → ℝ)
    (c_hat_n : U → Fin L → ℂ) (t_hat_n : M → Fin L → ℂ)
    (q : U → ℂ) (q_mc : M → ℂ) (l : Fin L) :
    apTransmitSignal p_dl a_n a_mc_n η_n η_mc_n c_hat_n t_hat_n q q_mc l =
      (Real.sqrt p_dl : ℂ) *
        ∑ u : U, (a_n u * Real.sqrt (η_n u) : ℂ) * star (c_hat_n u l) * q u +
      (Real.sqrt p_dl : ℂ) *
        ∑ m : M, (a_mc_n m * Real.sqrt (η_mc_n m) : ℂ) * star (t_hat_n m l) * q_mc m := by rfl

/-- Left-hand side $L \sum_{u} a_{n,u}^2 \eta_{n,u} \gamma_{n,u} +
L \sum_{m} \bar{a}_{n,m}^2 \bar{\eta}_{n,m} \zeta_{n,m}$
of the normalized per-AP transmit power constraint (Equation (7)). -/
def apNormalizedPowerLHS [Fintype U] [Fintype M] (L : ℝ) (a_n : U → ℝ) (a_mc_n : M → ℝ)
    (η_n : U → ℝ) (η_mc_n : M → ℝ) (γ_n : U → ℝ) (ζ_n : M → ℝ) : ℝ :=
  L * ∑ u : U, (a_n u) ^ 2 * η_n u * γ_n u +
  L * ∑ m : M, (a_mc_n m) ^ 2 * η_mc_n m * ζ_n m

lemma apNormalizedPowerLHS_def [Fintype U] [Fintype M] (L : ℝ) (a_n : U → ℝ) (a_mc_n : M → ℝ)
    (η_n : U → ℝ) (η_mc_n : M → ℝ) (γ_n : U → ℝ) (ζ_n : M → ℝ) :
    apNormalizedPowerLHS L a_n a_mc_n η_n η_mc_n γ_n ζ_n =
      L * ∑ u : U, (a_n u) ^ 2 * η_n u * γ_n u +
      L * ∑ m : M, (a_mc_n m) ^ 2 * η_mc_n m * ζ_n m := by rfl

/-- Non-conjugate bilinear transpose inner product $\mathbf{c}^T \mathbf{x} = \sum_l c_l x_l$
for vectors in $\mathbb{C}^L$. -/
def vecTransposeMul {L : ℕ} (c x : Fin L → ℂ) : ℂ :=
  ∑ l : Fin L, c l * x l

lemma vecTransposeMul_def {L : ℕ} (c x : Fin L → ℂ) :
    vecTransposeMul c x = ∑ l : Fin L, c l * x l := by rfl

/-- Downlink received signal $r_u = \sum_{n \in \mathcal{N}} \mathbf{c}_{n,u}^T \boldsymbol{x}_n
+ w_u$ at unicast user $u$ (Equation (8)). -/
noncomputable def unicastReceivedSignal [Fintype N] [Fintype U] [Fintype M] {L : ℕ} (p_dl : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (c : N → U → Fin L → ℂ) (c_hat : N → U → Fin L → ℂ) (t_hat : N → M → Fin L → ℂ)
    (q : U → ℂ) (q_mc : M → ℂ) (w_u : ℂ) (u : U) : ℂ :=
  (Real.sqrt p_dl : ℂ) *
    ∑ u' : U, ∑ n : N, (a n u' * Real.sqrt (η n u') : ℂ) *
      vecTransposeMul (c n u) (fun l ↦ star (c_hat n u' l)) * q u' +
  (Real.sqrt p_dl : ℂ) *
    ∑ m : M, ∑ n : N, (a_mc n m * Real.sqrt (η_mc n m) : ℂ) *
      vecTransposeMul (c n u) (fun l ↦ star (t_hat n m l)) * q_mc m +
  w_u

lemma unicastReceivedSignal_def [Fintype N] [Fintype U] [Fintype M] {L : ℕ} (p_dl : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (c : N → U → Fin L → ℂ) (c_hat : N → U → Fin L → ℂ) (t_hat : N → M → Fin L → ℂ)
    (q : U → ℂ) (q_mc : M → ℂ) (w_u : ℂ) (u : U) :
    unicastReceivedSignal p_dl a a_mc η η_mc c c_hat t_hat q q_mc w_u u =
      (Real.sqrt p_dl : ℂ) *
        ∑ u' : U, ∑ n : N, (a n u' * Real.sqrt (η n u') : ℂ) *
          vecTransposeMul (c n u) (fun l ↦ star (c_hat n u' l)) * q u' +
      (Real.sqrt p_dl : ℂ) *
        ∑ m : M, ∑ n : N, (a_mc n m * Real.sqrt (η_mc n m) : ℂ) *
          vecTransposeMul (c n u) (fun l ↦ star (t_hat n m l)) * q_mc m +
      w_u := by rfl

/-- Downlink received signal $r_{m,k} = \sum_{n \in \mathcal{N}} \mathbf{t}_{n,m,k}^T
\boldsymbol{x}_n + w_{m,k}$ at multicast user $k \in \mathcal{K}_m$ (Equation (9)). -/
noncomputable def multicastReceivedSignal [Fintype N] [Fintype U] [Fintype M] {L : ℕ} (p_dl : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (t : ∀ _n : N, ∀ m : M, K m → Fin L → ℂ)
    (c_hat : N → U → Fin L → ℂ) (t_hat : N → M → Fin L → ℂ)
    (q : U → ℂ) (q_mc : M → ℂ) (w_mk : ℂ) (m : M) (k : K m) : ℂ :=
  (Real.sqrt p_dl : ℂ) *
    ∑ m' : M, ∑ n : N, (a_mc n m' * Real.sqrt (η_mc n m') : ℂ) *
      vecTransposeMul (t n m k) (fun l ↦ star (t_hat n m' l)) * q_mc m' +
  (Real.sqrt p_dl : ℂ) *
    ∑ u : U, ∑ n : N, (a n u * Real.sqrt (η n u) : ℂ) *
      vecTransposeMul (t n m k) (fun l ↦ star (c_hat n u l)) * q u +
  w_mk

lemma multicastReceivedSignal_def [Fintype N] [Fintype U] [Fintype M] {L : ℕ} (p_dl : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (t : ∀ _n : N, ∀ m : M, K m → Fin L → ℂ)
    (c_hat : N → U → Fin L → ℂ) (t_hat : N → M → Fin L → ℂ)
    (q : U → ℂ) (q_mc : M → ℂ) (w_mk : ℂ) (m : M) (k : K m) :
    multicastReceivedSignal p_dl a a_mc η η_mc t c_hat t_hat q q_mc w_mk m k =
      (Real.sqrt p_dl : ℂ) *
        ∑ m' : M, ∑ n : N, (a_mc n m' * Real.sqrt (η_mc n m') : ℂ) *
          vecTransposeMul (t n m k) (fun l ↦ star (t_hat n m' l)) * q_mc m' +
      (Real.sqrt p_dl : ℂ) *
        ∑ u : U, ∑ n : N, (a n u * Real.sqrt (η n u) : ℂ) *
          vecTransposeMul (t n m k) (fun l ↦ star (c_hat n u l)) * q u +
      w_mk := by rfl

/-- Closed-form received SINR at the $u$-th unicast user, $\mathrm{SINR}_u$ (Equation (10)). -/
noncomputable def unicastSINR [Fintype N] [Fintype U] [Fintype M] (p_dl L : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (β : N → U → ℝ) (γ : N → U → ℝ) (ζ : N → M → ℝ) (u : U) : ℝ :=
  (Real.sqrt p_dl * L * ∑ n : N, a n u * Real.sqrt (η n u) * γ n u) ^ 2 /
    (p_dl * L * ∑ u' : U, ∑ n : N, a n u' * η n u' * β n u * γ n u' +
     p_dl * L * ∑ m : M, ∑ n : N, a_mc n m * η_mc n m * β n u * ζ n m + 1)

lemma unicastSINR_def [Fintype N] [Fintype U] [Fintype M] (p_dl L : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (β : N → U → ℝ) (γ : N → U → ℝ) (ζ : N → M → ℝ) (u : U) :
    unicastSINR p_dl L a a_mc η η_mc β γ ζ u =
      (Real.sqrt p_dl * L * ∑ n : N, a n u * Real.sqrt (η n u) * γ n u) ^ 2 /
        (p_dl * L * ∑ u' : U, ∑ n : N, a n u' * η n u' * β n u * γ n u' +
         p_dl * L * ∑ m : M, ∑ n : N, a_mc n m * η_mc n m * β n u * ζ n m + 1) := by rfl

/-- Closed-form received SINR at the $k$-th user of multicast group $m$, $\mathrm{SINR}_{m,k}$,
as written in Equation (11). -/
noncomputable def multicastSINR [Fintype N] [Fintype U] [Fintype M] (p_dl L : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (m : M) (k : K m) : ℝ :=
  (Real.sqrt p_dl * L * ∑ n : N, a_mc n m * Real.sqrt (η_mc n m) * ξ n m k) ^ 2 /
    (p_dl * L * ∑ m' : M, ∑ n : N, a_mc n m' * η_mc n m' * lam_mc n m k * ζ n m' +
     p_dl * L * ∑ u : U, ∑ n : N, a n u * η n u * lam_mc n m k * γ n u + 1)

lemma multicastSINR_def [Fintype N] [Fintype U] [Fintype M] (p_dl L : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (m : M) (k : K m) :
    multicastSINR p_dl L a a_mc η η_mc lam_mc γ ξ ζ m k =
      (Real.sqrt p_dl * L * ∑ n : N, a_mc n m * Real.sqrt (η_mc n m) * ξ n m k) ^ 2 /
        (p_dl * L * ∑ m' : M, ∑ n : N, a_mc n m' * η_mc n m' * lam_mc n m k * ζ n m' +
         p_dl * L * ∑ u : U, ∑ n : N, a n u * η n u * lam_mc n m k * γ n u + 1) := by rfl

/-- Full Use-and-Then-Forget received SINR at the $k$-th user of multicast group $m$ under
shared-pilot group channel estimation $\mathbf{\hat{t}}_{n,m}$, whose coherent mean gain is
$\mathbb{E}[\mathbf{t}_{n,m,k}^T \mathbf{\hat{t}}_{n,m}^*] = L \sqrt{\xi_{n,m,k}\zeta_{n,m}}$.
-/
noncomputable def multicastSINRCoherent [Fintype N] [Fintype U] [Fintype M] (p_dl L : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (m : M) (k : K m) : ℝ :=
  (Real.sqrt p_dl * L *
      ∑ n : N, a_mc n m * Real.sqrt (η_mc n m) * Real.sqrt (ξ n m k * ζ n m)) ^ 2 /
    (p_dl * L * ∑ m' : M, ∑ n : N, a_mc n m' * η_mc n m' * lam_mc n m k * ζ n m' +
     p_dl * L * ∑ u : U, ∑ n : N, a n u * η n u * lam_mc n m k * γ n u + 1)

lemma multicastSINRCoherent_def [Fintype N] [Fintype U] [Fintype M] (p_dl L : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (m : M) (k : K m) :
    multicastSINRCoherent p_dl L a a_mc η η_mc lam_mc γ ξ ζ m k =
      (Real.sqrt p_dl * L *
          ∑ n : N, a_mc n m * Real.sqrt (η_mc n m) * Real.sqrt (ξ n m k * ζ n m)) ^ 2 /
        (p_dl * L * ∑ m' : M, ∑ n : N, a_mc n m' * η_mc n m' * lam_mc n m k * ζ n m' +
         p_dl * L * ∑ u : U, ∑ n : N, a n u * η n u * lam_mc n m k * γ n u + 1) := by rfl

/-- Spectral efficiency functional $\frac{T - \tau}{T} \log_2(1 + \mathrm{SINR})$ (Proposition
1). -/
noncomputable def spectralEfficiency (T τ sinr : ℝ) : ℝ :=
  (T - τ) / T * (Real.log (1 + sinr) / Real.log 2)

lemma spectralEfficiency_def (T τ sinr : ℝ) :
    spectralEfficiency T τ sinr = (T - τ) / T * (Real.log (1 + sinr) / Real.log 2) := by rfl

/-- Downlink achievable spectral efficiency $\mathrm{SE}_u$ of unicast user $u$ (Proposition 1). -/
noncomputable def unicastSE [Fintype N] [Fintype U] [Fintype M] (T τ p_dl L : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (β : N → U → ℝ) (γ : N → U → ℝ) (ζ : N → M → ℝ) (u : U) : ℝ :=
  spectralEfficiency T τ (unicastSINR p_dl L a a_mc η η_mc β γ ζ u)

lemma unicastSE_def [Fintype N] [Fintype U] [Fintype M] (T τ p_dl L : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (β : N → U → ℝ) (γ : N → U → ℝ) (ζ : N → M → ℝ) (u : U) :
    unicastSE T τ p_dl L a a_mc η η_mc β γ ζ u =
      spectralEfficiency T τ (unicastSINR p_dl L a a_mc η η_mc β γ ζ u) := by rfl

/-- Downlink achievable spectral efficiency $\mathrm{SE}_{m,k}$ of multicast user
$k \in \mathcal{K}_m$ (Proposition 1). -/
noncomputable def multicastSE [Fintype N] [Fintype U] [Fintype M] (T τ p_dl L : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (m : M) (k : K m) : ℝ :=
  spectralEfficiency T τ (multicastSINR p_dl L a a_mc η η_mc lam_mc γ ξ ζ m k)

lemma multicastSE_def [Fintype N] [Fintype U] [Fintype M] (T τ p_dl L : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (m : M) (k : K m) :
    multicastSE T τ p_dl L a a_mc η η_mc lam_mc γ ξ ζ m k =
      spectralEfficiency T τ (multicastSINR p_dl L a a_mc η η_mc lam_mc γ ξ ζ m k) := by rfl

end SystemModel

/-! ### Canonical Stochastic CF-mMIMO Probability Space -/

section StochasticModel

variable {N U M : Type*} {K : M → Type*}

/-- Predicate on a scalar complex probability measure requiring zero mean, unit second moment,
and finite second $L^p$ moment, matching the paper's symbol and noise hypotheses. -/
structure IsZeroMeanUnitVar (μ : Measure ℂ) : Prop where
  /-- Underlying measure is a probability measure. -/
  prob : IsProbabilityMeasure μ
  /-- Coordinate random variable lies in $L^2(\mu)$. -/
  memLp_two : MemLp (fun z : ℂ ↦ z) 2 μ
  /-- Zero mean: $\mathbb{E}[z] = 0$. -/
  mean_zero : ∫ z : ℂ, z ∂μ = 0
  /-- Unit second moment: $\mathbb{E}[|z|^2] = 1$. -/
  second_moment_one : ∫ z : ℂ, Complex.normSq z ∂μ = 1

/-- Standard proper complex normal distribution $\mathcal{CN}(0, 1)$ on $\mathbb{C}$. -/
noncomputable def standardComplexGaussian1 : Measure ℂ :=
  (properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (fun z ↦ z 0)

lemma standardComplexGaussian1_def :
    standardComplexGaussian1 =
      (properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (fun z ↦ z 0) := by rfl

/-- Sample space of small-scale fading vectors $\mathbf{h}_{n,u}, \mathbf{h}_{n,m,k}$ and
uplink training additive noise matrices $\mathbf{W}_{n,p}$. -/
abbrev ChannelNoiseSpace (N U M : Type*) (K : M → Type*) (L τ : ℕ) :=
  (N × U → Fin L → ℂ) ×
  ((Σ m : M, N × K m) → Fin L → ℂ) ×
  (N → Matrix (Fin L) (Fin τ) ℂ)

/-- Sample space of transmitted data symbols $q_u, \bar{q}_m$ and receiver noise
$w_u, w_{m,k}$. -/
abbrev DataNoiseSpace (U M : Type*) (K : M → Type*) :=
  (U → ℂ) × (M → ℂ) × (U → ℂ) × ((Σ m : M, K m) → ℂ)

/-- Joint product sample space for the stochastic CF-mMIMO system model. -/
abbrev CFMIMOOutcome (N U M : Type*) (K : M → Type*) (L τ : ℕ) :=
  ChannelNoiseSpace N U M K L τ × DataNoiseSpace U M K

/-- Product law for i.i.d. small-scale fading vectors $\mathcal{CN}(0, \mathbf{I}_L)$ and
i.i.d. $\mathcal{CN}(0, 1)$ uplink pilot noise matrices $\mathbf{W}_{n,p}$. -/
noncomputable def cfMIMOChannelMeasure [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (L τ : ℕ) : Measure (ChannelNoiseSpace N U M K L τ) :=
  (Measure.pi (fun _ : N × U ↦ properComplexGaussianMeasure (0 : Fin L → ℂ) 1)).prod
    ((Measure.pi
        (fun _ : Σ m : M, N × K m ↦ properComplexGaussianMeasure (0 : Fin L → ℂ) 1)).prod
      (Measure.pi (fun _ : N ↦ complexGaussianMatrixMeasure (0 : Matrix (Fin L) (Fin τ) ℂ) 1)))

lemma cfMIMOChannelMeasure_def [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (L τ : ℕ) :
    cfMIMOChannelMeasure (N := N) (U := U) (M := M) (K := K) L τ =
      (Measure.pi (fun _ : N × U ↦ properComplexGaussianMeasure (0 : Fin L → ℂ) 1)).prod
        ((Measure.pi
            (fun _ : Σ m : M, N × K m ↦ properComplexGaussianMeasure (0 : Fin L → ℂ) 1)).prod
          (Measure.pi (fun _ : N ↦
            complexGaussianMatrixMeasure (0 : Matrix (Fin L) (Fin τ) ℂ) 1))) := by rfl

/-- Product law for independent data symbols $q_u, \bar{q}_m$ and downlink receiver noise
$w_u, w_{m,k}$. -/
noncomputable def cfMIMODataMeasure [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (μ_q : U → Measure ℂ) (μ_qmc : M → Measure ℂ)
    (μ_w : U → Measure ℂ) (μ_wmc : (Σ m : M, K m) → Measure ℂ) :
    Measure (DataNoiseSpace U M K) :=
  (Measure.pi μ_q).prod
    ((Measure.pi μ_qmc).prod ((Measure.pi μ_w).prod (Measure.pi μ_wmc)))

lemma cfMIMODataMeasure_def [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (μ_q : U → Measure ℂ) (μ_qmc : M → Measure ℂ)
    (μ_w : U → Measure ℂ) (μ_wmc : (Σ m : M, K m) → Measure ℂ) :
    cfMIMODataMeasure μ_q μ_qmc μ_w μ_wmc =
      (Measure.pi μ_q).prod
        ((Measure.pi μ_qmc).prod ((Measure.pi μ_w).prod (Measure.pi μ_wmc))) := by rfl

/-- Full joint probability measure on `CFMIMOOutcome N U M K L τ`. -/
noncomputable def cfMIMOProbMeasure [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (L τ : ℕ) (μ_q : U → Measure ℂ) (μ_qmc : M → Measure ℂ)
    (μ_w : U → Measure ℂ) (μ_wmc : (Σ m : M, K m) → Measure ℂ) :
    Measure (CFMIMOOutcome N U M K L τ) :=
  (cfMIMOChannelMeasure (N := N) (U := U) (M := M) (K := K) L τ).prod
    (cfMIMODataMeasure μ_q μ_qmc μ_w μ_wmc)

lemma cfMIMOProbMeasure_def [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (L τ : ℕ) (μ_q : U → Measure ℂ) (μ_qmc : M → Measure ℂ)
    (μ_w : U → Measure ℂ) (μ_wmc : (Σ m : M, K m) → Measure ℂ) :
    cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc =
      (cfMIMOChannelMeasure (N := N) (U := U) (M := M) (K := K) L τ).prod
        (cfMIMODataMeasure μ_q μ_qmc μ_w μ_wmc) := by rfl

/-- Standard CF-mMIMO joint probability measure using $\mathcal{CN}(0, 1)$ for all data symbols
and receiver noise components. -/
noncomputable def cfMIMOStandardMeasure [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (L τ : ℕ) : Measure (CFMIMOOutcome N U M K L τ) :=
  cfMIMOProbMeasure L τ
    (fun _ ↦ standardComplexGaussian1) (fun _ ↦ standardComplexGaussian1)
    (fun _ ↦ standardComplexGaussian1) (fun _ ↦ standardComplexGaussian1)

lemma cfMIMOStandardMeasure_def [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (L τ : ℕ) :
    cfMIMOStandardMeasure (N := N) (U := U) (M := M) (K := K) L τ =
      cfMIMOProbMeasure L τ
        (fun _ ↦ standardComplexGaussian1) (fun _ ↦ standardComplexGaussian1)
        (fun _ ↦ standardComplexGaussian1) (fun _ ↦ standardComplexGaussian1) := by rfl

/-- Unicast small-scale fading random vector $\mathbf{h}_{n,u}(\omega)$. -/
def outcomeUnicastFading {L τ : ℕ} (ω : CFMIMOOutcome N U M K L τ) (n : N) (u : U) :
    Fin L → ℂ :=
  ω.1.1 (n, u)

@[simp]
lemma outcomeUnicastFading_apply {L τ : ℕ} (ω : CFMIMOOutcome N U M K L τ) (n : N) (u : U) :
    outcomeUnicastFading ω n u = ω.1.1 (n, u) := by rfl

/-- Multicast small-scale fading random vector $\mathbf{h}_{n,m,k}(\omega)$. -/
def outcomeMulticastFading {L τ : ℕ} (ω : CFMIMOOutcome N U M K L τ)
    (m : M) (n : N) (k : K m) : Fin L → ℂ :=
  ω.1.2.1 ⟨m, (n, k)⟩

@[simp]
lemma outcomeMulticastFading_apply {L τ : ℕ} (ω : CFMIMOOutcome N U M K L τ)
    (m : M) (n : N) (k : K m) :
    outcomeMulticastFading ω m n k = ω.1.2.1 ⟨m, (n, k)⟩ := by rfl

/-- Uplink training additive noise matrix $\mathbf{W}_{n,p}(\omega)$. -/
def outcomePilotNoise {L τ : ℕ} (ω : CFMIMOOutcome N U M K L τ) (n : N) :
    Matrix (Fin L) (Fin τ) ℂ :=
  ω.1.2.2 n

@[simp]
lemma outcomePilotNoise_apply {L τ : ℕ} (ω : CFMIMOOutcome N U M K L τ) (n : N) :
    outcomePilotNoise ω n = ω.1.2.2 n := by rfl

/-- Unicast downlink symbol $q_u(\omega)$. -/
def outcomeUnicastSymbol {L τ : ℕ} (ω : CFMIMOOutcome N U M K L τ) (u : U) : ℂ :=
  ω.2.1 u

@[simp]
lemma outcomeUnicastSymbol_apply {L τ : ℕ} (ω : CFMIMOOutcome N U M K L τ) (u : U) :
    outcomeUnicastSymbol ω u = ω.2.1 u := by rfl

/-- Multicast downlink symbol $\bar{q}_m(\omega)$. -/
def outcomeMulticastSymbol {L τ : ℕ} (ω : CFMIMOOutcome N U M K L τ) (m : M) : ℂ :=
  ω.2.2.1 m

@[simp]
lemma outcomeMulticastSymbol_apply {L τ : ℕ} (ω : CFMIMOOutcome N U M K L τ) (m : M) :
    outcomeMulticastSymbol ω m = ω.2.2.1 m := by rfl

/-- Unicast receiver AWGN $w_u(\omega)$. -/
def outcomeUnicastNoise {L τ : ℕ} (ω : CFMIMOOutcome N U M K L τ) (u : U) : ℂ :=
  ω.2.2.2.1 u

@[simp]
lemma outcomeUnicastNoise_apply {L τ : ℕ} (ω : CFMIMOOutcome N U M K L τ) (u : U) :
    outcomeUnicastNoise ω u = ω.2.2.2.1 u := by rfl

/-- Multicast receiver AWGN $w_{m,k}(\omega)$. -/
def outcomeMulticastNoise {L τ : ℕ} (ω : CFMIMOOutcome N U M K L τ) (m : M) (k : K m) : ℂ :=
  ω.2.2.2.2 ⟨m, k⟩

@[simp]
lemma outcomeMulticastNoise_apply {L τ : ℕ} (ω : CFMIMOOutcome N U M K L τ) (m : M) (k : K m) :
    outcomeMulticastNoise ω m k = ω.2.2.2.2 ⟨m, k⟩ := by rfl

/-- Random unicast channel vector $\mathbf{c}_{n,u}(\omega)$. -/
noncomputable def outcomeUnicastChannel {L τ : ℕ} (β : N → U → ℝ)
    (ω : CFMIMOOutcome N U M K L τ) (n : N) (u : U) : Fin L → ℂ :=
  unicastChannelVec (β n u) (outcomeUnicastFading ω n u)

lemma outcomeUnicastChannel_def {L τ : ℕ} (β : N → U → ℝ)
    (ω : CFMIMOOutcome N U M K L τ) (n : N) (u : U) :
    outcomeUnicastChannel β ω n u =
      unicastChannelVec (β n u) (outcomeUnicastFading ω n u) := by rfl

/-- Random multicast channel vector $\mathbf{t}_{n,m,k}(\omega)$. -/
noncomputable def outcomeMulticastChannel {L τ : ℕ} (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ω : CFMIMOOutcome N U M K L τ) (n : N) (m : M) (k : K m) : Fin L → ℂ :=
  multicastChannelVec (lam_mc n m k) (outcomeMulticastFading ω m n k)

lemma outcomeMulticastChannel_def {L τ : ℕ} (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ω : CFMIMOOutcome N U M K L τ) (n : N) (m : M) (k : K m) :
    outcomeMulticastChannel lam_mc ω n m k =
      multicastChannelVec (lam_mc n m k) (outcomeMulticastFading ω m n k) := by rfl

/-- Random received pilot matrix $\mathbf{Y}_{n,p}(\omega)$ at AP $n$. -/
noncomputable def outcomeReceivedPilot [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    {L τ : ℕ} (p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (ω : CFMIMOOutcome N U M K L τ) (n : N) : Fin L → Fin τ → ℂ :=
  receivedPilotMatrix p_ul (outcomeUnicastChannel β ω n)
    (fun m k ↦ outcomeMulticastChannel lam_mc ω n m k) φ φ_mc (fun l s ↦ outcomePilotNoise ω n l s)

lemma outcomeReceivedPilot_def [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    {L τ : ℕ} (p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (ω : CFMIMOOutcome N U M K L τ) (n : N) :
    outcomeReceivedPilot p_ul β lam_mc φ φ_mc ω n =
      receivedPilotMatrix p_ul (outcomeUnicastChannel β ω n)
        (fun m k ↦ outcomeMulticastChannel lam_mc ω n m k) φ φ_mc
        (fun l s ↦ outcomePilotNoise ω n l s) := by rfl

/-- Random pilot projection $\mathbf{\check{y}}_{n,p,u}(\omega)$ for unicast user $u$. -/
noncomputable def outcomeUnicastPilotProj [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    {L τ : ℕ} (p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (ω : CFMIMOOutcome N U M K L τ) (n : N) (u : U) : Fin L → ℂ :=
  projectPilot (outcomeReceivedPilot p_ul β lam_mc φ φ_mc ω n) (φ u)

lemma outcomeUnicastPilotProj_def [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    {L τ : ℕ} (p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (ω : CFMIMOOutcome N U M K L τ) (n : N) (u : U) :
    outcomeUnicastPilotProj p_ul β lam_mc φ φ_mc ω n u =
      projectPilot (outcomeReceivedPilot p_ul β lam_mc φ φ_mc ω n) (φ u) := by rfl

/-- Random pilot projection $\mathbf{\check{y}}_{n,p,m}(\omega)$ for multicast group $m$. -/
noncomputable def outcomeMulticastPilotProj [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    {L τ : ℕ} (p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (ω : CFMIMOOutcome N U M K L τ) (n : N) (m : M) : Fin L → ℂ :=
  projectPilot (outcomeReceivedPilot p_ul β lam_mc φ φ_mc ω n) (φ_mc m)

lemma outcomeMulticastPilotProj_def [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    {L τ : ℕ} (p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (ω : CFMIMOOutcome N U M K L τ) (n : N) (m : M) :
    outcomeMulticastPilotProj p_ul β lam_mc φ φ_mc ω n m =
      projectPilot (outcomeReceivedPilot p_ul β lam_mc φ φ_mc ω n) (φ_mc m) := by rfl

/-- Random MMSE unicast estimate $\mathbf{\hat{c}}_{n,u}(\omega)$. -/
noncomputable def outcomeUnicastChannelEst [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    {L τ : ℕ} (p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (ω : CFMIMOOutcome N U M K L τ) (n : N) (u : U) : Fin L → ℂ :=
  unicastChannelEst τ p_ul (β n u) (outcomeUnicastPilotProj p_ul β lam_mc φ φ_mc ω n u)

lemma outcomeUnicastChannelEst_def [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    {L τ : ℕ} (p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (ω : CFMIMOOutcome N U M K L τ) (n : N) (u : U) :
    outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u =
      unicastChannelEst τ p_ul (β n u)
        (outcomeUnicastPilotProj p_ul β lam_mc φ φ_mc ω n u) := by rfl

/-- Random MMSE multicast user estimate $\mathbf{\hat{t}}_{n,m,k}(\omega)$. -/
noncomputable def outcomeMulticastUserChannelEst [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    {L τ : ℕ} (p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (ω : CFMIMOOutcome N U M K L τ) (n : N) (m : M) (k : K m) : Fin L → ℂ :=
  multicastUserChannelEst τ p_ul (lam_mc n m) k
    (outcomeMulticastPilotProj p_ul β lam_mc φ φ_mc ω n m)

lemma outcomeMulticastUserChannelEst_def [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    {L τ : ℕ} (p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (ω : CFMIMOOutcome N U M K L τ) (n : N) (m : M) (k : K m) :
    outcomeMulticastUserChannelEst p_ul β lam_mc φ φ_mc ω n m k =
      multicastUserChannelEst τ p_ul (lam_mc n m) k
        (outcomeMulticastPilotProj p_ul β lam_mc φ φ_mc ω n m) := by rfl

/-- Random aggregate multicast group estimate $\mathbf{\hat{t}}_{n,m}(\omega)$. -/
noncomputable def outcomeMulticastGroupChannelEst [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    {L τ : ℕ} (p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (ω : CFMIMOOutcome N U M K L τ) (n : N) (m : M) : Fin L → ℂ :=
  multicastGroupChannelEst τ p_ul (lam_mc n m)
    (outcomeMulticastPilotProj p_ul β lam_mc φ φ_mc ω n m)

lemma outcomeMulticastGroupChannelEst_def [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    {L τ : ℕ} (p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (ω : CFMIMOOutcome N U M K L τ) (n : N) (m : M) :
    outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m =
      multicastGroupChannelEst τ p_ul (lam_mc n m)
        (outcomeMulticastPilotProj p_ul β lam_mc φ φ_mc ω n m) := by rfl

end StochasticModel

/-! ### Section IV: Large-Scale Fading and Correlated Shadowing Model -/

section LargeScaleModel

/-- Path loss in dB: $\mathrm{PL}^d = -30.5 - 36.7 \log_{10}(d / 1\,\mathrm{m})$ (`Globecom.tex`,
lines 817–819). -/
noncomputable def pathLossDB (d : ℝ) : ℝ :=
  -30.5 - 36.7 * (Real.log d / Real.log 10)

lemma pathLossDB_def (d : ℝ) :
    pathLossDB d = -30.5 - 36.7 * (Real.log d / Real.log 10) := by rfl

/-- Large-scale fading coefficient $\beta_{n,u} = 10^{\mathrm{PL}_{n,u}^d / 10}
10^{F_{n,u} / 10}$ (`Globecom.tex`, lines 815–816). -/
noncomputable def largeScaleFadingCoeff (d F_dB : ℝ) : ℝ :=
  (10 : ℝ) ^ (pathLossDB d / 10) * (10 : ℝ) ^ (F_dB / 10)

lemma largeScaleFadingCoeff_def (d F_dB : ℝ) :
    largeScaleFadingCoeff d F_dB =
      (10 : ℝ) ^ (pathLossDB d / 10) * (10 : ℝ) ^ (F_dB / 10) := by rfl

/-- Spatial correlation $\mathbb{E}\{F_{n,h} F_{j,h'}\}$ of the log-normal shadowing terms
(in dB) between APs $n, j$ and users $h, h'$ at distance $\omega_{h,h'}$ (Equation (51),
`Globecom.tex`, line 825). -/
noncomputable def shadowingCovariance {N : Type*} [DecidableEq N] (n j : N) (ω_hh' : ℝ) : ℝ :=
  if j = n then (4 : ℝ) ^ 2 * (2 : ℝ) ^ (-ω_hh' / 9) else 0

lemma shadowingCovariance_def {N : Type*} [DecidableEq N] (n j : N) (ω_hh' : ℝ) :
    shadowingCovariance n j ω_hh' =
      if j = n then (4 : ℝ) ^ 2 * (2 : ℝ) ^ (-ω_hh' / 9) else 0 := by rfl

end LargeScaleModel

end Papers.arxiv_2410_03506

end
