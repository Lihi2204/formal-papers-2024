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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2410_03506.SystemDefs

/-!
# Optimization Problem Definitions for Unicast-Multicast Cell-Free Massive MIMO

This module defines the Section III and Subsection III-A optimization problem objects for
`arXiv:2410.03506v1`, including the original mixed-integer problem (12), the $\boldsymbol{\theta}$
reformulation (13)–(16), binary and QoS/coupling penalty functions (17)–(26), the convex feasible
set $\widehat{\mathcal{C}}$ (27), and the `EuclideanSpace` carrier `APGPoint`.

## Source correspondence

- `Globecom.tex`, lines 429–596 (`arXiv:2410.03506v1`): Equations (12)–(27).
-/

public section

namespace Papers.arxiv_2410_03506

open scoped BigOperators

/-! ### Section III: Problem Formulations and Penalty Reformulations -/

section ProblemDefs

variable {N U M : Type*} {K : M → Type*}

/-- Weighted sum spectral efficiency
$w_1 \sum_{u \in \mathcal{U}} \mathrm{SE}_u +
w_2 \sum_{m \in \mathcal{M}} \sum_{k \in \mathcal{K}_m} \mathrm{SE}_{m,k}$
of problem (12a). -/
noncomputable def weightedSumSE [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ) : ℝ :=
  w₁ * ∑ u : U, unicastSE T τ p_dl L a a_mc η η_mc β γ ζ u +
  w₂ * ∑ m : M, ∑ k : K m, multicastSE T τ p_dl L a a_mc η η_mc lam_mc γ ξ ζ m k

lemma weightedSumSE_def [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ) :
    weightedSumSE w₁ w₂ T τ p_dl L a a_mc η η_mc β lam_mc γ ξ ζ =
      w₁ * ∑ u : U, unicastSE T τ p_dl L a a_mc η η_mc β γ ζ u +
      w₂ * ∑ m : M, ∑ k : K m,
        multicastSE T τ p_dl L a a_mc η η_mc lam_mc γ ξ ζ m k := by rfl

/-- Feasibility predicate for the original mixed-integer optimization problem
(Equations (4)–(5) and (12b)–(12f)). -/
structure IsFeasibleOrig [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L SE_QoS SE_mc_QoS K_max : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ) : Prop where
  /-- Equations (4)–(5): binary AP-user associations $a_{n,u}, \bar{a}_{n,m} \in \{0, 1\}$. -/
  binary : IsBinaryAssociation a a_mc
  /-- Constraint $C_1$ (12b): unicast QoS $\mathrm{SE}_u \ge \mathrm{SE}_{\mathrm{QoS}}$. -/
  c1_unicast : ∀ u : U, unicastSE T τ p_dl L a a_mc η η_mc β γ ζ u ≥ SE_QoS
  /-- Constraint $C_1$ (12b): multicast QoS
  $\mathrm{SE}_{m,k} \ge \overline{\mathrm{SE}}_{\mathrm{QoS}}$. -/
  c1_multicast : ∀ m : M, ∀ k : K m,
    multicastSE T τ p_dl L a a_mc η η_mc lam_mc γ ξ ζ m k ≥ SE_mc_QoS
  /-- Constraint $C_2$ (12c): non-negative unicast power $\eta_{n,u} \ge 0$. -/
  c2_unicast : ∀ n : N, ∀ u : U, η n u ≥ 0
  /-- Constraint $C_2$ (12c): non-negative multicast power $\bar{\eta}_{n,m} \ge 0$. -/
  c2_multicast : ∀ n : N, ∀ m : M, η_mc n m ≥ 0
  /-- Constraint $C_3$ (12d): per-AP maximum transmit power constraint. -/
  c3_power : ∀ n : N,
    apNormalizedPowerLHS L (a n) (a_mc n) (η n) (η_mc n) (γ n) (ζ n) ≤ 1
  /-- Constraint $C_4$ (12e): every unicast user is served by at least one AP. -/
  c4_unicast : ∀ u : U, ∑ n : N, a n u ≥ 1
  /-- Constraint $C_4$ (12e): every multicast group is served by at least one AP. -/
  c4_multicast : ∀ m : M, ∑ n : N, a_mc n m ≥ 1
  /-- Constraint $C_5$ (12f): each AP serves at most $K_{\max}$ users/groups in total. -/
  c5_capacity : ∀ n : N, (∑ u : U, a n u) + (∑ m : M, a_mc n m) ≤ K_max

/-- Numerator
$U_u(\boldsymbol{\theta}) =
  (\sqrt{p_{\mathrm{dl}}} L \sum_n \theta_{n,u} \sqrt{\gamma_{n,u}})^2$
of $\mathrm{SINR}_u(\boldsymbol{\theta})$ (Equation (14)). -/
noncomputable def unicastSignalNum [Fintype N] (p_dl L : ℝ) (γ : N → U → ℝ)
    (θ : N → U → ℝ) (u : U) : ℝ :=
  (Real.sqrt p_dl * L * ∑ n : N, θ n u * Real.sqrt (γ n u)) ^ 2

lemma unicastSignalNum_def [Fintype N] (p_dl L : ℝ) (γ : N → U → ℝ)
    (θ : N → U → ℝ) (u : U) :
    unicastSignalNum p_dl L γ θ u =
      (Real.sqrt p_dl * L * ∑ n : N, θ n u * Real.sqrt (γ n u)) ^ 2 := by rfl

/-- Denominator $V_u(\boldsymbol{\theta})$ of $\mathrm{SINR}_u(\boldsymbol{\theta})$
(Equation (14)). -/
def unicastInterfDenom [Fintype N] [Fintype U] [Fintype M] (p_dl L : ℝ) (β : N → U → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (u : U) : ℝ :=
  p_dl * L * ∑ u' : U, ∑ n : N, (θ n u') ^ 2 * β n u +
  p_dl * L * ∑ m : M, ∑ n : N, (θ_mc n m) ^ 2 * β n u + 1

lemma unicastInterfDenom_def [Fintype N] [Fintype U] [Fintype M] (p_dl L : ℝ) (β : N → U → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (u : U) :
    unicastInterfDenom p_dl L β θ θ_mc u =
      p_dl * L * ∑ u' : U, ∑ n : N, (θ n u') ^ 2 * β n u +
      p_dl * L * ∑ m : M, ∑ n : N, (θ_mc n m) ^ 2 * β n u + 1 := by rfl

/-- Reformulated unicast SINR
$\mathrm{SINR}_u(\boldsymbol{\theta}) = U_u(\boldsymbol{\theta}) / V_u(\boldsymbol{\theta})$
(Equation (14)). -/
noncomputable def unicastSINRTheta [Fintype N] [Fintype U] [Fintype M]
    (p_dl L : ℝ) (β : N → U → ℝ) (γ : N → U → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (u : U) : ℝ :=
  unicastSignalNum p_dl L γ θ u / unicastInterfDenom p_dl L β θ θ_mc u

lemma unicastSINRTheta_def [Fintype N] [Fintype U] [Fintype M]
    (p_dl L : ℝ) (β : N → U → ℝ) (γ : N → U → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (u : U) :
    unicastSINRTheta p_dl L β γ θ θ_mc u =
      unicastSignalNum p_dl L γ θ u / unicastInterfDenom p_dl L β θ θ_mc u := by rfl

/-- Numerator $U_{m,k}(\boldsymbol{\theta}) =
(\sqrt{p_{\mathrm{dl}}} L \sum_n \bar{\theta}_{n,m} \xi_{n,m,k}/\sqrt{\zeta_{n,m}})^2$
of $\mathrm{SINR}_{m,k}(\boldsymbol{\theta})$ (Equation (15)). -/
noncomputable def multicastSignalNum [Fintype N] (p_dl L : ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ_mc : N → M → ℝ) (m : M) (k : K m) : ℝ :=
  (Real.sqrt p_dl * L * ∑ n : N, θ_mc n m * (ξ n m k / Real.sqrt (ζ n m))) ^ 2

lemma multicastSignalNum_def [Fintype N] (p_dl L : ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ_mc : N → M → ℝ) (m : M) (k : K m) :
    multicastSignalNum p_dl L ξ ζ θ_mc m k =
      (Real.sqrt p_dl * L * ∑ n : N, θ_mc n m * (ξ n m k / Real.sqrt (ζ n m))) ^ 2 := by rfl

/-- Denominator $V_{m,k}(\boldsymbol{\theta})$ of $\mathrm{SINR}_{m,k}(\boldsymbol{\theta})$
(Equation (15)). -/
def multicastInterfDenom [Fintype N] [Fintype U] [Fintype M]
    (p_dl L : ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (m : M) (k : K m) : ℝ :=
  p_dl * L * ∑ m' : M, ∑ n : N, (θ_mc n m') ^ 2 * lam_mc n m k +
  p_dl * L * ∑ u : U, ∑ n : N, (θ n u) ^ 2 * lam_mc n m k + 1

lemma multicastInterfDenom_def [Fintype N] [Fintype U] [Fintype M]
    (p_dl L : ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (m : M) (k : K m) :
    multicastInterfDenom p_dl L lam_mc θ θ_mc m k =
      p_dl * L * ∑ m' : M, ∑ n : N, (θ_mc n m') ^ 2 * lam_mc n m k +
      p_dl * L * ∑ u : U, ∑ n : N, (θ n u) ^ 2 * lam_mc n m k + 1 := by rfl

/-- Reformulated multicast SINR
$\mathrm{SINR}_{m,k}(\boldsymbol{\theta}) =
  U_{m,k}(\boldsymbol{\theta}) / V_{m,k}(\boldsymbol{\theta})$
(Equation (15)). -/
noncomputable def multicastSINRTheta [Fintype N] [Fintype U] [Fintype M] (p_dl L : ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (m : M) (k : K m) : ℝ :=
  multicastSignalNum p_dl L ξ ζ θ_mc m k /
    multicastInterfDenom p_dl L lam_mc θ θ_mc m k

lemma multicastSINRTheta_def [Fintype N] [Fintype U] [Fintype M] (p_dl L : ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (m : M) (k : K m) :
    multicastSINRTheta p_dl L lam_mc ξ ζ θ θ_mc m k =
      multicastSignalNum p_dl L ξ ζ θ_mc m k /
        multicastInterfDenom p_dl L lam_mc θ θ_mc m k := by rfl

/-- Unicast spectral efficiency $\mathrm{SE}_u(\boldsymbol{\theta})$. -/
noncomputable def unicastSETheta [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L : ℝ) (β : N → U → ℝ) (γ : N → U → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (u : U) : ℝ :=
  spectralEfficiency T τ (unicastSINRTheta p_dl L β γ θ θ_mc u)

lemma unicastSETheta_def [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L : ℝ) (β : N → U → ℝ) (γ : N → U → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (u : U) :
    unicastSETheta T τ p_dl L β γ θ θ_mc u =
      spectralEfficiency T τ (unicastSINRTheta p_dl L β γ θ θ_mc u) := by rfl

/-- Multicast spectral efficiency $\mathrm{SE}_{m,k}(\boldsymbol{\theta})$. -/
noncomputable def multicastSETheta [Fintype N] [Fintype U] [Fintype M] (T τ p_dl L : ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (m : M) (k : K m) : ℝ :=
  spectralEfficiency T τ (multicastSINRTheta p_dl L lam_mc ξ ζ θ θ_mc m k)

lemma multicastSETheta_def [Fintype N] [Fintype U] [Fintype M] (T τ p_dl L : ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (m : M) (k : K m) :
    multicastSETheta T τ p_dl L lam_mc ξ ζ θ θ_mc m k =
      spectralEfficiency T τ (multicastSINRTheta p_dl L lam_mc ξ ζ θ θ_mc m k) := by rfl

/-- Weighted sum spectral efficiency in terms of $\boldsymbol{\theta}$ (Equation (16a)). -/
noncomputable def weightedSumSETheta [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) : ℝ :=
  w₁ * ∑ u : U, unicastSETheta T τ p_dl L β γ θ θ_mc u +
  w₂ * ∑ m : M, ∑ k : K m, multicastSETheta T τ p_dl L lam_mc ξ ζ θ θ_mc m k

lemma weightedSumSETheta_def [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) :
    weightedSumSETheta w₁ w₂ T τ p_dl L β lam_mc γ ξ ζ θ θ_mc =
      w₁ * ∑ u : U, unicastSETheta T τ p_dl L β γ θ θ_mc u +
      w₂ * ∑ m : M, ∑ k : K m,
        multicastSETheta T τ p_dl L lam_mc ξ ζ θ θ_mc m k := by rfl

/-- Feasibility predicate for the reformulated problem in $(\boldsymbol{a}, \boldsymbol{\theta})$
(Equations (13) and (16b)–(16f), `\label{eq:thataa}` and `\label{eq:optpth}`). -/
structure IsFeasibleTheta [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L SE_QoS SE_mc_QoS K_max : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (θ : N → U → ℝ) (θ_mc : N → M → ℝ) : Prop where
  /-- Equations (4)–(5): binary associations $a_{n,u}, \bar{a}_{n,m} \in \{0, 1\}$. -/
  binary : IsBinaryAssociation a a_mc
  /-- Equation (13): zero transmit power towards unassociated unicast users. -/
  zero_unicast : ∀ n : N, ∀ u : U, a n u = 0 → θ n u = 0
  /-- Equation (13): zero transmit power towards unassociated multicast groups. -/
  zero_multicast : ∀ n : N, ∀ m : M, a_mc n m = 0 → θ_mc n m = 0
  /-- Constraint $C_1$ (16b): unicast QoS. -/
  c1_unicast : ∀ u : U, unicastSETheta T τ p_dl L β γ θ θ_mc u ≥ SE_QoS
  /-- Constraint $C_1$ (16b): multicast QoS. -/
  c1_multicast : ∀ m : M, ∀ k : K m,
    multicastSETheta T τ p_dl L lam_mc ξ ζ θ θ_mc m k ≥ SE_mc_QoS
  /-- Constraint $C_2$ (16c): $\theta_{n,u} \ge 0$. -/
  c2_unicast : ∀ n : N, ∀ u : U, θ n u ≥ 0
  /-- Constraint $C_2$ (16c): $\bar{\theta}_{n,m} \ge 0$. -/
  c2_multicast : ∀ n : N, ∀ m : M, θ_mc n m ≥ 0
  /-- Constraint $C_3$ (16d): per-AP maximum transmit power constraint. -/
  c3_power : ∀ n : N,
    L * (∑ u : U, (θ n u) ^ 2) + L * (∑ m : M, (θ_mc n m) ^ 2) ≤ 1
  /-- Constraint $C_4$ (16e): every unicast user is served by at least one AP. -/
  c4_unicast : ∀ u : U, ∑ n : N, a n u ≥ 1
  /-- Constraint $C_4$ (16e): every multicast group is served by at least one AP. -/
  c4_multicast : ∀ m : M, ∑ n : N, a_mc n m ≥ 1
  /-- Constraint $C_5$ (16f): per-AP association capacity. -/
  c5_capacity : ∀ n : N, (∑ u : U, a n u) + (∑ m : M, a_mc n m) ≤ K_max

/-- Unicast binary association penalty $S_u(\mathbf{a}) = \sum_{u,n} (a_{n,u} - a_{n,u}^2)$
(Equation (17)). -/
def binaryPenaltyUnicast [Fintype N] [Fintype U] (a : N → U → ℝ) : ℝ :=
  ∑ u : U, ∑ n : N, (a n u - (a n u) ^ 2)

lemma binaryPenaltyUnicast_def [Fintype N] [Fintype U] (a : N → U → ℝ) :
    binaryPenaltyUnicast a = ∑ u : U, ∑ n : N, (a n u - (a n u) ^ 2) := by rfl

/-- Multicast binary association penalty
$\bar{S}_m(\mathbf{a}) = \sum_{m,n} (\bar{a}_{n,m} - \bar{a}_{n,m}^2)$
(Equation (18)). -/
def binaryPenaltyMulticast [Fintype N] [Fintype M] (a_mc : N → M → ℝ) : ℝ :=
  ∑ m : M, ∑ n : N, (a_mc n m - (a_mc n m) ^ 2)

lemma binaryPenaltyMulticast_def [Fintype N] [Fintype M] (a_mc : N → M → ℝ) :
    binaryPenaltyMulticast a_mc = ∑ m : M, ∑ n : N, (a_mc n m - (a_mc n m) ^ 2) := by rfl

/-- Unicast QoS quadratic penalty $C_{1,u}(\boldsymbol{\theta})$ (Equation (22)). -/
noncomputable def penaltyC1Unicast [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L SE_QoS : ℝ)
    (β : N → U → ℝ) (γ : N → U → ℝ) (θ : N → U → ℝ) (θ_mc : N → M → ℝ) : ℝ :=
  ∑ u : U, (max 0 (SE_QoS - unicastSETheta T τ p_dl L β γ θ θ_mc u)) ^ 2

lemma penaltyC1Unicast_def [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L SE_QoS : ℝ)
    (β : N → U → ℝ) (γ : N → U → ℝ) (θ : N → U → ℝ) (θ_mc : N → M → ℝ) :
    penaltyC1Unicast T τ p_dl L SE_QoS β γ θ θ_mc =
      ∑ u : U, (max 0 (SE_QoS - unicastSETheta T τ p_dl L β γ θ θ_mc u)) ^ 2 := by rfl

/-- Multicast QoS quadratic penalty $\bar{C}_{1,m}(\boldsymbol{\theta})$ (Equation (22)). -/
noncomputable def penaltyC1Multicast [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (T τ p_dl L SE_mc_QoS : ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) : ℝ :=
  ∑ m : M, ∑ k : K m,
    (max 0 (SE_mc_QoS - multicastSETheta T τ p_dl L lam_mc ξ ζ θ θ_mc m k)) ^ 2

lemma penaltyC1Multicast_def [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (T τ p_dl L SE_mc_QoS : ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) :
    penaltyC1Multicast T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ θ_mc =
      ∑ m : M, ∑ k : K m,
        (max 0 (SE_mc_QoS - multicastSETheta T τ p_dl L lam_mc ξ ζ θ θ_mc m k)) ^ 2 := by rfl

/-- Unicast binary relaxation penalty $C_{2,u}(\mathbf{z})$ (Equation (23)). -/
def penaltyC2Unicast [Fintype N] [Fintype U] (z : N → U → ℝ) : ℝ :=
  ∑ u : U, ∑ n : N, ((z n u) ^ 2 - (z n u) ^ 4)

lemma penaltyC2Unicast_def [Fintype N] [Fintype U] (z : N → U → ℝ) :
    penaltyC2Unicast z = ∑ u : U, ∑ n : N, ((z n u) ^ 2 - (z n u) ^ 4) := by rfl

/-- Multicast binary relaxation penalty $\bar{C}_{2,m}(\mathbf{z})$ (Equation (23)). -/
def penaltyC2Multicast [Fintype N] [Fintype M] (z_mc : N → M → ℝ) : ℝ :=
  ∑ m : M, ∑ n : N, ((z_mc n m) ^ 2 - (z_mc n m) ^ 4)

lemma penaltyC2Multicast_def [Fintype N] [Fintype M] (z_mc : N → M → ℝ) :
    penaltyC2Multicast z_mc = ∑ m : M, ∑ n : N, ((z_mc n m) ^ 2 - (z_mc n m) ^ 4) := by rfl

/-- Unicast association and power coupling penalty $C_{3,u}(\boldsymbol{\theta}, \mathbf{z})$
(Equation (24)). -/
def penaltyC3Unicast [Fintype N] [Fintype U] (θ z : N → U → ℝ) : ℝ :=
  ∑ u : U, ((max 0 (1 - ∑ n : N, (z n u) ^ 2)) ^ 2 +
    ∑ n : N, (max 0 ((θ n u) ^ 2 - (z n u) ^ 2)) ^ 2)

lemma penaltyC3Unicast_def [Fintype N] [Fintype U] (θ z : N → U → ℝ) :
    penaltyC3Unicast θ z =
      ∑ u : U, ((max 0 (1 - ∑ n : N, (z n u) ^ 2)) ^ 2 +
        ∑ n : N, (max 0 ((θ n u) ^ 2 - (z n u) ^ 2)) ^ 2) := by rfl

/-- Multicast association and power coupling penalty
$\bar{C}_{3,m}(\boldsymbol{\theta}, \mathbf{z})$ (Equation (25)). -/
def penaltyC3Multicast [Fintype N] [Fintype M] (θ_mc z_mc : N → M → ℝ) : ℝ :=
  ∑ m : M, ((max 0 (1 - ∑ n : N, (z_mc n m) ^ 2)) ^ 2 +
    ∑ n : N, (max 0 ((θ_mc n m) ^ 2 - (z_mc n m) ^ 2)) ^ 2)

lemma penaltyC3Multicast_def [Fintype N] [Fintype M] (θ_mc z_mc : N → M → ℝ) :
    penaltyC3Multicast θ_mc z_mc =
      ∑ m : M, ((max 0 (1 - ∑ n : N, (z_mc n m) ^ 2)) ^ 2 +
        ∑ n : N, (max 0 ((θ_mc n m) ^ 2 - (z_mc n m) ^ 2)) ^ 2) := by rfl

/-- Combined unicast penalty $C_u(\boldsymbol{\vartheta})$ (`Globecom.tex`, line 608). -/
noncomputable def combinedPenaltyUnicast [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L SE_QoS μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (γ : N → U → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (z : N → U → ℝ) : ℝ :=
  μ₁ * penaltyC1Unicast T τ p_dl L SE_QoS β γ θ θ_mc +
  μ₂ * penaltyC2Unicast z +
  μ₃ * penaltyC3Unicast θ z

lemma combinedPenaltyUnicast_def [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L SE_QoS μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (γ : N → U → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (z : N → U → ℝ) :
    combinedPenaltyUnicast T τ p_dl L SE_QoS μ₁ μ₂ μ₃ β γ θ θ_mc z =
      μ₁ * penaltyC1Unicast T τ p_dl L SE_QoS β γ θ θ_mc +
      μ₂ * penaltyC2Unicast z +
      μ₃ * penaltyC3Unicast θ z := by rfl

/-- Combined multicast penalty $\bar{C}_m(\boldsymbol{\vartheta})$ (`Globecom.tex`,
line 655). -/
noncomputable def combinedPenaltyMulticast [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (T τ p_dl L SE_mc_QoS μ₁ μ₂ μ₃ : ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (z_mc : N → M → ℝ) : ℝ :=
  μ₁ * penaltyC1Multicast T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ θ_mc +
  μ₂ * penaltyC2Multicast z_mc +
  μ₃ * penaltyC3Multicast θ_mc z_mc

lemma combinedPenaltyMulticast_def [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (T τ p_dl L SE_mc_QoS μ₁ μ₂ μ₃ : ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (z_mc : N → M → ℝ) :
    combinedPenaltyMulticast T τ p_dl L SE_mc_QoS μ₁ μ₂ μ₃ lam_mc ξ ζ θ θ_mc z_mc =
      μ₁ * penaltyC1Multicast T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ θ_mc +
      μ₂ * penaltyC2Multicast z_mc +
      μ₃ * penaltyC3Multicast θ_mc z_mc := by rfl

/-- Penalized APG objective function $g(\boldsymbol{\vartheta})$ (Equation (26)).
-/
noncomputable def apgObjective [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (z : N → U → ℝ) (z_mc : N → M → ℝ) : ℝ :=
  -weightedSumSETheta w₁ w₂ T τ p_dl L β lam_mc γ ξ ζ θ θ_mc +
  X * (μ₁ * (penaltyC1Unicast T τ p_dl L SE_QoS β γ θ θ_mc +
             penaltyC1Multicast T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ θ_mc) +
       μ₂ * (penaltyC2Unicast z + penaltyC2Multicast z_mc) +
       μ₃ * (penaltyC3Unicast θ z + penaltyC3Multicast θ_mc z_mc))

lemma apgObjective_def [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (z : N → U → ℝ) (z_mc : N → M → ℝ) :
    apgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ θ θ_mc z z_mc =
      -weightedSumSETheta w₁ w₂ T τ p_dl L β lam_mc γ ξ ζ θ θ_mc +
      X * (μ₁ * (penaltyC1Unicast T τ p_dl L SE_QoS β γ θ θ_mc +
                 penaltyC1Multicast T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ θ_mc) +
           μ₂ * (penaltyC2Unicast z + penaltyC2Multicast z_mc) +
           μ₃ * (penaltyC3Unicast θ z + penaltyC3Multicast θ_mc z_mc)) := by rfl

/-- Convex feasible set $\widehat{\mathcal{C}}$ for the APG optimization problem (Equation (27)). -/
structure InConvexFeasibleSet [Fintype U] [Fintype M] (L K_max : ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (z : N → U → ℝ) (z_mc : N → M → ℝ) : Prop where
  /-- Equation (16c): $\theta_{n,u} \ge 0$. -/
  theta_nonneg : ∀ n : N, ∀ u : U, 0 ≤ θ n u
  /-- Equation (16c): $\bar{\theta}_{n,m} \ge 0$. -/
  theta_mc_nonneg : ∀ n : N, ∀ m : M, 0 ≤ θ_mc n m
  /-- Equation (16d): per-AP power budget. -/
  theta_power : ∀ n : N,
    L * (∑ u : U, (θ n u) ^ 2) + L * (∑ m : M, (θ_mc n m) ^ 2) ≤ 1
  /-- Equation (20): $0 \le z_{n,u} \le 1$. -/
  z_bounds : ∀ n : N, ∀ u : U, 0 ≤ z n u ∧ z n u ≤ 1
  /-- Equation (20): $0 \le \bar{z}_{n,m} \le 1$. -/
  z_mc_bounds : ∀ n : N, ∀ m : M, 0 ≤ z_mc n m ∧ z_mc n m ≤ 1
  /-- Equation (21): per-AP association capacity. -/
  z_capacity : ∀ n : N,
    (∑ u : U, (z n u) ^ 2) + (∑ m : M, (z_mc n m) ^ 2) ≤ K_max

end ProblemDefs

/-! ### Canonical Euclidean Space Carrier -/

section EuclideanCarrier

variable {N U M : Type*} {K : M → Type*}

/-- Index type for the joint APG parameter vector
$\boldsymbol{\vartheta} = [\boldsymbol{\theta}^T, \mathbf{z}^T]^T$. -/
abbrev APGIndex (N U M : Type*) :=
  (N × U) ⊕ (N × M) ⊕ (N × U) ⊕ (N × M)

/-- Canonical finite-dimensional Hilbert carrier $\mathbb{R}^{2N(U+M)}$ for
$\boldsymbol{\vartheta} \in \widehat{\mathcal{C}}$. -/
abbrev APGPoint (N U M : Type*) := EuclideanSpace ℝ (APGIndex N U M)

/-- Unicast power component $\theta_{n,u}$ extracted from `x : APGPoint N U M`. -/
def thetaPart (x : APGPoint N U M) (n : N) (u : U) : ℝ :=
  x (Sum.inl (n, u))

/-- Multicast power component $\bar{\theta}_{n,m}$ extracted from `x : APGPoint N U M`. -/
def thetaMcPart (x : APGPoint N U M) (n : N) (m : M) : ℝ :=
  x (Sum.inr (Sum.inl (n, m)))

/-- Unicast association component $z_{n,u}$ extracted from `x : APGPoint N U M`. -/
def zPart (x : APGPoint N U M) (n : N) (u : U) : ℝ :=
  x (Sum.inr (Sum.inr (Sum.inl (n, u))))

/-- Multicast association component $\bar{z}_{n,m}$ extracted from `x : APGPoint N U M`. -/
def zMcPart (x : APGPoint N U M) (n : N) (m : M) : ℝ :=
  x (Sum.inr (Sum.inr (Sum.inr (n, m))))

/-- Assemble `APGPoint N U M` from its four 2D coordinate blocks
$(\boldsymbol{\theta}, \bar{\boldsymbol{\theta}}, \mathbf{z}, \bar{\mathbf{z}})$. -/
def toAPGPoint (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (z : N → U → ℝ) (z_mc : N → M → ℝ) :
    APGPoint N U M :=
  WithLp.toLp 2 fun
    | Sum.inl (n, u) => θ n u
    | Sum.inr (Sum.inl (n, m)) => θ_mc n m
    | Sum.inr (Sum.inr (Sum.inl (n, u))) => z n u
    | Sum.inr (Sum.inr (Sum.inr (n, m))) => z_mc n m

@[simp]
lemma thetaPart_toAPGPoint (θ : N → U → ℝ) (θ_mc : N → M → ℝ)
    (z : N → U → ℝ) (z_mc : N → M → ℝ) (n : N) (u : U) :
    thetaPart (toAPGPoint θ θ_mc z z_mc) n u = θ n u := by rfl

@[simp]
lemma thetaMcPart_toAPGPoint (θ : N → U → ℝ) (θ_mc : N → M → ℝ)
    (z : N → U → ℝ) (z_mc : N → M → ℝ) (n : N) (m : M) :
    thetaMcPart (toAPGPoint θ θ_mc z z_mc) n m = θ_mc n m := by rfl

@[simp]
lemma zPart_toAPGPoint (θ : N → U → ℝ) (θ_mc : N → M → ℝ)
    (z : N → U → ℝ) (z_mc : N → M → ℝ) (n : N) (u : U) :
    zPart (toAPGPoint θ θ_mc z z_mc) n u = z n u := by rfl

@[simp]
lemma zMcPart_toAPGPoint (θ : N → U → ℝ) (θ_mc : N → M → ℝ)
    (z : N → U → ℝ) (z_mc : N → M → ℝ) (n : N) (m : M) :
    zMcPart (toAPGPoint θ θ_mc z z_mc) n m = z_mc n m := by rfl

@[simp]
lemma toAPGPoint_parts (x : APGPoint N U M) :
    toAPGPoint (thetaPart x) (thetaMcPart x) (zPart x) (zMcPart x) = x := by
  ext i
  rcases i with ⟨n, u⟩ | ⟨n, m⟩ | ⟨n, u⟩ | ⟨n, m⟩ <;> rfl

lemma thetaPart_def (x : APGPoint N U M) (n : N) (u : U) :
    thetaPart x n u = x (Sum.inl (n, u)) := by rfl

lemma thetaMcPart_def (x : APGPoint N U M) (n : N) (m : M) :
    thetaMcPart x n m = x (Sum.inr (Sum.inl (n, m))) := by rfl

lemma zPart_def (x : APGPoint N U M) (n : N) (u : U) :
    zPart x n u = x (Sum.inr (Sum.inr (Sum.inl (n, u)))) := by rfl

lemma zMcPart_def (x : APGPoint N U M) (n : N) (m : M) :
    zMcPart x n m = x (Sum.inr (Sum.inr (Sum.inr (n, m)))) := by rfl

/-- Convex feasible set $\widehat{\mathcal{C}} \subseteq \mathrm{APGPoint}\ N\ U\ M$. -/
def feasibleSetC [Fintype U] [Fintype M] (L K_max : ℝ) : Set (APGPoint N U M) :=
  {x | InConvexFeasibleSet L K_max (thetaPart x) (thetaMcPart x) (zPart x) (zMcPart x)}

lemma feasibleSetC_def [Fintype U] [Fintype M] (L K_max : ℝ) :
    feasibleSetC (N := N) (U := U) (M := M) L K_max =
      {x | InConvexFeasibleSet L K_max (thetaPart x) (thetaMcPart x) (zPart x) (zMcPart x)} := by
  rfl

lemma mem_feasibleSetC_iff [Fintype U] [Fintype M] (L K_max : ℝ) (x : APGPoint N U M) :
    x ∈ feasibleSetC L K_max ↔
      InConvexFeasibleSet L K_max (thetaPart x) (thetaMcPart x) (zPart x) (zMcPart x) := by
  rw [feasibleSetC_def]
  exact Iff.rfl

/-- Penalized APG objective $g$ on `APGPoint N U M`. -/
noncomputable def apgObjEuclidean [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (x : APGPoint N U M) : ℝ :=
  apgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ
    (thetaPart x) (thetaMcPart x) (zPart x) (zMcPart x)

lemma apgObjEuclidean_def [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (x : APGPoint N U M) :
    apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ x =
      apgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ
        (thetaPart x) (thetaMcPart x) (zPart x) (zMcPart x) := by rfl

end EuclideanCarrier

end Papers.arxiv_2410_03506

end
