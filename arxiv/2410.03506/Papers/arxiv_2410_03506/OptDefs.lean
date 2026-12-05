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

public import Papers.arxiv_2410_03506.ProblemDefs

/-!
# Gradient, Projection, and APG Algorithm Definitions

This module defines the Subsection III-A optimization primitives for `arXiv:2410.03506v1`,
including exact and paper partial derivatives (28)–(38) (plus the unnumbered display at
lines 683–689), closed-form projection operators (39)–(42), APG update equations (43)–(50),
and the coupled Algorithm 1 state and trajectory on `APGPoint`.

## Source correspondence

- `Globecom.tex`, lines 598–809 (`arXiv:2410.03506v1`): Equations (28)–(50) and Algorithm 1.
-/

public section

namespace Papers.arxiv_2410_03506

open scoped BigOperators

/-! ### Subsection III-A.1: Closed-Form Partial Derivatives of $g(\boldsymbol{\vartheta})$ -/

section PartialDefs

variable {N U M : Type*} {K : M → Type*}

/-- Coordinate update of a two-dimensional real array at entry `(n, u)` with value `t`. -/
def update2D {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : α → β → ℝ) (n : α) (u : β) (t : ℝ) : α → β → ℝ :=
  Function.update A n (Function.update (A n) u t)

lemma update2D_def {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : α → β → ℝ) (n : α) (u : β) (t : ℝ) :
    update2D A n u t = Function.update A n (Function.update (A n) u t) := by rfl

@[simp] lemma update2D_self {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : α → β → ℝ) (n : α) (u : β) : update2D A n u (A n u) = A := by simp [update2D]

@[simp] lemma update2D_same {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : α → β → ℝ) (n : α) (u : β) (t : ℝ) : update2D A n u t n u = t := by simp [update2D]

lemma update2D_apply {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : α → β → ℝ) (n : α) (u : β) (t : ℝ) (n' : α) (u' : β) :
    update2D A n u t n' u' = if n' = n ∧ u' = u then t else A n' u' := by
  rw [update2D_def]; by_cases hn : n' = n
  · subst hn; by_cases hu : u' = u <;> simp [hu]
  · simp [hn]

lemma update2D_of_ne_left {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : α → β → ℝ) {n n' : α} (u u' : β) (t : ℝ) (hn : n' ≠ n) :
    update2D A n u t n' u' = A n' u' := by simp [update2D_apply, hn]

lemma update2D_of_ne_right {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : α → β → ℝ) (n n' : α) {u u' : β} (t : ℝ) (hu : u' ≠ u) :
    update2D A n u t n' u' = A n' u' := by simp [update2D_apply, hu]

/-- Closed-form partial derivative $\frac{\partial U_i(\boldsymbol{\theta})}{\partial \theta_{n,u}}$
(Equation (31), lines 620–625). -/
noncomputable def partialUnicastSignalNum [Fintype N] [DecidableEq U] (p_dl L : ℝ)
    (γ : N → U → ℝ) (θ : N → U → ℝ) (n : N) (u i : U) : ℝ :=
  if i = u then
    2 * (Real.sqrt p_dl * L * ∑ n' : N, θ n' u * Real.sqrt (γ n' u)) *
      (Real.sqrt p_dl * L * Real.sqrt (γ n u))
  else 0

lemma partialUnicastSignalNum_def [Fintype N] [DecidableEq U] (p_dl L : ℝ)
    (γ : N → U → ℝ) (θ : N → U → ℝ) (n : N) (u i : U) :
    partialUnicastSignalNum p_dl L γ θ n u i =
      if i = u then
        2 * (Real.sqrt p_dl * L * ∑ n' : N, θ n' u * Real.sqrt (γ n' u)) *
          (Real.sqrt p_dl * L * Real.sqrt (γ n u))
      else 0 := by rfl

/-- Closed-form partial derivative
$\frac{\partial V_i(\boldsymbol{\theta})}{\partial \theta_{n,u}} =
2 p_{\mathrm{dl}} L \theta_{n,u} \beta_{n,i}$ (Equation (31), lines 626–630). -/
def partialUnicastInterfDenom (p_dl L : ℝ) (β : N → U → ℝ)
    (θ : N → U → ℝ) (n : N) (u i : U) : ℝ :=
  2 * p_dl * L * θ n u * β n i

lemma partialUnicastInterfDenom_def (p_dl L : ℝ) (β : N → U → ℝ)
    (θ : N → U → ℝ) (n : N) (u i : U) :
    partialUnicastInterfDenom p_dl L β θ n u i = 2 * p_dl * L * θ n u * β n i := by rfl

/-- Closed-form partial derivative
$\frac{\partial \mathrm{SE}_i(\boldsymbol{\theta})}{\partial \theta_{n,u}}$ (Equation (30)). -/
noncomputable def partialUnicastSE [Fintype N] [Fintype U] [Fintype M] [DecidableEq U]
    (T τ p_dl L : ℝ) (β : N → U → ℝ) (γ : N → U → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (n : N) (u i : U) : ℝ :=
  let U_i := unicastSignalNum p_dl L γ θ i
  let V_i := unicastInterfDenom p_dl L β θ θ_mc i
  let dU_i := partialUnicastSignalNum p_dl L γ θ n u i
  let dV_i := partialUnicastInterfDenom p_dl L β θ n u i
  (T - τ) / (T * Real.log 2) * ((dU_i + dV_i) / (U_i + V_i) - dV_i / V_i)

lemma partialUnicastSE_def [Fintype N] [Fintype U] [Fintype M] [DecidableEq U]
    (T τ p_dl L : ℝ) (β : N → U → ℝ) (γ : N → U → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (n : N) (u i : U) :
    partialUnicastSE T τ p_dl L β γ θ θ_mc n u i =
      (T - τ) / (T * Real.log 2) *
        ((partialUnicastSignalNum p_dl L γ θ n u i + partialUnicastInterfDenom p_dl L β θ n u i) /
          (unicastSignalNum p_dl L γ θ i + unicastInterfDenom p_dl L β θ θ_mc i) -
         partialUnicastInterfDenom p_dl L β θ n u i /
           unicastInterfDenom p_dl L β θ θ_mc i) := by rfl

/-- Closed-form partial derivative
$\frac{\partial C_u(\boldsymbol{\vartheta})}{\partial \theta_{n,u}}$ (Equation (32)). -/
noncomputable def partialCombinedPenaltyUnicastTheta [Fintype N] [Fintype U] [Fintype M]
    [DecidableEq U] (T τ p_dl L SE_QoS μ₁ μ₃ : ℝ) (β : N → U → ℝ) (γ : N → U → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (z : N → U → ℝ) (n : N) (u : U) : ℝ :=
  -μ₁ * (∑ i : U, 2 * max 0 (SE_QoS - unicastSETheta T τ p_dl L β γ θ θ_mc i) *
      partialUnicastSE T τ p_dl L β γ θ θ_mc n u i) +
  4 * μ₃ * max 0 ((θ n u) ^ 2 - (z n u) ^ 2) * θ n u

lemma partialCombinedPenaltyUnicastTheta_def [Fintype N] [Fintype U] [Fintype M]
    [DecidableEq U] (T τ p_dl L SE_QoS μ₁ μ₃ : ℝ) (β : N → U → ℝ) (γ : N → U → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (z : N → U → ℝ) (n : N) (u : U) :
    partialCombinedPenaltyUnicastTheta T τ p_dl L SE_QoS μ₁ μ₃ β γ θ θ_mc z n u =
      -μ₁ * (∑ i : U, 2 * max 0 (SE_QoS - unicastSETheta T τ p_dl L β γ θ θ_mc i) *
          partialUnicastSE T τ p_dl L β γ θ θ_mc n u i) +
      4 * μ₃ * max 0 ((θ n u) ^ 2 - (z n u) ^ 2) * θ n u := by rfl

/-- Closed-form partial derivative
$\frac{\partial C_u(\boldsymbol{\vartheta})}{\partial z_{n,u}}$ with the `max` operator restored
(Equation (33), lines 643–645). -/
def partialCombinedPenaltyUnicastZ [Fintype N] (μ₂ μ₃ : ℝ)
    (θ z : N → U → ℝ) (n : N) (u : U) : ℝ :=
  μ₂ * (2 * z n u - 4 * (z n u) ^ 3) -
  4 * μ₃ * max 0 ((θ n u) ^ 2 - (z n u) ^ 2) * z n u -
  4 * μ₃ * max 0 (1 - ∑ n' : N, (z n' u) ^ 2) * z n u

lemma partialCombinedPenaltyUnicastZ_def [Fintype N] (μ₂ μ₃ : ℝ)
    (θ z : N → U → ℝ) (n : N) (u : U) :
    partialCombinedPenaltyUnicastZ μ₂ μ₃ θ z n u =
      μ₂ * (2 * z n u - 4 * (z n u) ^ 3) -
      4 * μ₃ * max 0 ((θ n u) ^ 2 - (z n u) ^ 2) * z n u -
      4 * μ₃ * max 0 (1 - ∑ n' : N, (z n' u) ^ 2) * z n u := by rfl

/-- Closed-form partial derivative
$\frac{\partial U_{i,k}(\boldsymbol{\theta})}{\partial \bar{\theta}_{n,m}}$ (Equation (37)). -/
noncomputable def partialMulticastSignalNum [Fintype N] [DecidableEq M] (p_dl L : ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ_mc : N → M → ℝ) (n : N) (m i : M) (k : K i) : ℝ :=
  if i = m then
    2 * L ^ 2 * p_dl *
      (∑ n' : N, θ_mc n' i * (ξ n' i k / Real.sqrt (ζ n' i))) *
      (ξ n i k / Real.sqrt (ζ n i))
  else 0

lemma partialMulticastSignalNum_def [Fintype N] [DecidableEq M] (p_dl L : ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ_mc : N → M → ℝ) (n : N) (m i : M) (k : K i) :
    partialMulticastSignalNum p_dl L ξ ζ θ_mc n m i k =
      if i = m then
        2 * L ^ 2 * p_dl *
          (∑ n' : N, θ_mc n' i * (ξ n' i k / Real.sqrt (ζ n' i))) *
          (ξ n i k / Real.sqrt (ζ n i))
      else 0 := by rfl

/-- Closed-form partial derivative
$\frac{\partial V_{i,k}(\boldsymbol{\theta})}{\partial \bar{\theta}_{n,m}} =
2 p_{\mathrm{dl}} L \bar{\theta}_{n,m} \lambda_{n,i,k}$ (Equation (37)). -/
def partialMulticastInterfDenom (p_dl L : ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (θ_mc : N → M → ℝ) (n : N) (m i : M) (k : K i) : ℝ :=
  2 * p_dl * L * θ_mc n m * lam_mc n i k

lemma partialMulticastInterfDenom_def (p_dl L : ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (θ_mc : N → M → ℝ) (n : N) (m i : M) (k : K i) :
    partialMulticastInterfDenom p_dl L lam_mc θ_mc n m i k =
      2 * p_dl * L * θ_mc n m * lam_mc n i k := by rfl

/-- Closed-form partial derivative
$\frac{\partial \mathrm{SE}_{i,k}(\boldsymbol{\theta})}{\partial \bar{\theta}_{n,m}}$
(Equation (36)). -/
noncomputable def partialMulticastSE [Fintype N] [Fintype U] [Fintype M] [DecidableEq M]
    (T τ p_dl L : ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (n : N) (m i : M) (k : K i) : ℝ :=
  let U_ik := multicastSignalNum p_dl L ξ ζ θ_mc i k
  let V_ik := multicastInterfDenom p_dl L lam_mc θ θ_mc i k
  let dU_ik := partialMulticastSignalNum p_dl L ξ ζ θ_mc n m i k
  let dV_ik := partialMulticastInterfDenom p_dl L lam_mc θ_mc n m i k
  (T - τ) / (T * Real.log 2) * ((dU_ik + dV_ik) / (U_ik + V_ik) - dV_ik / V_ik)

lemma partialMulticastSE_def [Fintype N] [Fintype U] [Fintype M] [DecidableEq M]
    (T τ p_dl L : ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (n : N) (m i : M) (k : K i) :
    partialMulticastSE T τ p_dl L lam_mc ξ ζ θ θ_mc n m i k =
      (T - τ) / (T * Real.log 2) *
        ((partialMulticastSignalNum p_dl L ξ ζ θ_mc n m i k +
            partialMulticastInterfDenom p_dl L lam_mc θ_mc n m i k) /
          (multicastSignalNum p_dl L ξ ζ θ_mc i k +
            multicastInterfDenom p_dl L lam_mc θ θ_mc i k) -
         partialMulticastInterfDenom p_dl L lam_mc θ_mc n m i k /
           multicastInterfDenom p_dl L lam_mc θ θ_mc i k) := by rfl

/-- Closed-form partial derivative
$\frac{\partial \bar{C}_m(\boldsymbol{\vartheta})}{\partial \bar{\theta}_{n,m}}$
(unnumbered display at `Globecom.tex`, lines 683–689, immediately preceding Equation (38),
with printed $m \in \mathcal{M}$, $k \in \mathcal{K}_m$, $\mathrm{SE}_i(\boldsymbol{\theta})$
corrected to $i \in \mathcal{M}$, $k \in \mathcal{K}_i$, $\mathrm{SE}_{i,k}(\boldsymbol{\theta})$).
-/
noncomputable def partialCombinedPenaltyMulticastTheta [Fintype N] [Fintype U] [Fintype M]
    [∀ m, Fintype (K m)] [DecidableEq M]
    (T τ p_dl L SE_mc_QoS μ₁ μ₃ : ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (z_mc : N → M → ℝ) (n : N) (m : M) : ℝ :=
  -μ₁ * (∑ i : M, ∑ k : K i,
      2 * max 0 (SE_mc_QoS - multicastSETheta T τ p_dl L lam_mc ξ ζ θ θ_mc i k) *
        partialMulticastSE T τ p_dl L lam_mc ξ ζ θ θ_mc n m i k) +
  4 * μ₃ * max 0 ((θ_mc n m) ^ 2 - (z_mc n m) ^ 2) * θ_mc n m

lemma partialCombinedPenaltyMulticastTheta_def [Fintype N] [Fintype U] [Fintype M]
    [∀ m, Fintype (K m)] [DecidableEq M]
    (T τ p_dl L SE_mc_QoS μ₁ μ₃ : ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (z_mc : N → M → ℝ) (n : N) (m : M) :
    partialCombinedPenaltyMulticastTheta T τ p_dl L SE_mc_QoS μ₁ μ₃ lam_mc ξ ζ θ θ_mc z_mc n m =
      -μ₁ * (∑ i : M, ∑ k : K i,
          2 * max 0 (SE_mc_QoS - multicastSETheta T τ p_dl L lam_mc ξ ζ θ θ_mc i k) *
            partialMulticastSE T τ p_dl L lam_mc ξ ζ θ θ_mc n m i k) +
      4 * μ₃ * max 0 ((θ_mc n m) ^ 2 - (z_mc n m) ^ 2) * θ_mc n m := by rfl

/-- Closed-form partial derivative
$\frac{\partial \bar{C}_m(\boldsymbol{\vartheta})}{\partial \bar{z}_{n,m}}$ with the `max`
operator restored (Equation (38), `Globecom.tex`, lines 691–695). -/
def partialCombinedPenaltyMulticastZ [Fintype N] (μ₂ μ₃ : ℝ)
    (θ_mc z_mc : N → M → ℝ) (n : N) (m : M) : ℝ :=
  μ₂ * (2 * z_mc n m - 4 * (z_mc n m) ^ 3) -
  4 * μ₃ * max 0 ((θ_mc n m) ^ 2 - (z_mc n m) ^ 2) * z_mc n m -
  4 * μ₃ * max 0 (1 - ∑ n' : N, (z_mc n' m) ^ 2) * z_mc n m

lemma partialCombinedPenaltyMulticastZ_def [Fintype N] (μ₂ μ₃ : ℝ)
    (θ_mc z_mc : N → M → ℝ) (n : N) (m : M) :
    partialCombinedPenaltyMulticastZ μ₂ μ₃ θ_mc z_mc n m =
      μ₂ * (2 * z_mc n m - 4 * (z_mc n m) ^ 3) -
      4 * μ₃ * max 0 ((θ_mc n m) ^ 2 - (z_mc n m) ^ 2) * z_mc n m -
      4 * μ₃ * max 0 (1 - ∑ n' : N, (z_mc n' m) ^ 2) * z_mc n m := by rfl

/-- Cross-interference partial derivative
$\frac{\partial \mathrm{SE}_{i,k}(\boldsymbol{\theta})}{\partial \theta_{n,u}}$. -/
noncomputable def partialMulticastSEByTheta [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L : ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (n : N) (u : U) (i : M) (k : K i) : ℝ :=
  let U_ik := multicastSignalNum p_dl L ξ ζ θ_mc i k
  let V_ik := multicastInterfDenom p_dl L lam_mc θ θ_mc i k
  let dV_ik := 2 * p_dl * L * θ n u * lam_mc n i k
  (T - τ) / (T * Real.log 2) * (dV_ik / (U_ik + V_ik) - dV_ik / V_ik)

lemma partialMulticastSEByTheta_def [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L : ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (n : N) (u : U) (i : M) (k : K i) :
    partialMulticastSEByTheta T τ p_dl L lam_mc ξ ζ θ θ_mc n u i k =
      (T - τ) / (T * Real.log 2) *
        ((2 * p_dl * L * θ n u * lam_mc n i k) /
          (multicastSignalNum p_dl L ξ ζ θ_mc i k +
            multicastInterfDenom p_dl L lam_mc θ θ_mc i k) -
         (2 * p_dl * L * θ n u * lam_mc n i k) /
           multicastInterfDenom p_dl L lam_mc θ θ_mc i k) := by rfl

/-- Cross-interference partial derivative
$\frac{\partial \mathrm{SE}_i(\boldsymbol{\theta})}{\partial \bar{\theta}_{n,m}}$. -/
noncomputable def partialUnicastSEByThetaMc [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L : ℝ)
    (β : N → U → ℝ) (γ : N → U → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (n : N) (m : M) (i : U) : ℝ :=
  let U_i := unicastSignalNum p_dl L γ θ i
  let V_i := unicastInterfDenom p_dl L β θ θ_mc i
  let dV_i := 2 * p_dl * L * θ_mc n m * β n i
  (T - τ) / (T * Real.log 2) * (dV_i / (U_i + V_i) - dV_i / V_i)

lemma partialUnicastSEByThetaMc_def [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L : ℝ)
    (β : N → U → ℝ) (γ : N → U → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (n : N) (m : M) (i : U) :
    partialUnicastSEByThetaMc T τ p_dl L β γ θ θ_mc n m i =
      (T - τ) / (T * Real.log 2) *
        ((2 * p_dl * L * θ_mc n m * β n i) /
          (unicastSignalNum p_dl L γ θ i + unicastInterfDenom p_dl L β θ θ_mc i) -
         (2 * p_dl * L * θ_mc n m * β n i) /
           unicastInterfDenom p_dl L β θ θ_mc i) := by rfl

/-- Expression printed in Equation (28) (`Globecom.tex`, line 602) for
$\frac{\partial g(\boldsymbol{\vartheta})}{\partial \theta_{n,u}}$, omitting multicast
cross-interference derivatives. -/
noncomputable def partialApgObjectiveThetaPaper [Fintype N] [Fintype U] [Fintype M]
    [DecidableEq U]
    (w₁ T τ p_dl L SE_QoS X μ₁ μ₃ : ℝ) (β γ θ : N → U → ℝ) (θ_mc : N → M → ℝ)
    (z : N → U → ℝ) (n : N) (u : U) : ℝ :=
  -w₁ * (∑ i : U, partialUnicastSE T τ p_dl L β γ θ θ_mc n u i) +
  X * partialCombinedPenaltyUnicastTheta T τ p_dl L SE_QoS μ₁ μ₃ β γ θ θ_mc z n u

lemma partialApgObjectiveThetaPaper_def [Fintype N] [Fintype U] [Fintype M]
    [DecidableEq U]
    (w₁ T τ p_dl L SE_QoS X μ₁ μ₃ : ℝ) (β γ θ : N → U → ℝ) (θ_mc : N → M → ℝ)
    (z : N → U → ℝ) (n : N) (u : U) :
    partialApgObjectiveThetaPaper w₁ T τ p_dl L SE_QoS X μ₁ μ₃ β γ θ θ_mc z n u =
      -w₁ * (∑ i : U, partialUnicastSE T τ p_dl L β γ θ θ_mc n u i) +
      X * partialCombinedPenaltyUnicastTheta
        T τ p_dl L SE_QoS μ₁ μ₃ β γ θ θ_mc z n u := by rfl

/-- Complete partial derivative $\frac{\partial g(\boldsymbol{\vartheta})}{\partial \theta_{n,u}}$
of `apgObjective`. -/
noncomputable def partialApgObjectiveTheta [Fintype N] [Fintype U] [Fintype M]
    [∀ m, Fintype (K m)] [DecidableEq U]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₃ : ℝ) (β γ : N → U → ℝ)
    (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (z : N → U → ℝ) (n : N) (u : U) : ℝ :=
  partialApgObjectiveThetaPaper w₁ T τ p_dl L SE_QoS X μ₁ μ₃ β γ θ θ_mc z n u -
  w₂ * (∑ i : M, ∑ k : K i, partialMulticastSEByTheta T τ p_dl L lam_mc ξ ζ θ θ_mc n u i k) -
  X * μ₁ * (∑ i : M, ∑ k : K i,
    2 * max 0 (SE_mc_QoS - multicastSETheta T τ p_dl L lam_mc ξ ζ θ θ_mc i k) *
      partialMulticastSEByTheta T τ p_dl L lam_mc ξ ζ θ θ_mc n u i k)

lemma partialApgObjectiveTheta_def [Fintype N] [Fintype U] [Fintype M]
    [∀ m, Fintype (K m)] [DecidableEq U]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₃ : ℝ) (β γ : N → U → ℝ)
    (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (z : N → U → ℝ) (n : N) (u : U) :
    partialApgObjectiveTheta w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₃ β γ lam_mc ξ ζ
        θ θ_mc z n u =
      partialApgObjectiveThetaPaper w₁ T τ p_dl L SE_QoS X μ₁ μ₃ β γ θ θ_mc z n u -
      w₂ * (∑ i : M, ∑ k : K i, partialMulticastSEByTheta T τ p_dl L lam_mc ξ ζ θ θ_mc n u i k) -
      X * μ₁ * (∑ i : M, ∑ k : K i,
        2 * max 0 (SE_mc_QoS - multicastSETheta T τ p_dl L lam_mc ξ ζ θ θ_mc i k) *
          partialMulticastSEByTheta T τ p_dl L lam_mc ξ ζ θ θ_mc n u i k) := by rfl

/-- Expression printed in Equation (34) (`Globecom.tex`, line 649) for
$\frac{\partial g(\boldsymbol{\vartheta})}{\partial \bar{\theta}_{n,m}}$ (omitting unicast
cross-interference derivatives, with printed inner sum $\sum_{k \in \mathcal{K}_m}$ corrected
to $\sum_{k \in \mathcal{K}_i}$ matching `apgObjective`). -/
noncomputable def partialApgObjectiveThetaMcPaper [Fintype N] [Fintype U] [Fintype M]
    [∀ m, Fintype (K m)] [DecidableEq M]
    (w₂ T τ p_dl L SE_mc_QoS X μ₁ μ₃ : ℝ) (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ζ : N → M → ℝ) (θ : N → U → ℝ) (θ_mc z_mc : N → M → ℝ) (n : N) (m : M) : ℝ :=
  -w₂ * (∑ i : M, ∑ k : K i, partialMulticastSE T τ p_dl L lam_mc ξ ζ θ θ_mc n m i k) +
  X * partialCombinedPenaltyMulticastTheta T τ p_dl L SE_mc_QoS μ₁ μ₃ lam_mc ξ ζ θ θ_mc z_mc n m

lemma partialApgObjectiveThetaMcPaper_def [Fintype N] [Fintype U] [Fintype M]
    [∀ m, Fintype (K m)] [DecidableEq M]
    (w₂ T τ p_dl L SE_mc_QoS X μ₁ μ₃ : ℝ) (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ζ : N → M → ℝ) (θ : N → U → ℝ) (θ_mc z_mc : N → M → ℝ) (n : N) (m : M) :
    partialApgObjectiveThetaMcPaper w₂ T τ p_dl L SE_mc_QoS X μ₁ μ₃ lam_mc ξ ζ θ θ_mc z_mc n m =
      -w₂ * (∑ i : M, ∑ k : K i, partialMulticastSE T τ p_dl L lam_mc ξ ζ θ θ_mc n m i k) +
      X * partialCombinedPenaltyMulticastTheta T τ p_dl L SE_mc_QoS μ₁ μ₃
        lam_mc ξ ζ θ θ_mc z_mc n m := by rfl

/-- Complete partial derivative
$\frac{\partial g(\boldsymbol{\vartheta})}{\partial \bar{\theta}_{n,m}}$ of `apgObjective`. -/
noncomputable def partialApgObjectiveThetaMc [Fintype N] [Fintype U] [Fintype M]
    [∀ m, Fintype (K m)] [DecidableEq M]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₃ : ℝ) (β γ : N → U → ℝ)
    (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc z_mc : N → M → ℝ) (n : N) (m : M) : ℝ :=
  partialApgObjectiveThetaMcPaper w₂ T τ p_dl L SE_mc_QoS X μ₁ μ₃ lam_mc ξ ζ θ θ_mc z_mc n m -
  w₁ * (∑ i : U, partialUnicastSEByThetaMc T τ p_dl L β γ θ θ_mc n m i) -
  X * μ₁ * (∑ i : U,
    2 * max 0 (SE_QoS - unicastSETheta T τ p_dl L β γ θ θ_mc i) *
      partialUnicastSEByThetaMc T τ p_dl L β γ θ θ_mc n m i)

lemma partialApgObjectiveThetaMc_def [Fintype N] [Fintype U] [Fintype M]
    [∀ m, Fintype (K m)] [DecidableEq M]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₃ : ℝ) (β γ : N → U → ℝ)
    (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc z_mc : N → M → ℝ) (n : N) (m : M) :
    partialApgObjectiveThetaMc w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₃ β γ lam_mc ξ ζ
        θ θ_mc z_mc n m =
      partialApgObjectiveThetaMcPaper w₂ T τ p_dl L SE_mc_QoS X μ₁ μ₃ lam_mc ξ ζ θ θ_mc z_mc n m -
      w₁ * (∑ i : U, partialUnicastSEByThetaMc T τ p_dl L β γ θ θ_mc n m i) -
      X * μ₁ * (∑ i : U,
        2 * max 0 (SE_QoS - unicastSETheta T τ p_dl L β γ θ θ_mc i) *
          partialUnicastSEByThetaMc T τ p_dl L β γ θ θ_mc n m i) := by rfl

end PartialDefs

/-! ### Subsection III-A.2: Closed-Form Projection, APG Operators, and Trajectory -/

section APGPrimitives

variable {N U M : Type*} {K : M → Type*}

/-- Componentwise non-negative part $[\Psi]_0^+ = (\max(0, \psi_j))_j$ (`Globecom.tex`,
line 716). -/
def posPartVec {ι : Type*} (r : ι → ℝ) : ι → ℝ :=
  fun i ↦ max 0 (r i)

@[simp] lemma posPartVec_apply {ι : Type*} (r : ι → ℝ) (i : ι) :
    posPartVec r i = max 0 (r i) := by rfl

/-- Componentwise upper-clipping operator $[\Psi]_{1-} = (\min(1, \psi_j))_j$ (`Globecom.tex`,
line 725). -/
def capOneVec {ι : Type*} (r : ι → ℝ) : ι → ℝ :=
  fun i ↦ min 1 (r i)

@[simp] lemma capOneVec_apply {ι : Type*} (r : ι → ℝ) (i : ι) :
    capOneVec r i = min 1 (r i) := by rfl

/-- Euclidean norm $\|\Psi\| = \sqrt{\sum_i \psi_i^2}$ on $\mathbb{R}^\iota$. -/
noncomputable def vecNorm {ι : Type*} [Fintype ι] (r : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i : ι, (r i) ^ 2)

lemma vecNorm_def {ι : Type*} [Fintype ι] (r : ι → ℝ) :
    vecNorm r = Real.sqrt (∑ i : ι, (r i) ^ 2) := by rfl

/-- Squared Euclidean norm $\|\Psi\|^2 = \sum_i \psi_i^2$ on $\mathbb{R}^\iota$. -/
def vecNormSq {ι : Type*} [Fintype ι] (r : ι → ℝ) : ℝ :=
  ∑ i : ι, (r i) ^ 2

lemma vecNormSq_def {ι : Type*} [Fintype ι] (r : ι → ℝ) :
    vecNormSq r = ∑ i : ι, (r i) ^ 2 := by rfl

/-- Closed-form Euclidean projection
$\boldsymbol{\theta}_n =
  \frac{1/\sqrt{L}}{\max(1/\sqrt{L}, \|[\mathbf{r}_{1,n}]_0^+\|)} [\mathbf{r}_{1,n}]_0^+$
onto $\{\boldsymbol{\theta}_n \ge 0 \mid L \|\boldsymbol{\theta}_n\|^2 \le 1\}$ (Equation (41)). -/
noncomputable def projThetaAP {ι : Type*} [Fintype ι] (L : ℝ) (r : ι → ℝ) : ι → ℝ :=
  let r_pos := posPartVec r
  let scale := (1 / Real.sqrt L) / max (1 / Real.sqrt L) (vecNorm r_pos)
  fun i ↦ scale * r_pos i

@[simp] lemma projThetaAP_apply {ι : Type*} [Fintype ι] (L : ℝ) (r : ι → ℝ) (i : ι) :
    projThetaAP L r i =
      ((1 / Real.sqrt L) / max (1 / Real.sqrt L) (vecNorm (posPartVec r))) *
        posPartVec r i := by rfl

/-- Closed-form projection operator for $\mathbf{z}_n$ (Equation (42), `Globecom.tex`,
line 722). -/
noncomputable def projZAP {ι : Type*} [Fintype ι] (K_max : ℝ) (r : ι → ℝ) : ι → ℝ :=
  let r_pos := posPartVec r
  let scale := Real.sqrt K_max / max (Real.sqrt K_max) (vecNorm r_pos)
  capOneVec (fun i ↦ scale * r_pos i)

@[simp] lemma projZAP_apply {ι : Type*} [Fintype ι] (K_max : ℝ) (r : ι → ℝ) (i : ι) :
    projZAP K_max r i =
      min 1 ((Real.sqrt K_max / max (Real.sqrt K_max) (vecNorm (posPartVec r))) *
        posPartVec r i) := by rfl

/-- APG extrapolation update (Equation (43)). -/
noncomputable def apgExtrapolate {ι : Type*} (q_prev q_curr : ℝ)
    (ϑ_prev ϑ_curr ϑ_tilde : ι → ℝ) : ι → ℝ :=
  fun i ↦ ϑ_curr i + (q_prev / q_curr) * (ϑ_tilde i - ϑ_curr i) +
    ((q_prev - 1) / q_curr) * (ϑ_curr i - ϑ_prev i)

@[simp] lemma apgExtrapolate_apply {ι : Type*} (q_prev q_curr : ℝ)
    (ϑ_prev ϑ_curr ϑ_tilde : ι → ℝ) (i : ι) :
    apgExtrapolate q_prev q_curr ϑ_prev ϑ_curr ϑ_tilde i =
      ϑ_curr i + (q_prev / q_curr) * (ϑ_tilde i - ϑ_curr i) +
      ((q_prev - 1) / q_curr) * (ϑ_curr i - ϑ_prev i) := by rfl

/-- Nesterov momentum recurrence step $q^{(o+1)} = \frac{1 + \sqrt{4(q^{(o)})^2 + 1}}{2}$
(Equation (44)). -/
noncomputable def nesterovMomentumNext (q : ℝ) : ℝ :=
  (1 + Real.sqrt (4 * q ^ 2 + 1)) / 2

lemma nesterovMomentumNext_def (q : ℝ) :
    nesterovMomentumNext q = (1 + Real.sqrt (4 * q ^ 2 + 1)) / 2 := by rfl

/-- Nesterov momentum sequence $q^{(o)}$ initialized at $q^{(0)} = 0, q^{(1)} = 1$ (Algorithm 1,
line 793, and Equation (44)). -/
noncomputable def nesterovMomentumSeq : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | o + 2 => nesterovMomentumNext (nesterovMomentumSeq (o + 1))

@[simp] lemma nesterovMomentumSeq_zero : nesterovMomentumSeq 0 = 0 := by rfl
@[simp] lemma nesterovMomentumSeq_one : nesterovMomentumSeq 1 = 1 := by rfl
lemma nesterovMomentumSeq_succ_succ (o : ℕ) :
    nesterovMomentumSeq (o + 2) = nesterovMomentumNext (nesterovMomentumSeq (o + 1)) := by rfl

/-- Non-monotone relaxation average closed-form expression (Equation (46), line 752). -/
noncomputable def apgRelaxAvgClosed (ζ : ℝ) (g_seq : ℕ → ℝ) (κ : ℕ) : ℝ :=
  (∑ o ∈ Finset.range κ, ζ ^ (κ - 1 - o) * g_seq (o + 1)) /
    (∑ o ∈ Finset.range κ, ζ ^ (κ - 1 - o))

lemma apgRelaxAvgClosed_def (ζ : ℝ) (g_seq : ℕ → ℝ) (κ : ℕ) :
    apgRelaxAvgClosed ζ g_seq κ =
      (∑ o ∈ Finset.range κ, ζ ^ (κ - 1 - o) * g_seq (o + 1)) /
        (∑ o ∈ Finset.range κ, ζ ^ (κ - 1 - o)) := by rfl

/-- Iterative update $b^{(o+1)} = \zeta b^{(o)} + 1$ (Equation (48)). -/
def apgRelaxWeightNext (ζ b : ℝ) : ℝ := ζ * b + 1

lemma apgRelaxWeightNext_def (ζ b : ℝ) : apgRelaxWeightNext ζ b = ζ * b + 1 := by rfl

/-- Relaxation weight sequence $b^{(o)}$ with $b^{(1)} = 1$ (Equation (48)). -/
def apgRelaxWeightSeq (ζ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | o + 2 => apgRelaxWeightNext ζ (apgRelaxWeightSeq ζ (o + 1))

@[simp] lemma apgRelaxWeightSeq_zero (ζ : ℝ) : apgRelaxWeightSeq ζ 0 = 0 := by rfl
@[simp] lemma apgRelaxWeightSeq_one (ζ : ℝ) : apgRelaxWeightSeq ζ 1 = 1 := by rfl
lemma apgRelaxWeightSeq_succ_succ (ζ : ℝ) (o : ℕ) :
    apgRelaxWeightSeq ζ (o + 2) = apgRelaxWeightNext ζ (apgRelaxWeightSeq ζ (o + 1)) := by rfl

/-- Iterative update as printed in Equation (47), using
$g(\boldsymbol{\vartheta}^{(o)})$. -/
noncomputable def apgRelaxAvgPaperNext (ζ b_curr b_next c_curr g_curr : ℝ) : ℝ :=
  (ζ * b_curr * c_curr + g_curr) / b_next

lemma apgRelaxAvgPaperNext_def (ζ b_curr b_next c_curr g_curr : ℝ) :
    apgRelaxAvgPaperNext ζ b_curr b_next c_curr g_curr =
      (ζ * b_curr * c_curr + g_curr) / b_next := by rfl

/-- Exact iterative update matching Equation (46), using $g(\boldsymbol{\vartheta}^{(o+1)})$. -/
noncomputable def apgRelaxAvgExactNext (ζ b_curr b_next c_curr g_next : ℝ) : ℝ :=
  (ζ * b_curr * c_curr + g_next) / b_next

lemma apgRelaxAvgExactNext_def (ζ b_curr b_next c_curr g_next : ℝ) :
    apgRelaxAvgExactNext ζ b_curr b_next c_curr g_next =
      (ζ * b_curr * c_curr + g_next) / b_next := by rfl

/-- Fallback selection rule (Equation (50)). -/
noncomputable def apgFallbackSelect {ι : Type*}
    (g : (ι → ℝ) → ℝ) (ϑ_tilde ϑ_hat : ι → ℝ) : ι → ℝ :=
  if g ϑ_tilde ≤ g ϑ_hat then ϑ_tilde else ϑ_hat

lemma apgFallbackSelect_def {ι : Type*} (g : (ι → ℝ) → ℝ) (ϑ_tilde ϑ_hat : ι → ℝ) :
    apgFallbackSelect g ϑ_tilde ϑ_hat =
      if g ϑ_tilde ≤ g ϑ_hat then ϑ_tilde else ϑ_hat := by rfl

/-- Full APG monitor and selection rule (Algorithm 1, lines 798–802, Equations (45), (49), (50)).
-/
noncomputable def apgNextIterate {ι : Type*} [Fintype ι]
    (g : (ι → ℝ) → ℝ) (c_curr ζ : ℝ)
    (ϑ_bar ϑ_tilde ϑ_hat : ι → ℝ) : ι → ℝ :=
  if g ϑ_tilde ≤ c_curr - ζ * vecNormSq (fun i ↦ ϑ_tilde i - ϑ_bar i) then
    ϑ_tilde
  else
    apgFallbackSelect g ϑ_tilde ϑ_hat

lemma apgNextIterate_def {ι : Type*} [Fintype ι]
    (g : (ι → ℝ) → ℝ) (c_curr ζ : ℝ)
    (ϑ_bar ϑ_tilde ϑ_hat : ι → ℝ) :
    apgNextIterate g c_curr ζ ϑ_bar ϑ_tilde ϑ_hat =
      if g ϑ_tilde ≤ c_curr - ζ * vecNormSq (fun i ↦ ϑ_tilde i - ϑ_bar i) then
        ϑ_tilde
      else
        apgFallbackSelect g ϑ_tilde ϑ_hat := by rfl

/-- Exact Euclidean gradient vector `∇ g(ϑ) ∈ APGPoint N U M`
(repairing Equations (28)–(38) and the unnumbered display at `Globecom.tex`, lines 683–689).
-/
noncomputable def gradApgObjective [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    [DecidableEq U] [DecidableEq M]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (x : APGPoint N U M) : APGPoint N U M :=
  toAPGPoint
    (partialApgObjectiveTheta w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₃ β γ lam_mc ξ ζ
      (thetaPart x) (thetaMcPart x) (zPart x))
    (partialApgObjectiveThetaMc w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₃ β γ lam_mc ξ ζ
      (thetaPart x) (thetaMcPart x) (zMcPart x))
    (fun n u ↦ X * partialCombinedPenaltyUnicastZ μ₂ μ₃ (thetaPart x) (zPart x) n u)
    (fun n m ↦ X * partialCombinedPenaltyMulticastZ μ₂ μ₃ (thetaMcPart x) (zMcPart x) n m)

lemma gradApgObjective_def [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    [DecidableEq U] [DecidableEq M]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (x : APGPoint N U M) :
    gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ x =
      toAPGPoint
        (partialApgObjectiveTheta w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₃ β γ lam_mc ξ ζ
          (thetaPart x) (thetaMcPart x) (zPart x))
        (partialApgObjectiveThetaMc w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₃ β γ lam_mc ξ ζ
          (thetaPart x) (thetaMcPart x) (zMcPart x))
        (fun n u ↦ X * partialCombinedPenaltyUnicastZ μ₂ μ₃ (thetaPart x) (zPart x) n u)
        (fun n m ↦ X * partialCombinedPenaltyMulticastZ μ₂ μ₃
          (thetaMcPart x) (zMcPart x) n m) := by rfl

/-- Per-AP joint projection $\mathcal{P}_{\widehat{\mathcal{C}}}(\mathbf{r})$ on
`APGPoint N U M` applying Equations (41)–(42) to each AP $n \in \mathcal{N}$. -/
noncomputable def projAPGPoint [Fintype U] [Fintype M] (L K_max : ℝ) (r : APGPoint N U M) :
    APGPoint N U M :=
  toAPGPoint
    (fun n u ↦ projThetaAP L (Sum.elim (thetaPart r n) (thetaMcPart r n)) (Sum.inl u))
    (fun n m ↦ projThetaAP L (Sum.elim (thetaPart r n) (thetaMcPart r n)) (Sum.inr m))
    (fun n u ↦ projZAP K_max (Sum.elim (zPart r n) (zMcPart r n)) (Sum.inl u))
    (fun n m ↦ projZAP K_max (Sum.elim (zPart r n) (zMcPart r n)) (Sum.inr m))

lemma projAPGPoint_def [Fintype U] [Fintype M] (L K_max : ℝ) (r : APGPoint N U M) :
    projAPGPoint L K_max r = toAPGPoint
      (fun n u ↦ projThetaAP L (Sum.elim (thetaPart r n) (thetaMcPart r n)) (Sum.inl u))
      (fun n m ↦ projThetaAP L (Sum.elim (thetaPart r n) (thetaMcPart r n)) (Sum.inr m))
      (fun n u ↦ projZAP K_max (Sum.elim (zPart r n) (zMcPart r n)) (Sum.inl u))
      (fun n m ↦ projZAP K_max (Sum.elim (zPart r n) (zMcPart r n)) (Sum.inr m)) := by rfl

/-- State tuple at step $o$ of Algorithm 1 (`\label{algo}`, lines 793–806). -/
structure APGState (N U M : Type*) where
  /-- Previous iterate $\boldsymbol{\vartheta}^{(o)}$. -/
  varthetaPrev : APGPoint N U M
  /-- Current iterate $\boldsymbol{\vartheta}^{(o+1)}$. -/
  varthetaCurr : APGPoint N U M
  /-- Current trial iterate $\tilde{\boldsymbol{\vartheta}}^{(o+1)}$. -/
  varthetaTilde : APGPoint N U M
  /-- Previous Nesterov momentum $q^{(o)}$. -/
  qPrev : ℝ
  /-- Current Nesterov momentum $q^{(o+1)}$. -/
  qCurr : ℝ
  /-- Current relaxation weight $b^{(o+1)}$. -/
  b : ℝ
  /-- Current non-monotone threshold $c^{(o+1)}$. -/
  c : ℝ

/-- Initialization of Algorithm 1 at $o = 0$ (paper iteration $1$, line 793). -/
noncomputable def apgInitState [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ζ : N → M → ℝ) (ϑ₀ : APGPoint N U M) : APGState N U M :=
  { varthetaPrev := ϑ₀, varthetaCurr := ϑ₀, varthetaTilde := ϑ₀, qPrev := 0, qCurr := 1, b := 1,
    c := apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ ϑ₀ }

/-- Coupled single iteration step of Algorithm 1 (`Globecom.tex`, lines 796–804) on
`APGPoint N U M`, using extrapolated step size `α_bar` from Equation (45) (line 744; note
Algorithm 1 Step 5 at line 797 prints $\alpha_{\boldsymbol{\vartheta}}$) and fallback step size
`α_v` from Equation (49). -/
noncomputable def apgStep [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    [DecidableEq U] [DecidableEq M] (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ) (ζ_relax α_bar α_v : ℝ)
    (st : APGState N U M) : APGState N U M :=
  let g := apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
  let grad := gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
  let x_bar : APGPoint N U M := WithLp.toLp 2
    (apgExtrapolate st.qPrev st.qCurr st.varthetaPrev st.varthetaCurr st.varthetaTilde)
  let x_tilde : APGPoint N U M := projAPGPoint L K_max (x_bar - α_bar • grad x_bar)
  let x_hat : APGPoint N U M :=
    projAPGPoint L K_max (st.varthetaCurr - α_v • grad st.varthetaCurr)
  let x_next : APGPoint N U M := WithLp.toLp 2
    (apgNextIterate (fun v ↦ g (WithLp.toLp 2 v)) st.c ζ_relax x_bar x_tilde x_hat)
  let q_next := nesterovMomentumNext st.qCurr
  let b_next := apgRelaxWeightNext ζ_relax st.b
  let c_next := apgRelaxAvgExactNext ζ_relax st.b b_next st.c (g x_next)
  { varthetaPrev := st.varthetaCurr, varthetaCurr := x_next, varthetaTilde := x_tilde,
    qPrev := st.qCurr, qCurr := q_next, b := b_next, c := c_next }

lemma apgInitState_def [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ζ : N → M → ℝ) (ϑ₀ : APGPoint N U M) :
    apgInitState w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ ϑ₀ =
      { varthetaPrev := ϑ₀, varthetaCurr := ϑ₀, varthetaTilde := ϑ₀, qPrev := 0, qCurr := 1,
        b := 1,
        c := apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ ϑ₀ } :=
  by rfl

lemma apgStep_def [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    [DecidableEq U] [DecidableEq M] (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ) (ζ_relax α_bar α_v : ℝ)
    (st : APGState N U M) :
    apgStep w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
        ζ_relax α_bar α_v st =
      let g := apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
      let grad := gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
      let x_bar : APGPoint N U M := WithLp.toLp 2
        (apgExtrapolate st.qPrev st.qCurr st.varthetaPrev st.varthetaCurr st.varthetaTilde)
      let x_tilde : APGPoint N U M := projAPGPoint L K_max (x_bar - α_bar • grad x_bar)
      let x_hat : APGPoint N U M :=
        projAPGPoint L K_max (st.varthetaCurr - α_v • grad st.varthetaCurr)
      let x_next : APGPoint N U M := WithLp.toLp 2
        (apgNextIterate (fun v ↦ g (WithLp.toLp 2 v)) st.c ζ_relax x_bar x_tilde x_hat)
      let q_next := nesterovMomentumNext st.qCurr
      let b_next := apgRelaxWeightNext ζ_relax st.b
      let c_next := apgRelaxAvgExactNext ζ_relax st.b b_next st.c (g x_next)
      { varthetaPrev := st.varthetaCurr, varthetaCurr := x_next, varthetaTilde := x_tilde,
        qPrev := st.qCurr, qCurr := q_next, b := b_next, c := c_next } := by rfl

@[simp] lemma apgInitState_varthetaPrev [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ζ : N → M → ℝ) (ϑ₀ : APGPoint N U M) :
    (apgInitState w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ ϑ₀).varthetaPrev =
      ϑ₀ := by rfl

@[simp] lemma apgInitState_varthetaCurr [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ζ : N → M → ℝ) (ϑ₀ : APGPoint N U M) :
    (apgInitState w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ ϑ₀).varthetaCurr =
      ϑ₀ := by rfl

@[simp] lemma apgInitState_varthetaTilde [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ζ : N → M → ℝ) (ϑ₀ : APGPoint N U M) :
    (apgInitState w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ ϑ₀).varthetaTilde =
      ϑ₀ := by rfl

@[simp] lemma apgInitState_qPrev [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ζ : N → M → ℝ) (ϑ₀ : APGPoint N U M) :
    (apgInitState w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ ϑ₀).qPrev =
      0 := by rfl

@[simp] lemma apgInitState_qCurr [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ζ : N → M → ℝ) (ϑ₀ : APGPoint N U M) :
    (apgInitState w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ ϑ₀).qCurr =
      1 := by rfl

@[simp] lemma apgInitState_b [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ζ : N → M → ℝ) (ϑ₀ : APGPoint N U M) :
    (apgInitState w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ ϑ₀).b = 1 := by rfl

@[simp] lemma apgInitState_c [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ζ : N → M → ℝ) (ϑ₀ : APGPoint N U M) :
    (apgInitState w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ ϑ₀).c =
      apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ ϑ₀ := by rfl

/-- Coupled Algorithm 1 trajectory $\mathbb{N} \to \mathrm{APGState}\ N\ U\ M$. -/
noncomputable def apgTrajectory [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    [DecidableEq U] [DecidableEq M] (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ) (ζ_relax α_bar α_v : ℝ)
    (ϑ₀ : APGPoint N U M) : ℕ → APGState N U M
  | 0 => apgInitState w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc ϑ₀
  | o + 1 => apgStep w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
      ζ_relax α_bar α_v (apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
        β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀ o)

@[simp] lemma apgTrajectory_zero [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    [DecidableEq U] [DecidableEq M] (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ) (ζ_relax α_bar α_v : ℝ)
    (ϑ₀ : APGPoint N U M) :
    apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
        ζ_relax α_bar α_v ϑ₀ 0 =
      apgInitState w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc ϑ₀ := by rfl

lemma apgTrajectory_succ [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    [DecidableEq U] [DecidableEq M] (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ_mc : N → M → ℝ) (ζ_relax α_bar α_v : ℝ)
    (ϑ₀ : APGPoint N U M) (o : ℕ) :
    apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
        ζ_relax α_bar α_v ϑ₀ (o + 1) =
      apgStep w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ_mc
        ζ_relax α_bar α_v (apgTrajectory w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
          β lam_mc γ ξ ζ_mc ζ_relax α_bar α_v ϑ₀ o) := by rfl

end APGPrimitives

end Papers.arxiv_2410_03506

end
