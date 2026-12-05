module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Nicola
   Bastianello, Karl H. Johansson, Viktoria Fodor, "Hierarchical Federated ADMM",
   arXiv:2409.18796 (v1), https://arxiv.org/abs/2409.18796v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_18796/README.md.
-/

public import Papers.arxiv_2409_18796.HierFADMM

/-!
# Hierarchical Federated Double ADMM (`HierF2ADMM`)

This module formalizes Section V and Algorithm 2 of Azimi-Abarghouyi, Bastianello, Johansson, and
Fodor, *Hierarchical Federated ADMM* (`arXiv:2409.18796v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_18796.tildeLagrangianClient`,
  `Papers.arxiv_2409_18796.tildeLagrangianCluster`,
  `Papers.arxiv_2409_18796.hierF2ADMMEdgeAgg`, `Papers.arxiv_2409_18796.hierF2ADMMLocalStep`,
  `Papers.arxiv_2409_18796.hierF2ADMMLocalRollout`,
  `Papers.arxiv_2409_18796.hierF2ADMMClientDualUpdate`,
  `Papers.arxiv_2409_18796.hierF2ADMMIntraSetStep`,
  `Papers.arxiv_2409_18796.hierF2ADMMIntraSetRollout`,
  `Papers.arxiv_2409_18796.hierF2ADMMGlobalStep`, `Papers.arxiv_2409_18796.hierF2ADMMAlg2Step`:
  Lower-layer client and cluster augmented Lagrangians $\tilde{\mathcal{L}}_{kc}$ and
  $\tilde{\mathcal{L}}_c$, privacy-preserving edge aggregation, local update gradient identities,
  reduction to `HierFADMM`, client dual update, and full iterative structures of `HierF2ADMM`.

## Source correspondence

* Section V and Algorithm 2, lines 368–452, Equations (18)–(23): `tildeLagrangianClient`,
  `tildeLagrangianClient_eq_factored`, `tildeLagrangianCluster`, `hierF2ADMMEdgeAgg`,
  `tildeLagrangianCluster_sub_edgeAgg`, `isMin_tildeLagrangianCluster_iff_eq_hierF2ADMMEdgeAgg`,
  `gradient_tildeLagrangianCluster_wc_eq_zero_iff`, `gradient_tildeLagrangianClient`,
  `hierF2ADMMLocalStep`, `hierF2ADMMLocalStep_eq_sub_gradient_tildeF`,
  `hierF2ADMMLocalStep_eq_sub_scaled_gradient_tildeLagrangianClient`, `hierF2ADMMLocalRollout`,
  `hierF2ADMMLocalStep_zero_pi_zero_sigma`, `hierF2ADMMClientDualUpdate`,
  `hierF2ADMMIntraSetStep`, `hierF2ADMMIntraSetRollout`, `hierF2ADMMGlobalStep`,
  `hierF2ADMMAlg2Step`.
-/

@[expose] public section

namespace Papers.arxiv_2409_18796

open Finset InnerProductSpace

open scoped RealInnerProductSpace Gradient

variable {C : ℕ} {N : Fin C → ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Section V: Hierarchical Federated Double ADMM (`HierF2ADMM`) -/

/-- The client lower-layer augmented Lagrangian function
$\tilde{\mathcal{L}}_{kc}(\mathbf{w}_c, \mathbf{w}_{kc}, \boldsymbol{\pi}_{kc}) =
\frac{D_{kc}}{D_c} \tilde{f}_{kc}(\mathbf{w}_{kc}, \mathbf{w}, \boldsymbol{\pi}_c) +
\langle \mathbf{w}_{kc} - \mathbf{w}_c, \boldsymbol{\pi}_{kc} \rangle +
\frac{\sigma_{kc}}{2} \|\mathbf{w}_{kc} - \mathbf{w}_c\|^2$ for client $k \in \mathcal{V}^c$ in
`HierF2ADMM`. -/
noncomputable def tildeLagrangianClient (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ)
    (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ) (c : Fin C) (k : Fin (N c)) (w π_c w_c w_kc π_kc : E) : ℝ :=
  (D_kc c k / clusterSize D_kc c) * tildeF D_kc f σ c k w_kc w π_c +
    ⟪w_kc - w_c, π_kc⟫ + (σ_kc c k / 2) * ‖w_kc - w_c‖ ^ 2

/-- Definitional expansion of `tildeLagrangianClient`. -/
theorem tildeLagrangianClient_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ)
    (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ) (c : Fin C) (k : Fin (N c)) (w π_c w_c w_kc π_kc : E) :
    tildeLagrangianClient D_kc f σ σ_kc c k w π_c w_c w_kc π_kc =
      (D_kc c k / clusterSize D_kc c) * tildeF D_kc f σ c k w_kc w π_c +
        ⟪w_kc - w_c, π_kc⟫ + (σ_kc c k / 2) * ‖w_kc - w_c‖ ^ 2 := rfl

/-- On the lower-layer consensus diagonal $\mathbf{w}_{kc} = \mathbf{w}_c$,
$\tilde{\mathcal{L}}_{kc}$ reduces to $\frac{D_{kc}}{D_c} \tilde{f}_{kc}(\mathbf{w}_c, \mathbf{w},
\boldsymbol{\pi}_c)$. -/
@[simp]
theorem tildeLagrangianClient_self (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ)
    (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ) (c : Fin C) (k : Fin (N c)) (w π_c w_c π_kc : E) :
    tildeLagrangianClient D_kc f σ σ_kc c k w π_c w_c w_c π_kc =
      (D_kc c k / clusterSize D_kc c) * tildeF D_kc f σ c k w_c w π_c := by
  simp [tildeLagrangianClient_def]

/-- Factored decomposition of $\tilde{\mathcal{L}}_{kc}(\mathbf{w}_c, \mathbf{w}_{kc},
\boldsymbol{\pi}_{kc})$ pulling out the relative client dataset weight $\frac{D_{kc}}{D_c}$. -/
theorem tildeLagrangianClient_eq_factored (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ)
    (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ) (c : Fin C) (k : Fin (N c))
    (hDkc : D_kc c k ≠ 0) (hDc : clusterSize D_kc c ≠ 0) (w π_c w_c w_kc π_kc : E) :
    tildeLagrangianClient D_kc f σ σ_kc c k w π_c w_c w_kc π_kc =
      (D_kc c k / clusterSize D_kc c) *
        (tildeF D_kc f σ c k w_kc w π_c +
          (clusterSize D_kc c / D_kc c k) * ⟪w_kc - w_c, π_kc⟫ +
          (σ_kc c k / 2) * (clusterSize D_kc c / D_kc c k) * ‖w_kc - w_c‖ ^ 2) := by
  rw [tildeLagrangianClient_def]; field_simp

/-- The intra-set lower-layer augmented Lagrangian function
$\tilde{\mathcal{L}}_c(\mathbf{w}_c, \mathbf{W}_c, \boldsymbol{\Pi}_c) = \sum_{k=1}^{N_c}
\tilde{\mathcal{L}}_{kc}(\mathbf{w}_c, \mathbf{w}_{kc}, \boldsymbol{\pi}_{kc})$ at cluster $c$ in
`HierF2ADMM`. -/
noncomputable def tildeLagrangianCluster (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (c : Fin C) (w π_c w_c : E) (W_c Pi_c : Fin (N c) → E) : ℝ :=
  ∑ k : Fin (N c), tildeLagrangianClient D_kc f σ σ_kc c k w π_c w_c (W_c k) (Pi_c k)

/-- Definitional expansion of `tildeLagrangianCluster`. -/
theorem tildeLagrangianCluster_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (c : Fin C) (w π_c w_c : E) (W_c Pi_c : Fin (N c) → E) :
    tildeLagrangianCluster D_kc f σ σ_kc c w π_c w_c W_c Pi_c =
      ∑ k : Fin (N c), tildeLagrangianClient D_kc f σ σ_kc c k w π_c w_c (W_c k) (Pi_c k) := rfl

/-- When all client parameters in cluster $c$ equal $\mathbf{w}_c$, $\tilde{\mathcal{L}}_c$ reduces
to `lowerConsensusObj`. -/
@[simp]
theorem tildeLagrangianCluster_of_feasible (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ)
    (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ) (c : Fin C) (w π_c w_c : E) (Pi_c : Fin (N c) → E) :
    tildeLagrangianCluster D_kc f σ σ_kc c w π_c w_c (fun _ ↦ w_c) Pi_c =
      lowerConsensusObj D_kc f σ c w π_c (fun _ ↦ w_c) := by
  simp [tildeLagrangianCluster_def, lowerConsensusObj_def]

/-- Privacy-preserving edge aggregation at cluster $c$ in `HierF2ADMM`:
$\mathbf{w}_c^{i+1,t+1} = \frac{1}{\sum_{k=1}^{N_c} \sigma_{kc}} \sum_{k=1}^{N_c}
(\sigma_{kc} \mathbf{w}_{kc}^{L,i,t+1} + \boldsymbol{\pi}_{kc}^{i,t+1})$. -/
noncomputable def hierF2ADMMEdgeAgg (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ) (c : Fin C)
    (W_c Pi_c : Fin (N c) → E) : E :=
  (1 / ∑ k : Fin (N c), σ_kc c k) • ∑ k : Fin (N c), (σ_kc c k • W_c k + Pi_c k)

/-- Definitional expansion of `hierF2ADMMEdgeAgg`. -/
theorem hierF2ADMMEdgeAgg_def (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ) (c : Fin C)
    (W_c Pi_c : Fin (N c) → E) :
    hierF2ADMMEdgeAgg σ_kc c W_c Pi_c =
      (1 / ∑ k : Fin (N c), σ_kc c k) • ∑ k : Fin (N c), (σ_kc c k • W_c k + Pi_c k) := rfl

/-- If $N_c > 0$ and $\sigma_{kc} > 0$ for all $k \in \mathcal{V}^c$, then
$\sum_{k=1}^{N_c} \sigma_{kc} > 0$. -/
theorem sum_sigma_kc_pos (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ) (c : Fin C)
    (hN : 0 < N c) (hσ : ∀ k : Fin (N c), 0 < σ_kc c k) : 0 < ∑ k : Fin (N c), σ_kc c k :=
  sum_sigma_pos (σ_kc c) hN hσ

/-- If $N_c > 0$ and $\sigma_{kc} > 0$ for all $k \in \mathcal{V}^c$, then
$\sum_{k=1}^{N_c} \sigma_{kc} \neq 0$. -/
theorem sum_sigma_kc_ne_zero (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ) (c : Fin C)
    (hN : 0 < N c) (hσ : ∀ k : Fin (N c), 0 < σ_kc c k) : ∑ k : Fin (N c), σ_kc c k ≠ 0 :=
  (sum_sigma_kc_pos σ_kc c hN hσ).ne'

/-- Stationarity cancellation identity for `hierF2ADMMEdgeAgg` at cluster $c$. -/
theorem sum_sigma_kc_smul_sub_add_pi_eq_zero (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ) (c : Fin C)
    (hσ : ∑ k : Fin (N c), σ_kc c k ≠ 0) (W_c Pi_c : Fin (N c) → E) :
    ∑ k : Fin (N c), (σ_kc c k • (hierF2ADMMEdgeAgg σ_kc c W_c Pi_c - W_c k) - Pi_c k) = 0 :=
  sum_sigma_smul_sub_add_pi_eq_zero (σ_kc c) hσ W_c Pi_c

/-- Dual sign form of `sum_sigma_kc_smul_sub_add_pi_eq_zero` at cluster $c$. -/
theorem sum_pi_kc_add_sigma_kc_smul_sub_eq_zero (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ) (c : Fin C)
    (hσ : ∑ k : Fin (N c), σ_kc c k ≠ 0) (W_c Pi_c : Fin (N c) → E) :
    ∑ k : Fin (N c), (Pi_c k + σ_kc c k • (W_c k - hierF2ADMMEdgeAgg σ_kc c W_c Pi_c)) = 0 :=
  sum_pi_add_sigma_smul_sub_eq_zero (σ_kc c) hσ W_c Pi_c

/-- Completing-the-square identity for $\tilde{\mathcal{L}}_c(\mathbf{w}_c, \mathbf{W}_c,
\boldsymbol{\Pi}_c)$ around `hierF2ADMMEdgeAgg σ_kc c W_c Pi_c`. -/
theorem tildeLagrangianCluster_sub_edgeAgg (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (c : Fin C) (hσ : ∑ k : Fin (N c), σ_kc c k ≠ 0) (w π_c w_c : E) (W_c Pi_c : Fin (N c) → E) :
    tildeLagrangianCluster D_kc f σ σ_kc c w π_c w_c W_c Pi_c -
        tildeLagrangianCluster D_kc f σ σ_kc c w π_c
          (hierF2ADMMEdgeAgg σ_kc c W_c Pi_c) W_c Pi_c =
      ((∑ k : Fin (N c), σ_kc c k) / 2) * ‖w_c - hierF2ADMMEdgeAgg σ_kc c W_c Pi_c‖ ^ 2 := by
  set wcBar := hierF2ADMMEdgeAgg σ_kc c W_c Pi_c
  rw [tildeLagrangianCluster_def, tildeLagrangianCluster_def, ← Finset.sum_sub_distrib]
  have hterm : ∀ k : Fin (N c),
      tildeLagrangianClient D_kc f σ σ_kc c k w π_c w_c (W_c k) (Pi_c k) -
          tildeLagrangianClient D_kc f σ σ_kc c k w π_c wcBar (W_c k) (Pi_c k) =
        (σ_kc c k / 2) * ‖w_c - wcBar‖ ^ 2 +
          ⟪w_c - wcBar, σ_kc c k • (wcBar - W_c k) - Pi_c k⟫ := by
    intro k
    rw [tildeLagrangianClient_def, tildeLagrangianClient_def]
    have hsub : W_c k - w_c = (W_c k - wcBar) - (w_c - wcBar) := by abel
    have hnorm : ‖W_c k - w_c‖ ^ 2 =
        ‖W_c k - wcBar‖ ^ 2 - 2 * ⟪W_c k - wcBar, w_c - wcBar⟫ + ‖w_c - wcBar‖ ^ 2 := by
      rw [hsub, norm_sub_sq_real]
    have h1 : ⟪W_c k - w_c, Pi_c k⟫ - ⟪W_c k - wcBar, Pi_c k⟫ = -⟪w_c - wcBar, Pi_c k⟫ := by
      rw [← inner_sub_left, hsub, sub_sub_cancel_left, inner_neg_left]
    have h2 : ⟪w_c - wcBar, σ_kc c k • (wcBar - W_c k) - Pi_c k⟫ =
        -σ_kc c k * ⟪W_c k - wcBar, w_c - wcBar⟫ - ⟪w_c - wcBar, Pi_c k⟫ := by
      rw [inner_sub_right, real_inner_smul_right, ← neg_sub (W_c k) wcBar,
        inner_neg_right, real_inner_comm (W_c k - wcBar) (w_c - wcBar)]; ring
    rw [hnorm, h2]; linarith [h1]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← inner_sum,
    sum_sigma_kc_smul_sub_add_pi_eq_zero σ_kc c hσ W_c Pi_c, inner_zero_right, add_zero]

/-- Under positive client penalty parameters $\sigma_{kc} > 0$ ($N_c > 0$), `hierF2ADMMEdgeAgg
σ_kc c W_c Pi_c` is the unique global minimizer of $\mathbf{w}_c \mapsto
\tilde{\mathcal{L}}_c(\mathbf{w}_c, \mathbf{W}_c, \boldsymbol{\Pi}_c)$ in `HierF2ADMM`. -/
theorem isMin_tildeLagrangianCluster_iff_eq_hierF2ADMMEdgeAgg
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ)
    (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ) (c : Fin C)
    (hN : 0 < N c) (hσ : ∀ k : Fin (N c), 0 < σ_kc c k)
    (w π_c : E) (W_c Pi_c : Fin (N c) → E) (w_cStar : E) :
    (∀ w_c : E, tildeLagrangianCluster D_kc f σ σ_kc c w π_c w_cStar W_c Pi_c ≤
      tildeLagrangianCluster D_kc f σ σ_kc c w π_c w_c W_c Pi_c) ↔
      w_cStar = hierF2ADMMEdgeAgg σ_kc c W_c Pi_c := by
  have hsum_pos : 0 < ∑ k : Fin (N c), σ_kc c k := sum_sigma_kc_pos σ_kc c hN hσ
  have hsum_ne : ∑ k : Fin (N c), σ_kc c k ≠ 0 := hsum_pos.ne'
  constructor
  · intro hmin
    have hle := hmin (hierF2ADMMEdgeAgg σ_kc c W_c Pi_c)
    have hdiff :=
      tildeLagrangianCluster_sub_edgeAgg D_kc f σ σ_kc c hsum_ne w π_c w_cStar W_c Pi_c
    have hnonpos : ((∑ k : Fin (N c), σ_kc c k) / 2) *
        ‖w_cStar - hierF2ADMMEdgeAgg σ_kc c W_c Pi_c‖ ^ 2 ≤ 0 := by linarith
    have hsq := nonpos_of_mul_nonpos_right hnonpos (half_pos hsum_pos)
    have hnorm := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · rintro rfl w_c
    have hdiff := tildeLagrangianCluster_sub_edgeAgg D_kc f σ σ_kc c hsum_ne w π_c w_c W_c Pi_c
    have hnonneg : 0 ≤ ((∑ k : Fin (N c), σ_kc c k) / 2) *
        ‖w_c - hierF2ADMMEdgeAgg σ_kc c W_c Pi_c‖ ^ 2 :=
      mul_nonneg (half_pos hsum_pos).le (sq_nonneg _)
    linarith

/-- Client lower-layer dual multiplier update at client $k \in \mathcal{V}^c$ in `HierF2ADMM`:
$\boldsymbol{\pi}_{kc}^{i+1,t+1} = \boldsymbol{\pi}_{kc}^{i,t+1} +
\sigma_{kc} (\mathbf{w}_{kc}^{L,i+1,t+1} - \mathbf{w}_c^{i+1,t+1})$. -/
noncomputable def hierF2ADMMClientDualUpdate (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (c : Fin C) (k : Fin (N c)) (w_c w_kc π_kc : E) : E :=
  π_kc + σ_kc c k • (w_kc - w_c)

/-- Definitional expansion of `hierF2ADMMClientDualUpdate`. -/
theorem hierF2ADMMClientDualUpdate_def (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (c : Fin C) (k : Fin (N c)) (w_c w_kc π_kc : E) :
    hierF2ADMMClientDualUpdate σ_kc c k w_c w_kc π_kc = π_kc + σ_kc c k • (w_kc - w_c) := rfl

/-- Client lower-layer dual conservation identity: when $\sum_{k=1}^{N_c} \sigma_{kc} \neq 0$ and
$\mathbf{w}_c^{i+1} = \mathrm{hierF2ADMMEdgeAgg}(\sigma_{kc}, c, \mathbf{W}_c^i,
\boldsymbol{\Pi}_c^i)$, $\sum_{k=1}^{N_c} \boldsymbol{\pi}_{kc}^{i+1} =
\sum_{k=1}^{N_c} \sigma_{kc} (\mathbf{w}_{kc}^{i+1} - \mathbf{w}_{kc}^i)$. -/
theorem sum_hierF2ADMMClientDualUpdate_eq_sum_sigma_smul_sub
    (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ) (c : Fin C)
    (hσ : ∑ k : Fin (N c), σ_kc c k ≠ 0) (W_c W_cNext Pi_c : Fin (N c) → E) :
    ∑ k : Fin (N c), hierF2ADMMClientDualUpdate σ_kc c k
      (hierF2ADMMEdgeAgg σ_kc c W_c Pi_c) (W_cNext k) (Pi_c k) =
      ∑ k : Fin (N c), σ_kc c k • (W_cNext k - W_c k) :=
  sum_hierFADMMDualUpdate_eq_sum_sigma_smul_sub (σ_kc c) hσ W_c W_cNext Pi_c

section HierF2ADMMUpdates

variable [CompleteSpace E]

private theorem hasGradientAt_add {g₁ g₂ : E → ℝ} {g₁' g₂' u : E}
    (h₁ : HasGradientAt g₁ g₁' u) (h₂ : HasGradientAt g₂ g₂' u) :
    HasGradientAt (fun v ↦ g₁ v + g₂ v) (g₁' + g₂') u := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact h₁.hasFDerivAt.fun_add h₂.hasFDerivAt

private theorem hasGradientAt_const_mul {g : E → ℝ} {g' u : E} (a : ℝ)
    (h : HasGradientAt g g' u) : HasGradientAt (fun v ↦ a * g v) (a • g') u := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact h.hasFDerivAt.fun_const_smul a

private theorem hasGradientAt_inner_sub_left (w π u : E) :
    HasGradientAt (fun v ↦ ⟪v - w, π⟫) π u := by
  rw [hasGradientAt_iff_isLittleO]
  have hzero : (fun v : E ↦ ⟪v - w, π⟫ - ⟪u - w, π⟫ - ⟪π, v - u⟫) = fun _ ↦ (0 : ℝ) := by
    ext v; rw [← inner_sub_left, sub_sub_sub_cancel_right, real_inner_comm π (v - u), sub_self]
  rw [hzero]; exact Asymptotics.isLittleO_zero _ _

private theorem hasGradientAt_inner_sub_right (w_c π u : E) :
    HasGradientAt (fun v ↦ ⟪w_c - v, π⟫) (-π) u := by
  rw [hasGradientAt_iff_isLittleO]
  have hzero : (fun v : E ↦ ⟪w_c - v, π⟫ - ⟪w_c - u, π⟫ - ⟪-π, v - u⟫) = fun _ ↦ (0 : ℝ) := by
    ext v
    have hsub : (w_c - v) - (w_c - u) = -(v - u) := by abel
    rw [← inner_sub_left, hsub, inner_neg_left, inner_neg_left, real_inner_comm π (v - u),
      sub_neg_eq_add, neg_add_cancel]
  rw [hzero]; exact Asymptotics.isLittleO_zero _ _

private theorem hasGradientAt_norm_sub_sq (w u : E) :
    HasGradientAt (fun v ↦ ‖v - w‖ ^ 2) ((2 : ℝ) • (u - w)) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf : HasFDerivAt (fun v : E ↦ v - w) (ContinuousLinearMap.id ℝ E) u :=
    (hasFDerivAt_id u).sub_const w
  have heq : toDual ℝ E ((2 : ℝ) • (u - w)) =
      (2 : ℕ) • (innerSL ℝ (u - w)).comp (ContinuousLinearMap.id ℝ E) := by
    ext v
    simp [two_smul]
  rw [heq]
  exact hf.norm_sq

private theorem hasGradientAt_half_mul_norm_sub_sq (a : ℝ) (w u : E) :
    HasGradientAt (fun v ↦ (a / 2) * ‖v - w‖ ^ 2) (a • (u - w)) u := by
  have h := hasGradientAt_const_mul (a / 2) (hasGradientAt_norm_sub_sq w u)
  rwa [smul_smul, div_mul_cancel₀ a two_ne_zero] at h

private theorem hasGradientAt_tildeLagrangianClient_wc
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ)
    (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ) (c : Fin C) (k : Fin (N c))
    (w π_c w_c w_kc π_kc : E) :
    HasGradientAt (fun v ↦ tildeLagrangianClient D_kc f σ σ_kc c k w π_c v w_kc π_kc)
      (σ_kc c k • (w_c - w_kc) - π_kc) w_c := by
  have h1 : HasGradientAt
      (fun _ : E ↦ (D_kc c k / clusterSize D_kc c) * tildeF D_kc f σ c k w_kc w π_c) 0 w_c :=
    hasGradientAt_const _ _
  have h2 := hasGradientAt_inner_sub_right w_kc π_kc w_c
  have h3 : HasGradientAt (fun v : E ↦ (σ_kc c k / 2) * ‖w_kc - v‖ ^ 2)
      (σ_kc c k • (w_c - w_kc)) w_c := by
    simp_rw [norm_sub_rev w_kc]
    exact hasGradientAt_half_mul_norm_sub_sq (σ_kc c k) w_kc w_c
  have h123 : HasGradientAt (fun v ↦ tildeLagrangianClient D_kc f σ σ_kc c k w π_c v w_kc π_kc)
      (0 + -π_kc + σ_kc c k • (w_c - w_kc)) w_c :=
    hasGradientAt_add (hasGradientAt_add h1 h2) h3
  have heq : (0 : E) + -π_kc + σ_kc c k • (w_c - w_kc) = σ_kc c k • (w_c - w_kc) - π_kc := by
    abel
  rwa [heq] at h123

/-- The cluster lower-layer augmented Lagrangian $\mathbf{w}_c \mapsto
\tilde{\mathcal{L}}_c(\mathbf{w}_c, \mathbf{W}_c, \boldsymbol{\Pi}_c)$ has Fréchet gradient
$\sum_{k=1}^{N_c} (\sigma_{kc} (\mathbf{w}_c - \mathbf{w}_{kc}) - \boldsymbol{\pi}_{kc})$ with
respect to $\mathbf{w}_c$. -/
theorem hasGradientAt_tildeLagrangianCluster_wc (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (c : Fin C) (w π_c w_c : E) (W_c Pi_c : Fin (N c) → E) :
    HasGradientAt (fun v ↦ tildeLagrangianCluster D_kc f σ σ_kc c w π_c v W_c Pi_c)
      (∑ k : Fin (N c), (σ_kc c k • (w_c - W_c k) - Pi_c k)) w_c := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt (fun v ↦ tildeLagrangianCluster D_kc f σ σ_kc c w π_c v W_c Pi_c)
      (∑ k : Fin (N c), toDual ℝ E (σ_kc c k • (w_c - W_c k) - Pi_c k)) w_c :=
    HasFDerivAt.fun_sum fun k _ ↦
      (hasGradientAt_tildeLagrangianClient_wc D_kc f σ σ_kc c k
        w π_c w_c (W_c k) (Pi_c k)).hasFDerivAt
  simpa only [map_sum] using hsum

/-- Explicit formula for the Fréchet gradient of $\tilde{\mathcal{L}}_c(\mathbf{w}_c,
\mathbf{W}_c, \boldsymbol{\Pi}_c)$ with respect to $\mathbf{w}_c$. -/
theorem gradient_tildeLagrangianCluster_wc (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (c : Fin C) (w π_c w_c : E) (W_c Pi_c : Fin (N c) → E) :
    gradient (fun v ↦ tildeLagrangianCluster D_kc f σ σ_kc c w π_c v W_c Pi_c) w_c =
      ∑ k : Fin (N c), (σ_kc c k • (w_c - W_c k) - Pi_c k) :=
  (hasGradientAt_tildeLagrangianCluster_wc D_kc f σ σ_kc c w π_c w_c W_c Pi_c).gradient

/-- First-order stationarity characterization of `hierF2ADMMEdgeAgg`: when
$\sum_{k=1}^{N_c} \sigma_{kc} \neq 0$, the Fréchet gradient of $\tilde{\mathcal{L}}_c$ with respect
to $\mathbf{w}_c$ vanishes at $\mathbf{w}_c^*$ if and only if $\mathbf{w}_c^* =
\mathrm{hierF2ADMMEdgeAgg}(\sigma_{kc}, c, \mathbf{W}_c, \boldsymbol{\Pi}_c)$. -/
theorem gradient_tildeLagrangianCluster_wc_eq_zero_iff (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (c : Fin C) (hσ : ∑ k : Fin (N c), σ_kc c k ≠ 0)
    (w π_c : E) (W_c Pi_c : Fin (N c) → E) (w_cStar : E) :
    gradient (fun v ↦ tildeLagrangianCluster D_kc f σ σ_kc c w π_c v W_c Pi_c) w_cStar = 0 ↔
      w_cStar = hierF2ADMMEdgeAgg σ_kc c W_c Pi_c := by
  rw [gradient_tildeLagrangianCluster_wc]
  have hexpand : (∑ k : Fin (N c), (σ_kc c k • (w_cStar - W_c k) - Pi_c k)) =
      (∑ k : Fin (N c), σ_kc c k) • w_cStar - ∑ k : Fin (N c), (σ_kc c k • W_c k + Pi_c k) := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul,
      Finset.sum_add_distrib, sub_sub]
  rw [hexpand, sub_eq_zero, hierF2ADMMEdgeAgg_def]
  constructor
  · intro h
    calc
      w_cStar = (1 / ∑ k : Fin (N c), σ_kc c k) • ((∑ k : Fin (N c), σ_kc c k) • w_cStar) := by
        rw [smul_smul, one_div_mul_cancel hσ, one_smul]
      _ = (1 / ∑ k : Fin (N c), σ_kc c k) • ∑ k : Fin (N c), (σ_kc c k • W_c k + Pi_c k) := by
        rw [h]
  · rintro rfl
    rw [smul_smul, mul_one_div_cancel hσ, one_smul]

/-- If $f_{kc}$ has Fréchet gradient $g$ at $\mathbf{u}$, then $\mathbf{v} \mapsto
\tilde{\mathcal{L}}_{kc}(\mathbf{w}_c, \mathbf{v}, \boldsymbol{\pi}_{kc})$ has Fréchet gradient
$\frac{D_{kc}}{D_c} \bigl(g + \frac{D}{D_{kc} N_c} \boldsymbol{\pi}_c +
\sigma_c \frac{D}{D_{kc} N_c} (\mathbf{u} - \mathbf{w})\bigr) + \boldsymbol{\pi}_{kc} +
\sigma_{kc} (\mathbf{u} - \mathbf{w}_c)$ at $\mathbf{u}$. -/
theorem hasGradientAt_tildeLagrangianClient (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ)
    (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ) (c : Fin C) (k : Fin (N c))
    (w π_c w_c π_kc u g : E) (hf : HasGradientAt (f c k) g u) :
    HasGradientAt (fun v ↦ tildeLagrangianClient D_kc f σ σ_kc c k w π_c w_c v π_kc)
      ((D_kc c k / clusterSize D_kc c) •
        (g + (totalSize D_kc / (D_kc c k * (N c : ℝ))) • π_c +
          (σ c * (totalSize D_kc / (D_kc c k * (N c : ℝ)))) • (u - w)) +
        π_kc + σ_kc c k • (u - w_c)) u :=
  hasGradientAt_add
    (hasGradientAt_add
      (hasGradientAt_const_mul (D_kc c k / clusterSize D_kc c)
        (hasGradientAt_tildeF D_kc f σ c k w π_c u g hf))
      (hasGradientAt_inner_sub_left w_c π_kc u))
    (hasGradientAt_half_mul_norm_sub_sq (σ_kc c k) w_c u)

/-- Explicit formula for the Fréchet gradient of $\mathbf{v} \mapsto
\tilde{\mathcal{L}}_{kc}(\mathbf{w}_c, \mathbf{v}, \boldsymbol{\pi}_{kc})$ at $\mathbf{u}$. -/
theorem gradient_tildeLagrangianClient (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (c : Fin C) (k : Fin (N c)) (w π_c w_c π_kc u : E) (hf : DifferentiableAt ℝ (f c k) u) :
    gradient (fun v ↦ tildeLagrangianClient D_kc f σ σ_kc c k w π_c w_c v π_kc) u =
      (D_kc c k / clusterSize D_kc c) • gradient (fun v ↦ tildeF D_kc f σ c k v w π_c) u +
        π_kc + σ_kc c k • (u - w_c) := by
  have hgrad := (hasGradientAt_tildeLagrangianClient D_kc f σ σ_kc c k w π_c w_c π_kc u
    (gradient (f c k) u) hf.hasGradientAt).gradient
  rw [hgrad, gradient_tildeF D_kc f σ c k w π_c u hf]

/-- One local gradient descent step at client $k \in \mathcal{V}^c$ in `HierF2ADMM`:
$\mathbf{w}_{kc}^{l+1,i+1,t+1} = \mathbf{w}_{kc}^{l,i+1,t+1} - \mu \bigl(\nabla
f_{kc}(\mathbf{w}_{kc}^{l,i+1,t+1}) + \frac{D}{D_{kc} N_c} \boldsymbol{\pi}_c^t +
\sigma_c \frac{D}{D_{kc} N_c} (\mathbf{w}_{kc}^{l,i+1,t+1} - \mathbf{w}^{t+1}) +
\frac{D_c}{D_{kc}} \boldsymbol{\pi}_{kc}^{i,t+1} +
\sigma_{kc} \frac{D_c}{D_{kc}} (\mathbf{w}_{kc}^{l,i+1,t+1} - \mathbf{w}_c^{i+1,t+1})\bigr)$. -/
noncomputable def hierF2ADMMLocalStep (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (μ : ℝ) (c : Fin C) (k : Fin (N c)) (w π_c w_c π_kc u : E) : E :=
  u - μ • (gradient (f c k) u + (totalSize D_kc / (D_kc c k * (N c : ℝ))) • π_c +
    (σ c * (totalSize D_kc / (D_kc c k * (N c : ℝ)))) • (u - w) +
    (clusterSize D_kc c / D_kc c k) • π_kc +
    (σ_kc c k * (clusterSize D_kc c / D_kc c k)) • (u - w_c))

/-- Definitional expansion of `hierF2ADMMLocalStep`. -/
theorem hierF2ADMMLocalStep_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (μ : ℝ) (c : Fin C) (k : Fin (N c)) (w π_c w_c π_kc u : E) :
    hierF2ADMMLocalStep D_kc f σ σ_kc μ c k w π_c w_c π_kc u =
      u - μ • (gradient (f c k) u + (totalSize D_kc / (D_kc c k * (N c : ℝ))) • π_c +
        (σ c * (totalSize D_kc / (D_kc c k * (N c : ℝ)))) • (u - w) +
        (clusterSize D_kc c / D_kc c k) • π_kc +
        (σ_kc c k * (clusterSize D_kc c / D_kc c k)) • (u - w_c)) := rfl

/-- Middle equality of the `HierF2ADMM` local gradient update expressing `hierF2ADMMLocalStep` in
terms of the surrogate gradient $\nabla \tilde{f}_{kc}(\mathbf{u}, \mathbf{w},
\boldsymbol{\pi}_c)$. -/
theorem hierF2ADMMLocalStep_eq_sub_gradient_tildeF (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (μ : ℝ) (c : Fin C) (k : Fin (N c)) (w π_c w_c π_kc u : E) (hf : DifferentiableAt ℝ (f c k) u) :
    hierF2ADMMLocalStep D_kc f σ σ_kc μ c k w π_c w_c π_kc u =
      u - μ • (gradient (fun v ↦ tildeF D_kc f σ c k v w π_c) u +
        (clusterSize D_kc c / D_kc c k) • π_kc +
        (σ_kc c k * (clusterSize D_kc c / D_kc c k)) • (u - w_c)) := by
  rw [hierF2ADMMLocalStep_def, gradient_tildeF D_kc f σ c k w π_c u hf]

/-- First equality of the `HierF2ADMM` local gradient update: when $D_{kc} \neq 0$, $D_c \neq 0$,
and $f_{kc}$ is differentiable at $\mathbf{u}$, `hierF2ADMMLocalStep` equals gradient descent
$\mathbf{u} - \mu \frac{D_c}{D_{kc}} \nabla \tilde{\mathcal{L}}_{kc}(\mathbf{w}_c, \mathbf{u},
\boldsymbol{\pi}_{kc})$ on the client lower-layer augmented Lagrangian. -/
theorem hierF2ADMMLocalStep_eq_sub_scaled_gradient_tildeLagrangianClient
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ)
    (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ) (μ : ℝ) (c : Fin C) (k : Fin (N c))
    (hDkc : D_kc c k ≠ 0) (hDc : clusterSize D_kc c ≠ 0) (w π_c w_c π_kc u : E)
    (hf : DifferentiableAt ℝ (f c k) u) :
    hierF2ADMMLocalStep D_kc f σ σ_kc μ c k w π_c w_c π_kc u =
      u - (μ * (clusterSize D_kc c / D_kc c k)) •
        gradient (fun v ↦ tildeLagrangianClient D_kc f σ σ_kc c k w π_c w_c v π_kc) u := by
  rw [hierF2ADMMLocalStep_eq_sub_gradient_tildeF D_kc f σ σ_kc μ c k w π_c w_c π_kc u hf,
    gradient_tildeLagrangianClient D_kc f σ σ_kc c k w π_c w_c π_kc u hf]
  congr 1
  simp only [smul_add, smul_smul]
  congr 1
  · congr 1; congr 1; field_simp
  · congr 1; ring

/-- $L$-step local gradient descent rollout at client $k \in \mathcal{V}^c$ in `HierF2ADMM`. -/
noncomputable def hierF2ADMMLocalRollout (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (μ : ℝ) (L : ℕ) (c : Fin C) (k : Fin (N c)) (w π_c w_c π_kc u : E) : E :=
  (hierF2ADMMLocalStep D_kc f σ σ_kc μ c k w π_c w_c π_kc)^[L] u

/-- Definitional expansion of `hierF2ADMMLocalRollout`. -/
theorem hierF2ADMMLocalRollout_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (μ : ℝ) (L : ℕ) (c : Fin C) (k : Fin (N c)) (w π_c w_c π_kc u : E) :
    hierF2ADMMLocalRollout D_kc f σ σ_kc μ L c k w π_c w_c π_kc u =
      (hierF2ADMMLocalStep D_kc f σ σ_kc μ c k w π_c w_c π_kc)^[L] u := rfl

/-- Zero local steps in `HierF2ADMM` leave the client parameter unchanged. -/
@[simp]
theorem hierF2ADMMLocalRollout_zero (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (μ : ℝ) (c : Fin C) (k : Fin (N c)) (w π_c w_c π_kc u : E) :
    hierF2ADMMLocalRollout D_kc f σ σ_kc μ 0 c k w π_c w_c π_kc u = u := rfl

/-- $(L + 1)$ local steps in `HierF2ADMM` apply `hierF2ADMMLocalStep` after $L$ steps. -/
theorem hierF2ADMMLocalRollout_succ (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (μ : ℝ) (L : ℕ) (c : Fin C) (k : Fin (N c)) (w π_c w_c π_kc u : E) :
    hierF2ADMMLocalRollout D_kc f σ σ_kc μ (L + 1) c k w π_c w_c π_kc u =
      hierF2ADMMLocalStep D_kc f σ σ_kc μ c k w π_c w_c π_kc
        (hierF2ADMMLocalRollout D_kc f σ σ_kc μ L c k w π_c w_c π_kc u) :=
  Function.iterate_succ_apply' (hierF2ADMMLocalStep D_kc f σ σ_kc μ c k w π_c w_c π_kc) L u

/-- A single local step ($L = 1$) in `HierF2ADMM` coincides with `hierF2ADMMLocalStep`. -/
@[simp]
theorem hierF2ADMMLocalRollout_one (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (μ : ℝ) (c : Fin C) (k : Fin (N c)) (w π_c w_c π_kc u : E) :
    hierF2ADMMLocalRollout D_kc f σ σ_kc μ 1 c k w π_c w_c π_kc u =
      hierF2ADMMLocalStep D_kc f σ σ_kc μ c k w π_c w_c π_kc u := rfl

/-- Setting $\boldsymbol{\pi}_{kc}^{i,t+1} = \mathbf{0}$ and $\sigma_{kc} = 0$ in
`hierF2ADMMLocalStep` reduces the `HierF2ADMM` local update to `hierFADMMLocalStep`. -/
theorem hierF2ADMMLocalStep_zero_pi_zero_sigma (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (μ : ℝ) (c : Fin C) (k : Fin (N c)) (hσ_kc : σ_kc c k = 0) (w π_c w_c u : E) :
    hierF2ADMMLocalStep D_kc f σ σ_kc μ c k w π_c w_c 0 u =
      hierFADMMLocalStep D_kc f σ μ c k w π_c u := by
  simp [hierF2ADMMLocalStep_def, hierFADMMLocalStep_def, hσ_kc]

/-- Setting $\boldsymbol{\pi}_{kc}^{i,t+1} = \mathbf{0}$ and $\sigma_{kc} = 0$ in the $L$-step
rollout `hierF2ADMMLocalRollout` reduces it to `hierFADMMLocalRollout`. -/
theorem hierF2ADMMLocalRollout_zero_pi_zero_sigma (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (μ : ℝ) (L : ℕ) (c : Fin C) (k : Fin (N c)) (hσ_kc : σ_kc c k = 0) (w π_c w_c u : E) :
    hierF2ADMMLocalRollout D_kc f σ σ_kc μ L c k w π_c w_c 0 u =
      hierFADMMLocalRollout D_kc f σ μ L c k w π_c u := by
  rw [hierF2ADMMLocalRollout_def, hierFADMMLocalRollout_def,
    funext (hierF2ADMMLocalStep_zero_pi_zero_sigma D_kc f σ σ_kc μ c k hσ_kc w π_c w_c)]

/-- Chained reduction: when both top-layer and lower-layer ADMM penalties and multipliers are zero,
`hierF2ADMMLocalStep` reduces to the conventional `HierFed` local step `hierFedLocalStep`. -/
theorem hierF2ADMMLocalStep_all_zero_eq_hierFedLocalStep (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (μ : ℝ) (c : Fin C) (k : Fin (N c)) (hσ : σ c = 0) (hσ_kc : σ_kc c k = 0) (w w_c u : E) :
    hierF2ADMMLocalStep D_kc f σ σ_kc μ c k w 0 w_c 0 u = hierFedLocalStep (f c k) μ u := by
  rw [hierF2ADMMLocalStep_zero_pi_zero_sigma D_kc f σ σ_kc μ c k hσ_kc w 0 w_c u,
    hierFADMMLocalStep_zero_pi_zero_sigma D_kc f σ μ c k hσ w u]

/-- Chained rollout reduction: when both top-layer and lower-layer ADMM penalties and multipliers
are zero, `hierF2ADMMLocalRollout` reduces to `hierFedLocalRollout`. -/
theorem hierF2ADMMLocalRollout_all_zero_eq_hierFedLocalRollout (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (μ : ℝ) (L : ℕ) (c : Fin C) (k : Fin (N c))
    (hσ : σ c = 0) (hσ_kc : σ_kc c k = 0) (w w_c u : E) :
    hierF2ADMMLocalRollout D_kc f σ σ_kc μ L c k w 0 w_c 0 u =
      hierFedLocalRollout (f c k) μ L u := by
  rw [hierF2ADMMLocalRollout_zero_pi_zero_sigma D_kc f σ σ_kc μ L c k hσ_kc w 0 w_c u,
    hierFADMMLocalRollout_zero_pi_zero_sigma D_kc f σ μ L c k hσ w u]

/-- One intra-set ADMM iteration at cluster $c$ in `HierF2ADMM`: starting from $(\mathbf{w}_c,
\boldsymbol{\Pi}_c)$, each client runs $L$ steps of `hierF2ADMMLocalStep`, updates its dual
multiplier via `hierF2ADMMClientDualUpdate`, and edge server $c$ aggregates via
`hierF2ADMMEdgeAgg`. -/
noncomputable def hierF2ADMMIntraSetStep (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (μ : ℝ) (L : ℕ) (c : Fin C) (w π_c : E) (state : E × (Fin (N c) → E)) :
    E × (Fin (N c) → E) :=
  let W_cNext := fun k ↦
    hierF2ADMMLocalRollout D_kc f σ σ_kc μ L c k w π_c state.1 (state.2 k) state.1
  let Pi_cNext := fun k ↦ hierF2ADMMClientDualUpdate σ_kc c k state.1 (W_cNext k) (state.2 k)
  (hierF2ADMMEdgeAgg σ_kc c W_cNext Pi_cNext, Pi_cNext)

/-- Definitional expansion of `hierF2ADMMIntraSetStep`. -/
theorem hierF2ADMMIntraSetStep_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (μ : ℝ) (L : ℕ) (c : Fin C) (w π_c : E) (state : E × (Fin (N c) → E)) :
    hierF2ADMMIntraSetStep D_kc f σ σ_kc μ L c w π_c state =
      let W_cNext := fun k ↦
        hierF2ADMMLocalRollout D_kc f σ σ_kc μ L c k w π_c state.1 (state.2 k) state.1
      let Pi_cNext := fun k ↦ hierF2ADMMClientDualUpdate σ_kc c k state.1 (W_cNext k) (state.2 k)
      (hierF2ADMMEdgeAgg σ_kc c W_cNext Pi_cNext, Pi_cNext) := rfl

/-- $\tau$-step intra-set ADMM rollout at cluster $c$ in `HierF2ADMM` starting from
$(\mathbf{w}_{\mathrm{init}}, \boldsymbol{\Pi}_{c,\mathrm{init}})$. -/
noncomputable def hierF2ADMMIntraSetRollout (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (μ : ℝ) (L τ : ℕ) (c : Fin C) (w π_c wInit : E) (Pi_cInit : Fin (N c) → E) :
    E × (Fin (N c) → E) :=
  (hierF2ADMMIntraSetStep D_kc f σ σ_kc μ L c w π_c)^[τ] (wInit, Pi_cInit)

/-- Definitional expansion of `hierF2ADMMIntraSetRollout`. -/
theorem hierF2ADMMIntraSetRollout_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (μ : ℝ) (L τ : ℕ) (c : Fin C) (w π_c wInit : E) (Pi_cInit : Fin (N c) → E) :
    hierF2ADMMIntraSetRollout D_kc f σ σ_kc μ L τ c w π_c wInit Pi_cInit =
      (hierF2ADMMIntraSetStep D_kc f σ σ_kc μ L c w π_c)^[τ] (wInit, Pi_cInit) := rfl

/-- Zero intra-set iterations in `HierF2ADMM` leave the initial pair unchanged. -/
@[simp]
theorem hierF2ADMMIntraSetRollout_zero (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (μ : ℝ) (L : ℕ) (c : Fin C) (w π_c wInit : E) (Pi_cInit : Fin (N c) → E) :
    hierF2ADMMIntraSetRollout D_kc f σ σ_kc μ L 0 c w π_c wInit Pi_cInit = (wInit, Pi_cInit) := rfl

/-- $(\tau + 1)$ intra-set iterations in `HierF2ADMM` apply `hierF2ADMMIntraSetStep` after $\tau$
iterations. -/
theorem hierF2ADMMIntraSetRollout_succ (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (μ : ℝ) (L τ : ℕ) (c : Fin C) (w π_c wInit : E) (Pi_cInit : Fin (N c) → E) :
    hierF2ADMMIntraSetRollout D_kc f σ σ_kc μ L (τ + 1) c w π_c wInit Pi_cInit =
      hierF2ADMMIntraSetStep D_kc f σ σ_kc μ L c w π_c
        (hierF2ADMMIntraSetRollout D_kc f σ σ_kc μ L τ c w π_c wInit Pi_cInit) :=
  Function.iterate_succ_apply' (hierF2ADMMIntraSetStep D_kc f σ σ_kc μ L c w π_c) τ
    (wInit, Pi_cInit)

/-- A single intra-set iteration ($\tau = 1$) in `HierF2ADMM` coincides with
`hierF2ADMMIntraSetStep`. -/
@[simp]
theorem hierF2ADMMIntraSetRollout_one (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (μ : ℝ) (L : ℕ) (c : Fin C) (w π_c wInit : E) (Pi_cInit : Fin (N c) → E) :
    hierF2ADMMIntraSetRollout D_kc f σ σ_kc μ L 1 c w π_c wInit Pi_cInit =
      hierF2ADMMIntraSetStep D_kc f σ σ_kc μ L c w π_c (wInit, Pi_cInit) := rfl

/-- Full global iteration $t \mapsto t + 1$ of `HierF2ADMM` in the three-step ADMM ordering
$(\mathbf{W}^t, \boldsymbol{\Pi}^t, \boldsymbol{\Pi}_{\mathrm{client}}^t) \mapsto
(\mathbf{w}^{t+1}, \mathbf{W}^{t+1}, \boldsymbol{\Pi}^{t+1},
\boldsymbol{\Pi}_{\mathrm{client}}^{t+1})$. -/
noncomputable def hierF2ADMMGlobalStep (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (μ : ℝ) (L τ : ℕ) (W Pi : Fin C → E) (Pi_client : ∀ c : Fin C, Fin (N c) → E) :
    E × (Fin C → E) × (Fin C → E) × (∀ c : Fin C, Fin (N c) → E) :=
  let wNext := hierFADMMCloudAgg σ W Pi
  let rollout := fun c ↦
    hierF2ADMMIntraSetRollout D_kc f σ σ_kc μ L τ c wNext (Pi c) wNext (Pi_client c)
  let WNext := fun c ↦ (rollout c).1
  (wNext, WNext, fun c ↦ hierFADMMDualUpdate σ c wNext (WNext c) (Pi c), fun c ↦ (rollout c).2)

/-- Definitional expansion of `hierF2ADMMGlobalStep`. -/
theorem hierF2ADMMGlobalStep_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (μ : ℝ) (L τ : ℕ) (W Pi : Fin C → E) (Pi_client : ∀ c : Fin C, Fin (N c) → E) :
    hierF2ADMMGlobalStep D_kc f σ σ_kc μ L τ W Pi Pi_client =
      let wNext := hierFADMMCloudAgg σ W Pi
      let rollout := fun c ↦
        hierF2ADMMIntraSetRollout D_kc f σ σ_kc μ L τ c wNext (Pi c) wNext (Pi_client c)
      let WNext := fun c ↦ (rollout c).1
      (wNext, WNext, fun c ↦ hierFADMMDualUpdate σ c wNext (WNext c) (Pi c),
        fun c ↦ (rollout c).2) := rfl

/-- One outer loop body of the `HierF2ADMM` algorithm: starting from
$(\mathbf{w}^t, \boldsymbol{\Pi}^{t-1}, \boldsymbol{\Pi}_{\mathrm{client}}^{t-1})$, each cluster
$c$ performs $\tau$ intra-set double-ADMM iterations, updates $\boldsymbol{\pi}_c^t$ via
`hierFADMMDualUpdate`, and the cloud server computes $\mathbf{w}^{t+1}$ via
`hierFADMMCloudAgg`. -/
noncomputable def hierF2ADMMAlg2Step (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (μ : ℝ) (L τ : ℕ) (w : E) (Pi : Fin C → E) (Pi_client : ∀ c : Fin C, Fin (N c) → E) :
    (Fin C → E) × (Fin C → E) × (∀ c : Fin C, Fin (N c) → E) × E :=
  let rollout := fun c ↦
    hierF2ADMMIntraSetRollout D_kc f σ σ_kc μ L τ c w (Pi c) w (Pi_client c)
  let WNext := fun c ↦ (rollout c).1
  let PiNext := fun c ↦ hierFADMMDualUpdate σ c w (WNext c) (Pi c)
  (WNext, PiNext, fun c ↦ (rollout c).2, hierFADMMCloudAgg σ WNext PiNext)

/-- Definitional expansion of `hierF2ADMMAlg2Step`. -/
theorem hierF2ADMMAlg2Step_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (μ : ℝ) (L τ : ℕ) (w : E) (Pi : Fin C → E) (Pi_client : ∀ c : Fin C, Fin (N c) → E) :
    hierF2ADMMAlg2Step D_kc f σ σ_kc μ L τ w Pi Pi_client =
      let rollout := fun c ↦
        hierF2ADMMIntraSetRollout D_kc f σ σ_kc μ L τ c w (Pi c) w (Pi_client c)
      let WNext := fun c ↦ (rollout c).1
      let PiNext := fun c ↦ hierFADMMDualUpdate σ c w (WNext c) (Pi c)
      (WNext, PiNext, fun c ↦ (rollout c).2, hierFADMMCloudAgg σ WNext PiNext) := rfl

end HierF2ADMMUpdates

end Papers.arxiv_2409_18796
