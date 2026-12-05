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

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Papers.arxiv_2409_18796.NetworkAndHierFed

/-!
# Hierarchical Federated ADMM (`HierFADMM`)

This module formalizes the top-layer consensus reformulation, augmented Lagrangian decompositions,
privacy-preserving cloud aggregation, local surrogate gradient updates, dual multiplier updates,
and full iterative structure of `HierFADMM` from Section IV and Algorithm 1 of Azimi-Abarghouyi,
Bastianello, Johansson, and Fodor, *Hierarchical Federated ADMM* (`arXiv:2409.18796v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_18796.topConsensusObj`, `Papers.arxiv_2409_18796.IsTopConsensusFeasible`,
  `Papers.arxiv_2409_18796.IsTopConsensusSolution`,
  `Papers.arxiv_2409_18796.isTopConsensusSolution_iff_isGlobalMinimizer`: Top-layer consensus
  reformulation and its equivalence to the global learning problem.
* `Papers.arxiv_2409_18796.tildeF`, `Papers.arxiv_2409_18796.intraSetAugLagrangian`,
  `Papers.arxiv_2409_18796.globalAugLagrangian`: Client surrogate objective $\tilde{f}_{kc}$,
  intra-set augmented Lagrangian $\mathcal{L}_c$, global augmented Lagrangian $\mathcal{L}$, and
  their algebraic decomposition identities.
* `Papers.arxiv_2409_18796.hierFADMMCloudAgg`,
  `Papers.arxiv_2409_18796.globalAugLagrangian_sub_cloudAgg`,
  `Papers.arxiv_2409_18796.isMin_globalAugLagrangian_iff_eq_hierFADMMCloudAgg`,
  `Papers.arxiv_2409_18796.gradient_globalAugLagrangian_w_eq_zero_iff`: Cloud aggregation and its
  unique global minimization and Fréchet stationarity characterizations.
* `Papers.arxiv_2409_18796.lowerConsensusObj`, `Papers.arxiv_2409_18796.hierFADMMLocalStep`,
  `Papers.arxiv_2409_18796.hierFADMMLocalRollout`,
  `Papers.arxiv_2409_18796.hierFADMMIntraSetStep`,
  `Papers.arxiv_2409_18796.hierFADMMIntraSetRollout`,
  `Papers.arxiv_2409_18796.hierFADMMDualUpdate`,
  `Papers.arxiv_2409_18796.hierFADMMGlobalStep`, `Papers.arxiv_2409_18796.hierFADMMAlg1Step`:
  Lower-layer consensus objective, Fréchet gradient of $\tilde{f}_{kc}$, $L$-step client update,
  edge aggregation, $\tau$-step intra-set rollout, one-step exact scaled gradient identity,
  reduction to `HierFed`, dual multiplier update, and full global iterations of `HierFADMM`.

## Source correspondence

* Section IV, lines 264–281, Equations (8)–(9): `topConsensusObj`, `IsTopConsensusFeasible`,
  `IsTopConsensusSolution`, `isTopConsensusSolution_iff_isGlobalMinimizer`, `hierFADMMGlobalStep`.
* Section IV, Step 1, lines 282–309, Equations (10)–(13): `tildeF`, `intraSetAugLagrangian`,
  `intraSetAugLagrangian_eq_sum_f`, `intraSetAugLagrangian_eq_sum_expanded`,
  `intraSetAugLagrangian_eq_sum_tildeF`, `globalAugLagrangian`, `hierFADMMCloudAgg`,
  `globalAugLagrangian_sub_cloudAgg`, `isMin_globalAugLagrangian_iff_eq_hierFADMMCloudAgg`,
  `gradient_globalAugLagrangian_w_eq_zero_iff`.
* Section IV, Steps 2–3 and Algorithm 1, lines 310–365, Equations (14)–(17): `lowerConsensusObj`,
  `gradient_tildeF`, `hierFADMMLocalStep`, `hierFADMMLocalStep_eq_sub_gradient_tildeF`,
  `hierFADMMLocalRollout`, `hierFADMMLocalStep_zero_pi_zero_sigma`, `hierFADMMIntraSetStep`,
  `hierFADMMIntraSetRollout`, `hierFADMMIntraSetStep_one_eq_sub_gradient_intraSetAugLagrangian`,
  `hierFADMMDualUpdate`, `hierFADMMAlg1Step`.
-/

@[expose] public section

namespace Papers.arxiv_2409_18796

open Finset InnerProductSpace

open scoped RealInnerProductSpace Gradient

variable {C : ℕ} {N : Fin C → ℕ} {E : Type*}

/-! ### Section IV: Top-Layer Consensus Reformulation -/

/-- The top-layer consensus objective $\sum_{c=1}^{C} \frac{D_c}{D} F_c(\mathbf{w}_c)$ evaluated on
a collection of intra-set model parameter vectors $\mathbf{W} = \{\mathbf{w}_1, \dots,
\mathbf{w}_C\}$. -/
noncomputable def topConsensusObj (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (W : Fin C → E) : ℝ :=
  ∑ c : Fin C, (clusterSize D_kc c / totalSize D_kc) * intraSetObj D_kc f c (W c)

/-- Definitional expansion of `topConsensusObj`. -/
theorem topConsensusObj_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (W : Fin C → E) :
    topConsensusObj D_kc f W =
      ∑ c : Fin C, (clusterSize D_kc c / totalSize D_kc) * intraSetObj D_kc f c (W c) := rfl

/-- Evaluating `topConsensusObj` on a constant family $c \mapsto \mathbf{w}$ recovers the global
objective $F(\mathbf{w})$. -/
@[simp]
theorem topConsensusObj_const (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (w : E) :
    topConsensusObj D_kc f (fun _ ↦ w) = globalObj D_kc f w := rfl

/-- Top-layer consensus feasibility constraint requiring every intra-set model parameter vector
$\mathbf{w}_c$ to equal the global model parameter vector $\mathbf{w}$. -/
def IsTopConsensusFeasible (w : E) (W : Fin C → E) : Prop := ∀ c : Fin C, W c = w

/-- Definitional expansion of `IsTopConsensusFeasible`. -/
theorem isTopConsensusFeasible_def (w : E) (W : Fin C → E) :
    IsTopConsensusFeasible w W = (∀ c : Fin C, W c = w) := rfl

/-- Pointwise characterization of `IsTopConsensusFeasible`. -/
@[simp, grind =]
theorem isTopConsensusFeasible_iff (w : E) (W : Fin C → E) :
    IsTopConsensusFeasible w W ↔ ∀ c : Fin C, W c = w := Iff.rfl

/-- The constant family $c \mapsto \mathbf{w}$ satisfies the top-layer consensus constraint. -/
theorem isTopConsensusFeasible_const (w : E) :
    IsTopConsensusFeasible w (fun _ : Fin C ↦ w) := fun _ ↦ rfl

/-- On any feasible pair $(\mathbf{w}, \mathbf{W})$ with $\mathbf{w}_c = \mathbf{w}$ for all $c$,
the top-layer consensus objective equals the global objective $F(\mathbf{w})$. -/
theorem topConsensusObj_of_feasible (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) {w : E} {W : Fin C → E}
    (h : IsTopConsensusFeasible w W) : topConsensusObj D_kc f W = globalObj D_kc f w := by
  rw [funext h, topConsensusObj_const]

/-- A pair $(\mathbf{w}^*, \mathbf{W}^*)$ is an optimal solution of the top-layer consensus problem
if it is consensus-feasible and minimizes `topConsensusObj` over all feasible pairs. -/
def IsTopConsensusSolution (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (wStar : E) (WStar : Fin C → E) : Prop :=
  IsTopConsensusFeasible wStar WStar ∧
    ∀ (w : E) (W : Fin C → E),
      IsTopConsensusFeasible w W → topConsensusObj D_kc f WStar ≤ topConsensusObj D_kc f W

/-- Definitional expansion of `IsTopConsensusSolution`. -/
theorem isTopConsensusSolution_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (wStar : E) (WStar : Fin C → E) :
    IsTopConsensusSolution D_kc f wStar WStar =
      (IsTopConsensusFeasible wStar WStar ∧ ∀ (w : E) (W : Fin C → E),
        IsTopConsensusFeasible w W → topConsensusObj D_kc f WStar ≤ topConsensusObj D_kc f W) := rfl

/-- Logical characterization of `IsTopConsensusSolution`. -/
@[simp, grind =]
theorem isTopConsensusSolution_iff (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (wStar : E) (WStar : Fin C → E) :
    IsTopConsensusSolution D_kc f wStar WStar ↔
      IsTopConsensusFeasible wStar WStar ∧ ∀ (w : E) (W : Fin C → E),
        IsTopConsensusFeasible w W → topConsensusObj D_kc f WStar ≤ topConsensusObj D_kc f W :=
  Iff.rfl

/-- Exact equivalence between the top-layer consensus reformulation and the unconstrained global
minimization problem: $(\mathbf{w}^*, \mathbf{W}^*)$ solves the top-layer consensus problem if and
only if $\mathbf{w}^*_c = \mathbf{w}^*$ for all $c$ and $\mathbf{w}^*$ minimizes $F$. -/
theorem isTopConsensusSolution_iff_isGlobalMinimizer (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (wStar : E) (WStar : Fin C → E) :
    IsTopConsensusSolution D_kc f wStar WStar ↔
      (∀ c : Fin C, WStar c = wStar) ∧ IsGlobalMinimizer D_kc f wStar := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    refine ⟨hfeas, fun w ↦ ?_⟩
    have hle := hmin w (fun _ ↦ w) (isTopConsensusFeasible_const w)
    rwa [topConsensusObj_of_feasible D_kc f hfeas, topConsensusObj_const] at hle
  · rintro ⟨hfeas, hmin⟩
    refine ⟨hfeas, fun w W hW ↦ ?_⟩
    rw [topConsensusObj_of_feasible D_kc f hfeas, topConsensusObj_of_feasible D_kc f hW]
    exact hmin w

/-! ### Section IV, Step 1: Augmented Lagrangians and Cloud Aggregation -/

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The local client surrogate function
$\tilde{f}_{kc}(\mathbf{w}_c, \mathbf{w}, \boldsymbol{\pi}_c) = f_{kc}(\mathbf{w}_c) +
\frac{D}{D_{kc} N_c} \langle \mathbf{w}_c - \mathbf{w}, \boldsymbol{\pi}_c \rangle +
\frac{\sigma_c}{2} \frac{D}{D_{kc} N_c} \|\mathbf{w}_c - \mathbf{w}\|^2$ for client $k \in
\mathcal{V}^c$ in `HierFADMM`. -/
noncomputable def tildeF (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (c : Fin C) (k : Fin (N c))
    (w_c w π_c : E) : ℝ :=
  f c k w_c + (totalSize D_kc / (D_kc c k * (N c : ℝ))) * ⟪w_c - w, π_c⟫ +
    (σ c / 2) * (totalSize D_kc / (D_kc c k * (N c : ℝ))) * ‖w_c - w‖ ^ 2

/-- Definitional expansion of `tildeF`. -/
theorem tildeF_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (c : Fin C) (k : Fin (N c))
    (w_c w π_c : E) :
    tildeF D_kc f σ c k w_c w π_c =
      f c k w_c + (totalSize D_kc / (D_kc c k * (N c : ℝ))) * ⟪w_c - w, π_c⟫ +
        (σ c / 2) * (totalSize D_kc / (D_kc c k * (N c : ℝ))) * ‖w_c - w‖ ^ 2 := rfl

/-- When $\mathbf{w}_c = \mathbf{w}$, the surrogate $\tilde{f}_{kc}(\mathbf{w}, \mathbf{w},
\boldsymbol{\pi}_c)$ reduces to $f_{kc}(\mathbf{w})$. -/
@[simp]
theorem tildeF_self (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (c : Fin C) (k : Fin (N c))
    (w π_c : E) : tildeF D_kc f σ c k w w π_c = f c k w := by
  simp [tildeF_def]

/-- The intra-set augmented Lagrangian function
$\mathcal{L}_c(\mathbf{w}, \mathbf{w}_c, \boldsymbol{\pi}_c) = \frac{D_c}{D} F_c(\mathbf{w}_c) +
\langle \mathbf{w}_c - \mathbf{w}, \boldsymbol{\pi}_c \rangle +
\frac{\sigma_c}{2} \|\mathbf{w}_c - \mathbf{w}\|^2$ associated with edge server $c$. -/
noncomputable def intraSetAugLagrangian (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (c : Fin C) (w w_c π_c : E) : ℝ :=
  (clusterSize D_kc c / totalSize D_kc) * intraSetObj D_kc f c w_c +
    ⟪w_c - w, π_c⟫ + (σ c / 2) * ‖w_c - w‖ ^ 2

/-- Definitional expansion of `intraSetAugLagrangian`. -/
theorem intraSetAugLagrangian_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (c : Fin C) (w w_c π_c : E) :
    intraSetAugLagrangian D_kc f σ c w w_c π_c =
      (clusterSize D_kc c / totalSize D_kc) * intraSetObj D_kc f c w_c +
        ⟪w_c - w, π_c⟫ + (σ c / 2) * ‖w_c - w‖ ^ 2 := rfl

/-- On the consensus diagonal $\mathbf{w}_c = \mathbf{w}$, the intra-set augmented Lagrangian
reduces to $\frac{D_c}{D} F_c(\mathbf{w})$. -/
@[simp]
theorem intraSetAugLagrangian_self (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (c : Fin C) (w π_c : E) :
    intraSetAugLagrangian D_kc f σ c w w π_c =
      (clusterSize D_kc c / totalSize D_kc) * intraSetObj D_kc f c w := by
  simp [intraSetAugLagrangian_def]

/-- First algebraic decomposition of $\mathcal{L}_c(\mathbf{w}, \mathbf{w}_c, \boldsymbol{\pi}_c)$
expanding $F_c(\mathbf{w}_c)$ as $\sum_{k=1}^{N_c} \frac{D_{kc}}{D_c} f_{kc}(\mathbf{w}_c)$. -/
theorem intraSetAugLagrangian_eq_sum_f (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (c : Fin C) (w w_c π_c : E) :
    intraSetAugLagrangian D_kc f σ c w w_c π_c =
      (clusterSize D_kc c / totalSize D_kc) *
        (∑ k : Fin (N c), (D_kc c k / clusterSize D_kc c) * f c k w_c) +
        ⟪w_c - w, π_c⟫ + (σ c / 2) * ‖w_c - w‖ ^ 2 := rfl

/-- Second algebraic decomposition of $\mathcal{L}_c(\mathbf{w}, \mathbf{w}_c, \boldsymbol{\pi}_c)$
distributing the dual and quadratic penalty terms uniformly across the $N_c$ clients. -/
theorem intraSetAugLagrangian_eq_sum_expanded (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (c : Fin C)
    (hN : 0 < N c) (hDc : clusterSize D_kc c ≠ 0) (hD : totalSize D_kc ≠ 0) (w w_c π_c : E) :
    intraSetAugLagrangian D_kc f σ c w w_c π_c =
      (clusterSize D_kc c / totalSize D_kc) *
        ∑ k : Fin (N c),
          ((D_kc c k / clusterSize D_kc c) * f c k w_c +
            (totalSize D_kc / (clusterSize D_kc c * (N c : ℝ))) * ⟪w_c - w, π_c⟫ +
            (σ c / 2) * (totalSize D_kc / (clusterSize D_kc c * (N c : ℝ))) * ‖w_c - w‖ ^ 2) := by
  have hNR : (N c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
    intraSetAugLagrangian_def, intraSetObj_def, mul_add, mul_add]
  congr 1; · congr 1; field_simp
  · field_simp

/-- Third algebraic decomposition of $\mathcal{L}_c(\mathbf{w}, \mathbf{w}_c, \boldsymbol{\pi}_c)$
expressing it as a dataset-weighted sum of client surrogates $\tilde{f}_{kc}$. -/
theorem intraSetAugLagrangian_eq_sum_tildeF (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (c : Fin C)
    (hN : 0 < N c) (hDkc : ∀ k : Fin (N c), D_kc c k ≠ 0)
    (hDc : clusterSize D_kc c ≠ 0) (hD : totalSize D_kc ≠ 0) (w w_c π_c : E) :
    intraSetAugLagrangian D_kc f σ c w w_c π_c =
      (clusterSize D_kc c / totalSize D_kc) *
        ∑ k : Fin (N c), (D_kc c k / clusterSize D_kc c) * tildeF D_kc f σ c k w_c w π_c := by
  have hNR : (N c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [intraSetAugLagrangian_eq_sum_expanded D_kc f σ c hN hDc hD w w_c π_c]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : D_kc c k ≠ 0 := hDkc k; rw [tildeF_def]; field_simp

/-- The global augmented Lagrangian function
$\mathcal{L}(\mathbf{w}, \mathbf{W}, \boldsymbol{\Pi}) = \sum_{c=1}^{C}
\mathcal{L}_c(\mathbf{w}, \mathbf{w}_c, \boldsymbol{\pi}_c)$ of the top-layer consensus problem. -/
noncomputable def globalAugLagrangian (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (w : E) (W Pi : Fin C → E) : ℝ :=
  ∑ c : Fin C, intraSetAugLagrangian D_kc f σ c w (W c) (Pi c)

/-- Definitional expansion of `globalAugLagrangian`. -/
theorem globalAugLagrangian_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (w : E) (W Pi : Fin C → E) :
    globalAugLagrangian D_kc f σ w W Pi =
      ∑ c : Fin C, intraSetAugLagrangian D_kc f σ c w (W c) (Pi c) := rfl

/-- On a consensus-feasible tuple $c \mapsto \mathbf{w}$, the global augmented Lagrangian coincides
with the global objective $F(\mathbf{w})$. -/
@[simp]
theorem globalAugLagrangian_of_feasible (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (w : E) (Pi : Fin C → E) :
    globalAugLagrangian D_kc f σ w (fun _ ↦ w) Pi = globalObj D_kc f w := by
  simp [globalAugLagrangian_def, globalObj_def]

/-- Step 1 of `HierFADMM` and `HierF2ADMM` (privacy-preserving cloud aggregation):
$\mathbf{w}^{t+1} = \frac{1}{\sum_{c=1}^{C} \sigma_c} \sum_{c=1}^{C}
(\sigma_c \mathbf{w}_c^t + \boldsymbol{\pi}_c^t)$. -/
noncomputable def hierFADMMCloudAgg (σ : Fin C → ℝ) (W Pi : Fin C → E) : E :=
  (1 / ∑ c : Fin C, σ c) • ∑ c : Fin C, (σ c • W c + Pi c)

/-- Definitional expansion of `hierFADMMCloudAgg`. -/
theorem hierFADMMCloudAgg_def (σ : Fin C → ℝ) (W Pi : Fin C → E) :
    hierFADMMCloudAgg σ W Pi = (1 / ∑ c : Fin C, σ c) • ∑ c : Fin C, (σ c • W c + Pi c) := rfl

/-- If $C > 0$ and $\sigma_c > 0$ for all $c$, then $\sum_{c=1}^{C} \sigma_c > 0$. -/
theorem sum_sigma_pos (σ : Fin C → ℝ) (hC : 0 < C) (hσ : ∀ c : Fin C, 0 < σ c) :
    0 < ∑ c : Fin C, σ c := by
  have : Nonempty (Fin C) := Fin.pos_iff_nonempty.mp hC
  exact Finset.sum_pos (fun c _ ↦ hσ c) Finset.univ_nonempty

/-- If $C > 0$ and $\sigma_c > 0$ for all $c$, then $\sum_{c=1}^{C} \sigma_c \neq 0$. -/
theorem sum_sigma_ne_zero (σ : Fin C → ℝ) (hC : 0 < C) (hσ : ∀ c : Fin C, 0 < σ c) :
    ∑ c : Fin C, σ c ≠ 0 := (sum_sigma_pos σ hC hσ).ne'

/-- Stationarity cancellation identity for `hierFADMMCloudAgg`: when $\sum_{c=1}^{C} \sigma_c \neq
0$, $\sum_{c=1}^{C} (\sigma_c (\bar{\mathbf{w}} - \mathbf{w}_c) - \boldsymbol{\pi}_c) =
\mathbf{0}$ for $\bar{\mathbf{w}} = \mathrm{hierFADMMCloudAgg}(\sigma, \mathbf{W},
\boldsymbol{\Pi})$. -/
theorem sum_sigma_smul_sub_add_pi_eq_zero (σ : Fin C → ℝ)
    (hσ : ∑ c : Fin C, σ c ≠ 0) (W Pi : Fin C → E) :
    ∑ c : Fin C, (σ c • (hierFADMMCloudAgg σ W Pi - W c) - Pi c) = 0 := by
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul,
    hierFADMMCloudAgg_def, smul_smul, mul_one_div_cancel hσ, one_smul,
    Finset.sum_add_distrib, sub_sub, sub_self]

/-- Dual sign form of `sum_sigma_smul_sub_add_pi_eq_zero`: when $\sum_{c=1}^{C} \sigma_c \neq 0$,
$\sum_{c=1}^{C} (\boldsymbol{\pi}_c + \sigma_c (\mathbf{w}_c -
\mathrm{hierFADMMCloudAgg}(\sigma, \mathbf{W}, \boldsymbol{\Pi}))) = \mathbf{0}$. -/
theorem sum_pi_add_sigma_smul_sub_eq_zero (σ : Fin C → ℝ)
    (hσ : ∑ c : Fin C, σ c ≠ 0) (W Pi : Fin C → E) :
    ∑ c : Fin C, (Pi c + σ c • (W c - hierFADMMCloudAgg σ W Pi)) = 0 := by
  have hneg : (∑ c : Fin C, (Pi c + σ c • (W c - hierFADMMCloudAgg σ W Pi))) =
      -∑ c : Fin C, (σ c • (hierFADMMCloudAgg σ W Pi - W c) - Pi c) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [smul_sub]; abel
  rw [hneg, sum_sigma_smul_sub_add_pi_eq_zero σ hσ W Pi, neg_zero]

/-- Completing-the-square identity for the global augmented Lagrangian $\mathcal{L}(\mathbf{w},
\mathbf{W}, \boldsymbol{\Pi})$ around `hierFADMMCloudAgg σ W Pi`. -/
theorem globalAugLagrangian_sub_cloudAgg (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ)
    (hσ : ∑ c : Fin C, σ c ≠ 0) (W Pi : Fin C → E) (w : E) :
    globalAugLagrangian D_kc f σ w W Pi -
        globalAugLagrangian D_kc f σ (hierFADMMCloudAgg σ W Pi) W Pi =
      ((∑ c : Fin C, σ c) / 2) * ‖w - hierFADMMCloudAgg σ W Pi‖ ^ 2 := by
  set wBar := hierFADMMCloudAgg σ W Pi
  rw [globalAugLagrangian_def, globalAugLagrangian_def, ← Finset.sum_sub_distrib]
  have hterm : ∀ c : Fin C,
      intraSetAugLagrangian D_kc f σ c w (W c) (Pi c) -
          intraSetAugLagrangian D_kc f σ c wBar (W c) (Pi c) =
        (σ c / 2) * ‖w - wBar‖ ^ 2 + ⟪w - wBar, σ c • (wBar - W c) - Pi c⟫ := by
    intro c
    rw [intraSetAugLagrangian_def, intraSetAugLagrangian_def]
    have hsub : W c - w = (W c - wBar) - (w - wBar) := by abel
    have hnorm : ‖W c - w‖ ^ 2 =
        ‖W c - wBar‖ ^ 2 - 2 * ⟪W c - wBar, w - wBar⟫ + ‖w - wBar‖ ^ 2 := by
      rw [hsub, norm_sub_sq_real]
    have h1 : ⟪W c - w, Pi c⟫ - ⟪W c - wBar, Pi c⟫ = -⟪w - wBar, Pi c⟫ := by
      rw [← inner_sub_left, hsub, sub_sub_cancel_left, inner_neg_left]
    have h2 : ⟪w - wBar, σ c • (wBar - W c) - Pi c⟫ =
        -σ c * ⟪W c - wBar, w - wBar⟫ - ⟪w - wBar, Pi c⟫ := by
      rw [inner_sub_right, real_inner_smul_right, ← neg_sub (W c) wBar,
        inner_neg_right, real_inner_comm (W c - wBar) (w - wBar)]; ring
    rw [hnorm, h2]; linarith [h1]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← inner_sum,
    sum_sigma_smul_sub_add_pi_eq_zero σ hσ W Pi, inner_zero_right, add_zero]

/-- Under positive penalty parameters $\sigma_c > 0$ ($C > 0$), `hierFADMMCloudAgg σ W Pi` is the
unique global minimizer of $\mathbf{w} \mapsto \mathcal{L}(\mathbf{w}, \mathbf{W},
\boldsymbol{\Pi})$ in the first step of `HierFADMM`. -/
theorem isMin_globalAugLagrangian_iff_eq_hierFADMMCloudAgg
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ)
    (σ : Fin C → ℝ) (hC : 0 < C) (hσ : ∀ c : Fin C, 0 < σ c) (W Pi : Fin C → E) (wStar : E) :
    (∀ w : E, globalAugLagrangian D_kc f σ wStar W Pi ≤ globalAugLagrangian D_kc f σ w W Pi) ↔
      wStar = hierFADMMCloudAgg σ W Pi := by
  have hsum_pos : 0 < ∑ c : Fin C, σ c := sum_sigma_pos σ hC hσ
  have hsum_ne : ∑ c : Fin C, σ c ≠ 0 := hsum_pos.ne'
  constructor
  · intro hmin
    have hle := hmin (hierFADMMCloudAgg σ W Pi)
    have hdiff := globalAugLagrangian_sub_cloudAgg D_kc f σ hsum_ne W Pi wStar
    have hnonpos : ((∑ c : Fin C, σ c) / 2) * ‖wStar - hierFADMMCloudAgg σ W Pi‖ ^ 2 ≤ 0 := by
      linarith
    have hsq := nonpos_of_mul_nonpos_right hnonpos (half_pos hsum_pos)
    have hnorm := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · rintro rfl w
    have hdiff := globalAugLagrangian_sub_cloudAgg D_kc f σ hsum_ne W Pi w
    have hnonneg : 0 ≤ ((∑ c : Fin C, σ c) / 2) * ‖w - hierFADMMCloudAgg σ W Pi‖ ^ 2 :=
      mul_nonneg (half_pos hsum_pos).le (sq_nonneg _)
    linarith

/-! ### Fréchet Calculus Helpers and Cloud Stationarity -/

section CloudCalculus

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

private theorem hasGradientAt_intraSetAugLagrangian_w
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ)
    (σ : Fin C → ℝ) (c : Fin C) (w w_c π_c : E) :
    HasGradientAt (fun v ↦ intraSetAugLagrangian D_kc f σ c v w_c π_c)
      (σ c • (w - w_c) - π_c) w := by
  have h1 : HasGradientAt
      (fun _ : E ↦ (clusterSize D_kc c / totalSize D_kc) * intraSetObj D_kc f c w_c) 0 w :=
    hasGradientAt_const _ _
  have h2 : HasGradientAt (fun v : E ↦ ⟪w_c - v, π_c⟫) (-π_c) w :=
    hasGradientAt_inner_sub_right w_c π_c w
  have h3 : HasGradientAt (fun v : E ↦ (σ c / 2) * ‖w_c - v‖ ^ 2) (σ c • (w - w_c)) w := by
    simp_rw [norm_sub_rev w_c]
    exact hasGradientAt_half_mul_norm_sub_sq (σ c) w_c w
  have h123 : HasGradientAt (fun v ↦ intraSetAugLagrangian D_kc f σ c v w_c π_c)
      (0 + -π_c + σ c • (w - w_c)) w :=
    hasGradientAt_add (hasGradientAt_add h1 h2) h3
  have heq : (0 : E) + -π_c + σ c • (w - w_c) = σ c • (w - w_c) - π_c := by abel
  rwa [heq] at h123

/-- The global augmented Lagrangian $\mathbf{w} \mapsto \mathcal{L}(\mathbf{w}, \mathbf{W},
\boldsymbol{\Pi})$ has Fréchet gradient $\sum_{c=1}^{C} (\sigma_c (\mathbf{w} - \mathbf{w}_c) -
\boldsymbol{\pi}_c)$ with respect to $\mathbf{w}$. -/
theorem hasGradientAt_globalAugLagrangian_w (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (w : E) (W Pi : Fin C → E) :
    HasGradientAt (fun v ↦ globalAugLagrangian D_kc f σ v W Pi)
      (∑ c : Fin C, (σ c • (w - W c) - Pi c)) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt (fun v ↦ globalAugLagrangian D_kc f σ v W Pi)
      (∑ c : Fin C, toDual ℝ E (σ c • (w - W c) - Pi c)) w :=
    HasFDerivAt.fun_sum fun c _ ↦
      (hasGradientAt_intraSetAugLagrangian_w D_kc f σ c w (W c) (Pi c)).hasFDerivAt
  simpa only [map_sum] using hsum

/-- Explicit formula for the Fréchet gradient of $\mathcal{L}(\mathbf{w}, \mathbf{W},
\boldsymbol{\Pi})$ with respect to $\mathbf{w}$. -/
theorem gradient_globalAugLagrangian_w (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (w : E) (W Pi : Fin C → E) :
    gradient (fun v ↦ globalAugLagrangian D_kc f σ v W Pi) w =
      ∑ c : Fin C, (σ c • (w - W c) - Pi c) :=
  (hasGradientAt_globalAugLagrangian_w D_kc f σ w W Pi).gradient

/-- First-order stationarity derivation of cloud aggregation: when $\sum_{c=1}^{C} \sigma_c \neq 0$,
equating the Fréchet gradient of $\mathcal{L}(\mathbf{w}, \mathbf{W}, \boldsymbol{\Pi})$ with
respect to $\mathbf{w}$ to zero yields $\mathbf{w}^* =
\mathrm{hierFADMMCloudAgg}(\sigma, \mathbf{W}, \boldsymbol{\Pi})$. -/
theorem gradient_globalAugLagrangian_w_eq_zero_iff (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ)
    (hσ : ∑ c : Fin C, σ c ≠ 0) (W Pi : Fin C → E) (wStar : E) :
    gradient (fun v ↦ globalAugLagrangian D_kc f σ v W Pi) wStar = 0 ↔
      wStar = hierFADMMCloudAgg σ W Pi := by
  rw [gradient_globalAugLagrangian_w]
  have hexpand :
      (∑ c : Fin C, (σ c • (wStar - W c) - Pi c)) =
        (∑ c : Fin C, σ c) • wStar - ∑ c : Fin C, (σ c • W c + Pi c) := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul,
      Finset.sum_add_distrib, sub_sub]
  rw [hexpand, sub_eq_zero, hierFADMMCloudAgg_def]
  constructor
  · intro h
    calc
      wStar = (1 / ∑ c : Fin C, σ c) • ((∑ c : Fin C, σ c) • wStar) := by
        rw [smul_smul, one_div_mul_cancel hσ, one_smul]
      _ = (1 / ∑ c : Fin C, σ c) • ∑ c : Fin C, (σ c • W c + Pi c) := by rw [h]
  · rintro rfl
    rw [smul_smul, mul_one_div_cancel hσ, one_smul]

end CloudCalculus

/-! ### Section IV, Steps 2 & 3 and Algorithm 1 (`HierFADMM`) -/

/-- The lower-layer consensus objective $\sum_{k=1}^{N_c} \frac{D_{kc}}{D_c}
\tilde{f}_{kc}(\mathbf{w}_{kc}, \mathbf{w}, \boldsymbol{\pi}_c)$ at edge server $c$ evaluated on a
tuple of client parameter vectors $\mathbf{W}_c = \{\mathbf{w}_{1c}, \dots,
\mathbf{w}_{N_c c}\}$. -/
noncomputable def lowerConsensusObj (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (c : Fin C)
    (w π_c : E) (W_c : Fin (N c) → E) : ℝ :=
  ∑ k : Fin (N c), (D_kc c k / clusterSize D_kc c) * tildeF D_kc f σ c k (W_c k) w π_c

/-- Definitional expansion of `lowerConsensusObj`. -/
theorem lowerConsensusObj_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (c : Fin C)
    (w π_c : E) (W_c : Fin (N c) → E) :
    lowerConsensusObj D_kc f σ c w π_c W_c =
      ∑ k : Fin (N c), (D_kc c k / clusterSize D_kc c) * tildeF D_kc f σ c k (W_c k) w π_c := rfl

/-- Under lower-layer consensus $\mathbf{w}_{kc} = \mathbf{w}_c$ for all $k \in \mathcal{V}^c$,
$\mathcal{L}_c(\mathbf{w}, \mathbf{w}_c, \boldsymbol{\pi}_c)$ equals $\frac{D_c}{D}$ times
`lowerConsensusObj` evaluated on $k \mapsto \mathbf{w}_c$. -/
theorem intraSetAugLagrangian_eq_mul_lowerConsensusObj_const
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ)
    (σ : Fin C → ℝ) (c : Fin C) (hN : 0 < N c) (hDkc : ∀ k : Fin (N c), D_kc c k ≠ 0)
    (hDc : clusterSize D_kc c ≠ 0) (hD : totalSize D_kc ≠ 0) (w w_c π_c : E) :
    intraSetAugLagrangian D_kc f σ c w w_c π_c =
      (clusterSize D_kc c / totalSize D_kc) *
        lowerConsensusObj D_kc f σ c w π_c (fun _ ↦ w_c) :=
  intraSetAugLagrangian_eq_sum_tildeF D_kc f σ c hN hDkc hDc hD w w_c π_c

/-- Equivalence between the second subproblem of top-layer ADMM (minimizing $\mathcal{L}_c$) and
the lower-layer consensus minimization problem at cluster $c$. -/
theorem isMin_lowerConsensusObj_const_iff_isMin_intraSetAugLagrangian
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ)
    (σ : Fin C → ℝ) (c : Fin C) (hN : 0 < N c)
    (hD : ∀ c' : Fin C, ∀ k' : Fin (N c'), 0 < D_kc c' k') (w π_c w_cStar : E) :
    (∀ w_c : E, lowerConsensusObj D_kc f σ c w π_c (fun _ ↦ w_cStar) ≤
      lowerConsensusObj D_kc f σ c w π_c (fun _ ↦ w_c)) ↔
      (∀ w_c : E, intraSetAugLagrangian D_kc f σ c w w_cStar π_c ≤
        intraSetAugLagrangian D_kc f σ c w w_c π_c) := by
  have hDc_pos : 0 < clusterSize D_kc c := clusterSize_pos D_kc c hN (hD c)
  have htot_pos : 0 < totalSize D_kc :=
    Finset.sum_pos' (fun c' _ ↦ clusterSize_nonneg D_kc c' fun k' ↦ (hD c' k').le)
      ⟨c, Finset.mem_univ c, hDc_pos⟩
  have hDkc_ne : ∀ k : Fin (N c), D_kc c k ≠ 0 := fun k ↦ (hD c k).ne'
  simp_rw [intraSetAugLagrangian_eq_mul_lowerConsensusObj_const D_kc f σ c hN hDkc_ne
    hDc_pos.ne' htot_pos.ne', mul_le_mul_iff_right₀ (div_pos hDc_pos htot_pos)]

/-- Step 3 of `HierFADMM` and `HierF2ADMM` (top-layer dual multiplier update at cluster $c$):
$\boldsymbol{\pi}_c^{t+1} = \boldsymbol{\pi}_c^t + \sigma_c (\mathbf{w}_c^{t+1} -
\mathbf{w}^{t+1})$. -/
noncomputable def hierFADMMDualUpdate (σ : Fin C → ℝ) (c : Fin C) (w w_c π_c : E) : E :=
  π_c + σ c • (w_c - w)

/-- Definitional expansion of `hierFADMMDualUpdate`. -/
theorem hierFADMMDualUpdate_def (σ : Fin C → ℝ) (c : Fin C) (w w_c π_c : E) :
    hierFADMMDualUpdate σ c w w_c π_c = π_c + σ c • (w_c - w) := rfl

/-- Dual multiplier sum identity after cloud aggregation: when $\sum_{c=1}^{C} \sigma_c \neq 0$ and
$\mathbf{w}^{t+1} = \mathrm{hierFADMMCloudAgg}(\sigma, \mathbf{W}^t, \boldsymbol{\Pi}^t)$,
$\sum_{c=1}^{C} \boldsymbol{\pi}_c^{t+1} = \sum_{c=1}^{C} \sigma_c (\mathbf{w}_c^{t+1} -
\mathbf{w}_c^t)$. -/
theorem sum_hierFADMMDualUpdate_eq_sum_sigma_smul_sub (σ : Fin C → ℝ)
    (hσ : ∑ c : Fin C, σ c ≠ 0) (W WNext Pi : Fin C → E) :
    ∑ c : Fin C, hierFADMMDualUpdate σ c (hierFADMMCloudAgg σ W Pi) (WNext c) (Pi c) =
      ∑ c : Fin C, σ c • (WNext c - W c) := by
  have hsplit : ∀ c : Fin C,
      hierFADMMDualUpdate σ c (hierFADMMCloudAgg σ W Pi) (WNext c) (Pi c) =
        (Pi c + σ c • (W c - hierFADMMCloudAgg σ W Pi)) + σ c • (WNext c - W c) := by
    intro c
    rw [hierFADMMDualUpdate_def, add_assoc, ← smul_add, sub_add_sub_cancel']
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, sum_pi_add_sigma_smul_sub_eq_zero σ hσ W Pi, zero_add]

section HierFADMMUpdates

variable [CompleteSpace E]

/-- If $f_{kc}$ has Fréchet gradient $g$ at $\mathbf{u}$, then $\mathbf{v} \mapsto
\tilde{f}_{kc}(\mathbf{v}, \mathbf{w}, \boldsymbol{\pi}_c)$ has Fréchet gradient
$g + \frac{D}{D_{kc} N_c} \boldsymbol{\pi}_c + \sigma_c \frac{D}{D_{kc} N_c} (\mathbf{u} -
\mathbf{w})$ at $\mathbf{u}$. -/
theorem hasGradientAt_tildeF (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (c : Fin C) (k : Fin (N c))
    (w π_c u g : E) (hf : HasGradientAt (f c k) g u) :
    HasGradientAt (fun v ↦ tildeF D_kc f σ c k v w π_c)
      (g + (totalSize D_kc / (D_kc c k * (N c : ℝ))) • π_c +
        (σ c * (totalSize D_kc / (D_kc c k * (N c : ℝ)))) • (u - w)) u := by
  set α : ℝ := totalSize D_kc / (D_kc c k * (N c : ℝ))
  have h2 := hasGradientAt_const_mul α (hasGradientAt_inner_sub_left w π_c u)
  have h3 : HasGradientAt (fun v : E ↦ (σ c / 2) * α * ‖v - w‖ ^ 2)
      ((σ c * α) • (u - w)) u := by
    have hrew : (fun v : E ↦ (σ c / 2) * α * ‖v - w‖ ^ 2) =
        fun v : E ↦ ((σ c * α) / 2) * ‖v - w‖ ^ 2 := by ext v; ring
    rw [hrew]
    exact hasGradientAt_half_mul_norm_sub_sq (σ c * α) w u
  exact hasGradientAt_add (hasGradientAt_add hf h2) h3

/-- Explicit formula for the Fréchet gradient of $\mathbf{v} \mapsto
\tilde{f}_{kc}(\mathbf{v}, \mathbf{w}, \boldsymbol{\pi}_c)$ at $\mathbf{u}$. -/
theorem gradient_tildeF (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (c : Fin C) (k : Fin (N c))
    (w π_c u : E) (hf : DifferentiableAt ℝ (f c k) u) :
    gradient (fun v ↦ tildeF D_kc f σ c k v w π_c) u =
      gradient (f c k) u + (totalSize D_kc / (D_kc c k * (N c : ℝ))) • π_c +
        (σ c * (totalSize D_kc / (D_kc c k * (N c : ℝ)))) • (u - w) :=
  (hasGradientAt_tildeF D_kc f σ c k w π_c u (gradient (f c k) u) hf.hasGradientAt).gradient

/-- One local gradient descent step at client $k \in \mathcal{V}^c$ in `HierFADMM`:
$\mathbf{w}_{kc}^{l+1,i,t+1} = \mathbf{w}_{kc}^{l,i,t+1} - \mu \bigl(\nabla
f_{kc}(\mathbf{w}_{kc}^{l,i,t+1}) + \frac{D}{D_{kc} N_c} \boldsymbol{\pi}_c^t +
\sigma_c \frac{D}{D_{kc} N_c} (\mathbf{w}_{kc}^{l,i,t+1} - \mathbf{w}^{t+1})\bigr)$. -/
noncomputable def hierFADMMLocalStep (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (μ : ℝ)
    (c : Fin C) (k : Fin (N c)) (w π_c u : E) : E :=
  u - μ • (gradient (f c k) u + (totalSize D_kc / (D_kc c k * (N c : ℝ))) • π_c +
    (σ c * (totalSize D_kc / (D_kc c k * (N c : ℝ)))) • (u - w))

/-- Definitional expansion of `hierFADMMLocalStep`. -/
theorem hierFADMMLocalStep_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (μ : ℝ)
    (c : Fin C) (k : Fin (N c)) (w π_c u : E) :
    hierFADMMLocalStep D_kc f σ μ c k w π_c u =
      u - μ • (gradient (f c k) u + (totalSize D_kc / (D_kc c k * (N c : ℝ))) • π_c +
        (σ c * (totalSize D_kc / (D_kc c k * (N c : ℝ)))) • (u - w)) := rfl

/-- When $f_{kc}$ is differentiable at $\mathbf{u}$, `hierFADMMLocalStep` equals gradient descent
$\mathbf{u} - \mu \nabla \tilde{f}_{kc}(\mathbf{u}, \mathbf{w}, \boldsymbol{\pi}_c)$ on
$\tilde{f}_{kc}$. -/
theorem hierFADMMLocalStep_eq_sub_gradient_tildeF (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (μ : ℝ)
    (c : Fin C) (k : Fin (N c)) (w π_c u : E) (hf : DifferentiableAt ℝ (f c k) u) :
    hierFADMMLocalStep D_kc f σ μ c k w π_c u =
      u - μ • gradient (fun v ↦ tildeF D_kc f σ c k v w π_c) u := by
  rw [hierFADMMLocalStep_def, gradient_tildeF D_kc f σ c k w π_c u hf]

/-- $L$-step local gradient descent rollout at client $k \in \mathcal{V}^c$ in `HierFADMM`. -/
noncomputable def hierFADMMLocalRollout (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (μ : ℝ) (L : ℕ)
    (c : Fin C) (k : Fin (N c)) (w π_c u : E) : E :=
  (hierFADMMLocalStep D_kc f σ μ c k w π_c)^[L] u

/-- Definitional expansion of `hierFADMMLocalRollout`. -/
theorem hierFADMMLocalRollout_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (μ : ℝ) (L : ℕ)
    (c : Fin C) (k : Fin (N c)) (w π_c u : E) :
    hierFADMMLocalRollout D_kc f σ μ L c k w π_c u =
      (hierFADMMLocalStep D_kc f σ μ c k w π_c)^[L] u := rfl

/-- Zero local steps in `HierFADMM` leave the client parameter unchanged. -/
@[simp]
theorem hierFADMMLocalRollout_zero (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (μ : ℝ)
    (c : Fin C) (k : Fin (N c)) (w π_c u : E) :
    hierFADMMLocalRollout D_kc f σ μ 0 c k w π_c u = u := rfl

/-- $(L + 1)$ local steps in `HierFADMM` apply `hierFADMMLocalStep` after $L$ steps. -/
theorem hierFADMMLocalRollout_succ (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (μ : ℝ) (L : ℕ)
    (c : Fin C) (k : Fin (N c)) (w π_c u : E) :
    hierFADMMLocalRollout D_kc f σ μ (L + 1) c k w π_c u =
      hierFADMMLocalStep D_kc f σ μ c k w π_c
        (hierFADMMLocalRollout D_kc f σ μ L c k w π_c u) :=
  Function.iterate_succ_apply' (hierFADMMLocalStep D_kc f σ μ c k w π_c) L u

/-- A single local step ($L = 1$) in `HierFADMM` coincides with `hierFADMMLocalStep`. -/
@[simp]
theorem hierFADMMLocalRollout_one (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (μ : ℝ)
    (c : Fin C) (k : Fin (N c)) (w π_c u : E) :
    hierFADMMLocalRollout D_kc f σ μ 1 c k w π_c u =
      hierFADMMLocalStep D_kc f σ μ c k w π_c u := rfl

/-- Setting $\boldsymbol{\pi}_c^t = \mathbf{0}$ and $\sigma_c = 0$ in `hierFADMMLocalStep` recovers
the conventional `HierFed` local gradient descent update `hierFedLocalStep`. -/
theorem hierFADMMLocalStep_zero_pi_zero_sigma (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (μ : ℝ)
    (c : Fin C) (k : Fin (N c)) (hσ : σ c = 0) (w u : E) :
    hierFADMMLocalStep D_kc f σ μ c k w 0 u = hierFedLocalStep (f c k) μ u := by
  simp [hierFADMMLocalStep_def, hierFedLocalStep_def, hσ]

/-- Updating $\sigma$ at cluster $c$ to $0$ and setting $\boldsymbol{\pi}_c = \mathbf{0}$ in
`hierFADMMLocalStep` recovers `hierFedLocalStep`. -/
@[simp]
theorem hierFADMMLocalStep_update_zero_pi_zero_sigma (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (μ : ℝ)
    (c : Fin C) (k : Fin (N c)) (w u : E) :
    hierFADMMLocalStep D_kc f (Function.update σ c 0) μ c k w 0 u =
      hierFedLocalStep (f c k) μ u := by
  classical
  exact hierFADMMLocalStep_zero_pi_zero_sigma D_kc f (Function.update σ c 0) μ c k
    (Function.update_self c 0 σ) w u

/-- Setting $\boldsymbol{\pi}_c^t = \mathbf{0}$ and $\sigma_c = 0$ in the $L$-step rollout
`hierFADMMLocalRollout` recovers `hierFedLocalRollout`. -/
theorem hierFADMMLocalRollout_zero_pi_zero_sigma (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (μ : ℝ) (L : ℕ)
    (c : Fin C) (k : Fin (N c)) (hσ : σ c = 0) (w u : E) :
    hierFADMMLocalRollout D_kc f σ μ L c k w 0 u = hierFedLocalRollout (f c k) μ L u := by
  rw [hierFADMMLocalRollout_def, hierFedLocalRollout_def,
    funext (hierFADMMLocalStep_zero_pi_zero_sigma D_kc f σ μ c k hσ w)]

/-- One intra-set iteration at edge server $c$ in `HierFADMM`: every client $k \in \mathcal{V}^c$
executes $L$ steps of `hierFADMMLocalStep` starting from $\mathbf{w}_c$, and edge server $c$
aggregates the resulting local models via `hierFedEdgeAgg`. -/
noncomputable def hierFADMMIntraSetStep (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (μ : ℝ) (L : ℕ)
    (c : Fin C) (w π_c w_c : E) : E :=
  hierFedEdgeAgg D_kc c fun k ↦ hierFADMMLocalRollout D_kc f σ μ L c k w π_c w_c

/-- Definitional expansion of `hierFADMMIntraSetStep`. -/
theorem hierFADMMIntraSetStep_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (μ : ℝ) (L : ℕ)
    (c : Fin C) (w π_c w_c : E) :
    hierFADMMIntraSetStep D_kc f σ μ L c w π_c w_c =
      hierFedEdgeAgg D_kc c fun k ↦ hierFADMMLocalRollout D_kc f σ μ L c k w π_c w_c := rfl

/-- $\tau$-step intra-set rollout at edge server $c$ in `HierFADMM` starting from
$\mathbf{w}_{\mathrm{init}}$. -/
noncomputable def hierFADMMIntraSetRollout (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (μ : ℝ) (L τ : ℕ)
    (c : Fin C) (w π_c wInit : E) : E :=
  (hierFADMMIntraSetStep D_kc f σ μ L c w π_c)^[τ] wInit

/-- Definitional expansion of `hierFADMMIntraSetRollout`. -/
theorem hierFADMMIntraSetRollout_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (μ : ℝ) (L τ : ℕ)
    (c : Fin C) (w π_c wInit : E) :
    hierFADMMIntraSetRollout D_kc f σ μ L τ c w π_c wInit =
      (hierFADMMIntraSetStep D_kc f σ μ L c w π_c)^[τ] wInit := rfl

/-- Zero intra-set iterations in `HierFADMM` leave the initial model parameter unchanged. -/
@[simp]
theorem hierFADMMIntraSetRollout_zero (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (μ : ℝ) (L : ℕ)
    (c : Fin C) (w π_c wInit : E) :
    hierFADMMIntraSetRollout D_kc f σ μ L 0 c w π_c wInit = wInit := rfl

/-- $(\tau + 1)$ intra-set iterations in `HierFADMM` apply `hierFADMMIntraSetStep` after $\tau$
iterations. -/
theorem hierFADMMIntraSetRollout_succ (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (μ : ℝ) (L τ : ℕ)
    (c : Fin C) (w π_c wInit : E) :
    hierFADMMIntraSetRollout D_kc f σ μ L (τ + 1) c w π_c wInit =
      hierFADMMIntraSetStep D_kc f σ μ L c w π_c
        (hierFADMMIntraSetRollout D_kc f σ μ L τ c w π_c wInit) :=
  Function.iterate_succ_apply' (hierFADMMIntraSetStep D_kc f σ μ L c w π_c) τ wInit

/-- A single intra-set iteration ($\tau = 1$) in `HierFADMM` coincides with
`hierFADMMIntraSetStep`. -/
@[simp]
theorem hierFADMMIntraSetRollout_one (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (μ : ℝ) (L : ℕ)
    (c : Fin C) (w π_c wInit : E) :
    hierFADMMIntraSetRollout D_kc f σ μ L 1 c w π_c wInit =
      hierFADMMIntraSetStep D_kc f σ μ L c w π_c wInit := rfl

/-- Setting $\boldsymbol{\pi}_c = \mathbf{0}$ and $\sigma_c = 0$ reduces `hierFADMMIntraSetStep` to
`hierFedIntraSetStep`. -/
theorem hierFADMMIntraSetStep_zero_pi_zero_sigma (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (μ : ℝ) (L : ℕ)
    (c : Fin C) (hσ : σ c = 0) (w w_c : E) :
    hierFADMMIntraSetStep D_kc f σ μ L c w 0 w_c = hierFedIntraSetStep D_kc f μ L c w_c := by
  simp_rw [hierFADMMIntraSetStep_def, hierFedIntraSetStep_def,
    hierFADMMLocalRollout_zero_pi_zero_sigma D_kc f σ μ L c _ hσ w w_c]

/-- If each client objective $f_{kc}$ in cluster $c$ has Fréchet gradient $g_k$ at $\mathbf{w}_c$,
then $\mathbf{u} \mapsto \mathcal{L}_c(\mathbf{w}, \mathbf{u}, \boldsymbol{\pi}_c)$ has Fréchet
gradient $\frac{D_c}{D} \sum_{k=1}^{N_c} \frac{D_{kc}}{D_c} g_k + \boldsymbol{\pi}_c +
\sigma_c (\mathbf{w}_c - \mathbf{w})$ at $\mathbf{w}_c$. -/
theorem hasGradientAt_intraSetAugLagrangian_wc (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (c : Fin C)
    (w w_c π_c : E) (g : Fin (N c) → E) (hf : ∀ k : Fin (N c), HasGradientAt (f c k) (g k) w_c) :
    HasGradientAt (fun u ↦ intraSetAugLagrangian D_kc f σ c w u π_c)
      ((clusterSize D_kc c / totalSize D_kc) •
        (∑ k : Fin (N c), (D_kc c k / clusterSize D_kc c) • g k) +
        π_c + σ c • (w_c - w)) w_c :=
  hasGradientAt_add
    (hasGradientAt_add
      (hasGradientAt_const_mul (clusterSize D_kc c / totalSize D_kc)
        (hasGradientAt_intraSetObj D_kc f c w_c g hf))
      (hasGradientAt_inner_sub_left w π_c w_c))
    (hasGradientAt_half_mul_norm_sub_sq (σ c) w w_c)

/-- Explicit formula for the Fréchet gradient of $\mathbf{u} \mapsto \mathcal{L}_c(\mathbf{w},
\mathbf{u}, \boldsymbol{\pi}_c)$ at $\mathbf{w}_c$. -/
theorem gradient_intraSetAugLagrangian_wc (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (c : Fin C)
    (w w_c π_c : E) (hf : ∀ k : Fin (N c), DifferentiableAt ℝ (f c k) w_c) :
    gradient (fun u ↦ intraSetAugLagrangian D_kc f σ c w u π_c) w_c =
      (clusterSize D_kc c / totalSize D_kc) • gradient (intraSetObj D_kc f c) w_c +
        π_c + σ c • (w_c - w) := by
  have hgrad := (hasGradientAt_intraSetAugLagrangian_wc D_kc f σ c w w_c π_c
    (fun k ↦ gradient (f c k) w_c) fun k ↦ (hf k).hasGradientAt).gradient
  rw [hgrad, gradient_intraSetObj D_kc f c w_c hf]

/-- When $L = 1$, a single intra-set step of `HierFADMM` at edge server $c$ equals an exact
gradient descent step with scaled step size $\mu \frac{D}{D_c}$ on $\mathbf{u} \mapsto
\mathcal{L}_c(\mathbf{w}, \mathbf{u}, \boldsymbol{\pi}_c)$. -/
theorem hierFADMMIntraSetStep_one_eq_sub_gradient_intraSetAugLagrangian
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ)
    (σ : Fin C → ℝ) (μ : ℝ) (c : Fin C) (hN : 0 < N c)
    (hDkc : ∀ k : Fin (N c), D_kc c k ≠ 0) (hDc : clusterSize D_kc c ≠ 0)
    (hD : totalSize D_kc ≠ 0) (w π_c w_c : E)
    (hf : ∀ k : Fin (N c), DifferentiableAt ℝ (f c k) w_c) :
    hierFADMMIntraSetStep D_kc f σ μ 1 c w π_c w_c =
      w_c - (μ * (totalSize D_kc / clusterSize D_kc c)) •
        gradient (fun u ↦ intraSetAugLagrangian D_kc f σ c w u π_c) w_c := by
  have hNR : (N c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [hierFADMMIntraSetStep_def, hierFedEdgeAgg_def]
  simp_rw [hierFADMMLocalRollout_one, hierFADMMLocalStep_def]
  rw [Finset.sum_congr rfl fun k _ ↦ smul_sub (D_kc c k) w_c _,
    Finset.sum_sub_distrib, smul_sub, ← Finset.sum_smul, ← clusterSize_def,
    smul_smul, one_div_mul_cancel hDc, one_smul,
    gradient_intraSetAugLagrangian_wc D_kc f σ c w w_c π_c hf,
    gradient_intraSetObj D_kc f c w_c hf]
  congr 1
  simp_rw [smul_add, Finset.sum_add_distrib, smul_add]
  congr 1
  · congr 1
    · rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [smul_smul]
      congr 1
      field_simp
    · have hterm : ∀ k : Fin (N c),
          D_kc c k • (μ • ((totalSize D_kc / (D_kc c k * (N c : ℝ))) • π_c)) =
            (μ * (totalSize D_kc / (N c : ℝ))) • π_c := by
        intro k
        have hk : D_kc c k ≠ 0 := hDkc k
        simp only [smul_smul]
        congr 1
        field_simp
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      simp only [smul_smul]
      congr 1
      field_simp
  · have hterm : ∀ k : Fin (N c),
        D_kc c k • (μ • ((σ c * (totalSize D_kc / (D_kc c k * (N c : ℝ)))) • (w_c - w))) =
          (μ * σ c * (totalSize D_kc / (N c : ℝ))) • (w_c - w) := by
      intro k
      have hk : D_kc c k ≠ 0 := hDkc k
      simp only [smul_smul]
      congr 1
      field_simp
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    simp only [smul_smul]
    congr 1
    field_simp

/-- Full global ADMM iteration $t \mapsto t + 1$ of `HierFADMM` following the three-step ADMM
ordering $(\mathbf{W}^t, \boldsymbol{\Pi}^t) \mapsto (\mathbf{w}^{t+1}, \mathbf{W}^{t+1},
\boldsymbol{\Pi}^{t+1})$. -/
noncomputable def hierFADMMGlobalStep (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (μ : ℝ) (L τ : ℕ)
    (W Pi : Fin C → E) : E × (Fin C → E) × (Fin C → E) :=
  let wNext := hierFADMMCloudAgg σ W Pi
  let WNext := fun c ↦ hierFADMMIntraSetRollout D_kc f σ μ L τ c wNext (Pi c) wNext
  (wNext, WNext, fun c ↦ hierFADMMDualUpdate σ c wNext (WNext c) (Pi c))

/-- Definitional expansion of `hierFADMMGlobalStep`. -/
theorem hierFADMMGlobalStep_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (μ : ℝ) (L τ : ℕ) (W Pi : Fin C → E) :
    hierFADMMGlobalStep D_kc f σ μ L τ W Pi =
      let wNext := hierFADMMCloudAgg σ W Pi
      let WNext := fun c ↦ hierFADMMIntraSetRollout D_kc f σ μ L τ c wNext (Pi c) wNext
      (wNext, WNext, fun c ↦ hierFADMMDualUpdate σ c wNext (WNext c) (Pi c)) := rfl

/-- One outer loop body of the `HierFADMM` algorithm: starting from $(\mathbf{w}^t,
\boldsymbol{\Pi}^{t-1})$, each cluster $c$ performs $\tau$ intra-set iterations to compute
$\mathbf{w}_c^t$, updates $\boldsymbol{\pi}_c^t$, and the cloud server computes
$\mathbf{w}^{t+1}$ via `hierFADMMCloudAgg`. -/
noncomputable def hierFADMMAlg1Step (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (μ : ℝ) (L τ : ℕ)
    (w : E) (Pi : Fin C → E) : (Fin C → E) × (Fin C → E) × E :=
  let WNext := fun c ↦ hierFADMMIntraSetRollout D_kc f σ μ L τ c w (Pi c) w
  let PiNext := fun c ↦ hierFADMMDualUpdate σ c w (WNext c) (Pi c)
  (WNext, PiNext, hierFADMMCloudAgg σ WNext PiNext)

/-- Definitional expansion of `hierFADMMAlg1Step`. -/
theorem hierFADMMAlg1Step_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (μ : ℝ) (L τ : ℕ)
    (w : E) (Pi : Fin C → E) :
    hierFADMMAlg1Step D_kc f σ μ L τ w Pi =
      let WNext := fun c ↦ hierFADMMIntraSetRollout D_kc f σ μ L τ c w (Pi c) w
      let PiNext := fun c ↦ hierFADMMDualUpdate σ c w (WNext c) (Pi c)
      (WNext, PiNext, hierFADMMCloudAgg σ WNext PiNext) := rfl

end HierFADMMUpdates

end Papers.arxiv_2409_18796
