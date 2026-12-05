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

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Network Model, Hierarchical Objectives, and Conventional Hierarchical Federated Learning

This module formalizes the two-tier hierarchical federated learning network architecture, local and
global learning objectives, and the conventional gradient-descent-based hierarchical federated
learning algorithm (`HierFed`) from Sections II and III of Azimi-Abarghouyi, Bastianello,
Johansson, and Fodor, *Hierarchical Federated ADMM* (`arXiv:2409.18796v1`), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2409_18796.clusterSize`: Total dataset size $D_c = \sum_{k=1}^{N_c} D_{kc}$ of
  client set $\mathcal{V}^c$ at edge server $c$.
* `Papers.arxiv_2409_18796.totalSize`: Global dataset size $D = \sum_{c=1}^{C} D_c$ across all $C$
  edge servers.
* `Papers.arxiv_2409_18796.datasetCard`: Cardinality $D_{kc} = |\mathcal{D}_{kc}|$ of the finite
  local dataset $\mathcal{D}_{kc}$ at client $k \in \mathcal{V}^c$.
* `Papers.arxiv_2409_18796.clientSampleLoss`: Sample-averaged local empirical risk
  $f_{kc}(\mathbf{w}) = \frac{1}{D_{kc}} \sum_{\xi \in \mathcal{D}_{kc}} \ell(\mathbf{w}, \xi)$.
* `Papers.arxiv_2409_18796.clientIndexedLoss`: Indexed sample-averaged local empirical risk over
  $\mathrm{Fin}\,d$.
* `Papers.arxiv_2409_18796.intraSetObj`: Edge-server intra-set objective function
  $F_c(\mathbf{w}) = \sum_{k=1}^{N_c} \frac{D_{kc}}{D_c} f_{kc}(\mathbf{w})$.
* `Papers.arxiv_2409_18796.globalObj`: Cloud-level global objective function
  $F(\mathbf{w}) = \sum_{c=1}^{C} \frac{D_c}{D} F_c(\mathbf{w})$.
* `Papers.arxiv_2409_18796.IsGlobalMinimizer`: Global optimality predicate
  $\mathbf{w}^* \in \arg\min_{\mathbf{w}} F(\mathbf{w})$ and its first-order stationarity theorem
  `gradient_globalObj_eq_zero_of_isGlobalMinimizer`.
* `Papers.arxiv_2409_18796.hierFedCloudAgg`: Cloud server aggregation
  $\mathbf{w}^{t+1} = \frac{1}{D} \sum_{c=1}^{C} D_c \mathbf{w}_c^t$ and its variational
  characterization `hierFedCloudAgg_variational_identity` and
  `isMin_hierFedCloudObj_iff_eq_hierFedCloudAgg`.
* `Papers.arxiv_2409_18796.hierFedLocalStep`, `hierFedLocalRollout`: Client $L$-step local
  gradient descent update $\mathbf{w}_{kc}^{l+1,i,t+1} = \mathbf{w}_{kc}^{l,i,t+1} -
  \mu \nabla f_{kc}(\mathbf{w}_{kc}^{l,i,t+1})$.
* `Papers.arxiv_2409_18796.hierFedEdgeAgg`, `hierFedIntraSetStep`, `hierFedIntraSetRollout`,
  `hierFedGlobalStep`: Edge aggregation $\mathbf{w}_c^{i+1,t+1} = \frac{1}{D_c} \sum_{k=1}^{N_c}
  D_{kc} \mathbf{w}_{kc}^{L,i,t+1}$, $\tau$-step intra-set rollout, and full global iteration of
  `HierFed`, together with one-step gradient reduction theorems
  `hierFedIntraSetStep_one_eq_sub_gradient_intraSetObj` and
  `hierFedCloudAgg_after_one_intraSet_eq_sub_gradient_globalObj`.

## Source correspondence

* Section II, lines 221–243, Equations (1)–(4): `clusterSize`, `totalSize`, `datasetCard`,
  `clientSampleLoss`, `clientIndexedLoss`, `intraSetObj`, `globalObj`,
  `globalObj_eq_weighted_sum_clients`, `globalObj_eq_sum_samples`, `IsGlobalMinimizer`.
* Section III, lines 244–263, Equations (5)–(7): `hierFedCloudAgg`, `hierFedLocalStep`,
  `hierFedLocalRollout`, `hierFedEdgeAgg`, `hierFedIntraSetStep`, `hierFedIntraSetRollout`,
  `hierFedGlobalStep`.
-/

@[expose] public section

namespace Papers.arxiv_2409_18796

open Finset InnerProductSpace

open scoped RealInnerProductSpace Gradient

variable {C : ℕ} {N : Fin C → ℕ}
variable {E : Type*}

/-! ### Section II: Network Model and Dataset Sizes -/

/-- The total dataset size $D_c = \sum_{k=1}^{N_c} D_{kc}$ of client set $\mathcal{V}^c$ associated
with edge server $c$. -/
def clusterSize (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (c : Fin C) : ℝ :=
  ∑ k : Fin (N c), D_kc c k

/-- Definitional expansion of `clusterSize`. -/
theorem clusterSize_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (c : Fin C) :
    clusterSize D_kc c = ∑ k : Fin (N c), D_kc c k :=
  rfl

/-- The global dataset size $D = \sum_{c=1}^{C} D_c$ across all $C$ edge servers. -/
def totalSize (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) : ℝ :=
  ∑ c : Fin C, clusterSize D_kc c

/-- Definitional expansion of `totalSize`. -/
theorem totalSize_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) :
    totalSize D_kc = ∑ c : Fin C, clusterSize D_kc c :=
  rfl

/-- The global dataset size $D$ expands as the double sum $\sum_{c=1}^{C} \sum_{k=1}^{N_c} D_{kc}$
over all edge servers and their clients. -/
theorem totalSize_eq_double_sum (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) :
    totalSize D_kc = ∑ c : Fin C, ∑ k : Fin (N c), D_kc c k :=
  rfl

/-- The dataset size $D_{kc} = |\mathcal{D}_{kc}|$ induced by a family of finite sample sets
$\mathcal{D}_{kc}$. -/
def datasetCard {Ξ : Type*} (𝒟 : ∀ c : Fin C, Fin (N c) → Finset Ξ)
    (c : Fin C) (k : Fin (N c)) : ℝ :=
  ((𝒟 c k).card : ℝ)

/-- Definitional expansion of `datasetCard`. -/
theorem datasetCard_def {Ξ : Type*} (𝒟 : ∀ c : Fin C, Fin (N c) → Finset Ξ)
    (c : Fin C) (k : Fin (N c)) :
    datasetCard 𝒟 c k = ((𝒟 c k).card : ℝ) :=
  rfl

/-- Every client dataset size induced by a finite sample set is non-negative. -/
theorem datasetCard_nonneg {Ξ : Type*} (𝒟 : ∀ c : Fin C, Fin (N c) → Finset Ξ)
    (c : Fin C) (k : Fin (N c)) :
    0 ≤ datasetCard 𝒟 c k :=
  Nat.cast_nonneg _

/-- If client $(c, k)$ holds a non-empty finite sample set $\mathcal{D}_{kc}$, then its dataset
size $D_{kc} = |\mathcal{D}_{kc}|$ is strictly positive. -/
theorem datasetCard_pos {Ξ : Type*} (𝒟 : ∀ c : Fin C, Fin (N c) → Finset Ξ)
    (c : Fin C) (k : Fin (N c)) (h : (𝒟 c k).Nonempty) :
    0 < datasetCard 𝒟 c k :=
  Nat.cast_pos.mpr h.card_pos

/-- If all client dataset sizes in cluster $c$ are non-negative, then the cluster dataset size
$D_c$ is non-negative. -/
theorem clusterSize_nonneg (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (c : Fin C)
    (hD : ∀ k : Fin (N c), 0 ≤ D_kc c k) :
    0 ≤ clusterSize D_kc c :=
  Finset.sum_nonneg fun k _ ↦ hD k

/-- If all client dataset sizes across all clusters are non-negative, then the total dataset size
$D$ is non-negative. -/
theorem totalSize_nonneg (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (hD : ∀ c : Fin C, ∀ k : Fin (N c), 0 ≤ D_kc c k) :
    0 ≤ totalSize D_kc :=
  Finset.sum_nonneg fun c _ ↦ clusterSize_nonneg D_kc c (hD c)

/-- If cluster $c$ has at least one client and each client in cluster $c$ has strictly positive
dataset size, then $D_c > 0$. -/
theorem clusterSize_pos (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (c : Fin C)
    (hN : 0 < N c) (hD : ∀ k : Fin (N c), 0 < D_kc c k) :
    0 < clusterSize D_kc c := by
  have : Nonempty (Fin (N c)) := Fin.pos_iff_nonempty.mp hN
  exact Finset.sum_pos (fun k _ ↦ hD k) Finset.univ_nonempty

/-- Under positivity of $N_c$ and $D_{kc}$, the cluster dataset size $D_c$ is non-zero. -/
theorem clusterSize_ne_zero (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (c : Fin C)
    (hN : 0 < N c) (hD : ∀ k : Fin (N c), 0 < D_kc c k) :
    clusterSize D_kc c ≠ 0 :=
  (clusterSize_pos D_kc c hN hD).ne'

/-- If there is at least one cluster, every cluster has at least one client, and all client dataset
sizes are strictly positive, then the global dataset size $D$ is strictly positive. -/
theorem totalSize_pos (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (hC : 0 < C) (hN : ∀ c : Fin C, 0 < N c)
    (hD : ∀ c : Fin C, ∀ k : Fin (N c), 0 < D_kc c k) :
    0 < totalSize D_kc := by
  have : Nonempty (Fin C) := Fin.pos_iff_nonempty.mp hC
  exact Finset.sum_pos (fun c _ ↦ clusterSize_pos D_kc c (hN c) (hD c)) Finset.univ_nonempty

/-- Under positivity of $C$, $N_c$, and $D_{kc}$, the global dataset size $D$ is non-zero. -/
theorem totalSize_ne_zero (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (hC : 0 < C) (hN : ∀ c : Fin C, 0 < N c)
    (hD : ∀ c : Fin C, ∀ k : Fin (N c), 0 < D_kc c k) :
    totalSize D_kc ≠ 0 :=
  (totalSize_pos D_kc hC hN hD).ne'

/-- Within any cluster $c$ with $D_c \neq 0$, the relative client weights $D_{kc} / D_c$ sum to
$1$. -/
theorem sum_client_weight_eq_one (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (c : Fin C)
    (hDc : clusterSize D_kc c ≠ 0) :
    ∑ k : Fin (N c), D_kc c k / clusterSize D_kc c = 1 := by
  rw [← Finset.sum_div, ← clusterSize_def, div_self hDc]

/-- Across all clusters with $D \neq 0$, the relative cluster weights $D_c / D$ sum to $1$. -/
theorem sum_cluster_weight_eq_one (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (hD : totalSize D_kc ≠ 0) :
    ∑ c : Fin C, clusterSize D_kc c / totalSize D_kc = 1 := by
  rw [← Finset.sum_div, ← totalSize_def, div_self hD]

/-- Across all clusters and clients with $D \neq 0$, the global client weights $D_{kc} / D$ sum to
$1$. -/
theorem sum_global_client_weight_eq_one (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (hD : totalSize D_kc ≠ 0) :
    ∑ c : Fin C, ∑ k : Fin (N c), D_kc c k / totalSize D_kc = 1 := by
  simp_rw [← Finset.sum_div, ← clusterSize_def, ← totalSize_def, div_self hD]

/-! ### Section II: Local, Intra-Set, and Global Objective Functions -/

/-- The client local objective function
$f_{kc}(\mathbf{w}) = \frac{1}{|\mathcal{D}_{kc}|} \sum_{\xi \in \mathcal{D}_{kc}}
\ell(\mathbf{w}, \xi)$ averaging the sample-wise loss $\ell(\mathbf{w}, \xi)$ over a finite sample
set $\mathcal{D}_{kc}$. -/
noncomputable def clientSampleLoss {Ξ : Type*} (𝒟_kc : Finset Ξ) (ℓ : E → Ξ → ℝ) (w : E) : ℝ :=
  (1 / (𝒟_kc.card : ℝ)) * ∑ ξ ∈ 𝒟_kc, ℓ w ξ

/-- Definitional expansion of `clientSampleLoss`. -/
theorem clientSampleLoss_def {Ξ : Type*} (𝒟_kc : Finset Ξ) (ℓ : E → Ξ → ℝ) (w : E) :
    clientSampleLoss 𝒟_kc ℓ w = (1 / (𝒟_kc.card : ℝ)) * ∑ ξ ∈ 𝒟_kc, ℓ w ξ :=
  rfl

/-- The client local objective function $f_{kc}(\mathbf{w}) = \frac{1}{d} \sum_{j=1}^{d}
\ell(\mathbf{w}, j)$ for samples indexed by $\mathrm{Fin}\,d$. -/
noncomputable def clientIndexedLoss (d : ℕ) (ℓ : E → Fin d → ℝ) (w : E) : ℝ :=
  (1 / (d : ℝ)) * ∑ j : Fin d, ℓ w j

/-- Definitional expansion of `clientIndexedLoss`. -/
theorem clientIndexedLoss_def (d : ℕ) (ℓ : E → Fin d → ℝ) (w : E) :
    clientIndexedLoss d ℓ w = (1 / (d : ℝ)) * ∑ j : Fin d, ℓ w j :=
  rfl

/-- The intra-set objective function $F_c(\mathbf{w}) = \sum_{k=1}^{N_c} \frac{D_{kc}}{D_c}
f_{kc}(\mathbf{w})$ corresponding to client set $\mathcal{V}^c$ at edge server $c$. -/
noncomputable def intraSetObj (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (c : Fin C) (w : E) : ℝ :=
  ∑ k : Fin (N c), (D_kc c k / clusterSize D_kc c) * f c k w

/-- Definitional expansion of `intraSetObj`. -/
theorem intraSetObj_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (c : Fin C) (w : E) :
    intraSetObj D_kc f c w = ∑ k : Fin (N c), (D_kc c k / clusterSize D_kc c) * f c k w :=
  rfl

/-- The global objective function $F(\mathbf{w}) = \sum_{c=1}^{C} \frac{D_c}{D} F_c(\mathbf{w})$
aggregated at the cloud server across all $C$ edge servers. -/
noncomputable def globalObj (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (w : E) : ℝ :=
  ∑ c : Fin C, (clusterSize D_kc c / totalSize D_kc) * intraSetObj D_kc f c w

/-- Definitional expansion of `globalObj`. -/
theorem globalObj_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (w : E) :
    globalObj D_kc f w =
      ∑ c : Fin C, (clusterSize D_kc c / totalSize D_kc) * intraSetObj D_kc f c w :=
  rfl

/-- When every cluster size $D_c$ is non-zero, the hierarchical global objective $F(\mathbf{w})$
collapses to the flat global weighted sum $\frac{1}{D} \sum_{c=1}^{C} \sum_{k=1}^{N_c} D_{kc}
f_{kc}(\mathbf{w})$. -/
theorem globalObj_eq_weighted_sum_clients (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (hDc : ∀ c : Fin C, clusterSize D_kc c ≠ 0) (w : E) :
    globalObj D_kc f w =
      (1 / totalSize D_kc) * ∑ c : Fin C, ∑ k : Fin (N c), D_kc c k * f c k w := by
  rw [globalObj_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [intraSetObj_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : clusterSize D_kc c ≠ 0 := hDc c
  have hcancel :
      (clusterSize D_kc c / totalSize D_kc) * (D_kc c k / clusterSize D_kc c) =
        (1 / totalSize D_kc) * D_kc c k := by
    rw [div_mul_div_comm, mul_comm (clusterSize D_kc c), mul_div_mul_right _ _ hc,
      one_div_mul_eq_div]
  rw [← mul_assoc, hcancel, mul_assoc]

/-- Equivalent form of `globalObj_eq_weighted_sum_clients` placing the weight $D_{kc} / D$ inside
the double sum. -/
theorem globalObj_eq_sum_client_weights (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (hDc : ∀ c : Fin C, clusterSize D_kc c ≠ 0) (w : E) :
    globalObj D_kc f w =
      ∑ c : Fin C, ∑ k : Fin (N c), (D_kc c k / totalSize D_kc) * f c k w := by
  rw [globalObj_eq_weighted_sum_clients D_kc f hDc w, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, one_div_mul_eq_div]

/-- When each client objective is the empirical loss `clientSampleLoss` over a non-empty finite
dataset $\mathcal{D}_{kc}$ with $D_{kc} = |\mathcal{D}_{kc}|$ and $N_c > 0$, the global objective
equals the uniform average $\frac{1}{D} \sum_{c=1}^{C} \sum_{k=1}^{N_c} \sum_{\xi \in
\mathcal{D}_{kc}} \ell(\mathbf{w}, \xi)$ over all samples in the network. -/
theorem globalObj_eq_sum_samples {Ξ : Type*} (𝒟 : ∀ c : Fin C, Fin (N c) → Finset Ξ)
    (ℓ : E → Ξ → ℝ) (hN : ∀ c : Fin C, 0 < N c)
    (h𝒟 : ∀ c : Fin C, ∀ k : Fin (N c), (𝒟 c k).Nonempty) (w : E) :
    globalObj (datasetCard 𝒟) (fun c k ↦ clientSampleLoss (𝒟 c k) ℓ) w =
      (1 / totalSize (datasetCard 𝒟)) *
        ∑ c : Fin C, ∑ k : Fin (N c), ∑ ξ ∈ 𝒟 c k, ℓ w ξ := by
  have hDc : ∀ c : Fin C, clusterSize (datasetCard 𝒟) c ≠ 0 := fun c ↦
    clusterSize_ne_zero (datasetCard 𝒟) c (hN c) fun k ↦ datasetCard_pos 𝒟 c k (h𝒟 c k)
  rw [globalObj_eq_weighted_sum_clients (datasetCard 𝒟) _ hDc w]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [datasetCard_def, clientSampleLoss_def, ← mul_assoc]
  have hcard : ((𝒟 c k).card : ℝ) ≠ 0 := (datasetCard_pos 𝒟 c k (h𝒟 c k)).ne'
  rw [mul_one_div_cancel hcard, one_mul]

/-- A model parameter vector $\mathbf{w}^* \in E$ is a global minimizer of the global objective
function $F$ if $F(\mathbf{w}^*) \le F(\mathbf{w})$ for all $\mathbf{w} \in E$. -/
def IsGlobalMinimizer (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (wStar : E) : Prop :=
  ∀ w : E, globalObj D_kc f wStar ≤ globalObj D_kc f w

/-- Definitional expansion of `IsGlobalMinimizer`. -/
theorem isGlobalMinimizer_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (wStar : E) :
    IsGlobalMinimizer D_kc f wStar =
      (∀ w : E, globalObj D_kc f wStar ≤ globalObj D_kc f w) :=
  rfl

/-- Characterization of `IsGlobalMinimizer` by pointwise inequality on `globalObj`. -/
@[simp, grind =]
theorem isGlobalMinimizer_iff (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (wStar : E) :
    IsGlobalMinimizer D_kc f wStar ↔
      ∀ w : E, globalObj D_kc f wStar ≤ globalObj D_kc f w :=
  Iff.rfl

/-- Equivalence between `IsGlobalMinimizer` and Mathlib's `IsMinOn` over `Set.univ`. -/
theorem isGlobalMinimizer_iff_isMinOn (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (wStar : E) :
    IsGlobalMinimizer D_kc f wStar ↔ IsMinOn (globalObj D_kc f) Set.univ wStar :=
  isMinOn_univ_iff.symm

/-! ### Continuity, Convexity, and Differentiability of Hierarchical Objectives -/

variable [NormedAddCommGroup E]

private theorem continuous_sum_finset {ι : Type*} (t : Finset ι) (g : ι → E → ℝ)
    (hg : ∀ i ∈ t, Continuous (g i)) :
    Continuous (fun w ↦ ∑ i ∈ t, g i w) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | insert a t' hat ih =>
    have hga : Continuous (g a) := hg a (Finset.mem_insert_self a t')
    have hgt : Continuous (fun w ↦ ∑ i ∈ t', g i w) :=
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hat]
    exact Continuous.add hga hgt

/-- If every client objective $f_{kc}$ in cluster $c$ is continuous, then the intra-set objective
$F_c$ is continuous. -/
theorem continuous_intraSetObj (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (c : Fin C)
    (hf : ∀ k : Fin (N c), Continuous (f c k)) :
    Continuous (intraSetObj D_kc f c) :=
  continuous_sum_finset Finset.univ
    (fun k w ↦ (D_kc c k / clusterSize D_kc c) * f c k w) fun k _ ↦
      continuous_const.mul (hf k)

/-- If every client objective $f_{kc}$ is continuous, then the global objective $F$ is
continuous. -/
theorem continuous_globalObj (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ)
    (hf : ∀ c : Fin C, ∀ k : Fin (N c), Continuous (f c k)) :
    Continuous (globalObj D_kc f) :=
  continuous_sum_finset Finset.univ
    (fun c w ↦ (clusterSize D_kc c / totalSize D_kc) * intraSetObj D_kc f c w) fun c _ ↦
      continuous_const.mul (continuous_intraSetObj D_kc f c (hf c))

variable [InnerProductSpace ℝ E]

private theorem convexOn_sum_finset {ι : Type*} {s : Set E} (t : Finset ι) (g : ι → E → ℝ)
    (hs : Convex ℝ s) (hg : ∀ i ∈ t, ConvexOn ℝ s (g i)) :
    ConvexOn ℝ s (fun w ↦ ∑ i ∈ t, g i w) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using convexOn_const (0 : ℝ) hs
  | insert a t' hat ih =>
    have hga : ConvexOn ℝ s (g a) := hg a (Finset.mem_insert_self a t')
    have hgt : ConvexOn ℝ s (fun w ↦ ∑ i ∈ t', g i w) :=
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hadd : ConvexOn ℝ s (fun w ↦ g a w + ∑ i ∈ t', g i w) := hga.add hgt
    simpa [Finset.sum_insert hat] using hadd

/-- If every sample loss $\mathbf{w} \mapsto \ell(\mathbf{w}, \xi)$ is convex on a convex set $s$,
then the client sample-averaged objective `clientSampleLoss` is convex on $s$. -/
theorem convexOn_clientSampleLoss {Ξ : Type*} (𝒟_kc : Finset Ξ) (ℓ : E → Ξ → ℝ)
    {s : Set E} (hs : Convex ℝ s) (hℓ : ∀ ξ ∈ 𝒟_kc, ConvexOn ℝ s (fun w ↦ ℓ w ξ)) :
    ConvexOn ℝ s (clientSampleLoss 𝒟_kc ℓ) := by
  have hsum : ConvexOn ℝ s (fun w ↦ ∑ ξ ∈ 𝒟_kc, ℓ w ξ) :=
    convexOn_sum_finset 𝒟_kc (fun ξ w ↦ ℓ w ξ) hs hℓ
  have hpos : (0 : ℝ) ≤ 1 / (𝒟_kc.card : ℝ) := by positivity
  exact hsum.smul hpos

/-- If every indexed sample loss $\mathbf{w} \mapsto \ell(\mathbf{w}, j)$ is convex on a convex set
$s$, then `clientIndexedLoss` is convex on $s$. -/
theorem convexOn_clientIndexedLoss (d : ℕ) (ℓ : E → Fin d → ℝ)
    {s : Set E} (hs : Convex ℝ s) (hℓ : ∀ j : Fin d, ConvexOn ℝ s (fun w ↦ ℓ w j)) :
    ConvexOn ℝ s (clientIndexedLoss d ℓ) := by
  have hsum : ConvexOn ℝ s (fun w ↦ ∑ j : Fin d, ℓ w j) :=
    convexOn_sum_finset Finset.univ (fun j w ↦ ℓ w j) hs fun j _ ↦ hℓ j
  have hpos : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
  exact hsum.smul hpos

/-- If all client dataset sizes in cluster $c$ are non-negative and each local client objective
$f_{kc}$ is convex on $s$, then the intra-set objective $F_c$ is convex on $s$. -/
theorem convexOn_intraSetObj (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (c : Fin C) {s : Set E} (hs : Convex ℝ s)
    (hD : ∀ k : Fin (N c), 0 ≤ D_kc c k) (hf : ∀ k : Fin (N c), ConvexOn ℝ s (f c k)) :
    ConvexOn ℝ s (intraSetObj D_kc f c) := by
  have hDc : 0 ≤ clusterSize D_kc c := clusterSize_nonneg D_kc c hD
  refine convexOn_sum_finset Finset.univ
    (fun k w ↦ (D_kc c k / clusterSize D_kc c) * f c k w) hs fun k _ ↦ ?_
  exact (hf k).smul (div_nonneg (hD k) hDc)

/-- If all client dataset sizes are non-negative and each local client objective $f_{kc}$ is convex
on $s$, then the global objective $F$ is convex on $s$. -/
theorem convexOn_globalObj (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) {s : Set E} (hs : Convex ℝ s)
    (hD : ∀ c : Fin C, ∀ k : Fin (N c), 0 ≤ D_kc c k)
    (hf : ∀ c : Fin C, ∀ k : Fin (N c), ConvexOn ℝ s (f c k)) :
    ConvexOn ℝ s (globalObj D_kc f) := by
  have htot : 0 ≤ totalSize D_kc := totalSize_nonneg D_kc hD
  refine convexOn_sum_finset Finset.univ
    (fun c w ↦ (clusterSize D_kc c / totalSize D_kc) * intraSetObj D_kc f c w) hs fun c _ ↦ ?_
  have hDc : 0 ≤ clusterSize D_kc c := clusterSize_nonneg D_kc c (hD c)
  exact (convexOn_intraSetObj D_kc f c hs (hD c) (hf c)).smul (div_nonneg hDc htot)


section Calculus

variable [CompleteSpace E]

/-- If each local client objective $f_{kc}$ in cluster $c$ has Fréchet gradient $g_k$ at
$\mathbf{w}$, then the intra-set objective $F_c$ has Fréchet gradient
$\sum_{k=1}^{N_c} \frac{D_{kc}}{D_c} g_k$ at $\mathbf{w}$. -/
theorem hasGradientAt_intraSetObj (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (c : Fin C) (w : E) (g : Fin (N c) → E)
    (hf : ∀ k : Fin (N c), HasGradientAt (f c k) (g k) w) :
    HasGradientAt (intraSetObj D_kc f c)
      (∑ k : Fin (N c), (D_kc c k / clusterSize D_kc c) • g k) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum :
      HasFDerivAt (intraSetObj D_kc f c)
        (∑ k : Fin (N c), (D_kc c k / clusterSize D_kc c) • toDual ℝ E (g k)) w :=
    HasFDerivAt.fun_sum fun k _ ↦
      (hf k).hasFDerivAt.fun_const_smul (D_kc c k / clusterSize D_kc c)
  simpa only [map_sum, map_smul] using hsum

/-- If each local client objective $f_{kc}$ in cluster $c$ is differentiable at $\mathbf{w}$, then
the intra-set objective $F_c$ is differentiable at $\mathbf{w}$. -/
theorem differentiableAt_intraSetObj (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (c : Fin C) (w : E)
    (hf : ∀ k : Fin (N c), DifferentiableAt ℝ (f c k) w) :
    DifferentiableAt ℝ (intraSetObj D_kc f c) w :=
  (hasGradientAt_intraSetObj D_kc f c w (fun k ↦ gradient (f c k) w)
    fun k ↦ (hf k).hasGradientAt).differentiableAt

/-- The Fréchet gradient of the intra-set objective $F_c$ at $\mathbf{w}$ is the weighted sum
$\nabla F_c(\mathbf{w}) = \sum_{k=1}^{N_c} \frac{D_{kc}}{D_c} \nabla f_{kc}(\mathbf{w})$. -/
theorem gradient_intraSetObj (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (c : Fin C) (w : E)
    (hf : ∀ k : Fin (N c), DifferentiableAt ℝ (f c k) w) :
    gradient (intraSetObj D_kc f c) w =
      ∑ k : Fin (N c), (D_kc c k / clusterSize D_kc c) • gradient (f c k) w :=
  (hasGradientAt_intraSetObj D_kc f c w (fun k ↦ gradient (f c k) w)
    fun k ↦ (hf k).hasGradientAt).gradient

/-- If each local client objective $f_{kc}$ has Fréchet gradient $g_{c,k}$ at $\mathbf{w}$, then the
global objective $F$ has Fréchet gradient
$\sum_{c=1}^{C} \frac{D_c}{D} \sum_{k=1}^{N_c} \frac{D_{kc}}{D_c} g_{c,k}$ at $\mathbf{w}$. -/
theorem hasGradientAt_globalObj (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (w : E) (g : ∀ c : Fin C, Fin (N c) → E)
    (hf : ∀ c : Fin C, ∀ k : Fin (N c), HasGradientAt (f c k) (g c k) w) :
    HasGradientAt (globalObj D_kc f)
      (∑ c : Fin C, (clusterSize D_kc c / totalSize D_kc) •
        ∑ k : Fin (N c), (D_kc c k / clusterSize D_kc c) • g c k) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum :
      HasFDerivAt (globalObj D_kc f)
        (∑ c : Fin C, (clusterSize D_kc c / totalSize D_kc) •
          toDual ℝ E (∑ k : Fin (N c), (D_kc c k / clusterSize D_kc c) • g c k)) w :=
    HasFDerivAt.fun_sum fun c _ ↦
      (hasGradientAt_intraSetObj D_kc f c w (g c) (hf c)).hasFDerivAt.fun_const_smul
        (clusterSize D_kc c / totalSize D_kc)
  simpa only [map_sum, map_smul] using hsum

/-- The Fréchet gradient of the global objective $F$ at $\mathbf{w}$ decomposes into the weighted
sum of intra-set gradients $\nabla F(\mathbf{w}) = \sum_{c=1}^{C} \frac{D_c}{D}
\nabla F_c(\mathbf{w})$. -/
theorem gradient_globalObj (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (w : E)
    (hf : ∀ c : Fin C, ∀ k : Fin (N c), DifferentiableAt ℝ (f c k) w) :
    gradient (globalObj D_kc f) w =
      ∑ c : Fin C, (clusterSize D_kc c / totalSize D_kc) • gradient (intraSetObj D_kc f c) w := by
  have hgrad := (hasGradientAt_globalObj D_kc f w (fun c k ↦ gradient (f c k) w)
    fun c k ↦ (hf c k).hasGradientAt).gradient
  rw [hgrad]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [gradient_intraSetObj D_kc f c w (hf c)]

/-- When every cluster size $D_c$ is non-zero, the Fréchet gradient of the global objective $F$ at
$\mathbf{w}$ equals $\sum_{c=1}^{C} \sum_{k=1}^{N_c} \frac{D_{kc}}{D} \nabla f_{kc}(\mathbf{w})$. -/
theorem gradient_globalObj_eq_sum_clients (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (hDc : ∀ c : Fin C, clusterSize D_kc c ≠ 0) (w : E)
    (hf : ∀ c : Fin C, ∀ k : Fin (N c), DifferentiableAt ℝ (f c k) w) :
    gradient (globalObj D_kc f) w =
      ∑ c : Fin C, ∑ k : Fin (N c), (D_kc c k / totalSize D_kc) • gradient (f c k) w := by
  rw [gradient_globalObj D_kc f w hf]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [gradient_intraSetObj D_kc f c w (hf c), Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul]
  congr 1
  rw [div_mul_div_comm, mul_comm (clusterSize D_kc c), mul_div_mul_right _ _ (hDc c)]

/-- First-order necessary optimality condition (Fermat's stationarity theorem): at any global
minimizer $\mathbf{w}^*$ of $F$, the Fréchet gradient $\nabla F(\mathbf{w}^*)$ vanishes. -/
theorem gradient_globalObj_eq_zero_of_isGlobalMinimizer
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ) {wStar : E}
    (hMin : IsGlobalMinimizer D_kc f wStar) :
    gradient (globalObj D_kc f) wStar = 0 := by
  have hLocal : IsLocalMin (globalObj D_kc f) wStar :=
    ((isGlobalMinimizer_iff_isMinOn D_kc f wStar).mp hMin).isLocalMin Filter.univ_mem
  rw [gradient, hLocal.fderiv_eq_zero, map_zero]

/-- Differentiable first-order necessary optimality condition: if each client objective $f_{kc}$ is
differentiable at a global minimizer $\mathbf{w}^*$ of $F$, then $F$ has Fréchet gradient
$\mathbf{0}$ at $\mathbf{w}^*$. -/
theorem hasGradientAt_globalObj_zero_of_isGlobalMinimizer
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ) {wStar : E}
    (hMin : IsGlobalMinimizer D_kc f wStar)
    (hf : ∀ c : Fin C, ∀ k : Fin (N c), DifferentiableAt ℝ (f c k) wStar) :
    HasGradientAt (globalObj D_kc f) 0 wStar := by
  have hgrad : HasGradientAt (globalObj D_kc f) (gradient (globalObj D_kc f) wStar) wStar := by
    rw [gradient_globalObj D_kc f wStar hf]
    have h := hasGradientAt_globalObj D_kc f wStar (fun c k ↦ gradient (f c k) wStar)
      fun c k ↦ (hf c k).hasGradientAt
    simpa only [gradient_intraSetObj D_kc f _ wStar (hf _)] using h
  rwa [gradient_globalObj_eq_zero_of_isGlobalMinimizer D_kc f hMin] at hgrad

end Calculus

/-! ### Section III: Conventional Hierarchical Federated Learning (`HierFed`) -/

/-- Step 1 of `HierFed` (cloud aggregation): the cloud server aggregates the intra-set model
parameters $\{\mathbf{w}_c^t\}_{c=1}^{C}$ transmitted by the edge servers via the dataset-weighted
average $\mathbf{w}^{t+1} = \frac{1}{D} \sum_{c=1}^{C} D_c \mathbf{w}_c^t$. -/
noncomputable def hierFedCloudAgg (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (W : Fin C → E) : E :=
  (1 / totalSize D_kc) • ∑ c : Fin C, clusterSize D_kc c • W c

/-- Definitional expansion of `hierFedCloudAgg`. -/
theorem hierFedCloudAgg_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (W : Fin C → E) :
    hierFedCloudAgg D_kc W = (1 / totalSize D_kc) • ∑ c : Fin C, clusterSize D_kc c • W c :=
  rfl

/-- If all edge servers hold the same parameter vector $\mathbf{w}$ and $D \neq 0$, cloud
aggregation returns $\mathbf{w}$. -/
theorem hierFedCloudAgg_const (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (hD : totalSize D_kc ≠ 0) (w : E) :
    hierFedCloudAgg D_kc (fun _ ↦ w) = w := by
  rw [hierFedCloudAgg_def, ← Finset.sum_smul, ← totalSize_def, smul_smul,
    one_div_mul_cancel hD, one_smul]

/-- Key linear cancellation identity for `hierFedCloudAgg`: when $D \neq 0$, the weighted sum of
deviations $\sum_{c=1}^{C} D_c (\bar{\mathbf{w}} - \mathbf{w}_c)$ around $\bar{\mathbf{w}} =
\mathrm{hierFedCloudAgg}(D_{kc}, \mathbf{W})$ vanishes. -/
theorem sum_clusterSize_smul_hierFedCloudAgg_sub_eq_zero (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (hD : totalSize D_kc ≠ 0) (W : Fin C → E) :
    ∑ c : Fin C, clusterSize D_kc c • (hierFedCloudAgg D_kc W - W c) = 0 := by
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← totalSize_def, hierFedCloudAgg_def,
    smul_smul, mul_one_div_cancel hD, one_smul, sub_self]

/-- Completing-the-square variational identity for the cloud aggregation quadratic objective
$\mathbf{w} \mapsto \sum_{c=1}^{C} \frac{D_c}{2D} \|\mathbf{w} - \mathbf{w}_c\|^2$. -/
theorem hierFedCloudAgg_variational_identity (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (hD : totalSize D_kc ≠ 0) (W : Fin C → E) (w : E) :
    ∑ c : Fin C, (clusterSize D_kc c / (2 * totalSize D_kc)) * ‖w - W c‖ ^ 2 =
      (1 / 2) * ‖w - hierFedCloudAgg D_kc W‖ ^ 2 +
        ∑ c : Fin C,
          (clusterSize D_kc c / (2 * totalSize D_kc)) *
            ‖hierFedCloudAgg D_kc W - W c‖ ^ 2 := by
  set wBar := hierFedCloudAgg D_kc W
  have hdecomp : ∀ c : Fin C,
      ‖w - W c‖ ^ 2 =
        ‖w - wBar‖ ^ 2 + 2 * ⟪w - wBar, wBar - W c⟫ + ‖wBar - W c‖ ^ 2 := by
    intro c
    have hsub : w - W c = (w - wBar) + (wBar - W c) := by abel
    rw [hsub, norm_add_sq_real]
  simp_rw [hdecomp, mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hfirst :
      ∑ c : Fin C, (clusterSize D_kc c / (2 * totalSize D_kc)) * ‖w - wBar‖ ^ 2 =
        (1 / 2) * ‖w - wBar‖ ^ 2 := by
    rw [← Finset.sum_mul, ← Finset.sum_div, ← totalSize_def,
      div_mul_eq_div_div_swap, div_self hD]
  have hcross :
      ∑ c : Fin C,
          (clusterSize D_kc c / (2 * totalSize D_kc)) * (2 * ⟪w - wBar, wBar - W c⟫) = 0 := by
    have hrew : ∀ c : Fin C,
        (clusterSize D_kc c / (2 * totalSize D_kc)) * (2 * ⟪w - wBar, wBar - W c⟫) =
          (1 / totalSize D_kc) * ⟪w - wBar, clusterSize D_kc c • (wBar - W c)⟫ := by
      intro c
      rw [real_inner_smul_right]
      ring
    simp_rw [hrew]
    rw [← Finset.mul_sum, ← inner_sum,
      sum_clusterSize_smul_hierFedCloudAgg_sub_eq_zero D_kc hD W, inner_zero_right, mul_zero]
  rw [hfirst, hcross, add_zero]

/-- Under positive dataset sizes, the cloud-aggregated vector `hierFedCloudAgg D_kc W` is the unique
global minimizer of the weighted squared-distance objective
$\mathbf{w} \mapsto \sum_{c=1}^{C} \frac{D_c}{2D} \|\mathbf{w} - \mathbf{w}_c\|^2$. -/
theorem isMin_hierFedCloudObj_iff_eq_hierFedCloudAgg (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (hC : 0 < C) (hN : ∀ c : Fin C, 0 < N c)
    (hD : ∀ c : Fin C, ∀ k : Fin (N c), 0 < D_kc c k) (W : Fin C → E) (wStar : E) :
    (∀ w : E,
      ∑ c : Fin C, (clusterSize D_kc c / (2 * totalSize D_kc)) * ‖wStar - W c‖ ^ 2 ≤
        ∑ c : Fin C, (clusterSize D_kc c / (2 * totalSize D_kc)) * ‖w - W c‖ ^ 2) ↔
      wStar = hierFedCloudAgg D_kc W := by
  have htot : totalSize D_kc ≠ 0 := totalSize_ne_zero D_kc hC hN hD
  constructor
  · intro hmin
    have hle := hmin (hierFedCloudAgg D_kc W)
    rw [hierFedCloudAgg_variational_identity D_kc htot W wStar,
      hierFedCloudAgg_variational_identity D_kc htot W (hierFedCloudAgg D_kc W),
      sub_self, norm_zero] at hle
    have hsq : ‖wStar - hierFedCloudAgg D_kc W‖ ^ 2 ≤ 0 := by linarith
    have hnorm : ‖wStar - hierFedCloudAgg D_kc W‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · rintro rfl w
    rw [hierFedCloudAgg_variational_identity D_kc htot W (hierFedCloudAgg D_kc W),
      hierFedCloudAgg_variational_identity D_kc htot W w, sub_self, norm_zero]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖w - hierFedCloudAgg D_kc W‖ ^ 2 := by positivity
    linarith

/-- Edge server aggregation at cluster $c$:
$\mathbf{w}_c^{i+1,t+1} = \frac{1}{D_c} \sum_{k=1}^{N_c} D_{kc} \mathbf{w}_{kc}^{L,i,t+1}$. -/
noncomputable def hierFedEdgeAgg (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (c : Fin C)
    (W_c : Fin (N c) → E) : E :=
  (1 / clusterSize D_kc c) • ∑ k : Fin (N c), D_kc c k • W_c k

/-- Definitional expansion of `hierFedEdgeAgg`. -/
theorem hierFedEdgeAgg_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (c : Fin C)
    (W_c : Fin (N c) → E) :
    hierFedEdgeAgg D_kc c W_c =
      (1 / clusterSize D_kc c) • ∑ k : Fin (N c), D_kc c k • W_c k :=
  rfl

/-- If all clients in cluster $c$ hold the same model parameter $\mathbf{w}$ and $D_c \neq 0$, edge
aggregation at cluster $c$ returns $\mathbf{w}$. -/
theorem hierFedEdgeAgg_const (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (c : Fin C)
    (hDc : clusterSize D_kc c ≠ 0) (w : E) :
    hierFedEdgeAgg D_kc c (fun _ ↦ w) = w := by
  rw [hierFedEdgeAgg_def, ← Finset.sum_smul, ← clusterSize_def, smul_smul,
    one_div_mul_cancel hDc, one_smul]

section HierFedUpdates

variable [CompleteSpace E]

/-- One local gradient descent step at client $(c, k)$ with learning rate $\mu$:
$\mathbf{w}_{kc}^{l+1,i,t+1} = \mathbf{w}_{kc}^{l,i,t+1} -
\mu \nabla f_{kc}(\mathbf{w}_{kc}^{l,i,t+1})$. -/
noncomputable def hierFedLocalStep (f_kc : E → ℝ) (μ : ℝ) (w : E) : E :=
  w - μ • gradient f_kc w

/-- Definitional expansion of `hierFedLocalStep`. -/
theorem hierFedLocalStep_def (f_kc : E → ℝ) (μ : ℝ) (w : E) :
    hierFedLocalStep f_kc μ w = w - μ • gradient f_kc w :=
  rfl

/-- $L$-step local gradient descent rollout at client $(c, k)$ starting from $\mathbf{w}$:
$(\mathrm{hierFedLocalStep}\,f_{kc}\,\mu)^{[L]}(\mathbf{w})$. -/
noncomputable def hierFedLocalRollout (f_kc : E → ℝ) (μ : ℝ) (L : ℕ) (w : E) : E :=
  (hierFedLocalStep f_kc μ)^[L] w

/-- Definitional expansion of `hierFedLocalRollout`. -/
theorem hierFedLocalRollout_def (f_kc : E → ℝ) (μ : ℝ) (L : ℕ) (w : E) :
    hierFedLocalRollout f_kc μ L w = (hierFedLocalStep f_kc μ)^[L] w :=
  rfl

/-- Zero local gradient steps leave the model parameter unchanged. -/
@[simp]
theorem hierFedLocalRollout_zero (f_kc : E → ℝ) (μ : ℝ) (w : E) :
    hierFedLocalRollout f_kc μ 0 w = w :=
  rfl

/-- $(L+1)$-step local gradient descent rollout applies `hierFedLocalStep` after $L$ steps. -/
theorem hierFedLocalRollout_succ (f_kc : E → ℝ) (μ : ℝ) (L : ℕ) (w : E) :
    hierFedLocalRollout f_kc μ (L + 1) w =
      hierFedLocalStep f_kc μ (hierFedLocalRollout f_kc μ L w) :=
  Function.iterate_succ_apply' (hierFedLocalStep f_kc μ) L w

/-- A single local gradient descent rollout ($L = 1$) coincides with `hierFedLocalStep`. -/
@[simp]
theorem hierFedLocalRollout_one (f_kc : E → ℝ) (μ : ℝ) (w : E) :
    hierFedLocalRollout f_kc μ 1 w = hierFedLocalStep f_kc μ w :=
  rfl

/-- One intra-set iteration at edge server $c$ in `HierFed`: each client $k \in \mathcal{V}^c$
performs $L$ steps of local gradient descent from $\mathbf{w}_c$, and edge server $c$ aggregates
the resulting client models via `hierFedEdgeAgg`. -/
noncomputable def hierFedIntraSetStep (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (μ : ℝ) (L : ℕ) (c : Fin C) (w_c : E) : E :=
  hierFedEdgeAgg D_kc c fun k ↦ hierFedLocalRollout (f c k) μ L w_c

/-- Definitional expansion of `hierFedIntraSetStep`. -/
theorem hierFedIntraSetStep_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (μ : ℝ) (L : ℕ) (c : Fin C) (w_c : E) :
    hierFedIntraSetStep D_kc f μ L c w_c =
      hierFedEdgeAgg D_kc c fun k ↦ hierFedLocalRollout (f c k) μ L w_c :=
  rfl

/-- $\tau$-step intra-set rollout at edge server $c$ in `HierFed` starting from the cloud-broadcast
model parameter $\mathbf{w}_{\mathrm{init}}$. -/
noncomputable def hierFedIntraSetRollout (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (μ : ℝ) (L τ : ℕ) (c : Fin C) (wInit : E) : E :=
  (hierFedIntraSetStep D_kc f μ L c)^[τ] wInit

/-- Definitional expansion of `hierFedIntraSetRollout`. -/
theorem hierFedIntraSetRollout_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (μ : ℝ) (L τ : ℕ) (c : Fin C) (wInit : E) :
    hierFedIntraSetRollout D_kc f μ L τ c wInit =
      (hierFedIntraSetStep D_kc f μ L c)^[τ] wInit :=
  rfl

/-- Zero intra-set iterations leave the initial model parameter unchanged. -/
@[simp]
theorem hierFedIntraSetRollout_zero (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (μ : ℝ) (L : ℕ) (c : Fin C) (wInit : E) :
    hierFedIntraSetRollout D_kc f μ L 0 c wInit = wInit :=
  rfl

/-- $(\tau + 1)$ intra-set iterations apply `hierFedIntraSetStep` after $\tau$ intra-set
iterations. -/
theorem hierFedIntraSetRollout_succ (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (μ : ℝ) (L τ : ℕ) (c : Fin C) (wInit : E) :
    hierFedIntraSetRollout D_kc f μ L (τ + 1) c wInit =
      hierFedIntraSetStep D_kc f μ L c (hierFedIntraSetRollout D_kc f μ L τ c wInit) :=
  Function.iterate_succ_apply' (hierFedIntraSetStep D_kc f μ L c) τ wInit

/-- A single intra-set iteration ($\tau = 1$) coincides with `hierFedIntraSetStep`. -/
@[simp]
theorem hierFedIntraSetRollout_one (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (μ : ℝ) (L : ℕ) (c : Fin C) (wInit : E) :
    hierFedIntraSetRollout D_kc f μ L 1 c wInit =
      hierFedIntraSetStep D_kc f μ L c wInit :=
  rfl

/-- Full global iteration $t \mapsto t + 1$ of `HierFed`: first the cloud server aggregates the
edge server parameters $\mathbf{W}^t = \{\mathbf{w}_c^t\}_{c=1}^{C}$ to form
$\mathbf{w}^{t+1} = \mathrm{hierFedCloudAgg}(D_{kc}, \mathbf{W}^t)$ (Step 1), and then each edge
server $c$ performs $\tau$ intra-set iterations of $L$-step client gradient descent initialized at
$\mathbf{w}^{t+1}$ to produce $\mathbf{w}_c^{t+1}$ (Step 2). -/
noncomputable def hierFedGlobalStep (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (μ : ℝ) (L τ : ℕ) (W : Fin C → E) :
    E × (Fin C → E) :=
  let wNext := hierFedCloudAgg D_kc W
  (wNext, fun c ↦ hierFedIntraSetRollout D_kc f μ L τ c wNext)

/-- Definitional expansion of `hierFedGlobalStep`. -/
theorem hierFedGlobalStep_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (μ : ℝ) (L τ : ℕ) (W : Fin C → E) :
    hierFedGlobalStep D_kc f μ L τ W =
      (hierFedCloudAgg D_kc W,
        fun c ↦ hierFedIntraSetRollout D_kc f μ L τ c (hierFedCloudAgg D_kc W)) :=
  rfl

/-- First component of `hierFedGlobalStep` is the cloud-aggregated parameter vector
$\mathbf{w}^{t+1}$. -/
@[simp]
theorem hierFedGlobalStep_fst (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (μ : ℝ) (L τ : ℕ) (W : Fin C → E) :
    (hierFedGlobalStep D_kc f μ L τ W).1 = hierFedCloudAgg D_kc W :=
  rfl

/-- Second component of `hierFedGlobalStep` at cluster $c$ is the updated intra-set parameter
vector $\mathbf{w}_c^{t+1}$. -/
@[simp]
theorem hierFedGlobalStep_snd (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (μ : ℝ) (L τ : ℕ) (W : Fin C → E) (c : Fin C) :
    (hierFedGlobalStep D_kc f μ L τ W).2 c =
      hierFedIntraSetRollout D_kc f μ L τ c (hierFedCloudAgg D_kc W) :=
  rfl

/-- When $L = 1$ and $D_c \neq 0$, a single intra-set step at edge server $c$ reduces to an exact
gradient descent step $\mathbf{w}_c - \mu \nabla F_c(\mathbf{w}_c)$ on the intra-set objective
$F_c$. -/
theorem hierFedIntraSetStep_one_eq_sub_gradient_intraSetObj (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (μ : ℝ) (c : Fin C) (w_c : E)
    (hDc : clusterSize D_kc c ≠ 0)
    (hf : ∀ k : Fin (N c), DifferentiableAt ℝ (f c k) w_c) :
    hierFedIntraSetStep D_kc f μ 1 c w_c =
      w_c - μ • gradient (intraSetObj D_kc f c) w_c := by
  rw [hierFedIntraSetStep_def, hierFedEdgeAgg_def]
  simp_rw [hierFedLocalRollout_one, hierFedLocalStep_def, smul_sub]
  rw [Finset.sum_sub_distrib, smul_sub, ← Finset.sum_smul, ← clusterSize_def,
    smul_smul, one_div_mul_cancel hDc, one_smul, gradient_intraSetObj D_kc f c w_c hf,
    Finset.smul_sum, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [smul_smul]
  congr 1
  ring

/-- When $L = 1$, $\tau = 1$, $D \neq 0$, and $D_c \neq 0$ for all $c$, one round of intra-set
updates across all clusters followed by cloud aggregation reduces to a single exact gradient descent
step $\mathbf{w} - \mu \nabla F(\mathbf{w})$ on the global objective $F$. -/
theorem hierFedCloudAgg_after_one_intraSet_eq_sub_gradient_globalObj
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (μ : ℝ) (w : E)
    (hD : totalSize D_kc ≠ 0) (hDc : ∀ c : Fin C, clusterSize D_kc c ≠ 0)
    (hf : ∀ c : Fin C, ∀ k : Fin (N c), DifferentiableAt ℝ (f c k) w) :
    hierFedCloudAgg D_kc (fun c ↦ hierFedIntraSetRollout D_kc f μ 1 1 c w) =
      w - μ • gradient (globalObj D_kc f) w := by
  simp_rw [hierFedIntraSetRollout_one]
  have hstep : ∀ c : Fin C,
      hierFedIntraSetStep D_kc f μ 1 c w =
        w - μ • gradient (intraSetObj D_kc f c) w :=
    fun c ↦ hierFedIntraSetStep_one_eq_sub_gradient_intraSetObj D_kc f μ c w (hDc c) (hf c)
  simp_rw [hstep]
  rw [hierFedCloudAgg_def]
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib, smul_sub, ← Finset.sum_smul, ← totalSize_def,
    smul_smul, one_div_mul_cancel hD, one_smul, gradient_globalObj D_kc f w hf,
    Finset.smul_sum, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [smul_smul]
  congr 1
  ring

end HierFedUpdates

end Papers.arxiv_2409_18796
