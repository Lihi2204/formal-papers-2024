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

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# MultiAirFed Hierarchical Federated Learning Algorithm

This module formalizes the hierarchical federated learning algorithm `MultiAirFed` from Section III
of Seyed Mohammad Azimi-Abarghouyi and Viktoria Fodor, *Hierarchical Over-the-Air Federated
Learning with Awareness of Interference and Data Heterogeneity* (`arXiv:2401.01442v1`).

All results are formalized on canonical Euclidean model spaces `EuclideanSpace ℝ (Fin d)` over
universe-polymorphic cluster and device index types under standard Lean axioms.

## Main declarations

- `localGradient`: mini-batch stochastic gradient evaluation at a device parameter vector.
- `intraClusterGradient`: arithmetic average of active devices' gradients within a cluster.
- `intraClusterUpdate`: one-step gradient descent update using an aggregated cluster gradient.
- `localMultiStep`: recursive multi-step local stochastic gradient descent update.
- `intraClusterModelAvg`: arithmetic average of active devices' parameter vectors within a cluster.
- `totalActiveCount` and `globalModelAvg`: active-device-weighted inter-cluster model average at
  the core server.
- `multiAirFedIntraStep`, `multiAirFedIntraRound`, `multiAirFedGlobalModel`,
  `multiAirFedGlobalRound`, and `multiAirFedRun`: complete intra-cluster, global-round, and
  multi-round `MultiAirFed` execution operators, together with telescoping sum decompositions,
  global weighted-device-average reduction, and cluster/global consensus theorems.

## Source correspondence

All references are to `HierOtA_conf7.tex` (Section III, lines
127–173):
- `localGradient`: Equation (1) (`\label{localgrad}`, line 135).
- `intraClusterGradient`, `intraClusterGradient_empty`, `intraClusterGradient_const`:
  Equation (2) (`\label{intragrad}`, line 141).
- `intraClusterUpdate`: Equation (3) (`\label{localcomp}`, line 148).
- `localMultiStep`, `localMultiStep_eq_sub_sum`: Equation (4) (`\label{final_local01}`, line 155).
- `intraClusterModelAvg`: Equation (5) (`\label{intergrad}`, line 160).
- `totalActiveCount`, `globalModelAvg`, `globalModelAvg_eq_weighted_device_avg`:
  Equation (6) (`\label{globalgrad}`, line 165).
- `multiAirFedIntraRound`, `multiAirFedGlobalModel`, `multiAirFedGlobalRound`, `multiAirFedRun`,
  `multiAirFedIntraRound_eq_sub_sum`, `multiAirFedGlobalRound_consensus`,
  `multiAirFedRun_consensus`: Section III algorithm description (lines 132–167).
-/

namespace Papers.arxiv_2401_01442

public section

/-! ### Local Gradient and Intra-Cluster Aggregation -/

/-- Local mini-batch stochastic gradient $\nabla F_{\mathbf{y}}^{\mathbf{x}}(\mathbf{w}, \xi)$
evaluated at parameter vector `w` on mini-batch `ξ`. -/
def localGradient {d : ℕ} {Batch : Type*}
    (grad : EuclideanSpace ℝ (Fin d) → Batch → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (ξ : Batch) : EuclideanSpace ℝ (Fin d) :=
  grad w ξ

@[simp]
theorem localGradient_apply {d : ℕ} {Batch : Type*}
    (grad : EuclideanSpace ℝ (Fin d) → Batch → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (ξ : Batch) :
    localGradient grad w ξ = grad w ξ := by
  unfold localGradient
  rfl

/-- Intra-cluster aggregated gradient computed by an edge server as the arithmetic average of
local gradients over the active device set `A`. -/
noncomputable def intraClusterGradient {ι : Type*} {d : ℕ} (A : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((A.card : ℝ)⁻¹) • ∑ y ∈ A, g y

@[simp]
theorem intraClusterGradient_empty {ι : Type*} {d : ℕ}
    (g : ι → EuclideanSpace ℝ (Fin d)) :
    intraClusterGradient (∅ : Finset ι) g = 0 := by
  simp [intraClusterGradient]

@[simp]
theorem intraClusterGradient_singleton {ι : Type*} {d : ℕ} (y : ι)
    (g : ι → EuclideanSpace ℝ (Fin d)) :
    intraClusterGradient ({y} : Finset ι) g = g y := by
  simp [intraClusterGradient]

/-- Averaging a constant gradient field `fun _ ↦ c` over a nonempty active device set `A`
recovers `c`. -/
theorem intraClusterGradient_const {ι : Type*} {d : ℕ} {A : Finset ι} (hA : A.Nonempty)
    (c : EuclideanSpace ℝ (Fin d)) :
    intraClusterGradient A (fun _ ↦ c) = c := by
  have hcard : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hA)
  rw [intraClusterGradient, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hcard, one_smul]

/-- Variant of `intraClusterGradient_const` assuming `A ≠ ∅`. -/
theorem intraClusterGradient_const_of_ne_empty {ι : Type*} {d : ℕ} {A : Finset ι} (hA : A ≠ ∅)
    (c : EuclideanSpace ℝ (Fin d)) :
    intraClusterGradient A (fun _ ↦ c) = c :=
  intraClusterGradient_const (Finset.nonempty_iff_ne_empty.mpr hA) c

/-- Scaling each active device's gradient by a scalar `r` scales the intra-cluster gradient by
`r`. -/
theorem intraClusterGradient_smul {ι : Type*} {d : ℕ} (A : Finset ι) (r : ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) :
    intraClusterGradient A (fun y ↦ r • g y) = r • intraClusterGradient A g := by
  rw [intraClusterGradient, intraClusterGradient, ← Finset.smul_sum, smul_comm]

/-- Intra-cluster gradient aggregation commutes with pointwise addition of gradient fields. -/
theorem intraClusterGradient_add {ι : Type*} {d : ℕ} (A : Finset ι)
    (g₁ g₂ : ι → EuclideanSpace ℝ (Fin d)) :
    intraClusterGradient A (fun y ↦ g₁ y + g₂ y) =
      intraClusterGradient A g₁ + intraClusterGradient A g₂ := by
  simp only [intraClusterGradient, Finset.sum_add_distrib, smul_add]

/-! ### Intra-Cluster Update and Multi-Step Local SGD -/

/-- One-step intra-cluster model update subtracting the step-size-scaled broadcast gradient
`μ • g` from parameter vector `w`. -/
def intraClusterUpdate {d : ℕ} (w g : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  w - μ • g

@[simp]
theorem intraClusterUpdate_zero_step {d : ℕ} (w g : EuclideanSpace ℝ (Fin d)) :
    intraClusterUpdate w g 0 = w := by
  simp [intraClusterUpdate]

@[simp]
theorem intraClusterUpdate_zero_grad {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    intraClusterUpdate w 0 μ = w := by
  simp [intraClusterUpdate]

/-- Recursive `γ`-step local stochastic gradient descent update starting from `w` with step
size `μ` and mini-batch sequence `ξ`. -/
def localMultiStep {d : ℕ} {Batch : Type*}
    (grad : EuclideanSpace ℝ (Fin d) → Batch → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Batch) (μ : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  | 0, w => w
  | j + 1, w =>
    let prev := localMultiStep grad ξ μ j w
    prev - μ • grad prev (ξ j)

@[simp]
theorem localMultiStep_zero {d : ℕ} {Batch : Type*}
    (grad : EuclideanSpace ℝ (Fin d) → Batch → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Batch) (μ : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    localMultiStep grad ξ μ 0 w = w := by
  unfold localMultiStep
  rfl

@[simp]
theorem localMultiStep_succ {d : ℕ} {Batch : Type*}
    (grad : EuclideanSpace ℝ (Fin d) → Batch → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Batch) (μ : ℝ) (j : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    localMultiStep grad ξ μ (j + 1) w =
      localMultiStep grad ξ μ j w - μ • grad (localMultiStep grad ξ μ j w) (ξ j) := by
  simp [localMultiStep]

/-- Telescoping sum decomposition of `γ`-step local stochastic gradient descent: after `γ` steps,
the parameter vector equals `w - μ • ∑ j ∈ Finset.range γ, grad (w_j) (ξ j)`. -/
theorem localMultiStep_eq_sub_sum {d : ℕ} {Batch : Type*}
    (grad : EuclideanSpace ℝ (Fin d) → Batch → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Batch) (μ : ℝ) (γ : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    localMultiStep grad ξ μ γ w =
      w - μ • ∑ j ∈ Finset.range γ, grad (localMultiStep grad ξ μ j w) (ξ j) := by
  induction γ with
  | zero => simp
  | succ j ih =>
    rw [localMultiStep_succ, Finset.sum_range_succ, smul_add, ← sub_sub, ← ih]

/-- Semigroup composition of `localMultiStep` across consecutive local step counts `γ₁` and
`γ₂` with shifted mini-batch schedule. -/
theorem localMultiStep_add {d : ℕ} {Batch : Type*}
    (grad : EuclideanSpace ℝ (Fin d) → Batch → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Batch) (μ : ℝ) (γ₁ γ₂ : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    localMultiStep grad ξ μ (γ₁ + γ₂) w =
      localMultiStep grad (fun j ↦ ξ (γ₁ + j)) μ γ₂ (localMultiStep grad ξ μ γ₁ w) := by
  induction γ₂ with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, localMultiStep_succ, ih, localMultiStep_succ]

@[simp]
theorem localMultiStep_zero_step {d : ℕ} {Batch : Type*}
    (grad : EuclideanSpace ℝ (Fin d) → Batch → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Batch) (γ : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    localMultiStep grad ξ 0 γ w = w := by
  induction γ with
  | zero => simp
  | succ j ih => simp [ih]

/-! ### Intra-Cluster Model Average and Global Inter-Cluster Aggregation -/

/-- Intra-cluster model parameter average computed by edge server `x` over its active device
set `A`. -/
noncomputable def intraClusterModelAvg {ι : Type*} {d : ℕ} (A : Finset ι)
    (w : ι → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((A.card : ℝ)⁻¹) • ∑ y ∈ A, w y

@[simp]
theorem intraClusterModelAvg_empty {ι : Type*} {d : ℕ}
    (w : ι → EuclideanSpace ℝ (Fin d)) :
    intraClusterModelAvg (∅ : Finset ι) w = 0 := by
  simp [intraClusterModelAvg]

@[simp]
theorem intraClusterModelAvg_singleton {ι : Type*} {d : ℕ} (y : ι)
    (w : ι → EuclideanSpace ℝ (Fin d)) :
    intraClusterModelAvg ({y} : Finset ι) w = w y := by
  simp [intraClusterModelAvg]

/-- Averaging a constant model assignment `fun _ ↦ c` over a nonempty active device set `A`
recovers `c`. -/
theorem intraClusterModelAvg_const {ι : Type*} {d : ℕ} {A : Finset ι} (hA : A.Nonempty)
    (c : EuclideanSpace ℝ (Fin d)) :
    intraClusterModelAvg A (fun _ ↦ c) = c := by
  have hcard : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hA)
  rw [intraClusterModelAvg, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hcard, one_smul]

/-- Total number of active devices across all collaborating clusters in `𝒞`. -/
def totalActiveCount {κ ι : Type*} (𝒞 : Finset κ) (A : κ → Finset ι) : ℕ :=
  ∑ x ∈ 𝒞, (A x).card

/-- Definitional expansion of `totalActiveCount`. -/
theorem totalActiveCount_def {κ ι : Type*} (𝒞 : Finset κ) (A : κ → Finset ι) :
    totalActiveCount 𝒞 A = ∑ x ∈ 𝒞, (A x).card := by
  unfold totalActiveCount
  rfl

/-- If `𝒞` is nonempty and every collaborating cluster `x ∈ 𝒞` has at least one active device,
the total active device count across `𝒞` is strictly positive. -/
theorem totalActiveCount_pos {κ ι : Type*} {𝒞 : Finset κ} {A : κ → Finset ι}
    (h𝒞 : 𝒞.Nonempty) (hA : ∀ x ∈ 𝒞, A x ≠ ∅) :
    0 < totalActiveCount 𝒞 A := by
  rcases h𝒞 with ⟨x₀, hx₀⟩
  have hpos : 0 < (A x₀).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (hA x₀ hx₀))
  rw [totalActiveCount_def]
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (f := fun x ↦ (A x).card) (fun _ _ ↦ Nat.zero_le _) hx₀)

/-- Global inter-cluster model parameter average computed at the core server as the
active-device-weighted average of intra-cluster model averages. -/
noncomputable def globalModelAvg {κ ι : Type*} {d : ℕ} (𝒞 : Finset κ) (A : κ → Finset ι)
    (wCluster : κ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((totalActiveCount 𝒞 A : ℝ)⁻¹) • ∑ x ∈ 𝒞, ((A x).card : ℝ) • wCluster x

/-- Definitional expansion of `globalModelAvg`. -/
theorem globalModelAvg_def {κ ι : Type*} {d : ℕ} (𝒞 : Finset κ) (A : κ → Finset ι)
    (wCluster : κ → EuclideanSpace ℝ (Fin d)) :
    globalModelAvg 𝒞 A wCluster =
      ((totalActiveCount 𝒞 A : ℝ)⁻¹) • ∑ x ∈ 𝒞, ((A x).card : ℝ) • wCluster x := by
  unfold globalModelAvg
  rfl

/-- When every collaborating cluster `x ∈ 𝒞` has a nonempty active device set `A x`, the
active-device-weighted global average of intra-cluster model averages equals the uniform
average over all active devices across all clusters in `𝒞`. -/
theorem globalModelAvg_eq_weighted_device_avg {κ ι : Type*} {d : ℕ} (𝒞 : Finset κ)
    (A : κ → Finset ι) (w : κ → ι → EuclideanSpace ℝ (Fin d))
    (hA : ∀ x ∈ 𝒞, A x ≠ ∅) :
    globalModelAvg 𝒞 A (fun x ↦ intraClusterModelAvg (A x) (w x)) =
      ((totalActiveCount 𝒞 A : ℝ)⁻¹) • ∑ x ∈ 𝒞, ∑ y ∈ A x, w x y := by
  simp only [globalModelAvg, intraClusterModelAvg]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hcard : ((A x).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr
    (Finset.nonempty_iff_ne_empty.mpr (hA x hx)))
  rw [smul_smul, mul_inv_cancel₀ hcard, one_smul]

/-- Averaging a constant cluster model assignment `fun _ ↦ c` over a nonempty cluster set `𝒞`
with nonempty active device sets recovers `c`. -/
theorem globalModelAvg_const {κ ι : Type*} {d : ℕ} {𝒞 : Finset κ} {A : κ → Finset ι}
    (h𝒞 : 𝒞.Nonempty) (hA : ∀ x ∈ 𝒞, A x ≠ ∅) (c : EuclideanSpace ℝ (Fin d)) :
    globalModelAvg 𝒞 A (fun _ ↦ c) = c := by
  have hpos : (totalActiveCount 𝒞 A : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (totalActiveCount_pos h𝒞 hA))
  rw [globalModelAvg, ← Finset.sum_smul, ← Nat.cast_sum, ← totalActiveCount_def, smul_smul,
    inv_mul_cancel₀ hpos, one_smul]

/-! ### Complete MultiAirFed Round and Multi-Round Execution -/

/-- Single intra-cluster iteration updating every device model `w x y` by subtracting the
step-size-scaled intra-cluster gradient aggregated over `A x`. -/
noncomputable def multiAirFedIntraStep {κ ι Batch : Type*} {d : ℕ}
    (grad : κ → ι → EuclideanSpace ℝ (Fin d) → Batch → EuclideanSpace ℝ (Fin d))
    (A : κ → Finset ι) (ξ : κ → ι → Batch) (μ : ℝ)
    (w : κ → ι → EuclideanSpace ℝ (Fin d)) : κ → ι → EuclideanSpace ℝ (Fin d) :=
  fun x y ↦
    let gCluster :=
      intraClusterGradient (A x) (fun y' ↦ localGradient (grad x y') (w x y') (ξ x y'))
    intraClusterUpdate (w x y) gCluster μ

/-- Recursive `τ`-step intra-cluster phase of a `MultiAirFed` global round. -/
noncomputable def multiAirFedIntraRound {κ ι Batch : Type*} {d : ℕ}
    (grad : κ → ι → EuclideanSpace ℝ (Fin d) → Batch → EuclideanSpace ℝ (Fin d))
    (activeIntra : ℕ → κ → Finset ι) (batchIntra : ℕ → κ → ι → Batch) (μ : ℝ) :
    ℕ → (κ → ι → EuclideanSpace ℝ (Fin d)) → (κ → ι → EuclideanSpace ℝ (Fin d))
  | 0, w => w
  | i + 1, w =>
    multiAirFedIntraStep grad (activeIntra i) (batchIntra i) μ
      (multiAirFedIntraRound grad activeIntra batchIntra μ i w)

@[simp]
theorem multiAirFedIntraRound_zero {κ ι Batch : Type*} {d : ℕ}
    (grad : κ → ι → EuclideanSpace ℝ (Fin d) → Batch → EuclideanSpace ℝ (Fin d))
    (activeIntra : ℕ → κ → Finset ι) (batchIntra : ℕ → κ → ι → Batch) (μ : ℝ)
    (w : κ → ι → EuclideanSpace ℝ (Fin d)) :
    multiAirFedIntraRound grad activeIntra batchIntra μ 0 w = w := by
  unfold multiAirFedIntraRound
  rfl

@[simp]
theorem multiAirFedIntraRound_succ {κ ι Batch : Type*} {d : ℕ}
    (grad : κ → ι → EuclideanSpace ℝ (Fin d) → Batch → EuclideanSpace ℝ (Fin d))
    (activeIntra : ℕ → κ → Finset ι) (batchIntra : ℕ → κ → ι → Batch) (μ : ℝ) (i : ℕ)
    (w : κ → ι → EuclideanSpace ℝ (Fin d)) :
    multiAirFedIntraRound grad activeIntra batchIntra μ (i + 1) w =
      multiAirFedIntraStep grad (activeIntra i) (batchIntra i) μ
        (multiAirFedIntraRound grad activeIntra batchIntra μ i w) := by
  simp [multiAirFedIntraRound]

/-- Telescoping sum decomposition of the `τ`-step intra-cluster phase: after `τ` intra-cluster
steps, device `y` in cluster `x` holds `w x y - μ • ∑ i ∈ Finset.range τ, g_{i,t}^x`, where the
subtracted cumulative broadcast gradient term depends only on cluster `x`. -/
theorem multiAirFedIntraRound_eq_sub_sum {κ ι Batch : Type*} {d : ℕ}
    (grad : κ → ι → EuclideanSpace ℝ (Fin d) → Batch → EuclideanSpace ℝ (Fin d))
    (activeIntra : ℕ → κ → Finset ι) (batchIntra : ℕ → κ → ι → Batch) (μ : ℝ) (τ : ℕ)
    (w : κ → ι → EuclideanSpace ℝ (Fin d)) (x : κ) (y : ι) :
    multiAirFedIntraRound grad activeIntra batchIntra μ τ w x y =
      w x y - μ • ∑ i ∈ Finset.range τ,
        intraClusterGradient (activeIntra i x)
          (fun y' ↦ localGradient (grad x y')
            (multiAirFedIntraRound grad activeIntra batchIntra μ i w x y')
            (batchIntra i x y')) := by
  induction τ with
  | zero => simp
  | succ i ih =>
    rw [multiAirFedIntraRound_succ, multiAirFedIntraStep, intraClusterUpdate,
      Finset.sum_range_succ, smul_add, ← sub_sub, ← ih]

/-- If all devices in cluster `x` begin the intra-cluster phase with the same parameter vector,
they remain synchronized throughout all `τ` intra-cluster steps because every device in cluster `x`
applies the same broadcast intra-cluster gradient. -/
theorem multiAirFedIntraRound_cluster_consensus {κ ι Batch : Type*} {d : ℕ}
    (grad : κ → ι → EuclideanSpace ℝ (Fin d) → Batch → EuclideanSpace ℝ (Fin d))
    (activeIntra : ℕ → κ → Finset ι) (batchIntra : ℕ → κ → ι → Batch) (μ : ℝ) (τ : ℕ)
    (w : κ → ι → EuclideanSpace ℝ (Fin d)) (x : κ)
    (hinit : ∀ y₁ y₂ : ι, w x y₁ = w x y₂) (y₁ y₂ : ι) :
    multiAirFedIntraRound grad activeIntra batchIntra μ τ w x y₁ =
      multiAirFedIntraRound grad activeIntra batchIntra μ τ w x y₂ := by
  rw [multiAirFedIntraRound_eq_sub_sum, multiAirFedIntraRound_eq_sub_sum, hinit y₁ y₂]

/-- Global model parameter vector $\mathbf{w}_{t+1}^{\mathrm{G}}$ produced at the core server
after `τ` intra-cluster steps, `γ` local SGD steps per device, intra-cluster model averaging,
and active-device-weighted inter-cluster model averaging. -/
noncomputable def multiAirFedGlobalModel {κ ι Batch : Type*} {d : ℕ} (𝒞 : Finset κ)
    (grad : κ → ι → EuclideanSpace ℝ (Fin d) → Batch → EuclideanSpace ℝ (Fin d))
    (τ γ : ℕ) (activeIntra : ℕ → κ → Finset ι) (batchIntra : ℕ → κ → ι → Batch)
    (batchLocal : κ → ι → ℕ → Batch) (activeInter : κ → Finset ι) (μ : ℝ)
    (w : κ → ι → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let wIntra := multiAirFedIntraRound grad activeIntra batchIntra μ τ w
  let wLocal := fun x y ↦ localMultiStep (grad x y) (batchLocal x y) μ γ (wIntra x y)
  let wCluster := fun x ↦ intraClusterModelAvg (activeInter x) (wLocal x)
  globalModelAvg 𝒞 activeInter wCluster

/-- Complete `MultiAirFed` global round transition updating all device parameter vectors to the
broadcast global model $\mathbf{w}_{t+1}^{\mathrm{G}}$. -/
noncomputable def multiAirFedGlobalRound {κ ι Batch : Type*} {d : ℕ} (𝒞 : Finset κ)
    (grad : κ → ι → EuclideanSpace ℝ (Fin d) → Batch → EuclideanSpace ℝ (Fin d))
    (τ γ : ℕ) (activeIntra : ℕ → κ → Finset ι) (batchIntra : ℕ → κ → ι → Batch)
    (batchLocal : κ → ι → ℕ → Batch) (activeInter : κ → Finset ι) (μ : ℝ)
    (w : κ → ι → EuclideanSpace ℝ (Fin d)) : κ → ι → EuclideanSpace ℝ (Fin d) :=
  fun _ _ ↦
    multiAirFedGlobalModel 𝒞 grad τ γ activeIntra batchIntra batchLocal activeInter μ w

/-- After a single `MultiAirFed` global round, every device `y` in every cluster `x` holds the
exact global model vector computed by `multiAirFedGlobalModel`. -/
theorem multiAirFedGlobalRound_eq_globalModel {κ ι Batch : Type*} {d : ℕ} (𝒞 : Finset κ)
    (grad : κ → ι → EuclideanSpace ℝ (Fin d) → Batch → EuclideanSpace ℝ (Fin d))
    (τ γ : ℕ) (activeIntra : ℕ → κ → Finset ι) (batchIntra : ℕ → κ → ι → Batch)
    (batchLocal : κ → ι → ℕ → Batch) (activeInter : κ → Finset ι) (μ : ℝ)
    (w : κ → ι → EuclideanSpace ℝ (Fin d)) (x : κ) (y : ι) :
    multiAirFedGlobalRound 𝒞 grad τ γ activeIntra batchIntra batchLocal activeInter μ w x y =
      multiAirFedGlobalModel 𝒞 grad τ γ activeIntra batchIntra batchLocal activeInter μ w := by
  unfold multiAirFedGlobalRound
  rfl

/-- Global synchronization invariant after one `MultiAirFed` round: any two devices `y₁` and
`y₂` across any two clusters `x₁` and `x₂` hold the exact same parameter vector. -/
theorem multiAirFedGlobalRound_consensus {κ ι Batch : Type*} {d : ℕ} (𝒞 : Finset κ)
    (grad : κ → ι → EuclideanSpace ℝ (Fin d) → Batch → EuclideanSpace ℝ (Fin d))
    (τ γ : ℕ) (activeIntra : ℕ → κ → Finset ι) (batchIntra : ℕ → κ → ι → Batch)
    (batchLocal : κ → ι → ℕ → Batch) (activeInter : κ → Finset ι) (μ : ℝ)
    (w : κ → ι → EuclideanSpace ℝ (Fin d)) (x₁ x₂ : κ) (y₁ y₂ : ι) :
    multiAirFedGlobalRound 𝒞 grad τ γ activeIntra batchIntra batchLocal activeInter μ w x₁ y₁ =
      multiAirFedGlobalRound 𝒞 grad τ γ activeIntra batchIntra batchLocal activeInter μ
        w x₂ y₂ := by
  unfold multiAirFedGlobalRound
  rfl

/-- When every collaborating cluster `x ∈ 𝒞` has a nonempty inter-cluster active device set, the
global model vector produced at the end of a `MultiAirFed` round equals the uniform average of
post-local-SGD device models across all active devices in `𝒞`. -/
theorem multiAirFedGlobalModel_eq_weighted_device_avg {κ ι Batch : Type*} {d : ℕ} (𝒞 : Finset κ)
    (grad : κ → ι → EuclideanSpace ℝ (Fin d) → Batch → EuclideanSpace ℝ (Fin d))
    (τ γ : ℕ) (activeIntra : ℕ → κ → Finset ι) (batchIntra : ℕ → κ → ι → Batch)
    (batchLocal : κ → ι → ℕ → Batch) (activeInter : κ → Finset ι) (μ : ℝ)
    (w : κ → ι → EuclideanSpace ℝ (Fin d))
    (hA : ∀ x ∈ 𝒞, activeInter x ≠ ∅) :
    multiAirFedGlobalModel 𝒞 grad τ γ activeIntra batchIntra batchLocal activeInter μ w =
      ((totalActiveCount 𝒞 activeInter : ℝ)⁻¹) • ∑ x ∈ 𝒞, ∑ y ∈ activeInter x,
        localMultiStep (grad x y) (batchLocal x y) μ γ
          (multiAirFedIntraRound grad activeIntra batchIntra μ τ w x y) :=
  globalModelAvg_eq_weighted_device_avg 𝒞 activeInter _ hA

/-- Execution of `T` global rounds of `MultiAirFed` starting from an initial model vector `w₀`
broadcast to all devices across all clusters. -/
noncomputable def multiAirFedRun {κ ι Batch : Type*} {d : ℕ} (𝒞 : Finset κ)
    (grad : κ → ι → EuclideanSpace ℝ (Fin d) → Batch → EuclideanSpace ℝ (Fin d))
    (τ γ : ℕ) (activeIntra : ℕ → ℕ → κ → Finset ι) (batchIntra : ℕ → ℕ → κ → ι → Batch)
    (batchLocal : ℕ → κ → ι → ℕ → Batch) (activeInter : ℕ → κ → Finset ι) (μ : ℕ → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) → (κ → ι → EuclideanSpace ℝ (Fin d))
  | 0, w₀ => fun _ _ ↦ w₀
  | t + 1, w₀ =>
    multiAirFedGlobalRound 𝒞 grad τ γ (activeIntra t) (batchIntra t) (batchLocal t)
      (activeInter t) (μ t)
      (multiAirFedRun 𝒞 grad τ γ activeIntra batchIntra batchLocal activeInter μ t w₀)

@[simp]
theorem multiAirFedRun_zero {κ ι Batch : Type*} {d : ℕ} (𝒞 : Finset κ)
    (grad : κ → ι → EuclideanSpace ℝ (Fin d) → Batch → EuclideanSpace ℝ (Fin d))
    (τ γ : ℕ) (activeIntra : ℕ → ℕ → κ → Finset ι) (batchIntra : ℕ → ℕ → κ → ι → Batch)
    (batchLocal : ℕ → κ → ι → ℕ → Batch) (activeInter : ℕ → κ → Finset ι) (μ : ℕ → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    multiAirFedRun 𝒞 grad τ γ activeIntra batchIntra batchLocal activeInter μ 0 w₀ =
      fun _ _ ↦ w₀ := by
  unfold multiAirFedRun
  rfl

@[simp]
theorem multiAirFedRun_succ {κ ι Batch : Type*} {d : ℕ} (𝒞 : Finset κ)
    (grad : κ → ι → EuclideanSpace ℝ (Fin d) → Batch → EuclideanSpace ℝ (Fin d))
    (τ γ : ℕ) (activeIntra : ℕ → ℕ → κ → Finset ι) (batchIntra : ℕ → ℕ → κ → ι → Batch)
    (batchLocal : ℕ → κ → ι → ℕ → Batch) (activeInter : ℕ → κ → Finset ι) (μ : ℕ → ℝ)
    (t : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) :
    multiAirFedRun 𝒞 grad τ γ activeIntra batchIntra batchLocal activeInter μ (t + 1) w₀ =
      multiAirFedGlobalRound 𝒞 grad τ γ (activeIntra t) (batchIntra t) (batchLocal t)
        (activeInter t) (μ t)
        (multiAirFedRun 𝒞 grad τ γ activeIntra batchIntra batchLocal activeInter μ t w₀) := by
  simp [multiAirFedRun]

/-- Multi-round global consensus invariant: after any number `T` of global rounds (including
`T ≥ 1`), all devices across all clusters share the exact same model parameter vector. -/
theorem multiAirFedRun_consensus {κ ι Batch : Type*} {d : ℕ} (𝒞 : Finset κ)
    (grad : κ → ι → EuclideanSpace ℝ (Fin d) → Batch → EuclideanSpace ℝ (Fin d))
    (τ γ : ℕ) (activeIntra : ℕ → ℕ → κ → Finset ι) (batchIntra : ℕ → ℕ → κ → ι → Batch)
    (batchLocal : ℕ → κ → ι → ℕ → Batch) (activeInter : ℕ → κ → Finset ι) (μ : ℕ → ℝ)
    (T : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (x₁ x₂ : κ) (y₁ y₂ : ι) :
    multiAirFedRun 𝒞 grad τ γ activeIntra batchIntra batchLocal activeInter μ T w₀ x₁ y₁ =
      multiAirFedRun 𝒞 grad τ γ activeIntra batchIntra batchLocal activeInter μ T w₀ x₂ y₂ := by
  cases T with
  | zero => simp
  | succ t =>
    rw [multiAirFedRun_succ]
    exact multiAirFedGlobalRound_consensus _ _ _ _ _ _ _ _ _ _ _ _ _ _

end

end Papers.arxiv_2401_01442
