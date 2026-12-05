module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabian Heimann,
"A Higher Order Unfitted Space-Time Finite Element Method for Coupled Surface-Bulk problems",
arXiv:2401.07807 (v1), https://arxiv.org/abs/2401.07807 (DOI: 10.1007/978-3-031-86173-4_43).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2401_07807/README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice

/-!
# Unfitted Space-Time Geometry, Active Regions, and Tensor-Product Finite Element Spaces

This module formalizes the space-time geometry handling and tensor-product CutFEM approximation
spaces from Section 3 (introductory time partition, Subsection 3.1, and Subsection 3.2) of Fabian
Heimann, *"A Higher Order Unfitted Space-Time Finite Element Method for Coupled Surface-Bulk
problems"* (`arXiv:2401.07807v1`):

1. **Uniform time partition**: step size $\Delta t = T / N$ (`timeStep`), time nodes
   $t_k = k \Delta t$ (`timeNode`), and time slabs $I_n = [t_{n-1}, t_n]$ (`timeSlab`), proving
   strict monotonicity and the slab partition identity $\bigcup_n I_n = [0, T]$
   (`biUnion_timeSlab_eq_Icc`).
2. **Level-set space-time domain and isoparametric geometry**: the continuous level-set bulk
   cylinder $Q = \{(x, t) \in \tilde{\Omega} \times [0, T] \mid \phi(x, t) < 0\}$
   (`levelSetSpaceTimeDomain`) and its spatial slices (`levelSetSpatialSlice`), time-preserving
   space-time bijections $\Theta_h^{\mathrm{st}}$ (`spaceTimeIsoMap`, `IsTimePreservingEquiv`), and
   all six piecewise-linear and mapped discrete bulk/surface slices and slabs ($\Omega^h(t)$,
   $Q^{\mathrm{lin}, n}$, $Q^{h, n}$, $\Gamma^h(t)$, $\Gamma^{\mathrm{lin}, n}$, $\Gamma^{h, n}$)
   with slice-to-slab consistency theorems (`discreteBulkSlab_eq_slice`,
   `discreteSurfaceSlab_eq_slice`).
3. **Active space-time prism regions and Figure 2 concrete 1D witness**: active spatial simplex sets
   (`activePrismFinset`) and space-time regions $\mathcal{E}(Q^{\mathrm{lin}, n})$,
   $\mathcal{E}(\Gamma^{\mathrm{lin}, n})$ (`activeSpaceTimeRegion`), covering inclusion and
   monotonicity, and the 1D mesh witness on $[0, 10] \times [0, 4]$ verifying
   $\mathcal{E}(Q^{\mathrm{lin}, 4}) = [3, 10] \times [3, 4]$ and
   $\mathcal{E}(\Gamma^{\mathrm{lin}, 3}) = [3, 6] \times [2, 3]$.
4. **Isoparametric space-time tensor-product finite element spaces**: continuous simplicial
   Lagrange space $V_h^{k_s}$ (`spatialLagrangeSubmodule`) with exterior vanishing outside
   $\overline{\tilde{\Omega}}$ and mesh support, temporal polynomial space $\mathcal{P}^{k_t}$
   (`temporalPolySubmodule`), tensor-product space $V_h^{k_s} \otimes \mathcal{P}^{k_t}$
   (`spaceTimeTensorSubmodule`), active reference space (`activeRefSpaceTimeFESpace`), mapped bulk,
   surface, and coupled product spaces $W_h^{n, b}$, $W_h^{n, s}$, and $W_h^n$
   (`bulkSpaceTimeFESpace`, `surfaceSpaceTimeFESpace`, `coupledSpaceTimeFESpace`), linear
   equivalences to the active reference spaces, degree monotonicity, active polynomial
   reproduction, exterior vanishing, and finite-dimensionality.

## Main declarations

* `Papers.arxiv_2401_07807.timeStep`, `Papers.arxiv_2401_07807.timeNode`,
  `Papers.arxiv_2401_07807.timeSlab`, `Papers.arxiv_2401_07807.biUnion_timeSlab_eq_Icc`.
* `Papers.arxiv_2401_07807.levelSetSpaceTimeDomain`,
  `Papers.arxiv_2401_07807.levelSetSpatialSlice`, `Papers.arxiv_2401_07807.spaceTimeIsoMap`,
  `Papers.arxiv_2401_07807.IsTimePreservingEquiv`,
  `Papers.arxiv_2401_07807.isTimePreservingEquiv_iff_exists_spaceTimeIsoMap`.
* `Papers.arxiv_2401_07807.discreteBulkSlice`, `Papers.arxiv_2401_07807.linBulkSlab`,
  `Papers.arxiv_2401_07807.discreteBulkSlab`, `Papers.arxiv_2401_07807.discreteSurfaceSlice`,
  `Papers.arxiv_2401_07807.linSurfaceSlab`, `Papers.arxiv_2401_07807.discreteSurfaceSlab`,
  `Papers.arxiv_2401_07807.discreteBulkSlab_eq_slice`,
  `Papers.arxiv_2401_07807.discreteSurfaceSlab_eq_slice`.
* `Papers.arxiv_2401_07807.activePrismFinset`, `Papers.arxiv_2401_07807.activeSpaceTimeRegion`,
  `Papers.arxiv_2401_07807.subset_activeSpaceTimeRegion`,
  `Papers.arxiv_2401_07807.activeSpaceTimeRegion_mono`,
  `Papers.arxiv_2401_07807.fig2_activeBulkRegion_slab_four`,
  `Papers.arxiv_2401_07807.fig2_activeSurfaceRegion_slab_three`.
* `Papers.arxiv_2401_07807.spatialLagrangeSubmodule`,
  `Papers.arxiv_2401_07807.eq_zero_of_mem_spatialLagrangeSubmodule_of_notMem_closure`,
  `Papers.arxiv_2401_07807.indicator_poly_mem_spatialLagrangeSubmodule`,
  `Papers.arxiv_2401_07807.finiteDimensional_spatialLagrangeSubmodule`,
  `Papers.arxiv_2401_07807.temporalPolySubmodule`,
  `Papers.arxiv_2401_07807.spaceTimeTensorSubmodule`,
  `Papers.arxiv_2401_07807.eq_zero_of_mem_spaceTimeTensorSubmodule_of_notMem_closure`,
  `Papers.arxiv_2401_07807.finiteDimensional_spaceTimeTensorSubmodule`,
  `Papers.arxiv_2401_07807.activeRefSpaceTimeFESpace`,
  `Papers.arxiv_2401_07807.finiteDimensional_activeRefSpaceTimeFESpace`,
  `Papers.arxiv_2401_07807.bulkSpaceTimeFESpace`,
  `Papers.arxiv_2401_07807.surfaceSpaceTimeFESpace`,
  `Papers.arxiv_2401_07807.coupledSpaceTimeFESpace`,
  `Papers.arxiv_2401_07807.bulkSpaceTimeFESpaceEquivRef`,
  `Papers.arxiv_2401_07807.surfaceSpaceTimeFESpaceEquivRef`,
  `Papers.arxiv_2401_07807.finiteDimensional_bulkSpaceTimeFESpace`,
  `Papers.arxiv_2401_07807.finiteDimensional_surfaceSpaceTimeFESpace`,
  `Papers.arxiv_2401_07807.finiteDimensional_coupledSpaceTimeFESpace`,
  `Papers.arxiv_2401_07807.indicator_poly_mem_bulkSpaceTimeFESpace_refl`,
  `Papers.arxiv_2401_07807.indicator_one_mem_bulkSpaceTimeFESpace_refl`,
  `Papers.arxiv_2401_07807.indicator_one_eq_one_on_linBulkSlab`.

## Source correspondence

* `paper.tex` (`arXiv:2401.07807v1`):
  * Section 3 intro (line 157, $I_n = [t_{n-1}, t_n]$): `timeStep`, `timeNode`, `timeSlab`,
    `biUnion_timeSlab_eq_Icc`.
  * Subsection 3.1 (lines 158–174, $Q$ and `\label{eq:introQhn}`): `levelSetSpaceTimeDomain`,
    `levelSetSpatialSlice`, `spaceTimeIsoMap`, `IsTimePreservingEquiv`,
    `isTimePreservingEquiv_iff_exists_spaceTimeIsoMap`, `discreteBulkSlice`, `linBulkSlab`,
    `discreteBulkSlab`, `discreteSurfaceSlice`, `linSurfaceSlab`, `discreteSurfaceSlab`,
    `discreteBulkSlab_eq_slice`, `discreteSurfaceSlab_eq_slice`.
  * Subsection 3.2 (lines 175–246, $\mathcal{E}(Q^{\mathrm{lin}, n})$,
    $\mathcal{E}(\Gamma^{\mathrm{lin}, n})$, $W_h^{n, b}$, $W_h^{n, s}$,
    $W_h^n$): `activePrismFinset`, `activeSpaceTimeRegion`, `subset_activeSpaceTimeRegion`,
    `fig2Mesh`, `fig2InterfacePos`, `fig2_activeBulkRegion_slab_four`,
    `fig2_activeSurfaceRegion_slab_three`, `spatialLagrangeSubmodule`, `temporalPolySubmodule`,
    `spaceTimeTensorSubmodule`, `activeRefSpaceTimeFESpace`, `bulkSpaceTimeFESpace`,
    `surfaceSpaceTimeFESpace`, `coupledSpaceTimeFESpace`.
-/

@[expose] public section

namespace Papers.arxiv_2401_07807

/-! ### 1. Uniform Time Partition $I_n = [t_{n-1}, t_n]$ -/

section TimePartition

/-- Uniform time step $\Delta t = T / N$ on $[0, T]$ with $N$ steps. -/
noncomputable def timeStep (T : ℝ) (N : ℕ) : ℝ := T / (N : ℝ)

theorem timeStep_def (T : ℝ) (N : ℕ) : timeStep T N = T / (N : ℝ) := rfl

/-- When $0 < T$ and $0 < N$, the uniform time step $\Delta t = T / N$ is strictly positive. -/
theorem timeStep_pos {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) : 0 < timeStep T N :=
  div_pos hT (Nat.cast_pos.mpr hN)

/-- When $0 \le T$, the uniform time step $\Delta t = T / N$ is nonnegative. -/
theorem timeStep_nonneg {T : ℝ} (hT : 0 ≤ T) (N : ℕ) : 0 ≤ timeStep T N :=
  div_nonneg hT (Nat.cast_nonneg N)

@[simp, grind =]
theorem zero_timeStep (N : ℕ) : timeStep 0 N = 0 := by simp [timeStep_def]

@[simp, grind =]
theorem timeStep_one (T : ℝ) : timeStep T 1 = T := by simp [timeStep_def]

/-- The $k$-th uniform time node $t_k = k \Delta t$ on $[0, T]$. -/
noncomputable def timeNode (T : ℝ) (N k : ℕ) : ℝ := (k : ℝ) * timeStep T N

theorem timeNode_def (T : ℝ) (N k : ℕ) : timeNode T N k = (k : ℝ) * timeStep T N := rfl

@[simp, grind =]
theorem timeNode_zero (T : ℝ) (N : ℕ) : timeNode T N 0 = 0 := by simp [timeNode_def]

/-- For $0 < N$, the terminal node $t_N$ equals $T$. -/
theorem timeNode_self (T : ℝ) {N : ℕ} (hN : 0 < N) : timeNode T N N = T := by
  rw [timeNode_def, timeStep_def, mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne')]

/-- Consecutive time nodes satisfy $t_{k+1} - t_k = \Delta t$. -/
@[simp, grind =]
theorem timeNode_succ_sub (T : ℝ) (N k : ℕ) :
    timeNode T N (k + 1) - timeNode T N k = timeStep T N := by
  rw [timeNode_def, timeNode_def]; push_cast; ring

/-- Additive recurrence $t_{k+1} = t_k + \Delta t$ for uniform time nodes. -/
theorem timeNode_succ (T : ℝ) (N k : ℕ) :
    timeNode T N (k + 1) = timeNode T N k + timeStep T N := by
  linarith [timeNode_succ_sub T N k]

/-- When $0 \le T$, the sequence of time nodes $k \mapsto t_k$ is monotone. -/
theorem timeNode_mono {T : ℝ} (hT : 0 ≤ T) (N : ℕ) : Monotone (timeNode T N) :=
  fun _ _ hjk ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) (timeStep_nonneg hT N)

/-- When $0 < T$ and $0 < N$, the sequence of time nodes $k \mapsto t_k$ is strictly increasing. -/
theorem timeNode_strictMono {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) :
    StrictMono (timeNode T N) :=
  fun _ _ hjk ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hjk) (timeStep_pos hT hN)

/-- When $0 \le T$, every time node $t_k$ is nonnegative. -/
theorem timeNode_nonneg {T : ℝ} (hT : 0 ≤ T) (N k : ℕ) : 0 ≤ timeNode T N k :=
  mul_nonneg (Nat.cast_nonneg k) (timeStep_nonneg hT N)

/-- For $0 \le T$, $0 < N$, and $k \le N$, the node $t_k$ lies in $[0, T]$. -/
theorem timeNode_mem_Icc {T : ℝ} {N k : ℕ} (hT : 0 ≤ T) (hN : 0 < N) (hk : k ≤ N) :
    timeNode T N k ∈ Set.Icc 0 T :=
  ⟨timeNode_nonneg hT N k, (timeNode_mono hT N hk).trans_eq (timeNode_self T hN)⟩

/-- The $n$-th closed time slab $[t_n, t_{n+1}]$ (`0`-indexed `n : Fin N`, corresponding to the
$1$-indexed interval $I_{n+1} = [t_n, t_{n+1}]$). -/
noncomputable def timeSlab (T : ℝ) (N : ℕ) (n : Fin N) : Set ℝ :=
  Set.Icc (timeNode T N n.val) (timeNode T N (n.val + 1))

theorem timeSlab_def (T : ℝ) (N : ℕ) (n : Fin N) :
    timeSlab T N n = Set.Icc (timeNode T N n.val) (timeNode T N (n.val + 1)) := rfl

@[simp, grind =]
theorem mem_timeSlab_iff {T : ℝ} {N : ℕ} {n : Fin N} {t : ℝ} :
    t ∈ timeSlab T N n ↔ timeNode T N n.val ≤ t ∧ t ≤ timeNode T N (n.val + 1) := Iff.rfl

/-- Left endpoint membership $t_n \in I_{n+1}$ when $0 \le T$. -/
theorem left_mem_timeSlab {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (n : Fin N) :
    timeNode T N n.val ∈ timeSlab T N n :=
  ⟨le_rfl, timeNode_mono hT N (Nat.le_succ n.val)⟩

/-- Right endpoint membership $t_{n+1} \in I_{n+1}$ when $0 \le T$. -/
theorem right_mem_timeSlab {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (n : Fin N) :
    timeNode T N (n.val + 1) ∈ timeSlab T N n :=
  ⟨timeNode_mono hT N (Nat.le_succ n.val), le_rfl⟩

/-- Every uniform time slab is nonempty when $0 \le T$. -/
theorem timeSlab_nonempty {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (n : Fin N) :
    (timeSlab T N n).Nonempty :=
  ⟨timeNode T N n.val, left_mem_timeSlab hT n⟩

private lemma iUnion_fin_Icc_eq_Icc {a : ℕ → ℝ} (ha : Monotone a) :
    ∀ m : ℕ, (⋃ n : Fin (m + 1), Set.Icc (a n.val) (a (n.val + 1))) = Set.Icc (a 0) (a (m + 1))
  | 0 => by ext t; simp
  | m + 1 => by
      have split : (⋃ n : Fin (m + 2), Set.Icc (a n.val) (a (n.val + 1))) =
          (⋃ j : Fin (m + 1), Set.Icc (a j.val) (a (j.val + 1))) ∪
            Set.Icc (a (m + 1)) (a (m + 2)) := by
        ext t; simp only [Set.mem_iUnion, Set.mem_union]
        refine ⟨?_, ?_⟩
        · rintro ⟨n, hn⟩; revert hn
          exact Fin.lastCases (fun hn ↦ Or.inr (by simpa using hn))
            (fun j hn ↦ Or.inl ⟨j, by simpa using hn⟩) n
        · rintro (⟨j, hj⟩ | hlast)
          · exact ⟨j.castSucc, by simpa using hj⟩
          · exact ⟨Fin.last (m + 1), by simpa using hlast⟩
      rw [split, iUnion_fin_Icc_eq_Icc ha m]
      exact Set.Icc_union_Icc_eq_Icc (ha (Nat.zero_le (m + 1))) (ha (Nat.le_succ (m + 1)))

/-- For $0 \le T$ and $0 < N$, the union of the uniform time slabs `timeSlab T N n` over
`n : Fin N` equals `[0, T]`. -/
theorem biUnion_timeSlab_eq_Icc {T : ℝ} {N : ℕ} (hT : 0 ≤ T) (hN : 0 < N) :
    (⋃ n : Fin N, timeSlab T N n) = Set.Icc 0 T := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  simpa [timeSlab_def, timeNode_zero, timeNode_self T hN] using
    iUnion_fin_Icc_eq_Icc (timeNode_mono hT (m + 1)) m

end TimePartition

/-! ### 2. Level-Set Space-Time Domain and Time-Preserving Isoparametric Mapping -/

section IsoparametricGeometry

private lemma equiv_mem_image_iff {α β : Type*} (e : α ≃ β) (s : Set α) (y : β) :
    y ∈ e '' s ↔ e.symm y ∈ s :=
  ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

/-- Continuous level-set space-time bulk domain
$Q = \{(x, t) \in \tilde{\Omega} \times [0, T] \mid \phi(x, t) < 0\}$. -/
def levelSetSpaceTimeDomain {d : ℕ} (Ωtilde : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p | p.1 ∈ Ωtilde ∧ p.2 ∈ Set.Icc 0 T ∧ φ p < 0}

theorem levelSetSpaceTimeDomain_def {d : ℕ} (Ωtilde : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    levelSetSpaceTimeDomain Ωtilde T φ = {p | p.1 ∈ Ωtilde ∧ p.2 ∈ Set.Icc 0 T ∧ φ p < 0} := rfl

@[simp, grind =]
theorem mem_levelSetSpaceTimeDomain_iff {d : ℕ} {Ωtilde : Set (EuclideanSpace ℝ (Fin d))}
    {T : ℝ} {φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ levelSetSpaceTimeDomain Ωtilde T φ ↔
      p.1 ∈ Ωtilde ∧ p.2 ∈ Set.Icc 0 T ∧ φ p < 0 := Iff.rfl

/-- Spatial level-set slice $\Omega(t) = \{x \in \tilde{\Omega} \mid \phi(x, t) < 0\}$ at time $t$.
-/
def levelSetSpatialSlice {d : ℕ} (Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (t : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ Ωtilde | φ (x, t) < 0}

theorem levelSetSpatialSlice_def {d : ℕ} (Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (t : ℝ) :
    levelSetSpatialSlice Ωtilde φ t = {x ∈ Ωtilde | φ (x, t) < 0} := rfl

@[simp, grind =]
theorem mem_levelSetSpatialSlice_iff {d : ℕ} {Ωtilde : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ levelSetSpatialSlice Ωtilde φ t ↔ x ∈ Ωtilde ∧ φ (x, t) < 0 := Iff.rfl

/-- Fiber decomposition of `levelSetSpaceTimeDomain` into spatial level-set slices over
$t \in [0, T]$. -/
theorem levelSetSpaceTimeDomain_eq_slice {d : ℕ} (Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (T : ℝ) (φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    levelSetSpaceTimeDomain Ωtilde T φ =
      {p | p.2 ∈ Set.Icc 0 T ∧ p.1 ∈ levelSetSpatialSlice Ωtilde φ p.2} := by
  ext ⟨x, t⟩
  simp only [mem_levelSetSpaceTimeDomain_iff, Set.mem_ofPred_eq, mem_levelSetSpatialSlice_iff]
  tauto

/-- Time-preserving space-time bijection $\Theta_h^{\mathrm{st}} : \mathbb{R}^d \times \mathbb{R}
\simeq \mathbb{R}^d \times \mathbb{R}$ induced by a time-parametrized family of spatial bijections
`θ`, sending `(x, t) ↦ (θ t x, t)`. -/
def spaceTimeIsoMap {d : ℕ}
    (θ : ℝ → (EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d))) :
    (EuclideanSpace ℝ (Fin d) × ℝ) ≃ (EuclideanSpace ℝ (Fin d) × ℝ) where
  toFun p := (θ p.2 p.1, p.2)
  invFun q := ((θ q.2).symm q.1, q.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

theorem spaceTimeIsoMap_def {d : ℕ}
    (θ : ℝ → (EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d))) :
    spaceTimeIsoMap θ =
      { toFun := fun p ↦ (θ p.2 p.1, p.2)
        invFun := fun q ↦ ((θ q.2).symm q.1, q.2)
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun q ↦ by ext <;> simp } := rfl

@[simp, grind =]
theorem spaceTimeIsoMap_apply {d : ℕ}
    (θ : ℝ → (EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    spaceTimeIsoMap θ p = (θ p.2 p.1, p.2) := rfl

@[simp, grind =]
theorem spaceTimeIsoMap_symm_apply {d : ℕ}
    (θ : ℝ → (EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) × ℝ) :
    (spaceTimeIsoMap θ).symm q = ((θ q.2).symm q.1, q.2) := rfl

/-- The inverse of `spaceTimeIsoMap θ` is `spaceTimeIsoMap (fun t ↦ (θ t).symm)`. -/
theorem spaceTimeIsoMap_symm {d : ℕ}
    (θ : ℝ → (EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d))) :
    (spaceTimeIsoMap θ).symm = spaceTimeIsoMap (fun t ↦ (θ t).symm) := rfl

/-- `spaceTimeIsoMap θ` preserves the time coordinate. -/
@[grind =]
theorem spaceTimeIsoMap_snd {d : ℕ}
    (θ : ℝ → (EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    (spaceTimeIsoMap θ p).2 = p.2 := rfl

@[simp, grind =]
theorem spaceTimeIsoMap_refl {d : ℕ} :
    spaceTimeIsoMap (fun _ : ℝ ↦ Equiv.refl (EuclideanSpace ℝ (Fin d))) =
      Equiv.refl (EuclideanSpace ℝ (Fin d) × ℝ) := by
  ext ⟨x, t⟩ <;> rfl

/-- Predicate asserting that a space-time bijection $\Theta : \mathbb{R}^d \times \mathbb{R} \simeq
\mathbb{R}^d \times \mathbb{R}$ preserves the time coordinate `(Θ p).2 = p.2` everywhere. -/
def IsTimePreservingEquiv {d : ℕ}
    (Θ : (EuclideanSpace ℝ (Fin d) × ℝ) ≃ (EuclideanSpace ℝ (Fin d) × ℝ)) : Prop :=
  ∀ p, (Θ p).2 = p.2

theorem isTimePreservingEquiv_def {d : ℕ}
    (Θ : (EuclideanSpace ℝ (Fin d) × ℝ) ≃ (EuclideanSpace ℝ (Fin d) × ℝ)) :
    IsTimePreservingEquiv Θ = ∀ p, (Θ p).2 = p.2 := rfl

@[simp, grind =]
theorem isTimePreservingEquiv_iff {d : ℕ}
    {Θ : (EuclideanSpace ℝ (Fin d) × ℝ) ≃ (EuclideanSpace ℝ (Fin d) × ℝ)} :
    IsTimePreservingEquiv Θ ↔ ∀ p, (Θ p).2 = p.2 := Iff.rfl

/-- Every `spaceTimeIsoMap θ` is time-preserving. -/
theorem isTimePreservingEquiv_spaceTimeIsoMap {d : ℕ}
    (θ : ℝ → (EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d))) :
    IsTimePreservingEquiv (spaceTimeIsoMap θ) := fun _ ↦ rfl

/-- The inverse of a time-preserving space-time bijection is also time-preserving. -/
theorem IsTimePreservingEquiv.symm {d : ℕ}
    {Θ : (EuclideanSpace ℝ (Fin d) × ℝ) ≃ (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hΘ : IsTimePreservingEquiv Θ) : IsTimePreservingEquiv Θ.symm := fun q ↦ by
  have h := hΘ (Θ.symm q)
  rw [Θ.apply_symm_apply] at h
  exact h.symm

/-- A space-time bijection preserves the time coordinate if and only if it is induced via
`spaceTimeIsoMap` by a time-indexed family of spatial bijections. -/
theorem isTimePreservingEquiv_iff_exists_spaceTimeIsoMap {d : ℕ}
    {Θ : (EuclideanSpace ℝ (Fin d) × ℝ) ≃ (EuclideanSpace ℝ (Fin d) × ℝ)} :
    IsTimePreservingEquiv Θ ↔
      ∃ θ : ℝ → (EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d)),
        Θ = spaceTimeIsoMap θ := by
  refine ⟨fun hΘ ↦ ?_, fun ⟨θ, h⟩ ↦ h ▸ isTimePreservingEquiv_spaceTimeIsoMap θ⟩
  have hΘsymm : IsTimePreservingEquiv Θ.symm := hΘ.symm
  refine ⟨fun t ↦
    { toFun := fun x ↦ (Θ (x, t)).1
      invFun := fun y ↦ (Θ.symm (y, t)).1
      left_inv := fun x ↦ by
        dsimp only
        have hp : ((Θ (x, t)).1, t) = Θ (x, t) := Prod.ext rfl (hΘ (x, t)).symm
        rw [hp, Θ.symm_apply_apply]
      right_inv := fun y ↦ by
        dsimp only
        have hq : ((Θ.symm (y, t)).1, t) = Θ.symm (y, t) := Prod.ext rfl (hΘsymm (y, t)).symm
        rw [hq, Θ.apply_symm_apply] }, ?_⟩
  ext ⟨x, t⟩
  · rfl
  · exact hΘ (x, t)

/-- Mapped high-order discrete bulk spatial slice $\Omega^h(t) = \theta_t(\Omega^{\mathrm{lin}}(t))$
at time $t$. -/
def discreteBulkSlice {d : ℕ}
    (θ : ℝ → (EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d)))
    (Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (θ t) '' (Ωlin t)

theorem discreteBulkSlice_def {d : ℕ}
    (θ : ℝ → (EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d)))
    (Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    discreteBulkSlice θ Ωlin t = (θ t) '' (Ωlin t) := rfl

@[simp, grind =]
theorem mem_discreteBulkSlice_iff {d : ℕ}
    {θ : ℝ → (EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d))}
    {Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d))} {t : ℝ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ discreteBulkSlice θ Ωlin t ↔ (θ t).symm y ∈ Ωlin t :=
  equiv_mem_image_iff (θ t) (Ωlin t) y

@[simp, grind =]
theorem discreteBulkSlice_refl {d : ℕ}
    (Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    discreteBulkSlice (fun _ ↦ Equiv.refl _) Ωlin t = Ωlin t := by
  simp [discreteBulkSlice_def]

/-- Piecewise-linear reference bulk space-time slab
$Q^{\mathrm{lin}, n} = \bigcup_{t \in I_n} \Omega^{\mathrm{lin}}(t) \times \{t\}$. -/
def linBulkSlab {d : ℕ} (Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d))) (In : Set ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p | p.2 ∈ In ∧ p.1 ∈ Ωlin p.2}

theorem linBulkSlab_def {d : ℕ} (Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d))) (In : Set ℝ) :
    linBulkSlab Ωlin In = {p | p.2 ∈ In ∧ p.1 ∈ Ωlin p.2} := rfl

@[simp, grind =]
theorem mem_linBulkSlab_iff {d : ℕ} {Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d))} {In : Set ℝ}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ linBulkSlab Ωlin In ↔ p.2 ∈ In ∧ p.1 ∈ Ωlin p.2 := Iff.rfl

/-- Equivalence of `linBulkSlab` with the indexed slice union
$\bigcup_{t \in I_n} \Omega^{\mathrm{lin}}(t) \times \{t\}$. -/
theorem linBulkSlab_eq_biUnion {d : ℕ} (Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d))) (In : Set ℝ) :
    linBulkSlab Ωlin In = ⋃ t ∈ In, Ωlin t ×ˢ ({t} : Set ℝ) := by
  ext ⟨x, t⟩; simp [and_comm]

/-- Mapped high-order discrete bulk space-time slab
$Q^{h, n} = \Theta_h^{\mathrm{st}}(Q^{\mathrm{lin}, n})$. -/
def discreteBulkSlab {d : ℕ}
    (θ : ℝ → (EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d)))
    (Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d))) (In : Set ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (spaceTimeIsoMap θ) '' (linBulkSlab Ωlin In)

theorem discreteBulkSlab_def {d : ℕ}
    (θ : ℝ → (EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d)))
    (Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d))) (In : Set ℝ) :
    discreteBulkSlab θ Ωlin In = (spaceTimeIsoMap θ) '' (linBulkSlab Ωlin In) := rfl

/-- Slice-to-slab consistency for the discrete bulk geometry:
$Q^{h, n} = \{(x, t) \mid t \in I_n \wedge x \in \Omega^h(t)\}$. -/
theorem discreteBulkSlab_eq_slice {d : ℕ}
    (θ : ℝ → (EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d)))
    (Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d))) (In : Set ℝ) :
    discreteBulkSlab θ Ωlin In = {p | p.2 ∈ In ∧ p.1 ∈ discreteBulkSlice θ Ωlin p.2} := by
  ext ⟨y, t⟩
  rw [discreteBulkSlab_def, equiv_mem_image_iff]
  simp

@[simp, grind =]
theorem mem_discreteBulkSlab_iff {d : ℕ}
    {θ : ℝ → (EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d))}
    {Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d))} {In : Set ℝ}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ discreteBulkSlab θ Ωlin In ↔ p.2 ∈ In ∧ p.1 ∈ discreteBulkSlice θ Ωlin p.2 := by
  rw [discreteBulkSlab_eq_slice]; rfl

@[simp, grind =]
theorem discreteBulkSlab_refl {d : ℕ}
    (Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d))) (In : Set ℝ) :
    discreteBulkSlab (fun _ ↦ Equiv.refl _) Ωlin In = linBulkSlab Ωlin In := by
  ext p; simp

/-- Mapped high-order discrete surface slice
$\Gamma^h(t) = \theta_t(\partial \Omega^{\mathrm{lin}}(t))$ at time $t$. -/
def discreteSurfaceSlice {d : ℕ}
    (θ : ℝ → (EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d)))
    (Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (θ t) '' (frontier (Ωlin t))

theorem discreteSurfaceSlice_def {d : ℕ}
    (θ : ℝ → (EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d)))
    (Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    discreteSurfaceSlice θ Ωlin t = (θ t) '' (frontier (Ωlin t)) := rfl

@[simp, grind =]
theorem mem_discreteSurfaceSlice_iff {d : ℕ}
    {θ : ℝ → (EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d))}
    {Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d))} {t : ℝ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ discreteSurfaceSlice θ Ωlin t ↔ (θ t).symm y ∈ frontier (Ωlin t) :=
  equiv_mem_image_iff (θ t) (frontier (Ωlin t)) y

@[simp, grind =]
theorem discreteSurfaceSlice_refl {d : ℕ}
    (Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    discreteSurfaceSlice (fun _ ↦ Equiv.refl _) Ωlin t = frontier (Ωlin t) := by
  simp [discreteSurfaceSlice_def]

/-- Piecewise-linear reference surface space-time slab
$\Gamma^{\mathrm{lin}, n} = \bigcup_{t \in I_n} \partial \Omega^{\mathrm{lin}}(t) \times \{t\}$. -/
def linSurfaceSlab {d : ℕ} (Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d))) (In : Set ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p | p.2 ∈ In ∧ p.1 ∈ frontier (Ωlin p.2)}

theorem linSurfaceSlab_def {d : ℕ} (Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d))) (In : Set ℝ) :
    linSurfaceSlab Ωlin In = {p | p.2 ∈ In ∧ p.1 ∈ frontier (Ωlin p.2)} := rfl

@[simp, grind =]
theorem mem_linSurfaceSlab_iff {d : ℕ} {Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d))} {In : Set ℝ}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ linSurfaceSlab Ωlin In ↔ p.2 ∈ In ∧ p.1 ∈ frontier (Ωlin p.2) := Iff.rfl

/-- Equivalence of `linSurfaceSlab` with the indexed slice union
$\bigcup_{t \in I_n} \partial \Omega^{\mathrm{lin}}(t) \times \{t\}$. -/
theorem linSurfaceSlab_eq_biUnion {d : ℕ} (Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d)))
    (In : Set ℝ) :
    linSurfaceSlab Ωlin In = ⋃ t ∈ In, frontier (Ωlin t) ×ˢ ({t} : Set ℝ) := by
  ext ⟨x, t⟩; simp [and_comm]

/-- Mapped high-order discrete surface space-time slab
$\Gamma^{h, n} = \Theta_h^{\mathrm{st}}(\Gamma^{\mathrm{lin}, n})$. -/
def discreteSurfaceSlab {d : ℕ}
    (θ : ℝ → (EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d)))
    (Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d))) (In : Set ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (spaceTimeIsoMap θ) '' (linSurfaceSlab Ωlin In)

theorem discreteSurfaceSlab_def {d : ℕ}
    (θ : ℝ → (EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d)))
    (Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d))) (In : Set ℝ) :
    discreteSurfaceSlab θ Ωlin In = (spaceTimeIsoMap θ) '' (linSurfaceSlab Ωlin In) := rfl

/-- Slice-to-slab consistency for the discrete surface geometry:
$\Gamma^{h, n} = \{(x, t) \mid t \in I_n \wedge x \in \Gamma^h(t)\}$. -/
theorem discreteSurfaceSlab_eq_slice {d : ℕ}
    (θ : ℝ → (EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d)))
    (Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d))) (In : Set ℝ) :
    discreteSurfaceSlab θ Ωlin In =
      {p | p.2 ∈ In ∧ p.1 ∈ discreteSurfaceSlice θ Ωlin p.2} := by
  ext ⟨y, t⟩
  rw [discreteSurfaceSlab_def, equiv_mem_image_iff]
  simp

@[simp, grind =]
theorem mem_discreteSurfaceSlab_iff {d : ℕ}
    {θ : ℝ → (EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d))}
    {Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d))} {In : Set ℝ}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ discreteSurfaceSlab θ Ωlin In ↔
      p.2 ∈ In ∧ p.1 ∈ discreteSurfaceSlice θ Ωlin p.2 := by
  rw [discreteSurfaceSlab_eq_slice]; rfl

@[simp, grind =]
theorem discreteSurfaceSlab_refl {d : ℕ}
    (Ωlin : ℝ → Set (EuclideanSpace ℝ (Fin d))) (In : Set ℝ) :
    discreteSurfaceSlab (fun _ ↦ Equiv.refl _) Ωlin In = linSurfaceSlab Ωlin In := by
  ext p; simp

end IsoparametricGeometry

/-! ### 3. Active Space-Time Prisms, Regions $\mathcal{E}(\cdot)$, and Figure 2 Witness -/

section ActiveRegions

/-- Finite set of active spatial simplices $K \in \mathcal{T}_h$ whose space-time prism
$K \times I_n$ intersects the reference space-time set `S_st`. -/
noncomputable def activePrismFinset {d : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (In : Set ℝ) (S_st : Set (EuclideanSpace ℝ (Fin d) × ℝ)) :
    Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) := by
  classical
  exact mesh.filter (fun K ↦ ((K.closedInterior ×ˢ In) ∩ S_st).Nonempty)

@[simp, grind =]
theorem mem_activePrismFinset_iff {d : ℕ}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    {In : Set ℝ} {S_st : Set (EuclideanSpace ℝ (Fin d) × ℝ)}
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} :
    K ∈ activePrismFinset mesh In S_st ↔
      K ∈ mesh ∧ ((K.closedInterior ×ˢ In) ∩ S_st).Nonempty := by
  unfold activePrismFinset; classical exact Finset.mem_filter

/-- Every active simplex belongs to the background spatial mesh. -/
theorem activePrismFinset_subset {d : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (In : Set ℝ) (S_st : Set (EuclideanSpace ℝ (Fin d) × ℝ)) :
    activePrismFinset mesh In S_st ⊆ mesh :=
  fun _ hK ↦ (mem_activePrismFinset_iff.mp hK).1

/-- Monotonicity of `activePrismFinset` with respect to the target space-time set. -/
theorem activePrismFinset_mono {d : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (In : Set ℝ) {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (h : S₁ ⊆ S₂) :
    activePrismFinset mesh In S₁ ⊆ activePrismFinset mesh In S₂ := fun _ hK ↦ by
  obtain ⟨hmesh, hne⟩ := mem_activePrismFinset_iff.mp hK
  exact mem_activePrismFinset_iff.mpr ⟨hmesh, hne.mono (Set.inter_subset_inter_right _ h)⟩

/-- Active space-time prism region
$\mathcal{E}(S_{\mathrm{st}}) = \bigcup \{K \times I_n \mid K \in \mathcal{T}_h,\;
(K \times I_n) \cap S_{\mathrm{st}} \neq \varnothing\}$. -/
noncomputable def activeSpaceTimeRegion {d : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (In : Set ℝ) (S_st : Set (EuclideanSpace ℝ (Fin d) × ℝ)) :
    Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  ⋃ K ∈ activePrismFinset mesh In S_st, K.closedInterior ×ˢ In

theorem activeSpaceTimeRegion_def {d : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (In : Set ℝ) (S_st : Set (EuclideanSpace ℝ (Fin d) × ℝ)) :
    activeSpaceTimeRegion mesh In S_st =
      ⋃ K ∈ activePrismFinset mesh In S_st, K.closedInterior ×ˢ In := rfl

@[simp, grind =]
theorem mem_activeSpaceTimeRegion_iff {d : ℕ}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    {In : Set ℝ} {S_st : Set (EuclideanSpace ℝ (Fin d) × ℝ)}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ activeSpaceTimeRegion mesh In S_st ↔
      ∃ K ∈ mesh, ((K.closedInterior ×ˢ In) ∩ S_st).Nonempty ∧
        p ∈ K.closedInterior ×ˢ In := by
  simp only [activeSpaceTimeRegion_def, Set.mem_iUnion, mem_activePrismFinset_iff, Set.mem_prod]
  exact ⟨fun ⟨K, ⟨hK, hne⟩, hp1, hp2⟩ ↦ ⟨K, hK, hne, hp1, hp2⟩,
    fun ⟨K, hK, hne, hp1, hp2⟩ ↦ ⟨K, ⟨hK, hne⟩, hp1, hp2⟩⟩

/-- When `S_st` is covered by the background space-time cylinder
$(\bigcup_{K \in \mathcal{T}_h} K) \times I_n$, `S_st` is contained in its active region
`activeSpaceTimeRegion mesh In S_st`. -/
theorem subset_activeSpaceTimeRegion {d : ℕ}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    {In : Set ℝ} {S_st : Set (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hcov : S_st ⊆ (⋃ K ∈ mesh, K.closedInterior) ×ˢ In) :
    S_st ⊆ activeSpaceTimeRegion mesh In S_st := fun p hp ↦ by
  obtain ⟨hp1, hp2⟩ := hcov hp
  simp only [Set.mem_iUnion] at hp1
  obtain ⟨K, hKmesh, hpK⟩ := hp1
  exact mem_activeSpaceTimeRegion_iff.mpr ⟨K, hKmesh, ⟨p, ⟨hpK, hp2⟩, hp⟩, hpK, hp2⟩

/-- Monotonicity of `activeSpaceTimeRegion` in the space-time target set `S_st`. -/
theorem activeSpaceTimeRegion_mono {d : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (In : Set ℝ) {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (h : S₁ ⊆ S₂) :
    activeSpaceTimeRegion mesh In S₁ ⊆ activeSpaceTimeRegion mesh In S₂ := fun _ hp ↦ by
  obtain ⟨K, hKmesh, hne, hpK⟩ := mem_activeSpaceTimeRegion_iff.mp hp
  exact mem_activeSpaceTimeRegion_iff.mpr
    ⟨K, hKmesh, hne.mono (Set.inter_subset_inter_right _ h), hpK⟩

/-- Every active space-time region lies inside the background mesh cylinder
$(\bigcup_{K \in \mathcal{T}_h} K) \times I_n$. -/
theorem activeSpaceTimeRegion_subset_background {d : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (In : Set ℝ) (S_st : Set (EuclideanSpace ℝ (Fin d) × ℝ)) :
    activeSpaceTimeRegion mesh In S_st ⊆ (⋃ K ∈ mesh, K.closedInterior) ×ˢ In := fun _ hp ↦ by
  obtain ⟨K, hKmesh, -, hpK, hpIn⟩ := mem_activeSpaceTimeRegion_iff.mp hp
  exact ⟨Set.mem_biUnion hKmesh hpK, hpIn⟩

end ActiveRegions

/-! ### 4. Concrete 1D Space-Time Witness (Figure 2) -/

section Figure2Witness

/-- Linear equivalence $\mathbb{R} \simeq_{\mathbb{R}} \mathrm{EuclideanSpace}\;\mathbb{R}\;
(\mathrm{Fin}\;1)$ identifying scalars with $1$-vectors. -/
noncomputable def realToEuclidOne : ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun r := WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  invFun x := x 0
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i; rfl

@[simp, grind =]
theorem realToEuclidOne_apply_zero (r : ℝ) : realToEuclidOne r 0 = r := rfl

@[simp, grind =]
theorem realToEuclidOne_symm_apply (x : EuclideanSpace ℝ (Fin 1)) :
    realToEuclidOne.symm x = x 0 := rfl

private noncomputable def realToEuclidOneHomeomorph : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) where
  toEquiv := realToEuclidOne.toEquiv
  continuous_toFun :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ : Fin 1 ↦ continuous_id)
  continuous_invFun := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0

/-- A $1$-simplex $[a, b]$ in `EuclideanSpace ℝ (Fin 1)` constructed by mapping
`Affine.Simplex.intervalSimplex a b hab` along `realToEuclidOne`. -/
noncomputable def intervalSimplexEuclidOne (a b : ℝ) (hab : a ≠ b) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1 :=
  (Affine.Simplex.intervalSimplex a b hab).map
    realToEuclidOne.toAffineEquiv.toAffineMap
    (show Function.Injective realToEuclidOne.toAffineEquiv.toAffineMap from
      realToEuclidOne.injective)

@[simp]
theorem intervalSimplexEuclidOne_points_zero (a b : ℝ) (hab : a ≠ b) :
    (intervalSimplexEuclidOne a b hab).points 0 = realToEuclidOne a := rfl

@[simp]
theorem intervalSimplexEuclidOne_points_one (a b : ℝ) (hab : a ≠ b) :
    (intervalSimplexEuclidOne a b hab).points 1 = realToEuclidOne b := rfl

/-- Closed interior characterization of `intervalSimplexEuclidOne a b hab`. -/
@[simp]
theorem closedInterior_intervalSimplexEuclidOne (a b : ℝ) (hab : a ≠ b) :
    (intervalSimplexEuclidOne a b hab).closedInterior =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (min a b) (max a b)} := by
  rw [intervalSimplexEuclidOne, Affine.Simplex.closedInterior_map,
    Affine.Simplex.intervalSimplex_closedInterior]
  ext x
  simp only [LinearEquiv.coe_toAffineEquiv, AffineEquiv.coe_toAffineMap, Set.mem_image,
    Set.mem_ofPred_eq]
  exact ⟨by rintro ⟨r, hr, rfl⟩; exact hr, fun hx ↦ ⟨x 0, hx, realToEuclidOne.right_inv x⟩⟩

/-- The $j$-th unit spatial cell $[j, j + 1]$ (`j : Fin 10`) on $[0, 10]$ in Figure 2. -/
noncomputable def fig2Cell (j : Fin 10) : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1 :=
  intervalSimplexEuclidOne (j.val : ℝ) ((j.val : ℝ) + 1) (by linarith)

@[simp]
theorem closedInterior_fig2Cell (j : Fin 10) :
    (fig2Cell j).closedInterior =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (j.val : ℝ) ((j.val : ℝ) + 1)} := by
  rw [fig2Cell, closedInterior_intervalSimplexEuclidOne, min_eq_left (by linarith),
    max_eq_right (by linarith)]

/-- Distinct grid indices yield distinct 1D cells in `fig2Cell`. -/
theorem fig2Cell_injective : Function.Injective fig2Cell := fun j₁ j₂ h ↦ by
  have h0 : (fig2Cell j₁).points 0 0 = (fig2Cell j₂).points 0 0 := by rw [h]
  simp only [fig2Cell, intervalSimplexEuclidOne_points_zero, realToEuclidOne_apply_zero,
    Nat.cast_inj] at h0
  exact Fin.ext h0

/-- The 10-element uniform 1D background mesh on $[0, 10]$ from Figure 2. -/
noncomputable def fig2Mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1) :=
  Finset.univ.map ⟨fig2Cell, fig2Cell_injective⟩

@[simp, grind =]
theorem mem_fig2Mesh_iff {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1} :
    K ∈ fig2Mesh ↔ ∃ j : Fin 10, fig2Cell j = K := by simp [fig2Mesh]

@[simp]
theorem card_fig2Mesh : fig2Mesh.card = 10 := by simp [fig2Mesh]

/-- Piecewise-linear interface trajectory $\gamma(t)$ interpolating the Figure 2 knots
$(0, 6.5)$, $(1, 5.5)$, $(2, 5.3)$, $(3, 3.9)$, and $(4, 3.1)$ (under `x ↦ 10 - x`). -/
noncomputable def fig2InterfacePos (t : ℝ) : ℝ :=
  if t ≤ 1 then 6.5 - t
  else if t ≤ 2 then 5.5 - 0.2 * (t - 1)
  else if t ≤ 3 then 5.3 - 1.4 * (t - 2)
  else 3.9 - 0.8 * (t - 3)

theorem fig2InterfacePos_def (t : ℝ) :
    fig2InterfacePos t =
      if t ≤ 1 then 6.5 - t
      else if t ≤ 2 then 5.5 - 0.2 * (t - 1)
      else if t ≤ 3 then 5.3 - 1.4 * (t - 2)
      else 3.9 - 0.8 * (t - 3) := rfl

@[simp]
theorem fig2InterfacePos_zero : fig2InterfacePos 0 = 6.5 := by norm_num [fig2InterfacePos_def]

@[simp]
theorem fig2InterfacePos_one : fig2InterfacePos 1 = 5.5 := by norm_num [fig2InterfacePos_def]

@[simp]
theorem fig2InterfacePos_two : fig2InterfacePos 2 = 5.3 := by norm_num [fig2InterfacePos_def]

@[simp]
theorem fig2InterfacePos_three : fig2InterfacePos 3 = 3.9 := by norm_num [fig2InterfacePos_def]

@[simp]
theorem fig2InterfacePos_four : fig2InterfacePos 4 = 3.1 := by norm_num [fig2InterfacePos_def]

private lemma fig2InterfacePos_bounds_slab_three {t : ℝ} (ht : t ∈ Set.Icc (2 : ℝ) 3) :
    3.9 ≤ fig2InterfacePos t ∧ fig2InterfacePos t ≤ 5.3 := by
  rcases ht with ⟨ht2, ht3⟩; rw [fig2InterfacePos_def]; split_ifs <;> constructor <;> linarith

private lemma fig2InterfacePos_bounds_slab_four {t : ℝ} (ht : t ∈ Set.Icc (3 : ℝ) 4) :
    3.1 ≤ fig2InterfacePos t ∧ fig2InterfacePos t ≤ 3.9 := by
  rcases ht with ⟨ht3, ht4⟩; rw [fig2InterfacePos_def]; split_ifs <;> constructor <;> linarith

/-- Global sublevel slice $\{x \in \mathbb{R}^1 \mid \gamma(t) < x_0\}$ whose restriction to
$[0, 10]$ is $\Omega^{\mathrm{lin}}(t) = (\gamma(t), 10]$ and whose frontier in $\mathbb{R}^1$ is
the interface $\{x \mid x_0 = \gamma(t)\}$. -/
noncomputable def fig2UnboundedBulkSlice (t : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | fig2InterfacePos t < x 0}

/-- Bounded Figure 2 spatial bulk slice $\Omega^{\mathrm{lin}}(t) = \{x \mid x_0 \in
(\gamma(t), 10]\}$ inside the background domain $[0, 10]$. -/
noncomputable def fig2BulkSlice (t : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Ioc (fig2InterfacePos t) 10}

/-- Figure 2 spatial interface slice $\Gamma^{\mathrm{lin}}(t) = \{x \mid x_0 = \gamma(t)\}$. -/
noncomputable def fig2InterfaceSlice (t : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 = fig2InterfacePos t}

/-- The topological frontier of `fig2UnboundedBulkSlice t` is `fig2InterfaceSlice t`. -/
theorem frontier_fig2UnboundedBulkSlice (t : ℝ) :
    frontier (fig2UnboundedBulkSlice t) = fig2InterfaceSlice t := by
  have himg : fig2UnboundedBulkSlice t =
      realToEuclidOneHomeomorph '' Set.Ioi (fig2InterfacePos t) := by
    ext x
    simp only [fig2UnboundedBulkSlice, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ioi,
      realToEuclidOneHomeomorph]
    exact ⟨fun hx ↦ ⟨x 0, hx, realToEuclidOne.right_inv x⟩, by rintro ⟨r, hr, rfl⟩; exact hr⟩
  rw [himg, ← realToEuclidOneHomeomorph.image_frontier, frontier_Ioi]
  ext x
  simp only [Set.image_singleton, Set.mem_singleton_iff, fig2InterfaceSlice, Set.mem_ofPred_eq,
    realToEuclidOneHomeomorph]
  exact ⟨by rintro rfl; rfl, fun hx ↦ by rw [← hx]; exact (realToEuclidOne.right_inv x).symm⟩

/-- `linSurfaceSlab fig2UnboundedBulkSlice In` equals the interface graph
$\{(x, t) \mid t \in I_n \wedge x_0 = \gamma(t)\}$. -/
theorem linSurfaceSlab_fig2UnboundedBulkSlice (In : Set ℝ) :
    linSurfaceSlab fig2UnboundedBulkSlice In =
      {p | p.2 ∈ In ∧ p.1 0 = fig2InterfacePos p.2} := by
  ext p; simp [linSurfaceSlab_def, frontier_fig2UnboundedBulkSlice, fig2InterfaceSlice]

/-- Time slab 3 (`0`-indexed `2 : Fin 4`) on $[0, 4]$ with $N = 4$ is $[2, 3]$. -/
theorem fig2_timeSlab_three : timeSlab 4 4 ⟨2, by omega⟩ = Set.Icc 2 3 := by
  norm_num [timeSlab_def, timeNode_def, timeStep_def]

/-- Time slab 4 (`0`-indexed `3 : Fin 4`) on $[0, 4]$ with $N = 4$ is $[3, 4]$. -/
theorem fig2_timeSlab_four : timeSlab 4 4 ⟨3, by omega⟩ = Set.Icc 3 4 := by
  norm_num [timeSlab_def, timeNode_def, timeStep_def]

private lemma biUnion_Ico_Icc_eq_Icc (a : ℕ) :
    ∀ k : ℕ, (⋃ j ∈ Finset.Ico a (a + k + 1), Set.Icc (j : ℝ) ((j : ℝ) + 1)) =
      Set.Icc (a : ℝ) ((a + k + 1 : ℕ) : ℝ)
  | 0 => by simp
  | k + 1 => by
      have hico : Finset.Ico a (a + (k + 1) + 1) =
          insert (a + k + 1) (Finset.Ico a (a + k + 1)) := by ext m; simp; omega
      have hc : ((a + (k + 1) + 1 : ℕ) : ℝ) = ((a + k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hico, Finset.set_biUnion_insert, biUnion_Ico_Icc_eq_Icc a k, Set.union_comm, hc]
      exact Set.Icc_union_Icc_eq_Icc (by exact_mod_cast (by omega : a ≤ a + k + 1)) (by linarith)

/-- **Figure 2 bulk active region on slab 4 (`[3, 4]`)**: on the 10-cell mesh of $[0, 10]$ with
bounded slice $\Omega^{\mathrm{lin}}(t) = (\gamma(t), 10]$, the active bulk region
$\mathcal{E}(Q^{\mathrm{lin}, 4})$ is the rectangle $[3, 10] \times [3, 4]$. -/
theorem fig2_activeBulkRegion_slab_four :
    activeSpaceTimeRegion fig2Mesh (Set.Icc 3 4) (linBulkSlab fig2BulkSlice (Set.Icc 3 4)) =
      {p : EuclideanSpace ℝ (Fin 1) × ℝ |
        p.1 0 ∈ Set.Icc 3 10 ∧ p.2 ∈ Set.Icc 3 4} := by
  have hcell : ∀ j : Fin 10,
      (((fig2Cell j).closedInterior ×ˢ Set.Icc (3 : ℝ) 4) ∩
        linBulkSlab fig2BulkSlice (Set.Icc 3 4)).Nonempty ↔ 3 ≤ j.val := fun j ↦ by
    refine ⟨?_, fun hj ↦ ?_⟩
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, -, hxbulk⟩
      rw [closedInterior_fig2Cell] at hx
      simp only [fig2BulkSlice, Set.mem_ofPred_eq, Set.mem_Ioc] at hxbulk
      have hlt : (2 : ℝ) < (j.val : ℝ) :=
        by linarith [(fig2InterfacePos_bounds_slab_four ht).1, hx.2, hxbulk.1]
      exact_mod_cast (show 2 < j.val by exact_mod_cast hlt)
    · refine ⟨(realToEuclidOne ((j.val : ℝ) + 1), 4), ⟨?_, by norm_num⟩, ?_⟩
      · rw [closedInterior_fig2Cell]
        simp only [Set.mem_ofPred_eq, realToEuclidOne_apply_zero, Set.mem_Icc]
        exact ⟨by linarith, le_rfl⟩
      · simp only [mem_linBulkSlab_iff, Set.mem_Icc, fig2BulkSlice, Set.mem_ofPred_eq,
          realToEuclidOne_apply_zero, Set.mem_Ioc, fig2InterfacePos_four]
        have hj3 : (3 : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hj
        have hj9 : (j.val : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
        exact ⟨⟨by norm_num, le_rfl⟩, by linarith, by linarith⟩
  ext ⟨x, t⟩
  simp only [mem_activeSpaceTimeRegion_iff, mem_fig2Mesh_iff, Set.mem_prod, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨K, ⟨j, rfl⟩, hne, hx, ht⟩
    have hj3 : (3 : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast (hcell j).mp hne
    have hj9 : (j.val : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    rw [closedInterior_fig2Cell] at hx
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ht⟩
  · rintro ⟨hx, ht⟩
    have hunion : x 0 ∈ ⋃ m ∈ Finset.Ico (3 : ℕ) 10, Set.Icc (m : ℝ) ((m : ℝ) + 1) := by
      have heq := biUnion_Ico_Icc_eq_Icc 3 6
      rw [show (3 + 6 + 1 : ℕ) = 10 from rfl] at heq
      push_cast at heq
      rwa [heq]
    simp only [Set.mem_iUnion, Finset.mem_Ico] at hunion
    obtain ⟨m, ⟨hm3, hm10⟩, hxm⟩ := hunion
    refine ⟨fig2Cell ⟨m, hm10⟩, ⟨⟨m, hm10⟩, rfl⟩, (hcell ⟨m, hm10⟩).mpr hm3, ?_, ht⟩
    rwa [closedInterior_fig2Cell]

/-- **Figure 2 surface active region on slab 3 (`[2, 3]`)**: on the 10-cell mesh of $[0, 10]$,
the active surface region $\mathcal{E}(\Gamma^{\mathrm{lin}, 3})$ is the rectangle
$[3, 6] \times [2, 3]$. -/
theorem fig2_activeSurfaceRegion_slab_three :
    activeSpaceTimeRegion fig2Mesh (Set.Icc 2 3)
        (linSurfaceSlab fig2UnboundedBulkSlice (Set.Icc 2 3)) =
      {p : EuclideanSpace ℝ (Fin 1) × ℝ |
        p.1 0 ∈ Set.Icc 3 6 ∧ p.2 ∈ Set.Icc 2 3} := by
  have hcell : ∀ j : Fin 10,
      (((fig2Cell j).closedInterior ×ˢ Set.Icc (2 : ℝ) 3) ∩
        linSurfaceSlab fig2UnboundedBulkSlice (Set.Icc 2 3)).Nonempty ↔
        3 ≤ j.val ∧ j.val ≤ 5 := fun j ↦ by
    rw [linSurfaceSlab_fig2UnboundedBulkSlice]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, -, hxsurf⟩
      rw [closedInterior_fig2Cell] at hx
      have hbd := fig2InterfacePos_bounds_slab_three ht
      have h1 : (2 : ℝ) < (j.val : ℝ) := by linarith [hx.2, hxsurf, hbd.1]
      have h2 : (j.val : ℝ) < 6 := by linarith [hx.1, hxsurf, hbd.2]
      exact ⟨by exact_mod_cast (show 2 < j.val by exact_mod_cast h1),
        Nat.le_of_lt_succ (by exact_mod_cast h2)⟩
    · rintro ⟨hj3, hj5⟩
      rcases (by omega : j.val = 3 ∨ j.val = 4 ∨ j.val = 5) with hj | hj | hj
      · refine ⟨(realToEuclidOne 3.9, 3), ⟨?_, by norm_num⟩, by norm_num, by simp⟩
        rw [closedInterior_fig2Cell, hj]; norm_num
      · refine ⟨(realToEuclidOne 4.6, 5 / 2), ⟨?_, by norm_num⟩, by norm_num, ?_⟩
        · rw [closedInterior_fig2Cell, hj]; norm_num
        · norm_num [fig2InterfacePos_def]
      · refine ⟨(realToEuclidOne 5.3, 2), ⟨?_, by norm_num⟩, by norm_num, by simp⟩
        rw [closedInterior_fig2Cell, hj]; norm_num
  ext ⟨x, t⟩
  simp only [mem_activeSpaceTimeRegion_iff, mem_fig2Mesh_iff, Set.mem_prod, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨K, ⟨j, rfl⟩, hne, hx, ht⟩
    obtain ⟨hj3, hj5⟩ := (hcell j).mp hne
    have hj3' : (3 : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hj3
    have hj5' : (j.val : ℝ) ≤ 5 := by exact_mod_cast hj5
    rw [closedInterior_fig2Cell] at hx
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ht⟩
  · rintro ⟨hx, ht⟩
    have hunion : x 0 ∈ ⋃ m ∈ Finset.Ico (3 : ℕ) 6, Set.Icc (m : ℝ) ((m : ℝ) + 1) := by
      have heq := biUnion_Ico_Icc_eq_Icc 3 2
      rw [show (3 + 2 + 1 : ℕ) = 6 from rfl] at heq
      push_cast at heq
      rwa [heq]
    simp only [Set.mem_iUnion, Finset.mem_Ico] at hunion
    obtain ⟨m, ⟨hm3, hm6⟩, hxm⟩ := hunion
    refine ⟨fig2Cell ⟨m, by omega⟩, ⟨⟨m, by omega⟩, rfl⟩,
      (hcell ⟨m, by omega⟩).mpr ⟨hm3, Nat.le_of_lt_succ hm6⟩, ?_, ht⟩
    rwa [closedInterior_fig2Cell]

end Figure2Witness

/-! ### 5. Tensor-Product and Isoparametric Space-Time Finite Element Spaces -/

section FiniteElementSpaces

local notation "SpatialVec(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "SpatialMesh(" d ")" => Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
local notation "SpatialIso(" d ")" => ℝ → (EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d))

private lemma continuous_eval_ofLp {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    Continuous (fun x : SpatialVec(d) ↦ MvPolynomial.eval x.ofLp p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact continuous_const
  | add p₁ p₂ ih₁ ih₂ => simp only [map_add]; exact Continuous.add ih₁ ih₂
  | mul_X q i ih =>
      simp only [map_mul, MvPolynomial.eval_X]
      exact Continuous.mul ih (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)

private lemma continuous_of_mem_polyFunSubmodule {d ks : ℕ} {f : SpatialVec(d) → ℝ}
    (hf : f ∈ Module.polyFunSubmodule SpatialVec(d) ks) : Continuous f := by
  obtain ⟨p, -, hfp⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hf
  exact funext hfp ▸ continuous_eval_ofLp p

/-- Continuous spatial Lagrange finite element submodule $V_h^{k_s}$ of degree at most $k_s$ on a
simplicial mesh `mesh` over `Ωtilde`: functions vanishing outside `closure Ωtilde` and outside
$\bigcup_{K \in \mathcal{T}_h} K$, continuous on `closure Ωtilde`, whose restriction to each
`K.closedInterior` (`K ∈ mesh`) coincides with a polynomial in
`Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) ks`. -/
noncomputable def spatialLagrangeSubmodule {d : ℕ} (Ωtilde : Set SpatialVec(d))
    (mesh : SpatialMesh(d)) (ks : ℕ) : Submodule ℝ (SpatialVec(d) → ℝ) where
  carrier := {f | (∀ x, x ∉ closure Ωtilde → f x = 0) ∧
    (∀ x, x ∉ ⋃ K ∈ mesh, K.closedInterior → f x = 0) ∧
    ContinuousOn f (closure Ωtilde) ∧
    ∀ K ∈ mesh, ∃ p ∈ Module.polyFunSubmodule SpatialVec(d) ks,
      ∀ x ∈ K.closedInterior, f x = p x}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, continuousOn_const,
    fun _ _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩⟩
  add_mem' {f g} hf hg :=
    ⟨fun x hx ↦ by simp [hf.1 x hx, hg.1 x hx], fun x hx ↦ by simp [hf.2.1 x hx, hg.2.1 x hx],
      hf.2.2.1.add hg.2.2.1, fun K hK ↦ by
        obtain ⟨pf, hpf, heqf⟩ := hf.2.2.2 K hK
        obtain ⟨pg, hpg, heqg⟩ := hg.2.2.2 K hK
        exact ⟨pf + pg, Submodule.add_mem _ hpf hpg, fun x hx ↦ by simp [heqf x hx, heqg x hx]⟩⟩
  smul_mem' c {f} hf :=
    ⟨fun x hx ↦ by simp [hf.1 x hx], fun x hx ↦ by simp [hf.2.1 x hx],
      continuousOn_const.smul hf.2.2.1, fun K hK ↦ by
        obtain ⟨pf, hpf, heqf⟩ := hf.2.2.2 K hK
        exact ⟨c • pf, Submodule.smul_mem _ c hpf, fun x hx ↦ by simp [heqf x hx]⟩⟩

@[simp, grind =]
theorem mem_spatialLagrangeSubmodule_iff {d : ℕ} {Ωtilde : Set SpatialVec(d)}
    {mesh : SpatialMesh(d)} {ks : ℕ} {f : SpatialVec(d) → ℝ} :
    f ∈ spatialLagrangeSubmodule Ωtilde mesh ks ↔
      (∀ x, x ∉ closure Ωtilde → f x = 0) ∧
        (∀ x, x ∉ ⋃ K ∈ mesh, K.closedInterior → f x = 0) ∧
        ContinuousOn f (closure Ωtilde) ∧
        ∀ K ∈ mesh, ∃ p ∈ Module.polyFunSubmodule SpatialVec(d) ks,
          ∀ x ∈ K.closedInterior, f x = p x := Iff.rfl

/-- Every function in `spatialLagrangeSubmodule Ωtilde mesh ks` vanishes outside `closure Ωtilde`.
-/
theorem eq_zero_of_mem_spatialLagrangeSubmodule_of_notMem_closure {d : ℕ}
    {Ωtilde : Set SpatialVec(d)} {mesh : SpatialMesh(d)} {ks : ℕ} {f : SpatialVec(d) → ℝ}
    (hf : f ∈ spatialLagrangeSubmodule Ωtilde mesh ks) {x : SpatialVec(d)}
    (hx : x ∉ closure Ωtilde) : f x = 0 :=
  hf.1 x hx

/-- When the mesh covers `closure Ωtilde`, the indicator on `closure Ωtilde` of any spatial
polynomial of degree at most `ks` belongs to `spatialLagrangeSubmodule Ωtilde mesh ks`. -/
theorem indicator_poly_mem_spatialLagrangeSubmodule {d : ℕ} (Ωtilde : Set SpatialVec(d))
    (mesh : SpatialMesh(d)) (ks : ℕ) (hcov : (⋃ K ∈ mesh, K.closedInterior) = closure Ωtilde)
    {p : SpatialVec(d) → ℝ} (hp : p ∈ Module.polyFunSubmodule SpatialVec(d) ks) :
    (closure Ωtilde).indicator p ∈ spatialLagrangeSubmodule Ωtilde mesh ks :=
  ⟨fun _ hx ↦ Set.indicator_of_notMem hx p, fun _ hx ↦ Set.indicator_of_notMem (hcov ▸ hx) p,
    (continuous_of_mem_polyFunSubmodule hp).continuousOn.congr fun _ hx ↦
      Set.indicator_of_mem hx p,
    fun _ hK ↦ ⟨p, hp, fun _ hx ↦ Set.indicator_of_mem (hcov ▸ Set.mem_biUnion hK hx) p⟩⟩

/-- Monotonicity of `spatialLagrangeSubmodule` in the spatial polynomial degree `ks`. -/
theorem spatialLagrangeSubmodule_mono {d : ℕ} (Ωtilde : Set SpatialVec(d))
    (mesh : SpatialMesh(d)) : Monotone (spatialLagrangeSubmodule Ωtilde mesh) := fun _ _ hks _ hf ↦
  ⟨hf.1, hf.2.1, hf.2.2.1,
    fun K hK ↦ let ⟨p, hp, heq⟩ := hf.2.2.2 K hK; ⟨p, Module.polyFunSubmodule_mono hks hp, heq⟩⟩

/-- `spatialLagrangeSubmodule Ωtilde mesh ks` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_spatialLagrangeSubmodule {d : ℕ} (Ωtilde : Set SpatialVec(d))
    (mesh : SpatialMesh(d)) (ks : ℕ) :
    FiniteDimensional ℝ (spatialLagrangeSubmodule Ωtilde mesh ks) := by
  let L : spatialLagrangeSubmodule Ωtilde mesh ks →ₗ[ℝ]
      (↥mesh → MvPolynomial.PrincipalLattice d ks → ℝ) :=
    { toFun := fun f K α ↦ f.1 (K.1.principalNode α)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine FiniteDimensional.of_injective L ((injective_iff_map_eq_zero L).mpr fun f hf ↦ ?_)
  refine Subtype.ext (funext fun x ↦ ?_)
  by_cases hx : x ∈ ⋃ K ∈ mesh, K.closedInterior
  · simp only [Set.mem_iUnion] at hx
    obtain ⟨K, hK, hxK⟩ := hx
    obtain ⟨p, hp, heq⟩ := f.2.2.2.2 K hK
    have hp0 : p = 0 := K.eq_zero_of_forall_apply_euclidean_principalNode_eq_zero hp fun α ↦
      (heq _ (K.principalNode_mem_closedInterior α)).symm.trans (congr_fun (congr_fun hf ⟨K, hK⟩) α)
    rw [heq x hxK, hp0]; rfl
  · exact f.2.2.1 x hx

/-- Scalar univariate polynomial function submodule $\mathcal{P}^{k_t}$ of degree at most $k_t$ in
time. -/
noncomputable def temporalPolySubmodule (kt : ℕ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ∃ p ∈ Polynomial.degreeLE ℝ kt, ∀ t, f t = p.eval t}
  zero_mem' := ⟨0, Submodule.zero_mem _, fun _ ↦ by simp⟩
  add_mem' := by
    rintro _ _ ⟨pf, hpf, heqf⟩ ⟨pg, hpg, heqg⟩
    exact ⟨pf + pg, Submodule.add_mem _ hpf hpg, fun t ↦ by simp [heqf t, heqg t]⟩
  smul_mem' c := by
    rintro _ ⟨pf, hpf, heqf⟩
    exact ⟨c • pf, Submodule.smul_mem _ c hpf, fun t ↦ by simp [heqf t]⟩

@[simp, grind =]
theorem mem_temporalPolySubmodule_iff {kt : ℕ} {f : ℝ → ℝ} :
    f ∈ temporalPolySubmodule kt ↔ ∃ p ∈ Polynomial.degreeLE ℝ kt, ∀ t, f t = p.eval t := Iff.rfl

/-- Equivalence of `temporalPolySubmodule kt` with `Module.polyFunSubmodule ℝ kt`. -/
theorem temporalPolySubmodule_eq_polyFunSubmodule (kt : ℕ) :
    temporalPolySubmodule kt = Module.polyFunSubmodule ℝ kt := by
  ext f; rw [mem_temporalPolySubmodule_iff, Polynomial.mem_polyFunSubmodule_real_iff]

/-- Evaluation of any polynomial $p \in \mathcal{P}_{\le k_t}$ belongs to
`temporalPolySubmodule kt`. -/
theorem eval_mem_temporalPolySubmodule {kt : ℕ} {p : Polynomial ℝ}
    (hp : p ∈ Polynomial.degreeLE ℝ kt) :
    (fun t ↦ p.eval t) ∈ temporalPolySubmodule kt := ⟨p, hp, fun _ ↦ rfl⟩

/-- Monotonicity of `temporalPolySubmodule` in the temporal polynomial degree `kt`. -/
theorem temporalPolySubmodule_mono : Monotone temporalPolySubmodule :=
  fun _ _ hkt _ ⟨p, hp, heq⟩ ↦ ⟨p, Polynomial.degreeLE_mono (Nat.cast_le.mpr hkt) hp, heq⟩

/-- Tensor-product space-time finite element submodule $V_h^{k_s} \otimes \mathcal{P}^{k_t}$
spanned by separable space-time products `(x, t) ↦ vx x * pt t`. -/
noncomputable def spaceTimeTensorSubmodule {d : ℕ} (Ωtilde : Set SpatialVec(d))
    (mesh : SpatialMesh(d)) (ks kt : ℕ) : Submodule ℝ (SpatialVec(d) × ℝ → ℝ) :=
  Submodule.span ℝ {v | ∃ vx ∈ spatialLagrangeSubmodule Ωtilde mesh ks,
    ∃ pt ∈ temporalPolySubmodule kt, v = fun p ↦ vx p.1 * pt p.2}

theorem spaceTimeTensorSubmodule_def {d : ℕ} (Ωtilde : Set SpatialVec(d))
    (mesh : SpatialMesh(d)) (ks kt : ℕ) :
    spaceTimeTensorSubmodule Ωtilde mesh ks kt =
      Submodule.span ℝ {v | ∃ vx ∈ spatialLagrangeSubmodule Ωtilde mesh ks,
        ∃ pt ∈ temporalPolySubmodule kt, v = fun p ↦ vx p.1 * pt p.2} := rfl

/-- Separable products `p ↦ vx p.1 * pt p.2` belong to `spaceTimeTensorSubmodule`. -/
theorem mul_mem_spaceTimeTensorSubmodule {d : ℕ} {Ωtilde : Set SpatialVec(d)}
    {mesh : SpatialMesh(d)} {ks kt : ℕ} {vx : SpatialVec(d) → ℝ} {pt : ℝ → ℝ}
    (hvx : vx ∈ spatialLagrangeSubmodule Ωtilde mesh ks) (hpt : pt ∈ temporalPolySubmodule kt) :
    (fun p : SpatialVec(d) × ℝ ↦ vx p.1 * pt p.2) ∈
      spaceTimeTensorSubmodule Ωtilde mesh ks kt :=
  Submodule.subset_span ⟨vx, hvx, pt, hpt, rfl⟩

/-- Monotonicity of `spaceTimeTensorSubmodule` in both `ks` and `kt`. -/
theorem spaceTimeTensorSubmodule_mono {d : ℕ} (Ωtilde : Set SpatialVec(d))
    (mesh : SpatialMesh(d)) {ks₁ ks₂ kt₁ kt₂ : ℕ} (hks : ks₁ ≤ ks₂) (hkt : kt₁ ≤ kt₂) :
    spaceTimeTensorSubmodule Ωtilde mesh ks₁ kt₁ ≤
      spaceTimeTensorSubmodule Ωtilde mesh ks₂ kt₂ := by
  apply Submodule.span_mono
  rintro v ⟨vx, hvx, pt, hpt, rfl⟩
  exact ⟨vx, spatialLagrangeSubmodule_mono Ωtilde mesh hks hvx,
    pt, temporalPolySubmodule_mono hkt hpt, rfl⟩

/-- Every function in `spaceTimeTensorSubmodule Ωtilde mesh ks kt` vanishes at points `(x, t)`
with `x ∉ closure Ωtilde`. -/
theorem eq_zero_of_mem_spaceTimeTensorSubmodule_of_notMem_closure {d : ℕ}
    {Ωtilde : Set SpatialVec(d)} {mesh : SpatialMesh(d)} {ks kt : ℕ}
    {v : SpatialVec(d) × ℝ → ℝ} (hv : v ∈ spaceTimeTensorSubmodule Ωtilde mesh ks kt)
    {p : SpatialVec(d) × ℝ} (hp : p.1 ∉ closure Ωtilde) : v p = 0 := by
  induction hv using Submodule.span_induction with
  | mem _ h => obtain ⟨vx, hvx, pt, -, rfl⟩ := h; simp [hvx.1 p.1 hp]
  | zero => rfl
  | add _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | smul _ _ _ ih => simp [ih]

/-- `spaceTimeTensorSubmodule Ωtilde mesh ks kt` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_spaceTimeTensorSubmodule {d : ℕ} (Ωtilde : Set SpatialVec(d))
    (mesh : SpatialMesh(d)) (ks kt : ℕ) :
    FiniteDimensional ℝ (spaceTimeTensorSubmodule Ωtilde mesh ks kt) := by
  have := finiteDimensional_spatialLagrangeSubmodule Ωtilde mesh ks
  have : FiniteDimensional ℝ (temporalPolySubmodule kt) :=
    temporalPolySubmodule_eq_polyFunSubmodule kt ▸ inferInstance
  let bx := Module.finBasis ℝ (spatialLagrangeSubmodule Ωtilde mesh ks)
  let bt := Module.finBasis ℝ (temporalPolySubmodule kt)
  let gen : Fin _ × Fin _ → SpatialVec(d) × ℝ → ℝ :=
    fun ij p ↦ (bx ij.1).1 p.1 * (bt ij.2).1 p.2
  have hle : spaceTimeTensorSubmodule Ωtilde mesh ks kt ≤ Submodule.span ℝ (Set.range gen) := by
    rw [spaceTimeTensorSubmodule_def, Submodule.span_le]
    rintro _ ⟨vx, hvx, pt, hpt, rfl⟩
    have hvxs : ∀ x, vx x = ∑ i, (bx.repr ⟨vx, hvx⟩) i * (bx i).1 x := fun x ↦ by
      have h := congr_fun (congr_arg Subtype.val (bx.sum_repr ⟨vx, hvx⟩)) x
      rw [Submodule.coe_sum, Finset.sum_apply] at h; simpa [smul_eq_mul] using h.symm
    have hpts : ∀ t, pt t = ∑ j, (bt.repr ⟨pt, hpt⟩) j * (bt j).1 t := fun t ↦ by
      have h := congr_fun (congr_arg Subtype.val (bt.sum_repr ⟨pt, hpt⟩)) t
      rw [Submodule.coe_sum, Finset.sum_apply] at h; simpa [smul_eq_mul] using h.symm
    have heq : (fun p : SpatialVec(d) × ℝ ↦ vx p.1 * pt p.2) =
        ∑ i, ∑ j, ((bx.repr ⟨vx, hvx⟩) i * (bt.repr ⟨pt, hpt⟩) j) • gen (i, j) := by
      ext p
      rw [hvxs p.1, hpts p.2, Finset.sum_mul]
      simp only [Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gen]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_mul_mul_comm ..
    rw [heq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  have := Module.Finite.span_of_finite ℝ (Set.finite_range gen)
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- Active reference space-time finite element submodule on `activeSpaceTimeRegion mesh In S_st`:
functions vanishing outside `activeSpaceTimeRegion mesh In S_st` and agreeing on
`activeSpaceTimeRegion mesh In S_st` with an element of the tensor-product space over the active
submesh `activePrismFinset mesh In S_st`. -/
noncomputable def activeRefSpaceTimeFESpace {d : ℕ} (mesh : SpatialMesh(d))
    (In : Set ℝ) (S_st : Set (SpatialVec(d) × ℝ)) (ks kt : ℕ) :
    Submodule ℝ (SpatialVec(d) × ℝ → ℝ) where
  carrier := {u | (∀ p, p ∉ activeSpaceTimeRegion mesh In S_st → u p = 0) ∧
    ∃ v ∈ spaceTimeTensorSubmodule (⋃ K ∈ activePrismFinset mesh In S_st, K.closedInterior)
        (activePrismFinset mesh In S_st) ks kt,
      ∀ p ∈ activeSpaceTimeRegion mesh In S_st, u p = v p}
  zero_mem' := ⟨fun _ _ ↦ rfl, ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩⟩
  add_mem' {u w} hu hw :=
    ⟨fun p hp ↦ by simp [hu.1 p hp, hw.1 p hp], by
      obtain ⟨vu, hvu, hequ⟩ := hu.2; obtain ⟨vw, hvw, heqw⟩ := hw.2
      exact ⟨vu + vw, Submodule.add_mem _ hvu hvw, fun p hp ↦ by simp [hequ p hp, heqw p hp]⟩⟩
  smul_mem' c {u} hu :=
    ⟨fun p hp ↦ by simp [hu.1 p hp], by
      obtain ⟨vu, hvu, hequ⟩ := hu.2
      exact ⟨c • vu, Submodule.smul_mem _ c hvu, fun p hp ↦ by simp [hequ p hp]⟩⟩

@[simp, grind =]
theorem mem_activeRefSpaceTimeFESpace_iff {d : ℕ} {mesh : SpatialMesh(d)}
    {In : Set ℝ} {S_st : Set (SpatialVec(d) × ℝ)} {ks kt : ℕ} {u : SpatialVec(d) × ℝ → ℝ} :
    u ∈ activeRefSpaceTimeFESpace mesh In S_st ks kt ↔
      (∀ p, p ∉ activeSpaceTimeRegion mesh In S_st → u p = 0) ∧
        ∃ v ∈ spaceTimeTensorSubmodule (⋃ K ∈ activePrismFinset mesh In S_st, K.closedInterior)
            (activePrismFinset mesh In S_st) ks kt,
          ∀ p ∈ activeSpaceTimeRegion mesh In S_st, u p = v p := Iff.rfl

/-- Indicator characterization of `activeRefSpaceTimeFESpace`: `u` belongs to the active reference
space if and only if `u = (activeSpaceTimeRegion mesh In S_st).indicator v` for some `v` in the
active tensor-product space. -/
theorem mem_activeRefSpaceTimeFESpace_iff_exists_indicator {d : ℕ} {mesh : SpatialMesh(d)}
    {In : Set ℝ} {S_st : Set (SpatialVec(d) × ℝ)} {ks kt : ℕ} {u : SpatialVec(d) × ℝ → ℝ} :
    u ∈ activeRefSpaceTimeFESpace mesh In S_st ks kt ↔
      ∃ v ∈ spaceTimeTensorSubmodule (⋃ K ∈ activePrismFinset mesh In S_st, K.closedInterior)
          (activePrismFinset mesh In S_st) ks kt,
        u = (activeSpaceTimeRegion mesh In S_st).indicator v := by
  rw [mem_activeRefSpaceTimeFESpace_iff]
  refine ⟨fun ⟨hz, v, hv, heq⟩ ↦ ⟨v, hv, funext fun p ↦ ?_⟩,
    fun ⟨v, hv, h⟩ ↦ h ▸ ⟨fun _ hp ↦ Set.indicator_of_notMem hp v, v, hv,
      fun _ hp ↦ Set.indicator_of_mem hp v⟩⟩
  by_cases hp : p ∈ activeSpaceTimeRegion mesh In S_st
  · rw [Set.indicator_of_mem hp, heq p hp]
  · rw [Set.indicator_of_notMem hp, hz p hp]

/-- Monotonicity of `activeRefSpaceTimeFESpace` in `ks` and `kt`. -/
theorem activeRefSpaceTimeFESpace_mono {d : ℕ} (mesh : SpatialMesh(d)) (In : Set ℝ)
    (S_st : Set (SpatialVec(d) × ℝ)) {ks₁ ks₂ kt₁ kt₂ : ℕ}
    (hks : ks₁ ≤ ks₂) (hkt : kt₁ ≤ kt₂) :
    activeRefSpaceTimeFESpace mesh In S_st ks₁ kt₁ ≤
      activeRefSpaceTimeFESpace mesh In S_st ks₂ kt₂ :=
  fun _ ⟨hzero, v, hv, heq⟩ ↦ ⟨hzero, v, spaceTimeTensorSubmodule_mono _ _ hks hkt hv, heq⟩

/-- Active polynomial indicator membership in `activeRefSpaceTimeFESpace`. -/
theorem indicator_poly_mem_activeRefSpaceTimeFESpace {d : ℕ} (mesh : SpatialMesh(d))
    (In : Set ℝ) (S_st : Set (SpatialVec(d) × ℝ)) {ks kt : ℕ}
    {px : SpatialVec(d) → ℝ} {pt : Polynomial ℝ}
    (hpx : px ∈ Module.polyFunSubmodule SpatialVec(d) ks) (hpt : pt ∈ Polynomial.degreeLE ℝ kt) :
    (activeSpaceTimeRegion mesh In S_st).indicator (fun p ↦ px p.1 * pt.eval p.2) ∈
      activeRefSpaceTimeFESpace mesh In S_st ks kt := by
  let Ωact : Set SpatialVec(d) := ⋃ K ∈ activePrismFinset mesh In S_st, K.closedInterior
  have hclos : closure Ωact = Ωact :=
    (isClosed_biUnion_finset fun K _ ↦ K.isClosed_closedInterior).closure_eq
  have hvx := indicator_poly_mem_spatialLagrangeSubmodule Ωact
    (activePrismFinset mesh In S_st) ks hclos.symm hpx
  rw [hclos] at hvx
  refine mem_activeRefSpaceTimeFESpace_iff.mpr
    ⟨fun _ hp ↦ Set.indicator_of_notMem hp _, fun p ↦ Ωact.indicator px p.1 * pt.eval p.2,
      mul_mem_spaceTimeTensorSubmodule hvx (eval_mem_temporalPolySubmodule hpt), fun p hp ↦ ?_⟩
  rw [Set.indicator_of_mem hp]
  simp only [activeSpaceTimeRegion_def, Set.mem_iUnion, Set.mem_prod] at hp
  obtain ⟨K, hK, hpK, -⟩ := hp
  have hp1 : p.1 ∈ Ωact := Set.mem_iUnion₂.mpr ⟨K, hK, hpK⟩
  dsimp only; rw [Set.indicator_of_mem hp1]

/-- `activeRefSpaceTimeFESpace mesh In S_st ks kt` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_activeRefSpaceTimeFESpace {d : ℕ} (mesh : SpatialMesh(d))
    (In : Set ℝ) (S_st : Set (SpatialVec(d) × ℝ)) (ks kt : ℕ) :
    FiniteDimensional ℝ (activeRefSpaceTimeFESpace mesh In S_st ks kt) := by
  let T : spaceTimeTensorSubmodule (⋃ K ∈ activePrismFinset mesh In S_st, K.closedInterior)
      (activePrismFinset mesh In S_st) ks kt →ₗ[ℝ]
      activeRefSpaceTimeFESpace mesh In S_st ks kt :=
    { toFun := fun v ↦ ⟨(activeSpaceTimeRegion mesh In S_st).indicator v.1,
        mem_activeRefSpaceTimeFESpace_iff_exists_indicator.mpr ⟨v.1, v.2, rfl⟩⟩
      map_add' := fun v w ↦ Subtype.ext (Set.indicator_add _ v.1 w.1)
      map_smul' := fun c v ↦ Subtype.ext (Set.indicator_smul _ (fun _ ↦ c) v.1) }
  have := finiteDimensional_spaceTimeTensorSubmodule
    (⋃ K ∈ activePrismFinset mesh In S_st, K.closedInterior) (activePrismFinset mesh In S_st) ks kt
  exact FiniteDimensional.of_surjective T fun u ↦ by
    obtain ⟨v, hv, huv⟩ := mem_activeRefSpaceTimeFESpace_iff_exists_indicator.mp u.2
    exact ⟨⟨v, hv⟩, Subtype.ext huv.symm⟩

private lemma mem_map_funCongrLeft_spaceTime {d : ℕ} (S : Submodule ℝ (SpatialVec(d) × ℝ → ℝ))
    (θ : SpatialIso(d)) {w : SpatialVec(d) × ℝ → ℝ} :
    w ∈ S.map (LinearEquiv.funCongrLeft ℝ ℝ (spaceTimeIsoMap θ).symm).toLinearMap ↔
      w ∘ spaceTimeIsoMap θ ∈ S := by
  rw [Submodule.mem_map]
  refine ⟨?_, fun hw ↦ ⟨w ∘ spaceTimeIsoMap θ, hw, by ext q; simp [LinearMap.funLeft_apply]⟩⟩
  rintro ⟨v, hv, rfl⟩
  have hcomp : ((LinearEquiv.funCongrLeft ℝ ℝ (spaceTimeIsoMap θ).symm) v) ∘
      spaceTimeIsoMap θ = v := by ext p; simp [LinearMap.funLeft_apply]
  rwa [LinearEquiv.coe_toLinearMap, hcomp]

/-- Mapped isoparametric bulk space-time finite element space $W_h^{n, b}$ obtained by pulling back
the active reference space on $\mathcal{E}(Q^{\mathrm{lin}, n})$ along
$(\Theta_h^{\mathrm{st}})^{-1}$. -/
noncomputable def bulkSpaceTimeFESpace {d : ℕ} (mesh : SpatialMesh(d)) (In : Set ℝ)
    (Ωlin : ℝ → Set SpatialVec(d)) (ks kt : ℕ) (θ : SpatialIso(d)) :
    Submodule ℝ (SpatialVec(d) × ℝ → ℝ) :=
  (activeRefSpaceTimeFESpace mesh In (linBulkSlab Ωlin In) ks kt).map
    (LinearEquiv.funCongrLeft ℝ ℝ (spaceTimeIsoMap θ).symm).toLinearMap

theorem bulkSpaceTimeFESpace_def {d : ℕ} (mesh : SpatialMesh(d)) (In : Set ℝ)
    (Ωlin : ℝ → Set SpatialVec(d)) (ks kt : ℕ) (θ : SpatialIso(d)) :
    bulkSpaceTimeFESpace mesh In Ωlin ks kt θ =
      (activeRefSpaceTimeFESpace mesh In (linBulkSlab Ωlin In) ks kt).map
        (LinearEquiv.funCongrLeft ℝ ℝ (spaceTimeIsoMap θ).symm).toLinearMap := rfl

@[simp, grind =]
theorem mem_bulkSpaceTimeFESpace_iff {d : ℕ} {mesh : SpatialMesh(d)} {In : Set ℝ}
    {Ωlin : ℝ → Set SpatialVec(d)} {ks kt : ℕ} {θ : SpatialIso(d)} {w : SpatialVec(d) × ℝ → ℝ} :
    w ∈ bulkSpaceTimeFESpace mesh In Ωlin ks kt θ ↔
      w ∘ spaceTimeIsoMap θ ∈ activeRefSpaceTimeFESpace mesh In (linBulkSlab Ωlin In) ks kt :=
  mem_map_funCongrLeft_spaceTime _ θ

@[simp]
theorem bulkSpaceTimeFESpace_refl {d : ℕ} (mesh : SpatialMesh(d)) (In : Set ℝ)
    (Ωlin : ℝ → Set SpatialVec(d)) (ks kt : ℕ) :
    bulkSpaceTimeFESpace mesh In Ωlin ks kt (fun _ ↦ Equiv.refl _) =
      activeRefSpaceTimeFESpace mesh In (linBulkSlab Ωlin In) ks kt := by ext w; simp

/-- Mapped isoparametric surface space-time finite element space $W_h^{n, s}$ obtained by pulling
back the active reference space on $\mathcal{E}(\Gamma^{\mathrm{lin}, n})$ along
$(\Theta_h^{\mathrm{st}})^{-1}$. -/
noncomputable def surfaceSpaceTimeFESpace {d : ℕ} (mesh : SpatialMesh(d)) (In : Set ℝ)
    (Ωlin : ℝ → Set SpatialVec(d)) (ks kt : ℕ) (θ : SpatialIso(d)) :
    Submodule ℝ (SpatialVec(d) × ℝ → ℝ) :=
  (activeRefSpaceTimeFESpace mesh In (linSurfaceSlab Ωlin In) ks kt).map
    (LinearEquiv.funCongrLeft ℝ ℝ (spaceTimeIsoMap θ).symm).toLinearMap

theorem surfaceSpaceTimeFESpace_def {d : ℕ} (mesh : SpatialMesh(d)) (In : Set ℝ)
    (Ωlin : ℝ → Set SpatialVec(d)) (ks kt : ℕ) (θ : SpatialIso(d)) :
    surfaceSpaceTimeFESpace mesh In Ωlin ks kt θ =
      (activeRefSpaceTimeFESpace mesh In (linSurfaceSlab Ωlin In) ks kt).map
        (LinearEquiv.funCongrLeft ℝ ℝ (spaceTimeIsoMap θ).symm).toLinearMap := rfl

@[simp, grind =]
theorem mem_surfaceSpaceTimeFESpace_iff {d : ℕ} {mesh : SpatialMesh(d)} {In : Set ℝ}
    {Ωlin : ℝ → Set SpatialVec(d)} {ks kt : ℕ} {θ : SpatialIso(d)} {w : SpatialVec(d) × ℝ → ℝ} :
    w ∈ surfaceSpaceTimeFESpace mesh In Ωlin ks kt θ ↔
      w ∘ spaceTimeIsoMap θ ∈ activeRefSpaceTimeFESpace mesh In (linSurfaceSlab Ωlin In) ks kt :=
  mem_map_funCongrLeft_spaceTime _ θ

@[simp]
theorem surfaceSpaceTimeFESpace_refl {d : ℕ} (mesh : SpatialMesh(d)) (In : Set ℝ)
    (Ωlin : ℝ → Set SpatialVec(d)) (ks kt : ℕ) :
    surfaceSpaceTimeFESpace mesh In Ωlin ks kt (fun _ ↦ Equiv.refl _) =
      activeRefSpaceTimeFESpace mesh In (linSurfaceSlab Ωlin In) ks kt := by ext w; simp

/-- Coupled bulk-surface space-time finite element space
$W_h^n = W_h^{n, b} \times W_h^{n, s}$ on time slab `In`. -/
noncomputable def coupledSpaceTimeFESpace {d : ℕ} (mesh : SpatialMesh(d)) (In : Set ℝ)
    (Ωlin : ℝ → Set SpatialVec(d)) (ks kt : ℕ) (θ : SpatialIso(d)) :
    Submodule ℝ ((SpatialVec(d) × ℝ → ℝ) × (SpatialVec(d) × ℝ → ℝ)) :=
  (bulkSpaceTimeFESpace mesh In Ωlin ks kt θ).prod (surfaceSpaceTimeFESpace mesh In Ωlin ks kt θ)

theorem coupledSpaceTimeFESpace_def {d : ℕ} (mesh : SpatialMesh(d)) (In : Set ℝ)
    (Ωlin : ℝ → Set SpatialVec(d)) (ks kt : ℕ) (θ : SpatialIso(d)) :
    coupledSpaceTimeFESpace mesh In Ωlin ks kt θ =
      (bulkSpaceTimeFESpace mesh In Ωlin ks kt θ).prod
        (surfaceSpaceTimeFESpace mesh In Ωlin ks kt θ) := rfl

@[simp, grind =]
theorem mem_coupledSpaceTimeFESpace_iff {d : ℕ} {mesh : SpatialMesh(d)} {In : Set ℝ}
    {Ωlin : ℝ → Set SpatialVec(d)} {ks kt : ℕ} {θ : SpatialIso(d)}
    {u : (SpatialVec(d) × ℝ → ℝ) × (SpatialVec(d) × ℝ → ℝ)} :
    u ∈ coupledSpaceTimeFESpace mesh In Ωlin ks kt θ ↔
      u.1 ∈ bulkSpaceTimeFESpace mesh In Ωlin ks kt θ ∧
        u.2 ∈ surfaceSpaceTimeFESpace mesh In Ωlin ks kt θ := Iff.rfl

/-- Linear isomorphism $W_h^{n, b} \simeq_{\mathbb{R}} \mathrm{activeRefSpaceTimeFESpace}$
induced by composition with `spaceTimeIsoMap θ`. -/
noncomputable def bulkSpaceTimeFESpaceEquivRef {d : ℕ} (mesh : SpatialMesh(d)) (In : Set ℝ)
    (Ωlin : ℝ → Set SpatialVec(d)) (ks kt : ℕ) (θ : SpatialIso(d)) :
    bulkSpaceTimeFESpace mesh In Ωlin ks kt θ ≃ₗ[ℝ]
      activeRefSpaceTimeFESpace mesh In (linBulkSlab Ωlin In) ks kt where
  toFun w := ⟨w.1 ∘ spaceTimeIsoMap θ, mem_bulkSpaceTimeFESpace_iff.mp w.2⟩
  invFun v := ⟨v.1 ∘ (spaceTimeIsoMap θ).symm, Submodule.mem_map_of_mem v.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Subtype.ext (funext fun _ ↦ by simp)
  right_inv _ := Subtype.ext (funext fun _ ↦ by simp)

@[simp, grind =]
theorem coe_bulkSpaceTimeFESpaceEquivRef_apply {d : ℕ} (mesh : SpatialMesh(d)) (In : Set ℝ)
    (Ωlin : ℝ → Set SpatialVec(d)) (ks kt : ℕ) (θ : SpatialIso(d))
    (w : bulkSpaceTimeFESpace mesh In Ωlin ks kt θ) (p : SpatialVec(d) × ℝ) :
    (bulkSpaceTimeFESpaceEquivRef mesh In Ωlin ks kt θ w : _ → ℝ) p =
      w.1 (spaceTimeIsoMap θ p) := rfl

@[simp, grind =]
theorem coe_bulkSpaceTimeFESpaceEquivRef_symm_apply {d : ℕ} (mesh : SpatialMesh(d)) (In : Set ℝ)
    (Ωlin : ℝ → Set SpatialVec(d)) (ks kt : ℕ) (θ : SpatialIso(d))
    (v : activeRefSpaceTimeFESpace mesh In (linBulkSlab Ωlin In) ks kt) (q : SpatialVec(d) × ℝ) :
    ((bulkSpaceTimeFESpaceEquivRef mesh In Ωlin ks kt θ).symm v : _ → ℝ) q =
      v.1 ((spaceTimeIsoMap θ).symm q) := rfl

/-- Linear isomorphism $W_h^{n, s} \simeq_{\mathbb{R}} \mathrm{activeRefSpaceTimeFESpace}$
induced by composition with `spaceTimeIsoMap θ`. -/
noncomputable def surfaceSpaceTimeFESpaceEquivRef {d : ℕ} (mesh : SpatialMesh(d)) (In : Set ℝ)
    (Ωlin : ℝ → Set SpatialVec(d)) (ks kt : ℕ) (θ : SpatialIso(d)) :
    surfaceSpaceTimeFESpace mesh In Ωlin ks kt θ ≃ₗ[ℝ]
      activeRefSpaceTimeFESpace mesh In (linSurfaceSlab Ωlin In) ks kt where
  toFun w := ⟨w.1 ∘ spaceTimeIsoMap θ, mem_surfaceSpaceTimeFESpace_iff.mp w.2⟩
  invFun v := ⟨v.1 ∘ (spaceTimeIsoMap θ).symm, Submodule.mem_map_of_mem v.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Subtype.ext (funext fun _ ↦ by simp)
  right_inv _ := Subtype.ext (funext fun _ ↦ by simp)

@[simp, grind =]
theorem coe_surfaceSpaceTimeFESpaceEquivRef_apply {d : ℕ} (mesh : SpatialMesh(d)) (In : Set ℝ)
    (Ωlin : ℝ → Set SpatialVec(d)) (ks kt : ℕ) (θ : SpatialIso(d))
    (w : surfaceSpaceTimeFESpace mesh In Ωlin ks kt θ) (p : SpatialVec(d) × ℝ) :
    (surfaceSpaceTimeFESpaceEquivRef mesh In Ωlin ks kt θ w : _ → ℝ) p =
      w.1 (spaceTimeIsoMap θ p) := rfl

@[simp, grind =]
theorem coe_surfaceSpaceTimeFESpaceEquivRef_symm_apply {d : ℕ} (mesh : SpatialMesh(d)) (In : Set ℝ)
    (Ωlin : ℝ → Set SpatialVec(d)) (ks kt : ℕ) (θ : SpatialIso(d))
    (v : activeRefSpaceTimeFESpace mesh In (linSurfaceSlab Ωlin In) ks kt) (q : SpatialVec(d) × ℝ) :
    ((surfaceSpaceTimeFESpaceEquivRef mesh In Ωlin ks kt θ).symm v : _ → ℝ) q =
      v.1 ((spaceTimeIsoMap θ).symm q) := rfl

/-- Monotonicity of `bulkSpaceTimeFESpace` in `ks` and `kt`. -/
theorem bulkSpaceTimeFESpace_mono {d : ℕ} (mesh : SpatialMesh(d)) (In : Set ℝ)
    (Ωlin : ℝ → Set SpatialVec(d)) (θ : SpatialIso(d)) {ks₁ ks₂ kt₁ kt₂ : ℕ}
    (hks : ks₁ ≤ ks₂) (hkt : kt₁ ≤ kt₂) :
    bulkSpaceTimeFESpace mesh In Ωlin ks₁ kt₁ θ ≤ bulkSpaceTimeFESpace mesh In Ωlin ks₂ kt₂ θ :=
  Submodule.map_mono (activeRefSpaceTimeFESpace_mono mesh In _ hks hkt)

/-- Monotonicity of `surfaceSpaceTimeFESpace` in `ks` and `kt`. -/
theorem surfaceSpaceTimeFESpace_mono {d : ℕ} (mesh : SpatialMesh(d)) (In : Set ℝ)
    (Ωlin : ℝ → Set SpatialVec(d)) (θ : SpatialIso(d)) {ks₁ ks₂ kt₁ kt₂ : ℕ}
    (hks : ks₁ ≤ ks₂) (hkt : kt₁ ≤ kt₂) :
    surfaceSpaceTimeFESpace mesh In Ωlin ks₁ kt₁ θ ≤
      surfaceSpaceTimeFESpace mesh In Ωlin ks₂ kt₂ θ :=
  Submodule.map_mono (activeRefSpaceTimeFESpace_mono mesh In _ hks hkt)

/-- Monotonicity of `coupledSpaceTimeFESpace` in `ks` and `kt`. -/
theorem coupledSpaceTimeFESpace_mono {d : ℕ} (mesh : SpatialMesh(d)) (In : Set ℝ)
    (Ωlin : ℝ → Set SpatialVec(d)) (θ : SpatialIso(d)) {ks₁ ks₂ kt₁ kt₂ : ℕ}
    (hks : ks₁ ≤ ks₂) (hkt : kt₁ ≤ kt₂) :
    coupledSpaceTimeFESpace mesh In Ωlin ks₁ kt₁ θ ≤
      coupledSpaceTimeFESpace mesh In Ωlin ks₂ kt₂ θ :=
  Submodule.prod_mono (bulkSpaceTimeFESpace_mono mesh In Ωlin θ hks hkt)
    (surfaceSpaceTimeFESpace_mono mesh In Ωlin θ hks hkt)

/-- `bulkSpaceTimeFESpace mesh In Ωlin ks kt θ` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_bulkSpaceTimeFESpace {d : ℕ} (mesh : SpatialMesh(d)) (In : Set ℝ)
    (Ωlin : ℝ → Set SpatialVec(d)) (ks kt : ℕ) (θ : SpatialIso(d)) :
    FiniteDimensional ℝ (bulkSpaceTimeFESpace mesh In Ωlin ks kt θ) :=
  have := finiteDimensional_activeRefSpaceTimeFESpace mesh In (linBulkSlab Ωlin In) ks kt
  (bulkSpaceTimeFESpaceEquivRef mesh In Ωlin ks kt θ).symm.finiteDimensional

/-- `surfaceSpaceTimeFESpace mesh In Ωlin ks kt θ` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_surfaceSpaceTimeFESpace {d : ℕ} (mesh : SpatialMesh(d)) (In : Set ℝ)
    (Ωlin : ℝ → Set SpatialVec(d)) (ks kt : ℕ) (θ : SpatialIso(d)) :
    FiniteDimensional ℝ (surfaceSpaceTimeFESpace mesh In Ωlin ks kt θ) :=
  have := finiteDimensional_activeRefSpaceTimeFESpace mesh In (linSurfaceSlab Ωlin In) ks kt
  (surfaceSpaceTimeFESpaceEquivRef mesh In Ωlin ks kt θ).symm.finiteDimensional

/-- `coupledSpaceTimeFESpace mesh In Ωlin ks kt θ` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_coupledSpaceTimeFESpace {d : ℕ} (mesh : SpatialMesh(d)) (In : Set ℝ)
    (Ωlin : ℝ → Set SpatialVec(d)) (ks kt : ℕ) (θ : SpatialIso(d)) :
    FiniteDimensional ℝ (coupledSpaceTimeFESpace mesh In Ωlin ks kt θ) :=
  have := finiteDimensional_bulkSpaceTimeFESpace mesh In Ωlin ks kt θ
  have := finiteDimensional_surfaceSpaceTimeFESpace mesh In Ωlin ks kt θ
  (Submodule.prodEquiv _ _).symm.finiteDimensional

/-- **Active bulk polynomial reproduction** under the identity isoparametric map. -/
theorem indicator_poly_mem_bulkSpaceTimeFESpace_refl {d : ℕ} (mesh : SpatialMesh(d)) (In : Set ℝ)
    (Ωlin : ℝ → Set SpatialVec(d)) {ks kt : ℕ} {px : SpatialVec(d) → ℝ} {pt : Polynomial ℝ}
    (hpx : px ∈ Module.polyFunSubmodule SpatialVec(d) ks) (hpt : pt ∈ Polynomial.degreeLE ℝ kt) :
    (activeSpaceTimeRegion mesh In (linBulkSlab Ωlin In)).indicator
        (fun p ↦ px p.1 * pt.eval p.2) ∈
      bulkSpaceTimeFESpace mesh In Ωlin ks kt (fun _ ↦ Equiv.refl _) := by
  rw [bulkSpaceTimeFESpace_refl]
  exact indicator_poly_mem_activeRefSpaceTimeFESpace mesh In (linBulkSlab Ωlin In) hpx hpt

/-- **Active surface polynomial reproduction** under the identity isoparametric map. -/
theorem indicator_poly_mem_surfaceSpaceTimeFESpace_refl {d : ℕ} (mesh : SpatialMesh(d))
    (In : Set ℝ) (Ωlin : ℝ → Set SpatialVec(d)) {ks kt : ℕ} {px : SpatialVec(d) → ℝ}
    {pt : Polynomial ℝ} (hpx : px ∈ Module.polyFunSubmodule SpatialVec(d) ks)
    (hpt : pt ∈ Polynomial.degreeLE ℝ kt) :
    (activeSpaceTimeRegion mesh In (linSurfaceSlab Ωlin In)).indicator
        (fun p ↦ px p.1 * pt.eval p.2) ∈
      surfaceSpaceTimeFESpace mesh In Ωlin ks kt (fun _ ↦ Equiv.refl _) := by
  rw [surfaceSpaceTimeFESpace_refl]
  exact indicator_poly_mem_activeRefSpaceTimeFESpace mesh In (linSurfaceSlab Ωlin In) hpx hpt

private lemma one_mem_polyFunSubmodule {d : ℕ} (ks : ℕ) :
    (1 : SpatialVec(d) → ℝ) ∈ Module.polyFunSubmodule SpatialVec(d) ks :=
  Module.mem_polyFunSubmodule_euclidean_iff.mpr
    ⟨1, (MvPolynomial.mem_restrictTotalDegree (Fin d) ks 1).mpr (by simp), fun _ ↦ by simp⟩

private lemma one_mem_degreeLE (kt : ℕ) : (1 : Polynomial ℝ) ∈ Polynomial.degreeLE ℝ kt :=
  Polynomial.mem_degreeLE.mpr
    (Polynomial.degree_one_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le kt)))

/-- Under $\theta = \mathrm{id}$, the active-region indicator of `1` lies in `bulkSpaceTimeFESpace`.
-/
theorem indicator_one_mem_bulkSpaceTimeFESpace_refl {d : ℕ} (mesh : SpatialMesh(d)) (In : Set ℝ)
    (Ωlin : ℝ → Set SpatialVec(d)) (ks kt : ℕ) :
    (activeSpaceTimeRegion mesh In (linBulkSlab Ωlin In)).indicator 1 ∈
      bulkSpaceTimeFESpace mesh In Ωlin ks kt (fun _ ↦ Equiv.refl _) := by
  simpa [Pi.one_def] using indicator_poly_mem_bulkSpaceTimeFESpace_refl mesh In Ωlin
    (one_mem_polyFunSubmodule ks) (one_mem_degreeLE kt)

/-- Under $\theta = \mathrm{id}$, the active-region indicator of `1` lies in
`surfaceSpaceTimeFESpace`. -/
theorem indicator_one_mem_surfaceSpaceTimeFESpace_refl {d : ℕ} (mesh : SpatialMesh(d))
    (In : Set ℝ) (Ωlin : ℝ → Set SpatialVec(d)) (ks kt : ℕ) :
    (activeSpaceTimeRegion mesh In (linSurfaceSlab Ωlin In)).indicator 1 ∈
      surfaceSpaceTimeFESpace mesh In Ωlin ks kt (fun _ ↦ Equiv.refl _) := by
  simpa [Pi.one_def] using indicator_poly_mem_surfaceSpaceTimeFESpace_refl mesh In Ωlin
    (one_mem_polyFunSubmodule ks) (one_mem_degreeLE kt)

/-- When $Q^{\mathrm{lin}, n}$ is covered by the background mesh cylinder
$(\bigcup_{K \in \mathcal{T}_h} K) \times I_n$, the indicator of `1` on
$\mathcal{E}(Q^{\mathrm{lin}, n})$ belongs to `bulkSpaceTimeFESpace` (for $\theta = \mathrm{id}$)
and evaluates identically to `1` on all of $Q^{\mathrm{lin}, n}$. -/
theorem indicator_one_eq_one_on_linBulkSlab {d : ℕ} {mesh : SpatialMesh(d)} {In : Set ℝ}
    {Ωlin : ℝ → Set SpatialVec(d)} (ks kt : ℕ)
    (hcov : linBulkSlab Ωlin In ⊆ (⋃ K ∈ mesh, K.closedInterior) ×ˢ In) :
    (activeSpaceTimeRegion mesh In (linBulkSlab Ωlin In)).indicator 1 ∈
        bulkSpaceTimeFESpace mesh In Ωlin ks kt (fun _ ↦ Equiv.refl _) ∧
      ∀ p ∈ linBulkSlab Ωlin In,
        ((activeSpaceTimeRegion mesh In (linBulkSlab Ωlin In)).indicator
          (1 : SpatialVec(d) × ℝ → ℝ)) p = 1 :=
  ⟨indicator_one_mem_bulkSpaceTimeFESpace_refl mesh In Ωlin ks kt,
    fun _ hp ↦ Set.indicator_of_mem (subset_activeSpaceTimeRegion hcov hp) _⟩

end FiniteElementSpaces

end Papers.arxiv_2401_07807

end
