module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Yu, Shuqiang Zhu, "Two Colored
   Diagrams for Central Configurations of the Planar Five-vortex Problem", arXiv:2411.09715,
   https://arxiv.org/abs/2411.09715. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FluidVortexInstability.KirchhoffVortex
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Basic Notations and Extended Complex System for the Planar $N$-Vortex Problem

This module formalizes Section 2 and Section 3.1 of Xiang Yu and
Shuqiang Zhu, *Two Colored Diagrams for Central Configurations of the Planar Five-vortex Problem*
(`arXiv:2411.09715`):

* Collision set $\Delta \subseteq \mathbb{C}^N$, collision-free configurations, and the complex
  conjugate Helmholtz–Kirchhoff velocity field $V_n = \sum_{j \neq n} \Gamma_j / \overline{z_{jn}}$
  (together with its exact bridge to `TauCeti.PDE.kirchhoffVelocity`).
* **Definition 2.1**: total vorticity $\Gamma$, total vortex angular momentum
  $L$, subset sums $\Gamma_J$ and $L_J$, and the fundamental identities
  $\Gamma_J^2 = \sum_{j \in J} \Gamma_j^2 + 2 L_J$ and $L_{J_1 \sqcup J_2} = L_{J_1} + L_{J_2} +
  \Gamma_{J_1} \Gamma_{J_2}$.
* **Definition 2.2**: stationary configurations.
* **Definition 2.3**: equilibria, rigidly translating configurations, relative
  equilibria, and collapse configurations, plus their four-way characterization of stationary
  configurations.
* **Definition 2.4**: affine similarity equivalence of configurations and normalized configurations.
* **Definition 3.1** and **Definition 3.2**: central configurations, the extended
  polynomial system (6) in $(\mathcal{Z}, \mathcal{W}) \in \mathbb{C}^{2\mathfrak{N}}$, scale
  invariance $R_a$, center-of-vorticity identities $\sum_n \Gamma_n z_n = \sum_n \Gamma_n w_n = 0$,
  and moment identities $\Lambda I = \overline{\Lambda} I = L$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_09715

open scoped BigOperators ComplexConjugate

/-! ### Configuration space, collision set, and vortex vector field (Section 2, eq. (1)) -/

/-- The collision set $\Delta = \{z \in \mathbb{C}^N : \exists j \neq k,\; z_j = z_k\}$. -/
def collisionSet (N : ℕ) : Set (Fin N → ℂ) :=
  {z | ∃ j k : Fin N, j ≠ k ∧ z j = z k}

/-- Simp characterization of membership in `collisionSet N`. -/
@[simp]
theorem mem_collisionSet_iff {N : ℕ} {z : Fin N → ℂ} :
    z ∈ collisionSet N ↔ ∃ j k : Fin N, j ≠ k ∧ z j = z k :=
  Iff.rfl

/-- A configuration $z \in \mathbb{C}^N \setminus \Delta$ is collision-free if pairwise distinct
indices occupy distinct positions in $\mathbb{C}$. -/
def IsCollisionFree {N : ℕ} (z : Fin N → ℂ) : Prop :=
  Pairwise fun j k : Fin N ↦ z j ≠ z k

/-- Characterization of `IsCollisionFree` as membership in the complement of `collisionSet N`. -/
@[simp]
theorem isCollisionFree_iff_not_mem_collisionSet {N : ℕ} {z : Fin N → ℂ} :
    IsCollisionFree z ↔ z ∉ collisionSet N := by
  simp only [IsCollisionFree, Pairwise, mem_collisionSet_iff, not_exists, not_and]

/-- Pairwise distinctness extracted from `IsCollisionFree`. -/
theorem IsCollisionFree.ne {N : ℕ} {z : Fin N → ℂ} (hz : IsCollisionFree z)
    {j k : Fin N} (hjk : j ≠ k) : z j ≠ z k :=
  hz hjk

/-- Difference $z_{jk} = z_k - z_j$ following Section 2 (`z_{jn} = z_n - z_j`). -/
def configDiff {N : ℕ} (z : Fin N → ℂ) (j k : Fin N) : ℂ :=
  z k - z j

/-- Unfolding lemma for `configDiff`. -/
@[simp]
theorem configDiff_apply {N : ℕ} (z : Fin N → ℂ) (j k : Fin N) :
    configDiff z j k = z k - z j :=
  rfl

/-- Antisymmetry $z_{kj} = -z_{jk}$ of configuration differences. -/
theorem configDiff_swap {N : ℕ} (z : Fin N → ℂ) (j k : Fin N) :
    configDiff z k j = -configDiff z j k := by
  simp [configDiff]

/-- Diagonal vanishing $z_{jj} = 0$. -/
theorem configDiff_self {N : ℕ} (z : Fin N → ℂ) (j : Fin N) :
    configDiff z j j = 0 :=
  sub_self (z j)

/-- Cocycle relation $z_{jk} + z_{kl} = z_{jl}$. -/
theorem configDiff_add_configDiff {N : ℕ} (z : Fin N → ℂ) (j k l : Fin N) :
    configDiff z j k + configDiff z k l = configDiff z j l := by
  simp [configDiff]

/-- The Helmholtz–Kirchhoff conjugate velocity field (eq. (1)):
$V_n(z) = \sum_{j \neq n} \frac{\Gamma_j}{\overline{z_n - z_j}}$, where $\dot{z}_n = i V_n(z)$. -/
def vortexVelocity {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) (n : Fin N) : ℂ :=
  ∑ j ∈ Finset.univ.erase n, (Γ j : ℂ) / conj (z n - z j)

/-- Unfolding lemma for `vortexVelocity`. -/
@[simp]
theorem vortexVelocity_apply {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) (n : Fin N) :
    vortexVelocity Γ z n = ∑ j ∈ Finset.univ.erase n, (Γ j : ℂ) / conj (z n - z j) :=
  rfl

/-- Equivalence of the two forms of eq. (1):
$\sum_{j \neq n} \frac{\Gamma_j (z_n - z_j)}{\|z_n - z_j\|^2} =
\sum_{j \neq n} \frac{\Gamma_j}{\overline{z_n - z_j}}$. -/
theorem vortexVelocity_eq_sum_norm_sq {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) (n : Fin N) :
    vortexVelocity Γ z n =
      ∑ j ∈ Finset.univ.erase n, (Γ j : ℂ) * (z n - z j) / (‖z n - z j‖ : ℂ) ^ 2 := by
  rw [vortexVelocity_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : z n - z j = 0
  · simp [h]
  · have hconj : conj (z n - z j) ≠ 0 := star_ne_zero.mpr h
    have hmul : (z n - z j) * conj (z n - z j) = (‖z n - z j‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    rw [← hmul]
    field_simp

/-- Exact bridge between the paper's velocity vector $\dot{z}_n = i V_n(z)$ (in time units absorbing
$2\pi$) and `TauCeti.PDE.kirchhoffVelocity`:
$i V_n(z) = (2 \pi) \cdot V_{\Gamma}^{\mathrm{Kirchhoff}}(z)_n$. -/
theorem I_mul_vortexVelocity_eq_two_pi_smul_kirchhoffVelocity {N : ℕ}
    (Γ : Fin N → ℝ) (z : Fin N → ℂ) (n : Fin N) :
    Complex.I * vortexVelocity Γ z n =
      (2 * Real.pi) • TauCeti.PDE.kirchhoffVelocity Γ z n := by
  rw [vortexVelocity_eq_sum_norm_sq, TauCeti.PDE.kirchhoffVelocity_eq_sum_erase,
    Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.PDE.planarBiotSavartKernel_def, smul_comm, Complex.real_smul, Complex.real_smul]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  by_cases h : z n - z j = 0
  · simp [h]
  · have hnorm : (‖z n - z j‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    field_simp
    push_cast
    ring

/-! ### Definition 2.1: Total vorticity and vortex angular momentum -/

/-- Subset vorticity $\Gamma_J = \sum_{j \in J} \Gamma_j$ (Definition 2.1). -/
def subsetVorticity {N : ℕ} (Γ : Fin N → ℝ) (J : Finset (Fin N)) : ℝ :=
  ∑ j ∈ J, Γ j

/-- Unfolding lemma for `subsetVorticity`. -/
@[simp]
theorem subsetVorticity_apply {N : ℕ} (Γ : Fin N → ℝ) (J : Finset (Fin N)) :
    subsetVorticity Γ J = ∑ j ∈ J, Γ j :=
  rfl

/-- Total vorticity $\Gamma = \sum_{j=1}^N \Gamma_j$ (Definition 2.1). -/
def totalVorticity {N : ℕ} (Γ : Fin N → ℝ) : ℝ :=
  subsetVorticity Γ Finset.univ

/-- Unfolding lemma for `totalVorticity`. -/
@[simp]
theorem totalVorticity_apply {N : ℕ} (Γ : Fin N → ℝ) :
    totalVorticity Γ = ∑ j : Fin N, Γ j :=
  rfl

/-- Subset vortex angular momentum $L_J = \sum_{j < k,\; j, k \in J} \Gamma_j \Gamma_k$
(Definition 2.1). -/
def subsetAngularMomentum {N : ℕ} (Γ : Fin N → ℝ) (J : Finset (Fin N)) : ℝ :=
  ∑ j ∈ J, ∑ k ∈ J.filter (j < ·), Γ j * Γ k

/-- Unfolding lemma for `subsetAngularMomentum`. -/
@[simp]
theorem subsetAngularMomentum_apply {N : ℕ} (Γ : Fin N → ℝ) (J : Finset (Fin N)) :
    subsetAngularMomentum Γ J = ∑ j ∈ J, ∑ k ∈ J.filter (j < ·), Γ j * Γ k :=
  rfl

/-- Total vortex angular momentum $L = \sum_{1 \le j < k \le N} \Gamma_j \Gamma_k$
(Definition 2.1). -/
def totalAngularMomentum {N : ℕ} (Γ : Fin N → ℝ) : ℝ :=
  subsetAngularMomentum Γ Finset.univ

/-- Unfolding lemma for `totalAngularMomentum`. -/
@[simp]
theorem totalAngularMomentum_apply {N : ℕ} (Γ : Fin N → ℝ) :
    totalAngularMomentum Γ = ∑ j : Fin N, ∑ k ∈ Finset.univ.filter (j < ·), Γ j * Γ k :=
  rfl

/-- Off-diagonal double-sum representation $2 L_J = \sum_{j \in J} \sum_{k \in J \setminus \{j\}}
\Gamma_j \Gamma_k$. -/
theorem two_mul_subsetAngularMomentum_eq_sum_offDiag {N : ℕ} (Γ : Fin N → ℝ)
    (J : Finset (Fin N)) :
    2 * subsetAngularMomentum Γ J = ∑ j ∈ J, ∑ k ∈ J.erase j, Γ j * Γ k := by
  have hsplit : ∀ j ∈ J, ∑ k ∈ J.erase j, Γ j * Γ k =
      (∑ k ∈ J.filter (j < ·), Γ j * Γ k) + (∑ k ∈ J.filter (· < j), Γ j * Γ k) := by
    intro j _
    rw [← Finset.sum_union]
    · congr 1
      ext k
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun ⟨hne, hk⟩ ↦ (lt_or_gt_of_ne hne.symm).imp (fun h ↦ ⟨hk, h⟩) (fun h ↦ ⟨hk, h⟩),
        fun h ↦ h.elim (fun ⟨hk, hlt⟩ ↦ ⟨hlt.ne', hk⟩) (fun ⟨hk, hlt⟩ ↦ ⟨hlt.ne, hk⟩)⟩
    · rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_filter] at hk1 hk2
      exact lt_asymm hk1.2 hk2.2
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hswap : (∑ j ∈ J, ∑ k ∈ J.filter (· < j), Γ j * Γ k) =
      ∑ k ∈ J, ∑ j ∈ J.filter (k < ·), Γ k * Γ j := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hswap, ← two_mul, subsetAngularMomentum_apply]

/-- Fundamental quadratic identity $\Gamma_J^2 = \sum_{j \in J} \Gamma_j^2 + 2 L_J$ used throughout
Sections 4 and 5. -/
theorem sq_subsetVorticity_eq {N : ℕ} (Γ : Fin N → ℝ) (J : Finset (Fin N)) :
    subsetVorticity Γ J ^ 2 = (∑ j ∈ J, Γ j ^ 2) + 2 * subsetAngularMomentum Γ J := by
  rw [two_mul_subsetAngularMomentum_eq_sum_offDiag, subsetVorticity_apply, sq, Finset.mul_sum]
  have hrow : ∀ j ∈ J, (∑ k ∈ J, Γ k) * Γ j = Γ j ^ 2 + ∑ k ∈ J.erase j, Γ j * Γ k := by
    intro j hj
    rw [← Finset.add_sum_erase J _ hj, add_mul, sq, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm (Γ k) (Γ j)
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]

/-- Disjoint-union decomposition $L_{J_1 \cup J_2} = L_{J_1} + L_{J_2} + \Gamma_{J_1} \Gamma_{J_2}$
for disjoint subsets $J_1, J_2 \subseteq \{1, \dots, N\}$. -/
theorem subsetAngularMomentum_disjoint_union {N : ℕ} (Γ : Fin N → ℝ)
    {J₁ J₂ : Finset (Fin N)} (hdisj : Disjoint J₁ J₂) :
    subsetAngularMomentum Γ (J₁ ∪ J₂) =
      subsetAngularMomentum Γ J₁ + subsetAngularMomentum Γ J₂ +
        subsetVorticity Γ J₁ * subsetVorticity Γ J₂ := by
  have hsq := sq_subsetVorticity_eq Γ (J₁ ∪ J₂)
  have hsq1 := sq_subsetVorticity_eq Γ J₁
  have hsq2 := sq_subsetVorticity_eq Γ J₂
  have hvort : subsetVorticity Γ (J₁ ∪ J₂) = subsetVorticity Γ J₁ + subsetVorticity Γ J₂ :=
    Finset.sum_union hdisj
  have hsum2 : (∑ j ∈ J₁ ∪ J₂, Γ j ^ 2) = (∑ j ∈ J₁, Γ j ^ 2) + (∑ j ∈ J₂, Γ j ^ 2) :=
    Finset.sum_union hdisj
  have hexp : (subsetVorticity Γ J₁ + subsetVorticity Γ J₂) ^ 2 =
      subsetVorticity Γ J₁ ^ 2 + subsetVorticity Γ J₂ ^ 2 +
        2 * (subsetVorticity Γ J₁ * subsetVorticity Γ J₂) := by ring
  rw [hvort, hexp, hsq1, hsq2, hsum2] at hsq
  linarith

/-- Single-vertex insertion identity $L_{\{u\} \cup J} = L_J + \Gamma_u \Gamma_J$ for $u \notin J$.
-/
theorem subsetAngularMomentum_insert {N : ℕ} (Γ : Fin N → ℝ) {u : Fin N} {J : Finset (Fin N)}
    (hu : u ∉ J) :
    subsetAngularMomentum Γ (insert u J) =
      subsetAngularMomentum Γ J + Γ u * subsetVorticity Γ J := by
  have heq : insert u J = {u} ∪ J := by ext x; simp
  have hdisj : Disjoint ({u} : Finset (Fin N)) J := Finset.disjoint_singleton_left.mpr hu
  have hsingle : subsetAngularMomentum Γ {u} = 0 := by
    simp only [subsetAngularMomentum_apply, Finset.sum_singleton]
    have hempty : ({u} : Finset (Fin N)).filter (u < ·) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and]
      rintro rfl; exact lt_irrefl x
    rw [hempty, Finset.sum_empty]
  have hvsingle : subsetVorticity Γ {u} = Γ u := Finset.sum_singleton _ _
  rw [heq, subsetAngularMomentum_disjoint_union Γ hdisj, hsingle, hvsingle, zero_add]

/-- Nonzero real vorticities on a nonempty subset $J$ cannot simultaneously satisfy $\Gamma_J = 0$
and $L_J = 0$. -/
theorem not_subsetVorticity_eq_zero_and_subsetAngularMomentum_eq_zero {N : ℕ}
    {Γ : Fin N → ℝ} {J : Finset (Fin N)} (hJ : J.Nonempty) (hΓ : ∀ j ∈ J, Γ j ≠ 0) :
    ¬ (subsetVorticity Γ J = 0 ∧ subsetAngularMomentum Γ J = 0) := by
  rintro ⟨hv, hL⟩
  have hsq := sq_subsetVorticity_eq Γ J
  rw [hv, hL] at hsq
  obtain ⟨j₀, hj₀⟩ := hJ
  have hpos : 0 < ∑ j ∈ J, Γ j ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ sq_nonneg (Γ j)) ⟨j₀, hj₀, sq_pos_of_ne_zero (hΓ j₀ hj₀)⟩
  linarith

/-! ### Definitions 2.2, 2.3, 2.4: Stationary configurations, four classes, and equivalence -/

/-- **Definition 2.2**: A collision-free configuration $z \in \mathbb{C}^N
\setminus \Delta$ is *stationary* if there exists $\Lambda \in \mathbb{C}$ such that
$V_j(z) - V_k(z) = \Lambda (z_j - z_k)$ for all $1 \le j, k \le N$. -/
def IsStationaryConfig {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) : Prop :=
  IsCollisionFree z ∧ ∃ Λ : ℂ, ∀ j k : Fin N,
    vortexVelocity Γ z j - vortexVelocity Γ z k = Λ * (z j - z k)

/-- **Definition 2.3(i)**: $z \in \mathbb{C}^N \setminus \Delta$ is an
*equilibrium* if $V_n(z) = 0$ for all $n$. -/
def IsEquilibriumConfig {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) : Prop :=
  IsCollisionFree z ∧ ∀ n : Fin N, vortexVelocity Γ z n = 0

/-- **Definition 2.3(ii)**: $z \in \mathbb{C}^N \setminus \Delta$ is *rigidly
translating* if $V_n(z) = c$ for all $n$, for some $c \in \mathbb{C} \setminus \{0\}$. -/
def IsRigidlyTranslatingConfig {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) : Prop :=
  IsCollisionFree z ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ n : Fin N, vortexVelocity Γ z n = c

/-- **Definition 2.3(iii)**: $z \in \mathbb{C}^N \setminus \Delta$ is a *relative
equilibrium* if there exist $\omega \in \mathbb{R} \setminus \{0\}$ and $z_0 \in \mathbb{C}$ such
that $V_n(z) = \omega (z_n - z_0)$ for all $n$. -/
def IsRelativeEquilibriumConfig {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) : Prop :=
  IsCollisionFree z ∧ ∃ (ω : ℝ) (z₀ : ℂ), ω ≠ 0 ∧
    ∀ n : Fin N, vortexVelocity Γ z n = (ω : ℂ) * (z n - z₀)

/-- **Definition 2.3(iv)**: $z \in \mathbb{C}^N \setminus \Delta$ is a *collapse
configuration* if there exist $\Lambda, z_0 \in \mathbb{C}$ with $\mathrm{Im}(\Lambda) \neq 0$ such
that $V_n(z) = \Lambda (z_n - z_0)$ for all $n$. -/
def IsCollapseConfig {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) : Prop :=
  IsCollisionFree z ∧ ∃ Λ z₀ : ℂ, Λ.im ≠ 0 ∧
    ∀ n : Fin N, vortexVelocity Γ z n = Λ * (z n - z₀)

/-- Every stationary configuration with $N \ge 1$ belongs to one of the four O'Neil classes
(equilibrium, rigidly translating, relative equilibrium, or collapse configuration), and conversely
every configuration in any of the four classes is stationary. -/
theorem isStationaryConfig_iff_four_classes {N : ℕ} [NeZero N]
    (Γ : Fin N → ℝ) (z : Fin N → ℂ) :
    IsStationaryConfig Γ z ↔
      IsEquilibriumConfig Γ z ∨ IsRigidlyTranslatingConfig Γ z ∨
        IsRelativeEquilibriumConfig Γ z ∨ IsCollapseConfig Γ z := by
  let i₀ : Fin N := ⟨0, NeZero.pos N⟩
  constructor
  · rintro ⟨hcf, Λ, hΛ⟩
    by_cases hΛ0 : Λ = 0
    · by_cases hc0 : vortexVelocity Γ z i₀ = 0
      · left
        refine ⟨hcf, fun n ↦ ?_⟩
        have h := hΛ n i₀
        rw [hΛ0, zero_mul, hc0, sub_zero] at h
        exact h
      · right; left
        refine ⟨hcf, vortexVelocity Γ z i₀, hc0, fun n ↦ ?_⟩
        have h := hΛ n i₀
        rw [hΛ0, zero_mul, sub_eq_zero] at h
        exact h
    · let z₀ : ℂ := z i₀ - vortexVelocity Γ z i₀ / Λ
      have hcenter : ∀ n : Fin N, vortexVelocity Γ z n = Λ * (z n - z₀) := by
        intro n
        have h := hΛ n i₀
        have heq : vortexVelocity Γ z n = vortexVelocity Γ z i₀ + Λ * (z n - z i₀) :=
          eq_add_of_sub_eq' h
        rw [heq]
        dsimp [z₀]
        field_simp
        ring
      by_cases him : Λ.im = 0
      · right; right; left
        have hre_eq : (Λ.re : ℂ) = Λ := Complex.ext rfl (by simp [him])
        have hre_ne : Λ.re ≠ 0 := by
          intro hre
          apply hΛ0
          rw [← hre_eq, hre, Complex.ofReal_zero]
        exact ⟨hcf, Λ.re, z₀, hre_ne, fun n ↦ by rw [hre_eq]; exact hcenter n⟩
      · right; right; right
        exact ⟨hcf, Λ, z₀, him, hcenter⟩
  · rintro (⟨hcf, heq⟩ | ⟨hcf, c, _, hc⟩ | ⟨hcf, ω, z₀, _, hrel⟩ | ⟨hcf, Λ, z₀, _, hcol⟩)
    · exact ⟨hcf, 0, fun j k ↦ by rw [heq j, heq k]; simp⟩
    · exact ⟨hcf, 0, fun j k ↦ by rw [hc j, hc k]; simp⟩
    · exact ⟨hcf, ω, fun j k ↦ by rw [hrel j, hrel k]; ring⟩
    · exact ⟨hcf, Λ, fun j k ↦ by rw [hcol j, hcol k]; ring⟩

/-- **Definition 2.4**: Two configurations $z, z' \in \mathbb{C}^N$ are *equivalent* if there exist
$a, b \in \mathbb{C}$ with $b \neq 0$ such that $z'_n = b (z_n + a)$ for all $1 \le n \le N$. -/
def ConfigEquiv {N : ℕ} (z z' : Fin N → ℂ) : Prop :=
  ∃ a b : ℂ, b ≠ 0 ∧ ∀ n : Fin N, z' n = b * (z n + a)

/-- `ConfigEquiv` is an equivalence relation on $\mathbb{C}^N$. -/
theorem equivalence_configEquiv (N : ℕ) : Equivalence (@ConfigEquiv N) where
  refl z := ⟨0, 1, one_ne_zero, fun n ↦ by simp⟩
  symm := by
    rintro z z' ⟨a, b, hb, h⟩
    refine ⟨-(b * a), b⁻¹, inv_ne_zero hb, fun n ↦ ?_⟩
    rw [h n]
    field_simp
    ring
  trans := by
    rintro z₁ z₂ z₃ ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
    refine ⟨a₁ + a₂ / b₁, b₂ * b₁, mul_ne_zero hb₂ hb₁, fun n ↦ ?_⟩
    rw [h₂ n, h₁ n]
    field_simp
    ring

/-- A configuration is translation-normalized when its center of vorticity vanishes
($\sum_{n=1}^N \Gamma_n z_n = 0$, Definition 2.4 & eq. (5)). -/
def IsTranslationNormalized {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) : Prop :=
  (∑ n : Fin N, (Γ n : ℂ) * z n) = 0

/-- A configuration ($N \ge 2$) is rotation-normalized when $z_{12} = z_2 - z_1 \in \mathbb{R}$
(Definition 2.4 & Section 3.1 line 274). -/
def IsRotationNormalized {N : ℕ} (hN : 2 ≤ N) (z : Fin N → ℂ) : Prop :=
  (z ⟨1, by omega⟩ - z ⟨0, by omega⟩).im = 0

/-- A central configuration is dilation-normalized when its proportionality constant satisfies
$|\Lambda| = 1$ (Definition 2.4 & Section 3.1 line 255). -/
def IsDilationNormalized {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) : Prop :=
  IsCollisionFree z ∧ ∃ Λ z₀ : ℂ, ‖Λ‖ = 1 ∧
    ∀ n : Fin N, vortexVelocity Γ z n = Λ * (z n - z₀)

/-- **Definition 2.4**: A *normalized configuration* ($N \ge 2$) is normalized in translation,
rotation, and dilation. -/
def IsNormalizedConfig {N : ℕ} (hN : 2 ≤ N) (Γ : Fin N → ℝ) (z : Fin N → ℂ) : Prop :=
  IsTranslationNormalized Γ z ∧ IsRotationNormalized hN z ∧ IsDilationNormalized Γ z

/-! ### Section 3.1: Central configurations and the extended polynomial system (6) -/

/-- **Definition 3.1**: Relative equilibria and collapse configurations are both
called *central configurations*. -/
def IsCentralConfig {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) : Prop :=
  IsRelativeEquilibriumConfig Γ z ∨ IsCollapseConfig Γ z

/-- Unified characterization of central configurations via eq. (2): $z \in \mathbb{C}^N
\setminus \Delta$ is a central
configuration iff $V_n(z) = \Lambda (z_n - z_0)$ for some $\Lambda \in \mathbb{C} \setminus \{0\}$
and $z_0 \in \mathbb{C}$. -/
theorem isCentralConfig_iff {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) :
    IsCentralConfig Γ z ↔
      IsCollisionFree z ∧ ∃ Λ z₀ : ℂ, Λ ≠ 0 ∧
        ∀ n : Fin N, vortexVelocity Γ z n = Λ * (z n - z₀) := by
  constructor
  · rintro (⟨hcf, ω, z₀, hω, h⟩ | ⟨hcf, Λ, z₀, him, h⟩)
    · exact ⟨hcf, ω, z₀, Complex.ofReal_ne_zero.mpr hω, h⟩
    · refine ⟨hcf, Λ, z₀, ?_, h⟩
      intro h0
      rw [h0, Complex.zero_im] at him
      exact him rfl
  · rintro ⟨hcf, Λ, z₀, hΛ, h⟩
    by_cases him : Λ.im = 0
    · left
      have hre_eq : (Λ.re : ℂ) = Λ := Complex.ext rfl (by simp [him])
      have hre_ne : Λ.re ≠ 0 := fun h0 ↦ hΛ (by rw [← hre_eq, h0, Complex.ofReal_zero])
      exact ⟨hcf, Λ.re, z₀, hre_ne, fun n ↦ by rw [hre_eq]; exact h n⟩
    · right
      exact ⟨hcf, Λ, z₀, him, hcenter_eq h⟩
where
  hcenter_eq {N : ℕ} {Γ : Fin N → ℝ} {z : Fin N → ℂ} {Λ z₀ : ℂ}
      (h : ∀ n : Fin N, vortexVelocity Γ z n = Λ * (z n - z₀)) :
      ∀ n : Fin N, vortexVelocity Γ z n = Λ * (z n - z₀) := h

/-- Helper for replacing `Finset.erase` sums with `if`-guarded sums on a `Finset`. -/
private theorem sum_erase_eq_sum_ite {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    (s : Finset ι) {n : ι} (hn : n ∈ s) (f : ι → M) :
    ∑ j ∈ s.erase n, f j = ∑ j ∈ s, if j = n then 0 else f j := by
  rw [← Finset.add_sum_erase s (fun j ↦ if j = n then 0 else f j) hn]
  simp only [↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]

/-- A translation-removed central configuration ($\Lambda z_n = V_n(z)$, eq. (4)) satisfies the
center-of-vorticity and angular-momentum identities (eq. (5)):
$\sum_{n=1}^N \Gamma_n z_n = 0$ and $\Lambda \sum_{n=1}^N \Gamma_n \|z_n\|^2 = L$. -/
theorem centered_centralConfig_identities {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) {Λ : ℂ}
    (hcf : IsCollisionFree z) (hΛ : Λ ≠ 0)
    (heq : ∀ n : Fin N, Λ * z n = vortexVelocity Γ z n) :
    (∑ n : Fin N, (Γ n : ℂ) * z n) = 0 ∧
      Λ * (∑ n : Fin N, (Γ n : ℂ) * (‖z n‖ : ℂ) ^ 2) = (totalAngularMomentum Γ : ℂ) := by
  constructor
  · have hmul : Λ * ∑ n : Fin N, (Γ n : ℂ) * z n = 0 := by
      rw [Finset.mul_sum]
      have h1 : ∀ n : Fin N, Λ * ((Γ n : ℂ) * z n) = (Γ n : ℂ) * vortexVelocity Γ z n :=
        fun n ↦ by rw [← mul_assoc, mul_comm Λ, mul_assoc, heq n]
      simp_rw [h1, vortexVelocity_apply, Finset.mul_sum]
      have hfull : (∑ n : Fin N, ∑ j ∈ Finset.univ.erase n,
            (Γ n : ℂ) * ((Γ j : ℂ) / conj (z n - z j))) =
          ∑ n : Fin N, ∑ j : Fin N,
            if j = n then 0 else (Γ n : ℂ) * ((Γ j : ℂ) / conj (z n - z j)) :=
        Finset.sum_congr rfl fun n hn ↦ sum_erase_eq_sum_ite Finset.univ hn _
      rw [hfull]
      have hskew : (∑ n : Fin N, ∑ j : Fin N,
            if j = n then (0 : ℂ) else (Γ n : ℂ) * ((Γ j : ℂ) / conj (z n - z j))) =
          -(∑ n : Fin N, ∑ j : Fin N,
            if j = n then (0 : ℂ) else (Γ n : ℂ) * ((Γ j : ℂ) / conj (z n - z j))) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hjn : j = n
        · simp [hjn]
        · have hnj : n ≠ j := Ne.symm hjn
          simp only [hjn, hnj, ↓reduceIte]
          have hsub : conj (z j - z n) = -conj (z n - z j) := by rw [← neg_sub, map_neg]
          rw [hsub, div_neg, mul_neg]
          ring
      exact CharZero.eq_neg_self_iff.mp hskew
    exact (mul_eq_zero.mp hmul).resolve_left hΛ
  · rw [Finset.mul_sum]
    have hterm : ∀ n : Fin N, Λ * ((Γ n : ℂ) * (‖z n‖ : ℂ) ^ 2) =
        (Γ n : ℂ) * conj (z n) * vortexVelocity Γ z n := by
      intro n
      have hnorm : (‖z n‖ : ℂ) ^ 2 = z n * conj (z n) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
      rw [hnorm]
      calc Λ * ((Γ n : ℂ) * (z n * conj (z n)))
        _ = (Γ n : ℂ) * conj (z n) * (Λ * z n) := by ring
        _ = (Γ n : ℂ) * conj (z n) * vortexVelocity Γ z n := by rw [heq n]
    simp_rw [hterm, vortexVelocity_apply, Finset.mul_sum]
    have hoff : (∑ n : Fin N, ∑ j ∈ Finset.univ.erase n,
          (Γ n : ℂ) * conj (z n) * ((Γ j : ℂ) / conj (z n - z j))) =
        ∑ n : Fin N, ∑ j ∈ Finset.univ.erase n,
          (Γ n : ℂ) * (Γ j : ℂ) * (conj (z n) / conj (z n - z j)) :=
      Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hoff]
    have h2 : 2 * (∑ n : Fin N, ∑ j ∈ Finset.univ.erase n,
          (Γ n : ℂ) * (Γ j : ℂ) * (conj (z n) / conj (z n - z j))) =
        ∑ n : Fin N, ∑ j ∈ Finset.univ.erase n, (Γ n : ℂ) * (Γ j : ℂ) := by
      have hswap : (∑ n : Fin N, ∑ j ∈ Finset.univ.erase n,
            (Γ n : ℂ) * (Γ j : ℂ) * (conj (z n) / conj (z n - z j))) =
          ∑ n : Fin N, ∑ j ∈ Finset.univ.erase n,
            (Γ n : ℂ) * (Γ j : ℂ) * (-conj (z j) / conj (z n - z j)) := by
        have h1 : ∀ n : Fin N, ∑ j ∈ Finset.univ.erase n,
            (Γ n : ℂ) * (Γ j : ℂ) * (conj (z n) / conj (z n - z j)) =
            ∑ j : Fin N, if j = n then 0 else
              (Γ n : ℂ) * (Γ j : ℂ) * (conj (z n) / conj (z n - z j)) :=
          fun n ↦ sum_erase_eq_sum_ite Finset.univ (Finset.mem_univ n) _
        have h2' : ∀ n : Fin N, ∑ j ∈ Finset.univ.erase n,
            (Γ n : ℂ) * (Γ j : ℂ) * (-conj (z j) / conj (z n - z j)) =
            ∑ j : Fin N, if j = n then 0 else
              (Γ n : ℂ) * (Γ j : ℂ) * (-conj (z j) / conj (z n - z j)) :=
          fun n ↦ sum_erase_eq_sum_ite Finset.univ (Finset.mem_univ n) _
        simp_rw [h1, h2']
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hjn : j = n
        · simp [hjn]
        · have hnj : n ≠ j := Ne.symm hjn
          simp only [hjn, hnj, ↓reduceIte]
          have hsub : conj (z j - z n) = -conj (z n - z j) := by rw [← neg_sub, map_neg]
          rw [hsub]
          ring
      rw [two_mul]
      conv_lhs => rhs; rw [hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hnj : n ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hd : conj (z n - z j) ≠ 0 := star_ne_zero.mpr (sub_ne_zero.mpr (hcf hnj))
      have hfrac : conj (z n) / conj (z n - z j) + -conj (z j) / conj (z n - z j) = 1 := by
        rw [← add_div, ← sub_eq_add_neg, ← map_sub, div_self hd]
      rw [← mul_add, hfrac, mul_one]
    have hL : (2 : ℂ) * (totalAngularMomentum Γ : ℂ) =
        ∑ n : Fin N, ∑ j ∈ Finset.univ.erase n, (Γ n : ℂ) * (Γ j : ℂ) := by
      have hr : 2 * totalAngularMomentum Γ =
          ∑ n : Fin N, ∑ j ∈ Finset.univ.erase n, Γ n * Γ j :=
        two_mul_subsetAngularMomentum_eq_sum_offDiag Γ Finset.univ
      exact_mod_cast hr
    exact mul_left_cancel₀ (two_ne_zero' ℂ) (h2.trans hL.symm)

/-- Carrier for $\mathcal{Q} = (\mathcal{Z}, \mathcal{W}) \in \mathbb{C}^{2\mathfrak{N}}$ in the
extended polynomial system (6), storing positions $z, w : \mathrm{Fin}\,N
\to \mathbb{C}$ and reciprocal differences $Z_{jk}, W_{jk} \in \mathbb{C}$. -/
structure ExtendedConfig (N : ℕ) where
  /-- Complex positions $z_1, \dots, z_N$. -/
  z : Fin N → ℂ
  /-- Conjugate complex positions $w_1, \dots, w_N$. -/
  w : Fin N → ℂ
  /-- Reciprocal $w$-differences $Z_{jk} = 1 / (w_k - w_j)$ for $j \neq k$ (0 on diagonal). -/
  Z : Fin N → Fin N → ℂ
  /-- Reciprocal $z$-differences $W_{jk} = 1 / (z_k - z_j)$ for $j \neq k$ (0 on diagonal). -/
  W : Fin N → Fin N → ℂ

/-- Difference $z_{jk} = z_k - z_j$ of `Q.z`. -/
def ExtendedConfig.zDiff {N : ℕ} (Q : ExtendedConfig N) (j k : Fin N) : ℂ :=
  Q.z k - Q.z j

/-- Difference $w_{jk} = w_k - w_j$ of `Q.w`. -/
def ExtendedConfig.wDiff {N : ℕ} (Q : ExtendedConfig N) (j k : Fin N) : ℂ :=
  Q.w k - Q.w j

/-- Squared complex mutual distance $r_{jk}^2 = z_{jk} w_{jk}$ (Section 3.1, line 302). -/
def ExtendedConfig.sqDist {N : ℕ} (Q : ExtendedConfig N) (j k : Fin N) : ℂ :=
  Q.zDiff j k * Q.wDiff j k

/-- Non-negative mutual distance modulus $|r_{jk}| = \sqrt{|z_{jk}| |w_{jk}|}$. -/
def ExtendedConfig.distMod {N : ℕ} (Q : ExtendedConfig N) (j k : Fin N) : ℝ :=
  Real.sqrt (‖Q.zDiff j k‖ * ‖Q.wDiff j k‖)

@[simp]
theorem ExtendedConfig.zDiff_apply {N : ℕ} (Q : ExtendedConfig N) (j k : Fin N) :
    Q.zDiff j k = Q.z k - Q.z j := rfl

@[simp]
theorem ExtendedConfig.wDiff_apply {N : ℕ} (Q : ExtendedConfig N) (j k : Fin N) :
    Q.wDiff j k = Q.w k - Q.w j := rfl

@[simp]
theorem ExtendedConfig.sqDist_apply {N : ℕ} (Q : ExtendedConfig N) (j k : Fin N) :
    Q.sqDist j k = (Q.z k - Q.z j) * (Q.w k - Q.w j) := rfl

@[simp]
theorem ExtendedConfig.distMod_apply {N : ℕ} (Q : ExtendedConfig N) (j k : Fin N) :
    Q.distMod j k = Real.sqrt (‖Q.z k - Q.z j‖ * ‖Q.w k - Q.w j‖) := rfl

/-- The rotation/rescaling action $R_a : (\mathcal{Z}, \mathcal{W}) \mapsto
(a \mathcal{Z}, a^{-1} \mathcal{W})$ for $a \in \mathbb{C} \setminus \{0\}$ (Section 3.1, line 270).
-/
def ExtendedConfig.rescale {N : ℕ} (a : ℂ) (Q : ExtendedConfig N) : ExtendedConfig N where
  z n := a * Q.z n
  w n := a⁻¹ * Q.w n
  Z j k := a * Q.Z j k
  W j k := a⁻¹ * Q.W j k

/-- Swapping the $\mathcal{Z}$ and $\mathcal{W}$ components (corresponding to switching `(z, Λ)`
with `(w, conj Λ)`, Section 3.3 line 411). -/
def ExtendedConfig.swapZW {N : ℕ} (Q : ExtendedConfig N) : ExtendedConfig N where
  z := Q.w
  w := Q.z
  Z := Q.W
  W := Q.Z

/-- Finite-set supremum defaulting to `0` on the empty `Finset`. -/
def supOrZero {ι : Type} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  if h : s.Nonempty then s.sup' h f else 0

private theorem supOrZero_mul_of_nonneg {ι : Type} (s : Finset ι) (f : ι → ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    supOrZero s (fun x ↦ c * f x) = c * supOrZero s f := by
  unfold supOrZero
  split_ifs with h
  · apply le_antisymm
    · exact Finset.sup'_le h _ fun x hx ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' f hx) hc
    · rcases eq_or_lt_of_le hc with rfl | hpos
      · simp
      · obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_mem_eq_sup' h f
        rw [hmax]
        exact Finset.le_sup' (fun x ↦ c * f x) hx₀
  · simp

/-- Maximal component modulus $\|\mathcal{Z}\| = \max(\max_n |z_n|, \max_{j < k} |Z_{jk}|)$
(Section 3.2, line 312). -/
def ExtendedConfig.normZ {N : ℕ} (Q : ExtendedConfig N) : ℝ :=
  max (supOrZero Finset.univ fun n ↦ ‖Q.z n‖)
    (supOrZero (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2) fun p ↦ ‖Q.Z p.1 p.2‖)

/-- Maximal component modulus $\|\mathcal{W}\| = \max(\max_n |w_n|, \max_{j < k} |W_{jk}|)$
(Section 3.2, line 313). -/
def ExtendedConfig.normW {N : ℕ} (Q : ExtendedConfig N) : ℝ :=
  Q.swapZW.normZ

@[simp]
theorem ExtendedConfig.swapZW_z {N : ℕ} (Q : ExtendedConfig N) : Q.swapZW.z = Q.w := rfl

@[simp]
theorem ExtendedConfig.swapZW_w {N : ℕ} (Q : ExtendedConfig N) : Q.swapZW.w = Q.z := rfl

@[simp]
theorem ExtendedConfig.swapZW_Z {N : ℕ} (Q : ExtendedConfig N) : Q.swapZW.Z = Q.W := rfl

@[simp]
theorem ExtendedConfig.swapZW_W {N : ℕ} (Q : ExtendedConfig N) : Q.swapZW.W = Q.Z := rfl

@[simp]
theorem ExtendedConfig.swapZW_swapZW {N : ℕ} (Q : ExtendedConfig N) : Q.swapZW.swapZW = Q := by
  cases Q; rfl

@[simp]
theorem ExtendedConfig.swapZW_normZ {N : ℕ} (Q : ExtendedConfig N) : Q.swapZW.normZ = Q.normW := rfl

@[simp]
theorem ExtendedConfig.swapZW_normW {N : ℕ} (Q : ExtendedConfig N) : Q.swapZW.normW = Q.normZ := by
  rw [← ExtendedConfig.swapZW_normZ, Q.swapZW_swapZW]

/-- Core algebraic equations of System (6) (`\label{equ:complexcc}`, lines 275–282, prior to
fixing the rotational gauge $z_{12} = w_{12}$ vs $\|\mathcal{Z}\| = \|\mathcal{W}\|$):
$|\Lambda| = 1$, $\Lambda z_n = \sum_{j \neq n} \Gamma_j Z_{jn}$,
$\overline{\Lambda} w_n = \sum_{j \neq n} \Gamma_j W_{jn}$,
$Z_{jk} w_{jk} = 1$ and $W_{jk} z_{jk} = 1$ for $j < k$, and skew-symmetry $Z_{kj} = -Z_{jk}$,
$W_{kj} = -W_{jk}$ (with $Z_{jj} = W_{jj} = 0$). -/
structure IsExtendedSolution {N : ℕ} (Γ : Fin N → ℝ) (Λ : ℂ) (Q : ExtendedConfig N) : Prop where
  /-- Dilation normalization $|\Lambda| = 1$ (line 255, so $\overline{\Lambda} = \Lambda^{-1}$). -/
  norm_lambda : ‖Λ‖ = 1
  /-- First equation of (6): $\Lambda z_n = \sum_{j \neq n} \Gamma_j Z_{jn}$. -/
  eq_z : ∀ n : Fin N, Λ * Q.z n = ∑ j ∈ Finset.univ.erase n, (Γ j : ℂ) * Q.Z j n
  /-- Second equation of (6): $\overline{\Lambda} w_n = \sum_{j \neq n} \Gamma_j W_{jn}$. -/
  eq_w : ∀ n : Fin N, conj Λ * Q.w n = ∑ j ∈ Finset.univ.erase n, (Γ j : ℂ) * Q.W j n
  /-- Reciprocal relation $Z_{jk} (w_k - w_j) = 1$ for $j < k$. -/
  mul_wDiff : ∀ j k : Fin N, j < k → Q.Z j k * Q.wDiff j k = 1
  /-- Reciprocal relation $W_{jk} (z_k - z_j) = 1$ for $j < k$. -/
  mul_zDiff : ∀ j k : Fin N, j < k → Q.W j k * Q.zDiff j k = 1
  /-- Skew-symmetry $Z_{jk} = -Z_{kj}$ for all $j, k$ (giving $Z_{jj} = 0$). -/
  skew_Z : ∀ j k : Fin N, Q.Z j k = -Q.Z k j
  /-- Skew-symmetry $W_{jk} = -W_{kj}$ for all $j, k$ (giving $W_{jj} = 0$). -/
  skew_W : ∀ j k : Fin N, Q.W j k = -Q.W k j

/-- **Definition 3.2**: A *complex
normalized central configuration* of the planar $N$-vortex problem ($N \ge 2$) is a solution of
System (6) including the gauge $z_{12} = w_{12}$. -/
def IsComplexNormalizedCC {N : ℕ} (hN : 2 ≤ N) (Γ : Fin N → ℝ) (Λ : ℂ)
    (Q : ExtendedConfig N) : Prop :=
  IsExtendedSolution Γ Λ Q ∧
    Q.zDiff ⟨0, by omega⟩ ⟨1, by omega⟩ = Q.wDiff ⟨0, by omega⟩ ⟨1, by omega⟩

/-- **Definition 3.2**: A *real normalized
central configuration* is a complex normalized central configuration satisfying
$z_n = \overline{w_n}$ for all $n = 1, \dots, N$. -/
def IsRealNormalizedCC {N : ℕ} (hN : 2 ≤ N) (Γ : Fin N → ℝ) (Λ : ℂ)
    (Q : ExtendedConfig N) : Prop :=
  IsComplexNormalizedCC hN Γ Λ Q ∧ ∀ n : Fin N, Q.z n = conj (Q.w n)

/-- System (6) with the max-norm gauge $\|\mathcal{Z}\| = \|\mathcal{W}\|$ introduced in Section 3.2
(line 318: "replace the normalization $z_{12} = w_{12}$ in System (6) by $\|\mathcal{Z}\| =
\|\mathcal{W}\|$"). -/
def IsMaxNormComplexCC {N : ℕ} (Γ : Fin N → ℝ) (Λ : ℂ) (Q : ExtendedConfig N) : Prop :=
  IsExtendedSolution Γ Λ Q ∧ Q.normZ = Q.normW

/-! ### Algebraic consequences of the extended polynomial system (6) -/

/-- Non-negativity of `ExtendedConfig.normZ`. -/
theorem ExtendedConfig.normZ_nonneg {N : ℕ} (Q : ExtendedConfig N) : 0 ≤ Q.normZ := by
  unfold ExtendedConfig.normZ supOrZero
  apply le_max_of_le_left
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans (norm_nonneg (Q.z i)) (Finset.le_sup' (fun n ↦ ‖Q.z n‖) hi)
  · exact le_rfl

/-- Non-negativity of `ExtendedConfig.normW`. -/
theorem ExtendedConfig.normW_nonneg {N : ℕ} (Q : ExtendedConfig N) : 0 ≤ Q.normW :=
  Q.swapZW.normZ_nonneg

/-- Upper-bound criterion for `ExtendedConfig.normZ`. -/
theorem ExtendedConfig.normZ_le_of_forall {N : ℕ} (Q : ExtendedConfig N) {B : ℝ}
    (hB : 0 ≤ B) (hz : ∀ n : Fin N, ‖Q.z n‖ ≤ B)
    (hZ : ∀ j k : Fin N, j < k → ‖Q.Z j k‖ ≤ B) :
    Q.normZ ≤ B := by
  unfold ExtendedConfig.normZ supOrZero
  apply max_le
  · split_ifs with h1
    · exact Finset.sup'_le h1 _ fun n _ ↦ hz n
    · exact hB
  · split_ifs with h2
    · exact Finset.sup'_le h2 _ fun p hp ↦ hZ p.1 p.2 (Finset.mem_filter.mp hp).2
    · exact hB

/-- Every position component satisfies $\|z_n\| \le \|\mathcal{Z}\|$. -/
theorem ExtendedConfig.norm_z_le_normZ {N : ℕ} (Q : ExtendedConfig N) (n : Fin N) :
    ‖Q.z n‖ ≤ Q.normZ := by
  unfold ExtendedConfig.normZ supOrZero
  apply le_trans _ (le_max_left _ _)
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨n, Finset.mem_univ n⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun i ↦ ‖Q.z i‖) (Finset.mem_univ n)

/-- Every position component satisfies $\|w_n\| \le \|\mathcal{W}\|$. -/
theorem ExtendedConfig.norm_w_le_normW {N : ℕ} (Q : ExtendedConfig N) (n : Fin N) :
    ‖Q.w n‖ ≤ Q.normW :=
  Q.swapZW.norm_z_le_normZ n

/-- Every off-diagonal reciprocal component with $j < k$ satisfies $\|Z_{jk}\| \le \|\mathcal{Z}\|$.
-/
theorem ExtendedConfig.norm_Z_le_normZ_of_lt {N : ℕ} (Q : ExtendedConfig N)
    {j k : Fin N} (hjk : j < k) : ‖Q.Z j k‖ ≤ Q.normZ := by
  unfold ExtendedConfig.normZ supOrZero
  apply le_trans _ (le_max_right _ _)
  have hmem : (j, k) ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2) := by
    simp [hjk]
  have hne : (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)).Nonempty := ⟨(j, k), hmem⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun p : Fin N × Fin N ↦ ‖Q.Z p.1 p.2‖) hmem

/-- For any solution of System (6), $\|Z_{jk}\| \le \|\mathcal{Z}\|$ for all $j, k$. -/
theorem IsExtendedSolution.norm_Z_le_normZ {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    {Q : ExtendedConfig N} (hQ : IsExtendedSolution Γ Λ Q) (j k : Fin N) :
    ‖Q.Z j k‖ ≤ Q.normZ := by
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact Q.norm_Z_le_normZ_of_lt hlt
  · have h0 : Q.Z j j = 0 := CharZero.eq_neg_self_iff.mp (hQ.skew_Z j j)
    rw [h0, norm_zero]
    exact Q.normZ_nonneg
  · rw [hQ.skew_Z j k, norm_neg]
    exact Q.norm_Z_le_normZ_of_lt hgt

/-- Symmetry of `IsExtendedSolution` under `swapZW` and $\Lambda \mapsto \overline{\Lambda}$
(Section 3.3, line 411). -/
theorem IsExtendedSolution.swapZW {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    {Q : ExtendedConfig N} (hQ : IsExtendedSolution Γ Λ Q) :
    IsExtendedSolution Γ (conj Λ) Q.swapZW where
  norm_lambda := by rw [Complex.norm_conj, hQ.norm_lambda]
  eq_z := hQ.eq_w
  eq_w n := by
    change conj (conj Λ) * Q.z n = ∑ j ∈ Finset.univ.erase n, (Γ j : ℂ) * Q.Z j n
    rw [RingHomInvPair.comp_apply_eq₂]
    exact hQ.eq_z n
  mul_wDiff := hQ.mul_zDiff
  mul_zDiff := hQ.mul_wDiff
  skew_Z := hQ.skew_W
  skew_W := hQ.skew_Z

/-- For any solution of System (6), $\|W_{jk}\| \le \|\mathcal{W}\|$ for all $j, k$. -/
theorem IsExtendedSolution.norm_W_le_normW {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    {Q : ExtendedConfig N} (hQ : IsExtendedSolution Γ Λ Q) (j k : Fin N) :
    ‖Q.W j k‖ ≤ Q.normW :=
  hQ.swapZW.norm_Z_le_normZ j k

/-- Reciprocal relation $Z_{jk} w_{jk} = 1$ holds for ALL $j \neq k$ (not just $j < k$). -/
theorem IsExtendedSolution.mul_wDiff_of_ne {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    {Q : ExtendedConfig N} (hQ : IsExtendedSolution Γ Λ Q) {j k : Fin N} (hjk : j ≠ k) :
    Q.Z j k * Q.wDiff j k = 1 := by
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact hQ.mul_wDiff j k hlt
  · have h := hQ.mul_wDiff k j hgt
    have hw : Q.wDiff j k = -Q.wDiff k j := by simp [ExtendedConfig.wDiff]
    rw [hQ.skew_Z j k, hw, neg_mul_neg]
    exact h

/-- Reciprocal relation $W_{jk} z_{jk} = 1$ holds for ALL $j \neq k$. -/
theorem IsExtendedSolution.mul_zDiff_of_ne {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    {Q : ExtendedConfig N} (hQ : IsExtendedSolution Γ Λ Q) {j k : Fin N} (hjk : j ≠ k) :
    Q.W j k * Q.zDiff j k = 1 :=
  hQ.swapZW.mul_wDiff_of_ne hjk

/-- Non-vanishing of $\Lambda$ for any solution of System (6). -/
theorem IsExtendedSolution.lambda_ne_zero {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    {Q : ExtendedConfig N} (hQ : IsExtendedSolution Γ Λ Q) : Λ ≠ 0 := by
  intro h0
  have h := hQ.norm_lambda
  rw [h0, norm_zero] at h
  exact zero_ne_one h

/-- Unit-circle identity $\Lambda \overline{\Lambda} = 1$, i.e. $\overline{\Lambda} = \Lambda^{-1}$
(line 278). -/
theorem IsExtendedSolution.conj_lambda_eq_inv {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    {Q : ExtendedConfig N} (hQ : IsExtendedSolution Γ Λ Q) : conj Λ = Λ⁻¹ := by
  apply mul_left_cancel₀ hQ.lambda_ne_zero
  rw [mul_inv_cancel₀ hQ.lambda_ne_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    hQ.norm_lambda, one_pow, Complex.ofReal_one]

/-- Collision-freeness of `Q.z` and `Q.w` for any solution of System (6). -/
theorem IsExtendedSolution.isCollisionFree_z {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    {Q : ExtendedConfig N} (hQ : IsExtendedSolution Γ Λ Q) : IsCollisionFree Q.z := by
  intro j k hjk heq
  have h := hQ.mul_zDiff_of_ne hjk
  simp [ExtendedConfig.zDiff, heq] at h

theorem IsExtendedSolution.isCollisionFree_w {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    {Q : ExtendedConfig N} (hQ : IsExtendedSolution Γ Λ Q) : IsCollisionFree Q.w :=
  hQ.swapZW.isCollisionFree_z

/-- Exact subset linear-momentum cancellation for `Q.z`:
$\Lambda \sum_{k \in I} \Gamma_k z_k = \sum_{k \in I} \sum_{j \notin I} \Gamma_k \Gamma_j Z_{jk}$.
-/
theorem IsExtendedSolution.lambda_mul_sum_z_subset {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    {Q : ExtendedConfig N} (hQ : IsExtendedSolution Γ Λ Q) (I : Finset (Fin N)) :
    Λ * (∑ k ∈ I, (Γ k : ℂ) * Q.z k) =
      ∑ k ∈ I, ∑ j ∈ Finset.univ \ I, (Γ k : ℂ) * (Γ j : ℂ) * Q.Z j k := by
  rw [Finset.mul_sum]
  have hrow : ∀ k ∈ I, Λ * ((Γ k : ℂ) * Q.z k) =
      (∑ j ∈ I.erase k, (Γ k : ℂ) * (Γ j : ℂ) * Q.Z j k) +
        (∑ j ∈ Finset.univ \ I, (Γ k : ℂ) * (Γ j : ℂ) * Q.Z j k) := by
    intro k hk
    have hmul : Λ * ((Γ k : ℂ) * Q.z k) = (Γ k : ℂ) * (Λ * Q.z k) := by ring
    rw [hmul, hQ.eq_z k, Finset.mul_sum]
    have hunion : Finset.univ.erase k = I.erase k ∪ (Finset.univ \ I) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_sdiff,
        true_and]
      exact ⟨fun hne ↦ if hj : j ∈ I then Or.inl ⟨hne, hj⟩ else Or.inr hj,
        fun h ↦ h.elim (fun ⟨hne, _⟩ ↦ hne) (fun hj heq ↦ hj (heq ▸ hk))⟩
    have hdisj : Disjoint (I.erase k) (Finset.univ \ I) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact (Finset.mem_sdiff.mp hj2).2 (Finset.mem_of_mem_erase hj1)
    rw [hunion, Finset.sum_union hdisj]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
  have hint : (∑ k ∈ I, ∑ j ∈ I.erase k, (Γ k : ℂ) * (Γ j : ℂ) * Q.Z j k) = 0 := by
    have hf : ∀ k ∈ I, ∑ j ∈ I.erase k, (Γ k : ℂ) * (Γ j : ℂ) * Q.Z j k =
        ∑ j ∈ I, (Γ k : ℂ) * (Γ j : ℂ) * Q.Z j k := by
      intro k hk
      rw [← Finset.add_sum_erase I _ hk]
      have h0 : Q.Z k k = 0 := CharZero.eq_neg_self_iff.mp (hQ.skew_Z k k)
      simp [h0]
    rw [Finset.sum_congr rfl hf]
    have hskew : (∑ k ∈ I, ∑ j ∈ I, (Γ k : ℂ) * (Γ j : ℂ) * Q.Z j k) =
        -(∑ k ∈ I, ∑ j ∈ I, (Γ k : ℂ) * (Γ j : ℂ) * Q.Z j k) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hQ.skew_Z k j]; ring
    exact CharZero.eq_neg_self_iff.mp hskew
  rw [hint, zero_add]

/-- Dual subset linear-momentum cancellation for `Q.w`:
$\overline{\Lambda} \sum_{k \in I} \Gamma_k w_k =
\sum_{k \in I} \sum_{j \notin I} \Gamma_k \Gamma_j W_{jk}$. -/
theorem IsExtendedSolution.conj_lambda_mul_sum_w_subset {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    {Q : ExtendedConfig N} (hQ : IsExtendedSolution Γ Λ Q) (I : Finset (Fin N)) :
    conj Λ * (∑ k ∈ I, (Γ k : ℂ) * Q.w k) =
      ∑ k ∈ I, ∑ j ∈ Finset.univ \ I, (Γ k : ℂ) * (Γ j : ℂ) * Q.W j k :=
  hQ.swapZW.lambda_mul_sum_z_subset I

/-- Global center-of-vorticity identity $\sum_{n=1}^N \Gamma_n z_n = 0$ for System (6) (eq. (5)). -/
theorem IsExtendedSolution.sum_vorticity_mul_z_eq_zero {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    {Q : ExtendedConfig N} (hQ : IsExtendedSolution Γ Λ Q) :
    (∑ n : Fin N, (Γ n : ℂ) * Q.z n) = 0 := by
  have h := hQ.lambda_mul_sum_z_subset Finset.univ
  simp only [Finset.sdiff_self, Finset.sum_empty, Finset.sum_const_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hQ.lambda_ne_zero

/-- Global center-of-vorticity identity $\sum_{n=1}^N \Gamma_n w_n = 0$ for System (6) (used at
line 482). -/
theorem IsExtendedSolution.sum_vorticity_mul_w_eq_zero {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    {Q : ExtendedConfig N} (hQ : IsExtendedSolution Γ Λ Q) :
    (∑ n : Fin N, (Γ n : ℂ) * Q.w n) = 0 :=
  hQ.swapZW.sum_vorticity_mul_z_eq_zero

/-- Complex moment of inertia $I(\mathcal{Q}) = \sum_{n=1}^N \Gamma_n z_n w_n$ for System (6). -/
def ExtendedConfig.complexInertia {N : ℕ} (Γ : Fin N → ℝ) (Q : ExtendedConfig N) : ℂ :=
  ∑ n : Fin N, (Γ n : ℂ) * Q.z n * Q.w n

/-- Subset virial identity for System (6): for any $K \subseteq \{1, \dots, N\}$ and
$i_0 : \mathrm{Fin}\,N$,
$\Lambda \sum_{k \in K} \Gamma_k z_k (w_k - w_{i_0}) = L_K +
\sum_{k \in K} \sum_{m \notin K} \Gamma_k \Gamma_m Z_{mk} (w_k - w_{i_0})$. -/
theorem IsExtendedSolution.lambda_mul_sum_z_wDiff_subset {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    {Q : ExtendedConfig N} (hQ : IsExtendedSolution Γ Λ Q)
    (K : Finset (Fin N)) (i₀ : Fin N) :
    Λ * (∑ k ∈ K, (Γ k : ℂ) * Q.z k * Q.wDiff i₀ k) =
      (subsetAngularMomentum Γ K : ℂ) +
        ∑ k ∈ K, ∑ m ∈ Finset.univ \ K, (Γ k : ℂ) * (Γ m : ℂ) * Q.Z m k * Q.wDiff i₀ k := by
  rw [Finset.mul_sum]
  have hrow : ∀ k ∈ K, Λ * ((Γ k : ℂ) * Q.z k * Q.wDiff i₀ k) =
      (∑ j ∈ K.erase k, (Γ k : ℂ) * (Γ j : ℂ) * Q.Z j k * Q.wDiff i₀ k) +
        (∑ m ∈ Finset.univ \ K, (Γ k : ℂ) * (Γ m : ℂ) * Q.Z m k * Q.wDiff i₀ k) := by
    intro k hk
    have hmul : Λ * ((Γ k : ℂ) * Q.z k * Q.wDiff i₀ k) =
        (Γ k : ℂ) * (Λ * Q.z k) * Q.wDiff i₀ k := by ring
    rw [hmul, hQ.eq_z k, Finset.mul_sum, Finset.sum_mul]
    have hunion : Finset.univ.erase k = K.erase k ∪ (Finset.univ \ K) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_sdiff,
        true_and]
      exact ⟨fun hne ↦ if hj : j ∈ K then Or.inl ⟨hne, hj⟩ else Or.inr hj,
        fun h ↦ h.elim (fun ⟨hne, _⟩ ↦ hne) (fun hj heq ↦ hj (heq ▸ hk))⟩
    have hdisj : Disjoint (K.erase k) (Finset.univ \ K) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact (Finset.mem_sdiff.mp hj2).2 (Finset.mem_of_mem_erase hj1)
    rw [hunion, Finset.sum_union hdisj]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
  congr 1
  have h2 : 2 * (∑ k ∈ K, ∑ j ∈ K.erase k, (Γ k : ℂ) * (Γ j : ℂ) * Q.Z j k * Q.wDiff i₀ k) =
      ∑ k ∈ K, ∑ j ∈ K.erase k, (Γ k : ℂ) * (Γ j : ℂ) := by
    have hswap : (∑ k ∈ K, ∑ j ∈ K.erase k, (Γ k : ℂ) * (Γ j : ℂ) * Q.Z j k * Q.wDiff i₀ k) =
        ∑ k ∈ K, ∑ j ∈ K.erase k, (Γ k : ℂ) * (Γ j : ℂ) * (-Q.Z j k * Q.wDiff i₀ j) := by
      have hf1 : ∀ k ∈ K, ∑ j ∈ K.erase k, (Γ k : ℂ) * (Γ j : ℂ) * Q.Z j k * Q.wDiff i₀ k =
          ∑ j ∈ K, if j = k then 0 else (Γ k : ℂ) * (Γ j : ℂ) * Q.Z j k * Q.wDiff i₀ k :=
        fun k hk ↦ sum_erase_eq_sum_ite K hk _
      have hf2 : ∀ k ∈ K, ∑ j ∈ K.erase k, (Γ k : ℂ) * (Γ j : ℂ) * (-Q.Z j k * Q.wDiff i₀ j) =
          ∑ j ∈ K, if j = k then 0 else (Γ k : ℂ) * (Γ j : ℂ) * (-Q.Z j k * Q.wDiff i₀ j) :=
        fun k hk ↦ sum_erase_eq_sum_ite K hk _
      rw [Finset.sum_congr rfl hf1, Finset.sum_congr rfl hf2]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j = k
      · simp [hjk]
      · have hkj : k ≠ j := Ne.symm hjk
        simp only [hjk, hkj, ↓reduceIte]
        rw [hQ.skew_Z k j]; ring
    rw [two_mul]
    conv_lhs => rhs; rw [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    have hdiff : Q.Z j k * Q.wDiff i₀ k + -Q.Z j k * Q.wDiff i₀ j = 1 := by
      calc Q.Z j k * Q.wDiff i₀ k + -Q.Z j k * Q.wDiff i₀ j
        _ = Q.Z j k * (Q.wDiff i₀ k - Q.wDiff i₀ j) := by ring
        _ = Q.Z j k * Q.wDiff j k := by simp [ExtendedConfig.wDiff]
        _ = 1 := hQ.mul_wDiff_of_ne hjk
    calc (Γ k : ℂ) * (Γ j : ℂ) * Q.Z j k * Q.wDiff i₀ k +
          (Γ k : ℂ) * (Γ j : ℂ) * (-Q.Z j k * Q.wDiff i₀ j)
      _ = (Γ k : ℂ) * (Γ j : ℂ) * (Q.Z j k * Q.wDiff i₀ k + -Q.Z j k * Q.wDiff i₀ j) := by ring
      _ = (Γ k : ℂ) * (Γ j : ℂ) := by rw [hdiff, mul_one]
  have hL : (2 : ℂ) * (subsetAngularMomentum Γ K : ℂ) =
      ∑ k ∈ K, ∑ j ∈ K.erase k, (Γ k : ℂ) * (Γ j : ℂ) := by
    exact_mod_cast two_mul_subsetAngularMomentum_eq_sum_offDiag Γ K
  exact mul_left_cancel₀ (two_ne_zero' ℂ) (h2.trans hL.symm)

/-- Moment identity $\Lambda I(\mathcal{Q}) = L$ for System (6) (eq. (5)). -/
theorem IsExtendedSolution.lambda_mul_complexInertia_eq {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    {Q : ExtendedConfig N} (hQ : IsExtendedSolution Γ Λ Q) :
    Λ * Q.complexInertia Γ = (totalAngularMomentum Γ : ℂ) := by
  by_cases hN : N = 0
  · subst hN
    simp [ExtendedConfig.complexInertia, totalAngularMomentum, subsetAngularMomentum]
  · have : NeZero N := ⟨hN⟩
    let i₀ : Fin N := ⟨0, NeZero.pos N⟩
    have h := hQ.lambda_mul_sum_z_wDiff_subset Finset.univ i₀
    simp only [Finset.sdiff_self, Finset.sum_empty, Finset.sum_const_zero, add_zero] at h
    have hexp : (∑ k : Fin N, (Γ k : ℂ) * Q.z k * Q.wDiff i₀ k) = Q.complexInertia Γ := by
      simp only [ExtendedConfig.wDiff_apply, mul_sub, Finset.sum_sub_distrib,
        ExtendedConfig.complexInertia]
      have h0 : (∑ x : Fin N, (Γ x : ℂ) * Q.z x * Q.w i₀) = 0 := by
        rw [← Finset.sum_mul, hQ.sum_vorticity_mul_z_eq_zero, zero_mul]
      rw [h0, sub_zero]
    rw [← hexp, h, totalAngularMomentum]

/-- Conjugate moment identity $\overline{\Lambda} I(\mathcal{Q}) = L$ for System (6). -/
theorem IsExtendedSolution.conj_lambda_mul_complexInertia_eq {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    {Q : ExtendedConfig N} (hQ : IsExtendedSolution Γ Λ Q) :
    conj Λ * Q.complexInertia Γ = (totalAngularMomentum Γ : ℂ) := by
  have h := hQ.swapZW.lambda_mul_complexInertia_eq
  have hcomm : Q.swapZW.complexInertia Γ = Q.complexInertia Γ := by
    simp only [ExtendedConfig.complexInertia, ExtendedConfig.swapZW]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rwa [hcomm] at h

/-- O'Neil's vanishing-angular-momentum law for non-real $\Lambda$ in System (6): if $\Lambda \neq
\overline{\Lambda}$ (in particular when $\Lambda = \pm i$), then $L = 0$. -/
theorem IsExtendedSolution.totalAngularMomentum_eq_zero_of_ne_conj {N : ℕ} {Γ : Fin N → ℝ}
    {Λ : ℂ} {Q : ExtendedConfig N} (hQ : IsExtendedSolution Γ Λ Q) (hne : Λ ≠ conj Λ) :
    totalAngularMomentum Γ = 0 := by
  have h1 := hQ.lambda_mul_complexInertia_eq
  have h2 := hQ.conj_lambda_mul_complexInertia_eq
  have hsub : (Λ - conj Λ) * Q.complexInertia Γ = 0 := by linear_combination h1 - h2
  have hI : Q.complexInertia Γ = 0 :=
    (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  rw [hI, mul_zero] at h1
  exact Complex.ofReal_eq_zero.mp h1.symm

/-- Scale invariance of System (6): if $\mathcal{Q}$ solves `IsExtendedSolution Γ Λ Q`, then so
does $R_a(\mathcal{Q}) = (a \mathcal{Z}, a^{-1} \mathcal{W})$ for every
$a \in \mathbb{C} \setminus \{0\}$ (Section 3.1 line 270 & Section 3.2 line 316). -/
theorem IsExtendedSolution.rescale {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ} {Q : ExtendedConfig N}
    (hQ : IsExtendedSolution Γ Λ Q) {a : ℂ} (ha : a ≠ 0) :
    IsExtendedSolution Γ Λ (Q.rescale a) where
  norm_lambda := hQ.norm_lambda
  eq_z n := by
    simp only [ExtendedConfig.rescale]
    calc Λ * (a * Q.z n)
      _ = a * (Λ * Q.z n) := by ring
      _ = a * ∑ j ∈ Finset.univ.erase n, (Γ j : ℂ) * Q.Z j n := by rw [hQ.eq_z n]
      _ = ∑ j ∈ Finset.univ.erase n, (Γ j : ℂ) * (a * Q.Z j n) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  eq_w n := by
    simp only [ExtendedConfig.rescale]
    calc conj Λ * (a⁻¹ * Q.w n)
      _ = a⁻¹ * (conj Λ * Q.w n) := by ring
      _ = a⁻¹ * ∑ j ∈ Finset.univ.erase n, (Γ j : ℂ) * Q.W j n := by rw [hQ.eq_w n]
      _ = ∑ j ∈ Finset.univ.erase n, (Γ j : ℂ) * (a⁻¹ * Q.W j n) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  mul_wDiff j k hjk := by
    simp only [ExtendedConfig.rescale, ExtendedConfig.wDiff]
    have hsub : a⁻¹ * Q.w k - a⁻¹ * Q.w j = a⁻¹ * Q.wDiff j k := by
      simp [ExtendedConfig.wDiff, mul_sub]
    rw [hsub]
    calc a * Q.Z j k * (a⁻¹ * Q.wDiff j k)
      _ = (a * a⁻¹) * (Q.Z j k * Q.wDiff j k) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ ha, one_mul, hQ.mul_wDiff j k hjk]
  mul_zDiff j k hjk := by
    simp only [ExtendedConfig.rescale, ExtendedConfig.zDiff]
    have hsub : a * Q.z k - a * Q.z j = a * Q.zDiff j k := by
      simp [ExtendedConfig.zDiff, mul_sub]
    rw [hsub]
    calc a⁻¹ * Q.W j k * (a * Q.zDiff j k)
      _ = (a⁻¹ * a) * (Q.W j k * Q.zDiff j k) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ ha, one_mul, hQ.mul_zDiff j k hjk]
  skew_Z j k := by simp [ExtendedConfig.rescale, hQ.skew_Z j k]
  skew_W j k := by simp [ExtendedConfig.rescale, hQ.skew_W j k]

/-- Homogeneous scaling of `normZ` under `ExtendedConfig.rescale`:
$\|a \mathcal{Z}\| = |a| \|\mathcal{Z}\|$ for all $a \in \mathbb{C}$. -/
theorem ExtendedConfig.normZ_rescale {N : ℕ} (Q : ExtendedConfig N) (a : ℂ) :
    (Q.rescale a).normZ = ‖a‖ * Q.normZ := by
  unfold normZ rescale
  simp only [norm_mul, supOrZero_mul_of_nonneg _ _ (norm_nonneg a)]
  exact (mul_max_of_nonneg _ _ (norm_nonneg a)).symm

/-- Homogeneous scaling of `normW` under `ExtendedConfig.rescale`:
$\|a^{-1} \mathcal{W}\| = |a|^{-1} \|\mathcal{W}\|$. -/
theorem ExtendedConfig.normW_rescale {N : ℕ} (Q : ExtendedConfig N) (a : ℂ) :
    (Q.rescale a).normW = ‖a‖⁻¹ * Q.normW := by
  have hswap : (Q.rescale a).swapZW = Q.swapZW.rescale a⁻¹ := by
    cases Q; simp [ExtendedConfig.rescale, ExtendedConfig.swapZW]
  rw [normW, hswap, normZ_rescale, norm_inv]
  rfl

/-- Every solution of System (6) with $N \ge 2$ has positive norms $\|\mathcal{Z}\| > 0$ and
$\|\mathcal{W}\| > 0$ (since $Z_{12} w_{12} = 1$ prevents all components from vanishing). -/
theorem IsExtendedSolution.normZ_pos {N : ℕ} (hN : 2 ≤ N) {Γ : Fin N → ℝ} {Λ : ℂ}
    {Q : ExtendedConfig N} (hQ : IsExtendedSolution Γ Λ Q) : 0 < Q.normZ := by
  let j : Fin N := ⟨0, by omega⟩
  let k : Fin N := ⟨1, by omega⟩
  have hjk : j < k := by simp [j, k]
  have hmul := hQ.mul_wDiff j k hjk
  have hne : Q.Z j k ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  exact lt_of_lt_of_le (norm_pos_iff.mpr hne) (Q.norm_Z_le_normZ_of_lt hjk)

theorem IsExtendedSolution.normW_pos {N : ℕ} (hN : 2 ≤ N) {Γ : Fin N → ℝ} {Λ : ℂ}
    {Q : ExtendedConfig N} (hQ : IsExtendedSolution Γ Λ Q) : 0 < Q.normW :=
  hQ.swapZW.normZ_pos hN

/-- Rescaling any $N \ge 2$ solution of System (6) to the max-norm gauge $\|\mathcal{Z}\| =
\|\mathcal{W}\|$ with new norm $\sqrt{\|\mathcal{Z}\| \|\mathcal{W}\|}$ (Section 3.2, line 318). -/
theorem IsExtendedSolution.exists_rescale_maxNorm {N : ℕ} (hN : 2 ≤ N) {Γ : Fin N → ℝ}
    {Λ : ℂ} {Q : ExtendedConfig N} (hQ : IsExtendedSolution Γ Λ Q) :
    ∃ a : ℂ, a ≠ 0 ∧ IsMaxNormComplexCC Γ Λ (Q.rescale a) ∧
      (Q.rescale a).normZ = Real.sqrt (Q.normZ * Q.normW) := by
  have hz : 0 < Q.normZ := hQ.normZ_pos hN
  have hw : 0 < Q.normW := hQ.normW_pos hN
  let r : ℝ := Real.sqrt (Q.normW / Q.normZ)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hw hz)
  have ha : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  refine ⟨(r : ℂ), ha, ⟨hQ.rescale ha, ?_⟩, ?_⟩
  · rw [Q.normZ_rescale, Q.normW_rescale, Complex.norm_of_nonneg hr.le]
    have hsq : r * r = Q.normW / Q.normZ := Real.mul_self_sqrt (div_nonneg hw.le hz.le)
    calc r * Q.normZ
      _ = r * r * Q.normZ * r⁻¹ := by field_simp [hr.ne']
      _ = Q.normW / Q.normZ * Q.normZ * r⁻¹ := by rw [hsq]
      _ = r⁻¹ * Q.normW := by field_simp [hz.ne']
  · rw [Q.normZ_rescale, Complex.norm_of_nonneg hr.le]
    dsimp [r]
    calc Real.sqrt (Q.normW / Q.normZ) * Q.normZ
      _ = Real.sqrt (Q.normW / Q.normZ) * Real.sqrt (Q.normZ ^ 2) := by
        rw [Real.sqrt_sq hz.le]
      _ = Real.sqrt (Q.normW / Q.normZ * Q.normZ ^ 2) :=
        (Real.sqrt_mul (div_nonneg hw.le hz.le) _).symm
      _ = Real.sqrt (Q.normZ * Q.normW) := by
        congr 1; field_simp [hz.ne']

/-- Note after Definition 3.2 (lines 300–301): every real normalized central configuration
($z_n = \overline{w_n}$) is a genuine central configuration (`IsCentralConfig Γ Q.z`) of
Definition 3.1. -/
theorem IsRealNormalizedCC.isCentralConfig {N : ℕ} {hN : 2 ≤ N} {Γ : Fin N → ℝ} {Λ : ℂ}
    {Q : ExtendedConfig N} (hR : IsRealNormalizedCC hN Γ Λ Q) :
    IsCentralConfig Γ Q.z := by
  rcases hR with ⟨⟨hQ, _⟩, hzw⟩
  rw [isCentralConfig_iff]
  refine ⟨hQ.isCollisionFree_z, Λ, 0, hQ.lambda_ne_zero, fun n ↦ ?_⟩
  rw [sub_zero]
  have hw_eq : ∀ j : Fin N, Q.w j = conj (Q.z j) := fun j ↦ by
    have h := congrArg conj (hzw j)
    simpa using h.symm
  have hZ_eq : ∀ j ∈ Finset.univ.erase n, Q.Z j n = 1 / conj (Q.z n - Q.z j) := by
    intro j hj
    have hjn : j ≠ n := Finset.ne_of_mem_erase hj
    have hmul := hQ.mul_wDiff_of_ne hjn
    have hwdiff : Q.wDiff j n = conj (Q.z n - Q.z j) := by
      simp [ExtendedConfig.wDiff, hw_eq]
    rw [hwdiff] at hmul
    exact eq_one_div_of_mul_eq_one_left hmul
  symm
  rw [hQ.eq_z n, vortexVelocity_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hZ_eq j hj, mul_one_div]

end Papers.arxiv_2411_09715
