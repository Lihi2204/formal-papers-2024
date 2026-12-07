module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiji Yang, Wanyi Chen, Huan Zhang, Yitian
   Xu, Lei Shi, Jianhua Zhao, "A Safe Screening Rule with Bi-level Optimization of $\nu$ Support
   Vector Machine", arXiv:2403.01769 (v1), https://arxiv.org/abs/2403.01769v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import PaperLib.Optimization.Convex.SupportVectorRegression
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Homogeneous $\nu$-Support Vector Machine: Primal/Dual Models, KKT, Sparsity, and $\nu$-Property

This module formalizes Section 2 (`Preliminaries`) and Lemma 2 (the
$\nu$-property of Schölkopf et al. 2000) of Zhiji Yang et al., *A Safe Screening Rule with
Bi-level Optimization of $\nu$ Support Vector Machine* (`arXiv:2403.01769v1`):

1. **Signed feature vectors and Gram matrix**: `signedFeature`, `nuSVMGramMatrix`, positive
   semidefiniteness, and quadratic-form inner product identity
   $\alpha^\top Q \beta = \langle \sum_i \alpha_i Z_i, \sum_j \beta_j Z_j \rangle$.
2. **Primal and dual $\nu$-SVM problems** (Eqs. `(1)`, `(2)`, `(4)`, `(6)`):
   `IsNuSVMPrimalFeasible`, `nuSVMPrimalObj`, `IsNuSVMPrimalOpt`, `IsNuSVMDualFeasible`,
   `nuSVMDualFeasibleSet`, `nuSVMDualObj`, `IsNuSVMDualOpt`, convexity/closedness/compactness
   of the dual feasible set, and equivalence of primal and dual decision functions (`(3)`, `(6)`).
3. **KKT conditions and primal-dual optimality** (Eq. `(5)`): `IsNuSVMKKT` and
   `isNuSVMPrimalOpt_and_dualOpt_of_kkt` proving global primal and dual optimality directly
   from the KKT system via weak and strong Lagrangian duality.
4. **Dual solution sparsity** (Eqs. `(7)`–`(10)`): index partition `activeMarginSet`
   ($\mathcal{E}$), `properlySeparatedSet` ($\mathcal{R}$), `marginErrorSet` ($\mathcal{L}$),
   and exact values $\alpha_i^* = 0$ on $\mathcal{R}$ and $\alpha_i^* = 1/l$ on $\mathcal{L}$.
5. **The $\nu$-property** (Lemma 2, Eq. `(19)`):
   $|\mathcal{M}| / l \le \nu \le |\mathcal{S}| / l$, proved unconditionally from KKT conditions
   (including the boundary case $\rho^* = 0$).
-/

public section

open Matrix
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2403_01769

section SignedFeatures

open PaperLib

variable {X H ι : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Signed feature vector $Z_i = y_i \cdot \Phi(x_i) \in H$ for sample $i$. -/
noncomputable def signedFeature (Φ : X → H) (x : ι → X) (y : ι → ℝ) (i : ι) : H :=
  y i • Φ (x i)

lemma signedFeature_def (Φ : X → H) (x : ι → X) (y : ι → ℝ) (i : ι) :
    signedFeature Φ x y i = y i • Φ (x i) := by rfl

/-- Primal weight vector $w(\alpha) = \sum_{i \in \iota} \alpha_i y_i \Phi(x_i) = Z^\top \alpha$
recovered from dual variables $\alpha$. -/
@[expose] noncomputable def nuSVMPrimalWeight [Fintype ι] (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (α : ι → ℝ) : H :=
  ∑ i : ι, α i • signedFeature Φ x y i

lemma nuSVMPrimalWeight_def [Fintype ι] (Φ : X → H) (x : ι → X) (y : ι → ℝ) (α : ι → ℝ) :
    nuSVMPrimalWeight Φ x y α = ∑ i : ι, α i • signedFeature Φ x y i := by rfl

lemma nuSVMPrimalWeight_eq_svrDualWeight {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] [Fintype ι] (Φ : X → H') (x : ι → X) (y : ι → ℝ) (α : ι → ℝ) :
    nuSVMPrimalWeight Φ x y α = Optimization.svrDualWeight Φ x (fun i ↦ α i * y i) := by
  simp only [nuSVMPrimalWeight_def, signedFeature_def, Optimization.svrDualWeight_def, mul_smul]

@[simp] lemma nuSVMPrimalWeight_zero [Fintype ι] (Φ : X → H) (x : ι → X) (y : ι → ℝ) :
    nuSVMPrimalWeight Φ x y 0 = 0 := by
  simp [nuSVMPrimalWeight_def]

lemma nuSVMPrimalWeight_add [Fintype ι] (Φ : X → H) (x : ι → X) (y : ι → ℝ) (α β : ι → ℝ) :
    nuSVMPrimalWeight Φ x y (α + β) =
      nuSVMPrimalWeight Φ x y α + nuSVMPrimalWeight Φ x y β := by
  simp only [nuSVMPrimalWeight_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]

lemma nuSVMPrimalWeight_sub [Fintype ι] (Φ : X → H) (x : ι → X) (y : ι → ℝ) (α β : ι → ℝ) :
    nuSVMPrimalWeight Φ x y (α - β) =
      nuSVMPrimalWeight Φ x y α - nuSVMPrimalWeight Φ x y β := by
  simp only [nuSVMPrimalWeight_def, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

lemma nuSVMPrimalWeight_smul [Fintype ι] (Φ : X → H) (x : ι → X) (y : ι → ℝ) (c : ℝ)
    (α : ι → ℝ) :
    nuSVMPrimalWeight Φ x y (c • α) = c • nuSVMPrimalWeight Φ x y α := by
  simp only [nuSVMPrimalWeight_def, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- Kernel Gram matrix $Q_{ij} = y_i \langle \Phi(x_i), \Phi(x_j) \rangle y_j =
\langle Z_i, Z_j \rangle$ for $\nu$-SVM. -/
noncomputable def nuSVMGramMatrix (Φ : X → H) (x : ι → X) (y : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ⟪signedFeature Φ x y i, signedFeature Φ x y j⟫_ℝ

lemma nuSVMGramMatrix_def (Φ : X → H) (x : ι → X) (y : ι → ℝ) :
    nuSVMGramMatrix Φ x y =
      Matrix.of fun i j ↦ ⟪signedFeature Φ x y i, signedFeature Φ x y j⟫_ℝ := by rfl

@[simp] lemma nuSVMGramMatrix_apply (Φ : X → H) (x : ι → X) (y : ι → ℝ) (i j : ι) :
    nuSVMGramMatrix Φ x y i j = y i * ⟪Φ (x i), Φ (x j)⟫_ℝ * y j := by
  simp only [nuSVMGramMatrix_def, Matrix.of_apply, signedFeature_def, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  ring

theorem nuSVMGramMatrix_posSemidef (Φ : X → H) (x : ι → X) (y : ι → ℝ) :
    (nuSVMGramMatrix Φ x y).PosSemidef := by
  have h := Optimization.posSemidef_svrGramMatrix_of_inner_eq (Φ := signedFeature Φ x y)
    (fun _ _ ↦ rfl) id
  rw [Optimization.svrGramMatrix_def] at h
  rw [nuSVMGramMatrix_def]
  exact h

theorem nuSVMGramMatrix_isSymm (Φ : X → H) (x : ι → X) (y : ι → ℝ) :
    (nuSVMGramMatrix Φ x y).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, nuSVMGramMatrix_def, Matrix.of_apply, real_inner_comm]

/-- Inner product identity $\alpha^\top (Q \beta) = \langle w(\alpha), w(\beta) \rangle_H$. -/
theorem dotProduct_nuSVMGramMatrix_mulVec [Fintype ι] (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (α β : ι → ℝ) :
    α ⬝ᵥ ((nuSVMGramMatrix Φ x y) *ᵥ β) =
      ⟪nuSVMPrimalWeight Φ x y α, nuSVMPrimalWeight Φ x y β⟫_ℝ := by
  simp only [dotProduct, mulVec, nuSVMGramMatrix_def, Matrix.of_apply,
    nuSVMPrimalWeight_def, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Entrywise gradient identity $(Q \alpha)_i = \langle Z_i, w(\alpha) \rangle_H =
y_i \langle w(\alpha), \Phi(x_i) \rangle_H$. -/
theorem nuSVMGramMatrix_mulVec_apply [Fintype ι] (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (α : ι → ℝ) (i : ι) :
    ((nuSVMGramMatrix Φ x y) *ᵥ α) i =
      y i * ⟪nuSVMPrimalWeight Φ x y α, Φ (x i)⟫_ℝ := by
  simp only [mulVec, dotProduct, nuSVMGramMatrix_apply, nuSVMPrimalWeight_def,
    signedFeature_def, sum_inner, inner_smul_left, RCLike.conj_to_real,
    Finset.mul_sum, real_inner_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end SignedFeatures

section PrimalAndDual

variable {X H ι : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Primal feasibility of $(w, \xi, \rho)$ for the homogeneous $\nu$-SVM problem `(2)`:
$y_i \langle w, \Phi(x_i) \rangle \ge \rho - \xi_i$, $\rho \ge 0$, and $\xi_i \ge 0$. -/
@[expose] def IsNuSVMPrimalFeasible (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (w : H) (ξ : ι → ℝ) (ρ : ℝ) : Prop :=
  (∀ i : ι, ρ - ξ i ≤ y i * ⟪w, Φ (x i)⟫_ℝ) ∧ 0 ≤ ρ ∧ ∀ i : ι, 0 ≤ ξ i

lemma isNuSVMPrimalFeasible_def (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (w : H) (ξ : ι → ℝ) (ρ : ℝ) :
    IsNuSVMPrimalFeasible Φ x y w ξ ρ =
      ((∀ i : ι, ρ - ξ i ≤ y i * ⟪w, Φ (x i)⟫_ℝ) ∧ 0 ≤ ρ ∧ ∀ i : ι, 0 ≤ ξ i) := by rfl

lemma isNuSVMPrimalFeasible_iff {Φ : X → H} {x : ι → X} {y : ι → ℝ}
    {w : H} {ξ : ι → ℝ} {ρ : ℝ} :
    IsNuSVMPrimalFeasible Φ x y w ξ ρ ↔
      (∀ i : ι, ρ - ξ i ≤ y i * ⟪w, Φ (x i)⟫_ℝ) ∧ 0 ≤ ρ ∧ ∀ i : ι, 0 ≤ ξ i := by rfl

/-- The zero triple $(0, 0, 0)$ is always primal feasible for the homogeneous $\nu$-SVM. -/
theorem isNuSVMPrimalFeasible_zero (Φ : X → H) (x : ι → X) (y : ι → ℝ) :
    IsNuSVMPrimalFeasible Φ x y 0 0 0 := by
  refine ⟨fun i ↦ ?_, le_rfl, fun _ ↦ le_rfl⟩
  simp

/-- Primal objective of homogeneous $\nu$-SVM `(2)`:
$\frac{1}{2} \|w\|^2 - \nu \rho + \frac{1}{l} \sum_{i=1}^l \xi_i$. -/
noncomputable def nuSVMPrimalObj [Fintype ι] (ν : ℝ) (w : H) (ξ : ι → ℝ) (ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖w‖ ^ 2 - ν * ρ + (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, ξ i

omit [InnerProductSpace ℝ H] in
lemma nuSVMPrimalObj_def [Fintype ι] (ν : ℝ) (w : H) (ξ : ι → ℝ) (ρ : ℝ) :
    nuSVMPrimalObj ν w ξ ρ =
      (1 / 2 : ℝ) * ‖w‖ ^ 2 - ν * ρ + (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, ξ i := by rfl

omit [InnerProductSpace ℝ H] in
@[simp] lemma nuSVMPrimalObj_zero [Fintype ι] (ν : ℝ) :
    nuSVMPrimalObj ν (0 : H) (0 : ι → ℝ) 0 = 0 := by
  simp [nuSVMPrimalObj_def]

/-- Global primal optimality for the homogeneous $\nu$-SVM problem `(2)`. -/
def IsNuSVMPrimalOpt [Fintype ι] (Φ : X → H) (x : ι → X) (y : ι → ℝ) (ν : ℝ)
    (wStar : H) (ξStar : ι → ℝ) (ρStar : ℝ) : Prop :=
  IsNuSVMPrimalFeasible Φ x y wStar ξStar ρStar ∧
    ∀ w ξ ρ, IsNuSVMPrimalFeasible Φ x y w ξ ρ →
      nuSVMPrimalObj ν wStar ξStar ρStar ≤ nuSVMPrimalObj ν w ξ ρ

/-- Primal decision score $\langle w, \Phi(x_0) \rangle$ for a test sample $x_0$ (cf. `(3)`). -/
noncomputable def nuSVMDecisionScore (Φ : X → H) (w : H) (x₀ : X) : ℝ :=
  ⟪w, Φ x₀⟫_ℝ

/-- Dual decision score $\sum_{i=1}^l \alpha_i y_i \langle \Phi(x_0), \Phi(x_i) \rangle$
(cf. `(6)`). -/
noncomputable def nuSVMDualDecisionScore [Fintype ι] (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (α : ι → ℝ) (x₀ : X) : ℝ :=
  ∑ i : ι, α i * y i * ⟪Φ x₀, Φ (x i)⟫_ℝ

/-- Equivalence of primal and dual decision functions `(3)` and `(6)` when $w = Z^\top \alpha$. -/
theorem nuSVMDecisionScore_primalWeight_eq_dual [Fintype ι] (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (α : ι → ℝ) (x₀ : X) :
    nuSVMDecisionScore Φ (nuSVMPrimalWeight Φ x y α) x₀ =
      nuSVMDualDecisionScore Φ x y α x₀ := by
  simp only [nuSVMDecisionScore, nuSVMPrimalWeight_def, signedFeature_def,
    nuSVMDualDecisionScore, sum_inner, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Dual feasibility predicate $\alpha \in \mathcal{A}_\nu$ for $\nu$-SVM `(4)`:
$\sum_{i=1}^l \alpha_i \ge \nu$ and $0 \le \alpha_i \le 1/l$ for all $i$. -/
@[expose] def IsNuSVMDualFeasible [Fintype ι] (ν : ℝ) (α : ι → ℝ) : Prop :=
  ν ≤ ∑ i : ι, α i ∧ ∀ i : ι, 0 ≤ α i ∧ α i ≤ 1 / (Fintype.card ι : ℝ)

lemma isNuSVMDualFeasible_def [Fintype ι] (ν : ℝ) (α : ι → ℝ) :
    IsNuSVMDualFeasible ν α =
      (ν ≤ ∑ i : ι, α i ∧ ∀ i : ι, 0 ≤ α i ∧ α i ≤ 1 / (Fintype.card ι : ℝ)) := by rfl

lemma isNuSVMDualFeasible_iff [Fintype ι] {ν : ℝ} {α : ι → ℝ} :
    IsNuSVMDualFeasible ν α ↔
      ν ≤ ∑ i : ι, α i ∧ ∀ i : ι, 0 ≤ α i ∧ α i ≤ 1 / (Fintype.card ι : ℝ) := by rfl

/-- Dual feasible region $\mathcal{A}_\nu = \{\alpha \mid \mathbf{e}^\top \alpha \ge \nu,
0 \le \alpha \le 1/l\}$. -/
@[expose] def nuSVMDualFeasibleSet (ι : Type*) [Fintype ι] (ν : ℝ) : Set (ι → ℝ) :=
  {α | IsNuSVMDualFeasible ν α}

lemma nuSVMDualFeasibleSet_def (ι : Type*) [Fintype ι] (ν : ℝ) :
    nuSVMDualFeasibleSet ι ν = {α | IsNuSVMDualFeasible ν α} := by rfl

@[simp] lemma mem_nuSVMDualFeasibleSet_iff [Fintype ι] {ν : ℝ} {α : ι → ℝ} :
    α ∈ nuSVMDualFeasibleSet ι ν ↔ IsNuSVMDualFeasible ν α := by rfl

/-- Monotonicity of $\mathcal{A}_\nu$: when $\nu_0 \le \nu_1$, $\mathcal{A}_{\nu_1} \subseteq
\mathcal{A}_{\nu_0}$. -/
theorem nuSVMDualFeasibleSet_anti [Fintype ι] {ν₀ ν₁ : ℝ} (hν : ν₀ ≤ ν₁) :
    nuSVMDualFeasibleSet ι ν₁ ⊆ nuSVMDualFeasibleSet ι ν₀ :=
  fun _ hα ↦ ⟨hν.trans hα.1, hα.2⟩

/-- Convexity of the dual feasible set $\mathcal{A}_\nu$. -/
theorem convex_nuSVMDualFeasibleSet (ι : Type*) [Fintype ι] (ν : ℝ) :
    Convex ℝ (nuSVMDualFeasibleSet ι ν) := by
  intro α hα β hβ a b ha hb hab
  refine ⟨?_, fun i ↦ ⟨?_, ?_⟩⟩
  · calc ν = (a + b) * ν := by rw [hab, one_mul]
      _ = a * ν + b * ν := add_mul a b ν
      _ ≤ a * ∑ i : ι, α i + b * ∑ i : ι, β i :=
          add_le_add (mul_le_mul_of_nonneg_left hα.1 ha) (mul_le_mul_of_nonneg_left hβ.1 hb)
      _ = ∑ i : ι, (a • α + b • β) i := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            Finset.mul_sum]
  · exact add_nonneg (mul_nonneg ha (hα.2 i).1) (mul_nonneg hb (hβ.2 i).1)
  · calc (a • α + b • β) i = a * α i + b * β i := rfl
      _ ≤ a * (1 / (Fintype.card ι : ℝ)) + b * (1 / (Fintype.card ι : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hα.2 i).2 ha)
            (mul_le_mul_of_nonneg_left (hβ.2 i).2 hb)
      _ = 1 / (Fintype.card ι : ℝ) := by rw [← add_mul, hab, one_mul]

/-- Closedness of the dual feasible set $\mathcal{A}_\nu$. -/
theorem isClosed_nuSVMDualFeasibleSet (ι : Type*) [Fintype ι] (ν : ℝ) :
    IsClosed (nuSVMDualFeasibleSet ι ν) := by
  have heq : nuSVMDualFeasibleSet ι ν =
      {α : ι → ℝ | ν ≤ ∑ i : ι, α i} ∩
        (⋂ i : ι, {α : ι → ℝ | 0 ≤ α i} ∩ {α : ι → ℝ | α i ≤ 1 / (Fintype.card ι : ℝ)}) := by
    ext α; simp [nuSVMDualFeasibleSet_def, IsNuSVMDualFeasible]
  rw [heq]
  refine IsClosed.inter (isClosed_le continuous_const (by fun_prop))
    (isClosed_iInter fun i ↦ IsClosed.inter
      (isClosed_le continuous_const (continuous_apply i))
      (isClosed_le (continuous_apply i) continuous_const))

/-- Compactness of the dual feasible set $\mathcal{A}_\nu$. -/
theorem isCompact_nuSVMDualFeasibleSet (ι : Type*) [Fintype ι] (ν : ℝ) :
    IsCompact (nuSVMDualFeasibleSet ι ν) := by
  have hsub : nuSVMDualFeasibleSet ι ν ⊆
      Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) (1 / (Fintype.card ι : ℝ)) :=
    fun α hα i _ ↦ ⟨(hα.2 i).1, (hα.2 i).2⟩
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_nuSVMDualFeasibleSet ι ν) hsub

/-- Dual quadratic objective $F(\alpha) = \frac{1}{2} \alpha^\top Q \alpha$ `(4)`. -/
noncomputable def nuSVMDualObj [Fintype ι] (Φ : X → H) (x : ι → X) (y : ι → ℝ) (α : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (α ⬝ᵥ ((nuSVMGramMatrix Φ x y) *ᵥ α))

lemma nuSVMDualObj_def [Fintype ι] (Φ : X → H) (x : ι → X) (y : ι → ℝ) (α : ι → ℝ) :
    nuSVMDualObj Φ x y α = (1 / 2 : ℝ) * (α ⬝ᵥ ((nuSVMGramMatrix Φ x y) *ᵥ α)) := by rfl

lemma nuSVMDualObj_eq_qpObj [Fintype ι] (Φ : X → H) (x : ι → X) (y : ι → ℝ) (α : ι → ℝ) :
    nuSVMDualObj Φ x y α = Optimization.qpObj (nuSVMGramMatrix Φ x y) 0 α := by
  simp [nuSVMDualObj_def, Optimization.qpObj_def]

/-- Norm-squared representation $F(\alpha) = \frac{1}{2} \|w(\alpha)\|^2$. -/
theorem nuSVMDualObj_eq_half_norm_sq [Fintype ι] (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (α : ι → ℝ) :
    nuSVMDualObj Φ x y α = (1 / 2 : ℝ) * ‖nuSVMPrimalWeight Φ x y α‖ ^ 2 := by
  rw [nuSVMDualObj_def, dotProduct_nuSVMGramMatrix_mulVec, real_inner_self_eq_norm_sq]

/-- Global dual optimality $\alpha^* \in \arg\min_{\alpha \in \mathcal{A}_\nu} F(\alpha)$
`(4)`. -/
@[expose] def IsNuSVMDualOpt [Fintype ι] (Φ : X → H) (x : ι → X) (y : ι → ℝ) (ν : ℝ)
    (αStar : ι → ℝ) : Prop :=
  IsNuSVMDualFeasible ν αStar ∧
    ∀ α, IsNuSVMDualFeasible ν α → nuSVMDualObj Φ x y αStar ≤ nuSVMDualObj Φ x y α

end PrimalAndDual

section KKTAndSparsity

variable {X H ι : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

/-- Karush–Kuhn–Tucker (KKT) optimality conditions `(5)` for $\nu$-SVM:
- Stationarity: $w^* = \sum_i \alpha_i^* y_i \Phi(x_i)$, $\sum_i \alpha_i^* - \nu - \gamma^* = 0$,
  $\frac{1}{l} - \alpha_i^* - \beta_i^* = 0$;
- Primal & dual feasibility: $y_i \langle w^*, \Phi(x_i)\rangle \ge \rho^* - \xi_i^*$,
  $\rho^* \ge 0$, $\xi_i^* \ge 0$, $\alpha_i^* \ge 0$, $\beta_i^* \ge 0$, $\gamma^* \ge 0$;
- Complementary slackness: $\gamma^* \rho^* = 0$,
  $\alpha_i^*(y_i \langle w^*, \Phi(x_i)\rangle - \rho^* + \xi_i^*) = 0$,
  $\beta_i^* \xi_i^* = 0$. -/
structure IsNuSVMKKT (Φ : X → H) (x : ι → X) (y : ι → ℝ) (ν : ℝ)
    (wStar : H) (ξStar : ι → ℝ) (ρStar : ℝ)
    (αStar βStar : ι → ℝ) (γStar : ℝ) : Prop where
  stationarity_w : wStar = nuSVMPrimalWeight Φ x y αStar
  stationarity_ρ : ∑ i : ι, αStar i - ν - γStar = 0
  stationarity_ξ : ∀ i : ι, 1 / (Fintype.card ι : ℝ) - αStar i - βStar i = 0
  primal_feas : IsNuSVMPrimalFeasible Φ x y wStar ξStar ρStar
  alpha_nonneg : ∀ i : ι, 0 ≤ αStar i
  beta_nonneg : ∀ i : ι, 0 ≤ βStar i
  gamma_nonneg : 0 ≤ γStar
  comp_ρ : γStar * ρStar = 0
  comp_margin : ∀ i : ι, αStar i * (y i * ⟪wStar, Φ (x i)⟫_ℝ - ρStar + ξStar i) = 0
  comp_ξ : ∀ i : ι, βStar i * ξStar i = 0

/-- Dual feasibility follows immediately from the KKT system `(5)`. -/
theorem IsNuSVMKKT.dual_feas {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν : ℝ}
    {wStar : H} {ξStar : ι → ℝ} {ρStar : ℝ} {αStar βStar : ι → ℝ} {γStar : ℝ}
    (h : IsNuSVMKKT Φ x y ν wStar ξStar ρStar αStar βStar γStar) :
    IsNuSVMDualFeasible ν αStar := by
  refine ⟨by linarith [h.stationarity_ρ, h.gamma_nonneg], fun i ↦ ⟨h.alpha_nonneg i, ?_⟩⟩
  linarith [h.stationarity_ξ i, h.beta_nonneg i]

/-- Strong Lagrangian duality identity: at any KKT point,
`nuSVMPrimalObj ν w* ξ* ρ* = -nuSVMDualObj Φ x y α*`. -/
theorem IsNuSVMKKT.primalObj_eq_neg_dualObj {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν : ℝ}
    {wStar : H} {ξStar : ι → ℝ} {ρStar : ℝ} {αStar βStar : ι → ℝ} {γStar : ℝ}
    (h : IsNuSVMKKT Φ x y ν wStar ξStar ρStar αStar βStar γStar) :
    nuSVMPrimalObj ν wStar ξStar ρStar = -nuSVMDualObj Φ x y αStar := by
  have hw : ⟪wStar, wStar⟫_ℝ = ∑ i : ι, αStar i * (y i * ⟪wStar, Φ (x i)⟫_ℝ) := by
    calc ⟪wStar, wStar⟫_ℝ
        = ⟪wStar, nuSVMPrimalWeight Φ x y αStar⟫_ℝ :=
            congrArg (inner ℝ wStar) h.stationarity_w
      _ = ∑ i : ι, αStar i * (y i * ⟪wStar, Φ (x i)⟫_ℝ) := by
            simp only [nuSVMPrimalWeight_def, signedFeature_def, inner_sum, inner_smul_right]
  have hmargin_sum :
      ∑ i : ι, αStar i * (y i * ⟪wStar, Φ (x i)⟫_ℝ) =
        ρStar * ∑ i : ι, αStar i - ∑ i : ι, αStar i * ξStar i := by
    have h0 : ∑ i : ι, αStar i * (y i * ⟪wStar, Φ (x i)⟫_ℝ - ρStar + ξStar i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ h.comp_margin i
    have hexp :
        ∑ i : ι, αStar i * (y i * ⟪wStar, Φ (x i)⟫_ℝ - ρStar + ξStar i) =
          (∑ i : ι, αStar i * (y i * ⟪wStar, Φ (x i)⟫_ℝ)) -
            ρStar * ∑ i : ι, αStar i + ∑ i : ι, αStar i * ξStar i := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      exact congrArg (· + _) (congrArg (_ - ·)
        (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _))
    linarith
  have hxi_sum :
      (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, ξStar i = ∑ i : ι, αStar i * ξStar i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 :
        (1 / (Fintype.card ι : ℝ)) * ξStar i - αStar i * ξStar i - βStar i * ξStar i = 0 := by
      calc (1 / (Fintype.card ι : ℝ)) * ξStar i - αStar i * ξStar i - βStar i * ξStar i
          = (1 / (Fintype.card ι : ℝ) - αStar i - βStar i) * ξStar i := by ring
        _ = 0 := by rw [h.stationarity_ξ i, zero_mul]
    linarith [h.comp_ξ i]
  have hrho_term : ρStar * ∑ i : ι, αStar i = ν * ρStar := by
    have h1 : ρStar * (∑ i : ι, αStar i - ν - γStar) = 0 := by rw [h.stationarity_ρ, mul_zero]
    linarith [h.comp_ρ]
  have hnorm : ‖wStar‖ ^ 2 = ∑ i : ι, αStar i * (y i * ⟪wStar, Φ (x i)⟫_ℝ) := by
    rw [← real_inner_self_eq_norm_sq, hw]
  rw [nuSVMPrimalObj_def, nuSVMDualObj_eq_half_norm_sq, ← h.stationarity_w,
    hnorm, hmargin_sum, hrho_term, hxi_sum]
  ring

/-- Weak Lagrangian duality inequality: for any primal feasible `(w, ξ, ρ)` and dual feasible `α`,
`-nuSVMDualObj Φ x y α ≤ nuSVMPrimalObj ν w ξ ρ`. -/
theorem neg_nuSVMDualObj_le_nuSVMPrimalObj {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν : ℝ}
    {w : H} {ξ : ι → ℝ} {ρ : ℝ} {α : ι → ℝ}
    (hp : IsNuSVMPrimalFeasible Φ x y w ξ ρ) (hd : IsNuSVMDualFeasible ν α) :
    -nuSVMDualObj Φ x y α ≤ nuSVMPrimalObj ν w ξ ρ := by
  set wA := nuSVMPrimalWeight Φ x y α
  have hsq : 0 ≤ ‖w - wA‖ ^ 2 := sq_nonneg _
  have hinner_expand : ‖w - wA‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, wA⟫_ℝ + ‖wA‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm wA w]
    ring
  have hwA_inner : ⟪w, wA⟫_ℝ = ∑ i : ι, α i * (y i * ⟪w, Φ (x i)⟫_ℝ) := by
    simp only [wA, nuSVMPrimalWeight_def, signedFeature_def, inner_sum, inner_smul_right]
  have hmargin :
      ρ * ∑ i : ι, α i - ∑ i : ι, α i * ξ i ≤ ∑ i : ι, α i * (y i * ⟪w, Φ (x i)⟫_ℝ) := by
    calc ρ * ∑ i : ι, α i - ∑ i : ι, α i * ξ i
        = ∑ i : ι, α i * (ρ - ξ i) := by
            simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
            exact congrArg (· - _) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
      _ ≤ ∑ i : ι, α i * (y i * ⟪w, Φ (x i)⟫_ℝ) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hp.1 i) (hd.2 i).1
  have hrho : ν * ρ ≤ ρ * ∑ i : ι, α i := by
    rw [mul_comm ν ρ]
    exact mul_le_mul_of_nonneg_left hd.1 hp.2.1
  have hxi : ∑ i : ι, α i * ξ i ≤ (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, ξ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hd.2 i).2 (hp.2.2 i)
  have hquad : -(1 / 2 : ℝ) * ‖wA‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 - ⟪w, wA⟫_ℝ := by
    linarith [hsq, hinner_expand]
  rw [nuSVMDualObj_eq_half_norm_sq, nuSVMPrimalObj_def]
  change -((1 / 2 : ℝ) * ‖wA‖ ^ 2) ≤ _
  linarith

/-- Global primal and dual optimality of any KKT point `(w^*, ξ^*, ρ^*, α^*)` `(5)`. -/
theorem isNuSVMPrimalOpt_and_dualOpt_of_kkt {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν : ℝ}
    {wStar : H} {ξStar : ι → ℝ} {ρStar : ℝ} {αStar βStar : ι → ℝ} {γStar : ℝ}
    (h : IsNuSVMKKT Φ x y ν wStar ξStar ρStar αStar βStar γStar) :
    IsNuSVMPrimalOpt Φ x y ν wStar ξStar ρStar ∧ IsNuSVMDualOpt Φ x y ν αStar := by
  have hd := h.dual_feas
  have hgap := h.primalObj_eq_neg_dualObj
  refine ⟨⟨h.primal_feas, fun w ξ ρ hp ↦ ?_⟩, ⟨hd, fun α hα ↦ ?_⟩⟩
  · rw [hgap]
    exact neg_nuSVMDualObj_le_nuSVMPrimalObj hp hd
  · have hweak := neg_nuSVMDualObj_le_nuSVMPrimalObj h.primal_feas hα
    linarith

/-- Active support-hyperplane sample set $\mathcal{E} = \{i \mid y_i \langle w^*, \Phi(x_i)
\rangle = \rho^*\}$ `(7)`. -/
noncomputable def activeMarginSet (Φ : X → H) (x : ι → X) (y : ι → ℝ) (wStar : H)
    (ρStar : ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦ y i * ⟪wStar, Φ (x i)⟫_ℝ = ρStar

/-- Properly separated sample set $\mathcal{R} = \{i \mid y_i \langle w^*, \Phi(x_i)
\rangle > \rho^*\}$ `(7)`. -/
noncomputable def properlySeparatedSet (Φ : X → H) (x : ι → X) (y : ι → ℝ) (wStar : H)
    (ρStar : ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦ ρStar < y i * ⟪wStar, Φ (x i)⟫_ℝ

/-- Margin error sample set $\mathcal{L} = \{i \mid y_i \langle w^*, \Phi(x_i)
\rangle < \rho^*\}$ `(7)`. -/
noncomputable def marginErrorSet (Φ : X → H) (x : ι → X) (y : ι → ℝ) (wStar : H)
    (ρStar : ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦ y i * ⟪wStar, Φ (x i)⟫_ℝ < ρStar

@[simp] lemma mem_activeMarginSet_iff {Φ : X → H} {x : ι → X} {y : ι → ℝ}
    {wStar : H} {ρStar : ℝ} {i : ι} :
    i ∈ activeMarginSet Φ x y wStar ρStar ↔ y i * ⟪wStar, Φ (x i)⟫_ℝ = ρStar := by
  simp [activeMarginSet]

@[simp] lemma mem_properlySeparatedSet_iff {Φ : X → H} {x : ι → X} {y : ι → ℝ}
    {wStar : H} {ρStar : ℝ} {i : ι} :
    i ∈ properlySeparatedSet Φ x y wStar ρStar ↔ ρStar < y i * ⟪wStar, Φ (x i)⟫_ℝ := by
  simp [properlySeparatedSet]

@[simp] lemma mem_marginErrorSet_iff {Φ : X → H} {x : ι → X} {y : ι → ℝ}
    {wStar : H} {ρStar : ℝ} {i : ι} :
    i ∈ marginErrorSet Φ x y wStar ρStar ↔ y i * ⟪wStar, Φ (x i)⟫_ℝ < ρStar := by
  simp [marginErrorSet]

/-- Dual sparsity `(8)`: if $i \in \mathcal{E}$, then $0 \le \alpha_i^* \le 1/l$. -/
theorem alpha_bounds_of_mem_activeMarginSet {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν : ℝ}
    {wStar : H} {ξStar : ι → ℝ} {ρStar : ℝ} {αStar βStar : ι → ℝ} {γStar : ℝ}
    (h : IsNuSVMKKT Φ x y ν wStar ξStar ρStar αStar βStar γStar)
    {i : ι} (_hi : i ∈ activeMarginSet Φ x y wStar ρStar) :
    0 ≤ αStar i ∧ αStar i ≤ 1 / (Fintype.card ι : ℝ) :=
  h.dual_feas.2 i

/-- Dual sparsity `(9)`: if $i \in \mathcal{R}$ (i.e. $y_i \langle w^*, \Phi(x_i) \rangle >
\rho^*$), then $\alpha_i^* = 0$. -/
theorem alpha_eq_zero_of_mem_properlySeparatedSet {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν : ℝ}
    {wStar : H} {ξStar : ι → ℝ} {ρStar : ℝ} {αStar βStar : ι → ℝ} {γStar : ℝ}
    (h : IsNuSVMKKT Φ x y ν wStar ξStar ρStar αStar βStar γStar)
    {i : ι} (hi : i ∈ properlySeparatedSet Φ x y wStar ρStar) :
    αStar i = 0 := by
  rw [mem_properlySeparatedSet_iff] at hi
  have hpos : 0 < y i * ⟪wStar, Φ (x i)⟫_ℝ - ρStar + ξStar i := by
    linarith [h.primal_feas.2.2 i]
  exact (mul_eq_zero.mp (h.comp_margin i)).resolve_right hpos.ne'

/-- Dual sparsity `(10)`: if $i \in \mathcal{L}$ (i.e. $y_i \langle w^*, \Phi(x_i) \rangle <
\rho^*$), then $\alpha_i^* = 1/l$. -/
theorem alpha_eq_inv_card_of_mem_marginErrorSet {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν : ℝ}
    {wStar : H} {ξStar : ι → ℝ} {ρStar : ℝ} {αStar βStar : ι → ℝ} {γStar : ℝ}
    (h : IsNuSVMKKT Φ x y ν wStar ξStar ρStar αStar βStar γStar)
    {i : ι} (hi : i ∈ marginErrorSet Φ x y wStar ρStar) :
    αStar i = 1 / (Fintype.card ι : ℝ) := by
  rw [mem_marginErrorSet_iff] at hi
  have hxi_pos : 0 < ξStar i := by linarith [h.primal_feas.1 i]
  have hbeta : βStar i = 0 := (mul_eq_zero.mp (h.comp_ξ i)).resolve_right hxi_pos.ne'
  linarith [h.stationarity_ξ i]

/-- Support vector index set $\mathcal{S} = \{i \mid \alpha_i^* \ne 0\}$ (Lemma 2). -/
noncomputable def supportVectorIndexSet (αStar : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦ αStar i ≠ 0

@[simp] lemma mem_supportVectorIndexSet_iff {αStar : ι → ℝ} {i : ι} :
    i ∈ supportVectorIndexSet αStar ↔ αStar i ≠ 0 := by
  simp [supportVectorIndexSet]

/-- Lemma 2 ($\nu$-property, Schölkopf et al. 2000, Eq. `(19)`):
for any KKT optimal solution of $\nu$-SVM with $\nu \ge 0$,
$$\frac{|\mathcal{M}|}{l} \le \nu \le \frac{|\mathcal{S}|}{l},$$
where $\mathcal{S} = \{i \mid \alpha_i^* \ne 0\}$ and $\mathcal{M} = \{i \mid y_i \langle w^*,
\Phi(x_i)\rangle < \rho^*\}$. -/
theorem nu_property {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν : ℝ}
    (hν : 0 ≤ ν)
    {wStar : H} {ξStar : ι → ℝ} {ρStar : ℝ} {αStar βStar : ι → ℝ} {γStar : ℝ}
    (h : IsNuSVMKKT Φ x y ν wStar ξStar ρStar αStar βStar γStar) :
    ((marginErrorSet Φ x y wStar ρStar).card : ℝ) / (Fintype.card ι : ℝ) ≤ ν ∧
      ν ≤ ((supportVectorIndexSet αStar).card : ℝ) / (Fintype.card ι : ℝ) := by
  have hd := h.dual_feas
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le h.primal_feas.2.1 with hρ0 | hρ_pos
    · have hopt := (isNuSVMPrimalOpt_and_dualOpt_of_kkt h).1
      have hle0 : nuSVMPrimalObj ν wStar ξStar ρStar ≤ 0 := by
        simpa using hopt.2 0 0 0 (isNuSVMPrimalFeasible_zero Φ x y)
      rw [nuSVMPrimalObj_def, ← hρ0, mul_zero, sub_zero] at hle0
      have hnorm0 : ‖wStar‖ ^ 2 = 0 := by
        have hxi_nn : 0 ≤ (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, ξStar i :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ h.primal_feas.2.2 i)
        nlinarith [sq_nonneg ‖wStar‖]
      have hw0 : ‖wStar‖ = 0 := sq_eq_zero_iff.mp hnorm0
      have hempty : marginErrorSet Φ x y wStar ρStar = ∅ := by
        ext i
        simp only [mem_marginErrorSet_iff, Finset.notMem_empty, iff_false, not_lt, ← hρ0]
        have hinner0 : ⟪wStar, Φ (x i)⟫_ℝ = 0 := by
          have habs := abs_real_inner_le_norm wStar (Φ (x i))
          rw [hw0, zero_mul, abs_nonpos_iff] at habs
          exact habs
        rw [hinner0, mul_zero]
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      exact hν
    · have hγ0 : γStar = 0 := (mul_eq_zero.mp h.comp_ρ).resolve_right hρ_pos.ne'
      have hsum_eq : ∑ i : ι, αStar i = ν := by linarith [h.stationarity_ρ]
      have hcard_sum :
          ((marginErrorSet Φ x y wStar ρStar).card : ℝ) / (Fintype.card ι : ℝ) =
            ∑ i ∈ marginErrorSet Φ x y wStar ρStar, αStar i := by
        rw [div_eq_mul_inv, ← one_div, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [one_mul, alpha_eq_inv_card_of_mem_marginErrorSet h hi]
      rw [hcard_sum, ← hsum_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun i _ _ ↦ h.alpha_nonneg i
  · have hsum_split :
        ∑ i : ι, αStar i = ∑ i ∈ supportVectorIndexSet αStar, αStar i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      simpa [mem_supportVectorIndexSet_iff] using hi
    have hle_card :
        ∑ i ∈ supportVectorIndexSet αStar, αStar i ≤
          ((supportVectorIndexSet αStar).card : ℝ) / (Fintype.card ι : ℝ) := by
      calc ∑ i ∈ supportVectorIndexSet αStar, αStar i
          ≤ ∑ _i ∈ supportVectorIndexSet αStar, (1 / (Fintype.card ι : ℝ)) :=
              Finset.sum_le_sum fun i _ ↦ (hd.2 i).2
        _ = ((supportVectorIndexSet αStar).card : ℝ) * (1 / (Fintype.card ι : ℝ)) := by
              simp
        _ = ((supportVectorIndexSet αStar).card : ℝ) / (Fintype.card ι : ℝ) := by ring
    linarith [hd.1, hsum_split, hle_card]

end KKTAndSparsity

end Papers.arxiv_2403_01769
