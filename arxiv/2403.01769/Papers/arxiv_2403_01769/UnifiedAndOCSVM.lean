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

public import Papers.arxiv_2403_01769.Model

/-!
# Unified Primal SVM Formulation, One-Class SVM, and SRBO-OC-SVM

This module formalizes Section 4 (Eqs. `(28)`–`(29)` and Table 2)
of Zhiji Yang et al., *A Safe Screening Rule with Bi-level Optimization of $\nu$ Support Vector
Machine* (`arXiv:2403.01769v1`), together with a concrete non-vacuity witness for SRBO screening:

1. **Unified Primal SVM Formulation** (Eqs. `(28)`–`(29)`):
   `svmHingeLoss`, `unifiedSVMObj`, and exact specializations to homogeneous $\nu$-SVM
   (`unifiedSVMObj_nuSVM_eq`, `unifiedSVMObj_nuSVM_le_primalObj`), classical $C$-SVM
   (`unifiedSVMObj_cSVM_eq`), and one-class SVM (`unifiedSVMObj_ocSVM_eq`).
2. **One-Class SVM (OC-SVM, Table 2)**:
   `IsOCSVMPrimalFeasible`, `ocSVMPrimalObj`, `IsOCSVMPrimalOpt`, `ocSVMGramMatrix`,
   `ocSVMPrimalWeight`, `IsOCSVMDualFeasible`, `ocSVMDualFeasibleSet`, `ocSVMDualObj`,
   `IsOCSVMDualOpt`, KKT optimality (`IsOCSVMKKT`, `isOCSVMPrimalOpt_and_dualOpt_of_kkt`), dual
   sparsity (`ocsvm_alpha_eq_zero_of_gt`, `ocsvm_alpha_eq_inv_nu_card_of_lt`), and the OC-SVM
   $\nu$-property (`ocsvm_nu_property`).
3. **SRBO-OC-SVM Safe Screening Rule** (Table 2):
   spherical weight bound `ocsvm_mem_srboWeightRegion`, safe screening rules
   `srbo_ocSVM_screen_zero` and `srbo_ocSVM_screen_upper`, explicit order-statistic and
   computable $\rho$ bounds (`ocsvmRhoUpper`, `ocsvmRhoLower`, `srbo_ocSVM_screen_*_computable*`),
   and integer-boundary counterexample `exists_ocsvm_rhoBound_integer_boundary_counterexample`.
4. **Joint Non-Vacuity Witness**:
   `exists_nonvacuous_srbo_nuSVM_witness`, exhibiting an explicit 2-sample instance where KKT
   optimality holds at two parameter values $\nu_0 < \nu_1$, the weight lies inside the spherical
   SRBO region, the order-statistic bounds bracket $\rho_1^*$, and one dual coordinate is
   actively screened to zero while the other remains a nonzero support vector.
-/

public section

open Matrix
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2403_01769

section UnifiedFormulation

variable {X H ι : Type*}

/-- Total hinge loss $L(h, \rho) = \sum_{i \in \iota} \max(0, \rho - h_i)$ `(29)`. -/
noncomputable def svmHingeLoss [Fintype ι] (h : ι → ℝ) (ρ : ℝ) : ℝ :=
  ∑ i : ι, max 0 (ρ - h i)

lemma svmHingeLoss_def [Fintype ι] (h : ι → ℝ) (ρ : ℝ) :
    svmHingeLoss h ρ = ∑ i : ι, max 0 (ρ - h i) := by rfl

lemma svmHingeLoss_nonneg [Fintype ι] (h : ι → ℝ) (ρ : ℝ) :
    0 ≤ svmHingeLoss h ρ :=
  Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _

/-- Unified SVM primal objective $\frac{1}{2} \|w\|^2 + C \cdot L(h, \rho) - v \rho$ `(28)`. -/
noncomputable def unifiedSVMObj [SeminormedAddCommGroup H] [Fintype ι]
    (C v ρ : ℝ) (w : H) (h : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖w‖ ^ 2 + C * svmHingeLoss h ρ - v * ρ

lemma unifiedSVMObj_def [SeminormedAddCommGroup H] [Fintype ι]
    (C v ρ : ℝ) (w : H) (h : ι → ℝ) :
    unifiedSVMObj C v ρ w h = (1 / 2 : ℝ) * ‖w‖ ^ 2 + C * svmHingeLoss h ρ - v * ρ := by rfl

/-- Specialization of the unified primal objective `(28)` to homogeneous $\nu$-SVM with
$C = 1 / l$, $v = \nu$, and $h_i = y_i \langle w, \Phi(x_i) \rangle$. -/
theorem unifiedSVMObj_nuSVM_eq [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]
    (Φ : X → H) (x : ι → X) (y : ι → ℝ) (ν ρ : ℝ) (w : H) :
    unifiedSVMObj (1 / (Fintype.card ι : ℝ)) ν ρ w (fun i ↦ y i * ⟪w, Φ (x i)⟫_ℝ) =
      nuSVMPrimalObj ν w (fun i ↦ max 0 (ρ - y i * ⟪w, Φ (x i)⟫_ℝ)) ρ := by
  rw [unifiedSVMObj_def, svmHingeLoss_def, nuSVMPrimalObj_def]
  ring

/-- The hinge-loss slack vector $\xi_i = \max(0, \rho - y_i \langle w, \Phi(x_i) \rangle)$ is
primal feasible whenever $\rho \ge 0$. -/
theorem isNuSVMPrimalFeasible_hingeSlack [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : X → H) (x : ι → X) (y : ι → ℝ) {w : H} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsNuSVMPrimalFeasible Φ x y w (fun i ↦ max 0 (ρ - y i * ⟪w, Φ (x i)⟫_ℝ)) ρ := by
  refine ⟨fun i ↦ ?_, hρ, fun _ ↦ le_max_left 0 _⟩
  have hle : ρ - y i * ⟪w, Φ (x i)⟫_ℝ ≤ max 0 (ρ - y i * ⟪w, Φ (x i)⟫_ℝ) := le_max_right _ _
  linarith

/-- For fixed $(w, \rho)$, the unified $\nu$-SVM objective lower-bounds `nuSVMPrimalObj` over all
primal-feasible slack vectors $\xi$. -/
theorem unifiedSVMObj_nuSVM_le_primalObj [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] (Φ : X → H) (x : ι → X) (y : ι → ℝ) (ν : ℝ)
    {w : H} {ξ : ι → ℝ} {ρ : ℝ} (hp : IsNuSVMPrimalFeasible Φ x y w ξ ρ) :
    unifiedSVMObj (1 / (Fintype.card ι : ℝ)) ν ρ w (fun i ↦ y i * ⟪w, Φ (x i)⟫_ℝ) ≤
      nuSVMPrimalObj ν w ξ ρ := by
  rw [unifiedSVMObj_nuSVM_eq, nuSVMPrimalObj_def, nuSVMPrimalObj_def]
  have hsum :
      ∑ i : ι, max 0 (ρ - y i * ⟪w, Φ (x i)⟫_ℝ) ≤ ∑ i : ι, ξ i := by
    refine Finset.sum_le_sum fun i _ ↦ max_le (hp.2.2 i) ?_
    linarith [hp.1 i]
  have hC : 0 ≤ 1 / (Fintype.card ι : ℝ) := by positivity
  nlinarith

/-- Specialization of the unified primal objective `(28)` to classical $C$-SVM
($v = 0$, $\rho = 1$). -/
theorem unifiedSVMObj_cSVM_eq [SeminormedAddCommGroup H] [Fintype ι]
    (C : ℝ) (w : H) (h : ι → ℝ) :
    unifiedSVMObj C 0 1 w h = (1 / 2 : ℝ) * ‖w‖ ^ 2 + C * ∑ i : ι, max 0 (1 - h i) := by
  rw [unifiedSVMObj_def, svmHingeLoss_def]
  ring

/-- Specialization of the unified primal objective `(28)` to one-class SVM with
$C = 1 / (\nu l)$ and $v = 1$. -/
theorem unifiedSVMObj_ocSVM_eq [SeminormedAddCommGroup H] [Fintype ι]
    (ν ρ : ℝ) (w : H) (h : ι → ℝ) :
    unifiedSVMObj (1 / (ν * (Fintype.card ι : ℝ))) 1 ρ w h =
      (1 / 2 : ℝ) * ‖w‖ ^ 2 - ρ +
        (1 / (ν * (Fintype.card ι : ℝ))) * ∑ i : ι, max 0 (ρ - h i) := by
  rw [unifiedSVMObj_def, svmHingeLoss_def]
  ring

end UnifiedFormulation

section OneClassSVM

variable {X H ι : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Primal feasibility of $(w, \xi, \rho)$ for One-Class SVM (Table 2):
$\langle w, \Phi(x_i) \rangle \ge \rho - \xi_i$ and $\xi_i \ge 0$ for all $i \in \iota$. -/
def IsOCSVMPrimalFeasible (Φ : X → H) (x : ι → X) (w : H) (ξ : ι → ℝ) (ρ : ℝ) : Prop :=
  (∀ i : ι, ρ - ξ i ≤ ⟪w, Φ (x i)⟫_ℝ) ∧ ∀ i : ι, 0 ≤ ξ i

lemma isOCSVMPrimalFeasible_def (Φ : X → H) (x : ι → X) (w : H) (ξ : ι → ℝ) (ρ : ℝ) :
    IsOCSVMPrimalFeasible Φ x w ξ ρ =
      ((∀ i : ι, ρ - ξ i ≤ ⟪w, Φ (x i)⟫_ℝ) ∧ ∀ i : ι, 0 ≤ ξ i) := by rfl

lemma isOCSVMPrimalFeasible_iff {Φ : X → H} {x : ι → X} {w : H} {ξ : ι → ℝ} {ρ : ℝ} :
    IsOCSVMPrimalFeasible Φ x w ξ ρ ↔
      (∀ i : ι, ρ - ξ i ≤ ⟪w, Φ (x i)⟫_ℝ) ∧ ∀ i : ι, 0 ≤ ξ i := by rfl

/-- The zero triple $(0, 0, 0)$ is primal feasible for OC-SVM. -/
theorem isOCSVMPrimalFeasible_zero (Φ : X → H) (x : ι → X) :
    IsOCSVMPrimalFeasible Φ x 0 0 0 := by
  refine ⟨fun i ↦ ?_, fun _ ↦ le_rfl⟩
  simp

/-- Primal objective of One-Class SVM (Table 2):
$\frac{1}{2} \|w\|^2 - \rho + \frac{1}{\nu l} \sum_{i=1}^l \xi_i$. -/
noncomputable def ocSVMPrimalObj [Fintype ι] (ν : ℝ) (w : H) (ξ : ι → ℝ) (ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖w‖ ^ 2 - ρ + (1 / (ν * (Fintype.card ι : ℝ))) * ∑ i : ι, ξ i

omit [InnerProductSpace ℝ H] in
lemma ocSVMPrimalObj_def [Fintype ι] (ν : ℝ) (w : H) (ξ : ι → ℝ) (ρ : ℝ) :
    ocSVMPrimalObj ν w ξ ρ =
      (1 / 2 : ℝ) * ‖w‖ ^ 2 - ρ + (1 / (ν * (Fintype.card ι : ℝ))) * ∑ i : ι, ξ i := by rfl

/-- Exact match between the unified objective `(28)` at $C = 1 / (\nu l)$, $v = 1$,
$h_i = \langle w, \Phi(x_i) \rangle$ and `ocSVMPrimalObj` with hinge slacks. -/
theorem unifiedSVMObj_ocSVM_eq_primalObj [Fintype ι]
    (Φ : X → H) (x : ι → X) (ν ρ : ℝ) (w : H) :
    unifiedSVMObj (1 / (ν * (Fintype.card ι : ℝ))) 1 ρ w (fun i ↦ ⟪w, Φ (x i)⟫_ℝ) =
      ocSVMPrimalObj ν w (fun i ↦ max 0 (ρ - ⟪w, Φ (x i)⟫_ℝ)) ρ := by
  rw [unifiedSVMObj_ocSVM_eq, ocSVMPrimalObj_def]

/-- Global primal optimality for One-Class SVM (Table 2). -/
def IsOCSVMPrimalOpt [Fintype ι] (Φ : X → H) (x : ι → X) (ν : ℝ)
    (wStar : H) (ξStar : ι → ℝ) (ρStar : ℝ) : Prop :=
  IsOCSVMPrimalFeasible Φ x wStar ξStar ρStar ∧
    ∀ w ξ ρ, IsOCSVMPrimalFeasible Φ x w ξ ρ →
      ocSVMPrimalObj ν wStar ξStar ρStar ≤ ocSVMPrimalObj ν w ξ ρ

/-- Kernel Gram matrix $H_{ij} = \langle \Phi(x_i), \Phi(x_j) \rangle$ for OC-SVM (Table 2). -/
noncomputable def ocSVMGramMatrix (Φ : X → H) (x : ι → X) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ⟪Φ (x i), Φ (x j)⟫_ℝ

lemma ocSVMGramMatrix_def (Φ : X → H) (x : ι → X) :
    ocSVMGramMatrix Φ x = Matrix.of fun i j ↦ ⟪Φ (x i), Φ (x j)⟫_ℝ := by rfl

@[simp] lemma ocSVMGramMatrix_apply (Φ : X → H) (x : ι → X) (i j : ι) :
    ocSVMGramMatrix Φ x i j = ⟪Φ (x i), Φ (x j)⟫_ℝ := by rfl

/-- Primal weight vector $w(\alpha) = \sum_{i \in \iota} \alpha_i \Phi(x_i)$ recovered from
OC-SVM dual variables $\alpha$. -/
noncomputable def ocSVMPrimalWeight [Fintype ι] (Φ : X → H) (x : ι → X) (α : ι → ℝ) : H :=
  ∑ i : ι, α i • Φ (x i)

lemma ocSVMPrimalWeight_def [Fintype ι] (Φ : X → H) (x : ι → X) (α : ι → ℝ) :
    ocSVMPrimalWeight Φ x α = ∑ i : ι, α i • Φ (x i) := by rfl

lemma ocSVMPrimalWeight_add [Fintype ι] (Φ : X → H) (x : ι → X) (α β : ι → ℝ) :
    ocSVMPrimalWeight Φ x (α + β) =
      ocSVMPrimalWeight Φ x α + ocSVMPrimalWeight Φ x β := by
  simp only [ocSVMPrimalWeight_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]

lemma ocSVMPrimalWeight_sub [Fintype ι] (Φ : X → H) (x : ι → X) (α β : ι → ℝ) :
    ocSVMPrimalWeight Φ x (α - β) =
      ocSVMPrimalWeight Φ x α - ocSVMPrimalWeight Φ x β := by
  simp only [ocSVMPrimalWeight_def, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

lemma ocSVMPrimalWeight_smul [Fintype ι] (Φ : X → H) (x : ι → X) (c : ℝ) (α : ι → ℝ) :
    ocSVMPrimalWeight Φ x (c • α) = c • ocSVMPrimalWeight Φ x α := by
  simp only [ocSVMPrimalWeight_def, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- Inner product identity $\alpha^\top (H \beta) = \langle w(\alpha), w(\beta) \rangle_H$ for
OC-SVM. -/
theorem dotProduct_ocSVMGramMatrix_mulVec [Fintype ι] (Φ : X → H) (x : ι → X) (α β : ι → ℝ) :
    α ⬝ᵥ ((ocSVMGramMatrix Φ x) *ᵥ β) =
      ⟪ocSVMPrimalWeight Φ x α, ocSVMPrimalWeight Φ x β⟫_ℝ := by
  simp only [dotProduct, mulVec, ocSVMGramMatrix_def, Matrix.of_apply,
    ocSVMPrimalWeight_def, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Dual feasibility predicate for OC-SVM (Table 2):
$\sum_{i=1}^l \alpha_i = 1$ and $0 \le \alpha_i \le \frac{1}{\nu l}$ for all $i$. -/
def IsOCSVMDualFeasible [Fintype ι] (ν : ℝ) (α : ι → ℝ) : Prop :=
  ∑ i : ι, α i = 1 ∧ ∀ i : ι, 0 ≤ α i ∧ α i ≤ 1 / (ν * (Fintype.card ι : ℝ))

lemma isOCSVMDualFeasible_def [Fintype ι] (ν : ℝ) (α : ι → ℝ) :
    IsOCSVMDualFeasible ν α =
      (∑ i : ι, α i = 1 ∧ ∀ i : ι, 0 ≤ α i ∧ α i ≤ 1 / (ν * (Fintype.card ι : ℝ))) := by rfl

lemma isOCSVMDualFeasible_iff [Fintype ι] {ν : ℝ} {α : ι → ℝ} :
    IsOCSVMDualFeasible ν α ↔
      ∑ i : ι, α i = 1 ∧ ∀ i : ι, 0 ≤ α i ∧ α i ≤ 1 / (ν * (Fintype.card ι : ℝ)) := by rfl

/-- Dual feasible set for One-Class SVM (Table 2). -/
def ocSVMDualFeasibleSet (ι : Type*) [Fintype ι] (ν : ℝ) : Set (ι → ℝ) :=
  {α | IsOCSVMDualFeasible ν α}

lemma ocSVMDualFeasibleSet_def (ι : Type*) [Fintype ι] (ν : ℝ) :
    ocSVMDualFeasibleSet ι ν = {α | IsOCSVMDualFeasible ν α} := by rfl

@[simp] lemma mem_ocSVMDualFeasibleSet_iff [Fintype ι] {ν : ℝ} {α : ι → ℝ} :
    α ∈ ocSVMDualFeasibleSet ι ν ↔ IsOCSVMDualFeasible ν α := by rfl

/-- Antitonicity of the OC-SVM dual feasible set in $\nu$: when $0 < \nu_0 \le \nu_1$,
every $\nu_1$-feasible dual vector is also $\nu_0$-feasible. -/
theorem ocSVMDualFeasibleSet_anti [Fintype ι] {ν₀ ν₁ : ℝ} (hν₀ : 0 < ν₀) (hν : ν₀ ≤ ν₁) :
    ocSVMDualFeasibleSet ι ν₁ ⊆ ocSVMDualFeasibleSet ι ν₀ := by
  intro α hα
  refine ⟨hα.1, fun i ↦ ⟨(hα.2 i).1, (hα.2 i).2.trans ?_⟩⟩
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hcard | hcard
  · simp [hcard]
  · have hl : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hcard
    have hprod : 0 < ν₀ * (Fintype.card ι : ℝ) := mul_pos hν₀ hl
    exact one_div_le_one_div_of_le hprod (mul_le_mul_of_nonneg_right hν hl.le)

/-- Convexity of the OC-SVM dual feasible set. -/
theorem convex_ocSVMDualFeasibleSet (ι : Type*) [Fintype ι] (ν : ℝ) :
    Convex ℝ (ocSVMDualFeasibleSet ι ν) := by
  intro α hα β hβ a b ha hb hab
  refine ⟨?_, fun i ↦ ⟨?_, ?_⟩⟩
  · calc ∑ i : ι, (a • α + b • β) i
        = a * ∑ i : ι, α i + b * ∑ i : ι, β i := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              Finset.mul_sum]
      _ = a * 1 + b * 1 := by rw [hα.1, hβ.1]
      _ = 1 := by linarith
  · exact add_nonneg (mul_nonneg ha (hα.2 i).1) (mul_nonneg hb (hβ.2 i).1)
  · calc (a • α + b • β) i = a * α i + b * β i := rfl
      _ ≤ a * (1 / (ν * (Fintype.card ι : ℝ))) + b * (1 / (ν * (Fintype.card ι : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left (hα.2 i).2 ha)
            (mul_le_mul_of_nonneg_left (hβ.2 i).2 hb)
      _ = 1 / (ν * (Fintype.card ι : ℝ)) := by rw [← add_mul, hab, one_mul]

/-- Dual quadratic objective $\frac{1}{2} \alpha^\top H \alpha$ for OC-SVM (Table 2). -/
noncomputable def ocSVMDualObj [Fintype ι] (Φ : X → H) (x : ι → X) (α : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (α ⬝ᵥ ((ocSVMGramMatrix Φ x) *ᵥ α))

lemma ocSVMDualObj_def [Fintype ι] (Φ : X → H) (x : ι → X) (α : ι → ℝ) :
    ocSVMDualObj Φ x α = (1 / 2 : ℝ) * (α ⬝ᵥ ((ocSVMGramMatrix Φ x) *ᵥ α)) := by rfl

/-- Norm-squared representation $\frac{1}{2} \|w(\alpha)\|^2$ of the OC-SVM dual objective. -/
theorem ocSVMDualObj_eq_half_norm_sq [Fintype ι] (Φ : X → H) (x : ι → X) (α : ι → ℝ) :
    ocSVMDualObj Φ x α = (1 / 2 : ℝ) * ‖ocSVMPrimalWeight Φ x α‖ ^ 2 := by
  rw [ocSVMDualObj_def, dotProduct_ocSVMGramMatrix_mulVec, real_inner_self_eq_norm_sq]

/-- Global dual optimality for One-Class SVM (Table 2). -/
def IsOCSVMDualOpt [Fintype ι] (Φ : X → H) (x : ι → X) (ν : ℝ) (αStar : ι → ℝ) : Prop :=
  IsOCSVMDualFeasible ν αStar ∧
    ∀ α, IsOCSVMDualFeasible ν α → ocSVMDualObj Φ x αStar ≤ ocSVMDualObj Φ x α

/-- Karush–Kuhn–Tucker (KKT) optimality conditions for One-Class SVM (Table 2). -/
structure IsOCSVMKKT [Fintype ι] (Φ : X → H) (x : ι → X) (ν : ℝ)
    (wStar : H) (ξStar : ι → ℝ) (ρStar : ℝ)
    (αStar βStar : ι → ℝ) : Prop where
  stationarity_w : wStar = ocSVMPrimalWeight Φ x αStar
  stationarity_ρ : ∑ i : ι, αStar i = 1
  stationarity_ξ : ∀ i : ι, 1 / (ν * (Fintype.card ι : ℝ)) - αStar i - βStar i = 0
  primal_feas : IsOCSVMPrimalFeasible Φ x wStar ξStar ρStar
  alpha_nonneg : ∀ i : ι, 0 ≤ αStar i
  beta_nonneg : ∀ i : ι, 0 ≤ βStar i
  comp_margin : ∀ i : ι, αStar i * (⟪wStar, Φ (x i)⟫_ℝ - ρStar + ξStar i) = 0
  comp_ξ : ∀ i : ι, βStar i * ξStar i = 0

/-- Dual feasibility follows immediately from the OC-SVM KKT system. -/
theorem IsOCSVMKKT.dual_feas [Fintype ι] {Φ : X → H} {x : ι → X} {ν : ℝ}
    {wStar : H} {ξStar : ι → ℝ} {ρStar : ℝ} {αStar βStar : ι → ℝ}
    (h : IsOCSVMKKT Φ x ν wStar ξStar ρStar αStar βStar) :
    IsOCSVMDualFeasible ν αStar := by
  refine ⟨h.stationarity_ρ, fun i ↦ ⟨h.alpha_nonneg i, ?_⟩⟩
  linarith [h.stationarity_ξ i, h.beta_nonneg i]

/-- Strong Lagrangian duality for OC-SVM: at any KKT point,
`ocSVMPrimalObj ν w* ξ* ρ* = -ocSVMDualObj Φ x α*`. -/
theorem IsOCSVMKKT.primalObj_eq_neg_dualObj [Fintype ι] {Φ : X → H} {x : ι → X} {ν : ℝ}
    {wStar : H} {ξStar : ι → ℝ} {ρStar : ℝ} {αStar βStar : ι → ℝ}
    (h : IsOCSVMKKT Φ x ν wStar ξStar ρStar αStar βStar) :
    ocSVMPrimalObj ν wStar ξStar ρStar = -ocSVMDualObj Φ x αStar := by
  have hw : ⟪wStar, wStar⟫_ℝ = ∑ i : ι, αStar i * ⟪wStar, Φ (x i)⟫_ℝ := by
    calc ⟪wStar, wStar⟫_ℝ
        = ⟪wStar, ocSVMPrimalWeight Φ x αStar⟫_ℝ := congrArg (inner ℝ wStar) h.stationarity_w
      _ = ∑ i : ι, αStar i * ⟪wStar, Φ (x i)⟫_ℝ := by
            simp only [ocSVMPrimalWeight_def, inner_sum, inner_smul_right]
  have hmargin_sum :
      ∑ i : ι, αStar i * ⟪wStar, Φ (x i)⟫_ℝ = ρStar - ∑ i : ι, αStar i * ξStar i := by
    have h0 : ∑ i : ι, αStar i * (⟪wStar, Φ (x i)⟫_ℝ - ρStar + ξStar i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ h.comp_margin i
    have hexp :
        ∑ i : ι, αStar i * (⟪wStar, Φ (x i)⟫_ℝ - ρStar + ξStar i) =
          (∑ i : ι, αStar i * ⟪wStar, Φ (x i)⟫_ℝ) -
            ρStar * ∑ i : ι, αStar i + ∑ i : ι, αStar i * ξStar i := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      exact congrArg (· + _) (congrArg (_ - ·)
        (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _))
    rw [h.stationarity_ρ, mul_one] at hexp
    linarith
  have hxi_sum :
      (1 / (ν * (Fintype.card ι : ℝ))) * ∑ i : ι, ξStar i = ∑ i : ι, αStar i * ξStar i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 :
        (1 / (ν * (Fintype.card ι : ℝ))) * ξStar i - αStar i * ξStar i - βStar i * ξStar i = 0 := by
      calc (1 / (ν * (Fintype.card ι : ℝ))) * ξStar i - αStar i * ξStar i - βStar i * ξStar i
          = (1 / (ν * (Fintype.card ι : ℝ)) - αStar i - βStar i) * ξStar i := by ring
        _ = 0 := by rw [h.stationarity_ξ i, zero_mul]
    linarith [h.comp_ξ i]
  have hnorm : ‖wStar‖ ^ 2 = ∑ i : ι, αStar i * ⟪wStar, Φ (x i)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, hw]
  rw [ocSVMPrimalObj_def, ocSVMDualObj_eq_half_norm_sq, ← h.stationarity_w,
    hnorm, hmargin_sum, hxi_sum]
  ring

/-- Weak Lagrangian duality for OC-SVM: for any primal feasible `(w, ξ, ρ)` and dual feasible `α`,
`-ocSVMDualObj Φ x α ≤ ocSVMPrimalObj ν w ξ ρ`. -/
theorem neg_ocSVMDualObj_le_ocSVMPrimalObj [Fintype ι] {Φ : X → H} {x : ι → X} {ν : ℝ}
    {w : H} {ξ : ι → ℝ} {ρ : ℝ} {α : ι → ℝ}
    (hp : IsOCSVMPrimalFeasible Φ x w ξ ρ) (hd : IsOCSVMDualFeasible ν α) :
    -ocSVMDualObj Φ x α ≤ ocSVMPrimalObj ν w ξ ρ := by
  set wA := ocSVMPrimalWeight Φ x α
  have hsq : 0 ≤ ‖w - wA‖ ^ 2 := sq_nonneg _
  have hinner_expand : ‖w - wA‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, wA⟫_ℝ + ‖wA‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm wA w]
    ring
  have hwA_inner : ⟪w, wA⟫_ℝ = ∑ i : ι, α i * ⟪w, Φ (x i)⟫_ℝ := by
    simp only [wA, ocSVMPrimalWeight_def, inner_sum, inner_smul_right]
  have hmargin :
      ρ - ∑ i : ι, α i * ξ i ≤ ∑ i : ι, α i * ⟪w, Φ (x i)⟫_ℝ := by
    calc ρ - ∑ i : ι, α i * ξ i
        = ρ * ∑ i : ι, α i - ∑ i : ι, α i * ξ i := by rw [hd.1, mul_one]
      _ = ∑ i : ι, α i * (ρ - ξ i) := by
            simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
            exact congrArg (· - _) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
      _ ≤ ∑ i : ι, α i * ⟪w, Φ (x i)⟫_ℝ :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hp.1 i) (hd.2 i).1
  have hxi : ∑ i : ι, α i * ξ i ≤ (1 / (ν * (Fintype.card ι : ℝ))) * ∑ i : ι, ξ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hd.2 i).2 (hp.2 i)
  have hquad : -(1 / 2 : ℝ) * ‖wA‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 - ⟪w, wA⟫_ℝ := by
    linarith [hsq, hinner_expand]
  rw [ocSVMDualObj_eq_half_norm_sq, ocSVMPrimalObj_def]
  change -((1 / 2 : ℝ) * ‖wA‖ ^ 2) ≤ _
  linarith

/-- Global primal and dual optimality of any OC-SVM KKT point (Table 2). -/
theorem isOCSVMPrimalOpt_and_dualOpt_of_kkt [Fintype ι] {Φ : X → H} {x : ι → X} {ν : ℝ}
    {wStar : H} {ξStar : ι → ℝ} {ρStar : ℝ} {αStar βStar : ι → ℝ}
    (h : IsOCSVMKKT Φ x ν wStar ξStar ρStar αStar βStar) :
    IsOCSVMPrimalOpt Φ x ν wStar ξStar ρStar ∧ IsOCSVMDualOpt Φ x ν αStar := by
  have hd := h.dual_feas
  have hgap := h.primalObj_eq_neg_dualObj
  refine ⟨⟨h.primal_feas, fun w ξ ρ hp ↦ ?_⟩, ⟨hd, fun α hα ↦ ?_⟩⟩
  · rw [hgap]
    exact neg_ocSVMDualObj_le_ocSVMPrimalObj hp hd
  · have hweak := neg_ocSVMDualObj_le_ocSVMPrimalObj h.primal_feas hα
    linarith

/-- Margin error index set $\{i \mid \langle w^*, \Phi(x_i) \rangle < \rho^*\}$ for OC-SVM. -/
noncomputable def ocSVMMarginErrorSet [Fintype ι] (Φ : X → H) (x : ι → X) (wStar : H)
    (ρStar : ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦ ⟪wStar, Φ (x i)⟫_ℝ < ρStar

@[simp] lemma mem_ocSVMMarginErrorSet_iff [Fintype ι] {Φ : X → H} {x : ι → X}
    {wStar : H} {ρStar : ℝ} {i : ι} :
    i ∈ ocSVMMarginErrorSet Φ x wStar ρStar ↔ ⟪wStar, Φ (x i)⟫_ℝ < ρStar := by
  simp [ocSVMMarginErrorSet]

/-- OC-SVM dual sparsity (Table 2): if $\langle w^*, \Phi(x_i) \rangle > \rho^*$, then
$\alpha_i^* = 0$. -/
theorem ocsvm_alpha_eq_zero_of_gt [Fintype ι] {Φ : X → H} {x : ι → X} {ν : ℝ}
    {wStar : H} {ξStar : ι → ℝ} {ρStar : ℝ} {αStar βStar : ι → ℝ}
    (h : IsOCSVMKKT Φ x ν wStar ξStar ρStar αStar βStar)
    {i : ι} (hi : ρStar < ⟪wStar, Φ (x i)⟫_ℝ) :
    αStar i = 0 := by
  have hpos : 0 < ⟪wStar, Φ (x i)⟫_ℝ - ρStar + ξStar i := by
    linarith [h.primal_feas.2 i]
  exact (mul_eq_zero.mp (h.comp_margin i)).resolve_right hpos.ne'

/-- OC-SVM dual sparsity (Table 2): if $\langle w^*, \Phi(x_i) \rangle < \rho^*$, then
$\alpha_i^* = \frac{1}{\nu l}$. -/
theorem ocsvm_alpha_eq_inv_nu_card_of_lt [Fintype ι] {Φ : X → H} {x : ι → X} {ν : ℝ}
    {wStar : H} {ξStar : ι → ℝ} {ρStar : ℝ} {αStar βStar : ι → ℝ}
    (h : IsOCSVMKKT Φ x ν wStar ξStar ρStar αStar βStar)
    {i : ι} (hi : ⟪wStar, Φ (x i)⟫_ℝ < ρStar) :
    αStar i = 1 / (ν * (Fintype.card ι : ℝ)) := by
  have hxi_pos : 0 < ξStar i := by linarith [h.primal_feas.1 i]
  have hbeta : βStar i = 0 := (mul_eq_zero.mp (h.comp_ξ i)).resolve_right hxi_pos.ne'
  linarith [h.stationarity_ξ i]

/-- The $\nu$-property for One-Class SVM: for any KKT point on a nonempty dataset with $\nu > 0$,
$$\frac{|\{i \mid \langle w^*, \Phi(x_i) \rangle < \rho^*\}|}{l} \le \nu \le
\frac{|\{i \mid \alpha_i^* \ne 0\}|}{l}.$$ -/
theorem ocsvm_nu_property [Fintype ι] [Nonempty ι] {Φ : X → H} {x : ι → X} {ν : ℝ}
    (hν : 0 < ν)
    {wStar : H} {ξStar : ι → ℝ} {ρStar : ℝ} {αStar βStar : ι → ℝ}
    (h : IsOCSVMKKT Φ x ν wStar ξStar ρStar αStar βStar) :
    ((ocSVMMarginErrorSet Φ x wStar ρStar).card : ℝ) / (Fintype.card ι : ℝ) ≤ ν ∧
      ν ≤ ((supportVectorIndexSet αStar).card : ℝ) / (Fintype.card ι : ℝ) := by
  have hd := h.dual_feas
  have hl_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hl_ne : (Fintype.card ι : ℝ) ≠ 0 := hl_pos.ne'
  have hν_ne : ν ≠ 0 := hν.ne'
  refine ⟨?_, ?_⟩
  · have hsum_err :
        ((ocSVMMarginErrorSet Φ x wStar ρStar).card : ℝ) / (ν * (Fintype.card ι : ℝ)) =
          ∑ i ∈ ocSVMMarginErrorSet Φ x wStar ρStar, αStar i := by
      rw [div_eq_mul_inv, ← one_div, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [one_mul, ocsvm_alpha_eq_inv_nu_card_of_lt h (mem_ocSVMMarginErrorSet_iff.mp hi)]
    have hle1 :
        ((ocSVMMarginErrorSet Φ x wStar ρStar).card : ℝ) / (ν * (Fintype.card ι : ℝ)) ≤ 1 := by
      rw [hsum_err, ← h.stationarity_ρ]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun i _ _ ↦ h.alpha_nonneg i
    have hmul := mul_le_mul_of_nonneg_right hle1 hν.le
    have heq :
        (((ocSVMMarginErrorSet Φ x wStar ρStar).card : ℝ) / (ν * (Fintype.card ι : ℝ))) * ν =
          ((ocSVMMarginErrorSet Φ x wStar ρStar).card : ℝ) / (Fintype.card ι : ℝ) := by
      field_simp
    linarith
  · have hsum_split :
        ∑ i : ι, αStar i = ∑ i ∈ supportVectorIndexSet αStar, αStar i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      simpa [mem_supportVectorIndexSet_iff] using hi
    have hle_card :
        ∑ i ∈ supportVectorIndexSet αStar, αStar i ≤
          ((supportVectorIndexSet αStar).card : ℝ) / (ν * (Fintype.card ι : ℝ)) := by
      calc ∑ i ∈ supportVectorIndexSet αStar, αStar i
          ≤ ∑ _i ∈ supportVectorIndexSet αStar, (1 / (ν * (Fintype.card ι : ℝ))) :=
              Finset.sum_le_sum fun i _ ↦ (hd.2 i).2
        _ = ((supportVectorIndexSet αStar).card : ℝ) * (1 / (ν * (Fintype.card ι : ℝ))) := by
              simp
        _ = ((supportVectorIndexSet αStar).card : ℝ) / (ν * (Fintype.card ι : ℝ)) := by ring
    have h1le :
        1 ≤ ((supportVectorIndexSet αStar).card : ℝ) / (ν * (Fintype.card ι : ℝ)) := by
      linarith [h.stationarity_ρ]
    have hmul := mul_le_mul_of_nonneg_right h1le hν.le
    have heq :
        (((supportVectorIndexSet αStar).card : ℝ) / (ν * (Fintype.card ι : ℝ))) * ν =
          ((supportVectorIndexSet αStar).card : ℝ) / (Fintype.card ι : ℝ) := by
      field_simp
    linarith

end OneClassSVM

section SRBOOneClassSVM

variable {X H ι : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma inner_sub_nonneg_of_isOCSVMDualOpt [Fintype ι] {Φ : X → H} {x : ι → X} {ν : ℝ}
    {αStar α : ι → ℝ} (hopt : IsOCSVMDualOpt Φ x ν αStar) (hα : IsOCSVMDualFeasible ν α) :
    0 ≤ ⟪ocSVMPrimalWeight Φ x αStar,
      ocSVMPrimalWeight Φ x α - ocSVMPrimalWeight Φ x αStar⟫_ℝ := by
  by_contra hlt
  push Not at hlt
  set wStar := ocSVMPrimalWeight Φ x αStar
  set d := ocSVMPrimalWeight Φ x α - wStar
  have hnum_pos : 0 < -⟪wStar, d⟫_ℝ := neg_pos.mpr hlt
  have hden_pos : 0 < ‖d‖ ^ 2 + 1 := by positivity
  set t : ℝ := min 1 (-⟪wStar, d⟫_ℝ / (‖d‖ ^ 2 + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hnum_pos hden_pos)
  have ht_le_one : t ≤ 1 := min_le_left 1 _
  have ht_le_ratio : t ≤ -⟪wStar, d⟫_ℝ / (‖d‖ ^ 2 + 1) := min_le_right 1 _
  have hfeas_t : IsOCSVMDualFeasible ν ((1 - t) • αStar + t • α) :=
    convex_ocSVMDualFeasibleSet ι ν hopt.1 hα (sub_nonneg.mpr ht_le_one) ht_pos.le
      (sub_add_cancel 1 t)
  have hw_t : ocSVMPrimalWeight Φ x ((1 - t) • αStar + t • α) = wStar + t • d := by
    rw [ocSVMPrimalWeight_add, ocSVMPrimalWeight_smul, ocSVMPrimalWeight_smul]
    change (1 - t) • wStar + t • ocSVMPrimalWeight Φ x α =
      wStar + t • (ocSVMPrimalWeight Φ x α - wStar)
    module
  have hobj_le := hopt.2 _ hfeas_t
  rw [ocSVMDualObj_eq_half_norm_sq, ocSVMDualObj_eq_half_norm_sq, hw_t] at hobj_le
  have hexp :
      ‖wStar + t • d‖ ^ 2 = ‖wStar‖ ^ 2 + 2 * t * ⟪wStar, d⟫_ℝ + t ^ 2 * ‖d‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm d wStar]
    ring
  rw [hexp] at hobj_le
  have hquad_nonneg : 0 ≤ t * (2 * ⟪wStar, d⟫_ℝ + t * ‖d‖ ^ 2) := by linarith
  have hlin_nonneg : 0 ≤ 2 * ⟪wStar, d⟫_ℝ + t * ‖d‖ ^ 2 :=
    (mul_nonneg_iff_of_pos_left ht_pos).mp hquad_nonneg
  have htd_le : t * ‖d‖ ^ 2 ≤ (-⟪wStar, d⟫_ℝ / (‖d‖ ^ 2 + 1)) * ‖d‖ ^ 2 :=
    mul_le_mul_of_nonneg_right ht_le_ratio (sq_nonneg _)
  have hratio_lt : (-⟪wStar, d⟫_ℝ / (‖d‖ ^ 2 + 1)) * ‖d‖ ^ 2 < -⟪wStar, d⟫_ℝ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
    nlinarith
  linarith

/-- Spherical feasible weight region for SRBO-OC-SVM (Table 2): given $0 < \nu_0 \le \nu_1$,
dual minimizers $\alpha_0, \alpha_1$, and a feasible increment $\delta$ with
$\alpha_0 + \delta \in \mathcal{A}^{\mathrm{OC}}_{\nu_1}$, the target primal weight
$w_1 = w(\alpha_1)$ satisfies $\|w_1 - c\|^2 \le r$ where
$c = w_0 + \frac{1}{2} w(\delta)$ and $r = \|c\|^2 - \|w_0\|^2$. -/
theorem ocsvm_mem_srboWeightRegion [Fintype ι] {Φ : X → H} {x : ι → X} {ν₀ ν₁ : ℝ}
    (hν₀ : 0 < ν₀) (hν : ν₀ ≤ ν₁)
    {α₀ α₁ δ : ι → ℝ}
    (hopt₀ : IsOCSVMDualOpt Φ x ν₀ α₀)
    (hopt₁ : IsOCSVMDualOpt Φ x ν₁ α₁)
    (hδ : α₀ + δ ∈ ocSVMDualFeasibleSet ι ν₁) :
    let w₀ := ocSVMPrimalWeight Φ x α₀
    let w₁ := ocSVMPrimalWeight Φ x α₁
    let c := w₀ + (1 / 2 : ℝ) • ocSVMPrimalWeight Φ x δ
    let r := ‖c‖ ^ 2 - ‖w₀‖ ^ 2
    ‖w₁ - c‖ ^ 2 ≤ r := by
  intro w₀ w₁ c r
  have hα₁_in_0 : IsOCSVMDualFeasible ν₀ α₁ :=
    ocSVMDualFeasibleSet_anti hν₀ hν hopt₁.1
  have hvi₀ : 0 ≤ ⟪w₀, w₁ - w₀⟫_ℝ := inner_sub_nonneg_of_isOCSVMDualOpt hopt₀ hα₁_in_0
  have hvi₁ : 0 ≤ ⟪w₁, ocSVMPrimalWeight Φ x (α₀ + δ) - w₁⟫_ℝ :=
    inner_sub_nonneg_of_isOCSVMDualOpt hopt₁ hδ
  rw [ocSVMPrimalWeight_add] at hvi₁
  set wδ := ocSVMPrimalWeight Φ x δ
  have hvi₀_exp : ‖w₀‖ ^ 2 ≤ ⟪w₁, w₀⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    rw [inner_sub_right, real_inner_comm w₁ w₀] at hvi₀
    linarith
  have hvi₁_exp : ‖w₁‖ ^ 2 ≤ ⟪w₁, w₀⟫_ℝ + ⟪w₁, wδ⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    rw [inner_sub_right, inner_add_right] at hvi₁
    linarith
  have hnorm_sub : ‖w₁ - c‖ ^ 2 = ‖w₁‖ ^ 2 - 2 * ⟪w₁, c⟫_ℝ + ‖c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm c w₁]
    ring
  have hc_inner : 2 * ⟪w₁, c⟫_ℝ = 2 * ⟪w₁, w₀⟫_ℝ + ⟪w₁, wδ⟫_ℝ := by
    have hc_def : c = w₀ + (1 / 2 : ℝ) • wδ := rfl
    rw [hc_def, inner_add_right, inner_smul_right]
    ring
  dsimp only [r]
  linarith

private lemma inner_bounds_of_sq_norm_sub_le {w₁ c : H} {r : ℝ}
    (hreg : ‖w₁ - c‖ ^ 2 ≤ r) (z : H) :
    ⟪z, c⟫_ℝ - Real.sqrt |r| * ‖z‖ ≤ ⟪w₁, z⟫_ℝ ∧
      ⟪w₁, z⟫_ℝ ≤ ⟪z, c⟫_ℝ + Real.sqrt |r| * ‖z‖ := by
  have hr_nonneg : 0 ≤ r := (sq_nonneg ‖w₁ - c‖).trans hreg
  have hnorm_le : ‖w₁ - c‖ ≤ Real.sqrt |r| := by
    rw [abs_of_nonneg hr_nonneg]
    exact Real.le_sqrt_of_sq_le hreg
  have habs : |⟪w₁ - c, z⟫_ℝ| ≤ Real.sqrt |r| * ‖z‖ :=
    (abs_real_inner_le_norm (w₁ - c) z).trans
      (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg z))
  have hdecomp : ⟪w₁, z⟫_ℝ = ⟪z, c⟫_ℝ + ⟪w₁ - c, z⟫_ℝ := by
    rw [inner_sub_left, real_inner_comm z c]
    ring
  rw [abs_le] at habs
  constructor <;> linarith

private lemma ocsvm_mem_srboWeightRegion_of_kkt [Fintype ι] {Φ : X → H} {x : ι → X} {ν₀ ν₁ : ℝ}
    (hν₀ : 0 < ν₀) (hν : ν₀ ≤ ν₁)
    {α₀ δ : ι → ℝ} (hopt₀ : IsOCSVMDualOpt Φ x ν₀ α₀)
    {w₁ : H} {ξ₁ : ι → ℝ} {ρ₁Star : ℝ} {α₁ β₁ : ι → ℝ}
    (hKKT₁ : IsOCSVMKKT Φ x ν₁ w₁ ξ₁ ρ₁Star α₁ β₁)
    (hδ : α₀ + δ ∈ ocSVMDualFeasibleSet ι ν₁) :
    let w₀ := ocSVMPrimalWeight Φ x α₀
    let c := w₀ + (1 / 2 : ℝ) • ocSVMPrimalWeight Φ x δ
    let r := ‖c‖ ^ 2 - ‖w₀‖ ^ 2
    ‖w₁ - c‖ ^ 2 ≤ r := by
  have hopt₁ := (isOCSVMPrimalOpt_and_dualOpt_of_kkt hKKT₁).2
  rw [hKKT₁.stationarity_w]
  exact ocsvm_mem_srboWeightRegion hν₀ hν hopt₀ hopt₁ hδ

/-- Safe screening rule for $\alpha_i^1 = 0$ in SRBO-OC-SVM (Table 2):
given $0 < \nu_0 \le \nu_1$, dual optimum $\alpha_0$ at $\nu_0$, KKT solution at $\nu_1$,
feasible shift $\delta$ with $\alpha_0 + \delta \in \mathcal{A}^{\mathrm{OC}}_{\nu_1}$, and
$\rho_1^* \le \rho_{\mathrm{upper}}$, if
$\langle \Phi(x_i), c \rangle - |r|^{1/2} \|\Phi(x_i)\| > \rho_{\mathrm{upper}}$ for
$c = w_0 + \frac{1}{2} w(\delta)$ and $r = \|c\|^2 - \|w_0\|^2$, then $\alpha_i^1 = 0$. -/
theorem srbo_ocSVM_screen_zero [Fintype ι] {Φ : X → H} {x : ι → X} {ν₀ ν₁ : ℝ}
    (hν₀ : 0 < ν₀) (hν : ν₀ ≤ ν₁)
    {α₀ δ : ι → ℝ} (hopt₀ : IsOCSVMDualOpt Φ x ν₀ α₀)
    {w₁ : H} {ξ₁ : ι → ℝ} {ρ₁Star : ℝ} {α₁ β₁ : ι → ℝ}
    (hKKT₁ : IsOCSVMKKT Φ x ν₁ w₁ ξ₁ ρ₁Star α₁ β₁)
    (hδ : α₀ + δ ∈ ocSVMDualFeasibleSet ι ν₁)
    {ρUpper : ℝ} (hρ : ρ₁Star ≤ ρUpper) {i : ι}
    (hscreen :
      let w₀ := ocSVMPrimalWeight Φ x α₀
      let c := w₀ + (1 / 2 : ℝ) • ocSVMPrimalWeight Φ x δ
      let r := ‖c‖ ^ 2 - ‖w₀‖ ^ 2
      ⟪Φ (x i), c⟫_ℝ - Real.sqrt |r| * ‖Φ (x i)‖ > ρUpper) :
    α₁ i = 0 := by
  dsimp only at hscreen
  have hreg := ocsvm_mem_srboWeightRegion_of_kkt hν₀ hν hopt₀ hKKT₁ hδ
  have hlow := (inner_bounds_of_sq_norm_sub_le hreg (Φ (x i))).1
  exact ocsvm_alpha_eq_zero_of_gt hKKT₁ (by linarith)

/-- Safe screening rule for $\alpha_j^1 = \frac{1}{\nu_1 l}$ in SRBO-OC-SVM (Table 2):
given $0 < \nu_0 \le \nu_1$, dual optimum $\alpha_0$ at $\nu_0$, KKT solution at $\nu_1$,
feasible shift $\delta$ with $\alpha_0 + \delta \in \mathcal{A}^{\mathrm{OC}}_{\nu_1}$, and
$\rho_{\mathrm{lower}} \le \rho_1^*$, if
$\langle \Phi(x_j), c \rangle + |r|^{1/2} \|\Phi(x_j)\| < \rho_{\mathrm{lower}}$ for
$c = w_0 + \frac{1}{2} w(\delta)$ and $r = \|c\|^2 - \|w_0\|^2$, then
$\alpha_j^1 = \frac{1}{\nu_1 l}$. -/
theorem srbo_ocSVM_screen_upper [Fintype ι] {Φ : X → H} {x : ι → X} {ν₀ ν₁ : ℝ}
    (hν₀ : 0 < ν₀) (hν : ν₀ ≤ ν₁)
    {α₀ δ : ι → ℝ} (hopt₀ : IsOCSVMDualOpt Φ x ν₀ α₀)
    {w₁ : H} {ξ₁ : ι → ℝ} {ρ₁Star : ℝ} {α₁ β₁ : ι → ℝ}
    (hKKT₁ : IsOCSVMKKT Φ x ν₁ w₁ ξ₁ ρ₁Star α₁ β₁)
    (hδ : α₀ + δ ∈ ocSVMDualFeasibleSet ι ν₁)
    {ρLower : ℝ} (hρ : ρLower ≤ ρ₁Star) {j : ι}
    (hscreen :
      let w₀ := ocSVMPrimalWeight Φ x α₀
      let c := w₀ + (1 / 2 : ℝ) • ocSVMPrimalWeight Φ x δ
      let r := ‖c‖ ^ 2 - ‖w₀‖ ^ 2
      ⟪Φ (x j), c⟫_ℝ + Real.sqrt |r| * ‖Φ (x j)‖ < ρLower) :
    α₁ j = 1 / (ν₁ * (Fintype.card ι : ℝ)) := by
  dsimp only at hscreen
  have hreg := ocsvm_mem_srboWeightRegion_of_kkt hν₀ hν hopt₀ hKKT₁ hδ
  have hup := (inner_bounds_of_sq_norm_sub_le hreg (Φ (x j))).2
  exact ocsvm_alpha_eq_inv_nu_card_of_lt hKKT₁ (by linarith)

/-- Descending order predicate on OC-SVM functional margins $d(i') = \langle w^*, \Phi(x_{i'})
\rangle$ indexed by `Fin (Fintype.card ι)`. -/
def IsOCSVMDescendingMarginOrder [Fintype ι] (Φ : X → H) (x : ι → X) (wStar : H)
    (σ : Fin (Fintype.card ι) ≃ ι) : Prop :=
  ∀ ⦃k₁ k₂ : Fin (Fintype.card ι)⦄, k₁ ≤ k₂ →
    ⟪wStar, Φ (x (σ k₂))⟫_ℝ ≤ ⟪wStar, Φ (x (σ k₁))⟫_ℝ

lemma isOCSVMDescendingMarginOrder_def [Fintype ι] (Φ : X → H) (x : ι → X) (wStar : H)
    (σ : Fin (Fintype.card ι) ≃ ι) :
    IsOCSVMDescendingMarginOrder Φ x wStar σ =
      (∀ ⦃k₁ k₂ : Fin (Fintype.card ι)⦄, k₁ ≤ k₂ →
        ⟪wStar, Φ (x (σ k₂))⟫_ℝ ≤ ⟪wStar, Φ (x (σ k₁))⟫_ℝ) := by rfl

lemma isOCSVMDescendingMarginOrder_iff [Fintype ι] {Φ : X → H} {x : ι → X} {wStar : H}
    {σ : Fin (Fintype.card ι) ≃ ι} :
    IsOCSVMDescendingMarginOrder Φ x wStar σ ↔
      ∀ ⦃k₁ k₂ : Fin (Fintype.card ι)⦄, k₁ ≤ k₂ →
        ⟪wStar, Φ (x (σ k₂))⟫_ℝ ≤ ⟪wStar, Φ (x (σ k₁))⟫_ℝ := by rfl

/-- Properly separated sample set $\mathcal{R}^{\mathrm{OC}} = \{i \mid \langle w^*, \Phi(x_i)
\rangle > \rho^*\}$ for OC-SVM. -/
noncomputable def ocsvmProperlySeparatedSet [Fintype ι] (Φ : X → H) (x : ι → X)
    (wStar : H) (ρStar : ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦ ρStar < ⟪wStar, Φ (x i)⟫_ℝ

@[simp] lemma mem_ocsvmProperlySeparatedSet_iff [Fintype ι] {Φ : X → H} {x : ι → X}
    {wStar : H} {ρStar : ℝ} {i : ι} :
    i ∈ ocsvmProperlySeparatedSet Φ x wStar ρStar ↔ ρStar < ⟪wStar, Φ (x i)⟫_ℝ := by
  simp [ocsvmProperlySeparatedSet]

private lemma ocsvm_injOn_comp_clamp_fin {l : ℕ} (hl : 0 < l) (σ : Fin l ≃ ι)
    (a m : ℕ) (ham : a + m ≤ l) :
    Set.InjOn (fun r ↦ σ ⟨min (a + r) (l - 1), by omega⟩) (Finset.range m) := by
  intro r₁ hr₁ r₂ hr₂ hEq
  rw [Finset.coe_range, Set.mem_Iio] at hr₁ hr₂
  have hfin := σ.injective hEq
  have hval := congrArg Fin.val hfin
  dsimp only at hval
  omega

private lemma ocsvm_card_properlySeparatedSet_add_supportVector_le [Fintype ι]
    {Φ : X → H} {x : ι → X} {ν : ℝ}
    {wStar : H} {ξStar : ι → ℝ} {ρStar : ℝ} {αStar βStar : ι → ℝ}
    (h : IsOCSVMKKT Φ x ν wStar ξStar ρStar αStar βStar) :
    (ocsvmProperlySeparatedSet Φ x wStar ρStar).card + (supportVectorIndexSet αStar).card ≤
      Fintype.card ι := by
  classical
  have hdisj : Disjoint (ocsvmProperlySeparatedSet Φ x wStar ρStar)
      (supportVectorIndexSet αStar) := by
    rw [Finset.disjoint_left]
    intro i hiR hiS
    rw [mem_ocsvmProperlySeparatedSet_iff] at hiR
    rw [mem_supportVectorIndexSet_iff] at hiS
    exact hiS (ocsvm_alpha_eq_zero_of_gt h hiR)
  calc (ocsvmProperlySeparatedSet Φ x wStar ρStar).card + (supportVectorIndexSet αStar).card
      = (ocsvmProperlySeparatedSet Φ x wStar ρStar ∪ supportVectorIndexSet αStar).card :=
          (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (Finset.univ : Finset ι).card := Finset.card_le_univ _
    _ = Fintype.card ι := Finset.card_univ

/-- OC-SVM order-statistic upper bound (Table 2): with $i^* = l - \nu l$, for the 1-based rank
$(k : \mathbb{N}) + 1 = \lfloor i^* \rfloor$, we have $\rho^* \le d(\sigma k)$. -/
theorem ocsvm_rhoStar_le_descending_floor [Fintype ι] {Φ : X → H} {x : ι → X} {ν : ℝ}
    (hν : 0 < ν)
    {wStar : H} {ξStar : ι → ℝ} {ρStar : ℝ} {αStar βStar : ι → ℝ}
    (h : IsOCSVMKKT Φ x ν wStar ξStar ρStar αStar βStar)
    {σ : Fin (Fintype.card ι) ≃ ι}
    (hord : IsOCSVMDescendingMarginOrder Φ x wStar σ)
    {k : Fin (Fintype.card ι)}
    (hk : (k : ℕ) + 1 = Int.toNat ⌊(Fintype.card ι : ℝ) - ν * (Fintype.card ι : ℝ)⌋) :
    ρStar ≤ ⟪wStar, Φ (x (σ k))⟫_ℝ := by
  classical
  have : Nonempty ι := ⟨σ k⟩
  let l : ℕ := Fintype.card ι
  have hk_l : (k : ℕ) + 1 = Int.toNat ⌊(l : ℝ) - ν * (l : ℝ)⌋ := hk
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.2 Fintype.card_pos
  have hnu := (ocsvm_nu_property hν h).1
  let M := ocSVMMarginErrorSet Φ x wStar ρStar
  have hM_le : (M.card : ℝ) ≤ ν * (l : ℝ) := (div_le_iff₀ hl_pos).1 hnu
  let m : ℕ := (k : ℕ) + 1
  have hfl_pos : (0 : ℤ) < ⌊(l : ℝ) - ν * (l : ℝ)⌋ := by
    by_contra hle
    push Not at hle
    have h0 : Int.toNat ⌊(l : ℝ) - ν * (l : ℝ)⌋ = 0 := Int.toNat_of_nonpos hle
    omega
  have hm_le_real : (m : ℝ) ≤ (l : ℝ) - ν * (l : ℝ) := by
    have hm_eq : (m : ℤ) = ⌊(l : ℝ) - ν * (l : ℝ)⌋ := by
      have := Int.toNat_of_nonneg hfl_pos.le
      omega
    have h1 : ((m : ℤ) : ℝ) ≤ (⌊(l : ℝ) - ν * (l : ℝ)⌋ : ℝ) := by exact_mod_cast hm_eq.le
    exact le_trans h1 (Int.floor_le _)
  have hM_add : M.card + m ≤ l := by
    have hreal : ((M.card + m : ℕ) : ℝ) ≤ (l : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hreal
  let tailMap : ℕ → ι := fun r ↦ σ ⟨min ((k : ℕ) + r) (l - 1), by omega⟩
  let tailSet : Finset ι := (Finset.range (l - (k : ℕ))).image tailMap
  have htailSet_card : tailSet.card = l - (k : ℕ) := by
    rw [Finset.card_image_of_injOn
        (ocsvm_injOn_comp_clamp_fin Fintype.card_pos σ (k : ℕ) (l - (k : ℕ)) (by omega)),
      Finset.card_range]
  have hnot_sub : ¬ tailSet ⊆ M := by
    intro hsub
    have hle := Finset.card_le_card hsub
    rw [htailSet_card] at hle
    omega
  obtain ⟨i, hi_tail, hi_notM⟩ := Finset.not_subset.1 hnot_sub
  obtain ⟨r, hr_mem, rfl⟩ := Finset.mem_image.1 hi_tail
  rw [Finset.mem_range] at hr_mem
  have hkj : k ≤ ⟨min ((k : ℕ) + r) (l - 1), by omega⟩ := by
    change (k : ℕ) ≤ min ((k : ℕ) + r) (l - 1)
    omega
  have hρ_le : ρStar ≤ ⟪wStar, Φ (x (tailMap r))⟫_ℝ := by
    rw [mem_ocSVMMarginErrorSet_iff, not_lt] at hi_notM
    exact hi_notM
  exact le_trans hρ_le (hord hkj)

/-- OC-SVM order-statistic unconditional lower bound at rank $\lfloor i^* \rfloor + 1$:
for $(k : \mathbb{N}) = \lfloor l - \nu l \rfloor$, we have $d(\sigma k) \le \rho^*$. -/
theorem ocsvm_descending_succ_floor_le_rhoStar [Fintype ι] {Φ : X → H} {x : ι → X} {ν : ℝ}
    (hν : 0 < ν)
    {wStar : H} {ξStar : ι → ℝ} {ρStar : ℝ} {αStar βStar : ι → ℝ}
    (h : IsOCSVMKKT Φ x ν wStar ξStar ρStar αStar βStar)
    {σ : Fin (Fintype.card ι) ≃ ι}
    (hord : IsOCSVMDescendingMarginOrder Φ x wStar σ)
    {k : Fin (Fintype.card ι)}
    (hk : (k : ℕ) = Int.toNat ⌊(Fintype.card ι : ℝ) - ν * (Fintype.card ι : ℝ)⌋) :
    ⟪wStar, Φ (x (σ k))⟫_ℝ ≤ ρStar := by
  classical
  have : Nonempty ι := ⟨σ k⟩
  let l : ℕ := Fintype.card ι
  have hk_l : (k : ℕ) = Int.toNat ⌊(l : ℝ) - ν * (l : ℝ)⌋ := hk
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.2 Fintype.card_pos
  have hnu := (ocsvm_nu_property hν h).2
  let S := supportVectorIndexSet αStar
  let R := ocsvmProperlySeparatedSet Φ x wStar ρStar
  have hS_ge : ν * (l : ℝ) ≤ (S.card : ℝ) := (le_div_iff₀ hl_pos).1 hnu
  have hi_lt : (l : ℝ) - ν * (l : ℝ) < ((k : ℕ) : ℝ) + 1 := by
    have hfl : (l : ℝ) - ν * (l : ℝ) < (⌊(l : ℝ) - ν * (l : ℝ)⌋ : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have htoNat : (⌊(l : ℝ) - ν * (l : ℝ)⌋ : ℝ) ≤ ((k : ℕ) : ℝ) := by
      have : ⌊(l : ℝ) - ν * (l : ℝ)⌋ ≤ ((k : ℕ) : ℤ) := by
        rw [hk_l]
        exact Int.self_le_toNat _
      exact_mod_cast this
    linarith
  have hR_le_sdiff : R.card + S.card ≤ l :=
    ocsvm_card_properlySeparatedSet_add_supportVector_le h
  have hR_lt : R.card < (k : ℕ) + 1 := by
    have hreal : (R.card : ℝ) < ((k : ℕ) + 1 : ℕ) := by
      push_cast
      have hRS : (R.card : ℝ) + (S.card : ℝ) ≤ (l : ℝ) := by exact_mod_cast hR_le_sdiff
      linarith
    exact_mod_cast hreal
  let prefMap : ℕ → ι := fun r ↦ σ ⟨min (0 + r) (l - 1), by omega⟩
  let prefSet : Finset ι := (Finset.range ((k : ℕ) + 1)).image prefMap
  have hprefSet_card : prefSet.card = (k : ℕ) + 1 := by
    rw [Finset.card_image_of_injOn
        (ocsvm_injOn_comp_clamp_fin Fintype.card_pos σ 0 ((k : ℕ) + 1) (by omega)),
      Finset.card_range]
  have hnot_sub : ¬ prefSet ⊆ R := by
    intro hsub
    have hle := Finset.card_le_card hsub
    rw [hprefSet_card] at hle
    omega
  obtain ⟨i, hi_pref, hi_notR⟩ := Finset.not_subset.1 hnot_sub
  obtain ⟨r, hr_mem, rfl⟩ := Finset.mem_image.1 hi_pref
  rw [Finset.mem_range] at hr_mem
  have hjk : ⟨min (0 + r) (l - 1), by omega⟩ ≤ k := by
    change min (0 + r) (l - 1) ≤ (k : ℕ)
    omega
  have hle_ρ : ⟪wStar, Φ (x (prefMap r))⟫_ℝ ≤ ρStar := by
    rw [mem_ocsvmProperlySeparatedSet_iff, not_lt] at hi_notR
    exact hi_notR
  exact le_trans (hord hjk) hle_ρ

/-- OC-SVM order-statistic lower bound at rank $\lceil i^* \rceil$ (Table 2):
when $i^* = l - \nu l$ is non-integral or satisfies $\nu l < |\mathcal{S}|$, we have
$d(\sigma k) \le \rho^*$ for $(k : \mathbb{N}) + 1 = \lceil i^* \rceil$. -/
theorem ocsvm_descending_ceil_le_rhoStar [Fintype ι] {Φ : X → H} {x : ι → X} {ν : ℝ}
    (hν : 0 < ν)
    {wStar : H} {ξStar : ι → ℝ} {ρStar : ℝ} {αStar βStar : ι → ℝ}
    (h : IsOCSVMKKT Φ x ν wStar ξStar ρStar αStar βStar)
    {σ : Fin (Fintype.card ι) ≃ ι}
    (hord : IsOCSVMDescendingMarginOrder Φ x wStar σ)
    {k : Fin (Fintype.card ι)}
    (hk : (k : ℕ) + 1 = Int.toNat ⌈(Fintype.card ι : ℝ) - ν * (Fintype.card ι : ℝ)⌉)
    (hstrict : (∀ z : ℤ, (Fintype.card ι : ℝ) - ν * (Fintype.card ι : ℝ) ≠ z) ∨
      ν * (Fintype.card ι : ℝ) < ((supportVectorIndexSet αStar).card : ℝ)) :
    ⟪wStar, Φ (x (σ k))⟫_ℝ ≤ ρStar := by
  classical
  have : Nonempty ι := ⟨σ k⟩
  let l : ℕ := Fintype.card ι
  have hk_l : (k : ℕ) + 1 = Int.toNat ⌈(l : ℝ) - ν * (l : ℝ)⌉ := hk
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.2 Fintype.card_pos
  have hnu := (ocsvm_nu_property hν h).2
  let S := supportVectorIndexSet αStar
  let R := ocsvmProperlySeparatedSet Φ x wStar ρStar
  have hS_ge : ν * (l : ℝ) ≤ (S.card : ℝ) := (le_div_iff₀ hl_pos).1 hnu
  let c : ℕ := (k : ℕ) + 1
  have hc_pos : (0 : ℤ) < ⌈(l : ℝ) - ν * (l : ℝ)⌉ := by
    by_contra hle
    push Not at hle
    have h0 : Int.toNat ⌈(l : ℝ) - ν * (l : ℝ)⌉ = 0 := Int.toNat_of_nonpos hle
    omega
  have hc_eq : (c : ℤ) = ⌈(l : ℝ) - ν * (l : ℝ)⌉ := by
    have := Int.toNat_of_nonneg hc_pos.le
    omega
  have hi_le_c : (l : ℝ) - ν * (l : ℝ) ≤ (c : ℝ) := by
    have h1 : ((⌈(l : ℝ) - ν * (l : ℝ)⌉ : ℤ) : ℝ) = (c : ℝ) := by exact_mod_cast hc_eq.symm
    rw [← h1]
    exact Int.le_ceil _
  have hR_le_sdiff : R.card + S.card ≤ l :=
    ocsvm_card_properlySeparatedSet_add_supportVector_le h
  have hR_lt : R.card < c := by
    have hreal : (R.card : ℝ) < (c : ℝ) := by
      have hRS : (R.card : ℝ) + (S.card : ℝ) ≤ (l : ℝ) := by exact_mod_cast hR_le_sdiff
      rcases hstrict with hnonint | hS_strict
      · have hne : (l : ℝ) - ν * (l : ℝ) ≠ (c : ℤ) := hnonint (c : ℤ)
        have hlt_c : (l : ℝ) - ν * (l : ℝ) < (c : ℝ) :=
          lt_of_le_of_ne hi_le_c (by exact_mod_cast hne)
        linarith
      · linarith
    exact_mod_cast hreal
  let prefMap : ℕ → ι := fun r ↦ σ ⟨min (0 + r) (l - 1), by omega⟩
  let prefSet : Finset ι := (Finset.range c).image prefMap
  have hprefSet_card : prefSet.card = c := by
    rw [Finset.card_image_of_injOn
        (ocsvm_injOn_comp_clamp_fin Fintype.card_pos σ 0 c (by omega)),
      Finset.card_range]
  have hnot_sub : ¬ prefSet ⊆ R := by
    intro hsub
    have hle := Finset.card_le_card hsub
    rw [hprefSet_card] at hle
    omega
  obtain ⟨i, hi_pref, hi_notR⟩ := Finset.not_subset.1 hnot_sub
  obtain ⟨r, hr_mem, rfl⟩ := Finset.mem_image.1 hi_pref
  rw [Finset.mem_range] at hr_mem
  have hjk : ⟨min (0 + r) (l - 1), by omega⟩ ≤ k := by
    change min (0 + r) (l - 1) ≤ (k : ℕ)
    omega
  have hle_ρ : ⟪wStar, Φ (x (prefMap r))⟫_ℝ ≤ ρStar := by
    rw [mem_ocsvmProperlySeparatedSet_iff, not_lt] at hi_notR
    exact hi_notR
  exact le_trans (hord hjk) hle_ρ

/-- Computable OC-SVM upper bound
$d_{\mathrm{upper}}(j_{\mathrm{up}}) = \langle \Phi(x_{j_{\mathrm{up}}}), c \rangle +
|r|^{1/2} \|\Phi(x_{j_{\mathrm{up}}})\|$ on $\rho^*$ (Table 2). -/
noncomputable def ocsvmRhoUpper (Φ : X → H) (x : ι → X) (c : H) (r : ℝ) (jUp : ι) : ℝ :=
  ⟪Φ (x jUp), c⟫_ℝ + Real.sqrt |r| * ‖Φ (x jUp)‖

lemma ocsvmRhoUpper_def (Φ : X → H) (x : ι → X) (c : H) (r : ℝ) (jUp : ι) :
    ocsvmRhoUpper Φ x c r jUp = ⟪Φ (x jUp), c⟫_ℝ + Real.sqrt |r| * ‖Φ (x jUp)‖ := by rfl

/-- Computable OC-SVM lower bound
$d_{\mathrm{lower}}(j_{\mathrm{low}}) = \langle \Phi(x_{j_{\mathrm{low}}}), c \rangle -
|r|^{1/2} \|\Phi(x_{j_{\mathrm{low}}})\|$ on $\rho^*$ (Table 2). -/
noncomputable def ocsvmRhoLower (Φ : X → H) (x : ι → X) (c : H) (r : ℝ) (jLow : ι) : ℝ :=
  ⟪Φ (x jLow), c⟫_ℝ - Real.sqrt |r| * ‖Φ (x jLow)‖

lemma ocsvmRhoLower_def (Φ : X → H) (x : ι → X) (c : H) (r : ℝ) (jLow : ι) :
    ocsvmRhoLower Φ x c r jLow = ⟪Φ (x jLow), c⟫_ℝ - Real.sqrt |r| * ‖Φ (x jLow)‖ := by rfl

/-- Computable OC-SVM upper bound on $\rho^*$ (Table 2): if $\|w^* - c\|^2 \le r$ and
$(k : \mathbb{N}) + 1 = \lfloor l - \nu l \rfloor$, then
$\rho^* \le d_{\mathrm{upper}}(c, r, \sigma k)$. -/
theorem ocsvm_rhoStar_le_ocsvmRhoUpper [Fintype ι] {Φ : X → H} {x : ι → X} {ν : ℝ}
    (hν : 0 < ν)
    {wStar c : H} {ξStar : ι → ℝ} {ρStar r : ℝ} {αStar βStar : ι → ℝ}
    (h : IsOCSVMKKT Φ x ν wStar ξStar ρStar αStar βStar)
    (hw : ‖wStar - c‖ ^ 2 ≤ r)
    {σ : Fin (Fintype.card ι) ≃ ι}
    (hord : IsOCSVMDescendingMarginOrder Φ x wStar σ)
    {k : Fin (Fintype.card ι)}
    (hk : (k : ℕ) + 1 = Int.toNat ⌊(Fintype.card ι : ℝ) - ν * (Fintype.card ι : ℝ)⌋) :
    ρStar ≤ ocsvmRhoUpper Φ x c r (σ k) := by
  have h1 := ocsvm_rhoStar_le_descending_floor hν h hord hk
  have h2 := (inner_bounds_of_sq_norm_sub_le hw (Φ (x (σ k)))).2
  rw [ocsvmRhoUpper_def]
  exact le_trans h1 h2

/-- Computable OC-SVM unconditional lower bound on $\rho^*$ at rank
$\lfloor l - \nu l \rfloor + 1$: if $\|w^* - c\|^2 \le r$ and
$(k : \mathbb{N}) = \lfloor l - \nu l \rfloor$, then
$d_{\mathrm{lower}}(c, r, \sigma k) \le \rho^*$. -/
theorem ocsvmRhoLower_le_rhoStar [Fintype ι] {Φ : X → H} {x : ι → X} {ν : ℝ}
    (hν : 0 < ν)
    {wStar c : H} {ξStar : ι → ℝ} {ρStar r : ℝ} {αStar βStar : ι → ℝ}
    (h : IsOCSVMKKT Φ x ν wStar ξStar ρStar αStar βStar)
    (hw : ‖wStar - c‖ ^ 2 ≤ r)
    {σ : Fin (Fintype.card ι) ≃ ι}
    (hord : IsOCSVMDescendingMarginOrder Φ x wStar σ)
    {k : Fin (Fintype.card ι)}
    (hk : (k : ℕ) = Int.toNat ⌊(Fintype.card ι : ℝ) - ν * (Fintype.card ι : ℝ)⌋) :
    ocsvmRhoLower Φ x c r (σ k) ≤ ρStar := by
  have h1 := ocsvm_descending_succ_floor_le_rhoStar hν h hord hk
  have h2 := (inner_bounds_of_sq_norm_sub_le hw (Φ (x (σ k)))).1
  rw [ocsvmRhoLower_def]
  exact le_trans h2 h1

/-- Computable OC-SVM guarded lower bound on $\rho^*$ at rank $\lceil l - \nu l \rceil$ (Table 2):
if $\|w^* - c\|^2 \le r$, $(k : \mathbb{N}) + 1 = \lceil l - \nu l \rceil$, and either
$l - \nu l \notin \mathbb{Z}$ or $\nu l < |\mathcal{S}|$, then
$d_{\mathrm{lower}}(c, r, \sigma k) \le \rho^*$. -/
theorem ocsvmRhoLower_le_rhoStar_ceil [Fintype ι] {Φ : X → H} {x : ι → X} {ν : ℝ}
    (hν : 0 < ν)
    {wStar c : H} {ξStar : ι → ℝ} {ρStar r : ℝ} {αStar βStar : ι → ℝ}
    (h : IsOCSVMKKT Φ x ν wStar ξStar ρStar αStar βStar)
    (hw : ‖wStar - c‖ ^ 2 ≤ r)
    {σ : Fin (Fintype.card ι) ≃ ι}
    (hord : IsOCSVMDescendingMarginOrder Φ x wStar σ)
    {k : Fin (Fintype.card ι)}
    (hk : (k : ℕ) + 1 = Int.toNat ⌈(Fintype.card ι : ℝ) - ν * (Fintype.card ι : ℝ)⌉)
    (hstrict : (∀ z : ℤ, (Fintype.card ι : ℝ) - ν * (Fintype.card ι : ℝ) ≠ z) ∨
      ν * (Fintype.card ι : ℝ) < ((supportVectorIndexSet αStar).card : ℝ)) :
    ocsvmRhoLower Φ x c r (σ k) ≤ ρStar := by
  have h1 := ocsvm_descending_ceil_le_rhoStar hν h hord hk hstrict
  have h2 := (inner_bounds_of_sq_norm_sub_le hw (Φ (x (σ k)))).1
  rw [ocsvmRhoLower_def]
  exact le_trans h2 h1

/-- Table 2 SRBO-OC-SVM screening rule for $\alpha_i^1 = 0$ instantiated with the explicit
computable order-statistic bound `ocsvmRhoUpper` at 1-based rank
$\lfloor l - \nu_1 l \rfloor$. -/
theorem srbo_ocSVM_screen_zero_computable [Fintype ι] {Φ : X → H} {x : ι → X} {ν₀ ν₁ : ℝ}
    (hν₀ : 0 < ν₀) (hν : ν₀ ≤ ν₁)
    {α₀ δ : ι → ℝ} (hopt₀ : IsOCSVMDualOpt Φ x ν₀ α₀)
    {w₁ : H} {ξ₁ : ι → ℝ} {ρ₁Star : ℝ} {α₁ β₁ : ι → ℝ}
    (hKKT₁ : IsOCSVMKKT Φ x ν₁ w₁ ξ₁ ρ₁Star α₁ β₁)
    (hδ : α₀ + δ ∈ ocSVMDualFeasibleSet ι ν₁)
    {σ : Fin (Fintype.card ι) ≃ ι}
    (hord : IsOCSVMDescendingMarginOrder Φ x w₁ σ)
    {kUp : Fin (Fintype.card ι)}
    (hkUp : (kUp : ℕ) + 1 = Int.toNat ⌊(Fintype.card ι : ℝ) - ν₁ * (Fintype.card ι : ℝ)⌋)
    {i : ι}
    (hscreen :
      let w₀ := ocSVMPrimalWeight Φ x α₀
      let c := w₀ + (1 / 2 : ℝ) • ocSVMPrimalWeight Φ x δ
      let r := ‖c‖ ^ 2 - ‖w₀‖ ^ 2
      ocsvmRhoUpper Φ x c r (σ kUp) < ⟪Φ (x i), c⟫_ℝ - Real.sqrt |r| * ‖Φ (x i)‖) :
    α₁ i = 0 := by
  dsimp only at hscreen
  have hreg := ocsvm_mem_srboWeightRegion_of_kkt hν₀ hν hopt₀ hKKT₁ hδ
  have hρ := ocsvm_rhoStar_le_ocsvmRhoUpper (lt_of_lt_of_le hν₀ hν) hKKT₁ hreg hord hkUp
  exact srbo_ocSVM_screen_zero hν₀ hν hopt₀ hKKT₁ hδ hρ hscreen

/-- Table 2 SRBO-OC-SVM screening rule for $\alpha_j^1 = \frac{1}{\nu_1 l}$ instantiated with
the explicit computable order-statistic bound `ocsvmRhoLower` at the corrected unconditional
1-based rank $\lfloor l - \nu_1 l \rfloor + 1$. -/
theorem srbo_ocSVM_screen_upper_computable [Fintype ι] {Φ : X → H} {x : ι → X} {ν₀ ν₁ : ℝ}
    (hν₀ : 0 < ν₀) (hν : ν₀ ≤ ν₁)
    {α₀ δ : ι → ℝ} (hopt₀ : IsOCSVMDualOpt Φ x ν₀ α₀)
    {w₁ : H} {ξ₁ : ι → ℝ} {ρ₁Star : ℝ} {α₁ β₁ : ι → ℝ}
    (hKKT₁ : IsOCSVMKKT Φ x ν₁ w₁ ξ₁ ρ₁Star α₁ β₁)
    (hδ : α₀ + δ ∈ ocSVMDualFeasibleSet ι ν₁)
    {σ : Fin (Fintype.card ι) ≃ ι}
    (hord : IsOCSVMDescendingMarginOrder Φ x w₁ σ)
    {kLow : Fin (Fintype.card ι)}
    (hkLow : (kLow : ℕ) = Int.toNat ⌊(Fintype.card ι : ℝ) - ν₁ * (Fintype.card ι : ℝ)⌋)
    {j : ι}
    (hscreen :
      let w₀ := ocSVMPrimalWeight Φ x α₀
      let c := w₀ + (1 / 2 : ℝ) • ocSVMPrimalWeight Φ x δ
      let r := ‖c‖ ^ 2 - ‖w₀‖ ^ 2
      ⟪Φ (x j), c⟫_ℝ + Real.sqrt |r| * ‖Φ (x j)‖ < ocsvmRhoLower Φ x c r (σ kLow)) :
    α₁ j = 1 / (ν₁ * (Fintype.card ι : ℝ)) := by
  dsimp only at hscreen
  have hreg := ocsvm_mem_srboWeightRegion_of_kkt hν₀ hν hopt₀ hKKT₁ hδ
  have hρ := ocsvmRhoLower_le_rhoStar (lt_of_lt_of_le hν₀ hν) hKKT₁ hreg hord hkLow
  exact srbo_ocSVM_screen_upper hν₀ hν hopt₀ hKKT₁ hδ hρ hscreen

/-- Table 2 SRBO-OC-SVM screening rule for $\alpha_j^1 = \frac{1}{\nu_1 l}$ instantiated with
`ocsvmRhoLower` at rank $\lceil l - \nu_1 l \rceil$ under non-integrality or strict support
cardinality $\nu_1 l < |\mathcal{S}|$. -/
theorem srbo_ocSVM_screen_upper_computable_ceil [Fintype ι] {Φ : X → H} {x : ι → X} {ν₀ ν₁ : ℝ}
    (hν₀ : 0 < ν₀) (hν : ν₀ ≤ ν₁)
    {α₀ δ : ι → ℝ} (hopt₀ : IsOCSVMDualOpt Φ x ν₀ α₀)
    {w₁ : H} {ξ₁ : ι → ℝ} {ρ₁Star : ℝ} {α₁ β₁ : ι → ℝ}
    (hKKT₁ : IsOCSVMKKT Φ x ν₁ w₁ ξ₁ ρ₁Star α₁ β₁)
    (hδ : α₀ + δ ∈ ocSVMDualFeasibleSet ι ν₁)
    {σ : Fin (Fintype.card ι) ≃ ι}
    (hord : IsOCSVMDescendingMarginOrder Φ x w₁ σ)
    {kLow : Fin (Fintype.card ι)}
    (hkLow : (kLow : ℕ) + 1 = Int.toNat ⌈(Fintype.card ι : ℝ) - ν₁ * (Fintype.card ι : ℝ)⌉)
    (hstrict : (∀ z : ℤ, (Fintype.card ι : ℝ) - ν₁ * (Fintype.card ι : ℝ) ≠ z) ∨
      ν₁ * (Fintype.card ι : ℝ) < ((supportVectorIndexSet α₁).card : ℝ))
    {j : ι}
    (hscreen :
      let w₀ := ocSVMPrimalWeight Φ x α₀
      let c := w₀ + (1 / 2 : ℝ) • ocSVMPrimalWeight Φ x δ
      let r := ‖c‖ ^ 2 - ‖w₀‖ ^ 2
      ⟪Φ (x j), c⟫_ℝ + Real.sqrt |r| * ‖Φ (x j)‖ < ocsvmRhoLower Φ x c r (σ kLow)) :
    α₁ j = 1 / (ν₁ * (Fintype.card ι : ℝ)) := by
  dsimp only at hscreen
  have hreg := ocsvm_mem_srboWeightRegion_of_kkt hν₀ hν hopt₀ hKKT₁ hδ
  have hρ :=
    ocsvmRhoLower_le_rhoStar_ceil (lt_of_lt_of_le hν₀ hν) hKKT₁ hreg hord hkLow hstrict
  exact srbo_ocSVM_screen_upper hν₀ hν hopt₀ hKKT₁ hδ hρ hscreen

/-- Integer-boundary counterexample for Table 2's OC-SVM bound $d_{\mathrm{lower}}(\lceil l -
\nu l \rceil) \le \rho^*$: on $\iota = \mathrm{Fin}\ 2$, $H = \mathbb{R}$, with
$\Phi(x_0) = 2$, $\Phi(x_1) = 1$, $\nu = 1/2$, and $\delta = 0$, we have $r = 0$,
$\rho^* = 1$, $i^* = 1 \in \mathbb{Z}$, and
$d_{\mathrm{lower}}(\lceil i^* \rceil) = 2 > 1 = \rho^*$. -/
theorem exists_ocsvm_rhoBound_integer_boundary_counterexample :
    ∃ (Φ : ℝ → ℝ) (x : Fin 2 → ℝ) (ν : ℝ)
      (wStar : ℝ) (ξStar : Fin 2 → ℝ) (ρStar : ℝ) (αStar βStar : Fin 2 → ℝ)
      (δ : Fin 2 → ℝ) (σ : Fin (Fintype.card (Fin 2)) ≃ Fin 2)
      (k : Fin (Fintype.card (Fin 2))),
      0 < ν ∧
      IsOCSVMKKT Φ x ν wStar ξStar ρStar αStar βStar ∧
      αStar + δ ∈ ocSVMDualFeasibleSet (Fin 2) ν ∧
      let c := wStar + (1 / 2 : ℝ) • ocSVMPrimalWeight Φ x δ
      let r := ‖c‖ ^ 2 - ‖wStar‖ ^ 2
      r = 0 ∧
      ‖wStar - c‖ ^ 2 ≤ r ∧
      IsOCSVMDescendingMarginOrder Φ x wStar σ ∧
      (k : ℕ) + 1 = Int.toNat ⌈(Fintype.card (Fin 2) : ℝ) - ν * (Fintype.card (Fin 2) : ℝ)⌉ ∧
      ρStar < ocsvmRhoLower Φ x c r (σ k) := by
  let σ : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := Equiv.refl (Fin (Fintype.card (Fin 2)))
  have hσ0 : σ ⟨0, by decide⟩ = 0 := rfl
  have hσ1 : σ ⟨1, by decide⟩ = 1 := rfl
  refine ⟨id, ![2, 1], 1 / 2, 1, ![0, 0], 1, ![0, 1], ![1, 0], ![0, 0], σ, 0,
    by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine
      { stationarity_w := by
          simp [ocSVMPrimalWeight_def, Fin.sum_univ_two]
        stationarity_ρ := by simp [Fin.sum_univ_two]
        stationarity_ξ := fun i ↦ by fin_cases i <;> norm_num
        primal_feas := ⟨fun i ↦ by fin_cases i <;> norm_num,
          fun i ↦ by fin_cases i <;> norm_num⟩
        alpha_nonneg := fun i ↦ by fin_cases i <;> norm_num
        beta_nonneg := fun i ↦ by fin_cases i <;> norm_num
        comp_margin := fun i ↦ by fin_cases i <;> simp
        comp_ξ := fun i ↦ by fin_cases i <;> simp }
  · refine ⟨by simp [Fin.sum_univ_two], fun i ↦ ?_⟩
    fin_cases i <;> norm_num
  · simp [ocSVMPrimalWeight_def, Fin.sum_univ_two]
  · simp [ocSVMPrimalWeight_def, Fin.sum_univ_two]
  · intro k₁ k₂ hle
    fin_cases k₁ <;> fin_cases k₂
    · exact le_rfl
    · dsimp only; rw [hσ0, hσ1]; norm_num
    · exact absurd hle (by decide)
    · exact le_rfl
  · norm_num
  · rw [show (0 : Fin (Fintype.card (Fin 2))) = ⟨0, by decide⟩ from rfl, hσ0]
    simp [ocsvmRhoLower_def, ocSVMPrimalWeight_def, Fin.sum_univ_two]

end SRBOOneClassSVM

section JointNonVacuity

/-- Concrete 2-sample non-vacuity witness on `ι = Fin 2`, `H = ℝ` demonstrating simultaneous
satisfiability of KKT optimality at $\nu_0 = 1/4$ and $\nu_1 = 1/2$, feasible increment
$\delta = [0, 1/4]$, membership $w_1 \in \{w \mid \|w - c\|^2 \le r\}$, valid order-statistic
bounds $\rho_{\mathrm{lower}} \le \rho_1^* \le \rho_{\mathrm{upper}}$, and active safe screening
of sample `0` ($\alpha_0^1 = 0$) while sample `1` remains a support vector
($\alpha_1^1 = 1/2 \ne 0$). -/
theorem exists_nonvacuous_srbo_nuSVM_witness :
    ∃ (Φ : ℝ → ℝ) (x : Fin 2 → ℝ) (y : Fin 2 → ℝ) (ν₀ ν₁ : ℝ)
      (w₀ : ℝ) (ξ₀ : Fin 2 → ℝ) (ρ₀Star : ℝ) (α₀ β₀ : Fin 2 → ℝ) (γ₀ : ℝ)
      (w₁ : ℝ) (ξ₁ : Fin 2 → ℝ) (ρ₁Star : ℝ) (α₁ β₁ : Fin 2 → ℝ) (γ₁ : ℝ)
      (δ : Fin 2 → ℝ) (c : ℝ) (r ρLower ρUpper : ℝ),
      0 < ν₀ ∧ ν₀ < ν₁ ∧ ν₁ < 1 ∧
      IsNuSVMKKT Φ x y ν₀ w₀ ξ₀ ρ₀Star α₀ β₀ γ₀ ∧
      IsNuSVMKKT Φ x y ν₁ w₁ ξ₁ ρ₁Star α₁ β₁ γ₁ ∧
      α₀ + δ ∈ nuSVMDualFeasibleSet (Fin 2) ν₁ ∧
      c = w₀ + (1 / 2 : ℝ) • nuSVMPrimalWeight Φ x y δ ∧
      r = ‖c‖ ^ 2 - ‖w₀‖ ^ 2 ∧
      ‖w₁ - c‖ ^ 2 ≤ r ∧
      ρLower ≤ ρ₁Star ∧ ρ₁Star ≤ ρUpper ∧
      y 0 * ⟪c, Φ (x 0)⟫_ℝ - Real.sqrt |r| * ‖y 0 • Φ (x 0)‖ > ρUpper ∧
      α₁ 0 = 0 ∧
      α₁ 1 ≠ 0 := by
  refine ⟨id, ![10, 1], ![1, 1], 1 / 4, 1 / 2,
    1 / 4, ![0, 0], 1 / 4, ![0, 1 / 4], ![1 / 2, 1 / 4], 0,
    1 / 2, ![0, 0], 1 / 2, ![0, 1 / 2], ![1 / 2, 0], 0,
    ![0, 1 / 4], 3 / 8, 5 / 64, 3 / 8 - Real.sqrt (5 / 64), 3 / 8 + Real.sqrt (5 / 64), ?_⟩
  have hsqrt_eq : Real.sqrt (5 / 64) = Real.sqrt 5 / 8 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5)]
    have h64 : Real.sqrt 64 = 8 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    rw [h64]
  have hsqrt5_gt : (2 : ℝ) < Real.sqrt 5 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt5_lt : Real.sqrt 5 < 9 / 4 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine
      { stationarity_w := by
          simp [nuSVMPrimalWeight_def, signedFeature_def, Fin.sum_univ_two]
        stationarity_ρ := by simp [Fin.sum_univ_two]
        stationarity_ξ := fun i ↦ by fin_cases i <;> simp; norm_num
        primal_feas := ⟨fun i ↦ by fin_cases i <;> simp,
          by norm_num, fun i ↦ by fin_cases i <;> simp⟩
        alpha_nonneg := fun i ↦ by fin_cases i <;> simp
        beta_nonneg := fun i ↦ by fin_cases i <;> simp
        gamma_nonneg := le_rfl
        comp_ρ := by norm_num
        comp_margin := fun i ↦ by fin_cases i <;> simp
        comp_ξ := fun i ↦ by fin_cases i <;> simp }
  · refine
      { stationarity_w := by
          simp [nuSVMPrimalWeight_def, signedFeature_def, Fin.sum_univ_two]
        stationarity_ρ := by simp [Fin.sum_univ_two]
        stationarity_ξ := fun i ↦ by fin_cases i <;> simp
        primal_feas := ⟨fun i ↦ by fin_cases i <;> simp,
          by norm_num, fun i ↦ by fin_cases i <;> simp⟩
        alpha_nonneg := fun i ↦ by fin_cases i <;> simp
        beta_nonneg := fun i ↦ by fin_cases i <;> simp
        gamma_nonneg := le_rfl
        comp_ρ := by norm_num
        comp_margin := fun i ↦ by fin_cases i <;> simp
        comp_ξ := fun i ↦ by fin_cases i <;> simp }
  · simp only [mem_nuSVMDualFeasibleSet_iff, isNuSVMDualFeasible_iff, Pi.add_apply,
      Fin.sum_univ_two, Fintype.card_fin]
    refine ⟨by simp; norm_num, fun i ↦ by fin_cases i <;> simp; norm_num⟩
  · simp [nuSVMPrimalWeight_def, signedFeature_def, Fin.sum_univ_two]
    norm_num
  · norm_num
  · norm_num
  · linarith
  · linarith
  · simp only [Matrix.cons_val_zero, id_eq, RCLike.inner_apply, conj_trivial, smul_eq_mul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 64)]
    rw [hsqrt_eq]
    norm_num
    linarith
  · simp
  · simp

end JointNonVacuity

end Papers.arxiv_2403_01769
