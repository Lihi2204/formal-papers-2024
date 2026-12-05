module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Fürnsinn, Christian Ebenbauer, and
   Bahman Gharesifard, "Flexible-step MPC for Switched Linear Systems with No Quadratic Common
   Lyapunov Function", arXiv:2404.07870v2, https://arxiv.org/abs/2404.07870v2 (2025). Original
   paper copyright (c) 2024-2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Instances.Matrix

/-!
# Flexible-Step MPC: Preliminaries and Generalized DCLF Definitions

This module formalizes Sections 1.1 and 2 of Annika Fürnsinn, Christian Ebenbauer, and Bahman
Gharesifard, *Flexible-step MPC for Switched Linear Systems with No Quadratic Common Lyapunov
Function* (`arXiv:2404.07870v2`), building on `Dynamics.stateRollout` from
`PaperLib.Optimization.Control.StateRollout`. Following Definition 2.1 ("For $x \in X$"),
control-existence quantifiers over feasible sets $\mathbf{U}_{[0:m-1]}(x^0)$ in the $q = 0$
generalized DCLF condition are scoped to $x_0 \in X$ (coinciding with $x_0 \in \mathbb{R}^n$ when
$X = \mathbb{R}^n$), and division by `m` and subsequence slicing carry explicit positivity and
horizon bounds (`0 < m`, `q + m ≤ N`, `Np ≤ N`).

## Main declarations

- **Preliminaries**: `Papers.arxiv_2404_07870.IsPosDefFun`,
  `Papers.arxiv_2404_07870.IsRadiallyUnbounded`, `Papers.arxiv_2404_07870.vecMatNormSq`,
  `Papers.arxiv_2404_07870.vecMatNorm`, `Papers.arxiv_2404_07870.isRadiallyUnbounded_vecMat_iff`,
  `Papers.arxiv_2404_07870.isRadiallyUnbounded_vec_iff` (with `_def`, `_iff`/`_apply`,
  nonnegativity, and zero characterizations).
- **Control matrices and rollouts**: `Papers.arxiv_2404_07870.controlMatCol`,
  `Papers.arxiv_2404_07870.controlMatSubseq`, `Papers.arxiv_2404_07870.controlMatRollout`,
  `Papers.arxiv_2404_07870.controlMatRollout_congr`,
  `Papers.arxiv_2404_07870.controlMatRollout_subseq_eq`.
- **Feasible controls**: `Papers.arxiv_2404_07870.feasibleControls`,
  `Papers.arxiv_2404_07870.feasibleControls_univ`,
  `Papers.arxiv_2404_07870.controlMatSubseq_mem_feasibleControls`,
  `Papers.arxiv_2404_07870.IsFeasibleInfiniteControl`,
  `Papers.arxiv_2404_07870.isFeasibleInfiniteControl_univ`,
  `Papers.arxiv_2404_07870.isFeasibleInfiniteControl_prefix_mem_feasibleControls`.
- **Regularity, ADC weights, and generalized DCLFs**:
  `Papers.arxiv_2404_07870.IsContinuousOriginDynamics`,
  `Papers.arxiv_2404_07870.isContinuousOriginDynamics_linear`,
  `Papers.arxiv_2404_07870.IsADCWeightVec`, `Papers.arxiv_2404_07870.IsGeneralizedDCLFZero`,
  `Papers.arxiv_2404_07870.isGeneralizedDCLFZero_univ_iff`,
  `Papers.arxiv_2404_07870.IsGeneralizedDCLFPos`, `Papers.arxiv_2404_07870.IsGeneralizedDCLF`,
  `Papers.arxiv_2404_07870.HasGeneralizedDCLF`.
- **Flexible-step MPC and Algorithm 1**: `Papers.arxiv_2404_07870.mpcHorizonCost`,
  `Papers.arxiv_2404_07870.mpcHorizonCost_nonneg`, `Papers.arxiv_2404_07870.IsMPCFeasible`,
  `Papers.arxiv_2404_07870.isMPCFeasible_iff_of_le`,
  `Papers.arxiv_2404_07870.exists_descentIndex_of_adc`,
  `Papers.arxiv_2404_07870.exists_mpcFeasible_of_isGeneralizedDCLFZero`.
- **Non-vacuity and sharpness witnesses**:
  `Papers.arxiv_2404_07870.witness_isGeneralizedDCLFZero`,
  `Papers.arxiv_2404_07870.witness_hasGeneralizedDCLF`,
  `Papers.arxiv_2404_07870.witness_isMPCFeasible`,
  `Papers.arxiv_2404_07870.witness_isGeneralizedDCLFPos`,
  `Papers.arxiv_2404_07870.witness_mpcHorizonCost`,
  `Papers.arxiv_2404_07870.exists_not_descentIndex_without_weight_sum_ge`.

## Source correspondence

- Specification file: `main.tex` (`arXiv:2404.07870v2`).
- Section 1.1: `Papers.arxiv_2404_07870.IsPosDefFun`,
  `Papers.arxiv_2404_07870.IsRadiallyUnbounded`, `Papers.arxiv_2404_07870.vecMatNormSq`,
  `Papers.arxiv_2404_07870.vecMatNorm`, `Papers.arxiv_2404_07870.isRadiallyUnbounded_vecMat_iff`,
  `Papers.arxiv_2404_07870.isRadiallyUnbounded_vec_iff`, `Papers.arxiv_2404_07870.controlMatCol`,
  `Papers.arxiv_2404_07870.controlMatSubseq`.
- Section 2:
  - Equation (1): `Papers.arxiv_2404_07870.controlMatRollout`,
    `Papers.arxiv_2404_07870.IsContinuousOriginDynamics`.
  - Definition 2.1 (Equation (2)): `Papers.arxiv_2404_07870.feasibleControls`,
    `Papers.arxiv_2404_07870.IsFeasibleInfiniteControl`,
    `Papers.arxiv_2404_07870.controlMatSubseq_mem_feasibleControls`.
  - Definition 2.2 (Equations (3)–(6)): `Papers.arxiv_2404_07870.IsADCWeightVec`,
    `Papers.arxiv_2404_07870.IsGeneralizedDCLFZero` (scoping feasible control existence in ii) to
    `x₀ ∈ X` per Definition 2.1), `Papers.arxiv_2404_07870.IsGeneralizedDCLFPos`,
    `Papers.arxiv_2404_07870.IsGeneralizedDCLF`, `Papers.arxiv_2404_07870.HasGeneralizedDCLF`.
  - Optimal Control Problem (7): `Papers.arxiv_2404_07870.mpcHorizonCost`,
    `Papers.arxiv_2404_07870.IsMPCFeasible`,
    `Papers.arxiv_2404_07870.exists_mpcFeasible_of_isGeneralizedDCLFZero`.
  - Algorithm 1 (Step 4): `Papers.arxiv_2404_07870.exists_descentIndex_of_adc`.
-/

@[expose] public section

namespace Papers.arxiv_2404_07870

open scoped Matrix
open PaperLib

/-! ### Section 1.1: Positive definiteness, radial unboundedness, and Euclidean product norm -/

section Preliminaries

/-- A real-valued function `V : E → ℝ` on a pointed space is positive definite if `V 0 = 0` and
`0 < V z` for all `z ≠ 0`. -/
def IsPosDefFun {E : Type*} [Zero E] (V : E → ℝ) : Prop := V 0 = 0 ∧ ∀ z ≠ 0, 0 < V z

/-- Definitional equality for `IsPosDefFun`. -/
theorem isPosDefFun_def {E : Type*} [Zero E] (V : E → ℝ) :
    IsPosDefFun V = (V 0 = 0 ∧ ∀ z ≠ 0, 0 < V z) := rfl

/-- Characterization of `IsPosDefFun`. -/
@[simp, grind =]
lemma isPosDefFun_iff {E : Type*} [Zero E] {V : E → ℝ} :
    IsPosDefFun V ↔ V 0 = 0 ∧ ∀ z ≠ 0, 0 < V z := Iff.rfl

/-- Evaluation at zero for a positive definite function. -/
theorem IsPosDefFun.zero {E : Type*} [Zero E] {V : E → ℝ} (hV : IsPosDefFun V) : V 0 = 0 := hV.1

/-- Strict positivity away from zero for a positive definite function. -/
theorem IsPosDefFun.pos {E : Type*} [Zero E] {V : E → ℝ} (hV : IsPosDefFun V) {z : E}
    (hz : z ≠ 0) : 0 < V z := hV.2 z hz

/-- Nonnegativity everywhere for a positive definite function. -/
theorem IsPosDefFun.nonneg {E : Type*} [Zero E] {V : E → ℝ} (hV : IsPosDefFun V) (z : E) :
    0 ≤ V z := by
  by_cases hz : z = 0
  · rw [hz, hV.1]
  · exact (hV.2 z hz).le

/-- Zero-level characterization `V z = 0 ↔ z = 0` for a positive definite function. -/
theorem IsPosDefFun.eq_zero_iff {E : Type*} [Zero E] {V : E → ℝ} (hV : IsPosDefFun V) {z : E} :
    V z = 0 ↔ z = 0 :=
  ⟨fun hz ↦ by by_contra hne; exact (hV.2 z hne).ne' hz, fun h ↦ h ▸ hV.1⟩

/-- A real-valued function `α : E → ℝ` is radially unbounded if `α x → ∞` along
`Filter.cocompact E`. -/
def IsRadiallyUnbounded {E : Type*} [TopologicalSpace E] (α : E → ℝ) : Prop :=
  Filter.Tendsto α (Filter.cocompact E) Filter.atTop

/-- Definitional equality for `IsRadiallyUnbounded`. -/
theorem isRadiallyUnbounded_def {E : Type*} [TopologicalSpace E] (α : E → ℝ) :
    IsRadiallyUnbounded α = Filter.Tendsto α (Filter.cocompact E) Filter.atTop := rfl

/-- Characterization of `IsRadiallyUnbounded`. -/
@[simp, grind =]
lemma isRadiallyUnbounded_iff {E : Type*} [TopologicalSpace E] {α : E → ℝ} :
    IsRadiallyUnbounded α ↔ Filter.Tendsto α (Filter.cocompact E) Filter.atTop := Iff.rfl

/-- Squared Euclidean norm on `(Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ`, summing the squared
coordinates of the state vector and the Frobenius square of the control matrix. -/
def vecMatNormSq {n p q : ℕ} (z : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  (z.1 ⬝ᵥ z.1) + ∑ i : Fin p, ∑ j : Fin q, (z.2 i j) ^ 2

/-- Definitional equality for `vecMatNormSq`. -/
theorem vecMatNormSq_def {n p q : ℕ} :
    (vecMatNormSq : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ → ℝ) =
      fun z ↦ (z.1 ⬝ᵥ z.1) + ∑ i : Fin p, ∑ j : Fin q, (z.2 i j) ^ 2 := rfl

/-- Pointwise evaluation of `vecMatNormSq`. -/
@[simp, grind =]
lemma vecMatNormSq_apply {n p q : ℕ} (z : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ) :
    vecMatNormSq z = (z.1 ⬝ᵥ z.1) + ∑ i : Fin p, ∑ j : Fin q, (z.2 i j) ^ 2 := rfl

/-- Nonnegativity of `vecMatNormSq`. -/
theorem vecMatNormSq_nonneg {n p q : ℕ} (z : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ) :
    0 ≤ vecMatNormSq z := by
  rw [vecMatNormSq_apply]
  exact add_nonneg (by simpa [dotProduct, sq] using Finset.sum_nonneg fun i _ ↦ sq_nonneg (z.1 i))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Value of `vecMatNormSq` at zero. -/
theorem vecMatNormSq_zero {n p q : ℕ} :
    vecMatNormSq (0 : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ) = 0 := by simp

/-- Vanishing characterization for `vecMatNormSq`. -/
theorem vecMatNormSq_eq_zero_iff {n p q : ℕ} (z : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ) :
    vecMatNormSq z = 0 ↔ z = 0 := by
  refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ vecMatNormSq_zero⟩
  rw [vecMatNormSq_apply] at hz
  have hdot_nn : 0 ≤ z.1 ⬝ᵥ z.1 := by
    simpa [dotProduct, sq] using Finset.sum_nonneg fun i _ ↦ sq_nonneg (z.1 i)
  have hmat_nn : 0 ≤ ∑ i : Fin p, ∑ j : Fin q, (z.2 i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdot_zero : ∑ k : Fin n, (z.1 k) ^ 2 = 0 := by
    simpa [dotProduct, sq] using (by linarith : z.1 ⬝ᵥ z.1 = 0)
  have hmat_zero : ∑ i : Fin p, ∑ j : Fin q, (z.2 i j) ^ 2 = 0 := by linarith
  refine Prod.ext (funext fun i ↦ sq_eq_zero_iff.mp ?_) (Matrix.ext fun i j ↦ sq_eq_zero_iff.mp ?_)
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (z.1 k)).mp hdot_zero i
      (Finset.mem_univ i)
  · have hi : ∑ k : Fin q, (z.2 i k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
        sq_nonneg (z.2 a b)).mp hmat_zero i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (z.2 i k)).mp hi j
      (Finset.mem_univ j)

/-- Euclidean norm on `(Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ`, defined as
`√(vecMatNormSq z)`. -/
noncomputable def vecMatNorm {n p q : ℕ} (z : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  √(vecMatNormSq z)

/-- Definitional equality for `vecMatNorm`. -/
theorem vecMatNorm_def {n p q : ℕ} :
    (vecMatNorm : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ → ℝ) = fun z ↦ √(vecMatNormSq z) := rfl

/-- Pointwise evaluation of `vecMatNorm`. -/
@[simp, grind =]
lemma vecMatNorm_apply {n p q : ℕ} (z : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ) :
    vecMatNorm z = √(vecMatNormSq z) := rfl

/-- Nonnegativity of `vecMatNorm`. -/
theorem vecMatNorm_nonneg {n p q : ℕ} (z : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ) :
    0 ≤ vecMatNorm z := Real.sqrt_nonneg _

/-- Value of `vecMatNorm` at zero. -/
theorem vecMatNorm_zero {n p q : ℕ} :
    vecMatNorm (0 : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ) = 0 := by simp

/-- Squaring `vecMatNorm` recovers `vecMatNormSq`. -/
theorem sq_vecMatNorm {n p q : ℕ} (z : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ) :
    (vecMatNorm z) ^ 2 = vecMatNormSq z := Real.sq_sqrt (vecMatNormSq_nonneg z)

/-- Vanishing characterization for `vecMatNorm`. -/
theorem vecMatNorm_eq_zero_iff {n p q : ℕ} (z : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ) :
    vecMatNorm z = 0 ↔ z = 0 := by
  rw [vecMatNorm_apply, Real.sqrt_eq_zero (vecMatNormSq_nonneg z), vecMatNormSq_eq_zero_iff]

private lemma continuous_vecMatNorm {n p q : ℕ} :
    Continuous (vecMatNorm : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ → ℝ) := by
  simp only [vecMatNorm_def, vecMatNormSq_def]; fun_prop

private lemma coord_abs_le_vecMatNorm {n p q : ℕ} (z : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ) :
    (∀ i : Fin n, |z.1 i| ≤ vecMatNorm z) ∧
      (∀ (i : Fin p) (j : Fin q), |z.2 i j| ≤ vecMatNorm z) := by
  have hsq : ∀ a b : ℝ, 0 ≤ b → a ^ 2 ≤ b ^ 2 → |a| ≤ b := fun a b hb hab ↦ by
    nlinarith [sq_abs a, abs_nonneg a]
  refine ⟨fun i ↦ hsq _ _ (vecMatNorm_nonneg z) ?_, fun i j ↦ hsq _ _ (vecMatNorm_nonneg z) ?_⟩
  · rw [sq_vecMatNorm, vecMatNormSq_apply]
    have hi : (z.1 i) ^ 2 ≤ z.1 ⬝ᵥ z.1 := by
      simpa [dotProduct, sq] using Finset.single_le_sum (fun k _ ↦ sq_nonneg (z.1 k))
        (Finset.mem_univ i)
    have hmat : 0 ≤ ∑ r : Fin p, ∑ c : Fin q, (z.2 r c) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  · rw [sq_vecMatNorm, vecMatNormSq_apply]
    have hdot : 0 ≤ z.1 ⬝ᵥ z.1 := by
      simpa [dotProduct, sq] using Finset.sum_nonneg fun k _ ↦ sq_nonneg (z.1 k)
    have hj : (z.2 i j) ^ 2 ≤ ∑ c : Fin q, (z.2 i c) ^ 2 :=
      Finset.single_le_sum (fun c _ ↦ sq_nonneg (z.2 i c)) (Finset.mem_univ j)
    have hij : ∑ c : Fin q, (z.2 i c) ^ 2 ≤ ∑ r : Fin p, ∑ c : Fin q, (z.2 r c) ^ 2 :=
      Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun c _ ↦ sq_nonneg (z.2 r c))
        (Finset.mem_univ i)
    linarith

/-- Equivalence between `IsRadiallyUnbounded` on
`(Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ` and norm-growth to `∞` with respect to
`vecMatNorm`. -/
theorem isRadiallyUnbounded_vecMat_iff {n p q : ℕ}
    (α : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ → ℝ) :
    IsRadiallyUnbounded α ↔ ∀ R : ℝ, ∃ B : ℝ, ∀ x u, B ≤ vecMatNorm (x, u) → R ≤ α (x, u) := by
  rw [isRadiallyUnbounded_iff, Filter.tendsto_atTop]
  constructor
  · intro h R; obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.mp (h R)
    by_cases hne : K.Nonempty
    · obtain ⟨M, hM⟩ := (hK_comp.image continuous_vecMatNorm).bddAbove
      refine ⟨M + 1, fun x u hB ↦ hK_sub fun hmem ↦ ?_⟩
      have hle : vecMatNorm (x, u) ≤ M := hM ⟨(x, u), hmem, rfl⟩; linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨0, fun x u _ ↦ hK_sub (by simp [hne])⟩
  · intro h R; obtain ⟨B, hB⟩ := h R
    let K : Set ((Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ) := {z | vecMatNorm z ≤ B}
    let box : Set ((Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ) :=
      (Set.univ.pi fun _ ↦ Set.Icc (-B) B) ×ˢ
        (Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-B) B)
    have hbox : IsCompact box := (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have hK_sub : K ⊆ box := fun z hz ↦ by
      obtain ⟨hv, hm⟩ := coord_abs_le_vecMatNorm z
      exact ⟨fun i _ ↦ abs_le.mp ((hv i).trans hz), fun i _ j _ ↦ abs_le.mp ((hm i j).trans hz)⟩
    exact Filter.mem_cocompact.mpr ⟨K, hbox.of_isClosed_subset
      (isClosed_le continuous_vecMatNorm continuous_const) hK_sub,
      fun z hz ↦ hB z.1 z.2 (lt_of_not_ge hz).le⟩

/-- Equivalence between `IsRadiallyUnbounded` on `Fin n → ℝ` and Euclidean norm-growth
to `∞` with respect to `√(x ⬝ᵥ x)`. -/
theorem isRadiallyUnbounded_vec_iff {n : ℕ} (α : (Fin n → ℝ) → ℝ) :
    IsRadiallyUnbounded α ↔ ∀ R : ℝ, ∃ B : ℝ, ∀ x : Fin n → ℝ, B ≤ √(x ⬝ᵥ x) → R ≤ α x := by
  let β : (Fin n → ℝ) × Matrix (Fin 0) (Fin 0) ℝ → ℝ := fun z ↦ α z.1
  have hrad : IsRadiallyUnbounded α ↔ IsRadiallyUnbounded β := by
    simp only [isRadiallyUnbounded_iff, Filter.tendsto_atTop, Filter.eventually_iff,
      Filter.mem_cocompact]
    refine forall_congr' fun R ↦ ⟨fun ⟨K, hK, hsub⟩ ↦ ?_, fun ⟨K', hK', hsub⟩ ↦ ?_⟩
    · exact ⟨K ×ˢ Set.univ, hK.prod isCompact_univ, fun z hz ↦ hsub (by simpa using hz)⟩
    · exact ⟨Prod.fst '' K', hK'.image continuous_fst, fun x hx ↦
        hsub (a := (x, 0)) fun hmem ↦ hx ⟨(x, 0), hmem, rfl⟩⟩
  rw [hrad, isRadiallyUnbounded_vecMat_iff]
  refine forall_congr' fun R ↦ exists_congr fun B ↦ ⟨fun h x hx ↦ ?_, fun h x u hx ↦ ?_⟩
  · have hnorm : vecMatNorm (x, (0 : Matrix (Fin 0) (Fin 0) ℝ)) = √(x ⬝ᵥ x) := by
      simp [vecMatNorm_apply, vecMatNormSq_apply]
    exact h x 0 (hnorm ▸ hx)
  · have hnorm : vecMatNorm (x, u) = √(x ⬝ᵥ x) := by simp [vecMatNorm_apply, vecMatNormSq_apply]
    exact h x (hnorm ▸ hx)

end Preliminaries

/-! ### Section 2: Control matrices, rollouts, and feasible control sets -/

section ControlMatrices

/-- Extracts the `j`-th control column vector `u_j : Fin p → ℝ` from a finite-horizon control
matrix `u : Matrix (Fin p) (Fin N) ℝ`. -/
def controlMatCol {p N : ℕ} (u : Matrix (Fin p) (Fin N) ℝ) (j : Fin N) : Fin p → ℝ :=
  fun i ↦ u i j

/-- Definitional equality for `controlMatCol`. -/
theorem controlMatCol_def {p N : ℕ} (u : Matrix (Fin p) (Fin N) ℝ) (j : Fin N) :
    controlMatCol u j = fun i ↦ u i j := rfl

/-- Entrywise evaluation of `controlMatCol`. -/
@[simp, grind =]
lemma controlMatCol_apply {p N : ℕ} (u : Matrix (Fin p) (Fin N) ℝ) (j : Fin N) (i : Fin p) :
    controlMatCol u j i = u i j := rfl

/-- Extracting any column of the zero control matrix yields the zero vector. -/
@[simp]
lemma controlMatCol_zero {p N : ℕ} (j : Fin N) :
    controlMatCol (0 : Matrix (Fin p) (Fin N) ℝ) j = 0 := rfl

/-- Extracts the contiguous control subsequence `[u_l, ..., u_{l + r - 1}]` of length `r`
starting at index `l`, guarded by `hlr : l + r ≤ N`. -/
def controlMatSubseq {p N : ℕ} (u : Matrix (Fin p) (Fin N) ℝ) (l r : ℕ) (hlr : l + r ≤ N) :
    Matrix (Fin p) (Fin r) ℝ :=
  Matrix.of fun i k ↦ u i ⟨l + k.1, by omega⟩

/-- Definitional equality for `controlMatSubseq`. -/
theorem controlMatSubseq_def {p N : ℕ} (u : Matrix (Fin p) (Fin N) ℝ) (l r : ℕ) (hlr : l + r ≤ N) :
    controlMatSubseq u l r hlr = Matrix.of fun i k ↦ u i ⟨l + k.1, by omega⟩ := rfl

/-- Entrywise evaluation of `controlMatSubseq`. -/
@[simp, grind =]
lemma controlMatSubseq_apply {p N : ℕ} (u : Matrix (Fin p) (Fin N) ℝ) (l r : ℕ) (hlr : l + r ≤ N)
    (i : Fin p) (k : Fin r) : controlMatSubseq u l r hlr i k = u i ⟨l + k.1, by omega⟩ := rfl

/-- Column extraction commutes with taking a contiguous control subsequence. -/
@[simp]
lemma controlMatCol_controlMatSubseq {p N : ℕ} (u : Matrix (Fin p) (Fin N) ℝ) (l r : ℕ)
    (hlr : l + r ≤ N) (k : Fin r) :
    controlMatCol (controlMatSubseq u l r hlr) k = controlMatCol u ⟨l + k.1, by omega⟩ := rfl

/-- State trajectory generated by time-invariant dynamics `f` from initial state `x₀` under the
finite-horizon control matrix `u : Matrix (Fin p) (Fin N) ℝ` (extended by `0` past `N`). -/
def controlMatRollout {n p N : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (u : Matrix (Fin p) (Fin N) ℝ) : ℕ → Fin n → ℝ :=
  Dynamics.stateRollout (fun _ ↦ f) x₀
    (fun k ↦ if hk : k < N then controlMatCol u ⟨k, hk⟩ else 0)

/-- Definitional equality for `controlMatRollout`. -/
theorem controlMatRollout_def {n p N : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (u : Matrix (Fin p) (Fin N) ℝ) :
    controlMatRollout f x₀ u = Dynamics.stateRollout (fun _ ↦ f) x₀
      (fun k ↦ if hk : k < N then controlMatCol u ⟨k, hk⟩ else 0) := rfl

/-- At step `0`, `controlMatRollout` equals the initial state `x₀`. -/
@[simp, grind =]
lemma controlMatRollout_zero {n p N : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (u : Matrix (Fin p) (Fin N) ℝ) :
    controlMatRollout f x₀ u 0 = x₀ := by simp [controlMatRollout]

/-- One-step transition of `controlMatRollout` at step `k`. -/
theorem controlMatRollout_succ {n p N : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (u : Matrix (Fin p) (Fin N) ℝ) (k : ℕ) :
    controlMatRollout f x₀ u (k + 1) = f (controlMatRollout f x₀ u k)
      (if hk : k < N then controlMatCol u ⟨k, hk⟩ else 0) := by simp [controlMatRollout]

/-- One-step transition of `controlMatRollout` inside the horizon `k < N`. -/
@[simp, grind =]
lemma controlMatRollout_succ_of_lt {n p N : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (u : Matrix (Fin p) (Fin N) ℝ) {k : ℕ} (hk : k < N) :
    controlMatRollout f x₀ u (k + 1) =
      f (controlMatRollout f x₀ u k) (controlMatCol u ⟨k, hk⟩) := by simp [controlMatRollout, hk]

/-- Causality of `controlMatRollout`: if two control matrices agree on all columns
strictly before `k` (within their respective horizons), then their rolled-out states at step `k`
coincide. -/
theorem controlMatRollout_congr {n p N₁ N₂ : ℕ} {f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} {u₁ : Matrix (Fin p) (Fin N₁) ℝ} {u₂ : Matrix (Fin p) (Fin N₂) ℝ}
    {k : ℕ} (hk₁ : k ≤ N₁) (hk₂ : k ≤ N₂)
    (hu : ∀ t (ht : t < k),
      controlMatCol u₁ ⟨t, lt_of_lt_of_le ht hk₁⟩ = controlMatCol u₂ ⟨t, lt_of_lt_of_le ht hk₂⟩) :
    controlMatRollout f x₀ u₁ k = controlMatRollout f x₀ u₂ k := by
  refine Dynamics.stateRollout_congr_control fun t ht ↦ ?_
  have ht₁ : t < N₁ := lt_of_lt_of_le ht hk₁
  have ht₂ : t < N₂ := lt_of_lt_of_le ht hk₂
  simp only [ht₁, ht₂, ↓reduceDIte]
  exact hu t ht

/-- Markov subsequence property of `controlMatRollout`: rolling out `k ≤ r` steps from
the intermediate state `controlMatRollout f x₀ u l` under `controlMatSubseq u l r hlr` matches
rolling out `l + k` steps from `x₀` under `u`. -/
theorem controlMatRollout_subseq_eq {n p N : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (u : Matrix (Fin p) (Fin N) ℝ) {l r : ℕ} (hlr : l + r ≤ N) {k : ℕ}
    (hk : k ≤ r) :
    controlMatRollout f (controlMatRollout f x₀ u l) (controlMatSubseq u l r hlr) k =
      controlMatRollout f x₀ u (l + k) := by
  simp only [controlMatRollout_def]
  rw [Dynamics.stateRollout_add]
  refine Dynamics.stateRollout_congr_control fun t ht ↦ ?_
  have htr : t < r := lt_of_lt_of_le ht hk
  have hltN : l + t < N := by omega
  simp [htr, hltN]

end ControlMatrices

/-! ### Section 2 (Definition 2.1): Feasible control sets -/

section FeasibleControls

/-- Set of `N`-step feasible control matrices starting from `x` under dynamics `f`, state
constraint `X`, and input constraint `U`: requires `x ∈ X`, `u_j ∈ U`, and `x^{j+1} ∈ X` for all
`j : Fin N`. -/
def feasibleControls {n p : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (X : Set (Fin n → ℝ)) (U : Set (Fin p → ℝ)) (N : ℕ) (x : Fin n → ℝ) :
    Set (Matrix (Fin p) (Fin N) ℝ) :=
  {u | x ∈ X ∧ ∀ j : Fin N, controlMatCol u j ∈ U ∧
    controlMatRollout f x u (j.1 + 1) ∈ X}

/-- Definitional equality for `feasibleControls`. -/
theorem feasibleControls_def {n p : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (X : Set (Fin n → ℝ)) (U : Set (Fin p → ℝ)) (N : ℕ) (x : Fin n → ℝ) :
    feasibleControls f X U N x = {u | x ∈ X ∧ ∀ j : Fin N, controlMatCol u j ∈ U ∧
      controlMatRollout f x u (j.1 + 1) ∈ X} := rfl

/-- Membership characterization for `feasibleControls`. -/
@[simp, grind =]
lemma mem_feasibleControls_iff {n p : ℕ} {f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)}
    {X : Set (Fin n → ℝ)} {U : Set (Fin p → ℝ)} {N : ℕ} {x : Fin n → ℝ}
    {u : Matrix (Fin p) (Fin N) ℝ} :
    u ∈ feasibleControls f X U N x ↔ x ∈ X ∧ ∀ j : Fin N, controlMatCol u j ∈ U ∧
      controlMatRollout f x u (j.1 + 1) ∈ X := Iff.rfl

/-- Without state or input constraints (`X = Set.univ`, `U = Set.univ`), every `N`-step control
matrix is feasible. -/
@[simp]
lemma feasibleControls_univ {n p : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (N : ℕ) (x : Fin n → ℝ) : feasibleControls f Set.univ Set.univ N x = Set.univ := by
  ext u; simp

/-- Subsequences of feasible finite-horizon controls remain feasible from the corresponding
rolled-out intermediate state. -/
theorem controlMatSubseq_mem_feasibleControls {n p N : ℕ}
    {f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)} {X : Set (Fin n → ℝ)} {U : Set (Fin p → ℝ)}
    {x : Fin n → ℝ} {u : Matrix (Fin p) (Fin N) ℝ} (hu : u ∈ feasibleControls f X U N x)
    {l r : ℕ} (hlr : l + r ≤ N) :
    controlMatSubseq u l r hlr ∈ feasibleControls f X U r (controlMatRollout f x u l) := by
  rw [mem_feasibleControls_iff] at hu ⊢
  refine ⟨?_, fun k ↦ ?_⟩
  · cases l with
    | zero => simpa using hu.1
    | succ l' => exact (hu.2 ⟨l', by omega⟩).2
  · refine ⟨(hu.2 ⟨l + k.1, by omega⟩).1, ?_⟩
    rw [controlMatRollout_subseq_eq f x u hlr (Nat.succ_le_of_lt k.2),
      show l + (k.1 + 1) = (l + k.1) + 1 by omega]
    exact (hu.2 ⟨l + k.1, by omega⟩).2

/-- Feasibility predicate for an infinite control sequence `u : ℕ → Fin p → ℝ` starting at `x`:
requires `x ∈ X`, `u j ∈ U`, and `stateRollout (fun _ ↦ f) x u (j + 1) ∈ X` for all `j : ℕ`. -/
def IsFeasibleInfiniteControl {n p : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (X : Set (Fin n → ℝ)) (U : Set (Fin p → ℝ)) (x : Fin n → ℝ) (u : ℕ → Fin p → ℝ) : Prop :=
  x ∈ X ∧ ∀ j : ℕ, u j ∈ U ∧ Dynamics.stateRollout (fun _ ↦ f) x u (j + 1) ∈ X

/-- Definitional equality for `IsFeasibleInfiniteControl`. -/
theorem isFeasibleInfiniteControl_def {n p : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (X : Set (Fin n → ℝ)) (U : Set (Fin p → ℝ)) (x : Fin n → ℝ) (u : ℕ → Fin p → ℝ) :
    IsFeasibleInfiniteControl f X U x u =
      (x ∈ X ∧ ∀ j : ℕ, u j ∈ U ∧ Dynamics.stateRollout (fun _ ↦ f) x u (j + 1) ∈ X) := rfl

/-- Characterization of `IsFeasibleInfiniteControl`. -/
@[simp, grind =]
lemma isFeasibleInfiniteControl_iff {n p : ℕ} {f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)}
    {X : Set (Fin n → ℝ)} {U : Set (Fin p → ℝ)} {x : Fin n → ℝ} {u : ℕ → Fin p → ℝ} :
    IsFeasibleInfiniteControl f X U x u ↔
      x ∈ X ∧ ∀ j : ℕ, u j ∈ U ∧ Dynamics.stateRollout (fun _ ↦ f) x u (j + 1) ∈ X := Iff.rfl

/-- Without state or input constraints, every infinite control sequence is feasible. -/
theorem isFeasibleInfiniteControl_univ {n p : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (u : ℕ → Fin p → ℝ) : IsFeasibleInfiniteControl f Set.univ Set.univ x u := by
  simp

/-- Every finite prefix of a feasible infinite control sequence belongs to
`feasibleControls`. -/
theorem isFeasibleInfiniteControl_prefix_mem_feasibleControls {n p : ℕ}
    {f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)} {X : Set (Fin n → ℝ)} {U : Set (Fin p → ℝ)}
    {x : Fin n → ℝ} {u : ℕ → Fin p → ℝ} (hu : IsFeasibleInfiniteControl f X U x u) (N : ℕ) :
    Matrix.of (fun i (j : Fin N) ↦ u j.1 i) ∈ feasibleControls f X U N x := by
  rw [isFeasibleInfiniteControl_iff] at hu
  rw [mem_feasibleControls_iff]
  refine ⟨hu.1, fun j ↦ ?_⟩
  have hcol : controlMatCol (Matrix.of (fun i (k : Fin N) ↦ u k.1 i)) j = u j.1 := by ext i; rfl
  have hstate : controlMatRollout f x (Matrix.of (fun i (k : Fin N) ↦ u k.1 i)) (j.1 + 1) =
      Dynamics.stateRollout (fun _ ↦ f) x u (j.1 + 1) := by
    rw [controlMatRollout_def]
    refine Dynamics.stateRollout_congr_control fun t ht ↦ ?_
    have htN : t < N := lt_of_lt_of_le ht j.2
    simp only [htN, ↓reduceDIte]; ext i; rfl
  rw [hcol, hstate]; exact hu.2 j.1

end FeasibleControls

/-! ### Section 2 (Definition 2.2): Regularity, ADC weights, and generalized DCLFs -/

section GeneralizedDCLF

/-- Standing regularity conditions on a discrete-time control law `f` and constraint sets
`(X, U)`: the origin lies in the interiors of `X` and `U`, `f` is continuous on `X ×ˢ U`, and
`f 0 0 = 0`. -/
def IsContinuousOriginDynamics {n p : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (X : Set (Fin n → ℝ)) (U : Set (Fin p → ℝ)) : Prop :=
  (0 : Fin n → ℝ) ∈ interior X ∧ (0 : Fin p → ℝ) ∈ interior U ∧
    ContinuousOn (Function.uncurry f) (X ×ˢ U) ∧ f 0 0 = 0

/-- Definitional equality for `IsContinuousOriginDynamics`. -/
theorem isContinuousOriginDynamics_def {n p : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (X : Set (Fin n → ℝ)) (U : Set (Fin p → ℝ)) :
    IsContinuousOriginDynamics f X U = ((0 : Fin n → ℝ) ∈ interior X ∧
      (0 : Fin p → ℝ) ∈ interior U ∧ ContinuousOn (Function.uncurry f) (X ×ˢ U) ∧ f 0 0 = 0) :=
  rfl

/-- Characterization of `IsContinuousOriginDynamics`. -/
@[simp, grind =]
lemma isContinuousOriginDynamics_iff {n p : ℕ} {f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)}
    {X : Set (Fin n → ℝ)} {U : Set (Fin p → ℝ)} :
    IsContinuousOriginDynamics f X U ↔ (0 : Fin n → ℝ) ∈ interior X ∧
      (0 : Fin p → ℝ) ∈ interior U ∧ ContinuousOn (Function.uncurry f) (X ×ˢ U) ∧ f 0 0 = 0 :=
  Iff.rfl

/-- Unconstrained linear dynamics `(x, u) ↦ A *ᵥ x + B *ᵥ u` satisfy
`IsContinuousOriginDynamics`. -/
theorem isContinuousOriginDynamics_linear {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    IsContinuousOriginDynamics (fun x u ↦ A *ᵥ x + B *ᵥ u) Set.univ Set.univ := by
  refine ⟨by simp, by simp, Continuous.continuousOn ?_, by simp⟩
  change Continuous fun z : (Fin n → ℝ) × (Fin p → ℝ) ↦ A *ᵥ z.1 + B *ᵥ z.2; fun_prop

/-- Admissibility of an average-decrease weight vector `σ : Fin m → ℝ`: requires `0 < m`,
nonnegative entries `0 ≤ σ j`, and average weight at least `1`, i.e. `1 ≤ (∑ j, σ j) / m`. -/
def IsADCWeightVec (m : ℕ) (σ : Fin m → ℝ) : Prop :=
  0 < m ∧ (∀ j, 0 ≤ σ j) ∧ 1 ≤ (∑ j, σ j) / m

/-- Definitional equality for `IsADCWeightVec`. -/
theorem isADCWeightVec_def (m : ℕ) (σ : Fin m → ℝ) :
    IsADCWeightVec m σ = (0 < m ∧ (∀ j, 0 ≤ σ j) ∧ 1 ≤ (∑ j, σ j) / m) := rfl

/-- Characterization of `IsADCWeightVec`. -/
@[simp, grind =]
lemma isADCWeightVec_iff {m : ℕ} {σ : Fin m → ℝ} :
    IsADCWeightVec m σ ↔ 0 < m ∧ (∀ j, 0 ≤ σ j) ∧ 1 ≤ (∑ j, σ j) / m := Iff.rfl

/-- Positivity of the window length `m` for an ADC weight vector. -/
theorem IsADCWeightVec.pos {m : ℕ} {σ : Fin m → ℝ} (hσ : IsADCWeightVec m σ) : 0 < m := hσ.1

/-- Entrywise nonnegativity for an ADC weight vector. -/
theorem IsADCWeightVec.nonneg {m : ℕ} {σ : Fin m → ℝ} (hσ : IsADCWeightVec m σ) (j : Fin m) :
    0 ≤ σ j := hσ.2.1 j

/-- Sum lower bound `(m : ℝ) ≤ ∑ j, σ j` for an ADC weight vector. -/
theorem IsADCWeightVec.sum_ge {m : ℕ} {σ : Fin m → ℝ} (hσ : IsADCWeightVec m σ) :
    (m : ℝ) ≤ ∑ j, σ j := (one_le_div (Nat.cast_pos.mpr hσ.1)).mp hσ.2.2

/-- Existence of a strictly positive entry in an ADC weight vector. -/
theorem IsADCWeightVec.exists_pos {m : ℕ} {σ : Fin m → ℝ} (hσ : IsADCWeightVec m σ) :
    ∃ j : Fin m, 0 < σ j := by
  by_contra hnone; push Not at hnone
  have hsum : (∑ j : Fin m, σ j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ le_antisymm (hnone j) (hσ.nonneg j)
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr hσ.1
  linarith [hσ.sum_ge]

/-- Generalized discrete-time control Lyapunov function of order `m` in the `q = 0` case
(`V : (Fin n → ℝ) → ℝ`). -/
def IsGeneralizedDCLFZero {n p : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (X : Set (Fin n → ℝ)) (U : Set (Fin p → ℝ)) (m : ℕ) (σ : Fin m → ℝ)
    (V : (Fin n → ℝ) → ℝ) : Prop :=
  Continuous V ∧ IsPosDefFun V ∧ IsADCWeightVec m σ ∧
    ∃ α : (Fin n → ℝ) → ℝ, Continuous α ∧ IsRadiallyUnbounded α ∧ IsPosDefFun α ∧
      (∀ x₀ : Fin n → ℝ, 0 ≤ V x₀ - α x₀) ∧
      (∀ x₀ ∈ X, ∃ ν ∈ feasibleControls f X U m x₀,
        (∑ j : Fin m, σ j * V (controlMatRollout f x₀ ν (j.1 + 1))) / m - V x₀ ≤ -α x₀)

/-- Definitional equality for `IsGeneralizedDCLFZero`. -/
theorem isGeneralizedDCLFZero_def {n p : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (X : Set (Fin n → ℝ)) (U : Set (Fin p → ℝ)) (m : ℕ) (σ : Fin m → ℝ) (V : (Fin n → ℝ) → ℝ) :
    IsGeneralizedDCLFZero f X U m σ V = (Continuous V ∧ IsPosDefFun V ∧ IsADCWeightVec m σ ∧
      ∃ α : (Fin n → ℝ) → ℝ, Continuous α ∧ IsRadiallyUnbounded α ∧ IsPosDefFun α ∧
        (∀ x₀ : Fin n → ℝ, 0 ≤ V x₀ - α x₀) ∧ (∀ x₀ ∈ X, ∃ ν ∈ feasibleControls f X U m x₀,
          (∑ j : Fin m, σ j * V (controlMatRollout f x₀ ν (j.1 + 1))) / m - V x₀ ≤ -α x₀)) := rfl

/-- Characterization of `IsGeneralizedDCLFZero`. -/
@[simp, grind =]
lemma isGeneralizedDCLFZero_iff {n p : ℕ} {f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)}
    {X : Set (Fin n → ℝ)} {U : Set (Fin p → ℝ)} {m : ℕ} {σ : Fin m → ℝ} {V : (Fin n → ℝ) → ℝ} :
    IsGeneralizedDCLFZero f X U m σ V ↔ Continuous V ∧ IsPosDefFun V ∧ IsADCWeightVec m σ ∧
      ∃ α : (Fin n → ℝ) → ℝ, Continuous α ∧ IsRadiallyUnbounded α ∧ IsPosDefFun α ∧
        (∀ x₀ : Fin n → ℝ, 0 ≤ V x₀ - α x₀) ∧ (∀ x₀ ∈ X, ∃ ν ∈ feasibleControls f X U m x₀,
          (∑ j : Fin m, σ j * V (controlMatRollout f x₀ ν (j.1 + 1))) / m - V x₀ ≤ -α x₀) :=
  Iff.rfl

/-- Unconstrained specialization of `IsGeneralizedDCLFZero` on `X = Set.univ`,
`U = Set.univ`. -/
theorem isGeneralizedDCLFZero_univ_iff {n p : ℕ} {f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)}
    {m : ℕ} {σ : Fin m → ℝ} {V : (Fin n → ℝ) → ℝ} :
    IsGeneralizedDCLFZero f Set.univ Set.univ m σ V ↔
      Continuous V ∧ IsPosDefFun V ∧ IsADCWeightVec m σ ∧
        ∃ α : (Fin n → ℝ) → ℝ, Continuous α ∧ IsRadiallyUnbounded α ∧ IsPosDefFun α ∧
          (∀ x₀ : Fin n → ℝ, 0 ≤ V x₀ - α x₀) ∧ (∀ x₀ : Fin n → ℝ, ∃ ν : Matrix (Fin p) (Fin m) ℝ,
            (∑ j : Fin m, σ j * V (controlMatRollout f x₀ ν (j.1 + 1))) / m - V x₀ ≤ -α x₀) := by
  simp [isGeneralizedDCLFZero_iff]

/-- Generalized discrete-time control Lyapunov function of order `m` in the `0 < q` case
(`V : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ → ℝ`). -/
def IsGeneralizedDCLFPos {n p : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (X : Set (Fin n → ℝ)) (U : Set (Fin p → ℝ)) (m q : ℕ) (σ : Fin m → ℝ)
    (V : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ → ℝ) : Prop :=
  0 < q ∧ Continuous V ∧ IsPosDefFun V ∧ IsADCWeightVec m σ ∧
    ∃ α : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ → ℝ,
      Continuous α ∧ IsRadiallyUnbounded α ∧ IsPosDefFun α ∧
        (∀ x₀ u₀, u₀ ∈ feasibleControls f X U q x₀ → 0 ≤ V (x₀, u₀) - α (x₀, u₀)) ∧
        (∀ x₀ u₀, u₀ ∈ feasibleControls f X U q x₀ → ∃ ν : Matrix (Fin p) (Fin (q + m)) ℝ,
          (∀ l : Fin (m + 1), controlMatSubseq ν l.1 q (by omega) ∈
            feasibleControls f X U q (controlMatRollout f x₀ ν l.1)) ∧
          (∑ j : Fin m, σ j * V (controlMatRollout f x₀ ν (j.1 + 1),
            controlMatSubseq ν (j.1 + 1) q (by omega))) / m - V (x₀, u₀) ≤ -α (x₀, u₀))

/-- Definitional equality for `IsGeneralizedDCLFPos`. -/
theorem isGeneralizedDCLFPos_def {n p : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (X : Set (Fin n → ℝ)) (U : Set (Fin p → ℝ)) (m q : ℕ) (σ : Fin m → ℝ)
    (V : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ → ℝ) :
    IsGeneralizedDCLFPos f X U m q σ V =
      (0 < q ∧ Continuous V ∧ IsPosDefFun V ∧ IsADCWeightVec m σ ∧
        ∃ α : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ → ℝ,
          Continuous α ∧ IsRadiallyUnbounded α ∧ IsPosDefFun α ∧
            (∀ x₀ u₀, u₀ ∈ feasibleControls f X U q x₀ → 0 ≤ V (x₀, u₀) - α (x₀, u₀)) ∧
            (∀ x₀ u₀, u₀ ∈ feasibleControls f X U q x₀ → ∃ ν : Matrix (Fin p) (Fin (q + m)) ℝ,
              (∀ l : Fin (m + 1), controlMatSubseq ν l.1 q (by omega) ∈
                feasibleControls f X U q (controlMatRollout f x₀ ν l.1)) ∧
              (∑ j : Fin m, σ j * V (controlMatRollout f x₀ ν (j.1 + 1),
                controlMatSubseq ν (j.1 + 1) q (by omega))) / m - V (x₀, u₀) ≤ -α (x₀, u₀))) :=
  rfl

/-- Characterization of `IsGeneralizedDCLFPos`. -/
@[simp, grind =]
lemma isGeneralizedDCLFPos_iff {n p : ℕ} {f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)}
    {X : Set (Fin n → ℝ)} {U : Set (Fin p → ℝ)} {m q : ℕ} {σ : Fin m → ℝ}
    {V : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ → ℝ} :
    IsGeneralizedDCLFPos f X U m q σ V ↔ 0 < q ∧ Continuous V ∧ IsPosDefFun V ∧ IsADCWeightVec m σ ∧
      ∃ α : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ → ℝ,
        Continuous α ∧ IsRadiallyUnbounded α ∧ IsPosDefFun α ∧
          (∀ x₀ u₀, u₀ ∈ feasibleControls f X U q x₀ → 0 ≤ V (x₀, u₀) - α (x₀, u₀)) ∧
          (∀ x₀ u₀, u₀ ∈ feasibleControls f X U q x₀ → ∃ ν : Matrix (Fin p) (Fin (q + m)) ℝ,
            (∀ l : Fin (m + 1), controlMatSubseq ν l.1 q (by omega) ∈
              feasibleControls f X U q (controlMatRollout f x₀ ν l.1)) ∧
            (∑ j : Fin m, σ j * V (controlMatRollout f x₀ ν (j.1 + 1),
              controlMatSubseq ν (j.1 + 1) q (by omega))) / m - V (x₀, u₀) ≤ -α (x₀, u₀)) :=
  Iff.rfl

/-- Unified generalized discrete-time control Lyapunov function predicate of order `m` and
horizon-history parameter `q` with ADC weight vector `σ`, branching on `q = 0` vs `0 < q`. -/
def IsGeneralizedDCLF {n p : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (X : Set (Fin n → ℝ)) (U : Set (Fin p → ℝ)) (m q : ℕ) (σ : Fin m → ℝ)
    (V : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ → ℝ) : Prop :=
  if q = 0 then IsGeneralizedDCLFZero f X U m σ (fun x ↦ V (x, 0))
  else IsGeneralizedDCLFPos f X U m q σ V

/-- Definitional equality for `IsGeneralizedDCLF`. -/
theorem isGeneralizedDCLF_def {n p : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (X : Set (Fin n → ℝ)) (U : Set (Fin p → ℝ)) (m q : ℕ) (σ : Fin m → ℝ)
    (V : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ → ℝ) :
    IsGeneralizedDCLF f X U m q σ V =
      if q = 0 then IsGeneralizedDCLFZero f X U m σ (fun x ↦ V (x, 0))
      else IsGeneralizedDCLFPos f X U m q σ V := rfl

/-- Reduction of `IsGeneralizedDCLF` at `q = 0`. -/
@[simp, grind =]
lemma isGeneralizedDCLF_zero_iff {n p : ℕ} {f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)}
    {X : Set (Fin n → ℝ)} {U : Set (Fin p → ℝ)} {m : ℕ} {σ : Fin m → ℝ}
    {V : (Fin n → ℝ) × Matrix (Fin p) (Fin 0) ℝ → ℝ} :
    IsGeneralizedDCLF f X U m 0 σ V ↔ IsGeneralizedDCLFZero f X U m σ (fun x ↦ V (x, 0)) := by
  simp [IsGeneralizedDCLF]

/-- Reduction of `IsGeneralizedDCLF` for `0 < q`. -/
@[simp, grind =]
lemma isGeneralizedDCLF_pos_iff {n p : ℕ} {f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)}
    {X : Set (Fin n → ℝ)} {U : Set (Fin p → ℝ)} {m q : ℕ} {σ : Fin m → ℝ}
    {V : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ → ℝ} (hq : 0 < q) :
    IsGeneralizedDCLF f X U m q σ V ↔ IsGeneralizedDCLFPos f X U m q σ V := by
  simp [IsGeneralizedDCLF, hq.ne']

/-- Existence of an ADC weight vector `σ` making `V` a generalized discrete-time control Lyapunov
function of order `m` and parameter `q`. -/
def HasGeneralizedDCLF {n p : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (X : Set (Fin n → ℝ)) (U : Set (Fin p → ℝ)) (m q : ℕ)
    (V : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ → ℝ) : Prop :=
  ∃ σ : Fin m → ℝ, IsGeneralizedDCLF f X U m q σ V

/-- Definitional equality for `HasGeneralizedDCLF`. -/
theorem hasGeneralizedDCLF_def {n p : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (X : Set (Fin n → ℝ)) (U : Set (Fin p → ℝ)) (m q : ℕ)
    (V : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ → ℝ) :
    HasGeneralizedDCLF f X U m q V = ∃ σ : Fin m → ℝ, IsGeneralizedDCLF f X U m q σ V := rfl

/-- Characterization of `HasGeneralizedDCLF`. -/
@[simp, grind =]
lemma hasGeneralizedDCLF_iff {n p : ℕ} {f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)}
    {X : Set (Fin n → ℝ)} {U : Set (Fin p → ℝ)} {m q : ℕ}
    {V : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ → ℝ} :
    HasGeneralizedDCLF f X U m q V ↔ ∃ σ : Fin m → ℝ, IsGeneralizedDCLF f X U m q σ V := Iff.rfl

end GeneralizedDCLF

/-! ### Section 2 (Optimal control problem and Algorithm 1): MPC cost, feasibility, and descent -/

section FlexibleMPC

/-- Finite-horizon MPC objective `∑ j : Fin Np, f₀ x^j u^j + φ x^{N_p}` along the predicted
trajectory from initial state `x` under control matrix `u`, guarded by `hNp : Np ≤ N`. -/
def mpcHorizonCost {n p N : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (f₀ : (Fin n → ℝ) → (Fin p → ℝ) → ℝ) (φ : (Fin n → ℝ) → ℝ)
    (Np : ℕ) (hNp : Np ≤ N) (x : Fin n → ℝ) (u : Matrix (Fin p) (Fin N) ℝ) : ℝ :=
  (∑ j : Fin Np, f₀ (controlMatRollout f x u j.1)
    (controlMatCol u ⟨j.1, lt_of_lt_of_le j.2 hNp⟩)) + φ (controlMatRollout f x u Np)

/-- Definitional equality for `mpcHorizonCost`. -/
theorem mpcHorizonCost_def {n p N : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (f₀ : (Fin n → ℝ) → (Fin p → ℝ) → ℝ) (φ : (Fin n → ℝ) → ℝ)
    (Np : ℕ) (hNp : Np ≤ N) (x : Fin n → ℝ) :
    mpcHorizonCost f f₀ φ Np hNp x = fun u ↦ (∑ j : Fin Np, f₀ (controlMatRollout f x u j.1)
      (controlMatCol u ⟨j.1, lt_of_lt_of_le j.2 hNp⟩)) + φ (controlMatRollout f x u Np) := rfl

/-- Pointwise evaluation of `mpcHorizonCost`. -/
@[simp, grind =]
lemma mpcHorizonCost_apply {n p N : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (f₀ : (Fin n → ℝ) → (Fin p → ℝ) → ℝ) (φ : (Fin n → ℝ) → ℝ)
    (Np : ℕ) (hNp : Np ≤ N) (x : Fin n → ℝ) (u : Matrix (Fin p) (Fin N) ℝ) :
    mpcHorizonCost f f₀ φ Np hNp x u = (∑ j : Fin Np, f₀ (controlMatRollout f x u j.1)
      (controlMatCol u ⟨j.1, lt_of_lt_of_le j.2 hNp⟩)) + φ (controlMatRollout f x u Np) := rfl

/-- Nonnegativity of `mpcHorizonCost` when the stage cost `f₀` is positive definite and
the terminal cost `φ` is nonnegative everywhere. -/
theorem mpcHorizonCost_nonneg {n p N : ℕ} {f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)}
    {f₀ : (Fin n → ℝ) → (Fin p → ℝ) → ℝ} {φ : (Fin n → ℝ) → ℝ}
    (hf₀ : IsPosDefFun (Function.uncurry f₀)) (hφ : ∀ z, 0 ≤ φ z)
    {Np : ℕ} (hNp : Np ≤ N) (x : Fin n → ℝ) (u : Matrix (Fin p) (Fin N) ℝ) :
    0 ≤ mpcHorizonCost f f₀ φ Np hNp x u := by
  rw [mpcHorizonCost_apply]
  refine add_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) (hφ _)
  exact hf₀.nonneg (controlMatRollout f x u j.1, controlMatCol u ⟨j.1, lt_of_lt_of_le j.2 hNp⟩)

/-- Feasibility predicate for the flexible-step MPC finite-horizon optimal control problem:
bundles horizon and set inclusions (`q ≤ Np`, `m ≤ Np`, `0 < m`, `Np ≤ N`, `X_Np ⊆ X`,
`0 ∈ interior X_Np`), standing system regularity (`IsContinuousOriginDynamics`), ADC
weights (`IsADCWeightVec`), trajectory feasibility (`feasibleControls`),
sliding `q`-step window feasibility for `l : Fin (m + 1)`, terminal constraint
`controlMatRollout f x u Np ∈ X_Np`, and the average decrease constraint. -/
def IsMPCFeasible {n p : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (X X_Np : Set (Fin n → ℝ)) (U : Set (Fin p → ℝ)) (Np N m q : ℕ) (σ : Fin m → ℝ)
    (V α : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ → ℝ)
    (x : Fin n → ℝ) (uPrev : Matrix (Fin p) (Fin q) ℝ) (u : Matrix (Fin p) (Fin N) ℝ) : Prop :=
  q ≤ Np ∧ m ≤ Np ∧ 0 < m ∧ Np ≤ N ∧ X_Np ⊆ X ∧ (0 : Fin n → ℝ) ∈ interior X_Np ∧
    IsContinuousOriginDynamics f X U ∧ IsADCWeightVec m σ ∧
    u ∈ feasibleControls f X U N x ∧ controlMatRollout f x u Np ∈ X_Np ∧
    ∃ hqm : q + m ≤ N,
      (∀ l : Fin (m + 1), controlMatSubseq u l.1 q (by omega) ∈
        feasibleControls f X U q (controlMatRollout f x u l.1)) ∧
      (∑ j : Fin m, σ j * V (controlMatRollout f x u (j.1 + 1),
        controlMatSubseq u (j.1 + 1) q (by omega))) / m - V (x, uPrev) ≤ -α (x, uPrev)

/-- Definitional equality for `IsMPCFeasible`. -/
theorem isMPCFeasible_def {n p : ℕ} (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (X X_Np : Set (Fin n → ℝ)) (U : Set (Fin p → ℝ)) (Np N m q : ℕ) (σ : Fin m → ℝ)
    (V α : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ → ℝ)
    (x : Fin n → ℝ) (uPrev : Matrix (Fin p) (Fin q) ℝ) (u : Matrix (Fin p) (Fin N) ℝ) :
    IsMPCFeasible f X X_Np U Np N m q σ V α x uPrev u = (q ≤ Np ∧ m ≤ Np ∧ 0 < m ∧ Np ≤ N ∧
      X_Np ⊆ X ∧ (0 : Fin n → ℝ) ∈ interior X_Np ∧ IsContinuousOriginDynamics f X U ∧
      IsADCWeightVec m σ ∧ u ∈ feasibleControls f X U N x ∧ controlMatRollout f x u Np ∈ X_Np ∧
      ∃ hqm : q + m ≤ N, (∀ l : Fin (m + 1), controlMatSubseq u l.1 q (by omega) ∈
        feasibleControls f X U q (controlMatRollout f x u l.1)) ∧
        (∑ j : Fin m, σ j * V (controlMatRollout f x u (j.1 + 1),
          controlMatSubseq u (j.1 + 1) q (by omega))) / m - V (x, uPrev) ≤ -α (x, uPrev)) := rfl

/-- Characterization of `IsMPCFeasible`. -/
@[simp, grind =]
lemma isMPCFeasible_iff {n p : ℕ} {f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)}
    {X X_Np : Set (Fin n → ℝ)} {U : Set (Fin p → ℝ)} {Np N m q : ℕ} {σ : Fin m → ℝ}
    {V α : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ → ℝ}
    {x : Fin n → ℝ} {uPrev : Matrix (Fin p) (Fin q) ℝ} {u : Matrix (Fin p) (Fin N) ℝ} :
    IsMPCFeasible f X X_Np U Np N m q σ V α x uPrev u ↔ q ≤ Np ∧ m ≤ Np ∧ 0 < m ∧ Np ≤ N ∧
      X_Np ⊆ X ∧ (0 : Fin n → ℝ) ∈ interior X_Np ∧ IsContinuousOriginDynamics f X U ∧
      IsADCWeightVec m σ ∧ u ∈ feasibleControls f X U N x ∧ controlMatRollout f x u Np ∈ X_Np ∧
      ∃ hqm : q + m ≤ N, (∀ l : Fin (m + 1), controlMatSubseq u l.1 q (by omega) ∈
        feasibleControls f X U q (controlMatRollout f x u l.1)) ∧
        (∑ j : Fin m, σ j * V (controlMatRollout f x u (j.1 + 1),
          controlMatSubseq u (j.1 + 1) q (by omega))) / m - V (x, uPrev) ≤ -α (x, uPrev) :=
  Iff.rfl

/-- Simplified characterization of `IsMPCFeasible` when `hqm : q + m ≤ N` is given. -/
theorem isMPCFeasible_iff_of_le {n p : ℕ} {f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)}
    {X X_Np : Set (Fin n → ℝ)} {U : Set (Fin p → ℝ)} {Np N m q : ℕ} (hqm : q + m ≤ N)
    {σ : Fin m → ℝ} {V α : (Fin n → ℝ) × Matrix (Fin p) (Fin q) ℝ → ℝ}
    {x : Fin n → ℝ} {uPrev : Matrix (Fin p) (Fin q) ℝ} {u : Matrix (Fin p) (Fin N) ℝ} :
    IsMPCFeasible f X X_Np U Np N m q σ V α x uPrev u ↔
      q ≤ Np ∧ m ≤ Np ∧ 0 < m ∧ Np ≤ N ∧ X_Np ⊆ X ∧ (0 : Fin n → ℝ) ∈ interior X_Np ∧
        IsContinuousOriginDynamics f X U ∧ IsADCWeightVec m σ ∧
        u ∈ feasibleControls f X U N x ∧ controlMatRollout f x u Np ∈ X_Np ∧
        (∀ l : Fin (m + 1), controlMatSubseq u l.1 q (by omega) ∈
          feasibleControls f X U q (controlMatRollout f x u l.1)) ∧
        (∑ j : Fin m, σ j * V (controlMatRollout f x u (j.1 + 1),
          controlMatSubseq u (j.1 + 1) q (by omega))) / m - V (x, uPrev) ≤ -α (x, uPrev) := by
  rw [isMPCFeasible_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hqm, h⟩⟩

/-- **Descent-index existence from the average decrease constraint**: if `0 < m`, `σ` is an ADC
weight vector (`0 ≤ σ j` and `1 ≤ (∑ j, σ j) / m`), `0 ≤ V x₀ - α x₀`, and the weighted average
satisfies `(∑ j, σ j * V (x j)) / m - V x₀ ≤ -α x₀`, then there exists an index `l : Fin m`
achieving strict-or-equal step descent `V (x l) - V x₀ ≤ -α x₀`. -/
theorem exists_descentIndex_of_adc {β : Type*} {m : ℕ} {σ : Fin m → ℝ}
    {V α : β → ℝ} {x₀ : β} {x : Fin m → β}
    (hm : 0 < m) (hσ : IsADCWeightVec m σ) (hVα : 0 ≤ V x₀ - α x₀)
    (hadc : (∑ j : Fin m, σ j * V (x j)) / m - V x₀ ≤ -α x₀) :
    ∃ l : Fin m, V (x l) - V x₀ ≤ -α x₀ := by
  by_contra hnone
  push Not at hnone
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hgt : ∀ j : Fin m, V x₀ - α x₀ < V (x j) := fun j ↦ by linarith [hnone j]
  obtain ⟨j₀, hj₀⟩ := hσ.exists_pos
  have hsum_strict : (∑ j : Fin m, σ j) * (V x₀ - α x₀) < ∑ j : Fin m, σ j * V (x j) := by
    rw [Finset.sum_mul]
    exact Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hgt j).le (hσ.nonneg j))
      ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left (hgt j₀) hj₀⟩
  have hsum_le : ∑ j : Fin m, σ j * V (x j) ≤ (m : ℝ) * (V x₀ - α x₀) := by
    have hdiv : (∑ j : Fin m, σ j * V (x j)) / m ≤ V x₀ - α x₀ := by linarith
    linarith [(div_le_iff₀ hm_pos).mp hdiv]
  have hmc : (m : ℝ) * (V x₀ - α x₀) ≤ (∑ j : Fin m, σ j) * (V x₀ - α x₀) :=
    mul_le_mul_of_nonneg_right hσ.sum_ge hVα
  linarith

/-- **MPC feasibility from a `q = 0` generalized DCLF**: on unconstrained state and input spaces
`X = Set.univ`, `U = Set.univ`, `X_Np = Set.univ`, any continuous dynamics with `f 0 0 = 0`
admitting `IsGeneralizedDCLFZero f Set.univ Set.univ m σ V` yields a witnessing `α` and feasible
control matrix `u : Matrix (Fin p) (Fin N) ℝ` satisfying `IsMPCFeasible` whenever
`m ≤ Np ≤ N`. -/
theorem exists_mpcFeasible_of_isGeneralizedDCLFZero {n p Np N m : ℕ}
    (f : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)) (σ : Fin m → ℝ) (V : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (uPrev : Matrix (Fin p) (Fin 0) ℝ) (hmNp : m ≤ Np) (hNpN : Np ≤ N)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ Set.univ)) (hf₀ : f 0 0 = 0)
    (hV : IsGeneralizedDCLFZero f Set.univ Set.univ m σ V) :
    ∃ α : (Fin n → ℝ) → ℝ, Continuous α ∧ IsRadiallyUnbounded α ∧ IsPosDefFun α ∧
      (∀ x₀ : Fin n → ℝ, 0 ≤ V x₀ - α x₀) ∧
      ∃ u : Matrix (Fin p) (Fin N) ℝ, IsMPCFeasible f Set.univ Set.univ Set.univ Np N m 0 σ
        (fun z ↦ V z.1) (fun z ↦ α z.1) x uPrev u := by
  obtain ⟨_, _, hσ, α, hα_cont, hα_ru, hα_pd, hVα, hdesc⟩ := hV
  obtain ⟨ν, _, hadc⟩ := hdesc x (Set.mem_univ x)
  let u : Matrix (Fin p) (Fin N) ℝ :=
    Matrix.of fun i k ↦ if hk : k.1 < m then ν i ⟨k.1, hk⟩ else 0
  have hroll : ∀ k ≤ m, controlMatRollout f x u k = controlMatRollout f x ν k := fun k hk ↦ by
    refine controlMatRollout_congr (by omega) hk fun t ht ↦ ?_
    have htm : t < m := lt_of_lt_of_le ht hk
    ext i; simp [u, controlMatCol_apply, htm]
  refine ⟨α, hα_cont, hα_ru, hα_pd, hVα, u, ?_⟩
  rw [isMPCFeasible_iff_of_le (by omega)]
  refine ⟨Nat.zero_le Np, hmNp, hσ.pos, hNpN, Set.Subset.rfl, by simp,
    ⟨by simp, by simp, hf_cont, hf₀⟩, hσ, by simp, by simp, fun _ ↦ by simp, ?_⟩
  have hsum : (∑ j : Fin m, σ j * V (controlMatRollout f x u (j.1 + 1))) =
      ∑ j : Fin m, σ j * V (controlMatRollout f x ν (j.1 + 1)) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hroll (j.1 + 1) (by omega)]
  simpa [hsum] using hadc

end FlexibleMPC

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for `IsGeneralizedDCLFZero` on `Fin 1 → ℝ` with
linear dynamics `f x u = (1 / 2 : ℝ) • x + u`, quadratic Lyapunov function `V x = x ⬝ᵥ x`,
order `m = 2`, and weight vector `σ = ![0, 2]`. -/
theorem witness_isGeneralizedDCLFZero :
    IsGeneralizedDCLFZero (fun x u : Fin 1 → ℝ ↦ (1 / 2 : ℝ) • x + u)
      Set.univ Set.univ 2 ![0, 2] (fun x ↦ x ⬝ᵥ x) := by
  have hdot_cont : Continuous (fun x : Fin 1 → ℝ ↦ x ⬝ᵥ x) := by fun_prop
  have hdot_pd : IsPosDefFun (fun x : Fin 1 → ℝ ↦ x ⬝ᵥ x) := by
    refine ⟨by simp, fun x hx ↦ ?_⟩
    have hne : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
    simpa [dotProduct] using mul_self_pos.mpr hne
  have hσ : IsADCWeightVec 2 ![0, 2] :=
    ⟨by omega, fun j ↦ by fin_cases j <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  refine ⟨hdot_cont, hdot_pd, hσ, fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ x), continuous_const.mul hdot_cont,
    ?_, ⟨by simp, fun x hx ↦ mul_pos (by norm_num) (hdot_pd.pos hx)⟩, fun x₀ ↦ ?_, ?_⟩
  · rw [isRadiallyUnbounded_vec_iff]; intro R
    refine ⟨√(max (2 * R) 0), fun x hx ↦ ?_⟩
    have hsq : √(max (2 * R) 0) ^ 2 ≤ (√(x ⬝ᵥ x)) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (max (2 * R) 0), Real.sqrt_nonneg (x ⬝ᵥ x)]
    have hdot_nn : 0 ≤ x ⬝ᵥ x := by simp [dotProduct, mul_self_nonneg]
    rw [Real.sq_sqrt (le_max_right _ _), Real.sq_sqrt hdot_nn] at hsq
    linarith [le_max_left (2 * R) 0]
  · have hdot_nn : 0 ≤ x₀ ⬝ᵥ x₀ := by simp [dotProduct, mul_self_nonneg]
    linarith
  · intro x₀ _; refine ⟨(0 : Matrix (Fin 1) (Fin 2) ℝ), by simp, ?_⟩
    have hx1 : controlMatRollout (fun x u : Fin 1 → ℝ ↦ (1 / 2 : ℝ) • x + u) x₀
        (0 : Matrix (Fin 1) (Fin 2) ℝ) 1 = (1 / 2 : ℝ) • x₀ := by
      rw [controlMatRollout_succ_of_lt _ _ _ (by omega), controlMatRollout_zero,
        controlMatCol_zero, add_zero]
    have hx2 : controlMatRollout (fun x u : Fin 1 → ℝ ↦ (1 / 2 : ℝ) • x + u) x₀
        (0 : Matrix (Fin 1) (Fin 2) ℝ) 2 = (1 / 4 : ℝ) • x₀ := by
      rw [controlMatRollout_succ_of_lt _ _ _ (by omega), hx1, controlMatCol_zero, add_zero,
        smul_smul]; norm_num
    have hdot_nn : 0 ≤ x₀ ⬝ᵥ x₀ := by simp [dotProduct, mul_self_nonneg]
    have hdot2 : ((1 / 4 : ℝ) • x₀) ⬝ᵥ ((1 / 4 : ℝ) • x₀) = (1 / 16 : ℝ) * (x₀ ⬝ᵥ x₀) := by
      simp [dotProduct, smul_eq_mul]; ring
    rw [Fin.sum_univ_two]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Matrix.cons_val_zero, Nat.one_mod,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hx1, hx2]
    rw [hdot2]; linarith

/-- Concrete non-vacuity witness showing `HasGeneralizedDCLF` holds for the `q = 0`,
`m = 2` system of `witness_isGeneralizedDCLFZero`. -/
theorem witness_hasGeneralizedDCLF :
    HasGeneralizedDCLF (fun x u : Fin 1 → ℝ ↦ (1 / 2 : ℝ) • x + u)
      Set.univ Set.univ 2 0 (fun z ↦ z.1 ⬝ᵥ z.1) :=
  ⟨![0, 2], isGeneralizedDCLF_zero_iff.mpr witness_isGeneralizedDCLFZero⟩

/-- Concrete non-vacuity witness showing `IsMPCFeasible` is inhabited at `Np = 2`,
`N = 2`, `m = 2`, `q = 0`, `x = fun _ ↦ 3`, and `u = 0` for the same system as
`witness_isGeneralizedDCLFZero`. -/
theorem witness_isMPCFeasible :
    IsMPCFeasible (fun x u : Fin 1 → ℝ ↦ (1 / 2 : ℝ) • x + u)
      Set.univ Set.univ Set.univ 2 2 2 0 ![0, 2]
      (fun z ↦ z.1 ⬝ᵥ z.1) (fun z ↦ (1 / 2 : ℝ) * (z.1 ⬝ᵥ z.1)) (fun _ ↦ 3) 0 0 := by
  have hlin : IsContinuousOriginDynamics (fun x u : Fin 1 → ℝ ↦ (1 / 2 : ℝ) • x + u)
      Set.univ Set.univ := by
    simpa [Matrix.smul_mulVec, Matrix.one_mulVec] using isContinuousOriginDynamics_linear
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hσ : IsADCWeightVec 2 ![0, 2] :=
    ⟨by omega, fun j ↦ by fin_cases j <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  rw [isMPCFeasible_iff_of_le (by omega)]
  refine ⟨by omega, by omega, by omega, by omega, Set.Subset.rfl, by simp, hlin, hσ,
    by simp, by simp, fun _ ↦ by simp, ?_⟩
  have hx1 : controlMatRollout (fun x u : Fin 1 → ℝ ↦ (1 / 2 : ℝ) • x + u)
      (fun _ : Fin 1 ↦ (3 : ℝ)) (0 : Matrix (Fin 1) (Fin 2) ℝ) 1 = fun _ ↦ (3 / 2 : ℝ) := by
    rw [controlMatRollout_succ_of_lt _ _ _ (by omega), controlMatRollout_zero,
      controlMatCol_zero, add_zero]; ext i; norm_num
  have hx2 : controlMatRollout (fun x u : Fin 1 → ℝ ↦ (1 / 2 : ℝ) • x + u)
      (fun _ : Fin 1 ↦ (3 : ℝ)) (0 : Matrix (Fin 1) (Fin 2) ℝ) 2 = fun _ ↦ (3 / 4 : ℝ) := by
    rw [controlMatRollout_succ_of_lt _ _ _ (by omega), hx1, controlMatCol_zero, add_zero]
    ext i; norm_num
  rw [Fin.sum_univ_two]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Matrix.cons_val_zero, Nat.one_mod,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, hx1, hx2, dotProduct, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton]; norm_num

/-- Concrete evaluation and nonnegativity witness for `mpcHorizonCost` at `Np = 2`,
`N = 2`, `x = fun _ ↦ 3`, and `u = 0` under quadratic stage and terminal costs. -/
theorem witness_mpcHorizonCost :
    0 ≤ mpcHorizonCost (fun x u : Fin 1 → ℝ ↦ (1 / 2 : ℝ) • x + u)
      (fun x u ↦ x ⬝ᵥ x + u ⬝ᵥ u) (fun x ↦ x ⬝ᵥ x) 2 (le_refl 2) (fun _ ↦ 3) 0 := by
  refine mpcHorizonCost_nonneg ?_ (fun x ↦ by simp [dotProduct, mul_self_nonneg]) (le_refl 2) _ _
  refine ⟨by simp [Function.uncurry], fun z hz ↦ ?_⟩; dsimp only [Function.uncurry]
  have h1 : 0 ≤ z.1 ⬝ᵥ z.1 := by simp [dotProduct, mul_self_nonneg]
  have h2 : 0 ≤ z.2 ⬝ᵥ z.2 := by simp [dotProduct, mul_self_nonneg]
  by_contra hle; have hz0 : z.1 ⬝ᵥ z.1 = 0 ∧ z.2 ⬝ᵥ z.2 = 0 := ⟨by linarith, by linarith⟩
  exact hz (Prod.ext (funext fun i ↦ by fin_cases i; simpa [dotProduct] using hz0.1)
    (funext fun i ↦ by fin_cases i; simpa [dotProduct] using hz0.2))

/-- Concrete non-vacuity witness for `IsGeneralizedDCLFPos` (`q = 1`, `m = 1`) on
`Fin 1 → ℝ` with `f x u = (1 / 2 : ℝ) • x + u`, `σ = ![1]`, and `V = vecMatNormSq`. -/
theorem witness_isGeneralizedDCLFPos :
    IsGeneralizedDCLFPos (fun x u : Fin 1 → ℝ ↦ (1 / 2 : ℝ) • x + u)
      Set.univ Set.univ 1 1 ![1] vecMatNormSq := by
  have hcont : Continuous (vecMatNormSq : (Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ → ℝ) := by
    simp only [vecMatNormSq_def]; fun_prop
  have hpd : IsPosDefFun (vecMatNormSq : (Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ → ℝ) :=
    ⟨vecMatNormSq_zero, fun z hz ↦
      lt_of_le_of_ne (vecMatNormSq_nonneg z) (Ne.symm (mt (vecMatNormSq_eq_zero_iff z).mp hz))⟩
  have hσ : IsADCWeightVec 1 ![1] := ⟨by omega, fun j ↦ by fin_cases j; norm_num, by norm_num⟩
  refine ⟨by omega, hcont, hpd, hσ, fun z ↦ (1 / 2 : ℝ) * vecMatNormSq z,
    continuous_const.mul hcont, ?_, ⟨by simp, fun z hz ↦ mul_pos (by norm_num) (hpd.pos hz)⟩,
    fun x₀ u₀ _ ↦ by linarith [vecMatNormSq_nonneg (x₀, u₀)], ?_⟩
  · rw [isRadiallyUnbounded_vecMat_iff]; intro R
    refine ⟨√(max (2 * R) 0), fun x u hx ↦ ?_⟩
    have hsq : √(max (2 * R) 0) ^ 2 ≤ (vecMatNorm (x, u)) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (max (2 * R) 0), vecMatNorm_nonneg (x, u)]
    rw [Real.sq_sqrt (le_max_right _ _), sq_vecMatNorm] at hsq; linarith [le_max_left (2 * R) 0]
  · intro x₀ u₀ _; refine ⟨(0 : Matrix (Fin 1) (Fin 2) ℝ), fun _ ↦ by simp, ?_⟩
    have hx1 : controlMatRollout (fun x u : Fin 1 → ℝ ↦ (1 / 2 : ℝ) • x + u) x₀
        (0 : Matrix (Fin 1) (Fin 2) ℝ) 1 = (1 / 2 : ℝ) • x₀ := by
      rw [controlMatRollout_succ_of_lt _ _ _ (by omega), controlMatRollout_zero,
        controlMatCol_zero, add_zero]
    have hsub : controlMatSubseq (0 : Matrix (Fin 1) (Fin 2) ℝ) 1 1 (by omega) = 0 := by
      ext i j; simp
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      Finset.sum_singleton, Matrix.cons_val_fin_one, hx1, hsub, Nat.cast_one, div_one, one_mul]
    have hsq : vecMatNormSq (((1 / 2 : ℝ) • x₀), (0 : Matrix (Fin 1) (Fin 1) ℝ)) =
        (1 / 4 : ℝ) * (x₀ ⬝ᵥ x₀) := by simp [vecMatNormSq_apply, dotProduct, smul_eq_mul]; ring
    have hu0_nn : 0 ≤ ∑ i : Fin 1, ∑ j : Fin 1, (u₀ i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hx0_nn : 0 ≤ x₀ ⬝ᵥ x₀ := by simp [dotProduct, mul_self_nonneg]
    rw [hsq, vecMatNormSq_apply]; linarith

/-- Sharpness witness for `exists_descentIndex_of_adc`: dropping the weight-average
constraint `1 ≤ (∑ j, σ j) / m` allows `0 < m`, `∀ j, 0 ≤ σ j`, `0 ≤ V x₀ - α x₀`, and the
average decrease inequality to hold while every individual index `l : Fin m` fails the step
descent inequality. -/
theorem exists_not_descentIndex_without_weight_sum_ge :
    ∃ (m : ℕ) (σ : Fin m → ℝ) (V α : ℝ → ℝ) (x₀ : ℝ) (x : Fin m → ℝ),
      0 < m ∧ (∀ j, 0 ≤ σ j) ∧ ¬ IsADCWeightVec m σ ∧
        0 ≤ V x₀ - α x₀ ∧ (∑ j : Fin m, σ j * V (x j)) / m - V x₀ ≤ -α x₀ ∧
        ¬ ∃ l : Fin m, V (x l) - V x₀ ≤ -α x₀ := by
  refine ⟨2, ![0, 1], id, fun y ↦ y / 2, 2, fun _ ↦ (3 / 2 : ℝ),
    by omega, fun j ↦ by fin_cases j <;> norm_num, ?_, by norm_num, ?_, ?_⟩
  · intro hσ; have hsum := hσ.sum_ge; norm_num [Fin.sum_univ_two] at hsum
  · norm_num [Fin.sum_univ_two]
  · rintro ⟨l, hl⟩; norm_num at hl

end Witnesses

end Papers.arxiv_2404_07870
