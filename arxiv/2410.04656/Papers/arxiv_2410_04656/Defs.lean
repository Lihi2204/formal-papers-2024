module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Huerta, "Nonuniform complete
   observability; preservation by output feedback and duality results", arXiv:2410.04656,
   https://arxiv.org/abs/2410.04656. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Bornology.Basic
public import Papers.arxiv_2410_04656.UniquenessAndDuhamel

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Core Definitions for Nonuniform Bounded Growth, Controllability, Observability, and Detectability

This module defines the Section 2–5 predicates, Gramians, and basic APIs for `arXiv:2410.04656v1`:
the bounded-set map class $\mathcal{B}$, nonuniform bounded growth, controllability Gramians $W$
and $K$, nonuniform complete controllability (NUCC), the nonuniform Kalman property, nonuniform
complete observability (NUCO), uniform exponential stability, and uniform exponential detectability.

## Main declarations

* `Papers.arxiv_2410_04656.MapsBoundedToBounded`: class $\mathcal{B}$ of scalar functions
  mapping bounded sets to bounded sets.
* `Papers.arxiv_2410_04656.HasNonuniformBoundedGrowthOn`,
  `Papers.arxiv_2410_04656.HasNonuniformBoundedGrowthWith`,
  `Papers.arxiv_2410_04656.HasNonuniformBoundedGrowth`: nonuniform bounded growth on $J$ and on
  $[0, +\infty)$.
* `Papers.arxiv_2410_04656.controllabilityGramian`,
  `Papers.arxiv_2410_04656.pushedControllabilityGramian`,
  `Papers.arxiv_2410_04656.HasControllabilityGramianWAt`,
  `Papers.arxiv_2410_04656.HasControllabilityGramianKAt`,
  `Papers.arxiv_2410_04656.HasControllabilityGramianW`,
  `Papers.arxiv_2410_04656.HasControllabilityGramianK`, `Papers.arxiv_2410_04656.IsNUCC`,
  `Papers.arxiv_2410_04656.IsUniformSigmaNUCC`,
  `Papers.arxiv_2410_04656.HasNonuniformKalmanProperty`.
* `Papers.arxiv_2410_04656.IsNUCO`, `Papers.arxiv_2410_04656.IsUniformlyExpStable`,
  `Papers.arxiv_2410_04656.IsUniformlyExpDetectable`.

## Source correspondence

* Section 1.3 (line 187): class $\mathcal{B}$ (`MapsBoundedToBounded`).
* Section 2 (Definitions 2.1–2.2, `\eqref{alpha0alpha1}`, `\eqref{K}`, `\eqref{crec-acot}`):
  nonuniform bounded growth, controllability Gramians $W$ and $K$, NUCC, and nonuniform Kalman
  property.
* Sections 3 & 5 (Definitions 3.1 & 5.1, `\eqref{RelacionObsCont}`, `\eqref{SistError}`): NUCO,
  Gramian duality, uniform exponential stability, and uniform exponential detectability.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2410_04656

section Section2BoundedSets

/-- Class $\mathcal{B}$ of scalar functions mapping bounded sets to bounded sets. -/
@[expose] def MapsBoundedToBounded (α : ℝ → ℝ) : Prop :=
  ∀ S : Set ℝ, Bornology.IsBounded S → Bornology.IsBounded (α '' S)
/-- Definitional unfolding of `MapsBoundedToBounded`. -/
theorem mapsBoundedToBounded_def (α : ℝ → ℝ) :
    MapsBoundedToBounded α = ∀ S : Set ℝ, Bornology.IsBounded S → Bornology.IsBounded (α '' S) :=
  rfl
/-- Characterization of `MapsBoundedToBounded`. -/
@[simp, grind =] theorem mapsBoundedToBounded_iff (α : ℝ → ℝ) :
    MapsBoundedToBounded α ↔ ∀ S : Set ℝ, Bornology.IsBounded S → Bornology.IsBounded (α '' S) :=
  Iff.rfl
/-- Every continuous function $\alpha : \mathbb{R} \to \mathbb{R}$ belongs to $\mathcal{B}$. -/
theorem mapsBoundedToBounded_of_continuous {α : ℝ → ℝ} (hα : Continuous α) :
    MapsBoundedToBounded α := fun _ hS ↦
  ((Metric.isCompact_of_isClosed_isBounded isClosed_closure hS.closure).image hα).isBounded.subset
    (Set.image_mono subset_closure)

end Section2BoundedSets

section Section2Controllability

private lemma intervalIntegrable_of_mem_Icc {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    {a b p q : ℝ} (hg : IntegrableOn g (Set.Icc a b)) (hp : p ∈ Set.Icc a b)
    (hq : q ∈ Set.Icc a b) : IntervalIntegrable g volume p q := by
  rcases le_total p q with hpq | hqp
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).mpr
      (hg.mono_set (Set.Icc_subset_Icc hp.1 hq.2))
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hqp).mpr
      (hg.mono_set (Set.Icc_subset_Icc hq.1 hp.2))).symm

private noncomputable def matrixMulRightCLM {l n m : Type*} [Fintype l] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (R : Matrix n m ℝ) : Matrix l n ℝ →L[ℝ] Matrix l m ℝ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ X * R, map_add' := fun X Y ↦ Matrix.add_mul X Y R,
      map_smul' := fun c X ↦ Matrix.smul_mul c X R }
    ‖R‖ fun X ↦ (Matrix.l2_opNorm_mul X R).trans_eq (mul_comm _ _)

private noncomputable def matrixMulLeftCLM {l n m : Type*} [Fintype l] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (L : Matrix l n ℝ) : Matrix n m ℝ →L[ℝ] Matrix l m ℝ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ L * X, map_add' := fun X Y ↦ Matrix.mul_add L X Y,
      map_smul' := fun c X ↦ Matrix.mul_smul L c X }
    ‖L‖ fun X ↦ Matrix.l2_opNorm_mul L X

private noncomputable def matrixTransposeLI {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] : Matrix m n ℝ →ₗᵢ[ℝ] Matrix n m ℝ where
  toLinearMap := (Matrix.transposeLinearEquiv m n ℝ ℝ).toLinearMap
  norm_map' M := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

private noncomputable def quadFormCLM {n : Type*} [Fintype n] (v : n → ℝ) :
    Matrix n n ℝ →L[ℝ] ℝ :=
  let _ : FiniteDimensional ℝ (Matrix n n ℝ) :=
    FiniteDimensional.of_injective (LinearEquiv.refl ℝ (n → n → ℝ)).toLinearMap
      (LinearEquiv.refl ℝ (n → n → ℝ)).injective
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ v ⬝ᵥ (M *ᵥ v),
      map_add' := fun _ _ ↦ by rw [Matrix.add_mulVec, dotProduct_add],
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }

private lemma posSemidef_intervalIntegral_gramian {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] {F : ℝ → Matrix k n ℝ} {G : ℝ → Matrix n n ℝ} {a b : ℝ} (hab : a ≤ b)
    (hFG : ∀ s, G s = (F s)ᵀ * F s) (hint : IntervalIntegrable G volume a b) :
    (∫ s in a..b, G s).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ ?_⟩
  · change (matrixTransposeLI (m := n) (n := n)) (∫ s in a..b, G s) = _
    rw [← (matrixTransposeLI (m := n) (n := n)).intervalIntegral_comp_comm]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [hFG s]
      change ((F s)ᵀ * F s)ᵀ = _
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [star_trivial]
    change quadFormCLM v (∫ s in a..b, G s) ≥ 0
    rw [← (quadFormCLM v).intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_nonneg hab fun s _ ↦ ?_
    change 0 ≤ v ⬝ᵥ (G s *ᵥ v)
    rw [hFG s, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]

/-- Nonuniform bounded growth of $\dot{x}(t) = A(t) x(t)$ on $J \subseteq [0, +\infty)$. -/
@[expose] def HasNonuniformBoundedGrowthOn (A : ℝ → Matrix n n ℝ) (J : Set ℝ) : Prop :=
  J ⊆ Set.Ici 0 ∧ ∃ K₀ a ε : ℝ, 0 < K₀ ∧ 0 < a ∧ 0 < ε ∧ ∀ t ∈ J, ∀ τ ∈ J,
    ‖transitionMatrix A t τ‖ ≤ K₀ * Real.exp (ε * τ) * Real.exp (a * |t - τ|)
/-- Definitional unfolding of `HasNonuniformBoundedGrowthOn`. -/
theorem hasNonuniformBoundedGrowthOn_def (A : ℝ → Matrix n n ℝ) (J : Set ℝ) :
    HasNonuniformBoundedGrowthOn A J =
      (J ⊆ Set.Ici 0 ∧ ∃ K₀ a ε : ℝ, 0 < K₀ ∧ 0 < a ∧ 0 < ε ∧ ∀ t ∈ J, ∀ τ ∈ J,
        ‖transitionMatrix A t τ‖ ≤ K₀ * Real.exp (ε * τ) * Real.exp (a * |t - τ|)) := rfl
/-- Characterization of `HasNonuniformBoundedGrowthOn`. -/
@[simp, grind =] theorem hasNonuniformBoundedGrowthOn_iff (A : ℝ → Matrix n n ℝ) (J : Set ℝ) :
    HasNonuniformBoundedGrowthOn A J ↔
      J ⊆ Set.Ici 0 ∧ ∃ K₀ a ε : ℝ, 0 < K₀ ∧ 0 < a ∧ 0 < ε ∧ ∀ t ∈ J, ∀ τ ∈ J,
        ‖transitionMatrix A t τ‖ ≤ K₀ * Real.exp (ε * τ) * Real.exp (a * |t - τ|) := Iff.rfl

/-- Nonuniform bounded growth of $\dot{x}(t) = A(t) x(t)$ on $[0, +\infty)$ with constants
$(K_0, a, \varepsilon)$. -/
@[expose] def HasNonuniformBoundedGrowthWith (A : ℝ → Matrix n n ℝ) (K₀ a ε : ℝ) : Prop :=
  0 < K₀ ∧ 0 < a ∧ 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → ∀ τ : ℝ, 0 ≤ τ →
    ‖transitionMatrix A t τ‖ ≤ K₀ * Real.exp (ε * τ) * Real.exp (a * |t - τ|)
/-- Definitional unfolding of `HasNonuniformBoundedGrowthWith`. -/
theorem hasNonuniformBoundedGrowthWith_def (A : ℝ → Matrix n n ℝ) (K₀ a ε : ℝ) :
    HasNonuniformBoundedGrowthWith A K₀ a ε =
      (0 < K₀ ∧ 0 < a ∧ 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → ∀ τ : ℝ, 0 ≤ τ →
        ‖transitionMatrix A t τ‖ ≤ K₀ * Real.exp (ε * τ) * Real.exp (a * |t - τ|)) := rfl
/-- Characterization of `HasNonuniformBoundedGrowthWith`. -/
@[simp, grind =] theorem hasNonuniformBoundedGrowthWith_iff (A : ℝ → Matrix n n ℝ) (K₀ a ε : ℝ) :
    HasNonuniformBoundedGrowthWith A K₀ a ε ↔
      0 < K₀ ∧ 0 < a ∧ 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → ∀ τ : ℝ, 0 ≤ τ →
        ‖transitionMatrix A t τ‖ ≤ K₀ * Real.exp (ε * τ) * Real.exp (a * |t - τ|) := Iff.rfl

/-- Nonuniform bounded growth of $\dot{x}(t) = A(t) x(t)$ on $[0, +\infty)$. -/
@[expose] def HasNonuniformBoundedGrowth (A : ℝ → Matrix n n ℝ) : Prop :=
  ∃ K₀ a ε : ℝ, HasNonuniformBoundedGrowthWith A K₀ a ε
/-- Definitional unfolding of `HasNonuniformBoundedGrowth`. -/
theorem hasNonuniformBoundedGrowth_def (A : ℝ → Matrix n n ℝ) :
    HasNonuniformBoundedGrowth A = ∃ K₀ a ε : ℝ, HasNonuniformBoundedGrowthWith A K₀ a ε := rfl
/-- Characterization of `HasNonuniformBoundedGrowth`. -/
@[simp, grind =] theorem hasNonuniformBoundedGrowth_iff (A : ℝ → Matrix n n ℝ) :
    HasNonuniformBoundedGrowth A ↔ ∃ K₀ a ε : ℝ, HasNonuniformBoundedGrowthWith A K₀ a ε := Iff.rfl
/-- Equivalence between `HasNonuniformBoundedGrowth A` and
`HasNonuniformBoundedGrowthOn A (Set.Ici 0)`. -/
theorem hasNonuniformBoundedGrowth_iff_on_Ici (A : ℝ → Matrix n n ℝ) :
    HasNonuniformBoundedGrowth A ↔ HasNonuniformBoundedGrowthOn A (Set.Ici 0) := by
  simp [HasNonuniformBoundedGrowth, HasNonuniformBoundedGrowthWith, HasNonuniformBoundedGrowthOn]

/-- Controllability Gramian $W(t_0, t_1) = \int_{t_0}^{t_1} \Phi_A(t_0, s)\,B(s)\,B(s)^\top
\Phi_A(t_0, s)^\top\,ds$. -/
@[expose] noncomputable def controllabilityGramian (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ)
    (t₀ t₁ : ℝ) : Matrix n n ℝ :=
  ∫ s in t₀..t₁, transitionMatrix A t₀ s * B s * (B s)ᵀ * (transitionMatrix A t₀ s)ᵀ
/-- Definitional integral formula for `controllabilityGramian`. -/
theorem controllabilityGramian_def (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ) (t₀ t₁ : ℝ) :
    controllabilityGramian A B t₀ t₁ =
      ∫ s in t₀..t₁, transitionMatrix A t₀ s * B s * (B s)ᵀ * (transitionMatrix A t₀ s)ᵀ := rfl
/-- On $[t_0, t_0]$, `controllabilityGramian` vanishes. -/
@[simp, grind =] theorem controllabilityGramian_self (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ)
    (t₀ : ℝ) : controllabilityGramian A B t₀ t₀ = 0 := by simp [controllabilityGramian]

/-- Exact Gramian duality $W_{(A, B)}(t_0, t_1) = M_{(-A^\top, B^\top)}(t_0, t_1)$. -/
theorem controllabilityGramian_eq_observabilityGramian_dual (A : ℝ → Matrix n n ℝ)
    (B : ℝ → Matrix n p ℝ) (t₀ t₁ : ℝ) :
    controllabilityGramian A B t₀ t₁ =
      observabilityGramian (fun r ↦ -(A r)ᵀ) (fun r ↦ (B r)ᵀ) t₀ t₁ :=
  intervalIntegral.integral_congr fun _ _ ↦ by
    rw [transitionMatrix_neg_transpose, Matrix.transpose_transpose, Matrix.transpose_transpose]

/-- Pushed-forward controllability Gramian $K(t, t + \sigma) = \Phi_A(t + \sigma, t)\,
W(t, t + \sigma)\,\Phi_A(t + \sigma, t)^\top$. -/
@[expose] noncomputable def pushedControllabilityGramian (A : ℝ → Matrix n n ℝ)
    (B : ℝ → Matrix n p ℝ) (t σ : ℝ) : Matrix n n ℝ :=
  transitionMatrix A (t + σ) t * controllabilityGramian A B t (t + σ) *
    (transitionMatrix A (t + σ) t)ᵀ
/-- Definitional formula for `pushedControllabilityGramian`. -/
theorem pushedControllabilityGramian_def (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ) (t σ : ℝ) :
    pushedControllabilityGramian A B t σ =
      transitionMatrix A (t + σ) t * controllabilityGramian A B t (t + σ) *
        (transitionMatrix A (t + σ) t)ᵀ := rfl
/-- At horizon $\sigma = 0$, `pushedControllabilityGramian` vanishes. -/
@[simp, grind =] theorem pushedControllabilityGramian_zero (A : ℝ → Matrix n n ℝ)
    (B : ℝ → Matrix n p ℝ) (t : ℝ) :
    pushedControllabilityGramian A B t 0 = 0 := by simp [pushedControllabilityGramian]

private lemma ctrlIntegrand_eq_transpose_mul_self (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ)
    (r s : ℝ) : transitionMatrix A r s * B s * (B s)ᵀ * (transitionMatrix A r s)ᵀ =
      ((B s)ᵀ * (transitionMatrix A r s)ᵀ)ᵀ * ((B s)ᵀ * (transitionMatrix A r s)ᵀ) := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

private lemma integrableOn_ctrlIntegrand [DecidableEq p] {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n p ℝ} (_hA : IsLocBoundedMeasurable A) (hB : IsLocBoundedMeasurable B)
    (r : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn (fun s ↦ transitionMatrix A r s * B s * (B s)ᵀ * (transitionMatrix A r s)ᵀ)
      (Set.Icc a b) :=
  ((((IsLocBoundedMeasurable.of_continuous (continuous_transitionMatrix_snd A r)).mul hB).mul
    hB.transpose).mul (IsLocBoundedMeasurable.of_continuous
      (continuous_transitionMatrix_snd A r).matrix_transpose)).integrableOn_Icc ha hab

/-- Transposing `controllabilityGramian` leaves it invariant. -/
@[simp] theorem transpose_controllabilityGramian (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ)
    (t₀ t₁ : ℝ) : (controllabilityGramian A B t₀ t₁)ᵀ = controllabilityGramian A B t₀ t₁ := by
  rw [controllabilityGramian_eq_observabilityGramian_dual, transpose_observabilityGramian]
/-- Symmetry of `controllabilityGramian`. -/
theorem isSymm_controllabilityGramian (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ) (t₀ t₁ : ℝ) :
    (controllabilityGramian A B t₀ t₁).IsSymm := transpose_controllabilityGramian A B t₀ t₁
/-- Hermitian symmetry of `controllabilityGramian`. -/
theorem isHermitian_controllabilityGramian (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ)
    (t₀ t₁ : ℝ) : (controllabilityGramian A B t₀ t₁).IsHermitian := by
  rw [controllabilityGramian_eq_observabilityGramian_dual]
  exact isHermitian_observabilityGramian _ _ _ _

/-- Quadratic-form identity $v^\top W(t_0, t_1) v = \int_{t_0}^{t_1}
\|B(s)^\top \Phi_A(t_0, s)^\top v\|_2^2\,ds$. -/
theorem dotProduct_controllabilityGramian_mulVec [DecidableEq p] {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n p ℝ} (hA : IsLocBoundedMeasurable A) (hB : IsLocBoundedMeasurable B)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁) (v : n → ℝ) :
    v ⬝ᵥ (controllabilityGramian A B t₀ t₁ *ᵥ v) =
      ∫ s in t₀..t₁,
        ‖(EuclideanSpace.equiv p ℝ).symm ((B s)ᵀ *ᵥ ((transitionMatrix A t₀ s)ᵀ *ᵥ v))‖ ^ 2 := by
  rw [controllabilityGramian_eq_observabilityGramian_dual,
    dotProduct_observabilityGramian_mulVec hA.transpose.neg hB.transpose ht₀ ht₁ v]
  exact intervalIntegral.integral_congr fun _ _ ↦ by rw [transitionMatrix_neg_transpose]

/-- Positive semidefiniteness of $W(t_0, t_1)$ for $0 \le t_0 \le t_1$. -/
theorem posSemidef_controllabilityGramian [DecidableEq p] {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n p ℝ} (hA : IsLocBoundedMeasurable A) (hB : IsLocBoundedMeasurable B)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁) : (controllabilityGramian A B t₀ t₁).PosSemidef := by
  rw [controllabilityGramian_eq_observabilityGramian_dual]
  exact posSemidef_observabilityGramian hA.transpose.neg hB.transpose ht₀ ht

/-- Loewner monotonicity of `controllabilityGramian` in its upper endpoint. -/
theorem controllabilityGramian_mono_right [DecidableEq p] {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n p ℝ} (hA : IsLocBoundedMeasurable A) (hB : IsLocBoundedMeasurable B)
    {t₀ t₁ t₂ : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : t₀ ≤ t₁) (ht₂ : t₁ ≤ t₂) :
    controllabilityGramian A B t₀ t₁ ≤ controllabilityGramian A B t₀ t₂ := by
  simp only [controllabilityGramian_eq_observabilityGramian_dual]
  exact observabilityGramian_mono_right hA.transpose.neg hB.transpose ht₀ ht₁ ht₂

/-- Integral representation $K(t, t + \sigma) = \int_t^{t + \sigma} \Phi_A(t + \sigma, s)\,
B(s)\,B(s)^\top \Phi_A(t + \sigma, s)^\top\,ds$. -/
theorem pushedControllabilityGramian_eq_integral [DecidableEq p] {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n p ℝ} (hA : IsLocBoundedMeasurable A) (hB : IsLocBoundedMeasurable B)
    {t σ : ℝ} (ht : 0 ≤ t) (htσ : 0 ≤ t + σ) :
    pushedControllabilityGramian A B t σ =
      ∫ s in t..(t + σ),
        transitionMatrix A (t + σ) s * B s * (B s)ᵀ * (transitionMatrix A (t + σ) s)ᵀ := by
  have hint := intervalIntegrable_of_mem_Icc
    (integrableOn_ctrlIntegrand hA hB t (le_min ht htσ) (min_le_max (a := t) (b := t + σ)))
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  set Φ := transitionMatrix A (t + σ) t
  have hL := (matrixMulLeftCLM (m := n) Φ).intervalIntegral_comp_comm hint
  have hint_L : IntervalIntegrable (fun s ↦ matrixMulLeftCLM (m := n) Φ
      (transitionMatrix A t s * B s * (B s)ᵀ * (transitionMatrix A t s)ᵀ)) volume t (t + σ) :=
    ⟨(matrixMulLeftCLM (m := n) Φ).integrable_comp hint.1,
      (matrixMulLeftCLM (m := n) Φ).integrable_comp hint.2⟩
  have hR := (matrixMulRightCLM (l := n) Φᵀ).intervalIntegral_comp_comm hint_L
  change matrixMulRightCLM (l := n) Φᵀ (matrixMulLeftCLM (m := n) Φ
    (∫ s in t..(t + σ), transitionMatrix A t s * B s * (B s)ᵀ * (transitionMatrix A t s)ᵀ)) = _
  rw [← hL, ← hR]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change (Φ * (transitionMatrix A t s * B s * (B s)ᵀ * (transitionMatrix A t s)ᵀ)) * Φᵀ = _
  have htr : (transitionMatrix A t s)ᵀ * Φᵀ = (transitionMatrix A (t + σ) s)ᵀ := by
    rw [← Matrix.transpose_mul, transitionMatrix_mul]
  calc (Φ * (transitionMatrix A t s * B s * (B s)ᵀ * (transitionMatrix A t s)ᵀ)) * Φᵀ
    _ = ((Φ * transitionMatrix A t s) * B s * (B s)ᵀ) * ((transitionMatrix A t s)ᵀ * Φᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [transitionMatrix_mul, htr]

/-- Transposing `pushedControllabilityGramian` leaves it invariant. -/
@[simp] theorem transpose_pushedControllabilityGramian (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ)
    (t σ : ℝ) : (pushedControllabilityGramian A B t σ)ᵀ = pushedControllabilityGramian A B t σ := by
  dsimp only [pushedControllabilityGramian]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    transpose_controllabilityGramian, Matrix.mul_assoc]
/-- Symmetry of `pushedControllabilityGramian`. -/
theorem isSymm_pushedControllabilityGramian (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ)
    (t σ : ℝ) : (pushedControllabilityGramian A B t σ).IsSymm :=
  transpose_pushedControllabilityGramian A B t σ
/-- Hermitian symmetry of `pushedControllabilityGramian`. -/
theorem isHermitian_pushedControllabilityGramian (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ)
    (t σ : ℝ) : (pushedControllabilityGramian A B t σ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact transpose_pushedControllabilityGramian A B t σ

/-- Positive semidefiniteness of $K(t, t + \sigma)$ for $t \ge 0$ and $\sigma \ge 0$. -/
theorem posSemidef_pushedControllabilityGramian [DecidableEq p] {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n p ℝ} (hA : IsLocBoundedMeasurable A) (hB : IsLocBoundedMeasurable B)
    {t σ : ℝ} (ht : 0 ≤ t) (hσ : 0 ≤ σ) : (pushedControllabilityGramian A B t σ).PosSemidef := by
  rw [pushedControllabilityGramian_eq_integral hA hB ht (by linarith)]
  exact posSemidef_intervalIntegral_gramian (by linarith)
    (ctrlIntegrand_eq_transpose_mul_self A B (t + σ))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
      (integrableOn_ctrlIntegrand hA hB (t + σ) ht (by linarith)))

/-- Loewner anti-monotonicity of $\int_t^T \Phi_A(T, s)\,B(s)\,B(s)^\top \Phi_A(T, s)^\top\,ds$
with respect to $t \in [0, T]$. -/
theorem integral_transitionMatrix_mul_anti_left [DecidableEq p] {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n p ℝ} (hA : IsLocBoundedMeasurable A) (hB : IsLocBoundedMeasurable B)
    {t₁ t₂ T : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T) :
    (∫ s in t₂..T, transitionMatrix A T s * B s * (B s)ᵀ * (transitionMatrix A T s)ᵀ) ≤
      ∫ s in t₁..T, transitionMatrix A T s * B s * (B s)ᵀ * (transitionMatrix A T s)ᵀ := by
  rw [Matrix.le_iff]
  have hint := integrableOn_ctrlIntegrand hA hB T ht₁ (ht₁₂.trans ht₂T)
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_mem_Icc hint ⟨le_rfl, ht₁₂.trans ht₂T⟩ ⟨ht₁₂, ht₂T⟩)
    (intervalIntegrable_of_mem_Icc hint ⟨ht₁₂, ht₂T⟩ ⟨ht₁₂.trans ht₂T, le_rfl⟩)
  have hsub : (∫ s in t₁..T, transitionMatrix A T s * B s * (B s)ᵀ * (transitionMatrix A T s)ᵀ) -
      (∫ s in t₂..T, transitionMatrix A T s * B s * (B s)ᵀ * (transitionMatrix A T s)ᵀ) =
      ∫ s in t₁..t₂, transitionMatrix A T s * B s * (B s)ᵀ * (transitionMatrix A T s)ᵀ := by
    rw [← hadj]; abel
  rw [hsub]
  exact posSemidef_intervalIntegral_gramian ht₁₂ (ctrlIntegrand_eq_transpose_mul_self A B T)
    (intervalIntegrable_of_mem_Icc hint ⟨le_rfl, ht₁₂.trans ht₂T⟩ ⟨ht₁₂, ht₂T⟩)

/-- Loewner anti-monotonicity of $K(t, T)$ in $t$ for $0 \le t_1 \le t_2 \le T$. -/
theorem pushedControllabilityGramian_sub_anti_left [DecidableEq p] {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n p ℝ} (hA : IsLocBoundedMeasurable A) (hB : IsLocBoundedMeasurable B)
    {t₁ t₂ T : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T) :
    pushedControllabilityGramian A B t₂ (T - t₂) ≤
      pushedControllabilityGramian A B t₁ (T - t₁) := by
  rw [pushedControllabilityGramian_eq_integral hA hB (ht₁.trans ht₁₂) (by linarith),
    pushedControllabilityGramian_eq_integral hA hB ht₁ (by linarith)]
  simpa only [add_sub_cancel] using integral_transitionMatrix_mul_anti_left hA hB ht₁ ht₁₂ ht₂T

/-- Quadratic-form characterization of $c I \le W(t_0, t_1)$. -/
theorem smul_one_le_controllabilityGramian_iff (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ)
    (t₀ t₁ c : ℝ) :
    c • (1 : Matrix n n ℝ) ≤ controllabilityGramian A B t₀ t₁ ↔
      ∀ v : n → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (controllabilityGramian A B t₀ t₁ *ᵥ v) := by
  simp only [controllabilityGramian_eq_observabilityGramian_dual,
    smul_one_le_observabilityGramian_iff]

/-- Quadratic-form characterization of $W(t_0, t_1) \le c I$. -/
theorem controllabilityGramian_le_smul_one_iff (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ)
    (t₀ t₁ c : ℝ) :
    controllabilityGramian A B t₀ t₁ ≤ c • (1 : Matrix n n ℝ) ↔
      ∀ v : n → ℝ, v ⬝ᵥ (controllabilityGramian A B t₀ t₁ *ᵥ v) ≤ c * (v ⬝ᵥ v) := by
  simp only [controllabilityGramian_eq_observabilityGramian_dual,
    observabilityGramian_le_smul_one_iff]

/-- Quadratic-form characterization of $c I \le K(t, t + \sigma)$. -/
theorem smul_one_le_pushedControllabilityGramian_iff (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ)
    (t σ c : ℝ) :
    c • (1 : Matrix n n ℝ) ≤ pushedControllabilityGramian A B t σ ↔
      ∀ v : n → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (pushedControllabilityGramian A B t σ *ᵥ v) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hherm : (pushedControllabilityGramian A B t σ - c • (1 : Matrix n n ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, transpose_pushedControllabilityGramian]
  refine ⟨fun ⟨_, h⟩ v ↦ ?_, fun h ↦ ⟨hherm, fun v ↦ ?_⟩⟩
  · have hv := h v
    rwa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] at hv
  · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg]
    exact h v

/-- Quadratic-form characterization of $K(t, t + \sigma) \le c I$. -/
theorem pushedControllabilityGramian_le_smul_one_iff (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ)
    (t σ c : ℝ) :
    pushedControllabilityGramian A B t σ ≤ c • (1 : Matrix n n ℝ) ↔
      ∀ v : n → ℝ, v ⬝ᵥ (pushedControllabilityGramian A B t σ *ᵥ v) ≤ c * (v ⬝ᵥ v) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hherm : (c • (1 : Matrix n n ℝ) - pushedControllabilityGramian A B t σ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, transpose_pushedControllabilityGramian]
  refine ⟨fun ⟨_, h⟩ v ↦ ?_, fun h ↦ ⟨hherm, fun v ↦ ?_⟩⟩
  · have hv := h v
    rwa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] at hv
  · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg]
    exact h v

/-- Nonuniform Gramian sandwich condition on $W(t, t + \sigma)$ with threshold $\sigma_0$. -/
@[expose] def HasControllabilityGramianWAt (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ)
    (σ₀ : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → 0 < σ₀ t) ∧ ∃ μ₀ μ₁ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧
    ∃ α₀ α₁ : ℝ → ℝ, (∀ s : ℝ, 0 ≤ s → 0 < α₀ s) ∧ (∀ s : ℝ, 0 ≤ s → 0 < α₁ s) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ σ : ℝ, σ₀ t ≤ σ →
        (Real.exp (-2 * μ₀ * t) * α₀ σ) • (1 : Matrix n n ℝ) ≤
            controllabilityGramian A B t (t + σ) ∧
          controllabilityGramian A B t (t + σ) ≤
            (Real.exp (2 * μ₁ * t) * α₁ σ) • (1 : Matrix n n ℝ)
/-- Definitional unfolding of `HasControllabilityGramianWAt`. -/
theorem hasControllabilityGramianWAt_def (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ)
    (σ₀ : ℝ → ℝ) : HasControllabilityGramianWAt A B σ₀ =
      ((∀ t : ℝ, 0 ≤ t → 0 < σ₀ t) ∧ ∃ μ₀ μ₁ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧
        ∃ α₀ α₁ : ℝ → ℝ, (∀ s : ℝ, 0 ≤ s → 0 < α₀ s) ∧ (∀ s : ℝ, 0 ≤ s → 0 < α₁ s) ∧
          ∀ t : ℝ, 0 ≤ t → ∀ σ : ℝ, σ₀ t ≤ σ →
            (Real.exp (-2 * μ₀ * t) * α₀ σ) • (1 : Matrix n n ℝ) ≤
                controllabilityGramian A B t (t + σ) ∧
              controllabilityGramian A B t (t + σ) ≤
                (Real.exp (2 * μ₁ * t) * α₁ σ) • (1 : Matrix n n ℝ)) := rfl
/-- Characterization of `HasControllabilityGramianWAt`. -/
@[simp, grind =] theorem hasControllabilityGramianWAt_iff (A : ℝ → Matrix n n ℝ)
    (B : ℝ → Matrix n p ℝ) (σ₀ : ℝ → ℝ) : HasControllabilityGramianWAt A B σ₀ ↔
      (∀ t : ℝ, 0 ≤ t → 0 < σ₀ t) ∧ ∃ μ₀ μ₁ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧
        ∃ α₀ α₁ : ℝ → ℝ, (∀ s : ℝ, 0 ≤ s → 0 < α₀ s) ∧ (∀ s : ℝ, 0 ≤ s → 0 < α₁ s) ∧
          ∀ t : ℝ, 0 ≤ t → ∀ σ : ℝ, σ₀ t ≤ σ →
            (Real.exp (-2 * μ₀ * t) * α₀ σ) • (1 : Matrix n n ℝ) ≤
                controllabilityGramian A B t (t + σ) ∧
              controllabilityGramian A B t (t + σ) ≤
                (Real.exp (2 * μ₁ * t) * α₁ σ) • (1 : Matrix n n ℝ) := Iff.rfl

/-- Nonuniform Gramian sandwich condition on $K(t, t + \sigma)$ with threshold $\sigma_0$. -/
@[expose] def HasControllabilityGramianKAt (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ)
    (σ₀ : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → 0 < σ₀ t) ∧ ∃ μ₀' μ₁' : ℝ, 0 ≤ μ₀' ∧ 0 ≤ μ₁' ∧
    ∃ β₀ β₁ : ℝ → ℝ, (∀ s : ℝ, 0 ≤ s → 0 < β₀ s) ∧ (∀ s : ℝ, 0 ≤ s → 0 < β₁ s) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ σ : ℝ, σ₀ t ≤ σ →
        (Real.exp (-2 * μ₀' * t) * β₀ σ) • (1 : Matrix n n ℝ) ≤
            pushedControllabilityGramian A B t σ ∧
          pushedControllabilityGramian A B t σ ≤
            (Real.exp (2 * μ₁' * t) * β₁ σ) • (1 : Matrix n n ℝ)
/-- Definitional unfolding of `HasControllabilityGramianKAt`. -/
theorem hasControllabilityGramianKAt_def (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ)
    (σ₀ : ℝ → ℝ) : HasControllabilityGramianKAt A B σ₀ =
      ((∀ t : ℝ, 0 ≤ t → 0 < σ₀ t) ∧ ∃ μ₀' μ₁' : ℝ, 0 ≤ μ₀' ∧ 0 ≤ μ₁' ∧
        ∃ β₀ β₁ : ℝ → ℝ, (∀ s : ℝ, 0 ≤ s → 0 < β₀ s) ∧ (∀ s : ℝ, 0 ≤ s → 0 < β₁ s) ∧
          ∀ t : ℝ, 0 ≤ t → ∀ σ : ℝ, σ₀ t ≤ σ →
            (Real.exp (-2 * μ₀' * t) * β₀ σ) • (1 : Matrix n n ℝ) ≤
                pushedControllabilityGramian A B t σ ∧
              pushedControllabilityGramian A B t σ ≤
                (Real.exp (2 * μ₁' * t) * β₁ σ) • (1 : Matrix n n ℝ)) := rfl
/-- Characterization of `HasControllabilityGramianKAt`. -/
@[simp, grind =] theorem hasControllabilityGramianKAt_iff (A : ℝ → Matrix n n ℝ)
    (B : ℝ → Matrix n p ℝ) (σ₀ : ℝ → ℝ) : HasControllabilityGramianKAt A B σ₀ ↔
      (∀ t : ℝ, 0 ≤ t → 0 < σ₀ t) ∧ ∃ μ₀' μ₁' : ℝ, 0 ≤ μ₀' ∧ 0 ≤ μ₁' ∧
        ∃ β₀ β₁ : ℝ → ℝ, (∀ s : ℝ, 0 ≤ s → 0 < β₀ s) ∧ (∀ s : ℝ, 0 ≤ s → 0 < β₁ s) ∧
          ∀ t : ℝ, 0 ≤ t → ∀ σ : ℝ, σ₀ t ≤ σ →
            (Real.exp (-2 * μ₀' * t) * β₀ σ) • (1 : Matrix n n ℝ) ≤
                pushedControllabilityGramian A B t σ ∧
              pushedControllabilityGramian A B t σ ≤
                (Real.exp (2 * μ₁' * t) * β₁ σ) • (1 : Matrix n n ℝ) := Iff.rfl

/-- Existence of $\sigma_0 > 0$ satisfying the nonuniform $W$-Gramian estimates for $(A, B)$. -/
@[expose] def HasControllabilityGramianW (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ) : Prop :=
  ∃ σ₀ : ℝ → ℝ, HasControllabilityGramianWAt A B σ₀
/-- Definitional unfolding of `HasControllabilityGramianW`. -/
theorem hasControllabilityGramianW_def (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ) :
    HasControllabilityGramianW A B = ∃ σ₀ : ℝ → ℝ, HasControllabilityGramianWAt A B σ₀ := rfl
/-- Characterization of `HasControllabilityGramianW`. -/
@[simp, grind =] theorem hasControllabilityGramianW_iff (A : ℝ → Matrix n n ℝ)
    (B : ℝ → Matrix n p ℝ) :
    HasControllabilityGramianW A B ↔ ∃ σ₀ : ℝ → ℝ, HasControllabilityGramianWAt A B σ₀ := Iff.rfl

/-- Existence of $\sigma_0 > 0$ satisfying the nonuniform $K$-Gramian estimates for $(A, B)$. -/
@[expose] def HasControllabilityGramianK (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ) : Prop :=
  ∃ σ₀ : ℝ → ℝ, HasControllabilityGramianKAt A B σ₀
/-- Definitional unfolding of `HasControllabilityGramianK`. -/
theorem hasControllabilityGramianK_def (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ) :
    HasControllabilityGramianK A B = ∃ σ₀ : ℝ → ℝ, HasControllabilityGramianKAt A B σ₀ := rfl
/-- Characterization of `HasControllabilityGramianK`. -/
@[simp, grind =] theorem hasControllabilityGramianK_iff (A : ℝ → Matrix n n ℝ)
    (B : ℝ → Matrix n p ℝ) :
    HasControllabilityGramianK A B ↔ ∃ σ₀ : ℝ → ℝ, HasControllabilityGramianKAt A B σ₀ := Iff.rfl

/-- Nonuniform complete controllability (NUCC) of $(A, B)$. -/
@[expose] def IsNUCC (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ) : Prop :=
  ∃ σ₀ : ℝ → ℝ, HasControllabilityGramianWAt A B σ₀ ∧ HasControllabilityGramianKAt A B σ₀
/-- Definitional unfolding of `IsNUCC`. -/
theorem isNUCC_def (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ) :
    IsNUCC A B =
      ∃ σ₀ : ℝ → ℝ, HasControllabilityGramianWAt A B σ₀ ∧ HasControllabilityGramianKAt A B σ₀ := rfl
/-- Characterization of `IsNUCC`. -/
@[simp, grind =] theorem isNUCC_iff (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ) :
    IsNUCC A B ↔
      ∃ σ₀ : ℝ → ℝ, HasControllabilityGramianWAt A B σ₀ ∧ HasControllabilityGramianKAt A B σ₀ :=
  Iff.rfl

/-- `IsNUCC A B` is equivalent to `HasControllabilityGramianW A B ∧ HasControllabilityGramianK A B`.
-/
theorem isNUCC_iff_hasControllabilityGramianW_and_K (A : ℝ → Matrix n n ℝ)
    (B : ℝ → Matrix n p ℝ) :
    IsNUCC A B ↔ HasControllabilityGramianW A B ∧ HasControllabilityGramianK A B := by
  refine ⟨fun ⟨σ₀, hW, hK⟩ ↦ ⟨⟨σ₀, hW⟩, ⟨σ₀, hK⟩⟩, ?_⟩
  rintro ⟨⟨σW, hWpos, μ₀, μ₁, hμ₀, hμ₁, α₀, α₁, hα₀, hα₁, hWbnd⟩,
    ⟨σK, hKpos, μ₀', μ₁', hμ₀', hμ₁', β₀, β₁, hβ₀, hβ₁, hKbnd⟩⟩
  exact ⟨fun t ↦ max (σW t) (σK t),
    ⟨fun t ht ↦ (hWpos t ht).trans_le (le_max_left _ _), μ₀, μ₁, hμ₀, hμ₁, α₀, α₁, hα₀, hα₁,
      fun t ht σ hσ ↦ hWbnd t ht σ ((le_max_left _ _).trans hσ)⟩,
    ⟨fun t ht ↦ (hKpos t ht).trans_le (le_max_right _ _), μ₀', μ₁', hμ₀', hμ₁', β₀, β₁, hβ₀, hβ₁,
      fun t ht σ hσ ↦ hKbnd t ht σ ((le_max_right _ _).trans hσ)⟩⟩

/-- Equivalence of `IsNUCC` with the pointwise $\forall t \ge 0,\; \exists \sigma_0 > 0$ quantifier
formulation. -/
theorem isNUCC_iff_exists_forall_exists (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ) :
    IsNUCC A B ↔
      ∃ μ₀ μ₁ μ₀' μ₁' : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₀' ∧ 0 ≤ μ₁' ∧
        ∃ α₀ β₀ α₁ β₁ : ℝ → ℝ,
          (∀ s : ℝ, 0 ≤ s → 0 < α₀ s) ∧ (∀ s : ℝ, 0 ≤ s → 0 < β₀ s) ∧
          (∀ s : ℝ, 0 ≤ s → 0 < α₁ s) ∧ (∀ s : ℝ, 0 ≤ s → 0 < β₁ s) ∧
          ∀ t : ℝ, 0 ≤ t → ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, σ₀ ≤ σ →
            ((Real.exp (-2 * μ₀ * t) * α₀ σ) • (1 : Matrix n n ℝ) ≤
                controllabilityGramian A B t (t + σ) ∧
              controllabilityGramian A B t (t + σ) ≤
                (Real.exp (2 * μ₁ * t) * α₁ σ) • (1 : Matrix n n ℝ)) ∧
            ((Real.exp (-2 * μ₀' * t) * β₀ σ) • (1 : Matrix n n ℝ) ≤
                pushedControllabilityGramian A B t σ ∧
              pushedControllabilityGramian A B t σ ≤
                (Real.exp (2 * μ₁' * t) * β₁ σ) • (1 : Matrix n n ℝ)) := by
  classical
  constructor
  · rintro ⟨σ₀, ⟨hσ₀, μ₀, μ₁, hμ₀, hμ₁, α₀, α₁, hα₀, hα₁, hW⟩,
      ⟨_, μ₀', μ₁', hμ₀', hμ₁', β₀, β₁, hβ₀, hβ₁, hK⟩⟩
    exact ⟨μ₀, μ₁, μ₀', μ₁', hμ₀, hμ₁, hμ₀', hμ₁', α₀, β₀, α₁, β₁, hα₀, hβ₀, hα₁, hβ₁,
      fun t ht ↦ ⟨σ₀ t, hσ₀ t ht, fun σ hσ ↦ ⟨hW t ht σ hσ, hK t ht σ hσ⟩⟩⟩
  · rintro ⟨μ₀, μ₁, μ₀', μ₁', hμ₀, hμ₁, hμ₀', hμ₁', α₀, β₀, α₁, β₁, hα₀, hβ₀, hα₁, hβ₁, hall⟩
    let σ₀ : ℝ → ℝ := fun t ↦ if ht : 0 ≤ t then Classical.choose (hall t ht) else 1
    have hσ₀_eq (t : ℝ) (ht : 0 ≤ t) : σ₀ t = Classical.choose (hall t ht) := by
      dsimp only [σ₀]; split_ifs; rfl
    have hσ₀_pos : ∀ t : ℝ, 0 ≤ t → 0 < σ₀ t := fun t ht ↦ by
      rw [hσ₀_eq t ht]; exact (Classical.choose_spec (hall t ht)).1
    refine ⟨σ₀,
      ⟨hσ₀_pos, μ₀, μ₁, hμ₀, hμ₁, α₀, α₁, hα₀, hα₁, fun t ht σ hσ ↦ ?_⟩,
      ⟨hσ₀_pos, μ₀', μ₁', hμ₀', hμ₁', β₀, β₁, hβ₀, hβ₁, fun t ht σ hσ ↦ ?_⟩⟩
    · rw [hσ₀_eq t ht] at hσ; exact ((Classical.choose_spec (hall t ht)).2 σ hσ).1
    · rw [hσ₀_eq t ht] at hσ; exact ((Classical.choose_spec (hall t ht)).2 σ hσ).2

/-- Uniform-horizon nonuniform complete controllability with constant threshold $\bar{\sigma} > 0$.
-/
@[expose] def IsUniformSigmaNUCC (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ) : Prop :=
  ∃ σ_bar : ℝ, 0 < σ_bar ∧ HasControllabilityGramianWAt A B (fun _ ↦ σ_bar) ∧
    HasControllabilityGramianKAt A B (fun _ ↦ σ_bar)
/-- Definitional unfolding of `IsUniformSigmaNUCC`. -/
theorem isUniformSigmaNUCC_def (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ) :
    IsUniformSigmaNUCC A B = (∃ σ_bar : ℝ, 0 < σ_bar ∧
      HasControllabilityGramianWAt A B (fun _ ↦ σ_bar) ∧
      HasControllabilityGramianKAt A B (fun _ ↦ σ_bar)) := rfl
/-- Characterization of `IsUniformSigmaNUCC`. -/
@[simp, grind =] theorem isUniformSigmaNUCC_iff (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ) :
    IsUniformSigmaNUCC A B ↔ ∃ σ_bar : ℝ, 0 < σ_bar ∧
      HasControllabilityGramianWAt A B (fun _ ↦ σ_bar) ∧
      HasControllabilityGramianKAt A B (fun _ ↦ σ_bar) := Iff.rfl

/-- Nonuniform Kalman property $\|\Phi_A(t, \tau)\| \le e^{\nu \tau} \alpha(|t - \tau|)$ with
$\nu > 0$ and $\alpha \in \mathcal{B}$. -/
@[expose] def HasNonuniformKalmanProperty (A : ℝ → Matrix n n ℝ) : Prop :=
  ∃ ν : ℝ, 0 < ν ∧ ∃ α : ℝ → ℝ, MapsBoundedToBounded α ∧
    ∀ t : ℝ, 0 ≤ t → ∀ τ : ℝ, 0 ≤ τ → ‖transitionMatrix A t τ‖ ≤ Real.exp (ν * τ) * α |t - τ|
/-- Definitional unfolding of `HasNonuniformKalmanProperty`. -/
theorem hasNonuniformKalmanProperty_def (A : ℝ → Matrix n n ℝ) :
    HasNonuniformKalmanProperty A = (∃ ν : ℝ, 0 < ν ∧ ∃ α : ℝ → ℝ, MapsBoundedToBounded α ∧
      ∀ t : ℝ, 0 ≤ t → ∀ τ : ℝ, 0 ≤ τ →
        ‖transitionMatrix A t τ‖ ≤ Real.exp (ν * τ) * α |t - τ|) := rfl
/-- Characterization of `HasNonuniformKalmanProperty`. -/
@[simp, grind =] theorem hasNonuniformKalmanProperty_iff (A : ℝ → Matrix n n ℝ) :
    HasNonuniformKalmanProperty A ↔ ∃ ν : ℝ, 0 < ν ∧ ∃ α : ℝ → ℝ, MapsBoundedToBounded α ∧
      ∀ t : ℝ, 0 ≤ t → ∀ τ : ℝ, 0 ≤ τ →
        ‖transitionMatrix A t τ‖ ≤ Real.exp (ν * τ) * α |t - τ| := Iff.rfl
/-- Nonuniform bounded growth implies the nonuniform Kalman property. -/
theorem HasNonuniformBoundedGrowth.hasNonuniformKalmanProperty {A : ℝ → Matrix n n ℝ}
    (h : HasNonuniformBoundedGrowth A) : HasNonuniformKalmanProperty A := by
  obtain ⟨K₀, a, ε, _, _, hε, hbnd⟩ := h
  exact ⟨ε, hε, fun s ↦ K₀ * Real.exp (a * s),
    mapsBoundedToBounded_of_continuous (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))),
    fun t ht τ hτ ↦ (hbnd t ht τ hτ).trans_eq (by ring)⟩

end Section2Controllability

section Section3And5
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Nonuniform complete observability (NUCO) of $(A, C)$ on $[0, +\infty)$. -/
@[expose] def IsNUCO (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ) : Prop :=
  ∃ ν₀ ν₁ : ℝ, 0 ≤ ν₀ ∧ 0 ≤ ν₁ ∧
    ∃ ϑ₀ ϑ₁ : ℝ → ℝ, (∀ s : ℝ, 0 ≤ s → 0 < ϑ₀ s) ∧ (∀ s : ℝ, 0 ≤ s → 0 < ϑ₁ s) ∧
      ∀ t : ℝ, 0 ≤ t → ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, σ₀ ≤ σ →
        (ϑ₀ σ * Real.exp (-2 * ν₀ * t)) • (1 : Matrix n n ℝ) ≤
            observabilityGramian A C t (t + σ) ∧
          observabilityGramian A C t (t + σ) ≤
            (ϑ₁ σ * Real.exp (2 * ν₁ * t)) • (1 : Matrix n n ℝ)
/-- Definitional unfolding of `IsNUCO`. -/
theorem isNUCO_def (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ) :
    IsNUCO A C = (∃ ν₀ ν₁ : ℝ, 0 ≤ ν₀ ∧ 0 ≤ ν₁ ∧
      ∃ ϑ₀ ϑ₁ : ℝ → ℝ, (∀ s : ℝ, 0 ≤ s → 0 < ϑ₀ s) ∧ (∀ s : ℝ, 0 ≤ s → 0 < ϑ₁ s) ∧
        ∀ t : ℝ, 0 ≤ t → ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, σ₀ ≤ σ →
          (ϑ₀ σ * Real.exp (-2 * ν₀ * t)) • (1 : Matrix n n ℝ) ≤
              observabilityGramian A C t (t + σ) ∧
            observabilityGramian A C t (t + σ) ≤
              (ϑ₁ σ * Real.exp (2 * ν₁ * t)) • (1 : Matrix n n ℝ)) := rfl
/-- Characterization of `IsNUCO`. -/
@[simp, grind =] theorem isNUCO_iff (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ) :
    IsNUCO A C ↔ ∃ ν₀ ν₁ : ℝ, 0 ≤ ν₀ ∧ 0 ≤ ν₁ ∧
      ∃ ϑ₀ ϑ₁ : ℝ → ℝ, (∀ s : ℝ, 0 ≤ s → 0 < ϑ₀ s) ∧ (∀ s : ℝ, 0 ≤ s → 0 < ϑ₁ s) ∧
        ∀ t : ℝ, 0 ≤ t → ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, σ₀ ≤ σ →
          (ϑ₀ σ * Real.exp (-2 * ν₀ * t)) • (1 : Matrix n n ℝ) ≤
              observabilityGramian A C t (t + σ) ∧
            observabilityGramian A C t (t + σ) ≤
              (ϑ₁ σ * Real.exp (2 * ν₁ * t)) • (1 : Matrix n n ℝ) := Iff.rfl

end Section3And5

section Section5Stability
variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Uniform exponential stability of $\dot{x}(t) = A(t) x(t)$ on $[0, +\infty)$. -/
@[expose] def IsUniformlyExpStable (A : ℝ → Matrix n n ℝ) : Prop :=
  ∃ K₀ α : ℝ, 0 < K₀ ∧ 0 < α ∧
    ∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → ‖transitionMatrix A t τ‖ ≤ K₀ * Real.exp (-α * (t - τ))
/-- Definitional unfolding of `IsUniformlyExpStable`. -/
theorem isUniformlyExpStable_def (A : ℝ → Matrix n n ℝ) :
    IsUniformlyExpStable A = (∃ K₀ α : ℝ, 0 < K₀ ∧ 0 < α ∧
      ∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → ‖transitionMatrix A t τ‖ ≤ K₀ * Real.exp (-α * (t - τ))) := rfl
/-- Characterization of `IsUniformlyExpStable`. -/
@[simp, grind =] theorem isUniformlyExpStable_iff (A : ℝ → Matrix n n ℝ) :
    IsUniformlyExpStable A ↔ ∃ K₀ α : ℝ, 0 < K₀ ∧ 0 < α ∧
      ∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → ‖transitionMatrix A t τ‖ ≤ K₀ * Real.exp (-α * (t - τ)) := Iff.rfl

/-- Uniform exponential detectability of $(A, C)$ on $[0, +\infty)$. -/
@[expose] def IsUniformlyExpDetectable [Fintype m] [DecidableEq m] (A : ℝ → Matrix n n ℝ)
    (C : ℝ → Matrix m n ℝ) : Prop :=
  ∃ P : ℝ → Matrix n m ℝ, IsLocBoundedMeasurable P ∧ (∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ‖P t‖ ≤ M) ∧
    IsUniformlyExpStable (fun t ↦ A t - P t * C t)
/-- Definitional unfolding of `IsUniformlyExpDetectable`. -/
theorem isUniformlyExpDetectable_def [Fintype m] [DecidableEq m] (A : ℝ → Matrix n n ℝ)
    (C : ℝ → Matrix m n ℝ) : IsUniformlyExpDetectable A C =
      (∃ P : ℝ → Matrix n m ℝ, IsLocBoundedMeasurable P ∧ (∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ‖P t‖ ≤ M) ∧
        IsUniformlyExpStable (fun t ↦ A t - P t * C t)) := rfl
/-- Characterization of `IsUniformlyExpDetectable`. -/
@[simp, grind =] theorem isUniformlyExpDetectable_iff [Fintype m] [DecidableEq m]
    (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ) : IsUniformlyExpDetectable A C ↔
      ∃ P : ℝ → Matrix n m ℝ, IsLocBoundedMeasurable P ∧ (∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ‖P t‖ ≤ M) ∧
        IsUniformlyExpStable (fun t ↦ A t - P t * C t) := Iff.rfl

end Section5Stability

end Papers.arxiv_2410_04656
