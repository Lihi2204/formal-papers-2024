module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Gramlich, Sheng Gao, Hao Zhang,
   Carsten W. Scherer, Christian Ebenbauer, "On moment relaxations for linear state feedback
   controller synthesis with non-convex quadratic costs and constraints", arXiv:2403.15228,
   https://arxiv.org/abs/2403.15228. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import PaperLib.LinearAlgebra.Matrix.BlockPosSemidef
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Core Definitions for Moment Relaxations in Linear State Feedback Synthesis

This file defines the canonical matrix and probability objects used throughout the formalization
of Gramlich–Gao–Zhang–Scherer–Ebenbauer (`arXiv:2403.15228`):

* Augmented state vectors `(1, x) : Unit ⊕ n → ℝ` and state-input vectors
  `(1, x, u) : (Unit ⊕ n) ⊕ m → ℝ`.
* Second-order moment matrices `secondMoment`, `augStateMoment`, and `stateInputMoment`.
* Affine LTV system dynamics matrices `dynamicsMatrix`, closed-loop matrices `closedLoopMatrix`,
  and the moment residual operator `momentOperator` ($\widetilde{F}_t(\Sigma, \Sigma_+, \Sigma^w)$).
* Controller parameterization `IsControllerParams` and Schur-complement extraction from any
  positive semidefinite moment matrix $\Sigma \succeq 0$.
-/

namespace Papers.arxiv_2403_15228

open Matrix MeasureTheory

public section

variable {n m ι κ : Type*}

/-! ### Augmented vectors and moment matrices -/

/-- Augmented state vector `(1, x)` indexed by `Unit ⊕ n`. -/
def augState (x : n → ℝ) : Unit ⊕ n → ℝ :=
  Sum.elim (fun _ => (1 : ℝ)) x

theorem augState_def (x : n → ℝ) :
    augState x = Sum.elim (fun _ => (1 : ℝ)) x := by rfl

@[simp]
theorem augState_inl (x : n → ℝ) (u : Unit) : augState x (Sum.inl u) = 1 := by rfl

@[simp]
theorem augState_inr (x : n → ℝ) (i : n) : augState x (Sum.inr i) = x i := by rfl

/-- Augmented state-input vector `(1, x, u)` indexed by `(Unit ⊕ n) ⊕ m`. -/
def augStateInput (x : n → ℝ) (u : m → ℝ) : (Unit ⊕ n) ⊕ m → ℝ :=
  Sum.elim (augState x) u

theorem augStateInput_def (x : n → ℝ) (u : m → ℝ) :
    augStateInput x u = Sum.elim (augState x) u := by rfl

@[simp]
theorem augStateInput_inl (x : n → ℝ) (u : m → ℝ) (a : Unit ⊕ n) :
    augStateInput x u (Sum.inl a) = augState x a := by rfl

@[simp]
theorem augStateInput_inr (x : n → ℝ) (u : m → ℝ) (j : m) :
    augStateInput x u (Sum.inr j) = u j := by rfl

/-- Second-order moment matrix `𝔼[z zᵀ]` of an `ℝ`-valued random vector `z : Ω → ι → ℝ`. -/
noncomputable def secondMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (z : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∫ ω, z ω i * z ω j ∂μ

theorem secondMoment_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (z : Ω → ι → ℝ) :
    secondMoment μ z = Matrix.of fun i j => ∫ ω, z ω i * z ω j ∂μ := by rfl

@[simp]
theorem secondMoment_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (z : Ω → ι → ℝ) (i j : ι) :
    secondMoment μ z i j = ∫ ω, z ω i * z ω j ∂μ := by rfl

/-- Augmented state moment matrix `𝔼[(1, x)(1, x)ᵀ]`, equation (2) of the paper. -/
noncomputable def augStateMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : Ω → n → ℝ) : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ :=
  secondMoment μ (fun ω => augState (x ω))

theorem augStateMoment_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (x : Ω → n → ℝ) :
    augStateMoment μ x = secondMoment μ (fun ω => augState (x ω)) := by rfl

@[simp]
theorem augStateMoment_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : Ω → n → ℝ) (a b : Unit ⊕ n) :
    augStateMoment μ x a b = ∫ ω, augState (x ω) a * augState (x ω) b ∂μ := by rfl

/-- Augmented state-input moment matrix `𝔼[(1, x, u)(1, x, u)ᵀ]`, equation (3) of the paper. -/
noncomputable def stateInputMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : Ω → n → ℝ) (u : Ω → m → ℝ) : Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ :=
  secondMoment μ (fun ω => augStateInput (x ω) (u ω))

theorem stateInputMoment_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : Ω → n → ℝ) (u : Ω → m → ℝ) :
    stateInputMoment μ x u = secondMoment μ (fun ω => augStateInput (x ω) (u ω)) := by rfl

@[simp]
theorem stateInputMoment_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : Ω → n → ℝ) (u : Ω → m → ℝ) (a b : (Unit ⊕ n) ⊕ m) :
    stateInputMoment μ x u a b =
      ∫ ω, augStateInput (x ω) (u ω) a * augStateInput (x ω) (u ω) b ∂μ := by rfl

@[simp]
theorem stateInputMoment_toBlocks₁₁ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : Ω → n → ℝ) (u : Ω → m → ℝ) :
    (stateInputMoment μ x u).toBlocks₁₁ = augStateMoment μ x := by
  ext a b
  simp [Matrix.toBlocks₁₁]

theorem augStateMoment_inl_inl {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x : Ω → n → ℝ) :
    augStateMoment μ x (Sum.inl ()) (Sum.inl ()) = 1 := by
  simp

/-- Coordinatewise square-integrability predicate for a random vector `z : Ω → ι → ℝ`. -/
def HasFiniteSecondMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (z : Ω → ι → ℝ) : Prop :=
  ∀ i : ι, MemLp (fun ω => z ω i) 2 μ

theorem hasFiniteSecondMoment_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (z : Ω → ι → ℝ) :
    HasFiniteSecondMoment μ z = ∀ i : ι, MemLp (fun ω => z ω i) 2 μ := by rfl

@[simp]
theorem hasFiniteSecondMoment_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (z : Ω → ι → ℝ) :
    HasFiniteSecondMoment μ z ↔ ∀ i : ι, MemLp (fun ω => z ω i) 2 μ := by rfl

theorem HasFiniteSecondMoment.integrable_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {z : Ω → ι → ℝ} (hz : HasFiniteSecondMoment μ z) (i j : ι) :
    Integrable (fun ω => z ω i * z ω j) μ :=
  (hz i).integrable_mul (hz j)

theorem HasFiniteSecondMoment.integrable_coord {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {z : Ω → ι → ℝ} (hz : HasFiniteSecondMoment μ z) (i : ι) :
    Integrable (fun ω => z ω i) μ :=
  (hz i).integrable one_le_two

theorem HasFiniteSecondMoment.augState {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {x : Ω → n → ℝ} (hx : HasFiniteSecondMoment μ x) :
    HasFiniteSecondMoment μ (fun ω => augState (x ω)) := by
  intro a
  cases a with
  | inl _ => simpa using (memLp_const (1 : ℝ))
  | inr i => exact hx i

theorem HasFiniteSecondMoment.augStateInput {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {x : Ω → n → ℝ} {u : Ω → m → ℝ}
    (hx : HasFiniteSecondMoment μ x) (hu : HasFiniteSecondMoment μ u) :
    HasFiniteSecondMoment μ (fun ω => augStateInput (x ω) (u ω)) := by
  intro a
  cases a with
  | inl b => exact hx.augState b
  | inr j => exact hu j

theorem HasFiniteSecondMoment.add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y : Ω → ι → ℝ} (hx : HasFiniteSecondMoment μ x) (hy : HasFiniteSecondMoment μ y) :
    HasFiniteSecondMoment μ (fun ω => x ω + y ω) := fun i =>
  (hx i).add (hy i)

theorem HasFiniteSecondMoment.const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (c : ι → ℝ) :
    HasFiniteSecondMoment μ (fun _ => c) := fun i =>
  memLp_const (c i)

private theorem memLp_finset_sum_aux {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) (f : α → Ω → ℝ) (hf : ∀ a ∈ s, MemLp (f a) 2 μ) :
    MemLp (fun ω => ∑ a ∈ s, f a ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : MemLp (f a) 2 μ := hf a (Finset.mem_insert_self a s)
    have h2 : MemLp (fun ω => ∑ b ∈ s, f b ω) 2 μ :=
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have heq : (fun ω => ∑ b ∈ insert a s, f b ω) = fun ω => f a ω + ∑ b ∈ s, f b ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

private theorem integrable_finset_sum_aux {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) (f : α → Ω → ℝ) (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun ω => ∑ a ∈ s, f a ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun ω => ∑ b ∈ s, f b ω) μ :=
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have heq : (fun ω => ∑ b ∈ insert a s, f b ω) = fun ω => f a ω + ∑ b ∈ s, f b ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

private theorem integral_finset_sum_aux {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) (f : α → Ω → ℝ) (hf : ∀ a ∈ s, Integrable (f a) μ) :
    ∫ ω, ∑ a ∈ s, f a ω ∂μ = ∑ a ∈ s, ∫ ω, f a ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun ω => ∑ b ∈ s, f b ω) μ :=
      integrable_finset_sum_aux s f fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have heq : (fun ω => ∑ b ∈ insert a s, f b ω) = fun ω => f a ω + ∑ b ∈ s, f b ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq, integral_add h1 h2, Finset.sum_insert ha,
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

theorem HasFiniteSecondMoment.mulVec {Ω : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {z : Ω → ι → ℝ} (hz : HasFiniteSecondMoment μ z) (L : Matrix κ ι ℝ) :
    HasFiniteSecondMoment μ (fun ω => L *ᵥ z ω) := by
  intro a
  simpa only [Matrix.mulVec, dotProduct] using
    memLp_finset_sum_aux Finset.univ (fun i ω => L a i * z ω i) fun i _ =>
      (hz i).const_mul (L a i)

/-! ### Symmetry, PSD, quadratic expectations, and linear pushforwards of moment matrices -/

theorem secondMoment_isSymm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (z : Ω → ι → ℝ) : (secondMoment μ z).IsSymm := by
  ext i j
  simp [mul_comm]

theorem secondMoment_isHermitian {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (z : Ω → ι → ℝ) : (secondMoment μ z).IsHermitian :=
  secondMoment_isSymm μ z

theorem dotProduct_secondMoment_mulVec {Ω : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {z : Ω → ι → ℝ} (hz : HasFiniteSecondMoment μ z) (v : ι → ℝ) :
    v ⬝ᵥ (secondMoment μ z *ᵥ v) = ∫ ω, (v ⬝ᵥ z ω) ^ 2 ∂μ := by
  have hint_inner : ∀ i : ι,
      Integrable (fun ω => ∑ j : ι, z ω i * z ω j * v j) μ := fun i =>
    integrable_finset_sum_aux Finset.univ (fun j ω => z ω i * z ω j * v j) fun j _ =>
      (hz.integrable_mul i j).mul_const (v j)
  have h1 : ∀ i : ι, (secondMoment μ z *ᵥ v) i = ∫ ω, ∑ j : ι, z ω i * z ω j * v j ∂μ := by
    intro i
    simp only [mulVec, dotProduct, secondMoment_apply]
    rw [integral_finset_sum_aux Finset.univ (fun j ω => z ω i * z ω j * v j) fun j _ =>
      (hz.integrable_mul i j).mul_const (v j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const]
  calc
    v ⬝ᵥ (secondMoment μ z *ᵥ v)
        = ∑ i : ι, v i * ∫ ω, ∑ j : ι, z ω i * z ω j * v j ∂μ := by
            simp only [dotProduct, h1]
    _ = ∫ ω, ∑ i : ι, v i * ∑ j : ι, z ω i * z ω j * v j ∂μ := by
            rw [integral_finset_sum_aux Finset.univ
              (fun i ω => v i * ∑ j : ι, z ω i * z ω j * v j) fun i _ =>
                (hint_inner i).const_mul (v i)]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [integral_const_mul]
    _ = ∫ ω, (v ⬝ᵥ z ω) ^ 2 ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
            simp only [dotProduct, sq, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring

theorem secondMoment_posSemidef {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {z : Ω → ι → ℝ} (hz : HasFiniteSecondMoment μ z) :
    (secondMoment μ z).PosSemidef := by
  refine ⟨secondMoment_isHermitian μ z, fun v => ?_⟩
  have hint : ∀ i j : ι, Integrable (fun ω => v i * (z ω i * z ω j) * v j) μ := by
    intro i j
    exact ((hz.integrable_mul i j).const_mul (v i)).mul_const (v j)
  have hsum :
      (v.sum fun i xi => v.sum fun j xj => star xi * secondMoment μ z i j * xj) =
        ∫ ω, (∑ i ∈ v.support, v i * z ω i) ^ 2 ∂μ := by
    simp only [Finsupp.sum, star_trivial, secondMoment_apply]
    have hstep :
        (∑ i ∈ v.support, ∑ j ∈ v.support, v i * (∫ ω, z ω i * z ω j ∂μ) * v j) =
          ∫ ω, ∑ i ∈ v.support, ∑ j ∈ v.support, v i * (z ω i * z ω j) * v j ∂μ := by
      rw [integral_finset_sum_aux v.support
        (fun i ω => ∑ j ∈ v.support, v i * (z ω i * z ω j) * v j) fun i _ =>
          integrable_finset_sum_aux v.support (fun j ω => v i * (z ω i * z ω j) * v j)
            fun j _ => hint i j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finset_sum_aux v.support (fun j ω => v i * (z ω i * z ω j) * v j)
        fun j _ => hint i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_mul_const, integral_const_mul]
    rw [hstep]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum]
  exact integral_nonneg fun ω => sq_nonneg _

theorem integral_dotProduct_mulVec_eq_trace_mul {Ω : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {z : Ω → ι → ℝ} (hz : HasFiniteSecondMoment μ z) (R : Matrix ι ι ℝ) :
    ∫ ω, z ω ⬝ᵥ (R *ᵥ z ω) ∂μ = (secondMoment μ z * R).trace := by
  have hint : ∀ i j : ι, Integrable (fun ω => z ω i * (R i j * z ω j)) μ := by
    intro i j
    have h := (hz.integrable_mul i j).const_mul (R i j)
    refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
    ring
  have hsum : (fun ω => z ω ⬝ᵥ (R *ᵥ z ω)) =
      fun ω => ∑ i : ι, ∑ j : ι, z ω i * (R i j * z ω j) := by
    ext ω
    simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [hsum, integral_finset_sum_aux Finset.univ
    (fun i ω => ∑ j : ι, z ω i * (R i j * z ω j)) fun i _ =>
      integrable_finset_sum_aux Finset.univ (fun j ω => z ω i * (R i j * z ω j))
        fun j _ => hint i j]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, secondMoment_apply]
  trans ∑ i : ι, ∑ j : ι, (∫ ω, z ω i * z ω j ∂μ) * R i j
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum_aux Finset.univ (fun j ω => z ω i * (R i j * z ω j))
      fun j _ => hint i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq : (fun ω => z ω i * (R i j * z ω j)) = fun ω => (z ω i * z ω j) * R i j := by
      ext ω; ring
    rw [heq, integral_mul_const]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hm : (fun ω => z ω i * z ω j) = fun ω => z ω j * z ω i := by ext ω; ring
    rw [hm]

theorem secondMoment_mulVec {Ω : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {z : Ω → ι → ℝ} (hz : HasFiniteSecondMoment μ z) (L : Matrix κ ι ℝ) :
    secondMoment μ (fun ω => L *ᵥ z ω) = L * secondMoment μ z * Lᵀ := by
  ext a b
  simp only [secondMoment_apply, Matrix.mul_apply, Matrix.transpose_apply, mulVec, dotProduct]
  have hint : ∀ i j : ι, Integrable (fun ω => L a i * z ω i * (L b j * z ω j)) μ := by
    intro i j
    have h := (hz.integrable_mul i j).const_mul (L a i * L b j)
    refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
    ring
  have hfun : (fun ω => (∑ i : ι, L a i * z ω i) * ∑ j : ι, L b j * z ω j) =
      fun ω => ∑ j : ι, ∑ i : ι, L a i * z ω i * (L b j * z ω j) := by
    ext ω
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
  rw [hfun, integral_finset_sum_aux Finset.univ
    (fun j ω => ∑ i : ι, L a i * z ω i * (L b j * z ω j)) fun j _ =>
      integrable_finset_sum_aux Finset.univ (fun i ω => L a i * z ω i * (L b j * z ω j))
        fun i _ => hint i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum_aux Finset.univ (fun i ω => L a i * z ω i * (L b j * z ω j))
    fun i _ => hint i j, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : (fun ω => L a i * z ω i * (L b j * z ω j)) =
      fun ω => (L a i * L b j) * (z ω i * z ω j) := by
    ext ω; ring
  rw [heq, integral_const_mul]
  ring

theorem secondMoment_add_of_zero_cross {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {x y : Ω → ι → ℝ}
    (hx : HasFiniteSecondMoment μ x) (hy : HasFiniteSecondMoment μ y)
    (hcross : ∀ i j : ι, ∫ ω, x ω i * y ω j ∂μ = 0) :
    secondMoment μ (fun ω => x ω + y ω) = secondMoment μ x + secondMoment μ y := by
  ext i j
  simp only [secondMoment_apply, Pi.add_apply, Matrix.add_apply]
  have hxx : Integrable (fun ω => x ω i * x ω j) μ := hx.integrable_mul i j
  have hyy : Integrable (fun ω => y ω i * y ω j) μ := hy.integrable_mul i j
  have hxy : Integrable (fun ω => x ω i * y ω j) μ := (hx i).integrable_mul (hy j)
  have hyx : Integrable (fun ω => y ω i * x ω j) μ := (hy i).integrable_mul (hx j)
  have hexp : (fun ω => (x ω i + y ω i) * (x ω j + y ω j)) =
      fun ω => (x ω i * x ω j + y ω i * y ω j) + (x ω i * y ω j + y ω i * x ω j) := by
    ext ω; ring
  rw [hexp, integral_add (f := fun ω => x ω i * x ω j + y ω i * y ω j)
      (g := fun ω => x ω i * y ω j + y ω i * x ω j) (hxx.add hyy) (hxy.add hyx),
    integral_add hxx hyy, integral_add hxy hyx, hcross i j]
  have hcross' : ∫ ω, y ω i * x ω j ∂μ = 0 := by
    have : (fun ω => y ω i * x ω j) = fun ω => x ω j * y ω i := by ext ω; ring
    rw [this, hcross j i]
  rw [hcross', add_zero, add_zero]

/-! ### System dynamics matrices, moment operator, and controller parameters -/

/-- Closed-loop augmented dynamics matrix `[[1, 0], [fK, AK]]` of size `(1 + n) × (1 + n)`. -/
def closedLoopMatrix (fK : n → ℝ) (AK : Matrix n n ℝ) :
    Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 (Matrix.of fun i (_ : Unit) => fK i) AK

theorem closedLoopMatrix_def (fK : n → ℝ) (AK : Matrix n n ℝ) :
    closedLoopMatrix fK AK =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 (Matrix.of fun i (_ : Unit) => fK i) AK := by
  rfl

@[simp]
theorem closedLoopMatrix_inl_inl (fK : n → ℝ) (AK : Matrix n n ℝ) (u v : Unit) :
    closedLoopMatrix fK AK (Sum.inl u) (Sum.inl v) = 1 := by
  cases u; cases v; rfl

@[simp]
theorem closedLoopMatrix_inl_inr (fK : n → ℝ) (AK : Matrix n n ℝ) (u : Unit) (j : n) :
    closedLoopMatrix fK AK (Sum.inl u) (Sum.inr j) = 0 := by rfl

@[simp]
theorem closedLoopMatrix_inr_inl (fK : n → ℝ) (AK : Matrix n n ℝ) (i : n) (v : Unit) :
    closedLoopMatrix fK AK (Sum.inr i) (Sum.inl v) = fK i := by rfl

@[simp]
theorem closedLoopMatrix_inr_inr (fK : n → ℝ) (AK : Matrix n n ℝ) (i j : n) :
    closedLoopMatrix fK AK (Sum.inr i) (Sum.inr j) = AK i j := by rfl

/-- Augmented affine dynamics matrix `[[1, 0, 0], [f, A, B]]` of size `(1 + n) × (1 + n + m)`. -/
def dynamicsMatrix (f : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    Matrix (Unit ⊕ n) ((Unit ⊕ n) ⊕ m) ℝ :=
  Matrix.fromCols (closedLoopMatrix f A) (Matrix.fromRows (0 : Matrix Unit m ℝ) B)

theorem dynamicsMatrix_def (f : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    dynamicsMatrix f A B =
      Matrix.fromCols (closedLoopMatrix f A) (Matrix.fromRows (0 : Matrix Unit m ℝ) B) := by rfl

@[simp]
theorem dynamicsMatrix_inl (f : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (a b : Unit ⊕ n) :
    dynamicsMatrix f A B a (Sum.inl b) = closedLoopMatrix f A a b := by rfl

@[simp]
theorem dynamicsMatrix_inl_inr (f : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (u : Unit)
    (j : m) :
    dynamicsMatrix f A B (Sum.inl u) (Sum.inr j) = 0 := by rfl

@[simp]
theorem dynamicsMatrix_inr_inr (f : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (i : n) (j : m) :
    dynamicsMatrix f A B (Sum.inr i) (Sum.inr j) = B i j := by rfl

theorem dynamicsMatrix_mulVec [Fintype n] [Fintype m]
    (f : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ) (u : m → ℝ) :
    dynamicsMatrix f A B *ᵥ augStateInput x u = augState (f + A *ᵥ x + B *ᵥ u) := by
  ext a
  cases a with
  | inl u0 =>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  | inr i =>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_assoc]

/-- Embedded disturbance covariance block `[[0, 0], [0, Sw]]` of size `(1 + n) × (1 + n)`. -/
def noiseBlock (Sw : Matrix n n ℝ) : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ :=
  Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 Sw

theorem noiseBlock_def (Sw : Matrix n n ℝ) :
    noiseBlock Sw = Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 Sw := by rfl

@[simp]
theorem noiseBlock_inl_inl (Sw : Matrix n n ℝ) (u v : Unit) :
    noiseBlock Sw (Sum.inl u) (Sum.inl v) = 0 := by rfl

@[simp]
theorem noiseBlock_inl_inr (Sw : Matrix n n ℝ) (u : Unit) (j : n) :
    noiseBlock Sw (Sum.inl u) (Sum.inr j) = 0 := by rfl

@[simp]
theorem noiseBlock_inr_inl (Sw : Matrix n n ℝ) (i : n) (v : Unit) :
    noiseBlock Sw (Sum.inr i) (Sum.inl v) = 0 := by rfl

@[simp]
theorem noiseBlock_inr_inr (Sw : Matrix n n ℝ) (i j : n) :
    noiseBlock Sw (Sum.inr i) (Sum.inr j) = Sw i j := by rfl

/-- Moment residual operator `F̃_t(S, S_+, S^w)` from Section 3 (`main.tex:263-281`). -/
def momentOperator [Fintype n] [Fintype m]
    (f : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (S S' : Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ)
    (Sw : Matrix n n ℝ) : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ :=
  S'.toBlocks₁₁ - dynamicsMatrix f A B * S * (dynamicsMatrix f A B)ᵀ - noiseBlock Sw

theorem momentOperator_def [Fintype n] [Fintype m]
    (f : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (S S' : Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ) (Sw : Matrix n n ℝ) :
    momentOperator f A B S S' Sw =
      S'.toBlocks₁₁ - dynamicsMatrix f A B * S * (dynamicsMatrix f A B)ᵀ - noiseBlock Sw := by rfl

private theorem fromRows_transpose_mul_fromBlocks_diag {α β γ : Type*} [Fintype α] [Fintype β]
    (X : Matrix α γ ℝ) (Y : Matrix β γ ℝ) (P : Matrix α α ℝ) (Q : Matrix β β ℝ) :
    (Matrix.fromRows X Y)ᵀ * Matrix.fromBlocks P 0 0 Q * Matrix.fromRows X Y =
      Xᵀ * P * X + Yᵀ * Q * Y := by
  ext a b
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add]

/-- Equivalence with the explicit block-congruence display of `F̃_t` in `main.tex:263-281`. -/
theorem momentOperator_eq_blockForm [Fintype n] [Fintype m] [DecidableEq n]
    (f : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (S S' : Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ) (Sw : Matrix n n ℝ) :
    momentOperator f A B S S' Sw =
      let G : Matrix (((Unit ⊕ n) ⊕ m) ⊕ (n ⊕ (Unit ⊕ n))) (Unit ⊕ n) ℝ :=
        Matrix.fromRows (dynamicsMatrix f A B)ᵀ
          (Matrix.fromRows (Matrix.fromCols (0 : Matrix n Unit ℝ) (1 : Matrix n n ℝ))
            (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ))
      let D : Matrix (((Unit ⊕ n) ⊕ m) ⊕ (n ⊕ (Unit ⊕ n)))
          (((Unit ⊕ n) ⊕ m) ⊕ (n ⊕ (Unit ⊕ n))) ℝ :=
        Matrix.fromBlocks (-S) 0 0 (Matrix.fromBlocks (-Sw) 0 0 S'.toBlocks₁₁)
      Gᵀ * D * G := by
  dsimp only
  rw [fromRows_transpose_mul_fromBlocks_diag, fromRows_transpose_mul_fromBlocks_diag]
  have h1 :
      (dynamicsMatrix f A B)ᵀᵀ * (-S) * (dynamicsMatrix f A B)ᵀ =
        -(dynamicsMatrix f A B * S * (dynamicsMatrix f A B)ᵀ) := by
    simp
  have h2 :
      (Matrix.fromCols (0 : Matrix n Unit ℝ) (1 : Matrix n n ℝ))ᵀ * (-Sw) *
          Matrix.fromCols (0 : Matrix n Unit ℝ) (1 : Matrix n n ℝ) =
        -noiseBlock Sw := by
    ext a b
    cases a <;> cases b <;>
      simp [noiseBlock, Matrix.mul_apply, Matrix.one_apply]
  have h3 : (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ)ᵀ * S'.toBlocks₁₁ * 1 = S'.toBlocks₁₁ := by
    simp
  rw [h1, h2, h3, momentOperator_def]
  abel

/-- Affine controller gain matrix `K = [k¹, K²] : Matrix m (Unit ⊕ n) ℝ`. -/
def gainMatrix (k1 : m → ℝ) (K2 : Matrix m n ℝ) : Matrix m (Unit ⊕ n) ℝ :=
  Matrix.fromCols (Matrix.of fun j (_ : Unit) => k1 j) K2

theorem gainMatrix_def (k1 : m → ℝ) (K2 : Matrix m n ℝ) :
    gainMatrix k1 K2 = Matrix.fromCols (Matrix.of fun j (_ : Unit) => k1 j) K2 := by rfl

@[simp]
theorem gainMatrix_inl (k1 : m → ℝ) (K2 : Matrix m n ℝ) (j : m) (u : Unit) :
    gainMatrix k1 K2 j (Sum.inl u) = k1 j := by rfl

@[simp]
theorem gainMatrix_inr (k1 : m → ℝ) (K2 : Matrix m n ℝ) (j : m) (i : n) :
    gainMatrix k1 K2 j (Sum.inr i) = K2 j i := by rfl

theorem gainMatrix_mulVec [Fintype n] (k1 : m → ℝ) (K2 : Matrix m n ℝ) (x : n → ℝ) :
    gainMatrix k1 K2 *ᵥ augState x = k1 + K2 *ᵥ x := by
  ext j
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

theorem dynamicsMatrix_mul_fromRows_one_gain [Fintype n] [Fintype m] [DecidableEq n]
    (f : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (k1 : m → ℝ) (K2 : Matrix m n ℝ) :
    dynamicsMatrix f A B * Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ)
        (gainMatrix k1 K2) =
      closedLoopMatrix (f + B *ᵥ k1) (A + B * K2) := by
  ext a b
  cases a with
  | inl u0 =>
    cases b with
    | inl v0 =>
      simp [Matrix.mul_apply, Fintype.sum_sum_type]
    | inr j =>
      simp [Matrix.mul_apply, Fintype.sum_sum_type]
  | inr i =>
    cases b with
    | inl v0 =>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.mulVec, dotProduct]
    | inr j =>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- Controller parameter conditions (5) and (6) (`eq:controllerParamDef1`, `eq:controllerParamDef2`)
for a moment matrix `S`. -/
def IsControllerParams [Fintype n]
    (S : Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ)
    (k1 : m → ℝ) (K2 : Matrix m n ℝ) (Sv : Matrix m m ℝ) : Prop :=
  S.toBlocks₂₁ = gainMatrix k1 K2 * S.toBlocks₁₁ ∧
    Sv = S.toBlocks₂₂ - gainMatrix k1 K2 * S.toBlocks₂₁ᵀ ∧
    Sv.PosSemidef

theorem isControllerParams_def [Fintype n]
    (S : Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ)
    (k1 : m → ℝ) (K2 : Matrix m n ℝ) (Sv : Matrix m m ℝ) :
    IsControllerParams S k1 K2 Sv =
      (S.toBlocks₂₁ = gainMatrix k1 K2 * S.toBlocks₁₁ ∧
        Sv = S.toBlocks₂₂ - gainMatrix k1 K2 * S.toBlocks₂₁ᵀ ∧
        Sv.PosSemidef) := by rfl

@[simp]
theorem isControllerParams_iff [Fintype n]
    (S : Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ)
    (k1 : m → ℝ) (K2 : Matrix m n ℝ) (Sv : Matrix m m ℝ) :
    IsControllerParams S k1 K2 Sv ↔
      S.toBlocks₂₁ = gainMatrix k1 K2 * S.toBlocks₁₁ ∧
        Sv = S.toBlocks₂₂ - gainMatrix k1 K2 * S.toBlocks₂₁ᵀ ∧
        Sv.PosSemidef := by rfl

/-- Generalized Schur complement extraction: every positive semidefinite moment matrix `S ⪰ 0`
admits controller parameters `(k¹, K², S^v)` satisfying `eq:controllerParamDef1` and
`eq:controllerParamDef2`. -/
theorem exists_controllerParams_of_posSemidef [Fintype n] [Finite m]
    {S : Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ} (hS : S.PosSemidef) :
    ∃ (k1 : m → ℝ) (K2 : Matrix m n ℝ) (Sv : Matrix m m ℝ),
      IsControllerParams S k1 K2 Sv := by
  have hsymm : S.IsSymm := hS.isHermitian
  have h21 : S.toBlocks₁₂ᴴ = S.toBlocks₂₁ := by
    ext j a
    change S (Sum.inl a) (Sum.inr j) = S (Sum.inr j) (Sum.inl a)
    exact congr_fun (congr_fun hsymm (Sum.inr j)) (Sum.inl a)
  have hblock :
      (Matrix.fromBlocks S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₁₂ᴴ S.toBlocks₂₂).PosSemidef := by
    rwa [h21, Matrix.fromBlocks_toBlocks]
  obtain ⟨_, W, hAW, hSchur⟩ :=
    (Matrix.PosSemidef.fromBlocks_iff_exists_mul_eq (A := S.toBlocks₁₁)
      (B := S.toBlocks₁₂) (C := S.toBlocks₂₂)).mp hblock
  let k1 : m → ℝ := fun j => W (Sum.inl ()) j
  let K2 : Matrix m n ℝ := Matrix.of fun j i => W (Sum.inr i) j
  have hgain : gainMatrix k1 K2 = Wᵀ := by
    ext j a
    cases a with
    | inl u0 => cases u0; rfl
    | inr i => rfl
  have hA_symm : S.toBlocks₁₁ᵀ = S.toBlocks₁₁ := by
    ext a b
    change S (Sum.inl b) (Sum.inl a) = S (Sum.inl a) (Sum.inl b)
    exact congr_fun (congr_fun hsymm (Sum.inl a)) (Sum.inl b)
  have hB_eq : S.toBlocks₂₁ = gainMatrix k1 K2 * S.toBlocks₁₁ := by
    rw [hgain, ← h21, Matrix.conjTranspose_eq_transpose_of_trivial]
    have htr := congr_arg Matrix.transpose hAW
    rw [Matrix.transpose_mul, hA_symm] at htr
    exact htr.symm
  have hS_eq : S.toBlocks₂₂ - Wᴴ * S.toBlocks₁₁ * W =
      S.toBlocks₂₂ - gainMatrix k1 K2 * S.toBlocks₂₁ᵀ := by
    rw [Matrix.mul_assoc, hAW, ← h21, hgain,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose]
  refine ⟨k1, K2, S.toBlocks₂₂ - gainMatrix k1 K2 * S.toBlocks₂₁ᵀ, hB_eq, rfl, ?_⟩
  rwa [← hS_eq]

/-- Block factorization of a symmetric moment matrix `S` given controller parameters
`(k¹, K², S^v)`: `S = [I; K] * S̄ * [I; K]ᵀ + diag(0, S^v)`. -/
theorem momentMatrix_factorization_of_isControllerParams [Fintype n] [DecidableEq n]
    {S : Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ} (hS : S.IsSymm)
    {k1 : m → ℝ} {K2 : Matrix m n ℝ} {Sv : Matrix m m ℝ}
    (hK : IsControllerParams S k1 K2 Sv) :
    S = Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (gainMatrix k1 K2) *
        S.toBlocks₁₁ *
        (Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (gainMatrix k1 K2))ᵀ +
      Matrix.fromBlocks (0 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) 0 0 Sv := by
  rcases hK with ⟨h21, hSv, _⟩
  have h11 : S.toBlocks₁₁ᵀ = S.toBlocks₁₁ := by
    ext a b
    change S (Sum.inl b) (Sum.inl a) = S (Sum.inl a) (Sum.inl b)
    exact congr_fun (congr_fun hS (Sum.inl a)) (Sum.inl b)
  have h12 : S.toBlocks₁₂ = S.toBlocks₂₁ᵀ := by
    ext a j
    change S (Sum.inl a) (Sum.inr j) = S (Sum.inr j) (Sum.inl a)
    exact (congr_fun (congr_fun hS (Sum.inl a)) (Sum.inr j)).symm
  have h12' : S.toBlocks₁₂ = S.toBlocks₁₁ * (gainMatrix k1 K2)ᵀ := by
    rw [h12, h21, Matrix.transpose_mul, h11]
  have h33 : S.toBlocks₂₂ =
      gainMatrix k1 K2 * S.toBlocks₁₁ * (gainMatrix k1 K2)ᵀ + Sv := by
    rw [hSv, h21, Matrix.transpose_mul, h11, Matrix.mul_assoc]
    abel
  ext a b
  cases a with
  | inl a1 =>
    cases b with
    | inl b1 =>
      simp [Matrix.mul_apply, Matrix.one_apply, Matrix.toBlocks₁₁]
    | inr b2 =>
      have := congr_fun (congr_fun h12' a1) b2
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₁₂,
        Matrix.one_apply] using this
  | inr a2 =>
    cases b with
    | inl b1 =>
      have := congr_fun (congr_fun h21 a2) b1
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₂₁,
        Matrix.one_apply] using this
    | inr b2 =>
      have := congr_fun (congr_fun h33 a2) b2
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₂₂] using this

/-- Closed-loop expansion of the moment residual operator `F̃(S, S_+, S^w)` under controller
parameters `(k¹, K², S^v)`:
`F̃(S, S_+, S^w) = S̄_+ - G(f^K, A^K) S̄ G(f^K, A^K)ᵀ - diag(0, S^w + B S^v Bᵀ)`. -/
theorem momentOperator_eq_closedLoop [Fintype n] [Fintype m]
    (f : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {S : Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ} (hS : S.IsSymm)
    (S' : Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ)
    (Sw : Matrix n n ℝ)
    {k1 : m → ℝ} {K2 : Matrix m n ℝ} {Sv : Matrix m m ℝ}
    (hK : IsControllerParams S k1 K2 Sv) :
    momentOperator f A B S S' Sw =
      S'.toBlocks₁₁ -
        closedLoopMatrix (f + B *ᵥ k1) (A + B * K2) * S.toBlocks₁₁ *
          (closedLoopMatrix (f + B *ᵥ k1) (A + B * K2))ᵀ -
        noiseBlock (Sw + B * Sv * Bᵀ) := by
  classical
  rw [momentOperator_def]
  conv_lhs => rw [momentMatrix_factorization_of_isControllerParams hS hK]
  rw [Matrix.mul_add, Matrix.add_mul]
  have h1 :
      dynamicsMatrix f A B *
          (Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (gainMatrix k1 K2) *
            S.toBlocks₁₁ *
            (Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (gainMatrix k1 K2))ᵀ) *
          (dynamicsMatrix f A B)ᵀ =
        closedLoopMatrix (f + B *ᵥ k1) (A + B * K2) * S.toBlocks₁₁ *
          (closedLoopMatrix (f + B *ᵥ k1) (A + B * K2))ᵀ := by
    have hmul := dynamicsMatrix_mul_fromRows_one_gain f A B k1 K2
    calc
      dynamicsMatrix f A B *
          (Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (gainMatrix k1 K2) *
            S.toBlocks₁₁ *
            (Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (gainMatrix k1 K2))ᵀ) *
          (dynamicsMatrix f A B)ᵀ
          = (dynamicsMatrix f A B *
              Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (gainMatrix k1 K2)) *
            S.toBlocks₁₁ *
            (dynamicsMatrix f A B *
              Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (gainMatrix k1 K2))ᵀ := by
              rw [Matrix.transpose_mul]
              simp only [Matrix.mul_assoc]
      _ = closedLoopMatrix (f + B *ᵥ k1) (A + B * K2) * S.toBlocks₁₁ *
            (closedLoopMatrix (f + B *ᵥ k1) (A + B * K2))ᵀ := by rw [hmul]
  have h2 :
      dynamicsMatrix f A B *
          Matrix.fromBlocks (0 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) 0 0 Sv *
          (dynamicsMatrix f A B)ᵀ =
        noiseBlock (B * Sv * Bᵀ) := by
    ext a b
    cases a <;> cases b <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have h3 : noiseBlock (Sw + B * Sv * Bᵀ) = noiseBlock Sw + noiseBlock (B * Sv * Bᵀ) := by
    ext a b
    cases a <;> cases b <;> simp
  rw [h1, h2, h3]
  abel

/-! ### Recursive affine LTV trajectories -/

/-- State trajectory of the affine LTV system `x_{t+1} = f_t + A_t x_t + B_t u_t + w_t`
(equation (1) of the paper). -/
def stateTrajectory [Fintype n] [Fintype m]
    (f : ℕ → n → ℝ) (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (x0 : n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) : ℕ → n → ℝ
  | 0 => x0
  | t + 1 => f t + A t *ᵥ stateTrajectory f A B x0 u w t + B t *ᵥ u t + w t

@[simp]
theorem stateTrajectory_zero [Fintype n] [Fintype m]
    (f : ℕ → n → ℝ) (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (x0 : n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) :
    stateTrajectory f A B x0 u w 0 = x0 := by rfl

@[simp]
theorem stateTrajectory_succ [Fintype n] [Fintype m]
    (f : ℕ → n → ℝ) (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (x0 : n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) (t : ℕ) :
    stateTrajectory f A B x0 u w (t + 1) =
      f t + A t *ᵥ stateTrajectory f A B x0 u w t + B t *ᵥ u t + w t := by rfl

/-- Closed-loop state trajectory under the affine policy `u_t = k¹_t + K²_t x_t + v_t`
(equation (7) of the paper). -/
def closedLoopState [Fintype n] [Fintype m]
    (f : ℕ → n → ℝ) (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (k1 : ℕ → m → ℝ) (K2 : ℕ → Matrix m n ℝ)
    (x0 : n → ℝ) (v : ℕ → m → ℝ) (w : ℕ → n → ℝ) : ℕ → n → ℝ
  | 0 => x0
  | t + 1 =>
      let xt := closedLoopState f A B k1 K2 x0 v w t
      f t + A t *ᵥ xt + B t *ᵥ (k1 t + K2 t *ᵥ xt + v t) + w t

@[simp]
theorem closedLoopState_zero [Fintype n] [Fintype m]
    (f : ℕ → n → ℝ) (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (k1 : ℕ → m → ℝ) (K2 : ℕ → Matrix m n ℝ)
    (x0 : n → ℝ) (v : ℕ → m → ℝ) (w : ℕ → n → ℝ) :
    closedLoopState f A B k1 K2 x0 v w 0 = x0 := by rfl

@[simp]
theorem closedLoopState_succ [Fintype n] [Fintype m]
    (f : ℕ → n → ℝ) (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (k1 : ℕ → m → ℝ) (K2 : ℕ → Matrix m n ℝ)
    (x0 : n → ℝ) (v : ℕ → m → ℝ) (w : ℕ → n → ℝ) (t : ℕ) :
    closedLoopState f A B k1 K2 x0 v w (t + 1) =
      f t + A t *ᵥ closedLoopState f A B k1 K2 x0 v w t +
        B t *ᵥ (k1 t + K2 t *ᵥ closedLoopState f A B k1 K2 x0 v w t + v t) + w t := by rfl

/-- Control input generated by the affine policy `u_t = k¹_t + K²_t x_t + v_t`. -/
def closedLoopInput [Fintype n] [Fintype m]
    (f : ℕ → n → ℝ) (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (k1 : ℕ → m → ℝ) (K2 : ℕ → Matrix m n ℝ)
    (x0 : n → ℝ) (v : ℕ → m → ℝ) (w : ℕ → n → ℝ) (t : ℕ) : m → ℝ :=
  k1 t + K2 t *ᵥ closedLoopState f A B k1 K2 x0 v w t + v t

theorem closedLoopInput_def [Fintype n] [Fintype m]
    (f : ℕ → n → ℝ) (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (k1 : ℕ → m → ℝ) (K2 : ℕ → Matrix m n ℝ)
    (x0 : n → ℝ) (v : ℕ → m → ℝ) (w : ℕ → n → ℝ) (t : ℕ) :
    closedLoopInput f A B k1 K2 x0 v w t =
      k1 t + K2 t *ᵥ closedLoopState f A B k1 K2 x0 v w t + v t := by rfl

theorem closedLoopState_eq_stateTrajectory [Fintype n] [Fintype m]
    (f : ℕ → n → ℝ) (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (k1 : ℕ → m → ℝ) (K2 : ℕ → Matrix m n ℝ)
    (x0 : n → ℝ) (v : ℕ → m → ℝ) (w : ℕ → n → ℝ) (t : ℕ) :
    closedLoopState f A B k1 K2 x0 v w t =
      stateTrajectory f A B x0 (closedLoopInput f A B k1 K2 x0 v w) w t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih, closedLoopInput]

end

end Papers.arxiv_2403_15228
