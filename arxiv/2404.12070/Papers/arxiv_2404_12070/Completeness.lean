module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Anyszka, "Towards an Approximation
   Theory of Observable Operator Models", arXiv:2404.12070, https://arxiv.org/abs/2404.12070.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12070.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Sum

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Supremum-Norm Continuity and Completeness Obstruction for OOMs

This module formalizes the second half of Section 5 of Wojciech Anyszka's *Towards an
Approximation Theory of Observable Operator Models* (`arXiv:2404.12070`), together with concrete
finite-dimensional and infinite-dimensional stationary stochastic process witnesses, in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2404_12070.obsOp_apply`: shift characterization `(t_a g)(w) = g(a :: w)`,
  multi-step extension `(t_u g)(w) = g(u ++ w)`, and compatibility with word-basis constructors.
* `Papers.arxiv_2404_12070.memℓp_futureDist`,
  `Papers.arxiv_2404_12070.memℓp_futureDistSpace`: uniform boundedness of all future
  distribution vectors in `ℓ^∞(List O, ℝ)`.
* `Papers.arxiv_2404_12070.FutureDistSup`,
  `Papers.arxiv_2404_12070.norm_futureDistSup_eq_ciSup`,
  `Papers.arxiv_2404_12070.isLUB_norm_futureDistSup`: the space `G` equipped with the supremum
  norm `‖g‖_∞ = sup_w |g(w)|`.
* `Papers.arxiv_2404_12070.obsOpSup`, `Papers.arxiv_2404_12070.obsOpSupCLM`,
  `Papers.arxiv_2404_12070.norm_obsOpSup_apply_le`,
  `Papers.arxiv_2404_12070.continuous_obsOpSup`,
  `Papers.arxiv_2404_12070.opNorm_obsOpSupCLM_le_one`: continuity and operator-norm contraction
  `‖t_a‖_∞ ≤ 1` with respect to the supremum norm.
* `Papers.arxiv_2404_12070.finiteDimensional_of_completeSpace_of_rank_le_aleph0`,
  `Papers.arxiv_2404_12070.aleph0_lt_rank_of_completeSpace_of_not_finiteDimensional`,
  `Papers.arxiv_2404_12070.not_countable_basis_of_completeSpace_of_not_finiteDimensional`:
  Baire category proof that any infinite-dimensional Banach space has uncountable Hamel dimension.
* `Papers.arxiv_2404_12070.completeSpace_ofCore_iff_finiteDimensional`,
  `Papers.arxiv_2404_12070.completeSpace_iff_isFiniteDimensionalProcess_of_linearEquiv`,
  `Papers.arxiv_2404_12070.completeSpace_futureDistSup_iff`: for any norm on `G`, `(G, ‖·‖)` is
  complete if and only if `G` is finite-dimensional.
* `Papers.arxiv_2404_12070.altBinaryMeasure`, `Papers.arxiv_2404_12070.altBinaryProcess`,
  `Papers.arxiv_2404_12070.finrank_altBinaryProcess`,
  `Papers.arxiv_2404_12070.completeSpace_futureDistSup_altBinaryProcess`: 2-dimensional stationary
  alternating binary process witness.
* `Papers.arxiv_2404_12070.geomMeasure`, `Papers.arxiv_2404_12070.geomProcess`,
  `Papers.arxiv_2404_12070.linearIndependent_geomProcess`,
  `Papers.arxiv_2404_12070.processDim_geomProcess`,
  `Papers.arxiv_2404_12070.not_completeSpace_ofCore_geomProcess`,
  `Papers.arxiv_2404_12070.not_completeSpace_futureDistSup_geomProcess`: infinite-dimensional
  stationary geometric mixture witness on `ℕ` (`rank = ℵ₀`), incomplete under every norm.

## Source correspondence

* `body.tex`, Section 5, Lemma 5.1:
  `obsOp_apply`.
* `body.tex`, Section 5, Theorem 5.3 (supremum-norm continuity):
  `FutureDistSup`, `obsOpSup`, `obsOpSupCLM`, `norm_obsOpSup_apply_le`, `continuous_obsOpSup`,
  `opNorm_obsOpSupCLM_le_one`.
* `body.tex`, Section 5, Theorem 5.4 (completeness vs finite
  dimensionality via Baire's Category Theorem):
  `finiteDimensional_of_completeSpace_of_rank_le_aleph0`,
  `completeSpace_ofCore_iff_finiteDimensional`,
  `completeSpace_iff_isFiniteDimensionalProcess_of_linearEquiv`,
  `completeSpace_futureDistSup_iff`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Cardinal ENNReal NNReal Topology

namespace Papers.arxiv_2404_12070

/-! ### Shift Evaluation and Supremum Norm on `FutureDistSpace` -/

section ShiftAndSupNorm

variable {Ω O : Type*} [MeasurableSpace Ω]

/-- For any future distribution `g ∈ FutureDistSpace P X`, observation `a ∈ O`, and word
`w ∈ O^*`, the observable operator `t_a` acts by left-prepending `a` (`(t_a g)(w) = g(a :: w)`),
the word operator `t_u` acts by left-prepending `u` (`(t_u g)(w) = g(u ++ w)`), and this agrees
with the Hamel-basis constructor for every word-indexed basis `B` of `FutureDistSpace P X`. -/
theorem obsOp_apply [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : O) (g : FutureDistSpace P X) (w : List O) :
    ((obsOp P X hstat a g : List O → ℝ) w = (g : List O → ℝ) (a :: w)) ∧
    (∀ u : List O, (obsOpWord P X hstat u g : List O → ℝ) w = (g : List O → ℝ) (u ++ w)) ∧
    (∀ {Λ : Set (List O)} (B : Module.Basis Λ ℝ (FutureDistSpace P X)),
      (∀ c : Λ, B c = futureDistVec P X c.1) →
      (B.constr ℝ (fun c : Λ ↦
        condWordProb P X [a] c.1 • futureDistVec P X (c.1 ++ [a])) g : List O → ℝ) w =
        (g : List O → ℝ) (a :: w)) := by
  refine ⟨obsOp_apply_coe P X hstat a g w, fun u ↦ obsOpWord_apply_coe P X hstat u g w, ?_⟩
  intro Λ B hB
  rw [obsOp_eq_constr P X hstat a B hB, obsOp_apply_coe]

/-- Every generator `futureDist P X a` is bounded in `[0, 1]`, hence belongs to `ℓ^∞`. -/
theorem memℓp_futureDist (P : Measure Ω) (X : ℤ → Ω → O) (a : List O) :
    Memℓp (futureDist P X a) ∞ := by
  refine memℓp_infty ⟨1, ?_⟩
  rintro _ ⟨w, rfl⟩
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (futureDist_nonneg P X a w)]
  exact futureDist_le_one P X a w

/-- Every element of `FutureDistSpace P X` is uniformly bounded on `List O`, hence belongs to
`ℓ^∞(List O, ℝ)`. -/
theorem memℓp_futureDistSpace {P : Measure Ω} {X : ℤ → Ω → O} (g : FutureDistSpace P X) :
    Memℓp (g : List O → ℝ) ∞ := by
  have hg : (g : List O → ℝ) ∈ Submodule.span ℝ (Set.range (futureDist P X)) :=
    (mem_futureDistSpace_iff P X _).1 g.2
  refine Submodule.span_induction ?_ zero_memℓp (fun _ _ _ _ hx hy ↦ hx.add hy)
    (fun c _ _ hx ↦ hx.const_smul c) hg
  rintro _ ⟨a, rfl⟩
  exact memℓp_futureDist P X a

/-- For every `g ∈ FutureDistSpace P X`, the set `{ |(g : List O → ℝ) w| | w ∈ List O }` is
bounded above. -/
theorem bddAbove_abs_futureDistSpace {P : Measure Ω} {X : ℤ → Ω → O} (g : FutureDistSpace P X) :
    BddAbove (Set.range fun w : List O ↦ |(g : List O → ℝ) w|) := by
  simpa [Real.norm_eq_abs] using (memℓp_futureDistSpace g).bddAbove

/-- The space `G` of future distributions equipped with the supremum norm
`‖g‖_∞ = sup_{w ∈ O^*} |g(w)|`. -/
@[ext]
structure FutureDistSup (P : Measure Ω) (X : ℤ → Ω → O) where
  /-- Underlying vector in `FutureDistSpace P X`. -/
  val : FutureDistSpace P X

/-- The projection `FutureDistSup.val` is injective. -/
theorem FutureDistSup.val_injective {P : Measure Ω} {X : ℤ → Ω → O} :
    Function.Injective (FutureDistSup.val (P := P) (X := X)) :=
  fun _ _ h ↦ FutureDistSup.ext h

/-- Zero element of `FutureDistSup P X`. -/
noncomputable instance {P : Measure Ω} {X : ℤ → Ω → O} : Zero (FutureDistSup P X) := ⟨⟨0⟩⟩
/-- Addition on `FutureDistSup P X`. -/
noncomputable instance {P : Measure Ω} {X : ℤ → Ω → O} : Add (FutureDistSup P X) :=
  ⟨fun g h ↦ ⟨g.val + h.val⟩⟩
/-- Negation on `FutureDistSup P X`. -/
noncomputable instance {P : Measure Ω} {X : ℤ → Ω → O} : Neg (FutureDistSup P X) :=
  ⟨fun g ↦ ⟨-g.val⟩⟩
/-- Subtraction on `FutureDistSup P X`. -/
noncomputable instance {P : Measure Ω} {X : ℤ → Ω → O} : Sub (FutureDistSup P X) :=
  ⟨fun g h ↦ ⟨g.val - h.val⟩⟩
/-- Natural-number scalar multiplication on `FutureDistSup P X`. -/
noncomputable instance {P : Measure Ω} {X : ℤ → Ω → O} : SMul ℕ (FutureDistSup P X) :=
  ⟨fun n g ↦ ⟨n • g.val⟩⟩
/-- Integer scalar multiplication on `FutureDistSup P X`. -/
noncomputable instance {P : Measure Ω} {X : ℤ → Ω → O} : SMul ℤ (FutureDistSup P X) :=
  ⟨fun z g ↦ ⟨z • g.val⟩⟩
/-- Real scalar multiplication on `FutureDistSup P X`. -/
noncomputable instance {P : Measure Ω} {X : ℤ → Ω → O} : SMul ℝ (FutureDistSup P X) :=
  ⟨fun c g ↦ ⟨c • g.val⟩⟩

@[simp, grind =]
theorem FutureDistSup.val_zero {P : Measure Ω} {X : ℤ → Ω → O} :
    (0 : FutureDistSup P X).val = 0 :=
  rfl

@[simp, grind =]
theorem FutureDistSup.val_add {P : Measure Ω} {X : ℤ → Ω → O} (g h : FutureDistSup P X) :
    (g + h).val = g.val + h.val :=
  rfl

@[simp, grind =]
theorem FutureDistSup.val_neg {P : Measure Ω} {X : ℤ → Ω → O} (g : FutureDistSup P X) :
    (-g).val = -g.val :=
  rfl

@[simp, grind =]
theorem FutureDistSup.val_sub {P : Measure Ω} {X : ℤ → Ω → O} (g h : FutureDistSup P X) :
    (g - h).val = g.val - h.val :=
  rfl

@[simp, grind =]
theorem FutureDistSup.val_smul {P : Measure Ω} {X : ℤ → Ω → O} (c : ℝ)
    (g : FutureDistSup P X) :
    (c • g).val = c • g.val :=
  rfl

/-- Additive commutative group structure on `FutureDistSup P X`. -/
noncomputable instance instAddCommGroupFutureDistSup {P : Measure Ω} {X : ℤ → Ω → O} :
    AddCommGroup (FutureDistSup P X) :=
  FutureDistSup.val_injective.addCommGroup FutureDistSup.val
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `FutureDistSup P X`. -/
noncomputable instance instModuleFutureDistSup {P : Measure Ω} {X : ℤ → Ω → O} :
    Module ℝ (FutureDistSup P X) :=
  let f : FutureDistSup P X →+ FutureDistSpace P X :=
    { toFun := FutureDistSup.val
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  FutureDistSup.val_injective.module ℝ f (fun _ _ ↦ rfl)

/-- Linear equivalence between `FutureDistSup P X` and `FutureDistSpace P X`. -/
noncomputable def FutureDistSup.equiv (P : Measure Ω) (X : ℤ → Ω → O) :
    FutureDistSup P X ≃ₗ[ℝ] FutureDistSpace P X where
  toFun := FutureDistSup.val
  invFun := FutureDistSup.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem FutureDistSup.equiv_apply (P : Measure Ω) (X : ℤ → Ω → O) (g : FutureDistSup P X) :
    FutureDistSup.equiv P X g = g.val :=
  rfl

@[simp]
theorem FutureDistSup.equiv_symm_apply (P : Measure Ω) (X : ℤ → Ω → O) (g : FutureDistSpace P X) :
    (FutureDistSup.equiv P X).symm g = ⟨g⟩ :=
  rfl

/-- Canonical linear embedding of `FutureDistSup P X` into `ℓ^∞(List O, ℝ)`. -/
noncomputable def FutureDistSup.toLpInfty (P : Measure Ω) (X : ℤ → Ω → O) :
    FutureDistSup P X →ₗ[ℝ] lp (fun _ : List O ↦ ℝ) ∞ where
  toFun g := ⟨(g.val : List O → ℝ), memℓp_futureDistSpace g.val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem FutureDistSup.coe_toLpInfty (P : Measure Ω) (X : ℤ → Ω → O) (g : FutureDistSup P X) :
    (FutureDistSup.toLpInfty P X g : List O → ℝ) = (g.val : List O → ℝ) :=
  rfl

/-- The linear embedding `FutureDistSup.toLpInfty P X` into `ℓ^∞(List O, ℝ)` is injective. -/
theorem FutureDistSup.toLpInfty_injective (P : Measure Ω) (X : ℤ → Ω → O) :
    Function.Injective (FutureDistSup.toLpInfty P X) := by
  intro g₁ g₂ h
  ext1
  exact Subtype.ext (congrArg (fun f : lp (fun _ : List O ↦ ℝ) ∞ ↦ (f : List O → ℝ)) h)

/-- Supremum-norm induced normed additive commutative group structure on `FutureDistSup P X`. -/
noncomputable instance instNormedAddCommGroupFutureDistSup {P : Measure Ω} {X : ℤ → Ω → O} :
    NormedAddCommGroup (FutureDistSup P X) :=
  NormedAddCommGroup.induced (FutureDistSup P X) (lp (fun _ : List O ↦ ℝ) ∞)
    (FutureDistSup.toLpInfty P X) (FutureDistSup.toLpInfty_injective P X)

/-- Supremum-norm induced real normed vector space structure on `FutureDistSup P X`. -/
noncomputable instance instNormedSpaceFutureDistSup {P : Measure Ω} {X : ℤ → Ω → O} :
    NormedSpace ℝ (FutureDistSup P X) :=
  NormedSpace.induced ℝ (FutureDistSup P X) (lp (fun _ : List O ↦ ℝ) ∞)
    (FutureDistSup.toLpInfty P X)

/-- The norm on `FutureDistSup P X` coincides with the `ℓ^∞` norm of `toLpInfty`. -/
theorem norm_futureDistSup_eq_lp {P : Measure Ω} {X : ℤ → Ω → O} (g : FutureDistSup P X) :
    ‖g‖ = ‖FutureDistSup.toLpInfty P X g‖ :=
  rfl

/-- Explicit supremum formula `‖g‖_∞ = ⨆ w : List O, |(g.val : List O → ℝ) w|` for the norm
on `FutureDistSup P X`. -/
theorem norm_futureDistSup_eq_ciSup {P : Measure Ω} {X : ℤ → Ω → O} (g : FutureDistSup P X) :
    ‖g‖ = ⨆ w : List O, |(g.val : List O → ℝ) w| := by
  rw [norm_futureDistSup_eq_lp, lp.norm_eq_ciSup]
  simp [Real.norm_eq_abs]

/-- Least upper bound characterization of the supremum norm on `FutureDistSup P X`. -/
theorem isLUB_norm_futureDistSup {P : Measure Ω} {X : ℤ → Ω → O} (g : FutureDistSup P X) :
    IsLUB (Set.range fun w : List O ↦ |(g.val : List O → ℝ) w|) ‖g‖ := by
  rw [norm_futureDistSup_eq_ciSup]
  exact isLUB_ciSup (bddAbove_abs_futureDistSpace g.val)

/-- Pointwise bound `|g(w)| ≤ ‖g‖_∞` for every word `w ∈ O^*`. -/
theorem abs_apply_le_norm_futureDistSup {P : Measure Ω} {X : ℤ → Ω → O} (g : FutureDistSup P X)
    (w : List O) :
    |(g.val : List O → ℝ) w| ≤ ‖g‖ :=
  (isLUB_norm_futureDistSup g).1 ⟨w, rfl⟩

/-- Upper-bound criterion `‖g‖_∞ ≤ C` from a uniform pointwise bound `|g(w)| ≤ C`. -/
theorem norm_futureDistSup_le_of_forall_abs_le {P : Measure Ω} {X : ℤ → Ω → O}
    (g : FutureDistSup P X) {C : ℝ} (h : ∀ w : List O, |(g.val : List O → ℝ) w| ≤ C) :
    ‖g‖ ≤ C := by
  refine (isLUB_norm_futureDistSup g).2 ?_
  rintro _ ⟨w, rfl⟩
  exact h w

/-- The observable operator `t_a` lifted to `FutureDistSup P X` as a linear map. -/
noncomputable def obsOpSup [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : O) :
    FutureDistSup P X →ₗ[ℝ] FutureDistSup P X where
  toFun g := ⟨obsOp P X hstat a g.val⟩
  map_add' g₁ g₂ := by ext1; exact (obsOp P X hstat a).map_add g₁.val g₂.val
  map_smul' c g := by ext1; exact (obsOp P X hstat a).map_smul c g.val

@[simp]
theorem obsOpSup_apply_val [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : O) (g : FutureDistSup P X) :
    (obsOpSup P X hstat a g).val = obsOp P X hstat a g.val :=
  rfl

/-- Pointwise shift formula `((obsOpSup P X hstat a g).val) w = g.val (a :: w)`. -/
theorem obsOpSup_apply [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : O) (g : FutureDistSup P X) (w : List O) :
    ((obsOpSup P X hstat a g).val : List O → ℝ) w = (g.val : List O → ℝ) (a :: w) :=
  obsOp_apply_coe P X hstat a g.val w

/-- Multi-symbol observable operator `t_u` lifted to `FutureDistSup P X`. -/
noncomputable def obsOpWordSup [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (u : List O) :
    FutureDistSup P X →ₗ[ℝ] FutureDistSup P X where
  toFun g := ⟨obsOpWord P X hstat u g.val⟩
  map_add' g₁ g₂ := by ext1; exact (obsOpWord P X hstat u).map_add g₁.val g₂.val
  map_smul' c g := by ext1; exact (obsOpWord P X hstat u).map_smul c g.val

/-- Pointwise shift formula `((obsOpWordSup P X hstat u g).val) w = g.val (u ++ w)`. -/
theorem obsOpWordSup_apply [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (u : List O) (g : FutureDistSup P X) (w : List O) :
    ((obsOpWordSup P X hstat u g).val : List O → ℝ) w = (g.val : List O → ℝ) (u ++ w) :=
  obsOpWord_apply_coe P X hstat u g.val w

/-- Contractive supremum-norm estimate `‖t_a g‖_∞ ≤ ‖g‖_∞`. -/
theorem norm_obsOpSup_apply_le [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : O) (g : FutureDistSup P X) :
    ‖obsOpSup P X hstat a g‖ ≤ ‖g‖ := by
  refine norm_futureDistSup_le_of_forall_abs_le _ fun w ↦ ?_
  rw [obsOpSup_apply]
  exact abs_apply_le_norm_futureDistSup g (a :: w)

/-- Contractive supremum-norm estimate `‖t_u g‖_∞ ≤ ‖g‖_∞` for any finite word `u`. -/
theorem norm_obsOpWordSup_apply_le [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (u : List O) (g : FutureDistSup P X) :
    ‖obsOpWordSup P X hstat u g‖ ≤ ‖g‖ := by
  refine norm_futureDistSup_le_of_forall_abs_le _ fun w ↦ ?_
  rw [obsOpWordSup_apply]
  exact abs_apply_le_norm_futureDistSup g (u ++ w)

/-- The observable operator `t_a` as a continuous linear operator on `FutureDistSup P X`. -/
noncomputable def obsOpSupCLM [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : O) :
    FutureDistSup P X →L[ℝ] FutureDistSup P X :=
  (obsOpSup P X hstat a).mkContinuous 1 fun g ↦ by
    simpa only [one_mul] using norm_obsOpSup_apply_le P X hstat a g

@[simp]
theorem obsOpSupCLM_apply [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : O) (g : FutureDistSup P X) :
    obsOpSupCLM P X hstat a g = obsOpSup P X hstat a g :=
  rfl

/-- Each observable operator `t_a` is continuous with respect to the supremum norm on `G`. -/
theorem continuous_obsOpSup [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : O) :
    Continuous (obsOpSup P X hstat a) :=
  (obsOpSupCLM P X hstat a).continuous

/-- Operator norm bound `‖t_a‖_∞ ≤ 1` in the supremum norm on `G`. -/
theorem opNorm_obsOpSupCLM_le_one [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : O) :
    ‖obsOpSupCLM P X hstat a‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one fun g ↦ by
    simpa only [one_mul] using norm_obsOpSup_apply_le P X hstat a g

/-- The multi-symbol observable operator `t_u` as a continuous linear operator on
`FutureDistSup P X`. -/
noncomputable def obsOpWordSupCLM [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (u : List O) :
    FutureDistSup P X →L[ℝ] FutureDistSup P X :=
  (obsOpWordSup P X hstat u).mkContinuous 1 fun g ↦ by
    simpa only [one_mul] using norm_obsOpWordSup_apply_le P X hstat u g

/-- Multi-symbol operator norm bound `‖t_u‖_∞ ≤ 1` in the supremum norm on `G`. -/
theorem opNorm_obsOpWordSupCLM_le_one [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (u : List O) :
    ‖obsOpWordSupCLM P X hstat u‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one fun g ↦ by
    simpa only [one_mul] using norm_obsOpWordSup_apply_le P X hstat u g

end ShiftAndSupNorm

/-! ### Baire Category Theorem for Countable-Dimension Banach Spaces & Completeness of `G` -/

section BaireCompleteness

/-- By Baire's Category Theorem, any complete normed space over a complete nontrivially normed field
whose vector-space dimension is at most `ℵ₀` must be finite-dimensional. -/
theorem finiteDimensional_of_completeSpace_of_rank_le_aleph0
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (hrank : Module.rank 𝕜 E ≤ Cardinal.aleph0) :
    FiniteDimensional 𝕜 E := by
  classical
  by_contra hnot
  let b := Module.Basis.ofVectorSpace 𝕜 E
  let ι := Module.Basis.ofVectorSpaceIndex 𝕜 E
  have hcard : #ι ≤ Cardinal.aleph0 := by
    simpa [ι, b.mk_eq_rank''] using hrank
  have hcnt : Countable ι := Cardinal.mk_le_aleph0_iff.mp hcard
  have hne : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact hnot b.finiteDimensional_of_finite
  obtain ⟨φ, hφ⟩ := exists_surjective_nat ι
  let v : ℕ → E := fun n ↦ b (φ n)
  have hspan : Submodule.span 𝕜 (Set.range v) = ⊤ := by
    have hrange : Set.range v = Set.range b := by
      ext x
      constructor
      · rintro ⟨n, rfl⟩; exact ⟨φ n, rfl⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨n, rfl⟩ := hφ i
        exact ⟨n, rfl⟩
    rw [hrange]
    exact b.span_eq
  let V : ℕ → Submodule 𝕜 E := fun n ↦
    Submodule.span 𝕜 (((Finset.range (n + 1)).image v : Finset E) : Set E)
  have hfin : ∀ n, FiniteDimensional 𝕜 (V n) := fun n ↦
    FiniteDimensional.span_of_finite 𝕜 (Finset.finite_toSet _)
  have hclosed : ∀ n, IsClosed (V n : Set E) := fun n ↦ by
    have := hfin n
    exact (V n).isClosed_of_finiteDimensional
  have hproper : ∀ n, V n ≠ ⊤ := by
    intro n htop
    have := hfin n
    have : FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 E) := htop ▸ inferInstance
    exact hnot (Submodule.topEquiv.finiteDimensional)
  have hint : ∀ n, interior (V n : Set E) = ∅ := by
    intro n
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    exact hproper n ((V n).eq_top_of_nonempty_interior' ⟨x, hx⟩)
  have hnd : ∀ n, IsNowhereDense (V n : Set E) := fun n ↦
    (hclosed n).isNowhereDense_iff.mpr (hint n)
  have hcov : (⋃ n : ℕ, (V n : Set E)) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ?_
    have hx : x ∈ Submodule.span 𝕜 (Set.range v) := hspan.symm ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
    let N : ℕ := c.support.sup id
    refine ⟨N, ?_⟩
    rw [← hc, Finsupp.sum]
    refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hk_le : k ≤ N := Finset.le_sup (f := id) hk
    exact Finset.mem_coe.2
      (Finset.mem_image_of_mem v (Finset.mem_range.2 (Nat.lt_succ_of_le hk_le)))
  have hempty : interior (⋃ n : ℕ, (V n : Set E)) = ∅ :=
    interior_iUnion_eq_empty_of_isClosed_nat hclosed hnd
  rw [hcov, interior_univ] at hempty
  exact Set.univ_nonempty.ne_empty hempty

/-- Any infinite-dimensional Banach space over a complete nontrivially normed field has strictly
uncountable Hamel dimension (`ℵ₀ < dim_𝕜 E`). -/
theorem aleph0_lt_rank_of_completeSpace_of_not_finiteDimensional
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    Cardinal.aleph0 < Module.rank 𝕜 E := by
  by_contra hle
  exact hinf (finiteDimensional_of_completeSpace_of_rank_le_aleph0 (not_lt.mp hle))

/-- No infinite-dimensional Banach space over a complete nontrivially normed field admits a
countable Hamel basis. -/
theorem not_countable_basis_of_completeSpace_of_not_finiteDimensional
    {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (hinf : ¬ FiniteDimensional 𝕜 E) (b : Module.Basis ι 𝕜 E) :
    ¬ Countable ι := by
  intro hcnt
  have hrange : (Set.range b).Countable := Set.countable_range b
  have hcard : #(Set.range b) ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.mpr hrange
  have hrank : Module.rank 𝕜 E ≤ Cardinal.aleph0 := by
    calc
      Module.rank 𝕜 E = Module.rank 𝕜 (⊤ : Submodule 𝕜 E) := (rank_top 𝕜 E).symm
      _ = Module.rank 𝕜 (Submodule.span 𝕜 (Set.range b)) := by rw [b.span_eq]
      _ ≤ #(Set.range b) := rank_span_le (Set.range b)
      _ ≤ Cardinal.aleph0 := hcard
  exact hinf (finiteDimensional_of_completeSpace_of_rank_le_aleph0 hrank)

private structure CoreNormCarrier (E : Type*) where
  val : E

private instance {E : Type*} [Zero E] : Zero (CoreNormCarrier E) := ⟨⟨0⟩⟩
private instance {E : Type*} [Add E] : Add (CoreNormCarrier E) :=
  ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
private instance {E : Type*} [Neg E] : Neg (CoreNormCarrier E) := ⟨fun x ↦ ⟨-x.val⟩⟩
private instance {E : Type*} [Sub E] : Sub (CoreNormCarrier E) :=
  ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
private instance {E : Type*} [SMul ℕ E] : SMul ℕ (CoreNormCarrier E) :=
  ⟨fun n x ↦ ⟨n • x.val⟩⟩
private instance {E : Type*} [SMul ℤ E] : SMul ℤ (CoreNormCarrier E) :=
  ⟨fun z x ↦ ⟨z • x.val⟩⟩
private instance {E : Type*} [SMul ℝ E] : SMul ℝ (CoreNormCarrier E) :=
  ⟨fun r x ↦ ⟨r • x.val⟩⟩

private lemma CoreNormCarrier.val_injective {E : Type*} :
    Function.Injective (CoreNormCarrier.val (E := E)) :=
  fun x y h ↦ by cases x; cases y; cases h; rfl

private instance {E : Type*} [AddCommGroup E] : AddCommGroup (CoreNormCarrier E) :=
  CoreNormCarrier.val_injective.addCommGroup CoreNormCarrier.val
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private instance {E : Type*} [AddCommGroup E] [Module ℝ E] : Module ℝ (CoreNormCarrier E) :=
  let f : CoreNormCarrier E →+ E :=
    { toFun := CoreNormCarrier.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  CoreNormCarrier.val_injective.module ℝ f (fun _ _ ↦ rfl)

private instance {E : Type*} [Norm E] : Norm (CoreNormCarrier E) := ⟨fun x ↦ ‖x.val‖⟩

private lemma CoreNormCarrier.ext_iff' {E : Type*} {x y : CoreNormCarrier E} :
    x = y ↔ x.val = y.val :=
  ⟨congrArg CoreNormCarrier.val, fun h ↦ by cases x; cases y; cases h; rfl⟩

private theorem core_norm_lift {E : Type*} [AddCommGroup E] [Module ℝ E] [Norm E]
    (c : NormedSpace.Core ℝ E) : NormedSpace.Core ℝ (CoreNormCarrier E) where
  norm_nonneg x := c.norm_nonneg x.val
  norm_smul r x := c.norm_smul r x.val
  norm_triangle x y := c.norm_triangle x.val y.val
  norm_eq_zero_iff x := by
    rw [CoreNormCarrier.ext_iff']
    change ‖x.val‖ = 0 ↔ x.val = 0
    exact c.norm_eq_zero_iff x.val

private theorem completeSpace_coreNormCarrier_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Norm E] (c : NormedSpace.Core ℝ E) :
    @CompleteSpace (CoreNormCarrier E)
        (NormedAddCommGroup.ofCore (core_norm_lift c)).toUniformSpace ↔
      @CompleteSpace E (NormedAddCommGroup.ofCore c).toUniformSpace := by
  let instN : NormedAddCommGroup (CoreNormCarrier E) :=
    NormedAddCommGroup.ofCore (core_norm_lift c)
  let instE : NormedAddCommGroup E := NormedAddCommGroup.ofCore c
  have hiso : @Isometry (CoreNormCarrier E) E instN.toPseudoEMetricSpace instE.toPseudoEMetricSpace
      CoreNormCarrier.val :=
    @Isometry.of_dist_eq (CoreNormCarrier E) E instN.toPseudoMetricSpace instE.toPseudoMetricSpace
      CoreNormCarrier.val (fun _ _ ↦ rfl)
  have hue : @IsUniformEmbedding (CoreNormCarrier E) E instN.toUniformSpace instE.toUniformSpace
      CoreNormCarrier.val :=
    @Isometry.isUniformEmbedding (CoreNormCarrier E) E instN.toEMetricSpace
      instE.toPseudoEMetricSpace CoreNormCarrier.val hiso
  exact @completeSpace_congr (CoreNormCarrier E) E instN.toUniformSpace instE.toUniformSpace
    ⟨CoreNormCarrier.val, CoreNormCarrier.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ hue

/-- For any norm on `FutureDistSpace P X` (given by a `NormedSpace.Core`), the normed space
`(G, ‖·‖)` is complete if and only if `G` is finite-dimensional. -/
theorem completeSpace_ofCore_iff_finiteDimensional {Ω O : Type*} [MeasurableSpace Ω] [Countable O]
    (P : Measure Ω) (X : ℤ → Ω → O) [Norm (FutureDistSpace P X)]
    (c : NormedSpace.Core ℝ (FutureDistSpace P X)) :
    @CompleteSpace (FutureDistSpace P X) (NormedAddCommGroup.ofCore c).toUniformSpace ↔
      FiniteDimensional ℝ (FutureDistSpace P X) := by
  let instN : NormedAddCommGroup (CoreNormCarrier (FutureDistSpace P X)) :=
    NormedAddCommGroup.ofCore (core_norm_lift c)
  let instS : NormedSpace ℝ (CoreNormCarrier (FutureDistSpace P X)) :=
    NormedSpace.ofCore (core_norm_lift c)
  let e : CoreNormCarrier (FutureDistSpace P X) ≃ₗ[ℝ] FutureDistSpace P X :=
    { toFun := CoreNormCarrier.val
      invFun := CoreNormCarrier.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [← completeSpace_coreNormCarrier_iff c]
  constructor
  · intro hcomp
    have hrank : Module.rank ℝ (CoreNormCarrier (FutureDistSpace P X)) ≤ Cardinal.aleph0 := by
      rw [e.rank_eq]
      exact futureDistSpace_rank_le_aleph0 P X
    have hfin : FiniteDimensional ℝ (CoreNormCarrier (FutureDistSpace P X)) :=
      finiteDimensional_of_completeSpace_of_rank_le_aleph0 hrank
    exact e.finiteDimensional
  · intro hfin
    have : FiniteDimensional ℝ (CoreNormCarrier (FutureDistSpace P X)) := e.symm.finiteDimensional
    exact FiniteDimensional.completeSpace ℝ (CoreNormCarrier (FutureDistSpace P X))

/-- For any norm on `FutureDistSpace P X`, completeness is equivalent to
`IsFiniteDimensionalProcess`. -/
theorem completeSpace_ofCore_iff_isFiniteDimensionalProcess {Ω O : Type*} [MeasurableSpace Ω]
    [Countable O] (P : Measure Ω) (X : ℤ → Ω → O) [Norm (FutureDistSpace P X)]
    (c : NormedSpace.Core ℝ (FutureDistSpace P X)) :
    @CompleteSpace (FutureDistSpace P X) (NormedAddCommGroup.ofCore c).toUniformSpace ↔
      IsFiniteDimensionalProcess P X :=
  completeSpace_ofCore_iff_finiteDimensional P X c

/-- Any normed real vector space `E` linearly isomorphic to `FutureDistSpace P X` is complete if
and only if `IsFiniteDimensionalProcess P X`. -/
theorem completeSpace_iff_isFiniteDimensionalProcess_of_linearEquiv {Ω O : Type*}
    [MeasurableSpace Ω] [Countable O] (P : Measure Ω) (X : ℤ → Ω → O)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : FutureDistSpace P X ≃ₗ[ℝ] E) :
    CompleteSpace E ↔ IsFiniteDimensionalProcess P X := by
  constructor
  · intro hcomp
    let b := Module.Basis.ofVectorSpace ℝ (FutureDistSpace P X)
    let ι := Module.Basis.ofVectorSpaceIndex ℝ (FutureDistSpace P X)
    have hcard : #ι ≤ Cardinal.aleph0 := by
      simpa [ι, b.mk_eq_rank''] using futureDistSpace_rank_le_aleph0 P X
    have hcnt : Countable ι := Cardinal.mk_le_aleph0_iff.mp hcard
    have hrange : (Set.range (b.map e)).Countable := Set.countable_range _
    have hcardE : #(Set.range (b.map e)) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr hrange
    have hrank : Module.rank ℝ E ≤ Cardinal.aleph0 := by
      calc
        Module.rank ℝ E = Module.rank ℝ (⊤ : Submodule ℝ E) := (rank_top ℝ E).symm
        _ = Module.rank ℝ (Submodule.span ℝ (Set.range (b.map e))) := by rw [(b.map e).span_eq]
        _ ≤ #(Set.range (b.map e)) := rank_span_le _
        _ ≤ Cardinal.aleph0 := hcardE
    have hfin : FiniteDimensional ℝ E :=
      finiteDimensional_of_completeSpace_of_rank_le_aleph0 hrank
    exact e.symm.finiteDimensional
  · intro hfin
    have : FiniteDimensional ℝ (FutureDistSpace P X) := hfin
    have : FiniteDimensional ℝ E := e.finiteDimensional
    exact FiniteDimensional.completeSpace ℝ E

/-- Any normed real vector space `E` linearly isomorphic to `FutureDistSpace P X` is complete if
and only if `FutureDistSpace P X` is finite-dimensional. -/
theorem completeSpace_iff_finiteDimensional_of_linearEquiv {Ω O : Type*}
    [MeasurableSpace Ω] [Countable O] (P : Measure Ω) (X : ℤ → Ω → O)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : FutureDistSpace P X ≃ₗ[ℝ] E) :
    CompleteSpace E ↔ FiniteDimensional ℝ (FutureDistSpace P X) :=
  completeSpace_iff_isFiniteDimensionalProcess_of_linearEquiv P X e

/-- In the supremum norm, `FutureDistSup P X` is a Banach space if and only if the process is
finite-dimensional. -/
theorem completeSpace_futureDistSup_iff {Ω O : Type*} [MeasurableSpace Ω] [Countable O]
    (P : Measure Ω) (X : ℤ → Ω → O) :
    CompleteSpace (FutureDistSup P X) ↔ IsFiniteDimensionalProcess P X :=
  completeSpace_iff_isFiniteDimensionalProcess_of_linearEquiv P X (FutureDistSup.equiv P X).symm

end BaireCompleteness

/-! ### Non-Degenerate Stationary Process Witnesses -/

section Witnesses

/-! #### Witness 1: Period-2 Alternating Binary Process (`dim G = 2`) -/

/-- Uniform probability measure on `Bool`. -/
noncomputable def altBinaryMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Period-2 alternating binary process `X_t(ω)` on `Ω = Bool`, `O = Bool`. -/
def altBinaryProcess (t : ℤ) (ω : Bool) : Bool :=
  if t % 2 = 0 then ω else !ω

/-- `altBinaryMeasure` is a probability measure on `Bool`. -/
instance isProbabilityMeasure_altBinaryMeasure : IsProbabilityMeasure altBinaryMeasure := by
  constructor
  simp only [altBinaryMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

/-- `altBinaryProcess` is stationary with respect to `altBinaryMeasure`. -/
theorem isStationaryProcess_altBinaryProcess :
    IsStationaryProcess altBinaryMeasure altBinaryProcess := by
  refine ⟨fun _ ↦ measurable_of_countable _, fun k t a l ↦ ?_⟩
  rcases Int.even_or_odd l with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hstep : ∀ s : ℤ, altBinaryProcess (s + l) = altBinaryProcess s := by
      intro s
      ext ω
      have hmod : (s + l) % 2 = s % 2 := by omega
      simp [altBinaryProcess, hmod]
    simp [hstep]
  · have hstep : ∀ s : ℤ, altBinaryProcess (s + l) = fun ω ↦ altBinaryProcess s (!ω) := by
      intro s
      ext ω
      by_cases hs : s % 2 = 0
      · have hs' : (s + l) % 2 ≠ 0 := by omega
        simp [altBinaryProcess, hs, hs']
      · have hs' : (s + l) % 2 = 0 := by omega
        simp [altBinaryProcess, hs, hs']
    have hswap : ∀ E : Set Bool, altBinaryMeasure (Bool.not ⁻¹' E) = altBinaryMeasure E := by
      intro E
      classical
      simp only [altBinaryMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, Measure.dirac_apply]
      by_cases ht : true ∈ E <;> by_cases hf : false ∈ E <;> simp [ht, hf, add_comm]
    have hset : {ω | ∀ i : Fin k, altBinaryProcess (t i + l) ω = a i} =
        Bool.not ⁻¹' {ω | ∀ i : Fin k, altBinaryProcess (t i) ω = a i} := by
      ext ω
      simp [hstep]
    rw [hset, hswap]

private theorem altBinaryMeasure_singleton (x : Bool) : altBinaryMeasure {x} = 1 / 2 := by
  classical
  cases x <;> simp [altBinaryMeasure]

private theorem altBinaryMeasure_real_singleton (x : Bool) :
    altBinaryMeasure.real {x} = 1 / 2 := by
  simp [Measure.real, altBinaryMeasure_singleton]

private theorem wordEvent_altBinaryProcess_singleton (x : Bool) :
    wordEvent altBinaryProcess 0 [x] = {x} := by
  ext ω
  simp [altBinaryProcess]

private theorem wordProb_altBinaryProcess_singleton (x : Bool) :
    wordProb altBinaryMeasure altBinaryProcess [x] = 1 / 2 := by
  rw [wordProb_def, wordEvent_altBinaryProcess_singleton, altBinaryMeasure_real_singleton]

private theorem wordEvent_altBinaryProcess_two (x y : Bool) :
    wordEvent altBinaryProcess 0 [x, y] = if y = !x then {x} else ∅ := by
  ext ω
  simp only [mem_wordEvent_iff]
  have h0 : altBinaryProcess (0 + (0 : ℕ)) ω = ω := by simp [altBinaryProcess]
  have h1 : altBinaryProcess (0 + (1 : ℕ)) ω = !ω := by simp [altBinaryProcess]
  by_cases hy : y = !x
  · subst hy
    simp only [↓reduceIte, Set.mem_singleton_iff]
    constructor
    · intro h
      have hfst := h ⟨0, by simp⟩
      change altBinaryProcess (0 + (0 : ℕ)) ω = x at hfst
      rwa [h0] at hfst
    · rintro rfl ⟨i, hi⟩
      match i with
      | 0 => simp [altBinaryProcess]
      | 1 => simp [altBinaryProcess]
      | _ + 2 => simp at hi
  · simp only [hy, ↓reduceIte, Set.mem_empty_iff_false, iff_false]
    intro h
    have hfst := h ⟨0, by simp⟩
    have hsnd := h ⟨1, by simp⟩
    change altBinaryProcess (0 + (0 : ℕ)) ω = x at hfst
    change altBinaryProcess (0 + (1 : ℕ)) ω = y at hsnd
    rw [h0] at hfst
    rw [h1, hfst] at hsnd
    exact hy hsnd.symm

/-- Single-step future distribution `g_{[x]}([y])` of `altBinaryProcess`. -/
theorem futureDist_altBinaryProcess_singleton (x y : Bool) :
    futureDist altBinaryMeasure altBinaryProcess [x] [y] = if y = !x then 1 else 0 := by
  rw [isStationaryProcess_altBinaryProcess.futureDist_eq_div [x] [y]]
  have hpair : ([x] ++ [y] : List Bool) = [x, y] := rfl
  rw [hpair, wordProb_def, wordEvent_altBinaryProcess_two, wordProb_altBinaryProcess_singleton]
  split_ifs with hy
  · simp [altBinaryMeasure_real_singleton]
  · simp

private theorem mem_wordEvent_altBinaryProcess_shift_even (m : ℕ) (ω : Bool) (b : List Bool) :
    ω ∈ wordEvent altBinaryProcess (2 * (m : ℤ)) b ↔ ω ∈ wordEvent altBinaryProcess 0 b := by
  simp only [mem_wordEvent_iff]
  refine forall_congr' fun i ↦ ?_
  have hmod : (2 * (m : ℤ) + (i : ℕ)) % 2 = (0 + (i : ℕ)) % 2 := by omega
  simp [altBinaryProcess, hmod]

private theorem mem_wordEvent_altBinaryProcess_shift_odd (m : ℕ) (ω : Bool) (b : List Bool) :
    ω ∈ wordEvent altBinaryProcess (2 * (m : ℤ) + 1) b ↔ ω ∈ wordEvent altBinaryProcess 1 b := by
  simp only [mem_wordEvent_iff]
  refine forall_congr' fun i ↦ ?_
  have hmod : (2 * (m : ℤ) + 1 + (i : ℕ)) % 2 = (1 + (i : ℕ)) % 2 := by omega
  simp [altBinaryProcess, hmod]

private theorem mem_wordEvent_altBinaryProcess_one_iff (ω : Bool) (b : List Bool) :
    ω ∈ wordEvent altBinaryProcess 1 b ↔ (!ω) ∈ wordEvent altBinaryProcess 0 b := by
  simp only [mem_wordEvent_iff]
  refine forall_congr' fun i ↦ ?_
  by_cases hi : ((i : ℕ) : ℤ) % 2 = 0
  · have hi1 : (1 + ((i : ℕ) : ℤ)) % 2 ≠ 0 := by omega
    simp [altBinaryProcess, hi, hi1]
  · have hi1 : (1 + ((i : ℕ) : ℤ)) % 2 = 0 := by omega
    simp [altBinaryProcess, hi, hi1]

private theorem futureDistVec_altBinaryProcess_nil :
    futureDistVec altBinaryMeasure altBinaryProcess [] =
      (1 / 2 : ℝ) • futureDistVec altBinaryMeasure altBinaryProcess [true] +
      (1 / 2 : ℝ) • futureDistVec altBinaryMeasure altBinaryProcess [false] := by
  ext b
  have hnil : (futureDistVec altBinaryMeasure altBinaryProcess [] : List Bool → ℝ) b =
      wordProb altBinaryMeasure altBinaryProcess b := by
    simp [isStationaryProcess_altBinaryProcess.futureDist_nil_left]
  rw [hnil]
  simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    coe_futureDistVec, isStationaryProcess_altBinaryProcess.futureDist_eq_div]
  rw [wordProb_altBinaryProcess_singleton true, wordProb_altBinaryProcess_singleton false]
  have hpart (x : Bool) : wordEvent altBinaryProcess 0 ([x] ++ b) =
      {x} ∩ wordEvent altBinaryProcess 1 b := by
    rw [wordEvent_append, wordEvent_altBinaryProcess_singleton]
    rfl
  have hsplit : wordEvent altBinaryProcess 0 b =
      ({true} ∩ wordEvent altBinaryProcess 0 b) ∪ ({false} ∩ wordEvent altBinaryProcess 0 b) := by
    ext ω
    cases ω <;> simp
  have hm0 : MeasurableSet (wordEvent altBinaryProcess 0 b) :=
    measurableSet_wordEvent isStationaryProcess_altBinaryProcess.measurable_coord 0 b
  have hdisj : Disjoint ({true} ∩ wordEvent altBinaryProcess 0 b)
      ({false} ∩ wordEvent altBinaryProcess 0 b) := by
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff] at h₁ h₂
    exact Bool.noConfusion (h₁.1.symm.trans h₂.1)
  have hsum : wordProb altBinaryMeasure altBinaryProcess b =
      altBinaryMeasure.real ({true} ∩ wordEvent altBinaryProcess 0 b) +
      altBinaryMeasure.real ({false} ∩ wordEvent altBinaryProcess 0 b) := by
    rw [wordProb_def]
    conv_lhs => rw [hsplit]
    exact measureReal_union hdisj (MeasurableSet.inter (measurableSet_singleton _) hm0)
      (measure_ne_top altBinaryMeasure _) (measure_ne_top altBinaryMeasure _)
  have hswap (x : Bool) :
      altBinaryMeasure.real ({!x} ∩ wordEvent altBinaryProcess 0 b) =
        altBinaryMeasure.real ({x} ∩ wordEvent altBinaryProcess 1 b) := by
    classical
    by_cases hx : (!x) ∈ wordEvent altBinaryProcess 0 b
    · have hx1 : x ∈ wordEvent altBinaryProcess 1 b :=
        (mem_wordEvent_altBinaryProcess_one_iff x b).2 hx
      have s1 : {!x} ∩ wordEvent altBinaryProcess 0 b = {!x} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hx⟩⟩
      have s2 : {x} ∩ wordEvent altBinaryProcess 1 b = {x} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hx1⟩⟩
      rw [s1, s2, altBinaryMeasure_real_singleton, altBinaryMeasure_real_singleton]
    · have hx1 : x ∉ wordEvent altBinaryProcess 1 b :=
        mt (mem_wordEvent_altBinaryProcess_one_iff x b).1 hx
      have s1 : {!x} ∩ wordEvent altBinaryProcess 0 b = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl, h⟩
        exact hx h
      have s2 : {x} ∩ wordEvent altBinaryProcess 1 b = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl, h⟩
        exact hx1 h
      rw [s1, s2]
  rw [hsum]
  conv_lhs =>
    lhs
    rw [← Bool.not_false, hswap false]
  conv_lhs =>
    rhs
    rw [← Bool.not_true, hswap true]
  simp only [wordProb_def, hpart]
  field_simp
  ring

private theorem futureDistVec_altBinaryProcess_cons (x : Bool) (xs : List Bool) :
    futureDistVec altBinaryMeasure altBinaryProcess (x :: xs) = 0 ∨
    futureDistVec altBinaryMeasure altBinaryProcess (x :: xs) =
      futureDistVec altBinaryMeasure altBinaryProcess [true] ∨
    futureDistVec altBinaryMeasure altBinaryProcess (x :: xs) =
      futureDistVec altBinaryMeasure altBinaryProcess [false] := by
  by_cases hx : x ∈ wordEvent altBinaryProcess 0 (x :: xs)
  · have hset : wordEvent altBinaryProcess 0 (x :: xs) = {x} := by
      ext ω
      constructor
      · intro hω
        have h0 := hω ⟨0, by simp⟩
        have hval : altBinaryProcess (0 + (0 : ℕ)) ω = ω := by simp [altBinaryProcess]
        change altBinaryProcess (0 + (0 : ℕ)) ω = x at h0
        rwa [hval] at h0
      · rintro rfl; exact hx
    have hprob : wordProb altBinaryMeasure altBinaryProcess (x :: xs) = 1 / 2 := by
      rw [wordProb_def, hset, altBinaryMeasure_real_singleton]
    let target : Bool := if (x :: xs).length % 2 = 1 then x else !x
    have heq : futureDistVec altBinaryMeasure altBinaryProcess (x :: xs) =
        futureDistVec altBinaryMeasure altBinaryProcess [target] := by
      ext b
      rw [coe_futureDistVec, coe_futureDistVec,
        isStationaryProcess_altBinaryProcess.futureDist_eq_div,
        isStationaryProcess_altBinaryProcess.futureDist_eq_div,
        hprob, wordProb_altBinaryProcess_singleton, wordProb_def, wordProb_def,
        wordEvent_append, wordEvent_append, hset, wordEvent_altBinaryProcess_singleton]
      congr 1
      rcases Nat.even_or_odd (x :: xs).length with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hmod : (x :: xs).length % 2 ≠ 1 := by omega
        have htarget : target = !x := ite_eq_right hmod
        rw [htarget]
        have hlen1 : (0 + ((x :: xs).length : ℤ)) = 2 * (m : ℤ) := by omega
        have hlen2 : (0 + (([!x] : List Bool).length : ℤ)) = 1 := by simp
        rw [hlen1, hlen2]
        by_cases hb : x ∈ wordEvent altBinaryProcess 0 b
        · have hb1 : x ∈ wordEvent altBinaryProcess (2 * (m : ℤ)) b :=
            (mem_wordEvent_altBinaryProcess_shift_even m x b).2 hb
          have hb2 : (!x) ∈ wordEvent altBinaryProcess 1 b :=
            (mem_wordEvent_altBinaryProcess_one_iff (!x) b).2 (by simpa [Bool.not_not] using hb)
          have s1 : {x} ∩ wordEvent altBinaryProcess (2 * (m : ℤ)) b = {x} := by
            ext ω; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hb1⟩⟩
          have s2 : {!x} ∩ wordEvent altBinaryProcess 1 b = {!x} := by
            ext ω; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hb2⟩⟩
          rw [s1, s2, altBinaryMeasure_real_singleton, altBinaryMeasure_real_singleton]
        · have hb1 : x ∉ wordEvent altBinaryProcess (2 * (m : ℤ)) b :=
            mt (mem_wordEvent_altBinaryProcess_shift_even m x b).1 hb
          have hb2 : (!x) ∉ wordEvent altBinaryProcess 1 b := by
            intro h
            exact hb (by simpa [Bool.not_not] using
              (mem_wordEvent_altBinaryProcess_one_iff (!x) b).1 h)
          have s1 : {x} ∩ wordEvent altBinaryProcess (2 * (m : ℤ)) b = ∅ := by
            ext ω; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
              iff_false]
            rintro ⟨rfl, h⟩; exact hb1 h
          have s2 : {!x} ∩ wordEvent altBinaryProcess 1 b = ∅ := by
            ext ω; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
              iff_false]
            rintro ⟨rfl, h⟩; exact hb2 h
          rw [s1, s2]
      · have hmod : (x :: xs).length % 2 = 1 := by omega
        have htarget : target = x := ite_eq_left hmod
        rw [htarget]
        congr 1
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        refine and_congr_right fun _ ↦ ?_
        have hlen1 : (0 + ((x :: xs).length : ℤ)) = 2 * (m : ℤ) + 1 := by omega
        have hlen2 : (0 + (([x] : List Bool).length : ℤ)) = 1 := by simp
        rw [hlen1, hlen2, mem_wordEvent_altBinaryProcess_shift_odd]
    right
    cases htar : target
    · right; simpa [htar] using heq
    · left; simpa [htar] using heq
  · left
    have hset : wordEvent altBinaryProcess 0 (x :: xs) = ∅ := by
      ext ω
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hω
      have h0 := hω ⟨0, by simp⟩
      have hval : altBinaryProcess (0 + (0 : ℕ)) ω = ω := by simp [altBinaryProcess]
      change altBinaryProcess (0 + (0 : ℕ)) ω = x at h0
      rw [hval] at h0
      exact hx (h0 ▸ hω)
    rw [isStationaryProcess_altBinaryProcess.futureDistVec_eq_zero_iff, wordProb_def, hset]
    simp

/-- Every future distribution vector of `altBinaryProcess` lies in the span of `g_{[true]}` and
`g_{[false]}`. -/
theorem futureDistVec_altBinaryProcess_mem_span (a : List Bool) :
    futureDistVec altBinaryMeasure altBinaryProcess a ∈
      Submodule.span ℝ (Set.range ![futureDistVec altBinaryMeasure altBinaryProcess [true],
        futureDistVec altBinaryMeasure altBinaryProcess [false]]) := by
  let S : Set (FutureDistSpace altBinaryMeasure altBinaryProcess) :=
    Set.range ![futureDistVec altBinaryMeasure altBinaryProcess [true],
      futureDistVec altBinaryMeasure altBinaryProcess [false]]
  have ht : futureDistVec altBinaryMeasure altBinaryProcess [true] ∈ Submodule.span ℝ S :=
    Submodule.subset_span ⟨0, rfl⟩
  have hf : futureDistVec altBinaryMeasure altBinaryProcess [false] ∈ Submodule.span ℝ S :=
    Submodule.subset_span ⟨1, rfl⟩
  cases a with
  | nil =>
    rw [futureDistVec_altBinaryProcess_nil]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ ht) (Submodule.smul_mem _ _ hf)
  | cons x xs =>
    rcases futureDistVec_altBinaryProcess_cons x xs with h0 | ht' | hf'
    · rw [h0]; exact Submodule.zero_mem _
    · rw [ht']; exact ht
    · rw [hf']; exact hf

/-- Canonical two-element Hamel basis `![g_{[true]}, g_{[false]}]` for the alternating binary
process. -/
noncomputable def altBinaryBasis :
    Module.Basis (Fin 2) ℝ (FutureDistSpace altBinaryMeasure altBinaryProcess) := by
  let v : Fin 2 → FutureDistSpace altBinaryMeasure altBinaryProcess :=
    ![futureDistVec altBinaryMeasure altBinaryProcess [true],
      futureDistVec altBinaryMeasure altBinaryProcess [false]]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have eval_at (w : List Bool) :
        (∑ j : Fin 2, c j • (v j : List Bool → ℝ) w) = 0 := by
      have h' := congrArg (fun g : FutureDistSpace altBinaryMeasure altBinaryProcess ↦
        (g : List Bool → ℝ) w) hc
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        Submodule.coe_zero, Pi.zero_apply] using h'
    fin_cases i
    · have h0 := eval_at [false]
      simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        coe_futureDistVec, smul_eq_mul, futureDist_altBinaryProcess_singleton] at h0
      simpa using h0
    · have h1 := eval_at [true]
      simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        coe_futureDistVec, smul_eq_mul, futureDist_altBinaryProcess_singleton] at h1
      simpa using h1
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    have hsp' : Submodule.span ℝ (Set.range (futureDistVec altBinaryMeasure altBinaryProcess)) ≤
        Submodule.span ℝ (Set.range v) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact futureDistVec_altBinaryProcess_mem_span a
    rw [span_range_futureDistVec] at hsp'
    exact hsp'
  exact Module.Basis.mk hli hsp

/-- The alternating binary process has exact process dimension `2`. -/
theorem finrank_altBinaryProcess :
    Module.finrank ℝ (FutureDistSpace altBinaryMeasure altBinaryProcess) = 2 := by
  rw [Module.finrank_eq_card_basis altBinaryBasis, Fintype.card_fin]

/-- The alternating binary process is finite-dimensional. -/
theorem isFiniteDimensionalProcess_altBinaryProcess :
    IsFiniteDimensionalProcess altBinaryMeasure altBinaryProcess :=
  altBinaryBasis.finiteDimensional_of_finite

/-- `FutureDistSup` for the alternating binary process is complete. -/
theorem completeSpace_futureDistSup_altBinaryProcess :
    CompleteSpace (FutureDistSup altBinaryMeasure altBinaryProcess) :=
  (completeSpace_futureDistSup_iff altBinaryMeasure altBinaryProcess).2
    isFiniteDimensionalProcess_altBinaryProcess

/-- Sharpness of the `‖t_a‖_∞ ≤ 1` bound: on the alternating binary process, every observable
operator has supremum operator norm equal to `1`. -/
theorem opNorm_obsOpSupCLM_altBinaryProcess (a : Bool) :
    ‖obsOpSupCLM altBinaryMeasure altBinaryProcess isStationaryProcess_altBinaryProcess a‖ = 1 := by
  refine le_antisymm
    (opNorm_obsOpSupCLM_le_one altBinaryMeasure altBinaryProcess
      isStationaryProcess_altBinaryProcess a) ?_
  let g : FutureDistSup altBinaryMeasure altBinaryProcess :=
    ⟨futureDistVec altBinaryMeasure altBinaryProcess [!a]⟩
  have hg_norm : ‖g‖ ≤ 1 := by
    refine norm_futureDistSup_le_of_forall_abs_le g fun w ↦ ?_
    rw [coe_futureDistVec, abs_of_nonneg (futureDist_nonneg _ _ _ _)]
    exact futureDist_le_one _ _ _ _
  have h_one : 1 ≤ ‖obsOpSupCLM altBinaryMeasure altBinaryProcess
      isStationaryProcess_altBinaryProcess a g‖ := by
    have hval := abs_apply_le_norm_futureDistSup
      (obsOpSupCLM altBinaryMeasure altBinaryProcess isStationaryProcess_altBinaryProcess a g) []
    have heq : ((obsOpSupCLM altBinaryMeasure altBinaryProcess
        isStationaryProcess_altBinaryProcess a g).val : List Bool → ℝ) [] =
        futureDist altBinaryMeasure altBinaryProcess [!a] [a] := by
      rw [obsOpSupCLM_apply, obsOpSup_apply]
      rfl
    have hfd : futureDist altBinaryMeasure altBinaryProcess [!a] [a] = 1 := by
      rw [futureDist_altBinaryProcess_singleton]
      simp
    rwa [heq, hfd, abs_one] at hval
  have hle := (obsOpSupCLM altBinaryMeasure altBinaryProcess
    isStationaryProcess_altBinaryProcess a).le_opNorm g
  have hpos : 1 ≤ ‖obsOpSupCLM altBinaryMeasure altBinaryProcess
      isStationaryProcess_altBinaryProcess a‖ * 1 :=
    h_one.trans (hle.trans
      (mul_le_mul_of_nonneg_left hg_norm (ContinuousLinearMap.opNorm_nonneg _)))
  simpa only [mul_one] using hpos

/-! #### Witness 2: Infinite-Dimensional Stationary Geometric Process (`rank = ℵ₀`) -/

/-- Geometric atom weights `2^{-(m + 1)}` on `ℕ`. -/
noncomputable def geomWeight (m : ℕ) : ℝ≥0∞ :=
  (2⁻¹ : ℝ≥0∞) ^ (m + 1)

/-- Geometric probability measure on `ℕ` giving atom `m` probability `2^{-(m + 1)}`. -/
noncomputable def geomMeasure : Measure ℕ :=
  Measure.sum (fun m : ℕ ↦ geomWeight m • Measure.dirac m)

/-- Stationary constant-trajectory process `X_t(m) = m` on `Ω = ℕ`, `O = ℕ`. -/
def geomProcess (_ : ℤ) (m : ℕ) : ℕ := m

/-- Singleton mass `geomMeasure {m} = 2^{-(m + 1)}`. -/
theorem geomMeasure_singleton (m : ℕ) : geomMeasure {m} = (2⁻¹ : ℝ≥0∞) ^ (m + 1) := by
  rw [geomMeasure, Measure.sum_apply _ (measurableSet_singleton m)]
  rw [tsum_eq_single m]
  · simp [geomWeight]
  · intro k hk
    simp [Measure.dirac_apply' _ (measurableSet_singleton m), hk.symm]

/-- `geomMeasure` is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_geomMeasure : IsProbabilityMeasure geomMeasure := by
  constructor
  rw [geomMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ m : ℕ, (geomWeight m • Measure.dirac m) Set.univ = (2⁻¹ : ℝ≥0∞) ^ (m + 1) := by
    intro m
    simp [geomWeight]
  simp_rw [hterm, pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
    inv_inv]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- `geomProcess` is stationary with respect to `geomMeasure`. -/
theorem isStationaryProcess_geomProcess : IsStationaryProcess geomMeasure geomProcess := by
  refine ⟨fun _ ↦ measurable_id, fun _ _ _ _ ↦ rfl⟩

private theorem wordEvent_geomProcess_singleton (m : ℕ) :
    wordEvent geomProcess 0 [m] = {m} := by
  ext k
  simp [geomProcess]

/-- Single-symbol word probability `P([m]) = 2^{-(m + 1)}` for `geomProcess`. -/
theorem wordProb_geomProcess_singleton (m : ℕ) :
    wordProb geomMeasure geomProcess [m] = (2⁻¹ : ℝ) ^ (m + 1) := by
  rw [wordProb_def, wordEvent_geomProcess_singleton, Measure.real, geomMeasure_singleton]
  simp

/-- Two-symbol word probability `P([m, n])` for `geomProcess`. -/
theorem wordProb_geomProcess_pair (m n : ℕ) :
    wordProb geomMeasure geomProcess [m, n] = if m = n then (2⁻¹ : ℝ) ^ (m + 1) else 0 := by
  have hev : wordEvent geomProcess 0 [m, n] = if m = n then {m} else ∅ := by
    ext k
    simp only [mem_wordEvent_iff, geomProcess]
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte, Set.mem_singleton_iff]
      constructor
      · intro h
        exact (h ⟨0, by simp⟩ : k = m)
      · rintro rfl ⟨i, hi⟩
        match i with
        | 0 => rfl
        | 1 => rfl
        | _ + 2 => simp at hi
    · simp only [hmn, ↓reduceIte, Set.mem_empty_iff_false, iff_false]
      intro h
      have hkm : k = m := h ⟨0, by simp⟩
      have hkn : k = n := h ⟨1, by simp⟩
      exact hmn (hkm.symm.trans hkn)
  rw [wordProb_def, hev]
  split_ifs with hmn
  · rw [Measure.real, geomMeasure_singleton]
    simp
  · simp

/-- Single-step future distribution `g_{[m]}([n])` of `geomProcess` equals `δ_{m, n}`. -/
theorem futureDist_geomProcess_singleton (m n : ℕ) :
    futureDist geomMeasure geomProcess [m] [n] = if m = n then 1 else 0 := by
  rw [isStationaryProcess_geomProcess.futureDist_eq_div [m] [n]]
  have hpair : ([m] ++ [n] : List ℕ) = [m, n] := rfl
  rw [hpair, wordProb_geomProcess_pair, wordProb_geomProcess_singleton]
  have hpos : (2⁻¹ : ℝ) ^ (m + 1) ≠ 0 := by positivity
  split_ifs with hmn
  · exact div_self hpos
  · exact zero_div _

/-- Probability of a constant word `List.replicate k m` (`k ≠ 0`) under `geomProcess`. -/
theorem wordProb_geomProcess_replicate (m : ℕ) {k : ℕ} (hk : k ≠ 0) :
    wordProb geomMeasure geomProcess (List.replicate k m) = (2⁻¹ : ℝ) ^ (m + 1) := by
  have hev : wordEvent geomProcess 0 (List.replicate k m) = {m} := by
    ext ω
    simp only [mem_wordEvent_iff, List.length_replicate, List.get_eq_getElem,
      List.getElem_replicate, geomProcess, Set.mem_singleton_iff]
    constructor
    · intro h
      exact h ⟨0, Nat.pos_of_ne_zero hk⟩
    · rintro rfl _
      rfl
  rw [wordProb_def, hev, Measure.real, geomMeasure_singleton]
  simp

/-- The single-letter future distributions `{g_{[m]} | m ∈ ℕ}` of `geomProcess` are linearly
independent over `ℝ`. -/
theorem linearIndependent_geomProcess :
    LinearIndependent ℝ (fun m : ℕ ↦ futureDistVec geomMeasure geomProcess [m]) := by
  rw [linearIndependent_iff']
  intro s c hc n hn
  have heval := congrArg (fun g : FutureDistSpace geomMeasure geomProcess ↦
    (g : List ℕ → ℝ) [n]) hc
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, coe_futureDistVec, Submodule.coe_zero, Pi.zero_apply,
    futureDist_geomProcess_singleton] at heval
  have hsingle : (∑ m ∈ s, c m * (if m = n then (1 : ℝ) else 0)) = c n := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hmn
      simp [hmn]
    · intro hnot
      exact False.elim (hnot hn)
  exact hsingle.symm.trans heval

/-- The geometric stationary process has infinite process dimension `ℵ₀`. -/
theorem processDim_geomProcess :
    processDim geomMeasure geomProcess = Cardinal.aleph0 := by
  refine le_antisymm (futureDistSpace_rank_le_aleph0 geomMeasure geomProcess) ?_
  have hle : Cardinal.aleph0 ≤ Module.rank ℝ (FutureDistSpace geomMeasure geomProcess) := by
    simpa [Cardinal.mk_nat] using linearIndependent_geomProcess.cardinal_le_rank
  exact hle

/-- The geometric stationary process is not finite-dimensional. -/
theorem not_isFiniteDimensionalProcess_geomProcess :
    ¬ IsFiniteDimensionalProcess geomMeasure geomProcess := by
  rw [isFiniteDimensionalProcess_iff_processDim_lt_aleph0, processDim_geomProcess]
  exact lt_irrefl _

/-- For any norm on `FutureDistSpace geomMeasure geomProcess`, the resulting normed space is
incomplete. -/
theorem not_completeSpace_ofCore_geomProcess
    (n : Norm (FutureDistSpace geomMeasure geomProcess))
    (c : @NormedSpace.Core ℝ (FutureDistSpace geomMeasure geomProcess) _ _ _ n) :
    ¬ @CompleteSpace (FutureDistSpace geomMeasure geomProcess)
      (@NormedAddCommGroup.ofCore ℝ (FutureDistSpace geomMeasure geomProcess) _ _ _ n
        c).toUniformSpace := by
  rw [@completeSpace_ofCore_iff_isFiniteDimensionalProcess ℕ ℕ _ _ geomMeasure geomProcess n c]
  exact not_isFiniteDimensionalProcess_geomProcess

/-- In the supremum norm, `FutureDistSup geomMeasure geomProcess` is not complete. -/
theorem not_completeSpace_futureDistSup_geomProcess :
    ¬ CompleteSpace (FutureDistSup geomMeasure geomProcess) := by
  rw [completeSpace_futureDistSup_iff]
  exact not_isFiniteDimensionalProcess_geomProcess

end Witnesses

end Papers.arxiv_2404_12070
