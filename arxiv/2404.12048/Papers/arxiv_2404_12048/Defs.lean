module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chad E. Brown, Mikoláš Janota, Mirek Olšák,
   "Symbolic Computation for All the Fun", arXiv:2404.12048, https://arxiv.org/abs/2404.12048.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.RealArithmetic.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Core Definitions, Polynomial Templates, and Verification Soundness (`arXiv:2404.12048`)

This module formalizes the foundational framework of Brown, Janota, and Olšák,
*Symbolic Computation for All the Fun* (`arXiv:2404.12048`):

* The decomposition of functional-equation problems into `find`, `prove`, and `check`
  SMT queries (Section 2, `main.tex:139-155`, and Section 4, `main.tex:805-806`).
* The five polynomial templates — constant, monomial linear, linear (affine), monomial quadratic,
  and quadratic — in both their existential first variant and quantifier-free interpolation
  second variant (Section 3.1, `main.tex:327-361`, and Section 3.1.1, `main.tex:386-393`).
* Equivalence of Variant 1 and Variant 2 (including sharpness of invertibility of `2` for the
  quadratic template over commutative rings of characteristic `2`), template inclusions,
  and soundness of template-and-QE (bridged to `Cslib.Logic.RealArithmetic.Formula`),
  Waldmeister ring-level template verification, and lazy verification
  (Section 3, `main.tex:305-313, 334-395, 454-463, 599-626`).
-/

public section

namespace Papers.arxiv_2404_12048

/-! ## Section 2: SMT Query Decomposition (`find`, `prove`, `check`) -/

section SMTQueries

variable {α β : Type*}

/-- The `find` query (`main.tex:142-144`): satisfiability of a functional specification `Spec`. -/
def FindQuery (Spec : (α → β) → Prop) : Prop :=
  ∃ f, Spec f

/-- The `prove` query formula (`main.tex:146-148`): `f` satisfies `Spec` while negating
the proposed solution class `Proposed`. -/
def ProveFormula (Spec Proposed : (α → β) → Prop) (f : α → β) : Prop :=
  Spec f ∧ ¬ Proposed f

/-- Unsatisfiability of the `prove` query (`main.tex:146-148`): no solution lies outside
`Proposed`. -/
def ProveUnsat (Spec Proposed : (α → β) → Prop) : Prop :=
  ¬ ∃ f, ProveFormula Spec Proposed f

/-- The `check` query formula (`main.tex:149-154`): `f` belongs to `Proposed` while
violating `Spec`. -/
def CheckFormula (Spec Proposed : (α → β) → Prop) (f : α → β) : Prop :=
  ¬ Spec f ∧ Proposed f

/-- Unsatisfiability of the `check` query (`main.tex:149-154`): every proposed function
satisfies `Spec`. -/
def CheckUnsat (Spec Proposed : (α → β) → Prop) : Prop :=
  ¬ ∃ f, CheckFormula Spec Proposed f

/-- Characterization of `FindQuery`. -/
theorem findQuery_iff (Spec : (α → β) → Prop) :
    FindQuery Spec ↔ ∃ f, Spec f :=
  Iff.rfl

/-- Characterization of `ProveFormula`. -/
theorem proveFormula_iff (Spec Proposed : (α → β) → Prop) (f : α → β) :
    ProveFormula Spec Proposed f ↔ Spec f ∧ ¬ Proposed f :=
  Iff.rfl

/-- Characterization of `CheckFormula`. -/
theorem checkFormula_iff (Spec Proposed : (α → β) → Prop) (f : α → β) :
    CheckFormula Spec Proposed f ↔ ¬ Spec f ∧ Proposed f :=
  Iff.rfl

/-- Unsatisfiability of the `prove` query is equivalent to every solution of `Spec`
belonging to `Proposed` (`main.tex:146-148`). -/
theorem proveUnsat_iff (Spec Proposed : (α → β) → Prop) :
    ProveUnsat Spec Proposed ↔ ∀ f, Spec f → Proposed f := by
  classical
  constructor
  · intro h f hf
    by_contra hnot
    exact h ⟨f, hf, hnot⟩
  · rintro h ⟨f, hf, hnot⟩
    exact hnot (h f hf)

/-- Unsatisfiability of the `check` query is equivalent to every function in `Proposed`
satisfying `Spec` (`main.tex:149-154`). -/
theorem checkUnsat_iff (Spec Proposed : (α → β) → Prop) :
    CheckUnsat Spec Proposed ↔ ∀ f, Proposed f → Spec f := by
  classical
  constructor
  · intro h f hp
    by_contra hnot
    exact h ⟨f, hnot, hp⟩
  · rintro h ⟨f, hnot, hp⟩
    exact hnot (h f hp)

/-- Complete correctness of a proposed solution class `Proposed` for `Spec` (`main.tex:114-118`,
`main.tex:146-155`): the biconditional `∀ f, Spec f ↔ Proposed f` holds if and only if both
the `prove` and `check` queries are unsatisfiable. -/
theorem solution_biconditional_iff_prove_and_check (Spec Proposed : (α → β) → Prop) :
    (∀ f, Spec f ↔ Proposed f) ↔ ProveUnsat Spec Proposed ∧ CheckUnsat Spec Proposed := by
  rw [proveUnsat_iff, checkUnsat_iff]
  exact ⟨fun h ↦ ⟨fun f ↦ (h f).1, fun f ↦ (h f).2⟩, fun ⟨hp, hc⟩ f ↦ ⟨hp f, hc f⟩⟩

/-- Checking proposed solutions is vacuous when there are no individual proposed solutions
(Section 4 remark on `U79`, `main.tex:805-806`). -/
theorem checkUnsat_of_empty_proposed (Spec : (α → β) → Prop) :
    CheckUnsat Spec (fun _ ↦ False) := by
  rw [checkUnsat_iff]
  intro _ h
  exact h.elim

end SMTQueries

/-! ## Section 3.1: Polynomial Templates (Variant 1 and Variant 2) -/

section Templates

/-- Constant template, first variant (`main.tex:327, 352`): `∃ c, ∀ x, f x = c`. -/
def IsConstTemplate {R : Type*} (f : R → R) : Prop :=
  ∃ c : R, ∀ x : R, f x = c

/-- Constant template, second variant (`main.tex:356, 388`): `∀ x, f x = f 0`. -/
def IsConstTemplateV2 {R : Type*} [Zero R] (f : R → R) : Prop :=
  ∀ x : R, f x = f 0

/-- Monomial linear template, first variant (`main.tex:328, 352`): `∃ a, ∀ x, f x = a * x`. -/
def IsMonomialLinearTemplate {R : Type*} [Mul R] (f : R → R) : Prop :=
  ∃ a : R, ∀ x : R, f x = a * x

/-- Monomial linear template, second variant (`main.tex:357, 389`): `∀ x, f x = f 1 * x`. -/
def IsMonomialLinearTemplateV2 {R : Type*} [One R] [Mul R] (f : R → R) : Prop :=
  ∀ x : R, f x = f 1 * x

/-- Linear (affine) template, first variant (`main.tex:337`): `∃ a b, ∀ x, f x = a * x + b`. -/
def IsLinearTemplate {R : Type*} [Add R] [Mul R] (f : R → R) : Prop :=
  ∃ a b : R, ∀ x : R, f x = a * x + b

/-- Linear (affine) template, second variant (`main.tex:343, 358, 390`):
`∀ x, f x = (f 1 - f 0) * x + f 0`. -/
def IsLinearTemplateV2 {R : Type*} [Zero R] [One R] [Add R] [Sub R] [Mul R] (f : R → R) : Prop :=
  ∀ x : R, f x = (f 1 - f 0) * x + f 0

/-- Monomial quadratic template, first variant (`main.tex:328, 352`):
`∃ a, ∀ x, f x = a * x ^ 2`. -/
def IsMonomialQuadraticTemplate {R : Type*} [Semiring R] (f : R → R) : Prop :=
  ∃ a : R, ∀ x : R, f x = a * x ^ 2

/-- Monomial quadratic template, second variant (`main.tex:359, 391`):
`∀ x, f x = f 1 * x ^ 2`. -/
def IsMonomialQuadraticTemplateV2 {R : Type*} [Semiring R] (f : R → R) : Prop :=
  ∀ x : R, f x = f 1 * x ^ 2

/-- Quadratic template, first variant (`main.tex:328, 352`):
`∃ a b c, ∀ x, f x = a * x ^ 2 + b * x + c`. -/
def IsQuadraticTemplate {R : Type*} [Semiring R] (f : R → R) : Prop :=
  ∃ a b c : R, ∀ x : R, f x = a * x ^ 2 + b * x + c

/-- Quadratic template, second variant (`main.tex:360, 392`):
`∀ x, 2 * f x = (f 1 + f (-1) - 2 * f 0) * x ^ 2 + (f 1 - f (-1)) * x + 2 * f 0`. -/
def IsQuadraticTemplateV2 {R : Type*} [Ring R] (f : R → R) : Prop :=
  ∀ x : R, 2 * f x =
    ((f 1 + f (-1)) - 2 * f 0) * x ^ 2 + (f 1 - f (-1)) * x + 2 * f 0

/-- Characterization of `IsConstTemplate`. -/
theorem isConstTemplate_iff {R : Type*} (f : R → R) :
    IsConstTemplate f ↔ ∃ c : R, ∀ x : R, f x = c :=
  Iff.rfl

/-- Characterization of `IsConstTemplateV2`. -/
theorem isConstTemplateV2_iff {R : Type*} [Zero R] (f : R → R) :
    IsConstTemplateV2 f ↔ ∀ x : R, f x = f 0 :=
  Iff.rfl

/-- Characterization of `IsMonomialLinearTemplate`. -/
theorem isMonomialLinearTemplate_iff {R : Type*} [Mul R] (f : R → R) :
    IsMonomialLinearTemplate f ↔ ∃ a : R, ∀ x : R, f x = a * x :=
  Iff.rfl

/-- Characterization of `IsMonomialLinearTemplateV2`. -/
theorem isMonomialLinearTemplateV2_iff {R : Type*} [One R] [Mul R] (f : R → R) :
    IsMonomialLinearTemplateV2 f ↔ ∀ x : R, f x = f 1 * x :=
  Iff.rfl

/-- Characterization of `IsLinearTemplate`. -/
theorem isLinearTemplate_iff {R : Type*} [Add R] [Mul R] (f : R → R) :
    IsLinearTemplate f ↔ ∃ a b : R, ∀ x : R, f x = a * x + b :=
  Iff.rfl

/-- Characterization of `IsLinearTemplateV2`. -/
theorem isLinearTemplateV2_iff {R : Type*} [Zero R] [One R] [Add R] [Sub R] [Mul R]
    (f : R → R) :
    IsLinearTemplateV2 f ↔ ∀ x : R, f x = (f 1 - f 0) * x + f 0 :=
  Iff.rfl

/-- Characterization of `IsMonomialQuadraticTemplate`. -/
theorem isMonomialQuadraticTemplate_iff {R : Type*} [Semiring R] (f : R → R) :
    IsMonomialQuadraticTemplate f ↔ ∃ a : R, ∀ x : R, f x = a * x ^ 2 :=
  Iff.rfl

/-- Characterization of `IsMonomialQuadraticTemplateV2`. -/
theorem isMonomialQuadraticTemplateV2_iff {R : Type*} [Semiring R] (f : R → R) :
    IsMonomialQuadraticTemplateV2 f ↔ ∀ x : R, f x = f 1 * x ^ 2 :=
  Iff.rfl

/-- Characterization of `IsQuadraticTemplate`. -/
theorem isQuadraticTemplate_iff {R : Type*} [Semiring R] (f : R → R) :
    IsQuadraticTemplate f ↔ ∃ a b c : R, ∀ x : R, f x = a * x ^ 2 + b * x + c :=
  Iff.rfl

/-- Characterization of `IsQuadraticTemplateV2`. -/
theorem isQuadraticTemplateV2_iff {R : Type*} [Ring R] (f : R → R) :
    IsQuadraticTemplateV2 f ↔
      ∀ x : R, 2 * f x =
        ((f 1 + f (-1)) - 2 * f 0) * x ^ 2 + (f 1 - f (-1)) * x + 2 * f 0 :=
  Iff.rfl

/-- Equivalence of Variant 1 and Variant 2 for constant functions (`main.tex:356`). -/
theorem isConstTemplate_iff_v2 {R : Type*} [Zero R] (f : R → R) :
    IsConstTemplate f ↔ IsConstTemplateV2 f := by
  constructor
  · rintro ⟨c, hc⟩ x
    rw [hc x, hc 0]
  · intro h
    exact ⟨f 0, h⟩

/-- Equivalence of Variant 1 and Variant 2 for monomial linear functions (`main.tex:357`). -/
theorem isMonomialLinearTemplate_iff_v2 {R : Type*} [Semiring R] (f : R → R) :
    IsMonomialLinearTemplate f ↔ IsMonomialLinearTemplateV2 f := by
  constructor
  · rintro ⟨a, ha⟩ x
    rw [ha x, ha 1, mul_one]
  · intro h
    exact ⟨f 1, h⟩

/-- Equivalence of Variant 1 and Variant 2 for linear (affine) functions (`main.tex:343, 358`):
`f` is linear if and only if `∀ x, f x = (f 1 - f 0) * x + f 0`. -/
theorem isLinearTemplate_iff_v2 {R : Type*} [Ring R] (f : R → R) :
    IsLinearTemplate f ↔ IsLinearTemplateV2 f := by
  constructor
  · rintro ⟨a, b, hab⟩ x
    rw [hab x, hab 1, hab 0, mul_one, mul_zero, zero_add, add_sub_cancel_right]
  · intro h
    exact ⟨f 1 - f 0, f 0, h⟩

/-- Equivalence of Variant 1 and Variant 2 for monomial quadratic functions (`main.tex:359`). -/
theorem isMonomialQuadraticTemplate_iff_v2 {R : Type*} [Semiring R] (f : R → R) :
    IsMonomialQuadraticTemplate f ↔ IsMonomialQuadraticTemplateV2 f := by
  constructor
  · rintro ⟨a, ha⟩ x
    rw [ha x, ha 1, one_pow, mul_one]
  · intro h
    exact ⟨f 1, h⟩

/-- Every quadratic function over any commutative ring satisfies Variant 2 (`main.tex:360, 392`). -/
theorem isQuadraticTemplate_imp_v2 {R : Type*} [CommRing R] {f : R → R}
    (hf : IsQuadraticTemplate f) : IsQuadraticTemplateV2 f := by
  rcases hf with ⟨a, b, c, habc⟩
  intro x
  rw [habc x, habc 1, habc (-1), habc 0]
  ring

/-- Equivalence of Variant 1 and Variant 2 for quadratic functions over any commutative ring
in which `2` is a unit (`main.tex:360`). -/
theorem isQuadraticTemplate_iff_v2 {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) (f : R → R) :
    IsQuadraticTemplate f ↔ IsQuadraticTemplateV2 f := by
  refine ⟨isQuadraticTemplate_imp_v2, fun h ↦ ?_⟩
  rcases h2.exists_left_inv with ⟨u, hu⟩
  refine ⟨u * ((f 1 + f (-1)) - 2 * f 0), u * (f 1 - f (-1)), f 0, fun x ↦ ?_⟩
  have hx := congrArg (u * ·) (h x)
  have lhs : u * (2 * f x) = f x := by
    rw [← mul_assoc, hu, one_mul]
  rw [lhs] at hx
  rw [hx]
  have h2c : u * (2 * f 0) = f 0 := by
    rw [← mul_assoc, hu, one_mul]
  calc
    u * (((f 1 + f (-1)) - 2 * f 0) * x ^ 2 + (f 1 - f (-1)) * x + 2 * f 0)
        = (u * ((f 1 + f (-1)) - 2 * f 0)) * x ^ 2 +
            (u * (f 1 - f (-1))) * x + u * (2 * f 0) := by ring
    _ = (u * ((f 1 + f (-1)) - 2 * f 0)) * x ^ 2 +
          (u * (f 1 - f (-1))) * x + f 0 := by rw [h2c]

/-- Equivalence of Variant 1 and Variant 2 for quadratic real functions (`main.tex:360`). -/
theorem isQuadraticTemplate_iff_v2_real (f : ℝ → ℝ) :
    IsQuadraticTemplate f ↔ IsQuadraticTemplateV2 f :=
  isQuadraticTemplate_iff_v2 (isUnit_iff_ne_zero.mpr (by norm_num)) f

/-- Sharpness of the `IsUnit (2 : R)` condition for `isQuadraticTemplate_iff_v2`:
over the characteristic-2 commutative ring `ZMod 2 × ZMod 2`, Variant 2 holds vacuously for
a non-quadratic indicator function. -/
theorem exists_quadraticTemplateV2_not_quadraticTemplate_charTwo :
    ∃ f : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2,
      IsQuadraticTemplateV2 f ∧ ¬ IsQuadraticTemplate f := by
  classical
  let f : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 :=
    fun x ↦ if x = (1, 1) then (1, 1) else (0, 0)
  refine ⟨f, ?_, ?_⟩
  · intro x
    have h2 : (2 : ZMod 2 × ZMod 2) = 0 := by decide
    have hsub : ∀ u : ZMod 2 × ZMod 2, u - u = 0 := sub_self
    have hneg : (-1 : ZMod 2 × ZMod 2) = (1 : ZMod 2 × ZMod 2) := by decide
    simp only [h2, zero_mul, hneg, hsub, add_zero]
    have hadd : ∀ u : ZMod 2 × ZMod 2, u + u = 0 := by decide
    rw [hadd (f 1), zero_sub, neg_zero, zero_mul]
  · rintro ⟨a, b, c, habc⟩
    have h0 : (0, 0) = c := by
      have h := habc (0, 0)
      have hf0 : f (0, 0) = (0, 0) := by simp [f]
      have hmul : a * (0, 0) ^ 2 + b * (0, 0) + c = c := by ext <;> simp
      rw [hf0, hmul] at h
      exact h
    have h10 : (0, 0) = a * (1, 0) ^ 2 + b * (1, 0) + c := by
      have := habc (1, 0)
      simpa [f] using this
    have h01 : (0, 0) = a * (0, 1) ^ 2 + b * (0, 1) + c := by
      have := habc (0, 1)
      simpa [f] using this
    have h11 : (1, 1) = a * (1, 1) ^ 2 + b * (1, 1) + c := by
      have := habc (1, 1)
      simpa [f] using this
    have hsum : a * (1, 1) ^ 2 + b * (1, 1) + c =
        (a * (1, 0) ^ 2 + b * (1, 0) + c) + (a * (0, 1) ^ 2 + b * (0, 1) + c) - c := by
      ext <;> simp
    rw [hsum, ← h10, ← h01, ← h0] at h11
    exact absurd h11 (by decide)

/-! ### Template Inclusion Hierarchy (`main.tex:328-330`) -/

/-- Every constant function fits the linear template (`main.tex:328-330`). -/
theorem IsConstTemplate.toLinear {R : Type*} [Semiring R] {f : R → R}
    (hf : IsConstTemplate f) : IsLinearTemplate f := by
  rcases hf with ⟨c, hc⟩
  exact ⟨0, c, fun x ↦ by rw [hc x, zero_mul, zero_add]⟩

/-- Every monomial linear function fits the linear template (`main.tex:328-330`). -/
theorem IsMonomialLinearTemplate.toLinear {R : Type*} [Semiring R] {f : R → R}
    (hf : IsMonomialLinearTemplate f) : IsLinearTemplate f := by
  rcases hf with ⟨a, ha⟩
  exact ⟨a, 0, fun x ↦ by rw [ha x, add_zero]⟩

/-- Every linear function fits the quadratic template (`main.tex:328-330`). -/
theorem IsLinearTemplate.toQuadratic {R : Type*} [Semiring R] {f : R → R}
    (hf : IsLinearTemplate f) : IsQuadraticTemplate f := by
  rcases hf with ⟨a, b, hab⟩
  exact ⟨0, a, b, fun x ↦ by rw [hab x, zero_mul, zero_add]⟩

/-- Every monomial quadratic function fits the quadratic template (`main.tex:328-330`). -/
theorem IsMonomialQuadraticTemplate.toQuadratic {R : Type*} [Semiring R] {f : R → R}
    (hf : IsMonomialQuadraticTemplate f) : IsQuadraticTemplate f := by
  rcases hf with ⟨a, ha⟩
  exact ⟨a, 0, 0, fun x ↦ by rw [ha x, zero_mul, add_zero, add_zero]⟩

/-- Every constant function fits the quadratic template (`main.tex:328-330`). -/
theorem IsConstTemplate.toQuadratic {R : Type*} [Semiring R] {f : R → R}
    (hf : IsConstTemplate f) : IsQuadraticTemplate f :=
  hf.toLinear.toQuadratic

/-- Every monomial linear function fits the quadratic template (`main.tex:328-330`). -/
theorem IsMonomialLinearTemplate.toQuadratic {R : Type*} [Semiring R] {f : R → R}
    (hf : IsMonomialLinearTemplate f) : IsQuadraticTemplate f :=
  hf.toLinear.toQuadratic

/-! ### Parameterized Template Evaluators (`main.tex:327-328, 454-463`) -/

/-- Parameterized evaluator for the constant template `x ↦ c`. -/
def constTemplateEval (p : Fin 1 → ℝ) (x : ℝ) : ℝ :=
  let _ := x
  p 0

/-- Parameterized evaluator for the monomial linear template `x ↦ a * x`. -/
def monomialLinearTemplateEval (p : Fin 1 → ℝ) (x : ℝ) : ℝ :=
  p 0 * x

/-- Parameterized evaluator for the linear (affine) template `x ↦ a * x + b`. -/
def linearTemplateEval (p : Fin 2 → ℝ) (x : ℝ) : ℝ :=
  p 0 * x + p 1

/-- Parameterized evaluator for the monomial quadratic template `x ↦ a * x ^ 2`. -/
def monomialQuadraticTemplateEval (p : Fin 1 → ℝ) (x : ℝ) : ℝ :=
  p 0 * x ^ 2

/-- Parameterized evaluator for the quadratic template `x ↦ a * x ^ 2 + b * x + c`. -/
def quadraticTemplateEval (p : Fin 3 → ℝ) (x : ℝ) : ℝ :=
  p 0 * x ^ 2 + p 1 * x + p 2

/-- Evaluation formula for `constTemplateEval`. -/
theorem constTemplateEval_apply (p : Fin 1 → ℝ) (x : ℝ) :
    constTemplateEval p x = p 0 := by
  rfl

/-- Evaluation formula for `monomialLinearTemplateEval`. -/
theorem monomialLinearTemplateEval_apply (p : Fin 1 → ℝ) (x : ℝ) :
    monomialLinearTemplateEval p x = p 0 * x := by
  rfl

/-- Evaluation formula for `linearTemplateEval`. -/
theorem linearTemplateEval_apply (p : Fin 2 → ℝ) (x : ℝ) :
    linearTemplateEval p x = p 0 * x + p 1 := by
  rfl

/-- Evaluation formula for `monomialQuadraticTemplateEval`. -/
theorem monomialQuadraticTemplateEval_apply (p : Fin 1 → ℝ) (x : ℝ) :
    monomialQuadraticTemplateEval p x = p 0 * x ^ 2 := by
  rfl

/-- Evaluation formula for `quadraticTemplateEval`. -/
theorem quadraticTemplateEval_apply (p : Fin 3 → ℝ) (x : ℝ) :
    quadraticTemplateEval p x = p 0 * x ^ 2 + p 1 * x + p 2 := by
  rfl

/-- `IsLinearTemplate` holds for `f : ℝ → ℝ` iff `f` equals `linearTemplateEval p` for some
parameter vector `p : Fin 2 → ℝ`. -/
theorem isLinearTemplate_iff_exists_eval (f : ℝ → ℝ) :
    IsLinearTemplate f ↔ ∃ p : Fin 2 → ℝ, f = linearTemplateEval p := by
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨fun i ↦ if i = 0 then a else b, funext fun x ↦ ?_⟩
    rw [linearTemplateEval_apply]
    simp [hab x]
  · rintro ⟨p, rfl⟩
    exact ⟨p 0, p 1, fun x ↦ linearTemplateEval_apply p x⟩

/-- `IsMonomialLinearTemplate` holds for `f : ℝ → ℝ` iff `f` equals
`monomialLinearTemplateEval p` for some `p : Fin 1 → ℝ`. -/
theorem isMonomialLinearTemplate_iff_exists_eval (f : ℝ → ℝ) :
    IsMonomialLinearTemplate f ↔ ∃ p : Fin 1 → ℝ, f = monomialLinearTemplateEval p := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun _ ↦ a, funext fun x ↦ ?_⟩
    rw [monomialLinearTemplateEval_apply]
    exact ha x
  · rintro ⟨p, rfl⟩
    exact ⟨p 0, fun x ↦ monomialLinearTemplateEval_apply p x⟩

/-- `IsMonomialQuadraticTemplate` holds for `f : ℝ → ℝ` iff `f` equals
`monomialQuadraticTemplateEval p` for some `p : Fin 1 → ℝ`. -/
theorem isMonomialQuadraticTemplate_iff_exists_eval (f : ℝ → ℝ) :
    IsMonomialQuadraticTemplate f ↔ ∃ p : Fin 1 → ℝ, f = monomialQuadraticTemplateEval p := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun _ ↦ a, funext fun x ↦ ?_⟩
    rw [monomialQuadraticTemplateEval_apply]
    exact ha x
  · rintro ⟨p, rfl⟩
    exact ⟨p 0, fun x ↦ monomialQuadraticTemplateEval_apply p x⟩

end Templates

/-! ## Section 3: Soundness of Template-and-QE, Waldmeister Transfer, and Lazy Verification -/

section VerificationSoundness

/-- Soundness of SMT template verification (`main.tex:334-350`): if asserting `Spec` together
with the negation of a template `T` is unsatisfiable, then every solution fits `T`. -/
theorem template_verification_sound {α β : Type*} {Spec T : (α → β) → Prop}
    (hunsat : ProveUnsat Spec T) : ∀ f, Spec f → T f :=
  (proveUnsat_iff Spec T).mp hunsat

/-- Soundness of the Template-and-QE method (`main.tex:305-313, 454-463`):
if every solution of `Spec` belongs to a parameterized template `evalT` and `Q` captures
the parameter constraints via quantifier elimination, then `Spec` is completely characterized
by `{evalT p | Q p}`. -/
theorem template_and_qe_sound {Param α β : Type*} {Spec : (α → β) → Prop}
    {evalT : Param → (α → β)} {Q : Param → Prop}
    (htemp : ∀ f, Spec f → ∃ p, f = evalT p)
    (hqe : ∀ p, Q p ↔ Spec (evalT p)) (f : α → β) :
    Spec f ↔ ∃ p, Q p ∧ f = evalT p := by
  constructor
  · intro hf
    rcases htemp f hf with ⟨p, rfl⟩
    exact ⟨p, (hqe p).mpr hf, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact (hqe p).mp hp

/-- Soundness of Template-and-QE formulated directly over
`Cslib.Logic.RealArithmetic.Formula` (`main.tex:454-476`):
when inlining `evalT` into `Spec` produces a universal real-arithmetic formula `inlined`
whose parameter solution set `inlined.existsForallSolutionSet` equals `qeOut.solutionSet`,
every solution of `Spec` is precisely `evalT p` for `p ∈ qeOut.solutionSet`. -/
theorem template_and_qe_realArithmetic {r s : ℕ} {Spec : (ℝ → ℝ) → Prop}
    {evalT : (Fin r → ℝ) → (ℝ → ℝ)}
    {inlined : Cslib.Logic.RealArithmetic.Formula (r + s)}
    {qeOut : Cslib.Logic.RealArithmetic.Formula r}
    (htemp : ∀ f, Spec f → ∃ p, f = evalT p)
    (hinline : ∀ p : Fin r → ℝ, Spec (evalT p) ↔ p ∈ inlined.existsForallSolutionSet)
    (hqe : qeOut.solutionSet = inlined.existsForallSolutionSet)
    (f : ℝ → ℝ) :
    Spec f ↔ ∃ p ∈ qeOut.solutionSet, f = evalT p := by
  refine template_and_qe_sound htemp (fun p ↦ ?_) f
  rw [hqe, ← hinline p]

/-- Soundness of Waldmeister's commutative-ring template verification (`main.tex:363-395`):
if a ring-polymorphic specification `RingSpec` implies a Variant 2 template over every
commutative ring `R`, then in particular every real solution satisfies the corresponding
Variant 1 template over `ℝ`. -/
theorem ring_template_verification_sound
    {RingSpec : ∀ (R : Type) [CommRing R], (R → R) → Prop}
    {T1 T2 : ∀ (R : Type) [CommRing R], (R → R) → Prop}
    (hwald : ∀ (R : Type) [CommRing R] (f : R → R), RingSpec R f → T2 R f)
    (heq : ∀ f : ℝ → ℝ, T2 ℝ f → T1 ℝ f)
    (f : ℝ → ℝ) (hf : RingSpec ℝ f) :
    T1 ℝ f :=
  heq f (hwald ℝ f hf)

/-- Soundness of Lazy Verification (`main.tex:599-626`):
without first proving that all solutions lie in the template `evalT`, if quantifier
elimination identifies the solutions inside `evalT` as `Q`, and a subsequent `prove` check
confirms no solution of `Spec` lies outside `{evalT p | Q p}`, then `{evalT p | Q p}` is
the exact set of all solutions of `Spec`. -/
theorem lazy_verification_sound {Param α β : Type*} {Spec : (α → β) → Prop}
    {evalT : Param → (α → β)} {Q : Param → Prop}
    (hqe : ∀ p, Q p ↔ Spec (evalT p))
    (hprove : ProveUnsat Spec (fun f ↦ ∃ p, Q p ∧ f = evalT p))
    (f : α → β) :
    Spec f ↔ ∃ p, Q p ∧ f = evalT p := by
  constructor
  · exact (proveUnsat_iff _ _).mp hprove f
  · rintro ⟨p, hp, rfl⟩
    exact (hqe p).mp hp

/-- Lazy Verification combined with `Cslib.Logic.RealArithmetic.Formula` QE (`main.tex:601-625`). -/
theorem lazy_verification_realArithmetic {r s : ℕ} {Spec : (ℝ → ℝ) → Prop}
    {evalT : (Fin r → ℝ) → (ℝ → ℝ)}
    {inlined : Cslib.Logic.RealArithmetic.Formula (r + s)}
    {qeOut : Cslib.Logic.RealArithmetic.Formula r}
    (hinline : ∀ p : Fin r → ℝ, Spec (evalT p) ↔ p ∈ inlined.existsForallSolutionSet)
    (hqe : qeOut.solutionSet = inlined.existsForallSolutionSet)
    (hprove : ProveUnsat Spec (fun f ↦ ∃ p ∈ qeOut.solutionSet, f = evalT p))
    (f : ℝ → ℝ) :
    Spec f ↔ ∃ p ∈ qeOut.solutionSet, f = evalT p := by
  refine lazy_verification_sound (fun p ↦ ?_) hprove f
  rw [hqe, ← hinline p]

end VerificationSoundness

end Papers.arxiv_2404_12048
