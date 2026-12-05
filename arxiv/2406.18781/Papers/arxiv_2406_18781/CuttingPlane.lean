module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pol Puigdemont, Stratis Skoulakis,
   Grigorios Chrysos, Volkan Cevher, "Learning to Remove Cuts in Integer Linear Programming",
   arXiv:2406.18781, https://arxiv.org/abs/2406.18781. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Basic
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.ChvatalGomory

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cutting Planes for Integer Linear Programming

Formalization of the integer linear programming (ILP) relaxation framework, cutting planes,
Gomory cutpool separation, integrality gap closure, and the standard cutting plane method from
Sections 1–2 and Appendix A.2 of Pol Puigdemont, Stratis Skoulakis, Grigorios Chrysos, and
Volkan Cevher, *"Learning to Remove Cuts in Integer Linear Programming"* (`arXiv:2406.18781`).

## Main declarations

* `Papers.arxiv_2406_18781.IntHalfspace`: integer linear inequality `αᵀ x ≤ β` with `α : n → ℤ`
  and `β : ℤ`.
* `Papers.arxiv_2406_18781.polyhedronOfCuts`, `Papers.arxiv_2406_18781.intFeasibleSet`:
  fractional polyhedron `{x : n → ℝ | ∀ h ∈ H, α_ℝ ⬝ᵥ x ≤ β}` and integer feasible set
  `polyhedronOfCuts H ∩ intPoints n`.
* `Papers.arxiv_2406_18781.IsFractionalOptimal`, `Papers.arxiv_2406_18781.IsIntegralOptimal`,
  `Papers.arxiv_2406_18781.fractionalOptSet`, `Papers.arxiv_2406_18781.integralOptSet`:
  LP relaxation and ILP optimality predicates and `argmin` sets.
* `Papers.arxiv_2406_18781.IsCuttingPlane`, `Papers.arxiv_2406_18781.IsValidCut`,
  `Papers.arxiv_2406_18781.single_cut_sandwich`: cutting plane definition and bound-tightening
  sandwich inequality.
* `Papers.arxiv_2406_18781.gomory_cutpool_exists`,
  `Papers.arxiv_2406_18781.isValidCut_floor_of_polyhedron_le`:
  existence of Gomory cutting-plane pools and Chvátal–Gomory tableau cut validity.
* `Papers.arxiv_2406_18781.integralityGap`, `Papers.arxiv_2406_18781.integralityGapClosure`,
  `Papers.arxiv_2406_18781.integralityGapClosure_mem_Icc`: integrality gap and `[0, 1]` closure.
* `Papers.arxiv_2406_18781.AlgCPTrace`, `Papers.arxiv_2406_18781.algCP_integralOptSet_eq`,
  `Papers.arxiv_2406_18781.algCP_fractionalOpt_monotone`: standard cutting plane loop invariants.

## Source correspondence

* `tex/sections/1_introduction.tex` (`eq:MILP`, `eq:lp`): `intFeasibleSet`, `polyhedronOfCuts`,
  `fractionalOpt_le_integralOpt`.
* `tex/sections/2_background.tex` (`d:cuts`, `alg:CP`, `t:cuts`, `eq:igc`): `IsCuttingPlane`,
  `single_cut_sandwich`, `gomory_cutpool_exists`, `integralityGapClosure`, `AlgCPTrace`.
* `tex/sections/6_appendix.tex` (`subsec:gomory-cuts`): `slack_variable_elimination`,
  `isValidCut_floor_of_polyhedron_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_18781

open Matrix

section CastHelpers

/-- An integer half-space `(α, β)` with `α : n → ℤ` and `β : ℤ`, representing the linear
inequality `αᵀ x ≤ β`. -/
abbrev IntHalfspace (n : Type*) := (n → ℤ) × ℤ

/-- Real-valued linear functional associated with an integer coefficient vector `α : n → ℤ`. -/
def intVecToReal {n : Type*} (α : n → ℤ) : n → ℝ :=
  Pi.intCastAddMonoidHom n α

lemma intVecToReal_def {n : Type*} (α : n → ℤ) :
    intVecToReal α = Pi.intCastAddMonoidHom n α :=
  rfl

@[simp]
lemma intVecToReal_apply {n : Type*} (α : n → ℤ) (i : n) :
    intVecToReal α i = (α i : ℝ) :=
  rfl

end CastHelpers

section Halfspaces

variable {n : Type*} [Fintype n]

/-- Evaluation of an integer vector `α : n → ℤ` on an integer-cast point equals the cast of the
integer dot product. -/
lemma intVecToReal_dotProduct_intCast (α z : n → ℤ) :
    intVecToReal α ⬝ᵥ Pi.intCastAddMonoidHom n z = ((α ⬝ᵥ z : ℤ) : ℝ) := by
  simp [intVecToReal, dotProduct, Int.cast_sum, Int.cast_mul]

/-- The closed half-space `{x : n → ℝ | α_ℝ ⬝ᵥ x ≤ β}` cut out by `h = (α, β)`. -/
def halfspaceSet (h : IntHalfspace n) : Set (n → ℝ) :=
  {x : n → ℝ | intVecToReal h.1 ⬝ᵥ x ≤ (h.2 : ℝ)}

lemma halfspaceSet_def (h : IntHalfspace n) :
    halfspaceSet h = {x : n → ℝ | intVecToReal h.1 ⬝ᵥ x ≤ (h.2 : ℝ)} :=
  rfl

@[simp]
lemma mem_halfspaceSet_iff {h : IntHalfspace n} {x : n → ℝ} :
    x ∈ halfspaceSet h ↔ intVecToReal h.1 ⬝ᵥ x ≤ (h.2 : ℝ) :=
  Iff.rfl

/-- The fractional feasible polyhedron `{x : n → ℝ | ∀ h ∈ H, x ∈ halfspaceSet h}` defined by a
set of integer half-spaces `H`. -/
def polyhedronOfCuts (H : Set (IntHalfspace n)) : Set (n → ℝ) :=
  {x : n → ℝ | ∀ h ∈ H, x ∈ halfspaceSet h}

lemma polyhedronOfCuts_def (H : Set (IntHalfspace n)) :
    polyhedronOfCuts H = {x : n → ℝ | ∀ h ∈ H, x ∈ halfspaceSet h} :=
  rfl

@[simp]
lemma mem_polyhedronOfCuts_iff {H : Set (IntHalfspace n)} {x : n → ℝ} :
    x ∈ polyhedronOfCuts H ↔ ∀ h ∈ H, x ∈ halfspaceSet h :=
  Iff.rfl

/-- Enlarging a constraint set shrinks the corresponding fractional polyhedron. -/
lemma polyhedronOfCuts_anti {H₁ H₂ : Set (IntHalfspace n)} (hsub : H₁ ⊆ H₂) :
    polyhedronOfCuts H₂ ⊆ polyhedronOfCuts H₁ :=
  fun _ hx h hh ↦ hx h (hsub hh)

/-- The polyhedron of `H₁ ∪ H₂` is the intersection of the polyhedra of `H₁` and `H₂`. -/
lemma polyhedronOfCuts_union (H₁ H₂ : Set (IntHalfspace n)) :
    polyhedronOfCuts (H₁ ∪ H₂) = polyhedronOfCuts H₁ ∩ polyhedronOfCuts H₂ := by
  ext x
  simp only [mem_polyhedronOfCuts_iff, Set.mem_union, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun a ha ↦ h a (Or.inl ha), fun a ha ↦ h a (Or.inr ha)⟩,
    fun ⟨h₁, h₂⟩ a ha ↦ ha.elim (h₁ a) (h₂ a)⟩

/-- Constraint matrix associated with a finite set of integer half-spaces `H`. -/
def constraintMatrix (H : Finset (IntHalfspace n)) : Matrix {h // h ∈ H} n ℤ :=
  Matrix.of fun r j ↦ r.1.1 j

/-- Right-hand side vector associated with a finite set of integer half-spaces `H`. -/
def constraintRhs (H : Finset (IntHalfspace n)) : {h // h ∈ H} → ℤ :=
  fun r ↦ r.1.2

/-- A finite half-space family `H` defines the exact same polyhedron as the canonical
`Matrix.halfspacePolyhedron` of `constraintMatrix H` and `constraintRhs H`. -/
theorem polyhedronOfCuts_finset_eq_halfspacePolyhedron (H : Finset (IntHalfspace n)) :
    polyhedronOfCuts (H : Set (IntHalfspace n)) =
      ((constraintMatrix H).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun r ↦ (constraintRhs H r : ℝ)) := by
  ext x
  simp only [mem_polyhedronOfCuts_iff, Finset.mem_coe, mem_halfspaceSet_iff,
    Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, mulVec, dotProduct, constraintMatrix,
    constraintRhs, Matrix.map_apply, Matrix.of_apply, intVecToReal_apply]
  exact ⟨fun h r ↦ h r.1 r.2, fun h a ha ↦ h ⟨a, ha⟩⟩

/-- The integer feasible set `{x ∈ intPoints n | ∀ h ∈ H, x ∈ halfspaceSet h}` of `(H, c)`. -/
def intFeasibleSet (H : Set (IntHalfspace n)) : Set (n → ℝ) :=
  polyhedronOfCuts H ∩ intPoints n

lemma intFeasibleSet_def (H : Set (IntHalfspace n)) :
    intFeasibleSet H = polyhedronOfCuts H ∩ intPoints n :=
  rfl

@[simp]
lemma mem_intFeasibleSet_iff {H : Set (IntHalfspace n)} {x : n → ℝ} :
    x ∈ intFeasibleSet H ↔ x ∈ polyhedronOfCuts H ∧ x ∈ intPoints n :=
  Iff.rfl

lemma intFeasibleSet_subset_polyhedron (H : Set (IntHalfspace n)) :
    intFeasibleSet H ⊆ polyhedronOfCuts H :=
  Set.inter_subset_left

lemma intFeasibleSet_anti {H₁ H₂ : Set (IntHalfspace n)} (hsub : H₁ ⊆ H₂) :
    intFeasibleSet H₂ ⊆ intFeasibleSet H₁ :=
  Set.inter_subset_inter_left _ (polyhedronOfCuts_anti hsub)

end Halfspaces

section OptimalityAndCuts

variable {n : Type*} [Fintype n]

/-- A vector `x : n → ℝ` is a fractional LP optimal solution of `(H, c)` if `x` is feasible in
`polyhedronOfCuts H` and minimizes `c_ℝ ⬝ᵥ y` over all `y ∈ polyhedronOfCuts H`. -/
def IsFractionalOptimal (H : Set (IntHalfspace n)) (c : n → ℤ) (x : n → ℝ) : Prop :=
  x ∈ polyhedronOfCuts H ∧ ∀ y ∈ polyhedronOfCuts H, intVecToReal c ⬝ᵥ x ≤ intVecToReal c ⬝ᵥ y

lemma isFractionalOptimal_def (H : Set (IntHalfspace n)) (c : n → ℤ) (x : n → ℝ) :
    IsFractionalOptimal H c x =
      (x ∈ polyhedronOfCuts H ∧
        ∀ y ∈ polyhedronOfCuts H, intVecToReal c ⬝ᵥ x ≤ intVecToReal c ⬝ᵥ y) :=
  rfl

/-- A vector `x : n → ℝ` is an integral ILP optimal solution of `(H, c)` if `x` belongs to
`intFeasibleSet H` and minimizes `c_ℝ ⬝ᵥ y` over all `y ∈ intFeasibleSet H`. -/
def IsIntegralOptimal (H : Set (IntHalfspace n)) (c : n → ℤ) (x : n → ℝ) : Prop :=
  x ∈ intFeasibleSet H ∧ ∀ y ∈ intFeasibleSet H, intVecToReal c ⬝ᵥ x ≤ intVecToReal c ⬝ᵥ y

lemma isIntegralOptimal_def (H : Set (IntHalfspace n)) (c : n → ℤ) (x : n → ℝ) :
    IsIntegralOptimal H c x =
      (x ∈ intFeasibleSet H ∧ ∀ y ∈ intFeasibleSet H, intVecToReal c ⬝ᵥ x ≤ intVecToReal c ⬝ᵥ y) :=
  rfl

/-- The set `argmin_{x ∈ ℝⁿ} {cᵀ x : x ∈ H}` of fractional optimal solutions. -/
def fractionalOptSet (H : Set (IntHalfspace n)) (c : n → ℤ) : Set (n → ℝ) :=
  {x : n → ℝ | IsFractionalOptimal H c x}

/-- The set `argmin_{x ∈ ℤⁿ} {cᵀ x : x ∈ H}` of integral optimal solutions. -/
def integralOptSet (H : Set (IntHalfspace n)) (c : n → ℤ) : Set (n → ℝ) :=
  {x : n → ℝ | IsIntegralOptimal H c x}

@[simp]
lemma mem_fractionalOptSet_iff {H : Set (IntHalfspace n)} {c : n → ℤ} {x : n → ℝ} :
    x ∈ fractionalOptSet H c ↔ IsFractionalOptimal H c x :=
  Iff.rfl

@[simp]
lemma mem_integralOptSet_iff {H : Set (IntHalfspace n)} {c : n → ℤ} {x : n → ℝ} :
    x ∈ integralOptSet H c ↔ IsIntegralOptimal H c x :=
  Iff.rfl

/-- Any two constraint sets with identical integer feasible sets have the exact same set of
integral optimal solutions (`argmin`). -/
theorem integralOptSet_eq_of_intFeasibleSet_eq {H₁ H₂ : Set (IntHalfspace n)} (c : n → ℤ)
    (hfeq : intFeasibleSet H₁ = intFeasibleSet H₂) :
    integralOptSet H₁ c = integralOptSet H₂ c := by
  ext x
  simp only [mem_integralOptSet_iff, IsIntegralOptimal, hfeq]

/-- Relaxation lower bound: the optimal fractional objective value is at most the optimal
integral objective value (`cᵀ x*_frac ≤ cᵀ x*_int`). -/
theorem fractionalOpt_le_integralOpt {H : Set (IntHalfspace n)} {c : n → ℤ}
    {xFrac xInt : n → ℝ} (hFrac : IsFractionalOptimal H c xFrac)
    (hInt : IsIntegralOptimal H c xInt) :
    intVecToReal c ⬝ᵥ xFrac ≤ intVecToReal c ⬝ᵥ xInt :=
  hFrac.2 xInt hInt.1.1

/-- If a fractional LP optimal solution `x` has all integer coordinates (`x ∈ intPoints n`), then
`x` is an exact optimal integral solution of `(H, c)`. -/
theorem isIntegralOptimal_of_isFractionalOptimal_of_mem_intPoints
    {H : Set (IntHalfspace n)} {c : n → ℤ} {x : n → ℝ}
    (hFrac : IsFractionalOptimal H c x) (hxInt : x ∈ intPoints n) :
    IsIntegralOptimal H c x :=
  ⟨⟨hFrac.1, hxInt⟩, fun y hy ↦ hFrac.2 y hy.1⟩

/-- A hyperplane `(α, β)` is a **cutting plane** with respect to fractional optimum `xFrac` and
integral optimum `xInt` if `αᵀ xFrac > β` and `αᵀ xInt ≤ β` (Definition 2.1, `d:cuts`). -/
def IsCuttingPlane (xFrac xInt : n → ℝ) (cut : IntHalfspace n) : Prop :=
  (cut.2 : ℝ) < intVecToReal cut.1 ⬝ᵥ xFrac ∧ intVecToReal cut.1 ⬝ᵥ xInt ≤ (cut.2 : ℝ)

lemma isCuttingPlane_def (xFrac xInt : n → ℝ) (cut : IntHalfspace n) :
    IsCuttingPlane xFrac xInt cut =
      ((cut.2 : ℝ) < intVecToReal cut.1 ⬝ᵥ xFrac ∧ intVecToReal cut.1 ⬝ᵥ xInt ≤ (cut.2 : ℝ)) :=
  rfl

/-- A hyperplane `(α, β)` is **integer-valid** for `H` if every integer feasible point in
`intFeasibleSet H` satisfies `αᵀ x ≤ β`. -/
def IsValidCut (H : Set (IntHalfspace n)) (cut : IntHalfspace n) : Prop :=
  ∀ x ∈ intFeasibleSet H, x ∈ halfspaceSet cut

lemma isValidCut_def (H : Set (IntHalfspace n)) (cut : IntHalfspace n) :
    IsValidCut H cut = (∀ x ∈ intFeasibleSet H, x ∈ halfspaceSet cut) :=
  rfl

/-- Adding an integer-valid cut preserves the integer feasible set and the `argmin` set of
integral optimal solutions. -/
theorem integralOptSet_insert_eq_of_isValidCut {H : Set (IntHalfspace n)} (c : n → ℤ)
    {cut : IntHalfspace n} (hval : IsValidCut H cut) :
    integralOptSet (insert cut H) c = integralOptSet H c := by
  refine integralOptSet_eq_of_intFeasibleSet_eq c ?_
  ext x
  simp only [mem_intFeasibleSet_iff, mem_polyhedronOfCuts_iff, Set.mem_insert_iff]
  refine ⟨fun ⟨hx, hxZ⟩ ↦ ⟨fun h hh ↦ hx h (Or.inr hh), hxZ⟩, fun ⟨hx, hxZ⟩ ↦ ⟨?_, hxZ⟩⟩
  rintro h (rfl | hh)
  · exact hval x ⟨hx, hxZ⟩
  · exact hx h hh

/-- Adding a cutting plane `(α, β)` yields a tighter fractional lower bound while preserving the
optimal integral solution `xInt`: `cᵀ x*_frac ≤ cᵀ x̂*_frac ≤ cᵀ x*_int`. -/
theorem single_cut_sandwich {H : Set (IntHalfspace n)} {c : n → ℤ}
    {xFrac xInt xFracHat : n → ℝ} {cut : IntHalfspace n}
    (hcut : IsCuttingPlane xFrac xInt cut)
    (hFrac : IsFractionalOptimal H c xFrac)
    (hInt : IsIntegralOptimal H c xInt)
    (hFracHat : IsFractionalOptimal (insert cut H) c xFracHat) :
    intVecToReal c ⬝ᵥ xFrac ≤ intVecToReal c ⬝ᵥ xFracHat ∧
      intVecToReal c ⬝ᵥ xFracHat ≤ intVecToReal c ⬝ᵥ xInt ∧
      IsIntegralOptimal (insert cut H) c xInt := by
  have hxFracHat_H : xFracHat ∈ polyhedronOfCuts H :=
    polyhedronOfCuts_anti (Set.subset_insert cut H) hFracHat.1
  have hxInt_insert : xInt ∈ intFeasibleSet (insert cut H) := by
    refine ⟨?_, hInt.1.2⟩
    rintro h (rfl | hh)
    · exact hcut.2
    · exact hInt.1.1 h hh
  refine ⟨hFrac.2 xFracHat hxFracHat_H, hFracHat.2 xInt hxInt_insert.1, hxInt_insert, ?_⟩
  intro y hy
  exact hInt.2 y (intFeasibleSet_anti (Set.subset_insert cut H) hy)

end OptimalityAndCuts

section GomoryAndIGC

variable {n : Type*} [Fintype n]

private lemma transpose_mulVec_dotProduct_aux {m : Type*} [Fintype m]
    (A : Matrix m n ℝ) (r : m → ℝ) (x : n → ℝ) :
    (Aᵀ *ᵥ r) ⬝ᵥ x = r ⬝ᵥ (A *ᵥ x) := by
  simp only [mulVec, dotProduct, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Chvátal–Gomory / Gomory cut validity** (Appendix A.2, `subsec:gomory-cuts`): if an integer
linear functional `α : n → ℤ` satisfies `α_ℝ ⬝ᵥ x ≤ γ` on `polyhedronOfCuts H`, then
`(α, ⌊γ⌋)` is integer-valid on `intFeasibleSet H`. -/
theorem isValidCut_floor_of_polyhedron_le {H : Set (IntHalfspace n)} (α : n → ℤ) (γ : ℝ)
    (hbound : ∀ x ∈ polyhedronOfCuts H, intVecToReal α ⬝ᵥ x ≤ γ) :
    IsValidCut H (α, ⌊γ⌋) := by
  rintro x ⟨hxH, z, rfl⟩
  rw [mem_halfspaceSet_iff, intVecToReal_dotProduct_intCast, Int.cast_le, Int.le_floor]
  have hle := hbound (Pi.intCastAddMonoidHom n z) hxH
  rwa [intVecToReal_dotProduct_intCast] at hle

/-- **Slack-variable elimination** (Appendix A.2, Eqs. (7)–(9)): if `eᵀ x + rᵀ s ≤ d` holds
together with the standard-form equality `A *ᵥ x + s = b`, then `(e - Aᵀ *ᵥ r)ᵀ x ≤ d - rᵀ b`. -/
theorem slack_variable_elimination {m : Type*} [Fintype m]
    (A : Matrix m n ℝ) (b : m → ℝ) (e x : n → ℝ) (r s : m → ℝ) (d : ℝ)
    (heq : A *ᵥ x + s = b) (hineq : e ⬝ᵥ x + r ⬝ᵥ s ≤ d) :
    (e - Aᵀ *ᵥ r) ⬝ᵥ x ≤ d - r ⬝ᵥ b := by
  have hrs : r ⬝ᵥ (A *ᵥ x) + r ⬝ᵥ s = r ⬝ᵥ b := by
    rw [← dotProduct_add, heq]
  have hAr : (Aᵀ *ᵥ r) ⬝ᵥ x = r ⬝ᵥ (A *ᵥ x) := transpose_mulVec_dotProduct_aux A r x
  rw [sub_dotProduct, hAr]
  linarith

/-- **Existence of Gomory cutpools** (Theorem 2.2, `t:cuts`): given a finite integer half-space
system `H : Finset (IntHalfspace n)` with a non-integral extreme fractional optimum `xFrac` and an
integral feasible point `xInt`, there exists a cutpool `C : Finset (IntHalfspace n)` of
cardinality `H.card` whose every member is both integer-valid for `H` and a cutting plane
separating `xFrac` from `xInt`. -/
theorem gomory_cutpool_exists (H : Finset (IntHalfspace n))
    {xFrac xInt : n → ℝ}
    (hext : xFrac ∈ Set.extremePoints ℝ (polyhedronOfCuts (H : Set (IntHalfspace n))))
    (hnonint : xFrac ∉ intPoints n)
    (hxInt : xInt ∈ intFeasibleSet (H : Set (IntHalfspace n))) :
    ∃ C : Finset (IntHalfspace n),
      C.card = H.card ∧
        ∀ cut ∈ C, IsValidCut (H : Set (IntHalfspace n)) cut ∧ IsCuttingPlane xFrac xInt cut := by
  classical
  have hextM :
      xFrac ∈ Set.extremePoints ℝ
        (((constraintMatrix H).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
          (fun r ↦ (constraintRhs H r : ℝ))) := by
    rwa [← polyhedronOfCuts_finset_eq_halfspacePolyhedron]
  obtain ⟨u, α₀, hu, hAu, hstrict⟩ :=
    (constraintMatrix H).exists_gomory_cut_of_mem_extremePoints_notMem_intPoints
      (constraintRhs H) hextM hnonint
  let β₀ : ℤ := ⌊(fun r ↦ (u r : ℝ)) ⬝ᵥ (fun r ↦ (constraintRhs H r : ℝ))⌋
  have hvalid₀ : IsValidCut (H : Set (IntHalfspace n)) (α₀, β₀) := by
    refine isValidCut_floor_of_polyhedron_le α₀ _ fun x hx ↦ ?_
    have hxM :
        ((constraintMatrix H).map (Int.cast : ℤ → ℝ)) *ᵥ x ≤
          fun r ↦ (constraintRhs H r : ℝ) := by
      rw [← Matrix.mem_halfspacePolyhedron_iff, ← polyhedronOfCuts_finset_eq_halfspacePolyhedron]
      exact hx
    have hAuR :
        ((constraintMatrix H).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ (fun r ↦ (u r : ℝ)) =
          intVecToReal α₀ := by
      ext j
      have hj := congrFun hAu j
      have hjR :
          ((((constraintMatrix H).map (Int.cast : ℤ → ℚ))ᵀ *ᵥ u) j : ℝ) = (α₀ j : ℝ) := by
        exact_mod_cast hj
      simpa [mulVec, dotProduct, intVecToReal_apply] using hjR
    rw [← hAuR, transpose_mulVec_dotProduct_aux]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (hxM r)
      (show (0 : ℝ) ≤ (u r : ℝ) from Rat.cast_nonneg.mpr (hu r).1)
  have hcut₀ : IsCuttingPlane xFrac xInt (α₀, β₀) :=
    ⟨hstrict, hvalid₀ xInt hxInt⟩
  have hne₀ : (α₀, β₀) ≠ 0 := by
    intro hzero
    rcases Prod.mk.inj hzero with ⟨hα0, hβ0⟩
    simp [IsCuttingPlane, hα0, hβ0, intVecToReal] at hcut₀
  let scale : ℕ → IntHalfspace n := fun t ↦ (((t + 1 : ℕ) : ℤ) • α₀, ((t + 1 : ℕ) : ℤ) * β₀)
  have hinj : Function.Injective scale := by
    intro s t hst
    rcases Prod.mk.inj hst with ⟨hα, hβ⟩
    by_cases hα₀ : α₀ = 0
    · have hβ₀ : β₀ ≠ 0 := fun hb ↦ hne₀ (Prod.ext hα₀ hb)
      have hmul := mul_right_cancel₀ hβ₀ hβ
      omega
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hα₀
      have hmul := mul_right_cancel₀ hj (congrFun hα j)
      omega
  refine ⟨(Finset.range H.card).image scale, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  · intro cut hcut
    rcases Finset.mem_image.mp hcut with ⟨t, _, rfl⟩
    have ht_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hx₀ : intVecToReal α₀ ⬝ᵥ x ≤ (β₀ : ℝ) := hvalid₀ x hx
      rw [mem_halfspaceSet_iff]
      have hdot :
          intVecToReal (((t + 1 : ℕ) : ℤ) • α₀) ⬝ᵥ x =
            ((t + 1 : ℕ) : ℝ) * (intVecToReal α₀ ⬝ᵥ x) := by
        simp [intVecToReal, dotProduct, Finset.mul_sum, mul_assoc]
      rw [hdot, Int.cast_mul, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left hx₀ ht_pos.le
    · have hdot :
          intVecToReal (((t + 1 : ℕ) : ℤ) • α₀) ⬝ᵥ xFrac =
            ((t + 1 : ℕ) : ℝ) * (intVecToReal α₀ ⬝ᵥ xFrac) := by
        simp [intVecToReal, dotProduct, Finset.mul_sum, mul_assoc]
      rw [hdot, Int.cast_mul, Int.cast_natCast]
      exact mul_lt_mul_of_pos_left hcut₀.1 ht_pos
    · have hdot :
          intVecToReal (((t + 1 : ℕ) : ℤ) • α₀) ⬝ᵥ xInt =
            ((t + 1 : ℕ) : ℝ) * (intVecToReal α₀ ⬝ᵥ xInt) := by
        simp [intVecToReal, dotProduct, Finset.mul_sum, mul_assoc]
      rw [hdot, Int.cast_mul, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left hcut₀.2 ht_pos.le

/-- The integrality gap `g_k := cᵀ x*_int - cᵀ x*_k` (Section 2). -/
def integralityGap (c : n → ℤ) (xInt xK : n → ℝ) : ℝ :=
  intVecToReal c ⬝ᵥ xInt - intVecToReal c ⬝ᵥ xK

lemma integralityGap_def (c : n → ℤ) (xInt xK : n → ℝ) :
    integralityGap c xInt xK = intVecToReal c ⬝ᵥ xInt - intVecToReal c ⬝ᵥ xK :=
  rfl

/-- The integrality gap closure
`IGC_k := (g_1 - g_k) / g_1 = (cᵀ x*_k - cᵀ x*_1) / (cᵀ x*_int - cᵀ x*_1)`
(Section 2, Eq. `eq:igc`). -/
noncomputable def integralityGapClosure (c : n → ℤ) (xInt x1 xK : n → ℝ) : ℝ :=
  (integralityGap c xInt x1 - integralityGap c xInt xK) / integralityGap c xInt x1

lemma integralityGapClosure_def (c : n → ℤ) (xInt x1 xK : n → ℝ) :
    integralityGapClosure c xInt x1 xK =
      (integralityGap c xInt x1 - integralityGap c xInt xK) / integralityGap c xInt x1 :=
  rfl

lemma integralityGapClosure_eq_obj_ratio (c : n → ℤ) (xInt x1 xK : n → ℝ) :
    integralityGapClosure c xInt x1 xK =
      (intVecToReal c ⬝ᵥ xK - intVecToReal c ⬝ᵥ x1) /
        (intVecToReal c ⬝ᵥ xInt - intVecToReal c ⬝ᵥ x1) := by
  simp only [integralityGapClosure, integralityGap]
  ring

/-- Whenever `g_1 > 0` and `cᵀ x*_1 ≤ cᵀ x*_k ≤ cᵀ x*_int`, the integrality gap is nonnegative
and `IGC_k ∈ [0, 1]`. -/
theorem integralityGapClosure_mem_Icc {c : n → ℤ} {xInt x1 xK : n → ℝ}
    (h1_le : intVecToReal c ⬝ᵥ x1 ≤ intVecToReal c ⬝ᵥ xK)
    (hK_le : intVecToReal c ⬝ᵥ xK ≤ intVecToReal c ⬝ᵥ xInt)
    (hgap_pos : 0 < integralityGap c xInt x1) :
    0 ≤ integralityGap c xInt xK ∧ integralityGapClosure c xInt x1 xK ∈ Set.Icc (0 : ℝ) 1 := by
  have hgK : 0 ≤ integralityGap c xInt xK := sub_nonneg.mpr hK_le
  have hden : 0 < intVecToReal c ⬝ᵥ xInt - intVecToReal c ⬝ᵥ x1 := hgap_pos
  refine ⟨hgK, ?_, ?_⟩
  · rw [integralityGapClosure_eq_obj_ratio]
    exact div_nonneg (sub_nonneg.mpr h1_le) hden.le
  · rw [integralityGapClosure_eq_obj_ratio, div_le_one hden]
    linarith

end GomoryAndIGC

section StandardCuttingPlane

variable {n : Type*} [Fintype n]

/-- Execution trace of the classical cutting plane method (Algorithm 1, `alg:CP`), indexed by
iteration `k : ℕ` (`k = 0` corresponds to initial step `1` with `P 0 = ∅`). -/
structure AlgCPTrace (H : Set (IntHalfspace n)) (c : n → ℤ) where
  /-- Accumulated cutting planes `P_k` at iteration `k`, starting from `P 0 = ∅`. -/
  P : ℕ → Finset (IntHalfspace n)
  /-- Selected cutting plane `(α_k, β_k)` added at iteration `k`. -/
  cut : ℕ → IntHalfspace n
  /-- Fractional LP optimum `x*_k` of `(H ∪ P_k, c)`. -/
  xStar : ℕ → (n → ℝ)
  /-- Base condition `P 0 = ∅`. -/
  P_zero : P 0 = ∅
  /-- Validity of `cut k` on `intFeasibleSet (H ∪ P k)`. -/
  cut_valid : ∀ k, IsValidCut (H ∪ (P k : Set (IntHalfspace n))) (cut k)
  /-- Cumulative update `P (k + 1) = insert (cut k) (P k)`. -/
  P_succ : ∀ k, P (k + 1) = insert (cut k) (P k)
  /-- Fractional optimality of `xStar k` on `H ∪ P k`. -/
  xStar_opt : ∀ k, IsFractionalOptimal (H ∪ (P k : Set (IntHalfspace n))) c (xStar k)

/-- At every iteration `k` of Algorithm 1, the integer feasible set and `argmin` optimal integral
solution set of `(H ∪ P_k, c)` match those of the original ILP `(H, c)`. -/
theorem algCP_intFeasibleSet_eq {H : Set (IntHalfspace n)} {c : n → ℤ}
    (tr : AlgCPTrace H c) (k : ℕ) :
    intFeasibleSet (H ∪ (tr.P k : Set (IntHalfspace n))) = intFeasibleSet H := by
  induction k with
  | zero =>
    simp [tr.P_zero]
  | succ k ih =>
    have hset :
        H ∪ ((tr.P (k + 1) : Finset (IntHalfspace n)) : Set (IntHalfspace n)) =
          insert (tr.cut k) (H ∪ (tr.P k : Set (IntHalfspace n))) := by
      rw [tr.P_succ k, Finset.coe_insert, Set.union_insert]
    rw [hset]
    ext x
    simp only [mem_intFeasibleSet_iff, mem_polyhedronOfCuts_iff, Set.mem_insert_iff]
    refine ⟨fun ⟨hx, hxZ⟩ ↦ ?_, fun hxH ↦ ?_⟩
    · have hxK : x ∈ intFeasibleSet (H ∪ (tr.P k : Set (IntHalfspace n))) :=
        ⟨fun h hh ↦ hx h (Or.inr hh), hxZ⟩
      rwa [ih] at hxK
    · have hxK : x ∈ intFeasibleSet (H ∪ (tr.P k : Set (IntHalfspace n))) := ih ▸ hxH
      refine ⟨?_, hxK.2⟩
      rintro h (rfl | hh)
      · exact tr.cut_valid k x hxK
      · exact hxK.1 h hh

/-- Corollary for Algorithm 1:
`argmin_{x ∈ ℤⁿ} {cᵀ x : x ∈ H ∪ P_k} = argmin_{x ∈ ℤⁿ} {cᵀ x : x ∈ H}`. -/
theorem algCP_integralOptSet_eq {H : Set (IntHalfspace n)} {c : n → ℤ}
    (tr : AlgCPTrace H c) (k : ℕ) :
    integralOptSet (H ∪ (tr.P k : Set (IntHalfspace n))) c = integralOptSet H c :=
  integralOptSet_eq_of_intFeasibleSet_eq c (algCP_intFeasibleSet_eq tr k)

/-- Monotonic improvement of the fractional LP objective in Algorithm 1: `cᵀ x*_{k+1} ≥ cᵀ x*_k`. -/
theorem algCP_fractionalOpt_monotone {H : Set (IntHalfspace n)} {c : n → ℤ}
    (tr : AlgCPTrace H c) (k : ℕ) :
    intVecToReal c ⬝ᵥ tr.xStar k ≤ intVecToReal c ⬝ᵥ tr.xStar (k + 1) := by
  have hsub :
      H ∪ (tr.P k : Set (IntHalfspace n)) ⊆ H ∪ (tr.P (k + 1) : Set (IntHalfspace n)) := by
    rw [tr.P_succ k, Finset.coe_insert]
    exact Set.union_subset_union_right H (Set.subset_insert _ _)
  exact (tr.xStar_opt k).2 (tr.xStar (k + 1)) (polyhedronOfCuts_anti hsub (tr.xStar_opt (k + 1)).1)

/-- Termination soundness of Algorithm 1: whenever `xStar k ∈ intPoints n`, `xStar k` is an
optimal integral solution of the original ILP `(H, c)`. -/
theorem algCP_optimal_of_mem_intPoints {H : Set (IntHalfspace n)} {c : n → ℤ}
    (tr : AlgCPTrace H c) {k : ℕ} (hxInt : tr.xStar k ∈ intPoints n) :
    IsIntegralOptimal H c (tr.xStar k) := by
  have hoptK : IsIntegralOptimal (H ∪ (tr.P k : Set (IntHalfspace n))) c (tr.xStar k) :=
    isIntegralOptimal_of_isFractionalOptimal_of_mem_intPoints (tr.xStar_opt k) hxInt
  have hmem : tr.xStar k ∈ integralOptSet H c := by
    rw [← algCP_integralOptSet_eq tr k]
    exact hoptK
  exact hmem

end StandardCuttingPlane

end Papers.arxiv_2406_18781
