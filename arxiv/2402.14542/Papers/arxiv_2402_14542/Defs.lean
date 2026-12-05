module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerold Jäger, Marcel Turkensteen,
   "Extending the definition of set tolerances", arXiv:2402.14542,
   https://arxiv.org/abs/2402.14542. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Single and Set Tolerances in Combinatorial Minimization Problems

This module formalizes the foundational objects of Sections 2 and 4 of
Gerold Jäger and Marcel Turkensteen, *"Extending the definition of set tolerances"*
(`arXiv:2402.14542`): combinatorial minimization problems (CMPs) of type sum (CSP),
product (CPP), and bottleneck (CBP); cost perturbations; optimal solution sets;
and current, extended, and new definitions of single, regular set, and reverse set
upper and lower tolerances.

## Main definitions

- `Papers.arxiv_2402_14542.ObjectiveType`: objective types `sum`, `product`, and `bottleneck`.
- `Papers.arxiv_2402_14542.CMP`: combinatorial minimization problem instance
  `𝒫 = (ℰ, D, c, f_c)` with finite nonempty feasible family `D` of nonempty subsets.
- `Papers.arxiv_2402_14542.CMP.objVal`, `CMP.optVal`, `CMP.IsOptimal`, `CMP.setCost`,
  `CMP.Dplus`, `CMP.Dminus`, `CMP.ute`, `CMP.lte`, `CMP.uts`, `CMP.lts`, `CMP.maxDec`.
- `Papers.arxiv_2402_14542.IsUpperPerturb`, `CMP.IsLowerPerturb`,
  `CMP.addPerturb`, `CMP.subPerturb`, `CMP.addSingle`, `CMP.subSingle`.
- Upper tolerances: `CMP.extSingleUpperTol` (`u'_𝒫(e)`), `CMP.extRegSetUpperTol` (`u'_𝒫(E)`),
  `CMP.extRevSetUpperTol` (`ū'_𝒫(E)`), together with the solution-restricted and
  quantifier-swapped variants from Section 2.
- Lower tolerances: `CMP.singleLowerTol` (`l_𝒫(e)`), `CMP.regSetLowerTol` (`l_𝒫(E)`),
  `CMP.revSetLowerTol` (`l̄_𝒫(E)`), `CMP.newSingleLowerTol` (`l'_𝒫(e)`),
  `CMP.newRegSetLowerTol` (`l'_𝒫(E)`), `CMP.newRevSetLowerTol` (`l̄'_𝒫(E)`),
  and `CMP.bottleneckGap` (`g(e)`).
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2402_14542

universe u

/-- The three objective function types considered for combinatorial minimization problems:
sum (CSP), product with positive costs (CPP), and bottleneck/maximum (CBP). -/
inductive ObjectiveType : Type
  /-- Sum of element costs (combinatorial sum problem, CSP). -/
  | sum
  /-- Product of positive element costs (combinatorial product problem, CPP). -/
  | product
  /-- Maximum of element costs (combinatorial bottleneck problem, CBP). -/
  | bottleneck
  deriving DecidableEq

/-- Evaluate an objective function of type `t` with element cost function `c` on a finite set `S`.
For `t = .bottleneck` on an empty set, returns `0` (all feasible solutions of a `CMP` are nonempty,
so this default is never reached on feasible solutions). -/
noncomputable def evalObj {α : Type u} (t : ObjectiveType) (c : α → ℝ) (S : Finset α) : ℝ :=
  match t with
  | .sum => ∑ e ∈ S, c e
  | .product => ∏ e ∈ S, c e
  | .bottleneck => if h : S.Nonempty then S.sup' h c else 0

@[simp]
lemma evalObj_sum {α : Type u} (c : α → ℝ) (S : Finset α) :
    evalObj .sum c S = ∑ e ∈ S, c e := by
  unfold evalObj; rfl

@[simp]
lemma evalObj_product {α : Type u} (c : α → ℝ) (S : Finset α) :
    evalObj .product c S = ∏ e ∈ S, c e := by
  unfold evalObj; rfl

@[simp]
lemma evalObj_bottleneck {α : Type u} {c : α → ℝ} {S : Finset α} (hS : S.Nonempty) :
    evalObj .bottleneck c S = S.sup' hS c := by
  simp [evalObj, hS]

/-- A combinatorial minimization problem (CMP) instance `𝒫 = (ℰ, D, c, f_c)` on ground type `α`.
The feasible family `feasible` is finite and nonempty, every feasible solution is nonempty,
and product-type instances have strictly positive element costs. -/
structure CMP (α : Type u) where
  /-- The finite set `D` of feasible solutions. -/
  feasible : Finset (Finset α)
  /-- There is at least one feasible solution (hence at least one optimal solution). -/
  feasible_nonempty : feasible.Nonempty
  /-- Every feasible solution is a nonempty subset of the ground set. -/
  mem_nonempty : ∀ S ∈ feasible, S.Nonempty
  /-- The element cost function `c : α → ℝ`. -/
  cost : α → ℝ
  /-- The objective type (sum, product, or bottleneck). -/
  objType : ObjectiveType
  /-- For product-type instances (CPPs), all element costs are strictly positive. -/
  cost_pos_of_product : objType = .product → ∀ e : α, 0 < cost e

/-- Objective value `f_c(S)` of a set `S` under CMP instance `P`. -/
noncomputable def CMP.objVal {α : Type u} (P : CMP α) (S : Finset α) : ℝ :=
  evalObj P.objType P.cost S

/-- Optimal objective value `f_c(𝒫)` of a CMP instance `P`. -/
noncomputable def CMP.optVal {α : Type u} (P : CMP α) : ℝ :=
  P.feasible.inf' P.feasible_nonempty P.objVal

/-- A solution `S` is optimal for `P` if `S ∈ P.feasible` and `P.objVal S = P.optVal`. -/
def CMP.IsOptimal {α : Type u} (P : CMP α) (S : Finset α) : Prop :=
  S ∈ P.feasible ∧ P.objVal S = P.optVal

/-- The set `D*` of all optimal solutions of `P`. -/
def CMP.optSolutions {α : Type u} (P : CMP α) : Set (Finset α) :=
  { S | P.IsOptimal S }

/-- Replace the cost function of `P` with `c'`, keeping the same feasible family and type. -/
def CMP.withCost {α : Type u} (P : CMP α) (c' : α → ℝ)
    (hc' : P.objType = .product → ∀ e, 0 < c' e) : CMP α where
  feasible := P.feasible
  feasible_nonempty := P.feasible_nonempty
  mem_nonempty := P.mem_nonempty
  cost := c'
  objType := P.objType
  cost_pos_of_product := hc'

/-- Maximum allowable decrease `δ(e)` of element `e` preserving the objective type:
`∞` for sum and bottleneck, `c(e)` for product. -/
noncomputable def CMP.maxDec {α : Type u} (P : CMP α) (e : α) : ℝ≥0∞ :=
  match P.objType with
  | .sum => ⊤
  | .bottleneck => ⊤
  | .product => ENNReal.ofReal (P.cost e)

/-- Best objective value `f_c(M)` among solutions in `M`, equal to `⊤` (`∞`) when `M = ∅`. -/
noncomputable def CMP.setCost {α : Type u} (P : CMP α) (M : Set (Finset α)) : EReal :=
  ⨅ S ∈ M, (P.objVal S : EReal)

/-- The set `D_+(e)` of feasible solutions containing element `e`. -/
def CMP.Dplus {α : Type u} (P : CMP α) (e : α) : Set (Finset α) :=
  { S | S ∈ P.feasible ∧ e ∈ S }

/-- The set `D_-(e)` of feasible solutions not containing element `e`. -/
def CMP.Dminus {α : Type u} (P : CMP α) (e : α) : Set (Finset α) :=
  { S | S ∈ P.feasible ∧ e ∉ S }

/-- The set `UTE_𝒫 = ⋃_{S* ∈ D*} S*` of elements belonging to at least one optimal solution. -/
def CMP.ute {α : Type u} (P : CMP α) : Set α :=
  { e | ∃ S, P.IsOptimal S ∧ e ∈ S }

/-- The set `LTE_𝒫 = ℰ \ ⋂_{S* ∈ D*} S*` of elements omitted by at least one optimal solution. -/
def CMP.lte {α : Type u} (P : CMP α) : Set α :=
  { e | ∃ S, P.IsOptimal S ∧ e ∉ S }

/-- The family `UTS_𝒫 = { E ⊆ ℰ | ∃ S* ∈ D*, E ⊆ S* }`. -/
def CMP.uts {α : Type u} (P : CMP α) : Set (Finset α) :=
  { E | ∃ S, P.IsOptimal S ∧ E ⊆ S }

/-- The family `LTS_𝒫 = { E ⊆ ℰ | ∃ S* ∈ D*, E ⊆ ℰ \ S* }`. -/
def CMP.lts {α : Type u} (P : CMP α) : Set (Finset α) :=
  { E | ∃ S, P.IsOptimal S ∧ Disjoint E S }

/-- The bottleneck auxiliary quantity `g(e) = min_{S ∈ D_+(e)} max_{a ∈ S \ {e}} c(a)`
in `EReal`, with `g(e) = ⊤` (`∞`) when `D_+(e) = ∅` and `max_{a ∈ ∅} c(a) = ⊥` (`-∞`). -/
noncomputable def CMP.bottleneckGap {α : Type u} (P : CMP α) (e : α) : EReal :=
  ⨅ S ∈ P.Dplus e, ⨆ a ∈ (S : Set α) \ {e}, (P.cost a : EReal)

/-- Predicate that `v : α → ℝ` is an admissible non-negative upper cost perturbation
supported on `E`. -/
def IsUpperPerturb {α : Type u} (E : Finset α) (v : α → ℝ) : Prop :=
  (∀ e, e ∉ E → v e = 0) ∧ ∀ e ∈ E, 0 ≤ v e

/-- Predicate that `v : α → ℝ` is an admissible lower cost perturbation supported on `E`:
`v` vanishes outside `E`, `0 ≤ v e` on `E`, and `v e < P.cost e` on `E` for product instances. -/
def CMP.IsLowerPerturb {α : Type u} (P : CMP α) (E : Finset α) (v : α → ℝ) : Prop :=
  (∀ e, e ∉ E → v e = 0) ∧
    ∀ e ∈ E, 0 ≤ v e ∧ (P.objType = .product → v e < P.cost e)

/-- Single-element perturbation function assigning `a` at `e` and `0` elsewhere. -/
noncomputable def singlePerturb {α : Type u} (e : α) (a : ℝ) : α → ℝ := fun x ↦ by
  classical
  exact if x = e then a else 0

lemma isUpperPerturb_nonneg {α : Type u} {E : Finset α} {v : α → ℝ}
    (hv : IsUpperPerturb E v) (e : α) : 0 ≤ v e := by
  classical
  by_cases he : e ∈ E
  · exact hv.2 e he
  · rw [hv.1 e he]

lemma IsUpperPerturb.eq_zero_of_not_mem {α : Type u} {E : Finset α} {v : α → ℝ}
    (hv : IsUpperPerturb E v) {e : α} (he : e ∉ E) : v e = 0 :=
  hv.1 e he

lemma IsUpperPerturb.nonneg_of_mem {α : Type u} {E : Finset α} {v : α → ℝ}
    (hv : IsUpperPerturb E v) {e : α} (he : e ∈ E) : 0 ≤ v e :=
  hv.2 e he

lemma IsUpperPerturb.mk' {α : Type u} {E : Finset α} {v : α → ℝ}
    (h1 : ∀ e, e ∉ E → v e = 0) (h2 : ∀ e ∈ E, 0 ≤ v e) : IsUpperPerturb E v :=
  ⟨h1, h2⟩

lemma CMP.IsLowerPerturb.eq_zero_of_not_mem {α : Type u} {P : CMP α} {E : Finset α} {v : α → ℝ}
    (hv : P.IsLowerPerturb E v) {e : α} (he : e ∉ E) : v e = 0 :=
  hv.1 e he

lemma CMP.IsLowerPerturb.mk' {α : Type u} {P : CMP α} {E : Finset α} {v : α → ℝ}
    (h1 : ∀ e, e ∉ E → v e = 0)
    (h2 : ∀ e ∈ E, 0 ≤ v e ∧ (P.objType = .product → v e < P.cost e)) :
    P.IsLowerPerturb E v :=
  ⟨h1, h2⟩

lemma CMP.maxDec_sum {α : Type u} (P : CMP α) (h : P.objType = .sum) (e : α) :
    P.maxDec e = ⊤ := by
  simp [CMP.maxDec, h]

lemma CMP.maxDec_bottleneck {α : Type u} (P : CMP α) (h : P.objType = .bottleneck) (e : α) :
    P.maxDec e = ⊤ := by
  simp [CMP.maxDec, h]

lemma CMP.maxDec_product {α : Type u} (P : CMP α) (h : P.objType = .product) (e : α) :
    P.maxDec e = ENNReal.ofReal (P.cost e) := by
  simp [CMP.maxDec, h]

lemma isUpperPerturb_zero {α : Type u} (E : Finset α) : IsUpperPerturb E 0 :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ le_rfl⟩

lemma isUpperPerturb_mono {α : Type u} {E₁ E₂ : Finset α} {v : α → ℝ}
    (hsub : E₁ ⊆ E₂) (hv : IsUpperPerturb E₁ v) : IsUpperPerturb E₂ v :=
  ⟨fun e he ↦ hv.1 e (fun h ↦ he (hsub h)), fun e _ ↦ isUpperPerturb_nonneg hv e⟩

lemma isUpperPerturb_sum_nonneg {α : Type u} {E : Finset α} {v : α → ℝ}
    (hv : IsUpperPerturb E v) : 0 ≤ ∑ e ∈ E, v e :=
  Finset.sum_nonneg hv.2

lemma isUpperPerturb_sum_subset {α : Type u} {E₁ E₂ : Finset α} {v : α → ℝ}
    (hsub : E₁ ⊆ E₂) (hv : IsUpperPerturb E₁ v) :
    ∑ e ∈ E₂, v e = ∑ e ∈ E₁, v e :=
  (Finset.sum_subset hsub (fun e _ he ↦ hv.1 e he)).symm

lemma isLowerPerturb_nonneg {α : Type u} {P : CMP α} {E : Finset α} {v : α → ℝ}
    (hv : P.IsLowerPerturb E v) (e : α) : 0 ≤ v e := by
  classical
  by_cases he : e ∈ E
  · exact (hv.2 e he).1
  · rw [hv.1 e he]

lemma isLowerPerturb_lt_cost {α : Type u} {P : CMP α} {E : Finset α} {v : α → ℝ}
    (hv : P.IsLowerPerturb E v) (hprod : P.objType = .product) (e : α) :
    v e < P.cost e := by
  classical
  by_cases he : e ∈ E
  · exact (hv.2 e he).2 hprod
  · rw [hv.1 e he]
    exact P.cost_pos_of_product hprod e

lemma CMP.isLowerPerturb_iff_maxDec {α : Type u} (P : CMP α) (E : Finset α) (v : α → ℝ) :
    P.IsLowerPerturb E v ↔
      (∀ e, e ∉ E → v e = 0) ∧
        ∀ e ∈ E, 0 ≤ v e ∧ ENNReal.ofReal (v e) < P.maxDec e := by
  constructor
  · rintro ⟨hsupp, hE⟩
    refine ⟨hsupp, fun e he ↦ ⟨(hE e he).1, ?_⟩⟩
    cases h : P.objType
    · simp [CMP.maxDec, h]
    · simp only [CMP.maxDec, h]
      exact (ENNReal.ofReal_lt_ofReal_iff (P.cost_pos_of_product h e)).2 ((hE e he).2 h)
    · simp [CMP.maxDec, h]
  · rintro ⟨hsupp, hE⟩
    refine ⟨hsupp, fun e he ↦ ⟨(hE e he).1, fun hprod ↦ ?_⟩⟩
    have hlt := (hE e he).2
    simp only [CMP.maxDec, hprod] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff (P.cost_pos_of_product hprod e)).1 hlt

lemma CMP.isLowerPerturb_zero {α : Type u} (P : CMP α) (E : Finset α) :
    P.IsLowerPerturb E 0 :=
  ⟨fun _ _ ↦ rfl, fun e _ ↦ ⟨le_rfl, fun h ↦ P.cost_pos_of_product h e⟩⟩

lemma isLowerPerturb_mono {α : Type u} {P : CMP α} {E₁ E₂ : Finset α} {v : α → ℝ}
    (hsub : E₁ ⊆ E₂) (hv : P.IsLowerPerturb E₁ v) : P.IsLowerPerturb E₂ v :=
  ⟨fun e he ↦ hv.1 e (fun h ↦ he (hsub h)),
    fun e _ ↦ ⟨isLowerPerturb_nonneg hv e, fun hprod ↦ isLowerPerturb_lt_cost hv hprod e⟩⟩

lemma isLowerPerturb_sum_nonneg {α : Type u} {P : CMP α} {E : Finset α} {v : α → ℝ}
    (hv : P.IsLowerPerturb E v) : 0 ≤ ∑ e ∈ E, v e :=
  Finset.sum_nonneg (fun e he ↦ (hv.2 e he).1)

lemma isLowerPerturb_sum_subset {α : Type u} {P : CMP α} {E₁ E₂ : Finset α} {v : α → ℝ}
    (hsub : E₁ ⊆ E₂) (hv : P.IsLowerPerturb E₁ v) :
    ∑ e ∈ E₂, v e = ∑ e ∈ E₁, v e :=
  (Finset.sum_subset hsub (fun e _ he ↦ hv.1 e he)).symm

@[simp]
lemma singlePerturb_self {α : Type u} (e : α) (a : ℝ) :
    singlePerturb e a e = a := by
  classical
  simp [singlePerturb]

lemma singlePerturb_ne {α : Type u} {e x : α} (h : x ≠ e) (a : ℝ) :
    singlePerturb e a x = 0 := by
  classical
  simp [singlePerturb, h]

@[simp]
lemma singlePerturb_zero {α : Type u} (e : α) :
    singlePerturb e 0 = 0 := by
  ext x
  classical
  simp [singlePerturb]

lemma isUpperPerturb_singlePerturb {α : Type u} (e : α) {a : ℝ} (ha : 0 ≤ a) :
    IsUpperPerturb {e} (singlePerturb e a) := by
  refine ⟨fun x hx ↦ singlePerturb_ne (by simpa using hx) a, fun x hx ↦ ?_⟩
  rw [Finset.mem_singleton.1 hx, singlePerturb_self]
  exact ha

lemma CMP.isLowerPerturb_singlePerturb {α : Type u} (P : CMP α) (e : α) {a : ℝ}
    (ha : 0 ≤ a) (hlt : P.objType = .product → a < P.cost e) :
    P.IsLowerPerturb {e} (singlePerturb e a) := by
  refine ⟨fun x hx ↦ singlePerturb_ne (by simpa using hx) a, fun x hx ↦ ?_⟩
  rw [Finset.mem_singleton.1 hx, singlePerturb_self]
  exact ⟨ha, hlt⟩

lemma eq_singlePerturb_of_isUpperPerturb {α : Type u} {e : α} {v : α → ℝ}
    (hv : IsUpperPerturb {e} v) : v = singlePerturb e (v e) := by
  ext x
  classical
  by_cases hx : x = e
  · subst hx; simp
  · rw [singlePerturb_ne hx, hv.1 x (by simpa using hx)]

lemma eq_singlePerturb_of_isLowerPerturb {α : Type u} {P : CMP α} {e : α} {v : α → ℝ}
    (hv : P.IsLowerPerturb {e} v) : v = singlePerturb e (v e) := by
  ext x
  classical
  by_cases hx : x = e
  · subst hx; simp
  · rw [singlePerturb_ne hx, hv.1 x (by simpa using hx)]

/-- The perturbed CMP instance `𝒫_{c_{α, E}}` obtained by adding an admissible upper
perturbation `v` supported on `E`. -/
def CMP.addPerturb {α : Type u} (P : CMP α) {E : Finset α} {v : α → ℝ}
    (hv : IsUpperPerturb E v) : CMP α :=
  P.withCost (fun e ↦ P.cost e + v e) (fun hprod e ↦
    add_pos_of_pos_of_nonneg (P.cost_pos_of_product hprod e) (isUpperPerturb_nonneg hv e))

/-- The perturbed CMP instance `𝒫_{c_{-α, E}}` obtained by subtracting an admissible lower
perturbation `v` supported on `E`. -/
def CMP.subPerturb {α : Type u} (P : CMP α) {E : Finset α} {v : α → ℝ}
    (hv : P.IsLowerPerturb E v) : CMP α :=
  P.withCost (fun e ↦ P.cost e - v e) (fun hprod e ↦
    sub_pos.2 (isLowerPerturb_lt_cost hv hprod e))

/-- Single-element upper perturbation instance `𝒫_{c_{a, e}}`. -/
noncomputable def CMP.addSingle {α : Type u} (P : CMP α) (e : α) {a : ℝ} (ha : 0 ≤ a) :
    CMP α :=
  P.addPerturb (isUpperPerturb_singlePerturb e ha)

/-- Single-element lower perturbation instance `𝒫_{c_{-a, e}}`. -/
noncomputable def CMP.subSingle {α : Type u} (P : CMP α) (e : α) {a : ℝ}
    (ha : 0 ≤ a) (hlt : P.objType = .product → a < P.cost e) : CMP α :=
  P.subPerturb (P.isLowerPerturb_singlePerturb e ha hlt)

/-! ### Basic API for `CMP`, `objVal`, `optVal`, and `withCost` -/

@[simp]
lemma CMP.withCost_feasible {α : Type u} (P : CMP α) (c' : α → ℝ)
    (hc' : P.objType = .product → ∀ e, 0 < c' e) :
    (P.withCost c' hc').feasible = P.feasible := by
  unfold CMP.withCost; rfl

@[simp]
lemma CMP.withCost_cost {α : Type u} (P : CMP α) (c' : α → ℝ)
    (hc' : P.objType = .product → ∀ e, 0 < c' e) :
    (P.withCost c' hc').cost = c' := by
  unfold CMP.withCost; rfl

@[simp]
lemma CMP.withCost_objType {α : Type u} (P : CMP α) (c' : α → ℝ)
    (hc' : P.objType = .product → ∀ e, 0 < c' e) :
    (P.withCost c' hc').objType = P.objType := by
  unfold CMP.withCost; rfl

@[simp]
lemma CMP.addPerturb_feasible {α : Type u} (P : CMP α) {E : Finset α} {v : α → ℝ}
    (hv : IsUpperPerturb E v) : (P.addPerturb hv).feasible = P.feasible := by
  unfold CMP.addPerturb; simp

@[simp]
lemma CMP.addPerturb_cost {α : Type u} (P : CMP α) {E : Finset α} {v : α → ℝ}
    (hv : IsUpperPerturb E v) (e : α) :
    (P.addPerturb hv).cost e = P.cost e + v e := by
  unfold CMP.addPerturb; simp

@[simp]
lemma CMP.addPerturb_objType {α : Type u} (P : CMP α) {E : Finset α} {v : α → ℝ}
    (hv : IsUpperPerturb E v) : (P.addPerturb hv).objType = P.objType := by
  unfold CMP.addPerturb; simp

@[simp]
lemma CMP.subPerturb_feasible {α : Type u} (P : CMP α) {E : Finset α} {v : α → ℝ}
    (hv : P.IsLowerPerturb E v) : (P.subPerturb hv).feasible = P.feasible := by
  unfold CMP.subPerturb; simp

@[simp]
lemma CMP.subPerturb_cost {α : Type u} (P : CMP α) {E : Finset α} {v : α → ℝ}
    (hv : P.IsLowerPerturb E v) (e : α) :
    (P.subPerturb hv).cost e = P.cost e - v e := by
  unfold CMP.subPerturb; simp

@[simp]
lemma CMP.subPerturb_objType {α : Type u} (P : CMP α) {E : Finset α} {v : α → ℝ}
    (hv : P.IsLowerPerturb E v) : (P.subPerturb hv).objType = P.objType := by
  unfold CMP.subPerturb; simp

@[simp]
lemma CMP.addSingle_feasible {α : Type u} (P : CMP α) (e : α) {a : ℝ} (ha : 0 ≤ a) :
    (P.addSingle e ha).feasible = P.feasible := by
  unfold CMP.addSingle; simp

@[simp]
lemma CMP.addSingle_cost {α : Type u} (P : CMP α) (e : α) {a : ℝ} (ha : 0 ≤ a) (x : α) :
    (P.addSingle e ha).cost x = P.cost x + singlePerturb e a x := by
  unfold CMP.addSingle; simp

@[simp]
lemma CMP.addSingle_objType {α : Type u} (P : CMP α) (e : α) {a : ℝ} (ha : 0 ≤ a) :
    (P.addSingle e ha).objType = P.objType := by
  unfold CMP.addSingle; simp

@[simp]
lemma CMP.subSingle_feasible {α : Type u} (P : CMP α) (e : α) {a : ℝ}
    (ha : 0 ≤ a) (hlt : P.objType = .product → a < P.cost e) :
    (P.subSingle e ha hlt).feasible = P.feasible := by
  unfold CMP.subSingle; simp

@[simp]
lemma CMP.subSingle_cost {α : Type u} (P : CMP α) (e : α) {a : ℝ}
    (ha : 0 ≤ a) (hlt : P.objType = .product → a < P.cost e) (x : α) :
    (P.subSingle e ha hlt).cost x = P.cost x - singlePerturb e a x := by
  unfold CMP.subSingle; simp

@[simp]
lemma CMP.subSingle_objType {α : Type u} (P : CMP α) (e : α) {a : ℝ}
    (ha : 0 ≤ a) (hlt : P.objType = .product → a < P.cost e) :
    (P.subSingle e ha hlt).objType = P.objType := by
  unfold CMP.subSingle; simp

lemma CMP.objVal_eq_evalObj {α : Type u} (P : CMP α) (S : Finset α) :
    P.objVal S = evalObj P.objType P.cost S := by
  unfold CMP.objVal; rfl

lemma CMP.objVal_sum {α : Type u} (P : CMP α) (h : P.objType = .sum) (S : Finset α) :
    P.objVal S = ∑ e ∈ S, P.cost e := by
  simp [CMP.objVal, h]

lemma CMP.objVal_product {α : Type u} (P : CMP α) (h : P.objType = .product) (S : Finset α) :
    P.objVal S = ∏ e ∈ S, P.cost e := by
  simp [CMP.objVal, h]

lemma CMP.objVal_bottleneck {α : Type u} (P : CMP α) (h : P.objType = .bottleneck)
    {S : Finset α} (hS : S.Nonempty) :
    P.objVal S = S.sup' hS P.cost := by
  simp [CMP.objVal, h, hS]

lemma CMP.objVal_pos_of_product {α : Type u} (P : CMP α) (h : P.objType = .product)
    (S : Finset α) : 0 < P.objVal S := by
  rw [P.objVal_product h]
  exact Finset.prod_pos (fun e _ ↦ P.cost_pos_of_product h e)

lemma CMP.optVal_le {α : Type u} (P : CMP α) {S : Finset α} (hS : S ∈ P.feasible) :
    P.optVal ≤ P.objVal S :=
  Finset.inf'_le P.objVal hS

lemma CMP.le_optVal_iff {α : Type u} (P : CMP α) {r : ℝ} :
    r ≤ P.optVal ↔ ∀ S ∈ P.feasible, r ≤ P.objVal S :=
  Finset.le_inf'_iff P.feasible_nonempty P.objVal

lemma CMP.exists_optimal {α : Type u} (P : CMP α) :
    ∃ S, P.IsOptimal S := by
  obtain ⟨S, hS, hEq⟩ := Finset.exists_mem_eq_inf' P.feasible_nonempty P.objVal
  exact ⟨S, hS, hEq.symm⟩

lemma CMP.optSolutions_nonempty {α : Type u} (P : CMP α) :
    P.optSolutions.Nonempty :=
  P.exists_optimal

lemma CMP.optVal_pos_of_product {α : Type u} (P : CMP α) (h : P.objType = .product) :
    0 < P.optVal := by
  obtain ⟨S, _, hEq⟩ := P.exists_optimal
  rw [← hEq]
  exact P.objVal_pos_of_product h S

lemma CMP.isOptimal_iff {α : Type u} (P : CMP α) {S : Finset α} :
    P.IsOptimal S ↔ S ∈ P.feasible ∧ P.objVal S = P.optVal := Iff.rfl

lemma CMP.IsOptimal.mem {α : Type u} {P : CMP α} {S : Finset α} (h : P.IsOptimal S) :
    S ∈ P.feasible := h.1

lemma CMP.IsOptimal.objVal_eq {α : Type u} {P : CMP α} {S : Finset α} (h : P.IsOptimal S) :
    P.objVal S = P.optVal := h.2

lemma CMP.addSingle_eq_addPerturb {α : Type u} (P : CMP α) (e : α) {a : ℝ} (ha : 0 ≤ a) :
    P.addSingle e ha = P.addPerturb (isUpperPerturb_singlePerturb e ha) := by
  unfold CMP.addSingle; rfl

lemma CMP.subSingle_eq_subPerturb {α : Type u} (P : CMP α) (e : α) {a : ℝ}
    (ha : 0 ≤ a) (hlt : P.objType = .product → a < P.cost e) :
    P.subSingle e ha hlt = P.subPerturb (P.isLowerPerturb_singlePerturb e ha hlt) := by
  unfold CMP.subSingle; rfl

lemma CMP.addPerturb_eq_withCost {α : Type u} (P : CMP α) {E : Finset α} {v : α → ℝ}
    (hv : IsUpperPerturb E v) :
    P.addPerturb hv = P.withCost (fun e ↦ P.cost e + v e) (fun hprod e ↦
      add_pos_of_pos_of_nonneg (P.cost_pos_of_product hprod e) (isUpperPerturb_nonneg hv e)) := by
  unfold CMP.addPerturb; rfl

lemma CMP.subPerturb_eq_withCost {α : Type u} (P : CMP α) {E : Finset α} {v : α → ℝ}
    (hv : P.IsLowerPerturb E v) :
    P.subPerturb hv = P.withCost (fun e ↦ P.cost e - v e) (fun hprod e ↦
      sub_pos.2 (isLowerPerturb_lt_cost hv hprod e)) := by
  unfold CMP.subPerturb; rfl

lemma CMP.isOptimal_iff_forall_le {α : Type u} (P : CMP α) {S : Finset α} :
    P.IsOptimal S ↔ S ∈ P.feasible ∧ ∀ T ∈ P.feasible, P.objVal S ≤ P.objVal T := by
  constructor
  · rintro ⟨hS, hEq⟩
    exact ⟨hS, fun T hT ↦ hEq ▸ P.optVal_le hT⟩
  · rintro ⟨hS, hle⟩
    exact ⟨hS, le_antisymm (P.le_optVal_iff.2 hle) (P.optVal_le hS)⟩

lemma CMP.withCost_congr_objVal {α : Type u} (P : CMP α) {c₁ c₂ : α → ℝ}
    {hc₁ : P.objType = .product → ∀ e, 0 < c₁ e}
    {hc₂ : P.objType = .product → ∀ e, 0 < c₂ e}
    {S : Finset α} (h : ∀ e ∈ S, c₁ e = c₂ e) :
    (P.withCost c₁ hc₁).objVal S = (P.withCost c₂ hc₂).objVal S := by
  cases ht : P.objType
  · simp only [CMP.objVal, CMP.withCost_objType, CMP.withCost_cost, ht, evalObj_sum]
    exact Finset.sum_congr rfl h
  · simp only [CMP.objVal, CMP.withCost_objType, CMP.withCost_cost, ht, evalObj_product]
    exact Finset.prod_congr rfl h
  · by_cases hS : S.Nonempty
    · simp only [CMP.objVal, CMP.withCost_objType, CMP.withCost_cost, ht, evalObj_bottleneck hS]
      exact Finset.sup'_congr hS rfl h
    · simp [CMP.objVal, evalObj, ht, hS]

lemma CMP.withCost_eq_of_cost_eq {α : Type u} (P : CMP α) {c₁ c₂ : α → ℝ}
    {hc₁ : P.objType = .product → ∀ e, 0 < c₁ e}
    {hc₂ : P.objType = .product → ∀ e, 0 < c₂ e}
    (h : c₁ = c₂) : P.withCost c₁ hc₁ = P.withCost c₂ hc₂ := by
  subst h
  rfl

lemma CMP.addPerturb_congr {α : Type u} (P : CMP α) {E₁ E₂ : Finset α} {v₁ v₂ : α → ℝ}
    (hv₁ : IsUpperPerturb E₁ v₁) (hv₂ : IsUpperPerturb E₂ v₂) (h : v₁ = v₂) :
    P.addPerturb hv₁ = P.addPerturb hv₂ :=
  P.withCost_eq_of_cost_eq (by subst h; rfl)

lemma CMP.subPerturb_congr {α : Type u} (P : CMP α) {E₁ E₂ : Finset α} {v₁ v₂ : α → ℝ}
    (hv₁ : P.IsLowerPerturb E₁ v₁) (hv₂ : P.IsLowerPerturb E₂ v₂) (h : v₁ = v₂) :
    P.subPerturb hv₁ = P.subPerturb hv₂ :=
  P.withCost_eq_of_cost_eq (by subst h; rfl)

lemma CMP.addPerturb_zero {α : Type u} (P : CMP α) (E : Finset α) :
    P.addPerturb (isUpperPerturb_zero E) = P := by
  cases P
  simp [CMP.addPerturb, CMP.withCost]

lemma CMP.subPerturb_zero {α : Type u} (P : CMP α) (E : Finset α) :
    P.subPerturb (P.isLowerPerturb_zero E) = P := by
  cases P
  simp [CMP.subPerturb, CMP.withCost]

lemma CMP.addSingle_zero {α : Type u} (P : CMP α) (e : α) :
    P.addSingle e le_rfl = P := by
  have h : P.addSingle e le_rfl = P.addPerturb (isUpperPerturb_zero {e}) :=
    P.addPerturb_congr _ _ (singlePerturb_zero e)
  rw [h, P.addPerturb_zero]

lemma CMP.subSingle_zero {α : Type u} (P : CMP α) (e : α) :
    P.subSingle e le_rfl (fun hprod ↦ P.cost_pos_of_product hprod e) = P := by
  have h : P.subSingle e le_rfl (fun hprod ↦ P.cost_pos_of_product hprod e) =
      P.subPerturb (P.isLowerPerturb_zero {e}) :=
    P.subPerturb_congr _ _ (singlePerturb_zero e)
  rw [h, P.subPerturb_zero]

lemma CMP.withCost_objVal_mono {α : Type u} (P : CMP α) {c₁ c₂ : α → ℝ}
    {hc₁ : P.objType = .product → ∀ e, 0 < c₁ e}
    {hc₂ : P.objType = .product → ∀ e, 0 < c₂ e}
    {S : Finset α} (hle : ∀ e ∈ S, c₁ e ≤ c₂ e) :
    (P.withCost c₁ hc₁).objVal S ≤ (P.withCost c₂ hc₂).objVal S := by
  cases ht : P.objType
  · simp only [CMP.objVal, CMP.withCost_objType, CMP.withCost_cost, ht, evalObj_sum]
    exact Finset.sum_le_sum hle
  · simp only [CMP.objVal, CMP.withCost_objType, CMP.withCost_cost, ht, evalObj_product]
    exact Finset.prod_le_prod₀ (fun e _ ↦ le_of_lt (hc₁ ht e)) hle
  · by_cases hS : S.Nonempty
    · simp only [CMP.objVal, CMP.withCost_objType, CMP.withCost_cost, ht, evalObj_bottleneck hS]
      exact Finset.sup'_le hS _ (fun e he ↦ le_trans (hle e he) (Finset.le_sup' c₂ he))
    · simp [CMP.objVal, evalObj, ht, hS]

lemma CMP.withCost_optVal_mono {α : Type u} (P : CMP α) {c₁ c₂ : α → ℝ}
    {hc₁ : P.objType = .product → ∀ e, 0 < c₁ e}
    {hc₂ : P.objType = .product → ∀ e, 0 < c₂ e}
    (hle : ∀ e, c₁ e ≤ c₂ e) :
    (P.withCost c₁ hc₁).optVal ≤ (P.withCost c₂ hc₂).optVal := by
  obtain ⟨S, hS, hEq⟩ := (P.withCost c₂ hc₂).exists_optimal
  rw [← hEq]
  exact le_trans ((P.withCost c₁ hc₁).optVal_le hS) (P.withCost_objVal_mono (fun e _ ↦ hle e))

lemma CMP.objVal_le_addPerturb {α : Type u} (P : CMP α) {E : Finset α} {v : α → ℝ}
    (hv : IsUpperPerturb E v) (S : Finset α) :
    P.objVal S ≤ (P.addPerturb hv).objVal S := by
  have hP : P = P.withCost P.cost P.cost_pos_of_product := by cases P; rfl
  conv_lhs => rw [hP]
  exact P.withCost_objVal_mono (fun e _ ↦ le_add_of_nonneg_right (isUpperPerturb_nonneg hv e))

lemma CMP.subPerturb_objVal_le {α : Type u} (P : CMP α) {E : Finset α} {v : α → ℝ}
    (hv : P.IsLowerPerturb E v) (S : Finset α) :
    (P.subPerturb hv).objVal S ≤ P.objVal S := by
  have hP : P = P.withCost P.cost P.cost_pos_of_product := by cases P; rfl
  conv_rhs => rw [hP]
  exact P.withCost_objVal_mono (fun e _ ↦ sub_le_self _ (isLowerPerturb_nonneg hv e))

lemma CMP.subPerturb_optVal_le {α : Type u} (P : CMP α) {E : Finset α} {v : α → ℝ}
    (hv : P.IsLowerPerturb E v) :
    (P.subPerturb hv).optVal ≤ P.optVal := by
  have hP : P = P.withCost P.cost P.cost_pos_of_product := by cases P; rfl
  conv_rhs => rw [hP]
  exact P.withCost_optVal_mono (fun e ↦ sub_le_self _ (isLowerPerturb_nonneg hv e))

lemma CMP.objVal_le_addSingle {α : Type u} (P : CMP α) (e : α) {a : ℝ} (ha : 0 ≤ a)
    (S : Finset α) : P.objVal S ≤ (P.addSingle e ha).objVal S := by
  rw [P.addSingle_eq_addPerturb]
  exact P.objVal_le_addPerturb _ S

lemma CMP.subSingle_optVal_le {α : Type u} (P : CMP α) (e : α) {a : ℝ}
    (ha : 0 ≤ a) (hlt : P.objType = .product → a < P.cost e) :
    (P.subSingle e ha hlt).optVal ≤ P.optVal := by
  rw [P.subSingle_eq_subPerturb]
  exact P.subPerturb_optVal_le _

lemma CMP.addSingle_objVal_mono {α : Type u} (P : CMP α) (e : α) {a₁ a₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hle : a₁ ≤ a₂) (S : Finset α) :
    (P.addSingle e ha₁).objVal S ≤ (P.addSingle e ha₂).objVal S := by
  classical
  rw [P.addSingle_eq_addPerturb, P.addSingle_eq_addPerturb,
    P.addPerturb_eq_withCost, P.addPerturb_eq_withCost]
  refine P.withCost_objVal_mono (fun x _ ↦ ?_)
  by_cases hxe : x = e
  · subst hxe; simp [hle]
  · simp [singlePerturb_ne hxe]

lemma CMP.subSingle_optVal_anti_le {α : Type u} (P : CMP α) (e : α) {a₁ a₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hlt₁ : P.objType = .product → a₁ < P.cost e)
    (hlt₂ : P.objType = .product → a₂ < P.cost e) (hle : a₁ ≤ a₂) :
    (P.subSingle e ha₂ hlt₂).optVal ≤ (P.subSingle e ha₁ hlt₁).optVal := by
  classical
  rw [P.subSingle_eq_subPerturb, P.subSingle_eq_subPerturb,
    P.subPerturb_eq_withCost, P.subPerturb_eq_withCost]
  refine P.withCost_optVal_mono (fun x ↦ ?_)
  by_cases hxe : x = e
  · subst hxe; simp only [singlePerturb_self]; linarith
  · simp [singlePerturb_ne hxe]

lemma CMP.subPerturb_optVal_anti {α : Type u} (P : CMP α) {E₁ E₂ : Finset α} {v₁ v₂ : α → ℝ}
    (hv₁ : P.IsLowerPerturb E₁ v₁) (hv₂ : P.IsLowerPerturb E₂ v₂) (hle : ∀ x, v₁ x ≤ v₂ x) :
    (P.subPerturb hv₂).optVal ≤ (P.subPerturb hv₁).optVal := by
  rw [P.subPerturb_eq_withCost, P.subPerturb_eq_withCost]
  exact P.withCost_optVal_mono (fun x ↦ by linarith [hle x])

lemma CMP.addPerturb_objVal_mono {α : Type u} (P : CMP α) {E₁ E₂ : Finset α} {v₁ v₂ : α → ℝ}
    (hv₁ : IsUpperPerturb E₁ v₁) (hv₂ : IsUpperPerturb E₂ v₂) (hle : ∀ x, v₁ x ≤ v₂ x)
    (S : Finset α) :
    (P.addPerturb hv₁).objVal S ≤ (P.addPerturb hv₂).objVal S := by
  rw [P.addPerturb_eq_withCost, P.addPerturb_eq_withCost]
  exact P.withCost_objVal_mono (fun x _ ↦ by linarith [hle x])

lemma CMP.addPerturb_objVal_of_disjoint {α : Type u} (P : CMP α) {E : Finset α} {v : α → ℝ}
    (hv : IsUpperPerturb E v) {S : Finset α} (hdisj : Disjoint E S) :
    (P.addPerturb hv).objVal S = P.objVal S := by
  have hP : P = P.withCost P.cost P.cost_pos_of_product := by cases P; rfl
  conv_rhs => rw [hP]
  refine P.withCost_congr_objVal (fun e he ↦ ?_)
  have hne : e ∉ E := Finset.disjoint_right.1 hdisj he
  rw [hv.1 e hne, add_zero]

lemma CMP.subPerturb_objVal_of_disjoint {α : Type u} (P : CMP α) {E : Finset α} {v : α → ℝ}
    (hv : P.IsLowerPerturb E v) {S : Finset α} (hdisj : Disjoint E S) :
    (P.subPerturb hv).objVal S = P.objVal S := by
  have hP : P = P.withCost P.cost P.cost_pos_of_product := by cases P; rfl
  conv_rhs => rw [hP]
  refine P.withCost_congr_objVal (fun e he ↦ ?_)
  have hne : e ∉ E := Finset.disjoint_right.1 hdisj he
  rw [hv.1 e hne, sub_zero]

lemma CMP.addSingle_objVal_of_not_mem {α : Type u} (P : CMP α) {e : α} {a : ℝ} (ha : 0 ≤ a)
    {S : Finset α} (he : e ∉ S) :
    (P.addSingle e ha).objVal S = P.objVal S :=
  P.addPerturb_objVal_of_disjoint _ (Finset.disjoint_singleton_left.2 he)

lemma CMP.subSingle_objVal_of_not_mem {α : Type u} (P : CMP α) {e : α} {a : ℝ}
    (ha : 0 ≤ a) (hlt : P.objType = .product → a < P.cost e)
    {S : Finset α} (he : e ∉ S) :
    (P.subSingle e ha hlt).objVal S = P.objVal S :=
  P.subPerturb_objVal_of_disjoint _ (Finset.disjoint_singleton_left.2 he)

/-! ### API for `setCost`, `Dplus`, `Dminus`, `ute`, `lte`, `uts`, `lts` -/

lemma CMP.setCost_empty {α : Type u} (P : CMP α) : P.setCost ∅ = ⊤ := by
  simp [CMP.setCost]

lemma CMP.setCost_le {α : Type u} (P : CMP α) {M : Set (Finset α)} {S : Finset α} (hS : S ∈ M) :
    P.setCost M ≤ (P.objVal S : EReal) :=
  biInf_le (fun T ↦ (P.objVal T : EReal)) hS

lemma CMP.le_setCost_iff {α : Type u} (P : CMP α) {M : Set (Finset α)} {x : EReal} :
    x ≤ P.setCost M ↔ ∀ S ∈ M, x ≤ (P.objVal S : EReal) := by
  simp [CMP.setCost]

lemma CMP.exists_mem_setCost_eq {α : Type u} (P : CMP α) {M : Set (Finset α)}
    (hsub : M ⊆ (P.feasible : Set (Finset α))) (hne : M.Nonempty) :
    ∃ S ∈ M, P.setCost M = (P.objVal S : EReal) := by
  classical
  have hfin : M.Finite := P.feasible.finite_toSet.subset hsub
  let F : Finset (Finset α) := hfin.toFinset
  have hFne : F.Nonempty := by
    obtain ⟨S, hS⟩ := hne
    exact ⟨S, hfin.mem_toFinset.2 hS⟩
  obtain ⟨S₀, hS₀F, hEq⟩ := Finset.exists_mem_eq_inf' hFne P.objVal
  have hS₀M : S₀ ∈ M := hfin.mem_toFinset.1 hS₀F
  refine ⟨S₀, hS₀M, le_antisymm (P.setCost_le hS₀M) ?_⟩
  rw [P.le_setCost_iff]
  intro S hS
  have hSF : S ∈ F := hfin.mem_toFinset.2 hS
  exact EReal.coe_le_coe_iff.2 (hEq ▸ Finset.inf'_le P.objVal hSF)

lemma CMP.optVal_le_setCost {α : Type u} (P : CMP α) {M : Set (Finset α)}
    (hsub : M ⊆ (P.feasible : Set (Finset α))) :
    (P.optVal : EReal) ≤ P.setCost M := by
  rw [P.le_setCost_iff]
  intro S hS
  exact EReal.coe_le_coe_iff.2 (P.optVal_le (hsub hS))

lemma CMP.Dplus_subset {α : Type u} (P : CMP α) (e : α) :
    P.Dplus e ⊆ (P.feasible : Set (Finset α)) :=
  fun _ h ↦ h.1

lemma CMP.Dminus_subset {α : Type u} (P : CMP α) (e : α) :
    P.Dminus e ⊆ (P.feasible : Set (Finset α)) :=
  fun _ h ↦ h.1

lemma CMP.mem_Dplus_iff {α : Type u} (P : CMP α) {e : α} {S : Finset α} :
    S ∈ P.Dplus e ↔ S ∈ P.feasible ∧ e ∈ S := Iff.rfl

lemma CMP.mem_Dminus_iff {α : Type u} (P : CMP α) {e : α} {S : Finset α} :
    S ∈ P.Dminus e ↔ S ∈ P.feasible ∧ e ∉ S := Iff.rfl

lemma CMP.mem_ute_iff {α : Type u} (P : CMP α) {e : α} :
    e ∈ P.ute ↔ ∃ S, P.IsOptimal S ∧ e ∈ S := Iff.rfl

lemma CMP.mem_lte_iff {α : Type u} (P : CMP α) {e : α} :
    e ∈ P.lte ↔ ∃ S, P.IsOptimal S ∧ e ∉ S := Iff.rfl

lemma CMP.mem_uts_iff {α : Type u} (P : CMP α) {E : Finset α} :
    E ∈ P.uts ↔ ∃ S, P.IsOptimal S ∧ E ⊆ S := Iff.rfl

lemma CMP.mem_lts_iff {α : Type u} (P : CMP α) {E : Finset α} :
    E ∈ P.lts ↔ ∃ S, P.IsOptimal S ∧ Disjoint E S := Iff.rfl

lemma CMP.singleton_mem_uts_iff {α : Type u} (P : CMP α) {e : α} :
    {e} ∈ P.uts ↔ e ∈ P.ute := by
  simp [CMP.uts, CMP.ute]

lemma CMP.singleton_mem_lts_iff {α : Type u} (P : CMP α) {e : α} :
    {e} ∈ P.lts ↔ e ∈ P.lte := by
  simp [CMP.lts, CMP.lte]

/-! ### Upper and Lower Tolerance Definitions (Sections 2 & 4) -/

/-- Extended single upper tolerance `u'_𝒫(e)` for arbitrary `e : α`
(Sections 2.2 and 4.1, eq. (1)). On `UTE_𝒫`, this coincides with the current single
upper tolerance `u_𝒫(e)`. -/
noncomputable def CMP.extSingleUpperTol {α : Type u} (P : CMP α) (e : α) : ℝ≥0∞ :=
  sSup { r : ℝ≥0∞ | ∃ (a : ℝ) (ha : 0 ≤ a), r = ENNReal.ofReal a ∧
    ∀ S, P.IsOptimal S → (P.addSingle e ha).IsOptimal S }

/-- Extended regular set upper tolerance `u'_𝒫(E)` for arbitrary `E : Finset α`
(Sections 2.4, 2.6, and 4.1, eq. (2)): supremum `1`-norm increase `∑_{e ∈ E} v(e)` for
which there exists a single admissible perturbation vector `v` preserving optimality of
every optimal solution `S* ∈ D*`. On `UTS_𝒫`, this coincides with `u_𝒫(E)`. -/
noncomputable def CMP.extRegSetUpperTol {α : Type u} (P : CMP α) (E : Finset α) : ℝ≥0∞ :=
  sSup { r : ℝ≥0∞ | ∃ (v : α → ℝ) (hv : IsUpperPerturb E v),
    r = ENNReal.ofReal (∑ e ∈ E, v e) ∧
    ∀ S, P.IsOptimal S → (P.addPerturb hv).IsOptimal S }

/-- Extended reverse set upper tolerance `ū'_𝒫(E)` for arbitrary `E : Finset α`
(Sections 2.4 and 4.1, eq. (3)): infimum `1`-norm increase `∑_{e ∈ E} v(e)` for which
some optimal solution `S* ∈ D*` ceases to be optimal. On `UTS_𝒫`, this coincides with
`ū_𝒫(E)`. -/
noncomputable def CMP.extRevSetUpperTol {α : Type u} (P : CMP α) (E : Finset α) : ℝ≥0∞ :=
  sInf { r : ℝ≥0∞ | ∃ (v : α → ℝ) (hv : IsUpperPerturb E v),
    r = ENNReal.ofReal (∑ e ∈ E, v e) ∧
    ∃ S, P.IsOptimal S ∧ ¬ (P.addPerturb hv).IsOptimal S }

/-- Solution-restricted regular set upper tolerance (from `[JT18]`), quantifying only over
optimal solutions `S*` containing `E`. -/
noncomputable def CMP.oldRegSetUpperTol {α : Type u} (P : CMP α) (E : Finset α) : ℝ≥0∞ :=
  sSup { r : ℝ≥0∞ | ∃ (v : α → ℝ) (hv : IsUpperPerturb E v),
    r = ENNReal.ofReal (∑ e ∈ E, v e) ∧
    ∀ S, P.IsOptimal S → E ⊆ S → (P.addPerturb hv).IsOptimal S }

/-- Solution-restricted reverse set upper tolerance (from `[JT24]`), quantifying only over
optimal solutions `S*` containing `E`. -/
noncomputable def CMP.oldRevSetUpperTol {α : Type u} (P : CMP α) (E : Finset α) : ℝ≥0∞ :=
  sInf { r : ℝ≥0∞ | ∃ (v : α → ℝ) (hv : IsUpperPerturb E v),
    r = ENNReal.ofReal (∑ e ∈ E, v e) ∧
    ∃ S, P.IsOptimal S ∧ E ⊆ S ∧ ¬ (P.addPerturb hv).IsOptimal S }

/-- Literal quantifier-swapped reading of eq. (2) (`∀ S* ∈ D*, ∃ v`), coinciding with
`extRegSetUpperTol` on `UTS_𝒫` but strictly larger outside `UTS_𝒫` in general. -/
noncomputable def CMP.altRegSetUpperTol {α : Type u} (P : CMP α) (E : Finset α) : ℝ≥0∞ :=
  sSup { r : ℝ≥0∞ | ∃ a : ℝ, 0 ≤ a ∧ r = ENNReal.ofReal a ∧
    ∀ S, P.IsOptimal S → ∃ (v : α → ℝ) (hv : IsUpperPerturb E v),
      a = ∑ e ∈ E, v e ∧ (P.addPerturb hv).IsOptimal S }

/-- Current single lower tolerance `l_𝒫(e)` (Section 2.3): supremum admissible decrease
`0 ≤ a < δ(e)` preserving optimality of all `S* ∈ D*`. -/
noncomputable def CMP.singleLowerTol {α : Type u} (P : CMP α) (e : α) : ℝ≥0∞ :=
  sSup { r : ℝ≥0∞ | ∃ (a : ℝ) (ha : 0 ≤ a)
    (hlt : P.objType = .product → a < P.cost e), r = ENNReal.ofReal a ∧
    ∀ S, P.IsOptimal S → (P.subSingle e ha hlt).IsOptimal S }

/-- Current regular set lower tolerance `l_𝒫(E)` (Section 2.5): supremum `1`-norm
admissible decrease preserving optimality of all `S* ∈ D*`. -/
noncomputable def CMP.regSetLowerTol {α : Type u} (P : CMP α) (E : Finset α) : ℝ≥0∞ :=
  sSup { r : ℝ≥0∞ | ∃ (v : α → ℝ) (hv : P.IsLowerPerturb E v),
    r = ENNReal.ofReal (∑ e ∈ E, v e) ∧
    ∀ S, P.IsOptimal S → (P.subPerturb hv).IsOptimal S }

/-- Current reverse set lower tolerance `l̄_𝒫(E)` (Section 2.5): infimum `1`-norm
admissible decrease for which some `S* ∈ D*` ceases to be optimal. -/
noncomputable def CMP.revSetLowerTol {α : Type u} (P : CMP α) (E : Finset α) : ℝ≥0∞ :=
  sInf { r : ℝ≥0∞ | ∃ (v : α → ℝ) (hv : P.IsLowerPerturb E v),
    r = ENNReal.ofReal (∑ e ∈ E, v e) ∧
    ∃ S, P.IsOptimal S ∧ ¬ (P.subPerturb hv).IsOptimal S }

/-- Solution-restricted regular set lower tolerance (from `[JT18]`), quantifying only over
optimal solutions `S*` disjoint from `E`. -/
noncomputable def CMP.oldRegSetLowerTol {α : Type u} (P : CMP α) (E : Finset α) : ℝ≥0∞ :=
  sSup { r : ℝ≥0∞ | ∃ (v : α → ℝ) (hv : P.IsLowerPerturb E v),
    r = ENNReal.ofReal (∑ e ∈ E, v e) ∧
    ∀ S, P.IsOptimal S → Disjoint E S → (P.subPerturb hv).IsOptimal S }

/-- Solution-restricted reverse set lower tolerance (from `[JT24]`), quantifying only over
optimal solutions `S*` disjoint from `E`. -/
noncomputable def CMP.oldRevSetLowerTol {α : Type u} (P : CMP α) (E : Finset α) : ℝ≥0∞ :=
  sInf { r : ℝ≥0∞ | ∃ (v : α → ℝ) (hv : P.IsLowerPerturb E v),
    r = ENNReal.ofReal (∑ e ∈ E, v e) ∧
    ∃ S, P.IsOptimal S ∧ Disjoint E S ∧ ¬ (P.subPerturb hv).IsOptimal S }

/-- New single lower tolerance `l'_𝒫(e)` for arbitrary `e : α` (Section 4.1, eq. (7)):
supremum admissible decrease `0 ≤ a < δ(e)` leaving the optimal objective value unchanged. -/
noncomputable def CMP.newSingleLowerTol {α : Type u} (P : CMP α) (e : α) : ℝ≥0∞ :=
  sSup { r : ℝ≥0∞ | ∃ (a : ℝ) (ha : 0 ≤ a)
    (hlt : P.objType = .product → a < P.cost e), r = ENNReal.ofReal a ∧
    (P.subSingle e ha hlt).optVal = P.optVal }

/-- New regular set lower tolerance `l'_𝒫(E)` for arbitrary `E : Finset α`
(Section 4.1, eq. (5)): supremum `1`-norm admissible decrease leaving the optimal objective
value unchanged. -/
noncomputable def CMP.newRegSetLowerTol {α : Type u} (P : CMP α) (E : Finset α) : ℝ≥0∞ :=
  sSup { r : ℝ≥0∞ | ∃ (v : α → ℝ) (hv : P.IsLowerPerturb E v),
    r = ENNReal.ofReal (∑ e ∈ E, v e) ∧
    (P.subPerturb hv).optVal = P.optVal }

/-- New reverse set lower tolerance `l̄'_𝒫(E)` for arbitrary `E : Finset α`
(Section 4.1, eq. (6)): infimum `1`-norm admissible decrease strictly lowering the optimal
objective value. -/
noncomputable def CMP.newRevSetLowerTol {α : Type u} (P : CMP α) (E : Finset α) : ℝ≥0∞ :=
  sInf { r : ℝ≥0∞ | ∃ (v : α → ℝ) (hv : P.IsLowerPerturb E v),
    r = ENNReal.ofReal (∑ e ∈ E, v e) ∧
    (P.subPerturb hv).optVal < P.optVal }

/-! ### Semantic Intro/Elim Lemmas for Tolerances -/

lemma CMP.le_extSingleUpperTol {α : Type u} (P : CMP α) {e : α} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ S, P.IsOptimal S → (P.addSingle e ha).IsOptimal S) :
    ENNReal.ofReal a ≤ P.extSingleUpperTol e :=
  le_sSup ⟨a, ha, rfl, h⟩

lemma CMP.extSingleUpperTol_le {α : Type u} (P : CMP α) {e : α} {b : ℝ≥0∞}
    (h : ∀ (a : ℝ) (ha : 0 ≤ a),
      (∀ S, P.IsOptimal S → (P.addSingle e ha).IsOptimal S) → ENNReal.ofReal a ≤ b) :
    P.extSingleUpperTol e ≤ b :=
  sSup_le (by rintro _ ⟨a, ha, rfl, hopt⟩; exact h a ha hopt)

lemma CMP.exists_of_lt_extSingleUpperTol {α : Type u} (P : CMP α) {e : α} {r : ℝ≥0∞}
    (hlt : r < P.extSingleUpperTol e) :
    ∃ (b : ℝ) (hb : 0 ≤ b), r < ENNReal.ofReal b ∧
      ∀ S, P.IsOptimal S → (P.addSingle e hb).IsOptimal S := by
  obtain ⟨_, ⟨b, hb, rfl, hopt⟩, hlt'⟩ := lt_sSup_iff.1 hlt
  exact ⟨b, hb, hlt', hopt⟩

lemma CMP.exists_of_lt_extRegSetUpperTol {α : Type u} (P : CMP α) {E : Finset α} {r : ℝ≥0∞}
    (hlt : r < P.extRegSetUpperTol E) :
    ∃ (v : α → ℝ) (hv : IsUpperPerturb E v), r < ENNReal.ofReal (∑ e ∈ E, v e) ∧
      ∀ S, P.IsOptimal S → (P.addPerturb hv).IsOptimal S := by
  obtain ⟨_, ⟨v, hv, rfl, hopt⟩, hlt'⟩ := lt_sSup_iff.1 hlt
  exact ⟨v, hv, hlt', hopt⟩

lemma CMP.exists_of_lt_newSingleLowerTol {α : Type u} (P : CMP α) {e : α} {r : ℝ≥0∞}
    (hlt : r < P.newSingleLowerTol e) :
    ∃ (b : ℝ) (hb : 0 ≤ b) (hblt : P.objType = .product → b < P.cost e),
      r < ENNReal.ofReal b ∧ (P.subSingle e hb hblt).optVal = P.optVal := by
  obtain ⟨_, ⟨b, hb, hblt, rfl, hopt⟩, hlt'⟩ := lt_sSup_iff.1 hlt
  exact ⟨b, hb, hblt, hlt', hopt⟩

lemma CMP.exists_of_lt_newRegSetLowerTol {α : Type u} (P : CMP α) {E : Finset α} {r : ℝ≥0∞}
    (hlt : r < P.newRegSetLowerTol E) :
    ∃ (v : α → ℝ) (hv : P.IsLowerPerturb E v), r < ENNReal.ofReal (∑ e ∈ E, v e) ∧
      (P.subPerturb hv).optVal = P.optVal := by
  obtain ⟨_, ⟨v, hv, rfl, hopt⟩, hlt'⟩ := lt_sSup_iff.1 hlt
  exact ⟨v, hv, hlt', hopt⟩

lemma CMP.le_extRegSetUpperTol {α : Type u} (P : CMP α) {E : Finset α} {v : α → ℝ}
    (hv : IsUpperPerturb E v) (h : ∀ S, P.IsOptimal S → (P.addPerturb hv).IsOptimal S) :
    ENNReal.ofReal (∑ e ∈ E, v e) ≤ P.extRegSetUpperTol E :=
  le_sSup ⟨v, hv, rfl, h⟩

lemma CMP.extRegSetUpperTol_le {α : Type u} (P : CMP α) {E : Finset α} {b : ℝ≥0∞}
    (h : ∀ (v : α → ℝ) (hv : IsUpperPerturb E v),
      (∀ S, P.IsOptimal S → (P.addPerturb hv).IsOptimal S) →
        ENNReal.ofReal (∑ e ∈ E, v e) ≤ b) :
    P.extRegSetUpperTol E ≤ b :=
  sSup_le (by rintro _ ⟨v, hv, rfl, hopt⟩; exact h v hv hopt)

lemma CMP.extRevSetUpperTol_le {α : Type u} (P : CMP α) {E : Finset α} {v : α → ℝ}
    (hv : IsUpperPerturb E v) (h : ∃ S, P.IsOptimal S ∧ ¬ (P.addPerturb hv).IsOptimal S) :
    P.extRevSetUpperTol E ≤ ENNReal.ofReal (∑ e ∈ E, v e) :=
  sInf_le ⟨v, hv, rfl, h⟩

lemma CMP.le_extRevSetUpperTol {α : Type u} (P : CMP α) {E : Finset α} {b : ℝ≥0∞}
    (h : ∀ (v : α → ℝ) (hv : IsUpperPerturb E v),
      (∃ S, P.IsOptimal S ∧ ¬ (P.addPerturb hv).IsOptimal S) →
        b ≤ ENNReal.ofReal (∑ e ∈ E, v e)) :
    b ≤ P.extRevSetUpperTol E :=
  le_sInf (by rintro _ ⟨v, hv, rfl, hnot⟩; exact h v hv hnot)

lemma CMP.le_newSingleLowerTol {α : Type u} (P : CMP α) {e : α} {a : ℝ} (ha : 0 ≤ a)
    (hlt : P.objType = .product → a < P.cost e)
    (h : (P.subSingle e ha hlt).optVal = P.optVal) :
    ENNReal.ofReal a ≤ P.newSingleLowerTol e :=
  le_sSup ⟨a, ha, hlt, rfl, h⟩

lemma CMP.newSingleLowerTol_le {α : Type u} (P : CMP α) {e : α} {b : ℝ≥0∞}
    (h : ∀ (a : ℝ) (ha : 0 ≤ a) (hlt : P.objType = .product → a < P.cost e),
      (P.subSingle e ha hlt).optVal = P.optVal → ENNReal.ofReal a ≤ b) :
    P.newSingleLowerTol e ≤ b :=
  sSup_le (by rintro _ ⟨a, ha, hlt, rfl, hopt⟩; exact h a ha hlt hopt)

lemma CMP.le_newRegSetLowerTol {α : Type u} (P : CMP α) {E : Finset α} {v : α → ℝ}
    (hv : P.IsLowerPerturb E v) (h : (P.subPerturb hv).optVal = P.optVal) :
    ENNReal.ofReal (∑ e ∈ E, v e) ≤ P.newRegSetLowerTol E :=
  le_sSup ⟨v, hv, rfl, h⟩

lemma CMP.newRegSetLowerTol_le {α : Type u} (P : CMP α) {E : Finset α} {b : ℝ≥0∞}
    (h : ∀ (v : α → ℝ) (hv : P.IsLowerPerturb E v),
      (P.subPerturb hv).optVal = P.optVal → ENNReal.ofReal (∑ e ∈ E, v e) ≤ b) :
    P.newRegSetLowerTol E ≤ b :=
  sSup_le (by rintro _ ⟨v, hv, rfl, hopt⟩; exact h v hv hopt)

lemma CMP.newRevSetLowerTol_le {α : Type u} (P : CMP α) {E : Finset α} {v : α → ℝ}
    (hv : P.IsLowerPerturb E v) (h : (P.subPerturb hv).optVal < P.optVal) :
    P.newRevSetLowerTol E ≤ ENNReal.ofReal (∑ e ∈ E, v e) :=
  sInf_le ⟨v, hv, rfl, h⟩

lemma CMP.le_newRevSetLowerTol {α : Type u} (P : CMP α) {E : Finset α} {b : ℝ≥0∞}
    (h : ∀ (v : α → ℝ) (hv : P.IsLowerPerturb E v),
      (P.subPerturb hv).optVal < P.optVal → b ≤ ENNReal.ofReal (∑ e ∈ E, v e)) :
    b ≤ P.newRevSetLowerTol E :=
  le_sInf (by rintro _ ⟨v, hv, rfl, hlt⟩; exact h v hv hlt)

lemma CMP.le_singleLowerTol {α : Type u} (P : CMP α) {e : α} {a : ℝ} (ha : 0 ≤ a)
    (hlt : P.objType = .product → a < P.cost e)
    (h : ∀ S, P.IsOptimal S → (P.subSingle e ha hlt).IsOptimal S) :
    ENNReal.ofReal a ≤ P.singleLowerTol e :=
  le_sSup ⟨a, ha, hlt, rfl, h⟩

lemma CMP.singleLowerTol_le {α : Type u} (P : CMP α) {e : α} {b : ℝ≥0∞}
    (h : ∀ (a : ℝ) (ha : 0 ≤ a) (hlt : P.objType = .product → a < P.cost e),
      (∀ S, P.IsOptimal S → (P.subSingle e ha hlt).IsOptimal S) → ENNReal.ofReal a ≤ b) :
    P.singleLowerTol e ≤ b :=
  sSup_le (by rintro _ ⟨a, ha, hlt, rfl, hopt⟩; exact h a ha hlt hopt)

lemma CMP.le_regSetLowerTol {α : Type u} (P : CMP α) {E : Finset α} {v : α → ℝ}
    (hv : P.IsLowerPerturb E v) (h : ∀ S, P.IsOptimal S → (P.subPerturb hv).IsOptimal S) :
    ENNReal.ofReal (∑ e ∈ E, v e) ≤ P.regSetLowerTol E :=
  le_sSup ⟨v, hv, rfl, h⟩

lemma CMP.regSetLowerTol_le {α : Type u} (P : CMP α) {E : Finset α} {b : ℝ≥0∞}
    (h : ∀ (v : α → ℝ) (hv : P.IsLowerPerturb E v),
      (∀ S, P.IsOptimal S → (P.subPerturb hv).IsOptimal S) →
        ENNReal.ofReal (∑ e ∈ E, v e) ≤ b) :
    P.regSetLowerTol E ≤ b :=
  sSup_le (by rintro _ ⟨v, hv, rfl, hopt⟩; exact h v hv hopt)

lemma CMP.revSetLowerTol_le {α : Type u} (P : CMP α) {E : Finset α} {v : α → ℝ}
    (hv : P.IsLowerPerturb E v) (h : ∃ S, P.IsOptimal S ∧ ¬ (P.subPerturb hv).IsOptimal S) :
    P.revSetLowerTol E ≤ ENNReal.ofReal (∑ e ∈ E, v e) :=
  sInf_le ⟨v, hv, rfl, h⟩

lemma CMP.le_revSetLowerTol {α : Type u} (P : CMP α) {E : Finset α} {b : ℝ≥0∞}
    (h : ∀ (v : α → ℝ) (hv : P.IsLowerPerturb E v),
      (∃ S, P.IsOptimal S ∧ ¬ (P.subPerturb hv).IsOptimal S) →
        b ≤ ENNReal.ofReal (∑ e ∈ E, v e)) :
    b ≤ P.revSetLowerTol E :=
  le_sInf (by rintro _ ⟨v, hv, rfl, hnot⟩; exact h v hv hnot)

lemma CMP.le_oldRegSetUpperTol {α : Type u} (P : CMP α) {E : Finset α} {v : α → ℝ}
    (hv : IsUpperPerturb E v)
    (h : ∀ S, P.IsOptimal S → E ⊆ S → (P.addPerturb hv).IsOptimal S) :
    ENNReal.ofReal (∑ e ∈ E, v e) ≤ P.oldRegSetUpperTol E :=
  le_sSup ⟨v, hv, rfl, h⟩

lemma CMP.oldRegSetUpperTol_le {α : Type u} (P : CMP α) {E : Finset α} {b : ℝ≥0∞}
    (h : ∀ (v : α → ℝ) (hv : IsUpperPerturb E v),
      (∀ S, P.IsOptimal S → E ⊆ S → (P.addPerturb hv).IsOptimal S) →
        ENNReal.ofReal (∑ e ∈ E, v e) ≤ b) :
    P.oldRegSetUpperTol E ≤ b :=
  sSup_le (by rintro _ ⟨v, hv, rfl, hopt⟩; exact h v hv hopt)

lemma CMP.oldRevSetUpperTol_le {α : Type u} (P : CMP α) {E : Finset α} {v : α → ℝ}
    (hv : IsUpperPerturb E v)
    (h : ∃ S, P.IsOptimal S ∧ E ⊆ S ∧ ¬ (P.addPerturb hv).IsOptimal S) :
    P.oldRevSetUpperTol E ≤ ENNReal.ofReal (∑ e ∈ E, v e) :=
  sInf_le ⟨v, hv, rfl, h⟩

lemma CMP.le_oldRevSetUpperTol {α : Type u} (P : CMP α) {E : Finset α} {b : ℝ≥0∞}
    (h : ∀ (v : α → ℝ) (hv : IsUpperPerturb E v),
      (∃ S, P.IsOptimal S ∧ E ⊆ S ∧ ¬ (P.addPerturb hv).IsOptimal S) →
        b ≤ ENNReal.ofReal (∑ e ∈ E, v e)) :
    b ≤ P.oldRevSetUpperTol E :=
  le_sInf (by rintro _ ⟨v, hv, rfl, hnot⟩; exact h v hv hnot)

lemma CMP.le_oldRegSetLowerTol {α : Type u} (P : CMP α) {E : Finset α} {v : α → ℝ}
    (hv : P.IsLowerPerturb E v)
    (h : ∀ S, P.IsOptimal S → Disjoint E S → (P.subPerturb hv).IsOptimal S) :
    ENNReal.ofReal (∑ e ∈ E, v e) ≤ P.oldRegSetLowerTol E :=
  le_sSup ⟨v, hv, rfl, h⟩

lemma CMP.oldRegSetLowerTol_le {α : Type u} (P : CMP α) {E : Finset α} {b : ℝ≥0∞}
    (h : ∀ (v : α → ℝ) (hv : P.IsLowerPerturb E v),
      (∀ S, P.IsOptimal S → Disjoint E S → (P.subPerturb hv).IsOptimal S) →
        ENNReal.ofReal (∑ e ∈ E, v e) ≤ b) :
    P.oldRegSetLowerTol E ≤ b :=
  sSup_le (by rintro _ ⟨v, hv, rfl, hopt⟩; exact h v hv hopt)

lemma CMP.oldRevSetLowerTol_le {α : Type u} (P : CMP α) {E : Finset α} {v : α → ℝ}
    (hv : P.IsLowerPerturb E v)
    (h : ∃ S, P.IsOptimal S ∧ Disjoint E S ∧ ¬ (P.subPerturb hv).IsOptimal S) :
    P.oldRevSetLowerTol E ≤ ENNReal.ofReal (∑ e ∈ E, v e) :=
  sInf_le ⟨v, hv, rfl, h⟩

lemma CMP.le_oldRevSetLowerTol {α : Type u} (P : CMP α) {E : Finset α} {b : ℝ≥0∞}
    (h : ∀ (v : α → ℝ) (hv : P.IsLowerPerturb E v),
      (∃ S, P.IsOptimal S ∧ Disjoint E S ∧ ¬ (P.subPerturb hv).IsOptimal S) →
        b ≤ ENNReal.ofReal (∑ e ∈ E, v e)) :
    b ≤ P.oldRevSetLowerTol E :=
  le_sInf (by rintro _ ⟨v, hv, rfl, hnot⟩; exact h v hv hnot)

lemma CMP.le_altRegSetUpperTol {α : Type u} (P : CMP α) {E : Finset α} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ S, P.IsOptimal S → ∃ (v : α → ℝ) (hv : IsUpperPerturb E v),
      a = ∑ e ∈ E, v e ∧ (P.addPerturb hv).IsOptimal S) :
    ENNReal.ofReal a ≤ P.altRegSetUpperTol E :=
  le_sSup ⟨a, ha, rfl, h⟩

lemma CMP.altRegSetUpperTol_le {α : Type u} (P : CMP α) {E : Finset α} {b : ℝ≥0∞}
    (h : ∀ a : ℝ, 0 ≤ a →
      (∀ S, P.IsOptimal S → ∃ (v : α → ℝ) (hv : IsUpperPerturb E v),
        a = ∑ e ∈ E, v e ∧ (P.addPerturb hv).IsOptimal S) → ENNReal.ofReal a ≤ b) :
    P.altRegSetUpperTol E ≤ b :=
  sSup_le (by rintro _ ⟨a, ha, rfl, hopt⟩; exact h a ha hopt)

lemma CMP.bottleneckGap_lt_iff {α : Type u} (P : CMP α) (e : α) (r : ℝ) :
    P.bottleneckGap e < (r : EReal) ↔
      ∃ S ∈ P.Dplus e, ∀ a ∈ S, a ≠ e → P.cost a < r := by
  classical
  constructor
  · intro hlt
    simp only [CMP.bottleneckGap, iInf_lt_iff] at hlt
    obtain ⟨S, hS, hsup⟩ := hlt
    refine ⟨S, hS, fun a ha hne ↦ ?_⟩
    have hmem : a ∈ (S : Set α) \ {e} := ⟨ha, hne⟩
    exact EReal.coe_lt_coe_iff.1 (lt_of_le_of_lt (le_biSup (fun x ↦ (P.cost x : EReal)) hmem) hsup)
  · rintro ⟨S, hS, hlt⟩
    simp only [CMP.bottleneckGap, iInf_lt_iff]
    refine ⟨S, hS, ?_⟩
    by_cases hne : (S.erase e).Nonempty
    · obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_mem_eq_sup' hne P.cost
      have hle : (⨆ a ∈ (S : Set α) \ {e}, (P.cost a : EReal)) ≤ (P.cost a₀ : EReal) := by
        refine iSup₂_le (fun a ha ↦ ?_)
        have ha' : a ∈ S.erase e := Finset.mem_erase.2 ⟨ha.2, ha.1⟩
        exact EReal.coe_le_coe_iff.2 (hmax ▸ Finset.le_sup' P.cost ha')
      exact lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.2
        (hlt a₀ (Finset.mem_of_mem_erase ha₀) (Finset.ne_of_mem_erase ha₀)))
    · have hempty : ((S : Set α) \ {e}) = ∅ := by
        ext a
        simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and, not_not]
        intro ha
        by_contra hne'
        exact hne ⟨a, Finset.mem_erase.2 ⟨hne', ha⟩⟩
      rw [hempty]
      simp [EReal.bot_lt_coe]

end Papers.arxiv_2402_14542
