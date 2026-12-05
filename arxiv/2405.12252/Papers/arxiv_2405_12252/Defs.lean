module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Canh V. Pham, "Enhanced Deterministic
   Approximation Algorithm for Non-monotone Submodular Maximization under Knapsack Constraint
   with Linear Query Complexity", arXiv:2405.12252, https://arxiv.org/abs/2405.12252. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Submodular Maximization under a Knapsack Constraint: Definitions and Helpers

This module formalizes Section 2 (`Preliminaries`, `main.tex:188-201`) of Canh V. Pham,
*Enhanced Deterministic Approximation Algorithm for Non-monotone Submodular Maximization under
Knapsack Constraint with Linear Query Complexity* (`arXiv:2405.12252`), building directly on the
canonical upstream submodular set-function API in `CslibFrontier.Algorithms.Lean.Submodular.Basic`
(`IsSubmodular`, `marginalGain`, `modularSum`).

## Main definitions

* `Papers.arxiv_2405_12252.SMKInstance`: an instance `(V, f, c, B)` of the Submodular
  Maximization under Knapsack (`SMK`) problem (`main.tex:195-198`) with a ground set `V`, a
  non-negative normalized submodular objective `f : Finset α → ℝ`, positive element costs
  `c : α → ℝ` satisfying `c e ≤ B` on `V`, and a positive budget `B > 0`.
* `Papers.arxiv_2405_12252.IsFeasible`: feasibility predicate `S ⊆ V ∧ modularSum c S ≤ B`.
* `Papers.arxiv_2405_12252.IsOptimal`: optimality predicate for a feasible subset `O`.
* `Papers.arxiv_2405_12252.listMarginalSum`: telescoping sum of sequential marginal gains along
  an ordered insertion list.
* `Papers.arxiv_2405_12252.beforeSet`: prefix of elements appearing strictly before `e` in a list.

## Main results

* `le_union_add_union_of_disjoint`: `f O ≤ f (O ∪ A) + f (O ∪ B)` for disjoint `A, B` and
  non-negative submodular `f`.
* `union_le_add`, `insert_le_add_singleton`: subadditivity `f (A ∪ B) ≤ f A + f B` and
  `f (insert r A) ≤ f A + f {r}` for non-negative submodular `f`.
* `sub_le_of_disjoint`: `f (A ∪ B) - f A ≤ f B` for disjoint `A, B` with `f ∅ = 0`.
* `modularSum_union_of_disjoint`, `modularSum_sdiff_le_of_le`, `modularSum_le_of_subset`:
  modular cost-sum identities and monotonicity bounds.
* `listMarginalSum_eq_sub`: exact telescoping identity for `listMarginalSum`.
* `sum_marginalGain_beforeSet_subset_le`: bounding a subset sum of prefix marginal gains by
  `f L.toFinset`.
-/

public section

open Cslib.Algorithms.Lean.Submodular

namespace Papers.arxiv_2405_12252

/-! ## SMK problem definition (Section 2, Definition 1) -/

/-- An instance `(V, f, c, B)` of the Submodular Maximization under Knapsack (`SMK`) problem
(`main.tex:190-198`): a finite ground set `V`, a non-negative normalized submodular set function
`f : Finset α → ℝ`, positive element costs `c : α → ℝ` bounded above by the budget on `V`, and a
positive knapsack budget `B > 0`. -/
@[ext]
structure SMKInstance (α : Type*) [DecidableEq α] where
  /-- Finite ground set `V`. -/
  V : Finset α
  /-- Non-negative, normalized, not necessarily monotone submodular set function `f`. -/
  f : Finset α → ℝ
  /-- Modular element cost function `c`. -/
  c : α → ℝ
  /-- Knapsack budget `B`. -/
  B : ℝ
  /-- Submodularity of `f` (`main.tex:190-193`). -/
  submodular : IsSubmodular f
  /-- Non-negativity of `f` (`main.tex:198`). -/
  nonneg : ∀ S : Finset α, 0 ≤ f S
  /-- Normalization `f ∅ = 0` (`main.tex:198`). -/
  normalized : f ∅ = 0
  /-- Positivity of the knapsack budget `B > 0` (`main.tex:194-196`). -/
  budget_pos : 0 < B
  /-- Positivity of item costs on the ground set (`main.tex:194`). -/
  cost_pos : ∀ e ∈ V, 0 < c e
  /-- Every item in `V` fits individually within the budget (`main.tex:194`). -/
  cost_le_budget : ∀ e ∈ V, c e ≤ B

/-- A subset `S : Finset α` is **feasible** for an `SMK` instance with ground set `V`, cost
function `c`, and budget `B` if `S ⊆ V` and `c(S) = ∑ e ∈ S, c e ≤ B` (`main.tex:195-197`). -/
def IsFeasible {α : Type*} (V : Finset α) (c : α → ℝ) (B : ℝ) (S : Finset α) : Prop :=
  S ⊆ V ∧ modularSum c S ≤ B

/-- A subset `O : Finset α` is **optimal** for an `SMK` instance `(V, f, c, B)` if it is feasible
and maximizes `f` over all feasible subsets (`main.tex:195-201`). -/
def IsOptimal {α : Type*} (V : Finset α) (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ)
    (O : Finset α) : Prop :=
  IsFeasible V c B O ∧ ∀ S : Finset α, IsFeasible V c B S → f S ≤ f O

/-- An element `r ∈ O` is a **maximum-cost element** of `O` (`main.tex:201`,
`r = argmax_{o ∈ O} c(o)`). -/
def IsMaxCostElem {α : Type*} (c : α → ℝ) (O : Finset α) (r : α) : Prop :=
  r ∈ O ∧ ∀ o ∈ O, c o ≤ c r

/-- Characterization of `IsFeasible`. -/
theorem isFeasible_iff {α : Type*} {V : Finset α} {c : α → ℝ} {B : ℝ} {S : Finset α} :
    IsFeasible V c B S ↔ S ⊆ V ∧ modularSum c S ≤ B :=
  Iff.rfl

/-- Characterization of `IsOptimal`. -/
theorem isOptimal_iff {α : Type*} {V : Finset α} {f : Finset α → ℝ} {c : α → ℝ} {B : ℝ}
    {O : Finset α} :
    IsOptimal V f c B O ↔ IsFeasible V c B O ∧ ∀ S : Finset α, IsFeasible V c B S → f S ≤ f O :=
  Iff.rfl

/-- Characterization of `IsMaxCostElem`. -/
theorem isMaxCostElem_iff {α : Type*} {c : α → ℝ} {O : Finset α} {r : α} :
    IsMaxCostElem c O r ↔ r ∈ O ∧ ∀ o ∈ O, c o ≤ c r :=
  Iff.rfl

/-- Constructor for `IsFeasible`. -/
theorem IsFeasible.mk {α : Type*} {V : Finset α} {c : α → ℝ} {B : ℝ} {S : Finset α}
    (hsub : S ⊆ V) (hcost : modularSum c S ≤ B) : IsFeasible V c B S :=
  ⟨hsub, hcost⟩

/-- A feasible set is contained in the ground set `V`. -/
theorem IsFeasible.subset {α : Type*} {V : Finset α} {c : α → ℝ} {B : ℝ} {S : Finset α}
    (h : IsFeasible V c B S) : S ⊆ V :=
  h.1

/-- A feasible set has modular cost at most the budget `B`. -/
theorem IsFeasible.cost_le {α : Type*} {V : Finset α} {c : α → ℝ} {B : ℝ} {S : Finset α}
    (h : IsFeasible V c B S) : modularSum c S ≤ B :=
  h.2

/-- Constructor for `IsOptimal`. -/
theorem IsOptimal.mk {α : Type*} {V : Finset α} {f : Finset α → ℝ} {c : α → ℝ} {B : ℝ}
    {O : Finset α} (hfeas : IsFeasible V c B O)
    (hmax : ∀ S : Finset α, IsFeasible V c B S → f S ≤ f O) : IsOptimal V f c B O :=
  ⟨hfeas, hmax⟩

/-- An optimal solution is feasible. -/
theorem IsOptimal.feasible {α : Type*} {V : Finset α} {f : Finset α → ℝ} {c : α → ℝ} {B : ℝ}
    {O : Finset α} (h : IsOptimal V f c B O) : IsFeasible V c B O :=
  h.1

/-- An optimal solution maximizes `f` over all feasible sets. -/
theorem IsOptimal.le_of_feasible {α : Type*} {V : Finset α} {f : Finset α → ℝ} {c : α → ℝ} {B : ℝ}
    {O : Finset α} (h : IsOptimal V f c B O) {S : Finset α} (hS : IsFeasible V c B S) :
    f S ≤ f O :=
  h.2 S hS

/-- Constructor for `IsMaxCostElem`. -/
theorem IsMaxCostElem.mk {α : Type*} {c : α → ℝ} {O : Finset α} {r : α}
    (hmem : r ∈ O) (hmax : ∀ o ∈ O, c o ≤ c r) : IsMaxCostElem c O r :=
  ⟨hmem, hmax⟩

/-- A maximum-cost element of `O` belongs to `O`. -/
theorem IsMaxCostElem.mem {α : Type*} {c : α → ℝ} {O : Finset α} {r : α}
    (h : IsMaxCostElem c O r) : r ∈ O :=
  h.1

/-- A maximum-cost element of `O` has cost at least that of every element of `O`. -/
theorem IsMaxCostElem.cost_le {α : Type*} {c : α → ℝ} {O : Finset α} {r : α}
    (h : IsMaxCostElem c O r) {o : α} (ho : o ∈ O) : c o ≤ c r :=
  h.2 o ho

/-- The empty set is always feasible when `0 ≤ B`. -/
theorem isFeasible_empty {α : Type*} (V : Finset α) (c : α → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    IsFeasible V c B ∅ :=
  ⟨Finset.empty_subset V, by simp [modularSum, hB]⟩

/-- Every singleton `{e}` with `e ∈ V` and `c e ≤ B` is feasible. -/
theorem isFeasible_singleton {α : Type*} {V : Finset α} {c : α → ℝ} {B : ℝ}
    {e : α} (he : e ∈ V) (hce : c e ≤ B) :
    IsFeasible V c B {e} :=
  ⟨Finset.singleton_subset_iff.mpr he, by simpa [modularSum] using hce⟩

/-- Every finite `SMKInstance` admits an optimal solution `O`. -/
theorem SMKInstance.exists_optimal {α : Type*} [DecidableEq α] (I : SMKInstance α) :
    ∃ O : Finset α, IsOptimal I.V I.f I.c I.B O := by
  let feas : Finset (Finset α) := I.V.powerset.filter (fun S => modularSum I.c S ≤ I.B)
  have hne : feas.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    simp [modularSum, I.budget_pos.le]
  obtain ⟨O, hO_mem, hO_max⟩ := Finset.exists_max_image feas I.f hne
  obtain ⟨hO_pow, hO_cost⟩ := Finset.mem_filter.mp hO_mem
  refine ⟨O, ⟨Finset.mem_powerset.mp hO_pow, hO_cost⟩, fun S hS => ?_⟩
  exact hO_max S (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS.1, hS.2⟩)

/-- Every nonempty finite set `O` admits a maximum-cost element `r ∈ O`. -/
theorem exists_isMaxCostElem {α : Type*} (c : α → ℝ) {O : Finset α} (hO : O.Nonempty) :
    ∃ r : α, IsMaxCostElem c O r :=
  Finset.exists_max_image O c hO

/-! ## Core non-monotone submodular inequalities -/

section SubmodularHelpers

variable {α : Type*} [DecidableEq α] {f : Finset α → ℝ}

/-- For non-negative submodular `f` and disjoint sets `A, B`,
`f O ≤ f (O ∪ A) + f (O ∪ B)`. -/
theorem le_union_add_union_of_disjoint (hf : IsSubmodular f) (hnonneg : ∀ S, 0 ≤ f S)
    (O A B : Finset α) (hdisj : Disjoint A B) :
    f O ≤ f (O ∪ A) + f (O ∪ B) := by
  have hinter : (O ∪ A) ∩ (O ∪ B) = O := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hx | hxA, hx | hxB⟩
      · exact hx
      · exact hx
      · exact hx
      · exact (Finset.disjoint_left.mp hdisj hxA hxB).elim
    · intro hx
      exact ⟨Or.inl hx, Or.inl hx⟩
  have hsub := hf (O ∪ A) (O ∪ B)
  rw [hinter] at hsub
  linarith [hnonneg ((O ∪ A) ∪ (O ∪ B))]

/-- For non-negative submodular `f`, `f (A ∪ B) ≤ f A + f B`. -/
theorem union_le_add (hf : IsSubmodular f) (hnonneg : ∀ S, 0 ≤ f S) (A B : Finset α) :
    f (A ∪ B) ≤ f A + f B := by
  linarith [hf A B, hnonneg (A ∩ B)]

/-- For non-negative submodular `f`, `f (insert r A) ≤ f A + f {r}`. -/
theorem insert_le_add_singleton (hf : IsSubmodular f) (hnonneg : ∀ S, 0 ≤ f S)
    (r : α) (A : Finset α) :
    f (insert r A) ≤ f A + f {r} := by
  simpa [Finset.union_singleton] using union_le_add hf hnonneg A {r}

/-- For submodular `f` with `f ∅ = 0` and disjoint `A, B`, `f (A ∪ B) - f A ≤ f B`. -/
theorem sub_le_of_disjoint (hf : IsSubmodular f) (h0 : f ∅ = 0)
    {A B : Finset α} (hdisj : Disjoint A B) :
    f (A ∪ B) - f A ≤ f B := by
  have hsub := hf A B
  rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, h0, add_zero] at hsub
  linarith

/-- For submodular `f` with `f ∅ = 0`, the marginal gain of inserting `r` into `A` is at most
`f {r}` (whether or not `r ∈ A`, using `0 ≤ f {r}`). -/
theorem marginalGain_le_singleton (hf : IsSubmodular f) (hnonneg : ∀ S, 0 ≤ f S) (h0 : f ∅ = 0)
    (A : Finset α) (r : α) :
    marginalGain f A r ≤ f {r} := by
  by_cases hr : r ∈ A
  · rw [marginalGain_of_mem hr]
    exact hnonneg {r}
  · have h := hf.marginalGain_le r (Finset.empty_subset A) hr
    rwa [marginalGain_empty_of_map_empty h0] at h

/-- Modular cost is strictly additive on disjoint sets. -/
theorem modularSum_union_of_disjoint (c : α → ℝ) {A B : Finset α} (hdisj : Disjoint A B) :
    modularSum c (A ∪ B) = modularSum c A + modularSum c B :=
  Finset.sum_union hdisj

/-- Modular cost satisfies `c(A \ B) - c(B \ A) = c(A) - c(B)`. -/
theorem modularSum_sdiff_sub_sdiff (c : α → ℝ) (A B : Finset α) :
    modularSum c (A \ B) - modularSum c (B \ A) = modularSum c A - modularSum c B := by
  have hA : modularSum c (A \ B) + modularSum c (A ∩ B) = modularSum c A := by
    have h := Finset.sum_sdiff (f := c) (Finset.inter_subset_left (s₁ := A) (s₂ := B))
    simpa [modularSum, Finset.sdiff_inter_self_left] using h
  have hB : modularSum c (B \ A) + modularSum c (A ∩ B) = modularSum c B := by
    have h := Finset.sum_sdiff (f := c) (Finset.inter_subset_right (s₁ := A) (s₂ := B))
    simpa [modularSum, Finset.sdiff_inter_self_right] using h
  linarith

/-- If `c(A) ≥ c(B)`, then `c(A \ B) ≥ c(B \ A)`. -/
theorem modularSum_sdiff_le_of_le (c : α → ℝ) {A B : Finset α}
    (h : modularSum c B ≤ modularSum c A) :
    modularSum c (B \ A) ≤ modularSum c (A \ B) := by
  linarith [modularSum_sdiff_sub_sdiff c A B]

omit [DecidableEq α] in
/-- Monotonicity of `modularSum` under inclusion when costs are non-negative on the larger set. -/
theorem modularSum_le_of_subset {c : α → ℝ} {A B : Finset α} (hAB : A ⊆ B)
    (hc : ∀ e ∈ B, 0 ≤ c e) :
    modularSum c A ≤ modularSum c B :=
  Finset.sum_le_sum_of_subset_of_nonneg hAB fun e he _ => hc e he

end SubmodularHelpers

/-! ## Sequential marginal gains and prefix helpers along insertion lists -/

section ListPrefixes

variable {α : Type*} [DecidableEq α]

/-- Telescoping sum of sequential marginal gains when inserting the elements of `L` one by one
starting from `base`. -/
def listMarginalSum (f : Finset α → ℝ) : Finset α → List α → ℝ
  | _, [] => 0
  | base, a :: as => marginalGain f base a + listMarginalSum f (insert a base) as

@[simp]
theorem listMarginalSum_nil (f : Finset α → ℝ) (base : Finset α) :
    listMarginalSum f base [] = 0 := by
  rfl

@[simp]
theorem listMarginalSum_cons (f : Finset α → ℝ) (base : Finset α) (a : α) (as : List α) :
    listMarginalSum f base (a :: as) =
      marginalGain f base a + listMarginalSum f (insert a base) as := by
  rfl

/-- Exact telescoping identity: `listMarginalSum f base L = f (base ∪ L.toFinset) - f base`. -/
theorem listMarginalSum_eq_sub (f : Finset α → ℝ) (base : Finset α) (L : List α) :
    listMarginalSum f base L = f (base ∪ L.toFinset) - f base := by
  induction L generalizing base with
  | nil => simp
  | cons a as ih =>
    rw [listMarginalSum_cons, ih (insert a base), marginalGain]
    have hU : insert a base ∪ as.toFinset = base ∪ (a :: as).toFinset := by
      ext x
      simp
    rw [hU]
    ring

/-- Splitting `listMarginalSum` across list concatenation. -/
theorem listMarginalSum_append (f : Finset α → ℝ) (base : Finset α) (L₁ L₂ : List α) :
    listMarginalSum f base (L₁ ++ L₂) =
      listMarginalSum f base L₁ + listMarginalSum f (base ∪ L₁.toFinset) L₂ := by
  rw [listMarginalSum_eq_sub, listMarginalSum_eq_sub, listMarginalSum_eq_sub,
    List.toFinset_append, ← Finset.union_assoc]
  ring

/-- The set of elements appearing strictly before the first occurrence of `e` in `L`. -/
def beforeSet (L : List α) (e : α) : Finset α :=
  (L.takeWhile (· != e)).toFinset

@[simp]
theorem beforeSet_nil (e : α) : beforeSet ([] : List α) e = ∅ := by
  rfl

theorem beforeSet_cons_eq (a : α) (as : List α) :
    beforeSet (a :: as) a = ∅ := by
  simp [beforeSet]

theorem beforeSet_cons_ne {a e : α} (h : a ≠ e) (as : List α) :
    beforeSet (a :: as) e = insert a (beforeSet as e) := by
  have hb : (a != e) = true := bne_iff_ne.mpr h
  simp [beforeSet, hb]

omit [DecidableEq α] in
private theorem mem_takeWhile_spec {p : α → Bool} {L : List α} {x : α} (h : x ∈ L.takeWhile p) :
    x ∈ L ∧ p x = true := by
  induction L with
  | nil => simp at h
  | cons a as ih =>
    by_cases ha : p a = true
    · simp only [List.takeWhile_cons, ha, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | h'
      · exact ⟨List.mem_cons_self, ha⟩
      · obtain ⟨hm, hp⟩ := ih h'
        exact ⟨List.mem_cons_of_mem a hm, hp⟩
    · simp [ha] at h

theorem beforeSet_subset (L : List α) (e : α) :
    beforeSet L e ⊆ L.toFinset := by
  intro x hx
  exact List.mem_toFinset.mpr (mem_takeWhile_spec (List.mem_toFinset.mp hx)).1

theorem notMem_beforeSet (L : List α) (e : α) :
    e ∉ beforeSet L e := by
  intro h
  have hp := (mem_takeWhile_spec (List.mem_toFinset.mp h)).2
  simp at hp

theorem beforeSet_append_left {L₁ L₂ : List α} {e : α} (he : e ∈ L₁) :
    beforeSet (L₁ ++ L₂) e = beforeSet L₁ e := by
  induction L₁ with
  | nil => simp at he
  | cons a as ih =>
    by_cases hae : a = e
    · subst hae
      simp [beforeSet]
    · simp only [List.cons_append, beforeSet_cons_ne hae]
      have he' : e ∈ as := (List.mem_cons.mp he).resolve_left (Ne.symm hae)
      rw [ih he']

theorem beforeSet_append_right {L₁ L₂ : List α} {e : α} (he : e ∉ L₁) :
    beforeSet (L₁ ++ L₂) e = L₁.toFinset ∪ beforeSet L₂ e := by
  induction L₁ with
  | nil => simp [beforeSet]
  | cons a as ih =>
    have hae : a ≠ e := fun h => he (h ▸ List.mem_cons_self)
    have he' : e ∉ as := fun h => he (List.mem_cons_of_mem a h)
    simp only [List.cons_append, beforeSet_cons_ne hae, ih he', List.toFinset_cons,
      Finset.insert_union]

theorem beforeSet_take_eq {L : List α} {k : ℕ} {e : α} (he : e ∈ L.take k) :
    beforeSet (L.take k) e = beforeSet L e := by
  conv_rhs => rw [← List.take_append_drop k L]
  exact (beforeSet_append_left he).symm

/-- `beforeSet L e` equals `(L.takeWhile (· != e)).toFinset`. -/
theorem beforeSet_eq_toFinset_takeWhile (L : List α) (e : α) :
    beforeSet L e = (L.takeWhile (· != e)).toFinset := by
  rfl

/-- On a `Nodup` list `L` with `Disjoint base L.toFinset`, the sum over `L.toFinset` of
`marginalGain f (base ∪ beforeSet L e) e` equals `listMarginalSum f base L`. -/
theorem sum_marginalGain_beforeSet_eq_listMarginalSum
    (f : Finset α → ℝ) (base : Finset α) {L : List α} (hnd : L.Nodup) :
    ∑ e ∈ L.toFinset, marginalGain f (base ∪ beforeSet L e) e = listMarginalSum f base L := by
  induction L generalizing base with
  | nil => simp
  | cons a as ih =>
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using ha), beforeSet_cons_eq,
      Finset.union_empty, listMarginalSum_cons]
    congr 1
    have hcongr : ∑ e ∈ as.toFinset, marginalGain f (base ∪ beforeSet (a :: as) e) e =
        ∑ e ∈ as.toFinset, marginalGain f (insert a base ∪ beforeSet as e) e := by
      refine Finset.sum_congr rfl fun e he => ?_
      have hae : a ≠ e := fun h => ha (h ▸ List.mem_toFinset.mp he)
      rw [beforeSet_cons_ne hae, Finset.union_insert, Finset.insert_union]
    rw [hcongr, ih (insert a base) hnd']

/-- Exact telescoping sum over `L.toFinset` for a `Nodup` list `L` with `f ∅ = 0`. -/
theorem sum_marginalGain_beforeSet_eq (f : Finset α → ℝ) (h0 : f ∅ = 0)
    {L : List α} (hnd : L.Nodup) :
    ∑ e ∈ L.toFinset, marginalGain f (beforeSet L e) e = f L.toFinset := by
  have h := sum_marginalGain_beforeSet_eq_listMarginalSum f ∅ hnd
  simp only [Finset.empty_union] at h
  rw [h, listMarginalSum_eq_sub, Finset.empty_union, h0, sub_zero]

/-- If every insertion in a `Nodup` list `L` has non-negative marginal gain, then for any subset
`S ⊆ L.toFinset`, `∑ e ∈ S, marginalGain f (beforeSet L e) e ≤ f L.toFinset`. -/
theorem sum_marginalGain_beforeSet_subset_le (f : Finset α → ℝ) (h0 : f ∅ = 0)
    {L : List α} (hnd : L.Nodup)
    (hgain : ∀ e ∈ L, 0 ≤ marginalGain f (beforeSet L e) e)
    {S : Finset α} (hS : S ⊆ L.toFinset) :
    ∑ e ∈ S, marginalGain f (beforeSet L e) e ≤ f L.toFinset := by
  rw [← sum_marginalGain_beforeSet_eq f h0 hnd]
  exact Finset.sum_le_sum_of_subset_of_nonneg hS fun e he _ =>
    hgain e (List.mem_toFinset.mp he)

/-- If every insertion in a `Nodup` list `L` has non-negative marginal gain, then `f` is monotone
along prefixes of `L`: `k ≤ m → f (L.take k).toFinset ≤ f (L.take m).toFinset`. -/
theorem prefix_value_mono (f : Finset α → ℝ)
    {L : List α} (hnd : L.Nodup)
    (hgain : ∀ e ∈ L, 0 ≤ marginalGain f (beforeSet L e) e)
    {k m : ℕ} (hkm : k ≤ m) :
    f (L.take k).toFinset ≤ f (L.take m).toFinset := by
  have hsplit : L.take m = L.take k ++ (L.drop k).take (m - k) := by
    have := List.take_add (l := L) (i := k) (j := m - k)
    rwa [Nat.add_sub_of_le hkm] at this
  have hsub_eq : f (L.take m).toFinset - f (L.take k).toFinset =
      ∑ e ∈ ((L.drop k).take (m - k)).toFinset,
        marginalGain f ((L.take k).toFinset ∪ beforeSet ((L.drop k).take (m - k)) e) e := by
    have hnd_m : (L.take m).Nodup := hnd.take
    rw [hsplit] at hnd_m
    have hnd2 : ((L.drop k).take (m - k)).Nodup := (List.nodup_append.mp hnd_m).2.1
    rw [sum_marginalGain_beforeSet_eq_listMarginalSum f _ hnd2, listMarginalSum_eq_sub,
      ← List.toFinset_append, ← hsplit]
  have hnonneg : 0 ≤ ∑ e ∈ ((L.drop k).take (m - k)).toFinset,
      marginalGain f ((L.take k).toFinset ∪ beforeSet ((L.drop k).take (m - k)) e) e := by
    refine Finset.sum_nonneg fun e he => ?_
    have he_mem : e ∈ (L.drop k).take (m - k) := List.mem_toFinset.mp he
    have he_m : e ∈ L.take m := hsplit ▸ List.mem_append_right _ he_mem
    have hnd_m : (L.take m).Nodup := hnd.take
    rw [hsplit] at hnd_m
    have he_not_k : e ∉ L.take k := fun hk => (List.nodup_append.mp hnd_m).2.2 e hk e he_mem rfl
    have hbef : (L.take k).toFinset ∪ beforeSet ((L.drop k).take (m - k)) e = beforeSet L e := by
      rw [← beforeSet_append_right he_not_k, ← hsplit, beforeSet_take_eq he_m]
    rw [hbef]
    exact hgain e (List.mem_of_mem_take he_m)
  linarith

/-- In particular, for any prefix `L.take k` of a `Nodup` list `L` with non-negative sequential
marginal gains, `f (L.take k).toFinset ≤ f L.toFinset`. -/
theorem prefix_value_le_full (f : Finset α → ℝ)
    {L : List α} (hnd : L.Nodup)
    (hgain : ∀ e ∈ L, 0 ≤ marginalGain f (beforeSet L e) e) (k : ℕ) :
    f (L.take k).toFinset ≤ f L.toFinset := by
  have h := prefix_value_mono f hnd hgain (Nat.le_max_left k L.length)
  rwa [List.take_of_length_le (Nat.le_max_right k L.length)] at h

end ListPrefixes

end Papers.arxiv_2405_12252
