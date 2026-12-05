module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palash Dey, Ashlesha Hota, Sudeshna Kolay,
   Sipra Singh, "Knapsack with Vertex Cover, Set Cover, and Hitting Set", arXiv:2406.01057,
   https://arxiv.org/abs/2406.01057, DOI: https://doi.org/10.1016/j.tcs.2026.116321. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Nice
public import Papers.arxiv_2406_01057.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parameterized Dynamic Programming over Nice Tree Decompositions

Formalization of Theorem `\label{vckparameterzied}`, Corollary `\label{thm:vckp-tree-algo}`, and
the shared nice-tree infrastructure of Section 5 of Dey, Hota, Kolay,
and Singh, *Knapsack with Vertex Cover, Set Cover, and Hitting Set* (`arXiv:2406.01057`).

Sibling modules formalize the remaining Section 5 results:
* `Papers.arxiv_2406_01057.ParameterizedBudgetDP` (Corollary `\label{tree-pseudo-poly}`);
* `Papers.arxiv_2406_01057.ParameterizedMinDP` (Theorem `\label{minvckparameterzied}`);
* `Papers.arxiv_2406_01057.ParameterizedMinimalDP` (Theorem `\label{fptminimal}`).

## Main definitions

* `optMax`, `optMin`, `optAdd`, `sufMin`: option-valued DP combinators and suffix minima.
* `IsOptMax`, `IsOptMin`: exact optimality specification predicates for option-valued DP tables.
* `SubtreeValid`, `IsSubgraphVC`: local validity and edge-coverage invariant on nice trees.
* `vckWeightTable`, `vckValueTable`, `vckDPSolve`, `vckDPOps`: dual DP for `\vcknapsack`.

## Main results

* `vckDPSolve_eq_true_iff`, `vckDPOps_le`, `vck_treewidth_algorithm`:
  Theorem `\label{vckparameterzied}`.
* `vck_tree_algorithm`: Corollary `\label{thm:vckp-tree-algo}`.
* `join_table_all_pairs_card`: witness showing two undominated DP tables of size `min{s, d} + 1`
  produce `(min{s, d} + 1)^2` join pairs.
-/

public section

namespace Papers.arxiv_2406_01057

open SimpleGraph SimpleGraph.NiceTree

/-! ### Section 1: Option Combinators and Exact Optimality Specifications -/

/-- Pointwise maximum on `Option ℕ` with `none` representing `-∞` (infeasible). -/
@[expose] def optMax : Option ℕ → Option ℕ → Option ℕ
  | none, b => b
  | a, none => a
  | some a, some b => some (max a b)

/-- Pointwise minimum on `Option ℕ` with `none` representing `+∞` (infeasible). -/
@[expose] def optMin : Option ℕ → Option ℕ → Option ℕ
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

/-- Addition on `Option ℕ`, returning `none` if either operand is `none`. -/
@[expose] def optAdd : Option ℕ → Option ℕ → Option ℕ
  | some a, some b => some (a + b)
  | _, _ => none

instance instCommutativeOptMax : Std.Commutative optMax where
  comm a b := by cases a <;> cases b <;> simp [optMax, max_comm]

instance instAssociativeOptMax : Std.Associative optMax where
  assoc a b c := by cases a <;> cases b <;> cases c <;> simp [optMax, max_assoc]

instance instCommutativeOptMin : Std.Commutative optMin where
  comm a b := by cases a <;> cases b <;> simp [optMin, min_comm]

instance instAssociativeOptMin : Std.Associative optMin where
  assoc a b c := by cases a <;> cases b <;> cases c <;> simp [optMin, min_assoc]

/-- Suffix minimum helper `sufMinAux d f r = min_{d - r ≤ j ≤ d} f j`. -/
@[expose] def sufMinAux (d : ℕ) (f : Fin (d + 1) → Option ℕ) : ℕ → Option ℕ
  | 0 => f ⟨d, Nat.lt_succ_self d⟩
  | r + 1 =>
    if _ : r + 1 ≤ d then
      optMin (f ⟨d - (r + 1), by omega⟩) (sufMinAux d f r)
    else
      sufMinAux d f r

/-- Suffix minimum at index `k : Fin (d + 1)` (`min_{j ≥ k} f j`). -/
@[expose] def sufMin (d : ℕ) (f : Fin (d + 1) → Option ℕ) (k : Fin (d + 1)) : Option ℕ :=
  sufMinAux d f (d - k.1)

/-- Exact specification that `o : Option ℕ` equals the maximum of `{x | P x}` (`none` iff empty). -/
@[expose] def IsOptMax (P : ℕ → Prop) : Option ℕ → Prop
  | none => ∀ x, ¬P x
  | some m => P m ∧ ∀ x, P x → x ≤ m

/-- Exact specification that `o : Option ℕ` equals the minimum of `{x | P x}` (`none` iff empty). -/
@[expose] def IsOptMin (P : ℕ → Prop) : Option ℕ → Prop
  | none => ∀ x, ¬P x
  | some m => P m ∧ ∀ x, P x → m ≤ x

/-- Transfer `IsOptMax` along a pointwise predicate equivalence. -/
theorem IsOptMax.congr {P Q : ℕ → Prop} {o : Option ℕ} (h : IsOptMax P o) (heq : ∀ x, P x ↔ Q x) :
    IsOptMax Q o := by
  cases o with
  | none => exact fun x hx ↦ h x ((heq x).mpr hx)
  | some m => exact ⟨(heq m).mp h.1, fun x hx ↦ h.2 x ((heq x).mpr hx)⟩

/-- Transfer `IsOptMin` along a pointwise predicate equivalence. -/
theorem IsOptMin.congr {P Q : ℕ → Prop} {o : Option ℕ} (h : IsOptMin P o) (heq : ∀ x, P x ↔ Q x) :
    IsOptMin Q o := by
  cases o with
  | none => exact fun x hx ↦ h x ((heq x).mpr hx)
  | some m => exact ⟨(heq m).mp h.1, fun x hx ↦ h.2 x ((heq x).mpr hx)⟩

/-- `none` satisfies `IsOptMax` for the empty predicate. -/
theorem isOptMax_false : IsOptMax (fun _ ↦ False) none := fun _ h ↦ h

/-- `none` satisfies `IsOptMin` for the empty predicate. -/
theorem isOptMin_false : IsOptMin (fun _ ↦ False) none := fun _ h ↦ h

/-- `some a` satisfies `IsOptMax` for `(· = a)`. -/
theorem isOptMax_singleton (a : ℕ) : IsOptMax (· = a) (some a) := ⟨rfl, fun _ hx ↦ hx.le⟩

/-- `some a` satisfies `IsOptMin` for `(· = a)`. -/
theorem isOptMin_singleton (a : ℕ) : IsOptMin (· = a) (some a) := ⟨rfl, fun _ hx ↦ hx.ge⟩

/-- `optMax` realizes the union of two `IsOptMax` specifications. -/
theorem IsOptMax.optMax {P₁ P₂ : ℕ → Prop} {o₁ o₂ : Option ℕ}
    (h₁ : IsOptMax P₁ o₁) (h₂ : IsOptMax P₂ o₂) :
    IsOptMax (fun x ↦ P₁ x ∨ P₂ x) (optMax o₁ o₂) := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => exact fun x hx ↦ hx.elim (h₁ x) (h₂ x)
    | some b => exact ⟨Or.inr h₂.1, fun x hx ↦ hx.elim (fun h ↦ (h₁ x h).elim) (h₂.2 x)⟩
  | some a =>
    cases o₂ with
    | none => exact ⟨Or.inl h₁.1, fun x hx ↦ hx.elim (h₁.2 x) (fun h ↦ (h₂ x h).elim)⟩
    | some b =>
      refine ⟨?_, fun x hx ↦ ?_⟩
      · rcases le_total a b with hab | hba
        · rw [max_eq_right hab]; exact Or.inr h₂.1
        · rw [max_eq_left hba]; exact Or.inl h₁.1
      · rcases hx with hx | hx
        · exact (h₁.2 x hx).trans (le_max_left a b)
        · exact (h₂.2 x hx).trans (le_max_right a b)

/-- `optMin` realizes the union of two `IsOptMin` specifications. -/
theorem IsOptMin.optMin {P₁ P₂ : ℕ → Prop} {o₁ o₂ : Option ℕ}
    (h₁ : IsOptMin P₁ o₁) (h₂ : IsOptMin P₂ o₂) :
    IsOptMin (fun x ↦ P₁ x ∨ P₂ x) (optMin o₁ o₂) := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => exact fun x hx ↦ hx.elim (h₁ x) (h₂ x)
    | some b => exact ⟨Or.inr h₂.1, fun x hx ↦ hx.elim (fun h ↦ (h₁ x h).elim) (h₂.2 x)⟩
  | some a =>
    cases o₂ with
    | none => exact ⟨Or.inl h₁.1, fun x hx ↦ hx.elim (h₁.2 x) (fun h ↦ (h₂ x h).elim)⟩
    | some b =>
      refine ⟨?_, fun x hx ↦ ?_⟩
      · rcases le_total a b with hab | hba
        · rw [min_eq_left hab]; exact Or.inl h₁.1
        · rw [min_eq_right hba]; exact Or.inr h₂.1
      · rcases hx with hx | hx
        · exact (min_le_left a b).trans (h₁.2 x hx)
        · exact (min_le_right a b).trans (h₂.2 x hx)

/-- Shifting an `IsOptMax` table by `+ c` via `Option.map`. -/
theorem IsOptMax.map_add {P : ℕ → Prop} {o : Option ℕ} (h : IsOptMax P o) (c : ℕ) :
    IsOptMax (fun x ↦ ∃ y, P y ∧ x = y + c) (o.map (· + c)) := by
  cases o with
  | none => rintro x ⟨y, hy, _⟩; exact h y hy
  | some m =>
    exact ⟨⟨m, h.1, rfl⟩, fun x ⟨y, hy, hxy⟩ ↦ hxy ▸ Nat.add_le_add_right (h.2 y hy) c⟩

/-- Shifting an `IsOptMin` table by `+ c` via `Option.map`. -/
theorem IsOptMin.map_add {P : ℕ → Prop} {o : Option ℕ} (h : IsOptMin P o) (c : ℕ) :
    IsOptMin (fun x ↦ ∃ y, P y ∧ x = y + c) (o.map (· + c)) := by
  cases o with
  | none => rintro x ⟨y, hy, _⟩; exact h y hy
  | some m =>
    exact ⟨⟨m, h.1, rfl⟩, fun x ⟨y, hy, hxy⟩ ↦ hxy ▸ Nat.add_le_add_right (h.2 y hy) c⟩

/-- Adding two `IsOptMax` values via `optAdd`. -/
theorem IsOptMax.optAdd {P₁ P₂ : ℕ → Prop} {o₁ o₂ : Option ℕ}
    (h₁ : IsOptMax P₁ o₁) (h₂ : IsOptMax P₂ o₂) :
    IsOptMax (fun x ↦ ∃ a b, P₁ a ∧ P₂ b ∧ x = a + b) (optAdd o₁ o₂) := by
  cases o₁ with
  | none => rintro x ⟨a, _, ha, _, _⟩; exact h₁ a ha
  | some m₁ =>
    cases o₂ with
    | none => rintro x ⟨_, b, _, hb, _⟩; exact h₂ b hb
    | some m₂ =>
      exact ⟨⟨m₁, m₂, h₁.1, h₂.1, rfl⟩,
        fun x ⟨a, b, ha, hb, hx⟩ ↦ hx ▸ Nat.add_le_add (h₁.2 a ha) (h₂.2 b hb)⟩

/-- Adding two `IsOptMin` values via `optAdd`. -/
theorem IsOptMin.optAdd {P₁ P₂ : ℕ → Prop} {o₁ o₂ : Option ℕ}
    (h₁ : IsOptMin P₁ o₁) (h₂ : IsOptMin P₂ o₂) :
    IsOptMin (fun x ↦ ∃ a b, P₁ a ∧ P₂ b ∧ x = a + b) (optAdd o₁ o₂) := by
  cases o₁ with
  | none => rintro x ⟨a, _, ha, _, _⟩; exact h₁ a ha
  | some m₁ =>
    cases o₂ with
    | none => rintro x ⟨_, b, _, hb, _⟩; exact h₂ b hb
    | some m₂ =>
      exact ⟨⟨m₁, m₂, h₁.1, h₂.1, rfl⟩,
        fun x ⟨a, b, ha, hb, hx⟩ ↦ hx ▸ Nat.add_le_add (h₁.2 a ha) (h₂.2 b hb)⟩

/-- Folding `optMax` over `Fin k` realizes the existential over `i : Fin k`. -/
theorem isOptMax_foldl_fin {k : ℕ} (f : Fin k → Option ℕ) (P : Fin k → ℕ → Prop)
    (hf : ∀ i, IsOptMax (P i) (f i)) :
    IsOptMax (fun x ↦ ∃ i, P i x) (Fin.foldl k (fun acc i ↦ optMax acc (f i)) none) := by
  induction k with
  | zero => exact fun _ ⟨i, _⟩ ↦ Fin.elim0 i
  | succ k ih =>
    rw [Fin.foldl_succ_last]
    have hprev := ih (fun i ↦ f i.castSucc) (fun i ↦ P i.castSucc) (fun i ↦ hf i.castSucc)
    exact (hprev.optMax (hf (Fin.last k))).congr fun x ↦
      ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨i.castSucc, hi⟩) (fun h ↦ ⟨Fin.last k, h⟩),
        fun ⟨i, hi⟩ ↦ Fin.lastCases (motive := fun i ↦ P i x →
          (∃ j : Fin k, P j.castSucc x) ∨ P (Fin.last k) x)
          Or.inr (fun j h ↦ Or.inl ⟨j, h⟩) i hi⟩

/-- Folding `optMin` over `Fin k` realizes the existential over `i : Fin k`. -/
theorem isOptMin_foldl_fin {k : ℕ} (f : Fin k → Option ℕ) (P : Fin k → ℕ → Prop)
    (hf : ∀ i, IsOptMin (P i) (f i)) :
    IsOptMin (fun x ↦ ∃ i, P i x) (Fin.foldl k (fun acc i ↦ optMin acc (f i)) none) := by
  induction k with
  | zero => exact fun _ ⟨i, _⟩ ↦ Fin.elim0 i
  | succ k ih =>
    rw [Fin.foldl_succ_last]
    have hprev := ih (fun i ↦ f i.castSucc) (fun i ↦ P i.castSucc) (fun i ↦ hf i.castSucc)
    exact (hprev.optMin (hf (Fin.last k))).congr fun x ↦
      ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨i.castSucc, hi⟩) (fun h ↦ ⟨Fin.last k, h⟩),
        fun ⟨i, hi⟩ ↦ Fin.lastCases (motive := fun i ↦ P i x →
          (∃ j : Fin k, P j.castSucc x) ∨ P (Fin.last k) x)
          Or.inr (fun j h ↦ Or.inl ⟨j, h⟩) i hi⟩

/-- Folding `optMax` over a `Finset α` realizes the existential over `a ∈ s`. -/
theorem isOptMax_finset_fold {α : Type*} (s : Finset α)
    (f : α → Option ℕ) (P : α → ℕ → Prop) (hf : ∀ a ∈ s, IsOptMax (P a) (f a)) :
    IsOptMax (fun x ↦ ∃ a ∈ s, P a x) (s.fold optMax none f) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ ⟨_, h, _⟩ ↦ Finset.notMem_empty _ h
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    exact (h1.optMax h2).congr fun x ↦ by
      simp only [Finset.mem_insert, exists_eq_or_imp]

/-- Folding `optMin` over a `Finset α` realizes the existential over `a ∈ s`. -/
theorem isOptMin_finset_fold {α : Type*} (s : Finset α)
    (f : α → Option ℕ) (P : α → ℕ → Prop) (hf : ∀ a ∈ s, IsOptMin (P a) (f a)) :
    IsOptMin (fun x ↦ ∃ a ∈ s, P a x) (s.fold optMin none f) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ ⟨_, h, _⟩ ↦ Finset.notMem_empty _ h
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    exact (h1.optMin h2).congr fun x ↦ by
      simp only [Finset.mem_insert, exists_eq_or_imp]

/-- Exact specification of `sufMin`: minimum over all indices `j ≥ k`. -/
theorem isOptMin_sufMin {d : ℕ} (f : Fin (d + 1) → Option ℕ) (P : Fin (d + 1) → ℕ → Prop)
    (hf : ∀ i, IsOptMin (P i) (f i)) (k : Fin (d + 1)) :
    IsOptMin (fun x ↦ ∃ j : Fin (d + 1), k.1 ≤ j.1 ∧ P j x) (sufMin d f k) := by
  have haux : ∀ r ≤ d, IsOptMin (fun x ↦ ∃ j : Fin (d + 1), d - r ≤ j.1 ∧ P j x)
      (sufMinAux d f r) := by
    intro r hr
    induction r with
    | zero =>
      simpa [sufMinAux] using (hf ⟨d, Nat.lt_succ_self d⟩).congr fun x ↦
        ⟨fun h ↦ ⟨⟨d, Nat.lt_succ_self d⟩, le_rfl, h⟩, fun ⟨j, hj, hxj⟩ ↦ by
          have : j = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by have := j.2; dsimp only; omega)
          exact this ▸ hxj⟩
    | succ r ih =>
      simp only [sufMinAux, hr, ↓reduceDIte]
      refine ((hf ⟨d - (r + 1), by omega⟩).optMin (ih (by omega))).congr fun x ↦ ?_
      constructor
      · rintro (h | ⟨j, hj, hxj⟩)
        · exact ⟨⟨d - (r + 1), by omega⟩, le_rfl, h⟩
        · exact ⟨j, by omega, hxj⟩
      · rintro ⟨j, hj, hxj⟩
        by_cases hEq : j.1 = d - (r + 1)
        · have : j = ⟨d - (r + 1), by omega⟩ := Fin.ext hEq
          exact Or.inl (this ▸ hxj)
        · right; exact ⟨j, by omega, hxj⟩
  simpa [sufMin, Nat.sub_sub_self (Nat.le_of_lt_succ k.2)] using
    haux (d - k.1) (Nat.sub_le d k.1)

/-- Checking `≥ d` against an `IsOptMax` table. -/
theorem isOptMax_ge_iff {P : ℕ → Prop} {o : Option ℕ} (h : IsOptMax P o) (d : ℕ) :
    (∃ x, P x ∧ d ≤ x) ↔ ∃ val, o = some val ∧ d ≤ val := by
  cases o with
  | none =>
    simp only [reduceCtorEq, false_and, exists_false, iff_false, not_exists, not_and]
    exact fun x hx _ ↦ h x hx
  | some m =>
    simp only [Option.some.injEq, exists_eq_left']
    exact ⟨fun ⟨x, hx, hdx⟩ ↦ hdx.trans (h.2 x hx), fun hdm ↦ ⟨m, h.1, hdm⟩⟩

/-- Checking `≤ s` against an `IsOptMin` table. -/
theorem isOptMin_le_iff {P : ℕ → Prop} {o : Option ℕ} (h : IsOptMin P o) (s : ℕ) :
    (∃ x, P x ∧ x ≤ s) ↔ ∃ val, o = some val ∧ val ≤ s := by
  cases o with
  | none =>
    simp only [reduceCtorEq, false_and, exists_false, iff_false, not_exists, not_and]
    exact fun x hx _ ↦ h x hx
  | some m =>
    simp only [Option.some.injEq, exists_eq_left']
    exact ⟨fun ⟨x, hx, hxs⟩ ↦ (h.2 x hx).trans hxs, fun hms ↦ ⟨m, h.1, hms⟩⟩

/-! ### Section 2: Nice-Tree Subtree Validity and Edge Separation -/

section NiceTreeSeparation

variable {V : Type*} [DecidableEq V]

/-- Subgraph vertex cover predicate on `W ⊆ V`: `U` covers every edge of `G` with both endpoints
in `W`. -/
@[expose] def IsSubgraphVC (G : SimpleGraph V) (W U : Finset V) : Prop :=
  U ⊆ W ∧ ∀ u ∈ W, ∀ v ∈ W, G.Adj u v → u ∈ U ∨ v ∈ U

/-- Local validity together with internal edge coverage on a nice tree `T`. Every subtree of a
`NiceTreeDecomposition` satisfies `SubtreeValid`. -/
@[expose] def SubtreeValid (G : SimpleGraph V) (T : NiceTree V) : Prop :=
  T.LocalValid ∧ ∀ ⦃u v : V⦄, G.Adj u v → u ∈ T.subtreeVerts → v ∈ T.subtreeVerts →
    T.CoversFinset {u, v}

private lemma pair_sub_of_mem {S : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    ({x, y} : Finset V) ⊆ S :=
  Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy)

/-- Every `NiceTreeDecomposition` satisfies `SubtreeValid`. -/
theorem subtreeValid_of_niceTree {G : SimpleGraph V} (N : G.NiceTreeDecomposition) :
    SubtreeValid G N.tree :=
  ⟨N.localValid, fun _ _ huv _ _ ↦ N.exists_adj_mem_bag huv⟩

/-- At an `introduce v child` node of a `SubtreeValid` tree, `v` has no edges into
`child.subtreeVerts \ child.bag`, and `child` is also `SubtreeValid`. -/
theorem SubtreeValid.introduce_elim {G : SimpleGraph V} {v : V} {child : NiceTree V}
    (h : SubtreeValid G (NiceTree.introduce v child)) :
    v ∉ child.subtreeVerts ∧
      (∀ u ∈ child.subtreeVerts, G.Adj v u → u ∈ child.bag) ∧
      SubtreeValid G child := by
  obtain ⟨⟨hv, hloc⟩, hedge⟩ := h
  refine ⟨hv, fun u hu huv ↦ ?_, hloc, fun x y hxy hx hy ↦ ?_⟩
  · rcases hedge huv (Finset.mem_insert_self v _) (Finset.mem_insert_of_mem hu) with hp | hcov
    · exact (Finset.mem_insert.mp (hp (by simp))).resolve_left huv.ne.symm
    · exact absurd (coversFinset_subset_subtreeVerts hcov (by simp)) hv
  · rcases hedge hxy (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy) with hp | hcov
    · refine coversFinset_of_subset_bag fun z hz ↦ ?_
      exact (Finset.mem_insert.mp (hp hz)).resolve_left fun hzv ↦
        hv (hzv ▸ pair_sub_of_mem hx hy hz)
    · exact hcov

/-- At a `forget v child` node of a `SubtreeValid` tree, `child` is also `SubtreeValid`. -/
theorem SubtreeValid.forget_elim {G : SimpleGraph V} {v : V} {child : NiceTree V}
    (h : SubtreeValid G (NiceTree.forget v child)) :
    v ∈ child.bag ∧ SubtreeValid G child := by
  obtain ⟨⟨hv, hloc⟩, hedge⟩ := h
  exact ⟨hv, hloc, fun x y hxy hx hy ↦
    (hedge hxy hx hy).elim
      (fun hp ↦ coversFinset_of_subset_bag (hp.trans (Finset.erase_subset v _))) id⟩

/-- At a `join left right` node of a `SubtreeValid` tree, no edge crosses between the forgotten
subtrees `left.subtreeVerts \ left.bag` and `right.subtreeVerts \ right.bag`, and both children
are `SubtreeValid`. -/
theorem SubtreeValid.join_elim {G : SimpleGraph V} {left right : NiceTree V}
    (h : SubtreeValid G (NiceTree.join left right)) :
    left.bag = right.bag ∧
      Disjoint (left.subtreeVerts \ left.bag) right.subtreeVerts ∧
      (∀ u ∈ left.subtreeVerts \ left.bag, ∀ v ∈ right.subtreeVerts \ right.bag, ¬G.Adj u v) ∧
      SubtreeValid G left ∧ SubtreeValid G right := by
  obtain ⟨⟨hbag, hdisj, hlocL, hlocR⟩, hedge⟩ := h
  have hdisjR := disjoint_join_right hbag hdisj
  have hno_cross :
      ∀ u ∈ left.subtreeVerts \ left.bag, ∀ v ∈ right.subtreeVerts \ right.bag, ¬G.Adj u v := by
    intro u hu v hv huv
    have huL := (Finset.mem_sdiff.mp hu).1
    have huB := (Finset.mem_sdiff.mp hu).2
    have hvR := (Finset.mem_sdiff.mp hv).1
    rcases hedge huv (Finset.mem_union_left _ huL) (Finset.mem_union_right _ hvR) with
      hp | hcovL | hcovR
    · exact huB (hp (by simp))
    · exact Finset.disjoint_left.mp hdisjR hv (coversFinset_subset_subtreeVerts hcovL (by simp))
    · exact Finset.disjoint_left.mp hdisj hu (coversFinset_subset_subtreeVerts hcovR (by simp))
  have hcov_branch : ∀ {A B : NiceTree V} {K : Finset V},
      Disjoint (A.subtreeVerts \ A.bag) B.subtreeVerts → K ⊆ A.subtreeVerts →
      (K ⊆ A.bag ∨ A.CoversFinset K ∨ B.CoversFinset K) → A.CoversFinset K := by
    intro A B K hd hA hcov
    rcases hcov with hp | hL | hR
    · exact coversFinset_of_subset_bag hp
    · exact hL
    · exact coversFinset_of_subset_bag fun x hx ↦ by_contra fun hxB ↦
        Finset.disjoint_left.mp hd (Finset.mem_sdiff.mpr ⟨hA hx, hxB⟩)
          (coversFinset_subset_subtreeVerts hR hx)
  refine ⟨hbag, hdisj, hno_cross, ⟨hlocL, fun x y hxy hx hy ↦ hcov_branch hdisj
    (pair_sub_of_mem hx hy) (hedge hxy (Finset.mem_union_left _ hx) (Finset.mem_union_left _ hy))⟩,
    ⟨hlocR, fun x y hxy hx hy ↦ hcov_branch hdisjR (pair_sub_of_mem hx hy)
      ((hedge hxy (Finset.mem_union_right _ hx) (Finset.mem_union_right _ hy)).imp
        (hbag ▸ ·) Or.symm)⟩⟩

/-- Disjointness of forgotten vertex sets at a join node. -/
theorem disjoint_sdiff_join {left right : NiceTree V}
    (hdisj : Disjoint (left.subtreeVerts \ left.bag) right.subtreeVerts) :
    Disjoint (left.subtreeVerts \ left.bag) (right.subtreeVerts \ right.bag) :=
  hdisj.mono_right Finset.sdiff_subset

private lemma subtreeVerts_sdiff_bag_join {left right : NiceTree V} (hbag : left.bag = right.bag) :
    (left.subtreeVerts ∪ right.subtreeVerts) \ left.bag =
      (left.subtreeVerts \ left.bag) ∪ (right.subtreeVerts \ right.bag) := by
  rw [Finset.union_sdiff_distrib, hbag]

/-- At an `introduce v child` node (`v ∉ child.subtreeVerts`), the forgotten vertices are
unchanged. -/
theorem subtreeVerts_sdiff_bag_introduce {v : V} {child : NiceTree V}
    (hv : v ∉ child.subtreeVerts) :
    (insert v child.subtreeVerts) \ (insert v child.bag) = child.subtreeVerts \ child.bag := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hnot⟩
    · exact (hnot (Or.inl rfl)).elim
    · exact ⟨hx, fun h ↦ hnot (Or.inr h)⟩
  · rintro ⟨hx, hnot⟩
    exact ⟨Or.inr hx, fun h ↦ h.elim (fun hxv ↦ hv (hxv ▸ hx)) hnot⟩

/-- Decompose a subgraph vertex cover at `introduce v child`. -/
theorem isSubgraphVC_introduce_iff {G : SimpleGraph V} {v : V} {child : NiceTree V}
    (hv : v ∉ child.subtreeVerts) (hsep : ∀ u ∈ child.subtreeVerts, G.Adj v u → u ∈ child.bag)
    {U : Finset V} :
    IsSubgraphVC G (insert v child.subtreeVerts) U ↔
      IsSubgraphVC G child.subtreeVerts (U.erase v) ∧
        (v ∈ U ∨ ∀ u ∈ child.bag, G.Adj v u → u ∈ U) := by
  have hsub_iff : U.erase v ⊆ child.subtreeVerts ↔ U ⊆ insert v child.subtreeVerts := by
    constructor
    · intro h x hx
      by_cases hxv : x = v
      · subst hxv; exact Finset.mem_insert_self x _
      · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨hxv, hx⟩))
    · intro h x hx
      obtain ⟨hxv, hxU⟩ := Finset.mem_erase.mp hx
      exact (Finset.mem_insert.mp (h hxU)).resolve_left hxv
  constructor
  · rintro ⟨hU, hcov⟩
    refine ⟨⟨hsub_iff.mpr hU, fun x hx y hy hxy ↦ ?_⟩, ?_⟩
    · have hxv : x ≠ v := fun h ↦ hv (h ▸ hx)
      have hyv : y ≠ v := fun h ↦ hv (h ▸ hy)
      exact (hcov x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy).imp
        (fun h ↦ Finset.mem_erase.mpr ⟨hxv, h⟩) (fun h ↦ Finset.mem_erase.mpr ⟨hyv, h⟩)
    · by_cases hvU : v ∈ U
      · exact Or.inl hvU
      · refine Or.inr fun u hu hvu ↦ ?_
        exact (hcov v (Finset.mem_insert_self v _) u
          (Finset.mem_insert_of_mem (child.bag_subset_subtreeVerts hu)) hvu).resolve_left hvU
  · rintro ⟨⟨hU', hcov'⟩, hv_or⟩
    refine ⟨hsub_iff.mp hU', fun x hx y hy hxy ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx' <;>
      rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact (hxy.ne rfl).elim
    · rcases hv_or with hvU | hall
      · exact Or.inl hvU
      · exact Or.inr (hall y (hsep y hy' hxy) hxy)
    · rcases hv_or with hvU | hall
      · exact Or.inr hvU
      · exact Or.inl (hall x (hsep x hx' hxy.symm) hxy.symm)
    · exact (hcov' x hx' y hy' hxy).imp Finset.mem_of_mem_erase Finset.mem_of_mem_erase

/-- Restriction of a subgraph vertex cover to either branch of a join node. -/
theorem isSubgraphVC_join_mp {G : SimpleGraph V} {left right : NiceTree V} {U : Finset V}
    (h : IsSubgraphVC G (left.subtreeVerts ∪ right.subtreeVerts) U) :
    IsSubgraphVC G left.subtreeVerts (U ∩ left.subtreeVerts) ∧
      IsSubgraphVC G right.subtreeVerts (U ∩ right.subtreeVerts) := by
  refine ⟨⟨Finset.inter_subset_right, fun x hx y hy hxy ↦ ?_⟩,
      ⟨Finset.inter_subset_right, fun x hx y hy hxy ↦ ?_⟩⟩
  · exact (h.2 x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy) hxy).imp
      (fun hm ↦ Finset.mem_inter.mpr ⟨hm, hx⟩) (fun hm ↦ Finset.mem_inter.mpr ⟨hm, hy⟩)
  · exact (h.2 x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy) hxy).imp
      (fun hm ↦ Finset.mem_inter.mpr ⟨hm, hx⟩) (fun hm ↦ Finset.mem_inter.mpr ⟨hm, hy⟩)

/-- Gluing two subgraph vertex covers across a join node. -/
theorem isSubgraphVC_join_union {G : SimpleGraph V} {left right : NiceTree V}
    (hbag : left.bag = right.bag)
    (hno : ∀ u ∈ left.subtreeVerts \ left.bag, ∀ v ∈ right.subtreeVerts \ right.bag, ¬G.Adj u v)
    {U₁ U₂ : Finset V} (h₁ : IsSubgraphVC G left.subtreeVerts U₁)
    (h₂ : IsSubgraphVC G right.subtreeVerts U₂) :
    IsSubgraphVC G (left.subtreeVerts ∪ right.subtreeVerts) (U₁ ∪ U₂) := by
  refine ⟨Finset.union_subset_union h₁.1 h₂.1, fun x hx y hy hxy ↦ ?_⟩
  rcases Finset.mem_union.mp hx with hxL | hxR <;> rcases Finset.mem_union.mp hy with hyL | hyR
  · exact (h₁.2 x hxL y hyL hxy).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
  · by_cases hxB : x ∈ left.bag
    · exact (h₂.2 x (right.bag_subset_subtreeVerts (hbag ▸ hxB)) y hyR hxy).imp
        (Finset.mem_union_right _) (Finset.mem_union_right _)
    · by_cases hyB : y ∈ right.bag
      · exact (h₁.2 x hxL y (left.bag_subset_subtreeVerts (hbag.symm ▸ hyB)) hxy).imp
          (Finset.mem_union_left _) (Finset.mem_union_left _)
      · exact (hno x (Finset.mem_sdiff.mpr ⟨hxL, hxB⟩) y (Finset.mem_sdiff.mpr ⟨hyR, hyB⟩) hxy).elim
  · by_cases hxB : x ∈ right.bag
    · exact (h₁.2 x (left.bag_subset_subtreeVerts (hbag.symm ▸ hxB)) y hyL hxy).imp
        (Finset.mem_union_left _) (Finset.mem_union_left _)
    · by_cases hyB : y ∈ left.bag
      · exact (h₂.2 x hxR y (right.bag_subset_subtreeVerts (hbag ▸ hyB)) hxy).imp
          (Finset.mem_union_right _) (Finset.mem_union_right _)
      · exact (hno y (Finset.mem_sdiff.mpr ⟨hyL, hyB⟩) x (Finset.mem_sdiff.mpr ⟨hxR, hxB⟩)
          hxy.symm).elim
  · exact (h₂.2 x hxR y hyR hxy).imp (Finset.mem_union_right _) (Finset.mem_union_right _)

/-- Split `U` at a join node when `U ∩ L` and `U ∩ R` agree on the shared bag. -/
theorem join_inter_bag_eq {left right : NiceTree V} (hbag : left.bag = right.bag)
    (hdisj : Disjoint (left.subtreeVerts \ left.bag) right.subtreeVerts)
    {U₁ U₂ : Finset V} (h₁ : U₁ ⊆ left.subtreeVerts) (h₂ : U₂ ⊆ right.subtreeVerts)
    (hagree : U₁ ∩ left.bag = U₂ ∩ right.bag) :
    (U₁ ∪ U₂) ∩ left.bag = U₁ ∩ left.bag ∧
      (U₁ ∪ U₂) \ left.bag = (U₁ \ left.bag) ∪ (U₂ \ right.bag) ∧
      Disjoint (U₁ \ left.bag) (U₂ \ right.bag) := by
  have hdisjU : Disjoint (U₁ \ left.bag) (U₂ \ right.bag) :=
    (disjoint_sdiff_join hdisj).mono (Finset.sdiff_subset_sdiff h₁ le_rfl)
      (Finset.sdiff_subset_sdiff h₂ le_rfl)
  refine ⟨?_, ?_, hdisjU⟩
  · rw [Finset.union_inter_distrib_right, hbag, ← hagree, ← hbag, Finset.union_idempotent]
  · rw [Finset.union_sdiff_distrib, hbag]

/-- At the root of a `NiceTreeDecomposition` (`bag = ∅`, `subtreeVerts = univ`),
`IsSubgraphVC G N.tree.subtreeVerts U` coincides with `G.IsVertexCover (U : Set V)`. -/
theorem isSubgraphVC_root_iff {G : SimpleGraph V} (N : G.NiceTreeDecomposition)
    {U : Finset V} :
    IsSubgraphVC G N.tree.subtreeVerts U ↔ G.IsVertexCover (U : Set V) :=
  ⟨fun h u v huv ↦ h.2 u (N.exists_mem_bag u) v (N.exists_mem_bag v) huv,
    fun h ↦ ⟨fun v _ ↦ N.exists_mem_bag v, fun _ _ _ _ huv ↦ h huv⟩⟩

end NiceTreeSeparation

/-! ### Section 3: Theorem `\label{vckparameterzied}` & Corollary `\label{thm:vckp-tree-algo}` -/

section VCKnapsackDP

variable {V : Type*} [DecidableEq V]

/-- Weight-indexed DP table for `\vcknapsack` over a `NiceTree`: `vckWeightTable G w α s T S b`
stores the maximum value of `U \ T.bag` over all subgraph vertex covers `U` of `G_T` with
`U ∩ T.bag = S` and `∑ u ∈ U \ T.bag, w u = b`. -/
@[expose] def vckWeightTable (G : SimpleGraph V) [DecidableRel G.Adj] (w α : V → ℕ) (s : ℕ) :
    NiceTree V → Finset V → Fin (s + 1) → Option ℕ
  | .leaf, S, b => if S = ∅ ∧ b.1 = 0 then some 0 else none
  | .introduce v child, S, b =>
    let childTbl := vckWeightTable G w α s child
    if v ∈ S ∨ ∀ u ∈ child.bag, G.Adj v u → u ∈ S then childTbl (S.erase v) b else none
  | .forget v child, S, b =>
    let childTbl := vckWeightTable G w α s child
    let b0 := childTbl S b
    let b1 :=
      if h : w v ≤ b.1 then
        (childTbl (insert v S) ⟨b.1 - w v, by omega⟩).map (· + α v)
      else none
    optMax b0 b1
  | .join left right, S, b =>
    let tblL := vckWeightTable G w α s left S
    let tblR := vckWeightTable G w α s right S
    Fin.foldl (b.1 + 1)
      (fun acc (i : Fin (b.1 + 1)) ↦
        optMax acc (optAdd (tblL ⟨i.1, by omega⟩) (tblR ⟨b.1 - i.1, by omega⟩)))
      none

/-- Value-indexed DP table for `\vcknapsack` over a `NiceTree`: `vckValueTable G w α d T S c`
stores the minimum weight of `U \ T.bag` over all subgraph vertex covers `U` of `G_T` with
`U ∩ T.bag = S` and `min d (∑ u ∈ U \ T.bag, α u) = c`. -/
@[expose] def vckValueTable (G : SimpleGraph V) [DecidableRel G.Adj] (w α : V → ℕ) (d : ℕ) :
    NiceTree V → Finset V → Fin (d + 1) → Option ℕ
  | .leaf, S, c => if S = ∅ ∧ c.1 = 0 then some 0 else none
  | .introduce v child, S, c =>
    let childTbl := vckValueTable G w α d child
    if v ∈ S ∨ ∀ u ∈ child.bag, G.Adj v u → u ∈ S then childTbl (S.erase v) c else none
  | .forget v child, S, c =>
    let childTbl := vckValueTable G w α d child
    let b0 := childTbl S c
    let b1 :=
      if c.1 < d then
        if h : α v ≤ c.1 then
          (childTbl (insert v S) ⟨c.1 - α v, by omega⟩).map (· + w v)
        else none
      else
        (sufMin d (childTbl (insert v S)) ⟨d - α v, by omega⟩).map (· + w v)
    optMin b0 b1
  | .join left right, S, c =>
    let tblL := vckValueTable G w α d left S
    let tblR := vckValueTable G w α d right S
    if c.1 < d then
      Fin.foldl (c.1 + 1)
        (fun acc (i : Fin (c.1 + 1)) ↦
          optMin acc (optAdd (tblL ⟨i.1, by omega⟩) (tblR ⟨c.1 - i.1, by omega⟩)))
        none
    else
      let sufR := sufMin d tblR
      Fin.foldl (d + 1)
        (fun acc (i : Fin (d + 1)) ↦
          optMin acc (optAdd (tblL i) (sufR ⟨d - i.1, by omega⟩)))
        none

/-- Exact specification of `vckWeightTable`. -/
theorem vckWeightTable_spec {G : SimpleGraph V} [DecidableRel G.Adj] (w α : V → ℕ) (s : ℕ)
    {T : NiceTree V} (hT : SubtreeValid G T) :
    ∀ S ⊆ T.bag, ∀ b : Fin (s + 1),
      IsOptMax (fun val ↦ ∃ U : Finset V, IsSubgraphVC G T.subtreeVerts U ∧ U ∩ T.bag = S ∧
        ∑ u ∈ U \ T.bag, w u = b.1 ∧ ∑ u ∈ U \ T.bag, α u = val)
        (vckWeightTable G w α s T S b) := by
  induction T with
  | leaf =>
    intro S hS b
    have hS0 : S = ∅ := Finset.subset_empty.mp hS
    subst hS0
    simp only [vckWeightTable, bag, subtreeVerts, true_and]
    split_ifs with hb
    · refine (isOptMax_singleton 0).congr fun val ↦ ?_
      constructor
      · rintro rfl; exact ⟨∅, ⟨Finset.Subset.rfl, fun _ h ↦ by simp at h⟩, by simp,
          by simp [hb], by simp⟩
      · rintro ⟨U, hU, _, _, rfl⟩
        have hU0 : U = ∅ := Finset.subset_empty.mp hU.1
        simp [hU0]
    · refine isOptMax_false.congr fun val ↦ ?_
      simp only [false_iff, not_exists, not_and]
      rintro U hU _ hUw _
      have hU0 : U = ∅ := Finset.subset_empty.mp hU.1
      simp [hU0] at hUw; exact hb hUw.symm
  | introduce v child ih =>
    obtain ⟨hv, hsep, hchild⟩ := hT.introduce_elim
    intro S hS b
    have hS' : S.erase v ⊆ child.bag := by
      intro x hx
      obtain ⟨hxv, hxS⟩ := Finset.mem_erase.mp hx
      exact (Finset.mem_insert.mp (hS hxS)).resolve_left hxv
    simp only [vckWeightTable]
    split_ifs with hcov
    · refine (ih hchild (S.erase v) hS' b).congr fun val ↦ ?_
      constructor
      · rintro ⟨U', hU', hU'bag, hU'w, hU'v⟩
        have hvU' : v ∉ U' := fun h ↦ hv (hU'.1 h)
        let U := if v ∈ S then insert v U' else U'
        have hUerase : U.erase v = U' := by
          dsimp [U]; split_ifs
          · exact Finset.erase_insert hvU'
          · exact Finset.erase_eq_of_notMem hvU'
        have hUbag : U ∩ insert v child.bag = S := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, U]
          split_ifs with hvS
          · simp only [Finset.mem_insert]
            constructor
            · rintro ⟨hx | hxU', hx' | hxB⟩
              · subst hx; exact hvS
              · subst hx; exact hvS
              · subst hx'; exact hvS
              · have : x ∈ S.erase v := hU'bag ▸ Finset.mem_inter.mpr ⟨hxU', hxB⟩
                exact Finset.mem_of_mem_erase this
            · intro hxS
              by_cases hxv : x = v
              · exact ⟨Or.inl hxv, Or.inl hxv⟩
              · have hxE : x ∈ S.erase v := Finset.mem_erase.mpr ⟨hxv, hxS⟩
                rw [← hU'bag] at hxE
                exact ⟨Or.inr (Finset.mem_inter.mp hxE).1, Or.inr (Finset.mem_inter.mp hxE).2⟩
          · constructor
            · rintro ⟨hxU', rfl | hxB⟩
              · exact (hvU' hxU').elim
              · exact Finset.mem_of_mem_erase (hU'bag ▸ Finset.mem_inter.mpr ⟨hxU', hxB⟩)
            · intro hxS
              have hxv : x ≠ v := fun h ↦ hvS (h ▸ hxS)
              have hxE : x ∈ S.erase v := Finset.mem_erase.mpr ⟨hxv, hxS⟩
              rw [← hU'bag] at hxE
              exact ⟨(Finset.mem_inter.mp hxE).1, Or.inr (Finset.mem_inter.mp hxE).2⟩
        have hUsdiff : U \ insert v child.bag = U' \ child.bag := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, U]
          split_ifs
          · simp only [Finset.mem_insert]
            exact ⟨fun ⟨hx, hn⟩ ↦ ⟨hx.resolve_left (fun h ↦ hn (Or.inl h)), fun h ↦ hn (Or.inr h)⟩,
              fun ⟨hx, hn⟩ ↦ ⟨Or.inr hx, fun h ↦ h.elim (fun hxv ↦ hvU' (hxv ▸ hx)) hn⟩⟩
          · exact ⟨fun ⟨hx, hn⟩ ↦ ⟨hx, fun h ↦ hn (Or.inr h)⟩,
              fun ⟨hx, hn⟩ ↦ ⟨hx, fun h ↦ h.elim (fun hxv ↦ hvU' (hxv ▸ hx)) hn⟩⟩
        have hUvc : IsSubgraphVC G (insert v child.subtreeVerts) U := by
          rw [isSubgraphVC_introduce_iff hv hsep, hUerase]
          refine ⟨hU', hcov.imp (fun hvS ↦ by simp [U, hvS]) fun hall u hu hvu ↦ ?_⟩
          have huS : u ∈ S := hall u hu hvu
          have huv : u ≠ v := fun h ↦ hv (h ▸ child.bag_subset_subtreeVerts hu)
          have huE : u ∈ U' ∩ child.bag := hU'bag ▸ Finset.mem_erase.mpr ⟨huv, huS⟩
          dsimp [U]; split_ifs
          · exact Finset.mem_insert_of_mem (Finset.mem_inter.mp huE).1
          · exact (Finset.mem_inter.mp huE).1
        simp only [bag, subtreeVerts]
        exact ⟨U, hUvc, hUbag, by rwa [hUsdiff], by rwa [hUsdiff]⟩
      · rintro ⟨U, hU, hUbag, hUw, hUv⟩
        simp only [bag, subtreeVerts] at hU hUbag hUw hUv
        rw [isSubgraphVC_introduce_iff hv hsep] at hU
        have hU'bag : U.erase v ∩ child.bag = S.erase v := by
          ext x; simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨hxv, hxU⟩, hxB⟩
            exact ⟨hxv, hUbag ▸ Finset.mem_inter.mpr ⟨hxU, Finset.mem_insert_of_mem hxB⟩⟩
          · rintro ⟨hxv, hxS⟩
            rw [← hUbag] at hxS
            exact ⟨⟨hxv, (Finset.mem_inter.mp hxS).1⟩,
              (Finset.mem_insert.mp (Finset.mem_inter.mp hxS).2).resolve_left hxv⟩
        have hUsdiff : U.erase v \ child.bag = U \ insert v child.bag := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          exact ⟨fun ⟨⟨hxv, hxU⟩, hxB⟩ ↦ ⟨hxU, fun h ↦ h.elim hxv hxB⟩,
            fun ⟨hxU, hn⟩ ↦ ⟨⟨fun h ↦ hn (Or.inl h), hxU⟩, fun h ↦ hn (Or.inr h)⟩⟩
        exact ⟨U.erase v, hU.1, hU'bag, by rwa [hUsdiff], by rwa [hUsdiff]⟩
    · refine isOptMax_false.congr fun val ↦ ?_
      simp only [false_iff, not_exists, not_and, bag, subtreeVerts]
      rintro U hU hUbag _ _
      rw [isSubgraphVC_introduce_iff hv hsep] at hU
      apply hcov
      rcases hU.2 with hvU | hall
      · exact Or.inl (hUbag ▸ Finset.mem_inter.mpr ⟨hvU, Finset.mem_insert_self v _⟩)
      · exact Or.inr fun u hu hvu ↦
          hUbag ▸ Finset.mem_inter.mpr ⟨hall u hu hvu, Finset.mem_insert_of_mem hu⟩
  | forget v child ih =>
    obtain ⟨hv, hchild⟩ := hT.forget_elim
    intro S hS b
    have hS0 : S ⊆ child.bag := hS.trans (Finset.erase_subset v _)
    have hS1 : insert v S ⊆ child.bag := Finset.insert_subset hv hS0
    have hvS : v ∉ S := fun h ↦ (Finset.mem_erase.mp (hS h)).1 rfl
    have h0 := ih hchild S hS0 b
    have h1 : IsOptMax
        (fun val ↦ ∃ U, IsSubgraphVC G child.subtreeVerts U ∧ U ∩ child.bag = insert v S ∧
          ∑ u ∈ U \ child.bag, w u + w v = b.1 ∧ ∑ u ∈ U \ child.bag, α u + α v = val)
        (if h : w v ≤ b.1 then
          (vckWeightTable G w α s child (insert v S) ⟨b.1 - w v, by omega⟩).map (· + α v)
        else none) := by
      split_ifs with hwb
      · refine ((ih hchild (insert v S) hS1 ⟨b.1 - w v, by omega⟩).map_add (α v)).congr fun val ↦ ?_
        constructor
        · rintro ⟨y, ⟨U, hU, hUbag, hUw, rfl⟩, rfl⟩
          exact ⟨U, hU, hUbag, by dsimp only at hUw; omega, rfl⟩
        · rintro ⟨U, hU, hUbag, hUw, rfl⟩
          exact ⟨∑ u ∈ U \ child.bag, α u, ⟨U, hU, hUbag, by dsimp only; omega, rfl⟩, rfl⟩
      · refine isOptMax_false.congr fun val ↦ ?_
        simp only [false_iff, not_exists, not_and]; intro _ _ _ hUw _; omega
    refine (h0.optMax h1).congr fun val ↦ ?_
    simp only [bag, subtreeVerts]
    constructor
    · rintro (⟨U, hU, hUbag, hUw, hUv⟩ | ⟨U, hU, hUbag, hUw, hUv⟩)
      · have hvU : v ∉ U := fun h ↦ hvS (hUbag ▸ Finset.mem_inter.mpr ⟨h, hv⟩)
        have hbag' : U ∩ child.bag.erase v = S := by
          rw [← hUbag]; ext x; simp only [Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun ⟨hxU, _, hxB⟩ ↦ ⟨hxU, hxB⟩,
            fun ⟨hxU, hxB⟩ ↦ ⟨hxU, fun h ↦ hvU (h ▸ hxU), hxB⟩⟩
        have hsdiff' : U \ child.bag.erase v = U \ child.bag := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
          exact ⟨fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun hxB ↦ hn ⟨fun h ↦ hvU (h ▸ hxU), hxB⟩⟩,
            fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun h ↦ hn h.2⟩⟩
        exact ⟨U, hU, hbag', by rwa [hsdiff'], by rwa [hsdiff']⟩
      · have hvU : v ∈ U := (Finset.mem_inter.mp (hUbag ▸ Finset.mem_insert_self v S)).1
        have hbag' : U ∩ child.bag.erase v = S := by
          ext x; simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨hxU, hxv, hxB⟩
            have : x ∈ insert v S := hUbag ▸ Finset.mem_inter.mpr ⟨hxU, hxB⟩
            exact (Finset.mem_insert.mp this).resolve_left hxv
          · intro hxS
            have hxv : x ≠ v := fun h ↦ hvS (h ▸ hxS)
            have : x ∈ U ∩ child.bag := hUbag ▸ Finset.mem_insert_of_mem hxS
            exact ⟨(Finset.mem_inter.mp this).1, hxv, (Finset.mem_inter.mp this).2⟩
        have hsdiff' : U \ child.bag.erase v = insert v (U \ child.bag) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hxU, hn⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr ⟨hxU, fun hxB ↦ hn ⟨hxv, hxB⟩⟩
          · rintro (rfl | ⟨hxU, hxB⟩)
            · exact ⟨hvU, fun h ↦ h.1 rfl⟩
            · exact ⟨hxU, fun h ↦ hxB h.2⟩
        have hvnot : v ∉ U \ child.bag := fun h ↦ (Finset.mem_sdiff.mp h).2 hv
        refine ⟨U, hU, hbag', ?_, ?_⟩ <;> (rw [hsdiff', Finset.sum_insert hvnot]; omega)
    · rintro ⟨U, hU, hUbag, hUw, hUv⟩
      by_cases hvU : v ∈ U
      · right
        have hbag' : U ∩ child.bag = insert v S := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hxU, hxB⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr (hUbag ▸ Finset.mem_inter.mpr ⟨hxU, Finset.mem_erase.mpr ⟨hxv, hxB⟩⟩)
          · rintro (rfl | hxS)
            · exact ⟨hvU, hv⟩
            · rw [← hUbag] at hxS
              exact ⟨(Finset.mem_inter.mp hxS).1,
                Finset.mem_of_mem_erase (Finset.mem_inter.mp hxS).2⟩
        have hsdiff' : U \ child.bag.erase v = insert v (U \ child.bag) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hxU, hn⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr ⟨hxU, fun hxB ↦ hn ⟨hxv, hxB⟩⟩
          · rintro (rfl | ⟨hxU, hxB⟩)
            · exact ⟨hvU, fun h ↦ h.1 rfl⟩
            · exact ⟨hxU, fun h ↦ hxB h.2⟩
        have hvnot : v ∉ U \ child.bag := fun h ↦ (Finset.mem_sdiff.mp h).2 hv
        rw [hsdiff', Finset.sum_insert hvnot] at hUw hUv
        exact ⟨U, hU, hbag', by omega, by omega⟩
      · left
        have hbag' : U ∩ child.bag = S := by
          rw [← hUbag]; ext x; simp only [Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun ⟨hxU, hxB⟩ ↦ ⟨hxU, fun h ↦ hvU (h ▸ hxU), hxB⟩,
            fun ⟨hxU, _, hxB⟩ ↦ ⟨hxU, hxB⟩⟩
        have hsdiff' : U \ child.bag.erase v = U \ child.bag := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
          exact ⟨fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun hxB ↦ hn ⟨fun h ↦ hvU (h ▸ hxU), hxB⟩⟩,
            fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun h ↦ hn h.2⟩⟩
        exact ⟨U, hU, hbag', hsdiff' ▸ hUw, hsdiff' ▸ hUv⟩
  | join left right ihL ihR =>
    obtain ⟨hbag, hdisj, hno, hL, hR⟩ := hT.join_elim
    intro S hS b
    simp only [vckWeightTable, bag, subtreeVerts]
    have hstep := isOptMax_foldl_fin (k := b.1 + 1)
      (fun i ↦ optAdd (vckWeightTable G w α s left S ⟨i.1, by omega⟩)
        (vckWeightTable G w α s right S ⟨b.1 - i.1, by omega⟩))
      (fun i val ↦ ∃ a₁ a₂,
        (∃ U₁, IsSubgraphVC G left.subtreeVerts U₁ ∧ U₁ ∩ left.bag = S ∧
          ∑ u ∈ U₁ \ left.bag, w u = i.1 ∧ ∑ u ∈ U₁ \ left.bag, α u = a₁) ∧
        (∃ U₂, IsSubgraphVC G right.subtreeVerts U₂ ∧ U₂ ∩ right.bag = S ∧
          ∑ u ∈ U₂ \ right.bag, w u = b.1 - i.1 ∧ ∑ u ∈ U₂ \ right.bag, α u = a₂) ∧
        val = a₁ + a₂)
      (fun i ↦ (ihL hL S hS ⟨i.1, by omega⟩).optAdd (ihR hR S (hbag ▸ hS) ⟨b.1 - i.1, by omega⟩))
    refine hstep.congr fun val ↦ ?_
    constructor
    · rintro ⟨i, a₁, a₂, ⟨U₁, hU₁, hU₁b, hU₁w, rfl⟩, ⟨U₂, hU₂, hU₂b, hU₂w, rfl⟩, rfl⟩
      obtain ⟨hUb, hUs, hUdisj⟩ := join_inter_bag_eq hbag hdisj hU₁.1 hU₂.1 (hU₁b.trans hU₂b.symm)
      refine ⟨U₁ ∪ U₂, isSubgraphVC_join_union hbag hno hU₁ hU₂, hUb.trans hU₁b, ?_, ?_⟩
      · rw [hUs, Finset.sum_union hUdisj, hU₁w, hU₂w]; omega
      · rw [hUs, Finset.sum_union hUdisj]
    · rintro ⟨U, hU, hUb, hUw, hUv⟩
      obtain ⟨hU₁, hU₂⟩ := isSubgraphVC_join_mp hU
      have hU₁b : (U ∩ left.subtreeVerts) ∩ left.bag = S := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr left.bag_subset_subtreeVerts, hUb]
      have hU₂b : (U ∩ right.subtreeVerts) ∩ right.bag = S := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr right.bag_subset_subtreeVerts, ← hbag,
          hUb]
      have hUs : U \ left.bag =
          ((U ∩ left.subtreeVerts) \ left.bag) ∪ ((U ∩ right.subtreeVerts) \ right.bag) := by
        have hUe : U = (U ∩ left.subtreeVerts) ∪ (U ∩ right.subtreeVerts) := by
          rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hU.1]
        conv_lhs => rw [hUe]
        rw [Finset.union_sdiff_distrib, hbag]
      have hUdisj : Disjoint ((U ∩ left.subtreeVerts) \ left.bag)
          ((U ∩ right.subtreeVerts) \ right.bag) :=
        (disjoint_sdiff_join hdisj).mono
          (Finset.sdiff_subset_sdiff Finset.inter_subset_right le_rfl)
          (Finset.sdiff_subset_sdiff Finset.inter_subset_right le_rfl)
      have hsum_w : ∑ u ∈ (U ∩ left.subtreeVerts) \ left.bag, w u +
          ∑ u ∈ (U ∩ right.subtreeVerts) \ right.bag, w u = b.1 := by
        rw [← Finset.sum_union hUdisj, ← hUs, hUw]
      refine ⟨⟨∑ u ∈ (U ∩ left.subtreeVerts) \ left.bag, w u, by omega⟩,
        ∑ u ∈ (U ∩ left.subtreeVerts) \ left.bag, α u,
        ∑ u ∈ (U ∩ right.subtreeVerts) \ right.bag, α u,
        ⟨U ∩ left.subtreeVerts, hU₁, hU₁b, rfl, rfl⟩,
        ⟨U ∩ right.subtreeVerts, hU₂, hU₂b, by dsimp only; omega, rfl⟩, ?_⟩
      rw [← hUv, hUs, Finset.sum_union hUdisj]

/-- Exact specification of `vckValueTable`. -/
theorem vckValueTable_spec {G : SimpleGraph V} [DecidableRel G.Adj] (w α : V → ℕ) (d : ℕ)
    {T : NiceTree V} (hT : SubtreeValid G T) :
    ∀ S ⊆ T.bag, ∀ c : Fin (d + 1),
      IsOptMin (fun wt ↦ ∃ U : Finset V, IsSubgraphVC G T.subtreeVerts U ∧ U ∩ T.bag = S ∧
        min d (∑ u ∈ U \ T.bag, α u) = c.1 ∧ ∑ u ∈ U \ T.bag, w u = wt)
        (vckValueTable G w α d T S c) := by
  induction T with
  | leaf =>
    intro S hS c
    have hS0 : S = ∅ := Finset.subset_empty.mp hS
    subst hS0
    simp only [vckValueTable, bag, subtreeVerts, true_and]
    split_ifs with hc
    · refine (isOptMin_singleton 0).congr fun wt ↦ ?_
      constructor
      · rintro rfl; exact ⟨∅, ⟨Finset.Subset.rfl, fun _ h ↦ by simp at h⟩, by simp,
          by simp [hc], by simp⟩
      · rintro ⟨U, hU, _, _, rfl⟩
        have hU0 : U = ∅ := Finset.subset_empty.mp hU.1
        simp [hU0]
    · refine isOptMin_false.congr fun wt ↦ ?_
      simp only [false_iff, not_exists, not_and]
      rintro U hU _ hUv _
      have hU0 : U = ∅ := Finset.subset_empty.mp hU.1
      simp [hU0] at hUv; exact hc hUv.symm
  | introduce v child ih =>
    obtain ⟨hv, hsep, hchild⟩ := hT.introduce_elim
    intro S hS c
    have hS' : S.erase v ⊆ child.bag := by
      intro x hx
      obtain ⟨hxv, hxS⟩ := Finset.mem_erase.mp hx
      exact (Finset.mem_insert.mp (hS hxS)).resolve_left hxv
    simp only [vckValueTable]
    split_ifs with hcov
    · refine (ih hchild (S.erase v) hS' c).congr fun wt ↦ ?_
      constructor
      · rintro ⟨U', hU', hU'bag, hU'v, hU'w⟩
        have hvU' : v ∉ U' := fun h ↦ hv (hU'.1 h)
        let U := if v ∈ S then insert v U' else U'
        have hUerase : U.erase v = U' := by
          dsimp [U]; split_ifs
          · exact Finset.erase_insert hvU'
          · exact Finset.erase_eq_of_notMem hvU'
        have hUbag : U ∩ insert v child.bag = S := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, U]
          split_ifs with hvS
          · simp only [Finset.mem_insert]
            constructor
            · rintro ⟨hx | hxU', hx' | hxB⟩
              · subst hx; exact hvS
              · subst hx; exact hvS
              · subst hx'; exact hvS
              · exact Finset.mem_of_mem_erase (hU'bag ▸ Finset.mem_inter.mpr ⟨hxU', hxB⟩)
            · intro hxS
              by_cases hxv : x = v
              · exact ⟨Or.inl hxv, Or.inl hxv⟩
              · have hxE : x ∈ U' ∩ child.bag := hU'bag ▸ Finset.mem_erase.mpr ⟨hxv, hxS⟩
                exact ⟨Or.inr (Finset.mem_inter.mp hxE).1, Or.inr (Finset.mem_inter.mp hxE).2⟩
          · constructor
            · rintro ⟨hxU', rfl | hxB⟩
              · exact (hvU' hxU').elim
              · exact Finset.mem_of_mem_erase (hU'bag ▸ Finset.mem_inter.mpr ⟨hxU', hxB⟩)
            · intro hxS
              have hxv : x ≠ v := fun h ↦ hvS (h ▸ hxS)
              have hxE : x ∈ U' ∩ child.bag := hU'bag ▸ Finset.mem_erase.mpr ⟨hxv, hxS⟩
              exact ⟨(Finset.mem_inter.mp hxE).1, Or.inr (Finset.mem_inter.mp hxE).2⟩
        have hUsdiff : U \ insert v child.bag = U' \ child.bag := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, U]
          split_ifs
          · simp only [Finset.mem_insert]
            exact ⟨fun ⟨hx, hn⟩ ↦ ⟨hx.resolve_left (fun h ↦ hn (Or.inl h)), fun h ↦ hn (Or.inr h)⟩,
              fun ⟨hx, hn⟩ ↦ ⟨Or.inr hx, fun h ↦ h.elim (fun hxv ↦ hvU' (hxv ▸ hx)) hn⟩⟩
          · exact ⟨fun ⟨hx, hn⟩ ↦ ⟨hx, fun h ↦ hn (Or.inr h)⟩,
              fun ⟨hx, hn⟩ ↦ ⟨hx, fun h ↦ h.elim (fun hxv ↦ hvU' (hxv ▸ hx)) hn⟩⟩
        have hUvc : IsSubgraphVC G (insert v child.subtreeVerts) U := by
          rw [isSubgraphVC_introduce_iff hv hsep, hUerase]
          refine ⟨hU', hcov.imp (fun hvS ↦ by simp [U, hvS]) fun hall u hu hvu ↦ ?_⟩
          have huv : u ≠ v := fun h ↦ hv (h ▸ child.bag_subset_subtreeVerts hu)
          have huE : u ∈ U' ∩ child.bag := hU'bag ▸ Finset.mem_erase.mpr ⟨huv, hall u hu hvu⟩
          dsimp [U]; split_ifs
          · exact Finset.mem_insert_of_mem (Finset.mem_inter.mp huE).1
          · exact (Finset.mem_inter.mp huE).1
        simp only [bag, subtreeVerts]
        exact ⟨U, hUvc, hUbag, by rwa [hUsdiff], by rwa [hUsdiff]⟩
      · rintro ⟨U, hU, hUbag, hUv, hUw⟩
        simp only [bag, subtreeVerts] at hU hUbag hUv hUw
        rw [isSubgraphVC_introduce_iff hv hsep] at hU
        have hU'bag : U.erase v ∩ child.bag = S.erase v := by
          ext x; simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨hxv, hxU⟩, hxB⟩
            exact ⟨hxv, hUbag ▸ Finset.mem_inter.mpr ⟨hxU, Finset.mem_insert_of_mem hxB⟩⟩
          · rintro ⟨hxv, hxS⟩
            rw [← hUbag] at hxS
            exact ⟨⟨hxv, (Finset.mem_inter.mp hxS).1⟩,
              (Finset.mem_insert.mp (Finset.mem_inter.mp hxS).2).resolve_left hxv⟩
        have hUsdiff : U.erase v \ child.bag = U \ insert v child.bag := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          exact ⟨fun ⟨⟨hxv, hxU⟩, hxB⟩ ↦ ⟨hxU, fun h ↦ h.elim hxv hxB⟩,
            fun ⟨hxU, hn⟩ ↦ ⟨⟨fun h ↦ hn (Or.inl h), hxU⟩, fun h ↦ hn (Or.inr h)⟩⟩
        exact ⟨U.erase v, hU.1, hU'bag, by rwa [hUsdiff], by rwa [hUsdiff]⟩
    · refine isOptMin_false.congr fun wt ↦ ?_
      simp only [false_iff, not_exists, not_and, bag, subtreeVerts]
      rintro U hU hUbag _ _
      rw [isSubgraphVC_introduce_iff hv hsep] at hU
      apply hcov
      rcases hU.2 with hvU | hall
      · exact Or.inl (hUbag ▸ Finset.mem_inter.mpr ⟨hvU, Finset.mem_insert_self v _⟩)
      · exact Or.inr fun u hu hvu ↦
          hUbag ▸ Finset.mem_inter.mpr ⟨hall u hu hvu, Finset.mem_insert_of_mem hu⟩
  | forget v child ih =>
    obtain ⟨hv, hchild⟩ := hT.forget_elim
    intro S hS c
    have hS0 : S ⊆ child.bag := hS.trans (Finset.erase_subset v _)
    have hS1 : insert v S ⊆ child.bag := Finset.insert_subset hv hS0
    have hvS : v ∉ S := fun h ↦ (Finset.mem_erase.mp (hS h)).1 rfl
    have h0 := ih hchild S hS0 c
    have h1 : IsOptMin
        (fun wt ↦ ∃ U, IsSubgraphVC G child.subtreeVerts U ∧ U ∩ child.bag = insert v S ∧
          min d (∑ u ∈ U \ child.bag, α u + α v) = c.1 ∧ ∑ u ∈ U \ child.bag, w u + w v = wt)
        (if c.1 < d then
          if h : α v ≤ c.1 then
            (vckValueTable G w α d child (insert v S) ⟨c.1 - α v, by omega⟩).map (· + w v)
          else none
        else (sufMin d (vckValueTable G w α d child (insert v S)) ⟨d - α v, by omega⟩).map (· +
          w v))
        := by
      split_ifs with hcd hα
      · refine ((ih hchild (insert v S) hS1 ⟨c.1 - α v, by omega⟩).map_add (w v)).congr fun wt ↦ ?_
        constructor
        · rintro ⟨y, ⟨U, hU, hUbag, hUv, rfl⟩, rfl⟩
          exact ⟨U, hU, hUbag, by dsimp only at hUv; omega, rfl⟩
        · rintro ⟨U, hU, hUbag, hUv, rfl⟩
          exact ⟨∑ u ∈ U \ child.bag, w u, ⟨U, hU, hUbag, by dsimp only; omega, rfl⟩, rfl⟩
      · refine isOptMin_false.congr fun wt ↦ ?_
        simp only [false_iff, not_exists, not_and]; intro _ _ _ hUv _; omega
      · have hcd_eq : c.1 = d := by omega
        have hsuf := isOptMin_sufMin (vckValueTable G w α d child (insert v S))
          (fun j wt ↦ ∃ U, IsSubgraphVC G child.subtreeVerts U ∧ U ∩ child.bag = insert v S ∧
            min d (∑ u ∈ U \ child.bag, α u) = j.1 ∧ ∑ u ∈ U \ child.bag, w u = wt)
          (ih hchild (insert v S) hS1) ⟨d - α v, by omega⟩
        refine (hsuf.map_add (w v)).congr fun wt ↦ ?_
        constructor
        · rintro ⟨y, ⟨j, hj, U, hU, hUbag, hUv, rfl⟩, rfl⟩
          exact ⟨U, hU, hUbag, by dsimp only at hj; omega, rfl⟩
        · rintro ⟨U, hU, hUbag, hUv, rfl⟩
          refine ⟨∑ u ∈ U \ child.bag, w u,
            ⟨⟨min d (∑ u ∈ U \ child.bag, α u), Nat.lt_succ_of_le (min_le_left _ _)⟩,
              by dsimp only; omega, U, hU, hUbag, rfl, rfl⟩, rfl⟩
    refine (h0.optMin h1).congr fun wt ↦ ?_
    simp only [bag, subtreeVerts]
    constructor
    · rintro (⟨U, hU, hUbag, hUv, hUw⟩ | ⟨U, hU, hUbag, hUv, hUw⟩)
      · have hvU : v ∉ U := fun h ↦ hvS (hUbag ▸ Finset.mem_inter.mpr ⟨h, hv⟩)
        have hbag' : U ∩ child.bag.erase v = S := by
          rw [← hUbag]; ext x; simp only [Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun ⟨hxU, _, hxB⟩ ↦ ⟨hxU, hxB⟩,
            fun ⟨hxU, hxB⟩ ↦ ⟨hxU, fun h ↦ hvU (h ▸ hxU), hxB⟩⟩
        have hsdiff' : U \ child.bag.erase v = U \ child.bag := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
          exact ⟨fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun hxB ↦ hn ⟨fun h ↦ hvU (h ▸ hxU), hxB⟩⟩,
            fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun h ↦ hn h.2⟩⟩
        exact ⟨U, hU, hbag', by rwa [hsdiff'], by rwa [hsdiff']⟩
      · have hvU : v ∈ U := (Finset.mem_inter.mp (hUbag ▸ Finset.mem_insert_self v S)).1
        have hbag' : U ∩ child.bag.erase v = S := by
          ext x; simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨hxU, hxv, hxB⟩
            exact (Finset.mem_insert.mp (hUbag ▸ Finset.mem_inter.mpr ⟨hxU, hxB⟩)).resolve_left hxv
          · intro hxS
            have hxv : x ≠ v := fun h ↦ hvS (h ▸ hxS)
            have : x ∈ U ∩ child.bag := hUbag ▸ Finset.mem_insert_of_mem hxS
            exact ⟨(Finset.mem_inter.mp this).1, hxv, (Finset.mem_inter.mp this).2⟩
        have hsdiff' : U \ child.bag.erase v = insert v (U \ child.bag) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hxU, hn⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr ⟨hxU, fun hxB ↦ hn ⟨hxv, hxB⟩⟩
          · rintro (rfl | ⟨hxU, hxB⟩)
            · exact ⟨hvU, fun h ↦ h.1 rfl⟩
            · exact ⟨hxU, fun h ↦ hxB h.2⟩
        have hvnot : v ∉ U \ child.bag := fun h ↦ (Finset.mem_sdiff.mp h).2 hv
        refine ⟨U, hU, hbag', ?_, ?_⟩ <;> (rw [hsdiff', Finset.sum_insert hvnot]; omega)
    · rintro ⟨U, hU, hUbag, hUv, hUw⟩
      by_cases hvU : v ∈ U
      · right
        have hbag' : U ∩ child.bag = insert v S := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hxU, hxB⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr (hUbag ▸ Finset.mem_inter.mpr ⟨hxU, Finset.mem_erase.mpr ⟨hxv, hxB⟩⟩)
          · rintro (rfl | hxS)
            · exact ⟨hvU, hv⟩
            · rw [← hUbag] at hxS
              exact ⟨(Finset.mem_inter.mp hxS).1,
                Finset.mem_of_mem_erase (Finset.mem_inter.mp hxS).2⟩
        have hsdiff' : U \ child.bag.erase v = insert v (U \ child.bag) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hxU, hn⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr ⟨hxU, fun hxB ↦ hn ⟨hxv, hxB⟩⟩
          · rintro (rfl | ⟨hxU, hxB⟩)
            · exact ⟨hvU, fun h ↦ h.1 rfl⟩
            · exact ⟨hxU, fun h ↦ hxB h.2⟩
        have hvnot : v ∉ U \ child.bag := fun h ↦ (Finset.mem_sdiff.mp h).2 hv
        rw [hsdiff', Finset.sum_insert hvnot] at hUv hUw
        exact ⟨U, hU, hbag', by omega, by omega⟩
      · left
        have hbag' : U ∩ child.bag = S := by
          rw [← hUbag]; ext x; simp only [Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun ⟨hxU, hxB⟩ ↦ ⟨hxU, fun h ↦ hvU (h ▸ hxU), hxB⟩,
            fun ⟨hxU, _, hxB⟩ ↦ ⟨hxU, hxB⟩⟩
        have hsdiff' : U \ child.bag.erase v = U \ child.bag := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
          exact ⟨fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun hxB ↦ hn ⟨fun h ↦ hvU (h ▸ hxU), hxB⟩⟩,
            fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun h ↦ hn h.2⟩⟩
        exact ⟨U, hU, hbag', hsdiff' ▸ hUv, hsdiff' ▸ hUw⟩
  | join left right ihL ihR =>
    obtain ⟨hbag, hdisj, hno, hL, hR⟩ := hT.join_elim
    intro S hS c
    simp only [vckValueTable, bag, subtreeVerts]
    split_ifs with hcd
    · have hstep := isOptMin_foldl_fin (k := c.1 + 1)
        (fun i ↦ optAdd (vckValueTable G w α d left S ⟨i.1, by omega⟩)
          (vckValueTable G w α d right S ⟨c.1 - i.1, by omega⟩))
        (fun i wt ↦ ∃ a₁ a₂,
          (∃ U₁, IsSubgraphVC G left.subtreeVerts U₁ ∧ U₁ ∩ left.bag = S ∧
            min d (∑ u ∈ U₁ \ left.bag, α u) = i.1 ∧ ∑ u ∈ U₁ \ left.bag, w u = a₁) ∧
          (∃ U₂, IsSubgraphVC G right.subtreeVerts U₂ ∧ U₂ ∩ right.bag = S ∧
            min d (∑ u ∈ U₂ \ right.bag, α u) = c.1 - i.1 ∧ ∑ u ∈ U₂ \ right.bag, w u = a₂) ∧
          wt = a₁ + a₂)
        (fun i ↦ (ihL hL S hS ⟨i.1, by omega⟩).optAdd
          (ihR hR S (hbag ▸ hS) ⟨c.1 - i.1, by omega⟩))
      refine hstep.congr fun wt ↦ ?_
      constructor
      · rintro ⟨i, a₁, a₂, ⟨U₁, hU₁, hU₁b, hU₁v, rfl⟩, ⟨U₂, hU₂, hU₂b, hU₂v, rfl⟩, rfl⟩
        obtain ⟨hUb, hUs, hUdisj⟩ := join_inter_bag_eq hbag hdisj hU₁.1 hU₂.1 (hU₁b.trans hU₂b.symm)
        refine ⟨U₁ ∪ U₂, isSubgraphVC_join_union hbag hno hU₁ hU₂, hUb.trans hU₁b, ?_, ?_⟩
        · rw [hUs, Finset.sum_union hUdisj]; omega
        · rw [hUs, Finset.sum_union hUdisj]
      · rintro ⟨U, hU, hUb, hUv, hUw⟩
        obtain ⟨hU₁, hU₂⟩ := isSubgraphVC_join_mp hU
        have hU₁b : (U ∩ left.subtreeVerts) ∩ left.bag = S := by
          rw [Finset.inter_assoc, Finset.inter_eq_right.mpr left.bag_subset_subtreeVerts, hUb]
        have hU₂b : (U ∩ right.subtreeVerts) ∩ right.bag = S := by
          rw [Finset.inter_assoc, Finset.inter_eq_right.mpr right.bag_subset_subtreeVerts, ← hbag,
            hUb]
        have hUs : U \ left.bag =
            ((U ∩ left.subtreeVerts) \ left.bag) ∪ ((U ∩ right.subtreeVerts) \ right.bag) := by
          have hUe : U = (U ∩ left.subtreeVerts) ∪ (U ∩ right.subtreeVerts) := by
            rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hU.1]
          conv_lhs => rw [hUe]
          rw [Finset.union_sdiff_distrib, hbag]
        have hUdisj : Disjoint ((U ∩ left.subtreeVerts) \ left.bag)
            ((U ∩ right.subtreeVerts) \ right.bag) :=
          (disjoint_sdiff_join hdisj).mono
            (Finset.sdiff_subset_sdiff Finset.inter_subset_right le_rfl)
            (Finset.sdiff_subset_sdiff Finset.inter_subset_right le_rfl)
        rw [hUs, Finset.sum_union hUdisj] at hUv hUw
        refine ⟨⟨∑ u ∈ (U ∩ left.subtreeVerts) \ left.bag, α u, by omega⟩,
          ∑ u ∈ (U ∩ left.subtreeVerts) \ left.bag, w u,
          ∑ u ∈ (U ∩ right.subtreeVerts) \ right.bag, w u,
          ⟨U ∩ left.subtreeVerts, hU₁, hU₁b, by dsimp only; omega, rfl⟩,
          ⟨U ∩ right.subtreeVerts, hU₂, hU₂b, by dsimp only; omega, rfl⟩, hUw.symm⟩
    · have hcd_eq : c.1 = d := by omega
      have hstep := isOptMin_foldl_fin (k := d + 1)
        (fun i ↦ optAdd (vckValueTable G w α d left S i)
          (sufMin d (vckValueTable G w α d right S) ⟨d - i.1, by omega⟩))
        (fun i wt ↦ ∃ a₁ a₂,
          (∃ U₁, IsSubgraphVC G left.subtreeVerts U₁ ∧ U₁ ∩ left.bag = S ∧
            min d (∑ u ∈ U₁ \ left.bag, α u) = i.1 ∧ ∑ u ∈ U₁ \ left.bag, w u = a₁) ∧
          (∃ j : Fin (d + 1), d - i.1 ≤ j.1 ∧
            ∃ U₂, IsSubgraphVC G right.subtreeVerts U₂ ∧ U₂ ∩ right.bag = S ∧
              min d (∑ u ∈ U₂ \ right.bag, α u) = j.1 ∧ ∑ u ∈ U₂ \ right.bag, w u = a₂) ∧
          wt = a₁ + a₂)
        (fun i ↦ (ihL hL S hS i).optAdd (isOptMin_sufMin (vckValueTable G w α d right S) _
          (ihR hR S (hbag ▸ hS)) ⟨d - i.1, by omega⟩))
      refine hstep.congr fun wt ↦ ?_
      constructor
      · rintro ⟨i, a₁, a₂, ⟨U₁, hU₁, hU₁b, hU₁v, rfl⟩, ⟨j, hj, U₂, hU₂, hU₂b, hU₂v, rfl⟩, rfl⟩
        obtain ⟨hUb, hUs, hUdisj⟩ := join_inter_bag_eq hbag hdisj hU₁.1 hU₂.1 (hU₁b.trans hU₂b.symm)
        refine ⟨U₁ ∪ U₂, isSubgraphVC_join_union hbag hno hU₁ hU₂, hUb.trans hU₁b, ?_, ?_⟩
        · rw [hUs, Finset.sum_union hUdisj]; omega
        · rw [hUs, Finset.sum_union hUdisj]
      · rintro ⟨U, hU, hUb, hUv, hUw⟩
        obtain ⟨hU₁, hU₂⟩ := isSubgraphVC_join_mp hU
        have hU₁b : (U ∩ left.subtreeVerts) ∩ left.bag = S := by
          rw [Finset.inter_assoc, Finset.inter_eq_right.mpr left.bag_subset_subtreeVerts, hUb]
        have hU₂b : (U ∩ right.subtreeVerts) ∩ right.bag = S := by
          rw [Finset.inter_assoc, Finset.inter_eq_right.mpr right.bag_subset_subtreeVerts, ← hbag,
            hUb]
        have hUs : U \ left.bag =
            ((U ∩ left.subtreeVerts) \ left.bag) ∪ ((U ∩ right.subtreeVerts) \ right.bag) := by
          have hUe : U = (U ∩ left.subtreeVerts) ∪ (U ∩ right.subtreeVerts) := by
            rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hU.1]
          conv_lhs => rw [hUe]
          rw [Finset.union_sdiff_distrib, hbag]
        have hUdisj : Disjoint ((U ∩ left.subtreeVerts) \ left.bag)
            ((U ∩ right.subtreeVerts) \ right.bag) :=
          (disjoint_sdiff_join hdisj).mono
            (Finset.sdiff_subset_sdiff Finset.inter_subset_right le_rfl)
            (Finset.sdiff_subset_sdiff Finset.inter_subset_right le_rfl)
        rw [hUs, Finset.sum_union hUdisj] at hUv hUw
        refine ⟨⟨min d (∑ u ∈ (U ∩ left.subtreeVerts) \ left.bag, α u),
            Nat.lt_succ_of_le (min_le_left _ _)⟩,
          ∑ u ∈ (U ∩ left.subtreeVerts) \ left.bag, w u,
          ∑ u ∈ (U ∩ right.subtreeVerts) \ right.bag, w u,
          ⟨U ∩ left.subtreeVerts, hU₁, hU₁b, rfl, rfl⟩,
          ⟨⟨min d (∑ u ∈ (U ∩ right.subtreeVerts) \ right.bag, α u),
            Nat.lt_succ_of_le (min_le_left _ _)⟩, by dsimp only; omega,
            U ∩ right.subtreeVerts, hU₂, hU₂b, rfl, rfl⟩, hUw.symm⟩

/-- Combined dual DP solver for `\vcknapsack`: selects the weight-indexed table when `s ≤ d` and
the value-indexed table when `d < s`. -/
@[expose] def vckDPSolve (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : G.NiceTreeDecomposition) (w α : V → ℕ) (s d : ℕ) : Bool :=
  if s ≤ d then
    (List.finRange (s + 1)).any fun b ↦
      match vckWeightTable G w α s N.tree ∅ b with
      | some val => decide (d ≤ val)
      | none => false
  else
    match vckValueTable G w α d N.tree ∅ ⟨d, Nat.lt_succ_self d⟩ with
    | some wt => decide (wt ≤ s)
    | none => false

/-- Exact soundness and completeness of `vckDPSolve` (Theorem `\label{vckparameterzied}`). -/
theorem vckDPSolve_eq_true_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (N : G.NiceTreeDecomposition) (w α : V → ℕ) (s d : ℕ) :
    vckDPSolve G N w α s d = true ↔ ∃ U : Finset V, IsVCKnapsackSol G w α s d U := by
  unfold vckDPSolve
  split_ifs with hsd
  · simp only [List.any_eq_true, List.mem_finRange, true_and]
    have hspec := fun b : Fin (s + 1) ↦
      vckWeightTable_spec w α s (subtreeValid_of_niceTree N) ∅ (by simp [N.bag_root]) b
    constructor
    · rintro ⟨b, hb⟩
      cases heq : vckWeightTable G w α s N.tree ∅ b with
      | none => simp [heq] at hb
      | some val =>
        simp only [heq, decide_eq_true_eq] at hb
        have h := hspec b; rw [heq] at h
        obtain ⟨U, hU, _, hUw, hUv⟩ := h.1
        rw [N.bag_root, Finset.sdiff_empty] at hUw hUv
        exact ⟨U, (isSubgraphVC_root_iff N).mp hU, hUw.le.trans (Nat.le_of_lt_succ b.2),
          hUv ▸ hb⟩
    · rintro ⟨U, hU, hUw, hUv⟩
      let b : Fin (s + 1) := ⟨∑ u ∈ U, w u, Nat.lt_succ_of_le hUw⟩
      have h := (isOptMax_ge_iff (hspec b) d).mp ⟨∑ u ∈ U, α u,
        ⟨U, (isSubgraphVC_root_iff N).mpr hU, by simp [N.bag_root],
          by simp [N.bag_root, b], by simp [N.bag_root]⟩, hUv⟩
      obtain ⟨val, hval, hdval⟩ := h
      exact ⟨b, by simp [hval, hdval]⟩
  · have hspec := vckValueTable_spec w α d (subtreeValid_of_niceTree N) ∅ (by simp [N.bag_root])
      ⟨d, Nat.lt_succ_self d⟩
    constructor
    · intro h
      cases heq : vckValueTable G w α d N.tree ∅ ⟨d, Nat.lt_succ_self d⟩ with
      | none => simp [heq] at h
      | some wt =>
        simp only [heq, decide_eq_true_eq] at h
        rw [heq] at hspec
        obtain ⟨U, hU, _, hUv, hUw⟩ := hspec.1
        rw [N.bag_root, Finset.sdiff_empty] at hUv hUw
        exact ⟨U, (isSubgraphVC_root_iff N).mp hU, hUw ▸ h, by dsimp only at hUv; omega⟩
    · rintro ⟨U, hU, hUw, hUv⟩
      obtain ⟨wt, hwt, hwts⟩ := (isOptMin_le_iff hspec s).mp ⟨∑ u ∈ U, w u,
        ⟨U, (isSubgraphVC_root_iff N).mpr hU, by simp [N.bag_root],
          by simp [N.bag_root, min_eq_left hUv], by simp [N.bag_root]⟩, hUw⟩
      simp [hwt, hwts]

/-- Bottom-up table operation count for `vckWeightTable` / `vckValueTable` with table size
`M = min s d + 1`. -/
@[expose] def vckDPOps (M : ℕ) : NiceTree V → ℕ
  | .leaf => M
  | .introduce v child =>
    vckDPOps M child + 2 ^ (insert v child.bag).card * ((insert v child.bag).card + 1) * M
  | .forget v child =>
    vckDPOps M child + 2 ^ (child.bag.erase v).card * (2 * M)
  | .join left right =>
    vckDPOps M left + vckDPOps M right + 2 ^ left.bag.card * (2 * M * M)

/-- Exact operation-count bound `2^{tw+1} · (tw + 3 + 2M) · M · size` on any `NiceTree`. -/
theorem vckDPOps_le (M : ℕ) (hM : 1 ≤ M) (T : NiceTree V) :
    vckDPOps M T ≤ T.size * (2 ^ T.maxBagCard * (T.maxBagCard + 2 * M + 2) * M) := by
  have hmono : ∀ (A : NiceTree V) (k : ℕ), A.maxBagCard ≤ k →
      A.size * (2 ^ A.maxBagCard * (A.maxBagCard + 2 * M + 2) * M) ≤
        A.size * (2 ^ k * (k + 2 * M + 2) * M) := by
    intro A k hk
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hk) (by omega)))
  induction T with
  | leaf =>
    simp only [vckDPOps, size_leaf, maxBagCard, pow_zero, one_mul]
    nlinarith
  | introduce v child ih =>
    have hc1 : (insert v child.bag).card ≤ max (insert v child.bag).card child.maxBagCard :=
      le_max_left _ _
    have hc2 : child.maxBagCard ≤ max (insert v child.bag).card child.maxBagCard :=
      le_max_right _ _
    simp only [vckDPOps, size_introduce, maxBagCard]
    have h1 := ih.trans (hmono child _ hc2)
    have h2 : 2 ^ (insert v child.bag).card * ((insert v child.bag).card + 1) * M ≤
        2 ^ max (insert v child.bag).card child.maxBagCard *
          (max (insert v child.bag).card child.maxBagCard + 2 * M + 2) * M :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hc1) (by omega))
    nlinarith
  | forget v child ih =>
    have hc1 : (child.bag.erase v).card ≤ max (child.bag.erase v).card child.maxBagCard :=
      le_max_left _ _
    have hc2 : child.maxBagCard ≤ max (child.bag.erase v).card child.maxBagCard :=
      le_max_right _ _
    simp only [vckDPOps, size_forget, maxBagCard]
    have h1 := ih.trans (hmono child _ hc2)
    have h2 : 2 ^ (child.bag.erase v).card * (2 * M) ≤
        2 ^ max (child.bag.erase v).card child.maxBagCard *
          (max (child.bag.erase v).card child.maxBagCard + 2 * M + 2) * M := by
      have hp : 2 ^ (child.bag.erase v).card ≤
          2 ^ max (child.bag.erase v).card child.maxBagCard := Nat.pow_le_pow_right (by omega) hc1
      have hmul : 2 ^ (child.bag.erase v).card * 2 * M ≤
          2 ^ max (child.bag.erase v).card child.maxBagCard *
            (max (child.bag.erase v).card child.maxBagCard + 2 * M + 2) * M :=
        Nat.mul_le_mul_right M (Nat.mul_le_mul hp (by omega))
      calc 2 ^ (child.bag.erase v).card * (2 * M) = 2 ^ (child.bag.erase v).card * 2 * M := by ring
        _ ≤ _ := hmul
    nlinarith
  | join left right ihL ihR =>
    have hB : left.bag.card ≤ max left.bag.card (max left.maxBagCard right.maxBagCard) :=
      le_max_left _ _
    have hL : left.maxBagCard ≤ max left.bag.card (max left.maxBagCard right.maxBagCard) :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hR : right.maxBagCard ≤ max left.bag.card (max left.maxBagCard right.maxBagCard) :=
      (le_max_right _ _).trans (le_max_right _ _)
    simp only [vckDPOps, size_join, maxBagCard]
    have h1 := ihL.trans (hmono left _ hL)
    have h2 := ihR.trans (hmono right _ hR)
    have h3 : 2 ^ left.bag.card * (2 * M * M) ≤
        2 ^ max left.bag.card (max left.maxBagCard right.maxBagCard) *
          (max left.bag.card (max left.maxBagCard right.maxBagCard) + 2 * M + 2) * M := by
      have hp : 2 ^ left.bag.card ≤
          2 ^ max left.bag.card (max left.maxBagCard right.maxBagCard) :=
        Nat.pow_le_pow_right (by omega) hB
      have hmul : 2 ^ left.bag.card * (2 * M) * M ≤
          2 ^ max left.bag.card (max left.maxBagCard right.maxBagCard) *
            (max left.bag.card (max left.maxBagCard right.maxBagCard) + 2 * M + 2) * M :=
        Nat.mul_le_mul_right M (Nat.mul_le_mul hp (by omega))
      calc 2 ^ left.bag.card * (2 * M * M) = 2 ^ left.bag.card * (2 * M) * M := by ring
        _ ≤ _ := hmul
    nlinarith

/-- **Theorem**: Every finite graph `G` admits a nice tree
decomposition `N` of width `≤ G.treewidth` and size `≤ (3 * G.treewidth + 5) * (|V| + 1)` on which
`vckDPSolve` decides `\vcknapsack` in `2^{O(tw)} · (|V| + 1) · (min{s, d} + 1)^2` operations. -/
theorem vck_treewidth_algorithm [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w α : V → ℕ) (s d : ℕ) :
    ∃ N : G.NiceTreeDecomposition,
      N.width ≤ G.treewidth ∧
      (vckDPSolve G N w α s d = true ↔ ∃ U : Finset V, IsVCKnapsackSol G w α s d U) ∧
      vckDPOps (min s d + 1) N.tree ≤
        (3 * G.treewidth + 5) * (Fintype.card V + 1) *
          (2 ^ (G.treewidth + 1) * (G.treewidth + 2 * (min s d + 1) + 3) * (min s d + 1)) := by
  obtain ⟨_, D, hD⟩ := exists_width_eq_treewidth (G := G)
  obtain ⟨N, hNw, hNs⟩ := D.exists_niceTreeDecomposition
  rw [hD] at hNw hNs
  have hmax : N.tree.maxBagCard ≤ G.treewidth + 1 := (N.width_le_iff).mp hNw
  refine ⟨N, hNw, vckDPSolve_eq_true_iff N w α s d, ?_⟩
  refine (vckDPOps_le (min s d + 1) (by omega) N.tree).trans ?_
  refine Nat.mul_le_mul hNs ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hmax) (by omega))

/-- **Corollary**: On any finite tree `G`, `\vcknapsack` is decided
in `O((|V| + 1) · (min{s, d} + 1)^2)` operations (explicit bound
`≤ 32 * (|V| + 1) * (4 + 2 * M) * M` with `M = min s d + 1`). -/
theorem vck_tree_algorithm [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) (w α : V → ℕ) (s d : ℕ) :
    ∃ N : G.NiceTreeDecomposition,
      N.width ≤ 1 ∧
      (vckDPSolve G N w α s d = true ↔ ∃ U : Finset V, IsVCKnapsackSol G w α s d U) ∧
      vckDPOps (min s d + 1) N.tree ≤
        32 * (Fintype.card V + 1) * ((2 * (min s d + 1) + 4) * (min s d + 1)) := by
  obtain ⟨N, hNw, hcorr, hops⟩ := vck_treewidth_algorithm G w α s d
  have htw : G.treewidth ≤ 1 := hG.treewidth_le_one
  refine ⟨N, hNw.trans htw, hcorr, hops.trans ?_⟩
  have h1 : (3 * G.treewidth + 5) ≤ 8 := by omega
  have h2 : 2 ^ (G.treewidth + 1) ≤ 4 := by
    have : G.treewidth + 1 ≤ 2 := by omega
    exact (Nat.pow_le_pow_right (by omega) this).trans (by norm_num)
  have h3 : G.treewidth + 2 * (min s d + 1) + 3 ≤ 2 * (min s d + 1) + 4 := by omega
  have hmul : (3 * G.treewidth + 5) * (Fintype.card V + 1) *
      (2 ^ (G.treewidth + 1) * (G.treewidth + 2 * (min s d + 1) + 3) * (min s d + 1)) ≤
      8 * (Fintype.card V + 1) * (4 * (2 * (min s d + 1) + 4) * (min s d + 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ h1)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul h2 h3))
  refine hmul.trans (le_of_eq ?_); ring

/-! ### Section 6: Join-Node Pair-Evaluation Complexity Witness -/

/-- Witness for the Section 5 running-time note (`main.tex:1208–1213, 1321`): two feasible
undominated DP tables of size `M = min s d + 1` exist (the diagonal `{(i, i) | i ≤ min s d}`),
and their Cartesian product of join-node candidate pairs has cardinality `(min s d + 1)^2`
(strictly exceeding `min s d` whenever `1 ≤ min s d`). -/
theorem join_table_all_pairs_card (s d : ℕ) :
    let M := min s d + 1
    let tbl : Fin M → ℕ × ℕ := fun i ↦ (i.1, i.1)
    (∀ i : Fin M, (tbl i).1 ≤ s ∧ (tbl i).2 ≤ d) ∧
      (∀ i j : Fin M, (tbl i).1 ≤ (tbl j).1 → (tbl j).2 ≤ (tbl i).2 → i = j) ∧
      Fintype.card (Fin M × Fin M) = (min s d + 1) ^ 2 ∧
      (1 ≤ min s d → min s d < Fintype.card (Fin M × Fin M)) := by
  intro M tbl
  refine ⟨fun i ↦ by dsimp [tbl, M] at *; omega,
    fun i j h1 h2 ↦ by dsimp [tbl] at h1 h2; exact Fin.ext (by omega),
    by simp [M, sq], fun h ↦ by simp only [Fintype.card_prod, Fintype.card_fin, M]; nlinarith⟩

end VCKnapsackDP

end Papers.arxiv_2406_01057
