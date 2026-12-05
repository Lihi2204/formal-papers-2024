module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Bardakov, A. L. Iskra, "Orders of
   products of horizontal class transpositions", arXiv:2409.13341,
   https://arxiv.org/abs/2409.13341. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13341.ComponentGraphDefs

import Mathlib.Tactic.Ring

/-!
# Classification of Connected Components of $\Gamma(\tau_1, \tau_2)$

This module formalizes the connected-component classification from Section 4 of V. G. Bardakov
and A. L. Iskra, *Orders of products of horizontal class transpositions* (`arXiv:2409.13341`).

## Main declarations

- `fwd₂`, `bwd₂`, `iterFwd`, `iterBwd`: alternating double-step transition functions on
  `CTVertex`.
- `ComponentKind`, `IsFiniteCycleParam`, `IsFinitePathParam`, `IsBiInfinitePathParam`,
  `IsRayPathParam`, `MatchesKind`, `MatchesKind_unique`: the four component types ($4l$-cycles,
  even finite paths, bi-infinite paths, and one-way infinite rays) with uniqueness.
- `component_classification`, `componentKind`, `componentKind_spec`,
  `componentKind_eq_of_matchesKind`, `component_classification_degree`: exhaustive classification
  and degree-1 vertex counts.

## Source correspondence

- `main.tex`, Section 4: lines 413–430.
-/

@[expose] public section

namespace Papers.arxiv_2409_13341

open Equiv Function

/-! ### 1. Alternating double-steps and walk lemmas -/

/-- Forward double-step: type-2 step followed by type-1 step. -/
def fwd₂ (s₁ s₂ : ClassTranspositionSpec) (v : CTVertex) : Option CTVertex :=
  type1Neighbor? s₁ s₂ (type2Neighbor v)

theorem fwd₂_def (s₁ s₂ : ClassTranspositionSpec) (v : CTVertex) :
    fwd₂ s₁ s₂ v = type1Neighbor? s₁ s₂ (type2Neighbor v) := rfl

/-- Backward double-step: type-1 step followed by type-2 step. -/
def bwd₂ (s₁ s₂ : ClassTranspositionSpec) (v : CTVertex) : Option CTVertex :=
  (type1Neighbor? s₁ s₂ v).map type2Neighbor

/-- Iterated forward double-step. -/
def iterFwd (s₁ s₂ : ClassTranspositionSpec) : ℕ → CTVertex → Option CTVertex
  | 0, v => some v
  | n + 1, v => (iterFwd s₁ s₂ n v).bind (fwd₂ s₁ s₂)

@[simp] theorem iterFwd_zero (s₁ s₂ : ClassTranspositionSpec) (v : CTVertex) :
    iterFwd s₁ s₂ 0 v = some v := rfl

@[simp] theorem iterFwd_succ (s₁ s₂ : ClassTranspositionSpec) (n : ℕ) (v : CTVertex) :
    iterFwd s₁ s₂ (n + 1) v = (iterFwd s₁ s₂ n v).bind (fwd₂ s₁ s₂) := rfl

/-- Iterated backward double-step. -/
def iterBwd (s₁ s₂ : ClassTranspositionSpec) : ℕ → CTVertex → Option CTVertex
  | 0, v => some v
  | n + 1, v => (iterBwd s₁ s₂ n v).bind (bwd₂ s₁ s₂)

private lemma fwd₂_eq_some_iff_bwd₂ (s₁ s₂ : ClassTranspositionSpec) (u v : CTVertex) :
    fwd₂ s₁ s₂ u = some v ↔ bwd₂ s₁ s₂ v = some u := by
  unfold fwd₂ bwd₂; rw [Option.map_eq_some_iff]
  exact ⟨fun h ↦ ⟨type2Neighbor u, (type1Neighbor?_symm s₁ s₂ _ _).mp h,
    type2Neighbor_type2Neighbor u⟩, fun ⟨w, hw, hw'⟩ ↦ by
      rw [← hw', type2Neighbor_type2Neighbor]; exact (type1Neighbor?_symm s₁ s₂ _ _).mp hw⟩

private lemma fwd₂_inj {s₁ s₂ : ClassTranspositionSpec} {u₁ u₂ v : CTVertex}
    (h₁ : fwd₂ s₁ s₂ u₁ = some v) (h₂ : fwd₂ s₁ s₂ u₂ = some v) : u₁ = u₂ := by
  rw [fwd₂_eq_some_iff_bwd₂] at h₁ h₂; exact Option.some.inj (h₁.symm.trans h₂)

private lemma fwd₂_isLeft {s₁ s₂ : ClassTranspositionSpec} {u v : CTVertex}
    (h : fwd₂ s₁ s₂ u = some v) : v.isLeft = !u.isLeft := by
  simpa only [isLeft_type2Neighbor] using type1Neighbor?_isLeft h

private lemma fwd₂_reachable {s₁ s₂ : ClassTranspositionSpec} {u v : CTVertex}
    (h : fwd₂ s₁ s₂ u = some v) : (ctGraph s₁ s₂).Reachable u v :=
  (SimpleGraph.Adj.reachable (ctGraph_adj_type2Neighbor s₁ s₂ u)).trans
    (SimpleGraph.Adj.reachable (ctGraph_adj_of_type1Neighbor? h))

private lemma iterFwd_add (s₁ s₂ : ClassTranspositionSpec) (m n : ℕ) (u : CTVertex) :
    iterFwd s₁ s₂ (m + n) u = (iterFwd s₁ s₂ m u).bind (iterFwd s₁ s₂ n) := by
  induction n with
  | zero => simp [iterFwd]
  | succ n ih => rw [← Nat.add_assoc, iterFwd, ih, Option.bind_assoc]; rfl

private lemma iterBwd_add (s₁ s₂ : ClassTranspositionSpec) (m n : ℕ) (u : CTVertex) :
    iterBwd s₁ s₂ (m + n) u = (iterBwd s₁ s₂ m u).bind (iterBwd s₁ s₂ n) := by
  induction n with
  | zero => simp [iterBwd]
  | succ n ih => rw [← Nat.add_assoc, iterBwd, ih, Option.bind_assoc]; rfl

private lemma isSome_iterFwd_of_add {s₁ s₂ : ClassTranspositionSpec} {a b : ℕ} {u v : CTVertex}
    (h : iterFwd s₁ s₂ (a + b) u = some v) : (iterFwd s₁ s₂ a u).isSome := by
  rw [iterFwd_add, Option.bind_eq_some_iff] at h
  obtain ⟨w, hw, -⟩ := h; exact Option.isSome_iff_exists.mpr ⟨w, hw⟩

private lemma iterFwd_inj (s₁ s₂ : ClassTranspositionSpec) (n : ℕ) {u₁ u₂ v : CTVertex}
    (h₁ : iterFwd s₁ s₂ n u₁ = some v) (h₂ : iterFwd s₁ s₂ n u₂ = some v) : u₁ = u₂ := by
  induction n generalizing u₁ u₂ v with
  | zero => rw [iterFwd] at h₁ h₂; exact Option.some.inj (h₁.trans h₂.symm)
  | succ n ih =>
    rw [Nat.add_comm n 1, iterFwd_add] at h₁ h₂
    obtain ⟨w₁, hw₁, hv₁⟩ := Option.bind_eq_some_iff.mp h₁
    obtain ⟨w₂, hw₂, hv₂⟩ := Option.bind_eq_some_iff.mp h₂
    have hw₁' : fwd₂ s₁ s₂ u₁ = some w₁ := by simpa [iterFwd] using hw₁
    have hw₂' : fwd₂ s₁ s₂ u₂ = some w₂ := by simpa [iterFwd] using hw₂
    exact fwd₂_inj hw₁' ((ih hv₁ hv₂) ▸ hw₂')

private lemma iterFwd_eq_some_iff_iterBwd (s₁ s₂ : ClassTranspositionSpec) (n : ℕ)
    (u v : CTVertex) :
    iterFwd s₁ s₂ n u = some v ↔ iterBwd s₁ s₂ n v = some u := by
  induction n generalizing u v with
  | zero => simp [iterFwd, iterBwd, eq_comm]
  | succ n ih =>
    rw [iterFwd, Nat.add_comm n 1, iterBwd_add, Option.bind_eq_some_iff, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨w, hw, hvw⟩; exact ⟨w, by simpa [iterBwd] using
        (fwd₂_eq_some_iff_bwd₂ s₁ s₂ w v).mp hvw, (ih u w).mp hw⟩
    · rintro ⟨w, hvw, hwu⟩; exact ⟨w, (ih u w).mpr hwu,
        (fwd₂_eq_some_iff_bwd₂ s₁ s₂ w v).mpr (by simpa [iterBwd] using hvw)⟩

private lemma iterFwd_isLeft {s₁ s₂ : ClassTranspositionSpec} {n : ℕ} {u v : CTVertex}
    (h : iterFwd s₁ s₂ n u = some v) :
    v.isLeft = if Even n then u.isLeft else !u.isLeft := by
  induction n generalizing v with
  | zero => rw [iterFwd] at h; obtain rfl := Option.some.inj h; simp
  | succ n ih =>
    rw [iterFwd, Option.bind_eq_some_iff] at h; obtain ⟨w, hw, hvw⟩ := h
    rw [fwd₂_isLeft hvw, ih hw]; by_cases hn : Even n <;> simp [hn, Nat.even_add_one]

private lemma iterFwd_reachable {s₁ s₂ : ClassTranspositionSpec} {n : ℕ} {u v : CTVertex}
    (h : iterFwd s₁ s₂ n u = some v) : (ctGraph s₁ s₂).Reachable u v := by
  induction n generalizing v with
  | zero => rw [iterFwd] at h; obtain rfl := Option.some.inj h; rfl
  | succ n ih =>
    rw [iterFwd, Option.bind_eq_some_iff] at h; obtain ⟨w, hw, hvw⟩ := h
    exact (ih hw).trans (fwd₂_reachable hvw)

private lemma iterBwd_eq_some_iff_iterFwd_type2 (s₁ s₂ : ClassTranspositionSpec) (n : ℕ)
    (u v : CTVertex) :
    iterBwd s₁ s₂ n u = some v ↔
      iterFwd s₁ s₂ n (type2Neighbor u) = some (type2Neighbor v) := by
  induction n generalizing u v with
  | zero => simp [iterBwd, iterFwd, type2Neighbor_injective.eq_iff]
  | succ n ih =>
    rw [Nat.add_comm n 1, iterBwd_add, iterFwd_add,
      Option.bind_eq_some_iff, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨w, hw, hwv⟩
      have hw1 : bwd₂ s₁ s₂ u = some w := by simpa [iterBwd] using hw
      have hw' : fwd₂ s₁ s₂ (type2Neighbor u) = some (type2Neighbor w) := by
        rw [fwd₂_eq_some_iff_bwd₂]
        simp only [bwd₂, Option.map_eq_some_iff, type1Neighbor?_symm] at hw1 ⊢
        obtain ⟨z, hz, rfl⟩ := hw1
        exact ⟨u, by simpa [type2Neighbor_type2Neighbor] using hz, rfl⟩
      exact ⟨type2Neighbor w, by simpa [iterFwd] using hw', (ih w v).mp hwv⟩
    · rintro ⟨w, hw, hwv⟩
      have hw1 : fwd₂ s₁ s₂ (type2Neighbor u) = some w := by simpa [iterFwd] using hw
      have hw' : bwd₂ s₁ s₂ u = some (type2Neighbor w) := by
        simp only [fwd₂, type2Neighbor_type2Neighbor] at hw1
        simp only [bwd₂, Option.map_eq_some_iff]
        exact ⟨w, hw1, rfl⟩
      exact ⟨type2Neighbor w, by simpa [iterBwd] using hw',
        (ih (type2Neighbor w) v).mpr (by simpa [type2Neighbor_type2Neighbor] using hwv)⟩

private lemma no_type2_collision_aux (s₁ s₂ : ClassTranspositionSpec) (d : ℕ) :
    ∀ (u : CTVertex) (a b : ℕ) (x y : CTVertex),
      b - a = d → a ≤ b →
      iterFwd s₁ s₂ a u = some x → iterFwd s₁ s₂ b u = some y →
      type2Neighbor x ≠ y := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro u a b x y hd hab hx hy hcoll
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · obtain rfl := Option.some.inj (hx.symm.trans hy); exact type2Neighbor_ne x hcoll
    · by_cases h1 : b = a + 1
      · subst h1; rw [iterFwd, Option.bind_eq_some_iff] at hy
        obtain ⟨x', hx', hxy⟩ := hy; obtain rfl := Option.some.inj (hx.symm.trans hx')
        have hL := fwd₂_isLeft hxy; rw [← hcoll, isLeft_type2Neighbor] at hL
        cases x.isLeft <;> simp at hL
      · have ha1 : iterFwd s₁ s₂ (a + 1) u = fwd₂ s₁ s₂ x := by rw [iterFwd, hx]; rfl
        have hb1 : ∃ y', iterFwd s₁ s₂ (b - 1) u = some y' ∧ fwd₂ s₁ s₂ y' = some y := by
          have hb_eq : b = (b - 1) + 1 := by omega
          rw [hb_eq, iterFwd, Option.bind_eq_some_iff] at hy; exact hy
        obtain ⟨y', hy', hfy⟩ := hb1
        have hby := (fwd₂_eq_some_iff_bwd₂ s₁ s₂ y' y).mp hfy
        simp only [bwd₂, Option.map_eq_some_iff] at hby
        obtain ⟨w, hw, rfl⟩ := hby
        have hx1 : iterFwd s₁ s₂ (a + 1) u = some w := ha1.trans (by rw [fwd₂, hcoll, hw])
        exact ih (b - 1 - (a + 1)) (by omega) u (a + 1) (b - 1) w (type2Neighbor w)
          rfl (by omega) hx1 hy' rfl

private lemma iterFwd_no_type2_collision {s₁ s₂ : ClassTranspositionSpec} {u : CTVertex}
    {a b : ℕ} {x y : CTVertex}
    (hx : iterFwd s₁ s₂ a u = some x) (hy : iterFwd s₁ s₂ b u = some y) :
    type2Neighbor x ≠ y := by
  by_cases hab : a ≤ b
  · exact no_type2_collision_aux s₁ s₂ (b - a) u a b x y rfl hab hx hy
  · intro h; apply no_type2_collision_aux s₁ s₂ (a - b) u b a y x rfl (by omega) hy hx
    rw [← h, type2Neighbor_type2Neighbor]

private lemma iterFwd_period_of_eq {s₁ s₂ : ClassTranspositionSpec} {u x : CTVertex} {a b : ℕ}
    (hab : a < b) (ha : iterFwd s₁ s₂ a u = some x) (hb : iterFwd s₁ s₂ b u = some x) :
    iterFwd s₁ s₂ (b - a) u = some u := by
  have hba : (b - a) + a = b := by omega
  rw [← hba, iterFwd_add, Option.bind_eq_some_iff] at hb
  obtain ⟨w, hw, hwx⟩ := hb; obtain rfl := iterFwd_inj s₁ s₂ a hwx ha; exact hw

private lemma supp_eq_of_mem_of_adj_closed {s₁ s₂ : ClassTranspositionSpec}
    {C : (ctGraph s₁ s₂).ConnectedComponent} {S : Set CTVertex}
    (hsub : S ⊆ C.supp) (hne : S.Nonempty)
    (hclosed : ∀ u ∈ S, ∀ v, (ctGraph s₁ s₂).Adj u v → v ∈ S) : S = C.supp := by
  apply Set.Subset.antisymm hsub
  obtain ⟨u₀, hu₀⟩ := hne; intro w hw
  obtain ⟨p⟩ := C.reachable_of_mem_supp (hsub hu₀) hw
  clear hw
  revert hu₀; induction p with
  | nil => exact id
  | @cons a b c hadj _ ih => intro ha; exact ih (hclosed a ha b hadj)

private lemma range_eq_supp_of_closed {s₁ s₂ : ClassTranspositionSpec}
    {C : (ctGraph s₁ s₂).ConnectedComponent} {ι : Type*} [Nonempty ι] (f : ι → CTVertex)
    (hsub : ∀ i, f i ∈ C.supp)
    (ht2 : ∀ i, ∃ j, f j = type2Neighbor (f i))
    (ht1 : ∀ i w, type1Neighbor? s₁ s₂ (f i) = some w → ∃ j, f j = w) :
    Set.range f = C.supp := by
  apply supp_eq_of_mem_of_adj_closed (by rintro _ ⟨i, rfl⟩; exact hsub i)
    ⟨f (Classical.arbitrary ι), Set.mem_range_self _⟩
  rintro _ ⟨i, rfl⟩ w hw
  rw [ctGraph_adj_iff] at hw
  rcases hw with h1 | h2
  · exact ht1 i w ((type1Neighbor?_eq_some_iff s₁ s₂ _ _).mpr h1)
  · rw [ctType2Adj_def] at h2; obtain ⟨j, hj⟩ := ht2 i; exact ⟨j, hj.trans h2.symm⟩

/-! ### 2. Component types, parametrizations, and uniqueness -/

/-- The four isomorphism types of connected components of $\Gamma(\tau_1, \tau_2)$. -/
inductive ComponentKind : Type
  | finiteCycle (l : ℕ) (hl : 0 < l)
  | finitePath (n : ℕ) (hn : 2 ≤ n ∧ Even n)
  | biInfinitePath
  | rayPath
  deriving DecidableEq

/-- Explicit alternating walk parametrization of a finite cycle of $4l$ vertices (`0 < l`). -/
def IsFiniteCycleParam (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) (l : ℕ) (hl : 0 < l) : Prop :=
  ∃ f : Fin (4 * l) → CTVertex,
    Function.Injective f ∧ Set.range f = C.supp ∧ (f ⟨0, by omega⟩).isLeft = true ∧
    ∀ i : Fin (4 * l),
      if Even i.1 then f ⟨(i.1 + 1) % (4 * l), Nat.mod_lt _ (by omega)⟩ = type2Neighbor (f i)
      else type1Neighbor? s₁ s₂ (f i) =
        some (f ⟨(i.1 + 1) % (4 * l), Nat.mod_lt _ (by omega)⟩)

/-- Explicit alternating walk parametrization of a finite path of `n` vertices (`2 ≤ n`, `Even n`),
normalized so that `(f 0).isLeft = true` whenever `4 ∣ n`. -/
def IsFinitePathParam (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) (n : ℕ) (hn : 2 ≤ n ∧ Even n) : Prop :=
  ∃ f : Fin n → CTVertex,
    Function.Injective f ∧ Set.range f = C.supp ∧
    type1Neighbor? s₁ s₂ (f ⟨0, by omega⟩) = none ∧
    type1Neighbor? s₁ s₂ (f ⟨n - 1, by omega⟩) = none ∧
    (4 ∣ n → (f ⟨0, by omega⟩).isLeft = true) ∧
    ∀ (i : ℕ) (hi : i + 1 < n),
      if Even i then f ⟨i + 1, hi⟩ = type2Neighbor (f ⟨i, by omega⟩)
      else type1Neighbor? s₁ s₂ (f ⟨i, by omega⟩) = some (f ⟨i + 1, hi⟩)

/-- Explicit alternating walk parametrization of a bi-infinite path indexed by $\mathbb{Z}$. -/
def IsBiInfinitePathParam (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) : Prop :=
  ∃ f : ℤ → CTVertex,
    Function.Injective f ∧ Set.range f = C.supp ∧ (f 0).isLeft = true ∧
    ∀ i : ℤ,
      if Even i then f (i + 1) = type2Neighbor (f i)
      else type1Neighbor? s₁ s₂ (f i) = some (f (i + 1))

/-- Explicit alternating walk parametrization of a one-way infinite ray indexed by $\mathbb{N}$. -/
def IsRayPathParam (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) : Prop :=
  ∃ f : ℕ → CTVertex,
    Function.Injective f ∧ Set.range f = C.supp ∧
    type1Neighbor? s₁ s₂ (f 0) = none ∧
    ∀ i : ℕ,
      if Even i then f (i + 1) = type2Neighbor (f i)
      else type1Neighbor? s₁ s₂ (f i) = some (f (i + 1))

/-- Matches a connected component `C` to its `ComponentKind` together with its explicit
alternating walk parametrization. -/
def MatchesKind (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) : ComponentKind → Prop
  | .finiteCycle l hl => IsFiniteCycleParam s₁ s₂ C l hl
  | .finitePath n hn => IsFinitePathParam s₁ s₂ C n hn
  | .biInfinitePath => IsBiInfinitePathParam s₁ s₂ C
  | .rayPath => IsRayPathParam s₁ s₂ C

theorem isFiniteCycleParam_def (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) (l : ℕ) (hl : 0 < l) :
    IsFiniteCycleParam s₁ s₂ C l hl ↔
      ∃ f : Fin (4 * l) → CTVertex,
        Function.Injective f ∧ Set.range f = C.supp ∧ (f ⟨0, by omega⟩).isLeft = true ∧
        ∀ i : Fin (4 * l),
          if Even i.1 then f ⟨(i.1 + 1) % (4 * l), Nat.mod_lt _ (by omega)⟩ = type2Neighbor (f i)
          else type1Neighbor? s₁ s₂ (f i) =
            some (f ⟨(i.1 + 1) % (4 * l), Nat.mod_lt _ (by omega)⟩) := Iff.rfl

theorem isFinitePathParam_def (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) (n : ℕ) (hn : 2 ≤ n ∧ Even n) :
    IsFinitePathParam s₁ s₂ C n hn ↔
      ∃ f : Fin n → CTVertex,
        Function.Injective f ∧ Set.range f = C.supp ∧
        type1Neighbor? s₁ s₂ (f ⟨0, by omega⟩) = none ∧
        type1Neighbor? s₁ s₂ (f ⟨n - 1, by omega⟩) = none ∧
        (4 ∣ n → (f ⟨0, by omega⟩).isLeft = true) ∧
        ∀ (i : ℕ) (hi : i + 1 < n),
          if Even i then f ⟨i + 1, hi⟩ = type2Neighbor (f ⟨i, by omega⟩)
          else type1Neighbor? s₁ s₂ (f ⟨i, by omega⟩) = some (f ⟨i + 1, hi⟩) := Iff.rfl

theorem isBiInfinitePathParam_def (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) :
    IsBiInfinitePathParam s₁ s₂ C ↔
      ∃ f : ℤ → CTVertex,
        Function.Injective f ∧ Set.range f = C.supp ∧ (f 0).isLeft = true ∧
        ∀ i : ℤ,
          if Even i then f (i + 1) = type2Neighbor (f i)
          else type1Neighbor? s₁ s₂ (f i) = some (f (i + 1)) := Iff.rfl

theorem isRayPathParam_def (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) :
    IsRayPathParam s₁ s₂ C ↔
      ∃ f : ℕ → CTVertex,
        Function.Injective f ∧ Set.range f = C.supp ∧
        type1Neighbor? s₁ s₂ (f 0) = none ∧
        ∀ i : ℕ,
          if Even i then f (i + 1) = type2Neighbor (f i)
          else type1Neighbor? s₁ s₂ (f i) = some (f (i + 1)) := Iff.rfl

theorem matchesKind_finiteCycle_iff (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) (l : ℕ) (hl : 0 < l) :
    MatchesKind s₁ s₂ C (.finiteCycle l hl) ↔ IsFiniteCycleParam s₁ s₂ C l hl := Iff.rfl

theorem matchesKind_finitePath_iff (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) (n : ℕ) (hn : 2 ≤ n ∧ Even n) :
    MatchesKind s₁ s₂ C (.finitePath n hn) ↔ IsFinitePathParam s₁ s₂ C n hn := Iff.rfl

theorem matchesKind_biInfinitePath_iff (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) :
    MatchesKind s₁ s₂ C .biInfinitePath ↔ IsBiInfinitePathParam s₁ s₂ C := Iff.rfl

theorem matchesKind_rayPath_iff (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) :
    MatchesKind s₁ s₂ C .rayPath ↔ IsRayPathParam s₁ s₂ C := Iff.rfl

private lemma fin_four_mul_pred_of_even {l : ℕ} (hl : 0 < l) {i : Fin (4 * l)} (hi : Even i.1) :
    ∃ j : Fin (4 * l), ¬Even j.1 ∧ (j.1 + 1) % (4 * l) = i.1 := by
  by_cases h0 : i.1 = 0
  · refine ⟨⟨4 * l - 1, by omega⟩, fun ⟨m, hm⟩ ↦ by dsimp only at hm; omega, ?_⟩
    rw [show 4 * l - 1 + 1 = 4 * l by omega, Nat.mod_self, h0]
  · have := i.isLt
    refine ⟨⟨i.1 - 1, by omega⟩, fun ⟨m, hm⟩ ↦ by
      dsimp only at hm; obtain ⟨r, hr⟩ := hi; omega, ?_⟩
    rw [show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt this]

private lemma matchesKind_deg_summary (s₁ s₂ : ClassTranspositionSpec)
    {C : (ctGraph s₁ s₂).ConnectedComponent} {k : ComponentKind} (hk : MatchesKind s₁ s₂ C k) :
    match k with
    | .finiteCycle l _ => C.supp.Finite ∧ C.supp.ncard = 4 * l ∧
        {v ∈ C.supp | ((ctGraph s₁ s₂).neighborSet v).ncard = 1} = ∅
    | .finitePath n _ => C.supp.Finite ∧ C.supp.ncard = n ∧
        {v ∈ C.supp | ((ctGraph s₁ s₂).neighborSet v).ncard = 1}.ncard = 2
    | .biInfinitePath => C.supp.Infinite ∧
        {v ∈ C.supp | ((ctGraph s₁ s₂).neighborSet v).ncard = 1} = ∅
    | .rayPath => C.supp.Infinite ∧
        {v ∈ C.supp | ((ctGraph s₁ s₂).neighborSet v).ncard = 1}.ncard = 1 := by
  cases k with
  | finiteCycle l hl =>
    rcases hk with ⟨f, hinj, hrange, -, hstep⟩
    have hfin : (Set.range f).Finite := by rw [← Set.image_univ]; exact Set.finite_univ.image f
    refine ⟨hrange ▸ hfin, ?_, ?_⟩
    · rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]
    · ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
        ctGraph_neighborSet_ncard_eq_one_iff]
      intro hv hnone; rw [← hrange] at hv; obtain ⟨i, rfl⟩ := hv
      by_cases hi : Even i.1
      · obtain ⟨j, hj_odd, hj_eq⟩ := fin_four_mul_pred_of_even hl hi
        have hj1 : (⟨(j.1 + 1) % (4 * l), Nat.mod_lt _ (by omega)⟩ : Fin (4 * l)) = i :=
          Fin.ext hj_eq
        have hs := hstep j; simp only [hj_odd, ↓reduceIte, hj1] at hs
        rw [type1Neighbor?_symm, hnone] at hs; simp at hs
      · have hs := hstep i; simp only [hi, ↓reduceIte, hnone] at hs; simp at hs
  | finitePath n hn =>
    rcases hk with ⟨f, hinj, hrange, h0, hlast, -, hstep⟩
    have hfin : (Set.range f).Finite := by rw [← Set.image_univ]; exact Set.finite_univ.image f
    refine ⟨hrange ▸ hfin, ?_, ?_⟩
    · rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]
    · have hset : {v ∈ C.supp | ((ctGraph s₁ s₂).neighborSet v).ncard = 1} =
          {f ⟨0, by omega⟩, f ⟨n - 1, by omega⟩} := by
        ext v; simp only [Set.mem_ofPred_eq, ctGraph_neighborSet_ncard_eq_one_iff,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hv, hnone⟩; rw [← hrange] at hv; obtain ⟨i, rfl⟩ := hv
          have := i.isLt
          rcases eq_or_ne i.1 0 with hiz | hiz
          · left; congr 1; exact Fin.ext hiz
          · rcases eq_or_ne i.1 (n - 1) with hil | hil
            · right; congr 1; exact Fin.ext hil
            · exfalso; by_cases hi : Even i.1
              · have hodd : ¬Even (i.1 - 1) := by obtain ⟨m, hm⟩ := hi; intro ⟨r, hr⟩; omega
                have hs := hstep (i.1 - 1) (by omega); simp only [hodd, ↓reduceIte] at hs
                have heq : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i :=
                  Fin.ext (by dsimp only; omega)
                rw [heq, type1Neighbor?_symm, hnone] at hs; simp at hs
              · have hs := hstep i.1 (by omega); simp only [hi, ↓reduceIte] at hs
                have heq : (⟨i.1, by omega⟩ : Fin n) = i := Fin.ext rfl
                rw [heq, hnone] at hs; simp at hs
        · rintro (rfl | rfl)
          · exact ⟨hrange ▸ Set.mem_range_self _, h0⟩
          · exact ⟨hrange ▸ Set.mem_range_self _, hlast⟩
      rw [hset, Set.ncard_pair]
      intro heq; have hf := Fin.ext_iff.mp (hinj heq); dsimp only at hf; omega
  | biInfinitePath =>
    rcases hk with ⟨f, hinj, hrange, -, hstep⟩
    refine ⟨hrange ▸ Set.infinite_range_of_injective hinj, ?_⟩
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
      ctGraph_neighborSet_ncard_eq_one_iff]
    intro hv hnone; rw [← hrange] at hv; obtain ⟨i, rfl⟩ := hv
    by_cases hi : Even i
    · have hodd : ¬Even (i - 1) := by obtain ⟨m, hm⟩ := hi; intro ⟨r, hr⟩; omega
      have hs := hstep (i - 1); simp only [hodd, ↓reduceIte, sub_add_cancel] at hs
      rw [type1Neighbor?_symm, hnone] at hs; simp at hs
    · have hs := hstep i; simp only [hi, ↓reduceIte, hnone] at hs; simp at hs
  | rayPath =>
    rcases hk with ⟨f, hinj, hrange, h0, hstep⟩
    refine ⟨hrange ▸ Set.infinite_range_of_injective hinj, ?_⟩
    have hset : {v ∈ C.supp | ((ctGraph s₁ s₂).neighborSet v).ncard = 1} = {f 0} := by
      ext v; simp only [Set.mem_ofPred_eq, ctGraph_neighborSet_ncard_eq_one_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hv, hnone⟩; rw [← hrange] at hv; obtain ⟨i, rfl⟩ := hv
        rcases eq_or_ne i 0 with rfl | hi0
        · rfl
        · exfalso; by_cases hi : Even i
          · have hodd : ¬Even (i - 1) := by obtain ⟨m, hm⟩ := hi; intro ⟨r, hr⟩; omega
            have hs := hstep (i - 1)
            simp only [hodd, ↓reduceIte, show i - 1 + 1 = i by omega] at hs
            rw [type1Neighbor?_symm, hnone] at hs; simp at hs
          · have hs := hstep i; simp only [hi, ↓reduceIte, hnone] at hs; simp at hs
      · rintro rfl; exact ⟨hrange ▸ Set.mem_range_self 0, h0⟩
    rw [hset, Set.ncard_singleton]

/-- Uniqueness of `ComponentKind` matching a connected component `C`. -/
theorem MatchesKind_unique (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) {k₁ k₂ : ComponentKind}
    (h₁ : MatchesKind s₁ s₂ C k₁) (h₂ : MatchesKind s₁ s₂ C k₂) : k₁ = k₂ := by
  have s₁' := matchesKind_deg_summary s₁ s₂ h₁
  have s₂' := matchesKind_deg_summary s₁ s₂ h₂
  cases k₁ <;> cases k₂ <;> dsimp only at s₁' s₂'
  · have h4 := s₁'.2.1.symm.trans s₂'.2.1; congr 1; omega
  · rw [s₁'.2.2, Set.ncard_empty] at s₂'; omega
  · exact False.elim (s₂'.1 s₁'.1)
  · exact False.elim (s₂'.1 s₁'.1)
  · rw [s₂'.2.2, Set.ncard_empty] at s₁'; omega
  · have : _ = _ := s₁'.2.1.symm.trans s₂'.2.1; simp [this]
  · exact False.elim (s₂'.1 s₁'.1)
  · exact False.elim (s₂'.1 s₁'.1)
  · exact False.elim (s₁'.1 s₂'.1)
  · exact False.elim (s₁'.1 s₂'.1)
  · rfl
  · rw [s₁'.2, Set.ncard_empty] at s₂'; omega
  · exact False.elim (s₁'.1 s₂'.1)
  · exact False.elim (s₁'.1 s₂'.1)
  · rw [s₂'.2, Set.ncard_empty] at s₁'; omega
  · rfl

/-! ### 3. Walk sequences and existence of the four component types -/

private noncomputable def walkSeq (s₁ s₂ : ClassTranspositionSpec) (u : CTVertex) (i : ℕ) :
    CTVertex :=
  if Even i then (iterFwd s₁ s₂ (i / 2) u).getD u
  else type2Neighbor ((iterFwd s₁ s₂ (i / 2) u).getD u)

@[simp] private lemma walkSeq_zero (s₁ s₂ : ClassTranspositionSpec) (u : CTVertex) :
    walkSeq s₁ s₂ u 0 = u := by simp [walkSeq]

private lemma walkSeq_even (s₁ s₂ : ClassTranspositionSpec) (u : CTVertex) (k : ℕ) :
    walkSeq s₁ s₂ u (2 * k) = (iterFwd s₁ s₂ k u).getD u := by simp [walkSeq]

private lemma walkSeq_odd (s₁ s₂ : ClassTranspositionSpec) (u : CTVertex) (k : ℕ) :
    walkSeq s₁ s₂ u (2 * k + 1) = type2Neighbor ((iterFwd s₁ s₂ k u).getD u) := by
  have ho : ¬Even (2 * k + 1) := fun ⟨m, hm⟩ ↦ by omega
  simp [walkSeq, ho, show (2 * k + 1) / 2 = k by omega]

private lemma walkSeq_step_of_isSome (s₁ s₂ : ClassTranspositionSpec) (u : CTVertex) {i : ℕ}
    (hi : Even i ∨ (iterFwd s₁ s₂ (i / 2 + 1) u).isSome) :
    if Even i then walkSeq s₁ s₂ u (i + 1) = type2Neighbor (walkSeq s₁ s₂ u i)
    else type1Neighbor? s₁ s₂ (walkSeq s₁ s₂ u i) = some (walkSeq s₁ s₂ u (i + 1)) := by
  by_cases he : Even i
  · obtain ⟨k, rfl⟩ := he; rw [show k + k = 2 * k by ring]
    simp only [even_two_mul, ↓reduceIte, walkSeq_even, walkSeq_odd]
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp he
    have ho : ¬Even (2 * k + 1) := fun ⟨m, hm⟩ ↦ by omega
    have hk := hi.resolve_left ho; rw [show (2 * k + 1) / 2 = k by omega] at hk
    simp only [ho, ↓reduceIte, walkSeq_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, walkSeq_even]
    obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp hk
    have hx'' := hx'; rw [iterFwd, Option.bind_eq_some_iff] at hx'
    obtain ⟨x, hx, hfx⟩ := hx'; rw [hx, hx'', Option.getD_some, Option.getD_some]
    simpa [fwd₂] using hfx

private lemma walkSeq_injOn (s₁ s₂ : ClassTranspositionSpec) {u : CTVertex} {m : ℕ}
    (hsome : ∀ k < m, (iterFwd s₁ s₂ k u).isSome)
    (hnoloop : ∀ d, 0 < d → d < m → iterFwd s₁ s₂ d u ≠ some u) :
    Set.InjOn (walkSeq s₁ s₂ u) {i | i < 2 * m} := by
  intro i hi j hj heq; simp only [Set.mem_ofPred_eq] at hi hj
  rcases Nat.even_or_odd' i with ⟨k₁, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' j with ⟨k₂, rfl | rfl⟩
  · rw [walkSeq_even, walkSeq_even] at heq
    obtain ⟨x₁, hx₁⟩ := Option.isSome_iff_exists.mp (hsome k₁ (by omega))
    obtain ⟨x₂, hx₂⟩ := Option.isSome_iff_exists.mp (hsome k₂ (by omega))
    rw [hx₁, hx₂, Option.getD_some, Option.getD_some] at heq
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact False.elim (hnoloop (k₂ - k₁) (by omega) (by omega)
        (iterFwd_period_of_eq hlt hx₁ (heq ▸ hx₂)))
    · rfl
    · exact False.elim (hnoloop (k₁ - k₂) (by omega) (by omega)
        (iterFwd_period_of_eq hgt hx₂ (heq.symm ▸ hx₁)))
  · rw [walkSeq_even, walkSeq_odd] at heq
    obtain ⟨x₁, hx₁⟩ := Option.isSome_iff_exists.mp (hsome k₁ (by omega))
    obtain ⟨x₂, hx₂⟩ := Option.isSome_iff_exists.mp (hsome k₂ (by omega))
    rw [hx₁, hx₂, Option.getD_some, Option.getD_some] at heq
    exact False.elim (iterFwd_no_type2_collision hx₂ hx₁ heq.symm)
  · rw [walkSeq_odd, walkSeq_even] at heq
    obtain ⟨x₁, hx₁⟩ := Option.isSome_iff_exists.mp (hsome k₁ (by omega))
    obtain ⟨x₂, hx₂⟩ := Option.isSome_iff_exists.mp (hsome k₂ (by omega))
    rw [hx₁, hx₂, Option.getD_some, Option.getD_some] at heq
    exact False.elim (iterFwd_no_type2_collision hx₁ hx₂ heq)
  · rw [walkSeq_odd, walkSeq_odd] at heq; have heq' := type2Neighbor_injective heq
    obtain ⟨x₁, hx₁⟩ := Option.isSome_iff_exists.mp (hsome k₁ (by omega))
    obtain ⟨x₂, hx₂⟩ := Option.isSome_iff_exists.mp (hsome k₂ (by omega))
    rw [hx₁, hx₂, Option.getD_some, Option.getD_some] at heq'
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact False.elim (hnoloop (k₂ - k₁) (by omega) (by omega)
        (iterFwd_period_of_eq hlt hx₁ (heq' ▸ hx₂)))
    · rfl
    · exact False.elim (hnoloop (k₁ - k₂) (by omega) (by omega)
        (iterFwd_period_of_eq hgt hx₂ (heq'.symm ▸ hx₁)))

private lemma walkSeq_mem_supp {s₁ s₂ : ClassTranspositionSpec}
    {C : (ctGraph s₁ s₂).ConnectedComponent} {u : CTVertex} (hu : u ∈ C.supp)
    {i : ℕ} (hi : (iterFwd s₁ s₂ (i / 2) u).isSome) :
    walkSeq s₁ s₂ u i ∈ C.supp := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hi
  have hx_supp : x ∈ C.supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu ⊢
    exact (SimpleGraph.ConnectedComponent.sound (iterFwd_reachable hx)).symm.trans hu
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · rw [show (2 * k) / 2 = k by omega] at hx; simpa [walkSeq_even, hx] using hx_supp
  · rw [show (2 * k + 1) / 2 = k by omega] at hx; rw [walkSeq_odd, hx, Option.getD_some]
    exact C.mem_supp_of_adj_mem_supp hx_supp (ctGraph_adj_type2Neighbor s₁ s₂ x)

private lemma exists_cycle_of_iterFwd_loop (s₁ s₂ : ClassTranspositionSpec)
    {C : (ctGraph s₁ s₂).ConnectedComponent} {u : CTVertex} (hu : u ∈ C.supp)
    (hloop : ∃ d, 0 < d ∧ iterFwd s₁ s₂ d u = some u) :
    ∃ (l : ℕ) (hl : 0 < l), IsFiniteCycleParam s₁ s₂ C l hl := by
  classical
  let d := Nat.find hloop
  have hd_spec : 0 < d ∧ iterFwd s₁ s₂ d u = some u := Nat.find_spec hloop
  have hd_min : ∀ d', 0 < d' → d' < d → iterFwd s₁ s₂ d' u ≠ some u := fun d' h0 hlt h ↦
    Nat.find_min hloop hlt ⟨h0, h⟩
  have hd_even : Even d := by
    have hL := iterFwd_isLeft hd_spec.2
    by_contra hodd; simp only [hodd, ↓reduceIte] at hL; cases u.isLeft <;> simp at hL
  have hall_of_loop : ∀ w, iterFwd s₁ s₂ d w = some w → ∀ k, (iterFwd s₁ s₂ k w).isSome := by
    intro w hwl k
    have hmul : ∀ q, iterFwd s₁ s₂ (d * q) w = some w := fun q ↦ by
      induction q with
      | zero => rfl
      | succ q ih => rw [Nat.mul_succ, iterFwd_add, ih, Option.bind_some, hwl]
    have hmod : iterFwd s₁ s₂ k w = iterFwd s₁ s₂ (k % d) w := by
      conv_lhs => rw [← Nat.div_add_mod k d, iterFwd_add, hmul (k / d), Option.bind_some]
    rw [hmod]; exact isSome_iterFwd_of_add
      (show iterFwd s₁ s₂ (k % d + (d - k % d)) w = some w by
        rw [Nat.add_sub_of_le (Nat.mod_lt k hd_spec.1).le, hwl])
  have hd_all := hall_of_loop u hd_spec.2
  have hu' : ∃ v ∈ C.supp, v.isLeft = true ∧ iterFwd s₁ s₂ d v = some v ∧
      ∀ d', 0 < d' → d' < d → iterFwd s₁ s₂ d' v ≠ some v := by
    by_cases huL : u.isLeft = true
    · exact ⟨u, hu, huL, hd_spec.2, hd_min⟩
    · have huF : u.isLeft = false := Bool.eq_false_iff.mpr huL
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hd_all 1)
      have hw1 : fwd₂ s₁ s₂ u = some w := by simpa [iterFwd] using hw
      refine ⟨w, ?_, ?_, ?_, ?_⟩
      · rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu ⊢
        exact (SimpleGraph.ConnectedComponent.sound (fwd₂_reachable hw1)).symm.trans hu
      · rw [fwd₂_isLeft hw1, huF]; rfl
      · have h1d : iterFwd s₁ s₂ (1 + d) u = iterFwd s₁ s₂ d w := by
          rw [iterFwd_add, hw, Option.bind_some]
        rw [Nat.add_comm 1 d, iterFwd_add, hd_spec.2, Option.bind_some, hw] at h1d
        exact h1d.symm
      · intro d' h0 hlt hdw
        have h1d' : iterFwd s₁ s₂ (1 + d') u = some w := by
          rw [iterFwd_add, hw, Option.bind_some, hdw]
        rw [Nat.add_comm 1 d', iterFwd_add, Option.bind_eq_some_iff] at h1d'
        obtain ⟨z, hz, hzw⟩ := h1d'
        exact hd_min d' h0 hlt ((fwd₂_inj (by simpa [iterFwd] using hzw) hw1) ▸ hz)
  rcases hu' with ⟨v, hv_supp, hv_left, hv_loop, hv_min⟩
  obtain ⟨l, hl_eq⟩ := hd_even; have hl_pos : 0 < l := by omega
  have hv_all := hall_of_loop v hv_loop
  have hv_wrap : walkSeq s₁ s₂ v (4 * l) = v := by
    rw [show 4 * l = 2 * d by omega, walkSeq_even, hv_loop]; rfl
  let f : Fin (4 * l) → CTVertex := fun i ↦ walkSeq s₁ s₂ v i.1
  have hf_step : ∀ i : Fin (4 * l),
      if Even i.1 then f ⟨(i.1 + 1) % (4 * l), Nat.mod_lt _ (by omega)⟩ = type2Neighbor (f i)
      else type1Neighbor? s₁ s₂ (f i) =
        some (f ⟨(i.1 + 1) % (4 * l), Nat.mod_lt _ (by omega)⟩) := by
    intro i; have hs := walkSeq_step_of_isSome s₁ s₂ v (Or.inr (hv_all (i.1 / 2 + 1)))
    by_cases hi : Even i.1
    · simp only [hi, ↓reduceIte] at hs ⊢
      have hlt : i.1 + 1 < 4 * l := by obtain ⟨k, hk⟩ := hi; have := i.isLt; omega
      dsimp only [f]; rw [Nat.mod_eq_of_lt hlt]; exact hs
    · simp only [hi, ↓reduceIte] at hs ⊢
      dsimp only [f]
      rcases eq_or_ne (i.1 + 1) (4 * l) with hw | hnw
      · have hwrap : walkSeq s₁ s₂ v ((i.1 + 1) % (4 * l)) = walkSeq s₁ s₂ v (i.1 + 1) := by
          rw [hw, Nat.mod_self, walkSeq_zero]; exact hv_wrap.symm
        rw [hwrap]; exact hs
      · have := i.isLt; rw [Nat.mod_eq_of_lt (by omega)]; exact hs
  refine ⟨l, hl_pos, f, fun i j hij ↦ Fin.ext (walkSeq_injOn s₁ s₂ (fun k _ ↦ hv_all k)
      hv_min (by simp; omega) (by simp; omega) hij), ?_, ?_, hf_step⟩
  · have : Nonempty (Fin (4 * l)) := ⟨⟨0, by omega⟩⟩
    apply range_eq_supp_of_closed (ι := Fin (4 * l)) f
      (fun i ↦ walkSeq_mem_supp hv_supp (hv_all _))
    · intro i; by_cases hi : Even i.1
      · have hs := hf_step i; simp only [hi, ↓reduceIte] at hs; exact ⟨_, hs⟩
      · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hi
        refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
        dsimp only [f]; rw [hk, show 2 * k + 1 - 1 = 2 * k by omega, walkSeq_odd, walkSeq_even,
          type2Neighbor_type2Neighbor]
    · intro i w hw1; by_cases hi : Even i.1
      · obtain ⟨j, hj_odd, hj_eq⟩ := fin_four_mul_pred_of_even hl_pos hi
        have hj1 : (⟨(j.1 + 1) % (4 * l), Nat.mod_lt _ (by omega)⟩ : Fin (4 * l)) = i :=
          Fin.ext hj_eq
        have hs := hf_step j; simp only [hj_odd, ↓reduceIte, hj1] at hs
        rw [type1Neighbor?_symm, hw1, Option.some.injEq] at hs; exact ⟨j, hs.symm⟩
      · have hs := hf_step i; simp only [hi, ↓reduceIte, hw1, Option.some.injEq] at hs
        exact ⟨_, hs.symm⟩
  · simpa [f] using hv_left

private lemma exists_finitePath_of_terminates_both (s₁ s₂ : ClassTranspositionSpec)
    {C : (ctGraph s₁ s₂).ConnectedComponent} {u : CTVertex} (hu : u ∈ C.supp)
    (hnoloop : ¬∃ d, 0 < d ∧ iterFwd s₁ s₂ d u = some u)
    (hfwd : ∃ k, iterFwd s₁ s₂ k u = none) (hbwd : ∃ k, iterBwd s₁ s₂ k u = none) :
    ∃ (n : ℕ) (hn : 2 ≤ n ∧ Even n), IsFinitePathParam s₁ s₂ C n hn := by
  classical
  let kB := Nat.find hbwd
  have hkB_none : iterBwd s₁ s₂ kB u = none := Nat.find_spec hbwd
  have hkB_pos : 0 < kB := by
    by_contra h0; rw [show kB = 0 by omega, iterBwd] at hkB_none; simp at hkB_none
  obtain ⟨v₀, hv₀_bwd⟩ := Option.isSome_iff_exists.mp
    (Option.ne_none_iff_isSome.mp (Nat.find_min hbwd (m := kB - 1) (by omega)))
  have hv₀_t1_none : type1Neighbor? s₁ s₂ v₀ = none := by
    have h1 : bwd₂ s₁ s₂ v₀ = none := by
      rw [show kB = (kB - 1) + 1 by omega, iterBwd, hv₀_bwd, Option.bind_some] at hkB_none
      exact hkB_none
    simpa [bwd₂, Option.map_eq_none_iff] using h1
  have hv₀_to_u : iterFwd s₁ s₂ (kB - 1) v₀ = some u :=
    (iterFwd_eq_some_iff_iterBwd s₁ s₂ (kB - 1) v₀ u).mpr hv₀_bwd
  have hv₀_supp : v₀ ∈ C.supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu ⊢
    exact (SimpleGraph.ConnectedComponent.sound (iterFwd_reachable hv₀_to_u)).trans hu
  have hfwd_v₀ : ∃ k, iterFwd s₁ s₂ k v₀ = none := by
    obtain ⟨kf, hkf⟩ := hfwd
    exact ⟨(kB - 1) + kf, by rw [iterFwd_add, hv₀_to_u, Option.bind_some, hkf]⟩
  let kF := Nat.find hfwd_v₀
  have hkF_none : iterFwd s₁ s₂ kF v₀ = none := Nat.find_spec hfwd_v₀
  have hkF_pos : 0 < kF := by
    by_contra h0; rw [show kF = 0 by omega, iterFwd] at hkF_none; simp at hkF_none
  have hkF_all : ∀ k < kF, (iterFwd s₁ s₂ k v₀).isSome := fun k hk ↦
    Option.ne_none_iff_isSome.mp (Nat.find_min hfwd_v₀ hk)
  obtain ⟨v_last, hv_last⟩ := Option.isSome_iff_exists.mp (hkF_all (kF - 1) (by omega))
  have hv_last_none : fwd₂ s₁ s₂ v_last = none := by
    rw [show kF = (kF - 1) + 1 by omega, iterFwd, hv_last, Option.bind_some] at hkF_none
    exact hkF_none
  have hv_v₀_noloop : ∀ d, 0 < d → d < kF → iterFwd s₁ s₂ d v₀ ≠ some v₀ := by
    intro d hd _ hloop; apply hnoloop; refine ⟨d, hd, ?_⟩
    have h1 : iterFwd s₁ s₂ (d + (kB - 1)) v₀ = some u := by
      rw [iterFwd_add, hloop, Option.bind_some, hv₀_to_u]
    rwa [Nat.add_comm d (kB - 1), iterFwd_add, hv₀_to_u, Option.bind_some] at h1
  let n := 2 * kF
  have hn : 2 ≤ n ∧ Even n := ⟨by omega, ⟨kF, by ring⟩⟩
  let g : Fin n → CTVertex := fun i ↦ walkSeq s₁ s₂ v₀ i.1
  have hg_inj : Function.Injective g := fun i j hij ↦
    Fin.ext (walkSeq_injOn s₁ s₂ hkF_all hv_v₀_noloop (by simp [n]) (by simp [n]) hij)
  have hg_0 : type1Neighbor? s₁ s₂ (g ⟨0, by omega⟩) = none := by simpa [g] using hv₀_t1_none
  have hg_last : type1Neighbor? s₁ s₂ (g ⟨n - 1, by omega⟩) = none := by
    have hl' : n - 1 = 2 * (kF - 1) + 1 := by omega
    dsimp only [g]; rw [hl', walkSeq_odd, hv_last, Option.getD_some]; exact hv_last_none
  have hg_step : ∀ (i : ℕ) (hi : i + 1 < n),
      if Even i then g ⟨i + 1, hi⟩ = type2Neighbor (g ⟨i, by omega⟩)
      else type1Neighbor? s₁ s₂ (g ⟨i, by omega⟩) = some (g ⟨i + 1, hi⟩) := by
    intro i hi; apply walkSeq_step_of_isSome s₁ s₂ v₀
    by_cases he : Even i
    · exact Or.inl he
    · right; obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he; exact hkF_all _ (by omega)
  have hg_range : Set.range g = C.supp := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    apply range_eq_supp_of_closed g (fun i ↦ walkSeq_mem_supp hv₀_supp (hkF_all _ (by omega)))
    · intro i; by_cases hi : Even i.1
      · have hs := hg_step i.1 (by obtain ⟨k, hk⟩ := hi; have := i.isLt; omega)
        simp only [hi, ↓reduceIte] at hs; exact ⟨_, hs⟩
      · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hi
        refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
        dsimp only [g]; rw [hk, show 2 * k + 1 - 1 = 2 * k by omega, walkSeq_odd, walkSeq_even,
          type2Neighbor_type2Neighbor]
    · intro i w hw1; have := i.isLt; by_cases hi : Even i.1
      · rcases eq_or_ne i.1 0 with h0 | h0
        · exfalso; have : g i = g ⟨0, by omega⟩ := by congr 1; exact Fin.ext h0
          rw [this, hg_0] at hw1; simp at hw1
        · have hodd : ¬Even (i.1 - 1) := by obtain ⟨k, hk⟩ := hi; intro ⟨m, hm⟩; omega
          have hs := hg_step (i.1 - 1) (by omega); simp only [hodd, ↓reduceIte] at hs
          have hfin : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
          rw [hfin, type1Neighbor?_symm, hw1, Option.some.injEq] at hs; exact ⟨_, hs.symm⟩
      · rcases eq_or_ne i.1 (n - 1) with hl | hnl
        · exfalso; have : g i = g ⟨n - 1, by omega⟩ := by congr 1; exact Fin.ext hl
          rw [this, hg_last] at hw1; simp at hw1
        · have hs := hg_step i.1 (by omega)
          simp only [hi, ↓reduceIte, hw1, Option.some.injEq] at hs
          exact ⟨_, hs.symm⟩
  by_cases h4 : 4 ∣ n → (g ⟨0, by omega⟩).isLeft = true
  · exact ⟨n, hn, g, hg_inj, hg_range, hg_0, hg_last, h4, hg_step⟩
  · push Not at h4; rcases h4 with ⟨⟨l, hl4⟩, hF⟩
    have hF' : (g ⟨0, by omega⟩).isLeft = false := Bool.eq_false_iff.mpr hF
    let g' : Fin n → CTVertex := fun i ↦ g ⟨n - 1 - i.1, by omega⟩
    have hg_isL : ∀ (i : ℕ) (hi : i < n),
        (g ⟨i, hi⟩).isLeft = if i % 4 < 2 then false else true := by
      intro i hi; induction i with
      | zero => simpa using hF'
      | succ i ih =>
        have hst := hg_step i hi
        by_cases he : Even i
        · simp only [he, ↓reduceIte] at hst
          rw [hst, isLeft_type2Neighbor, ih (by omega)]
          obtain ⟨k, hk⟩ := he; have : i % 4 = 0 ∨ i % 4 = 2 := by omega
          rcases this with hm | hm <;> simp [hm, show (i + 1) % 4 = i % 4 + 1 by omega]
        · simp only [he, ↓reduceIte] at hst
          rw [type1Neighbor?_isLeft hst, ih (by omega)]
          obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
          have : i % 4 = 1 ∨ i % 4 = 3 := by omega
          rcases this with hm | hm <;> simp [hm, show (i + 1) % 4 = (i % 4 + 1) % 4 by omega]
    refine ⟨n, hn, g', fun i j hij ↦ Fin.ext (by
        have := Fin.ext_iff.mp (hg_inj hij); dsimp at this; omega),
      ?_, by simpa [g'] using hg_last, by simpa [g'] using hg_0, ?_, ?_⟩
    · rw [← hg_range]; ext v; simp only [Set.mem_range]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, hi⟩, fun ⟨i, hi⟩ ↦ ⟨⟨n - 1 - i.1, by have := i.isLt; omega⟩, by
        dsimp only [g']; rw [← hi]; congr 1; exact Fin.ext (by dsimp only; have := i.isLt; omega)⟩⟩
    · intro _; dsimp only [g']; simp only [Nat.sub_zero]; rw [hg_isL (n - 1) (by omega)]
      simp [show (n - 1) % 4 = 3 by omega]
    · intro i hi; dsimp only [g']; let j := n - 2 - i
      have hst := hg_step j (by omega)
      have hj1 : (⟨j + 1, by omega⟩ : Fin n) = ⟨n - 1 - i, by omega⟩ :=
        Fin.ext (by dsimp [j]; omega)
      have hj0 : (⟨j, by omega⟩ : Fin n) = ⟨n - 1 - (i + 1), by omega⟩ :=
        Fin.ext (by dsimp [j]; omega)
      by_cases he : Even i
      · have hje : Even j := ⟨n / 2 - 1 - i / 2, by obtain ⟨k, hk⟩ := he; dsimp [j]; omega⟩
        simp only [hje, ↓reduceIte, hj1, hj0] at hst
        simp only [he, ↓reduceIte, hst, type2Neighbor_type2Neighbor]
      · have hjo : ¬Even j := by
          obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he; intro ⟨m, hm⟩; dsimp [j] at hm; omega
        simp only [hjo, ↓reduceIte, hj1, hj0] at hst
        simp only [he, ↓reduceIte, type1Neighbor?_symm]; exact hst

private noncomputable def biWalkSeq (s₁ s₂ : ClassTranspositionSpec) (u : CTVertex) (i : ℤ) :
    CTVertex :=
  if 0 ≤ i then walkSeq s₁ s₂ u i.toNat
  else
    let m := (-i).toNat
    if Even m then (iterBwd s₁ s₂ (m / 2) u).getD u
    else type2Neighbor ((iterBwd s₁ s₂ (m / 2 + 1) u).getD u)

private lemma biWalkSeq_shift_props (s₁ s₂ : ClassTranspositionSpec)
    {C : (ctGraph s₁ s₂).ConnectedComponent} {u : CTVertex} (hu : u ∈ C.supp)
    (hnoloop : ¬∃ d, 0 < d ∧ iterFwd s₁ s₂ d u = some u)
    (hallF : ∀ k, (iterFwd s₁ s₂ k u).isSome) (hallB : ∀ k, (iterBwd s₁ s₂ k u).isSome)
    (M : ℕ) :
    let v₀ := (iterBwd s₁ s₂ M u).getD u
    v₀ ∈ C.supp ∧ (∀ k, (iterFwd s₁ s₂ k v₀).isSome) ∧
      (∀ d, 0 < d → iterFwd s₁ s₂ d v₀ ≠ some v₀) ∧
      ∀ {i : ℤ}, -(2 * (M : ℤ)) ≤ i →
        biWalkSeq s₁ s₂ u i = walkSeq s₁ s₂ v₀ (i + 2 * (M : ℤ)).toNat := by
  intro v₀
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hallB M)
  have hv₀_bwd : iterBwd s₁ s₂ M u = some v₀ := by simp [v₀, hw]
  have hv₀_fwd : iterFwd s₁ s₂ M v₀ = some u :=
    (iterFwd_eq_some_iff_iterBwd s₁ s₂ M v₀ u).mpr hv₀_bwd
  have hv₀_supp : v₀ ∈ C.supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu ⊢
    exact (SimpleGraph.ConnectedComponent.sound (iterFwd_reachable hv₀_fwd)).trans hu
  have hv₀_all : ∀ k, (iterFwd s₁ s₂ k v₀).isSome := fun k ↦ by
    by_cases hk : k ≤ M
    · exact isSome_iterFwd_of_add
        (show iterFwd s₁ s₂ (k + (M - k)) v₀ = some u by
          rw [Nat.add_sub_of_le hk, hv₀_fwd])
    · rw [show k = M + (k - M) by omega, iterFwd_add, hv₀_fwd, Option.bind_some]
      exact hallF (k - M)
  have hv₀_noloop : ∀ d, 0 < d → iterFwd s₁ s₂ d v₀ ≠ some v₀ := fun d hd hloop ↦ by
    apply hnoloop; refine ⟨d, hd, ?_⟩
    have h1 : iterFwd s₁ s₂ (d + M) v₀ = some u := by
      rw [iterFwd_add, hloop, Option.bind_some, hv₀_fwd]
    rwa [Nat.add_comm d M, iterFwd_add, hv₀_fwd, Option.bind_some] at h1
  refine ⟨hv₀_supp, hv₀_all, hv₀_noloop, ?_⟩
  intro i hi
  by_cases hi0 : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
    have hto : ((n : ℤ) + 2 * (M : ℤ)).toNat = n + 2 * M := by omega
    simp only [biWalkSeq, hi0, ↓reduceIte, hto]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hallF k)
      rw [Int.toNat_natCast, show 2 * k + 2 * M = 2 * (k + M) by ring, walkSeq_even, walkSeq_even,
        Nat.add_comm k M, iterFwd_add, hv₀_fwd, Option.bind_some, hx]; rfl
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hallF k)
      rw [Int.toNat_natCast, show 2 * k + 1 + 2 * M = 2 * (k + M) + 1 by ring, walkSeq_odd,
        walkSeq_odd, Nat.add_comm k M, iterFwd_add, hv₀_fwd, Option.bind_some, hx]; rfl
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i by omega)
    have hto_neg : (-i).toNat = m := by omega
    simp only [biWalkSeq, hi0, ↓reduceIte, hto_neg]
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hkM : k ≤ M := by omega
      have hto : (i + 2 * (M : ℤ)).toNat = 2 * (M - k) := by omega
      have hev : Even (2 * k) := even_two_mul k
      simp only [hev, ↓reduceIte, show (2 * k) / 2 = k by omega, hto, walkSeq_even]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hv₀_all (M - k))
      have hxb : iterBwd s₁ s₂ k u = some x := by
        rw [← iterFwd_eq_some_iff_iterBwd]
        have hadd : iterFwd s₁ s₂ ((M - k) + k) v₀ = some u := by
          rw [Nat.sub_add_cancel hkM, hv₀_fwd]
        rwa [iterFwd_add, hx, Option.bind_some] at hadd
      rw [hx, hxb]; rfl
    · have hkM : k + 1 ≤ M := by omega
      have hto : (i + 2 * (M : ℤ)).toNat = 2 * (M - k - 1) + 1 := by omega
      have hodd : ¬Even (2 * k + 1) := fun ⟨r, hr⟩ ↦ by omega
      simp only [hodd, ↓reduceIte, show (2 * k + 1) / 2 = k by omega, hto, walkSeq_odd]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hv₀_all (M - k - 1))
      have hxb : iterBwd s₁ s₂ (k + 1) u = some x := by
        rw [← iterFwd_eq_some_iff_iterBwd]
        have hadd : iterFwd s₁ s₂ ((M - k - 1) + (k + 1)) v₀ = some u := by
          rw [show M - k - 1 + (k + 1) = M by omega, hv₀_fwd]
        rwa [iterFwd_add, hx, Option.bind_some] at hadd
      rw [hx, hxb]; rfl

private lemma exists_biInfinitePath_of_infinite_both (s₁ s₂ : ClassTranspositionSpec)
    {C : (ctGraph s₁ s₂).ConnectedComponent} {u : CTVertex} (hu : u ∈ C.supp)
    (hnoloop : ¬∃ d, 0 < d ∧ iterFwd s₁ s₂ d u = some u)
    (hallF : ∀ k, (iterFwd s₁ s₂ k u).isSome) (hallB : ∀ k, (iterBwd s₁ s₂ k u).isSome) :
    IsBiInfinitePathParam s₁ s₂ C := by
  classical
  have hv_ex : ∃ v ∈ C.supp, v.isLeft = true ∧ (¬∃ d, 0 < d ∧ iterFwd s₁ s₂ d v = some v) ∧
      (∀ k, (iterFwd s₁ s₂ k v).isSome) ∧ (∀ k, (iterBwd s₁ s₂ k v).isSome) := by
    by_cases huL : u.isLeft = true
    · exact ⟨u, hu, huL, hnoloop, hallF, hallB⟩
    · have huF : u.isLeft = false := Bool.eq_false_iff.mpr huL
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hallF 1)
      have hw1 : fwd₂ s₁ s₂ u = some w := by simpa [iterFwd] using hw
      refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
      · rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu ⊢
        exact (SimpleGraph.ConnectedComponent.sound (fwd₂_reachable hw1)).symm.trans hu
      · rw [fwd₂_isLeft hw1, huF]; rfl
      · rintro ⟨d, hd, hloop⟩; apply hnoloop; refine ⟨d, hd, ?_⟩
        have h1d : iterFwd s₁ s₂ (1 + d) u = some w := by
          rw [iterFwd_add, hw, Option.bind_some, hloop]
        rw [Nat.add_comm 1 d, iterFwd_add, Option.bind_eq_some_iff] at h1d
        obtain ⟨z, hz, hzw⟩ := h1d
        exact (fwd₂_inj (by simpa [iterFwd] using hzw) hw1) ▸ hz
      · intro k; rw [← show iterFwd s₁ s₂ (1 + k) u = iterFwd s₁ s₂ k w by
          rw [iterFwd_add, hw, Option.bind_some]]
        exact hallF (1 + k)
      · intro k; cases k with
        | zero => simp [iterBwd]
        | succ k =>
          have hb : bwd₂ s₁ s₂ w = some u := (fwd₂_eq_some_iff_bwd₂ s₁ s₂ u w).mp hw1
          rw [Nat.add_comm k 1, iterBwd_add, show iterBwd s₁ s₂ 1 w = some u by
            simpa [iterBwd] using hb, Option.bind_some]
          exact hallB k
  rcases hv_ex with ⟨v, hv_supp, hv_left, hv_noloop, hv_allF, hv_allB⟩
  let f : ℤ → CTVertex := biWalkSeq s₁ s₂ v
  have hf_inj : Function.Injective f := by
    intro i j hij
    let M := (-i).toNat + (-j).toNat + 1
    obtain ⟨_, hall, hnoloopM, hsh⟩ :=
      biWalkSeq_shift_props s₁ s₂ hv_supp hv_noloop hv_allF hv_allB M
    have hiM : -(2 * (M : ℤ)) ≤ i := by omega
    have hjM : -(2 * (M : ℤ)) ≤ j := by omega
    dsimp only [f] at hij
    rw [hsh hiM, hsh hjM] at hij
    let m := (i + 2 * (M : ℤ)).toNat + (j + 2 * (M : ℤ)).toNat + 1
    have hi_mem : (i + 2 * (M : ℤ)).toNat ∈ {k | k < 2 * m} := by change _ < 2 * m; omega
    have hj_mem : (j + 2 * (M : ℤ)).toNat ∈ {k | k < 2 * m} := by change _ < 2 * m; omega
    have hEq := walkSeq_injOn s₁ s₂ (fun k _ ↦ hall k) (fun d hd _ ↦ hnoloopM d hd)
      hi_mem hj_mem hij
    omega
  have hf_step : ∀ i : ℤ, if Even i then f (i + 1) = type2Neighbor (f i)
      else type1Neighbor? s₁ s₂ (f i) = some (f (i + 1)) := by
    intro i
    let M := (-i).toNat + 1
    obtain ⟨_, hall, _, hsh⟩ := biWalkSeq_shift_props s₁ s₂ hv_supp hv_noloop hv_allF hv_allB M
    have hiM : -(2 * (M : ℤ)) ≤ i := by omega
    have hi1M : -(2 * (M : ℤ)) ≤ i + 1 := by omega
    have hs := walkSeq_step_of_isSome s₁ s₂ ((iterBwd s₁ s₂ M v).getD v)
      (i := (i + 2 * (M : ℤ)).toNat) (Or.inr (hall _))
    have hsucc : (i + 1 + 2 * (M : ℤ)).toNat = (i + 2 * (M : ℤ)).toNat + 1 := by omega
    have hev : Even i ↔ Even (i + 2 * (M : ℤ)).toNat := by
      rw [Int.even_iff, Nat.even_iff]; omega
    dsimp only [f]; rw [hsh hiM, hsh hi1M, hsucc]
    by_cases he : Even i
    · have he' : Even (i + 2 * (M : ℤ)).toNat := hev.mp he
      simpa only [he, he', ↓reduceIte] using hs
    · have he' : ¬Even (i + 2 * (M : ℤ)).toNat := fun h ↦ he (hev.mpr h)
      simpa only [he, he', ↓reduceIte] using hs
  have hf_supp : ∀ i, f i ∈ C.supp := fun i ↦ by
    let M := (-i).toNat + 1
    obtain ⟨hsupp, hall, _, hsh⟩ := biWalkSeq_shift_props s₁ s₂ hv_supp hv_noloop hv_allF hv_allB M
    dsimp only [f]; rw [hsh (by omega)]; exact walkSeq_mem_supp hsupp (hall _)
  refine ⟨f, hf_inj, ?_, ?_, hf_step⟩
  · apply range_eq_supp_of_closed f hf_supp
    · intro i; by_cases hi : Even i
      · have hs := hf_step i; simp only [hi, ↓reduceIte] at hs; exact ⟨_, hs⟩
      · have he : Even (i - 1) := by rw [Int.even_iff] at hi ⊢; omega
        have hs := hf_step (i - 1); simp only [he, ↓reduceIte, sub_add_cancel] at hs
        exact ⟨i - 1, by rw [hs, type2Neighbor_type2Neighbor]⟩
    · intro i w hw1; by_cases hi : Even i
      · have ho : ¬Even (i - 1) := by obtain ⟨k, hk⟩ := hi; intro ⟨m, hm⟩; omega
        have hs := hf_step (i - 1); simp only [ho, ↓reduceIte, sub_add_cancel] at hs
        rw [type1Neighbor?_symm, hw1, Option.some.injEq] at hs; exact ⟨i - 1, hs.symm⟩
      · have hs := hf_step i; simp only [hi, ↓reduceIte, hw1, Option.some.injEq] at hs
        exact ⟨i + 1, hs.symm⟩
  · simpa [f, biWalkSeq] using hv_left

private lemma exists_rayPath_of_fwd_infinite (s₁ s₂ : ClassTranspositionSpec)
    {C : (ctGraph s₁ s₂).ConnectedComponent} {w : CTVertex} (hw : w ∈ C.supp)
    (ht1 : type1Neighbor? s₁ s₂ w = none) (hallF : ∀ k, (iterFwd s₁ s₂ k w).isSome) :
    IsRayPathParam s₁ s₂ C := by
  have hnoloop : ∀ d, 0 < d → iterFwd s₁ s₂ d w ≠ some w := by
    intro d hd hloop
    rw [iterFwd_eq_some_iff_iterBwd] at hloop
    have hadd : iterBwd s₁ s₂ (1 + (d - 1)) w = some w := by
      rwa [show 1 + (d - 1) = d by omega]
    rw [iterBwd_add, Option.bind_eq_some_iff] at hadd
    obtain ⟨z, hz, -⟩ := hadd
    simp only [iterBwd, Option.bind_some, bwd₂, ht1, Option.map_none] at hz
    simp at hz
  let f : ℕ → CTVertex := walkSeq s₁ s₂ w
  have hf_inj : Function.Injective f := fun i j hij ↦
    walkSeq_injOn s₁ s₂ (fun k _ ↦ hallF k) (fun d hd _ ↦ hnoloop d hd)
      (by simp; omega : i ∈ {k | k < 2 * (i + j + 1)})
      (by simp; omega : j ∈ {k | k < 2 * (i + j + 1)}) hij
  have hf_step : ∀ i : ℕ, if Even i then f (i + 1) = type2Neighbor (f i)
      else type1Neighbor? s₁ s₂ (f i) = some (f (i + 1)) :=
    fun i ↦ walkSeq_step_of_isSome s₁ s₂ w (Or.inr (hallF _))
  refine ⟨f, hf_inj, ?_, by simpa [f] using ht1, hf_step⟩
  apply range_eq_supp_of_closed f (fun i ↦ walkSeq_mem_supp hw (hallF _))
  · intro i; by_cases hi : Even i
    · have hs := hf_step i; simp only [hi, ↓reduceIte] at hs; exact ⟨_, hs⟩
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hi
      refine ⟨i - 1, ?_⟩
      dsimp only [f]; rw [hk, show 2 * k + 1 - 1 = 2 * k by omega, walkSeq_odd, walkSeq_even,
        type2Neighbor_type2Neighbor]
  · intro i z hz1; by_cases hi : Even i
    · rcases eq_or_ne i 0 with rfl | hi0
      · simp only [f, walkSeq_zero, ht1] at hz1; simp at hz1
      · have ho : ¬Even (i - 1) := by obtain ⟨k, hk⟩ := hi; intro ⟨m, hm⟩; omega
        have hs := hf_step (i - 1)
        simp only [ho, ↓reduceIte, show i - 1 + 1 = i by omega] at hs
        rw [type1Neighbor?_symm, hz1, Option.some.injEq] at hs; exact ⟨i - 1, hs.symm⟩
    · have hs := hf_step i; simp only [hi, ↓reduceIte, hz1, Option.some.injEq] at hs
      exact ⟨i + 1, hs.symm⟩

private lemma exists_rayPath_of_one_sided (s₁ s₂ : ClassTranspositionSpec)
    {C : (ctGraph s₁ s₂).ConnectedComponent} {u : CTVertex} (hu : u ∈ C.supp)
    (hcases : (∃ k, iterBwd s₁ s₂ k u = none) ∧ (∀ k, (iterFwd s₁ s₂ k u).isSome) ∨
      (∃ k, iterFwd s₁ s₂ k u = none) ∧ (∀ k, (iterBwd s₁ s₂ k u).isSome)) :
    IsRayPathParam s₁ s₂ C := by
  classical
  rcases hcases with ⟨hbwd, hallF⟩ | ⟨hfwd, hallB⟩
  · let kB := Nat.find hbwd
    have hkB_none : iterBwd s₁ s₂ kB u = none := Nat.find_spec hbwd
    have hkB_pos : 0 < kB := by
      by_contra h0; rw [show kB = 0 by omega, iterBwd] at hkB_none; simp at hkB_none
    obtain ⟨v₀, hv₀⟩ := Option.isSome_iff_exists.mp
      (Option.ne_none_iff_isSome.mp (Nat.find_min hbwd (m := kB - 1) (by omega)))
    have ht1 : type1Neighbor? s₁ s₂ v₀ = none := by
      have h1 : bwd₂ s₁ s₂ v₀ = none := by
        rw [show kB = (kB - 1) + 1 by omega, iterBwd, hv₀, Option.bind_some] at hkB_none
        exact hkB_none
      simpa [bwd₂, Option.map_eq_none_iff] using h1
    have hv₀_fwd : iterFwd s₁ s₂ (kB - 1) v₀ = some u :=
      (iterFwd_eq_some_iff_iterBwd s₁ s₂ (kB - 1) v₀ u).mpr hv₀
    have hv₀_supp : v₀ ∈ C.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu ⊢
      exact (SimpleGraph.ConnectedComponent.sound (iterFwd_reachable hv₀_fwd)).trans hu
    have hv₀_all : ∀ k, (iterFwd s₁ s₂ k v₀).isSome := fun k ↦ by
      by_cases hk : k ≤ kB - 1
      · exact isSome_iterFwd_of_add
          (show iterFwd s₁ s₂ (k + (kB - 1 - k)) v₀ = some u by
            rw [Nat.add_sub_of_le hk, hv₀_fwd])
      · rw [show k = (kB - 1) + (k - (kB - 1)) by omega, iterFwd_add, hv₀_fwd, Option.bind_some]
        exact hallF (k - (kB - 1))
    exact exists_rayPath_of_fwd_infinite s₁ s₂ hv₀_supp ht1 hv₀_all
  · let kF := Nat.find hfwd
    have hkF_none : iterFwd s₁ s₂ kF u = none := Nat.find_spec hfwd
    have hkF_pos : 0 < kF := by
      by_contra h0; rw [show kF = 0 by omega, iterFwd] at hkF_none; simp at hkF_none
    obtain ⟨v_last, hv_last⟩ := Option.isSome_iff_exists.mp
      (Option.ne_none_iff_isSome.mp (Nat.find_min hfwd (m := kF - 1) (by omega)))
    have ht1 : type1Neighbor? s₁ s₂ (type2Neighbor v_last) = none := by
      have h1 : fwd₂ s₁ s₂ v_last = none := by
        rw [show kF = (kF - 1) + 1 by omega, iterFwd, hv_last, Option.bind_some] at hkF_none
        exact hkF_none
      exact h1
    have hv_supp : type2Neighbor v_last ∈ C.supp := by
      have hv_supp' : v_last ∈ C.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu ⊢
        exact (SimpleGraph.ConnectedComponent.sound (iterFwd_reachable hv_last)).symm.trans hu
      exact C.mem_supp_of_adj_mem_supp hv_supp' (ctGraph_adj_type2Neighbor s₁ s₂ v_last)
    have hv_bwd : iterBwd s₁ s₂ (kF - 1) v_last = some u :=
      (iterFwd_eq_some_iff_iterBwd s₁ s₂ (kF - 1) u v_last).mp hv_last
    have hallF_w : ∀ k, (iterFwd s₁ s₂ k (type2Neighbor v_last)).isSome := fun k ↦ by
      have hbk : (iterBwd s₁ s₂ k v_last).isSome := by
        by_cases hk : k ≤ kF - 1
        · rw [show kF - 1 = k + (kF - 1 - k) by omega, iterBwd_add,
            Option.bind_eq_some_iff] at hv_bwd
          obtain ⟨z, hz, -⟩ := hv_bwd; exact Option.isSome_iff_exists.mpr ⟨z, hz⟩
        · rw [show k = (kF - 1) + (k - (kF - 1)) by omega, iterBwd_add, hv_bwd, Option.bind_some]
          exact hallB (k - (kF - 1))
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hbk
      exact Option.isSome_iff_exists.mpr
        ⟨type2Neighbor z, (iterBwd_eq_some_iff_iterFwd_type2 s₁ s₂ k v_last z).mp hz⟩
    exact exists_rayPath_of_fwd_infinite s₁ s₂ hv_supp ht1 hallF_w

/-! ### 4. Main classification theorem and degree summary -/

/-- Every connected component of `ctGraph s₁ s₂` matches a unique `ComponentKind` (a $4l$-cycle,
an even finite path, a bi-infinite path, or a one-way infinite ray). -/
theorem component_classification (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) :
    ∃ k : ComponentKind, MatchesKind s₁ s₂ C k := by
  obtain ⟨u, hu⟩ := C.nonempty_supp
  by_cases hloop : ∃ d, 0 < d ∧ iterFwd s₁ s₂ d u = some u
  · obtain ⟨l, hl, hparam⟩ := exists_cycle_of_iterFwd_loop s₁ s₂ hu hloop
    exact ⟨.finiteCycle l hl, hparam⟩
  · by_cases hallF : ∀ k, (iterFwd s₁ s₂ k u).isSome
    · by_cases hallB : ∀ k, (iterBwd s₁ s₂ k u).isSome
      · exact ⟨.biInfinitePath,
          exists_biInfinitePath_of_infinite_both s₁ s₂ hu hloop hallF hallB⟩
      · have hbwd : ∃ k, iterBwd s₁ s₂ k u = none := by
          push Not at hallB; obtain ⟨k, hk⟩ := hallB
          exact ⟨k, Option.not_isSome_iff_eq_none.mp hk⟩
        exact ⟨.rayPath, exists_rayPath_of_one_sided s₁ s₂ hu (Or.inl ⟨hbwd, hallF⟩)⟩
    · have hfwd : ∃ k, iterFwd s₁ s₂ k u = none := by
        push Not at hallF; obtain ⟨k, hk⟩ := hallF
        exact ⟨k, Option.not_isSome_iff_eq_none.mp hk⟩
      by_cases hallB : ∀ k, (iterBwd s₁ s₂ k u).isSome
      · exact ⟨.rayPath, exists_rayPath_of_one_sided s₁ s₂ hu (Or.inr ⟨hfwd, hallB⟩)⟩
      · have hbwd : ∃ k, iterBwd s₁ s₂ k u = none := by
          push Not at hallB; obtain ⟨k, hk⟩ := hallB
          exact ⟨k, Option.not_isSome_iff_eq_none.mp hk⟩
        obtain ⟨n, hn, hparam⟩ := exists_finitePath_of_terminates_both s₁ s₂ hu hloop hfwd hbwd
        exact ⟨.finitePath n hn, hparam⟩

/-- The unique `ComponentKind` of a connected component `C` of `ctGraph s₁ s₂`. -/
noncomputable def componentKind (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) : ComponentKind :=
  Classical.choose (component_classification s₁ s₂ C)

theorem componentKind_spec (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) :
    MatchesKind s₁ s₂ C (componentKind s₁ s₂ C) :=
  Classical.choose_spec (component_classification s₁ s₂ C)

theorem componentKind_eq_of_matchesKind (s₁ s₂ : ClassTranspositionSpec)
    {C : (ctGraph s₁ s₂).ConnectedComponent} {k : ComponentKind}
    (hk : MatchesKind s₁ s₂ C k) : componentKind s₁ s₂ C = k :=
  MatchesKind_unique s₁ s₂ C (componentKind_spec s₁ s₂ C) hk

/-- Degree-1 and cardinality summary of each connected component according to `componentKind`. -/
theorem component_classification_degree (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) :
    match componentKind s₁ s₂ C with
    | .finiteCycle l _ => C.supp.Finite ∧ C.supp.ncard = 4 * l ∧
        {v ∈ C.supp | ((ctGraph s₁ s₂).neighborSet v).ncard = 1} = ∅
    | .finitePath n _ => C.supp.Finite ∧ C.supp.ncard = n ∧
        {v ∈ C.supp | ((ctGraph s₁ s₂).neighborSet v).ncard = 1}.ncard = 2
    | .biInfinitePath => C.supp.Infinite ∧
        {v ∈ C.supp | ((ctGraph s₁ s₂).neighborSet v).ncard = 1} = ∅
    | .rayPath => C.supp.Infinite ∧
        {v ∈ C.supp | ((ctGraph s₁ s₂).neighborSet v).ncard = 1}.ncard = 1 := by
  generalize hk : componentKind s₁ s₂ C = k
  have hspec : MatchesKind s₁ s₂ C k := hk ▸ componentKind_spec s₁ s₂ C
  cases k <;> exact matchesKind_deg_summary s₁ s₂ hspec

end Papers.arxiv_2409_13341
