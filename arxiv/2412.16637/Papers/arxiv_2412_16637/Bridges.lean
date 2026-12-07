module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pavel Pudlák, Vojtěch Rödl, and William J. Wesley, "A lower bound on the Ramsey number
R_k(k+1,k+1)", arXiv:2412.16637v4, https://arxiv.org/abs/2412.16637 (also published in Advances in
Combinatorics 2026:3, DOI: 10.19086/aic.2026.3). Original paper copyright (c) 2024–2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.Defs

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bridge Hypergraphs and Explicit `2`-Colorings

This module formalizes the `n`-bridge hypergraphs on `[q]^n` (`Fin n → Fin q`) studied by Pudlák,
Rödl, and Wesley in `arXiv:2412.16637v4` to establish tower-type lower bounds on the hypergraph
Ramsey number `R_k(k + 1, k + 1)`.

For `a, b : Fin n → Fin q` disagreeing at every coordinate (`∀ i, a i ≠ b i`), the `n`-bridge
between `a` and `b` consists of the `n + 1` prefix-suffix hybrids `bridgeVertex a b j`
(`0 ≤ j ≤ n`) flipping coordinates from `a` to `b` from right to left. The bridge hypergraph
`bridgeHypergraph q n` is the `(n + 1)`-uniform spanning `Hypergraph (Fin n → Fin q)` whose
hyperedges are all `n`-bridges.

## Main declarations

- `Hypergraph.Bridge.bridgeVertex`, `Hypergraph.Bridge.bridgeSet`, `Hypergraph.Bridge.IsBridge`,
  `Hypergraph.Bridge.bridgeHypergraph`, `Hypergraph.Bridge.IsTwoColorable`: `n`-bridges, the
  `(n + 1)`-uniform bridge hypergraph on `Fin n → Fin q`, and its `2`-colorability predicate.
- `Hypergraph.Bridge.wesleyColoring`, `Hypergraph.Bridge.isProperColoring_wesleyColoring`,
  `Hypergraph.Bridge.wesleyColoring_case3_first_four_counterexample`,
  `Hypergraph.Bridge.isTwoColorable_three_four`,
  `Hypergraph.Bridge.isTwoColorable_three_of_four_le`: Wesley's explicit `ZMod 3` `2`-coloring of
  `\mathcal{B}_4`, `4`-vertex witness for Case 3, and `2`-colorability of `\mathcal{B}_n` for
  `4 ≤ n`.
- `Hypergraph.Bridge.EndsMonoBridge`, `Hypergraph.Bridge.slice`,
  `Hypergraph.Bridge.sub_one_le_card_endsMonoBridge_one`,
  `Hypergraph.Bridge.sum_card_endsMonoBridge_slice_le`,
  `Hypergraph.Bridge.sq_sub_one_le_card_endsMonoBridge_two`,
  `Hypergraph.Bridge.pow_add_pow_le_card_endsMonoBridge_add`: recursive characterization and sharp
  inductive counting bounds for endpoints of monochromatic bridges.
- `Hypergraph.Bridge.not_isTwoColorable_of_le`, `Hypergraph.Bridge.not_isTwoColorable_three_two`,
  `Hypergraph.Bridge.not_isTwoColorable_three_three`,
  `Hypergraph.Bridge.not_isTwoColorable_four_four`,
  `Hypergraph.Bridge.least_twoColorable_three`: computer-free non-`2`-colorability for
  `3 ≤ q, 2 ≤ n ≤ q` and minimality of `n = 4` for `\mathcal{B}_n`.

## Source correspondence

- Section 3 (`on_ramsey4.tex`, lines 187–193) & Section 4 (`on_ramsey4.tex`, lines 258–277):
  `Hypergraph.Bridge.bridgeVertex`, `Hypergraph.Bridge.bridgeSet`, `Hypergraph.Bridge.IsBridge`,
  `Hypergraph.Bridge.bridgeHypergraph`, `Hypergraph.Bridge.IsTwoColorable`.
- Section 3, Lemma 3.2 (`on_ramsey4.tex`, lines 206–243): `Hypergraph.Bridge.wesleyColoring`,
  `Hypergraph.Bridge.isProperColoring_wesleyColoring`,
  `Hypergraph.Bridge.wesleyColoring_case3_first_four_counterexample`,
  `Hypergraph.Bridge.isTwoColorable_three_four`,
  `Hypergraph.Bridge.isTwoColorable_three_of_four_le`.
- Section 4 (`on_ramsey4.tex`, lines 270–277): `Hypergraph.Bridge.not_isTwoColorable_of_le`,
  `Hypergraph.Bridge.not_isTwoColorable_three_two`,
  `Hypergraph.Bridge.not_isTwoColorable_three_three`,
  `Hypergraph.Bridge.not_isTwoColorable_four_four`,
  `Hypergraph.Bridge.least_twoColorable_three`.
-/

public section

open scoped Finset _root_.Hypergraph

namespace Papers.«arxiv_2412_16637»

namespace Hypergraph.Bridge

section Defs

/-- The `j`-th vertex (`j : Fin (n + 1)`) of the `n`-bridge from `a` to `b` in `Fin n → Fin q`,
taking coordinates `< n - j` from `a` and the remaining `j` suffix coordinates from `b`. -/
def bridgeVertex {q n : ℕ} (a b : Fin n → Fin q) (j : Fin (n + 1)) : Fin n → Fin q :=
  fun i ↦ if i.1 + j.1 < n then a i else b i

/-- Definitional equality for `Hypergraph.Bridge.bridgeVertex`. -/
lemma bridgeVertex_def {q n : ℕ} (a b : Fin n → Fin q) (j : Fin (n + 1)) :
    bridgeVertex a b j = fun i ↦ if i.1 + j.1 < n then a i else b i := by rfl

/-- Coordinate evaluation of `Hypergraph.Bridge.bridgeVertex`. -/
@[grind =]
theorem bridgeVertex_apply {q n : ℕ} (a b : Fin n → Fin q) (j : Fin (n + 1)) (i : Fin n) :
    bridgeVertex a b j i = if i.1 + j.1 < n then a i else b i := by rfl

@[simp, grind =]
theorem bridgeVertex_zero {q n : ℕ} (a b : Fin n → Fin q) : bridgeVertex a b 0 = a := by
  ext i; simp [bridgeVertex_apply]

@[simp, grind =]
theorem bridgeVertex_last {q n : ℕ} (a b : Fin n → Fin q) :
    bridgeVertex a b (Fin.last n) = b := by
  ext i; rw [bridgeVertex_apply, Fin.val_last]; split_ifs <;> omega

/-- When `a` and `b` disagree at every coordinate, `bridgeVertex a b` is injective. -/
theorem bridgeVertex_injective {q n : ℕ} {a b : Fin n → Fin q} (hab : ∀ i, a i ≠ b i) :
    Function.Injective (bridgeVertex a b) := by
  intro j₁ j₂ h
  by_contra hne
  wlog hlt : j₁.1 < j₂.1 generalizing j₁ j₂
  · exact this h.symm (Ne.symm hne) (by omega)
  have hi := congrFun h ⟨n - 1 - j₁.1, by omega⟩
  simp only [bridgeVertex_apply] at hi
  split_ifs at hi with h1 h2
  · omega
  · exact hab ⟨n - 1 - j₁.1, by omega⟩ hi
  · omega
  · omega

/-- The set `Set.range (bridgeVertex a b)` of `n + 1` vertices forming the `n`-bridge from `a` to
`b`. -/
def bridgeSet {q n : ℕ} (a b : Fin n → Fin q) : Set (Fin n → Fin q) :=
  Set.range (bridgeVertex a b)

/-- Definitional equality for `Hypergraph.Bridge.bridgeSet`. -/
lemma bridgeSet_def {q n : ℕ} (a b : Fin n → Fin q) :
    bridgeSet a b = Set.range (bridgeVertex a b) := by rfl

@[simp, grind =]
theorem mem_bridgeSet_iff {q n : ℕ} {a b v : Fin n → Fin q} :
    v ∈ bridgeSet a b ↔ ∃ j : Fin (n + 1), bridgeVertex a b j = v := by rfl

/-- Every `bridgeVertex a b j` belongs to `bridgeSet a b`. -/
theorem bridgeVertex_mem_bridgeSet {q n : ℕ} (a b : Fin n → Fin q) (j : Fin (n + 1)) :
    bridgeVertex a b j ∈ bridgeSet a b := ⟨j, rfl⟩

/-- When `∀ i, a i ≠ b i`, `bridgeSet a b` has natural cardinality `n + 1`. -/
theorem ncard_bridgeSet {q n : ℕ} {a b : Fin n → Fin q} (hab : ∀ i, a i ≠ b i) :
    (bridgeSet a b).ncard = n + 1 := by
  rw [bridgeSet_def, Set.ncard_range_of_injective (bridgeVertex_injective hab), Nat.card_fin]

/-- Predicate characterizing `n`-bridges in `Fin n → Fin q`: sets `bridgeSet a b` with
`∀ i, a i ≠ b i`. -/
def IsBridge {q n : ℕ} (e : Set (Fin n → Fin q)) : Prop :=
  ∃ a b : Fin n → Fin q, (∀ i, a i ≠ b i) ∧ e = bridgeSet a b

/-- Definitional equivalence for `Hypergraph.Bridge.IsBridge`. -/
lemma isBridge_def {q n : ℕ} (e : Set (Fin n → Fin q)) :
    IsBridge e ↔ ∃ a b : Fin n → Fin q, (∀ i, a i ≠ b i) ∧ e = bridgeSet a b := by rfl

/-- `bridgeSet a b` is an `n`-bridge whenever `∀ i, a i ≠ b i`. -/
theorem isBridge_bridgeSet {q n : ℕ} {a b : Fin n → Fin q} (hab : ∀ i, a i ≠ b i) :
    IsBridge (bridgeSet a b) := ⟨a, b, hab, rfl⟩

/-- The `n`-bridge hypergraph `\mathcal{B}_n^q` on vertex set `Set.univ : Set (Fin n → Fin q)`
whose hyperedges are all `n`-bridges. -/
def bridgeHypergraph (q n : ℕ) : Hypergraph (Fin n → Fin q) where
  vertexSet := Set.univ
  edgeSet := {e | IsBridge e}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional equality for `Hypergraph.Bridge.bridgeHypergraph`. -/
lemma bridgeHypergraph_def (q n : ℕ) :
    bridgeHypergraph q n = ⟨Set.univ, {e | IsBridge e}, fun _ _ ↦ Set.subset_univ _⟩ := by rfl

@[simp, grind =]
theorem bridgeHypergraph_vertexSet (q n : ℕ) : V(bridgeHypergraph q n) = Set.univ := by rfl

/-- Edge set of `Hypergraph.Bridge.bridgeHypergraph`. -/
theorem bridgeHypergraph_edgeSet (q n : ℕ) : E(bridgeHypergraph q n) = {e | IsBridge e} := by rfl

@[simp, grind =]
theorem mem_bridgeHypergraph_edgeSet_iff {q n : ℕ} {e : Set (Fin n → Fin q)} :
    e ∈ E(bridgeHypergraph q n) ↔ IsBridge e := by rfl

/-- The `n`-bridge hypergraph `bridgeHypergraph q n` is `(n + 1)`-uniform. -/
theorem isUniform_bridgeHypergraph (q n : ℕ) : (bridgeHypergraph q n).IsUniform (n + 1) := by
  rintro _ ⟨a, b, hab, rfl⟩
  exact ⟨Set.toFinite _, ncard_bridgeSet hab⟩

@[simp, grind =]
theorem isProperColoring_bridgeHypergraph_iff {q n : ℕ} {C : Type*} {ψ : (Fin n → Fin q) → C} :
    (bridgeHypergraph q n).IsProperColoring ψ ↔
      ∀ a b : Fin n → Fin q, (∀ i, a i ≠ b i) →
        ∃ j₁ j₂ : Fin (n + 1), ψ (bridgeVertex a b j₁) ≠ ψ (bridgeVertex a b j₂) := by
  rw [_root_.Hypergraph.isProperColoring_def]
  constructor
  · intro h a b hab
    obtain ⟨_, ⟨j₁, rfl⟩, _, ⟨j₂, rfl⟩, hne⟩ := h (bridgeSet a b) (isBridge_bridgeSet hab)
    exact ⟨j₁, j₂, hne⟩
  · rintro h _ ⟨a, b, hab, rfl⟩
    obtain ⟨j₁, j₂, hne⟩ := h a b hab
    exact ⟨bridgeVertex a b j₁, ⟨j₁, rfl⟩, bridgeVertex a b j₂, ⟨j₂, rfl⟩, hne⟩

/-- `IsTwoColorable q n` holds when `bridgeHypergraph q n` admits a proper `2`-coloring
`ψ : (Fin n → Fin q) → Fin 2` with no monochromatic `n`-bridge. -/
def IsTwoColorable (q n : ℕ) : Prop :=
  ∃ ψ : (Fin n → Fin q) → Fin 2, (bridgeHypergraph q n).IsProperColoring ψ

/-- Definitional equivalence for `Hypergraph.Bridge.IsTwoColorable`. -/
lemma isTwoColorable_def (q n : ℕ) :
    IsTwoColorable q n ↔
      ∃ ψ : (Fin n → Fin q) → Fin 2, (bridgeHypergraph q n).IsProperColoring ψ := by rfl

@[simp, grind =]
theorem isTwoColorable_iff {q n : ℕ} :
    IsTwoColorable q n ↔
      ∃ ψ : (Fin n → Fin q) → Fin 2, ∀ a b : Fin n → Fin q, (∀ i, a i ≠ b i) →
        ∃ j₁ j₂ : Fin (n + 1), ψ (bridgeVertex a b j₁) ≠ ψ (bridgeVertex a b j₂) := by
  simp [isTwoColorable_def]

/-- Projecting onto the first `m` coordinates lifts any proper `2`-coloring of
`bridgeHypergraph q m` to `bridgeHypergraph q n` for `m ≤ n`. -/
theorem IsTwoColorable.mono_right {q m n : ℕ} (hmn : m ≤ n) (h : IsTwoColorable q m) :
    IsTwoColorable q n := by
  rw [isTwoColorable_iff] at h ⊢
  obtain ⟨ψ, hψ⟩ := h
  let π : (Fin n → Fin q) → (Fin m → Fin q) := fun v k ↦ v ⟨k.1, by omega⟩
  refine ⟨fun v ↦ ψ (π v), fun a b hab ↦ ?_⟩
  obtain ⟨j₁, j₂, hne⟩ := hψ (π a) (π b) (fun k ↦ hab ⟨k.1, by omega⟩)
  have hproj : ∀ j : Fin (m + 1),
      π (bridgeVertex a b ⟨n - m + j.1, by omega⟩) = bridgeVertex (π a) (π b) j := fun j ↦ by
    ext k; simp only [π, bridgeVertex_apply]; split_ifs <;> omega
  refine ⟨⟨n - m + j₁.1, by omega⟩, ⟨n - m + j₂.1, by omega⟩, ?_⟩
  dsimp only; rwa [hproj j₁, hproj j₂]

/-- For `q = 2` and `1 ≤ n`, `bridgeHypergraph 2 n` is `2`-colorable via the first coordinate,
witnessing sharpness of `3 ≤ q` in `not_isTwoColorable_of_le`. -/
theorem isTwoColorable_two {n : ℕ} (hn : 1 ≤ n) : IsTwoColorable 2 n := by
  rw [isTwoColorable_iff]
  exact ⟨fun v ↦ v ⟨0, hn⟩, fun a b hab ↦ ⟨0, Fin.last n, by simp [hab ⟨0, hn⟩]⟩⟩

end Defs

section WesleyColoring

/-- Wesley's explicit `2`-coloring of `(Fin 4 → Fin 3)`, assigning color `0` when either
`v 0 + v 1 + v 2 + v 3 ≡ 0 (mod 3)` or `v 0 + v 2 ≡ 0 (mod 3)`, and color `1` otherwise. -/
def wesleyColoring : (Fin 4 → Fin 3) → Fin 2 :=
  fun v ↦ if ((v 0).1 + (v 1).1 + (v 2).1 + (v 3).1) % 3 = 0 ∨ ((v 0).1 + (v 2).1) % 3 = 0
    then 0 else 1

/-- Definitional equality for `Hypergraph.Bridge.wesleyColoring`. -/
lemma wesleyColoring_def :
    wesleyColoring = fun v ↦
      if ((v 0).1 + (v 1).1 + (v 2).1 + (v 3).1) % 3 = 0 ∨ ((v 0).1 + (v 2).1) % 3 = 0
      then 0 else 1 := by rfl

@[simp, grind =]
theorem wesleyColoring_apply (v : Fin 4 → Fin 3) :
    wesleyColoring v =
      if ((v 0).1 + (v 1).1 + (v 2).1 + (v 3).1) % 3 = 0 ∨ ((v 0).1 + (v 2).1) % 3 = 0
      then 0 else 1 := by rfl

private lemma fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma fin_two_eq_one_iff_ne_zero (x : Fin 2) : x = 1 ↔ x ≠ 0 := by fin_cases x <;> decide

private lemma zmod3_cast_ne {x y : Fin 3} (h : x ≠ y) : (x.1 : ZMod 3) ≠ (y.1 : ZMod 3) := by
  intro heq
  have hm := (ZMod.natCast_eq_natCast_iff' x.1 y.1 3).mp heq
  rw [Nat.mod_eq_of_lt x.2, Nat.mod_eq_of_lt y.2] at hm
  exact h (Fin.ext hm)

private lemma nat_mod_three_eq_zero_iff (m : ℕ) : m % 3 = 0 ↔ (m : ZMod 3) = 0 := by
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

private lemma wesleyColoring_eq_zero_iff (v : Fin 4 → Fin 3) :
    wesleyColoring v = 0 ↔
      ((v 0).1 : ZMod 3) + (v 1).1 + (v 2).1 + (v 3).1 = 0 ∨
        ((v 0).1 : ZMod 3) + (v 2).1 = 0 := by
  rw [wesleyColoring_apply, ite_eq_left_iff]
  simp only [show (1 : Fin 2) ≠ 0 by decide, imp_false, Decidable.not_not,
    nat_mod_three_eq_zero_iff]
  push_cast; rfl

private lemma wesleyColoring_eq_one_iff (v : Fin 4 → Fin 3) :
    wesleyColoring v = 1 ↔
      ((v 0).1 : ZMod 3) + (v 1).1 + (v 2).1 + (v 3).1 ≠ 0 ∧
        ((v 0).1 : ZMod 3) + (v 2).1 ≠ 0 := by
  rw [fin_two_eq_one_iff_ne_zero, ne_eq, wesleyColoring_eq_zero_iff, not_or]

private lemma zmod3_trichotomy (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = -1 := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (by change (2 : ZMod 3) = -1; linear_combination h3))

private lemma zmod3_eq_neg_of_ne {x y : ZMod 3} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    y = -x := by
  rcases zmod3_trichotomy x with rfl | rfl | rfl <;>
    rcases zmod3_trichotomy y with rfl | rfl | rfl <;> simp_all

private lemma zmod3_eq_zero_of_two_mul {x : ZMod 3} (h : 2 * x = 0) : x = 0 := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  linear_combination 2 * h - x * h3

/-- Wesley's coloring `wesleyColoring` is a proper `2`-coloring of the `4`-bridge hypergraph
`bridgeHypergraph 3 4` on `Fin 4 → Fin 3`, proved algebraically over `ZMod 3`. -/
theorem isProperColoring_wesleyColoring :
    (bridgeHypergraph 3 4).IsProperColoring wesleyColoring := by
  rw [isProperColoring_bridgeHypergraph_iff]
  intro a b hab
  by_contra! hmono
  have hj : ∀ j : Fin 5, wesleyColoring (bridgeVertex a b j) = wesleyColoring a :=
    fun j ↦ by simpa using hmono j 0
  let α : Fin 4 → ZMod 3 := fun i ↦ (a i).1
  let β : Fin 4 → ZMod 3 := fun i ↦ (b i).1
  have hne : ∀ i : Fin 4, α i ≠ β i := fun i ↦ zmod3_cast_ne (hab i)
  rcases fin_two_eq_zero_or_one (wesleyColoring a) with ha0 | ha1
  · -- Cases 1 and 2: `wesleyColoring a = 0`.
    have h0_a := (wesleyColoring_eq_zero_iff a).mp ha0
    have h0_1 := (wesleyColoring_eq_zero_iff (bridgeVertex a b 1)).mp ((hj 1).trans ha0)
    have h0_2 := (wesleyColoring_eq_zero_iff (bridgeVertex a b 2)).mp ((hj 2).trans ha0)
    have h0_3 := (wesleyColoring_eq_zero_iff (bridgeVertex a b 3)).mp ((hj 3).trans ha0)
    change α 0 + α 1 + α 2 + α 3 = 0 ∨ α 0 + α 2 = 0 at h0_a
    change α 0 + α 1 + α 2 + β 3 = 0 ∨ α 0 + α 2 = 0 at h0_1
    change α 0 + α 1 + β 2 + β 3 = 0 ∨ α 0 + β 2 = 0 at h0_2
    change α 0 + β 1 + β 2 + β 3 = 0 ∨ α 0 + β 2 = 0 at h0_3
    have ht0 : α 0 + α 2 = 0 := h0_a.elim
      (fun hs0 ↦ h0_1.resolve_left fun hs1 ↦ hne 3 (by linear_combination hs0 - hs1)) id
    have ht2 : α 0 + β 2 ≠ 0 := fun ht2 ↦ hne 2 (by linear_combination ht0 - ht2)
    have hs2 : α 0 + α 1 + β 2 + β 3 = 0 := h0_2.resolve_right ht2
    have hs3 : α 0 + β 1 + β 2 + β 3 = 0 := h0_3.resolve_right ht2
    exact hne 1 (by linear_combination hs2 - hs3)
  · -- Case 3: `wesleyColoring a = 1`.
    have h1_0 := (wesleyColoring_eq_one_iff a).mp ha1
    have h1_1 := (wesleyColoring_eq_one_iff (bridgeVertex a b 1)).mp ((hj 1).trans ha1)
    have h1_2 := (wesleyColoring_eq_one_iff (bridgeVertex a b 2)).mp ((hj 2).trans ha1)
    have h1_3 := (wesleyColoring_eq_one_iff (bridgeVertex a b 3)).mp ((hj 3).trans ha1)
    have h1_4 := (wesleyColoring_eq_one_iff (bridgeVertex a b 4)).mp ((hj 4).trans ha1)
    change α 0 + α 1 + α 2 + α 3 ≠ 0 ∧ α 0 + α 2 ≠ 0 at h1_0
    change α 0 + α 1 + α 2 + β 3 ≠ 0 ∧ α 0 + α 2 ≠ 0 at h1_1
    change α 0 + α 1 + β 2 + β 3 ≠ 0 ∧ α 0 + β 2 ≠ 0 at h1_2
    change α 0 + β 1 + β 2 + β 3 ≠ 0 ∧ α 0 + β 2 ≠ 0 at h1_3
    change β 0 + β 1 + β 2 + β 3 ≠ 0 ∧ β 0 + β 2 ≠ 0 at h1_4
    set c : ZMod 3 := α 0 + α 1 + α 2 + α 3
    set d : ZMod 3 := α 0 + α 2
    have hs1 : α 0 + α 1 + α 2 + β 3 = -c :=
      zmod3_eq_neg_of_ne h1_0.1 h1_1.1 (fun h ↦ hne 3 (add_left_cancel h))
    have hs2 : α 0 + α 1 + β 2 + β 3 = c :=
      (zmod3_eq_neg_of_ne h1_1.1 h1_2.1 (fun h ↦ hne 2 (by linear_combination h))).trans
        (by rw [hs1, neg_neg])
    have hs3 : α 0 + β 1 + β 2 + β 3 = -c :=
      (zmod3_eq_neg_of_ne h1_2.1 h1_3.1 (fun h ↦ hne 1 (by linear_combination h))).trans
        (by rw [hs2])
    have hs4 : β 0 + β 1 + β 2 + β 3 = c :=
      (zmod3_eq_neg_of_ne h1_3.1 h1_4.1 (fun h ↦ hne 0 (by linear_combination h))).trans
        (by rw [hs3, neg_neg])
    have ht2 : α 0 + β 2 = -d :=
      zmod3_eq_neg_of_ne h1_0.2 h1_2.2 (fun h ↦ hne 2 (add_left_cancel h))
    have ht4 : β 0 + β 2 = d :=
      (zmod3_eq_neg_of_ne h1_2.2 h1_4.2 (fun h ↦ hne 0 (add_right_cancel h))).trans
        (by rw [ht2, neg_neg])
    have hcd : c + d = 0 := zmod3_eq_zero_of_two_mul (by linear_combination -hs2 + hs1 + ht2)
    have hcd' : c - d = 0 :=
      zmod3_eq_zero_of_two_mul (by linear_combination -hs4 + hs3 + ht4 - ht2)
    exact h1_0.1 (zmod3_eq_zero_of_two_mul (by linear_combination hcd + hcd'))

/-- Existence of coordinate-disjoint vectors `a, b : Fin 4 → Fin 3` (`a = (0, 0, 2, 2)`,
`b = (1, 1, 1, 0)`) whose first four bridge vertices `j = 0, 1, 2, 3` all receive color `1` under
`wesleyColoring`, with `a 1 + b 3 = 0` and `a 1 + a 3 ≠ 0` in `ZMod 3`, showing that ruling out
color-`1` monochromatic `4`-bridges requires inspecting the fifth bridge vertex `j = 4`. -/
theorem wesleyColoring_case3_first_four_counterexample :
    ∃ a b : Fin 4 → Fin 3,
      (∀ i : Fin 4, a i ≠ b i) ∧
      (∀ j : Fin 4, wesleyColoring (bridgeVertex a b j.castSucc) = 1) ∧
      (((a 1).1 : ZMod 3) + (b 3).1 = 0) ∧
      (((a 1).1 : ZMod 3) + (a 3).1 ≠ 0) := by
  let a : Fin 4 → Fin 3 := fun i ↦ match i with | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 2
  let b : Fin 4 → Fin 3 := fun i ↦ match i with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 0
  refine ⟨a, b, ?_, ?_, by decide, by decide⟩
  · intro i; fin_cases i <;> decide
  · intro j; fin_cases j <;> decide

/-- The `4`-bridge hypergraph `\mathcal{B}_4` (`bridgeHypergraph 3 4`) is `2`-colorable. -/
theorem isTwoColorable_three_four : IsTwoColorable 3 4 :=
  ⟨wesleyColoring, isProperColoring_wesleyColoring⟩

/-- For every `n ≥ 4`, the `n`-bridge hypergraph `\mathcal{B}_n` (`bridgeHypergraph 3 n`) is
`2`-colorable. -/
theorem isTwoColorable_three_of_four_le {n : ℕ} (hn : 4 ≤ n) : IsTwoColorable 3 n :=
  isTwoColorable_three_four.mono_right hn

end WesleyColoring

section NonTwoColorability

/-- `EndsMonoBridge c b` holds when `b : Fin d → Fin q` is the endpoint (`j = d`) of at least one
`d`-bridge that is monochromatic under `c : (Fin d → Fin q) → Fin 2`. -/
def EndsMonoBridge {q d : ℕ} (c : (Fin d → Fin q) → Fin 2) (b : Fin d → Fin q) : Prop :=
  ∃ a : Fin d → Fin q, (∀ i, a i ≠ b i) ∧ ∀ j : Fin (d + 1), c (bridgeVertex a b j) = c b

/-- Definitional equivalence for `Hypergraph.Bridge.EndsMonoBridge`. -/
lemma endsMonoBridge_def {q d : ℕ} (c : (Fin d → Fin q) → Fin 2) (b : Fin d → Fin q) :
    EndsMonoBridge c b ↔
      ∃ a : Fin d → Fin q, (∀ i, a i ≠ b i) ∧
        ∀ j : Fin (d + 1), c (bridgeVertex a b j) = c b := by rfl

/-- Decidability of `Hypergraph.Bridge.EndsMonoBridge`. -/
scoped instance instDecidableEndsMonoBridge {q d : ℕ} (c : (Fin d → Fin q) → Fin 2)
    (b : Fin d → Fin q) : Decidable (EndsMonoBridge c b) :=
  decidable_of_iff' _ (endsMonoBridge_def c b)

/-- A `2`-coloring `c` of `Fin d → Fin q` properly colors `bridgeHypergraph q d` if and only if no
vertex `b` satisfies `EndsMonoBridge c b`. -/
theorem isProperColoring_bridgeHypergraph_iff_forall_not_endsMonoBridge {q d : ℕ}
    {c : (Fin d → Fin q) → Fin 2} :
    (bridgeHypergraph q d).IsProperColoring c ↔ ∀ b, ¬ EndsMonoBridge c b := by
  rw [isProperColoring_bridgeHypergraph_iff]
  refine ⟨fun h b ⟨a, hab, hmono⟩ ↦ ?_, fun h a b hab ↦ ?_⟩
  · obtain ⟨j₁, j₂, hne⟩ := h a b hab
    exact hne ((hmono j₁).trans (hmono j₂).symm)
  · have hnot := h b
    rw [endsMonoBridge_def] at hnot
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot a hab
    exact ⟨j, Fin.last d, by simpa using hj⟩

/-- Coordinate slice `slice c a₀` of `c : (Fin (d + 1) → Fin q) → C` fixing head coordinate `a₀`. -/
def slice {q d : ℕ} {C : Type*} (c : (Fin (d + 1) → Fin q) → C) (a₀ : Fin q) :
    (Fin d → Fin q) → C :=
  fun y ↦ c (Fin.cons a₀ y)

/-- Definitional equality for `Hypergraph.Bridge.slice`. -/
lemma slice_def {q d : ℕ} {C : Type*} (c : (Fin (d + 1) → Fin q) → C) (a₀ : Fin q) :
    slice c a₀ = fun y ↦ c (Fin.cons a₀ y) := by rfl

@[simp, grind =]
theorem slice_apply {q d : ℕ} {C : Type*} (c : (Fin (d + 1) → Fin q) → C) (a₀ : Fin q)
    (y : Fin d → Fin q) : slice c a₀ y = c (Fin.cons a₀ y) := by rfl

@[simp, grind =]
theorem bridgeVertex_cons_castSucc {q d : ℕ} (a₀ b₀ : Fin q) (a' b' : Fin d → Fin q)
    (j : Fin (d + 1)) :
    bridgeVertex (Fin.cons a₀ a') (Fin.cons b₀ b') j.castSucc =
      Fin.cons a₀ (bridgeVertex a' b' j) := by
  ext i
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · rw [bridgeVertex_apply, Fin.val_zero, Fin.val_castSucc]
    split_ifs <;> first | rfl | omega
  · rw [bridgeVertex_apply, Fin.val_succ, Fin.val_castSucc, Fin.cons_succ, Fin.cons_succ,
      Fin.cons_succ, bridgeVertex_apply]
    split_ifs <;> omega

/-- Base `d = 1` characterization of `EndsMonoBridge`: `b : Fin 1 → Fin q` ends a monochromatic
`1`-bridge iff there is another coordinate value `a₀ ≠ b 0` of the same color. -/
theorem endsMonoBridge_one_iff {q : ℕ} {c : (Fin 1 → Fin q) → Fin 2} {b : Fin 1 → Fin q} :
    EndsMonoBridge c b ↔ ∃ a₀ : Fin q, a₀ ≠ b 0 ∧ c (fun _ ↦ a₀) = c b := by
  rw [endsMonoBridge_def]
  refine ⟨fun ⟨a, hab, hmono⟩ ↦ ⟨a 0, hab 0, ?_⟩, fun ⟨a₀, hne, hc⟩ ↦ ?_⟩
  · have ha : (fun _ : Fin 1 ↦ a 0) = a := funext fun i ↦ congrArg a (Subsingleton.elim 0 i)
    simpa [ha] using hmono 0
  · refine ⟨fun _ ↦ a₀, fun i ↦ by rwa [Subsingleton.elim i 0], fun j ↦ ?_⟩
    fin_cases j
    · simpa using hc
    · exact congrArg c (bridgeVertex_last (fun _ ↦ a₀) b)

/-- Recursive characterization of `EndsMonoBridge` in dimension `d + 1` via coordinate slices
`slice c a₀`. -/
theorem endsMonoBridge_cons_iff {q d : ℕ} {c : (Fin (d + 1) → Fin q) → Fin 2}
    {b₀ : Fin q} {b' : Fin d → Fin q} :
    EndsMonoBridge c (Fin.cons b₀ b') ↔
      ∃ a₀ : Fin q, a₀ ≠ b₀ ∧ slice c a₀ b' = c (Fin.cons b₀ b') ∧
        EndsMonoBridge (slice c a₀) b' := by
  rw [endsMonoBridge_def]
  constructor
  · rintro ⟨a, hab, hmono⟩
    have hlast := hmono (Fin.last d).castSucc
    rw [← Fin.cons_self_tail a, bridgeVertex_cons_castSucc, bridgeVertex_last] at hlast
    refine ⟨a 0, by simpa using hab 0, hlast, Fin.tail a,
      fun i ↦ by simpa [Fin.tail] using hab i.succ, fun j ↦ ?_⟩
    have hj := hmono j.castSucc
    rw [← Fin.cons_self_tail a, bridgeVertex_cons_castSucc] at hj
    exact hj.trans hlast.symm
  · rintro ⟨a₀, hne0, hcol, a', hab', hmono'⟩
    refine ⟨Fin.cons a₀ a',
      fun i ↦ Fin.cases (by simpa using hne0) (fun i' ↦ by simpa using hab' i') i,
      Fin.forall_fin_succ'.mpr ⟨fun j ↦ ?_, by simp⟩⟩
    rw [bridgeVertex_cons_castSucc]
    exact (hmono' j).trans hcol

private def fiberCount (A N : ℕ) : ℕ :=
  if A = 0 then 0 else if A = 1 then N - 1 else N

private lemma fin_two_ne_iff_eq_sub (x δ : Fin 2) : x ≠ δ ↔ x = 1 - δ := by
  fin_cases x <;> fin_cases δ <;> decide

private lemma fin_two_sub_eq_iff (x δ : Fin 2) : 1 - x = δ ↔ x = 1 - δ := by
  fin_cases x <;> fin_cases δ <;> decide

private lemma fin_two_ne_sub_self (δ : Fin 2) : δ ≠ 1 - δ := by fin_cases δ <;> decide

private lemma card_eq_card_filter_zero_add_one {α : Type*} (s : Finset α) (col : α → Fin 2) :
    s.card = (s.filter (fun x ↦ col x = 0)).card + (s.filter (fun x ↦ col x = 1)).card := by
  rw [← s.card_filter_add_card_filter_not (fun x ↦ col x = 0)]
  congr 2; exact Finset.filter_congr fun x _ ↦ (fin_two_eq_one_iff_ne_zero (col x)).symm

private lemma exists_ne_of_one_lt_card {α : Type*} {T : Finset α}
    (h : 1 < T.card) (x : α) : ∃ y ∈ T, y ≠ x := by
  classical
  by_contra! hall
  have hle := Finset.card_le_card
    (show T ⊆ {x} from fun y hy ↦ Finset.mem_singleton.mpr (hall y hy))
  rw [Finset.card_singleton] at hle; omega

private lemma card_filter_exists_ne {q : ℕ} {T S : Finset (Fin q)} (hTS : T ⊆ S) :
    (S.filter (fun x ↦ ∃ y ∈ T, y ≠ x)).card = fiberCount T.card S.card := by
  unfold fiberCount
  split_ifs with h0 h1
  · rw [Finset.card_eq_zero] at h0; simp [h0]
  · obtain ⟨y₀, rfl⟩ := Finset.card_eq_one.mp h1
    rw [show S.filter (fun x ↦ ∃ y ∈ ({y₀} : Finset (Fin q)), y ≠ x) = S.erase y₀ by
        ext x; simp [ne_comm, and_comm],
      Finset.card_erase_of_mem (hTS (Finset.mem_singleton_self y₀))]
  · rw [Finset.filter_eq_self.mpr fun x _ ↦ exists_ne_of_one_lt_card (by omega) x]

private lemma card_filter_color_exists_ne {q : ℕ} (col : Fin q → Fin 2) (P : Fin q → Prop)
    [DecidablePred P] :
    (Finset.univ.filter (fun b₀ : Fin q ↦ ∃ a₀ : Fin q, a₀ ≠ b₀ ∧ col a₀ = col b₀ ∧ P a₀)).card =
      fiberCount (Finset.univ.filter (fun a₀ : Fin q ↦ col a₀ = 0 ∧ P a₀)).card
        (Finset.univ.filter (fun x : Fin q ↦ col x = 0)).card +
      fiberCount (Finset.univ.filter (fun a₀ : Fin q ↦ col a₀ = 1 ∧ P a₀)).card
        (Finset.univ.filter (fun x : Fin q ↦ col x = 1)).card := by
  rw [card_eq_card_filter_zero_add_one _ col]
  have hpart : ∀ δ : Fin 2,
      ((Finset.univ.filter (fun b₀ : Fin q ↦ ∃ a₀, a₀ ≠ b₀ ∧ col a₀ = col b₀ ∧ P a₀)).filter
        (fun b₀ ↦ col b₀ = δ)).card =
      fiberCount (Finset.univ.filter (fun a₀ : Fin q ↦ col a₀ = δ ∧ P a₀)).card
        (Finset.univ.filter (fun x : Fin q ↦ col x = δ)).card := fun δ ↦ by
    have hsub : Finset.univ.filter (fun a₀ : Fin q ↦ col a₀ = δ ∧ P a₀) ⊆
        Finset.univ.filter (fun x : Fin q ↦ col x = δ) :=
      fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
    rw [← card_filter_exists_ne hsub]
    congr 1; ext b₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨a₀, hne, hcol, hP⟩, hbδ⟩ ↦ ⟨hbδ, a₀, ⟨hcol.trans hbδ, hP⟩, hne⟩,
      fun ⟨hbδ, a₀, ⟨haδ, hP⟩, hne⟩ ↦ ⟨⟨a₀, hne, haδ.trans hbδ.symm, hP⟩, hbδ⟩⟩
  rw [hpart 0, hpart 1]

private def finOneEquiv (q : ℕ) : Fin q ≃ (Fin 1 → Fin q) where
  toFun x _ := x
  invFun b := b 0
  left_inv _ := rfl
  right_inv b := funext fun i ↦ congrArg b (Subsingleton.elim 0 i)

private lemma card_endsMonoBridge_one_eq {q : ℕ} (c : (Fin 1 → Fin q) → Fin 2) :
    (Finset.univ.filter (EndsMonoBridge c)).card =
      fiberCount (Finset.univ.filter (fun x : Fin q ↦ c (fun _ ↦ x) = 0)).card
        (Finset.univ.filter (fun x : Fin q ↦ c (fun _ ↦ x) = 0)).card +
      fiberCount (Finset.univ.filter (fun x : Fin q ↦ c (fun _ ↦ x) = 1)).card
        (Finset.univ.filter (fun x : Fin q ↦ c (fun _ ↦ x) = 1)).card := by
  have hbij : (Finset.univ.filter (EndsMonoBridge c)).card =
      (Finset.univ.filter (fun b₀ : Fin q ↦
        ∃ a₀ : Fin q, a₀ ≠ b₀ ∧ c (fun _ ↦ a₀) = c (fun _ ↦ b₀) ∧ True)).card := by
    rw [Finset.card_filter, Finset.card_filter, ← (finOneEquiv q).sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [finOneEquiv, endsMonoBridge_one_iff]
  simpa using hbij.trans
    (card_filter_color_exists_ne (fun x : Fin q ↦ c (fun _ ↦ x)) (fun _ ↦ True))

/-- **Base `d = 1` counting bound.** For `3 ≤ q`, every `2`-coloring `c : (Fin 1 → Fin q) → Fin 2`
admits at least `q - 1` monochromatic `1`-bridge endpoints. -/
theorem sub_one_le_card_endsMonoBridge_one {q : ℕ} (hq : 3 ≤ q)
    (c : (Fin 1 → Fin q) → Fin 2) :
    q - 1 ≤ (Finset.univ.filter (EndsMonoBridge c)).card := by
  rw [card_endsMonoBridge_one_eq]
  have hsum : (Finset.univ.filter (fun x : Fin q ↦ c (fun _ ↦ x) = 0)).card +
      (Finset.univ.filter (fun x : Fin q ↦ c (fun _ ↦ x) = 1)).card = q := by
    rw [← card_eq_card_filter_zero_add_one Finset.univ (fun x : Fin q ↦ c (fun _ ↦ x)),
      Finset.card_univ, Fintype.card_fin]
  unfold fiberCount; split_ifs <;> omega

private def consEquiv (q d : ℕ) : Fin q × (Fin d → Fin q) ≃ (Fin (d + 1) → Fin q) where
  toFun p := Fin.cons p.1 p.2
  invFun v := (v 0, Fin.tail v)
  left_inv _ := Prod.ext (by simp) (by simp)
  right_inv v := Fin.cons_self_tail v

private lemma fiber_card_endsMonoBridge_cons_eq {q d : ℕ} (c : (Fin (d + 1) → Fin q) → Fin 2)
    (b' : Fin d → Fin q) :
    (Finset.univ.filter (fun b₀ : Fin q ↦ EndsMonoBridge c (Fin.cons b₀ b'))).card =
      fiberCount (Finset.univ.filter
          (fun a₀ : Fin q ↦ c (Fin.cons a₀ b') = 0 ∧ EndsMonoBridge (slice c a₀) b')).card
        (Finset.univ.filter (fun x : Fin q ↦ c (Fin.cons x b') = 0)).card +
      fiberCount (Finset.univ.filter
          (fun a₀ : Fin q ↦ c (Fin.cons a₀ b') = 1 ∧ EndsMonoBridge (slice c a₀) b')).card
        (Finset.univ.filter (fun x : Fin q ↦ c (Fin.cons x b') = 1)).card := by
  convert card_filter_color_exists_ne (fun x : Fin q ↦ c (Fin.cons x b'))
    (fun a₀ ↦ EndsMonoBridge (slice c a₀) b') using 2
  ext b₀; simp [endsMonoBridge_cons_iff]

private lemma fiber_card_slice_le_cons_add_one {q d : ℕ} (hq : 3 ≤ q)
    (c : (Fin (d + 1) → Fin q) → Fin 2) (b' : Fin d → Fin q) :
    (Finset.univ.filter (fun a₀ : Fin q ↦ EndsMonoBridge (slice c a₀) b')).card ≤
      (Finset.univ.filter (fun b₀ : Fin q ↦ EndsMonoBridge c (Fin.cons b₀ b'))).card + 1 := by
  let col : Fin q → Fin 2 := fun x ↦ c (Fin.cons x b')
  let S₀ := Finset.univ.filter (fun x : Fin q ↦ col x = 0)
  let S₁ := Finset.univ.filter (fun x : Fin q ↦ col x = 1)
  let T₀ := Finset.univ.filter (fun a₀ : Fin q ↦ col a₀ = 0 ∧ EndsMonoBridge (slice c a₀) b')
  let T₁ := Finset.univ.filter (fun a₀ : Fin q ↦ col a₀ = 1 ∧ EndsMonoBridge (slice c a₀) b')
  have hT : (Finset.univ.filter (fun a₀ : Fin q ↦ EndsMonoBridge (slice c a₀) b')).card =
      T₀.card + T₁.card := by
    rw [card_eq_card_filter_zero_add_one _ col]
    refine congrArg₂ (· + ·) ?_ ?_ <;> (congr 1; ext a₀; simp [T₀, T₁, col, and_comm])
  have hN : S₀.card + S₁.card = q := by
    rw [← card_eq_card_filter_zero_add_one Finset.univ col, Finset.card_univ, Fintype.card_fin]
  have hA₀ : T₀.card ≤ S₀.card := Finset.card_le_card fun _ hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
  have hA₁ : T₁.card ≤ S₁.card := Finset.card_le_card fun _ hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
  rw [hT, fiber_card_endsMonoBridge_cons_eq]
  change T₀.card + T₁.card ≤ fiberCount T₀.card S₀.card + fiberCount T₁.card S₁.card + 1
  unfold fiberCount; split_ifs <;> omega

private lemma sum_fiber_slice_eq {q d : ℕ} (c : (Fin (d + 1) → Fin q) → Fin 2) :
    (∑ a₀ : Fin q, (Finset.univ.filter (EndsMonoBridge (slice c a₀))).card) =
      ∑ b' : Fin d → Fin q,
        (Finset.univ.filter (fun a₀ : Fin q ↦ EndsMonoBridge (slice c a₀) b')).card := by
  simp_rw [Finset.card_filter]; exact Finset.sum_comm

private lemma card_endsMonoBridge_succ_eq_sum {q d : ℕ} (c : (Fin (d + 1) → Fin q) → Fin 2) :
    (Finset.univ.filter (EndsMonoBridge c)).card =
      ∑ b' : Fin d → Fin q,
        (Finset.univ.filter (fun b₀ : Fin q ↦ EndsMonoBridge c (Fin.cons b₀ b'))).card := by
  simp_rw [Finset.card_filter]
  rw [← (consEquiv q d).sum_comp]; dsimp only [consEquiv]
  exact (Fintype.sum_prod_type'
    (fun a₀ b' ↦ if EndsMonoBridge c (Fin.cons a₀ b') then 1 else 0)).trans Finset.sum_comm

/-- **Inductive slice counting inequality.** For `3 ≤ q`, the sum of monochromatic `d`-bridge
endpoint counts across the `q` coordinate slices `slice c a₀` is at most the `(d + 1)`-bridge
endpoint count of `c` plus `q ^ d`. -/
theorem sum_card_endsMonoBridge_slice_le {q d : ℕ} (hq : 3 ≤ q)
    (c : (Fin (d + 1) → Fin q) → Fin 2) :
    (∑ a₀ : Fin q, (Finset.univ.filter (EndsMonoBridge (slice c a₀))).card) ≤
      (Finset.univ.filter (EndsMonoBridge c)).card + q ^ d := by
  rw [sum_fiber_slice_eq, card_endsMonoBridge_succ_eq_sum]
  have hqd : q ^ d = ∑ _b' : Fin d → Fin q, 1 := by simp [Fintype.card_pi, Fintype.card_fin]
  rw [hqd, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun b' _ ↦ fiber_card_slice_le_cons_add_one hq c b'

private lemma exists_maj_and_singleton_of_row_eq {q : ℕ} (hq : 3 ≤ q)
    {c : (Fin 2 → Fin q) → Fin 2}
    (hrow_eq : ∀ a₀ : Fin q,
      (Finset.univ.filter (EndsMonoBridge (slice c a₀))).card = q - 1) :
    ∃ (γ : Fin q → Fin 2) (col : Fin q → Fin q),
      (∀ a₀ b₁ : Fin q, c (Fin.cons a₀ (finOneEquiv q b₁)) ≠ γ a₀ ↔ b₁ = col a₀) ∧
      (∀ a₀ b₁ : Fin q, c (Fin.cons a₀ (finOneEquiv q b₁)) = γ a₀ ↔ b₁ ≠ col a₀) ∧
      (∀ a₀ b₁ : Fin q, EndsMonoBridge (slice c a₀) (finOneEquiv q b₁) ↔ b₁ ≠ col a₀) := by
  let g : Fin q → Fin q → Fin 2 := fun a₀ b₁ ↦ c (Fin.cons a₀ (finOneEquiv q b₁))
  let γ : Fin q → Fin 2 := fun a₀ ↦
    if (Finset.univ.filter (fun b₁ : Fin q ↦ g a₀ b₁ = 0)).card = q - 1 then 0 else 1
  have hmin_card : ∀ a₀ : Fin q,
      (Finset.univ.filter (fun b₁ : Fin q ↦ g a₀ b₁ ≠ γ a₀)).card = 1 := fun a₀ ↦ by
    have hr := hrow_eq a₀
    rw [card_endsMonoBridge_one_eq] at hr
    let r₀ := (Finset.univ.filter (fun b₁ : Fin q ↦ g a₀ b₁ = 0)).card
    let r₁ := (Finset.univ.filter (fun b₁ : Fin q ↦ g a₀ b₁ = 1)).card
    have hrsum : r₀ + r₁ = q := by
      rw [← card_eq_card_filter_zero_add_one Finset.univ (g a₀), Finset.card_univ, Fintype.card_fin]
    have hcases : (r₀ = q - 1 ∧ r₁ = 1) ∨ (r₀ = 1 ∧ r₁ = q - 1) := by
      change fiberCount r₀ r₀ + fiberCount r₁ r₁ = q - 1 at hr
      unfold fiberCount at hr; split_ifs at hr <;> omega
    rcases hcases with ⟨hr0, hr1⟩ | ⟨hr0, hr1⟩
    · have hγ : γ a₀ = 0 := by
        dsimp only [γ]; split_ifs with hif
        · rfl
        · exact absurd hr0 hif
      rw [show Finset.univ.filter (fun b₁ : Fin q ↦ g a₀ b₁ ≠ γ a₀) =
        Finset.univ.filter (fun b₁ : Fin q ↦ g a₀ b₁ = 1) by
          ext b₁; simp [hγ, fin_two_eq_one_iff_ne_zero]]
      exact hr1
    · have hγ : γ a₀ = 1 := by
        dsimp only [γ]; split_ifs with hif
        · exfalso; change r₀ = q - 1 at hif; omega
        · rfl
      rw [show Finset.univ.filter (fun b₁ : Fin q ↦ g a₀ b₁ ≠ γ a₀) =
        Finset.univ.filter (fun b₁ : Fin q ↦ g a₀ b₁ = 0) by
          ext b₁; simp [hγ, fin_two_ne_iff_eq_sub]]
      exact hr0
  have hcol_ex : ∀ a₀ : Fin q, ∃ y : Fin q,
      Finset.univ.filter (fun b₁ : Fin q ↦ g a₀ b₁ ≠ γ a₀) = {y} :=
    fun a₀ ↦ Finset.card_eq_one.mp (hmin_card a₀)
  let col : Fin q → Fin q := fun a₀ ↦ (hcol_ex a₀).choose
  have hcol_iff : ∀ a₀ b₁ : Fin q, g a₀ b₁ ≠ γ a₀ ↔ b₁ = col a₀ :=
    fun a₀ b₁ ↦ by simpa using Finset.ext_iff.mp (hcol_ex a₀).choose_spec b₁
  have hcol_eq_iff : ∀ a₀ b₁ : Fin q, g a₀ b₁ = γ a₀ ↔ b₁ ≠ col a₀ :=
    fun a₀ b₁ ↦ ⟨fun h hbc ↦ (hcol_iff a₀ b₁).mpr hbc h,
      fun hbc ↦ Decidable.byContradiction fun h ↦ hbc ((hcol_iff a₀ b₁).mp h)⟩
  have hmaj_card : ∀ a₀ : Fin q,
      (Finset.univ.filter (fun b₁ : Fin q ↦ g a₀ b₁ = γ a₀)).card = q - 1 := fun a₀ ↦ by
    have hpart := (Finset.univ : Finset (Fin q)).card_filter_add_card_filter_not
      (fun b₁ : Fin q ↦ g a₀ b₁ = γ a₀)
    have hneg : Finset.univ.filter (fun b₁ : Fin q ↦ ¬ g a₀ b₁ = γ a₀) =
        Finset.univ.filter (fun b₁ : Fin q ↦ g a₀ b₁ ≠ γ a₀) := rfl
    rw [hneg, hmin_card a₀, Finset.card_univ, Fintype.card_fin] at hpart; omega
  refine ⟨γ, col, hcol_iff, hcol_eq_iff, fun a₀ b₁ ↦ ?_⟩
  rw [endsMonoBridge_one_iff]
  change (∃ y : Fin q, y ≠ b₁ ∧ g a₀ y = g a₀ b₁) ↔ b₁ ≠ col a₀
  refine ⟨fun ⟨y, hyb, hgy⟩ hbc ↦ ?_, fun hne ↦ ?_⟩
  · subst hbc; exact hyb ((hcol_iff a₀ y).mp (hgy ▸ (hcol_iff a₀ (col a₀)).mpr rfl))
  · have hgb : g a₀ b₁ = γ a₀ := (hcol_eq_iff a₀ b₁).mpr hne
    obtain ⟨y, hy, hyb⟩ := exists_ne_of_one_lt_card
      (T := Finset.univ.filter (fun y : Fin q ↦ g a₀ y = γ a₀))
      (by rw [hmaj_card a₀]; omega) b₁
    exact ⟨y, hyb, (Finset.mem_filter.mp hy).2.trans hgb.symm⟩

private lemma absurd_of_all_maj_eq {q : ℕ} (hq : 3 ≤ q) {k : Fin q → ℕ}
    (hk_le : ∀ b, k b ≤ q) (hk_sum : ∑ b : Fin q, k b = q)
    (hrel : ∀ b, q - k b = fiberCount (q - k b) (q - k b) + 1) : False := by
  have hk_eq : ∀ b : Fin q, k b = q - 1 := fun b ↦ by
    have h1 := hrel b; have h2 := hk_le b; unfold fiberCount at h1; split_ifs at h1 <;> omega
  simp only [hk_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hk_sum
  have : q * 2 ≤ q * (q - 1) := Nat.mul_le_mul_left q (by omega)
  omega

private lemma lt_fiberCount_add_of_pos {M₀ M₁ k₀ k₁ : ℕ}
    (hM₀ : 2 ≤ M₀) (hk₀ : k₀ ≤ M₀) (hk₁ : 1 ≤ k₁) (hk₁M : k₁ ≤ M₁) :
    (M₀ - k₀) + (M₁ - k₁) <
      fiberCount (M₀ - k₀) (M₀ - k₀ + k₁) + fiberCount (M₁ - k₁) (M₁ - k₁ + k₀) + 1 := by
  unfold fiberCount; split_ifs <;> omega

private lemma absurd_of_singleton_rows_and_col_eq {q : ℕ} (hq : 3 ≤ q)
    {c : (Fin 2 → Fin q) → Fin 2} {γ : Fin q → Fin 2} {col : Fin q → Fin q}
    (hcol_iff : ∀ a₀ b₁ : Fin q, c (Fin.cons a₀ (finOneEquiv q b₁)) ≠ γ a₀ ↔ b₁ = col a₀)
    (hcol_eq_iff : ∀ a₀ b₁ : Fin q, c (Fin.cons a₀ (finOneEquiv q b₁)) = γ a₀ ↔ b₁ ≠ col a₀)
    (hR_iff : ∀ a₀ b₁ : Fin q, EndsMonoBridge (slice c a₀) (finOneEquiv q b₁) ↔ b₁ ≠ col a₀)
    (hcol_eq : ∀ b₁ : Fin q,
      (Finset.univ.filter
        (fun a₀ : Fin q ↦ EndsMonoBridge (slice c a₀) (finOneEquiv q b₁))).card =
      (Finset.univ.filter
        (fun b₀ : Fin q ↦ EndsMonoBridge c (Fin.cons b₀ (finOneEquiv q b₁)))).card + 1) :
    False := by
  let g : Fin q → Fin q → Fin 2 := fun a₀ b₁ ↦ c (Fin.cons a₀ (finOneEquiv q b₁))
  let M : Fin 2 → Finset (Fin q) := fun δ ↦ Finset.univ.filter (fun a₀ ↦ γ a₀ = δ)
  let K : Fin 2 → Fin q → Finset (Fin q) := fun δ b₁ ↦ (M δ).filter (fun a₀ ↦ col a₀ = b₁)
  have hMsum : (M 0).card + (M 1).card = q := by
    rw [← card_eq_card_filter_zero_add_one Finset.univ γ, Finset.card_univ, Fintype.card_fin]
  have hK_le : ∀ δ b₁, (K δ b₁).card ≤ (M δ).card := fun _ _ ↦ Finset.card_filter_le _ _
  have hK_sum : ∀ δ, (∑ b₁ : Fin q, (K δ b₁).card) = (M δ).card :=
    fun _ ↦ (Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)).symm
  have hT_card : ∀ δ b₁,
      (Finset.univ.filter
        (fun a₀ ↦ g a₀ b₁ = δ ∧ EndsMonoBridge (slice c a₀) (finOneEquiv q b₁))).card =
      (M δ).card - (K δ b₁).card := fun δ b₁ ↦ by
    rw [show Finset.univ.filter (fun a₀ ↦ g a₀ b₁ = δ ∧
          EndsMonoBridge (slice c a₀) (finOneEquiv q b₁)) = M δ \ K δ b₁ by
      ext a₀
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, M, K, hR_iff]
      exact ⟨fun ⟨hgδ, hne⟩ ↦
          ⟨((hcol_eq_iff a₀ b₁).mpr hne).symm.trans hgδ, fun ⟨_, hc⟩ ↦ hne hc.symm⟩,
        fun ⟨hγδ, hnot⟩ ↦
          have hne : b₁ ≠ col a₀ := fun hc ↦ hnot ⟨hγδ, hc.symm⟩
          ⟨((hcol_eq_iff a₀ b₁).mpr hne).trans hγδ, hne⟩⟩,
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
  have hS_card : ∀ δ b₁,
      (Finset.univ.filter (fun a₀ ↦ g a₀ b₁ = δ)).card =
      (M δ).card - (K δ b₁).card + (K (1 - δ) b₁).card := fun δ b₁ ↦ by
    have hunion : Finset.univ.filter (fun a₀ ↦ g a₀ b₁ = δ) = (M δ \ K δ b₁) ∪ K (1 - δ) b₁ := by
      ext a₀
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_sdiff, M, K]
      by_cases hc : b₁ = col a₀
      · rw [show g a₀ b₁ = 1 - γ a₀ from (fin_two_ne_iff_eq_sub _ _).mp ((hcol_iff a₀ b₁).mpr hc),
          fin_two_sub_eq_iff]
        simp only [hc.symm, and_true]
        exact ⟨Or.inr, fun h ↦ h.elim (fun ⟨hd, hf⟩ ↦ (hf hd).elim) id⟩
      · rw [show g a₀ b₁ = γ a₀ from (hcol_eq_iff a₀ b₁).mpr hc]
        simp only [Ne.symm hc, and_false, not_false_eq_true, and_true, or_false]
    have hdisj : Disjoint (M δ \ K δ b₁) (K (1 - δ) b₁) :=
      Finset.disjoint_left.mpr fun a₀ ha0 ha1 ↦ fin_two_ne_sub_self δ
        (((Finset.mem_filter.mp (Finset.mem_sdiff.mp ha0).1).2).symm.trans
          (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).2)
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
  have hcol_rel : ∀ b₁ : Fin q,
      ((M 0).card - (K 0 b₁).card) + ((M 1).card - (K 1 b₁).card) =
        fiberCount ((M 0).card - (K 0 b₁).card) ((M 0).card - (K 0 b₁).card + (K 1 b₁).card) +
        fiberCount ((M 1).card - (K 1 b₁).card)
          ((M 1).card - (K 1 b₁).card + (K 0 b₁).card) + 1 := by
    intro b₁
    have hce := hcol_eq b₁
    rw [fiber_card_endsMonoBridge_cons_eq] at hce
    have hLHS : (Finset.univ.filter
        (fun a₀ : Fin q ↦ EndsMonoBridge (slice c a₀) (finOneEquiv q b₁))).card =
        ((M 0).card - (K 0 b₁).card) + ((M 1).card - (K 1 b₁).card) := by
      rw [card_eq_card_filter_zero_add_one _ (fun a₀ ↦ g a₀ b₁), ← hT_card 0 b₁, ← hT_card 1 b₁]
      refine congrArg₂ (· + ·) ?_ ?_ <;> (congr 1; ext a₀; simp [and_comm])
    have hs0 : (Finset.univ.filter (fun a₀ ↦ g a₀ b₁ = 0)).card =
        (M 0).card - (K 0 b₁).card + (K 1 b₁).card := hS_card 0 b₁
    have hs1 : (Finset.univ.filter (fun a₀ ↦ g a₀ b₁ = 1)).card =
        (M 1).card - (K 1 b₁).card + (K 0 b₁).card := hS_card 1 b₁
    change _ = fiberCount (Finset.univ.filter (fun a₀ ↦ g a₀ b₁ = 0 ∧ _)).card
        (Finset.univ.filter (fun a₀ ↦ g a₀ b₁ = 0)).card +
      fiberCount (Finset.univ.filter (fun a₀ ↦ g a₀ b₁ = 1 ∧ _)).card
        (Finset.univ.filter (fun a₀ ↦ g a₀ b₁ = 1)).card + 1 at hce
    rw [hLHS, hT_card 0 b₁, hT_card 1 b₁, hs0, hs1] at hce; exact hce
  have hcases : (M 1).card = 0 ∨ (M 0).card = 0 ∨
      (2 ≤ (M 0).card ∧ 1 ≤ (M 1).card) ∨ (2 ≤ (M 1).card ∧ 1 ≤ (M 0).card) := by omega
  rcases hcases with hM10 | hM00 | ⟨hM02, hM11⟩ | ⟨hM12, hM01⟩
  · have hM0q : (M 0).card = q := by omega
    exact absurd_of_all_maj_eq hq (fun b ↦ (hK_le 0 b).trans_eq hM0q) ((hK_sum 0).trans hM0q)
      fun b ↦ by
        have hrel := hcol_rel b; have hk10 := Nat.eq_zero_of_le_zero ((hK_le 1 b).trans_eq hM10)
        rw [hM0q, hM10, hk10] at hrel; simpa [fiberCount] using hrel
  · have hM1q : (M 1).card = q := by omega
    exact absurd_of_all_maj_eq hq (fun b ↦ (hK_le 1 b).trans_eq hM1q) ((hK_sum 1).trans hM1q)
      fun b ↦ by
        have hrel := hcol_rel b; have hk00 := Nat.eq_zero_of_le_zero ((hK_le 0 b).trans_eq hM00)
        rw [hM1q, hM00, hk00] at hrel; simpa [fiberCount] using hrel
  · obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < (M 1).card)
    have hk1_pos : 1 ≤ (K 1 (col a₀)).card :=
      Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, rfl⟩⟩
    have := lt_fiberCount_add_of_pos hM02 (hK_le 0 (col a₀)) hk1_pos (hK_le 1 (col a₀))
    have := hcol_rel (col a₀); omega
  · obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < (M 0).card)
    have hk0_pos : 1 ≤ (K 0 (col a₀)).card :=
      Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, rfl⟩⟩
    have := lt_fiberCount_add_of_pos hM12 (hK_le 1 (col a₀)) hk0_pos (hK_le 0 (col a₀))
    have := hcol_rel (col a₀); omega

/-- **Sharp `d = 2` counting bound.** For `3 ≤ q`, every `2`-coloring `c : (Fin 2 → Fin q) → Fin 2`
admits at least `(q - 1) ^ 2` monochromatic `2`-bridge endpoints. -/
theorem sq_sub_one_le_card_endsMonoBridge_two {q : ℕ} (hq : 3 ≤ q)
    (c : (Fin 2 → Fin q) → Fin 2) :
    (q - 1) ^ 2 ≤ (Finset.univ.filter (EndsMonoBridge c)).card := by
  have hrows : ∀ a₀ : Fin q, q - 1 ≤ (Finset.univ.filter (EndsMonoBridge (slice c a₀))).card :=
    fun a₀ ↦ sub_one_le_card_endsMonoBridge_one hq (slice c a₀)
  have hsum_ge : q * (q - 1) ≤
      ∑ a₀ : Fin q, (Finset.univ.filter (EndsMonoBridge (slice c a₀))).card := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q))) (fun a₀ _ ↦ hrows a₀)
  have hstep := sum_card_endsMonoBridge_slice_le hq c
  rw [pow_one] at hstep
  by_contra hlt
  have hsq : (q - 1) ^ 2 + q = q * (q - 1) + 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have heq_rows : (∑ a₀ : Fin q, (q - 1)) =
      ∑ a₀ : Fin q, (Finset.univ.filter (EndsMonoBridge (slice c a₀))).card := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
  have hrow_eq : ∀ a₀ : Fin q,
      (Finset.univ.filter (EndsMonoBridge (slice c a₀))).card = q - 1 :=
    fun a₀ ↦ ((Finset.sum_eq_sum_iff_of_le fun x _ ↦ hrows x).mp heq_rows a₀
      (Finset.mem_univ a₀)).symm
  have heq_cols : (∑ b' : Fin 1 → Fin q,
      (Finset.univ.filter (fun a₀ : Fin q ↦ EndsMonoBridge (slice c a₀) b')).card) =
      ∑ b' : Fin 1 → Fin q,
        ((Finset.univ.filter (fun b₀ : Fin q ↦ EndsMonoBridge c (Fin.cons b₀ b'))).card + 1) := by
    rw [← sum_fiber_slice_eq, Finset.sum_add_distrib, ← card_endsMonoBridge_succ_eq_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, smul_eq_mul, mul_one, pow_one]
    omega
  have hcol_eq : ∀ b₁ : Fin q,
      (Finset.univ.filter
        (fun a₀ : Fin q ↦ EndsMonoBridge (slice c a₀) (finOneEquiv q b₁))).card =
      (Finset.univ.filter
        (fun b₀ : Fin q ↦ EndsMonoBridge c (Fin.cons b₀ (finOneEquiv q b₁)))).card + 1 :=
    fun b₁ ↦ (Finset.sum_eq_sum_iff_of_le fun b' _ ↦ fiber_card_slice_le_cons_add_one hq c b').mp
      heq_cols (finOneEquiv q b₁) (Finset.mem_univ _)
  obtain ⟨γ, col, hcol_iff, hcol_eq_iff, hR_iff⟩ := exists_maj_and_singleton_of_row_eq hq hrow_eq
  exact absurd_of_singleton_rows_and_col_eq hq hcol_iff hcol_eq_iff hR_iff hcol_eq

/-- **Inductive monochromatic-bridge endpoint bound (`2 ≤ d`).** For `3 ≤ q` and `2 ≤ d`, every
`2`-coloring `c : (Fin d → Fin q) → Fin 2` satisfies
`q ^ d + q ^ (d - 2) ≤ (Finset.univ.filter (EndsMonoBridge c)).card + d * q ^ (d - 1)`. -/
theorem pow_add_pow_le_card_endsMonoBridge_add {q d : ℕ} (hq : 3 ≤ q) (hd : 2 ≤ d)
    (c : (Fin d → Fin q) → Fin 2) :
    q ^ d + q ^ (d - 2) ≤
      (Finset.univ.filter (EndsMonoBridge c)).card + d * q ^ (d - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  induction m with
  | zero =>
    have h2 := sq_sub_one_le_card_endsMonoBridge_two hq c
    have hsq : q ^ 2 + 1 = (q - 1) ^ 2 + 2 * q := by
      obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    change q ^ 2 + q ^ 0 ≤ (Finset.univ.filter (EndsMonoBridge c)).card + 2 * q ^ 1
    rw [pow_zero, pow_one]; omega
  | succ m ih =>
    have hslice : ∀ a₀ : Fin q,
        q ^ (m + 2) + q ^ m ≤
          (Finset.univ.filter (EndsMonoBridge (slice c a₀))).card + (m + 2) * q ^ (m + 1) :=
      fun a₀ ↦ by simpa using ih (by omega) (slice c a₀)
    have hsum : q * (q ^ (m + 2) + q ^ m) ≤
        (∑ a₀ : Fin q, (Finset.univ.filter (EndsMonoBridge (slice c a₀))).card) +
          q * ((m + 2) * q ^ (m + 1)) := by
      simpa [Finset.sum_add_distrib, Finset.card_univ, Fintype.card_fin] using
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q))) (fun a₀ _ ↦ hslice a₀)
    have hstep := sum_card_endsMonoBridge_slice_le hq c
    rw [show (m + 1 + 2) - 2 = m + 1 by omega, show (m + 1 + 2) - 1 = m + 2 by omega]
    have hlhs : q ^ (m + 1 + 2) + q ^ (m + 1) = q * (q ^ (m + 2) + q ^ m) := by ring
    have hrhs : q ^ (m + 2) + q * ((m + 2) * q ^ (m + 1)) = (m + 1 + 2) * q ^ (m + 2) := by ring
    omega

/-- **General non-`2`-colorability of `\mathcal{B}_n^q` for `3 ≤ q` and `2 ≤ n ≤ q`.** Every
`2`-coloring of `Fin n → Fin q` contains at least `q ^ (n - 2) ≥ 1` monochromatic `n`-bridge
endpoints, so `bridgeHypergraph q n` is not `2`-colorable. -/
theorem not_isTwoColorable_of_le {q n : ℕ} (hq : 3 ≤ q) (hn : 2 ≤ n) (hnq : n ≤ q) :
    ¬ IsTwoColorable q n := by
  rintro ⟨c, hc⟩
  have hbound := pow_add_pow_le_card_endsMonoBridge_add hq hn c
  have hmul : n * q ^ (n - 1) ≤ q ^ n := by
    calc
      n * q ^ (n - 1) ≤ q * q ^ (n - 1) := Nat.mul_le_mul_right _ hnq
      _ = q ^ ((n - 1) + 1) := (pow_succ' q (n - 1)).symm
      _ = q ^ n := by congr 1; omega
  have hpow_pos : 1 ≤ q ^ (n - 2) := Nat.one_le_pow _ _ (by omega)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (EndsMonoBridge c)).card)
  exact (isProperColoring_bridgeHypergraph_iff_forall_not_endsMonoBridge.mp hc) b
    (Finset.mem_filter.mp hb).2

/-- The `2`-bridge hypergraph `\mathcal{B}_2` (`bridgeHypergraph 3 2`) is not `2`-colorable. -/
theorem not_isTwoColorable_three_two : ¬ IsTwoColorable 3 2 :=
  not_isTwoColorable_of_le (by decide) (by decide) (by decide)

/-- The `3`-bridge hypergraph `\mathcal{B}_3` (`bridgeHypergraph 3 3`) is not `2`-colorable. -/
theorem not_isTwoColorable_three_three : ¬ IsTwoColorable 3 3 :=
  not_isTwoColorable_of_le (by decide) (by decide) (by decide)

/-- The `4`-bridge hypergraph `\mathcal{B}_4^4` (`bridgeHypergraph 4 4`) on `[4]^4` is not
`2`-colorable. -/
theorem not_isTwoColorable_four_four : ¬ IsTwoColorable 4 4 :=
  not_isTwoColorable_of_le (by decide) (by decide) (by decide)

/-- `n = 4` is the least `n ≥ 2` for which the `n`-bridge hypergraph `\mathcal{B}_n`
(`bridgeHypergraph 3 n`) is `2`-colorable. -/
theorem least_twoColorable_three :
    IsTwoColorable 3 4 ∧ ∀ n, 2 ≤ n → n < 4 → ¬ IsTwoColorable 3 n :=
  ⟨isTwoColorable_three_four, fun _ hn2 hn4 ↦
    not_isTwoColorable_of_le (by omega) hn2 (by omega)⟩

end NonTwoColorability

end Hypergraph.Bridge

end Papers.«arxiv_2412_16637»
