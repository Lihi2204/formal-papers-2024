module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungjin Im, Ravi Kumar, Shi Li, Aditya
   Petety, Manish Purohit, "Online Load and Graph Balancing for Random Order Inputs",
   arXiv:2405.07949, https://arxiv.org/abs/2405.07949, DOI:
   https://doi.org/10.1145/3626183.3659983. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07949.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower-Bound Tree `T_D`, Size Bound, and Subtree-Swap Involution (Section 4.2)

This module formalizes the recursive tree family `T_D` and its core symmetry and probability
results from Section 4.2 (`sec:lb-general`, `main.tex:455-547`) of `arXiv:2405.07949`:

* `GenTree D d` and `genTreeGraph D d` (`main.tex:465, 488`): recursive tree `T_d` whose root
  has `2 ^ (D - d')` copies of `T_{d'}` for each `0 ≤ d' < d`, proved `SimpleGraph.IsTree`.
* `hungGenTreeGraph D`: extended tree `T̃_D` on `Option (GenTree D D)` obtained by attaching a
  super-root `none` to the root `some .root` (used both to match the hanging parent edge at
  `main.tex:526` and as the independent building block of the multi-copy tree for Theorem 3).
* **Size Lemma** (`main.tex:531-546`): `card_genTree_le` (`|V(T_D)| ≤ 4 ^ (D ^ 2)`) and
  `genTree_depth_ge_sqrt_log` (`D ≥ √(log |V(T_D)| / log 4)`).
* **Subtree-Swap Involution** (`main.tex:499-514`): `localSwap`, `swapAtVertex`, and
  `edgeSwapAtVertex`, preserving adjacency and non-forbiddenness on all non-forbidden edges.

## Main definitions

* `Papers.arxiv_2405_07949.GenTree`, `genTreeGraph`, `hungGenTreeGraph`: the trees `T_d` & `T̃_D`.
* `Papers.arxiv_2405_07949.GenTree.label`, `GenTree.parent`, `genParentEdge`: tree labels and
  parent structure.
* `Papers.arxiv_2405_07949.IsForbiddenEdge`, `swapAtVertex`, `edgeSwapAtVertex`: forbidden
  boundary edges and exact subtree-swap involutions.

## Main results

* `Papers.arxiv_2405_07949.isTree_genTreeGraph`, `isTree_hungGenTreeGraph`: tree proofs.
* `Papers.arxiv_2405_07949.card_genTree_le`, `genTree_depth_ge_sqrt_log`: Size Lemma
  (`main.tex:531-546`).
* `Papers.arxiv_2405_07949.swapAtVertex_preserves_adj_and_nonforbidden`: exact edge invariance.
-/

public section

namespace Papers.arxiv_2405_07949

/-! ### Recursive tree `T_d` (`GenTree D d`, `main.tex:465, 488`) -/

/-- Vertices of the recursive lower-bound tree `T_d` (inside parameter `D`) from `main.tex:465`.
`root` is the root of `T_d` (label `d`), and `child d' idx sub` lies inside the `idx`-th copy of
`T_{d'}` (`0 ≤ d' < d`, `0 ≤ idx < 2 ^ (D - d')`). -/
inductive GenTree (D : ℕ) : ℕ → Type
  | root {d : ℕ} : GenTree D d
  | child {d : ℕ} (d' : Fin d) (idx : Fin (2 ^ (D - d'.1))) (sub : GenTree D d'.1) : GenTree D d
  deriving DecidableEq

namespace GenTree

/-- Recursive decomposition equivalence
`GenTree D d ≃ Option (Σ d' : Fin d, Fin (2 ^ (D - d'.1)) × GenTree D d'.1)`. -/
def equivOption (D d : ℕ) :
    GenTree D d ≃ Option (Σ d' : Fin d, Fin (2 ^ (D - d'.1)) × GenTree D d'.1) where
  toFun
    | .root => none
    | .child d' idx sub => some ⟨d', idx, sub⟩
  invFun
    | none => .root
    | some ⟨d', idx, sub⟩ => .child d' idx sub
  left_inv
    | .root => rfl
    | .child _ _ _ => rfl
  right_inv
    | none => rfl
    | some ⟨_, _, _⟩ => rfl

/-- `Fintype` instance on `GenTree D d` by strong recursion on `d`. -/
instance instFintype (D : ℕ) : (d : ℕ) → Fintype (GenTree D d)
  | 0 => Fintype.ofEquiv _ (equivOption D 0).symm
  | d + 1 =>
    let _ : ∀ d' : Fin (d + 1), Fintype (GenTree D d'.1) := fun d' =>
      have : d'.1 < d + 1 := d'.2
      instFintype D d'.1
    Fintype.ofEquiv _ (equivOption D (d + 1)).symm

/-- `GenTree D d` is always inhabited by `.root`. -/
instance instNonempty (D d : ℕ) : Nonempty (GenTree D d) := ⟨.root⟩

/-- Label `ℓ(v) ∈ [0, d]` of a vertex `v` (`main.tex:488`): the root of a `T_{d'}` subtree has
label `d'`. -/
@[expose] def label {D : ℕ} : {d : ℕ} → GenTree D d → ℕ
  | d, .root => d
  | _, .child _ _ sub => label sub

/-- Distance from `.root` to `v`. -/
@[expose] def depth {D : ℕ} : {d : ℕ} → GenTree D d → ℕ
  | _, .root => 0
  | _, .child _ _ sub => depth sub + 1

/-- Every vertex of `GenTree D d` has label at most `d`. -/
theorem label_le {D : ℕ} : ∀ {d : ℕ} (v : GenTree D d), v.label ≤ d
  | _, .root => le_rfl
  | _, .child d' _ sub => (label_le sub).trans d'.2.le

/-- A vertex has label `d` iff it is `.root`. -/
theorem label_eq_iff_root {D : ℕ} : ∀ {d : ℕ} (v : GenTree D d), v.label = d ↔ v = .root
  | _, .root => ⟨fun _ => rfl, fun _ => rfl⟩
  | d, .child d' _ sub => by
    constructor
    · intro h
      have hle : sub.label ≤ d'.1 := label_le sub
      have hlt : d'.1 < d := d'.2
      dsimp only [label] at h
      omega
    · intro h; cases h

/-- Direct parent of any non-root vertex in `GenTree D d`. -/
@[expose] def parent {D : ℕ} : {d : ℕ} → (v : GenTree D d) → v ≠ .root → GenTree D d
  | _, .root, h => absurd rfl h
  | _, .child _ _ .root, _ => .root
  | _, .child d' idx (.child d'' idx' sub'), _ =>
    .child d' idx (parent (.child d'' idx' sub') (by intro h; cases h))

/-- `depth (parent v hv) + 1 = depth v`. -/
theorem depth_parent {D : ℕ} : ∀ {d : ℕ} (v : GenTree D d) (hv : v ≠ .root),
    (parent v hv).depth + 1 = v.depth
  | _, .root, h => absurd rfl h
  | _, .child _ _ .root, _ => rfl
  | _, .child d' idx (.child d'' idx' sub'), _ => by
    change ((parent (.child d'' idx' sub') (by intro h; cases h)).depth + 1) + 1 =
      (GenTree.child d'' idx' sub').depth + 1
    rw [depth_parent]

/-- `label v < label (parent v hv)` for every non-root vertex `v`. -/
theorem label_lt_label_parent {D : ℕ} : ∀ {d : ℕ} (v : GenTree D d) (hv : v ≠ .root),
    v.label < (parent v hv).label
  | _, .root, h => absurd rfl h
  | _, .child d' _ .root, _ => d'.2
  | _, .child d' idx (.child d'' idx' sub'), _ =>
    label_lt_label_parent (.child d'' idx' sub') (by intro h; cases h)

/-- `parent` is strictly compatible with `child d' idx`. -/
theorem parent_child_of_ne {D d : ℕ} (d' : Fin d) (idx : Fin (2 ^ (D - d'.1)))
    (sub : GenTree D d'.1) (hsub : sub ≠ .root) :
    parent (.child d' idx sub) (by intro h; cases h) = .child d' idx (parent sub hsub) := by
  cases sub with
  | root => exact absurd rfl hsub
  | child _ _ _ => rfl

/-- Exact cardinality recurrence (`main.tex:537-542`):
`|V(T_d)| = 1 + ∑_{d' < d} 2 ^ (D - d') * |V(T_{d'})|`. -/
theorem card_eq (D d : ℕ) :
    Fintype.card (GenTree D d) =
      1 + ∑ d' : Fin d, 2 ^ (D - d'.1) * Fintype.card (GenTree D d'.1) := by
  rw [Fintype.card_congr (equivOption D d), Fintype.card_option, Fintype.card_sigma]
  have hterm : ∀ d' : Fin d,
      Fintype.card (Fin (2 ^ (D - d'.1)) × GenTree D d'.1) =
        2 ^ (D - d'.1) * Fintype.card (GenTree D d'.1) := fun d' => by
    rw [Fintype.card_prod, Fintype.card_fin]
  simp_rw [hterm]
  omega

/-- Monotonicity of `|V(T_d)|` in `d`. -/
theorem card_mono (D : ℕ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    Fintype.card (GenTree D d₁) ≤ Fintype.card (GenTree D d₂) := by
  induction d₂, h using Nat.le_induction with
  | base => exact le_rfl
  | succ d hle ih =>
    refine ih.trans ?_
    rw [card_eq D d, card_eq D (d + 1), Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc]
    omega

/-- **Size Lemma (upper bound)** (`main.tex:531-546`): for all `d ≤ D`,
`|V(T_d)| ≤ 4 ^ (D * d)`. In particular `|V(T_D)| ≤ 4 ^ (D ^ 2)`. -/
theorem card_genTree_le (D : ℕ) : ∀ {d : ℕ}, d ≤ D →
    Fintype.card (GenTree D d) ≤ 4 ^ (D * d)
  | 0, _ => by
    rw [card_eq, Finset.univ_eq_empty, Finset.sum_empty]
    simp
  | d + 1, hd => by
    have hD1 : 1 ≤ D := by omega
    have ih := card_genTree_le D (show d ≤ D by omega)
    rw [card_eq D (d + 1)]
    have hsum_le : ∑ d' : Fin (d + 1), 2 ^ (D - d'.1) * Fintype.card (GenTree D d'.1) ≤
        (∑ d' : Fin (d + 1), 2 ^ (D - d'.1)) * Fintype.card (GenTree D d) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun d' _ =>
        Nat.mul_le_mul_left _ (card_mono D (Nat.le_of_lt_succ d'.2))
    have hpow_sum : 1 + ∑ d' : Fin (d + 1), 2 ^ (D - d'.1) ≤ 2 ^ (D + 1) := by
      have hgeom : ∀ m, ∑ j ∈ Finset.range (m + 1), 2 ^ j = 2 ^ (m + 1) - 1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
          have h2 : 2 ^ (m + 1) + 2 ^ (m + 1) = 2 ^ (m + 1 + 1) := by rw [pow_succ']; ring
          omega
      have hinj : ∑ d' : Fin (d + 1), 2 ^ (D - d'.1) ≤ ∑ j ∈ Finset.range (D + 1), 2 ^ j := by
        have hsub : (Finset.univ.image fun d' : Fin (d + 1) => D - d'.1) ⊆
            Finset.range (D + 1) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨d', _, rfl⟩
          exact Finset.mem_range.mpr (by omega)
        have hcard_sum : ∑ d' : Fin (d + 1), 2 ^ (D - d'.1) =
            ∑ x ∈ Finset.univ.image (fun d' : Fin (d + 1) => D - d'.1), 2 ^ x := by
          rw [Finset.sum_image]
          intro a _ b _ hEq
          dsimp only at hEq
          have ha : a.1 ≤ D := by omega
          have hb : b.1 ≤ D := by omega
          exact Fin.ext (by omega)
        rw [hcard_sum]
        exact Finset.sum_le_sum_of_subset hsub
      have hge1 : 1 ≤ 2 ^ (D + 1) := Nat.one_le_pow _ _ (by norm_num)
      have := hgeom D
      omega
    have h2_le_4 : 2 ^ (D + 1) ≤ 4 ^ D := by
      have h4 : 4 ^ D = 2 ^ D * 2 ^ D := by
        calc 4 ^ D = (2 * 2) ^ D := by norm_num
          _ = 2 ^ D * 2 ^ D := mul_pow 2 2 D
      have h2_le : 2 ≤ 2 ^ D := by
        simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hD1
      rw [pow_succ', h4]
      exact Nat.mul_le_mul_right _ h2_le
    have hcard_pos : 1 ≤ Fintype.card (GenTree D d) := Fintype.card_pos
    calc 1 + ∑ d' : Fin (d + 1), 2 ^ (D - d'.1) * Fintype.card (GenTree D d'.1)
        ≤ Fintype.card (GenTree D d) +
            (∑ d' : Fin (d + 1), 2 ^ (D - d'.1)) * Fintype.card (GenTree D d) := by omega
      _ = (1 + ∑ d' : Fin (d + 1), 2 ^ (D - d'.1)) * Fintype.card (GenTree D d) := by ring
      _ ≤ 4 ^ D * Fintype.card (GenTree D d) :=
            Nat.mul_le_mul_right _ (hpow_sum.trans h2_le_4)
      _ ≤ 4 ^ D * 4 ^ (D * d) := Nat.mul_le_mul_left _ ih
      _ = 4 ^ (D * (d + 1)) := by rw [← pow_add]; congr 1; ring

/-- **Size Lemma** (`main.tex:531-546`): if `n = |V(T_D)|`, then `D ≥ √(log n / log 4)`. -/
theorem genTree_depth_ge_sqrt_log (D : ℕ) :
    Real.sqrt (Real.log (Fintype.card (GenTree D D)) / Real.log 4) ≤ (D : ℝ) := by
  have hle : (Fintype.card (GenTree D D) : ℝ) ≤ (4 : ℝ) ^ (D ^ 2) := by
    have h := card_genTree_le D (d := D) le_rfl
    rw [← sq] at h
    exact_mod_cast h
  have hcard_pos : (0 : ℝ) < (Fintype.card (GenTree D D) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := GenTree D D))
  have hlog4_pos : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hlog_le : Real.log (Fintype.card (GenTree D D)) ≤ (D : ℝ) ^ 2 * Real.log 4 := by
    have h := Real.log_le_log hcard_pos hle
    rw [Real.log_pow] at h
    simpa [Nat.cast_pow] using h
  have hdiv_le : Real.log (Fintype.card (GenTree D D)) / Real.log 4 ≤ (D : ℝ) ^ 2 :=
    (div_le_iff₀ hlog4_pos).mpr hlog_le
  exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg D, hdiv_le⟩

end GenTree

/-! ### Graph structures `genTreeGraph D d` (`T_d`) and `hungGenTreeGraph D` (`T̃_D`) -/

/-- The tree `T_d` as a `SimpleGraph (GenTree D d)` (`main.tex:465`). -/
@[expose] def genTreeGraph (D d : ℕ) : SimpleGraph (GenTree D d) where
  Adj u v :=
    (∃ hu : u ≠ .root, GenTree.parent u hu = v) ∨
    (∃ hv : v ≠ .root, GenTree.parent v hv = u)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩ <;>
    · have := GenTree.depth_parent u hu
      rw [heq] at this
      omega⟩

/-- Adjacency characterization for `genTreeGraph D d`. -/
theorem genTreeGraph_adj_iff {D d : ℕ} {u v : GenTree D d} :
    (genTreeGraph D d).Adj u v ↔
      (∃ hu : u ≠ .root, GenTree.parent u hu = v) ∨
      (∃ hv : v ≠ .root, GenTree.parent v hv = u) := by
  rfl

/-- Canonical parent edge `{parent v hv, v}` of a non-root vertex `v` in `genTreeGraph D d`. -/
@[expose] def genParentEdge {D d : ℕ} (v : GenTree D d) (hv : v ≠ .root) :
    (genTreeGraph D d).edgeSet :=
  ⟨s(GenTree.parent v hv, v), Or.inr ⟨hv, rfl⟩⟩

/-- Underlying unordered pair of `genParentEdge v hv`. -/
theorem genParentEdge_val {D d : ℕ} (v : GenTree D d) (hv : v ≠ .root) :
    (genParentEdge v hv).1 = s(GenTree.parent v hv, v) := by
  rfl

/-- Bijection between non-root vertices and edges of `genTreeGraph D d`. -/
noncomputable def genEdgeEquivNonRoot (D d : ℕ) :
    {v : GenTree D d // v ≠ .root} ≃ (genTreeGraph D d).edgeSet :=
  Equiv.ofBijective (fun v => genParentEdge v.1 v.2) <| by
    constructor
    · intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ hEq
      have hsym : s(GenTree.parent v₁ hv₁, v₁) = s(GenTree.parent v₂ hv₂, v₂) :=
        congrArg Subtype.val hEq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, rfl⟩ | ⟨h1, h2⟩
      · exact Subtype.ext rfl
      · exfalso
        have hd1 := GenTree.depth_parent v₁ hv₁
        have hd2 := GenTree.depth_parent v₂ hv₂
        rw [h1] at hd1; rw [← h2] at hd2
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases he with ⟨hu, heq⟩ | ⟨hv, heq⟩
        · refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
          dsimp only [genParentEdge]
          rw [heq, Sym2.eq_swap]
        · refine ⟨⟨v, hv⟩, Subtype.ext ?_⟩
          dsimp only [genParentEdge]
          rw [heq]

/-- Evaluation of `genEdgeEquivNonRoot`. -/
theorem genEdgeEquivNonRoot_apply {D d : ℕ} (v : {v : GenTree D d // v ≠ .root}) :
    genEdgeEquivNonRoot D d v = genParentEdge v.1 v.2 := by
  rfl

/-- `genParentEdge` is injective in the child vertex. -/
theorem genParentEdge_inj {D d : ℕ} {v₁ v₂ : GenTree D d} {hv₁ : v₁ ≠ .root} {hv₂ : v₂ ≠ .root}
    (h : genParentEdge v₁ hv₁ = genParentEdge v₂ hv₂) : v₁ = v₂ := by
  have h' : genEdgeEquivNonRoot D d ⟨v₁, hv₁⟩ = genEdgeEquivNonRoot D d ⟨v₂, hv₂⟩ := by
    rw [genEdgeEquivNonRoot_apply, genEdgeEquivNonRoot_apply]
    exact h
  exact congrArg Subtype.val ((genEdgeEquivNonRoot D d).injective h')

/-- `genTreeGraph D d` is a tree (`SimpleGraph.IsTree`). -/
theorem isTree_genTreeGraph (D d : ℕ) : (genTreeGraph D d).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hreach_root : ∀ v : GenTree D d, (genTreeGraph D d).Reachable v .root := by
    intro v
    have haux : ∀ k (v : GenTree D d), v.depth = k → (genTreeGraph D d).Reachable v .root := by
      intro k
      induction k with
      | zero =>
        intro v h0
        cases v with
        | root => exact SimpleGraph.Reachable.refl _
        | child _ _ _ => simp [GenTree.depth] at h0
      | succ k ih =>
        intro v hk
        have hv : v ≠ .root := by intro h; subst h; simp [GenTree.depth] at hk
        have hadj : (genTreeGraph D d).Adj v (GenTree.parent v hv) := Or.inl ⟨hv, rfl⟩
        have hd : (GenTree.parent v hv).depth = k := by
          have := GenTree.depth_parent v hv; omega
        exact hadj.reachable.trans (ih (GenTree.parent v hv) hd)
    exact haux v.depth v rfl
  constructor
  · exact
      { preconnected := fun u v => (hreach_root u).trans (hreach_root v).symm
        nonempty := ⟨.root⟩ }
  · have hcard_e : Nat.card (genTreeGraph D d).edgeSet =
        Fintype.card {v : GenTree D d // v ≠ .root} := by
      rw [← Nat.card_eq_fintype_card]
      exact (Nat.card_congr (genEdgeEquivNonRoot D d)).symm
    rw [hcard_e, Nat.card_eq_fintype_card]
    have hcompl := Fintype.card_subtype_compl (fun v : GenTree D d => v ≠ .root)
    have hle := Fintype.card_subtype_le (fun v : GenTree D d => v ≠ .root)
    have hroot1 : Fintype.card {v : GenTree D d // ¬ v ≠ .root} = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨.root, not_not.mpr rfl⟩, fun ⟨v, hv⟩ => Subtype.ext (not_not.mp hv)⟩
    omega

/-- Extended tree `T̃_D` on `Option (GenTree D D)`: `none` is a degree-1 super-root connected by a
hanging edge to `some .root`, while `some u`–`some v` inherits `genTreeGraph D D`. -/
@[expose] def hungGenTreeGraph (D : ℕ) : SimpleGraph (Option (GenTree D D)) where
  Adj u v :=
    match u, v with
    | none, none => False
    | none, some x => x = .root
    | some x, none => x = .root
    | some x, some y => (genTreeGraph D D).Adj x y
  symm := ⟨fun u v h => by
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · exact (genTreeGraph D D).symm.symm _ _ h⟩
  loopless := ⟨fun u h => by
    cases u with
    | none => exact h
    | some x => exact (genTreeGraph D D).loopless.irrefl x h⟩

/-- The hanging edge `{none, some .root}` of `hungGenTreeGraph D`. -/
@[expose] def hungRootEdge (D : ℕ) : (hungGenTreeGraph D).edgeSet :=
  ⟨s(none, some .root), rfl⟩

/-- Embedding an edge of `genTreeGraph D D` into `hungGenTreeGraph D`. -/
@[expose] def hungLiftEdge {D : ℕ} (e : (genTreeGraph D D).edgeSet) :
    (hungGenTreeGraph D).edgeSet :=
  ⟨Sym2.map some e.1, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y => exact he⟩

/-- Adjacency characterization from super-root `none` to `some x` in `hungGenTreeGraph D`. -/
theorem hungGenTreeGraph_adj_none_some {D : ℕ} {x : GenTree D D} :
    (hungGenTreeGraph D).Adj none (some x) ↔ x = .root := Iff.rfl

/-- Adjacency characterization from `some x` to super-root `none` in `hungGenTreeGraph D`. -/
theorem hungGenTreeGraph_adj_some_none {D : ℕ} {x : GenTree D D} :
    (hungGenTreeGraph D).Adj (some x) none ↔ x = .root := Iff.rfl

/-- Underlying unordered pair of `hungLiftEdge e`. -/
theorem hungLiftEdge_val {D : ℕ} (e : (genTreeGraph D D).edgeSet) :
    (hungLiftEdge e).1 = Sym2.map some e.1 := rfl

/-- `hungGenTreeGraph D` is a tree (`SimpleGraph.IsTree`). -/
theorem isTree_hungGenTreeGraph (D : ℕ) : (hungGenTreeGraph D).IsTree := by
  classical
  have hT := isTree_genTreeGraph D D
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hreach : ∀ v : Option (GenTree D D), (hungGenTreeGraph D).Reachable v (some .root) := by
    rintro (none | x)
    · exact SimpleGraph.Adj.reachable (show (hungGenTreeGraph D).Adj none (some .root) from rfl)
    · obtain ⟨w⟩ := hT.connected x .root
      exact ⟨w.map (⟨some, fun h => h⟩ : genTreeGraph D D →g hungGenTreeGraph D)⟩
  constructor
  · exact
      { preconnected := fun u v => (hreach u).trans (hreach v).symm
        nonempty := ⟨none⟩ }
  · let eEquiv : Option (genTreeGraph D D).edgeSet ≃ (hungGenTreeGraph D).edgeSet :=
      Equiv.ofBijective
        (fun o => match o with | none => hungRootEdge D | some e => hungLiftEdge e)
        ⟨(by
          rintro (none | ⟨e₁, he₁⟩) (none | ⟨e₂, he₂⟩) hEq
          · rfl
          · exfalso
            have hsym : s(none, some (.root : GenTree D D)) = Sym2.map some e₂ :=
              congrArg Subtype.val hEq
            have hmem : (none : Option (GenTree D D)) ∈ Sym2.map some e₂ := by
              rw [← hsym]; exact Sym2.mem_mk_left _ _
            rw [Sym2.mem_map] at hmem
            rcases hmem with ⟨_, _, h⟩; cases h
          · exfalso
            have hsym : Sym2.map some e₁ = s(none, some (.root : GenTree D D)) :=
              congrArg Subtype.val hEq
            have hmem : (none : Option (GenTree D D)) ∈ Sym2.map some e₁ := by
              rw [hsym]; exact Sym2.mem_mk_left _ _
            rw [Sym2.mem_map] at hmem
            rcases hmem with ⟨_, _, h⟩; cases h
          · have hsym : Sym2.map some e₁ = Sym2.map some e₂ := congrArg Subtype.val hEq
            exact congrArg some (Subtype.ext (Sym2.map.injective (Option.some_injective _) hsym))),
         (by
          rintro ⟨e, he⟩
          induction e using Sym2.ind with
          | _ u v =>
            cases u with
            | none =>
              cases v with
              | none => exact False.elim he
              | some y =>
                dsimp only [hungGenTreeGraph, SimpleGraph.mem_edgeSet] at he
                subst he
                exact ⟨none, rfl⟩
            | some x =>
              cases v with
              | none =>
                dsimp only [hungGenTreeGraph, SimpleGraph.mem_edgeSet] at he
                subst he
                exact ⟨none, Subtype.ext Sym2.eq_swap⟩
              | some y => exact ⟨some ⟨s(x, y), he⟩, rfl⟩)⟩
    have hcard_e : Nat.card (hungGenTreeGraph D).edgeSet =
        Nat.card (genTreeGraph D D).edgeSet + 1 := by
      rw [← Nat.card_congr eEquiv, Nat.card_eq_fintype_card, Fintype.card_option,
        Nat.card_eq_fintype_card]
    have hcard_v : Nat.card (Option (GenTree D D)) = Nat.card (GenTree D D) + 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]
    have htc := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
    omega

/-! ### Exact subtree-swap involution and forbidden edges (`main.tex:499-514`) -/

/-- Local vertex involution on `GenTree D d` swapping `.root` with `.child d' idx₀ .root` and
swapping their isomorphic `< d'` child subtrees, while fixing all other `≥ d'` child subtrees. -/
def localSwap {D d : ℕ} (d' : Fin d) (idx₀ : Fin (2 ^ (D - d'.1))) :
    GenTree D d → GenTree D d
  | .root => .child d' idx₀ .root
  | .child d'' idx sub =>
    if h : d''.1 < d'.1 then
      .child d' idx₀ (.child ⟨d''.1, h⟩ idx sub)
    else if d'' = d' ∧ idx.1 = idx₀.1 then
      match sub with
      | .root => .root
      | .child d''' idx' sub' =>
        .child ⟨d'''.1, Nat.lt_trans d'''.2 d''.2⟩ idx' sub'
    else
      .child d'' idx sub

/-- `localSwap` is an involution. -/
theorem localSwap_invol {D d : ℕ} (d' : Fin d) (idx₀ : Fin (2 ^ (D - d'.1))) (x : GenTree D d) :
    localSwap d' idx₀ (localSwap d' idx₀ x) = x := by
  cases x with
  | root =>
    simp [localSwap]
  | child d'' idx sub =>
    by_cases h : d''.1 < d'.1
    · simp [localSwap, h]
    · by_cases heq : d'' = d' ∧ idx.1 = idx₀.1
      · rcases heq with ⟨hd, hidx⟩
        subst d''
        have hidx' : idx = idx₀ := Fin.ext hidx
        subst idx
        cases sub with
        | root => simp [localSwap]
        | child d''' idx' sub' =>
          have hlt : d'''.1 < d'.1 := d'''.2
          simp [localSwap, hlt]
      · simp [localSwap, h, heq]

/-- `localSwap` as an `Equiv.Perm (GenTree D d)`. -/
noncomputable def localSwapPerm {D d : ℕ} (d' : Fin d) (idx₀ : Fin (2 ^ (D - d'.1))) :
    Equiv.Perm (GenTree D d) :=
  Equiv.ofBijective (localSwap d' idx₀)
    (Function.Involutive.bijective (localSwap_invol d' idx₀))

/-- Action of a permutation of child subtree `GenTree D d'.1` lifted to `GenTree D d` (fixing all
other nodes). -/
def liftChildPerm {D d : ℕ} (d' : Fin d) (idx₀ : Fin (2 ^ (D - d'.1)))
    (σ : Equiv.Perm (GenTree D d'.1)) : Equiv.Perm (GenTree D d) where
  toFun
    | .root => .root
    | .child d'' idx sub =>
      if h : d'' = d' ∧ idx.1 = idx₀.1 then
        .child d' idx₀ (σ (h.1 ▸ sub))
      else .child d'' idx sub
  invFun
    | .root => .root
    | .child d'' idx sub =>
      if h : d'' = d' ∧ idx.1 = idx₀.1 then
        .child d' idx₀ (σ.symm (h.1 ▸ sub))
      else .child d'' idx sub
  left_inv x := by
    cases x with
    | root => rfl
    | child d'' idx sub =>
      by_cases h : d'' = d' ∧ idx.1 = idx₀.1
      · rcases h with ⟨rfl, hi⟩
        have hi' : idx = idx₀ := Fin.ext hi
        subst hi'
        simp
      · simp [h]
  right_inv x := by
    cases x with
    | root => rfl
    | child d'' idx sub =>
      by_cases h : d'' = d' ∧ idx.1 = idx₀.1
      · rcases h with ⟨rfl, hi⟩
        have hi' : idx = idx₀ := Fin.ext hi
        subst hi'
        simp
      · simp [h]

/-- Exact vertex involution `swapAtVertex v hv : Equiv.Perm (GenTree D d)` associated to any
non-root vertex `v` (with parent `u = parent v hv`): swaps the isomorphic `< ℓ(v)` subtrees
rooted at `u` and `v` and fixes all other nodes of `GenTree D d`. -/
noncomputable def swapAtVertex {D : ℕ} :
    {d : ℕ} → (v : GenTree D d) → v ≠ .root → Equiv.Perm (GenTree D d)
  | _, .root, h => absurd rfl h
  | _, .child d' idx .root, _ => localSwapPerm d' idx
  | _, .child d' idx (.child d'' idx' sub'), _ =>
    liftChildPerm d' idx (swapAtVertex (.child d'' idx' sub') (by intro h; cases h))

/-- `swapAtVertex` is an involution (`σ (σ x) = x`). -/
theorem swapAtVertex_invol {D : ℕ} : ∀ {d : ℕ} (v : GenTree D d) (hv : v ≠ .root) (x : GenTree D d),
    swapAtVertex v hv (swapAtVertex v hv x) = x
  | _, .root, h, _ => absurd rfl h
  | _, .child d' idx .root, _, x => localSwap_invol d' idx x
  | _, .child d' idx (.child d'' idx' sub'), _, x => by
    cases x with
    | root => rfl
    | child d₁ idx₁ sub₁ =>
      dsimp only [swapAtVertex, liftChildPerm, Equiv.coe_fn_mk]
      by_cases h : d₁ = d' ∧ idx₁.1 = idx.1
      · rcases h with ⟨rfl, hi⟩
        have hi' : idx₁ = idx := Fin.ext hi
        subst hi'
        simp only [and_self, ↓reduceDIte]
        congr 1
        exact swapAtVertex_invol (.child d'' idx' sub') (by intro h; cases h) sub₁
      · simp [h]

/-- `swapAtVertex v hv` swaps `v` and `parent v hv`. -/
theorem swapAtVertex_self_and_parent {D : ℕ} :
    ∀ {d : ℕ} (v : GenTree D d) (hv : v ≠ .root),
      swapAtVertex v hv v = GenTree.parent v hv ∧
      swapAtVertex v hv (GenTree.parent v hv) = v
  | _, .root, h => absurd rfl h
  | _, .child d' idx .root, _ => by
    constructor
    · change localSwap d' idx (.child d' idx .root) = .root
      simp [localSwap]
    · change localSwap d' idx .root = .child d' idx .root
      rfl
  | _, .child d' idx (.child d'' idx' sub'), _ => by
    have ih := swapAtVertex_self_and_parent (.child d'' idx' sub') (by intro h; cases h)
    constructor
    · dsimp only [swapAtVertex, liftChildPerm, Equiv.coe_fn_mk, GenTree.parent]
      simp only [and_self, ↓reduceDIte]
      exact congrArg (GenTree.child d' idx) ih.1
    · dsimp only [swapAtVertex, liftChildPerm, Equiv.coe_fn_mk, GenTree.parent]
      simp only [and_self, ↓reduceDIte]
      exact congrArg (GenTree.child d' idx) ih.2

/-- Forbidden boundary edges for `v ≠ .root` (`main.tex:500-505`): an edge `e` of `genTreeGraph D d`
is forbidden for `v` (with parent `u = parent v hv`) if either:
1. `e` is the parent edge of `u` (when `u ≠ .root`), OR
2. `e` is another child edge `(u, w)` of `u` (`w ≠ v`) with `ℓ(w) ≥ ℓ(v)`. -/
@[expose] def IsForbiddenEdge {D d : ℕ} (v : GenTree D d) (hv : v ≠ .root)
    (e : (genTreeGraph D d).edgeSet) : Prop :=
  let u := GenTree.parent v hv
  (∃ hu : u ≠ .root, e = genParentEdge u hu) ∨
  ∃ (w : GenTree D d) (hw : w ≠ .root),
    GenTree.parent w hw = u ∧ w ≠ v ∧ v.label ≤ w.label ∧ e = genParentEdge w hw

/-- `localSwap` preserves adjacency on every non-forbidden edge. -/
theorem localSwap_preserves_adj {D d : ℕ} (d' : Fin d) (idx₀ : Fin (2 ^ (D - d'.1)))
    {x y : GenTree D d} (hadj : (genTreeGraph D d).Adj x y)
    (hnf : ¬ IsForbiddenEdge (.child d' idx₀ .root) (by intro h; cases h) ⟨s(x, y), hadj⟩) :
    (genTreeGraph D d).Adj (localSwap d' idx₀ x) (localSwap d' idx₀ y) := by
  have hstep : ∀ (w : GenTree D d) (hw : w ≠ .root),
      ¬ IsForbiddenEdge (.child d' idx₀ .root) (by intro h; cases h) (genParentEdge w hw) →
      (genTreeGraph D d).Adj (localSwap d' idx₀ (GenTree.parent w hw)) (localSwap d' idx₀ w) := by
    intro w hw hnf'
    cases w with
    | root => exact absurd rfl hw
    | child d'' idx sub =>
      cases sub with
      | root =>
        dsimp only [GenTree.parent]
        by_cases hlt : d''.1 < d'.1
        · have h1 : localSwap d' idx₀ .root = .child d' idx₀ .root := rfl
          have h2 : localSwap d' idx₀ (.child d'' idx .root) =
              .child d' idx₀ (.child ⟨d''.1, hlt⟩ idx .root) := by
            simp [localSwap, hlt]
          rw [h1, h2]
          exact Or.inr ⟨(by intro h; cases h), rfl⟩
        · by_cases heq : d'' = d' ∧ idx.1 = idx₀.1
          · rcases heq with ⟨hd, hi⟩
            subst d''
            have hi' : idx = idx₀ := Fin.ext hi
            subst idx
            have h1 : localSwap d' idx₀ .root = .child d' idx₀ .root := rfl
            have h2 : localSwap d' idx₀ (.child d' idx₀ .root) = .root := by
              simp [localSwap]
            rw [h1, h2]
            exact Or.inl ⟨(by intro h; cases h), rfl⟩
          · exfalso
            apply hnf'
            right
            refine ⟨.child d'' idx .root, hw, rfl, ?_, ?_, rfl⟩
            · intro hEq; apply heq
              cases hEq; exact ⟨rfl, rfl⟩
            · dsimp only [GenTree.label]; omega
      | child d''' idx' sub' =>
        have hsub : GenTree.child d''' idx' sub' ≠ .root := by intro h; cases h
        have hpar : GenTree.parent (.child d'' idx (.child d''' idx' sub')) hw =
            .child d'' idx (GenTree.parent (.child d''' idx' sub') hsub) := rfl
        rw [hpar]
        by_cases hlt : d''.1 < d'.1
        · have h1 : localSwap d' idx₀
              (.child d'' idx (GenTree.parent (.child d''' idx' sub') hsub)) =
              .child d' idx₀
                (.child ⟨d''.1, hlt⟩ idx (GenTree.parent (.child d''' idx' sub') hsub)) := by
            simp [localSwap, hlt]
          have h2 : localSwap d' idx₀ (.child d'' idx (.child d''' idx' sub')) =
              .child d' idx₀ (.child ⟨d''.1, hlt⟩ idx (.child d''' idx' sub')) := by
            simp [localSwap, hlt]
          rw [h1, h2]
          exact Or.inr ⟨(by intro h; cases h), rfl⟩
        · by_cases heq : d'' = d' ∧ idx.1 = idx₀.1
          · rcases heq with ⟨hd, hi⟩
            subst d''
            have hi' : idx = idx₀ := Fin.ext hi
            subst idx
            cases sub' with
            | root =>
              dsimp only [GenTree.parent]
              have h1 : localSwap d' idx₀ (.child d' idx₀ .root) = .root := by
                simp [localSwap]
              have h2 : localSwap d' idx₀ (.child d' idx₀ (.child d''' idx' .root)) =
                  .child ⟨d'''.1, Nat.lt_trans d'''.2 d'.2⟩ idx' .root := by
                simp [localSwap]
              rw [h1, h2]
              exact Or.inr ⟨(by intro h; cases h), rfl⟩
            | child d4 idx4 sub4 =>
              have hsub'_ne : GenTree.child d4 idx4 sub4 ≠ .root := by intro h; cases h
              have hpar_eq : GenTree.parent (.child d''' idx' (.child d4 idx4 sub4)) hsub =
                  .child d''' idx' (GenTree.parent (.child d4 idx4 sub4) hsub'_ne) := rfl
              rw [hpar_eq]
              have h1 : localSwap d' idx₀
                  (.child d' idx₀ (.child d''' idx'
                    (GenTree.parent (.child d4 idx4 sub4) hsub'_ne))) =
                  .child ⟨d'''.1, Nat.lt_trans d'''.2 d'.2⟩ idx'
                    (GenTree.parent (.child d4 idx4 sub4) hsub'_ne) := by
                simp [localSwap]
              have h2 : localSwap d' idx₀
                  (.child d' idx₀ (.child d''' idx' (.child d4 idx4 sub4))) =
                  .child ⟨d'''.1, Nat.lt_trans d'''.2 d'.2⟩ idx' (.child d4 idx4 sub4) := by
                simp [localSwap]
              rw [h1, h2]
              refine Or.inr ⟨(by intro h; cases h), ?_⟩
              exact (GenTree.parent_child_of_ne
                ⟨d'''.1, Nat.lt_trans d'''.2 d'.2⟩ idx' _ hsub'_ne).symm
          · have h1 : localSwap d' idx₀
                (.child d'' idx (GenTree.parent (.child d''' idx' sub') hsub)) =
                .child d'' idx (GenTree.parent (.child d''' idx' sub') hsub) := by
              simp [localSwap, hlt, heq]
            have h2 : localSwap d' idx₀ (.child d'' idx (.child d''' idx' sub')) =
                .child d'' idx (.child d''' idx' sub') := by
              simp [localSwap, hlt, heq]
            rw [h1, h2]
            exact Or.inr ⟨hw, rfl⟩
  rcases genTreeGraph_adj_iff.mp hadj with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
  · have hnf' : ¬ IsForbiddenEdge (.child d' idx₀ .root) (by intro h; cases h)
        (genParentEdge x hx) := by
      intro hf; apply hnf
      have : (⟨s(x, GenTree.parent x hx), hadj⟩ : (genTreeGraph D d).edgeSet) =
          genParentEdge x hx := Subtype.ext Sym2.eq_swap
      rwa [this]
    exact (genTreeGraph D d).symm.symm _ _ (hstep x hx hnf')
  · exact hstep y hy hnf

/-- `localSwap` maps non-forbidden edges to non-forbidden edges. -/
theorem localSwap_preserves_nonforbidden {D d : ℕ} (d' : Fin d) (idx₀ : Fin (2 ^ (D - d'.1)))
    {x y : GenTree D d} (hadj : (genTreeGraph D d).Adj x y)
    (hnf : ¬ IsForbiddenEdge (.child d' idx₀ .root) (by intro h; cases h) ⟨s(x, y), hadj⟩) :
    ¬ IsForbiddenEdge (.child d' idx₀ .root) (by intro h; cases h)
      ⟨s(localSwap d' idx₀ x, localSwap d' idx₀ y), localSwap_preserves_adj d' idx₀ hadj hnf⟩ := by
  intro hf
  rcases hf with ⟨hroot, _⟩ | ⟨w, hw, hpw, hne, hlbl, hEq⟩
  · exact hroot rfl
  · cases w with
    | root => exact hw rfl
    | child d'' idx sub =>
      have hsub_root : sub = .root := by
        cases sub with
        | root => rfl
        | child _ _ _ => simp [GenTree.parent] at hpw
      subst hsub_root
      have hnot_lt : ¬ d''.1 < d'.1 := by
        dsimp only [GenTree.label] at hlbl; omega
      have hne_pair : ¬ (d'' = d' ∧ idx.1 = idx₀.1) := by
        rintro ⟨rfl, hi⟩; exact hne (congrArg (fun j => GenTree.child d'' j .root) (Fin.ext hi))
      have hfix_w : localSwap d' idx₀ (.child d'' idx .root) = .child d'' idx .root := by
        simp [localSwap, hnot_lt, hne_pair]
      have hsym : s(localSwap d' idx₀ x, localSwap d' idx₀ y) =
          s(.root, .child d'' idx .root) := by
        have hval := congrArg Subtype.val hEq
        simpa only [genParentEdge_val, GenTree.parent] using hval
      have hxy : s(x, y) = s(.child d' idx₀ .root, .child d'' idx .root) := by
        have hmap := congrArg (Sym2.map (localSwap d' idx₀)) hsym
        change s(localSwap d' idx₀ (localSwap d' idx₀ x),
            localSwap d' idx₀ (localSwap d' idx₀ y)) =
          s(localSwap d' idx₀ .root, localSwap d' idx₀ (.child d'' idx .root)) at hmap
        rw [localSwap_invol, localSwap_invol, hfix_w] at hmap
        exact hmap
      have hadj' : (genTreeGraph D d).Adj (.child d' idx₀ .root) (.child d'' idx .root) := by
        have hmem : s(.child d' idx₀ .root, .child d'' idx .root) ∈ (genTreeGraph D d).edgeSet := by
          rw [← hxy]; exact hadj
        exact hmem
      rcases genTreeGraph_adj_iff.mp hadj' with ⟨h1, hp1⟩ | ⟨h2, hp2⟩
      · simp [GenTree.parent] at hp1
      · simp [GenTree.parent] at hp2

/-- Helper: lifting adjacency inside a child subtree `T_{d'}` to `T_d`. -/
private theorem child_adj_of_adj {D d : ℕ} (d' : Fin d) (idx : Fin (2 ^ (D - d'.1)))
    {a b : GenTree D d'.1} (hab : (genTreeGraph D d'.1).Adj a b) :
    (genTreeGraph D d).Adj (.child d' idx a) (.child d' idx b) := by
  rcases genTreeGraph_adj_iff.mp hab with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
  · exact Or.inl ⟨(by intro h; cases h), GenTree.parent_child_of_ne d' idx a ha⟩
  · exact Or.inr ⟨(by intro h; cases h), GenTree.parent_child_of_ne d' idx b hb⟩

/-- `swapAtVertex v hv` preserves adjacency and non-forbiddenness on ALL non-forbidden edges. -/
theorem swapAtVertex_preserves_adj_and_nonforbidden {D : ℕ} :
    ∀ {d : ℕ} (v : GenTree D d) (hv : v ≠ .root) {x y : GenTree D d}
      (hadj : (genTreeGraph D d).Adj x y),
      ¬ IsForbiddenEdge v hv ⟨s(x, y), hadj⟩ →
      ∃ hadj' : (genTreeGraph D d).Adj (swapAtVertex v hv x) (swapAtVertex v hv y),
        ¬ IsForbiddenEdge v hv ⟨s(swapAtVertex v hv x, swapAtVertex v hv y), hadj'⟩
  | _, .root, h, _, _, _, _ => absurd rfl h
  | _, .child d' idx .root, _, _, _, hadj, hnf =>
    ⟨localSwap_preserves_adj d' idx hadj hnf,
     localSwap_preserves_nonforbidden d' idx hadj hnf⟩
  | d, .child d' idx (.child d'' idx' sub'), hv, x, y, hadj, hnf => by
    have hvSub : GenTree.child d'' idx' sub' ≠ .root := by intro h; cases h
    have hpar_v : GenTree.parent (.child d' idx (.child d'' idx' sub')) hv =
        .child d' idx (GenTree.parent (.child d'' idx' sub') hvSub) := rfl
    have hforb_lift : ∀ {a b : GenTree D d'.1} (hab : (genTreeGraph D d'.1).Adj a b),
        IsForbiddenEdge (.child d' idx (.child d'' idx' sub')) hv
            ⟨s(.child d' idx a, .child d' idx b), child_adj_of_adj d' idx hab⟩ ↔
          IsForbiddenEdge (.child d'' idx' sub') hvSub ⟨s(a, b), hab⟩ := by
      intro a b hab
      constructor
      · rintro (⟨hu, hEq⟩ | ⟨w, hw, hpw, hne, hlbl, hEq⟩)
        · left
          have huSub : GenTree.parent (.child d'' idx' sub') hvSub ≠ .root := by
            intro h0
            cases sub' with
            | root =>
              have hsym : s(GenTree.child d' idx a, GenTree.child d' idx b) =
                  s(GenTree.root, GenTree.child d' idx GenTree.root) :=
                congrArg Subtype.val hEq
              rw [Sym2.eq_iff] at hsym
              rcases hsym with ⟨h1, _⟩ | ⟨_, h2⟩
              · cases h1
              · cases h2
            | child _ _ _ => simp [GenTree.parent] at h0
          refine ⟨huSub, Subtype.ext ?_⟩
          have hsym : s(.child d' idx a, .child d' idx b) =
              s(GenTree.parent (.child d' idx (GenTree.parent (.child d'' idx' sub') hvSub)) hu,
                .child d' idx (GenTree.parent (.child d'' idx' sub') hvSub)) :=
            congrArg Subtype.val hEq
          rw [GenTree.parent_child_of_ne d' idx _ huSub] at hsym
          rw [genParentEdge_val]
          exact Sym2.map.injective (fun _ _ h => by cases h; rfl) hsym
        · right
          cases w with
          | root => exact absurd rfl hw
          | child d1 idx1 sub1 =>
            cases sub1 with
            | root =>
              dsimp only [GenTree.parent] at hpw
              cases hpw
            | child d2 idx2 sub2 =>
              have hwSub : GenTree.child d2 idx2 sub2 ≠ .root := by intro h; cases h
              have hpw' : GenTree.parent (.child d1 idx1 (.child d2 idx2 sub2)) hw =
                  .child d1 idx1 (GenTree.parent (.child d2 idx2 sub2) hwSub) := rfl
              rw [hpw', hpar_v] at hpw
              injection hpw with _ hd1 hidx1 hpar_eq
              subst d1
              have hidx_eq : idx1 = idx := eq_of_heq hidx1
              subst idx1
              have hpar_eq' : GenTree.parent (.child d2 idx2 sub2) hwSub =
                  GenTree.parent (.child d'' idx' sub') hvSub := eq_of_heq hpar_eq
              refine ⟨.child d2 idx2 sub2, hwSub, hpar_eq',
                fun h => hne (congrArg _ h), hlbl, Subtype.ext ?_⟩
              have hsym := congrArg Subtype.val hEq
              rw [genParentEdge_val, hpw'] at hsym
              rw [genParentEdge_val]
              exact Sym2.map.injective (fun _ _ h => by cases h; rfl) hsym
      · rintro (⟨huSub, hEq⟩ | ⟨wSub, hwSub, hpw, hne, hlbl, hEq⟩)
        · left
          refine ⟨(by rw [hpar_v]; intro h; cases h), Subtype.ext ?_⟩
          have hsym := congrArg Subtype.val hEq
          rw [genParentEdge_val] at hsym
          change s(.child d' idx a, .child d' idx b) =
            s(GenTree.parent (.child d' idx (GenTree.parent (.child d'' idx' sub') hvSub)) _,
              .child d' idx (GenTree.parent (.child d'' idx' sub') hvSub))
          rw [GenTree.parent_child_of_ne d' idx _ huSub]
          exact congrArg (Sym2.map (GenTree.child d' idx)) hsym
        · right
          refine ⟨.child d' idx wSub, (by intro h; cases h), ?_,
            fun h => hne (by cases h; rfl), hlbl, Subtype.ext ?_⟩
          · rw [GenTree.parent_child_of_ne d' idx wSub hwSub, hpw, hpar_v]
          · have hsym := congrArg Subtype.val hEq
            rw [genParentEdge_val] at hsym ⊢
            rw [GenTree.parent_child_of_ne d' idx wSub hwSub]
            exact congrArg (Sym2.map (GenTree.child d' idx)) hsym
    cases x with
    | root =>
      cases y with
      | root => exact absurd hadj ((genTreeGraph D d).loopless.irrefl _)
      | child dy idxy suby =>
        have hsuby_root : suby = .root := by
          rcases genTreeGraph_adj_iff.mp hadj with ⟨hx, _⟩ | ⟨hy, hpy⟩
          · exact absurd rfl hx
          · cases suby with
            | root => rfl
            | child _ _ _ => simp [GenTree.parent] at hpy
        subst hsuby_root
        by_cases hy : dy = d' ∧ idxy.1 = idx.1
        · rcases hy with ⟨hd, hi⟩
          subst dy
          have hi' : idxy = idx := Fin.ext hi
          subst idxy
          have huSub_ne : GenTree.parent (.child d'' idx' sub') hvSub ≠ .root := by
            intro h0
            cases sub' with
            | root =>
              apply hnf
              left
              exact ⟨(by intro h; cases h), rfl⟩
            | child _ _ _ => simp [GenTree.parent] at h0
          have hfix_r : swapAtVertex (.child d'' idx' sub') hvSub .root = .root := by
            cases sub' with
            | root => exfalso; exact huSub_ne rfl
            | child _ _ _ => rfl
          have hfx : swapAtVertex (.child d' idx (.child d'' idx' sub')) hv .root = .root := rfl
          have hfy : swapAtVertex (.child d' idx (.child d'' idx' sub')) hv
              (.child d' idx .root) = .child d' idx .root := by
            dsimp only [swapAtVertex, liftChildPerm, Equiv.coe_fn_mk]
            simp only [and_self, ↓reduceDIte, hfix_r]
          rw [hfx, hfy]
          exact ⟨hadj, hnf⟩
        · have hfx : swapAtVertex (.child d' idx (.child d'' idx' sub')) hv .root = .root := rfl
          have hfy : swapAtVertex (.child d' idx (.child d'' idx' sub')) hv
              (.child dy idxy .root) = .child dy idxy .root := by
            dsimp only [swapAtVertex, liftChildPerm, Equiv.coe_fn_mk]
            simp [hy]
          rw [hfx, hfy]
          exact ⟨hadj, hnf⟩
    | child dx idxx subx =>
      cases y with
      | root =>
        have hsubx_root : subx = .root := by
          rcases genTreeGraph_adj_iff.mp hadj with ⟨hx, hpx⟩ | ⟨hy, _⟩
          · cases subx with
            | root => rfl
            | child _ _ _ => simp [GenTree.parent] at hpx
          · exact absurd rfl hy
        subst hsubx_root
        by_cases hx : dx = d' ∧ idxx.1 = idx.1
        · rcases hx with ⟨hd, hi⟩
          subst dx
          have hi' : idxx = idx := Fin.ext hi
          subst idxx
          have huSub_ne : GenTree.parent (.child d'' idx' sub') hvSub ≠ .root := by
            intro h0
            cases sub' with
            | root =>
              apply hnf
              left
              refine ⟨(by intro h; cases h), Subtype.ext ?_⟩
              exact Sym2.eq_swap
            | child _ _ _ => simp [GenTree.parent] at h0
          have hfix_r : swapAtVertex (.child d'' idx' sub') hvSub .root = .root := by
            cases sub' with
            | root => exfalso; exact huSub_ne rfl
            | child _ _ _ => rfl
          have hfx : swapAtVertex (.child d' idx (.child d'' idx' sub')) hv
              (.child d' idx .root) = .child d' idx .root := by
            dsimp only [swapAtVertex, liftChildPerm, Equiv.coe_fn_mk]
            simp only [and_self, ↓reduceDIte, hfix_r]
          have hfy : swapAtVertex (.child d' idx (.child d'' idx' sub')) hv .root = .root := rfl
          rw [hfx, hfy]
          exact ⟨hadj, hnf⟩
        · have hfx : swapAtVertex (.child d' idx (.child d'' idx' sub')) hv
              (.child dx idxx .root) = .child dx idxx .root := by
            dsimp only [swapAtVertex, liftChildPerm, Equiv.coe_fn_mk]
            simp [hx]
          have hfy : swapAtVertex (.child d' idx (.child d'' idx' sub')) hv .root = .root := rfl
          rw [hfx, hfy]
          exact ⟨hadj, hnf⟩
      | child dy idxy suby =>
        have hsame : dx = dy ∧ idxx.1 = idxy.1 := by
          rcases genTreeGraph_adj_iff.mp hadj with ⟨hx, hpx⟩ | ⟨hy, hpy⟩
          · cases subx with
            | root => simp [GenTree.parent] at hpx
            | child _ _ _ =>
              dsimp only [GenTree.parent] at hpx
              injection hpx with _ h1 h2 _
              subst dx
              exact ⟨rfl, congrArg Fin.val (eq_of_heq h2)⟩
          · cases suby with
            | root => simp [GenTree.parent] at hpy
            | child _ _ _ =>
              dsimp only [GenTree.parent] at hpy
              injection hpy with _ h1 h2 _
              subst dy
              exact ⟨rfl, (congrArg Fin.val (eq_of_heq h2)).symm⟩
        rcases hsame with ⟨hxy_d, hi_xy⟩
        subst dy
        have hidx_xy : idxy = idxx := (Fin.ext hi_xy).symm
        subst idxy
        by_cases hx : dx = d' ∧ idxx.1 = idx.1
        · rcases hx with ⟨hd, hi⟩
          subst dx
          have hi' : idxx = idx := Fin.ext hi
          subst idxx
          have hab : (genTreeGraph D d'.1).Adj subx suby := by
            rcases genTreeGraph_adj_iff.mp hadj with ⟨h1, hp1⟩ | ⟨h2, hp2⟩
            · cases subx with
              | root => simp [GenTree.parent] at hp1
              | child _ _ _ =>
                rw [GenTree.parent_child_of_ne _ _ _ (by intro h; cases h)] at hp1
                cases hp1
                exact Or.inl ⟨(by intro h; cases h), rfl⟩
            · cases suby with
              | root => simp [GenTree.parent] at hp2
              | child _ _ _ =>
                rw [GenTree.parent_child_of_ne _ _ _ (by intro h; cases h)] at hp2
                cases hp2
                exact Or.inr ⟨(by intro h; cases h), rfl⟩
          have hnfSub : ¬ IsForbiddenEdge (.child d'' idx' sub') hvSub ⟨s(subx, suby), hab⟩ := by
            rwa [← hforb_lift hab]
          obtain ⟨hab', hnf'⟩ := swapAtVertex_preserves_adj_and_nonforbidden
            (.child d'' idx' sub') hvSub hab hnfSub
          have hfx : swapAtVertex (.child d' idx (.child d'' idx' sub')) hv (.child d' idx subx) =
              .child d' idx (swapAtVertex (.child d'' idx' sub') hvSub subx) := by
            dsimp only [swapAtVertex, liftChildPerm, Equiv.coe_fn_mk]
            simp only [and_self, ↓reduceDIte]
          have hfy : swapAtVertex (.child d' idx (.child d'' idx' sub')) hv (.child d' idx suby) =
              .child d' idx (swapAtVertex (.child d'' idx' sub') hvSub suby) := by
            dsimp only [swapAtVertex, liftChildPerm, Equiv.coe_fn_mk]
            simp only [and_self, ↓reduceDIte]
          rw [hfx, hfy]
          exact ⟨child_adj_of_adj d' idx hab', (hforb_lift hab').not.mpr hnf'⟩
        · have hfx : swapAtVertex (.child d' idx (.child d'' idx' sub')) hv (.child dx idxx subx) =
              .child dx idxx subx := by
            dsimp only [swapAtVertex, liftChildPerm, Equiv.coe_fn_mk]
            simp [hx]
          have hfy : swapAtVertex (.child d' idx (.child d'' idx' sub')) hv (.child dx idxx suby) =
              .child dx idxx suby := by
            dsimp only [swapAtVertex, liftChildPerm, Equiv.coe_fn_mk]
            simp [hx]
          rw [hfx, hfy]
          exact ⟨hadj, hnf⟩

/-- Edge involution `edgeSwapAtVertex v hv : Equiv.Perm (genTreeGraph D d).edgeSet`: maps every
non-forbidden edge by `Sym2.map (swapAtVertex v hv)` and fixes every forbidden edge pointwise. -/
noncomputable def edgeSwapAtVertex {D d : ℕ} (v : GenTree D d) (hv : v ≠ .root) :
    Equiv.Perm (genTreeGraph D d).edgeSet := by
  classical
  let f : (genTreeGraph D d).edgeSet → (genTreeGraph D d).edgeSet := fun e =>
    if hnf : ¬ IsForbiddenEdge v hv e then
      ⟨Sym2.map (swapAtVertex v hv) e.1, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y => exact (swapAtVertex_preserves_adj_and_nonforbidden v hv he hnf).1⟩
    else e
  have hinvol : Function.Involutive f := by
    intro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      by_cases hnf : ¬ IsForbiddenEdge v hv ⟨s(x, y), he⟩
      · have h1 := swapAtVertex_preserves_adj_and_nonforbidden v hv he hnf
        have hstep1 : f ⟨s(x, y), he⟩ =
            ⟨s(swapAtVertex v hv x, swapAtVertex v hv y), h1.1⟩ := by
          dsimp only [f]
          rw [dite_eq_left hnf]
          rfl
        rw [hstep1]
        have hnf2 : ¬ IsForbiddenEdge v hv
            ⟨s(swapAtVertex v hv x, swapAtVertex v hv y), h1.1⟩ := h1.2
        dsimp only [f]
        rw [dite_eq_left hnf2]
        refine Subtype.ext ?_
        change s(swapAtVertex v hv (swapAtVertex v hv x),
          swapAtVertex v hv (swapAtVertex v hv y)) = s(x, y)
        rw [swapAtVertex_invol, swapAtVertex_invol]
      · have hstep1 : f ⟨s(x, y), he⟩ = ⟨s(x, y), he⟩ := by
          dsimp only [f]; exact dite_eq_right hnf
        rw [hstep1, hstep1]
  exact Equiv.ofBijective f hinvol.bijective

/-- `edgeSwapAtVertex v hv` fixes `genParentEdge v hv` itself. -/
theorem edgeSwapAtVertex_self {D d : ℕ} (v : GenTree D d) (hv : v ≠ .root) :
    edgeSwapAtVertex v hv (genParentEdge v hv) = genParentEdge v hv := by
  classical
  have hnf : ¬ IsForbiddenEdge v hv (genParentEdge v hv) := by
    rintro (⟨hu, hEq⟩ | ⟨w, hw, _, hne, _, hEq⟩)
    · have hvp := genParentEdge_inj hEq
      have hd := GenTree.depth_parent v hv
      rw [← hvp] at hd; omega
    · exact hne (genParentEdge_inj hEq.symm)
  unfold edgeSwapAtVertex
  dsimp only [Equiv.ofBijective_apply]
  rw [dite_eq_left hnf]
  refine Subtype.ext ?_
  change Sym2.map (swapAtVertex v hv) (genParentEdge v hv).1 = (genParentEdge v hv).1
  rw [genParentEdge_val]
  change s(swapAtVertex v hv (GenTree.parent v hv), swapAtVertex v hv v) = s(GenTree.parent v hv, v)
  rw [(swapAtVertex_self_and_parent v hv).2, (swapAtVertex_self_and_parent v hv).1, Sym2.eq_swap]

/-- `edgeSwapAtVertex v hv` fixes every forbidden edge pointwise. -/
theorem edgeSwapAtVertex_of_forbidden {D d : ℕ} (v : GenTree D d) (hv : v ≠ .root)
    {e : (genTreeGraph D d).edgeSet} (hf : IsForbiddenEdge v hv e) :
    edgeSwapAtVertex v hv e = e := by
  classical
  unfold edgeSwapAtVertex
  dsimp only [Equiv.ofBijective_apply]
  exact dite_eq_right (not_not.mpr hf)

/-- `edgeSwapAtVertex v hv` acts as `Sym2.map (swapAtVertex v hv)` on every non-forbidden edge. -/
theorem edgeSwapAtVertex_val_of_not_forbidden {D d : ℕ} (v : GenTree D d) (hv : v ≠ .root)
    {e : (genTreeGraph D d).edgeSet} (hnf : ¬ IsForbiddenEdge v hv e) :
    (edgeSwapAtVertex v hv e).1 = Sym2.map (swapAtVertex v hv) e.1 := by
  classical
  unfold edgeSwapAtVertex
  dsimp only [Equiv.ofBijective_apply]
  rw [dite_eq_left hnf]

end Papers.arxiv_2405_07949
