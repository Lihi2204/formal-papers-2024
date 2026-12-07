module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Galindo, Jessica McDonald, "On
   graphs with chromatic number and maximum degree both equal to nine", arXiv:2408.12693 (v1),
   https://arxiv.org/abs/2408.12693v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MozhanPartition.Basic

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Forbidden Substructures and Edge-Deleted `K₃ ∨ E₆` Subgraphs

Formalization of the forbidden substructures (`F`, `R₁`–`R₁₀`, `Q`, `S`), edge-deleted subgraph
containment (`ContainsSubgraphMinus`, `k3JoinE6Minus`), containment implications, and finite
counterexamples to the claimed `R₄, R₅, R₇ ⊆ S` containment from Rachel Galindo and Jessica
McDonald, *"On graphs with chromatic number and maximum degree both equal to nine"*
(`arXiv:2408.12693`).

## Main declarations

- `Papers.arxiv_2408_12693.OnInducedOddCycle`, `OnInducedOddCycle.symm`,
  `onInducedOddCycle_of_triangle`: three vertices appearing consecutively along an induced odd
  cycle in `G`.
- `Papers.arxiv_2408_12693.IsFConfig`, `ContainsF`: induced odd cycle meeting a `K₄` at `v₃`,
  with all six vertices of degree `Δ(G)`.
- `Papers.arxiv_2408_12693.IsRConfig`, `ContainsR1`–`ContainsR10`: induced odd cycle `(v₁, v₆,
  v₂)` meeting two `K₄` cliques `{v₆, v₃, v₄, v₅}` and `{v₆, v₇, v₈, v₉}` at `v₆`, with the
  ten degree specifications from the paper's table of configurations.
- `Papers.arxiv_2408_12693.IsQConfig`, `ContainsQ`: induced odd cycle `(v₁, v₆, v₂)` meeting
  a `K₄` clique `{v₆, v₃, v₄, v₅}` at `v₆`, with `v₁, …, v₅` of degree `Δ(G)` and `v₆` of degree
  `Δ(G) - 1`.
- `Papers.arxiv_2408_12693.IsSConfig`, `ContainsS`: three triangles `{v₆, v₃, v₄}`,
  `{v₆, v₃, v₅}`, `{v₆, v₇, v₈}` meeting at `v₆`, with `v₃, v₄` of degree `Δ(G)` and `v₅, v₆`
  of degree `Δ(G) - 1`.
- `Papers.arxiv_2408_12693.IsSOddConfig`, `ContainsSOdd`: alternative induced-odd-cycle reading
  of `S` on seven distinct vertices `v₁, …, v₇`, with `(v₁, v₆, v₂)`, `(v₃, v₆, v₄)`, and
  `(v₅, v₆, v₇)` on induced odd cycles, `v₃, v₄` of degree `Δ(G)`, and `v₅, v₆` of degree
  `Δ(G) - 1`.
- `Papers.arxiv_2408_12693.ContainsSubgraphMinus`, `k3JoinE6Minus`,
  `k3JoinE6Minus_of_k3JoinE6_copy`, `k3JoinE6Minus_of_embedding_missing_le`: subgraph containment
  after deleting `k` edges, specialized to `(K₃ ∨ E₆)^{-k}`.
- Containment implications `containsR6_of_containsR2`, `containsR6_of_containsR5`,
  `containsQ_of_containsR1`, `containsQ_of_containsR3`, `containsQ_of_containsR10`,
  `containsS_of_containsR8`, `containsS_of_containsR9`, and
  `containsSOdd_of_containsR4`, `containsSOdd_of_containsR5`, `containsSOdd_of_containsR7`,
  `containsSOdd_of_containsR8`, `containsSOdd_of_containsR9`.
- Explicit finite counterexamples `not_forall_containsS_of_containsR4`,
  `not_forall_containsS_of_containsR5`, `not_forall_containsS_of_containsR7` on `27`-vertex
  graphs with `χ(G) = Δ(G) = 9`.

## Formalization notes

Since `ForbiddenGraphs.pdf` is absent from `.source/`, `IsSConfig` is reconstructed from Table 1
(`Δ`-vertices `v₃, v₄`; `(Δ - 1)`-vertices `v₅, v₆`) and the literal "three triangles" wording of
`main.tex:166` as `{v₆, v₃, v₄}`, `{v₆, v₃, v₅}`, `{v₆, v₇, v₈}` meeting at `v₆`. In Section 1,
the paper states that `R₄`, `R₅`, and `R₇` each contain `S`. When `(v₁, v₆, v₂)` lies on an induced
odd cycle of length `≥ 5`, `R₄` and `R₇` fail any triangle-based `S`, and `R₅` places its second
`(Δ - 1)`-vertex `v₇` in the second `K₄` rather than sharing `v₃` with `{v₆, v₃, v₄}`.
`not_forall_containsS_of_containsR4`, `not_forall_containsS_of_containsR5`, and
`not_forall_containsS_of_containsR7` give explicit `27`-vertex graphs with `χ(G) = Δ(G) = 9`
containing `R₄`, `R₅`, and `R₇` respectively, none of which contains `S`. Under the alternative
induced-odd-cycle reading `IsSOddConfig` / `ContainsSOdd` (aligned with `main.tex:101`, Table 1,
and `main.tex:769`), all five of `R₄, R₅, R₇, R₈, R₉` contain `S` (`containsSOdd_of_containsR4`
through `containsSOdd_of_containsR9`).
-/

public section

open scoped Finset SimpleGraph SimpleGraph.Copy

namespace Papers.arxiv_2408_12693

/-! ### 1. Induced Odd Cycles Through Three Consecutive Vertices -/

section OddCycle

/-- Three vertices `a, b, c` lie consecutively along an induced odd cycle in `G` if there is an
induced graph embedding `SimpleGraph.cycleGraph (2 * m + 3) ↪g G` sending `0 ↦ a`, `1 ↦ b`, and
`2 ↦ c`. -/
@[expose] def OnInducedOddCycle {V : Type*} (G : SimpleGraph V) (a b c : V) : Prop :=
  ∃ m : ℕ, ∃ e : SimpleGraph.cycleGraph (2 * m + 3) ↪g G, e 0 = a ∧ e 1 = b ∧ e 2 = c

/-- Definitional expansion of `OnInducedOddCycle`. -/
theorem onInducedOddCycle_def {V : Type*} (G : SimpleGraph V) (a b c : V) :
    OnInducedOddCycle G a b c =
      (∃ m : ℕ, ∃ e : SimpleGraph.cycleGraph (2 * m + 3) ↪g G,
        e 0 = a ∧ e 1 = b ∧ e 2 = c) := rfl

/-- Logical characterization of `OnInducedOddCycle`. -/
@[simp, grind =]
theorem onInducedOddCycle_iff {V : Type*} (G : SimpleGraph V) (a b c : V) :
    OnInducedOddCycle G a b c ↔
      ∃ m : ℕ, ∃ e : SimpleGraph.cycleGraph (2 * m + 3) ↪g G,
        e 0 = a ∧ e 1 = b ∧ e 2 = c := Iff.rfl

private def cycleRevFun (m : ℕ) (i : Fin (2 * m + 3)) : Fin (2 * m + 3) := 2 - i

private lemma cycleRevFun_inj (m : ℕ) : Function.Injective (cycleRevFun m) := by
  intro i j hij
  have hsub : (2 : Fin (2 * m + 3)) - (2 - i) = 2 - (2 - j) := congrArg (2 - ·) hij
  simpa [sub_sub_cancel] using hsub

private lemma cycleRevFun_adj (m : ℕ) (i j : Fin (2 * m + 3)) :
    (SimpleGraph.cycleGraph (2 * m + 3)).Adj (cycleRevFun m i) (cycleRevFun m j) ↔
      (SimpleGraph.cycleGraph (2 * m + 3)).Adj i j := by
  rw [SimpleGraph.cycleGraph_adj, SimpleGraph.cycleGraph_adj]
  have hij : (2 : Fin (2 * m + 3)) - i - (2 - j) = j - i := by abel
  have hji : (2 : Fin (2 * m + 3)) - j - (2 - i) = i - j := by abel
  simp only [cycleRevFun, hij, hji, or_comm]

/-- Reversing the orientation of the induced odd cycle swaps `a` and `c` around `b`. -/
theorem OnInducedOddCycle.symm {V : Type*} {G : SimpleGraph V} {a b c : V}
    (h : OnInducedOddCycle G a b c) : OnInducedOddCycle G c b a := by
  obtain ⟨m, e, h0, h1, h2⟩ := h
  let rev : SimpleGraph.cycleGraph (2 * m + 3) ↪g SimpleGraph.cycleGraph (2 * m + 3) :=
    { toFun := cycleRevFun m
      inj' := cycleRevFun_inj m
      map_rel_iff' := fun {i j} ↦ cycleRevFun_adj m i j }
  refine ⟨m, e.comp rev, ?_, ?_, ?_⟩
  · change e (2 - 0) = c
    rw [sub_zero, h2]
  · have h21 : (2 : Fin (2 * m + 3)) - 1 = 1 := by
      refine sub_eq_iff_eq_add.mpr (Fin.ext ?_)
      change 2 % (2 * m + 3) = (1 % (2 * m + 3) + 1 % (2 * m + 3)) % (2 * m + 3)
      have h1mod : 1 % (2 * m + 3) = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1mod, Nat.mod_eq_of_lt (by omega)]
    change e (2 - 1) = b
    rw [h21, h1]
  · change e (2 - 2) = a
    rw [sub_self, h0]

/-- If `(a, b, c)` lies consecutively on an induced odd cycle in `G`, then `a` and `b` are
adjacent. -/
theorem OnInducedOddCycle.adj_left {V : Type*} {G : SimpleGraph V} {a b c : V}
    (h : OnInducedOddCycle G a b c) : G.Adj a b := by
  obtain ⟨m, e, rfl, rfl, _⟩ := h
  exact e.map_rel_iff.mpr (SimpleGraph.cycleGraph_adj.mpr (Or.inr (by abel)))

/-- If `(a, b, c)` lies consecutively on an induced odd cycle in `G`, then `b` and `c` are
adjacent. -/
theorem OnInducedOddCycle.adj_right {V : Type*} {G : SimpleGraph V} {a b c : V}
    (h : OnInducedOddCycle G a b c) : G.Adj b c :=
  h.symm.adj_left.symm

/-- If `(a, b, c)` lies consecutively on an induced odd cycle in `G`, then `a ≠ c`. -/
theorem OnInducedOddCycle.ne_ends {V : Type*} {G : SimpleGraph V} {a b c : V}
    (h : OnInducedOddCycle G a b c) : a ≠ c := by
  obtain ⟨m, e, rfl, _, rfl⟩ := h
  intro heq
  have h02 : (0 : Fin (2 * m + 3)) = 2 := e.injective heq
  have hv : (0 : Fin (2 * m + 3)).val = (2 : Fin (2 * m + 3)).val := congrArg Fin.val h02
  change 0 = 2 % (2 * m + 3) at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

/-- Any triangle `a ~ b ~ c ~ a` in `G` forms an induced `3`-cycle (`m = 0`) passing through
`a, b, c` in order. -/
theorem onInducedOddCycle_of_triangle {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    OnInducedOddCycle G a b c := by
  let f : Fin 3 → V
    | 0 => a
    | 1 => b
    | 2 => c
  have hadj : ∀ i j : Fin 3, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph 3).Adj i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [f, SimpleGraph.irrefl, hab, hab.symm, hbc, hbc.symm, hac, hac.symm,
        true_iff] <;> decide
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f] at hij
    all_goals first
      | rfl
      | exact absurd hij hab.ne
      | exact absurd hij hab.symm.ne
      | exact absurd hij hac.ne
      | exact absurd hij hac.symm.ne
      | exact absurd hij hbc.ne
      | exact absurd hij hbc.symm.ne
  exact ⟨0, ⟨⟨f, hinj⟩, hadj _ _⟩, rfl, rfl, rfl⟩

end OddCycle

/-! ### 2. Forbidden Substructures `F`, `R₁`–`R₁₀`, `Q`, and `S` -/

section Substructures

/-- Underlying configuration `F`: six distinct vertices `v1, …, v6` where `(v1, v3, v2)` lies
consecutively on an induced odd cycle in `G` and `{v3, v4, v5, v6}` is a clique. -/
@[expose] def IsFConfig {V : Type*} (G : SimpleGraph V) (v1 v2 v3 v4 v5 v6 : V) : Prop :=
  [v1, v2, v3, v4, v5, v6].Nodup ∧ OnInducedOddCycle G v1 v3 v2 ∧ G.IsClique {v3, v4, v5, v6}

/-- Definitional expansion of `IsFConfig`. -/
theorem isFConfig_def {V : Type*} (G : SimpleGraph V) (v1 v2 v3 v4 v5 v6 : V) :
    IsFConfig G v1 v2 v3 v4 v5 v6 =
      ([v1, v2, v3, v4, v5, v6].Nodup ∧ OnInducedOddCycle G v1 v3 v2 ∧
        G.IsClique {v3, v4, v5, v6}) := rfl

/-- Logical characterization of `IsFConfig`. -/
@[simp, grind =]
theorem isFConfig_iff {V : Type*} (G : SimpleGraph V) (v1 v2 v3 v4 v5 v6 : V) :
    IsFConfig G v1 v2 v3 v4 v5 v6 ↔
      [v1, v2, v3, v4, v5, v6].Nodup ∧ OnInducedOddCycle G v1 v3 v2 ∧
        G.IsClique {v3, v4, v5, v6} := Iff.rfl

/-- `G` contains substructure `F` if it contains an `F`-configuration whose six vertices all have
degree `G.maxDegree`. -/
@[expose] def ContainsF {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ v1 v2 v3 v4 v5 v6, IsFConfig G v1 v2 v3 v4 v5 v6 ∧
    G.degree v1 = G.maxDegree ∧ G.degree v2 = G.maxDegree ∧
    G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
    G.degree v5 = G.maxDegree ∧ G.degree v6 = G.maxDegree

/-- Definitional expansion of `ContainsF`. -/
theorem containsF_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsF G =
      (∃ v1 v2 v3 v4 v5 v6, IsFConfig G v1 v2 v3 v4 v5 v6 ∧
        G.degree v1 = G.maxDegree ∧ G.degree v2 = G.maxDegree ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
        G.degree v5 = G.maxDegree ∧ G.degree v6 = G.maxDegree) := rfl

/-- Logical characterization of `ContainsF`. -/
@[simp, grind =]
theorem containsF_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsF G ↔
      ∃ v1 v2 v3 v4 v5 v6, IsFConfig G v1 v2 v3 v4 v5 v6 ∧
        G.degree v1 = G.maxDegree ∧ G.degree v2 = G.maxDegree ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
        G.degree v5 = G.maxDegree ∧ G.degree v6 = G.maxDegree := Iff.rfl

/-- Finset-membership characterization of `ContainsF` when `[DecidableEq V]` is available. -/
theorem containsF_iff_finset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsF G ↔
      ∃ v1 v2 v3 v4 v5 v6, IsFConfig G v1 v2 v3 v4 v5 v6 ∧
        ∀ u ∈ ({v1, v2, v3, v4, v5, v6} : Finset V), G.degree u = G.maxDegree := by
  simp only [containsF_iff, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq]

/-- Underlying configuration `R`: nine distinct vertices `v1, …, v9` where `(v1, v6, v2)` lies
consecutively on an induced odd cycle in `G`, and both `{v6, v3, v4, v5}` and `{v6, v7, v8, v9}`
are cliques. -/
@[expose] def IsRConfig {V : Type*} (G : SimpleGraph V) (v1 v2 v3 v4 v5 v6 v7 v8 v9 : V) : Prop :=
  [v1, v2, v3, v4, v5, v6, v7, v8, v9].Nodup ∧
    OnInducedOddCycle G v1 v6 v2 ∧
    G.IsClique {v6, v3, v4, v5} ∧
    G.IsClique {v6, v7, v8, v9}

/-- Definitional expansion of `IsRConfig`. -/
theorem isRConfig_def {V : Type*} (G : SimpleGraph V) (v1 v2 v3 v4 v5 v6 v7 v8 v9 : V) :
    IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 =
      ([v1, v2, v3, v4, v5, v6, v7, v8, v9].Nodup ∧
        OnInducedOddCycle G v1 v6 v2 ∧
        G.IsClique {v6, v3, v4, v5} ∧
        G.IsClique {v6, v7, v8, v9}) := rfl

/-- Logical characterization of `IsRConfig`. -/
@[simp, grind =]
theorem isRConfig_iff {V : Type*} (G : SimpleGraph V) (v1 v2 v3 v4 v5 v6 v7 v8 v9 : V) :
    IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ↔
      [v1, v2, v3, v4, v5, v6, v7, v8, v9].Nodup ∧
        OnInducedOddCycle G v1 v6 v2 ∧
        G.IsClique {v6, v3, v4, v5} ∧
        G.IsClique {v6, v7, v8, v9} := Iff.rfl

/-- `G` contains substructure `R₁`: an `R`-configuration with `Δ`-vertices `v1, v2, v3, v4, v5,
v7, v8, v9` and `(Δ - 1)`-vertex `v6`. -/
@[expose] def ContainsR1 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
    G.degree v1 = G.maxDegree ∧ G.degree v2 = G.maxDegree ∧
    G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
    G.degree v5 = G.maxDegree ∧ G.degree v7 = G.maxDegree ∧
    G.degree v8 = G.maxDegree ∧ G.degree v9 = G.maxDegree ∧
    G.degree v6 = G.maxDegree - 1

/-- Definitional expansion of `ContainsR1`. -/
theorem containsR1_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsR1 G =
      (∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
        G.degree v1 = G.maxDegree ∧ G.degree v2 = G.maxDegree ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
        G.degree v5 = G.maxDegree ∧ G.degree v7 = G.maxDegree ∧
        G.degree v8 = G.maxDegree ∧ G.degree v9 = G.maxDegree ∧
        G.degree v6 = G.maxDegree - 1) := rfl

/-- Logical characterization of `ContainsR1`. -/
@[simp, grind =]
theorem containsR1_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsR1 G ↔
      ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
        G.degree v1 = G.maxDegree ∧ G.degree v2 = G.maxDegree ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
        G.degree v5 = G.maxDegree ∧ G.degree v7 = G.maxDegree ∧
        G.degree v8 = G.maxDegree ∧ G.degree v9 = G.maxDegree ∧
        G.degree v6 = G.maxDegree - 1 := Iff.rfl

/-- `G` contains substructure `R₂`: an `R`-configuration with `Δ`-vertices `v3, v4, v5, v7, v8,
v9` and `(Δ - 1)`-vertex `v6`. -/
@[expose] def ContainsR2 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
    G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
    G.degree v5 = G.maxDegree ∧ G.degree v7 = G.maxDegree ∧
    G.degree v8 = G.maxDegree ∧ G.degree v9 = G.maxDegree ∧
    G.degree v6 = G.maxDegree - 1

/-- Definitional expansion of `ContainsR2`. -/
theorem containsR2_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsR2 G =
      (∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
        G.degree v5 = G.maxDegree ∧ G.degree v7 = G.maxDegree ∧
        G.degree v8 = G.maxDegree ∧ G.degree v9 = G.maxDegree ∧
        G.degree v6 = G.maxDegree - 1) := rfl

/-- Logical characterization of `ContainsR2`. -/
@[simp, grind =]
theorem containsR2_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsR2 G ↔
      ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
        G.degree v5 = G.maxDegree ∧ G.degree v7 = G.maxDegree ∧
        G.degree v8 = G.maxDegree ∧ G.degree v9 = G.maxDegree ∧
        G.degree v6 = G.maxDegree - 1 := Iff.rfl

/-- `G` contains substructure `R₃`: an `R`-configuration with `Δ`-vertices `v3, v4, v5, v7, v8,
v9` and `(Δ - 1)`-vertices `v1, v6`. -/
@[expose] def ContainsR3 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
    G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
    G.degree v5 = G.maxDegree ∧ G.degree v7 = G.maxDegree ∧
    G.degree v8 = G.maxDegree ∧ G.degree v9 = G.maxDegree ∧
    G.degree v1 = G.maxDegree - 1 ∧ G.degree v6 = G.maxDegree - 1

/-- Definitional expansion of `ContainsR3`. -/
theorem containsR3_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsR3 G =
      (∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
        G.degree v5 = G.maxDegree ∧ G.degree v7 = G.maxDegree ∧
        G.degree v8 = G.maxDegree ∧ G.degree v9 = G.maxDegree ∧
        G.degree v1 = G.maxDegree - 1 ∧ G.degree v6 = G.maxDegree - 1) := rfl

/-- Logical characterization of `ContainsR3`. -/
@[simp, grind =]
theorem containsR3_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsR3 G ↔
      ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
        G.degree v5 = G.maxDegree ∧ G.degree v7 = G.maxDegree ∧
        G.degree v8 = G.maxDegree ∧ G.degree v9 = G.maxDegree ∧
        G.degree v1 = G.maxDegree - 1 ∧ G.degree v6 = G.maxDegree - 1 := Iff.rfl

/-- `G` contains substructure `R₄`: an `R`-configuration with `Δ`-vertices `v3, v4, v5` and
`(Δ - 1)`-vertices `v1, v6`. -/
@[expose] def ContainsR4 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
    G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧ G.degree v5 = G.maxDegree ∧
    G.degree v1 = G.maxDegree - 1 ∧ G.degree v6 = G.maxDegree - 1

/-- Definitional expansion of `ContainsR4`. -/
theorem containsR4_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsR4 G =
      (∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧ G.degree v5 = G.maxDegree ∧
        G.degree v1 = G.maxDegree - 1 ∧ G.degree v6 = G.maxDegree - 1) := rfl

/-- Logical characterization of `ContainsR4`. -/
@[simp, grind =]
theorem containsR4_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsR4 G ↔
      ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧ G.degree v5 = G.maxDegree ∧
        G.degree v1 = G.maxDegree - 1 ∧ G.degree v6 = G.maxDegree - 1 := Iff.rfl

/-- `G` contains substructure `R₅`: an `R`-configuration with `Δ`-vertices `v3, v4, v5` and
`(Δ - 1)`-vertices `v6, v7`. -/
@[expose] def ContainsR5 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
    G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧ G.degree v5 = G.maxDegree ∧
    G.degree v6 = G.maxDegree - 1 ∧ G.degree v7 = G.maxDegree - 1

/-- Definitional expansion of `ContainsR5`. -/
theorem containsR5_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsR5 G =
      (∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧ G.degree v5 = G.maxDegree ∧
        G.degree v6 = G.maxDegree - 1 ∧ G.degree v7 = G.maxDegree - 1) := rfl

/-- Logical characterization of `ContainsR5`. -/
@[simp, grind =]
theorem containsR5_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsR5 G ↔
      ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧ G.degree v5 = G.maxDegree ∧
        G.degree v6 = G.maxDegree - 1 ∧ G.degree v7 = G.maxDegree - 1 := Iff.rfl

/-- `G` contains substructure `R₆`: an `R`-configuration with `Δ`-vertices `v3, v4, v5` and
`(Δ - 1)`-vertex `v6`. -/
@[expose] def ContainsR6 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
    G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧ G.degree v5 = G.maxDegree ∧
    G.degree v6 = G.maxDegree - 1

/-- Definitional expansion of `ContainsR6`. -/
theorem containsR6_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsR6 G =
      (∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧ G.degree v5 = G.maxDegree ∧
        G.degree v6 = G.maxDegree - 1) := rfl

/-- Logical characterization of `ContainsR6`. -/
@[simp, grind =]
theorem containsR6_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsR6 G ↔
      ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧ G.degree v5 = G.maxDegree ∧
        G.degree v6 = G.maxDegree - 1 := Iff.rfl

/-- `G` contains substructure `R₇`: an `R`-configuration with `Δ`-vertices `v1, v2` and
`(Δ - 1)`-vertices `v6, v7`. -/
@[expose] def ContainsR7 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
    G.degree v1 = G.maxDegree ∧ G.degree v2 = G.maxDegree ∧
    G.degree v6 = G.maxDegree - 1 ∧ G.degree v7 = G.maxDegree - 1

/-- Definitional expansion of `ContainsR7`. -/
theorem containsR7_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsR7 G =
      (∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
        G.degree v1 = G.maxDegree ∧ G.degree v2 = G.maxDegree ∧
        G.degree v6 = G.maxDegree - 1 ∧ G.degree v7 = G.maxDegree - 1) := rfl

/-- Logical characterization of `ContainsR7`. -/
@[simp, grind =]
theorem containsR7_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsR7 G ↔
      ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
        G.degree v1 = G.maxDegree ∧ G.degree v2 = G.maxDegree ∧
        G.degree v6 = G.maxDegree - 1 ∧ G.degree v7 = G.maxDegree - 1 := Iff.rfl

/-- `G` contains substructure `R₈`: an `R`-configuration with `Δ`-vertices `v3, v4` and
`(Δ - 1)`-vertices `v1, v5, v6`. -/
@[expose] def ContainsR8 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
    G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
    G.degree v1 = G.maxDegree - 1 ∧ G.degree v5 = G.maxDegree - 1 ∧
    G.degree v6 = G.maxDegree - 1

/-- Definitional expansion of `ContainsR8`. -/
theorem containsR8_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsR8 G =
      (∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
        G.degree v1 = G.maxDegree - 1 ∧ G.degree v5 = G.maxDegree - 1 ∧
        G.degree v6 = G.maxDegree - 1) := rfl

/-- Logical characterization of `ContainsR8`. -/
@[simp, grind =]
theorem containsR8_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsR8 G ↔
      ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
        G.degree v1 = G.maxDegree - 1 ∧ G.degree v5 = G.maxDegree - 1 ∧
        G.degree v6 = G.maxDegree - 1 := Iff.rfl

/-- `G` contains substructure `R₉`: an `R`-configuration with `Δ`-vertices `v3, v4` and
`(Δ - 1)`-vertices `v5, v6, v7`. -/
@[expose] def ContainsR9 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
    G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
    G.degree v5 = G.maxDegree - 1 ∧ G.degree v6 = G.maxDegree - 1 ∧
    G.degree v7 = G.maxDegree - 1

/-- Definitional expansion of `ContainsR9`. -/
theorem containsR9_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsR9 G =
      (∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
        G.degree v5 = G.maxDegree - 1 ∧ G.degree v6 = G.maxDegree - 1 ∧
        G.degree v7 = G.maxDegree - 1) := rfl

/-- Logical characterization of `ContainsR9`. -/
@[simp, grind =]
theorem containsR9_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsR9 G ↔
      ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
        G.degree v5 = G.maxDegree - 1 ∧ G.degree v6 = G.maxDegree - 1 ∧
        G.degree v7 = G.maxDegree - 1 := Iff.rfl

/-- `G` contains substructure `R₁₀`: an `R`-configuration with `Δ`-vertices `v1, v2, v3, v4, v5`
and `(Δ - 1)`-vertices `v6, v7`. -/
@[expose] def ContainsR10 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
    G.degree v1 = G.maxDegree ∧ G.degree v2 = G.maxDegree ∧
    G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
    G.degree v5 = G.maxDegree ∧
    G.degree v6 = G.maxDegree - 1 ∧ G.degree v7 = G.maxDegree - 1

/-- Definitional expansion of `ContainsR10`. -/
theorem containsR10_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsR10 G =
      (∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
        G.degree v1 = G.maxDegree ∧ G.degree v2 = G.maxDegree ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
        G.degree v5 = G.maxDegree ∧
        G.degree v6 = G.maxDegree - 1 ∧ G.degree v7 = G.maxDegree - 1) := rfl

/-- Logical characterization of `ContainsR10`. -/
@[simp, grind =]
theorem containsR10_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsR10 G ↔
      ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9, IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9 ∧
        G.degree v1 = G.maxDegree ∧ G.degree v2 = G.maxDegree ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
        G.degree v5 = G.maxDegree ∧
        G.degree v6 = G.maxDegree - 1 ∧ G.degree v7 = G.maxDegree - 1 := Iff.rfl

/-- Underlying configuration `Q`: six distinct vertices `v1, …, v6` where `(v1, v6, v2)` lies
consecutively on an induced odd cycle in `G` and `{v6, v3, v4, v5}` is a clique. -/
@[expose] def IsQConfig {V : Type*} (G : SimpleGraph V) (v1 v2 v3 v4 v5 v6 : V) : Prop :=
  [v1, v2, v3, v4, v5, v6].Nodup ∧ OnInducedOddCycle G v1 v6 v2 ∧ G.IsClique {v6, v3, v4, v5}

/-- Definitional expansion of `IsQConfig`. -/
theorem isQConfig_def {V : Type*} (G : SimpleGraph V) (v1 v2 v3 v4 v5 v6 : V) :
    IsQConfig G v1 v2 v3 v4 v5 v6 =
      ([v1, v2, v3, v4, v5, v6].Nodup ∧ OnInducedOddCycle G v1 v6 v2 ∧
        G.IsClique {v6, v3, v4, v5}) := rfl

/-- Logical characterization of `IsQConfig`. -/
@[simp, grind =]
theorem isQConfig_iff {V : Type*} (G : SimpleGraph V) (v1 v2 v3 v4 v5 v6 : V) :
    IsQConfig G v1 v2 v3 v4 v5 v6 ↔
      [v1, v2, v3, v4, v5, v6].Nodup ∧ OnInducedOddCycle G v1 v6 v2 ∧
        G.IsClique {v6, v3, v4, v5} := Iff.rfl

/-- `G` contains substructure `Q`: a `Q`-configuration with `Δ`-vertices `v1, v2, v3, v4, v5`
and `(Δ - 1)`-vertex `v6`. -/
@[expose] def ContainsQ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ v1 v2 v3 v4 v5 v6, IsQConfig G v1 v2 v3 v4 v5 v6 ∧
    G.degree v1 = G.maxDegree ∧ G.degree v2 = G.maxDegree ∧
    G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
    G.degree v5 = G.maxDegree ∧ G.degree v6 = G.maxDegree - 1

/-- Definitional expansion of `ContainsQ`. -/
theorem containsQ_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsQ G =
      (∃ v1 v2 v3 v4 v5 v6, IsQConfig G v1 v2 v3 v4 v5 v6 ∧
        G.degree v1 = G.maxDegree ∧ G.degree v2 = G.maxDegree ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
        G.degree v5 = G.maxDegree ∧ G.degree v6 = G.maxDegree - 1) := rfl

/-- Logical characterization of `ContainsQ`. -/
@[simp, grind =]
theorem containsQ_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsQ G ↔
      ∃ v1 v2 v3 v4 v5 v6, IsQConfig G v1 v2 v3 v4 v5 v6 ∧
        G.degree v1 = G.maxDegree ∧ G.degree v2 = G.maxDegree ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
        G.degree v5 = G.maxDegree ∧ G.degree v6 = G.maxDegree - 1 := Iff.rfl

/-- Underlying configuration `S`: six distinct vertices `v3, v4, v5, v6, v7, v8` forming three
triangles `{v6, v3, v4}`, `{v6, v3, v5}`, and `{v6, v7, v8}` meeting at `v6`. -/
@[expose] def IsSConfig {V : Type*} (G : SimpleGraph V) (v3 v4 v5 v6 v7 v8 : V) : Prop :=
  [v3, v4, v5, v6, v7, v8].Nodup ∧
    G.IsClique {v6, v3, v4} ∧
    G.IsClique {v6, v3, v5} ∧
    G.IsClique {v6, v7, v8}

/-- Definitional expansion of `IsSConfig`. -/
theorem isSConfig_def {V : Type*} (G : SimpleGraph V) (v3 v4 v5 v6 v7 v8 : V) :
    IsSConfig G v3 v4 v5 v6 v7 v8 =
      ([v3, v4, v5, v6, v7, v8].Nodup ∧
        G.IsClique {v6, v3, v4} ∧
        G.IsClique {v6, v3, v5} ∧
        G.IsClique {v6, v7, v8}) := rfl

/-- Logical characterization of `IsSConfig`. -/
@[simp, grind =]
theorem isSConfig_iff {V : Type*} (G : SimpleGraph V) (v3 v4 v5 v6 v7 v8 : V) :
    IsSConfig G v3 v4 v5 v6 v7 v8 ↔
      [v3, v4, v5, v6, v7, v8].Nodup ∧
        G.IsClique {v6, v3, v4} ∧
        G.IsClique {v6, v3, v5} ∧
        G.IsClique {v6, v7, v8} := Iff.rfl

/-- `G` contains substructure `S`: an `S`-configuration with `Δ`-vertices `v3, v4` and
`(Δ - 1)`-vertices `v5, v6`. -/
@[expose] def ContainsS {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ v3 v4 v5 v6 v7 v8, IsSConfig G v3 v4 v5 v6 v7 v8 ∧
    G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
    G.degree v5 = G.maxDegree - 1 ∧ G.degree v6 = G.maxDegree - 1

/-- Definitional expansion of `ContainsS`. -/
theorem containsS_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsS G =
      (∃ v3 v4 v5 v6 v7 v8, IsSConfig G v3 v4 v5 v6 v7 v8 ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
        G.degree v5 = G.maxDegree - 1 ∧ G.degree v6 = G.maxDegree - 1) := rfl

/-- Logical characterization of `ContainsS`. -/
@[simp, grind =]
theorem containsS_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsS G ↔
      ∃ v3 v4 v5 v6 v7 v8, IsSConfig G v3 v4 v5 v6 v7 v8 ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
        G.degree v5 = G.maxDegree - 1 ∧ G.degree v6 = G.maxDegree - 1 := Iff.rfl

/-- Alternative induced-odd-cycle configuration `S`: seven distinct vertices `v1, …, v7` where
`(v1, v6, v2)`, `(v3, v6, v4)`, and `(v5, v6, v7)` each lie consecutively along induced odd cycles
meeting at `v6`. -/
@[expose] def IsSOddConfig {V : Type*} (G : SimpleGraph V) (v1 v2 v3 v4 v5 v6 v7 : V) : Prop :=
  [v1, v2, v3, v4, v5, v6, v7].Nodup ∧
    OnInducedOddCycle G v1 v6 v2 ∧
    OnInducedOddCycle G v3 v6 v4 ∧
    OnInducedOddCycle G v5 v6 v7

/-- Definitional expansion of `IsSOddConfig`. -/
theorem isSOddConfig_def {V : Type*} (G : SimpleGraph V) (v1 v2 v3 v4 v5 v6 v7 : V) :
    IsSOddConfig G v1 v2 v3 v4 v5 v6 v7 =
      ([v1, v2, v3, v4, v5, v6, v7].Nodup ∧
        OnInducedOddCycle G v1 v6 v2 ∧
        OnInducedOddCycle G v3 v6 v4 ∧
        OnInducedOddCycle G v5 v6 v7) := rfl

/-- Logical characterization of `IsSOddConfig`. -/
theorem isSOddConfig_iff {V : Type*} (G : SimpleGraph V) (v1 v2 v3 v4 v5 v6 v7 : V) :
    IsSOddConfig G v1 v2 v3 v4 v5 v6 v7 ↔
      [v1, v2, v3, v4, v5, v6, v7].Nodup ∧
        OnInducedOddCycle G v1 v6 v2 ∧
        OnInducedOddCycle G v3 v6 v4 ∧
        OnInducedOddCycle G v5 v6 v7 := Iff.rfl

/-- `G` contains the induced-odd-cycle form of `S` (`ContainsSOdd`): an `IsSOddConfig` with
`Δ`-vertices `v3, v4` and `(Δ - 1)`-vertices `v5, v6`. -/
@[expose] def ContainsSOdd {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∃ v1 v2 v3 v4 v5 v6 v7, IsSOddConfig G v1 v2 v3 v4 v5 v6 v7 ∧
    G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
    G.degree v5 = G.maxDegree - 1 ∧ G.degree v6 = G.maxDegree - 1

/-- Definitional expansion of `ContainsSOdd`. -/
theorem containsSOdd_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsSOdd G =
      (∃ v1 v2 v3 v4 v5 v6 v7, IsSOddConfig G v1 v2 v3 v4 v5 v6 v7 ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
        G.degree v5 = G.maxDegree - 1 ∧ G.degree v6 = G.maxDegree - 1) := rfl

/-- Logical characterization of `ContainsSOdd`. -/
theorem containsSOdd_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContainsSOdd G ↔
      ∃ v1 v2 v3 v4 v5 v6 v7, IsSOddConfig G v1 v2 v3 v4 v5 v6 v7 ∧
        G.degree v3 = G.maxDegree ∧ G.degree v4 = G.maxDegree ∧
        G.degree v5 = G.maxDegree - 1 ∧ G.degree v6 = G.maxDegree - 1 := Iff.rfl

end Substructures

/-! ### 3. Edge-Deleted Subgraphs and `(K₃ ∨ E₆)^{-k}` -/

section SubgraphMinus

/-- `G` contains `H` minus `k` edges (`H^{-k}`) if some spanning subgraph `H' ≤ H` obtained by
removing `k` edges embeds into `G` (`H' ⊑ G`). -/
@[expose] def ContainsSubgraphMinus {U V : Type*}
    (H : SimpleGraph U) (k : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ H' : SimpleGraph U, H' ≤ H ∧ (H.edgeSet \ H'.edgeSet).Finite ∧
    (H.edgeSet \ H'.edgeSet).ncard = k ∧ (H' ⊑ G)

/-- Definitional expansion of `ContainsSubgraphMinus`. -/
theorem containsSubgraphMinus_def {U V : Type*}
    (H : SimpleGraph U) (k : ℕ) (G : SimpleGraph V) :
    ContainsSubgraphMinus H k G =
      (∃ H' : SimpleGraph U, H' ≤ H ∧ (H.edgeSet \ H'.edgeSet).Finite ∧
        (H.edgeSet \ H'.edgeSet).ncard = k ∧ (H' ⊑ G)) := rfl

/-- Logical characterization of `ContainsSubgraphMinus`. -/
@[simp, grind =]
theorem containsSubgraphMinus_iff {U V : Type*}
    (H : SimpleGraph U) (k : ℕ) (G : SimpleGraph V) :
    ContainsSubgraphMinus H k G ↔
      ∃ H' : SimpleGraph U, H' ≤ H ∧ (H.edgeSet \ H'.edgeSet).Finite ∧
        (H.edgeSet \ H'.edgeSet).ncard = k ∧ (H' ⊑ G) := Iff.rfl

/-- `G` contains `(K₃ ∨ E₆)^{-k}` as a subgraph. -/
@[expose] def k3JoinE6Minus (k : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  ContainsSubgraphMinus SimpleGraph.k3JoinE6 k G

/-- Definitional expansion of `k3JoinE6Minus`. -/
theorem k3JoinE6Minus_def (k : ℕ) {V : Type*} (G : SimpleGraph V) :
    k3JoinE6Minus k G = ContainsSubgraphMinus SimpleGraph.k3JoinE6 k G := rfl

/-- Logical characterization of `k3JoinE6Minus`. -/
@[simp, grind =]
theorem k3JoinE6Minus_iff (k : ℕ) {V : Type*} (G : SimpleGraph V) :
    k3JoinE6Minus k G ↔ ContainsSubgraphMinus SimpleGraph.k3JoinE6 k G := Iff.rfl

/-- The complete join `SimpleGraph.k3JoinE6` has `21` edges (`3` in `K₃` and `18` across). -/
theorem card_edgeFinset_k3JoinE6 : #SimpleGraph.k3JoinE6.edgeFinset = 21 := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges SimpleGraph.k3JoinE6
  have hdeg : ∑ v : Fin 3 ⊕ Fin 6, SimpleGraph.k3JoinE6.degree v = 42 := by decide
  omega

/-- If an embedding `f : U ↪ V` preserves all edges of `H` outside a finset `M` of cardinality at
most `k ≤ #H.edgeFinset`, then `G` contains `H^{-k}`. -/
theorem containsSubgraphMinus_of_missing_finset {U V : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj] {k : ℕ} {G : SimpleGraph V}
    (hk : k ≤ #H.edgeFinset) (f : U ↪ V)
    (M : Finset (Sym2 U)) (hM : #M ≤ k)
    (hf : ∀ {u w : U}, H.Adj u w → s(u, w) ∉ M → G.Adj (f u) (f w)) :
    ContainsSubgraphMinus H k G := by
  classical
  have hle : #H.edgeFinset - k ≤ #(H.edgeFinset \ M) := by
    have hcard : #H.edgeFinset ≤ #(H.edgeFinset \ M) + #M :=
      Finset.card_le_card_sdiff_add_card
    omega
  obtain ⟨E', hE'sub, hE'card⟩ := Finset.exists_subset_card_eq hle
  let H' : SimpleGraph U :=
    { Adj := fun u w ↦ s(u, w) ∈ E'
      symm := ⟨fun u w h ↦ by rw [Sym2.eq_swap]; exact h⟩
      loopless := ⟨fun u h ↦
        H.loopless.irrefl u (H.mem_edgeFinset.mp (Finset.mem_sdiff.mp (hE'sub h)).1)⟩ }
  have hsub : H' ≤ H := fun u w h ↦ H.mem_edgeFinset.mp (Finset.mem_sdiff.mp (hE'sub h)).1
  have hE'eq : H'.edgeSet = (E' : Set (Sym2 U)) := by
    ext e
    induction e using Sym2.ind with
    | h u w => rfl
  have hHeq : H.edgeSet = (H.edgeFinset : Set (Sym2 U)) := (H.coe_edgeFinset).symm
  have hsdiff :
      H.edgeSet \ H'.edgeSet = ((H.edgeFinset \ E' : Finset (Sym2 U)) : Set (Sym2 U)) := by
    rw [hHeq, hE'eq, Finset.coe_sdiff]
  have hE'subH : E' ⊆ H.edgeFinset := Finset.Subset.trans hE'sub Finset.sdiff_subset
  refine ⟨H', hsub, hsdiff ▸ Finset.finite_toSet _, ?_, ⟨⟨⟨f, fun {u w} huw ↦ ?_⟩, f.injective⟩⟩⟩
  · rw [hsdiff, Set.ncard_coe_finset, Finset.card_sdiff_of_subset hE'subH, hE'card,
      Nat.sub_sub_self hk]
  · have hmem := Finset.mem_sdiff.mp (hE'sub huw)
    exact hf (H.mem_edgeFinset.mp hmem.1) hmem.2

/-- If `k ≤ 21` and an embedding `f : Fin 3 ⊕ Fin 6 ↪ V` preserves all edges of
`SimpleGraph.k3JoinE6` outside a finset `M` with `#M ≤ k`, then `k3JoinE6Minus k G`. -/
theorem k3JoinE6Minus_of_missing_finset {k : ℕ} {V : Type*} {G : SimpleGraph V}
    (hk : k ≤ 21) (f : Fin 3 ⊕ Fin 6 ↪ V)
    (M : Finset (Sym2 (Fin 3 ⊕ Fin 6))) (hM : #M ≤ k)
    (hf : ∀ {u w : Fin 3 ⊕ Fin 6},
      SimpleGraph.k3JoinE6.Adj u w → s(u, w) ∉ M → G.Adj (f u) (f w)) :
    k3JoinE6Minus k G :=
  containsSubgraphMinus_of_missing_finset (card_edgeFinset_k3JoinE6 ▸ hk) f M hM hf

/-- If `k ≤ 21` and `SimpleGraph.k3JoinE6 ⊑ G`, then `k3JoinE6Minus k G`. -/
theorem k3JoinE6Minus_of_k3JoinE6_copy {k : ℕ} {V : Type*} {G : SimpleGraph V}
    (hk : k ≤ 21) (hcopy : SimpleGraph.k3JoinE6 ⊑ G) :
    k3JoinE6Minus k G := by
  obtain ⟨f⟩ := hcopy
  exact k3JoinE6Minus_of_missing_finset hk f.toEmbedding ∅ (by simp)
    fun {u w} huw _ ↦ f.toHom.map_rel huw

/-- If `k ≤ 21` and `f : Fin 3 ⊕ Fin 6 ↪ V` fails to preserve at most `k` edges of
`SimpleGraph.k3JoinE6`, then `k3JoinE6Minus k G`. -/
theorem k3JoinE6Minus_of_embedding_missing_le {k : ℕ} {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hk : k ≤ 21) (f : Fin 3 ⊕ Fin 6 ↪ V)
    (hmiss : #(SimpleGraph.k3JoinE6.edgeFinset \ (G.comap f).edgeFinset) ≤ k) :
    k3JoinE6Minus k G :=
  k3JoinE6Minus_of_missing_finset hk f _ hmiss fun {u w} huw hnot ↦ by
    by_contra hadj
    exact hnot (Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr huw, by simp [hadj]⟩)

end SubgraphMinus

/-! ### 4. Containment Implications Between Forbidden Substructures -/

section Implications

/-- Every graph containing `R₂` also contains `R₆`. -/
theorem containsR6_of_containsR2 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : ContainsR2 G) : ContainsR6 G := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, hR, hd3, hd4, hd5, _, _, _, hd6⟩ := h
  exact ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, hR, hd3, hd4, hd5, hd6⟩

/-- Every graph containing `R₅` also contains `R₆`. -/
theorem containsR6_of_containsR5 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : ContainsR5 G) : ContainsR6 G := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, hR, hd3, hd4, hd5, hd6, _⟩ := h
  exact ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, hR, hd3, hd4, hd5, hd6⟩

/-- Every graph containing `R₁` also contains `Q`. -/
theorem containsQ_of_containsR1 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : ContainsR1 G) : ContainsQ G := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9,
    ⟨hnodup, hcyc, hcl1, _⟩, hd1, hd2, hd3, hd4, hd5, _, _, _, hd6⟩ := h
  have hnodup' : [v1, v2, v3, v4, v5, v6].Nodup :=
    hnodup.sublist (by simp)
  exact ⟨v1, v2, v3, v4, v5, v6, ⟨hnodup', hcyc, hcl1⟩, hd1, hd2, hd3, hd4, hd5, hd6⟩

/-- Every graph containing `R₃` also contains `Q` (using the triangle `{v7, v6, v8}` in
`{v6, v7, v8, v9}` as the induced odd cycle). -/
theorem containsQ_of_containsR3 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : ContainsR3 G) : ContainsQ G := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9,
    ⟨hnodup, _, hcl1, hcl2⟩, hd3, hd4, hd5, hd7, hd8, _, _, hd6⟩ := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨_, _, ⟨h34, h35, h36, h37, h38, _⟩, ⟨h45, h46, h47, h48, _⟩,
    ⟨h56, h57, h58, _⟩, ⟨h67, h68, _⟩, ⟨h78, _⟩, _⟩
  have hnodup' : [v7, v8, v3, v4, v5, v6].Nodup := by
    simp [h78, Ne.symm h37, Ne.symm h47, Ne.symm h57, Ne.symm h67,
      Ne.symm h38, Ne.symm h48, Ne.symm h58, Ne.symm h68,
      h34, h35, h36, h45, h46, h56]
  have h76 : G.Adj v7 v6 := hcl2 (by simp) (by simp) (Ne.symm h67)
  have h68 : G.Adj v6 v8 := hcl2 (by simp) (by simp) h68
  have h78' : G.Adj v7 v8 := hcl2 (by simp) (by simp) h78
  exact ⟨v7, v8, v3, v4, v5, v6,
    ⟨hnodup', onInducedOddCycle_of_triangle h76 h68 h78', hcl1⟩,
    hd7, hd8, hd3, hd4, hd5, hd6⟩

/-- Every graph containing `R₁₀` also contains `Q`. -/
theorem containsQ_of_containsR10 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : ContainsR10 G) : ContainsQ G := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9,
    ⟨hnodup, hcyc, hcl1, _⟩, hd1, hd2, hd3, hd4, hd5, hd6, _⟩ := h
  have hnodup' : [v1, v2, v3, v4, v5, v6].Nodup :=
    hnodup.sublist (by simp)
  exact ⟨v1, v2, v3, v4, v5, v6, ⟨hnodup', hcyc, hcl1⟩, hd1, hd2, hd3, hd4, hd5, hd6⟩

/-- Every graph containing `R₈` also contains `S`. -/
theorem containsS_of_containsR8 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : ContainsR8 G) : ContainsS G := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9,
    ⟨hnodup, _, hcl1, hcl2⟩, hd3, hd4, _, hd5, hd6⟩ := h
  have hnodup' : [v3, v4, v5, v6, v7, v8].Nodup :=
    hnodup.sublist (by simp)
  have h34 : G.IsClique {v6, v3, v4} :=
    hcl1.subset (fun x hx ↦ by rcases hx with rfl | rfl | rfl <;> simp)
  have h35 : G.IsClique {v6, v3, v5} :=
    hcl1.subset (fun x hx ↦ by rcases hx with rfl | rfl | rfl <;> simp)
  have h78 : G.IsClique {v6, v7, v8} :=
    hcl2.subset (fun x hx ↦ by rcases hx with rfl | rfl | rfl <;> simp)
  exact ⟨v3, v4, v5, v6, v7, v8, ⟨hnodup', h34, h35, h78⟩, hd3, hd4, hd5, hd6⟩

/-- Every graph containing `R₉` also contains `S`. -/
theorem containsS_of_containsR9 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : ContainsR9 G) : ContainsS G := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9,
    ⟨hnodup, _, hcl1, hcl2⟩, hd3, hd4, hd5, hd6, _⟩ := h
  have hnodup' : [v3, v4, v5, v6, v7, v8].Nodup :=
    hnodup.sublist (by simp)
  have h34 : G.IsClique {v6, v3, v4} :=
    hcl1.subset (fun x hx ↦ by rcases hx with rfl | rfl | rfl <;> simp)
  have h35 : G.IsClique {v6, v3, v5} :=
    hcl1.subset (fun x hx ↦ by rcases hx with rfl | rfl | rfl <;> simp)
  have h78 : G.IsClique {v6, v7, v8} :=
    hcl2.subset (fun x hx ↦ by rcases hx with rfl | rfl | rfl <;> simp)
  exact ⟨v3, v4, v5, v6, v7, v8, ⟨hnodup', h34, h35, h78⟩, hd3, hd4, hd5, hd6⟩

private lemma nodup_sub7 {V : Type*} {v1 v2 v3 v4 v5 v6 v7 v8 v9 : V}
    (hnodup : [v1, v2, v3, v4, v5, v6, v7, v8, v9].Nodup) :
    [v1, v2, v3, v4, v6, v7, v8].Nodup :=
  hnodup.sublist (by simp)

private lemma nodup_v7834162 {V : Type*} {v1 v2 v3 v4 v5 v6 v7 v8 v9 : V}
    (hnodup : [v1, v2, v3, v4, v5, v6, v7, v8, v9].Nodup) :
    [v7, v8, v3, v4, v1, v6, v2].Nodup := by
  have h7 := nodup_sub7 hnodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h7
  rcases h7 with ⟨⟨h12, h13, h14, h16, h17, h18⟩, ⟨h23, h24, h26, h27, h28⟩,
    ⟨h34, h36, h37, h38⟩, ⟨h46, h47, h48⟩, ⟨h67, h68⟩, h78, _⟩
  simp [h78, Ne.symm h37, Ne.symm h47, Ne.symm h17, Ne.symm h67, Ne.symm h27,
    Ne.symm h38, Ne.symm h48, Ne.symm h18, Ne.symm h68, Ne.symm h28,
    h34, Ne.symm h13, h36, Ne.symm h23, Ne.symm h14, h46, Ne.symm h24, h16, h12, Ne.symm h26]

private lemma nodup_v1234768 {V : Type*} {v1 v2 v3 v4 v5 v6 v7 v8 v9 : V}
    (hnodup : [v1, v2, v3, v4, v5, v6, v7, v8, v9].Nodup) :
    [v1, v2, v3, v4, v7, v6, v8].Nodup :=
  (nodup_sub7 hnodup).perm (List.Perm.cons v1 (List.Perm.cons v2
    (List.Perm.cons v3 (List.Perm.cons v4 (List.Perm.swap v7 v6 [v8])))))

private lemma nodup_v3412768 {V : Type*} {v1 v2 v3 v4 v5 v6 v7 v8 v9 : V}
    (hnodup : [v1, v2, v3, v4, v5, v6, v7, v8, v9].Nodup) :
    [v3, v4, v1, v2, v7, v6, v8].Nodup := by
  have h7 := nodup_sub7 hnodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h7
  rcases h7 with ⟨⟨h12, h13, h14, h16, h17, h18⟩, ⟨h23, h24, h26, h27, h28⟩,
    ⟨h34, h36, h37, h38⟩, ⟨h46, h47, h48⟩, ⟨h67, h68⟩, h78, _⟩
  simp [h34, Ne.symm h13, Ne.symm h23, h37, h36, h38, Ne.symm h14, Ne.symm h24, h47, h46, h48,
    h12, h17, h16, h18, h27, h26, h28, Ne.symm h67, h78, h68]

private lemma cyc34_of_isRConfig {V : Type*} {G : SimpleGraph V}
    {v1 v2 v3 v4 v5 v6 v7 v8 v9 : V}
    (hnodup : [v1, v2, v3, v4, v5, v6, v7, v8, v9].Nodup)
    (hcl1 : G.IsClique {v6, v3, v4, v5}) :
    OnInducedOddCycle G v3 v6 v4 := by
  have h7 := nodup_sub7 hnodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h7
  rcases h7 with ⟨_, _, ⟨h34, h36, _⟩, ⟨h46, _⟩, _⟩
  exact onInducedOddCycle_of_triangle
    (hcl1 (by simp) (by simp) h36)
    (hcl1 (by simp) (by simp) (Ne.symm h46))
    (hcl1 (by simp) (by simp) h34)

private lemma cyc78_of_isRConfig {V : Type*} {G : SimpleGraph V}
    {v1 v2 v3 v4 v5 v6 v7 v8 v9 : V}
    (hnodup : [v1, v2, v3, v4, v5, v6, v7, v8, v9].Nodup)
    (hcl2 : G.IsClique {v6, v7, v8, v9}) :
    OnInducedOddCycle G v7 v6 v8 := by
  have h7 := nodup_sub7 hnodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h7
  rcases h7 with ⟨_, _, _, _, ⟨h67, h68⟩, h78, _⟩
  exact onInducedOddCycle_of_triangle
    (hcl2 (by simp) (by simp) (Ne.symm h67))
    (hcl2 (by simp) (by simp) h68)
    (hcl2 (by simp) (by simp) h78)

/-- Every graph containing `R₄` also contains `S` under the induced-odd-cycle reading
(`ContainsSOdd`). -/
theorem containsSOdd_of_containsR4 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : ContainsR4 G) : ContainsSOdd G := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9,
    ⟨hnodup, hcyc, hcl1, hcl2⟩, hd3, hd4, _, hd1, hd6⟩ := h
  exact ⟨v7, v8, v3, v4, v1, v6, v2,
    ⟨nodup_v7834162 hnodup, cyc78_of_isRConfig hnodup hcl2,
      cyc34_of_isRConfig hnodup hcl1, hcyc⟩,
    hd3, hd4, hd1, hd6⟩

/-- Every graph containing `R₅` also contains `S` under the induced-odd-cycle reading
(`ContainsSOdd`). -/
theorem containsSOdd_of_containsR5 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : ContainsR5 G) : ContainsSOdd G := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9,
    ⟨hnodup, hcyc, hcl1, hcl2⟩, hd3, hd4, _, hd6, hd7⟩ := h
  exact ⟨v1, v2, v3, v4, v7, v6, v8,
    ⟨nodup_v1234768 hnodup, hcyc, cyc34_of_isRConfig hnodup hcl1,
      cyc78_of_isRConfig hnodup hcl2⟩,
    hd3, hd4, hd7, hd6⟩

/-- Every graph containing `R₇` also contains `S` under the induced-odd-cycle reading
(`ContainsSOdd`). -/
theorem containsSOdd_of_containsR7 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : ContainsR7 G) : ContainsSOdd G := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9,
    ⟨hnodup, hcyc, hcl1, hcl2⟩, hd1, hd2, hd6, hd7⟩ := h
  exact ⟨v3, v4, v1, v2, v7, v6, v8,
    ⟨nodup_v3412768 hnodup, cyc34_of_isRConfig hnodup hcl1, hcyc,
      cyc78_of_isRConfig hnodup hcl2⟩,
    hd1, hd2, hd7, hd6⟩

/-- Every graph containing `R₈` also contains `S` under the induced-odd-cycle reading
(`ContainsSOdd`). -/
theorem containsSOdd_of_containsR8 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : ContainsR8 G) : ContainsSOdd G := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9,
    ⟨hnodup, hcyc, hcl1, hcl2⟩, hd3, hd4, hd1, _, hd6⟩ := h
  exact ⟨v7, v8, v3, v4, v1, v6, v2,
    ⟨nodup_v7834162 hnodup, cyc78_of_isRConfig hnodup hcl2,
      cyc34_of_isRConfig hnodup hcl1, hcyc⟩,
    hd3, hd4, hd1, hd6⟩

/-- Every graph containing `R₉` also contains `S` under the induced-odd-cycle reading
(`ContainsSOdd`). -/
theorem containsSOdd_of_containsR9 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : ContainsR9 G) : ContainsSOdd G := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9,
    ⟨hnodup, hcyc, hcl1, hcl2⟩, hd3, hd4, _, hd6, hd7⟩ := h
  exact ⟨v1, v2, v3, v4, v7, v6, v8,
    ⟨nodup_v1234768 hnodup, hcyc, cyc34_of_isRConfig hnodup hcl1,
      cyc78_of_isRConfig hnodup hcl2⟩,
    hd3, hd4, hd7, hd6⟩

end Implications

/-! ### 5. Finite Witnesses Showing `R₄`, `R₅`, `R₇` Do Not Imply `S` -/

section Counterexamples

private def adjBool57 (i j : Fin 18) : Bool :=
  let a := min i.val j.val
  let b := max i.val j.val
  (a == 0 && (b == 5 || b == 10 || (11 ≤ b && b ≤ 17))) ||
  (a == 1 && (b == 5 || b == 9 || (11 ≤ b && b ≤ 17))) ||
  (2 ≤ a && a ≤ 4 && (b == 5 || (a < b && b ≤ 4) || (11 ≤ b && b ≤ 16))) ||
  (a == 5 && (6 ≤ b && b ≤ 8)) ||
  (a == 6 && ((7 ≤ b && b ≤ 8) || (11 ≤ b && b ≤ 15))) ||
  (a == 7 && b == 8) ||
  (a == 9 && b == 10)

private def adjBool4 (i j : Fin 18) : Bool :=
  let a := min i.val j.val
  let b := max i.val j.val
  (a == 0 && (b == 5 || b == 10 || (11 ≤ b && b ≤ 16))) ||
  (a == 1 && (b == 5 || b == 9 || (11 ≤ b && b ≤ 17))) ||
  (2 ≤ a && a ≤ 4 && (b == 5 || (a < b && b ≤ 4) || (11 ≤ b && b ≤ 16))) ||
  (a == 5 && (6 ≤ b && b ≤ 8)) ||
  (a == 6 && (7 ≤ b && b ≤ 8)) ||
  (a == 7 && b == 8) ||
  (a == 9 && b == 10)

private def addK9Bool (adj18 : Fin 18 → Fin 18 → Bool) (i j : Fin 27) : Bool :=
  if hi : i.val < 18 then
    if hj : j.val < 18 then adj18 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else false
  else
    if _hj : j.val < 18 then false else i != j

private lemma addK9Bool_symm {adj18 : Fin 18 → Fin 18 → Bool}
    (hsymm : ∀ a b : Fin 18, adj18 a b = adj18 b a) (i j : Fin 27) :
    addK9Bool adj18 i j = addK9Bool adj18 j i := by
  dsimp only [addK9Bool]
  split_ifs with hi hj hj'
  · exact hsymm ⟨i.val, hi⟩ ⟨j.val, hj⟩
  · rfl
  · rfl
  · rw [bne_comm]

private def nbr18List57 (i : Fin 18) : List ℕ :=
  match i.val with
  | 0 => [5, 10, 11, 12, 13, 14, 15, 16, 17]
  | 1 => [5, 9, 11, 12, 13, 14, 15, 16, 17]
  | 2 => [3, 4, 5, 11, 12, 13, 14, 15, 16]
  | 3 => [2, 4, 5, 11, 12, 13, 14, 15, 16]
  | 4 => [2, 3, 5, 11, 12, 13, 14, 15, 16]
  | 5 => [0, 1, 2, 3, 4, 6, 7, 8]
  | 6 => [5, 7, 8, 11, 12, 13, 14, 15]
  | 7 => [5, 6, 8]
  | 8 => [5, 6, 7]
  | 9 => [1, 10]
  | 10 => [0, 9]
  | 11 => [0, 1, 2, 3, 4, 6]
  | 12 => [0, 1, 2, 3, 4, 6]
  | 13 => [0, 1, 2, 3, 4, 6]
  | 14 => [0, 1, 2, 3, 4, 6]
  | 15 => [0, 1, 2, 3, 4, 6]
  | 16 => [0, 1, 2, 3, 4]
  | _ => [0, 1]

private def nbr18List4 (i : Fin 18) : List ℕ :=
  match i.val with
  | 0 => [5, 10, 11, 12, 13, 14, 15, 16]
  | 1 => [5, 9, 11, 12, 13, 14, 15, 16, 17]
  | 2 => [3, 4, 5, 11, 12, 13, 14, 15, 16]
  | 3 => [2, 4, 5, 11, 12, 13, 14, 15, 16]
  | 4 => [2, 3, 5, 11, 12, 13, 14, 15, 16]
  | 5 => [0, 1, 2, 3, 4, 6, 7, 8]
  | 6 => [5, 7, 8]
  | 7 => [5, 6, 8]
  | 8 => [5, 6, 7]
  | 9 => [1, 10]
  | 10 => [0, 9]
  | 11 => [0, 1, 2, 3, 4]
  | 12 => [0, 1, 2, 3, 4]
  | 13 => [0, 1, 2, 3, 4]
  | 14 => [0, 1, 2, 3, 4]
  | 15 => [0, 1, 2, 3, 4]
  | 16 => [0, 1, 2, 3, 4]
  | _ => [1]

private lemma adjBool57_eq_mem (i j : Fin 18) :
    adjBool57 i j = true ↔ j.val ∈ nbr18List57 i := by
  fin_cases i <;>
    · simp only [adjBool57, nbr18List57, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
      omega

private lemma adjBool4_eq_mem (i j : Fin 18) :
    adjBool4 i j = true ↔ j.val ∈ nbr18List4 i := by
  fin_cases i <;>
    · simp only [adjBool4, nbr18List4, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
      omega

private lemma nbr18List57_nodup_lt (i : Fin 18) :
    (nbr18List57 i).Nodup ∧ ∀ k ∈ nbr18List57 i, k < 18 := by
  fin_cases i <;> decide

private lemma nbr18List4_nodup_lt (i : Fin 18) :
    (nbr18List4 i).Nodup ∧ ∀ k ∈ nbr18List4 i, k < 18 := by
  fin_cases i <;> decide

private lemma nbr18List57_length_le (i : Fin 18) : (nbr18List57 i).length ≤ 9 := by
  fin_cases i <;> decide

private lemma nbr18List4_length_le (i : Fin 18) : (nbr18List4 i).length ≤ 9 := by
  fin_cases i <;> decide

private lemma nbr18List57_length_eq_eight (i : Fin 18) :
    (nbr18List57 i).length = 8 → i.val = 5 ∨ i.val = 6 := by
  fin_cases i <;> decide

private lemma nbr18List4_length_eq_eight (i : Fin 18) :
    (nbr18List4 i).length = 8 → i.val = 0 ∨ i.val = 5 := by
  fin_cases i <;> decide

private lemma nbr18List57_length_ne_nine (i : Fin 18) :
    (nbr18List57 i).length = 9 → i.val ≠ 7 ∧ i.val ≠ 8 := by
  fin_cases i <;> decide

private def addK9Graph (adj18 : Fin 18 → Fin 18 → Bool)
    (hsymm : ∀ a b : Fin 18, adj18 a b = adj18 b a)
    (hloopless : ∀ a : Fin 18, adj18 a a ≠ true) : SimpleGraph (Fin 27) where
  Adj i j := addK9Bool adj18 i j = true
  symm := ⟨fun i j h ↦ by rw [addK9Bool_symm hsymm]; exact h⟩
  loopless := ⟨fun i h ↦ by
    dsimp only [addK9Bool] at h
    split_ifs at h with hi
    · exact hloopless ⟨i.val, hi⟩ h
    · simp at h⟩

private instance instDecidableAddK9Graph {adj18 : Fin 18 → Fin 18 → Bool}
    {hsymm : ∀ a b : Fin 18, adj18 a b = adj18 b a}
    {hloopless : ∀ a : Fin 18, adj18 a a ≠ true} :
    DecidableRel (addK9Graph adj18 hsymm hloopless).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (addK9Bool adj18 i j = true))

private def graph57Full : SimpleGraph (Fin 27) :=
  addK9Graph adjBool57 (fun a b ↦ by simp [adjBool57, min_comm, max_comm])
    (fun a h ↦ by rw [adjBool57_eq_mem] at h; fin_cases a <;> simp [nbr18List57] at h)

private instance instDecidableGraph57Full : DecidableRel graph57Full.Adj :=
  inferInstanceAs (DecidableRel (addK9Graph adjBool57 _ _).Adj)

private def graph4Full : SimpleGraph (Fin 27) :=
  addK9Graph adjBool4 (fun a b ↦ by simp [adjBool4, min_comm, max_comm])
    (fun a h ↦ by rw [adjBool4_eq_mem] at h; fin_cases a <;> simp [nbr18List4] at h)

private instance instDecidableGraph4Full : DecidableRel graph4Full.Adj :=
  inferInstanceAs (DecidableRel (addK9Graph adjBool4 _ _).Adj)

private def color27 (i : Fin 27) : Fin 9 :=
  if h9 : i.val < 9 then ⟨i.val, h9⟩
  else if i.val == 9 then 0
  else if i.val == 10 then 1
  else if i.val < 18 then 5
  else ⟨i.val - 18, by omega⟩

private lemma addK9_adj_lt18 {adj18 : Fin 18 → Fin 18 → Bool}
    {hsymm : ∀ a b : Fin 18, adj18 a b = adj18 b a}
    {hloopless : ∀ a : Fin 18, adj18 a a ≠ true}
    (nbr18 : Fin 18 → List ℕ)
    (heq : ∀ a b : Fin 18, adj18 a b = true ↔ b.val ∈ nbr18 a)
    {u v : Fin 27} (hu : u.val < 18) (hv : v.val < 18) :
    (addK9Graph adj18 hsymm hloopless).Adj u v ↔ v.val ∈ nbr18 ⟨u.val, hu⟩ := by
  change addK9Bool adj18 u v = true ↔ _
  dsimp only [addK9Bool]
  split_ifs
  exact heq ⟨u.val, hu⟩ ⟨v.val, hv⟩

private lemma addK9_lt18_of_adj {adj18 : Fin 18 → Fin 18 → Bool}
    {hsymm : ∀ a b : Fin 18, adj18 a b = adj18 b a}
    {hloopless : ∀ a : Fin 18, adj18 a a ≠ true}
    {u v : Fin 27} (huv : (addK9Graph adj18 hsymm hloopless).Adj u v) (hu : u.val < 18) :
    v.val < 18 := by
  by_contra hv
  change addK9Bool adj18 u v = true at huv
  simp [addK9Bool, hu, hv] at huv

private lemma addK9_ge18_adj_iff {adj18 : Fin 18 → Fin 18 → Bool}
    {hsymm : ∀ a b : Fin 18, adj18 a b = adj18 b a}
    {hloopless : ∀ a : Fin 18, adj18 a a ≠ true}
    {u v : Fin 27} (hu : ¬ u.val < 18) :
    (addK9Graph adj18 hsymm hloopless).Adj u v ↔ ¬ v.val < 18 ∧ u ≠ v := by
  change addK9Bool adj18 u v = true ↔ _
  by_cases hv : v.val < 18 <;> simp [addK9Bool, hu, hv, bne_iff_ne]

private lemma addK9_degree_eq {adj18 : Fin 18 → Fin 18 → Bool}
    {hsymm : ∀ a b : Fin 18, adj18 a b = adj18 b a}
    {hloopless : ∀ a : Fin 18, adj18 a a ≠ true}
    (nbr18 : Fin 18 → List ℕ)
    (hnodup : ∀ i : Fin 18, (nbr18 i).Nodup ∧ ∀ k ∈ nbr18 i, k < 18)
    (heq : ∀ a b : Fin 18, adj18 a b = true ↔ b.val ∈ nbr18 a) (u : Fin 27) :
    (addK9Graph adj18 hsymm hloopless).degree u =
      if hu : u.val < 18 then (nbr18 ⟨u.val, hu⟩).length else 8 := by
  let G := addK9Graph adj18 hsymm hloopless
  change #(G.neighborFinset u) = _
  split_ifs with hu
  · rw [← List.toFinset_card_of_nodup (hnodup ⟨u.val, hu⟩).1]
    refine Finset.card_bij (fun v _ ↦ v.val) (fun v hv ↦ ?_)
      (fun v₁ _ v₂ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
    · rw [SimpleGraph.mem_neighborFinset] at hv
      have hv18 := addK9_lt18_of_adj hv hu
      exact List.mem_toFinset.mpr ((addK9_adj_lt18 nbr18 heq hu hv18).mp hv)
    · rw [List.mem_toFinset] at hk
      have hk18 : k < 18 := (hnodup ⟨u.val, hu⟩).2 k hk
      refine ⟨⟨k, by omega⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact (addK9_adj_lt18 nbr18 heq hu hk18).mpr hk
  · have htop_card : #((Finset.univ : Finset (Fin 8))) = 8 := by simp
    rw [← htop_card]
    refine Finset.card_bij (fun v _ ↦
        if hlt : v.val < u.val then ⟨v.val - 18, by have := u.isLt; omega⟩
        else ⟨v.val - 19, by have := v.isLt; omega⟩)
      (fun v _ ↦ Finset.mem_univ _) (fun v₁ hv₁ v₂ hv₂ h ↦ ?_) (fun k _ ↦ ?_)
    · rw [SimpleGraph.mem_neighborFinset, addK9_ge18_adj_iff hu] at hv₁ hv₂
      have h1lt := v₁.isLt
      have h2lt := v₂.isLt
      have hult := u.isLt
      have h1ge : 18 ≤ v₁.val := by omega
      have h2ge : 18 ≤ v₂.val := by omega
      have huge : 18 ≤ u.val := by omega
      have hne1 : v₁.val ≠ u.val := fun h' ↦ hv₁.2 (Fin.ext h'.symm)
      have hne2 : v₂.val ≠ u.val := fun h' ↦ hv₂.2 (Fin.ext h'.symm)
      split_ifs at h with c1 c2
      · exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
      · exact False.elim (by have := congrArg Fin.val h; simp at this; omega)
      · exact False.elim (by have := congrArg Fin.val h; simp at this; omega)
      · exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
    · have hk8 : k.val < 8 := k.isLt
      have hult := u.isLt
      have huge : 18 ≤ u.val := by omega
      let val := if k.val + 18 < u.val then k.val + 18 else k.val + 19
      have hval27 : val < 27 := by dsimp [val]; split_ifs <;> omega
      have hval18 : ¬ val < 18 := by dsimp [val]; split_ifs <;> omega
      refine ⟨⟨val, hval27⟩, ?_, ?_⟩
      · rw [SimpleGraph.mem_neighborFinset, addK9_ge18_adj_iff hu]
        refine ⟨hval18, fun heq ↦ ?_⟩
        have hveq := congrArg Fin.val heq
        dsimp [val] at hveq; split_ifs at hveq <;> omega
      · ext; dsimp only [val]; split_ifs <;> (dsimp only; omega)

private lemma addK9_chromaticNumber {adj18 : Fin 18 → Fin 18 → Bool}
    {hsymm : ∀ a b : Fin 18, adj18 a b = adj18 b a}
    {hloopless : ∀ a : Fin 18, adj18 a a ≠ true}
    (nbr18 : Fin 18 → List ℕ)
    (heq : ∀ a b : Fin 18, adj18 a b = true ↔ b.val ∈ nbr18 a)
    (hcol18 : ∀ a : Fin 18, ∀ k ∈ nbr18 a,
      color27 ⟨a.val, by omega⟩ ≠ color27 (Fin.ofNat 27 k)) :
    (addK9Graph adj18 hsymm hloopless).chromaticNumber = 9 := by
  let G := addK9Graph adj18 hsymm hloopless
  refine le_antisymm ?_ ?_
  · refine SimpleGraph.Colorable.chromaticNumber_le ⟨SimpleGraph.Coloring.mk color27 ?_⟩
    intro u v hadj
    by_cases hu : u.val < 18
    · have hv := addK9_lt18_of_adj hadj hu
      have hv_eq : v = Fin.ofNat 27 v.val := Fin.ext (by simp)
      rw [hv_eq]
      exact hcol18 ⟨u.val, hu⟩ v.val ((addK9_adj_lt18 nbr18 heq hu hv).mp hadj)
    · rw [addK9_ge18_adj_iff hu] at hadj
      obtain ⟨hv, hne⟩ := hadj
      have hult := u.isLt
      have hvlt := v.isLt
      simp only [color27, beq_iff_eq]
      split_ifs <;> try omega
      intro h
      have hval := congrArg Fin.val h
      simp only at hval
      exact hne (Fin.ext (by omega))
  · let emb : (⊤ : SimpleGraph (Fin 9)) ↪g G :=
      { toFun := fun i ↦ ⟨i.val + 18, by omega⟩
        inj' := fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
        map_rel_iff' := fun {i j} ↦ by
          change G.Adj ⟨i.val + 18, by omega⟩ ⟨j.val + 18, by omega⟩ ↔
            (⊤ : SimpleGraph (Fin 9)).Adj i j
          have hi : ¬ (⟨i.val + 18, by omega⟩ : Fin 27).val < 18 := by simp
          have hj : ¬ (⟨j.val + 18, by omega⟩ : Fin 27).val < 18 := by simp
          rw [addK9_ge18_adj_iff hi]
          simp [hj, Fin.ext_iff] }
    have hle := SimpleGraph.chromaticNumber_mono_of_hom emb.toHom
    rwa [SimpleGraph.chromaticNumber_top] at hle

private lemma graph57Full_adj_lt18 {u v : Fin 27} (hu : u.val < 18) (hv : v.val < 18) :
    graph57Full.Adj u v ↔ v.val ∈ nbr18List57 ⟨u.val, hu⟩ :=
  addK9_adj_lt18 nbr18List57 adjBool57_eq_mem hu hv

private lemma graph4Full_adj_lt18 {u v : Fin 27} (hu : u.val < 18) (hv : v.val < 18) :
    graph4Full.Adj u v ↔ v.val ∈ nbr18List4 ⟨u.val, hu⟩ :=
  addK9_adj_lt18 nbr18List4 adjBool4_eq_mem hu hv

private lemma graph57Full_degree_eq (v : Fin 27) :
    graph57Full.degree v =
      if hv : v.val < 18 then (nbr18List57 ⟨v.val, hv⟩).length else 8 :=
  addK9_degree_eq nbr18List57 nbr18List57_nodup_lt adjBool57_eq_mem v

private lemma graph4Full_degree_eq (v : Fin 27) :
    graph4Full.degree v =
      if hv : v.val < 18 then (nbr18List4 ⟨v.val, hv⟩).length else 8 :=
  addK9_degree_eq nbr18List4 nbr18List4_nodup_lt adjBool4_eq_mem v

private lemma graph57Full_chromaticNumber : graph57Full.chromaticNumber = 9 := by
  refine addK9_chromaticNumber nbr18List57 adjBool57_eq_mem (fun a k hk ↦ ?_)
  fin_cases a <;>
    · simp only [nbr18List57, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma graph4Full_chromaticNumber : graph4Full.chromaticNumber = 9 := by
  refine addK9_chromaticNumber nbr18List4 adjBool4_eq_mem (fun a k hk ↦ ?_)
  fin_cases a <;>
    · simp only [nbr18List4, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma graph57Full_maxDegree : graph57Full.maxDegree = 9 := by
  apply le_antisymm
  · refine graph57Full.maxDegree_le_of_forall_degree_le 9 fun v ↦ ?_
    rw [graph57Full_degree_eq]
    split_ifs with hv
    · exact nbr18List57_length_le ⟨v.val, hv⟩
    · omega
  · have hd0 : graph57Full.degree 0 = 9 := by rw [graph57Full_degree_eq]; simp [nbr18List57]
    exact hd0 ▸ graph57Full.degree_le_maxDegree 0

private lemma graph4Full_maxDegree : graph4Full.maxDegree = 9 := by
  apply le_antisymm
  · refine graph4Full.maxDegree_le_of_forall_degree_le 9 fun v ↦ ?_
    rw [graph4Full_degree_eq]
    split_ifs with hv
    · exact nbr18List4_length_le ⟨v.val, hv⟩
    · omega
  · have hd1 : graph4Full.degree 1 = 9 := by rw [graph4Full_degree_eq]; simp [nbr18List4]
    exact hd1 ▸ graph4Full.degree_le_maxDegree 1

private lemma isClique_four {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d) :
    G.IsClique {a, b, c, d} := by
  intro x hx y hy hxy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hxy
    | exact hab | exact hab.symm
    | exact hac | exact hac.symm
    | exact had | exact had.symm
    | exact hbc | exact hbc.symm
    | exact hbd | exact hbd.symm
    | exact hcd | exact hcd.symm

private lemma graph57Full_isRConfig :
    IsRConfig graph57Full 0 1 2 3 4 5 6 7 8 := by
  refine ⟨by decide, ⟨1, ⟨⟨![0, 5, 1, 9, 10], by decide⟩, by decide⟩, rfl, rfl, rfl⟩,
    ?_, ?_⟩
  · exact isClique_four (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact isClique_four (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma graph4Full_isRConfig :
    IsRConfig graph4Full 0 1 2 3 4 5 6 7 8 := by
  refine ⟨by decide, ⟨1, ⟨⟨![0, 5, 1, 9, 10], by decide⟩, by decide⟩, rfl, rfl, rfl⟩,
    ?_, ?_⟩
  · exact isClique_four (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact isClique_four (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma not_containsS_graph57Full : ¬ ContainsS graph57Full := by
  rintro ⟨u3, u4, u5, u6, u7, u8, ⟨hnodup, _, hcl, _⟩, hd3, _, hd5, hd6⟩
  rw [graph57Full_maxDegree] at hd3 hd5 hd6
  have hdeg8 : ∀ u : Fin 27, graph57Full.degree u = 8 → u = 5 ∨ u = 6 ∨ 18 ≤ u.val := by
    intro u hdu
    rw [graph57Full_degree_eq] at hdu
    split_ifs at hdu with hu
    · rcases nbr18List57_length_eq_eight ⟨u.val, hu⟩ hdu with h5 | h6
      · left; exact Fin.ext h5
      · right; left; exact Fin.ext h6
    · right; right; omega
  have hdeg9 : ∀ u : Fin 27, graph57Full.degree u = 9 → u ≠ 7 ∧ u ≠ 8 ∧ u.val < 18 := by
    intro u hdu
    rw [graph57Full_degree_eq] at hdu
    split_ifs at hdu with hu
    · obtain ⟨h7, h8⟩ := nbr18List57_length_ne_nine ⟨u.val, hu⟩ hdu
      exact ⟨fun h ↦ h7 (congrArg Fin.val h), fun h ↦ h8 (congrArg Fin.val h), hu⟩
    · omega
  have hadj18 : ∀ u v : Fin 27, graph57Full.Adj u v → u.val < 18 → v.val < 18 :=
    fun u v huv hu ↦ addK9_lt18_of_adj huv hu
  have hcomm : ∀ u : Fin 27, graph57Full.Adj 5 u → graph57Full.Adj 6 u → u = 7 ∨ u = 8 := by
    intro u h5u h6u
    have h5lt : (5 : Fin 27).val < 18 := by decide
    have h6lt : (6 : Fin 27).val < 18 := by decide
    have hu18 : u.val < 18 := hadj18 5 u h5u h5lt
    rw [graph57Full_adj_lt18 h5lt hu18] at h5u
    rw [graph57Full_adj_lt18 h6lt hu18] at h6u
    have h5eq : nbr18List57 ⟨(5 : Fin 27).val, h5lt⟩ = [0, 1, 2, 3, 4, 6, 7, 8] := rfl
    have h6eq : nbr18List57 ⟨(6 : Fin 27).val, h6lt⟩ = [5, 7, 8, 11, 12, 13, 14, 15] := rfl
    rw [h5eq] at h5u
    rw [h6eq] at h6u
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h5u h6u
    rcases h6u with h | h | h | h | h | h | h | h
    · simp [h] at h5u
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
    all_goals simp [h] at h5u
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  have hne35 : u3 ≠ u5 := hnodup.1.2.1
  have hne36 : u3 ≠ u6 := hnodup.1.2.2.1
  have hne56 : u5 ≠ u6 := hnodup.2.2.1.1
  have h63 : graph57Full.Adj u6 u3 := hcl (by simp) (by simp) hne36.symm
  have h53 : graph57Full.Adj u5 u3 := hcl (by simp) (by simp) hne35.symm
  obtain ⟨hne7, hne8, hu3lt⟩ := hdeg9 u3 hd3
  have hu5lt : u5.val < 18 := hadj18 u3 u5 h53.symm hu3lt
  have hu6lt : u6.val < 18 := hadj18 u3 u6 h63.symm hu3lt
  have hu5 : u5 = 5 ∨ u5 = 6 := by
    rcases hdeg8 u5 hd5 with h | h | h <;> [exact Or.inl h; exact Or.inr h; omega]
  have hu6 : u6 = 5 ∨ u6 = 6 := by
    rcases hdeg8 u6 hd6 with h | h | h <;> [exact Or.inl h; exact Or.inr h; omega]
  have hu3 : u3 = 7 ∨ u3 = 8 := by
    rcases hu5 with rfl | rfl <;> rcases hu6 with rfl | rfl
    · exact absurd rfl hne56
    · exact hcomm u3 h53 h63
    · exact hcomm u3 h63 h53
    · exact absurd rfl hne56
  rcases hu3 with rfl | rfl <;> [exact hne7 rfl; exact hne8 rfl]

private lemma not_containsS_graph4Full : ¬ ContainsS graph4Full := by
  rintro ⟨u3, u4, u5, u6, u7, u8, ⟨hnodup, _, hcl, _⟩, hd3, _, hd5, hd6⟩
  rw [graph4Full_maxDegree] at hd3 hd5 hd6
  have hdeg8 : ∀ u : Fin 27, graph4Full.degree u = 8 → u = 0 ∨ u = 5 ∨ 18 ≤ u.val := by
    intro u hdu
    rw [graph4Full_degree_eq] at hdu
    split_ifs at hdu with hu
    · rcases nbr18List4_length_eq_eight ⟨u.val, hu⟩ hdu with h0 | h5
      · left; exact Fin.ext h0
      · right; left; exact Fin.ext h5
    · right; right; omega
  have hdeg9 : ∀ u : Fin 27, graph4Full.degree u = 9 → u.val < 18 := by
    intro u hdu
    rw [graph4Full_degree_eq] at hdu
    split_ifs at hdu with hu
    · exact hu
    · omega
  have hadj18 : ∀ u v : Fin 27, graph4Full.Adj u v → u.val < 18 → v.val < 18 :=
    fun u v huv hu ↦ addK9_lt18_of_adj huv hu
  have hcomm : ∀ u : Fin 27, ¬ (graph4Full.Adj 0 u ∧ graph4Full.Adj 5 u) := by
    rintro u ⟨h0u, h5u⟩
    have h0lt : (0 : Fin 27).val < 18 := by decide
    have h5lt : (5 : Fin 27).val < 18 := by decide
    have hu18 : u.val < 18 := hadj18 0 u h0u h0lt
    rw [graph4Full_adj_lt18 h0lt hu18] at h0u
    rw [graph4Full_adj_lt18 h5lt hu18] at h5u
    have h0eq : nbr18List4 ⟨(0 : Fin 27).val, h0lt⟩ = [5, 10, 11, 12, 13, 14, 15, 16] := rfl
    have h5eq : nbr18List4 ⟨(5 : Fin 27).val, h5lt⟩ = [0, 1, 2, 3, 4, 6, 7, 8] := rfl
    rw [h0eq] at h0u
    rw [h5eq] at h5u
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h0u h5u
    rcases h0u with h | h | h | h | h | h | h | h <;> simp [h] at h5u
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  have hne35 : u3 ≠ u5 := hnodup.1.2.1
  have hne36 : u3 ≠ u6 := hnodup.1.2.2.1
  have hne56 : u5 ≠ u6 := hnodup.2.2.1.1
  have h63 : graph4Full.Adj u6 u3 := hcl (by simp) (by simp) hne36.symm
  have h53 : graph4Full.Adj u5 u3 := hcl (by simp) (by simp) hne35.symm
  have hu3lt : u3.val < 18 := hdeg9 u3 hd3
  have hu5lt : u5.val < 18 := hadj18 u3 u5 h53.symm hu3lt
  have hu6lt : u6.val < 18 := hadj18 u3 u6 h63.symm hu3lt
  have hu5 : u5 = 0 ∨ u5 = 5 := by
    rcases hdeg8 u5 hd5 with h | h | h <;> [exact Or.inl h; exact Or.inr h; omega]
  have hu6 : u6 = 0 ∨ u6 = 5 := by
    rcases hdeg8 u6 hd6 with h | h | h <;> [exact Or.inl h; exact Or.inr h; omega]
  rcases hu5 with rfl | rfl <;> rcases hu6 with rfl | rfl
  · exact absurd rfl hne56
  · exact hcomm u3 ⟨h53, h63⟩
  · exact hcomm u3 ⟨h63, h53⟩
  · exact absurd rfl hne56

/-- There exists a `27`-vertex graph with `χ(G) = Δ(G) = 9` containing `R₄` that does not
contain `S`. -/
theorem not_forall_containsS_of_containsR4 :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.chromaticNumber = 9 ∧ G.maxDegree = 9 ∧ ContainsR4 G ∧ ¬ ContainsS G := by
  refine ⟨27, graph4Full, instDecidableGraph4Full,
    graph4Full_chromaticNumber, graph4Full_maxDegree, ?_, not_containsS_graph4Full⟩
  refine ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, graph4Full_isRConfig, ?_⟩
  simp only [graph4Full_maxDegree, graph4Full_degree_eq]
  simp [nbr18List4]

/-- There exists a `27`-vertex graph with `χ(G) = Δ(G) = 9` containing `R₅` that does not
contain `S`. -/
theorem not_forall_containsS_of_containsR5 :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.chromaticNumber = 9 ∧ G.maxDegree = 9 ∧ ContainsR5 G ∧ ¬ ContainsS G := by
  refine ⟨27, graph57Full, instDecidableGraph57Full,
    graph57Full_chromaticNumber, graph57Full_maxDegree, ?_, not_containsS_graph57Full⟩
  refine ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, graph57Full_isRConfig, ?_⟩
  simp only [graph57Full_maxDegree, graph57Full_degree_eq]
  simp [nbr18List57]

/-- There exists a `27`-vertex graph with `χ(G) = Δ(G) = 9` containing `R₇` that does not
contain `S`. -/
theorem not_forall_containsS_of_containsR7 :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.chromaticNumber = 9 ∧ G.maxDegree = 9 ∧ ContainsR7 G ∧ ¬ ContainsS G := by
  refine ⟨27, graph57Full, instDecidableGraph57Full,
    graph57Full_chromaticNumber, graph57Full_maxDegree, ?_, not_containsS_graph57Full⟩
  refine ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, graph57Full_isRConfig, ?_⟩
  simp only [graph57Full_maxDegree, graph57Full_degree_eq]
  simp [nbr18List57]

end Counterexamples

end Papers.arxiv_2408_12693
