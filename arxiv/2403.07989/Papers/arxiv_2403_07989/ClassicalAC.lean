module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adenbaum, Jennifer Elder, Pamela E.
   Harris, J. Carlos Martínez Mori, "Boolean intervals in the weak Bruhat order of a finite
   Coxeter group", arXiv:2403.07989, https://arxiv.org/abs/2403.07989. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedPermutation.Coxeter
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2403_07989.GraphIndepCount
public import Papers.arxiv_2403_07989.WeakBooleanInterval
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Boolean Intervals in the Weak Order of Classical Coxeter Groups of Types `A_n` and `C_n`

This module formalizes under standard Lean axioms the specializations of the local and global
Boolean interval enumerations to classical Coxeter groups of types `A_n` and `C_n`, together with
the mirrored-permutation realization of type `C_n` inside `Equiv.Perm (Fin (2 * n))` and the
bivariate and univariate exponential generating functions for type `C_n`, from Sections 3.1 and 3.2
of Adenbaum, Elder, Harris, and Martínez Mori (`arXiv:2403.07989v1`).

## Main declarations

* `Papers.arxiv_2403_07989.coxeterGraphA_eq_pathGraph`,
  `Papers.arxiv_2403_07989.coxeterGraphAIsoPathGraph`,
  `Papers.arxiv_2403_07989.coxeterGraphAInduceIsoPathGraphInduce`: identification of the Coxeter
  graph `(CoxeterMatrix.A n).graph` and its induced subgraphs with `SimpleGraph.pathGraph n`.
* `Papers.arxiv_2403_07989.natCard_isBooleanRightWeakInterval_permCoxeterSystem`,
  `Papers.arxiv_2403_07989.natCard_isBooleanRightWeakInterval_permCoxeterSystem_finprod`,
  `Papers.arxiv_2403_07989.natCard_isBooleanRightWeakInterval_permCoxeterSystem_simple`:
  Fibonacci product formula for Boolean intervals above any permutation in type `A_n` and Tenner's
  two-factor specialization at a simple generator.
* `Papers.arxiv_2403_07989.ratCast_natCard_booleanRightWeakIntervalOfRank_permCoxeterSystem`,
  `Papers.arxiv_2403_07989.natCard_booleanRightWeakIntervalOfRank_permCoxeterSystem`: global
  rank-`k` Boolean interval count `(n! / 2 ^ k) * (n - k).choose k` in type `A_{n - 1}`.
* `Papers.arxiv_2403_07989.coxeterGraphB_eq_pathGraph`,
  `Papers.arxiv_2403_07989.coxeterGraphBIsoPathGraph`,
  `Papers.arxiv_2403_07989.coxeterGraphBInduceIsoPathGraphInduce`: identification of the Coxeter
  graph `(CoxeterMatrix.B n).graph` with `SimpleGraph.pathGraph n`.
* `Papers.arxiv_2403_07989.IsMirroredPerm`, `Papers.arxiv_2403_07989.mirroredSubgroup`,
  `Papers.arxiv_2403_07989.signedPermToMirroredMulEquiv`,
  `Papers.arxiv_2403_07989.mirroredTypeCCoxeterSystem`,
  `Papers.arxiv_2403_07989.mem_rightDescentSet_mirroredTypeC_iff`,
  `Papers.arxiv_2403_07989.covBy_mirroredTypeC_iff`: the subgroup of mirrored permutations in
  `Equiv.Perm (Fin (2 * n))`, its explicit isomorphism with `SignedPerm n`, its induced type-`C_n`
  Coxeter system, descent preservation, and right weak cover characterization.
* `Papers.arxiv_2403_07989.natCard_isBooleanRightWeakInterval_mirroredTypeC`,
  `Papers.arxiv_2403_07989.natCard_isBooleanRightWeakInterval_typeCSignedPerm`: local Fibonacci
  product formula for Boolean intervals above an element in type `C_n` on both `mirroredSubgroup n`
  and `SignedPerm n`.
* `Papers.arxiv_2403_07989.typeCRankCount`, `Papers.arxiv_2403_07989.typeCTotalCount`,
  `Papers.arxiv_2403_07989.natCard_booleanRightWeakIntervalOfRank_typeCSignedPerm`,
  `Papers.arxiv_2403_07989.natCard_booleanRightWeakIntervalOfRank_mirroredTypeC`,
  `Papers.arxiv_2403_07989.ratCast_natCard_covBy_typeCSignedPerm`,
  `Papers.arxiv_2403_07989.natCard_covBy_typeCSignedPerm`: global rank-`k` Boolean interval count
  `2 ^ (n - k) * n! * (n + 1 - k).choose k` and weak-order edge count `(n / 2) * 2 ^ n * n!`.
* `Papers.arxiv_2403_07989.typeCRankEGF`, `Papers.arxiv_2403_07989.typeCRankEGF_eq`,
  `Papers.arxiv_2403_07989.typeCTotalEGF`, `Papers.arxiv_2403_07989.typeCTotalEGF_eq`:
  closed-form rational expressions for the bivariate and univariate exponential generating
  functions of Boolean intervals in type `C_n`.

## Source correspondence

`main.tex` (`arXiv:2403.07989v1`, Sections 3.1 and 3.2):

* Section 3.1, Figure 1: `coxeterGraphA_eq_pathGraph`,
  `coxeterGraphAIsoPathGraph`, `coxeterGraphAInduceIsoPathGraphInduce`.
* Section 1 item (1) (`main.tex:137`) and Section 3.1 (`main.tex:349`):
  `rightDescentSet_permCoxeterSystem_simple`,
  `natCard_isBooleanRightWeakInterval_permCoxeterSystem_simple`,
  `natCard_booleanRightWeakAbove_permCoxeterSystem_simple`.
* Section 3.1, Theorem 3.2:
  `natCard_isBooleanRightWeakInterval_permCoxeterSystem`,
  `natCard_isBooleanRightWeakInterval_permCoxeterSystem_finprod`,
  `natCard_booleanRightWeakAbove_permCoxeterSystem`,
  `natCard_booleanRightWeakAbove_permCoxeterSystem_finprod`.
* Section 3.1, Corollary 3.4:
  `ratCast_natCard_booleanRightWeakIntervalOfRank_permCoxeterSystem`,
  `natCard_booleanRightWeakIntervalOfRank_permCoxeterSystem`.
* Section 3.2, Figure 3: `coxeterGraphB_eq_pathGraph`,
  `coxeterGraphBIsoPathGraph`, `coxeterGraphBInduceIsoPathGraphInduce`.
* Section 3.2, Equations (2)–(3) (`\label{eq: C_n conditions}`, `main.tex:437–451`):
  `IsMirroredPerm`, `isMirroredPerm_iff_eq_rev`, `mirroredSubgroup`,
  `signedPermToMirroredMulEquiv`, `mirroredTypeCCoxeterSystem`,
  `mem_rightDescentSet_mirroredTypeC_iff`, `covBy_mirroredTypeC_iff`,
  `not_isMirroredPerm_eqThree_counterexample`.
* Section 3.2, Theorem 3.5:
  `natCard_isBooleanRightWeakInterval_mirroredTypeC`,
  `natCard_isBooleanRightWeakInterval_mirroredTypeC_finprod`,
  `natCard_isBooleanRightWeakInterval_typeCSignedPerm`,
  `natCard_isBooleanRightWeakInterval_typeCSignedPerm_finprod`.
* Section 3.2, Theorem 3.7:
  `typeCRankCount_eq`, `natCard_booleanRightWeakIntervalOfRank_typeCSignedPerm`,
  `natCard_booleanRightWeakIntervalOfRank_mirroredTypeC`.
* Section 3.2, Corollary 3.8 and rank-`2` initial values (`main.tex:545–553`):
  `ratCast_natCard_covBy_typeCSignedPerm`, `natCard_covBy_typeCSignedPerm`,
  `natCard_covBy_typeCSignedPerm_div`, `ratCast_natCard_covBy_mirroredTypeC`,
  `natCard_covBy_mirroredTypeC`, `typeCRankCount_two_benchmarks`.
* Section 3.2, Corollaries 3.9 and 3.10 (`main.tex:558–572`):
  `typeCRankCount_recurrence`, `typeCRankEGF`, `typeCRankEGF_eq`,
  `typeCTotalCount_recurrence`, `typeCTotalEGF`, `typeCTotalEGF_eq`.

## Formalization Notes

* In Section 3.2, Equation (3) (`main.tex:449` of `arXiv:2403.07989v1`), the second case of the
  right weak cover relation on mirrored permutations is printed as
  `σ s_i s_{2n - i + 1} = τ` when `i ∈ Des(τ) ∩ [n - 1]`. Under 1-indexed positions `[2n]`, `s_i`
  transposes `{i, i + 1}`, whose mirror images under `x ↦ 2n - x + 1` are `{2n - i, 2n - i + 1}`,
  transposed by `s_{2n - i}` rather than `s_{2n - i + 1}` (indeed, at `i = 1`, `s_{2n}` is not a
  valid adjacent transposition in `S_{2n}`, and for `1 < i ≤ n - 1`, right-multiplying a mirrored
  permutation by `s_i s_{2n - i + 1}` leaves `mirroredSubgroup n`, as verified on `C_3` at `i = 2`
  by `not_isMirroredPerm_eqThree_counterexample`). Examples 3.2 and 3.6 of the paper (`main.tex:493,
  530`) use the intended product `s_i s_{2n - i}`, which is formalized in `covBy_mirroredTypeC_iff`.
-/

public section

namespace Papers.arxiv_2403_07989

open CoxeterSystem

/-! ### Section 3.1: Type `A_n` Boolean Intervals -/

section TypeA

/-- The Coxeter graph of `CoxeterMatrix.A n` coincides with `SimpleGraph.pathGraph n`. -/
theorem coxeterGraphA_eq_pathGraph (n : ℕ) :
    (CoxeterMatrix.A n).graph = SimpleGraph.pathGraph n := by
  ext i j
  rw [CoxeterMatrix.graph_adj, SimpleGraph.pathGraph_adj, TauCeti.coxeterMatrixA_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    split_ifs with h
    · exact ⟨fun _ ↦ h.symm, fun _ ↦ by decide⟩
    · exact ⟨fun hc ↦ absurd rfl hc, fun hr ↦ absurd hr.symm h⟩

/-- Canonical graph isomorphism between `(CoxeterMatrix.A n).graph` and
`SimpleGraph.pathGraph n`. -/
def coxeterGraphAIsoPathGraph (n : ℕ) :
    (CoxeterMatrix.A n).graph ≃g SimpleGraph.pathGraph n where
  toEquiv := Equiv.refl (Fin n)
  map_rel_iff' := by simp [coxeterGraphA_eq_pathGraph]

@[simp]
theorem coxeterGraphAIsoPathGraph_apply (n : ℕ) (i : Fin n) :
    coxeterGraphAIsoPathGraph n i = i := by rfl

@[simp]
theorem coxeterGraphAIsoPathGraph_symm_apply (n : ℕ) (i : Fin n) :
    (coxeterGraphAIsoPathGraph n).symm i = i := by rfl

/-- Induced-subgraph isomorphism between `(CoxeterMatrix.A n).graph.induce U` and
`(SimpleGraph.pathGraph n).induce U` for any `U : Set (Fin n)`. -/
def coxeterGraphAInduceIsoPathGraphInduce (n : ℕ) (U : Set (Fin n)) :
    (CoxeterMatrix.A n).graph.induce U ≃g (SimpleGraph.pathGraph n).induce U where
  toEquiv := Equiv.refl U
  map_rel_iff' := by
    intro a b
    change (SimpleGraph.pathGraph n).Adj a.1 b.1 ↔ (CoxeterMatrix.A n).graph.Adj a.1 b.1
    rw [coxeterGraphA_eq_pathGraph]

/-- Right descent membership in `TauCeti.permCoxeterSystem m` is reversal of adjacent strands. -/
theorem mem_rightDescentSet_permCoxeterSystem_iff {m : ℕ} (π : Equiv.Perm (Fin m))
    (i : Fin (m - 1)) :
    i ∈ rightDescentSet (TauCeti.permCoxeterSystem m) π ↔
      π (TauCeti.BraidGroup.strandSucc i) < π (TauCeti.BraidGroup.strand i) := by
  rw [mem_rightDescentSet_iff, TauCeti.isRightDescent_permCoxeterSystem_iff]

/-- On `Equiv.Perm (Fin (n + 1))`, `i : Fin n` lies in `rightDescentSet` if and only if
`π i.succ < π i.castSucc`. -/
theorem mem_rightDescentSet_permCoxeterSystem_succ_iff {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (i : Fin n) :
    i ∈ rightDescentSet (TauCeti.permCoxeterSystem (n + 1)) π ↔ π i.succ < π i.castSucc := by
  rw [mem_rightDescentSet_permCoxeterSystem_iff]
  have hs : TauCeti.BraidGroup.strand (n := n + 1) i = i.castSucc := Fin.ext (by simp)
  have hss : TauCeti.BraidGroup.strandSucc (n := n + 1) i = i.succ := Fin.ext (by simp)
  rw [hs, hss]

/-- Local Fibonacci product formula (`finprod` form) for all Boolean intervals above a permutation
`π : Equiv.Perm (Fin (n + 1))` in type `A_n`. -/
theorem natCard_isBooleanRightWeakInterval_permCoxeterSystem_finprod (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) :
    let cs := TauCeti.permCoxeterSystem (n + 1)
    Nat.card {w : Equiv.Perm (Fin (n + 1)) // IsBooleanRightWeakInterval cs π w} =
      ∏ᶠ c : ((CoxeterMatrix.A n).graph.induce
          {s : Fin n | s ∉ rightDescentSet cs π}).ConnectedComponent,
        Nat.fib (Nat.card c + 2) := by
  intro cs; rw [natCard_isBooleanRightWeakInterval_above_eq cs π, ← indepTotalCard_def]
  change indepTotalCard ((CoxeterMatrix.A n).graph.induce {s | s ∉ rightDescentSet cs π}) = _
  rw [coxeterGraphA_eq_pathGraph]
  exact indepTotalCard_induce_pathGraph n {s : Fin n | s ∉ rightDescentSet cs π}

/-- Local Fibonacci product formula (`Finset.prod` form) for all Boolean intervals above a
permutation `π : Equiv.Perm (Fin (n + 1))` in type `A_n`. -/
theorem natCard_isBooleanRightWeakInterval_permCoxeterSystem (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1)))
    [Fintype ((CoxeterMatrix.A n).graph.induce
      {s : Fin n | s ∉ rightDescentSet (TauCeti.permCoxeterSystem (n + 1)) π}).ConnectedComponent] :
    let cs := TauCeti.permCoxeterSystem (n + 1)
    Nat.card {w : Equiv.Perm (Fin (n + 1)) // IsBooleanRightWeakInterval cs π w} =
      ∏ c : ((CoxeterMatrix.A n).graph.induce
          {s : Fin n | s ∉ rightDescentSet cs π}).ConnectedComponent,
        Nat.fib (Nat.card c + 2) := by
  intro cs; rw [natCard_isBooleanRightWeakInterval_permCoxeterSystem_finprod n π,
    finprod_eq_prod_of_fintype]

/-- Order-qualified local Fibonacci product formula (`finprod` form) for Boolean intervals above
`π : Equiv.Perm (Fin (n + 1))` in type `A_n`. -/
theorem natCard_booleanRightWeakAbove_permCoxeterSystem_finprod (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) :
    let cs := TauCeti.permCoxeterSystem (n + 1)
    Nat.card {w : Equiv.Perm (Fin (n + 1)) //
        cs.RightWeakLE π w ∧ IsBooleanRightWeakInterval cs π w} =
      ∏ᶠ c : ((CoxeterMatrix.A n).graph.induce
          {s : Fin n | s ∉ rightDescentSet cs π}).ConnectedComponent,
        Nat.fib (Nat.card c + 2) := by
  intro cs; rw [natCard_booleanRightWeakAbove_eq cs π,
    ← natCard_isBooleanRightWeakInterval_above_eq cs π,
    natCard_isBooleanRightWeakInterval_permCoxeterSystem_finprod n π]

/-- Order-qualified local Fibonacci product formula (`Finset.prod` form) for Boolean intervals above
`π : Equiv.Perm (Fin (n + 1))` in type `A_n`. -/
theorem natCard_booleanRightWeakAbove_permCoxeterSystem (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1)))
    [Fintype ((CoxeterMatrix.A n).graph.induce
      {s : Fin n | s ∉ rightDescentSet (TauCeti.permCoxeterSystem (n + 1)) π}).ConnectedComponent] :
    let cs := TauCeti.permCoxeterSystem (n + 1)
    Nat.card {w : Equiv.Perm (Fin (n + 1)) //
        cs.RightWeakLE π w ∧ IsBooleanRightWeakInterval cs π w} =
      ∏ c : ((CoxeterMatrix.A n).graph.induce
          {s : Fin n | s ∉ rightDescentSet cs π}).ConnectedComponent,
        Nat.fib (Nat.card c + 2) := by
  intro cs; rw [natCard_booleanRightWeakAbove_permCoxeterSystem_finprod n π,
    finprod_eq_prod_of_fintype]

private theorem rightDescentSet_simple_eq_singleton {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i : B) :
    rightDescentSet cs (cs.simple i) = {i} := by
  ext j
  rw [mem_rightDescentSet_iff_length_add_one, cs.length_simple, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have hm := cs.length_eq_zero_iff.mp (by omega : cs.length (cs.simple i * cs.simple j) = 0)
  exact cs.simple_injective (by
    calc cs.simple j = (cs.simple i * cs.simple i) * cs.simple j := by
          rw [cs.simple_mul_simple_self, one_mul]
      _ = cs.simple i := by rw [mul_assoc, hm, mul_one])

/-- In `TauCeti.permCoxeterSystem (n + 1)`, the right descent set of a simple generator
`cs.simple i` is the singleton `{i}`. -/
@[simp]
theorem rightDescentSet_permCoxeterSystem_simple (n : ℕ) (i : Fin n) :
    rightDescentSet (TauCeti.permCoxeterSystem (n + 1))
      ((TauCeti.permCoxeterSystem (n + 1)).simple i) = {i} :=
  rightDescentSet_simple_eq_singleton _ i

private theorem indepTotalCard_induce_split {V : Type*} (G : SimpleGraph V) (U : Set V)
    (p : V → Prop) (hsep : ∀ x ∈ U, ∀ y ∈ U, p x → ¬ p y → ¬ G.Adj x y) :
    indepTotalCard (G.induce U) =
      indepTotalCard (G.induce {x : V | x ∈ U ∧ p x}) *
        indepTotalCard (G.induce {x : V | x ∈ U ∧ ¬ p x}) := by
  classical
  rw [indepTotalCard_def, indepTotalCard_def, indepTotalCard_def, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun ⟨I, hI⟩ ↦
        (⟨{a | ⟨a.1, a.2.1⟩ ∈ I}, fun a ha b hb hab hadj ↦
            hI (x := ⟨a.1, a.2.1⟩) ha (y := ⟨b.1, b.2.1⟩) hb
              (fun h ↦ hab (Subtype.ext (congrArg (·.1) h))) hadj⟩,
         ⟨{b | ⟨b.1, b.2.1⟩ ∈ I}, fun a ha b hb hab hadj ↦
            hI (x := ⟨a.1, a.2.1⟩) ha (y := ⟨b.1, b.2.1⟩) hb
              (fun h ↦ hab (Subtype.ext (congrArg (·.1) h))) hadj⟩)
      invFun := fun ⟨⟨I₁, hI₁⟩, ⟨I₂, hI₂⟩⟩ ↦
        ⟨{u : U | if hp : p u.1 then ⟨u.1, u.2, hp⟩ ∈ I₁ else ⟨u.1, u.2, hp⟩ ∈ I₂},
          fun u hu v hv huv hadj ↦ by
            change (if hp : p u.1 then _ else _) at hu
            change (if hp : p v.1 then _ else _) at hv
            split_ifs at hu hv with hpu hpv hpv
            · exact hI₁ (x := ⟨u.1, u.2, hpu⟩) hu (y := ⟨v.1, v.2, hpv⟩) hv
                (fun h ↦ huv (Subtype.ext (congrArg (·.1) h))) hadj
            · exact hsep u.1 u.2 v.1 v.2 hpu hpv hadj
            · exact hsep v.1 v.2 u.1 u.2 hpv hpu hadj.symm
            · exact hI₂ (x := ⟨u.1, u.2, hpu⟩) hu (y := ⟨v.1, v.2, hpv⟩) hv
                (fun h ↦ huv (Subtype.ext (congrArg (·.1) h))) hadj⟩
      left_inv := fun ⟨I, _⟩ ↦ by
        apply Subtype.ext; ext ⟨u, hu⟩
        change (if hp : p u then _ else _) ↔ _
        split_ifs <;> rfl
      right_inv := fun ⟨⟨I₁, _⟩, ⟨I₂, _⟩⟩ ↦ by
        ext ⟨u, hu, hp⟩
        · change (if h : p u then ⟨u, hu, h⟩ ∈ I₁ else _) ↔ _; rw [dite_eq_left hp]
        · change (if h : p u then _ else ⟨u, hu, h⟩ ∈ I₂) ↔ _; rw [dite_eq_right hp] }

/-- Tenner's single-generator specialization in type `A_n`: the number of Boolean intervals with
minimal element `cs.simple i` (`i : Fin n`) equals
`Nat.fib ((i : ℕ) + 2) * Nat.fib (n - 1 - (i : ℕ) + 2)`. -/
theorem natCard_isBooleanRightWeakInterval_permCoxeterSystem_simple (n : ℕ) (i : Fin n) :
    let cs := TauCeti.permCoxeterSystem (n + 1)
    Nat.card {w : Equiv.Perm (Fin (n + 1)) //
        IsBooleanRightWeakInterval cs (cs.simple i) w} =
      Nat.fib ((i : ℕ) + 2) * Nat.fib (n - 1 - (i : ℕ) + 2) := by
  intro cs
  rw [natCard_isBooleanRightWeakInterval_above_eq cs (cs.simple i), ← indepTotalCard_def]
  set U : Set (Fin n) := {s : Fin n | s ∉ rightDescentSet cs (cs.simple i)}
  have hmem : ∀ x : Fin n, x ∈ U ↔ x ≠ i := fun x ↦ by
    change x ∉ rightDescentSet cs (cs.simple i) ↔ x ≠ i
    rw [rightDescentSet_simple_eq_singleton]; simp
  change indepTotalCard ((CoxeterMatrix.A n).graph.induce U) = _
  rw [coxeterGraphA_eq_pathGraph,
    indepTotalCard_induce_split (SimpleGraph.pathGraph n) U (fun x : Fin n ↦ (x : ℕ) < (i : ℕ))]
  · have iso₁ : (SimpleGraph.pathGraph n).induce {x : Fin n | x ∈ U ∧ (x : ℕ) < (i : ℕ)} ≃g
        SimpleGraph.pathGraph (i : ℕ) :=
      { toFun := fun u ↦ ⟨u.1.val, u.2.2⟩
        invFun := fun a ↦ ⟨⟨a.val, lt_trans a.isLt i.isLt⟩,
          (hmem _).mpr (fun h ↦ a.isLt.ne (congrArg Fin.val h)), a.isLt⟩
        left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun _ ↦ Fin.ext rfl
        map_rel_iff' := fun {a b} ↦ by
          change (SimpleGraph.pathGraph (i : ℕ)).Adj ⟨a.1.val, _⟩ ⟨b.1.val, _⟩ ↔
            (SimpleGraph.pathGraph n).Adj a.1 b.1
          simp [SimpleGraph.pathGraph_adj] }
    have iso₂ : (SimpleGraph.pathGraph n).induce {x : Fin n | x ∈ U ∧ ¬ (x : ℕ) < (i : ℕ)} ≃g
        SimpleGraph.pathGraph (n - 1 - (i : ℕ)) :=
      { toFun := fun u ↦ ⟨u.1.val - ((i : ℕ) + 1), by
          have hne : (u.1 : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne ((hmem u.1).mp u.2.1)
          have := u.1.isLt; have := u.2.2; omega⟩
        invFun := fun b ↦ ⟨⟨(i : ℕ) + 1 + b.val, by have := i.isLt; have := b.isLt; omega⟩,
          (hmem _).mpr (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega),
          by dsimp; omega⟩
        left_inv := fun u ↦ Subtype.ext (Fin.ext (by
          have hne : (u.1 : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne ((hmem u.1).mp u.2.1)
          have := u.2.2; dsimp; omega))
        right_inv := fun b ↦ Fin.ext (by dsimp; omega)
        map_rel_iff' := fun {a b} ↦ by
          have hnea : (a.1 : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne ((hmem a.1).mp a.2.1)
          have hneb : (b.1 : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne ((hmem b.1).mp b.2.1)
          have ha2 := a.2.2; have hb2 := b.2.2
          change (SimpleGraph.pathGraph (n - 1 - (i : ℕ))).Adj ⟨_, _⟩ ⟨_, _⟩ ↔
            (SimpleGraph.pathGraph n).Adj a.1 b.1
          rw [SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]; dsimp; omega }
    rw [indepTotalCard_congr iso₁, indepTotalCard_congr iso₂,
      indepTotalCard_pathGraph, indepTotalCard_pathGraph]
  · intro x hx y hy hpx hpy hadj
    have hney : (y : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne ((hmem y).mp hy)
    rw [SimpleGraph.pathGraph_adj] at hadj; omega

/-- Order-qualified form of `natCard_isBooleanRightWeakInterval_permCoxeterSystem_simple`. -/
theorem natCard_booleanRightWeakAbove_permCoxeterSystem_simple (n : ℕ) (i : Fin n) :
    let cs := TauCeti.permCoxeterSystem (n + 1)
    Nat.card {w : Equiv.Perm (Fin (n + 1)) //
        cs.RightWeakLE (cs.simple i) w ∧ IsBooleanRightWeakInterval cs (cs.simple i) w} =
      Nat.fib ((i : ℕ) + 2) * Nat.fib (n - 1 - (i : ℕ) + 2) := by
  intro cs
  rw [natCard_booleanRightWeakAbove_eq cs (cs.simple i),
    ← natCard_isBooleanRightWeakInterval_above_eq cs (cs.simple i),
    natCard_isBooleanRightWeakInterval_permCoxeterSystem_simple n i]

private lemma choose_sub_one_add_one_sub (n k : ℕ) :
    (n - 1 + 1 - k).choose k = (n - k).choose k := by
  rcases n with _ | m
  · rcases k with _ | _ | k <;> simp
  · simp

/-- Exact `ℕ` formula for the global number of rank-`k` Boolean intervals in the right weak order of
`TauCeti.permCoxeterSystem n` (type `A_{n - 1}` on `Equiv.Perm (Fin n)`), valid unconditionally for
all `n, k : ℕ`. -/
theorem natCard_booleanRightWeakIntervalOfRank_permCoxeterSystem (n k : ℕ) :
    Nat.card {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
        IsBooleanRightWeakIntervalOfRank (TauCeti.permCoxeterSystem n) k p.1 p.2} =
      n.factorial * (n - k).choose k / 2 ^ k := by
  rw [natCard_booleanRightWeakIntervalOfRank (TauCeti.permCoxeterSystem n) k,
    ← indepCardOfSize_def, coxeterGraphA_eq_pathGraph, indepCardOfSize_pathGraph,
    choose_sub_one_add_one_sub, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin,
    mul_comm]

/-- Rational formula `(n! / 2 ^ k) * (n - k).choose k` for the global number of rank-`k` Boolean
intervals in the right weak order of `TauCeti.permCoxeterSystem n` (type `A_{n - 1}`), valid
unconditionally for all `n, k : ℕ`. -/
theorem ratCast_natCard_booleanRightWeakIntervalOfRank_permCoxeterSystem (n k : ℕ) :
    (Nat.card {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
        IsBooleanRightWeakIntervalOfRank (TauCeti.permCoxeterSystem n) k p.1 p.2} : ℚ) =
      (n.factorial : ℚ) / 2 ^ k * ((n - k).choose k : ℚ) := by
  rw [ratCast_natCard_booleanRightWeakIntervalOfRank (TauCeti.permCoxeterSystem n) k,
    ← indepCardOfSize_def, coxeterGraphA_eq_pathGraph, indepCardOfSize_pathGraph,
    choose_sub_one_add_one_sub, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  ring

end TypeA

/-! ### Section 3.2: Type `C_n`, Mirrored Permutations, and Generating Functions -/

section TypeCGraph

/-- The Coxeter graph of `CoxeterMatrix.B n` (which equals the Coxeter graph of type `C_n`)
coincides with `SimpleGraph.pathGraph n`. -/
theorem coxeterGraphB_eq_pathGraph (n : ℕ) :
    (CoxeterMatrix.B n).graph = SimpleGraph.pathGraph n := by
  ext i j
  rw [CoxeterMatrix.graph_adj, SimpleGraph.pathGraph_adj]
  change (i ≠ j ∧ (if i = j then 1
    else if (i : ℕ) = n - 1 ∧ (j : ℕ) = n - 2 ∨ (j : ℕ) = n - 1 ∧ (i : ℕ) = n - 2 then 4
    else if (j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) then 3 else 2) ≠ 2) ↔ _
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    split_ifs with h4 h3
    · refine ⟨fun _ ↦ ?_, fun _ ↦ by decide⟩
      have := i.isLt; have := j.isLt; have := Fin.val_ne_of_ne hij; omega
    · exact ⟨fun _ ↦ h3.symm, fun _ ↦ by decide⟩
    · exact ⟨fun hc ↦ absurd rfl hc, fun hr ↦ absurd hr.symm h3⟩

/-- Canonical graph isomorphism between `(CoxeterMatrix.B n).graph` and
`SimpleGraph.pathGraph n`. -/
def coxeterGraphBIsoPathGraph (n : ℕ) :
    (CoxeterMatrix.B n).graph ≃g SimpleGraph.pathGraph n where
  toEquiv := Equiv.refl (Fin n)
  map_rel_iff' := by simp [coxeterGraphB_eq_pathGraph]

@[simp]
theorem coxeterGraphBIsoPathGraph_apply (n : ℕ) (i : Fin n) :
    coxeterGraphBIsoPathGraph n i = i := by rfl

@[simp]
theorem coxeterGraphBIsoPathGraph_symm_apply (n : ℕ) (i : Fin n) :
    (coxeterGraphBIsoPathGraph n).symm i = i := by rfl

/-- Induced-subgraph isomorphism between `(CoxeterMatrix.B n).graph.induce U` and
`(SimpleGraph.pathGraph n).induce U` for any `U : Set (Fin n)`. -/
def coxeterGraphBInduceIsoPathGraphInduce (n : ℕ) (U : Set (Fin n)) :
    (CoxeterMatrix.B n).graph.induce U ≃g (SimpleGraph.pathGraph n).induce U where
  toEquiv := Equiv.refl U
  map_rel_iff' := by
    intro a b
    change (SimpleGraph.pathGraph n).Adj a.1 b.1 ↔ (CoxeterMatrix.B n).graph.Adj a.1 b.1
    rw [coxeterGraphB_eq_pathGraph]

end TypeCGraph

section MirroredPerm

/-- A permutation `π : Equiv.Perm (Fin (2 * n))` is a mirrored permutation if it commutes with order
reversal `Fin.rev` on `Fin (2 * n)`. -/
def IsMirroredPerm {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) : Prop :=
  ∀ i : Fin (2 * n), π i.rev = (π i).rev

/-- Definitional unfolding of `IsMirroredPerm`. -/
theorem isMirroredPerm_def {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    IsMirroredPerm π = ∀ i : Fin (2 * n), π i.rev = (π i).rev := by rfl

@[grind =]
theorem isMirroredPerm_iff {n : ℕ} {π : Equiv.Perm (Fin (2 * n))} :
    IsMirroredPerm π ↔ ∀ i : Fin (2 * n), π i.rev = (π i).rev := Iff.rfl

/-- Equivalence between `IsMirroredPerm π` and the mirrored one-line condition
`π i = k ↔ π i.rev = k.rev` for all `i, k : Fin (2 * n)`. -/
theorem isMirroredPerm_iff_eq_rev {n : ℕ} {π : Equiv.Perm (Fin (2 * n))} :
    IsMirroredPerm π ↔ ∀ i k : Fin (2 * n), π i = k ↔ π i.rev = k.rev := by
  refine ⟨fun h i k ↦ ?_, fun h i ↦ (h i (π i)).mp rfl⟩
  rw [h i, Fin.rev_inj]

/-- Equivalence between `IsMirroredPerm π` and the half-range condition
`π i = k ↔ π i.rev = k.rev` for `(i : ℕ) < n`. -/
theorem isMirroredPerm_iff_eq_rev_of_lt {n : ℕ} {π : Equiv.Perm (Fin (2 * n))} :
    IsMirroredPerm π ↔ ∀ i k : Fin (2 * n), (i : ℕ) < n → (π i = k ↔ π i.rev = k.rev) := by
  rw [isMirroredPerm_iff_eq_rev]
  refine ⟨fun h i k _ ↦ h i k, fun h i k ↦ ?_⟩
  rcases lt_or_ge (i : ℕ) n with hi | hi
  · exact h i k hi
  · have hrev : (i.rev : ℕ) < n := by rw [Fin.val_rev]; have := i.isLt; omega
    have h' := h i.rev k.rev hrev
    rw [Fin.rev_rev, Fin.rev_rev] at h'
    exact h'.symm

/-- The subgroup of mirrored permutations inside `Equiv.Perm (Fin (2 * n))`. -/
def mirroredSubgroup (n : ℕ) : Subgroup (Equiv.Perm (Fin (2 * n))) where
  carrier := {π | IsMirroredPerm π}
  one_mem' _ := rfl
  mul_mem' {σ τ} hσ hτ i := by change σ (τ i.rev) = (σ (τ i)).rev; rw [hτ i, hσ (τ i)]
  inv_mem' {π} hπ i := by apply π.injective; rw [hπ (π⁻¹ i)]; simp

@[simp, grind =]
theorem mem_mirroredSubgroup_iff {n : ℕ} {π : Equiv.Perm (Fin (2 * n))} :
    π ∈ mirroredSubgroup n ↔ IsMirroredPerm π := Iff.rfl

private def signedCoordEquivFinTwoMul (n : ℕ) : Fin n × Bool ≃ Fin (2 * n) where
  toFun p :=
    if p.2 then ⟨n + p.1.val, by have := p.1.isLt; omega⟩
    else ⟨n - 1 - p.1.val, by have := p.1.isLt; omega⟩
  invFun x :=
    if hx : (x : ℕ) < n then (⟨n - 1 - (x : ℕ), by omega⟩, false)
    else (⟨(x : ℕ) - n, by have := x.isLt; omega⟩, true)
  left_inv := fun ⟨u, b⟩ ↦ by
    have hu := u.isLt
    cases b
    · dsimp only; rw [dite_eq_left (by dsimp; omega)]; ext <;> [ (dsimp; omega); rfl ]
    · dsimp only; rw [dite_eq_right (by dsimp; omega)]; ext <;> [ (dsimp; omega); rfl ]
  right_inv x := by
    have hxlt := x.isLt
    dsimp only
    by_cases hx : (x : ℕ) < n
    · rw [dite_eq_left hx]; dsimp; ext; dsimp; omega
    · rw [dite_eq_right hx]; dsimp; ext; dsimp; omega

private lemma signedCoordEquivFinTwoMul_apply {n : ℕ} (u : Fin n) (b : Bool) :
    signedCoordEquivFinTwoMul n (u, b) =
      if b then ⟨n + u.val, by have := u.isLt; omega⟩
      else ⟨n - 1 - u.val, by have := u.isLt; omega⟩ := rfl

private lemma val_signedCoordEquivFinTwoMul {n : ℕ} (u : Fin n) (b : Bool) :
    (signedCoordEquivFinTwoMul n (u, b) : ℕ) = if b then n + u.val else n - 1 - u.val := by
  cases b <;> rfl

private lemma signedCoordEquivFinTwoMul_rev {n : ℕ} (u : Fin n) (b : Bool) :
    (signedCoordEquivFinTwoMul n (u, b)).rev = signedCoordEquivFinTwoMul n (u, !b) := by
  ext; cases b <;> {
    simp only [Fin.val_rev, val_signedCoordEquivFinTwoMul, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    have := u.isLt; omega }

private lemma signedCoordEquivFinTwoMul_rev_false {n : ℕ} (i : Fin n) :
    signedCoordEquivFinTwoMul n (i.rev, false) = ⟨i.val, by have := i.isLt; omega⟩ := by
  ext
  simp only [val_signedCoordEquivFinTwoMul, Fin.val_rev, Bool.false_eq_true, ↓reduceIte]
  have := i.isLt; omega

private lemma bool_xor_not_right (a b : Bool) : xor a (!b) = !(xor a b) := by
  cases a <;> cases b <;> rfl

private def signedPermActPerm {n : ℕ} (w : SignedPerm n) : Equiv.Perm (Fin n × Bool) where
  toFun p := (w.perm p.1, xor (w.sign p.1) p.2)
  invFun p := (w.perm.symm p.1, xor (w.sign (w.perm.symm p.1)) p.2)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp

private lemma signedPermActPerm_apply {n : ℕ} (w : SignedPerm n) (u : Fin n) (b : Bool) :
    signedPermActPerm w (u, b) = (w.perm u, xor (w.sign u) b) := rfl

private def signedPermToPerm {n : ℕ} (w : SignedPerm n) : Equiv.Perm (Fin (2 * n)) :=
  (signedCoordEquivFinTwoMul n).symm.trans
    ((signedPermActPerm w).trans (signedCoordEquivFinTwoMul n))

private lemma isMirroredPerm_signedPermToPerm {n : ℕ} (w : SignedPerm n) :
    IsMirroredPerm (signedPermToPerm w) := by
  intro x
  obtain ⟨⟨u, b⟩, rfl⟩ := (signedCoordEquivFinTwoMul n).surjective x
  rw [signedCoordEquivFinTwoMul_rev]
  dsimp only [signedPermToPerm, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, signedPermActPerm_apply,
    signedPermActPerm_apply, signedCoordEquivFinTwoMul_rev, bool_xor_not_right]

private def conjSignedCoord {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) : Equiv.Perm (Fin n × Bool) :=
  (signedCoordEquivFinTwoMul n).trans (π.trans (signedCoordEquivFinTwoMul n).symm)

private lemma conj_signedCoord_not {n : ℕ} {π : Equiv.Perm (Fin (2 * n))} (hπ : IsMirroredPerm π)
    (u : Fin n) (b : Bool) :
    conjSignedCoord π (u, !b) = ((conjSignedCoord π (u, b)).1, !(conjSignedCoord π (u, b)).2) := by
  apply (signedCoordEquivFinTwoMul n).injective
  dsimp only [conjSignedCoord, Equiv.trans_apply]
  rw [Equiv.apply_symm_apply, ← signedCoordEquivFinTwoMul_rev, hπ,
    ← Equiv.apply_symm_apply (signedCoordEquivFinTwoMul n) (π _),
    signedCoordEquivFinTwoMul_rev]; simp

private lemma conjSignedCoord_cancel_fst {n : ℕ} {σ τ : Equiv.Perm (Fin (2 * n))}
    (hτ : IsMirroredPerm τ) (hστ : τ * σ = 1) (u : Fin n) :
    (conjSignedCoord τ ((conjSignedCoord σ (u, false)).1, false)).1 = u := by
  have hcancel : conjSignedCoord τ (conjSignedCoord σ (u, false)) = (u, false) := by
    dsimp only [conjSignedCoord, Equiv.trans_apply]
    rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, hστ, Equiv.Perm.one_apply,
      Equiv.symm_apply_apply]
  rcases hb : (conjSignedCoord σ (u, false)).2 with _ | _
  · rw [show ((conjSignedCoord σ (u, false)).1, false) = conjSignedCoord σ (u, false) from
      Prod.ext rfl hb.symm, hcancel]
  · rw [show ((conjSignedCoord σ (u, false)).1, false) =
        ((conjSignedCoord σ (u, false)).1, !true) from rfl, conj_signedCoord_not hτ,
      show ((conjSignedCoord σ (u, false)).1, true) = conjSignedCoord σ (u, false) from
        Prod.ext rfl hb.symm, hcancel]

private def mirroredToSignedPerm {n : ℕ} (π : mirroredSubgroup n) : SignedPerm n where
  perm :=
    { toFun := fun u ↦ (conjSignedCoord π.1 (u, false)).1
      invFun := fun v ↦ (conjSignedCoord π.1⁻¹ (v, false)).1
      left_inv := conjSignedCoord_cancel_fst ((mirroredSubgroup n).inv_mem π.2) (inv_mul_cancel π.1)
      right_inv := conjSignedCoord_cancel_fst π.2 (mul_inv_cancel π.1) }
  sign := fun u ↦ (conjSignedCoord π.1 (u, false)).2

/-- Explicit group isomorphism `SignedPerm n ≃* mirroredSubgroup n` encoding `w : SignedPerm n` as
a mirrored permutation of `Fin (2 * n)` via the double-reversal convention. -/
def signedPermToMirroredMulEquiv (n : ℕ) : SignedPerm n ≃* mirroredSubgroup n where
  toFun w := ⟨signedPermToPerm w, isMirroredPerm_signedPermToPerm w⟩
  invFun := mirroredToSignedPerm
  left_inv w := by
    refine SignedPerm.ext (Equiv.Perm.ext fun u ↦ ?_) (funext fun u ↦ ?_) <;>
      { dsimp only [mirroredToSignedPerm, conjSignedCoord, signedPermToPerm, Equiv.trans_apply]
        simp [signedPermActPerm_apply] }
  right_inv π := by
    apply Subtype.ext; apply Equiv.Perm.ext; intro x
    obtain ⟨⟨u, b⟩, rfl⟩ := (signedCoordEquivFinTwoMul n).surjective x
    cases b
    · dsimp only [signedPermToPerm, mirroredToSignedPerm, Equiv.trans_apply]
      rw [Equiv.symm_apply_apply, signedPermActPerm_apply, Bool.xor_false]
      change signedCoordEquivFinTwoMul n (conjSignedCoord π.1 (u, false)) = _
      dsimp only [conjSignedCoord]; simp
    · dsimp only [signedPermToPerm, mirroredToSignedPerm, Equiv.trans_apply]
      rw [Equiv.symm_apply_apply, signedPermActPerm_apply, Bool.xor_true]
      change signedCoordEquivFinTwoMul n
        ((conjSignedCoord π.1 (u, false)).1, !(conjSignedCoord π.1 (u, false)).2) = _
      rw [← conj_signedCoord_not π.2 u false]; dsimp only [conjSignedCoord]; simp
  map_mul' a b := by
    apply Subtype.ext; apply Equiv.Perm.ext; intro x
    obtain ⟨⟨u, c⟩, rfl⟩ := (signedCoordEquivFinTwoMul n).surjective x
    change signedCoordEquivFinTwoMul n
        (signedPermActPerm (a * b)
          ((signedCoordEquivFinTwoMul n).symm (signedCoordEquivFinTwoMul n (u, c)))) =
      signedCoordEquivFinTwoMul n
        (signedPermActPerm a
          ((signedCoordEquivFinTwoMul n).symm
            (signedCoordEquivFinTwoMul n
              (signedPermActPerm b
                ((signedCoordEquivFinTwoMul n).symm (signedCoordEquivFinTwoMul n (u, c)))))))
    simp only [Equiv.symm_apply_apply, signedPermActPerm_apply]
    congr 1; ext <;> [rfl; exact Bool.xor_assoc _ _ _]

private lemma signedPermToMirrored_apply_coord {n : ℕ} (w : SignedPerm n) (u : Fin n) (b : Bool) :
    (signedPermToMirroredMulEquiv n w).1 (signedCoordEquivFinTwoMul n (u, b)) =
      signedCoordEquivFinTwoMul n (signedPermActPerm w (u, b)) := by
  change signedCoordEquivFinTwoMul n
    (signedPermActPerm w
      ((signedCoordEquivFinTwoMul n).symm (signedCoordEquivFinTwoMul n (u, b)))) = _
  rw [Equiv.symm_apply_apply]

/-- Double-reversal evaluation formula for `signedPermToMirroredMulEquiv n w` on the first half
`i : Fin n`: writing `z := w.signedVal i.rev` and `a := z.natAbs` (`1 ≤ a ≤ n`), positive `z > 0`
maps to `n - a` (`∈ {0, ..., n - 1}`) and negative `z < 0` maps to `n - 1 + a`
(`∈ {n, ..., 2 * n - 1}`). -/
theorem signedPermToMirroredMulEquiv_apply_of_lt {n : ℕ} (w : SignedPerm n) (i : Fin n) :
    (((signedPermToMirroredMulEquiv n w).1 ⟨i.val, by have := i.isLt; omega⟩ : Fin (2 * n)) : ℕ) =
      if 0 < w.signedVal i.rev then n - (w.signedVal i.rev).natAbs
      else n - 1 + (w.signedVal i.rev).natAbs := by
  rw [← signedCoordEquivFinTwoMul_rev_false i, signedPermToMirrored_apply_coord,
    signedPermActPerm_apply, Bool.xor_false, val_signedCoordEquivFinTwoMul,
    SignedPerm.natAbs_signedVal, SignedPerm.signedVal_def]
  have hp := (w.perm i.rev).isLt
  by_cases hs : w.sign i.rev = true
  · have hnot : ¬ 0 < (-1 : ℤ) * (((w.perm i.rev).val : ℤ) + 1) := by omega
    simp only [hs, ↓reduceIte, hnot]; omega
  · have hpos : 0 < (1 : ℤ) * (((w.perm i.rev).val : ℤ) + 1) := by omega
    simp only [hs, Bool.false_eq_true, ↓reduceIte, hpos]; omega

/-- Under `signedPermToMirroredMulEquiv (m + 1)`, the last type-`C` simple reflection
`SignedPerm.coxeterSimple (Fin.last m)` (`flipGen 0`) maps to the central adjacent transposition
`Equiv.swap ⟨m, _⟩ ⟨m + 1, _⟩`. -/
theorem signedPermToMirroredMulEquiv_coxeterSimple_last (m : ℕ) :
    (signedPermToMirroredMulEquiv (m + 1) (SignedPerm.coxeterSimple (Fin.last m))).1 =
      Equiv.swap ⟨m, by omega⟩ ⟨m + 1, by omega⟩ := by
  rw [SignedPerm.coxeterSimple_last]
  ext x
  obtain ⟨⟨u, b⟩, rfl⟩ := (signedCoordEquivFinTwoMul (m + 1)).surjective x
  rw [signedPermToMirrored_apply_coord, signedPermActPerm_apply,
    SignedPerm.flipGen_perm, Equiv.Perm.one_apply, SignedPerm.flipGen_sign]
  by_cases hu : u = 0
  · subst hu
    cases b <;> {
      simp only [decide_true, Bool.true_xor, signedCoordEquivFinTwoMul_apply, Equiv.swap_apply_def]
      split_ifs <;> simp_all [Fin.ext_iff] }
  · simp only [hu, decide_false, Bool.false_xor]
    have hne1 : signedCoordEquivFinTwoMul (m + 1) (u, b) ≠ ⟨m, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h
      have := u.isLt; have : u.val ≠ 0 := fun h0 ↦ hu (Fin.ext h0)
      cases b <;> { simp only [val_signedCoordEquivFinTwoMul, Bool.false_eq_true, ↓reduceIte] at hv
                    omega }
    have hne2 : signedCoordEquivFinTwoMul (m + 1) (u, b) ≠ ⟨m + 1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h
      have := u.isLt; have : u.val ≠ 0 := fun h0 ↦ hu (Fin.ext h0)
      cases b <;> { simp only [val_signedCoordEquivFinTwoMul, Bool.false_eq_true, ↓reduceIte] at hv
                    omega }
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]

/-- Under `signedPermToMirroredMulEquiv (m + 1)`, the simple reflection
`SignedPerm.coxeterSimple j.castSucc` (`j : Fin m`) maps to the mirrored transposition pair
`Equiv.swap ⟨j, _⟩ ⟨j + 1, _⟩ * Equiv.swap ⟨2 * (m + 1) - 2 - j, _⟩ ⟨2 * (m + 1) - 1 - j, _⟩`. -/
theorem signedPermToMirroredMulEquiv_coxeterSimple_castSucc {m : ℕ} (j : Fin m) :
    (signedPermToMirroredMulEquiv (m + 1) (SignedPerm.coxeterSimple j.castSucc)).1 =
      Equiv.swap ⟨j.val, by have := j.isLt; omega⟩ ⟨j.val + 1, by have := j.isLt; omega⟩ *
        Equiv.swap ⟨2 * (m + 1) - 2 - j.val, by have := j.isLt; omega⟩
          ⟨2 * (m + 1) - 1 - j.val, by have := j.isLt; omega⟩ := by
  rw [SignedPerm.coxeterSimple_castSucc]
  have hj := j.isLt
  ext x
  obtain ⟨⟨u, b⟩, rfl⟩ := (signedCoordEquivFinTwoMul (m + 1)).surjective x
  rw [signedPermToMirrored_apply_coord, signedPermActPerm_apply,
    SignedPerm.swapGen_sign, Bool.false_xor, Equiv.Perm.mul_apply]
  have hswap_u : ((SignedPerm.swapGen (n := m + 1) j.rev).perm u : ℕ) =
      if u.val = m - 1 - j.val then m - j.val
      else if u.val = m - j.val then m - 1 - j.val else u.val := by
    rw [SignedPerm.val_swapGen_perm, Fin.val_rev]; split_ifs <;> omega
  have hu := u.isLt
  cases b <;> {
    rw [val_signedCoordEquivFinTwoMul, signedCoordEquivFinTwoMul_apply,
      Equiv.swap_apply_def, Equiv.swap_apply_def, hswap_u]
    simp only [Fin.ext_iff, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> dsimp at * <;> omega }

/-- The Coxeter system of type `C_n` (`CoxeterMatrix.B n`) on the subgroup `mirroredSubgroup n` of
mirrored permutations in `Equiv.Perm (Fin (2 * n))`. -/
noncomputable def mirroredTypeCCoxeterSystem (n : ℕ) :
    CoxeterSystem (CoxeterMatrix.B n) (mirroredSubgroup n) :=
  (SignedPerm.coxeterSystem n).map (signedPermToMirroredMulEquiv n)

/-- Definitional unfolding of `mirroredTypeCCoxeterSystem`. -/
theorem mirroredTypeCCoxeterSystem_def (n : ℕ) :
    mirroredTypeCCoxeterSystem n =
      (SignedPerm.coxeterSystem n).map (signedPermToMirroredMulEquiv n) := by rfl

private lemma mirroredTypeCCoxeterSystem_simple {n : ℕ} (i : Fin n) :
    (mirroredTypeCCoxeterSystem n).simple i =
      signedPermToMirroredMulEquiv n ((SignedPerm.coxeterSystem n).simple i) := by
  rw [mirroredTypeCCoxeterSystem_def, CoxeterSystem.map_simple]

/-- The last simple generator of `mirroredTypeCCoxeterSystem (m + 1)` is
`Equiv.swap ⟨m, _⟩ ⟨m + 1, _⟩`. -/
theorem mirroredTypeCCoxeterSystem_simple_last (m : ℕ) :
    ((mirroredTypeCCoxeterSystem (m + 1)).simple (Fin.last m)).1 =
      Equiv.swap ⟨m, by omega⟩ ⟨m + 1, by omega⟩ := by
  rw [mirroredTypeCCoxeterSystem_simple, SignedPerm.coxeterSystem_simple,
    signedPermToMirroredMulEquiv_coxeterSimple_last]

/-- For `j : Fin m`, the simple generator `j.castSucc` of `mirroredTypeCCoxeterSystem (m + 1)` is
`Equiv.swap ⟨j, _⟩ ⟨j + 1, _⟩ * Equiv.swap ⟨2 * (m + 1) - 2 - j, _⟩ ⟨2 * (m + 1) - 1 - j, _⟩`. -/
theorem mirroredTypeCCoxeterSystem_simple_castSucc {m : ℕ} (j : Fin m) :
    ((mirroredTypeCCoxeterSystem (m + 1)).simple j.castSucc).1 =
      Equiv.swap ⟨j.val, by have := j.isLt; omega⟩ ⟨j.val + 1, by have := j.isLt; omega⟩ *
        Equiv.swap ⟨2 * (m + 1) - 2 - j.val, by have := j.isLt; omega⟩
          ⟨2 * (m + 1) - 1 - j.val, by have := j.isLt; omega⟩ := by
  rw [mirroredTypeCCoxeterSystem_simple, SignedPerm.coxeterSystem_simple,
    signedPermToMirroredMulEquiv_coxeterSimple_castSucc]

private lemma length_mirroredTypeC_eq {n : ℕ} (w : SignedPerm n) :
    (mirroredTypeCCoxeterSystem n).length (signedPermToMirroredMulEquiv n w) =
      (SignedPerm.coxeterSystem n).length w := by
  have hf : ∀ i j : Fin n, CoxeterMatrix.B n i j = CoxeterMatrix.B n (id i) (id j) :=
    fun _ _ ↦ rfl
  have hhom : (SignedPerm.coxeterSystem n).parabolicHom (mirroredTypeCCoxeterSystem n) hf =
      (signedPermToMirroredMulEquiv n).toMonoidHom :=
    (SignedPerm.coxeterSystem n).ext_simple fun i ↦ by
      rw [CoxeterSystem.parabolicHom_simple, mirroredTypeCCoxeterSystem_simple,
        MulEquiv.coe_toMonoidHom]; rfl
  have hlen := (SignedPerm.coxeterSystem n).length_parabolicHom
    (cs' := mirroredTypeCCoxeterSystem n) hf w
  rwa [hhom, MulEquiv.coe_toMonoidHom] at hlen

private lemma mem_rightDescentSet_signedPerm_iff_rev {n : ℕ} (w : SignedPerm n) (j : Fin n) :
    j ∈ rightDescentSet (SignedPerm.coxeterSystem n) w ↔
      (SignedPerm.coxeterSystemRev n).IsRightDescent w j.rev := by
  rw [mem_rightDescentSet_iff, CoxeterSystem.IsRightDescent, CoxeterSystem.IsRightDescent,
    SignedPerm.coxeterSystem_simple, SignedPerm.coxeterSystemRev_simple,
    SignedPerm.coxeterSimple_def, SignedPerm.coxeterSystem_length_eq_invCount,
    SignedPerm.coxeterSystem_length_eq_invCount,
    SignedPerm.coxeterSystemRev_length_eq_invCount,
    SignedPerm.coxeterSystemRev_length_eq_invCount]

private lemma intCast_mirrored_apply_eq {m : ℕ} (w : SignedPerm (m + 1)) (i : Fin (m + 1)) :
    (((signedPermToMirroredMulEquiv (m + 1) w).1 ⟨i.val, by have := i.isLt; omega⟩ :
        Fin (2 * (m + 1))).val : ℤ) =
      if 0 < w.signedVal i.rev then (m + 1 : ℤ) - w.signedVal i.rev
      else (m : ℤ) - w.signedVal i.rev := by
  rw [signedPermToMirroredMulEquiv_apply_of_lt]
  have hnz := w.signedVal_ne_zero i.rev
  have habs : ((w.signedVal i.rev).natAbs : ℤ) ≤ m + 1 := by
    rw [SignedPerm.natAbs_signedVal]; have := (w.perm i.rev).isLt; omega
  split_ifs with hpos
  · rw [Nat.cast_sub (by omega)]; omega
  · rw [Nat.cast_add]; omega

/-- Exact descent preservation for mirrored permutations in type `C_{m + 1}`: a generator index
`j : Fin (m + 1)` is a right descent of `π : mirroredSubgroup (m + 1)` in
`mirroredTypeCCoxeterSystem (m + 1)` if and only if `π` has an ordinary permutation descent at `j`,
namely `π.1 ⟨j.val + 1, _⟩ < π.1 ⟨j.val, _⟩`. -/
theorem mem_rightDescentSet_mirroredTypeC_iff {m : ℕ} (π : mirroredSubgroup (m + 1))
    (j : Fin (m + 1)) :
    j ∈ rightDescentSet (mirroredTypeCCoxeterSystem (m + 1)) π ↔
      π.1 ⟨j.val + 1, by have := j.isLt; omega⟩ < π.1 ⟨j.val, by have := j.isLt; omega⟩ := by
  obtain ⟨w, rfl⟩ := (signedPermToMirroredMulEquiv (m + 1)).surjective π
  have hmap_des :
      j ∈ rightDescentSet (mirroredTypeCCoxeterSystem (m + 1))
          (signedPermToMirroredMulEquiv (m + 1) w) ↔
        j ∈ rightDescentSet (SignedPerm.coxeterSystem (m + 1)) w := by
    rw [mem_rightDescentSet_iff_length_add_one, mem_rightDescentSet_iff_length_add_one,
      mirroredTypeCCoxeterSystem_simple, ← map_mul,
      length_mirroredTypeC_eq, length_mirroredTypeC_eq]
  rw [hmap_des, mem_rightDescentSet_signedPerm_iff_rev]
  cases j using Fin.lastCases with
  | last =>
    have hrev_last : (Fin.last m).rev = (0 : Fin (m + 1)) := Fin.rev_last m
    rw [hrev_last, SignedPerm.isRightDescent_coxeterSystemRev_zero_iff,
      SignedPerm.isNegative_iff_signedVal_lt_zero]
    have hm_rev : (⟨m, by omega⟩ : Fin (2 * (m + 1))).rev = ⟨m + 1, by omega⟩ := by
      ext; dsimp; omega
    have hmir : (signedPermToMirroredMulEquiv (m + 1) w).1 ⟨m + 1, by omega⟩ =
        ((signedPermToMirroredMulEquiv (m + 1) w).1 ⟨m, by omega⟩).rev := by
      rw [← hm_rev]
      exact (signedPermToMirroredMulEquiv (m + 1) w).2 ⟨m, by omega⟩
    simp only [Fin.val_last]
    rw [Fin.lt_def, hmir, Fin.val_rev, ← Int.ofNat_lt]
    have hval := intCast_mirrored_apply_eq w (Fin.last m)
    rw [hrev_last] at hval
    dsimp only [Fin.val_last] at hval
    have hlt_2m := ((signedPermToMirroredMulEquiv (m + 1) w).1 ⟨m, by omega⟩).isLt
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, hval]
    have hnz := w.signedVal_ne_zero 0
    push_cast
    split_ifs <;> omega
  | cast k =>
    have hrev_cast : k.castSucc.rev = k.rev.succ := Fin.rev_castSucc k
    rw [hrev_cast, SignedPerm.isRightDescent_coxeterSystemRev_succ_iff, Fin.lt_def,
      ← Int.ofNat_lt]
    have h1 := intCast_mirrored_apply_eq w k.castSucc
    have h2 := intCast_mirrored_apply_eq w k.succ
    have hr2 : k.succ.rev = k.rev.castSucc := by
      ext; simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]; have := k.isLt; omega
    rw [hrev_cast] at h1; rw [hr2] at h2
    dsimp only [Fin.val_castSucc, Fin.val_succ] at h1 h2 ⊢
    rw [h1, h2]
    have hnz1 := w.signedVal_ne_zero k.rev.succ
    have hnz2 := w.signedVal_ne_zero k.rev.castSucc
    split_ifs <;> omega

/-- Equivalence between type-`C_{m + 1}` right descents of `π : mirroredSubgroup (m + 1)` and the
first `m + 1` right descents of `π.1` in `TauCeti.permCoxeterSystem (2 * (m + 1))`. -/
theorem mem_rightDescentSet_mirroredTypeC_iff_permCoxeterSystem {m : ℕ}
    (π : mirroredSubgroup (m + 1)) (j : Fin (m + 1)) :
    j ∈ rightDescentSet (mirroredTypeCCoxeterSystem (m + 1)) π ↔
      (⟨j.val, by have := j.isLt; omega⟩ : Fin (2 * (m + 1) - 1)) ∈
        rightDescentSet (TauCeti.permCoxeterSystem (2 * (m + 1))) π.1 := by
  rw [mem_rightDescentSet_mirroredTypeC_iff, mem_rightDescentSet_permCoxeterSystem_iff]
  have hs : TauCeti.BraidGroup.strand (n := 2 * (m + 1))
      ⟨j.val, by have := j.isLt; omega⟩ = ⟨j.val, by have := j.isLt; omega⟩ :=
    Fin.ext (by simp)
  have hss : TauCeti.BraidGroup.strandSucc (n := 2 * (m + 1))
      ⟨j.val, by have := j.isLt; omega⟩ = ⟨j.val + 1, by have := j.isLt; omega⟩ :=
    Fin.ext (by simp)
  rw [hs, hss]

/-- Right weak order cover characterization on `mirroredSubgroup (m + 1)` in
`mirroredTypeCCoxeterSystem (m + 1)`, repairing the off-by-one second transposition index in
the source display: `σ` is covered by `τ` if and only if either `Fin.last m` is a right descent of
`τ` with `τ.1 = σ.1 * Equiv.swap ⟨m, _⟩ ⟨m + 1, _⟩`, or `j.castSucc` (`j : Fin m`) is a right
descent of `τ` with
`τ.1 = σ.1 * (Equiv.swap ⟨j, _⟩ ⟨j + 1, _⟩ * Equiv.swap ⟨2*(m+1)-2-j, _⟩ ⟨2*(m+1)-1-j, _⟩)`. -/
theorem covBy_mirroredTypeC_iff {m : ℕ} (σ τ : mirroredSubgroup (m + 1)) :
    CovBy (RightWeak.ofElem (cs := mirroredTypeCCoxeterSystem (m + 1)) σ) (RightWeak.ofElem τ) ↔
      (Fin.last m ∈ rightDescentSet (mirroredTypeCCoxeterSystem (m + 1)) τ ∧
          τ.1 = σ.1 * Equiv.swap ⟨m, by omega⟩ ⟨m + 1, by omega⟩) ∨
        ∃ j : Fin m,
          j.castSucc ∈ rightDescentSet (mirroredTypeCCoxeterSystem (m + 1)) τ ∧
          τ.1 = σ.1 *
            (Equiv.swap ⟨j.val, by have := j.isLt; omega⟩
                ⟨j.val + 1, by have := j.isLt; omega⟩ *
              Equiv.swap ⟨2 * (m + 1) - 2 - j.val, by have := j.isLt; omega⟩
                ⟨2 * (m + 1) - 1 - j.val, by have := j.isLt; omega⟩) := by
  let cs := mirroredTypeCCoxeterSystem (m + 1)
  rw [cs.covBy_rightWeak_iff]
  have hstep : ∀ s : Fin (m + 1),
      (τ = σ * cs.simple s ∧ cs.length σ + 1 = cs.length τ) ↔
        (s ∈ rightDescentSet cs τ ∧ τ.1 = σ.1 * (cs.simple s).1) := fun s ↦ by
    refine ⟨fun ⟨hτ, hlen⟩ ↦ ?_, fun ⟨hdes, hτ1⟩ ↦ ?_⟩
    · refine ⟨(mem_rightDescentSet_iff_length_add_one cs).mpr ?_,
        by rw [hτ, Subgroup.coe_mul]⟩
      rw [hτ, cs.simple_mul_simple_cancel_right, ← hτ]
      exact hlen
    · have hτ : τ = σ * cs.simple s := Subtype.ext (by rw [Subgroup.coe_mul, hτ1])
      refine ⟨hτ, ?_⟩
      have hlen := (mem_rightDescentSet_iff_length_add_one cs).mp hdes
      rwa [hτ, cs.simple_mul_simple_cancel_right, ← hτ] at hlen
  simp only [hstep]
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, ?_⟩
  · cases s using Fin.lastCases with
    | last => rw [mirroredTypeCCoxeterSystem_simple_last] at hs; exact Or.inl hs
    | cast j => rw [mirroredTypeCCoxeterSystem_simple_castSucc] at hs; exact Or.inr ⟨j, hs⟩
  · rintro (hs | ⟨j, hj⟩)
    · exact ⟨Fin.last m, hs.1, (mirroredTypeCCoxeterSystem_simple_last m).symm ▸ hs.2⟩
    · exact ⟨j.castSucc, hj.1, (mirroredTypeCCoxeterSystem_simple_castSucc j).symm ▸ hj.2⟩

/-- Concrete counterexample on `C_3` (`Equiv.Perm (Fin 6)`) for the literal display formula
`σ s_i s_{2n - i + 1}` at 1-indexed `n = 3, i = 2` (`s_2 = swap 1 2`, `s_5 = swap 4 5`,
`s_4 = swap 3 4`): starting from the identity mirrored permutation `1`, the literal product
`1 * swap 1 2 * swap 4 5` is not a mirrored permutation (`∉ mirroredSubgroup 3`), whereas the
repaired product `swap 1 2 * swap 3 4` lies in `mirroredSubgroup 3` and covers `1` in
`mirroredTypeCCoxeterSystem 3`. -/
theorem not_isMirroredPerm_eqThree_counterexample :
    ¬ IsMirroredPerm (n := 3)
        ((1 : Equiv.Perm (Fin 6)) * Equiv.swap (1 : Fin 6) 2 * Equiv.swap (4 : Fin 6) 5) ∧
      ∃ τ : mirroredSubgroup 3,
        τ.1 = Equiv.swap (1 : Fin 6) 2 * Equiv.swap (3 : Fin 6) 4 ∧
        (1 : Fin 3) ∈ rightDescentSet (mirroredTypeCCoxeterSystem 3) τ ∧
        CovBy (RightWeak.ofElem (cs := mirroredTypeCCoxeterSystem 3) 1) (RightWeak.ofElem τ) := by
  refine ⟨fun hmir ↦ ?_, ?_⟩
  · have h1 := hmir 1; revert h1; decide
  · let τ := (mirroredTypeCCoxeterSystem 3).simple 1
    have hτ_val : τ.1 = Equiv.swap (1 : Fin 6) 2 * Equiv.swap (3 : Fin 6) 4 := by
      rw [show τ = (mirroredTypeCCoxeterSystem 3).simple (1 : Fin 2).castSucc from rfl,
        mirroredTypeCCoxeterSystem_simple_castSucc]; rfl
    have hdes : (1 : Fin 3) ∈ rightDescentSet (mirroredTypeCCoxeterSystem 3) τ := by
      rw [mem_rightDescentSet_mirroredTypeC_iff, hτ_val]; decide
    have hcov : CovBy (RightWeak.ofElem (cs := mirroredTypeCCoxeterSystem 3) 1)
        (RightWeak.ofElem τ) := by
      rw [covBy_mirroredTypeC_iff]
      exact Or.inr ⟨1, hdes, by rw [Subgroup.coe_one, one_mul]; exact hτ_val⟩
    exact ⟨τ, hτ_val, hdes, hcov⟩

end MirroredPerm

section TypeCLocal

private theorem natCard_isBooleanRightWeakInterval_coxeterMatrixB_finprod {W : Type*} [Group W]
    (n : ℕ) (cs : CoxeterSystem (CoxeterMatrix.B n) W) (v : W) :
    Nat.card {w : W // IsBooleanRightWeakInterval cs v w} =
      ∏ᶠ c : ((CoxeterMatrix.B n).graph.induce
          {s : Fin n | s ∉ rightDescentSet cs v}).ConnectedComponent,
        Nat.fib (Nat.card c + 2) := by
  rw [natCard_isBooleanRightWeakInterval_above_eq cs v, ← indepTotalCard_def]
  change indepTotalCard ((CoxeterMatrix.B n).graph.induce _) = _
  rw [coxeterGraphB_eq_pathGraph, indepTotalCard_induce_pathGraph]

/-- Local Fibonacci product formula (`finprod` form) for Boolean intervals above a mirrored
permutation `π : mirroredSubgroup n` in `mirroredTypeCCoxeterSystem n`. -/
theorem natCard_isBooleanRightWeakInterval_mirroredTypeC_finprod (n : ℕ)
    (π : mirroredSubgroup n) :
    let cs := mirroredTypeCCoxeterSystem n
    Nat.card {w : mirroredSubgroup n // IsBooleanRightWeakInterval cs π w} =
      ∏ᶠ c : ((CoxeterMatrix.B n).graph.induce
          {s : Fin n | s ∉ rightDescentSet cs π}).ConnectedComponent,
        Nat.fib (Nat.card c + 2) :=
  natCard_isBooleanRightWeakInterval_coxeterMatrixB_finprod n (mirroredTypeCCoxeterSystem n) π

/-- Local Fibonacci product formula (`Finset.prod` form) for Boolean intervals above a mirrored
permutation `π : mirroredSubgroup n` in `mirroredTypeCCoxeterSystem n`. -/
theorem natCard_isBooleanRightWeakInterval_mirroredTypeC (n : ℕ) (π : mirroredSubgroup n)
    [Fintype ((CoxeterMatrix.B n).graph.induce
      {s : Fin n | s ∉ rightDescentSet (mirroredTypeCCoxeterSystem n) π}).ConnectedComponent] :
    let cs := mirroredTypeCCoxeterSystem n
    Nat.card {w : mirroredSubgroup n // IsBooleanRightWeakInterval cs π w} =
      ∏ c : ((CoxeterMatrix.B n).graph.induce
          {s : Fin n | s ∉ rightDescentSet cs π}).ConnectedComponent,
        Nat.fib (Nat.card c + 2) := by
  intro cs; rw [natCard_isBooleanRightWeakInterval_mirroredTypeC_finprod n π,
    finprod_eq_prod_of_fintype]

/-- Order-qualified local Fibonacci product formula (`finprod` form) on
`mirroredTypeCCoxeterSystem n`. -/
theorem natCard_booleanRightWeakAbove_mirroredTypeC_finprod (n : ℕ) (π : mirroredSubgroup n) :
    let cs := mirroredTypeCCoxeterSystem n
    Nat.card {w : mirroredSubgroup n //
        cs.RightWeakLE π w ∧ IsBooleanRightWeakInterval cs π w} =
      ∏ᶠ c : ((CoxeterMatrix.B n).graph.induce
          {s : Fin n | s ∉ rightDescentSet cs π}).ConnectedComponent,
        Nat.fib (Nat.card c + 2) := by
  intro cs; rw [natCard_booleanRightWeakAbove_eq cs π,
    ← natCard_isBooleanRightWeakInterval_above_eq cs π,
    natCard_isBooleanRightWeakInterval_mirroredTypeC_finprod n π]

/-- Order-qualified local Fibonacci product formula (`Finset.prod` form) on
`mirroredTypeCCoxeterSystem n`. -/
theorem natCard_booleanRightWeakAbove_mirroredTypeC (n : ℕ) (π : mirroredSubgroup n)
    [Fintype ((CoxeterMatrix.B n).graph.induce
      {s : Fin n | s ∉ rightDescentSet (mirroredTypeCCoxeterSystem n) π}).ConnectedComponent] :
    let cs := mirroredTypeCCoxeterSystem n
    Nat.card {w : mirroredSubgroup n //
        cs.RightWeakLE π w ∧ IsBooleanRightWeakInterval cs π w} =
      ∏ c : ((CoxeterMatrix.B n).graph.induce
          {s : Fin n | s ∉ rightDescentSet cs π}).ConnectedComponent,
        Nat.fib (Nat.card c + 2) := by
  intro cs; rw [natCard_booleanRightWeakAbove_mirroredTypeC_finprod n π, finprod_eq_prod_of_fintype]

/-- Local Fibonacci product formula (`finprod` form) for Boolean intervals above a signed
permutation `w : SignedPerm n` in `SignedPerm.coxeterSystem n`. -/
theorem natCard_isBooleanRightWeakInterval_typeCSignedPerm_finprod (n : ℕ) (w : SignedPerm n) :
    let cs := SignedPerm.coxeterSystem n
    Nat.card {u : SignedPerm n // IsBooleanRightWeakInterval cs w u} =
      ∏ᶠ c : ((CoxeterMatrix.B n).graph.induce
          {s : Fin n | s ∉ rightDescentSet cs w}).ConnectedComponent,
        Nat.fib (Nat.card c + 2) :=
  natCard_isBooleanRightWeakInterval_coxeterMatrixB_finprod n (SignedPerm.coxeterSystem n) w

/-- Local Fibonacci product formula (`Finset.prod` form) for Boolean intervals above a signed
permutation `w : SignedPerm n` in `SignedPerm.coxeterSystem n`. -/
theorem natCard_isBooleanRightWeakInterval_typeCSignedPerm (n : ℕ) (w : SignedPerm n)
    [Fintype ((CoxeterMatrix.B n).graph.induce
      {s : Fin n | s ∉ rightDescentSet (SignedPerm.coxeterSystem n) w}).ConnectedComponent] :
    let cs := SignedPerm.coxeterSystem n
    Nat.card {u : SignedPerm n // IsBooleanRightWeakInterval cs w u} =
      ∏ c : ((CoxeterMatrix.B n).graph.induce
          {s : Fin n | s ∉ rightDescentSet cs w}).ConnectedComponent,
        Nat.fib (Nat.card c + 2) := by
  intro cs; rw [natCard_isBooleanRightWeakInterval_typeCSignedPerm_finprod n w,
    finprod_eq_prod_of_fintype]

/-- Order-qualified local Fibonacci product formula (`finprod` form) on
`SignedPerm.coxeterSystem n`. -/
theorem natCard_booleanRightWeakAbove_typeCSignedPerm_finprod (n : ℕ) (w : SignedPerm n) :
    let cs := SignedPerm.coxeterSystem n
    Nat.card {u : SignedPerm n //
        cs.RightWeakLE w u ∧ IsBooleanRightWeakInterval cs w u} =
      ∏ᶠ c : ((CoxeterMatrix.B n).graph.induce
          {s : Fin n | s ∉ rightDescentSet cs w}).ConnectedComponent,
        Nat.fib (Nat.card c + 2) := by
  intro cs; rw [natCard_booleanRightWeakAbove_eq cs w,
    ← natCard_isBooleanRightWeakInterval_above_eq cs w,
    natCard_isBooleanRightWeakInterval_typeCSignedPerm_finprod n w]

/-- Order-qualified local Fibonacci product formula (`Finset.prod` form) on
`SignedPerm.coxeterSystem n`. -/
theorem natCard_booleanRightWeakAbove_typeCSignedPerm (n : ℕ) (w : SignedPerm n)
    [Fintype ((CoxeterMatrix.B n).graph.induce
      {s : Fin n | s ∉ rightDescentSet (SignedPerm.coxeterSystem n) w}).ConnectedComponent] :
    let cs := SignedPerm.coxeterSystem n
    Nat.card {u : SignedPerm n //
        cs.RightWeakLE w u ∧ IsBooleanRightWeakInterval cs w u} =
      ∏ c : ((CoxeterMatrix.B n).graph.induce
          {s : Fin n | s ∉ rightDescentSet cs w}).ConnectedComponent,
        Nat.fib (Nat.card c + 2) := by
  intro cs; rw [natCard_booleanRightWeakAbove_typeCSignedPerm_finprod n w,
    finprod_eq_prod_of_fintype]

end TypeCLocal

section TypeCGlobalAndEGF

/-- Number `f_C(n, k)` of Boolean intervals of rank `k` in the right weak order of type `C_n`. -/
noncomputable def typeCRankCount (n k : ℕ) : ℕ :=
  Nat.card {p : SignedPerm n × SignedPerm n //
    IsBooleanRightWeakIntervalOfRank (SignedPerm.coxeterSystem n) k p.1 p.2}

/-- Definitional unfolding of `typeCRankCount`. -/
theorem typeCRankCount_def (n k : ℕ) :
    typeCRankCount n k =
      Nat.card {p : SignedPerm n × SignedPerm n //
        IsBooleanRightWeakIntervalOfRank (SignedPerm.coxeterSystem n) k p.1 p.2} := by rfl

/-- Total number `f_C(n)` of Boolean intervals (of all ranks) in the right weak order of type
`C_n`. -/
noncomputable def typeCTotalCount (n : ℕ) : ℕ :=
  Nat.card {p : SignedPerm n × SignedPerm n //
    IsBooleanRightWeakInterval (SignedPerm.coxeterSystem n) p.1 p.2}

/-- Definitional unfolding of `typeCTotalCount`. -/
theorem typeCTotalCount_def (n : ℕ) :
    typeCTotalCount n =
      Nat.card {p : SignedPerm n × SignedPerm n //
        IsBooleanRightWeakInterval (SignedPerm.coxeterSystem n) p.1 p.2} := by rfl

/-- Transport bijection identifying rank-`k` Boolean intervals on `SignedPerm.coxeterSystem n` and
on `mirroredTypeCCoxeterSystem n`. -/
theorem typeCRankCount_eq_mirroredTypeC (n k : ℕ) :
    typeCRankCount n k =
      Nat.card {p : mirroredSubgroup n × mirroredSubgroup n //
        IsBooleanRightWeakIntervalOfRank (mirroredTypeCCoxeterSystem n) k p.1 p.2} := by
  let e := signedPermToMirroredMulEquiv n
  refine Nat.card_congr ((Equiv.prodCongr e.toEquiv e.toEquiv).subtypeEquiv fun p ↦ ?_)
  rw [mirroredTypeCCoxeterSystem_def]
  exact (isBooleanRightWeakIntervalOfRank_map_iff (SignedPerm.coxeterSystem n) e).symm

/-- Transport bijection identifying total Boolean intervals on `SignedPerm.coxeterSystem n` and on
`mirroredTypeCCoxeterSystem n`. -/
theorem typeCTotalCount_eq_mirroredTypeC (n : ℕ) :
    typeCTotalCount n =
      Nat.card {p : mirroredSubgroup n × mirroredSubgroup n //
        IsBooleanRightWeakInterval (mirroredTypeCCoxeterSystem n) p.1 p.2} := by
  let e := signedPermToMirroredMulEquiv n
  refine Nat.card_congr ((Equiv.prodCongr e.toEquiv e.toEquiv).subtypeEquiv fun p ↦ ?_)
  rw [mirroredTypeCCoxeterSystem_def]
  exact (isBooleanRightWeakInterval_map_iff (SignedPerm.coxeterSystem n) e).symm

/-- Global rank-`k` Boolean interval count in type `C_n` (`SignedPerm.coxeterSystem n`):
`2 ^ (n - k) * n! * (n + 1 - k).choose k`, valid unconditionally for all `n, k : ℕ`. -/
theorem natCard_booleanRightWeakIntervalOfRank_typeCSignedPerm (n k : ℕ) :
    Nat.card {p : SignedPerm n × SignedPerm n //
        IsBooleanRightWeakIntervalOfRank (SignedPerm.coxeterSystem n) k p.1 p.2} =
      2 ^ (n - k) * n.factorial * (n + 1 - k).choose k := by
  have hmul := natCard_booleanRightWeakIntervalOfRank_mul_two_pow (SignedPerm.coxeterSystem n) k
  rw [← indepCardOfSize_def, coxeterGraphB_eq_pathGraph, indepCardOfSize_pathGraph,
    Nat.card_eq_fintype_card (α := SignedPerm n), SignedPerm.card_eq] at hmul
  rcases le_or_gt k n with hkn | hnk
  · have hpow : 2 ^ n = 2 ^ (n - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [hpow] at hmul
    refine Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ k) ?_
    rw [hmul]; ring
  · have hchoose : (n + 1 - k).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hchoose, zero_mul] at hmul
    rw [hchoose, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_right (by positivity)

/-- Closed-form evaluation of `typeCRankCount n k` for all `n, k : ℕ`. -/
theorem typeCRankCount_eq (n k : ℕ) :
    typeCRankCount n k = 2 ^ (n - k) * n.factorial * (n + 1 - k).choose k :=
  natCard_booleanRightWeakIntervalOfRank_typeCSignedPerm n k

/-- Global rank-`k` Boolean interval count in type `C_n` on `mirroredTypeCCoxeterSystem n`:
`2 ^ (n - k) * n! * (n + 1 - k).choose k` for all `n, k : ℕ`. -/
theorem natCard_booleanRightWeakIntervalOfRank_mirroredTypeC (n k : ℕ) :
    Nat.card {p : mirroredSubgroup n × mirroredSubgroup n //
        IsBooleanRightWeakIntervalOfRank (mirroredTypeCCoxeterSystem n) k p.1 p.2} =
      2 ^ (n - k) * n.factorial * (n + 1 - k).choose k := by
  rw [← typeCRankCount_eq_mirroredTypeC, typeCRankCount_eq]

/-- Rank decomposition of total Boolean intervals in type `C_n`:
`typeCTotalCount n = ∑ k ∈ Finset.range (n + 1), typeCRankCount n k`. -/
theorem typeCTotalCount_eq_sum_typeCRankCount (n : ℕ) :
    typeCTotalCount n = ∑ k ∈ Finset.range (n + 1), typeCRankCount n k := by
  classical
  let cs := SignedPerm.coxeterSystem n
  have hle_n : ∀ {k : ℕ} {p : SignedPerm n × SignedPerm n},
      IsBooleanRightWeakIntervalOfRank cs k p.1 p.2 → k ≤ n := fun hk ↦ by
    obtain ⟨_, J, _, rfl, -⟩ := (isBooleanRightWeakIntervalOfRank_iff_exists_indepProd cs).mp hk
    simpa using Finset.card_le_univ J
  let A : Finset (SignedPerm n × SignedPerm n) :=
    Finset.univ.filter fun p ↦ IsBooleanRightWeakInterval cs p.1 p.2
  have hmemA : ∀ p : SignedPerm n × SignedPerm n,
      p ∈ A ↔ IsBooleanRightWeakInterval cs p.1 p.2 := fun p ↦ by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
  have htot : typeCTotalCount n = A.card := by
    rw [typeCTotalCount_def,
      Nat.card_congr (Equiv.subtypeEquivRight fun p ↦ (hmemA p).symm),
      Nat.card_eq_fintype_card, Fintype.card_coe]
  have hpart : A.card =
      ∑ k ∈ Finset.range (n + 1),
        (A.filter fun p ↦ cs.length p.2 - cs.length p.1 = k).card := by
    symm
    refine (Finset.sum_card_fiberwise_eq_card_filter A (Finset.range (n + 1))
      (fun p ↦ cs.length p.2 - cs.length p.1)).trans (congrArg Finset.card ?_)
    ext p
    simp only [Finset.mem_filter, hmemA, Finset.mem_range, Nat.lt_succ_iff, and_iff_left_iff_imp]
    intro hp
    obtain ⟨k, hk⟩ := (isBooleanRightWeakInterval_iff cs).mp hp
    rw [hk.length_sub_eq]; exact hle_n hk
  rw [htot, hpart]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmemAk : ∀ p : SignedPerm n × SignedPerm n,
      IsBooleanRightWeakIntervalOfRank cs k p.1 p.2 ↔
        p ∈ A.filter fun p ↦ cs.length p.2 - cs.length p.1 = k := fun p ↦ by
    rw [isBooleanRightWeakIntervalOfRank_iff cs, Finset.mem_filter, hmemA]
  rw [typeCRankCount_def, Nat.card_congr (Equiv.subtypeEquivRight hmemAk),
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Exact `ℕ` evaluation `typeCRankCount n 1 = n * 2 ^ (n - 1) * n.factorial` for all `n : ℕ`. -/
theorem typeCRankCount_one (n : ℕ) :
    typeCRankCount n 1 = n * 2 ^ (n - 1) * n.factorial := by
  rcases n with _ | m
  · simp [typeCRankCount_eq]
  · rw [typeCRankCount_eq]; simp only [Nat.add_sub_cancel, Nat.choose_one_right]; ring

/-- Rational evaluation `(typeCRankCount n 1 : ℚ) = ((n : ℚ) / 2) * 2 ^ n * n.factorial` for all
`n : ℕ`. -/
theorem ratCast_typeCRankCount_one (n : ℕ) :
    (typeCRankCount n 1 : ℚ) = ((n : ℚ) / 2) * 2 ^ n * n.factorial := by
  rw [typeCRankCount_one]
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]; push_cast; ring

/-- Number of cover edges in the right weak order of `SignedPerm.coxeterSystem n` (`ℕ` form):
`n * 2 ^ (n - 1) * n.factorial` for all `n : ℕ`. -/
theorem natCard_covBy_typeCSignedPerm (n : ℕ) :
    Nat.card {p : SignedPerm n × SignedPerm n //
        CovBy (RightWeak.ofElem (cs := SignedPerm.coxeterSystem n) p.1) (RightWeak.ofElem p.2)} =
      n * 2 ^ (n - 1) * n.factorial := by
  rw [← Nat.card_congr (booleanRightWeakIntervalOfRankOneEquivCovBy (SignedPerm.coxeterSystem n)),
    ← typeCRankCount_def, typeCRankCount_one]

/-- Division form `n * (2 ^ n * n.factorial) / 2` for the number of cover edges in the right weak
order of `SignedPerm.coxeterSystem n`, valid for all `n : ℕ`. -/
theorem natCard_covBy_typeCSignedPerm_div (n : ℕ) :
    Nat.card {p : SignedPerm n × SignedPerm n //
        CovBy (RightWeak.ofElem (cs := SignedPerm.coxeterSystem n) p.1) (RightWeak.ofElem p.2)} =
      n * (2 ^ n * n.factorial) / 2 := by
  rw [natCard_covBy_typeCSignedPerm]
  rcases n with _ | m
  · simp
  · have h : (m + 1) * (2 ^ (m + 1) * (m + 1).factorial) =
        (m + 1) * 2 ^ m * (m + 1).factorial * 2 := by rw [pow_succ]; ring
    rw [Nat.add_sub_cancel, h, Nat.mul_div_cancel _ (by decide)]

/-- Rational formula `((n : ℚ) / 2) * 2 ^ n * n!` for the number of cover edges in the right weak
order of `SignedPerm.coxeterSystem n`, valid unconditionally for all `n : ℕ`. -/
theorem ratCast_natCard_covBy_typeCSignedPerm (n : ℕ) :
    (Nat.card {p : SignedPerm n × SignedPerm n //
        CovBy (RightWeak.ofElem (cs := SignedPerm.coxeterSystem n) p.1)
          (RightWeak.ofElem p.2)} : ℚ) =
      ((n : ℚ) / 2) * 2 ^ n * n.factorial := by
  rw [← Nat.card_congr (booleanRightWeakIntervalOfRankOneEquivCovBy (SignedPerm.coxeterSystem n)),
    ← typeCRankCount_def, ratCast_typeCRankCount_one]

/-- Number of cover edges in the right weak order of `mirroredTypeCCoxeterSystem n` (`ℕ` form). -/
theorem natCard_covBy_mirroredTypeC (n : ℕ) :
    Nat.card {p : mirroredSubgroup n × mirroredSubgroup n //
        CovBy (RightWeak.ofElem (cs := mirroredTypeCCoxeterSystem n) p.1)
          (RightWeak.ofElem p.2)} =
      n * 2 ^ (n - 1) * n.factorial := by
  rw [← Nat.card_congr (booleanRightWeakIntervalOfRankOneEquivCovBy (mirroredTypeCCoxeterSystem n)),
    ← typeCRankCount_eq_mirroredTypeC, typeCRankCount_one]

/-- Rational formula `((n : ℚ) / 2) * 2 ^ n * n!` for the number of cover edges in the right weak
order of `mirroredTypeCCoxeterSystem n`. -/
theorem ratCast_natCard_covBy_mirroredTypeC (n : ℕ) :
    (Nat.card {p : mirroredSubgroup n × mirroredSubgroup n //
        CovBy (RightWeak.ofElem (cs := mirroredTypeCCoxeterSystem n) p.1)
          (RightWeak.ofElem p.2)} : ℚ) =
      ((n : ℚ) / 2) * 2 ^ n * n.factorial := by
  rw [← Nat.card_congr (booleanRightWeakIntervalOfRankOneEquivCovBy (mirroredTypeCCoxeterSystem n)),
    ← typeCRankCount_eq_mirroredTypeC, ratCast_typeCRankCount_one]

/-- Benchmark values `0, 0, 12, 288` for the number of rank-`2` Boolean intervals in `C_n` for
`n = 1, 2, 3, 4`. -/
theorem typeCRankCount_two_benchmarks :
    typeCRankCount 1 2 = 0 ∧ typeCRankCount 2 2 = 0 ∧
      typeCRankCount 3 2 = 12 ∧ typeCRankCount 4 2 = 288 := by
  simp only [typeCRankCount_eq]; decide

private lemma typeCScaledCoeff_step (n k : ℕ) :
    2 ^ (n + 2 - (k + 1)) * (n + 3 - (k + 1)).choose (k + 1) =
      2 * (2 ^ (n + 1 - (k + 1)) * (n + 2 - (k + 1)).choose (k + 1)) +
        2 * (2 ^ (n - k) * (n + 1 - k).choose k) := by
  rcases le_or_gt k n with hkn | hnk
  · have h1 : n + 2 - (k + 1) = n + 1 - k := by omega
    have h2 : n + 3 - (k + 1) = (n + 1 - k) + 1 := by omega
    have h3 : n + 1 - (k + 1) = n - k := by omega
    have hpow : n + 1 - k = (n - k) + 1 := by omega
    rw [h1, h2, h3, Nat.choose_succ_succ']
    nth_rw 1 [hpow]
    rw [pow_succ]; ring
  · have hc1 : (n + 3 - (k + 1)).choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hc2 : (n + 2 - (k + 1)).choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hc3 : (n + 1 - k).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hc1, hc2, hc3]; simp

/-- Two-step recurrence for `typeCRankCount` starting at `n + 2`:
`typeCRankCount (n + 2) (k + 1) = 2 * (n + 2) * typeCRankCount (n + 1) (k + 1) +
  2 * (n + 2) * (n + 1) * typeCRankCount n k` for all `n, k : ℕ`. -/
theorem typeCRankCount_recurrence_add_two (n k : ℕ) :
    typeCRankCount (n + 2) (k + 1) =
      2 * (n + 2) * typeCRankCount (n + 1) (k + 1) +
        2 * (n + 2) * (n + 1) * typeCRankCount n k := by
  simp only [typeCRankCount_eq]
  calc 2 ^ (n + 2 - (k + 1)) * (n + 2).factorial * (n + 2 + 1 - (k + 1)).choose (k + 1)
      = (2 ^ (n + 2 - (k + 1)) * (n + 3 - (k + 1)).choose (k + 1)) *
          ((n + 2) * (n + 1).factorial) := by rw [Nat.factorial_succ (n + 1)]; ring
    _ = (2 * (2 ^ (n + 1 - (k + 1)) * (n + 2 - (k + 1)).choose (k + 1)) +
          2 * (2 ^ (n - k) * (n + 1 - k).choose k)) *
          ((n + 2) * (n + 1).factorial) := by rw [typeCScaledCoeff_step n k]
    _ = 2 * (n + 2) *
          (2 ^ (n + 1 - (k + 1)) * (n + 1).factorial * (n + 1 + 1 - (k + 1)).choose (k + 1)) +
        2 * (n + 2) * (n + 1) * (2 ^ (n - k) * n.factorial * (n + 1 - k).choose k) := by
        rw [Nat.factorial_succ n]; ring

/-- Two-step recurrence for `typeCRankCount` at `n + 3` (`n ≥ 0`, i.e. rank index `n + 3 ≥ 3`):
`typeCRankCount (n + 3) (k + 1) = 2 * (n + 3) * typeCRankCount (n + 2) (k + 1) +
  2 * (n + 3) * (n + 2) * typeCRankCount (n + 1) k`. -/
theorem typeCRankCount_recurrence (n k : ℕ) :
    typeCRankCount (n + 3) (k + 1) =
      2 * (n + 3) * typeCRankCount (n + 2) (k + 1) +
        2 * (n + 3) * (n + 2) * typeCRankCount (n + 1) k :=
  typeCRankCount_recurrence_add_two (n + 1) k

/-- Bivariate exponential generating function
`∑_{n ≥ 0, k ≥ 0} f_C(n, k) q^k x^n / n!` in `MvPowerSeries (Fin 2) ℚ`, with `X 0` representing
`x` and `X 1` representing `q`. -/
noncomputable def typeCRankEGF : MvPowerSeries (Fin 2) ℚ :=
  fun m ↦ (typeCRankCount (m 0) (m 1) : ℚ) / ((m 0).factorial : ℚ)

/-- Definitional unfolding of `typeCRankEGF`. -/
theorem typeCRankEGF_def (m : Fin 2 →₀ ℕ) :
    typeCRankEGF m = (typeCRankCount (m 0) (m 1) : ℚ) / ((m 0).factorial : ℚ) := by rfl

private lemma coeff_typeCRankEGF (m : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff m typeCRankEGF =
      ((2 ^ (m 0 - m 1) * (m 0 + 1 - m 1).choose (m 1) : ℕ) : ℚ) := by
  change (typeCRankCount (m 0) (m 1) : ℚ) / ((m 0).factorial : ℚ) = _
  rw [typeCRankCount_eq]
  have hfac : ((m 0).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast; field_simp [hfac]

/-- Rational closed form of the bivariate exponential generating function `typeCRankEGF`:
`((2 + q) * x + 2 * q * x ^ 2) / (1 - 2 * x - 2 * q * x ^ 2) + 1`. -/
theorem typeCRankEGF_eq :
    typeCRankEGF =
      ((2 + MvPowerSeries.X 1) * MvPowerSeries.X 0 +
          2 * MvPowerSeries.X 1 * MvPowerSeries.X 0 ^ 2) *
        (1 - 2 * MvPowerSeries.X 0 - 2 * MvPowerSeries.X 1 * MvPowerSeries.X 0 ^ 2)⁻¹ + 1 := by
  set x : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  set q : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  set D : MvPowerSeries (Fin 2) ℚ := 1 - 2 * x - 2 * q * x ^ 2
  have hD : MvPowerSeries.constantCoeff D ≠ 0 := by simp [D, x, q]
  have hrhs : ((2 + q) * x + 2 * q * x ^ 2) * D⁻¹ + 1 = (1 + q * x) * D⁻¹ := by
    have hinv := MvPowerSeries.mul_inv_cancel D hD
    calc ((2 + q) * x + 2 * q * x ^ 2) * D⁻¹ + 1
        = ((2 + q) * x + 2 * q * x ^ 2) * D⁻¹ + D * D⁻¹ := by rw [hinv]
      _ = (((2 + q) * x + 2 * q * x ^ 2) + D) * D⁻¹ := (add_mul _ _ _).symm
      _ = (1 + q * x) * D⁻¹ := by congr 1; simp only [D]; ring
  rw [hrhs, MvPowerSeries.eq_mul_inv_iff_mul_eq hD]
  have h2 : (2 : MvPowerSeries (Fin 2) ℚ) = MvPowerSeries.monomial 0 (2 : ℚ) := by
    rw [MvPowerSeries.monomial_zero_eq_C_apply, map_ofNat]
  have h2x : 2 * x = MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) 1) (2 : ℚ) := by
    rw [h2, show x = MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) 1) 1 from rfl,
      MvPowerSeries.monomial_mul_monomial, zero_add, mul_one]
  have h2qx2 : 2 * q * x ^ 2 =
      MvPowerSeries.monomial (Finsupp.single (1 : Fin 2) 1 + Finsupp.single (0 : Fin 2) 2)
        (2 : ℚ) := by
    rw [h2, show q = MvPowerSeries.monomial (Finsupp.single (1 : Fin 2) 1) 1 from rfl,
      MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial,
      MvPowerSeries.monomial_mul_monomial, zero_add, mul_one, mul_one]
  have hqx : q * x =
      MvPowerSeries.monomial (Finsupp.single (1 : Fin 2) 1 + Finsupp.single (0 : Fin 2) 1)
        (1 : ℚ) := by
    rw [show q = MvPowerSeries.monomial (Finsupp.single (1 : Fin 2) 1) 1 from rfl,
      show x = MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) 1) 1 from rfl,
      MvPowerSeries.monomial_mul_monomial, mul_one]
  ext m
  simp only [D, sub_eq_add_neg, mul_add, mul_neg, map_add, map_neg, mul_one, h2x, h2qx2, hqx,
    MvPowerSeries.coeff_mul_monomial, MvPowerSeries.coeff_one, MvPowerSeries.coeff_monomial,
    coeff_typeCRankEGF, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
    show Finsupp.single (0 : Fin 2) 1 1 = 0 by simp,
    show Finsupp.single (1 : Fin 2) 1 0 = 0 by simp,
    show Finsupp.single (0 : Fin 2) 2 1 = 0 by simp]
  have hm_zero : m = 0 ↔ m 0 = 0 ∧ m 1 = 0 :=
    ⟨fun h ↦ by subst h; simp, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩
  have hm_11 : m = Finsupp.single (1 : Fin 2) 1 + Finsupp.single (0 : Fin 2) 1 ↔
      m 0 = 1 ∧ m 1 = 1 :=
    ⟨fun h ↦ by subst h; simp,
      fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> [simpa using h0; simpa using h1]⟩
  have hle_1 : Finsupp.single (0 : Fin 2) 1 ≤ m ↔ 1 ≤ m 0 := by
    rw [Finsupp.le_def]; exact ⟨fun h ↦ by simpa using h 0, fun h i ↦ by fin_cases i <;> simp [h]⟩
  have hle_2 : Finsupp.single (1 : Fin 2) 1 + Finsupp.single (0 : Fin 2) 2 ≤ m ↔
      2 ≤ m 0 ∧ 1 ≤ m 1 := by
    rw [Finsupp.le_def]
    exact ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩,
      fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> [simpa using h0; simpa using h1]⟩
  simp only [hm_zero, hm_11, hle_1, hle_2, zero_add, add_zero, Nat.sub_zero]
  rcases hm0 : m 0 with _ | _ | n0
  · rcases hm1 : m 1 with _ | k0 <;> simp
  · rcases hm1 : m 1 with _ | _ | k0 <;> [norm_num; norm_num; simp]
  · rcases hm1 : m 1 with _ | k0
    · simp only [show 1 ≤ n0 + 2 by omega, show ¬ (2 ≤ n0 + 2 ∧ 1 ≤ 0) by omega,
        show ¬ (n0 + 2 = 0) by omega, show ¬ (n0 + 2 = 1 ∧ (0 : ℕ) = 1) by omega,
        false_and, ↓reduceIte, Nat.sub_zero, Nat.add_sub_cancel, Nat.choose_zero_right, mul_one,
        pow_succ (2 : ℕ) (n0 + 1), add_zero]
      push_cast; ring
    · simp only [show 1 ≤ n0 + 2 by omega, show 2 ≤ n0 + 2 ∧ 1 ≤ k0 + 1 from ⟨by omega, by omega⟩,
        show ¬ (n0 + 2 = 0 ∧ k0 + 1 = 0) by omega, show ¬ (n0 + 2 = 1 ∧ k0 + 1 = 1) by omega,
        and_self, ↓reduceIte, add_zero, Nat.add_sub_cancel, show n0 + 2 - 2 = n0 by omega]
      have hstep : ((2 ^ (n0 + 2 - (k0 + 1)) * (n0 + 2 + 1 - (k0 + 1)).choose (k0 + 1) : ℕ) : ℚ) =
          2 * ((2 ^ (n0 + 1 - (k0 + 1)) * (n0 + 1 + 1 - (k0 + 1)).choose (k0 + 1) : ℕ) : ℚ) +
          2 * ((2 ^ (n0 - k0) * (n0 + 1 - k0).choose k0 : ℕ) : ℚ) := by
        exact_mod_cast typeCScaledCoeff_step n0 k0
      rw [hstep]; ring

/-- Two-step recurrence for the total Boolean interval count `typeCTotalCount`:
`typeCTotalCount (n + 2) = 2 * (n + 2) * typeCTotalCount (n + 1) +
  2 * (n + 2) * (n + 1) * typeCTotalCount n` for all `n : ℕ`. -/
theorem typeCTotalCount_recurrence (n : ℕ) :
    typeCTotalCount (n + 2) =
      2 * (n + 2) * typeCTotalCount (n + 1) + 2 * (n + 2) * (n + 1) * typeCTotalCount n := by
  have hzero : ∀ m : ℕ, typeCRankCount m (m + 1) = 0 := fun m ↦ by
    rw [typeCRankCount_eq, show m + 1 - (m + 1) = 0 by omega,
      Nat.choose_eq_zero_of_lt (Nat.succ_pos m), mul_zero]
  rw [typeCTotalCount_eq_sum_typeCRankCount (n + 2), Finset.sum_range_succ']
  have hsum_rec : ∑ k ∈ Finset.range (n + 2), typeCRankCount (n + 2) (k + 1) =
      2 * (n + 2) * ∑ k ∈ Finset.range (n + 2), typeCRankCount (n + 1) (k + 1) +
        2 * (n + 2) * (n + 1) * ∑ k ∈ Finset.range (n + 2), typeCRankCount n k := by
    simp only [typeCRankCount_recurrence_add_two, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 : typeCRankCount (n + 2) 0 = 2 * (n + 2) * typeCRankCount (n + 1) 0 := by
    simp only [typeCRankCount_eq, Nat.sub_zero, Nat.choose_zero_right, mul_one,
      Nat.factorial_succ (n + 1), pow_succ (2 : ℕ) (n + 1)]; ring
  have htrim1 : ∑ k ∈ Finset.range (n + 2), typeCRankCount (n + 1) (k + 1) =
      ∑ k ∈ Finset.range (n + 1), typeCRankCount (n + 1) (k + 1) := by
    rw [Finset.sum_range_succ, hzero (n + 1), add_zero]
  have htrim2 : ∑ k ∈ Finset.range (n + 2), typeCRankCount n k = typeCTotalCount n := by
    rw [Finset.sum_range_succ, hzero n, add_zero, typeCTotalCount_eq_sum_typeCRankCount]
  have hmerge1 : typeCRankCount (n + 1) 0 +
      ∑ k ∈ Finset.range (n + 1), typeCRankCount (n + 1) (k + 1) = typeCTotalCount (n + 1) := by
    rw [add_comm, ← Finset.sum_range_succ', typeCTotalCount_eq_sum_typeCRankCount]
  rw [hsum_rec, h0, htrim1, htrim2, ← hmerge1]; ring

/-- Univariate exponential generating function `∑_{n ≥ 0} f_C(n) x^n / n!` in `PowerSeries ℚ`. -/
noncomputable def typeCTotalEGF : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (typeCTotalCount n : ℚ) / (n.factorial : ℚ)

/-- Definitional unfolding of `typeCTotalEGF`. -/
theorem typeCTotalEGF_def :
    typeCTotalEGF = PowerSeries.mk fun n ↦ (typeCTotalCount n : ℚ) / (n.factorial : ℚ) := by rfl

/-- Rational closed form of the univariate exponential generating function `typeCTotalEGF`:
`(3 * X + 2 * X ^ 2) * (1 - 2 * X - 2 * X ^ 2)⁻¹ + 1`. -/
theorem typeCTotalEGF_eq :
    typeCTotalEGF =
      (3 * PowerSeries.X + 2 * PowerSeries.X ^ 2) *
        (1 - 2 * PowerSeries.X - 2 * PowerSeries.X ^ 2)⁻¹ + 1 := by
  set D : PowerSeries ℚ := 1 - 2 * PowerSeries.X - 2 * PowerSeries.X ^ 2
  have hD : PowerSeries.constantCoeff D ≠ 0 := by simp [D]
  have hrhs : (3 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * D⁻¹ + 1 =
      (1 + PowerSeries.X) * D⁻¹ := by
    have hinv := PowerSeries.mul_inv_cancel D hD
    calc (3 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * D⁻¹ + 1
        = (3 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * D⁻¹ + D * D⁻¹ := by rw [hinv]
      _ = ((3 * PowerSeries.X + 2 * PowerSeries.X ^ 2) + D) * D⁻¹ := (add_mul _ _ _).symm
      _ = (1 + PowerSeries.X) * D⁻¹ := by congr 1; simp only [D]; ring
  rw [hrhs, PowerSeries.eq_mul_inv_iff_mul_eq hD]
  have hc0 : typeCTotalCount 0 = 1 := by
    simp [typeCTotalCount_eq_sum_typeCRankCount, typeCRankCount_eq]
  have hc1 : typeCTotalCount 1 = 3 := by
    simp [typeCTotalCount_eq_sum_typeCRankCount, Finset.sum_range_succ, typeCRankCount_eq]
  ext m
  have hmul_eq : typeCTotalEGF * D =
      typeCTotalEGF - PowerSeries.C 2 * (typeCTotalEGF * PowerSeries.X) -
        PowerSeries.C 2 * (typeCTotalEGF * PowerSeries.X * PowerSeries.X) := by
    simp only [D, map_ofNat]; ring
  rw [hmul_eq]
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one, PowerSeries.coeff_X]
  rcases m with _ | _ | n
  · simp [typeCTotalEGF_def, hc0]
  · rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_mul_X]
    simp [typeCTotalEGF_def, hc0, hc1]; norm_num
  · rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_mul_X]
    simp only [typeCTotalEGF_def, PowerSeries.coeff_mk,
      show ¬ (n + 2 = 0) by omega, show ¬ (n + 2 = 1) by omega, ↓reduceIte, add_zero]
    have hrec : (typeCTotalCount (n + 2) : ℚ) =
        2 * (n + 2 : ℚ) * (typeCTotalCount (n + 1) : ℚ) +
          2 * (n + 2 : ℚ) * (n + 1 : ℚ) * (typeCTotalCount n : ℚ) := by
      exact_mod_cast typeCTotalCount_recurrence n
    have hf2 : ((n + 2).factorial : ℚ) = (n + 2 : ℚ) * ((n + 1 : ℚ) * (n.factorial : ℚ)) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hf1 : ((n + 1).factorial : ℚ) = (n + 1 : ℚ) * (n.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hrec, hf2, hf1]
    field_simp [hfn, (by positivity : (n + 1 : ℚ) ≠ 0), (by positivity : (n + 2 : ℚ) ≠ 0)]; ring

end TypeCGlobalAndEGF

end Papers.arxiv_2403_07989
