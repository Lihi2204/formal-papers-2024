module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyu Luo, Yi Zhou, Zhengren Wang, Mingyu
   Xiao, "A Faster Branching Algorithm for the Maximum $k$-Defective Clique Problem",
   arXiv:2407.16588, https://arxiv.org/abs/2407.16588. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2407_16588.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Branching Algorithm for the General $k$-Defective Clique Problem

This module formalizes Section 3.1 ("The Branching Algorithm") of Chunyu Luo, Yi Zhou, Zhengren
Wang, and Mingyu Xiao, *A Faster Branching Algorithm for the Maximum $k$-Defective Clique Problem*
(`arXiv:2407.16588`), tracking algorithmic running time via `Cslib.Algorithms.Lean.TimeM`.

## Main definitions

- `MaxCliqueSubroutine` and `bruteForceMaxClique`: exact maximum-clique subroutine interface with
  exponential time base $\gamma_c \ge 1$, unconditionally inhabited by a brute-force solver with
  $\gamma_c = 2$.
- `pickLarger` and `optCard`: option-valued maximum-size selector and cardinality helper.
- `branchingAux`, `branchingLiteral`, and `branching`: literal Algorithm 1
  (`alg: branch_framework`, `main.tex:378-410`) and its repaired version adding the $k$-defective
  set guard when $r(P) = 0$.

## Main results

- `branchingAux_sound` and `branchingAux_complete`: soundness and completeness invariants for
  Algorithm 1.
- `branching_correct`: exactness of repaired Algorithm 1 for every instance $I = (G, P, R)$.
- `branchingAux_time_le` and `branching_lemma`: Lemma 2 (`lemma:kdsEnum`, `main.tex:432-435`),
  proving the exact time bound
  $(|R| + 1)^{2k} (1 + C_{\mathrm{mc}} (|CN(P)| + 1)^p \gamma_c^{|CN(P)|})$.
- `literal_branching_counterexample`: 7-vertex counterexample showing literal Algorithm 1
  (`main.tex:390`) can output a set strictly larger than $\omega_k(I)$ when $r(P) = 0$ and
  $R \ne \emptyset$ because $P$ need not be a $k$-defective set.
-/

public section

open scoped Finset
open Cslib.Algorithms.Lean

namespace Papers.arxiv_2407_16588

section MaxCliqueSubroutine

/-- An exact maximum-clique subroutine with exponential time complexity
$O^*(\gamma_c^{|C|})$, i.e., time at most $C_{\mathrm{mc}} (|C| + 1)^p \gamma_c^{|C|}$ for
constants $\gamma_c \ge 1$, $C_{\mathrm{mc}} \ge 0$, and $p \in \mathbb{N}$. -/
structure MaxCliqueSubroutine.{u} where
  /-- Base $\gamma_c \ge 1$ of the exponential time complexity. -/
  gamma : ℝ
  /-- Proof that $\gamma_c \ge 1$. -/
  gamma_ge_one : 1 ≤ gamma
  /-- Constant factor in the running-time upper bound. -/
  const : ℝ
  /-- Nonnegativity of `const`. -/
  const_nonneg : 0 ≤ const
  /-- Polynomial degree in the running-time upper bound. -/
  polyDeg : ℕ
  /-- Computation of a maximum clique inside `G[C]`, tracking running time in `TimeM ℝ`. -/
  run : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Finset V → TimeM ℝ (Finset V)
  /-- Returned clique is a subset of `C`. -/
  subset : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V), (run G C).ret ⊆ C
  /-- Returned set is a clique in `G`. -/
  isClique : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V), G.IsClique ((run G C).ret : Set V)
  /-- Returned clique has maximum cardinality among all cliques contained in `C`. -/
  maximum : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C S : Finset V), S ⊆ C → G.IsClique (S : Set V) → S.card ≤ (run G C).ret.card
  /-- Running-time upper bound $C_{\mathrm{mc}} (|C| + 1)^p \gamma_c^{|C|}$. -/
  time_le : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V), (run G C).time ≤ const * ((C.card : ℝ) + 1) ^ polyDeg * gamma ^ C.card
  /-- Nonnegativity of the running time. -/
  time_nonneg : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V), 0 ≤ (run G C).time

/-- The cardinality of the clique returned by a `MaxCliqueSubroutine` on `C` equals
`(G.induce C).cliqueNum`. -/
theorem MaxCliqueSubroutine.ret_card_eq_cliqueNum.{u} (mc : MaxCliqueSubroutine.{u})
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) :
    (mc.run G C).ret.card = (G.induce (C : Set V)).cliqueNum := by
  apply le_antisymm
  · let f : {x // x ∈ (mc.run G C).ret} ↪ (C : Set V) :=
      ⟨fun x ↦ ⟨x.1, mc.subset G C x.2⟩, fun _ _ hxy ↦ Subtype.ext (Subtype.mk.inj hxy)⟩
    let K : Finset (C : Set V) := (mc.run G C).ret.attach.map f
    have hKcl : (G.induce (C : Set V)).IsClique (K : Set _) := by
      intro a ha b hb hab
      simp only [K, f, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
        true_and, Subtype.exists] at ha hb
      rcases ha with ⟨x, hx, rfl⟩
      rcases hb with ⟨y, hy, rfl⟩
      exact mc.isClique G C hx hy (fun h ↦ hab (Subtype.ext h))
    have hcard : K.card = (mc.run G C).ret.card := by simp [K]
    rw [← hcard]
    exact hKcl.card_le_cliqueNum
  · obtain ⟨K, hKmax⟩ := SimpleGraph.maximumClique_exists (G := G.induce (C : Set V))
    let S : Finset V := K.map ⟨Subtype.val, Subtype.val_injective⟩
    have hSC : S ⊆ C := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
      exact a.2
    have hScl : G.IsClique (S : Set V) := by
      intro x hx y hy hxy
      simp only [S, Finset.coe_map, Set.mem_image, Finset.mem_coe,
        Function.Embedding.coeFn_mk] at hx hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      exact hKmax.isClique ha hb (fun h ↦ hxy (congrArg Subtype.val h))
    have hcard : S.card = (G.induce (C : Set V)).cliqueNum := by
      simp [S, SimpleGraph.maximumClique_card_eq_cliqueNum K hKmax]
    rw [← hcard]
    exact mc.maximum G C S hSC hScl

/-- Unconditional concrete witness inhabiting `MaxCliqueSubroutine` via brute-force search over
`C.powerset`, with exponential base $\gamma_c = 2$, constant $1$, and polynomial degree $0$. -/
noncomputable def bruteForceMaxClique.{u} : MaxCliqueSubroutine.{u} where
  gamma := 2
  gamma_ge_one := by norm_num
  const := 1
  const_nonneg := by norm_num
  polyDeg := 0
  run := fun G _ C ↦
    let cliques := C.powerset.filter fun (S : Finset _) ↦ G.IsClique (S : Set _)
    have hne : cliques.Nonempty := ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.empty_mem_powerset C, by simp⟩⟩
    ⟨Classical.choose (Finset.exists_mem_eq_sup cliques hne Finset.card), (2 : ℝ) ^ C.card⟩
  subset := fun G _ C ↦ by
    let cliques := C.powerset.filter fun (S : Finset _) ↦ G.IsClique (S : Set _)
    have hne : cliques.Nonempty := ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.empty_mem_powerset C, by simp⟩⟩
    have hspec := Classical.choose_spec (Finset.exists_mem_eq_sup cliques hne Finset.card)
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp hspec.1).1
  isClique := fun G _ C ↦ by
    let cliques := C.powerset.filter fun (S : Finset _) ↦ G.IsClique (S : Set _)
    have hne : cliques.Nonempty := ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.empty_mem_powerset C, by simp⟩⟩
    have hspec := Classical.choose_spec (Finset.exists_mem_eq_sup cliques hne Finset.card)
    exact (Finset.mem_filter.mp hspec.1).2
  maximum := fun G _ C S hSC hScl ↦ by
    let cliques := C.powerset.filter fun (T : Finset _) ↦ G.IsClique (T : Set _)
    have hne : cliques.Nonempty := ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.empty_mem_powerset C, by simp⟩⟩
    have hspec := Classical.choose_spec (Finset.exists_mem_eq_sup cliques hne Finset.card)
    have hSmem : S ∈ cliques := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSC, hScl⟩
    change S.card ≤ (Classical.choose (Finset.exists_mem_eq_sup cliques hne Finset.card)).card
    rw [← hspec.2]
    exact Finset.le_sup (f := Finset.card) hSmem
  time_le := fun _ _ C ↦ by simp
  time_nonneg := fun _ _ C ↦ by positivity

end MaxCliqueSubroutine

section OptionHelpers

variable {V : Type*}

/-- Select the larger of two optional vertex subsets (keeping the first on ties). -/
def pickLarger (a b : Option (Finset V)) : Option (Finset V) :=
  match a, b with
  | none, y => y
  | x, none => x
  | some x, some y => if x.card < y.card then some y else some x

/-- Cardinality of an optional vertex subset (`0` for `none`). -/
def optCard (o : Option (Finset V)) : ℕ :=
  match o with
  | none => 0
  | some S => S.card

/-- `optCard (pickLarger a b) = max (optCard a) (optCard b)`. -/
@[simp]
theorem optCard_pickLarger (a b : Option (Finset V)) :
    optCard (pickLarger a b) = max (optCard a) (optCard b) := by
  cases a <;> cases b <;> simp [pickLarger, optCard]
  grind

/-- `optCard (some S) = S.card`. -/
@[simp]
theorem optCard_some (S : Finset V) : optCard (some S) = S.card := by
  rfl

/-- `optCard none = 0`. -/
@[simp]
theorem optCard_none : optCard (none : Option (Finset V)) = 0 := by
  rfl

/-- If `pickLarger a b = some Q`, then `a = some Q` or `b = some Q`. -/
theorem pickLarger_eq_some {a b : Option (Finset V)} {Q : Finset V}
    (h : pickLarger a b = some Q) :
    a = some Q ∨ b = some Q := by
  cases a <;> cases b <;> simp only [pickLarger] at h
  · simp at h
  · exact Or.inr h
  · exact Or.inl h
  · split_ifs at h with hlt
    · exact Or.inr h
    · exact Or.inl h

end OptionHelpers

section BranchingAlgorithm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Auxiliary recursive engine for Algorithm 1 (`alg: branch_framework`, `main.tex:378-410`).
When `checkDefSet = false`, this is literal Algorithm 1; when `checkDefSet = true`, line 390
verifies `IsKDefectiveSet G k P` before accepting a leaf with `r(P) = 0`. -/
noncomputable def branchingAux (checkDefSet : Bool) (mc : MaxCliqueSubroutine)
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P R : Finset V) :
    TimeM ℝ (Option (Finset V)) :=
  if (∃ u ∈ P, ∀ w ∈ P ∪ R, w ≠ u → G.Adj u w) ∨ residualGap G k P < 0 then
    ⟨none, 1⟩
  else if hbase : residualGap G k P = 0 ∨ R = ∅ then
    if checkDefSet ∧ ¬ IsKDefectiveSet G k P then
      ⟨none, 1⟩
    else
      let C := commonNeighbors G P
      let res := mc.run G C
      ⟨some (res.ret ∪ P), 1 + res.time⟩
  else if hred : ∃ v ∈ R, ∀ w ∈ P ∪ R, w ≠ v → G.Adj v w then
    let v := Classical.choose hred
    let r := branchingAux checkDefSet mc G k P (R.erase v)
    ⟨r.ret, 1 + r.time⟩
  else
    have hRne : R.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      exact fun h ↦ hbase (Or.inr h)
    have hex : ∃ v ∈ R, vertexWeight G P v = R.sup (vertexWeight G P) := by
      obtain ⟨v, hvR, hvmax⟩ := Finset.exists_mem_eq_sup R hRne (vertexWeight G P)
      exact ⟨v, hvR, hvmax.symm⟩
    let v := Classical.choose hex
    let r1 := branchingAux checkDefSet mc G k (insert v P) (R.erase v)
    let r2 := branchingAux checkDefSet mc G k P (R.erase v)
    ⟨pickLarger r1.ret r2.ret, 1 + r1.time + r2.time⟩
termination_by R.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem (Classical.choose_spec hred).1
  · exact Finset.card_erase_lt_of_mem (Classical.choose_spec hex).1
  · exact Finset.card_erase_lt_of_mem (Classical.choose_spec hex).1

/-- Literal Algorithm 1 (`alg: branch_framework`, `main.tex:378-410`). -/
noncomputable def branchingLiteral (mc : MaxCliqueSubroutine) (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (P R : Finset V) : TimeM ℝ (Option (Finset V)) :=
  branchingAux false mc G k P R

/-- Repaired Algorithm 1 adding the $k$-defective set guard when $r(P) = 0$ at `main.tex:390`. -/
noncomputable def branching (mc : MaxCliqueSubroutine) (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (P R : Finset V) : TimeM ℝ (Option (Finset V)) :=
  branchingAux true mc G k P R

omit [Fintype V] in
private lemma exists_max_weight_of_not_base {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P R : Finset V} (hbase : ¬ (residualGap G k P = 0 ∨ R = ∅)) :
    ∃ v ∈ R, vertexWeight G P v = R.sup (vertexWeight G P) := by
  have hRne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ hbase (Or.inr h)
  obtain ⟨v, hvR, hvmax⟩ := Finset.exists_mem_eq_sup R hRne (vertexWeight G P)
  exact ⟨v, hvR, hvmax.symm⟩

/-- Every set `Q` returned by `branchingAux` (whether literal or repaired) is a valid
$k$-defective clique of `G` with `P ⊆ Q` and `D(Q) ⊆ P ∪ R`; moreover, when `checkDefSet = true`,
`Q` satisfies `IsFeasibleSolution G k P R Q` (i.e., also `P ⊆ D(Q)`). -/
theorem branchingAux_sound (checkDefSet : Bool) (mc : MaxCliqueSubroutine)
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P R : Finset V)
    {Q : Finset V} (hQ : (branchingAux checkDefSet mc G k P R).ret = some Q) :
    IsKDefectiveClique G k Q ∧ P ⊆ Q ∧ maximalKDefectiveSet G Q ⊆ P ∪ R ∧
      (checkDefSet = true → IsFeasibleSolution G k P R Q) := by
  induction hn : R.card using Nat.strong_induction_on generalizing P R Q with
  | ind n ih =>
    rw [branchingAux] at hQ
    by_cases hprune : (∃ u ∈ P, ∀ w ∈ P ∪ R, w ≠ u → G.Adj u w) ∨ residualGap G k P < 0
    · simp only [hprune, ↓reduceIte] at hQ
      simp at hQ
    · simp only [hprune, ↓reduceIte] at hQ
      by_cases hbase : residualGap G k P = 0 ∨ R = ∅
      · simp only [hbase, ↓reduceDIte] at hQ
        by_cases hguard : checkDefSet ∧ ¬ IsKDefectiveSet G k P
        · simp only [hguard] at hQ
          simp at hQ
        · simp only [hguard, ↓reduceIte, Option.some.injEq] at hQ
          subst hQ
          have hPnonneg : 0 ≤ residualGap G k P := by
            push Not at hprune
            exact hprune.2
          have hPcl : IsKDefectiveClique G k P :=
            isKDefectiveClique_iff_residualGap_nonneg.mpr hPnonneg
          let C := (mc.run G (commonNeighbors G P)).ret
          have hCsub : C ⊆ commonNeighbors G P := mc.subset G (commonNeighbors G P)
          have hCcl : G.IsClique (C : Set V) := mc.isClique G (commonNeighbors G P)
          have hdisj : Disjoint P C :=
            Finset.disjoint_of_subset_right hCsub (disjoint_commonNeighbors G P)
          have hw0 : ∀ u ∈ C, vertexWeight G P u = 0 := by
            intro u hu
            rw [vertexWeight_eq_zero_iff]
            intro p hp
            exact ((mem_commonNeighbors.mp (hCsub hu)) p hp).symm
          have hme : missingEdges G (C ∪ P) = missingEdges G P := by
            rw [Finset.union_comm, missingEdges_union_of_disjoint G hdisj, Finset.sum_eq_zero hw0,
              missingEdges_eq_zero_iff_isClique.mpr hCcl]
            omega
          have hCPcl : IsKDefectiveClique G k (C ∪ P) := by
            rw [isKDefectiveClique_iff, hme]
            exact isKDefectiveClique_iff.mp hPcl
          have hDsubP : maximalKDefectiveSet G (C ∪ P) ⊆ P := by
            intro u hu
            rcases mem_maximalKDefectiveSet.mp hu with ⟨huU, w, hwU, hne, hnadj⟩
            rcases Finset.mem_union.mp huU with huC | huP
            · exfalso
              rcases Finset.mem_union.mp hwU with hwC | hwP
              · exact hnadj (hCcl huC hwC hne.symm)
              · exact hnadj ((mem_commonNeighbors.mp (hCsub huC)) w hwP).symm
            · exact huP
          refine ⟨hCPcl, Finset.subset_union_right,
            Finset.Subset.trans hDsubP Finset.subset_union_left, fun hchk ↦ ?_⟩
          have hPdef : IsKDefectiveSet G k P := by
            by_contra hnot
            exact hguard ⟨hchk, hnot⟩
          have hunion := union_kDefectiveSet_clique hPdef hCcl hCsub
          have hDeq : maximalKDefectiveSet G (C ∪ P) = P := by
            rw [Finset.union_comm]
            exact hunion.2.2.1
          rw [isFeasibleSolution_iff]
          exact ⟨hCPcl, hDeq.symm ▸ Finset.Subset.rfl,
            hDeq.symm ▸ Finset.subset_union_left⟩
      · simp only [hbase, ↓reduceDIte] at hQ
        by_cases hred : ∃ v ∈ R, ∀ w ∈ P ∪ R, w ≠ v → G.Adj v w
        · simp only [hred, ↓reduceDIte] at hQ
          let v := Classical.choose hred
          have hv : v ∈ R := (Classical.choose_spec hred).1
          have hlt : (R.erase v).card < n := hn ▸ Finset.card_erase_lt_of_mem hv
          obtain ⟨h1, h2, h3, h4⟩ := ih (R.erase v).card hlt P (R.erase v) hQ rfl
          have hsub : P ∪ R.erase v ⊆ P ∪ R :=
            Finset.union_subset_union_right (Finset.erase_subset v R)
          refine ⟨h1, h2, Finset.Subset.trans h3 hsub, fun hchk ↦ ?_⟩
          rcases isFeasibleSolution_iff.mp (h4 hchk) with ⟨hf1, hf2, hf3⟩
          exact isFeasibleSolution_iff.mpr ⟨hf1, hf2, Finset.Subset.trans hf3 hsub⟩
        · simp only [hred, ↓reduceDIte] at hQ
          have hex := exists_max_weight_of_not_base (G := G) (k := k) hbase
          let v := Classical.choose hex
          have hv : v ∈ R := (Classical.choose_spec hex).1
          have hlt : (R.erase v).card < n := hn ▸ Finset.card_erase_lt_of_mem hv
          rcases pickLarger_eq_some hQ with h1 | h2
          · obtain ⟨ha, hb, hc, hd⟩ := ih (R.erase v).card hlt (insert v P) (R.erase v) h1 rfl
            have hPR : insert v P ∪ R.erase v = P ∪ R := by
              ext x
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
              by_cases hxv : x = v
              · subst hxv
                simp [hv]
              · simp [hxv]
            refine ⟨ha, Finset.Subset.trans (Finset.subset_insert v P) hb, hPR ▸ hc,
              fun hchk ↦ ?_⟩
            rcases isFeasibleSolution_iff.mp (hd hchk) with ⟨hf1, hf2, hf3⟩
            exact isFeasibleSolution_iff.mpr
              ⟨hf1, Finset.Subset.trans (Finset.subset_insert v P) hf2, hPR ▸ hf3⟩
          · obtain ⟨ha, hb, hc, hd⟩ := ih (R.erase v).card hlt P (R.erase v) h2 rfl
            have hsub : P ∪ R.erase v ⊆ P ∪ R :=
              Finset.union_subset_union_right (Finset.erase_subset v R)
            refine ⟨ha, hb, Finset.Subset.trans hc hsub, fun hchk ↦ ?_⟩
            rcases isFeasibleSolution_iff.mp (hd hchk) with ⟨hf1, hf2, hf3⟩
            exact isFeasibleSolution_iff.mpr ⟨hf1, hf2, Finset.Subset.trans hf3 hsub⟩

/-- Completeness of `branchingAux` (for both literal and repaired Algorithm 1):
for every $k$-defective set `D` with `P ⊆ D ⊆ P ∪ R`, `branchingAux` returns a set of cardinality
at least `D.card + (G.induce CN(D)).cliqueNum`. -/
theorem branchingAux_complete (checkDefSet : Bool) (mc : MaxCliqueSubroutine)
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P R D : Finset V)
    (hD : IsKDefectiveSet G k D) (hPD : P ⊆ D) (hDPR : D ⊆ P ∪ R) :
    D.card + (G.induce (commonNeighbors G D : Set V)).cliqueNum ≤
      optCard (branchingAux checkDefSet mc G k P R).ret := by
  induction hn : R.card using Nat.strong_induction_on generalizing P R with
  | ind n ih =>
    rw [branchingAux]
    have hD_iff := isKDefectiveSet_iff.mp hD
    have hnotPrune :
        ¬ ((∃ u ∈ P, ∀ w ∈ P ∪ R, w ≠ u → G.Adj u w) ∨ residualGap G k P < 0) := by
      rintro (⟨u, huP, huAdj⟩ | hneg)
      · obtain ⟨w, hwD, hne, hnadj⟩ := hD_iff.2 u (hPD huP)
        exact hnadj (huAdj w (hDPR hwD) hne)
      · have hle : residualGap G k D ≤ residualGap G k P := residualGap_anti hPD
        have hDnonneg : 0 ≤ residualGap G k D :=
          isKDefectiveClique_iff_residualGap_nonneg.mp hD_iff.1
        omega
    simp only [hnotPrune, ↓reduceIte]
    by_cases hbase : residualGap G k P = 0 ∨ R = ∅
    · simp only [hbase, ↓reduceDIte]
      have hDP : D = P := by
        rcases hbase with hr0 | rfl
        · refine Finset.Subset.antisymm ?_ hPD
          by_contra hnsub
          rw [Finset.not_subset] at hnsub
          rcases hnsub with ⟨x, hxD, hxnotP⟩
          obtain ⟨y, hyD, hxy, hnadj⟩ := hD_iff.2 x hxD
          have hP_me : missingEdges G P = k := by
            rw [residualGap_eq] at hr0
            omega
          have hD_me : missingEdges G D ≤ k := isKDefectiveClique_iff.mp hD_iff.1
          have hPx_sub : insert x P ⊆ D := Finset.insert_subset_iff.mpr ⟨hxD, hPD⟩
          have hme_le : missingEdges G (insert x P) ≤ k :=
            le_trans (missingEdges_mono hPx_sub) hD_me
          have hwx0 : vertexWeight G P x = 0 := by
            have := missingEdges_insert_of_notMem G hxnotP
            omega
          by_cases hyP : y ∈ P
          · exact hnadj ((vertexWeight_eq_zero_iff.mp hwx0) y hyP)
          · have hPxy_sub : P ∪ {x, y} ⊆ D := by
              intro z hz
              rcases Finset.mem_union.mp hz with hzP | hzxy
              · exact hPD hzP
              · rcases Finset.mem_insert.mp hzxy with rfl | hzy
                · exact hxD
                · rw [Finset.mem_singleton.mp hzy]
                  exact hyD
            have hdisj : Disjoint P {x, y} := by
              rw [Finset.disjoint_right]
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hzy
              · exact hxnotP
              · rw [Finset.mem_singleton.mp hzy]
                exact hyP
            have hme_xy : 1 ≤ missingEdges G {x, y} := by
              have h2 := twice_missingEdges_eq_sum_nonNeighbors G {x, y}
              have hx_pos : 1 ≤ #(({x, y} : Finset V).filter fun v ↦ v ≠ x ∧ ¬ G.Adj x v) :=
                Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨by simp, hxy, hnadj⟩⟩
              have hsum_ge : 1 ≤ ∑ u ∈ ({x, y} : Finset V),
                  #(({x, y} : Finset V).filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) :=
                le_trans hx_pos (Finset.single_le_sum (f := fun u ↦
                  #(({x, y} : Finset V).filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v))
                  (fun _ _ ↦ Nat.zero_le _) (by simp))
              omega
            have hme_union := missingEdges_union_of_disjoint G hdisj
            have hme_D := missingEdges_mono (G := G) hPxy_sub
            omega
        · rw [Finset.union_empty] at hDPR
          exact Finset.Subset.antisymm hDPR hPD
      subst hDP
      have hnotGuard : ¬ (checkDefSet ∧ ¬ IsKDefectiveSet G k D) := fun h ↦ h.2 hD
      simp only [hnotGuard, ↓reduceIte, optCard_some]
      have hdisj : Disjoint (mc.run G (commonNeighbors G D)).ret D :=
        (Finset.disjoint_of_subset_right (mc.subset G (commonNeighbors G D))
          (disjoint_commonNeighbors G D)).symm
      rw [Finset.card_union_of_disjoint hdisj, add_comm,
        mc.ret_card_eq_cliqueNum G (commonNeighbors G D)]
    · simp only [hbase, ↓reduceDIte]
      by_cases hred : ∃ v ∈ R, ∀ w ∈ P ∪ R, w ≠ v → G.Adj v w
      · simp only [hred, ↓reduceDIte]
        let v := Classical.choose hred
        have hvSpec := Classical.choose_spec hred
        have hvNotD : v ∉ D := by
          intro hvD
          obtain ⟨w, hwD, hne, hnadj⟩ := hD_iff.2 v hvD
          exact hnadj (hvSpec.2 w (hDPR hwD) hne)
        have hDsub' : D ⊆ P ∪ R.erase v := by
          intro x hxD
          have hxne : x ≠ v := fun h ↦ hvNotD (h ▸ hxD)
          rcases Finset.mem_union.mp (hDPR hxD) with hxP | hxR
          · exact Finset.mem_union_left _ hxP
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxne, hxR⟩)
        have hlt : (R.erase v).card < n := hn ▸ Finset.card_erase_lt_of_mem hvSpec.1
        exact ih (R.erase v).card hlt P (R.erase v) hPD hDsub' rfl
      · simp only [hred, ↓reduceDIte]
        have hex := exists_max_weight_of_not_base (G := G) (k := k) hbase
        let v := Classical.choose hex
        have hvR : v ∈ R := (Classical.choose_spec hex).1
        have hlt : (R.erase v).card < n := hn ▸ Finset.card_erase_lt_of_mem hvR
        simp only [optCard_pickLarger]
        by_cases hvD : v ∈ D
        · have hsub1 : insert v P ⊆ D := Finset.insert_subset_iff.mpr ⟨hvD, hPD⟩
          have hsub2 : D ⊆ insert v P ∪ R.erase v := by
            intro x hxD
            by_cases hxv : x = v
            · subst hxv
              exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
            · rcases Finset.mem_union.mp (hDPR hxD) with hxP | hxR
              · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hxP)
              · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxv, hxR⟩)
          exact le_trans (ih (R.erase v).card hlt (insert v P) (R.erase v) hsub1 hsub2 rfl)
            (le_max_left _ _)
        · have hsub2 : D ⊆ P ∪ R.erase v := by
            intro x hxD
            have hxv : x ≠ v := fun h ↦ hvD (h ▸ hxD)
            rcases Finset.mem_union.mp (hDPR hxD) with hxP | hxR
            · exact Finset.mem_union_left _ hxP
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxv, hxR⟩)
          exact le_trans (ih (R.erase v).card hlt P (R.erase v) hPD hsub2 rfl) (le_max_right _ _)

/-- Exact correctness of repaired Algorithm 1 (`branching`): for every instance `(G, P, R)`,
the cardinality returned by `branching` equals `omegaK G k P R`, and whenever `0 < omegaK G k P R`
it returns an optimal feasible solution `Q*`. -/
theorem branching_correct (mc : MaxCliqueSubroutine) (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (P R : Finset V) :
    optCard (branching mc G k P R).ret = omegaK G k P R ∧
      ∀ Q : Finset V, (branching mc G k P R).ret = some Q →
        IsFeasibleSolution G k P R Q ∧ Q.card = omegaK G k P R := by
  have hcard : optCard (branching mc G k P R).ret = omegaK G k P R := by
    apply le_antisymm
    · cases hret : (branching mc G k P R).ret with
      | none => simp
      | some Q =>
        simp only [optCard_some]
        exact ((branchingAux_sound true mc G k P R hret).2.2.2 rfl).card_le_omegaK
    · rw [omegaK_eq_sup_kDefectiveSet]
      refine Finset.sup_le fun D hDmem ↦ ?_
      rcases (Finset.mem_filter.mp hDmem).2 with ⟨hDset, hPD, hDPR⟩
      exact branchingAux_complete true mc G k P R D hDset hPD hDPR
  refine ⟨hcard, fun Q hQ ↦ ?_⟩
  have hf := (branchingAux_sound true mc G k P R hQ).2.2.2 rfl
  refine ⟨hf, ?_⟩
  rw [← hcard, hQ]
  rfl

/-- Lower bound for literal Algorithm 1: `omegaK G k P R ≤ optCard (branchingLiteral ...).ret`,
and any returned `Q` is still a valid $k$-defective clique of `G`. -/
theorem branchingLiteral_ge_omegaK (mc : MaxCliqueSubroutine) (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (P R : Finset V) :
    omegaK G k P R ≤ optCard (branchingLiteral mc G k P R).ret ∧
      ∀ Q : Finset V, (branchingLiteral mc G k P R).ret = some Q →
        IsKDefectiveClique G k Q := by
  refine ⟨?_, fun Q hQ ↦ (branchingAux_sound false mc G k P R hQ).1⟩
  rw [omegaK_eq_sup_kDefectiveSet]
  refine Finset.sup_le fun D hDmem ↦ ?_
  rcases (Finset.mem_filter.mp hDmem).2 with ⟨hDset, hPD, hDPR⟩
  exact branchingAux_complete false mc G k P R D hDset hPD hDPR

/-- Elementary algebraic inequality used in the branching tree-size induction:
for $r \ge 1$ and $\rho \ge 1$,
$(r + 1) + \sum_{s = 0}^{r - 1} (s + 1)^{2\rho - 2} + r^{2\rho} \le (r + 1)^{2\rho}$. -/
private lemma branching_recurrence_ineq {r ρ : ℕ} (hr : 1 ≤ r) (hρ : 1 ≤ ρ) :
    ((r : ℝ) + 1) + (∑ s ∈ Finset.range r, ((s : ℝ) + 1) ^ (2 * (ρ - 1))) +
      (r : ℝ) ^ (2 * ρ) ≤ ((r : ℝ) + 1) ^ (2 * ρ) := by
  by_cases hρ1 : ρ = 1
  · subst hρ1
    simp only [Nat.sub_self, mul_zero, pow_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    ring_nf
    linarith
  · have hρ2 : 2 ≤ ρ := by omega
    have hsum_le : ∑ s ∈ Finset.range r, ((s : ℝ) + 1) ^ (2 * (ρ - 1)) ≤
        (r : ℝ) ^ (2 * ρ - 1) := by
      have hterm : ∀ s ∈ Finset.range r,
          ((s : ℝ) + 1) ^ (2 * (ρ - 1)) ≤ (r : ℝ) ^ (2 * (ρ - 1)) := by
        intro s hs
        have hsr : s + 1 ≤ r := Finset.mem_range.mp hs
        have hsrR : (s : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hsr
        exact pow_le_pow_left₀ (by positivity) hsrR _
      calc
        ∑ s ∈ Finset.range r, ((s : ℝ) + 1) ^ (2 * (ρ - 1))
            ≤ ∑ _s ∈ Finset.range r, (r : ℝ) ^ (2 * (ρ - 1)) := Finset.sum_le_sum hterm
        _ = (r : ℝ) * (r : ℝ) ^ (2 * (ρ - 1)) := by simp
        _ = (r : ℝ) ^ (2 * ρ - 1) := by
          rw [← pow_succ']
          congr 1
          omega
    have hpow_ge :
        ((r : ℝ) + 1) ^ (2 * ρ) ≥
          (r : ℝ) ^ (2 * ρ) + 4 * (r : ℝ) ^ (2 * ρ - 1) + (r : ℝ) + 1 := by
      have hbase : ((r : ℝ) + 1) ^ 4 =
          (r : ℝ) ^ 4 + 4 * (r : ℝ) ^ 3 + 6 * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 1 := by ring
      have hexp : 2 * ρ = 4 + (2 * ρ - 4) := by omega
      have hstep : ∀ d : ℕ,
          (r : ℝ) ^ (4 + d) + 4 * (r : ℝ) ^ (3 + d) + (r : ℝ) + 1 ≤
            ((r : ℝ) + 1) ^ (4 + d) := by
        intro d
        induction d with
        | zero =>
          simp only [add_zero, hbase]
          have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
          nlinarith
        | succ d ih =>
          have h1 : (4 + (d + 1)) = (4 + d) + 1 := by omega
          have h2 : (3 + (d + 1)) = (3 + d) + 1 := by omega
          rw [h1, h2, pow_succ, pow_succ, pow_succ]
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          have hr3 : (0 : ℝ) ≤ (r : ℝ) ^ (3 + d) := by positivity
          have hr4 : (0 : ℝ) ≤ (r : ℝ) ^ (4 + d) := by positivity
          nlinarith
      have hspec := hstep (2 * ρ - 4)
      have h3 : 3 + (2 * ρ - 4) = 2 * ρ - 1 := by omega
      rw [← hexp, h3] at hspec
      exact hspec
    have hr3pos : (0 : ℝ) ≤ (r : ℝ) ^ (2 * ρ - 1) := by positivity
    linarith

/-- Right-spine bound for Case B of the branching complexity proof: when `v` and every vertex in
`R'` are adjacent to all of `P`, the subtree at `(insert v P, R')` spends at most
$((|R'| + 1) + \sum_{s < |R'|} (s + 1)^{2(\rho - 1)}) M$ time. -/
private lemma branchingAux_right_spine_time_le (checkDefSet : Bool) (mc : MaxCliqueSubroutine)
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P : Finset V) (v : V) (R' : Finset V)
    {M : ℝ} (hM1 : 1 ≤ M)
    {ρ : ℕ} (hρ : 1 ≤ ρ)
    (hih : ∀ (P₁ R₁ : Finset V), P ⊆ P₁ → Disjoint P₁ R₁ →
      0 ≤ residualGap G k P₁ → (residualGap G k P₁).toNat ≤ ρ - 1 →
      (branchingAux checkDefSet mc G k P₁ R₁).time ≤
        ((R₁.card : ℝ) + 1) ^ (2 * (ρ - 1)) * M)
    (hvnotP : v ∉ P) (hdisj : Disjoint (insert v P) R')
    (hgapP : residualGap G k P = (ρ : ℤ))
    (hvAdjP : ∀ u ∈ P, G.Adj v u)
    (hRAdjP : ∀ x ∈ R', ∀ u ∈ P, G.Adj x u) :
    (branchingAux checkDefSet mc G k (insert v P) R').time ≤
      (((R'.card : ℝ) + 1) + ∑ s ∈ Finset.range R'.card, ((s : ℝ) + 1) ^ (2 * (ρ - 1))) * M := by
  induction hn : R'.card using Nat.strong_induction_on generalizing R' with
  | ind n ihR =>
    subst hn
    have hM0 : 0 ≤ M := by linarith
    have hgap_vP : residualGap G k (insert v P) = (ρ : ℤ) := by
      rw [residualGap_insert_of_notMem G k hvnotP,
        vertexWeight_eq_zero_iff.mpr hvAdjP, Nat.cast_zero, sub_zero, hgapP]
    rw [branchingAux]
    split_ifs with hprune hbase hguard hred
    · have hsum_nn : 0 ≤ ∑ s ∈ Finset.range R'.card, ((s : ℝ) + 1) ^ (2 * (ρ - 1)) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hcard_nn : (0 : ℝ) ≤ (R'.card : ℝ) := by positivity
      dsimp only
      nlinarith
    · have hsum_nn : 0 ≤ ∑ s ∈ Finset.range R'.card, ((s : ℝ) + 1) ^ (2 * (ρ - 1)) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hcard_nn : (0 : ℝ) ≤ (R'.card : ℝ) := by positivity
      dsimp only
      nlinarith
    · exfalso
      rcases hbase with hr0 | rfl
      · omega
      · apply hprune
        left
        refine ⟨v, Finset.mem_insert_self v P, fun w hw hne ↦ ?_⟩
        rw [Finset.union_empty] at hw
        rcases Finset.mem_insert.mp hw with rfl | hwP
        · exact absurd rfl hne
        · exact hvAdjP w hwP
    · let z := Classical.choose hred
      have hzR : z ∈ R' := (Classical.choose_spec hred).1
      have hRpos : 1 ≤ R'.card := Finset.card_pos.mpr ⟨z, hzR⟩
      have hcard_erase : (R'.erase z).card = R'.card - 1 := Finset.card_erase_of_mem hzR
      have hlt : (R'.erase z).card < R'.card := Finset.card_erase_lt_of_mem hzR
      have hdisj' : Disjoint (insert v P) (R'.erase z) :=
        Finset.disjoint_of_subset_right (Finset.erase_subset z R') hdisj
      have hRAdj' : ∀ x ∈ R'.erase z, ∀ u ∈ P, G.Adj x u :=
        fun x hx ↦ hRAdjP x (Finset.mem_of_mem_erase hx)
      have hrec := ihR (R'.erase z).card hlt (R'.erase z) hdisj' hRAdj' rfl
      have hsum_sub :
          ∑ s ∈ Finset.range (R'.erase z).card, ((s : ℝ) + 1) ^ (2 * (ρ - 1)) ≤
            ∑ s ∈ Finset.range R'.card, ((s : ℝ) + 1) ^ (2 * (ρ - 1)) := by
        rw [hcard_erase]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _)) ?_
        intro _ _ _
        positivity
      have hcardR : ((R'.erase z).card : ℝ) + 1 = (R'.card : ℝ) := by
        rw [hcard_erase, Nat.cast_sub hRpos]
        simp
      dsimp only
      nlinarith
    · have hRne : R'.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        exact fun h ↦ hbase (Or.inr h)
      have hex : ∃ x ∈ R', vertexWeight G (insert v P) x =
          R'.sup (vertexWeight G (insert v P)) := by
        obtain ⟨x, hxR, hxmax⟩ := Finset.exists_mem_eq_sup R' hRne (vertexWeight G (insert v P))
        exact ⟨x, hxR, hxmax.symm⟩
      let x := Classical.choose hex
      have hxSpec := Classical.choose_spec hex
      have hxR : x ∈ R' := hxSpec.1
      have hRpos : 1 ≤ R'.card := Finset.card_pos.mpr ⟨x, hxR⟩
      have hcard_erase : (R'.erase x).card = R'.card - 1 := Finset.card_erase_of_mem hxR
      have hlt : (R'.erase x).card < R'.card := Finset.card_erase_lt_of_mem hxR
      have hex_nonadj : ∃ y ∈ R', ¬ G.Adj v y := by
        by_contra hall
        push Not at hall
        apply hprune
        left
        refine ⟨v, Finset.mem_insert_self v P, fun w hw hne ↦ ?_⟩
        rcases Finset.mem_union.mp hw with hwvP | hwR
        · rcases Finset.mem_insert.mp hwvP with rfl | hwP
          · exact absurd rfl hne
          · exact hvAdjP w hwP
        · exact hall w hwR
      obtain ⟨y, hyR, hynadj⟩ := hex_nonadj
      have hwy_pos : 1 ≤ vertexWeight G (insert v P) y := by
        rw [vertexWeight_eq]
        exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr
          ⟨Finset.mem_insert_self v P, fun hadj ↦ hynadj hadj.symm⟩⟩
      have hwx_pos : 1 ≤ vertexWeight G (insert v P) x := by
        rw [hxSpec.2]
        exact le_trans hwy_pos (Finset.le_sup (f := vertexWeight G (insert v P)) hyR)
      have hxnot : x ∉ insert v P := Finset.disjoint_right.mp hdisj hxR
      have hgap_x : residualGap G k (insert x (insert v P)) ≤ ((ρ - 1 : ℕ) : ℤ) := by
        rw [residualGap_insert_of_notMem G k hxnot, hgap_vP]
        omega
      have hr1_le : (branchingAux checkDefSet mc G k (insert x (insert v P)) (R'.erase x)).time ≤
          (((R'.erase x).card : ℝ) + 1) ^ (2 * (ρ - 1)) * M := by
        by_cases hneg : residualGap G k (insert x (insert v P)) < 0
        · rw [branchingAux]
          simp only [Or.inr hneg, ↓reduceIte]
          have hpow1 : (1 : ℝ) ≤ (((R'.erase x).card : ℝ) + 1) ^ (2 * (ρ - 1)) :=
            one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (R'.erase x).card])
          nlinarith
        · push Not at hneg
          have htoNat : (residualGap G k (insert x (insert v P))).toNat ≤ ρ - 1 := by omega
          have hPsub : P ⊆ insert x (insert v P) :=
            Finset.Subset.trans (Finset.subset_insert v P) (Finset.subset_insert x _)
          have hdisj1 : Disjoint (insert x (insert v P)) (R'.erase x) := by
            rw [Finset.disjoint_insert_left]
            exact ⟨Finset.notMem_erase x R',
              Finset.disjoint_of_subset_right (Finset.erase_subset x R') hdisj⟩
          exact hih (insert x (insert v P)) (R'.erase x) hPsub hdisj1 hneg htoNat
      have hdisj2 : Disjoint (insert v P) (R'.erase x) :=
        Finset.disjoint_of_subset_right (Finset.erase_subset x R') hdisj
      have hRAdj2 : ∀ z ∈ R'.erase x, ∀ u ∈ P, G.Adj z u :=
        fun z hz ↦ hRAdjP z (Finset.mem_of_mem_erase hz)
      have hr2_le := ihR (R'.erase x).card hlt (R'.erase x) hdisj2 hRAdj2 rfl
      have hrange :
          ∑ s ∈ Finset.range R'.card, ((s : ℝ) + 1) ^ (2 * (ρ - 1)) =
            ∑ s ∈ Finset.range (R'.erase x).card, ((s : ℝ) + 1) ^ (2 * (ρ - 1)) +
              (((R'.erase x).card : ℝ) + 1) ^ (2 * (ρ - 1)) := by
        have hsucc : R'.card = (R'.erase x).card + 1 := by omega
        rw [hsucc, Finset.sum_range_succ]
      have hcardR : ((R'.erase x).card : ℝ) + 1 = (R'.card : ℝ) := by
        rw [hcard_erase, Nat.cast_sub hRpos]
        simp
      dsimp only
      nlinarith

/-- Core exact running-time bound for `branchingAux` (both literal and repaired Algorithm 1):
if `Disjoint P R`, `0 ≤ r(P)`, and every leaf call on `P' ⊇ P` costs at most `M ≥ 1`, then
the total time of `branchingAux` is at most $(|R| + 1)^{2 r(P)} \cdot M$. -/
theorem branchingAux_time_le_of_leafCost (checkDefSet : Bool) (mc : MaxCliqueSubroutine)
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P R : Finset V)
    {M : ℝ} (hM1 : 1 ≤ M)
    (hleaf : ∀ P' : Finset V, P ⊆ P' → 1 + (mc.run G (commonNeighbors G P')).time ≤ M)
    (hdisj : Disjoint P R) (hgap : 0 ≤ residualGap G k P) :
    (branchingAux checkDefSet mc G k P R).time ≤
      ((R.card : ℝ) + 1) ^ (2 * (residualGap G k P).toNat) * M := by
  suffices hgen : ∀ (ρ : ℕ) (P R : Finset V),
      (∀ P' : Finset V, P ⊆ P' → 1 + (mc.run G (commonNeighbors G P')).time ≤ M) →
      Disjoint P R → 0 ≤ residualGap G k P → (residualGap G k P).toNat ≤ ρ →
      (branchingAux checkDefSet mc G k P R).time ≤ ((R.card : ℝ) + 1) ^ (2 * ρ) * M by
    exact hgen (residualGap G k P).toNat P R hleaf hdisj hgap le_rfl
  intro ρ
  induction ρ with
  | zero =>
    intro P R hlf _ hgp hle
    have hr0 : residualGap G k P = 0 := by omega
    rw [branchingAux]
    split_ifs with hprune hbase hguard
    · simpa using hM1
    · simpa using hM1
    · simpa using hlf P Finset.Subset.rfl
    · exact absurd (Or.inl hr0) hbase
    · exact absurd (Or.inl hr0) hbase
  | succ ρ ihρ =>
    intro P R hlf hdj hgp hle
    by_cases hρ_small : (residualGap G k P).toNat ≤ ρ
    · have hsmall := ihρ P R hlf hdj hgp hρ_small
      have hpow_mono : ((R.card : ℝ) + 1) ^ (2 * ρ) ≤
          ((R.card : ℝ) + 1) ^ (2 * (ρ + 1)) :=
        pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) R.card]) (by omega)
      exact le_trans hsmall (mul_le_mul_of_nonneg_right hpow_mono (by linarith))
    · have hgap_eq : residualGap G k P = ((ρ + 1 : ℕ) : ℤ) := by omega
      induction hn : R.card using Nat.strong_induction_on generalizing R with
      | ind n ihR =>
        subst hn
        have hM0 : 0 ≤ M := by linarith
        have hpow1 : (1 : ℝ) ≤ ((R.card : ℝ) + 1) ^ (2 * (ρ + 1)) :=
          one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) R.card])
        rw [branchingAux]
        split_ifs with hprune hbase hguard hred
        · dsimp only
          nlinarith
        · dsimp only
          nlinarith
        · have := hlf P Finset.Subset.rfl
          dsimp only
          nlinarith
        · let v := Classical.choose hred
          have hvR : v ∈ R := (Classical.choose_spec hred).1
          have hRpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨v, hvR⟩
          have hcard_erase : (R.erase v).card = R.card - 1 := Finset.card_erase_of_mem hvR
          have hlt : (R.erase v).card < R.card := Finset.card_erase_lt_of_mem hvR
          have hrec := ihR (R.erase v).card hlt (R.erase v)
            (Finset.disjoint_of_subset_right (Finset.erase_subset v R) hdj) rfl
          have hcardR : ((R.erase v).card : ℝ) + 1 = (R.card : ℝ) := by
            rw [hcard_erase, Nat.cast_sub hRpos]
            simp
          have hineq := branching_recurrence_ineq (r := R.card) (ρ := ρ + 1) hRpos (by omega)
          have hsum_nn : 0 ≤ ∑ s ∈ Finset.range R.card, ((s : ℝ) + 1) ^ (2 * ρ) :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          have hr_nn : (0 : ℝ) ≤ (R.card : ℝ) := by positivity
          simp only [Nat.add_sub_cancel] at hineq
          dsimp only
          rw [hcardR] at hrec
          nlinarith
        · have hex := exists_max_weight_of_not_base (G := G) (k := k) hbase
          let v := Classical.choose hex
          have hvSpec := Classical.choose_spec hex
          have hvR : v ∈ R := hvSpec.1
          have hRpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨v, hvR⟩
          have hcard_erase : (R.erase v).card = R.card - 1 := Finset.card_erase_of_mem hvR
          have hlt : (R.erase v).card < R.card := Finset.card_erase_lt_of_mem hvR
          have hvnotP : v ∉ P := Finset.disjoint_right.mp hdj hvR
          have hcardR : ((R.erase v).card : ℝ) + 1 = (R.card : ℝ) := by
            rw [hcard_erase, Nat.cast_sub hRpos]
            simp
          have hr2_le := ihR (R.erase v).card hlt (R.erase v)
            (Finset.disjoint_of_subset_right (Finset.erase_subset v R) hdj) rfl
          rw [hcardR] at hr2_le
          have hdisj1 : Disjoint (insert v P) (R.erase v) := by
            rw [Finset.disjoint_insert_left]
            exact ⟨Finset.notMem_erase v R,
              Finset.disjoint_of_subset_right (Finset.erase_subset v R) hdj⟩
          have hlf1 : ∀ P' : Finset V, insert v P ⊆ P' →
              1 + (mc.run G (commonNeighbors G P')).time ≤ M :=
            fun P' hP' ↦ hlf P' (Finset.Subset.trans (Finset.subset_insert v P) hP')
          have hineq := branching_recurrence_ineq (r := R.card) (ρ := ρ + 1) hRpos (by omega)
          simp only [Nat.add_sub_cancel] at hineq
          by_cases hwpos : 1 ≤ vertexWeight G P v
          · have hr1_le : (branchingAux checkDefSet mc G k (insert v P) (R.erase v)).time ≤
                (R.card : ℝ) ^ (2 * ρ) * M := by
              by_cases hneg : residualGap G k (insert v P) < 0
              · rw [branchingAux]
                simp only [Or.inr hneg, ↓reduceIte]
                have hr1 : (1 : ℝ) ≤ (R.card : ℝ) ^ (2 * ρ) :=
                  one_le_pow₀ (by exact_mod_cast hRpos)
                nlinarith
              · push Not at hneg
                have hgap1 : residualGap G k (insert v P) =
                    residualGap G k P - (vertexWeight G P v : ℤ) :=
                  residualGap_insert_of_notMem G k hvnotP
                have htoNat : (residualGap G k (insert v P)).toNat ≤ ρ := by omega
                have h := ihρ (insert v P) (R.erase v) hlf1 hdisj1 hneg htoNat
                rwa [hcardR] at h
            have hterm_le : (R.card : ℝ) ^ (2 * ρ) ≤
                ∑ s ∈ Finset.range R.card, ((s : ℝ) + 1) ^ (2 * ρ) := by
              have hmem : R.card - 1 ∈ Finset.range R.card := Finset.mem_range.mpr (by omega)
              have hlast : (((R.card - 1 : ℕ) : ℝ) + 1) ^ (2 * ρ) = (R.card : ℝ) ^ (2 * ρ) := by
                rw [Nat.cast_sub hRpos]
                simp
              rw [← hlast]
              exact Finset.single_le_sum (f := fun s : ℕ ↦ ((s : ℝ) + 1) ^ (2 * ρ))
                (fun s _ ↦ pow_nonneg (add_nonneg (Nat.cast_nonneg s) zero_le_one) _) hmem
            have hr_nn : (0 : ℝ) ≤ (R.card : ℝ) := by positivity
            dsimp only
            nlinarith
          · have hw0 : vertexWeight G P v = 0 := by omega
            have hRAdjP : ∀ x ∈ R.erase v, ∀ u ∈ P, G.Adj x u := by
              intro x hx
              have hxR : x ∈ R := Finset.mem_of_mem_erase hx
              have hwx0 : vertexWeight G P x = 0 := by
                have hle_sup : vertexWeight G P x ≤ R.sup (vertexWeight G P) :=
                  Finset.le_sup (f := vertexWeight G P) hxR
                have hv_eq : vertexWeight G P v = R.sup (vertexWeight G P) := hvSpec.2
                omega
              exact vertexWeight_eq_zero_iff.mp hwx0
            have hvAdjP : ∀ u ∈ P, G.Adj v u := vertexWeight_eq_zero_iff.mp hw0
            have hr1_spine := branchingAux_right_spine_time_le checkDefSet mc G k P v (R.erase v)
              hM1 (ρ := ρ + 1) (by omega)
              (fun P₁ R₁ hPP₁ hdj₁ hgp₁ hle₁ ↦
                ihρ P₁ R₁ (fun P' hP' ↦ hlf P' (Finset.Subset.trans hPP₁ hP'))
                  hdj₁ hgp₁ (by simpa using hle₁))
              hvnotP hdisj1 hgap_eq hvAdjP hRAdjP
            have hsum_sub :
                ∑ s ∈ Finset.range (R.erase v).card, ((s : ℝ) + 1) ^ (2 * ρ) ≤
                  ∑ s ∈ Finset.range R.card, ((s : ℝ) + 1) ^ (2 * ρ) := by
              rw [hcard_erase]
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _)) ?_
              intro _ _ _
              exact pow_nonneg (by positivity) _
            simp only [Nat.add_sub_cancel] at hr1_spine
            rw [hcardR] at hr1_spine
            dsimp only
            nlinarith

/-- Lemma 2 (`lemma:kdsEnum`, `main.tex:432-435`): given an instance `I = (G, P, R)` with
`Disjoint P R`, Algorithm 1 (both repaired and literal) runs in time at most
$(|R| + 1)^{2k} \cdot (1 + C_{\mathrm{mc}} (m + 1)^p \gamma_c^m)$, where $m = |CN(P)|$. -/
theorem branchingAux_time_le (checkDefSet : Bool) (mc : MaxCliqueSubroutine)
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P R : Finset V)
    (hdisj : Disjoint P R) :
    (branchingAux checkDefSet mc G k P R).time ≤
      ((R.card : ℝ) + 1) ^ (2 * k) *
        (1 + mc.const * (((commonNeighbors G P).card : ℝ) + 1) ^ mc.polyDeg *
          mc.gamma ^ (commonNeighbors G P).card) := by
  let m := (commonNeighbors G P).card
  let M : ℝ := 1 + mc.const * ((m : ℝ) + 1) ^ mc.polyDeg * mc.gamma ^ m
  have hM1 : 1 ≤ M := by
    have : 0 ≤ mc.const * ((m : ℝ) + 1) ^ mc.polyDeg * mc.gamma ^ m :=
      mul_nonneg (mul_nonneg mc.const_nonneg (by positivity))
        (pow_nonneg (by linarith [mc.gamma_ge_one]) _)
    linarith
  by_cases hgap : 0 ≤ residualGap G k P
  · have hleaf : ∀ P' : Finset V, P ⊆ P' → 1 + (mc.run G (commonNeighbors G P')).time ≤ M := by
      intro P' hPP'
      have hcard : (commonNeighbors G P').card ≤ m :=
        Finset.card_le_card (commonNeighbors_anti hPP')
      have hcardR : ((commonNeighbors G P').card : ℝ) + 1 ≤ (m : ℝ) + 1 := by
        have : ((commonNeighbors G P').card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard
        linarith
      have hpow1 : (((commonNeighbors G P').card : ℝ) + 1) ^ mc.polyDeg ≤
          ((m : ℝ) + 1) ^ mc.polyDeg :=
        pow_le_pow_left₀ (by positivity) hcardR _
      have hpow2 : mc.gamma ^ (commonNeighbors G P').card ≤ mc.gamma ^ m :=
        pow_le_pow_right₀ mc.gamma_ge_one hcard
      have hle := mc.time_le G (commonNeighbors G P')
      have hmul : mc.const * (((commonNeighbors G P').card : ℝ) + 1) ^ mc.polyDeg *
          mc.gamma ^ (commonNeighbors G P').card ≤
          mc.const * ((m : ℝ) + 1) ^ mc.polyDeg * mc.gamma ^ m := by
        have h1 : mc.const * (((commonNeighbors G P').card : ℝ) + 1) ^ mc.polyDeg ≤
            mc.const * ((m : ℝ) + 1) ^ mc.polyDeg :=
          mul_le_mul_of_nonneg_left hpow1 mc.const_nonneg
        exact mul_le_mul h1 hpow2 (pow_nonneg (by linarith [mc.gamma_ge_one]) _)
          (mul_nonneg mc.const_nonneg (by positivity))
      linarith
    have hmain := branchingAux_time_le_of_leafCost checkDefSet mc G k P R hM1 hleaf hdisj hgap
    have htoNat_le : (residualGap G k P).toNat ≤ k := residualGap_toNat_le G k P
    have hpow_le : ((R.card : ℝ) + 1) ^ (2 * (residualGap G k P).toNat) ≤
        ((R.card : ℝ) + 1) ^ (2 * k) :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) R.card]) (by omega)
    have hM0 : 0 ≤ M := by linarith
    exact le_trans hmain (mul_le_mul_of_nonneg_right hpow_le hM0)
  · push Not at hgap
    rw [branchingAux]
    simp only [Or.inr hgap, ↓reduceIte]
    have hpow1 : (1 : ℝ) ≤ ((R.card : ℝ) + 1) ^ (2 * k) :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) R.card])
    nlinarith

/-- Combined Lemma 2 (`lemma:kdsEnum`, `main.tex:432-435`) for repaired Algorithm 1:
exactness and time complexity $O(|R|^{2k} \gamma_c^{|CN(P)|})$. -/
theorem branching_lemma (mc : MaxCliqueSubroutine) (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (P R : Finset V) (hdisj : Disjoint P R) :
    optCard (branching mc G k P R).ret = omegaK G k P R ∧
      (branching mc G k P R).time ≤
        ((R.card : ℝ) + 1) ^ (2 * k) *
          (1 + mc.const * (((commonNeighbors G P).card : ℝ) + 1) ^ mc.polyDeg *
            mc.gamma ^ (commonNeighbors G P).card) :=
  ⟨(branching_correct mc G k P R).1, branchingAux_time_le true mc G k P R hdisj⟩

/-- Counterexample to literal Algorithm 1 (`main.tex:390-398` / `lemma:kdsEnum`):
on a 7-vertex graph $G$ with $k = 4$, $P_0 = \{0, 1, 2\}$, $R_0 = \{3, 4, 5\}$ (disjoint,
$P_0 \neq \emptyset$, and strictly unique $\arg\max$ at every branching step along the left
spine), the true optimum is $\omega_4(I) = 5$, yet `branchingLiteral` returns a set of size
at least $6 > 5$ (violating $P_0 \subseteq D(Q)$ when $r(P) = 0$ and $R \neq \emptyset$). -/
theorem literal_branching_counterexample (mc : MaxCliqueSubroutine.{0}) :
    ∃ (G : SimpleGraph (Fin 7)) (_ : DecidableRel G.Adj) (P₀ R₀ : Finset (Fin 7)),
      P₀.Nonempty ∧ Disjoint P₀ R₀ ∧
        omegaK G 4 P₀ R₀ = 5 ∧
        6 ≤ optCard (branchingLiteral mc G 4 P₀ R₀).ret := by
  let adjB : Fin 7 → Fin 7 → Bool := fun i j ↦
    i != j &&
    !((i == 1 && j == 3) || (i == 3 && j == 1) ||
      (i == 2 && j == 3) || (i == 3 && j == 2) ||
      (i == 1 && j == 4) || (i == 4 && j == 1) ||
      (i == 3 && j == 4) || (i == 4 && j == 3) ||
      (i == 0 && j == 5) || (i == 5 && j == 0) ||
      (i == 5 && j == 6) || (i == 6 && j == 5))
  let G : SimpleGraph (Fin 7) :=
    { Adj := fun i j ↦ adjB i j = true
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  let instDec : DecidableRel G.Adj := fun i j ↦
    inferInstanceAs (Decidable (adjB i j = true))
  let P₀ : Finset (Fin 7) := {0, 1, 2}
  let R₀ : Finset (Fin 7) := {3, 4, 5}
  have hme_calc : ∀ S : Finset (Fin 7),
      2 * missingEdges G S = ∑ u ∈ S, #(S.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) :=
    twice_missingEdges_eq_sum_nonNeighbors G
  refine ⟨G, instDec, P₀, R₀, by decide, by decide, ?_, ?_⟩
  · -- Prove omegaK G 4 P₀ R₀ = 5 cleanly without brute-force powerset enumeration.
    apply le_antisymm
    · refine omegaK_le_of_forall fun Q hQ ↦ ?_
      rcases isFeasibleSolution_iff.mp hQ with ⟨hQcl, hPD, hDPR⟩
      have h0D : (0 : Fin 7) ∈ maximalKDefectiveSet G Q := hPD (by decide)
      rcases mem_maximalKDefectiveSet.mp h0D with ⟨_, v0, hv0Q, hv0ne, hv0nadj⟩
      have hv0_eq : v0 = 5 := by
        clear hv0Q
        revert v0 hv0ne hv0nadj
        decide
      have h5Q : (5 : Fin 7) ∈ Q := hv0_eq ▸ hv0Q
      have h6notQ : (6 : Fin 7) ∉ Q := by
        intro h6Q
        have h6D : (6 : Fin 7) ∈ maximalKDefectiveSet G Q :=
          mem_maximalKDefectiveSet.mpr ⟨h6Q, 5, h5Q, by decide, by decide⟩
        have h6PR : (6 : Fin 7) ∈ P₀ ∪ R₀ := hDPR h6D
        exact absurd h6PR (by decide)
      have hQsub : Q ⊆ ({0, 1, 2, 3, 4, 5} : Finset (Fin 7)) := by
        intro x hxQ
        have hxne6 : x ≠ 6 := fun h ↦ h6notQ (h ▸ hxQ)
        clear hxQ
        revert x hxne6
        decide
      have hQneAll : Q ≠ ({0, 1, 2, 3, 4, 5} : Finset (Fin 7)) := by
        intro hEq
        have hme5 : missingEdges G ({0, 1, 2, 3, 4, 5} : Finset (Fin 7)) = 5 := by
          have h2 := hme_calc {0, 1, 2, 3, 4, 5}
          have hs : ∑ u ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 7)),
              #(({0, 1, 2, 3, 4, 5} : Finset (Fin 7)).filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) = 10 := by
            decide
          omega
        have hle4 : missingEdges G Q ≤ 4 := isKDefectiveClique_iff.mp hQcl
        rw [hEq, hme5] at hle4
        omega
      have hss : Q ⊂ ({0, 1, 2, 3, 4, 5} : Finset (Fin 7)) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hQsub, hQneAll⟩
      have hlt := Finset.card_lt_card hss
      have h6card : ({0, 1, 2, 3, 4, 5} : Finset (Fin 7)).card = 6 := by decide
      omega
    · let Q₀ : Finset (Fin 7) := {0, 1, 2, 3, 5}
      have hQ₀cl : IsKDefectiveClique G 4 Q₀ := by
        rw [isKDefectiveClique_iff]
        have h2 := hme_calc Q₀
        have hs : ∑ u ∈ Q₀, #(Q₀.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) = 6 := by decide
        omega
      have hQ₀feas : IsFeasibleSolution G 4 P₀ R₀ Q₀ := by
        rw [isFeasibleSolution_iff]
        refine ⟨hQ₀cl, ?_, ?_⟩
        · intro u hu
          rw [mem_maximalKDefectiveSet]
          revert u hu
          decide
        · intro u hu
          have huQ : u ∈ Q₀ := maximalKDefectiveSet_subset G Q₀ hu
          clear hu
          revert u huQ
          decide
      have hcard : Q₀.card = 5 := by decide
      exact hcard ▸ hQ₀feas.card_le_omegaK
  · -- Step 1: evaluate branchingLiteral at (P₀, R₀); unique argmax is 3.
    have hme_P₀ : missingEdges G P₀ = 0 := by
      have h2 := hme_calc P₀
      have hs : ∑ u ∈ P₀, #(P₀.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) = 0 := by decide
      omega
    have hgap_P₀ : residualGap G 4 P₀ = 4 := by
      rw [residualGap_eq, hme_P₀]
      norm_num
    have hP₀_notPrune :
        ¬ ((∃ u ∈ P₀, ∀ w ∈ P₀ ∪ R₀, w ≠ u → G.Adj u w) ∨ residualGap G 4 P₀ < 0) := by
      rw [hgap_P₀]
      decide
    have hP₀_notBase : ¬ (residualGap G 4 P₀ = 0 ∨ R₀ = ∅) := by
      rw [hgap_P₀]
      decide
    have hP₀_notRed : ¬ (∃ v ∈ R₀, ∀ w ∈ P₀ ∪ R₀, w ≠ v → G.Adj v w) := by decide
    have huniq3 : ∀ v ∈ R₀, vertexWeight G P₀ v = R₀.sup (vertexWeight G P₀) → v = 3 := by
      intro v hv hmax
      have h3 : vertexWeight G P₀ 3 = 2 := by rw [vertexWeight_eq]; decide
      have h4 : vertexWeight G P₀ 4 = 1 := by rw [vertexWeight_eq]; decide
      have h5 : vertexWeight G P₀ 5 = 1 := by rw [vertexWeight_eq]; decide
      have hsup : 2 ≤ R₀.sup (vertexWeight G P₀) :=
        h3 ▸ Finset.le_sup (f := vertexWeight G P₀) (by decide : (3 : Fin 7) ∈ R₀)
      have hv_cases : v = 3 ∨ v = 4 ∨ v = 5 := by
        clear hmax
        revert v hv
        decide
      rcases hv_cases with rfl | rfl | rfl <;> omega
    -- Step 2: evaluate branchingLiteral at (insert 3 P₀, R₀.erase 3); unique argmax is 4.
    let P₁ : Finset (Fin 7) := insert 3 P₀
    let R₁ : Finset (Fin 7) := R₀.erase 3
    have hme_P₁ : missingEdges G P₁ = 2 := by
      have h2 := hme_calc P₁
      have hs : ∑ u ∈ P₁, #(P₁.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) = 4 := by decide
      omega
    have hgap_P₁ : residualGap G 4 P₁ = 2 := by
      rw [residualGap_eq, hme_P₁]
      norm_num
    have hP₁_notPrune :
        ¬ ((∃ u ∈ P₁, ∀ w ∈ P₁ ∪ R₁, w ≠ u → G.Adj u w) ∨ residualGap G 4 P₁ < 0) := by
      rw [hgap_P₁]
      decide
    have hP₁_notBase : ¬ (residualGap G 4 P₁ = 0 ∨ R₁ = ∅) := by
      rw [hgap_P₁]
      decide
    have hP₁_notRed : ¬ (∃ v ∈ R₁, ∀ w ∈ P₁ ∪ R₁, w ≠ v → G.Adj v w) := by decide
    have huniq4 : ∀ v ∈ R₁, vertexWeight G P₁ v = R₁.sup (vertexWeight G P₁) → v = 4 := by
      intro v hv hmax
      have h4 : vertexWeight G P₁ 4 = 2 := by rw [vertexWeight_eq]; decide
      have h5 : vertexWeight G P₁ 5 = 1 := by rw [vertexWeight_eq]; decide
      have hsup : 2 ≤ R₁.sup (vertexWeight G P₁) :=
        h4 ▸ Finset.le_sup (f := vertexWeight G P₁) (by decide : (4 : Fin 7) ∈ R₁)
      have hv_cases : v = 4 ∨ v = 5 := by
        clear hmax
        revert v hv
        decide
      rcases hv_cases with rfl | rfl <;> omega
    -- Step 3: evaluate branchingLiteral at (insert 4 P₁, R₁.erase 4); r(P₂) = 0!
    let P₂ : Finset (Fin 7) := insert 4 P₁
    let R₂ : Finset (Fin 7) := R₁.erase 4
    have hme_P₂ : missingEdges G P₂ = 4 := by
      have h2 := hme_calc P₂
      have hs : ∑ u ∈ P₂, #(P₂.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) = 8 := by decide
      omega
    have hgap_P₂ : residualGap G 4 P₂ = 0 := by
      rw [residualGap_eq, hme_P₂]
      norm_num
    have hP₂_notPrune :
        ¬ ((∃ u ∈ P₂, ∀ w ∈ P₂ ∪ R₂, w ≠ u → G.Adj u w) ∨ residualGap G 4 P₂ < 0) := by
      rw [hgap_P₂]
      decide
    have hP₂_base : residualGap G 4 P₂ = 0 ∨ R₂ = ∅ := Or.inl hgap_P₂
    have hCN₂ : commonNeighbors G P₂ = {6} := by
      ext v
      rw [mem_commonNeighbors]
      revert v
      decide
    have hstep3 : optCard (branchingAux false mc G 4 P₂ R₂).ret = 6 := by
      rw [branchingAux]
      simp only [hP₂_notPrune, ↓reduceIte, hP₂_base, ↓reduceDIte, Bool.false_eq_true, false_and,
        optCard_some]
      have hdisj : Disjoint (mc.run G (commonNeighbors G P₂)).ret P₂ :=
        (Finset.disjoint_of_subset_right (mc.subset G (commonNeighbors G P₂))
          (disjoint_commonNeighbors G P₂)).symm
      rw [Finset.card_union_of_disjoint hdisj, mc.ret_card_eq_cliqueNum, hCN₂]
      have h1 : (G.induce (({6} : Finset (Fin 7)) : Set (Fin 7))).cliqueNum = 1 := by
        apply le_antisymm
        · obtain ⟨K, hK⟩ :=
            SimpleGraph.maximumClique_exists (G := G.induce (({6} : Finset (Fin 7)) : Set (Fin 7)))
          rw [← SimpleGraph.maximumClique_card_eq_cliqueNum K hK]
          exact le_trans (Finset.card_le_univ K) (by simp)
        · let S : Finset (({6} : Finset (Fin 7)) : Set (Fin 7)) := {⟨6, by simp⟩}
          have hcl : (G.induce (({6} : Finset (Fin 7)) : Set (Fin 7))).IsClique (S : Set _) := by
            simp [S]
          exact le_trans (by simp [S]) hcl.card_le_cliqueNum
      have hP₂card : P₂.card = 5 := by decide
      omega
    have hstep2 : 6 ≤ optCard (branchingAux false mc G 4 P₁ R₁).ret := by
      rw [branchingAux]
      simp only [hP₁_notPrune, ↓reduceIte, hP₁_notBase, ↓reduceDIte, hP₁_notRed]
      have hchoose4 :
          Classical.choose (show ∃ v ∈ R₁, vertexWeight G P₁ v = R₁.sup (vertexWeight G P₁) from by
            obtain ⟨v, hvR, hvmax⟩ := Finset.exists_mem_eq_sup R₁ (by decide) (vertexWeight G P₁)
            exact ⟨v, hvR, hvmax.symm⟩) = 4 := by
        have hsp := Classical.choose_spec
          (show ∃ v ∈ R₁, vertexWeight G P₁ v = R₁.sup (vertexWeight G P₁) from by
            obtain ⟨v, hvR, hvmax⟩ := Finset.exists_mem_eq_sup R₁ (by decide) (vertexWeight G P₁)
            exact ⟨v, hvR, hvmax.symm⟩)
        exact huniq4 _ hsp.1 hsp.2
      simp only [optCard_pickLarger]
      rw [hchoose4]
      exact le_trans (le_of_eq hstep3.symm) (le_max_left _ _)
    unfold branchingLiteral
    rw [branchingAux]
    simp only [hP₀_notPrune, ↓reduceIte, hP₀_notBase, ↓reduceDIte, hP₀_notRed]
    have hchoose3 :
        Classical.choose (show ∃ v ∈ R₀, vertexWeight G P₀ v = R₀.sup (vertexWeight G P₀) from by
          obtain ⟨v, hvR, hvmax⟩ := Finset.exists_mem_eq_sup R₀ (by decide) (vertexWeight G P₀)
          exact ⟨v, hvR, hvmax.symm⟩) = 3 := by
      have hsp := Classical.choose_spec
        (show ∃ v ∈ R₀, vertexWeight G P₀ v = R₀.sup (vertexWeight G P₀) from by
          obtain ⟨v, hvR, hvmax⟩ := Finset.exists_mem_eq_sup R₀ (by decide) (vertexWeight G P₀)
          exact ⟨v, hvR, hvmax.symm⟩)
      exact huniq3 _ hsp.1 hsp.2
    simp only [optCard_pickLarger]
    rw [hchoose3]
    exact le_trans hstep2 (le_max_left _ _)

/-- Polynomial-per-node costed version of Algorithm 1 (`branchingAux`), charging
`((Fintype.card V : ℝ) + 1) ^ 2` per recursive call to account for all polynomial per-node
operations (universal-vertex checks, $r(P)$ evaluation, $k$-defective set check, `commonNeighbors`,
and max-weight branching vertex selection). -/
noncomputable def branchingPolyTimed (checkDefSet : Bool) (mc : MaxCliqueSubroutine)
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P R : Finset V) :
    TimeM ℝ (Option (Finset V)) :=
  let nodeCost : ℝ := ((Fintype.card V : ℝ) + 1) ^ 2
  if (∃ u ∈ P, ∀ w ∈ P ∪ R, w ≠ u → G.Adj u w) ∨ residualGap G k P < 0 then
    ⟨none, nodeCost⟩
  else if hbase : residualGap G k P = 0 ∨ R = ∅ then
    if checkDefSet ∧ ¬ IsKDefectiveSet G k P then
      ⟨none, nodeCost⟩
    else
      let C := commonNeighbors G P
      let res := mc.run G C
      ⟨some (res.ret ∪ P), nodeCost + res.time⟩
  else if hred : ∃ v ∈ R, ∀ w ∈ P ∪ R, w ≠ v → G.Adj v w then
    let v := Classical.choose hred
    let r := branchingPolyTimed checkDefSet mc G k P (R.erase v)
    ⟨r.ret, nodeCost + r.time⟩
  else
    have hRne : R.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      exact fun h ↦ hbase (Or.inr h)
    have hex : ∃ v ∈ R, vertexWeight G P v = R.sup (vertexWeight G P) := by
      obtain ⟨v, hvR, hvmax⟩ := Finset.exists_mem_eq_sup R hRne (vertexWeight G P)
      exact ⟨v, hvR, hvmax.symm⟩
    let v := Classical.choose hex
    let r1 := branchingPolyTimed checkDefSet mc G k (insert v P) (R.erase v)
    let r2 := branchingPolyTimed checkDefSet mc G k P (R.erase v)
    ⟨pickLarger r1.ret r2.ret, nodeCost + r1.time + r2.time⟩
termination_by R.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem (Classical.choose_spec hred).1
  · exact Finset.card_erase_lt_of_mem (Classical.choose_spec hex).1
  · exact Finset.card_erase_lt_of_mem (Classical.choose_spec hex).1

/-- `branchingPolyTimed` returns the exact same candidate set as `branchingAux`, and its total
running time is at most `((Fintype.card V : ℝ) + 1) ^ 2 * (branchingAux ...).time`. -/
theorem branchingPolyTimed_spec (checkDefSet : Bool) (mc : MaxCliqueSubroutine)
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P R : Finset V) :
    (branchingPolyTimed checkDefSet mc G k P R).ret =
        (branchingAux checkDefSet mc G k P R).ret ∧
      (branchingPolyTimed checkDefSet mc G k P R).time ≤
        ((Fintype.card V : ℝ) + 1) ^ 2 * (branchingAux checkDefSet mc G k P R).time := by
  induction hn : R.card using Nat.strong_induction_on generalizing P R with
  | ind n ih =>
    rw [branchingPolyTimed, branchingAux]
    set nodeCost : ℝ := ((Fintype.card V : ℝ) + 1) ^ 2
    have hcost_ge1 : 1 ≤ nodeCost := by
      have hV : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
      dsimp [nodeCost]
      nlinarith
    split_ifs with hprune hbase hguard hred
    · exact ⟨rfl, by dsimp only; linarith⟩
    · exact ⟨rfl, by dsimp only; linarith⟩
    · dsimp only
      refine ⟨rfl, ?_⟩
      have hres_nn := mc.time_nonneg G (commonNeighbors G P)
      nlinarith
    · let v := Classical.choose hred
      have hvR : v ∈ R := (Classical.choose_spec hred).1
      have hlt : (R.erase v).card < n := hn ▸ Finset.card_erase_lt_of_mem hvR
      obtain ⟨hret, htime⟩ := ih (R.erase v).card hlt P (R.erase v) rfl
      refine ⟨hret, ?_⟩
      dsimp only
      linarith
    · have hex := exists_max_weight_of_not_base (G := G) (k := k) hbase
      let v := Classical.choose hex
      have hvR : v ∈ R := (Classical.choose_spec hex).1
      have hlt : (R.erase v).card < n := hn ▸ Finset.card_erase_lt_of_mem hvR
      obtain ⟨hret1, htime1⟩ := ih (R.erase v).card hlt (insert v P) (R.erase v) rfl
      obtain ⟨hret2, htime2⟩ := ih (R.erase v).card hlt P (R.erase v) rfl
      refine ⟨by dsimp only; rw [hret1, hret2], ?_⟩
      dsimp only
      linarith

/-- Running-time bound for `branchingPolyTimed`, explicitly including polynomial per-node
overhead alongside the exponential search tree and maximum-clique subroutine costs. -/
theorem branchingPolyTimed_time_le (checkDefSet : Bool) (mc : MaxCliqueSubroutine)
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P R : Finset V)
    (hdisj : Disjoint P R) :
    (branchingPolyTimed checkDefSet mc G k P R).time ≤
      ((Fintype.card V : ℝ) + 1) ^ 2 * ((R.card : ℝ) + 1) ^ (2 * k) *
        (1 + mc.const * (((commonNeighbors G P).card : ℝ) + 1) ^ mc.polyDeg *
          mc.gamma ^ (commonNeighbors G P).card) := by
  have hmul := (branchingPolyTimed_spec checkDefSet mc G k P R).2
  have haux := branchingAux_time_le checkDefSet mc G k P R hdisj
  have h1 := mul_le_mul_of_nonneg_left haux
    (by positivity : (0 : ℝ) ≤ ((Fintype.card V : ℝ) + 1) ^ 2)
  linarith [le_trans hmul h1]

/-- Nonnegativity of `(branchingAux checkDefSet mc G k P R).time`. -/
theorem branchingAux_time_nonneg (checkDefSet : Bool) (mc : MaxCliqueSubroutine)
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P R : Finset V) :
    0 ≤ (branchingAux checkDefSet mc G k P R).time := by
  induction hn : R.card using Nat.strong_induction_on generalizing P R with
  | ind n ih =>
    rw [branchingAux]
    split_ifs with hprune hbase hguard hred
    · norm_num
    · norm_num
    · have := mc.time_nonneg G (commonNeighbors G P)
      dsimp only
      linarith
    · let v := Classical.choose hred
      have hvR : v ∈ R := (Classical.choose_spec hred).1
      have hlt : (R.erase v).card < n := hn ▸ Finset.card_erase_lt_of_mem hvR
      have := ih (R.erase v).card hlt P (R.erase v) rfl
      dsimp only
      linarith
    · have hex := exists_max_weight_of_not_base (G := G) (k := k) hbase
      let v := Classical.choose hex
      have hvR : v ∈ R := (Classical.choose_spec hex).1
      have hlt : (R.erase v).card < n := hn ▸ Finset.card_erase_lt_of_mem hvR
      have h1 := ih (R.erase v).card hlt (insert v P) (R.erase v) rfl
      have h2 := ih (R.erase v).card hlt P (R.erase v) rfl
      dsimp only
      linarith

end BranchingAlgorithm

end Papers.arxiv_2407_16588
