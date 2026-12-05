module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Genis Mendoza, Pablo R.
   Baldivieso-Monasterios, Dario Bauso, George Konstantopoulos, "A Coalitional Game for
   Demand-Side Management in a Low-Voltage Resistive Micro-Grid with Multiple Electricity
   Retailers", arXiv:2407.10144v1, https://arxiv.org/abs/2407.10144. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10144.PermConvexCore

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coalition Subadditivity, Concavity, Core Refutation, and D_hp-Stability (`arXiv:2407.10144` III-D)

This module formalizes Section III-D of Genis Mendoza, Baldivieso-Monasterios, Bauso, and
Konstantopoulos (`arXiv:2407.10144v1`):

* **Subadditivity and concavity on retailer coalitions (Theorems 3–4)**:
  `microgridGame_subadditive_on_coalitions` (`p4thm:comps`) and
  `microgridGame_concavity_on_coalitions` (`p4thm:concavity`), handling both `r = s` and `r ≠ s`
  under repaired Assumption 2 (`IsViableCoalitions`).
* **Refutation of Theorem 5 (balancedness and core nonemptiness)**:
  `theorem5_not_isBalanced_of_pos_savings` proves that whenever `2 ≤ |R|` and at least one
  retailer coalition has strictly positive savings, the multiple-retailer game is not balanced
  and has an empty core; `theorem5_isBalanced_iff_forall_zero` proves that the game is balanced
  if and only if every coalition has worth zero; `theorem5_counterexample_witness` constructs a
  concrete 5-player micro-grid satisfying all standing hypotheses jointly while failing
  balancedness and having empty core.
* **`D_hp`-stability (Definition 2 and Theorem 6)**:
  `IsDhpStable`, its indexed-partition corollary `IsDhpStable.sum_le_of_indexed`, and
  `coalitions_isDhpStable` proving `D_hp`-stability of `{S_r}_{r ∈ R}` for `microgridGame`.

## Main declarations

* `Papers.arxiv_2407_10144.microgridGame_subadditive_on_coalitions`,
  `Papers.arxiv_2407_10144.microgridGame_concavity_on_coalitions`.
* `Papers.arxiv_2407_10144.theorem5_not_isBalanced_of_pos_savings`,
  `Papers.arxiv_2407_10144.theorem5_isBalanced_iff_forall_zero`,
  `Papers.arxiv_2407_10144.theorem5_counterexample_witness`.
* `Papers.arxiv_2407_10144.IsDhpStable`,
  `Papers.arxiv_2407_10144.IsDhpStable.sum_le_of_indexed`,
  `Papers.arxiv_2407_10144.coalitions_isDhpStable`.

## Source correspondence

* `root.tex`: Theorem 3 (`p4thm:comps`, `p4eq:subadd`),
  Theorem 4 (`p4thm:concavity`, `p4eq:concav`), Theorem 5 (`root.tex:435-440`),
  Definition 2 (`def:Dhp-stability`, `p4eq:cond1`, `p4eq:cond2`),
  Theorem 6 (`root.tex:483-508`).

## Formalization notes

* **Refuted Theorem 5 (`root.tex:435-440`)**: The paper conflates Rosen's continuous-strategy
  concave games with TU submodularity on `{S_r}_{r ∈ R}` (Theorem 4). Whenever `2 ≤ |R|`, the
  grand coalition has worth `0` while `{S_r}_{r ∈ R}` forms a partition of the players, so the
  game is unbalanced with empty core whenever any coalition achieves positive savings.
-/

public section

namespace Papers.arxiv_2407_10144

open scoped BigOperators

section CoalitionSubadditivityAndConcavity

variable {N : Type*}

/-- When at least two retailers exist, the grand coalition `Finset.univ` is not viable and thus
receives worth `0` in `microgridGame`. -/
theorem microgridGame_univ_eq_zero_of_two_le [Fintype N] [DecidableEq N] {R : Finset N}
    (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) (hR2 : 2 ≤ R.card) :
    microgridGame R G_net ω Finset.univ = 0 := by
  refine microgridGame_apply_of_not_viable R G_net ω ?_
  rw [isViableCoalitionSubset_iff, Finset.univ_inter]
  omega

/-- Under viable coalitions, any union `T.biUnion S` of `2 ≤ T.card` retailer coalitions (`T ⊆ R`)
contains at least two retailers and therefore receives worth `0` in `microgridGame`. -/
theorem microgridGame_biUnion_eq_zero_of_two_le [DecidableEq N] {R : Finset N}
    (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) {S : N → Finset N}
    (hv : IsViableCoalitions R S) {T : Finset N} (hTR : T ⊆ R) (hT2 : 2 ≤ T.card) :
    microgridGame R G_net ω (T.biUnion S) = 0 := by
  refine microgridGame_apply_of_not_viable R G_net ω ?_
  rw [isViableCoalitionSubset_iff]
  have hsub : T ⊆ T.biUnion S ∩ R := by
    intro r hrT
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨r, hrT, hv.mem_self (hTR hrT)⟩, hTR hrT⟩
  have hcard : 2 ≤ (T.biUnion S ∩ R).card := hT2.trans (Finset.card_le_card hsub)
  omega

/-- Under viable coalitions, the union `S r ∪ S s` of coalitions of distinct retailers `r ≠ s`
receives worth `0` in `microgridGame`. -/
theorem microgridGame_union_eq_zero_of_ne [DecidableEq N] {R : Finset N}
    (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) {S : N → Finset N}
    (hv : IsViableCoalitions R S) {r s : N} (hr : r ∈ R) (hs : s ∈ R) (hrs : r ≠ s) :
    microgridGame R G_net ω (S r ∪ S s) = 0 := by
  have hsub : ({r, s} : Finset N) ⊆ R :=
    Finset.insert_subset_iff.mpr ⟨hr, Finset.singleton_subset_iff.mpr hs⟩
  have heq : ({r, s} : Finset N).biUnion S = S r ∪ S s := by ext x; simp
  rw [← heq]
  exact microgridGame_biUnion_eq_zero_of_two_le G_net ω hv hsub (Finset.card_pair hrs).ge

/-- Theorem 3 (`p4thm:comps`, `p4eq:subadd`): under repaired Assumption 2 (`IsViableCoalitions`)
and root adjacency in each coalition, `microgridGame` is subadditive on `{S_r}_{r ∈ R}`,
handling both `r = s` and `r ≠ s`. -/
theorem microgridGame_subadditive_on_coalitions [DecidableEq N] {R : Finset N}
    (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) {S : N → Finset N}
    (hv : IsViableCoalitions R S)
    (hadj : ∀ r ∈ R, ∀ b ∈ (S r).erase r, (G_net r).Adj r b)
    {r s : N} (hr : r ∈ R) (hs : s ∈ R) :
    microgridGame R G_net ω (S r ∪ S s) ≤
      microgridGame R G_net ω (S s) + microgridGame R G_net ω (S r) := by
  have hr_nonneg : 0 ≤ microgridGame R G_net ω (S r) :=
    microgridGame_nonneg_of_viable R G_net ω hr ((isViableCoalitions_iff.mp hv).1 r hr) (hadj r hr)
  have hs_nonneg : 0 ≤ microgridGame R G_net ω (S s) :=
    microgridGame_nonneg_of_viable R G_net ω hs ((isViableCoalitions_iff.mp hv).1 s hs) (hadj s hs)
  by_cases hrs : r = s
  · subst hrs
    rw [Finset.union_self]
    linarith
  · rw [microgridGame_union_eq_zero_of_ne G_net ω hv hr hs hrs]
    linarith

/-- Theorem 4 (`p4thm:concavity`, `p4eq:concav`): under repaired Assumption 2
(`IsViableCoalitions`) and root adjacency in each coalition, `microgridGame` satisfies
`ν(S_r ∪ S_s) + ν(S_r ∩ S_s) ≤ ν(S_r) + ν(S_s)` for all `r, s ∈ R` (both `r = s` and `r ≠ s`). -/
theorem microgridGame_concavity_on_coalitions [DecidableEq N] {R : Finset N}
    (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) {S : N → Finset N}
    (hv : IsViableCoalitions R S)
    (hadj : ∀ r ∈ R, ∀ b ∈ (S r).erase r, (G_net r).Adj r b)
    {r s : N} (hr : r ∈ R) (hs : s ∈ R) :
    microgridGame R G_net ω (S r ∪ S s) + microgridGame R G_net ω (S r ∩ S s) ≤
      microgridGame R G_net ω (S r) + microgridGame R G_net ω (S s) := by
  by_cases hrs : r = s
  · subst hrs
    rw [Finset.union_self, Finset.inter_self]
  · have hr_nonneg : 0 ≤ microgridGame R G_net ω (S r) :=
      microgridGame_nonneg_of_viable R G_net ω hr ((isViableCoalitions_iff.mp hv).1 r hr)
        (hadj r hr)
    have hs_nonneg : 0 ≤ microgridGame R G_net ω (S s) :=
      microgridGame_nonneg_of_viable R G_net ω hs ((isViableCoalitions_iff.mp hv).1 s hs)
        (hadj s hs)
    have hinter : S r ∩ S s = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp ((isViableCoalitions_iff.mp hv).2 r hr s hs hrs)
    rw [microgridGame_union_eq_zero_of_ne G_net ω hv hr hs hrs, hinter,
      (microgridGame R G_net ω).val_empty]
    linarith

end CoalitionSubadditivityAndConcavity

section BalancednessRefutation

variable {N : Type*}

/-- Refutation of Theorem 5 (`root.tex:435-440`): with `2 ≤ |R|`, a covering viable family
`{S_r}_{r ∈ R}` with root adjacency, and at least one coalition achieving strictly positive savings,
the cooperative game `microgridGame R G_net ω` is not balanced and has an empty core. -/
theorem theorem5_not_isBalanced_of_pos_savings [Fintype N] [DecidableEq N] {R : Finset N}
    (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) {S : N → Finset N}
    (hR2 : 2 ≤ R.card) (hcov : IsCoalitionCovering R S) (hv : IsViableCoalitions R S)
    (hadj : ∀ r ∈ R, ∀ b ∈ (S r).erase r, (G_net r).Adj r b)
    (hpos : ∃ r₀ ∈ R, 0 < microgridGame R G_net ω (S r₀)) :
    ¬ (microgridGame R G_net ω).IsBalanced ∧ (microgridGame R G_net ω).core = ∅ := by
  classical
  let ν := microgridGame R G_net ω
  let w : Finset N → ℝ := fun X ↦ if ∃ r ∈ R, X = S r then 1 else 0
  have hS_inj : ∀ r ∈ R, ∀ s ∈ R, S r = S s → r = s := by
    intro r hr s hs hrs
    have hrS : r ∈ S s ∩ R := Finset.mem_inter.mpr ⟨hrs ▸ hv.mem_self hr, hr⟩
    rw [(isViableCoalitions_iff.mp hv).1 s hs, Finset.mem_singleton] at hrS
    exact hrS
  have hw_bal : GameTheory.IsBalancedWeights w := by
    rw [GameTheory.isBalancedWeights_iff]
    refine ⟨fun T ↦ by dsimp only [w]; split_ifs <;> norm_num, fun i ↦ ?_⟩
    obtain ⟨r, hr, hir⟩ := hcov.exists_retailer_mem i
    have huniq : ∀ T : Finset N, T ≠ S r → (if i ∈ T then w T else 0) = 0 := by
      intro T hTne
      by_cases hiT : i ∈ T
      · simp only [hiT, ↓reduceIte, w]
        split_ifs with hex
        · rcases hex with ⟨s, hs, rfl⟩
          by_cases hrs : r = s
          · subst hrs
            exact absurd rfl hTne
          · exact absurd hiT (Finset.disjoint_left.mp ((isViableCoalitions_iff.mp hv).2 r hr s hs
              hrs) hir)
        · rfl
      · simp [hiT]
    rw [Finset.sum_eq_single (S r) (fun T _ hTne ↦ huniq T hTne)
      (fun h ↦ absurd (Finset.mem_univ (S r)) h)]
    have hex : ∃ s ∈ R, S r = S s := ⟨r, hr, rfl⟩
    simp [w, hir, hex]
  have hsum_eq : ∑ T : Finset N, w T * ν T = ∑ r ∈ R, ν (S r) := by
    have h1 : ∀ T : Finset N, w T * ν T = if T ∈ R.image S then ν T else 0 := by
      intro T
      dsimp only [w]
      split_ifs with h₁ h₂ h₂
      · exact one_mul _
      · rcases h₁ with ⟨r, hr, rfl⟩
        exact absurd (Finset.mem_image.mpr ⟨r, hr, rfl⟩) h₂
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h₂
        exact absurd ⟨r, hr, rfl⟩ h₁
      · exact zero_mul _
    simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
    exact Finset.sum_image (fun r hr s hs hrs ↦ hS_inj r hr s hs hrs)
  have hsum_pos : 0 < ∑ r ∈ R, ν (S r) := by
    obtain ⟨r₀, hr₀, hr₀_pos⟩ := hpos
    exact Finset.sum_pos' (fun r hr ↦ microgridGame_nonneg_of_viable R G_net ω hr
      ((isViableCoalitions_iff.mp hv).1 r hr) (hadj r hr)) ⟨r₀, hr₀, hr₀_pos⟩
  have huniv : ν Finset.univ = 0 := microgridGame_univ_eq_zero_of_two_le G_net ω hR2
  have hnot_bal : ¬ ν.IsBalanced := by
    intro hbal
    have hle := (GameTheory.CooperativeGame.isBalanced_iff.mp hbal) w hw_bal
    linarith
  have hcore_empty : ν.core = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    exact hnot_bal ((ν.core_nonempty_iff_isBalanced).mp ⟨x, hx⟩)
  exact ⟨hnot_bal, hcore_empty⟩

/-- Exact characterization of balancedness for Theorem 5 (`root.tex:435-440`): when `R` and `B`
partition the players with `2 ≤ |R|` and every retailer is adjacent to every consumer in its cost
network, `microgridGame R G_net ω` is balanced if and only if its worth vanishes on all coalitions.
-/
theorem theorem5_isBalanced_iff_forall_zero [Fintype N] [DecidableEq N] {R B : Finset N}
    (hpart : IsRetailerConsumerPartition R B) (hR2 : 2 ≤ R.card)
    (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ)
    (hadj : ∀ r ∈ R, ∀ b ∈ B, (G_net r).Adj r b) :
    (microgridGame R G_net ω).IsBalanced ↔ ∀ X : Finset N, microgridGame R G_net ω X = 0 := by
  classical
  let ν := microgridGame R G_net ω
  have hnonneg : ∀ Y : Finset N, 0 ≤ ν Y := by
    intro Y
    by_cases hY : IsViableCoalitionSubset R Y
    · obtain ⟨r, hr, hYR⟩ := isViableCoalitionSubset_iff_exists_retailer.mp hY
      refine microgridGame_nonneg_of_viable R G_net ω hr hYR fun b hb ↦ ?_
      have hbY : b ∈ Y := Finset.mem_of_mem_erase hb
      have hbr : b ≠ r := Finset.ne_of_mem_erase hb
      have hbR : b ∉ R := by
        intro hb_mem
        have hb_inter : b ∈ Y ∩ R := Finset.mem_inter.mpr ⟨hbY, hb_mem⟩
        rw [hYR, Finset.mem_singleton] at hb_inter
        exact hbr hb_inter
      have hbU : b ∈ R ∪ B :=
        (isRetailerConsumerPartition_iff.mp hpart).1.symm ▸ Finset.mem_univ b
      exact hadj r hr b ((Finset.mem_union.mp hbU).resolve_left hbR)
    · rw [microgridGame_apply_of_not_viable R G_net ω hY]
  constructor
  · intro hbal X
    let w : Finset N → ℝ :=
      fun T ↦ (if T = X then 1 else 0) + (if T = Finset.univ \ X then 1 else 0)
    have hw_bal : GameTheory.IsBalancedWeights w := by
      rw [GameTheory.isBalancedWeights_iff]
      refine ⟨fun T ↦ by dsimp only [w]; positivity, fun i ↦ ?_⟩
      have hsplit : ∀ T : Finset N, (if i ∈ T then w T else 0) =
          (if T = X then (if i ∈ T then (1 : ℝ) else 0) else 0) +
            (if T = Finset.univ \ X then (if i ∈ T then (1 : ℝ) else 0) else 0) := fun T ↦ by
        dsimp only [w]; by_cases hi : i ∈ T <;> split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, Finset.mem_sdiff, true_and]
      by_cases hiX : i ∈ X <;> simp [hiX]
    have hsum_w : ∑ T : Finset N, w T * ν T = ν X + ν (Finset.univ \ X) := by
      have hsplit : ∀ T : Finset N, w T * ν T =
          (if T = X then ν T else 0) + (if T = Finset.univ \ X then ν T else 0) := fun T ↦ by
        dsimp only [w]; rw [add_mul]; congr 1 <;> split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    have huniv : ν Finset.univ = 0 := microgridGame_univ_eq_zero_of_two_le G_net ω hR2
    have hle := (GameTheory.CooperativeGame.isBalanced_iff.mp hbal) w hw_bal
    rw [hsum_w, huniv] at hle
    linarith [hnonneg X, hnonneg (Finset.univ \ X)]
  · intro hzero
    rw [GameTheory.CooperativeGame.isBalanced_iff]
    intro w _
    simp [hzero]

/-- Coalition assignment for the 5-player counterexample witness to Theorem 5:
`S 0 = {0, 2, 3, 4}`, `S 1 = {1}`, and `S r = ∅` for `r ∉ {0, 1}`. -/
def cexCoalition (r : Fin 5) : Finset (Fin 5) :=
  if r = 0 then {0, 2, 3, 4} else if r = 1 then {1} else ∅

lemma cexCoalition_def (r : Fin 5) :
    cexCoalition r = if r = 0 then {0, 2, 3, 4} else if r = 1 then {1} else ∅ := by
  rfl

@[simp]
lemma cexCoalition_apply (r : Fin 5) :
    cexCoalition r = if r = 0 then {0, 2, 3, 4} else if r = 1 then {1} else ∅ := by
  rfl

/-- Connected 5-player cost-network graph for the counterexample to Theorem 5, extending
`example1Graph` on `{0, 2, 3, 4}` (`0 ↦ 0, 2 ↦ 1, 3 ↦ 2, 4 ↦ 3`) with retailer `1` adjacent to
all other nodes. -/
def cexGraph : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ ¬((i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3))
  symm := ⟨fun _ _ ⟨hne, hno⟩ ↦
    ⟨hne.symm, fun h ↦ hno (h.elim (fun p ↦ Or.inr ⟨p.2, p.1⟩) (fun p ↦ Or.inl ⟨p.2, p.1⟩))⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma cexGraph_def :
    cexGraph =
      { Adj := fun i j ↦ i ≠ j ∧ ¬((i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3))
        symm := ⟨fun _ _ ⟨hne, hno⟩ ↦
          ⟨hne.symm, fun h ↦ hno (h.elim (fun p ↦ Or.inr ⟨p.2, p.1⟩)
            (fun p ↦ Or.inl ⟨p.2, p.1⟩))⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by
  rfl

@[simp]
lemma cexGraph_adj (i j : Fin 5) :
    cexGraph.Adj i j ↔ i ≠ j ∧ ¬((i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3)) := by
  rfl

/-- Symmetric strictly positive edge weights on `cexGraph`, matching `example1Weight` on
`{0, 2, 3, 4}` (`ω(0, 2) = 100`, `ω(0, 3) = 80`, `ω(0, 4) = 90`, `ω(2, 3) = 30`,
`ω(2, 4) = 40`) and assigning weight `50` to all other distinct pairs. -/
def cexWeight : Sym2 (Fin 5) → ℝ :=
  Sym2.lift ⟨fun x y ↦
    let a := min x.1 y.1
    let b := max x.1 y.1
    if a = 0 ∧ b = 2 then 100
    else if a = 0 ∧ b = 3 then 80
    else if a = 0 ∧ b = 4 then 90
    else if a = 2 ∧ b = 3 then 30
    else if a = 2 ∧ b = 4 then 40
    else if a = b then 0
    else 50, by
    intro x y
    simp only [min_comm, max_comm]⟩

lemma cexWeight_def :
    cexWeight =
      Sym2.lift ⟨fun x y : Fin 5 ↦
        let a := min x.1 y.1
        let b := max x.1 y.1
        if a = 0 ∧ b = 2 then 100
        else if a = 0 ∧ b = 3 then 80
        else if a = 0 ∧ b = 4 then 90
        else if a = 2 ∧ b = 3 then 30
        else if a = 2 ∧ b = 4 then 40
        else if a = b then 0
        else 50, by
        intro x y
        simp only [min_comm, max_comm]⟩ := by
  rfl

@[simp]
lemma cexWeight_apply (x y : Fin 5) :
    cexWeight s(x, y) =
      let a := min x.1 y.1
      let b := max x.1 y.1
      if a = 0 ∧ b = 2 then 100
      else if a = 0 ∧ b = 3 then 80
      else if a = 0 ∧ b = 4 then 90
      else if a = 2 ∧ b = 3 then 30
      else if a = 2 ∧ b = 4 then 40
      else if a = b then 0
      else 50 := by
  rfl

private lemma isSpanningTree_of_connected_of_card {W : Type*} [Fintype W]
    {H : SimpleGraph W} (T : Finset (Sym2 W)) (hTH : (T : Set (Sym2 W)) ⊆ H.edgeSet)
    (hconn : (SimpleGraph.fromEdgeSet (T : Set (Sym2 W))).Connected)
    (hcard : T.card + 1 = Fintype.card W) :
    H.IsSpanningTree (T : Set (Sym2 W)) := by
  classical
  let G_T := SimpleGraph.fromEdgeSet (T : Set (Sym2 W))
  let _ : Fintype G_T.edgeSet := inferInstance
  let e0 : Fin G_T.edgeFinset.card ≃ ↥G_T.edgeFinset := G_T.edgeFinset.equivFin.symm
  have hB : G_T.IsSpanningTree (G_T.kruskalFinset e0 : Set (Sym2 W)) :=
    hconn.isSpanningTree_kruskalFinset e0
  have hBsub : G_T.kruskalFinset e0 ⊆ T := by
    intro e he
    have heG : e ∈ G_T.edgeSet := hB.1 he
    have hdj : Disjoint (T : Set (Sym2 W)) Sym2.diagSet :=
      Set.disjoint_left.mpr fun _ hx ↦ H.not_isDiag_of_mem_edgeSet (hTH hx)
    have hedge : G_T.edgeSet = (T : Set (Sym2 W)) := by
      rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left.mpr hdj]
    rw [hedge] at heG
    exact Finset.mem_coe.mp heG
  have hBcard : (G_T.kruskalFinset e0).card = T.card := by
    have h1 := hB.card_add_one
    omega
  have hBeq : G_T.kruskalFinset e0 = T := Finset.eq_of_subset_of_card_le hBsub hBcard.ge
  refine ⟨hTH, ?_⟩
  rw [← hBeq]
  exact hB.2

/-- Connectivity of `cexGraph` on `Fin 5`. -/
theorem cexGraph_connected : cexGraph.Connected := by
  have hreach : ∀ x : Fin 5, cexGraph.Reachable 0 x := by
    intro x
    fin_cases x
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by rw [cexGraph_adj]; decide)
    · exact SimpleGraph.Adj.reachable (by rw [cexGraph_adj]; decide)
    · exact SimpleGraph.Adj.reachable (by rw [cexGraph_adj]; decide)
    · exact SimpleGraph.Adj.reachable (by rw [cexGraph_adj]; decide)
  exact { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨0⟩ }

/-- Spanning tree `{s(0, 3), s(3, 2), s(2, 4)}` shows
`cexGraph.mcstCost cexWeight {0, 2, 3, 4} ≤ 150`. -/
theorem cexGraph_mcstCost_le_150 :
    cexGraph.mcstCost cexWeight ({0, 2, 3, 4} : Finset (Fin 5)) ≤ 150 := by
  classical
  let U : Finset (Fin 5) := {0, 2, 3, 4}
  let v0 : ↥(U : Set (Fin 5)) := ⟨0, by decide⟩
  let v2 : ↥(U : Set (Fin 5)) := ⟨2, by decide⟩
  let v3 : ↥(U : Set (Fin 5)) := ⟨3, by decide⟩
  let v4 : ↥(U : Set (Fin 5)) := ⟨4, by decide⟩
  have h03_ne : v0 ≠ v3 := fun h ↦ by simp [v0, v3, Subtype.ext_iff] at h
  have h32_ne : v3 ≠ v2 := fun h ↦ by simp [v3, v2, Subtype.ext_iff] at h
  have h24_ne : v2 ≠ v4 := fun h ↦ by simp [v2, v4, Subtype.ext_iff] at h
  let T_ex : Finset (Sym2 ↥(U : Set (Fin 5))) := {s(v0, v3), s(v3, v2), s(v2, v4)}
  have hTH : (T_ex : Set _) ⊆ (cexGraph.induce (U : Set (Fin 5))).edgeSet := by
    intro e he
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | hmem
    · simp [cexGraph_adj, v0, v3]
    · rcases Finset.mem_insert.mp hmem with rfl | hmem2
      · simp [cexGraph_adj, v3, v2]
      · rw [Finset.mem_singleton.mp hmem2]
        simp [cexGraph_adj, v2, v4]
  have hTconn :
      (SimpleGraph.fromEdgeSet (T_ex : Set (Sym2 ↥(U : Set (Fin 5))))).Connected := by
    have h03 : (SimpleGraph.fromEdgeSet (T_ex : Set _)).Adj v0 v3 :=
      (SimpleGraph.fromEdgeSet_adj _).mpr ⟨by simp [T_ex], h03_ne⟩
    have h32 : (SimpleGraph.fromEdgeSet (T_ex : Set _)).Adj v3 v2 :=
      (SimpleGraph.fromEdgeSet_adj _).mpr ⟨by simp [T_ex], h32_ne⟩
    have h24 : (SimpleGraph.fromEdgeSet (T_ex : Set _)).Adj v2 v4 :=
      (SimpleGraph.fromEdgeSet_adj _).mpr ⟨by simp [T_ex], h24_ne⟩
    have hv : ∀ x : ↥(U : Set (Fin 5)),
        (SimpleGraph.fromEdgeSet (T_ex : Set (Sym2 ↥(U : Set (Fin 5))))).Reachable v0 x := by
      rintro ⟨x, hx⟩
      fin_cases x
      · exact SimpleGraph.Reachable.refl _
      · exact absurd hx (by decide)
      · exact (SimpleGraph.Adj.reachable h03).trans (SimpleGraph.Adj.reachable h32)
      · exact SimpleGraph.Adj.reachable h03
      · exact ((SimpleGraph.Adj.reachable h03).trans (SimpleGraph.Adj.reachable h32)).trans
          (SimpleGraph.Adj.reachable h24)
    exact { preconnected := fun x y ↦ (hv x).symm.trans (hv y), nonempty := ⟨v0⟩ }
  have hs_ne : ∀ {a b c d : Fin 5} {ha hb hc hd},
      s((⟨a, ha⟩ : ↥(U : Set (Fin 5))), ⟨b, hb⟩) = s(⟨c, hc⟩, ⟨d, hd⟩) → s(a, b) = s(c, d) :=
    fun h ↦ by simpa [Sym2.map_mk] using congrArg (Sym2.map Subtype.val) h
  have hne1 : s(v0, v3) ∉ ({s(v3, v2), s(v2, v4)} : Finset _) := by
    intro h
    rcases Finset.mem_insert.mp h with h1 | h1
    · exact absurd (hs_ne h1) (by decide)
    · exact absurd (hs_ne (Finset.mem_singleton.mp h1)) (by decide)
  have hne2 : s(v3, v2) ≠ s(v2, v4) := fun h ↦ absurd (hs_ne h) (by decide)
  have hTcard : T_ex.card + 1 = Fintype.card ↥(U : Set (Fin 5)) := by
    have hcU : Fintype.card ↥(U : Set (Fin 5)) = 4 := by decide
    rw [Finset.card_insert_of_notMem hne1, Finset.card_pair hne2, hcU]
  have hT : (cexGraph.induce (U : Set (Fin 5))).IsSpanningTree (T_ex : Set _) :=
    isSpanningTree_of_connected_of_card T_ex hTH hTconn hTcard
  refine le_trans (cexGraph.mcstCost_le_sum_of_isSpanningTree cexWeight hT) ?_
  rw [Finset.sum_insert hne1, Finset.sum_pair hne2]
  simp only [Sym2.map_mk, cexWeight_apply, v0, v2, v3, v4]
  norm_num

/-- Concrete 5-player counterexample witness refuting Theorem 5 (`root.tex:435-440`):
all standing hypotheses (`IsRetailerConsumerPartition`, `2 ≤ |R|`, `IsCoalitionCovering`,
`IsViableCoalitions`, connected graphs `G_net r` with strictly positive weights on every edge,
root adjacency in `B` and `(S r).erase r`, coalition savings `assumption4_coalition_savings`, and
admissible cost/utility functions on `[0, ∞)`) hold jointly, with `120 ≤ ν(S 0)` (`0 < ν(S 0)`),
yet `microgridGame` is not balanced and has empty core. -/
theorem theorem5_counterexample_witness :
    IsRetailerConsumerPartition ({0, 1} : Finset (Fin 5)) {2, 3, 4} ∧
      2 ≤ ({0, 1} : Finset (Fin 5)).card ∧
      IsCoalitionCovering ({0, 1} : Finset (Fin 5)) cexCoalition ∧
      IsViableCoalitions ({0, 1} : Finset (Fin 5)) cexCoalition ∧
      (∀ _r : Fin 5, cexGraph.Connected) ∧
      (∀ _r : Fin 5, ∀ e ∈ cexGraph.edgeSet, 0 < cexWeight e) ∧
      (∀ r ∈ ({0, 1} : Finset (Fin 5)), ∀ b ∈ ({2, 3, 4} : Finset (Fin 5)), cexGraph.Adj r b) ∧
      (∀ r ∈ ({0, 1} : Finset (Fin 5)), ∀ b ∈ (cexCoalition r).erase r, cexGraph.Adj r b) ∧
      (∀ r ∈ ({0, 1} : Finset (Fin 5)), ∀ b ∈ cexCoalition r,
        microgridGame ({0, 1} : Finset (Fin 5)) (fun _ ↦ cexGraph) (fun _ ↦ cexWeight) {r, b} ≤
          microgridGame ({0, 1} : Finset (Fin 5)) (fun _ ↦ cexGraph) (fun _ ↦ cexWeight)
            (cexCoalition r)) ∧
      (∀ r ∈ ({0, 1} : Finset (Fin 5)), ∀ α_r : ℝ, 0 ≤ α_r → ∀ lam : ℝ,
        IsAdmissibleCostOn (fun P ↦ retailerQuadCost α_r lam
          (microgridGame ({0, 1} : Finset (Fin 5)) (fun _ ↦ cexGraph) (fun _ ↦ cexWeight))
          P (cexCoalition r)) (Set.Ici 0)) ∧
      (∀ r ∈ ({0, 1} : Finset (Fin 5)), ∀ b ∈ ({2, 3, 4} : Finset (Fin 5)),
        ∀ α_b : ℝ, 0 ≤ α_b → ∀ κ_r δ_b : ℝ,
        IsAdmissibleUtilityOn (fun ζ ↦ consumerPowerUtil α_b κ_r δ_b
          (fun u v ↦ cexWeight s(u, v)) ζ r b) (Set.Ici 0)) ∧
      120 ≤ microgridGame ({0, 1} : Finset (Fin 5)) (fun _ ↦ cexGraph) (fun _ ↦ cexWeight)
        (cexCoalition 0) ∧
      0 < microgridGame ({0, 1} : Finset (Fin 5)) (fun _ ↦ cexGraph) (fun _ ↦ cexWeight)
        (cexCoalition 0) ∧
      ¬ (microgridGame ({0, 1} : Finset (Fin 5)) (fun _ ↦ cexGraph)
          (fun _ ↦ cexWeight)).IsBalanced ∧
      (microgridGame ({0, 1} : Finset (Fin 5)) (fun _ ↦ cexGraph)
        (fun _ ↦ cexWeight)).core = ∅ := by
  let R : Finset (Fin 5) := {0, 1}
  let G_net : Fin 5 → SimpleGraph (Fin 5) := fun _ ↦ cexGraph
  let ω : Fin 5 → Sym2 (Fin 5) → ℝ := fun _ ↦ cexWeight
  have hpart : IsRetailerConsumerPartition R {2, 3, 4} :=
    isRetailerConsumerPartition_iff.mpr ⟨by decide, by decide⟩
  have hR2 : 2 ≤ R.card := by decide
  have hcov : IsCoalitionCovering R cexCoalition :=
    isCoalitionCovering_iff.mpr (by decide)
  have hv : IsViableCoalitions R cexCoalition :=
    isViableCoalitions_iff.mpr ⟨by decide, fun r hr s hs hrs ↦ by
      fin_cases r <;> fin_cases s <;> simp at hr hs hrs <;> decide⟩
  have hpos_w : ∀ _r : Fin 5, ∀ e ∈ cexGraph.edgeSet, 0 < cexWeight e := by
    intro _ e he
    induction e using Sym2.ind with
    | _ x y =>
      have hne : x ≠ y := (cexGraph_adj x y).mp he |>.1
      fin_cases x <;> fin_cases y <;> simp only [cexWeight_apply] <;>
        first | exact absurd rfl hne | norm_num
  have hadjB : ∀ r ∈ R, ∀ b ∈ ({2, 3, 4} : Finset (Fin 5)), cexGraph.Adj r b := by
    intro r hr b hb
    rw [cexGraph_adj]
    fin_cases r <;> fin_cases b <;> simp [R] at hr hb <;> decide
  have hadjS : ∀ r ∈ R, ∀ b ∈ (cexCoalition r).erase r, cexGraph.Adj r b := by
    intro r hr b hb
    rw [cexGraph_adj]
    fin_cases r <;> fin_cases b <;> simp [R, cexCoalition_apply] at hr hb <;> decide
  have hsavings : ∀ r ∈ R, ∀ b ∈ cexCoalition r,
      microgridGame R G_net ω {r, b} ≤ microgridGame R G_net ω (cexCoalition r) := by
    intro r hr b hb
    exact assumption4_coalition_savings G_net ω hcov hv hr
      (fun u hu hur ↦ hadjS r hr u (Finset.mem_erase.mpr ⟨hur, hu⟩)) b hb
  have h120 : 120 ≤ microgridGame R G_net ω (cexCoalition 0) := by
    have h0R : (0 : Fin 5) ∈ R := by decide
    have hXR : cexCoalition 0 ∩ R = {0} := by decide
    have herase : (cexCoalition 0).erase 0 = {2, 3, 4} := by decide
    have hsum : ∑ b ∈ ({2, 3, 4} : Finset (Fin 5)), cexWeight s(0, b) = 270 := by
      rw [Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
        Finset.sum_insert (by decide : (3 : Fin 5) ∉ ({4} : Finset (Fin 5))),
        Finset.sum_singleton]
      simp only [cexWeight_apply]
      norm_num
    have hcost : cexGraph.mcstCost cexWeight (cexCoalition 0) ≤ 150 := by
      simpa [cexCoalition_apply] using cexGraph_mcstCost_le_150
    rw [microgridGame_apply_of_viable R G_net ω h0R hXR, herase]
    change (∑ b ∈ ({2, 3, 4} : Finset (Fin 5)), cexWeight s(0, b)) -
      cexGraph.mcstCost cexWeight (cexCoalition 0) ≥ 120
    linarith
  have hpos0 : 0 < microgridGame R G_net ω (cexCoalition 0) := by linarith
  obtain ⟨hnot_bal, hcore_empty⟩ :=
    theorem5_not_isBalanced_of_pos_savings G_net ω hR2 hcov hv hadjS ⟨0, by decide, hpos0⟩
  refine ⟨hpart, hR2, hcov, hv, fun _ ↦ cexGraph_connected, hpos_w, hadjB, hadjS, hsavings,
    fun r _ α_r hα lam ↦ (retailerQuadCost_admissibleOn_Ici hα lam _ _).2.2,
    fun r _ b _ α_b hα κ_r δ_b ↦ consumerPowerUtil_admissibleOn_Ici hα κ_r δ_b _ r b,
    h120, hpos0, hnot_bal, hcore_empty⟩

end BalancednessRefutation

section DhpStability

variable {N : Type*}

/-- Definition 2 (`def:Dhp-stability`, `root.tex:462-479`): the family `{S_r}_{r ∈ R}` is
`D_hp`-stable for cooperative game `(N, ν)` if:
1. for every `r ∈ R` and every partition `P` of `S_r` into pairwise disjoint subsets,
   `∑ T ∈ P, ν(T) ≤ ν(S_r)`;
2. for every subset `T ⊆ R` of retailers, `ν(⋃_{s ∈ T} S_s) ≤ ∑ s ∈ T, ν(S_s)`. -/
def IsDhpStable [DecidableEq N] (R : Finset N) (ν : Finset N → ℝ) (S : N → Finset N) : Prop :=
  (∀ r ∈ R, ∀ P : Finset (Finset N),
    (P : Set (Finset N)).PairwiseDisjoint id → P.biUnion id = S r →
    ∑ T ∈ P, ν T ≤ ν (S r)) ∧
    ∀ T ⊆ R, ν (T.biUnion S) ≤ ∑ s ∈ T, ν (S s)

lemma isDhpStable_def [DecidableEq N] (R : Finset N) (ν : Finset N → ℝ) (S : N → Finset N) :
    IsDhpStable R ν S =
      ((∀ r ∈ R, ∀ P : Finset (Finset N),
        (P : Set (Finset N)).PairwiseDisjoint id → P.biUnion id = S r →
        ∑ T ∈ P, ν T ≤ ν (S r)) ∧
        ∀ T ⊆ R, ν (T.biUnion S) ≤ ∑ s ∈ T, ν (S s)) := by
  rfl

@[simp]
lemma isDhpStable_iff [DecidableEq N] {R : Finset N} {ν : Finset N → ℝ} {S : N → Finset N} :
    IsDhpStable R ν S ↔
      (∀ r ∈ R, ∀ P : Finset (Finset N),
        (P : Set (Finset N)).PairwiseDisjoint id → P.biUnion id = S r →
        ∑ T ∈ P, ν T ≤ ν (S r)) ∧
        ∀ T ⊆ R, ν (T.biUnion S) ≤ ∑ s ∈ T, ν (S s) := by
  rfl

/-- Indexed-partition helper for Definition 2: if `{S_r}_{r ∈ R}` is `D_hp`-stable for a grounded
game (`ν ∅ = 0`), then for any finite indexed pairwise-disjoint partition `P : ι → Finset N` of
`S_r` (`r ∈ R`), `∑ j : ι, ν(P j) ≤ ν(S_r)`. -/
theorem IsDhpStable.sum_le_of_indexed [DecidableEq N] {R : Finset N} {ν : Finset N → ℝ}
    {S : N → Finset N} (hstab : IsDhpStable R ν S) (h0 : ν ∅ = 0) {r : N} (hr : r ∈ R)
    {ι : Type*} [Fintype ι] (P : ι → Finset N)
    (hdisj : Pairwise (Function.onFun Disjoint P)) (hcov : Finset.univ.biUnion P = S r) :
    ∑ j : ι, ν (P j) ≤ ν (S r) := by
  classical
  let I_pos : Finset ι := Finset.univ.filter fun j ↦ (P j).Nonempty
  let Q : Finset (Finset N) := I_pos.image P
  have hP_inj : Set.InjOn P (I_pos : Set ι) := by
    intro i hi j hj hij
    by_contra hne
    have hd := hdisj hne
    rw [Function.onFun, hij] at hd
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
    exact Finset.disjoint_left.mp hd hx hx
  have hQ_disj : (Q : Set (Finset N)).PairwiseDisjoint id := by
    intro T₁ hT₁ T₂ hT₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hT₁) with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hT₂) with ⟨j, _, rfl⟩
    exact hdisj (fun hij ↦ hne (congrArg P hij))
  have hQ_cov : Q.biUnion id = S r := by
    ext x
    simp only [Q, I_pos, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, id_eq, exists_exists_and_eq_and]
    rw [← hcov, Finset.mem_biUnion]
    constructor
    · rintro ⟨j, _, hx⟩
      exact ⟨j, Finset.mem_univ j, hx⟩
    · rintro ⟨j, _, hx⟩
      exact ⟨j, ⟨x, hx⟩, hx⟩
  have hsum_eq : ∑ j : ι, ν (P j) = ∑ T ∈ Q, ν T := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ι ↦ (P j).Nonempty)]
    have hzero :
        ∑ j ∈ Finset.univ.filter (fun j : ι ↦ ¬ (P j).Nonempty), ν (P j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : ¬ (P j).Nonempty := (Finset.mem_filter.mp hj).2
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, h0]
    dsimp only [Q]
    rw [hzero, add_zero, Finset.sum_image (fun i hi j hj hij ↦ hP_inj hi hj hij)]
  rw [hsum_eq]
  exact (isDhpStable_iff.mp hstab).1 r hr Q hQ_disj hQ_cov

/-- Theorem 6 (`root.tex:483-508`): under Assumption 1 (`IsCoalitionCovering`), repaired
Assumption 2 (`IsViableCoalitions`), and root adjacency in each coalition, the retailer coalitions
`{S_r}_{r ∈ R}` are `D_hp`-stable for `microgridGame R G_net ω`. -/
theorem coalitions_isDhpStable [Fintype N] [DecidableEq N] {R : Finset N}
    (G_net : N → SimpleGraph N) (ω : N → Sym2 N → ℝ) {S : N → Finset N}
    (_hcov : IsCoalitionCovering R S) (hv : IsViableCoalitions R S)
    (hadj : ∀ r ∈ R, ∀ b ∈ (S r).erase r, (G_net r).Adj r b) :
    IsDhpStable R (microgridGame R G_net ω) S := by
  rw [isDhpStable_iff]
  refine ⟨?_, ?_⟩
  · intro r hr P hdisj hcovP
    have hrS : r ∈ P.biUnion id := by
      rw [hcovP]
      exact hv.mem_self hr
    obtain ⟨T₀, hT₀, hrT₀⟩ := Finset.mem_biUnion.mp hrS
    have hzero : ∀ T ∈ P.erase T₀, microgridGame R G_net ω T = 0 := by
      intro T hT
      have hTP : T ∈ P := Finset.mem_of_mem_erase hT
      have hr_not : r ∉ T := Finset.disjoint_left.mp
        (hdisj (Finset.mem_coe.mpr hT₀) (Finset.mem_coe.mpr hTP)
          (Finset.ne_of_mem_erase hT).symm) hrT₀
      have hTS : T ⊆ S r := hcovP ▸ Finset.subset_biUnion_of_mem id hTP
      refine microgridGame_apply_of_not_viable R G_net ω ?_
      rw [isViableCoalitionSubset_iff, Finset.card_eq_one]
      rintro ⟨x, hx⟩
      have hxTR := Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)
      have hxS : x ∈ S r ∩ R := Finset.mem_inter.mpr ⟨hTS hxTR.1, hxTR.2⟩
      rw [(isViableCoalitions_iff.mp hv).1 r hr, Finset.mem_singleton] at hxS
      exact hr_not (hxS ▸ hxTR.1)
    have hsumP : ∑ T ∈ P, microgridGame R G_net ω T = microgridGame R G_net ω T₀ := by
      rw [← Finset.add_sum_erase P (microgridGame R G_net ω) hT₀,
        Finset.sum_eq_zero hzero, add_zero]
    have hT₀S : T₀ ⊆ S r := hcovP ▸ Finset.subset_biUnion_of_mem id hT₀
    have hT₀R : T₀ ∩ R = {r} := Finset.Subset.antisymm
      ((Finset.inter_subset_inter hT₀S Finset.Subset.rfl).trans
        ((isViableCoalitions_iff.mp hv).1 r hr).le)
      (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hrT₀, hr⟩))
    rw [hsumP]
    exact microgridGame_mono_of_viable R G_net ω hT₀S hr hT₀R
      ((isViableCoalitions_iff.mp hv).1 r hr) (hadj r hr)
  · intro T hTR
    by_cases hT0 : T = ∅
    · subst hT0; simp [(microgridGame R G_net ω).val_empty]
    · by_cases hT1 : T.card = 1
      · obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hT1; simp
      · have hT2 : 2 ≤ T.card := by
          have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT0); omega
        rw [microgridGame_biUnion_eq_zero_of_two_le G_net ω hv hTR hT2]
        exact Finset.sum_nonneg fun s hs ↦ microgridGame_nonneg_of_viable R G_net ω (hTR hs)
          ((isViableCoalitions_iff.mp hv).1 s (hTR hs)) (hadj s (hTR hs))

end DhpStability

end Papers.arxiv_2407_10144
