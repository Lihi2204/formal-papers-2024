module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Kaviani, Masoud Seddighin,
   AmirMohammad Shahrezaei, "Almost Envy-free Allocation of Indivisible Goods: A Tale of Two
   Valuations", arXiv:2407.05139, https://arxiv.org/abs/2407.05139. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05139.RestrictedP2Rule2
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 7 (`sec:8`) Update Rules 3 and 4

This module formalizes Update Rules 3 and 4 of Section 7 (`sec:8`) of Kaviani, Seddighin, and
Shahrezaei (`arXiv:2407.05139`):

* `remGoods`: the pool of goods still available to remaining agents `rem`.
* **Update Rule 3** (`Rule3Applicable`, `applyRule3`, `main.tex:759-805`):
  * **Lemma `\label{lem:U83}`** (`rule3_preserves_invariants`).
  * **Lemma `\label{no-se-1}`** (`rule3_no_strong_envy`).
* **Update Rule 4** (`posEnvyGraph_disjoint_cycles`, `cyclePerm`, `permuteBundles`, `applyRule4`,
  `main.tex:808-890`):
  * **Lemma `\label{lem:cycle}`** (`posEnvyGraph_disjoint_cycles`).
  * **Lemma `\label{lem:U84}`** (`rule4_preserves_invariants`).
  * **Lemma `\label{no-se-2}`** (`rule4_no_strong_envy`).
-/

public section

namespace Papers.arxiv_2407_05139

open Cslib.GameTheory.FairDivision.Indivisible

section Rules34

variable {n m : ℕ}

/-! ### Remaining goods and helper lemmas -/

/-- The set of all goods still available to the remaining agents `rem`: the pool together with the
current bundles of agents in `rem`. -/
def remGoods (rem : Finset (Fin n)) (A : BundleAllocation n m) : Finset (Fin m) :=
  pool A ∪ rem.biUnion A.bundle

theorem mem_remGoods {rem : Finset (Fin n)} {A : BundleAllocation n m} {g : Fin m} :
    g ∈ remGoods rem A ↔ ∀ s ∉ rem, g ∉ A.bundle s := by
  simp only [remGoods, Finset.mem_union, mem_pool, Finset.mem_biUnion]
  constructor
  · rintro (hpool | ⟨i, hi, hgi⟩) s hs hgs
    · exact hpool s hgs
    · have hsi : s ≠ i := fun h => hs (h ▸ hi)
      exact Finset.disjoint_left.1 (A.pairwiseDisjoint hsi) hgs hgi
  · intro h
    by_cases hex : ∃ i, g ∈ A.bundle i
    · obtain ⟨i, hgi⟩ := hex
      right
      refine ⟨i, ?_, hgi⟩
      by_contra hi
      exact h i hi hgi
    · left
      push Not at hex
      exact hex

theorem pool_subset_remGoods (rem : Finset (Fin n)) (A : BundleAllocation n m) :
    pool A ⊆ remGoods rem A :=
  Finset.subset_union_left

theorem bundle_subset_remGoods {rem : Finset (Fin n)} (A : BundleAllocation n m)
    {i : Fin n} (hi : i ∈ rem) : A.bundle i ⊆ remGoods rem A :=
  (Finset.subset_biUnion_of_mem A.bundle hi).trans Finset.subset_union_right

theorem remGoods_eq_of_outside_eq {rem : Finset (Fin n)} {A A' : BundleAllocation n m}
    (hout : ∀ s ∉ rem, A'.bundle s = A.bundle s) :
    remGoods rem A' = remGoods rem A := by
  ext g
  simp only [mem_remGoods]
  exact forall₂_congr fun s hs => by rw [hout s hs]

theorem remGoods_erase_eq_sdiff {rem : Finset (Fin n)} {A A' : BundleAllocation n m}
    {i : Fin n} (hout : ∀ s ∉ rem, A'.bundle s = A.bundle s) :
    remGoods (rem.erase i) A' = remGoods rem A \ A'.bundle i := by
  ext g
  simp only [mem_remGoods, Finset.mem_sdiff, Finset.mem_erase, not_and_or, not_not]
  constructor
  · intro h
    refine ⟨fun s hs => ?_, h i (Or.inl rfl)⟩
    rw [← hout s hs]
    exact h s (Or.inr hs)
  · rintro ⟨hrem, hni⟩ s (rfl | hs)
    · exact hni
    · rw [hout s hs]
      exact hrem s hs

theorem remGoods_erase_subset {rem : Finset (Fin n)} {A A' : BundleAllocation n m}
    {i : Fin n} (hout : ∀ s ∉ rem, A'.bundle s = A.bundle s) :
    remGoods (rem.erase i) A' ⊆ remGoods rem A := by
  rw [remGoods_erase_eq_sdiff hout]
  exact Finset.sdiff_subset

theorem p2RelevantPair_subset_self_erase {W : RestrictedAdditive n m}
    (hP2 : IsPQBounded W.toMonotoneValuation 2 ⊤) {rem : Finset (Fin n)}
    {i u : Fin n} {S : Finset (Fin m)} (hu : u ∈ rem.erase i)
    (hS : S ⊆ p2RelevantPair W rem Finset.univ u i) :
    S ⊆ p2RelevantPair W (rem.erase i) Finset.univ u u := by
  intro g hg
  have hui : u ≠ i := (Finset.mem_erase.1 hu).1
  have hgi := (mem_p2RelevantPair_ne hui).1 (hS hg)
  refine mem_p2RelevantPair_self.2 ⟨Finset.mem_univ g, hgi.2.1, fun k hk hku => ?_⟩
  have hkMem := Finset.mem_erase.1 hk
  exact weight_eq_zero_of_mem_p2RelevantPair hP2 hkMem.2 hku hkMem.1 (hS hg)

theorem p2RelevantPair_mono_erase {W : RestrictedAdditive n m} {rem : Finset (Fin n)}
    {i u j : Fin n} {S : Finset (Fin m)}
    (hS : S ⊆ p2RelevantPair W rem Finset.univ u j) :
    S ⊆ p2RelevantPair W (rem.erase i) Finset.univ u j := by
  intro g hg
  by_cases huj : u = j
  · subst huj
    have h := mem_p2RelevantPair_self.1 (hS hg)
    exact mem_p2RelevantPair_self.2
      ⟨h.1, h.2.1, fun k hk hku => h.2.2 k (Finset.mem_of_mem_erase hk) hku⟩
  · exact (mem_p2RelevantPair_ne huj).2 ((mem_p2RelevantPair_ne huj).1 (hS hg))

theorem bundleVal_relevantGoods_eq_p2RelevantPair {W : RestrictedAdditive n m}
    {rem : Finset (Fin n)} {S : Finset (Fin m)} {i k : Fin n} (hki : k ≠ i) :
    W.bundleVal k (relevantGoods W.toMonotoneValuation S i) =
      W.inherentVal (p2RelevantPair W rem S i k) := by
  rw [W.bundleVal_eq_inherentVal_relevantGoods]
  congr 1
  ext g
  simp only [W.mem_relevantGoods_iff, mem_p2RelevantPair_ne hki.symm]
  tauto

private theorem envyWeight_pos_of_nextOnPath_of_pathWeight_pos {V : MonotoneValuation n m ℝ}
    (hN : IsNormalized V) {A : BundleAllocation n m} {p : List (Fin n)} (hnd : p.Nodup)
    (hpos : 0 < pathWeight V A p) {u v : Fin n} (hnext : nextOnPath p u = some v) :
    0 < envyWeight V A u v := by
  obtain ⟨p₁, p₂, hp⟩ := (nextOnPath_eq_some_iff hnd).1 hnext
  rw [hp, pathWeight_append, pathWeight_cons_cons] at hpos
  by_contra hle
  have h0 : envyWeight V A u v = 0 :=
    le_antisymm (not_lt.1 hle) (envyWeight_nonneg hN A u v)
  rw [h0, zero_mul, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-! ### Update Rule 3 (`main.tex:759-805`) -/

/-- Applicability condition of Update Rule 3 (`main.tex:760`): some remaining agent `i ∈ rem`
values every other remaining agent's bundle at `0`. -/
def Rule3Applicable (W : RestrictedAdditive n m) (rem : Finset (Fin n))
    (A : BundleAllocation n m) : Prop :=
  ∃ i ∈ rem, ∀ j ∈ rem, j ≠ i → W.bundleVal i (A.bundle j) = 0

theorem rule3Applicable_iff {W : RestrictedAdditive n m} {rem : Finset (Fin n)}
    {A : BundleAllocation n m} :
    Rule3Applicable W rem A ↔
      ∃ i ∈ rem, ∀ j ∈ rem, j ≠ i → W.bundleVal i (A.bundle j) = 0 :=
  Iff.rfl

/-- Update Rule 3 (`main.tex:760`): agent `i` selects the more valuable of `A.bundle i` and
`relevantGoods W.toMonotoneValuation (pool A) i`, returning the other goods to the pool. -/
noncomputable def applyRule3 (W : RestrictedAdditive n m) (A : BundleAllocation n m)
    (i : Fin n) : BundleAllocation n m := by
  classical
  refine replaceBundle A i
    (if W.bundleVal i (relevantGoods W.toMonotoneValuation (pool A) i) ≤
        W.bundleVal i (A.bundle i) then
      A.bundle i
    else
      relevantGoods W.toMonotoneValuation (pool A) i) ?_
  split_ifs
  · exact Finset.subset_union_left
  · exact (relevantGoods_subset W.toMonotoneValuation (pool A) i).trans Finset.subset_union_right

theorem applyRule3_bundle_self (W : RestrictedAdditive n m) (A : BundleAllocation n m)
    (i : Fin n) :
    (applyRule3 W A i).bundle i =
      if W.bundleVal i (relevantGoods W.toMonotoneValuation (pool A) i) ≤
          W.bundleVal i (A.bundle i) then
        A.bundle i
      else
        relevantGoods W.toMonotoneValuation (pool A) i := by
  classical
  unfold applyRule3
  exact replaceBundle_self A i _ _

theorem applyRule3_bundle_ne (W : RestrictedAdditive n m) (A : BundleAllocation n m)
    {i k : Fin n} (hki : k ≠ i) :
    (applyRule3 W A i).bundle k = A.bundle k := by
  classical
  unfold applyRule3
  exact replaceBundle_ne A _ _ hki

/-- **Lemma `\label{lem:U83}`** (`main.tex:763-770`): applying Update Rule 3 on an agent `i ∈ rem`
with `∀ j ∈ rem, j ≠ i → W.bundleVal i (A.bundle j) = 0` preserves Properties `\ref{prop42}` and
`\ref{prop43}` on `rem.erase i`, preserves positive bundle values, strictly increases the potential
`pqraxPotential`, preserves the virtual value of every remaining agent `k ∈ rem.erase i`, and leaves
all bundles outside `rem` unchanged. -/
theorem rule3_preserves_invariants {W : RestrictedAdditive n m}
    (hP2 : IsPQBounded W.toMonotoneValuation 2 ⊤) {rem : Finset (Fin n)}
    {A : BundleAllocation n m} (h42 : Property42 W rem A) (h43 : Property43 W rem A)
    (hpos : ∀ k ∈ rem, 0 < W.bundleVal k (A.bundle k))
    {i : Fin n} (hi : i ∈ rem)
    (hzero : ∀ j ∈ rem, j ≠ i → W.bundleVal i (A.bundle j) = 0) :
    let rem' := rem.erase i
    let A' := applyRule3 W A i
    Property42 W rem' A' ∧
      Property43 W rem' A' ∧
      (∀ k ∈ rem', 0 < W.bundleVal k (A'.bundle k)) ∧
      Prod.Lex (· < ·) (· < ·) (pqraxPotential W rem A) (pqraxPotential W rem' A') ∧
      (∀ k ∈ rem', virtualValueOn W.toMonotoneValuation A' rem' k =
        virtualValueOn W.toMonotoneValuation A rem k) ∧
      (∀ k ∉ rem, A'.bundle k = A.bundle k) := by
  intro rem' A'
  have hAk : ∀ k ∈ rem', A'.bundle k = A.bundle k := fun k hk =>
    applyRule3_bundle_ne W A (Finset.mem_erase.1 hk).1
  have h42' : Property42 W rem' A' := by
    rw [property42_iff]
    intro k hk
    have hkMem := Finset.mem_erase.1 hk
    rw [hAk k hk]
    obtain ⟨j, hj, hsub⟩ := property42_iff.1 h42 k hkMem.2
    by_cases hji : j = i
    · subst hji
      exact ⟨k, hk, p2RelevantPair_subset_self_erase hP2 hk hsub⟩
    · exact ⟨j, Finset.mem_erase.2 ⟨hji, hj⟩, p2RelevantPair_mono_erase hsub⟩
  have hpos' : ∀ k ∈ rem', 0 < W.bundleVal k (A'.bundle k) := fun k hk => by
    rw [hAk k hk]
    exact hpos k (Finset.mem_of_mem_erase hk)
  have hpw_eq : ∀ q : List (Fin n), (∀ x ∈ q, x ∈ rem') →
      pathWeight W.toMonotoneValuation A' q = pathWeight W.toMonotoneValuation A q := by
    intro q
    induction q with
    | nil => intro _; rw [pathWeight_nil, pathWeight_nil]
    | cons a rest ih =>
      cases rest with
      | nil => intro _; rw [pathWeight_singleton, pathWeight_singleton]
      | cons b rest' =>
        intro hmem
        rw [pathWeight_cons_cons, pathWeight_cons_cons]
        have ha : a ∈ rem' := hmem a (by simp)
        have hb : b ∈ rem' := hmem b (by simp)
        have hew : envyWeight W.toMonotoneValuation A' a b =
            envyWeight W.toMonotoneValuation A a b := by
          rw [envyWeight_eq_div, envyWeight_eq_div, hAk a ha, hAk b hb]
        rw [hew, ih fun x hx => hmem x (List.mem_cons_of_mem a hx)]
  have hvv_eq : ∀ k ∈ rem', virtualValueOn W.toMonotoneValuation A' rem' k =
      virtualValueOn W.toMonotoneValuation A rem k := by
    intro k hk
    have hkMem := Finset.mem_erase.1 hk
    have hrank_eq : rankOn W.toMonotoneValuation A' rem' k =
        rankOn W.toMonotoneValuation A rem k := by
      apply le_antisymm
      · let q := rankPathOn W.toMonotoneValuation A' rem' k
        have hqMem := mem_simplePathsEndingAt.1
          (rankPathOn_mem (V := W.toMonotoneValuation) (A := A') hk)
        rw [← rankPathOn_weight (V := W.toMonotoneValuation) (A := A') hk, hpw_eq q hqMem.2.1]
        refine pathWeight_le_rankOn (mem_simplePathsEndingAt.2
          ⟨hqMem.1, fun x hx => Finset.mem_of_mem_erase (hqMem.2.1 x hx), hqMem.2.2⟩)
      · let p := rankPathOn W.toMonotoneValuation A rem k
        have hpMem := mem_simplePathsEndingAt.1
          (rankPathOn_mem (V := W.toMonotoneValuation) (A := A) hkMem.2)
        have hpNe : p ≠ [] := rankPathOn_ne_nil hkMem.2
        have hpW : pathWeight W.toMonotoneValuation A p = rankOn W.toMonotoneValuation A rem k :=
          rankPathOn_weight hkMem.2
        have hiNotP : i ∉ p := by
          intro hiP
          have hpLast : p.getLast hpNe = k := by
            have h := hpMem.2.2
            rw [List.getLast?_eq_some_getLast hpNe] at h
            exact Option.some.inj h
          have hiNeLast : i ≠ p.getLast hpNe := hpLast.symm ▸ hkMem.1.symm
          obtain ⟨v, hvP, hv⟩ := exists_nextOnPath_of_mem_ne_last hpNe hpMem.1 hiP hiNeLast
          have hvRem : v ∈ rem := hpMem.2.1 v hvP
          have hvi : v ≠ i := by
            intro hEq
            subst hEq
            obtain ⟨p₁, p₂, hE⟩ := (nextOnPath_eq_some_iff hpMem.1).1 hv
            rw [hE] at hpMem
            have hnd := hpMem.1
            rw [List.nodup_append] at hnd
            simp at hnd
          have hpPos : 0 < pathWeight W.toMonotoneValuation A p := by
            rw [hpW]; exact rankOn_pos hkMem.2
          have hewPos := envyWeight_pos_of_nextOnPath_of_pathWeight_pos W.isNormalized
            hpMem.1 hpPos hv
          rw [envyWeight_eq_div, AdditiveValuation.toMonotoneValuation_val, hzero v hvRem hvi,
            zero_div] at hewPos
          exact lt_irrefl 0 hewPos
        have hpRem' : ∀ x ∈ p, x ∈ rem' := fun x hx =>
          Finset.mem_erase.2 ⟨fun hEq => hiNotP (hEq ▸ hx), hpMem.2.1 x hx⟩
        rw [← hpW, ← hpw_eq p hpRem']
        exact pathWeight_le_rankOn (mem_simplePathsEndingAt.2 ⟨hpMem.1, hpRem', hpMem.2.2⟩)
    rw [virtualValueOn_eq_div, virtualValueOn_eq_div, hAk k hk, hrank_eq]
  have h43' : Property43 W rem' A' := by
    rw [property43_iff]
    intro u hu k hk g hg
    rw [hAk k hk, hvv_eq u hu]
    exact property43_iff.1 h43 u (Finset.mem_of_mem_erase hu) k (Finset.mem_of_mem_erase hk) g
      (hAk k hk ▸ hg)
  have hpot : Prod.Lex (· < ·) (· < ·) (pqraxPotential W rem A) (pqraxPotential W rem' A') := by
    rw [pqraxPotential_eq, pqraxPotential_eq]
    refine Prod.Lex.left _ _ ?_
    have hcard : rem'.card + 1 = rem.card := Finset.card_erase_add_one hi
    have hle : rem.card ≤ n := by
      calc rem.card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    omega
  have hout : ∀ k ∉ rem, A'.bundle k = A.bundle k := fun k hk =>
    applyRule3_bundle_ne W A (fun hEq => hk (hEq ▸ hi))
  exact ⟨h42', h43', hpos', hpot, hvv_eq, hout⟩

/-- **Lemma `\label{no-se-1}`** (`main.tex:772-805`): when agent `i ∈ rem` is satisfied by Update
Rule 3 (with Rule 2 inapplicable), `i` values the remaining goods `remGoods (rem.erase i) A'` at
most `W.bundleVal i (A'.bundle i)` (so `i` never envies any future bundle), and no remaining agent
`k ∈ rem.erase i` strongly envies `A'.bundle i` relative to `virtualValueOn`. -/
theorem rule3_no_strong_envy {W : RestrictedAdditive n m}
    (hP2 : IsPQBounded W.toMonotoneValuation 2 ⊤) {rem : Finset (Fin n)}
    {A : BundleAllocation n m} (h42 : Property42 W rem A) (h43 : Property43 W rem A)
    (hpos : ∀ k ∈ rem, 0 < W.bundleVal k (A.bundle k))
    (hnoR2 : ¬ Rule2Applicable W rem A)
    {i : Fin n} (hi : i ∈ rem)
    (hzero : ∀ j ∈ rem, j ≠ i → W.bundleVal i (A.bundle j) = 0) :
    let rem' := rem.erase i
    let A' := applyRule3 W A i
    W.bundleVal i (remGoods rem' A') ≤ W.bundleVal i (A'.bundle i) ∧
      ∀ k ∈ rem', ∀ g ∈ A'.bundle i,
        W.bundleVal k (A'.bundle i \ {g}) ≤ virtualValueOn W.toMonotoneValuation A' rem' k := by
  intro rem' A'
  obtain ⟨_, _, _, _, hvv_eq, hout⟩ :=
    rule3_preserves_invariants hP2 h42 h43 hpos hi hzero
  have hremEq : remGoods rem' A' = remGoods rem A \ A'.bundle i :=
    remGoods_erase_eq_sdiff hout
  have hrel_rem : ∀ g ∈ remGoods rem A, 0 < W.weight i g →
      g ∈ A.bundle i ∪ relevantGoods W.toMonotoneValuation (pool A) i := by
    intro g hg hwg
    rcases Finset.mem_union.1 hg with hpool | hbi
    · exact Finset.mem_union_right _ (W.mem_relevantGoods_iff.2 ⟨hpool, hwg⟩)
    · obtain ⟨j, hj, hgj⟩ := Finset.mem_biUnion.1 hbi
      by_cases hji : j = i
      · subst hji; exact Finset.mem_union_left _ hgj
      · exfalso
        have hz := hzero j hj hji
        have hle : W.weight i g ≤ W.bundleVal i (A.bundle j) := by
          rw [AdditiveValuation.bundleVal]
          exact Finset.single_le_sum (fun x _ => W.weight_nonneg i x) hgj
        linarith
  have hi_no_envy : W.bundleVal i (remGoods rem' A') ≤ W.bundleVal i (A'.bundle i) := by
    rw [hremEq]
    by_cases hcmp : W.bundleVal i (relevantGoods W.toMonotoneValuation (pool A) i) ≤
        W.bundleVal i (A.bundle i)
    · have hAi' : A'.bundle i = A.bundle i := by rw [applyRule3_bundle_self, ite_eq_left hcmp]
      rw [hAi']
      have hle_rel : W.bundleVal i (remGoods rem A \ A.bundle i) ≤
          W.bundleVal i (relevantGoods W.toMonotoneValuation (pool A) i) := by
        have hsub : (remGoods rem A \ A.bundle i).filter (fun g => 0 < W.weight i g) ⊆
            relevantGoods W.toMonotoneValuation (pool A) i := by
          intro g hg
          obtain ⟨hsdiff, hwg⟩ := Finset.mem_filter.1 hg
          obtain ⟨hremG, hnotAi⟩ := Finset.mem_sdiff.1 hsdiff
          rcases Finset.mem_union.1 (hrel_rem g hremG hwg) with hAi | hrel
          · exact absurd hAi hnotAi
          · exact hrel
        rw [AdditiveValuation.bundleVal, ← Finset.sum_filter_of_ne (p := fun g => 0 < W.weight i g)]
        · exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => W.weight_nonneg i x
        · intro x _ hne; exact lt_of_le_of_ne (W.weight_nonneg i x) (Ne.symm hne)
      exact hle_rel.trans hcmp
    · have hAi' : A'.bundle i = relevantGoods W.toMonotoneValuation (pool A) i := by
        rw [applyRule3_bundle_self, ite_eq_right hcmp]
      rw [hAi']
      have hle_Ai :
          W.bundleVal i (remGoods rem A \ relevantGoods W.toMonotoneValuation (pool A) i) ≤
            W.bundleVal i (A.bundle i) := by
        have hsub : (remGoods rem A \ relevantGoods W.toMonotoneValuation (pool A) i).filter
            (fun g => 0 < W.weight i g) ⊆ A.bundle i := by
          intro g hg
          obtain ⟨hsdiff, hwg⟩ := Finset.mem_filter.1 hg
          obtain ⟨hremG, hnotRel⟩ := Finset.mem_sdiff.1 hsdiff
          rcases Finset.mem_union.1 (hrel_rem g hremG hwg) with hAi | hrel
          · exact hAi
          · exact absurd hrel hnotRel
        rw [AdditiveValuation.bundleVal, ← Finset.sum_filter_of_ne (p := fun g => 0 < W.weight i g)]
        · exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => W.weight_nonneg i x
        · intro x _ hne; exact lt_of_le_of_ne (W.weight_nonneg i x) (Ne.symm hne)
      exact hle_Ai.trans (le_of_not_ge hcmp)
  have hothers_no_se : ∀ k ∈ rem', ∀ g ∈ A'.bundle i,
      W.bundleVal k (A'.bundle i \ {g}) ≤ virtualValueOn W.toMonotoneValuation A' rem' k := by
    intro k hk g hg
    have hkMem := Finset.mem_erase.1 hk
    rw [hvv_eq k hk]
    by_cases hcmp : W.bundleVal i (relevantGoods W.toMonotoneValuation (pool A) i) ≤
        W.bundleVal i (A.bundle i)
    · have hAi' : A'.bundle i = A.bundle i := by rw [applyRule3_bundle_self, ite_eq_left hcmp]
      rw [hAi'] at hg ⊢
      obtain ⟨j, hj, hsub⟩ := property42_iff.1 h42 i hi
      by_cases hkj : k = j
      · subst hkj
        have hval_pos : 0 < W.bundleVal k (A.bundle i) := by
          have hall : ∀ x ∈ A.bundle i, 0 < W.weight k x := fun x hx =>
            (weight_pos_of_mem_p2RelevantPair (hsub hx)).2
          rw [W.bundleVal_eq_inherentVal_of_forall_pos hall, ← h42.bundleVal_eq_inherentVal hi]
          exact hpos i hi
        have hedge : IsPosEnvyEdge W.toMonotoneValuation A k i := ⟨hkMem.1, hval_pos⟩
        have hvv_le := virtualValueOn_le_of_posReachable hP2 h42 hpos hkMem.2 hi
          (posReachable_single hkMem.2 hi hedge)
        have hle_i : W.bundleVal k (A.bundle i \ {g}) ≤
            virtualValueOn W.toMonotoneValuation A rem i := by
          calc W.bundleVal k (A.bundle i \ {g})
              ≤ W.inherentVal (A.bundle i \ {g}) := W.bundleVal_le_inherentVal k _
            _ = W.bundleVal i (A.bundle i \ {g}) := by
                symm
                refine W.bundleVal_eq_inherentVal_of_forall_pos fun x hx => ?_
                exact (weight_pos_of_mem_p2RelevantPair (hsub (Finset.mem_sdiff.1 hx).1)).1
            _ ≤ virtualValueOn W.toMonotoneValuation A rem i :=
                property43_iff.1 h43 i hi i hi g hg
        exact hle_i.trans hvv_le
      · have hzero_k : W.bundleVal k (A.bundle i \ {g}) = 0 :=
          W.bundleVal_eq_zero_of_forall_eq_zero fun x hx =>
            weight_eq_zero_of_mem_p2RelevantPair hP2 hkMem.2 hkMem.1 hkj
              (hsub (Finset.mem_sdiff.1 hx).1)
        rw [hzero_k, virtualValueOn_eq_div]
        exact div_nonneg (W.isNormalized.val_nonneg k _) (rankOn_pos hkMem.2).le
    · have hAi' : A'.bundle i = relevantGoods W.toMonotoneValuation (pool A) i := by
        rw [applyRule3_bundle_self, ite_eq_right hcmp]
      rw [hAi']
      have hno2k : W.inherentVal (p2RelevantPair W rem (pool A) k i) ≤
          virtualValueOn W.toMonotoneValuation A rem k := by
        by_contra hlt
        exact hnoR2 (rule2Applicable_iff.2 ⟨k, hkMem.2, i, hi, lt_of_not_ge hlt⟩)
      calc W.bundleVal k (relevantGoods W.toMonotoneValuation (pool A) i \ {g})
          ≤ W.bundleVal k (relevantGoods W.toMonotoneValuation (pool A) i) :=
            W.toMonotoneValuation.mono k Finset.sdiff_subset
        _ = W.inherentVal (p2RelevantPair W rem (pool A) i k) :=
            bundleVal_relevantGoods_eq_p2RelevantPair hkMem.1
        _ = W.inherentVal (p2RelevantPair W rem (pool A) k i) := by rw [p2RelevantPair_comm]
        _ ≤ virtualValueOn W.toMonotoneValuation A rem k := hno2k
  exact ⟨hi_no_envy, hothers_no_se⟩

/-! ### Update Rule 4 (`main.tex:808-890`) -/

/-- **Lemma `\label{lem:cycle}`** (`main.tex:811-816`): when `A` satisfies Property `\ref{prop42}`
on `rem` and Update Rule 3 is inapplicable, the positive envy graph `G_{0, A}` restricted to `rem`
is a disjoint union of directed cycles of length `≥ 2`, realized by a permutation
`σ : Equiv.Perm (Fin n)` fixing `remᶜ` with no fixed points on `rem`. -/
theorem posEnvyGraph_disjoint_cycles {W : RestrictedAdditive n m}
    (hP2 : IsPQBounded W.toMonotoneValuation 2 ⊤) {rem : Finset (Fin n)}
    {A : BundleAllocation n m} (h42 : Property42 W rem A)
    (hnoR3 : ¬ Rule3Applicable W rem A) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ u ∉ rem, σ u = u) ∧
      (∀ u ∈ rem, σ u ∈ rem ∧ σ u ≠ u) ∧
      (∀ u ∈ rem, ∀ v ∈ rem, IsPosEnvyEdge W.toMonotoneValuation A u v ↔ v = σ u) ∧
      (∀ u ∈ rem, A.bundle u ⊆ p2RelevantPair W rem Finset.univ u (σ.symm u)) := by
  classical
  let outE : Fin n → Finset (Fin n) := fun u =>
    rem.filter fun v => IsPosEnvyEdge W.toMonotoneValuation A u v
  let inE : Fin n → Finset (Fin n) := fun v =>
    rem.filter fun u => IsPosEnvyEdge W.toMonotoneValuation A u v
  have hout_ge : ∀ u ∈ rem, 1 ≤ (outE u).card := by
    intro u hu
    have hex : ∃ v ∈ rem, v ≠ u ∧ W.bundleVal u (A.bundle v) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hnoR3 (rule3Applicable_iff.2 ⟨u, hu, hall⟩)
    obtain ⟨v, hv, hvu, hne⟩ := hex
    have hpos_uv : 0 < W.bundleVal u (A.bundle v) :=
      lt_of_le_of_ne (W.isNormalized.val_nonneg u _) (Ne.symm hne)
    exact Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hv, hvu.symm, hpos_uv⟩⟩
  have hin_le : ∀ v ∈ rem, (inE v).card ≤ 1 := by
    intro v hv
    obtain ⟨j, hj, hsub⟩ := property42_iff.1 h42 v hv
    refine Finset.card_le_one.2 fun u₁ hu₁ u₂ hu₂ => ?_
    obtain ⟨hu₁Rem, hu₁v, hu₁Pos⟩ := Finset.mem_filter.1 hu₁
    obtain ⟨hu₂Rem, hu₂v, hu₂Pos⟩ := Finset.mem_filter.1 hu₂
    have hu₁j : u₁ = j := by
      by_contra hne
      have hz := W.bundleVal_eq_zero_of_forall_eq_zero fun x hx =>
        weight_eq_zero_of_mem_p2RelevantPair hP2 hu₁Rem hu₁v hne (hsub hx)
      rw [AdditiveValuation.toMonotoneValuation_val, hz] at hu₁Pos
      exact lt_irrefl 0 hu₁Pos
    have hu₂j : u₂ = j := by
      by_contra hne
      have hz := W.bundleVal_eq_zero_of_forall_eq_zero fun x hx =>
        weight_eq_zero_of_mem_p2RelevantPair hP2 hu₂Rem hu₂v hne (hsub hx)
      rw [AdditiveValuation.toMonotoneValuation_val, hz] at hu₂Pos
      exact lt_irrefl 0 hu₂Pos
    exact hu₁j.trans hu₂j.symm
  have hsum_eq : ∑ u ∈ rem, (outE u).card = ∑ v ∈ rem, (inE v).card := by
    simp only [outE, inE, Finset.card_filter]
    exact Finset.sum_comm
  have hcard_le_out : rem.card ≤ ∑ u ∈ rem, (outE u).card := by
    simpa using Finset.sum_le_sum fun u hu => hout_ge u hu
  have hin_le_card : ∑ v ∈ rem, (inE v).card ≤ rem.card := by
    simpa using Finset.sum_le_sum fun v hv => hin_le v hv
  have hout_sum_eq : ∑ u ∈ rem, (outE u).card = rem.card :=
    le_antisymm (hsum_eq ▸ hin_le_card) hcard_le_out
  have hout_eq_one : ∀ u ∈ rem, (outE u).card = 1 := by
    intro u hu
    by_contra hne
    have hgt : 2 ≤ (outE u).card := by have := hout_ge u hu; omega
    have hstrict : rem.card < ∑ w ∈ rem, (outE w).card := by
      calc rem.card = ∑ _ ∈ rem, 1 := by simp
        _ < ∑ w ∈ rem, (outE w).card :=
          Finset.sum_lt_sum (fun w hw => hout_ge w hw) ⟨u, hu, by omega⟩
    omega
  let f : Fin n → Fin n := fun u =>
    if hu : u ∈ rem then (Finset.card_eq_one.1 (hout_eq_one u hu)).choose else u
  have hf_out : ∀ u ∈ rem, f u ∈ rem ∧ IsPosEnvyEdge W.toMonotoneValuation A u (f u) := by
    intro u hu
    set x := (Finset.card_eq_one.1 (hout_eq_one u hu)).choose
    have hspec : outE u = {x} := (Finset.card_eq_one.1 (hout_eq_one u hu)).choose_spec
    have hmem : x ∈ outE u := hspec.symm ▸ Finset.mem_singleton_self x
    have hmem' : f u ∈ outE u := by
      dsimp only [f]
      rw [dite_eq_left hu]
      exact hmem
    exact Finset.mem_filter.1 hmem'
  have hf_unique : ∀ u ∈ rem, ∀ v ∈ rem, IsPosEnvyEdge W.toMonotoneValuation A u v ↔ v = f u := by
    intro u hu v hv
    have hspec := (Finset.card_eq_one.1 (hout_eq_one u hu)).choose_spec
    constructor
    · intro hedge
      have hvMem : v ∈ outE u := Finset.mem_filter.2 ⟨hv, hedge⟩
      rw [hspec, Finset.mem_singleton] at hvMem
      dsimp only [f]
      rw [dite_eq_left hu]
      exact hvMem
    · rintro rfl
      exact (hf_out u hu).2
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ hEq
    by_cases h1 : u₁ ∈ rem <;> by_cases h2 : u₂ ∈ rem
    · have hvMem : f u₁ ∈ rem := (hf_out u₁ h1).1
      have hu₁In : u₁ ∈ inE (f u₁) := Finset.mem_filter.2 ⟨h1, (hf_out u₁ h1).2⟩
      have hu₂In : u₂ ∈ inE (f u₁) := Finset.mem_filter.2 ⟨h2, hEq ▸ (hf_out u₂ h2).2⟩
      exact Finset.card_le_one.1 (hin_le _ hvMem) u₁ hu₁In u₂ hu₂In
    · exfalso
      have hfu1 : f u₁ ∈ rem := (hf_out u₁ h1).1
      have hfu2 : f u₂ = u₂ := by simp [f, h2]
      exact h2 (hfu2 ▸ hEq ▸ hfu1)
    · exfalso
      have hfu2 : f u₂ ∈ rem := (hf_out u₂ h2).1
      have hfu1 : f u₁ = u₁ := by simp [f, h1]
      exact h1 (hfu1 ▸ hEq.symm ▸ hfu2)
    · simpa [f, h1, h2] using hEq
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj)
  have hσ_apply : ∀ u, σ u = f u := fun _ => rfl
  refine ⟨σ, fun u hu => by simp [hσ_apply, f, hu],
    fun u hu => ⟨(hf_out u hu).1, (hf_out u hu).2.ne.symm⟩,
    fun u hu v hv => hf_unique u hu v hv, fun u hu => ?_⟩
  have hpre_mem : σ.symm u ∈ rem := by
    by_contra hnot
    have hfix : σ (σ.symm u) = σ.symm u := by simp [hσ_apply, f, hnot]
    rw [Equiv.apply_symm_apply] at hfix
    exact hnot (hfix ▸ hu)
  have hedge_pre : IsPosEnvyEdge W.toMonotoneValuation A (σ.symm u) u := by
    rw [hf_unique (σ.symm u) hpre_mem u hu]
    exact (Equiv.apply_symm_apply σ u).symm
  obtain ⟨j, hj, hsub⟩ := property42_iff.1 h42 u hu
  have hpre_eq_j : σ.symm u = j := by
    by_contra hne
    have hz := W.bundleVal_eq_zero_of_forall_eq_zero fun x hx =>
      weight_eq_zero_of_mem_p2RelevantPair hP2 hpre_mem hedge_pre.ne hne (hsub hx)
    have hpos_pre := hedge_pre.pos
    rw [AdditiveValuation.toMonotoneValuation_val, hz] at hpos_pre
    exact lt_irrefl 0 hpos_pre
  rwa [hpre_eq_j]

/-- Permuting bundles of a `BundleAllocation` by `τ : Equiv.Perm (Fin n)`: each agent `u` receives
the former bundle `A.bundle (τ u)`. -/
def permuteBundles (A : BundleAllocation n m) (τ : Equiv.Perm (Fin n)) :
    BundleAllocation n m where
  bundle u := A.bundle (τ u)
  pairwiseDisjoint _ _ huv := A.pairwiseDisjoint (τ.injective.ne huv)

theorem permuteBundles_bundle (A : BundleAllocation n m) (τ : Equiv.Perm (Fin n)) (u : Fin n) :
    (permuteBundles A τ).bundle u = A.bundle (τ u) := by
  simp [permuteBundles]

theorem pool_permuteBundles (A : BundleAllocation n m) (τ : Equiv.Perm (Fin n)) :
    pool (permuteBundles A τ) = pool A := by
  ext g
  simp only [mem_pool, permuteBundles_bundle]
  exact ⟨fun h v => by simpa using h (τ.symm v), fun h u => h (τ u)⟩

/-- Restriction of a permutation `σ` to the single cycle containing `i`, fixing all elements
outside that cycle. -/
noncomputable def cyclePerm (σ : Equiv.Perm (Fin n)) (i : Fin n) : Equiv.Perm (Fin n) := by
  classical
  refine
    { toFun := fun u => if σ.SameCycle i u then σ u else u
      invFun := fun u => if σ.SameCycle i u then σ.symm u else u
      left_inv := fun u => ?_
      right_inv := fun u => ?_ }
  · by_cases h : σ.SameCycle i u
    · have hσ : σ.SameCycle i (σ u) := Equiv.Perm.sameCycle_apply_right.2 h
      simp [h, hσ]
    · simp [h]
  · by_cases h : σ.SameCycle i u
    · have hσ : σ.SameCycle i (σ.symm u) := Equiv.Perm.sameCycle_symm_apply_right.2 h
      simp [h, hσ]
    · simp [h]

theorem cyclePerm_apply_of_sameCycle (σ : Equiv.Perm (Fin n)) {i u : Fin n}
    (h : σ.SameCycle i u) : cyclePerm σ i u = σ u := by
  classical
  simp [cyclePerm, h]

theorem cyclePerm_apply_of_not_sameCycle (σ : Equiv.Perm (Fin n)) {i u : Fin n}
    (h : ¬ σ.SameCycle i u) : cyclePerm σ i u = u := by
  classical
  simp [cyclePerm, h]

/-- Update Rule 4 (`main.tex:819`): given an agent `i ∈ rem` with `rankOn = 1` on a cycle of
`σ`, agent `i` selects the more valuable of `A.bundle i ∪ relevantGoods W (pool A) i` and
`A.bundle (σ i)`. In the first branch every other agent keeps their bundle; in the second branch
bundles shift along `i`'s cycle via `cyclePerm σ i` (resolving the minor index typo in
`main.tex:819`). -/
noncomputable def applyRule4 (W : RestrictedAdditive n m) (A : BundleAllocation n m)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : BundleAllocation n m := by
  classical
  exact if W.bundleVal i (A.bundle (σ i)) ≤
      W.bundleVal i (A.bundle i ∪ relevantGoods W.toMonotoneValuation (pool A) i) then
    replaceBundle A i (A.bundle i ∪ relevantGoods W.toMonotoneValuation (pool A) i)
      (Finset.union_subset_union_right (relevantGoods_subset W.toMonotoneValuation (pool A) i))
  else
    permuteBundles A (cyclePerm σ i)

theorem applyRule4_bundle_self (W : RestrictedAdditive n m) (A : BundleAllocation n m)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (applyRule4 W A σ i).bundle i =
      if W.bundleVal i (A.bundle (σ i)) ≤
          W.bundleVal i (A.bundle i ∪ relevantGoods W.toMonotoneValuation (pool A) i) then
        A.bundle i ∪ relevantGoods W.toMonotoneValuation (pool A) i
      else
        A.bundle (σ i) := by
  classical
  unfold applyRule4
  split_ifs
  · exact replaceBundle_self A i _ _
  · rw [permuteBundles_bundle, cyclePerm_apply_of_sameCycle σ (Equiv.Perm.SameCycle.refl σ i)]

private theorem posReachable_of_sameCycle {W : RestrictedAdditive n m} {rem : Finset (Fin n)}
    {A : BundleAllocation n m} {σ : Equiv.Perm (Fin n)}
    (hσ_mem : ∀ u ∈ rem, σ u ∈ rem ∧ σ u ≠ u)
    (hσ_edge : ∀ u ∈ rem, ∀ v ∈ rem, IsPosEnvyEdge W.toMonotoneValuation A u v ↔ v = σ u)
    {u v : Fin n} (hu : u ∈ rem) (hcyc : σ.SameCycle u v) :
    PosReachable W A rem u v := by
  obtain ⟨k, hk⟩ := hcyc.exists_nat_pow_eq
  rw [← hk]
  clear hk hcyc
  induction k with
  | zero => exact posReachable_refl W A rem u
  | succ k ih =>
    have hpow_mem : ∀ t : ℕ, (σ ^ t) u ∈ rem := by
      intro t
      induction t with
      | zero => exact hu
      | succ t iht =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (hσ_mem _ iht).1
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hcur : (σ ^ k) u ∈ rem := hpow_mem k
    have hnxt : σ ((σ ^ k) u) ∈ rem := (hσ_mem _ hcur).1
    have hedge : IsPosEnvyEdge W.toMonotoneValuation A ((σ ^ k) u) (σ ((σ ^ k) u)) :=
      (hσ_edge _ hcur _ hnxt).2 rfl
    exact posReachable_trans ih (posReachable_single hcur hnxt hedge)

private theorem mem_rem_of_sameCycle {rem : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hσ_out : ∀ u ∉ rem, σ u = u) {i u : Fin n} (hi : i ∈ rem) (hcyc : σ.SameCycle i u) :
    u ∈ rem := by
  by_contra hu
  have hfix : Function.IsFixedPt σ u := hσ_out u hu
  exact hu ((hcyc.eq_of_right hfix) ▸ hi)

/-- **Lemma `\label{lem:U84}`** (`main.tex:821-849`): applying Update Rule 4 on a rank-`1` agent
`i ∈ rem` in the cycle decomposition `σ` of `G_{0, A}` preserves Properties `\ref{prop42}` and
`\ref{prop43}` on `rem.erase i`, preserves positive bundle values, strictly increases
`pqraxPotential`, does not decrease `virtualValueOn` for any `k ∈ rem.erase i`, and leaves all
bundles outside `rem` unchanged. -/
theorem rule4_preserves_invariants {W : RestrictedAdditive n m}
    (hP2 : IsPQBounded W.toMonotoneValuation 2 ⊤) {rem : Finset (Fin n)}
    {A : BundleAllocation n m} (h42 : Property42 W rem A) (h43 : Property43 W rem A)
    (hpos : ∀ k ∈ rem, 0 < W.bundleVal k (A.bundle k))
    {σ : Equiv.Perm (Fin n)}
    (hσ_out : ∀ u ∉ rem, σ u = u)
    (hσ_mem : ∀ u ∈ rem, σ u ∈ rem ∧ σ u ≠ u)
    (hσ_edge : ∀ u ∈ rem, ∀ v ∈ rem, IsPosEnvyEdge W.toMonotoneValuation A u v ↔ v = σ u)
    (hσ_pair : ∀ u ∈ rem, A.bundle u ⊆ p2RelevantPair W rem Finset.univ u (σ.symm u))
    {i : Fin n} (hi : i ∈ rem) :
    let rem' := rem.erase i
    let A' := applyRule4 W A σ i
    Property42 W rem' A' ∧
      Property43 W rem' A' ∧
      (∀ k ∈ rem', 0 < W.bundleVal k (A'.bundle k)) ∧
      Prod.Lex (· < ·) (· < ·) (pqraxPotential W rem A) (pqraxPotential W rem' A') ∧
      (∀ k ∈ rem', virtualValueOn W.toMonotoneValuation A rem k ≤
        virtualValueOn W.toMonotoneValuation A' rem' k) ∧
      (∀ k ∉ rem, A'.bundle k = A.bundle k) := by
  intro rem' A'
  have hpot : Prod.Lex (· < ·) (· < ·) (pqraxPotential W rem A) (pqraxPotential W rem' A') := by
    rw [pqraxPotential_eq, pqraxPotential_eq]
    refine Prod.Lex.left _ _ ?_
    have hcard : rem'.card + 1 = rem.card := Finset.card_erase_add_one hi
    have hle : rem.card ≤ n := by
      calc rem.card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    omega
  have hσ_symm_mem : ∀ u ∈ rem, σ.symm u ∈ rem ∧ σ.symm u ≠ u := by
    intro u hu
    have hmem : σ.symm u ∈ rem := by
      by_contra hnot
      have hfix : σ (σ.symm u) = σ.symm u := hσ_out _ hnot
      rw [Equiv.apply_symm_apply] at hfix
      exact hnot (hfix ▸ hu)
    refine ⟨hmem, fun hEq => ?_⟩
    have hfix : σ u = u := by simpa [hEq] using Equiv.apply_symm_apply σ u
    exact (hσ_mem u hu).2 hfix
  by_cases hcmp : W.bundleVal i (A.bundle (σ i)) ≤
      W.bundleVal i (A.bundle i ∪ relevantGoods W.toMonotoneValuation (pool A) i)
  · -- Branch 1: `i` takes `A.bundle i ∪ relevantGoods W (pool A) i`; all other agents keep bundles.
    have hA'_ne : ∀ k ≠ i, A'.bundle k = A.bundle k := fun k hki => by
      classical
      dsimp only [A', applyRule4]
      rw [ite_eq_left hcmp]
      exact replaceBundle_ne A _ _ hki
    have h42' : Property42 W rem' A' := by
      rw [property42_iff]
      intro k hk
      have hkMem := Finset.mem_erase.1 hk
      rw [hA'_ne k hkMem.1]
      obtain ⟨j, hj, hsub⟩ := property42_iff.1 h42 k hkMem.2
      by_cases hji : j = i
      · subst hji
        exact ⟨k, hk, p2RelevantPair_subset_self_erase hP2 hk hsub⟩
      · exact ⟨j, Finset.mem_erase.2 ⟨hji, hj⟩, p2RelevantPair_mono_erase hsub⟩
    have hpos' : ∀ k ∈ rem', 0 < W.bundleVal k (A'.bundle k) := fun k hk => by
      rw [hA'_ne k (Finset.mem_erase.1 hk).1]
      exact hpos k (Finset.mem_of_mem_erase hk)
    have hreach_imp : ∀ {a b : Fin n}, PosReachable W A' rem' a b → PosReachable W A rem a b := by
      intro a b hr
      rw [posReachable_iff] at hr
      induction hr with
      | refl => exact posReachable_refl W A rem a
      | @tail b c _ hbc ih =>
        obtain ⟨hb, hc, hedge'⟩ := hbc
        have hbMem := Finset.mem_erase.1 hb
        have hcMem := Finset.mem_erase.1 hc
        have hedge : IsPosEnvyEdge W.toMonotoneValuation A b c := by
          refine ⟨hedge'.ne, ?_⟩
          have hv := hedge'.pos
          rwa [AdditiveValuation.toMonotoneValuation_val, hA'_ne c hcMem.1] at hv
        exact posReachable_trans ih (posReachable_single hbMem.2 hcMem.2 hedge)
    have hvv_ge : ∀ k ∈ rem', virtualValueOn W.toMonotoneValuation A rem k ≤
        virtualValueOn W.toMonotoneValuation A' rem' k := by
      intro k hk
      obtain ⟨hvk'Eq, hr'Reach⟩ := virtualValueOn_eq_inherentVal_rootOn hP2 h42' hpos' hk
      set r' := rootOn W.toMonotoneValuation A' rem' k
      have hr'Mem : r' ∈ rem' := rootOn_mem hk
      have hr'Rem : r' ∈ rem := Finset.mem_of_mem_erase hr'Mem
      have hreachA : PosReachable W A rem r' k := hreach_imp hr'Reach
      calc virtualValueOn W.toMonotoneValuation A rem k
          ≤ W.inherentVal (A.bundle r') :=
            virtualValueOn_le_inherentVal_of_posReachable hP2 h42 hpos hr'Rem
              (Finset.mem_of_mem_erase hk) hreachA
        _ = W.inherentVal (A'.bundle r') := by rw [hA'_ne r' (Finset.mem_erase.1 hr'Mem).1]
        _ = virtualValueOn W.toMonotoneValuation A' rem' k := hvk'Eq.symm
    have h43' : Property43 W rem' A' := by
      refine property43_of_self_bound hP2 h42' hpos' fun k hk g hg => ?_
      have hkMem := Finset.mem_erase.1 hk
      rw [hA'_ne k hkMem.1] at hg ⊢
      have hrel : W.inherentVal (A.bundle k \ {g}) = W.bundleVal k (A.bundle k \ {g}) := by
        symm
        refine W.bundleVal_eq_inherentVal_of_forall_pos fun x hx => ?_
        have hxRel := h42.relevantGoods_eq hkMem.2 ▸ (Finset.mem_sdiff.1 hx).1
        exact (W.mem_relevantGoods_iff.1 hxRel).2
      calc W.inherentVal (A.bundle k \ {g})
          = W.bundleVal k (A.bundle k \ {g}) := hrel
        _ ≤ virtualValueOn W.toMonotoneValuation A rem k :=
            property43_iff.1 h43 k hkMem.2 k hkMem.2 g hg
        _ ≤ virtualValueOn W.toMonotoneValuation A' rem' k := hvv_ge k hk
    have hout : ∀ k ∉ rem, A'.bundle k = A.bundle k := fun k hk =>
      hA'_ne k (fun hEq => hk (hEq ▸ hi))
    exact ⟨h42', h43', hpos', hpot, hvv_ge, hout⟩
  · -- Branch 2: bundles rotate along `i`'s cycle via `cyclePerm σ i`.
    have hA'_eq : A' = permuteBundles A (cyclePerm σ i) := by
      classical
      dsimp only [A', applyRule4]
      exact ite_eq_right hcmp
    have hA'_cyc : ∀ u, σ.SameCycle i u → A'.bundle u = A.bundle (σ u) := fun u hu => by
      rw [hA'_eq, permuteBundles_bundle, cyclePerm_apply_of_sameCycle σ hu]
    have hA'_not : ∀ u, ¬ σ.SameCycle i u → A'.bundle u = A.bundle u := fun u hu => by
      rw [hA'_eq, permuteBundles_bundle, cyclePerm_apply_of_not_sameCycle σ hu]
    have h42' : Property42 W rem' A' := by
      rw [property42_iff]
      intro k hk
      have hkMem := Finset.mem_erase.1 hk
      by_cases hcyc : σ.SameCycle i k
      · rw [hA'_cyc k hcyc]
        have hσkMem : σ k ∈ rem := (hσ_mem k hkMem.2).1
        have hsub : A.bundle (σ k) ⊆ p2RelevantPair W rem Finset.univ k (σ k) := by
          have h := hσ_pair (σ k) hσkMem
          rw [Equiv.symm_apply_apply, p2RelevantPair_comm] at h
          exact h
        by_cases hσki : σ k = i
        · have hsub' : A.bundle (σ k) ⊆ p2RelevantPair W rem Finset.univ k i := fun x hx =>
            hσki ▸ hsub hx
          exact ⟨k, hk, p2RelevantPair_subset_self_erase hP2 hk hsub'⟩
        · exact ⟨σ k, Finset.mem_erase.2 ⟨hσki, hσkMem⟩, p2RelevantPair_mono_erase hsub⟩
      · rw [hA'_not k hcyc]
        have hpreMem := (hσ_symm_mem k hkMem.2).1
        have hpreNeI : σ.symm k ≠ i := fun hEq =>
          hcyc (hEq ▸ (Equiv.Perm.sameCycle_symm_apply_right.2
            (Equiv.Perm.SameCycle.refl σ k)).symm)
        exact ⟨σ.symm k, Finset.mem_erase.2 ⟨hpreNeI, hpreMem⟩,
          p2RelevantPair_mono_erase (hσ_pair k hkMem.2)⟩
    have hpos' : ∀ k ∈ rem', 0 < W.bundleVal k (A'.bundle k) := by
      intro k hk
      have hkMem := Finset.mem_erase.1 hk
      by_cases hcyc : σ.SameCycle i k
      · rw [h42'.bundleVal_eq_inherentVal hk, hA'_cyc k hcyc,
          ← h42.bundleVal_eq_inherentVal (hσ_mem k hkMem.2).1]
        exact hpos (σ k) (hσ_mem k hkMem.2).1
      · rw [hA'_not k hcyc]
        exact hpos k hkMem.2
    have hedge_step : ∀ {a b : Fin n}, a ∈ rem' → b ∈ rem' →
        IsPosEnvyEdge W.toMonotoneValuation A' a b →
        (σ.SameCycle i a ↔ σ.SameCycle i b) ∧
          (¬ σ.SameCycle i b → IsPosEnvyEdge W.toMonotoneValuation A a b) := by
      intro a b ha hb hedge'
      have haMem := Finset.mem_erase.1 ha
      have hbMem := Finset.mem_erase.1 hb
      by_cases hcb : σ.SameCycle i b
      · have hpos_ab : 0 < W.bundleVal a (A.bundle (σ b)) := by
          have hv := hedge'.pos
          rwa [AdditiveValuation.toMonotoneValuation_val, hA'_cyc b hcb] at hv
        have hσbMem : σ b ∈ rem := (hσ_mem b hbMem.2).1
        have hsub : A.bundle (σ b) ⊆ p2RelevantPair W rem Finset.univ b (σ b) := by
          have h := hσ_pair (σ b) hσbMem
          rw [Equiv.symm_apply_apply, p2RelevantPair_comm] at h
          exact h
        have ha_eq : a = σ b := by
          by_contra hne
          have hz := W.bundleVal_eq_zero_of_forall_eq_zero fun x hx =>
            weight_eq_zero_of_mem_p2RelevantPair hP2 haMem.2 hedge'.ne hne (hsub hx)
          exact lt_irrefl 0 (hz ▸ hpos_ab)
        refine ⟨⟨fun _ => hcb, fun _ => ha_eq ▸ Equiv.Perm.sameCycle_apply_right.2 hcb⟩,
          fun hn => absurd hcb hn⟩
      · have hAb : A'.bundle b = A.bundle b := hA'_not b hcb
        have hsub := hσ_pair b hbMem.2
        have hpos_ab : 0 < W.bundleVal a (A.bundle b) := by
          have hv := hedge'.pos
          rwa [AdditiveValuation.toMonotoneValuation_val, hAb] at hv
        have ha_eq : a = σ.symm b := by
          by_contra hne
          have hz := W.bundleVal_eq_zero_of_forall_eq_zero fun x hx =>
            weight_eq_zero_of_mem_p2RelevantPair hP2 haMem.2 hedge'.ne hne (hsub hx)
          exact lt_irrefl 0 (hz ▸ hpos_ab)
        have hca : ¬ σ.SameCycle i a := by
          rw [ha_eq, Equiv.Perm.sameCycle_symm_apply_right]; exact hcb
        refine ⟨⟨fun h => absurd h hca, fun h => absurd h hcb⟩, fun _ => ⟨hedge'.ne, hpos_ab⟩⟩
    have hreach_prop : ∀ {a b : Fin n}, PosReachable W A' rem' a b →
        (σ.SameCycle i a ↔ σ.SameCycle i b) ∧
          (¬ σ.SameCycle i b → PosReachable W A rem a b) := by
      intro a b hr
      rw [posReachable_iff] at hr
      induction hr with
      | refl => exact ⟨Iff.rfl, fun _ => posReachable_refl W A rem a⟩
      | @tail b c _ hbc ih =>
        obtain ⟨hb, hc, hedge'⟩ := hbc
        obtain ⟨hiff, horig⟩ := hedge_step hb hc hedge'
        refine ⟨ih.1.trans hiff, fun hnc => ?_⟩
        have hnb : ¬ σ.SameCycle i b := fun hbC => hnc (hiff.1 hbC)
        exact posReachable_trans (ih.2 hnb)
          (posReachable_single (Finset.mem_of_mem_erase hb) (Finset.mem_of_mem_erase hc)
            (horig hnc))
    have hvv_sameCycle : ∀ {u v : Fin n}, u ∈ rem → v ∈ rem → σ.SameCycle u v →
        virtualValueOn W.toMonotoneValuation A rem u =
          virtualValueOn W.toMonotoneValuation A rem v := by
      intro u v hu hv hcyc
      exact le_antisymm
        (virtualValueOn_le_of_posReachable hP2 h42 hpos hv hu
          (posReachable_of_sameCycle hσ_mem hσ_edge hv hcyc.symm))
        (virtualValueOn_le_of_posReachable hP2 h42 hpos hu hv
          (posReachable_of_sameCycle hσ_mem hσ_edge hu hcyc))
    have hvv_ge : ∀ k ∈ rem', virtualValueOn W.toMonotoneValuation A rem k ≤
        virtualValueOn W.toMonotoneValuation A' rem' k := by
      intro k hk
      have hkMem := Finset.mem_erase.1 hk
      obtain ⟨hvk'Eq, hr'Reach⟩ := virtualValueOn_eq_inherentVal_rootOn hP2 h42' hpos' hk
      set r' := rootOn W.toMonotoneValuation A' rem' k
      have hr'Mem : r' ∈ rem' := rootOn_mem hk
      have hr'Rem : r' ∈ rem := Finset.mem_of_mem_erase hr'Mem
      obtain ⟨hcycIff, hreachOrig⟩ := hreach_prop hr'Reach
      by_cases hck : σ.SameCycle i k
      · have hcr' : σ.SameCycle i r' := hcycIff.2 hck
        have hσr'Rem : σ r' ∈ rem := (hσ_mem r' hr'Rem).1
        have hcyc_kl : σ.SameCycle k (σ r') :=
          hck.symm.trans (Equiv.Perm.sameCycle_apply_right.2 hcr')
        calc virtualValueOn W.toMonotoneValuation A rem k
            = virtualValueOn W.toMonotoneValuation A rem (σ r') :=
              hvv_sameCycle hkMem.2 hσr'Rem hcyc_kl
          _ ≤ W.inherentVal (A.bundle (σ r')) :=
              virtualValueOn_le_inherentVal_of_posReachable hP2 h42 hpos hσr'Rem hσr'Rem
                (posReachable_refl W A rem (σ r'))
          _ = W.inherentVal (A'.bundle r') := by rw [hA'_cyc r' hcr']
          _ = virtualValueOn W.toMonotoneValuation A' rem' k := hvk'Eq.symm
      · have hncr' : ¬ σ.SameCycle i r' := fun h => hck (hcycIff.1 h)
        calc virtualValueOn W.toMonotoneValuation A rem k
            ≤ W.inherentVal (A.bundle r') :=
              virtualValueOn_le_inherentVal_of_posReachable hP2 h42 hpos hr'Rem hkMem.2
                (hreachOrig hck)
          _ = W.inherentVal (A'.bundle r') := by rw [hA'_not r' hncr']
          _ = virtualValueOn W.toMonotoneValuation A' rem' k := hvk'Eq.symm
    have h43' : Property43 W rem' A' := by
      refine property43_of_self_bound hP2 h42' hpos' fun k hk g hg => ?_
      have hkMem := Finset.mem_erase.1 hk
      by_cases hck : σ.SameCycle i k
      · rw [hA'_cyc k hck] at hg ⊢
        have hσkRem : σ k ∈ rem := (hσ_mem k hkMem.2).1
        have hrel : W.inherentVal (A.bundle (σ k) \ {g}) =
            W.bundleVal (σ k) (A.bundle (σ k) \ {g}) := by
          symm
          refine W.bundleVal_eq_inherentVal_of_forall_pos fun x hx => ?_
          have hxRel := h42.relevantGoods_eq hσkRem ▸ (Finset.mem_sdiff.1 hx).1
          exact (W.mem_relevantGoods_iff.1 hxRel).2
        have hcyc_kl : σ.SameCycle (σ k) k :=
          (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl σ k)).symm
        calc W.inherentVal (A.bundle (σ k) \ {g})
            = W.bundleVal (σ k) (A.bundle (σ k) \ {g}) := hrel
          _ ≤ virtualValueOn W.toMonotoneValuation A rem (σ k) :=
              property43_iff.1 h43 (σ k) hσkRem (σ k) hσkRem g hg
          _ = virtualValueOn W.toMonotoneValuation A rem k :=
              hvv_sameCycle hσkRem hkMem.2 hcyc_kl
          _ ≤ virtualValueOn W.toMonotoneValuation A' rem' k := hvv_ge k hk
      · rw [hA'_not k hck] at hg ⊢
        have hrel : W.inherentVal (A.bundle k \ {g}) = W.bundleVal k (A.bundle k \ {g}) := by
          symm
          refine W.bundleVal_eq_inherentVal_of_forall_pos fun x hx => ?_
          have hxRel := h42.relevantGoods_eq hkMem.2 ▸ (Finset.mem_sdiff.1 hx).1
          exact (W.mem_relevantGoods_iff.1 hxRel).2
        calc W.inherentVal (A.bundle k \ {g})
            = W.bundleVal k (A.bundle k \ {g}) := hrel
          _ ≤ virtualValueOn W.toMonotoneValuation A rem k :=
              property43_iff.1 h43 k hkMem.2 k hkMem.2 g hg
          _ ≤ virtualValueOn W.toMonotoneValuation A' rem' k := hvv_ge k hk
    have hout : ∀ k ∉ rem, A'.bundle k = A.bundle k := fun k hk =>
      hA'_not k fun hcyc => hk (mem_rem_of_sameCycle hσ_out hi hcyc)
    exact ⟨h42', h43', hpos', hpot, hvv_ge, hout⟩

/-- **Lemma `\label{no-se-2}`** (`main.tex:852-890`): when agent `i ∈ rem` with `rankOn = 1` is
satisfied by Update Rule 4 (with Rules 1 and 2 inapplicable), `i` values `remGoods (rem.erase i) A'`
at most `W.bundleVal i (A'.bundle i)` (so `i` never envies any future bundle), and no remaining
agent `k ∈ rem.erase i` strongly envies `A'.bundle i` relative to `virtualValueOn`. -/
theorem rule4_no_strong_envy {W : RestrictedAdditive n m}
    (hP2 : IsPQBounded W.toMonotoneValuation 2 ⊤) {rem : Finset (Fin n)}
    {A : BundleAllocation n m} (h42 : Property42 W rem A) (h43 : Property43 W rem A)
    (hpos : ∀ k ∈ rem, 0 < W.bundleVal k (A.bundle k))
    (hnoR1 : ¬ Rule1Applicable W rem A) (hnoR2 : ¬ Rule2Applicable W rem A)
    {σ : Equiv.Perm (Fin n)}
    (hσ_out : ∀ u ∉ rem, σ u = u)
    (hσ_mem : ∀ u ∈ rem, σ u ∈ rem ∧ σ u ≠ u)
    (hσ_edge : ∀ u ∈ rem, ∀ v ∈ rem, IsPosEnvyEdge W.toMonotoneValuation A u v ↔ v = σ u)
    (hσ_pair : ∀ u ∈ rem, A.bundle u ⊆ p2RelevantPair W rem Finset.univ u (σ.symm u))
    {i : Fin n} (hi : i ∈ rem) (hrank1 : rankOn W.toMonotoneValuation A rem i = 1) :
    let rem' := rem.erase i
    let A' := applyRule4 W A σ i
    W.bundleVal i (remGoods rem' A') ≤ W.bundleVal i (A'.bundle i) ∧
      ∀ k ∈ rem', ∀ g ∈ A'.bundle i,
        W.bundleVal k (A'.bundle i \ {g}) ≤ virtualValueOn W.toMonotoneValuation A' rem' k := by
  intro rem' A'
  obtain ⟨_, _, _, _, hvv_ge, hout⟩ :=
    rule4_preserves_invariants hP2 h42 h43 hpos hσ_out hσ_mem hσ_edge hσ_pair hi
  have hremEq : remGoods rem' A' = remGoods rem A \ A'.bundle i :=
    remGoods_erase_eq_sdiff hout
  have hzero_other : ∀ v ∈ rem, v ≠ i → v ≠ σ i → W.bundleVal i (A.bundle v) = 0 := by
    intro v hv hvi hvσ
    by_contra hne
    have hpos_iv : 0 < W.bundleVal i (A.bundle v) :=
      lt_of_le_of_ne (W.isNormalized.val_nonneg i _) (Ne.symm hne)
    have hedge : IsPosEnvyEdge W.toMonotoneValuation A i v := ⟨hvi.symm, hpos_iv⟩
    exact hvσ ((hσ_edge i hi v hv).1 hedge)
  have hrel_rem : ∀ g ∈ remGoods rem A, 0 < W.weight i g →
      g ∈ (A.bundle i ∪ relevantGoods W.toMonotoneValuation (pool A) i) ∪ A.bundle (σ i) := by
    intro g hg hwg
    rcases Finset.mem_union.1 hg with hpool | hbi
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ (W.mem_relevantGoods_iff.2 ⟨hpool, hwg⟩))
    · obtain ⟨v, hv, hgv⟩ := Finset.mem_biUnion.1 hbi
      by_cases hvi : v = i
      · subst hvi
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hgv)
      · by_cases hvσ : v = σ i
        · subst hvσ
          exact Finset.mem_union_right _ hgv
        · exfalso
          have hz := hzero_other v hv hvi hvσ
          have hle : W.weight i g ≤ W.bundleVal i (A.bundle v) := by
            rw [AdditiveValuation.bundleVal]
            exact Finset.single_le_sum (fun x _ => W.weight_nonneg i x) hgv
          linarith
  have hσ_symm_mem : σ.symm i ∈ rem ∧ σ.symm i ≠ i := by
    have hmem : σ.symm i ∈ rem := by
      by_contra hnot
      have hfix : σ (σ.symm i) = σ.symm i := hσ_out _ hnot
      rw [Equiv.apply_symm_apply] at hfix
      exact hnot (hfix ▸ hi)
    exact ⟨hmem, fun hEq => (hσ_mem i hi).2 (by simpa [hEq] using Equiv.apply_symm_apply σ i)⟩
  by_cases hcmp : W.bundleVal i (A.bundle (σ i)) ≤
      W.bundleVal i (A.bundle i ∪ relevantGoods W.toMonotoneValuation (pool A) i)
  · -- Branch 1: `A'.bundle i = A.bundle i ∪ relevantGoods W (pool A) i`.
    have hAi' : A'.bundle i = A.bundle i ∪ relevantGoods W.toMonotoneValuation (pool A) i := by
      classical
      dsimp only [A', applyRule4]
      rw [ite_eq_left hcmp]
      exact replaceBundle_self A i _ _
    have hi_no_envy : W.bundleVal i (remGoods rem' A') ≤ W.bundleVal i (A'.bundle i) := by
      rw [hremEq, hAi']
      have hsub : (remGoods rem A \
          (A.bundle i ∪ relevantGoods W.toMonotoneValuation (pool A) i)).filter
          (fun g => 0 < W.weight i g) ⊆ A.bundle (σ i) := by
        intro g hg
        obtain ⟨hsdiff, hwg⟩ := Finset.mem_filter.1 hg
        obtain ⟨hremG, hnotU⟩ := Finset.mem_sdiff.1 hsdiff
        rcases Finset.mem_union.1 (hrel_rem g hremG hwg) with hU | hσi
        · exact absurd hU hnotU
        · exact hσi
      have hle_σi : W.bundleVal i (remGoods rem A \
          (A.bundle i ∪ relevantGoods W.toMonotoneValuation (pool A) i)) ≤
          W.bundleVal i (A.bundle (σ i)) := by
        rw [AdditiveValuation.bundleVal, ← Finset.sum_filter_of_ne (p := fun g => 0 < W.weight i g)]
        · exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => W.weight_nonneg i x
        · intro x _ hne; exact lt_of_le_of_ne (W.weight_nonneg i x) (Ne.symm hne)
      exact hle_σi.trans hcmp
    have hothers_no_se : ∀ k ∈ rem', ∀ g ∈ A'.bundle i,
        W.bundleVal k (A'.bundle i \ {g}) ≤ virtualValueOn W.toMonotoneValuation A' rem' k := by
      intro k hk g _
      have hkMem := Finset.mem_erase.1 hk
      refine (W.toMonotoneValuation.mono k Finset.sdiff_subset).trans ?_
      refine le_trans ?_ (hvv_ge k hk)
      rw [hAi']
      have hdisj : Disjoint (A.bundle i) (relevantGoods W.toMonotoneValuation (pool A) i) :=
        Finset.disjoint_left.2 fun x hxi hxrel =>
          Finset.disjoint_left.1 (disjoint_pool_bundle A i)
            (relevantGoods_subset W.toMonotoneValuation (pool A) i hxrel) hxi
      rw [AdditiveValuation.toMonotoneValuation_val, W.bundleVal_union_of_disjoint k hdisj]
      by_cases hkj : k = σ.symm i
      · subst hkj
        have hpool_empty : p2RelevantPair W rem (pool A) i (σ.symm i) = ∅ := by
          by_contra hne
          exact hnoR1 (rule1Applicable_iff.2 ⟨i, hi, σ.symm i, hσ_symm_mem.1, hrank1, hσ_pair i hi,
            Finset.nonempty_iff_ne_empty.2 hne⟩)
        have hrel_zero : W.bundleVal (σ.symm i)
            (relevantGoods W.toMonotoneValuation (pool A) i) = 0 := by
          rw [bundleVal_relevantGoods_eq_p2RelevantPair (rem := rem) hσ_symm_mem.2,
            hpool_empty, W.inherentVal_empty]
        rw [hrel_zero, add_zero]
        have hvv_i : virtualValueOn W.toMonotoneValuation A rem i = W.inherentVal (A.bundle i) := by
          rw [virtualValueOn_eq_div, AdditiveValuation.toMonotoneValuation_val,
            h42.bundleVal_eq_inherentVal hi, hrank1, div_one]
        have hvv_eq_j : virtualValueOn W.toMonotoneValuation A rem (σ.symm i) =
            virtualValueOn W.toMonotoneValuation A rem i := by
          have hcyc : σ.SameCycle (σ.symm i) i :=
            Equiv.Perm.sameCycle_symm_apply_left.2 (Equiv.Perm.SameCycle.refl σ i)
          exact le_antisymm
            (virtualValueOn_le_of_posReachable hP2 h42 hpos hi hσ_symm_mem.1
              (posReachable_of_sameCycle hσ_mem hσ_edge hi hcyc.symm))
            (virtualValueOn_le_of_posReachable hP2 h42 hpos hσ_symm_mem.1 hi
              (posReachable_of_sameCycle hσ_mem hσ_edge hσ_symm_mem.1 hcyc))
        calc W.bundleVal (σ.symm i) (A.bundle i)
            ≤ W.inherentVal (A.bundle i) := W.bundleVal_le_inherentVal _ _
          _ = virtualValueOn W.toMonotoneValuation A rem i := hvv_i.symm
          _ = virtualValueOn W.toMonotoneValuation A rem (σ.symm i) := hvv_eq_j.symm
      · have hAi_zero : W.bundleVal k (A.bundle i) = 0 :=
          W.bundleVal_eq_zero_of_forall_eq_zero fun x hx =>
            weight_eq_zero_of_mem_p2RelevantPair hP2 hkMem.2 hkMem.1 hkj (hσ_pair i hi hx)
        rw [hAi_zero, zero_add, bundleVal_relevantGoods_eq_p2RelevantPair (rem := rem) hkMem.1,
          p2RelevantPair_comm]
        by_contra hlt
        exact hnoR2 (rule2Applicable_iff.2 ⟨k, hkMem.2, i, hi, lt_of_not_ge hlt⟩)
    exact ⟨hi_no_envy, hothers_no_se⟩
  · -- Branch 2: `A'.bundle i = A.bundle (σ i)`.
    have hAi' : A'.bundle i = A.bundle (σ i) := by
      classical
      dsimp only [A', applyRule4]
      rw [ite_eq_right hcmp, permuteBundles_bundle,
        cyclePerm_apply_of_sameCycle σ (Equiv.Perm.SameCycle.refl σ i)]
    have hi_no_envy : W.bundleVal i (remGoods rem' A') ≤ W.bundleVal i (A'.bundle i) := by
      rw [hremEq, hAi']
      have hsub : (remGoods rem A \ A.bundle (σ i)).filter (fun g => 0 < W.weight i g) ⊆
          A.bundle i ∪ relevantGoods W.toMonotoneValuation (pool A) i := by
        intro g hg
        obtain ⟨hsdiff, hwg⟩ := Finset.mem_filter.1 hg
        obtain ⟨hremG, hnotσi⟩ := Finset.mem_sdiff.1 hsdiff
        rcases Finset.mem_union.1 (hrel_rem g hremG hwg) with hU | hσi
        · exact hU
        · exact absurd hσi hnotσi
      have hle_U : W.bundleVal i (remGoods rem A \ A.bundle (σ i)) ≤
          W.bundleVal i (A.bundle i ∪ relevantGoods W.toMonotoneValuation (pool A) i) := by
        rw [AdditiveValuation.bundleVal, ← Finset.sum_filter_of_ne (p := fun g => 0 < W.weight i g)]
        · exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => W.weight_nonneg i x
        · intro x _ hne; exact lt_of_le_of_ne (W.weight_nonneg i x) (Ne.symm hne)
      exact hle_U.trans (le_of_not_ge hcmp)
    have hothers_no_se : ∀ k ∈ rem', ∀ g ∈ A'.bundle i,
        W.bundleVal k (A'.bundle i \ {g}) ≤ virtualValueOn W.toMonotoneValuation A' rem' k := by
      intro k hk g hg
      have hkMem := Finset.mem_erase.1 hk
      rw [hAi'] at hg ⊢
      refine le_trans ?_ (hvv_ge k hk)
      have hσiRem : σ i ∈ rem := (hσ_mem i hi).1
      have hsub : A.bundle (σ i) ⊆ p2RelevantPair W rem Finset.univ (σ i) i := by
        have h := hσ_pair (σ i) hσiRem
        rwa [Equiv.symm_apply_apply] at h
      by_cases hkσ : k = σ i
      · subst hkσ
        exact property43_iff.1 h43 (σ i) hσiRem (σ i) hσiRem g hg
      · have hzero_k : W.bundleVal k (A.bundle (σ i) \ {g}) = 0 :=
          W.bundleVal_eq_zero_of_forall_eq_zero fun x hx =>
            weight_eq_zero_of_mem_p2RelevantPair hP2 hkMem.2 hkσ hkMem.1
              (hsub (Finset.mem_sdiff.1 hx).1)
        rw [hzero_k, virtualValueOn_eq_div]
        exact div_nonneg (W.isNormalized.val_nonneg k _) (rankOn_pos hkMem.2).le
    exact ⟨hi_no_envy, hothers_no_se⟩

end Rules34

end Papers.arxiv_2407_05139
