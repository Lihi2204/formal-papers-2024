module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish Chandramouleeswaran, Prajakta
   Nimbhorkar, Nidhi Rathi, "Fair Division in a Variable Setting", arXiv:2410.14421,
   https://arxiv.org/abs/2410.14421. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14421.Defs
public import Mathlib.Algebra.Order.Group.Int

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# EF1-Restoration for Identical Valuations (Goods and Chores)

This module formalizes Section 4 (`sec:identical`), Theorem 3.5 (`thm:identical`), and Appendix A
(`sec:ef1_identical_chores`, Theorem A.10 `thm:identical_chores`) of *Fair Division in a Variable
Setting* (`arXiv:2410.14421`):

* **Algorithm 1 (`ef1RestorerRun`) & Lemma 4.1 (`lem_ef1_identical_monotone`)**: For any identical
  monotone valuation and any near-EF1 allocation `A`, Algorithm 1 restores EF1 via valid transfers
  where the unhappy agent `u` is always the sole recipient and every donor is EF1-envied by `u`.
* **Lemma 4.2 (`lem:ef1_identical_complexity`) counterexample and sharp repairs**:
  - `counterexample_identical_additive_mn_bound`: concrete `n = 3, m = 7` identical positive
    additive instance (`w = (1, 1, 1, 1, 1, 1, 6)`) where Algorithm 1 takes `3 > 7 / 3` transfers
    and no sequence of `≤ 2` arbitrary single-item transfers reaches any EF1 allocation.
  - `ef1Restorer_card_le_div_of_uniform`: sharp repair for identical uniform/binary additive
    valuations (`≤ m / n` transfers, with `identical_unit_lower_bound` proving tightness for all
    `n ≥ 2` and `m`).
  - `ef1Restorer_card_le_half_of_additive`: sharp repair for general identical additive valuations
    (`≤ m / 2` transfers).
* **Appendix A (Chores)**: Algorithm 3 (`ef1RestorerChoresRun`), Lemma A.8
  (`lem_ef1_identical_monotone_chores`), counterexample to Lemma A.9's `m / n` bound for general
  identical additive chores, sharp repairs (`≤ m / n` for uniform/binary chores and `≤ m / 2` for
  general additive chores), and Theorem A.10 (`thm_identical_chores`).
-/

public section

namespace Papers.arxiv_2410_14421

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Algorithm 1 and Lemma 4.1 (Identical Monotone Goods) -/

section IdenticalMonotone

variable {n m : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- Valid transfer from an agent `i` whom `u` EF1-envies directly to `u` (Theorem 3.5). -/
@[expose] def IsValidTransferFromEnviedTo (V : MonotoneValuation n m R) (u : Fin n)
    (A B : BundleAllocation n m) : Prop :=
  IsValidTransfer V u A B ∧
    ∃ (i : Fin n) (g : Fin m) (hg : g ∈ A.bundle i),
      i ≠ u ∧ EF1Envies V A u i ∧ B = A.transferGood i u g hg

/-- Algorithm 1 step relation: a valid transfer from an EF1-envied donor `i ≠ u` to `u` moving an
item `g ∈ A.bundle i` that attains `valMinusBest (V.val u) (A.bundle i)`. -/
@[expose] def IsAlgo1Step (V : MonotoneValuation n m R) (u : Fin n)
    (A B : BundleAllocation n m) : Prop :=
  IsValidTransfer V u A B ∧
    ∃ (i : Fin n) (g : Fin m) (hg : g ∈ A.bundle i),
      i ≠ u ∧ EF1Envies V A u i ∧
        V.val u (A.bundle i \ {g}) = valMinusBest (V.val u) (A.bundle i) ∧
        B = A.transferGood i u g hg

omit [IsOrderedAddMonoid R] in
/-- Every Algorithm 1 step is in particular a valid transfer from an EF1-envied donor to `u`. -/
theorem IsAlgo1Step.toValidTransferFromEnviedTo {V : MonotoneValuation n m R} {u : Fin n}
    {A B : BundleAllocation n m} (h : IsAlgo1Step V u A B) :
    IsValidTransferFromEnviedTo V u A B := by
  obtain ⟨hv, i, g, hg, hiu, hEnv, _, hEq⟩ := h
  exact ⟨hv, i, g, hg, hiu, hEnv, hEq⟩

/-- Canonical best good `g_{i,best}^A ∈ S` minimizing `v (S \ {g})`, breaking ties by smallest
index. -/
@[expose] def bestGoodOf (v : Finset (Fin m) → R) (S : Finset (Fin m)) (hS : S.Nonempty) : Fin m :=
  let minV := valMinusBest v S
  (S.filter fun g => v (S \ {g}) = minV).min' <| by
    obtain ⟨g, hg, hEq⟩ := exists_mem_valMinusBest_eq (v := v) hS
    exact ⟨g, Finset.mem_filter.2 ⟨hg, hEq⟩⟩

omit [AddCommGroup R] [IsOrderedAddMonoid R] in
/-- Specification of `bestGoodOf`: membership and attainment of `valMinusBest`. -/
theorem bestGoodOf_spec (v : Finset (Fin m) → R) (S : Finset (Fin m)) (hS : S.Nonempty) :
    bestGoodOf v S hS ∈ S ∧ v (S \ {bestGoodOf v S hS}) = valMinusBest v S := by
  have hne : (S.filter fun g => v (S \ {g}) = valMinusBest v S).Nonempty := by
    obtain ⟨g, hg, hEq⟩ := exists_mem_valMinusBest_eq (v := v) hS
    exact ⟨g, Finset.mem_filter.2 ⟨hg, hEq⟩⟩
  exact Finset.mem_filter.1 ((S.filter fun g => v (S \ {g}) = valMinusBest v S).min'_mem hne)

/-- Canonical donor agent `i ∈ Fin n \ {u}` maximizing `valMinusBest (V.val u) (A.bundle k)`
(Line 3 of Algorithm 1). -/
@[expose] def bestDonor (V : MonotoneValuation n m R) (u : Fin n) (A : BundleAllocation n m)
    (hOther : (Finset.univ.erase u).Nonempty) : Fin n :=
  let others := Finset.univ.erase u
  let maxVal := (others.image fun k => valMinusBest (V.val u) (A.bundle k)).max' (hOther.image _)
  (others.filter fun k => valMinusBest (V.val u) (A.bundle k) = maxVal).min' <| by
    obtain ⟨k, hk, hEq⟩ := Finset.mem_image.1
      ((others.image fun k => valMinusBest (V.val u) (A.bundle k)).max'_mem (hOther.image _))
    exact ⟨k, Finset.mem_filter.2 ⟨hk, hEq⟩⟩

omit [AddCommGroup R] [IsOrderedAddMonoid R] in
/-- Specification of `bestDonor`: distinct from `u` and maximizes `valMinusBest` over `k ≠ u`. -/
theorem bestDonor_spec (V : MonotoneValuation n m R) (u : Fin n) (A : BundleAllocation n m)
    (hOther : (Finset.univ.erase u).Nonempty) :
    bestDonor V u A hOther ≠ u ∧
      ∀ k : Fin n, k ≠ u →
        valMinusBest (V.val u) (A.bundle k) ≤
          valMinusBest (V.val u) (A.bundle (bestDonor V u A hOther)) := by
  let others := Finset.univ.erase u
  let f : Fin n → R := fun k => valMinusBest (V.val u) (A.bundle k)
  have hne : (others.filter fun k => f k = (others.image f).max' (hOther.image f)).Nonempty := by
    obtain ⟨k, hk, hEq⟩ := Finset.mem_image.1 ((others.image f).max'_mem (hOther.image f))
    exact ⟨k, Finset.mem_filter.2 ⟨hk, hEq⟩⟩
  have hmem := Finset.mem_filter.1 ((others.filter fun k =>
    f k = (others.image f).max' (hOther.image f)).min'_mem hne)
  refine ⟨(Finset.mem_erase.1 hmem.1).1, fun k hku => ?_⟩
  have hEq : f (bestDonor V u A hOther) = (others.image f).max' (hOther.image f) := hmem.2
  change f k ≤ f (bestDonor V u A hOther)
  rw [hEq]
  exact Finset.le_max' (others.image f) (f k)
    (Finset.mem_image.2 ⟨k, Finset.mem_erase.2 ⟨hku, Finset.mem_univ k⟩, rfl⟩)

/-- One iteration of Algorithm 1 (`algo:EF1_identical`). -/
@[expose] def ef1RestorerStep (V : MonotoneValuation n m R) (u : Fin n)
    (A : BundleAllocation n m) : BundleAllocation n m :=
  if V.IsEF1 A then A
  else if hOther : (Finset.univ.erase u).Nonempty then
    let i := bestDonor V u A hOther
    if hi : (A.bundle i).Nonempty then
      A.transferGood i u (bestGoodOf (V.val u) (A.bundle i) hi)
        (bestGoodOf_spec (V.val u) (A.bundle i) hi).1
    else A
  else A

/-- Fuel-bounded execution of Algorithm 1 returning `(finalAllocation, transferCount)`. -/
@[expose] def ef1RestorerRun (V : MonotoneValuation n m R) (u : Fin n) :
    ℕ → BundleAllocation n m → BundleAllocation n m × ℕ
  | 0, A => (A, 0)
  | k + 1, A =>
    if V.IsEF1 A then (A, 0)
    else
      let res := ef1RestorerRun V u k (ef1RestorerStep V u A)
      (res.1, res.2 + 1)

/-- Core single-step validity lemma (Lemma 4.1): for identical monotone valuations and a non-EF1
near-EF1 allocation `A`, Algorithm 1 executes an `IsAlgo1Step` increasing `(A.bundle u).card` by
`1`. -/
theorem ef1RestorerStep_valid {V : MonotoneValuation n m R} {v : Finset (Fin m) → R}
    (hv : ∀ k, V.val k = v) {u : Fin n} {A : BundleAllocation n m}
    (hNear : IsNearEF1 V u A) (hNotEF1 : ¬ V.IsEF1 A) :
    IsAlgo1Step V u A (ef1RestorerStep V u A) ∧
      ((ef1RestorerStep V u A).bundle u).card = (A.bundle u).card + 1 := by
  have hmono : ∀ {S T : Finset (Fin m)}, S ⊆ T → v S ≤ v T := fun h => by
    simpa only [hv u] using V.mono u h
  have hExistsEnv : ∃ k₀ : Fin n, EF1Envies V A u k₀ := by
    by_contra hno
    push Not at hno
    apply hNotEF1
    rw [isEF1_iff_forall_isEF1Happy]
    intro i
    by_cases hiu : i = u
    · exact hiu ▸ hno
    · exact hNear i hiu
  obtain ⟨k₀, hk₀⟩ := hExistsEnv
  have hk₀_ne : k₀ ≠ u := fun hEq => not_ef1Envies_self V A u (hEq ▸ hk₀)
  have hOther : (Finset.univ.erase u).Nonempty :=
    ⟨k₀, Finset.mem_erase.2 ⟨hk₀_ne, Finset.mem_univ k₀⟩⟩
  let i := bestDonor V u A hOther
  have hi_spec := bestDonor_spec V u A hOther
  have hi_ne : i ≠ u := hi_spec.1
  have hk₀_lt : v (A.bundle u) < valMinusBest v (A.bundle k₀) := by
    have hpos := (ef1EnvyAmount_pos_iff V A u k₀).2 hk₀
    rw [ef1EnvyAmount_eq, hv, sub_pos] at hpos
    exact hpos
  have hi_gt_u : v (A.bundle u) < valMinusBest v (A.bundle i) := by
    have hmax := hi_spec.2 k₀ hk₀_ne
    simp only [hv] at hmax
    exact lt_of_lt_of_le hk₀_lt hmax
  have hi_ne_empty : (A.bundle i).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.1 hemp, valMinusBest_empty] at hi_gt_u
    exact not_lt_of_ge (hmono (Finset.empty_subset (A.bundle u))) hi_gt_u
  have hi_env : EF1Envies V A u i := by
    rw [← ef1EnvyAmount_pos_iff, ef1EnvyAmount_eq, hv, sub_pos]
    exact hi_gt_u
  let g := bestGoodOf (V.val u) (A.bundle i) hi_ne_empty
  have hg_spec := bestGoodOf_spec (V.val u) (A.bundle i) hi_ne_empty
  have hg_mem : g ∈ A.bundle i := hg_spec.1
  have hg_val : v (A.bundle i \ {g}) = valMinusBest v (A.bundle i) := by
    rw [← hv u]
    exact hg_spec.2
  have hStepEq : ef1RestorerStep V u A = A.transferGood i u g hg_mem := by
    unfold ef1RestorerStep
    rw [ite_eq_right hNotEF1, dite_eq_left hOther]
    dsimp only
    rw [dite_eq_left hi_ne_empty]
  let Y := A.transferGood i u g hg_mem
  have hYu : Y.bundle u = insert g (A.bundle u) := BundleAllocation.transferGood_bundle_target ..
  have hYi : Y.bundle i = A.bundle i \ {g} :=
    BundleAllocation.transferGood_bundle_source A g hg_mem hi_ne
  have hg_not_u : g ∉ A.bundle u := fun hgu => hi_ne (A.eq_of_mem_bundle hg_mem hgu)
  have hYu_sdiff : Y.bundle u \ {g} = A.bundle u := by
    rw [hYu, Finset.sdiff_singleton_eq_erase, Finset.erase_insert hg_not_u]
  have hNearY : IsNearEF1 V u Y := by
    intro a hau b
    rw [not_ef1Envies_iff]
    simp only [hv]
    by_cases hbu : b = u
    · subst hbu
      right
      refine ⟨g, hYu ▸ Finset.mem_insert_self g _, ?_⟩
      rw [hYu_sdiff]
      by_cases hai : a = i
      · subst hai
        rw [hYi, hg_val]
        exact hi_gt_u.le
      · rw [BundleAllocation.transferGood_bundle_other A g hg_mem hau hai]
        have h_a_i : ¬ EF1Envies V A a i := hNear a hau i
        rw [not_ef1Envies_iff] at h_a_i
        have hle_ai : valMinusBest v (A.bundle i) ≤ v (A.bundle a) := by
          simp only [hv] at h_a_i
          rcases h_a_i with hle | ⟨x, hx, hle⟩
          · exact (valMinusBest_le_val hmono _).trans hle
          · exact (valMinusBest_le hx).trans hle
        exact hi_gt_u.le.trans hle_ai
    · by_cases hai : a = i
      · subst hai
        by_cases hbi : b = i
        · subst hbi; exact Or.inl le_rfl
        · rw [hYi, hg_val, BundleAllocation.transferGood_bundle_other A g hg_mem hbu hbi]
          by_cases hbne : (A.bundle b).Nonempty
          · obtain ⟨x, hx, hxEq⟩ := exists_mem_valMinusBest_eq (v := v) hbne
            right
            refine ⟨x, hx, ?_⟩
            rw [hxEq]
            simpa only [hv] using hi_spec.2 b hbu
          · left
            rw [Finset.not_nonempty_iff_eq_empty.1 hbne]
            exact (hmono (Finset.empty_subset (A.bundle u))).trans hi_gt_u.le
      · rw [BundleAllocation.transferGood_bundle_other A g hg_mem hau hai]
        by_cases hbi : b = i
        · subst hbi
          left
          rw [hYi, hg_val]
          have h_a_i : ¬ EF1Envies V A a i := hNear a hau i
          rw [not_ef1Envies_iff] at h_a_i
          simp only [hv] at h_a_i
          rcases h_a_i with hle | ⟨x, hx, hle⟩
          · exact (valMinusBest_le_val hmono _).trans hle
          · exact (valMinusBest_le hx).trans hle
        · rw [BundleAllocation.transferGood_bundle_other A g hg_mem hbu hbi]
          have h_a_b := (not_ef1Envies_iff V A a b).1 (hNear a hau b)
          simpa only [hv] using h_a_b
  have hEnvyLe : ∀ j : Fin n, j ≠ u → ef1EnvyAmount V Y u j ≤ ef1EnvyAmount V A u j := by
    intro j hju
    rw [ef1EnvyAmount_eq, ef1EnvyAmount_eq, hv]
    have hu_le : v (A.bundle u) ≤ v (Y.bundle u) := by
      rw [hYu]
      exact hmono (Finset.subset_insert g (A.bundle u))
    have hj_sub : Y.bundle j ⊆ A.bundle j := by
      by_cases hji : j = i
      · subst hji; rw [hYi]; exact Finset.sdiff_subset
      · rw [BundleAllocation.transferGood_bundle_other A g hg_mem hju hji]
    have hj_le : valMinusBest v (Y.bundle j) ≤ valMinusBest v (A.bundle j) :=
      valMinusBest_mono hmono hj_sub
    exact sub_le_sub hj_le hu_le
  rw [hStepEq]
  refine ⟨⟨⟨hNear, ⟨i, u, g, hg_mem, hi_ne, rfl⟩, hNearY, hEnvyLe⟩,
    ⟨i, g, hg_mem, hi_ne, hi_env, hg_spec.2, rfl⟩⟩, ?_⟩
  rw [hYu, Finset.card_insert_of_notMem hg_not_u]

/-- Termination and correctness of `ef1RestorerRun` whenever `m - (A.bundle u).card ≤ fuel`. -/
theorem ef1RestorerRun_correct {V : MonotoneValuation n m R} {v : Finset (Fin m) → R}
    (hv : ∀ k, V.val k = v) {u : Fin n} :
    ∀ (fuel : ℕ) (A : BundleAllocation n m),
      IsNearEF1 V u A → m - (A.bundle u).card ≤ fuel →
      let res := ef1RestorerRun V u fuel A
      V.IsEF1 res.1 ∧
        StepPath (IsAlgo1Step V u) res.2 A res.1 ∧
        (res.1.bundle u).card = (A.bundle u).card + res.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro A hNear hFuel
    have hCard : (A.bundle u).card = m := by
      have hle : (A.bundle u).card ≤ m := by
        simpa using Finset.card_le_univ (A.bundle u)
      omega
    have hEF1 : V.IsEF1 A := by
      by_contra hNot
      have hStep := (ef1RestorerStep_valid hv hNear hNot).2
      have hle : ((ef1RestorerStep V u A).bundle u).card ≤ m := by
        simpa using Finset.card_le_univ ((ef1RestorerStep V u A).bundle u)
      omega
    exact ⟨hEF1, .zero A, by simp [ef1RestorerRun]⟩
  | succ fuel ih =>
    intro A hNear hFuel
    by_cases hEF1 : V.IsEF1 A
    · simp only [ef1RestorerRun, ite_eq_left hEF1]
      exact ⟨hEF1, .zero A, by omega⟩
    · simp only [ef1RestorerRun, ite_eq_right hEF1]
      have ⟨hStepValid, hCardStep⟩ := ef1RestorerStep_valid hv hNear hEF1
      have hNear' : IsNearEF1 V u (ef1RestorerStep V u A) := hStepValid.1.2.2.1
      have hFuel' : m - ((ef1RestorerStep V u A).bundle u).card ≤ fuel := by omega
      obtain ⟨hEF1', hPath', hCard'⟩ := ih (ef1RestorerStep V u A) hNear' hFuel'
      refine ⟨hEF1', ?_, by omega⟩
      have hFirst : StepPath (IsAlgo1Step V u) 1 A (ef1RestorerStep V u A) :=
        (StepPath.zero A).tail hStepValid
      simpa only [Nat.one_add] using hFirst.trans hPath'

/-- **Lemma 4.1 (`lem:ef1_identical_monotone`)** and Part 1 of **Theorem 3.5 (`thm:identical`)**:
for any identical monotone valuation and any near-EF1 allocation `A`, `EF1-Restoration` admits a
positive solution in which `u` is always the sole recipient and every donor is EF1-envied by `u`.
-/
theorem lem_ef1_identical_monotone {V : MonotoneValuation n m R} (hId : IsIdentical V)
    {u : Fin n} {A : BundleAllocation n m} (hNear : IsNearEF1 V u A) :
    ∃ (B : BundleAllocation n m) (k : ℕ),
      V.IsEF1 B ∧ StepPath (IsValidTransferFromEnviedTo V u) k A B := by
  obtain ⟨v, hv⟩ := hId
  obtain ⟨hEF1, hPath, _⟩ := ef1RestorerRun_correct hv (m - (A.bundle u).card) A hNear le_rfl
  exact ⟨_, _, hEF1, hPath.mono fun _ _ h => h.toValidTransferFromEnviedTo⟩

/-- Corollary: `EF1Restorable` always holds for identical monotone valuations. -/
theorem ef1Restorable_of_identical {V : MonotoneValuation n m R} (hId : IsIdentical V)
    {u : Fin n} {A : BundleAllocation n m} (hNear : IsNearEF1 V u A) :
    EF1Restorable V u A := by
  obtain ⟨B, _, hEF1, hPath⟩ := lem_ef1_identical_monotone hId hNear
  exact ⟨B, (hPath.mono fun _ _ h => h.1).reflTransGen, hEF1⟩

end IdenticalMonotone

/-! ### Complexity Bounds for Identical Additive Valuations (Lemma 4.2 & Counterexample) -/

section IdenticalAdditive

variable {n m : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- In an additive valuation, an item `g ∈ S` achieving `valMinusBest` has maximum weight in `S`.
-/
theorem weight_le_of_valMinusBest_eq {W : AdditiveValuation n m R} {i : Fin n}
    {S : Finset (Fin m)} {g : Fin m} (hg : g ∈ S)
    (hbest : W.bundleVal i (S \ {g}) = valMinusBest (W.bundleVal i) S) :
    ∀ h ∈ S, W.weight i h ≤ W.weight i g := by
  intro h hh
  have hle : W.bundleVal i (S \ {g}) ≤ W.bundleVal i (S \ {h}) := hbest ▸ valMinusBest_le hh
  have hg_add := W.bundleVal_sdiff_singleton_add (i := i) hg
  have hh_add := W.bundleVal_sdiff_singleton_add (i := i) hh
  have h1 : W.bundleVal i (S \ {g}) + W.weight i h ≤ W.bundleVal i (S \ {h}) + W.weight i h :=
    add_le_add_left hle _
  rw [hh_add, ← hg_add] at h1
  exact le_of_add_le_add_left h1

/-- Total cardinality of all bundles in any `BundleAllocation` is at most `m`. -/
theorem sum_bundle_card_le (A : BundleAllocation n m) :
    ∑ i : Fin n, (A.bundle i).card ≤ m := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)) A.bundle :=
    fun _ _ _ _ hij => A.pairwiseDisjoint hij
  rw [← Finset.card_biUnion hdisj]
  simpa using Finset.card_le_univ (Finset.univ.biUnion A.bundle)

/-- Total cardinality of all bundles in a complete `BundleAllocation` equals `m`. -/
theorem sum_bundle_card_eq_of_isComplete {A : BundleAllocation n m} (hC : A.IsComplete) :
    ∑ i : Fin n, (A.bundle i).card = m := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)) A.bundle :=
    fun _ _ _ _ hij => A.pairwiseDisjoint hij
  rw [← Finset.card_biUnion hdisj]
  have huniv : Finset.univ.biUnion A.bundle = Finset.univ :=
    (BundleAllocation.isComplete_iff_allocatedGoods_eq_univ (A := A)).1 hC
  rw [huniv, Finset.card_univ, Fintype.card_fin]

private theorem algo1Path_uniform_count {W : AdditiveValuation n m R} {w : Fin m → R}
    (hw : ∀ i, W.weight i = w) {c : R} (hc : 0 < c) (hunif : ∀ g : Fin m, w g = 0 ∨ w g = c)
    {u : Fin n} {k : ℕ} {A Y : BundleAllocation n m}
    (hp : StepPath (IsAlgo1Step W.toMonotoneValuation u) k A Y) :
    (Y.bundle u |>.filter fun g => w g = c).card =
      (A.bundle u |>.filter fun g => w g = c).card + k ∧
      (0 < k → ∀ j : Fin n,
        (Y.bundle u |>.filter fun g => w g = c).card ≤
          (Y.bundle j |>.filter fun g => w g = c).card) := by
  have hv : ∀ i, W.toMonotoneValuation.val i = fun S => ∑ g ∈ S, w g := fun i => by
    funext S
    simp [AdditiveValuation.toMonotoneValuation, AdditiveValuation.bundleVal, hw]
  let countC (S : Finset (Fin m)) : ℕ := (S.filter fun g => w g = c).card
  have hval_eq (S : Finset (Fin m)) : (∑ g ∈ S, w g) = countC S • c := by
    have hpart := (Finset.sum_filter_add_sum_filter_not S (fun g => w g = c) w).symm
    have hzero : ∑ g ∈ S.filter (fun g => ¬ w g = c), w g = 0 := by
      refine Finset.sum_eq_zero fun g hg => ?_
      rcases hunif g with h0 | h1
      · exact h0
      · exact absurd h1 (Finset.mem_filter.1 hg).2
    have hconst : ∑ g ∈ S.filter (fun g => w g = c), w g = countC S • c := by
      rw [Finset.sum_congr rfl fun g hg => (Finset.mem_filter.1 hg).2, Finset.sum_const]
    rw [hpart, hconst, hzero, add_zero]
  have hcount_lt {S T : Finset (Fin m)} (h : ∑ g ∈ S, w g < ∑ g ∈ T, w g) :
      countC S < countC T := by
    rw [hval_eq, hval_eq] at h
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (nsmul_le_nsmul_left hc.le hge) h
  have hcount_le {S T : Finset (Fin m)} (h : ∑ g ∈ S, w g ≤ ∑ g ∈ T, w g) :
      countC S ≤ countC T := by
    rw [hval_eq, hval_eq] at h
    by_contra hgt
    push Not at hgt
    have hsucc : countC T + 1 ≤ countC S := hgt
    have hlt : countC T • c < (countC T + 1) • c := by
      rw [add_nsmul, one_nsmul]
      exact lt_add_of_pos_right _ hc
    exact not_lt_of_ge h (lt_of_lt_of_le hlt (nsmul_le_nsmul_left hc.le hsucc))
  induction hp with
  | zero _ => exact ⟨by omega, fun h => by omega⟩
  | @tail r A₀ X Z _ hstep ih =>
    obtain ⟨⟨hNearX, _, _, _⟩, i, g, hg, hiu, hEnv, hBest, hEqZ⟩ := hstep
    subst hEqZ
    have hYu : (X.transferGood i u g hg).bundle u = insert g (X.bundle u) :=
      BundleAllocation.transferGood_bundle_target ..
    have hYi : (X.transferGood i u g hg).bundle i = X.bundle i \ {g} :=
      BundleAllocation.transferGood_bundle_source X g hg hiu
    have hg_not_u : g ∉ X.bundle u := fun hgu => hiu (X.eq_of_mem_bundle hg hgu)
    have hlt_gi : countC (X.bundle u) < countC (X.bundle i \ {g}) := by
      have hlt := hEnv.2 g hg
      simp only [hv] at hlt
      exact hcount_lt hlt
    have hwc : w g = c := by
      have hpos : 0 < countC (X.bundle i \ {g}) := Nat.zero_lt_of_lt hlt_gi
      obtain ⟨h, hh⟩ := Finset.card_pos.1 hpos
      obtain ⟨hhS, hhc⟩ := Finset.mem_filter.1 hh
      have hh_mem : h ∈ X.bundle i := (Finset.mem_sdiff.1 hhS).1
      have hmax := weight_le_of_valMinusBest_eq (W := W) (i := u) hg hBest h hh_mem
      rw [hw u, hhc] at hmax
      rcases hunif g with h0 | h1
      · exfalso; rw [h0] at hmax; exact not_lt_of_ge hmax hc
      · exact h1
    have hcount_u : countC ((X.transferGood i u g hg).bundle u) = countC (X.bundle u) + 1 := by
      rw [hYu]
      simp only [countC, Finset.filter_insert, ite_eq_left hwc,
        Finset.card_insert_of_notMem (fun h => hg_not_u (Finset.mem_filter.1 h).1)]
    have hih1 : countC (X.bundle u) = countC (A₀.bundle u) + r := ih.1
    refine ⟨by change countC _ = countC _ + _; omega, fun _ j => ?_⟩
    change countC ((X.transferGood i u g hg).bundle u) ≤ countC ((X.transferGood i u g hg).bundle j)
    rw [hcount_u]
    rcases eq_or_ne j u with rfl | hju
    · omega
    · rcases eq_or_ne j i with rfl | hji
      · rw [hYi]; omega
      · rw [BundleAllocation.transferGood_bundle_other X g hg hju hji]
        have hnot := (not_ef1Envies_iff W.toMonotoneValuation X j i).1 (hNearX j hju i)
        simp only [hv] at hnot
        have hle_ji : countC (X.bundle i \ {g}) ≤ countC (X.bundle j) := by
          rcases hnot with hle | ⟨x, hx, hle⟩
          · have hsub_le : ∑ y ∈ X.bundle i \ {g}, w y ≤ ∑ y ∈ X.bundle i, w y := by
              simpa only [hv] using W.toMonotoneValuation.mono u
                (Finset.sdiff_subset (s := X.bundle i) (t := {g}))
            exact hcount_le (hsub_le.trans hle)
          · have hmin : ∑ y ∈ X.bundle i \ {g}, w y ≤ ∑ y ∈ X.bundle i \ {x}, w y := by
              have hb : W.toMonotoneValuation.val u (X.bundle i \ {g}) ≤
                  W.toMonotoneValuation.val u (X.bundle i \ {x}) := hBest ▸ valMinusBest_le hx
              simpa only [hv] using hb
            exact hcount_le (hmin.trans hle)
        omega

/-- **Sharp Repair 1 of Lemma 4.2 (`lem:ef1_identical_complexity`)**: For identical additive
uniform/binary valuations (`w g ∈ {0, c}` with `0 < c`), Algorithm 1 reaches an EF1 allocation in
at most `m / n` valid transfers to `u`. -/
theorem ef1Restorer_card_le_div_of_uniform {W : AdditiveValuation n m R} {w : Fin m → R}
    (hw : ∀ i, W.weight i = w) {c : R} (hc : 0 < c) (hunif : ∀ g : Fin m, w g = 0 ∨ w g = c)
    {u : Fin n} {A : BundleAllocation n m} (hNear : IsNearEF1 W.toMonotoneValuation u A) :
    let res := ef1RestorerRun W.toMonotoneValuation u (m - (A.bundle u).card) A
    W.toMonotoneValuation.IsEF1 res.1 ∧
      StepPath (IsValidTransferFromEnviedTo W.toMonotoneValuation u) res.2 A res.1 ∧
      res.2 ≤ m / n := by
  have hv : ∀ i, W.toMonotoneValuation.val i = fun S => ∑ g ∈ S, w g := fun i => by
    funext S
    simp [AdditiveValuation.toMonotoneValuation, AdditiveValuation.bundleVal, hw]
  set res := ef1RestorerRun W.toMonotoneValuation u (m - (A.bundle u).card) A
  obtain ⟨hEF1, hPath, _⟩ :=
    ef1RestorerRun_correct hv (m - (A.bundle u).card) A hNear le_rfl
  refine ⟨hEF1, hPath.mono fun _ _ h => h.toValidTransferFromEnviedTo, ?_⟩
  obtain ⟨hcu, hall⟩ := algo1Path_uniform_count hw hc hunif hPath
  have hcu' : (res.1.bundle u |>.filter fun g => w g = c).card =
      (A.bundle u |>.filter fun g => w g = c).card + res.2 := hcu
  by_cases hk : res.2 = 0
  · rw [hk]; exact Nat.zero_le _
  · have hpos : 0 < res.2 := Nat.pos_of_ne_zero hk
    have hmul : n * res.2 ≤ m := by
      have hsum : ∑ j : Fin n, res.2 ≤ ∑ j : Fin n, (res.1.bundle j).card := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : res.2 ≤ (res.1.bundle j |>.filter fun g => w g = c).card :=
          (by omega : res.2 ≤ (res.1.bundle u |>.filter fun g => w g = c).card).trans (hall hpos j)
        exact h1.trans (Finset.card_filter_le _ _)
      have hleft : ∑ _j : Fin n, res.2 = n * res.2 := by simp [Finset.sum_const]
      rw [hleft] at hsum
      exact hsum.trans (sum_bundle_card_le res.1)
    have hn : 0 < n := Nat.zero_lt_of_lt u.isLt
    exact (Nat.le_div_iff_mul_le hn).2 (by rw [mul_comm]; exact hmul)

/-- **Tightness of `m / n` for uniform unit identical additive valuations** (Lemma 4.2, Footnote 1):
for every `n ≥ 2` and `m : ℕ`, there exists a complete near-EF1 allocation with identical unit
valuations (`w g = 1`) such that every sequence of single-item transfers (even unrestricted)
reaching any EF1 allocation makes at least `m / n` transfers. -/
theorem identical_unit_lower_bound (n : ℕ) (hn : 2 ≤ n) (m : ℕ) :
    let W : AdditiveValuation n m ℤ := ⟨fun _ _ => 1, fun _ _ => by omega⟩
    ∃ (X : BundleAllocation n m),
      X.IsComplete ∧
      IsNearEF1 W.toMonotoneValuation ⟨0, by omega⟩ X ∧
      ∀ (k : ℕ) (Y : BundleAllocation n m),
        StepPath IsSingleTransfer k X Y → W.toMonotoneValuation.IsEF1 Y → m / n ≤ k := by
  intro W
  have hn1 : 0 < n - 1 := by omega
  let assign : Fin m → Fin n := fun g => ⟨g.val % (n - 1) + 1, by
    have := Nat.mod_lt g.val hn1; omega⟩
  let X : BundleAllocation n m := BundleAllocation.ofAssignment assign
  refine ⟨X, BundleAllocation.isComplete_ofAssignment assign, ?_, ?_⟩
  · intro i hi0 j
    rw [not_ef1Envies_iff]
    have hval (a : Fin n) (S : Finset (Fin m)) :
        W.toMonotoneValuation.val a S = (S.card : ℤ) := by
      simp [W, AdditiveValuation.toMonotoneValuation, AdditiveValuation.bundleVal]
    simp only [hval]
    by_cases hj0 : j = ⟨0, by omega⟩
    · left
      have hemp : X.bundle j = ∅ := by
        ext g
        simp [X, assign, hj0, Fin.ext_iff]
      rw [hemp, Finset.card_empty]
      exact Int.natCast_nonneg _
    · have hcard_bound (a : Fin n) (ha0 : a ≠ ⟨0, by omega⟩) :
          m / (n - 1) ≤ (X.bundle a).card ∧ (X.bundle a).card ≤ m / (n - 1) + 1 := by
        have ha_pos : 1 ≤ a.val := by
          have : a.val ≠ 0 := fun h => ha0 (Fin.ext h)
          omega
        let r := a.val - 1
        have hr_lt : r < n - 1 := by omega
        have hbundle : X.bundle a = Finset.univ.filter fun g : Fin m => g.val % (n - 1) = r := by
          ext g
          simp only [X, BundleAllocation.mem_ofAssignment, assign, Finset.mem_filter,
            Finset.mem_univ, true_and, Fin.ext_iff, r]
          omega
        rw [hbundle]
        constructor
        · let f : Fin (m / (n - 1)) → Fin m := fun q =>
            ⟨q.val * (n - 1) + r, by
              have hq : q.val + 1 ≤ m / (n - 1) := q.isLt
              have hmul : (q.val + 1) * (n - 1) ≤ m :=
                (Nat.mul_le_mul_right (n - 1) hq).trans (Nat.div_mul_le_self m (n - 1))
              have : q.val * (n - 1) + (n - 1) = (q.val + 1) * (n - 1) := by ring
              omega⟩
          have hf_inj : Function.Injective f := fun q₁ q₂ hEq => by
            have hv : q₁.val * (n - 1) + r = q₂.val * (n - 1) + r := congrArg Fin.val hEq
            exact Fin.ext (Nat.eq_of_mul_eq_mul_right hn1 (Nat.add_right_cancel hv))
          have hf_mem : ∀ q, f q ∈ Finset.univ.filter fun g : Fin m => g.val % (n - 1) = r := by
            intro q
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt]
          have hsub : Finset.univ.image f ⊆
              Finset.univ.filter fun g : Fin m => g.val % (n - 1) = r :=
            Finset.image_subset_iff.2 fun q _ => hf_mem q
          calc m / (n - 1)
              = (Finset.univ.image f).card := by
                rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
            _ ≤ (Finset.univ.filter fun g : Fin m => g.val % (n - 1) = r).card :=
                Finset.card_le_card hsub
        · let hmap : Fin m → Fin (m / (n - 1) + 1) := fun g =>
            ⟨g.val / (n - 1), Nat.lt_succ_of_le (Nat.div_le_div_right g.isLt.le)⟩
          have hinj : Set.InjOn hmap (Finset.univ.filter fun g : Fin m => g.val % (n - 1) = r) := by
            intro g₁ hg₁ g₂ hg₂ hEq
            have hd : g₁.val / (n - 1) = g₂.val / (n - 1) := congrArg Fin.val hEq
            have hm₁ : g₁.val % (n - 1) = r := (Finset.mem_filter.1 hg₁).2
            have hm₂ : g₂.val % (n - 1) = r := (Finset.mem_filter.1 hg₂).2
            exact Fin.ext (by
              rw [← Nat.div_add_mod g₁.val (n - 1), ← Nat.div_add_mod g₂.val (n - 1),
                hd, hm₁, hm₂])
          calc (Finset.univ.filter fun g : Fin m => g.val % (n - 1) = r).card
              = ((Finset.univ.filter fun g : Fin m => g.val % (n - 1) = r).image hmap).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.univ : Finset (Fin (m / (n - 1) + 1))).card :=
                Finset.card_le_card (Finset.subset_univ _)
            _ = m / (n - 1) + 1 := by simp
      obtain ⟨hi_lo, _⟩ := hcard_bound i hi0
      obtain ⟨_, hj_hi⟩ := hcard_bound j hj0
      by_cases hne : (X.bundle j).Nonempty
      · right
        obtain ⟨g, hg⟩ := hne
        refine ⟨g, hg, ?_⟩
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hg), Finset.card_singleton]
        omega
      · left
        rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
        exact Int.natCast_nonneg _
  · intro k Y hPath hEF1
    have hCompAux : ∀ {r : ℕ} {A₀ Z : BundleAllocation n m},
        StepPath IsSingleTransfer r A₀ Z → A₀.IsComplete → Z.IsComplete := by
      intro r A₀ Z hp hC
      induction hp with
      | zero _ => exact hC
      | tail _ hstep ih => exact hstep.isComplete (ih hC)
    have hCompY : Y.IsComplete := hCompAux hPath (BundleAllocation.isComplete_ofAssignment assign)
    have hX0 : (X.bundle ⟨0, by omega⟩).card = 0 := by
      have hemp : X.bundle ⟨0, by omega⟩ = ∅ := by
        ext g; simp [X, assign, Fin.ext_iff]
      rw [hemp]; rfl
    have hCardU : (Y.bundle ⟨0, by omega⟩).card ≤ k := by
      have hStepCard : ∀ {r : ℕ} {A₀ Z : BundleAllocation n m},
          StepPath IsSingleTransfer r A₀ Z → (A₀.bundle ⟨0, by omega⟩).card = 0 →
          (Z.bundle ⟨0, by omega⟩).card ≤ r := by
        intro r A₀ Z hp h0
        induction hp with
        | zero _ => omega
        | tail _ hstep ih =>
          have ih' := ih h0
          obtain ⟨a, b, g, hg, hab, rfl⟩ := hstep
          by_cases hb0 : b = ⟨0, by omega⟩
          · subst hb0
            rw [BundleAllocation.transferGood_bundle_target]
            exact (Finset.card_insert_le _ _).trans (by omega)
          · by_cases ha0 : a = ⟨0, by omega⟩
            · subst ha0
              rw [BundleAllocation.transferGood_bundle_source _ _ _ (Ne.symm hb0)]
              exact (Finset.card_le_card Finset.sdiff_subset).trans (by omega)
            · rw [BundleAllocation.transferGood_bundle_other _ _ _ (Ne.symm hb0) (Ne.symm ha0)]
              omega
      exact hStepCard hPath hX0
    have hCardOther : ∀ j : Fin n, j ≠ ⟨0, by omega⟩ →
        (Y.bundle j).card ≤ (Y.bundle ⟨0, by omega⟩).card + 1 := by
      intro j _
      have hpair := hEF1 ⟨0, by omega⟩ j
      have hval (S : Finset (Fin m)) :
          W.toMonotoneValuation.val ⟨0, by omega⟩ S = (S.card : ℤ) := by
        simp [W, AdditiveValuation.toMonotoneValuation, AdditiveValuation.bundleVal]
      simp only [hval] at hpair
      rcases hpair with hle | ⟨g, hg, hle⟩
      · omega
      · rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hg),
          Finset.card_singleton] at hle
        omega
    have hSum : m ≤ n * k + (n - 1) := by
      rw [← sum_bundle_card_eq_of_isComplete hCompY]
      let u₀ : Fin n := ⟨0, by omega⟩
      have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin n => (Y.bundle j).card)
        (Finset.mem_univ u₀)
      rw [← hsplit]
      have hrest : ∑ j ∈ Finset.univ.erase u₀, (Y.bundle j).card ≤ (n - 1) * (k + 1) := by
        calc ∑ j ∈ Finset.univ.erase u₀, (Y.bundle j).card
            ≤ ∑ _j ∈ Finset.univ.erase u₀, (k + 1) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj0 : j ≠ u₀ := (Finset.mem_erase.1 hj).1
              have := hCardOther j hj0
              omega
          _ = (n - 1) * (k + 1) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ,
                Fintype.card_fin]
              rfl
      have hCardU' : (Y.bundle u₀).card ≤ k := hCardU
      have : n * k + (n - 1) = k + (n - 1) * (k + 1) := by
        have h1 : n = (n - 1) + 1 := by omega
        calc n * k + (n - 1) = ((n - 1) + 1) * k + (n - 1) := by rw [← h1]
          _ = k + (n - 1) * (k + 1) := by ring
      omega
    have hn0 : 0 < n := by omega
    have hlt : m < n * (k + 1) := by
      have : n * (k + 1) = n * k + n := by ring
      omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hn0).2 (by rw [mul_comm]; exact hlt))

private theorem algo1Path_additive_inv {W : AdditiveValuation n m R} {w : Fin m → R}
    (hw : ∀ i, W.weight i = w) {u : Fin n} {k : ℕ} {A Y : BundleAllocation n m}
    (hp : StepPath (IsAlgo1Step W.toMonotoneValuation u) k A Y) :
    A.bundle u ⊆ Y.bundle u ∧
      (Y.bundle u).card = (A.bundle u).card + k ∧
      (∀ j : Fin n, j ≠ u → Y.bundle j ⊆ A.bundle j) ∧
      (∀ j : Fin n, j ≠ u → A.bundle j \ Y.bundle j ⊆ Y.bundle u) ∧
      (∀ j : Fin n, j ≠ u → ∀ g ∈ A.bundle j \ Y.bundle j, ∀ h ∈ Y.bundle j, w h ≤ w g) ∧
      (∀ j : Fin n, j ≠ u → (A.bundle j \ Y.bundle j).card ≤ (Y.bundle j).card) ∧
      k = ∑ j ∈ Finset.univ.erase u, (A.bundle j \ Y.bundle j).card := by
  have hv : ∀ i, W.toMonotoneValuation.val i = fun S => ∑ g ∈ S, w g := fun i => by
    funext S
    simp [AdditiveValuation.toMonotoneValuation, AdditiveValuation.bundleVal, hw]
  induction hp with
  | zero A₀ =>
    refine ⟨Finset.Subset.rfl, by omega, fun _ _ => Finset.Subset.rfl,
      fun _ _ => by simp, fun _ _ _ hg => by simp at hg, fun _ _ => by simp, by simp⟩
  | @tail r A₀ B C _ hstep ih =>
    obtain ⟨hAuB, hCardB, hSubB, hTransB, hMaxB, hCardLeB, hSumB⟩ := ih
    obtain ⟨_, i, g, hgB, hiu, hEnvB, hBestB, hEqC⟩ := hstep
    subst hEqC
    have hCu : (B.transferGood i u g hgB).bundle u = insert g (B.bundle u) :=
      BundleAllocation.transferGood_bundle_target ..
    have hCi : (B.transferGood i u g hgB).bundle i = B.bundle i \ {g} :=
      BundleAllocation.transferGood_bundle_source B g hgB hiu
    have hg_not_u : g ∉ B.bundle u := fun hgu => hiu (B.eq_of_mem_bundle hgB hgu)
    have hSplitI : A₀.bundle i \ (B.bundle i \ {g}) = insert g (A₀.bundle i \ B.bundle i) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxA, hnot⟩
        by_cases hxg : x = g
        · exact Or.inl hxg
        · exact Or.inr ⟨hxA, fun hxB => hnot ⟨hxB, hxg⟩⟩
      · rintro (rfl | ⟨hxA, hxNotB⟩)
        · exact ⟨hSubB i hiu hgB, fun h => h.2 rfl⟩
        · exact ⟨hxA, fun h => hxNotB h.1⟩
    have hgNotT : g ∉ A₀.bundle i \ B.bundle i := fun h => (Finset.mem_sdiff.1 h).2 hgB
    refine ⟨hAuB.trans (hCu ▸ Finset.subset_insert g (B.bundle u)),
      by rw [hCu, Finset.card_insert_of_notMem hg_not_u]; omega, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hju
      rcases eq_or_ne j i with rfl | hji
      · rw [hCi]; exact Finset.sdiff_subset.trans (hSubB j hiu)
      · rw [BundleAllocation.transferGood_bundle_other B g hgB hju hji]; exact hSubB j hju
    · intro j hju x hx
      rw [hCu]
      rcases eq_or_ne j i with rfl | hji
      · rw [hCi, hSplitI] at hx
        rcases Finset.mem_insert.1 hx with rfl | hxT
        · exact Finset.mem_insert_self x _
        · exact Finset.mem_insert_of_mem (hTransB j hiu hxT)
      · rw [BundleAllocation.transferGood_bundle_other B g hgB hju hji] at hx
        exact Finset.mem_insert_of_mem (hTransB j hju hx)
    · intro j hju x hx h hh
      rcases eq_or_ne j i with rfl | hji
      · rw [hCi, hSplitI] at hx
        rw [hCi] at hh
        have hhB : h ∈ B.bundle j := (Finset.mem_sdiff.1 hh).1
        rcases Finset.mem_insert.1 hx with rfl | hxT
        · have hle := weight_le_of_valMinusBest_eq (W := W) (i := u) hgB hBestB h hhB
          simpa only [hw u] using hle
        · exact hMaxB j hiu x hxT h hhB
      · rw [BundleAllocation.transferGood_bundle_other B g hgB hju hji] at hx hh
        exact hMaxB j hju x hx h hh
    · intro j hju
      rcases eq_or_ne j i with rfl | hji
      · rw [hCi, hSplitI, Finset.card_insert_of_notMem hgNotT]
        let T := A₀.bundle j \ B.bundle j
        have hSumLt : ∑ x ∈ T, w x < ∑ h ∈ B.bundle j \ {g}, w h := by
          have hT_le : ∑ x ∈ T, w x ≤ ∑ x ∈ B.bundle u, w x :=
            Finset.sum_le_sum_of_subset_of_nonneg (hTransB j hiu) fun x _ _ =>
              hw u ▸ W.weight_nonneg u x
          have hEnvLt := hEnvB.2 g hgB
          simp only [hv] at hEnvLt
          exact lt_of_le_of_lt hT_le hEnvLt
        have hCiNe : (B.bundle j \ {g}).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty.1 hemp, Finset.sum_empty] at hSumLt
          have hTnonneg : 0 ≤ ∑ x ∈ T, w x :=
            Finset.sum_nonneg fun x _ => hw u ▸ W.weight_nonneg u x
          exact not_lt_of_ge hTnonneg hSumLt
        let M := ((B.bundle j \ {g}).image w).max' (hCiNe.image w)
        have hM_nonneg : 0 ≤ M := by
          obtain ⟨h₀, hh₀⟩ := hCiNe
          exact (hw u ▸ W.weight_nonneg u h₀).trans
            (Finset.le_max' _ _ (Finset.mem_image_of_mem w hh₀))
        have hCi_le : ∑ h ∈ B.bundle j \ {g}, w h ≤ (B.bundle j \ {g}).card • M := by
          calc ∑ h ∈ B.bundle j \ {g}, w h
              ≤ ∑ _h ∈ B.bundle j \ {g}, M := Finset.sum_le_sum fun h hh =>
                Finset.le_max' _ _ (Finset.mem_image_of_mem w hh)
            _ = (B.bundle j \ {g}).card • M := Finset.sum_const M
        have hT_ge : T.card • M ≤ ∑ x ∈ T, w x := by
          obtain ⟨hM, hhM, hMEq⟩ := Finset.mem_image.1
            (((B.bundle j \ {g}).image w).max'_mem (hCiNe.image w))
          calc T.card • M = ∑ _x ∈ T, M := (Finset.sum_const M).symm
            _ ≤ ∑ x ∈ T, w x := Finset.sum_le_sum fun x hx =>
                (hMEq.symm : M = w hM).le.trans
                  (hMaxB j hiu x hx hM (Finset.mem_sdiff.1 hhM).1)
        have hCardLt : T.card < (B.bundle j \ {g}).card := by
          by_contra hge
          push Not at hge
          have hcontra : ∑ h ∈ B.bundle j \ {g}, w h ≤ ∑ x ∈ T, w x :=
            hCi_le.trans ((nsmul_le_nsmul_left hM_nonneg hge).trans hT_ge)
          exact not_lt_of_ge hcontra hSumLt
        change T.card + 1 ≤ (B.bundle j \ {g}).card
        omega
      · rw [BundleAllocation.transferGood_bundle_other B g hgB hju hji]
        exact hCardLeB j hju
    · have hi_mem : i ∈ Finset.univ.erase u := Finset.mem_erase.2 ⟨hiu, Finset.mem_univ i⟩
      rw [hSumB, ← Finset.add_sum_erase _ (fun j => (A₀.bundle j \ B.bundle j).card) hi_mem,
        ← Finset.add_sum_erase _ (fun j => (A₀.bundle j \ (B.transferGood i u g hgB).bundle j).card)
          hi_mem]
      have hOtherEq : ∑ j ∈ (Finset.univ.erase u).erase i,
          (A₀.bundle j \ (B.transferGood i u g hgB).bundle j).card =
          ∑ j ∈ (Finset.univ.erase u).erase i, (A₀.bundle j \ B.bundle j).card := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.1 hj).1
        have hju : j ≠ u := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
        rw [BundleAllocation.transferGood_bundle_other B g hgB hju hji]
      rw [hOtherEq, hCi, hSplitI, Finset.card_insert_of_notMem hgNotT]
      omega

/-- **Sharp Repair 2 of Lemma 4.2 (`lem:ef1_identical_complexity`)**: For *arbitrary* identical
additive valuations, Algorithm 1 reaches an EF1 allocation in at most `m / 2` valid transfers to
`u`. -/
theorem ef1Restorer_card_le_half_of_additive {W : AdditiveValuation n m R} {w : Fin m → R}
    (hw : ∀ i, W.weight i = w) {u : Fin n} {A : BundleAllocation n m}
    (hNear : IsNearEF1 W.toMonotoneValuation u A) :
    let res := ef1RestorerRun W.toMonotoneValuation u (m - (A.bundle u).card) A
    W.toMonotoneValuation.IsEF1 res.1 ∧
      StepPath (IsValidTransferFromEnviedTo W.toMonotoneValuation u) res.2 A res.1 ∧
      res.2 ≤ m / 2 := by
  have hv : ∀ i, W.toMonotoneValuation.val i = fun S => ∑ g ∈ S, w g := fun i => by
    funext S
    simp [AdditiveValuation.toMonotoneValuation, AdditiveValuation.bundleVal, hw]
  set res := ef1RestorerRun W.toMonotoneValuation u (m - (A.bundle u).card) A
  obtain ⟨hEF1, hPath, _⟩ :=
    ef1RestorerRun_correct hv (m - (A.bundle u).card) A hNear le_rfl
  refine ⟨hEF1, hPath.mono fun _ _ h => h.toValidTransferFromEnviedTo, ?_⟩
  obtain ⟨_, hCardY, _, _, _, hCardLeY, hSumY⟩ := algo1Path_additive_inv hw hPath
  have hCardY' : (res.1.bundle u).card = (A.bundle u).card + res.2 := hCardY
  have hRest : res.2 ≤ ∑ j ∈ Finset.univ.erase u, (res.1.bundle j).card := by
    rw [hSumY]
    exact Finset.sum_le_sum fun j hj => hCardLeY j (Finset.mem_erase.1 hj).1
  have hTotal : (res.1.bundle u).card + ∑ j ∈ Finset.univ.erase u, (res.1.bundle j).card ≤ m := by
    rw [Finset.add_sum_erase _ (fun j => (res.1.bundle j).card) (Finset.mem_univ u)]
    exact sum_bundle_card_le res.1
  omega

/-- **Counterexample to Lemma 4.2 (`lem:ef1_identical_complexity`) and Theorem 3.5 (`thm:identical`)
for arbitrary identical additive valuations**: with `n = 3` agents, `m = 7` items of identical
positive additive weights `(1, 1, 1, 1, 1, 1, 6)`, and complete near-EF1 allocation
`X = (∅, {0,1,2,3,4,5}, {6})`, Algorithm 1 requires `3 > 7 / 3` transfers, and moreover no
sequence of `≤ 2` arbitrary single-item transfers can reach any EF1 allocation. -/
theorem counterexample_identical_additive_mn_bound :
    let w : Fin 7 → ℤ := fun g => if g.val < 6 then 1 else 6
    let W : AdditiveValuation 3 7 ℤ := ⟨fun _ => w, fun _ g => by dsimp [w]; split_ifs <;> omega⟩
    let X : BundleAllocation 3 7 :=
      BundleAllocation.ofAssignment (fun g : Fin 7 => if g.val < 6 then (1 : Fin 3) else 2)
    X.IsComplete ∧
      (∀ i g, 0 < W.weight i g) ∧
      IsNearEF1 W.toMonotoneValuation (0 : Fin 3) X ∧
      (ef1RestorerRun W.toMonotoneValuation (0 : Fin 3) 7 X).2 = 3 ∧
      (∀ (k : ℕ) (Y : BundleAllocation 3 7),
        StepPath IsSingleTransfer k X Y → W.toMonotoneValuation.IsEF1 Y → 3 ≤ k) := by
  let w : Fin 7 → ℤ := fun g => if g.val < 6 then 1 else 6
  let W : AdditiveValuation 3 7 ℤ := ⟨fun _ => w, fun _ g => by dsimp [w]; split_ifs <;> omega⟩
  let f : Fin 7 → Fin 3 := fun g => if g.val < 6 then (1 : Fin 3) else 2
  let X : BundleAllocation 3 7 := BundleAllocation.ofAssignment f
  have hPos : ∀ i g, 0 < W.weight i g := fun _ g => by dsimp [W, w]; split_ifs <;> omega
  have hNear : IsNearEF1 W.toMonotoneValuation (0 : Fin 3) X := by decide
  have hLower : ∀ (k : ℕ) (Y : BundleAllocation 3 7),
      StepPath IsSingleTransfer k X Y → W.toMonotoneValuation.IsEF1 Y → 3 ≤ k := by
    intro k Y hPath hEF1
    by_contra hlt
    push Not at hlt
    have hMovedAux : ∀ {r : ℕ} {A₀ Z : BundleAllocation 3 7},
        StepPath IsSingleTransfer r A₀ Z → A₀ = X →
        (Finset.univ.filter fun g : Fin 7 => g ∉ Z.bundle (f g)).card ≤ r := by
      intro r A₀ Z hp hEqA
      induction hp with
      | zero _ =>
        subst hEqA
        have : (Finset.univ.filter fun g : Fin 7 => g ∉ X.bundle (f g)) = ∅ := by
          ext g; simp [X]
        rw [this]; simp
      | @tail s _ B C _ hstep ih =>
        have ih' := ih hEqA
        obtain ⟨a, b, g₀, hg₀, hab, rfl⟩ := hstep
        have hsub : (Finset.univ.filter fun g : Fin 7 =>
            g ∉ (B.transferGood a b g₀ hg₀).bundle (f g)) ⊆
            insert g₀ (Finset.univ.filter fun g : Fin 7 => g ∉ B.bundle (f g)) := by
          intro g hg
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hg ⊢
          by_cases hEq : g = g₀
          · exact Or.inl hEq
          · right
            intro hgB
            apply hg
            by_cases hfb : f g = b
            · rw [hfb, BundleAllocation.transferGood_bundle_target]
              exact Finset.mem_insert_of_mem (hfb ▸ hgB)
            · by_cases hfa : f g = a
              · rw [hfa, BundleAllocation.transferGood_bundle_source B g₀ hg₀ hab]
                exact Finset.mem_sdiff.2 ⟨hfa ▸ hgB, by simp [hEq]⟩
              · rw [BundleAllocation.transferGood_bundle_other B g₀ hg₀ hfb hfa]
                exact hgB
        exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
    have hMoved := hMovedAux hPath rfl
    let S₁ : Finset (Fin 7) := Finset.univ.filter fun g : Fin 7 => g.val < 6
    let g₆ : Fin 7 := ⟨6, by omega⟩
    have hS₁_card : S₁.card = 6 := by decide
    have hValUnit (a : Fin 3) (T : Finset (Fin 7)) (hT : g₆ ∉ T) :
        W.bundleVal a T = (T.card : ℤ) := by
      have h1 : ∀ x ∈ T, W.weight a x = 1 := fun x hx => by
        dsimp [W, w]
        have hx6 : x.val < 6 := by
          have : x ≠ g₆ := fun hEq => hT (hEq ▸ hx)
          have hval : x.val ≠ 6 := fun h => this (Fin.ext h)
          omega
        simp [hx6]
      rw [AdditiveValuation.bundleVal, Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    by_cases hg6_0 : g₆ ∈ Y.bundle 0
    · have hg6_moved : g₆ ∈ Finset.univ.filter fun g : Fin 7 => g ∉ Y.bundle (f g) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, g₆]
        intro hmem
        have := Y.eq_of_mem_bundle hg6_0 hmem
        simp [Fin.ext_iff] at this
      have hS₁_left : (S₁ \ Y.bundle 1).card ≤ 1 := by
        have hsub : insert g₆ (S₁ \ Y.bundle 1) ⊆
            Finset.univ.filter fun g : Fin 7 => g ∉ Y.bundle (f g) := by
          intro g hg
          rcases Finset.mem_insert.1 hg with rfl | hg'
          · exact hg6_moved
          · obtain ⟨hgS, hgNot⟩ := Finset.mem_sdiff.1 hg'
            have hlt6 : g.val < 6 := (Finset.mem_filter.1 hgS).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, ite_eq_left hlt6]
            exact hgNot
        have hg6_not : g₆ ∉ S₁ \ Y.bundle 1 := by
          intro h; have := (Finset.mem_filter.1 (Finset.mem_sdiff.1 h).1).2; simp [g₆] at this
        have hle := (Finset.card_le_card hsub).trans hMoved
        rw [Finset.card_insert_of_notMem hg6_not] at hle
        omega
      have hg6_not2 : g₆ ∉ Y.bundle 2 := fun h => by
        have := Y.eq_of_mem_bundle hg6_0 h; simp [Fin.ext_iff] at this
      have hY2_sub : Y.bundle 2 ⊆ S₁ \ Y.bundle 1 := by
        intro g hg
        have hg_ne6 : g ≠ g₆ := fun hEq => hg6_not2 (hEq ▸ hg)
        have hlt6 : g.val < 6 := by
          have : g.val ≠ 6 := fun h => hg_ne6 (Fin.ext h); omega
        refine Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt6⟩, fun h1 => ?_⟩
        have := Y.eq_of_mem_bundle hg h1; simp [Fin.ext_iff] at this
      have hY2_val : W.bundleVal 2 (Y.bundle 2) ≤ 1 := by
        rw [hValUnit 2 _ hg6_not2]
        have := (Finset.card_le_card hY2_sub).trans hS₁_left
        omega
      have hY1_cap : 5 ≤ (S₁ ∩ Y.bundle 1).card := by
        have := Finset.card_sdiff_add_card_inter S₁ (Y.bundle 1)
        omega
      have hY1_sdiff_ge : ∀ g ∈ Y.bundle 1, 4 ≤ W.bundleVal 2 (Y.bundle 1 \ {g}) := by
        intro g _
        have hsub : (S₁ ∩ Y.bundle 1) \ {g} ⊆ Y.bundle 1 \ {g} :=
          Finset.sdiff_subset_sdiff Finset.inter_subset_right Finset.Subset.rfl
        have hcard : 4 ≤ ((S₁ ∩ Y.bundle 1) \ {g}).card := by
          have := Finset.card_sdiff_add_card_inter (S₁ ∩ Y.bundle 1) {g}
          have hle1 : ((S₁ ∩ Y.bundle 1) ∩ {g}).card ≤ 1 :=
            (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
          omega
        have hg6_not : g₆ ∉ (S₁ ∩ Y.bundle 1) \ {g} := by
          intro h; have := (Finset.mem_filter.1 (Finset.mem_inter.1 (Finset.mem_sdiff.1 h).1).1).2
          simp [g₆] at this
        have hsum_le : W.bundleVal 2 ((S₁ ∩ Y.bundle 1) \ {g}) ≤
            W.bundleVal 2 (Y.bundle 1 \ {g}) := W.toMonotoneValuation.mono 2 hsub
        rw [hValUnit 2 _ hg6_not] at hsum_le
        omega
      have hpair := hEF1 2 1
      simp only [AdditiveValuation.toMonotoneValuation_val] at hpair
      rcases hpair with hle | ⟨g, hg, hle⟩
      · have hne : (Y.bundle 1).Nonempty := Finset.card_pos.1 (by
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S₁) (s₂ := Y.bundle 1))
          omega)
        obtain ⟨g, hg⟩ := hne
        have hmono_g : W.bundleVal 2 (Y.bundle 1 \ {g}) ≤ W.bundleVal 2 (Y.bundle 1) :=
          W.toMonotoneValuation.mono 2 Finset.sdiff_subset
        have := (hY1_sdiff_ge g hg).trans hmono_g
        omega
      · have := hY1_sdiff_ge g hg
        omega
    · have hY0_sub : Y.bundle 0 ⊆ Finset.univ.filter fun g : Fin 7 => g ∉ Y.bundle (f g) := by
        intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hmem
        have hEq := Y.eq_of_mem_bundle hg hmem
        dsimp [f] at hEq
        split_ifs at hEq <;> simp [Fin.ext_iff] at hEq
      have hY0_val : W.bundleVal 0 (Y.bundle 0) ≤ 2 := by
        rw [hValUnit 0 _ hg6_0]
        have := (Finset.card_le_card hY0_sub).trans hMoved
        omega
      have hS₁_left : (S₁ \ Y.bundle 1).card ≤ 2 := by
        have hsub : S₁ \ Y.bundle 1 ⊆
            Finset.univ.filter fun g : Fin 7 => g ∉ Y.bundle (f g) := by
          intro g hg
          obtain ⟨hgS, hgNot⟩ := Finset.mem_sdiff.1 hg
          have hlt6 : g.val < 6 := (Finset.mem_filter.1 hgS).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, ite_eq_left hlt6]
          exact hgNot
        exact (Finset.card_le_card hsub).trans (by omega)
      have hY1_cap : 4 ≤ (S₁ ∩ Y.bundle 1).card := by
        have := Finset.card_sdiff_add_card_inter S₁ (Y.bundle 1)
        omega
      have hY1_sdiff_ge : ∀ g ∈ Y.bundle 1, 3 ≤ W.bundleVal 0 (Y.bundle 1 \ {g}) := by
        intro g _
        have hsub : (S₁ ∩ Y.bundle 1) \ {g} ⊆ Y.bundle 1 \ {g} :=
          Finset.sdiff_subset_sdiff Finset.inter_subset_right Finset.Subset.rfl
        have hcard : 3 ≤ ((S₁ ∩ Y.bundle 1) \ {g}).card := by
          have := Finset.card_sdiff_add_card_inter (S₁ ∩ Y.bundle 1) {g}
          have hle1 : ((S₁ ∩ Y.bundle 1) ∩ {g}).card ≤ 1 :=
            (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
          omega
        have hg6_not : g₆ ∉ (S₁ ∩ Y.bundle 1) \ {g} := by
          intro h; have := (Finset.mem_filter.1 (Finset.mem_inter.1 (Finset.mem_sdiff.1 h).1).1).2
          simp [g₆] at this
        have hsum_le : W.bundleVal 0 ((S₁ ∩ Y.bundle 1) \ {g}) ≤
            W.bundleVal 0 (Y.bundle 1 \ {g}) := W.toMonotoneValuation.mono 0 hsub
        rw [hValUnit 0 _ hg6_not] at hsum_le
        omega
      have hpair := hEF1 0 1
      simp only [AdditiveValuation.toMonotoneValuation_val] at hpair
      rcases hpair with hle | ⟨g, hg, hle⟩
      · have hne : (Y.bundle 1).Nonempty := Finset.card_pos.1 (by
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S₁) (s₂ := Y.bundle 1))
          omega)
        obtain ⟨g, hg⟩ := hne
        have hmono_g : W.bundleVal 0 (Y.bundle 1 \ {g}) ≤ W.bundleVal 0 (Y.bundle 1) :=
          W.toMonotoneValuation.mono 0 Finset.sdiff_subset
        have := (hY1_sdiff_ge g hg).trans hmono_g
        omega
      · have := hY1_sdiff_ge g hg
        omega
  have hAlgoSteps : (ef1RestorerRun W.toMonotoneValuation (0 : Fin 3) 7 X).2 = 3 := by
    have hv : ∀ i, W.toMonotoneValuation.val i = fun S => ∑ g ∈ S, w g := fun i => by
      funext S; simp [W, AdditiveValuation.toMonotoneValuation, AdditiveValuation.bundleVal]
    have hX0 : (X.bundle 0).card = 0 := by
      have : X.bundle 0 = ∅ := by
        ext g; simp [X, f]; split_ifs <;> simp [Fin.ext_iff]
      rw [this]; rfl
    have hrun := ef1RestorerRun_correct hv 7 X hNear (by omega)
    have hle3 : (ef1RestorerRun W.toMonotoneValuation (0 : Fin 3) 7 X).2 ≤ 3 := by
      have hhalf := (ef1Restorer_card_le_half_of_additive (W := W) (fun _ => rfl) hNear).2.2
      simpa only [hX0, Nat.sub_zero] using hhalf
    have hge3 : 3 ≤ (ef1RestorerRun W.toMonotoneValuation (0 : Fin 3) 7 X).2 :=
      hLower _ _ (hrun.2.1.mono fun _ _ h => h.1.2.1) hrun.1
    omega
  exact ⟨BundleAllocation.isComplete_ofAssignment f, hPos, hNear, hAlgoSteps, hLower⟩

/-- **Theorem 3.5 (`thm:identical`)**: Combined identical-valuations restoration theorem (goods):
positive solution for arbitrary identical monotone valuations (with `u` the sole recipient from
EF1-envied donors). -/
theorem thm_identical_monotone {V : MonotoneValuation n m R} (hId : IsIdentical V)
    {u : Fin n} {A : BundleAllocation n m} (hNear : IsNearEF1 V u A) :
    ∃ (B : BundleAllocation n m) (k : ℕ),
      V.IsEF1 B ∧ StepPath (IsValidTransferFromEnviedTo V u) k A B :=
  lem_ef1_identical_monotone hId hNear

end IdenticalAdditive

/-! ### Appendix A: Identical Valuations for Chores -/

section IdenticalChores

variable {n m : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- Valid chore transfer from an agent `i` who EF1-envies `u` directly to `u` (Theorem A.10). -/
@[expose] def ChoresIsValidTransferFromEnvierTo (V : AntitoneValuation n m R) (u : Fin n)
    (A B : BundleAllocation n m) : Prop :=
  ChoresIsValidTransfer V u A B ∧
    ∃ (i : Fin n) (c : Fin m) (hc : c ∈ A.bundle i),
      i ≠ u ∧ ChoresEF1Envies V A i u ∧ B = A.transferGood i u c hc

/-- Negation duality for `ChoresIsValidTransferFromEnvierTo`. -/
theorem choresIsValidTransferFromEnvierTo_iff_negate {V : AntitoneValuation n m R}
    {v : Finset (Fin m) → R} (hv : ∀ k, V.val k = v) (u : Fin n) (A B : BundleAllocation n m) :
    ChoresIsValidTransferFromEnvierTo V u A B ↔
      IsValidTransferFromEnviedTo V.negate u A B := by
  simp only [ChoresIsValidTransferFromEnvierTo, IsValidTransferFromEnviedTo,
    choresIsValidTransfer_iff_negate hv, choresEF1Envies_iff_negate hv]

/-- **Algorithm 3 (`algo:EF1_identical_chores`)** expressed via exact negation duality with
Algorithm 1: at each step selects the donor `i ≠ u` minimizing `choresValMinusWorst` and
transfers its worst chore `c_{i,worst}` to `u`. -/
@[expose] def ef1RestorerChoresRun (V : AntitoneValuation n m R) (u : Fin n) (fuel : ℕ)
    (A : BundleAllocation n m) : BundleAllocation n m × ℕ :=
  ef1RestorerRun V.negate u fuel A

/-- **Lemma A.8 (`lem:ef1_identical_monotone_chores`)** and Part 1 of **Theorem A.10
(`thm:identical_chores`)**: for any identical antitone (chore) valuation and near-EF1 allocation
`A`, `EF1-Restoration` for chores admits a positive solution in which `u` is the sole recipient
and every donor EF1-envies `u`. -/
theorem lem_ef1_identical_monotone_chores {V : AntitoneValuation n m R}
    (hId : ChoresIsIdentical V) {u : Fin n} {A : BundleAllocation n m}
    (hNear : ChoresIsNearEF1 V u A) :
    ∃ (B : BundleAllocation n m) (k : ℕ),
      ChoresIsEF1 V B ∧ StepPath (ChoresIsValidTransferFromEnvierTo V u) k A B := by
  obtain ⟨v, hv⟩ := hId
  have hIdNeg : IsIdentical V.negate := ⟨fun S => -v S, fun i => by
    funext S; simp [hv]⟩
  have hNearNeg : IsNearEF1 V.negate u A := (choresIsNearEF1_iff_negate hv u A).1 hNear
  obtain ⟨B, k, hEF1Neg, hPathNeg⟩ := lem_ef1_identical_monotone hIdNeg hNearNeg
  refine ⟨B, k, (choresIsEF1_iff_negate hv B).2 hEF1Neg,
    hPathNeg.mono fun X Y h => (choresIsValidTransferFromEnvierTo_iff_negate hv u X Y).2 h⟩

/-- Corollary: `ChoresEF1Restorable` always holds for identical monotone chore valuations. -/
theorem choresEF1Restorable_of_identical {V : AntitoneValuation n m R}
    (hId : ChoresIsIdentical V) {u : Fin n} {A : BundleAllocation n m}
    (hNear : ChoresIsNearEF1 V u A) :
    ChoresEF1Restorable V u A := by
  obtain ⟨B, _, hEF1, hPath⟩ := lem_ef1_identical_monotone_chores hId hNear
  exact ⟨B, (hPath.mono fun _ _ h => h.1).reflTransGen, hEF1⟩

/-- **Sharp Repair 1 of Lemma A.9 (`lem:ef1_identical_complexity_chores`)**: for identical uniform
or binary additive chores (`w c ∈ {0, -c₀}` with `0 < c₀`), Algorithm 3 restores EF1 in at most
`m / n` valid transfers to `u`. -/
theorem ef1RestorerChores_card_le_div_of_uniform {W : ChoreAdditiveValuation n m R}
    {w : Fin m → R} (hw : ∀ i, W.weight i = w) {c₀ : R} (hc₀ : 0 < c₀)
    (hunif : ∀ c : Fin m, w c = 0 ∨ w c = -c₀) {u : Fin n} {A : BundleAllocation n m}
    (hNear : ChoresIsNearEF1 W.toAntitoneValuation u A) :
    let res := ef1RestorerChoresRun W.toAntitoneValuation u (m - (A.bundle u).card) A
    ChoresIsEF1 W.toAntitoneValuation res.1 ∧
      StepPath (ChoresIsValidTransferFromEnvierTo W.toAntitoneValuation u) res.2 A res.1 ∧
      res.2 ≤ m / n := by
  have hv : ∀ i, W.toAntitoneValuation.val i = fun S => ∑ c ∈ S, w c := fun i => by
    funext S
    simp [ChoreAdditiveValuation.bundleVal_eq_sum, hw]
  have hNearNeg : IsNearEF1 W.negate.toMonotoneValuation u A := by
    rw [← W.negate_toMonotoneValuation]
    exact (choresIsNearEF1_iff_negate hv u A).1 hNear
  have hwNeg : ∀ i, W.negate.weight i = fun c => -w c := fun i => by
    funext c; simp [hw]
  have hunifNeg : ∀ c : Fin m, -w c = 0 ∨ -w c = c₀ := fun c => by
    rcases hunif c with h0 | h1
    · left; simp [h0]
    · right; simp [h1]
  have hGood := ef1Restorer_card_le_div_of_uniform hwNeg hc₀ hunifNeg hNearNeg
  dsimp only [ef1RestorerChoresRun]
  rw [W.negate_toMonotoneValuation]
  refine ⟨?_, ?_, hGood.2.2⟩
  · exact (choresIsEF1_iff_negate hv _).2 (W.negate_toMonotoneValuation.symm ▸ hGood.1)
  · refine hGood.2.1.mono fun X Y h => ?_
    exact (choresIsValidTransferFromEnvierTo_iff_negate hv u X Y).2
      (W.negate_toMonotoneValuation.symm ▸ h)

/-- **Sharp Repair 2 of Lemma A.9 (`lem:ef1_identical_complexity_chores`)**: for arbitrary
identical additive chores, Algorithm 3 restores EF1 in at most `m / 2` valid transfers to `u`. -/
theorem ef1RestorerChores_card_le_half_of_additive {W : ChoreAdditiveValuation n m R}
    {w : Fin m → R} (hw : ∀ i, W.weight i = w) {u : Fin n} {A : BundleAllocation n m}
    (hNear : ChoresIsNearEF1 W.toAntitoneValuation u A) :
    let res := ef1RestorerChoresRun W.toAntitoneValuation u (m - (A.bundle u).card) A
    ChoresIsEF1 W.toAntitoneValuation res.1 ∧
      StepPath (ChoresIsValidTransferFromEnvierTo W.toAntitoneValuation u) res.2 A res.1 ∧
      res.2 ≤ m / 2 := by
  have hv : ∀ i, W.toAntitoneValuation.val i = fun S => ∑ c ∈ S, w c := fun i => by
    funext S
    simp [ChoreAdditiveValuation.bundleVal_eq_sum, hw]
  have hNearNeg : IsNearEF1 W.negate.toMonotoneValuation u A := by
    rw [← W.negate_toMonotoneValuation]
    exact (choresIsNearEF1_iff_negate hv u A).1 hNear
  have hwNeg : ∀ i, W.negate.weight i = fun c => -w c := fun i => by
    funext c; simp [hw]
  have hGood := ef1Restorer_card_le_half_of_additive hwNeg hNearNeg
  dsimp only [ef1RestorerChoresRun]
  rw [W.negate_toMonotoneValuation]
  refine ⟨?_, ?_, hGood.2.2⟩
  · exact (choresIsEF1_iff_negate hv _).2 (W.negate_toMonotoneValuation.symm ▸ hGood.1)
  · refine hGood.2.1.mono fun X Y h => ?_
    exact (choresIsValidTransferFromEnvierTo_iff_negate hv u X Y).2
      (W.negate_toMonotoneValuation.symm ▸ h)

/-- **Counterexample to Lemma A.9 (`lem:ef1_identical_complexity_chores`) and Theorem A.10 for
arbitrary identical additive chores**: with `n = 3`, `m = 7`, and negative weights
`(-1, -1, -1, -1, -1, -1, -6)`, Algorithm 3 takes `3 > 7 / 3` transfers and no sequence of `≤ 2`
single-item transfers reaches any chore-EF1 allocation. -/
theorem counterexample_identical_additive_chores_mn_bound :
    let w : Fin 7 → ℤ := fun c => if c.val < 6 then -1 else -6
    let W : ChoreAdditiveValuation 3 7 ℤ :=
      ⟨fun _ => w, fun _ c => by dsimp [w]; split_ifs <;> omega⟩
    let X : BundleAllocation 3 7 :=
      BundleAllocation.ofAssignment (fun c : Fin 7 => if c.val < 6 then (1 : Fin 3) else 2)
    X.IsComplete ∧
      (∀ i c, W.weight i c < 0) ∧
      ChoresIsNearEF1 W.toAntitoneValuation (0 : Fin 3) X ∧
      (ef1RestorerChoresRun W.toAntitoneValuation (0 : Fin 3) 7 X).2 = 3 ∧
      (∀ (k : ℕ) (Y : BundleAllocation 3 7),
        StepPath IsSingleTransfer k X Y → ChoresIsEF1 W.toAntitoneValuation Y → 3 ≤ k) := by
  let w : Fin 7 → ℤ := fun c => if c.val < 6 then -1 else -6
  let W : ChoreAdditiveValuation 3 7 ℤ :=
    ⟨fun _ => w, fun _ c => by dsimp [w]; split_ifs <;> omega⟩
  let X : BundleAllocation 3 7 :=
    BundleAllocation.ofAssignment (fun c : Fin 7 => if c.val < 6 then (1 : Fin 3) else 2)
  have hGood := counterexample_identical_additive_mn_bound
  have hv : ∀ i, W.toAntitoneValuation.val i = fun S => ∑ c ∈ S, w c := fun i => by
    funext S; simp [W, ChoreAdditiveValuation.bundleVal_eq_sum]
  have hNegEq : W.toAntitoneValuation.negate =
      (⟨fun _ g => if g.val < 6 then (1 : ℤ) else 6, fun _ g => by split_ifs <;> omega⟩ :
        AdditiveValuation 3 7 ℤ).toMonotoneValuation := by
    rw [W.negate_toMonotoneValuation]
    congr 1
    have hweq : W.negate.weight = fun _ (g : Fin 7) => if g.val < 6 then (1 : ℤ) else 6 := by
      funext _ g; simp only [ChoreAdditiveValuation.negate_weight, W, w]; split_ifs <;> omega
    cases h1 : W.negate
    rw [h1] at hweq
    simp only at hweq
    subst hweq
    rfl
  refine ⟨hGood.1, fun _ c => by dsimp [W, w]; split_ifs <;> omega, ?_, ?_, ?_⟩
  · exact (choresIsNearEF1_iff_negate hv (0 : Fin 3) X).2 (hNegEq.symm ▸ hGood.2.2.1)
  · rw [ef1RestorerChoresRun, hNegEq]
    exact hGood.2.2.2.1
  · intro k Y hPath hEF1
    exact hGood.2.2.2.2 k Y hPath
      (hNegEq ▸ (choresIsEF1_iff_negate hv Y).1 hEF1)

/-- **Theorem A.10 (`thm:identical_chores`, `main.tex:811`)**: Combined identical-valuations
restoration theorem for chores: every near-EF1 chore allocation under identical antitone valuations
is restored to chore-EF1 via valid transfers of chores from agents EF1-envying `u` directly to `u`.
-/
theorem thm_identical_chores {V : AntitoneValuation n m R} (hId : ChoresIsIdentical V)
    {u : Fin n} {A : BundleAllocation n m} (hNear : ChoresIsNearEF1 V u A) :
    ∃ (B : BundleAllocation n m) (k : ℕ),
      ChoresIsEF1 V B ∧ StepPath (ChoresIsValidTransferFromEnvierTo V u) k A B :=
  lem_ef1_identical_monotone_chores hId hNear

end IdenticalChores

end Papers.arxiv_2410_14421
