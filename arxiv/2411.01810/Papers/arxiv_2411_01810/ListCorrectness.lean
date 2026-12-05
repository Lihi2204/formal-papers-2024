module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryoga Mahara, "A Polynomial-Time Algorithm
   for Fair and Efficient Allocation with a Fixed Number of Agents", arXiv:2411.01810v1,
   https://arxiv.org/abs/2411.01810v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2411_01810.ListDefs
import Mathlib.Tactic.Linarith

/-!
# Correspondence Proofs for List-Based Algorithms 1–3 (`arxiv-2411.01810`)

Proves exact state-for-state correspondence (`StateRel`) between the executable list-based
implementations in `ListDefs.lean` and the mathematical definitions in `Algorithms.lean`,
`Termination.lean`, and `BitComplexity.lean`, together with the closed-form polynomial bit-length
bound `stageBitBound` across all outer stages.

## Main results

* `Papers.«arxiv-2411.01810».stateRel_findSolutionStepList`
* `Papers.«arxiv-2411.01810».stateRel_findSolutionStepList_iter`
* `Papers.«arxiv-2411.01810».mainAlgorithmListAux_spec`
-/

public section

namespace Papers.arxiv_2411_01810

open Cslib.GameTheory.FairDivision.Indivisible
open Turing.MultiTapeTM

section ExecutableAlgorithms

/-! ### Correspondence proofs for Algorithms 1–3 -/

private theorem sum_range_map_eq_finset_sum {m : ℕ} (f : ℕ → ℚ) :
    ratListSum ((List.range m).map f) = ∑ g : Fin m, f g.val := by
  rw [ratListSum_eq_sum]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Fin.sum_univ_castSucc, ih]
    rfl

private theorem spendingList_eq {k m : ℕ} {A : BundleAllocation k m} {p : Fin m → ℚ}
    {st : List ℕ × List ℚ} (hrel : StateRel A p st) (i : Fin k) :
    spendingList k m st.1 st.2 i.val = spending p (A.bundle i) := by
  rw [spendingList_eq_sum, sum_range_map_eq_finset_sum, spending_eq_sum]
  have hfilt : Finset.univ.filter (fun g : Fin m => g ∈ A.bundle i) = A.bundle i := by
    ext g; simp
  rw [← hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : g ∈ A.bundle i
  · have heq : st.1.getD g.val k = i.val := (hrel.owner_spec i g).1 hg
    simp only [hg, ↓reduceIte, heq, beq_self_eq_true, hrel.price_spec g]
  · have hne : st.1.getD g.val k ≠ i.val := fun h => hg ((hrel.owner_spec i g).2 h)
    simp only [hg, ↓reduceIte, beq_false_of_ne hne, Bool.false_eq_true]

private theorem maxBundlePriceList_eq {k m : ℕ} {A : BundleAllocation k m} {p : Fin m → ℚ}
    {st : List ℕ × List ℚ} (hrel : StateRel A p st) (i : Fin k) :
    (A.bundle i = ∅ → maxBundlePriceList k m st.1 st.2 i.val = none) ∧
    (∀ hne : (A.bundle i).Nonempty,
      maxBundlePriceList k m st.1 st.2 i.val =
        some (((A.bundle i).image p).max' (hne.image p))) := by
  constructor
  · intro hemp
    rw [maxBundlePriceList_eq_fold, optMaxFold_eq_none_iff]
    intro x hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    have hgm : g < m := List.mem_range.1 hg
    have hnot : (⟨g, hgm⟩ : Fin m) ∉ A.bundle i := by rw [hemp]; simp
    have hne : st.1.getD g k ≠ i.val := fun h => hnot ((hrel.owner_spec i ⟨g, hgm⟩).2 h)
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  · intro hne
    rw [maxBundlePriceList_eq_fold, optMaxFold_eq_some_iff]
    set mx := ((A.bundle i).image p).max' (hne.image p)
    obtain ⟨g₀, hg₀, hpg₀⟩ :=
      Finset.mem_image.1 (Finset.max'_mem ((A.bundle i).image p) (hne.image p))
    refine ⟨?_, ?_⟩
    · refine List.mem_map.2 ⟨g₀.val, List.mem_range.2 g₀.isLt, ?_⟩
      have heq : st.1.getD g₀.val k = i.val := (hrel.owner_spec i g₀).1 hg₀
      simp only [heq, beq_self_eq_true, ↓reduceIte, hrel.price_spec g₀, hpg₀]
      rfl
    · intro a ha
      obtain ⟨g, hg, hcond⟩ := List.mem_map.1 ha
      have hgm : g < m := List.mem_range.1 hg
      split_ifs at hcond with heq
      · have hgi : (⟨g, hgm⟩ : Fin m) ∈ A.bundle i :=
          (hrel.owner_spec i ⟨g, hgm⟩).2 (beq_iff_eq.1 heq)
        have hpa : p ⟨g, hgm⟩ = a := by
          have := Option.some.inj hcond
          rwa [hrel.price_spec ⟨g, hgm⟩] at this
        rw [← hpa]
        exact Finset.le_max' _ _ (Finset.mem_image_of_mem p hgi)

private theorem hatPriceList_eq {k m : ℕ} {A : BundleAllocation k m} {p : Fin m → ℚ}
    {st : List ℕ × List ℚ} (hrel : StateRel A p st) (i : Fin k) :
    hatPriceList k m st.1 st.2 i.val = hatPrice p (A.bundle i) := by
  rw [hatPriceList_eq_match]
  by_cases hne : (A.bundle i).Nonempty
  · rw [hatPrice_of_nonempty p hne, (maxBundlePriceList_eq hrel i).2 hne, spendingList_eq hrel i]
    dsimp only
    apply le_antisymm
    · rw [Finset.le_min'_iff]
      intro y hy
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hy
      have hle : p g ≤ ((A.bundle i).image p).max' (hne.image p) :=
        Finset.le_max' _ _ (Finset.mem_image_of_mem p hg)
      have hs := spending_sdiff_singleton hg (p := p)
      linarith
    · obtain ⟨g₀, hg₀, hpg₀⟩ :=
        Finset.mem_image.1 (Finset.max'_mem ((A.bundle i).image p) (hne.image p))
      have hmin := Finset.min'_le ((A.bundle i).image fun g => spending p (A.bundle i \ {g}))
        (spending p (A.bundle i \ {g₀})) (Finset.mem_image_of_mem _ hg₀)
      have hs := spending_sdiff_singleton hg₀ (p := p)
      linarith
  · have hemp : A.bundle i = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
    rw [(maxBundlePriceList_eq hrel i).1 hemp, hemp, hatPrice_empty]

private theorem minSpendingList_eq {k m : ℕ} (hk : 0 < k) {A : BundleAllocation k m}
    {p : Fin m → ℚ} {st : List ℕ × List ℚ} (hrel : StateRel A p st) :
    minSpendingList k m st.1 st.2 = minSpending hk A p := by
  have hmin : optMinFold ((List.range k).map fun i => some (spendingList k m st.1 st.2 i)) =
      some (minSpending hk A p) := by
    rw [optMinFold_eq_some_iff]
    obtain ⟨i₀, hi₀⟩ := exists_eq_minSpending hk A p
    refine ⟨List.mem_map.2 ⟨i₀.val, List.mem_range.2 i₀.isLt, by
      rw [spendingList_eq hrel i₀, hi₀]⟩, ?_⟩
    intro a ha
    obtain ⟨i, hi, heq⟩ := List.mem_map.1 ha
    have hik : i < k := List.mem_range.1 hi
    have hsp : spending p (A.bundle ⟨i, hik⟩) = a := by
      have := Option.some.inj heq
      rwa [spendingList_eq hrel ⟨i, hik⟩] at this
    rw [← hsp]
    exact minSpending_le hk A p ⟨i, hik⟩
  simp [minSpendingList_eq_getD, hmin]

private theorem maxViolationList_eq {k m : ℕ} (hk : 0 < k) {A : BundleAllocation k m}
    {p : Fin m → ℚ} {st : List ℕ × List ℚ} (hrel : StateRel A p st) :
    maxViolationList k m st.1 st.2 = maxViolation hk A p := by
  have hmax : optMaxFold ((List.range k).map fun i => some (hatPriceList k m st.1 st.2 i)) =
      some (maxViolation hk A p) := by
    rw [optMaxFold_eq_some_iff]
    obtain ⟨i₀, hi₀⟩ := exists_eq_maxViolation hk A p
    refine ⟨List.mem_map.2 ⟨i₀.val, List.mem_range.2 i₀.isLt, by
      rw [hatPriceList_eq hrel i₀, hi₀]⟩, ?_⟩
    intro a ha
    obtain ⟨i, hi, heq⟩ := List.mem_map.1 ha
    have hik : i < k := List.mem_range.1 hi
    have hhp : hatPrice p (A.bundle ⟨i, hik⟩) = a := by
      have := Option.some.inj heq
      rwa [hatPriceList_eq hrel ⟨i, hik⟩] at this
    rw [← hhp]
    exact le_maxViolation hk A p ⟨i, hik⟩
  simp [maxViolationList_eq_getD, hmax]

private theorem inMinSpenderList_eq {k m : ℕ} (hk : 0 < k) {A : BundleAllocation k m}
    {p : Fin m → ℚ} {st : List ℕ × List ℚ} (hrel : StateRel A p st) (i : Fin k) :
    inMinSpenderList k m st.1 st.2 i.val = decide (i ∈ minSpenderSet hk A p) := by
  simp [inMinSpenderList_eq_decide, spendingList_eq hrel i, minSpendingList_eq hk hrel,
    mem_minSpenderSet]

private theorem inMaxViolatorList_eq {k m : ℕ} (hk : 0 < k) {A : BundleAllocation k m}
    {p : Fin m → ℚ} {st : List ℕ × List ℚ} (hrel : StateRel A p st) (i : Fin k) :
    inMaxViolatorList k m st.1 st.2 i.val = decide (i ∈ maxViolatorSet hk A p) := by
  simp [inMaxViolatorList_eq_decide, hatPriceList_eq hrel i, maxViolationList_eq hk hrel,
    mem_maxViolatorSet]

private theorem mbbRatioList_eq {k m : ℕ} {W : AdditiveValuation k m ℚ}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → ℚ}
    {mat : List (List ℚ)} {st : List ℕ × List ℚ}
    (hW : ∀ (i : Fin k) (g : Fin m), matGet mat i.val g.val = W.weight i g)
    (halloc : A.allocatedGoods = active) (hrel : StateRel A p st) (i : Fin k) :
    mbbRatioList k m mat st.1 st.2 i.val = mbbRatioOn W active p i := by
  rw [mbbRatioList_eq_getD]
  by_cases hne : active.Nonempty
  · rw [mbbRatioOn_of_nonempty W hne]
    set mx := (active.image (bangPerBuck W p i)).max' (hne.image _)
    have hfold : optMaxFold ((List.range m).map fun g =>
        if decide (st.1.getD g k < k) then some (matGet mat i.val g / st.2.getD g 0) else none) =
        some mx := by
      rw [optMaxFold_eq_some_iff]
      obtain ⟨g₀, hg₀, hEq₀⟩ := Finset.mem_image.1
        (Finset.max'_mem (active.image (bangPerBuck W p i)) (hne.image _))
      refine ⟨List.mem_map.2 ⟨g₀.val, List.mem_range.2 g₀.isLt, ?_⟩, ?_⟩
      · have hlt : st.1.getD g₀.val k < k := (hrel.owner_lt_iff g₀).2 (halloc.symm ▸ hg₀)
        simp only [hlt, decide_true, ↓reduceIte, hW i g₀, hrel.price_spec g₀]
        exact congrArg some hEq₀
      · intro a ha
        obtain ⟨g, hg, hcond⟩ := List.mem_map.1 ha
        have hgm : g < m := List.mem_range.1 hg
        split_ifs at hcond with hlt
        · have hg_act : (⟨g, hgm⟩ : Fin m) ∈ active :=
            halloc ▸ (hrel.owner_lt_iff ⟨g, hgm⟩).1 (of_decide_eq_true hlt)
          have ha_eq : bangPerBuck W p i ⟨g, hgm⟩ = a := by
            have := Option.some.inj hcond
            rwa [hW i ⟨g, hgm⟩, hrel.price_spec ⟨g, hgm⟩] at this
          rw [← ha_eq]
          exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hg_act)
    rw [hfold]; rfl
  · have hemp : active = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
    rw [hemp, mbbRatioOn_empty]
    have hnone : optMaxFold ((List.range m).map fun g =>
        if decide (st.1.getD g k < k) then some (matGet mat i.val g / st.2.getD g 0) else none) =
        none := by
      rw [optMaxFold_eq_none_iff]
      intro x hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
      have hgm : g < m := List.mem_range.1 hg
      have hnot : ¬ st.1.getD g k < k := fun hlt =>
        hne ⟨⟨g, hgm⟩, halloc ▸ (hrel.owner_lt_iff ⟨g, hgm⟩).1 hlt⟩
      simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hnone]; rfl

private theorem inMbbSetList_eq {k m : ℕ} {W : AdditiveValuation k m ℚ}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → ℚ}
    {mat : List (List ℚ)} {st : List ℕ × List ℚ}
    (hW : ∀ (i : Fin k) (g : Fin m), matGet mat i.val g.val = W.weight i g)
    (halloc : A.allocatedGoods = active) (hrel : StateRel A p st) (i : Fin k) (g : Fin m) :
    inMbbSetList k m mat st.1 st.2 i.val g.val = decide (g ∈ mbbSetOn W active p i) := by
  rw [inMbbSetList_eq_and, mbbRatioList_eq hW halloc hrel i, hW i g, hrel.price_spec g]
  apply Bool.eq_iff_iff.2
  simp only [Bool.and_eq_true, decide_eq_true_eq, mem_mbbSetOn_iff, bangPerBuck_eq_div,
    hrel.owner_lt_iff g, halloc]

private theorem augStepList_eq {k m : ℕ} {W : AdditiveValuation k m ℚ}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → ℚ}
    {mat : List (List ℚ)} {st : List ℕ × List ℚ}
    (hW : ∀ (i : Fin k) (g : Fin m), matGet mat i.val g.val = W.weight i g)
    (halloc : A.allocatedGoods = active) (hrel : StateRel A p st) (u v : Fin k) :
    augStepList k m mat st.1 st.2 u.val v.val = decide (AugStep W active A p u v) := by
  apply Bool.eq_iff_iff.2
  rw [decide_eq_true_eq]
  simp only [augStepList_eq_any, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    augStep_iff]
  constructor
  · rintro ⟨g, hgm, hmbb, hown⟩
    have hmbb' : (⟨g, hgm⟩ : Fin m) ∈ mbbSetOn W active p u := by
      rw [inMbbSetList_eq hW halloc hrel u ⟨g, hgm⟩, decide_eq_true_eq] at hmbb
      exact hmbb
    exact ⟨⟨g, hgm⟩, (mem_mbbSetOn_iff.1 hmbb').1, hmbb', (hrel.owner_spec v ⟨g, hgm⟩).2 hown⟩
  · rintro ⟨g, _, hmbb, hbun⟩
    refine ⟨g.val, g.isLt, ?_, (hrel.owner_spec v g).1 hbun⟩
    rw [inMbbSetList_eq hW halloc hrel u g]
    exact decide_eq_true hmbb

private theorem foldl_min_range_eq {k : ℕ} (p : ℕ → Bool) (f : ℕ → ℕ) (init : ℕ) :
    let res := (List.range k).foldl (fun acc u => if p u then min acc (f u) else acc) init
    res ≤ init ∧ (∀ u < k, p u = true → res ≤ f u) ∧
      (res = init ∨ ∃ u < k, p u = true ∧ res = f u) := by
  have haux : ∀ (l : List ℕ) (acc : ℕ),
      let res := l.foldl (fun a u => if p u then min a (f u) else a) acc
      res ≤ acc ∧ (∀ u ∈ l, p u = true → res ≤ f u) ∧
        (res = acc ∨ ∃ u ∈ l, p u = true ∧ res = f u) := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => by simp at h, Or.inl rfl⟩
    | cons x xs ih =>
      intro acc
      dsimp only [List.foldl_cons]
      let acc' := if p x then min acc (f x) else acc
      obtain ⟨h1, h2, h3⟩ := ih acc'
      have hacc'_le : acc' ≤ acc := by
        dsimp only [acc']; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
      refine ⟨h1.trans hacc'_le, fun u hu hpu => ?_, ?_⟩
      · rcases List.mem_cons.1 hu with rfl | hmem
        · have : acc' ≤ f u := by
            dsimp only [acc']; rw [ite_eq_left hpu]; exact min_le_right _ _
          exact h1.trans this
        · exact h2 u hmem hpu
      · rcases h3 with hEq | ⟨u, hu, hpu, hEq⟩
        · dsimp only [acc'] at hEq
          by_cases hpx : p x = true
          · rw [ite_eq_left hpx] at hEq
            rcases min_choice acc (f x) with hm | hm
            · exact Or.inl (by rw [ite_eq_left hpx]; exact hEq.trans hm)
            · exact Or.inr ⟨x, List.mem_cons_self, hpx,
                by rw [ite_eq_left hpx]; exact hEq.trans hm⟩
          · rw [ite_eq_right hpx] at hEq
            exact Or.inl (by rw [ite_eq_right hpx]; exact hEq)
        · exact Or.inr ⟨u, List.mem_cons_of_mem x hu, hpu, hEq⟩
  simpa [List.mem_range] using haux (List.range k) init

private theorem augDistList_eq {k m : ℕ} (hk : 0 < k) {W : AdditiveValuation k m ℚ}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → ℚ}
    {mat : List (List ℚ)} {st : List ℕ × List ℚ}
    (hW : ∀ (i : Fin k) (g : Fin m), matGet mat i.val g.val = W.weight i g)
    (halloc : A.allocatedGoods = active) (hrel : StateRel A p st) :
    (augDistList k m mat st.1 st.2).length = k ∧
    ∀ i : Fin k, (augDistList k m mat st.1 st.2).getD i.val k =
      augDist W active A p (minSpenderSet hk A p) i := by
  have hiter : ∀ t : ℕ,
      ((augDistStepList k m mat st.1 st.2)^[t] (augDistInitList k m st.1 st.2)).length = k ∧
      ∀ i : Fin k,
        ((augDistStepList k m mat st.1 st.2)^[t] (augDistInitList k m st.1 st.2)).getD i.val k =
          ((augDistStep W active A p)^[t] (augDistInit (minSpenderSet hk A p))) i := by
    intro t
    induction t with
    | zero =>
      refine ⟨by simp [augDistInitList_eq_map], fun i => ?_⟩
      simp [augDistInitList_eq_map, augDistInit_eq_ite, List.getD_eq_getElem?_getD,
        inMinSpenderList_eq hk hrel i]
    | succ t ih =>
      obtain ⟨hlen_t, hget_t⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      set dL := (augDistStepList k m mat st.1 st.2)^[t] (augDistInitList k m st.1 st.2)
      set dF := (augDistStep W active A p)^[t] (augDistInit (minSpenderSet hk A p))
      refine ⟨by simp [augDistStepList_eq_map], fun i => ?_⟩
      rw [List.getD_eq_getElem?_getD]
      simp only [augDistStepList_eq_map, List.getElem?_map,
        List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
      obtain ⟨hle_init, hle_u, hcases⟩ := foldl_min_range_eq
        (fun u => augStepList k m mat st.1 st.2 u i.val)
        (fun u => min k (dL.getD u k + 1)) (dL.getD i.val k)
      have hle_init' := hle_init.trans_eq (hget_t i)
      rw [augDistStep_eq_dite]
      dsimp only
      set preds := Finset.univ.filter fun u : Fin k => AugStep W active A p u i
      split_ifs with hne
      · apply le_antisymm
        · refine le_min hle_init' ?_
          obtain ⟨u, hu_mem, hu_eq⟩ := Finset.mem_image.1
            (Finset.min'_mem (preds.image fun u => min k (dF u + 1)) (hne.image _))
          rw [← hu_eq, ← hget_t u]
          exact hle_u u.val u.isLt (by
            rw [augStepList_eq hW halloc hrel u i]
            exact decide_eq_true (Finset.mem_filter.1 hu_mem).2)
        · rcases hcases with hEq | ⟨u, hu, hstep, hEq⟩
          · rw [hEq, hget_t i]; exact min_le_left _ _
          · rw [hEq, hget_t ⟨u, hu⟩]
            have hmem : (⟨u, hu⟩ : Fin k) ∈ preds := by
              rw [augStepList_eq hW halloc hrel ⟨u, hu⟩ i, decide_eq_true_eq] at hstep
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hstep⟩
            exact (min_le_right _ _).trans
              (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem))
      · apply le_antisymm hle_init'
        rcases hcases with hEq | ⟨u, hu, hstep, _⟩
        · exact (hEq.trans (hget_t i)).ge
        · rw [augStepList_eq hW halloc hrel ⟨u, hu⟩ i, decide_eq_true_eq] at hstep
          exact (hne ⟨⟨u, hu⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hstep⟩⟩).elim
  exact hiter k

private theorem hasReachableViolatorList_eq {k m : ℕ} (hk : 0 < k) {W : AdditiveValuation k m ℚ}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → ℚ}
    {mat : List (List ℚ)} {st : List ℕ × List ℚ}
    (hW : ∀ (i : Fin k) (g : Fin m), matGet mat i.val g.val = W.weight i g)
    (halloc : A.allocatedGoods = active) (hrel : StateRel A p st) :
    hasReachableViolatorList k m mat st.1 st.2 =
      decide ((maxViolatorSet hk A p ∩
        reachableAgents W active A p (minSpenderSet hk A p)).Nonempty) := by
  have hdist := (augDistList_eq hk hW halloc hrel).2
  apply Bool.eq_iff_iff.2
  simp only [hasReachableViolatorList_eq_any, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, Finset.Nonempty, Finset.mem_inter, mem_reachableAgents_iff]
  constructor
  · rintro ⟨j, hjk, hK, hlt⟩
    rw [inMaxViolatorList_eq hk hrel ⟨j, hjk⟩, decide_eq_true_eq] at hK
    rw [hdist ⟨j, hjk⟩] at hlt
    exact ⟨⟨j, hjk⟩, hK, hlt⟩
  · rintro ⟨j, hK, hlt⟩
    refine ⟨j.val, j.isLt, ?_, ?_⟩
    · rw [inMaxViolatorList_eq hk hrel j]; exact decide_eq_true hK
    · rwa [hdist j]

private theorem find?_range_eq_min' {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (h : (Finset.univ.filter p).Nonempty) :
    ((List.range n).find? fun i =>
      if hi : i < n then decide (p ⟨i, hi⟩) else false) =
      some ((Finset.univ.filter p).min' h).val := by
  set x₀ := (Finset.univ.filter p).min' h
  have hx₀ : p x₀ := (Finset.mem_filter.1 (Finset.min'_mem _ h)).2
  cases hfind : (List.range n).find? fun i =>
      if hi : i < n then decide (p ⟨i, hi⟩) else false with
  | none =>
    have hnone := List.find?_eq_none.1 hfind x₀.val (List.mem_range.2 x₀.isLt)
    rw [dite_eq_left x₀.isLt] at hnone
    simp [hx₀] at hnone
  | some y =>
    have hy_mem := List.mem_of_find?_eq_some hfind
    have hy_lt : y < n := List.mem_range.1 hy_mem
    have hy_p : p ⟨y, hy_lt⟩ := by
      have hpred := List.find?_some hfind
      rw [dite_eq_left hy_lt] at hpred
      exact of_decide_eq_true hpred
    have hle1 : x₀.val ≤ y :=
      Finset.min'_le (Finset.univ.filter p) ⟨y, hy_lt⟩
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy_p⟩)
    have hle2 : y ≤ x₀.val := by
      by_contra hgt
      push Not at hgt
      have hidx := List.find?_eq_some_iff_append.1 hfind
      obtain ⟨_, pre, suf, hEq, hpre⟩ := hidx
      have hx_in_pre : x₀.val ∈ pre := by
        have hlen_pre : pre.length = y := by
          have h1 := congrArg (fun l => l[pre.length]?) hEq
          have hlt_len : pre.length < (List.range n).length := by
            rw [hEq]; simp
          rw [List.getElem?_range (by simpa using hlt_len),
            List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at h1
          exact Option.some.inj h1
        have hget : pre[x₀.val]'(by omega) = x₀.val := by
          have h1 := congrArg (fun l => l[x₀.val]?) hEq
          rw [List.getElem?_range x₀.isLt, List.getElem?_append_left (by omega),
            List.getElem?_eq_getElem (by omega)] at h1
          exact (Option.some.inj h1).symm
        exact hget ▸ List.getElem_mem (by omega)
      have hbad := hpre x₀.val hx_in_pre
      rw [dite_eq_left x₀.isLt] at hbad
      simp [hx₀] at hbad
    exact congrArg some (le_antisymm hle2 hle1)

private theorem reconstructPathBounded_eq {k m : ℕ} (hk : 0 < k) {W : AdditiveValuation k m ℚ}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → ℚ}
    {mat : List (List ℚ)} {st : List ℕ × List ℚ}
    (hW : ∀ (i : Fin k) (g : Fin m), matGet mat i.val g.val = W.weight i g)
    (halloc : A.allocatedGoods = active) (hrel : StateRel A p st) :
    ∀ (fuel r : ℕ) (target : Fin k), r ≤ fuel →
      ∀ (hEq : augDist W active A p (minSpenderSet hk A p) target = r) (hlt : r < k),
      let P := reconstructPathAux W active A p (minSpenderSet hk A p) r target hEq hlt
      let res := reconstructPathBounded k m mat st.1 st.2 (augDistList k m mat st.1 st.2)
        fuel r target.val
      res.1.length = P.len + 1 ∧ res.2.length = P.len ∧
      (∀ s : Fin (P.len + 1), res.1.getD s.val k = (P.agent s).val) ∧
      (∀ s : Fin P.len, res.2.getD s.val m = (P.good s).val) := by
  have hdist := (augDistList_eq hk hW halloc hrel).2
  intro fuel
  induction fuel with
  | zero =>
    intro r target hrf hEq hlt
    have hr0 : r = 0 := by omega
    subst hr0
    simp only [reconstructPathAux_zero, reconstructPathBounded_zero]
    refine ⟨rfl, rfl, fun s => ?_, fun s => s.elim0⟩
    have hs : s.val = 0 := by omega
    simp only [hs, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
  | succ fuel ih =>
    intro r target _hrf hEq hlt
    cases r with
    | zero =>
      simp only [reconstructPathAux_zero, reconstructPathBounded_succ, beq_self_eq_true, ↓reduceIte]
      refine ⟨rfl, rfl, fun s => ?_, fun s => s.elim0⟩
      have hs : s.val = 0 := by omega
      simp only [hs, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
    | succ r =>
      dsimp only
      rw [reconstructPathAux_succ, reconstructPathBounded_succ]
      dsimp only
      have hne0 : (r + 1 == 0) = false := by simp
      rw [hne0, ite_eq_right Bool.false_ne_true, Nat.add_sub_cancel]
      set preds := Finset.univ.filter fun u : Fin k =>
        augDist W active A p (minSpenderSet hk A p) u = r ∧ AugStep W active A p u target
      have hne_preds : preds.Nonempty := by
        obtain ⟨u, hu, hstep⟩ := augDist_exists_pred hEq hlt
        exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hu, hstep⟩⟩
      set u := preds.min' hne_preds
      have hu_spec : augDist W active A p (minSpenderSet hk A p) u = r ∧
          AugStep W active A p u target := (Finset.mem_filter.1 (preds.min'_mem hne_preds)).2
      have hfind_u : ((List.range k).find? fun u' =>
          ((augDistList k m mat st.1 st.2).getD u' k == r) &&
            augStepList k m mat st.1 st.2 u' target.val) = some u.val := by
        have hcongr : (List.range k).find? (fun u' =>
            ((augDistList k m mat st.1 st.2).getD u' k == r) &&
              augStepList k m mat st.1 st.2 u' target.val) =
            (List.range k).find? (fun u' =>
              if hu' : u' < k then
                decide (augDist W active A p (minSpenderSet hk A p) ⟨u', hu'⟩ = r ∧
                  AugStep W active A p ⟨u', hu'⟩ target)
              else false) := by
          refine List.find?_congr fun u' hu' => ?_
          have hu'k : u' < k := List.mem_range.1 hu'
          rw [dite_eq_left hu'k, hdist ⟨u', hu'k⟩, augStepList_eq hW halloc hrel ⟨u', hu'k⟩ target]
          apply Bool.eq_iff_iff.2
          simp
        rw [hcongr]
        exact find?_range_eq_min' _ hne_preds
      set goods := active.filter fun g : Fin m =>
        g ∈ mbbSetOn W active p u ∧ g ∈ A.bundle target
      have hg_ne : goods.Nonempty := by
        obtain ⟨g, hg, hmbb, hbun⟩ := hu_spec.2
        exact ⟨g, Finset.mem_filter.2 ⟨hg, hmbb, hbun⟩⟩
      set g := goods.min' hg_ne
      have hgoods_eq : goods = Finset.univ.filter fun g' : Fin m =>
          g' ∈ mbbSetOn W active p u ∧ g' ∈ A.bundle target := by
        ext g'
        simp only [goods, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(mem_mbbSetOn_iff.1 h1).1, h1, h2⟩⟩
      have hfind_g : ((List.range m).find? fun g' =>
          inMbbSetList k m mat st.1 st.2 u.val g' &&
            (st.1.getD g' k == target.val)) = some g.val := by
        have hcongr : (List.range m).find? (fun g' =>
            inMbbSetList k m mat st.1 st.2 u.val g' && (st.1.getD g' k == target.val)) =
            (List.range m).find? (fun g' =>
              if hg' : g' < m then
                decide ((⟨g', hg'⟩ : Fin m) ∈ mbbSetOn W active p u ∧
                  (⟨g', hg'⟩ : Fin m) ∈ A.bundle target)
              else false) := by
          refine List.find?_congr fun g' hg' => ?_
          have hg'm : g' < m := List.mem_range.1 hg'
          rw [dite_eq_left hg'm, inMbbSetList_eq hW halloc hrel u ⟨g', hg'm⟩]
          apply Bool.eq_iff_iff.2
          simp [hrel.owner_spec target ⟨g', hg'm⟩]
        rw [hcongr]
        have hne' : (Finset.univ.filter fun g' : Fin m =>
            g' ∈ mbbSetOn W active p u ∧ g' ∈ A.bundle target).Nonempty := hgoods_eq ▸ hg_ne
        have hmin_eq : (Finset.univ.filter fun g' : Fin m =>
            g' ∈ mbbSetOn W active p u ∧ g' ∈ A.bundle target).min' hne' = g := by
          have hcongr_min : ∀ (S₁ S₂ : Finset (Fin m)) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty),
              S₁ = S₂ → S₁.min' h₁ = S₂.min' h₂ := fun _ _ _ _ h => by subst h; rfl
          exact hcongr_min _ goods hne' hg_ne hgoods_eq.symm
        rw [← hmin_eq]
        exact find?_range_eq_min' _ hne'
      dsimp only
      rw [hfind_u, Option.getD_some, hfind_g, Option.getD_some]
      obtain ⟨hA_len, hG_len, hA_get, hG_get⟩ := ih r u (by omega) hu_spec.1 (by omega)
      set Q := reconstructPathAux W active A p (minSpenderSet hk A p) r u hu_spec.1 (by omega)
      set prev := reconstructPathBounded k m mat st.1 st.2 (augDistList k m mat st.1 st.2)
        fuel r u.val
      refine ⟨by simp [AugPath.snoc_len, hA_len], by simp [AugPath.snoc_len, hG_len], fun s => ?_,
        fun s => ?_⟩
      · let s0 : Fin (Q.len + 1 + 1) := s
        change (prev.1 ++ [target.val]).getD s0.val k =
          (Fin.snoc (α := fun _ => Fin k) Q.agent target s0).val
        refine Fin.lastCases ?_ (fun s' => ?_) s0
        · rw [Fin.snoc_last, Fin.val_last, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega), hA_len, Nat.sub_self]
          simp
        · rw [Fin.snoc_castSucc, Fin.val_castSucc, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega)]
          simpa [List.getD_eq_getElem?_getD] using hA_get s'
      · let s0 : Fin (Q.len + 1) := s
        change (prev.2 ++ [g.val]).getD s0.val m =
          (Fin.snoc (α := fun _ => Fin m) Q.good g s0).val
        refine Fin.lastCases ?_ (fun s' => ?_) s0
        · rw [Fin.snoc_last, Fin.val_last, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega), hG_len, Nat.sub_self]
          simp
        · rw [Fin.snoc_castSucc, Fin.val_castSucc, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega)]
          simpa [List.getD_eq_getElem?_getD] using hG_get s'

private theorem stateRel_transferStepList {k m : ℕ} (hk : 0 < k) {W : AdditiveValuation k m ℚ}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → ℚ}
    {mat : List (List ℚ)} {st : List ℕ × List ℚ}
    (hW : ∀ (i : Fin k) (g : Fin m), matGet mat i.val g.val = W.weight i g)
    (halloc : A.allocatedGoods = active) (hrel : StateRel A p st)
    (hne : (maxViolatorSet hk A p ∩
      reachableAgents W active A p (minSpenderSet hk A p)).Nonempty) :
    StateRel (transferStep W hk active A p) p
      (transferStepList k m mat st.1 st.2, st.2) := by
  have hdist := (augDistList_eq hk hW halloc hrel).2
  set L := minSpenderSet hk A p
  set Kset := maxViolatorSet hk A p
  set reachK := Kset ∩ reachableAgents W active A p L
  set minD := (reachK.image (augDist W active A p L)).min' (hne.image _)
  set minTargets := reachK.filter fun j => augDist W active A p L j = minD
  have hmt : minTargets.Nonempty := by
    obtain ⟨j, hj, hjEq⟩ := Finset.mem_image.1
      (Finset.min'_mem (reachK.image (augDist W active A p L)) (hne.image _))
    exact ⟨j, Finset.mem_filter.2 ⟨hj, hjEq⟩⟩
  set target := minTargets.min' hmt
  have htarget_mem : target ∈ reachK ∧ augDist W active A p L target = minD :=
    Finset.mem_filter.1 (minTargets.min'_mem hmt)
  have hminD_lt : minD < k := htarget_mem.2 ▸
    mem_reachableAgents_iff.1 (Finset.mem_inter.1 htarget_mem.1).2
  have hminD_eq : minViolatorDistList k m st.1 st.2 (augDistList k m mat st.1 st.2) = minD := by
    rw [minViolatorDistList_eq_foldl]
    obtain ⟨hle_k, hle_j, hcases⟩ := foldl_min_range_eq
      (fun j => inMaxViolatorList k m st.1 st.2 j &&
        decide ((augDistList k m mat st.1 st.2).getD j k < k))
      (fun j => (augDistList k m mat st.1 st.2).getD j k) k
    apply le_antisymm
    · have h1 := hle_j target.val target.isLt (by
        rw [Bool.and_eq_true, inMaxViolatorList_eq hk hrel target, decide_eq_true_eq,
          decide_eq_true_eq, hdist target]
        exact ⟨(Finset.mem_inter.1 htarget_mem.1).1, htarget_mem.2.symm ▸ hminD_lt⟩)
      rwa [hdist target, htarget_mem.2] at h1
    · rcases hcases with hEq | ⟨j, hjk, hcond, hEq⟩
      · exact hminD_lt.le.trans hEq.ge
      · rw [hEq, hdist ⟨j, hjk⟩]
        rw [Bool.and_eq_true, inMaxViolatorList_eq hk hrel ⟨j, hjk⟩, decide_eq_true_eq,
          decide_eq_true_eq, hdist ⟨j, hjk⟩] at hcond
        have hj_reach : (⟨j, hjk⟩ : Fin k) ∈ reachK :=
          Finset.mem_inter.2 ⟨hcond.1, mem_reachableAgents_iff.2 hcond.2⟩
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj_reach)
  have htarget_eq : ((List.range k).find? fun j =>
      inMaxViolatorList k m st.1 st.2 j &&
        ((augDistList k m mat st.1 st.2).getD j k == minD)) = some target.val := by
    have hcongr : (List.range k).find? (fun j =>
        inMaxViolatorList k m st.1 st.2 j &&
          ((augDistList k m mat st.1 st.2).getD j k == minD)) =
        (List.range k).find? (fun j =>
          if hj : j < k then
            decide ((⟨j, hj⟩ : Fin k) ∈ reachK ∧ augDist W active A p L ⟨j, hj⟩ = minD)
          else false) := by
      refine List.find?_congr fun j hj => ?_
      have hjk : j < k := List.mem_range.1 hj
      rw [dite_eq_left hjk, inMaxViolatorList_eq hk hrel ⟨j, hjk⟩, hdist ⟨j, hjk⟩]
      apply Bool.eq_iff_iff.2
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, reachK, Finset.mem_inter,
        mem_reachableAgents_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2.symm ▸ hminD_lt⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
    rw [hcongr]
    have hmt_eq : minTargets = Finset.univ.filter fun j : Fin k =>
        j ∈ reachK ∧ augDist W active A p L j = minD := by ext j; simp [minTargets]
    have hne' : (Finset.univ.filter fun j : Fin k =>
        j ∈ reachK ∧ augDist W active A p L j = minD).Nonempty := hmt_eq ▸ hmt
    have hmin_eq : (Finset.univ.filter fun j : Fin k =>
        j ∈ reachK ∧ augDist W active A p L j = minD).min' hne' = target := by
      have hcongr_min : ∀ (S₁ S₂ : Finset (Fin k)) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty),
          S₁ = S₂ → S₁.min' h₁ = S₂.min' h₂ := fun _ _ _ _ h => by subst h; rfl
      exact hcongr_min _ minTargets hne' hmt hmt_eq.symm
    rw [← hmin_eq]
    exact find?_range_eq_min' _ hne'
  let P := reconstructPathAux W active A p L minD target htarget_mem.2 hminD_lt
  have hP_eq : findShortestPath W active A p L Kset hne = P := rfl
  have hP : IsShortestAugPath W active A p L Kset P :=
    hP_eq ▸ isShortestAugPath_findShortestPath W active A p L Kset hne
  have hPlen : P.len = minD := by
    have hle1 : P.len ≤ minD :=
      htarget_mem.2 ▸ hP.min_len target (Finset.mem_inter.1 htarget_mem.1).1
    have hend_lvl := hP.agent_level ⟨P.len, Nat.lt_succ_self P.len⟩
    have hend_reach : P.agent ⟨P.len, Nat.lt_succ_self P.len⟩ ∈ reachK :=
      Finset.mem_inter.2 ⟨hP.end_mem,
        mem_reachableAgents_iff.2 (hend_lvl.symm ▸ lt_of_le_of_lt hle1 hminD_lt)⟩
    have hle2 : minD ≤ P.len :=
      (Finset.min'_le (reachK.image (augDist W active A p L)) _
        (Finset.mem_image_of_mem _ hend_reach)).trans_eq hend_lvl
    exact le_antisymm hle1 hle2
  obtain ⟨hA_len, hG_len, hA_get, hG_get⟩ :=
    reconstructPathBounded_eq hk hW halloc hrel k minD target hminD_lt.le htarget_mem.2 hminD_lt
  set path := reconstructPathBounded k m mat st.1 st.2 (augDistList k m mat st.1 st.2)
    k minD target.val
  change path.1.length = P.len + 1 at hA_len
  change path.2.length = P.len at hG_len
  change ∀ s : Fin (P.len + 1), path.1.getD s.val k = (P.agent s).val at hA_get
  change ∀ s : Fin P.len, path.2.getD s.val m = (P.good s).val at hG_get
  have hsp_sdiff : ∀ r : Fin P.len,
      spendingList k m st.1 st.2 (path.1.getD (r.val + 1) 0) -
        st.2.getD (path.2.getD r.val 0) 0 =
        spending p (A.bundle (P.agent r.succ) \ {P.good r}) := by
    intro r
    have hagent_eq : path.1.getD (r.val + 1) 0 = (P.agent r.succ).val := by
      have h1 := hA_get r.succ
      have hlt : r.val + 1 < path.1.length := by omega
      simp only [Fin.val_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
        Option.getD_some] at h1 ⊢
      exact h1
    have hgood_eq : path.2.getD r.val 0 = (P.good r).val := by
      have h1 := hG_get r
      have hlt : r.val < path.2.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at h1 ⊢
      exact h1
    rw [hagent_eq, hgood_eq, spendingList_eq hrel (P.agent r.succ), hrel.price_spec (P.good r)]
    have hmem : P.good r ∈ A.bundle (P.agent r.succ) := (hP.step_valid r).2.2
    have hadd := spending_sdiff_singleton hmem (p := p)
    linarith
  have hsp_ins_sdiff : ∀ r : Fin P.len, 1 ≤ r.val →
      spendingList k m st.1 st.2 (path.1.getD r.val 0) +
        st.2.getD (path.2.getD r.val 0) 0 -
        st.2.getD (path.2.getD (r.val - 1) 0) 0 =
        spending p (insert (P.good r) (A.bundle (P.agent r.castSucc)) \
          {P.good ⟨r.val - 1, by omega⟩}) := by
    intro r hr1
    have hagent_eq : path.1.getD r.val 0 = (P.agent r.castSucc).val := by
      have h1 := hA_get r.castSucc
      have hlt : r.val < path.1.length := by omega
      simp only [Fin.val_castSucc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
        Option.getD_some] at h1 ⊢
      exact h1
    have hgood_eq : path.2.getD r.val 0 = (P.good r).val := by
      have h1 := hG_get r
      have hlt : r.val < path.2.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at h1 ⊢
      exact h1
    have hgood_prev : path.2.getD (r.val - 1) 0 = (P.good ⟨r.val - 1, by omega⟩).val := by
      have h1 := hG_get ⟨r.val - 1, by omega⟩
      have hlt : r.val - 1 < path.2.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at h1 ⊢
      exact h1
    rw [hagent_eq, hgood_eq, hgood_prev, spendingList_eq hrel (P.agent r.castSucc),
      hrel.price_spec (P.good r), hrel.price_spec (P.good ⟨r.val - 1, by omega⟩)]
    have hprev_in : P.good ⟨r.val - 1, by omega⟩ ∈ A.bundle (P.agent r.castSucc) := by
      have hsu : (⟨r.val - 1, by omega⟩ : Fin P.len).succ = r.castSucc := Fin.ext (by simp; omega)
      exact hsu ▸ (hP.step_valid ⟨r.val - 1, by omega⟩).2.2
    have hcur_not : P.good r ∉ A.bundle (P.agent r.castSucc) := by
      intro hm
      have hEq := A.eq_of_mem_bundle hm (hP.step_valid r).2.2
      have hval := congrArg Fin.val (hP.agent_injective hEq)
      simp at hval
    have hmem_ins : P.good ⟨r.val - 1, by omega⟩ ∈
        insert (P.good r) (A.bundle (P.agent r.castSucc)) := Finset.mem_insert_of_mem hprev_in
    have h1 := spending_sdiff_singleton hmem_ins (p := p)
    have h2 := spending_insert hcur_not (p := p)
    linarith
  -- Show list `a` equals `transferIndexA hk A p P`.
  set aL := match (List.range k).find? fun r =>
      decide (r < minD) &&
      decide (maxViolationList k m st.1 st.2 ≤
        spendingList k m st.1 st.2 (path.1.getD (r + 1) 0) -
          st.2.getD (path.2.getD r 0) 0) with
    | some r => r + 1
    | none => minD
  have ha_eq : aL = transferIndexA hk A p P := by
    dsimp only [aL]
    rw [transferIndexA_eq_dite]
    dsimp only
    set cands := (Finset.univ : Finset (Fin P.len)).filter fun r =>
      maxViolation hk A p ≤ spending p (A.bundle (P.agent r.succ) \ {P.good r})
    by_cases hc : cands.Nonempty
    · rw [dite_eq_left hc]
      set r₀ := cands.min' hc
      have hfind_r : ((List.range k).find? fun r =>
          decide (r < minD) &&
          decide (maxViolationList k m st.1 st.2 ≤
            spendingList k m st.1 st.2 (path.1.getD (r + 1) 0) -
              st.2.getD (path.2.getD r 0) 0)) = some r₀.val := by
        let q : Fin k → Prop := fun r =>
          ∃ hr : r.val < P.len,
            maxViolation hk A p ≤
              spending p (A.bundle (P.agent (⟨r.val, hr⟩ : Fin P.len).succ) \
                {P.good ⟨r.val, hr⟩})
        have hq_ne : (Finset.univ.filter q).Nonempty := by
          refine ⟨⟨r₀.val, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, r₀.isLt, ?_⟩⟩
          exact (Finset.mem_filter.1 (cands.min'_mem hc)).2
        have hcongr : (List.range k).find? (fun r =>
            decide (r < minD) &&
            decide (maxViolationList k m st.1 st.2 ≤
              spendingList k m st.1 st.2 (path.1.getD (r + 1) 0) -
                st.2.getD (path.2.getD r 0) 0)) =
            (List.range k).find? (fun r => if hr : r < k then decide (q ⟨r, hr⟩) else false) := by
          refine List.find?_congr fun r hr => ?_
          have hrk : r < k := List.mem_range.1 hr
          rw [dite_eq_left hrk, maxViolationList_eq hk hrel]
          by_cases hrm : r < minD
          · have hrP : r < P.len := hPlen.symm ▸ hrm
            have hs := hsp_sdiff ⟨r, hrP⟩
            apply Bool.eq_iff_iff.2
            simp only [Bool.and_eq_true, decide_eq_true_eq, hrm, true_and, hs, q, hrP,
              exists_true_left]
          · apply Bool.eq_iff_iff.2
            simp only [Bool.and_eq_true, decide_eq_true_eq, hrm, false_and, q, false_iff,
              not_exists]
            intro hrP; exact (hrm (hPlen ▸ hrP)).elim
        rw [hcongr, find?_range_eq_min' q hq_ne]
        congr 1
        set y := (Finset.univ.filter q).min' hq_ne
        obtain ⟨hyP, hy_le⟩ :=
          (Finset.mem_filter.1 (Finset.min'_mem (Finset.univ.filter q) hq_ne)).2
        have h1 : y.val ≤ r₀.val := Finset.min'_le (Finset.univ.filter q) ⟨r₀.val, by omega⟩
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, r₀.isLt,
            (Finset.mem_filter.1 (cands.min'_mem hc)).2⟩)
        have h2 : r₀.val ≤ y.val := Finset.min'_le cands ⟨y.val, hyP⟩
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy_le⟩)
        exact le_antisymm h1 h2
      rw [hfind_r]
    · rw [dite_eq_right hc]
      have hnone : ((List.range k).find? fun r =>
          decide (r < minD) &&
          decide (maxViolationList k m st.1 st.2 ≤
            spendingList k m st.1 st.2 (path.1.getD (r + 1) 0) -
              st.2.getD (path.2.getD r 0) 0)) = none := by
        rw [List.find?_eq_none]
        intro r hr htrue
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
          maxViolationList_eq hk hrel] at htrue
        have hrP : r < P.len := hPlen.symm ▸ htrue.1
        rw [hsp_sdiff ⟨r, hrP⟩] at htrue
        exact hc ⟨⟨r, hrP⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, htrue.2⟩⟩
      rw [hnone, hPlen]
  -- Show list `b` equals `transferIndexB hk A p P a`.
  set a := transferIndexA hk A p P
  set bL := (List.range k).foldl (fun acc r =>
    if decide (1 ≤ r) && decide (r < a) && decide (r < minD) &&
        decide (spendingList k m st.1 st.2 (path.1.getD r 0) +
          st.2.getD (path.2.getD r 0) 0 -
          st.2.getD (path.2.getD (r - 1) 0) 0 ≤ maxViolationList k m st.1 st.2) then r else acc) 0
  have hb_eq : bL = transferIndexB hk A p P a := by
    have hfold_max : ∀ (pB : ℕ → Bool) (n : ℕ),
        let res := (List.range n).foldl (fun acc r => if pB r then r else acc) 0
        (∀ r < n, pB r = true → r ≤ res) ∧
        (res = 0 ∨ (res < n ∧ pB res = true)) := by
      intro pB n
      induction n with
      | zero => exact ⟨fun _ h => by omega, Or.inl rfl⟩
      | succ n ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only
        split_ifs with hpn
        · refine ⟨fun r hr _ => by omega, Or.inr ⟨Nat.lt_succ_self n, hpn⟩⟩
        · refine ⟨fun r hr hpr => ?_, ?_⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hlt | rfl
            · exact ih.1 r hlt hpr
            · exact (hpn hpr).elim
          · rcases ih.2 with h0 | ⟨hlt, hp⟩
            · exact Or.inl h0
            · exact Or.inr ⟨Nat.lt_succ_of_lt hlt, hp⟩
    let pB : ℕ → Bool := fun r =>
      decide (1 ≤ r) && decide (r < a) && decide (r < minD) &&
        decide (spendingList k m st.1 st.2 (path.1.getD r 0) +
          st.2.getD (path.2.getD r 0) 0 -
          st.2.getD (path.2.getD (r - 1) 0) 0 ≤ maxViolationList k m st.1 st.2)
    obtain ⟨hmax_bL, hcase_bL⟩ := hfold_max pB k
    dsimp only [bL]
    rw [transferIndexB_eq_dite]
    dsimp only
    set candsB := (Finset.univ : Finset (Fin P.len)).filter fun r =>
      1 ≤ r.val ∧ r.val < a ∧
        spending p (insert (P.good r) (A.bundle (P.agent r.castSucc)) \
          {P.good ⟨r.val - 1, by omega⟩}) ≤ maxViolation hk A p
    have hpB_iff : ∀ r < k, pB r = true ↔ ∃ hrP : r < P.len, (⟨r, hrP⟩ : Fin P.len) ∈ candsB := by
      intro r hrk
      dsimp only [pB]
      simp only [Bool.and_eq_true, decide_eq_true_eq, maxViolationList_eq hk hrel,
        candsB, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        have hrP : r < P.len := hPlen.symm ▸ h3
        rw [hsp_ins_sdiff ⟨r, hrP⟩ h1] at h4
        exact ⟨hrP, h1, h2, h4⟩
      · rintro ⟨hrP, h1, h2, h4⟩
        refine ⟨⟨⟨h1, h2⟩, hPlen ▸ hrP⟩, ?_⟩
        rwa [hsp_ins_sdiff ⟨r, hrP⟩ h1]
    by_cases hcB : candsB.Nonempty
    · rw [dite_eq_left hcB]
      set r₀ := candsB.max' hcB
      have h1 : r₀.val ≤ (List.range k).foldl (fun acc r => if pB r then r else acc) 0 :=
        hmax_bL r₀.val (by omega) ((hpB_iff r₀.val (by omega)).2 ⟨r₀.isLt, candsB.max'_mem hcB⟩)
      have h2 : (List.range k).foldl (fun acc r => if pB r then r else acc) 0 ≤ r₀.val := by
        rcases hcase_bL with h0 | ⟨hlt, hp⟩
        · rw [h0]; exact Nat.zero_le _
        · obtain ⟨hrP, hmem⟩ := (hpB_iff _ hlt).1 hp
          exact Finset.le_max' candsB ⟨_, hrP⟩ hmem
      exact le_antisymm h2 h1
    · rw [dite_eq_right hcB]
      rcases hcase_bL with h0 | ⟨hlt, hp⟩
      · exact h0
      · obtain ⟨hrP, hmem⟩ := (hpB_iff _ hlt).1 hp
        exact (hcB ⟨⟨_, hrP⟩, hmem⟩).elim
  -- Now compare the resulting ownership list with `transferStep W hk active A p`.
  rw [transferStep_eq_dite, transferStepList_eq_ite]
  dsimp only
  rw [dite_eq_left hne, hminD_eq, htarget_eq, Option.getD_some]
  change StateRel
    (if hba : transferIndexB hk A p P a < a ∧ a ≤ P.len then
        applyPathTransfer A P (transferIndexB hk A p P a) a hba.1 hba.2
          hP.agent_injective hP.good_injective (fun r => (hP.step_valid r).2.2)
      else A) p
    (let a' := aL
      let b' := (List.range k).foldl (fun acc r =>
        if decide (1 ≤ r) && decide (r < a') && decide (r < minD) &&
            decide (spendingList k m st.1 st.2 (path.1.getD r 0) +
              st.2.getD (path.2.getD r 0) 0 -
              st.2.getD (path.2.getD (r - 1) 0) 0 ≤ maxViolationList k m st.1 st.2)
          then r else acc) 0
      if decide (b' < a') && decide (a' ≤ minD) then
        (List.range m).map fun g =>
          match (List.range k).find? fun c =>
              decide (b' ≤ c) && decide (c < a') && decide (c < minD) &&
                (path.2.getD c m == g) with
          | some c => path.1.getD c k
          | none => st.1.getD g k
      else st.1, st.2)
  dsimp only
  rw [ha_eq]
  change StateRel _ p
    (if decide (bL < a) && decide (a ≤ minD) then
        (List.range m).map fun g =>
          match (List.range k).find? fun c =>
              decide (bL ≤ c) && decide (c < a) && decide (c < minD) &&
                (path.2.getD c m == g) with
          | some c => path.1.getD c k
          | none => st.1.getD g k
      else st.1, st.2)
  rw [hb_eq, ← hPlen]
  set b := transferIndexB hk A p P a
  by_cases hba : b < a ∧ a ≤ P.len
  · rw [dite_eq_left hba, ite_eq_left (by simp [hba.1, hba.2])]
    refine ⟨by simp, hrel.price_len, fun i g => ?_, fun g hg => ?_, hrel.price_spec⟩
    · rw [List.getD_eq_getElem?_getD]
      simp only [List.getElem?_map, List.getElem?_range g.isLt, Option.map_some, Option.getD_some]
      by_cases hmov : ∃ c : Fin P.len, b ≤ c.val ∧ c.val < a ∧ P.good c = g
      · obtain ⟨c, hbc, hca, rfl⟩ := hmov
        have hfind_c : ((List.range k).find? fun c' =>
            decide (b ≤ c') && decide (c' < a) && decide (c' < P.len) &&
              (path.2.getD c' m == (P.good c).val)) = some c.val := by
          cases hf : (List.range k).find? fun c' =>
              decide (b ≤ c') && decide (c' < a) && decide (c' < P.len) &&
                (path.2.getD c' m == (P.good c).val) with
          | none =>
            have hnone := List.find?_eq_none.1 hf c.val (List.mem_range.2 (by omega))
            have hc_eq : path.2.getD c.val m = (P.good c).val := hG_get c
            rw [hc_eq] at hnone
            simp [hbc, hca, c.isLt] at hnone
          | some c' =>
            have hpred := List.find?_some hf
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpred
            have hc'_lt : c' < P.len := hpred.1.2
            have hgood_eq : (P.good ⟨c', hc'_lt⟩).val = (P.good c).val :=
              (hG_get ⟨c', hc'_lt⟩).symm.trans hpred.2
            exact congrArg some (congrArg Fin.val (hP.good_injective (Fin.ext hgood_eq)))
        rw [hfind_c]
        dsimp only
        rw [show path.1.getD c.val k = (P.agent c.castSucc).val from hA_get c.castSucc]
        change P.good c ∈ transferBundle A P b a hba.2 i ↔ (P.agent c.castSucc).val = i.val
        rw [mem_transferBundle_moved hba.1 hba.2 hP.agent_injective hP.good_injective
          (fun r => (hP.step_valid r).2.2) hbc hca]
        exact ⟨fun h => congrArg Fin.val h.symm, fun h => Fin.ext h.symm⟩
      · push Not at hmov
        have hfind_none : ((List.range k).find? fun c' =>
            decide (b ≤ c') && decide (c' < a) && decide (c' < P.len) &&
              (path.2.getD c' m == g.val)) = none := by
          rw [List.find?_eq_none]
          intro c' _ htrue
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htrue
          have hgood_eq : P.good ⟨c', htrue.1.2⟩ = g :=
            Fin.ext ((hG_get ⟨c', htrue.1.2⟩).symm.trans htrue.2)
          exact hmov ⟨c', htrue.1.2⟩ htrue.1.1.1 htrue.1.1.2 hgood_eq
        rw [hfind_none]
        change g ∈ transferBundle A P b a hba.2 i ↔ st.1.getD g.val k = i.val
        rw [mem_transferBundle_unmoved hba.2 hmov i]
        exact hrel.owner_spec i g
    · rw [allocatedGoods_applyPathTransfer] at hg
      rw [List.getD_eq_getElem?_getD]
      simp only [List.getElem?_map, List.getElem?_range g.isLt, Option.map_some, Option.getD_some]
      have hfind_none : ((List.range k).find? fun c' =>
          decide (b ≤ c') && decide (c' < a) && decide (c' < P.len) &&
            (path.2.getD c' m == g.val)) = none := by
        rw [List.find?_eq_none]
        intro c' _ htrue
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htrue
        have hgood_eq : P.good ⟨c', htrue.1.2⟩ = g :=
          Fin.ext ((hG_get ⟨c', htrue.1.2⟩).symm.trans htrue.2)
        have hvalid := (hP.step_valid ⟨c', htrue.1.2⟩).2.2
        rw [hgood_eq] at hvalid
        exact hg (BundleAllocation.mem_allocatedGoods.2
          ⟨P.agent (⟨c', htrue.1.2⟩ : Fin P.len).succ, hvalid⟩)
      rw [hfind_none]
      exact hrel.owner_unalloc g hg
  · rw [dite_eq_right hba, ite_eq_right (by simp [hba])]
    exact hrel

private theorem stateRel_priceIncreaseStepList {k m : ℕ} (hk : 0 < k) {W : AdditiveValuation k m ℚ}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → ℚ}
    {mat : List (List ℚ)} {st : List ℕ × List ℚ}
    (hW : ∀ (i : Fin k) (g : Fin m), matGet mat i.val g.val = W.weight i g)
    (halloc : A.allocatedGoods = active) (hrel : StateRel A p st) :
    StateRel A (priceIncreaseStep W hk active A p)
      (st.1, priceIncreaseStepList k m mat st.1 st.2) := by
  have hdist := (augDistList_eq hk hW halloc hrel).2
  set L := minSpenderSet hk A p
  set dist := augDistList k m mat st.1 st.2
  have hinRM_iff : ∀ g : Fin m,
      (decide (st.1.getD g.val k < k) &&
        (List.range k).any fun i =>
          decide (dist.getD i k < k) && inMbbSetList k m mat st.1 st.2 i g.val) =
      decide (g ∈ reachableGoods W active A p L) := by
    intro g
    apply Bool.eq_iff_iff.2
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
      mem_reachableGoods_iff, mem_reachableAgents_iff, hrel.owner_lt_iff g, halloc]
    constructor
    · rintro ⟨hg_act, i, hik, hlt, hmbb⟩
      rw [hdist ⟨i, hik⟩] at hlt
      rw [inMbbSetList_eq hW halloc hrel ⟨i, hik⟩ g, decide_eq_true_eq] at hmbb
      exact ⟨hg_act, ⟨i, hik⟩, hlt, hmbb⟩
    · rintro ⟨hg_act, i, hlt, hmbb⟩
      refine ⟨hg_act, i.val, i.isLt, by rwa [hdist i], ?_⟩
      rw [inMbbSetList_eq hW halloc hrel i g]; exact decide_eq_true hmbb
  have hb1 : optToWithTop (beta1List k m mat st.1 st.2 dist) = beta1 W active A p L := by
    rw [beta1List_eq_fold, optToWithTop_optMinFold_eq_finset_inf, beta1_eq_inf]
    apply le_antisymm
    · rw [Finset.le_inf_iff]
      intro jg hjg
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
        mem_reachableAgents_iff] at hjg
      rcases hjg with ⟨⟨hj_dist, hg_act, hg_notRM⟩, hpos⟩
      have hj_in : jg.1.val ∈ (List.range k).toFinset :=
        List.mem_toFinset.2 (List.mem_range.2 jg.1.isLt)
      refine (Finset.inf_le hj_in).trans ?_
      have hj_lt : dist.getD jg.1.val k < k := (hdist jg.1).symm ▸ hj_dist
      simp only [hj_lt, decide_true, ↓reduceIte, optToWithTop_optMinFold_eq_finset_inf]
      have hg_in : jg.2.val ∈ (List.range m).toFinset :=
        List.mem_toFinset.2 (List.mem_range.2 jg.2.isLt)
      refine (Finset.inf_le hg_in).trans ?_
      have hact_b : st.1.getD jg.2.val k < k := (hrel.owner_lt_iff jg.2).2 (halloc.symm ▸ hg_act)
      have hrm_f : (decide (st.1.getD jg.2.val k < k) &&
          (List.range k).any fun i =>
            decide (dist.getD i k < k) && inMbbSetList k m mat st.1 st.2 i jg.2.val) = false := by
        rw [hinRM_iff jg.2]; exact decide_eq_false hg_notRM
      rw [hrm_f, decide_eq_true hact_b, hW jg.1 jg.2, decide_eq_true hpos, hrel.price_spec jg.2,
        mbbRatioList_eq hW halloc hrel jg.1]
      simp only [Bool.not_false, Bool.and_self, ↓reduceIte, optToWithTop_some, le_rfl]
    · rw [Finset.le_inf_iff]
      intro j hj
      have hjk : j < k := List.mem_range.1 (List.mem_toFinset.1 hj)
      split_ifs with hj_lt
      · rw [optToWithTop_optMinFold_eq_finset_inf, Finset.le_inf_iff]
        intro g hg
        have hgm : g < m := List.mem_range.1 (List.mem_toFinset.1 hg)
        extract_lets inRM
        split_ifs with hcond
        · simp only [inRM, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
          have hg_act : (⟨g, hgm⟩ : Fin m) ∈ active :=
            halloc ▸ (hrel.owner_lt_iff ⟨g, hgm⟩).1 hcond.1.1
          have hg_notRM : (⟨g, hgm⟩ : Fin m) ∉ reachableGoods W active A p L := by
            have h1 := hcond.1.2
            rw [hinRM_iff ⟨g, hgm⟩, decide_eq_false_iff_not] at h1
            exact h1
          have hj_reach : (⟨j, hjk⟩ : Fin k) ∈ reachableAgents W active A p L := by
            rw [mem_reachableAgents_iff, ← hdist ⟨j, hjk⟩]
            exact of_decide_eq_true hj_lt
          have hpos : 0 < W.weight ⟨j, hjk⟩ ⟨g, hgm⟩ :=
            hW ⟨j, hjk⟩ ⟨g, hgm⟩ ▸ hcond.2
          have hmem : ((⟨j, hjk⟩ : Fin k), (⟨g, hgm⟩ : Fin m)) ∈
              (reachableAgents W active A p L ×ˢ (active \ reachableGoods W active A p L)).filter
                fun jg => 0 < W.weight jg.1 jg.2 :=
            Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hj_reach,
              Finset.mem_sdiff.2 ⟨hg_act, hg_notRM⟩⟩, hpos⟩
          simpa only [optToWithTop_some, hW ⟨j, hjk⟩ ⟨g, hgm⟩, hrel.price_spec ⟨g, hgm⟩,
            mbbRatioList_eq hW halloc hrel ⟨j, hjk⟩] using
            (Finset.inf_le (f := fun jg : Fin k × Fin m =>
              ((p jg.2 * mbbRatioOn W active p jg.1 / W.weight jg.1 jg.2 : ℚ) : WithTop ℚ)) hmem)
        · exact le_top
      · exact le_top
  have hb2 : optToWithTop (beta2List k m st.1 st.2 dist) = beta2 W hk active A p L := by
    rw [beta2List_eq_fold]
    dsimp only
    rw [optToWithTop_optMinFold_eq_finset_inf, beta2_eq_inf]
    apply le_antisymm
    · rw [Finset.le_inf_iff]
      intro j hj
      obtain ⟨hj_reach, hhp⟩ := Finset.mem_filter.1 hj
      have hj_in : j.val ∈ (List.range k).toFinset := List.mem_toFinset.2 (List.mem_range.2 j.isLt)
      refine (Finset.inf_le hj_in).trans ?_
      have hj_lt : dist.getD j.val k < k := (hdist j).symm ▸ mem_reachableAgents_iff.1 hj_reach
      rw [decide_eq_true hj_lt, hatPriceList_eq hrel j, decide_eq_true hhp,
        maxViolationList_eq hk hrel]
      simp only [Bool.and_self, ↓reduceIte, optToWithTop_some, le_rfl]
    · rw [Finset.le_inf_iff]
      intro j hj
      have hjk : j < k := List.mem_range.1 (List.mem_toFinset.1 hj)
      split_ifs with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq, hdist ⟨j, hjk⟩,
          hatPriceList_eq hrel ⟨j, hjk⟩] at hcond
        have hmem : (⟨j, hjk⟩ : Fin k) ∈
            (reachableAgents W active A p L).filter fun j => 0 < hatPrice p (A.bundle j) :=
          Finset.mem_filter.2 ⟨mem_reachableAgents_iff.2 hcond.1, hcond.2⟩
        simpa only [optToWithTop_some, maxViolationList_eq hk hrel,
          hatPriceList_eq hrel ⟨j, hjk⟩] using
          (Finset.inf_le (f := fun j : Fin k =>
            ((maxViolation hk A p / hatPrice p (A.bundle j) : ℚ) : WithTop ℚ)) hmem)
      · exact le_top
  have hb3 : optToWithTop (beta3List k m st.1 st.2) = beta3 hk A p := by
    rw [beta3List_eq_ite, beta3_eq_ite]
    dsimp only
    have hsp : spendingList k m st.1 st.2 (k - 1) =
        spending p (A.bundle ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) :=
      spendingList_eq hrel ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
    rw [hsp, maxViolationList_eq hk hrel]
    by_cases hpos : 0 < spending p (A.bundle ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)
    · simp only [hpos, decide_true, ↓reduceIte, optToWithTop_some]
    · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte, optToWithTop_none]
  have hβ_opt : optToWithTop (optMin (beta1List k m mat st.1 st.2 dist)
      (optMin (beta2List k m st.1 st.2 dist) (beta3List k m st.1 st.2))) =
      betaVal W hk active A p := by
    rw [optToWithTop_optMin, optToWithTop_optMin, hb1, hb2, hb3, betaVal_eq_min]
  have hβ_eq : (optMin (beta1List k m mat st.1 st.2 dist)
      (optMin (beta2List k m st.1 st.2 dist) (beta3List k m st.1 st.2))).getD 1 =
      betaFactor W hk active A p := by
    rw [betaFactor_eq_match]
    cases hopt : optMin (beta1List k m mat st.1 st.2 dist)
        (optMin (beta2List k m st.1 st.2 dist) (beta3List k m st.1 st.2)) with
    | none => rw [hopt] at hβ_opt; rw [← hβ_opt]; rfl
    | some b => rw [hopt] at hβ_opt; rw [← hβ_opt]; rfl
  refine ⟨hrel.owner_len, by simp [priceIncreaseStepList_eq_map], hrel.owner_spec,
    hrel.owner_unalloc, fun g => ?_⟩
  rw [priceIncreaseStepList_eq_map, priceIncreaseStep_eq_ite]
  dsimp only
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range g.isLt,
    Option.map_some, Option.getD_some]
  change (if (decide (st.1.getD g.val k < k) &&
      (List.range k).any fun i =>
        decide (dist.getD i k < k) && inMbbSetList k m mat st.1 st.2 i g.val) = true
      then (optMin (beta1List k m mat st.1 st.2 dist)
        (optMin (beta2List k m st.1 st.2 dist) (beta3List k m st.1 st.2))).getD 1 *
          st.2.getD g.val 0
      else st.2.getD g.val 0) =
    if g ∈ reachableGoods W active A p L then betaFactor W hk active A p * p g else p g
  rw [hinRM_iff g, hβ_eq, hrel.price_spec g]
  by_cases hg : g ∈ reachableGoods W active A p L <;> simp [hg]

/-- Exact single-step correspondence between `findSolutionStepList` and `findSolutionStep`. -/
theorem stateRel_findSolutionStepList {k m : ℕ} (hk : 0 < k) {W : AdditiveValuation k m ℚ}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → ℚ}
    {mat : List (List ℚ)} {st : List ℕ × List ℚ}
    (hm : matNumGoods mat = m)
    (hW : ∀ (i : Fin k) (g : Fin m), matGet mat i.val g.val = W.weight i g)
    (halloc : A.allocatedGoods = active) (hrel : StateRel A p st) :
    StateRel (findSolutionStep W hk active (A, p)).1 (findSolutionStep W hk active (A, p)).2
      (findSolutionStepList k mat st) := by
  rw [findSolutionStep_eq_ite, findSolutionStepList_eq_ite]
  dsimp only
  have hk0 : (k == 0) = false := beq_false_of_ne (Nat.ne_of_gt hk)
  rw [hk0, ite_eq_right Bool.false_ne_true, hm, maxViolationList_eq hk hrel,
    minSpendingList_eq hk hrel]
  by_cases hpef1 : maxViolation hk A p ≤ minSpending hk A p
  · simp only [hpef1, ↓reduceIte, decide_true]
    exact hrel
  · simp only [hpef1, ↓reduceIte, decide_false, Bool.false_eq_true,
      hasReachableViolatorList_eq hk hW halloc hrel]
    by_cases hne : (maxViolatorSet hk A p ∩
        reachableAgents W active A p (minSpenderSet hk A p)).Nonempty
    · simp only [hne, ↓reduceIte, decide_true]
      exact stateRel_transferStepList hk hW halloc hrel hne
    · simp only [hne, ↓reduceIte, decide_false, Bool.false_eq_true]
      exact stateRel_priceIncreaseStepList hk hW halloc hrel

/-- Correspondence across `t` iterations of `findSolutionStepList`. -/
theorem stateRel_findSolutionStepList_iter {k m : ℕ} (hk : 0 < k) {W : AdditiveValuation k m ℚ}
    {active : Finset (Fin m)} {stM : BundleAllocation k m × (Fin m → ℚ)}
    {mat : List (List ℚ)} {stL : List ℕ × List ℚ}
    (hm : matNumGoods mat = m)
    (hW : ∀ (i : Fin k) (g : Fin m), matGet mat i.val g.val = W.weight i g)
    (hinv : StepInv W hk active stM.1 stM.2)
    (hhall : ∀ S : Finset (Fin k), S.card ≤ (valNeighborsOn W active S).card)
    (hrel : StateRel stM.1 stM.2 stL) :
    ∀ t : ℕ, StateRel ((findSolutionStep W hk active)^[t] stM).1
      ((findSolutionStep W hk active)^[t] stM).2
      ((findSolutionStepList k mat)^[t] stL) := by
  intro t
  induction t with
  | zero => exact hrel
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hinv_t := (stepInv_findSolutionStep_iter hinv hhall t).1
    exact stateRel_findSolutionStepList hk hm hW hinv_t.alloc_eq ih

/-- Once `findSolutionStep` reaches a `pEF1` fixed point, extra iterations leave it unchanged. -/
theorem findSolutionStep_iter_eq_of_ge_fuel {k m : ℕ} {W : AdditiveValuation k m ℚ}
    {hk : 0 < k} {active : Finset (Fin m)} {st : BundleAllocation k m × (Fin m → ℚ)}
    (hinv : StepInv W hk active st.1 st.2)
    (hhall : ∀ S : Finset (Fin k), S.card ≤ (valNeighborsOn W active S).card)
    {T : ℕ} (hT : findSolutionFuel k m ≤ T) :
    (findSolutionStep W hk active)^[T] st = findSolution W hk active st := by
  have hpef1 := (lem_findSolution_terminates hinv hhall).2.1
  have hfix : ∀ d : ℕ,
      (findSolutionStep W hk active)^[findSolutionFuel k m + d] st =
        findSolution W hk active st := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
      rw [findSolutionStep_eq_ite]
      exact ite_eq_left hpef1
  have hEq : findSolutionFuel k m + (T - findSolutionFuel k m) = T := Nat.add_sub_of_le hT
  rw [← hEq]
  exact hfix (T - findSolutionFuel k m)

/-- Closed-form polynomial bit-length bound for all prices at outer stage `k`. -/
@[expose] def stageBitBound : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 6
  | k + 1, m, L =>
    (stageBitBound k m L + 3 * L + 4 * m + 20) +
      fuelUpper (k + 1) m * priceBitStep (k + 1) m L

theorem stageBitBound_zero (m L : ℕ) : stageBitBound 0 m L = 6 :=
  rfl

theorem stageBitBound_succ (k m L : ℕ) :
    stageBitBound (k + 1) m L =
      (stageBitBound k m L + 3 * L + 4 * m + 20) +
        fuelUpper (k + 1) m * priceBitStep (k + 1) m L :=
  rfl

theorem six_le_stageBitBound (k m L : ℕ) : 6 ≤ stageBitBound k m L := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => dsimp only [stageBitBound]; omega

private theorem price_unchanged_not_active_findSolutionStep {k m : ℕ}
    {W : AdditiveValuation k m ℚ} {hk : 0 < k} {active : Finset (Fin m)}
    {st : BundleAllocation k m × (Fin m → ℚ)} {g : Fin m} (hg : g ∉ active) :
    ∀ t : ℕ, ((findSolutionStep W hk active)^[t] st).2 g = st.2 g := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    set stt := (findSolutionStep W hk active)^[t] st
    rw [findSolutionStep_eq_ite]
    split_ifs with h1 h2
    · exact ih
    · exact ih
    · dsimp only
      rw [priceIncreaseStep_eq_ite]
      have hnotRM : g ∉ reachableGoods W active stt.1 stt.2 (minSpenderSet hk stt.1 stt.2) :=
        fun hRM => hg (mem_reachableGoods_iff.1 hRM).1
      rw [ite_eq_right hnotRM]
      exact ih

/-- Exact correspondence and bit-length bound for `mainAlgorithmListAux` at every stage `k ≤ n`.
-/
theorem mainAlgorithmListAux_spec {n m : ℕ} {mat : List (List ℚ)}
    (hmat : IsValidMatrix n m mat) (hn : 0 < n)
    (hhall : SatisfiesHallCondition (matrixToValuation mat hmat))
    {L : ℕ} (hL : ∀ (i : Fin n) (g : Fin m),
      (encRat ((matrixToValuation mat hmat).weight i g)).length ≤ L) :
    ∀ (k : ℕ) (hk : k ≤ n),
      StateRel (mainAlgorithmAux (matrixToValuation mat hmat) k hk).1
        (mainAlgorithmAux (matrixToValuation mat hmat) k hk).2
        (mainAlgorithmListAux k mat) ∧
      ∀ g : Fin m,
        (encRat ((mainAlgorithmAux (matrixToValuation mat hmat) k hk).2 g)).length ≤
          stageBitBound k m L := by
  set W := matrixToValuation mat hmat
  have hm : matNumGoods mat = m := matNumGoods_eq_of_isValidMatrix hn hmat
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨?_, fun g => ?_⟩
    · refine ⟨by simp [mainAlgorithmListAux_zero, hm], by simp [mainAlgorithmListAux_zero, hm],
        fun i => i.elim0, fun g _ => by
          simp [mainAlgorithmListAux_zero, hm, List.getD_eq_getElem?_getD, g.isLt],
        fun g => by
          simp [mainAlgorithmAux_zero, mainAlgorithmListAux_zero, hm,
            List.getD_eq_getElem?_getD, g.isLt]⟩
    · change (encRat (1 : ℚ)).length ≤ 6
      rw [length_encRat]; decide
  | succ k ih =>
    intro hk
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    obtain ⟨hrel_prev, hB_prev⟩ := ih hk_lt.le
    obtain ⟨halloc_prev, hppos_prev, _, _⟩ := mainAlgorithmAux_spec hhall k hk_lt.le
    set prevM := mainAlgorithmAux W k hk_lt.le
    set prevL := mainAlgorithmListAux k mat
    -- Correspondence of `addAgentOwnerList` and `initPriceForNewList`.
    have hrel_init : StateRel (addAgentBundleSafe W hk_lt prevM.1)
        (initPriceForNew W hk_lt prevM.2)
        (addAgentOwnerList k mat prevL.1, initPriceForNewList k mat prevL.1 prevL.2) := by
      have hsafe : addAgentBundleSafe W hk_lt prevM.1 =
          addAgentBundle W hk_lt prevM.1 halloc_prev :=
        addAgentBundleSafe_of_eq W hk_lt halloc_prev
      rw [hsafe]
      refine ⟨by simp [addAgentOwnerList_eq_map, hm], by simp [initPriceForNewList_eq_map, hm],
        fun i g => ?_, fun g hg => ?_, fun g => ?_⟩
      · rw [List.getD_eq_getElem?_getD]
        simp only [addAgentOwnerList_eq_map, hm, List.getElem?_map,
          List.getElem?_range g.isLt, Option.map_some, Option.getD_some]
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [addAgentBundle_bundle, Fin.snoc_last, Fin.val_last, mem_newGoods_iff hk_lt]
          by_cases hact : g ∈ activeGoods W hk_lt.le
          · have hlt : prevL.1.getD g.val k < k :=
              (hrel_prev.owner_lt_iff g).2 (halloc_prev.symm ▸ hact)
            simp only [hact, not_true_eq_false, false_and, hlt, decide_true, ↓reduceIte,
              false_iff]
            exact Nat.ne_of_lt hlt
          · have hnot : ¬ prevL.1.getD g.val k < k := fun hlt =>
              hact (halloc_prev ▸ (hrel_prev.owner_lt_iff g).1 hlt)
            simp only [hact, not_false_eq_true, true_and, hnot, decide_false, Bool.false_eq_true,
              ↓reduceIte]
            by_cases hpos : 0 < matGet mat k g.val
            · simp only [hpos, decide_true, ↓reduceIte, iff_true]
              exact hpos
            · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact ⟨fun h => (hpos h).elim, fun h => by omega⟩
        · simp only [addAgentBundle_bundle, Fin.snoc_castSucc, Fin.val_castSucc]
          by_cases hact : g ∈ activeGoods W hk_lt.le
          · have hlt : prevL.1.getD g.val k < k :=
              (hrel_prev.owner_lt_iff g).2 (halloc_prev.symm ▸ hact)
            simp only [hlt, decide_true, ↓reduceIte]
            exact hrel_prev.owner_spec i' g
          · have hnot : ¬ prevL.1.getD g.val k < k := fun hlt =>
              hact (halloc_prev ▸ (hrel_prev.owner_lt_iff g).1 hlt)
            have hg_not : g ∉ prevM.1.bundle i' := fun hmem =>
              hact (halloc_prev ▸ BundleAllocation.mem_allocatedGoods.2 ⟨i', hmem⟩)
            simp only [hg_not, false_iff, hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> omega
      · rw [allocatedGoods_addAgentBundle, activeGoods_succ W hk_lt, Finset.mem_union,
          not_or] at hg
        rw [List.getD_eq_getElem?_getD]
        simp only [addAgentOwnerList_eq_map, hm, List.getElem?_map,
          List.getElem?_range g.isLt, Option.map_some, Option.getD_some]
        have hnot1 : ¬ prevL.1.getD g.val k < k := fun hlt =>
          hg.1 (halloc_prev ▸ (hrel_prev.owner_lt_iff g).1 hlt)
        have hnot2 : ¬ 0 < matGet mat k g.val := fun hpos =>
          hg.2 ((mem_newGoods_iff hk_lt).2 ⟨hg.1, hpos⟩)
        simp only [hnot1, hnot2, decide_false, Bool.false_eq_true, ↓reduceIte]
      · -- `initPriceForNewList` matches `initPriceForNew`.
        rw [initPriceForNewList_eq_map, initPriceForNew_eq_ite]
        dsimp only
        rw [List.getD_eq_getElem?_getD]
        simp only [hm, List.getElem?_map, List.getElem?_range g.isLt,
          Option.map_some, Option.getD_some]
        have hminP : (optMinFold ((List.range m).map fun h =>
            if decide (prevL.1.getD h k < k) then some (prevL.2.getD h 0) else none)).getD 1 =
            if hne : (activeGoods W hk_lt.le).Nonempty then
              ((activeGoods W hk_lt.le).image prevM.2).min' (hne.image _)
            else 1 := by
          by_cases hne : (activeGoods W hk_lt.le).Nonempty
          · rw [dite_eq_left hne]
            set mn := ((activeGoods W hk_lt.le).image prevM.2).min' (hne.image _)
            have hfold : optMinFold ((List.range m).map fun h =>
                if decide (prevL.1.getD h k < k) then some (prevL.2.getD h 0) else none) =
                some mn := by
              rw [optMinFold_eq_some_iff]
              obtain ⟨h₀, hh₀, hp₀⟩ := Finset.mem_image.1
                (Finset.min'_mem ((activeGoods W hk_lt.le).image prevM.2) (hne.image _))
              refine ⟨List.mem_map.2 ⟨h₀.val, List.mem_range.2 h₀.isLt, ?_⟩, ?_⟩
              · have hlt : prevL.1.getD h₀.val k < k :=
                  (hrel_prev.owner_lt_iff h₀).2 (halloc_prev.symm ▸ hh₀)
                simp only [hlt, decide_true, ↓reduceIte, hrel_prev.price_spec h₀, hp₀]
                rfl
              · intro a ha
                obtain ⟨h, hh, hcond⟩ := List.mem_map.1 ha
                have hhm : h < m := List.mem_range.1 hh
                split_ifs at hcond with hlt
                · have hh_act : (⟨h, hhm⟩ : Fin m) ∈ activeGoods W hk_lt.le :=
                    halloc_prev ▸ (hrel_prev.owner_lt_iff ⟨h, hhm⟩).1 (of_decide_eq_true hlt)
                  have ha_eq : prevM.2 ⟨h, hhm⟩ = a := by
                    have := Option.some.inj hcond
                    rwa [hrel_prev.price_spec ⟨h, hhm⟩] at this
                  rw [← ha_eq]
                  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hh_act)
            rw [hfold]; rfl
          · rw [dite_eq_right hne]
            have hnone : optMinFold ((List.range m).map fun h =>
                if decide (prevL.1.getD h k < k) then some (prevL.2.getD h 0) else none) =
                none := by
              have hinf := optToWithTop_optMinFold_eq_finset_inf (List.range m)
                (fun h => if decide (prevL.1.getD h k < k) then some (prevL.2.getD h 0) else none)
              have htop : (List.range m).toFinset.inf (fun h => optToWithTop
                  (if decide (prevL.1.getD h k < k) then some (prevL.2.getD h 0) else none)) =
                  ⊤ := by
                rw [Finset.inf_eq_top_iff]
                intro h hh
                have hhm : h < m := List.mem_range.1 (List.mem_toFinset.1 hh)
                have hnot : ¬ prevL.1.getD h k < k := fun hlt =>
                  hne ⟨⟨h, hhm⟩, halloc_prev ▸ (hrel_prev.owner_lt_iff ⟨h, hhm⟩).1 hlt⟩
                simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, optToWithTop_none]
              rw [htop] at hinf
              cases hres : optMinFold ((List.range m).map fun h =>
                  if decide (prevL.1.getD h k < k) then some (prevL.2.getD h 0) else none) with
              | none => rfl
              | some r => rw [hres] at hinf; exact (WithTop.coe_ne_top hinf).elim
            rw [hnone]; rfl
        have hmaxV : (optMaxFold ((List.range m).map fun h => some (matGet mat k h))).getD 1 =
            if hne : (Finset.univ : Finset (Fin m)).Nonempty then
              (Finset.univ.image (W.weight ⟨k, hk_lt⟩)).max' (hne.image _)
            else 1 := by
          by_cases hne : (Finset.univ : Finset (Fin m)).Nonempty
          · rw [dite_eq_left hne]
            set mx := (Finset.univ.image (W.weight ⟨k, hk_lt⟩)).max' (hne.image _)
            have hfold : optMaxFold ((List.range m).map fun h => some (matGet mat k h)) =
                some mx := by
              rw [optMaxFold_eq_some_iff]
              obtain ⟨h₀, _, hv₀⟩ := Finset.mem_image.1
                (Finset.max'_mem (Finset.univ.image (W.weight ⟨k, hk_lt⟩)) (hne.image _))
              refine ⟨List.mem_map.2 ⟨h₀.val, List.mem_range.2 h₀.isLt,
                congrArg some hv₀⟩, ?_⟩
              intro a ha
              obtain ⟨h, hh, heq⟩ := List.mem_map.1 ha
              have hhm : h < m := List.mem_range.1 hh
              have hv : W.weight ⟨k, hk_lt⟩ ⟨h, hhm⟩ = a := Option.some.inj heq
              rw [← hv]
              exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
            rw [hfold]; rfl
          · rw [dite_eq_right hne]
            have hm0 : m = 0 := by
              by_contra hpos
              exact hne ⟨⟨0, Nat.pos_of_ne_zero hpos⟩, Finset.mem_univ _⟩
            simp [hm0, optMaxFold_nil]
        rw [hminP, hmaxV]
        have hg_new : (!decide (prevL.1.getD g.val k < k) && decide (0 < matGet mat k g.val)) =
            decide (g ∈ newGoods W hk_lt) := by
          apply Bool.eq_iff_iff.2
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            decide_eq_true_eq, mem_newGoods_iff hk_lt, hrel_prev.owner_lt_iff g, halloc_prev]
          rfl
        rw [hg_new, hrel_prev.price_spec g]
        by_cases hng : g ∈ newGoods W hk_lt
        · simp only [hng, decide_true, ↓reduceIte]; rfl
        · simp only [hng, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- Apply `stepInv_addAgentInit` + `stateRel_findSolutionStepList_iter` + bit-length bounds.
    have hinv_init : StepInv (prefixValuation W hk) (Nat.succ_pos k) (activeGoods W hk)
        (addAgentBundleSafe W hk_lt prevM.1) (initPriceForNew W hk_lt prevM.2) := by
      have ⟨_, hppos, hmbb_prev, hpef1_prev⟩ := mainAlgorithmAux_spec hhall k hk_lt.le
      exact (stepInv_addAgentInit hhall hk_lt halloc_prev hppos hmbb_prev hpef1_prev).1
    have hhall_pref : ∀ S : Finset (Fin (k + 1)),
        S.card ≤ (valNeighborsOn (prefixValuation W hk) (activeGoods W hk) S).card :=
      (ob_hall_prefix hhall hk).2
    have hW_pref : ∀ (i : Fin (k + 1)) (g : Fin m),
        matGet mat i.val g.val = (prefixValuation W hk).weight i g := fun _ _ => rfl
    have hvalid_pref : isValidPrefixHallB (k + 1) mat = true :=
      isValidPrefixHallB_of_hall hmat hn hhall hk
    have hrel_iter := stateRel_findSolutionStepList_iter (Nat.succ_pos k) hm hW_pref
      (stM := (addAgentBundleSafe W hk_lt prevM.1, initPriceForNew W hk_lt prevM.2))
      hinv_init hhall_pref hrel_init (fuelUpper (k + 1) m)
    have heq_fuel := findSolutionStep_iter_eq_of_ge_fuel
      (st := (addAgentBundleSafe W hk_lt prevM.1, initPriceForNew W hk_lt prevM.2))
      hinv_init hhall_pref (findSolutionFuel_le_fuelUpper (k + 1) m)
    rw [heq_fuel] at hrel_iter
    refine ⟨?_, fun g => ?_⟩
    · simpa only [mainAlgorithmAux_succ, mainAlgorithmListAux_succ, findSolutionList_eq_iterate,
        hvalid_pref, ↓reduceIte, hm] using hrel_iter
    · -- Bit-length bound for every `g : Fin m` (active or inactive).
      have hB_init : ∀ h : Fin m,
          (encRat (initPriceForNew W hk_lt prevM.2 h)).length ≤
            stageBitBound k m L + 3 * L + 4 * m + 20 := by
        intro h
        by_cases hh : h ∈ activeGoods W hk
        · exact length_encRat_initPriceForNew_le hk_lt hL (fun g' _ => hB_prev g')
            (six_le_stageBitBound k m L) hh
        · have hnot_new : h ∉ newGoods W hk_lt := fun hnew =>
            hh ((activeGoods_succ W hk_lt).symm ▸ Finset.mem_union_right _ hnew)
          rw [initPriceForNew_eq_ite]
          dsimp only
          rw [ite_eq_right hnot_new]
          exact (hB_prev h).trans (by omega)
      change (encRat ((findSolution (prefixValuation W hk) (Nat.succ_pos k) (activeGoods W hk)
        (addAgentBundleSafe W hk_lt prevM.1, initPriceForNew W hk_lt prevM.2)).2 g)).length ≤
        stageBitBound (k + 1) m L
      by_cases hg : g ∈ activeGoods W hk
      · have hstep := length_encRat_findSolutionStep_iter_le
          (st := (addAgentBundleSafe W hk_lt prevM.1, initPriceForNew W hk_lt prevM.2))
          hinv_init hhall_pref (fun i g' => hL ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ g')
          (fun g' _ => hB_init g') (findSolutionFuel (k + 1) m) g hg
        have hle_fuel : findSolutionFuel (k + 1) m * priceBitStep (k + 1) m L ≤
            fuelUpper (k + 1) m * priceBitStep (k + 1) m L :=
          Nat.mul_le_mul_right _ (findSolutionFuel_le_fuelUpper (k + 1) m)
        exact hstep.trans (by dsimp only [stageBitBound]; omega)
      · rw [findSolution_eq_iterate, price_unchanged_not_active_findSolutionStep hg]
        exact (hB_init g).trans (by dsimp only [stageBitBound]; omega)

end ExecutableAlgorithms

end Papers.arxiv_2411_01810
