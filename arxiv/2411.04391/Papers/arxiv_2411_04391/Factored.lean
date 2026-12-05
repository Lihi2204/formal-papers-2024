module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Xin Huang, Erel Segal-Halevi,
   "Improved Maximin Share Approximations for Chores by Bin Packing", arXiv:2411.04391,
   https://arxiv.org/abs/2411.04391. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04391.Algorithms

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Factored Instances: Coffman–Garey–Johnson, Reduction Lemma, and Exact MMS (`arXiv:2411.04391`, §5)

This module formalizes Section 5 of Jugal Garg, Xin Huang, and Erel Segal-Halevi, *Improved Maximin
Share Approximations for Chores by Bin Packing* (`arXiv:2411.04391`), including unconditional
proofs under standard Lean axioms of the cited results of Coffman, Garey, and Johnson (1987).

## Main results

* `Papers.arxiv_2411_04391.factored_exists_subset_sum`: Claim `Claim:exist-subset`
  ([Coffman–Garey–Johnson 1987], `main.tex:466-476`).
* `Papers.arxiv_2411_04391.factored_transform_step`: outer iteration of Algorithm 1
  (`alg:reduce-factored`) and Claim `claim:factored` (`main.tex:511-543`).
* `Papers.arxiv_2411_04391.factored_ffv_complete_of_partition`: unified dominance theorem showing
  that for a factored cost function, any First-Fit-Valid allocation at threshold `τ` is complete
  whenever some complete `n`-bundle partition has maximum cost `≤ τ`.
* `Papers.arxiv_2411_04391.factored_ffd_mms`: Theorem `thm:ffd`
  ([Coffman–Garey–Johnson 1987], `main.tex:479-482`).
* `Papers.arxiv_2411_04391.factored_reduction_lemma`: Reduction Lemma for Factored Instances
  (`main.tex:486-490`).
* `Papers.arxiv_2411_04391.factored_hffd_mms`: Factored HFFD Theorem (`main.tex:554-557`).
* `Papers.arxiv_2411_04391.exists_mms_allocation_factored`: existence of exact `1`-MMS
  allocations for arbitrary (non-IDO) factored chore instances.
-/

public section

namespace Papers.arxiv_2411_04391

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Subset-sum property for factored costs (`Claim:exist-subset`, `main.tex:466-476`) -/

/-- **Claim `Claim:exist-subset`** ([Coffman–Garey–Johnson 1987], `main.tex:466-476`):
In a factored instance `v`, given a chore `c₀` and a set `S` such that every `c ∈ S` satisfies
`v c ≤ v c₀` and `v c₀ ≤ bundleCost v S`, there exists `S' ⊆ S` with `bundleCost v S' = v c₀`. -/
theorem factored_exists_subset_sum {m : ℕ} {v : Fin m → ℝ} (hv : IsFactored v)
    (c₀ : Fin m) (S : Finset (Fin m))
    (hmax : ∀ c ∈ S, v c ≤ v c₀) (hge : v c₀ ≤ bundleCost v S) :
    ∃ S' ⊆ S, bundleCost v S' = v c₀ := by
  classical
  have haux : ∀ (l : List (Fin m)) (target : ℝ),
      l.Nodup →
      l.Pairwise (choreOrd v) →
      0 ≤ target →
      target ≤ (l.map v).sum →
      (∀ c ∈ l, ∃ q : ℕ, target = (q : ℝ) * v c) →
      ∃ S' ⊆ l.toFinset, bundleCost v S' = target := by
    intro l
    induction l with
    | nil =>
        intro target _ _ h0 hle _
        have ht : target = 0 := le_antisymm (by simpa using hle) h0
        exact ⟨∅, Finset.empty_subset _, by simp [ht]⟩
    | cons a cs ih =>
        intro target hnd hpw h0 hle hmul
        rcases eq_or_lt_of_le h0 with rfl | hpos
        · exact ⟨∅, Finset.empty_subset _, by simp⟩
        · obtain ⟨ha_not, hcs_nd⟩ := List.nodup_cons.mp hnd
          obtain ⟨ha_pw, hcs_pw⟩ := List.pairwise_cons.mp hpw
          obtain ⟨q, hq⟩ := hmul a List.mem_cons_self
          have hva_pos : 0 < v a := hv.isPositiveCost.pos a
          have hq_pos : 0 < q := by
            by_contra hq0
            have hq_eq : q = 0 := by omega
            rw [hq_eq] at hq
            simp at hq
            linarith
          have htarget' : 0 ≤ target - v a := by
            have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
            nlinarith
          have hsum' : target - v a ≤ (cs.map v).sum := by
            rw [List.map_cons, List.sum_cons] at hle
            linarith
          have hmul' : ∀ c ∈ cs, ∃ r : ℕ, target - v a = (r : ℝ) * v c := by
            intro c hc
            obtain ⟨k, _, hk⟩ := hv.dvd (cost_ge_of_choreOrd (ha_pw c hc))
            refine ⟨(q - 1) * k, ?_⟩
            have hsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
              rw [Nat.cast_sub hq_pos, Nat.cast_one]
            rw [Nat.cast_mul, hsub, hq, hk]
            ring
          obtain ⟨T, hTsub, hTcost⟩ := ih (target - v a) hcs_nd hcs_pw htarget' hsum' hmul'
          have ha_not_T : a ∉ T := fun haT ↦ ha_not (List.mem_toFinset.mp (hTsub haT))
          refine ⟨insert a T, ?_, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxT
            · simp
            · exact List.mem_toFinset.mpr
                (List.mem_cons_of_mem a (List.mem_toFinset.mp (hTsub hxT)))
          · rw [bundleCost_insert v ha_not_T, hTcost]
            ring
  have hmul₀ : ∀ c ∈ sortedBundle v S, ∃ q : ℕ, v c₀ = (q : ℝ) * v c := by
    intro c hc
    obtain ⟨q, _, hq⟩ := hv.dvd (hmax c ((mem_sortedBundle v S c).mp hc))
    exact ⟨q, hq⟩
  obtain ⟨S', hS'sub, hS'cost⟩ := haux (sortedBundle v S) (v c₀)
    (nodup_sortedBundle v S) (pairwise_sortedBundle v S)
    (hv.isPositiveCost.nonneg c₀) (by rw [sum_map_sortedBundle]; exact hge) hmul₀
  refine ⟨S', fun c hc ↦ (mem_sortedBundle v S c).mp (List.mem_toFinset.mp (hS'sub hc)), hS'cost⟩

/-! ### Prefix preservation under tail-to-chore swaps (`alg:reduce-factored`) -/

private theorem nthCost_eq_getElem_map {m : ℕ} (v : Fin m → ℝ) (B : Finset (Fin m)) {p : ℕ}
    (hp : p < ((sortedBundle v B).map v).length) :
    nthCost v B p = ((sortedBundle v B).map v)[p] := by
  have hp' : p < (sortedBundle v B).length := by simpa using hp
  rw [nthCost_eq_getElem v B hp', List.getElem_map]

/-- Replacing a subset `S` of the `≥ j`-tail `T` of `B` with a chore `d ∉ B` whose cost sits
between the `j`-prefix of `B` and `T` preserves the first `j` sorted costs of `B` and places
`v d` at position `j`. -/
private theorem nthCost_prefix_after_tail_swap {m : ℕ} {v : Fin m → ℝ}
    {B S : Finset (Fin m)} {j : ℕ} {d : Fin m}
    (hj : j ≤ B.card)
    (hd : d ∉ B)
    (hS : S ⊆ ((sortedBundle v B).drop j).toFinset)
    (hpref_ge : ∀ c ∈ ((sortedBundle v B).take j).toFinset, v d ≤ v c)
    (htail_lt : ∀ c ∈ ((sortedBundle v B).drop j).toFinset, v c < v d) :
    let B' := (B \ S) ∪ {d}
    (∀ p < j, nthCost v B' p = nthCost v B p) ∧
    nthCost v B' j = v d ∧
    (S = ((sortedBundle v B).drop j).toFinset → B'.card = j + 1) := by
  classical
  set l := sortedBundle v B
  set l₁ := l.take j
  set l₂ := l.drop j
  set P_pref := l₁.toFinset
  set T := l₂.toFinset
  set B' := (B \ S) ∪ {d}
  have hlen : l.length = B.card := length_sortedBundle v B
  have hl₁_len : l₁.length = j := by
    simp [l₁, hlen, hj]
  have hsplit : l₁ ++ l₂ = l := List.take_append_drop j l
  have hnd : l.Nodup := nodup_sortedBundle v B
  have hnd_app : (l₁ ++ l₂).Nodup := hsplit.symm ▸ hnd
  have hnd₁ : l₁.Nodup := (List.nodup_append.mp hnd_app).1
  have hnd₂ : l₂.Nodup := (List.nodup_append.mp hnd_app).2.1
  have hdisj_l : ∀ x ∈ l₁, x ∉ l₂ := fun x hx₁ hx₂ ↦
    (List.nodup_append.mp hnd_app).2.2 x hx₁ x hx₂ rfl
  have hP_sub : P_pref ⊆ B := by
    intro c hc
    have hmem : c ∈ l := hsplit ▸ List.mem_append_left l₂ (List.mem_toFinset.mp hc)
    exact (mem_sortedBundle v B c).mp hmem
  have hT_sub : T ⊆ B := by
    intro c hc
    have hmem : c ∈ l := hsplit ▸ List.mem_append_right l₁ (List.mem_toFinset.mp hc)
    exact (mem_sortedBundle v B c).mp hmem
  have hB_eq : B = P_pref ∪ T := by
    ext c
    simp only [Finset.mem_union, P_pref, T, List.mem_toFinset]
    rw [← mem_sortedBundle v B c]
    change c ∈ l ↔ c ∈ l₁ ∨ c ∈ l₂
    rw [← hsplit, List.mem_append]
  have hdisj_PT : Disjoint P_pref T := by
    refine Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦
      hdisj_l c (List.mem_toFinset.mp hc₁) (List.mem_toFinset.mp hc₂)
  have hB'_eq : B' = P_pref ∪ ({d} ∪ (T \ S)) := by
    ext c
    simp only [B', Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
    have hdisj_PS : ∀ x ∈ P_pref, x ∉ S := fun x hx hxS ↦
      Finset.disjoint_left.mp hdisj_PT hx (hS hxS)
    constructor
    · rintro (⟨hcB, hcnotS⟩ | rfl)
      · rw [hB_eq] at hcB
        rcases Finset.mem_union.mp hcB with hcP | hcT
        · exact Or.inl hcP
        · exact Or.inr (Or.inr ⟨hcT, hcnotS⟩)
      · exact Or.inr (Or.inl rfl)
    · rintro (hcP | rfl | ⟨hcT, hcnotS⟩)
      · exact Or.inl ⟨hP_sub hcP, hdisj_PS c hcP⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨hT_sub hcT, hcnotS⟩
  set L' := l₁ ++ (d :: sortedBundle v (T \ S))
  have hL'_nd : L'.Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd₁, ?_, ?_⟩
    · rw [List.nodup_cons]
      refine ⟨fun hd_in ↦ ?_, nodup_sortedBundle v (T \ S)⟩
      have hdT : d ∈ T := (Finset.mem_sdiff.mp ((mem_sortedBundle v (T \ S) d).mp hd_in)).1
      exact hd (hT_sub hdT)
    · intro x hx₁ y hy₂ hxy
      subst hxy
      rcases List.mem_cons.mp hy₂ with rfl | hx_ts
      · exact hd (hP_sub (List.mem_toFinset.mpr hx₁))
      · have hxT : x ∈ T := (Finset.mem_sdiff.mp ((mem_sortedBundle v (T \ S) x).mp hx_ts)).1
        exact hdisj_l x hx₁ (List.mem_toFinset.mp hxT)
  have hL'_mem : ∀ c, c ∈ L' ↔ c ∈ B' := by
    intro c
    rw [hB'_eq]
    simp only [L', List.mem_append, List.mem_cons, mem_sortedBundle, Finset.mem_union,
      Finset.mem_singleton, P_pref, List.mem_toFinset]
  have hL'_pw : (L'.map v).Pairwise (· ≥ ·) := by
    simp only [L', List.map_append, List.map_cons]
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · have hsub : l₁.Sublist l := List.take_sublist j l
      exact (pairwise_cost_sortedBundle v B).sublist (hsub.map v)
    · rw [List.pairwise_cons]
      refine ⟨?_, pairwise_cost_sortedBundle v (T \ S)⟩
      intro y hy
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
      have hcT : c ∈ T := (Finset.mem_sdiff.mp ((mem_sortedBundle v (T \ S) c).mp hc)).1
      exact (htail_lt c hcT).le
    · intro y hy z hz
      obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hy
      have hc₁_ge : v d ≤ v c₁ := hpref_ge c₁ (List.mem_toFinset.mpr hc₁)
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hc₁_ge
      · obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.mp hz'
        have hc₂T : c₂ ∈ T := (Finset.mem_sdiff.mp ((mem_sortedBundle v (T \ S) c₂).mp hc₂)).1
        exact (htail_lt c₂ hc₂T).le.trans hc₁_ge
  have hperm : (L'.map v).Perm ((sortedBundle v B').map v) := by
    have hperm_el : L'.Perm (sortedBundle v B') :=
      (List.perm_ext_iff_of_nodup hL'_nd (nodup_sortedBundle v B')).mpr fun c ↦
        (hL'_mem c).trans (mem_sortedBundle v B' c).symm
    exact hperm_el.map v
  have hmap_eq : (sortedBundle v B').map v = L'.map v :=
    (hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁)
      hL'_pw (pairwise_cost_sortedBundle v B')).symm
  have hB'_len : (sortedBundle v B').length = j + 1 + (T \ S).card := by
    have hlen_eq := congrArg List.length hmap_eq
    rw [List.length_map, List.length_map] at hlen_eq
    rw [hlen_eq]
    simp only [L', List.length_append, List.length_cons, hl₁_len, length_sortedBundle]
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have hpB' : p < ((sortedBundle v B').map v).length := by
      rw [List.length_map, hB'_len]; omega
    have hpL' : p < (L'.map v).length := by
      rw [← hmap_eq]; exact hpB'
    have hpB'' : p < (sortedBundle v B').length := by simpa using hpB'
    have hpL'' : p < L'.length := by simpa using hpL'
    have hpB : p < (l.map v).length := by rw [List.length_map, hlen]; omega
    rw [nthCost_eq_getElem_map v B' hpB', nthCost_eq_getElem_map v B hpB]
    have hopt := congrArg (fun xs ↦ xs[p]?) hmap_eq
    have hval : ((sortedBundle v B').map v)[p] = (L'.map v)[p] := by
      simpa [hpB'', hpL''] using hopt
    rw [hval]
    have hp₁ : p < (l₁.map v).length := by simp [hl₁_len, hp]
    simp only [L', List.map_append, List.getElem_append_left hp₁]
    simp [l₁, l]
  · have hjB' : j < ((sortedBundle v B').map v).length := by
      rw [List.length_map, hB'_len]; omega
    have hjL' : j < (L'.map v).length := by
      rw [← hmap_eq]; exact hjB'
    have hjB'' : j < (sortedBundle v B').length := by simpa using hjB'
    have hjL'' : j < L'.length := by simpa using hjL'
    rw [nthCost_eq_getElem_map v B' hjB']
    have hopt := congrArg (fun xs ↦ xs[j]?) hmap_eq
    have hval : ((sortedBundle v B').map v)[j] = (L'.map v)[j] := by
      simpa [hjB'', hjL''] using hopt
    rw [hval]
    have hlen₁ : (l₁.map v).length = j := by simp [hl₁_len]
    simp [L', List.map_append, hlen₁]
  · intro hST
    rw [← length_sortedBundle v B', hB'_len, hST, Finset.sdiff_self, Finset.card_empty]

/-! ### Algorithm 1 (`alg:reduce-factored`) & Claim `claim:factored` (`main.tex:511-543`) -/

/-- Find a chore of cost `x := nthCost v (Q.bundle k) j` in some later bundle `P.bundle r` (`r > k`)
when `P` is complete, `P` matches `Q` lexicographically on `< k`, `P.bundle k` matches `Q.bundle k`
on positions `< j`, and `nthCost v (P.bundle k) j < nthCost v (Q.bundle k) j`. -/
private theorem exists_later_chore_of_nthCost_lt {n m : ℕ} {v : Fin m → ℝ}
    (hv : IsPositiveCost v) {P Q : BundleAllocation n m} (hP : P.IsComplete)
    {k : Fin n} {j : ℕ}
    (hpref : ∀ i : Fin n, i < k → lexEq v (P.bundle i) (Q.bundle i))
    (hj_eq : ∀ p < j, nthCost v (P.bundle k) p = nthCost v (Q.bundle k) p)
    (hj_lt : nthCost v (P.bundle k) j < nthCost v (Q.bundle k) j) :
    ∃ (r : Fin n) (d : Fin m), k < r ∧ d ∈ P.bundle r ∧ v d = nthCost v (Q.bundle k) j := by
  classical
  set x := nthCost v (Q.bundle k) j
  have hj_card : j < (Q.bundle k).card := by
    by_contra hge
    have h0 := nthCost_eq_zero_of_ge v (Q.bundle k) (le_of_not_gt hge)
    linarith [nthCost_nonneg hv.nonneg (P.bundle k) j]
  -- Count of cost-x chores in P.bundle k is strictly less than in Q.bundle k
  have hcnt : ∀ B : Finset (Fin m),
      (B.filter fun c ↦ v c = x).card =
        ((Finset.range B.card).filter fun p ↦ nthCost v B p = x).card := by
    intro B
    refine Finset.card_bij (fun c _ ↦ (sortedBundle v B).idxOf c) ?_ ?_ ?_
    · intro c hc
      obtain ⟨hcB, hvc⟩ := Finset.mem_filter.mp hc
      have hidx : (sortedBundle v B).idxOf c < (sortedBundle v B).length :=
        List.idxOf_lt_length_iff.mpr ((mem_sortedBundle v B c).mpr hcB)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rwa [← length_sortedBundle v B]), ?_⟩
      rw [nthCost_eq_getElem v B hidx, List.getElem_idxOf]
      exact hvc
    · intro c₁ hc₁ c₂ hc₂ hEq
      have hi₁ := List.idxOf_lt_length_iff.mpr
        ((mem_sortedBundle v B c₁).mpr (Finset.mem_filter.mp hc₁).1)
      have hi₂ := List.idxOf_lt_length_iff.mpr
        ((mem_sortedBundle v B c₂).mpr (Finset.mem_filter.mp hc₂).1)
      have := congrArg (fun t ↦ (sortedBundle v B)[t]?) hEq
      simpa [hi₁, hi₂] using this
    · intro p hp
      obtain ⟨hpR, hnp⟩ := Finset.mem_filter.mp hp
      have hlen : p < (sortedBundle v B).length := by
        rw [length_sortedBundle]; exact Finset.mem_range.mp hpR
      refine ⟨(sortedBundle v B)[p], Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · exact (mem_sortedBundle v B _).mp (List.getElem_mem hlen)
      · rwa [nthCost_eq_getElem v B hlen] at hnp
      · exact List.Nodup.idxOf_getElem (nodup_sortedBundle v B) p hlen
  have hsub₁ : ((Finset.range (P.bundle k).card).filter fun p ↦ nthCost v (P.bundle k) p = x) ⊆
      ((Finset.range j).filter fun p ↦ nthCost v (Q.bundle k) p = x) := by
    intro p hp
    obtain ⟨_, hnp⟩ := Finset.mem_filter.mp hp
    have hpj : p < j := by
      by_contra hge
      have hle := nthCost_antitone hv.nonneg (P.bundle k) (le_of_not_gt hge)
      linarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpj, (hj_eq p hpj).symm.trans hnp⟩
  have hsub₂ : ((Finset.range j).filter fun p ↦ nthCost v (Q.bundle k) p = x) ⊂
      ((Finset.range (Q.bundle k).card).filter fun p ↦ nthCost v (Q.bundle k) p = x) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_card, rfl⟩,
        fun h ↦ lt_irrefl j (Finset.mem_range.mp (Finset.mem_filter.mp h).1)⟩
    · intro p hp
      obtain ⟨hpj, hnp⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hpj).trans hj_card), hnp⟩
  have hPk_lt_Qk : ((P.bundle k).filter fun c ↦ v c = x).card <
      ((Q.bundle k).filter fun c ↦ v c = x).card := by
    rw [hcnt, hcnt]
    exact lt_of_le_of_lt (Finset.card_le_card hsub₁) (Finset.card_lt_card hsub₂)
  set le_k : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i ≤ k
  have hsumP_lt_Q : ∑ i ∈ le_k, ((P.bundle i).filter fun c ↦ v c = x).card <
      ∑ i ∈ le_k, ((Q.bundle i).filter fun c ↦ v c = x).card := by
    have hk_in : k ∈ le_k := Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hk_in, ← Finset.add_sum_erase _ _ hk_in]
    have hrest : ∑ i ∈ le_k.erase k, ((P.bundle i).filter fun c ↦ v c = x).card =
        ∑ i ∈ le_k.erase k, ((Q.bundle i).filter fun c ↦ v c = x).card := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ k := (Finset.mem_erase.mp hi).1
      have hle : i ≤ k := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
      exact lexEq_count_cost hv (hpref i (lt_of_le_of_ne hle hne)) x
    omega
  have hQ_le_univ : ∑ i ∈ le_k, ((Q.bundle i).filter fun c ↦ v c = x).card ≤
      (Finset.univ.filter fun c : Fin m ↦ v c = x).card := by
    have hcard_u : ∑ i ∈ le_k, ((Q.bundle i).filter fun c ↦ v c = x).card =
        ((le_k.biUnion Q.bundle).filter fun c ↦ v c = x).card := by
      rw [Finset.filter_biUnion, Finset.card_biUnion]
      intro a _ b _ hab
      exact (Q.pairwiseDisjoint hab).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [hcard_u]
    exact Finset.card_le_card fun c hc ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ c, (Finset.mem_filter.mp hc).2⟩
  have hP_total : (Finset.univ.filter fun c : Fin m ↦ v c = x).card =
      ∑ i : Fin n, ((P.bundle i).filter fun c ↦ v c = x).card := by
    have hpart : (Finset.univ : Finset (Fin m)) = Finset.univ.biUnion P.bundle :=
      (BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.mp hP).symm
    rw [hpart, Finset.filter_biUnion, Finset.card_biUnion]
    intro a _ b _ hab
    exact (P.pairwiseDisjoint hab).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hex_gt : ∃ r : Fin n, k < r ∧ ((P.bundle r).filter fun c ↦ v c = x).Nonempty := by
    by_contra hnone
    push Not at hnone
    have hsum_eq : ∑ i : Fin n, ((P.bundle i).filter fun c ↦ v c = x).card =
        ∑ i ∈ le_k, ((P.bundle i).filter fun c ↦ v c = x).card := by
      refine (Finset.sum_subset (Finset.subset_univ le_k) fun i _ hi ↦ ?_).symm
      have hgt : k < i := lt_of_not_ge fun hle ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
      rw [hnone i hgt, Finset.card_empty]
    omega
  obtain ⟨r, hr, d, hd⟩ := hex_gt
  obtain ⟨hdP, hvd⟩ := Finset.mem_filter.mp hd
  exact ⟨r, d, hr, hdP, hvd⟩

/-- **Algorithm 1 (`alg:reduce-factored`) & Claim `claim:factored`** (`main.tex:511-543`):
Given a factored cost function `v`, a First-Fit-Valid allocation `Q` at threshold `τ ≥ 0`, and a
complete allocation `P` that agrees lexicographically with `Q` on bundles `< k` and has
`bundleCost v (P.bundle k) ≤ τ`, one outer iteration of Algorithm 1 produces a complete allocation
`P'` such that:
1. every bundle `i < k` is unchanged;
2. `P'.bundle k =_lex Q.bundle k`;
3. every later bundle `i > k` has cost no larger than in `P` (Claim `claim:factored`). -/
theorem factored_transform_step {n m : ℕ} {v : Fin m → ℝ} (hv : IsFactored v)
    {τ : ℝ} (hτ : 0 ≤ τ) {P Q : BundleAllocation n m}
    (hP : P.IsComplete) (hQ : IsFirstFitValid Q v τ) (k : Fin n)
    (hpref : ∀ i : Fin n, i < k → lexEq v (P.bundle i) (Q.bundle i))
    (hcost_k : bundleCost v (P.bundle k) ≤ τ) :
    ∃ P' : BundleAllocation n m,
      P'.IsComplete ∧
      (∀ i : Fin n, i < k → P'.bundle i = P.bundle i) ∧
      lexEq v (P'.bundle k) (Q.bundle k) ∧
      (∀ i : Fin n, k < i → bundleCost v (P'.bundle i) ≤ bundleCost v (P.bundle i)) := by
  classical
  have hvpos : IsPositiveCost v := hv.isPositiveCost
  -- Inner-loop induction on j ≤ (Q.bundle k).card
  have hinner : ∀ j ≤ (Q.bundle k).card,
      ∃ P' : BundleAllocation n m,
        P'.IsComplete ∧
        (∀ i : Fin n, i < k → P'.bundle i = P.bundle i) ∧
        (∀ i : Fin n, k < i → bundleCost v (P'.bundle i) ≤ bundleCost v (P.bundle i)) ∧
        (∀ p < j, nthCost v (P'.bundle k) p = nthCost v (Q.bundle k) p) ∧
        (bundleCost v (P'.bundle k) ≤ τ ∨ (P'.bundle k).card = j) := by
    intro j
    induction j with
    | zero =>
        intro _
        exact ⟨P, hP, fun _ _ ↦ rfl, fun _ _ ↦ le_rfl, fun _ hp ↦ (Nat.not_lt_zero _ hp).elim,
          Or.inl hcost_k⟩
    | succ j ih =>
        intro hj_le
        obtain ⟨P₁, hP₁, hpref₁, hmon₁, hnth₁, hmode₁⟩ := ih (Nat.le_of_succ_le hj_le)
        have hpref₁_lex : ∀ i : Fin n, i < k → lexEq v (P₁.bundle i) (Q.bundle i) := fun i hi ↦ by
          rw [hpref₁ i hi]
          exact hpref i hi
        -- First note j ≤ (P₁.bundle k).card
        have hj_le_P₁ : j ≤ (P₁.bundle k).card := by
          by_contra hlt_j
          have hcard_lt : (P₁.bundle k).card < j := lt_of_not_ge hlt_j
          have h0 := nthCost_eq_zero_of_ge v (P₁.bundle k) (le_refl _)
          have hpos_q := nthCost_pos_of_lt hvpos (Q.bundle k)
            (hcard_lt.trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hj_le))
          linarith [hnth₁ (P₁.bundle k).card hcard_lt]
        rcases lt_trichotomy (nthCost v (P₁.bundle k) j) (nthCost v (Q.bundle k) j) with
          hlt | heq | hgt
        · -- Case: v(P₁[k][j]) < v(Q[k][j]). Find a chore d in some P₁.bundle r (r > k)
          obtain ⟨r, d, hkr, hd_r, hvd⟩ :=
            exists_later_chore_of_nthCost_lt hvpos hP₁ hpref₁_lex hnth₁ hlt
          set l := sortedBundle v (P₁.bundle k)
          set T := (l.drop j).toFinset
          have hT_sub : T ⊆ P₁.bundle k := by
            intro c hc
            have hmem : c ∈ l := List.mem_of_mem_drop (List.mem_toFinset.mp hc)
            exact (mem_sortedBundle v (P₁.bundle k) c).mp hmem
          have hd_not_k : d ∉ P₁.bundle k := fun hdk ↦
            (ne_of_lt hkr) (P₁.eq_of_mem_bundle hdk hd_r)
          have hpref_ge : ∀ c ∈ (l.take j).toFinset, v d ≤ v c := by
            intro c hc
            have hcmem : c ∈ l.take j := List.mem_toFinset.mp hc
            obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hcmem
            have hlen_take : (l.take j).length = j := by
              simp [l, length_sortedBundle, hj_le_P₁]
            have hpj : p < j := hlen_take ▸ hp
            have hpl : p < l.length := by rw [length_sortedBundle]; omega
            have hget : (l.take j)[p] = l[p] := List.getElem_take
            have hnth_p : nthCost v (P₁.bundle k) p = v l[p] :=
              nthCost_eq_getElem v (P₁.bundle k) hpl
            rw [hget, ← hnth_p, hnth₁ p hpj, hvd]
            exact nthCost_antitone hvpos.nonneg (Q.bundle k) hpj.le
          have htail_lt : ∀ c ∈ T, v c < v d := by
            intro c hc
            have hcmem : c ∈ l.drop j := List.mem_toFinset.mp hc
            obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hcmem
            have hget : (l.drop j)[t] = l[j + t]'(by
              have := List.length_drop (i := j) (l := l)
              omega) := List.getElem_drop
            have hjt : j + t < l.length := by
              have := List.length_drop (i := j) (l := l)
              omega
            have hnth_jt : nthCost v (P₁.bundle k) (j + t) = v l[j + t] :=
              nthCost_eq_getElem v (P₁.bundle k) hjt
            rw [hget, ← hnth_jt, hvd]
            exact lt_of_le_of_lt
              (nthCost_antitone hvpos.nonneg (P₁.bundle k) (Nat.le_add_right j t)) hlt
          by_cases hT_ge : v d ≤ bundleCost v T
          · -- Line swap-s: find S ⊆ T with bundleCost v S = v d
            have hP₁_cost_le : bundleCost v (P₁.bundle k) ≤ τ := by
              rcases hmode₁ with hle | hcard_j
              · exact hle
              · have hT_empty : T = ∅ := by
                  have hdrop : l.drop j = [] :=
                    List.drop_eq_nil_of_le (by rw [length_sortedBundle, hcard_j])
                  simp [T, hdrop]
                rw [hT_empty, bundleCost_empty] at hT_ge
                linarith [hvpos.pos d]
            obtain ⟨S, hST, hScost⟩ := factored_exists_subset_sum hv d T
              (fun c hc ↦ (htail_lt c hc).le) hT_ge
            have hS_sub : S ⊆ P₁.bundle k := hST.trans hT_sub
            have hd_sub : ({d} : Finset (Fin m)) ⊆ P₁.bundle r :=
              Finset.singleton_subset_iff.mpr hd_r
            set P₂ := swap P₁ (ne_of_lt hkr) S {d} hS_sub hd_sub
            have hswap_nth := nthCost_prefix_after_tail_swap hj_le_P₁ hd_not_k hST hpref_ge htail_lt
            refine ⟨P₂, swap_isComplete _ _ _ _ _ hP₁, ?_, ?_, ?_, Or.inl ?_⟩
            · intro i hi
              rw [swap_bundle_other P₁ (ne_of_lt hkr) S {d} hS_sub hd_sub
                (ne_of_lt hi) (ne_of_lt (hi.trans hkr))]
              exact hpref₁ i hi
            · intro i hi
              by_cases hir : i = r
              · subst hir
                rw [bundleCost_swap_right, bundleCost_singleton, hScost]
                linarith [hmon₁ i hi]
              · rw [swap_bundle_other P₁ (ne_of_lt hkr) S {d} hS_sub hd_sub
                  (ne_of_gt hi) hir]
                exact hmon₁ i hi
            · intro p hp
              rw [swap_bundle_left]
              rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hpj | rfl
              · exact (hswap_nth.1 p hpj).trans (hnth₁ p hpj)
              · exact hswap_nth.2.1.trans hvd
            · rw [bundleCost_swap_left, bundleCost_singleton, hScost]
              linarith
          · -- Line swap-t: swap all of T with {d}
            have hT_lt : bundleCost v T < v d := lt_of_not_ge hT_ge
            have hd_sub : ({d} : Finset (Fin m)) ⊆ P₁.bundle r :=
              Finset.singleton_subset_iff.mpr hd_r
            set P₂ := swap P₁ (ne_of_lt hkr) T {d} hT_sub hd_sub
            have hswap_nth := nthCost_prefix_after_tail_swap hj_le_P₁ hd_not_k Finset.Subset.rfl
              hpref_ge htail_lt
            refine ⟨P₂, swap_isComplete _ _ _ _ _ hP₁, ?_, ?_, ?_, Or.inr ?_⟩
            · intro i hi
              rw [swap_bundle_other P₁ (ne_of_lt hkr) T {d} hT_sub hd_sub
                (ne_of_lt hi) (ne_of_lt (hi.trans hkr))]
              exact hpref₁ i hi
            · intro i hi
              by_cases hir : i = r
              · subst hir
                rw [bundleCost_swap_right, bundleCost_singleton]
                linarith [hmon₁ i hi]
              · rw [swap_bundle_other P₁ (ne_of_lt hkr) T {d} hT_sub hd_sub
                  (ne_of_gt hi) hir]
                exact hmon₁ i hi
            · intro p hp
              rw [swap_bundle_left]
              rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hpj | rfl
              · exact (hswap_nth.1 p hpj).trans (hnth₁ p hpj)
              · exact hswap_nth.2.1.trans hvd
            · rw [swap_bundle_left]
              exact hswap_nth.2.2 rfl
        · -- Case: v(P₁[k][j]) = v(Q[k][j]): must be in mode bundleCost ≤ τ
          have hP₁_cost_le : bundleCost v (P₁.bundle k) ≤ τ := by
            rcases hmode₁ with hle | hcard_j
            · exact hle
            · have h0 := nthCost_eq_zero_of_ge v (P₁.bundle k) hcard_j.le
              have hpos_q := nthCost_pos_of_lt hvpos (Q.bundle k) hj_le
              linarith
          refine ⟨P₁, hP₁, hpref₁, hmon₁, ?_, Or.inl hP₁_cost_le⟩
          intro p hp
          rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hpj | rfl
          · exact hnth₁ p hpj
          · exact heq
        · -- Case: v(Q[k][j]) < v(P₁[k][j]): impossible!
          exfalso
          rcases hmode₁ with hle | hcard_j
          · have hlex := lexLe_of_isFirstFitValid_of_prefix_lexEq hvpos hτ hQ hpref₁_lex hle
            have hlt_QP : lexLt v (Q.bundle k) (P₁.bundle k) :=
              lexLt_iff.mpr ⟨j, fun p hp ↦ (hnth₁ p hp).symm, hgt⟩
            exact ((not_lexLt_iff_lexLe v (P₁.bundle k) (Q.bundle k)).mpr hlex) hlt_QP
          · have h0 := nthCost_eq_zero_of_ge v (P₁.bundle k) hcard_j.le
            linarith [nthCost_nonneg hvpos.nonneg (Q.bundle k) j]
  obtain ⟨P', hP', hpref', hmon', hnth', hmode'⟩ := hinner (Q.bundle k).card le_rfl
  have hpref'_lex : ∀ i : Fin n, i < k → lexEq v (P'.bundle i) (Q.bundle i) := fun i hi ↦ by
    rw [hpref' i hi]
    exact hpref i hi
  have hcard_eq : (P'.bundle k).card = (Q.bundle k).card := by
    rcases hmode' with hle | hcard
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h0 := nthCost_eq_zero_of_ge v (P'.bundle k) (le_refl _)
        have hpos_q := nthCost_pos_of_lt hvpos (Q.bundle k) hlt
        linarith [hnth' (P'.bundle k).card hlt]
      · have hlex := lexLe_of_isFirstFitValid_of_prefix_lexEq hvpos hτ hQ hpref'_lex hle
        have hlt_QP : lexLt v (Q.bundle k) (P'.bundle k) :=
          lexLt_iff.mpr ⟨(Q.bundle k).card, fun p hp ↦ (hnth' p hp).symm, by
            rw [nthCost_eq_zero_of_ge v (Q.bundle k) le_rfl]
            exact nthCost_pos_of_lt hvpos (P'.bundle k) hgt⟩
        exact ((not_lexLt_iff_lexLe v (P'.bundle k) (Q.bundle k)).mpr hlex) hlt_QP
    · exact hcard
  have hlex_k : lexEq v (P'.bundle k) (Q.bundle k) := by
    rw [lexEq_iff]
    intro p
    by_cases hp : p < (Q.bundle k).card
    · exact hnth' p hp
    · have hge : (Q.bundle k).card ≤ p := le_of_not_gt hp
      rw [nthCost_eq_zero_of_ge v (P'.bundle k) (hcard_eq ▸ hge),
        nthCost_eq_zero_of_ge v (Q.bundle k) hge]
  exact ⟨P', hP', hpref', hlex_k, hmon'⟩

/-! ### Unified Factored Dominance, Theorem `thm:ffd`, Reduction Lemma, and HFFD Theorem -/

/-- **Unified Factored Dominance Theorem**: For a factored cost function `v` and threshold `τ ≥ 0`,
if there exists *any* complete `n`-bundle partition `P₀` with every bundle cost `≤ τ`, and `Q` is
First Fit Valid for `(v, τ)`, then `Q` is complete (and agrees lexicographically with a complete
allocation). -/
theorem factored_ffv_complete_of_partition {n m : ℕ} {v : Fin m → ℝ} (hv : IsFactored v)
    {τ : ℝ} (hτ : 0 ≤ τ) {P₀ Q : BundleAllocation n m}
    (hP₀ : P₀.IsComplete) (hP₀_cost : ∀ i : Fin n, bundleCost v (P₀.bundle i) ≤ τ)
    (hQ : IsFirstFitValid Q v τ) :
    Q.IsComplete := by
  classical
  have hloop : ∀ r ≤ n,
      ∃ P : BundleAllocation n m,
        P.IsComplete ∧
        (∀ i : Fin n, i.val < r → lexEq v (P.bundle i) (Q.bundle i)) ∧
        (∀ i : Fin n, r ≤ i.val → bundleCost v (P.bundle i) ≤ τ) := by
    intro r
    induction r with
    | zero =>
        intro _
        exact ⟨P₀, hP₀, fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun i _ ↦ hP₀_cost i⟩
    | succ r ih =>
        intro hr
        obtain ⟨P, hP, hpref, htail⟩ := ih (Nat.le_of_succ_le hr)
        set k : Fin n := ⟨r, hr⟩
        have hpref_k : ∀ i : Fin n, i < k → lexEq v (P.bundle i) (Q.bundle i) :=
          fun i hi ↦ hpref i hi
        obtain ⟨P', hP', hsame, hlex_k, hmon⟩ :=
          factored_transform_step hv hτ hP hQ k hpref_k (htail k le_rfl)
        refine ⟨P', hP', ?_, ?_⟩
        · intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · have hik : i < k := hlt
            rw [hsame i hik]
            exact hpref i hlt
          · have hik : i = k := Fin.ext heq
            subst hik
            exact hlex_k
        · intro i hi
          have hki : k < i := hi
          exact (hmon i hki).trans (htail i (Nat.le_of_succ_le hi))
  obtain ⟨P, hP, hlex_all, _⟩ := hloop n le_rfl
  have hcard_eq : ∀ i : Fin n, (Q.bundle i).card = (P.bundle i).card := fun i ↦
    (lexEq_card hv.isPositiveCost (hlex_all i i.isLt)).symm
  have hcard_Q : (Finset.univ.biUnion Q.bundle).card = m := by
    rw [Finset.card_biUnion (fun x _ y _ hxy ↦ Q.pairwiseDisjoint hxy)]
    have hcard_P : (Finset.univ.biUnion P.bundle).card = m := by
      change P.allocatedGoods.card = m
      rw [BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.mp hP,
        Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_biUnion (fun x _ y _ hxy ↦ P.pairwiseDisjoint hxy)] at hcard_P
    calc ∑ i : Fin n, (Q.bundle i).card
        = ∑ i : Fin n, (P.bundle i).card := Finset.sum_congr rfl fun i _ ↦ hcard_eq i
      _ = m := hcard_P
  rw [BundleAllocation.isComplete_iff_allocatedGoods_eq_univ]
  exact Finset.eq_univ_of_card _ (by simpa [BundleAllocation.allocatedGoods] using hcard_Q)

/-- **Theorem `thm:ffd`** ([Coffman–Garey–Johnson 1987], `main.tex:479-482`):
For a factored cost function `v` and `0 < n`, FFD with threshold equal to the minimum makespan
`mms n hn v` always allocates all chores into `n` bins. -/
theorem factored_ffd_mms {n m : ℕ} (hn : 0 < n) {v : Fin m → ℝ} (hv : IsFactored v) :
    (ffdAlloc n hv.isPositiveCost.nonneg (mms_nonneg hn hv.isPositiveCost.nonneg)).IsComplete := by
  have hτ : 0 ≤ mms n hn v := mms_nonneg hn hv.isPositiveCost.nonneg
  obtain ⟨P₀, hP₀, hP₀_cost⟩ := (mms_le_iff hn v (mms n hn v)).mp le_rfl
  exact factored_ffv_complete_of_partition hv hτ hP₀ hP₀_cost
    (ffdAlloc_firstFitValid hv.isPositiveCost hτ le_rfl)

/-- **Reduction Lemma for Factored Instances** (`main.tex:486-490`):
For any threshold `τ > 0` and any factored cost function `v`, if `FFD(M, v, τ)` allocates all
chores into `n` bins and `(M, Q, v, τ)` is First Fit Valid, then `Q` contains all chores. -/
theorem factored_reduction_lemma {n m : ℕ} {v : Fin m → ℝ} (hv : IsFactored v)
    {τ : ℝ} (hτ : 0 < τ)
    (hFFD : (ffdAlloc n hv.isPositiveCost.nonneg hτ.le).IsComplete)
    {Q : BundleAllocation n m} (hQ : IsFirstFitValid Q v τ) :
    Q.IsComplete :=
  factored_ffv_complete_of_partition hv hτ.le hFFD
    (fun i ↦ ffdAlloc_cost_le hv.isPositiveCost.nonneg hτ.le i) hQ

/-- **Factored HFFD Theorem** (`main.tex:554-557`):
In an IDO chore allocation instance with factored cost functions, HFFD with every agent's threshold
equal to their `1`-out-of-`n` maximin share allocates all chores, giving every agent a bundle of
cost at most `mms n hn (W.weight i)`. -/
theorem factored_hffd_mms {n m : ℕ} (hn : 0 < n) (W : AdditiveValuation n m ℝ)
    (hfac : IsFactoredProfile W) (hIDO : IsIDO W) :
    let τ : Fin n → ℝ := fun i ↦ mms n hn (W.weight i)
    have hτ : ∀ i, 0 ≤ τ i := fun i ↦ mms_nonneg hn (hfac.agent i).isPositiveCost.nonneg
    (hffdAgentAlloc W τ hn hIDO hτ).IsComplete ∧
    ∀ i : Fin n, bundleCost (W.weight i) ((hffdAgentAlloc W τ hn hIDO hτ).bundle i) ≤ τ i := by
  intro τ hτ
  refine ⟨?_, fun i ↦ hffdAgentAlloc_cost_le W τ hn hIDO hτ i⟩
  rw [hffdAgentAlloc_isComplete_iff]
  have hpos : IsPositiveProfile W := isPositiveProfile_iff.mpr fun i ↦ (hfac.agent i).isPositiveCost
  set ω := hffdLastAgent W τ hn
  have hFFV : IsFirstFitValid (hffdBundleAlloc W τ hn hIDO hτ) (W.weight ω) (τ ω) :=
    hffd_firstFitValid W τ hn hpos hIDO hτ (hτ ω) le_rfl
  obtain ⟨P₀, hP₀, hP₀_cost⟩ := (mms_le_iff hn (W.weight ω) (τ ω)).mp le_rfl
  exact factored_ffv_complete_of_partition (hfac.agent ω) (hτ ω) hP₀ hP₀_cost hFFV

/-- **Non-IDO Exact MMS Existence for Factored Instances** (`main.tex:178, 554-557`):
Every chore allocation instance with factored cost functions (not necessarily IDO) admits a
complete exact `1`-MMS allocation. -/
theorem exists_mms_allocation_factored {n m : ℕ} (hn : 0 < n) (W : AdditiveValuation n m ℝ)
    (hfac : IsFactoredProfile W) :
    ∃ A : BundleAllocation n m,
      A.IsComplete ∧ ∀ i : Fin n, bundleCost (W.weight i) (A.bundle i) ≤ mms n hn (W.weight i) := by
  have hfac' : IsFactoredProfile (toIDO W) := isFactoredProfile_toIDO hfac
  have hIDO' : IsIDO (toIDO W) := isIDO_toIDO W
  obtain ⟨hcomp, hbound⟩ := factored_hffd_mms hn (toIDO W) hfac' hIDO'
  refine exists_alloc_of_ido W (fun i ↦ mms n hn (W.weight i)) _ hcomp fun i ↦ ?_
  simpa [mms_toIDO hn W i] using hbound i

end Papers.arxiv_2411_04391
