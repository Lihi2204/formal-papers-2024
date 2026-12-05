module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ramsey, "A Stackelberg Game based on
   the Secretary Problem: Optimal Response is History Dependent", arXiv:2409.04153 (v1),
   https://arxiv.org/abs/2409.04153. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04153.SecretaryBasics
import Mathlib.Data.Finset.Sort

/-!
# Combinatorial Permutation Model, Player 1 Optimality, and Equilibrium Inference

This module formalizes the general-`N` permutation probability laws, Player 1's dynamic-programming
threshold optimality, and Player 2's equilibrium observation and inference structure from
Sections 1, 2, and 3 of Ramsey (`arXiv:2409.04153v1`):

1. **General-`N` uniform rank laws on `Equiv.Perm (Fin N)`**: fiberwise uniformity of `absRank`
   (`1 / N`) and `relRank` (`1 / (i.val + 1)`), and exact conditional win probability
   `P(A_{i+1} = 1 ∣ R_{i+1} = 1) = (i.val + 1) / N`.
2. **General-`N` optimality of Player 1's threshold `p1Threshold` for `p1Value`**: identity
   `p1Value N n = p1OneStepReward N n` ($u_n = z_n$) for `1 ≤ n` and `p1Threshold N - 1 ≤ n`,
   stopping equivalence `p1Value N n ≤ n / N ↔ p1Threshold N ≤ n`, constant pre-threshold value
   `p1Value N n = p1Value N (p1Threshold N - 1)` for `n < p1Threshold N`, and optimal value
   `p1Value N 0 = p1OneStepReward N (p1Threshold N - 1)` ($u_0 = z_{n^\ast - 1}$) when
   `2 ≤ p1Threshold N` (in particular for `3 ≤ N`).
3. **General-`N` Stackelberg observation and inference on `Equiv.Perm (Fin N)`**: Player 1's
   equilibrium selection `p1Choice`, Player 2's observed sequence `p2Observed`, observed relative
   rank `p2ObsRelRank`, candidate indicator `isP2Candidate` (consistent with `p1Choice4` and
   `isP2Candidate4` at `N = 4`), pre-threshold exact visibility ($M(n) = n$, $S_n = R_n$),
   post-threshold deterministic inference of Player 1's earlier selection and $M(n) = n + 1$, and
   the rank-`≤ 2` dichotomy for post-threshold candidates (`relRank σ i ∈ {1, 2}`).

## Main declarations

* `Papers.arxiv_2409_04153.card_absRank_eq_mul`, `Papers.arxiv_2409_04153.prob_absRank_eq`
* `Papers.arxiv_2409_04153.card_relRank_eq_mul`, `Papers.arxiv_2409_04153.prob_relRank_eq`
* `Papers.arxiv_2409_04153.cond_prob_absRank_one_given_relRank_one`
* `Papers.arxiv_2409_04153.p1Value_eq_p1OneStepReward_of_ge`,
  `Papers.arxiv_2409_04153.p1Value_le_div_iff`,
  `Papers.arxiv_2409_04153.p1Value_eq_of_lt_p1Threshold`,
  `Papers.arxiv_2409_04153.p1Value_zero_eq_p1OneStepReward`
* `Papers.arxiv_2409_04153.p1Choice`, `Papers.arxiv_2409_04153.p2Observed`,
  `Papers.arxiv_2409_04153.p2ObsRelRank`, `Papers.arxiv_2409_04153.isP2Candidate`
* `Papers.arxiv_2409_04153.exists_p1Choice_lt_of_post_threshold_cand`,
  `Papers.arxiv_2409_04153.p2ObsRelRank_of_p1Choice_lt`,
  `Papers.arxiv_2409_04153.relRank_dichotomy_of_isP2Candidate`,
  `Papers.arxiv_2409_04153.relRank_le_two_of_post_threshold_cand`

## Source correspondence

* `\label{sec1}` (`sec_inc.tex`, lines 289–297): `p1Choice`, `p2Observed`, `p2ObsRelRank`,
  `isP2Candidate`, `getElem?_p2Observed_of_lt_p1Threshold`,
  `exists_p1Choice_lt_of_post_threshold_cand`.
* `\label{sec2}` (`sec_inc.tex`, lines 318–326): `card_absRank_eq_mul`, `prob_absRank_eq`,
  `card_relRank_eq_mul`, `prob_relRank_eq`, `cond_prob_absRank_one_given_relRank_one`.
* `\label{opt}`, `\label{tm5}` (`sec_inc.tex`, lines 336–341, 384–388):
  `p1Value_eq_p1OneStepReward_of_ge`, `p1Value_le_div_iff`, `p1Threshold_eq_iff_p1Value`,
  `p1Value_eq_of_lt_p1Threshold`, `p1Value_zero_eq_p1OneStepReward`.
* `\label{sec2}`, `\label{sec3}` (`sec_inc.tex`, lines 407–412, 497, 534–547):
  `p2ObsRelRank_eq_relRank_of_lt_p1Threshold`, `p2ObsRelRank_of_p1Choice_lt`,
  `relRank_dichotomy_of_isP2Candidate`, `relRank_le_two_of_post_threshold_cand`.

## Formalization Notes

* In Section 3 (`sec_inc.tex`, line 541), the text writes $S_n = R_{n+1} + 1$ when an object seen
  by Player 2 after $\mu_0$ is worse than Player 1's selected object. Omitting Player 1's better
  object reduces Player 2's count of superior predecessors by `1`, so the true relation is
  $S_n = R_{n+1} - 1$ ($R_{n+1} = S_n + 1$, matching $S_n = 1 \implies R_{n+1} \in \{1, 2\}$ in
  lines 412, 497, and 545); see `p2ObsRelRank_of_p1Choice_lt` and
  `p2ObsRelRank_ne_relRank_add_one_four`.
-/

@[expose] public section

namespace Papers.arxiv_2409_04153

open Finset

/-! ### Part 1: General-`N` uniform rank laws on `Equiv.Perm (Fin N)` -/

private theorem card_perm_apply_eq {N : ℕ} (i a b : Fin N) :
    (univ.filter (fun σ : Equiv.Perm (Fin N) ↦ σ i = a)).card =
      (univ.filter (fun σ : Equiv.Perm (Fin N) ↦ σ i = b)).card := by
  refine Finset.card_bij (fun σ _ ↦ σ.trans (Equiv.swap a b)) ?_ ?_ ?_
  · intro σ hσ; rw [mem_filter] at hσ ⊢; exact ⟨mem_univ _, by simp [hσ.2]⟩
  · exact fun _ _ _ _ h ↦ Equiv.ext fun x ↦
      (Equiv.swap a b).injective (by simpa using Equiv.congr_fun h x)
  · intro τ hτ; rw [mem_filter] at hτ
    exact ⟨τ.trans (Equiv.swap a b), mem_filter.mpr ⟨mem_univ _, by simp [hτ.2]⟩,
      Equiv.ext fun x ↦ by simp⟩

/-- Uniformity of absolute rank: for every arrival position `i : Fin N` and `1 ≤ r ≤ N`, the number
of permutations `σ : Equiv.Perm (Fin N)` with `absRank σ i = r` multiplied by `N` equals `N!`. -/
theorem card_absRank_eq_mul {N : ℕ} (i : Fin N) {r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N) :
    (univ.filter (fun σ : Equiv.Perm (Fin N) ↦ absRank σ i = r)).card * N =
      Fintype.card (Equiv.Perm (Fin N)) := by
  let a : Fin N := ⟨r - 1, by omega⟩
  have hfilter : univ.filter (fun σ : Equiv.Perm (Fin N) ↦ absRank σ i = r) =
      univ.filter (fun σ : Equiv.Perm (Fin N) ↦ σ i = a) := by
    ext σ; rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and, absRank_apply, Fin.ext_iff]
    change (σ i).val + 1 = r ↔ (σ i).val = r - 1; omega
  have hpart : (univ : Finset (Equiv.Perm (Fin N))).card =
      ∑ b ∈ (univ : Finset (Fin N)), (univ.filter (fun σ : Equiv.Perm (Fin N) ↦ σ i = b)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _)
  rw [hfilter, ← Finset.card_univ, hpart, sum_congr rfl (fun b _ ↦ card_perm_apply_eq i b a),
    sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Under a uniformly random permutation `σ : Equiv.Perm (Fin N)`, the marginal probability that
`absRank σ i = r` (`1 ≤ r ≤ N`) equals `1 / N`. -/
theorem prob_absRank_eq {N : ℕ} (i : Fin N) {r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N) :
    ((univ.filter (fun σ : Equiv.Perm (Fin N) ↦ absRank σ i = r)).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) = 1 / (N : ℝ) := by
  have hcard := congrArg (Nat.cast (R := ℝ)) (card_absRank_eq_mul i hr1 hrN); push_cast at hcard
  have hN0 : (N : ℝ) ≠ 0 := by have : 1 ≤ N := le_trans hr1 hrN; positivity
  have hperm0 : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≠ 0 := by
    have : 0 < Fintype.card (Equiv.Perm (Fin N)) := Fintype.card_pos; positivity
  rw [div_eq_div_iff hperm0 hN0]; linarith

private def prefixFinset {N : ℕ} (i : Fin N) : Finset (Fin N) := univ.filter (· ≤ i)

private theorem card_image_prefixFinset {N : ℕ} (i : Fin N) (σ : Equiv.Perm (Fin N)) :
    ((prefixFinset i).image σ).card = i.val + 1 := by
  rw [card_image_of_injective _ σ.injective]
  have hmap : (prefixFinset i).map ⟨Fin.val, Fin.val_injective⟩ = range (i.val + 1) := by
    ext m; simp only [prefixFinset, mem_map, mem_filter, mem_univ, true_and,
      Function.Embedding.coeFn_mk, mem_range, Fin.le_def]
    exact ⟨by rintro ⟨j, hji, rfl⟩; omega,
      fun hm ↦ ⟨⟨m, by have := i.isLt; omega⟩, by dsimp; omega, rfl⟩⟩
  rw [← card_map ⟨Fin.val, Fin.val_injective⟩, hmap, card_range]

private def nthVal {N n : ℕ} (s : Finset (Fin N)) (hs : s.card = n) (k : Fin n) : Fin N :=
  (s.orderIsoOfFin hs k).val

private theorem card_filter_lt_nthVal {N n : ℕ} (s : Finset (Fin N)) (hs : s.card = n)
    (k : Fin n) : (s.filter (fun x ↦ x < nthVal s hs k)).card = k.val := by
  let e := s.orderIsoOfFin hs
  have hbij : (univ.filter (fun m : Fin n ↦ m < k)).card =
      (s.filter (fun x ↦ x < nthVal s hs k)).card := by
    refine Finset.card_bij (fun m _ ↦ (e m).val) ?_ (fun _ _ _ _ h ↦ e.injective (Subtype.ext h)) ?_
    · intro m hm; rw [mem_filter] at hm ⊢
      exact ⟨(e m).prop, Subtype.coe_lt_coe.mpr ((e.lt_iff_lt).mpr hm.2)⟩
    · intro x hx; rw [mem_filter] at hx
      refine ⟨e.symm ⟨x, hx.1⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
      rw [← e.lt_iff_lt, e.apply_symm_apply]; exact Subtype.coe_lt_coe.mp hx.2
  have hmap : (univ.filter (fun m : Fin n ↦ m < k)).map ⟨Fin.val, Fin.val_injective⟩ =
      range k.val := by
    ext m; simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk,
      mem_range, Fin.lt_def]
    exact ⟨by rintro ⟨j, hj, rfl⟩; exact hj,
      fun hm ↦ ⟨⟨m, by have := k.isLt; omega⟩, by dsimp; exact hm, rfl⟩⟩
  rw [← hbij, ← card_map ⟨Fin.val, Fin.val_injective⟩, hmap, card_range]

private theorem relRank_eq_iff_nthVal {N : ℕ} (i : Fin N) (σ : Equiv.Perm (Fin N))
    (k : Fin (i.val + 1)) : relRank σ i = k.val + 1 ↔
      σ i = nthVal ((prefixFinset i).image σ) (card_image_prefixFinset i σ) k := by
  let s := (prefixFinset i).image σ; let hs := card_image_prefixFinset i σ
  have hmem : σ i ∈ s := mem_image_of_mem σ (by simp [prefixFinset])
  have hfilt : (s.filter (fun x ↦ x < σ i)).card =
      (univ.filter (fun j : Fin N ↦ j < i ∧ σ j < σ i)).card := by
    rw [filter_image, card_image_of_injective _ σ.injective]; congr 1; ext j
    simp only [prefixFinset, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨hji, hlt⟩ ↦ ⟨lt_of_le_of_ne hji (fun h ↦ by subst h; exact lt_irrefl _ hlt), hlt⟩,
      fun ⟨hji, hlt⟩ ↦ ⟨le_of_lt hji, hlt⟩⟩
  rw [relRank_apply, ← hfilt]
  refine ⟨fun hcard ↦ ?_, fun hv ↦ by rw [hv, card_filter_lt_nthVal]; omega⟩
  let k' : Fin (i.val + 1) := (s.orderIsoOfFin hs).symm ⟨σ i, hmem⟩
  have hv : σ i = nthVal s hs k' := by simp [nthVal, k']
  have hc' : (s.filter (fun x ↦ x < σ i)).card = k'.val := by
    rw [hv]; exact card_filter_lt_nthVal s hs k'
  rw [hv, show k' = k from Fin.ext (by omega)]

private theorem image_swap_of_mem {N : ℕ} (s : Finset (Fin N)) {u w : Fin N}
    (hu : u ∈ s) (hw : u ∈ s → w ∈ s) : s.image (Equiv.swap u w) = s := by
  have hw' := hw hu; ext x; simp only [mem_image]
  refine ⟨?_, fun hx ↦ ⟨Equiv.swap u w x, ?_, Equiv.swap_apply_self u w x⟩⟩
  · rintro ⟨y, hy, rfl⟩
    by_cases hyu : y = u
    · subst hyu; simpa using hw'
    · by_cases hyw : y = w
      · subst hyw; simpa using hu
      · rwa [Equiv.swap_apply_of_ne_of_ne hyu hyw]
  · by_cases hxu : x = u
    · subst hxu; simpa using hw'
    · by_cases hxw : x = w
      · subst hxw; simpa using hu
      · rwa [Equiv.swap_apply_of_ne_of_ne hxu hxw]

private def swapRelRankPerm {N : ℕ} (i : Fin N) (a b : Fin (i.val + 1))
    (σ : Equiv.Perm (Fin N)) : Equiv.Perm (Fin N) :=
  σ.trans (Equiv.swap (nthVal ((prefixFinset i).image σ) (card_image_prefixFinset i σ) a)
    (nthVal ((prefixFinset i).image σ) (card_image_prefixFinset i σ) b))

private theorem image_prefixFinset_swapRelRankPerm {N : ℕ} (i : Fin N) (a b : Fin (i.val + 1))
    (σ : Equiv.Perm (Fin N)) :
    (prefixFinset i).image (swapRelRankPerm i a b σ) = (prefixFinset i).image σ := by
  have himg : (prefixFinset i).image (swapRelRankPerm i a b σ) = ((prefixFinset i).image σ).image
      (Equiv.swap (nthVal _ (card_image_prefixFinset i σ) a)
        (nthVal _ (card_image_prefixFinset i σ) b)) := by ext x; simp [swapRelRankPerm, mem_image]
  rw [himg]
  exact image_swap_of_mem _ (((prefixFinset i).image σ).orderIsoOfFin _ a).prop
    (fun _ ↦ (((prefixFinset i).image σ).orderIsoOfFin _ b).prop)

private theorem nthVal_congr {N n : ℕ} {s₁ s₂ : Finset (Fin N)} (h : s₁ = s₂)
    (hs₁ : s₁.card = n) (hs₂ : s₂.card = n) (k : Fin n) :
    nthVal s₁ hs₁ k = nthVal s₂ hs₂ k := by subst h; rfl

private theorem swapRelRankPerm_involutive {N : ℕ} (i : Fin N) (a b : Fin (i.val + 1))
    (σ : Equiv.Perm (Fin N)) : swapRelRankPerm i a b (swapRelRankPerm i a b σ) = σ := by
  let τ := swapRelRankPerm i a b σ
  have hset := image_prefixFinset_swapRelRankPerm i a b σ
  have ha := nthVal_congr hset (card_image_prefixFinset i τ) (card_image_prefixFinset i σ) a
  have hb := nthVal_congr hset (card_image_prefixFinset i τ) (card_image_prefixFinset i σ) b
  refine Equiv.ext fun x ↦ ?_
  change Equiv.swap (nthVal ((prefixFinset i).image τ) (card_image_prefixFinset i τ) a)
    (nthVal ((prefixFinset i).image τ) (card_image_prefixFinset i τ) b) (τ x) = σ x
  rw [ha, hb]; simp [τ, swapRelRankPerm]

private theorem card_relRank_fiber_eq {N : ℕ} (i : Fin N) (a b : Fin (i.val + 1)) :
    (univ.filter (fun σ : Equiv.Perm (Fin N) ↦ relRank σ i = a.val + 1)).card =
      (univ.filter (fun σ : Equiv.Perm (Fin N) ↦ relRank σ i = b.val + 1)).card := by
  refine Finset.card_bij (fun σ _ ↦ swapRelRankPerm i a b σ) ?_ ?_ ?_
  · intro σ hσ; rw [mem_filter] at hσ ⊢; refine ⟨mem_univ _, ?_⟩
    rw [relRank_eq_iff_nthVal,
      nthVal_congr (image_prefixFinset_swapRelRankPerm i a b σ) _ (card_image_prefixFinset i σ) b]
    dsimp [swapRelRankPerm]; rw [(relRank_eq_iff_nthVal i σ a).mp hσ.2, Equiv.swap_apply_left]
  · intro σ₁ _ σ₂ _ h; have := congrArg (swapRelRankPerm i a b) h
    rwa [swapRelRankPerm_involutive, swapRelRankPerm_involutive] at this
  · intro τ hτ; rw [mem_filter] at hτ
    refine ⟨swapRelRankPerm i a b τ, mem_filter.mpr ⟨mem_univ _, ?_⟩,
      swapRelRankPerm_involutive i a b τ⟩
    rw [relRank_eq_iff_nthVal,
      nthVal_congr (image_prefixFinset_swapRelRankPerm i a b τ) _ (card_image_prefixFinset i τ) a]
    dsimp [swapRelRankPerm]; rw [(relRank_eq_iff_nthVal i τ b).mp hτ.2, Equiv.swap_apply_right]

/-- Uniformity of relative rank: for every arrival position `i : Fin N` and `1 ≤ r ≤ i.val + 1`,
the number of permutations `σ : Equiv.Perm (Fin N)` with `relRank σ i = r` multiplied by
`i.val + 1` equals `N!`. -/
theorem card_relRank_eq_mul {N : ℕ} (i : Fin N) {r : ℕ} (hr1 : 1 ≤ r) (hri : r ≤ i.val + 1) :
    (univ.filter (fun σ : Equiv.Perm (Fin N) ↦ relRank σ i = r)).card * (i.val + 1) =
      Fintype.card (Equiv.Perm (Fin N)) := by
  let a : Fin (i.val + 1) := ⟨r - 1, by omega⟩
  let rankFin : Equiv.Perm (Fin N) → Fin (i.val + 1) := fun σ ↦
    ⟨relRank σ i - 1, by have := one_le_relRank σ i; have := relRank_le_val_add_one σ i; omega⟩
  have hfib : ∀ k : Fin (i.val + 1), univ.filter (fun σ ↦ rankFin σ = k) =
      univ.filter (fun σ : Equiv.Perm (Fin N) ↦ relRank σ i = k.val + 1) := by
    intro k; ext σ; simp only [mem_filter, mem_univ, true_and, Fin.ext_iff, rankFin]
    have := one_le_relRank σ i; omega
  have hpart : (univ : Finset (Equiv.Perm (Fin N))).card =
      ∑ k ∈ (univ : Finset (Fin (i.val + 1))), (univ.filter (fun σ ↦ rankFin σ = k)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _)
  have hconst : (∑ k ∈ (univ : Finset (Fin (i.val + 1))),
      (univ.filter (fun σ ↦ rankFin σ = k)).card) = ∑ _k ∈ (univ : Finset (Fin (i.val + 1))),
        (univ.filter (fun σ : Equiv.Perm (Fin N) ↦ relRank σ i = a.val + 1)).card :=
    sum_congr rfl (fun k _ ↦ by rw [hfib k]; exact card_relRank_fiber_eq i k a)
  rw [show r = a.val + 1 by dsimp [a]; omega, ← Finset.card_univ, hpart, hconst, sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Under a uniformly random permutation `σ : Equiv.Perm (Fin N)`, the marginal probability that
`relRank σ i = r` (`1 ≤ r ≤ i.val + 1`) equals `1 / (i.val + 1)`. -/
theorem prob_relRank_eq {N : ℕ} (i : Fin N) {r : ℕ} (hr1 : 1 ≤ r) (hri : r ≤ i.val + 1) :
    ((univ.filter (fun σ : Equiv.Perm (Fin N) ↦ relRank σ i = r)).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) = 1 / ((i.val + 1 : ℕ) : ℝ) := by
  have hcard := congrArg (Nat.cast (R := ℝ)) (card_relRank_eq_mul i hr1 hri); push_cast at hcard
  have hi0 : ((i.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hperm0 : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≠ 0 := by
    have : 0 < Fintype.card (Equiv.Perm (Fin N)) := Fintype.card_pos; positivity
  rw [div_eq_div_iff hperm0 hi0]; push_cast; linarith

/-- Exact conditional win probability on `Equiv.Perm (Fin N)`: given `relRank σ i = 1` at 0-indexed
position `i : Fin N`, the conditional probability that `absRank σ i = 1` is `(i.val + 1) / N`. -/
theorem cond_prob_absRank_one_given_relRank_one {N : ℕ} (i : Fin N) :
    ((univ.filter (fun σ : Equiv.Perm (Fin N) ↦ absRank σ i = 1 ∧ relRank σ i = 1)).card : ℝ) /
      ((univ.filter (fun σ : Equiv.Perm (Fin N) ↦ relRank σ i = 1)).card : ℝ) =
      ((i.val + 1 : ℕ) : ℝ) / (N : ℝ) := by
  have hN1 : 1 ≤ N := by have := i.isLt; omega
  have hconj : univ.filter (fun σ : Equiv.Perm (Fin N) ↦ absRank σ i = 1 ∧ relRank σ i = 1) =
      univ.filter (fun σ : Equiv.Perm (Fin N) ↦ absRank σ i = 1) := by
    ext σ; simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
    exact relRank_eq_one_of_absRank_eq_one σ i
  rw [hconj]
  have habs := congrArg (Nat.cast (R := ℝ)) (card_absRank_eq_mul i le_rfl hN1)
  have hrel := congrArg (Nat.cast (R := ℝ))
    (card_relRank_eq_mul i le_rfl (Nat.le_add_left 1 i.val))
  push_cast at habs hrel
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
    have : 0 < Fintype.card (Equiv.Perm (Fin N)) := Fintype.card_pos; positivity
  have hrel0 : ((univ.filter (fun σ : Equiv.Perm (Fin N) ↦ relRank σ i = 1)).card : ℝ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hrel; linarith
  rw [div_eq_div_iff hrel0 hN0]; push_cast; linarith

/-! ### Part 2: General-`N` optimality of Player 1's threshold `p1Threshold` for `p1Value` -/

/-- Player 1's dynamic-programming value sequence `p1Value N` is antitone: for `n ≤ m`,
`p1Value N m ≤ p1Value N n`. -/
theorem p1Value_anti (N : ℕ) {n m : ℕ} (hnm : n ≤ m) : p1Value N m ≤ p1Value N n := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (p1Value_succ_le N k).trans ih

/-- For `1 ≤ n` and `p1Threshold N - 1 ≤ n`, Player 1's dynamic-programming value `p1Value N n`
equals the one-step look-ahead expected reward `p1OneStepReward N n` ($u_n = z_n$). -/
theorem p1Value_eq_p1OneStepReward_of_ge {N n : ℕ} (hn1 : 1 ≤ n) (hn : p1Threshold N - 1 ≤ n) :
    p1Value N n = p1OneStepReward N n := by
  induction hd : N - n generalizing n with
  | zero =>
    have hle : N ≤ n := by omega
    rw [p1Value_of_le hle, p1OneStepReward_def, harmTail_eq_zero_of_le hle, mul_zero]
  | succ d ih =>
    have hnN : n < N := by omega
    have hN_pos : 0 < N := by omega
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1_0 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hnext : p1Value N (n + 1) = p1OneStepReward N (n + 1) :=
      ih (by omega) (by omega) (by omega)
    have htail := harmTail_le_one_of_le (by omega : p1Threshold N ≤ n + 1)
      (harmTail_p1Threshold_le_one N)
    have hosla : p1OneStepReward N (n + 1) ≤ ((n : ℝ) + 1) / (N : ℝ) := by
      simpa using (p1OneStepReward_le_iff_harmTail_le_one (N := N) (n := n + 1)
        (by omega) hN_pos).mpr htail
    rw [p1Value_of_lt hnN, hnext, max_eq_left hosla, p1OneStepReward_def, p1OneStepReward_def]
    have hdiff := harmTail_sub_succ hn1 hnN
    rw [show harmTail N n = 1 / (n : ℝ) + harmTail N (n + 1) by linarith]
    push_cast; field_simp [hN0, hn0, hn1_0]

/-- Equivalence of Player 1's dynamic-programming stopping rule and threshold rule: for
`1 ≤ n ≤ N`, `p1Value N n ≤ n / N ↔ p1Threshold N ≤ n`. -/
theorem p1Value_le_div_iff {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    p1Value N n ≤ (n : ℝ) / (N : ℝ) ↔ p1Threshold N ≤ n := by
  have hN_pos : 0 < N := by omega
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
  · by_contra hlt
    let m : ℕ := p1Threshold N - 1
    have hnm : n ≤ m := by omega
    have hm1 : 1 ≤ m := le_trans hn1 hnm
    have htail_gt : 1 < harmTail N m := one_lt_harmTail_of_lt_p1Threshold hm1 (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) / (N : ℝ) := by positivity
    have hgt_m : (m : ℝ) / (N : ℝ) < p1Value N m := by
      rw [p1Value_eq_p1OneStepReward_of_ge hm1 le_rfl, p1OneStepReward_def]; nlinarith
    have hdiv_le : (n : ℝ) / (N : ℝ) ≤ (m : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hnm) (by positivity)
    linarith [p1Value_anti N hnm]
  · rw [p1Value_eq_p1OneStepReward_of_ge hn1 (by omega),
      p1OneStepReward_le_iff_harmTail_le_one hn1 hN_pos]
    exact harmTail_le_one_of_le hge (harmTail_p1Threshold_le_one N)

/-- Dynamic-programming characterization of Player 1's optimal threshold: for `1 ≤ m ≤ N`,
`p1Threshold N = m` if and only if `m` is the smallest integer in `{1, ..., N}` satisfying
`p1Value N m ≤ m / N`. -/
theorem p1Threshold_eq_iff_p1Value {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    p1Threshold N = m ↔ p1Value N m ≤ (m : ℝ) / (N : ℝ) ∧
      ∀ n, 1 ≤ n → n < m → (n : ℝ) / (N : ℝ) < p1Value N n := by
  refine ⟨?_, fun ⟨hle, hgt⟩ ↦ ?_⟩
  · rintro rfl; refine ⟨(p1Value_le_div_iff hm1 hmN).mpr le_rfl, fun n hn1 hnm ↦ ?_⟩
    exact not_le.mp (mt (p1Value_le_div_iff hn1 (by omega)).mp (by omega))
  · have hge : p1Threshold N ≤ m := (p1Value_le_div_iff hm1 hmN).mp hle
    have h1 : 1 ≤ p1Threshold N := one_le_p1Threshold (by omega)
    by_contra hne
    linarith [hgt (p1Threshold N) h1 (lt_of_le_of_ne hge hne),
      (p1Value_le_div_iff h1 (p1Threshold_le N)).mpr le_rfl]

/-- Before the optimal threshold (`n < p1Threshold N`), Player 1 always rejects and the value
sequence is constant: `p1Value N n = p1Value N (p1Threshold N - 1)` ($u_n = u_{n^\ast - 1}$). -/
theorem p1Value_eq_of_lt_p1Threshold {N n : ℕ} (hn : n < p1Threshold N) :
    p1Value N n = p1Value N (p1Threshold N - 1) := by
  have hpN : p1Threshold N ≤ N := p1Threshold_le N
  have hstep : ∀ k, k < p1Threshold N - 1 → p1Value N k = p1Value N (k + 1) := by
    intro k hk
    have hgt : ((k + 1 : ℕ) : ℝ) / (N : ℝ) < p1Value N (k + 1) :=
      not_le.mp (mt (p1Value_le_div_iff (by omega) (by omega)).mp (by omega))
    rw [p1Value_of_lt (by omega), max_eq_right (le_of_lt (by simpa using hgt))]
    have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk0]; ring
  induction hd : p1Threshold N - 1 - n generalizing n with
  | zero => rw [show n = p1Threshold N - 1 by omega]
  | succ d ih => rw [hstep n (by omega)]; exact ih (by omega) (by omega)

/-- For every `N ≥ 3`, Player 1's optimal threshold satisfies `2 ≤ p1Threshold N`. -/
theorem two_le_p1Threshold_of_three_le {N : ℕ} (hN : 3 ≤ N) : 2 ≤ p1Threshold N := by
  have h1 : 1 ≤ p1Threshold N := one_le_p1Threshold (by omega)
  by_contra hlt
  have hle1 : harmTail N 1 ≤ 1 := by
    simpa [show p1Threshold N = 1 by omega] using harmTail_p1Threshold_le_one N
  have hanti : harmTail 3 1 ≤ harmTail N 1 := by
    rw [harmTail_def, harmTail_def]
    refine sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by rw [mem_Icc] at hk ⊢; omega) ?_
    intro k hk _; rw [mem_Icc] at hk
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    positivity
  have h3 : harmTail 3 1 = 3 / 2 := by
    rw [harmTail_def, show Icc 2 3 = {2, 3} by decide]; norm_num
  linarith

/-- Whenever `2 ≤ p1Threshold N` (in particular for `3 ≤ N` via `two_le_p1Threshold_of_three_le`),
Player 1's optimal ex-ante win probability satisfies
`p1Value N 0 = p1OneStepReward N (p1Threshold N - 1)` ($u_0 = z_{n^\ast - 1}$). -/
theorem p1Value_zero_eq_p1OneStepReward {N : ℕ} (h : 2 ≤ p1Threshold N) :
    p1Value N 0 = p1OneStepReward N (p1Threshold N - 1) := by
  rw [p1Value_eq_of_lt_p1Threshold (by omega),
    p1Value_eq_p1OneStepReward_of_ge (by omega) le_rfl]

/-! ### Part 3: General-`N` Stackelberg observation and inference on `Equiv.Perm (Fin N)` -/

/-- Player 1's equilibrium selection on `σ : Equiv.Perm (Fin N)`: the earliest 0-indexed arrival
position `i : Fin N` with `p1Threshold N ≤ i.val + 1` and `relRank σ i = 1`, or `none` if none
occurs. -/
def p1Choice {N : ℕ} (σ : Equiv.Perm (Fin N)) : Option (Fin N) :=
  (List.finRange N).find? (fun i ↦ decide (p1Threshold N ≤ i.val + 1 ∧ relRank σ i = 1))

/-- Definitional unfolding of `p1Choice`. -/
theorem p1Choice_def {N : ℕ} (σ : Equiv.Perm (Fin N)) : p1Choice σ =
    (List.finRange N).find? (fun i ↦ decide (p1Threshold N ≤ i.val + 1 ∧ relRank σ i = 1)) := rfl

private theorem finRange_find?_eq_some_iff {N : ℕ} (p : Fin N → Bool) (i : Fin N) :
    (List.finRange N).find? p = some i ↔ p i = true ∧ ∀ j : Fin N, j < i → p j = false := by
  have hfwd : ∀ k : Fin N, (List.finRange N).find? p = some k →
      p k = true ∧ ∀ j : Fin N, j < k → p j = false := by
    intro k hk
    rcases List.find?_eq_some_iff_append.mp hk with ⟨hpk, xs, ys, hlist, hnot⟩
    have hxs_lt : xs.length < N := by
      have := congrArg List.length hlist
      simp only [List.length_finRange, List.length_append, List.length_cons] at this; omega
    have hxs_eq : xs.length = k.val := by
      have h1 : (List.finRange N)[xs.length]'(by simp [hxs_lt]) = ⟨xs.length, hxs_lt⟩ := by simp
      have h2 : (List.finRange N)[xs.length]'(by simp [hxs_lt]) = k := by simp [hlist]
      exact congrArg Fin.val (h1.symm.trans h2)
    refine ⟨hpk, fun j hj ↦ ?_⟩
    have hj_xs : j.val < xs.length := by rw [hxs_eq]; exact hj
    have happ : ((xs ++ k :: ys)[j.val]?).getD j = (xs[j.val]?).getD j := by
      rw [List.getElem?_append_left hj_xs]
    rw [← hlist, List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem hj_xs,
      Option.getD_some, Option.getD_some] at happ
    have hj_mem : j ∈ xs := by
      rw [show j = xs[j.val]'hj_xs by simpa using happ]; exact List.getElem_mem _
    simpa using hnot j hj_mem
  refine ⟨hfwd i, fun ⟨hpi, hlt⟩ ↦ ?_⟩
  cases hfind : (List.finRange N).find? p with
  | none => exact absurd hpi (List.find?_eq_none.mp hfind i (List.mem_finRange i))
  | some k =>
    rcases hfwd k hfind with ⟨hpk, hltk⟩
    rcases lt_trichotomy i k with hik | rfl | hki
    · rw [hltk i hik] at hpi; cases hpi
    · rfl
    · rw [hlt k hki] at hpk; cases hpk

/-- Exact characterization of Player 1 selecting `i`: `p1Choice σ = some i` iff `i` arrives at or
after `p1Threshold N`, has relative rank `1`, and no earlier post-threshold arrival has relative
rank `1`. -/
theorem p1Choice_eq_some_iff {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    p1Choice σ = some i ↔ p1Threshold N ≤ i.val + 1 ∧ relRank σ i = 1 ∧
      ∀ j : Fin N, j < i → p1Threshold N ≤ j.val + 1 → relRank σ j ≠ 1 := by
  rw [p1Choice_def, finRange_find?_eq_some_iff]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_and]; tauto

/-- Player 1 selects no object (`p1Choice σ = none`, $\mu_0 = N + 1$) iff no arrival at or after
`p1Threshold N` has relative rank `1`. -/
theorem p1Choice_eq_none_iff {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    p1Choice σ = none ↔ ∀ i : Fin N, p1Threshold N ≤ i.val + 1 → relRank σ i ≠ 1 := by
  rw [p1Choice_def, List.find?_eq_none]
  simp only [List.mem_finRange, true_implies, decide_eq_true_eq, not_and]

/-- Consistency with Section 2: for `N = 4`, `p1Choice` coincides with `p1Choice4`. -/
@[simp]
theorem p1Choice_eq_p1Choice4 (σ : Equiv.Perm (Fin 4)) : p1Choice σ = p1Choice4 σ := by
  rw [p1Choice_def, p1Choice4_def, p1Threshold_four,
    show List.finRange 4 = [(0 : Fin 4), 1, 2, 3] by decide]
  rfl

/-- Player 2's observed arrival sequence under `σ : Equiv.Perm (Fin N)`, omitting the single
position (if any) selected by Player 1. -/
def p2Observed {N : ℕ} (σ : Equiv.Perm (Fin N)) : List (Fin N) :=
  (List.finRange N).filter (fun i ↦ decide (p1Choice σ ≠ some i))

/-- Definitional unfolding of `p2Observed`. -/
theorem p2Observed_def {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    p2Observed σ = (List.finRange N).filter (fun i ↦ decide (p1Choice σ ≠ some i)) := rfl

@[simp]
theorem mem_p2Observed_iff {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    i ∈ p2Observed σ ↔ p1Choice σ ≠ some i := by simp [p2Observed_def, List.mem_finRange]

/-- Player 2's observed 1-indexed relative rank $S$ of the object at arrival position `i : Fin N`
among the objects seen by Player 2 up to position `i`. -/
def p2ObsRelRank {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) : ℕ :=
  1 + (univ.filter (fun j : Fin N ↦ j < i ∧ p1Choice σ ≠ some j ∧ σ j < σ i)).card

/-- Definitional unfolding of `p2ObsRelRank`. -/
theorem p2ObsRelRank_def {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) : p2ObsRelRank σ i =
    1 + (univ.filter (fun j : Fin N ↦ j < i ∧ p1Choice σ ≠ some j ∧ σ j < σ i)).card := rfl

@[simp, grind =]
theorem p2ObsRelRank_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) : p2ObsRelRank σ i =
    1 + (univ.filter (fun j : Fin N ↦ j < i ∧ p1Choice σ ≠ some j ∧ σ j < σ i)).card := rfl

/-- Player 2's observed relative rank is always at least `1`. -/
theorem one_le_p2ObsRelRank {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    1 ≤ p2ObsRelRank σ i := Nat.le_add_right 1 _

/-- Position `i` has observed relative rank `1` iff `i` is better than every earlier object not
selected by Player 1. -/
theorem p2ObsRelRank_eq_one_iff {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    p2ObsRelRank σ i = 1 ↔ ∀ j : Fin N, j < i → p1Choice σ ≠ some j → σ i < σ j := by
  rw [p2ObsRelRank_apply, Nat.add_eq_left, card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h j hji hp1 ↦ ?_, fun h j _ ⟨hji, hp1, hlt⟩ ↦ lt_asymm (h j hji hp1) hlt⟩
  have hnot : ¬ (σ j < σ i) := fun hlt ↦ h (mem_univ j) ⟨hji, hp1, hlt⟩
  exact lt_of_le_of_ne (not_lt.mp hnot) (σ.injective.ne (ne_of_lt hji)).symm

/-- Boolean indicator of whether arrival `i : Fin N` is observed by Player 2 as a candidate. -/
def isP2Candidate {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) : Bool :=
  decide (p1Choice σ ≠ some i ∧ p2ObsRelRank σ i = 1)

/-- Definitional unfolding of `isP2Candidate`. -/
theorem isP2Candidate_def {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    isP2Candidate σ i = decide (p1Choice σ ≠ some i ∧ p2ObsRelRank σ i = 1) := rfl

@[simp]
theorem isP2Candidate_eq_true_iff {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    isP2Candidate σ i = true ↔ p1Choice σ ≠ some i ∧ p2ObsRelRank σ i = 1 := by
  simp [isP2Candidate_def]

/-- Consistency with Section 2: for `N = 4`, `isP2Candidate` coincides with `isP2Candidate4`. -/
@[simp]
theorem isP2Candidate_eq_isP2Candidate4 (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    isP2Candidate σ i = isP2Candidate4 σ i := by
  rw [Bool.eq_iff_iff, isP2Candidate_eq_true_iff, isP2Candidate4_def, decide_eq_true_eq,
    p2ObsRelRank_eq_one_iff, p1Choice_eq_p1Choice4]

private theorem p2Observed_eq_of_p1Choice_eq_some {N : ℕ} {σ : Equiv.Perm (Fin N)} {i₀ : Fin N}
    (h : p1Choice σ = some i₀) :
    p2Observed σ = (List.finRange N).take i₀.val ++ (List.finRange N).drop (i₀.val + 1) := by
  let l := List.finRange N; let p : Fin N → Bool := fun i ↦ decide (some i₀ ≠ some i)
  have hsplit : l = l.take i₀.val ++ i₀ :: l.drop (i₀.val + 1) := by
    have htd := (List.take_append_drop i₀.val l).symm
    have hdrop := List.drop_eq_getElem_cons (by simp [l] : i₀.val < l.length)
    rw [show l[i₀.val]'(by simp [l]) = i₀ by simp [l]] at hdrop; rwa [hdrop] at htd
  have htake : (l.take i₀.val).filter p = l.take i₀.val := by
    rw [List.filter_eq_self]; intro x hx
    rcases List.mem_take_iff_getElem.mp hx with ⟨k, hk, rfl⟩
    have hk_lt : k < i₀.val := Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _)
    have hval : (l[k]'(Nat.lt_of_lt_of_le hk (Nat.min_le_right _ _))).val = k := by simp [l]
    simp only [p, decide_eq_true_eq, ne_eq, Option.some.injEq]
    intro heq; rw [← heq] at hval; omega
  have hdrop : (l.drop (i₀.val + 1)).filter p = l.drop (i₀.val + 1) := by
    rw [List.filter_eq_self]; intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
    have hval : ((l.drop (i₀.val + 1))[k]).val = i₀.val + 1 + k := by simp [l]
    simp only [p, decide_eq_true_eq, ne_eq, Option.some.injEq]
    intro heq; rw [← heq] at hval; omega
  rw [p2Observed_def, h]; change l.filter p = l.take i₀.val ++ l.drop (i₀.val + 1)
  conv_lhs => rw [hsplit]
  rw [List.filter_append, List.filter_cons_of_neg (by simp [p]), htake, hdrop]

private theorem getElem?_p2Observed_of_eq_none {N : ℕ} {σ : Equiv.Perm (Fin N)}
    (h : p1Choice σ = none) (k : ℕ) :
    (p2Observed σ)[k]? = if hk : k < N then some ⟨k, hk⟩ else none := by
  rw [show p2Observed σ = List.finRange N by simp [p2Observed_def, h]]; split_ifs with hk
  · rw [List.getElem?_eq_getElem (by simp [hk])]; simp
  · exact List.getElem?_eq_none (by simp; omega)

private theorem getElem?_p2Observed_of_eq_some_lt {N : ℕ} {σ : Equiv.Perm (Fin N)} {i₀ : Fin N}
    (h : p1Choice σ = some i₀) {k : ℕ} (hk : k < i₀.val) :
    (p2Observed σ)[k]? = some ⟨k, lt_trans hk i₀.isLt⟩ := by
  rw [p2Observed_eq_of_p1Choice_eq_some h]
  have hlen : k < ((List.finRange N).take i₀.val).length := by simp [le_of_lt i₀.isLt, hk]
  rw [List.getElem?_append_left hlen, List.getElem?_eq_getElem hlen]; simp

private theorem getElem?_p2Observed_of_eq_some_ge {N : ℕ} {σ : Equiv.Perm (Fin N)} {i₀ : Fin N}
    (h : p1Choice σ = some i₀) {k : ℕ} (hk : i₀.val ≤ k) :
    (p2Observed σ)[k]? = if hkN : k + 1 < N then some ⟨k + 1, hkN⟩ else none := by
  rw [p2Observed_eq_of_p1Choice_eq_some h]
  have hlen_take : ((List.finRange N).take i₀.val).length = i₀.val := by simp [le_of_lt i₀.isLt]
  rw [List.getElem?_append_right (by omega), hlen_take]; split_ifs with hkN
  · have hlen_drop : k - i₀.val < ((List.finRange N).drop (i₀.val + 1)).length := by simp; omega
    rw [List.getElem?_eq_getElem hlen_drop]
    simp only [List.getElem_drop, List.getElem_finRange, Option.some.injEq]; ext; simp; omega
  · exact List.getElem?_eq_none (by simp; omega)

/-- Before `p1Threshold N` (`i.val + 1 < p1Threshold N`), Player 1 never selects `i` (nor any
`j ≤ i`). -/
theorem p1Choice_ne_some_of_lt_p1Threshold {N : ℕ} (σ : Equiv.Perm (Fin N)) {i : Fin N}
    (hi : i.val + 1 < p1Threshold N) : p1Choice σ ≠ some i := by
  intro heq; have := ((p1Choice_eq_some_iff σ i).mp heq).1; omega

/-- Whenever Player 1 selects no object strictly before `i` ($n < \mu_0$), Player 2's observed
relative rank equals the true relative rank: `p2ObsRelRank σ i = relRank σ i`. -/
theorem p2ObsRelRank_eq_relRank_of_forall_lt {N : ℕ} (σ : Equiv.Perm (Fin N)) {i : Fin N}
    (h : ∀ j : Fin N, j < i → p1Choice σ ≠ some j) : p2ObsRelRank σ i = relRank σ i := by
  rw [p2ObsRelRank_apply, relRank_apply]; congr 2; ext j
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨hji, _, hlt⟩ ↦ ⟨hji, hlt⟩, fun ⟨hji, hlt⟩ ↦ ⟨hji, h j hji, hlt⟩⟩

/-- Pre-threshold exact rank visibility: for `i.val + 1 < p1Threshold N`,
`p2ObsRelRank σ i = relRank σ i`. -/
theorem p2ObsRelRank_eq_relRank_of_lt_p1Threshold {N : ℕ} (σ : Equiv.Perm (Fin N)) {i : Fin N}
    (hi : i.val + 1 < p1Threshold N) : p2ObsRelRank σ i = relRank σ i :=
  p2ObsRelRank_eq_relRank_of_forall_lt σ fun j hji ↦
    p1Choice_ne_some_of_lt_p1Threshold σ (by change j.val < i.val at hji; omega)

/-- Pre-threshold exact arrival-index visibility: for `i.val + 1 < p1Threshold N`, `i` appears at
0-indexed position `i.val` in `p2Observed σ` ($M(n) = n$). -/
theorem getElem?_p2Observed_of_lt_p1Threshold {N : ℕ} (σ : Equiv.Perm (Fin N)) {i : Fin N}
    (hi : i.val + 1 < p1Threshold N) : (p2Observed σ)[i.val]? = some i := by
  cases hp1 : p1Choice σ with
  | none => simp [getElem?_p2Observed_of_eq_none hp1, i.isLt]
  | some i₀ =>
    exact getElem?_p2Observed_of_eq_some_lt hp1
      (by have := ((p1Choice_eq_some_iff σ i₀).mp hp1).1; omega)

/-- Pre-threshold candidate equivalence: for `i.val + 1 < p1Threshold N`,
`isP2Candidate σ i = true ↔ relRank σ i = 1`. -/
theorem isP2Candidate_eq_true_iff_of_lt_p1Threshold {N : ℕ} (σ : Equiv.Perm (Fin N)) {i : Fin N}
    (hi : i.val + 1 < p1Threshold N) : isP2Candidate σ i = true ↔ relRank σ i = 1 := by
  rw [isP2Candidate_eq_true_iff, p2ObsRelRank_eq_relRank_of_lt_p1Threshold σ hi]
  exact and_iff_right (p1Choice_ne_some_of_lt_p1Threshold σ hi)

/-- Post-threshold deterministic inference: if the `(k + 1)`-th object seen by Player 2
(`(p2Observed σ)[k]? = some i`) arrives at or after `p1Threshold N` (`p1Threshold N ≤ k + 1`) and
is a candidate (`p2ObsRelRank σ i = 1`), then Player 1 must already have selected an earlier object
`i₀ < i`, and `i.val = k + 1` ($M(n) = n + 1$ for $n = k + 1$). -/
theorem exists_p1Choice_lt_of_post_threshold_cand {N : ℕ} {σ : Equiv.Perm (Fin N)} {k : ℕ}
    {i : Fin N} (hk : p1Threshold N ≤ k + 1) (hobs : (p2Observed σ)[k]? = some i)
    (hcand : p2ObsRelRank σ i = 1) :
    (∃ i₀ : Fin N, i₀ < i ∧ p1Choice σ = some i₀) ∧ i.val = k + 1 := by
  cases hp1 : p1Choice σ with
  | none =>
    exfalso; rw [getElem?_p2Observed_of_eq_none hp1] at hobs; split_ifs at hobs with hkN
    injection hobs with hi; have hval : i.val = k := by rw [← hi]
    have hrel : relRank σ i = 1 := by
      rw [← p2ObsRelRank_eq_relRank_of_forall_lt σ (fun j _ ↦ by simp [hp1]), hcand]
    exact (p1Choice_eq_none_iff σ).mp hp1 i (by omega) hrel
  | some i₀ =>
    by_cases hlt : k < i₀.val
    · exfalso; rw [getElem?_p2Observed_of_eq_some_lt hp1 hlt] at hobs; injection hobs with hi
      have hval : i.val = k := by rw [← hi]
      have hii₀ : i < i₀ := by change i.val < i₀.val; omega
      have hrel : relRank σ i = 1 := by
        rw [← hcand]; symm; refine p2ObsRelRank_eq_relRank_of_forall_lt σ (fun j hji ↦ ?_)
        rw [hp1, ne_eq, Option.some.injEq]; exact (ne_of_lt (lt_trans hji hii₀)).symm
      exact ((p1Choice_eq_some_iff σ i₀).mp hp1).2.2 i hii₀ (by omega) hrel
    · rw [getElem?_p2Observed_of_eq_some_ge hp1 (not_lt.mp hlt)] at hobs
      split_ifs at hobs with hkN; injection hobs with hi; have hval : i.val = k + 1 := by rw [← hi]
      exact ⟨⟨i₀, by change i₀.val < i.val; omega, rfl⟩, hval⟩

/-- Relation between `p2ObsRelRank` and `relRank` after Player 1 selects `i₀ < i`:
`p2ObsRelRank σ i = relRank σ i` if `σ i < σ i₀`, and `relRank σ i - 1` otherwise. -/
theorem p2ObsRelRank_of_p1Choice_lt {N : ℕ} {σ : Equiv.Perm (Fin N)} {i₀ i : Fin N}
    (hp1 : p1Choice σ = some i₀) (h : i₀ < i) :
    p2ObsRelRank σ i = if σ i < σ i₀ then relRank σ i else relRank σ i - 1 := by
  have hA : univ.filter (fun j : Fin N ↦ j < i ∧ p1Choice σ ≠ some j ∧ σ j < σ i) =
      (univ.filter (fun j : Fin N ↦ j < i ∧ σ j < σ i)).erase i₀ := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_erase, hp1, ne_eq, Option.some.injEq]
    exact ⟨fun ⟨hji, hne, hlt⟩ ↦ ⟨Ne.symm hne, hji, hlt⟩,
      fun ⟨hne, hji, hlt⟩ ↦ ⟨hji, Ne.symm hne, hlt⟩⟩
  rw [p2ObsRelRank_apply, relRank_apply, hA]; split_ifs with hlt
  · refine congrArg (1 + Finset.card ·) (erase_eq_of_notMem ?_)
    simp only [mem_filter, mem_univ, true_and, not_and]; exact fun _ hgt ↦ lt_asymm hlt hgt
  · have hgt : σ i₀ < σ i := lt_of_le_of_ne (not_lt.mp hlt) (σ.injective.ne (ne_of_gt h)).symm
    have hmem : i₀ ∈ univ.filter (fun j : Fin N ↦ j < i ∧ σ j < σ i) := by simp [h, hgt]
    have hpos : 1 ≤ (univ.filter (fun j : Fin N ↦ j < i ∧ σ j < σ i)).card :=
      card_pos.mpr ⟨i₀, hmem⟩
    rw [card_erase_of_mem hmem]; omega

/-- Equivalent expression for `relRank σ i` in terms of `p2ObsRelRank σ i` when
`p1Choice σ = some i₀` with `i₀ < i`. -/
theorem relRank_of_p1Choice_lt {N : ℕ} {σ : Equiv.Perm (Fin N)} {i₀ i : Fin N}
    (hp1 : p1Choice σ = some i₀) (h : i₀ < i) :
    relRank σ i = if σ i < σ i₀ then p2ObsRelRank σ i else p2ObsRelRank σ i + 1 := by
  rw [p2ObsRelRank_of_p1Choice_lt hp1 h]; split_ifs
  · rfl
  · have := one_le_relRank σ i; omega

/-- Concrete `N = 4` witness on `Equiv.Perm (Fin 4)` (with absolute-rank sequence `(3, 1, 2, 4)`)
showing that at arrival `i = 3` strictly after Player 1's selection `i₀ = 1` ($n = 3 > \mu_0 = 2$)
with `σ 1 < σ 3`, `p2ObsRelRank σ 3 = relRank σ 3 - 1 ≠ relRank σ 3 + 1`. -/
theorem p2ObsRelRank_ne_relRank_add_one_four :
    ∃ σ : Equiv.Perm (Fin 4), p1Choice σ = some 1 ∧ (p2Observed σ)[2]? = some 3 ∧ σ 1 < σ 3 ∧
      p2ObsRelRank σ 3 = relRank σ 3 - 1 ∧ p2ObsRelRank σ 3 ≠ relRank σ 3 + 1 := by
  let σ : Equiv.Perm (Fin 4) := (Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 0 1)
  have hp1 : p1Choice σ = some 1 := by rw [p1Choice_eq_p1Choice4]; decide
  have hobs : (p2Observed σ)[2]? = some 3 := by
    simpa using getElem?_p2Observed_of_eq_some_ge hp1 (k := 2) (by decide)
  have hlt : σ 1 < σ 3 := by decide
  have hrank : p2ObsRelRank σ 3 = relRank σ 3 - 1 := by
    rw [p2ObsRelRank_of_p1Choice_lt hp1 (by decide),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hlt))]
  have h1 := one_le_relRank σ 3
  exact ⟨σ, hp1, hobs, hlt, hrank, by omega⟩

/-- Rank-`≤ 2` dichotomy for post-selection Player-2 candidates: if `p1Choice σ = some i₀` with
`i₀ < i` and `isP2Candidate σ i = true`, then either `σ i < σ i₀` and `relRank σ i = 1`, or
`σ i₀ < σ i` and `relRank σ i = 2`. -/
theorem relRank_dichotomy_of_isP2Candidate {N : ℕ} {σ : Equiv.Perm (Fin N)} {i₀ i : Fin N}
    (hp1 : p1Choice σ = some i₀) (h : i₀ < i) (hcand : isP2Candidate σ i = true) :
    (σ i < σ i₀ ∧ relRank σ i = 1) ∨ (σ i₀ < σ i ∧ relRank σ i = 2) := by
  have hrel := relRank_of_p1Choice_lt hp1 h
  rw [((isP2Candidate_eq_true_iff σ i).mp hcand).2] at hrel; split_ifs at hrel with hlt
  · exact Or.inl ⟨hlt, hrel⟩
  · exact Or.inr ⟨lt_of_le_of_ne (not_lt.mp hlt) (σ.injective.ne (ne_of_gt h)).symm, hrel⟩

/-- Every Player-2 candidate arriving after Player 1's selection `i₀ < i` satisfies
`relRank σ i ≤ 2`. -/
theorem relRank_le_two_of_isP2Candidate {N : ℕ} {σ : Equiv.Perm (Fin N)} {i₀ i : Fin N}
    (hp1 : p1Choice σ = some i₀) (h : i₀ < i) (hcand : isP2Candidate σ i = true) :
    relRank σ i ≤ 2 := by
  rcases relRank_dichotomy_of_isP2Candidate hp1 h hcand with ⟨_, hr⟩ | ⟨_, hr⟩ <;> omega

/-- Combined post-threshold candidate inference: if `p1Threshold N ≤ k + 1`,
`(p2Observed σ)[k]? = some i`, and `p2ObsRelRank σ i = 1`, then `relRank σ i ≤ 2`. -/
theorem relRank_le_two_of_post_threshold_cand {N : ℕ} {σ : Equiv.Perm (Fin N)} {k : ℕ}
    {i : Fin N} (hk : p1Threshold N ≤ k + 1) (hobs : (p2Observed σ)[k]? = some i)
    (hcand : p2ObsRelRank σ i = 1) : relRank σ i ≤ 2 := by
  rcases (exists_p1Choice_lt_of_post_threshold_cand hk hobs hcand).1 with ⟨i₀, hi₀, hp1⟩
  have hne : p1Choice σ ≠ some i := (mem_p2Observed_iff σ i).mp (List.mem_of_getElem? hobs)
  exact relRank_le_two_of_isP2Candidate hp1 hi₀
    ((isP2Candidate_eq_true_iff σ i).mpr ⟨hne, hcand⟩)

end Papers.arxiv_2409_04153
