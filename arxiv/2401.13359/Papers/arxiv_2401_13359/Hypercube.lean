module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David C. Kutner, Iain A. Stewart,
   "Reconfigurable routing in data center networks", arXiv:2401.13359,
   https://arxiv.org/abs/2401.13359, DOI: https://doi.org/10.1016/j.tcs.2025.115154. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13359.HypercubeBackward
public import Papers.arxiv_2401_13359.HypercubePolyTime
import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Reduction
import Mathlib.Data.List.GetD

/-!
# NP-Completeness of 1-Switched RRP on Hypercubes with `σ = 3` (Theorem 12)

This module completes the proof of **Theorem 12** (`thm:hypercubeRRPsigma3`) of Kutner and Stewart,
*Reconfigurable routing in data center networks* (`arXiv:2401.13359`, `IAIN-SAND-Jan-18.tex`).

## Main results

* `Papers.arxiv_2401_13359.theorem_hypercubeRRPsigma3`: `NPComplete encRRPInstance (RRPHypercube
  μ)` for every `0 < μ < 1` (`thm:hypercubeRRPsigma3`).
-/

public section

namespace Papers.arxiv_2401_13359

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PaperLib.Complexity

private theorem hc_staticLinkWeight_one {k u v : ℕ} {w : ℚ}
    (h : (singleSwitchHybrid (hypercubeGraph k) 1).HasStaticLink u v w) :
    ((singleSwitchHybrid (hypercubeGraph k) 1).staticLinkWeight? u v).getD 0 = 1 := by
  obtain ⟨e, he, hab, _⟩ := h
  simp only [HybridNetwork.staticLinkWeight?_eq]
  have hfind : ((singleSwitchHybrid (hypercubeGraph k) 1).staticLinks.find? fun e =>
      (e.u == u && e.v == v) || (e.u == v && e.v == u)).isSome = true :=
    List.find?_isSome.mpr ⟨e, he, by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hfind
  have hw1 : e'.weight = 1 := by
    obtain ⟨_, _, rfl⟩ :=
      List.mem_map.mp (hc_mem_of_mem_eraseDupsBy (List.mem_of_find?_eq_some he'))
    rfl
  rw [he', Option.map_some, hw1]; rfl

private theorem hc_hypercubeNo_not_mem {μ : ℚ} (hμ0 : 0 < μ) :
    hypercubeNo μ ∉ RRPHypercube μ := by
  rintro ⟨⟨_, N, hN, φ, hφ, hcost⟩, _⟩
  have hval := (hφ ⟨0, 1, 1⟩ (by simp [hypercubeNo_eq])).1
  have hwt : 0 < FlowPath.weight (singleSwitchHybrid (hypercubeGraph 1) 1) μ 0 (φ 0 1) := by
    cases hp : φ 0 1 with
    | nil => rw [hp] at hval; simp at hval
    | cons s0 rest =>
      rw [hp] at hval
      have hnn : ∀ cur q,
          FlowPath.IsValid (singleSwitchHybrid (hypercubeGraph 1) 1) N cur 1 q →
          0 ≤ FlowPath.weight (singleSwitchHybrid (hypercubeGraph 1) 1) μ cur q := by
        intro cur q hq
        induction q generalizing cur with
        | nil => simp
        | cons s rs ih =>
          cases hs : s.isDynamic <;> simp only [FlowPath.isValid_cons,
            FlowPath.weight_cons, hs,
            Bool.false_eq_true, ↓reduceIte] at hq ⊢
          · obtain ⟨⟨w, hst⟩, hr⟩ := hq
            rw [hc_staticLinkWeight_one hst]
            exact add_nonneg zero_le_one (ih s.next hr)
          · exact add_nonneg (le_of_lt hμ0) (ih s.next hq.2)
      cases hs0 : s0.isDynamic <;> simp only [FlowPath.isValid_cons,
        FlowPath.weight_cons, hs0,
        Bool.false_eq_true, ↓reduceIte] at hval ⊢
      · obtain ⟨⟨w, hst⟩, hr⟩ := hval
        rw [hc_staticLinkWeight_one hst]
        linarith [hnn s0.next rest hr]
      · linarith [hnn s0.next rest hval.2]
  simp [totalWorkloadCost_eq, hypercubeNo_eq] at hcost; linarith

private theorem hc_matchingPairs_nodup (m n : ℕ) : (hcMatchingPairs m n).Nodup := by
  simp only [hcMatchingPairs_eq, hcPairUp_eq]; rw [List.nodup_append]
  refine ⟨List.nodup_range.map_on fun i1 h1 i2 h2 heq => ?_,
    List.nodup_range.map_on fun i1 h1 i2 h2 heq => ?_, fun p hp1 q hp2 heq => ?_⟩
  · rw [List.mem_range] at h1 h2
    have hnd := (List.nodup_range.filter _ : (hcWEven (2 ^ (8 * m)) m n).Nodup)
    have hget := (Prod.mk.inj heq).1
    have hl1 : 2 * i1 < (hcWEven (2 ^ (8 * m)) m n).length := by omega
    have hl2 : 2 * i2 < (hcWEven (2 ^ (8 * m)) m n).length := by omega
    rw [List.getD_eq_getElem (hcWEven (2 ^ (8 * m)) m n) 0 hl1,
      List.getD_eq_getElem (hcWEven (2 ^ (8 * m)) m n) 0 hl2] at hget
    have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨2 * i1, hl1⟩) (a₂ := ⟨2 * i2, hl2⟩) hget)
    dsimp only at this; omega
  · rw [List.mem_range] at h1 h2
    have hnd := (List.nodup_range.filter _ : (hcWOdd (2 ^ (8 * m)) m n).Nodup)
    have hget := (Prod.mk.inj heq).1
    have hl1 : 2 * i1 < (hcWOdd (2 ^ (8 * m)) m n).length := by omega
    have hl2 : 2 * i2 < (hcWOdd (2 ^ (8 * m)) m n).length := by omega
    rw [List.getD_eq_getElem (hcWOdd (2 ^ (8 * m)) m n) 0 hl1,
      List.getD_eq_getElem (hcWOdd (2 ^ (8 * m)) m n) 0 hl2] at hget
    have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨2 * i1, hl1⟩) (a₂ := ⟨2 * i2, hl2⟩) hget)
    dsimp only at this; omega
  · subst heq
    obtain ⟨i1, hi1, rfl⟩ := List.mem_map.mp hp1
    obtain ⟨i2, hi2, heq2⟩ := List.mem_map.mp hp2
    rw [List.mem_range] at hi1 hi2
    have hm1 := List.mem_filter.mp
      (hc_getD_mem_of_lt (d := 0) (by omega : 2 * i1 < (hcWEven (2 ^ (8 * m)) m n).length))
    have hm2 := List.mem_filter.mp
      (hc_getD_mem_of_lt (d := 0) (by omega : 2 * i2 < (hcWOdd (2 ^ (8 * m)) m n).length))
    have he1 := (Prod.mk.inj heq2).1
    have hd1 : hcDist m ((hcWEven (2 ^ (8 * m)) m n).getD (2 * i1) 0) % 2 = 0 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm1; exact hm1.2.1.2.2
    have hd2 : hcDist m ((hcWOdd (2 ^ (8 * m)) m n).getD (2 * i2) 0) % 2 = 1 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm2; exact hm2.2.1.2.2
    rw [he1] at hd2; omega

private theorem hc_eAlpha_info {m n : ℕ} {α : ℚ} (hm6 : 6 ≤ m) (hnev : n % 2 = 0)
    (h3n_le : 3 * n ≤ 2 ^ m) {d : Demand} (hd : d ∈ hcEAlpha (2 ^ (8 * m)) m n α) :
    d.u < 2 ^ (8 * m) ∧ d.v < 2 ^ (8 * m) ∧ d.u ≠ d.v ∧ d.amount = α ∧
    ((hcDist m d.u ≤ m + 5 ∧ d.u ∉ hcPortList m n ∧ 7 * m - 5 ≤ hcDist m d.v) ∨
     (4 * m - 3 ≤ hcDist m d.u ∧ hcDist m d.u ≤ 4 * m + 3 ∧ d.u ∉ hcElemAssocList m n ∧
      4 * m - 3 ≤ hcDist m d.v ∧ hcDist m d.v ≤ 4 * m + 3 ∧ d.v ∉ hcElemAssocList m n)) := by
  rcases List.mem_append.mp hd with hP | hW
  · simp only [hcEAlphaP_eq, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at hP
    obtain ⟨z, ⟨hz, hdz, hzP⟩, rfl⟩ := hP
    exact ⟨hz, hcComp_lt hz, (hcComp_ne (by omega)).symm, rfl,
      Or.inl ⟨hdz, hzP, by rw [hcDist_hcComp]; omega⟩⟩
  · simp only [hcEAlphaW_eq, List.mem_map] at hW
    obtain ⟨q, hq, rfl⟩ := hW
    have hcm := (claim_matching hm6 hnev h3n_le).1 q hq
    have hm1 := List.mem_filter.mp hcm.1; have hm2 := List.mem_filter.mp hcm.2.1
    simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hm1 hm2
    exact ⟨hm1.1, hm2.1, hcm.2.2.1, rfl,
      Or.inr ⟨hm1.2.1.1, hm1.2.1.2, hm1.2.2, hm2.2.1.1, hm2.2.1.2, hm2.2.2⟩⟩

private theorem hc_eBeta_dist {x : RXC3Instance} {m n : ℕ} {β : ℚ}
    (hm6 : 6 ≤ m) (h3n_le : 3 * n ≤ 2 ^ m) {d : Demand} (hd : d ∈ hcEBeta x m n β) :
    hcDist m d.u = 3 * m + 1 := by
  simp only [hcEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hd
  obtain ⟨j, hj, rfl | rfl | rfl⟩ := hd
  · exact (hcAssocClause_dist (by omega) (lt_of_lt_of_le hj h3n_le) (by omega : 0 < 3)).2
  · exact (hcAssocClause_dist (by omega) (lt_of_lt_of_le hj h3n_le) (by omega : 1 < 3)).2
  · exact (hcAssocClause_dist (by omega) (lt_of_lt_of_le hj h3n_le) (by omega : 2 < 3)).2

private def hcJcovL (x : RXC3Instance) (D : Finset (List ℕ)) (n : ℕ) : List ℕ :=
  (List.range (3 * n)).filter fun j => decide (x.clauses.getD j [] ∈ D)

private def hcNcPairs (x : RXC3Instance) (D : Finset (List ℕ)) (n i : ℕ) : List (ℕ × ℕ) :=
  ((List.range (3 * n)).filter fun j => decide (x.clauses.getD j [] ∉ D)).flatMap fun j =>
    ((List.range 3).filter fun t =>
      decide ((x.clauses.getD j []).getD t 0 = i)).map fun t => (j, t)

private theorem hc_exactCover_props {x : RXC3Instance} {D : Finset (List ℕ)} {n : ℕ}
    (hwf : x.IsWellFormed) (hn_eq : n = x.n) (hD_sub : ∀ c ∈ D, c ∈ x.clauses)
    (hD_cov : ∀ u < 3 * x.n, (D.filter (u ∈ ·)).card = 1) :
    (hcJcovL x D n).length = n ∧
    (∀ i < 3 * n, (hcNcPairs x D n i).length = 2) ∧
    (∀ i < 3 * n, (hcNcPairs x D n i).Nodup) ∧
    (∀ i < 3 * n, ∀ r < 2,
      let q := (hcNcPairs x D n i).getD r (0, 0)
      q.1 < 3 * n ∧ x.clauses.getD q.1 [] ∉ D ∧ q.2 < 3 ∧
        (x.clauses.getD q.1 []).getD q.2 0 = i) := by
  classical
  have hJcov_len : (hcJcovL x D n).length = n := by
    have hD_card : D.card = n := by
      have hsum : ∑ u ∈ Finset.range (3 * n), (D.filter (u ∈ ·)).card = 3 * n := by
        rw [Finset.sum_congr rfl fun u hu =>
          hD_cov u (by rw [← hn_eq]; exact Finset.mem_range.mp hu)]
        simp
      have hsum2 : ∑ u ∈ Finset.range (3 * n), (D.filter (u ∈ ·)).card = 3 * D.card := by
        simp only [Finset.card_filter]; rw [Finset.sum_comm]
        rw [show 3 * D.card = ∑ _ ∈ D, 3 by simp [mul_comm]]
        refine Finset.sum_congr rfl fun c hc => ?_
        have hcl := hwf.2.2.2.1 c (hD_sub c hc)
        have heq_f : (Finset.range (3 * n)).filter (· ∈ c) = c.toFinset := by
          ext u; simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
          exact ⟨fun h => h.2, fun hu => ⟨hn_eq ▸ hcl.2.2 u hu, hu⟩⟩
        rw [← Finset.card_filter, heq_f, List.toFinset_card_of_nodup hcl.2.1, hcl.1]
      omega
    have hbij : (hcJcovL x D n).toFinset.image (fun j => x.clauses.getD j []) = D := by
      ext c; simp only [hcJcovL, Finset.mem_image, List.mem_toFinset, List.mem_filter,
        List.mem_range, decide_eq_true_eq]
      refine ⟨fun ⟨_, ⟨_, h⟩, heq⟩ => heq ▸ h, fun hc => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hD_sub c hc)
      have hj' : j < 3 * n := by rw [hn_eq, ← hwf.2.1]; exact hj
      exact ⟨j, ⟨hj', by rw [List.getD_eq_getElem _ _ hj]; exact hc⟩,
        List.getD_eq_getElem _ _ hj⟩
    have hinj : Set.InjOn (fun j => x.clauses.getD j []) ↑(hcJcovL x D n).toFinset :=
      fun j1 h1 j2 h2 heq => by
      dsimp only at heq
      have l1 : j1 < x.clauses.length := by
        rw [hwf.2.1, ← hn_eq]
        exact List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp h1)).1
      have l2 : j2 < x.clauses.length := by
        rw [hwf.2.1, ← hn_eq]
        exact List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp h2)).1
      rw [List.getD_eq_getElem _ _ l1, List.getD_eq_getElem _ _ l2] at heq
      exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hwf.2.2.1)
        (a₁ := ⟨j1, l1⟩) (a₂ := ⟨j2, l2⟩) heq)
    rw [← List.toFinset_card_of_nodup (by unfold hcJcovL; exact List.nodup_range.filter _),
        ← Finset.card_image_of_injOn hinj, hbij, hD_card]
  have hnc_len : ∀ i < 3 * n, (hcNcPairs x D n i).length = 2 := by
    intro i hi
    have hlen_in : ∀ j < 3 * n,
        (((List.range 3).filter fun t => decide ((x.clauses.getD j []).getD t 0 = i)).length) =
        if i ∈ x.clauses.getD j [] then 1 else 0 := by
      intro j hj
      have hcl := hwf.2.2.2.1 (x.clauses.getD j [])
        (hc_getD_mem_of_lt (by rw [hwf.2.1, ← hn_eq]; exact hj))
      by_cases him : i ∈ x.clauses.getD j []
      · simp only [him, ↓reduceIte]
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        obtain ⟨t0, ht0, rfl⟩ := List.mem_iff_getElem.mp him
        have hset : ((List.range 3).filter fun t => decide ((x.clauses.getD j []).getD t 0 =
            (x.clauses.getD j [])[t0])).toFinset = {t0} := by
          ext t; simp only [List.mem_toFinset, List.mem_filter, List.mem_range,
            decide_eq_true_eq, Finset.mem_singleton]
          refine ⟨fun ⟨ht, heq⟩ => ?_, fun h => by subst h; exact ⟨by omega,
            List.getD_eq_getElem _ _ ht0⟩⟩
          rw [List.getD_eq_getElem _ _ (by omega)] at heq
          exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hcl.2.1)
            (a₁ := ⟨t, by omega⟩) (a₂ := ⟨t0, ht0⟩) heq)
        rw [hset, Finset.card_singleton]
      · simp only [him, ↓reduceIte]
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro t ht; simp only [decide_eq_true_eq]
        intro heq; exact him (heq ▸ hc_getD_mem_of_lt (by rw [List.mem_range] at ht; omega))
    simp only [hcNcPairs, List.length_flatMap, List.length_map]
    rw [List.map_congr_left (fun j hj =>
      hlen_in j (List.mem_range.mp (List.mem_filter.mp hj).1))]
    have htot3 : (((List.range (3 * n)).filter fun j =>
        decide (i ∈ x.clauses.getD j [])).length) = 3 := by
      have hdeg := hwf.2.2.2.2 i (hn_eq ▸ hi)
      have hcl_eq : x.clauses = (List.range (3 * n)).map fun j => x.clauses.getD j [] := by
        have hlen_c : x.clauses.length = 3 * n := by rw [hwf.2.1, hn_eq]
        rw [← hlen_c, hc_map_getD_range]
      rw [hcl_eq, List.filter_map, List.length_map] at hdeg
      exact hdeg
    have hD1 : (((List.range (3 * n)).filter fun j => decide (x.clauses.getD j [] ∈ D) &&
        decide (i ∈ x.clauses.getD j [])).length) = 1 := by
      have h1 := hD_cov i (hn_eq ▸ hi)
      rw [← h1, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      have hbij : (((List.range (3 * n)).filter fun j => decide (x.clauses.getD j [] ∈ D) &&
          decide (i ∈ x.clauses.getD j [])).toFinset).image (fun j => x.clauses.getD j []) =
          D.filter (i ∈ ·) := by
        ext c; simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter, List.mem_range,
          Bool.and_eq_true, decide_eq_true_eq, Finset.mem_filter]
        refine ⟨fun ⟨_, ⟨_, hcD, hic⟩, heq⟩ => heq ▸ ⟨hcD, hic⟩, fun ⟨hcD, hic⟩ => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hD_sub c hcD)
        have hj' : j < 3 * n := by rw [hn_eq, ← hwf.2.1]; exact hj
        exact ⟨j, ⟨hj', by rw [List.getD_eq_getElem _ _ hj]; exact hcD,
          by rw [List.getD_eq_getElem _ _ hj]; exact hic⟩, List.getD_eq_getElem _ _ hj⟩
      have hinj : Set.InjOn (fun j => x.clauses.getD j [])
          ↑((List.range (3 * n)).filter fun j => decide (x.clauses.getD j [] ∈ D) &&
            decide (i ∈ x.clauses.getD j [])).toFinset := fun j1 h1' j2 h2' heq => by
        dsimp only at heq
        have l1 : j1 < x.clauses.length := by
          rw [hwf.2.1, ← hn_eq]
          exact List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp h1')).1
        have l2 : j2 < x.clauses.length := by
          rw [hwf.2.1, ← hn_eq]
          exact List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp h2')).1
        rw [List.getD_eq_getElem _ _ l1, List.getD_eq_getElem _ _ l2] at heq
        exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hwf.2.2.1)
          (a₁ := ⟨j1, l1⟩) (a₂ := ⟨j2, l2⟩) heq)
      rw [← Finset.card_image_of_injOn hinj, hbij]
    have hsum_ite : ∀ (L : List ℕ) (p : ℕ → Prop) [DecidablePred p],
        (L.map fun j => if p j then 1 else 0).sum = (L.filter fun j => decide (p j)).length :=
          fun L p _ => by
      induction L with | nil => simp | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        by_cases h : p a <;> simp [h, ih]; omega
    rw [hsum_ite, List.filter_filter]
    have hsplit := hc_length_filter_add_not
      (p := fun j => decide (x.clauses.getD j [] ∈ D))
      (l := (List.range (3 * n)).filter fun j => decide (i ∈ x.clauses.getD j []))
    rw [List.filter_filter, List.filter_filter, htot3] at hsplit
    have heq2 : ((List.range (3 * n)).filter fun j =>
        decide (i ∈ x.clauses.getD j []) && decide (x.clauses.getD j [] ∉ D)) =
        ((List.range (3 * n)).filter fun j =>
        !decide (x.clauses.getD j [] ∈ D) && decide (i ∈ x.clauses.getD j [])) :=
      List.filter_congr fun j _ => by rw [Bool.and_comm]; simp
    rw [heq2]; omega
  have hnc_nd : ∀ i < 3 * n, (hcNcPairs x D n i).Nodup := fun i _ => by
    unfold hcNcPairs; rw [List.nodup_flatMap]
    refine ⟨fun j _ => (List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2,
      (List.nodup_range.filter _).pairwise_of_forall_ne fun j1 _ j2 _ hne p hp1 hp2 => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
    obtain ⟨_, _, h2⟩ := List.mem_map.mp hp2
    exact hne (Prod.mk.inj h2).1.symm
  have hnc_mem : ∀ i < 3 * n, ∀ r < 2,
      let q := (hcNcPairs x D n i).getD r (0, 0)
      q.1 < 3 * n ∧ x.clauses.getD q.1 [] ∉ D ∧ q.2 < 3 ∧
        (x.clauses.getD q.1 []).getD q.2 0 = i := by
    intro i hi r hr
    have hqm : (hcNcPairs x D n i).getD r (0, 0) ∈ hcNcPairs x D n i :=
      hc_getD_mem_of_lt (by rw [hnc_len i hi]; exact hr)
    simp only [hcNcPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hqm
    obtain ⟨j, ⟨hj, hjD⟩, t, ⟨ht, hti⟩, hqeq⟩ := hqm
    have hqeq' : (j, t) = (hcNcPairs x D n i).getD r (0, 0) := hqeq
    dsimp only; rw [← hqeq']; exact ⟨hj, hjD, ht, hti⟩
  exact ⟨hJcov_len, hnc_len, hnc_nd, hnc_mem⟩

private theorem hc_forward_matching {x : RXC3Instance} {D : Finset (List ℕ)} {m n : ℕ} {α : ℚ}
    (hwf : x.IsWellFormed) (hn_eq : n = x.n) (hnev : n % 2 = 0) (hm6 : 6 ≤ m)
    (h3n_le : 3 * n ≤ 2 ^ m) (hD_sub : ∀ c ∈ D, c ∈ x.clauses)
    (hD_cov : ∀ u < 3 * x.n, (D.filter (u ∈ ·)).card = 1) :
    let JcovL := hcJcovL x D n
    let M_P : List (ℕ × ℕ) :=
      (List.range n).map fun k => (hcPort m k, hcClause m (JcovL.getD k 0))
    let M_β1 : List (ℕ × ℕ) := JcovL.flatMap fun j =>
      let c := x.clauses.getD j []
      [(hcAssocClause m j 0, hcElem m (c.getD 0 0)),
       (hcAssocClause m j 1, hcElem m (c.getD 1 0)),
       (hcAssocClause m j 2, hcElem m (c.getD 2 0))]
    let M_β2 : List (ℕ × ℕ) := (List.range (3 * n)).flatMap fun i =>
      let nc := hcNcPairs x D n i
      [(hcAssocClause m (nc.getD 0 (0, 0)).1 (nc.getD 0 (0, 0)).2, hcAssocElem m i 0),
       (hcAssocClause m (nc.getD 1 (0, 0)).1 (nc.getD 1 (0, 0)).2, hcAssocElem m i 1)]
    let M_α : List (ℕ × ℕ) := (hcEAlpha (2 ^ (8 * m)) m n α).map fun d => (d.u, d.v)
    ∃ N : Finset (ℕ × ℕ),
      (singleSwitchHybrid (hypercubeGraph (8 * m)) 1).IsConfiguration N ∧
      ∀ p ∈ M_P ++ M_β1 ++ M_β2 ++ M_α,
        (singleSwitchHybrid (hypercubeGraph (8 * m)) 1).HasDynamicLink N p.1 p.2 := by
  classical
  intro JcovL M_P M_β1 M_β2 M_α
  obtain ⟨hJcov_len, hnc_len, hnc_nd, hnc_mem⟩ :=
    hc_exactCover_props hwf hn_eq hD_sub hD_cov
  set E_all : List (ℕ × ℕ) := M_P ++ M_β1 ++ M_β2 ++ M_α
  have hM_P_info : ∀ p ∈ M_P, p.1 < 2 ^ (8 * m) ∧ p.2 < 2 ^ (8 * m) ∧
      hcDist m p.1 = m ∧ hcDist m p.2 = 3 * m ∧ p.1 ∈ hcPortList m n := by
    intro p hp; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp; rw [List.mem_range] at hk
    have hjm : JcovL.getD k 0 ∈ JcovL := hc_getD_mem_of_lt (by rw [hJcov_len]; exact hk)
    have hjl := List.mem_range.mp (List.mem_filter.mp hjm).1
    have h1 := hcPort_dist (m := m) (lt_of_lt_of_le hk (by omega))
    have h2 := hcClause_dist (m := m) (lt_of_lt_of_le hjl h3n_le)
    exact ⟨h1.1, h2.1, h1.2, h2.2, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩
  have hM_β1_step : ∀ j ∈ JcovL, ∀ t < 3,
      hcAssocClause m j t < 2 ^ (8 * m) ∧
      hcElem m ((x.clauses.getD j []).getD t 0) < 2 ^ (8 * m) ∧
      hcDist m (hcAssocClause m j t) = 3 * m + 1 ∧
      hcDist m (hcElem m ((x.clauses.getD j []).getD t 0)) = 4 * m ∧
      hcElem m ((x.clauses.getD j []).getD t 0) ∈ hcElemAssocList m n := by
    intro j hj t ht
    have hjl := List.mem_range.mp (List.mem_filter.mp hj).1
    have hc := hwf.2.2.2.1 (x.clauses.getD j [])
      (hc_getD_mem_of_lt (by rw [hwf.2.1, ← hn_eq]; exact hjl))
    have hi : (x.clauses.getD j []).getD t 0 < 3 * n := by
      rw [hn_eq]; exact hc.2.2 _ (hc_getD_mem_of_lt (by rw [hc.1]; exact ht))
    have h1 := hcAssocClause_dist (by omega) (lt_of_lt_of_le hjl h3n_le) ht
    have h2 := hcElem_dist (m := m) (lt_of_lt_of_le hi h3n_le)
    exact ⟨h1.1, h2.1, h1.2, h2.2, by
      simp only [hcElemAssocList_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      exact ⟨_, hi, Or.inl rfl⟩⟩
  have hM_β1_info : ∀ p ∈ M_β1, p.1 < 2 ^ (8 * m) ∧ p.2 < 2 ^ (8 * m) ∧
      hcDist m p.1 = 3 * m + 1 ∧ hcDist m p.2 = 4 * m ∧ p.2 ∈ hcElemAssocList m n := by
    intro p hp
    simp only [M_β1, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨j, hj, rfl | rfl | rfl⟩ := hp
    · exact hM_β1_step j hj 0 (by omega)
    · exact hM_β1_step j hj 1 (by omega)
    · exact hM_β1_step j hj 2 (by omega)
  have hM_β2_step : ∀ i < 3 * n, ∀ r < 2,
      let q := (hcNcPairs x D n i).getD r (0, 0)
      hcAssocClause m q.1 q.2 < 2 ^ (8 * m) ∧ hcAssocElem m i r < 2 ^ (8 * m) ∧
      hcDist m (hcAssocClause m q.1 q.2) = 3 * m + 1 ∧
      (hcDist m (hcAssocElem m i r) = 4 * m - 1 ∨ hcDist m (hcAssocElem m i r) = 4 * m + 1) ∧
      hcAssocElem m i r ∈ hcElemAssocList m n := by
    intro i hi r hr
    have hq := hnc_mem i hi r hr
    have h1 := hcAssocClause_dist (by omega) (lt_of_lt_of_le hq.1 h3n_le) hq.2.2.1
    have h2 := hcAssocElem_dist (by omega) (lt_of_lt_of_le hi h3n_le) hr
    exact ⟨h1.1, h2.1, h1.2, h2.2, by
      simp only [hcElemAssocList_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      exact ⟨i, hi, by
        have hr01 : r = 0 ∨ r = 1 := by omega
        rcases hr01 with rfl | rfl <;> tauto⟩⟩
  have hM_β2_info : ∀ p ∈ M_β2, p.1 < 2 ^ (8 * m) ∧ p.2 < 2 ^ (8 * m) ∧
      hcDist m p.1 = 3 * m + 1 ∧ (hcDist m p.2 = 4 * m - 1 ∨ hcDist m p.2 = 4 * m + 1) ∧
      p.2 ∈ hcElemAssocList m n := by
    intro p hp
    simp only [M_β2, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    obtain ⟨i, hi, rfl | rfl⟩ := hp
    · exact hM_β2_step i hi 0 (by omega)
    · exact hM_β2_step i hi 1 (by omega)
  have hM_α_info : ∀ p ∈ M_α, p.1 < 2 ^ (8 * m) ∧ p.2 < 2 ^ (8 * m) ∧ p.1 ≠ p.2 ∧
      ((hcDist m p.1 ≤ m + 5 ∧ p.1 ∉ hcPortList m n ∧ 7 * m - 5 ≤ hcDist m p.2) ∨
       (4 * m - 3 ≤ hcDist m p.1 ∧ hcDist m p.1 ≤ 4 * m + 3 ∧ p.1 ∉ hcElemAssocList m n ∧
        4 * m - 3 ≤ hcDist m p.2 ∧ hcDist m p.2 ≤ 4 * m + 3 ∧ p.2 ∉ hcElemAssocList m n)) := by
    intro p hp; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
    have hi := hc_eAlpha_info hm6 hnev h3n_le hd
    exact ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.2⟩
  refine singleSwitch1_config_of_matching E_all (fun p hp => ?_) (fun p1 hp1 p2 hp2 hne => ?_)
  · simp only [E_all, List.mem_append] at hp
    rcases hp with ((h | h) | h) | h
    · have i := hM_P_info p h; exact ⟨by simpa [hypercubeGraph_eq] using i.1,
      by simpa [hypercubeGraph_eq] using i.2.1, fun hc => by rw [hc] at i; omega⟩
    · have i := hM_β1_info p h; exact ⟨by simpa [hypercubeGraph_eq] using i.1,
      by simpa [hypercubeGraph_eq] using i.2.1, fun hc => by rw [hc] at i; omega⟩
    · have i := hM_β2_info p h; exact ⟨by simpa [hypercubeGraph_eq] using i.1,
      by simpa [hypercubeGraph_eq] using i.2.1,
      fun hc => by rw [hc] at i; rcases i.2.2.2.1 with h' | h' <;> omega⟩
    · have i := hM_α_info p h; exact ⟨by simpa [hypercubeGraph_eq] using i.1,
      by simpa [hypercubeGraph_eq] using i.2.1, i.2.2.1⟩
  · have hP_d : ∀ a ∈ M_P, ∀ b ∈ M_P, a ≠ b →
      a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2 := by
      intro a ha b hb hab
      obtain ⟨k1, hk1, rfl⟩ := List.mem_map.mp ha; obtain ⟨k2, hk2, rfl⟩ := List.mem_map.mp hb
      rw [List.mem_range] at hk1 hk2
      have hk12 : k1 ≠ k2 := fun hc => hab (by rw [hc])
      have h1 := hM_P_info _ ha; have h2 := hM_P_info _ hb
      have hndJ : JcovL.Nodup := List.nodup_range.filter _
      have hj1 := hc_getD_mem_of_lt (d := 0) (by rw [hJcov_len]; exact hk1)
      have hj2 := hc_getD_mem_of_lt (d := 0) (by rw [hJcov_len]; exact hk2)
      have hj1l := List.mem_range.mp (List.mem_filter.mp hj1).1
      have hj2l := List.mem_range.mp (List.mem_filter.mp hj2).1
      refine ⟨fun h => hk12 (hcPort_inj (lt_of_lt_of_le hk1 (by omega))
          (lt_of_lt_of_le hk2 (by omega)) h),
        fun h => by rw [h] at h1; omega, fun h => by rw [h] at h1; omega, fun h => hk12 ?_⟩
      have hjeq : JcovL.getD k1 0 = JcovL.getD k2 0 := by
        by_contra hjne
        have h6 := hcAssocClause_hamming_ge_six (by omega) (lt_of_lt_of_le hj1l h3n_le)
          (lt_of_lt_of_le hj2l h3n_le) hjne (by omega : 0 < 3) (by omega : 0 < 3)
        dsimp only at h; simp only [hcAssocClause_eq] at h6
        change 6 ≤ hcHamming m (hcClause m (JcovL.getD k1 0) ^^^ 2 ^ 0)
          (hcClause m (JcovL.getD k2 0) ^^^ 2 ^ 0) at h6
        rw [h] at h6
        have h0 : hcHamming m (hcClause m (JcovL.getD k2 0) ^^^ 2 ^ 0)
            (hcClause m (JcovL.getD k2 0) ^^^ 2 ^ 0) = 0 := by
          simp [hcHamming_eq, bne_self_eq_false]
        omega
      rw [List.getD_eq_getElem _ _ (by rw [hJcov_len]; exact hk1),
        List.getD_eq_getElem _ _ (by rw [hJcov_len]; exact hk2)] at hjeq
      exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hndJ)
        (a₁ := ⟨k1, by rw [hJcov_len]; exact hk1⟩)
        (a₂ := ⟨k2, by rw [hJcov_len]; exact hk2⟩) hjeq)
    have hβ1_d : ∀ a ∈ M_β1, ∀ b ∈ M_β1, a ≠ b →
      a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2 := by
      have hβ1_pair : ∀ j1 ∈ JcovL, ∀ t1 < 3, ∀ j2 ∈ JcovL, ∀ t2 < 3,
          (hcAssocClause m j1 t1, hcElem m ((x.clauses.getD j1 []).getD t1 0)) ≠
            (hcAssocClause m j2 t2, hcElem m ((x.clauses.getD j2 []).getD t2 0)) →
          hcAssocClause m j1 t1 ≠ hcAssocClause m j2 t2 ∧
          hcAssocClause m j1 t1 ≠ hcElem m ((x.clauses.getD j2 []).getD t2 0) ∧
          hcElem m ((x.clauses.getD j1 []).getD t1 0) ≠ hcAssocClause m j2 t2 ∧
          hcElem m ((x.clauses.getD j1 []).getD t1 0) ≠
            hcElem m ((x.clauses.getD j2 []).getD t2 0) := by
        intro j1 hj1 t1 ht1 j2 hj2 t2 ht2 hab
        have jl1 := List.mem_range.mp (List.mem_filter.mp hj1).1
        have jl2 := List.mem_range.mp (List.mem_filter.mp hj2).1
        have hc1 := hwf.2.2.2.1 (x.clauses.getD j1 [])
          (hc_getD_mem_of_lt (by rw [hwf.2.1, ← hn_eq]; exact jl1))
        have hc2 := hwf.2.2.2.1 (x.clauses.getD j2 [])
          (hc_getD_mem_of_lt (by rw [hwf.2.1, ← hn_eq]; exact jl2))
        have hi1 : (x.clauses.getD j1 []).getD t1 0 < 3 * n := by
          rw [hn_eq]; exact hc1.2.2 _ (hc_getD_mem_of_lt (by rw [hc1.1]; exact ht1))
        have hi2 : (x.clauses.getD j2 []).getD t2 0 < 3 * n := by
          rw [hn_eq]; exact hc2.2.2 _ (hc_getD_mem_of_lt (by rw [hc2.1]; exact ht2))
        have hd1 := (hcAssocClause_dist (by omega) (lt_of_lt_of_le jl1 h3n_le) ht1).2
        have hd2 := (hcAssocClause_dist (by omega) (lt_of_lt_of_le jl2 h3n_le) ht2).2
        have he1 := (hcElem_dist (m := m) (lt_of_lt_of_le hi1 h3n_le)).2
        have he2 := (hcElem_dist (m := m) (lt_of_lt_of_le hi2 h3n_le)).2
        refine ⟨fun h => hab ?_, fun h => by rw [h] at hd1; omega,
          fun h => by rw [h] at he1; omega, fun h => hab ?_⟩
        · obtain ⟨rfl, rfl⟩ := hcAssocClause_inj (by omega)
            (lt_of_lt_of_le jl1 h3n_le) (lt_of_lt_of_le jl2 h3n_le) ht1 ht2 h
          rfl
        · have heq := hcElem_inj (lt_of_lt_of_le hi1 h3n_le) (lt_of_lt_of_le hi2 h3n_le) h
          have hj_eq : j1 = j2 := by
            have hD1 := of_decide_eq_true (List.mem_filter.mp hj1).2
            have hD2 := of_decide_eq_true (List.mem_filter.mp hj2).2
            have hm1 : (x.clauses.getD j1 []).getD t1 0 ∈ x.clauses.getD j1 [] :=
              hc_getD_mem_of_lt (by rw [hc1.1]; exact ht1)
            have hm2 : (x.clauses.getD j1 []).getD t1 0 ∈ x.clauses.getD j2 [] :=
              heq ▸ hc_getD_mem_of_lt (by rw [hc2.1]; exact ht2)
            have hcard1 := hD_cov _ (hn_eq ▸ hi1)
            have hsub2 : ({x.clauses.getD j1 [], x.clauses.getD j2 []} :
                Finset (List ℕ)) ⊆ D.filter ((x.clauses.getD j1 []).getD t1 0 ∈ ·) := by
              intro c hc'; simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
              rw [Finset.mem_filter]
              rcases hc' with rfl | rfl
              · exact ⟨hD1, hm1⟩
              · exact ⟨hD2, hm2⟩
            have hceq : x.clauses.getD j1 [] = x.clauses.getD j2 [] := by
              by_contra hne'
              have := Finset.card_le_card hsub2
              rw [Finset.card_pair hne'] at this; omega
            rw [List.getD_eq_getElem _ _ (by rw [hwf.2.1, ← hn_eq]; exact jl1),
              List.getD_eq_getElem _ _ (by rw [hwf.2.1, ← hn_eq]; exact jl2)] at hceq
            exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hwf.2.2.1)
              (a₁ := ⟨j1, by rw [hwf.2.1, ← hn_eq]; exact jl1⟩)
              (a₂ := ⟨j2, by rw [hwf.2.1, ← hn_eq]; exact jl2⟩) hceq)
          subst hj_eq
          rw [List.getD_eq_getElem (x.clauses.getD j1 []) 0 (by rw [hc1.1]; exact ht1),
            List.getD_eq_getElem (x.clauses.getD j1 []) 0 (by rw [hc1.1]; exact ht2)] at heq
          have ht : t1 = t2 := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hc1.2.1)
            (a₁ := ⟨t1, by rw [hc1.1]; exact ht1⟩) (a₂ := ⟨t2, by rw [hc1.1]; exact ht2⟩) heq)
          subst ht; rfl
      intro a ha b hb hab
      simp only [M_β1, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      obtain ⟨j1, hj1, rfl | rfl | rfl⟩ := ha <;> obtain ⟨j2, hj2, rfl | rfl | rfl⟩ := hb
      · exact hβ1_pair j1 hj1 0 (by omega) j2 hj2 0 (by omega) hab
      · exact hβ1_pair j1 hj1 0 (by omega) j2 hj2 1 (by omega) hab
      · exact hβ1_pair j1 hj1 0 (by omega) j2 hj2 2 (by omega) hab
      · exact hβ1_pair j1 hj1 1 (by omega) j2 hj2 0 (by omega) hab
      · exact hβ1_pair j1 hj1 1 (by omega) j2 hj2 1 (by omega) hab
      · exact hβ1_pair j1 hj1 1 (by omega) j2 hj2 2 (by omega) hab
      · exact hβ1_pair j1 hj1 2 (by omega) j2 hj2 0 (by omega) hab
      · exact hβ1_pair j1 hj1 2 (by omega) j2 hj2 1 (by omega) hab
      · exact hβ1_pair j1 hj1 2 (by omega) j2 hj2 2 (by omega) hab
    have hβ2_d : ∀ a ∈ M_β2, ∀ b ∈ M_β2, a ≠ b →
      a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2 := by
      have hβ2_pair : ∀ i1 < 3 * n, ∀ r1 < 2, ∀ i2 < 3 * n, ∀ r2 < 2,
          let q1 := (hcNcPairs x D n i1).getD r1 (0, 0)
          let q2 := (hcNcPairs x D n i2).getD r2 (0, 0)
          (hcAssocClause m q1.1 q1.2, hcAssocElem m i1 r1) ≠
            (hcAssocClause m q2.1 q2.2, hcAssocElem m i2 r2) →
          hcAssocClause m q1.1 q1.2 ≠ hcAssocClause m q2.1 q2.2 ∧
          hcAssocClause m q1.1 q1.2 ≠ hcAssocElem m i2 r2 ∧
          hcAssocElem m i1 r1 ≠ hcAssocClause m q2.1 q2.2 ∧
          hcAssocElem m i1 r1 ≠ hcAssocElem m i2 r2 := by
        intro i1 hi1 r1 hr1 i2 hi2 r2 hr2 q1 q2 hab
        have hq1 := hnc_mem i1 hi1 r1 hr1
        have hq2 := hnc_mem i2 hi2 r2 hr2
        have hd1 := (hcAssocClause_dist (by omega) (lt_of_lt_of_le hq1.1 h3n_le) hq1.2.2.1).2
        have hd2 := (hcAssocClause_dist (by omega) (lt_of_lt_of_le hq2.1 h3n_le) hq2.2.2.1).2
        have he1 := (hcAssocElem_dist (by omega) (lt_of_lt_of_le hi1 h3n_le) hr1).2
        have he2 := (hcAssocElem_dist (by omega) (lt_of_lt_of_le hi2 h3n_le) hr2).2
        refine ⟨fun h => hab ?_,
          fun h => by rw [h] at hd1; rcases he2 with h' | h' <;> omega,
          fun h => by rw [← h] at hd2; rcases he1 with h' | h' <;> omega, fun h => hab ?_⟩
        · obtain ⟨hj, ht⟩ := hcAssocClause_inj (by omega) (lt_of_lt_of_le hq1.1 h3n_le)
            (lt_of_lt_of_le hq2.1 h3n_le) hq1.2.2.1 hq2.2.2.1 h
          have hi_eq : i1 = i2 := by rw [← hq1.2.2.2, ← hq2.2.2.2, hj, ht]
          subst hi_eq
          have hqeq : (hcNcPairs x D n i1).getD r1 (0, 0) = (hcNcPairs x D n i1).getD r2 (0, 0) :=
            Prod.ext hj ht
          rw [List.getD_eq_getElem _ _ (by rw [hnc_len i1 hi1]; exact hr1),
            List.getD_eq_getElem _ _ (by rw [hnc_len i1 hi1]; exact hr2)] at hqeq
          have hr : r1 = r2 := congrArg Fin.val
            ((List.nodup_iff_injective_getElem.mp (hnc_nd i1 hi1))
              (a₁ := ⟨r1, by rw [hnc_len i1 hi1]; exact hr1⟩)
              (a₂ := ⟨r2, by rw [hnc_len i1 hi1]; exact hr2⟩) hqeq)
          subst hr; rfl
        · have h2 := hcAssocElem_hamming_ge_two (by omega) (lt_of_lt_of_le hi1 h3n_le)
            (lt_of_lt_of_le hi2 h3n_le) hr1 hr2 (fun hc => hab (by
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc; rfl))
          rw [h] at h2; simp [hcHamming_eq] at h2
      intro a ha b hb hab
      simp only [M_β2, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at ha hb
      obtain ⟨i1, hi1, rfl | rfl⟩ := ha <;> obtain ⟨i2, hi2, rfl | rfl⟩ := hb
      · exact hβ2_pair i1 hi1 0 (by omega) i2 hi2 0 (by omega) hab
      · exact hβ2_pair i1 hi1 0 (by omega) i2 hi2 1 (by omega) hab
      · exact hβ2_pair i1 hi1 1 (by omega) i2 hi2 0 (by omega) hab
      · exact hβ2_pair i1 hi1 1 (by omega) i2 hi2 1 (by omega) hab
    have hα_d : ∀ a ∈ M_α, ∀ b ∈ M_α, a ≠ b →
      a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2 := by
      intro a ha b hb hab
      obtain ⟨da, hda, rfl⟩ := List.mem_map.mp ha; obtain ⟨db, hdb, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_append.mp hda with hPa | hWa <;>
        rcases List.mem_append.mp hdb with hPb | hWb
      · simp only [hcEAlphaP_eq, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq] at hPa hPb
        obtain ⟨za, ⟨hza, hdza, _⟩, rfl⟩ := hPa; obtain ⟨zb, ⟨hzb, hdzb, _⟩, rfl⟩ := hPb
        dsimp only
        have hzne : za ≠ zb := fun h => hab (by rw [h])
        have h1 : hcDist m (hcComp m za) ≥ 7 * m - 5 := by rw [hcDist_hcComp]; omega
        have h2 : hcDist m (hcComp m zb) ≥ 7 * m - 5 := by rw [hcDist_hcComp]; omega
        exact ⟨hzne, fun h => by rw [h] at hdza; omega, fun h => by rw [← h] at hdzb; omega,
          fun h => hzne (by rw [← hcComp_hcComp m za, ← hcComp_hcComp m zb, h])⟩
      · have ia := hM_α_info _ ha; have ib := hM_α_info _ hb
        dsimp only at ia ib ⊢
        rcases ia.2.2.2 with ⟨h1, _, h2⟩ | ⟨h1, _, _⟩
        · rcases ib.2.2.2 with ⟨h1', _, _⟩ | ⟨h3, _, _, h5, _, _⟩
          · simp only [hcEAlphaW_eq, List.mem_map] at hWb; obtain ⟨q, hq, heq⟩ := hWb
            have hm1 := List.mem_filter.mp ((claim_matching hm6 hnev h3n_le).1 q hq).1
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hm1
            have : 4 * m - 3 ≤ hcDist m db.u ∧ hcDist m db.u ≤ 4 * m + 3 := by
              rw [← heq]; exact hm1.2.1
            omega
          · exact ⟨fun h => by rw [h] at h1; omega, fun h => by rw [h] at h1; omega,
                   fun h => by rw [h] at h2; omega, fun h => by rw [h] at h2; omega⟩
        · exfalso; simp only [hcEAlphaP_eq, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, decide_eq_true_eq] at hPa
          obtain ⟨za, ⟨_, hdza, _⟩, heq⟩ := hPa; rw [← heq] at h1; dsimp only at h1; omega
      · have ia := hM_α_info _ ha; have ib := hM_α_info _ hb
        dsimp only at ia ib ⊢
        rcases ib.2.2.2 with ⟨h1, _, h2⟩ | ⟨h1', _, _⟩
        · rcases ia.2.2.2 with ⟨h1', _, _⟩ | ⟨h3, h4, _, h5, h6, _⟩
          · exfalso; simp only [hcEAlphaW_eq, List.mem_map] at hWa; obtain ⟨q, hq, heq⟩ := hWa
            have hm1 := List.mem_filter.mp ((claim_matching hm6 hnev h3n_le).1 q hq).1
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hm1
            have : 4 * m - 3 ≤ hcDist m da.u ∧ hcDist m da.u ≤ 4 * m + 3 := by
              rw [← heq]; exact hm1.2.1
            omega
          · exact ⟨fun h => by rw [h] at h3; omega, fun h => by rw [h] at h4; omega,
                   fun h => by rw [h] at h5; omega, fun h => by rw [h] at h6; omega⟩
        · exfalso; simp only [hcEAlphaP_eq, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, decide_eq_true_eq] at hPb
          obtain ⟨zb, ⟨_, hdzb, _⟩, heq⟩ := hPb; rw [← heq] at h1'; dsimp only at h1'; omega
      · simp only [hcEAlphaW_eq, List.mem_map] at hWa hWb
        obtain ⟨qa, hqa, rfl⟩ := hWa; obtain ⟨qb, hqb, rfl⟩ := hWb
        exact (claim_matching hm6 hnev h3n_le).2.1 qa hqa qb hqb (fun h => hab (by rw [h]))
    have hβ1_β2 : ∀ a ∈ M_β1, ∀ b ∈ M_β2, a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2 := by
      have hpair : ∀ j1 ∈ JcovL, ∀ t1 < 3, ∀ i2 < 3 * n, ∀ r2 < 2,
          hcAssocClause m j1 t1 ≠
            hcAssocClause m ((hcNcPairs x D n i2).getD r2 (0, 0)).1
              ((hcNcPairs x D n i2).getD r2 (0, 0)).2 := by
        intro j1 hj1 t1 ht1 i2 hi2 r2 hr2 h
        have jl1 := List.mem_range.mp (List.mem_filter.mp hj1).1
        have hD1 := of_decide_eq_true (List.mem_filter.mp hj1).2
        have q2 := hnc_mem i2 hi2 r2 hr2
        obtain ⟨hj_eq, _⟩ := hcAssocClause_inj (by omega) (lt_of_lt_of_le jl1 h3n_le)
          (lt_of_lt_of_le q2.1 h3n_le) ht1 q2.2.2.1 h
        exact q2.2.1 (hj_eq ▸ hD1)
      intro a ha b hb
      have info1 := hM_β1_info a ha; have info2 := hM_β2_info b hb
      refine ⟨fun h => ?_,
        fun h => by rw [h] at info1; rcases info2.2.2.2.1 with h' | h' <;> omega,
        fun h => by rw [h] at info1; omega,
        fun h => by rw [h] at info1; rcases info2.2.2.2.1 with h' | h' <;> omega⟩
      simp only [M_β1, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ha
      simp only [M_β2, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hb
      obtain ⟨j1, hj1, rfl | rfl | rfl⟩ := ha <;> obtain ⟨i2, hi2, rfl | rfl⟩ := hb
      · exact hpair j1 hj1 0 (by omega) i2 hi2 0 (by omega) h
      · exact hpair j1 hj1 0 (by omega) i2 hi2 1 (by omega) h
      · exact hpair j1 hj1 1 (by omega) i2 hi2 0 (by omega) h
      · exact hpair j1 hj1 1 (by omega) i2 hi2 1 (by omega) h
      · exact hpair j1 hj1 2 (by omega) i2 hi2 0 (by omega) h
      · exact hpair j1 hj1 2 (by omega) i2 hi2 1 (by omega) h
    simp only [E_all, List.mem_append] at hp1 hp2
    rcases hp1 with ((h1 | h1) | h1) | h1 <;> rcases hp2 with ((h2 | h2) | h2) | h2
    · exact hP_d _ h1 _ h2 hne
    · have a1 := hM_P_info _ h1; have a2 := hM_β1_info _ h2
      exact ⟨by intro h; rw [h] at a1; omega, by intro h; rw [h] at a1; omega,
        by intro h; rw [h] at a1; omega, by intro h; rw [h] at a1; omega⟩
    · have a1 := hM_P_info _ h1; have a2 := hM_β2_info _ h2
      exact ⟨by intro h; rw [h] at a1; omega,
        by intro h; rw [h] at a1; rcases a2.2.2.2.1 with h' | h' <;> omega,
        by intro h; rw [h] at a1; omega,
        by intro h; rw [h] at a1; rcases a2.2.2.2.1 with h' | h' <;> omega⟩
    · have a1 := hM_P_info _ h1; have a2 := hM_α_info _ h2
      rcases a2.2.2.2 with ⟨h21, h2P, h22⟩ | ⟨h21, _, _, h23, _, _⟩
      · exact ⟨fun h => h2P (h ▸ a1.2.2.2.2), fun h => by rw [h] at a1; omega,
        fun h => by rw [h] at a1; omega, fun h => by rw [h] at a1; omega⟩
      · exact ⟨fun h => by rw [h] at a1; omega, fun h => by rw [h] at a1; omega,
        fun h => by rw [h] at a1; omega, fun h => by rw [h] at a1; omega⟩
    · have a1 := hM_β1_info _ h1; have a2 := hM_P_info _ h2
      exact ⟨by intro h; rw [h] at a1; omega, by intro h; rw [h] at a1; omega,
        by intro h; rw [h] at a1; omega, by intro h; rw [h] at a1; omega⟩
    · exact hβ1_d _ h1 _ h2 hne
    · exact hβ1_β2 _ h1 _ h2
    · have a1 := hM_β1_info _ h1; have a2 := hM_α_info _ h2
      rcases a2.2.2.2 with ⟨h21, _, h22⟩ | ⟨h21, _, h2ex1, h23, _, h2ex2⟩
      · exact ⟨fun h => by rw [h] at a1; omega, fun h => by rw [h] at a1; omega,
        fun h => by rw [h] at a1; omega, fun h => by rw [h] at a1; omega⟩
      · exact ⟨fun h => by rw [h] at a1; omega, fun h => by rw [h] at a1; omega,
        fun h => h2ex1 (h ▸ a1.2.2.2.2), fun h => h2ex2 (h ▸ a1.2.2.2.2)⟩
    · have a1 := hM_β2_info _ h1; have a2 := hM_P_info _ h2
      exact ⟨by intro h; rw [h] at a1; omega, by intro h; rw [h] at a1; omega,
        by intro h; rcases a1.2.2.2.1 with h' | h' <;> rw [h] at h' <;> omega,
        by intro h; rcases a1.2.2.2.1 with h' | h' <;> rw [h] at h' <;> omega⟩
    · have := hβ1_β2 _ h2 _ h1
      exact ⟨this.1.symm, this.2.2.1.symm, this.2.1.symm, this.2.2.2.symm⟩
    · exact hβ2_d _ h1 _ h2 hne
    · have a1 := hM_β2_info _ h1; have a2 := hM_α_info _ h2
      rcases a2.2.2.2 with ⟨h21, _, h22⟩ | ⟨h21, _, h2ex1, h23, _, h2ex2⟩
      · exact ⟨fun h => by rw [h] at a1; omega, fun h => by rw [h] at a1; omega,
        fun h => by rcases a1.2.2.2.1 with h' | h' <;> rw [h] at h' <;> omega,
        fun h => by rcases a1.2.2.2.1 with h' | h' <;> rw [h] at h' <;> omega⟩
      · exact ⟨fun h => by rw [h] at a1; omega, fun h => by rw [h] at a1; omega,
        fun h => h2ex1 (h ▸ a1.2.2.2.2), fun h => h2ex2 (h ▸ a1.2.2.2.2)⟩
    · have a1 := hM_α_info _ h1; have a2 := hM_P_info _ h2
      rcases a1.2.2.2 with ⟨h11, h1P, h12⟩ | ⟨h11, _, _, h13, _, _⟩
      · exact ⟨fun h => h1P (h ▸ a2.2.2.2.2), fun h => by rw [h] at h11; omega,
        fun h => by rw [h] at h12; omega, fun h => by rw [h] at h12; omega⟩
      · exact ⟨fun h => by rw [h] at h11; omega, fun h => by rw [h] at h11; omega,
        fun h => by rw [h] at h13; omega, fun h => by rw [h] at h13; omega⟩
    · have a1 := hM_α_info _ h1; have a2 := hM_β1_info _ h2
      rcases a1.2.2.2 with ⟨h11, _, h12⟩ | ⟨h11, _, h1ex1, h13, _, h1ex2⟩
      · exact ⟨fun h => by rw [h] at h11; omega, fun h => by rw [h] at h11; omega,
        fun h => by rw [h] at h12; omega, fun h => by rw [h] at h12; omega⟩
      · exact ⟨fun h => by rw [h] at h11; omega, fun h => h1ex1 (h ▸ a2.2.2.2.2),
        fun h => by rw [h] at h13; omega, fun h => h1ex2 (h ▸ a2.2.2.2.2)⟩
    · have a1 := hM_α_info _ h1; have a2 := hM_β2_info _ h2
      rcases a1.2.2.2 with ⟨h11, _, h12⟩ | ⟨h11, _, h1ex1, h13, _, h1ex2⟩
      · exact ⟨fun h => by rw [h] at h11; omega, fun h => by rw [h] at h11; omega,
        fun h => by rw [h] at h12; omega, fun h => by rw [h] at h12; omega⟩
      · exact ⟨fun h => by rw [h] at h11; omega, fun h => h1ex1 (h ▸ a2.2.2.2.2),
        fun h => by rw [h] at h13; omega, fun h => h1ex2 (h ▸ a2.2.2.2.2)⟩
    · exact hα_d _ h1 _ h2 hne

private theorem hc_forward_demands_nodup {x : RXC3Instance} {m n : ℕ} {α β : ℚ}
    (hm6 : 6 ≤ m) (hnev : n % 2 = 0) (h3n_le : 3 * n ≤ 2 ^ m) :
    let eα := hcEAlpha (2 ^ (8 * m)) m n α
    let eβ := hcEBeta x m n β
    let e1 := hcEOne m n
    ((eα ++ eβ ++ e1).map fun d => (d.u, d.v)).Nodup ∧ eα.length ≤ 2 ^ (8 * m) := by
  intro eα eβ e1
  have hnd_eα : (eα.map fun d => (d.u, d.v)).Nodup := by
    simp only [eα, hcEAlpha_eq]
    rw [List.map_append, List.nodup_append]
    refine ⟨?_, ?_, fun p hp1 q hp2 heq => ?_⟩
    · simp only [hcEAlphaP_eq, List.map_map]
      exact (List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).1
    · simp only [hcEAlphaW_eq, List.map_map]
      exact (hc_matchingPairs_nodup m n).map fun _ _ h =>
        Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
    · subst heq
      obtain ⟨d1, hd1, rfl⟩ := List.mem_map.mp hp1
      obtain ⟨d2, hd2, heq2⟩ := List.mem_map.mp hp2
      simp only [hcEAlphaP_eq, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq] at hd1
      obtain ⟨z, ⟨_, hdz, _⟩, rfl⟩ := hd1
      simp only [hcEAlphaW_eq, List.mem_map] at hd2; obtain ⟨q, hq, rfl⟩ := hd2
      have hm1 := List.mem_filter.mp ((claim_matching hm6 hnev h3n_le).1 q hq).1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm1
      have hfst := (Prod.mk.inj heq2).1; dsimp only at hfst; rw [← hfst] at hdz; omega
  have hnd_eβ : (eβ.map fun d => (d.u, d.v)).Nodup := by
    simp only [eβ, hcEBeta_eq, List.map_flatMap]; rw [List.nodup_flatMap]
    refine ⟨fun j hj => ?_,
      List.nodup_range.pairwise_of_forall_ne fun j1 h1 j2 h2 hne p hp1 hp2 => ?_⟩
    · rw [List.mem_range] at hj
      have hne_u : ∀ t1 < 3, ∀ t2 < 3, t1 ≠ t2 → hcAssocClause m j t1 ≠ hcAssocClause m j t2 :=
        fun t1 ht1 t2 ht2 hne heq => hne (hcAssocClause_inj (by omega)
          (lt_of_lt_of_le hj h3n_le) (lt_of_lt_of_le hj h3n_le) ht1 ht2 heq).2
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
      exact ⟨⟨fun h => hne_u 0 (by omega) 1 (by omega) (by omega) (Prod.mk.inj h).1,
              fun h => hne_u 0 (by omega) 2 (by omega) (by omega) (Prod.mk.inj h).1⟩,
             fun h => hne_u 1 (by omega) 2 (by omega) (by omega) (Prod.mk.inj h).1⟩
    · rw [List.mem_range] at h1 h2
      have hne_j : ∀ t1 < 3, ∀ t2 < 3, hcAssocClause m j1 t1 ≠ hcAssocClause m j2 t2 :=
        fun t1 ht1 t2 ht2 heq => hne (hcAssocClause_inj (by omega)
          (lt_of_lt_of_le h1 h3n_le) (lt_of_lt_of_le h2 h3n_le) ht1 ht2 heq).1
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
      rcases hp1 with rfl | rfl | rfl <;> rcases hp2 with h | h | h
      · exact hne_j 0 (by omega) 0 (by omega) (Prod.mk.inj h).1
      · exact hne_j 0 (by omega) 1 (by omega) (Prod.mk.inj h).1
      · exact hne_j 0 (by omega) 2 (by omega) (Prod.mk.inj h).1
      · exact hne_j 1 (by omega) 0 (by omega) (Prod.mk.inj h).1
      · exact hne_j 1 (by omega) 1 (by omega) (Prod.mk.inj h).1
      · exact hne_j 1 (by omega) 2 (by omega) (Prod.mk.inj h).1
      · exact hne_j 2 (by omega) 0 (by omega) (Prod.mk.inj h).1
      · exact hne_j 2 (by omega) 1 (by omega) (Prod.mk.inj h).1
      · exact hne_j 2 (by omega) 2 (by omega) (Prod.mk.inj h).1
  have hnd_e1 : (e1.map fun d => (d.u, d.v)).Nodup := by
    simp only [e1, hcEOne_eq, List.map_map]
    exact List.nodup_range.map_on fun i1 h1 i2 h2 heq =>
      hcElem_inj (lt_of_lt_of_le (List.mem_range.mp h1) h3n_le)
        (lt_of_lt_of_le (List.mem_range.mp h2) h3n_le) (Prod.mk.inj heq).2
  have hD_nd : ((eα ++ eβ ++ e1).map fun d => (d.u, d.v)).Nodup := by
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨hnd_eα, hnd_eβ, fun p hp1 q hp2 heq => ?_⟩, hnd_e1, fun p hp1 q hp2 heq => ?_⟩
    · subst heq
      obtain ⟨d1, hd1, rfl⟩ := List.mem_map.mp hp1
      obtain ⟨d2, hd2, heq2⟩ := List.mem_map.mp hp2
      have i1 := hc_eAlpha_info hm6 hnev h3n_le hd1
      have hd2u := hc_eBeta_dist hm6 h3n_le hd2
      have hfst := (Prod.mk.inj heq2).1; rw [hfst] at hd2u
      rcases i1.2.2.2.2 with ⟨h1, _, _⟩ | ⟨h1, _, _, _, _, _⟩ <;> omega
    · subst heq
      obtain ⟨d2, hd2, heq2⟩ := List.mem_map.mp hp2
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd2; rw [List.mem_range] at hi
      rcases List.mem_append.mp hp1 with h1 | h2
      · obtain ⟨d1, hd1, h1'⟩ := List.mem_map.mp h1
        have i1 := hc_eAlpha_info hm6 hnev h3n_le hd1
        have heq' := h1'.trans heq2.symm
        have hu1 := (Prod.mk.inj heq').1; have hv1 := (Prod.mk.inj heq').2
        dsimp only at hu1 hv1
        rcases i1.2.2.2.2 with ⟨_, _, h12⟩ | ⟨h11, _, _, _, _, _⟩
        · have := (hcElem_dist (m := m) (lt_of_lt_of_le hi h3n_le)).2; rw [← hv1] at this; omega
        · rw [hu1, hcDist_hcRoot] at h11; omega
      · obtain ⟨d1, hd1, h1'⟩ := List.mem_map.mp h2
        have hd1u := hc_eBeta_dist hm6 h3n_le hd1
        have hfst := (Prod.mk.inj (h1'.trans heq2.symm)).1
        dsimp only at hfst; rw [hfst, hcDist_hcRoot] at hd1u; omega
  have hα_len_le : eα.length ≤ 2 ^ (8 * m) := by
    have hnd : (eα.map Demand.u).Nodup := by
      simp only [eα, hcEAlpha_eq]
      rw [List.map_append, List.nodup_append]
      refine ⟨?_, ?_, fun u hu1 v hu2 heq => ?_⟩
      · simp only [hcEAlphaP_eq, List.map_map, Function.comp_def]
        simpa using List.nodup_range.filter _
      · simp only [hcEAlphaW_eq, List.map_map]
        refine (hc_matchingPairs_nodup m n).map_on fun p1 hp1 p2 hp2 hfst => ?_
        by_contra hne; exact ((claim_matching hm6 hnev h3n_le).2.1 p1 hp1 p2 hp2 hne).1 hfst
      · subst heq
        obtain ⟨d1, hd1, rfl⟩ := List.mem_map.mp hu1
        obtain ⟨d2, hd2, heq2⟩ := List.mem_map.mp hu2
        simp only [hcEAlphaP_eq, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq] at hd1
        obtain ⟨z, ⟨_, hdz, _⟩, rfl⟩ := hd1
        simp only [hcEAlphaW_eq, List.mem_map] at hd2; obtain ⟨q, hq, rfl⟩ := hd2
        have hm1 := List.mem_filter.mp ((claim_matching hm6 hnev h3n_le).1 q hq).1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hm1
        dsimp only at heq2; rw [← heq2] at hdz; omega
    rw [← List.length_map (f := Demand.u), ← List.toFinset_card_of_nodup hnd]
    calc (eα.map Demand.u).toFinset.card
        ≤ (Finset.range (2 ^ (8 * m))).card := Finset.card_le_card fun u hu => by
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
          exact Finset.mem_range.mpr (hc_eAlpha_info hm6 hnev h3n_le hd).1
      _ = 2 ^ (8 * m) := Finset.card_range _
  exact ⟨hD_nd, hα_len_le⟩

private theorem hc_forward_route {x : RXC3Instance} {D : Finset (List ℕ)} {m n : ℕ}
    {μ α β : ℚ} {N : Finset (ℕ × ℕ)}
    (hwf : x.IsWellFormed) (hn_eq : n = x.n) (hnev : n % 2 = 0) (hm6 : 6 ≤ m)
    (h3n_le : 3 * n ≤ 2 ^ m) (hD_sub : ∀ c ∈ D, c ∈ x.clauses)
    (hD_cov : ∀ u < 3 * x.n, (D.filter (u ∈ ·)).card = 1)
    (hN_mem : ∀ p ∈
      ((List.range n).map fun k => (hcPort m k, hcClause m ((hcJcovL x D n).getD k 0))) ++
      ((hcJcovL x D n).flatMap fun j =>
        let c := x.clauses.getD j []
        [(hcAssocClause m j 0, hcElem m (c.getD 0 0)),
         (hcAssocClause m j 1, hcElem m (c.getD 1 0)),
         (hcAssocClause m j 2, hcElem m (c.getD 2 0))]) ++
      ((List.range (3 * n)).flatMap fun i =>
        let nc := hcNcPairs x D n i
        [(hcAssocClause m (nc.getD 0 (0, 0)).1 (nc.getD 0 (0, 0)).2, hcAssocElem m i 0),
         (hcAssocClause m (nc.getD 1 (0, 0)).1 (nc.getD 1 (0, 0)).2, hcAssocElem m i 1)]) ++
      ((hcEAlpha (2 ^ (8 * m)) m n α).map fun d => (d.u, d.v)),
      (singleSwitchHybrid (hypercubeGraph (8 * m)) 1).HasDynamicLink N p.1 p.2) :
    let G := singleSwitchHybrid (hypercubeGraph (8 * m)) 1
    let eα := hcEAlpha (2 ^ (8 * m)) m n α
    let eβ := hcEBeta x m n β
    let e1 := hcEOne m n
    ∀ d ∈ eα ++ eβ ++ e1, ∃ p : List AugmentedStep,
      FlowPath.IsValid G N d.u d.v p ∧ FlowPath.SatisfiesBounds 3 ⊤ ⊤ p ∧
      FlowPath.weight G μ d.u p =
        if d ∈ eα then μ
        else if d ∈ eβ then
          (if ∃ j < 3 * n, x.clauses.getD j [] ∈ D ∧
            ∃ t < 3, d.u = hcAssocClause m j t then μ else 1 + μ)
        else (m : ℚ) + 1 + 2 * μ := by
  classical
  intro G eα eβ e1 d hd
  obtain ⟨hJcov_len, hnc_len, _, hnc_mem⟩ :=
    hc_exactCover_props hwf hn_eq hD_sub hD_cov
  rcases List.mem_append.mp hd with hαβ | h1m
  · rcases List.mem_append.mp hαβ with hαm | hβm
    · have hdl : G.HasDynamicLink N d.u d.v := hN_mem (d.u, d.v)
        (List.mem_append_right _ (List.mem_map.mpr ⟨d, hαm, rfl⟩))
      exact ⟨[⟨d.v, true⟩], ⟨hdl, rfl⟩, ⟨by simp, le_top, le_top⟩,
        by simp [ hαm]⟩
    · have hnotα : d ∉ eα := fun hc => by
        have i1 := hc_eAlpha_info hm6 hnev h3n_le hc
        have hd_u := hc_eBeta_dist hm6 h3n_le hβm
        rcases i1.2.2.2.2 with ⟨h1, _, _⟩ | ⟨h1, _, _, _, _, _⟩ <;> omega
      have hroute_β : ∀ j < 3 * n, ∀ t < 3,
          let u := hcAssocClause m j t
          let i := (x.clauses.getD j []).getD t 0
          ∃ p : List AugmentedStep,
            FlowPath.IsValid G N u (hcElem m i) p ∧ FlowPath.SatisfiesBounds 3 ⊤ ⊤ p ∧
            FlowPath.weight G μ u p =
              if x.clauses.getD j [] ∈ D then μ else 1 + μ := by
        intro j hj t ht u i
        have hc := hwf.2.2.2.1 (x.clauses.getD j [])
          (hc_getD_mem_of_lt (by rw [hwf.2.1, ← hn_eq]; exact hj))
        have hi : i < 3 * n := by
          rw [hn_eq]; exact hc.2.2 _ (hc_getD_mem_of_lt (by rw [hc.1]; exact ht))
        by_cases hjD : x.clauses.getD j [] ∈ D
        · have hdl : G.HasDynamicLink N u (hcElem m i) := by
            have hmp : (u, hcElem m i) ∈ (hcJcovL x D n).flatMap fun j =>
                let c := x.clauses.getD j []
                [(hcAssocClause m j 0, hcElem m (c.getD 0 0)),
                 (hcAssocClause m j 1, hcElem m (c.getD 1 0)),
                 (hcAssocClause m j 2, hcElem m (c.getD 2 0))] := by
              rw [List.mem_flatMap]
              refine ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hj, decide_eq_true hjD⟩, ?_⟩
              have ht012 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
              rcases ht012 with rfl | rfl | rfl <;> simp [u, i]
            exact hN_mem _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ hmp)))
          exact ⟨[⟨hcElem m i, true⟩], ⟨hdl, rfl⟩,
            ⟨by simp, le_top, le_top⟩,
            by simp only [hjD, ↓reduceIte, FlowPath.weight_nil, FlowPath.weight_cons, add_zero]⟩
        · have hmem_nc : (j, t) ∈ hcNcPairs x D n i := by
            simp only [hcNcPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
              List.mem_range, decide_eq_true_eq]
            exact ⟨j, ⟨hj, hjD⟩, t, ⟨ht, rfl⟩, rfl⟩
          have hr_lt := List.idxOf_lt_length_of_mem hmem_nc
          rw [hnc_len i hi] at hr_lt
          set r := (hcNcPairs x D n i).idxOf (j, t)
          have hr_eq : (hcNcPairs x D n i).getD r (0, 0) = (j, t) := by
            rw [List.getD_eq_getElem _ _ (by rw [hnc_len i hi]; exact hr_lt), List.getElem_idxOf]
          have hr01 : r = 0 ∨ r = 1 := by omega
          have hdl : G.HasDynamicLink N u (hcAssocElem m i r) := by
            have hmp : (u, hcAssocElem m i r) ∈ (List.range (3 * n)).flatMap fun i =>
                let nc := hcNcPairs x D n i
                [(hcAssocClause m (nc.getD 0 (0, 0)).1 (nc.getD 0 (0, 0)).2, hcAssocElem m i 0),
                 (hcAssocClause m (nc.getD 1 (0, 0)).1 (nc.getD 1 (0, 0)).2,
                  hcAssocElem m i 1)] := by
              simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
                or_false]
              refine ⟨i, hi, ?_⟩
              rcases hr01 with hr' | hr'
              · left
                have h0 : (hcNcPairs x D n i).getD 0 (0, 0) = (j, t) := by
                  have := hr_eq; rwa [hr'] at this
                rw [h0, hr']
              · right
                have h1 : (hcNcPairs x D n i).getD 1 (0, 0) = (j, t) := by
                  have := hr_eq; rwa [hr'] at this
                rw [h1, hr']
            exact hN_mem _ (List.mem_append_left _ (List.mem_append_right _ hmp))
          have hst : ∃ w, G.HasStaticLink (hcAssocElem m i r) (hcElem m i) w := by
            rw [hasStaticLink_hypercube_iff]
            have h1 := hcAssocElem_dist (by omega) (lt_of_lt_of_le hi h3n_le) hr_lt
            have h2 := hcElem_dist (m := m) (lt_of_lt_of_le hi h3n_le)
            refine ⟨h1.1, h2.1, ?_⟩
            rw [hcHamming_symm]
            simp only [hcHamming_eq, hcAssocElem_eq]
            have hset : ((List.range (8 * m)).filter fun k =>
                (hcElem m i).testBit k != ((hcElem m i) ^^^ 2 ^ r).testBit k).toFinset = {r} := by
              ext k; simp only [List.mem_toFinset, List.mem_filter, List.mem_range,
                Finset.mem_singleton, Nat.testBit_xor, Nat.testBit_two_pow]
              exact ⟨fun ⟨_, h⟩ => by by_contra hne; simp [Ne.symm hne] at h,
                fun h => by subst h; exact ⟨by omega, by simp⟩⟩
            rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), hset,
              Finset.card_singleton]
          have hwt1 : (G.staticLinkWeight? (hcAssocElem m i r) (hcElem m i)).getD 0 = 1 :=
            hc_staticLinkWeight_one hst.choose_spec
          exact ⟨[⟨hcAssocElem m i r, true⟩, ⟨hcElem m i, false⟩],
            ⟨hdl, hst, rfl⟩, ⟨by simp, le_top, le_top⟩,
            by simp only [hjD, ↓reduceIte, FlowPath.weight_nil, FlowPath.weight_cons, hwt1,
              Bool.false_eq_true, add_zero]
               ring⟩
      have hif_β : ∀ j < 3 * n, ∀ t < 3,
          ∀ [Decidable (∃ j' < 3 * n, x.clauses.getD j' [] ∈ D ∧
            ∃ t' < 3, hcAssocClause m j t = hcAssocClause m j' t')],
          (if x.clauses.getD j [] ∈ D then μ else 1 + μ) =
          (if ∃ j' < 3 * n, x.clauses.getD j' [] ∈ D ∧
            ∃ t' < 3, hcAssocClause m j t = hcAssocClause m j' t' then μ else 1 + μ) := by
        intro j hj t ht _
        by_cases hjD : x.clauses.getD j [] ∈ D
        · have hex : ∃ j' < 3 * n, x.clauses.getD j' [] ∈ D ∧
              ∃ t' < 3, hcAssocClause m j t = hcAssocClause m j' t' := ⟨j, hj, hjD, t, ht, rfl⟩
          simp only [hjD, hex, ↓reduceIte]
        · have hnotex : ¬ (∃ j' < 3 * n, x.clauses.getD j' [] ∈ D ∧
              ∃ t' < 3, hcAssocClause m j t = hcAssocClause m j' t') := by
            rintro ⟨j', hj', hj'D, t', ht', heq⟩
            obtain ⟨rfl, _⟩ := hcAssocClause_inj (by omega) (lt_of_lt_of_le hj h3n_le)
              (lt_of_lt_of_le hj' h3n_le) ht ht' heq
            exact hjD hj'D
          simp only [hjD, hnotex, ↓reduceIte]
      have hβm0 := hβm
      simp only [eβ, hcEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hβm
      obtain ⟨j, hj, rfl | rfl | rfl⟩ := hβm
      · obtain ⟨p, hv, hb, hw⟩ := hroute_β j hj 0 (by omega)
        exact ⟨p, hv, hb, by rw [hw, hif_β j hj 0 (by omega)]; simp only [hnotα, hβm0, ↓reduceIte]⟩
      · obtain ⟨p, hv, hb, hw⟩ := hroute_β j hj 1 (by omega)
        exact ⟨p, hv, hb, by rw [hw, hif_β j hj 1 (by omega)]; simp only [hnotα, hβm0, ↓reduceIte]⟩
      · obtain ⟨p, hv, hb, hw⟩ := hroute_β j hj 2 (by omega)
        exact ⟨p, hv, hb, by rw [hw, hif_β j hj 2 (by omega)]; simp only [hnotα, hβm0, ↓reduceIte]⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1m; rw [List.mem_range] at hi
    have hnotα : ⟨hcRoot m, hcElem m i, 1⟩ ∉ eα := fun hc => by
      have hinfo := hc_eAlpha_info hm6 hnev h3n_le hc
      dsimp only at hinfo
      have he := (hcElem_dist (m := m) (lt_of_lt_of_le hi h3n_le)).2
      rcases hinfo.2.2.2.2 with ⟨_, _, h2⟩ | ⟨h1, _, _, _, _, _⟩
      · omega
      · rw [hcDist_hcRoot] at h1; omega
    have hnotβ : ⟨hcRoot m, hcElem m i, 1⟩ ∉ eβ := fun hc => by
      have hd := hc_eBeta_dist hm6 h3n_le hc
      rw [hcDist_hcRoot] at hd; omega
    obtain ⟨c, hc_mem⟩ :=
      Finset.card_pos.mp (by rw [hD_cov i (hn_eq ▸ hi)]; omega : 0 < (D.filter (i ∈ ·)).card)
    obtain ⟨hcD, hic⟩ := Finset.mem_filter.mp hc_mem
    obtain ⟨j, hj_len, rfl⟩ := List.mem_iff_getElem.mp (hD_sub c hcD)
    have hj : j < 3 * n := by rw [hn_eq, ← hwf.2.1]; exact hj_len
    have hj_cov : j ∈ hcJcovL x D n :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hj,
        decide_eq_true (by rw [List.getD_eq_getElem _ _ hj_len]; exact hcD)⟩
    set k := (hcJcovL x D n).idxOf j
    have hk : k < n := by rw [← hJcov_len]; exact List.idxOf_lt_length_of_mem hj_cov
    have hjk : (hcJcovL x D n).getD k 0 = j := by
      rw [List.getD_eq_getElem _ _ (by rw [hJcov_len]; exact hk), List.getElem_idxOf]
    obtain ⟨t, ht_len, hit⟩ := List.mem_iff_getElem.mp hic
    have hcl := hwf.2.2.2.1 (x.clauses[j]'hj_len) (List.getElem_mem hj_len)
    have ht : t < 3 := by omega
    have hget_t : (x.clauses.getD j []).getD t 0 = i := by
      rw [List.getD_eq_getElem _ _ hj_len, List.getD_eq_getElem _ _ ht_len, hit]
    obtain ⟨sp, hsp_v, hsp_st, _, hsp_len⟩ := hc_static_walk_exists (m := m) (N := N)
      (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)
      (hcPort_dist (m := m) (lt_of_lt_of_le hk (by omega))).1
    change FlowPath.IsValid G N (hcRoot m) (hcPort m k) sp at hsp_v
    change sp.length = hcHamming m (hcRoot m) (hcPort m k) at hsp_len
    have hsp_len_m : sp.length = m := by
      rw [hsp_len, hcHamming_hcRoot, (hcPort_dist (m := m) (lt_of_lt_of_le hk (by omega))).2]
    have hdl_pc : G.HasDynamicLink N (hcPort m k) (hcClause m j) := by
      rw [← hjk]; exact hN_mem _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))))
    have hst_cc : ∃ w, G.HasStaticLink (hcClause m j) (hcAssocClause m j t) w := by
      rw [hasStaticLink_hypercube_iff]
      refine ⟨(hcClause_dist (m := m) (lt_of_lt_of_le hj h3n_le)).1,
              (hcAssocClause_dist (by omega) (lt_of_lt_of_le hj h3n_le) ht).1, ?_⟩
      simp only [hcHamming_eq, hcAssocClause_eq]
      have hset : ((List.range (8 * m)).filter fun r =>
          (hcClause m j).testBit r != ((hcClause m j) ^^^ 2 ^ t).testBit r).toFinset = {t} := by
        ext r; simp only [List.mem_toFinset, List.mem_filter, List.mem_range,
          Finset.mem_singleton, Nat.testBit_xor, Nat.testBit_two_pow]
        exact ⟨fun ⟨_, h⟩ => by by_contra hne; simp [Ne.symm hne] at h,
          fun h => by subst h; exact ⟨by omega, by simp⟩⟩
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), hset,
        Finset.card_singleton]
    have hdl_cx : G.HasDynamicLink N (hcAssocClause m j t) (hcElem m i) := by
      have hmp : (hcAssocClause m j t, hcElem m i) ∈ (hcJcovL x D n).flatMap fun j =>
          let c := x.clauses.getD j []
          [(hcAssocClause m j 0, hcElem m (c.getD 0 0)),
           (hcAssocClause m j 1, hcElem m (c.getD 1 0)),
           (hcAssocClause m j 2, hcElem m (c.getD 2 0))] := by
        rw [List.mem_flatMap]; refine ⟨j, hj_cov, ?_⟩
        dsimp only; simp only [List.mem_cons, List.not_mem_nil, or_false]
        have ht012 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
        rcases ht012 with rfl | rfl | rfl
        · left; rw [hget_t]
        · right; left; rw [hget_t]
        · right; right; rw [hget_t]
      exact hN_mem _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ hmp)))
    let p := sp ++ [⟨hcClause m j, true⟩, ⟨hcAssocClause m j t, false⟩, ⟨hcElem m i, true⟩]
    refine ⟨p, FlowPath.isValid_append hsp_v ⟨hdl_pc, hst_cc, hdl_cx, rfl⟩,
      ⟨?_, le_top, le_top⟩, ?_⟩
    · have halt_p : FlowPath.alternations p ≤ 3 := by
        have haux : ∀ (A : List AugmentedStep), (∀ s ∈ A, s.isDynamic = false) →
            FlowPath.alternations (A ++ [⟨hcClause m j, true⟩, ⟨hcAssocClause m j t, false⟩,
              ⟨hcElem m i, true⟩]) ≤ 3 := by
          intro A hA; induction A with
          | nil => simp
          | cons a as ih =>
            have ha := hA a List.mem_cons_self
            cases as with
            | nil => simp [ ha]
            | cons y ys =>
              have hy := hA y (List.mem_cons_of_mem _ List.mem_cons_self)
              have := ih (fun z hz => hA z (List.mem_cons_of_mem _ hz))
              simpa [ ha, hy] using this
        exact haux sp hsp_st
      exact_mod_cast halt_p
    · rw [FlowPath.weight_append]
      have hend : FlowPath.endpoint (hcRoot m) sp = hcPort m k := by
        have haux : ∀ (cur : ℕ) (q : List AugmentedStep),
            FlowPath.IsValid G N cur (hcPort m k) q → FlowPath.endpoint cur q = hcPort m k := by
          intro cur q hq; induction q generalizing cur with
          | nil => exact hq | cons s rs ih => exact ih s.next hq.2
        exact haux (hcRoot m) sp hsp_v
      have hw_sp : FlowPath.weight G μ (hcRoot m) sp = (m : ℚ) := by
        rw [hc_weight_eq_counts hsp_v,
          List.filter_eq_self.mpr (fun s hs => by simp [hsp_st s hs]),
          List.filter_eq_nil_iff.mpr (fun s hs => by simp [hsp_st s hs]), hsp_len_m]; simp
      have hwt1 : (G.staticLinkWeight? (hcClause m j) (hcAssocClause m j t)).getD 0 = 1 :=
        hc_staticLinkWeight_one hst_cc.choose_spec
      rw [hend, hw_sp]; simp only [FlowPath.weight_nil, FlowPath.weight_cons, hwt1, hnotα, hnotβ,
        ↓reduceIte,
        Bool.false_eq_true]; ring

private theorem hc_size_bounds {m n M βn αn eα_len : ℕ} {μ : ℚ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hm6 : 6 ≤ m) (h3n_le : 3 * n ≤ 2 ^ m)
    (hm_le_3n : m ≤ 3 * n) (hM1 : 1 ≤ M) (hα_len_le : eα_len ≤ 2 ^ (8 * m))
    (hβ : βn = 3 * n * (m + 3) * M)
    (hα : αn = M * (15 * n * βn + 9 * n * n + 9 * n + 1)) :
    12 * n ≤ 2 ^ (8 * m) ∧
    (αn : ℚ) ≤ 20 * (M : ℚ) ^ 2 * ((2 ^ (8 * m) : ℕ) : ℚ) ^ 2 ∧
    (3 * (n : ℚ) * μ * (βn : ℚ) + 6 * (n : ℚ) * (μ + 1) * (βn : ℚ)) +
      (eα_len : ℚ) * μ * (αn : ℚ) + 3 * (n : ℚ) * ((m : ℚ) + 1 + 2 * μ) ≤
      40 * (M : ℚ) ^ 2 * ((2 ^ (8 * m) : ℕ) : ℚ) ^ 3 := by
  have h2m_ge_64 : 64 ≤ 2 ^ m := by
    have : 2 ^ 6 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm6; omega
  have h12n_le : 12 * n ≤ 2 ^ (8 * m) := by
    have : 12 * n ≤ 4 * 2 ^ m := by omega
    have : 4 * 2 ^ m ≤ 2 ^ m * 2 ^ m := by nlinarith
    have h2 : 2 ^ m * 2 ^ m = 2 ^ (2 * m) := by rw [← Nat.pow_add, two_mul]
    have h3 : 2 ^ (2 * m) ≤ 2 ^ (8 * m) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hα_le_N : (αn : ℚ) ≤ 20 * (M : ℚ) ^ 2 * ((2 ^ (8 * m) : ℕ) : ℚ) := by
    have h1 : βn ≤ 2 * 2 ^ m * 2 ^ m * M := by
      have hm_lt : m + 3 ≤ 2 * 2 ^ m := by
        have : m < 2 ^ m := Nat.lt_two_pow_self; omega
      calc βn = (3 * n * (m + 3)) * M := hβ
        _ ≤ (2 ^ m * (2 * 2 ^ m)) * M :=
          Nat.mul_le_mul_right M (Nat.mul_le_mul h3n_le hm_lt)
        _ = 2 * 2 ^ m * 2 ^ m * M := by ring
    have h2 : 15 * n * βn + 9 * n * n + 9 * n + 1 ≤ 20 * (2 ^ m) ^ 3 * M := by
      have h15 : 15 * n * βn ≤ 10 * (2 ^ m) ^ 3 * M :=
        calc 15 * n * βn = 5 * (3 * n) * βn := by ring
          _ ≤ 5 * 2 ^ m * (2 * 2 ^ m * 2 ^ m * M) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 5 h3n_le) h1
          _ = 10 * (2 ^ m) ^ 3 * M := by ring
      have hsq : 9 * n * n + 9 * n + 1 ≤ (2 ^ m) ^ 3 * M := by
        have h9n2 : 9 * n * n ≤ 2 ^ m * 2 ^ m :=
          calc 9 * n * n = (3 * n) * (3 * n) := by ring
            _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul h3n_le h3n_le
        have h9n : 9 * n ≤ 3 * 2 ^ m := by omega
        have hsum : 9 * n * n + 9 * n + 1 ≤ (2 ^ m) ^ 3 := by
          have : 2 ^ m * 2 ^ m + 3 * 2 ^ m + 1 ≤ 2 ^ m * 2 ^ m * 2 ^ m := by nlinarith
          have hpow3 : (2 ^ m) ^ 3 = 2 ^ m * 2 ^ m * 2 ^ m := by ring
          omega
        calc 9 * n * n + 9 * n + 1 ≤ (2 ^ m) ^ 3 * 1 := by omega
          _ ≤ (2 ^ m) ^ 3 * M := Nat.mul_le_mul_left _ hM1
      calc 15 * n * βn + 9 * n * n + 9 * n + 1
          = 15 * n * βn + (9 * n * n + 9 * n + 1) := by ring
        _ ≤ 10 * (2 ^ m) ^ 3 * M + (2 ^ m) ^ 3 * M := Nat.add_le_add h15 hsq
        _ = 11 * (2 ^ m) ^ 3 * M := by ring
        _ ≤ 20 * (2 ^ m) ^ 3 * M := by
          have : 11 * ((2 ^ m) ^ 3 * M) ≤ 20 * ((2 ^ m) ^ 3 * M) :=
            Nat.mul_le_mul_right _ (by omega)
          linarith
    have h3 : (2 ^ m) ^ 3 ≤ 2 ^ (8 * m) := by
      rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : αn ≤ 20 * M * M * 2 ^ (8 * m) :=
      calc αn = M * (15 * n * βn + 9 * n * n + 9 * n + 1) := hα
        _ ≤ M * (20 * (2 ^ m) ^ 3 * M) := Nat.mul_le_mul_left M h2
        _ = 20 * M * M * (2 ^ m) ^ 3 := by ring
        _ ≤ 20 * M * M * 2 ^ (8 * m) := Nat.mul_le_mul_left _ h3
    have hq := (Nat.cast_le (α := ℚ)).mpr h4
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hq; linarith
  have hα_le_bound : (αn : ℚ) ≤ 20 * (M : ℚ) ^ 2 * ((2 ^ (8 * m) : ℕ) : ℚ) ^ 2 := by
    have hn1 : (1 : ℚ) ≤ ((2 ^ (8 * m) : ℕ) : ℚ) := by exact_mod_cast Nat.one_le_two_pow
    have hM0 : (0 : ℚ) ≤ 20 * (M : ℚ) ^ 2 * ((2 ^ (8 * m) : ℕ) : ℚ) := by positivity
    calc (αn : ℚ) ≤ 20 * (M : ℚ) ^ 2 * ((2 ^ (8 * m) : ℕ) : ℚ) * 1 := by linarith
      _ ≤ 20 * (M : ℚ) ^ 2 * ((2 ^ (8 * m) : ℕ) : ℚ) * ((2 ^ (8 * m) : ℕ) : ℚ) :=
        mul_le_mul_of_nonneg_left hn1 hM0
      _ = 20 * (M : ℚ) ^ 2 * ((2 ^ (8 * m) : ℕ) : ℚ) ^ 2 := by ring
  have hκ_le : (3 * (n : ℚ) * μ * (βn : ℚ) + 6 * (n : ℚ) * (μ + 1) * (βn : ℚ)) +
      (eα_len : ℚ) * μ * (αn : ℚ) + 3 * (n : ℚ) * ((m : ℚ) + 1 + 2 * μ) ≤
      40 * (M : ℚ) ^ 2 * ((2 ^ (8 * m) : ℕ) : ℚ) ^ 3 := by
    have heα_q : (eα_len : ℚ) ≤ ((2 ^ (8 * m) : ℕ) : ℚ) := by exact_mod_cast hα_len_le
    have hα1_nat : 15 * n * βn + 9 * n * n + 9 * n + 1 ≤ αn :=
      calc 15 * n * βn + 9 * n * n + 9 * n + 1
          = 1 * (15 * n * βn + 9 * n * n + 9 * n + 1) := by ring
        _ ≤ M * (15 * n * βn + 9 * n * n + 9 * n + 1) := Nat.mul_le_mul_right _ hM1
        _ = αn := hα.symm
    have h3n_q : 3 * (n : ℚ) * ((m : ℚ) + 1 + 2 * μ) ≤ (αn : ℚ) := by
      have hm_q : (m : ℚ) ≤ 3 * (n : ℚ) := by exact_mod_cast hm_le_3n
      have hα1 : 15 * (n : ℚ) * (βn : ℚ) + 9 * (n : ℚ) ^ 2 + 9 * (n : ℚ) + 1 ≤ (αn : ℚ) := by
        have := (Nat.cast_le (α := ℚ)).mpr hα1_nat; push_cast at this; linarith
      have hn0 : (0 : ℚ) ≤ (n : ℚ) := by positivity
      have hβ0 : (0 : ℚ) ≤ (βn : ℚ) := by positivity
      nlinarith
    have h15n : 15 * (n : ℚ) * (βn : ℚ) ≤ (αn : ℚ) := by
      have : 15 * n * βn ≤ αn :=
        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) hα1_nat))
      have := (Nat.cast_le (α := ℚ)).mpr this; push_cast at this; linarith
    have hβ_part : 3 * (n : ℚ) * μ * (βn : ℚ) + 6 * (n : ℚ) * (μ + 1) * (βn : ℚ) ≤ (αn : ℚ) := by
      have hn0 : (0 : ℚ) ≤ (n : ℚ) := by positivity
      have hβ0 : (0 : ℚ) ≤ (βn : ℚ) := by positivity
      nlinarith
    have hα_part : (eα_len : ℚ) * μ * (αn : ℚ) ≤ ((2 ^ (8 * m) : ℕ) : ℚ) * (αn : ℚ) := by
      have hα0 : (0 : ℚ) ≤ (αn : ℚ) := by positivity
      have h1 : (eα_len : ℚ) * μ ≤ ((2 ^ (8 * m) : ℕ) : ℚ) := by
        have hN0 : (0 : ℚ) ≤ ((2 ^ (8 * m) : ℕ) : ℚ) := by positivity
        nlinarith
      exact mul_le_mul_of_nonneg_right h1 hα0
    have hn2 : (2 : ℚ) ≤ ((2 ^ (8 * m) : ℕ) : ℚ) := by
      have : 2 ≤ 2 ^ (8 * m) := by
        have : 2 ^ 1 ≤ 2 ^ (8 * m) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      exact_mod_cast this
    have hα0 : (0 : ℚ) ≤ (αn : ℚ) := by positivity
    have hN0 : (0 : ℚ) ≤ ((2 ^ (8 * m) : ℕ) : ℚ) := by positivity
    calc (3 * (n : ℚ) * μ * (βn : ℚ) + 6 * (n : ℚ) * (μ + 1) * (βn : ℚ)) +
          (eα_len : ℚ) * μ * (αn : ℚ) + 3 * (n : ℚ) * ((m : ℚ) + 1 + 2 * μ)
        ≤ (αn : ℚ) + ((2 ^ (8 * m) : ℕ) : ℚ) * (αn : ℚ) + (αn : ℚ) := by linarith
      _ = (((2 ^ (8 * m) : ℕ) : ℚ) + 2) * (αn : ℚ) := by ring
      _ ≤ (2 * ((2 ^ (8 * m) : ℕ) : ℚ)) * (20 * (M : ℚ) ^ 2 * ((2 ^ (8 * m) : ℕ) : ℚ) ^ 2) :=
        mul_le_mul (by linarith) hα_le_bound hα0 (by positivity)
      _ = 40 * (M : ℚ) ^ 2 * ((2 ^ (8 * m) : ℕ) : ℚ) ^ 3 := by ring
  exact ⟨h12n_le, hα_le_bound, hκ_le⟩

private theorem hc_forward_cost {x : RXC3Instance} {D : Finset (List ℕ)} {m n : ℕ}
    {μ : ℚ} {βn αn : ℕ} {φ : ℕ → ℕ → List AugmentedStep}
    (hnev : n % 2 = 0) (hm6 : 6 ≤ m) (h3n_le : 3 * n ≤ 2 ^ m)
    (hJcov_len : (hcJcovL x D n).length = n)
    (hφ_w : ∀ d ∈ hcEAlpha (2 ^ (8 * m)) m n (αn : ℚ) ++ hcEBeta x m n (βn : ℚ) ++ hcEOne m n,
      FlowPath.weight (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) μ d.u (φ d.u d.v) =
        if d ∈ hcEAlpha (2 ^ (8 * m)) m n (αn : ℚ) then μ
        else if d ∈ hcEBeta x m n (βn : ℚ) then
          (if ∃ j < 3 * n, x.clauses.getD j [] ∈ D ∧
            ∃ t < 3, d.u = hcAssocClause m j t then μ else 1 + μ)
        else (m : ℚ) + 1 + 2 * μ) :
    let G := singleSwitchHybrid (hypercubeGraph (8 * m)) 1
    let eα := hcEAlpha (2 ^ (8 * m)) m n (αn : ℚ)
    let eβ := hcEBeta x m n (βn : ℚ)
    let e1 := hcEOne m n
    totalWorkloadCost
      { network := G, mu := μ, demands := eα ++ eβ ++ e1,
        kappa := 3 * (n : ℚ) * μ * (βn : ℚ) + 6 * (n : ℚ) * (μ + 1) * (βn : ℚ) +
          (eα.length : ℚ) * μ * (αn : ℚ) + 3 * (n : ℚ) * ((m : ℚ) + 1 + 2 * μ) } φ ≤
      3 * (n : ℚ) * μ * (βn : ℚ) + 6 * (n : ℚ) * (μ + 1) * (βn : ℚ) +
        (eα.length : ℚ) * μ * (αn : ℚ) + 3 * (n : ℚ) * ((m : ℚ) + 1 + 2 * μ) := by
  classical
  intro G eα eβ e1
  simp only [totalWorkloadCost_eq]
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
  have h1_sum : (eα.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum =
      (eα.length : ℚ) * μ * (αn : ℚ) := by
    have hcongr : ∀ d ∈ eα, d.amount * FlowPath.weight G μ d.u (φ d.u d.v) = μ * (αn : ℚ) := by
      intro d hd
      have hm := List.mem_append_left e1 (List.mem_append_left eβ hd)
      rw [hφ_w d hm]; simp only [eα, hd, ↓reduceIte]
      rw [(hc_eAlpha_info hm6 hnev h3n_le hd).2.2.2.1]; ring
    rw [List.map_congr_left hcongr, List.map_const' (b := μ * (αn : ℚ)), List.sum_replicate,
      nsmul_eq_mul]; ring
  have h2_sum : (eβ.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum =
      3 * (n : ℚ) * μ * (βn : ℚ) + 6 * (n : ℚ) * (μ + 1) * (βn : ℚ) := by
    have hsum_fm : ∀ (L : List ℕ) (f : ℕ → List ℚ),
        (L.flatMap f).sum = (L.map fun z => (f z).sum).sum := fun L f => by
      induction L with | nil => simp | cons a as ih => simp [ih]
    simp only [eβ, hcEBeta_eq, List.map_flatMap, hsum_fm, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    have hsplit_j : ∀ (L : List ℕ) (f : ℕ → ℚ) (p : ℕ → Bool),
        (L.map f).sum = ((L.filter p).map f).sum + ((L.filter fun z => !p z).map f).sum := by
      intro L f p; induction L with | nil => simp | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases p a <;> simp [ih] <;> ring
    rw [hsplit_j (List.range (3 * n)) _ (fun j => decide (x.clauses.getD j [] ∈ D))]
    have hterm_mem : ∀ j < 3 * n, ∀ t < 3,
        ⟨hcAssocClause m j t, hcElem m ((x.clauses.getD j []).getD t 0), (βn : ℚ)⟩ ∈ eβ := by
      intro j hjr t ht
      simp only [eβ, hcEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      exact ⟨j, hjr, by rcases ht' with rfl | rfl | rfl <;> simp⟩
    have hterm_notα : ∀ j < 3 * n, ∀ t < 3,
        ⟨hcAssocClause m j t, hcElem m ((x.clauses.getD j []).getD t 0), (βn : ℚ)⟩ ∉ eα :=
      fun j hjr t ht hc => by
        have i1 := hc_eAlpha_info hm6 hnev h3n_le hc; dsimp only at i1
        have hd1 := (hcAssocClause_dist (by omega) (lt_of_lt_of_le hjr h3n_le) ht).2
        rcases i1.2.2.2.2 with ⟨h1, _, _⟩ | ⟨h1, _, _, _, _, _⟩ <;> omega
    let clauseCost (j : ℕ) : ℚ :=
      (βn : ℚ) * FlowPath.weight G μ (hcAssocClause m j 0)
        (φ (hcAssocClause m j 0) (hcElem m ((x.clauses.getD j []).getD 0 0))) +
      ((βn : ℚ) * FlowPath.weight G μ (hcAssocClause m j 1)
        (φ (hcAssocClause m j 1) (hcElem m ((x.clauses.getD j []).getD 1 0))) +
      (βn : ℚ) * FlowPath.weight G μ (hcAssocClause m j 2)
        (φ (hcAssocClause m j 2) (hcElem m ((x.clauses.getD j []).getD 2 0))))
    have hc1 : (((List.range (3 * n)).filter fun j =>
        decide (x.clauses.getD j [] ∈ D)).map clauseCost).sum = 3 * (n : ℚ) * μ * (βn : ℚ) := by
      have hcongr : ∀ j ∈ (List.range (3 * n)).filter (fun j =>
          decide (x.clauses.getD j [] ∈ D)), clauseCost j = 3 * μ * (βn : ℚ) := by
        intro j hj; obtain ⟨hjr, hjD⟩ := List.mem_filter.mp hj
        rw [List.mem_range] at hjr; rw [decide_eq_true_eq] at hjD
        have hterm : ∀ t < 3,
            FlowPath.weight G μ (hcAssocClause m j t)
              (φ (hcAssocClause m j t) (hcElem m ((x.clauses.getD j []).getD t 0))) = μ := by
          intro t ht
          have hdm := hterm_mem j hjr t ht
          have hm := List.mem_append_left e1 (List.mem_append_right eα hdm)
          have hex : ∃ j' < 3 * n, x.clauses.getD j' [] ∈ D ∧
              ∃ t' < 3, hcAssocClause m j t = hcAssocClause m j' t' := ⟨j, hjr, hjD, t, ht, rfl⟩
          rw [hφ_w _ hm]; simp only [eα, eβ, hterm_notα j hjr t ht, hdm, ↓reduceIte]
          split_ifs; rfl
        dsimp only [clauseCost]
        rw [hterm 0 (by omega), hterm 1 (by omega), hterm 2 (by omega)]; ring
      rw [List.map_congr_left hcongr, List.map_const' (b := 3 * μ * (βn : ℚ)),
        List.sum_replicate, nsmul_eq_mul]
      change ((hcJcovL x D n).length : ℚ) * (3 * μ * (βn : ℚ)) = _
      rw [hJcov_len]; ring
    have hc2 : (((List.range (3 * n)).filter fun j =>
        !decide (x.clauses.getD j [] ∈ D)).map clauseCost).sum =
        6 * (n : ℚ) * (μ + 1) * (βn : ℚ) := by
      have hcongr : ∀ j ∈ (List.range (3 * n)).filter (fun j =>
          !decide (x.clauses.getD j [] ∈ D)), clauseCost j = 3 * (1 + μ) * (βn : ℚ) := by
        intro j hj; obtain ⟨hjr, hjD⟩ := List.mem_filter.mp hj
        rw [List.mem_range] at hjr; simp only [Bool.not_eq_true',
          decide_eq_false_iff_not] at hjD
        have hterm : ∀ t < 3,
            FlowPath.weight G μ (hcAssocClause m j t)
              (φ (hcAssocClause m j t) (hcElem m ((x.clauses.getD j []).getD t 0))) = 1 + μ := by
          intro t ht
          have hdm := hterm_mem j hjr t ht
          have hm := List.mem_append_left e1 (List.mem_append_right eα hdm)
          have hnotex : ¬ (∃ j' < 3 * n, x.clauses.getD j' [] ∈ D ∧
              ∃ t' < 3, hcAssocClause m j t = hcAssocClause m j' t') := by
            rintro ⟨j', hj', hj'D, t', ht', heq⟩
            obtain ⟨rfl, _⟩ := hcAssocClause_inj (by omega) (lt_of_lt_of_le hjr h3n_le)
              (lt_of_lt_of_le hj' h3n_le) ht ht' heq
            exact hjD hj'D
          rw [hφ_w _ hm]; simp only [eα, eβ, hterm_notα j hjr t ht, hdm, ↓reduceIte]
          split_ifs; rfl
        dsimp only [clauseCost]
        rw [hterm 0 (by omega), hterm 1 (by omega), hterm 2 (by omega)]; ring
      have hlen_not : ((List.range (3 * n)).filter fun j =>
          !decide (x.clauses.getD j [] ∈ D)).length = 2 * n := by
        have hsp := hc_length_filter_add_not (p := fun j => decide (x.clauses.getD j [] ∈ D))
          (l := List.range (3 * n))
        rw [List.length_range] at hsp
        change (hcJcovL x D n).length + _ = 3 * n at hsp
        rw [hJcov_len] at hsp; omega
      rw [List.map_congr_left hcongr, List.map_const' (b := 3 * (1 + μ) * (βn : ℚ)),
        List.sum_replicate, nsmul_eq_mul, hlen_not]
      push_cast; ring
    change ((List.range (3 * n)).filter _ |>.map clauseCost).sum +
      ((List.range (3 * n)).filter _ |>.map clauseCost).sum = _
    rw [hc1, hc2]
  have h3_sum : (e1.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum =
      3 * (n : ℚ) * ((m : ℚ) + 1 + 2 * μ) := by
    have hcongr : ∀ d ∈ e1,
        d.amount * FlowPath.weight G μ d.u (φ d.u d.v) = (m : ℚ) + 1 + 2 * μ := by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd; rw [List.mem_range] at hi
      have hm := List.mem_append_right (eα ++ eβ) hd
      have hnotα : ⟨hcRoot m, hcElem m i, 1⟩ ∉ eα := fun hc => by
        have hinfo := hc_eAlpha_info hm6 hnev h3n_le hc; dsimp only at hinfo
        have he := (hcElem_dist (m := m) (lt_of_lt_of_le hi h3n_le)).2
        rcases hinfo.2.2.2.2 with ⟨_, _, h2⟩ | ⟨h1, _, _, _, _, _⟩
        · omega
        · rw [hcDist_hcRoot] at h1; omega
      have hnotβ : ⟨hcRoot m, hcElem m i, 1⟩ ∉ eβ := fun hc => by
        have hd' := hc_eBeta_dist hm6 h3n_le hc
        rw [hcDist_hcRoot] at hd'; omega
      rw [hφ_w _ hm]; simp only [eα, eβ, hnotα, hnotβ, ↓reduceIte, one_mul]
    rw [List.map_congr_left hcongr, List.map_const' (b := (m : ℚ) + 1 + 2 * μ),
      List.sum_replicate, nsmul_eq_mul]
    have : e1.length = 3 * n := by simp [e1, hcEOne_eq]
    rw [this]; push_cast; ring
  rw [h1_sum, h2_sum, h3_sum]; linarith

private theorem hypercube_forward {μ : ℚ} {x : RXC3Instance}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hval : isValidHcRXC3 x = true)
    (hex : ∃ D : Finset (List ℕ), x.IsExactCover D) :
    hypercubeReduction μ x ∈ RRPHypercube μ := by
  classical
  obtain ⟨hwf, hn_eq, hnev, hn12, hm6, h3n_le, hm_le_3n, _, _, hred⟩ :=
    hypercubeReduction_valid_unfold hμ0 hμ1 hval
  obtain ⟨D, hD_sub, hD_cov⟩ := hex
  set n := x.clauses.length / 3
  set m := (3 * n - 1).bits.length
  set M := μ.den + 1
  set βn := 3 * n * (m + 3) * M
  set αn := M * (15 * n * βn + 9 * n * n + 9 * n + 1)
  set eα := hcEAlpha (2 ^ (8 * m)) m n (αn : ℚ)
  set eβ := hcEBeta x m n (βn : ℚ)
  set e1 := hcEOne m n
  set G := singleSwitchHybrid (hypercubeGraph (8 * m)) 1
  rw [hred]
  obtain ⟨hJcov_len, _, _, _⟩ := hc_exactCover_props hwf hn_eq hD_sub hD_cov
  obtain ⟨N, hN_cfg, hN_mem⟩ := hc_forward_matching (α := (αn : ℚ)) hwf hn_eq hnev hm6 h3n_le
    hD_sub hD_cov
  obtain ⟨hD_nd, hα_len_le⟩ :=
    hc_forward_demands_nodup (x := x) (α := (αn : ℚ)) (β := (βn : ℚ)) hm6 hnev h3n_le
  have hroute := hc_forward_route (μ := μ) (α := (αn : ℚ)) (β := (βn : ℚ)) hwf hn_eq hnev hm6
    h3n_le hD_sub hD_cov hN_mem
  choose φ_d hφ_d using hroute
  let φ (u v : ℕ) : List AugmentedStep :=
    match (eα ++ eβ ++ e1).find? (fun d => d.u == u && d.v == v) with
    | none => []
    | some d => if h : d ∈ eα ++ eβ ++ e1 then φ_d d h else []
  have hfind_eq : ∀ d ∈ eα ++ eβ ++ e1,
      (eα ++ eβ ++ e1).find? (fun d' => d'.u == d.u && d'.v == d.v) = some d := by
    intro d hd
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hd
    have hfind : ((eα ++ eβ ++ e1).find? fun d' =>
        d'.u == (eα ++ eβ ++ e1)[idx].u && d'.v == (eα ++ eβ ++ e1)[idx].v).isSome = true :=
      List.find?_isSome.mpr ⟨_, List.getElem_mem hidx, by simp⟩
    obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.mp hfind
    have hmem' := List.mem_of_find?_eq_some hd'; have hp' := List.find?_some hd'
    simp only [Bool.and_eq_true, beq_iff_eq] at hp'
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem'
    have hji : j = idx := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hD_nd)
      (a₁ := ⟨j, by simpa using hj⟩) (a₂ := ⟨idx, by simpa using hidx⟩)
      (by simp only [List.getElem_map]; exact Prod.ext hp'.1 hp'.2))
    subst hji; exact hd'
  have hφ_eq : ∀ d (hd : d ∈ eα ++ eβ ++ e1), φ d.u d.v = φ_d d hd := fun d hd => by
    simp only [φ, hfind_eq d hd, hd, ↓reduceDIte]
  have hsz : G.numNodes = 2 ^ (8 * m) := by simp [G, singleSwitchHybrid_eq, hypercubeGraph_eq]
  have hnet_eq : G = singleSwitchHybrid (hypercubeFamily.firstGraphGe G.numNodes) 1 := by
    rw [hsz, hypercubeFamily_firstGraphGe_pow]
  obtain ⟨h12n_le, hα_le_bound, hκ_le⟩ :=
    hc_size_bounds (M := M) (βn := βn) (αn := αn) hμ0 hμ1 hm6 h3n_le hm_le_3n
      (by dsimp [M]; omega) hα_len_le rfl rfl
  have hD_len_le : (eα ++ eβ ++ e1).length ≤ 2 * 2 ^ (8 * m) := by
    have hβl : eβ.length = 9 * n := by
      simp only [eβ, hcEBeta_eq, List.length_flatMap, List.length_cons, List.length_nil]
      rw [show (List.range (3 * n)).map (fun _ => 3) =
        List.replicate (3 * n) 3 by simp [List.map_const'], List.sum_replicate, smul_eq_mul]
      omega
    have h1l : e1.length = 3 * n := by simp [e1, hcEOne_eq]
    change eα.length ≤ 2 ^ (8 * m) at hα_len_le
    simp only [List.length_append, hβl, h1l]; omega
  refine ⟨⟨⟨hc_singleSwitch_wf (8 * m) (by omega), le_of_lt hμ0, by positivity,
    fun v hv => by rw [singleSwitch1_extPortDegree _ hv]; exact le_rfl, fun d hd => ?_, hD_nd⟩,
    N, hN_cfg, φ, fun d hd => ?_, ?_⟩, hnet_eq, rfl,
    by simpa [G, singleSwitchHybrid_eq, hypercubeGraph_eq] using hD_len_le,
    fun d hd => ?_, ?_⟩
  · rcases List.mem_append.mp hd with hαβ | h1m
    · rcases List.mem_append.mp hαβ with hαm | hβm
      · have i := hc_eAlpha_info hm6 hnev h3n_le hαm
        exact ⟨by simpa [G, singleSwitchHybrid_eq, hypercubeGraph_eq] using i.1,
               by simpa [G, singleSwitchHybrid_eq, hypercubeGraph_eq] using i.2.1, i.2.2.1,
               by rw [i.2.2.2.1]; positivity⟩
      · have hβ_valid : ∀ j < 3 * n, ∀ t < 3,
            hcAssocClause m j t < 2 ^ (8 * m) ∧
            hcElem m ((x.clauses.getD j []).getD t 0) < 2 ^ (8 * m) ∧
            hcAssocClause m j t ≠ hcElem m ((x.clauses.getD j []).getD t 0) ∧
            (0 : ℚ) < (βn : ℚ) := by
          intro j hj t ht
          have hc := hwf.2.2.2.1 (x.clauses.getD j [])
            (hc_getD_mem_of_lt (by rw [hwf.2.1, ← hn_eq]; exact hj))
          have hi : (x.clauses.getD j []).getD t 0 < 3 * n := by
            rw [hn_eq]; exact hc.2.2 _ (hc_getD_mem_of_lt (by rw [hc.1]; exact ht))
          have h1 := hcAssocClause_dist (by omega) (lt_of_lt_of_le hj h3n_le) ht
          have h2 := hcElem_dist (m := m) (lt_of_lt_of_le hi h3n_le)
          exact ⟨h1.1, h2.1, fun h => by rw [h] at h1; omega, by positivity⟩
        simp only [eβ, hcEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil,
          or_false] at hβm
        obtain ⟨j, hj, rfl | rfl | rfl⟩ := hβm
        · have v := hβ_valid j hj 0 (by omega)
          exact ⟨by simpa [G, singleSwitchHybrid_eq, hypercubeGraph_eq] using v.1,
                 by simpa [G, singleSwitchHybrid_eq, hypercubeGraph_eq] using v.2.1, v.2.2.1,
                   v.2.2.2⟩
        · have v := hβ_valid j hj 1 (by omega)
          exact ⟨by simpa [G, singleSwitchHybrid_eq, hypercubeGraph_eq] using v.1,
                 by simpa [G, singleSwitchHybrid_eq, hypercubeGraph_eq] using v.2.1, v.2.2.1,
                   v.2.2.2⟩
        · have v := hβ_valid j hj 2 (by omega)
          exact ⟨by simpa [G, singleSwitchHybrid_eq, hypercubeGraph_eq] using v.1,
                 by simpa [G, singleSwitchHybrid_eq, hypercubeGraph_eq] using v.2.1, v.2.2.1,
                   v.2.2.2⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1m; rw [List.mem_range] at hi
      have h2 := hcElem_dist (m := m) (lt_of_lt_of_le hi h3n_le)
      exact ⟨by simp [G, singleSwitchHybrid_eq, hypercubeGraph_eq, hcRoot_eq],
             by simpa [G, singleSwitchHybrid_eq, hypercubeGraph_eq] using h2.1,
             fun h => by dsimp only at h; rw [← h, hcDist_hcRoot] at h2; omega, zero_lt_one⟩
  · rw [hφ_eq d hd]; exact ⟨(hφ_d d hd).1, (hφ_d d hd).2.1⟩
  · exact hc_forward_cost hnev hm6 h3n_le hJcov_len (fun d hd => by
      rw [hφ_eq d hd]; exact (hφ_d d hd).2.2)
  · have hM1 : 1 ≤ M := by dsimp [M]; omega
    have hβ_le_α : (βn : ℚ) ≤ (αn : ℚ) := by
      have h1 : βn ≤ 15 * n * βn := Nat.le_mul_of_pos_left βn (by omega)
      have h3 : 15 * n * βn + 9 * n * n + 9 * n + 1 ≤ αn :=
        Nat.le_trans (Nat.le_mul_of_pos_left _ hM1) le_rfl
      exact_mod_cast (by omega : βn ≤ αn)
    have h1_le_α : (1 : ℚ) ≤ (αn : ℚ) := by exact_mod_cast Nat.mul_pos hM1 (by omega)
    have hdam : d.amount ≤ (αn : ℚ) := by
      rcases List.mem_append.mp hd with hαβ | h1m
      · rcases List.mem_append.mp hαβ with hαm | hβm
        · rw [(hc_eAlpha_info hm6 hnev h3n_le hαm).2.2.2.1]
        · simp only [eβ, hcEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
            List.not_mem_nil, or_false] at hβm
          obtain ⟨_, _, rfl | rfl | rfl⟩ := hβm <;> exact hβ_le_α
      · simp only [e1, hcEOne_eq, List.mem_map] at h1m; obtain ⟨_, _, rfl⟩ := h1m; exact h1_le_α
    dsimp only; rw [hsz]; exact le_trans hdam hα_le_bound
  · dsimp only; rw [hsz]; exact hκ_le

/-- **Theorem 12** (`thm:hypercubeRRPsigma3`): For every fixed rational `0 < μ < 1`, the
1-switched segregated problem `RRPHypercube μ` on the family of hypercubes `𝒬` with `σ = 3` is
`NP`-complete (under standard Lean axioms). -/
theorem theorem_hypercubeRRPsigma3 {μ : ℚ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    NPComplete encRRPInstance (RRPHypercube μ) := by
  classical
  refine ⟨RRPHypercube_mem_NP μ, ?_⟩
  suffices hred_iff : ∀ x : RXC3Instance,
      hypercubeReduction μ x ∈ RRPHypercube μ ↔ x ∈ RXC3Scaled 2 12 by
    exact fun {_} enc A hA =>
      ((RXC3Scaled_npComplete (k := 2) (by omega) 12).2 enc A hA).trans
        ⟨hypercubeReduction μ, computableInPolyTime_hypercubeReduction μ,
          fun x => (hred_iff x).symm⟩
  intro x
  by_cases hval : isValidHcRXC3 x = true
  · obtain ⟨hwf, hn_eq, hnev, hn12, _, _, _, _, _, _⟩ :=
      hypercubeReduction_valid_unfold hμ0 hμ1 hval
    have hx_scaled : x ∈ RXC3Scaled 2 12 ↔ ∃ D : Finset (List ℕ), x.IsExactCover D := by
      simp only [mem_RXC3Scaled_iff, mem_RXC3_iff]
      exact ⟨fun h => h.1.2, fun h => ⟨⟨hwf, h⟩, ⟨(x.clauses.length / 3) / 2, by omega⟩, by omega⟩⟩
    rw [hx_scaled]
    exact ⟨hypercube_backward hμ0 hμ1 hval, hypercube_forward hμ0 hμ1 hval⟩
  · have hbool : (!isValidHcRXC3 x) = true := by simp [hval]
    simp only [hypercubeReduction_eq, hbool, ↓reduceIte]
    refine ⟨fun hm => absurd hm (hc_hypercubeNo_not_mem hμ0), fun hx => ?_⟩
    exfalso
    obtain ⟨⟨hwf, _⟩, ⟨k, hk⟩, h12⟩ := hx
    exact hval (by
      simp only [isValidHcRXC3_eq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨⟨(RXC3.wellFormedBool_eq_true_iff x).mpr hwf, by omega⟩, h12⟩)

end Papers.arxiv_2401_13359
