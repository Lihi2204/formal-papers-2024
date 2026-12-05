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

public import Papers.arxiv_2401_13359.HypercubeDefs
import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Data.List.GetD

/-!
# NP-Completeness of 1-Switched RRP on Hypercubes with `σ = 3` (Theorem 12)

This module formalizes **Theorem 12** (`thm:hypercubeRRPsigma3`), **Claim 2** (`allEalpha`), and
**Claim 3** (`allEbeta`) of Kutner and Stewart, *Reconfigurable routing in data center networks*
(`arXiv:2401.13359`, `IAIN-SAND-Jan-18.tex`): for every fixed rational `μ ∈ (0, 1)`, the
1-switched segregated problem `RRPHypercube μ` on the family of hypercubes `𝒬` with `σ = 3` is
`NP`-complete (under standard Lean axioms).

## Main results

* `Papers.arxiv_2401_13359.claim_allEalpha`: every `α`-demand edge is necessarily a dynamic link
  and the total `α`-workload cost is `κ_α` (`allEalpha`).
* `Papers.arxiv_2401_13359.claim_allEbeta`: exactly `3n` `β`-demands are routed via a solitary
  dynamic link and `6n` via one dynamic link and one static link,
    with total cost `κ_β` (`allEbeta`).
* `Papers.arxiv_2401_13359.theorem_hypercubeRRPsigma3`: `NPComplete encRRPInstance (RRPHypercube
  μ)`
  for every `0 < μ < 1` (`thm:hypercubeRRPsigma3`).
-/

public section

namespace Papers.arxiv_2401_13359

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PaperLib.Complexity

/-! ### Basic `Δ_S = 1` configuration, static walk, and cost-counting helpers -/

/-- Exact `firstGraphGe` evaluation on `2^(8m)` for `hypercubeFamily`. -/
theorem hypercubeFamily_firstGraphGe_pow (m : ℕ) :
    hypercubeFamily.firstGraphGe (2 ^ (8 * m)) = hypercubeGraph (8 * m) := by
  simp only [PolyGraphFamily.firstGraphGe_eq]
  have h1 : hypercubeFamily.firstIndexGe (2 ^ (8 * m)) = 8 * m := by
    have hle1 : hypercubeFamily.firstIndexGe (2 ^ (8 * m)) ≤ 8 * m := by
      by_contra h; push Not at h
      have := (hypercubeFamily.firstIndexGe_spec (2 ^ (8 * m))).2 (8 * m) h
      simp [hypercubeFamily_size] at this
    have hle2 : 8 * m ≤ hypercubeFamily.firstIndexGe (2 ^ (8 * m)) := by
      by_contra h; push Not at h
      have hge := (hypercubeFamily.firstIndexGe_spec (2 ^ (8 * m))).1
      have hlt : 2 ^ (hypercubeFamily.firstIndexGe (2 ^ (8 * m))) < 2 ^ (8 * m) :=
        Nat.pow_lt_pow_right (by omega) h
      change 2 ^ (8 * m) ≤ 2 ^ (hypercubeFamily.firstIndexGe (2 ^ (8 * m))) at hge
      omega
    omega
  rw [h1]; rfl

/-- `singleSwitchHybrid (hypercubeGraph d) 1` is well-formed for `d ≥ 1`. -/
theorem hc_singleSwitch_wf (d : ℕ) (hd : 1 ≤ d) :
    (singleSwitchHybrid (hypercubeGraph d) 1).IsWellFormed := by
  simp only [singleSwitchHybrid_eq, HybridNetwork.isWellFormed_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    have hm := hc_mem_of_mem_eraseDupsBy he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hm
    obtain ⟨_, hpred⟩ := List.mem_filter.mp he'
    simp only [decide_eq_true_eq] at hpred
    dsimp only
    by_cases hle : e'.1 ≤ e'.2
    · simp only [min_eq_left hle, max_eq_right hle]
      exact ⟨hpred.1, hpred.2.1, hpred.2.2, by norm_num⟩
    · simp only [min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle)]
      exact ⟨hpred.2.1, hpred.1, Ne.symm hpred.2.2, by norm_num⟩
  · have hnd := List.nodup_eraseDupsBy_eq
      (((hypercubeGraph d).edges.filter fun e => decide (e.1 < (hypercubeGraph d).vertices.length ∧
        e.2 < (hypercubeGraph d).vertices.length ∧ e.1 ≠ e.2)).map
        fun e => (⟨min e.1 e.2, max e.1 e.2, 1⟩ : StaticLink))
    refine hnd.map_on fun e1 he1 e2 he2 hkey => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (hc_mem_of_mem_eraseDupsBy he1)
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (hc_mem_of_mem_eraseDupsBy he2)
    have h1 := Prod.mk.inj hkey
    simp only [StaticLink.mk.injEq, and_true]
    exact ⟨by simpa [min_eq_left min_le_max] using h1.1,
           by simpa [max_eq_right min_le_max] using h1.2⟩
  · intro p hp
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨v, hv, _, _, rfl⟩ := hp
    exact ⟨hv, Nat.zero_lt_one⟩
  · intro s hs
    have hs0 : s = 0 := by omega
    subst hs0
    simp only [HybridNetwork.switchPortDegree_eq]
    have hall : (((List.range (hypercubeGraph d).vertices.length).flatMap fun v =>
        (List.range 1).map fun _ => (v, 0)).filter fun p => p.2 == 0) =
        (List.range (hypercubeGraph d).vertices.length).flatMap fun v =>
          (List.range 1).map fun _ => (v, 0) :=
      List.filter_eq_self.mpr fun p hp => by
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp
        obtain ⟨_, _, _, _, rfl⟩ := hp; simp
    rw [hall, List.length_flatMap]
    have hmap : ((List.range (hypercubeGraph d).vertices.length).map fun v =>
        ((List.range 1).map fun _ => (v, 0)).length) =
        List.replicate (hypercubeGraph d).vertices.length 1 := by simp [List.map_const']
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_one]
    simp only [hypercubeGraph_eq, List.length_range]
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
    omega

private lemma singleSwitch1_switchLinks (G : Graph) :
    (singleSwitchHybrid G 1).switchLinks =
      (List.range G.vertices.length).map fun u => (u, 0) := by
  simp only [singleSwitchHybrid_eq]
  simp only [List.range_one, List.map_cons, List.map_nil]
  induction G.vertices.length with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.flatMap_append, ih]; simp

/-- In `singleSwitchHybrid G 1`, `switchLinks.getD v (0, 0) = (v,
  0)` for `v < G.vertices.length`. -/
theorem singleSwitch1_getD (G : Graph) {v : ℕ} (hv : v < G.vertices.length) :
    (singleSwitchHybrid G 1).switchLinks.getD v (0, 0) = (v, 0) := by
  rw [singleSwitch1_switchLinks, List.getD_eq_getElem _ _ (by simpa using hv),
    List.getElem_map, List.getElem_range]

/-- Every node in `singleSwitchHybrid G 1` has `extPortDegree v = 1`. -/
theorem singleSwitch1_extPortDegree (G : Graph) {v : ℕ} (hv : v < G.vertices.length) :
    (singleSwitchHybrid G 1).extPortDegree v = 1 := by
  simp only [singleSwitchHybrid_eq, HybridNetwork.extPortDegree_eq]
  simp only [List.filter_flatMap, List.length_flatMap, List.range_one, List.map_cons, List.map_nil]
  have hmap : ((List.range G.vertices.length).map fun u =>
      ([(u, 0)].filter fun p => p.1 == v).length) =
      (List.range G.vertices.length).map fun u => if u = v then 1 else 0 := by
    refine List.map_congr_left fun u _ => ?_
    by_cases huv : u = v <;> simp [huv]
  rw [hmap, ← sum_range_eq_list_sum]
  simp [Finset.sum_ite_eq', Finset.mem_range.mpr hv]

/-- Build a valid `Δ_S = 1` configuration from any vertex-disjoint list of pairs `E`. -/
theorem singleSwitch1_config_of_matching {G : Graph} (E : List (ℕ × ℕ))
    (hlt : ∀ p ∈ E, p.1 < G.vertices.length ∧ p.2 < G.vertices.length ∧ p.1 ≠ p.2)
    (hdisj : ∀ p₁ ∈ E, ∀ p₂ ∈ E, p₁ ≠ p₂ →
      p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2) :
    ∃ N : Finset (ℕ × ℕ), (singleSwitchHybrid G 1).IsConfiguration N ∧
      ∀ p ∈ E, (singleSwitchHybrid G 1).HasDynamicLink N p.1 p.2 := by
  classical
  let N : Finset (ℕ × ℕ) := E.toFinset.image fun p => (min p.1 p.2, max p.1 p.2)
  have hsw_len : (singleSwitchHybrid G 1).switchLinks.length = G.vertices.length := by
    simp [singleSwitch1_switchLinks]
  refine ⟨N, ⟨fun q hq => ?_, fun q₁ hq₁ q₂ hq₂ hne => ?_⟩, fun p hp => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    rw [List.mem_toFinset] at hp
    have hl := hlt p hp
    refine ⟨by omega, by rw [hsw_len]; omega, ?_⟩
    by_cases hle : p.1 ≤ p.2
    · rw [min_eq_left hle, max_eq_right hle, singleSwitch1_getD G hl.1,
        singleSwitch1_getD G hl.2.1]
    · rw [min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle),
        singleSwitch1_getD G hl.2.1, singleSwitch1_getD G hl.1]
  · obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hq₁
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hq₂
    rw [List.mem_toFinset] at hp₁ hp₂
    have hd := hdisj p₁ hp₁ p₂ hp₂ (fun h => hne (by rw [h]))
    by_cases hle1 : p₁.1 ≤ p₁.2 <;> by_cases hle2 : p₂.1 ≤ p₂.2
    · simp only [min_eq_left hle1, max_eq_right hle1, min_eq_left hle2, max_eq_right hle2]
      exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2⟩
    · simp only [min_eq_left hle1, max_eq_right hle1, min_eq_right (le_of_not_ge hle2),
        max_eq_left (le_of_not_ge hle2)]
      exact ⟨hd.2.1, hd.1, hd.2.2.2, hd.2.2.1⟩
    · simp only [min_eq_right (le_of_not_ge hle1), max_eq_left (le_of_not_ge hle1),
        min_eq_left hle2, max_eq_right hle2]
      exact ⟨hd.2.2.1, hd.2.2.2, hd.1, hd.2.1⟩
    · simp only [min_eq_right (le_of_not_ge hle1), max_eq_left (le_of_not_ge hle1),
        min_eq_right (le_of_not_ge hle2), max_eq_left (le_of_not_ge hle2)]
      exact ⟨hd.2.2.2, hd.2.2.1, hd.2.1, hd.1⟩
  · have hl := hlt p hp
    refine ⟨(min p.1 p.2, max p.1 p.2), Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hp), ?_⟩
    by_cases hle : p.1 ≤ p.2
    · rw [min_eq_left hle, max_eq_right hle, singleSwitch1_getD G hl.1,
        singleSwitch1_getD G hl.2.1]
      exact Or.inl ⟨rfl, rfl⟩
    · rw [min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle),
        singleSwitch1_getD G hl.2.1, singleSwitch1_getD G hl.1]
      exact Or.inr ⟨rfl, rfl⟩

/-- Under `Δ_S = 1`, every node has at most one dynamic neighbor. -/
theorem hc_dyn_deg1 {G : Graph} {N : Finset (ℕ × ℕ)}
    (hN : (singleSwitchHybrid G 1).IsConfiguration N) {a b c : ℕ}
    (hab : (singleSwitchHybrid G 1).HasDynamicLink N a b)
    (hac : (singleSwitchHybrid G 1).HasDynamicLink N a c) : b = c := by
  obtain ⟨q1, hq1, hc1⟩ := hab
  obtain ⟨q2, hq2, hc2⟩ := hac
  have hsw_len : (singleSwitchHybrid G 1).switchLinks.length = G.vertices.length := by
    simp [singleSwitch1_switchLinks]
  have ha_lt : a < G.vertices.length := by
    have hlt := hN.1 q1 hq1
    rcases hc1 with ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [singleSwitch1_getD G (by omega)] at h1; dsimp only at h1; omega
    · rw [singleSwitch1_getD G (by omega)] at h2; dsimp only at h2; omega
  have hcard := (singleSwitchHybrid G 1).card_incident_dynamic_le hN a
  rw [singleSwitch1_extPortDegree G ha_lt] at hcard
  have hq_eq : q1 = q2 := by
    by_contra hne
    have hsub : ({q1, q2} : Finset (ℕ × ℕ)) ⊆
        N.filter (fun p => ((singleSwitchHybrid G 1).switchLinks.getD p.1 (0, 0)).1 = a ∨
          ((singleSwitchHybrid G 1).switchLinks.getD p.2 (0, 0)).1 = a) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rw [Finset.mem_filter]
      rcases hq with rfl | rfl
      · refine ⟨hq1, ?_⟩; rcases hc1 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
      · refine ⟨hq2, ?_⟩; rcases hc2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
    have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; omega
  subst hq_eq
  rcases hc1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hc2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
  · exact h1b.symm.trans h2b
  · exact h1b.symm.trans (h2b.trans (h1a.symm.trans h2a))
  · exact h1a.symm.trans (h2a.trans (h1b.symm.trans h2b))
  · exact h1a.symm.trans h2a

/-- Symmetry of `HasDynamicLink`. -/
theorem hc_dyn_symm {G : HybridNetwork} {N : Finset (ℕ × ℕ)} {a b : ℕ}
    (h : G.HasDynamicLink N a b) : G.HasDynamicLink N b a := by
  obtain ⟨q, hq, h1 | h2⟩ := h
  · exact ⟨q, hq, Or.inr h1⟩
  · exact ⟨q, hq, Or.inl h2⟩

/-- Exact weight decomposition of a valid walk in `singleSwitchHybrid (hypercubeGraph (8*m)) 1`:
`weight = staticCount + μ * dynamicCount`. -/
theorem hc_weight_eq_counts {m : ℕ} {μ : ℚ} {N : Finset (ℕ × ℕ)} {a b : ℕ}
    {p : List AugmentedStep}
    (hp : FlowPath.IsValid (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) N a b p) :
    FlowPath.weight (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) μ a p =
      ((p.filter fun s => !s.isDynamic).length : ℚ) +
      ((p.filter fun s => s.isDynamic).length : ℚ) * μ := by
  induction p generalizing a with
  | nil => simp
  | cons s rest ih =>
    cases hs : s.isDynamic <;>
      simp only [FlowPath.isValid_cons, FlowPath.weight_cons, hs, Bool.false_eq_true, ↓reduceIte,
        List.filter_cons, Bool.not_false, Bool.not_true, List.length_cons, Nat.cast_add,
        Nat.cast_one] at hp ⊢
    · obtain ⟨⟨w, e, he, hab, rfl⟩, hrest⟩ := hp
      have h1 : ((singleSwitchHybrid (hypercubeGraph (8 * m)) 1).staticLinkWeight? a s.next).getD
        0 =
          1 := by
        simp only [HybridNetwork.staticLinkWeight?_eq]
        have hfind : ((singleSwitchHybrid (hypercubeGraph (8 * m)) 1).staticLinks.find? fun e =>
            (e.u == a && e.v == s.next) || (e.u == s.next && e.v == a)).isSome = true :=
          List.find?_isSome.mpr ⟨e, he, by rcases hab with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv]⟩
        obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hfind
        have hw1 : e'.weight = 1 := by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp (hc_mem_of_mem_eraseDupsBy
            (List.mem_of_find?_eq_some he')); rfl
        rw [he', Option.map_some, hw1]; rfl
      rw [h1, ih hrest]; ring
    · rw [ih hp.2]; ring

/-- Static-only walk in `Q_{8m}` has length `≥ hcHamming m a b`. -/
theorem hc_static_walk_ge_hamming {m : ℕ} {N : Finset (ℕ × ℕ)} {a b : ℕ}
    {p : List AugmentedStep}
    (hp : FlowPath.IsValid (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) N a b p)
    (hstat : ∀ s ∈ p, s.isDynamic = false) :
    hcHamming m a b ≤ p.length := by
  induction p generalizing a with
  | nil =>
    simp only [FlowPath.isValid_nil] at hp; subst hp; simp [hcHamming_eq]
  | cons s rest ih =>
    have hs := hstat s List.mem_cons_self
    simp only [FlowPath.isValid_cons, hs, Bool.false_eq_true,
      ↓reduceIte] at hp
    have hham1 := ((hasStaticLink_hypercube_iff m a s.next).mp hp.1).2.2
    have hrec := ih hp.2 (fun z hz => hstat z (List.mem_cons_of_mem _ hz))
    have htri := hcHamming_triangle m a s.next b
    simp only [List.length_cons]; omega

/-- Existence of a shortest static walk of length `hcHamming m a b` between any `a, b < 2^(8m)`. -/
theorem hc_static_walk_exists {m : ℕ} {N : Finset (ℕ × ℕ)} {a b : ℕ}
    (ha : a < 2 ^ (8 * m)) (hb : b < 2 ^ (8 * m)) :
    ∃ p : List AugmentedStep,
      FlowPath.IsValid (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) N a b p ∧
      (∀ s ∈ p, s.isDynamic = false) ∧
      FlowPath.alternations p = 0 ∧
      p.length = hcHamming m a b := by
  suffices ∀ d a, a < 2 ^ (8 * m) → hcHamming m a b = d →
      ∃ p : List AugmentedStep,
        FlowPath.IsValid (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) N a b p ∧
        (∀ s ∈ p, s.isDynamic = false) ∧ FlowPath.alternations p = 0 ∧ p.length = d by
    exact this (hcHamming m a b) a ha rfl
  intro d
  induction d with
  | zero =>
    intro a ha hd
    have hab : a = b := by
      simp only [hcHamming_eq] at hd
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at hd
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 8 * m
      · have := hd k (List.mem_range.mpr hk); simpa using this
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))]
    subst hab
    exact ⟨[], rfl, (fun _ h => nomatch h), rfl, rfl⟩
  | succ d ih =>
    intro a ha hd
    have hne : ((List.range (8 * m)).filter fun k => a.testBit k != b.testBit k) ≠ [] := by
      intro h; simp only [hcHamming_eq] at hd; rw [h] at hd; simp at hd
    obtain ⟨k₀, hk₀_mem⟩ := List.exists_mem_of_ne_nil _ hne
    have hk₀ := List.mem_filter.mp hk₀_mem
    have hk₀_lt : k₀ < 8 * m := List.mem_range.mp hk₀.1
    set a' := a ^^^ 2 ^ k₀
    have ha' : a' < 2 ^ (8 * m) :=
      Nat.xor_lt_two_pow ha (Nat.pow_lt_pow_right (by omega) hk₀_lt)
    have hham1 : hcHamming m a a' = 1 := by
      simp only [hcHamming_eq]
      have hset : ((List.range (8 * m)).filter fun k => a.testBit k != a'.testBit k).toFinset =
          {k₀} := by
        ext k; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_singleton,
          a', Nat.testBit_xor, Nat.testBit_two_pow]
        constructor
        · intro ⟨_, h⟩; by_contra hne'; simp [Ne.symm hne'] at h
        · rintro rfl; exact ⟨hk₀_lt, by simp⟩
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), hset, Finset.card_singleton]
    have hham' : hcHamming m a' b = d := by
      simp only [hcHamming_eq] at hd ⊢
      have hnd1 := (List.nodup_range (n := 8 * m)).filter (fun k => a.testBit k != b.testBit k)
      have hnd2 := (List.nodup_range (n := 8 * m)).filter (fun k => a'.testBit k != b.testBit k)
      rw [← List.toFinset_card_of_nodup hnd1] at hd
      rw [← List.toFinset_card_of_nodup hnd2]
      have hset : ((List.range (8 * m)).filter fun k => a'.testBit k != b.testBit k).toFinset =
          (((List.range (8 * m)).filter fun k => a.testBit k != b.testBit k).toFinset).erase k₀ :=
            by
        ext k; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_erase,
          a', Nat.testBit_xor, Nat.testBit_two_pow]
        by_cases hkk : k = k₀
        · subst hkk; simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_and]
          intro _
          have hne := hk₀.2; revert hne
          cases a.testBit k <;> cases b.testBit k <;> simp
        · simp [Ne.symm hkk, hkk]
      rw [hset, Finset.card_erase_of_mem (List.mem_toFinset.mpr hk₀_mem), hd]; simp
    obtain ⟨q, hq_val, hq_stat, hq_alt, hq_len⟩ := ih a' ha' hham'
    refine ⟨⟨a', false⟩ :: q, ⟨(hasStaticLink_hypercube_iff m a a').mpr ⟨ha, ha', hham1⟩, hq_val⟩,
      fun s hs => by
        rcases List.mem_cons.mp hs with rfl | hs'
        · rfl
        · exact hq_stat s hs',
      ?_, by simp [hq_len]⟩
    cases q with
    | nil => rfl
    | cons y ys =>
      have hy := hq_stat y List.mem_cons_self
      simp [ hy, hq_alt]

/-- In a `Δ_S = 1` network,
  an all-dynamic valid walk from `a` to `b ≠ a` forces `HasDynamicLink N a b`. -/
theorem hc_allDynamic_implies_link {G : Graph} {N : Finset (ℕ × ℕ)}
    (hN : (singleSwitchHybrid G 1).IsConfiguration N) {a b : ℕ} {p : List AugmentedStep}
    (hp : FlowPath.IsValid (singleSwitchHybrid G 1) N a b p)
    (hall : ∀ s ∈ p, s.isDynamic = true) :
    a = b ∨ (singleSwitchHybrid G 1).HasDynamicLink N a b := by
  induction p generalizing a with
  | nil => exact Or.inl hp
  | cons s rest ih =>
    have hs := hall s List.mem_cons_self
    simp only [FlowPath.isValid_cons, hs, ↓reduceIte] at hp
    rcases ih hp.2 (fun z hz => hall z (List.mem_cons_of_mem _ hz)) with rfl | hd2
    · exact Or.inr hp.1
    · exact Or.inl (hc_dyn_deg1 hN (hc_dyn_symm hp.1) hd2)

/-- Lower bound on any walk between non-adjacent vertices with no dynamic link between them. -/
theorem hc_weight_ge_clean {m : ℕ} {μ : ℚ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {N : Finset (ℕ × ℕ)}
    (hN : (singleSwitchHybrid (hypercubeGraph (8 * m)) 1).IsConfiguration N)
    {a b : ℕ} (hne : a ≠ b) {p : List AugmentedStep}
    (hp : FlowPath.IsValid (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) N a b p) :
    μ ≤ FlowPath.weight (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) μ a p ∧
    (¬ (∃ w, (singleSwitchHybrid (hypercubeGraph (8 * m)) 1).HasStaticLink a b w) →
     (FlowPath.weight (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) μ a p ≠ μ →
       2 * μ ≤ FlowPath.weight (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) μ a p) ∧
     (¬ (singleSwitchHybrid (hypercubeGraph (8 * m)) 1).HasDynamicLink N a b →
       1 + μ ≤ FlowPath.weight (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) μ a p ∧
       (FlowPath.weight (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) μ a p ≠ 1 + μ →
         min 2 (1 + 2 * μ) ≤
           FlowPath.weight (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) μ a p))) := by
  have hwt := hc_weight_eq_counts (μ := μ) hp
  set ns := (p.filter fun s => !s.isDynamic).length
  set nd := (p.filter fun s => s.isDynamic).length
  have hsplit := hc_length_filter_add_not (p := fun s => s.isDynamic) (l := p)
  have hne_p : p ≠ [] := fun h => by subst h; exact hne hp
  have hlen_pos : 1 ≤ p.length := List.length_pos_of_ne_nil hne_p
  refine ⟨?_, fun hnos => ⟨fun hneμ => ?_, fun hnod => ?_⟩⟩
  · rw [hwt]
    by_cases hns : ns = 0
    · have hnd1 : (1 : ℚ) ≤ (nd : ℚ) := by exact_mod_cast (show 1 ≤ nd by omega)
      have : (ns : ℚ) = 0 := by exact_mod_cast hns
      nlinarith
    · have hns1 : (1 : ℚ) ≤ (ns : ℚ) := by exact_mod_cast (show 1 ≤ ns by omega)
      have hnd0 : (0 : ℚ) ≤ (nd : ℚ) := by positivity
      nlinarith
  · rw [hwt] at hneμ ⊢
    by_cases hns : ns = 0
    · have hnd2 : 2 ≤ nd := by
        by_contra hlt; push Not at hlt
        have hnd1 : nd = 1 := by omega
        have hnsq : (ns : ℚ) = 0 := by exact_mod_cast hns
        have hndq : (nd : ℚ) = 1 := by exact_mod_cast hnd1
        exact hneμ (by rw [hnsq, hndq]; ring)
      have hnsq : (0 : ℚ) ≤ (ns : ℚ) := by positivity
      have hndq : (2 : ℚ) ≤ (nd : ℚ) := by exact_mod_cast hnd2
      nlinarith
    · have hns1 : (1 : ℚ) ≤ (ns : ℚ) := by exact_mod_cast (show 1 ≤ ns by omega)
      have hnd0 : (0 : ℚ) ≤ (nd : ℚ) := by positivity
      by_cases hnd : nd = 0
      · have hns2 : 2 ≤ ns := by
          by_contra hlt; push Not at hlt
          have hlen1 : p.length = 1 := by omega
          obtain ⟨s, rfl⟩ := List.length_eq_one_iff.mp hlen1
          have hs : s.isDynamic = false := by
            cases h' : s.isDynamic
            · rfl
            · have := List.length_pos_of_mem (l := [s].filter fun s => s.isDynamic)
                (List.mem_filter.mpr ⟨List.mem_cons_self, h'⟩); omega
          simp only [FlowPath.isValid_nil, FlowPath.isValid_cons, hs, Bool.false_eq_true,
            ↓reduceIte] at hp
          exact hnos (hp.2 ▸ hp.1)
        have hnsq2 : (2 : ℚ) ≤ (ns : ℚ) := by exact_mod_cast hns2
        nlinarith
      · have hndq1 : (1 : ℚ) ≤ (nd : ℚ) := by exact_mod_cast (show 1 ≤ nd by omega)
        nlinarith
  · have hns_pos : 1 ≤ ns := by
      by_contra h0; push Not at h0
      have hall : ∀ s ∈ p, s.isDynamic = true := fun s hs => by
        by_contra hfalse
        have hf : s.isDynamic = false := by cases h' : s.isDynamic <;> simp_all
        have := List.length_pos_of_mem (l := p.filter fun s => !s.isDynamic)
          (List.mem_filter.mpr ⟨hs, by rw [hf]; rfl⟩); omega
      rcases hc_allDynamic_implies_link hN hp hall with rfl | hdl
      · exact hne rfl
      · exact hnod hdl
    have hnot_s1d0 : ¬ (ns = 1 ∧ nd = 0) := by
      rintro ⟨h1, h0⟩
      have hlen1 : p.length = 1 := by omega
      obtain ⟨s, rfl⟩ := List.length_eq_one_iff.mp hlen1
      have hs : s.isDynamic = false := by
        cases h' : s.isDynamic
        · rfl
        · have := List.length_pos_of_mem (l := [s].filter fun s => s.isDynamic)
            (List.mem_filter.mpr ⟨List.mem_cons_self, h'⟩); omega
      simp only [FlowPath.isValid_nil, FlowPath.isValid_cons, hs, Bool.false_eq_true,
        ↓reduceIte] at hp
      exact hnos (hp.2 ▸ hp.1)
    rw [hwt]
    by_cases hns2 : 2 ≤ ns
    · have hns_q : (2 : ℚ) ≤ (ns : ℚ) := by exact_mod_cast hns2
      have hnd_q : (0 : ℚ) ≤ (nd : ℚ) := by positivity
      refine ⟨by nlinarith, fun _ => le_trans (min_le_left 2 (1 + 2 * μ)) (by nlinarith)⟩
    · have hns1 : ns = 1 := by omega
      have hnd1 : 1 ≤ nd := by omega
      have hns_q : (ns : ℚ) = 1 := by exact_mod_cast hns1
      have hnd_q : (1 : ℚ) ≤ (nd : ℚ) := by exact_mod_cast hnd1
      refine ⟨by nlinarith, fun hneq => ?_⟩
      have hnd2 : 2 ≤ nd := by
        by_contra hlt; push Not at hlt
        have hnd_eq : nd = 1 := by omega
        have hnd_q1 : (nd : ℚ) = 1 := by exact_mod_cast hnd_eq
        exact hneq (by rw [hns_q, hnd_q1]; ring)
      have hnd_q2 : (2 : ℚ) ≤ (nd : ℚ) := by exact_mod_cast hnd2
      exact le_trans (min_le_right 2 (1 + 2 * μ)) (by nlinarith)

/-- Parameter summary and exact unfolding of `hypercubeReduction μ x` for valid instances. -/
theorem hypercubeReduction_valid_unfold {μ : ℚ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {x : RXC3Instance} (hvalid : isValidHcRXC3 x = true) :
    let n := x.clauses.length / 3
    let m := (3 * n - 1).bits.length
    let M := μ.den + 1
    let βn := 3 * n * (m + 3) * M
    let αn := M * (15 * n * βn + 9 * n * n + 9 * n + 1)
    let eα := hcEAlpha (2 ^ (8 * m)) m n (αn : ℚ)
    let eβ := hcEBeta x m n (βn : ℚ)
    let e1 := hcEOne m n
    x.IsWellFormed ∧ n = x.n ∧ n % 2 = 0 ∧ 12 ≤ n ∧ 6 ≤ m ∧ 3 * n ≤ 2 ^ m ∧
    m ≤ 3 * n ∧ (1 : ℚ) < μ * (M : ℚ) ∧ (1 : ℚ) < (1 - μ) * (M : ℚ) ∧
    hypercubeReduction μ x =
      ⟨singleSwitchHybrid (hypercubeGraph (8 * m)) 1, μ, eα ++ eβ ++ e1,
       (3 * (n : ℚ) * μ * (βn : ℚ) + 6 * (n : ℚ) * (μ + 1) * (βn : ℚ)) +
       (eα.length : ℚ) * μ * (αn : ℚ) + 3 * (n : ℚ) * ((m : ℚ) + 1 + 2 * μ)⟩ := by
  have hnot_bad : (!isValidHcRXC3 x) = false := by simp [hvalid]
  set n := x.clauses.length / 3; set m := (3 * n - 1).bits.length
  set M := μ.den + 1; set βn := 3 * n * (m + 3) * M
  set αn := M * (15 * n * βn + 9 * n * n + 9 * n + 1)
  have hwf : x.IsWellFormed := by
    simp only [isValidHcRXC3_eq, Bool.and_eq_true] at hvalid
    exact (RXC3.wellFormedBool_eq_true_iff x).mp hvalid.1.1
  have hn_eq : n = x.n := by dsimp only [n]; rw [hwf.2.1]; omega
  have hnev : n % 2 = 0 := by
    simp only [isValidHcRXC3_eq, Bool.and_eq_true, beq_iff_eq] at hvalid; omega
  have hn12 : 12 ≤ n := by
    simp only [isValidHcRXC3_eq, Bool.and_eq_true, decide_eq_true_eq] at hvalid; omega
  have hm_eq : m = Nat.clog 2 (3 * n) := by
    have hlog : m = Nat.log 2 (3 * n - 1) + 1 := by
      dsimp only [m]
      rw [Nat.size_eq_bits_len, hc_size_eq_log2 (by omega), Nat.log2_eq_log_two]
    have h1 : 2 ^ Nat.log 2 (3 * n - 1) < 3 * n :=
      (Nat.pow_log_le_self 2 (by omega : 3 * n - 1 ≠ 0)).trans_lt (by omega)
    have h2 : 3 * n ≤ 2 ^ (Nat.log 2 (3 * n - 1) + 1) := by
      have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (3 * n - 1); omega
    have hge : Nat.clog 2 (3 * n) ≤ m := by
      rw [hlog]; exact (Nat.clog_le_iff_le_pow (by omega)).mpr h2
    have hlt : Nat.log 2 (3 * n - 1) < Nat.clog 2 (3 * n) :=
      (Nat.lt_clog_iff_pow_lt (by omega)).mpr h1
    omega
  have hm6 : 6 ≤ m := by
    rw [hm_eq]; have : 2 ^ 5 < 3 * n := by omega
    have := (Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).mpr this; omega
  have h3n_le : 3 * n ≤ 2 ^ m := by rw [hm_eq]; exact Nat.le_pow_clog (by omega) _
  have h2m_lt : 2 ^ m < 6 * n := by
    have hlt : 2 ^ (m - 1) < 3 * n := by
      rw [hm_eq]; exact Nat.pow_pred_clog_lt_self (b := 2) (by omega)
    have : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.pow_succ, mul_comm]
    omega
  have hm_le_3n : m ≤ 3 * n := by
    have hpow : ∀ k, 2 ≤ k → k ≤ 2 ^ (k - 1) := by
      intro k hk; induction k with
      | zero => omega
      | succ r ih =>
        by_cases hr : r ≤ 1
        · interval_cases r <;> omega
        · have := ih (by omega); simp only [Nat.add_sub_cancel] at this ⊢
          rw [show r = (r - 1) + 1 by omega, Nat.pow_succ]; omega
    have hlt : 2 ^ (m - 1) < 3 * n := by
      rw [hm_eq]; exact Nat.pow_pred_clog_lt_self (b := 2) (by omega)
    have := hpow m (by omega); omega
  have hμM : (1 : ℚ) < μ * (M : ℚ) := by
    have hnum_pos : (1 : ℤ) ≤ μ.num := by
      have : (0 : ℤ) < μ.num := Rat.num_pos.mpr hμ0; omega
    have hnum_q : (1 : ℚ) ≤ (μ.num : ℚ) := by exact_mod_cast hnum_pos
    have hden_pos : (0 : ℚ) < (μ.den : ℚ) := by exact_mod_cast μ.den_pos
    have hEq : μ * (μ.den : ℚ) = (μ.num : ℚ) := Rat.mul_den_eq_num μ
    have hM_q : (M : ℚ) = (μ.den : ℚ) + 1 := by dsimp [M]; push_cast; ring
    rw [hM_q]; nlinarith
  have h1μM : (1 : ℚ) < (1 - μ) * (M : ℚ) := by
    have hnum_lt : μ.num + 1 ≤ (μ.den : ℤ) := by
      have : (μ.num : ℚ) < (μ.den : ℚ) := by
        have hEq := Rat.mul_den_eq_num μ
        have hdp : (0 : ℚ) < (μ.den : ℚ) := by exact_mod_cast μ.den_pos
        nlinarith
      have : μ.num < (μ.den : ℤ) := by exact_mod_cast this
      omega
    have hsub_q : (1 : ℚ) ≤ (μ.den : ℚ) - (μ.num : ℚ) := by
      have : (1 : ℤ) ≤ (μ.den : ℤ) - μ.num := by omega
      exact_mod_cast this
    have hEq : μ * (μ.den : ℚ) = (μ.num : ℚ) := Rat.mul_den_eq_num μ
    have hM_q : (M : ℚ) = (μ.den : ℚ) + 1 := by dsimp [M]; push_cast; ring
    have h1μ_pos : 0 < 1 - μ := by linarith
    rw [hM_q]; nlinarith
  have hcap : 2 ^ (8 * m) ≤ ((6 * n) * (6 * n)) * ((6 * n) * (6 * n)) *
      (((6 * n) * (6 * n)) * ((6 * n) * (6 * n))) := by
    have h8 : 2 ^ (8 * m) = (2 ^ m) ^ 8 := by rw [← Nat.pow_mul, mul_comm]
    rw [h8]
    calc (2 ^ m) ^ 8 ≤ (6 * n) ^ 8 := Nat.pow_le_pow_left (le_of_lt h2m_lt) 8
      _ = _ := by ring
  have hN_eq : min (((6 * n) * (6 * n)) * ((6 * n) * (6 * n)) *
      (((6 * n) * (6 * n)) * ((6 * n) * (6 * n)))) (2 ^ (8 * m)) = 2 ^ (8 * m) :=
    min_eq_right hcap
  refine ⟨hwf, hn_eq, hnev, hn12, hm6, h3n_le, hm_le_3n, hμM, h1μM, ?_⟩
  simp [hypercubeReduction_eq, hnot_bad, n, m, M, hN_eq, hypercubeFamily_firstGraphGe_pow]

/-- Helper for summing constant lower bounds over a list. -/
theorem sum_ge_length_mul {α : Type*} (L : List α) (f : α → ℚ) (c : ℚ)
    (h : ∀ a ∈ L, c ≤ f a) : (L.length : ℚ) * c ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have := h a List.mem_cons_self
    have := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    linarith

private theorem hc_force_each_lt {α : Type*} (L : List α) (f : α → ℚ) (c Δ : ℚ)
    (hlb : ∀ a ∈ L, c ≤ f a) (hub : (L.map f).sum < (L.length : ℚ) * c + Δ) :
    ∀ a ∈ L, f a < c + Δ := by
  intro a0 ha0
  by_contra hge
  push Not at hge
  obtain ⟨L1, L2, hL⟩ := List.append_of_mem ha0
  have h1 := sum_ge_length_mul L1 f c (fun a ha => hlb a (hL ▸ List.mem_append_left _ ha))
  have h2 := sum_ge_length_mul L2 f c
    (fun a ha => hlb a (hL ▸ List.mem_append_right _ (List.mem_cons_of_mem _ ha)))
  have hlen : (L.length : ℚ) = (L1.length : ℚ) + 1 + (L2.length : ℚ) := by
    rw [hL, List.length_append, List.length_cons]; push_cast; ring
  have hsum : (L.map f).sum = (L1.map f).sum + f a0 + (L2.map f).sum := by
    rw [hL, List.map_append, List.sum_append, List.map_cons, List.sum_cons]; ring
  rw [hlen] at hub; linarith

/-! ### `α`-demand and `β`-demand forcing claims (`allEalpha`, `allEbeta`) -/

/-- **Claim (`allEalpha`)**: Every directed edge `(u,
  v) ∈ E_α` is necessarily a dynamic link in `N`,
and the total workload cost of flow-paths serving `E_α` is `κ_α = |E_α| μ α`. -/
theorem claim_allEalpha {μ : ℚ} (hμ0 : 0 < μ) (hμ1 : μ < 1) {x : RXC3Instance}
    (hvalid : isValidHcRXC3 x = true)
    {N : Finset (ℕ × ℕ)} {φ : ℕ → ℕ → List AugmentedStep}
    (hN : (hypercubeReduction μ x).network.IsConfiguration N)
    (hφ : ∀ d ∈ (hypercubeReduction μ x).demands,
      FlowPath.IsValid (hypercubeReduction μ x).network N d.u d.v (φ d.u d.v) ∧
      FlowPath.SatisfiesBounds 3 ⊤ ⊤ (φ d.u d.v))
    (hcost : totalWorkloadCost (hypercubeReduction μ x) φ ≤ (hypercubeReduction μ x).kappa) :
    let n := x.clauses.length / 3
    let m := (3 * n - 1).bits.length
    let M := μ.den + 1
    let βn := 3 * n * (m + 3) * M
    let αn := M * (15 * n * βn + 9 * n * n + 9 * n + 1)
    let eα := hcEAlpha (2 ^ (8 * m)) m n (αn : ℚ)
    (∀ d ∈ eα, (hypercubeReduction μ x).network.HasDynamicLink N d.u d.v) ∧
    (eα.map fun d =>
      d.amount * FlowPath.weight (hypercubeReduction μ x).network μ d.u (φ d.u d.v)).sum =
      (eα.length : ℚ) * μ * (αn : ℚ) := by
  obtain ⟨hwf, hn_eq, hnev, hn12, hm6, h3n_le, hm_le_3n, hμM, _, hred⟩ :=
    hypercubeReduction_valid_unfold hμ0 hμ1 hvalid
  set n := x.clauses.length / 3; set m := (3 * n - 1).bits.length
  set M := μ.den + 1; set βn := 3 * n * (m + 3) * M
  set αn := M * (15 * n * βn + 9 * n * n + 9 * n + 1)
  set eα := hcEAlpha (2 ^ (8 * m)) m n (αn : ℚ)
  set eβ := hcEBeta x m n (βn : ℚ)
  set e1 := hcEOne m n
  set G := singleSwitchHybrid (hypercubeGraph (8 * m)) 1
  rw [hred] at hN hφ hcost ⊢; dsimp only
  have hα_props : ∀ d ∈ eα, d.u ≠ d.v ∧ d.amount = (αn : ℚ) ∧
      ¬ (∃ w, G.HasStaticLink d.u d.v w) := by
    intro d hd
    rcases List.mem_append.mp hd with hP | hW
    · simp only [hcEAlphaP_eq, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq] at hP
      obtain ⟨z, ⟨_, hdz, _⟩, rfl⟩ := hP
      refine ⟨(hcComp_ne (by omega)).symm, rfl, fun hst => ?_⟩
      obtain ⟨_, _, hham⟩ := (hasStaticLink_hypercube_iff m z (hcComp m z)).mp hst
      have h1 := hcDist_le_add_hcHamming m (hcComp m z) z
      rw [hcDist_hcComp, hcHamming_symm] at h1; omega
    · simp only [hcEAlphaW_eq, List.mem_map] at hW
      obtain ⟨p, hp, rfl⟩ := hW
      have hcm := (claim_matching hm6 hnev h3n_le).1 p hp
      exact ⟨hcm.2.2.1, rfl, hcm.2.2.2⟩
  have hα_each : ∀ d ∈ eα, μ * (αn : ℚ) ≤ d.amount * FlowPath.weight G μ d.u (φ d.u d.v) := by
    intro d hd
    have hpr := hα_props d hd
    have hge := (hc_weight_ge_clean hμ0 hμ1 hN hpr.1
      (hφ d (List.mem_append_left _ (List.mem_append_left _ hd))).1).1
    rw [hpr.2.1, mul_comm]; exact mul_le_mul_of_nonneg_left hge (by positivity)
  have hβ_nn : 0 ≤ (eβ.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum := by
    refine List.sum_nonneg fun q hq => ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq
    have hwt := hc_weight_eq_counts (μ := μ)
      (hφ d (List.mem_append_left _ (List.mem_append_right _ hd))).1
    have hda : 0 ≤ d.amount := by
      simp only [eβ, hcEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hd
      obtain ⟨_, _, rfl | rfl | rfl⟩ := hd <;> positivity
    rw [hwt]; exact mul_nonneg hda (by positivity)
  have h1_nn : 0 ≤ (e1.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum := by
    refine List.sum_nonneg fun q hq => ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq
    have hwt := hc_weight_eq_counts (μ := μ) (hφ d (List.mem_append_right _ hd)).1
    have hda : 0 ≤ d.amount := by
      simp only [e1, hcEOne_eq, List.mem_map] at hd; obtain ⟨_, _, rfl⟩ := hd; norm_num
    rw [hwt]; exact mul_nonneg hda (by positivity)
  -- `κ_β + κ_1 < μ * αn`!
  have hgap : (3 * (n : ℚ) * μ * (βn : ℚ) + 6 * (n : ℚ) * (μ + 1) * (βn : ℚ)) +
      3 * (n : ℚ) * ((m : ℚ) + 1 + 2 * μ) < μ * (αn : ℚ) := by
    have hm_q : (m : ℚ) ≤ 3 * (n : ℚ) := by exact_mod_cast hm_le_3n
    have hn_nn : (0 : ℚ) ≤ (n : ℚ) := by positivity
    have hβ_nn' : (0 : ℚ) ≤ (βn : ℚ) := by positivity
    have h1 : (3 * (n : ℚ) * μ * (βn : ℚ) + 6 * (n : ℚ) * (μ + 1) * (βn : ℚ)) +
        3 * (n : ℚ) * ((m : ℚ) + 1 + 2 * μ) <
        15 * (n : ℚ) * (βn : ℚ) + 9 * (n : ℚ) ^ 2 + 9 * (n : ℚ) + 1 := by
      have ha : 3 * (n : ℚ) * μ * (βn : ℚ) ≤ 3 * (n : ℚ) * (βn : ℚ) := by
        have hnb : (0 : ℚ) ≤ (n : ℚ) * (βn : ℚ) := by positivity
        nlinarith only [hμ1, hnb]
      have hb : 6 * (n : ℚ) * (μ + 1) * (βn : ℚ) ≤ 12 * (n : ℚ) * (βn : ℚ) := by
        have hnb : (0 : ℚ) ≤ (n : ℚ) * (βn : ℚ) := by positivity
        nlinarith only [hμ1, hnb]
      have hc : 3 * (n : ℚ) * (m : ℚ) ≤ 9 * (n : ℚ) ^ 2 := by nlinarith only [hm_q, hn_nn]
      have hd : 3 * (n : ℚ) * (1 + 2 * μ) ≤ 9 * (n : ℚ) := by nlinarith only [hμ1, hn_nn]
      linarith only [ha, hb, hc, hd]
    have h2 : (αn : ℚ) =
      (M : ℚ) * (15 * (n : ℚ) * (βn : ℚ) + 9 * (n : ℚ) ^ 2 + 9 * (n : ℚ) + 1) := by
      dsimp [αn]; push_cast; ring
    rw [h2]; nlinarith
  have hα_ub : (eα.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum <
      (eα.length : ℚ) * μ * (αn : ℚ) + μ * (αn : ℚ) := by
    simp only [totalWorkloadCost_eq] at hcost
    rw [List.map_append, List.sum_append, List.map_append, List.sum_append] at hcost
    linarith
  -- Every `d ∈ eα` has `FlowPath.weight = μ`, hence ALSO `G.HasDynamicLink N d.u d.v`!
  have hall_wt : ∀ d ∈ eα, FlowPath.weight G μ d.u (φ d.u d.v) = μ := by
    intro d0 hd0
    by_contra hneq
    have hpr := hα_props d0 hd0
    have h2μ := ((hc_weight_ge_clean hμ0 hμ1 hN hpr.1
      (hφ d0 (List.mem_append_left _ (List.mem_append_left _ hd0))).1).2 hpr.2.2).1 hneq
    obtain ⟨L1, L2, hL⟩ := List.append_of_mem hd0
    have h1 := sum_ge_length_mul L1 (fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v))
      (μ * (αn : ℚ)) (fun d hd => hα_each d (hL ▸ List.mem_append_left _ hd))
    have h2 := sum_ge_length_mul L2 (fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v))
      (μ * (αn : ℚ))
        (fun d hd => hα_each d (hL ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hd)))
    have hlen_eq : (eα.length : ℚ) = (L1.length : ℚ) + 1 + (L2.length : ℚ) := by
      rw [hL, List.length_append, List.length_cons]; push_cast; ring
    have hsum_eq : (eα.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum =
        (L1.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum +
        d0.amount * FlowPath.weight G μ d0.u (φ d0.u d0.v) +
        (L2.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum := by
      rw [hL, List.map_append, List.sum_append, List.map_cons, List.sum_cons]; ring
    have hd0_ge : 2 * μ * (αn : ℚ) ≤ d0.amount * FlowPath.weight G μ d0.u (φ d0.u d0.v) := by
      rw [hpr.2.1, mul_comm]; exact mul_le_mul_of_nonneg_left h2μ (by positivity)
    rw [hlen_eq] at hα_ub; linarith
  refine ⟨fun d hd => ?_, ?_⟩
  · by_contra hnod
    have hpr := hα_props d hd
    have hge := ((hc_weight_ge_clean hμ0 hμ1 hN hpr.1
      (hφ d (List.mem_append_left _ (List.mem_append_left _ hd))).1).2 hpr.2.2).2 hnod |>.1
    rw [hall_wt d hd] at hge; linarith
  · have hcongr : (eα.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)) =
        List.replicate eα.length (μ * (αn : ℚ)) := by
      rw [← List.map_const' (b := μ * (αn : ℚ)) (l := eα)]
      refine List.map_congr_left fun d hd => ?_
      rw [(hα_props d hd).2.1, hall_wt d hd]; ring
    rw [hcongr, List.sum_replicate, nsmul_eq_mul]; ring

/-- **Claim (`allEbeta`)**: Exactly `3n` `β`-demands are routed by a solitary dynamic link (weight
`μ β`), exactly `6n` by one static link and one dynamic link (weight `(1 + μ) β`), and the total
`β`-workload cost is `κ_β`. -/
theorem claim_allEbeta {μ : ℚ} (hμ0 : 0 < μ) (hμ1 : μ < 1) {x : RXC3Instance}
    (hvalid : isValidHcRXC3 x = true)
    {N : Finset (ℕ × ℕ)} {φ : ℕ → ℕ → List AugmentedStep}
    (hN : (hypercubeReduction μ x).network.IsConfiguration N)
    (hφ : ∀ d ∈ (hypercubeReduction μ x).demands,
      FlowPath.IsValid (hypercubeReduction μ x).network N d.u d.v (φ d.u d.v) ∧
      FlowPath.SatisfiesBounds 3 ⊤ ⊤ (φ d.u d.v))
    (hcost : totalWorkloadCost (hypercubeReduction μ x) φ ≤ (hypercubeReduction μ x).kappa) :
    let n := x.clauses.length / 3
    let m := (3 * n - 1).bits.length
    let M := μ.den + 1
    let βn := 3 * n * (m + 3) * M
    let eβ := hcEBeta x m n (βn : ℚ)
    let G := (hypercubeReduction μ x).network
    (eβ.filter fun d => decide (FlowPath.weight G μ d.u (φ d.u d.v) = μ)).length = 3 * n ∧
    (eβ.filter fun d => decide (FlowPath.weight G μ d.u (φ d.u d.v) = 1 + μ)).length = 6 * n ∧
    (eβ.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum =
      3 * (n : ℚ) * μ * (βn : ℚ) + 6 * (n : ℚ) * (μ + 1) * (βn : ℚ) := by
  classical
  obtain ⟨hα_dyn, hα_cost⟩ := claim_allEalpha hμ0 hμ1 hvalid hN hφ hcost
  obtain ⟨hwf, hn_eq, hnev, hn12, hm6, h3n_le, hm_le_3n, hμM, h1μM, hred⟩ :=
    hypercubeReduction_valid_unfold hμ0 hμ1 hvalid
  set n := x.clauses.length / 3; set m := (3 * n - 1).bits.length
  set M := μ.den + 1; set βn := 3 * n * (m + 3) * M
  set αn := M * (15 * n * βn + 9 * n * n + 9 * n + 1)
  set eα := hcEAlpha (2 ^ (8 * m)) m n (αn : ℚ)
  set eβ := hcEBeta x m n (βn : ℚ)
  set e1 := hcEOne m n
  set G := singleSwitchHybrid (hypercubeGraph (8 * m)) 1
  rw [hred] at hN hφ hcost hα_dyn hα_cost ⊢; dsimp only at hα_dyn hα_cost ⊢
  have hβ_len : eβ.length = 9 * n := by
    simp only [eβ, hcEBeta_eq, List.length_flatMap, List.length_cons, List.length_nil]
    rw [show (List.range (3 * n)).map (fun _ => 3) = List.replicate (3 * n) 3 by
      simp [List.map_const'], List.sum_replicate, smul_eq_mul]; omega
  -- Every `d ∈ eβ` has `d.u ∈ V_{3m+1}`, `d.v ∈ V_{4m}`, `d.u ≠ d.v`, no static link, `d.amount =
  -- βn`.
  have hβ_props : ∀ d ∈ eβ, d.u ≠ d.v ∧ d.amount = (βn : ℚ) ∧
      ¬ (∃ w, G.HasStaticLink d.u d.v w) := by
    intro d hd
    simp only [eβ, hcEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hd
    obtain ⟨j, hj, hmem⟩ := hd
    have hc := hwf.2.2.2.1 (x.clauses.getD j [])
      (hc_getD_mem_of_lt (by rw [hwf.2.1, ← hn_eq]; exact hj))
    have hci : ∀ t < 3, (x.clauses.getD j []).getD t 0 < 3 * n := fun t ht => by
      rw [hn_eq]; exact hc.2.2 _ (hc_getD_mem_of_lt (by rw [hc.1]; exact ht))
    rcases hmem with rfl | rfl | rfl
    · have hd1 := (hcAssocClause_dist (by omega) (lt_of_lt_of_le hj h3n_le)
        (show 0 < 3 by omega)).2
      have hd2 := (hcElem_dist (lt_of_lt_of_le (hci 0 (by omega)) h3n_le)).2
      refine ⟨fun h => by dsimp only at h; rw [h] at hd1; omega, rfl, fun hst => ?_⟩
      obtain ⟨_, _, hham⟩ := (hasStaticLink_hypercube_iff m _ _).mp hst
      have htri := hcDist_le_add_hcHamming m (hcElem m ((x.clauses.getD j []).getD 0 0))
        (hcAssocClause m j 0)
      rw [hcHamming_symm] at htri; dsimp only at hham; omega
    · have hd1 := (hcAssocClause_dist (by omega) (lt_of_lt_of_le hj h3n_le)
        (show 1 < 3 by omega)).2
      have hd2 := (hcElem_dist (lt_of_lt_of_le (hci 1 (by omega)) h3n_le)).2
      refine ⟨fun h => by dsimp only at h; rw [h] at hd1; omega, rfl, fun hst => ?_⟩
      obtain ⟨_, _, hham⟩ := (hasStaticLink_hypercube_iff m _ _).mp hst
      have htri := hcDist_le_add_hcHamming m (hcElem m ((x.clauses.getD j []).getD 1 0))
        (hcAssocClause m j 1)
      rw [hcHamming_symm] at htri; dsimp only at hham; omega
    · have hd1 := (hcAssocClause_dist (by omega) (lt_of_lt_of_le hj h3n_le)
        (show 2 < 3 by omega)).2
      have hd2 := (hcElem_dist (lt_of_lt_of_le (hci 2 (by omega)) h3n_le)).2
      refine ⟨fun h => by dsimp only at h; rw [h] at hd1; omega, rfl, fun hst => ?_⟩
      obtain ⟨_, _, hham⟩ := (hasStaticLink_hypercube_iff m _ _).mp hst
      have htri := hcDist_le_add_hcHamming m (hcElem m ((x.clauses.getD j []).getD 2 0))
        (hcAssocClause m j 2)
      rw [hcHamming_symm] at htri; dsimp only at hham; omega
  -- `eβ` has `Nodup` source vertices `d.u`!
  have hβ_u_inj : ∀ d1 ∈ eβ, ∀ d2 ∈ eβ, d1.u = d2.u → d1 = d2 := by
    intro d1 hd1 d2 hd2 hueq
    simp only [eβ, hcEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hd1 hd2
    obtain ⟨j1, hj1, rfl | rfl | rfl⟩ := hd1 <;>
      obtain ⟨j2, hj2, rfl | rfl | rfl⟩ := hd2 <;>
      obtain ⟨rfl, ht⟩ := hcAssocClause_inj (by omega) (lt_of_lt_of_le hj1 h3n_le)
        (lt_of_lt_of_le hj2 h3n_le) (by omega) (by omega) hueq <;>
      first | rfl | omega
  -- `eβ` is `Nodup`!
  have hβ_nd : eβ.Nodup := by
    simp only [eβ, hcEBeta_eq]; rw [List.nodup_flatMap]
    refine ⟨fun j hj => ?_,
      List.nodup_range.pairwise_of_forall_ne fun j1 h1 j2 h2 hne d hd1 hd2 => ?_⟩
    · rw [List.mem_range] at hj
      have hne_u : ∀ t1 < 3, ∀ t2 < 3, t1 ≠ t2 → hcAssocClause m j t1 ≠ hcAssocClause m j t2 :=
        fun t1 ht1 t2 ht2 hne heq => hne (hcAssocClause_inj (by omega) (lt_of_lt_of_le hj h3n_le)
          (lt_of_lt_of_le hj h3n_le) ht1 ht2 heq).2
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      exact ⟨⟨fun h => hne_u 0 (by omega) 1 (by omega) (by omega) (congrArg Demand.u h),
              fun h => hne_u 0 (by omega) 2 (by omega) (by omega) (congrArg Demand.u h)⟩,
             fun h => hne_u 1 (by omega) 2 (by omega) (by omega) (congrArg Demand.u h)⟩
    · rw [List.mem_range] at h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd1 hd2
      rcases hd1 with rfl | rfl | rfl <;> rcases hd2 with h | h | h <;>
        exact hne (hcAssocClause_inj (by omega) (lt_of_lt_of_le h1 h3n_le)
          (lt_of_lt_of_le h2 h3n_le) (by omega) (by omega) (congrArg Demand.u h)).1
  -- At most `3n` demands in `eβ` can have `G.HasDynamicLink N d.u d.v` (each `d.v ∈ X` has degree
  -- 1!)
  let eβ_dyn := eβ.filter fun d => decide (G.HasDynamicLink N d.u d.v)
  have hβ_dyn_le : eβ_dyn.length ≤ 3 * n := by
    rw [← List.toFinset_card_of_nodup (hβ_nd.filter _)]
    have hinj : Set.InjOn Demand.v ↑eβ_dyn.toFinset := by
      intro d1 hd1 d2 hd2 hv
      have h1 := List.mem_filter.mp (List.mem_toFinset.mp hd1)
      have h2 := List.mem_filter.mp (List.mem_toFinset.mp hd2)
      have hu : d1.u = d2.u := hc_dyn_deg1 hN (hc_dyn_symm (of_decide_eq_true h1.2))
        (hv ▸ hc_dyn_symm (of_decide_eq_true h2.2))
      exact hβ_u_inj d1 h1.1 d2 h2.1 hu
    calc eβ_dyn.toFinset.card
        = (eβ_dyn.toFinset.image Demand.v).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.range (3 * n)).image (hcElem m)).card := by
        refine Finset.card_le_card fun v hv => ?_
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
        have hd' := (List.mem_filter.mp (List.mem_toFinset.mp hd)).1
        simp only [eβ, hcEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at hd'
        obtain ⟨j, hj, hmem⟩ := hd'
        have hc := hwf.2.2.2.1 (x.clauses.getD j [])
          (hc_getD_mem_of_lt (by rw [hwf.2.1, ← hn_eq]; exact hj))
        have hci : ∀ t < 3, (x.clauses.getD j []).getD t 0 < 3 * n := fun t ht => by
          rw [hn_eq]; exact hc.2.2 _ (hc_getD_mem_of_lt (by rw [hc.1]; exact ht))
        rcases hmem with rfl | rfl | rfl
        · exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (hci 0 (by omega)), rfl⟩
        · exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (hci 1 (by omega)), rfl⟩
        · exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (hci 2 (by omega)), rfl⟩
      _ ≤ 3 * n := Finset.card_image_le.trans (by simp)
  -- `eβ` cost upper bound from `hcost` and `hα_cost`:
  have h1_nn : 0 ≤ (e1.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum := by
    refine List.sum_nonneg fun q hq => ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq
    have hwt := hc_weight_eq_counts (μ := μ) (hφ d (List.mem_append_right _ hd)).1
    have hda : 0 ≤ d.amount := by
      simp only [e1, hcEOne_eq, List.mem_map] at hd; obtain ⟨_, _, rfl⟩ := hd; norm_num
    rw [hwt]; exact mul_nonneg hda (by positivity)
  have hβ_ub : (eβ.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum ≤
      3 * (n : ℚ) * μ * (βn : ℚ) + 6 * (n : ℚ) * (μ + 1) * (βn : ℚ) +
      3 * (n : ℚ) * ((m : ℚ) + 1 + 2 * μ) := by
    simp only [totalWorkloadCost_eq] at hcost
    rw [List.map_append, List.sum_append, List.map_append, List.sum_append, hα_cost] at hcost
    linarith
  -- Key arithmetic: `3 * n * (m + 1 + 2μ) < μ * βn` AND `< (1 - μ) * βn` (hence `< βn`)!
  have hβ_gap1 : 3 * (n : ℚ) * ((m : ℚ) + 1 + 2 * μ) < μ * (βn : ℚ) := by
    have h1 : (βn : ℚ) = 3 * (n : ℚ) * ((m : ℚ) + 3) * (M : ℚ) := by dsimp [βn]; push_cast; ring
    have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
    rw [h1]
    have hlt1 : 3 * (n : ℚ) * ((m : ℚ) + 1 + 2 * μ) < 3 * (n : ℚ) * ((m : ℚ) + 3) := by nlinarith
    have hpos2 : (0 : ℚ) < 3 * (n : ℚ) * ((m : ℚ) + 3) := by positivity
    nlinarith
  have hβ_gap2 : 3 * (n : ℚ) * ((m : ℚ) + 1 + 2 * μ) < (1 - μ) * (βn : ℚ) := by
    have h1 : (βn : ℚ) = 3 * (n : ℚ) * ((m : ℚ) + 3) * (M : ℚ) := by dsimp [βn]; push_cast; ring
    have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
    rw [h1]
    have hlt1 : 3 * (n : ℚ) * ((m : ℚ) + 1 + 2 * μ) < 3 * (n : ℚ) * ((m : ℚ) + 3) := by nlinarith
    have hpos2 : (0 : ℚ) < 3 * (n : ℚ) * ((m : ℚ) + 3) := by positivity
    nlinarith
  -- Split `eβ` by `eβ_dyn` and `¬ eβ_dyn`!
  have hsplit_sum : ∀ (Ls : List Demand) (f : Demand → ℚ) (p : Demand → Bool),
      (Ls.map f).sum = ((Ls.filter p).map f).sum + ((Ls.filter fun z => !p z).map f).sum := by
    intro Ls f p; induction Ls with | nil => simp | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]; cases p a <;> simp [ih] <;> ring
  have hdyn_lb_each : ∀ d ∈ eβ_dyn,
      μ * (βn : ℚ) ≤ d.amount * FlowPath.weight G μ d.u (φ d.u d.v) := fun d hd => by
    have hm' := (List.mem_filter.mp hd).1
    have hpr := hβ_props d hm'
    have hge := (hc_weight_ge_clean hμ0 hμ1 hN hpr.1
      (hφ d (List.mem_append_left _ (List.mem_append_right _ hm'))).1).1
    rw [hpr.2.1, mul_comm]; exact mul_le_mul_of_nonneg_left hge (by positivity)
  have hdyn_lb : (eβ_dyn.length : ℚ) * (μ * (βn : ℚ)) ≤
      (eβ_dyn.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum :=
    sum_ge_length_mul _ _ _ hdyn_lb_each
  let eβ_non := eβ.filter fun d => !decide (G.HasDynamicLink N d.u d.v)
  have hnon_lb_each : ∀ d ∈ eβ_non,
      (1 + μ) * (βn : ℚ) ≤ d.amount * FlowPath.weight G μ d.u (φ d.u d.v) := fun d hd => by
    obtain ⟨hm', hnod⟩ := List.mem_filter.mp hd
    have hpr := hβ_props d hm'
    have hge := ((hc_weight_ge_clean hμ0 hμ1 hN hpr.1
      (hφ d (List.mem_append_left _ (List.mem_append_right _ hm'))).1).2 hpr.2.2).2
      (by simpa using hnod) |>.1
    rw [hpr.2.1, mul_comm]; exact mul_le_mul_of_nonneg_left hge (by positivity)
  have hnon_lb : (eβ_non.length : ℚ) * ((1 + μ) * (βn : ℚ)) ≤
      (eβ_non.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum :=
    sum_ge_length_mul _ _ _ hnon_lb_each
  have hlen_split := hc_length_filter_add_not
    (p := fun d : Demand => decide (G.HasDynamicLink N d.u d.v)) (l := eβ)
  rw [hβ_len] at hlen_split
  -- First force `eβ_dyn.length = 3 * n`!
  have hdyn_eq_3n : eβ_dyn.length = 3 * n := by
    by_contra hne
    have hlt : eβ_dyn.length + 1 ≤ 3 * n := by omega
    have hsum := hsplit_sum eβ (fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v))
      (fun d => decide (G.HasDynamicLink N d.u d.v))
    have hd_q : (eβ_dyn.length : ℚ) ≤ 3 * (n : ℚ) - 1 := by
      have : (eβ_dyn.length : ℚ) + 1 ≤ 3 * (n : ℚ) := by exact_mod_cast hlt
      linarith
    have hn_q : (eβ_non.length : ℚ) = 9 * (n : ℚ) - (eβ_dyn.length : ℚ) := by
      have : (eβ_dyn.length : ℚ) + (eβ_non.length : ℚ) = 9 * (n : ℚ) := by exact_mod_cast hlen_split
      linarith
    have hβ_nn' : (0 : ℚ) ≤ (βn : ℚ) := by positivity
    rw [hn_q] at hnon_lb
    nlinarith
  have hnon_eq_6n : eβ_non.length = 6 * n := by
    change eβ_dyn.length + eβ_non.length = 9 * n at hlen_split; omega
  have hsum_all := hsplit_sum eβ (fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v))
    (fun d => decide (G.HasDynamicLink N d.u d.v))
  have h3n_q : (eβ_dyn.length : ℚ) = 3 * (n : ℚ) := by exact_mod_cast hdyn_eq_3n
  have h6n_q : (eβ_non.length : ℚ) = 6 * (n : ℚ) := by exact_mod_cast hnon_eq_6n
  -- Next force EVERY `d ∈ eβ_dyn` to have `weight = μ` AND EVERY `d ∈ eβ_non` to have `weight = 1 +
  -- μ`!
  have hall_dyn_wt : ∀ d ∈ eβ_dyn, FlowPath.weight G μ d.u (φ d.u d.v) = μ := by
    have hub_dyn : (eβ_dyn.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum <
        (eβ_dyn.length : ℚ) * (μ * (βn : ℚ)) + μ * (βn : ℚ) := by
      rw [h3n_q]; rw [h6n_q] at hnon_lb
      linarith only [hβ_ub, hsum_all, hnon_lb, hβ_gap1]
    have hlt_each := hc_force_each_lt eβ_dyn _ _ _ hdyn_lb_each hub_dyn
    intro d0 hd0
    by_contra hneq
    have hm0 := (List.mem_filter.mp hd0).1
    have hpr := hβ_props d0 hm0
    have h2μ := ((hc_weight_ge_clean hμ0 hμ1 hN hpr.1
      (hφ d0 (List.mem_append_left _ (List.mem_append_right _ hm0))).1).2 hpr.2.2).1 hneq
    have hd0_ge : 2 * μ * (βn : ℚ) ≤ d0.amount * FlowPath.weight G μ d0.u (φ d0.u d0.v) := by
      rw [hpr.2.1, mul_comm]; exact mul_le_mul_of_nonneg_left h2μ (by positivity)
    linarith only [hlt_each d0 hd0, hd0_ge]
  have hall_non_wt : ∀ d ∈ eβ_non, FlowPath.weight G μ d.u (φ d.u d.v) = 1 + μ := by
    have hub_non1 : (eβ_non.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum <
        (eβ_non.length : ℚ) * ((1 + μ) * (βn : ℚ)) + μ * (βn : ℚ) := by
      rw [h6n_q]; rw [h3n_q] at hdyn_lb
      linarith only [hβ_ub, hsum_all, hdyn_lb, hβ_gap1]
    have hub_non2 : (eβ_non.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum <
        (eβ_non.length : ℚ) * ((1 + μ) * (βn : ℚ)) + (1 - μ) * (βn : ℚ) := by
      rw [h6n_q]; rw [h3n_q] at hdyn_lb
      linarith only [hβ_ub, hsum_all, hdyn_lb, hβ_gap2]
    have hlt1 := hc_force_each_lt eβ_non _ _ _ hnon_lb_each hub_non1
    have hlt2 := hc_force_each_lt eβ_non _ _ _ hnon_lb_each hub_non2
    intro d0 hd0
    by_contra hneq
    obtain ⟨hm0, hnod0⟩ := List.mem_filter.mp hd0
    have hpr := hβ_props d0 hm0
    have hγ := ((hc_weight_ge_clean hμ0 hμ1 hN hpr.1
      (hφ d0 (List.mem_append_left _ (List.mem_append_right _ hm0))).1).2 hpr.2.2).2
      (by simpa using hnod0) |>.2 hneq
    have hd0_ge : min 2 (1 + 2 * μ) * (βn : ℚ) ≤
        d0.amount * FlowPath.weight G μ d0.u (φ d0.u d0.v) := by
      rw [hpr.2.1, mul_comm]; exact mul_le_mul_of_nonneg_left hγ (by positivity)
    rcases min_choice 2 (1 + 2 * μ) with hmin | hmin <;> rw [hmin] at hd0_ge
    · linarith only [hlt2 d0 hd0, hd0_ge]
    · linarith only [hlt1 d0 hd0, hd0_ge]
  -- Conclude all 3 parts of `claim_allEbeta`!
  have hfilt_μ : (eβ.filter fun d => decide (FlowPath.weight G μ d.u (φ d.u d.v) = μ)) =
    eβ_dyn := by
    refine List.filter_congr fun d hd => ?_
    by_cases h : G.HasDynamicLink N d.u d.v
    · simp [h, hall_dyn_wt d (List.mem_filter.mpr ⟨hd, decide_eq_true h⟩)]
    · have := hall_non_wt d (List.mem_filter.mpr ⟨hd, by simp [h]⟩)
      simp [h, this]
  have hfilt_1μ : (eβ.filter fun d => decide (FlowPath.weight G μ d.u (φ d.u d.v) = 1 + μ)) =
      eβ_non := by
    refine List.filter_congr fun d hd => ?_
    by_cases h : G.HasDynamicLink N d.u d.v
    · have := hall_dyn_wt d (List.mem_filter.mpr ⟨hd, decide_eq_true h⟩)
      simp [h, this]
    · simp [h, hall_non_wt d (List.mem_filter.mpr ⟨hd, by simp [h]⟩)]
  refine ⟨by rw [hfilt_μ, hdyn_eq_3n], by rw [hfilt_1μ, hnon_eq_6n], ?_⟩
  rw [hsplit_sum eβ _ (fun d => decide (G.HasDynamicLink N d.u d.v))]
  have hs1 : (eβ_dyn.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)) =
      List.replicate eβ_dyn.length (μ * (βn : ℚ)) := by
    rw [← List.map_const' (b := μ * (βn : ℚ)) (l := eβ_dyn)]
    refine List.map_congr_left fun d hd => ?_
    rw [(hβ_props d (List.mem_filter.mp hd).1).2.1, hall_dyn_wt d hd]; ring
  have hs2 : (eβ_non.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)) =
      List.replicate eβ_non.length ((1 + μ) * (βn : ℚ)) := by
    rw [← List.map_const' (b := (1 + μ) * (βn : ℚ)) (l := eβ_non)]
    refine List.map_congr_left fun d hd => ?_
    rw [(hβ_props d (List.mem_filter.mp hd).1).2.1, hall_non_wt d hd]; ring
  rw [hs1, hs2, List.sum_replicate, List.sum_replicate,
      nsmul_eq_mul, nsmul_eq_mul, hdyn_eq_3n, hnon_eq_6n]
  dsimp only [βn]; push_cast; ring

/-! ### Consecutive-dynamic elimination and `σ = 3` walk structure -/

private theorem hc_isValid_append_iff {G : HybridNetwork} {N : Finset (ℕ × ℕ)} {u v : ℕ}
    {p q : List AugmentedStep} :
    FlowPath.IsValid G N u v (p ++ q) ↔
      FlowPath.IsValid G N u (FlowPath.endpoint u p) p ∧
      FlowPath.IsValid G N (FlowPath.endpoint u p) v q := by
  induction p generalizing u with
  | nil => simp
  | cons s rest ih =>
    simp only [List.cons_append, FlowPath.isValid_cons, FlowPath.endpoint_cons, ih, and_assoc]

/-- Removing any consecutive `d d` pair from a valid walk in a `Δ_S = 1` network never increases
`alternations`, strictly decreases `weight` (when `μ > 0`), and preserves validity. -/
theorem hc_elim_consec_dyn {m : ℕ} {μ : ℚ} (hμ0 : 0 < μ) {N : Finset (ℕ × ℕ)}
    (hN : (singleSwitchHybrid (hypercubeGraph (8 * m)) 1).IsConfiguration N)
    {a b : ℕ} (p : List AugmentedStep)
    (hp : FlowPath.IsValid (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) N a b p) :
    ∃ q : List AugmentedStep,
      FlowPath.IsValid (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) N a b q ∧
      FlowPath.alternations q ≤ FlowPath.alternations p ∧
      FlowPath.weight (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) μ a q ≤
        FlowPath.weight (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) μ a p ∧
      (∀ i < q.length - 1,
        ¬ ((q.getD i ⟨0, false⟩).isDynamic = true ∧
           (q.getD (i + 1) ⟨0, false⟩).isDynamic = true)) := by
  -- Strong induction on `p.length`
  suffices ∀ k (p : List AugmentedStep) a, p.length = k →
      FlowPath.IsValid (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) N a b p →
      ∃ q : List AugmentedStep,
        FlowPath.IsValid (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) N a b q ∧
        FlowPath.alternations q ≤ FlowPath.alternations p ∧
        FlowPath.weight (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) μ a q ≤
          FlowPath.weight (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) μ a p ∧
        (∀ i < q.length - 1,
          ¬ ((q.getD i ⟨0, false⟩).isDynamic = true ∧
             (q.getD (i + 1) ⟨0, false⟩).isDynamic = true)) by
    exact this p.length p a rfl hp
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p a hlen hp
    by_cases hcon : ∃ i < p.length - 1,
        (p.getD i ⟨0, false⟩).isDynamic = true ∧ (p.getD (i + 1) ⟨0, false⟩).isDynamic = true
    · obtain ⟨i, hi, hdi, hdi1⟩ := hcon
      -- Split `p = L1 ++ [s1, s2] ++ L2` where `L1.length = i`, `s1.isDynamic = s2.isDynamic =
      -- true`!
      have hi1 : i + 1 < p.length := by omega
      let L1 := p.take i
      let s1 := p[i]'(by omega)
      let s2 := p[i + 1]'hi1
      let L2 := p.drop (i + 2)
      have hp_eq : p = L1 ++ [s1, s2] ++ L2 := by
        have h1 : p = p.take i ++ p.drop i := (List.take_append_drop i p).symm
        have h2 : p.drop i = s1 :: p.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
        have h3 : p.drop (i + 1) = s2 :: p.drop (i + 2) := List.drop_eq_getElem_cons hi1
        rw [h2, h3] at h1; simpa [L1, L2] using h1
      have hs1 : s1.isDynamic = true := by
        rw [List.getD_eq_getElem p ⟨0, false⟩ (by omega)] at hdi; exact hdi
      have hs2 : s2.isDynamic = true := by
        rw [List.getD_eq_getElem p ⟨0, false⟩ hi1] at hdi1; exact hdi1
      -- Because `Δ_S = 1`, `s2.next = FlowPath.endpoint a L1`, so `L1 ++ L2` is a valid walk of
      -- length `k - 2`!
      rw [hp_eq] at hp
      obtain ⟨hv12, hv3⟩ := hc_isValid_append_iff.mp hp
      obtain ⟨hv1, hv2⟩ := hc_isValid_append_iff.mp hv12
      simp only [FlowPath.isValid_nil, FlowPath.isValid_cons, hs1, hs2, ↓reduceIte] at hv2
      have hback : s2.next = FlowPath.endpoint a L1 :=
        hc_dyn_deg1 hN hv2.2.1 (hc_dyn_symm hv2.1)
      have hval_short : FlowPath.IsValid (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) N a b (L1
        ++ L2) :=
        hc_isValid_append_iff.mpr ⟨hv1, by
          have hend : FlowPath.endpoint a (L1 ++ [s1, s2]) = s2.next := by
            rw [FlowPath.endpoint_append]; rfl
          rw [hend, hback] at hv3; exact hv3⟩
      have hwt_short : FlowPath.weight (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) μ a (L1 ++
        L2) ≤
          FlowPath.weight (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) μ a (L1 ++ [s1,
            s2] ++ L2) := by
        rw [FlowPath.weight_append, FlowPath.weight_append, FlowPath.weight_append]
        have hend : FlowPath.endpoint a (L1 ++ [s1, s2]) = FlowPath.endpoint a L1 := by
          rw [FlowPath.endpoint_append]; simpa using hback
        rw [hend]
        have hw12 : FlowPath.weight (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) μ
            (FlowPath.endpoint a L1) [s1, s2] = 2 * μ := by
          simp [ hs1, hs2]; ring
        rw [hw12]; linarith
      have halt_short : FlowPath.alternations (L1 ++ L2) ≤
        FlowPath.alternations (L1 ++ [s1, s2] ++ L2) := by
        -- Prove generally: removing two adjacent equal-type elements `[s1, s2]` never increases
        -- `alternations`!
        have hrem : ∀ (A B : List AugmentedStep),
            FlowPath.alternations (A ++ B) ≤ FlowPath.alternations (A ++ [s1, s2] ++ B) := by
          intro A B
          induction A with
          | nil =>
            cases B with
            | nil => simp
            | cons b bs =>
              simp only [List.nil_append, List.cons_append, FlowPath.alternations_cons_cons, hs1,
                hs2]
              cases b.isDynamic <;> simp
          | cons x xs ihx =>
            cases xs with
            | nil =>
              cases B with
              | nil => simp [ hs1, hs2]
              | cons b bs =>
                simp only [List.cons_append, List.nil_append, FlowPath.alternations_cons_cons, hs1,
                  hs2]
                cases x.isDynamic <;> cases b.isDynamic <;> simp; omega
            | cons y ys =>
              simp only [List.cons_append, FlowPath.alternations_cons_cons]
              exact Nat.add_le_add_left ihx _
        exact hrem L1 L2
      have hlen_short : (L1 ++ L2).length < k := by
        rw [← hlen, hp_eq]; simp [List.length_append]
      obtain ⟨q, hq_v, hq_a, hq_w, hq_nc⟩ :=
        ih (L1 ++ L2).length hlen_short (L1 ++ L2) a rfl hval_short
      exact ⟨q, hq_v, le_trans hq_a (hp_eq ▸ halt_short), le_trans hq_w (hp_eq ▸ hwt_short), hq_nc⟩
    · push Not at hcon
      exact ⟨p, hp, le_rfl, le_rfl, fun i hi h => hcon i hi h.1 h.2⟩

/-- Every valid walk with `alternations ≤ 3` and no consecutive dynamic links has at most `2`
dynamic links, and decomposes into one of 3 patterns (`0` dyn, `1` dyn, or `2` dyn with `s* d s+ d`
or `d s+ d s*`). -/
theorem hc_sigma3_structure {p : List AugmentedStep}
    (halt : FlowPath.alternations p ≤ 3)
    (hnc : ∀ i < p.length - 1,
      ¬ ((p.getD i ⟨0, false⟩).isDynamic = true ∧
         (p.getD (i + 1) ⟨0, false⟩).isDynamic = true)) :
    (∀ s ∈ p, s.isDynamic = false) ∨
    (∃ s1 d s2, p = s1 ++ [d] ++ s2 ∧ d.isDynamic = true ∧
      (∀ s ∈ s1, s.isDynamic = false) ∧ (∀ s ∈ s2, s.isDynamic = false)) ∨
    (∃ s1 d1 s2 d2, p = s1 ++ [d1] ++ s2 ++ [d2] ∧
      d1.isDynamic = true ∧ d2.isDynamic = true ∧ 1 ≤ s2.length ∧
      (∀ s ∈ s1, s.isDynamic = false) ∧ (∀ s ∈ s2, s.isDynamic = false)) ∨
    (∃ d1 s2 d2 s3, p = [d1] ++ s2 ++ [d2] ++ s3 ∧
      d1.isDynamic = true ∧ d2.isDynamic = true ∧ 1 ≤ s2.length ∧
      (∀ s ∈ s2, s.isDynamic = false) ∧ (∀ s ∈ s3, s.isDynamic = false)) := by
  -- Decompose `p` by splitting at its first dynamic step (and second if any)!
  have hsplit_first : ∀ (l : List AugmentedStep),
      (∀ s ∈ l, s.isDynamic = false) ∨
      ∃ A d B, l = A ++ [d] ++ B ∧ d.isDynamic = true ∧ (∀ s ∈ A, s.isDynamic = false) := by
    intro l; induction l with
    | nil => left; intro _ h; cases h
    | cons x xs ih =>
      cases hx : x.isDynamic
      · rcases ih with hall | ⟨A, d, B, rfl, hd, hA⟩
        · left; intro s hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact hx
          · exact hall s hs'
        · right; exact ⟨x :: A, d, B, by simp, hd, fun s hs => by
            rcases List.mem_cons.mp hs with rfl | hs'
            · exact hx
            · exact hA s hs'⟩
      · right; exact ⟨[], x, xs, by simp, hx, fun _ h => by cases h⟩
  -- Helper: `alternations (A ++ d :: B) = (if A ≠ [] then 1 else 0) + alternations (d :: B)` when
  -- `A` all-static & `d` dynamic!
  have halt_split : ∀ (A : List AugmentedStep) (d : AugmentedStep) (B : List AugmentedStep),
      (∀ s ∈ A, s.isDynamic = false) → d.isDynamic = true →
      FlowPath.alternations (A ++ d :: B) =
        (if A.isEmpty then 0 else 1) + FlowPath.alternations (d :: B) := by
    intro A d B hA hd
    induction A with
    | nil => simp
    | cons x xs ih =>
      have hx := hA x List.mem_cons_self
      cases xs with
      | nil => simp [ hx, hd]
      | cons y ys =>
        have hy := hA y (List.mem_cons_of_mem _ List.mem_cons_self)
        have hrec := ih (fun s hs => hA s (List.mem_cons_of_mem _ hs))
        simp only [List.cons_append, FlowPath.alternations_cons_cons, hx, hy, bne_self_eq_false,
          ↓reduceIte,
          zero_add, List.isEmpty_cons, Bool.false_eq_true] at hrec ⊢
        exact hrec
  have halt_d_cons : ∀ (d : AugmentedStep) (s : AugmentedStep) (B : List AugmentedStep),
      d.isDynamic = true → s.isDynamic = false →
      FlowPath.alternations (d :: s :: B) = 1 + FlowPath.alternations (s :: B) := by
    intro d s B hd hs; simp [ hd, hs]
  -- Helper: no dynamic step immediately after `d` in `p = A ++ [d] ++ B`!
  have hhead_stat : ∀ (A : List AugmentedStep) (d : AugmentedStep) (B : List AugmentedStep),
      p = A ++ [d] ++ B → d.isDynamic = true →
      ∀ b bs, B = b :: bs → b.isDynamic = false := by
    intro A d B hp hd b bs hB
    by_contra hb
    have hbt : b.isDynamic = true := by cases h' : b.isDynamic <;> simp_all
    have hget1 : p.getD A.length ⟨0, false⟩ = d := by
      rw [hp, List.getD_eq_getElem _ _ (by simp)]
      simp [List.getElem_append_right le_rfl]
    have hget2 : p.getD (A.length + 1) ⟨0, false⟩ = b := by
      rw [hp, hB, List.getD_eq_getElem _ _ (by simp)]
      simp
    exact hnc A.length (by rw [hp, hB]; simp) ⟨hget1 ▸ hd, hget2 ▸ hbt⟩
  rcases hsplit_first p with h0 | ⟨s1, d1, B1, hp1, hd1, hs1⟩
  · exact Or.inl h0
  · rcases hsplit_first B1 with hB1_0 | ⟨s2, d2, B2, hB1, hd2, hs2⟩
    · exact Or.inr (Or.inl ⟨s1, d1, B1, hp1, hd1, hs1, hB1_0⟩)
    · have hs2_pos : 1 ≤ s2.length := by
        cases hs2' : s2 with
        | nil =>
          exfalso
          have := hhead_stat s1 d1 B1 hp1 hd1 d2 B2 (by simpa [hs2'] using hB1)
          rw [hd2] at this; cases this
        | cons _ _ => simp
      rcases hsplit_first B2 with hB2_0 | ⟨s3, d3, B3, hB2, hd3, hs3⟩
      · -- At most 2 dynamic links: check whether `s1 = []` or `B2 = []`!
        by_cases hB2_nil : B2 = []
        · subst hB2_nil
          exact Or.inr (Or.inr (Or.inl ⟨s1, d1, s2, d2, by rw [hp1, hB1]; simp, hd1, hd2, hs2_pos,
            hs1, hs2⟩))
        · -- `B2 ≠ []`, so `s1` MUST be `[]` (otherwise `alternations ≥ 4`!)
          have hs1_nil : s1 = [] := by
            cases hs1' : s1 with
            | nil => rfl
            | cons a as =>
              exfalso
              have hB2_cons : ∃ b bs, B2 = b :: bs := List.exists_cons_of_ne_nil hB2_nil
              obtain ⟨b, bs, hB2c⟩ := hB2_cons
              have hb : b.isDynamic = false :=
                hhead_stat (s1 ++ [d1] ++ s2) d2 B2 (by rw [hp1, hB1]; simp) hd2 b bs hB2c
              have hs2_cons : ∃ c cs, s2 = c :: cs :=
                List.exists_cons_of_ne_nil (by intro h; simp [h] at hs2_pos)
              obtain ⟨c, cs, hs2c⟩ := hs2_cons
              have hc : c.isDynamic = false := hs2 c (by simp [hs2c])
              rw [hp1, hB1, hs1', hs2c, hB2c] at halt
              have ha1 := halt_split (a :: as) d1 (c :: cs ++ [d2] ++ b :: bs)
                (fun z hz => hs1 z (by rwa [hs1'])) hd1
              have ha2 := halt_d_cons d1 c (cs ++ [d2] ++ b :: bs) hd1 hc
              have ha3 := halt_split (c :: cs) d2 (b :: bs)
                (fun z hz => hs2 z (by rwa [hs2c])) hd2
              have ha4 := halt_d_cons d2 b bs hd2 hb
              simp only [List.append_assoc, List.cons_append, List.nil_append,
                List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at ha1 ha2 ha3 ha4 halt
              omega
          subst hs1_nil
          exact Or.inr (Or.inr (Or.inr ⟨d1, s2, d2, B2, by rw [hp1, hB1]; simp, hd1, hd2, hs2_pos,
            hs2, hB2_0⟩))
      · -- 3 dynamic links `d1, d2, d3` with no consecutive `d d` →
        -- `alternations ≥ 4`, contradiction!
        exfalso
        have hs3_pos : 1 ≤ s3.length := by
          cases hs3' : s3 with
          | nil =>
            exfalso
            have := hhead_stat (s1 ++ [d1] ++ s2) d2 B2 (by rw [hp1, hB1]; simp) hd2 d3 B3
              (by simpa [hs3'] using hB2)
            rw [hd3] at this; cases this
          | cons _ _ => simp
        obtain ⟨c, cs, hs2c⟩ := List.exists_cons_of_ne_nil (show s2 ≠ [] from fun h => by
          simp [h] at hs2_pos)
        obtain ⟨b, bs, hs3c⟩ := List.exists_cons_of_ne_nil (show s3 ≠ [] from fun h => by
          simp [h] at hs3_pos)
        have hc : c.isDynamic = false := hs2 c (by rw [hs2c]; exact List.mem_cons_self)
        have hb : b.isDynamic = false := hs3 b (by rw [hs3c]; exact List.mem_cons_self)
        rw [hp1, hB1, hB2, hs2c, hs3c] at halt
        have ha1 := halt_split s1 d1 (c :: cs ++ [d2] ++ b :: bs ++ [d3] ++ B3) hs1 hd1
        have ha2 := halt_d_cons d1 c (cs ++ [d2] ++ b :: bs ++ [d3] ++ B3) hd1 hc
        have ha3 := halt_split (c :: cs) d2 (b :: bs ++ [d3] ++ B3)
          (fun z hz => hs2 z (by rwa [hs2c])) hd2
        have ha4 := halt_d_cons d2 b (bs ++ [d3] ++ B3) hd2 hb
        have ha5 := halt_split (b :: bs) d3 B3 (fun z hz => hs3 z (by rwa [hs3c])) hd3
        simp only [List.append_assoc, List.cons_append, List.nil_append,
          List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at ha1 ha2 ha3 ha4 ha5 halt
        omega

end Papers.arxiv_2401_13359
