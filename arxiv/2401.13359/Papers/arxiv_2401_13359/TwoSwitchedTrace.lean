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

public import Papers.arxiv_2401_13359.TwoSwitchedDefs
import Mathlib.Data.List.GetD

/-!
# Dynamic Remainder Path-Tracing Properties for 2-Switched RRP

Proves that every `β`-demand flow-path is purely dynamic and establishes the structural properties
of the maximal simple paths `twoSwitchedPathFrom` traced from `{x^+, x^-, y^+, y^-}`.

## Main results

* `Papers.arxiv_2401_13359.twoSwitched_trace_props`: bundled path-tracing invariants for
  `claim_2switchedRRP2`.
-/

public section

namespace Papers.arxiv_2401_13359

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PaperLib.Complexity

/-- Step 1 of `twoSwitched_trace_props`: dynamic degree `≤ 2`, chain-edge saturation, and
all-dynamic `β`-demand flow-paths. -/
private theorem twoSwitched_trace_beta_all_dyn {H : PolyGraphFamily} {σ : WithTop ℕ}
    {x : MinBisectionInstance} (hvalid : isValid3RegEven x.graph = true)
    (hk : x.bound < 3 * x.graph.distinctVertices.length / 2)
    {N : Finset (ℕ × ℕ)} {φ : ℕ → ℕ → List AugmentedStep}
    (hN : (twoSwitchedReduction H x).network.IsConfiguration N)
    (hφ : ∀ d ∈ (twoSwitchedReduction H x).demands,
      FlowPath.IsValid (twoSwitchedReduction H x).network N d.u d.v (φ d.u d.v) ∧
      FlowPath.SatisfiesBounds σ ⊤ ⊤ (φ d.u d.v))
    (hcost : totalWorkloadCost (twoSwitchedReduction H x) φ ≤ (twoSwitchedReduction H x).kappa) :
    let n := x.graph.distinctVertices.length
    let L := 3 * n * n
    let G := singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2
    let nH := (H.firstGraphGe (n + 6 * n * n + 2)).vertices.length
    (∀ v < nH, ∀ a b c : ℕ, a ≠ b → b ≠ c → a ≠ c →
      G.HasDynamicLink N v a → G.HasDynamicLink N v b → G.HasDynamicLink N v c → False) ∧
    (∀ a b, G.HasDynamicLink N a b → G.HasDynamicLink N b a) ∧
    (∀ j < L, G.HasDynamicLink N (twoSwitchedX n j) (twoSwitchedX n (j + 1))) ∧
    (∀ j < L, G.HasDynamicLink N (twoSwitchedY n j) (twoSwitchedY n (j + 1))) ∧
    (∀ j, 0 < j → j < L → ∀ w, G.HasDynamicLink N (twoSwitchedX n j) w →
      w = twoSwitchedX n (j - 1) ∨ w = twoSwitchedX n (j + 1)) ∧
    (∀ j, 0 < j → j < L → ∀ w, G.HasDynamicLink N (twoSwitchedY n j) w →
      w = twoSwitchedY n (j - 1) ∨ w = twoSwitchedY n (j + 1)) ∧
    (∀ d ∈ twoSwitchedEBeta n, ∀ s ∈ φ d.u d.v, s.isDynamic = true) := by
  dsimp only
  set n := x.graph.distinctVertices.length
  set L := 3 * n * n
  set halfL := L / 2
  have hnot_bad : (!isValid3RegEven x.graph) = false := by simp [hvalid]
  have hnot_empty : x.graph.vertices.isEmpty = false := by
    have hn2 : 2 ≤ n := by
      simp only [isValid3RegEven_eq, Bool.and_eq_true,
        decide_eq_true_eq] at hvalid; exact hvalid.1.2
    cases hv : x.graph.vertices with
    | nil =>
      have : x.graph.distinctVertices = [] := by unfold Graph.distinctVertices; rw [hv]; rfl
      simp [n, this] at hn2
    | cons _ _ => rfl
  have hk_not : ¬ (3 * n / 2 ≤ x.bound) := by omega
  have hred : twoSwitchedReduction H x =
      ⟨singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2,
       1 / (6 * (n : ℚ) ^ 2),
       twoSwitchedEAlpha n ++ twoSwitchedEBeta n ++ twoSwitchedEOne x.graph,
       24 * (n : ℚ) ^ 6 + (3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2) +
         ((x.bound : ℚ) / 2 + 1 / 8 - 1 / (4 * (n : ℚ)) + (x.bound : ℚ) / (3 * (n : ℚ) ^ 2))⟩ := by
    simp [twoSwitchedReduction_eq, hnot_empty, hnot_bad, hk_not, n]
  obtain ⟨hEα_dyn, hEα_cost⟩ := claim_2switchedRRP1 hvalid hk hφ hcost
  rw [hred] at hN hφ hcost hEα_dyn hEα_cost
  set G := singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2
  set μ : ℚ := 1 / (6 * (n : ℚ) ^ 2)
  have hn2 : 2 ≤ n := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, decide_eq_true_eq] at hvalid; exact hvalid.1.2
  have hnev : n % 2 = 0 := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, beq_iff_eq] at hvalid; exact hvalid.2
  have hL_ev : L = 2 * halfL := by
    obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    dsimp [L, halfL]; rw [hm, show 3 * (2 * m) * (2 * m) = 2 * (6 * m * m) by ring,
      Nat.mul_div_right _ (by omega)]
  have h2L : 2 * L = 6 * n * n := by dsimp [L]; ring
  have hL_pos : 0 < L := by dsimp [L]; nlinarith
  have hGH_len : (H.firstGraphGe (n + 6 * n * n + 2)).vertices.length ≥ n + 6 * n * n + 2 := by
    rw [PolyGraphFamily.firstGraphGe_eq, H.vertices_eq, List.length_range]
    exact (H.firstIndexGe_spec _).1
  -- Dynamic degree of every vertex in `G` under `N` is at most 2
  have hdyn_deg2 : ∀ v < (H.firstGraphGe (n + 6 * n * n + 2)).vertices.length,
      ∀ a b c, a ≠ b → b ≠ c → a ≠ c →
      G.HasDynamicLink N v a → G.HasDynamicLink N v b → G.HasDynamicLink N v c → False := by
    intro v hv a b c hab hbc hac ⟨q1, hq1, hc1⟩ ⟨q2, hq2, hc2⟩ ⟨q3, hq3, hc3⟩
    have hcard := G.card_incident_dynamic_le hN v
    rw [singleSwitchHybrid_extPortDegree _ 2 v hv] at hcard
    -- Show `q1, q2, q3` are pairwise distinct (otherwise one pair connects `v` to two distinct
    -- nodes, impossible!)
    have hqne : ∀ (qA qB : ℕ × ℕ) (xA xB : ℕ), xA ≠ xB →
        (((G.switchLinks.getD qA.1 (0, 0)).1 = v ∧ (G.switchLinks.getD qA.2 (0, 0)).1 = xA) ∨
         ((G.switchLinks.getD qA.1 (0, 0)).1 = xA ∧ (G.switchLinks.getD qA.2 (0, 0)).1 = v)) →
        (((G.switchLinks.getD qB.1 (0, 0)).1 = v ∧ (G.switchLinks.getD qB.2 (0, 0)).1 = xB) ∨
         ((G.switchLinks.getD qB.1 (0, 0)).1 = xB ∧ (G.switchLinks.getD qB.2 (0, 0)).1 = v)) →
        qA ≠ qB := by
      intro qA qB xA xB hne hA hB hEq; subst hEq
      rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hB with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hne (h2.symm.trans h4)
      · exact hne (h2.symm.trans (h4.trans (h1.symm.trans h3)))
      · exact hne (h1.symm.trans (h3.trans (h2.symm.trans h4)))
      · exact hne (h1.symm.trans h3)
    have h12 := hqne q1 q2 a b hab hc1 hc2
    have h23 := hqne q2 q3 b c hbc hc2 hc3
    have h13 := hqne q1 q3 a c hac hc1 hc3
    have hsub : ({q1, q2, q3} : Finset (ℕ × ℕ)) ⊆
        N.filter (fun p => (G.switchLinks.getD p.1 (0, 0)).1 = v ∨
          (G.switchLinks.getD p.2 (0, 0)).1 = v) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rw [Finset.mem_filter]
      rcases hq with rfl | rfl | rfl
      · refine ⟨hq1, ?_⟩
        rcases hc1 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
      · refine ⟨hq2, ?_⟩
        rcases hc2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
      · refine ⟨hq3, ?_⟩
        rcases hc3 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton] at this
    omega
  have hdyn_symm : ∀ a b, G.HasDynamicLink N a b → G.HasDynamicLink N b a := by
    rintro a b ⟨q, hq, h1 | h2⟩
    · exact ⟨q, hq, Or.inr h1⟩
    · exact ⟨q, hq, Or.inl h2⟩
  -- Every interior x-chain node `x_i` (`0 < j < L`) has its 2 dynamic links saturated by `E_α`!
  have hx_chain : ∀ j < L, G.HasDynamicLink N (twoSwitchedX n j) (twoSwitchedX n (j + 1)) := by
    intro j hj
    by_cases hlt : j < halfL
    · have hmem : ⟨twoSwitchedX n (halfL - (halfL - 1 - j)),
          twoSwitchedX n (halfL - (halfL - 1 - j) -
            1), 24 * (n : ℚ) ^ 6⟩ ∈ twoSwitchedEAlpha n := by
        simp only [twoSwitchedEAlpha_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false]
        exact ⟨halfL - 1 - j, by omega, Or.inr (Or.inr (Or.inl rfl))⟩
      have hd := hEα_dyn _ hmem
      have h1 : halfL - (halfL - 1 - j) = j + 1 := by omega
      have h2 : halfL - (halfL - 1 - j) - 1 = j := by omega
      rw [h2, h1] at hd; exact hdyn_symm _ _ hd
    · have hmem : ⟨twoSwitchedX n (halfL + (j - halfL)),
          twoSwitchedX n (halfL + (j - halfL) + 1), 24 * (n : ℚ) ^ 6⟩ ∈ twoSwitchedEAlpha n := by
        simp only [twoSwitchedEAlpha_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false]
        exact ⟨j - halfL, by omega, Or.inl rfl⟩
      have hd := hEα_dyn _ hmem
      have h1 : halfL + (j - halfL) = j := by omega
      rw [h1] at hd; exact hd
  have hy_chain : ∀ j < L, G.HasDynamicLink N (twoSwitchedY n j) (twoSwitchedY n (j + 1)) := by
    intro j hj
    by_cases hlt : j < halfL
    · have hmem : ⟨twoSwitchedY n (halfL - (halfL - 1 - j)),
          twoSwitchedY n (halfL - (halfL - 1 - j) -
            1), 24 * (n : ℚ) ^ 6⟩ ∈ twoSwitchedEAlpha n := by
        simp only [twoSwitchedEAlpha_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false]
        exact ⟨halfL - 1 - j, by omega, Or.inr (Or.inr (Or.inr rfl))⟩
      have hd := hEα_dyn _ hmem
      have h1 : halfL - (halfL - 1 - j) = j + 1 := by omega
      have h2 : halfL - (halfL - 1 - j) - 1 = j := by omega
      rw [h2, h1] at hd; exact hdyn_symm _ _ hd
    · have hmem : ⟨twoSwitchedY n (halfL + (j - halfL)),
          twoSwitchedY n (halfL + (j - halfL) + 1), 24 * (n : ℚ) ^ 6⟩ ∈ twoSwitchedEAlpha n := by
        simp only [twoSwitchedEAlpha_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false]
        exact ⟨j - halfL, by omega, Or.inr (Or.inl rfl)⟩
      have hd := hEα_dyn _ hmem
      have h1 : halfL + (j - halfL) = j := by omega
      rw [h1] at hd; exact hd
  -- Interior chain nodes have NO dynamic neighbors outside the chain!
  have hx_int_only : ∀ j, 0 < j → j < L → ∀ w, G.HasDynamicLink N (twoSwitchedX n j) w →
      w = twoSwitchedX n (j - 1) ∨ w = twoSwitchedX n (j + 1) := by
    intro j hj1 hj2 w hw
    by_contra h
    push Not at h
    have hlt : twoSwitchedX n j < (H.firstGraphGe (n + 6 * n * n + 2)).vertices.length := by
      simp only [twoSwitchedX_eq]; omega
    exact hdyn_deg2 _ hlt _ _ w (by simp only [twoSwitchedX_eq]; omega) h.2.symm h.1.symm
      (hdyn_symm _ _ (by simpa [show j - 1 + 1 = j by omega] using hx_chain (j - 1) (by omega)))
      (hx_chain j hj2) hw
  have hy_int_only : ∀ j, 0 < j → j < L → ∀ w, G.HasDynamicLink N (twoSwitchedY n j) w →
      w = twoSwitchedY n (j - 1) ∨ w = twoSwitchedY n (j + 1) := by
    intro j hj1 hj2 w hw
    by_contra h
    push Not at h
    have hlt : twoSwitchedY n j < (H.firstGraphGe (n + 6 * n * n + 2)).vertices.length := by
      simp only [twoSwitchedY_eq]; omega
    exact hdyn_deg2 _ hlt _ _ w (by simp only [twoSwitchedY_eq]; omega) h.2.symm h.1.symm
      (hdyn_symm _ _ (by simpa [show j - 1 + 1 = j by omega] using hy_chain (j - 1) (by omega)))
      (hy_chain j hj2) hw
  -- Any all-dynamic walk from `x_0` to `u < n` has length `≥ halfL + 1`!
  have hβ_dyn_len : ∀ (start : ℕ),
      (start = twoSwitchedX n halfL ∨ start = twoSwitchedY n halfL) →
      ∀ u < n, ∀ p : List AugmentedStep, FlowPath.IsValid G N start u p →
      (∀ s ∈ p, s.isDynamic = true) → halfL + 1 ≤ p.length := by
    intro start hst u hu p hp hall
    have hdist : ∀ (j : ℕ) (p : List AugmentedStep), j ≤ L →
        (∀ s ∈ p, s.isDynamic = true) →
        (FlowPath.IsValid G N (twoSwitchedX n j) u p → min j (L - j) + 1 ≤ p.length) ∧
        (FlowPath.IsValid G N (twoSwitchedY n j) u p → min j (L - j) + 1 ≤ p.length) := by
      intro j p
      induction p generalizing j with
      | nil =>
        intro _ _
        refine ⟨fun hv => ?_, fun hv => ?_⟩ <;>
          simp only [FlowPath.isValid_nil, twoSwitchedX_eq,
            twoSwitchedY_eq] at hv <;> omega
      | cons s rest ih =>
        intro hj hall'
        have hs := hall' s List.mem_cons_self
        have hrest := fun z hz => hall' z (List.mem_cons_of_mem _ hz)
        refine ⟨fun hv => ?_, fun hv => ?_⟩
        · simp only [FlowPath.isValid_cons, hs, ↓reduceIte] at hv
          by_cases h0 : j = 0 ∨ j = L
          · rcases h0 with rfl | rfl <;> simp
          · have hj1 : 0 < j := by omega
            have hj2 : j < L := by omega
            rcases hx_int_only j hj1 hj2 s.next hv.1 with hs_eq | hs_eq
            · rw [hs_eq] at hv
              have := (ih (j - 1) (by omega) hrest).1 hv.2; simp only [List.length_cons]; omega
            · rw [hs_eq] at hv
              have := (ih (j + 1) (by omega) hrest).1 hv.2; simp only [List.length_cons]; omega
        · simp only [FlowPath.isValid_cons, hs, ↓reduceIte] at hv
          by_cases h0 : j = 0 ∨ j = L
          · rcases h0 with rfl | rfl <;> simp
          · have hj1 : 0 < j := by omega
            have hj2 : j < L := by omega
            rcases hy_int_only j hj1 hj2 s.next hv.1 with hs_eq | hs_eq
            · rw [hs_eq] at hv
              have := (ih (j - 1) (by omega) hrest).2 hv.2; simp only [List.length_cons]; omega
            · rw [hs_eq] at hv
              have := (ih (j + 1) (by omega) hrest).2 hv.2; simp only [List.length_cons]; omega
    rcases hst with rfl | rfl
    · have := (hdist halfL p (by omega) hall).1 hp; omega
    · have := (hdist halfL p (by omega) hall).2 hp; omega
  -- Lower bound on ANY `β`-demand flow-path:
  -- purely dynamic → cost `≥ μ * β * (halfL + 1) = 3 n^3 / 2 + n`;
  -- contains a static link → cost `≥ β = 6 n^3`!
  have hβ_one_lb : ∀ d ∈ twoSwitchedEBeta n,
      (3 * (n : ℚ) ^ 3 / 2 + (n : ℚ)) ≤ d.amount * FlowPath.weight G μ d.u (φ d.u d.v) ∧
      ((∃ s ∈ φ d.u d.v, s.isDynamic = false) →
        6 * (n : ℚ) ^ 3 ≤ d.amount * FlowPath.weight G μ d.u (φ d.u d.v)) := by
    intro d hd
    have hmem : d ∈ twoSwitchedEAlpha n ++ twoSwitchedEBeta n ++ twoSwitchedEOne x.graph :=
      List.mem_append_left _ (List.mem_append_right _ hd)
    have hval := (hφ d hmem).1
    simp only [twoSwitchedEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hd
    obtain ⟨u, hu, rfl | rfl⟩ := hd
    all_goals
      have hstat_ge1 : ∀ cur q, FlowPath.IsValid G N cur u q →
          (∀ s ∈ q, s.isDynamic = true) ∨ 1 ≤ FlowPath.weight G μ cur q := by
        intro cur q hq
        induction q generalizing cur with
        | nil => left; intro _ h; cases h
        | cons s rest ih =>
          cases hs : s.isDynamic <;> simp only [FlowPath.isValid_cons,
            FlowPath.weight_cons, hs,
            Bool.false_eq_true, ↓reduceIte] at hq ⊢
          · right
            obtain ⟨⟨_, e, he, hab, rfl⟩, hr⟩ := hq
            have h1 : (G.staticLinkWeight? cur s.next).getD 0 = 1 := by
              simp only [HybridNetwork.staticLinkWeight?_eq]
              have hsome : (G.staticLinks.find? fun e =>
                  (e.u == cur && e.v == s.next) || (e.u == s.next && e.v == cur)).isSome =
                  true := List.find?_isSome.mpr ⟨e, he, by simp [hab]⟩
              obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hsome
              have hst : e'.weight = 1 := by
                obtain ⟨_, _, rfl⟩ :=
                  List.mem_map.mp (ts_mem_of_mem_eraseDupsBy (List.mem_of_find?_eq_some he')); rfl
              rw [he', Option.map_some, hst]; rfl
            rw [h1]
            have hnn : 0 ≤ FlowPath.weight G μ s.next rest := by
              set cur' := s.next
              have hcur' : FlowPath.IsValid G N cur' u rest := hr
              clear_value cur'; clear h1 hr ih hab he
              induction rest generalizing cur' with
              | nil => simp
              | cons y ys ihy =>
                cases hy : y.isDynamic <;> simp only [FlowPath.isValid_cons,
                  FlowPath.weight_cons, hy,
                  Bool.false_eq_true, ↓reduceIte] at hcur' ⊢
                · obtain ⟨⟨_, e', he', hab', rfl⟩, hr'⟩ := hcur'
                  have h1' : (G.staticLinkWeight? cur' y.next).getD 0 = 1 := by
                    simp only [HybridNetwork.staticLinkWeight?_eq]
                    have hsome' : (G.staticLinks.find? fun e =>
                        (e.u == cur' && e.v == y.next) || (e.u == y.next && e.v == cur')).isSome =
                        true := List.find?_isSome.mpr ⟨e', he', by simp [hab']⟩
                    obtain ⟨e'', he''⟩ := Option.isSome_iff_exists.mp hsome'
                    have hst' : e''.weight = 1 := by
                      obtain ⟨_, _, rfl⟩ :=
                        List.mem_map.mp (ts_mem_of_mem_eraseDupsBy (List.mem_of_find?_eq_some
                          he'')); rfl
                    rw [he'', Option.map_some, hst']; rfl
                  rw [h1']; exact add_nonneg zero_le_one (ihy y.next hr')
                · exact add_nonneg (by positivity) (ihy y.next hcur'.2)
            linarith
          · rcases ih s.next hq.2 with hall | hge
            · left; intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hs
              · exact hall x hx'
            · right
              have : 0 < μ := by positivity
              linarith
      refine ⟨?_, fun ⟨s, hs, hsf⟩ => ?_⟩
      · rcases hstat_ge1 _ _ hval with hall | hge
        · rw [weight_allDynamic hall]
          have hlen := hβ_dyn_len _
            (by first | exact Or.inl rfl | exact Or.inr rfl) u hu _ hval hall
          have hlen_q := (Nat.cast_le (α := ℚ)).mpr hlen
          push_cast at hlen_q
          have hhalf_q : (halfL : ℚ) = 3 * (n : ℚ) ^ 2 / 2 := by
            have : (2 : ℚ) * (halfL : ℚ) = 3 * (n : ℚ) ^ 2 := by
              have h2h : 2 * halfL = 3 * n ^ 2 := by
                rw [show 3 * n ^ 2 = 3 * n * n by ring]; exact hL_ev.symm
              exact_mod_cast h2h
            linarith
          have hcalc : (6 * (n : ℚ) ^ 3) * (((halfL : ℚ) + 1) * μ) =
            3 * (n : ℚ) ^ 3 / 2 + (n : ℚ) := by
            rw [hhalf_q]; dsimp [μ]; field_simp
          have hμ_nn : 0 ≤ μ := by positivity
          have hmul1 : ((halfL : ℚ) + 1) * μ ≤ ((φ _ u).length : ℚ) * μ :=
            mul_le_mul_of_nonneg_right hlen_q hμ_nn
          have hmul2 := mul_le_mul_of_nonneg_left hmul1
            (by positivity : (0 : ℚ) ≤ 6 * (n : ℚ) ^ 3)
          linarith
        · have hn_ge2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn2
          have hmul := mul_le_mul_of_nonneg_left hge
            (by positivity : (0 : ℚ) ≤ 6 * (n : ℚ) ^ 3)
          have hncube : (n : ℚ) ≤ (n : ℚ) ^ 3 := by nlinarith
          linarith
      · rcases hstat_ge1 _ _ hval with hall | hge
        · exact absurd (hall s hs) (by rw [hsf]; decide)
        · have hmul := mul_le_mul_of_nonneg_left hge
            (by positivity : (0 : ℚ) ≤ 6 * (n : ℚ) ^ 3)
          linarith
  -- Step 1 of Claim 2: every `β`-demand flow-path is purely dynamic!
  have hEβ_len : (twoSwitchedEBeta n).length = 2 * n := by
    simp only [twoSwitchedEBeta_eq, List.length_flatMap]
    have hmap : ((List.range n).map fun _ => 2) = List.replicate n 2 := by simp [List.map_const']
    simp only [List.length_cons, List.length_nil] at *
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
  have hβ_all_dyn : ∀ d ∈ twoSwitchedEBeta n, ∀ s ∈ φ d.u d.v, s.isDynamic = true := by
    intro d0 hd0 s hs
    cases hsd : s.isDynamic
    · exfalso
      obtain ⟨L1, L2, hL_eq⟩ := List.append_of_mem hd0
      have hsum_const : ∀ (L : List Demand) (f : Demand → ℚ) (c : ℚ), (∀ d ∈ L, c ≤ f d) →
          (L.length : ℚ) * c ≤ (L.map f).sum := by
        intro L f c h
        induction L with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have := h a List.mem_cons_self; have :=
            ih fun d hd => h d (List.mem_cons_of_mem _ hd); linarith
      have hβ_cost_lb : ((2 * n - 1 : ℕ) : ℚ) * (3 * (n : ℚ) ^ 3 / 2 + (n : ℚ)) + 6 * (n : ℚ) ^ 3 ≤
          ((twoSwitchedEBeta n).map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum :=
            by
        rw [hL_eq, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        have hs1 :=
          hsum_const L1 _ _ (fun d hd => (hβ_one_lb d (hL_eq ▸ List.mem_append_left _ hd)).1)
        have hs2 :=
          hsum_const L2 _ _ (fun d hd =>
            (hβ_one_lb d (hL_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hd))).1)
        have hs0 := (hβ_one_lb d0 hd0).2 ⟨s, hs, hsd⟩
        have hlen : L1.length + L2.length = 2 * n - 1 := by
          have := congrArg List.length hL_eq
          simp only [List.length_append, List.length_cons] at this; omega
        have hcast : (L1.length : ℚ) + (L2.length : ℚ) = ((2 * n - 1 : ℕ) : ℚ) := by
          exact_mod_cast hlen
        have hmul : ((L1.length : ℚ) + (L2.length : ℚ)) * (3 * (n : ℚ) ^ 3 / 2 + (n : ℚ)) =
            ((2 * n - 1 : ℕ) : ℚ) * (3 * (n : ℚ) ^ 3 / 2 + (n : ℚ)) := by rw [hcast]
        linarith
      -- Nonnegativity of `E_1` cost
      have hE1_nn : 0 ≤ ((twoSwitchedEOne x.graph).map fun d =>
          d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum := by
        refine List.sum_nonneg fun q hq => ?_
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq
        have hmem : d ∈ twoSwitchedEAlpha n ++ twoSwitchedEBeta n ++ twoSwitchedEOne x.graph :=
          List.mem_append_right _ hd
        have hval := (hφ d hmem).1
        have hnn : ∀ cur p, FlowPath.IsValid G N cur d.v p → 0 ≤ FlowPath.weight G μ cur p := by
          intro cur p hp
          induction p generalizing cur with
          | nil => simp
          | cons y ys ih =>
            cases hy : y.isDynamic <;> simp only [FlowPath.isValid_cons,
              FlowPath.weight_cons, hy,
              Bool.false_eq_true, ↓reduceIte] at hp ⊢
            · obtain ⟨⟨_, e, he, hab, rfl⟩, hr⟩ := hp
              have h1 : (G.staticLinkWeight? cur y.next).getD 0 = 1 := by
                simp only [HybridNetwork.staticLinkWeight?_eq]
                have hsome : (G.staticLinks.find? fun e =>
                    (e.u == cur && e.v == y.next) || (e.u == y.next && e.v == cur)).isSome =
                    true := List.find?_isSome.mpr ⟨e, he, by simp [hab]⟩
                obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hsome
                have hst : e'.weight = 1 := by
                  obtain ⟨_, _, rfl⟩ :=
                    List.mem_map.mp (ts_mem_of_mem_eraseDupsBy (List.mem_of_find?_eq_some he'));
                    rfl
                rw [he', Option.map_some, hst]; rfl
              rw [h1]; exact add_nonneg zero_le_one (ih y.next hr)
            · exact add_nonneg (by positivity) (ih y.next hp.2)
        have hd1 : d.amount = 1 := by
          simp only [twoSwitchedEOne_eq, List.mem_flatMap, List.mem_map] at hd
          obtain ⟨_, _, _, _, rfl⟩ := hd; rfl
        rw [hd1, one_mul]; exact hnn _ _ hval
      simp only [totalWorkloadCost_eq] at hcost
      rw [List.map_append, List.sum_append, List.map_append, List.sum_append, hEα_cost] at hcost
      have hcast2 : ((2 * n - 1 : ℕ) : ℚ) = 2 * (n : ℚ) - 1 := by
        have h1 : (2 * n - 1 : ℕ) + 1 = 2 * n := by omega
        have h2 : ((2 * n - 1 : ℕ) : ℚ) + 1 = 2 * (n : ℚ) := by exact_mod_cast h1
        linarith
      rw [hcast2] at hβ_cost_lb
      have hk_le : (x.bound : ℚ) ≤ 3 * (n : ℚ) / 2 := by
        have : 2 * x.bound ≤ 3 * n := by omega
        have hq : (2 : ℚ) * (x.bound : ℚ) ≤ 3 * (n : ℚ) := by exact_mod_cast this
        linarith
      have hn_ge2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn2
      have h1 : (x.bound : ℚ) / (3 * (n : ℚ) ^ 2) ≤ 1 / (2 * (n : ℚ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have h2 : 1 / (2 * (n : ℚ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have h3 : (x.bound : ℚ) / 2 + 1 / 8 - 1 / (4 * (n : ℚ)) +
        (x.bound : ℚ) / (3 * (n : ℚ) ^ 2) < (n : ℚ) := by
        have : 0 < 1 / (4 * (n : ℚ)) := by positivity
        linarith
      nlinarith
    · rfl
  exact ⟨hdyn_deg2, hdyn_symm, hx_chain, hy_chain, hx_int_only, hy_int_only, hβ_all_dyn⟩

/-- Bundled dynamic-degree, `β`-all-dynamic, and `twoSwitchedPathFrom` invariants used in
`claim_2switchedRRP2`. -/
theorem twoSwitched_trace_props {H : PolyGraphFamily} {σ : WithTop ℕ} {x : MinBisectionInstance}
    (hvalid : isValid3RegEven x.graph = true)
    (hk : x.bound < 3 * x.graph.distinctVertices.length / 2)
    {N : Finset (ℕ × ℕ)} {φ : ℕ → ℕ → List AugmentedStep}
    (hN : (twoSwitchedReduction H x).network.IsConfiguration N)
    (hφ : ∀ d ∈ (twoSwitchedReduction H x).demands,
      FlowPath.IsValid (twoSwitchedReduction H x).network N d.u d.v (φ d.u d.v) ∧
      FlowPath.SatisfiesBounds σ ⊤ ⊤ (φ d.u d.v))
    (hcost : totalWorkloadCost (twoSwitchedReduction H x) φ ≤ (twoSwitchedReduction H x).kappa) :
    let n := x.graph.distinctVertices.length
    let L := 3 * n * n
    let G := singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2
    let nH := (H.firstGraphGe (n + 6 * n * n + 2)).vertices.length
    let Nrem := twoSwitchedNrem G N n
    let pathFrom := twoSwitchedPathFrom G N n nH
    (∀ v < nH, ∀ a b c : ℕ, a ≠ b → b ≠ c → a ≠ c →
      G.HasDynamicLink N v a → G.HasDynamicLink N v b → G.HasDynamicLink N v c → False) ∧
    (∀ d ∈ twoSwitchedEBeta n, ∀ s ∈ φ d.u d.v, s.isDynamic = true) ∧
    (∀ a b, Nrem a b → Nrem b a) ∧
    (∀ a b, Nrem a b → a < nH ∧ b < nH) ∧
    (∀ a b, Nrem a b → ¬ (∃ j, 0 < j ∧ j < L ∧ (a = twoSwitchedX n j ∨ a = twoSwitchedY n j))) ∧
    (∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
      ∀ a b, Nrem s a → Nrem s b → a = b) ∧
    (∀ f prev cur, (twoSwitchedTraceNrem G N n nH f prev cur).head? = some cur) ∧
    (∀ f prev cur, ∀ i < (twoSwitchedTraceNrem G N n nH f prev cur).length - 1,
      Nrem ((twoSwitchedTraceNrem G N n nH f prev cur).getD i 0)
        ((twoSwitchedTraceNrem G N n nH f prev cur).getD (i + 1) 0)) ∧
    (∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
      (pathFrom s).Nodup) ∧
    (∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
      ∀ a b, a ∈ pathFrom s → Nrem a b → b ∈ pathFrom s) ∧
    (∀ u < n, u ∈ pathFrom (twoSwitchedX n L) ∨ u ∈ pathFrom (twoSwitchedX n 0) ∨
      u ∈ pathFrom (twoSwitchedY n L) ∨ u ∈ pathFrom (twoSwitchedY n 0)) ∧
    (twoSwitchedY n L ∈ pathFrom (twoSwitchedX n L) ∨
      twoSwitchedY n 0 ∈ pathFrom (twoSwitchedX n L) ∨
      twoSwitchedY n L ∈ pathFrom (twoSwitchedX n 0) ∨
      twoSwitchedY n 0 ∈ pathFrom (twoSwitchedX n 0)) ∧
    (∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
      ∀ t ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
        t ∈ pathFrom s → ∀ z, z ∈ pathFrom s ↔ z ∈ pathFrom t) ∧
    (∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
      ∀ t ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
        t ∉ pathFrom s → ∀ z, z ∈ pathFrom s → z ∉ pathFrom t) ∧
    (∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
      ∀ t ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
        s ≠ t → t ∈ pathFrom s → (pathFrom s).getLast? = some t) ∧
    (∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
      ∀ z ∈ pathFrom s, z ∉ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L,
        twoSwitchedY n 0] → z < n ∨ n + 6 * n * n + 2 ≤ z) ∧
    (twoSwitchedX n 0 ∉ pathFrom (twoSwitchedX n L)) ∧
    (twoSwitchedY n 0 ∉ pathFrom (twoSwitchedY n L)) := by
  dsimp only
  obtain ⟨hdyn_deg2, hdyn_symm, hx_chain, hy_chain, hx_int_only, hy_int_only, hβ_all_dyn⟩ :=
    twoSwitched_trace_beta_all_dyn hvalid hk hN hφ hcost
  set n := x.graph.distinctVertices.length
  set L := 3 * n * n
  set halfL := L / 2
  have hnot_bad : (!isValid3RegEven x.graph) = false := by simp [hvalid]
  have hnot_empty : x.graph.vertices.isEmpty = false := by
    have hn2 : 2 ≤ n := by
      simp only [isValid3RegEven_eq, Bool.and_eq_true,
        decide_eq_true_eq] at hvalid; exact hvalid.1.2
    cases hv : x.graph.vertices with
    | nil =>
      have : x.graph.distinctVertices = [] := by unfold Graph.distinctVertices; rw [hv]; rfl
      simp [n, this] at hn2
    | cons _ _ => rfl
  have hk_not : ¬ (3 * n / 2 ≤ x.bound) := by omega
  have hred : twoSwitchedReduction H x =
      ⟨singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2,
       1 / (6 * (n : ℚ) ^ 2),
       twoSwitchedEAlpha n ++ twoSwitchedEBeta n ++ twoSwitchedEOne x.graph,
       24 * (n : ℚ) ^ 6 + (3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2) +
         ((x.bound : ℚ) / 2 + 1 / 8 - 1 / (4 * (n : ℚ)) + (x.bound : ℚ) / (3 * (n : ℚ) ^ 2))⟩ := by
    simp [twoSwitchedReduction_eq, hnot_empty, hnot_bad, hk_not, n]
  rw [hred] at hN hφ
  set G := singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2
  have hn2 : 2 ≤ n := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, decide_eq_true_eq] at hvalid; exact hvalid.1.2
  have hnev : n % 2 = 0 := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, beq_iff_eq] at hvalid; exact hvalid.2
  have hL_ev : L = 2 * halfL := by
    obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    dsimp [L, halfL]; rw [hm, show 3 * (2 * m) * (2 * m) = 2 * (6 * m * m) by ring,
      Nat.mul_div_right _ (by omega)]
  have h2L : 2 * L = 6 * n * n := by dsimp [L]; ring
  have hL_pos : 0 < L := by dsimp [L]; nlinarith
  have hGH_len : (H.firstGraphGe (n + 6 * n * n + 2)).vertices.length ≥ n + 6 * n * n + 2 := by
    rw [PolyGraphFamily.firstGraphGe_eq, H.vertices_eq, List.length_range]
    exact (H.firstIndexGe_spec _).1
  -- Step 2 of Claim 2: trace maximal simple paths in `Nrem` (`N` minus chain-edges) from `{x^+,
  -- x^-, y^+, y^-}`!
  set nH := (H.firstGraphGe (n + 6 * n * n + 2)).vertices.length
  let isChainEdge (a b : ℕ) : Prop := twoSwitchedIsChainEdge n a b
  let Nrem (a b : ℕ) : Prop := twoSwitchedNrem G N n a b
  have hNrem_symm : ∀ a b, Nrem a b → Nrem b a := fun a b ⟨hd, hne, hnc⟩ =>
    ⟨hdyn_symm a b hd, hne.symm, fun ⟨j, hj, hc⟩ => hnc ⟨j, hj, by tauto⟩⟩
  have hNrem_lt : ∀ a b, Nrem a b → a < nH ∧ b < nH := fun a b ⟨⟨q, hq, hcases⟩, _, _⟩ => by
    have hlt := hN.1 q hq
    have hsw : ∀ i < G.switchLinks.length, (G.switchLinks.getD i (0, 0)).1 < nH := fun i hi => by
      have hm : G.switchLinks.getD i (0, 0) ∈ G.switchLinks := ts_getD_mem_of_lt hi
      simp only [G, singleSwitchHybrid_eq] at hm ⊢
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hm
      obtain ⟨v, hv, _, _, heq⟩ := hm
      exact (congrArg Prod.fst heq) ▸ hv
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ hsw q.1 (lt_trans hlt.1 hlt.2.1), h2 ▸ hsw q.2 hlt.2.1⟩
    · exact ⟨h2 ▸ hsw q.2 hlt.2.1, h1 ▸ hsw q.1 (lt_trans hlt.1 hlt.2.1)⟩
  -- Interior chain nodes have 0 `Nrem`-neighbors; chain endpoints have `≤ 1` `Nrem`-neighbor!
  have hNrem_int : ∀ a b, Nrem a b →
      ¬ (∃ j, 0 < j ∧ j < L ∧ (a = twoSwitchedX n j ∨ a = twoSwitchedY n j)) := by
    rintro a b ⟨hd, _, hnc⟩ ⟨j, hj1, hj2, rfl | rfl⟩
    · rcases hx_int_only j hj1 hj2 b hd with rfl | rfl
      · exact hnc ⟨j - 1, by omega, Or.inr (Or.inl ⟨rfl, by rw [show j - 1 + 1 = j by omega]⟩)⟩
      · exact hnc ⟨j, hj2, Or.inl ⟨rfl, rfl⟩⟩
    · rcases hy_int_only j hj1 hj2 b hd with rfl | rfl
      · exact hnc ⟨j - 1, by omega,
          Or.inr (Or.inr (Or.inr ⟨rfl, by rw [show j - 1 + 1 = j by omega]⟩))⟩
      · exact hnc ⟨j, hj2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have hNrem_end_deg1 : ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L,
    twoSwitchedY n 0],
      ∀ a b, Nrem s a → Nrem s b → a = b := by
    intro s hs a b ha hb
    by_contra hne
    have hs_lt : s < nH := (hNrem_lt s a ha).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · have hch : G.HasDynamicLink N (twoSwitchedX n L) (twoSwitchedX n (L - 1)) :=
        hdyn_symm _ _ (by simpa [show L - 1 + 1 = L by omega] using hx_chain (L - 1) (by omega))
      have ha_ne : a ≠ twoSwitchedX n (L - 1) := fun h =>
        ha.2.2 ⟨L - 1, by omega, Or.inr (Or.inl ⟨h, by rw [show L - 1 + 1 = L by omega]⟩)⟩
      have hb_ne : b ≠ twoSwitchedX n (L - 1) := fun h =>
        hb.2.2 ⟨L - 1, by omega, Or.inr (Or.inl ⟨h, by rw [show L - 1 + 1 = L by omega]⟩)⟩
      exact hdyn_deg2 _ hs_lt _ _ _ ha_ne.symm hne hb_ne.symm hch ha.1 hb.1
    · have hch : G.HasDynamicLink N (twoSwitchedX n 0) (twoSwitchedX n 1) := hx_chain 0 (by omega)
      have ha_ne : a ≠ twoSwitchedX n 1 := fun h => ha.2.2 ⟨0, by omega, Or.inl ⟨rfl, h⟩⟩
      have hb_ne : b ≠ twoSwitchedX n 1 := fun h => hb.2.2 ⟨0, by omega, Or.inl ⟨rfl, h⟩⟩
      exact hdyn_deg2 _ hs_lt _ _ _ ha_ne.symm hne hb_ne.symm hch ha.1 hb.1
    · have hch : G.HasDynamicLink N (twoSwitchedY n L) (twoSwitchedY n (L - 1)) :=
        hdyn_symm _ _ (by simpa [show L - 1 + 1 = L by omega] using hy_chain (L - 1) (by omega))
      have ha_ne : a ≠ twoSwitchedY n (L - 1) := fun h =>
        ha.2.2 ⟨L - 1, by omega,
          Or.inr (Or.inr (Or.inr ⟨h, by rw [show L - 1 + 1 = L by omega]⟩))⟩
      have hb_ne : b ≠ twoSwitchedY n (L - 1) := fun h =>
        hb.2.2 ⟨L - 1, by omega,
          Or.inr (Or.inr (Or.inr ⟨h, by rw [show L - 1 + 1 = L by omega]⟩))⟩
      exact hdyn_deg2 _ hs_lt _ _ _ ha_ne.symm hne hb_ne.symm hch ha.1 hb.1
    · have hch : G.HasDynamicLink N (twoSwitchedY n 0) (twoSwitchedY n 1) := hy_chain 0 (by omega)
      have ha_ne : a ≠ twoSwitchedY n 1 :=
        fun h => ha.2.2 ⟨0, by omega, Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))⟩
      have hb_ne : b ≠ twoSwitchedY n 1 :=
        fun h => hb.2.2 ⟨0, by omega, Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))⟩
      exact hdyn_deg2 _ hs_lt _ _ _ ha_ne.symm hne hb_ne.symm hch ha.1 hb.1
  -- Trace maximal simple `Nrem`-path from a degree-≤1 start `s`!
  let traceNrem : ℕ → ℕ → ℕ → List ℕ := twoSwitchedTraceNrem G N n nH
  let pathFrom (s : ℕ) : List ℕ := twoSwitchedPathFrom G N n nH s
  have htrace_head : ∀ f prev cur, (traceNrem f prev cur).head? = some cur := fun f prev cur => by
    cases f <;> simp [traceNrem, twoSwitchedTraceNrem_eq,
      twoSwitchedTraceNrem_go_zero, twoSwitchedTraceNrem_go_succ]
    split_ifs <;> rfl
  have htrace_adj : ∀ f prev cur, ∀ i < (traceNrem f prev cur).length - 1,
      Nrem ((traceNrem f prev cur).getD i 0) ((traceNrem f prev cur).getD (i + 1) 0) := by
    intro f
    induction f with
    | zero => intro _ _ i hi; simp [traceNrem, twoSwitchedTraceNrem_eq,
      twoSwitchedTraceNrem_go_zero] at hi
    | succ f ih =>
      intro prev cur i hi
      simp only [traceNrem, twoSwitchedTraceNrem_eq, twoSwitchedTraceNrem_go_succ] at hi ⊢
      split_ifs at hi ⊢ with h
      · cases i with
        | zero =>
          have hhd := htrace_head f cur h.choose
          simp only [traceNrem, twoSwitchedTraceNrem_eq] at hhd ⊢
          cases htr : twoSwitchedTraceNrem.go G N n nH f cur h.choose with
          | nil => rw [htr] at hhd; cases hhd
          | cons a as =>
            rw [htr] at hhd; obtain ⟨rfl⟩ := Option.some.inj hhd
            simpa using h.choose_spec.2.1
        | succ i' =>
          have := ih cur h.choose i' (by
            simp only [traceNrem,
              twoSwitchedTraceNrem_eq]; simp only [List.length_cons] at hi; omega)
          simpa [traceNrem, twoSwitchedTraceNrem_eq] using this
      · simp at hi
  have htrace_no_back : ∀ f prev cur, ∀ i < (traceNrem f prev cur).length - 2,
      (traceNrem f prev cur).getD i 0 ≠ (traceNrem f prev cur).getD (i + 2) 0 := by
    intro f
    induction f with
    | zero => intro _ _ i hi; simp [traceNrem, twoSwitchedTraceNrem_eq,
      twoSwitchedTraceNrem_go_zero] at hi
    | succ f ih =>
      intro prev cur i hi
      simp only [traceNrem, twoSwitchedTraceNrem_eq, twoSwitchedTraceNrem_go_succ] at hi ⊢
      split_ifs at hi ⊢ with h
      · cases i with
        | zero =>
          cases f with
          | zero => simp [twoSwitchedTraceNrem_go_zero] at hi
          | succ f' =>
            simp only [twoSwitchedTraceNrem_go_succ] at hi ⊢
            split_ifs at hi ⊢ with h2
            · have hhd := htrace_head f' h.choose h2.choose
              simp only [traceNrem, twoSwitchedTraceNrem_eq] at hhd
              cases htr : twoSwitchedTraceNrem.go G N n nH f' h.choose h2.choose with
              | nil => rw [htr] at hhd; cases hhd
              | cons a as =>
                rw [htr] at hhd; obtain ⟨rfl⟩ := Option.some.inj hhd
                simpa using h2.choose_spec.2.2.symm
            · simp at hi
        | succ i' =>
          have := ih cur h.choose i' (by
            simp only [traceNrem,
              twoSwitchedTraceNrem_eq]; simp only [List.length_cons] at hi; omega)
          simpa [traceNrem, twoSwitchedTraceNrem_eq] using this
      · simp at hi
  -- Every `pathFrom s` (`s ∈ {x^+, x^-, y^+, y^-}`) is `Nodup` and stops at a vertex with NO other
  -- `Nrem`-neighbor!
  have hpath_nd : ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
      (pathFrom s).Nodup := by
    intro s hs
    by_contra hnot
    rw [List.nodup_iff_injective_getElem] at hnot
    have hex : ∃ j, ∃ hj : j < (pathFrom s).length, ∃ i, ∃ hi : i < j,
        (pathFrom s)[i]'(lt_trans hi hj) = (pathFrom s)[j]'hj := by
      simp only [Function.Injective, not_forall] at hnot
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, hne⟩ := hnot
      have hne' : a ≠ b := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
      · exact ⟨b, hb, a, hlt, hab⟩
      · exact ⟨a, ha, b, hgt, hab.symm⟩
    set j := Nat.find hex
    have hj_spec := Nat.find_spec hex
    obtain ⟨hj_lt, i, hij, heq⟩ := hj_spec
    have hj_min : ∀ (j' : ℕ) (hj' : j' < j) (i' : ℕ) (hi' : i' < j'),
        (pathFrom s)[i']'(lt_trans hi' (lt_trans hj' hj_lt)) ≠
        (pathFrom s)[j']'(lt_trans hj' hj_lt) :=
      fun j' hj' i' hi' h => Nat.find_min hex hj' ⟨lt_trans hj' hj_lt, i', hi', h⟩
    have hge2 : i + 2 ≤ j := by
      by_contra hlt; push Not at hlt
      have hij1 : j = i + 1 := by omega
      have hadj := htrace_adj nH s s i (by change i < (pathFrom s).length - 1; omega)
      change Nrem ((pathFrom s).getD i 0) ((pathFrom s).getD (i + 1) 0) at hadj
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hadj
      exact hadj.2.1 (by convert heq using 2; exact hij1.symm)
    have hge3 : i + 3 ≤ j := by
      by_contra hlt; push Not at hlt
      have hij2 : j = i + 2 := by omega
      have hnb := htrace_no_back nH s s i (by change i < (pathFrom s).length - 2; omega)
      change (pathFrom s).getD i 0 ≠ (pathFrom s).getD (i + 2) 0 at hnb
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hnb
      exact hnb (by convert heq using 2; exact hij2.symm)
    cases i with
    | zero =>
      have hd1 := htrace_adj nH s s 0 (by change 0 < (pathFrom s).length - 1; omega)
      have hd2 := hNrem_symm _ _ (htrace_adj nH s s (j - 1)
        (by change j - 1 < (pathFrom s).length - 1; omega))
      change Nrem ((pathFrom s).getD 0 0) ((pathFrom s).getD 1 0) at hd1
      change Nrem ((pathFrom s).getD (j - 1 + 1) 0) ((pathFrom s).getD (j - 1) 0) at hd2
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hd1
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hd2
      have h0s : (pathFrom s)[0]'(by omega) = s := by
        have := htrace_head nH s s
        change (pathFrom s).head? = some s at this
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this
      rw [h0s] at hd1
      simp only [show j - 1 + 1 = j by omega] at hd2
      rw [← heq, h0s] at hd2
      have h1_ne : (pathFrom s)[1]'(by omega) ≠ (pathFrom s)[j - 1]'(by omega) :=
        hj_min (j - 1) (by omega) 1 (by omega)
      exact h1_ne (hNrem_end_deg1 s hs _ _ hd1 hd2)
    | succ i' =>
      have hd1 := hNrem_symm _ _ (htrace_adj nH s s i'
        (by change i' < (pathFrom s).length - 1; omega))
      have hd2 := htrace_adj nH s s (i' + 1)
        (by change i' + 1 < (pathFrom s).length - 1; omega)
      have hd3 := hNrem_symm _ _ (htrace_adj nH s s (j - 1)
        (by change j - 1 < (pathFrom s).length - 1; omega))
      change Nrem ((pathFrom s).getD (i' + 1) 0) ((pathFrom s).getD i' 0) at hd1
      change Nrem ((pathFrom s).getD (i' + 1) 0) ((pathFrom s).getD (i' + 1 + 1) 0) at hd2
      change Nrem ((pathFrom s).getD (j - 1 + 1) 0) ((pathFrom s).getD (j - 1) 0) at hd3
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hd1
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hd2
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hd3
      simp only [show j - 1 + 1 = j by omega] at hd3
      rw [← heq] at hd3
      have hlt_v : (pathFrom s)[i' + 1]'(by omega) < nH := (hNrem_lt _ _ hd1).1
      exact hdyn_deg2 _ hlt_v _ _ _
        (hj_min (i' + 2) (by omega) i' (by omega))
        (hj_min (j - 1) (by omega) (i' + 2) (by omega))
        (hj_min (j - 1) (by omega) i' (by omega)) hd1.1 hd2.1 hd3.1
  -- Any `Nrem`-walk starting at `s ∈ {x^+, x^-, y^+, y^-}` stays inside `pathFrom s`!
  have hpath_closed : ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L,
    twoSwitchedY n 0],
      ∀ z ∈ pathFrom s, ∀ w, Nrem z w → w ∈ pathFrom s := by
    intro s hs z hz w hzw
    have hlen_le : (pathFrom s).length ≤ nH := by
      rw [← List.toFinset_card_of_nodup (hpath_nd s hs)]
      calc (pathFrom s).toFinset.card ≤ (Finset.range nH).card := Finset.card_le_card fun v hv => by
            rw [List.mem_toFinset] at hv
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
            by_cases hlen1 : (pathFrom s).length = 1
            · have hi0 : i = 0 := by omega
              subst hi0
              have h0s : (pathFrom s)[0]'hi = s := by
                have := htrace_head nH s s
                change (pathFrom s).head? = some s at this
                rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at this
                exact Option.some.inj this
              rw [h0s]; refine Finset.mem_range.mpr ?_
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl | rfl | rfl <;>
                simp only [twoSwitchedX_eq, twoSwitchedY_eq] <;> omega
            · by_cases hi0 : i = 0
              · subst hi0
                have h0 := htrace_adj nH s s 0 (by change 0 < (pathFrom s).length - 1; omega)
                change Nrem ((pathFrom s).getD 0 0) ((pathFrom s).getD 1 0) at h0
                rw [List.getD_eq_getElem _ _ hi] at h0
                exact Finset.mem_range.mpr (hNrem_lt _ _ h0).1
              · have h0 := htrace_adj nH s s (i - 1)
                  (by change i - 1 < (pathFrom s).length - 1; omega)
                change Nrem ((pathFrom s).getD (i - 1) 0) ((pathFrom s).getD (i - 1 + 1) 0) at h0
                rw [List.getD_eq_getElem _ _ (by omega : i - 1 + 1 < _)] at h0
                simpa [show i - 1 + 1 = i by omega] using Finset.mem_range.mpr (hNrem_lt _ _ h0).2
        _ = nH := Finset.card_range nH
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    have h0s : ∀ h0 : 0 < (pathFrom s).length, (pathFrom s)[0]'h0 = s := fun h0 => by
      have := htrace_head nH s s
      change (pathFrom s).head? = some s at this
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] at this
      exact Option.some.inj this
    by_cases hi0 : i = 0
    · subst hi0
      rw [h0s hi] at hzw
      by_cases hlen1 : (pathFrom s).length = 1
      · exfalso
        have hnH_pos : 1 ≤ nH := by omega
        obtain ⟨nH', hnH'⟩ : ∃ nH', nH = nH' + 1 := ⟨nH - 1, by omega⟩
        have hlen1' : (twoSwitchedTraceNrem G N n nH (nH' + 1) s s).length = 1 := by
          rw [← hnH']; exact hlen1
        simp only [twoSwitchedTraceNrem_eq, twoSwitchedTraceNrem_go_succ] at hlen1'
        split_ifs at hlen1' with h
        · have hhd := htrace_head nH' s h.choose
          simp only [traceNrem, twoSwitchedTraceNrem_eq] at hhd
          simp only [List.length_cons] at hlen1'
          have hnil : twoSwitchedTraceNrem.go G N n nH nH' s h.choose = [] :=
            List.eq_nil_of_length_eq_zero (by omega)
          rw [hnil] at hhd; cases hhd
        · exact h ⟨w, (hNrem_lt s w hzw).2, hzw, hzw.2.1.symm⟩
      · have h1 := htrace_adj nH s s 0 (by change 0 < (pathFrom s).length - 1; omega)
        change Nrem ((pathFrom s).getD 0 0) ((pathFrom s).getD 1 0) at h1
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega), h0s hi] at h1
        have hw_eq := hNrem_end_deg1 s hs _ _ hzw h1
        rw [hw_eq]; exact List.getElem_mem (by omega)
    · by_cases hilast : i + 1 < (pathFrom s).length
      · have him1 : i - 1 < (pathFrom s).length :=
          Nat.lt_trans (Nat.sub_lt (by omega) (by omega)) hi
        have hd1 := hNrem_symm _ _ (htrace_adj nH s s (i - 1)
          (by change i - 1 < (pathFrom s).length - 1; omega))
        have hd2 := htrace_adj nH s s i (by change i < (pathFrom s).length - 1; omega)
        change Nrem ((pathFrom s).getD (i - 1 + 1) 0) ((pathFrom s).getD (i - 1) 0) at hd1
        change Nrem ((pathFrom s).getD i 0) ((pathFrom s).getD (i + 1) 0) at hd2
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ him1] at hd1
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hilast] at hd2
        simp only [show i - 1 + 1 = i by omega] at hd1
        by_cases hw1 : w = (pathFrom s)[i - 1]'him1
        · rw [hw1]; exact List.getElem_mem him1
        · by_cases hw2 : w = (pathFrom s)[i + 1]'hilast
          · rw [hw2]; exact List.getElem_mem hilast
          · exfalso
            have h12 : (pathFrom s)[i - 1]'him1 ≠ (pathFrom s)[i + 1]'hilast :=
              fun hc => by
              have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (hpath_nd s hs))
                (a₁ := ⟨i - 1, him1⟩) (a₂ := ⟨i + 1, hilast⟩) hc)
              dsimp only at this; omega
            exact hdyn_deg2 _ (hNrem_lt _ _ hzw).1 _ _ w h12 (Ne.symm hw2)
              (Ne.symm hw1) hd1.1 hd2.1 hzw.1
      · -- `i = (pathFrom s).length - 1 ≥ 1`!
        have hlen2 : 2 ≤ (pathFrom s).length := by omega
        have hi_eq : i = (pathFrom s).length - 1 := by omega
        have hlast_only : ∀ f prev cur, (traceNrem f prev cur).length ≤ f →
            2 ≤ (traceNrem f prev cur).length →
            ∀ v, Nrem ((traceNrem f prev cur).getD ((traceNrem f prev cur).length - 1) 0) v →
              v = (traceNrem f prev cur).getD ((traceNrem f prev cur).length - 2) 0 := by
          intro f
          induction f with
          | zero => intro _ _ h; simp [traceNrem, twoSwitchedTraceNrem_eq,
            twoSwitchedTraceNrem_go_zero] at h
          | succ f ih =>
            intro prev cur hlen hge2 v hv
            simp only [traceNrem, twoSwitchedTraceNrem_eq,
              twoSwitchedTraceNrem_go_succ] at hlen hge2 hv ⊢
            split_ifs at hlen hge2 hv ⊢ with h
            · set sub := twoSwitchedTraceNrem.go G N n nH f cur h.choose
              have hsub_len : sub.length ≤ f := by simp at hlen; omega
              cases hsub_eq : sub.length with
              | zero =>
                have hhd := htrace_head f cur h.choose
                change sub.head? = some h.choose at hhd
                cases hsc : sub with
                | nil => rw [hsc] at hhd; cases hhd
                | cons _ _ => rw [hsc] at hsub_eq; simp at hsub_eq
              | succ m =>
                cases m with
                | zero =>
                  have hsub_1 : sub = [h.choose] := by
                    have hhd := htrace_head f cur h.choose
                    change sub.head? = some h.choose at hhd
                    cases hsub_c : sub with
                    | nil => rw [hsub_c] at hsub_eq; simp at hsub_eq
                    | cons a as =>
                      rw [hsub_c] at hsub_eq hhd; obtain ⟨rfl⟩ := Option.some.inj hhd
                      have has_nil : as = [] :=
                        List.eq_nil_of_length_eq_zero
                          (by simp only [List.length_cons] at hsub_eq; omega)
                      rw [has_nil]
                  have hlast : (cur :: sub).getD ((cur :: sub).length - 1) 0 = h.choose := by
                    simp [hsub_1]
                  have hprev : (cur :: sub).getD ((cur :: sub).length - 2) 0 = cur := by
                    simp [hsub_1]
                  change Nrem ((cur :: sub).getD ((cur :: sub).length - 1) 0) v at hv
                  change v = (cur :: sub).getD ((cur :: sub).length - 2) 0
                  rw [hlast] at hv; rw [hprev]
                  cases f with
                  | zero => omega
                  | succ f' =>
                    simp only [sub, twoSwitchedTraceNrem_go_succ] at hsub_1
                    split_ifs at hsub_1 with h2
                    · simp only [List.cons.injEq, true_and] at hsub_1
                      have hhd2 := htrace_head f' h.choose h2.choose
                      change (twoSwitchedTraceNrem.go G N n nH f' h.choose h2.choose).head? =
                        some h2.choose at hhd2
                      rw [hsub_1] at hhd2; cases hhd2
                    · push Not at h2; exact h2 v (hNrem_lt _ _ hv).2 hv
                | succ m' =>
                  have hlast : (cur :: sub).getD ((cur :: sub).length - 1) 0 =
                    sub.getD (sub.length - 1) 0 := by simp [hsub_eq]
                  have hprev : (cur :: sub).getD ((cur :: sub).length - 2) 0 =
                    sub.getD (sub.length - 2) 0 := by simp [hsub_eq]
                  change Nrem ((cur :: sub).getD ((cur :: sub).length - 1) 0) v at hv
                  change v = (cur :: sub).getD ((cur :: sub).length - 2) 0
                  rw [hlast] at hv; rw [hprev]
                  have hge2_sub : 2 ≤ sub.length := by omega
                  exact ih cur h.choose hsub_len hge2_sub v hv
            · simp at hge2
        have hres := hlast_only nH s s hlen_le hlen2 w (by
          change Nrem ((pathFrom s).getD ((pathFrom s).length - 1) 0) w
          have hlast_eq : (pathFrom s).getD ((pathFrom s).length - 1) 0 = (pathFrom s)[i]'hi := by
            rw [List.getD_eq_getElem _ _ (by omega)]; congr 1; exact hi_eq.symm
          rw [hlast_eq]; exact hzw)
        change w = (pathFrom s).getD ((pathFrom s).length - 2) 0 at hres
        rw [List.getD_eq_getElem _ _ (by omega)] at hres
        rw [hres]; exact List.getElem_mem _
  -- Every `u < n` lies in `pathFrom x^+ ∪ pathFrom x^- ∪ pathFrom y^+ ∪ pathFrom y^-`!
  -- And `x_0` reaches `y_0` in `N` (via `u = 0`), so `x^+` and `x^-` cannot be closed off from
  -- `{y^+, y^-}`!
  have hV_in_paths : ∀ u < n, u ∈ pathFrom (twoSwitchedX n L) ∨ u ∈ pathFrom (twoSwitchedX n 0) ∨
      u ∈ pathFrom (twoSwitchedY n L) ∨ u ∈ pathFrom (twoSwitchedY n 0) := by
    intro u hu
    -- `φ (x_0) u` is an all-dynamic walk from `x_0` to `u < n`!
    have hmem : ⟨twoSwitchedX n halfL, u, 6 * (n : ℚ) ^ 3⟩ ∈ twoSwitchedEBeta n := by
      simp only [twoSwitchedEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      exact ⟨u, hu, Or.inl rfl⟩
    have hval := (hφ _ (List.mem_append_left _ (List.mem_append_right _ hmem))).1
    have hall := hβ_all_dyn _ hmem
    -- Any all-dynamic walk starting in `S_comp := V_c ∪ ⋃_{s ∈ ends} pathFrom s` stays in `S_comp`!
    let Scomp (z : ℕ) : Prop :=
      (∃ j ≤ L, z = twoSwitchedX n j ∨ z = twoSwitchedY n j) ∨
      z ∈ pathFrom (twoSwitchedX n L) ∨ z ∈ pathFrom (twoSwitchedX n 0) ∨
      z ∈ pathFrom (twoSwitchedY n L) ∨ z ∈ pathFrom (twoSwitchedY n 0)
    have hS_closed : ∀ a b, G.HasDynamicLink N a b → Scomp a → Scomp b := by
      intro a b hab ha
      by_cases heq : a = b
      · exact heq ▸ ha
      by_cases hch : isChainEdge a b
      · obtain ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hch
        · exact Or.inl ⟨j + 1, by omega, Or.inl rfl⟩
        · exact Or.inl ⟨j, by omega, Or.inl rfl⟩
        · exact Or.inl ⟨j + 1, by omega, Or.inr rfl⟩
        · exact Or.inl ⟨j, by omega, Or.inr rfl⟩
      · have hnr : Nrem a b := ⟨hab, heq, hch⟩
        rcases ha with ⟨j, hj, rfl | rfl⟩ | h | h | h | h
        · by_cases h0 : j = 0
          · subst h0; right; right; left
            have h0m : twoSwitchedX n 0 ∈ pathFrom (twoSwitchedX n 0) := by
              have := htrace_head nH (twoSwitchedX n 0) (twoSwitchedX n 0)
              exact List.mem_of_head? this
            exact hpath_closed _ (by simp) _ h0m _ hnr
          · by_cases hL : j = L
            · subst hL; right; left
              exact hpath_closed _ (by simp) _ (List.mem_of_head? (htrace_head nH _ _)) _ hnr
            · exact absurd hnr (fun hc => hNrem_int _ _ hc ⟨j, by omega, by omega, Or.inl rfl⟩)
        · by_cases h0 : j = 0
          · subst h0; right; right; right; right
            exact hpath_closed _ (by simp) _ (List.mem_of_head? (htrace_head nH _ _)) _ hnr
          · by_cases hL : j = L
            · subst hL; right; right; right; left
              exact hpath_closed _ (by simp) _ (List.mem_of_head? (htrace_head nH _ _)) _ hnr
            · exact absurd hnr (fun hc => hNrem_int _ _ hc ⟨j, by omega, by omega, Or.inr rfl⟩)
        · exact Or.inr (Or.inl (hpath_closed _ (by simp) _ h _ hnr))
        · exact Or.inr (Or.inr (Or.inl (hpath_closed _ (by simp) _ h _ hnr)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hpath_closed _ (by simp) _ h _ hnr))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (hpath_closed _ (by simp) _ h _ hnr))))
    have hwalk_S : ∀ cur (w : List AugmentedStep), FlowPath.IsValid G N cur u w →
        (∀ s ∈ w, s.isDynamic = true) → Scomp cur → Scomp u := by
      intro cur w
      induction w generalizing cur with
      | nil => intro hw _ h; simp only [FlowPath.isValid_nil] at hw; exact hw ▸ h
      | cons s rs ih =>
        intro hw hd hcur
        have hs := hd s List.mem_cons_self
        simp only [FlowPath.isValid_cons, hs, ↓reduceIte] at hw
        exact ih s.next hw.2 (fun z hz => hd z (List.mem_cons_of_mem _ hz))
          (hS_closed cur s.next hw.1 hcur)
    have hSu := hwalk_S _ _ hval hall (Or.inl ⟨halfL, by omega, Or.inl rfl⟩)
    rcases hSu with ⟨j, hj, h | h⟩ | h
    · simp only [twoSwitchedX_eq] at h; omega
    · simp only [twoSwitchedY_eq] at h; omega
    · exact h
  -- Prove that BOTH `pathFrom (x^+)` and `pathFrom (x^-)` end in `{y^+, y^-}`!
  -- First: `x^+` and `x^-` CANNOT connect to each other (else `x`-component doesn't reach `y_0`)!
  have hxy_reach : twoSwitchedY n L ∈ pathFrom (twoSwitchedX n L) ∨
    twoSwitchedY n 0 ∈ pathFrom (twoSwitchedX n L) ∨
      twoSwitchedY n L ∈ pathFrom (twoSwitchedX n 0) ∨
        twoSwitchedY n 0 ∈ pathFrom (twoSwitchedX n 0) := by
    by_contra hnone; push Not at hnone
    -- If neither `pathFrom x^+` nor `pathFrom x^-` hits `{y^+, y^-}`, then `Xcomp := x_chain ∪
    -- pathFrom x^+ ∪ pathFrom x^-`
    -- is closed under `G.HasDynamicLink N` and disjoint from `y_chain`!
    let Xcomp (z : ℕ) : Prop :=
      (∃ j ≤ L, z = twoSwitchedX n j) ∨ z ∈ pathFrom (twoSwitchedX n L) ∨
        z ∈ pathFrom (twoSwitchedX n 0)
    have hX_closed : ∀ a b, G.HasDynamicLink N a b → Xcomp a → Xcomp b := by
      intro a b hab ha
      by_cases heq : a = b
      · exact heq ▸ ha
      by_cases hch : isChainEdge a b
      · obtain ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hch
        · exact Or.inl ⟨j + 1, by omega, rfl⟩
        · exact Or.inl ⟨j, by omega, rfl⟩
        · -- `a = y_j` cannot be in `Xcomp`:
          exfalso
          rcases ha with ⟨j', hj', h⟩ | h | h
          · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h; omega
          · -- `y_j ∈ pathFrom x^+` with `0 ≤ j < L`: if `j = 0` contradicts `hnone.2.1`;
            -- if `0 < j < L` contradicts `hNrem_int`!
            by_cases hj0 : j = 0
            · subst hj0; exact hnone.2.1 h
            · -- `y_j` (`0 < j < L`) is an interior chain node so it cannot be in
              -- `(pathFrom x^+).tail` (or head `x^+`)!
              obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp h
              cases i with
              | zero =>
                have h0s := htrace_head nH (twoSwitchedX n L) (twoSwitchedX n L)
                change (pathFrom (twoSwitchedX n L)).head? = some (twoSwitchedX n L) at h0s
                rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at h0s
                rw [Option.some.inj h0s] at hi_eq
                simp only [twoSwitchedX_eq, twoSwitchedY_eq] at hi_eq; omega
              | succ i' =>
                have hadj := htrace_adj nH (twoSwitchedX n L) (twoSwitchedX n L) i'
                  (by change i' < (pathFrom (twoSwitchedX n L)).length - 1; omega)
                change Nrem ((pathFrom (twoSwitchedX n L)).getD i' 0)
                  ((pathFrom (twoSwitchedX n L)).getD (i' + 1) 0) at hadj
                rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi, hi_eq] at hadj
                exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨j, by omega, hj, Or.inr rfl⟩
          · by_cases hj0 : j = 0
            · subst hj0; exact hnone.2.2.2 h
            · obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp h
              cases i with
              | zero =>
                have h0s := htrace_head nH (twoSwitchedX n 0) (twoSwitchedX n 0)
                change (pathFrom (twoSwitchedX n 0)).head? = some (twoSwitchedX n 0) at h0s
                rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at h0s
                rw [Option.some.inj h0s] at hi_eq
                simp only [twoSwitchedX_eq, twoSwitchedY_eq] at hi_eq; omega
              | succ i' =>
                have hadj := htrace_adj nH (twoSwitchedX n 0) (twoSwitchedX n 0) i'
                  (by change i' < (pathFrom (twoSwitchedX n 0)).length - 1; omega)
                change Nrem ((pathFrom (twoSwitchedX n 0)).getD i' 0)
                  ((pathFrom (twoSwitchedX n 0)).getD (i' + 1) 0) at hadj
                rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi, hi_eq] at hadj
                exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨j, by omega, hj, Or.inr rfl⟩
        · exfalso
          rcases ha with ⟨j', hj', h⟩ | h | h
          · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h; omega
          · by_cases hjL : j + 1 = L
            · rw [hjL] at h; exact hnone.1 h
            · obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp h
              cases i with
              | zero =>
                have h0s := htrace_head nH (twoSwitchedX n L) (twoSwitchedX n L)
                change (pathFrom (twoSwitchedX n L)).head? = some (twoSwitchedX n L) at h0s
                rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at h0s
                rw [Option.some.inj h0s] at hi_eq
                simp only [twoSwitchedX_eq, twoSwitchedY_eq] at hi_eq; omega
              | succ i' =>
                have hadj := htrace_adj nH (twoSwitchedX n L) (twoSwitchedX n L) i'
                  (by change i' < (pathFrom (twoSwitchedX n L)).length - 1; omega)
                change Nrem ((pathFrom (twoSwitchedX n L)).getD i' 0)
                  ((pathFrom (twoSwitchedX n L)).getD (i' + 1) 0) at hadj
                rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi, hi_eq] at hadj
                exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨j + 1, by omega, by omega, Or.inr rfl⟩
          · by_cases hjL : j + 1 = L
            · rw [hjL] at h; exact hnone.2.2.1 h
            · obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp h
              cases i with
              | zero =>
                have h0s := htrace_head nH (twoSwitchedX n 0) (twoSwitchedX n 0)
                change (pathFrom (twoSwitchedX n 0)).head? = some (twoSwitchedX n 0) at h0s
                rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at h0s
                rw [Option.some.inj h0s] at hi_eq
                simp only [twoSwitchedX_eq, twoSwitchedY_eq] at hi_eq; omega
              | succ i' =>
                have hadj := htrace_adj nH (twoSwitchedX n 0) (twoSwitchedX n 0) i'
                  (by change i' < (pathFrom (twoSwitchedX n 0)).length - 1; omega)
                change Nrem ((pathFrom (twoSwitchedX n 0)).getD i' 0)
                  ((pathFrom (twoSwitchedX n 0)).getD (i' + 1) 0) at hadj
                rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi, hi_eq] at hadj
                exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨j + 1, by omega, by omega, Or.inr rfl⟩
      · have hnr : Nrem a b := ⟨hab, heq, hch⟩
        rcases ha with ⟨j, hj, rfl⟩ | h | h
        · by_cases h0 : j = 0
          · subst h0; right; right
            exact hpath_closed _ (by simp) _ (List.mem_of_head? (htrace_head nH _ _)) _ hnr
          · by_cases hL : j = L
            · subst hL; right; left
              exact hpath_closed _ (by simp) _ (List.mem_of_head? (htrace_head nH _ _)) _ hnr
            · exact absurd hnr (fun hc => hNrem_int _ _ hc ⟨j, by omega, by omega, Or.inl rfl⟩)
        · exact Or.inr (Or.inl (hpath_closed _ (by simp) _ h _ hnr))
        · exact Or.inr (Or.inr (hpath_closed _ (by simp) _ h _ hnr))
    -- Apply to `φ (x_0) 0` and reversed `φ (y_0) 0`!
    have hm1 : ⟨twoSwitchedX n halfL, 0, 6 * (n : ℚ) ^ 3⟩ ∈ twoSwitchedEBeta n := by
      simp only [twoSwitchedEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      exact ⟨0, by omega, Or.inl rfl⟩
    have hm2 : ⟨twoSwitchedY n halfL, 0, 6 * (n : ℚ) ^ 3⟩ ∈ twoSwitchedEBeta n := by
      simp only [twoSwitchedEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      exact ⟨0, by omega, Or.inr rfl⟩
    have hwalk_X : ∀ cur target (w : List AugmentedStep), FlowPath.IsValid G N cur target w →
        (∀ s ∈ w, s.isDynamic = true) → Xcomp cur → Xcomp target := by
      intro cur target w; induction w generalizing cur with
      | nil => intro hw _ h; simp only [FlowPath.isValid_nil] at hw; exact hw ▸ h
      | cons s rs ih =>
        intro hw hd hcur; have hs := hd s List.mem_cons_self
        simp only [FlowPath.isValid_cons, hs, ↓reduceIte] at hw
        exact ih s.next hw.2 (fun z hz => hd z (List.mem_cons_of_mem _ hz))
          (hX_closed cur s.next hw.1 hcur)
    have hX0 : Xcomp 0 :=
      hwalk_X _ _ _ (hφ _ (List.mem_append_left _ (List.mem_append_right _ hm1))).1
      (hβ_all_dyn _ hm1) (Or.inl ⟨halfL, by omega, rfl⟩)
    -- Walk backwards along `φ (y_0) 0` from `0` to `y_0`!
    have hwalk_X_rev : ∀ cur (w : List AugmentedStep), FlowPath.IsValid G N cur 0 w →
        (∀ s ∈ w, s.isDynamic = true) → Xcomp 0 → Xcomp cur := by
      intro cur w; induction w generalizing cur with
      | nil => intro hw _ h; simp only [FlowPath.isValid_nil] at hw; exact hw.symm ▸ h
      | cons s rs ih =>
        intro hw hd h0; have hs := hd s List.mem_cons_self
        simp only [FlowPath.isValid_cons, hs, ↓reduceIte] at hw
        have hsn := ih s.next hw.2 (fun z hz => hd z (List.mem_cons_of_mem _ hz)) h0
        exact hX_closed s.next cur (hdyn_symm _ _ hw.1) hsn
    have hXy0 : Xcomp (twoSwitchedY n halfL) := hwalk_X_rev _ _
      (hφ _ (List.mem_append_left _ (List.mem_append_right _ hm2))).1 (hβ_all_dyn _ hm2) hX0
    rcases hXy0 with ⟨j, _, h⟩ | h | h
    · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h; omega
    · obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp h
      cases i with
      | zero =>
        have h0s := htrace_head nH (twoSwitchedX n L) (twoSwitchedX n L)
        change (pathFrom (twoSwitchedX n L)).head? = some (twoSwitchedX n L) at h0s
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at h0s
        rw [Option.some.inj h0s] at hi_eq; simp only [twoSwitchedX_eq,
          twoSwitchedY_eq] at hi_eq; omega
      | succ i' =>
        have hadj := htrace_adj nH (twoSwitchedX n L) (twoSwitchedX n L) i'
          (by change i' < (pathFrom (twoSwitchedX n L)).length - 1; omega)
        change Nrem ((pathFrom (twoSwitchedX n L)).getD i' 0)
          ((pathFrom (twoSwitchedX n L)).getD (i' + 1) 0) at hadj
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi, hi_eq] at hadj
        exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨halfL, by omega, by omega, Or.inr rfl⟩
    · obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp h
      cases i with
      | zero =>
        have h0s := htrace_head nH (twoSwitchedX n 0) (twoSwitchedX n 0)
        change (pathFrom (twoSwitchedX n 0)).head? = some (twoSwitchedX n 0) at h0s
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at h0s
        rw [Option.some.inj h0s] at hi_eq; simp only [twoSwitchedX_eq,
          twoSwitchedY_eq] at hi_eq; omega
      | succ i' =>
        have hadj := htrace_adj nH (twoSwitchedX n 0) (twoSwitchedX n 0) i'
          (by change i' < (pathFrom (twoSwitchedX n 0)).length - 1; omega)
        change Nrem ((pathFrom (twoSwitchedX n 0)).getD i' 0)
          ((pathFrom (twoSwitchedX n 0)).getD (i' + 1) 0) at hadj
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi, hi_eq] at hadj
        exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨halfL, by omega, by omega, Or.inr rfl⟩
  -- Helper: if `t ∈ pathFrom s` (with `s, t ∈ ends`, `s ≠ t`), then `t` is the LAST element of
  -- `pathFrom s`,
  -- AND `pathFrom t` and `pathFrom s` have the same elements!
  have hpath_same : ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
      ∀ t ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
      t ∈ pathFrom s → ∀ z, z ∈ pathFrom t ↔ z ∈ pathFrom s := by
    intro s hs t ht hts z
    have hrev : ∀ a ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
        ∀ b ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
        b ∈ pathFrom a → ∀ v ∈ pathFrom b, v ∈ pathFrom a := by
      intro a ha b hb hba v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      clear hv
      induction i with
      | zero =>
        have h0 := htrace_head nH b b
        change (pathFrom b).head? = some b at h0
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at h0
        rwa [Option.some.inj h0]
      | succ i' ih =>
        have hprev := ih (by omega)
        have hadj := htrace_adj nH b b i' (by change i' < (pathFrom b).length - 1; omega)
        change Nrem ((pathFrom b).getD i' 0) ((pathFrom b).getD (i' + 1) 0) at hadj
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi] at hadj
        exact hpath_closed a ha _ hprev _ hadj
    have hback : s ∈ pathFrom t := by
      obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hts
      have hcur : (pathFrom s)[i]'hi ∈ pathFrom t := by
        rw [hi_eq]; exact List.mem_of_head? (htrace_head nH t t)
      clear hi_eq
      induction i with
      | zero =>
        have h0 := htrace_head nH s s
        change (pathFrom s).head? = some s at h0
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at h0
        rwa [← Option.some.inj h0]
      | succ i' ih =>
        have hadj := hNrem_symm _ _ (htrace_adj nH s s i'
          (by change i' < (pathFrom s).length - 1; omega))
        change Nrem ((pathFrom s).getD (i' + 1) 0) ((pathFrom s).getD i' 0) at hadj
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega)] at hadj
        have hprev_in : (pathFrom s)[i']'(by omega) ∈ pathFrom t :=
          hpath_closed t ht _ hcur _ hadj
        exact ih (by omega) hprev_in
    exact ⟨hrev s hs t ht hts z, hrev t ht s hs hback z⟩
  -- Helper: if `t ∉ pathFrom s`, then `pathFrom s` and `pathFrom t` are disjoint!
  have hpath_disj : ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
      ∀ t ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
      t ∉ pathFrom s → ∀ z, z ∈ pathFrom s → z ∉ pathFrom t := by
    intro s hs t ht hnot z hzs hzt
    have hts : t ∈ pathFrom s := by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hzt
      clear hzt
      induction i with
      | zero =>
        have h0 := htrace_head nH t t
        change (pathFrom t).head? = some t at h0
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at h0
        rwa [← Option.some.inj h0]
      | succ i' ih =>
        have hadj := hNrem_symm _ _ (htrace_adj nH t t i'
          (by change i' < (pathFrom t).length - 1; omega))
        change Nrem ((pathFrom t).getD (i' + 1) 0) ((pathFrom t).getD i' 0) at hadj
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega)] at hadj
        exact ih (by omega) (hpath_closed s hs _ hzs _ hadj)
    exact hnot hts
  -- Helper: any `s, t ∈ ends` with `s ≠ t` and `t ∈ pathFrom s` has `t = (pathFrom s).getLast`!
  have hpath_last : ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
      ∀ t ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
      s ≠ t → t ∈ pathFrom s → (pathFrom s).getLast? = some t := by
    intro s hs t ht hne hts
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hts
    have hi0 : 0 < i := by
      by_contra h0; push Not at h0; have : i = 0 := by omega
      subst this
      have h0s := htrace_head nH s s
      change (pathFrom s).head? = some s at h0s
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at h0s
      exact hne ((Option.some.inj h0s).symm.trans hi_eq)
    have hilast : i = (pathFrom s).length - 1 := by
      by_contra hnot
      have hlt : i + 1 < (pathFrom s).length := by omega
      have him1 : i - 1 < (pathFrom s).length :=
        Nat.lt_trans (Nat.sub_lt (by omega) (by omega)) hi
      have hd1 := hNrem_symm _ _ (htrace_adj nH s s (i - 1)
        (by change i - 1 < (pathFrom s).length - 1; omega))
      have hd2 := htrace_adj nH s s i (by change i < (pathFrom s).length - 1; omega)
      change Nrem ((pathFrom s).getD (i - 1 + 1) 0) ((pathFrom s).getD (i - 1) 0) at hd1
      change Nrem ((pathFrom s).getD i 0) ((pathFrom s).getD (i + 1) 0) at hd2
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ him1] at hd1
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hlt] at hd2
      simp only [show i - 1 + 1 = i by omega] at hd1; rw [hi_eq] at hd1 hd2
      have h12 : (pathFrom s)[i - 1]'him1 ≠ (pathFrom s)[i + 1]'hlt := fun hc => by
        have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (hpath_nd s hs))
          (a₁ := ⟨i - 1, him1⟩) (a₂ := ⟨i + 1, hlt⟩) hc)
        dsimp only at this; omega
      exact h12 (hNrem_end_deg1 t ht _ _ hd1 hd2)
    rw [List.getLast?_eq_getElem?]; simp [hi, ← hilast, hi_eq]
  -- Helper: any vertex `z` strictly inside `pathFrom s` (not head, and not in `ends`) lies in `V ∪
  -- U`!
  have hpath_inner_VU : ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L,
    twoSwitchedY n 0],
      ∀ z ∈ pathFrom s, z ∉ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L,
        twoSwitchedY n 0] →
      z < n ∨ n + 6 * n * n + 2 ≤ z := by
    intro s hs z hz hnot
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    have hi0 : 0 < i := by
      by_contra h0; push Not at h0; have hi_z : i = 0 := by omega
      subst hi_z
      have h0s := htrace_head nH s s
      change (pathFrom s).head? = some s at h0s
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at h0s
      exact hnot ((Option.some.inj h0s).symm ▸ hs)
    have him1 : i - 1 < (pathFrom s).length :=
      Nat.lt_trans (Nat.sub_lt (by omega) (by omega)) hi
    have hadj := htrace_adj nH s s (i - 1) (by change i - 1 < (pathFrom s).length - 1; omega)
    change Nrem ((pathFrom s).getD (i - 1) 0) ((pathFrom s).getD (i - 1 + 1) 0) at hadj
    rw [List.getD_eq_getElem _ _ him1, List.getD_eq_getElem _ _ (by omega)] at hadj
    simp only [show i - 1 + 1 = i by omega] at hadj
    by_contra hbad
    have hlt : n ≤ (pathFrom s)[i]'hi ∧ (pathFrom s)[i]'hi < n + 6 * n * n + 2 := by omega
    by_cases hx : (pathFrom s)[i]'hi ≤ n + L
    · have hj : (pathFrom s)[i]'hi = twoSwitchedX n ((pathFrom s)[i]'hi - n) := by
        simp only [twoSwitchedX_eq]; omega
      set j := (pathFrom s)[i]'hi - n
      by_cases hj0 : j = 0
      · exact hnot (by simp [hj, hj0])
      · by_cases hjL : j = L
        · exact hnot (by simp [hj, hjL])
        · exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨j, by omega, by omega, Or.inl hj⟩
    · have hj : (pathFrom s)[i]'hi = twoSwitchedY n ((pathFrom s)[i]'hi - (n + L + 1)) := by
        simp only [twoSwitchedY_eq]; omega
      set j := (pathFrom s)[i]'hi - (n + L + 1)
      by_cases hj0 : j = 0
      · exact hnot (by simp [hj, hj0])
      · by_cases hjL : j = L
        · exact hnot (by simp [hj, hjL])
        · exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨j, by omega, by omega, Or.inr hj⟩
  have hxx_not : twoSwitchedX n 0 ∉ pathFrom (twoSwitchedX n L) := by
    intro hmem
    have hlast := hpath_last _ (by simp) _ (by simp) (by simp only [twoSwitchedX_eq]; omega) hmem
    have hnoty : ∀ y ∈ [twoSwitchedY n L, twoSwitchedY n 0], y ∉ pathFrom (twoSwitchedX n L) := by
      intro y hy hym
      have hly := hpath_last _ (by simp) y (by simp [List.mem_cons] at hy ⊢; tauto)
        (by simp only [List.mem_cons, List.not_mem_nil,
          or_false] at hy; rcases hy with rfl | rfl <;> simp only [twoSwitchedX_eq,
            twoSwitchedY_eq] <;>
            omega) hym
      rw [hlast] at hly; have hc := Option.some.inj hly
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> simp only [twoSwitchedX_eq, twoSwitchedY_eq] at hc <;> omega
    have hsame := hpath_same _ (by simp) _ (by simp) hmem
    rcases hxy_reach with h | h | h | h
    · exact hnoty _ (by simp) h
    · exact hnoty _ (by simp) h
    · exact hnoty _ (by simp) ((hsame _).mp h)
    · exact hnoty _ (by simp) ((hsame _).mp h)
  -- Symmetrically, `y^- ∉ pathFrom (y^+)`!
  have hyy_not : twoSwitchedY n 0 ∉ pathFrom (twoSwitchedY n L) := by
    intro hmem
    have hlast := hpath_last _ (by simp) _ (by simp) (by simp only [twoSwitchedY_eq]; omega) hmem
    have hnotx : ∀ x' ∈ [twoSwitchedX n L, twoSwitchedX n 0], x' ∉ pathFrom (twoSwitchedY n L) := by
      intro x' hx' hx'm
      have hlx := hpath_last _ (by simp) x' (by simp [List.mem_cons] at hx' ⊢; tauto)
        (by simp only [List.mem_cons, List.not_mem_nil,
          or_false] at hx'; rcases hx' with rfl | rfl <;> simp only [twoSwitchedX_eq,
            twoSwitchedY_eq] <;>
            omega) hx'm
      rw [hlast] at hlx; have hc := Option.some.inj hlx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl <;> simp only [twoSwitchedX_eq, twoSwitchedY_eq] at hc <;> omega
    have hsame := hpath_same _ (by simp) _ (by simp) hmem
    rcases hxy_reach with h | h | h | h
    · exact hnotx (twoSwitchedX n L) (by simp)
        ((hpath_same _ (by simp) _ (by simp) h _).mpr (List.mem_of_head? (htrace_head nH _ _)))
    · exact hnotx (twoSwitchedX n L) (by simp)
        ((hsame _).mp ((hpath_same _ (by simp) _ (by simp) h _).mpr
          (List.mem_of_head? (htrace_head nH _ _))))
    · exact hnotx (twoSwitchedX n 0) (by simp)
        ((hpath_same _ (by simp) _ (by simp) h _).mpr (List.mem_of_head? (htrace_head nH _ _)))
    · exact hnotx (twoSwitchedX n 0) (by simp)
        ((hsame _).mp ((hpath_same _ (by simp) _ (by simp) h _).mpr
          (List.mem_of_head? (htrace_head nH _ _))))
  exact ⟨hdyn_deg2, hβ_all_dyn, hNrem_symm, hNrem_lt, hNrem_int, hNrem_end_deg1, htrace_head,
    htrace_adj, hpath_nd, fun s hs a b ha hab => hpath_closed s hs a ha b hab, hV_in_paths,
    hxy_reach, fun s hs t ht hts z => (hpath_same s hs t ht hts z).symm, hpath_disj,
    hpath_last, hpath_inner_VU, hxx_not, hyy_not⟩

end Papers.arxiv_2401_13359
