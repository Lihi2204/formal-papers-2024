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

public import Papers.arxiv_2401_13359.TheoremSeven
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Data.List.GetD

/-!
# Tractability of Single-Switch `RRP(Δ_S = 1, σ = 0)` and Complete Graphs (Theorem 11, Corollary 1)

This module proves **Theorem 11** (`thm:sigma0_poly`) and **Corollary 1** (`cor:cliqueP`) of
Kutner and Stewart, *Reconfigurable routing in data center networks* (`arXiv:2401.13359`),
reducing both problems in polynomial time to Theorem 7 (`theorem_seven`).

## Main results

* `Papers.arxiv_2401_13359.theorem_sigma0_poly`: `RRPSigmaZeroOneSwitch ∈ P encRRPInstance`.
* `Papers.arxiv_2401_13359.corollary_cliqueP`: `RRPClique σ ∈ P encRRPInstance`.
-/

public section

namespace Papers.arxiv_2401_13359

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PaperLib.Complexity

attribute [local irreducible] encRRPInstance encHybridNetwork encDemand encStaticLink
  encNat encUnary encRat in
theorem theorem_sigma0_poly : RRPSigmaZeroOneSwitch ∈ P encRRPInstance := by
  obtain ⟨dec7, hdec7_pt, hdec7_iff⟩ := mem_P.mp theorem_seven
  -- Check `extPortDegree v ≤ 1` for all `v < numNodes` in polynomial time
  let deg1Bool (inst : RRPInstance) : Bool :=
    (List.range inst.network.numNodes).all fun v => decide (inst.network.extPortDegree v ≤ 1)
  have hdeg1_pt : ComputableInPolyTime deg1Bool encRRPInstance encBool := by
    simp only [deg1Bool, HybridNetwork.extPortDegree_eq]
    have hG := encRRPInstance_network_polyTime id'
    have hn := encHybridNetwork_numNodes_polyTime hG
    refine allWithInput (encA := encUnary) (range.comp' hn) ?_
    have hflt : ComputableInPolyTime
        (fun q : RRPInstance × ℕ => q.1.network.switchLinks.filter fun p => p.1 == q.2)
        (encPair encRRPInstance encUnary) (encList (encPair encNat encNat)) := by
      refine filterWithInput (encA := encPair encNat encNat)
        (encHybridNetwork_switchLinks_polyTime (hG.comp' (fst' id'))) ?_
      have hne : ComputableInPolyTime
          (fun s : (RRPInstance × ℕ) × (ℕ × ℕ) => decide (s.2.1 ≠ s.1.2))
          (encPair (encPair encRRPInstance encUnary) (encPair encNat encNat)) encBool :=
        decide_ne (fst' (snd' id')) (unary_to_binary.comp' (snd' (fst' id')))
      have hf : (fun s : (RRPInstance × ℕ) × (ℕ × ℕ) => !decide (s.2.1 ≠ s.1.2)) =
          (fun s : (RRPInstance × ℕ) × (ℕ × ℕ) => s.2.1 == s.1.2) :=
        funext fun s => by by_cases h : s.2.1 = s.1.2 <;> simp [h]
      exact hf ▸ (bool_not.comp' hne)
    exact unary_le' ((length_list (encPair encNat encNat)).comp' hflt) (const 1)
  refine mem_P.mpr ⟨fun inst => deg1Bool inst && dec7 inst,
    ComputableInPolyTime.bool_and' hdeg1_pt hdec7_pt, fun inst => ?_⟩
  rw [Bool.and_eq_true, ← hdec7_iff]
  constructor
  · rintro ⟨⟨hWF, N, hN, φ, hφ, hcost⟩, hsw1⟩
    have hdeg1 : deg1Bool inst = true := by
      simp only [deg1Bool, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      intro v hv; have := hWF.2.2.2.1 v hv; exact_mod_cast this
    refine ⟨hdeg1, ?_, hsw1⟩
    -- With `Δ_S = 1` and `σ = 0`, any valid path can be replaced by one with `dynamicCount ≤ 1`!
    have hshort1 : ∀ d ∈ inst.demands, ∃ p',
        FlowPath.IsValid inst.network N d.u d.v p' ∧
        FlowPath.SatisfiesBounds 0 1 ⊤ p' ∧
        FlowPath.weight inst.network inst.mu d.u p' ≤
          FlowPath.weight inst.network inst.mu d.u (φ d.u d.v) := by
      intro d hd
      obtain ⟨hval, hbd⟩ := hφ d hd
      have h0alt : FlowPath.alternations (φ d.u d.v) = 0 :=
        Nat.eq_zero_of_le_zero (by exact_mod_cast hbd.1)
      cases hp : φ d.u d.v with
      | nil => exact ⟨[], hp ▸ hval, ⟨by simp,
        by simp [FlowPath.dynamicCount_eq], le_top⟩, le_rfl⟩
      | cons s0 rest =>
        rw [hp] at hval h0alt
        cases hdyn : s0.isDynamic
        · -- All steps are static → `dynamicCount = 0 ≤ 1`!
          have hall_false : ∀ st ∈ s0 :: rest, st.isDynamic = false := by
            have haux : ∀ (x : AugmentedStep) (xs : List AugmentedStep),
                x.isDynamic = false → FlowPath.alternations (x :: xs) = 0 →
                ∀ st ∈ x :: xs, st.isDynamic = false := by
              intro x xs
              induction xs generalizing x with
              | nil => intro hx _ st hst; rw [List.mem_singleton] at hst; subst hst; exact hx
              | cons y ys ihy =>
                intro hx halt st hst
                simp only [FlowPath.alternations_cons_cons] at halt
                have hy : y.isDynamic = false := by
                  cases hy' : y.isDynamic
                  · rfl
                  · simp [hx, hy'] at halt
                rcases List.mem_cons.mp hst with rfl | hst'
                · exact hx
                · exact ihy y hy (by omega) st hst'
            exact haux s0 rest hdyn h0alt
          have hd0 : FlowPath.dynamicCount (s0 :: rest) = 0 := by
            simp only [FlowPath.dynamicCount_eq]
            rw [List.filter_eq_nil_iff.mpr (fun st hst => by simp [hall_false st hst])]
            rfl
          exact ⟨s0 :: rest, hval, ⟨by simp [h0alt], by simp [hd0], le_top⟩, le_rfl⟩
        · -- All steps are dynamic, and `Δ_S = 1` forces a single dynamic link `(d.u, d.v)`!
          -- By `hWF.2.2.2.1` and `card_incident_dynamic_le`, each node has at most 1 dynamic
          -- neighbor.
          -- Since `d.u ≠ d.v` and every dynamic step starts at `d.u`, the very first step goes to
          -- `d.v`!
          have hall_true : ∀ st ∈ s0 :: rest, st.isDynamic = true := by
            have haux : ∀ (x : AugmentedStep) (xs : List AugmentedStep),
                x.isDynamic = true → FlowPath.alternations (x :: xs) = 0 →
                ∀ st ∈ x :: xs, st.isDynamic = true := by
              intro x xs
              induction xs generalizing x with
              | nil => intro hx _ st hst; rw [List.mem_singleton] at hst; subst hst; exact hx
              | cons y ys ihy =>
                intro hx halt st hst
                simp only [FlowPath.alternations_cons_cons] at halt
                have hy : y.isDynamic = true := by
                  cases hy' : y.isDynamic
                  · simp [hx, hy'] at halt
                  · rfl
                rcases List.mem_cons.mp hst with rfl | hst'
                · exact hx
                · exact ihy y hy (by omega) st hst'
            exact haux s0 rest hdyn h0alt
          -- In a matching (degree ≤ 1), any dynamic walk from `a` to `b` with `a ≠ b` implies
          -- `HasDynamicLink a b`!
          have hdyn_deg1 : ∀ a b, inst.network.HasDynamicLink N a b →
              ∀ c, inst.network.HasDynamicLink N a c → b = c := by
            intro a b ⟨q1, hq1, hc1⟩ c ⟨q2, hq2, hc2⟩
            have ha_lt : a < inst.network.numNodes := by
              have hlt := hN.1 q1 hq1
              rcases hc1 with ⟨h1, _⟩ | ⟨_, h2⟩
              · rw [← h1, List.getD_eq_getElem _ _ (by omega)]
                exact (hWF.1.2.2.1 _ (List.getElem_mem (by omega))).1
              · rw [← h2, List.getD_eq_getElem _ _ hlt.2.1]
                exact (hWF.1.2.2.1 _ (List.getElem_mem hlt.2.1)).1
            have hcard1 := inst.network.card_incident_dynamic_le hN a
            have hdeg_le : inst.network.extPortDegree a ≤ 1 := by
              have := hWF.2.2.2.1 a ha_lt; exact_mod_cast this
            have hq_eq : q1 = q2 := by
              by_contra hne
              have hsub : ({q1, q2} : Finset (ℕ × ℕ)) ⊆
                  N.filter (fun p => (inst.network.switchLinks.getD p.1 (0, 0)).1 = a ∨
                    (inst.network.switchLinks.getD p.2 (0, 0)).1 = a) := by
                intro q hq
                simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rw [Finset.mem_filter]
                rcases hq with rfl | rfl
                · refine ⟨hq1, ?_⟩
                  rcases hc1 with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact Or.inl h1
                  · exact Or.inr h2
                · refine ⟨hq2, ?_⟩
                  rcases hc2 with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact Or.inl h1
                  · exact Or.inr h2
              have := Finset.card_le_card hsub
              rw [Finset.card_pair hne] at this; omega
            subst hq_eq
            rcases hc1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hc2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
            · exact h1b.symm.trans h2b
            · exact (h1b.symm.trans h2b).trans (h2a.symm.trans h1a).symm
            · exact (h1a.symm.trans h2a).trans (h2b.symm.trans h1b).symm
            · exact h1a.symm.trans h2a
          have hdyn_symm : ∀ a b, inst.network.HasDynamicLink N a b →
              inst.network.HasDynamicLink N b a := by
            rintro a b ⟨q, hq, h1 | h2⟩
            · exact ⟨q, hq, Or.inr h1⟩
            · exact ⟨q, hq, Or.inl h2⟩
          -- Any all-dynamic walk from `a` to `b` visits only `{a, s0.next}`!
          have hwalk_two : ∀ a b (w : List AugmentedStep),
              FlowPath.IsValid inst.network N a b w →
              (∀ st ∈ w, st.isDynamic = true) →
              (a = b ∨ inst.network.HasDynamicLink N a b) ∧
              (a ≠ b → inst.mu ≤ FlowPath.weight inst.network inst.mu a w) := by
            intro a b w
            induction w generalizing a with
            | nil => intro hw _; exact ⟨Or.inl hw, fun hne => absurd hw hne⟩
            | cons x xs ih =>
              intro hw hall
              have hx : x.isDynamic = true := hall x List.mem_cons_self
              simp only [FlowPath.isValid_cons, hx, ↓reduceIte] at hw
              obtain ⟨hd1, hrest⟩ := hw
              obtain ⟨hreach, hwt_ge⟩ :=
                ih x.next hrest (fun s hs => hall s (List.mem_cons_of_mem _ hs))
              refine ⟨?_, fun hne => ?_⟩
              · rcases hreach with rfl | hd2
                · exact Or.inr hd1
                · have := hdyn_deg1 x.next a (hdyn_symm a x.next hd1) b hd2
                  exact Or.inl this
              · simp only [FlowPath.weight_cons, hx, ↓reduceIte]
                have hnonneg : ∀ cur (p : List AugmentedStep), (∀ st ∈ p, st.isDynamic = true) →
                    0 ≤ FlowPath.weight inst.network inst.mu cur p := by
                  intro cur p hp
                  induction p generalizing cur with
                  | nil => simp
                  | cons y ys ihy =>
                    have hy := hp y List.mem_cons_self
                    simp only [FlowPath.weight_cons, hy, ↓reduceIte]
                    exact add_nonneg hWF.2.1 (ihy y.next fun s hs =>
                      hp s (List.mem_cons_of_mem _ hs))
                have := hnonneg x.next xs (fun s hs => hall s (List.mem_cons_of_mem _ hs))
                linarith
          obtain ⟨hreach, hwt_ge⟩ := hwalk_two d.u d.v (s0 :: rest) hval hall_true
          have hdne := (hWF.2.2.2.2.1 d hd).2.2.1
          have hdl : inst.network.HasDynamicLink N d.u d.v := hreach.resolve_left hdne
          exact ⟨[⟨d.v, true⟩], ⟨hdl, rfl⟩,
            ⟨by simp, by simp [FlowPath.dynamicCount_eq], le_top⟩,
            by simpa using hwt_ge hdne⟩
    choose ψ hψ using hshort1
    refine ⟨⟨hWF.1, hWF.2.1, hWF.2.2.1, fun _ _ => le_top, hWF.2.2.2.2.1, hWF.2.2.2.2.2⟩,
      N, hN, fun u v =>
        match inst.demands.find? (fun d => d.u == u && d.v == v) with
        | none => []
        | some d => if hd : d ∈ inst.demands then ψ d hd else [], ?_, ?_⟩
    · intro d hd
      have hfind : inst.demands.find? (fun d' => d'.u == d.u && d'.v == d.v) = some d := by
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hd
        have hfind_isSome : (inst.demands.find? fun d' =>
            d'.u == inst.demands[idx].u && d'.v == inst.demands[idx].v).isSome = true :=
          List.find?_isSome.mpr ⟨_, List.getElem_mem hidx, by simp⟩
        obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.mp hfind_isSome
        have hmem' := List.mem_of_find?_eq_some hd'
        have hp' := List.find?_some hd'
        simp only [Bool.and_eq_true, beq_iff_eq] at hp'
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem'
        have hji : j = idx := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hWF.2.2.2.2.2)
          (a₁ := ⟨j, by simpa using hj⟩) (a₂ := ⟨idx, by simpa using hidx⟩)
          (by simp [hp'.1, hp'.2]))
        subst hji; exact hd'
      simp only [hfind, hd, ↓reduceDIte]
      exact ⟨(hψ d hd).1, (hψ d hd).2.1⟩
    · refine le_trans ?_ hcost
      simp only [totalWorkloadCost_eq]
      have hle_map : ∀ (L : List Demand) (f g : Demand → ℚ), (∀ x ∈ L, f x ≤ g x) →
          (L.map f).sum ≤ (L.map g).sum := by
        intro L f g hfg
        induction L with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (hfg a List.mem_cons_self)
            (ih fun x hx => hfg x (List.mem_cons_of_mem _ hx))
      refine hle_map _ _ _ fun d hd => ?_
      have hfind : inst.demands.find? (fun d' => d'.u == d.u && d'.v == d.v) = some d := by
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hd
        have hfind_isSome : (inst.demands.find? fun d' =>
            d'.u == inst.demands[idx].u && d'.v == inst.demands[idx].v).isSome = true :=
          List.find?_isSome.mpr ⟨_, List.getElem_mem hidx, by simp⟩
        obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.mp hfind_isSome
        have hmem' := List.mem_of_find?_eq_some hd'
        have hp' := List.find?_some hd'
        simp only [Bool.and_eq_true, beq_iff_eq] at hp'
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem'
        have hji : j = idx := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hWF.2.2.2.2.2)
          (a₁ := ⟨j, by simpa using hj⟩) (a₂ := ⟨idx, by simpa using hidx⟩)
          (by simp [hp'.1, hp'.2]))
        subst hji; exact hd'
      simp only [hfind, hd, ↓reduceDIte]
      exact mul_le_mul_of_nonneg_left (hψ d hd).2.2 (le_of_lt (hWF.2.2.2.2.1 d hd).2.2.2)
  · rintro ⟨hdeg1, ⟨⟨hWF0, N, hN, φ, hφ, hcost⟩, hsw1⟩⟩
    simp only [deg1Bool, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hdeg1
    refine ⟨⟨⟨hWF0.1, hWF0.2.1, hWF0.2.2.1, fun v hv => by exact_mod_cast hdeg1 v hv,
      hWF0.2.2.2.2.1, hWF0.2.2.2.2.2⟩, N, hN, φ, fun d hd => ?_, hcost⟩, hsw1⟩
    exact ⟨(hφ d hd).1, (hφ d hd).2.1, le_top, le_top⟩

attribute [local irreducible] encRRPInstance encHybridNetwork encDemand encStaticLink
  encNat encUnary encRat in
/-- **Corollary 1** (`cor:cliqueP`): `RRP(Δ_S = 1, σ)` with a single switch to which every node is
connected once is in `P` when the static network is a complete graph with equal edge weights. -/
theorem corollary_cliqueP (σ : WithTop ℕ) : RRPClique σ ∈ P encRRPInstance := by
  classical
  obtain ⟨dec11, hdec11_pt, hdec11_iff⟩ := mem_P.mp theorem_sigma0_poly
  let cliqueCond (inst : RRPInstance) : Bool :=
    let G := inst.network
    ((List.range G.numNodes).all fun v => decide (G.extPortDegree v = 1)) &&
    match G.staticLinks.head? with
    | none => decide (G.numNodes ≤ 1)
    | some e0 =>
      let w := e0.weight
      decide (0 ≤ w) &&
      ((List.range G.numNodes).all fun a =>
        (List.range G.numNodes).all fun b =>
          decide (a = b) || decide (G.staticLinkWeight? a b = some w))
  have hcond_pt : ComputableInPolyTime cliqueCond encRRPInstance encBool := by
    simp only [cliqueCond, HybridNetwork.extPortDegree_eq]
    have hG := encRRPInstance_network_polyTime id'
    have hn := encHybridNetwork_numNodes_polyTime hG
    have hdeg_eq1 : ComputableInPolyTime
        (fun inst : RRPInstance => (List.range inst.network.numNodes).all fun v =>
          decide ((inst.network.switchLinks.filter fun p => p.1 == v).length = 1))
        encRRPInstance encBool := by
      refine allWithInput (encA := encUnary) (range.comp' hn) ?_
      have hflt : ComputableInPolyTime
          (fun q : RRPInstance × ℕ => q.1.network.switchLinks.filter fun p => p.1 == q.2)
          (encPair encRRPInstance encUnary) (encList (encPair encNat encNat)) := by
        refine filterWithInput (encA := encPair encNat encNat)
          (encHybridNetwork_switchLinks_polyTime (hG.comp' (fst' id'))) ?_
        have hne : ComputableInPolyTime
            (fun s : (RRPInstance × ℕ) × (ℕ × ℕ) => decide (s.2.1 ≠ s.1.2))
            (encPair (encPair encRRPInstance encUnary) (encPair encNat encNat)) encBool :=
          decide_ne (fst' (snd' id')) (unary_to_binary.comp' (snd' (fst' id')))
        have hf : (fun s : (RRPInstance × ℕ) × (ℕ × ℕ) => !decide (s.2.1 ≠ s.1.2)) =
            (fun s : (RRPInstance × ℕ) × (ℕ × ℕ) => s.2.1 == s.1.2) :=
          funext fun s => by by_cases h : s.2.1 = s.1.2 <;> simp [h]
        exact hf ▸ (bool_not.comp' hne)
      have hlen := (length_list (encPair encNat encNat)).comp' hflt
      have hbeq : (fun q : RRPInstance × ℕ =>
          (q.1.network.switchLinks.filter fun p => p.1 == q.2).length == 1) =
          (fun q : RRPInstance × ℕ =>
            decide ((q.1.network.switchLinks.filter fun p => p.1 == q.2).length = 1)) :=
        funext fun q => by
          by_cases h : (q.1.network.switchLinks.filter fun p => p.1 == q.2).length = 1 <;> simp [h]
      exact hbeq ▸ (unary_beq hlen (const 1))
    have hhead : ComputableInPolyTime (fun inst : RRPInstance => inst.network.staticLinks.head?)
        encRRPInstance (encOption encStaticLink) := by
      have htrue : ComputableInPolyTime (fun _ : RRPInstance × StaticLink => true)
          (encPair encRRPInstance encStaticLink) encBool := const true
      have h := findWithInput (encA := encStaticLink) (test := fun _ _ => true)
        (encHybridNetwork_staticLinks_polyTime hG) htrue
      convert h using 1
      funext inst; cases inst.network.staticLinks <;> rfl
    have hrest : ComputableInPolyTime
        (fun inst : RRPInstance =>
          match inst.network.staticLinks.head? with
          | none => decide (inst.network.numNodes ≤ 1)
          | some e0 =>
            let w := e0.weight
            decide (0 ≤ w) &&
            ((List.range inst.network.numNodes).all fun a =>
              (List.range inst.network.numNodes).all fun b =>
                decide (a = b) || decide (inst.network.staticLinkWeight? a b = some w)))
        encRRPInstance encBool := by
      have hbody : ComputableInPolyTime
          (fun p : RRPInstance × StaticLink =>
            decide (0 ≤ p.2.weight) &&
            ((List.range p.1.network.numNodes).all fun a =>
              (List.range p.1.network.numNodes).all fun b =>
                decide (a = b) ||
                  decide (p.1.network.staticLinkWeight? a b = some p.2.weight)))
          (encPair encRRPInstance encStaticLink) encBool := by
        let encP := encPair encRRPInstance encStaticLink
        have hw : ComputableInPolyTime (fun p : RRPInstance × StaticLink => p.2.weight)
            encP encRat := encStaticLink_weight_polyTime (snd' id')
        have hnn : ComputableInPolyTime
            (fun p : RRPInstance × StaticLink => decide (0 ≤ p.2.weight))
            encP encBool := rat_le' (const (0 : ℚ)) hw
        have hall : ComputableInPolyTime
            (fun p : RRPInstance × StaticLink =>
              (List.range p.1.network.numNodes).all fun a =>
                (List.range p.1.network.numNodes).all fun b =>
                  decide (a = b) ||
                    decide (p.1.network.staticLinkWeight? a b = some p.2.weight))
            encP encBool := by
          refine allWithInput (encA := encUnary) (range.comp' (hn.comp' (fst' id'))) ?_
          refine allWithInput (encA := encUnary) (range.comp' (hn.comp' (fst' (fst' id')))) ?_
          let encS := encPair (encPair encP encUnary) encUnary
          have heqab : ComputableInPolyTime
              (fun s : ((RRPInstance × StaticLink) × ℕ) × ℕ => decide (s.1.2 = s.2))
              encS encBool := by
            have hbeq : (fun s : ((RRPInstance × StaticLink) × ℕ) × ℕ => s.1.2 == s.2) =
                (fun s : ((RRPInstance × StaticLink) × ℕ) × ℕ => decide (s.1.2 = s.2)) :=
              funext fun s => by by_cases h : s.1.2 = s.2 <;> simp [h]
            exact hbeq ▸ (unary_beq (snd' (fst' id')) (snd' id'))
          have hsw : ComputableInPolyTime
              (fun s : ((RRPInstance × StaticLink) × ℕ) × ℕ =>
                s.1.1.1.network.staticLinkWeight? s.1.2 s.2)
              encS (encOption encRat) := by
            simp only [HybridNetwork.staticLinkWeight?_eq]
            have hfind : ComputableInPolyTime
                (fun s : ((RRPInstance × StaticLink) × ℕ) × ℕ =>
                  s.1.1.1.network.staticLinks.find? fun e =>
                    (e.u == s.1.2 && e.v == s.2) || (e.u == s.2 && e.v == s.1.2))
                encS (encOption encStaticLink) := by
              refine findWithInput (encA := encStaticLink)
                (encHybridNetwork_staticLinks_polyTime (hG.comp' (fst' (fst' (fst' id'))))) ?_
              have eqB {f g : ((((RRPInstance × StaticLink) × ℕ) × ℕ) × StaticLink) → ℕ}
                  (hf : ComputableInPolyTime f (encPair encS encStaticLink) encNat)
                  (hg : ComputableInPolyTime g (encPair encS encStaticLink) encNat) :
                  ComputableInPolyTime (fun t => f t == g t) (encPair encS encStaticLink) encBool :=
                (funext fun t => by by_cases h : f t = g t <;> simp [h] :
                  (fun t => !decide (f t ≠ g t)) = fun t => f t == g t) ▸
                  (bool_not.comp' (decide_ne hf hg))
              have heu : ComputableInPolyTime (fun t : (((RRPInstance × StaticLink) × ℕ) × ℕ) ×
                  StaticLink => t.2.u) (encPair encS encStaticLink) encNat :=
                encStaticLink_u_polyTime (snd' id')
              have hev : ComputableInPolyTime (fun t : (((RRPInstance × StaticLink) × ℕ) × ℕ) ×
                  StaticLink => t.2.v) (encPair encS encStaticLink) encNat :=
                encStaticLink_v_polyTime (snd' id')
              have ha : ComputableInPolyTime (fun t : (((RRPInstance × StaticLink) × ℕ) × ℕ) ×
                  StaticLink => t.1.1.2) (encPair encS encStaticLink) encNat :=
                unary_to_binary.comp' (snd' (fst' (fst' id')))
              have hb : ComputableInPolyTime (fun t : (((RRPInstance × StaticLink) × ℕ) × ℕ) ×
                  StaticLink => t.1.2) (encPair encS encStaticLink) encNat :=
                unary_to_binary.comp' (snd' (fst' id'))
              exact bool_or' (bool_and' (eqB heu ha) (eqB hev hb))
                (bool_and' (eqB heu hb) (eqB hev ha))
            exact optionMapWithInput hfind (encStaticLink_weight_polyTime (snd' id'))
          have hoptEq : ComputableInPolyTime
              (fun s : ((RRPInstance × StaticLink) × ℕ) × ℕ =>
                decide (s.1.1.1.network.staticLinkWeight? s.1.2 s.2 = some s.1.1.2.weight))
              encS encBool := by
            have h := optionElimWithInput (encA := encS) (encB := encRat) (encC := encBool)
              (body := fun (s : ((RRPInstance × StaticLink) × ℕ) × ℕ) (x : ℚ) =>
                decide (x = s.1.1.2.weight))
              hsw (const false) (rat_eq' (snd' id') (hw.comp' (fst' (fst' (fst' id')))))
            convert h using 1
            funext s; cases s.1.1.1.network.staticLinkWeight? s.1.2 s.2 <;> simp
          exact bool_or' heqab hoptEq
        exact bool_and' hnn hall
      have helim := optionElimWithInput (encA := encRRPInstance) (encB := encStaticLink)
        (encC := encBool)
        (body := fun (inst : RRPInstance) (e0 : StaticLink) =>
          decide (0 ≤ e0.weight) &&
          ((List.range inst.network.numNodes).all fun a =>
            (List.range inst.network.numNodes).all fun b =>
              decide (a = b) || decide (inst.network.staticLinkWeight? a b = some e0.weight)))
        hhead (unary_le' hn (const 1)) hbody
      convert helim using 1
      funext inst; cases inst.network.staticLinks.head? <;> rfl
    exact bool_and' hdeg_eq1 hrest
  refine mem_P.mpr ⟨fun inst => cliqueCond inst && dec11 inst,
    ComputableInPolyTime.bool_and' hcond_pt hdec11_pt, fun inst => ?_⟩
  rw [Bool.and_eq_true, ← hdec11_iff]
  constructor
  · rintro ⟨⟨hWF, N, hN, φ, hφ, hcost⟩, hsw1, hext1, w, hw_nn, hclique⟩
    have hcond : cliqueCond inst = true := by
      simp only [cliqueCond, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        decide_eq_true_eq]
      refine ⟨hext1, ?_⟩
      cases hhead : inst.network.staticLinks.head? with
      | none =>
        have hnil : inst.network.staticLinks = [] := List.head?_eq_none_iff.mp hhead
        rw [decide_eq_true_eq]
        by_contra hgt; push Not at hgt
        obtain ⟨e, he, _, _⟩ := hclique 0 (by omega) 1 (by omega) (by omega)
        rw [hnil] at he; cases he
      | some e0 =>
        have he0_mem : e0 ∈ inst.network.staticLinks := List.mem_of_head? hhead
        have he0_lt := hWF.1.1 e0 he0_mem
        have he0_has : inst.network.HasStaticLink e0.u e0.v w :=
          hclique e0.u he0_lt.1 e0.v he0_lt.2.1 he0_lt.2.2.1
        have hweq : e0.weight = w := by
          have h1 := (staticLinkWeight?_eq_some_iff hWF.1).mpr ⟨e0, he0_mem, Or.inl ⟨rfl, rfl⟩, rfl⟩
          have h2 := (staticLinkWeight?_eq_some_iff hWF.1).mpr he0_has
          exact Option.some.inj (h1.symm.trans h2)
        simp only [hweq, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
        refine ⟨hw_nn, fun a ha b hb => ?_⟩
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        by_cases hab : a = b
        · exact Or.inl hab
        · exact Or.inr ((staticLinkWeight?_eq_some_iff hWF.1).mpr (hclique a ha b hb hab))
    refine ⟨hcond, ⟨hWF, N, hN, fun u v =>
      if inst.network.HasDynamicLink N u v ∧
        inst.mu ≤ w then [⟨v, true⟩] else [⟨v, false⟩], ?_, ?_⟩, hsw1⟩
    · intro d hd
      have hdlt := hWF.2.2.2.2.1 d hd
      dsimp only
      split_ifs with hc
      · exact ⟨⟨hc.1, rfl⟩, ⟨by simp, le_top, le_top⟩⟩
      · exact ⟨⟨⟨w, hclique d.u hdlt.1 d.v hdlt.2.1 hdlt.2.2.1⟩, rfl⟩,
          ⟨by simp, le_top, le_top⟩⟩
    · refine le_trans ?_ hcost
      simp only [totalWorkloadCost_eq]
      have hle_map : ∀ (L : List Demand) (f g : Demand → ℚ), (∀ x ∈ L, f x ≤ g x) →
          (L.map f).sum ≤ (L.map g).sum := by
        intro L f g hfg
        induction L with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (hfg a List.mem_cons_self)
            (ih fun x hx => hfg x (List.mem_cons_of_mem _ hx))
      refine hle_map _ _ _ fun d hd => ?_
      have hdlt := hWF.2.2.2.2.1 d hd
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hdlt.2.2.2)
      -- Every valid nonempty walk in the equal-weight clique has weight `≥ min w μ` (if dynamic
      -- link) or `≥ w`!
      have hval := (hφ d hd).1
      have hstat_eq : (inst.network.staticLinkWeight? d.u d.v).getD 0 = w := by
        rw [(staticLinkWeight?_eq_some_iff hWF.1).mpr (hclique d.u hdlt.1 d.v hdlt.2.1
          hdlt.2.2.1)]; rfl
      have hstep_ge : ∀ a b (p : List AugmentedStep), FlowPath.IsValid inst.network N a b p →
        a ≠ b →
          (if inst.network.HasDynamicLink N a b ∧ inst.mu ≤ w then inst.mu else w) ≤
            FlowPath.weight inst.network inst.mu a p := by
        intro a b p hp hne
        cases p with
        | nil => exact absurd hp hne
        | cons s0 rest =>
          have hrest_nn : 0 ≤ FlowPath.weight inst.network inst.mu s0.next rest := by
            have haux : ∀ cur (q : List AugmentedStep),
                FlowPath.IsValid inst.network N cur b q →
                0 ≤ FlowPath.weight inst.network inst.mu cur q := by
              intro cur q hq
              induction q generalizing cur with
              | nil => simp
              | cons y ys ihy =>
                cases hy : y.isDynamic <;> simp only [FlowPath.isValid_cons,
                  FlowPath.weight_cons, hy,
                  Bool.false_eq_true, ↓reduceIte] at hq ⊢
                · obtain ⟨⟨wt, hhas⟩, hys⟩ := hq
                  have hlw := (staticLinkWeight?_eq_some_iff hWF.1).mpr hhas
                  obtain ⟨e, he, _, rfl⟩ := hhas
                  exact add_nonneg (by simp [hlw, (hWF.1.1 e he).2.2.2]) (ihy y.next hys)
                · exact add_nonneg hWF.2.1 (ihy y.next hq.2)
            exact haux s0.next rest hp.2
          cases hs0 : s0.isDynamic <;> simp only [FlowPath.isValid_cons,
            FlowPath.weight_cons, hs0,
            Bool.false_eq_true, ↓reduceIte] at hp ⊢
          · obtain ⟨⟨wt, hhas⟩, _⟩ := hp
            have hlw := (staticLinkWeight?_eq_some_iff hWF.1).mpr hhas
            have hwt_eq : wt = w := by
              obtain ⟨e, he, hcases, _⟩ := hhas
              have he_lt := hWF.1.1 e he
              have hcl : inst.network.HasStaticLink a s0.next w := by
                rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [← h1, ← h2]; exact hclique e.u he_lt.1 e.v he_lt.2.1 he_lt.2.2.1
                · rw [← h1, ← h2]; exact hclique e.v he_lt.2.1 e.u he_lt.1 he_lt.2.2.1.symm
              have h2 := (staticLinkWeight?_eq_some_iff hWF.1).mpr hcl
              exact Option.some.inj (hlw.symm.trans h2)
            rw [hlw, Option.getD_some, hwt_eq]
            split_ifs with hc <;> linarith
          · obtain ⟨hd1, hrest⟩ := hp
            by_cases hsb : s0.next = b
            · subst hsb
              split_ifs with hc
              · linarith
              · have hgt : w < inst.mu := lt_of_not_ge (fun hle => hc ⟨hd1, hle⟩)
                linarith
            · -- `s0.next ≠ b` means `rest` has ≥ 1 step;
              -- could `rest` start with a dynamic link?
              -- NO! `Δ_S = 1` means `s0.next` has no OTHER dynamic link, so if `rest` starts with a
              -- dynamic link it returns to `a`,
              -- and in fact ANY walk `p` with `s0.next ≠ b` either uses a static link (weight `≥
              -- w`) or ONLY dynamic links!
              -- If ONLY dynamic links: since `Δ_S = 1` and `a ≠ b`, `p` must have `HasDynamicLink a
              -- b` (contradiction if not) AND weight `≥ μ`!
              -- Even simpler: if `inst.mu ≤ w`, `μ ≤ μ + rest` immediately! If `w < inst.mu`, `w <
              -- μ ≤ μ + rest` immediately!!
              split_ifs with hc
              · linarith
              · -- Wait: what if `¬ HasDynamicLink a b` and `inst.mu ≤ w`?!
                -- Then `s0.next ≠ b`, and since `a` has degree ≤ 1 and `s0.next` has degree ≤ 1,
                -- `rest` CANNOT be all-dynamic back to `b`!
                -- So `rest` MUST contain a static link (of weight `w`), giving `μ + rest ≥ μ + w ≥
                -- w`!
                -- Directly prove: if `rest` has any static step, `w ≤ weight rest`; else `a = b ∨
                -- s0.next = b`!
                have hrest_ge_w : w ≤ FlowPath.weight inst.network inst.mu s0.next rest := by
                  have haux : ∀ cur (q : List AugmentedStep),
                      FlowPath.IsValid inst.network N cur b q →
                      (∀ x ∈ q, x.isDynamic = true) ∨
                        w ≤ FlowPath.weight inst.network inst.mu cur q := by
                    intro cur q hq
                    induction q generalizing cur with
                    | nil => left; intro _ h; cases h
                    | cons y ys ihy =>
                      cases hy : y.isDynamic
                      · right
                        simp only [FlowPath.isValid_cons, FlowPath.weight_cons, hy,
                          Bool.false_eq_true,
                          ↓reduceIte] at hq ⊢
                        obtain ⟨⟨wt, hhas⟩, hys⟩ := hq
                        have hlw := (staticLinkWeight?_eq_some_iff hWF.1).mpr hhas
                        have hwt_eq : wt = w := by
                          obtain ⟨e, he, hcases, rfl⟩ := hhas
                          have he_lt := hWF.1.1 e he
                          have hcl : inst.network.HasStaticLink cur y.next w := by
                            rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
                            · rw [← h1, ← h2]; exact hclique e.u he_lt.1 e.v he_lt.2.1 he_lt.2.2.1
                            · rw [← h1, ← h2]
                              exact hclique e.v he_lt.2.1 e.u he_lt.1 he_lt.2.2.1.symm
                          exact Option.some.inj (hlw.symm.trans ((staticLinkWeight?_eq_some_iff
                            hWF.1).mpr hcl))
                        have hys_nn : 0 ≤ FlowPath.weight inst.network inst.mu y.next ys := by
                          set yn := y.next
                          have hys' : FlowPath.IsValid inst.network N yn b ys := hys
                          clear_value yn; clear ihy hys hhas hlw hwt_eq
                          induction ys generalizing yn with
                          | nil => simp
                          | cons z zs ihz =>
                            cases hz : z.isDynamic <;> simp only [FlowPath.isValid_cons,
                              FlowPath.weight_cons,
                              hz, Bool.false_eq_true, ↓reduceIte] at hys' ⊢
                            · obtain ⟨⟨wt', hh'⟩, hzs⟩ := hys'
                              have hlw' := (staticLinkWeight?_eq_some_iff hWF.1).mpr hh'
                              obtain ⟨e', he', _, rfl⟩ := hh'
                              exact add_nonneg (by simp [hlw',
                                (hWF.1.1 e' he').2.2.2]) (ihz z.next hzs)
                            · exact add_nonneg hWF.2.1 (ihz z.next hys'.2)
                        rw [hlw, Option.getD_some, hwt_eq]; linarith
                      · rcases ihy y.next hq.2 with hall | hge
                        · left; intro x hx
                          rcases List.mem_cons.mp hx with rfl | hx'
                          · exact hy
                          · exact hall x hx'
                        · right; simp only [FlowPath.weight_cons, hy,
                          ↓reduceIte]; linarith [hWF.2.1]
                  rcases haux s0.next rest hrest with hall_d | hge_w
                  · exfalso
                    -- All-dynamic walk from `s0.next` to `b` with `s0.next ≠ b` in a Δ_S=1 network
                    -- implies `HasDynamicLink s0.next b`
                    -- Wait: `HasDynamicLink a s0.next` and `HasDynamicLink s0.next b` with `Δ_S =
                    -- 1` implies `a = b`, contradicting `a ≠ b`!
                    have hdyn_deg1 : ∀ x y, inst.network.HasDynamicLink N x y →
                      ∀ z, inst.network.HasDynamicLink N x z → y = z := by
                      intro x y ⟨q1, hq1, hc1⟩ z ⟨q2, hq2, hc2⟩
                      have hx_lt : x < inst.network.numNodes := by
                        have hlt := hN.1 q1 hq1
                        rcases hc1 with ⟨h1, _⟩ | ⟨_, h2⟩
                        · rw [← h1, List.getD_eq_getElem _ _ (by omega)]
                          exact (hWF.1.2.2.1 _ (List.getElem_mem (by omega))).1
                        · rw [← h2, List.getD_eq_getElem _ _ hlt.2.1]
                          exact (hWF.1.2.2.1 _ (List.getElem_mem hlt.2.1)).1
                      have hcard1 := inst.network.card_incident_dynamic_le hN x
                      have hdeg1 := hext1 x hx_lt
                      have hq_eq : q1 = q2 := by
                        by_contra hneq
                        have hsub : ({q1, q2} : Finset (ℕ × ℕ)) ⊆
                            N.filter (fun p => (inst.network.switchLinks.getD p.1 (0, 0)).1 = x ∨
                              (inst.network.switchLinks.getD p.2 (0, 0)).1 = x) := by
                          intro q hq
                          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                          rw [Finset.mem_filter]
                          rcases hq with rfl | rfl
                          · refine ⟨hq1, ?_⟩
                            rcases hc1 with ⟨h1, _⟩ | ⟨_, h2⟩
                            · exact Or.inl h1
                            · exact Or.inr h2
                          · refine ⟨hq2, ?_⟩
                            rcases hc2 with ⟨h1, _⟩ | ⟨_, h2⟩
                            · exact Or.inl h1
                            · exact Or.inr h2
                        have := Finset.card_le_card hsub; rw [Finset.card_pair hneq] at this; omega
                      subst hq_eq
                      rcases hc1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hc2 with ⟨h2a, h2b⟩ | ⟨h2a,
                        h2b⟩
                      · exact h1b.symm.trans h2b
                      · exact (h1b.symm.trans h2b).trans (h2a.symm.trans h1a).symm
                      · exact (h1a.symm.trans h2a).trans (h2b.symm.trans h1b).symm
                      · exact h1a.symm.trans h2a
                    have hdyn_symm : ∀ x y, inst.network.HasDynamicLink N x y →
                      inst.network.HasDynamicLink N y x := by
                      rintro x y ⟨q, hq, h1 | h2⟩
                      · exact ⟨q, hq, Or.inr h1⟩
                      · exact ⟨q, hq, Or.inl h2⟩
                    have hreach : ∀ cur (q : List AugmentedStep),
                      FlowPath.IsValid inst.network N cur b q →
                        (∀ x ∈ q, x.isDynamic = true) →
                          cur = b ∨ inst.network.HasDynamicLink N cur b := by
                      intro cur q
                      induction q generalizing cur with
                      | nil => intro hq _; exact Or.inl hq
                      | cons y ys ihy =>
                        intro hq hall
                        have hy := hall y List.mem_cons_self
                        simp only [FlowPath.isValid_cons, hy,
                          ↓reduceIte] at hq
                        rcases ihy y.next hq.2 (fun z hz =>
                          hall z (List.mem_cons_of_mem _ hz)) with rfl | hd2
                        · exact Or.inr hq.1
                        · exact Or.inl (hdyn_deg1 y.next cur (hdyn_symm cur y.next hq.1) b hd2)
                    have hsb' : inst.network.HasDynamicLink N s0.next b :=
                      (hreach s0.next rest hrest hall_d).resolve_left hsb
                    exact hne (hdyn_deg1 s0.next a (hdyn_symm a s0.next hd1) b hsb')
                  · exact hge_w
                linarith [hWF.2.1]
      have hres := hstep_ge d.u d.v (φ d.u d.v) hval hdlt.2.2.1
      split_ifs with hc
      · simpa [ hc] using hres
      · simpa [ hc, hstat_eq] using hres
  · rintro ⟨hcond, ⟨⟨hWF, N, hN, φ, hφ, hcost⟩, hsw1⟩⟩
    simp only [cliqueCond, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at hcond
    obtain ⟨hext1, hstat⟩ := hcond
    refine ⟨⟨hWF, N, hN, φ,
        fun d hd => ⟨(hφ d hd).1, le_trans (hφ d hd).2.1 bot_le, le_top, le_top⟩, hcost⟩,
      hsw1, hext1, ?_⟩
    cases hhead : inst.network.staticLinks.head? with
    | none =>
      rw [hhead] at hstat
      simp only [decide_eq_true_eq] at hstat
      refine ⟨0, le_rfl, fun a ha b hb hab => ?_⟩
      omega
    | some e0 =>
      rw [hhead] at hstat
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hstat
      obtain ⟨hw_nn, hcl⟩ := hstat
      refine ⟨e0.weight, hw_nn, fun a ha b hb hab => ?_⟩
      have h1 := hcl a ha b hb
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
      exact (staticLinkWeight?_eq_some_iff hWF.1).mp (h1.resolve_left hab)

end Papers.arxiv_2401_13359
