module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyothi Krishnan, Neeldhara Misra, Saraswati
   Girish Nanoti, "A Little Aggression Goes a Long Way", arXiv:2406.05742,
   https://arxiv.org/abs/2406.05742. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05742.Defs
import Papers.arxiv_2406_05742.MatchingsBase
import Papers.arxiv_2406_05742.CyclesBase
import Mathlib.Tactic

/-!
# Complete Graphs and Star Graphs (Section 1 Remarks)

This module formalizes the two introductory graph-family observations in Section 1
(`main.tex:112-115`) of arXiv:2406.05742:

- **Complete graphs (`⊤ : SimpleGraph V`, `2 ≤ Fintype.card V`)**: Both Lata and Raj have drawing
  strategies by placing all `T` troops on a single vertex
  (`lata_drawingStrategy_completeGraph`, `raj_drawingStrategy_completeGraph`).
- **Star graphs (`starGraph k` on `Option (Fin k)`, `1 ≤ k`)**: Both Lata and Raj have drawing
  strategies for every troop budget `T` (`lata_drawingStrategy_starGraph`,
  `raj_drawingStrategy_starGraph`). Note that while Lata draws by placing all `T` troops on the
  central vertex `none`, against an off-equilibrium opening where Lata places `0 < k₁ < T` troops
  on the center `none` (leaving `k ≥ 3` leaves), Raj distributes troops across leaves rather than
  stacking all `T` troops on a single leaf.
-/

namespace Papers.arxiv_2406_05742

public section

/-- Star graph `K_{1, k}` on `Option (Fin k)`, where `none` is the central vertex adjacent to every
leaf `some i` and leaves have no edges between them. -/
def starGraph (k : ℕ) : SimpleGraph (Option (Fin k)) where
  Adj u v := (u = none ∧ v ≠ none) ∨ (u ≠ none ∧ v = none)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩]⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact h2 h1; exact h1 h2]⟩

/-! ### Shared Dominating-Vertex Single-Stack Engine -/

private theorem neighborSum_le_totalTroops {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : V → ℕ) (v : V) : neighborSum G f v ≤ totalTroops f := by
  classical
  rw [neighborSum_eq_sum_ite, totalTroops_eq_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  split_ifs <;> omega

private theorem territories_placeAt_zero {V : Type*} [Fintype V] (c : V) {T : ℕ} (hT : 0 < T) :
    territories (placeAt (fun _ => 0) c T) = 1 := by
  rw [territories_eq_card_filter]
  have hfilt : (Finset.univ.filter fun v : V => 0 < placeAt (fun _ => 0) c T v) = {c} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hvc : v = c
    · subst hvc; simp [placeAt_self, hT]
    · simp [placeAt_of_ne _ hvc, hvc]
  rw [hfilt, Finset.card_singleton]

private theorem totalTroops_placeAt_zero {V : Type*} [Fintype V] (c : V) (T : ℕ) :
    totalTroops (placeAt (fun _ => 0) c T) = T := by
  rw [totalTroops_placeAt_of_zero (fun _ : V => 0) (v := c) (k := T) rfl]
  simp

private theorem territories_clearAt_lt_cs {V : Type*} [Fintype V] {f : V → ℕ} {v : V}
    (hv : 0 < f v) : territories (clearAt f v) < territories f := by
  have hsub : (Finset.univ.filter fun u => 0 < clearAt f v u) ⊂
      (Finset.univ.filter fun u => 0 < f u) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun u hu => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      by_cases huv : u = v
      · subst huv; simp [clearAt_self] at hu
      · simpa [clearAt_of_ne _ huv] using hu
    · have hmem : v ∈ Finset.univ.filter (fun u => 0 < f u) := by simp [hv]
      rw [← heq] at hmem
      have hpos : 0 < clearAt f v v := (Finset.mem_filter.mp hmem).2
      simp [clearAt_self] at hpos
  exact Finset.card_lt_card hsub

/-- If Lata has all `T > 0` troops on a vertex `c` adjacent to every other vertex, and Raj has
`f₂ c = 0` with `totalTroops f₂ ≤ T`, then Lata never loses the attack phase. -/
private theorem attackGoal_lata_dom_stack {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : V} (hdom : ∀ u, u ≠ c → G.Adj c u) {T : ℕ} (hT : 0 < T)
    (f₂ : V → ℕ) (hf2c : f₂ c = 0) (htot : totalTroops f₂ ≤ T) (turn : Player) :
    AttackGoal G (fun a b => boardOutcome a b ≠ .rajWin)
      .lata turn (placeAt (fun _ => 0) c T) f₂ := by
  classical
  suffices h : ∀ (m : ℕ) (b : V → ℕ) (t : Player),
      territories b = m → b c = 0 → totalTroops b ≤ T →
      AttackGoal G (fun a b => boardOutcome a b ≠ .rajWin)
        .lata t (placeAt (fun _ => 0) c T) b by
    exact h _ f₂ turn rfl hf2c htot
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro b t hm hbc htb
    have hnoR : ∀ v, ¬ IsVulnerableTo G .raj (placeAt (fun _ => 0) c T) b v := by
      intro v hv
      by_cases hvc : v = c
      · subst v
        have hle := neighborSum_le_totalTroops G b c
        have h2 := hv.2
        simp [placeAt_self] at h2; omega
      · have h1 := hv.1; simp [placeAt_of_ne _ hvc] at h1
    by_cases hL : ∃ v, IsVulnerableTo G .lata (placeAt (fun _ => 0) c T) b v
    · obtain ⟨v, hv⟩ := hL
      have hstep : AttackGoal G (fun a b => boardOutcome a b ≠ .rajWin)
          .lata .lata (placeAt (fun _ => 0) c T) b := by
        refine .moveOwn v hv ?_
        simp only [Player.other_lata, applyAttackLata_lata, applyAttackRaj_lata]
        have hlt : territories (clearAt b v) < m := by
          have := territories_clearAt_lt_cs hv.1; omega
        have hvc : v ≠ c := fun h => by subst v; have := hv.1; omega
        have hle_tot : totalTroops (clearAt b v) ≤ T := by
          have : totalTroops (clearAt b v) ≤ totalTroops b :=
            Finset.sum_le_sum fun u _ => by by_cases h : u = v <;> simp [clearAt_apply, h]
          omega
        exact ih _ hlt (clearAt b v) .raj rfl (by rw [clearAt_of_ne _ hvc.symm, hbc]) hle_tot
      cases t
      · exact hstep
      · exact .pass hnoR ⟨v, hv⟩ hstep
    · push Not at hL
      refine .done hL hnoR ?_
      have ht1 : territories (placeAt (fun _ => 0) c T) = 1 := territories_placeAt_zero c hT
      have hs1 : totalTroops (placeAt (fun _ => 0) c T) = T := totalTroops_placeAt_zero c T
      by_cases hbm : territories b ≤ 1
      · rw [boardOutcome_eq_ite, ht1, hs1]
        split_ifs <;> first | omega | decide
      · exfalso
        have h2 : 2 ≤ territories b := by omega
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < territories b)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        have hsum_le : b u + b v ≤ totalTroops b := by
          have hsub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
          have := Finset.sum_le_sum_of_subset hsub (f := b)
          rwa [Finset.sum_pair huv] at this
        have huc : u ≠ c := fun h => by subst u; omega
        have hns : T ≤ neighborSum G (placeAt (fun _ => 0) c T) u := by
          rw [neighborSum_eq_sum_ite]
          have hmem : c ∈ (Finset.univ : Finset V) := Finset.mem_univ c
          have hle := Finset.single_le_sum (f := fun x =>
            if G.Adj u x then placeAt (fun _ => 0) c T x else 0) (fun _ _ => Nat.zero_le _) hmem
          have hadj : G.Adj u c := (hdom u huc).symm
          simpa [hadj, placeAt_self] using hle
        exact hL u ⟨hu, by omega⟩

/-- Symmetric dominating-vertex attack lemma for Raj. -/
private theorem attackGoal_raj_dom_stack {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : V} (hdom : ∀ u, u ≠ c → G.Adj c u) {T : ℕ} (hT : 0 < T)
    (f₁ : V → ℕ) (hf1c : f₁ c = 0) (htot : totalTroops f₁ ≤ T) (turn : Player) :
    AttackGoal G (fun a b => boardOutcome a b ≠ .lataWin)
      .raj turn f₁ (placeAt (fun _ => 0) c T) := by
  classical
  suffices h : ∀ (m : ℕ) (a : V → ℕ) (t : Player),
      territories a = m → a c = 0 → totalTroops a ≤ T →
      AttackGoal G (fun a b => boardOutcome a b ≠ .lataWin)
        .raj t a (placeAt (fun _ => 0) c T) by
    exact h _ f₁ turn rfl hf1c htot
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a t hm hac hta
    have hnoL : ∀ v, ¬ IsVulnerableTo G .lata a (placeAt (fun _ => 0) c T) v := by
      intro v hv
      by_cases hvc : v = c
      · subst v
        have hle := neighborSum_le_totalTroops G a c
        have h2 := hv.2
        simp [placeAt_self] at h2; omega
      · have h1 := hv.1; simp [placeAt_of_ne _ hvc] at h1
    by_cases hR : ∃ v, IsVulnerableTo G .raj a (placeAt (fun _ => 0) c T) v
    · obtain ⟨v, hv⟩ := hR
      have hstep : AttackGoal G (fun a b => boardOutcome a b ≠ .lataWin)
          .raj .raj a (placeAt (fun _ => 0) c T) := by
        refine .moveOwn v hv ?_
        simp only [Player.other_raj, applyAttackLata_raj, applyAttackRaj_raj]
        have hlt : territories (clearAt a v) < m := by
          have := territories_clearAt_lt_cs hv.1; omega
        have hvc : v ≠ c := fun h => by subst v; have := hv.1; omega
        have hle_tot : totalTroops (clearAt a v) ≤ T := by
          have : totalTroops (clearAt a v) ≤ totalTroops a :=
            Finset.sum_le_sum fun u _ => by by_cases h : u = v <;> simp [clearAt_apply, h]
          omega
        exact ih _ hlt (clearAt a v) .lata rfl (by rw [clearAt_of_ne _ hvc.symm, hac]) hle_tot
      cases t
      · exact .pass hnoL ⟨v, hv⟩ hstep
      · exact hstep
    · push Not at hR
      refine .done hnoL hR ?_
      have ht2 : territories (placeAt (fun _ => 0) c T) = 1 := territories_placeAt_zero c hT
      have hs2 : totalTroops (placeAt (fun _ => 0) c T) = T := totalTroops_placeAt_zero c T
      by_cases ham : territories a ≤ 1
      · rw [boardOutcome_eq_ite, ht2, hs2]
        split_ifs <;> first | omega | decide
      · exfalso
        have h2 : 2 ≤ territories a := by omega
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < territories a)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        have hsum_le : a u + a v ≤ totalTroops a := by
          have hsub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
          have := Finset.sum_le_sum_of_subset hsub (f := a)
          rwa [Finset.sum_pair huv] at this
        have huc : u ≠ c := fun h => by subst u; omega
        have hns : T ≤ neighborSum G (placeAt (fun _ => 0) c T) u := by
          rw [neighborSum_eq_sum_ite]
          have hmem : c ∈ (Finset.univ : Finset V) := Finset.mem_univ c
          have hle := Finset.single_le_sum (f := fun x =>
            if G.Adj u x then placeAt (fun _ => 0) c T x else 0) (fun _ _ => Nat.zero_le _) hmem
          have hadj : G.Adj u c := (hdom u huc).symm
          simpa [hadj, placeAt_self] using hle
        exact hR u ⟨hu, by omega⟩

private theorem drawingStrategy_zero_troops {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p : Player) : HasDrawingStrategy G 0 0 p := by
  have hno : ∀ t, ¬ CanPlace (fun _ : V => 0) (fun _ => 0) (budgetOf t 0 0) := by
    intro t ⟨h, _⟩; cases t <;> simp at h
  refine .pass (hno .lata) (.toAttack (hno .raj) ?_)
  refine .done (fun _ hv => not_isVulnerableTo_zero_right hv)
    (fun _ hv => not_isVulnerableTo_zero_left hv) ?_
  cases p <;> simp

private theorem lata_drawingStrategy_of_dom_vertex {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : V} (hdom : ∀ u, u ≠ c → G.Adj c u) (T : ℕ) :
    HasDrawingStrategy G T T .lata := by
  by_cases hT0 : T = 0
  · subst hT0; exact drawingStrategy_zero_troops G .lata
  · have hTpos : 0 < T := Nat.pos_of_ne_zero hT0
    refine .moveOwn c T ⟨rfl, rfl⟩
      (by simp only [budgetOf_lata]; rw [legalTroops_false_iff]; omega) ?_
    simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
      applyBudgetRaj_lata, Nat.sub_self]
    refine placement_lata_done_any_fa (Q := fun f₂' => f₂' c = 0)
      (fun f₂' v k h2c hv _ _ => by
        have hvc : v ≠ c := fun h => by subst v; have := hv.1; simp [placeAt_self] at this; omega
        rw [placeAt_of_ne _ hvc.symm, h2c])
      (fun f₂' h2c htot fa => attackGoal_lata_dom_stack hdom hTpos f₂' h2c htot fa)
      (fun _ => 0) T .raj none rfl (by simp)

/-! ### Complete Graphs (`main.tex:113`) -/

/-- On any complete graph `K_n` with `n ≥ 2` vertices, Lata has a drawing strategy for every troop
budget `T` by placing all `T` troops on a single vertex (`main.tex:113`). -/
theorem lata_drawingStrategy_completeGraph {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V)
    (T : ℕ) : HasDrawingStrategy (⊤ : SimpleGraph V) T T .lata := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact lata_drawingStrategy_of_dom_vertex (c := Classical.arbitrary V) (fun _ h => h.symm) T

/-- On any complete graph `K_n` with `n ≥ 2` vertices, Raj has a drawing strategy for every troop
budget `T` by placing all `T` troops on any other vertex (`main.tex:113`). -/
theorem raj_drawingStrategy_completeGraph {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V)
    (T : ℕ) : HasDrawingStrategy (⊤ : SimpleGraph V) T T .raj := by
  by_cases hT0 : T = 0
  · subst hT0; exact drawingStrategy_zero_troops (⊤ : SimpleGraph V) .raj
  · have hTpos : 0 < T := Nat.pos_of_ne_zero hT0
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    refine .moveOpp ⟨by simp [hTpos], Classical.arbitrary V, rfl, rfl⟩ fun u a _ ha => ?_
    simp only [Player.other_raj, budgetOf_lata] at ha
    rw [legalTroops_false_iff] at ha
    obtain ⟨ha1, haT⟩ := ha
    simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
      applyBudgetRaj_lata]
    obtain ⟨c, hcu⟩ : ∃ c : V, c ≠ u := by
      have : 1 < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
      obtain ⟨x, _, y, _, hxy⟩ := Finset.one_lt_card.mp this
      by_cases hxu : x = u
      · exact ⟨y, fun h => hxy (hxu.trans h.symm)⟩
      · exact ⟨x, hxu⟩
    refine .moveOwn c T (by simp [isEmptyVertex_iff, placeAt_of_ne _ hcu])
      (by simp only [budgetOf_raj]; rw [legalTroops_false_iff]; omega) ?_
    simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
      applyBudgetRaj_raj, Nat.sub_self]
    refine placement_raj_done_any_fa (Q := fun f₁' => f₁' c = 0)
      (fun f₁' v k h1c hv _ _ => by
        have hvc : v ≠ c := fun h => by subst v; have := hv.2; simp [placeAt_self] at this; omega
        rw [placeAt_of_ne _ hvc.symm, h1c])
      (fun f₁' h1c htot fa =>
        attackGoal_raj_dom_stack (G := (⊤ : SimpleGraph V)) (c := c)
          (fun _ h => h.symm) hTpos f₁' h1c htot fa)
      (placeAt (fun _ => 0) u a) (T - a) .lata none (by rw [placeAt_of_ne _ hcu])
      (by rw [totalTroops_placeAt_zero]; omega)

/-! ### Star Graphs (`main.tex:114`) -/

/-- On any star graph `K_{1, k}` (`k ≥ 1`), Lata has a drawing strategy for every troop budget `T`
by placing all `T` troops on the central vertex (`main.tex:114`). -/
theorem lata_drawingStrategy_starGraph {k : ℕ} (_hk : 1 ≤ k) (T : ℕ) :
    HasDrawingStrategy (starGraph k) T T .lata :=
  lata_drawingStrategy_of_dom_vertex (c := (none : Option (Fin k))) (fun _ h => Or.inl ⟨rfl, h⟩) T

private theorem starGraph_neighborSum_none {k : ℕ} (f : Option (Fin k) → ℕ) (h0 : f none = 0) :
    neighborSum (starGraph k) f none = totalTroops f := by
  classical
  rw [neighborSum_eq_sum_ite, totalTroops_eq_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  cases u with
  | none => simp [starGraph, h0]
  | some i => simp [starGraph]

private theorem starGraph_neighborSum_some {k : ℕ} (f : Option (Fin k) → ℕ) (i : Fin k) :
    neighborSum (starGraph k) f (some i) = f none := by
  classical
  rw [neighborSum_eq_sum_ite]
  have hsum : (∑ u : Option (Fin k), if (starGraph k).Adj (some i) u then f u else 0) =
      ∑ u : Option (Fin k), if u = none then f u else 0 :=
    Finset.sum_congr rfl fun u _ => by
      cases u with
      | none => simp [starGraph]
      | some j => simp [starGraph]
  rw [hsum]
  simp

private theorem star_raj_attack_win {k T k₁ : ℕ} (hk1_pos : 0 < k₁) (hk1_lt : k₁ < T)
    {f₁ f₂ : Option (Fin k) → ℕ}
    (h1c : f₁ none = k₁) (h2c : f₂ none = 0)
    (h1tot : totalTroops f₁ ≤ T) (h2tot : totalTroops f₂ = T)
    (h0 : ∃ i₀ : Fin k, k₁ < f₂ (some i₀))
    {turn : Player}
    (hterr : if turn = .raj then territories f₁ ≤ territories f₂ + 1
      else territories f₁ ≤ territories f₂) :
    AttackGoal (starGraph k) (fun a b => boardOutcome a b ≠ .lataWin) .raj turn f₁ f₂ := by
  have hR_vuln_c : IsVulnerableTo (starGraph k) .raj f₁ f₂ none := by
    refine ⟨by omega, ?_⟩
    rw [starGraph_neighborSum_none f₂ h2c, h1c, h2tot]; omega
  have hkill_c : ∀ (b : Option (Fin k) → ℕ), b none = 0 →
      territories f₁ ≤ territories b + 1 →
      totalTroops f₁ - k₁ < totalTroops b →
      k₁ < totalTroops b →
      AttackGoal (starGraph k) (fun a c => boardOutcome a c ≠ .lataWin) .raj .raj f₁ b := by
    intro b hbc htb hlt_tot hgt_k1
    have hv : IsVulnerableTo (starGraph k) .raj f₁ b none := by
      refine ⟨by omega, ?_⟩
      rw [starGraph_neighborSum_none b hbc, h1c]; exact hgt_k1
    refine .moveOwn none hv ?_
    simp only [Player.other_raj, applyAttackLata_raj, applyAttackRaj_raj]
    have hnoL : ∀ v, ¬ IsVulnerableTo (starGraph k) .lata (clearAt f₁ none) b v := by
      intro v hvv
      cases v with
      | none => have := hvv.1; omega
      | some i =>
          have h2 := hvv.2
          rw [starGraph_neighborSum_some, clearAt_self] at h2; omega
    have hnoR : ∀ v, ¬ IsVulnerableTo (starGraph k) .raj (clearAt f₁ none) b v := by
      intro v hvv
      cases v with
      | none => simp [isVulnerableTo_raj_iff, clearAt_self] at hvv
      | some i =>
          have h2 := hvv.2
          rw [starGraph_neighborSum_some, hbc] at h2; omega
    refine .done hnoL hnoR ?_
    have ht1' : territories (clearAt f₁ none) + 1 = territories f₁ := by
      rw [territories_eq_card_filter, territories_eq_card_filter]
      have hmem : (none : Option (Fin k)) ∈ Finset.univ.filter (fun u => 0 < f₁ u) := by
        simp [h1c, hk1_pos]
      have hfilt : (Finset.univ.filter fun u => 0 < clearAt f₁ none u) =
          (Finset.univ.filter fun u => 0 < f₁ u).erase none := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hu : u = none
        · subst hu; simp [clearAt_self]
        · simp [hu, clearAt_of_ne _ hu]
      rw [hfilt, Finset.card_erase_of_mem hmem]
      have := Finset.card_pos.mpr ⟨none, hmem⟩; omega
    have hs1' : totalTroops (clearAt f₁ none) = totalTroops f₁ - k₁ := by
      rw [totalTroops_eq_sum, totalTroops_eq_sum]
      have hsum := Finset.add_sum_erase Finset.univ f₁ (Finset.mem_univ none)
      have hsum' := Finset.add_sum_erase Finset.univ (clearAt f₁ none) (Finset.mem_univ none)
      have heq : ∑ x ∈ Finset.univ.erase none, clearAt f₁ none x =
          ∑ x ∈ Finset.univ.erase none, f₁ x :=
        Finset.sum_congr rfl fun x hx => clearAt_of_ne _ (Finset.mem_erase.mp hx).1
      rw [clearAt_self, zero_add, heq] at hsum'
      omega
    rw [boardOutcome_eq_ite, hs1']
    split_ifs <;> first | omega | decide
  cases turn
  · simp only [reduceCtorEq, ↓reduceIte] at hterr
    by_cases hL : ∃ v, IsVulnerableTo (starGraph k) .lata f₁ f₂ v
    · refine .moveOpp hL fun v hv => ?_
      simp only [Player.other_raj, applyAttackLata_lata, applyAttackRaj_lata]
      cases v with
      | none => exfalso; have := hv.1; omega
      | some i =>
          have hfi_pos : 0 < f₂ (some i) := hv.1
          have hfi_lt : f₂ (some i) < k₁ := by
            have h2 := hv.2; rw [starGraph_neighborSum_some, h1c] at h2; exact h2
          have ht2' : territories (clearAt f₂ (some i)) + 1 = territories f₂ := by
            rw [territories_eq_card_filter, territories_eq_card_filter]
            have hmem : (some i : Option (Fin k)) ∈ Finset.univ.filter (fun u => 0 < f₂ u) := by
              simp [hfi_pos]
            have hfilt : (Finset.univ.filter fun u => 0 < clearAt f₂ (some i) u) =
                (Finset.univ.filter fun u => 0 < f₂ u).erase (some i) := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
              by_cases hu : u = some i
              · subst hu; simp [clearAt_self]
              · simp [hu, clearAt_of_ne _ hu]
            rw [hfilt, Finset.card_erase_of_mem hmem]
            have := Finset.card_pos.mpr ⟨some i, hmem⟩; omega
          have hs2' : totalTroops (clearAt f₂ (some i)) = T - f₂ (some i) := by
            rw [totalTroops_eq_sum] at h2tot ⊢
            have hsum := Finset.add_sum_erase Finset.univ f₂ (Finset.mem_univ (some i))
            have hsum' :=
              Finset.add_sum_erase Finset.univ (clearAt f₂ (some i)) (Finset.mem_univ (some i))
            have heq : ∑ x ∈ Finset.univ.erase (some i), clearAt f₂ (some i) x =
                ∑ x ∈ Finset.univ.erase (some i), f₂ x :=
              Finset.sum_congr rfl fun x hx => clearAt_of_ne _ (Finset.mem_erase.mp hx).1
            rw [clearAt_self, zero_add, heq] at hsum'
            omega
          obtain ⟨i₀, hi₀⟩ := h0
          have hi_ne : some i ≠ some i₀ := fun h => by
            have := Option.some.inj h; subst this; omega
          have hk1_lt_b : k₁ < totalTroops (clearAt f₂ (some i)) := by
            have hle := Finset.single_le_sum (f := clearAt f₂ (some i))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ (some i₀))
            rw [clearAt_of_ne _ hi_ne.symm] at hle
            rw [totalTroops_eq_sum]; omega
          exact hkill_c (clearAt f₂ (some i)) (by rw [clearAt_of_ne _ (by simp), h2c])
            (by omega) (by omega) hk1_lt_b
    · push Not at hL
      exact .pass hL ⟨none, hR_vuln_c⟩
        (hkill_c f₂ h2c (by omega) (by omega) (by omega))
  · simp only [↓reduceIte] at hterr
    exact hkill_c f₂ h2c hterr (by omega) (by omega)

/-- On any star graph `K_{1, k}` (`k ≥ 1`), Raj has a drawing strategy for every troop budget `T`
(`main.tex:114`). -/
theorem raj_drawingStrategy_starGraph {k : ℕ} (hk : 1 ≤ k) (T : ℕ) :
    HasDrawingStrategy (starGraph k) T T .raj := by
  by_cases hT0 : T = 0
  · subst hT0; exact drawingStrategy_zero_troops (starGraph k) .raj
  · have hTpos : 0 < T := Nat.pos_of_ne_zero hT0
    refine .moveOpp ⟨by simp [hTpos], none, rfl, rfl⟩ fun u k₁ _ hk₁ => ?_
    simp only [Player.other_raj, budgetOf_lata] at hk₁
    rw [legalTroops_false_iff] at hk₁
    obtain ⟨hk1_pos, hk1_le⟩ := hk₁
    simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
      applyBudgetRaj_lata]
    cases u with
    | some i =>
        refine .moveOwn none T (by simp [isEmptyVertex_iff, placeAt_apply])
          (by simp only [budgetOf_raj]; rw [legalTroops_false_iff]; omega) ?_
        simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
          applyBudgetRaj_raj, Nat.sub_self]
        refine placement_raj_done_any_fa (Q := fun f₁' => f₁' none = 0)
          (fun f₁' v a h1c hv _ _ => by
            have hvc : v ≠ none := fun h => by
              subst v; have := hv.2; simp [placeAt_self] at this; omega
            rw [placeAt_of_ne _ hvc.symm, h1c])
          (fun f₁' h1c htot fa =>
            attackGoal_raj_dom_stack (G := starGraph k) (c := none)
              (fun _ h => Or.inl ⟨rfl, h⟩) hTpos f₁' h1c htot fa)
          (placeAt (fun _ => 0) (some i) k₁) (T - k₁) .lata none (by simp [placeAt_apply])
          (by rw [totalTroops_placeAt_zero]; omega)
    | none =>
        by_cases hk1_eq : k₁ = T
        · subst k₁
          set i0 : Fin k := ⟨0, by omega⟩
          refine .moveOwn (some i0) T (by simp [isEmptyVertex_iff, placeAt_apply])
            (by simp only [budgetOf_raj]; rw [legalTroops_false_iff]; omega) ?_
          simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
            applyBudgetRaj_raj, Nat.sub_self]
          refine .pass (fun ⟨h, _⟩ => by simp at h) (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
          have hnoL : ∀ v, ¬ IsVulnerableTo (starGraph k) .lata
              (placeAt (fun _ => 0) none T) (placeAt (fun _ => 0) (some i0) T) v := by
            intro v hv
            cases v with
            | none => have := hv.1; simp [placeAt_apply] at this
            | some j =>
                by_cases hj : j = i0
                · subst hj; have h2 := hv.2
                  rw [starGraph_neighborSum_some] at h2; simp [placeAt_self] at h2
                · have := hv.1; simp [placeAt_apply, hj] at this
          have hnoR : ∀ v, ¬ IsVulnerableTo (starGraph k) .raj
              (placeAt (fun _ => 0) none T) (placeAt (fun _ => 0) (some i0) T) v := by
            intro v hv
            cases v with
            | none =>
                have h2 := hv.2
                rw [starGraph_neighborSum_none _ (by simp [placeAt_apply]),
                  totalTroops_placeAt_zero] at h2
                simp [placeAt_self] at h2
            | some j => have := hv.1; simp [placeAt_apply] at this
          refine .done hnoL hnoR ?_
          rw [boardOutcome_eq_ite, territories_placeAt_zero _ hTpos,
            territories_placeAt_zero _ hTpos, totalTroops_placeAt_zero, totalTroops_placeAt_zero]
          simp
        · have hk1_lt : k₁ < T := by omega
          -- Once `tr = 0` on Lata's turn, either `fp = some .raj` or `fp = none` with `tL ≤ tR`
          have hraj_done : ∀ (e : ℕ) (f₁ f₂ : Option (Fin k) → ℕ) (tl : ℕ)
              (fp : Option Player) (pp : Bool),
              emptyVertexCount f₁ f₂ = e →
              f₁ none = k₁ → f₂ none = 0 →
              totalTroops f₁ + tl ≤ T → totalTroops f₂ = T →
              (∃ i₀ : Fin k, k₁ < f₂ (some i₀)) →
              (fp = none ∨ fp = some .raj) →
              (pp = false ∨ fp = some .raj) →
              (fp = none → territories f₁ ≤ territories f₂) →
              territories f₁ + min e tl ≤ territories f₂ + 1 →
              PlacementGoal (starGraph k) false
                (fun a b => boardOutcome a b ≠ .lataWin) .raj .lata fp pp f₁ f₂ tl 0 := by
            intro e
            induction e using Nat.strong_induction_on with
            | ind e ih =>
              intro f₁ f₂ tl fp pp he h1c h2c h1tot h2tot h0 hfp hpp hfp0 hinv
              have hnoR : ¬ CanPlace f₁ f₂ (budgetOf .raj tl 0) := fun ⟨h, _⟩ => by
                simp at h
              by_cases hcanL : CanPlace f₁ f₂ (budgetOf .lata tl 0)
              · refine .moveOpp hcanL fun v kv hv hkv => ?_
                simp only [Player.other_raj, budgetOf_lata] at hkv
                rw [legalTroops_false_iff] at hkv
                obtain ⟨hkv_pos, hkv_le⟩ := hkv
                simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata,
                  applyBudgetLata_lata, applyBudgetRaj_lata]
                have hv_ne : v ≠ none := fun h => by subst v; have := hv.1; omega
                have he' : emptyVertexCount (placeAt f₁ v kv) f₂ = e - 1 := by
                  rw [emptyVertexCount_eq_card_filter] at he ⊢
                  have hmem : v ∈ Finset.univ.filter (fun u => f₁ u = 0 ∧ f₂ u = 0) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.1, hv.2⟩
                  have hfilt : (Finset.univ.filter fun u =>
                        placeAt f₁ v kv u = 0 ∧ f₂ u = 0) =
                      (Finset.univ.filter fun u => f₁ u = 0 ∧ f₂ u = 0).erase v := by
                    ext u
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                    by_cases hu : u = v
                    · subst hu; simp [placeAt_self]; omega
                    · simp [hu, placeAt_of_ne _ hu]
                  rw [hfilt, Finset.card_erase_of_mem hmem, he]
                have he_pos : 0 < e := by
                  rw [← he]
                  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr
                    ⟨Finset.mem_univ v, hv.1, hv.2⟩⟩
                have ht1' : territories (placeAt f₁ v kv) = territories f₁ + 1 := by
                  rw [territories_eq_card_filter, territories_eq_card_filter]
                  have hnotmem : v ∉ Finset.univ.filter (fun u => 0 < f₁ u) := by simp [hv.1]
                  have hfilt : (Finset.univ.filter fun u => 0 < placeAt f₁ v kv u) =
                      insert v (Finset.univ.filter fun u => 0 < f₁ u) := by
                    ext u
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                    by_cases hu : u = v
                    · subst hu; simp [placeAt_self]; omega
                    · simp [hu, placeAt_of_ne _ hu]
                  rw [hfilt, Finset.card_insert_of_notMem hnotmem]
                have hs1' : totalTroops (placeAt f₁ v kv) + (tl - kv) ≤ T := by
                  rw [totalTroops_placeAt_of_zero _ hv.1]; omega
                -- Raj immediately passes, recording `fp.or (some .raj) = some .raj`
                have hfp' : fp.or (some .raj) = some .raj := by
                  rcases hfp with rfl | rfl <;> rfl
                refine .pass (fun ⟨h, _⟩ => by simp at h) ?_
                rw [hfp']
                exact ih (e - 1) (by omega) (placeAt f₁ v kv) f₂ (tl - kv) (some .raj) true he'
                  (by rw [placeAt_of_ne _ hv_ne.symm, h1c]) h2c hs1' h2tot h0
                  (Or.inr rfl) (Or.inr rfl) (fun h => by cases h) (by omega)
              · cases pp
                · refine .pass hcanL (.toAttack hnoR ?_)
                  rcases hfp with rfl | rfl
                  · exact star_raj_attack_win hk1_pos hk1_lt h1c h2c (by omega) h2tot h0
                      (by simpa using hfp0 rfl)
                  · exact star_raj_attack_win hk1_pos hk1_lt h1c h2c (by omega) h2tot h0
                      (by simp; omega)
                · have hfpR : fp = some .raj := hpp.resolve_left (by decide)
                  subst hfpR
                  exact .toAttack hcanL (star_raj_attack_win hk1_pos hk1_lt h1c h2c
                    (by omega) h2tot h0 (by simp; omega))
          -- Main loop on Lata's turn while `0 < tr` and `fp = none, pp = false`
          have hloop : ∀ (e : ℕ) (f₁ f₂ : Option (Fin k) → ℕ) (tl tr : ℕ),
              emptyVertexCount f₁ f₂ = e →
              f₁ none = k₁ → f₂ none = 0 →
              totalTroops f₁ + tl ≤ T → totalTroops f₂ + tr = T →
              (∃ i₀ : Fin k, k₁ < f₂ (some i₀)) →
              0 < tl → 0 < tr → 2 ≤ e → tl ≤ tr + 1 →
              territories f₁ = territories f₂ →
              PlacementGoal (starGraph k) false
                (fun a b => boardOutcome a b ≠ .lataWin) .raj .lata none false f₁ f₂ tl tr := by
            intro e
            induction e using Nat.strong_induction_on with
            | ind e ih =>
              intro f₁ f₂ tl tr he h1c h2c h1tot h2tot h0 htl_pos htr_pos he2 htl_le hterr
              obtain ⟨u_w, hu_w⟩ := Finset.card_pos.mp (by omega : 0 < emptyVertexCount f₁ f₂)
              rcases Finset.mem_filter.mp hu_w with ⟨_, huw1, huw2⟩
              refine .moveOpp ⟨by simp; omega, u_w, huw1, huw2⟩ fun v kv hv hkv => ?_
              simp only [Player.other_raj, budgetOf_lata] at hkv
              rw [legalTroops_false_iff] at hkv
              obtain ⟨hkv_pos, hkv_le⟩ := hkv
              simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata,
                applyBudgetLata_lata, applyBudgetRaj_lata]
              have hv_ne : v ≠ none := fun h => by subst v; have := hv.1; omega
              have he1 : emptyVertexCount (placeAt f₁ v kv) f₂ = e - 1 := by
                rw [emptyVertexCount_eq_card_filter] at he ⊢
                have hmem : v ∈ Finset.univ.filter (fun u => f₁ u = 0 ∧ f₂ u = 0) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.1, hv.2⟩
                have hfilt : (Finset.univ.filter fun u =>
                      placeAt f₁ v kv u = 0 ∧ f₂ u = 0) =
                    (Finset.univ.filter fun u => f₁ u = 0 ∧ f₂ u = 0).erase v := by
                  ext u
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                  by_cases hu : u = v
                  · subst hu; simp [placeAt_self]; omega
                  · simp [hu, placeAt_of_ne _ hu]
                rw [hfilt, Finset.card_erase_of_mem hmem, he]
              have ht1' : territories (placeAt f₁ v kv) = territories f₁ + 1 := by
                rw [territories_eq_card_filter, territories_eq_card_filter]
                have hnotmem : v ∉ Finset.univ.filter (fun u => 0 < f₁ u) := by simp [hv.1]
                have hfilt : (Finset.univ.filter fun u => 0 < placeAt f₁ v kv u) =
                    insert v (Finset.univ.filter fun u => 0 < f₁ u) := by
                  ext u
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                  by_cases hu : u = v
                  · subst hu; simp [placeAt_self]; omega
                  · simp [hu, placeAt_of_ne _ hu]
                rw [hfilt, Finset.card_insert_of_notMem hnotmem]
              have hs1' : totalTroops (placeAt f₁ v kv) + (tl - kv) ≤ T := by
                rw [totalTroops_placeAt_of_zero _ hv.1]; omega
              obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp
                (by omega : 0 < emptyVertexCount (placeAt f₁ v kv) f₂)
              rcases Finset.mem_filter.mp hw_mem with ⟨_, hw1, hw2⟩
              have hw_ne : w ≠ none := fun h => by
                subst w; rw [placeAt_of_ne _ hv_ne.symm, h1c] at hw1; omega
              have hraj_step : ∀ (a : ℕ), 0 < a → a ≤ tr →
                  territories (placeAt f₂ w a) = territories f₂ + 1 ∧
                  totalTroops (placeAt f₂ w a) + (tr - a) = T ∧
                  emptyVertexCount (placeAt f₁ v kv) (placeAt f₂ w a) = e - 2 ∧
                  (∃ i₀ : Fin k, k₁ < placeAt f₂ w a (some i₀)) := by
                intro a ha_pos ha_le
                refine ⟨?_, ?_, ?_, ?_⟩
                · rw [territories_eq_card_filter, territories_eq_card_filter]
                  have hnotmem : w ∉ Finset.univ.filter (fun u => 0 < f₂ u) := by simp [hw2]
                  have hfilt : (Finset.univ.filter fun u => 0 < placeAt f₂ w a u) =
                      insert w (Finset.univ.filter fun u => 0 < f₂ u) := by
                    ext u
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                    by_cases hu : u = w
                    · subst hu; simp [placeAt_self, ha_pos]
                    · simp [hu, placeAt_of_ne _ hu]
                  rw [hfilt, Finset.card_insert_of_notMem hnotmem]
                · rw [totalTroops_placeAt_of_zero _ hw2]; omega
                · rw [emptyVertexCount_eq_card_filter] at he1 ⊢
                  have hfilt : (Finset.univ.filter fun u =>
                        placeAt f₁ v kv u = 0 ∧ placeAt f₂ w a u = 0) =
                      (Finset.univ.filter fun u =>
                        placeAt f₁ v kv u = 0 ∧ f₂ u = 0).erase w := by
                    ext u
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                    by_cases hu : u = w
                    · subst hu; simp [placeAt_self]; omega
                    · simp [hu, placeAt_of_ne _ hu]
                  rw [hfilt, Finset.card_erase_of_mem hw_mem, he1]; omega
                · obtain ⟨i₀, hi₀⟩ := h0
                  refine ⟨i₀, ?_⟩
                  have hne : some i₀ ≠ w := fun h => by subst h; omega
                  rw [placeAt_of_ne _ hne]; exact hi₀
              by_cases htl0 : tl - kv = 0
              · obtain ⟨ht2', hs2', _, h0'⟩ := hraj_step tr htr_pos le_rfl
                refine .moveOwn w tr ⟨hw1, hw2⟩
                  (by simp only [budgetOf_raj]; rw [legalTroops_false_iff]; omega) ?_
                simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj,
                  applyBudgetLata_raj, applyBudgetRaj_raj, Nat.sub_self]
                have hnoL : ¬ CanPlace (placeAt f₁ v kv) (placeAt f₂ w tr)
                    (budgetOf .lata (tl - kv) 0) := fun ⟨h, _⟩ => by
                  simp [htl0] at h
                have hnoR : ¬ CanPlace (placeAt f₁ v kv) (placeAt f₂ w tr)
                    (budgetOf .raj (tl - kv) 0) := fun ⟨h, _⟩ => by
                  simp at h
                refine .pass hnoL (.toAttack hnoR ?_)
                exact star_raj_attack_win hk1_pos hk1_lt
                  (by rw [placeAt_of_ne _ hv_ne.symm, h1c])
                  (by rw [placeAt_of_ne _ hw_ne.symm, h2c])
                  (by omega) (by omega) h0' (by simp; omega)
              · by_cases hfin : e - 1 ≤ 2 ∨ tr = 1
                · obtain ⟨ht2', hs2', he2', h0'⟩ := hraj_step tr htr_pos le_rfl
                  refine .moveOwn w tr ⟨hw1, hw2⟩
                    (by simp only [budgetOf_raj]; rw [legalTroops_false_iff]; omega) ?_
                  simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj,
                    applyBudgetLata_raj, applyBudgetRaj_raj, Nat.sub_self]
                  exact hraj_done (e - 2) (placeAt f₁ v kv) (placeAt f₂ w tr) (tl - kv)
                    none false he2' (by rw [placeAt_of_ne _ hv_ne.symm, h1c])
                    (by rw [placeAt_of_ne _ hw_ne.symm, h2c]) hs1' (by omega) h0'
                    (Or.inl rfl) (Or.inl rfl) (fun _ => by omega) (by omega)
                · obtain ⟨ht2', hs2', he2', h0'⟩ := hraj_step 1 (by omega) (by omega)
                  refine .moveOwn w 1 ⟨hw1, hw2⟩
                    (by simp only [budgetOf_raj]; rw [legalTroops_false_iff]; omega) ?_
                  simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj,
                    applyBudgetLata_raj, applyBudgetRaj_raj]
                  exact ih (e - 2) (by omega) (placeAt f₁ v kv) (placeAt f₂ w 1)
                    (tl - kv) (tr - 1) he2' (by rw [placeAt_of_ne _ hv_ne.symm, h1c])
                    (by rw [placeAt_of_ne _ hw_ne.symm, h2c]) hs1' hs2' h0'
                    (by omega) (by omega) (by omega) (by omega) (by omega)
          -- Opening reply by Raj after Lata plays `k₁ < T` on `none`
          set i0 : Fin k := ⟨0, by omega⟩
          have he_init : ∀ a : ℕ, 0 < a →
              emptyVertexCount (placeAt (fun _ : Option (Fin k) => 0) none k₁)
                (placeAt (fun _ => 0) (some i0) a) = k - 1 := by
            intro a ha_pos
            rw [emptyVertexCount_eq_card_filter]
            have hfilt : (Finset.univ.filter fun u : Option (Fin k) =>
                  placeAt (fun _ => 0) none k₁ u = 0 ∧
                  placeAt (fun _ => 0) (some i0) a u = 0) =
                (Finset.univ.erase none).erase (some i0) := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
              by_cases hu1 : u = some i0
              · subst hu1; simp [placeAt_self]; omega
              · by_cases hu2 : u = none
                · subst hu2; simp [placeAt_self]; omega
                · simp [hu1, hu2, placeAt_of_ne _ hu1, placeAt_of_ne _ hu2]
            have hmem1 : (none : Option (Fin k)) ∈ Finset.univ := Finset.mem_univ _
            have hmem2 : (some i0 : Option (Fin k)) ∈ Finset.univ.erase none :=
              Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩
            rw [hfilt, Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1,
              Finset.card_univ, Fintype.card_option, Fintype.card_fin]
            omega
          by_cases hk2 : k ≤ 2 ∨ k₁ + 1 = T
          · refine .moveOwn (some i0) T (by simp [isEmptyVertex_iff, placeAt_apply])
              (by simp only [budgetOf_raj]; rw [legalTroops_false_iff]; omega) ?_
            simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
              applyBudgetRaj_raj, Nat.sub_self]
            exact hraj_done (k - 1) _ _ (T - k₁) none false (he_init T hTpos)
              (by simp [placeAt_self]) (by simp [placeAt_apply])
              (by rw [totalTroops_placeAt_zero]; omega)
              (totalTroops_placeAt_zero _ _) ⟨i0, by simp [placeAt_self, hk1_lt]⟩
              (Or.inl rfl) (Or.inl rfl)
              (fun _ => by
                rw [territories_placeAt_zero _ hk1_pos, territories_placeAt_zero _ hTpos])
              (by
                rw [territories_placeAt_zero _ hk1_pos, territories_placeAt_zero _ hTpos]
                rcases hk2 with h | h <;> omega)
          · refine .moveOwn (some i0) (k₁ + 1) (by simp [isEmptyVertex_iff, placeAt_apply])
              (by simp only [budgetOf_raj]; rw [legalTroops_false_iff]; omega) ?_
            simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
              applyBudgetRaj_raj]
            exact hloop (k - 1) _ _ (T - k₁) (T - (k₁ + 1)) (he_init (k₁ + 1) (by omega))
              (by simp [placeAt_self]) (by simp [placeAt_apply])
              (by rw [totalTroops_placeAt_zero]; omega)
              (by rw [totalTroops_placeAt_zero]; omega) ⟨i0, by simp [placeAt_self]⟩
              (by omega) (by omega) (by omega) (by omega)
              (by rw [territories_placeAt_zero _ hk1_pos, territories_placeAt_zero _ (by omega)])

end

end Papers.arxiv_2406_05742
