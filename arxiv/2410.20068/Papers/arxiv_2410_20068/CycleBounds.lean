module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juntong Chen, Johannes Schmidt-Hieber,
   Claire Donnat, Olga Klopp, "Understanding the Effect of GCN Convolutions in Regression
   Tasks", arXiv:2410.20068 (v2), https://arxiv.org/abs/2410.20068v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2410_20068.WalkAnalysis

/-!
# Attached-Cycle Variance Lower Bounds (Propositions 3 and 3')

This module formalizes the attached-cycle node variance lower bounds of Section 4.1 and Appendices
C.3 and D of Chen, Schmidt-Hieber, Donnat, and Klopp (`arXiv:2410.20068v2`), together with an exact
equivalence between `HasAttachedCycle` and the paper's graph decomposition into an induced cycle
`cycleGraph r ≃g G.induce C` and a remainder `H` sharing only vertex `i` with no cross edges
between `C \ {i}` and `H \ {i}`.

## Main declarations

- `Papers.arxiv_2410_20068.hasAttachedCycle_of_decomposition`: constructs `HasAttachedCycle` from
  a cycle-remainder graph decomposition `(C, H)` with `cycleGraph r ≃g G.induce C`.
- `Papers.arxiv_2410_20068.hasAttachedCycle_iff_exists_cycle_decomposition`: equivalence between
  `HasAttachedCycle G i r` and the decomposition into `(C, H)`.
- `Papers.arxiv_2410_20068.prop_circle_lem`,
  `Papers.arxiv_2410_20068.prop_circle_lem_of_decomposition`: Proposition 3 lower bound
  $\mathbb{E}[(S^L \bm{\varepsilon})_i^2] \ge
  \left(\frac{3}{(d_i + 1)(r - 1)}\right)^2 1.5^{-2L}$.
- `Papers.arxiv_2410_20068.prop_circle_lem_gcn`,
  `Papers.arxiv_2410_20068.prop_circle_lem_gcn_of_decomposition`: Proposition 3' lower bound
  $\mathbb{E}[(T^L \bm{\varepsilon})_i^2] \ge
  \frac{3}{(d_i + 1)(r - 1)^2} 1.5^{-2L}$.

## Source correspondence

- Proposition 3 (`\label{circle-lem}`,
  `camera-ready.tex:274-279`, `585-592`) -> `hasAttachedCycle_iff_exists_cycle_decomposition`,
  `prop_circle_lem`, `prop_circle_lem_of_decomposition`
- Proposition 3' (`customthm{3'}`, `camera-ready.tex:639-653`) ->
  `prop_circle_lem_gcn`, `prop_circle_lem_gcn_of_decomposition`

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_20068

open Finset Matrix MeasureTheory SimpleGraph

section AttachedCycleEquivalence

private lemma fin_succ_mod_eq_add_one (m : ℕ) (k : Fin (m + 3)) :
    (⟨(k.val + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3)) = k + 1 := by
  ext
  simp [Fin.val_add]

private lemma neighborFinset_cycleVerts_eq_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (cycleVerts : Fin (m + 3) ↪ V)
    (hadj : ∀ k : Fin (m + 3),
      G.Adj (cycleVerts k) (cycleVerts ⟨(k.val + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩))
    (hdeg : ∀ k : Fin (m + 3), k.val ≠ 0 → G.degree (cycleVerts k) = 2)
    {k : Fin (m + 3)} (hk : k.val ≠ 0) :
    G.neighborFinset (cycleVerts k) = {cycleVerts (k + 1), cycleVerts (k - 1)} := by
  have hsucc : G.Adj (cycleVerts k) (cycleVerts (k + 1)) := by
    simpa [fin_succ_mod_eq_add_one m k] using hadj k
  have hpred : G.Adj (cycleVerts k) (cycleVerts (k - 1)) := by
    have h := hadj (k - 1)
    rw [fin_succ_mod_eq_add_one m (k - 1), sub_add_cancel] at h
    exact h.symm
  have hne : cycleVerts (k + 1) ≠ cycleVerts (k - 1) := by
    intro hEq
    have hkEq : k + 1 = k - 1 := cycleVerts.injective hEq
    have h2 : (1 : Fin (m + 3)) + 1 = 0 := by
      calc
        (1 : Fin (m + 3)) + 1 = (k + 1) - (k - 1) := by abel
        _ = 0 := by rw [hkEq, sub_self]
    have h2val : (((1 : Fin (m + 3)) + 1 : Fin (m + 3)) : ℕ) = 0 := congrArg Fin.val h2
    have h2mod : (1 + 1) % (m + 3) = 0 := by simpa [Fin.val_add] using h2val
    rw [Nat.mod_eq_of_lt (by omega)] at h2mod
    omega
  have hsub : {cycleVerts (k + 1), cycleVerts (k - 1)} ⊆ G.neighborFinset (cycleVerts k) := by
    intro v hv
    rw [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr hsucc
    · exact (G.mem_neighborFinset _ _).mpr hpred
  have hcard :
      (G.neighborFinset (cycleVerts k)).card ≤
        ({cycleVerts (k + 1), cycleVerts (k - 1)} : Finset V).card := by
    rw [G.card_neighborFinset_eq_degree, hdeg k hk, card_pair hne]
  exact (eq_of_subset_of_card_le hsub hcard).symm

/-- A decomposition of `G` into an induced cycle `cycleGraph r ≃g G.induce C` ($r \ge 3$) and a
remainder `H` meeting only at `i = C ∩ H` with no edges between `C \ {i}` and `H \ {i}` implies
`HasAttachedCycle G i r` (`\label{circle-lem}`, `camera-ready.tex:274-279`). -/
theorem hasAttachedCycle_of_decomposition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {i : V} {r : ℕ} (hr : 3 ≤ r) {C H : Set V}
    (hunion : C ∪ H = Set.univ) (hinter : C ∩ H = {i})
    (hnoedge : ∀ u ∈ C \ {i}, ∀ v ∈ H \ {i}, ¬G.Adj u v)
    (hiso : Nonempty (cycleGraph r ≃g G.induce C)) :
    HasAttachedCycle G i r := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨e⟩ := hiso
  have hiC : i ∈ C := by
    have hiCH : i ∈ C ∩ H := by
      rw [hinter]
      exact Set.mem_singleton i
    exact hiCH.1
  let k0 : Fin (m + 3) := e.symm ⟨i, hiC⟩
  let subC : ↥C ↪ V := ⟨Subtype.val, Subtype.coe_injective⟩
  let cycleVerts : Fin (m + 3) ↪ V :=
    ((Equiv.addRight k0).toEmbedding.trans e.toEquiv.toEmbedding).trans subC
  have hcycleVerts_apply : ∀ k : Fin (m + 3), cycleVerts k = (e (k + k0)).1 := fun _ ↦ rfl
  rw [hasAttachedCycle_def]
  refine ⟨hr, cycleVerts, ?_, ?_, ?_⟩
  · have h0 : (⟨0, by omega⟩ : Fin (m + 3)) + k0 = k0 := by
      ext
      simp
    rw [hcycleVerts_apply, h0]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hiC⟩)
  · intro k
    rw [hcycleVerts_apply, hcycleVerts_apply, fin_succ_mod_eq_add_one m k]
    have hadj_c : (cycleGraph (m + 3)).Adj (k + k0) (k + 1 + k0) := by
      rw [cycleGraph_adj']
      right
      have hdiff : k + 1 + k0 - (k + k0) = (1 : Fin (m + 3)) := by abel
      rw [hdiff]
      simp
    exact (e.map_rel_iff.mpr hadj_c : G.Adj (e (k + k0)).1 (e (k + 1 + k0)).1)
  · intro k hk
    set u : V := cycleVerts k
    have huC : u ∈ C := (e (k + k0)).2
    have hune : u ≠ i := by
      intro hui
      have h0 : cycleVerts k = cycleVerts ⟨0, by omega⟩ := by
        change u = cycleVerts ⟨0, by omega⟩
        rw [hui]
        have hz : (⟨0, by omega⟩ : Fin (m + 3)) + k0 = k0 := by
          ext
          simp
        rw [hcycleVerts_apply, hz]
        exact (congrArg Subtype.val (e.apply_symm_apply ⟨i, hiC⟩)).symm
      have hk0 : k = ⟨0, by omega⟩ := cycleVerts.injective h0
      exact hk (congrArg Fin.val hk0)
    have hmemC : ∀ v : V, G.Adj u v → v ∈ C := by
      intro v huv
      have hv_univ : v ∈ C ∪ H := by
        rw [hunion]
        exact Set.mem_univ v
      rcases hv_univ with hvC | hvH
      · exact hvC
      · by_cases hvi : v = i
        · exact hvi ▸ hiC
        · exfalso
          exact hnoedge u ⟨huC, hune⟩ v ⟨hvH, hvi⟩ huv
    let eqv : G.neighborSet u ≃ (G.induce C).neighborSet ⟨u, huC⟩ :=
      { toFun := fun v ↦ ⟨⟨v.1, hmemC v.1 v.2⟩, v.2⟩
        invFun := fun w ↦ ⟨w.1.1, w.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hdeg_ind : G.degree u = (G.induce C).degree ⟨u, huC⟩ := by
      rw [← G.card_neighborSet_eq_degree, ← (G.induce C).card_neighborSet_eq_degree]
      exact Fintype.card_congr eqv
    have hdeg_cyc : (G.induce C).degree ⟨u, huC⟩ = (cycleGraph (m + 3)).degree (k + k0) := by
      have heu : e (k + k0) = ⟨u, huC⟩ := rfl
      rw [← heu, ← (cycleGraph (m + 3)).card_neighborSet_eq_degree,
        ← (G.induce C).card_neighborSet_eq_degree]
      exact (Fintype.card_congr (e.mapNeighborSet (k + k0))).symm
    rw [hdeg_ind, hdeg_cyc, cycleGraph_degree_three_le]

/-- Equivalence between `HasAttachedCycle G i r` and decomposing `G` into an induced cycle
`cycleGraph r ≃g G.induce C` ($r \ge 3$) and a subgraph `H` meeting only at `i = C ∩ H` with
no edges connecting `C \ {i}` and `H \ {i}` (`\label{circle-lem}`, `camera-ready.tex:274-279`).
-/
theorem hasAttachedCycle_iff_exists_cycle_decomposition {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (r : ℕ) :
    HasAttachedCycle G i r ↔
      3 ≤ r ∧ ∃ C H : Set V,
        C ∪ H = Set.univ ∧ C ∩ H = {i} ∧
        (∀ u ∈ C \ {i}, ∀ v ∈ H \ {i}, ¬G.Adj u v) ∧
        Nonempty (cycleGraph r ≃g G.induce C) := by
  classical
  constructor
  · rw [hasAttachedCycle_def]
    rintro ⟨hr, cycleVerts, hzero, hadj, hdeg⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
    let C : Set V := Set.range cycleVerts
    let H : Set V := insert i Cᶜ
    refine ⟨hr, C, H, ?_, ?_, ?_, ?_⟩
    · ext v
      by_cases hv : v ∈ C <;> simp [H]
    · ext v
      simp only [H, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hvC, rfl | hvnotC⟩
        · rfl
        · exact (hvnotC hvC).elim
      · rintro rfl
        exact ⟨⟨⟨0, by omega⟩, hzero⟩, Or.inl rfl⟩
    · rintro u ⟨⟨k, rfl⟩, hui⟩ v ⟨hvH, hvi⟩ huv
      have hk : k.val ≠ 0 := by
        intro hk0
        apply hui
        rw [← hzero]
        exact congrArg cycleVerts (Fin.ext hk0)
      have hv_nb : v ∈ G.neighborFinset (cycleVerts k) := (G.mem_neighborFinset _ _).mpr huv
      rw [neighborFinset_cycleVerts_eq_pair cycleVerts hadj hdeg hk, mem_insert,
        mem_singleton] at hv_nb
      have hvC : v ∈ C := by
        rcases hv_nb with rfl | rfl
        · exact ⟨k + 1, rfl⟩
        · exact ⟨k - 1, rfl⟩
      rcases hvH with rfl | hvnotC
      · exact hvi rfl
      · exact hvnotC hvC
    · have hadj_iff : ∀ a b : Fin (m + 3),
          G.Adj (cycleVerts a) (cycleVerts b) ↔ (cycleGraph (m + 3)).Adj a b := by
        intro a b
        constructor
        · intro hab
          have hne : a ≠ b := by
            rintro rfl
            exact G.ne_of_adj hab rfl
          have hab_fin : b = a + 1 ∨ b = a - 1 := by
            by_cases ha : a.val ≠ 0
            · have hb_nb : cycleVerts b ∈ G.neighborFinset (cycleVerts a) :=
                (G.mem_neighborFinset _ _).mpr hab
              rw [neighborFinset_cycleVerts_eq_pair cycleVerts hadj hdeg ha, mem_insert,
                mem_singleton] at hb_nb
              rcases hb_nb with hEq | hEq
              · exact Or.inl (cycleVerts.injective hEq)
              · exact Or.inr (cycleVerts.injective hEq)
            · have hb0 : b.val ≠ 0 := by
                intro hb0
                exact hne (Fin.ext (by omega))
              have ha_nb : cycleVerts a ∈ G.neighborFinset (cycleVerts b) :=
                (G.mem_neighborFinset _ _).mpr hab.symm
              rw [neighborFinset_cycleVerts_eq_pair cycleVerts hadj hdeg hb0, mem_insert,
                mem_singleton] at ha_nb
              rcases ha_nb with hEq | hEq
              · right
                have ha_eq : a = b + 1 := cycleVerts.injective hEq
                rw [ha_eq]
                abel
              · left
                have ha_eq : a = b - 1 := cycleVerts.injective hEq
                rw [ha_eq]
                abel
          rw [cycleGraph_adj']
          rcases hab_fin with rfl | rfl
          · right
            have hdiff : a + 1 - a = (1 : Fin (m + 3)) := by abel
            rw [hdiff]
            simp
          · left
            have hdiff : a - (a - 1) = (1 : Fin (m + 3)) := by abel
            rw [hdiff]
            simp
        · intro hcyc
          rw [cycleGraph_adj'] at hcyc
          rcases hcyc with hdiff | hdiff
          · have hsub : a - b = (1 : Fin (m + 3)) := Fin.ext (by simpa using hdiff)
            have ha : a = 1 + b := sub_eq_iff_eq_add.mp hsub
            rw [ha, add_comm 1 b, ← fin_succ_mod_eq_add_one m b]
            exact (hadj b).symm
          · have hsub : b - a = (1 : Fin (m + 3)) := Fin.ext (by simpa using hdiff)
            have hb : b = 1 + a := sub_eq_iff_eq_add.mp hsub
            rw [hb, add_comm 1 a, ← fin_succ_mod_eq_add_one m a]
            exact hadj a
      exact ⟨{ toEquiv := Equiv.ofInjective cycleVerts cycleVerts.injective
               map_rel_iff' := by
                 intro a b
                 rw [SimpleGraph.induce_adj]
                 exact hadj_iff a b }⟩
  · rintro ⟨hr, C, H, hunion, hinter, hnoedge, hiso⟩
    exact hasAttachedCycle_of_decomposition hr hunion hinter hnoedge hiso

end AttachedCycleEquivalence

section AttachedCycleBounds

private def nextCycleIdx (r : ℕ) (hr : 3 ≤ r) (t : ℕ) (k : Fin r) (bit : Bool) : Fin r :=
  if t = 0 then
    if bit then ⟨r - 1, by omega⟩ else ⟨1, by omega⟩
  else
    if bit then
      if k.val = 1 then ⟨2, by omega⟩ else ⟨k.val - 1, by omega⟩
    else k

private lemma nextCycleIdx_val_pos (r : ℕ) (hr : 3 ≤ r) (t : ℕ) (k : Fin r) (bit : Bool)
    (hk : t ≠ 0 → 1 ≤ k.val) :
    1 ≤ (nextCycleIdx r hr t k bit).val := by
  by_cases ht : t = 0
  · simp only [nextCycleIdx, ht, ↓reduceIte]
    cases bit
    · simp
    · simp
      omega
  · have hk1 := hk ht
    simp only [nextCycleIdx, ht, ↓reduceIte]
    cases bit
    · simp
      omega
    · simp only [↓reduceIte]
      split_ifs
      · simp
      · simp
        omega

private lemma nextCycleIdx_injective (r : ℕ) (hr : 3 ≤ r) (t : ℕ) (k : Fin r)
    (hk : t ≠ 0 → 1 ≤ k.val) {b₁ b₂ : Bool}
    (hEq : nextCycleIdx r hr t k b₁ = nextCycleIdx r hr t k b₂) :
    b₁ = b₂ := by
  have hval := congrArg Fin.val hEq
  by_cases ht : t = 0
  · simp only [nextCycleIdx, ht, ↓reduceIte] at hval
    cases b₁ <;> cases b₂ <;> simp at hval ⊢ <;> omega
  · have hk1 := hk ht
    simp only [nextCycleIdx, ht, ↓reduceIte, apply_ite Fin.val] at hval
    cases b₁ <;> cases b₂ <;> simp at hval ⊢
    · split_ifs at hval <;> omega
    · split_ifs at hval <;> omega

private lemma nextCycleIdx_step_rel (r : ℕ) (hr : 3 ≤ r) (t : ℕ) (k : Fin r) (bit : Bool)
    (h0 : t = 0 → k.val = 0) (hk : t ≠ 0 → 1 ≤ k.val) :
    let k' := nextCycleIdx r hr t k bit
    k' = k ∨
      k' = ⟨(k.val + 1) % r, Nat.mod_lt _ (by omega)⟩ ∨
      k = ⟨(k'.val + 1) % r, Nat.mod_lt _ (by omega)⟩ := by
  have hk_lt : k.val < r := k.isLt
  by_cases ht : t = 0
  · have hk0 := h0 ht
    subst ht
    cases bit
    · right
      left
      ext
      simp [nextCycleIdx, hk0, Nat.mod_eq_of_lt (by omega : 1 < r)]
    · right
      right
      ext
      have hrmod : (r - 1 + 1) % r = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp [nextCycleIdx, hk0, hrmod]
  · have hk1 := hk ht
    cases bit
    · left
      simp [nextCycleIdx, ht]
    · by_cases h1 : k.val = 1
      · right
        left
        ext
        simp [nextCycleIdx, ht, h1, Nat.mod_eq_of_lt (by omega : 2 < r)]
      · right
        right
        ext
        have hmod : (k.val - 1 + 1) % r = k.val := by
          rw [Nat.sub_add_cancel hk1, Nat.mod_eq_of_lt hk_lt]
        simp [nextCycleIdx, ht, h1, hmod]

private def cycleIdxAux (r : ℕ) (hr : 3 ≤ r) {L : ℕ} (b : Fin L → Bool) :
    ∀ n : ℕ, n ≤ L → Fin r
  | 0, _ => ⟨0, by omega⟩
  | n + 1, hn =>
    nextCycleIdx r hr n (cycleIdxAux r hr b n (Nat.le_of_succ_le hn))
      (b ⟨n, Nat.lt_of_succ_le hn⟩)

private lemma cycleIdxAux_val_pos (r : ℕ) (hr : 3 ≤ r) {L : ℕ} (b : Fin L → Bool) :
    ∀ (n : ℕ) (hn : n ≤ L), n ≠ 0 → 1 ≤ (cycleIdxAux r hr b n hn).val
  | 0, _, hne => (hne rfl).elim
  | n + 1, hn, _ => by
    simp only [cycleIdxAux]
    exact nextCycleIdx_val_pos r hr n _ _ fun hn0 ↦
      cycleIdxAux_val_pos r hr b n (Nat.le_of_succ_le hn) hn0

private def cycleIdxWalk (r : ℕ) (hr : 3 ≤ r) {L : ℕ} (b : Fin L → Bool)
    (t : Fin (L + 1)) : Fin r :=
  cycleIdxAux r hr b t.val (Fin.is_le t)

private lemma cycleIdxWalk_zero (r : ℕ) (hr : 3 ≤ r) {L : ℕ} (b : Fin L → Bool) :
    cycleIdxWalk r hr b 0 = ⟨0, by omega⟩ := rfl

private lemma cycleIdxWalk_succ (r : ℕ) (hr : 3 ≤ r) {L : ℕ} (b : Fin L → Bool) (t : Fin L) :
    cycleIdxWalk r hr b t.succ =
      nextCycleIdx r hr t.val (cycleIdxWalk r hr b t.castSucc) (b t) := rfl

private lemma cycleIdxWalk_val_pos (r : ℕ) (hr : 3 ≤ r) {L : ℕ} (b : Fin L → Bool)
    (t : Fin (L + 1)) (ht : t.val ≠ 0) :
    1 ≤ (cycleIdxWalk r hr b t).val :=
  cycleIdxAux_val_pos r hr b t.val (Fin.is_le t) ht

private lemma cycleIdxAux_eq_of_walk_eq (r : ℕ) (hr : 3 ≤ r) {L : ℕ}
    {b₁ b₂ : Fin L → Bool} (hEq : cycleIdxWalk r hr b₁ = cycleIdxWalk r hr b₂) :
    ∀ (n : ℕ) (hn : n < L), b₁ ⟨n, hn⟩ = b₂ ⟨n, hn⟩ := by
  intro n hn
  let t : Fin L := ⟨n, hn⟩
  have hcast : cycleIdxWalk r hr b₁ t.castSucc = cycleIdxWalk r hr b₂ t.castSucc :=
    congrFun hEq t.castSucc
  have hsucc : cycleIdxWalk r hr b₁ t.succ = cycleIdxWalk r hr b₂ t.succ :=
    congrFun hEq t.succ
  rw [cycleIdxWalk_succ, cycleIdxWalk_succ, ← hcast] at hsucc
  exact nextCycleIdx_injective r hr t.val (cycleIdxWalk r hr b₁ t.castSucc)
    (cycleIdxWalk_val_pos r hr b₁ t.castSucc) hsucc

private lemma cycleIdxWalk_injective (r : ℕ) (hr : 3 ≤ r) (L : ℕ) :
    Function.Injective (cycleIdxWalk r hr (L := L)) := by
  intro b₁ b₂ hEq
  funext ⟨n, hn⟩
  exact cycleIdxAux_eq_of_walk_eq r hr hEq n hn

private def cycleWalk {W : Type*} {r : ℕ} (hr : 3 ≤ r) (cycleVerts : Fin r ↪ W)
    {L : ℕ} (b : Fin L → Bool) (t : Fin (L + 1)) : W :=
  cycleVerts (cycleIdxWalk r hr b t)

private lemma cycleWalk_injective {W : Type*} {r : ℕ} (hr : 3 ≤ r) (cycleVerts : Fin r ↪ W)
    (L : ℕ) :
    Function.Injective (cycleWalk hr cycleVerts (L := L)) := by
  intro b₁ b₂ hEq
  apply cycleIdxWalk_injective r hr L
  funext t
  exact cycleVerts.injective (congrFun hEq t)

private lemma isAugWalk_cycleWalk {V : Type*} {G : SimpleGraph V} {i : V} {r : ℕ} (hr : 3 ≤ r)
    (cycleVerts : Fin r ↪ V) (hzero : cycleVerts ⟨0, by omega⟩ = i)
    (hadj : ∀ k : Fin r,
      G.Adj (cycleVerts k) (cycleVerts ⟨(k.val + 1) % r, Nat.mod_lt _ (by omega)⟩))
    {L : ℕ} (b : Fin L → Bool) :
    IsAugWalk G i (cycleWalk hr cycleVerts b (Fin.last L)) (cycleWalk hr cycleVerts b) := by
  rw [isAugWalk_iff]
  refine ⟨?_, rfl, ?_⟩
  · simp [cycleWalk, cycleIdxWalk_zero, hzero]
  · intro t
    have hrel := nextCycleIdx_step_rel r hr t.val
      (cycleIdxWalk r hr b t.castSucc) (b t)
      (fun ht0 ↦ by
        have h0 : t.castSucc = 0 := Fin.ext ht0
        simp [h0, cycleIdxWalk_zero])
      (cycleIdxWalk_val_pos r hr b t.castSucc)
    dsimp only at hrel
    set k := cycleIdxWalk r hr b t.castSucc
    set k' := nextCycleIdx r hr t.val k (b t)
    change cycleVerts k = cycleVerts k' ∨ G.Adj (cycleVerts k) (cycleVerts k')
    rcases hrel with hEq | hSucc | hPred
    · left
      rw [hEq]
    · right
      rw [hSucc]
      exact hadj k
    · right
      rw [hPred]
      exact (hadj k').symm

private lemma walkWeightS_cycleWalk {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {i : V} {r : ℕ} (hr : 3 ≤ r) (cycleVerts : Fin r ↪ V)
    (hzero : cycleVerts ⟨0, by omega⟩ = i)
    (hdeg : ∀ k : Fin r, k.val ≠ 0 → G.degree (cycleVerts k) = 2)
    {L : ℕ} (hL : 1 ≤ L) (b : Fin L → Bool) :
    walkWeightS G (cycleWalk hr cycleVerts b) =
      ((G.degree i : ℝ) + 1)⁻¹ * ((3 : ℝ)⁻¹) ^ (L - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  rw [walkWeightS_def, Fin.prod_univ_succ]
  have h0 : cycleWalk hr cycleVerts b (0 : Fin (m + 1)).castSucc = i := by
    simp [cycleWalk, cycleIdxWalk_zero, hzero]
  rw [h0]
  congr 1
  have hcongr : ∀ s : Fin m,
      ((G.degree (cycleWalk hr cycleVerts b s.succ.castSucc) : ℝ) + 1)⁻¹ = (3 : ℝ)⁻¹ := by
    intro s
    have hpos : (cycleIdxWalk r hr b s.succ.castSucc).val ≠ 0 := by
      have h1 := cycleIdxWalk_val_pos r hr b s.succ.castSucc (by simp)
      omega
    have hdegs := hdeg (cycleIdxWalk r hr b s.succ.castSucc) hpos
    rw [cycleWalk, hdegs]
    norm_num
  rw [Nat.succ_sub_one]
  calc
    ∏ s : Fin m, ((G.degree (cycleWalk hr cycleVerts b s.succ.castSucc) : ℝ) + 1)⁻¹ =
        ∏ _s : Fin m, (3 : ℝ)⁻¹ := prod_congr rfl fun s _ ↦ hcongr s
    _ = (3 : ℝ)⁻¹ ^ m := by simp

private lemma exists_cycle_vertex_graphSageOp_pow_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {i : V} {r : ℕ}
    (hc : HasAttachedCycle G i r) {L : ℕ} (hL : 1 ≤ L) :
    3 ≤ r ∧ ∃ (cycleVerts : Fin r ↪ V) (k : Fin r), k.val ≠ 0 ∧ G.degree (cycleVerts k) = 2 ∧
      3 / (((G.degree i : ℝ) + 1) * ((r : ℝ) - 1)) * ((3 / 2 : ℝ)⁻¹) ^ L ≤
        (graphSageOp G ^ L) i (cycleVerts k) := by
  rw [hasAttachedCycle_def] at hc
  rcases hc with ⟨hr, cycleVerts, hzero, hadj, hdeg⟩
  let S : Finset (Fin r) := univ.erase ⟨0, by omega⟩
  have hS_card : S.card = r - 1 := by
    simp [S, card_erase_of_mem (mem_univ _)]
  have hS_nonempty : S.Nonempty := by
    refine ⟨⟨1, by omega⟩, ?_⟩
    simp [S]
  let endIdx (b : Fin L → Bool) : Fin r :=
    cycleIdxWalk r hr b (Fin.last L)
  have hend_mem : ∀ b : Fin L → Bool, endIdx b ∈ S := by
    intro b
    have hpos : 1 ≤ (endIdx b).val :=
      cycleIdxWalk_val_pos r hr b (Fin.last L) (by simp; omega)
    rw [mem_erase]
    refine ⟨?_, mem_univ _⟩
    intro heq0
    have hval0 : (endIdx b).val = 0 := congrArg Fin.val heq0
    omega
  have hsum_walks :
      ((2 : ℝ) ^ L) * (((G.degree i : ℝ) + 1)⁻¹ * ((3 : ℝ)⁻¹) ^ (L - 1)) ≤
        ∑ k ∈ S, (graphSageOp G ^ L) i (cycleVerts k) := by
    have hcard_bool : ((univ : Finset (Fin L → Bool)).card : ℝ) = (2 : ℝ) ^ L := by
      simp
    rw [← hcard_bool, ← nsmul_eq_mul, ← sum_const]
    have hfib :
        ∑ _b : Fin L → Bool, (((G.degree i : ℝ) + 1)⁻¹ * ((3 : ℝ)⁻¹) ^ (L - 1)) =
          ∑ k ∈ S, ∑ b ∈ univ.filter (fun b : Fin L → Bool ↦ endIdx b = k),
            walkWeightS G (cycleWalk hr cycleVerts b) := by
      rw [← sum_fiberwise_of_maps_to (fun b _ ↦ hend_mem b)]
      refine sum_congr rfl fun k _ ↦ sum_congr rfl fun b _ ↦ ?_
      exact (walkWeightS_cycleWalk hr cycleVerts hzero hdeg hL b).symm
    rw [hfib]
    refine sum_le_sum fun k _ ↦ ?_
    rw [graphSageOp_pow_eq_sum_augWalkFinset]
    have hsub :
        (univ.filter (fun b : Fin L → Bool ↦ endIdx b = k)).image (cycleWalk hr cycleVerts) ⊆
          augWalkFinset G L i (cycleVerts k) := by
      intro w hw
      rcases mem_image.mp hw with ⟨b, hb, rfl⟩
      simp only [mem_filter, mem_univ, true_and] at hb
      rw [mem_augWalkFinset_iff]
      have haug := isAugWalk_cycleWalk hr cycleVerts hzero hadj b
      simpa [cycleWalk, endIdx, hb] using haug
    rw [← sum_image (fun b₁ _ b₂ _ hEq ↦ cycleWalk_injective hr cycleVerts L hEq)]
    exact sum_le_sum_of_subset_of_nonneg hsub fun w _ _ ↦ walkWeightS_nonneg G w
  have hex :
      ∃ k ∈ S,
        (∑ k' ∈ S, (graphSageOp G ^ L) i (cycleVerts k')) / (S.card : ℝ) ≤
          (graphSageOp G ^ L) i (cycleVerts k) := by
    by_contra! hlt
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
      rw [hS_card]
      have : 1 ≤ r - 1 := by omega
      positivity
    have hsum_lt :
        ∑ k ∈ S, (graphSageOp G ^ L) i (cycleVerts k) <
          ∑ _k ∈ S, (∑ k' ∈ S, (graphSageOp G ^ L) i (cycleVerts k')) / (S.card : ℝ) :=
      sum_lt_sum_of_nonempty hS_nonempty hlt
    rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hS_pos)] at hsum_lt
    exact lt_irrefl _ hsum_lt
  rcases hex with ⟨k, hkS, hk_ge⟩
  have hk_ne : k.val ≠ 0 := by
    have hne0 : k ≠ ⟨0, by omega⟩ := (mem_erase.mp hkS).1
    intro hval0
    exact hne0 (Fin.ext hval0)
  refine ⟨hr, cycleVerts, k, hk_ne, hdeg k hk_ne, ?_⟩
  refine le_trans ?_ hk_ge
  have hS_cast : (S.card : ℝ) = (r : ℝ) - 1 := by
    rw [hS_card, Nat.cast_sub (by omega), Nat.cast_one]
  have hr_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  rw [hS_cast]
  refine (le_of_eq ?_).trans (div_le_div_of_nonneg_right hsum_walks (le_of_lt hr_pos))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  have hm1 : m + 1 - 1 = m := by omega
  rw [hm1]
  have hd_ne : ((G.degree i : ℝ) + 1) ≠ 0 := by positivity
  have hr_ne : (r : ℝ) - 1 ≠ 0 := ne_of_gt hr_pos
  rw [pow_succ (2 : ℝ) m, pow_succ ((3 / 2 : ℝ)⁻¹) m, inv_div, div_pow]
  field_simp [hd_ne, hr_ne]
  simp [one_div, inv_pow]

variable {V Ω : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Attached-cycle variance lower bound for GraphSAGE ($S^L$, Proposition 3): if `G` has an
attached cycle of length $r \ge 3$ at node $i$, then for any $L \ge 1$,
$\mathbb{E}[(S^L \bm{\varepsilon})_i^2] \ge \left(\frac{3}{(d_i + 1)(r - 1)}\right)^2 1.5^{-2L}$
(`camera-ready.tex:274-279`, `585-592`). -/
theorem prop_circle_lem [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) {i : V} {r : ℕ}
    (hc : HasAttachedCycle G i r) {L : ℕ} (hL : 1 ≤ L) :
    (3 / (((G.degree i : ℝ) + 1) * ((r : ℝ) - 1))) ^ 2 *
        (3 / 2 : ℝ) ^ (-(2 * (L : ℤ))) ≤
      ∫ ω, (((graphSageOp G ^ L) *ᵥ ε ω) i) ^ 2 ∂μ := by
  rw [expected_matrix_mul_noise_coord_sq hε (graphSageOp G ^ L) i]
  rcases exists_cycle_vertex_graphSageOp_pow_ge hc hL with ⟨hr, cycleVerts, k, _, _, hk_ge⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hpos : (0 : ℝ) ≤
      3 / (((G.degree i : ℝ) + 1) * ((r : ℝ) - 1)) * ((3 / 2 : ℝ)⁻¹) ^ L := by
    positivity
  have hsq :
      (3 / (((G.degree i : ℝ) + 1) * ((r : ℝ) - 1)) * ((3 / 2 : ℝ)⁻¹) ^ L) ^ 2 ≤
        ((graphSageOp G ^ L) i (cycleVerts k)) ^ 2 :=
    pow_le_pow_left₀ hpos hk_ge 2
  have hsingle :
      ((graphSageOp G ^ L) i (cycleVerts k)) ^ 2 ≤
        ∑ j : V, ((graphSageOp G ^ L) i j) ^ 2 :=
    single_le_sum (fun j _ ↦ sq_nonneg _) (mem_univ (cycleVerts k))
  refine (le_of_eq ?_).trans (hsq.trans hsingle)
  have hexp : -(2 * (L : ℤ)) = -((2 * L : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hexp, _root_.zpow_neg, zpow_natCast, inv_pow, mul_pow, mul_comm 2 L, pow_mul, inv_pow]

/-- Attached-cycle variance lower bound for GraphSAGE ($S^L$, Proposition 3) stated directly in
terms of the graph decomposition into an induced cycle `cycleGraph r ≃g G.induce C` and a
remainder `H` meeting only at `i`. -/
theorem prop_circle_lem_of_decomposition [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) {i : V} {r : ℕ} (hr : 3 ≤ r)
    {C H : Set V} (hunion : C ∪ H = Set.univ) (hinter : C ∩ H = {i})
    (hnoedge : ∀ u ∈ C \ {i}, ∀ v ∈ H \ {i}, ¬G.Adj u v)
    (hiso : Nonempty (cycleGraph r ≃g G.induce C)) {L : ℕ} (hL : 1 ≤ L) :
    (3 / (((G.degree i : ℝ) + 1) * ((r : ℝ) - 1))) ^ 2 *
        (3 / 2 : ℝ) ^ (-(2 * (L : ℤ))) ≤
      ∫ ω, (((graphSageOp G ^ L) *ᵥ ε ω) i) ^ 2 ∂μ :=
  prop_circle_lem hε (hasAttachedCycle_of_decomposition hr hunion hinter hnoedge hiso) hL

/-- Attached-cycle variance lower bound for GCN ($T^L$, Proposition 3'): if `G` has an attached
cycle of length $r \ge 3$ at node $i$, then for any $L \ge 1$,
$\mathbb{E}[(T^L \bm{\varepsilon})_i^2] \ge \frac{3}{(d_i + 1)(r - 1)^2} 1.5^{-2L}$
(`customthm{3'}`, `camera-ready.tex:639-653`). -/
theorem prop_circle_lem_gcn [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) {i : V} {r : ℕ}
    (hc : HasAttachedCycle G i r) {L : ℕ} (hL : 1 ≤ L) :
    3 / (((G.degree i : ℝ) + 1) * ((r : ℝ) - 1) ^ 2) *
        (3 / 2 : ℝ) ^ (-(2 * (L : ℤ))) ≤
      ∫ ω, (((gcnOp G ^ L) *ᵥ ε ω) i) ^ 2 ∂μ := by
  rw [expected_matrix_mul_noise_coord_sq hε (gcnOp G ^ L) i]
  rcases exists_cycle_vertex_graphSageOp_pow_ge hc hL with
    ⟨hr, cycleVerts, k, _, hdeg_k, hk_ge⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hpos : (0 : ℝ) ≤
      3 / (((G.degree i : ℝ) + 1) * ((r : ℝ) - 1)) * ((3 / 2 : ℝ)⁻¹) ^ L := by
    positivity
  have hsq :
      (3 / (((G.degree i : ℝ) + 1) * ((r : ℝ) - 1)) * ((3 / 2 : ℝ)⁻¹) ^ L) ^ 2 ≤
        ((graphSageOp G ^ L) i (cycleVerts k)) ^ 2 :=
    pow_le_pow_left₀ hpos hk_ge 2
  have hsingle :
      ((gcnOp G ^ L) i (cycleVerts k)) ^ 2 ≤
        ∑ j : V, ((gcnOp G ^ L) i j) ^ 2 :=
    single_le_sum (fun j _ ↦ sq_nonneg _) (mem_univ (cycleVerts k))
  refine le_trans ?_ hsingle
  rw [gcnOp_pow_apply, hdeg_k, mul_pow, div_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (G.degree i : ℝ) + 1),
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((2 : ℕ) : ℝ) + 1)]
  have hmul := mul_le_mul_of_nonneg_left hsq
    (div_nonneg (by positivity : (0 : ℝ) ≤ (G.degree i : ℝ) + 1)
      (by positivity : (0 : ℝ) ≤ ((2 : ℕ) : ℝ) + 1))
  refine (le_of_eq ?_).trans hmul
  have hd_ne : ((G.degree i : ℝ) + 1) ≠ 0 := by positivity
  have hr_ne : (r : ℝ) - 1 ≠ 0 := ne_of_gt hr_pos
  have hexp : -(2 * (L : ℤ)) = -((2 * L : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hexp, _root_.zpow_neg, zpow_natCast, inv_pow, mul_pow, mul_comm 2 L, pow_mul, inv_pow]
  field_simp [hd_ne, hr_ne]
  ring

/-- Attached-cycle variance lower bound for GCN ($T^L$, Proposition 3') stated directly in terms of
the graph decomposition into an induced cycle `cycleGraph r ≃g G.induce C` and a remainder `H`
meeting only at `i`. -/
theorem prop_circle_lem_gcn_of_decomposition [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) {i : V} {r : ℕ} (hr : 3 ≤ r)
    {C H : Set V} (hunion : C ∪ H = Set.univ) (hinter : C ∩ H = {i})
    (hnoedge : ∀ u ∈ C \ {i}, ∀ v ∈ H \ {i}, ¬G.Adj u v)
    (hiso : Nonempty (cycleGraph r ≃g G.induce C)) {L : ℕ} (hL : 1 ≤ L) :
    3 / (((G.degree i : ℝ) + 1) * ((r : ℝ) - 1) ^ 2) *
        (3 / 2 : ℝ) ^ (-(2 * (L : ℤ))) ≤
      ∫ ω, (((gcnOp G ^ L) *ᵥ ε ω) i) ^ 2 ∂μ :=
  prop_circle_lem_gcn hε (hasAttachedCycle_of_decomposition hr hunion hinter hnoedge hiso) hL

end AttachedCycleBounds

end Papers.arxiv_2410_20068
