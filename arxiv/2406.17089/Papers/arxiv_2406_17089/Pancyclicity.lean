module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir I. Benediktovich, "Spectral
   conditions of pancyclicity for t-tough graphs", arXiv:2406.17089,
   https://arxiv.org/abs/2406.17089. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17089.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bondy's Pancyclicity Theorem (1971) for arXiv:2406.17089

This module proves Bondy's pancyclicity theorem (J. A. Bondy, *Pancyclic graphs, I*,
J. Combin. Theory 11 (1971), 80–84, reference `[8]` in `arXiv:2406.17089`) in strict edge-count
form: every finite Hamiltonian simple graph of order `n ≥ 3` with `n^2 < 4 |E(G)|` is pancyclic.

## Main results

* `Papers.arxiv_2406_17089.isPancyclic_of_isHamiltonian_of_sq_lt_four_mul_card_edgeFinset`:
  Bondy's pancyclicity theorem (`n^2 < 4 m` + Hamiltonian implies pancyclic).
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2406_17089

/-! ### 1. Cycle Embedding and Vertex-Deletion Edge Counting Helpers -/

section Helpers

variable {V : Type*}

/-- Produce a simple cycle of length `l ≥ 3` in `G` from an injective map `f : Fin l → V` sending
cyclic neighbors `i` and `i + 1` to adjacent vertices of `G`. -/
private lemma exists_cycle_of_inj_cycleMap {G : SimpleGraph V} {l : ℕ} (hl : 3 ≤ l)
    (f : Fin l → V) (hf : Function.Injective f)
    (hstep : ∀ i : Fin l, G.Adj (f i) (f ⟨(i.val + 1) % l, Nat.mod_lt _ (by omega)⟩)) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = l := by
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 2 := ⟨l - 2, by omega⟩
  have hadj_succ : ∀ a : Fin (l' + 2), G.Adj (f a) (f (a + 1)) := fun a ↦ by
    have ha : (a + 1 : Fin (l' + 2)) = ⟨(a.val + 1) % (l' + 2), Nat.mod_lt _ (by omega)⟩ := by
      ext; simp [Fin.val_add]
    simpa only [ha] using hstep a
  let hom : cycleGraph (l' + 2) →g G :=
    ⟨f, fun {a b} hab ↦ by
      rw [cycleGraph_adj] at hab
      rcases hab with h1 | h1
      · have hb : a = b + 1 := by
          calc a = (a - b) + b := by abel
            _ = 1 + b := by rw [h1]
            _ = b + 1 := add_comm _ _
        rw [hb]; exact (hadj_succ b).symm
      · have hb : b = a + 1 := by
          calc b = (b - a) + a := by abel
            _ = 1 + a := by rw [h1]
            _ = a + 1 := add_comm _ _
        rw [hb]; exact hadj_succ a⟩
  obtain ⟨a, c, hc⟩ := (SimpleGraph.isHamiltonian_cycleGraph hl) (by simp)
  exact ⟨hom a, c.map hom, hc.isCycle.map hf, by rw [Walk.length_map]; simpa using hc.length_eq⟩

/-- Deleting a single vertex `x` reduces the edge count by `G.degree x`. -/
private lemma card_edgeFinset_induce_compl_singleton_add_degree
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V)
    [Fintype ↑({x}ᶜ : Set V)] [DecidableRel (G.induce ({x}ᶜ : Set V)).Adj] :
    (G.induce ({x}ᶜ : Set V)).edgeFinset.card + G.degree x = G.edgeFinset.card := by
  classical
  let eOut : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ x ∉ e
  let eInc : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ x ∈ e
  have hpart : eOut.card + eInc.card = G.edgeFinset.card := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (p := fun e ↦ x ∈ e)
  have hInc : eInc.card = G.degree x := by
    rw [← G.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun y _ ↦ s(x, y)) (fun y hy ↦ ?_) (fun y₁ _ y₂ _ h ↦ ?_)
      (fun e he ↦ ?_)
    · rw [mem_neighborFinset] at hy
      rw [mem_filter, mem_edgeFinset]
      exact ⟨hy, Sym2.mem_mk_left x y⟩
    · rcases Sym2.eq_iff.mp h with ⟨_, hy⟩ | ⟨rfl, hy⟩
      · exact hy
      · exact hy
    · rw [mem_filter, mem_edgeFinset] at he
      induction e using Sym2.ind with
      | h a b =>
        rw [Sym2.mem_iff] at he
        rcases he.2 with rfl | rfl
        · exact ⟨b, by rw [mem_neighborFinset]; exact he.1, rfl⟩
        · exact ⟨a, by rw [mem_neighborFinset]; exact he.1.symm, Sym2.eq_swap⟩
  have hOut : (G.induce ({x}ᶜ : Set V)).edgeFinset.card = eOut.card := by
    refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) (fun e he ↦ ?_)
      (fun e₁ _ e₂ _ h ↦ Sym2.map.injective Subtype.val_injective h) (fun e he ↦ ?_)
    · rw [mem_edgeFinset] at he
      rw [mem_filter, mem_edgeFinset]
      induction e using Sym2.ind with
      | h a b =>
        refine ⟨he, ?_⟩
        change x ∉ s(a.1, b.1)
        rw [Sym2.mem_iff, not_or]
        exact ⟨Ne.symm a.2, Ne.symm b.2⟩
    · rw [mem_filter, mem_edgeFinset] at he
      induction e using Sym2.ind with
      | h a b =>
        rw [Sym2.mem_iff, not_or] at he
        have ha : a ∈ ({x}ᶜ : Set V) := fun h ↦ he.2.1 h.symm
        have hb : b ∈ ({x}ᶜ : Set V) := fun h ↦ he.2.2 h.symm
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), mem_edgeFinset.mpr he.1, rfl⟩
  rw [hOut, ← hInc, hpart]

/-- Extract a cycle bijection `Fin n ≃ V` from a Hamiltonian cycle `c` of length `n = card V`. -/
private lemma cycle_equiv_of_isHamiltonianCycle [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u : V} {c : G.Walk u u} (hc : c.IsHamiltonianCycle)
    [NeZero (Fintype.card V)] :
    ∃ f : Fin (Fintype.card V) ≃ V,
      ∀ i : Fin (Fintype.card V), G.Adj (f i) (f (i + 1)) := by
  set n := Fintype.card V
  have hlen : c.length = n := hc.length_eq
  have hn3 : 3 ≤ n := hlen ▸ hc.isCycle.three_le_length
  let g : Fin n → V := fun i ↦ c.getVert i.val
  have hginj : Function.Injective g := fun i j hij ↦ Fin.ext <|
    hc.isCycle.getVert_injOn' (show i.val ≤ c.length - 1 by have := i.isLt; omega)
      (show j.val ≤ c.length - 1 by have := j.isLt; omega) hij
  let f : Fin n ≃ V := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hginj, by simp [n]⟩)
  refine ⟨f, fun i ↦ ?_⟩
  have h1 : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  have hmod : (i + 1 : Fin n).val = (i.val + 1) % n := by rw [Fin.val_add, h1]
  have hadj := hc.isCycle.adj_getVert_mod i.val
  rw [hlen, Nat.mod_eq_of_lt i.isLt] at hadj
  simpa only [f, Equiv.ofBijective_apply, g, hmod] using hadj

/-- **Bondy's `(n - 1)`-cycle lemma**: every Hamiltonian graph of order `n ≥ 5` with
`n^2 < 4 |E(G)|` contains a cycle of length `n - 1`. -/
private lemma exists_cycle_card_sub_one [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hH : G.IsHamiltonian) (hn5 : 5 ≤ Fintype.card V)
    (hm : Fintype.card V ^ 2 < 4 * G.edgeFinset.card) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = Fintype.card V - 1 := by
  classical
  set n := Fintype.card V
  have : NeZero n := ⟨by omega⟩
  by_contra hno
  obtain ⟨u0, c0, hc0⟩ := hH (by omega)
  obtain ⟨f, hf_adj⟩ := cycle_equiv_of_isHamiltonianCycle hc0
  have hdeg_pair : ∀ a : Fin n, G.degree (f a) + G.degree (f (a + 2)) ≤ n := by
    intro a
    let g : Fin n ≃ V := (Equiv.addLeft a).trans f
    have hg_adj : ∀ i : Fin n, G.Adj (g i) (g (i + 1)) := fun i ↦ by
      change G.Adj (f (a + i)) (f (a + (i + 1)))
      rw [← add_assoc]
      exact hf_adj (a + i)
    have h1n : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
    have hg0 : g 0 = f a := by simp [g]
    have hg2 : g 2 = f (a + 2) := by simp [g]
    have hnot02 : ¬ G.Adj (g 0) (g 2) := by
      intro h02
      apply hno
      let hmap : Fin (n - 1) → V := fun r ↦
        if r.val = 0 then g 0 else g ⟨r.val + 1, by omega⟩
      refine exists_cycle_of_inj_cycleMap (by omega) hmap (fun r s hrs ↦ ?_) (fun r ↦ ?_)
      · dsimp only [hmap] at hrs
        split_ifs at hrs with hr hs
        · exact Fin.ext (by omega)
        · have := congrArg Fin.val (g.injective hrs); dsimp at this; omega
        · have := congrArg Fin.val (g.injective hrs); dsimp at this; omega
        · have := congrArg Fin.val (g.injective hrs); dsimp at this; exact Fin.ext (by omega)
      · dsimp only [hmap]
        have hrlt := r.isLt
        by_cases hlast : r.val + 1 = n - 1
        · have hmod : (r.val + 1) % (n - 1) = 0 := by rw [hlast, Nat.mod_self]
          have hr0 : r.val ≠ 0 := by omega
          simp only [hr0, hmod, ↓reduceIte]
          have h1 : (⟨r.val + 1, by omega⟩ : Fin n) + 1 = 0 := by
            ext; rw [Fin.val_add, h1n]; simp [show r.val + 1 + 1 = n by omega]
          simpa only [h1] using hg_adj ⟨r.val + 1, by omega⟩
        · have hmod : (r.val + 1) % (n - 1) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
          by_cases hr0 : r.val = 0
          · simp only [hr0, ↓reduceIte]
            have h10 : ¬ (0 + 1 : ℕ) = 0 := by omega
            simp only [h10, ↓reduceIte]
            have h2 : (⟨0 + 1 + 1, by omega⟩ : Fin n) = (2 : Fin n) := by
              ext; change 2 = 2 % n; exact (Nat.mod_eq_of_lt (by omega)).symm
            simpa only [h2] using h02
          · have hr1 : r.val + 1 ≠ 0 := by omega
            simp only [hr0, hr1, ↓reduceIte]
            have h1 : (⟨r.val + 1, by omega⟩ : Fin n) + 1 = ⟨r.val + 1 + 1, by omega⟩ := by
              ext; rw [Fin.val_add, h1n]; dsimp only; exact Nat.mod_eq_of_lt (by omega)
            simpa only [h1] using hg_adj ⟨r.val + 1, by omega⟩
    have hnot_cross : ∀ (k : ℕ) (_hk3 : 3 ≤ k) (_hkn : k ≤ n - 2),
        ¬ (G.Adj (g 0) (g ⟨k, by omega⟩) ∧ G.Adj (g 2) (g ⟨k + 1, by omega⟩)) := by
      rintro k hk3 hkn ⟨h0k, h2k1⟩
      apply hno
      let hmap : Fin (n - 1) → V := fun r ↦
        if hr0 : r.val = 0 then g 0
        else if hr1 : r.val ≤ k - 1 then g ⟨k + 1 - r.val, by omega⟩
        else g ⟨r.val + 1, by omega⟩
      refine exists_cycle_of_inj_cycleMap (by omega) hmap (fun r s hrs ↦ ?_) (fun r ↦ ?_)
      · dsimp only [hmap] at hrs
        split_ifs at hrs with hr0 hs0 hs1 hr1 hs0' hs1'
        · exact Fin.ext (by omega)
        · have := congrArg Fin.val (g.injective hrs); dsimp at this; omega
        · have := congrArg Fin.val (g.injective hrs); dsimp at this; omega
        · have := congrArg Fin.val (g.injective hrs); dsimp at this; omega
        · have := congrArg Fin.val (g.injective hrs); dsimp at this; exact Fin.ext (by omega)
        · have := congrArg Fin.val (g.injective hrs); dsimp at this; omega
        · have := congrArg Fin.val (g.injective hrs); dsimp at this; omega
        · have := congrArg Fin.val (g.injective hrs); dsimp at this; omega
        · have := congrArg Fin.val (g.injective hrs); dsimp at this; exact Fin.ext (by omega)
      · dsimp only [hmap]
        have hrlt := r.isLt
        by_cases hlast : r.val + 1 = n - 1
        · have hmod : (r.val + 1) % (n - 1) = 0 := by rw [hlast, Nat.mod_self]
          have hr0 : r.val ≠ 0 := by omega
          have hr1 : ¬ r.val ≤ k - 1 := by omega
          simp only [hr0, hr1, hmod, ↓reduceDIte]
          have h1 : (⟨r.val + 1, by omega⟩ : Fin n) + 1 = 0 := by
            ext; rw [Fin.val_add, h1n]; simp [show r.val + 1 + 1 = n by omega]
          simpa only [h1] using hg_adj ⟨r.val + 1, by omega⟩
        · have hmod : (r.val + 1) % (n - 1) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
          by_cases hr0 : r.val = 0
          · simp only [hr0, ↓reduceDIte]
            have h10 : ¬ (0 + 1 : ℕ) = 0 := by omega
            have h1k : 0 + 1 ≤ k - 1 := by omega
            simp only [h10, h1k, ↓reduceDIte]
            simpa [show k + 1 - (0 + 1) = k by omega] using h0k
          · by_cases hr1 : r.val + 1 ≤ k - 1
            · have hr1a : r.val ≤ k - 1 := by omega
              have hr0' : r.val + 1 ≠ 0 := by omega
              simp only [hr0, hr1a, hr0', hr1, ↓reduceDIte]
              have h1 : (⟨k + 1 - (r.val + 1), by omega⟩ : Fin n) + 1 =
                  ⟨k + 1 - r.val, by omega⟩ := by
                ext; rw [Fin.val_add, h1n]
                rw [show k + 1 - (r.val + 1) + 1 = k + 1 - r.val by omega]
                exact Nat.mod_eq_of_lt (by omega)
              exact (h1 ▸ hg_adj ⟨k + 1 - (r.val + 1), by omega⟩).symm
            · by_cases hr2 : r.val = k - 1
              · have hr1a : r.val ≤ k - 1 := by omega
                have hr0' : r.val + 1 ≠ 0 := by omega
                simp only [hr0, hr1a, hr0', hr1, ↓reduceDIte]
                have h2eq : (⟨k + 1 - r.val, by omega⟩ : Fin n) = 2 := by
                  ext; change k + 1 - r.val = 2 % n
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                have hk1eq : (⟨r.val + 1 + 1, by omega⟩ : Fin n) = ⟨k + 1, by omega⟩ := by
                  ext; dsimp; omega
                rw [h2eq, hk1eq]; exact h2k1
              · have hr1a : ¬ r.val ≤ k - 1 := by omega
                have hr0' : r.val + 1 ≠ 0 := by omega
                simp only [hr0, hr1a, hr0', hr1, ↓reduceDIte]
                have h1 : (⟨r.val + 1, by omega⟩ : Fin n) + 1 = ⟨r.val + 1 + 1, by omega⟩ := by
                  ext; rw [Fin.val_add, h1n]; dsimp only; exact Nat.mod_eq_of_lt (by omega)
                simpa only [h1] using hg_adj ⟨r.val + 1, by omega⟩
    let I : Finset ℕ := Finset.Icc 3 (n - 2)
    let A : Finset ℕ := I.filter fun k ↦ ∃ hk : k < n, G.Adj (g 0) (g ⟨k, hk⟩)
    let B : Finset ℕ := I.filter fun k ↦ ∃ hk : k + 1 < n, G.Adj (g 2) (g ⟨k + 1, hk⟩)
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro k hkA hkB
      rw [mem_filter] at hkA hkB
      have hkI := Finset.mem_Icc.mp hkA.1
      obtain ⟨_, h0k⟩ := hkA.2
      obtain ⟨_, h2k1⟩ := hkB.2
      exact hnot_cross k hkI.1 hkI.2 ⟨h0k, h2k1⟩
    have hAB_le : #A + #B ≤ n - 4 := by
      rw [← Finset.card_union_of_disjoint hdisjAB]
      have hsub : A ∪ B ⊆ I := Finset.union_subset (filter_subset _ _) (filter_subset _ _)
      have hIcard : #I = n - 4 := by simp [I]; omega
      exact (Finset.card_le_card hsub).trans_eq hIcard
    have hdeg0 : G.degree (g 0) ≤ #A + 2 := by
      rw [← G.card_neighborFinset_eq_degree]
      have hcard_eq : (G.neighborFinset (g 0)).card =
          (univ.filter fun i : Fin n ↦ G.Adj (g 0) (g i)).card := by
        refine Finset.card_bij (fun w _ ↦ g.symm w) (fun w hw ↦ ?_)
          (fun _ _ _ _ h ↦ g.symm.injective h) (fun i hi ↦ ?_)
        · rw [mem_neighborFinset] at hw; rw [mem_filter]; exact ⟨mem_univ _, by simpa using hw⟩
        · rw [mem_filter] at hi
          exact ⟨g i, by rw [mem_neighborFinset]; exact hi.2, g.symm_apply_apply i⟩
      rw [hcard_eq]
      have hsub : (univ.filter fun i : Fin n ↦ G.Adj (g 0) (g i)).image Fin.val ⊆
          A ∪ {1, n - 1} := by
        intro r hr
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
        rw [mem_filter] at hi
        have hne0 : i.val ≠ 0 := fun h0 ↦ by
          have : i = (0 : Fin n) := Fin.ext h0
          exact G.irrefl (this ▸ hi.2)
        have hne2 : i.val ≠ 2 := fun h2 ↦ hnot02 <| by
          have : i = (2 : Fin n) := Fin.ext (by
            change i.val = 2 % n; rw [Nat.mod_eq_of_lt (by omega)]; exact h2)
          exact this ▸ hi.2
        by_cases h1 : i.val = 1
        · rw [Finset.mem_union]; right; simp [h1]
        · by_cases hlast : i.val = n - 1
          · rw [Finset.mem_union]; right; simp [hlast]
          · rw [Finset.mem_union]; left
            rw [mem_filter, Finset.mem_Icc]
            exact ⟨⟨by omega, by omega⟩, i.isLt, by simpa using hi.2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Fin.val_injective] at hle
      exact hle.trans ((Finset.card_union_le A {1, n - 1}).trans
        (Nat.add_le_add_left ((Finset.card_insert_le _ _).trans (by simp)) _))
    have hdeg2 : G.degree (g 2) ≤ #B + 2 := by
      rw [← G.card_neighborFinset_eq_degree]
      have hcard_eq : (G.neighborFinset (g 2)).card =
          (univ.filter fun i : Fin n ↦ G.Adj (g 2) (g i)).card := by
        refine Finset.card_bij (fun w _ ↦ g.symm w) (fun w hw ↦ ?_)
          (fun _ _ _ _ h ↦ g.symm.injective h) (fun i hi ↦ ?_)
        · rw [mem_neighborFinset] at hw; rw [mem_filter]; exact ⟨mem_univ _, by simpa using hw⟩
        · rw [mem_filter] at hi
          exact ⟨g i, by rw [mem_neighborFinset]; exact hi.2, g.symm_apply_apply i⟩
      rw [hcard_eq]
      have hsub : (univ.filter fun i : Fin n ↦ G.Adj (g 2) (g i)).image Fin.val ⊆
          (B.image (· + 1)) ∪ {1, 3} := by
        intro r hr
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
        rw [mem_filter] at hi
        have hne0 : i.val ≠ 0 := fun h0 ↦ hnot02 <| by
          have : i = (0 : Fin n) := Fin.ext h0
          exact (this ▸ hi.2).symm
        have hne2 : i.val ≠ 2 := fun h2 ↦ by
          have : i = (2 : Fin n) := Fin.ext (by
            change i.val = 2 % n; rw [Nat.mod_eq_of_lt (by omega)]; exact h2)
          exact G.irrefl (this ▸ hi.2)
        by_cases h1 : i.val = 1
        · rw [Finset.mem_union]; right; simp [h1]
        · by_cases h3 : i.val = 3
          · rw [Finset.mem_union]; right; simp [h3]
          · rw [Finset.mem_union]; left
            refine Finset.mem_image.mpr ⟨i.val - 1, ?_, by omega⟩
            rw [mem_filter, Finset.mem_Icc]
            refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
            convert hi.2 using 2; exact Fin.ext (by dsimp; omega)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Fin.val_injective] at hle
      exact hle.trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le ((Finset.card_insert_le _ _).trans (by simp))))
    rw [← hg0, ← hg2]; omega
  have hsum_deg : ∑ a : Fin n, G.degree (f a) = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    exact Fintype.sum_equiv f _ _ fun _ ↦ rfl
  have hsum_shift : ∑ a : Fin n, G.degree (f (a + 2)) = 2 * G.edgeFinset.card := by
    rw [← hsum_deg]
    exact Fintype.sum_equiv (Equiv.addRight (2 : Fin n)) _ _ fun _ ↦ rfl
  have hsum_le : ∑ a : Fin n, (G.degree (f a) + G.degree (f (a + 2))) ≤ n * n := by
    calc ∑ a : Fin n, (G.degree (f a) + G.degree (f (a + 2)))
        ≤ ∑ _a : Fin n, n := Finset.sum_le_sum fun a _ ↦ hdeg_pair a
      _ = n * n := by simp [n]
  rw [Finset.sum_add_distrib, hsum_deg, hsum_shift] at hsum_le
  nlinarith

/-- If a Hamiltonian graph `G` of order `n ≥ 5` contains an `(n - 1)`-cycle missing a vertex `x`
with `n ≤ 2 * G.degree x`, then `G` is pancyclic. -/
private lemma isPancyclic_of_exists_cycle_sub_one_of_two_mul_degree_ge [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hH : G.IsHamiltonian) (hn5 : 5 ≤ Fintype.card V)
    {u0 : V} {c' : G.Walk u0 u0} (hc' : c'.IsCycle) (hlen' : c'.length = Fintype.card V - 1)
    {x : V} (hx_not : x ∉ c'.support) (hdegx : Fintype.card V ≤ 2 * G.degree x) :
    IsPancyclic G := by
  classical
  set n := Fintype.card V
  set m := n - 1
  have hm4 : 4 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  let u : Fin m → V := fun i ↦ c'.getVert i.val
  have hu_inj : Function.Injective u := fun i j hij ↦ Fin.ext <|
    hc'.getVert_injOn' (show i.val ≤ c'.length - 1 by have := i.isLt; omega)
      (show j.val ≤ c'.length - 1 by have := j.isLt; omega) hij
  have hu_adj : ∀ i : Fin m, G.Adj (u i) (u (i + 1)) := fun i ↦ by
    have h1 : (1 : Fin m).val = 1 := by change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
    have hmod : (i + 1 : Fin m).val = (i.val + 1) % m := by rw [Fin.val_add, h1]
    have hadj := hc'.adj_getVert_mod i.val
    rw [hlen', Nat.mod_eq_of_lt i.isLt] at hadj
    simpa only [u, hmod] using hadj
  have hcover : ∀ w : V, w ≠ x → ∃ i : Fin m, u i = w := by
    have hsupp_card : (univ.image u).card = m := by
      rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
    have hx_not_img : x ∉ univ.image u := by
      rw [Finset.mem_image]; rintro ⟨i, _, hi⟩
      exact hx_not (hi ▸ c'.getVert_mem_support i.val)
    have huniv : insert x (univ.image u) = univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem hx_not_img, hsupp_card]; omega
    intro w hwx
    have hw : w ∈ insert x (univ.image u) := huniv ▸ mem_univ w
    rcases Finset.mem_insert.mp hw with rfl | himg
    · exact (hwx rfl).elim
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
      exact ⟨i, hi⟩
  let A : Finset (Fin m) := univ.filter fun i ↦ G.Adj x (u i)
  have hA_card : #A = G.degree x := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun i _ ↦ u i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ hu_inj h)
      (fun w hw ↦ ?_)
    · rw [mem_filter] at hi; rw [mem_neighborFinset]; exact hi.2
    · rw [mem_neighborFinset] at hw
      obtain ⟨i, rfl⟩ := hcover w (G.ne_of_adj hw).symm
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩
  rw [isPancyclic_iff]
  refine ⟨by omega, fun l hl3 hln ↦ ?_⟩
  rcases hln.eq_or_lt with rfl | hlt
  · obtain ⟨a, c, hc⟩ := hH (by omega)
    exact ⟨a, c, hc.isCycle, hc.length_eq⟩
  · -- `3 ≤ l ≤ n - 1 = m`; let `s = l - 2` (`1 ≤ s ≤ m - 2`).
    let s : Fin m := ⟨l - 2, by omega⟩
    let A' : Finset (Fin m) := A.image fun i ↦ i - s
    have hA'_card : #A' = #A := Finset.card_image_of_injective _ (sub_left_injective)
    have hinter_pos : 0 < #(A ∩ A') := by
      have hunion : #(A ∪ A') ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
      have hsum := Finset.card_union_add_card_inter A A'
      omega
    obtain ⟨i0, hi0⟩ := Finset.card_pos.mp hinter_pos
    rw [Finset.mem_inter] at hi0
    obtain ⟨i1, hi1A, hi1_eq⟩ := Finset.mem_image.mp hi0.2
    have hi1_eq' : i1 = i0 + s := by
      calc i1 = (i1 - s) + s := (sub_add_cancel i1 s).symm
        _ = i0 + s := by rw [hi1_eq]
    have hx_i0 : G.Adj x (u i0) := (mem_filter.mp hi0.1).2
    have hx_i1 : G.Adj x (u (i0 + s)) := hi1_eq' ▸ (mem_filter.mp hi1A).2
    let f : Fin l → V := fun r ↦
      if hr0 : r.val = 0 then x
      else u (i0 + ⟨r.val - 1, by omega⟩)
    refine exists_cycle_of_inj_cycleMap hl3 f (fun r₁ r₂ hEq ↦ ?_) (fun r ↦ ?_)
    · dsimp only [f] at hEq
      split_ifs at hEq with h1 h2 h2'
      · exact Fin.ext (by omega)
      · exact (hx_not (hEq ▸ c'.getVert_mem_support _)).elim
      · exact (hx_not (hEq.symm ▸ c'.getVert_mem_support _)).elim
      · have hidx := add_left_cancel (hu_inj hEq)
        have hval := congrArg Fin.val hidx
        dsimp at hval
        exact Fin.ext (by omega)
    · dsimp only [f]
      by_cases hlast : r.val + 1 = l
      · have hmod : (r.val + 1) % l = 0 := by rw [hlast, Nat.mod_self]
        have hr0 : r.val ≠ 0 := by omega
        simp only [hr0, hmod, ↓reduceDIte]
        have heq_s : (⟨r.val - 1, by omega⟩ : Fin m) = s := Fin.ext (by dsimp [s]; omega)
        rw [heq_s]; exact hx_i1.symm
      · have hmod : (r.val + 1) % l = r.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        by_cases hr0 : r.val = 0
        · simp only [hr0, ↓reduceDIte]
          have h10 : ¬ (0 + 1 : ℕ) = 0 := by omega
          simp only [h10, ↓reduceDIte]
          have hz : (⟨0 + 1 - 1, by omega⟩ : Fin m) = 0 := Fin.ext rfl
          simpa only [hz, add_zero] using hx_i0
        · have hr1 : r.val + 1 ≠ 0 := by omega
          simp only [hr0, hr1, ↓reduceDIte]
          have h1 : (⟨r.val - 1, by omega⟩ : Fin m) + 1 = ⟨r.val + 1 - 1, by omega⟩ := by
            ext; simp [Fin.val_add, show r.val - 1 + 1 = r.val by omega,
              Nat.mod_eq_of_lt (by omega : r.val < m)]
          simpa only [add_assoc, h1] using hu_adj (i0 + ⟨r.val - 1, by omega⟩)

end Helpers

/-! ### 2. Bondy's Pancyclicity Theorem (1971) -/

/-- **Bondy's Pancyclicity Theorem** (Bondy 1971, `[8]` in `arXiv:2406.17089`): every finite
Hamiltonian simple graph of order `n ≥ 3` with `n^2 < 4 |E(G)|` is pancyclic. -/
theorem isPancyclic_of_isHamiltonian_of_sq_lt_four_mul_card_edgeFinset
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hH : G.IsHamiltonian) (hcard : 3 ≤ Fintype.card V)
    (hm : Fintype.card V ^ 2 < 4 * G.edgeFinset.card) :
    IsPancyclic G := by
  classical
  suffices hall : ∀ (n : ℕ) (W : Type _) [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → 3 ≤ n → H.IsHamiltonian → n ^ 2 < 4 * H.edgeFinset.card →
      IsPancyclic H from hall (Fintype.card V) V G rfl hcard hH hm
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ _ H _ hW hn3 hHam hEdges
    by_cases hn4 : n ≤ 4
    · rcases (show n = 3 ∨ n = 4 by omega) with rfl | rfl
      · rw [isPancyclic_iff]
        refine ⟨by omega, fun l hl3 hln ↦ ?_⟩
        have hl : l = 3 := by omega
        subst hl
        obtain ⟨u, c, hc⟩ := hHam (by omega)
        exact ⟨u, c, hc.isCycle, by rw [hc.length_eq, hW]⟩
      · -- `n = 4`, `4 * m > 16 → m ≥ 5`, so at least one diagonal chord exists on the 4-cycle.
        have : NeZero (Fintype.card W) := ⟨by omega⟩
        obtain ⟨u0, c0, hc0⟩ := hHam (by omega)
        obtain ⟨f, hf_adj⟩ := cycle_equiv_of_isHamiltonianCycle hc0
        have hm5 : 5 ≤ H.edgeFinset.card := by omega
        rw [isPancyclic_iff]
        refine ⟨by omega, fun l hl3 hln ↦ ?_⟩
        rcases (show l = 3 ∨ l = 4 by omega) with rfl | rfl
        · have hdiag : H.Adj (f ⟨0, by omega⟩) (f ⟨2, by omega⟩) ∨
              H.Adj (f ⟨1, by omega⟩) (f ⟨3, by omega⟩) := by
            by_contra! hnot
            let cycEdges : Finset (Sym2 W) :=
              {s(f ⟨0, by omega⟩, f ⟨1, by omega⟩),
               s(f ⟨1, by omega⟩, f ⟨2, by omega⟩),
               s(f ⟨2, by omega⟩, f ⟨3, by omega⟩),
               s(f ⟨3, by omega⟩, f ⟨0, by omega⟩)}
            have hsub : H.edgeFinset ⊆ cycEdges := by
              intro e he
              rw [mem_edgeFinset] at he
              induction e using Sym2.ind with
              | h a b =>
                obtain ⟨i, rfl⟩ := f.surjective a
                obtain ⟨j, rfl⟩ := f.surjective b
                have hij : i ≠ j := fun h ↦ H.irrefl (h ▸ he)
                have hi4 := i.isLt; have hj4 := j.isLt
                have hne_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
                have hi_cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
                have hj_cases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
                rcases hi_cases with h0 | h1 | h2 | h3 <;>
                  rcases hj_cases with k0 | k1 | k2 | k3
                · omega
                · have hi' : i = ⟨0, by omega⟩ := Fin.ext h0
                  have hj' : j = ⟨1, by omega⟩ := Fin.ext k1
                  rw [hi', hj']; simp [cycEdges]
                · have hi' : i = ⟨0, by omega⟩ := Fin.ext h0
                  have hj' : j = ⟨2, by omega⟩ := Fin.ext k2
                  rw [hi', hj'] at he; exact (hnot.1 he).elim
                · have hi' : i = ⟨0, by omega⟩ := Fin.ext h0
                  have hj' : j = ⟨3, by omega⟩ := Fin.ext k3
                  rw [hi', hj', Sym2.eq_swap]; simp [cycEdges]
                · have hi' : i = ⟨1, by omega⟩ := Fin.ext h1
                  have hj' : j = ⟨0, by omega⟩ := Fin.ext k0
                  rw [hi', hj', Sym2.eq_swap]; simp [cycEdges]
                · omega
                · have hi' : i = ⟨1, by omega⟩ := Fin.ext h1
                  have hj' : j = ⟨2, by omega⟩ := Fin.ext k2
                  rw [hi', hj']; simp [cycEdges]
                · have hi' : i = ⟨1, by omega⟩ := Fin.ext h1
                  have hj' : j = ⟨3, by omega⟩ := Fin.ext k3
                  rw [hi', hj'] at he; exact (hnot.2 he).elim
                · have hi' : i = ⟨2, by omega⟩ := Fin.ext h2
                  have hj' : j = ⟨0, by omega⟩ := Fin.ext k0
                  rw [hi', hj'] at he; exact (hnot.1 he.symm).elim
                · have hi' : i = ⟨2, by omega⟩ := Fin.ext h2
                  have hj' : j = ⟨1, by omega⟩ := Fin.ext k1
                  rw [hi', hj', Sym2.eq_swap]; simp [cycEdges]
                · omega
                · have hi' : i = ⟨2, by omega⟩ := Fin.ext h2
                  have hj' : j = ⟨3, by omega⟩ := Fin.ext k3
                  rw [hi', hj']; simp [cycEdges]
                · have hi' : i = ⟨3, by omega⟩ := Fin.ext h3
                  have hj' : j = ⟨0, by omega⟩ := Fin.ext k0
                  rw [hi', hj']; simp [cycEdges]
                · have hi' : i = ⟨3, by omega⟩ := Fin.ext h3
                  have hj' : j = ⟨1, by omega⟩ := Fin.ext k1
                  rw [hi', hj'] at he; exact (hnot.2 he.symm).elim
                · have hi' : i = ⟨3, by omega⟩ := Fin.ext h3
                  have hj' : j = ⟨2, by omega⟩ := Fin.ext k2
                  rw [hi', hj', Sym2.eq_swap]; simp [cycEdges]
                · omega
            have hcard_le : H.edgeFinset.card ≤ 4 :=
              (Finset.card_le_card hsub).trans <|
                (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
                  (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
                    (Finset.card_insert_le _ _).trans (by simp)
            omega
          have h1W : (1 : Fin (Fintype.card W)).val = 1 := by
            change 1 % Fintype.card W = 1; exact Nat.mod_eq_of_lt (by omega)
          have haddW : ∀ (k : ℕ) (hk : k + 1 < Fintype.card W),
              (⟨k, by omega⟩ : Fin (Fintype.card W)) + 1 = ⟨k + 1, hk⟩ := fun k hk ↦ by
            ext; rw [Fin.val_add, h1W]; exact Nat.mod_eq_of_lt hk
          rcases hdiag with h02 | h13
          · let g : Fin 3 → W := fun i ↦ f ⟨i.val, by omega⟩
            refine exists_cycle_of_inj_cycleMap le_rfl g
              (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val (f.injective h)))
              (fun i ↦ ?_)
            match i with
            | ⟨0, _⟩ =>
              have h := hf_adj ⟨0, by omega⟩; rw [haddW 0 (by omega)] at h; exact h
            | ⟨1, _⟩ =>
              have h := hf_adj ⟨1, by omega⟩; rw [haddW 1 (by omega)] at h; exact h
            | ⟨2, _⟩ => dsimp only [g]; exact h02.symm
          · let g : Fin 3 → W := fun i ↦ f ⟨i.val + 1, by omega⟩
            refine exists_cycle_of_inj_cycleMap le_rfl g
              (fun a b h ↦ Fin.ext (by
                have := congrArg Fin.val (f.injective h); dsimp at this; omega))
              (fun i ↦ ?_)
            match i with
            | ⟨0, _⟩ =>
              have h := hf_adj ⟨1, by omega⟩; rw [haddW 1 (by omega)] at h; exact h
            | ⟨1, _⟩ =>
              have h := hf_adj ⟨2, by omega⟩; rw [haddW 2 (by omega)] at h; exact h
            | ⟨2, _⟩ => dsimp only [g]; exact h13.symm
        · exact ⟨u0, c0, hc0.isCycle, by rw [hc0.length_eq, hW]⟩
    · -- Inductive step: `5 ≤ n`.
      have hn5 : 5 ≤ n := by omega
      obtain ⟨u0, c', hc', hlen'⟩ :=
        exists_cycle_card_sub_one hHam (by omega) (by rwa [hW])
      have hsupp_card : c'.support.toFinset.card = n - 1 := by
        have hnd : c'.support.tail.Nodup := hc'.support_nodup
        have h1 : c'.support.toFinset = c'.support.tail.toFinset := by
          cases c' with
          | nil => exact (hc'.ne_nil rfl).elim
          | cons _ q =>
            ext w
            simp only [Walk.support_cons, List.tail_cons, List.mem_toFinset, List.mem_cons,
              or_iff_right_iff_imp]
            rintro rfl
            exact q.end_mem_support
        rw [h1, List.toFinset_card_of_nodup hnd, List.length_tail, Walk.length_support, hlen', hW]
        omega
      have hex_x : ∃ x : W, x ∉ c'.support := by
        have hlt : c'.support.toFinset.card < (univ : Finset W).card := by
          rw [Finset.card_univ]; omega
        obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨x, fun h ↦ hx (List.mem_toFinset.mpr h)⟩
      obtain ⟨x, hx_not⟩ := hex_x
      by_cases hdegx : n ≤ 2 * H.degree x
      · exact isPancyclic_of_exists_cycle_sub_one_of_two_mul_degree_ge hHam (by omega)
          hc' hlen' hx_not (by rwa [hW])
      · -- `2 * H.degree x < n`: delete `x` and apply the induction hypothesis to `H - x`.
        let S : Set W := ({x} : Set W)ᶜ
        let H' : SimpleGraph ↑S := H.induce S
        have hcard_S : Fintype.card ↑S = n - 1 := by
          change Fintype.card {y : W // ¬ y = x} = n - 1
          rw [Fintype.card_subtype_compl, show Fintype.card {y : W // y = x} = 1 from
            Fintype.card_unique, hW]
        have hH'_ham : H'.IsHamiltonian := by
          have hmemS : ∀ z ∈ c'.support, z ∈ S := fun z hz hzx ↦ hx_not (hzx ▸ hz)
          let c_ind : H'.Walk ⟨u0, hmemS u0 (Walk.start_mem_support c')⟩
              ⟨u0, hmemS u0 (Walk.start_mem_support c')⟩ := c'.induce S hmemS
          have hc_ind : c_ind.IsCycle := by
            have hmap : c_ind.map (Embedding.induce S).toHom = c' := Walk.map_induce c' hmemS
            exact Walk.IsCycle.of_map (by rwa [hmap])
          have hlen_ind : c_ind.length = Fintype.card ↑S := by
            rw [Walk.length_induce, hlen', hW, hcard_S]
          exact (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
            ⟨hc_ind, hlen_ind⟩).isHamiltonian
        have hEdges' : (n - 1) ^ 2 < 4 * H'.edgeFinset.card := by
          have hdel : H'.edgeFinset.card + H.degree x = H.edgeFinset.card :=
            card_edgeFinset_induce_compl_singleton_add_degree H x
          have hpar : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
          rcases hpar with hev | hodd
          · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
            have hd : H.degree x ≤ k - 1 := by omega
            have hm_ge : k * k + 1 ≤ H.edgeFinset.card := by nlinarith
            have hsub_ge : k * k + 1 - (k - 1) ≤ H'.edgeFinset.card := by omega
            have hk_sq : k ≤ k * k := Nat.le_mul_self k
            have h1 : k * k + 1 - (k - 1) + (k - 1) = k * k + 1 := by omega
            have h2 : (2 * k - 1) + 1 = 2 * k := by omega
            nlinarith
          · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
            have hd : H.degree x ≤ k := by omega
            have hm_ge : k * k + k + 1 ≤ H.edgeFinset.card := by nlinarith
            have hsub_ge : k * k + k + 1 - k ≤ H'.edgeFinset.card := by omega
            have h1 : k * k + k + 1 - k + k = k * k + k + 1 := by omega
            have h2 : 2 * k + 1 - 1 = 2 * k := by omega
            nlinarith
        have hH'_pan : IsPancyclic H' :=
          ih (n - 1) (by omega) ↑S H' hcard_S (by omega) hH'_ham hEdges'
        rw [isPancyclic_iff]
        refine ⟨by omega, fun l hl3 hln ↦ ?_⟩
        rcases (show l ≤ n - 1 ∨ l = n by omega) with hle | rfl
        · obtain ⟨v, c_sub, hc_sub, hlen_sub⟩ := hH'_pan.exists_cycle hl3 (by omega)
          exact ⟨(Embedding.induce S).toHom v, c_sub.map (Embedding.induce S).toHom,
            hc_sub.map Subtype.val_injective, by rw [Walk.length_map]; exact hlen_sub⟩
        · obtain ⟨u, c, hc⟩ := hHam (by omega)
          exact ⟨u, c, hc.isCycle, by rw [hc.length_eq, hW]⟩

end Papers.arxiv_2406_17089
