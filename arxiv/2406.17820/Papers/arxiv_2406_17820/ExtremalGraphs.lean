module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Spectral conditions
   implying the existence of doubly chorded cycles without or with constraints",
   arXiv:2406.17820, https://arxiv.org/abs/2406.17820. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BipartiteExtremal
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2406_17820.Coalescence

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue

/-!
# Extremal Graph Families, Spectral Bounds, and Non-Containment Witnesses

This module constructs the extremal graph families and target spectral bounds appearing in Xu and
Zhou (`arXiv:2406.17820`), together with non-containment proofs verifying that each extremal graph
avoids the forbidden cycle / fan configurations.

## Main declarations

* **Multipartite and coalesced extremal graphs**: `graphK11` ($K_{1,1,n-2}$),
  `card_graphK11_vertex`, `graphK3` ($K_{3,n-3}$), `card_graphK3_vertex`, `graphF1`
  ($F_1 = K_2 u v K_4$), `windmillGraph` ($K_1 \vee rK_3$), `graphH` ($H_{n,r}$), and `graphHPrime`
  ($H'_{n,r}$).
* **Target bounds and extremal predicates**: `dccSpectralBound`, `dcc1SpectralBound`,
  `IsDCC1ExtremalGraph`.
* **Section 5 extremal family**: `joinIndepMatchingGraph` ($aK_1 \vee (bK_2 \cup cK_1)$),
  `graphHn` ($H_n$), `card_graphHn_vertex`, `etaPoly`, `etaRoot`, `isGreatest_isRoot_etaPoly`,
  `fanFourSpectralBound`.
* **Non-containment witnesses**: `not_hasDoublyChordedCycle_graphK11`, `not_hasDCC1_graphK11`,
  `not_hasDCC1_completeBipartiteGraph_three`, `not_hasDCC1_graphK3`, `not_hasDCC1_graphF1`,
  `not_hasDCC1_windmillGraph`, `not_hasDCC1_graphH`, `not_hasDCC1_graphHPrime`,
  `fanFourGraph_free_joinIndepMatchingGraph`, and `fanFourGraph_free_graphHn`.

## Source correspondence

* Section 1 (`\label{double3}`, `\eqref{FFF}`): `graphK11`, `graphK3`,
  `graphF1`, `dccSpectralBound`, `dcc1SpectralBound`, `IsDCC1ExtremalGraph`.
* Section 4: `windmillGraph`, `graphH`,
  `graphHPrime`, `graphH_iso_graphHPrime_of_eq`.
* Section 5: `graphHn`, `etaPoly`, `etaRoot`, `fanFourSpectralBound`,
  `fanFourGraph_free_graphHn`.

## Formalization Notes

* In Section 1, the $n = 5$ spectral bound is printed as the truncated decimal
  `3.0861`, whereas the exact spectral radius `graphF1.adjSpectralRadius` is strictly larger
  (approximately `3.08613`); `dcc1SpectralBound 5` uses the exact value `graphF1.adjSpectralRadius`.
-/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph Polynomial

/-! ### 1. Complete Multipartite Extremal Graphs `K_{1,1,n-2}` and `K_{3,n-3}` -/

/-- The complete tripartite graph $K_{1, 1, n-2}$ on part sizes `![1, 1, n - 2]`. -/
def graphK11 (n : ℕ) : SimpleGraph (Σ i : Fin 3, Fin (![1, 1, n - 2] i)) :=
  SimpleGraph.completeMultipartiteGraphFin ![1, 1, n - 2]

/-- Definitional unfolding of `graphK11`. -/
lemma graphK11_def (n : ℕ) :
    graphK11 n = SimpleGraph.completeMultipartiteGraphFin ![1, 1, n - 2] := by rfl

@[simp, grind =]
lemma graphK11_adj {n : ℕ} {u v : Σ i : Fin 3, Fin (![1, 1, n - 2] i)} :
    (graphK11 n).Adj u v ↔ u.1 ≠ v.1 := by
  rw [graphK11_def, completeMultipartiteGraphFin_adj]

/-- Decidable adjacency on `graphK11 n`. -/
instance instDecidableRelGraphK11Adj (n : ℕ) : DecidableRel (graphK11 n).Adj :=
  fun u v ↦ decidable_of_iff (u.1 ≠ v.1) (by rw [graphK11_adj])

/-- For `2 ≤ n`, `graphK11 n` has `n` vertices. -/
theorem card_graphK11_vertex {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (Σ i : Fin 3, Fin (![1, 1, n - 2] i)) = n := by
  rw [Fintype.card_sigma, Fin.sum_univ_three]
  have h0 : Fintype.card (Fin (![1, 1, n - 2] 0)) = 1 := Fintype.card_fin 1
  have h1 : Fintype.card (Fin (![1, 1, n - 2] 1)) = 1 := Fintype.card_fin 1
  have h2 : Fintype.card (Fin (![1, 1, n - 2] 2)) = n - 2 := Fintype.card_fin (n - 2)
  omega

/-- Degree of a vertex in `graphK11 n`. -/
lemma degree_graphK11 {n : ℕ} (u : Σ i : Fin 3, Fin (![1, 1, n - 2] i)) :
    (graphK11 n).degree u = (1 + (1 + (n - 2))) - ![1, 1, n - 2] u.1 := by
  have h : (graphK11 n).neighborFinset u =
      (completeMultipartiteGraphFin ![1, 1, n - 2]).neighborFinset u := by
    ext x; simp
  rw [← card_neighborFinset_eq_degree, h, card_neighborFinset_eq_degree,
    degree_completeMultipartiteGraphFin, Fin.sum_univ_three]
  dsimp; omega

/-- For `3 ≤ n`, `graphK11 n` has `2 * n - 3` edges. -/
theorem card_edgeFinset_graphK11 {n : ℕ} (hn : 3 ≤ n) :
    (graphK11 n).edgeFinset.card = 2 * n - 3 := by
  apply Nat.mul_left_cancel (by omega : 0 < 2)
  rw [← sum_degrees_eq_twice_card_edges, Fintype.sum_sigma, Fin.sum_univ_three]
  simp_rw [degree_graphK11]
  have s0 : (∑ _ : Fin (![1, 1, n - 2] 0), (1 + (1 + (n - 2)) - ![1, 1, n - 2] 0)) =
      n - 1 := by
    change (∑ _ : Fin 1, (1 + (1 + (n - 2)) - 1)) = _; simp; omega
  have s1 : (∑ _ : Fin (![1, 1, n - 2] 1), (1 + (1 + (n - 2)) - ![1, 1, n - 2] 1)) =
      n - 1 := by
    change (∑ _ : Fin 1, (1 + (1 + (n - 2)) - 1)) = _; simp; omega
  have s2 : (∑ _ : Fin (![1, 1, n - 2] 2), (1 + (1 + (n - 2)) - ![1, 1, n - 2] 2)) =
      (n - 2) * 2 := by
    change (∑ _ : Fin (n - 2), (1 + (1 + (n - 2)) - (n - 2))) = (n - 2) * 2
    have hval : 1 + (1 + (n - 2)) - (n - 2) = 2 := by omega
    rw [hval]; simp
  rw [s0, s1, s2]; omega

/-- No chord of a simple cycle can touch a vertex of degree at most `2`. -/
lemma not_isChord_of_degree_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u x y : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hdeg : G.degree x ≤ 2) : ¬ c.IsChord s(x, y) := by
  classical
  intro hch
  rw [Walk.isChord_sym2Mk] at hch
  rcases hch with ⟨hadj, hnot, hx, _⟩
  obtain ⟨p₁, p₂, hp12, _, _, ha1, ha2, hedge⟩ := exists_two_cycle_neighbors hc hx
  have hy_ne1 : y ≠ p₁ := fun h ↦ hnot ((hedge y).mpr (Or.inl h))
  have hy_ne2 : y ≠ p₂ := fun h ↦ hnot ((hedge y).mpr (Or.inr h))
  have hsub : ({y, p₁, p₂} : Finset V) ⊆ G.neighborFinset x := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard : ({y, p₁, p₂} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hy_ne1, hy_ne2]), Finset.card_pair hp12]
  have hle := (Finset.card_le_card hsub).trans
    ((card_neighborFinset_eq_degree G x).trans_le hdeg)
  omega

/-- `graphK11 n` ($K_{1,1,n-2}$) contains no doubly chorded cycle for every `n`. -/
theorem not_hasDoublyChordedCycle_graphK11 (n : ℕ) :
    ¬ HasDoublyChordedCycle (graphK11 n) := by
  intro h
  obtain ⟨u, c, hc⟩ := hasDoublyChordedCycle_iff.mp h
  obtain ⟨hcyc, e₁, e₂, hne, h1, h2⟩ := isDoublyChordedCycle_iff.mp hc
  let v0 : Σ i : Fin 3, Fin (![1, 1, n - 2] i) := ⟨0, ⟨0, by simp⟩⟩
  let v1 : Σ i : Fin 3, Fin (![1, 1, n - 2] i) := ⟨1, ⟨0, by simp⟩⟩
  have hchord_eq : ∀ {e}, c.IsChord e → e = s(v0, v1) := by
    intro e he
    induction e using Sym2.ind with | _ a b
    have ha : a.1 ≠ 2 := by
      intro ha2
      refine not_isChord_of_degree_le_two hcyc ?_ he
      rw [degree_graphK11, ha2]
      have : (![1, 1, n - 2] : Fin 3 → ℕ) 2 = n - 2 := rfl
      rw [this]; omega
    have hb : b.1 ≠ 2 := by
      intro hb2
      rw [Sym2.eq_swap] at he
      refine not_isChord_of_degree_le_two hcyc ?_ he
      rw [degree_graphK11, hb2]
      have : (![1, 1, n - 2] : Fin 3 → ℕ) 2 = n - 2 := rfl
      rw [this]; omega
    have hadj : a.1 ≠ b.1 := graphK11_adj.mp (Walk.isChord_sym2Mk.mp he).1
    rcases a with ⟨i, ai⟩; rcases b with ⟨j, bj⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hadj
    · have hai : ai.1 = 0 := by have := ai.isLt; change ai.1 < 1 at this; omega
      have hbj : bj.1 = 0 := by have := bj.isLt; change bj.1 < 1 at this; omega
      exact congrArg₂ (fun x y ↦ s(x, y))
        (Sigma.ext rfl (heq_of_eq (Fin.ext hai)))
        (Sigma.ext rfl (heq_of_eq (Fin.ext hbj)))
    · exact absurd rfl hb
    · have hai : ai.1 = 0 := by have := ai.isLt; change ai.1 < 1 at this; omega
      have hbj : bj.1 = 0 := by have := bj.isLt; change bj.1 < 1 at this; omega
      have ha_eq : (⟨1, ai⟩ : Σ i : Fin 3, Fin (![1, 1, n - 2] i)) = v1 :=
        Sigma.ext rfl (heq_of_eq (Fin.ext hai))
      have hb_eq : (⟨0, bj⟩ : Σ i : Fin 3, Fin (![1, 1, n - 2] i)) = v0 :=
        Sigma.ext rfl (heq_of_eq (Fin.ext hbj))
      exact (congrArg₂ (fun x y ↦ s(x, y)) ha_eq hb_eq).trans Sym2.eq_swap
    · exact absurd rfl hadj
    · exact absurd rfl hb
    · exact absurd rfl ha
    · exact absurd rfl ha
    · exact absurd rfl ha
  exact hne ((hchord_eq h1).trans (hchord_eq h2).symm)

/-- `graphK11 n` ($K_{1,1,n-2}$) contains no `DCC₁` for every `n`. -/
theorem not_hasDCC1_graphK11 (n : ℕ) : ¬ HasDCC1 (graphK11 n) :=
  fun h ↦ not_hasDoublyChordedCycle_graphK11 n h.hasDoublyChordedCycle

/-- The complete bipartite graph $K_{3, n-3}$ on `Fin 3 ⊕ Fin (n - 3)`. -/
def graphK3 (n : ℕ) : SimpleGraph (Fin 3 ⊕ Fin (n - 3)) :=
  completeBipartiteGraph (Fin 3) (Fin (n - 3))

/-- Definitional unfolding of `graphK3`. -/
lemma graphK3_def (n : ℕ) :
    graphK3 n = completeBipartiteGraph (Fin 3) (Fin (n - 3)) := by rfl

@[simp, grind =]
lemma graphK3_adj {n : ℕ} {u v : Fin 3 ⊕ Fin (n - 3)} :
    (graphK3 n).Adj u v ↔ (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
  rw [graphK3_def, completeBipartiteGraph_adj]

/-- Decidable adjacency on `graphK3 n`. -/
instance instDecidableRelGraphK3Adj (n : ℕ) : DecidableRel (graphK3 n).Adj :=
  fun u v ↦ decidable_of_iff ((u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (by rw [graphK3_adj])

/-- For `3 ≤ n`, `graphK3 n` has `n` vertices. -/
theorem card_graphK3_vertex {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card (Fin 3 ⊕ Fin (n - 3)) = n := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega

/-- For `3 ≤ n`, `graphK3 n` has `3 * n - 9` edges. -/
theorem card_edgeFinset_graphK3 {n : ℕ} (hn : 3 ≤ n) :
    (graphK3 n).edgeFinset.card = 3 * n - 9 := by
  apply Nat.mul_left_cancel (by omega : 0 < 2)
  rw [← sum_degrees_eq_twice_card_edges, Fintype.sum_sum_type]
  have hL : ∀ i : Fin 3, (graphK3 n).degree (Sum.inl i) = n - 3 := fun i ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hset : (graphK3 n).neighborFinset (Sum.inl i) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (a | b) <;> simp [mem_neighborFinset]
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hR : ∀ j : Fin (n - 3), (graphK3 n).degree (Sum.inr j) = 3 := fun j ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hset : (graphK3 n).neighborFinset (Sum.inr j) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext (a | b) <;> simp [mem_neighborFinset]
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  simp_rw [hL, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- No complete bipartite graph `K_{3, W}` contains a `DCC₁`. -/
theorem not_hasDCC1_completeBipartiteGraph_three (W : Type*) :
    ¬ HasDCC1 (completeBipartiteGraph (Fin 3) W) := by
  classical
  intro h
  rcases hasDCC1_iff.mp h with ⟨u, c, hc⟩
  rcases isDCC1_iff.mp hc with ⟨v, hv⟩
  have hcyc : c.IsCycle := (isDCC1At_iff.mp hv).1
  obtain ⟨s, hs4, hs⟩ := (isDCC1At_iff_exists_finset_four_neighbors hcyc hv.mem_support).mp hv
  rcases v with i₀ | w₀
  · -- Each `z ∈ s` lies in `Sum.inr W` and appears at some index `< c.length` along `c`,
    -- whose successor index `(i + 1) % c.length` lands at a distinct vertex in `Fin 3`!
    have hlen_pos : 0 < c.length := by have := hcyc.three_le_length; omega
    have hex_idx : ∀ z ∈ s, ∃ i : ℕ, i < c.length ∧ c.getVert i = z := fun z hz ↦ by
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hs z hz).1
      rcases eq_or_lt_of_le hi_le with rfl | hlt
      · exact ⟨0, hlen_pos, by simpa using hi_eq⟩
      · exact ⟨i, hlt, hi_eq⟩
    let idx (z : Fin 3 ⊕ W) : ℕ := if hz : z ∈ s then (hex_idx z hz).choose else 0
    have hidx_lt : ∀ z (hz : z ∈ s), idx z < c.length :=
      fun z hz ↦ by simp only [idx, hz, ↓reduceDIte]; exact (hex_idx z hz).choose_spec.1
    have hidx_eq : ∀ z (hz : z ∈ s), c.getVert (idx z) = z :=
      fun z hz ↦ by simp only [idx, hz, ↓reduceDIte]; exact (hex_idx z hz).choose_spec.2
    let nxt (z : Fin 3 ⊕ W) : Fin 3 :=
      match c.getVert (idx z + 1) with
      | .inl k => k
      | .inr _ => 0
    have hnxt_eq : ∀ z (hz : z ∈ s), Sum.inl (nxt z) = c.getVert (idx z + 1) := by
      rintro (k | y) hz
      · have hv_adj := (hs _ hz).2; simp at hv_adj
      · have hadj : (completeBipartiteGraph (Fin 3) W).Adj
            (c.getVert (idx (Sum.inr y))) (c.getVert (idx (Sum.inr y) + 1)) :=
          c.adj_getVert_succ (hidx_lt (Sum.inr y) hz)
        rw [hidx_eq (Sum.inr y) hz] at hadj
        dsimp only [nxt]
        rcases hsucc : c.getVert (idx (Sum.inr y) + 1) with k' | y'
        · rfl
        · rw [hsucc] at hadj; simp at hadj
    have hinj : Set.InjOn nxt (s : Set (Fin 3 ⊕ W)) := by
      intro z₁ hz₁ z₂ hz₂ heq
      have hsucc_eq : c.getVert ((idx z₁ + 1) % c.length) =
          c.getVert ((idx z₂ + 1) % c.length) := by
        have hmod : ∀ i < c.length, c.getVert ((i + 1) % c.length) = c.getVert (i + 1) := by
          intro i hi
          have hle : i + 1 ≤ c.length := by omega
          rcases eq_or_lt_of_le hle with heqL | hltL
          · rw [heqL, Nat.mod_self, Walk.getVert_zero, Walk.getVert_length]
          · rw [Nat.mod_eq_of_lt hltL]
        rw [hmod _ (hidx_lt z₁ hz₁), hmod _ (hidx_lt z₂ hz₂), ← hnxt_eq z₁ hz₁,
          ← hnxt_eq z₂ hz₂, heq]
      have hmod_eq : (idx z₁ + 1) % c.length = (idx z₂ + 1) % c.length :=
        hcyc.getVert_injOn'
          (Set.mem_Iic.mpr (by have := Nat.mod_lt (idx z₁ + 1) hlen_pos; omega))
          (Set.mem_Iic.mpr (by have := Nat.mod_lt (idx z₂ + 1) hlen_pos; omega))
          hsucc_eq
      have hi1 : idx z₁ + 1 ≤ c.length := by have := hidx_lt z₁ hz₁; omega
      have hi2 : idx z₂ + 1 ≤ c.length := by have := hidx_lt z₂ hz₂; omega
      have hidx_same : idx z₁ = idx z₂ := by
        rcases eq_or_lt_of_le hi1 with h1L | h1lt <;>
          rcases eq_or_lt_of_le hi2 with h2L | h2lt
        · omega
        · rw [h1L, Nat.mod_self, Nat.mod_eq_of_lt h2lt] at hmod_eq; omega
        · rw [h2L, Nat.mod_self, Nat.mod_eq_of_lt h1lt] at hmod_eq; omega
        · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmod_eq; omega
      rw [← hidx_eq z₁ hz₁, ← hidx_eq z₂ hz₂, hidx_same]
    have hcard := Finset.card_image_of_injOn hinj
    have hle3 : (s.image nxt).card ≤ 3 := (Finset.card_le_univ _).trans (by simp)
    omega
  · let proj : (Fin 3 ⊕ W) → Fin 3 := fun | .inl k => k | .inr _ => 0
    have hinj : Set.InjOn proj (s : Set (Fin 3 ⊕ W)) := by
      intro z₁ hz₁ z₂ hz₂ heq
      rcases z₁ with k₁ | y₁ <;> rcases z₂ with k₂ | y₂
      · exact congrArg Sum.inl heq
      · have hadj := (hs _ hz₂).2; simp at hadj
      · have hadj := (hs _ hz₁).2; simp at hadj
      · have hadj := (hs _ hz₁).2; simp at hadj
    have hcard := Finset.card_image_of_injOn hinj
    have hle3 : (s.image proj).card ≤ 3 := (Finset.card_le_univ _).trans (by simp)
    omega

/-- `graphK3 n` ($K_{3,n-3}$) contains no `DCC₁` for every `n`. -/
theorem not_hasDCC1_graphK3 (n : ℕ) : ¬ HasDCC1 (graphK3 n) := by
  rw [graphK3_def]
  exact not_hasDCC1_completeBipartiteGraph_three (Fin (n - 3))

/-! ### 2. `F₁`, Windmill `K₁ ∨ rK₃`, `H_{n,r}`, `H'_{n,r}`, and `DCC₁` Target Bounds -/

/-- The 5-vertex extremal graph $F_1$ obtained by coalescing $K_2$ and $K_4$ at a vertex. -/
def graphF1 : SimpleGraph (Fin 2 ⊕ {y : Fin 4 // y ≠ 0}) :=
  coalesce (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 4)) 0 0

/-- Definitional unfolding of `graphF1`. -/
lemma graphF1_def :
    graphF1 = coalesce (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 4)) 0 0 := by rfl

/-- Decidable adjacency on `graphF1`. -/
instance instDecidableRelGraphF1Adj : DecidableRel graphF1.Adj :=
  fun a b ↦ decidable_of_iff
    ((coalesce (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 4)) 0 0).Adj a b)
    (by rw [graphF1_def])

/-- `graphF1` is connected. -/
theorem connected_graphF1 : graphF1.Connected := by
  rw [graphF1_def, connected_coalesce_iff]
  exact ⟨connected_top, connected_top⟩

/-- `graphF1` has `7` edges. -/
theorem card_edgeFinset_graphF1 : graphF1.edgeFinset.card = 7 := by decide

/-- `graphF1` contains no `DCC₁`. -/
theorem not_hasDCC1_graphF1 : ¬ HasDCC1 graphF1 := by
  rw [graphF1_def, hasDCC1_coalesce_iff]
  rintro (h1 | h2)
  · exact not_hasDCC1_of_card_le_four (by decide) h1
  · exact not_hasDCC1_of_card_le_four (by decide) h2

/-- The windmill (friendship) graph $K_1 \vee rK_3$ with apex `Sum.inl ()`. -/
def windmillGraph (r : ℕ) : SimpleGraph (Unit ⊕ (Fin r × Fin 3)) :=
  SimpleGraph.join (⊥ : SimpleGraph Unit) (disjointCopies r (⊤ : SimpleGraph (Fin 3)))

/-- Definitional unfolding of `windmillGraph`. -/
lemma windmillGraph_def (r : ℕ) :
    windmillGraph r =
      SimpleGraph.join (⊥ : SimpleGraph Unit) (disjointCopies r (⊤ : SimpleGraph (Fin 3))) := by
  rfl

/-- Decidable adjacency on `windmillGraph r`. -/
instance instDecidableRelWindmillGraphAdj (r : ℕ) : DecidableRel (windmillGraph r).Adj :=
  fun a b ↦ decidable_of_iff
    ((SimpleGraph.join (⊥ : SimpleGraph Unit)
      (disjointCopies r (⊤ : SimpleGraph (Fin 3)))).Adj a b)
    (by rw [windmillGraph_def])

/-- `windmillGraph r` is connected for every `r`. -/
theorem connected_windmillGraph (r : ℕ) : (windmillGraph r).Connected := by
  refine ⟨fun a b ↦ ?_⟩
  have hreach : ∀ z : Unit ⊕ (Fin r × Fin 3), (windmillGraph r).Reachable z (Sum.inl ()) := by
    rintro (⟨⟩ | x)
    · exact Reachable.refl _
    · exact Adj.reachable (by rw [windmillGraph_def]; trivial)
  exact (hreach a).trans (hreach b).symm

/-- `windmillGraph r` ($K_1 \vee rK_3$) contains no `DCC₁` for every `r`. -/
theorem not_hasDCC1_windmillGraph (r : ℕ) : ¬ HasDCC1 (windmillGraph r) := by
  intro h
  rcases hasDCC1_iff.mp h with ⟨u, c, hc⟩
  rcases isDCC1_iff.mp hc with ⟨v, hv⟩
  have hcyc : c.IsCycle := (isDCC1At_iff.mp hv).1
  have h5 : 5 ≤ c.length := hv.five_le_length
  have hex : ∃ p : Fin r × Fin 3, Sum.inr p ∈ c.support := by
    by_contra! hall
    have hsub : c.support.tail.toFinset ⊆ ({Sum.inl ()} : Finset (Unit ⊕ (Fin r × Fin 3))) := by
      intro z hz
      rcases z with ⟨⟩ | p
      · simp
      · exact absurd (List.mem_of_mem_tail (List.mem_toFinset.mp hz)) (hall p)
    have hlen : c.support.tail.toFinset.card = c.length := by
      rw [List.toFinset_card_of_nodup hcyc.support_nodup,
        ← c.support_tail_of_not_nil hcyc.not_nil, Walk.length_support, Walk.length_tail]
      have := hcyc.three_le_length; omega
    have hle := Finset.card_le_card hsub
    rw [hlen, Finset.card_singleton] at hle
    omega
  obtain ⟨⟨i₀, k₀⟩, hmem₀⟩ := hex
  let A : Set (Unit ⊕ (Fin r × Fin 3)) :=
    {z | match z with | .inl () => True | .inr p => p.1 = i₀}
  let B : Set (Unit ⊕ (Fin r × Fin 3)) :=
    {z | match z with | .inl () => True | .inr p => p.1 ≠ i₀}
  have hinter : (A ∩ B).Subsingleton := by
    rintro (⟨⟩ | p₁) h₁ (⟨⟩ | p₂) h₂
    · rfl
    · exact absurd h₂.1 h₂.2
    · exact absurd h₁.1 h₁.2
    · exact absurd h₁.1 h₁.2
  have hsep : ∀ ⦃x y : Unit ⊕ (Fin r × Fin 3)⦄, (windmillGraph r).Adj x y →
      (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) := by
    rintro (⟨⟩ | p₁) (⟨⟩ | p₂) hadj
    · rw [windmillGraph_def] at hadj; simp at hadj
    · by_cases hi : p₂.1 = i₀
      · exact Or.inl ⟨trivial, hi⟩
      · exact Or.inr ⟨trivial, hi⟩
    · by_cases hi : p₁.1 = i₀
      · exact Or.inl ⟨hi, trivial⟩
      · exact Or.inr ⟨hi, trivial⟩
    · rw [windmillGraph_def] at hadj
      change (disjointCopies r (⊤ : SimpleGraph (Fin 3))).Adj p₁ p₂ at hadj
      rw [disjointCopies_adj] at hadj
      have heq : p₁.1 = p₂.1 := hadj.1
      by_cases hi : p₁.1 = i₀
      · exact Or.inl ⟨hi, heq.symm.trans hi⟩
      · exact Or.inr ⟨hi, fun h2 ↦ hi (heq.trans h2)⟩
  rcases cycle_support_subset_of_subsingleton_inter hinter hsep hcyc with hA | hB
  · let blade : Finset (Unit ⊕ (Fin r × Fin 3)) :=
      insert (Sum.inl ()) (Finset.univ.image fun j : Fin 3 ↦ Sum.inr (i₀, j))
    have hsub : c.support.tail.toFinset ⊆ blade := by
      intro z hz
      have hzA := hA z (List.mem_of_mem_tail (List.mem_toFinset.mp hz))
      rcases z with ⟨⟩ | ⟨i, j⟩
      · simp [blade]
      · dsimp [A] at hzA
        subst hzA
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    have hblade : blade.card ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans ?_
      have := Finset.card_image_le (f := fun j : Fin 3 ↦ Sum.inr (α := Unit) (i₀, j))
        (s := Finset.univ)
      simp at this; omega
    have hlen : c.support.tail.toFinset.card = c.length := by
      rw [List.toFinset_card_of_nodup hcyc.support_nodup,
        ← c.support_tail_of_not_nil hcyc.not_nil, Walk.length_support, Walk.length_tail]
      have := hcyc.three_le_length; omega
    have hle := (Finset.card_le_card hsub).trans hblade
    omega
  · exact absurd rfl (hB _ hmem₀)

/-- Section 4 coalesced graph $H_{n,r} = (K_1 \vee rK_3) u v K_{3, n-3r-3}$, identifying apex `u`
with a vertex `v` of degree `n - 3r - 3` (`Sum.inl 0`). -/
def graphH (n r : ℕ) :
    SimpleGraph ((Unit ⊕ (Fin r × Fin 3)) ⊕
      {y : Fin 3 ⊕ Fin (n - 3 * r - 3) // y ≠ Sum.inl 0}) :=
  coalesce (windmillGraph r)
    (completeBipartiteGraph (Fin 3) (Fin (n - 3 * r - 3)))
    (Sum.inl ()) (Sum.inl 0)

/-- Definitional unfolding of `graphH`. -/
lemma graphH_def (n r : ℕ) :
    graphH n r = coalesce (windmillGraph r)
      (completeBipartiteGraph (Fin 3) (Fin (n - 3 * r - 3)))
      (Sum.inl ()) (Sum.inl 0) := by rfl

/-- Decidable adjacency on `graphH n r`. -/
instance instDecidableRelGraphHAdj (n r : ℕ) : DecidableRel (graphH n r).Adj :=
  let _ : DecidableRel (completeBipartiteGraph (Fin 3) (Fin (n - 3 * r - 3))).Adj :=
    fun u v ↦ decidable_of_iff ((u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
      (by rw [completeBipartiteGraph_adj])
  fun a b ↦ decidable_of_iff
    ((coalesce (windmillGraph r) (completeBipartiteGraph (Fin 3) (Fin (n - 3 * r - 3)))
      (Sum.inl ()) (Sum.inl 0)).Adj a b)
    (by rw [graphH_def])

/-- `graphH n r` contains no `DCC₁`. -/
theorem not_hasDCC1_graphH (n r : ℕ) : ¬ HasDCC1 (graphH n r) := by
  rw [graphH_def, hasDCC1_coalesce_iff]
  exact not_or.mpr ⟨not_hasDCC1_windmillGraph r,
    not_hasDCC1_completeBipartiteGraph_three (Fin (n - 3 * r - 3))⟩

/-- Section 4 coalesced graph $H'_{n,r} = (K_1 \vee rK_3) u w K_{3, n-3r-3}$ (`n ≥ 3r + 4`),
identifying apex `u` with a vertex `w` of degree `3` (`Sum.inr ⟨0, _⟩`). -/
def graphHPrime (n r : ℕ) (hn : 3 * r + 4 ≤ n) :
    SimpleGraph ((Unit ⊕ (Fin r × Fin 3)) ⊕
      {y : Fin 3 ⊕ Fin (n - 3 * r - 3) // y ≠ Sum.inr (⟨0, by omega⟩ : Fin (n - 3 * r - 3))}) :=
  coalesce (windmillGraph r)
    (completeBipartiteGraph (Fin 3) (Fin (n - 3 * r - 3)))
    (Sum.inl ()) (Sum.inr (⟨0, by omega⟩ : Fin (n - 3 * r - 3)))

/-- Definitional unfolding of `graphHPrime`. -/
lemma graphHPrime_def (n r : ℕ) (hn : 3 * r + 4 ≤ n) :
    graphHPrime n r hn = coalesce (windmillGraph r)
      (completeBipartiteGraph (Fin 3) (Fin (n - 3 * r - 3)))
      (Sum.inl ()) (Sum.inr (⟨0, by omega⟩ : Fin (n - 3 * r - 3))) := by rfl

/-- Decidable adjacency on `graphHPrime n r hn`. -/
instance instDecidableRelGraphHPrimeAdj (n r : ℕ) (hn : 3 * r + 4 ≤ n) :
    DecidableRel (graphHPrime n r hn).Adj :=
  let _ : DecidableRel (completeBipartiteGraph (Fin 3) (Fin (n - 3 * r - 3))).Adj :=
    fun u v ↦ decidable_of_iff ((u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
      (by rw [completeBipartiteGraph_adj])
  fun a b ↦ decidable_of_iff
    ((coalesce (windmillGraph r) (completeBipartiteGraph (Fin 3) (Fin (n - 3 * r - 3)))
      (Sum.inl ()) (Sum.inr (⟨0, by omega⟩ : Fin (n - 3 * r - 3)))).Adj a b)
    (by rw [graphHPrime_def])

/-- `graphHPrime n r hn` contains no `DCC₁`. -/
theorem not_hasDCC1_graphHPrime (n r : ℕ) (hn : 3 * r + 4 ≤ n) :
    ¬ HasDCC1 (graphHPrime n r hn) := by
  rw [graphHPrime_def, hasDCC1_coalesce_iff]
  exact not_or.mpr ⟨not_hasDCC1_windmillGraph r,
    not_hasDCC1_completeBipartiteGraph_three (Fin (n - 3 * r - 3))⟩

/-- When `n = 3 * r + 6`, `K_{3, n - 3r - 3} = K_{3, 3}` is symmetric between its two parts, so
`graphH n r ≃g graphHPrime n r hn`. -/
def graphH_iso_graphHPrime_of_eq {n r : ℕ} (hn : 3 * r + 4 ≤ n) (heq : n = 3 * r + 6) :
    graphH n r ≃g graphHPrime n r hn := by
  have hm : n - 3 * r - 3 = 3 := by omega
  let w0 : Fin (n - 3 * r - 3) := ⟨0, by omega⟩
  let swapBip : Fin 3 ⊕ Fin (n - 3 * r - 3) ≃ Fin 3 ⊕ Fin (n - 3 * r - 3) :=
    (Equiv.sumComm (Fin 3) (Fin (n - 3 * r - 3))).trans
      (Equiv.sumCongr (finCongr hm) (finCongr hm.symm))
  have hswap0 : swapBip (Sum.inl 0) = Sum.inr w0 :=
    congrArg Sum.inr (Fin.ext (by simp [w0]))
  let subEqv : {y : Fin 3 ⊕ Fin (n - 3 * r - 3) // y ≠ Sum.inl 0} ≃
      {y : Fin 3 ⊕ Fin (n - 3 * r - 3) // y ≠ Sum.inr w0} :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨swapBip y, fun h ↦ hy (swapBip.injective (h.trans hswap0.symm))⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨swapBip.symm z, fun h ↦ hz <| by
        have h' := congrArg swapBip h
        rw [swapBip.apply_symm_apply, hswap0] at h'
        exact h'⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (swapBip.symm_apply_apply y)
      right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (swapBip.apply_symm_apply z) }
  refine
    { toEquiv := Equiv.sumCongr (Equiv.refl _) subEqv
      map_rel_iff' := ?_ }
  have hswap_adj : ∀ a b : Fin 3 ⊕ Fin (n - 3 * r - 3),
      (completeBipartiteGraph (Fin 3) (Fin (n - 3 * r - 3))).Adj (swapBip a) (swapBip b) ↔
        (completeBipartiteGraph (Fin 3) (Fin (n - 3 * r - 3))).Adj a b := by
    rintro (a | a) (b | b) <;> simp [swapBip, or_comm, and_comm]
  rintro (x₁ | ⟨y₁, hy1⟩) (x₂ | ⟨y₂, hy2⟩) <;>
    simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, Sum.map_inr]
  · rw [graphH_def, graphHPrime_def, coalesce_adj_inl_inl, coalesce_adj_inl_inl]
  · rw [graphH_def, graphHPrime_def, coalesce_adj_inl_inr, coalesce_adj_inl_inr]
    change x₁ = Sum.inl () ∧
      (completeBipartiteGraph (Fin 3) (Fin (n - 3 * r - 3))).Adj (Sum.inr w0) (swapBip y₂) ↔ _
    rw [← hswap0, hswap_adj]
  · rw [graphH_def, graphHPrime_def, coalesce_adj_inr_inl, coalesce_adj_inr_inl]
    change x₂ = Sum.inl () ∧
      (completeBipartiteGraph (Fin 3) (Fin (n - 3 * r - 3))).Adj (swapBip y₁) (Sum.inr w0) ↔ _
    rw [← hswap0, hswap_adj]
  · rw [graphH_def, graphHPrime_def, coalesce_adj_inr_inr, coalesce_adj_inr_inr]
    exact hswap_adj y₁ y₂

/-- Target spectral bound $\frac{1}{2} + \sqrt{2n - \frac{15}{4}}$ for `DCC`-free graphs on `n`
vertices. -/
noncomputable def dccSpectralBound (n : ℕ) : ℝ :=
  1 / 2 + Real.sqrt (2 * (n : ℝ) - 15 / 4)

/-- Definitional unfolding of `dccSpectralBound`. -/
lemma dccSpectralBound_def (n : ℕ) :
    dccSpectralBound n = 1 / 2 + Real.sqrt (2 * (n : ℝ) - 15 / 4) := by rfl

/-- Piecewise target spectral bound for `DCC₁`-free graphs on `n` vertices (`\label{double2}`,
using the exact value `graphF1.adjSpectralRadius` at `n = 5`). -/
noncomputable def dcc1SpectralBound (n : ℕ) : ℝ :=
  if n ≤ 4 then (n : ℝ) - 1
  else if n = 5 then graphF1.adjSpectralRadius
  else if n ≤ 9 then 1 / 2 + Real.sqrt (2 * (n : ℝ) - 15 / 4)
  else Real.sqrt (3 * ((n : ℝ) - 3))

/-- Definitional unfolding of `dcc1SpectralBound`. -/
lemma dcc1SpectralBound_def (n : ℕ) :
    dcc1SpectralBound n =
      if n ≤ 4 then (n : ℝ) - 1
      else if n = 5 then graphF1.adjSpectralRadius
      else if n ≤ 9 then 1 / 2 + Real.sqrt (2 * (n : ℝ) - 15 / 4)
      else Real.sqrt (3 * ((n : ℝ) - 3)) := by rfl

lemma dcc1SpectralBound_of_le_four {n : ℕ} (hn : n ≤ 4) :
    dcc1SpectralBound n = (n : ℝ) - 1 := by
  rw [dcc1SpectralBound_def]; split_ifs; rfl

@[simp]
lemma dcc1SpectralBound_five : dcc1SpectralBound 5 = graphF1.adjSpectralRadius := by
  rw [dcc1SpectralBound_def]; norm_num

lemma dcc1SpectralBound_of_six_le_le_nine {n : ℕ} (h6 : 6 ≤ n) (h9 : n ≤ 9) :
    dcc1SpectralBound n = 1 / 2 + Real.sqrt (2 * (n : ℝ) - 15 / 4) := by
  rw [dcc1SpectralBound_def]; split_ifs <;> first | rfl | omega

lemma dcc1SpectralBound_of_ten_le {n : ℕ} (h10 : 10 ≤ n) :
    dcc1SpectralBound n = Real.sqrt (3 * ((n : ℝ) - 3)) := by
  rw [dcc1SpectralBound_def]; split_ifs <;> first | rfl | omega

/-- Extremal graph characterization `\eqref{FFF}` in Theorem 1.2. -/
def IsDCC1ExtremalGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  if Fintype.card V ≤ 4 then Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))))
  else if Fintype.card V = 5 then Nonempty (G ≃g graphF1)
  else if Fintype.card V ≤ 9 then Nonempty (G ≃g graphK11 (Fintype.card V))
  else Nonempty (G ≃g graphK3 (Fintype.card V))

/-- Definitional unfolding of `IsDCC1ExtremalGraph`. -/
lemma isDCC1ExtremalGraph_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsDCC1ExtremalGraph G =
      (if Fintype.card V ≤ 4 then Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))))
      else if Fintype.card V = 5 then Nonempty (G ≃g graphF1)
      else if Fintype.card V ≤ 9 then Nonempty (G ≃g graphK11 (Fintype.card V))
      else Nonempty (G ≃g graphK3 (Fintype.card V))) := by rfl

/-! ### 3. Section 5 Extremal Family `H_n` and Cubic Root `η(n)` -/

/-- Join $aK_1 \vee (bK_2 \cup cK_1)$ of an `a`-vertex independent set with `b` disjoint edges and
`c` isolated vertices. -/
def joinIndepMatchingGraph (a b c : ℕ) :
    SimpleGraph (Fin a ⊕ ((Fin b × Fin 2) ⊕ Fin c)) :=
  SimpleGraph.join (⊥ : SimpleGraph (Fin a))
    ((disjointCopies b (⊤ : SimpleGraph (Fin 2))) ⊕g (⊥ : SimpleGraph (Fin c)))

/-- Definitional unfolding of `joinIndepMatchingGraph`. -/
lemma joinIndepMatchingGraph_def (a b c : ℕ) :
    joinIndepMatchingGraph a b c =
      SimpleGraph.join (⊥ : SimpleGraph (Fin a))
        ((disjointCopies b (⊤ : SimpleGraph (Fin 2))) ⊕g (⊥ : SimpleGraph (Fin c))) := by rfl

/-- Decidable adjacency on `joinIndepMatchingGraph a b c`. -/
instance instDecidableRelJoinIndepMatchingGraphAdj (a b c : ℕ) :
    DecidableRel (joinIndepMatchingGraph a b c).Adj :=
  fun x y ↦ decidable_of_iff
    ((SimpleGraph.join (⊥ : SimpleGraph (Fin a))
      ((disjointCopies b (⊤ : SimpleGraph (Fin 2))) ⊕g (⊥ : SimpleGraph (Fin c)))).Adj x y)
    (by rw [joinIndepMatchingGraph_def])

@[simp]
lemma joinIndepMatchingGraph_adj_inl_inl {a b c : ℕ} (x₁ x₂ : Fin a) :
    ¬ (joinIndepMatchingGraph a b c).Adj (Sum.inl x₁) (Sum.inl x₂) := by
  rw [joinIndepMatchingGraph_def]; simp

@[simp]
lemma joinIndepMatchingGraph_adj_inl_inr {a b c : ℕ} (x : Fin a)
    (r : (Fin b × Fin 2) ⊕ Fin c) :
    (joinIndepMatchingGraph a b c).Adj (Sum.inl x) (Sum.inr r) := by
  rw [joinIndepMatchingGraph_def]; trivial

@[simp]
lemma joinIndepMatchingGraph_adj_inr_inl {a b c : ℕ} (r : (Fin b × Fin 2) ⊕ Fin c)
    (x : Fin a) :
    (joinIndepMatchingGraph a b c).Adj (Sum.inr r) (Sum.inl x) := by
  rw [joinIndepMatchingGraph_def]; trivial

@[simp, grind =]
lemma joinIndepMatchingGraph_adj_inr_inr {a b c : ℕ}
    (r₁ r₂ : (Fin b × Fin 2) ⊕ Fin c) :
    (joinIndepMatchingGraph a b c).Adj (Sum.inr r₁) (Sum.inr r₂) ↔
      ((disjointCopies b (⊤ : SimpleGraph (Fin 2))) ⊕g (⊥ : SimpleGraph (Fin c))).Adj r₁ r₂ := by
  rw [joinIndepMatchingGraph_def]; rfl

/-- Every `joinIndepMatchingGraph a b c` ($aK_1 \vee (bK_2 \cup cK_1)$) is `(K₁ ∨ P₄)`-free. -/
theorem fanFourGraph_free_joinIndepMatchingGraph (a b c : ℕ) :
    fanFourGraph.Free (joinIndepMatchingGraph a b c) := by
  intro ⟨f⟩
  have hadj_hub : ∀ k : Fin 4,
      (joinIndepMatchingGraph a b c).Adj (f (Sum.inl ())) (f (Sum.inr k)) :=
    fun k ↦ f.toHom.map_adj (fanFourGraph_adj_inl_inr () k)
  have hadj_path : ∀ k : Fin 3,
      (joinIndepMatchingGraph a b c).Adj
        (f (Sum.inr ⟨k.1, by omega⟩)) (f (Sum.inr ⟨k.1 + 1, by omega⟩)) :=
    fun k ↦ f.toHom.map_adj ((fanFourGraph_adj_inr_inr _ _).mpr (by simp [pathGraph_adj]))
  have hinj_inr : ∀ j k : Fin 4, f (Sum.inr j) = f (Sum.inr k) → j = k :=
    fun j k h ↦ Sum.inr.inj (f.injective h)
  have hright_unique : ∀ r r₁ r₂ : (Fin b × Fin 2) ⊕ Fin c,
      ((disjointCopies b (⊤ : SimpleGraph (Fin 2))) ⊕g (⊥ : SimpleGraph (Fin c))).Adj r r₁ →
      ((disjointCopies b (⊤ : SimpleGraph (Fin 2))) ⊕g (⊥ : SimpleGraph (Fin c))).Adj r r₂ →
      r₁ = r₂ := by
    rintro (⟨i, u⟩ | z) (⟨i₁, u₁⟩ | z₁) (⟨i₂, u₂⟩ | z₂) h₁ h₂
    · simp only [sum_adj, disjointCopies_adj, top_adj] at h₁ h₂
      rcases h₁ with ⟨hi1, hu1⟩
      rcases h₂ with ⟨hi2, hu2⟩
      have hu : u₁ = u₂ := by fin_cases u <;> fin_cases u₁ <;> fin_cases u₂ <;> omega
      exact congrArg Sum.inl (Prod.ext (hi1.symm.trans hi2) hu)
    · simp at h₂
    · simp at h₁
    · simp at h₁
    · simp at h₁
    · simp at h₁
    · simp at h₁
    · simp at h₁
  rcases hhub : f (Sum.inl ()) with x₀ | r₀
  · have hin_R : ∀ k : Fin 4, ∃ r, f (Sum.inr k) = Sum.inr r := by
      intro k
      have hk := hadj_hub k
      rw [hhub] at hk
      rcases hrk : f (Sum.inr k) with x | r
      · rw [hrk] at hk; simp at hk
      · exact ⟨r, rfl⟩
    obtain ⟨r₀', hr0⟩ := hin_R 0
    obtain ⟨r₁', hr1⟩ := hin_R 1
    obtain ⟨r₂', hr2⟩ := hin_R 2
    have e01 : (joinIndepMatchingGraph a b c).Adj (f (Sum.inr 0)) (f (Sum.inr 1)) := hadj_path 0
    have e12 : (joinIndepMatchingGraph a b c).Adj (f (Sum.inr 1)) (f (Sum.inr 2)) := hadj_path 1
    rw [hr0, hr1, joinIndepMatchingGraph_adj_inr_inr] at e01
    rw [hr1, hr2, joinIndepMatchingGraph_adj_inr_inr] at e12
    have h02 : r₀' = r₂' := hright_unique r₁' r₀' r₂' e01.symm e12
    have : (0 : Fin 4) = 2 := hinj_inr 0 2 (by rw [hr0, hr2, h02])
    omega
  · have hat_most_one_R : ∀ j k : Fin 4,
        (∃ r, f (Sum.inr j) = Sum.inr r) → (∃ r, f (Sum.inr k) = Sum.inr r) → j = k := by
      rintro j k ⟨rj, hj⟩ ⟨rk, hk⟩
      have aj := hadj_hub j; rw [hhub, hj, joinIndepMatchingGraph_adj_inr_inr] at aj
      have ak := hadj_hub k; rw [hhub, hk, joinIndepMatchingGraph_adj_inr_inr] at ak
      exact hinj_inr j k (by rw [hj, hk, hright_unique r₀ rj rk aj ak])
    have no_left_edge : ∀ k : Fin 3,
        (∃ r, f (Sum.inr ⟨k.1, by omega⟩) = Sum.inr r) ∨
          (∃ r, f (Sum.inr ⟨k.1 + 1, by omega⟩) = Sum.inr r) := by
      intro k
      have hk := hadj_path k
      rcases h1 : f (Sum.inr ⟨k.1, by omega⟩) with x₁ | r₁
      · rcases h2 : f (Sum.inr ⟨k.1 + 1, by omega⟩) with x₂ | r₂
        · rw [h1, h2] at hk; simp at hk
        · exact Or.inr ⟨r₂, rfl⟩
      · exact Or.inl ⟨r₁, rfl⟩
    rcases no_left_edge 0 with h0 | h1
    · rcases no_left_edge 2 with h2 | h3
      · have := hat_most_one_R 0 2 h0 h2; omega
      · have := hat_most_one_R 0 3 h0 h3; omega
    · rcases no_left_edge 2 with h2 | h3
      · have := hat_most_one_R 1 2 h1 h2; omega
      · have := hat_most_one_R 1 3 h1 h3; omega

/-- Independent-part size $a(n)$ of $H_n$ in Theorem 5.1. -/
def hnPartA (n : ℕ) : ℕ :=
  if n % 4 = 1 then (n + 1) / 2
  else if n % 4 = 3 then (n - 1) / 2
  else n / 2

/-- Matching-edge count $b(n)$ of $H_n$ in Theorem 5.1. -/
def hnPartB (n : ℕ) : ℕ :=
  if n % 4 = 1 then (n - 1) / 4
  else if n % 4 = 3 then (n + 1) / 4
  else if n % 4 = 0 then n / 4
  else (n - 2) / 4

/-- Isolated-right-vertex count $c(n)$ of $H_n$ in Theorem 5.1. -/
def hnPartC (n : ℕ) : ℕ :=
  if n % 4 = 2 then 1 else 0

/-- Section 5 extremal `(K₁ ∨ P₄)`-free graph $H_n$ (`\label{double1}`, lines 1398–1403). -/
def graphHn (n : ℕ) :
    SimpleGraph (Fin (hnPartA n) ⊕ ((Fin (hnPartB n) × Fin 2) ⊕ Fin (hnPartC n))) :=
  joinIndepMatchingGraph (hnPartA n) (hnPartB n) (hnPartC n)

/-- Definitional unfolding of `graphHn`. -/
lemma graphHn_def (n : ℕ) :
    graphHn n = joinIndepMatchingGraph (hnPartA n) (hnPartB n) (hnPartC n) := by rfl

/-- Decidable adjacency on `graphHn n`. -/
instance instDecidableRelGraphHnAdj (n : ℕ) : DecidableRel (graphHn n).Adj :=
  fun x y ↦ decidable_of_iff
    ((joinIndepMatchingGraph (hnPartA n) (hnPartB n) (hnPartC n)).Adj x y)
    (by rw [graphHn_def])

/-- For `1 ≤ n`, `graphHn n` has `n` vertices. -/
theorem card_graphHn_vertex {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Fin (hnPartA n) ⊕ ((Fin (hnPartB n) × Fin 2) ⊕ Fin (hnPartC n))) = n := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]
  simp only [hnPartA, hnPartB, hnPartC]
  split_ifs <;> omega

/-- Every `graphHn n` ($H_n$) is `(K₁ ∨ P₄)`-free (`fanFourGraph.Free`). -/
theorem fanFourGraph_free_graphHn (n : ℕ) : fanFourGraph.Free (graphHn n) := by
  rw [graphHn_def]
  exact fanFourGraph_free_joinIndepMatchingGraph _ _ _

/-- The cubic polynomial $x^3 - x^2 - \frac{n^2}{4} x + \frac{n}{2}$ defining $\eta(n)$ in
Theorem 5.1. -/
noncomputable def etaPoly (n : ℕ) : ℝ[X] :=
  X ^ 3 - X ^ 2 - C ((n : ℝ) ^ 2 / 4) * X + C ((n : ℝ) / 2)

/-- Definitional unfolding of `etaPoly`. -/
lemma etaPoly_def (n : ℕ) :
    etaPoly n = X ^ 3 - X ^ 2 - C ((n : ℝ) ^ 2 / 4) * X + C ((n : ℝ) / 2) := by rfl

@[simp]
lemma eval_etaPoly (n : ℕ) (x : ℝ) :
    (etaPoly n).eval x = x ^ 3 - x ^ 2 - (n : ℝ) ^ 2 / 4 * x + (n : ℝ) / 2 := by
  rw [etaPoly_def]; simp

/-- The largest real root $\eta(n)$ of `etaPoly n`. -/
noncomputable def etaRoot (n : ℕ) : ℝ :=
  sSup {x : ℝ | (etaPoly n).IsRoot x}

/-- Definitional unfolding of `etaRoot`. -/
lemma etaRoot_def (n : ℕ) : etaRoot n = sSup {x : ℝ | (etaPoly n).IsRoot x} := by rfl

/-- `etaPoly n` is nonzero for every `n`. -/
lemma etaPoly_ne_zero (n : ℕ) : etaPoly n ≠ 0 := by
  intro h0
  have h1 := congrArg (fun p : ℝ[X] ↦ p.eval ((n : ℝ) + 2)) h0
  simp only [eval_etaPoly, eval_zero] at h1
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- For `3 ≤ n`, `etaRoot n` is the greatest real root of `etaPoly n` and satisfies
`(n : ℝ) / 2 < etaRoot n`. -/
theorem isGreatest_isRoot_etaPoly {n : ℕ} (hn : 3 ≤ n) :
    IsGreatest {x : ℝ | (etaPoly n).IsRoot x} (etaRoot n) ∧ (n : ℝ) / 2 < etaRoot n := by
  have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ha_neg : (etaPoly n).eval ((n : ℝ) / 2) < 0 := by
    rw [eval_etaPoly]; nlinarith
  have hb_pos : 0 < (etaPoly n).eval ((n : ℝ) + 1) := by
    rw [eval_etaPoly]; nlinarith
  have hab : (n : ℝ) / 2 ≤ (n : ℝ) + 1 := by linarith
  obtain ⟨r, ⟨hr_lo, _⟩, hr_eq⟩ := intermediate_value_Icc hab (etaPoly n).continuous.continuousOn
    ⟨ha_neg.le, hb_pos.le⟩
  have hr_gt : (n : ℝ) / 2 < r := lt_of_le_of_ne hr_lo fun heq ↦ by linarith [heq ▸ hr_eq]
  have hfin : {x : ℝ | (etaPoly n).IsRoot x}.Finite := by
    refine ((etaPoly n).roots.toFinset.finite_toSet).subset fun x hx ↦ ?_
    simpa [mem_roots (etaPoly_ne_zero n)] using hx
  have hne : {x : ℝ | (etaPoly n).IsRoot x}.Nonempty := ⟨r, hr_eq⟩
  obtain ⟨m, hm_great⟩ := hfin.exists_maximalFor id _ hne
  have hm_top : IsGreatest {x : ℝ | (etaPoly n).IsRoot x} m :=
    ⟨hm_great.1, fun y hy ↦ le_of_not_gt fun hmy ↦ not_le.mpr hmy (hm_great.2 hy hmy.le)⟩
  rw [etaRoot_def, hm_top.csSup_eq]
  exact ⟨hm_top, lt_of_lt_of_le hr_gt (hm_top.2 hr_eq)⟩

/-- Target spectral bound in Theorem 5.1 for `(K₁ ∨ P₄)`-free graphs on
`n ≥ 6` vertices. -/
noncomputable def fanFourSpectralBound (n : ℕ) : ℝ :=
  if n % 2 = 1 then ((n : ℝ) + 1) / 2
  else if n % 4 = 0 then (1 + Real.sqrt ((n : ℝ) ^ 2 + 1)) / 2
  else etaRoot n

/-- Definitional unfolding of `fanFourSpectralBound`. -/
lemma fanFourSpectralBound_def (n : ℕ) :
    fanFourSpectralBound n =
      if n % 2 = 1 then ((n : ℝ) + 1) / 2
      else if n % 4 = 0 then (1 + Real.sqrt ((n : ℝ) ^ 2 + 1)) / 2
      else etaRoot n := by rfl

end Papers.arxiv_2406_17820

end
