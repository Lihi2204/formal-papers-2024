module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Chahua, Juan Gutierrez, "On Tuza's
   Conjecture in Dense Graphs", arXiv:2405.11409v1, https://arxiv.org/abs/2405.11409v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.SteinerTripleExistence
public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import PaperLib.Combinatorics.TrianglePacking.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Triangle Packing Number of Complete Graphs

Formalization of Proposition 7 (`\label{prop:pK}`, Feder–Subi's exact formula for $\nu(K_n)$)
and its lower-bound corollaries from Luis Chahua and Juan Gutiérrez, *On Tuza's Conjecture in
Dense Graphs* (`arXiv:2405.11409`), proved under standard Lean axioms on `SimpleGraph`.

## Main declarations

- `Papers.arxiv_2405_11409.federSubiDefect`, `federSubiDefect_def`,
  `federSubiDefect_le_choose_two`: defect $k(n)$ and bound $k(n) \le \binom{n}{2}$.
- `Papers.arxiv_2405_11409.maxEdgeDisjointTriangles_top_le`:
  $3\nu(K_n) \le \binom{n}{2} - k(n)$.
- `Papers.arxiv_2405_11409.three_mul_maxEdgeDisjointTriangles_top_eq`,
  `three_mul_maxEdgeDisjointTriangles_top_eq_of_fintype`,
  `maxEdgeDisjointTriangles_top_eq_real`,
  `maxEdgeDisjointTriangles_top_eq_real_of_fintype`, and
  `maxEdgeDisjointTriangles_top_eq_real_of_mod_six_eq_{one_or_three,five,zero_or_two,four}`:
  exact Feder–Subi formula for $n \ge 2$.
- `Papers.arxiv_2405_11409.maxEdgeDisjointTriangles_top_lower_bound`,
  `maxEdgeDisjointTriangles_top_lower_bound_of_fintype`,
  `six_mul_maxEdgeDisjointTriangles_top_ge_of_five_le`,
  `six_mul_maxEdgeDisjointTriangles_top_ge_of_five_le_of_fintype`,
  `maxEdgeDisjointTriangles_top_ge_choose_two_of_five_le`,
  `maxEdgeDisjointTriangles_top_ge_choose_two_of_five_le_of_fintype`:
  lower bounds for $n \ge 2$ and $n \ge 5$.

## Source correspondence

- `\label{prop:pK}` (`split2.tex:28–43`) and `split2.tex:95`: `federSubiDefect`,
  `maxEdgeDisjointTriangles_top_le`, `three_mul_maxEdgeDisjointTriangles_top_eq`,
  `three_mul_maxEdgeDisjointTriangles_top_eq_of_fintype`,
  `maxEdgeDisjointTriangles_top_eq_real`, `maxEdgeDisjointTriangles_top_eq_real_of_fintype`,
  residue-class forms, and the lower bounds `maxEdgeDisjointTriangles_top_lower_bound`,
  `maxEdgeDisjointTriangles_top_lower_bound_of_fintype`,
  `six_mul_maxEdgeDisjointTriangles_top_ge_of_five_le`,
  `six_mul_maxEdgeDisjointTriangles_top_ge_of_five_le_of_fintype`,
  `maxEdgeDisjointTriangles_top_ge_choose_two_of_five_le`,
  `maxEdgeDisjointTriangles_top_ge_choose_two_of_five_le_of_fintype`.
-/

public section

open Finset

namespace Papers.arxiv_2405_11409

/-! ### Feder–Subi defect function and upper bound -/

section DefectAndUpperBound

/-- The edge-defect function $k(n)$ in Feder–Subi's exact formula
$\nu(K_n) = \frac{1}{3}(\binom{n}{2} - k(n))$. -/
def federSubiDefect (n : ℕ) : ℕ :=
  match n % 6 with | 1 | 3 => 0 | 5 => 4 | 0 | 2 => n / 2 | _ => n / 2 + 1

/-- Definitional expansion of `federSubiDefect`. -/
theorem federSubiDefect_def (n : ℕ) :
    federSubiDefect n =
      match n % 6 with | 1 | 3 => 0 | 5 => 4 | 0 | 2 => n / 2 | _ => n / 2 + 1 := by
  unfold federSubiDefect; rfl

private lemma federSubiDefect_eq (n : ℕ) :
    federSubiDefect n = if n % 6 = 1 ∨ n % 6 = 3 then 0
      else if n % 6 = 5 then 4 else if n % 6 = 4 then n / 2 + 1 else n / 2 := by
  rw [federSubiDefect_def]; have h : n % 6 < 6 := Nat.mod_lt n (by decide)
  interval_cases hm : n % 6 <;> simp

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel]
  rcases Nat.even_mul_pred_self n with ⟨m, hm⟩; exact ⟨m, by omega⟩

/-- For every `n : ℕ`, `federSubiDefect n ≤ n.choose 2`. -/
theorem federSubiDefect_le_choose_two (n : ℕ) : federSubiDefect n ≤ n.choose 2 := by
  rw [federSubiDefect_eq, Nat.choose_two_right]
  by_cases hn4 : n < 4
  · interval_cases n <;> simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have hm1 : m + 4 - 1 = m + 3 := by omega
    have hdiv : (m + 4) / 2 + 1 ≤ (m + 4) * (m + 4 - 1) / 2 :=
      (Nat.le_div_iff_mul_le (by decide)).mpr <| by
        have := Nat.div_mul_le_self (m + 4) 2; rw [hm1]; nlinarith
    have h4 : 4 ≤ (m + 4) * (m + 4 - 1) / 2 :=
      (Nat.le_div_iff_mul_le (by decide)).mpr <| by rw [hm1]; nlinarith
    split_ifs <;> first | exact Nat.zero_le _ | exact h4 | exact hdiv | omega

private lemma card_edgeFinset_top (V : Type*) [Fintype V] [DecidableEq V] :
    #(⊤ : SimpleGraph V).edgeFinset = (Fintype.card V).choose 2 := by
  classical
  have hsum := (⊤ : SimpleGraph V).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : V, (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := fun v ↦ by
    rw [SimpleGraph.degree, show (⊤ : SimpleGraph V).neighborFinset v = univ.erase v by
      ext w; simp [eq_comm], card_erase_of_mem (mem_univ v), card_univ]
  simp only [hdeg, sum_const, card_univ, smul_eq_mul] at hsum; rw [Nat.choose_two_right]; omega

private def leftoverGraph {n : ℕ} (P : Finset (Finset (Fin n))) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∀ t ∈ P, ¬ (u ∈ t ∧ v ∈ t)
  symm.symm _ _ h := ⟨h.1.symm, fun t ht ⟨hv, hu⟩ ↦ h.2 t ht ⟨hu, hv⟩⟩
  loopless.irrefl _ h := h.1 rfl

private instance instDecidableLeftoverAdj {n : ℕ} (P : Finset (Finset (Fin n))) :
    DecidableRel (leftoverGraph P).Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ∀ t ∈ P, ¬ (u ∈ t ∧ v ∈ t)))

private def triEdges {n : ℕ} (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  t.sym2.filter (¬ ·.IsDiag)

private lemma card_triEdges_of_isNClique {n : ℕ} {t : Finset (Fin n)}
    (ht : (⊤ : SimpleGraph (Fin n)).IsNClique 3 t) : #(triEdges t) = 3 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
  have heq : triEdges ({a, b, c} : Finset (Fin n)) = {s(a, b), s(a, c), s(b, c)} := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [triEdges, mem_filter, mem_sym2_iff, Sym2.mk_isDiag_iff, mem_insert,
      mem_singleton, Sym2.mem_iff]
    refine ⟨fun ⟨huv, _⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases huv u (Or.inl rfl) with rfl | rfl | rfl <;>
        rcases huv v (Or.inr rfl) with rfl | rfl | rfl <;> simp_all [Sym2.eq_swap]
    · rcases h with h | h | h <;> rw [Sym2.eq_iff] at h <;>
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨by rintro w (rfl | rfl) <;> simp, by simp [hab.ne, hac.ne, hbc.ne, Ne.symm]⟩
  rw [heq, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
    simp [hab.ne, hac.ne, hbc.ne]

private lemma pair_subset_inter_absurd {V : Type*} [DecidableEq V] {P : Finset (Finset V)}
    (hP : (⊤ : SimpleGraph V).IsEdgeDisjointTriangleFamily P) {s t : Finset V}
    (hs : s ∈ P) (ht : t ∈ P) (hne : s ≠ t) {u v : V} (huv : u ≠ v)
    (hus : u ∈ s) (hut : u ∈ t) (hvs : v ∈ s) (hvt : v ∈ t) : False := by
  have h2 := (card_pair huv).symm ▸ card_le_card
    (insert_subset_iff.mpr ⟨mem_inter.mpr ⟨hus, hut⟩, by simp [hvs, hvt]⟩ : {u, v} ⊆ s ∩ t)
  have h1 := hP.card_inter_le_one hs ht hne; omega

private lemma leftover_card_eq {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : (⊤ : SimpleGraph (Fin n)).IsEdgeDisjointTriangleFamily P) :
    #(leftoverGraph P).edgeFinset + 3 * #P = n.choose 2 := by
  let H := leftoverGraph P
  have hdisj_tri : (P : Set (Finset (Fin n))).PairwiseDisjoint triEdges := fun s hs t ht hne ↦
    disjoint_left.mpr fun e hes het ↦ by
      induction e using Sym2.ind with | _ u v =>
      simp only [triEdges, mem_filter, mem_sym2_iff, Sym2.mem_iff, Sym2.mk_isDiag_iff] at hes het
      exact pair_subset_inter_absurd hP hs ht hne hes.2 (hes.1 u (Or.inl rfl))
        (het.1 u (Or.inl rfl)) (hes.1 v (Or.inr rfl)) (het.1 v (Or.inr rfl))
  have hcard_union : #(P.biUnion triEdges) = 3 * #P := by
    rw [card_biUnion hdisj_tri, sum_congr rfl (g := fun _ ↦ 3) fun t ht ↦
      card_triEdges_of_isNClique (hP.isNClique ht)]; simp [mul_comm]
  have hdisj : Disjoint H.edgeFinset (P.biUnion triEdges) :=
    disjoint_left.mpr fun e heH heP ↦ by
      induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heH
      rcases mem_biUnion.mp heP with ⟨t, ht, het⟩
      simp only [triEdges, mem_filter, mem_sym2_iff] at het
      exact heH.2 t ht ⟨het.1 u (Sym2.mem_mk_left _ _), het.1 v (Sym2.mem_mk_right _ _)⟩
  have hunion : H.edgeFinset ∪ P.biUnion triEdges = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_biUnion,
      SimpleGraph.top_adj, triEdges, mem_filter, mem_sym2_iff, Sym2.mem_iff, Sym2.mk_isDiag_iff]
    dsimp only [H, leftoverGraph]
    refine ⟨by rintro (⟨huv, _⟩ | ⟨t, _, _, huv⟩) <;> exact huv, fun huv ↦
      if hex : ∃ t ∈ P, u ∈ t ∧ v ∈ t then hex.elim fun t ⟨ht, hu, hv⟩ ↦
        Or.inr ⟨t, ht, fun w hw ↦ by rcases hw with rfl | rfl <;> assumption, huv⟩
      else Or.inl ⟨huv, fun t ht h ↦ hex ⟨t, ht, h.1, h.2⟩⟩⟩
  rw [← hcard_union, ← card_union_of_disjoint hdisj, hunion, card_edgeFinset_top]; simp

private lemma leftover_degree_eq {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : (⊤ : SimpleGraph (Fin n)).IsEdgeDisjointTriangleFamily P) (v : Fin n) :
    (leftoverGraph P).degree v + 2 * #(P.filter (v ∈ ·)) = n - 1 := by
  let H := leftoverGraph P; let Pv := P.filter (v ∈ ·)
  have hdisj_t : (Pv : Set (Finset (Fin n))).PairwiseDisjoint (·.erase v) := fun s hs t ht hne ↦
    disjoint_left.mpr fun u hus hut ↦ by
      rw [mem_erase] at hus hut; rw [mem_coe, mem_filter] at hs ht
      exact pair_subset_inter_absurd hP hs.1 ht.1 hne hus.1.symm hs.2 ht.2 hus.2 hut.2
  have hcard_tri : #(Pv.biUnion (·.erase v)) = 2 * #Pv := by
    rw [card_biUnion hdisj_t, sum_congr rfl (g := fun _ ↦ 2) fun t ht ↦ by
      rw [mem_filter] at ht; rw [card_erase_of_mem ht.2, (hP.isNClique ht.1).card_eq]]
    simp [mul_comm]
  have hdisj : Disjoint (H.neighborFinset v) (Pv.biUnion (·.erase v)) :=
    disjoint_left.mpr fun u huH huP ↦ by
      rw [SimpleGraph.mem_neighborFinset] at huH; obtain ⟨t, ht, hut⟩ := mem_biUnion.mp huP
      rw [mem_filter] at ht; rw [mem_erase] at hut; exact huH.2 t ht.1 ⟨ht.2, hut.2⟩
  have hunion : H.neighborFinset v ∪ Pv.biUnion (·.erase v) = univ.erase v := by
    ext u
    simp only [mem_union, SimpleGraph.mem_neighborFinset, mem_biUnion, mem_erase, mem_univ,
      and_true, mem_filter, Pv]
    dsimp only [H, leftoverGraph]
    refine ⟨by rintro (⟨hvu, _⟩ | ⟨t, _, huv, _⟩) <;> first | exact hvu.symm | exact huv,
      fun huv ↦ if hex : ∃ t ∈ P, v ∈ t ∧ u ∈ t then hex.elim fun t ⟨ht, hv, hu⟩ ↦
        Or.inr ⟨t, ⟨ht, hv⟩, huv, hu⟩ else Or.inl ⟨huv.symm, fun t ht h ↦ hex ⟨t, ht, h.1, h.2⟩⟩⟩
  rw [SimpleGraph.degree, ← hcard_tri, ← card_union_of_disjoint hdisj, hunion,
    card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]

/-- Upper bound in Proposition 7 (`\label{prop:pK}`, `split2.tex:28-43`): for every `n : ℕ`,
`3 * (⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles ≤ n.choose 2 - federSubiDefect n`. -/
theorem maxEdgeDisjointTriangles_top_le (n : ℕ) :
    3 * (⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles ≤ n.choose 2 - federSubiDefect n := by
  obtain ⟨P, hP, hcard⟩ :=
    (⊤ : SimpleGraph (Fin n)).exists_isEdgeDisjointTriangleFamily_card_eq_maxEdgeDisjointTriangles
  rw [← hcard]; let H := leftoverGraph P
  have hchoose := leftover_card_eq hP
  change #H.edgeFinset + 3 * #P = n.choose 2 at hchoose
  have hhand : ∑ v : Fin n, H.degree v = 2 * #H.edgeFinset := H.sum_degrees_eq_twice_card_edges
  have h_even : n % 2 = 0 → n / 2 ≤ #H.edgeFinset := fun hev ↦ by
    have hdeg_pos : ∀ v : Fin n, 1 ≤ H.degree v := fun v ↦ by
      have hn0 := Fin.pos v; have hv := leftover_degree_eq hP v
      change H.degree v + 2 * #(P.filter (v ∈ ·)) = n - 1 at hv; omega
    have hsum_ge := sum_le_sum (s := univ) fun v _ ↦ hdeg_pos v; simp at hsum_ge; omega
  have hdef : federSubiDefect n ≤ #H.edgeFinset := by
    rw [federSubiDefect_eq]; split_ifs with h13 h5 h4
    · exact Nat.zero_le _
    · set q := n / 6; have hn : n = 6 * q + 5 := by omega
      have hq : 2 * n.choose 2 = 6 * (6 * q ^ 2 + 9 * q + 3) + 2 := by
        rw [two_mul_choose_two, hn, show 6 * q + 5 - 1 = 6 * q + 4 by omega]; ring
      by_cases h0 : #H.edgeFinset = 0
      · omega
      · obtain ⟨e, he⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
        induction e using Sym2.ind with | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        have hdeg2 : ∀ w : Fin n, 0 < H.degree w → 2 ≤ H.degree w := fun w hw ↦ by
          have hwe := leftover_degree_eq hP w
          change H.degree w + 2 * #(P.filter (w ∈ ·)) = n - 1 at hwe; omega
        have hu2 := hdeg2 u (card_pos.mpr ⟨v, (H.mem_neighborFinset u v).mpr he⟩)
        have hv2 := hdeg2 v (card_pos.mpr ⟨u, (H.mem_neighborFinset v u).mpr he.symm⟩)
        have hsum_ge : H.degree u + H.degree v ≤ ∑ w : Fin n, H.degree w := by
          rw [← sum_pair he.ne (f := fun w ↦ H.degree w)]
          exact sum_le_sum_of_subset (subset_univ _)
        omega
    · have he := h_even (by omega); set q := n / 6; have hn : n = 6 * q + 4 := by omega
      have hq : 2 * n.choose 2 = 6 * (6 * q ^ 2 + 7 * q + 2) := by
        rw [two_mul_choose_two, hn, show 6 * q + 4 - 1 = 6 * q + 3 by omega]; ring
      omega
    · exact h_even (by omega)
  omega

end DefectAndUpperBound

/-! ### General packing builders: Steiner triple systems, vertex deletion, and factor join -/

section PackingBuilders

private lemma isEdgeDisjointTriangleFamily_top_of_isSteinerTriple {V : Type*}
    [DecidableEq V] {blocks : Finset (Finset V)} [IsSteinerTriple blocks] :
    (⊤ : SimpleGraph V).IsEdgeDisjointTriangleFamily blocks := by
  refine ⟨fun s hs ↦ ⟨fun _ _ _ _ h ↦ h, SteinerTriple.card_of_mem hs⟩,
    fun s hs t ht hne ↦ by_contra fun hgt ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < #(s ∩ t))
  exact hne (SteinerTriple.eq_of_mem_of_mem hs ht hxy (mem_inter.mp hx).1 (mem_inter.mp hy).1
    (mem_inter.mp hx).2 (mem_inter.mp hy).2)

private lemma maxEdgeDisjointTriangles_top_ge_of_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (hcard : Fintype.card V = n) {P : Finset (Finset V)}
    (hP : (⊤ : SimpleGraph V).IsEdgeDisjointTriangleFamily P) :
    #P ≤ (⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles := by
  rw [← SimpleGraph.maxEdgeDisjointTriangles_eq_of_iso
    (SimpleGraph.Iso.completeGraph (Fintype.equivOfCardEq (by simpa using hcard)))]
  exact hP.card_le_maxEdgeDisjointTriangles

private lemma maxEdgeDisjointTriangles_top_ge_of_delete_vertex {V : Type*} [Fintype V]
    [DecidableEq V] {n : ℕ} (hcard : Fintype.card V = n + 1) (v₀ : V) {P : Finset (Finset V)}
    (hP : (⊤ : SimpleGraph V).IsEdgeDisjointTriangleFamily P) :
    #P - #(P.filter (v₀ ∈ ·)) ≤ (⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles := by
  let W := {v : V // v ≠ v₀}; let f : W ↪ V := Function.Embedding.subtype (· ≠ v₀)
  let P_out := P.filter (v₀ ∉ ·); let P' : Finset (Finset W) := P_out.image (·.subtype (· ≠ v₀))
  have hmap : ∀ t ∈ P_out, (t.subtype (· ≠ v₀)).map f = t := fun t ht ↦ by
    ext x; simp only [mem_map, f]; exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ mem_subtype.mp ha,
      fun hx ↦ ⟨⟨x, fun h ↦ (mem_filter.mp ht).2 (h ▸ hx)⟩, mem_subtype.mpr hx, rfl⟩⟩
  have hcard_P' : #P' = #P - #(P.filter (v₀ ∈ ·)) := by
    have hsum := card_filter_add_card_filter_not (s := P) (fun t ↦ v₀ ∈ t)
    rw [card_image_of_injOn fun s hs t ht heq ↦ by rw [← hmap s hs, ← hmap t ht, heq]]
    change #(P.filter (v₀ ∈ ·)) + #P_out = #P at hsum; omega
  have hP' : (⊤ : SimpleGraph W).IsEdgeDisjointTriangleFamily P' := by
    refine ⟨fun s hs ↦ ?_, fun s₁ hs₁ s₂ hs₂ hne ↦ ?_⟩
    · rcases mem_image.mp hs with ⟨t, ht, rfl⟩
      have hcm := (t.subtype (· ≠ v₀)).card_map f; rw [hmap t ht] at hcm
      exact ⟨fun _ _ _ _ h ↦ h, hcm.symm ▸ (hP.isNClique (mem_filter.mp ht).1).card_eq⟩
    · rcases mem_image.mp hs₁ with ⟨t₁, ht₁, rfl⟩; rcases mem_image.mp hs₂ with ⟨t₂, ht₂, rfl⟩
      rw [← card_map f, map_inter, hmap t₁ ht₁, hmap t₂ ht₂]
      exact hP.card_inter_le_one (mem_filter.mp ht₁).1 (mem_filter.mp ht₂).1
        (fun h ↦ hne (by rw [h]))
  have hcard_W : Fintype.card W = n := by
    have hc := Fintype.card_subtype_compl (· = v₀); rw [Fintype.card_subtype_eq v₀] at hc
    change Fintype.card W = Fintype.card V - 1 at hc; omega
  rw [← hcard_P']; exact maxEdgeDisjointTriangles_top_ge_of_card_eq hcard_W hP'

private lemma sym2_eq_mk_of_mem_toFinset {α : Type*} [DecidableEq α] {e : Sym2 α} {x y : α}
    (hx : x ∈ e.toFinset) (hy : y ∈ e.toFinset) (hxy : x ≠ y) : e = s(x, y) := by
  induction e using Sym2.ind with | _ a b =>
  simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | exact (hxy rfl).elim | rfl | exact Sym2.eq_swap

private lemma sym2_eq_of_mem_toFinset {α : Type*} [DecidableEq α] {e₁ e₂ : Sym2 α}
    (hd₁ : ¬ e₁.IsDiag) (heq : e₁.toFinset = e₂.toFinset) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with | _ a b =>
  exact (sym2_eq_mk_of_mem_toFinset (heq ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b))
    (heq ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_right a b))
    (Sym2.mk_isDiag_iff.not.mp hd₁)).symm

private lemma isEdgeDisjointTriangleFamily_union {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {P Q : Finset (Finset V)}
    (hP : G.IsEdgeDisjointTriangleFamily P) (hQ : G.IsEdgeDisjointTriangleFamily Q)
    (hPQ : ∀ s ∈ P, ∀ t ∈ Q, #(s ∩ t) ≤ 1) :
    G.IsEdgeDisjointTriangleFamily (P ∪ Q) ∧ Disjoint P Q := by
  refine ⟨⟨fun s hs ↦ (mem_union.mp hs).elim hP.isNClique hQ.isNClique, fun s hs t ht hne ↦ ?_⟩,
    disjoint_left.mpr fun s hsP hsQ ↦ by
      have := hPQ s hsP s hsQ; rw [inter_self, (hP.isNClique hsP).card_eq] at this; omega⟩
  rcases mem_union.mp (mem_coe.mp hs) with hs | hs <;>
    rcases mem_union.mp (mem_coe.mp ht) with ht | ht
  exacts [hP.card_inter_le_one hs ht hne, hPQ s hs t ht,
    by rw [inter_comm]; exact hPQ t ht s hs, hQ.card_inter_le_one hs ht hne]

private lemma factorJoinPacking {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (hB : Even (Fintype.card B)) (P_A : Finset (Finset A))
    (T_B : Finset (Finset B)) (H : A → SimpleGraph B)
    (hPA : (⊤ : SimpleGraph A).IsEdgeDisjointTriangleFamily P_A)
    (hTB : (⊤ : SimpleGraph B).IsEdgeDisjointTriangleFamily T_B)
    (hHk : ∀ a, (⊤ : SimpleGraph B).IsKFactor (H a) 1)
    (hHdisj : Pairwise fun a₁ a₂ ↦ Disjoint (H a₁) (H a₂))
    (hHT : ∀ a u v, (H a).Adj u v → ∀ t ∈ T_B, ¬ (u ∈ t ∧ v ∈ t)) :
    ∃ P : Finset (Finset (A ⊕ B)),
      (⊤ : SimpleGraph (A ⊕ B)).IsEdgeDisjointTriangleFamily P ∧
      #P = #P_A + #T_B + Fintype.card A * (Fintype.card B / 2) ∧
      ∀ v₀ : A, #(P.filter (Sum.inl v₀ ∈ ·)) = #(P_A.filter (v₀ ∈ ·)) + Fintype.card B / 2 := by
  classical
  let inlE : A ↪ A ⊕ B := .inl; let inrE : B ↪ A ⊕ B := .inr
  let Q_A := P_A.image (Finset.map inlE); let Q_B := T_B.image (Finset.map inrE)
  let crossTri : (a : A) × Sym2 B → Finset (A ⊕ B) :=
    fun ⟨a, e⟩ ↦ insert (Sum.inl a) (e.toFinset.map inrE)
  let sig := univ.sigma fun a ↦ (H a).edgeFinset; let Q_X := sig.image crossTri
  have hcard_Ha : ∀ a : A, #(H a).edgeFinset = Fintype.card B / 2 := fun a ↦ by
    have hsum := (H a).sum_degrees_eq_twice_card_edges
    simp only [(hHk a).degree_eq, sum_const, card_univ, smul_eq_mul, mul_one] at hsum
    obtain ⟨m, _⟩ := hB; omega
  have huniq : ∀ {a x y z}, (H a).Adj x y → (H a).Adj x z → y = z := fun {a x y z} hy hz ↦ by
    obtain ⟨w, hw⟩ := Set.encard_eq_one.mp ((hHk a).encard_neighborSet x)
    rw [← SimpleGraph.mem_neighborSet, hw, Set.mem_singleton_iff] at hy hz; exact hy.trans hz.symm
  have h_edge_disj : ∀ {a : A} {e₁ e₂ : Sym2 B}, e₁ ∈ (H a).edgeFinset → e₂ ∈ (H a).edgeFinset →
      e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset := fun {a e₁ e₂} he₁ he₂ hne ↦
    disjoint_left.mpr fun v hv₁ hv₂ ↦ by
      induction e₁ using Sym2.ind with | _ x₁ y₁ => induction e₂ using Sym2.ind with | _ x₂ y₂ =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he₁ he₂
      simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hv₁ hv₂
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl <;> apply hne
      exacts [by rw [huniq he₁ he₂], by rw [huniq he₁ he₂.symm, Sym2.eq_swap],
        by rw [huniq he₁.symm he₂, Sym2.eq_swap], by rw [huniq he₁.symm he₂.symm]]
  have hcross_e_inj : ∀ {a : A} {e₁ e₂ : Sym2 B}, e₁ ∈ (H a).edgeFinset →
      crossTri ⟨a, e₁⟩ = crossTri ⟨a, e₂⟩ → e₁ = e₂ := fun {a e₁ e₂} he₁ heq ↦
    sym2_eq_of_mem_toFinset ((H a).not_isDiag_of_mem_edgeFinset he₁)
      (Finset.ext fun b ↦ by simpa [crossTri, inrE] using congrArg (Sum.inr b ∈ ·) heq)
  have hcross_inj : Set.InjOn crossTri sig := fun ⟨a₁, e₁⟩ h₁ ⟨a₂, e₂⟩ h₂ heq ↦ by
    have hmem : Sum.inl a₁ ∈ crossTri ⟨a₂, e₂⟩ := heq ▸ mem_insert_self _ _
    have ha : a₁ = a₂ := by simpa [crossTri, inrE] using hmem
    subst ha; exact congrArg (Sigma.mk a₁) (hcross_e_inj (mem_sigma.mp h₁).2 heq)
  have hQA : (⊤ : SimpleGraph (A ⊕ B)).IsEdgeDisjointTriangleFamily Q_A := by
    simpa [Q_A, map_eq_image] using ((SimpleGraph.isEdgeDisjointTriangleFamily_map_iff
      inlE).mpr hPA).mono (le_top : (⊤ : SimpleGraph A).map inlE ≤ ⊤)
  have hQB : (⊤ : SimpleGraph (A ⊕ B)).IsEdgeDisjointTriangleFamily Q_B := by
    simpa [Q_B, map_eq_image] using ((SimpleGraph.isEdgeDisjointTriangleFamily_map_iff
      inrE).mpr hTB).mono (le_top : (⊤ : SimpleGraph B).map inrE ≤ ⊤)
  have hQX : (⊤ : SimpleGraph (A ⊕ B)).IsEdgeDisjointTriangleFamily Q_X := by
    refine ⟨fun s hs ↦ ?_, fun s₁ hs₁ s₂ hs₂ hne ↦ ?_⟩
    · rcases mem_image.mp hs with ⟨⟨a, e⟩, hm, rfl⟩
      have he := (mem_sigma.mp hm).2; induction e using Sym2.ind with | _ b₁ b₂ =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      exact ⟨fun _ _ _ _ h ↦ h, by dsimp only [crossTri]; rw [card_insert_of_notMem
        (by simp [inrE]), card_map, Sym2.toFinset_mk_eq, card_pair he.ne]⟩
    · rcases mem_image.mp (mem_coe.mp hs₁) with ⟨⟨a₁, e₁⟩, h₁, rfl⟩
      rcases mem_image.mp (mem_coe.mp hs₂) with ⟨⟨a₂, e₂⟩, h₂, rfl⟩
      have he₁ := (mem_sigma.mp h₁).2; have he₂ := (mem_sigma.mp h₂).2; by_cases ha : a₁ = a₂
      · subst ha
        have hde := h_edge_disj he₁ he₂ (fun h ↦ hne (congrArg (fun e ↦ crossTri ⟨a₁, e⟩) h))
        refine (card_le_card fun z hz ↦ ?_).trans (card_singleton (Sum.inl a₁)).le
        rcases mem_insert.mp (mem_inter.mp hz).1 with rfl | h1
        · exact mem_singleton_self _
        · rcases mem_map.mp h1 with ⟨b, hb₁, rfl⟩
          have hb₂ : b ∈ e₂.toFinset := by simpa [crossTri, inrE] using (mem_inter.mp hz).2
          exact (disjoint_left.mp hde hb₁ hb₂).elim
      · refine card_le_one.mpr fun x hx y hy ↦ by_contra fun hxy ↦ ?_
        have inr_of : ∀ z ∈ crossTri ⟨a₁, e₁⟩ ∩ crossTri ⟨a₂, e₂⟩,
            ∃ b, z = Sum.inr b ∧ b ∈ e₁.toFinset ∧ b ∈ e₂.toFinset := fun z hz ↦ by
          rcases mem_insert.mp (mem_inter.mp hz).1 with rfl | h1
          · have := (mem_inter.mp hz).2; simp [crossTri, inrE, ha] at this
          · rcases mem_map.mp h1 with ⟨b, hb₁, rfl⟩
            exact ⟨b, rfl, hb₁, by simpa [crossTri, inrE] using (mem_inter.mp hz).2⟩
        obtain ⟨b₁, rfl, h11, h12⟩ := inr_of x hx; obtain ⟨b₂, rfl, h21, h22⟩ := inr_of y hy
        have heq := (sym2_eq_mk_of_mem_toFinset h11 h21 (fun h ↦ hxy (congrArg Sum.inr h))).trans
          (sym2_eq_mk_of_mem_toFinset h12 h22 (fun h ↦ hxy (congrArg Sum.inr h))).symm
        rw [SimpleGraph.mem_edgeFinset] at he₁ he₂
        exact Set.disjoint_left.mp (SimpleGraph.disjoint_edgeSet.mpr (hHdisj ha)) he₁ (heq ▸ he₂)
  have cAB : ∀ sA ∈ Q_A, ∀ sB ∈ Q_B, #(sA ∩ sB) ≤ 1 := fun _ hsA _ hsB ↦
    card_le_one.mpr fun _ hx _ _ ↦ by
      obtain ⟨_, _, rfl⟩ := mem_image.mp hsA; obtain ⟨_, _, rfl⟩ := mem_image.mp hsB
      obtain ⟨_, _, rfl⟩ := mem_map.mp (mem_inter.mp hx).1
      have := (mem_inter.mp hx).2; simp [inlE, inrE] at this
  have cAX : ∀ sA ∈ Q_A, ∀ sX ∈ Q_X, #(sA ∩ sX) ≤ 1 := fun _ hsA _ hsX ↦
    card_le_one.mpr fun x hx y hy ↦ by
      obtain ⟨tA, _, rfl⟩ := mem_image.mp hsA; obtain ⟨⟨a, e⟩, _, rfl⟩ := mem_image.mp hsX
      have eq_a : ∀ z ∈ tA.map inlE ∩ crossTri ⟨a, e⟩, z = Sum.inl a := fun z hz ↦ by
        obtain ⟨_, _, rfl⟩ := mem_map.mp (mem_inter.mp hz).1
        exact congrArg Sum.inl (by simpa [crossTri, inlE, inrE] using (mem_inter.mp hz).2)
      exact (eq_a x hx).trans (eq_a y hy).symm
  have cBX : ∀ sB ∈ Q_B, ∀ sX ∈ Q_X, #(sB ∩ sX) ≤ 1 := fun _ hsB _ hsX ↦
    card_le_one.mpr fun x hx y hy ↦ by
      obtain ⟨tB, htB, rfl⟩ := mem_image.mp hsB; obtain ⟨⟨a, e⟩, hm, rfl⟩ := mem_image.mp hsX
      have he := (mem_sigma.mp hm).2; rw [SimpleGraph.mem_edgeFinset] at he
      have mem_int : ∀ z ∈ tB.map inrE ∩ crossTri ⟨a, e⟩,
          ∃ b ∈ tB, z = Sum.inr b ∧ b ∈ e.toFinset := fun z hz ↦ by
        obtain ⟨b, hb, rfl⟩ := mem_map.mp (mem_inter.mp hz).1
        exact ⟨b, hb, rfl, by simpa [crossTri, inrE] using (mem_inter.mp hz).2⟩
      obtain ⟨b₁, hb₁, rfl, he₁⟩ := mem_int x hx; obtain ⟨b₂, hb₂, rfl, he₂⟩ := mem_int y hy
      by_contra hne; have he' := sym2_eq_mk_of_mem_toFinset he₁ he₂ (mt (congrArg Sum.inr) hne)
      rw [he', SimpleGraph.mem_edgeSet] at he; exact hHT a b₁ b₂ he tB htB ⟨hb₁, hb₂⟩
  obtain ⟨h_AB, hdisj_AB⟩ := isEdgeDisjointTriangleFamily_union hQA hQB cAB
  obtain ⟨h_ABX, hdisj_ABX⟩ := isEdgeDisjointTriangleFamily_union h_AB hQX fun s hs sX hsX ↦
    (mem_union.mp hs).elim (fun hsA ↦ cAX s hsA sX hsX) (fun hsB ↦ cBX s hsB sX hsX)
  refine ⟨Q_A ∪ Q_B ∪ Q_X, h_ABX, ?_, fun v₀ ↦ ?_⟩
  · rw [card_union_of_disjoint hdisj_ABX, card_union_of_disjoint hdisj_AB,
      card_image_of_injective _ (map_injective inlE),
      card_image_of_injective _ (map_injective inrE), card_image_of_injOn hcross_inj, card_sigma]
    simp only [hcard_Ha, sum_const, card_univ, smul_eq_mul]
  · rw [filter_union, card_union_of_disjoint (hdisj_ABX.mono (filter_subset _ _)
      (filter_subset _ _)), filter_union, card_union_of_disjoint
      (hdisj_AB.mono (filter_subset _ _) (filter_subset _ _))]
    have hQA_v₀ : #(Q_A.filter (Sum.inl v₀ ∈ ·)) = #(P_A.filter (v₀ ∈ ·)) := by
      rw [filter_image, card_image_of_injective _ (map_injective inlE)]
      congr 1; ext t; simp [inlE]
    have hQB_v₀ : #(Q_B.filter (Sum.inl v₀ ∈ ·)) = 0 := card_eq_zero.mpr <|
      filter_eq_empty_iff.mpr fun _ hs ↦ by obtain ⟨_, _, rfl⟩ := mem_image.mp hs; simp [inrE]
    have hQX_v₀ : #(Q_X.filter (Sum.inl v₀ ∈ ·)) = Fintype.card B / 2 := by
      rw [← hcard_Ha v₀]
      refine (card_bij (fun e _ ↦ crossTri ⟨v₀, e⟩) (fun e he ↦ mem_filter.mpr ⟨mem_image.mpr
        ⟨⟨v₀, e⟩, mem_sigma.mpr ⟨mem_univ _, he⟩, rfl⟩, mem_insert_self _ _⟩)
        (fun _ h₁ _ _ ↦ hcross_e_inj h₁) fun s hs ↦ ?_).symm
      obtain ⟨hsX, hv₀⟩ := mem_filter.mp hs; obtain ⟨⟨a, e⟩, hae, rfl⟩ := mem_image.mp hsX
      have ha : v₀ = a := by simpa [crossTri, inrE] using hv₀
      subst ha; exact ⟨e, (mem_sigma.mp hae).2, rfl⟩
    rw [hQA_v₀, hQB_v₀, hQX_v₀, add_zero]

end PackingBuilders

/-! ### Skolem `6k + 1` Steiner triple construction and `n % 6 ∈ {0, 1}` packings -/

section SkolemConstruction

private def skolemMid (k : ℕ) (x y : ZMod (2 * k)) : ZMod (2 * k) :=
  let s := x.val + y.val
  if s % 2 = 0 then ((s / 2 % k : ℕ) : ZMod (2 * k)) else ((k + s / 2 % k : ℕ) : ZMod (2 * k))

private lemma skolemMid_comm (k : ℕ) (x y : ZMod (2 * k)) :
    skolemMid k x y = skolemMid k y x := by simp [skolemMid, add_comm]

private lemma nat_mod_two_mul_eq {s k w b : ℕ} (_hk : 0 < k) (hw : w < k) (hb : b < 2) :
    s % (2 * k) = 2 * w + b ↔ s % 2 = b ∧ s / 2 % k = w := by
  have hd := Nat.div_add_mod s (2 * k); have hd2 := Nat.div_add_mod (s / 2) k
  have h2 := Nat.div_add_mod s 2; constructor
  · intro h; rw [h, mul_assoc] at hd; refine ⟨by omega, ?_⟩
    have hdiv : s / 2 = k * (s / (2 * k)) + w := by omega
    rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
  · rintro ⟨hs2, hm⟩; rw [hm] at hd2
    have hs : s = (2 * k) * (s / 2 / k) + (2 * w + b) := by
      (conv_lhs => rw [← h2, ← hd2, hs2]); ring
    rw [hs, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private lemma skolemMid_eq_iff_of_lt {k : ℕ} (hk : 0 < k) {x y z : ZMod (2 * k)}
    (hz : z.val < k) : skolemMid k x y = z ↔ x + y = 2 * z := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have h2z : (2 * z).val = 2 * z.val := by
    rw [show 2 * z = ((2 * z.val : ℕ) : ZMod (2 * k)) by push_cast; rw [ZMod.natCast_zmod_val],
      ZMod.val_natCast_of_lt (by omega)]
  rw [← (ZMod.val_injective (n := 2 * k)).eq_iff, ← (ZMod.val_injective (n := 2 * k)).eq_iff,
    ZMod.val_add, h2z, ← Nat.add_zero (2 * z.val), nat_mod_two_mul_eq hk hz (by decide),
    skolemMid]
  split_ifs with hev
  · rw [ZMod.val_natCast_of_lt (lt_trans (Nat.mod_lt _ hk) (by omega))]
    exact ⟨fun h ↦ ⟨hev, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · have hm := Nat.mod_lt ((x.val + y.val) / 2) hk; rw [ZMod.val_natCast_of_lt (by omega)]
    exact ⟨fun h ↦ by omega, fun ⟨h, _⟩ ↦ (hev h).elim⟩

private lemma skolemMid_eq_iff_of_le {k : ℕ} (hk : 0 < k) {x y z : ZMod (2 * k)}
    (hz : k ≤ z.val) :
    skolemMid k x y = z ↔ x + y = 2 * ((z.val - k : ℕ) : ZMod (2 * k)) + 1 := by
  have : NeZero (2 * k) := ⟨by omega⟩; have hzk : z.val < 2 * k := ZMod.val_lt z
  set w : ℕ := z.val - k; have hwk : w < k := by omega
  have h2w : (2 * (w : ZMod (2 * k)) + 1).val = 2 * w + 1 := by
    rw [show 2 * (w : ZMod (2 * k)) + 1 = ((2 * w + 1 : ℕ) : ZMod (2 * k)) by push_cast; rfl,
      ZMod.val_natCast_of_lt (by omega)]
  rw [← (ZMod.val_injective (n := 2 * k)).eq_iff, ← (ZMod.val_injective (n := 2 * k)).eq_iff,
    ZMod.val_add, h2w, nat_mod_two_mul_eq hk hwk (by decide), skolemMid]
  split_ifs with hev
  · have hm := Nat.mod_lt ((x.val + y.val) / 2) hk
    rw [ZMod.val_natCast_of_lt (lt_trans hm (by omega))]; omega
  · have hm := Nat.mod_lt ((x.val + y.val) / 2) hk; rw [ZMod.val_natCast_of_lt (by omega)]
    exact ⟨fun h ↦ ⟨by omega, by omega⟩, fun ⟨_, h⟩ ↦ by omega⟩

private lemma skolemMid_eq_imp_right {k : ℕ} (hk : 0 < k) {x y₁ y₂ : ZMod (2 * k)}
    (h : skolemMid k x y₁ = skolemMid k x y₂) : y₁ = y₂ := by
  by_cases hlt : (skolemMid k x y₁).val < k
  · exact add_left_cancel (((skolemMid_eq_iff_of_lt hk hlt).mp rfl).trans
      ((skolemMid_eq_iff_of_lt hk hlt).mp h.symm).symm)
  · exact add_left_cancel (((skolemMid_eq_iff_of_le hk (Nat.le_of_not_lt hlt)).mp rfl).trans
      ((skolemMid_eq_iff_of_le hk (Nat.le_of_not_lt hlt)).mp h.symm).symm)

private lemma two_mul_mod_k_eq {k : ℕ} (hk : 0 < k) (x : ZMod (2 * k)) :
    2 * ((x.val % k : ℕ) : ZMod (2 * k)) = 2 * x := by
  have : NeZero (2 * k) := ⟨by omega⟩; have hd := Nat.div_add_mod x.val k
  apply ZMod.val_injective
  rw [show 2 * ((x.val % k : ℕ) : ZMod (2 * k)) = ((2 * (x.val % k) : ℕ) : ZMod (2 * k)) by
      push_cast; rfl,
    show 2 * x = ((2 * x.val : ℕ) : ZMod (2 * k)) by push_cast; rw [ZMod.natCast_zmod_val],
    ZMod.val_natCast, ZMod.val_natCast,
    show 2 * x.val = (2 * k) * (x.val / k) + 2 * (x.val % k) by (conv_lhs => rw [← hd]); ring,
    Nat.mul_add_mod]

private lemma eq_mod_k_of_two_mul_eq {k : ℕ} (hk : 0 < k) {x y : ZMod (2 * k)}
    (hy : y.val < k) (h : 2 * x = 2 * y) : y = ((x.val % k : ℕ) : ZMod (2 * k)) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hv := congrArg ZMod.val (h.symm.trans (two_mul_mod_k_eq hk x).symm)
  rw [show 2 * y = ((2 * y.val : ℕ) : ZMod (2 * k)) by push_cast; rw [ZMod.natCast_zmod_val],
    show 2 * ((x.val % k : ℕ) : ZMod (2 * k)) = ((2 * (x.val % k) : ℕ) : ZMod (2 * k)) by
      push_cast; rfl,
    ZMod.val_natCast_of_lt (by omega),
    ZMod.val_natCast_of_lt (by have := Nat.mod_lt x.val hk; omega)] at hv
  apply ZMod.val_injective
  rw [ZMod.val_natCast_of_lt (by have := Nat.mod_lt x.val hk; omega)]; omega

private lemma skolemMid_ne_mod_k {k : ℕ} (hk : 0 < k) {x y : ZMod (2 * k)} (hxy : x ≠ y) :
    skolemMid k x y ≠ ((x.val % k : ℕ) : ZMod (2 * k)) := by
  have : NeZero (2 * k) := ⟨by omega⟩; intro h
  have hlt : ((x.val % k : ℕ) : ZMod (2 * k)).val < k := by
    rw [ZMod.val_natCast_of_lt (lt_trans (Nat.mod_lt _ hk) (by omega))]; exact Nat.mod_lt _ hk
  exact hxy (add_left_cancel (((skolemMid_eq_iff_of_lt hk hlt).mp h).trans
    ((two_mul_mod_k_eq hk x).trans (two_mul x)))).symm

private lemma skolem_add_one_ne_self_of_even_two_mul {k : ℕ} (hk : 0 < k)
    (x w : ZMod (2 * k)) (h : x + x = 2 * w + 1) : False := by
  have : NeZero (2 * k) := ⟨by omega⟩; have hv := congrArg ZMod.val h
  have hv1 : (x + x).val % 2 = 0 := by
    rw [ZMod.val_add, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 k)]; omega
  have hv2 : (2 * w + 1).val % 2 = 1 := by
    rw [show 2 * w + 1 = ((2 * w.val + 1 : ℕ) : ZMod (2 * k)) by
      push_cast; rw [ZMod.natCast_zmod_val], ZMod.val_natCast,
      Nat.mod_mod_of_dvd _ (dvd_mul_right 2 k)]; omega
  omega

private def skolemVert (k : ℕ) (c : Fin k) : Finset ((ZMod (2 * k) × Fin 3) ⊕ Unit) :=
  {Sum.inl ((c.1 : ZMod (2 * k)), 0), Sum.inl ((c.1 : ZMod (2 * k)), 1),
   Sum.inl ((c.1 : ZMod (2 * k)), 2)}

private def skolemInf (k : ℕ) (c : Fin k) (i : Fin 3) :
    Finset ((ZMod (2 * k) × Fin 3) ⊕ Unit) :=
  {Sum.inl (((c.1 + k : ℕ) : ZMod (2 * k)), i), Sum.inl ((c.1 : ZMod (2 * k)), i + 1), Sum.inr ()}

private def skolemSlant (k : ℕ) (x y : ZMod (2 * k)) (i : Fin 3) :
    Finset ((ZMod (2 * k) × Fin 3) ⊕ Unit) :=
  {Sum.inl (x, i), Sum.inl (y, i), Sum.inl (skolemMid k x y, i + 1)}

private def skolemBlocks (k : ℕ) (hk : 0 < k) :
    Finset (Finset ((ZMod (2 * k) × Fin 3) ⊕ Unit)) :=
  have : NeZero (2 * k) := ⟨by omega⟩
  (univ : Finset (Fin k)).image (skolemVert k) ∪
  ((univ : Finset (Fin k)) ×ˢ (univ : Finset (Fin 3))).image (fun ci ↦ skolemInf k ci.1 ci.2) ∪
  ((univ : Finset (ZMod (2 * k))).offDiag ×ˢ (univ : Finset (Fin 3))).image
    fun xyi ↦ skolemSlant k xyi.1.1 xyi.1.2 xyi.2

private lemma mem_skolemBlocks_iff {k : ℕ} (hk : 0 < k)
    {B : Finset ((ZMod (2 * k) × Fin 3) ⊕ Unit)} :
    B ∈ skolemBlocks k hk ↔ (∃ c : Fin k, B = skolemVert k c) ∨
      (∃ c : Fin k, ∃ i : Fin 3, B = skolemInf k c i) ∨
      (∃ x y : ZMod (2 * k), ∃ i : Fin 3, x ≠ y ∧ B = skolemSlant k x y i) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  simp only [skolemBlocks, mem_union, mem_image, mem_univ, true_and, mem_product, mem_offDiag,
    and_true, Prod.exists, eq_comm, or_assoc]

private lemma skolemSlant_comm (k : ℕ) (x y : ZMod (2 * k)) (i : Fin 3) :
    skolemSlant k x y i = skolemSlant k y x i := by
  ext p; simp only [skolemSlant, mem_insert, mem_singleton, skolemMid_comm]; tauto

private lemma finThree_ne_succ (i : Fin 3) : i ≠ i + 1 := by fin_cases i <;> decide
private lemma finThree_ne_add_two {a b : Fin 3} (h₁ : a = b + 1)
    (h₂ : a + 1 = b ∨ a + 1 = b + 1) : False := by revert a b h₁ h₂; decide
private lemma finThree_eq_of_pair {a b : Fin 3} (h₁ : a = b ∨ a = b + 1)
    (h₂ : a + 1 = b ∨ a + 1 = b + 1) : a = b := by revert a b; decide
private lemma finThree_trich (i₁ i₂ : Fin 3) :
    i₁ = i₂ ∨ i₂ = i₁ + 1 ∨ i₁ = i₂ + 1 := by revert i₁ i₂; decide

private lemma inl_mem_skolemVert_iff {k : ℕ} {c : Fin k} {x : ZMod (2 * k)} {i : Fin 3} :
    Sum.inl (x, i) ∈ skolemVert k c ↔ x = (c.1 : ZMod (2 * k)) := by
  simp only [skolemVert, mem_insert, mem_singleton, Sum.inl.injEq, Prod.mk.injEq]
  fin_cases i <;> simp

private lemma inl_mem_skolemInf_iff {k : ℕ} {c : Fin k} {j : Fin 3} {x : ZMod (2 * k)}
    {i : Fin 3} : Sum.inl (x, i) ∈ skolemInf k c j ↔
      (x = ((c.1 + k : ℕ) : ZMod (2 * k)) ∧ i = j) ∨ (x = (c.1 : ZMod (2 * k)) ∧ i = j + 1) := by
  simp [skolemInf]

private lemma inl_mem_skolemInf_lt {k : ℕ} (hk : 0 < k) {c : Fin k} {j i : Fin 3}
    {x : ZMod (2 * k)} (hx : x.val < k) :
    Sum.inl (x, i) ∈ skolemInf k c j ↔ c.1 = x.val ∧ i = j + 1 := by
  have : NeZero (2 * k) := ⟨by omega⟩; rw [inl_mem_skolemInf_iff]; constructor
  · rintro (⟨h, _⟩ | ⟨h, rfl⟩) <;> have hv := congrArg ZMod.val h <;>
      rw [ZMod.val_natCast_of_lt (by omega)] at hv
    exacts [by omega, ⟨hv.symm, rfl⟩]
  · rintro ⟨hc, rfl⟩; right; rw [hc, ZMod.natCast_zmod_val]; exact ⟨rfl, rfl⟩

private lemma inl_mem_skolemInf_ge {k : ℕ} (hk : 0 < k) {c : Fin k} {j i : Fin 3}
    {x : ZMod (2 * k)} (hx : k ≤ x.val) :
    Sum.inl (x, i) ∈ skolemInf k c j ↔ c.1 + k = x.val ∧ i = j := by
  have : NeZero (2 * k) := ⟨by omega⟩; rw [inl_mem_skolemInf_iff]; constructor
  · rintro (⟨h, rfl⟩ | ⟨h, _⟩) <;> have hv := congrArg ZMod.val h <;>
      rw [ZMod.val_natCast_of_lt (by omega)] at hv
    exacts [⟨hv.symm, rfl⟩, by omega]
  · rintro ⟨hc, rfl⟩; left; rw [hc, ZMod.natCast_zmod_val]; exact ⟨rfl, rfl⟩

private lemma mem_skolemSlant_pair {k : ℕ} {x y u v : ZMod (2 * k)} {i j : Fin 3}
    (h₁ : Sum.inl (x, i) ∈ skolemSlant k u v j) (h₂ : Sum.inl (y, i + 1) ∈ skolemSlant k u v j) :
    j = i ∧ skolemMid k u v = y ∧ (u = x ∨ v = x) := by
  simp only [skolemSlant, mem_insert, mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at h₁ h₂
  have hj : i = j := finThree_eq_of_pair (by tauto) (by tauto); subst hj; refine ⟨rfl, ?_, ?_⟩
  · rcases h₂ with ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨h0, _⟩ <;>
      first | exact (finThree_ne_succ i h0.symm).elim | exact h0.symm
  · rcases h₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h0⟩ <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact (finThree_ne_succ i h0).elim

private lemma isSteinerTriple_skolemBlocks (k : ℕ) (hk : 0 < k) :
    IsSteinerTriple (skolemBlocks k hk) where
  card_eq_three B hB := by
    have : NeZero (2 * k) := ⟨by omega⟩
    rcases (mem_skolemBlocks_iff hk).mp hB with ⟨c, rfl⟩ | ⟨c, i, rfl⟩ | ⟨x, y, i, hxy, rfl⟩ <;>
      [rw [skolemVert]; rw [skolemInf]; rw [skolemSlant]] <;>
      (rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [*])
  existsUnique_block {p q} hpq := by
    have : NeZero (2 * k) := ⟨by omega⟩
    have step_inl_inr (x : ZMod (2 * k)) (i : Fin 3) :
        ∃! B, B ∈ skolemBlocks k hk ∧ Sum.inl (x, i) ∈ B ∧ Sum.inr () ∈ B := by
      by_cases hx : x.val < k
      · refine ⟨skolemInf k ⟨x.val, hx⟩ (i - 1), ⟨(mem_skolemBlocks_iff hk).mpr (Or.inr
          (Or.inl ⟨_, _, rfl⟩)), by simp [skolemInf], by simp [skolemInf]⟩, ?_⟩
        rintro B ⟨hB, h₁, h₂⟩
        rcases (mem_skolemBlocks_iff hk).mp hB with ⟨_, rfl⟩ | ⟨c, j, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
          first | simp [skolemVert, skolemSlant] at h₂ |
            (obtain ⟨hc, hij⟩ := (inl_mem_skolemInf_lt hk hx).mp h₁
             rw [show c = ⟨x.val, hx⟩ from Fin.ext hc, eq_sub_of_add_eq hij.symm])
      · have hxk := Nat.le_of_not_lt hx
        have hxw : x.val - k < k := by have := ZMod.val_lt x; omega
        refine ⟨skolemInf k ⟨x.val - k, hxw⟩ i, ⟨(mem_skolemBlocks_iff hk).mpr (Or.inr (Or.inl
          ⟨_, _, rfl⟩)), by simp [skolemInf, show x.val - k + k = x.val by omega],
          by simp [skolemInf]⟩, fun B ⟨hB, h₁, h₂⟩ ↦ ?_⟩
        rcases (mem_skolemBlocks_iff hk).mp hB with ⟨_, rfl⟩ | ⟨c, j, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
          first | simp [skolemVert, skolemSlant] at h₂ |
            (obtain ⟨hc, hij⟩ := (inl_mem_skolemInf_ge hk hxk).mp h₁
             rw [show c = ⟨x.val - k, hxw⟩ from Fin.ext (Nat.eq_sub_of_add_eq hc), hij])
    have step_same (x y : ZMod (2 * k)) (i : Fin 3) (hxy : x ≠ y) :
        ∃! B, B ∈ skolemBlocks k hk ∧ Sum.inl (x, i) ∈ B ∧ Sum.inl (y, i) ∈ B := by
      refine ⟨skolemSlant k x y i, ⟨(mem_skolemBlocks_iff hk).mpr (Or.inr (Or.inr
        ⟨x, y, i, hxy, rfl⟩)), by simp [skolemSlant], by simp [skolemSlant]⟩,
        fun B ⟨hB, h₁, h₂⟩ ↦ ?_⟩
      rcases (mem_skolemBlocks_iff hk).mp hB with ⟨c, rfl⟩ | ⟨c, j, rfl⟩ | ⟨u, v, j, _, rfl⟩
      · rw [inl_mem_skolemVert_iff] at h₁ h₂; exact (hxy (h₁.trans h₂.symm)).elim
      · rw [inl_mem_skolemInf_iff] at h₁ h₂
        rcases h₁ with ⟨h1, hj1⟩ | ⟨h1, hj1⟩ <;> rcases h₂ with ⟨h2, hj2⟩ | ⟨h2, hj2⟩ <;>
          first | exact (hxy (h1.trans h2.symm)).elim |
            exact (finThree_ne_succ j (by first | exact hj1.symm.trans hj2 |
              exact hj2.symm.trans hj1)).elim
      · simp only [skolemSlant, mem_insert, mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at h₁ h₂
        rcases h₁ with ⟨h1, hj⟩ | ⟨h1, hj⟩ | ⟨h1, hj⟩ <;>
          rcases h₂ with ⟨h2, hj2⟩ | ⟨h2, hj2⟩ | ⟨h2, hj2⟩ <;>
          first | exact (hxy (h1.trans h2.symm)).elim | (rw [← h1, ← h2, ← hj]; done) |
            (rw [← h1, ← h2, ← hj, skolemSlant_comm]) |
            exact (finThree_ne_succ j (by first | exact hj.symm.trans hj2 |
              exact hj2.symm.trans hj)).elim
    have step_next (x y : ZMod (2 * k)) (i : Fin 3) :
        ∃! B, B ∈ skolemBlocks k hk ∧ Sum.inl (x, i) ∈ B ∧ Sum.inl (y, i + 1) ∈ B := by
      by_cases hmod : y = ((x.val % k : ℕ) : ZMod (2 * k))
      · subst hmod
        have hslant : ∀ u v j, u ≠ v → Sum.inl (x, i) ∈ skolemSlant k u v j →
            Sum.inl (((x.val % k : ℕ) : ZMod (2 * k)), i + 1) ∈ skolemSlant k u v j → False :=
          fun u v j huv h₁ h₂ ↦ by
            obtain ⟨rfl, hmid, rfl | rfl⟩ := mem_skolemSlant_pair h₁ h₂
            exacts [skolemMid_ne_mod_k hk huv hmid,
              skolemMid_ne_mod_k hk huv.symm (skolemMid_comm k u v ▸ hmid)]
        by_cases hx : x.val < k
        · refine ⟨skolemVert k ⟨x.val, hx⟩, ⟨(mem_skolemBlocks_iff hk).mpr (Or.inl ⟨_, rfl⟩),
            by rw [inl_mem_skolemVert_iff, ZMod.natCast_zmod_val],
            by rw [inl_mem_skolemVert_iff, Nat.mod_eq_of_lt hx]⟩, fun B ⟨hB, h₁, h₂⟩ ↦ ?_⟩
          rcases (mem_skolemBlocks_iff hk).mp hB with
            ⟨c, rfl⟩ | ⟨c, j, rfl⟩ | ⟨u, v, j, huv, rfl⟩
          · have hv := congrArg ZMod.val (inl_mem_skolemVert_iff.mp h₁)
            rw [ZMod.val_natCast_of_lt (by omega)] at hv
            exact congrArg (skolemVert k) (Fin.ext hv.symm)
          · exact (finThree_ne_add_two ((inl_mem_skolemInf_lt hk hx).mp h₁).2
              (by rw [inl_mem_skolemInf_iff] at h₂; tauto)).elim
          · exact (hslant u v j huv h₁ h₂).elim
        · have hxk := Nat.le_of_not_lt hx
          have hwk : x.val - k < k := by have := ZMod.val_lt x; omega
          refine ⟨skolemInf k ⟨x.val - k, hwk⟩ i, ⟨(mem_skolemBlocks_iff hk).mpr (Or.inr (Or.inl
            ⟨_, _, rfl⟩)), by simp [skolemInf, show x.val - k + k = x.val by omega],
            by simp [skolemInf, Nat.mod_eq_sub_mod hxk, Nat.mod_eq_of_lt hwk]⟩,
            fun B ⟨hB, h₁, h₂⟩ ↦ ?_⟩
          rcases (mem_skolemBlocks_iff hk).mp hB with
            ⟨c, rfl⟩ | ⟨c, j, rfl⟩ | ⟨u, v, j, huv, rfl⟩
          · have hv := congrArg ZMod.val (inl_mem_skolemVert_iff.mp h₁)
            rw [ZMod.val_natCast_of_lt (by omega)] at hv; omega
          · obtain ⟨hc, hij⟩ := (inl_mem_skolemInf_ge hk hxk).mp h₁
            rw [show c = ⟨x.val - k, hwk⟩ from Fin.ext (Nat.eq_sub_of_add_eq hc), hij]
          · exact (hslant u v j huv h₁ h₂).elim
      · obtain ⟨y', hxy', hmid⟩ : ∃ y' : ZMod (2 * k), x ≠ y' ∧ skolemMid k x y' = y := by
          by_cases hy : y.val < k
          · exact ⟨2 * y - x, fun hxy ↦ hmod (eq_mod_k_of_two_mul_eq hk hy
              ((two_mul x).trans (eq_sub_iff_add_eq.mp hxy))),
              (skolemMid_eq_iff_of_lt hk hy).mpr (by ring)⟩
          · exact ⟨2 * ((y.val - k : ℕ) : ZMod (2 * k)) + 1 - x, fun hxy ↦
              skolem_add_one_ne_self_of_even_two_mul hk x _ (eq_sub_iff_add_eq.mp hxy),
              (skolemMid_eq_iff_of_le hk (Nat.le_of_not_lt hy)).mpr (by ring)⟩
        refine ⟨skolemSlant k x y' i, ⟨(mem_skolemBlocks_iff hk).mpr (Or.inr (Or.inr
          ⟨x, y', i, hxy', rfl⟩)), by simp [skolemSlant], by simp [skolemSlant, hmid]⟩,
          fun B ⟨hB, h₁, h₂⟩ ↦ ?_⟩
        rcases (mem_skolemBlocks_iff hk).mp hB with ⟨c, rfl⟩ | ⟨c, j, rfl⟩ | ⟨u, v, j, _, rfl⟩
        · rw [inl_mem_skolemVert_iff] at h₁ h₂
          have hxc : x.val < k := by rw [h₁, ZMod.val_natCast_of_lt (by omega)]; exact c.2
          exact (hmod (by rw [h₂, ← h₁, Nat.mod_eq_of_lt hxc, ZMod.natCast_zmod_val])).elim
        · by_cases hxk : x.val < k
          · exact (finThree_ne_add_two ((inl_mem_skolemInf_lt hk hxk).mp h₁).2
              (by rw [inl_mem_skolemInf_iff] at h₂; tauto)).elim
          · obtain ⟨hc, hij⟩ := (inl_mem_skolemInf_ge hk (Nat.le_of_not_lt hxk)).mp h₁
            subst hij; rw [inl_mem_skolemInf_iff] at h₂; rcases h₂ with ⟨_, hf⟩ | ⟨hyc, _⟩
            · exact (finThree_ne_succ i hf.symm).elim
            · exact (hmod (by rw [show x.val % k = c.1 by
                rw [← hc, Nat.add_mod_right, Nat.mod_eq_of_lt c.2], ← hyc])).elim
        · obtain ⟨rfl, hmid_uv, rfl | rfl⟩ := mem_skolemSlant_pair h₁ h₂
          · rw [skolemMid_eq_imp_right hk (hmid_uv.trans hmid.symm)]
          · rw [skolemMid_comm] at hmid_uv
            rw [skolemMid_eq_imp_right hk (hmid_uv.trans hmid.symm), skolemSlant_comm]
    have swapU : ∀ {R P Q : Finset ((ZMod (2 * k) × Fin 3) ⊕ Unit) → Prop},
        (∃! B, R B ∧ P B ∧ Q B) → ∃! B, R B ∧ Q B ∧ P B := fun ⟨B, ⟨hR, hP, hQ⟩, hu⟩ ↦
      ⟨B, ⟨hR, hQ, hP⟩, fun B' ⟨hR', hQ', hP'⟩ ↦ hu B' ⟨hR', hP', hQ'⟩⟩
    rcases p with ⟨x₁, i₁⟩ | ⟨⟩ <;> rcases q with ⟨x₂, i₂⟩ | ⟨⟩
    · by_cases hx : x₁ = x₂
      · subst hx; rcases finThree_trich i₁ i₂ with rfl | rfl | rfl
        exacts [(hpq rfl).elim, step_next x₁ x₁ i₁, swapU (step_next x₁ x₁ i₂)]
      · rcases finThree_trich i₁ i₂ with rfl | rfl | rfl
        exacts [step_same x₁ x₂ i₁ hx, step_next x₁ x₂ i₁, swapU (step_next x₂ x₁ i₂)]
    exacts [step_inl_inr x₁ i₁, swapU (step_inl_inr x₂ i₂), (hpq rfl).elim]

private lemma sts_delete_lower_bound {V : Type*} [Fintype V] {n : ℕ}
    (hcard : Fintype.card V = n + 1) (blocks : Finset (Finset V)) [IsSteinerTriple blocks]
    (v₀ : V) :
    n.choose 2 - n / 2 ≤ 3 * (⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles := by
  classical
  have h3 := SteinerTriple.three_mul_card_blocks blocks
  have hdeg := SteinerTriple.two_mul_card_blocksContaining blocks v₀
  rw [SteinerTriple.blocksContaining_def, hcard] at hdeg; rw [hcard] at h3
  have hle := maxEdgeDisjointTriangles_top_ge_of_delete_vertex hcard v₀
    (isEdgeDisjointTriangleFamily_top_of_isSteinerTriple (blocks := blocks))
  have h1 : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
  omega

private lemma lower_bound_mod_six_eq_one {n : ℕ} (hn : 2 ≤ n) (hm : n % 6 = 1) :
    n.choose 2 ≤ 3 * (⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles := by
  set k : ℕ := n / 6; have : NeZero (2 * k) := ⟨by omega⟩; have hk : 0 < k := by omega
  have : IsSteinerTriple (skolemBlocks k hk) := isSteinerTriple_skolemBlocks k hk
  have hcardV : Fintype.card ((ZMod (2 * k) × Fin 3) ⊕ Unit) = n := by
    rw [Fintype.card_sum, Fintype.card_prod, ZMod.card]; simp; omega
  have h3 := SteinerTriple.three_mul_card_blocks (skolemBlocks k hk); rw [hcardV] at h3; rw [← h3]
  exact Nat.mul_le_mul_left 3 (maxEdgeDisjointTriangles_top_ge_of_card_eq hcardV
    (isEdgeDisjointTriangleFamily_top_of_isSteinerTriple (blocks := skolemBlocks k hk)))

private lemma lower_bound_mod_six_eq_zero {n : ℕ} (hn : 2 ≤ n) (hm : n % 6 = 0) :
    n.choose 2 - n / 2 ≤ 3 * (⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles := by
  set k : ℕ := n / 6; have : NeZero (2 * k) := ⟨by omega⟩; have hk : 0 < k := by omega
  have : IsSteinerTriple (skolemBlocks k hk) := isSteinerTriple_skolemBlocks k hk
  have hcardV : Fintype.card ((ZMod (2 * k) × Fin 3) ⊕ Unit) = n + 1 := by
    rw [Fintype.card_sum, Fintype.card_prod, ZMod.card]; simp; omega
  exact sts_delete_lower_bound hcardV (skolemBlocks k hk) (Sum.inr ())

private lemma lower_bound_mod_six_eq_three {n : ℕ} (hm : n % 6 = 3) :
    n.choose 2 ≤ 3 * (⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles := by
  obtain ⟨blocks, hS⟩ := SteinerTriple.exists_isSteinerTriple_fin_of_mod_six_eq_three hm
  have h3 := SteinerTriple.three_mul_card_blocks blocks; rw [Fintype.card_fin] at h3; rw [← h3]
  exact Nat.mul_le_mul_left 3 (isEdgeDisjointTriangleFamily_top_of_isSteinerTriple
    (blocks := blocks)).card_le_maxEdgeDisjointTriangles

private lemma lower_bound_mod_six_eq_two {n : ℕ} (hm : n % 6 = 2) :
    n.choose 2 - n / 2 ≤ 3 * (⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles := by
  obtain ⟨blocks, hS⟩ :=
    SteinerTriple.exists_isSteinerTriple_fin_of_mod_six_eq_three (by omega : (n + 1) % 6 = 3)
  exact sts_delete_lower_bound (Fintype.card_fin (n + 1)) blocks (0 : Fin (n + 1))

end SkolemConstruction

/-! ### `6k + 5` and `6k + 4` packing constructions -/

section SixMulAddFiveConstruction

private lemma transferPacking {V W : Type*} [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    {P : Finset (Finset V)} (hP : (⊤ : SimpleGraph V).IsEdgeDisjointTriangleFamily P) :
    ∃ Q : Finset (Finset W), (⊤ : SimpleGraph W).IsEdgeDisjointTriangleFamily Q ∧
      #Q = #P ∧ ∀ v₀ : V, #(Q.filter (e v₀ ∈ ·)) = #(P.filter (v₀ ∈ ·)) := by
  let eIso := SimpleGraph.Iso.completeGraph e
  let emb : Finset V ↪ Finset W := ⟨Finset.map eIso.toEquiv.toEmbedding, map_injective _⟩
  refine ⟨P.map emb, (SimpleGraph.isEdgeDisjointTriangleFamily_congr eIso).mpr hP,
    card_map _, fun v₀ ↦ ?_⟩
  rw [filter_map, card_map]; congr 2; funext t
  simp only [Function.comp_apply, show emb t = t.map eIso.toEquiv.toEmbedding from rfl, mem_map]
  exact propext ⟨fun ⟨a, ha, h⟩ ↦ e.injective h ▸ ha, fun h ↦ ⟨v₀, h, rfl⟩⟩

private lemma natCast_zmod_inj {m a b : ℕ} (ha : a < m) (hb : b < m)
    (h : (a : ZMod m) = (b : ZMod m)) : a = b := by
  have : NeZero m := ⟨by omega⟩; have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

private def tBPairs (r : ℕ) : Fin 3 → ℕ × ℕ
  | 0 => (0, 1)
  | 1 => (1, 3)
  | 2 => if r = 2 then (2, 2) else (2, 5)

private lemma tBPairs_bounds {r : ℕ} (hr : 2 ≤ r) (a : Fin 3) :
    (tBPairs r a).1 < 2 * r ∧ (tBPairs r a).2 < 2 * r ∧ (tBPairs r a).1 ≤ (tBPairs r a).2 := by
  fin_cases a <;> dsimp [tBPairs] <;> (try split_ifs) <;> omega

private lemma tBPairs_inj {r : ℕ} (hr : 2 ≤ r) {a₁ a₂ : Fin 3} :
    (((tBPairs r a₁).1 : ZMod (2 * r)) = (tBPairs r a₂).1 → a₁ = a₂) ∧
    (((tBPairs r a₁).2 : ZMod (2 * r)) = (tBPairs r a₂).2 → a₁ = a₂) ∧
    ((((tBPairs r a₁).2 - (tBPairs r a₁).1 : ℕ) : ZMod (2 * r)) =
      ((tBPairs r a₂).2 - (tBPairs r a₂).1 : ℕ) → a₁ = a₂) := by
  have b₁ := tBPairs_bounds hr a₁; have b₂ := tBPairs_bounds hr a₂
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    [have hn := natCast_zmod_inj b₁.1 b₂.1 h;
     have hn := natCast_zmod_inj b₁.2.1 b₂.2.1 h;
     have hn := natCast_zmod_inj (lt_of_le_of_lt (Nat.sub_le _ _) b₁.2.1)
       (lt_of_le_of_lt (Nat.sub_le _ _) b₂.2.1) h] <;>
    (fin_cases a₁ <;> fin_cases a₂ <;> dsimp [tBPairs] at hn <;> (try split_ifs at hn) <;> omega)

private def tBTri (r : ℕ) (i : Fin 3) (x : ZMod (2 * r)) : Finset (ZMod (2 * r) × Fin 3) :=
  {(x, 0), (x + ((tBPairs r i).1 : ZMod (2 * r)), 1), (x + ((tBPairs r i).2 : ZMod (2 * r)), 2)}

private def tBFamily (r : ℕ) [NeZero (2 * r)] : Finset (Finset (ZMod (2 * r) × Fin 3)) :=
  (univ : Finset (Fin 3 × ZMod (2 * r))).image fun p ↦ tBTri r p.1 p.2

private lemma mem_tBTri_iff {r : ℕ} {i : Fin 3} {x y : ZMod (2 * r)} {j : Fin 3} :
    (y, j) ∈ tBTri r i x ↔ (j = 0 ∧ y = x) ∨
      (j = 1 ∧ y = x + ((tBPairs r i).1 : ZMod (2 * r))) ∨
      (j = 2 ∧ y = x + ((tBPairs r i).2 : ZMod (2 * r))) := by
  simp only [tBTri, mem_insert, mem_singleton, Prod.mk.injEq]; fin_cases j <;> simp [and_comm]

private lemma mem_tBTri0 {r : ℕ} {i : Fin 3} {x y : ZMod (2 * r)} :
    (y, (0 : Fin 3)) ∈ tBTri r i x ↔ y = x := by simp [mem_tBTri_iff]
private lemma mem_tBTri1 {r : ℕ} {i : Fin 3} {x y : ZMod (2 * r)} :
    (y, (1 : Fin 3)) ∈ tBTri r i x ↔ y = x + (tBPairs r i).1 := by simp [mem_tBTri_iff]
private lemma mem_tBTri2 {r : ℕ} {i : Fin 3} {x y : ZMod (2 * r)} :
    (y, (2 : Fin 3)) ∈ tBTri r i x ↔ y = x + (tBPairs r i).2 := by simp [mem_tBTri_iff]

private lemma tBTri_inj_fst_of_snd_eq {r : ℕ} {i : Fin 3} {x y₁ y₂ : ZMod (2 * r)} {j : Fin 3}
    (h₁ : (y₁, j) ∈ tBTri r i x) (h₂ : (y₂, j) ∈ tBTri r i x) : y₁ = y₂ := by
  simp only [tBTri, mem_insert, mem_singleton, Prod.mk.injEq] at h₁ h₂
  rcases h₁ with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases h₂ with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
    ⟨rfl, h2⟩ <;> first | rfl | exact absurd (h1.symm.trans h2) (by decide)

private lemma tBTri_eq_of_two_mem {r : ℕ} (hr : 2 ≤ r) {i₁ i₂ : Fin 3} {x₁ x₂ : ZMod (2 * r)}
    {y₁ y₂ : ZMod (2 * r)} {j₁ j₂ : Fin 3} (hj : j₁ ≠ j₂)
    (h₁₁ : (y₁, j₁) ∈ tBTri r i₁ x₁) (h₁₂ : (y₁, j₁) ∈ tBTri r i₂ x₂)
    (h₂₁ : (y₂, j₂) ∈ tBTri r i₁ x₁) (h₂₂ : (y₂, j₂) ∈ tBTri r i₂ x₂) :
    i₁ = i₂ ∧ x₁ = x₂ := by
  wlog hlt : j₁ < j₂
  · exact this hr hj.symm h₂₁ h₂₂ h₁₁ h₁₂ (lt_of_le_of_ne (not_lt.mp hlt) hj.symm)
  rcases mem_tBTri_iff.mp h₁₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases mem_tBTri_iff.mp h₂₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first
    | exact absurd hlt (by decide)
    | (have hx := mem_tBTri0.mp h₁₂; have h := mem_tBTri1.mp h₂₂; rw [← hx] at h
       exact ⟨(tBPairs_inj hr).1 (add_left_cancel h), hx⟩)
    | (have hx := mem_tBTri0.mp h₁₂; have h := mem_tBTri2.mp h₂₂; rw [← hx] at h
       exact ⟨(tBPairs_inj hr).2.1 (add_left_cancel h), hx⟩)
    | (have h1 := mem_tBTri1.mp h₁₂; have h2 := mem_tBTri2.mp h₂₂
       have hi : i₁ = i₂ := (tBPairs_inj hr).2.2 (by
         rw [Nat.cast_sub (tBPairs_bounds hr i₁).2.2, Nat.cast_sub (tBPairs_bounds hr i₂).2.2]
         calc ((tBPairs r i₁).2 : ZMod (2 * r)) - (tBPairs r i₁).1
             = (x₁ + (tBPairs r i₁).2) - (x₁ + (tBPairs r i₁).1) := by ring
           _ = (x₂ + (tBPairs r i₂).2) - (x₂ + (tBPairs r i₂).1) := by rw [h1, h2]
           _ = (tBPairs r i₂).2 - (tBPairs r i₂).1 := by ring)
       subst hi; exact ⟨rfl, add_right_cancel h1⟩)

private lemma tBFamily_props (r : ℕ) (hr : 2 ≤ r) [NeZero (2 * r)] :
    (⊤ : SimpleGraph (ZMod (2 * r) × Fin 3)).IsEdgeDisjointTriangleFamily (tBFamily r) ∧
    #(tBFamily r) = 6 * r := by
  have hinj : Function.Injective (fun p : Fin 3 × ZMod (2 * r) ↦ tBTri r p.1 p.2) := by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ heq; dsimp only at heq
    obtain ⟨hi, hx⟩ := tBTri_eq_of_two_mem hr (by decide : (0 : Fin 3) ≠ 1) (mem_tBTri0.mpr rfl)
      (heq ▸ mem_tBTri0.mpr rfl) (mem_tBTri1.mpr rfl) (heq ▸ mem_tBTri1.mpr rfl)
    exact Prod.ext hi hx
  refine ⟨⟨fun s hs ↦ ?_, fun s₁ hs₁ s₂ hs₂ hne ↦ card_le_one.mpr fun p hp q hq ↦ ?_⟩, ?_⟩
  · rcases mem_image.mp hs with ⟨⟨i, x⟩, _, rfl⟩; refine ⟨fun _ _ _ _ h ↦ h, ?_⟩
    rw [tBTri, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
      simp [Fin.ext_iff]
  · rcases mem_image.mp (mem_coe.mp hs₁) with ⟨⟨i₁, x₁⟩, _, rfl⟩
    rcases mem_image.mp (mem_coe.mp hs₂) with ⟨⟨i₂, x₂⟩, _, rfl⟩
    by_contra hpq; rcases p with ⟨y₁, j₁⟩; rcases q with ⟨y₂, j₂⟩; rw [mem_inter] at hp hq
    have hj : j₁ ≠ j₂ := fun hj ↦ by
      subst hj; exact hpq (congrArg (·, j₁) (tBTri_inj_fst_of_snd_eq hp.1 hq.1))
    obtain ⟨hi, hx⟩ := tBTri_eq_of_two_mem hr hj hp.1 hp.2 hq.1 hq.2; exact hne (by rw [hi, hx])
  · rw [tBFamily, card_image_of_injective _ hinj, card_univ, Fintype.card_prod,
      Fintype.card_fin, ZMod.card]; ring

private def liftFiber {m : ℕ} (G₀ : SimpleGraph (ZMod m)) : SimpleGraph (ZMod m × Fin 3) where
  Adj u v := u.2 = v.2 ∧ G₀.Adj u.1 v.1
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := G₀.loopless.irrefl _ h.2

private lemma liftFiber_isKFactor {m : ℕ} {G₀ : SimpleGraph (ZMod m)}
    (hG₀ : (⊤ : SimpleGraph (ZMod m)).IsKFactor G₀ 1) :
    (⊤ : SimpleGraph (ZMod m × Fin 3)).IsKFactor (liftFiber G₀) 1 := by
  rw [SimpleGraph.isKFactor_top_iff]; rintro ⟨x, i⟩
  obtain ⟨y, hy⟩ := Set.encard_eq_one.mp (hG₀.encard_neighborSet x)
  rw [Nat.cast_one, Set.encard_eq_one]; refine ⟨(y, i), Set.ext fun ⟨z, j⟩ ↦ ?_⟩
  have hmem : G₀.Adj x z ↔ z = y := by
    rw [← SimpleGraph.mem_neighborSet, hy, Set.mem_singleton_iff]
  simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff, Prod.mk.injEq, liftFiber]
  exact ⟨fun ⟨hij, hxz⟩ ↦ ⟨hmem.mp hxz, hij.symm⟩, fun ⟨hz, hj⟩ ↦ ⟨hj.symm, hmem.mpr hz⟩⟩

private lemma liftFiber_disjoint {m : ℕ} {G₁ G₂ : SimpleGraph (ZMod m)} (h : Disjoint G₁ G₂) :
    Disjoint (liftFiber G₁) (liftFiber G₂) := disjoint_iff.mpr (by
  ext u v; simp only [liftFiber, SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
  rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact h.le_bot ⟨h1, h2⟩)

private lemma liftFiber_disj_TB {r : ℕ} {G₀ : SimpleGraph (ZMod (2 * r))}
    {u v : ZMod (2 * r) × Fin 3} (hadj : (liftFiber G₀).Adj u v) {i : Fin 3}
    {x : ZMod (2 * r)} (hu : u ∈ tBTri r i x) (hv : v ∈ tBTri r i x) : False := by
  rcases u with ⟨ux, ui⟩; rcases v with ⟨vx, vi⟩; have hij : ui = vi := hadj.1; subst hij
  exact hadj.2.ne (tBTri_inj_fst_of_snd_eq hu hv)

private def tripleOdd (k i : ℕ) : ℕ × ℕ × ℕ :=
  if i < k then (2 * i + 3, 2 * i + 5, 2 * i + 1) else if i = k then (2 * k + 3, 0, 0)
  else if i < 2 * k + 2 then (2 * i + 3, 2 * (i - k) + 2, 2 * (i - k))
  else if i < 3 * k + 3 then (2 * (i - (2 * k + 2)) + 4, 2 * (i - k - 2) + 5, 2 * (i - k))
  else (2 * (i - (2 * k + 2)) + 4, 2 * (i - 2 * k - 1) + 2, 2 * (i - 2 * k - 3) + 1)

private def tripleEven (k i : ℕ) : ℕ × ℕ × ℕ :=
  if i = 0 then (4, 0, 2) else if i < k + 1 then (2 * i + 1, 2 * i + 3, 2 * i - 1)
  else if i = k + 1 then (2 * k + 3, 4, 0)
  else if i < 2 * k + 2 then (2 * i + 1, 2 * (i - (k + 1)) + 4, 2 * (i - (k + 1)) + 2)
  else if i < 3 * k + 2 then
    (2 * (i - (2 * k + 2)) + 6, 2 * (i - k - 2) + 5, 2 * (i - (k + 1)) + 2)
  else (2 * (i - (2 * k + 2)) + 6, 2 * (i - 2 * k - 1) + 4, 2 * (i - 2 * k - 2) + 1)

private def tripleNat (r i : ℕ) : ℕ × ℕ × ℕ :=
  if r = 2 then (3, 3, 0)
  else if r % 2 = 1 then tripleOdd ((r - 3) / 2) i else tripleEven ((r - 2) / 2) i

private lemma tripleNat_odd (k i : ℕ) : tripleNat (2 * k + 3) i = tripleOdd k i := by
  simp only [tripleNat, show 2 * k + 3 ≠ 2 by omega, show (2 * k + 3) % 2 = 1 by omega,
    show (2 * k + 3 - 3) / 2 = k by omega, ↓reduceIte]

private lemma tripleNat_even {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    tripleNat (2 * k + 2) i = tripleEven k i := by
  simp only [tripleNat, show 2 * k + 2 ≠ 2 by omega, show (2 * k + 2) % 2 ≠ 1 by omega,
    show (2 * k + 2 - 2) / 2 = k by omega, ↓reduceIte]

private def tripleBit (r i : ℕ) (x : ZMod (2 * r)) : Bool :=
  if r % 2 = 0 ∧ i = 0 then decide ((x.val / 2) % 2 = 1) else decide (x.val % 2 = 1)

private lemma tripleNat_props {r i : ℕ} (hr : 2 ≤ r) (hi : i < 2 * r - 3) :
    let T := tripleNat r i; (T.1 < 2 * r ∧ T.2.1 < 2 * r ∧ T.2.2 < 2 * r) ∧ (3 ≤ T.1) ∧
    (r = 2 → T.2.1 = 3 ∧ T.2.2 = 0) ∧ (3 ≤ r → (T.2.1 ≠ 1 ∧ T.2.1 ≠ 2 ∧ T.2.1 ≠ 3) ∧
      (T.2.2 ≠ 2 * r - 1 ∧ T.2.2 ≠ 2 * r - 3 ∧ T.2.2 ≠ 2 * r - 5)) ∧
    (r % 2 = 0 ∧ i = 0 → T.1 + T.2.1 + T.2.2 = 6) ∧
    (¬ (r % 2 = 0 ∧ i = 0) → (T.1 + T.2.1 + T.2.2) % 2 = 1) := by
  by_cases hr2 : r = 2
  · subst hr2; obtain rfl : i = 0 := by omega
    decide
  · by_cases hodd : r % 2 = 1
    · obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k + 3 := ⟨(r - 3) / 2, by omega⟩
      dsimp only; rw [tripleNat_odd]; dsimp only [tripleOdd]; split_ifs <;> dsimp only <;>
        refine ⟨⟨?_, ?_, ?_⟩, ?_, fun _ ↦ ⟨?_, ?_⟩, fun _ ↦ ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
          fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> omega
    · obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k + 2 := ⟨(r - 2) / 2, by omega⟩
      have hk : 1 ≤ k := by omega
      dsimp only; rw [tripleNat_even hk]; dsimp only [tripleEven]; split_ifs <;> dsimp only <;>
        refine ⟨⟨?_, ?_, ?_⟩, ?_, fun _ ↦ ⟨?_, ?_⟩, fun _ ↦ ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
          fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> omega

private lemma tripleNat_inj {r : ℕ} (hr : 2 ≤ r) {i₁ i₂ : ℕ}
    (hi₁ : i₁ < 2 * r - 3) (hi₂ : i₂ < 2 * r - 3) :
    ((tripleNat r i₁).1 = (tripleNat r i₂).1 → i₁ = i₂) ∧
    ((tripleNat r i₁).2.1 = (tripleNat r i₂).2.1 → i₁ = i₂) ∧
    ((tripleNat r i₁).2.2 = (tripleNat r i₂).2.2 → i₁ = i₂) := by
  by_cases hr2 : r = 2
  · subst hr2; omega
  · by_cases hodd : r % 2 = 1
    · obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k + 3 := ⟨(r - 3) / 2, by omega⟩
      rw [tripleNat_odd, tripleNat_odd]; refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
        (dsimp only [tripleOdd] at h; split_ifs at h <;> dsimp only at h <;> omega)
    · obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k + 2 := ⟨(r - 2) / 2, by omega⟩
      have hk : 1 ≤ k := by omega
      rw [tripleNat_even hk, tripleNat_even hk]; refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
        (dsimp only [tripleEven] at h; split_ifs at h <;> dsimp only at h <;> omega)

private lemma tripleBit_flip (r i : ℕ) (hr : 2 ≤ r) (hi : i < 2 * r - 3) (x : ZMod (2 * r)) :
    let T := tripleNat r i
    tripleBit r i (x + ((T.1 : ZMod (2 * r)) + T.2.1 + T.2.2)) ≠ tripleBit r i x := by
  have : NeZero (2 * r) := ⟨by omega⟩; have hP := tripleNat_props hr hi
  set S := (tripleNat r i).1 + (tripleNat r i).2.1 + (tripleNat r i).2.2
  have hval : (x + (((tripleNat r i).1 : ZMod (2 * r)) + (tripleNat r i).2.1 +
      (tripleNat r i).2.2)).val = (x.val + S) % (2 * r) := by
    rw [show ((tripleNat r i).1 : ZMod (2 * r)) + (tripleNat r i).2.1 + (tripleNat r i).2.2 =
      (S : ZMod (2 * r)) by dsimp only [S]; push_cast; rfl, ZMod.val_add, ZMod.val_natCast,
      Nat.add_mod_mod]
  dsimp only [tripleBit]; by_cases h0 : r % 2 = 0 ∧ i = 0
  · have hS6 : S = 6 := hP.2.2.2.2.1 h0
    have hmod4 : ((x.val + S) % (2 * r)) % 4 = (x.val + S) % 4 :=
      Nat.mod_mod_of_dvd _ ⟨r / 2, by omega⟩
    have ha := Nat.div_add_mod ((x.val + S) % (2 * r)) 4
    have hb := Nat.div_add_mod (x.val + S) 4; have hc := Nat.div_add_mod x.val 4
    rw [ite_eq_left_iff.mpr fun h ↦ (h h0).elim, ite_eq_left_iff.mpr fun h ↦ (h h0).elim,
      hval]; simp only [ne_eq, decide_eq_decide]; omega
  · have hSodd : S % 2 = 1 := hP.2.2.2.2.2 h0
    have hmod2 : ((x.val + S) % (2 * r)) % 2 = (x.val + S) % 2 :=
      Nat.mod_mod_of_dvd _ (dvd_mul_right 2 r)
    rw [ite_eq_right_iff.mpr fun h ↦ (h0 h).elim, ite_eq_right_iff.mpr fun h ↦ (h0 h).elim,
      hval]; simp only [ne_eq, decide_eq_decide]; omega

private def crossFactorMap {m : ℕ} (sa sb sc : ZMod m) (bit : ZMod m → Bool) (b : Bool) :
    ZMod m × Fin 3 → ZMod m × Fin 3
  | (x, 0) => if bit x = b then (x + sa, 1) else (x - sc, 2)
  | (x, 1) => if bit (x - sa) = b then (x - sa, 0) else (x + sb, 2)
  | (x, 2) => if bit (x + sc) = b then (x - sb, 1) else (x + sc, 0)

private lemma crossFactor_isOneFactor {m : ℕ} (sa sb sc : ZMod m) (bit : ZMod m → Bool)
    (b : Bool) (hflip : ∀ x, bit (x + (sa + sb + sc)) ≠ bit x) :
    (⊤ : SimpleGraph (ZMod m × Fin 3)).IsOneFactor (crossFactorMap sa sb sc bit b) := by
  have hflip' : ∀ x, (bit (x + (sa + sb + sc)) = b) ↔ ¬ (bit x = b) := fun x ↦ by
    have h := hflip x; revert h
    cases bit (x + (sa + sb + sc)) <;> cases bit x <;> cases b <;> decide
  rw [SimpleGraph.isOneFactor_iff]; refine ⟨fun ⟨x, i⟩ ↦ ?_, fun ⟨x, i⟩ ↦ ?_⟩
  · fin_cases i <;> dsimp only [crossFactorMap]
    · split_ifs with h <;> simp [h, add_sub_cancel_right, sub_add_cancel]
    · split_ifs with h
      · simp [h, sub_add_cancel]
      · have h' := (hflip' (x - sa)).mpr h
        rw [show (x - sa) + (sa + sb + sc) = x + sb + sc by ring] at h'
        simp [h', add_sub_cancel_right]
    · split_ifs with h
      · have h' : ¬ bit (x - sb - sa) = b := fun hc ↦ hflip (x - sb - sa) (by
          rw [show (x - sb - sa) + (sa + sb + sc) = x + sc by ring]; exact h.trans hc.symm)
        simp [h', sub_add_cancel]
      · simp [h, add_sub_cancel_right]
  · simp only [SimpleGraph.top_adj, ne_eq]
    fin_cases i <;> dsimp only [crossFactorMap] <;> split_ifs <;> simp [Fin.ext_iff]

private def crossFactor {m : ℕ} (sa sb sc : ZMod m) (bit : ZMod m → Bool) (b : Bool)
    (hflip : ∀ x, bit (x + (sa + sb + sc)) ≠ bit x) : SimpleGraph (ZMod m × Fin 3) :=
  (crossFactor_isOneFactor sa sb sc bit b hflip).toSimpleGraph

private lemma crossFactor_adj_shift {m : ℕ} {sa sb sc : ZMod m} {bit : ZMod m → Bool}
    {b : Bool} {hflip : ∀ x, bit (x + (sa + sb + sc)) ≠ bit x}
    {u v : ZMod m × Fin 3} (hadj : (crossFactor sa sb sc bit b hflip).Adj u v) :
    (u.2 = 0 ∧ v.2 = 1 ∧ v.1 = u.1 + sa) ∨ (v.2 = 0 ∧ u.2 = 1 ∧ u.1 = v.1 + sa) ∨
    (u.2 = 1 ∧ v.2 = 2 ∧ v.1 = u.1 + sb) ∨ (v.2 = 1 ∧ u.2 = 2 ∧ u.1 = v.1 + sb) ∨
    (u.2 = 2 ∧ v.2 = 0 ∧ v.1 = u.1 + sc) ∨ (v.2 = 2 ∧ u.2 = 0 ∧ u.1 = v.1 + sc) := by
  rw [crossFactor, SimpleGraph.IsOneFactor.toSimpleGraph_adj] at hadj
  rcases u with ⟨ux, ui⟩; rcases v with ⟨vx, vi⟩
  fin_cases ui <;> dsimp only [crossFactorMap] at hadj <;> split_ifs at hadj <;>
    simp only [Prod.mk.injEq] at hadj <;> rcases hadj with ⟨rfl, rfl⟩ <;> simp [sub_add_cancel]

private lemma crossFactor_disj_bool {m : ℕ} {sa₁ sa₂ sb₁ sb₂ sc₁ sc₂ : ZMod m}
    {bit₁ bit₂ : ZMod m → Bool} {b₁ b₂ : Bool} (hsa : sa₁ = sa₂) (hsb : sb₁ = sb₂)
    (hsc : sc₁ = sc₂) (hbit : bit₁ = bit₂) (hb : b₁ ≠ b₂)
    {hf₁ : ∀ x, bit₁ (x + (sa₁ + sb₁ + sc₁)) ≠ bit₁ x}
    {hf₂ : ∀ x, bit₂ (x + (sa₂ + sb₂ + sc₂)) ≠ bit₂ x} :
    Disjoint (crossFactor sa₁ sb₁ sc₁ bit₁ b₁ hf₁)
      (crossFactor sa₂ sb₂ sc₂ bit₂ b₂ hf₂) := by
  subst hsa hsb hsc hbit; rw [disjoint_iff]; ext ⟨ux, ui⟩ ⟨vx, vi⟩
  simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]; rintro ⟨h1, h2⟩
  rw [crossFactor, SimpleGraph.IsOneFactor.toSimpleGraph_adj] at h1 h2
  cases b₁ <;> cases b₂ <;> first | exact (hb rfl).elim |
    (fin_cases ui <;> dsimp only [crossFactorMap] at h1 h2 <;> split_ifs at h1 h2 <;>
      simp only [Prod.mk.injEq] at h1 h2 <;>
      first | exact absurd (h1.2.trans h2.2.symm) (by decide) | simp_all)

private lemma crossFactor_disj_triple {m : ℕ} {sa₁ sb₁ sc₁ sa₂ sb₂ sc₂ : ZMod m}
    {bit₁ bit₂ : ZMod m → Bool} {b₁ b₂ : Bool} (hsa : sa₁ ≠ sa₂) (hsb : sb₁ ≠ sb₂)
    (hsc : sc₁ ≠ sc₂) {hf₁ : ∀ x, bit₁ (x + (sa₁ + sb₁ + sc₁)) ≠ bit₁ x}
    {hf₂ : ∀ x, bit₂ (x + (sa₂ + sb₂ + sc₂)) ≠ bit₂ x} :
    Disjoint (crossFactor sa₁ sb₁ sc₁ bit₁ b₁ hf₁) (crossFactor sa₂ sb₂ sc₂ bit₂ b₂ hf₂) := by
  rw [disjoint_iff]; ext u v; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
  rintro ⟨h1, h2⟩; rcases crossFactor_adj_shift h1 with h | h | h | h | h | h <;>
    rcases crossFactor_adj_shift h2 with k | k | k | k | k | k <;> simp_all

private lemma crossFactor_disj_liftFiber {m : ℕ} {G₀ : SimpleGraph (ZMod m)}
    {sa sb sc : ZMod m} {bit : ZMod m → Bool} {b : Bool}
    {hf : ∀ x, bit (x + (sa + sb + sc)) ≠ bit x} :
    Disjoint (liftFiber G₀) (crossFactor sa sb sc bit b hf) := by
  rw [disjoint_iff]; ext u v; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
  rintro ⟨h1, h2⟩; have h12 := h1.1
  rcases crossFactor_adj_shift h2 with h | h | h | h | h | h <;>
    (rcases h with ⟨ha, hb, _⟩; rw [ha, hb] at h12; revert h12; decide)

private lemma crossFactor_disj_tBTri {r i : ℕ} (hr : 2 ≤ r) (hi : i < 2 * r - 3) {b : Bool}
    {hf : ∀ x, tripleBit r i (x + (((tripleNat r i).1 : ZMod (2 * r)) +
      (tripleNat r i).2.1 + (tripleNat r i).2.2)) ≠ tripleBit r i x}
    {u v : ZMod (2 * r) × Fin 3}
    (hadj : (crossFactor ((tripleNat r i).1 : ZMod (2 * r)) (tripleNat r i).2.1
      (tripleNat r i).2.2 (tripleBit r i) b hf).Adj u v)
    {t : Fin 3} {x : ZMod (2 * r)} (hu : u ∈ tBTri r t x) (hv : v ∈ tBTri r t x) : False := by
  have : NeZero (2 * r) := ⟨by omega⟩; have hP := tripleNat_props hr hi
  have bad01 : ∀ {px qx}, (px, (0 : Fin 3)) ∈ tBTri r t x → (qx, (1 : Fin 3)) ∈ tBTri r t x →
      qx = px + ((tripleNat r i).1 : ZMod (2 * r)) → False := fun {px qx} hp hq hsh ↦ by
    have heq := natCast_zmod_inj hP.1.1 (tBPairs_bounds hr t).1
      (add_left_cancel (hsh.symm.trans (by rw [mem_tBTri0.mp hp, mem_tBTri1.mp hq])))
    have h3 := hP.2.1; rw [heq] at h3
    fin_cases t <;> by_cases hr2 : r = 2 <;> simp [tBPairs, hr2] at h3
  have bad12 : ∀ {px qx}, (px, (1 : Fin 3)) ∈ tBTri r t x → (qx, (2 : Fin 3)) ∈ tBTri r t x →
      qx = px + ((tripleNat r i).2.1 : ZMod (2 * r)) → False := fun {px qx} hp hq hsh ↦ by
    have heq := natCast_zmod_inj hP.1.2.1
      (lt_of_le_of_lt (Nat.sub_le _ _) (tBPairs_bounds hr t).2.1) (by
        rw [Nat.cast_sub (tBPairs_bounds hr t).2.2, eq_sub_of_add_eq' hsh.symm,
          mem_tBTri1.mp hp, mem_tBTri2.mp hq]; ring)
    by_cases hr2 : r = 2
    · subst hr2; have h3 := (hP.2.2.1 rfl).1; rw [h3] at heq
      fin_cases t <;> revert heq <;> decide
    · have h123 := (hP.2.2.2.1 (by omega)).1; rw [heq] at h123
      fin_cases t <;> simp [tBPairs, hr2] at h123
  have bad20 : ∀ {px qx}, (px, (2 : Fin 3)) ∈ tBTri r t x → (qx, (0 : Fin 3)) ∈ tBTri r t x →
      qx = px + ((tripleNat r i).2.2 : ZMod (2 * r)) → False := fun {px qx} hp hq hsh ↦ by
    have hzero : (((tripleNat r i).2.2 + (tBPairs r t).2 : ℕ) : ZMod (2 * r)) = 0 := by
      push_cast; rw [eq_sub_of_add_eq' hsh.symm, mem_tBTri2.mp hp, mem_tBTri0.mp hq]; ring
    obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ (2 * r)).mp hzero
    have hlt_b : (tBPairs r t).2 < 2 * r ∧ 1 ≤ (tBPairs r t).2 :=
      ⟨(tBPairs_bounds hr t).2.1, by fin_cases t <;> by_cases hr2 : r = 2 <;> simp [tBPairs, hr2]⟩
    have hm1 : m = 1 := by nlinarith [hP.1.2.2]
    have hsum : (tripleNat r i).2.2 + (tBPairs r t).2 = 2 * r := by rw [hm, hm1, mul_one]
    by_cases hr2 : r = 2
    · subst hr2; have h0 := (hP.2.2.1 rfl).2; rw [h0] at hsum
      fin_cases t <;> revert hsum <;> decide
    · have hne := (hP.2.2.2.1 (by omega)).2; fin_cases t <;> simp [tBPairs, hr2] at hsum <;> omega
  rcases u with ⟨ux, ui⟩; rcases v with ⟨vx, vi⟩
  rcases crossFactor_adj_shift hadj with ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl, h3⟩ |
    ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl, h3⟩ <;>
    first | exact bad01 hu hv h3 | exact bad01 hv hu h3 | exact bad12 hu hv h3 |
      exact bad12 hv hu h3 | exact bad20 hu hv h3 | exact bad20 hv hu h3

private lemma choose_two_six_mul_add_five (k : ℕ) :
    (6 * k + 5).choose 2 - 4 = 3 * (6 * k ^ 2 + 9 * k + 2) := by
  have hmul : (6 * k + 5) * (6 * k + 5 - 1) = 2 * (3 * (6 * k ^ 2 + 9 * k + 2) + 4) := by
    rw [show 6 * k + 5 - 1 = 6 * k + 4 by omega]; ring
  rw [Nat.choose_two_right, hmul, Nat.mul_div_right _ (by decide)]; omega

private lemma exists_packing_mod_six_eq_five (k : ℕ) :
    ∃ P : Finset (Finset (Fin (6 * k + 5))),
      (⊤ : SimpleGraph (Fin (6 * k + 5))).IsEdgeDisjointTriangleFamily P ∧
      3 * #P = (6 * k + 5).choose 2 - 4 ∧
      ∃ v₀ : Fin (6 * k + 5), #(P.filter (v₀ ∈ ·)) ≤ 3 * k + 1 := by
  induction k using Nat.strong_induction_on with | ind k ih =>
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact ⟨{({0, 1, 2} : Finset (Fin 5)), {0, 3, 4}}, by decide, by decide, 1, by decide⟩
  · rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨P_A, hPA, hcardA, v_A, hvA⟩ := ih m' (by omega)
      set r : ℕ := m' + 2; have : NeZero (2 * r) := ⟨by omega⟩; have hr : 2 ≤ r := by omega
      let B := ZMod (2 * r) × Fin 3
      have hcardB : Fintype.card B = 6 * r := by simp [B, Fintype.card_prod]; ring
      have hBeven : Even (Fintype.card B) := ⟨3 * r, by omega⟩
      obtain ⟨F₀, hF₀⟩ := SimpleGraph.exists_isKFactorization_top_of_even_card
        (V := ZMod (2 * r)) ⟨r, by rw [ZMod.card]; ring⟩
      obtain ⟨hTB_fam, hTB_card⟩ := tBFamily_props r hr
      let H : Fin (6 * m' + 5) → SimpleGraph B := fun a ↦
        if ha : a.1 < 2 * r - 1 then liftFiber (F₀ ⟨a.1, by rw [ZMod.card]; exact ha⟩)
        else let t := (a.1 - (2 * r - 1)) / 2; let T := tripleNat r t
          crossFactor (T.1 : ZMod (2 * r)) T.2.1 T.2.2 (tripleBit r t)
            (decide ((a.1 - (2 * r - 1)) % 2 = 1)) (tripleBit_flip r t hr (by omega))
      have hHk : ∀ a, (⊤ : SimpleGraph B).IsKFactor (H a) 1 := fun a ↦ by
        dsimp only [H, crossFactor]; split_ifs
        · exact liftFiber_isKFactor (hF₀.isKFactor _)
        · exact SimpleGraph.IsOneFactor.isKFactor_toSimpleGraph _
      have hHdisj : Pairwise fun a₁ a₂ ↦ Disjoint (H a₁) (H a₂) := fun a₁ a₂ hne ↦ by
        dsimp only [H]; split_ifs with h1 h2
        · exact liftFiber_disjoint (hF₀.pairwise_disjoint fun heq ↦
            hne (Fin.ext (by simpa [Fin.ext_iff] using heq)))
        · exact crossFactor_disj_liftFiber
        · exact crossFactor_disj_liftFiber.symm
        · set t₁ := (a₁.1 - (2 * r - 1)) / 2; set t₂ := (a₂.1 - (2 * r - 1)) / 2
          have ht₁ : t₁ < 2 * r - 3 := by omega
          have ht₂ : t₂ < 2 * r - 3 := by omega
          by_cases ht : t₁ = t₂
          · have hb : decide ((a₁.1 - (2 * r - 1)) % 2 = 1) ≠
                decide ((a₂.1 - (2 * r - 1)) % 2 = 1) :=
              fun heq ↦ hne (Fin.ext (by simp only [decide_eq_decide] at heq; omega))
            exact crossFactor_disj_bool
              (congrArg (fun t ↦ ((tripleNat r t).1 : ZMod (2 * r))) ht)
              (congrArg (fun t ↦ ((tripleNat r t).2.1 : ZMod (2 * r))) ht)
              (congrArg (fun t ↦ ((tripleNat r t).2.2 : ZMod (2 * r))) ht)
              (congrArg (tripleBit r) ht) hb
          · have hP₁ := tripleNat_props hr ht₁; have hP₂ := tripleNat_props hr ht₂
            have hinj := tripleNat_inj hr ht₁ ht₂
            exact crossFactor_disj_triple
              (fun h ↦ ht (hinj.1 (natCast_zmod_inj hP₁.1.1 hP₂.1.1 h)))
              (fun h ↦ ht (hinj.2.1 (natCast_zmod_inj hP₁.1.2.1 hP₂.1.2.1 h)))
              (fun h ↦ ht (hinj.2.2 (natCast_zmod_inj hP₁.1.2.2 hP₂.1.2.2 h)))
      have hHT : ∀ a u v, (H a).Adj u v → ∀ t ∈ tBFamily r, ¬ (u ∈ t ∧ v ∈ t) :=
          fun a u v hadj s hs ⟨hu, hv⟩ ↦ by
        rcases mem_image.mp hs with ⟨⟨i, x⟩, _, rfl⟩
        dsimp only [H] at hadj; split_ifs at hadj with ha
        exacts [liftFiber_disj_TB hadj hu hv, crossFactor_disj_tBTri hr (by omega) hadj hu hv]
      obtain ⟨Q, hQ_fam, hQ_card, hQ_v⟩ :=
        factorJoinPacking hBeven P_A (tBFamily r) H hPA hTB_fam hHk hHdisj hHT
      let e : Fin (6 * m' + 5) ⊕ B ≃ Fin (6 * (2 * (m' + 1)) + 5) := Fintype.equivOfCardEq (by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hcardB]; omega)
      obtain ⟨P, hP_fam, hP_card, hP_v⟩ := transferPacking e hQ_fam
      refine ⟨P, hP_fam, ?_, e (Sum.inl v_A), ?_⟩
      · rw [hP_card, hQ_card, hTB_card, hcardB, Fintype.card_fin, show 6 * r / 2 = 3 * r by omega,
          choose_two_six_mul_add_five,
          show #P_A = 6 * m' ^ 2 + 9 * m' + 2 by have := choose_two_six_mul_add_five m'; omega]
        dsimp only [r]; ring
      · rw [hP_v, hQ_v, hcardB, show 6 * r / 2 = 3 * r by omega]; omega
    · obtain ⟨P_A, hPA, hcardA, v_A, hvA⟩ := ih m (by omega)
      let B := Fin (6 * m + 6)
      have hBeven : Even (Fintype.card B) := ⟨3 * m + 3, by simp [B]; ring⟩
      obtain ⟨F₀, hF₀⟩ := SimpleGraph.exists_isKFactorization_top_of_even_card hBeven
      obtain ⟨Q, hQ_fam, hQ_card, hQ_v⟩ := factorJoinPacking hBeven P_A ∅
        (fun a : Fin (6 * m + 5) ↦ F₀ (Fin.cast (by simp [B]) a)) hPA
        (SimpleGraph.isEdgeDisjointTriangleFamily_empty _) (fun a ↦ hF₀.isKFactor _)
        (fun a₁ a₂ hne ↦ hF₀.pairwise_disjoint (fun h ↦ hne (Fin.cast_injective _ h)))
        (fun _ _ _ _ _ h ↦ by simp at h)
      let e : Fin (6 * m + 5) ⊕ B ≃ Fin (6 * (2 * m + 1) + 5) :=
        Fintype.equivOfCardEq (by simp [B]; omega)
      obtain ⟨P, hP_fam, hP_card, hP_v⟩ := transferPacking e hQ_fam
      refine ⟨P, hP_fam, ?_, e (Sum.inl v_A), ?_⟩
      · rw [hP_card, hQ_card, card_empty, add_zero, Fintype.card_fin, Fintype.card_fin,
          show (6 * m + 6) / 2 = 3 * m + 3 by omega, choose_two_six_mul_add_five,
          show #P_A = 6 * m ^ 2 + 9 * m + 2 by have := choose_two_six_mul_add_five m; omega]; ring
      · rw [hP_v, hQ_v, Fintype.card_fin, show (6 * m + 6) / 2 = 3 * m + 3 by omega]; omega

private lemma lower_bound_mod_six_eq_five {n : ℕ} (hm : n % 6 = 5) :
    n.choose 2 - 4 ≤ 3 * (⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k + 5 := ⟨n / 6, by omega⟩
  obtain ⟨P, hP, hcard, _, _⟩ := exists_packing_mod_six_eq_five k
  rw [← hcard]; exact Nat.mul_le_mul_left 3 hP.card_le_maxEdgeDisjointTriangles

private lemma lower_bound_mod_six_eq_four {n : ℕ} (hm : n % 6 = 4) :
    n.choose 2 - (n / 2 + 1) ≤ 3 * (⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k + 4 := ⟨n / 6, by omega⟩
  obtain ⟨P, hP, hcard, v₀, hv₀⟩ := exists_packing_mod_six_eq_five k
  have hle := maxEdgeDisjointTriangles_top_ge_of_delete_vertex
    (show Fintype.card (Fin (6 * k + 5)) = (6 * k + 4) + 1 by simp) v₀ hP
  have h1 : (6 * k + 5).choose 2 = (6 * k + 4).choose 2 + (6 * k + 4) := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
  rw [show (6 * k + 4) / 2 = 3 * k + 2 by omega]; omega

end SixMulAddFiveConstruction

/-! ### Exact Feder–Subi formula (Proposition 7) and lower bounds -/

section PropositionSeven

/-- **Feder–Subi exact triangle packing formula** (Proposition 7, `\label{prop:pK}`,
`split2.tex:28-43`), integer multiplication-cleared form: for every `n ≥ 2`,
`3 * (⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles = n.choose 2 - federSubiDefect n`. -/
theorem three_mul_maxEdgeDisjointTriangles_top_eq {n : ℕ} (hn : 2 ≤ n) :
    3 * (⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles = n.choose 2 - federSubiDefect n := by
  refine le_antisymm (maxEdgeDisjointTriangles_top_le n) ?_
  rw [federSubiDefect_def]; have hmod : n % 6 < 6 := Nat.mod_lt n (by decide)
  interval_cases hm : n % 6
  exacts [lower_bound_mod_six_eq_zero hn hm, Nat.sub_zero _ ▸ lower_bound_mod_six_eq_one hn hm,
    lower_bound_mod_six_eq_two hm, Nat.sub_zero _ ▸ lower_bound_mod_six_eq_three hm,
    lower_bound_mod_six_eq_four hm, lower_bound_mod_six_eq_five hm]

/-- **Feder–Subi exact triangle packing formula** (Proposition 7, `\label{prop:pK}`,
`split2.tex:28-43`): for every `n ≥ 2`, `maxEdgeDisjointTriangles` equals
`((n.choose 2 : ℝ) - federSubiDefect n) / 3`. -/
theorem maxEdgeDisjointTriangles_top_eq_real {n : ℕ} (hn : 2 ≤ n) :
    ((⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles : ℝ) =
      ((n.choose 2 : ℝ) - (federSubiDefect n : ℝ)) / 3 := by
  have hnat := three_mul_maxEdgeDisjointTriangles_top_eq hn
  have hle := federSubiDefect_le_choose_two n
  have hR : (3 : ℝ) * ((⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles : ℝ) +
      (federSubiDefect n : ℝ) = (n.choose 2 : ℝ) := by exact_mod_cast (by omega :
    3 * (⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles + federSubiDefect n = n.choose 2)
  linarith

private lemma nat_div_two_cast {n : ℕ} (h : n % 2 = 0) : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  rw [Nat.mul_div_cancel_left _ (by decide)]; push_cast; ring

/-- Residue-class specialization of Proposition 7 for `n % 6 ∈ {1, 3}`. -/
theorem maxEdgeDisjointTriangles_top_eq_real_of_mod_six_eq_one_or_three {n : ℕ} (hn : 2 ≤ n)
    (hm : n % 6 = 1 ∨ n % 6 = 3) :
    ((⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles : ℝ) = (n.choose 2 : ℝ) / 3 := by
  rw [maxEdgeDisjointTriangles_top_eq_real hn, federSubiDefect_def]
  rcases hm with hm | hm <;> simp [hm]

/-- Residue-class specialization of Proposition 7 for `n % 6 = 5`. -/
theorem maxEdgeDisjointTriangles_top_eq_real_of_mod_six_eq_five {n : ℕ} (hm : n % 6 = 5) :
    ((⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles : ℝ) = ((n.choose 2 : ℝ) - 4) / 3 := by
  rw [maxEdgeDisjointTriangles_top_eq_real (by omega), federSubiDefect_def, hm]; norm_num

/-- Residue-class specialization of Proposition 7 for `n % 6 ∈ {0, 2}`. -/
theorem maxEdgeDisjointTriangles_top_eq_real_of_mod_six_eq_zero_or_two {n : ℕ} (hn : 2 ≤ n)
    (hm : n % 6 = 0 ∨ n % 6 = 2) :
    ((⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles : ℝ) =
      ((n.choose 2 : ℝ) - (n : ℝ) / 2) / 3 := by
  rw [maxEdgeDisjointTriangles_top_eq_real hn, show federSubiDefect n = n / 2 by
    rw [federSubiDefect_def]; rcases hm with hm | hm <;> simp [hm], nat_div_two_cast (by omega)]

/-- Residue-class specialization of Proposition 7 for `n % 6 = 4`. -/
theorem maxEdgeDisjointTriangles_top_eq_real_of_mod_six_eq_four {n : ℕ} (hm : n % 6 = 4) :
    ((⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles : ℝ) =
      ((n.choose 2 : ℝ) - ((n : ℝ) / 2 + 1)) / 3 := by
  rw [maxEdgeDisjointTriangles_top_eq_real (by omega), show federSubiDefect n = n / 2 + 1 by
    rw [federSubiDefect_def, hm]; rfl, Nat.cast_add, Nat.cast_one, nat_div_two_cast (by omega)]

private lemma two_mul_federSubiDefect_le {n : ℕ} (hn : 2 ≤ n) :
    2 * federSubiDefect n ≤ n + 3 := by
  rw [federSubiDefect_eq]; split_ifs <;> omega

/-- Uniform lower bound in Proposition 7 (`split2.tex:42`): for every `n ≥ 2`,
`((n.choose 2 : ℝ) - (n : ℝ) / 2 - 3 / 2) / 3` is at most
`((⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles : ℝ)`. -/
theorem maxEdgeDisjointTriangles_top_lower_bound {n : ℕ} (hn : 2 ≤ n) :
    ((n.choose 2 : ℝ) - (n : ℝ) / 2 - 3 / 2) / 3 ≤
      ((⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles : ℝ) := by
  have hleR : (2 : ℝ) * (federSubiDefect n : ℝ) ≤ (n : ℝ) + 3 :=
    by exact_mod_cast two_mul_federSubiDefect_le hn
  rw [maxEdgeDisjointTriangles_top_eq_real hn]; linarith

/-- Natural-number lower bound used in dense split-graph estimates (`split2.tex:95`): for every
`n ≥ 5`, `(n - 2) * (n - 1) ≤ 6 * (⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles`. -/
theorem six_mul_maxEdgeDisjointTriangles_top_ge_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    (n - 2) * (n - 1) ≤ 6 * (⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles := by
  have h3 := three_mul_maxEdgeDisjointTriangles_top_eq (by omega : 2 ≤ n)
  have hdef := federSubiDefect_le_choose_two n
  have hle := two_mul_federSubiDefect_le (by omega : 2 ≤ n); have h2c := two_mul_choose_two n
  have hmul : (n - 2) * (n - 1) + 2 * (n - 1) = n * (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩; simp only [Nat.add_sub_cancel]; ring
  omega

/-- Real-valued lower bound for `n ≥ 5` (`split2.tex:95`):
`((n : ℝ) - 2) * ((n : ℝ) - 1) / 6 ≤ ((⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles : ℝ)`. -/
theorem maxEdgeDisjointTriangles_top_ge_choose_two_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    ((n : ℝ) - 2) * ((n : ℝ) - 1) / 6 ≤
      ((⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles : ℝ) := by
  have hnat : ((n - 2 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) ≤
      6 * ((⊤ : SimpleGraph (Fin n)).maxEdgeDisjointTriangles : ℝ) := by
    exact_mod_cast six_mul_maxEdgeDisjointTriangles_top_ge_of_five_le hn
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hnat; norm_num at hnat; linarith

private lemma maxTri_top_iso_fin (V : Type*) [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).maxEdgeDisjointTriangles =
      (⊤ : SimpleGraph (Fin (Fintype.card V))).maxEdgeDisjointTriangles :=
  SimpleGraph.maxEdgeDisjointTriangles_eq_of_iso
    (SimpleGraph.Iso.completeGraph (Fintype.equivFin V))

/-- General `[Fintype V]` form of `three_mul_maxEdgeDisjointTriangles_top_eq`. -/
theorem three_mul_maxEdgeDisjointTriangles_top_eq_of_fintype {V : Type*} [Fintype V]
    [DecidableEq V] (hn : 2 ≤ Fintype.card V) :
    3 * (⊤ : SimpleGraph V).maxEdgeDisjointTriangles =
      (Fintype.card V).choose 2 - federSubiDefect (Fintype.card V) := by
  rw [maxTri_top_iso_fin]; exact three_mul_maxEdgeDisjointTriangles_top_eq hn

/-- General `[Fintype V]` form of `maxEdgeDisjointTriangles_top_eq_real`. -/
theorem maxEdgeDisjointTriangles_top_eq_real_of_fintype {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) :
    ((⊤ : SimpleGraph V).maxEdgeDisjointTriangles : ℝ) =
      (((Fintype.card V).choose 2 : ℝ) - (federSubiDefect (Fintype.card V) : ℝ)) / 3 := by
  rw [maxTri_top_iso_fin]; exact maxEdgeDisjointTriangles_top_eq_real hn

/-- General `[Fintype V]` form of `maxEdgeDisjointTriangles_top_lower_bound`. -/
theorem maxEdgeDisjointTriangles_top_lower_bound_of_fintype {V : Type*} [Fintype V]
    [DecidableEq V] (hn : 2 ≤ Fintype.card V) :
    (((Fintype.card V).choose 2 : ℝ) - (Fintype.card V : ℝ) / 2 - 3 / 2) / 3 ≤
      ((⊤ : SimpleGraph V).maxEdgeDisjointTriangles : ℝ) := by
  have hleR : (2 : ℝ) * (federSubiDefect (Fintype.card V) : ℝ) ≤ (Fintype.card V : ℝ) + 3 := by
    exact_mod_cast two_mul_federSubiDefect_le hn
  have heq := maxEdgeDisjointTriangles_top_eq_real_of_fintype (V := V) hn
  linarith

/-- General `[Fintype V]` form of `six_mul_maxEdgeDisjointTriangles_top_ge_of_five_le`. -/
theorem six_mul_maxEdgeDisjointTriangles_top_ge_of_five_le_of_fintype {V : Type*} [Fintype V]
    [DecidableEq V] (hn : 5 ≤ Fintype.card V) :
    (Fintype.card V - 2) * (Fintype.card V - 1) ≤
      6 * (⊤ : SimpleGraph V).maxEdgeDisjointTriangles := by
  have h3 :=
    three_mul_maxEdgeDisjointTriangles_top_eq_of_fintype (V := V) (by omega : 2 ≤ Fintype.card V)
  have hdef := federSubiDefect_le_choose_two (Fintype.card V)
  have hle := two_mul_federSubiDefect_le (by omega : 2 ≤ Fintype.card V)
  have h2c := two_mul_choose_two (Fintype.card V)
  have hmul : (Fintype.card V - 2) * (Fintype.card V - 1) + 2 * (Fintype.card V - 1) =
      Fintype.card V * (Fintype.card V - 1) := by
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 2 := ⟨Fintype.card V - 2, by omega⟩
    rw [hm, Nat.add_sub_cancel]; ring
  omega

/-- General `[Fintype V]` form of `maxEdgeDisjointTriangles_top_ge_choose_two_of_five_le`. -/
theorem maxEdgeDisjointTriangles_top_ge_choose_two_of_five_le_of_fintype {V : Type*} [Fintype V]
    [DecidableEq V] (hn : 5 ≤ Fintype.card V) :
    ((Fintype.card V : ℝ) - 2) * ((Fintype.card V : ℝ) - 1) / 6 ≤
      ((⊤ : SimpleGraph V).maxEdgeDisjointTriangles : ℝ) := by
  have hnat : ((Fintype.card V - 2 : ℕ) : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) ≤
      6 * ((⊤ : SimpleGraph V).maxEdgeDisjointTriangles : ℝ) := by
    exact_mod_cast six_mul_maxEdgeDisjointTriangles_top_ge_of_five_le_of_fintype (V := V) hn
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hnat
  norm_num at hnat
  linarith

end PropositionSeven

end Papers.arxiv_2405_11409
