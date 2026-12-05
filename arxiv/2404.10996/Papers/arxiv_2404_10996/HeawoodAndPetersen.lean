module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimi Egawa, Michitaka Furuya, "Forbidden
   subgraphs generating a finite set of graphs with minimum degree three and large girth",
   arXiv:2404.10996, https://arxiv.org/abs/2404.10996v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2404_10996.MooreAndPaths

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Petersen Graph, the Heawood Graph, and Contracted Heawood Infrastructure

This module constructs the canonical 14-vertex Heawood graph (`heawoodGraph`) and its 13-vertex
single-edge contraction (`heawoodContracted`), establishes all structural and chromatic properties
of the three sporadic $\{C_3, C_4, P_8\}$-free graphs of minimum degree at least $3$ appearing in
Theorem A (`\label{Thm-P8-free}`, Chudnovsky and Stacho), and develops reusable induced-$P_8$,
contraction-lifting, and neighborhood-bijection isomorphism criteria for `P8Free.lean`.

## Main declarations

- `IsC3C4Free.pathGraph_eight_isIndContained_of_chain`,
  `Adj.isIndContained_pathGraph_of_contractEdge`, `contractEdgeIsoOfIso`,
  `nonempty_iso_of_injective_of_neighborSet_eq`.
- `connected_petersenGraph`, `isC3C4Free_petersenGraph`, `three_le_minDegree_petersenGraph`,
  `not_pathGraph_eight_isIndContained_petersenGraph`, `isInG3Tilde_petersenGraph_pathGraph_eight`,
  `colorable_three_petersenGraph`, `chromaticNumber_petersenGraph_le_three`,
  `nonempty_iso_petersenGraph_of_fiveCycle`.
- `heawoodGraph`, `heawoodShift`, `heawoodDouble`, `isRegularOfDegree_heawoodGraph`,
  `three_le_minDegree_heawoodGraph`, `isC3C4Free_heawoodGraph`, `connected_heawoodGraph`,
  `not_pathGraph_eight_isIndContained_heawoodGraph`, `isInG3Tilde_heawoodGraph_pathGraph_eight`,
  `colorable_two_heawoodGraph`, `colorable_three_heawoodGraph`,
  `chromaticNumber_heawoodGraph_le_three`, `nonempty_iso_heawoodGraph_of_sixCycle`.
- `heawoodBaseEdge`, `heawoodContracted`, `exists_aut_heawoodGraph_map_edge`,
  `nonempty_iso_heawoodContracted_of_mem_edgeSet`, `connected_heawoodContracted`,
  `isC3C4Free_heawoodContracted`, `three_le_minDegree_heawoodContracted`,
  `not_pathGraph_eight_isIndContained_heawoodContracted`,
  `isInG3Tilde_heawoodContracted_pathGraph_eight`, `colorable_three_heawoodContracted`,
  `chromaticNumber_heawoodContracted_le_three`, `nonempty_iso_heawoodContracted_of_fiveCycle`.

## Source correspondence

- Section 1.1 (`main.tex` lines 596–607), Theorem A (`\label{Thm-P8-free}`, Chudnovsky and
  Stacho): the Petersen graph, the Heawood graph, and the single-edge contraction of the Heawood
  graph as the three connected $\{C_3, C_4, P_8\}$-free graphs with $\delta(G) \ge 3$, each
  satisfying $\chi(G) \le 3$.
-/

@[expose] public section

namespace Papers.arxiv_2404_10996

open SimpleGraph

/-! ### Induced-$P_8$ chain criterion, contraction lifting, and isomorphism criteria -/

section Criteria

/-- In a $\{C_3, C_4\}$-free graph `G`, eight vertices `v₀..v₇` induce `pathGraph 8` whenever
consecutive pairs are adjacent, length-2 steps do not backtrack (`vᵢ ≠ vᵢ₊₂`), and the 10 pairs at
index separation at least `4` are non-adjacent. -/
theorem IsC3C4Free.pathGraph_eight_isIndContained_of_chain {V : Type*} {G : SimpleGraph V}
    (hG : IsC3C4Free G) {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄)
    (h45 : G.Adj v₄ v₅) (h56 : G.Adj v₅ v₆) (h67 : G.Adj v₆ v₇)
    (hne02 : v₀ ≠ v₂) (hne13 : v₁ ≠ v₃) (hne24 : v₂ ≠ v₄)
    (hne35 : v₃ ≠ v₅) (hne46 : v₄ ≠ v₆) (hne57 : v₅ ≠ v₇)
    (hn04 : ¬ G.Adj v₀ v₄) (hn15 : ¬ G.Adj v₁ v₅) (hn26 : ¬ G.Adj v₂ v₆) (hn37 : ¬ G.Adj v₃ v₇)
    (hn05 : ¬ G.Adj v₀ v₅) (hn16 : ¬ G.Adj v₁ v₆) (hn27 : ¬ G.Adj v₂ v₇)
    (hn06 : ¬ G.Adj v₀ v₆) (hn17 : ¬ G.Adj v₁ v₇) (hn07 : ¬ G.Adj v₀ v₇) :
    pathGraph 8 ⊴ G := by
  have hn02 : ¬ G.Adj v₀ v₂ := hG.not_adj_of_adj_adj h01 h12
  have hn13 : ¬ G.Adj v₁ v₃ := hG.not_adj_of_adj_adj h12 h23
  have hn24 : ¬ G.Adj v₂ v₄ := hG.not_adj_of_adj_adj h23 h34
  have hn35 : ¬ G.Adj v₃ v₅ := hG.not_adj_of_adj_adj h34 h45
  have hn46 : ¬ G.Adj v₄ v₆ := hG.not_adj_of_adj_adj h45 h56
  have hn57 : ¬ G.Adj v₅ v₇ := hG.not_adj_of_adj_adj h56 h67
  have hn03 : ¬ G.Adj v₀ v₃ := fun h ↦
    hG.not_adj_of_common_neighbors hne13 hne02.symm h12 h01.symm h23.symm h.symm
  have hn14 : ¬ G.Adj v₁ v₄ := fun h ↦
    hG.not_adj_of_common_neighbors hne24 hne13.symm h23 h12.symm h34.symm h.symm
  have hn25 : ¬ G.Adj v₂ v₅ := fun h ↦
    hG.not_adj_of_common_neighbors hne35 hne24.symm h34 h23.symm h45.symm h.symm
  have hn36 : ¬ G.Adj v₃ v₆ := fun h ↦
    hG.not_adj_of_common_neighbors hne46 hne35.symm h45 h34.symm h56.symm h.symm
  have hn47 : ¬ G.Adj v₄ v₇ := fun h ↦
    hG.not_adj_of_common_neighbors hne57 hne46.symm h56 h45.symm h67.symm h.symm
  have hne01 : v₀ ≠ v₁ := h01.ne; have hne12 : v₁ ≠ v₂ := h12.ne
  have hne23 : v₂ ≠ v₃ := h23.ne; have hne34 : v₃ ≠ v₄ := h34.ne
  have hne45 : v₄ ≠ v₅ := h45.ne; have hne56 : v₅ ≠ v₆ := h56.ne
  have hne67 : v₆ ≠ v₇ := h67.ne
  have hne03 : v₀ ≠ v₃ := fun h ↦ hn02 (h ▸ h23.symm)
  have hne14 : v₁ ≠ v₄ := fun h ↦ hn13 (h ▸ h34.symm)
  have hne25 : v₂ ≠ v₅ := fun h ↦ hn24 (h ▸ h45.symm)
  have hne36 : v₃ ≠ v₆ := fun h ↦ hn35 (h ▸ h56.symm)
  have hne47 : v₄ ≠ v₇ := fun h ↦ hn46 (h ▸ h67.symm)
  have hne04 : v₀ ≠ v₄ := fun h ↦ hn03 (h ▸ h34.symm)
  have hne15 : v₁ ≠ v₅ := fun h ↦ hn14 (h ▸ h45.symm)
  have hne26 : v₂ ≠ v₆ := fun h ↦ hn25 (h ▸ h56.symm)
  have hne37 : v₃ ≠ v₇ := fun h ↦ hn36 (h ▸ h67.symm)
  have hne05 : v₀ ≠ v₅ := fun h ↦ hn04 (h ▸ h45.symm)
  have hne16 : v₁ ≠ v₆ := fun h ↦ hn15 (h ▸ h56.symm)
  have hne27 : v₂ ≠ v₇ := fun h ↦ hn26 (h ▸ h67.symm)
  have hne06 : v₀ ≠ v₆ := fun h ↦ hn05 (h ▸ h56.symm)
  have hne17 : v₁ ≠ v₇ := fun h ↦ hn16 (h ▸ h67.symm)
  have hne07 : v₀ ≠ v₇ := fun h ↦ hn06 (h ▸ h67.symm)
  let u : Fin 8 → V := ![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇]
  refine exists_isInducedPathSeq_iff_isIndContained.mp ⟨u, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [u, Ne.symm]
  · intro i j; fin_cases i <;> fin_cases j <;>
      simp [u, adj_comm, h01, h12, h23, h34, h45, h56, h67,
        hn02, hn13, hn24, hn35, hn46, hn57, hn03, hn14, hn25, hn36, hn47,
        hn04, hn15, hn26, hn37, hn05, hn16, hn27, hn06, hn17, hn07]

private lemma isC3C4Free_of_card_inter {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h3 : ∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w)
    (h4 : ∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1) :
    IsC3C4Free G := by
  rw [isC3C4Free_iff_forall_adj]
  refine ⟨h3, fun u v x y huv hxy hux huy hvx hvy ↦ hxy ?_⟩
  exact Finset.card_le_one.mp (h4 u v huv) x
    (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u x).mpr hux, (G.mem_neighborFinset v x).mpr hvx⟩)
    y (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u y).mpr huy,
      (G.mem_neighborFinset v y).mpr hvy⟩)

private lemma isInducedPathSeq_of_lt {V : Type*} {G : SimpleGraph V} {m : ℕ} {v : Fin m → V}
    (h : ∀ {i j : Fin m}, i.1 < j.1 → v i ≠ v j ∧ (G.Adj (v i) (v j) ↔ i.1 + 1 = j.1)) :
    IsInducedPathSeq G v := by
  refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact False.elim ((h hlt).1 hij)
    · exact Fin.ext heq
    · exact False.elim ((h hgt).1 hij.symm)
  · rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · rw [(h hlt).2]; omega
    · have : i = j := Fin.ext heq; subst this; simp
    · rw [adj_comm, (h hgt).2]; omega

private lemma contractProj_eq_left_iff {V : Type*} {G : SimpleGraph V} {x y : V}
    (hadj : G.Adj x y) {v : V} :
    contractProj s(x, y) v = contractProj s(x, y) x ↔ v = x ∨ v = y := by
  rw [contractProj_eq_iff, Sym2.eq_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with rfl | (⟨rfl, hxy⟩ | ⟨rfl, _⟩)
    · exact Or.inl rfl
    · exact False.elim (hadj.ne hxy)
    · exact Or.inr rfl
  · rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

private lemma contractEdge_adj_of_ne {V : Type*} {G : SimpleGraph V} {x y : V}
    (hadj : G.Adj x y) {a b : V} (ha : a ≠ x ∧ a ≠ y) (hb : b ≠ x ∧ b ≠ y) :
    (G.contractEdge s(x, y)).Adj (contractProj s(x, y) a) (contractProj s(x, y) b) ↔
      G.Adj a b := by
  rw [contractEdge_adj_iff]
  have hπ : ∀ {w z : V}, z ≠ x ∧ z ≠ y →
      contractProj s(x, y) w = contractProj s(x, y) z → w = z := by
    intro w z hz heq
    rcases contractProj_eq_iff.mp heq with rfl | hpair
    · rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        [exact (hz.2 rfl).elim; exact (hz.1 rfl).elim]
  exact ⟨fun ⟨_, a', b', hab', ha', hb'⟩ ↦ hπ ha ha' ▸ hπ hb hb' ▸ hab',
    fun hab ↦ ⟨fun h ↦ hab.ne (hπ hb h), a, b, hab, rfl, rfl⟩⟩

private lemma contractEdge_adj_base_iff {V : Type*} {G : SimpleGraph V} {x y : V}
    (hadj : G.Adj x y) {a : V} (ha : a ≠ x ∧ a ≠ y) :
    (G.contractEdge s(x, y)).Adj (contractProj s(x, y) a) (contractProj s(x, y) x) ↔
      G.Adj a x ∨ G.Adj a y := by
  rw [contractEdge_adj_iff]
  have hne : contractProj s(x, y) a ≠ contractProj s(x, y) x := by
    intro h; rw [contractProj_eq_left_iff hadj] at h; tauto
  refine ⟨fun ⟨_, a', b', hab', ha', hb'⟩ ↦ ?_, fun h ↦ ⟨hne, ?_⟩⟩
  · have ha_eq : a' = a := by
      rcases contractProj_eq_iff.mp ha' with rfl | hpair
      · rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          [exact (ha.2 rfl).elim; exact (ha.1 rfl).elim]
    rw [ha_eq] at hab'
    exact ((contractProj_eq_left_iff hadj).mp hb').elim
      (fun h ↦ Or.inl (h ▸ hab')) (fun h ↦ Or.inr (h ▸ hab'))
  · exact h.elim (fun hax ↦ ⟨a, x, hax, rfl, rfl⟩)
      (fun hay ↦ ⟨a, y, hay, rfl, (contractProj_eq_left_iff hadj).mpr (Or.inr rfl)⟩)

/-- Single-edge contraction reflects induced path containment: if `G.Adj x y` and `pathGraph m` is
an induced subgraph of `G.contractEdge s(x, y)`, then `pathGraph m` is already an induced subgraph
of `G`. -/
theorem Adj.isIndContained_pathGraph_of_contractEdge {V : Type*} {G : SimpleGraph V} {x y : V}
    (hadj : G.Adj x y) {m : ℕ} (hP : pathGraph m ⊴ G.contractEdge s(x, y)) :
    pathGraph m ⊴ G := by
  classical
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · rcases m with _ | m'
    · exact ⟨{ toFun := Fin.elim0, inj' := fun i ↦ i.elim0, map_rel_iff' := fun {i} ↦ i.elim0 }⟩
    · obtain rfl : m' = 0 := by omega
      exact ⟨{ toFun := fun _ ↦ x, inj' := fun i j _ ↦ Fin.ext (by omega),
               map_rel_iff' := fun {i j} ↦ iff_of_false (G.loopless.irrefl x)
                 (by simp [pathGraph_adj]) }⟩
  obtain ⟨u, hu⟩ := exists_isInducedPathSeq_iff_isIndContained.mpr hP
  rw [← exists_isInducedPathSeq_iff_isIndContained]
  let f : Fin m → V := fun i ↦ Classical.choose (Quotient.exists_rep (u i))
  have hf_proj : ∀ i : Fin m, contractProj s(x, y) (f i) = u i :=
    fun i ↦ Classical.choose_spec (Quotient.exists_rep (u i))
  by_cases hex : ∃ k : Fin m, u k = contractProj s(x, y) x
  · obtain ⟨k, hk⟩ := hex
    have hf_ne : ∀ {i : Fin m}, i ≠ k → f i ≠ x ∧ f i ≠ y := fun {i} hi ↦ by
      have hne : u i ≠ contractProj s(x, y) x := hk ▸ hu.injective.ne hi
      rw [← hf_proj i, ne_eq, contractProj_eq_left_iff hadj] at hne; tauto
    have hf_base : ∀ {i : Fin m}, i ≠ k →
        ((G.Adj (f i) x ∨ G.Adj (f i) y) ↔ (k.1 + 1 = i.1 ∨ i.1 + 1 = k.1)) := fun {i} hi ↦ by
      rw [← contractEdge_adj_base_iff hadj (hf_ne hi), hf_proj, ← hk, adj_comm, hu.adj_iff]
    have hreplace : ∀ z : V, (z = x ∨ z = y) →
        (∀ i : Fin m, i ≠ k → (G.Adj z (f i) ↔ (k.1 + 1 = i.1 ∨ i.1 + 1 = k.1))) →
        ∃ v : Fin m → V, IsInducedPathSeq G v := by
      intro z hz hzf
      refine ⟨fun i ↦ if i = k then z else f i, isInducedPathSeq_of_lt fun {i j} hlt ↦ ?_⟩
      by_cases hi : i = k
      · subst hi; have hj : j ≠ i := Fin.ne_of_val_ne (by omega)
        simp only [↓reduceIte, hj]
        rcases hz with rfl | rfl
        · refine ⟨fun h ↦ (hf_ne hj).1 h.symm, ?_⟩; rw [hzf j hj]; omega
        · refine ⟨fun h ↦ (hf_ne hj).2 h.symm, ?_⟩; rw [hzf j hj]; omega
      · by_cases hj : j = k
        · subst hj; simp only [hi, ↓reduceIte]
          rcases hz with rfl | rfl
          · refine ⟨fun h ↦ (hf_ne hi).1 h, ?_⟩; rw [adj_comm, hzf i hi]; omega
          · refine ⟨fun h ↦ (hf_ne hi).2 h, ?_⟩; rw [adj_comm, hzf i hi]; omega
        · simp only [hi, hj, ↓reduceIte]
          refine ⟨fun h ↦ (Fin.ne_of_val_ne (by omega))
            (hu.injective ((hf_proj i).symm.trans ((congrArg _ h).trans (hf_proj j)))), ?_⟩
          rw [← contractEdge_adj_of_ne hadj (hf_ne hi) (hf_ne hj), hf_proj, hf_proj, hu.adj_iff]
          omega
    have hend : ∀ (nb : Fin m), nb ≠ k → (k.1 + 1 = nb.1 ∨ nb.1 + 1 = k.1) →
        (∀ i : Fin m, i ≠ k → i ≠ nb → ¬ (k.1 + 1 = i.1 ∨ i.1 + 1 = k.1)) →
        ∃ v : Fin m → V, IsInducedPathSeq G v := by
      intro nb hnb hstep hrest
      have hfar0 : ∀ i : Fin m, i ≠ k → i ≠ nb → ¬ G.Adj (f i) x ∧ ¬ G.Adj (f i) y :=
        fun i hik hinb ↦ by have hnot := mt (hf_base hik).mp (hrest i hik hinb); tauto
      rcases (hf_base hnb).mpr hstep with hx1 | hy1
      · refine hreplace x (Or.inl rfl) fun i hik ↦ ?_
        by_cases hinb : i = nb
        · subst hinb; exact iff_of_true hx1.symm hstep
        · exact iff_of_false (fun h ↦ (hfar0 i hik hinb).1 h.symm) (hrest i hik hinb)
      · refine hreplace y (Or.inr rfl) fun i hik ↦ ?_
        by_cases hinb : i = nb
        · subst hinb; exact iff_of_true hy1.symm hstep
        · exact iff_of_false (fun h ↦ (hfar0 i hik hinb).2 h.symm) (hrest i hik hinb)
    by_cases hk0 : k.1 = 0
    · refine hend ⟨1, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))
        (Or.inl (by dsimp; omega)) fun i _ hi1 ↦ ?_
      have : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h); omega
    by_cases hkm : k.1 = m - 1
    · refine hend ⟨m - 2, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))
        (Or.inr (by dsimp; omega)) fun i _ him ↦ ?_
      have : i.1 ≠ m - 2 := fun h ↦ him (Fin.ext h); have := i.2; omega
    have hk_pos : 0 < k.1 := by omega
    have hk_lt : k.1 + 1 < m := by omega
    let ip : Fin m := ⟨k.1 - 1, by omega⟩
    let iq : Fin m := ⟨k.1 + 1, hk_lt⟩
    have hip_ne : ip ≠ k := Fin.ne_of_val_ne (by dsimp [ip]; omega)
    have hiq_ne : iq ≠ k := Fin.ne_of_val_ne (by dsimp [iq]; omega)
    have hp_adj : G.Adj (f ip) x ∨ G.Adj (f ip) y :=
      (hf_base hip_ne).mpr (Or.inr (by dsimp [ip]; omega))
    have hq_adj : G.Adj (f iq) x ∨ G.Adj (f iq) y := (hf_base hiq_ne).mpr (Or.inl rfl)
    have hfar : ∀ {i : Fin m}, i ≠ k → i ≠ ip → i ≠ iq → ¬ G.Adj (f i) x ∧ ¬ G.Adj (f i) y := by
      intro i hik hip hiq
      have hno : ¬ (k.1 + 1 = i.1 ∨ i.1 + 1 = k.1) := by
        have : i.1 ≠ k.1 - 1 := fun h ↦ hip (Fin.ext h)
        have : i.1 ≠ k.1 + 1 := fun h ↦ hiq (Fin.ext h); omega
      have hnot := mt (hf_base hik).mp hno; tauto
    by_cases hbx : G.Adj (f ip) x ∧ G.Adj (f iq) x
    · refine hreplace x (Or.inl rfl) fun i hik ↦ ?_
      by_cases hip : i = ip
      · subst hip; exact iff_of_true hbx.1.symm (Or.inr (by dsimp [ip]; omega))
      by_cases hiq : i = iq
      · subst hiq; exact iff_of_true hbx.2.symm (Or.inl rfl)
      have : i.1 ≠ k.1 - 1 := fun h ↦ hip (Fin.ext h)
      have : i.1 ≠ k.1 + 1 := fun h ↦ hiq (Fin.ext h)
      exact iff_of_false (fun h ↦ (hfar hik hip hiq).1 h.symm) (by omega)
    by_cases hby : G.Adj (f ip) y ∧ G.Adj (f iq) y
    · refine hreplace y (Or.inr rfl) fun i hik ↦ ?_
      by_cases hip : i = ip
      · subst hip; exact iff_of_true hby.1.symm (Or.inr (by dsimp [ip]; omega))
      by_cases hiq : i = iq
      · subst hiq; exact iff_of_true hby.2.symm (Or.inl rfl)
      have : i.1 ≠ k.1 - 1 := fun h ↦ hip (Fin.ext h)
      have : i.1 ≠ k.1 + 1 := fun h ↦ hiq (Fin.ext h)
      exact iff_of_false (fun h ↦ (hfar hik hip hiq).2 h.symm) (by omega)
    have hsplit : ∃ z₁ z₂ : V, G.Adj z₁ z₂ ∧ (z₁ = x ∧ z₂ = y ∨ z₁ = y ∧ z₂ = x) ∧
        G.Adj (f ip) z₁ ∧ ¬ G.Adj (f ip) z₂ ∧ G.Adj (f iq) z₂ ∧ ¬ G.Adj (f iq) z₁ := by
      rcases hp_adj with hpx | hpy <;> rcases hq_adj with hqx | hqy
      · exact False.elim (hbx ⟨hpx, hqx⟩)
      · exact ⟨x, y, hadj, Or.inl ⟨rfl, rfl⟩, hpx, fun h ↦ hby ⟨h, hqy⟩,
          hqy, fun h ↦ hbx ⟨hpx, h⟩⟩
      · exact ⟨y, x, hadj.symm, Or.inr ⟨rfl, rfl⟩, hpy, fun h ↦ hbx ⟨h, hqx⟩,
          hqx, fun h ↦ hby ⟨hpy, h⟩⟩
      · exact False.elim (hby ⟨hpy, hqy⟩)
    obtain ⟨z₁, z₂, hz₁₂, hz_pair, hp₁, hnp₂, hq₂, hnq₁⟩ := hsplit
    have hne_z : ∀ {i : Fin m}, i ≠ k → f i ≠ z₁ ∧ f i ≠ z₂ := fun {i} hi ↦ by
      rcases hz_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hf_ne hi
      · exact (hf_ne hi).symm
    have hfar_z : ∀ {i : Fin m}, i ≠ k → i ≠ ip → i ≠ iq →
        ¬ G.Adj (f i) z₁ ∧ ¬ G.Adj (f i) z₂ := fun {i} hik hip hiq ↦ by
      rcases hz_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hfar hik hip hiq
      · exact (hfar hik hip hiq).symm
    let idx : Fin m → Fin m := fun t ↦ if t.1 < k.1 then t else ⟨t.1 - 1, by omega⟩
    have hidx_val : ∀ t : Fin m, (idx t).1 = if t.1 < k.1 then t.1 else t.1 - 1 := fun t ↦ by
      dsimp only [idx]; split_ifs <;> rfl
    have hidx_ne : ∀ {t : Fin m}, t.1 ≠ k.1 → t.1 ≠ k.1 + 1 → idx t ≠ k := fun {t} _ _ ↦
      Fin.ne_of_val_ne (by rw [hidx_val]; split_ifs <;> omega)
    let v : Fin m → V := fun t ↦
      if t.1 = k.1 then z₁ else if t.1 = k.1 + 1 then z₂ else f (idx t)
    have hv_lt : ∀ {t : Fin m}, t.1 < k.1 → v t = f t := fun {t} ht ↦ by
      have ht0 : t.1 ≠ k.1 := by omega
      have ht1 : t.1 ≠ k.1 + 1 := by omega
      have ht_idx : idx t = t := Fin.ext (by simp [hidx_val, ht])
      simp [v, ht0, ht1, ht_idx]
    have hv_eq0 : ∀ {t : Fin m}, t.1 = k.1 → v t = z₁ := fun {t} ht ↦ by simp [v, ht]
    have hv_eq1 : ∀ {t : Fin m}, t.1 = k.1 + 1 → v t = z₂ := fun {t} ht ↦ by simp [v, ht]
    have hv_gt : ∀ {t : Fin m}, k.1 + 1 < t.1 → v t = f (idx t) := fun {t} _ ↦ by
      dsimp only [v]; split_ifs <;> first | rfl | omega
    refine ⟨v, isInducedPathSeq_of_lt fun {i j} hlt ↦ ?_⟩
    by_cases hj_le : j.1 ≤ k.1
    · by_cases hjk : j.1 = k.1
      · rw [hv_lt (by omega), hv_eq0 hjk]
        have hik : i ≠ k := Fin.ne_of_val_ne (by omega)
        refine ⟨(hne_z hik).1, ?_⟩
        by_cases hip_eq : i = ip
        · subst hip_eq; exact iff_of_true hp₁ (by dsimp [ip]; omega)
        · have : i.1 ≠ k.1 - 1 := fun h ↦ hip_eq (Fin.ext h)
          exact iff_of_false (hfar_z hik hip_eq (Fin.ne_of_val_ne (by dsimp [iq]; omega))).1
            (by omega)
      · rw [hv_lt (by omega), hv_lt (by omega)]
        have hik : i ≠ k := Fin.ne_of_val_ne (by omega)
        have hjk' : j ≠ k := Fin.ne_of_val_ne (by omega)
        refine ⟨fun h ↦ (Fin.ne_of_val_ne (by omega))
          (hu.injective ((hf_proj i).symm.trans ((congrArg _ h).trans (hf_proj j)))), ?_⟩
        rw [← contractEdge_adj_of_ne hadj (hf_ne hik) (hf_ne hjk'), hf_proj, hf_proj, hu.adj_iff]
        omega
    · by_cases hjk1 : j.1 = k.1 + 1
      · rw [hv_eq1 hjk1]
        by_cases hik : i.1 = k.1
        · rw [hv_eq0 hik]; exact ⟨hz₁₂.ne, iff_of_true hz₁₂ (by omega)⟩
        · rw [hv_lt (by omega)]
          have hik' : i ≠ k := Fin.ne_of_val_ne hik
          refine ⟨(hne_z hik').2, iff_of_false ?_ (by omega)⟩
          by_cases hip_eq : i = ip
          · subst hip_eq; exact hnp₂
          · exact (hfar_z hik' hip_eq (Fin.ne_of_val_ne (by dsimp [iq]; omega))).2
      · have hjk_gt : k.1 + 1 < j.1 := by omega
        have hj_ne0 : j.1 ≠ k.1 := by omega
        have hj_idx_val : (idx j).1 = j.1 - 1 := by rw [hidx_val]; split_ifs <;> omega
        rw [hv_gt hjk_gt]
        by_cases hik : i.1 = k.1
        · rw [hv_eq0 hik]
          refine ⟨(hne_z (hidx_ne hj_ne0 hjk1)).1.symm, iff_of_false (fun h ↦ ?_) (by omega)⟩
          have hnot_ip : idx j ≠ ip := Fin.ne_of_val_ne (by rw [hj_idx_val]; dsimp [ip]; omega)
          by_cases hq_eq : idx j = iq
          · rw [hq_eq] at h; exact hnq₁ h.symm
          · exact (hfar_z (hidx_ne hj_ne0 hjk1) hnot_ip hq_eq).1 h.symm
        · by_cases hik1 : i.1 = k.1 + 1
          · rw [hv_eq1 hik1]
            refine ⟨(hne_z (hidx_ne hj_ne0 hjk1)).2.symm, ?_⟩
            by_cases hj2 : j.1 = k.1 + 2
            · have hq_eq : idx j = iq := Fin.ext (by rw [hj_idx_val]; dsimp [iq]; omega)
              rw [hq_eq]; exact iff_of_true hq₂.symm (by omega)
            · refine iff_of_false (fun h ↦ ?_) (by omega)
              have hnot_ip : idx j ≠ ip := Fin.ne_of_val_ne (by rw [hj_idx_val]; dsimp [ip]; omega)
              have hnot_iq : idx j ≠ iq := Fin.ne_of_val_ne (by rw [hj_idx_val]; dsimp [iq]; omega)
              exact (hfar_z (hidx_ne hj_ne0 hjk1) hnot_ip hnot_iq).2 h.symm
          · have hvi : v i = f (idx i) := by simp [v, hik, hik1]
            rw [hvi]
            have hidx_lt : (idx i).1 < (idx j).1 := by
              rw [hidx_val, hj_idx_val]; split_ifs <;> omega
            refine ⟨fun h ↦ (Fin.ne_of_val_ne (by omega))
              (hu.injective ((hf_proj _).symm.trans ((congrArg _ h).trans (hf_proj _)))), ?_⟩
            rw [← contractEdge_adj_of_ne hadj (hf_ne (hidx_ne hik hik1))
              (hf_ne (hidx_ne hj_ne0 hjk1)), hf_proj, hf_proj, hu.adj_iff, hidx_val, hj_idx_val]
            split_ifs <;> omega
  · push Not at hex
    have hf_ne : ∀ i : Fin m, f i ≠ x ∧ f i ≠ y := fun i ↦ by
      have hne := hex i
      rw [← hf_proj i, ne_eq, contractProj_eq_left_iff hadj] at hne; tauto
    refine ⟨f, fun i j hij ↦
      hu.injective ((hf_proj i).symm.trans ((congrArg _ hij).trans (hf_proj j))), fun i j ↦ ?_⟩
    rw [← contractEdge_adj_of_ne hadj (hf_ne i) (hf_ne j), hf_proj, hf_proj, hu.adj_iff]

/-- Any graph isomorphism `φ : G₁ ≃g G₂` mapping `e₁` to `e₂` induces a graph isomorphism
`G₁.contractEdge e₁ ≃g G₂.contractEdge e₂`. -/
def contractEdgeIsoOfIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ ≃g G₂) {e₁ : Sym2 V₁} {e₂ : Sym2 V₂} (he : Sym2.map φ e₁ = e₂) :
    G₁.contractEdge e₁ ≃g G₂.contractEdge e₂ where
  toFun := Quotient.lift (fun x ↦ contractProj e₂ (φ x)) fun a b hab ↦ by
    rw [contractProj_eq_iff]
    exact hab.elim (fun h ↦ Or.inl (congrArg φ h)) fun h ↦
      Or.inr ((Sym2.map_mk φ a b).symm.trans ((congrArg (Sym2.map φ) h).trans he))
  invFun := Quotient.lift (fun y ↦ contractProj e₁ (φ.symm y)) fun a b hab ↦ by
    rw [contractProj_eq_iff]
    rcases hab with rfl | hab_eq
    · exact Or.inl rfl
    · refine Or.inr ((Sym2.map_mk φ.symm a b).symm.trans ?_)
      rw [hab_eq, ← he, Sym2.map_map]; simp
  left_inv c := by obtain ⟨x, rfl⟩ := Quotient.exists_rep c; simp [contractProj_def]
  right_inv c := by obtain ⟨y, rfl⟩ := Quotient.exists_rep c; simp [contractProj_def]
  map_rel_iff' := by
    intro c₁ c₂
    obtain ⟨x₁, rfl⟩ := Quotient.exists_rep c₁
    obtain ⟨x₂, rfl⟩ := Quotient.exists_rep c₂
    change (G₂.contractEdge e₂).Adj (contractProj e₂ (φ x₁)) (contractProj e₂ (φ x₂)) ↔
      (G₁.contractEdge e₁).Adj (contractProj e₁ x₁) (contractProj e₁ x₂)
    have hce : ∀ a b : V₁,
        contractProj e₂ (φ a) = contractProj e₂ (φ b) ↔
          contractProj e₁ a = contractProj e₁ b := by
      intro a b
      rw [contractProj_eq_iff, contractProj_eq_iff, φ.injective.eq_iff]
      refine or_congr_right ⟨fun h ↦ ?_, fun h ↦ by rw [← Sym2.map_mk, h, he]⟩
      have h' := congrArg (Sym2.map φ.symm) h
      rw [Sym2.map_mk, ← he, Sym2.map_map] at h'; simpa using h'
    rw [contractEdge_adj_iff, contractEdge_adj_iff]
    refine and_congr (not_congr (hce x₁ x₂)) ⟨fun ⟨y₁, y₂, hy, hy₁, hy₂⟩ ↦
      ⟨φ.symm y₁, φ.symm y₂, φ.symm.map_rel_iff.mpr hy,
        (hce (φ.symm y₁) x₁).mp (by simpa using hy₁),
        (hce (φ.symm y₂) x₂).mp (by simpa using hy₂)⟩,
      fun ⟨a₁, a₂, ha, ha₁, ha₂⟩ ↦
        ⟨φ a₁, φ a₂, φ.map_rel_iff.mpr ha, (hce a₁ x₁).mpr ha₁, (hce a₂ x₂).mpr ha₂⟩⟩

/-- Neighborhood-bijection criterion for graph isomorphism: if `G` is connected, `W` is nonempty,
and `f : W → V` is injective with `G.neighborSet (f x) = f '' (H.neighborSet x)` for every
`x : W`, then `G` and `H` are isomorphic (`Nonempty (G ≃g H)`). -/
theorem nonempty_iso_of_injective_of_neighborSet_eq {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hconn : G.Connected) [Nonempty W] {f : W → V}
    (hinj : Function.Injective f) (hN : ∀ x : W, G.neighborSet (f x) = f '' (H.neighborSet x)) :
    Nonempty (G ≃g H) := by
  have hsurj : Function.Surjective f := by
    obtain ⟨w₀⟩ := ‹Nonempty W›
    intro v
    obtain ⟨p⟩ := hconn (f w₀) v
    have hmem : ∀ {a b : V}, G.Walk a b → a ∈ Set.range f → b ∈ Set.range f := by
      intro a b q; induction q with
      | nil => exact id
      | @cons u u' _ hu _ ih =>
        rintro ⟨x, rfl⟩
        have hu' : u' ∈ G.neighborSet (f x) := hu
        rw [hN x] at hu'
        obtain ⟨y, _, rfl⟩ := hu'
        exact ih ⟨y, rfl⟩
    exact hmem p ⟨w₀, rfl⟩
  exact ⟨({ toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩
            map_rel_iff' := fun {x y} ↦ by
              change G.Adj (f x) (f y) ↔ H.Adj x y
              rw [← mem_neighborSet, hN x, hinj.mem_set_image, mem_neighborSet] } : H ≃g G).symm⟩

end Criteria

/-! ### The Petersen graph (`SimpleGraph.petersenGraph`) -/

section Petersen

/-- Any finite 3-regular graph containing `pathGraph 8` as an induced subgraph has at least `12`
vertices. -/
theorem twelve_le_card_of_isRegularOfDegree_three_of_pathGraph_eight {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hP : pathGraph 8 ⊴ G) : 12 ≤ Fintype.card V := by
  let _ : DecidableEq V := Classical.decEq V
  obtain ⟨f⟩ := hP
  let S : Finset V := Finset.univ.image f
  have hS_card : S.card = 8 := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  have hSc_card : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
  let pNbr : Fin 8 → Finset (Fin 8) := fun i ↦
    Finset.univ.filter (fun j : Fin 8 ↦ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
  have hdeg_in : ∀ i : Fin 8, (G.neighborFinset (f i) ∩ S).card = (pNbr i).card := by
    intro i
    have heq : G.neighborFinset (f i) ∩ S = (pNbr i).image f := by
      ext v
      simp only [Finset.mem_inter, mem_neighborFinset, S, pNbr, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, ← pathGraph_adj]
      exact ⟨fun ⟨hadj, j, hj⟩ ↦ ⟨j, f.map_rel_iff.mp (hj ▸ hadj), hj⟩,
        fun ⟨j, hadj, hj⟩ ↦ ⟨hj ▸ f.map_rel_iff.mpr hadj, j, hj⟩⟩
    rw [heq, Finset.card_image_of_injective _ f.injective]
  have hdeg_out : ∀ i : Fin 8, (G.neighborFinset (f i) \ S).card = 3 - (pNbr i).card := by
    intro i
    have htot := Finset.card_inter_add_card_sdiff (G.neighborFinset (f i)) S
    rw [G.card_neighborFinset_eq_degree, hreg (f i), hdeg_in i] at htot; omega
  have hsum_S : ∑ x ∈ S, (G.neighborFinset x \ S).card = 10 := by
    rw [Finset.sum_image (fun i _ j _ hij ↦ f.injective hij)]
    simp_rw [hdeg_out]; decide
  have hcut : ∑ x ∈ S, (G.neighborFinset x \ S).card =
      ∑ y ∈ Sᶜ, (G.neighborFinset y ∩ S).card := by
    have hL : ∀ x ∈ S, (G.neighborFinset x \ S).card =
        ∑ y ∈ Sᶜ, if G.Adj x y then 1 else 0 := fun x _ ↦ by
      have : G.neighborFinset x \ S = Sᶜ.filter (G.Adj x) := by
        ext y; simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_filter,
          Finset.mem_compl, and_comm]
      rw [this, Finset.card_filter]
    have hR : ∀ y ∈ Sᶜ, (G.neighborFinset y ∩ S).card =
        ∑ x ∈ S, if G.Adj x y then 1 else 0 := fun y _ ↦ by
      have : G.neighborFinset y ∩ S = S.filter (fun x ↦ G.Adj x y) := by
        ext x; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_filter,
          adj_comm, and_comm]
      rw [this, Finset.card_filter]
    rw [Finset.sum_congr rfl hL, Finset.sum_comm, Finset.sum_congr rfl hR]
  have hle_Sc : ∑ y ∈ Sᶜ, (G.neighborFinset y ∩ S).card ≤ 3 * Sᶜ.card := by
    calc ∑ y ∈ Sᶜ, (G.neighborFinset y ∩ S).card
      _ ≤ ∑ y ∈ Sᶜ, (G.neighborFinset y).card :=
          Finset.sum_le_sum fun y _ ↦ Finset.card_le_card Finset.inter_subset_left
      _ = ∑ _y ∈ Sᶜ, 3 :=
          Finset.sum_congr rfl fun y _ ↦ (G.card_neighborFinset_eq_degree y).trans (hreg y)
      _ = 3 * Sᶜ.card := by simp [mul_comm]
  omega

/-- `SimpleGraph.petersenGraph` is connected. -/
theorem connected_petersenGraph : petersenGraph.Connected := by
  have h0 : ∀ u : Fin 5 × Bool, petersenGraph.Reachable (0, false) u := by
    rintro ⟨i, b⟩
    have h0i : petersenGraph.Reachable (0, false) (i, false) := by
      fin_cases i
      · exact .refl _
      · exact Adj.reachable (by decide)
      · exact (Adj.reachable (by decide : petersenGraph.Adj (0, false) (1, false))).trans
          (Adj.reachable (by decide))
      · exact (Adj.reachable (by decide : petersenGraph.Adj (0, false) (4, false))).trans
          (Adj.reachable (by decide))
      · exact Adj.reachable (by decide)
    cases b
    · exact h0i
    · exact h0i.trans (Adj.reachable (by simp [petersenGraph_adj]))
  rw [connected_iff]; exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v), ⟨(0, false)⟩⟩

private lemma petersenGraph_neighborSet_false (i : Fin 5) :
    petersenGraph.neighborSet (i, false) = {(i - 1, false), (i + 1, false), (i, true)} := by
  ext ⟨j, b⟩; fin_cases i <;> fin_cases j <;> cases b <;> decide

private lemma petersenGraph_neighborSet_true (i : Fin 5) :
    petersenGraph.neighborSet (i, true) = {(i, false), (i - 2, true), (i + 2, true)} := by
  ext ⟨j, b⟩; fin_cases i <;> fin_cases j <;> cases b <;> decide

/-- `SimpleGraph.petersenGraph` is $\{C_3, C_4\}$-free. -/
theorem isC3C4Free_petersenGraph : IsC3C4Free petersenGraph :=
  isC3C4Free_of_card_inter (by decide) (by decide)

/-- `SimpleGraph.petersenGraph` has minimum degree at least `3`. -/
theorem three_le_minDegree_petersenGraph : 3 ≤ petersenGraph.minDegree :=
  three_le_minDegree_iff.mpr fun v ↦ (isRegularOfDegree_petersenGraph v).ge

/-- `SimpleGraph.petersenGraph` contains no induced copy of `pathGraph 8`. -/
theorem not_pathGraph_eight_isIndContained_petersenGraph : ¬ (pathGraph 8 ⊴ petersenGraph) := by
  intro hP
  have h12 :=
    twelve_le_card_of_isRegularOfDegree_three_of_pathGraph_eight isRegularOfDegree_petersenGraph hP
  have h10 : Fintype.card (Fin 5 × Bool) = 10 := by decide
  omega

/-- `SimpleGraph.petersenGraph` belongs to $\tilde{\mathcal{G}}_3(\{C_3, C_4, P_8\})$. -/
theorem isInG3Tilde_petersenGraph_pathGraph_eight :
    IsInG3Tilde petersenGraph (pathGraph 8) :=
  isInG3Tilde_iff_minDegree.mpr ⟨connected_petersenGraph, isC3C4Free_petersenGraph,
    not_pathGraph_eight_isIndContained_petersenGraph, three_le_minDegree_petersenGraph⟩

/-- Explicit proper $3$-coloring of `SimpleGraph.petersenGraph`. -/
theorem colorable_three_petersenGraph : petersenGraph.Colorable 3 := by
  let col : Fin 5 × Bool → Fin 3 := fun ⟨i, b⟩ ↦
    if b then (![1, 2, 2, 0, 0] : Fin 5 → Fin 3) i else (![0, 1, 0, 1, 2] : Fin 5 → Fin 3) i
  exact ⟨Coloring.mk col (by decide)⟩

/-- The chromatic number of `SimpleGraph.petersenGraph` is at most `3`. -/
theorem chromaticNumber_petersenGraph_le_three : petersenGraph.chromaticNumber ≤ 3 :=
  colorable_three_petersenGraph.chromaticNumber_le

/-- Recognition criterion for `SimpleGraph.petersenGraph` from a 5-cycle `v : Fin 5 → V` and five
complementary pentagram vertices `a : Fin 5 → V` in a connected graph `G`. -/
theorem nonempty_iso_petersenGraph_of_fiveCycle {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (v a : Fin 5 → V)
    (hv_inj : Function.Injective v) (ha_inj : Function.Injective a)
    (hdisj : ∀ i j : Fin 5, v i ≠ a j)
    (hNv : ∀ i : Fin 5, G.neighborSet (v i) = {v (i - 1), v (i + 1), a i})
    (hNa : ∀ i : Fin 5, G.neighborSet (a i) = {v i, a (i - 2), a (i + 2)}) :
    Nonempty (G ≃g petersenGraph) := by
  let f : Fin 5 × Bool → V := fun ⟨i, b⟩ ↦ if b then a i else v i
  have hinj : Function.Injective f := by
    rintro ⟨i, b₁⟩ ⟨j, b₂⟩ hij
    cases b₁ <;> cases b₂
    · exact Prod.ext (hv_inj hij) rfl
    · exact False.elim (hdisj i j hij)
    · exact False.elim (hdisj j i hij.symm)
    · exact Prod.ext (ha_inj hij) rfl
  refine nonempty_iso_of_injective_of_neighborSet_eq hconn hinj ?_
  rintro ⟨i, b⟩; cases b
  · change G.neighborSet (v i) = f '' petersenGraph.neighborSet (i, false)
    rw [hNv i, petersenGraph_neighborSet_false]; simp [f, Set.image_insert_eq]
  · change G.neighborSet (a i) = f '' petersenGraph.neighborSet (i, true)
    rw [hNa i, petersenGraph_neighborSet_true]; simp [f, Set.image_insert_eq]

end Petersen

/-! ### The Heawood graph (`heawoodGraph : SimpleGraph (ZMod 7 × Bool)`) -/

section Heawood

/-- The **Heawood graph** on `ZMod 7 × Bool` ($14$ vertices), realized as the bipartite point-line
incidence graph of the Fano plane via the quadratic-residue difference set
$\{1, 2, 4\} \subseteq \mathbb{Z}/7\mathbb{Z}$. -/
def heawoodGraph : SimpleGraph (ZMod 7 × Bool) where
  Adj u v :=
    match u.2, v.2 with
    | false, true => v.1 - u.1 = 1 ∨ v.1 - u.1 = 2 ∨ v.1 - u.1 = 4
    | true, false => u.1 - v.1 = 1 ∨ u.1 - v.1 = 2 ∨ u.1 - v.1 = 4
    | _, _ => False
  symm.symm u v := by cases u.2 <;> cases v.2 <;> exact id
  loopless.irrefl u := by cases u.2 <;> exact False.elim

/-- Decidable adjacency instance for `heawoodGraph`. -/
instance instDecidableRelHeawoodGraphAdj : DecidableRel heawoodGraph.Adj := fun u v ↦
  match u, v with
  | (x, false), (y, true) => inferInstanceAs (Decidable (y - x = 1 ∨ y - x = 2 ∨ y - x = 4))
  | (x, true), (y, false) => inferInstanceAs (Decidable (x - y = 1 ∨ x - y = 2 ∨ x - y = 4))
  | (_, false), (_, false) => isFalse id
  | (_, true), (_, true) => isFalse id

/-- Definitional unfolding of `heawoodGraph.Adj`. -/
theorem heawoodGraph_def (u v : ZMod 7 × Bool) :
    heawoodGraph.Adj u v =
      match u.2, v.2 with
      | false, true => v.1 - u.1 = 1 ∨ v.1 - u.1 = 2 ∨ v.1 - u.1 = 4
      | true, false => u.1 - v.1 = 1 ∨ u.1 - v.1 = 2 ∨ u.1 - v.1 = 4
      | _, _ => False := rfl

/-- Adjacency characterization of `heawoodGraph`. -/
@[simp, grind =]
theorem heawoodGraph_adj (u v : ZMod 7 × Bool) :
    heawoodGraph.Adj u v ↔
      match u.2, v.2 with
      | false, true => v.1 - u.1 = 1 ∨ v.1 - u.1 = 2 ∨ v.1 - u.1 = 4
      | true, false => u.1 - v.1 = 1 ∨ u.1 - v.1 = 2 ∨ u.1 - v.1 = 4
      | _, _ => False := Iff.rfl

private lemma heawoodGraph_snd_ne_of_adj {u v : ZMod 7 × Bool} (h : heawoodGraph.Adj u v) :
    u.2 ≠ v.2 := by
  rcases u with ⟨_, b₁⟩; rcases v with ⟨_, b₂⟩
  cases b₁ <;> cases b₂ <;> simp_all [heawoodGraph_adj]

private lemma heawoodGraph_neighborSet_false (x : ZMod 7) :
    heawoodGraph.neighborSet (x, false) = {(x + 1, true), (x + 2, true), (x + 4, true)} := by
  ext ⟨y, b⟩
  cases b <;> simp only [mem_neighborSet, heawoodGraph_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq, and_true, reduceCtorEq, and_false, or_self]
  simp [sub_eq_iff_eq_add']

private lemma heawoodGraph_neighborSet_true (y : ZMod 7) :
    heawoodGraph.neighborSet (y, true) = {(y - 1, false), (y - 2, false), (y - 4, false)} := by
  ext ⟨x, b⟩
  cases b <;> simp only [mem_neighborSet, heawoodGraph_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq, and_true, reduceCtorEq, and_false, or_self]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | h | h
    · exact Or.inl (by linear_combination -h)
    · exact Or.inr (Or.inl (by linear_combination -h))
    · exact Or.inr (Or.inr (by linear_combination -h))
  · rcases h with rfl | rfl | rfl <;> [exact Or.inl (by ring);
      exact Or.inr (Or.inl (by ring)); exact Or.inr (Or.inr (by ring))]

private lemma exists_common_neighbor_heawoodGraph {u v : ZMod 7 × Bool}
    (hne : u ≠ v) (hpart : u.2 = v.2) :
    ∃ w : ZMod 7 × Bool, heawoodGraph.Adj u w ∧ heawoodGraph.Adj v w := by
  have hall : ∀ a b : ZMod 7 × Bool, a ≠ b → a.2 = b.2 →
      ∃ w : ZMod 7 × Bool, heawoodGraph.Adj a w ∧ heawoodGraph.Adj b w := by decide
  exact hall u v hne hpart

/-- Cyclic shift automorphism `(x, b) ↦ (x + c, b)` of `heawoodGraph` for `c : ZMod 7`. -/
def heawoodShift (c : ZMod 7) : heawoodGraph ≃g heawoodGraph where
  toFun u := (u.1 + c, u.2)
  invFun u := (u.1 - c, u.2)
  left_inv u := by ext <;> simp
  right_inv u := by ext <;> simp
  map_rel_iff' := by
    rintro ⟨x, b₁⟩ ⟨y, b₂⟩
    cases b₁ <;> cases b₂ <;> simp [heawoodGraph_adj, add_sub_add_right_eq_sub]

/-- Multiplier-$2$ automorphism `(x, b) ↦ (2 * x, b)` of `heawoodGraph`. -/
def heawoodDouble : heawoodGraph ≃g heawoodGraph where
  toFun u := (2 * u.1, u.2)
  invFun u := (4 * u.1, u.2)
  left_inv := by
    have h8 : ∀ x : ZMod 7, 4 * (2 * x) = x := by decide
    rintro ⟨x, b⟩; exact Prod.ext (h8 x) rfl
  right_inv := by
    have h8 : ∀ x : ZMod 7, 2 * (4 * x) = x := by decide
    rintro ⟨x, b⟩; exact Prod.ext (h8 x) rfl
  map_rel_iff' := by
    have hmul : ∀ d : ZMod 7,
        (2 * d = 1 ∨ 2 * d = 2 ∨ 2 * d = 4) ↔ (d = 1 ∨ d = 2 ∨ d = 4) := by decide
    rintro ⟨x, b₁⟩ ⟨y, b₂⟩
    cases b₁ <;> cases b₂
    · simp [heawoodGraph_adj]
    · change (2 * y - 2 * x = 1 ∨ 2 * y - 2 * x = 2 ∨ 2 * y - 2 * x = 4) ↔
        (y - x = 1 ∨ y - x = 2 ∨ y - x = 4)
      rw [show 2 * y - 2 * x = 2 * (y - x) by ring]; exact hmul (y - x)
    · change (2 * x - 2 * y = 1 ∨ 2 * x - 2 * y = 2 ∨ 2 * x - 2 * y = 4) ↔
        (x - y = 1 ∨ x - y = 2 ∨ x - y = 4)
      rw [show 2 * x - 2 * y = 2 * (x - y) by ring]; exact hmul (x - y)
    · simp [heawoodGraph_adj]

/-- `heawoodGraph` is $3$-regular. -/
theorem isRegularOfDegree_heawoodGraph : heawoodGraph.IsRegularOfDegree 3 :=
  fun v ↦ by revert v; decide

/-- `heawoodGraph` has minimum degree at least `3`. -/
theorem three_le_minDegree_heawoodGraph : 3 ≤ heawoodGraph.minDegree :=
  three_le_minDegree_iff.mpr fun v ↦ (isRegularOfDegree_heawoodGraph v).ge

/-- `heawoodGraph` is $\{C_3, C_4\}$-free. -/
theorem isC3C4Free_heawoodGraph : IsC3C4Free heawoodGraph :=
  isC3C4Free_of_card_inter (by decide) (by decide)

/-- `heawoodGraph` is connected. -/
theorem connected_heawoodGraph : heawoodGraph.Connected := by
  have hfalse : ∀ a : ZMod 7, heawoodGraph.Reachable (0, false) (a, false) := by
    intro a
    by_cases ha : a = 0
    · subst ha; exact .refl _
    · obtain ⟨w, hw0, hwa⟩ :=
        exists_common_neighbor_heawoodGraph (fun h ↦ ha (Prod.mk.inj h).1.symm) rfl
      exact hw0.reachable.trans hwa.symm.reachable
  have h0 : ∀ u : ZMod 7 × Bool, heawoodGraph.Reachable (0, false) u := by
    rintro ⟨x, b⟩; cases b
    · exact hfalse x
    · exact (hfalse (x - 1)).trans (Adj.reachable (by simp [heawoodGraph_adj]))
  rw [connected_iff]; exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v), ⟨(0, false)⟩⟩

/-- `heawoodGraph` contains no induced copy of `pathGraph 8`. -/
theorem not_pathGraph_eight_isIndContained_heawoodGraph : ¬ (pathGraph 8 ⊴ heawoodGraph) := by
  intro hP
  obtain ⟨u, hu⟩ := exists_isInducedPathSeq_iff_isIndContained.mpr hP
  have hstep : ∀ i : Fin 7, (u ⟨i.1, by omega⟩).2 ≠ (u ⟨i.1 + 1, by omega⟩).2 :=
    fun i ↦ heawoodGraph_snd_ne_of_adj (hu.adj_succ (by omega : i.1 + 1 < 8))
  have h01 := hstep 0; have h12 := hstep 1; have h23 := hstep 2
  have h34 := hstep 3; have h45 := hstep 4; have h56 := hstep 5
  have hpart02 : (u 0).2 = (u 2).2 := by
    cases h0 : (u 0).2 <;> cases h1 : (u 1).2 <;> cases h2 : (u 2).2 <;> simp_all
  have hpart24 : (u 2).2 = (u 4).2 := by
    cases h2 : (u 2).2 <;> cases h3 : (u 3).2 <;> cases h4 : (u 4).2 <;> simp_all
  have hpart46 : (u 4).2 = (u 6).2 := by
    cases h4 : (u 4).2 <;> cases h5 : (u 5).2 <;> cases h6 : (u 6).2 <;> simp_all
  obtain ⟨w₁, hw₁0, hw₁6⟩ := exists_common_neighbor_heawoodGraph
    (hu.injective.ne (by decide : (0 : Fin 8) ≠ 6)) (hpart02.trans (hpart24.trans hpart46))
  obtain ⟨w₂, hw₂2, hw₂6⟩ := exists_common_neighbor_heawoodGraph
    (hu.injective.ne (by decide : (2 : Fin 8) ≠ 6)) (hpart24.trans hpart46)
  have hw₁_ne5 : w₁ ≠ u 5 := fun h ↦
    hu.not_adj_of_add_two_le (i := 0) (j := 5) (by decide) (h ▸ hw₁0)
  have hw₁_ne7 : w₁ ≠ u 7 := fun h ↦
    hu.not_adj_of_add_two_le (i := 0) (j := 7) (by decide) (h ▸ hw₁0)
  have hw₂_ne5 : w₂ ≠ u 5 := fun h ↦
    hu.not_adj_of_add_two_le (i := 2) (j := 5) (by decide) (h ▸ hw₂2)
  have hw₂_ne7 : w₂ ≠ u 7 := fun h ↦
    hu.not_adj_of_add_two_le (i := 2) (j := 7) (by decide) (h ▸ hw₂2)
  have hw₁₂ : w₁ ≠ w₂ := by
    intro heq
    have hcommon : w₁ = u 1 := isC3C4Free_heawoodGraph.eq_of_common_neighbors
      (hu.injective.ne (by decide : (0 : Fin 8) ≠ 2)) hw₁0 (hu.adj_succ (i := 0) (by decide))
      (heq ▸ hw₂2) (hu.adj_succ (i := 1) (by decide)).symm
    exact hu.not_adj_of_add_two_le (i := 1) (j := 6) (by decide) (hcommon ▸ hw₁6.symm)
  have h57 : u 5 ≠ u 7 := hu.injective.ne (by decide)
  let T : Finset (ZMod 7 × Bool) := {u 5, u 7, w₁, w₂}
  have hT_sub : T ⊆ heawoodGraph.neighborFinset (u 6) := by
    intro z hz
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rw [heawoodGraph.mem_neighborFinset]
    rcases hz with rfl | rfl | rfl | rfl
    · exact (hu.adj_succ (i := 5) (by decide)).symm
    · exact hu.adj_succ (i := 6) (by decide)
    · exact hw₁6
    · exact hw₂6
  have hT_card : T.card = 4 := by
    simp [T, h57, hw₁_ne5.symm, hw₂_ne5.symm, hw₁_ne7.symm, hw₂_ne7.symm, hw₁₂]
  have hle := Finset.card_le_card hT_sub
  rw [hT_card, heawoodGraph.card_neighborFinset_eq_degree,
    isRegularOfDegree_heawoodGraph (u 6)] at hle
  omega

/-- `heawoodGraph` belongs to $\tilde{\mathcal{G}}_3(\{C_3, C_4, P_8\})$. -/
theorem isInG3Tilde_heawoodGraph_pathGraph_eight :
    IsInG3Tilde heawoodGraph (pathGraph 8) :=
  isInG3Tilde_iff_minDegree.mpr ⟨connected_heawoodGraph, isC3C4Free_heawoodGraph,
    not_pathGraph_eight_isIndContained_heawoodGraph, three_le_minDegree_heawoodGraph⟩

/-- `heawoodGraph` is bipartite, hence $2$-colorable. -/
theorem colorable_two_heawoodGraph : heawoodGraph.Colorable 2 :=
  ⟨Coloring.mk (fun u ↦ if u.2 then (1 : Fin 2) else 0) fun {u v} hadj ↦ by
    have hne := heawoodGraph_snd_ne_of_adj hadj
    rcases u with ⟨_, b₁⟩; rcases v with ⟨_, b₂⟩
    cases b₁ <;> cases b₂ <;> dsimp at hne ⊢ <;> first | contradiction | decide⟩

/-- `heawoodGraph` is $3$-colorable. -/
theorem colorable_three_heawoodGraph : heawoodGraph.Colorable 3 :=
  colorable_two_heawoodGraph.mono (by decide)

/-- The chromatic number of `heawoodGraph` is at most `3`. -/
theorem chromaticNumber_heawoodGraph_le_three : heawoodGraph.chromaticNumber ≤ 3 :=
  colorable_three_heawoodGraph.chromaticNumber_le

/-- Recognition criterion for `heawoodGraph` from an induced 6-cycle `v : Fin 6 → V`, six
external neighbors `a : Fin 6 → V` with antipodal edges `a i — a (i + 3)`, and the two distance-2
hubs `z₀, z₁` in a connected graph `G`. -/
theorem nonempty_iso_heawoodGraph_of_sixCycle {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (v a : Fin 6 → V) (z₀ z₁ : V)
    (hv_inj : Function.Injective v) (ha_inj : Function.Injective a)
    (hva : ∀ i j : Fin 6, v i ≠ a j)
    (hvz₀ : ∀ i : Fin 6, v i ≠ z₀) (hvz₁ : ∀ i : Fin 6, v i ≠ z₁)
    (haz₀ : ∀ i : Fin 6, a i ≠ z₀) (haz₁ : ∀ i : Fin 6, a i ≠ z₁)
    (hz : z₀ ≠ z₁)
    (hNv : ∀ i : Fin 6, G.neighborSet (v i) = {v (i - 1), v (i + 1), a i})
    (hNa : ∀ i : Fin 6,
      G.neighborSet (a i) = {v i, a (i + 3), if i.1 % 2 = 0 then z₀ else z₁})
    (hNz₀ : G.neighborSet z₀ = {a 0, a 2, a 4})
    (hNz₁ : G.neighborSet z₁ = {a 1, a 3, a 5}) :
    Nonempty (G ≃g heawoodGraph) := by
  let fF : Fin 7 → V := ![z₀, v 2, v 4, a 1, v 0, a 5, a 3]
  let fT : Fin 7 → V := ![z₁, a 0, a 2, v 3, a 4, v 1, v 5]
  let f : ZMod 7 × Bool → V := fun ⟨x, b⟩ ↦
    if b then fT ⟨x.val, x.val_lt⟩ else fF ⟨x.val, x.val_lt⟩
  have hv_ne : ∀ {i j : Fin 6}, i ≠ j → v i ≠ v j := fun h ↦ hv_inj.ne h
  have ha_ne : ∀ {i j : Fin 6}, i ≠ j → a i ≠ a j := fun h ↦ ha_inj.ne h
  have hzmod7 : ∀ x : ZMod 7,
      x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by decide
  have hinj : Function.Injective f := by
    rintro ⟨x, b₁⟩ ⟨y, b₂⟩ hxy
    rcases hzmod7 x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hzmod7 y with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases b₁ <;> cases b₂
    all_goals
      dsimp [f, fF, fT, ZMod.val] at hxy
      first
      | rfl
      | exact False.elim (hz hxy) | exact False.elim (hz hxy.symm)
      | exact False.elim (hvz₀ _ hxy) | exact False.elim (hvz₀ _ hxy.symm)
      | exact False.elim (hvz₁ _ hxy) | exact False.elim (hvz₁ _ hxy.symm)
      | exact False.elim (haz₀ _ hxy) | exact False.elim (haz₀ _ hxy.symm)
      | exact False.elim (haz₁ _ hxy) | exact False.elim (haz₁ _ hxy.symm)
      | exact False.elim (hva _ _ hxy) | exact False.elim (hva _ _ hxy.symm)
      | exact False.elim (hv_ne (by decide) hxy)
      | exact False.elim (ha_ne (by decide) hxy)
  have hNv0 : G.neighborSet (v 0) = {v 5, v 1, a 0} := hNv 0
  have hNv1 : G.neighborSet (v 1) = {v 0, v 2, a 1} := hNv 1
  have hNv2 : G.neighborSet (v 2) = {v 1, v 3, a 2} := hNv 2
  have hNv3 : G.neighborSet (v 3) = {v 2, v 4, a 3} := hNv 3
  have hNv4 : G.neighborSet (v 4) = {v 3, v 5, a 4} := hNv 4
  have hNv5 : G.neighborSet (v 5) = {v 4, v 0, a 5} := hNv 5
  have hNa0 : G.neighborSet (a 0) = {v 0, a 3, z₀} := hNa 0
  have hNa1 : G.neighborSet (a 1) = {v 1, a 4, z₁} := hNa 1
  have hNa2 : G.neighborSet (a 2) = {v 2, a 5, z₀} := hNa 2
  have hNa3 : G.neighborSet (a 3) = {v 3, a 0, z₁} := hNa 3
  have hNa4 : G.neighborSet (a 4) = {v 4, a 1, z₀} := hNa 4
  have hNa5 : G.neighborSet (a 5) = {v 5, a 2, z₁} := hNa 5
  refine nonempty_iso_of_injective_of_neighborSet_eq hconn hinj ?_
  rintro ⟨x, b⟩; cases b
  · rw [heawoodGraph_neighborSet_false]; simp only [Set.image_insert_eq, Set.image_singleton]
    rcases hzmod7 x with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change G.neighborSet z₀ = {a 0, a 2, a 4}; exact hNz₀
    · change G.neighborSet (v 2) = {a 2, v 3, v 1}
      rw [hNv2]; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · change G.neighborSet (v 4) = {v 3, a 4, v 5}
      rw [hNv4]; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · change G.neighborSet (a 1) = {a 4, v 1, z₁}
      rw [hNa1]; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · change G.neighborSet (v 0) = {v 1, v 5, a 0}
      rw [hNv0]; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · change G.neighborSet (a 5) = {v 5, z₁, a 2}
      rw [hNa5]; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · change G.neighborSet (a 3) = {z₁, a 0, v 3}
      rw [hNa3]; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · rw [heawoodGraph_neighborSet_true]; simp only [Set.image_insert_eq, Set.image_singleton]
    rcases hzmod7 x with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change G.neighborSet z₁ = {a 3, a 5, a 1}
      rw [hNz₁]; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · change G.neighborSet (a 0) = {z₀, a 3, v 0}
      rw [hNa0]; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · change G.neighborSet (a 2) = {v 2, z₀, a 5}
      rw [hNa2]; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · change G.neighborSet (v 3) = {v 4, v 2, a 3}
      rw [hNv3]; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · change G.neighborSet (a 4) = {a 1, v 4, z₀}
      rw [hNa4]; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · change G.neighborSet (v 1) = {v 0, a 1, v 2}
      rw [hNv1]; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · change G.neighborSet (v 5) = {a 5, v 0, v 4}
      rw [hNv5]; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

end Heawood

/-! ### The contracted Heawood graph (`heawoodContracted`) -/

section HeawoodContracted

/-- Canonical reference edge `s((0, false), (1, true))` of `heawoodGraph`. -/
def heawoodBaseEdge : Sym2 (ZMod 7 × Bool) := s((0, false), (1, true))

/-- `(0, false)` and `(1, true)` are adjacent in `heawoodGraph`. -/
theorem adj_heawoodBaseEdge : heawoodGraph.Adj (0, false) (1, true) := by decide

/-- `heawoodBaseEdge` is an edge of `heawoodGraph`. -/
theorem heawoodBaseEdge_mem_edgeSet : heawoodBaseEdge ∈ heawoodGraph.edgeSet :=
  heawoodGraph.mem_edgeSet.mpr adj_heawoodBaseEdge

/-- The $13$-vertex graph obtained from `heawoodGraph` by contracting one edge, defined directly on
`SimpleGraph.contractEdge`. -/
abbrev heawoodContracted : SimpleGraph (Quotient (edgeSetoid heawoodBaseEdge)) :=
  heawoodGraph.contractEdge heawoodBaseEdge

/-- Computable `DecidableEq` instance on the vertex quotient of `heawoodContracted`. -/
scoped instance instDecidableEqQuotientHeawoodBaseEdge :
    DecidableEq (Quotient (edgeSetoid heawoodBaseEdge)) :=
  @Quotient.decidableEq _ (edgeSetoid heawoodBaseEdge) fun x y ↦
    decidable_of_iff (x = y ∨ s(x, y) = heawoodBaseEdge) edgeSetoid_rel_iff.symm

/-- Computable `Fintype` instance on the vertex quotient of `heawoodContracted`. -/
scoped instance instFintypeQuotientHeawoodBaseEdge :
    Fintype (Quotient (edgeSetoid heawoodBaseEdge)) :=
  Fintype.ofSurjective (contractProj heawoodBaseEdge) Quotient.exists_rep

/-- Computable `DecidableRel` instance on `heawoodContracted.Adj`. -/
scoped instance instDecidableRelHeawoodContractedAdj : DecidableRel heawoodContracted.Adj :=
  fun c₁ c₂ ↦ decidable_of_iff
    (c₁ ≠ c₂ ∧ ∃ x y : ZMod 7 × Bool,
      heawoodGraph.Adj x y ∧ contractProj heawoodBaseEdge x = c₁ ∧
        contractProj heawoodBaseEdge y = c₂)
    contractEdge_adj_iff.symm

private def heawoodContractedRaw : Fin 13 → ZMod 7 × Bool :=
  ![(0, false), (2, true), (1, false), (3, true), (6, false),
    (4, false), (4, true), (5, false), (5, true), (2, false),
    (0, true), (6, true), (3, false)]

private def heawoodContractedIdx : ZMod 7 × Bool → Fin 13 := fun ⟨x, b⟩ ↦
  if b then (![10, 0, 1, 3, 6, 8, 11] : Fin 7 → Fin 13) ⟨x.val, x.val_lt⟩
  else (![0, 2, 9, 12, 5, 7, 4] : Fin 7 → Fin 13) ⟨x.val, x.val_lt⟩

private def heawoodContractedFinEquiv :
    Fin 13 ≃ Quotient (edgeSetoid heawoodBaseEdge) where
  toFun i := contractProj heawoodBaseEdge (heawoodContractedRaw i)
  invFun := Quotient.lift heawoodContractedIdx fun x y hxy ↦ by
    rcases hxy with rfl | hpair
    · rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  left_inv i := by fin_cases i <;> decide
  right_inv c := by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep c
    change contractProj heawoodBaseEdge
      (heawoodContractedRaw (heawoodContractedIdx p)) = contractProj heawoodBaseEdge p
    rw [contractProj_eq_iff]
    have hcheck : ∀ q : ZMod 7 × Bool,
        heawoodContractedRaw (heawoodContractedIdx q) = q ∨
          s(heawoodContractedRaw (heawoodContractedIdx q), q) = heawoodBaseEdge := by decide
    exact hcheck p

private def heawoodContractedFinAdj (i j : Fin 13) : Bool :=
  if i == j then false
  else if i == 0 then
    decide (heawoodGraph.Adj (heawoodContractedRaw j) (0, false) ∨
      heawoodGraph.Adj (heawoodContractedRaw j) (1, true))
  else if j == 0 then
    decide (heawoodGraph.Adj (heawoodContractedRaw i) (0, false) ∨
      heawoodGraph.Adj (heawoodContractedRaw i) (1, true))
  else
    decide (heawoodGraph.Adj (heawoodContractedRaw i) (heawoodContractedRaw j))

private def heawoodContractedFin : SimpleGraph (Fin 13) where
  Adj i j := heawoodContractedFinAdj i j = true
  symm.symm i j := by fin_cases i <;> fin_cases j <;> decide
  loopless.irrefl i := by fin_cases i <;> decide

private instance instDecidableRelHeawoodContractedFinAdj :
    DecidableRel heawoodContractedFin.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (heawoodContractedFinAdj i j = true))

private def heawoodContractedIsoFin : heawoodContracted ≃g heawoodContractedFin where
  toEquiv := heawoodContractedFinEquiv.symm
  map_rel_iff' := by
    intro c₁ c₂
    obtain ⟨i, rfl⟩ := heawoodContractedFinEquiv.surjective c₁
    obtain ⟨j, rfl⟩ := heawoodContractedFinEquiv.surjective c₂
    simp only [Equiv.symm_apply_apply]
    have hraw_ne : ∀ {k : Fin 13}, k ≠ 0 →
        heawoodContractedRaw k ≠ (0, false) ∧ heawoodContractedRaw k ≠ (1, true) := by
      have hall : ∀ k : Fin 13, k ≠ 0 →
          heawoodContractedRaw k ≠ (0, false) ∧ heawoodContractedRaw k ≠ (1, true) := by decide
      exact fun {k} hk ↦ hall k hk
    by_cases hij : i = j
    · subst hij
      exact iff_of_false (by fin_cases i <;> decide) (heawoodContracted.loopless.irrefl _)
    · by_cases hi0 : i = 0
      · subst hi0
        have hj0 : j ≠ 0 := Ne.symm hij
        change (heawoodContractedFinAdj 0 j = true) ↔
          (heawoodGraph.contractEdge s((0, false), (1, true))).Adj
            (contractProj s((0, false), (1, true)) (0, false))
            (contractProj s((0, false), (1, true)) (heawoodContractedRaw j))
        rw [adj_comm, contractEdge_adj_base_iff adj_heawoodBaseEdge (hraw_ne hj0)]
        simp [heawoodContractedFinAdj, hij]
      · by_cases hj0 : j = 0
        · subst hj0
          change (heawoodContractedFinAdj i 0 = true) ↔
            (heawoodGraph.contractEdge s((0, false), (1, true))).Adj
              (contractProj s((0, false), (1, true)) (heawoodContractedRaw i))
              (contractProj s((0, false), (1, true)) (0, false))
          rw [contractEdge_adj_base_iff adj_heawoodBaseEdge (hraw_ne hi0)]
          simp [heawoodContractedFinAdj, hij]
        · change (heawoodContractedFinAdj i j = true) ↔
            (heawoodGraph.contractEdge s((0, false), (1, true))).Adj
              (contractProj s((0, false), (1, true)) (heawoodContractedRaw i))
              (contractProj s((0, false), (1, true)) (heawoodContractedRaw j))
          rw [contractEdge_adj_of_ne adj_heawoodBaseEdge (hraw_ne hi0) (hraw_ne hj0)]
          simp [heawoodContractedFinAdj, hij, hi0, hj0]

/-- Edge-transitivity of `heawoodGraph`: every edge `e ∈ heawoodGraph.edgeSet` is mapped to
`heawoodBaseEdge` by an explicit automorphism of `heawoodGraph`. -/
theorem exists_aut_heawoodGraph_map_edge {e : Sym2 (ZMod 7 × Bool)}
    (he : e ∈ heawoodGraph.edgeSet) :
    ∃ φ : heawoodGraph ≃g heawoodGraph, Sym2.map φ e = heawoodBaseEdge := by
  induction e with | h u v =>
    have hadj : heawoodGraph.Adj u v := heawoodGraph.mem_edgeSet.mp he
    have hbp : ∃ x y : ZMod 7, s(u, v) = s((x, false), (y, true)) ∧
        heawoodGraph.Adj (x, false) (y, true) := by
      rcases u with ⟨x, b₁⟩; rcases v with ⟨y, b₂⟩
      cases b₁ <;> cases b₂
      · exact False.elim hadj
      · exact ⟨x, y, rfl, hadj⟩
      · exact ⟨y, x, Sym2.eq_swap, hadj.symm⟩
      · exact False.elim hadj
    obtain ⟨x, y, heq, hxy⟩ := hbp; rw [heq]
    let τ := heawoodShift (-x)
    have hτx : τ (x, false) = (0, false) := by simp [τ, heawoodShift]
    have hτy : τ (y, true) = (y - x, true) := by simp [τ, heawoodShift, sub_eq_add_neg]
    rcases (heawoodGraph_adj _ _).mp hxy with hd | hd | hd
    · refine ⟨τ, ?_⟩; rw [Sym2.map_mk, hτx, hτy, hd]; rfl
    · refine ⟨heawoodDouble.symm.comp τ, ?_⟩
      rw [Sym2.map_mk]
      change s(heawoodDouble.symm (τ (x, false)), heawoodDouble.symm (τ (y, true))) = _
      rw [hτx, hτy, hd]; decide
    · refine ⟨heawoodDouble.comp τ, ?_⟩
      rw [Sym2.map_mk]
      change s(heawoodDouble (τ (x, false)), heawoodDouble (τ (y, true))) = _
      rw [hτx, hτy, hd]; decide

/-- Contracting any edge `e ∈ heawoodGraph.edgeSet` yields a graph isomorphic to
`heawoodContracted`. -/
theorem nonempty_iso_heawoodContracted_of_mem_edgeSet {e : Sym2 (ZMod 7 × Bool)}
    (he : e ∈ heawoodGraph.edgeSet) :
    Nonempty (heawoodGraph.contractEdge e ≃g heawoodContracted) := by
  obtain ⟨φ, hφ⟩ := exists_aut_heawoodGraph_map_edge he
  exact ⟨contractEdgeIsoOfIso φ hφ⟩

/-- `heawoodContracted` is connected. -/
theorem connected_heawoodContracted : heawoodContracted.Connected :=
  (Adj.connected_contractEdge_iff adj_heawoodBaseEdge).mpr connected_heawoodGraph

/-- `heawoodContracted` is $\{C_3, C_4\}$-free. -/
theorem isC3C4Free_heawoodContracted : IsC3C4Free heawoodContracted :=
  (isC3C4Free_iff_of_iso heawoodContractedIsoFin).mpr
    (isC3C4Free_of_card_inter (by decide) (by decide))

/-- `heawoodContracted` has minimum degree at least `3`. -/
theorem three_le_minDegree_heawoodContracted : 3 ≤ heawoodContracted.minDegree := by
  have : Nonempty (Quotient (edgeSetoid heawoodBaseEdge)) := ⟨heawoodContractedFinEquiv 0⟩
  rw [three_le_minDegree_iff_ncard_neighborSet]
  have hfin : ∀ i : Fin 13, 3 ≤ heawoodContractedFin.degree i := by decide
  intro c
  have hdeg := hfin (heawoodContractedIsoFin c)
  rw [← heawoodContractedFin.ncard_neighborSet] at hdeg
  refine hdeg.trans_eq ?_
  rw [← Set.ncard_image_of_injective _ heawoodContractedIsoFin.symm.injective]
  congr 1; ext d; simp only [Set.mem_image, mem_neighborSet]
  refine ⟨fun ⟨k, hk, hkd⟩ ↦ ?_,
    fun hd ↦ ⟨heawoodContractedIsoFin d, heawoodContractedIsoFin.map_rel_iff.mpr hd, by simp⟩⟩
  have hk' : heawoodContractedFin.Adj (heawoodContractedIsoFin c)
      (heawoodContractedIsoFin (heawoodContractedIsoFin.symm k)) := by simpa using hk
  exact hkd ▸ heawoodContractedIsoFin.map_rel_iff.mp hk'

/-- `heawoodContracted` contains no induced copy of `pathGraph 8`. -/
theorem not_pathGraph_eight_isIndContained_heawoodContracted :
    ¬ (pathGraph 8 ⊴ heawoodContracted) :=
  fun hP ↦ not_pathGraph_eight_isIndContained_heawoodGraph
    (Adj.isIndContained_pathGraph_of_contractEdge adj_heawoodBaseEdge hP)

/-- `heawoodContracted` belongs to $\tilde{\mathcal{G}}_3(\{C_3, C_4, P_8\})$. -/
theorem isInG3Tilde_heawoodContracted_pathGraph_eight :
    IsInG3Tilde heawoodContracted (pathGraph 8) :=
  isInG3Tilde_iff_minDegree.mpr ⟨connected_heawoodContracted, isC3C4Free_heawoodContracted,
    not_pathGraph_eight_isIndContained_heawoodContracted, three_le_minDegree_heawoodContracted⟩

/-- For every edge `e ∈ heawoodGraph.edgeSet`, `heawoodGraph.contractEdge e` belongs to
$\tilde{\mathcal{G}}_3(\{C_3, C_4, P_8\})$. -/
theorem isInG3Tilde_contractEdge_heawoodGraph_of_mem_edgeSet {e : Sym2 (ZMod 7 × Bool)}
    (he : e ∈ heawoodGraph.edgeSet) :
    IsInG3Tilde (heawoodGraph.contractEdge e) (pathGraph 8) := by
  obtain ⟨iso⟩ := nonempty_iso_heawoodContracted_of_mem_edgeSet he
  exact (isInG3Tilde_iff_of_iso iso).mpr isInG3Tilde_heawoodContracted_pathGraph_eight

/-- `heawoodContracted` is $3$-colorable. -/
theorem colorable_three_heawoodContracted : heawoodContracted.Colorable 3 := by
  have hfin : heawoodContractedFin.Colorable 3 :=
    ⟨Coloring.mk (![2, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0] : Fin 13 → Fin 3) (by decide)⟩
  exact hfin.of_hom heawoodContractedIsoFin.toHom

/-- The chromatic number of `heawoodContracted` is at most `3`. -/
theorem chromaticNumber_heawoodContracted_le_three : heawoodContracted.chromaticNumber ≤ 3 :=
  colorable_three_heawoodContracted.chromaticNumber_le

/-- For every edge `e ∈ heawoodGraph.edgeSet`, `heawoodGraph.contractEdge e` has chromatic number
at most `3`. -/
theorem chromaticNumber_contractEdge_heawoodGraph_le_three {e : Sym2 (ZMod 7 × Bool)}
    (he : e ∈ heawoodGraph.edgeSet) :
    (heawoodGraph.contractEdge e).chromaticNumber ≤ 3 := by
  obtain ⟨iso⟩ := nonempty_iso_heawoodContracted_of_mem_edgeSet he
  exact (chromaticNumber_mono_of_hom iso.toHom).trans chromaticNumber_heawoodContracted_le_three

/-- Recognition criterion for `heawoodContracted` from the 13-vertex configuration `u : Fin 13 → V`
(`u 0..u 4` forming a 5-cycle, `u 5, u 6 ∈ A 0`, `u 7..u 10 ∈ A 1..A 4`, and `u 11, u 12 ∈ D`) in
a connected graph `G`. -/
theorem nonempty_iso_heawoodContracted_of_fiveCycle {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (u : Fin 13 → V) (hu_inj : Function.Injective u)
    (hN : ∀ i : Fin 13, G.neighborSet (u i) =
      match i with
      | 0 => {u 4, u 1, u 5, u 6} | 1 => {u 0, u 2, u 7} | 2 => {u 1, u 3, u 8}
      | 3 => {u 2, u 4, u 9} | 4 => {u 3, u 0, u 10} | 5 => {u 0, u 11, u 8}
      | 6 => {u 0, u 9, u 12} | 7 => {u 1, u 11, u 10} | 8 => {u 2, u 5, u 12}
      | 9 => {u 3, u 11, u 6} | 10 => {u 4, u 7, u 12} | 11 => {u 5, u 7, u 9}
      | 12 => {u 10, u 6, u 8}) :
    Nonempty (G ≃g heawoodContracted) := by
  have hfin_iso : Nonempty (G ≃g heawoodContractedFin) := by
    refine nonempty_iso_of_injective_of_neighborSet_eq hconn hu_inj fun i ↦ ?_
    rw [hN i]
    have hfinset : ∀ k : Fin 13, heawoodContractedFin.neighborSet k =
        match k with
        | 0 => {4, 1, 5, 6} | 1 => {0, 2, 7} | 2 => {1, 3, 8}
        | 3 => {2, 4, 9} | 4 => {3, 0, 10} | 5 => {0, 11, 8}
        | 6 => {0, 9, 12} | 7 => {1, 11, 10} | 8 => {2, 5, 12}
        | 9 => {3, 11, 6} | 10 => {4, 7, 12} | 11 => {5, 7, 9}
        | 12 => {10, 6, 8} := by
      intro k; ext j; fin_cases k <;> fin_cases j <;> decide
    rw [hfinset i]; fin_cases i <;> simp [Set.image_insert_eq]
  obtain ⟨e⟩ := hfin_iso
  exact ⟨heawoodContractedIsoFin.symm.comp e⟩

end HeawoodContracted

end Papers.arxiv_2404_10996
