module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierrette Cassou-Noguès, Daniel Daigle,
   "Decorated trees", arXiv:2409.11559v1, https://arxiv.org/abs/2409.11559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11559.Basic

import Mathlib.Tactic.FinCases

/-!
# Decorated Trees: Concrete Benchmark Trees

This module formalizes concrete non-degenerate decorated, rooted, and two-arrow benchmark trees
and verifies their invariants under standard Lean axioms, following Cassou-Noguès and Daigle
(`arXiv:2409.11559v3`).

## Main declarations

* `Papers.arxiv_2409_11559.exampleTree13`: the four-cell decorated tree benchmark.
* `Papers.arxiv_2409_11559.exampleRootedTree`: a non-degenerate rooted decorated tree benchmark.
* `Papers.arxiv_2409_11559.twoArrowTree`: the zero-vertex two-arrow decorated tree benchmark and
  explicit formulas for $x_{v,\alpha}$, $N_v$, $M$, $F(\alpha)$, $F$, and parity $2 \mid M + F$.

## Source correspondence

* Four-cell decorated tree example — `exampleTree13`, `exampleTree13_valency_v`,
  `exampleTree13_bigQ_uv_v`, `exampleTree13_bigQ_va0_v`
* Two-arrow zero-vertex trees — `twoArrowTree`, `twoArrowTree_M_eq`, `twoArrowTree_F_eq`,
  `twoArrowTree_even_M_add_F`
* Non-degenerate rooted decorated tree benchmark — `exampleRootedTree`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11559

/-! ### Four-cell and rooted decorated tree benchmarks -/

/-- Underlying graph of the four-cell decorated tree benchmark: vertices `0` (`u`) and `1` (`v`),
arrows `0` ($\alpha_1$) and `1` ($\alpha_2$), with edges `{u, v}`, `{v, α₁}`, and `{v, α₂}`. -/
@[expose] def exampleTree13Graph : SimpleGraph (Fin 2 ⊕ Fin 2) :=
  SimpleGraph.fromRel fun x y ↦
    (x = .inl 0 ∧ y = .inl 1) ∨
    (x = .inl 1 ∧ y = .inr 0) ∨
    (x = .inl 1 ∧ y = .inr 1)

theorem exampleTree13Graph_adj_iff (x y : Fin 2 ⊕ Fin 2) :
    exampleTree13Graph.Adj x y ↔
      ((x = .inl 0 ∧ y = .inl 1) ∨ (x = .inl 1 ∧ y = .inl 0)) ∨
      ((x = .inl 1 ∧ y = .inr 0) ∨ (x = .inr 0 ∧ y = .inl 1)) ∨
      ((x = .inl 1 ∧ y = .inr 1) ∨ (x = .inr 1 ∧ y = .inl 1)) := by
  simp only [exampleTree13Graph, SimpleGraph.fromRel_adj, ne_eq]
  constructor
  · rintro ⟨_, (h | h | h) | (h | h | h)⟩ <;> tauto
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;> simp

/-- Every `0`-cell in `exampleTree13Graph` reaches `.inl 1`, and there is a unique
vertex-simple path between any two `0`-cells. -/
theorem exampleTree13Graph_is_tree :
    ∀ x y : Fin 2 ⊕ Fin 2, ∃! p : exampleTree13Graph.Walk x y, p.IsPath := by
  rw [existsUnique_isPath_iff_preconnected_and_isAcyclic]
  have h10 : exampleTree13Graph.Adj (.inl 0) (.inl 1) :=
    (exampleTree13Graph_adj_iff _ _).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))
  have h1a0 : exampleTree13Graph.Adj (.inl 1) (.inr 0) :=
    (exampleTree13Graph_adj_iff _ _).mpr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
  have h1a1 : exampleTree13Graph.Adj (.inl 1) (.inr 1) :=
    (exampleTree13Graph_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  refine ⟨fun x y ↦ ?_, fun v p hp ↦ ?_⟩
  · have hreach1 : ∀ z : Fin 2 ⊕ Fin 2, exampleTree13Graph.Reachable z (.inl 1) := by
      intro z; rcases z with i | j
      · fin_cases i
        · exact h10.reachable
        · exact SimpleGraph.Reachable.refl _
      · fin_cases j
        · exact h1a0.symm.reachable
        · exact h1a1.symm.reachable
    exact (hreach1 x).trans (hreach1 y).symm
  · have hlen : 3 ≤ p.length := hp.three_le_length
    have hnot_deg1 : ∀ z : Fin 2 ⊕ Fin 2, z ≠ .inl 1 →
        ∀ w₁ w₂, exampleTree13Graph.Adj z w₁ → exampleTree13Graph.Adj z w₂ → w₁ = w₂ := by
      intro z hz w₁ w₂ hw₁ hw₂
      have hw : ∀ x : Fin 2 ⊕ Fin 2, x ≠ .inl 1 → ∀ w, exampleTree13Graph.Adj x w →
          w = .inl 1 := by
        intro x hx w hxw; rcases x with i | j
        · fin_cases i
          · rcases w with a | b <;> [fin_cases a; fin_cases b] <;>
              (simp only [exampleTree13Graph_adj_iff, Fin.isValue] at hxw;
                first | contradiction | rfl)
          · exact (hx rfl).elim
        · rcases w with a | b <;> [fin_cases a; fin_cases b] <;>
            (simp only [exampleTree13Graph_adj_iff, Fin.isValue] at hxw; fin_cases j <;> simp_all)
      exact (hw z hz w₁ hw₁).trans (hw z hz w₂ hw₂).symm
    have hnodup := hp.support_nodup
    rcases p with _ | ⟨hadj₁, q₁⟩
    · simp at hlen
    · rcases q₁ with _ | ⟨hadj₂, q₂⟩
      · simp at hlen
      · rcases q₂ with _ | ⟨hadj₃, q₃⟩
        · simp at hlen
        · rename_i u₁ u₂ u₃
          have hu1_1 : u₁ = .inl 1 := by
            by_contra hne
            have heq : v = u₂ := hnot_deg1 u₁ hne v u₂ hadj₁.symm hadj₂
            have hnd : (u₁ :: u₂ :: q₃.support).Nodup := by
              simpa only [SimpleGraph.Walk.support_cons, List.tail_cons] using hnodup
            exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (heq ▸ q₃.end_mem_support)
          subst hu1_1
          have heq : (.inl 1 : Fin 2 ⊕ Fin 2) = u₃ :=
            hnot_deg1 u₂ hadj₂.symm.ne (.inl 1) u₃ hadj₂.symm hadj₃
          cases q₃ with
          | nil => exact hadj₁.ne heq.symm
          | @cons _ u₄ _ hadj₄ q₄ =>
            have hnd : (.inl 1 :: u₂ :: u₃ :: q₄.support).Nodup := by
              simpa only [SimpleGraph.Walk.support_cons, List.tail_cons] using hnodup
            exact (List.nodup_cons.mp hnd).1 (by simp [heq])

theorem exampleTree13Graph_arrow_valency_one (α : Fin 2) :
    Set.ncard (exampleTree13Graph.incidenceSet (.inr α)) = 1 := by
  have helper : ∀ (j : Fin 2), exampleTree13Graph.Adj (.inr j) (.inl 1) ∧
      ∀ w, exampleTree13Graph.Adj (.inr j) w → w = .inl 1 := by
    intro j; fin_cases j
    · refine ⟨(exampleTree13Graph_adj_iff _ _).mpr (Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))),
        fun w hw ↦ ?_⟩
      rcases w with i | k <;> [fin_cases i; fin_cases k] <;>
        (simp only [exampleTree13Graph_adj_iff, Fin.isValue] at hw; simp_all)
    · refine ⟨(exampleTree13Graph_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))),
        fun w hw ↦ ?_⟩
      rcases w with i | k <;> [fin_cases i; fin_cases k] <;>
        (simp only [exampleTree13Graph_adj_iff, Fin.isValue] at hw; simp_all)
  have hs : exampleTree13Graph.incidenceSet (.inr α) = {s(.inr α, .inl 1)} := by
    ext e
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨he, hmem⟩
      have hadj : exampleTree13Graph.Adj (.inr α) (Sym2.Mem.other hmem) :=
        exampleTree13Graph.mem_edgeSet.mp ((Sym2.other_spec hmem).symm ▸ he)
      rw [← Sym2.other_spec hmem, (helper α).2 _ hadj]
    · rintro rfl
      exact ⟨exampleTree13Graph.mem_edgeSet.mpr (helper α).1, Sym2.mem_mk_left _ _⟩
  change Set.ncard (exampleTree13Graph.incidenceSet (.inr α)) = 1
  rw [hs, Set.ncard_singleton]

/-- Arrow decoration for the four-cell benchmark tree `exampleTree13`. -/
@[expose] noncomputable def exampleTree13F (α : Fin 2) : ℤ :=
  if α = 0 then 1 else 0

/-- Adjacency decoration for the four-cell benchmark tree `exampleTree13`. -/
@[expose] noncomputable def exampleTree13D (x y : Fin 2 ⊕ Fin 2)
    (_ : exampleTree13Graph.Adj x y) : ℤ :=
  if x = .inl 0 ∧ y = .inl 1 then -2
  else if x = .inl 1 ∧ y = .inl 0 then 3
  else if x = .inl 1 ∧ y = .inr 1 then 2
  else 1

theorem exampleTree13D_arrow (α : Fin 2) (y : Fin 2 ⊕ Fin 2)
    (h : exampleTree13Graph.Adj (.inr α) y) :
    exampleTree13D (.inr α) y h = 1 := by
  fin_cases α <;> rcases y with i | j <;> simp [exampleTree13D]

/-- Coprimality criterion for adjacency decorations on `exampleTree13Graph`. -/
theorem coprime_of_Fin2_sum (d : ∀ x y, exampleTree13Graph.Adj x y → ℤ)
    (h0 : Int.gcd (d (.inl 1) (.inl 0)
        ((exampleTree13Graph_adj_iff _ _).mpr (Or.inl (Or.inr ⟨rfl, rfl⟩))))
      (d (.inl 1) (.inr 0)
        ((exampleTree13Graph_adj_iff _ _).mpr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))))) = 1)
    (h1 : Int.gcd (d (.inl 1) (.inl 0)
        ((exampleTree13Graph_adj_iff _ _).mpr (Or.inl (Or.inr ⟨rfl, rfl⟩))))
      (d (.inl 1) (.inr 1)
        ((exampleTree13Graph_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) = 1)
    (h2 : Int.gcd (d (.inl 1) (.inr 0)
        ((exampleTree13Graph_adj_iff _ _).mpr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))))
      (d (.inl 1) (.inr 1)
        ((exampleTree13Graph_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) = 1) :
    ∀ (v : Fin 2) (y z : Fin 2 ⊕ Fin 2) (hy : exampleTree13Graph.Adj (.inl v) y)
      (hz : exampleTree13Graph.Adj (.inl v) z), y ≠ z →
      Int.gcd (d (.inl v) y hy) (d (.inl v) z hz) = 1 := by
  intro v y z hy hz hne
  fin_cases v
  · have hy1 : y = .inl 1 := by
      rcases y with i | j <;> [fin_cases i; fin_cases j] <;>
        (simp only [exampleTree13Graph_adj_iff, Fin.isValue] at hy; first | contradiction | rfl)
    have hz1 : z = .inl 1 := by
      rcases z with i | j <;> [fin_cases i; fin_cases j] <;>
        (simp only [exampleTree13Graph_adj_iff, Fin.isValue] at hz; contradiction)
    exact (hne (hy1.trans hz1.symm)).elim
  · rcases y with i₁ | j₁ <;> rcases z with i₂ | j₂ <;>
      simp only [exampleTree13Graph_adj_iff, Fin.isValue] at hy hz
    · fin_cases i₁ <;> fin_cases i₂ <;> (simp only [Fin.isValue] at hy hz; contradiction)
    · have hi1 : i₁ = 0 := by fin_cases i₁ <;> [rfl; simp at hy]
      subst hi1; fin_cases j₂
      · exact h0
      · exact h1
    · have hi2 : i₂ = 0 := by fin_cases i₂ <;> [rfl; simp at hz]
      subst hi2; fin_cases j₁
      · rw [Int.gcd_comm]; exact h0
      · rw [Int.gcd_comm]; exact h1
    · fin_cases j₁ <;> fin_cases j₂ <;> first | exact (hne rfl).elim | exact h2 |
        (rw [Int.gcd_comm]; exact h2)

/-- Explicit four-cell decorated tree benchmark: vertices `{u, v}`, arrows `{α₁, α₂}`,
$f(\alpha_1) = 1$, $f(\alpha_2) = 0$, $q(\{u, v\}, u) = -2$, $q(\{u, v\}, v) = 3$, and
$q(\{v, \alpha_2\}, v) = 2$. -/
@[expose] noncomputable def exampleTree13 : DecoratedTree (Fin 2) (Fin 2) :=
  DecoratedTree.ofAdjDec exampleTree13Graph exampleTree13Graph_is_tree
    exampleTree13Graph_arrow_valency_one exampleTree13F exampleTree13D
    exampleTree13D_arrow
    (coprime_of_Fin2_sum exampleTree13D (by decide) (by decide) (by decide))

@[simp]
theorem exampleTree13_bigQ_uv_v :
    exampleTree13.adjBigQ (show exampleTree13.graph.Adj (.inl 1) (.inl 0) from
      (exampleTree13Graph_adj_iff (.inl 1) (.inl 0)).mpr (Or.inl (Or.inr ⟨rfl, rfl⟩))) = 2 := by
  classical
  let h0 : exampleTree13.graph.Adj (.inl 1) (.inr 0) :=
    (exampleTree13Graph_adj_iff _ _).mpr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
  let h1 : exampleTree13.graph.Adj (.inl 1) (.inr 1) :=
    (exampleTree13Graph_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  rw [DecoratedTree.adjBigQ_def]
  have hs : (Set.toFinite { z : { z : Fin 2 ⊕ Fin 2 // exampleTree13.graph.Adj (.inl 1) z } |
      z.1 ≠ .inl 0 }).toFinset =
      ({⟨.inr 0, h0⟩, ⟨.inr 1, h1⟩} :
        Finset { z : Fin 2 ⊕ Fin 2 // exampleTree13.graph.Adj (.inl 1) z }) := by
    ext ⟨z, hz⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
    rcases z with i | j
    · fin_cases i
      · simp
      · exfalso; exact hz.ne rfl
    · fin_cases j <;> simp [Subtype.mk.injEq]
  rw [hs, Finset.prod_pair (by intro heq; simp only [Subtype.mk.injEq, Sum.inr.injEq,
    Fin.zero_ne_one] at heq)]
  have h1_val : exampleTree13.adjDec h0 = 1 := by
    change (DecoratedTree.ofAdjDec exampleTree13Graph exampleTree13Graph_is_tree
      exampleTree13Graph_arrow_valency_one exampleTree13F exampleTree13D exampleTree13D_arrow
      (coprime_of_Fin2_sum exampleTree13D (by decide) (by decide) (by decide))).adjDec h0 = 1
    rw [DecoratedTree.ofAdjDec_adjDec]; simp [exampleTree13D]
  have h2_val : exampleTree13.adjDec h1 = 2 := by
    change (DecoratedTree.ofAdjDec exampleTree13Graph exampleTree13Graph_is_tree
      exampleTree13Graph_arrow_valency_one exampleTree13F exampleTree13D exampleTree13D_arrow
      (coprime_of_Fin2_sum exampleTree13D (by decide) (by decide) (by decide))).adjDec h1 = 2
    rw [DecoratedTree.ofAdjDec_adjDec]; simp [exampleTree13D]
  rw [h1_val, h2_val]
  rfl

/-- Adjacency decoration for the rooted benchmark tree `exampleRootedTree`. -/
@[expose] noncomputable def exampleRootedD (x y : Fin 2 ⊕ Fin 2)
    (_ : exampleTree13Graph.Adj x y) : ℤ :=
  if x = .inl 1 ∧ y = .inl 0 then 3 else if x = .inl 1 ∧ y = .inr 0 then 2 else 1

theorem exampleRootedD_arrow (α : Fin 2) (y : Fin 2 ⊕ Fin 2)
    (h : exampleTree13Graph.Adj (.inr α) y) : exampleRootedD (.inr α) y h = 1 := by
  fin_cases α <;> rcases y with i | j <;> simp [exampleRootedD]

/-- Concrete `DecoratedTree` underlying `exampleRootedTree`. -/
@[expose] noncomputable def exampleRootedBaseTree : DecoratedTree (Fin 2) (Fin 2) :=
  DecoratedTree.ofAdjDec exampleTree13Graph exampleTree13Graph_is_tree
    exampleTree13Graph_arrow_valency_one (fun _ ↦ 1) exampleRootedD
    exampleRootedD_arrow
    (coprime_of_Fin2_sum exampleRootedD (by decide) (by decide) (by decide))

private theorem exampleRootedBaseTree_adjDec {x y : Fin 2 ⊕ Fin 2}
    (h : exampleTree13Graph.Adj x y) : exampleRootedBaseTree.adjDec h = exampleRootedD x y h := by
  change (DecoratedTree.ofAdjDec exampleTree13Graph exampleTree13Graph_is_tree
    exampleTree13Graph_arrow_valency_one (fun _ ↦ 1) exampleRootedD exampleRootedD_arrow
    (coprime_of_Fin2_sum exampleRootedD (by decide) (by decide) (by decide))).adjDec h = _
  rw [DecoratedTree.ofAdjDec_adjDec]

/-- A non-degenerate rooted decorated tree `exampleRootedTree` with root `0`, vertex `1`, and two
nonzero arrows `α₀, α₁` decorated by `(1)`. -/
noncomputable def exampleRootedTree : RootedTree (Fin 2) (Fin 2) where
  tree := exampleRootedBaseTree
  root := 0
  is_root := by
    refine ⟨⟨fun e he hv₀ ↦ ?_, fun v hv e₁ e₂ he₁ he₂ hv₁ hv₂ hnot₁ hnot₂ hq₁ hq₂ ↦ ?_⟩,
      fun v hv e he hv₀ hnot ↦ ?_⟩
    · rw [DecoratedTree.incDec_eq_adjDec_other]
      have hadj : exampleTree13Graph.Adj (.inl 0) (Sym2.Mem.other hv₀) :=
        exampleTree13Graph.mem_edgeSet.mp ((Sym2.other_spec hv₀).symm ▸ he)
      change exampleRootedBaseTree.adjDec hadj = 1
      rw [exampleRootedBaseTree_adjDec]; simp [exampleRootedD]
    · have hv1 : v = 1 := by omega
      subst hv1
      have hadj01 : exampleRootedBaseTree.graph.Adj (.inl 0) (.inl 1) := by
        change exampleTree13Graph.Adj (.inl 0) (.inl 1)
        exact (exampleTree13Graph_adj_iff _ _).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))
      have hpath : exampleRootedBaseTree.uniquePath (.inl 0) (.inl 1) = .cons hadj01 .nil :=
        DecoratedTree.uniquePath_adj exampleRootedBaseTree hadj01
      rw [hpath, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.mem_singleton] at hnot₁ hnot₂
      have hother : ∀ (e : Sym2 (Fin 2 ⊕ Fin 2)) (he : e ∈ exampleRootedBaseTree.graph.edgeSet)
          (hv1 : Sum.inl 1 ∈ e) (hnot : e ≠ s(.inl 0, .inl 1))
          (hq : exampleRootedBaseTree.incDec he hv1 ≠ 1), Sym2.Mem.other hv1 = .inr 0 := by
        intro e he hv1 hnot hq
        rw [DecoratedTree.incDec_eq_adjDec_other] at hq
        have hadj' : exampleTree13Graph.Adj (.inl 1) (Sym2.Mem.other hv1) :=
          exampleTree13Graph.mem_edgeSet.mp ((Sym2.other_spec hv1).symm ▸ he)
        have hq' : exampleRootedD (.inl 1) (Sym2.Mem.other hv1) hadj' ≠ 1 := by
          change exampleRootedBaseTree.adjDec hadj' ≠ 1 at hq
          rwa [exampleRootedBaseTree_adjDec] at hq
        by_cases h0 : Sym2.Mem.other hv1 = .inl 0
        · exact (hnot (by rw [← Sym2.other_spec hv1, h0, Sym2.eq_swap])).elim
        · by_contra hnr0
          apply hq'; dsimp only [exampleRootedD]
          rw [ite_eq_right_iff.mpr (fun h ↦ (h0 h.2).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hnr0 h.2).elim)]
      rw [← Sym2.other_spec hv₁, ← Sym2.other_spec hv₂,
        hother e₁ he₁ hv₁ hnot₁ hq₁, hother e₂ he₂ hv₂ hnot₂ hq₂]
    · rw [DecoratedTree.incDec_eq_adjDec_other]
      have hadj : exampleTree13Graph.Adj (.inl v) (Sym2.Mem.other hv₀) :=
        exampleTree13Graph.mem_edgeSet.mp ((Sym2.other_spec hv₀).symm ▸ he)
      change 1 ≤ exampleRootedBaseTree.adjDec hadj
      rw [exampleRootedBaseTree_adjDec]; simp only [exampleRootedD]; split_ifs <;> omega

@[simp]
theorem exampleTree13_valency_v : exampleTree13.valency (.inl 1) = 3 := by
  rw [DecoratedTree.valency_def]
  have hs : exampleTree13.graph.incidenceSet (.inl 1) =
      {s(.inl 1, .inl 0), s(.inl 1, .inr 0), s(.inl 1, .inr 1)} := by
    ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨he, hv⟩
      have hadj : exampleTree13Graph.Adj (.inl 1) (Sym2.Mem.other hv) :=
        exampleTree13Graph.mem_edgeSet.mp ((Sym2.other_spec hv).symm ▸ he)
      obtain ⟨w, hw⟩ : ∃ w, Sym2.Mem.other hv = w := ⟨_, rfl⟩
      rw [← Sym2.other_spec hv, hw]; rw [hw] at hadj
      rcases w with i | j <;> [fin_cases i; fin_cases j] <;>
        (simp only [exampleTree13Graph_adj_iff, Fin.isValue] at hadj; simp_all)
    · rintro (rfl | rfl | rfl) <;>
        refine ⟨exampleTree13Graph.mem_edgeSet.mpr ?_, Sym2.mem_mk_left _ _⟩ <;>
        rw [exampleTree13Graph_adj_iff] <;> simp
  have h1 : s(.inl (1 : Fin 2), (.inl 0 : Fin 2 ⊕ Fin 2)) ≠ s(.inl 1, .inr 0) := by simp
  have h2 : s(.inl (1 : Fin 2), (.inl 0 : Fin 2 ⊕ Fin 2)) ≠ s(.inl 1, .inr 1) := by simp
  have h3 : s(.inl (1 : Fin 2), (.inr 0 : Fin 2 ⊕ Fin 2)) ≠ s(.inl 1, .inr 1) := by simp
  rw [hs, Set.ncard_insert_of_notMem (by simp [h1, h2]), Set.ncard_pair h3]

@[simp]
theorem exampleTree13_valency_u : exampleTree13.valency (.inl 0) = 1 := by
  rw [DecoratedTree.valency_def]
  have hs : exampleTree13.graph.incidenceSet (.inl 0) = {s(.inl 0, .inl 1)} := by
    ext e; simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨he, hu⟩
      have hadj : exampleTree13Graph.Adj (.inl 0) (Sym2.Mem.other hu) :=
        exampleTree13Graph.mem_edgeSet.mp ((Sym2.other_spec hu).symm ▸ he)
      obtain ⟨w, hw⟩ : ∃ w, Sym2.Mem.other hu = w := ⟨_, rfl⟩
      rw [← Sym2.other_spec hu, hw]; rw [hw] at hadj
      rcases w with i | j <;> [fin_cases i; fin_cases j] <;>
        (simp only [exampleTree13Graph_adj_iff, Fin.isValue] at hadj; simp_all)
    · rintro rfl; refine ⟨exampleTree13Graph.mem_edgeSet.mpr ?_, Sym2.mem_mk_left _ _⟩
      rw [exampleTree13Graph_adj_iff]; simp
  rw [hs, Set.ncard_singleton]

@[simp]
theorem exampleTree13_bigQ_uv_u :
    exampleTree13.adjBigQ (show exampleTree13.graph.Adj (.inl 0) (.inl 1) from
      (exampleTree13Graph_adj_iff (.inl 0) (.inl 1)).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))) = 1 := by
  have h : exampleTree13.graph.Adj (.inl 0) (.inl 1) :=
    (exampleTree13Graph_adj_iff (.inl 0) (.inl 1)).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))
  rw [← exampleTree13.bigQ_mk h]
  exact exampleTree13.bigQ_eq_one_of_valency_eq_one _ _ exampleTree13_valency_u

@[simp]
theorem exampleTree13_bigQ_va0_v :
    exampleTree13.adjBigQ (show exampleTree13.graph.Adj (.inl 1) (.inr 0) from
      (exampleTree13Graph_adj_iff (.inl 1) (.inr 0)).mpr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))) =
      6 := by
  classical
  let hu : exampleTree13.graph.Adj (.inl 1) (.inl 0) :=
    (exampleTree13Graph_adj_iff _ _).mpr (Or.inl (Or.inr ⟨rfl, rfl⟩))
  let h1 : exampleTree13.graph.Adj (.inl 1) (.inr 1) :=
    (exampleTree13Graph_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  rw [DecoratedTree.adjBigQ_def]
  have hs : (Set.toFinite { z : { z : Fin 2 ⊕ Fin 2 // exampleTree13.graph.Adj (.inl 1) z } |
      z.1 ≠ .inr 0 }).toFinset =
      ({⟨.inl 0, hu⟩, ⟨.inr 1, h1⟩} :
        Finset { z : Fin 2 ⊕ Fin 2 // exampleTree13.graph.Adj (.inl 1) z }) := by
    ext ⟨z, hz⟩; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      Finset.mem_insert, Finset.mem_singleton]
    rcases z with i | j
    · fin_cases i <;> [simp; exact (hz.ne rfl).elim]
    · fin_cases j <;> simp [Subtype.mk.injEq]
  rw [hs, Finset.prod_pair (by intro heq; simp only [Subtype.mk.injEq, reduceCtorEq] at heq)]
  have hu_val : exampleTree13.adjDec hu = 3 := by
    change (DecoratedTree.ofAdjDec exampleTree13Graph exampleTree13Graph_is_tree
      exampleTree13Graph_arrow_valency_one exampleTree13F exampleTree13D exampleTree13D_arrow
      (coprime_of_Fin2_sum exampleTree13D (by decide) (by decide) (by decide))).adjDec hu = 3
    rw [DecoratedTree.ofAdjDec_adjDec]; rfl
  have h1_val : exampleTree13.adjDec h1 = 2 := by
    change (DecoratedTree.ofAdjDec exampleTree13Graph exampleTree13Graph_is_tree
      exampleTree13Graph_arrow_valency_one exampleTree13F exampleTree13D exampleTree13D_arrow
      (coprime_of_Fin2_sum exampleTree13D (by decide) (by decide) (by decide))).adjDec h1 = 2
    rw [DecoratedTree.ofAdjDec_adjDec]; rfl
  rw [hu_val, h1_val]
  rfl

/-! ### Two-arrow zero-vertex trees -/

/-- Underlying simple graph of the two-arrow decorated tree $(i) \leftrightarrow (j)$ on
`Empty ⊕ Bool`. -/
@[expose] def twoArrowGraph : SimpleGraph (Empty ⊕ Bool) :=
  SimpleGraph.fromRel fun x y ↦ x = .inr false ∧ y = .inr true

theorem twoArrowGraph_adj_iff (x y : Empty ⊕ Bool) :
    twoArrowGraph.Adj x y ↔
      (x = .inr false ∧ y = .inr true) ∨ (x = .inr true ∧ y = .inr false) := by
  simp only [twoArrowGraph, SimpleGraph.fromRel_adj, ne_eq]
  exact ⟨by rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp,
    by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩

theorem twoArrowGraph_is_tree :
    ∀ x y : Empty ⊕ Bool, ∃! p : twoArrowGraph.Walk x y, p.IsPath := by
  rw [existsUnique_isPath_iff_preconnected_and_isAcyclic]
  refine ⟨fun x y ↦ ?_, SimpleGraph.IsAcyclic.of_card_le_two
    (by rw [ENat.card_eq_coe_fintype_card]; simp)⟩
  have hft : twoArrowGraph.Adj (.inr false) (.inr true) :=
    (twoArrowGraph_adj_iff _ _).mpr (Or.inl ⟨rfl, rfl⟩)
  rcases x with vx | bx <;> [exact vx.elim; rcases y with vy | by_]
  · exact vy.elim
  · cases bx <;> cases by_ <;>
      first | exact SimpleGraph.Reachable.refl _ | exact hft.reachable | exact hft.symm.reachable

theorem twoArrowGraph_arrow_valency_one (α : Bool) :
    Set.ncard (twoArrowGraph.incidenceSet (.inr α)) = 1 := by
  have hs : twoArrowGraph.incidenceSet (.inr α) = {s(.inr α, .inr (!α))} := by
    ext e; simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨he, hα⟩
      have hadj : twoArrowGraph.Adj (.inr α) (Sym2.Mem.other hα) :=
        twoArrowGraph.mem_edgeSet.mp ((Sym2.other_spec hα).symm ▸ he)
      obtain ⟨w, hw⟩ : ∃ w, Sym2.Mem.other hα = w := ⟨_, rfl⟩
      rw [← Sym2.other_spec hα, hw]; rw [hw] at hadj
      rcases w with v | b
      · exact v.elim
      · rw [twoArrowGraph_adj_iff] at hadj
        cases α <;> cases b <;> simp_all
    · rintro rfl
      refine ⟨twoArrowGraph.mem_edgeSet.mpr ?_, Sym2.mem_mk_left _ _⟩
      cases α <;> rw [twoArrowGraph_adj_iff] <;> simp
  change Set.ncard (twoArrowGraph.incidenceSet (.inr α)) = 1
  rw [hs, Set.ncard_singleton]

/-- The zero-vertex two-arrow decorated tree $(i) \longleftrightarrow (j)$ on `Empty ⊕ Bool`,
where `false` carries decoration `i` and `true` carries decoration `j`. -/
@[expose] noncomputable def twoArrowTree (i j : ℤ) : DecoratedTree Empty Bool :=
  DecoratedTree.ofAdjDec twoArrowGraph twoArrowGraph_is_tree
    twoArrowGraph_arrow_valency_one (fun α ↦ if α then j else i)
    (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl) (fun v ↦ v.elim)

@[simp] theorem twoArrowTree_graph (i j : ℤ) : (twoArrowTree i j).graph = twoArrowGraph := rfl

@[simp] theorem twoArrowTree_f (i j : ℤ) (α : Bool) :
    (twoArrowTree i j).f α = if α then j else i := rfl

@[simp] theorem twoArrowTree_adjDec (i j : ℤ) {x y : Empty ⊕ Bool} (h : twoArrowGraph.Adj x y) :
    (twoArrowTree i j).adjDec h = 1 := by
  change (DecoratedTree.ofAdjDec twoArrowGraph twoArrowGraph_is_tree
    twoArrowGraph_arrow_valency_one (fun α ↦ if α then j else i)
    (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl) (fun v ↦ v.elim)).adjDec h = 1
  rw [DecoratedTree.ofAdjDec_adjDec]

theorem twoArrowTree_xVal (i j : ℤ) (b α : Bool) (hne : (.inr b : Empty ⊕ Bool) ≠ .inr α) :
    (twoArrowTree i j).xVal (.inr b) α hne = (twoArrowTree i j).f α := by
  have hbα : α = !b := by cases b <;> cases α <;> simp_all
  subst hbα
  have hadj : (twoArrowTree i j).graph.Adj (.inr b) (.inr (!b)) := by
    change twoArrowGraph.Adj (.inr b) (.inr (!b))
    cases b <;> rw [twoArrowGraph_adj_iff] <;> simp
  rw [(twoArrowTree i j).xVal_eq_adjBigQ_mul_xHatVal (.inr b) (!b) hne,
    (twoArrowTree i j).adjBigQ_inr, one_mul,
    (twoArrowTree i j).xHatVal_eq_f_mul_pathQStar (.inr b) (!b) hne,
    (twoArrowTree i j).uniquePath_adj hadj, (twoArrowTree i j).pathQStar_adj hadj, mul_one]

theorem twoArrowTree_mult (i j : ℤ) (b : Bool) :
    (twoArrowTree i j).mult (.inr b) = (twoArrowTree i j).f (!b) := by
  classical
  rw [(twoArrowTree i j).mult_eq_sum_all_arrows_ne]
  have hs : (Set.toFinite (Set.univ :
      Set { α : Bool // (.inr b : Empty ⊕ Bool) ≠ .inr α })).toFinset =
      {⟨!b, by cases b <;> simp⟩} := by
    ext ⟨α, hα⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_univ, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff]
    cases b <;> cases α <;> simp_all
  rw [hs, Finset.sum_singleton, twoArrowTree_xVal]

theorem twoArrowTree_M_eq (i j : ℤ) :
    (twoArrowTree i j).M = (if i = 0 then j else 0) + (if j = 0 then i else 0) := by
  classical
  rw [DecoratedTree.M_def]
  have hz : (twoArrowTree i j).zeroCells =
      ((if i = 0 then ({false} : Finset Bool) else ∅) ∪
        (if j = 0 then {true} else ∅)).image Sum.inr := by
    ext x
    rcases x with v | α
    · exact v.elim
    · simp only [DecoratedTree.mem_zeroCells, DecoratedTree.isZeroCell_inr,
        DecoratedTree.mem_zeroArrows, twoArrowTree_f, Finset.mem_image, Finset.mem_union,
        Sum.inr.injEq, exists_eq_right]
      cases α <;> split_ifs <;> simp_all
  have hdisj : Disjoint (if i = 0 then ({false} : Finset Bool) else ∅)
      (if j = 0 then {true} else ∅) := by split_ifs <;> simp
  rw [hz, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr_injective h),
    Finset.sum_union hdisj, neg_add]
  congr 1
  · split_ifs with hi
    · subst hi; simp [twoArrowTree_mult, (twoArrowTree 0 j).valency_inr]
    · simp
  · split_ifs with hj
    · subst hj; simp [twoArrowTree_mult, (twoArrowTree i 0).valency_inr]
    · simp

theorem twoArrowTree_arrowF_eq (i j : ℤ) (b : Bool) :
    (twoArrowTree i j).arrowF b = Int.gcd (if b then j else i) (if b then i else j) := by
  classical
  rw [DecoratedTree.arrowF_def, twoArrowTree_f, DecoratedTree.pVal_def]
  have hadj : (twoArrowTree i j).graph.Adj (.inr b) (.inr (!b)) := by
    change twoArrowGraph.Adj (.inr b) (.inr (!b))
    cases b <;> rw [twoArrowGraph_adj_iff] <;> simp
  have hedge : (twoArrowTree i j).arrowEdge b = s(.inr b, .inr (!b)) :=
    ((twoArrowTree i j).mem_incidenceSet_inr_iff.mp
      ⟨(twoArrowTree i j).graph.mem_edgeSet.mpr hadj, Sym2.mem_mk_left _ _⟩).symm
  rw [hedge]
  by_cases hfb : (twoArrowTree i j).f (!b) = 0
  · have hemp : (twoArrowTree i j).arrowDir (.inr b) s(.inr b, .inr (!b)) = ∅ := by
      ext α; simp only [DecoratedTree.mem_arrowDir, DecoratedTree.mem_nonZeroArrows,
        Finset.notMem_empty, iff_false, not_and]
      intro hfα hm
      by_cases hα : α = b
      · subst hα; rw [(twoArrowTree i j).uniquePath_self] at hm; exact List.not_mem_nil hm
      · have hnb : α = !b := by cases b <;> cases α <;> simp_all
        exact hfα (hnb ▸ hfb)
    have hsum0 : (∑ α ∈ ((twoArrowTree i j).arrowDir (.inr b) s(.inr b, .inr (!b))).attach,
        (twoArrowTree i j).xHatVal (.inr b) α.1
          (DecoratedTree.ne_inr_of_mem_arrowDir α.2)) = 0 :=
      Finset.sum_eq_zero fun α _ ↦ (Finset.notMem_empty α.1 (hemp ▸ α.2)).elim
    have hval : (if b then i else j) = 0 := by cases b <;> simpa [twoArrowTree_f] using hfb
    rw [hsum0, hval]
  · have hdir : (twoArrowTree i j).arrowDir (.inr b) s(.inr b, .inr (!b)) = {!b} := by
      ext α; simp only [DecoratedTree.mem_arrowDir, DecoratedTree.mem_nonZeroArrows,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, hm⟩
        by_cases hα : α = b
        · subst hα; rw [(twoArrowTree i j).uniquePath_self] at hm; exact (List.not_mem_nil hm).elim
        · cases b <;> cases α <;> simp_all
      · rintro rfl
        refine ⟨hfb, ?_⟩
        rw [(twoArrowTree i j).uniquePath_adj hadj, SimpleGraph.Walk.edges_cons]
        exact List.mem_cons_self
    have hgen : ∀ (S : Finset Bool) (hS : ∀ α ∈ S, (.inr b : Empty ⊕ Bool) ≠ .inr α),
        S = {!b} →
        (∑ α ∈ S.attach, (twoArrowTree i j).xHatVal (.inr b) α.1 (hS α.1 α.2)) =
          (twoArrowTree i j).xHatVal (.inr b) (!b) (by cases b <;> simp) := by
      rintro S hS rfl
      have hattach : ({!b} : Finset Bool).attach = {⟨!b, Finset.mem_singleton_self (!b)⟩} := by
        ext ⟨α, hα⟩; simp [Finset.mem_singleton.mp hα]
      rw [hattach, Finset.sum_singleton]
    have hsum := hgen _ (fun _ h ↦ DecoratedTree.ne_inr_of_mem_arrowDir h) hdir
    rw [hsum, (twoArrowTree i j).xHatVal_eq_f_mul_pathQStar,
      (twoArrowTree i j).uniquePath_adj hadj, (twoArrowTree i j).pathQStar_adj hadj, mul_one,
      twoArrowTree_f]
    cases b <;> simp

theorem twoArrowTree_F_eq (i j : ℤ) :
    (twoArrowTree i j).F =
      (if i = 0 then 0 else (Int.gcd i j : ℤ)) +
        (if j = 0 then 0 else (Int.gcd j i : ℤ)) := by
  classical
  rw [DecoratedTree.F_def]
  have hs : (twoArrowTree i j).nonZeroArrows =
      (if i = 0 then ∅ else {false}) ∪ (if j = 0 then ∅ else {true}) := by
    ext α; rw [DecoratedTree.mem_nonZeroArrows, twoArrowTree_f]
    cases α <;> split_ifs <;> simp_all
  have hdisj : Disjoint (if i = 0 then (∅ : Finset Bool) else {false})
      (if j = 0 then ∅ else {true}) := by split_ifs <;> simp
  rw [hs, Finset.sum_union hdisj]
  congr 1 <;> split_ifs <;> simp [twoArrowTree_arrowF_eq]

@[simp] theorem twoArrowTree_M_zero_zero : (twoArrowTree 0 0).M = 0 := by
  simp [twoArrowTree_M_eq]

@[simp] theorem twoArrowTree_F_zero_zero : (twoArrowTree 0 0).F = 0 := by
  simp [twoArrowTree_F_eq]

theorem twoArrowTree_M_of_ne_zero {i j : ℤ} (hi : i ≠ 0) (hj : j ≠ 0) :
    (twoArrowTree i j).M = 0 := by
  simp [twoArrowTree_M_eq, hi, hj]

theorem twoArrowTree_F_of_ne_zero {i j : ℤ} (hi : i ≠ 0) (hj : j ≠ 0) :
    (twoArrowTree i j).F = 2 * (Int.gcd i j : ℤ) := by
  simp [twoArrowTree_F_eq, hi, hj, Int.gcd_comm, two_mul]

theorem twoArrowTree_M_zero_left (j : ℤ) : (twoArrowTree 0 j).M = j := by
  simp [twoArrowTree_M_eq]

theorem twoArrowTree_F_zero_left (j : ℤ) : (twoArrowTree 0 j).F = (j.natAbs : ℤ) := by
  by_cases h : j = 0 <;> simp [twoArrowTree_F_eq, h]

theorem twoArrowTree_M_zero_right (i : ℤ) : (twoArrowTree i 0).M = i := by
  simp [twoArrowTree_M_eq]

theorem twoArrowTree_F_zero_right (i : ℤ) : (twoArrowTree i 0).F = (i.natAbs : ℤ) := by
  by_cases h : i = 0 <;> simp [twoArrowTree_F_eq, h]

theorem twoArrowTree_even_M_add_F (i j : ℤ) :
    Even ((twoArrowTree i j).M + (twoArrowTree i j).F) := by
  by_cases hi : i = 0
  · subst hi; rw [twoArrowTree_M_zero_left, twoArrowTree_F_zero_left]
    rcases Int.natAbs_eq j with h | h <;> [exact ⟨j, by omega⟩; exact ⟨0, by omega⟩]
  · by_cases hj : j = 0
    · subst hj; rw [twoArrowTree_M_zero_right, twoArrowTree_F_zero_right]
      rcases Int.natAbs_eq i with h | h <;> [exact ⟨i, by omega⟩; exact ⟨0, by omega⟩]
    · rw [twoArrowTree_M_of_ne_zero hi hj, twoArrowTree_F_of_ne_zero hi hj, zero_add]
      exact ⟨(Int.gcd i j : ℤ), two_mul _⟩

end Papers.arxiv_2409_11559
