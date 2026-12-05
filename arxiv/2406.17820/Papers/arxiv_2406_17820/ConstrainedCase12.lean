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

public import Papers.arxiv_2406_17820.ConstrainedMaxReduce
public import Papers.arxiv_2406_17820.ConstrainedGadgets

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4 Cases 1 and 2 (`|X₀*| + |Y₀| ≥ 5` and `X₀* ≠ ∅`)

Formalizes Cases 1 and 2 of Theorem 1.2 in Xu and Zhou (`arXiv:2406.17820`,
lines 801–892) using the shared reductions in `ConstrainedMaxReduce` and comparison gadgets in
`ConstrainedGadgets` (under standard Lean axioms):

* **Case 1 (`case1_partX0Star_partY0_five_le`)**: when `5 ≤ |X₀*| + |Y₀|`, `10 ≤ n` and
  `G ≃g graphK3 n` ($K_{3, n-3}$).
* **Case 2 (`case2_partX0Star_nonempty`)**: when `|X₀*| + |Y₀| ≤ 4` and `X₀*.Nonempty`,
  `n = 5` and `G ≃g graphF1` ($F_1$), including subcases 2(a), 2(b), 2(c), and Claim 4.10.
-/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph
open scoped Matrix

/-! ### 1. Shared Spectral, `DCC₁`-Freedom, and Coalescence Helpers -/

section Helpers

private lemma adjSpectralRadius_congr_graph {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [d₁ : DecidableRel G₁.Adj] [d₂ : DecidableRel G₂.Adj] (h : G₁ = G₂) :
    G₁.adjSpectralRadius = G₂.adjSpectralRadius := by
  cases h; exact SimpleGraph.adjSpectralRadius_congr d₁ d₂

private lemma crossEdgeCount_le_mul {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : crossEdgeCount G A B ≤ A.card * B.card := by
  rw [crossEdgeCount_def, ← Finset.card_product]
  exact Finset.card_le_card (Finset.filter_subset _ _)

private lemma hasDCC1_of_isPath_four {V : Type*} {G : SimpleGraph V} {a y : V} {q : G.Walk a y}
    (hq : q.IsPath) (hlen : 2 ≤ q.length) (hya : G.Adj y a) (v : V) (hv : v ∈ q.support)
    {w₁ w₂ w₃ w₄ : V} (hnd : [w₁, w₂, w₃, w₄].Nodup) (hm₁ : w₁ ∈ q.support)
    (hm₂ : w₂ ∈ q.support) (hm₃ : w₃ ∈ q.support) (hm₄ : w₄ ∈ q.support) (ha₁ : G.Adj v w₁)
    (ha₂ : G.Adj v w₂) (ha₃ : G.Adj v w₃) (ha₄ : G.Adj v w₄) : HasDCC1 G := by
  classical
  refine hasDCC1_of_cycle_four_neighbors (v := v) (isCycle_cons_of_isPath hq hlen hya)
    (List.mem_cons_of_mem _ hv) [w₁, w₂, w₃, w₄].toFinset
    (by rw [List.toFinset_card_of_nodup hnd]; rfl) fun w hw ↦ ?_
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  exacts [⟨by simp [hm₁], ha₁⟩, ⟨by simp [hm₂], ha₂⟩, ⟨by simp [hm₃], ha₃⟩, ⟨by simp [hm₄], ha₄⟩]

/-- A 5-cycle `a-b-c-d-e-a` with chords `ac` and `ad` gives `HasDCC1 G`. -/
lemma hasDCC1_cycle5 {V : Type*} {G : SimpleGraph V} {a b c d e : V}
    (hn : [a, b, c, d, e].Nodup) (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hea : G.Adj e a) (hac : G.Adj a c) (had : G.Adj a d) : HasDCC1 G :=
  let q : G.Walk a e := .cons hab (.cons hbc (.cons hcd (.cons hde .nil)))
  hasDCC1_of_isPath_four ((Walk.isPath_def (p := q)).mpr hn) (by simp [q]) hea a (by simp [q])
    (List.nodup_cons.mp hn).2 (by simp [q]) (by simp [q]) (by simp [q]) (by simp [q])
    hab hac had hea.symm

/-- A 6-cycle `a-b-c-d-e-f-a` with two distinct chords from `a` to `{c, d, e}` gives
`HasDCC1 G`. -/
lemma hasDCC1_cycle6_case2 {V : Type*} {G : SimpleGraph V} {a b c d e f x₁ x₂ : V}
    (hn : [a, b, c, d, e, f].Nodup) (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hef : G.Adj e f) (hfa : G.Adj f a) (hne : x₁ ≠ x₂)
    (hx₁ : x₁ = c ∨ x₁ = d ∨ x₁ = e) (hx₂ : x₂ = c ∨ x₂ = d ∨ x₂ = e)
    (hax₁ : G.Adj a x₁) (hax₂ : G.Adj a x₂) : HasDCC1 G := by
  let q : G.Walk a f := .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef .nil))))
  have hnd := hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  have hm : ∀ {x}, x = c ∨ x = d ∨ x = e → x ∈ q.support ∧ b ≠ x ∧ f ≠ x := by
    rintro x (rfl | rfl | rfl) <;> simp_all [q, ne_comm]
  have hnd4 : [b, f, x₁, x₂].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hnd.2.1.2.2.2, (hm hx₁).2.1, (hm hx₂).2.1⟩,
      ⟨(hm hx₁).2.2, (hm hx₂).2.2⟩, hne⟩
  exact hasDCC1_of_isPath_four ((Walk.isPath_def (p := q)).mpr hn) (by simp [q]) hfa a
    (by simp [q]) hnd4 (by simp [q]) (by simp [q]) (hm hx₁).1 (hm hx₂).1
    hab hfa.symm hax₁ hax₂

private lemma empty_parts_of_partX1_partX2Center_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (u : V)
    (h1 : partX1 G (G.neighborFinset u) = ∅)
    (h2c : partX2Center G (G.neighborFinset u) = ∅) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    partX0Prime G X Y = ∅ ∧ partY0Prime G X Y = ∅ ∧ partY1 G X Y = ∅ ∧
      partY2Prime G X Y = ∅ ∧ partY2 G X Y = ∅ := by
  intro X Y
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [X, Y]; rw [partX0Prime_def, h1, h2c, Finset.empty_union, Finset.biUnion_empty]
  · dsimp only [X, Y]; rw [partY0Prime_def, h1, h2c, Finset.empty_union, Finset.biUnion_empty]
  · refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
    obtain ⟨_, v, hv, _⟩ := mem_partY1_iff.mp hw
    dsimp only [X] at hv; rw [h1] at hv; exact Finset.notMem_empty v hv
  · refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
    obtain ⟨_, c, hc, _⟩ := mem_partY2Prime_iff.mp hw
    dsimp only [X] at hc; rw [h2c] at hc; exact Finset.notMem_empty c hc
  · refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
    obtain ⟨_, v, hv, _⟩ := mem_partY2_iff.mp hw
    obtain ⟨_, _, c, hc, _⟩ := mem_partX2PendantTwo_iff.mp hv
    dsimp only [X] at hc; rw [h2c] at hc; exact Finset.notMem_empty c hc

/-- Neighborhood-partition form of `\eqref{eqqq}`. -/
lemma neighborhood_bound_parts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V)
    (hDCC1 : ¬ HasDCC1 G)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u : V}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    2 * (partX0Star G X Y).card + 2 * (partX0Prime G X Y).card + (partX1 G X).card +
      2 * (partX2Center G X).card + 3 * Y.card ≤ crossEdgeCount G X Y + 6 := by
  intro X Y
  have hspec_bd := three_mul_sub_three_le_neighborhood_bound h5 hspec hx_eig (hx_pos u) hx_max
  have hn := card_eq_one_add_parts hDCC1 u
  have hY := card_partY_eq hDCC1 u
  have hX := card_eq_sum_card_partX G X
  have hX0 := card_partX0_eq G X Y
  have hP4 := isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u
  have hle := three_mul_card_partX2Center_le_card_partX2 hP4
  obtain ⟨m, hm⟩ := two_dvd_card_partX1 G X
  have heX : 2 * inducedEdgeCount G X = (partX1 G X).card + 2 * (partX2 G X).card -
      2 * (partX2Center G X).card + 2 * (partX3 G X).card := by
    rw [inducedEdgeCount_eq_card_edgeFinset_induce, card_edgeFinset_induce_eq_partX hP4, hm]
    dsimp only [X] at hle ⊢; omega
  dsimp only [X, Y] at hspec_bd hn hY hX hX0 hle heX ⊢; omega

/-- A finite graph whose vertices outside `{a, b}` form an independent set embeds into
`graphK11 |W|` and is `DCC₁`-free. -/
lemma not_hasDCC1_of_indep_sdiff_pair {W : Type*} [Finite W]
    {H : SimpleGraph W} {a b : W} (hab : a ≠ b)
    (hindep : ∀ x y : W, x ≠ a → x ≠ b → y ≠ a → y ≠ b → ¬ H.Adj x y) :
    ¬ HasDCC1 H := by
  classical
  let _ := Fintype.ofFinite W
  have h2 : 2 ≤ Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
  let S := (Finset.univ.erase a).erase b
  have hS_card : S.card = Fintype.card W - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    omega
  let eS : S ≃ Fin (Fintype.card W - 2) := Fintype.equivFinOfCardEq (by simp [hS_card])
  let f : W → Σ i : Fin 3, Fin (![1, 1, Fintype.card W - 2] i) := fun z ↦
    if hz : z = a then ⟨0, ⟨0, by simp⟩⟩
    else if hz' : z = b then ⟨1, ⟨0, by simp⟩⟩
    else ⟨2, eS ⟨z, Finset.mem_erase.mpr ⟨hz', Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩⟩⟩⟩
  have hf1 : ∀ z, (f z).1 = if z = a then 0 else if z = b then 1 else 2 := fun z ↦ by
    dsimp [f]; split_ifs <;> rfl
  have hfa : (f a).1 = 0 := by simp [hf1]
  have hfb : (f b).1 = 1 := by simp [hf1, hab.symm]
  have hfo : ∀ z, z ≠ a → z ≠ b → (f z).1 = 2 := fun z hza hzb ↦ by simp [hf1, hza, hzb]
  have hinj : Function.Injective f := fun x y hxy ↦ by
    have h1 := congrArg Sigma.fst hxy
    by_cases hxa : x = a
    · by_cases hya : y = a
      · exact hxa.trans hya.symm
      · by_cases hyb : y = b
        · rw [hxa, hyb, hfa, hfb] at h1; cases h1
        · rw [hxa, hfa, hfo y hya hyb] at h1; cases h1
    · by_cases hxb : x = b
      · by_cases hya : y = a
        · rw [hxb, hya, hfb, hfa] at h1; cases h1
        · by_cases hyb : y = b
          · exact hxb.trans hyb.symm
          · rw [hxb, hfb, hfo y hya hyb] at h1; cases h1
      · by_cases hya : y = a
        · rw [hya, hfa, hfo x hxa hxb] at h1; cases h1
        · by_cases hyb : y = b
          · rw [hyb, hfb, hfo x hxa hxb] at h1; cases h1
          · dsimp [f] at hxy
            simp only [hxa, hxb, hya, hyb, ↓reduceDIte] at hxy
            obtain ⟨_, hheq⟩ := Sigma.ext_iff.mp hxy
            exact Subtype.ext_iff.mp (eS.injective (eq_of_heq hheq))
  let cp : SimpleGraph.Copy H (graphK11 (Fintype.card W)) :=
    { toHom :=
        { toFun := f
          map_rel' := fun {x y} hadj ↦ by
            rw [graphK11_adj]
            by_cases hxa : x = a
            · by_cases hya : y = a
              · exact False.elim (H.loopless.irrefl _ (hxa ▸ hya ▸ hadj))
              · by_cases hyb : y = b
                · rw [hxa, hyb, hfa, hfb]; decide
                · rw [hxa, hfa, hfo y hya hyb]; decide
            · by_cases hxb : x = b
              · by_cases hya : y = a
                · rw [hxb, hya, hfb, hfa]; decide
                · by_cases hyb : y = b
                  · exact False.elim (H.loopless.irrefl _ (hxb ▸ hyb ▸ hadj))
                  · rw [hxb, hfb, hfo y hya hyb]; decide
              · by_cases hya : y = a
                · rw [hya, hfa, hfo x hxa hxb]; decide
                · by_cases hyb : y = b
                  · rw [hyb, hfb, hfo x hxa hxb]; decide
                  · exact False.elim (hindep x y hxa hxb hya hyb hadj) }
      injective' := hinj }
  exact fun h ↦ not_hasDCC1_graphK11 (Fintype.card W) (h.of_copy cp)

/-- The 6-vertex gadget `graphF0 1` contains no `DCC₁`. -/
lemma not_hasDCC1_graphF0_one : ¬ HasDCC1 (graphF0 1) := by
  intro h
  obtain ⟨_, c, hc⟩ := hasDCC1_iff.mp h
  obtain ⟨v, hv⟩ := isDCC1_iff.mp hc
  have hcyc := (isDCC1At_iff.mp hv).1
  obtain ⟨s, hs4, hs⟩ := (isDCC1At_iff_exists_finset_four_neighbors hcyc hv.mem_support).mp hv
  have hsub : s ⊆ (graphF0 1).neighborFinset v := fun w hw ↦
    (mem_neighborFinset _ _ _).mpr (hs w hw).2
  have hv0 : v = 0 := by
    by_contra hne
    have hdeg3 : (graphF0 1).degree v ≤ 3 := by
      rw [← card_neighborFinset_eq_degree]
      fin_cases v
      · exact absurd rfl hne
      all_goals decide
    have hle := (Finset.card_le_card hsub).trans (card_neighborFinset_eq_degree (graphF0 1) v).le
    omega
  subst hv0
  have hs_eq : s = ({1, 2, 3, 4} : Finset (Fin 6)) := by
    refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_)
      (le_trans (by decide : ({1, 2, 3, 4} : Finset (Fin 6)).card ≤ 4) hs4)
    have hadj : (graphF0 1).Adj 0 w := (hs w hw).2
    fin_cases w <;> first | exact absurd hadj (by decide) | decide
  have h1_mem : (1 : Fin 6) ∈ c.support := (hs 1 (hs_eq ▸ by decide)).1
  obtain ⟨p₁, p₂, hp12, _, _, ha1, ha2, _⟩ := exists_two_cycle_neighbors hcyc h1_mem
  have hp_sub : ({p₁, p₂} : Finset (Fin 6)) ⊆ (graphF0 1).neighborFinset 1 := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact (mem_neighborFinset _ _ _).mpr (by assumption)
  have hdeg1 : (graphF0 1).degree 1 = 1 := by rw [← card_neighborFinset_eq_degree]; decide
  have h2le := (Finset.card_pair hp12).symm.trans_le
    ((Finset.card_le_card hp_sub).trans (card_neighborFinset_eq_degree (graphF0 1) 1).le)
  omega

private lemma parts_empty_of_sum_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (u : V)
    (h0p : (partX0Prime G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u))).card
      = 0)
    (h1 : (partX1 G (G.neighborFinset u)).card = 0)
    (h2c : (partX2Center G (G.neighborFinset u)).card = 0)
    (hy0p : (partY0Prime G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u))).card
      = 0)
    (hy1 : (partY1 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u))).card = 0)
    (hy2p : (partY2Prime G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u))).card
      = 0)
    (hy2 : (partY2 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u))).card = 0) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    partX0Prime G X Y = ∅ ∧ partX1 G X = ∅ ∧ partX2 G X = ∅ ∧ partY0Prime G X Y = ∅ ∧
      partY1 G X Y = ∅ ∧ partY2Prime G X Y = ∅ ∧ partY2 G X Y = ∅ := by
  intro X Y
  have h2c_e : partX2Center G X = ∅ := Finset.card_eq_zero.mp h2c
  have h2_card : (partX2 G X).card = 0 := by
    have hsum := sum_degIn_partX2Center (isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u)
    change (∑ c ∈ partX2Center G X, degIn G X c) =
      (partX2 G X).card - (partX2Center G X).card at hsum
    rw [h2c_e, Finset.sum_empty, Finset.card_empty, Nat.sub_zero] at hsum
    exact hsum.symm
  exact ⟨Finset.card_eq_zero.mp h0p, Finset.card_eq_zero.mp h1, Finset.card_eq_zero.mp h2_card,
    Finset.card_eq_zero.mp hy0p, Finset.card_eq_zero.mp hy1, Finset.card_eq_zero.mp hy2p,
    Finset.card_eq_zero.mp hy2⟩

private lemma notMem_partX3_iff_mem_union_X0Star_Y0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (u : V)
    (h0p : partX0Prime G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) = ∅)
    (h1 : partX1 G (G.neighborFinset u) = ∅)
    (h2 : partX2 G (G.neighborFinset u) = ∅)
    (hy0p : partY0Prime G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) = ∅)
    (hy1 : partY1 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) = ∅)
    (hy2p : partY2Prime G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) = ∅)
    (hy2 : partY2 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) = ∅) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    ∀ z : V, z ∉ partX3 G X ↔ z ∈ insert u (partX0Star G X Y ∪ partY0 G X Y) := by
  intro X Y z
  simp only [Finset.mem_insert, Finset.mem_union]
  refine ⟨fun hz3 ↦ ?_, fun hz h3 ↦ ?_⟩
  · by_cases hzu : z = u
    · exact Or.inl hzu
    · by_cases hzX : z ∈ X
      · have hm : z ∈ partX0 G X ∪ partX1 G X ∪ partX2 G X ∪ partX3 G X := by
          rw [partX_union_eq G X]; exact hzX
        simp only [Finset.mem_union] at hm
        rcases hm with ((hz0 | hz1) | hz2) | hz3'
        · have hz0' : z ∈ partX0Star G X Y ∪ partX0Prime G X Y := by
            rw [partX0Star_union_partX0Prime G X Y]; exact hz0
          rcases Finset.mem_union.mp hz0' with h | h
          · exact Or.inr (Or.inl h)
          · exact absurd (by dsimp only [X, Y] at h; rwa [h0p] at h) (Finset.notMem_empty z)
        · exact absurd (by dsimp only [X] at hz1; rwa [h1] at hz1) (Finset.notMem_empty z)
        · exact absurd (by dsimp only [X] at hz2; rwa [h2] at hz2) (Finset.notMem_empty z)
        · exact absurd hz3' hz3
      · have hzY : z ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hzu, hzX]⟩
        have hm : z ∈ partY0 G X Y ∪ partY0Prime G X Y ∪ partY1 G X Y ∪
            partY2Prime G X Y ∪ partY2 G X Y := by
          rw [partY_union_eq G X Y]; exact hzY
        simp only [Finset.mem_union] at hm
        rcases hm with (((hy0 | hy0p') | hy1') | hy2p') | hy2'
        · exact Or.inr (Or.inr hy0)
        · exact absurd (by dsimp only [X, Y] at hy0p'; rwa [hy0p] at hy0p')
            (Finset.notMem_empty z)
        · exact absurd (by dsimp only [X, Y] at hy1'; rwa [hy1] at hy1') (Finset.notMem_empty z)
        · exact absurd (by dsimp only [X, Y] at hy2p'; rwa [hy2p] at hy2p')
            (Finset.notMem_empty z)
        · exact absurd (by dsimp only [X, Y] at hy2'; rwa [hy2] at hy2') (Finset.notMem_empty z)
  · obtain ⟨hzX, _⟩ := mem_partX3_iff.mp h3
    rcases hz with hzu | hz0 | hy0
    · subst hzu; exact G.notMem_neighborFinset_self z hzX
    · exact Finset.disjoint_left.mp (disjoint_partX G X).2.1 (mem_partX0Star_iff.mp hz0).1 h3
    · exact (Finset.mem_sdiff.mp (partY0_subset hy0)).2 (Finset.mem_insert_of_mem hzX)

private lemma card_insert_X0Star_union_Y0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (u : V) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    (insert u (partX0Star G X Y ∪ partY0 G X Y)).card =
      1 + (partX0Star G X Y).card + (partY0 G X Y).card := by
  intro X Y
  have hdisj : Disjoint (partX0Star G X Y) (partY0 G X Y) := Finset.disjoint_left.mpr fun z hx hy ↦
    (Finset.mem_sdiff.mp (partY0_subset hy)).2
      (Finset.mem_insert_of_mem (mem_partX0_iff.mp (mem_partX0Star_iff.mp hx).1).1)
  have hu : u ∉ partX0Star G X Y ∪ partY0 G X Y := fun h ↦ by
    rcases Finset.mem_union.mp h with hx | hy
    · exact G.notMem_neighborFinset_self u (mem_partX0_iff.mp (mem_partX0Star_iff.mp hx).1).1
    · exact (Finset.mem_sdiff.mp (partY0_subset hy)).2 (Finset.mem_insert_self u X)
  rw [Finset.card_insert_of_notMem hu, Finset.card_union_of_disjoint hdisj]; omega

/-- Induced subgraph isomorphism constructed from a bijective map `W → S` preserving adjacency. -/
noncomputable def isoInduceBijSymm {V W : Type*} {G : SimpleGraph V} {S : Set V}
    {H : SimpleGraph W} (toF : W → S) (hbij : Function.Bijective toF)
    (hadj : ∀ a b : W, G.Adj (toF a).1 (toF b).1 ↔ H.Adj a b) : G.induce S ≃g H where
  toEquiv := (Equiv.ofBijective toF hbij).symm
  map_rel_iff' := fun {x y} ↦ by
    obtain ⟨a, rfl⟩ := hbij.2 x; obtain ⟨b, rfl⟩ := hbij.2 y
    simp only [Equiv.ofBijective_symm_apply_apply]; exact (hadj a b).symm

/-- Anchor value of `isoInduceBijSymm` on `toF v₀`. -/
lemma isoInduceBijSymm_anchor {V W : Type*} {G : SimpleGraph V} {S : Set V}
    {H : SimpleGraph W} (toF : W → S) (hbij : Function.Bijective toF)
    (hadj : ∀ a b : W, G.Adj (toF a).1 (toF b).1 ↔ H.Adj a b) (v₀ : W) :
    isoInduceBijSymm toF hbij hadj (toF v₀) = v₀ := by
  dsimp [isoInduceBijSymm]
  exact Equiv.ofBijective_symm_apply_apply toF hbij v₀

private lemma not_adj_of_inducedEdgeCount_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} (h : inducedEdgeCount G S = 0)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) : ¬ G.Adj a b := by
  have hsum := two_mul_inducedEdgeCount_eq_sum_degIn G S
  rw [h, mul_zero] at hsum
  have hdeg : degIn G S a = 0 :=
    Finset.sum_eq_zero_iff.mp hsum.symm a ha
  exact degIn_eq_zero_iff.mp hdeg b hb

/-- If `crossEdgeCount G A B = A.card * B.card`, every pair `(a, b) ∈ A × B` is adjacent. -/
lemma adj_of_crossEdgeCount_eq_mul {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (h : crossEdgeCount G A B = A.card * B.card) {a b : V} (ha : a ∈ A) (hb : b ∈ B) :
    G.Adj a b := by
  rw [crossEdgeCount_def, ← Finset.card_product] at h
  have heq : (A ×ˢ B).filter (fun p ↦ G.Adj p.1 p.2) = A ×ˢ B :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h.ge
  have hmem : (a, b) ∈ (A ×ˢ B).filter (fun p ↦ G.Adj p.1 p.2) := by
    rw [heq]; exact Finset.mem_product.mpr ⟨ha, hb⟩
  exact (Finset.mem_filter.mp hmem).2

private lemma adj_mem_partX0Star_or_partY_of_mem_partY0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    {u : V} (hcut : ∀ v ≠ u, ¬ IsCutVertex G v) {w z : V}
    (hw : w ∈ partY0 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)))
    (hwz : G.Adj w z) :
    z ∈ partX0Star G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) ∪
      (Finset.univ \ insert u (G.neighborFinset u)) := by
  set X := G.neighborFinset u; set Y := Finset.univ \ insert u X
  obtain ⟨hwY, hnot1, hnot2, hnot2p, hnot0p⟩ := mem_partY0_iff.mp hw
  by_cases hzY : z ∈ Y
  · exact Finset.mem_union_right _ hzY
  · by_cases hzu : z = u
    · exact absurd (by rw [← hzu]; exact hwz.symm : G.Adj u w)
        (fun hadj ↦ (Finset.mem_sdiff.mp hwY).2
          (Finset.mem_insert_of_mem ((G.mem_neighborFinset u w).mpr hadj)))
    · have hzX : z ∈ X := by
        have hmem : z ∈ insert u X := by
          by_contra hn; exact hzY (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hn⟩)
        exact (Finset.mem_insert.mp hmem).resolve_left hzu
      rw [Finset.mem_union]; left
      have hpart : z ∈ partX0 G X ∪ partX1 G X ∪ partX2 G X ∪ partX3 G X := by
        rw [partX_union_eq G X]; exact hzX
      simp only [Finset.mem_union] at hpart
      rcases hpart with ((hz0 | hz1) | hz2) | hz3
      · refine mem_partX0Star_iff.mpr ⟨hz0, fun hz0p ↦ hnot0p ?_⟩
        exact mem_partY0Prime_iff_adj_partX0Prime.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hwY, by simp [Finset.mem_union, hnot1, hnot2, hnot2p]⟩,
            z, hz0p, hwz.symm⟩
      · exact absurd (mem_partY1_iff.mpr ⟨hwY, z, hz1, hwz.symm⟩) hnot1
      · by_cases hzC : z ∈ partX2Center G X
        · exact absurd (mem_partY2Prime_iff.mpr ⟨hwY, z, hzC, hwz.symm⟩) hnot2p
        · by_cases hzP2 : z ∈ partX2PendantTwo G X
          · exact absurd (mem_partY2_iff.mpr ⟨hwY, z, hzP2, hwz.symm⟩) hnot2
          · exact absurd hwz.symm
              (degIn_eq_zero_iff.mp (degIn_partY_eq_zero_of_mem_partX2_sdiff hDCC1 hconn hcut
                (Finset.mem_sdiff.mpr ⟨hz2, Finset.mem_union.not.mpr (not_or.mpr ⟨hzC, hzP2⟩)⟩))
                w hwY)
      · exact absurd hwz.symm
          (degIn_eq_zero_iff.mp (degIn_partY_eq_zero_of_mem_partX3 hDCC1 hconn hcut hz3) w hwY)

/-- When `Y₀ = ∅`, every `x ∈ X₀*` is adjacent only to `u`. -/
lemma adj_eq_u_of_mem_partX0Star_of_partY0_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) {u x z : V}
    (hY0 : partY0 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) = ∅)
    (hx : x ∈ partX0Star G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)))
    (hxz : G.Adj x z) : z = u := by
  set X := G.neighborFinset u; set Y := Finset.univ \ insert u X
  by_contra hzu
  by_cases hzX : z ∈ X
  · exact degIn_eq_zero_iff.mp (mem_partX0_iff.mp (mem_partX0Star_iff.mp hx).1).2 z hzX hxz
  · have hzY : z ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hzu, hzX]⟩
    have hzero : crossEdgeCount G (partX0Star G X Y) Y = 0 := by
      rw [crossEdgeCount_partX0Star_eq hDCC1 u]
      dsimp only [X, Y] at hY0 ⊢
      rw [hY0, crossEdgeCount_comm, crossEdgeCount_eq_sum_degIn_left, Finset.sum_empty]
    have hpos : 0 < crossEdgeCount G (partX0Star G X Y) Y := by
      rw [crossEdgeCount_def, Finset.card_pos]
      exact ⟨(x, z), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hzY⟩, hxz⟩⟩
    omega

/-- Contradict spectral-radius maximality of `G` by adding edge `a b` inside a block `A`
separated from `B` at at most one vertex, keeping `(G ⊔ edge a b)[A]` `DCC₁`-free. -/
lemma false_of_add_edge_split {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    {a b : V} (hab : a ≠ b) (hnadj : ¬ G.Adj a b) {A B : Set V}
    (hinter : (A ∩ B).Subsingleton) (haA : a ∈ A) (hbA : b ∈ A)
    (hsep : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B))
    (hA : ¬ HasDCC1 ((G ⊔ SimpleGraph.edge a b).induce A)) : False := by
  classical
  let G' : SimpleGraph V := G ⊔ SimpleGraph.edge a b
  have hsep' : ∀ ⦃x y : V⦄, G'.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) := fun {x y} hxy ↦ by
    rcases hxy with hG | he
    · exact hsep hG
    · rw [SimpleGraph.edge_adj] at he
      rcases he with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
      · exact Or.inl ⟨haA, hbA⟩
      · exact Or.inl ⟨hbA, haA⟩
  have hB_eq : G'.induce B = G.induce B := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    change G'.Adj x y ↔ G.Adj x y
    simp only [G', SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    refine ⟨fun h ↦ h.elim id fun ⟨he, _⟩ ↦ ?_, fun h ↦ Or.inl h⟩
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (hinter ⟨haA, hx⟩ ⟨hbA, hy⟩) hab
    · exact absurd (hinter ⟨haA, hy⟩ ⟨hbA, hx⟩) hab
  have hB : ¬ HasDCC1 (G'.induce B) := by
    rw [hB_eq]; exact fun h ↦ hDCC1 (h.of_embedding (.induce B))
  have hG'_not : ¬ HasDCC1 G' := by
    rw [hasDCC1_iff_of_subsingleton_inter hinter hsep']
    exact not_or.mpr ⟨hA, hB⟩
  have hlt := adjSpectralRadius_lt_add_edge hab hnadj (hconn.mono le_sup_left)
  exact absurd (hmax G' inferInstance hG'_not) (not_le_of_gt hlt)

end Helpers

/-! ### 2. Case 1: `5 ≤ |X₀*| + |Y₀|` (`10 ≤ n` and `G ≃g graphK3 n`) -/

section Case1

/-- **Section 4, Case 1**: when `5 ≤ |X₀*| + |Y₀|` in a `DCC₁`-free
spectral-radius maximizer, `10 ≤ Fintype.card V` and `G ≃g graphK3 (Fintype.card V)`. -/
theorem case1_partX0Star_partY0_five_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V)
    (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u : V}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hge : 5 ≤ (partX0Star G (G.neighborFinset u)
        (Finset.univ \ insert u (G.neighborFinset u))).card +
      (partY0 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u))).card) :
    10 ≤ Fintype.card V ∧ Nonempty (G ≃g graphK3 (Fintype.card V)) := by
  classical
  set X := G.neighborFinset u; set Y := Finset.univ \ insert u X
  set X0s := partX0Star G X Y; set Y0 := partY0 G X Y
  set S1 : Finset V := insert u (X0s ∪ Y0)
  have hS1_card : S1.card = 1 + X0s.card + Y0.card := card_insert_X0Star_union_Y0 u
  have hS1_6 : 6 ≤ S1.card := by omega
  let G1 := G.induce (S1 : Set V)
  have hG1_card : Fintype.card (S1 : Set V) = S1.card := Fintype.card_coe S1
  have hDCC1_1 : ¬ HasDCC1 G1 := fun h ↦ hDCC1 (h.of_embedding (.induce _))
  have hG1_le : inducedEdgeCount G S1 ≤ 3 * S1.card - 9 := by
    rw [inducedEdgeCount_eq_card_edgeFinset_induce, ← hG1_card]
    exact card_edgeFinset_le_of_not_hasDCC1 (by omega) hDCC1_1
  have heS1 : inducedEdgeCount G S1 =
      X0s.card + crossEdgeCount G X0s Y0 + inducedEdgeCount G Y0 := by
    have hS1_eq : S1 = ({u} ∪ X0s) ∪ Y0 := by
      ext z; simp [S1]
    have hdisj_uX0 : Disjoint ({u} : Finset V) X0s := Finset.disjoint_singleton_left.mpr fun h ↦
      G.notMem_neighborFinset_self u (mem_partX0_iff.mp (mem_partX0Star_iff.mp h).1).1
    have hdisj_uY0 : Disjoint ({u} : Finset V) Y0 := Finset.disjoint_singleton_left.mpr fun h ↦
      (Finset.mem_sdiff.mp (partY0_subset h)).2 (Finset.mem_insert_self u X)
    have hdisj_X0Y0 : Disjoint X0s Y0 := Finset.disjoint_left.mpr fun z hx hy ↦
      (Finset.mem_sdiff.mp (partY0_subset hy)).2
        (Finset.mem_insert_of_mem (mem_partX0_iff.mp (mem_partX0Star_iff.mp hx).1).1)
    have hdisj_uX0_Y0 : Disjoint ({u} ∪ X0s) Y0 :=
      Finset.disjoint_union_left.mpr ⟨hdisj_uY0, hdisj_X0Y0⟩
    have huu : crossEdgeCount G {u} {u} = 0 := by rw [crossEdgeCount_eq_sum_degIn_left]; simp
    have huX0 : crossEdgeCount G {u} X0s = X0s.card := by
      rw [crossEdgeCount_eq_sum_degIn_left, Finset.sum_singleton, degIn_apply,
        Finset.filter_true_of_mem fun z hz ↦
          (G.mem_neighborFinset u z).mp (mem_partX0_iff.mp (mem_partX0Star_iff.mp hz).1).1]
    have huY0 : crossEdgeCount G {u} Y0 = 0 := by
      rw [crossEdgeCount_eq_sum_degIn_left, Finset.sum_singleton, degIn_eq_zero_iff]
      exact fun y hy huy ↦ (Finset.mem_sdiff.mp (partY0_subset hy)).2
        (Finset.mem_insert_of_mem ((G.mem_neighborFinset u y).mpr huy))
    have hX0X0 : crossEdgeCount G X0s X0s = 0 := by
      rw [crossEdgeCount_eq_sum_degIn_left]
      refine Finset.sum_eq_zero fun a ha ↦ degIn_eq_zero_iff.mpr fun b hb ↦ ?_
      exact degIn_eq_zero_iff.mp (mem_partX0_iff.mp (mem_partX0Star_iff.mp ha).1).2 b
        (mem_partX0_iff.mp (mem_partX0Star_iff.mp hb).1).1
    have h2e : 2 * inducedEdgeCount G S1 =
        2 * X0s.card + 2 * crossEdgeCount G X0s Y0 + 2 * inducedEdgeCount G Y0 := by
      rw [← crossEdgeCount_self_eq_two_mul_inducedEdgeCount, hS1_eq,
        crossEdgeCount_union_left G hdisj_uX0_Y0,
        crossEdgeCount_union_right G ({u} ∪ X0s) hdisj_uX0_Y0,
        crossEdgeCount_union_right G Y0 hdisj_uX0_Y0, crossEdgeCount_union_left G hdisj_uX0,
        crossEdgeCount_union_left G hdisj_uX0, crossEdgeCount_union_right G {u} hdisj_uX0,
        crossEdgeCount_union_right G X0s hdisj_uX0, crossEdgeCount_union_right G Y0 hdisj_uX0,
        huu, huX0, (crossEdgeCount_comm G X0s {u}).trans huX0, huY0,
        (crossEdgeCount_comm G Y0 {u}).trans huY0, hX0X0,
        crossEdgeCount_self_eq_two_mul_inducedEdgeCount, crossEdgeCount_comm G Y0 X0s]
      omega
    omega
  have heq1 :=
    crossEdgeCount_partX0Star_partY0_ge hDCC1 hconn h5 hspec hx_eig (hx_pos u) hx_max hcut
  obtain ⟨hY0_edge, h0p, h1, h2c, hy0p, hy1, hy2p, hy2, hS1_eq_edge⟩ :
      inducedEdgeCount G Y0 = 0 ∧ (partX0Prime G X Y).card = 0 ∧ (partX1 G X).card = 0 ∧
      (partX2Center G X).card = 0 ∧ (partY0Prime G X Y).card = 0 ∧ (partY1 G X Y).card = 0 ∧
      (partY2Prime G X Y).card = 0 ∧ (partY2 G X Y).card = 0 ∧
      inducedEdgeCount G S1 = 3 * S1.card - 9 := by
    dsimp only [X, Y, X0s, Y0] at hS1_card hG1_le heS1 heq1 ⊢
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega⟩
  have hG1_eq : G1.edgeFinset.card = 3 * Fintype.card (S1 : Set V) - 9 := by
    rw [← inducedEdgeCount_eq_card_edgeFinset_induce, hG1_card, hS1_eq_edge]
  have hbip1 : G1.IsBipartite := by
    let A : Set (S1 : Set V) := {z | z.1 ∈ X0s}
    let B : Set (S1 : Set V) := {z | z.1 ∈ insert u Y0}
    refine (IsBipartiteWith.mk (G := G1) (s := A) (t := B)
      (Set.disjoint_left.mpr fun z hzA hzB ↦ ?_) fun z1 z2 hadj ↦ ?_).isBipartite
    · have hzX : z.1 ∈ X := (mem_partX0_iff.mp (mem_partX0Star_iff.mp hzA).1).1
      rcases Finset.mem_insert.mp hzB with hzu | hzY0
      · exact G.notMem_neighborFinset_self u (by rw [hzu] at hzX; exact hzX)
      · exact (Finset.mem_sdiff.mp (partY0_subset hzY0)).2 (Finset.mem_insert_of_mem hzX)
    · have hmem : ∀ z : (S1 : Set V), z.1 ∈ X0s ∨ z.1 ∈ insert u Y0 := fun z ↦ by
        rcases Finset.mem_insert.mp z.2 with hzu | hXY
        · exact .inr (hzu ▸ Finset.mem_insert_self u Y0)
        · rcases Finset.mem_union.mp hXY with hx | hy
          · exact .inl hx
          · exact .inr (Finset.mem_insert_of_mem hy)
      have hn_adj_uY0 : ∀ {a b : V}, a ∈ insert u Y0 → b ∈ insert u Y0 → ¬ G.Adj a b :=
        fun {a b} ha hb hab ↦ by
          rcases Finset.mem_insert.mp ha with rfl | haY <;>
            rcases Finset.mem_insert.mp hb with rfl | hbY
          · exact G.loopless.irrefl _ hab
          · exact (Finset.mem_sdiff.mp (partY0_subset hbY)).2
              (Finset.mem_insert_of_mem ((G.mem_neighborFinset a b).mpr hab))
          · exact (Finset.mem_sdiff.mp (partY0_subset haY)).2
              (Finset.mem_insert_of_mem ((G.mem_neighborFinset b a).mpr hab.symm))
          · exact not_adj_of_inducedEdgeCount_eq_zero hY0_edge haY hbY hab
      rcases hmem z1 with h1X | h1B <;> rcases hmem z2 with h2X | h2B
      · exact absurd hadj (degIn_eq_zero_iff.mp
          (mem_partX0_iff.mp (mem_partX0Star_iff.mp h1X).1).2
          z2.1 (mem_partX0_iff.mp (mem_partX0Star_iff.mp h2X).1).1)
      · exact .inl ⟨h1X, h2B⟩
      · exact .inr ⟨h1B, h2X⟩
      · exact absurd hadj (hn_adj_uY0 h1B h2B)
  obtain ⟨φ1⟩ := (card_edgeFinset_eq_iff_iso_graphK3_of_isBipartite
    (by rw [hG1_card]; exact hS1_6 : 6 ≤ Fintype.card (S1 : Set V)) hDCC1_1 hbip1).mp hG1_eq
  obtain ⟨h0p_e, h1_e, h2_e, hy0p_e, hy1_e, hy2p_e, hy2_e⟩ :=
    parts_empty_of_sum_zero hDCC1 u h0p h1 h2c hy0p hy1 hy2p hy2
  have hmem_iff :=
    notMem_partX3_iff_mem_union_X0Star_Y0 u h0p_e h1_e h2_e hy0p_e hy1_e hy2p_e hy2_e
  let eNot3 : G.induce {z : V | z ∉ partX3 G X} ≃g graphK3 (Fintype.card (S1 : Set V)) :=
    ({ toFun := fun ⟨z, hz⟩ ↦ ⟨z, (hmem_iff z).mp hz⟩
       invFun := fun ⟨z, hz⟩ ↦ ⟨z, (hmem_iff z).mpr hz⟩
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl
       map_rel_iff' := Iff.rfl } : G.induce {z : V | z ∉ partX3 G X} ≃g G1).trans φ1
  let m := Fintype.card (S1 : Set V)
  have hm6 : 6 ≤ m := by change 6 ≤ Fintype.card (S1 : Set V); rw [hG1_card]; exact hS1_6
  let u' : {z : V | z ∉ partX3 G X} :=
    ⟨u, fun h ↦ G.notMem_neighborFinset_self u (mem_partX3_iff.mp h).1⟩
  by_cases hX3 : (partX3 G (G.neighborFinset u)).Nonempty
  · obtain ⟨hr, hcardV, _⟩ :=
      (iso_windmill_or_coalesce_of_induce_not_mem_partX3 hDCC1 hconn hcut eNot3 rfl).2 hX3
    have hm_card : Fintype.card (Fin 3 ⊕ Fin (m - 3)) = m := card_graphK3_vertex (by omega)
    rw [hm_card] at hcardV
    let n := Fintype.card V; let r := (partX3 G (G.neighborFinset u)).card / 3
    have hnr : n = 3 * r + m := hcardV
    have hn_lo : 3 * r + 6 ≤ n := by omega
    rcases hv0 : eNot3 u' with i0 | j0
    · let sw := Equiv.swap i0 (0 : Fin 3)
      let σ : graphK3 m ≃g completeBipartiteGraph (Fin 3) (Fin (n - 3 * r - 3)) :=
        { toEquiv := Equiv.sumCongr sw (finCongr (by omega))
          map_rel_iff' := by rintro (a | b) (a' | b') <;> simp }
      have hσ : (eNot3.trans σ) u' = Sum.inl 0 := by
        simp only [RelIso.trans_apply, hv0]; exact congrArg Sum.inl (Equiv.swap_apply_left i0 0)
      obtain ⟨_, _, ⟨hiso⟩⟩ :=
        (iso_windmill_or_coalesce_of_induce_not_mem_partX3 hDCC1 hconn hcut
          (eNot3.trans σ) hσ).2 hX3
      have hlt : G.adjSpectralRadius < (graphK3 n).adjSpectralRadius := by
        rw [hiso.adjSpectralRadius_eq, ← adjSpectralRadius_congr_graph (graphH_def n r)]
        exact adjSpectralRadius_graphH_lt_graphK3 hr (by omega)
      exact False.elim (false_of_lt_adjSpectralRadius_of_card_eq hmax
        (card_graphK3_vertex (by omega)) (not_hasDCC1_graphK3 n) hlt)
    · let jZero : Fin (m - 3) := ⟨0, by omega⟩
      let jZero' : Fin (n - 3 * r - 3) := ⟨0, by omega⟩
      let sw := Equiv.swap j0 jZero
      let σ : graphK3 m ≃g completeBipartiteGraph (Fin 3) (Fin (n - 3 * r - 3)) :=
        { toEquiv := Equiv.sumCongr (Equiv.refl (Fin 3)) (sw.trans (finCongr (by omega)))
          map_rel_iff' := by rintro (a | b) (a' | b') <;> simp }
      have hσ : (eNot3.trans σ) u' = Sum.inr jZero' := by
        simp only [RelIso.trans_apply, hv0]
        exact congrArg Sum.inr (Fin.ext (by
          change ((finCongr (by omega : m - 3 = n - 3 * r - 3)) (sw j0)).1 = jZero'.1
          simp [sw, jZero, jZero']))
      obtain ⟨_, _, ⟨hiso⟩⟩ :=
        (iso_windmill_or_coalesce_of_induce_not_mem_partX3 hDCC1 hconn hcut
          (eNot3.trans σ) hσ).2 hX3
      have hlt : G.adjSpectralRadius < (graphK3 n).adjSpectralRadius := by
        rw [hiso.adjSpectralRadius_eq,
          ← adjSpectralRadius_congr_graph (graphHPrime_def n r (by omega))]
        exact adjSpectralRadius_graphHPrime_lt_graphK3 hr hn_lo
      exact False.elim (false_of_lt_adjSpectralRadius_of_card_eq hmax
        (card_graphK3_vertex (by omega)) (not_hasDCC1_graphK3 n) hlt)
  · obtain ⟨hcardV, ⟨hiso⟩⟩ :=
      (iso_windmill_or_coalesce_of_induce_not_mem_partX3 hDCC1 hconn hcut eNot3 rfl).1
        (Finset.not_nonempty_iff_eq_empty.mp hX3)
    have hm_card : Fintype.card (Fin 3 ⊕ Fin (m - 3)) = m := card_graphK3_vertex (by omega)
    rw [hm_card] at hcardV
    let hcast : graphK3 m ≃g graphK3 (Fintype.card V) :=
      { toEquiv := Equiv.sumCongr (Equiv.refl (Fin 3)) (finCongr (by omega))
        map_rel_iff' := by rintro (a | b) (a' | b') <;> simp }
    have hisoV : G ≃g graphK3 (Fintype.card V) := hiso.trans hcast
    refine ⟨?_, ⟨hisoV⟩⟩
    by_contra! hlt10
    have hlt :=
      (adjSpectralRadius_graphK3_lt_graphK11_iff (by omega)).mpr (by omega : Fintype.card V ≤ 9)
    rw [← hisoV.adjSpectralRadius_eq] at hlt
    exact false_of_lt_adjSpectralRadius_of_card_eq hmax (card_graphK11_vertex (by omega))
      (not_hasDCC1_graphK11 _) hlt

end Case1

/-! ### 3. Case 2: `|X₀*| + |Y₀| ≤ 4` and `X₀* ≠ ∅` (`n = 5` and `G ≃g graphF1`) -/

section Case2

/-- Combined `\eqref{eq1}` and cross-edge upper bound for Case 2. -/
lemma case2_crossEdgeCount_eq1_and_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (h5 : 5 ≤ Fintype.card V) (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius)
    {x : V → ℝ} {u : V} (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hxu : 0 < x u) (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    let X0s := partX0Star G X Y; let Y0 := partY0 G X Y
    2 * X0s.card + (partX0Prime G X Y).card + (partX1 G X).card + 2 * (partX2Center G X).card +
      3 * Y0.card + 2 * (partY0Prime G X Y).card + (partY1 G X Y).card +
      (partY2Prime G X Y).card + (partY2 G X Y).card ≤ crossEdgeCount G X0s Y0 + 6 ∧
      crossEdgeCount G X0s Y0 ≤ X0s.card * Y0.card :=
  ⟨crossEdgeCount_partX0Star_partY0_ge hDCC1 hconn h5 hspec hx_eig hxu hx_max hcut,
    crossEdgeCount_le_mul G _ _⟩

/-- Case 2 helper: `|X₀*| = 1` and `1 ≤ |Y₀|` is impossible. -/
lemma case2_card_X0Star_one_Y0_pos_false {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V)
    (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u : V}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hX0s : (partX0Star G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u))).card = 1)
    (hY0 : 1 ≤ (partY0 G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u))).card) : False := by
  classical
  set X := G.neighborFinset u; set Y := Finset.univ \ insert u X
  set X0s := partX0Star G X Y; set Y0 := partY0 G X Y
  obtain ⟨heq1, hcross⟩ :=
    case2_crossEdgeCount_eq1_and_mul hDCC1 hconn h5 hspec hx_eig (hx_pos u) hx_max hcut
  have hcross1 : crossEdgeCount G X0s Y0 ≤ Y0.card := by
    rw [hX0s, one_mul] at hcross; exact hcross
  have hrem : (partX0Prime G X Y).card + (partX1 G X).card + 2 * (partX2Center G X).card +
      2 * (partY0Prime G X Y).card + (partY1 G X Y).card + (partY2Prime G X Y).card +
      (partY2 G X Y).card ≤ 2 := by
    dsimp only [X, Y, X0s, Y0] at heq1 hcross1 hX0s hY0 ⊢; omega
  have hY0p : partY0Prime G X Y = ∅ := by
    by_contra hne
    obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨v, hv, _, _, _, _, x', hx', _⟩ := by
      simpa only [mem_partY0Prime_iff, mem_partYOf_iff] using hw
    have hx'p : x' ∈ partX0Prime G X Y := mem_partX0Prime_iff.mpr ⟨v, hv, hx'⟩
    have h0p_pos := Finset.card_pos.mpr ⟨x', hx'p⟩
    have hy0p_pos := Finset.card_pos.mpr ⟨w, hw⟩
    dsimp only [X, Y] at hrem h0p_pos hy0p_pos; omega
  have hY1 : partY1 G X Y = ∅ := by
    by_contra hne
    obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨_, v, hv1, _⟩ := mem_partY1_iff.mp hw
    obtain ⟨k, hk⟩ := two_dvd_card_partX1 G X
    have hk_pos : 1 ≤ k := by
      have hpos : 0 < (partX1 G X).card := Finset.card_pos.mpr ⟨v, hv1⟩
      omega
    have hy1_pos := Finset.card_pos.mpr ⟨w, hw⟩
    dsimp only [X, Y] at hrem hk hy1_pos; omega
  have hY2p : partY2Prime G X Y = ∅ := by
    by_contra hne
    obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨_, c, hcC, _⟩ := mem_partY2Prime_iff.mp hw
    have hc_pos := Finset.card_pos.mpr ⟨c, hcC⟩
    have hy2p_pos := Finset.card_pos.mpr ⟨w, hw⟩
    dsimp only [X, Y] at hrem hc_pos hy2p_pos; omega
  have hY2 : partY2 G X Y = ∅ := by
    by_contra hne
    obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨_, v, hvP2, _⟩ := mem_partY2_iff.mp hw
    obtain ⟨_, _, c, hcC, _⟩ := mem_partX2PendantTwo_iff.mp hvP2
    have hc_pos := Finset.card_pos.mpr ⟨c, hcC⟩
    have hy2_pos := Finset.card_pos.mpr ⟨w, hw⟩
    dsimp only [X, Y] at hrem hc_pos hy2_pos; omega
  have hY_eq : Y = Y0 := by
    have hU := partY_union_eq G X Y
    dsimp only [X, Y, Y0] at hY0p hY1 hY2p hY2 hU ⊢
    rw [hY0p, hY1, hY2p, hY2] at hU
    simpa only [Finset.union_empty] using hU.symm
  obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hX0s
  have hx₀_mem : x₀ ∈ X0s := hx₀_eq ▸ Finset.mem_singleton_self x₀
  have hx₀X : x₀ ∈ X := (mem_partX0_iff.mp (mem_partX0Star_iff.mp hx₀_mem).1).1
  have hx₀u : x₀ ≠ u := ((G.mem_neighborFinset u x₀).mp hx₀X).ne.symm
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < Y0.card)
  have hwx₀ : w ≠ x₀ := fun h ↦
    (Finset.mem_sdiff.mp (partY0_subset hw)).2 (Finset.mem_insert_of_mem (h ▸ hx₀X))
  obtain ⟨P, _, hx₀P⟩ := exists_path_avoiding_of_not_isCutVertex hconn (hcut x₀ hx₀u) hwx₀ hx₀u.symm
  have kill : ∀ {a b : V} (p : G.Walk a b), b = u → a ∈ Y0 → x₀ ∉ p.support → False := by
    intro a b p hbu ha hp
    induction p with
    | nil =>
      subst hbu
      exact (Finset.mem_sdiff.mp (partY0_subset ha)).2 (Finset.mem_insert_self _ X)
    | @cons a b' _ hadj q ih =>
      have hb_mem := adj_mem_partX0Star_or_partY_of_mem_partY0 hDCC1 hconn hcut ha hadj
      change b' ∈ X0s ∪ Y at hb_mem
      rw [hx₀_eq, hY_eq, Finset.mem_union, Finset.mem_singleton] at hb_mem
      have hbx₀ : b' ≠ x₀ := fun h ↦
        hp (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (h ▸ q.start_mem_support))
      exact ih hbu (hb_mem.resolve_left hbx₀) fun hm ↦ hp (by simp [hm])
  exact kill P rfl hw hx₀P

private lemma adj_of_five_parts_helper {V : Type*} {G : SimpleGraph V}
    (u x₁ x₂ w₁ w₂ : V) (hnd : [u, x₁, x₂, w₁, w₂].Nodup)
    (hux1 : G.Adj u x₁) (hux2 : G.Adj u x₂) (hnuw1 : ¬ G.Adj u w₁) (hnuw2 : ¬ G.Adj u w₂)
    (hnx12 : ¬ G.Adj x₁ x₂) (hx1w1 : G.Adj x₁ w₁) (hx1w2 : G.Adj x₁ w₂)
    (hx2w1 : G.Adj x₂ w₁) (hx2w2 : G.Adj x₂ w₂) :
    let f : Fin 5 → V | 0 => u | 1 => x₁ | 2 => x₂ | 3 => w₁ | 4 => w₂
    Function.Injective f ∧
      ((G.Adj w₁ w₂ → ∀ a b : Fin 5, G.Adj (f a) (f b) ↔ graphK23PlusEdge.Adj a b) ∧
       (¬ G.Adj w₁ w₂ →
         let g : Fin 3 ⊕ Fin (5 - 3) → V
           | .inl 0 => u | .inl 1 => w₁ | .inl 2 => w₂ | .inr 0 => x₁ | .inr 1 => x₂
         Function.Injective g ∧
           ∀ a b : Fin 3 ⊕ Fin (5 - 3), G.Adj (g a) (g b) ↔ (graphK3 5).Adj a b)) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  have hnw1u : ¬ G.Adj w₁ u := fun h ↦ hnuw1 h.symm
  have hnw2u : ¬ G.Adj w₂ u := fun h ↦ hnuw2 h.symm
  have hnx21 : ¬ G.Adj x₂ x₁ := fun h ↦ hnx12 h.symm
  let f : Fin 5 → V | 0 => u | 1 => x₁ | 2 => x₂ | 3 => w₁ | 4 => w₂
  have hf_inj : Function.Injective f := by
    intro a b hab; fin_cases a <;> fin_cases b <;> dsimp [f] at hab <;>
      first | rfl | exact absurd hab (by tauto)
  refine ⟨hf_inj, fun hww a b ↦ ?_, fun hnww ↦ ⟨?_, fun a b ↦ ?_⟩⟩
  · fin_cases a <;> fin_cases b <;>
      simp [graphK23PlusEdge_adj, hux1, hux2, hux1.symm, hux2.symm,
        hnuw1, hnuw2, hnw1u, hnw2u, hnx12, hnx21, hx1w1, hx1w2, hx2w1, hx2w2,
        hx1w1.symm, hx1w2.symm, hx2w1.symm, hx2w2.symm, hww, hww.symm]
  · intro a b hab
    rcases a with a | a <;> rcases b with b | b <;>
      fin_cases a <;> fin_cases b <;> dsimp at hab <;>
      first | rfl | exact absurd hab (by tauto)
  · have hnww' : ¬ G.Adj w₂ w₁ := fun h ↦ hnww h.symm
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [graphK3_adj, hux1, hux2, hux1.symm, hux2.symm,
        hnuw1, hnuw2, hnw1u, hnw2u, hnx12, hnx21, hx1w1, hx1w2, hx2w1, hx2w2,
        hx1w1.symm, hx1w2.symm, hx2w1.symm, hx2w2.symm, hnww, hnww']

/-- Case 2(a): `|X₀*| = 2` and `|Y₀| = 2` is impossible. -/
lemma case2a_two_two_false {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V)
    (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u : V}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hX0s : (partX0Star G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u))).card = 2)
    (hY0 : (partY0 G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u))).card = 2) : False := by
  classical
  set X := G.neighborFinset u; set Y := Finset.univ \ insert u X
  set X0s := partX0Star G X Y; set Y0 := partY0 G X Y
  obtain ⟨heq1, hcross⟩ :=
    case2_crossEdgeCount_eq1_and_mul hDCC1 hconn h5 hspec hx_eig (hx_pos u) hx_max hcut
  have hcross4 : crossEdgeCount G X0s Y0 ≤ 4 := by
    rw [hX0s, hY0] at hcross; exact hcross
  obtain ⟨h0p, h1, h2c, hy0p, hy1, hy2p, hy2, hcross4_eq⟩ :
      (partX0Prime G X Y).card = 0 ∧ (partX1 G X).card = 0 ∧ (partX2Center G X).card = 0 ∧
      (partY0Prime G X Y).card = 0 ∧ (partY1 G X Y).card = 0 ∧ (partY2Prime G X Y).card = 0 ∧
      (partY2 G X Y).card = 0 ∧ crossEdgeCount G X0s Y0 = 4 := by
    dsimp only [X, Y, X0s, Y0] at heq1 hcross4 hX0s hY0 ⊢
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hcross_eq : crossEdgeCount G X0s Y0 = X0s.card * Y0.card := by
    dsimp only [X0s, Y0]; rw [hX0s, hY0]; exact hcross4_eq
  obtain ⟨h0p_e, h1_e, h2_e, hy0p_e, hy1_e, hy2p_e, hy2_e⟩ :=
    parts_empty_of_sum_zero hDCC1 u h0p h1 h2c hy0p hy1 hy2p hy2
  have hmem_iff :=
    notMem_partX3_iff_mem_union_X0Star_Y0 u h0p_e h1_e h2_e hy0p_e hy1_e hy2p_e hy2_e
  obtain ⟨x₁, x₂, hx12, hx_eq⟩ := Finset.card_eq_two.mp hX0s
  obtain ⟨w₁, w₂, hw12, hw_eq⟩ := Finset.card_eq_two.mp hY0
  have hx₁m : x₁ ∈ X0s := hx_eq ▸ Finset.mem_insert_self _ _
  have hx₂m : x₂ ∈ X0s := hx_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hw₁m : w₁ ∈ Y0 := hw_eq ▸ Finset.mem_insert_self _ _
  have hw₂m : w₂ ∈ Y0 := hw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hx₁X : x₁ ∈ X := (mem_partX0_iff.mp (mem_partX0Star_iff.mp hx₁m).1).1
  have hx₂X : x₂ ∈ X := (mem_partX0_iff.mp (mem_partX0Star_iff.mp hx₂m).1).1
  have hw₁Y : w₁ ∈ Y := partY0_subset hw₁m
  have hw₂Y : w₂ ∈ Y := partY0_subset hw₂m
  have hux₁ : G.Adj u x₁ := (G.mem_neighborFinset u x₁).mp hx₁X
  have hux₂ : G.Adj u x₂ := (G.mem_neighborFinset u x₂).mp hx₂X
  have hnuw₁ : ¬ G.Adj u w₁ := fun h ↦
    (Finset.mem_sdiff.mp hw₁Y).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset u w₁).mpr h))
  have hnuw₂ : ¬ G.Adj u w₂ := fun h ↦
    (Finset.mem_sdiff.mp hw₂Y).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset u w₂).mpr h))
  have hnx12 : ¬ G.Adj x₁ x₂ :=
    degIn_eq_zero_iff.mp (mem_partX0_iff.mp (mem_partX0Star_iff.mp hx₁m).1).2 x₂ hx₂X
  have hx1w1 : G.Adj x₁ w₁ := adj_of_crossEdgeCount_eq_mul hcross_eq hx₁m hw₁m
  have hx1w2 : G.Adj x₁ w₂ := adj_of_crossEdgeCount_eq_mul hcross_eq hx₁m hw₂m
  have hx2w1 : G.Adj x₂ w₁ := adj_of_crossEdgeCount_eq_mul hcross_eq hx₂m hw₁m
  have hx2w2 : G.Adj x₂ w₂ := adj_of_crossEdgeCount_eq_mul hcross_eq hx₂m hw₂m
  have hnd : [u, x₁, x₂, w₁, w₂].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨hux₁.ne, hux₂.ne,
        fun h ↦ (Finset.mem_sdiff.mp hw₁Y).2 (by rw [← h]; exact Finset.mem_insert_self u X),
        fun h ↦ (Finset.mem_sdiff.mp hw₂Y).2 (by rw [← h]; exact Finset.mem_insert_self u X)⟩,
      ⟨hx12, hx1w1.ne, hx1w2.ne⟩, ⟨hx2w1.ne, hx2w2.ne⟩, hw12⟩
  have hmem_z : ∀ z : V, z ∉ partX3 G X ↔ z = u ∨ z = x₁ ∨ z = x₂ ∨ z = w₁ ∨ z = w₂ := fun z ↦ by
    rw [hmem_iff z]
    change z ∈ insert u (X0s ∪ Y0) ↔ _
    rw [hx_eq, hw_eq]
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    tauto
  obtain ⟨hf_inj, hpos, hneg⟩ := adj_of_five_parts_helper u x₁ x₂ w₁ w₂ hnd
    hux₁ hux₂ hnuw₁ hnuw₂ hnx12 hx1w1 hx1w2 hx2w1 hx2w2
  let u' : {z : V | z ∉ partX3 G X} :=
    ⟨u, fun h ↦ G.notMem_neighborFinset_self u (mem_partX3_iff.mp h).1⟩
  by_cases hww : G.Adj w₁ w₂
  · let f : Fin 5 → V | 0 => u | 1 => x₁ | 2 => x₂ | 3 => w₁ | 4 => w₂
    let toF : Fin 5 → {z : V | z ∉ partX3 G X} := fun i ↦ ⟨f i, (hmem_z (f i)).mpr <| by
      fin_cases i <;> simp [f]⟩
    have hbij : Function.Bijective toF :=
      ⟨fun a b h ↦ hf_inj (Subtype.ext_iff.mp h), fun ⟨z, hz⟩ ↦ by
        rcases (hmem_z z).mp hz with rfl | rfl | rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]⟩
    let eH : G.induce {z : V | z ∉ partX3 G X} ≃g graphK23PlusEdge :=
      isoInduceBijSymm toF hbij (hpos hww)
    have heH : eH u' = 0 := isoInduceBijSymm_anchor toF hbij (hpos hww) 0
    obtain ⟨h0, hne⟩ := iso_windmill_or_coalesce_of_induce_not_mem_partX3 hDCC1 hconn hcut eH heH
    by_cases hX3 : (partX3 G (G.neighborFinset u)).Nonempty
    · obtain ⟨hr, hcardV, ⟨hiso⟩⟩ := hne hX3
      rw [Fintype.card_fin] at hcardV
      let r := (partX3 G (G.neighborFinset u)).card / 3
      have hlt : G.adjSpectralRadius < (graphK3 (5 + 3 * r)).adjSpectralRadius := by
        rw [hiso.adjSpectralRadius_eq, ← adjSpectralRadius_congr_graph (graphHPlus_def r)]
        exact adjSpectralRadius_graphHPlus_lt_graphK3 hr
      exact false_of_lt_adjSpectralRadius_of_card_eq hmax
        (by rw [card_graphK3_vertex (by omega)]; omega) (not_hasDCC1_graphK3 _) hlt
    · obtain ⟨hcardV, ⟨hiso⟩⟩ := h0 (Finset.not_nonempty_iff_eq_empty.mp hX3)
      rw [Fintype.card_fin] at hcardV
      have hspec5 := hspec
      rw [hcardV] at hspec5
      have hlt := adjSpectralRadius_graphK23PlusEdge_lt_dcc1SpectralBound_five
      rw [← hiso.adjSpectralRadius_eq] at hlt
      linarith
  · obtain ⟨hg_inj, hg_adj⟩ := hneg hww
    let g : Fin 3 ⊕ Fin (5 - 3) → V
      | .inl 0 => u | .inl 1 => w₁ | .inl 2 => w₂ | .inr 0 => x₁ | .inr 1 => x₂
    let toF : Fin 3 ⊕ Fin (5 - 3) → {z : V | z ∉ partX3 G X} := fun i ↦
      ⟨g i, (hmem_z (g i)).mpr <| by rcases i with i | i <;> fin_cases i <;> simp [g]⟩
    have hbij : Function.Bijective toF :=
      ⟨fun a b h ↦ hg_inj (Subtype.ext_iff.mp h), fun ⟨z, hz⟩ ↦ by
        rcases (hmem_z z).mp hz with rfl | rfl | rfl | rfl | rfl
        exacts [⟨.inl 0, rfl⟩, ⟨.inr 0, rfl⟩, ⟨.inr 1, rfl⟩, ⟨.inl 1, rfl⟩, ⟨.inl 2, rfl⟩]⟩
    let eH : G.induce {z : V | z ∉ partX3 G X} ≃g graphK3 5 :=
      isoInduceBijSymm toF hbij hg_adj
    have heH : eH u' = Sum.inl 0 :=
      isoInduceBijSymm_anchor toF hbij hg_adj (Sum.inl 0)
    by_cases hX3 : (partX3 G (G.neighborFinset u)).Nonempty
    · obtain ⟨hr, hcardV, _⟩ :=
        (iso_windmill_or_coalesce_of_induce_not_mem_partX3 hDCC1 hconn hcut eH heH).2 hX3
      rw [card_graphK3_vertex (by omega)] at hcardV
      let r := (partX3 G (G.neighborFinset u)).card / 3
      let σ : graphK3 5 ≃g completeBipartiteGraph (Fin 3) (Fin (Fintype.card V - 3 * r - 3)) :=
        { toEquiv := Equiv.sumCongr (Equiv.refl (Fin 3)) (finCongr (by omega))
          map_rel_iff' := by rintro (a | b) (a' | b') <;> simp }
      have hσ : (eH.trans σ) u' = Sum.inl 0 := by simp [σ, heH]
      obtain ⟨_, _, ⟨hiso⟩⟩ :=
        (iso_windmill_or_coalesce_of_induce_not_mem_partX3 hDCC1 hconn hcut
          (eH.trans σ) hσ).2 hX3
      have hlt : G.adjSpectralRadius < (graphK3 (Fintype.card V)).adjSpectralRadius := by
        rw [hiso.adjSpectralRadius_eq,
          ← adjSpectralRadius_congr_graph (graphH_def (Fintype.card V) r)]
        exact adjSpectralRadius_graphH_lt_graphK3 hr (by omega)
      exact false_of_lt_adjSpectralRadius_of_card_eq hmax (card_graphK3_vertex (by omega))
        (not_hasDCC1_graphK3 _) hlt
    · obtain ⟨hcardV, ⟨hiso⟩⟩ :=
        (iso_windmill_or_coalesce_of_induce_not_mem_partX3 hDCC1 hconn hcut eH heH).1
          (Finset.not_nonempty_iff_eq_empty.mp hX3)
      rw [card_graphK3_vertex (by omega)] at hcardV
      have hspec5 := hspec
      rw [hcardV] at hspec5
      have hlt := adjSpectralRadius_graphK3_five_lt_dcc1SpectralBound_five
      rw [← hiso.adjSpectralRadius_eq] at hlt
      linarith

/-- Case 2(b): `2 ≤ |X₀*|` and `|Y₀| = 1` is impossible. -/
lemma case2b_two_or_three_one_false {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V)
    (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u : V}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hX0s_lo : 2 ≤ (partX0Star G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u))).card)
    (hY0 : (partY0 G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u))).card = 1) : False := by
  classical
  set X := G.neighborFinset u; set Y := Finset.univ \ insert u X
  set X0s := partX0Star G X Y; set Y0 := partY0 G X Y
  obtain ⟨heq1, hcross⟩ :=
    case2_crossEdgeCount_eq1_and_mul hDCC1 hconn h5 hspec hx_eig (hx_pos u) hx_max hcut
  have hcross1 : crossEdgeCount G X0s Y0 ≤ X0s.card := by
    rw [hY0, mul_one] at hcross; exact hcross
  obtain ⟨k, hk⟩ := two_dvd_card_partX1 G X
  have h1c_zero : (partX1 G X).card = 0 := by
    dsimp only [X, Y, X0s, Y0] at heq1 hcross1 hX0s_lo hY0 hk ⊢; omega
  have h2c_zero : (partX2Center G X).card = 0 := by
    dsimp only [X, Y, X0s, Y0] at heq1 hcross1 hX0s_lo hY0 ⊢; omega
  have h1_e : partX1 G X = ∅ := Finset.card_eq_zero.mp h1c_zero
  have h2c_e : partX2Center G X = ∅ := Finset.card_eq_zero.mp h2c_zero
  obtain ⟨h0p_e, hy0p_e, hy1_e, hy2p_e, hy2_e⟩ :=
    empty_parts_of_partX1_partX2Center_empty u h1_e h2c_e
  have h2_e : partX2 G X = ∅ := by
    have hsum := sum_degIn_partX2Center (isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u)
    change (∑ c ∈ partX2Center G X, degIn G X c) =
      (partX2 G X).card - (partX2Center G X).card at hsum
    dsimp only [X] at h2c_e hsum ⊢
    rw [h2c_e, Finset.sum_empty, Finset.card_empty, Nat.sub_zero] at hsum
    exact Finset.card_eq_zero.mp hsum.symm
  have hmem_iff :=
    notMem_partX3_iff_mem_union_X0Star_Y0 u h0p_e h1_e h2_e hy0p_e hy1_e hy2p_e hy2_e
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hY0
  have hwY : w ∈ Y := partY0_subset (hw_eq ▸ Finset.mem_singleton_self w)
  have hwu : w ≠ u := fun h ↦ (Finset.mem_sdiff.mp hwY).2 (h ▸ Finset.mem_insert_self u X)
  have hnuw : ¬ G.Adj u w := fun h ↦
    (Finset.mem_sdiff.mp hwY).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset u w).mpr h))
  let A : Set V := {z : V | z ∉ partX3 G X}
  let B : Set V := {z : V | z = u ∨ z ∈ partX3 G X}
  have huA : u ∈ A := fun h ↦ G.notMem_neighborFinset_self u (mem_partX3_iff.mp h).1
  have hwA : w ∈ A := fun h ↦
    (Finset.mem_sdiff.mp hwY).2 (Finset.mem_insert_of_mem (mem_partX3_iff.mp h).1)
  have hinter : (A ∩ B).Subsingleton := by
    intro a ha b hb
    have hau := ha.2.resolve_right ha.1
    have hbu := hb.2.resolve_right hb.1
    exact hau.trans hbu.symm
  have hsep : ∀ ⦃a b : V⦄, G.Adj a b → (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B) := fun a b hab ↦ by
    by_cases ha3 : a ∈ partX3 G X
    · exact Or.inr ⟨Or.inr ha3, adj_mem_insert_partX3_of_mem_partX3 hDCC1 hconn hcut ha3 hab⟩
    · by_cases hb3 : b ∈ partX3 G X
      · exact Or.inr
          ⟨adj_mem_insert_partX3_of_mem_partX3 hDCC1 hconn hcut hb3 hab.symm, Or.inr hb3⟩
      · exact Or.inl ⟨ha3, hb3⟩
  refine false_of_add_edge_split hDCC1 hconn hmax hwu.symm hnuw hinter huA hwA hsep ?_
  have hin_eq : ∀ z : V, z ∈ A → z ≠ u → z ≠ w → z ∈ X0s := fun z hz hzu hzw ↦ by
    have hm := (hmem_iff z).mp hz
    change z ∈ insert u (X0s ∪ Y0) at hm
    rw [hw_eq] at hm
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hm
    rcases hm with rfl | hX0 | rfl
    · exact absurd rfl hzu
    · exact hX0
    · exact absurd rfl hzw
  have haw_ne : (⟨u, huA⟩ : A) ≠ ⟨w, hwA⟩ := fun h ↦ hwu (Subtype.mk.inj h).symm
  refine not_hasDCC1_of_indep_sdiff_pair haw_ne fun a b hau hbu haw hbw hadj ↦ ?_
  have ha0 : a.1 ∈ X0s :=
    hin_eq a.1 a.2 (fun h ↦ hau (Subtype.ext h)) (fun h ↦ hbu (Subtype.ext h))
  have hb0 : b.1 ∈ X0s :=
    hin_eq b.1 b.2 (fun h ↦ haw (Subtype.ext h)) (fun h ↦ hbw (Subtype.ext h))
  change (G ⊔ SimpleGraph.edge u w).Adj a.1 b.1 at hadj
  rcases hadj with hG | he
  · exact degIn_eq_zero_iff.mp (mem_partX0_iff.mp (mem_partX0Star_iff.mp ha0).1).2 b.1
      (mem_partX0_iff.mp (mem_partX0Star_iff.mp hb0).1).1 hG
  · rw [SimpleGraph.edge_adj] at he
    rcases he.1 with ⟨ha_eq, _⟩ | ⟨ha_eq, _⟩
    · exact hau (Subtype.ext ha_eq)
    · exact hbu (Subtype.ext ha_eq)

/-- Case 2(c) with `2 ≤ |X₀*|`: impossible via adding an edge inside `X₀*`. -/
lemma case2c_partX0Star_two_or_three_false {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius) {u : V}
    (hX0s : 2 ≤ (partX0Star G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u))).card)
    (hY0 : partY0 G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u)) = ∅) : False := by
  classical
  set X := G.neighborFinset u; set Y := Finset.univ \ insert u X
  set X0s := partX0Star G X Y
  obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < X0s.card)
  have hx₂X : x₂ ∈ X := (mem_partX0_iff.mp (mem_partX0Star_iff.mp hx₂).1).1
  have hux₂ : u ≠ x₂ := ((G.mem_neighborFinset u x₂).mp hx₂X).ne
  have hx₁_adj : ∀ {z : V}, G.Adj x₁ z → z = u :=
    fun h ↦ adj_eq_u_of_mem_partX0Star_of_partY0_empty hDCC1 hY0 hx₁ h
  have hx₂_adj : ∀ {z : V}, G.Adj x₂ z → z = u :=
    fun h ↦ adj_eq_u_of_mem_partX0Star_of_partY0_empty hDCC1 hY0 hx₂ h
  have hn12 : ¬ G.Adj x₁ x₂ := fun h ↦ hux₂ (hx₁_adj h).symm
  let S : Finset V := {u, x₁, x₂}
  let A : Set V := (S : Set V)
  let B : Set V := {z : V | z ≠ x₁ ∧ z ≠ x₂}
  have huA : u ∈ A := Finset.mem_insert_self u _
  have hx₁A : x₁ ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self x₁ _)
  have hx₂A : x₂ ∈ A :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂))
  have hinter : (A ∩ B).Subsingleton := by
    intro a ha b hb
    have ha' : a ∈ S := ha.1; have hb' : b ∈ S := hb.1
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha' hb'
    have hau : a = u := ha'.elim id fun h ↦ h.elim (absurd · ha.2.1) (absurd · ha.2.2)
    have hbu : b = u := hb'.elim id fun h ↦ h.elim (absurd · hb.2.1) (absurd · hb.2.2)
    exact hau.trans hbu.symm
  have hsep : ∀ ⦃a b : V⦄, G.Adj a b → (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B) := fun a b hab ↦ by
    by_cases ha1 : a = x₁
    · subst ha1; exact Or.inl ⟨hx₁A, (hx₁_adj hab).symm ▸ huA⟩
    · by_cases ha2 : a = x₂
      · subst ha2; exact Or.inl ⟨hx₂A, (hx₂_adj hab).symm ▸ huA⟩
      · by_cases hb1 : b = x₁
        · subst hb1; exact Or.inl ⟨(hx₁_adj hab.symm).symm ▸ huA, hx₁A⟩
        · by_cases hb2 : b = x₂
          · subst hb2; exact Or.inl ⟨(hx₂_adj hab.symm).symm ▸ huA, hx₂A⟩
          · exact Or.inr ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
  refine false_of_add_edge_split hDCC1 hconn hmax hx12 hn12 hinter hx₁A hx₂A hsep ?_
  refine not_hasDCC1_of_card_le_four ?_
  have hcardA : Fintype.card A = S.card := Fintype.card_ofFinset S fun _ ↦ Iff.rfl
  have h3 : S.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
  omega

end Case2

end Papers.arxiv_2406_17820

end
