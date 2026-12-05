module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anita Lande and Anil Khairnar,
   "Generalized zero-divisor graph of *-rings", arXiv:2403.10161 (2024-03-15),
   https://arxiv.org/abs/2403.10161. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.PseudoCographsPolar.Cograph
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2403_10161.Defs
public import Papers.arxiv_2403_10161.Neighborhoods

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Papers.arxiv_2403_10161.Diameter

/-!
# Generalized Zero-Divisor Graphs: Girth, Generalized Joins, and Finiteness

Formalization of Proposition `\label{prop 1}`, the generalized join decomposition of
$\Gamma'(M_2(F))$, and the finite-degree finiteness lemma from Section 2 of Anita Lande and
Anil Khairnar, *Generalized zero-divisor graph of $*$-rings*
(`Generalized_zero_divisor_graph_of_star_rings.tex`,
`arXiv:2403.10161`), strictly inside `namespace Papers.arxiv_2403_10161`:

## Main declarations

* Girth trichotomy:
  `Papers.arxiv_2403_10161.egirth_genZeroDivisorGraph_mem_three_four_top`,
  `Papers.arxiv_2403_10161.girth_genZeroDivisorGraph_mem_three_four_zero`.
* Generalized join decomposition of $\Gamma'(M_2(F))$ (`lines 267–307`):
  `Papers.arxiv_2403_10161.generalizedJoin`,
  `Papers.arxiv_2403_10161.sigmaLexBoolTopIsoJoin`,
  `Papers.arxiv_2403_10161.genZeroDivisorGraphMatrixTwoIsoJoin`,
  `Papers.arxiv_2403_10161.genZeroDivisorGraphMatrixTwoIsoSigmaLex`,
  `Papers.arxiv_2403_10161.card_nonNilpotent_nonZeroTwoSidedZeroDivisors_mat_two_zmod_two`,
  `Papers.arxiv_2403_10161.card_isNilpotent_nonZeroTwoSidedZeroDivisors_mat_two_zmod_two`.
* Finite-degree finiteness (`lines 311–316`, repaired):
  `Papers.arxiv_2403_10161.finite_of_finite_neighborSet_genZeroDivisorGraph`.

## Formalization Notes

1. The finite-degree finiteness lemma (`lines 311–316`) omits nonemptiness of $Z^*(R)$ (failing
   for infinite integral domains such as $\mathbb{Z}$) and does not account for noncommutative
   star-order reversal in the proof.
-/

public section

universe u

namespace Papers.arxiv_2403_10161

open SimpleGraph

/-! ### 1. Girth Trichotomy for Finite $*$-Rings -/

section PropOneGirth

private lemma isAcyclic_of_forall_not_adj_ne {V : Type*} {G : SimpleGraph V} (u : V)
    (h : ∀ a b : V, a ≠ u → b ≠ u → ¬ G.Adj a b) : G.IsAcyclic := by
  intro v p hp
  have hlen : 3 ≤ p.length := hp.three_le_length
  have h01 : G.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
  have h12 : G.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (by omega)
  have h23 : G.Adj (p.getVert 2) (p.getVert 3) := p.adj_getVert_succ (by omega)
  have hne02 : p.getVert 0 ≠ p.getVert 2 := fun heq ↦ by
    have := hp.getVert_injOn' (Nat.zero_le _) (show 2 ≤ p.length - 1 by omega) heq; omega
  have hne13 : p.getVert 1 ≠ p.getVert 3 := fun heq ↦ by
    have := hp.getVert_injOn ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ heq; omega
  have hu01 : p.getVert 0 = u ∨ p.getVert 1 = u := by
    by_contra hne; push Not at hne; exact h _ _ hne.1 hne.2 h01
  rcases hu01 with rfl | rfl
  · exact h _ _ h01.ne.symm hne02.symm h12
  · exact h _ _ h12.ne.symm hne13.symm h23

private lemma egirth_eq_three_or_top_of_isUniversal {V : Type*} {G : SimpleGraph V} {u : V}
    (hu : G.IsUniversal u) : G.egirth = 3 ∨ G.egirth = ⊤ := by
  by_cases hex : ∃ a b : V, a ≠ u ∧ b ≠ u ∧ G.Adj a b
  · obtain ⟨a, b, hau, hbu, hab⟩ := hex
    exact Or.inl (egirth_eq_three_of_triangle (hu hau.symm) hab (hu hbu.symm).symm)
  · push Not at hex
    exact Or.inr (isAcyclic_of_forall_not_adj_ne u hex).egirth_eq_top

private lemma egirth_mem_three_four_of_fourCycle {V : Type*} {G : SimpleGraph V}
    {v₁ v₂ v₃ v₄ : V} (hne13 : v₁ ≠ v₃) (hne24 : v₂ ≠ v₄)
    (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄) (h41 : G.Adj v₄ v₁) :
    G.egirth = 3 ∨ G.egirth = 4 := by
  let w : G.Walk v₁ v₁ := Walk.cons h12 (Walk.cons h23 (Walk.cons h34 (Walk.cons h41 Walk.nil)))
  have hw : w.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨Walk.IsPath.mk' (by
      simp [w, Walk.support_cons, h12.ne.symm, h23.ne, h34.ne, h41.ne, hne13.symm, hne24]),
      by simp [w]⟩
  have hle : G.egirth ≤ 4 := by simpa [w] using hw.egirth_le_length
  rcases eq_or_lt_of_le (three_le_egirth (G := G)) with h3 | hlt3
  · exact Or.inl h3.symm
  · exact Or.inr (le_antisymm hle (Order.add_one_le_of_lt hlt3))

@[ext]
private structure piStarVerts {n : ℕ} (F : Fin n → Type u) [∀ i, Zero (F i)] where
  val : ∀ i : Fin n, F i
  exists_ne_zero : ∃ i, val i ≠ 0
  exists_eq_zero : ∃ i, val i = 0

private def piStarGraph {n : ℕ} (F : Fin n → Type u) [∀ i, Zero (F i)] (σ : Fin n → Fin n)
    (hσ : ∀ i, σ (σ i) = i) : SimpleGraph (piStarVerts F) where
  Adj x y := x ≠ y ∧ ∀ i : Fin n, x.val (σ i) = 0 ∨ y.val i = 0
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun i ↦ by
    have hi := h (σ i); rw [hσ] at hi; exact hi.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma piStarGraph_adj {n : ℕ} {F : Fin n → Type u} [∀ i, Zero (F i)]
    {σ : Fin n → Fin n} {hσ : ∀ i, σ (σ i) = i} {x y : piStarVerts F} :
    (piStarGraph F σ hσ).Adj x y ↔ x ≠ y ∧ ∀ i : Fin n, x.val (σ i) = 0 ∨ y.val i = 0 :=
  Iff.rfl

private lemma exists_two_nonzero_of_three_le_card {A : Type*} [Field A] [Finite A]
    (hcard : 3 ≤ Nat.card A) : ∃ a b : A, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := by
  classical
  have := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card] at hcard
  have hs : 1 < (Finset.univ.erase (0 : A)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hs
  rw [Finset.mem_erase] at ha hb
  exact ⟨a, b, ha.1, hb.1, hab⟩

private lemma exists_three_nonzero_of_four_le_card {A : Type*} [Field A] [Finite A]
    (hcard : 4 ≤ Nat.card A) :
    ∃ a b c : A, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  have := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card] at hcard
  have hs : 2 < (Finset.univ.erase (0 : A)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hs
  rw [Finset.mem_erase] at ha hb hc
  exact ⟨a, b, c, ha.1, hb.1, hc.1, hab, hac, hbc⟩

private lemma eq_one_of_card_le_two {A : Type*} [Field A] [Finite A] (hcard : Nat.card A ≤ 2)
    {x : A} (hx : x ≠ 0) : x = 1 := by
  by_contra hx1
  have h3 : 3 ≤ Nat.card A := by
    classical
    have := Fintype.ofFinite A
    rw [Nat.card_eq_fintype_card]
    have hlen : ({0, 1, x} : Finset A).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [Ne.symm hx1]
      · simp [zero_ne_one, hx.symm]
    exact hlen ▸ Finset.card_le_univ ({0, 1, x} : Finset A)
  omega

private def mkBasisVert {n : ℕ} (F : Fin n → Type u) [∀ i, Field (F i)] (hn : 2 ≤ n)
    (i : Fin n) (a : F i) (ha : a ≠ 0) : piStarVerts F where
  val j := if h : j = i then cast (congrArg F h.symm) a else 0
  exists_ne_zero := ⟨i, by simp [ha]⟩
  exists_eq_zero := by
    let j : Fin n := ⟨if i.val = 0 then 1 else 0, by split_ifs <;> omega⟩
    have hij : j ≠ i := fun h ↦ by
      have hv := congrArg Fin.val h
      change (if i.val = 0 then 1 else 0) = i.val at hv
      split_ifs at hv <;> omega
    exact ⟨j, by simp [hij]⟩

private lemma mkBasisVert_apply_same {n : ℕ} {F : Fin n → Type u} [∀ i, Field (F i)]
    {hn : 2 ≤ n} (i : Fin n) {a : F i} (ha : a ≠ 0) :
    (mkBasisVert F hn i a ha).val i = a := by dsimp [mkBasisVert]; simp

private lemma mkBasisVert_apply_ne {n : ℕ} {F : Fin n → Type u} [∀ i, Field (F i)]
    {hn : 2 ≤ n} {i j : Fin n} (hij : j ≠ i) {a : F i} (ha : a ≠ 0) :
    (mkBasisVert F hn i a ha).val j = 0 := by dsimp [mkBasisVert]; simp [hij]

private lemma mkBasisVert_ne_of_ne {n : ℕ} {F : Fin n → Type u} [∀ i, Field (F i)]
    {hn : 2 ≤ n} {i j : Fin n} (hij : i ≠ j) {a : F i} (ha : a ≠ 0) {b : F j} (hb : b ≠ 0) :
    mkBasisVert F hn i a ha ≠ mkBasisVert F hn j b hb := fun h ↦ by
  have hi := congrArg (fun z : piStarVerts F ↦ z.val i) h
  rw [mkBasisVert_apply_same, mkBasisVert_apply_ne hij] at hi
  exact ha hi

private lemma mkBasisVert_ne_of_val_ne {n : ℕ} {F : Fin n → Type u} [∀ i, Field (F i)]
    {hn : 2 ≤ n} (i : Fin n) {a b : F i} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    mkBasisVert F hn i a ha ≠ mkBasisVert F hn i b hb := fun h ↦ hab (by
  have hi := congrArg (fun z : piStarVerts F ↦ z.val i) h
  rwa [mkBasisVert_apply_same, mkBasisVert_apply_same] at hi)

private lemma mkBasisVert_adj_iff {n : ℕ} {F : Fin n → Type u} [∀ i, Field (F i)]
    {σ : Fin n → Fin n} {hσ : ∀ i, σ (σ i) = i} {hn : 2 ≤ n}
    {i j : Fin n} {a : F i} (ha : a ≠ 0) {b : F j} (hb : b ≠ 0) :
    (piStarGraph F σ hσ).Adj (mkBasisVert F hn i a ha) (mkBasisVert F hn j b hb) ↔
      (∀ hij : i = j, hij ▸ a ≠ b) ∧ σ i ≠ j := by
  rw [piStarGraph_adj]
  constructor
  · rintro ⟨hne, hadj⟩
    refine ⟨fun hij hab ↦ hne ?_, fun hσij ↦ ?_⟩
    · subst hij; cases hab; rfl
    · have h0 := hadj j
      rw [show σ j = i by rw [← hσij, hσ], mkBasisVert_apply_same,
        mkBasisVert_apply_same] at h0
      exact h0.elim ha hb
  · rintro ⟨hne, hσij⟩
    refine ⟨fun h ↦ ?_, fun k ↦ ?_⟩
    · have hk := congrArg (fun z : piStarVerts F ↦ z.val i) h
      have hij : i = j := by
        by_contra hne'
        rw [mkBasisVert_apply_same, mkBasisVert_apply_ne hne'] at hk
        exact ha hk
      subst hij
      rw [mkBasisVert_apply_same, mkBasisVert_apply_same] at hk
      exact hne rfl hk
    · by_cases hk : k = j
      · subst hk
        refine Or.inl (mkBasisVert_apply_ne (fun h ↦ hσij ?_) ha)
        have := congrArg σ h; rw [hσ] at this; exact this.symm
      · exact Or.inr (mkBasisVert_apply_ne hk hb)

private lemma mkBasisVert_adj_of_ne {n : ℕ} {F : Fin n → Type u} [∀ i, Field (F i)]
    {σ : Fin n → Fin n} {hσ : ∀ i, σ (σ i) = i} {hn : 2 ≤ n}
    {i j : Fin n} (hij : i ≠ j) (hσij : σ i ≠ j) {a : F i} (ha : a ≠ 0)
    {b : F j} (hb : b ≠ 0) :
    (piStarGraph F σ hσ).Adj (mkBasisVert F hn i a ha) (mkBasisVert F hn j b hb) :=
  (mkBasisVert_adj_iff (hσ := hσ) (hn := hn) ha hb).mpr ⟨fun h ↦ absurd h hij, hσij⟩

private lemma piStarGraph_triangle_of_twoCycle_ge_three {n : ℕ} {F : Fin n → Type u}
    [∀ i, Field (F i)] [∀ i, Finite (F i)] {σ : Fin n → Fin n} {hσ : ∀ i, σ (σ i) = i}
    {hn : 2 ≤ n} {a b k : Fin n} (hab : a ≠ b) (hka : k ≠ a) (hkb : k ≠ b)
    (hσa : σ a = b) (hσk : σ k = k) (hca : 3 ≤ Nat.card (F a)) :
    (piStarGraph F σ hσ).egirth = 3 := by
  obtain ⟨u, v, hu, hv, huv⟩ := exists_two_nonzero_of_three_le_card hca
  exact egirth_eq_three_of_triangle
    ((mkBasisVert_adj_iff (hσ := hσ) (hn := hn) hu hv).mpr ⟨fun _ ↦ huv, by simp [hσa, hab.symm]⟩)
    (mkBasisVert_adj_of_ne (hσ := hσ) (hn := hn) hka.symm (by simp [hσa, hkb.symm]) hv
      one_ne_zero)
    (mkBasisVert_adj_of_ne (hσ := hσ) (hn := hn) hka (by simp [hσk, hka]) one_ne_zero hu)

private lemma piStarGraph_two_fixed_egirth {F : Fin 2 → Type u} [∀ i, Field (F i)]
    [∀ i, Finite (F i)] (σ : Fin 2 → Fin 2) (hσ : ∀ i, σ (σ i) = i)
    (h0 : σ 0 = 0) (h1 : σ 1 = 1) :
    (piStarGraph F σ hσ).egirth = 3 ∨ (piStarGraph F σ hσ).egirth = 4 ∨
      (piStarGraph F σ hσ).egirth = ⊤ := by
  have hacyc_of_card2 : ∀ (i₀ i₁ : Fin 2), i₀ ≠ i₁ → σ i₁ = i₁ → Nat.card (F i₀) ≤ 2 →
      (piStarGraph F σ hσ).IsAcyclic := by
    intro i₀ i₁ hi01 hσ1 hc0
    refine isAcyclic_of_forall_not_adj_ne (mkBasisVert F le_rfl i₀ 1 one_ne_zero)
      fun a b hau hbu hadj ↦ ?_
    have hcoord : ∀ x : piStarVerts F, x ≠ mkBasisVert F le_rfl i₀ 1 one_ne_zero →
        x.val i₀ = 0 ∧ x.val i₁ ≠ 0 := by
      intro x hxu
      have hx0 : x.val i₀ = 0 := by
        by_contra hne0
        apply hxu
        ext j
        rcases eq_or_ne j i₀ with rfl | hj
        · rw [mkBasisVert_apply_same]; exact eq_one_of_card_le_two hc0 hne0
        · rw [mkBasisVert_apply_ne hj]
          obtain ⟨l, hl⟩ := x.exists_eq_zero
          rcases eq_or_ne l i₀ with rfl | hli
          · exact absurd hl hne0
          · have hlj : j = l := by fin_cases j <;> fin_cases l <;> fin_cases i₀ <;> simp_all
            exact hlj ▸ hl
      refine ⟨hx0, fun hx1 ↦ ?_⟩
      obtain ⟨l, hl⟩ := x.exists_ne_zero
      fin_cases l <;> fin_cases i₀ <;> fin_cases i₁ <;> simp_all
    have h1adj := (piStarGraph_adj.mp hadj).2 i₁
    rw [hσ1] at h1adj
    exact h1adj.elim (hcoord a hau).2 (hcoord b hbu).2
  by_cases hc0 : Nat.card (F 0) ≤ 2
  · exact Or.inr (Or.inr (hacyc_of_card2 0 1 (by decide) h1 hc0).egirth_eq_top)
  · by_cases hc1 : Nat.card (F 1) ≤ 2
    · exact Or.inr (Or.inr (hacyc_of_card2 1 0 (by decide) h0 hc1).egirth_eq_top)
    · obtain ⟨a, b, ha0, hb0, hab⟩ :=
        exists_two_nonzero_of_three_le_card (by omega : 3 ≤ Nat.card (F 0))
      obtain ⟨c, d, hc0', hd0, hcd⟩ :=
        exists_two_nonzero_of_three_le_card (by omega : 3 ≤ Nat.card (F 1))
      rcases egirth_mem_three_four_of_fourCycle
        (mkBasisVert_ne_of_val_ne (hn := le_rfl) 0 ha0 hb0 hab)
        (mkBasisVert_ne_of_val_ne (hn := le_rfl) 1 hc0' hd0 hcd)
        (mkBasisVert_adj_of_ne (hσ := hσ) (hn := le_rfl) (by decide) (by rw [h0]; decide) ha0
          hc0')
        (mkBasisVert_adj_of_ne (hσ := hσ) (hn := le_rfl) (by decide) (by rw [h1]; decide) hc0'
          hb0)
        (mkBasisVert_adj_of_ne (hσ := hσ) (hn := le_rfl) (by decide) (by rw [h0]; decide) hb0 hd0)
        (mkBasisVert_adj_of_ne (hσ := hσ) (hn := le_rfl) (by decide) (by rw [h1]; decide) hd0 ha0)
        with h3 | h4
      · exact Or.inl h3
      · exact Or.inr (Or.inl h4)

private lemma piStarGraph_two_swap_egirth {F : Fin 2 → Type u} [∀ i, Field (F i)]
    [∀ i, Finite (F i)] (σ : Fin 2 → Fin 2) (hσ : ∀ i, σ (σ i) = i)
    (h0 : σ 0 = 1) (h1 : σ 1 = 0) :
    (piStarGraph F σ hσ).egirth = 3 ∨ (piStarGraph F σ hσ).egirth = ⊤ := by
  have htri_of_four : ∀ (i₀ : Fin 2), σ i₀ ≠ i₀ → 4 ≤ Nat.card (F i₀) →
      (piStarGraph F σ hσ).egirth = 3 := by
    intro i₀ hσi hci
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := exists_three_nonzero_of_four_le_card hci
    exact egirth_eq_three_of_triangle
      ((mkBasisVert_adj_iff (hσ := hσ) (hn := le_rfl) ha hb).mpr ⟨fun _ ↦ hab, hσi⟩)
      ((mkBasisVert_adj_iff (hσ := hσ) (hn := le_rfl) hb hc).mpr ⟨fun _ ↦ hbc, hσi⟩)
      ((mkBasisVert_adj_iff (hσ := hσ) (hn := le_rfl) hc ha).mpr ⟨fun _ ↦ hac.symm, hσi⟩)
  by_cases hc0 : 4 ≤ Nat.card (F 0)
  · exact Or.inl (htri_of_four 0 (by simp [h0]) hc0)
  · by_cases hc1 : 4 ≤ Nat.card (F 1)
    · exact Or.inl (htri_of_four 1 (by simp [h1]) hc1)
    · refine Or.inr (IsAcyclic.egirth_eq_top fun v p hp ↦ ?_)
      have hlen : 3 ≤ p.length := hp.three_le_length
      let q₀ := p.getVert 0
      let q₁ := p.getVert 1
      let q₂ := p.getVert 2
      have h01_adj : (piStarGraph F σ hσ).Adj q₀ q₁ := p.adj_getVert_succ (by omega)
      have h12_adj : (piStarGraph F σ hσ).Adj q₁ q₂ := p.adj_getVert_succ (by omega)
      have hne02 : q₀ ≠ q₂ := fun heq ↦ by
        have := hp.getVert_injOn' (Nat.zero_le _) (show 2 ≤ p.length - 1 by omega) heq; omega
      have hsame : ∀ a b : piStarVerts F, (piStarGraph F σ hσ).Adj a b →
          (a.val 0 = 0 ↔ b.val 0 = 0) := fun a b hadj ↦ by
        have h_adj := (piStarGraph_adj.mp hadj).2
        refine ⟨fun ha0 ↦ ?_, fun hb0 ↦ ?_⟩
        · have ha1 : a.val 1 ≠ 0 := fun h ↦ by
            obtain ⟨j, hj⟩ := a.exists_ne_zero; fin_cases j <;> contradiction
          exact (h_adj 0).resolve_left (by rw [h0]; exact ha1)
        · have hb1 : b.val 1 ≠ 0 := fun h ↦ by
            obtain ⟨j, hj⟩ := b.exists_ne_zero; fin_cases j <;> contradiction
          have h1' := (h_adj 1).resolve_right hb1
          rwa [h1] at h1'
      have hq01 := hsame q₀ q₁ h01_adj
      have hq12 := hsame q₁ q₂ h12_adj
      have hq_uniq : ∀ i : Fin 2, Nat.card (F i) ≤ 3 →
          ∀ a b c : F i, a ≠ 0 → b ≠ 0 → c ≠ 0 → a = b ∨ a = c ∨ b = c := by
        intro i hle a b c ha hb hc
        by_contra hne
        push Not at hne
        classical
        have := Fintype.ofFinite (F i)
        rw [Nat.card_eq_fintype_card] at hle
        have hcard : ({0, a, b, c} : Finset (F i)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp only [Finset.mem_singleton]; exact hne.2.2
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne.1, hne.2.1⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨ha.symm, hb.symm, hc.symm⟩
        have hle' := hcard ▸ Finset.card_le_univ ({0, a, b, c} : Finset (F i))
        omega
      by_cases hq0_zero : q₀.val 0 = 0
      · have hq1_zero := hq01.mp hq0_zero
        have hq2_zero := hq12.mp hq1_zero
        have hnz1 : ∀ q : piStarVerts F, q.val 0 = 0 → q.val 1 ≠ 0 := fun q h0q h1q ↦ by
          obtain ⟨j, hj⟩ := q.exists_ne_zero; fin_cases j <;> contradiction
        rcases hq_uniq 1 (by omega) (q₀.val 1) (q₁.val 1) (q₂.val 1)
          (hnz1 q₀ hq0_zero) (hnz1 q₁ hq1_zero) (hnz1 q₂ hq2_zero) with h | h | h
        · exact h01_adj.ne (by ext i : 2; fin_cases i <;> simp [hq0_zero, hq1_zero, h])
        · exact hne02 (by ext i : 2; fin_cases i <;> simp [hq0_zero, hq2_zero, h])
        · exact h12_adj.ne (by ext i : 2; fin_cases i <;> simp [hq1_zero, hq2_zero, h])
      · have hq1_nz0 : q₁.val 0 ≠ 0 := fun h ↦ hq0_zero (hq01.mpr h)
        have hq2_nz0 : q₂.val 0 ≠ 0 := fun h ↦ hq1_nz0 (hq12.mpr h)
        have hze1 : ∀ q : piStarVerts F, q.val 0 ≠ 0 → q.val 1 = 0 := fun q h0q ↦ by
          obtain ⟨j, hj⟩ := q.exists_eq_zero; fin_cases j <;> [exact absurd hj h0q; exact hj]
        rcases hq_uniq 0 (by omega) (q₀.val 0) (q₁.val 0) (q₂.val 0)
          hq0_zero hq1_nz0 hq2_nz0 with h | h | h
        · exact h01_adj.ne (by
            ext i : 2; fin_cases i <;> simp [hze1 q₀ hq0_zero, hze1 q₁ hq1_nz0, h])
        · exact hne02 (by
            ext i : 2; fin_cases i <;> simp [hze1 q₀ hq0_zero, hze1 q₂ hq2_nz0, h])
        · exact h12_adj.ne (by
            ext i : 2; fin_cases i <;> simp [hze1 q₁ hq1_nz0, hze1 q₂ hq2_nz0, h])

private lemma piStarGraph_three_twoCycle_twoCard_acyclic {n : ℕ} {F : Fin n → Type u}
    [∀ i, Field (F i)] [∀ i, Finite (F i)] (σ : Fin n → Fin n) (hσ : ∀ i, σ (σ i) = i)
    (hn : 3 ≤ n) {a b k : Fin n} (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k)
    (hσa : σ a = b) (hσb : σ b = a) (hσk : σ k = k) (hall : ∀ i : Fin n, i = a ∨ i = b ∨ i = k)
    (hca : Nat.card (F a) ≤ 2) (hcb : Nat.card (F b) ≤ 2) (hck : Nat.card (F k) ≤ 2) :
    (piStarGraph F σ hσ).IsAcyclic := by
  have hn2 : 2 ≤ n := by omega
  let A := mkBasisVert F hn2 a 1 one_ne_zero
  let B := mkBasisVert F hn2 b 1 one_ne_zero
  let K := mkBasisVert F hn2 k 1 one_ne_zero
  have hnot_adj_AB : ¬ (piStarGraph F σ hσ).Adj A B := fun hadj ↦
    ((mkBasisVert_adj_iff (hσ := hσ) (hn := hn2) one_ne_zero one_ne_zero).mp hadj).2 hσa
  have hdeg1_of_two_nz : ∀ {x y z : piStarVerts F},
      (∃ i j : Fin n, i ≠ j ∧ x.val i ≠ 0 ∧ x.val j ≠ 0) →
      (piStarGraph F σ hσ).Adj x y → (piStarGraph F σ hσ).Adj x z → y = z := by
    intro x y z ⟨i, j, hij, hxi, hxj⟩ hxy hxz
    have hy := (piStarGraph_adj.mp hxy).2
    have hz := (piStarGraph_adj.mp hxz).2
    have hyi : y.val (σ i) = 0 := (hy (σ i)).resolve_left (by rw [hσ]; exact hxi)
    have hyj : y.val (σ j) = 0 := (hy (σ j)).resolve_left (by rw [hσ]; exact hxj)
    have hzi : z.val (σ i) = 0 := (hz (σ i)).resolve_left (by rw [hσ]; exact hxi)
    have hzj : z.val (σ j) = 0 := (hz (σ j)).resolve_left (by rw [hσ]; exact hxj)
    have hσij : σ i ≠ σ j := fun h ↦ hij (by have := congrArg σ h; simpa [hσ] using this)
    obtain ⟨l, hl⟩ := y.exists_ne_zero
    have hli : l ≠ σ i := fun h ↦ hl (h ▸ hyi)
    have hlj : l ≠ σ j := fun h ↦ hl (h ▸ hyj)
    have hall' : ∀ m : Fin n, m = σ i ∨ m = σ j ∨ m = l := fun m ↦ by
      rcases hall m with rfl | rfl | rfl <;> rcases hall (σ i) with h1 | h1 | h1 <;>
      rcases hall (σ j) with h2 | h2 | h2 <;> rcases hall l with h3 | h3 | h3 <;> simp_all
    have hzl : z.val l ≠ 0 := fun h ↦ by
      obtain ⟨m, hm⟩ := z.exists_ne_zero
      rcases hall' m with rfl | rfl | rfl <;> contradiction
    have hcl : Nat.card (F l) ≤ 2 := by rcases hall l with rfl | rfl | rfl <;> assumption
    ext m
    rcases hall' m with rfl | rfl | rfl
    · rw [hyi, hzi]
    · rw [hyj, hzj]
    · rw [eq_one_of_card_le_two hcl hl, eq_one_of_card_le_two hcl hzl]
  intro v p hp
  classical
  have hmem_core : ∀ w ∈ p.support, w = A ∨ w = B ∨ w = K := by
    intro w hw
    let q := p.rotate w hw
    have hq : q.IsCycle := (Walk.isCycle_rotate hw).mpr hp
    by_cases htwo : ∃ i j : Fin n, i ≠ j ∧ w.val i ≠ 0 ∧ w.val j ≠ 0
    · exact False.elim (hq.snd_ne_penultimate
        (hdeg1_of_two_nz htwo (q.adj_snd hq.not_nil) (q.adj_penultimate hq.not_nil).symm))
    · push Not at htwo
      obtain ⟨i₀, hi₀⟩ := w.exists_ne_zero
      have hw_eq : w = mkBasisVert F hn2 i₀ 1 one_ne_zero := by
        ext j
        rcases eq_or_ne j i₀ with rfl | hj
        · have hci : Nat.card (F j) ≤ 2 := by rcases hall j with rfl | rfl | rfl <;> assumption
          rw [mkBasisVert_apply_same]; exact eq_one_of_card_le_two hci hi₀
        · rw [mkBasisVert_apply_ne hj]; exact htwo i₀ j (Ne.symm hj) hi₀
      rcases hall i₀ with rfl | rfl | rfl
      · exact Or.inl hw_eq
      · exact Or.inr (Or.inl hw_eq)
      · exact Or.inr (Or.inr hw_eq)
  have hlen : 3 ≤ p.length := hp.three_le_length
  have h01_adj : (piStarGraph F σ hσ).Adj (p.getVert 0) (p.getVert 1) :=
    p.adj_getVert_succ (by omega)
  have h12_adj : (piStarGraph F σ hσ).Adj (p.getVert 1) (p.getVert 2) :=
    p.adj_getVert_succ (by omega)
  have hne02 : p.getVert 0 ≠ p.getVert 2 := fun h ↦ by
    have := hp.getVert_injOn' (Nat.zero_le _) (show 2 ≤ p.length - 1 by omega) h; omega
  rcases hmem_core (p.getVert 0) (p.getVert_mem_support 0) with h0 | h0 | h0 <;>
  rcases hmem_core (p.getVert 1) (p.getVert_mem_support 1) with h1 | h1 | h1 <;>
  rcases hmem_core (p.getVert 2) (p.getVert_mem_support 2) with h2 | h2 | h2
  all_goals simp only [h0, h1, h2] at h01_adj h12_adj hne02
  all_goals try exact h01_adj.ne rfl
  all_goals try exact h12_adj.ne rfl
  all_goals try exact hne02 rfl
  all_goals try exact absurd h01_adj hnot_adj_AB
  all_goals try exact absurd h01_adj.symm hnot_adj_AB
  all_goals try exact absurd h12_adj hnot_adj_AB
  all_goals try exact absurd h12_adj.symm hnot_adj_AB
  all_goals
    have h23_adj : (piStarGraph F σ hσ).Adj (p.getVert 2) (p.getVert 3) :=
      p.adj_getVert_succ (by omega)
    have hne13 : p.getVert 1 ≠ p.getVert 3 := fun h ↦ by
      rcases eq_or_lt_of_le hlen with hl3 | hl4
      · have h3 : p.getVert 3 = p.getVert 0 := by
          calc p.getVert 3 = p.getVert p.length := by rw [← hl3]
            _ = v := p.getVert_length
            _ = p.getVert 0 := p.getVert_zero.symm
        exact (p.adj_getVert_succ (by omega) :
          (piStarGraph F σ hσ).Adj (p.getVert 0) (p.getVert 1)).ne (h3 ▸ h).symm
      · have := hp.getVert_injOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h; omega
    rcases hmem_core (p.getVert 3) (p.getVert_mem_support 3) with h3 | h3 | h3
    all_goals simp only [h1, h2, h3] at h23_adj hne13
    all_goals first | exact h23_adj.ne rfl | exact hne13 rfl |
      exact absurd h23_adj hnot_adj_AB | exact absurd h23_adj.symm hnot_adj_AB

private lemma piStarGraph_egirth_mem_three_four_top {n : ℕ} {F : Fin n → Type u}
    [∀ i, Field (F i)] [∀ i, Finite (F i)] (σ : Fin n → Fin n) (hσ : ∀ i, σ (σ i) = i) :
    (piStarGraph F σ hσ).egirth = 3 ∨ (piStarGraph F σ hσ).egirth = 4 ∨
      (piStarGraph F σ hσ).egirth = ⊤ := by
  by_cases hn1 : n ≤ 1
  · have hemp : IsEmpty (piStarVerts F) := ⟨fun x ↦ by
      obtain ⟨i, hi⟩ := x.exists_ne_zero
      obtain ⟨j, hj⟩ := x.exists_eq_zero
      exact hi ((Fin.ext (by have := i.isLt; have := j.isLt; omega) : i = j) ▸ hj)⟩
    exact Or.inr (Or.inr (IsAcyclic.egirth_eq_top fun v ↦ hemp.elim v))
  · have hn2 : 2 ≤ n := by omega
    let adj1 := fun {i j : Fin n} (hij : i ≠ j) (hσij : σ i ≠ j) ↦
      mkBasisVert_adj_of_ne (hσ := hσ) (hn := hn2) hij hσij
        (one_ne_zero : (1 : F i) ≠ 0) (one_ne_zero : (1 : F j) ≠ 0)
    rcases eq_or_lt_of_le hn2 with hn_eq | hn3
    · cases hn_eq
      by_cases h0 : σ 0 = 0
      · have h1 : σ 1 = 1 := by
          have hσ1 : σ 1 = 0 ∨ σ 1 = 1 := by generalize σ 1 = y; fin_cases y <;> simp
          rcases hσ1 with h | h
          · have := hσ 1; rw [h, h0] at this; exact absurd this (by decide)
          · exact h
        exact piStarGraph_two_fixed_egirth σ hσ h0 h1
      · have h0' : σ 0 = 1 := by
          have hσ0 : σ 0 = 0 ∨ σ 0 = 1 := by generalize σ 0 = y; fin_cases y <;> simp
          exact hσ0.resolve_left h0
        have h1' : σ 1 = 0 := by simpa [h0'] using hσ 0
        rcases piStarGraph_two_swap_egirth (F := F) σ hσ h0' h1' with h3 | htop
        · exact Or.inl h3
        · exact Or.inr (Or.inr htop)
    · by_cases hswap : ∃ a b : Fin n, a ≠ b ∧ σ a = b
      · obtain ⟨a, b, hab, hσa⟩ := hswap
        have hσb : σ b = a := by rw [← hσa, hσ]
        by_cases hswap2 : ∃ c d : Fin n, c ≠ a ∧ c ≠ b ∧ c ≠ d ∧ σ c = d
        · obtain ⟨c, d, hca, hcb, hcd, hσc⟩ := hswap2
          have hσd : σ d = c := by rw [← hσc, hσ]
          have hda : d ≠ a := fun h ↦ hcb (by have := congrArg σ h; rwa [hσd, hσa] at this)
          have hdb : d ≠ b := fun h ↦ hca (by have := congrArg σ h; rwa [hσd, hσb] at this)
          rcases egirth_mem_three_four_of_fourCycle
            (mkBasisVert_ne_of_ne (hn := hn2) hab one_ne_zero one_ne_zero)
            (mkBasisVert_ne_of_ne (hn := hn2) hcd one_ne_zero one_ne_zero)
            (adj1 hca.symm (by simp [hσa, hcb.symm])) (adj1 hcb (by simp [hσc, hdb]))
            (adj1 hdb.symm (by simp [hσb, hda.symm])) (adj1 hda (by simp [hσd, hca]))
            with h3 | h4
          · exact Or.inl h3
          · exact Or.inr (Or.inl h4)
        · have hfix_rest : ∀ c : Fin n, c ≠ a → c ≠ b → σ c = c := fun c hca hcb ↦ by
            by_contra hne; exact hswap2 ⟨c, σ c, hca, hcb, fun h ↦ hne h.symm, rfl⟩
          by_cases htwo_fix : ∃ k l : Fin n, k ≠ a ∧ k ≠ b ∧ l ≠ a ∧ l ≠ b ∧ k ≠ l
          · obtain ⟨k, l, hka, hkb, hla, hlb, hkl⟩ := htwo_fix
            exact Or.inl (egirth_eq_three_of_triangle
              (adj1 hka.symm (by simp [hσa, hkb.symm]))
              (adj1 hkl (by simp [hfix_rest k hka hkb, hkl]))
              (adj1 hla (by simp [hfix_rest l hla hlb, hla])))
          · push Not at htwo_fix
            obtain ⟨k, hka, hkb⟩ : ∃ k : Fin n, k ≠ a ∧ k ≠ b := by
              classical
              have hs : 0 < ((Finset.univ : Finset (Fin n)).erase a |>.erase b).card := by
                have h2 : b ∈ (Finset.univ : Finset (Fin n)).erase a :=
                  Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
                rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem (Finset.mem_univ a),
                  Finset.card_univ, Fintype.card_fin]
                omega
              obtain ⟨k, hk⟩ := Finset.card_pos.mp hs
              simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
              exact ⟨k, hk.2, hk.1⟩
            have hσk := hfix_rest k hka hkb
            have hall : ∀ i : Fin n, i = a ∨ i = b ∨ i = k := fun i ↦ by
              by_cases hia : i = a
              · exact Or.inl hia
              · by_cases hib : i = b
                · exact Or.inr (Or.inl hib)
                · exact Or.inr (Or.inr (htwo_fix k i hka hkb hia hib).symm)
            by_cases hca3 : 3 ≤ Nat.card (F a)
            · exact Or.inl (piStarGraph_triangle_of_twoCycle_ge_three
                (hn := hn2) hab hka hkb hσa hσk hca3)
            · by_cases hcb3 : 3 ≤ Nat.card (F b)
              · exact Or.inl (piStarGraph_triangle_of_twoCycle_ge_three
                  (hn := hn2) hab.symm hkb hka hσb hσk hcb3)
              · by_cases hck3 : 3 ≤ Nat.card (F k)
                · obtain ⟨w₁, w₂, hw₁, hw₂, hw12⟩ := exists_two_nonzero_of_three_le_card hck3
                  rcases egirth_mem_three_four_of_fourCycle
                    (mkBasisVert_ne_of_ne (hn := hn2) hab one_ne_zero one_ne_zero)
                    (mkBasisVert_ne_of_val_ne (hn := hn2) k hw₁ hw₂ hw12)
                    (mkBasisVert_adj_of_ne (hσ := hσ) (hn := hn2) hka.symm
                      (by simp [hσa, hkb.symm]) one_ne_zero hw₁)
                    (mkBasisVert_adj_of_ne (hσ := hσ) (hn := hn2) hkb
                      (by simp [hσk, hkb]) hw₁ one_ne_zero)
                    (mkBasisVert_adj_of_ne (hσ := hσ) (hn := hn2) hkb.symm
                      (by simp [hσb, hka.symm]) one_ne_zero hw₂)
                    (mkBasisVert_adj_of_ne (hσ := hσ) (hn := hn2) hka
                      (by simp [hσk, hka]) hw₂ one_ne_zero) with h3 | h4
                  · exact Or.inl h3
                  · exact Or.inr (Or.inl h4)
                · exact Or.inr (Or.inr (piStarGraph_three_twoCycle_twoCard_acyclic σ hσ hn3
                    hab hka.symm hkb.symm hσa hσb hσk hall
                    (by omega) (by omega) (by omega)).egirth_eq_top)
      · push Not at hswap
        have hfix : ∀ i : Fin n, σ i = i := fun i ↦ by
          by_contra hne; exact hswap i (σ i) (fun h ↦ hne h.symm) rfl
        let i0 : Fin n := ⟨0, by omega⟩
        let i1 : Fin n := ⟨1, by omega⟩
        let i2 : Fin n := ⟨2, by omega⟩
        have h01 : i0 ≠ i1 := Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)
        have h02 : i0 ≠ i2 := Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 2)
        have h12 : i1 ≠ i2 := Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 2)
        exact Or.inl (egirth_eq_three_of_triangle
          (adj1 h01 (by simp [hfix, h01])) (adj1 h12 (by simp [hfix, h12]))
          (adj1 h02.symm (by simp [hfix, h02.symm])))

/-- Proposition `\label{prop 1}`: for every finite (possibly non-unital) $*$-ring `R`,
$\mathrm{egirth}(\Gamma'(R)) \in \{3, 4, \top\}$. -/
theorem egirth_genZeroDivisorGraph_mem_three_four_top {R : Type*} [NonUnitalRing R] [StarRing R]
    [Finite R] :
    (genZeroDivisorGraph R).egirth = 3 ∨
      (genZeroDivisorGraph R).egirth = 4 ∨ (genZeroDivisorGraph R).egirth = ⊤ := by
  by_cases hnil : ∃ z : R, z ≠ 0 ∧ z * z = 0
  · obtain ⟨z, hz0, hz2⟩ := hnil
    have hpos : posPow z 2 = 0 := by
      rw [show (2 : ℕ+) = 1 + 1 from rfl, posPow_succ, posPow_one]; exact hz2
    let vz : nonZeroTwoSidedZeroDivisors R :=
      ⟨z, mem_nonZeroTwoSidedZeroDivisors_of_posPow_eq_zero hz0 hpos⟩
    rcases egirth_eq_three_or_top_of_isUniversal
      (isUniversal_genZeroDivisorGraph_of_posPow_eq_zero (x := vz) hpos) with h3 | htop
    · exact Or.inl h3
    · exact Or.inr (Or.inr htop)
  · have hred : ∀ z : R, z * z = 0 → z = 0 :=
      fun z hz ↦ by by_contra hz0; exact hnil ⟨z, hz0, hz⟩
    obtain ⟨one, hone⟩ := exists_twoSidedOne_of_finite_sq_eq_zero hred
    let ringInst : Ring R := mkRingOfTwoSidedOne one hone
    have redInst : IsReduced R :=
      (@isReduced_iff_pow_one_lt R ringInst.toMonoidWithZero 2 one_lt_two).mpr
        fun x hx ↦ hred x (by simpa [sq] using hx)
    obtain ⟨n, F, hfield, hfin, ⟨e⟩⟩ :=
      @exists_ringEquiv_pi_field_of_finite_isReduced R ringInst ‹Finite R› redInst
    let eMul : R ≃* ∀ i, F i :=
      { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
        map_mul' := e.map_mul' }
    let starP : (∀ i : Fin n, F i) → (∀ i : Fin n, F i) := fun x ↦ e (star (e.symm x))
    have hstarP_invol : ∀ x, starP (starP x) = x :=
      fun x ↦ by simp [starP, e.symm_apply_apply]
    have hstarP_mul : ∀ x y, starP (x * y) = starP x * starP y := fun x y ↦ by
      simp [starP, map_mul, mul_comm]
    have hstarP_zero : starP 0 = 0 := by simp [starP]
    classical
    have hex_single :
        ∀ i : Fin n, ∃ j : Fin n, starP (Pi.single i (1 : F i)) = Pi.single j 1 := by
      intro i
      let ei : ∀ k, F k := Pi.single i 1
      have hei_idem : ei * ei = ei := by
        ext k; by_cases hk : k = i
        · subst hk; simp [ei]
        · simp [ei, hk]
      have hsi_idem : starP ei * starP ei = starP ei := by rw [← hstarP_mul, hei_idem]
      have hsi_ne : starP ei ≠ 0 := fun h ↦ (one_ne_zero : (1 : F i) ≠ 0) (by
        have h1 := congrFun (hstarP_invol ei) i
        rw [h, hstarP_zero] at h1
        simp [ei] at h1)
      obtain ⟨j, hj⟩ : ∃ j, starP ei j ≠ 0 := by
        by_contra hall; push Not at hall; exact hsi_ne (funext hall)
      have hsi_j : starP ei j = 1 :=
        (mul_eq_right₀ hj).mp (by simpa only [Pi.mul_apply] using congrFun hsi_idem j)
      have hprod1 : starP ei * Pi.single j 1 = Pi.single j 1 := by
        ext k; by_cases hk : k = j
        · subst hk; simp [hsi_j]
        · simp [hk]
      have hprod2 : ei * starP (Pi.single j 1) = starP (Pi.single j 1) := by
        rw [← hstarP_invol ei, ← hstarP_mul, hprod1]
      have hsj_k : ∀ k ≠ i, starP (Pi.single j 1) k = 0 := fun k hk ↦ by
        have h1 := congrFun hprod2 k
        change ei k * starP (Pi.single j 1) k = starP (Pi.single j 1) k at h1
        simp only [ei, Pi.single_eq_of_ne hk, zero_mul] at h1
        exact h1.symm
      have hsj_i_ne : starP (Pi.single j 1) i ≠ 0 := fun h ↦ (one_ne_zero : (1 : F j) ≠ 0) (by
        have h0 : starP (Pi.single j 1) = 0 := funext fun k ↦ by
          by_cases hk : k = i
          · subst hk; exact h
          · exact hsj_k k hk
        have h1 := congrFun (hstarP_invol (Pi.single j 1)) j
        rw [h0, hstarP_zero] at h1
        simp at h1)
      have hsj_idem :
          starP (Pi.single j 1) * starP (Pi.single j 1) = starP (Pi.single j 1) := by
        rw [← hstarP_mul]; congr 1; ext k; by_cases hk : k = j
        · subst hk; simp
        · simp [hk]
      have hsj_i : starP (Pi.single j 1) i = 1 :=
        (mul_eq_right₀ hsj_i_ne).mp (by simpa only [Pi.mul_apply] using congrFun hsj_idem i)
      have hstarP_eq_ei : starP (Pi.single j 1) = ei := funext fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp [ei, hsj_i]
        · simp [ei, hk, hsj_k k hk]
      exact ⟨j, by change starP ei = Pi.single j 1; rw [← hstarP_eq_ei, hstarP_invol]⟩
    let σ : Fin n → Fin n := fun i ↦ Classical.choose (hex_single i)
    have hσ_spec : ∀ i : Fin n, starP (Pi.single i 1) = Pi.single (σ i) 1 :=
      fun i ↦ Classical.choose_spec (hex_single i)
    have hσ_invol : ∀ i : Fin n, σ (σ i) = i := fun i ↦ by
      have heq : Pi.single (σ (σ i)) (1 : F (σ (σ i))) = Pi.single i 1 := by
        rw [← hσ_spec (σ i), ← hσ_spec i, hstarP_invol]
      by_contra hne
      have h1 := congrFun heq i
      simp [hne] at h1
    have hstarP_zero_iff : ∀ (x : ∀ i, F i) (i : Fin n), starP x (σ i) = 0 ↔ x i = 0 := by
      intro x i
      have hmul0 : ∀ (z : ∀ k, F k) (k : Fin n), z k = 0 ↔ z * Pi.single k 1 = 0 := fun z k ↦
        ⟨fun h ↦ funext fun m ↦ if hm : m = k then by subst hm; simp [h] else by simp [hm],
         fun h ↦ by simpa [Pi.mul_apply, Pi.single_eq_same] using congrFun h k⟩
      rw [hmul0, hmul0, ← hσ_spec i, ← hstarP_mul]
      exact ⟨fun h ↦ by have h' := congrArg starP h; rwa [hstarP_invol, hstarP_zero] at h',
        fun h ↦ by rw [h, hstarP_zero]⟩
    have hstar_eq := starZeroDivisorGraph_eq_genZeroDivisorGraph_of_forall_mul_self_eq_zero hred
    let iso : genZeroDivisorGraph R ≃g piStarGraph F σ hσ_invol :=
      { toFun := fun ⟨x, hx⟩ ↦
          let hpi := mem_nonZeroTwoSidedZeroDivisors_pi_iff.mp
            ((mulEquiv_mem_nonZeroTwoSidedZeroDivisors_iff eMul).mpr hx)
          ⟨e x, hpi.1, hpi.2⟩
        invFun := fun ⟨y, hy1, hy2⟩ ↦ ⟨e.symm y,
          (mulEquiv_mem_nonZeroTwoSidedZeroDivisors_iff eMul.symm).mpr
            (mem_nonZeroTwoSidedZeroDivisors_pi_iff.mpr ⟨hy1, hy2⟩)⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
        right_inv := fun ⟨y, _, _⟩ ↦ piStarVerts.ext (e.apply_symm_apply y)
        map_rel_iff' := fun {x y} ↦ by
          dsimp only [piStarGraph, Equiv.coe_fn_mk]
          rw [← hstar_eq, starZeroDivisorGraph_adj]
          have hne_iff : ∀ (hx1 : ∃ i, e x.1 i ≠ 0) (hx2 : ∃ i, e x.1 i = 0)
              (hy1 : ∃ i, e y.1 i ≠ 0) (hy2 : ∃ i, e y.1 i = 0),
              (⟨e x.1, hx1, hx2⟩ : piStarVerts F) ≠ ⟨e y.1, hy1, hy2⟩ ↔ x ≠ y := by
            intro _ _ _ _
            rw [ne_eq, ne_eq, piStarVerts.ext_iff, Subtype.ext_iff]
            exact not_congr e.injective.eq_iff
          refine and_congr (hne_iff _ _ _ _) ?_
          rw [← e.injective.eq_iff, map_mul, map_zero, funext_iff]
          have hsy : e (star y.1) = starP (e y.1) := by simp [starP, e.symm_apply_apply]
          refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
          · simp only [Pi.mul_apply, Pi.zero_apply, mul_eq_zero, hsy]
            rcases h (σ i) with hx0 | hy0
            · exact Or.inl (by rwa [hσ_invol] at hx0)
            · have hy0' : starP (e y.1) (σ (σ i)) = 0 :=
                (hstarP_zero_iff (e y.1) (σ i)).mpr hy0
              exact Or.inr (by rwa [hσ_invol] at hy0')
          · have hi := h (σ i)
            simp only [Pi.mul_apply, Pi.zero_apply, mul_eq_zero, hsy] at hi
            rcases hi with hx0 | hy0
            · exact Or.inl hx0
            · exact Or.inr ((hstarP_zero_iff (e y.1) i).mp hy0) }
    rw [iso.egirth_eq]
    exact piStarGraph_egirth_mem_three_four_top σ hσ_invol

/-- Girth corollary of Proposition `\label{prop 1}`: for every finite (possibly non-unital)
$*$-ring `R`, $\mathrm{gr}(\Gamma'(R)) \in \{3, 4, 0\}$. -/
theorem girth_genZeroDivisorGraph_mem_three_four_zero {R : Type*} [NonUnitalRing R] [StarRing R]
    [Finite R] :
    (genZeroDivisorGraph R).girth = 3 ∨
      (genZeroDivisorGraph R).girth = 4 ∨ (genZeroDivisorGraph R).girth = 0 := by
  rcases egirth_genZeroDivisorGraph_mem_three_four_top (R := R) with h | h | h
  · exact Or.inl (by simp [girth, h])
  · exact Or.inr (Or.inl (by simp [girth, h]))
  · exact Or.inr (Or.inr (by simp [girth, h]))

end PropOneGirth

/-! ### 2. Generalized Join Decomposition of $\Gamma'(M_2(F))$ (`lines 267–307`) -/

section MatrixTwoJoin

/-- The $H$-generalized join $\bigvee_H \{G_i\}$ of a family of simple graphs `K` over a base
graph `H` (`SimpleGraph.sigmaLex` from `Cograph`). -/
abbrev generalizedJoin {ι : Type*} {V : ι → Type*} (H : SimpleGraph ι)
    (K : ∀ i, SimpleGraph (V i)) : SimpleGraph (Σ i, V i) :=
  SimpleGraph.sigmaLex H K

/-- Isomorphism between the `⊤ : SimpleGraph Bool`-generalized join of two graphs and their binary
complete join `G₁.join G₂`. -/
def sigmaLexBoolTopIsoJoin {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    SimpleGraph.sigmaLex (⊤ : SimpleGraph Bool) (V := Bool.rec V₁ V₂) (Bool.rec G₁ G₂) ≃g
      G₁.join G₂ where
  toFun | ⟨false, x⟩ => Sum.inl x | ⟨true, x⟩ => Sum.inr x
  invFun | Sum.inl x => ⟨false, x⟩ | Sum.inr x => ⟨true, x⟩
  left_inv := fun ⟨b, _⟩ ↦ by cases b <;> rfl
  right_inv := fun x ↦ by cases x <;> rfl
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ⟨b₁, _⟩; rcases y with ⟨b₂, _⟩
    cases b₁ <;> cases b₂ <;> simp [SimpleGraph.sigmaLex_adj]

private lemma det_eq_zero_of_mem_twoSidedZeroDivisors_matrix {n : Type*} [Fintype n]
    [DecidableEq n] {F : Type*} [Field F] {A : Matrix n n F}
    (hA : A ∈ twoSidedZeroDivisors (Matrix n n F)) : A.det = 0 := by
  by_contra hdet
  exact not_isUnit_of_mem_twoSidedZeroDivisors hA
    ((Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit hdet))

private lemma sq_eq_trace_smul_of_mem_twoSidedZeroDivisors_matrix_two {F : Type*} [Field F]
    {A : Matrix (Fin 2) (Fin 2) F} (hA : A ∈ twoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F)) :
    A ^ 2 = A.trace • A := by
  have hch := Matrix.aeval_self_charpoly A
  rw [Matrix.charpoly_fin_two, det_eq_zero_of_mem_twoSidedZeroDivisors_matrix hA, map_zero,
    add_zero, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, sub_eq_zero] at hch
  exact hch

private lemma pow_eq_trace_pow_smul_of_mem_twoSidedZeroDivisors_matrix_two {F : Type*} [Field F]
    {A : Matrix (Fin 2) (Fin 2) F} (hA : A ∈ twoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F)) :
    ∀ n : ℕ, 1 ≤ n → A ^ n = A.trace ^ (n - 1) • A := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [pow_succ, ih (by omega), smul_mul_assoc, ← sq,
        sq_eq_trace_smul_of_mem_twoSidedZeroDivisors_matrix_two hA, smul_smul,
        ← pow_succ, show (k - 1) + 1 = k + 1 - 1 by omega]

private lemma isNilpotent_iff_trace_eq_zero_of_mem_nonZeroTwoSidedZeroDivisors_matrix_two
    {F : Type*} [Field F] {A : Matrix (Fin 2) (Fin 2) F}
    (hA : A ∈ nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F)) :
    IsNilpotent A ↔ A.trace = 0 := by
  refine ⟨?_, fun htr ↦ ⟨2, by
    rw [sq_eq_trace_smul_of_mem_twoSidedZeroDivisors_matrix_two hA.2, htr, zero_smul]⟩⟩
  rintro ⟨n, hn⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp at hn
  · rw [pow_eq_trace_pow_smul_of_mem_twoSidedZeroDivisors_matrix_two hA.2 n (by omega),
      smul_eq_zero] at hn
    exact eq_zero_of_pow_eq_zero (hn.resolve_right hA.1)

/-- For ANY field `F` and ANY involution on $M_2(F)$, $\Gamma'(M_2(F))$ is isomorphic to the
complete join of the induced subgraph $\Gamma_1$ of $\Gamma^*(M_2(F))$ on non-nilpotent nonzero
zero divisors and the complete graph `⊤` on nonzero nilpotent elements. -/
noncomputable def genZeroDivisorGraphMatrixTwoIsoJoin {F : Type u} [Field F]
    [StarRing (Matrix (Fin 2) (Fin 2) F)] :
    genZeroDivisorGraph (Matrix (Fin 2) (Fin 2) F) ≃g
      ((starZeroDivisorGraph (Matrix (Fin 2) (Fin 2) F)).induce {x | ¬ IsNilpotent x.1}).join
        (⊤ : SimpleGraph {x : nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F) //
          IsNilpotent x.1}) := by
  classical
  exact
    { toEquiv :=
        { toFun := fun x ↦ if h : IsNilpotent x.1 then Sum.inr ⟨x, h⟩ else Sum.inl ⟨x, h⟩
          invFun := fun | Sum.inl x => x.1 | Sum.inr x => x.1
          left_inv := fun x ↦ by by_cases h : IsNilpotent x.1 <;> simp [h]
          right_inv := fun
            | Sum.inl ⟨x, hx⟩ => by have hx' : ¬ IsNilpotent x.1 := hx; simp [hx']
            | Sum.inr ⟨x, hx⟩ => by have hx' : IsNilpotent x.1 := hx; simp [hx'] }
      map_rel_iff' := fun {x y} ↦ by
        by_cases hx : IsNilpotent x.1 <;> by_cases hy : IsNilpotent y.1
        · simp only [Equiv.coe_fn_mk, hx, hy, ↓reduceDIte, join_adj_inr, top_adj, ne_eq,
            Subtype.mk.injEq]
          exact ⟨fun hne ↦ IsNilpotent.isUniversal_genZeroDivisorGraph hx hne, Adj.ne⟩
        · simp only [Equiv.coe_fn_mk, hx, hy, ↓reduceDIte, join_adj_inr_inl, true_iff]
          exact IsNilpotent.isUniversal_genZeroDivisorGraph hx
            fun h ↦ hy (by have hv := congrArg Subtype.val h; exact hv ▸ hx)
        · simp only [Equiv.coe_fn_mk, hx, hy, ↓reduceDIte, join_adj_inl_inr, true_iff]
          exact (IsNilpotent.isUniversal_genZeroDivisorGraph hy
            fun h ↦ hx (by have hv := congrArg Subtype.val h; exact hv ▸ hy)).symm
        · simp only [Equiv.coe_fn_mk, hx, hy, ↓reduceDIte, join_adj_inl, induce_adj,
            starZeroDivisorGraph_adj, ne_eq]
          rw [genZeroDivisorGraph_adj_iff_pow]
          refine ⟨fun ⟨hne, hadj⟩ ↦ ⟨hne, 1, le_rfl, Or.inl (by simpa using hadj)⟩, ?_⟩
          rintro ⟨hne, n, hn1, hmul | hmul⟩
          · have htr : x.1.trace ≠ 0 :=
              (isNilpotent_iff_trace_eq_zero_of_mem_nonZeroTwoSidedZeroDivisors_matrix_two
                x.2).not.mp hx
            rw [pow_eq_trace_pow_smul_of_mem_twoSidedZeroDivisors_matrix_two x.2.2 n hn1,
              smul_mul_assoc, smul_eq_zero] at hmul
            exact ⟨hne, hmul.resolve_left (pow_ne_zero _ htr)⟩
          · have htr : y.1.trace ≠ 0 :=
              (isNilpotent_iff_trace_eq_zero_of_mem_nonZeroTwoSidedZeroDivisors_matrix_two
                y.2).not.mp hy
            rw [pow_eq_trace_pow_smul_of_mem_twoSidedZeroDivisors_matrix_two y.2.2 n hn1,
              smul_mul_assoc, smul_eq_zero] at hmul
            exact ⟨hne,
              by simpa [star_mul] using congrArg star (hmul.resolve_left (pow_ne_zero _ htr))⟩ }

/-- `SimpleGraph.sigmaLex (⊤ : SimpleGraph Bool)` formulation of the generalized join
decomposition of $\Gamma'(M_2(F))$. -/
noncomputable def genZeroDivisorGraphMatrixTwoIsoSigmaLex {F : Type u} [Field F]
    [StarRing (Matrix (Fin 2) (Fin 2) F)] :
    genZeroDivisorGraph (Matrix (Fin 2) (Fin 2) F) ≃g
      SimpleGraph.sigmaLex (⊤ : SimpleGraph Bool) (V := Bool.rec
          {x : nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F) // ¬ IsNilpotent x.1}
          {x : nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F) // IsNilpotent x.1})
        (Bool.rec
          ((starZeroDivisorGraph (Matrix (Fin 2) (Fin 2) F)).induce {x | ¬ IsNilpotent x.1})
          (⊤ : SimpleGraph {x : nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F) //
            IsNilpotent x.1})) :=
  genZeroDivisorGraphMatrixTwoIsoJoin.trans (sigmaLexBoolTopIsoJoin _ _).symm

section ZModTwoJoinCounts

open scoped Papers.arxiv_2403_10161.ZModStar

private lemma matTwoZModTwo_card_zds_and_trace
    (P : Matrix (Fin 2) (Fin 2) (ZMod 2) → Prop)
    (Q : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 → Prop) [DecidablePred Q]
    (hPQ : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2),
      (A ∈ nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧ P A) ↔
        Q (matTwoZModTwoEquiv A)) :
    Nat.card {x : nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 2)) // P x.1} =
      (Finset.univ.filter Q).card := by
  let eSub : {x : nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 2)) // P x.1} ≃
      {A : Matrix (Fin 2) (Fin 2) (ZMod 2) //
        A ∈ nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧ P A} :=
    { toFun := fun ⟨⟨A, hA⟩, hP⟩ ↦ ⟨A, hA, hP⟩, invFun := fun ⟨A, hA, hP⟩ ↦ ⟨⟨A, hA⟩, hP⟩,
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Nat.card_congr eSub, matTwoZModTwo_card_of_pred _ Q hPQ]

private lemma matTwoZModTwo_mem_zds_and_trace_iff (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    (A ∈ nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧ IsNilpotent A) ↔
      let p := matTwoZModTwoEquiv A
      (p.1 ≠ 0 ∨ p.2.1 ≠ 0 ∨ p.2.2.1 ≠ 0 ∨ p.2.2.2 ≠ 0) ∧
        p.1 * p.2.2.2 - p.2.1 * p.2.2.1 = 0 ∧ p.1 + p.2.2.2 = 0 := by
  rw [mem_nonZeroTwoSidedZeroDivisors_matrix_two_iff, ne_eq, matTwoZModTwo_eq_zero_iff,
    not_and_or, not_and_or, not_and_or, ← ne_eq, ← ne_eq, ← ne_eq, ← ne_eq, Matrix.det_fin_two]
  simp only [matTwoZModTwoEquiv_apply]
  refine ⟨fun ⟨⟨h1, h2⟩, hn⟩ ↦ ⟨h1, h2, by
    have ht := (isNilpotent_iff_trace_eq_zero_of_mem_nonZeroTwoSidedZeroDivisors_matrix_two
      (mem_nonZeroTwoSidedZeroDivisors_matrix_two_iff.mpr
        ⟨(matTwoZModTwo_eq_zero_iff A).not.mpr (by tauto), by rwa [Matrix.det_fin_two]⟩)).mp hn
    rwa [Matrix.trace_fin_two] at ht⟩, fun ⟨h1, h2, ht⟩ ↦
    ⟨⟨h1, h2⟩, (isNilpotent_iff_trace_eq_zero_of_mem_nonZeroTwoSidedZeroDivisors_matrix_two
      (mem_nonZeroTwoSidedZeroDivisors_matrix_two_iff.mpr
        ⟨(matTwoZModTwo_eq_zero_iff A).not.mpr (by tauto), by rwa [Matrix.det_fin_two]⟩)).mpr
      (by rwa [Matrix.trace_fin_two])⟩⟩

/-- In $M_2(\mathbb{Z}_2)$, there are exactly `6` non-nilpotent nonzero zero divisors. -/
theorem card_nonNilpotent_nonZeroTwoSidedZeroDivisors_mat_two_zmod_two :
    Nat.card {x : nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
      ¬ IsNilpotent x.1} = 6 := by
  rw [matTwoZModTwo_card_zds_and_trace (fun A ↦ ¬ IsNilpotent A)
    (fun p ↦ (p.1 ≠ 0 ∨ p.2.1 ≠ 0 ∨ p.2.2.1 ≠ 0 ∨ p.2.2.2 ≠ 0) ∧
      p.1 * p.2.2.2 - p.2.1 * p.2.2.1 = 0 ∧ p.1 + p.2.2.2 ≠ 0)]
  · decide
  · intro A
    have h1 : A ∈ nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 2)) ↔
        (A 0 0 ≠ 0 ∨ A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 ∨ A 1 1 ≠ 0) ∧
          A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by
      rw [mem_nonZeroTwoSidedZeroDivisors_matrix_two_iff, ne_eq, matTwoZModTwo_eq_zero_iff,
        not_and_or, not_and_or, not_and_or, ← ne_eq, ← ne_eq, ← ne_eq, ← ne_eq,
        Matrix.det_fin_two]
    have h2 := matTwoZModTwo_mem_zds_and_trace_iff A
    simp only [matTwoZModTwoEquiv_apply] at h2 ⊢
    tauto

/-- In $M_2(\mathbb{Z}_2)$, there are exactly `3` nonzero nilpotent elements (`E_{12}`, `E_{21}`,
and `E_{11} + E_{12} + E_{21} + E_{22}`). -/
theorem card_isNilpotent_nonZeroTwoSidedZeroDivisors_mat_two_zmod_two :
    Nat.card {x : nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
      IsNilpotent x.1} = 3 := by
  rw [matTwoZModTwo_card_zds_and_trace (fun A ↦ IsNilpotent A)
    (fun p ↦ (p.1 ≠ 0 ∨ p.2.1 ≠ 0 ∨ p.2.2.1 ≠ 0 ∨ p.2.2.2 ≠ 0) ∧
      p.1 * p.2.2.2 - p.2.1 * p.2.2.1 = 0 ∧ p.1 + p.2.2.2 = 0)]
  · decide
  · exact matTwoZModTwo_mem_zds_and_trace_iff

end ZModTwoJoinCounts

end MatrixTwoJoin

/-! ### 3. Finite-Degree Finiteness Lemma (`lines 311–316`) -/

section FiniteDegree

/-- Repaired finite-degree finiteness lemma (`lines 311–316`): if `R` is a (possibly
non-unital) $*$-ring with `Z^*(R)` nonempty and every vertex of $\Gamma'(R)$ has finite degree,
then `R` is finite. -/
theorem finite_of_finite_neighborSet_genZeroDivisorGraph {R : Type*} [NonUnitalRing R]
    [StarRing R] (hne : (nonZeroTwoSidedZeroDivisors R).Nonempty)
    (hfin : ∀ v : nonZeroTwoSidedZeroDivisors R, ((genZeroDivisorGraph R).neighborSet v).Finite) :
    Finite R := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨hx₀0, y₀, hy₀0, hmul₀⟩ := mem_nonZeroTwoSidedZeroDivisors_iff.mp hx₀
  obtain ⟨u, v, hu0, hv0, huv⟩ : ∃ u v : R, u ≠ 0 ∧ v ≠ 0 ∧ u * star v = 0 := by
    rcases hmul₀ with hxy | hyx
    · exact ⟨x₀, star y₀, hx₀0, star_ne_zero.mpr hy₀0, by simpa [star_star] using hxy⟩
    · exact ⟨y₀, star x₀, hy₀0, star_ne_zero.mpr hx₀0, by simpa [star_star] using hyx⟩
  have hvu : v * star u = 0 := by simpa [star_mul, star_star] using congrArg star huv
  have hu_mem : u ∈ nonZeroTwoSidedZeroDivisors R :=
    ⟨hu0, star v, star_ne_zero.mpr hv0, Or.inl huv⟩
  have hsv_mem : star v ∈ nonZeroTwoSidedZeroDivisors R :=
    ⟨star_ne_zero.mpr hv0, u, hu0, Or.inr huv⟩
  let f : R → R := fun r ↦ star r * v
  have hrange_fin : (Set.range f).Finite := by
    have hsub : Set.range f ⊆ {0, u} ∪
        Subtype.val '' ((genZeroDivisorGraph R).neighborSet ⟨u, hu_mem⟩) := by
      rintro _ ⟨r, rfl⟩
      by_cases hfr0 : f r = 0
      · exact Or.inl (Or.inl hfr0)
      · by_cases hfru : f r = u
        · exact Or.inl (Or.inr hfru)
        · refine Or.inr ⟨⟨f r, hfr0, star u, star_ne_zero.mpr hu0, Or.inl ?_⟩, ?_, rfl⟩
          · calc f r * star u = star r * (v * star u) := mul_assoc _ _ _
              _ = 0 := by rw [hvu, mul_zero]
          · rw [mem_neighborSet, genZeroDivisorGraph_adj]
            refine ⟨fun heq ↦ hfru (congrArg Subtype.val heq).symm, 1, Or.inl ?_⟩
            rw [posPow_one]
            calc u * star (f r) = (u * star v) * r := by
                  dsimp [f]; rw [star_mul, star_star, mul_assoc]
              _ = 0 := by rw [huv, zero_mul]
    exact (((Set.finite_singleton u).insert 0).union
      ((hfin ⟨u, hu_mem⟩).image Subtype.val)).subset hsub
  have : Finite (Set.range f) := hrange_fin.to_subtype
  obtain ⟨⟨c, r₀, rfl⟩, hc_inf⟩ :=
    Finite.exists_infinite_fiber (fun r : R ↦ (⟨f r, ⟨r, rfl⟩⟩ : Set.range f))
  let h : R → R := fun r ↦ star (r₀ - r)
  have hh_inj : Function.Injective h := fun r₁ r₂ heq ↦ by
    have h1 := congrArg star heq; rw [star_star, star_star] at h1; exact sub_right_inj.mp h1
  let fib : Set R := {r : R | f r = f r₀}
  have hfib_inf : fib.Infinite := by
    have hfib_eq : fib =
        ((fun r : R ↦ (⟨f r, ⟨r, rfl⟩⟩ : Set.range f)) ⁻¹' {⟨f r₀, ⟨r₀, rfl⟩⟩}) := by
      ext r; simp [fib, Subtype.ext_iff]
    rw [hfib_eq]; exact Set.infinite_coe_iff.mp hc_inf
  have hsub2 : h '' (fib \ {r₀, r₀ - v}) ⊆
      Subtype.val '' ((genZeroDivisorGraph R).neighborSet ⟨star v, hsv_mem⟩) := by
    rintro _ ⟨r, ⟨hr_fib, hr_not⟩, rfl⟩
    have hr0 : r ≠ r₀ := fun h0 ↦ hr_not (Or.inl h0)
    have hrv : r ≠ r₀ - v := fun h0 ↦ hr_not (Or.inr h0)
    have hhr_ne0 : h r ≠ 0 := star_ne_zero.mpr (sub_ne_zero.mpr hr0.symm)
    have hhr_ne_sv : h r ≠ star v := fun heq ↦ by
      have h1 := congrArg star heq
      simp only [h, star_star] at h1
      exact hrv (by rw [← h1]; abel)
    have hhr_mul : h r * v = 0 := by
      calc star (r₀ - r) * v = star r₀ * v - star r * v := by rw [star_sub, sub_mul]
        _ = 0 := sub_eq_zero.mpr (Eq.symm hr_fib)
    refine ⟨⟨h r, hhr_ne0, v, hv0, Or.inl hhr_mul⟩, ?_, rfl⟩
    rw [mem_neighborSet, genZeroDivisorGraph_adj]
    refine ⟨fun heq ↦ hhr_ne_sv (congrArg Subtype.val heq).symm, 1, Or.inr ?_⟩
    rw [posPow_one, star_star]
    exact hhr_mul
  exact ((hfib_inf.sdiff ((Set.finite_singleton (r₀ - v)).insert r₀)).image hh_inj.injOn)
    (((hfin ⟨star v, hsv_mem⟩).image Subtype.val).subset hsub2)

end FiniteDegree

end Papers.arxiv_2403_10161
