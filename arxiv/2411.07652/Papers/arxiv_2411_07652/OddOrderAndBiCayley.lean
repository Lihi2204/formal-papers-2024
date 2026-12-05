module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ted Dobson, Gregory Robson, "On the BCI
   Problem", arXiv:2411.07652, https://arxiv.org/abs/2411.07652. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07652.WreathAndComponents

import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.OrderOfElement

/-!
# Odd-Order Bipartition Preservation and Sabidussi Bi-Cayley Reduction

This module formalizes Lemmas 4.6, 4.7, 4.18, and Example 4.23 of Section 4 of Dobson and Robson
("On the BCI Problem", arXiv:2411.07652v1) under standard Lean axioms:

1. **Odd-order symmetric disconnected containment** (Lemma 4.6):
   `disconnected_odd_symm_haarGraph_subset_proper_subgroup` and
   `exists_proper_subgroup_of_disconnected_odd_symm_haarGraph`.
2. **Bipartition preservation under left-regular conjugation** (Lemma 4.7):
   `range_orbit_conj_haarLeftRegSubgroup_eq_iff`, repaired
   `not_connected_of_not_preserve_haarBipartition`, unconditional odd-order
   `permMapGraph_mem_range_haarGraph_of_odd_card` and
   `not_connected_of_not_preserve_haarBipartition_of_odd_card`, and the even-order counterexample
   `lemma_4_7_even_order_counterexample` on `Multiplicative (ZMod 2)`.
3. **Sabidussi's semiregular bi-Cayley theorem and Haar relabelings** (Definition 4.17 & Lemma
   4.18): `IsSemitransitive`, `sabidussiBiCayleyIso`, `sabidussi_biCayley_iso`,
   `IsHaarRelabeling`, and `IsHaarRelabeling.toGraphIso`.
4. **Disconnected subgroup non-ABCI witness** (Example 4.23):
   `haarGraph_subgroup_noniso_by_haarIsoSet` and the concrete abelian witness
   `example_4_23_abelian_witness`.

## Main declarations

* `Papers.«arxiv-2411.07652».disconnected_odd_symm_haarGraph_subset_proper_subgroup`,
  `Papers.«arxiv-2411.07652».exists_proper_subgroup_of_disconnected_odd_symm_haarGraph`
* `Papers.«arxiv-2411.07652».range_orbit_conj_haarLeftRegSubgroup_eq_iff`,
  `Papers.«arxiv-2411.07652».not_connected_of_not_preserve_haarBipartition`,
  `Papers.«arxiv-2411.07652».permMapGraph_mem_range_haarGraph_of_odd_card`,
  `Papers.«arxiv-2411.07652».not_connected_of_not_preserve_haarBipartition_of_odd_card`,
  `Papers.«arxiv-2411.07652».lemma_4_7_even_order_counterexample`
* `Papers.«arxiv-2411.07652».IsSemitransitive`,
  `Papers.«arxiv-2411.07652».sabidussiBiCayleyIso`,
  `Papers.«arxiv-2411.07652».sabidussi_biCayley_iso`,
  `Papers.«arxiv-2411.07652».IsHaarRelabeling`
* `Papers.«arxiv-2411.07652».haarGraph_subgroup_noniso_by_haarIsoSet`,
  `Papers.«arxiv-2411.07652».example_4_23_abelian_witness`

## Source correspondence

* `main.tex` (arXiv:2411.07652v1):
  * Section 4, Lemma 4.6 (`\label{disconnected a is 0}`, L756–762):
    `disconnected_odd_symm_haarGraph_subset_proper_subgroup`,
    `exists_proper_subgroup_of_disconnected_odd_symm_haarGraph`.
  * Section 4, Lemma 4.7 (`\label{connected preserve bipartition}`, L764–770):
    `not_connected_of_not_preserve_haarBipartition`,
    `permMapGraph_mem_range_haarGraph_of_odd_card`,
    `not_connected_of_not_preserve_haarBipartition_of_odd_card`,
    `lemma_4_7_even_order_counterexample`.
  * Section 4, Definition 4.17 & Lemma 4.18 (`\label{Sabidussi biCayley}`, L978–990):
    `IsSemitransitive`, `sabidussiBiCayleyIso`, `sabidussi_biCayley_iso`, `IsHaarRelabeling`.
  * Section 4, Example 4.23 (`\label{disconnected bad}`, L1074–1081):
    `haarGraph_subgroup_noniso_by_haarIsoSet`, `example_4_23_abelian_witness`.

## Formalization notes

* In Lemma 4.7 (`\label{connected preserve bipartition}`), the proof uses that
  `\phi(\mathrm{Haar}(G, S))` is a Haar graph (having no edges inside `B_0` or `B_1`), which is
  not implied by `\phi^{-1} \widehat{G}_L \phi \le \mathrm{Aut}(\mathrm{Haar}(G, S))` alone on
  groups of even order (`lemma_4_7_even_order_counterexample` on `Multiplicative (ZMod 2)` with
  `C_4`), though it holds automatically on finite groups of odd order
  (`permMapGraph_mem_range_haarGraph_of_odd_card`).
-/

@[expose] public section

namespace Papers.arxiv_2411_07652

open scoped Pointwise Papers.arxiv_2411_07652

/-! ### 1. Odd-Order Disconnected Containment and Bipartition Preservation (Lemmas 4.6 & 4.7) -/

section OddOrderAndBipartition

/-- **Odd-Order Disconnected Subgroup Containment**: if `A` is a finite abelian group of odd
order, `S : Set A` is nonempty and symmetric (`S⁻¹ = S`), and `haarGraph A S` is disconnected,
then `H := Subgroup.closure S` is a proper subgroup containing `S`, and
`(haarGraph A S).Reachable (0, 1) (1, 1)`. -/
theorem disconnected_odd_symm_haarGraph_subset_proper_subgroup {A : Type*} [CommGroup A]
    (hodd : Odd (Nat.card A)) {S : Set A} (hS : S.Nonempty) (hinv : S⁻¹ = S)
    (hdisc : ¬ (haarGraph A S).Connected) :
    Subgroup.closure S < ⊤ ∧ S ⊆ (Subgroup.closure S : Set A) ∧
      (haarGraph A S).Reachable (0, 1) (1, 1) := by
  obtain ⟨s₀, hs₀⟩ := hS
  have hS_ne : S.Nonempty := ⟨s₀, hs₀⟩
  let a : A := s₀⁻¹
  have ha : (haarGraph A S).Reachable (0, 1) (1, a⁻¹) := by
    refine SimpleGraph.Adj.reachable ?_
    rw [haarGraph_adj_zero_one, inv_one, one_mul, inv_inv]
    exact hs₀
  let H₀ : Subgroup A := Subgroup.closure ((S * {a}) * (S * {a})⁻¹)
  obtain ⟨⟨hsub, _, hlt⟩, _, _, _⟩ := haarGraph_disconnected_wreath_components hS_ne hdisc ha
  have hS_mul_S_le : Subgroup.closure (S * S) ≤ H₀ := by
    rw [Subgroup.closure_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hy_inv : y⁻¹ ∈ S := by
      have := Set.ext_iff.mp hinv y
      simpa [Set.mem_inv] using this.mpr hy
    have hxa : x * a ∈ (H₀ : Set A) := hsub ⟨x, hx, a, rfl, rfl⟩
    have hya : y⁻¹ * a ∈ (H₀ : Set A) := hsub ⟨y⁻¹, hy_inv, a, rfl, rfl⟩
    have hdiv : (x * a) * (y⁻¹ * a)⁻¹ ∈ H₀ := H₀.mul_mem hxa (H₀.inv_mem hya)
    have heq : (x * a) * (y⁻¹ * a)⁻¹ = x * y := by
      dsimp [a]
      group
    rwa [heq] at hdiv
  have ha_sq : a * a ∈ H₀ := by
    have hs_inv : s₀⁻¹ ∈ S := by
      have := Set.ext_iff.mp hinv s₀
      simpa [Set.mem_inv] using this.mpr hs₀
    exact hS_mul_S_le (Subgroup.subset_closure ⟨s₀⁻¹, hs_inv, s₀⁻¹, hs_inv, rfl⟩)
  have hq_sq : (QuotientGroup.mk (s := H₀) a) ^ 2 = 1 := by
    rw [sq, ← QuotientGroup.mk_mul]
    exact (QuotientGroup.eq_one_iff (a * a)).mpr ha_sq
  have hord_dvd : orderOf (QuotientGroup.mk (s := H₀) a) ∣ 2 := orderOf_dvd_of_pow_eq_one hq_sq
  have hq_card_odd : Odd (Nat.card (A ⧸ H₀)) := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup H₀
    rw [hmul] at hodd
    exact (Nat.odd_mul.mp hodd).1
  have hord_dvd_card : orderOf (QuotientGroup.mk (s := H₀) a) ∣ Nat.card (A ⧸ H₀) :=
    orderOf_dvd_natCard _
  have hord_dvd_gcd :
      orderOf (QuotientGroup.mk (s := H₀) a) ∣ Nat.gcd 2 (Nat.card (A ⧸ H₀)) :=
    Nat.dvd_gcd hord_dvd hord_dvd_card
  have hgcd1 : Nat.gcd 2 (Nat.card (A ⧸ H₀)) = 1 := Nat.coprime_two_left.mpr hq_card_odd
  rw [hgcd1, Nat.dvd_one, orderOf_eq_one_iff] at hord_dvd_gcd
  have ha_in_H₀ : a ∈ H₀ := (QuotientGroup.eq_one_iff a).mp hord_dvd_gcd
  have hS_in_H₀ : S ⊆ (H₀ : Set A) := fun s hs ↦ by
    have hsa : s * a ∈ (H₀ : Set A) := hsub ⟨s, hs, a, rfl, rfl⟩
    have hmul := H₀.mul_mem hsa (H₀.inv_mem ha_in_H₀)
    rwa [mul_inv_cancel_right] at hmul
  have hcl_le : Subgroup.closure S ≤ H₀ := (Subgroup.closure_le H₀).mpr hS_in_H₀
  have hcl_lt : Subgroup.closure S < ⊤ := lt_of_le_of_lt hcl_le hlt
  have h01 : (haarGraph A S).Reachable (0, 1) (1, 1) := by
    have hs₀_inv : s₀⁻¹ ∈ S := by
      have := Set.ext_iff.mp hinv s₀
      simpa [Set.mem_inv] using this.mpr hs₀
    have hstep2 : ∀ x : A, (haarGraph A S).Reachable (0, x) (0, x * (s₀ * s₀)) := fun x ↦ by
      have h1 : (haarGraph A S).Adj (0, x) (1, x * s₀) := by
        rw [haarGraph_adj_zero_one, inv_mul_cancel_left]; exact hs₀
      have h2 : (haarGraph A S).Adj (1, x * s₀) (0, x * (s₀ * s₀)) := by
        rw [haarGraph_adj_one_zero]
        have heq : (x * (s₀ * s₀))⁻¹ * (x * s₀) = s₀⁻¹ := by group
        rw [heq]
        exact hs₀_inv
      exact (SimpleGraph.Adj.reachable h1).trans (SimpleGraph.Adj.reachable h2)
    have hpow : ∀ k : ℕ, (haarGraph A S).Reachable (0, 1) (0, (s₀ * s₀) ^ k) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hk := hstep2 ((s₀ * s₀) ^ k)
        rw [← pow_succ] at hk
        exact ih.trans hk
    have hord_s_odd : Odd (orderOf s₀) :=
      Odd.of_dvd_nat hodd (orderOf_dvd_natCard s₀)
    obtain ⟨m, hm⟩ := hord_s_odd
    have hpow_eq : (s₀ * s₀) ^ m = s₀⁻¹ := by
      apply mul_left_cancel (a := s₀)
      calc
        s₀ * (s₀ * s₀) ^ m = s₀ * s₀ ^ (2 * m) := by rw [← sq, ← pow_mul]
        _ = s₀ ^ (2 * m + 1) := (pow_succ' s₀ (2 * m)).symm
        _ = s₀ ^ orderOf s₀ := by rw [hm]
        _ = 1 := pow_orderOf_eq_one s₀
        _ = s₀ * s₀⁻¹ := (mul_inv_cancel s₀).symm
    have hr0 : (haarGraph A S).Reachable (0, 1) (0, s₀⁻¹) := hpow_eq ▸ hpow m
    have hadj : (haarGraph A S).Adj (0, s₀⁻¹) (1, 1) := by
      rw [haarGraph_adj_zero_one, inv_inv, mul_one]
      exact hs₀
    exact hr0.trans (SimpleGraph.Adj.reachable hadj)
  exact ⟨hcl_lt, Subgroup.subset_closure, h01⟩

/-- Nontrivial-group variant of odd-order disconnected subgroup containment: if `A` is a nontrivial
finite abelian group of odd order and `S⁻¹ = S` with `haarGraph A S` disconnected, then
`∃ H : Subgroup A, H < ⊤ ∧ S ⊆ (H : Set A)`. -/
theorem exists_proper_subgroup_of_disconnected_odd_symm_haarGraph {A : Type*} [CommGroup A]
    [Nontrivial A] (hodd : Odd (Nat.card A)) {S : Set A} (hinv : S⁻¹ = S)
    (hdisc : ¬ (haarGraph A S).Connected) :
    ∃ H : Subgroup A, H < ⊤ ∧ S ⊆ (H : Set A) := by
  by_cases hS : S.Nonempty
  · obtain ⟨hlt, hsub, _⟩ :=
      disconnected_odd_symm_haarGraph_subset_proper_subgroup hodd hS hinv hdisc
    exact ⟨Subgroup.closure S, hlt, hsub⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    subst hS
    exact ⟨⊥, bot_lt_top, Set.empty_subset _⟩

private lemma set_compl_eq_of_disjoint_union {α : Type*} {A₀ A₁ B₀ B₁ : Set α}
    (hdisjB : Disjoint B₀ B₁) (hunB : B₀ ∪ B₁ = Set.univ)
    (hdisjA : Disjoint A₀ A₁) (hunA : A₀ ∪ A₁ = Set.univ)
    (h0 : A₀ = B₀) : A₁ = B₁ := by
  ext x
  have hBx : x ∈ B₀ ∨ x ∈ B₁ := by
    change x ∈ B₀ ∪ B₁
    rw [hunB]
    exact Set.mem_univ x
  have hAx : x ∈ A₀ ∨ x ∈ A₁ := by
    change x ∈ A₀ ∪ A₁
    rw [hunA]
    exact Set.mem_univ x
  constructor
  · intro hx1
    rcases hBx with hx0 | hx1B
    · rw [← h0] at hx0
      exact False.elim (Set.disjoint_left.mp hdisjA hx0 hx1)
    · exact hx1B
  · intro hx1B
    rcases hAx with hx0 | hx1
    · rw [h0] at hx0
      exact False.elim (Set.disjoint_left.mp hdisjB hx0 hx1B)
    · exact hx1

/-- Orbit equivalence characterization for `φ⁻¹ \widehat{G}_L φ`: its set of orbits equals
`haarBipartition G` if and only if `(φ⁻¹ : _ → _) '' haarPart G 0 ∈ haarBipartition G`. -/
theorem range_orbit_conj_haarLeftRegSubgroup_eq_iff {G : Type*} [Group G]
    (φ : Equiv.Perm (ZMod 2 × G)) :
    Set.range (MulAction.orbit
        ((haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom)) =
      haarBipartition G ↔
      ((φ⁻¹ : Equiv.Perm (ZMod 2 × G)) : ZMod 2 × G → ZMod 2 × G) '' haarPart G 0 ∈
        haarBipartition G := by
  let H := (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom
  let ψinv : Equiv.Perm (ZMod 2 × G) := φ⁻¹
  let img : ZMod 2 → Set (ZMod 2 × G) := fun i ↦
    (ψinv : ZMod 2 × G → ZMod 2 × G) '' haarPart G i
  have horb : ∀ (i : ZMod 2) (x : G),
      MulAction.orbit H (ψinv (i, x)) = img i := fun i x ↦ by
    ext p
    simp only [H, img, ψinv, MulAction.mem_orbit_iff, Subtype.exists, Subgroup.mem_map,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mem_haarLeftRegSubgroup_iff,
      Set.mem_image, mem_haarPart_iff]
    constructor
    · rintro ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(i, g * x), rfl, ?_⟩
      change (φ⁻¹ : Equiv.Perm (ZMod 2 × G)) (i, g * x) =
        ((φ⁻¹ * haarLeftTrans g * (φ⁻¹)⁻¹ : Equiv.Perm (ZMod 2 × G)) (φ⁻¹ (i, x)))
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, inv_inv]
      have h1 : φ (φ⁻¹ (i, x)) = (i, x) := φ.apply_symm_apply (i, x)
      rw [h1, haarLeftTrans_apply]
    · rintro ⟨⟨j, y⟩, hj, rfl⟩
      change j = i at hj
      subst hj
      refine ⟨φ⁻¹ * haarLeftTrans (y * x⁻¹) * φ,
        ⟨haarLeftTrans (y * x⁻¹), ⟨y * x⁻¹, rfl⟩, by simp [inv_inv]⟩, ?_⟩
      change ((φ⁻¹ * haarLeftTrans (y * x⁻¹) * φ : Equiv.Perm (ZMod 2 × G)) (φ⁻¹ (j, x))) =
        (φ⁻¹ : Equiv.Perm (ZMod 2 × G)) (j, y)
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      have h1 : φ (φ⁻¹ (j, x)) = (j, x) := φ.apply_symm_apply (j, x)
      rw [h1, haarLeftTrans_apply, inv_mul_cancel_right]
  have hrange : Set.range (MulAction.orbit H) = {img 0, img 1} := by
    ext B
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl⟩
      obtain ⟨⟨i, x⟩, hq⟩ := ψinv.surjective p
      rw [← hq]
      rcases zmodTwo_cases i with rfl | rfl
      · exact Or.inl (horb 0 x)
      · exact Or.inr (horb 1 x)
    · rintro (rfl | rfl)
      · exact ⟨ψinv (0, 1), horb 0 1⟩
      · exact ⟨ψinv (1, 1), horb 1 1⟩
  have hdisj : Disjoint (img 0) (img 1) := by
    rw [Set.disjoint_left]
    rintro p ⟨q₀, hq₀, rfl⟩ ⟨q₁, hq₁, hq⟩
    have hq' : q₁ = q₀ := (φ⁻¹ : Equiv.Perm (ZMod 2 × G)).injective hq
    rw [hq'] at hq₁
    exact zero_ne_one (hq₀.symm.trans hq₁)
  have hunion : img 0 ∪ img 1 = Set.univ := by
    dsimp [img]
    rw [← Set.image_union, haarPart_zero_union_one, Set.image_univ]
    exact (φ⁻¹ : Equiv.Perm (ZMod 2 × G)).surjective.range_eq
  have hcompl : img 0 = haarPart G 0 ↔ img 1 = haarPart G 1 :=
    ⟨set_compl_eq_of_disjoint_union (disjoint_haarPart_zero_one G) (haarPart_zero_union_one G)
        hdisj hunion,
      set_compl_eq_of_disjoint_union (disjoint_haarPart_zero_one G).symm
        (by rw [Set.union_comm, haarPart_zero_union_one]) hdisj.symm
        (by rw [Set.union_comm]; exact hunion)⟩
  have hcompl' : img 0 = haarPart G 1 ↔ img 1 = haarPart G 0 :=
    ⟨set_compl_eq_of_disjoint_union (disjoint_haarPart_zero_one G).symm
        (by rw [Set.union_comm, haarPart_zero_union_one]) hdisj hunion,
      set_compl_eq_of_disjoint_union (disjoint_haarPart_zero_one G) (haarPart_zero_union_one G)
        hdisj.symm (by rw [Set.union_comm]; exact hunion)⟩
  rw [hrange]
  simp only [mem_haarBipartition_iff]
  change ({img 0, img 1} : Set (Set (ZMod 2 × G))) = haarBipartition G ↔
    img 0 = haarPart G 0 ∨ img 0 = haarPart G 1
  constructor
  · intro heq
    have hmem : img 0 ∈ haarBipartition G := by
      rw [← heq]
      exact Set.mem_insert _ _
    exact (mem_haarBipartition_iff).mp hmem
  · rintro (h0 | h1)
    · rw [h0, hcompl.mp h0]
      rfl
    · rw [h1, hcompl'.mp h1, Set.pair_comm]
      rfl

/-- **Bipartition-Preservation Criterion for Connected Haar Graphs**: if
`φ : Equiv.Perm (ZMod 2 × G)` satisfies `φ⁻¹ \widehat{G}_L φ ≤ Aut(Haar(G, S))` AND
`permMapGraph φ (haarGraph G S)` is a Haar graph of `G`, and
`(φ⁻¹ : _ → _) '' haarPart G 0 ∉ haarBipartition G` (equivalently the orbits of
`φ⁻¹ \widehat{G}_L φ` are not `haarBipartition G`), then `haarGraph G S` is disconnected. -/
theorem not_connected_of_not_preserve_haarBipartition {G : Type*} [Group G] (S : Set G)
    (φ : Equiv.Perm (ZMod 2 × G))
    (_hsub : (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤
      objAutSubgroup (haarGraph G S))
    (hhaar : permMapGraph φ (haarGraph G S) ∈ Set.range (haarGraph G))
    (hnot : ((φ⁻¹ : Equiv.Perm (ZMod 2 × G)) : ZMod 2 × G → ZMod 2 × G) '' haarPart G 0 ∉
      haarBipartition G) :
    ¬ (haarGraph G S).Connected := by
  rcases hhaar with ⟨T, hT⟩
  let A0 : Set (ZMod 2 × G) :=
    ((φ⁻¹ : Equiv.Perm (ZMod 2 × G)) : ZMod 2 × G → ZMod 2 × G) '' haarPart G 0
  let A1 : Set (ZMod 2 × G) :=
    ((φ⁻¹ : Equiv.Perm (ZMod 2 × G)) : ZMod 2 × G → ZMod 2 × G) '' haarPart G 1
  have hdisjA : Disjoint A0 A1 := by
    rw [Set.disjoint_left]
    rintro p ⟨q₀, hq₀, rfl⟩ ⟨q₁, hq₁, hq⟩
    have hq' : q₁ = q₀ := (φ⁻¹ : Equiv.Perm (ZMod 2 × G)).injective hq
    rw [hq'] at hq₁
    exact zero_ne_one (hq₀.symm.trans hq₁)
  have hunionA : A0 ∪ A1 = Set.univ := by
    dsimp [A0, A1]
    rw [← Set.image_union, haarPart_zero_union_one, Set.image_univ]
    exact (φ⁻¹ : Equiv.Perm (ZMod 2 × G)).surjective.range_eq
  have hbip_inv : (haarGraph G S).IsBipartiteWith A0 A1 := by
    refine ⟨hdisjA, fun u v huv ↦ ?_⟩
    have hadjT : (haarGraph G T).Adj (φ u) (φ v) := by
      rw [hT, permMapGraph_adj_apply]
      exact huv
    rcases (haarGraph_isBipartiteWith G T).mem_of_adj hadjT with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · exact Or.inl ⟨⟨φ u, h0, φ.symm_apply_apply u⟩, ⟨φ v, h1, φ.symm_apply_apply v⟩⟩
    · exact Or.inr ⟨⟨φ u, h1, φ.symm_apply_apply u⟩, ⟨φ v, h0, φ.symm_apply_apply v⟩⟩
  let U : Set (ZMod 2 × G) := (haarPart G 0 ∩ A0) ∪ (haarPart G 1 ∩ A1)
  let V : Set (ZMod 2 × G) := (haarPart G 0 ∩ A1) ∪ (haarPart G 1 ∩ A0)
  have hU_ne : U.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h00 : haarPart G 0 ∩ A0 = ∅ := Set.subset_empty_iff.mp (hemp ▸ Set.subset_union_left)
    have h11 : haarPart G 1 ∩ A1 = ∅ := Set.subset_empty_iff.mp (hemp ▸ Set.subset_union_right)
    have hA0_eq : A0 = haarPart G 1 := by
      ext p
      constructor
      · intro hp
        rcases zmodTwo_cases p.1 with hp0 | hp1
        · have : p ∈ haarPart G 0 ∩ A0 := ⟨hp0, hp⟩
          rw [h00] at this
          exact False.elim this
        · exact hp1
      · intro hp
        have hp_u : p ∈ A0 ∪ A1 := hunionA ▸ Set.mem_univ p
        rcases hp_u with hp0 | hp1
        · exact hp0
        · have : p ∈ haarPart G 1 ∩ A1 := ⟨hp, hp1⟩
          rw [h11] at this
          exact False.elim this
    exact hnot ((mem_haarBipartition_iff).mpr (Or.inr hA0_eq))
  have hV_ne : V.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h01 : haarPart G 0 ∩ A1 = ∅ := Set.subset_empty_iff.mp (hemp ▸ Set.subset_union_left)
    have h10 : haarPart G 1 ∩ A0 = ∅ := Set.subset_empty_iff.mp (hemp ▸ Set.subset_union_right)
    have hA0_eq : A0 = haarPart G 0 := by
      ext p
      constructor
      · intro hp
        rcases zmodTwo_cases p.1 with hp0 | hp1
        · exact hp0
        · have : p ∈ haarPart G 1 ∩ A0 := ⟨hp1, hp⟩
          rw [h10] at this
          exact False.elim this
      · intro hp
        have hp_u : p ∈ A0 ∪ A1 := hunionA ▸ Set.mem_univ p
        rcases hp_u with hp0 | hp1
        · exact hp0
        · have : p ∈ haarPart G 0 ∩ A1 := ⟨hp, hp1⟩
          rw [h01] at this
          exact False.elim this
    exact hnot ((mem_haarBipartition_iff).mpr (Or.inl hA0_eq))
  have hno_cross : ∀ u v : ZMod 2 × G, u ∈ U → v ∈ V → ¬ (haarGraph G S).Adj u v := by
    intro u v hu hv hadj
    rcases (haarGraph_isBipartiteWith G S).mem_of_adj hadj with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩ <;>
      rcases hbip_inv.mem_of_adj hadj with ⟨huA0, hvA1⟩ | ⟨huA1, hvA0⟩
    · rcases hv with ⟨hv0', _⟩ | ⟨_, hvA0'⟩
      · exact zero_ne_one (hv0'.symm.trans hv1)
      · exact Set.disjoint_left.mp hdisjA hvA0' hvA1
    · rcases hu with ⟨_, huA0'⟩ | ⟨hu1', _⟩
      · exact Set.disjoint_left.mp hdisjA huA0' huA1
      · exact zero_ne_one (hu0.symm.trans hu1')
    · rcases hu with ⟨hu0', _⟩ | ⟨_, huA1'⟩
      · exact zero_ne_one (hu0'.symm.trans hu1)
      · exact Set.disjoint_left.mp hdisjA huA0 huA1'
    · rcases hv with ⟨_, hvA1'⟩ | ⟨hv1', _⟩
      · exact Set.disjoint_left.mp hdisjA hvA0 hvA1'
      · exact one_ne_zero (hv1'.symm.trans hv0)
  have hU_closed : ∀ {u w : ZMod 2 × G}, u ∈ U → (haarGraph G S).Walk u w → w ∈ U := by
    have hUV : ∀ p : ZMod 2 × G, p ∈ U ∨ p ∈ V := fun p ↦ by
      rcases zmodTwo_cases p.1 with hp0 | hp1 <;>
        have hpu : p ∈ A0 ∪ A1 := hunionA ▸ Set.mem_univ p
      · rcases hpu with hpA0 | hpA1
        · exact Or.inl (Or.inl ⟨hp0, hpA0⟩)
        · exact Or.inr (Or.inl ⟨hp0, hpA1⟩)
      · rcases hpu with hpA0 | hpA1
        · exact Or.inr (Or.inr ⟨hp1, hpA0⟩)
        · exact Or.inl (Or.inr ⟨hp1, hpA1⟩)
    intro u w hu walk
    induction walk with
    | nil => exact hu
    | @cons x y z hadj _ ih =>
      apply ih
      rcases hUV y with hyU | hyV
      · exact hyU
      · exact False.elim (hno_cross x y hu hyV hadj)
  have hUV_disj : Disjoint U V := by
    rw [Set.disjoint_left]
    intro p hpU hpV
    rcases hpU with ⟨hp0, hpA0⟩ | ⟨hp1, hpA1⟩ <;> rcases hpV with ⟨hp0', hpA1'⟩ | ⟨hp1', hpA0'⟩
    · exact Set.disjoint_left.mp hdisjA hpA0 hpA1'
    · exact zero_ne_one (hp0.symm.trans hp1')
    · exact one_ne_zero (hp1.symm.trans hp0')
    · exact Set.disjoint_left.mp hdisjA hpA0' hpA1
  intro hconn
  obtain ⟨u, hu⟩ := hU_ne
  obtain ⟨v, hv⟩ := hV_ne
  obtain ⟨walk⟩ := hconn.preconnected u v
  exact Set.disjoint_left.mp hUV_disj (hU_closed hu walk) hv

private lemma not_odd_orderOf_of_adj_apply {V : Type*} {Γ : SimpleGraph V}
    (hbip : Γ.IsBipartite) (σ : Γ ≃g Γ) (u : V) (hadj : Γ.Adj u (σ u)) :
    ¬ Odd (orderOf σ) := by
  intro hodd
  rcases hbip with ⟨col⟩
  let c := Γ.recolorOfEquiv finTwoEquiv col
  have hc_step : ∀ {x y : V}, Γ.Adj x y → c y = !(c x) := fun {x y} hxy ↦ by
    have hne := c.valid hxy
    cases hcx : c x <;> cases hcy : c y <;> simp_all
  have hadj_pow : ∀ k : ℕ, Γ.Adj ((σ ^ k) u) ((σ ^ (k + 1)) u) := fun k ↦ by
    induction k with
    | zero => simpa using hadj
    | succ k ih =>
      have hk : ((σ ^ (k + 1)) u) = σ ((σ ^ k) u) := by
        rw [pow_succ']
        rfl
      have hk1 : ((σ ^ (k + 2)) u) = σ ((σ ^ (k + 1)) u) := by
        rw [pow_succ']
        rfl
      rw [hk, hk1]
      exact σ.map_rel_iff.mpr ih
  have hc_pow : ∀ k : ℕ, c ((σ ^ k) u) = if Even k then c u else !(c u) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hc_step (hadj_pow k), ih]
      by_cases hk : Even k
      · have hodd' : ¬ Even (k + 1) := by
          rw [Nat.even_add_one]
          exact fun h ↦ h hk
        simp [hk, hodd']
      · have hev : Even (k + 1) := (Nat.even_add_one).mpr hk
        simp [hk, hev]
  have hord := hc_pow (orderOf σ)
  have h1 : (σ ^ orderOf σ) u = u := by
    rw [pow_orderOf_eq_one]
    rfl
  have hnot_even : ¬ Even (orderOf σ) := Nat.not_even_iff_odd.mpr hodd
  rw [h1, ite_eq_right_of_eq_false _ _ (eq_false hnot_even)] at hord
  cases hcu : c u <;> simp [hcu] at hord

/-- **Odd-Order Haar-Graph Preservation**: on a finite group `G` of odd order, if
`φ⁻¹ \widehat{G}_L φ ≤ objAutSubgroup (haarGraph G S)`, then `permMapGraph φ (haarGraph G S)` is
a Haar graph of `G` (`∈ Set.range (haarGraph G)`), because no edge of `haarGraph G S` can join two
vertices in the same `φ⁻¹(B_i)`. -/
theorem permMapGraph_mem_range_haarGraph_of_odd_card {G : Type*} [Group G]
    (hodd : Odd (Nat.card G)) (S : Set G) (φ : Equiv.Perm (ZMod 2 × G))
    (hsub : (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤
      objAutSubgroup (haarGraph G S)) :
    permMapGraph φ (haarGraph G S) ∈ Set.range (haarGraph G) := by
  have hbip : (permMapGraph φ (haarGraph G S)).IsBipartiteWith (haarPart G 0) (haarPart G 1) := by
    refine ⟨disjoint_haarPart_zero_one G, fun ⟨i, x⟩ ⟨j, y⟩ hadj ↦ ?_⟩
    have hij : i ≠ j := by
      intro hij
      subst hij
      let g : G := y * x⁻¹
      let σperm : Equiv.Perm (ZMod 2 × G) := φ⁻¹ * haarLeftTrans g * φ
      have hσ_mem : σperm ∈ objAutSubgroup (haarGraph G S) := by
        apply hsub
        refine ⟨haarLeftTrans g, ⟨g, rfl⟩, ?_⟩
        simp [σperm]
      obtain ⟨σ, hσ⟩ := (mem_objAutSubgroup_simpleGraph_iff (haarGraph G S) σperm).mp hσ_mem
      have hpow_g : g ^ Nat.card G = 1 := pow_card_eq_one'
      have hpow_lt : haarLeftTrans g ^ Nat.card G = 1 := by
        rw [← haarLeftRegHom_def, ← map_pow, hpow_g, map_one]
      have hpow_σperm : σperm ^ Nat.card G = 1 := by
        have hconj : σperm = MulAut.conj φ⁻¹ (haarLeftTrans g) := by
          simp [σperm]
        rw [hconj, ← map_pow, hpow_lt, map_one]
      have hpow_σ : σ ^ Nat.card G = 1 := by
        apply graphAutToPermHom_injective (haarGraph G S)
        rw [map_pow, map_one, graphAutToPermHom_def]
        exact hσ ▸ hpow_σperm
      have hord_dvd : orderOf σ ∣ Nat.card G := orderOf_dvd_of_pow_eq_one hpow_σ
      have hord_odd : Odd (orderOf σ) := Odd.of_dvd_nat hodd hord_dvd
      have hadj_inv : (haarGraph G S).Adj (φ⁻¹ (i, x)) (φ⁻¹ (i, y)) := by
        rwa [← permMapGraph_adj]
      have hσ_apply : σ (φ⁻¹ (i, x)) = φ⁻¹ (i, y) := by
        change σ.toEquiv (φ⁻¹ (i, x)) = φ⁻¹ (i, y)
        rw [hσ]
        change (φ⁻¹ : Equiv.Perm (ZMod 2 × G)) (haarLeftTrans g (φ (φ⁻¹ (i, x)))) = φ⁻¹ (i, y)
        have hinv : φ (φ⁻¹ (i, x)) = (i, x) := φ.apply_symm_apply (i, x)
        rw [hinv, haarLeftTrans_apply]
        dsimp [g]
        rw [inv_mul_cancel_right]
      rw [← hσ_apply] at hadj_inv
      exact not_odd_orderOf_of_adj_apply (haarGraph_isBipartite G S) σ (φ⁻¹ (i, x))
        hadj_inv hord_odd
    rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
    · exact False.elim (hij rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact False.elim (hij rfl)
  have hHaar : IsHaarObject G (permMapGraph φ (haarGraph G S)) := by
    rw [isHaarObject_def, ← perm_smul_simpleGraph, objAutSubgroup_smul]
    rintro _ ⟨g, rfl⟩
    have hmem : φ⁻¹ * haarLeftRegHom G g * φ ∈ objAutSubgroup (haarGraph G S) := by
      apply hsub
      exact ⟨haarLeftRegHom G g, ⟨g, rfl⟩, by simp [mul_assoc]⟩
    exact ⟨φ⁻¹ * haarLeftRegHom G g * φ, hmem, by simp [mul_assoc]⟩
  exact ⟨_, (eq_haarGraph_of_isHaarObject hbip hHaar).symm⟩

/-- Unconditional odd-order bipartition preservation: for any finite group `G` of odd order, if
`φ⁻¹ \widehat{G}_L φ ≤ Aut(Haar(G, S))` does not have `haarBipartition G` as its orbits, then
`haarGraph G S` is disconnected. -/
theorem not_connected_of_not_preserve_haarBipartition_of_odd_card {G : Type*} [Group G]
    (hodd : Odd (Nat.card G)) (S : Set G) (φ : Equiv.Perm (ZMod 2 × G))
    (hsub : (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤
      objAutSubgroup (haarGraph G S))
    (hnot : Set.range (MulAction.orbit
        ((haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom)) ≠
      haarBipartition G) :
    ¬ (haarGraph G S).Connected := by
  have hhaar := permMapGraph_mem_range_haarGraph_of_odd_card hodd S φ hsub
  have hnot' : ((φ⁻¹ : Equiv.Perm (ZMod 2 × G)) : ZMod 2 × G → ZMod 2 × G) '' haarPart G 0 ∉
      haarBipartition G := by
    rwa [← range_orbit_conj_haarLeftRegSubgroup_eq_iff]
  exact not_connected_of_not_preserve_haarBipartition S φ hsub hhaar hnot'

/-- **Counterexample to Unscoped Bipartition Preservation on Even-Order Groups**: on
`G = Multiplicative (ZMod 2)` and `S = Set.univ` (`K_{2, 2} = C_4`), the swap
`φ := Equiv.swap (0, Multiplicative.ofAdd 1) (1, 1)` satisfies
`φ⁻¹ \widehat{G}_L φ ≤ objAutSubgroup (haarGraph G S)` AND
`Set.range (MulAction.orbit (φ⁻¹ \widehat{G}_L φ)) ≠ haarBipartition G`, yet `haarGraph G S` is
connected (`(haarGraph G S).Connected`). -/
theorem lemma_4_7_even_order_counterexample :
    let G := Multiplicative (ZMod 2)
    let S : Set G := Set.univ
    let φ : Equiv.Perm (ZMod 2 × G) :=
      Equiv.swap (0, Multiplicative.ofAdd (1 : ZMod 2)) (1, (1 : G))
    (haarGraph G S).Connected ∧
      (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤
        objAutSubgroup (haarGraph G S) ∧
      Set.range (MulAction.orbit
          ((haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom)) ≠
        haarBipartition G := by
  intro G S φ
  have hconn : (haarGraph G S).Connected := by
    refine ⟨fun ⟨i, x⟩ ⟨j, y⟩ ↦ ?_⟩
    have h01 : ∀ u v : G, (haarGraph G S).Adj (0, u) (1, v) := fun u v ↦ by
      rw [haarGraph_adj_zero_one]
      exact Set.mem_univ _
    rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
    · exact (SimpleGraph.Adj.reachable (h01 x 1)).trans (SimpleGraph.Adj.reachable (h01 y 1)).symm
    · exact SimpleGraph.Adj.reachable (h01 x y)
    · exact (SimpleGraph.Adj.reachable (h01 y x)).symm
    · exact (SimpleGraph.Adj.reachable (h01 1 x)).symm.trans (SimpleGraph.Adj.reachable (h01 1 y))
  have hsub : (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤
      objAutSubgroup (haarGraph G S) := by
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    rw [mem_objAutSubgroup_simpleGraph_iff]
    refine ⟨{ toEquiv := MulAut.conj φ⁻¹ (haarLeftTrans g)
              map_rel_iff' := by
                intro p q
                have hconj : MulAut.conj φ⁻¹ (haarLeftTrans g) =
                    if g = 1 then 1 else haarSwap G := by
                  have hg : g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
                    rcases eq_or_ne g 1 with rfl | hne
                    · exact Or.inl rfl
                    · right
                      rcases zmodTwo_cases g.toAdd with h0 | h1
                      · exact False.elim (hne (by simpa using congrArg Multiplicative.ofAdd h0))
                      · exact congrArg Multiplicative.ofAdd h1
                  rcases hg with rfl | rfl
                  · have h1 : haarLeftTrans (1 : G) = 1 := map_one (haarLeftRegHom G)
                    change φ⁻¹ * haarLeftTrans (1 : G) * (φ⁻¹)⁻¹ = 1
                    rw [h1]
                    simp
                  · have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : G) := by
                      intro h
                      have : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h
                      exact absurd this (by decide)
                    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
                    have hφinv : φ⁻¹ = φ := Equiv.swap_inv _ _
                    change φ⁻¹ * haarLeftTrans (Multiplicative.ofAdd (1 : ZMod 2)) * (φ⁻¹)⁻¹ =
                      haarSwap G
                    rw [hφinv, hφinv]
                    ext ⟨i, x⟩
                    · have hx : x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
                        rcases zmodTwo_cases x.toAdd with h0 | h1
                        · left; exact congrArg Multiplicative.ofAdd h0
                        · right; exact congrArg Multiplicative.ofAdd h1
                      rcases zmodTwo_cases i with rfl | rfl <;> rcases hx with rfl | rfl <;>
                        decide
                    · have hx : x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
                        rcases zmodTwo_cases x.toAdd with h0 | h1
                        · left; exact congrArg Multiplicative.ofAdd h0
                        · right; exact congrArg Multiplicative.ofAdd h1
                      rcases zmodTwo_cases i with rfl | rfl <;> rcases hx with rfl | rfl
                      · decide
                      · change ((φ (haarLeftTrans (Multiplicative.ofAdd 1)
                            (φ (0, Multiplicative.ofAdd 1)))).2).toAdd =
                          ((haarSwap G (0, Multiplicative.ofAdd 1)).2).toAdd
                        have : φ (0, Multiplicative.ofAdd (1 : ZMod 2)) = (1, 1) :=
                          Equiv.swap_apply_left _ _
                        rw [this, haarLeftTrans_apply, mul_one]
                        have h2 : φ (1, Multiplicative.ofAdd (1 : ZMod 2)) =
                            (1, Multiplicative.ofAdd (1 : ZMod 2)) :=
                          Equiv.swap_apply_of_ne_of_ne
                            (fun h ↦ one_ne_zero (congrArg Prod.fst h))
                            (fun h ↦ by
                              have := congrArg (fun q : ZMod 2 × G ↦ q.2.toAdd) h
                              exact absurd this (by decide))
                        rw [h2]
                        simp [haarSwap_apply]
                      · change ((φ (haarLeftTrans (Multiplicative.ofAdd 1) (φ (1, 1)))).2).toAdd =
                          ((haarSwap G (1, 1)).2).toAdd
                        have : φ (1, (1 : G)) = (0, Multiplicative.ofAdd (1 : ZMod 2)) :=
                          Equiv.swap_apply_right _ _
                        rw [this, haarLeftTrans_apply]
                        have hmul : Multiplicative.ofAdd (1 : ZMod 2) *
                            Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
                          apply Multiplicative.toAdd.injective
                          decide
                        rw [hmul]
                        have h2 : φ (0, (1 : G)) = (0, 1) :=
                          Equiv.swap_apply_of_ne_of_ne
                            (fun h ↦ by
                              have := congrArg (fun q : ZMod 2 × G ↦ q.2.toAdd) h
                              exact absurd this (by decide))
                            (fun h ↦ zero_ne_one (congrArg Prod.fst h))
                        rw [h2]
                        simp [haarSwap_apply]
                      · change ((φ (haarLeftTrans (Multiplicative.ofAdd 1)
                            (φ (1, Multiplicative.ofAdd 1)))).2).toAdd =
                          ((haarSwap G (1, Multiplicative.ofAdd 1)).2).toAdd
                        have h1 : φ (1, Multiplicative.ofAdd (1 : ZMod 2)) =
                            (1, Multiplicative.ofAdd (1 : ZMod 2)) :=
                          Equiv.swap_apply_of_ne_of_ne
                            (fun h ↦ one_ne_zero (congrArg Prod.fst h))
                            (fun h ↦ by
                              have := congrArg (fun q : ZMod 2 × G ↦ q.2.toAdd) h
                              exact absurd this (by decide))
                        rw [h1, haarLeftTrans_apply]
                        have hmul : Multiplicative.ofAdd (1 : ZMod 2) *
                            Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
                          apply Multiplicative.toAdd.injective
                          decide
                        rw [hmul, Equiv.swap_apply_right]
                        simp [haarSwap_apply]
                change (haarGraph G S).Adj ((MulAut.conj φ⁻¹ (haarLeftTrans g)) p)
                    ((MulAut.conj φ⁻¹ (haarLeftTrans g)) q) ↔ (haarGraph G S).Adj p q
                rw [hconj]
                split_ifs
                · rfl
                · have hswap := permMapGraph_haarSwap (G := G) S
                  have hinvS : S⁻¹ = S := by ext x; simp [S]
                  rw [hinvS] at hswap
                  have hadj := permMapGraph_adj_apply (haarSwap G) (haarGraph G S) p q
                  rwa [hswap] at hadj }, rfl⟩
  have hnot : Set.range (MulAction.orbit
      ((haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom)) ≠ haarBipartition G := by
    intro heq
    have heq' := (range_orbit_conj_haarLeftRegSubgroup_eq_iff φ).mp heq
    rw [mem_haarBipartition_iff] at heq'
    rcases heq' with h0 | h1
    · have hmem : (1, (1 : G)) ∈
          ((φ⁻¹ : Equiv.Perm (ZMod 2 × G)) : ZMod 2 × G → ZMod 2 × G) '' haarPart G 0 := by
        refine ⟨(0, Multiplicative.ofAdd (1 : ZMod 2)), rfl, ?_⟩
        rw [Equiv.swap_inv, Equiv.swap_apply_left]
      rw [h0] at hmem
      exact one_ne_zero hmem
    · have hmem : (0, (1 : G)) ∈
          ((φ⁻¹ : Equiv.Perm (ZMod 2 × G)) : ZMod 2 × G → ZMod 2 × G) '' haarPart G 0 := by
        refine ⟨(0, (1 : G)), rfl, ?_⟩
        rw [Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne]
        · intro h
          have := congrArg (fun q : ZMod 2 × G ↦ q.2.toAdd) h
          exact absurd this (by decide)
        · intro h
          exact zero_ne_one (congrArg Prod.fst h)
      rw [h1] at hmem
      exact zero_ne_one hmem
  exact ⟨hconn, hsub, hnot⟩

end OddOrderAndBipartition

/-! ### 2. Sabidussi Bi-Cayley Lemma 4.18, Relabelings, and Example 4.23 -/

section SabidussiBiCayleyAndExample423

/-- A permutation subgroup `H ≤ Equiv.Perm V` is semitransitive if it has exactly `2` orbits
on `V`. -/
def IsSemitransitive {V : Type*} (H : Subgroup (Equiv.Perm V)) : Prop :=
  Nat.card (Quotient (MulAction.orbitRel H V)) = 2

/-- Definitional unfolding of `IsSemitransitive`. -/
lemma isSemitransitive_def {V : Type*} (H : Subgroup (Equiv.Perm V)) :
    IsSemitransitive H = (Nat.card (Quotient (MulAction.orbitRel H V)) = 2) := rfl

/-- Underlying bijection `(0, g) ↦ g • u`, `(1, g) ↦ g • w` for Sabidussi's bi-Cayley
representation. -/
noncomputable def sabidussiBiCayleyEquiv {V : Type*} (Γ : SimpleGraph V) (U W : Set V)
    (hbip : Γ.IsBipartiteWith U W) (H : Subgroup (Equiv.Perm V))
    (hsemi : ∀ (g : H) (v : V), g • v = v → g = 1)
    (u w : V) (hU_orb : U = MulAction.orbit H u) (hW_orb : W = MulAction.orbit H w)
    (hcov : U ∪ W = Set.univ) :
    ZMod 2 × H ≃ V :=
  Equiv.ofBijective (fun p : ZMod 2 × H ↦ if p.1 = 0 then p.2 • u else p.2 • w) (by
    classical
    have hdisj : Disjoint U W := hbip.disjoint
    constructor
    · rintro ⟨i₁, g₁⟩ ⟨i₂, g₂⟩ heq
      dsimp only at heq
      rcases zmodTwo_cases i₁ with rfl | rfl <;> rcases zmodTwo_cases i₂ with rfl | rfl
      · simp only [↓reduceIte] at heq
        have hfix : (g₂⁻¹ * g₁) • u = u := by
          rw [mul_smul, heq, inv_smul_smul]
        have hg : g₂⁻¹ * g₁ = 1 := hsemi (g₂⁻¹ * g₁) u hfix
        exact Prod.ext rfl (inv_mul_eq_one.mp hg).symm
      · simp only [↓reduceIte, one_ne_zero] at heq
        have hu' : g₁ • u ∈ U := hU_orb ▸ ⟨g₁, rfl⟩
        have hw' : g₂ • w ∈ W := hW_orb ▸ ⟨g₂, rfl⟩
        rw [heq] at hu'
        exact False.elim (Set.disjoint_left.mp hdisj hu' hw')
      · simp only [↓reduceIte, one_ne_zero] at heq
        have hw' : g₁ • w ∈ W := hW_orb ▸ ⟨g₁, rfl⟩
        have hu' : g₂ • u ∈ U := hU_orb ▸ ⟨g₂, rfl⟩
        rw [heq] at hw'
        exact False.elim (Set.disjoint_left.mp hdisj hu' hw')
      · simp only [↓reduceIte, one_ne_zero] at heq
        have hfix : (g₂⁻¹ * g₁) • w = w := by
          rw [mul_smul, heq, inv_smul_smul]
        have hg : g₂⁻¹ * g₁ = 1 := hsemi (g₂⁻¹ * g₁) w hfix
        exact Prod.ext rfl (inv_mul_eq_one.mp hg).symm
    · intro v
      have hv : v ∈ U ∨ v ∈ W := by
        rw [← Set.mem_union, hcov]
        exact Set.mem_univ v
      rcases hv with hvU | hvW
      · rw [hU_orb] at hvU
        rcases hvU with ⟨g, rfl⟩
        exact ⟨(0, g), by simp⟩
      · rw [hW_orb] at hvW
        rcases hvW with ⟨g, rfl⟩
        exact ⟨(1, g), by simp [one_ne_zero]⟩)

/-- Explicit **Sabidussi Bi-Cayley Isomorphism**: if `Γ : SimpleGraph V` is bipartite with parts
`U, W : Set V` that are the two distinct orbits of a subgroup `H ≤ graphAutPermSubgroup Γ` acting
semiregularly, and `u ∈ U`, `w ∈ W`, then `haarGraph H {g : H | Γ.Adj u (g • w)} ≃g Γ` via
`(0, g) ↦ g • u` and `(1, g) ↦ g • w`. -/
noncomputable def sabidussiBiCayleyIso {V : Type*} (Γ : SimpleGraph V) (U W : Set V)
    (hbip : Γ.IsBipartiteWith U W) (H : Subgroup (Equiv.Perm V))
    (hH_aut : H ≤ graphAutPermSubgroup Γ)
    (hsemi : ∀ (g : H) (v : V), g • v = v → g = 1)
    (u w : V) (_hu : u ∈ U) (_hw : w ∈ W)
    (hU_orb : U = MulAction.orbit H u) (hW_orb : W = MulAction.orbit H w)
    (hcov : U ∪ W = Set.univ) :
    haarGraph H {g : H | Γ.Adj u (g • w)} ≃g Γ := by
  classical
  let S : Set H := {g : H | Γ.Adj u (g • w)}
  have hdisj : Disjoint U W := hbip.disjoint
  let e : (ZMod 2 × H) ≃ V :=
    sabidussiBiCayleyEquiv Γ U W hbip H hsemi u w hU_orb hW_orb hcov
  have he_map : ∀ (g : H) (x y : V), Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y := by
    intro g x y
    obtain ⟨φ, hφ⟩ := (mem_graphAutPermSubgroup_iff).mp (hH_aut g.2)
    have hgx : g • x = φ x := by
      change g.1 x = φ x
      rw [← hφ]
      rfl
    have hgy : g • y = φ y := by
      change g.1 y = φ y
      rw [← hφ]
      rfl
    rw [hgx, hgy]
    exact φ.map_rel_iff
  refine { toEquiv := e, map_rel_iff' := ?_ }
  rintro ⟨i, g⟩ ⟨j, k⟩
  change Γ.Adj (e (i, g)) (e (j, k)) ↔ (haarGraph H S).Adj (i, g) (j, k)
  rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
  · have h1 : e (0, g) = g • u := by simp [e, sabidussiBiCayleyEquiv]
    have h2 : e (0, k) = k • u := by simp [e, sabidussiBiCayleyEquiv]
    rw [h1, h2]
    have hgU : g • u ∈ U := hU_orb ▸ ⟨g, rfl⟩
    have hkU : k • u ∈ U := hU_orb ▸ ⟨k, rfl⟩
    constructor
    · intro hadj
      rcases hbip.mem_of_adj hadj with ⟨_, hW⟩ | ⟨hW, _⟩
      · exact False.elim (Set.disjoint_left.mp hdisj hkU hW)
      · exact False.elim (Set.disjoint_left.mp hdisj hgU hW)
    · intro hadj
      exact False.elim (haarGraph_not_adj_same S 0 g k hadj)
  · have h1 : e (0, g) = g • u := by simp [e, sabidussiBiCayleyEquiv]
    have h2 : e (1, k) = k • w := by simp [e, sabidussiBiCayleyEquiv, one_ne_zero]
    rw [h1, h2, haarGraph_adj_zero_one]
    have htrans := he_map g⁻¹ (g • u) (k • w)
    rw [inv_smul_smul, ← mul_smul] at htrans
    exact htrans.symm
  · have h1 : e (1, g) = g • w := by simp [e, sabidussiBiCayleyEquiv, one_ne_zero]
    have h2 : e (0, k) = k • u := by simp [e, sabidussiBiCayleyEquiv]
    rw [h1, h2, haarGraph_adj_one_zero, Γ.adj_comm]
    have htrans := he_map k⁻¹ (k • u) (g • w)
    rw [inv_smul_smul, ← mul_smul] at htrans
    exact htrans.symm
  · have h1 : e (1, g) = g • w := by simp [e, sabidussiBiCayleyEquiv, one_ne_zero]
    have h2 : e (1, k) = k • w := by simp [e, sabidussiBiCayleyEquiv, one_ne_zero]
    rw [h1, h2]
    have hgW : g • w ∈ W := hW_orb ▸ ⟨g, rfl⟩
    have hkW : k • w ∈ W := hW_orb ▸ ⟨k, rfl⟩
    constructor
    · intro hadj
      rcases hbip.mem_of_adj hadj with ⟨hU, _⟩ | ⟨_, hU⟩
      · exact False.elim (Set.disjoint_left.mp hdisj hU hgW)
      · exact False.elim (Set.disjoint_left.mp hdisj hU hkW)
    · intro hadj
      exact False.elim (haarGraph_not_adj_same S 1 g k hadj)

@[simp]
theorem sabidussiBiCayleyIso_apply_zero {V : Type*} (Γ : SimpleGraph V) (U W : Set V)
    (hbip : Γ.IsBipartiteWith U W) (H : Subgroup (Equiv.Perm V))
    (hH_aut : H ≤ graphAutPermSubgroup Γ)
    (hsemi : ∀ (g : H) (v : V), g • v = v → g = 1)
    (u w : V) (hu : u ∈ U) (hw : w ∈ W)
    (hU_orb : U = MulAction.orbit H u) (hW_orb : W = MulAction.orbit H w)
    (hcov : U ∪ W = Set.univ) (g : H) :
    sabidussiBiCayleyIso Γ U W hbip H hH_aut hsemi u w hu hw hU_orb hW_orb hcov (0, g) =
      g • u := by
  change sabidussiBiCayleyEquiv Γ U W hbip H hsemi u w hU_orb hW_orb hcov (0, g) = g • u
  simp [sabidussiBiCayleyEquiv]

@[simp]
theorem sabidussiBiCayleyIso_apply_one {V : Type*} (Γ : SimpleGraph V) (U W : Set V)
    (hbip : Γ.IsBipartiteWith U W) (H : Subgroup (Equiv.Perm V))
    (hH_aut : H ≤ graphAutPermSubgroup Γ)
    (hsemi : ∀ (g : H) (v : V), g • v = v → g = 1)
    (u w : V) (hu : u ∈ U) (hw : w ∈ W)
    (hU_orb : U = MulAction.orbit H u) (hW_orb : W = MulAction.orbit H w)
    (hcov : U ∪ W = Set.univ) (g : H) :
    sabidussiBiCayleyIso Γ U W hbip H hH_aut hsemi u w hu hw hU_orb hW_orb hcov (1, g) =
      g • w := by
  change sabidussiBiCayleyEquiv Γ U W hbip H hsemi u w hU_orb hW_orb hcov (1, g) = g • w
  simp [sabidussiBiCayleyEquiv, one_ne_zero]

/-- **Sabidussi Bi-Cayley Theorem**: under the hypotheses of `sabidussiBiCayleyIso`,
`haarGraph H {g : H | Γ.Adj u (g • w)} ≃g Γ` exists with `(0, g) ↦ g • u` and
`(1, g) ↦ g • w`. -/
theorem sabidussi_biCayley_iso {V : Type*} (Γ : SimpleGraph V) (U W : Set V)
    (hbip : Γ.IsBipartiteWith U W) (H : Subgroup (Equiv.Perm V))
    (hH_aut : H ≤ graphAutPermSubgroup Γ)
    (hsemi : ∀ (g : H) (v : V), g • v = v → g = 1)
    (u w : V) (hu : u ∈ U) (hw : w ∈ W)
    (hU_orb : U = MulAction.orbit H u) (hW_orb : W = MulAction.orbit H w)
    (hcov : U ∪ W = Set.univ) :
    ∃ e : haarGraph H {g : H | Γ.Adj u (g • w)} ≃g Γ,
      (∀ g : H, e (0, g) = g • u) ∧ (∀ g : H, e (1, g) = g • w) :=
  ⟨sabidussiBiCayleyIso Γ U W hbip H hH_aut hsemi u w hu hw hU_orb hW_orb hcov,
    fun g ↦ sabidussiBiCayleyIso_apply_zero Γ U W hbip H hH_aut hsemi u w hu hw hU_orb hW_orb
      hcov g,
    fun g ↦ sabidussiBiCayleyIso_apply_one Γ U W hbip H hH_aut hsemi u w hu hw hU_orb hW_orb
      hcov g⟩

/-- Predicate that `φ : ZMod 2 × H ≃ ZMod 2 × A` is an **`A` to `H` relabeling** of
`haarGraph A S`: `H ≤ Aut(Haar(A, S))` is semiregular with the two orbits `haarPart A 0` and
`haarPart A 1`, and `φ` maps `(0, g) ↦ g • (0, 1)` and `(1, g) ↦ g • (1, 1)` for `g : H`,
yielding an isomorphism
`haarGraph H {g : H | (haarGraph A S).Adj (0, 1) (g • (1, 1))} ≃g haarGraph A S`. -/
def IsHaarRelabeling {A : Type*} [Group A] (S : Set A) (H : Subgroup (Equiv.Perm (ZMod 2 × A)))
    (φ : ZMod 2 × H ≃ ZMod 2 × A) : Prop :=
  H ≤ graphAutPermSubgroup (haarGraph A S) ∧
    (∀ (g : H) (p : ZMod 2 × A), g • p = p → g = 1) ∧
    haarPart A 0 = MulAction.orbit H (0, 1) ∧
    haarPart A 1 = MulAction.orbit H (1, 1) ∧
    (∀ g : H, φ (0, g) = g • (0, 1)) ∧
    (∀ g : H, φ (1, g) = g • (1, 1))

/-- Definitional unfolding of `IsHaarRelabeling`. -/
lemma isHaarRelabeling_def {A : Type*} [Group A] (S : Set A)
    (H : Subgroup (Equiv.Perm (ZMod 2 × A))) (φ : ZMod 2 × H ≃ ZMod 2 × A) :
    IsHaarRelabeling S H φ =
      (H ≤ graphAutPermSubgroup (haarGraph A S) ∧
        (∀ (g : H) (p : ZMod 2 × A), g • p = p → g = 1) ∧
        haarPart A 0 = MulAction.orbit H (0, 1) ∧
        haarPart A 1 = MulAction.orbit H (1, 1) ∧
        (∀ g : H, φ (0, g) = g • (0, 1)) ∧
        (∀ g : H, φ (1, g) = g • (1, 1))) := rfl

/-- Any `IsHaarRelabeling S H φ` lifts to a graph isomorphism
`haarGraph H {g : H | (haarGraph A S).Adj (0, 1) (g • (1, 1))} ≃g haarGraph A S`. -/
theorem IsHaarRelabeling.toGraphIso {A : Type*} [Group A] {S : Set A}
    {H : Subgroup (Equiv.Perm (ZMod 2 × A))} {φ : ZMod 2 × H ≃ ZMod 2 × A}
    (hrel : IsHaarRelabeling S H φ) :
    ∃ e : haarGraph H {g : H | (haarGraph A S).Adj (0, 1) (g • (1, 1))} ≃g haarGraph A S,
      e.toEquiv = φ := by
  rcases hrel with ⟨hAut, hsemi, h0, h1, hφ0, hφ1⟩
  obtain ⟨e0, he00, he01⟩ := sabidussi_biCayley_iso (haarGraph A S) (haarPart A 0) (haarPart A 1)
    (haarGraph_isBipartiteWith A S) H hAut hsemi (0, 1) (1, 1) rfl rfl h0 h1
    (haarPart_zero_union_one A)
  have heq : e0.toEquiv = φ := by
    ext ⟨i, g⟩
    · rcases zmodTwo_cases i with rfl | rfl
      · exact congrArg Prod.fst ((he00 g).trans (hφ0 g).symm)
      · exact congrArg Prod.fst ((he01 g).trans (hφ1 g).symm)
    · rcases zmodTwo_cases i with rfl | rfl
      · exact congrArg Prod.snd ((he00 g).trans (hφ0 g).symm)
      · exact congrArg Prod.snd ((he01 g).trans (hφ1 g).symm)
  exact ⟨e0, heq⟩

/-- **Equal-Order Non-Conjugate Subgroup Haar Graphs**: for any finite group `G` and proper
subgroups `H₁, H₂ < G` of equal cardinality such that no `α : MulAut G` maps `H₁` to `H₂`:
1. `haarGraph G H₁` and `haarGraph G H₂` are both disconnected,
2. `haarGraph G H₁ ≃g haarGraph G H₂` is nonempty (each is a disjoint union of `[G : Hᵢ]`
   copies of `K_{m, m}`),
3. no element `ψ ∈ haarIsoSet G` maps `haarGraph G H₁` to `haarGraph G H₂` (so neither is an
   `ABCI`-graph and `G` is not an `ABCI`-group), and
4. the connected component of `(0, 1)` in `haarGraph G H₁` is `ZMod 2 ×ˢ (H₁ : Set G)` while in
   `haarGraph G H₂` it is `ZMod 2 ×ˢ (H₂ : Set G) ≠ ZMod 2 ×ˢ (H₁ : Set G)`. -/
theorem haarGraph_subgroup_noniso_by_haarIsoSet {G : Type*} [Group G] [Finite G]
    (H₁ H₂ : Subgroup G) (hH₁ : H₁ < ⊤) (hH₂ : H₂ < ⊤)
    (hcard : Nat.card H₁ = Nat.card H₂)
    (hnoaut : ¬ ∃ α : MulAut G, H₁.map α.toMonoidHom = H₂) :
    ¬ (haarGraph G (H₁ : Set G)).Connected ∧
      ¬ (haarGraph G (H₂ : Set G)).Connected ∧
      Nonempty (haarGraph G (H₁ : Set G) ≃g haarGraph G (H₂ : Set G)) ∧
      (¬ ∃ ψ ∈ haarIsoSet G,
        permMapGraph ψ (haarGraph G (H₁ : Set G)) = haarGraph G (H₂ : Set G)) ∧
      ¬ IsABCIGraph G (H₁ : Set G) ∧
      ¬ IsABCIGraphGroup G ∧
      ({p : ZMod 2 × G | (haarGraph G (H₁ : Set G)).Reachable (0, 1) p} =
        Set.univ ×ˢ (H₁ : Set G)) ∧
      ({p : ZMod 2 × G | (haarGraph G (H₂ : Set G)).Reachable (0, 1) p} =
        Set.univ ×ˢ (H₂ : Set G)) ∧
      (Set.univ ×ˢ (H₁ : Set G) : Set (ZMod 2 × G)) ≠ Set.univ ×ˢ (H₂ : Set G) := by
  have hcomp : ∀ (H : Subgroup G) (p : ZMod 2 × G),
      (haarGraph G (H : Set G)).Reachable (0, 1) p ↔ p.2 ∈ H := fun H ⟨i, x⟩ ↦ by
    constructor
    · rintro ⟨w⟩
      have hwalk : ∀ {u v : ZMod 2 × G}, (haarGraph G (H : Set G)).Walk u v →
          u.2⁻¹ * v.2 ∈ H := by
        intro u v w'
        induction w' with
        | nil => simp
        | @cons a b c hadj _ ih =>
          rcases hadj with ⟨_, _, hab⟩ | ⟨_, _, hba⟩
          · have habH : a.2⁻¹ * b.2 ∈ H := hab
            have hmul := H.mul_mem habH ih
            have halg : a.2⁻¹ * c.2 = (a.2⁻¹ * b.2) * (b.2⁻¹ * c.2) := by group
            rwa [halg]
          · have hbaH : b.2⁻¹ * a.2 ∈ H := hba
            have habH : a.2⁻¹ * b.2 ∈ H := by
              have hinv : a.2⁻¹ * b.2 = (b.2⁻¹ * a.2)⁻¹ := by group
              rw [hinv]
              exact H.inv_mem hbaH
            have hmul := H.mul_mem habH ih
            have halg : a.2⁻¹ * c.2 = (a.2⁻¹ * b.2) * (b.2⁻¹ * c.2) := by group
            rwa [halg]
      have hw := hwalk w
      simpa using hw
    · intro hx
      rcases zmodTwo_cases i with rfl | rfl
      · have h1 : (haarGraph G (H : Set G)).Adj (0, 1) (1, 1) := by
          rw [haarGraph_adj_zero_one]
          simp
        have h2 : (haarGraph G (H : Set G)).Adj (1, 1) (0, x) := by
          rw [haarGraph_adj_one_zero]
          simpa using H.inv_mem hx
        exact (SimpleGraph.Adj.reachable h1).trans (SimpleGraph.Adj.reachable h2)
      · have h1 : (haarGraph G (H : Set G)).Adj (0, 1) (1, x) := by
          rw [haarGraph_adj_zero_one]
          simpa using hx
        exact SimpleGraph.Adj.reachable h1
  have hdisc1 : ¬ (haarGraph G (H₁ : Set G)).Connected := by
    intro hconn
    have hlt := lt_top_iff_ne_top.mp hH₁
    have hex : ∃ g : G, g ∉ H₁ := by
      by_contra hnone
      push Not at hnone
      exact hlt (eq_top_iff.mpr fun g _ ↦ hnone g)
    obtain ⟨g, hg⟩ := hex
    exact hg ((hcomp H₁ (0, g)).mp (hconn.preconnected (0, 1) (0, g)))
  have hdisc2 : ¬ (haarGraph G (H₂ : Set G)).Connected := by
    intro hconn
    have hlt := lt_top_iff_ne_top.mp hH₂
    have hex : ∃ g : G, g ∉ H₂ := by
      by_contra hnone
      push Not at hnone
      exact hlt (eq_top_iff.mpr fun g _ ↦ hnone g)
    obtain ⟨g, hg⟩ := hex
    exact hg ((hcomp H₂ (0, g)).mp (hconn.preconnected (0, 1) (0, g)))
  have hiso : Nonempty (haarGraph G (H₁ : Set G) ≃g haarGraph G (H₂ : Set G)) := by
    let : Fintype H₁ := Fintype.ofFinite H₁
    let : Fintype H₂ := Fintype.ofFinite H₂
    let : Fintype (G ⧸ H₁) := Fintype.ofFinite (G ⧸ H₁)
    let : Fintype (G ⧸ H₂) := Fintype.ofFinite (G ⧸ H₂)
    have hcardF : Fintype.card H₁ = Fintype.card H₂ := by
      simpa [Nat.card_eq_fintype_card] using hcard
    let eH : H₁ ≃ H₂ := Fintype.equivOfCardEq hcardF
    have hidx : Nat.card (G ⧸ H₁) = Nat.card (G ⧸ H₂) := by
      have hm1 := Subgroup.card_eq_card_quotient_mul_card_subgroup H₁
      have hm2 := Subgroup.card_eq_card_quotient_mul_card_subgroup H₂
      have hpos : 0 < Nat.card H₁ := Nat.card_pos
      have heq := hm1.symm.trans hm2
      rw [hcard] at heq
      exact Nat.mul_right_cancel (hcard ▸ hpos) heq
    have hidxF : Fintype.card (G ⧸ H₁) = Fintype.card (G ⧸ H₂) := by
      simpa [Nat.card_eq_fintype_card] using hidx
    let eQ : (G ⧸ H₁) ≃ (G ⧸ H₂) := Fintype.equivOfCardEq hidxF
    let eComp1 : haarGraph H₁ (Subtype.val ⁻¹' (H₁ : Set G)) ≃g
        graphWreath (⊤ : SimpleGraph (ZMod 2)) (⊥ : SimpleGraph H₁) :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := by
          rintro ⟨i, x⟩ ⟨j, y⟩
          rw [graphWreath_adj, SimpleGraph.bot_adj, SimpleGraph.top_adj]
          rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
          · simp
          · rw [Equiv.refl_apply, Equiv.refl_apply, haarGraph_adj_zero_one]
            exact iff_of_true (Or.inr zero_ne_one) (x⁻¹ * y).2
          · rw [Equiv.refl_apply, Equiv.refl_apply, haarGraph_adj_one_zero]
            exact iff_of_true (Or.inr one_ne_zero) (y⁻¹ * x).2
          · simp }
    let eComp2 : haarGraph H₂ (Subtype.val ⁻¹' (H₂ : Set G)) ≃g
        graphWreath (⊤ : SimpleGraph (ZMod 2)) (⊥ : SimpleGraph H₂) :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := by
          rintro ⟨i, x⟩ ⟨j, y⟩
          rw [graphWreath_adj, SimpleGraph.bot_adj, SimpleGraph.top_adj]
          rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
          · simp
          · rw [Equiv.refl_apply, Equiv.refl_apply, haarGraph_adj_zero_one]
            exact iff_of_true (Or.inr zero_ne_one) (x⁻¹ * y).2
          · rw [Equiv.refl_apply, Equiv.refl_apply, haarGraph_adj_one_zero]
            exact iff_of_true (Or.inr one_ne_zero) (y⁻¹ * x).2
          · simp }
    have hK1 : graphWreath (⊤ : SimpleGraph (ZMod 2)) (⊥ : SimpleGraph H₁) ≃g
        graphWreath (⊤ : SimpleGraph (ZMod 2)) (⊥ : SimpleGraph H₂) :=
      SimpleGraph.Iso.lexProdCongr SimpleGraph.Iso.refl ⟨eH, fun {_ _} ↦ Iff.rfl⟩
    have hW1 := haarGraphSubsetIsoWreath (Set.Subset.refl (H₁ : Set G))
    have hW2 := haarGraphSubsetIsoWreath (Set.Subset.refl (H₂ : Set G))
    have hMid : graphWreath (⊥ : SimpleGraph (G ⧸ H₁))
        (haarGraph H₁ (Subtype.val ⁻¹' (H₁ : Set G))) ≃g
        graphWreath (⊥ : SimpleGraph (G ⧸ H₂))
        (haarGraph H₂ (Subtype.val ⁻¹' (H₂ : Set G))) :=
      SimpleGraph.Iso.lexProdCongr ⟨eQ, fun {_ _} ↦ Iff.rfl⟩
        ((eComp1.trans hK1).trans eComp2.symm)
    exact ⟨(hW1.trans hMid).trans hW2.symm⟩
  have hno_iso : ¬ ∃ ψ ∈ haarIsoSet G,
      permMapGraph ψ (haarGraph G (H₁ : Set G)) = haarGraph G (H₂ : Set G) := by
    rintro ⟨ψ, ⟨i, α, g, rfl⟩, hmap⟩
    have h_αg : permMapGraph (haarLiftAutHom G α * haarRightUpper g)
        (haarGraph G (H₁ : Set G)) = haarGraph G (H₂ : Set G) := by
      rcases zmodTwo_cases i with rfl | rfl
      · have hite : (if (0 : ZMod 2) = 0 then (1 : Equiv.Perm (ZMod 2 × G)) else haarSwap G) =
            1 := by simp
        rwa [hite, one_mul] at hmap
      · have hite : (if (1 : ZMod 2) = 0 then (1 : Equiv.Perm (ZMod 2 × G)) else haarSwap G) =
            haarSwap G := by simp [one_ne_zero]
        have h_inv_comm : permMapGraph (haarSwap G)
            (permMapGraph (haarLiftAutHom G α * haarRightUpper g)
              (haarGraph G (H₁ : Set G))) = haarGraph G (H₂ : Set G) := by
          rw [← permMapGraph_mul, ← mul_assoc, ← hite]
          exact hmap
        have hswap2 : permMapGraph (haarSwap G) (haarGraph G (H₂ : Set G)) =
            haarGraph G (H₂ : Set G) := by
          rw [permMapGraph_haarSwap]
          congr 1
          ext x
          simp
        rw [← hswap2] at h_inv_comm
        have h_eq := congrArg (permMapGraph (haarSwap G)) h_inv_comm
        rw [← permMapGraph_mul, ← permMapGraph_mul, haarSwap_mul_self] at h_eq
        simpa [permMapGraph_one] using h_eq
    rw [permMapGraph_mul, permMapGraph_haarRightUpper, permMapGraph_haarLiftAut] at h_αg
    have hset : α '' ((H₁ : Set G) * {g⁻¹}) = (H₂ : Set G) := by
      ext y
      have hy := congrFun (congrFun (SimpleGraph.ext_iff.mp h_αg) (0, 1)) (1, y)
      rwa [eq_iff_iff, haarGraph_adj_zero_one, haarGraph_adj_zero_one, inv_one, one_mul] at hy
    have h1_mem : (1 : G) ∈ α '' ((H₁ : Set G) * {g⁻¹}) := by
      rw [hset]
      exact H₂.one_mem
    rcases h1_mem with ⟨x, ⟨h, hh, _, rfl, rfl⟩, hx1⟩
    have hg_eq : g = h := by
      have hx' : h * g⁻¹ = 1 := α.injective (hx1.trans (map_one α).symm)
      exact (eq_of_mul_inv_eq_one hx').symm
    have hcos_eq : (H₁ : Set G) * {g⁻¹} = (H₁ : Set G) := by
      ext z
      simp only [Set.mem_mul, Set.mem_singleton_iff, SetLike.mem_coe]
      constructor
      · rintro ⟨h', hh', _, rfl, rfl⟩
        rw [hg_eq]
        exact H₁.mul_mem hh' (H₁.inv_mem hh)
      · intro hz
        refine ⟨z * g, ?_, g⁻¹, rfl, by simp⟩
        rw [hg_eq]
        exact H₁.mul_mem hz hh
    rw [hcos_eq] at hset
    apply hnoaut
    refine ⟨α, ?_⟩
    ext x
    change x ∈ (α '' (H₁ : Set G)) ↔ x ∈ (H₂ : Set G)
    rw [hset]
  have hnot_ABCI : ¬ IsABCIGraph G (H₁ : Set G) := by
    intro hABCI
    exact hno_iso ((hABCI (H₂ : Set G)).mp hiso)
  have hnot_group : ¬ IsABCIGraphGroup G := fun hgrp ↦ hnot_ABCI (hgrp (H₁ : Set G))
  have hc1 : {p : ZMod 2 × G | (haarGraph G (H₁ : Set G)).Reachable (0, 1) p} =
      Set.univ ×ˢ (H₁ : Set G) := by
    ext ⟨i, x⟩
    simp [hcomp H₁ (i, x)]
  have hc2 : {p : ZMod 2 × G | (haarGraph G (H₂ : Set G)).Reachable (0, 1) p} =
      Set.univ ×ˢ (H₂ : Set G) := by
    ext ⟨i, x⟩
    simp [hcomp H₂ (i, x)]
  have hcne : (Set.univ ×ˢ (H₁ : Set G) : Set (ZMod 2 × G)) ≠ Set.univ ×ˢ (H₂ : Set G) := by
    intro heq
    apply hnoaut
    refine ⟨1, ?_⟩
    ext x
    have hx := Set.ext_iff.mp heq (0, x)
    simpa using hx
  exact ⟨hdisc1, hdisc2, hiso, hno_iso, hnot_ABCI, hnot_group, hc1, hc2, hcne⟩

/-- Concrete abelian witness of non-conjugate equal-order subgroups:
`G = Multiplicative (ZMod 9 × ZMod 3)` has subgroups `H₁ ≅ ZMod 9` and `H₂ ≅ ZMod 3 × ZMod 3`,
both of order `9` and proper in `G`, with no group automorphism mapping `H₁` to `H₂`. -/
theorem example_4_23_abelian_witness :
    let G := Multiplicative (ZMod 9 × ZMod 3)
    let H₁ : Subgroup G :=
      { carrier := {x : G | x.toAdd.2 = 0}
        one_mem' := rfl
        mul_mem' := fun {a b} ha hb ↦ by
          change a.toAdd.2 + b.toAdd.2 = 0
          rw [ha, hb, add_zero]
        inv_mem' := fun {a} ha ↦ by
          change -a.toAdd.2 = 0
          rw [ha, neg_zero] }
    let H₂ : Subgroup G :=
      { carrier := {x : G | 3 * x.toAdd.1 = 0}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change 3 * (a.toAdd.1 + b.toAdd.1) = 0
          rw [mul_add, ha, hb, add_zero]
        inv_mem' := fun {a} ha ↦ by
          change 3 * (-a.toAdd.1) = 0
          rw [mul_neg, ha, neg_zero] }
    H₁ < ⊤ ∧ H₂ < ⊤ ∧ Nat.card H₁ = 9 ∧ Nat.card H₂ = 9 ∧
      ¬ ∃ α : MulAut G, H₁.map α.toMonoidHom = H₂ := by
  intro G H₁ H₂
  have h1_lt : H₁ < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hm : Multiplicative.ofAdd ((0 : ZMod 9), (1 : ZMod 3)) ∈ H₁ :=
      htop ▸ Subgroup.mem_top _
    change (1 : ZMod 3) = 0 at hm
    exact absurd hm (by decide)
  have h2_lt : H₂ < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hm : Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 3)) ∈ H₂ :=
      htop ▸ Subgroup.mem_top _
    change 3 * (1 : ZMod 9) = 0 at hm
    exact absurd hm (by decide)
  have hcard1 : Nat.card H₁ = 9 := by
    let e : H₁ ≃ ZMod 9 :=
      { toFun := fun x ↦ x.1.toAdd.1
        invFun := fun z ↦ ⟨Multiplicative.ofAdd (z, (0 : ZMod 3)), rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
          apply Multiplicative.toAdd.injective
          exact Prod.ext rfl hx.symm)
        right_inv := fun z ↦ rfl }
    rw [Nat.card_congr e, Nat.card_zmod]
  have hcard2 : Nat.card H₂ = 9 := by
    let e : H₂ ≃ ZMod 3 × ZMod 3 :=
      { toFun := fun x ↦ (⟨x.1.toAdd.1.val / 3, by
            have hx := x.1.toAdd.1.isLt
            have h9 : (9 : ℕ) = 3 * 3 := rfl
            change x.1.toAdd.1.val / 3 < 3
            have hx' : x.1.toAdd.1.val < 9 := hx
            omega⟩, x.1.toAdd.2)
        invFun := fun p ↦ ⟨Multiplicative.ofAdd ((3 * p.1.val : ℕ), p.2), by
          change 3 * ((3 * p.1.val : ℕ) : ZMod 9) = 0
          rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc]
          change ((3 * 3 : ZMod 9) * (p.1.val : ZMod 9)) = 0
          have h33 : (3 * 3 : ZMod 9) = 0 := by decide
          rw [h33, zero_mul]⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
          apply Multiplicative.toAdd.injective
          have hx3 : (3 : ZMod 9) * x.toAdd.1 = 0 := hx
          have hx_mod : (3 * x.toAdd.1.val) % 9 = 0 := by
            have h := congrArg ZMod.val hx3
            rw [ZMod.val_mul] at h
            change (3 * x.toAdd.1.val) % 9 = 0 at h
            exact h
          have hx_lt : x.toAdd.1.val < 9 := x.toAdd.1.isLt
          have hx_div : 3 * (x.toAdd.1.val / 3) = x.toAdd.1.val := by omega
          apply Prod.ext
          · apply ZMod.val_injective
            dsimp
            rw [ZMod.val_natCast]
            change (3 * (x.toAdd.1.val / 3)) % 9 = x.toAdd.1.val
            omega
          · rfl)
        right_inv := fun ⟨k, b⟩ ↦ Prod.ext (Fin.ext (by
          have hk : k.val < 3 := k.isLt
          have hk' : (3 * k.val) % 9 = 3 * k.val := Nat.mod_eq_of_lt (by omega)
          change ((3 * k.val : ℕ) : ZMod 9).val / 3 = k.val
          rw [ZMod.val_natCast, hk']
          omega)) rfl }
    have hcard_prod : Nat.card (ZMod 3 × ZMod 3) = 9 := by
      rw [Nat.card_prod, Nat.card_zmod]
    rw [Nat.card_congr e, hcard_prod]
  have hno : ¬ ∃ α : MulAut G, H₁.map α.toMonoidHom = H₂ := by
    rintro ⟨α, hα⟩
    let x₁ : G := Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 3))
    have hx₁ : x₁ ∈ H₁ := rfl
    have hαx₁ : α x₁ ∈ H₂ := by
      rw [← hα]
      exact ⟨x₁, hx₁, rfl⟩
    have hpow3 : (α x₁) ^ 3 = 1 := by
      apply Multiplicative.toAdd.injective
      change 3 • (α x₁).toAdd = 0
      apply Prod.ext
      · change (3 : ℕ) • (α x₁).toAdd.1 = 0
        rw [nsmul_eq_mul]
        exact hαx₁
      · change (3 : ℕ) • (α x₁).toAdd.2 = 0
        rw [nsmul_eq_mul]
        have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
        rw [h3, zero_mul]
    have hx3 : x₁ ^ 3 = 1 := α.injective (by rw [map_pow, hpow3, map_one])
    have hx3' : ((3 : ℕ) : ZMod 9) * (1 : ZMod 9) = 0 := by
      have h := congrArg (fun g : G ↦ g.toAdd.1) hx3
      change ((3 : ℕ) • (1 : ZMod 9)) = 0 at h
      rwa [nsmul_eq_mul] at h
    exact absurd hx3' (by decide)
  exact ⟨h1_lt, h2_lt, hcard1, hcard2, hno⟩

end SabidussiBiCayleyAndExample423

end Papers.arxiv_2411_07652
