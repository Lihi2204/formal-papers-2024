module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo A. Fernandez-Alcober, Matteo
   Pintonello, "Conciseness on normal subgroups and new concise words from outer commutator
   words", arXiv:2404.00023, https://arxiv.org/abs/2404.00023. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00023.LinearSeries
public import PaperLib.GroupTheory.Profinite.StrongConciseness

import Mathlib.GroupTheory.Index

/-!
# Bounded Conciseness on Normal Subgroups and Outer Commutator Compositions

This module formalizes Theorem 1.2, Corollary 1.3, Corollary 1.4, Theorem A,
and Theorem B of `arXiv:2404.00023`, together with non-vacuity and sharpness witnesses.

## Main declarations

* `Papers.arxiv_2404_00023.ocwConciseOrderBound` — explicit `(m, r, n)`-order bound for
  Theorem 1.2.
* `Papers.arxiv_2404_00023.theorem_ocw_concise_most_general_tree` and
  `Papers.arxiv_2404_00023.theorem_ocw_concise_most_general` — Theorem 1.2.
* `Papers.arxiv_2404_00023.substDisjoint` — disjoint-variable substitution `w(u_1, ..., u_r)`.
* `Papers.arxiv_2404_00023.corollary_ocw_of_non_comm_concise`,
  `Papers.arxiv_2404_00023.corollary_ocw_of_non_comm_concise_of_disjoint`, and
  `Papers.arxiv_2404_00023.corollary_ocw_of_non_comm_concise_power` — Corollary 1.3.
* `Papers.arxiv_2404_00023.corollary_ocw_concise_on_normal_tree` and
  `Papers.arxiv_2404_00023.corollary_ocw_concise_on_normal` — Corollary 1.4.
* `Papers.arxiv_2404_00023.theorem_A`, `Papers.arxiv_2404_00023.theorem_A_power`, and
  `Papers.arxiv_2404_00023.theorem_B` — Theorems A and B.
* `Papers.arxiv_2404_00023.nonvacuity_witness_perm_fin_three` and
  `Papers.arxiv_2404_00023.sharpness_witness_zero_exponent_multiplicative_int`.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2404_00023

open Group

/-- Explicit `(m, r, n)`-bound on `|w(N)|` in Theorem 1.2 of `arXiv:2404.00023`. -/
@[expose] def ocwConciseOrderBound (m r : ℕ) (n : Fin r → ℕ) : ℕ :=
  let K := (2 * m + 1) ^ ((2 ^ (r - 1)) ^ r * 2 ^ (r - 1))
  Group.verbalDerivedBound m * ((K * Finset.univ.sup n) ^ K) ^ (2 ^ r - 1)

theorem ocwConciseOrderBound_def (m r : ℕ) (n : Fin r → ℕ) :
    ocwConciseOrderBound m r n =
      let K := (2 * m + 1) ^ ((2 ^ (r - 1)) ^ r * 2 ^ (r - 1))
      Group.verbalDerivedBound m * ((K * Finset.univ.sup n) ^ K) ^ (2 ^ r - 1) :=
  rfl

/-- Substitution of words `u : ∀ i, FreeGroup (β i)` in disjoint variable alphabets into
`w : FreeGroup (Fin r)`. -/
@[expose] def substDisjoint {r : ℕ} {β : Fin r → Type*} (w : FreeGroup (Fin r))
    (u : ∀ i, FreeGroup (β i)) : FreeGroup (Σ i, β i) :=
  FreeGroup.lift (fun i ↦ FreeGroup.lift (fun b ↦ FreeGroup.of ⟨i, b⟩) (u i)) w

private theorem equiv_commutator_self {G : Type*} [Group G] (K : Subgroup G) :
    Nonempty (↥(_root_.commutator K) ≃* ↥⁅K, K⁆) := by
  have hmap : Subgroup.map K.subtype (_root_.commutator K) = ⁅K, K⁆ := by
    change Subgroup.map K.subtype ⁅(⊤ : Subgroup K), (⊤ : Subgroup K)⁆ = ⁅K, K⁆
    rw [Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype]
  refine ⟨((_root_.commutator K).equivMapOfInjective K.subtype K.subtype_injective).trans
    (MulEquiv.subgroupCongr hmap)⟩

private theorem card_subgroup_le_of_quotient_le {G : Type*} [Group G]
    {V V' : Subgroup G} [V.Normal] (hVV' : V ≤ V')
    (hV_fin : Finite ↥V) {bV bU : ℕ} (hV_card : Nat.card ↥V ≤ bV)
    (hU_fin : Finite ↥(V'.map (QuotientGroup.mk' V)))
    (hU_card : Nat.card ↥(V'.map (QuotientGroup.mk' V)) ≤ bU) :
    Finite ↥V' ∧ Nat.card ↥V' ≤ bV * bU := by
  let π : G →* G ⧸ V := QuotientGroup.mk' V
  let φ : V' →* G ⧸ V := π.comp V'.subtype
  have hrange : φ.range = V'.map π := by
    rw [← Subgroup.map_top φ]
    change Subgroup.map (π.comp V'.subtype) ⊤ = Subgroup.map π V'
    rw [← Subgroup.map_map, Subgroup.map_top, Subgroup.range_subtype]
  have hker_eq : Nonempty (↥φ.ker ≃ ↥V) := by
    refine ⟨⟨fun x ↦ ⟨x.1.1, (QuotientGroup.eq_one_iff x.1.1).mp x.2⟩,
      fun y ↦ ⟨⟨y.1, hVV' y.2⟩, (QuotientGroup.eq_one_iff y.1).mpr y.2⟩,
      fun x ↦ by ext; rfl, fun y ↦ by ext; rfl⟩⟩
  obtain ⟨e_ker⟩ := hker_eq
  have hker_card : Nat.card ↥φ.ker = Nat.card ↥V := Nat.card_congr e_ker
  have hquot_card : Nat.card (↥V' ⧸ φ.ker) = Nat.card ↥(V'.map π) := by
    have h := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rwa [hrange] at h
  have hprod : Nat.card ↥V' = Nat.card ↥(V'.map π) * Nat.card ↥V := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker, hquot_card, hker_card]
  have := hV_fin
  have := hU_fin
  have hpos_V : 0 < Nat.card ↥V := Nat.card_pos
  have hpos_U : 0 < Nat.card ↥(V'.map π) := Nat.card_pos
  have hpos_V' : 0 < Nat.card ↥V' := by rw [hprod]; exact Nat.mul_pos hpos_U hpos_V
  refine ⟨Nat.finite_of_card_ne_zero (Nat.ne_of_gt hpos_V'), ?_⟩
  rw [hprod, mul_comm]
  exact Nat.mul_le_mul hV_card hU_card

private theorem step_evalSet_subset_subsetPow {G : Type*} [Group G] (t : OuterCommutatorTree)
    (s : LinearStepRecipe t) {S : Fin t.arity → Set G} (hS : ∀ i, IsNormalSubset (S i))
    (TX : Fin t.arity → Set G) (TY : Fin s.word.auxCount → Set G)
    (hTX : ∀ i, TX i ⊆ subsetPow (S i) (2 ^ (t.arity - 1))) :
    s.word.evalSet TX TY ⊆
      subsetPow (t.evalSet S) ((2 ^ (t.arity - 1)) ^ t.arity * 2 ^ (t.arity - 1)) := by
  have h1 := ExtendedWord.evalSet_subset_subsetPow_const s.word TY hS hTX
  have hdeg : s.word.degree ≤ t.arity - 1 := by
    have hd := s.degree_le
    have hht := t.height_le_arity_sub_one
    by_cases h0 : t.height = 0
    · simp only [h0, ↓reduceIte] at hd
      omega
    · simp only [h0, ↓reduceIte] at hd
      omega
  have hexp : (2 ^ (t.arity - 1)) ^ t.arity * 2 ^ s.word.degree ≤
      (2 ^ (t.arity - 1)) ^ t.arity * 2 ^ (t.arity - 1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hdeg)
  exact h1.trans (subsetPow_mono hexp)

private theorem primary_evalSet_subset {G : Type*} [Group G] (t : OuterCommutatorTree)
    (s : LinearStepRecipe t) {S : Fin t.arity → Set G} (hS : ∀ i, IsNormalSubset (S i))
    (i : Fin t.arity) :
    (s.primaryTerms i).evalSet S ⊆ subsetPow (S i) (2 ^ (t.arity - 1)) := by
  have h1 := OuterCommutatorTerm.evalSet_subset_subsetPow_of_mem_range (s.primaryTerms i) hS
    (s.primary_mem_range i)
  have hht : (s.primaryTerms i).tree.height ≤ t.arity - 1 :=
    (s.primary_height_le i).trans t.height_le_arity_sub_one
  exact h1.trans (subsetPow_mono (Nat.pow_le_pow_right (by decide) hht))

private theorem step_quotient_order_le {G : Type*} [Group G] (t : OuterCommutatorTree)
    {recipe : LinearSeriesRecipe t} {S : Fin t.arity → Set G} (hS : ∀ i, IsNormalSubset (S i))
    {N : Fin t.arity → Subgroup G} (hNS : ∀ i, N i = Subgroup.closure (S i))
    {n : Fin t.arity → ℕ} (hn_pos : ∀ i, 0 < n i)
    (hpow : ∀ i, ∀ g ∈ N i, g ^ (n i) ∈ S i)
    {m : ℕ} (hfin : (t.evalSet S).Finite) (hm : Nat.card (t.evalSet S) ≤ m)
    (W : LinearSeriesWitness t recipe N) (k : Fin recipe.len)
    {g : G} (hg : g ∈ (recipe.steps k).word.evalSet
      (fun i ↦ ((recipe.steps k).primaryTerms i).evalSet S)
      (fun j ↦ ((recipe.steps k).auxTerms j).evalSet S)) :
    let K := (2 * m + 1) ^ ((2 ^ (t.arity - 1)) ^ t.arity * 2 ^ (t.arity - 1))
    have _ : (W.series k.castSucc).Normal := W.normal k.castSucc
    let π := QuotientGroup.mk' (W.series k.castSucc)
    IsOfFinOrder (π g) ∧ orderOf (π g) ≤ K * Finset.univ.sup n := by
  classical
  intro K _ π
  let s := recipe.steps k
  let TX := fun i ↦ (s.primaryTerms i).evalSet S
  let TY := fun j ↦ (s.auxTerms j).evalSet S
  let MX := fun i ↦ (s.primaryTerms i).evalSubgroup N
  let MY := fun j ↦ (s.auxTerms j).evalSubgroup N
  have hN : ∀ i, (N i).Normal := fun i ↦ by rw [hNS i]; exact (hS i).normal_closure
  have hNfun : N = fun i ↦ Subgroup.closure (S i) := funext hNS
  have hMX_eq : ∀ i, MX i = Subgroup.closure (TX i) := fun i ↦ by
    dsimp only [MX, TX]
    rw [hNfun]
    exact OuterCommutatorTerm.evalSubgroup_closure_eq_closure_evalSet _ hS
  have hMY_eq : ∀ j, MY j = Subgroup.closure (TY j) := fun j ↦ by
    dsimp only [MY, TY]
    rw [hNfun]
    exact OuterCommutatorTerm.evalSubgroup_closure_eq_closure_evalSet _ hS
  obtain ⟨x, y, hx, hy, hxy⟩ := (ExtendedWord.mem_evalSet_iff s.word TX TY g).mp hg
  have hxM : ∀ i, x i ∈ MX i := fun i ↦ by rw [hMX_eq i]; exact Subgroup.subset_closure (hx i)
  have hyM : ∀ j, y j ∈ MY j := fun j ↦ by rw [hMY_eq j]; exact Subgroup.subset_closure (hy j)
  have hTX_sub : ∀ i, TX i ⊆ subsetPow (S i) (2 ^ (t.arity - 1)) :=
    fun i ↦ primary_evalSet_subset t s hS i
  have hslot : ∃ ℓ : Fin t.arity, slotVal x y s.linSlot ∈ N ℓ ∧
      (∀ (z : G), z ∈ S ℓ →
        evalAtSlot s.word s.linSlot x y z ∈
          subsetPow (t.evalSet S) ((2 ^ (t.arity - 1)) ^ t.arity * 2 ^ (t.arity - 1))) := by
    cases hslot_eq : s.linSlot with
    | inl j₀ =>
      refine ⟨j₀, ?_, ?_⟩
      · have hj₀ : x j₀ ∈ N j₀ :=
          OuterCommutatorTerm.evalSubgroup_le_of_mem_range (s.primaryTerms j₀) N hN
            (s.primary_mem_range j₀) (hxM j₀)
        rw [slotVal_inl]
        exact hj₀
      · intro z hz
        let TX' := Function.update TX j₀ (S j₀)
        have hTX' : ∀ i, TX' i ⊆ subsetPow (S i) (2 ^ (t.arity - 1)) := fun i ↦ by
          rcases eq_or_ne i j₀ with rfl | hne
          · simpa [TX'] using (subset_subsetPow_one (S i)).trans
              (subsetPow_mono (Nat.one_le_pow _ _ (by decide)))
          · simpa [TX', Function.update_of_ne hne] using hTX_sub i
        rw [evalAtSlot_inl]
        have hmem : s.word.eval (Function.update x j₀ z) y ∈ s.word.evalSet TX' TY := by
          refine ExtendedWord.eval_mem_evalSet s.word (fun i ↦ ?_) hy
          rcases eq_or_ne i j₀ with rfl | hne
          · simpa [TX'] using hz
          · simpa [TX', Function.update_of_ne hne] using hx i
        exact step_evalSet_subset_subsetPow t s hS TX' TY hTX' hmem
    | inr j₀ =>
      let q₀ : Fin (s.auxTerms j₀).tree.arity := ⟨0, OuterCommutatorTree.arity_pos _⟩
      let ℓ : Fin t.arity := (s.auxTerms j₀).vars q₀
      refine ⟨ℓ, ?_, ?_⟩
      · have hj₀ : y j₀ ∈ N ℓ :=
          OuterCommutatorTerm.evalSubgroup_le_component (s.auxTerms j₀) N hN q₀ (hyM j₀)
        rw [slotVal_inr]
        exact hj₀
      · intro z hz
        let TY' := Function.update TY j₀ (S ℓ)
        rw [evalAtSlot_inr]
        have hmem : s.word.eval x (Function.update y j₀ z) ∈ s.word.evalSet TX TY' := by
          refine ExtendedWord.eval_mem_evalSet s.word hx (fun j ↦ ?_)
          rcases eq_or_ne j j₀ with rfl | hne
          · simpa [TY'] using hz
          · simpa [TY', Function.update_of_ne hne] using hy j
        exact step_evalSet_subset_subsetPow t s hS TX TY' hTX_sub hmem
  obtain ⟨ℓ, huN, heval_sub⟩ := hslot
  let E_set : Set G := subsetPow (t.evalSet S) ((2 ^ (t.arity - 1)) ^ t.arity * 2 ^ (t.arity - 1))
  have hE_fin : E_set.Finite := finite_subsetPow hfin _
  have hE_card : Nat.card E_set ≤ K :=
    (card_subsetPow_le (t.evalSet S) _).trans (Nat.pow_le_pow_left (by omega) _)
  let u := slotVal x y s.linSlot
  let f : Fin (K + 1) → hE_fin.toFinset := fun r₀ ↦
    ⟨evalAtSlot s.word s.linSlot x y (u ^ (r₀.1 * n ℓ)),
      hE_fin.mem_toFinset.mpr (heval_sub _ (by
        rw [pow_mul]
        exact hpow ℓ (u ^ r₀.1) (pow_mem huN _)))⟩
  have hcard_eq : Fintype.card hE_fin.toFinset = Nat.card E_set := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      ⟨fun x ↦ ⟨x.1, hE_fin.mem_toFinset.mp x.2⟩,
       fun x ↦ ⟨x.1, hE_fin.mem_toFinset.mpr x.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hlt_card : Fintype.card hE_fin.toFinset < Fintype.card (Fin (K + 1)) := by
    rw [Fintype.card_fin, hcard_eq]
    omega
  obtain ⟨r₁, r₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt_card
  have hne_val : r₁.1 ≠ r₂.1 := fun h ↦ hne (Fin.ext h)
  have heq_val : evalAtSlot s.word s.linSlot x y (u ^ (r₁.1 * n ℓ)) =
      evalAtSlot s.word s.linSlot x y (u ^ (r₂.1 * n ℓ)) :=
    congrArg Subtype.val hfeq
  have hlin := W.linear_at_slot k
  have h1 := zpow_eval_eq_evalAtSlot_zpow_mod hlin hxM hyM ((r₁.1 * n ℓ : ℕ) : ℤ)
  have h2 := zpow_eval_eq_evalAtSlot_zpow_mod hlin hxM hyM ((r₂.1 * n ℓ : ℕ) : ℤ)
  rw [hxy] at h1 h2
  have hzpow_eq : QuotientGroup.mk (s := W.series k.castSucc) (g ^ (r₁.1 * n ℓ)) =
      QuotientGroup.mk (s := W.series k.castSucc) (g ^ (r₂.1 * n ℓ)) := by
    have h1' : QuotientGroup.mk (s := W.series k.castSucc) (g ^ (r₁.1 * n ℓ)) =
        QuotientGroup.mk (s := W.series k.castSucc)
          (evalAtSlot s.word s.linSlot x y (u ^ (r₁.1 * n ℓ))) := by
      simpa only [zpow_natCast] using h1
    have h2' : QuotientGroup.mk (s := W.series k.castSucc) (g ^ (r₂.1 * n ℓ)) =
        QuotientGroup.mk (s := W.series k.castSucc)
          (evalAtSlot s.word s.linSlot x y (u ^ (r₂.1 * n ℓ))) := by
      simpa only [zpow_natCast] using h2
    rw [h1', h2', heq_val]
  have hπ_eq : π g ^ (r₁.1 * n ℓ) = π g ^ (r₂.1 * n ℓ) := by
    change QuotientGroup.mk' (W.series k.castSucc) g ^ (r₁.1 * n ℓ) =
      QuotientGroup.mk' (W.series k.castSucc) g ^ (r₂.1 * n ℓ)
    rw [← map_pow, ← map_pow]
    exact hzpow_eq
  rcases lt_or_gt_of_ne hne_val with hlt | hlt
  · let d := (r₂.1 - r₁.1) * n ℓ
    have hd_pos : 0 < d := Nat.mul_pos (Nat.sub_pos_of_lt hlt) (hn_pos ℓ)
    have hd_le : d ≤ K * Finset.univ.sup n := by
      have hdiff : r₂.1 - r₁.1 ≤ K := by have := r₂.2; omega
      exact Nat.mul_le_mul hdiff (Finset.le_sup (f := n) (Finset.mem_univ ℓ))
    have hpow_d : π g ^ d = 1 := by
      have hexp : r₂.1 * n ℓ = r₁.1 * n ℓ + d := by
        dsimp only [d]; rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt hlt)]
      rw [hexp, pow_add] at hπ_eq
      have hmul : π g ^ (r₁.1 * n ℓ) * π g ^ d = π g ^ (r₁.1 * n ℓ) * 1 := by
        rw [mul_one, ← hπ_eq]
      exact mul_left_cancel hmul
    exact ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd_pos, hpow_d⟩,
      (orderOf_le_of_pow_eq_one hd_pos hpow_d).trans hd_le⟩
  · let d := (r₁.1 - r₂.1) * n ℓ
    have hd_pos : 0 < d := Nat.mul_pos (Nat.sub_pos_of_lt hlt) (hn_pos ℓ)
    have hd_le : d ≤ K * Finset.univ.sup n := by
      have hdiff : r₁.1 - r₂.1 ≤ K := by have := r₁.2; omega
      exact Nat.mul_le_mul hdiff (Finset.le_sup (f := n) (Finset.mem_univ ℓ))
    have hpow_d : π g ^ d = 1 := by
      have hexp : r₁.1 * n ℓ = r₂.1 * n ℓ + d := by
        dsimp only [d]; rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt hlt)]
      rw [hexp, pow_add] at hπ_eq
      have hmul : π g ^ (r₂.1 * n ℓ) * π g ^ d = π g ^ (r₂.1 * n ℓ) * 1 := by
        rw [mul_one, hπ_eq]
      exact mul_left_cancel hmul
    exact ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd_pos, hpow_d⟩,
      (orderOf_le_of_pow_eq_one hd_pos hpow_d).trans hd_le⟩

private theorem step_quotient_card_le {G : Type*} [Group G] (t : OuterCommutatorTree)
    {recipe : LinearSeriesRecipe t} {S : Fin t.arity → Set G} (hS : ∀ i, IsNormalSubset (S i))
    {N : Fin t.arity → Subgroup G} (hNS : ∀ i, N i = Subgroup.closure (S i))
    {n : Fin t.arity → ℕ} (hn_pos : ∀ i, 0 < n i)
    (hpow : ∀ i, ∀ g ∈ N i, g ^ (n i) ∈ S i)
    {m : ℕ} (hfin : (t.evalSet S).Finite) (hm : Nat.card (t.evalSet S) ≤ m)
    (W : LinearSeriesWitness t recipe N) (k : Fin recipe.len) :
    let K := (2 * m + 1) ^ ((2 ^ (t.arity - 1)) ^ t.arity * 2 ^ (t.arity - 1))
    have _ : (W.series k.castSucc).Normal := W.normal k.castSucc
    let π := QuotientGroup.mk' (W.series k.castSucc)
    Finite ↥((W.series k.succ).map π) ∧
      Nat.card ↥((W.series k.succ).map π) ≤ (K * Finset.univ.sup n) ^ K := by
  classical
  intro K _ π
  let s := recipe.steps k
  let TX := fun i ↦ (s.primaryTerms i).evalSet S
  let TY := fun j ↦ (s.auxTerms j).evalSet S
  let MX := fun i ↦ (s.primaryTerms i).evalSubgroup N
  let MY := fun j ↦ (s.auxTerms j).evalSubgroup N
  have hTX_norm : ∀ i, IsNormalSubset (TX i) := fun i ↦
    OuterCommutatorTerm.isNormalSubset_evalSet _ hS
  have hTY_norm : ∀ j, IsNormalSubset (TY j) := fun j ↦
    OuterCommutatorTerm.isNormalSubset_evalSet _ hS
  have hNfun : N = fun i ↦ Subgroup.closure (S i) := funext hNS
  have hstep_eq : s.word.evalSubgroup MX MY = Subgroup.closure (s.word.evalSet TX TY) := by
    have h1 : MX = fun i ↦ Subgroup.closure (TX i) := funext fun i ↦ by
      dsimp only [MX, TX]; rw [hNfun]
      exact OuterCommutatorTerm.evalSubgroup_closure_eq_closure_evalSet _ hS
    have h2 : MY = fun j ↦ Subgroup.closure (TY j) := funext fun j ↦ by
      dsimp only [MY, TY]; rw [hNfun]
      exact OuterCommutatorTerm.evalSubgroup_closure_eq_closure_evalSet _ hS
    rw [h1, h2]
    exact ExtendedWord.evalSubgroup_closure_eq_closure_evalSet s.word hTX_norm hTY_norm
  let U := (W.series k.succ).map π
  have hU_eq : U = Subgroup.closure (π '' s.word.evalSet TX TY) := by
    dsimp only [U]
    rw [← W.section_map_eq k, hstep_eq, MonoidHom.map_closure]
  have hTX_sub : ∀ i, TX i ⊆ subsetPow (S i) (2 ^ (t.arity - 1)) :=
    fun i ↦ primary_evalSet_subset t s hS i
  have hset_sub : s.word.evalSet TX TY ⊆
      subsetPow (t.evalSet S) ((2 ^ (t.arity - 1)) ^ t.arity * 2 ^ (t.arity - 1)) :=
    step_evalSet_subset_subsetPow t s hS TX TY hTX_sub
  have hset_fin : (s.word.evalSet TX TY).Finite :=
    (finite_subsetPow hfin _).subset hset_sub
  have hset_card : Nat.card (s.word.evalSet TX TY) ≤ K := by
    refine (Nat.card_mono (finite_subsetPow hfin _) hset_sub).trans ?_
    exact (card_subsetPow_le (t.evalSet S) _).trans (Nat.pow_le_pow_left (by omega) _)
  have himg_fin : (π '' s.word.evalSet TX TY).Finite := hset_fin.image π
  have himg_card : Nat.card (π '' s.word.evalSet TX TY) ≤ K :=
    (Nat.card_image_le hset_fin).trans hset_card
  let emb : himg_fin.toFinset ↪ U :=
    { toFun := fun x ↦
        ⟨x.1, by rw [hU_eq]; exact Subgroup.subset_closure (himg_fin.mem_toFinset.mp x.2)⟩
      inj' := fun _ _ h ↦ Subtype.ext (congrArg (fun u : U ↦ u.1) h) }
  let T_fin : Finset U := himg_fin.toFinset.attach.map emb
  have hT_card : T_fin.card ≤ K := by
    have h1 : T_fin.card = himg_fin.toFinset.card := by
      simp only [T_fin, Finset.card_map, Finset.card_attach]
    have h2 : himg_fin.toFinset.card = Nat.card (π '' s.word.evalSet TX TY) := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr
        ⟨fun x ↦ ⟨x.1, himg_fin.mem_toFinset.mp x.2⟩,
         fun x ↦ ⟨x.1, himg_fin.mem_toFinset.mpr x.2⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [h1, h2]
    exact himg_card
  have hT_gen : Subgroup.closure (T_fin : Set U) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    have hy' : y ∈ Subgroup.closure (π '' s.word.evalSet TX TY) := by rwa [← hU_eq]
    have hmap : Subgroup.map U.subtype (Subgroup.closure (T_fin : Set U)) =
        Subgroup.closure (π '' s.word.evalSet TX TY) := by
      rw [MonoidHom.map_closure]
      congr 1
      ext z
      constructor
      · rintro ⟨u, hu, rfl⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨x, _, rfl⟩
        exact himg_fin.mem_toFinset.mp x.2
      · intro hz
        let u : U := emb ⟨z, himg_fin.mem_toFinset.mpr hz⟩
        refine ⟨u, ?_, rfl⟩
        rw [Finset.mem_coe]
        exact Finset.mem_map.mpr ⟨⟨z, himg_fin.mem_toFinset.mpr hz⟩, Finset.mem_attach _ _, rfl⟩
    have hy_in :
        U.subtype ⟨y, hy⟩ ∈ Subgroup.map U.subtype (Subgroup.closure (T_fin : Set U)) := by
      rw [hmap]; exact hy'
    rcases hy_in with ⟨w, hw, hw_eq⟩
    have : w = ⟨y, hy⟩ := Subtype.ext hw_eq
    rwa [← this]
  let : CommGroup U :=
    { mul_comm := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        ext
        rcases ha with ⟨x, hx, rfl⟩
        rcases hb with ⟨y, hy, rfl⟩
        have hxW : x ∈ t.evalSubgroup N := (W.monotone (Fin.le_last _) |>.trans_eq W.top_eq) hx
        have hyW : y ∈ t.evalSubgroup N := (W.monotone (Fin.le_last _) |>.trans_eq W.top_eq) hy
        have hcomm : ⁅y⁻¹, x⁻¹⁆ ∈ W.series k.castSucc := by
          have h0 : ⁅y⁻¹, x⁻¹⁆ ∈ W.series 0 := by
            rw [W.bot_eq]
            exact Subgroup.commutator_mem_commutator (inv_mem hyW) (inv_mem hxW)
          exact W.monotone (Fin.zero_le _) h0
        change π x * π y = π y * π x
        rw [← map_mul, ← map_mul]
        exact QuotientGroup.eq.mpr (by
          simpa only [commutatorElement_def, inv_inv, mul_inv_rev, mul_assoc] using hcomm) }
  have hord : ∀ u ∈ T_fin, IsOfFinOrder u ∧ orderOf u ≤ K * Finset.univ.sup n := fun u hu ↦ by
    rcases Finset.mem_map.mp hu with ⟨x, _, rfl⟩
    rcases himg_fin.mem_toFinset.mp x.2 with ⟨g, hg, hgx⟩
    obtain ⟨hfin_g, hord_g⟩ := step_quotient_order_le t hS hNS hn_pos hpow hfin hm W k hg
    constructor
    · exact isOfFinOrder_iff_pow_eq_one.mpr (by
        obtain ⟨d, hd, hpowd⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin_g
        refine ⟨d, hd, Subtype.ext ?_⟩
        change x.1 ^ d = (1 : G ⧸ W.series k.castSucc)
        rw [← hgx, hpowd])
    · have hpow_ord : emb x ^ orderOf (π g) = 1 := by
        refine Subtype.ext ?_
        change x.1 ^ orderOf (π g) = (1 : G ⧸ W.series k.castSucc)
        rw [← hgx, pow_orderOf_eq_one]
      have hpos_ord : 0 < orderOf (π g) := hfin_g.orderOf_pos
      exact (orderOf_le_of_pow_eq_one hpos_ord hpow_ord).trans hord_g
  obtain ⟨hU_fin, hU_card⟩ := Group.card_le_prod_orderOf_of_commGroup_closure T_fin hT_gen
    (fun u hu ↦ (hord u hu).1)
  have hprod_le : (∏ u ∈ T_fin, orderOf u) ≤ (K * Finset.univ.sup n) ^ T_fin.card := by
    calc
      ∏ u ∈ T_fin, orderOf u ≤ ∏ _ ∈ T_fin, (K * Finset.univ.sup n) :=
        Finset.prod_le_prod fun u hu ↦ (hord u hu).2
      _ = (K * Finset.univ.sup n) ^ T_fin.card := Finset.prod_const _
  have hK_pos : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
  have hsup_pos : 1 ≤ Finset.univ.sup n := by
    have i0 : Fin t.arity := ⟨0, t.arity_pos⟩
    exact (hn_pos i0).trans_le (Finset.le_sup (f := n) (Finset.mem_univ i0))
  have hbase_pos : 1 ≤ K * Finset.univ.sup n := Nat.mul_pos hK_pos hsup_pos
  exact ⟨hU_fin, hU_card.trans (hprod_le.trans (Nat.pow_le_pow_right hbase_pos hT_card))⟩

/-- Theorem 1.2 of `arXiv:2404.00023` for an outer
commutator tree `t`: if `N_i = ⟨S_i⟩` for normal subsets `S_i` containing all `n_i`-th powers of
`N_i` (`0 < n_i`), and `t.evalSet S` is finite of cardinality `≤ m`, then `t.evalSubgroup N` is
finite of `(m, t.arity, n)`-bounded order `≤ ocwConciseOrderBound m t.arity n`. -/
theorem theorem_ocw_concise_most_general_tree {G : Type*} [Group G] (t : OuterCommutatorTree)
    {S : Fin t.arity → Set G} (hS : ∀ i, IsNormalSubset (S i))
    {N : Fin t.arity → Subgroup G} (hNS : ∀ i, N i = Subgroup.closure (S i))
    {n : Fin t.arity → ℕ} (hn_pos : ∀ i, 0 < n i)
    (hpow : ∀ i, ∀ g ∈ N i, g ^ (n i) ∈ S i)
    {m : ℕ} (hfin : (t.evalSet S).Finite) (hm : Nat.card (t.evalSet S) ≤ m) :
    Finite ↥(t.evalSubgroup N) ∧
      Nat.card ↥(t.evalSubgroup N) ≤ ocwConciseOrderBound m t.arity n := by
  have hN : ∀ i, (N i).Normal := fun i ↦ by rw [hNS i]; exact (hS i).normal_closure
  let recipe := linearSeriesRecipe t
  let W := linearSeriesWitness t N hN
  let K := (2 * m + 1) ^ ((2 ^ (t.arity - 1)) ^ t.arity * 2 ^ (t.arity - 1))
  let B_step := (K * Finset.univ.sup n) ^ K
  have hstep_ind : ∀ j : ℕ, (hj : j ≤ recipe.len) →
      Finite ↥(W.series ⟨j, Nat.lt_succ_of_le hj⟩) ∧
        Nat.card ↥(W.series ⟨j, Nat.lt_succ_of_le hj⟩) ≤
          Group.verbalDerivedBound m * B_step ^ j := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hV0_eq : W.series ⟨0, Nat.lt_succ_of_le hj⟩ = ⁅t.evalSubgroup N, t.evalSubgroup N⁆ :=
        W.bot_eq
      have ht_eq : t.evalSubgroup N = Subgroup.closure (t.evalSet S) := by
        have : N = fun i ↦ Subgroup.closure (S i) := funext hNS
        rw [this]
        exact OuterCommutatorTree.evalSubgroup_closure_eq_closure_evalSet t hS
      have ht_norm : IsNormalSubset (t.evalSet S) :=
        OuterCommutatorTree.isNormalSubset_evalSet t hS
      obtain ⟨e_comm⟩ := equiv_commutator_self (t.evalSubgroup N)
      have hcomm_fin : Finite ↥(_root_.commutator (t.evalSubgroup N)) := by
        rw [ht_eq]
        exact Subgroup.finite_commutator_closure_of_isNormalSubset ht_norm hfin
      have hcomm_card : Nat.card ↥(_root_.commutator (t.evalSubgroup N)) ≤
          Group.verbalDerivedBound m := by
        rw [ht_eq]
        exact Subgroup.card_commutator_closure_le_of_isNormalSubset ht_norm hfin hm
      have hfin0 : Finite ↥(W.series ⟨0, Nat.lt_succ_of_le hj⟩) := by
        rw [hV0_eq]
        exact Finite.of_equiv _ e_comm.toEquiv
      have hcard0 : Nat.card ↥(W.series ⟨0, Nat.lt_succ_of_le hj⟩) ≤
          Group.verbalDerivedBound m * B_step ^ 0 := by
        rw [hV0_eq, pow_zero, mul_one, ← Nat.card_congr e_comm.toEquiv]
        exact hcomm_card
      exact ⟨hfin0, hcard0⟩
    | succ j ih =>
      intro hj
      have hj' : j < recipe.len := hj
      obtain ⟨hV_fin, hV_card⟩ := ih (le_of_lt hj')
      let k : Fin recipe.len := ⟨j, hj'⟩
      have _ : (W.series k.castSucc).Normal := W.normal k.castSucc
      obtain ⟨hU_fin, hU_card⟩ :=
        step_quotient_card_le t hS hNS hn_pos hpow hfin hm W k
      have hVV' : W.series k.castSucc ≤ W.series k.succ := W.monotone (Fin.castSucc_le_succ k)
      obtain ⟨hfin_s, hcard_s⟩ :=
        card_subgroup_le_of_quotient_le hVV' hV_fin hV_card hU_fin hU_card
      refine ⟨hfin_s, hcard_s.trans ?_⟩
      rw [pow_succ, mul_assoc]
  obtain ⟨hfin_top, hcard_top⟩ := hstep_ind recipe.len le_rfl
  rw [W.top_eq] at hfin_top hcard_top
  refine ⟨hfin_top, hcard_top.trans ?_⟩
  have hK_pos : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
  have hsup_pos : 1 ≤ Finset.univ.sup n := by
    have i0 : Fin t.arity := ⟨0, t.arity_pos⟩
    exact (hn_pos i0).trans_le (Finset.le_sup (f := n) (Finset.mem_univ i0))
  have hB_pos : 1 ≤ B_step := Nat.one_le_pow _ _ (Nat.mul_pos hK_pos hsup_pos)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB_pos (linearSeriesRecipe_len_le recipe))

/-- Theorem 1.2 of `arXiv:2404.00023` for an outer
commutator word `w : FreeGroup (Fin r)` using all `r` variables. -/
theorem theorem_ocw_concise_most_general {G : Type*} [Group G] {r : ℕ} {w : FreeGroup (Fin r)}
    (hw : FreeGroup.IsOuterCommutatorOn Set.univ w)
    {S : Fin r → Set G} (hS : ∀ i, IsNormalSubset (S i))
    {N : Fin r → Subgroup G} (hNS : ∀ i, N i = Subgroup.closure (S i))
    {n : Fin r → ℕ} (hn_pos : ∀ i, 0 < n i)
    (hpow : ∀ i, ∀ g ∈ N i, g ^ (n i) ∈ S i)
    {m : ℕ} (hfin : (Group.wordSubsetValues w S).Finite)
    (hm : Nat.card (Group.wordSubsetValues w S) ≤ m) :
    Finite ↥(Group.wordSubgroup w (fun i ↦ (N i : Set G))) ∧
      Nat.card ↥(Group.wordSubgroup w (fun i ↦ (N i : Set G))) ≤ ocwConciseOrderBound m r n := by
  obtain ⟨t, e, htw, _⟩ := exists_tree_equiv_of_isOuterCommutatorOn_univ hw
  have hS_ne : ∀ i, (S i).Nonempty := fun i ↦ ⟨1, by simpa using hpow i 1 (one_mem _)⟩
  have harity : t.arity = r := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  have hevalSet : t.evalSet (S ∘ e) = Group.wordSubsetValues w S := by
    rw [← htw]
    exact (OuterCommutatorTree.evalSet_eq_wordSubsetValues_comp t e.injective hS_ne).symm
  have hN : ∀ i, (N i).Normal := fun i ↦ by rw [hNS i]; exact (hS i).normal_closure
  have hevalSub : t.evalSubgroup (N ∘ e) = Group.wordSubgroup w (fun i ↦ (N i : Set G)) := by
    rw [← htw]
    exact (Group.wordSubgroup_eq_evalSubgroup_of_toFreeGroupIn t (ι := e.toEmbedding) N
      (fun a _ ↦ hN a)).symm
  obtain ⟨hfin_t, hcard_t⟩ := theorem_ocw_concise_most_general_tree t (S := S ∘ e) (N := N ∘ e)
    (m := m) (fun i ↦ hS (e i)) (fun i ↦ hNS (e i)) (fun i ↦ hn_pos (e i)) (fun i ↦ hpow (e i))
    (by rw [hevalSet]; exact hfin) (by rw [hevalSet]; exact hm)
  rw [hevalSub] at hfin_t hcard_t
  refine ⟨hfin_t, hcard_t.trans_eq ?_⟩
  subst harity
  have hsup : Finset.univ.sup (fun i ↦ n (e i)) = Finset.univ.sup n := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ Finset.le_sup (Finset.mem_univ (e i)))
      (Finset.sup_le fun j _ ↦ ?_)
    have hj := Finset.le_sup (f := fun i ↦ n (e i)) (Finset.mem_univ (e.symm j))
    simpa only [Equiv.apply_symm_apply] using hj
  rw [ocwConciseOrderBound_def, ocwConciseOrderBound_def, hsup]

private theorem varExponent_lift_disjoint {r : ℕ} {β : Fin r → Type*} (i : Fin r)
    (u : FreeGroup (β i)) (b : β i) :
    FreeGroup.varExponent (FreeGroup.lift (fun c ↦ FreeGroup.of (⟨i, c⟩ : Σ j, β j)) u) ⟨i, b⟩ =
      FreeGroup.varExponent u b := by
  rw [FreeGroup.varExponent_def, FreeGroup.varExponent_def]
  congr 1
  have hhom : (FreeGroup.varExponentHom (⟨i, b⟩ : Σ j, β j)).comp
      (FreeGroup.lift (fun c ↦ FreeGroup.of (⟨i, c⟩ : Σ j, β j))) =
      FreeGroup.varExponentHom b := by
    apply FreeGroup.ext_hom
    intro c
    simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    rcases eq_or_ne c b with rfl | hne
    · rw [FreeGroup.varExponentHom_of_self, FreeGroup.varExponentHom_of_self]
    · have hne' : (⟨i, c⟩ : Σ j, β j) ≠ ⟨i, b⟩ := fun h ↦ hne (by cases h; rfl)
      rw [FreeGroup.varExponentHom_of_ne hne', FreeGroup.varExponentHom_of_ne hne]
  rw [← MonoidHom.comp_apply (FreeGroup.varExponentHom _), hhom]

private theorem lift_mem_closure_image {α β : Type*} (V : Set β) (f : α → β)
    (hf : ∀ a, f a ∈ V) (u : FreeGroup α) :
    FreeGroup.lift (fun a ↦ FreeGroup.of (f a)) u ∈ Subgroup.closure (FreeGroup.of '' V) :=
  FreeGroup.range_lift_le (fun _ ⟨a, ha⟩ ↦ ha ▸ Subgroup.subset_closure ⟨f a, hf a, rfl⟩) ⟨u, rfl⟩

private theorem natAbs_zpow_mem_wordValues {α G : Type*} [Group G] (u : FreeGroup α)
    (a : α) (x : G) :
    x ^ (FreeGroup.varExponent u a).natAbs ∈ Group.wordValues G u := by
  rw [Group.wordValues_def]
  let d := FreeGroup.varExponent u a
  rcases Int.le_total 0 d with hd | hd
  · have hmem := FreeGroup.zpow_varExponent_mem_range_evalWord u a x
    have hexp : x ^ d.natAbs = x ^ d := by
      have : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd
      rw [← zpow_natCast, this]
    rwa [hexp]
  · have hmem := FreeGroup.zpow_varExponent_mem_range_evalWord u a x⁻¹
    have hexp : x ^ d.natAbs = x⁻¹ ^ d := by
      have : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos hd
      rw [← zpow_natCast, this, zpow_neg, ← inv_zpow]
    rwa [hexp]

/-- Corollary 1.3 of `arXiv:2404.00023` (common-alphabet
disjoint-support version): if `w` is an outer commutator word in `r` variables and
`u_1, ..., u_r` are non-commutator words in pairwise disjoint variable sets `V_i`, then
`w(u_1, ..., u_r)` is boundedly concise. -/
theorem corollary_ocw_of_non_comm_concise_of_disjoint.{u_g, v} {r : ℕ} {w : FreeGroup (Fin r)}
    (hw : FreeGroup.IsOuterCommutatorOn Set.univ w) {α : Type v} (u : Fin r → FreeGroup α)
    {V : Fin r → Set α} (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j))
    (huV : ∀ i, u i ∈ Subgroup.closure (FreeGroup.of '' V i))
    (hu : ∀ i, ¬ FreeGroup.IsCommutatorWord (u i)) :
    Group.IsBoundedlyConcise.{u_g, v} (FreeGroup.lift u w) := by
  have ha : ∀ i, ∃ a : α, FreeGroup.varExponent (u i) a ≠ 0 :=
    fun i ↦ FreeGroup.exists_varExponent_ne_zero_of_not_isCommutatorWord (hu i)
  choose a ha_ne using ha
  let n : Fin r → ℕ := fun i ↦ (FreeGroup.varExponent (u i) (a i)).natAbs
  have hn_pos : ∀ i, 0 < n i := fun i ↦ Int.natAbs_pos.mpr (ha_ne i)
  rw [Group.isBoundedlyConcise_iff]
  intro m
  refine ⟨ocwConciseOrderBound m r n, ?_⟩
  intro G _ hfin hm
  let S : Fin r → Set G := fun i ↦ Group.wordValues G (u i)
  let N : Fin r → Subgroup G := fun i ↦ Subgroup.closure (S i)
  have hS : ∀ i, IsNormalSubset (S i) := fun i ↦ Group.isNormalSubset_wordValues (u i)
  have hpow : ∀ i, ∀ g ∈ N i, g ^ n i ∈ S i := fun i g _ ↦ natAbs_zpow_mem_wordValues (u i) (a i) g
  have hset_eq : Group.wordSubsetValues w S = Group.wordValues G (FreeGroup.lift u w) :=
    Group.wordSubsetValues_lift_eq_of_disjoint w u hdisj huV
  have hsub_eq : Group.wordSubgroup w (fun i ↦ (N i : Set G)) =
      Group.verbalSubgroup G {FreeGroup.lift u w} := by
    have hcl := Group.wordSubgroup_closure_eq_of_isOuterCommutatorOn_univ hw hS (G := G)
    have hlift := Group.wordSubgroup_lift_eq_of_disjoint w u hdisj huV (G := G)
    exact hcl.trans hlift
  obtain ⟨hfin_sub, hcard_sub⟩ := theorem_ocw_concise_most_general hw hS (fun _ ↦ rfl) hn_pos hpow
    (m := m) (by rw [hset_eq]; exact hfin) (by rw [hset_eq]; exact hm)
  rw [hsub_eq] at hfin_sub hcard_sub
  exact ⟨hfin_sub, hcard_sub⟩

/-- Corollary 1.3 of `arXiv:2404.00023` (disjoint variable
types): if `w` is an outer commutator word in `r` variables and `u_1, ..., u_r` are
non-commutator words in disjoint alphabets `β i`, then `w(u_1, ..., u_r)` is boundedly concise. -/
theorem corollary_ocw_of_non_comm_concise.{u_g, v} {r : ℕ} {w : FreeGroup (Fin r)}
    (hw : FreeGroup.IsOuterCommutatorOn Set.univ w) {β : Fin r → Type v}
    (u : ∀ i, FreeGroup (β i)) (hu : ∀ i, ¬ FreeGroup.IsCommutatorWord (u i)) :
    Group.IsBoundedlyConcise.{u_g, v} (substDisjoint w u) := by
  let u' : Fin r → FreeGroup (Σ i, β i) :=
    fun i ↦ FreeGroup.lift (fun b ↦ FreeGroup.of ⟨i, b⟩) (u i)
  let V : Fin r → Set (Σ i, β i) := fun i ↦ { p | p.1 = i }
  have hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro ⟨k, _⟩ hk1 hk2
    exact hij (hk1.symm.trans hk2)
  have huV : ∀ i, u' i ∈ Subgroup.closure (FreeGroup.of '' V i) := fun i ↦
    lift_mem_closure_image (V i) (fun b ↦ (⟨i, b⟩ : Σ j, β j)) (fun _ ↦ rfl) (u i)
  have hu' : ∀ i, ¬ FreeGroup.IsCommutatorWord (u' i) := fun i hcomm ↦ by
    obtain ⟨b, hb⟩ := FreeGroup.exists_varExponent_ne_zero_of_not_isCommutatorWord (hu i)
    rw [FreeGroup.isCommutatorWord_iff] at hcomm
    exact hb ((varExponent_lift_disjoint i (u i) b).symm.trans (hcomm ⟨i, b⟩))
  exact corollary_ocw_of_non_comm_concise_of_disjoint hw u' hdisj huV hu'

/-- Power specialization of Corollary 1.3 of `arXiv:2404.00023`:
`w(x_1^{n_1}, ..., x_r^{n_r})` is boundedly concise for all nonzero integers `n_1, ..., n_r`. -/
theorem corollary_ocw_of_non_comm_concise_power.{u_g} {r : ℕ} {w : FreeGroup (Fin r)}
    (hw : FreeGroup.IsOuterCommutatorOn Set.univ w) (n : Fin r → ℤ) (hn : ∀ i, n i ≠ 0) :
    Group.IsBoundedlyConcise.{u_g, 0} (FreeGroup.lift (fun i ↦ FreeGroup.of i ^ n i) w) := by
  refine corollary_ocw_of_non_comm_concise_of_disjoint hw (fun i ↦ FreeGroup.of i ^ n i)
    (V := fun i ↦ {i}) (fun i j hij ↦ Set.disjoint_singleton.mpr hij) ?_ ?_
  · intro i
    have hi : FreeGroup.of i ∈ Subgroup.closure (FreeGroup.of '' ({i} : Set (Fin r))) :=
      Subgroup.subset_closure ⟨i, rfl, rfl⟩
    exact zpow_mem hi (n i)
  · intro i hcomm
    rw [FreeGroup.isCommutatorWord_iff] at hcomm
    have h0 := hcomm i
    rw [FreeGroup.varExponent_zpow, FreeGroup.varExponent_of_self, mul_one] at h0
    exact hn i h0

/-- Corollary 1.4 of `arXiv:2404.00023` (tree version). -/
theorem corollary_ocw_concise_on_normal_tree {G : Type*} [Group G] (t : OuterCommutatorTree)
    (N : Fin t.arity → Subgroup G) (hN : ∀ i, (N i).Normal)
    {m : ℕ} (hfin : (t.evalSet (fun i ↦ (N i : Set G))).Finite)
    (hm : Nat.card (t.evalSet (fun i ↦ (N i : Set G))) ≤ m) :
    Finite ↥(t.evalSubgroup N) ∧
      Nat.card ↥(t.evalSubgroup N) ≤ ocwConciseOrderBound m t.arity (fun _ ↦ 1) :=
  theorem_ocw_concise_most_general_tree t (S := fun i ↦ (N i : Set G))
    (fun i ↦ Group.isNormalSubset_of_normal (N i)) (fun i ↦ (Subgroup.closure_eq (N i)).symm)
    (fun _ ↦ Nat.one_pos) (fun i g hg ↦ by rw [pow_one]; exact hg) hfin hm

/-- Corollary 1.4 of `arXiv:2404.00023`. -/
theorem corollary_ocw_concise_on_normal {G : Type*} [Group G] {r : ℕ} {w : FreeGroup (Fin r)}
    (hw : FreeGroup.IsOuterCommutatorOn Set.univ w)
    (N : Fin r → Subgroup G) (hN : ∀ i, (N i).Normal)
    {m : ℕ} (hfin : (Group.wordSubsetValues w (fun i ↦ (N i : Set G))).Finite)
    (hm : Nat.card (Group.wordSubsetValues w (fun i ↦ (N i : Set G))) ≤ m) :
    Finite ↥(Group.wordSubgroup w (fun i ↦ (N i : Set G))) ∧
      Nat.card ↥(Group.wordSubgroup w (fun i ↦ (N i : Set G))) ≤
        ocwConciseOrderBound m r (fun _ ↦ 1) :=
  theorem_ocw_concise_most_general hw (S := fun i ↦ (N i : Set G))
    (fun i ↦ Group.isNormalSubset_of_normal (N i)) (fun i ↦ (Subgroup.closure_eq (N i)).symm)
    (fun _ ↦ Nat.one_pos) (fun i g hg ↦ by rw [pow_one]; exact hg) hfin hm

/-- Theorem A of `arXiv:2404.00023`: for an outer commutator word `w` in `r` variables and
non-commutator words `u_1, ..., u_r` in disjoint sets of variables, `w(u_1, ..., u_r)` is
concise. -/
theorem theorem_A.{u_g, v} {r : ℕ} {w : FreeGroup (Fin r)}
    (hw : FreeGroup.IsOuterCommutatorOn Set.univ w) {β : Fin r → Type v}
    (u : ∀ i, FreeGroup (β i)) (hu : ∀ i, ¬ FreeGroup.IsCommutatorWord (u i)) :
    Group.IsConcise.{u_g, v} (substDisjoint w u) :=
  (corollary_ocw_of_non_comm_concise hw u hu).isConcise

/-- Theorem A of `arXiv:2404.00023` (common-alphabet disjoint-support version). -/
theorem theorem_A_of_disjoint.{u_g, v} {r : ℕ} {w : FreeGroup (Fin r)}
    (hw : FreeGroup.IsOuterCommutatorOn Set.univ w) {α : Type v} (u : Fin r → FreeGroup α)
    {V : Fin r → Set α} (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j))
    (huV : ∀ i, u i ∈ Subgroup.closure (FreeGroup.of '' V i))
    (hu : ∀ i, ¬ FreeGroup.IsCommutatorWord (u i)) :
    Group.IsConcise.{u_g, v} (FreeGroup.lift u w) :=
  (corollary_ocw_of_non_comm_concise_of_disjoint hw u hdisj huV hu).isConcise

/-- Power specialization of Theorem A of `arXiv:2404.00023`: `w(x_1^{n_1}, ..., x_r^{n_r})` is
concise whenever `n_1, ..., n_r ≠ 0`. -/
theorem theorem_A_power.{u_g} {r : ℕ} {w : FreeGroup (Fin r)}
    (hw : FreeGroup.IsOuterCommutatorOn Set.univ w) (n : Fin r → ℤ) (hn : ∀ i, n i ≠ 0) :
    Group.IsConcise.{u_g, 0} (FreeGroup.lift (fun i ↦ FreeGroup.of i ^ n i) w) :=
  (corollary_ocw_of_non_comm_concise_power hw n hn).isConcise

/-- Theorem B of `arXiv:2404.00023`: if `w` is an outer commutator word in `r` variables and
`N = (N_1, ..., N_r)` is a tuple of normal subgroups of `G` such that `w{N}` is finite, then
`w(N)` is also finite. -/
theorem theorem_B {G : Type*} [Group G] {r : ℕ} {w : FreeGroup (Fin r)}
    (hw : FreeGroup.IsOuterCommutatorOn Set.univ w)
    (N : Fin r → Subgroup G) (hN : ∀ i, (N i).Normal)
    (hfin : (Group.wordSubsetValues w (fun i ↦ (N i : Set G))).Finite) :
    Finite ↥(Group.wordSubgroup w (fun i ↦ (N i : Set G))) :=
  (corollary_ocw_concise_on_normal hw N hN hfin le_rfl).1

/-- Non-vacuity witness on `Equiv.Perm (Fin 3)` with `t = .comm .leaf .leaf` and `N = (⊤, ⊤)`:
the hypotheses of Theorem 1.1, Theorem 1.2, Corollary 1.4, and Theorem B hold jointly on a
non-abelian finite group with nontrivial derived subgroup `⁅⊤, ⊤⁆ ≠ ⊥`. -/
theorem nonvacuity_witness_perm_fin_three :
    let t := OuterCommutatorTree.comm .leaf .leaf
    let G := Equiv.Perm (Fin 3)
    let N : Fin t.arity → Subgroup G := fun _ ↦ ⊤
    Nontrivial ↥(t.evalSubgroup N) ∧
      Finite ↥(t.evalSubgroup N) ∧
      Nat.card ↥(t.evalSubgroup N) ≤
        ocwConciseOrderBound (Nat.card (t.evalSet (fun i ↦ (N i : Set G)))) t.arity (fun _ ↦ 1) ∧
      Nonempty (LinearSeriesWitness t (linearSeriesRecipe t) N) := by
  let t := OuterCommutatorTree.comm .leaf .leaf
  let G := Equiv.Perm (Fin 3)
  let N : Fin t.arity → Subgroup G := fun _ ↦ ⊤
  have hN : ∀ i, (N i).Normal := fun _ ↦ inferInstance
  have hfin : (t.evalSet (fun i ↦ (N i : Set G))).Finite := Set.toFinite _
  obtain ⟨hfin_sub, hcard_sub⟩ := corollary_ocw_concise_on_normal_tree t N hN hfin le_rfl
  have hnt : Nontrivial ↥(t.evalSubgroup N) := by
    let g₁ : G := Equiv.swap 0 1
    let g₂ : G := Equiv.swap 1 2
    have hmem : ⁅g₁, g₂⁆ ∈ t.evalSubgroup N := by
      rw [OuterCommutatorTree.evalSubgroup_comm]
      exact Subgroup.commutator_mem_commutator
        (by rw [OuterCommutatorTree.evalSubgroup_leaf]; exact Subgroup.mem_top _)
        (by rw [OuterCommutatorTree.evalSubgroup_leaf]; exact Subgroup.mem_top _)
    have hne : ⁅g₁, g₂⁆ ≠ 1 := by decide
    refine ⟨⟨⟨1, one_mem _⟩, ⟨⁅g₁, g₂⁆, hmem⟩, fun h ↦ hne (congrArg Subtype.val h).symm⟩⟩
  exact ⟨hnt, hfin_sub, hcard_sub, ⟨linearSeriesWitness t N hN⟩⟩

/-- Sharpness witness for `0 < n i` in Theorem 1.2: on `Multiplicative ℤ` with `t = .leaf`,
`S = {0, ±1}`, `N = ⊤`, and `n 0 = 0`, all `0`-th powers lie in `S` and `t.evalSet S` is finite,
yet `t.evalSubgroup N` is infinite. -/
theorem sharpness_witness_zero_exponent_multiplicative_int :
    let t := OuterCommutatorTree.leaf
    let G := Multiplicative ℤ
    let S : Fin t.arity → Set G := fun _ ↦
      {Multiplicative.ofAdd (0 : ℤ), Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)}
    let N : Fin t.arity → Subgroup G := fun _ ↦ ⊤
    let n : Fin t.arity → ℕ := fun _ ↦ 0
    (∀ i, IsNormalSubset (S i)) ∧
      (∀ i, N i = Subgroup.closure (S i)) ∧
      (∀ i, ∀ g ∈ N i, g ^ (n i) ∈ S i) ∧
      (t.evalSet S).Finite ∧
      Infinite ↥(t.evalSubgroup N) := by
  let t := OuterCommutatorTree.leaf
  let G := Multiplicative ℤ
  let S : Fin t.arity → Set G := fun _ ↦
    {Multiplicative.ofAdd (0 : ℤ), Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)}
  let N : Fin t.arity → Subgroup G := fun _ ↦ ⊤
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i g s hs
    rw [mul_inv_cancel_comm]
    exact hs
  · intro i
    dsimp only [N]
    rw [eq_comm, eq_top_iff]
    intro x _
    have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ Subgroup.closure (S i) :=
      Subgroup.subset_closure (by simp [S])
    have hx : x = (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd x := by
      simp [← ofAdd_zsmul]
    rw [hx]
    exact zpow_mem h1 _
  · intro i g _
    simp
  · have heq : t.evalSet S = S 0 := OuterCommutatorTree.evalSet_leaf S
    rw [heq]
    exact (Set.finite_singleton _).insert _ |>.insert _
  · rw [OuterCommutatorTree.evalSubgroup_leaf]
    have hinf : Infinite G := inferInstance
    exact Equiv.infinite_iff (Subgroup.topEquiv.toEquiv) |>.mpr hinf

/-- Height-`2` non-vacuity witness on `Equiv.Perm (Fin 4)` with
`t = OuterCommutatorTree.solvableTree 2` and `N = (⊤, ⊤, ⊤, ⊤)`: exercises the inductive `h ≥ 2`
`combineRecipe`/`combineWitness` construction with nontrivial second derived subgroup
`[[⊤, ⊤], [⊤, ⊤]] ≠ ⊥`. -/
theorem nonvacuity_witness_solvable_two_perm_fin_four :
    let t := OuterCommutatorTree.solvableTree 2
    let G := Equiv.Perm (Fin 4)
    let N : Fin t.arity → Subgroup G := fun _ ↦ ⊤
    t.height = 2 ∧
      Nontrivial ↥(t.evalSubgroup N) ∧
      Finite ↥(t.evalSubgroup N) ∧
      Nonempty (LinearSeriesWitness t (linearSeriesRecipe t) N) := by
  let t := OuterCommutatorTree.solvableTree 2
  let G := Equiv.Perm (Fin 4)
  let N : Fin t.arity → Subgroup G := fun _ ↦ ⊤
  have hN : ∀ i, (N i).Normal := fun _ ↦ inferInstance
  have hfin : (t.evalSet (fun i ↦ (N i : Set G))).Finite := Set.toFinite _
  obtain ⟨hfin_sub, _⟩ := corollary_ocw_concise_on_normal_tree t N hN hfin le_rfl
  have hnt : Nontrivial ↥(t.evalSubgroup N) := by
    let a : G := Equiv.swap 0 1
    let b : G := Equiv.swap 1 2
    let c : G := Equiv.swap 0 2
    let d : G := Equiv.swap 2 3
    have hmem : ⁅⁅a, b⁆, ⁅c, d⁆⁆ ∈ t.evalSubgroup N := by
      let t₀ := OuterCommutatorTree.comm (.comm .leaf .leaf) (.comm .leaf .leaf)
      let N₀ : Fin t₀.arity → Subgroup G := fun _ ↦ ⊤
      change ⁅⁅a, b⁆, ⁅c, d⁆⁆ ∈ t₀.evalSubgroup N₀
      rw [OuterCommutatorTree.evalSubgroup_comm]
      exact Subgroup.commutator_mem_commutator
        (Subgroup.commutator_mem_commutator
          (by rw [OuterCommutatorTree.evalSubgroup_leaf]; exact Subgroup.mem_top _)
          (by rw [OuterCommutatorTree.evalSubgroup_leaf]; exact Subgroup.mem_top _))
        (Subgroup.commutator_mem_commutator
          (by rw [OuterCommutatorTree.evalSubgroup_leaf]; exact Subgroup.mem_top _)
          (by rw [OuterCommutatorTree.evalSubgroup_leaf]; exact Subgroup.mem_top _))
    have hne : ⁅⁅a, b⁆, ⁅c, d⁆⁆ ≠ 1 := by decide
    refine ⟨⟨⟨1, one_mem _⟩, ⟨⁅⁅a, b⁆, ⁅c, d⁆⁆, hmem⟩, fun h ↦ hne (congrArg Subtype.val h).symm⟩⟩
  exact ⟨OuterCommutatorTree.height_solvableTree 2, hnt, hfin_sub, ⟨linearSeriesWitness t N hN⟩⟩

/-- Non-vacuity witness for Theorem 1.2 with `n i = 3 > 1` on `Equiv.Perm (Fin 4)` with
`t = .comm .leaf .leaf`, `S i = Set.range (· ^ 3)`, and `N i = ⊤`: the cubes generate `S_4`, all
`3`-rd powers lie in `S i`, `t.evalSet S` is finite, and `t.evalSubgroup N = ⁅⊤, ⊤⁆` is
nontrivial with order bounded by `ocwConciseOrderBound`. -/
theorem nonvacuity_witness_cubes_perm_fin_four :
    let t := OuterCommutatorTree.comm .leaf .leaf
    let G := Equiv.Perm (Fin 4)
    let S : Fin t.arity → Set G := fun _ ↦ Set.range fun g : G ↦ g ^ 3
    let N : Fin t.arity → Subgroup G := fun _ ↦ ⊤
    let n : Fin t.arity → ℕ := fun _ ↦ 3
    (∀ i, IsNormalSubset (S i)) ∧
      (∀ i, N i = Subgroup.closure (S i)) ∧
      (∀ i, 0 < n i) ∧
      (∀ i, ∀ g ∈ N i, g ^ n i ∈ S i) ∧
      Nontrivial ↥(t.evalSubgroup N) ∧
      Finite ↥(t.evalSubgroup N) ∧
      Nat.card ↥(t.evalSubgroup N) ≤ ocwConciseOrderBound (Nat.card (t.evalSet S)) t.arity n := by
  let t := OuterCommutatorTree.comm .leaf .leaf
  let G := Equiv.Perm (Fin 4)
  let S : Fin t.arity → Set G := fun _ ↦ Set.range fun g : G ↦ g ^ 3
  let N : Fin t.arity → Subgroup G := fun _ ↦ ⊤
  let n : Fin t.arity → ℕ := fun _ ↦ 3
  have hS : ∀ i, IsNormalSubset (S i) := by
    rintro i g _ ⟨x, rfl⟩
    exact ⟨g * x * g⁻¹, conj_pow⟩
  have hNS : ∀ i, N i = Subgroup.closure (S i) := by
    intro i
    dsimp only [N]
    have h_trans : ∀ a b : Fin 4, Equiv.swap a b ∈ S i := by
      intro a b
      refine ⟨Equiv.swap a b, ?_⟩
      have hsq : Equiv.swap a b * Equiv.swap a b = 1 := Equiv.swap_mul_self a b
      calc
        (Equiv.swap a b) ^ 3 = (Equiv.swap a b * Equiv.swap a b) * Equiv.swap a b := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]
        _ = Equiv.swap a b := by rw [hsq, one_mul]
    rw [eq_comm, eq_top_iff, ← Equiv.Perm.closure_isSwap]
    refine Subgroup.closure_mono ?_
    rintro τ ⟨a, b, _, rfl⟩
    exact h_trans a b
  have hn_pos : ∀ i, 0 < n i := fun _ ↦ by decide
  have hpow : ∀ i, ∀ g ∈ N i, g ^ n i ∈ S i := fun _ g _ ↦ ⟨g, rfl⟩
  have hfin : (t.evalSet S).Finite := Set.toFinite _
  obtain ⟨hfin_sub, hcard_sub⟩ :=
    theorem_ocw_concise_most_general_tree t hS hNS hn_pos hpow hfin le_rfl
  have hnt : Nontrivial ↥(t.evalSubgroup N) := by
    let g₁ : G := Equiv.swap 0 1
    let g₂ : G := Equiv.swap 1 2
    have hmem : ⁅g₁, g₂⁆ ∈ t.evalSubgroup N := by
      rw [OuterCommutatorTree.evalSubgroup_comm]
      exact Subgroup.commutator_mem_commutator
        (by rw [OuterCommutatorTree.evalSubgroup_leaf]; exact Subgroup.mem_top _)
        (by rw [OuterCommutatorTree.evalSubgroup_leaf]; exact Subgroup.mem_top _)
    have hne : ⁅g₁, g₂⁆ ≠ 1 := by decide
    refine ⟨⟨⟨1, one_mem _⟩, ⟨⁅g₁, g₂⁆, hmem⟩, fun h ↦ hne (congrArg Subtype.val h).symm⟩⟩
  exact ⟨hS, hNS, hn_pos, hpow, hnt, hfin_sub, hcard_sub⟩

end Papers.arxiv_2404_00023

end
