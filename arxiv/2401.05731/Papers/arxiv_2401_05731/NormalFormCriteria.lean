module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaohui Niu, Wenxi Li, Zhongzhi Wang, "On
   Grobner-Shirshov bases for Markov semirings", arXiv:2401.05731,
   https://arxiv.org/abs/2401.05731. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05731.IdempotentComplement

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Irreducible Normal-Form Criteria for Idempotent Complement and Markov Semirings

This module provides the shared normal-form characterization `mem_irr_iff_mem_normalFormSet`
and the Boolean-evaluation linear-independence criterion `linearIndependent_irr_of_evalBoolSetOn`
used in Sections 3 and 4 of Xiaohui Niu, Wenxi Li, and Zhongzhi Wang,
*On Gröbner-Shirshov bases for Markov semirings* (`arXiv:2401.05731`).

## Main definitions

- `normalFormSet`: the set `{1} ∪ {∑_{k ∈ B} yₖ | B ⊊ goodSet}` of canonical normal forms.

## Main results

- `mem_irr_iff_mem_normalFormSet`: exact characterization of `Irr(R)` for any forbidden atom
  set `badSet ⊂ Fin (2^n)`.
- `linearIndependent_irr_of_evalBoolSetOn`: `k`-linear independence of `Irr(R)` in
  `k Rig[X̃ ∪ Y | R]` from soundness of `evalBoolSetOn`.
-/

public section

namespace Papers.arxiv_2401_05731

universe v

variable {k : Type v}

/-- The canonical normal-form set `{1} ∪ {∑_{k ∈ B} yₖ | B ⊊ goodSet}` for any subset
`goodSet : Finset (Fin (2 ^ n))`. -/
noncomputable def normalFormSet (n : ℕ) (goodSet : Finset (Fin (2 ^ n))) :
    Set (MvPolynomial (GenXY n) ℕ) :=
  {1} ∪ { w | ∃ B : Finset (Fin (2 ^ n)), B ⊂ goodSet ∧
    w = ∑ k ∈ B, MvPolynomial.X (GenXY.atom k) }

theorem mem_normalFormSet_iff {n : ℕ} {goodSet : Finset (Fin (2 ^ n))}
    {w : MvPolynomial (GenXY n) ℕ} :
    w ∈ normalFormSet n goodSet ↔
      w = 1 ∨ ∃ B : Finset (Fin (2 ^ n)), B ⊂ goodSet ∧
        w = ∑ k ∈ B, MvPolynomial.X (GenXY.atom k) :=
  Iff.rfl

/-- Shared characterization of `Irr` for both Section 3 (`badSet = ∅`) and Section 4
(`badSet = Kₙ`): a monomial `w ∈ Rig[X̃ ∪ Y]` is irreducible with respect to the leading terms
`yₖ·yₖ`, `yₖ·yⱼ`, `xᵢ`, `xᵢᶜ`, `∑_{j ∉ badSet} yⱼ`, `1 ∘ yₖ`, `1 ∘ 1`, and `yₚ` (`p ∈ badSet`)
if and only if `w ∈ normalFormSet n (Finset.univ \ badSet)`. -/
theorem mem_irr_iff_mem_normalFormSet {n : ℕ} (badSet : Finset (Fin (2 ^ n)))
    (hgood : (Finset.univ \ badSet).Nonempty) (w : MvPolynomial (GenXY n) ℕ) :
    ( (∀ k : Fin (2 ^ n), ∀ a u,
        w ≠ MvPolynomial.monomial a 1 *
          (MvPolynomial.X (GenXY.atom k) * MvPolynomial.X (GenXY.atom k)) + u) ∧
      (∀ k j : Fin (2 ^ n), k ≠ j → ∀ a u,
        w ≠ MvPolynomial.monomial a 1 *
          (MvPolynomial.X (GenXY.atom k) * MvPolynomial.X (GenXY.atom j)) + u) ∧
      (∀ i : Fin n, ∀ a u, w ≠ MvPolynomial.monomial a 1 * MvPolynomial.X (GenXY.pos i) + u) ∧
      (∀ i : Fin n, ∀ a u, w ≠ MvPolynomial.monomial a 1 * MvPolynomial.X (GenXY.comp i) + u) ∧
      (∀ a u, w ≠ MvPolynomial.monomial a 1 *
        (∑ j ∈ Finset.univ \ badSet, MvPolynomial.X (GenXY.atom j)) + u) ∧
      (∀ k : Fin (2 ^ n), ∀ a u,
        w ≠ MvPolynomial.monomial a 1 * (1 + MvPolynomial.X (GenXY.atom k)) + u) ∧
      (∀ a u, w ≠ MvPolynomial.monomial a 1 * (1 + 1) + u) ∧
      (∀ p ∈ badSet, ∀ a u,
        w ≠ MvPolynomial.monomial a 1 * MvPolynomial.X (GenXY.atom p) + u) ) ↔
    w ∈ normalFormSet n (Finset.univ \ badSet) := by
  classical
  have hdiv_iff : ∀ v : MvPolynomial (GenXY n) ℕ,
      (∀ a u, w ≠ MvPolynomial.monomial a 1 * v + u) ↔
        ∀ a : GenXY n →₀ ℕ, ¬rigLe (MvPolynomial.monomial a 1 * v) w := fun v ↦ by
    constructor
    · intro h a hle
      obtain ⟨u, hu⟩ := rigLe_iff_exists.1 hle
      exact h a u hu.symm
    · intro h a u hu
      exact h a (rigLe_iff_exists.2 ⟨u, hu.symm⟩)
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    -- Step 1: every exponent `m ∈ w.support` has `w.coeff m = 1` (else `m` divisible by `1 + 1`).
    have hcoeff_le1 : ∀ m : GenXY n →₀ ℕ, w.coeff m ≤ 1 := by
      intro m
      by_contra hgt
      have hge2 : 2 ≤ w.coeff m := by omega
      have hle : rigLe (MvPolynomial.monomial m (1 : ℕ) * (1 + 1)) w := by
        rw [rigLe_iff_coeff_le]
        intro m'
        rw [mul_add, mul_one, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          MvPolynomial.coeff_monomial]
        split_ifs with h
        · subst h; omega
        · omega
      exact (hdiv_iff _).1 h7 m hle
    -- Step 2: no `m ∈ w.support` contains `pos i`, `comp i`, or `atom p` (`p ∈ badSet`).
    have hno_pos : ∀ m ∈ w.support, ∀ i : Fin n, m (GenXY.pos i) = 0 := by
      intro m hm i
      by_contra hne
      have hge1 : 1 ≤ m (GenXY.pos i) := Nat.pos_of_ne_zero hne
      set a := m - Finsupp.single (GenXY.pos i) 1
      have ha_eq : a + Finsupp.single (GenXY.pos i) 1 = m := by
        ext g
        simp only [a, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with h
        · subst h; omega
        · omega
      have hle : rigLe (MvPolynomial.monomial a (1 : ℕ) * MvPolynomial.X (GenXY.pos i)) w := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ha_eq, rigLe_iff_coeff_le]
        intro m'
        rw [MvPolynomial.coeff_monomial]
        split_ifs with h
        · subst h; exact Nat.pos_of_ne_zero (MvPolynomial.mem_support_iff.1 hm)
        · exact Nat.zero_le _
      exact (hdiv_iff _).1 (h3 i) a hle
    have hno_comp : ∀ m ∈ w.support, ∀ i : Fin n, m (GenXY.comp i) = 0 := by
      intro m hm i
      by_contra hne
      have hge1 : 1 ≤ m (GenXY.comp i) := Nat.pos_of_ne_zero hne
      set a := m - Finsupp.single (GenXY.comp i) 1
      have ha_eq : a + Finsupp.single (GenXY.comp i) 1 = m := by
        ext g
        simp only [a, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with h
        · subst h; omega
        · omega
      have hle : rigLe (MvPolynomial.monomial a (1 : ℕ) * MvPolynomial.X (GenXY.comp i)) w := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ha_eq, rigLe_iff_coeff_le]
        intro m'
        rw [MvPolynomial.coeff_monomial]
        split_ifs with h
        · subst h; exact Nat.pos_of_ne_zero (MvPolynomial.mem_support_iff.1 hm)
        · exact Nat.zero_le _
      exact (hdiv_iff _).1 (h4 i) a hle
    have hno_bad : ∀ m ∈ w.support, ∀ p ∈ badSet, m (GenXY.atom p) = 0 := by
      intro m hm p hp
      by_contra hne
      have hge1 : 1 ≤ m (GenXY.atom p) := Nat.pos_of_ne_zero hne
      set a := m - Finsupp.single (GenXY.atom p) 1
      have ha_eq : a + Finsupp.single (GenXY.atom p) 1 = m := by
        ext g
        simp only [a, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with h
        · subst h; omega
        · omega
      have hle : rigLe (MvPolynomial.monomial a (1 : ℕ) * MvPolynomial.X (GenXY.atom p)) w := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ha_eq, rigLe_iff_coeff_le]
        intro m'
        rw [MvPolynomial.coeff_monomial]
        split_ifs with h
        · subst h; exact Nat.pos_of_ne_zero (MvPolynomial.mem_support_iff.1 hm)
        · exact Nat.zero_le _
      exact (hdiv_iff _).1 (h8 p hp) a hle
    -- Step 3: every `m ∈ w.support` is either `0` or `single (atom k) 1` with `k ∉ badSet`.
    have hm_form : ∀ m ∈ w.support, m = 0 ∨ ∃ k ∉ badSet, m = Finsupp.single (GenXY.atom k) 1 := by
      intro m hm
      by_cases hm0 : m = 0
      · exact Or.inl hm0
      · right
        obtain ⟨g, hg⟩ : ∃ g, m g ≠ 0 := by
          by_contra hall; push Not at hall; exact hm0 (Finsupp.ext hall)
        cases g with
        | pos i => exact (hg (hno_pos m hm i)).elim
        | comp i => exact (hg (hno_comp m hm i)).elim
        | atom k =>
          have hk_good : k ∉ badSet := fun hk ↦ hg (hno_bad m hm k hk)
          have hmk1 : m (GenXY.atom k) = 1 := by
            by_contra hne1
            have hge2 : 2 ≤ m (GenXY.atom k) := by omega
            set a := m - (Finsupp.single (GenXY.atom k) 1 + Finsupp.single (GenXY.atom k) 1)
            have ha_eq : a + (Finsupp.single (GenXY.atom k) 1 + Finsupp.single (GenXY.atom k) 1) =
                m := by
              ext g
              simp only [a, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              split_ifs with h
              · subst h; omega
              · omega
            have hle : rigLe (MvPolynomial.monomial a (1 : ℕ) *
                (MvPolynomial.X (GenXY.atom k) * MvPolynomial.X (GenXY.atom k))) w := by
              rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
                MvPolynomial.monomial_mul_monomial,
                mul_one, mul_one, ha_eq, rigLe_iff_coeff_le]
              intro m'
              rw [MvPolynomial.coeff_monomial]
              split_ifs with h
              · subst h; exact Nat.pos_of_ne_zero (MvPolynomial.mem_support_iff.1 hm)
              · exact Nat.zero_le _
            exact (hdiv_iff _).1 (h1 k) a hle
          refine ⟨k, hk_good, ?_⟩
          ext g
          by_cases hgk : g = GenXY.atom k
          · subst hgk; simp [hmk1]
          · rw [Finsupp.single_eq_of_ne hgk]
            cases g with
            | pos i => exact hno_pos m hm i
            | comp i => exact hno_comp m hm i
            | atom j =>
              have hkj : k ≠ j := fun h ↦ hgk (by rw [h])
              by_contra hmj
              set a := m - (Finsupp.single (GenXY.atom k) 1 + Finsupp.single (GenXY.atom j) 1)
              have ha_eq : a + (Finsupp.single (GenXY.atom k) 1 + Finsupp.single (GenXY.atom j) 1) =
                  m := by
                ext g'
                simp only [a, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
                split_ifs with h1' h2' h3'
                · exact (hkj (GenXY.atom.inj (h1'.trans h2'.symm))).elim
                · subst h1'; omega
                · subst h3'; omega
                · omega
              have hle : rigLe (MvPolynomial.monomial a (1 : ℕ) *
                  (MvPolynomial.X (GenXY.atom k) * MvPolynomial.X (GenXY.atom j))) w := by
                rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
                  MvPolynomial.monomial_mul_monomial, mul_one, mul_one, ha_eq, rigLe_iff_coeff_le]
                intro m'
                rw [MvPolynomial.coeff_monomial]
                split_ifs with h
                · subst h; exact Nat.pos_of_ne_zero (MvPolynomial.mem_support_iff.1 hm)
                · exact Nat.zero_le _
              exact (hdiv_iff _).1 (h2 k j hkj) a hle
    -- Step 4: if `0 ∈ w.support`, then no `atom k` appears (by `r6: 1 + yₖ`), so `w = 1`.
    by_cases h0 : (0 : GenXY n →₀ ℕ) ∈ w.support
    · left
      change w = 1
      ext m
      by_cases hm0 : m = 0
      · subst hm0
        have hpos : 0 < w.coeff 0 := Nat.pos_of_ne_zero (MvPolynomial.mem_support_iff.1 h0)
        have hle := hcoeff_le1 0
        rw [MvPolynomial.one_def, MvPolynomial.coeff_monomial]
        simp only [↓reduceIte]
        omega
      · rw [MvPolynomial.one_def, MvPolynomial.coeff_monomial]
        simp only [Ne.symm hm0, ↓reduceIte]
        by_contra hwm
        have hm_supp : m ∈ w.support := MvPolynomial.mem_support_iff.2 hwm
        rcases hm_form m hm_supp with rfl | ⟨k, _, rfl⟩
        · exact hm0 rfl
        · have hle : rigLe (MvPolynomial.monomial (0 : GenXY n →₀ ℕ) (1 : ℕ) *
              (1 + MvPolynomial.X (GenXY.atom k))) w := by
            rw [MvPolynomial.monomial_zero', map_one, one_mul, rigLe_iff_coeff_le]
            intro m'
            rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.one_def,
              MvPolynomial.X, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
            have hne0k : (0 : GenXY n →₀ ℕ) ≠ Finsupp.single (GenXY.atom k) 1 :=
              (Finsupp.single_ne_zero.2 one_ne_zero).symm
            split_ifs with h1' h2' h3'
            · exact (hne0k (h1'.trans h2'.symm)).elim
            · subst h1'; exact Nat.pos_of_ne_zero (MvPolynomial.mem_support_iff.1 h0)
            · subst h3'; exact Nat.pos_of_ne_zero hwm
            · exact Nat.zero_le _
          exact (hdiv_iff _).1 (h6 k) 0 hle
    · -- Otherwise `w = ∑ k ∈ B, yₖ` with `B ⊂ Finset.univ \ badSet`.
      right
      let B : Finset (Fin (2 ^ n)) :=
        Finset.univ.filter fun k ↦ Finsupp.single (GenXY.atom k) 1 ∈ w.support
      have hB_sub : B ⊆ Finset.univ \ badSet := by
        intro k hk
        have hsupp : Finsupp.single (GenXY.atom k) 1 ∈ w.support := (Finset.mem_filter.1 hk).2
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ k, fun hbad ↦ ?_⟩
        have := hno_bad _ hsupp k hbad
        simp at this
      have hw_eq : w = ∑ k ∈ B, MvPolynomial.X (GenXY.atom k) := by
        ext m
        rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
        by_cases hm : m ∈ w.support
        · have hpos : 0 < w.coeff m := Nat.pos_of_ne_zero (MvPolynomial.mem_support_iff.1 hm)
          have hle := hcoeff_le1 m
          have hcm1 : w.coeff m = 1 := by omega
          rw [hcm1]
          rcases hm_form m hm with rfl | ⟨k, _, rfl⟩
          · exact (h0 hm).elim
          · have hkB : k ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ k, hm⟩
            rw [Finset.sum_eq_single k]
            · simp [MvPolynomial.X, MvPolynomial.coeff_monomial]
            · intro j _ hjk
              have hne : Finsupp.single (GenXY.atom j) 1 ≠ Finsupp.single (GenXY.atom k) 1 := by
                intro heq
                have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.atom j)) heq
                simp [Finsupp.single_eq_of_ne (fun h ↦ hjk (GenXY.atom.inj h))] at this
              simp [MvPolynomial.X, MvPolynomial.coeff_monomial, hne]
            · intro hnot; exact (hnot hkB).elim
        · rw [MvPolynomial.notMem_support_iff.1 hm]
          symm
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hne : Finsupp.single (GenXY.atom k) 1 ≠ m := fun heq ↦
            hm (heq ▸ (Finset.mem_filter.1 hk).2)
          simp [MvPolynomial.X, MvPolynomial.coeff_monomial, hne]
      have hB_ssub : B ⊂ Finset.univ \ badSet := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hB_sub, fun heq ↦ ?_⟩
        exact h5 0 0 (by rw [MvPolynomial.monomial_zero', map_one, one_mul, add_zero, ← heq, hw_eq])
      exact ⟨B, hB_ssub, hw_eq⟩
  · -- Converse: every `w ∈ normalFormSet n (Finset.univ \ badSet)` is irreducible.
    intro hw
    have hcoeff_form : ∀ m : GenXY n →₀ ℕ, w.coeff m ≤ 1 ∧
        (w.coeff m ≠ 0 → m = 0 ∨ ∃ k ∉ badSet, m = Finsupp.single (GenXY.atom k) 1) := by
      rcases hw with rfl | ⟨B, hB, rfl⟩
      · intro m
        rw [MvPolynomial.one_def, MvPolynomial.coeff_monomial]
        split_ifs with h
        · exact ⟨le_rfl, fun _ ↦ Or.inl h.symm⟩
        · exact ⟨Nat.zero_le _, fun h0 ↦ (h0 rfl).elim⟩
      · intro m
        rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
        by_cases hex : ∃ k ∈ B, Finsupp.single (GenXY.atom k) 1 = m
        · obtain ⟨k, hkB, rfl⟩ := hex
          have hsum1 : (∑ j ∈ B,
              (MvPolynomial.X (GenXY.atom j) : MvPolynomial (GenXY n) ℕ).coeff
                (Finsupp.single (GenXY.atom k) 1)) = 1 := by
            rw [Finset.sum_eq_single k]
            · simp [MvPolynomial.X, MvPolynomial.coeff_monomial]
            · intro j _ hjk
              have hne : Finsupp.single (GenXY.atom j) 1 ≠ Finsupp.single (GenXY.atom k) 1 := by
                intro heq
                have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.atom j)) heq
                simp [Finsupp.single_eq_of_ne (fun h ↦ hjk (GenXY.atom.inj h))] at this
              simp [MvPolynomial.X, MvPolynomial.coeff_monomial, hne]
            · intro hnot; exact (hnot hkB).elim
          rw [hsum1]
          have hk_good : k ∉ badSet := (Finset.mem_sdiff.1 (hB.1 hkB)).2
          exact ⟨le_rfl, fun _ ↦ Or.inr ⟨k, hk_good, rfl⟩⟩
        · have hsum0 : (∑ j ∈ B,
              (MvPolynomial.X (GenXY.atom j) : MvPolynomial (GenXY n) ℕ).coeff m) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hne : Finsupp.single (GenXY.atom j) 1 ≠ m := fun h ↦ hex ⟨j, hj, h⟩
            simp [MvPolynomial.X, MvPolynomial.coeff_monomial, hne]
          rw [hsum0]
          exact ⟨Nat.zero_le _, fun h0 ↦ (h0 rfl).elim⟩
    have hdeg_le1 : ∀ m, w.coeff m ≠ 0 → m.sum (fun _ c ↦ c) ≤ 1 := by
      intro m hm
      rcases (hcoeff_form m).2 hm with rfl | ⟨k, _, rfl⟩
      · simp
      · simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k a u heq
      set m := a + (Finsupp.single (GenXY.atom k) 1 + Finsupp.single (GenXY.atom k) 1)
      have hm : w.coeff m ≠ 0 := by
        rw [heq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one,
          MvPolynomial.coeff_monomial]
        simp only [m, ↓reduceIte]
        omega
      have hdeg := hdeg_le1 m hm
      have hge2 : 2 ≤ m.sum (fun _ c ↦ c) := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        simp
      omega
    · intro k j hkj a u heq
      set m := a + (Finsupp.single (GenXY.atom k) 1 + Finsupp.single (GenXY.atom j) 1)
      have hm : w.coeff m ≠ 0 := by
        rw [heq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one,
          MvPolynomial.coeff_monomial]
        simp only [m, ↓reduceIte]
        omega
      have hdeg := hdeg_le1 m hm
      have hge2 : 2 ≤ m.sum (fun _ c ↦ c) := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        simp
      omega
    · intro i a u heq
      set m := a + Finsupp.single (GenXY.pos i) 1
      have hm : w.coeff m ≠ 0 := by
        rw [heq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
        simp only [m, ↓reduceIte]; omega
      rcases (hcoeff_form m).2 hm with hm0 | ⟨k, _, hmk⟩
      · have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.pos i)) hm0
        simp [m] at this
      · have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.pos i)) hmk
        have hne : GenXY.pos i ≠ GenXY.atom k := by simp
        simp [m, Finsupp.single_eq_of_ne hne] at this
    · intro i a u heq
      set m := a + Finsupp.single (GenXY.comp i) 1
      have hm : w.coeff m ≠ 0 := by
        rw [heq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
        simp only [m, ↓reduceIte]; omega
      rcases (hcoeff_form m).2 hm with hm0 | ⟨k, _, hmk⟩
      · have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.comp i)) hm0
        simp [m] at this
      · have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.comp i)) hmk
        have hne : GenXY.comp i ≠ GenXY.atom k := by simp
        simp [m, Finsupp.single_eq_of_ne hne] at this
    · intro a u heq
      -- Every `j ∈ Finset.univ \ badSet` gives `a + single (atom j) 1 ∈ w.support`.
      have hmem : ∀ j ∈ Finset.univ \ badSet, w.coeff (a + Finsupp.single (GenXY.atom j) 1) ≠
        0 := by
        intro j hj
        rw [heq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finset.mul_sum,
          AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
        have hle : (MvPolynomial.monomial a (1 : ℕ) * MvPolynomial.X (GenXY.atom j)).coeff
            (a + Finsupp.single (GenXY.atom j) 1) ≤
            ∑ l ∈ Finset.univ \ badSet,
              (MvPolynomial.monomial a (1 : ℕ) * MvPolynomial.X (GenXY.atom l)).coeff
                (a + Finsupp.single (GenXY.atom j) 1) :=
          Finset.single_le_sum (f := fun l ↦
            (MvPolynomial.monomial a (1 : ℕ) * MvPolynomial.X (GenXY.atom l)).coeff
              (a + Finsupp.single (GenXY.atom j) 1)) (fun _ _ ↦ Nat.zero_le _) hj
        have h1 : (MvPolynomial.monomial a (1 : ℕ) * MvPolynomial.X (GenXY.atom j)).coeff
            (a + Finsupp.single (GenXY.atom j) 1) = 1 := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
            MvPolynomial.coeff_monomial]
          simp
        omega
      rcases hw with rfl | ⟨B, hB, rfl⟩
      · obtain ⟨j, hj_good⟩ := hgood
        have hnz := hmem j hj_good
        have hne : (0 : GenXY n →₀ ℕ) ≠ a + Finsupp.single (GenXY.atom j) 1 := by
          intro h0
          have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.atom j)) h0
          simp at this
        rw [MvPolynomial.one_def, MvPolynomial.coeff_monomial] at hnz
        simp [hne] at hnz
      · obtain ⟨j, hj_good, hj_notB⟩ : ∃ j ∈ Finset.univ \ badSet, j ∉ B := by
          by_contra hall
          push Not at hall
          exact hB.2 hall
        have hnz := hmem j hj_good
        have ha0 : a = 0 := by
          have hdeg := hdeg_le1 _ hnz
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at hdeg
          simp only [Finsupp.sum_single_index] at hdeg
          ext g
          have hg_le : a g ≤ a.sum (fun _ c ↦ c) := by
            by_cases hg : g ∈ a.support
            · exact Finset.single_le_sum (f := fun x ↦ a x) (fun _ _ ↦ Nat.zero_le _) hg
            · rw [Finsupp.notMem_support_iff.1 hg]; exact Nat.zero_le _
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          omega
        subst ha0
        rw [zero_add] at hnz
        rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply'] at hnz
        have hzero : (∑ l ∈ B, (MvPolynomial.X (GenXY.atom l) : MvPolynomial (GenXY n) ℕ).coeff
            (Finsupp.single (GenXY.atom j) 1)) = 0 := by
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          have hlj : l ≠ j := fun h ↦ hj_notB (h ▸ hl)
          have hne : Finsupp.single (GenXY.atom l) 1 ≠ Finsupp.single (GenXY.atom j) 1 := by
            intro h'
            have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.atom l)) h'
            simp [Finsupp.single_eq_of_ne (fun h ↦ hlj (GenXY.atom.inj h))] at this
          simp [MvPolynomial.X, MvPolynomial.coeff_monomial, hne]
        exact hnz hzero
    · intro k a u heq
      have h1 : w.coeff a ≠ 0 := by
        rw [heq, mul_add, mul_one, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, Finsupp.add_apply, MvPolynomial.coeff_monomial]
        simp only [↓reduceIte]; omega
      have h2 : w.coeff (a + Finsupp.single (GenXY.atom k) 1) ≠ 0 := by
        rw [heq, mul_add, mul_one, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, Finsupp.add_apply, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
          mul_one, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        simp only [↓reduceIte]; omega
      have ha0 : a = 0 := by
        have hdeg := hdeg_le1 _ h2
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at hdeg
        simp only [Finsupp.sum_single_index] at hdeg
        ext g
        have hg_le : a g ≤ a.sum (fun _ c ↦ c) := by
          by_cases hg : g ∈ a.support
          · exact Finset.single_le_sum (f := fun x ↦ a x) (fun _ _ ↦ Nat.zero_le _) hg
          · rw [Finsupp.notMem_support_iff.1 hg]; exact Nat.zero_le _
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      subst ha0
      rw [zero_add] at h2
      rcases hw with rfl | ⟨B, _, rfl⟩
      · have hne : (0 : GenXY n →₀ ℕ) ≠ Finsupp.single (GenXY.atom k) 1 :=
          (Finsupp.single_ne_zero.2 one_ne_zero).symm
        rw [MvPolynomial.one_def, MvPolynomial.coeff_monomial] at h2
        simp [hne] at h2
      · rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply'] at h1
        have hzero : (∑ l ∈ B, (MvPolynomial.X (GenXY.atom l) : MvPolynomial (GenXY n) ℕ).coeff 0) =
            0 := by
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          have hne : Finsupp.single (GenXY.atom l) 1 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
          simp [MvPolynomial.X, MvPolynomial.coeff_monomial, hne]
        exact h1 hzero
    · intro a u heq
      have hge2 : 2 ≤ w.coeff a := by
        rw [heq, mul_add, mul_one, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, Finsupp.add_apply, MvPolynomial.coeff_monomial]
        simp only [↓reduceIte]; omega
      have hle := (hcoeff_form a).1
      omega
    · intro p hp a u heq
      set m := a + Finsupp.single (GenXY.atom p) 1
      have hm : w.coeff m ≠ 0 := by
        rw [heq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
        simp only [m, ↓reduceIte]; omega
      rcases (hcoeff_form m).2 hm with hm0 | ⟨k, hk_good, hmk⟩
      · have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.atom p)) hm0
        simp [m] at this
      · have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.atom p)) hmk
        have hne : GenXY.atom p ≠ GenXY.atom k := fun h ↦ hk_good (GenXY.atom.inj h ▸ hp)
        simp [m, Finsupp.single_eq_of_ne hne] at this

/-- Shared linear-independence proof for `normalFormSet n (Finset.univ \ badSet)`: if a relation
set `R` respects `evalBoolSetOn {k | k ∉ badSet}` and `Irr ord R = normalFormSet n (univ \ badSet)`,
then `irrQuotVec k ord R` is `k`-linearly independent. -/
theorem linearIndependent_irr_of_evalBoolSetOn [CommRing k] {n : ℕ}
    (badSet : Finset (Fin (2 ^ n))) {R : Set (SemiringAlgebra k (GenXY n))}
    (hR_eval : ∀ r ∈ R,
      Finsupp.lmapDomain k k (evalBoolSetOn { x : Fin (2 ^ n) | x ∉ badSet }) r = 0)
    (hIrr : Irr (paperMonomialOrder n) R = normalFormSet n (Finset.univ \ badSet)) :
    LinearIndependent k (irrQuotVec k (paperMonomialOrder n) R) := by
  classical
  let S : Set (Fin (2 ^ n)) := { x | x ∉ badSet }
  let φ : MvPolynomial (GenXY n) ℕ →+* BoolSetSemiring S := evalBoolSetOn S
  let Φ : SemiringAlgebra k (GenXY n) →ₗ[k] (BoolSetSemiring S →₀ k) :=
    Finsupp.lmapDomain k k (φ : MvPolynomial (GenXY n) ℕ → BoolSetSemiring S)
  have hker : semiringIdeal R ≤ LinearMap.ker Φ := by
    rw [semiringIdeal_eq_span, Submodule.span_le]
    rintro _ ⟨r, hr, a, u, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    -- Show `Φ (circAdd (monomialMul a r) u) = mapDomain (fun b ↦ φ(mon a 1) * b + φ u) (Φ r) = 0`.
    have hcomp : ∀ g : SemiringAlgebra k (GenXY n),
        Φ (circAdd (monomialMul a g) u) =
          Finsupp.mapDomain (fun b : BoolSetSemiring S ↦ φ (MvPolynomial.monomial a 1) * b + φ u)
            (Φ g) := by
      intro g
      induction g using Finsupp.induction with
      | zero => simp
      | single_add w c g _ _ ih =>
        rw [monomialMul_add, circAdd_add, map_add, map_add, Finsupp.mapDomain_add, ih]
        congr 1
        simp only [Φ, monomialMul_single, circAdd_single, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single, map_add, map_mul]
    rw [hcomp r, hR_eval r hr, Finsupp.mapDomain_zero]
  let Ψ : SemiringAlgebraQuot k (GenXY n) R →ₗ[k] (BoolSetSemiring S →₀ k) :=
    Submodule.liftQ (semiringIdeal R) Φ hker
  have hinj_on : Set.InjOn φ (normalFormSet n (Finset.univ \ badSet)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rcases hw₁ with rfl | ⟨B₁, hB₁, rfl⟩ <;> rcases hw₂ with rfl | ⟨B₂, hB₂, rfl⟩
    · rfl
    · exfalso
      obtain ⟨j, hj_good, hj_notB⟩ : ∃ j ∈ Finset.univ \ badSet, j ∉ B₂ := by
        by_contra hall; push Not at hall; exact hB₂.2 hall
      have hjS : j ∈ S := (Finset.mem_sdiff.1 hj_good).2
      have hset := congrArg BoolSetSemiring.toSet heq
      rw [map_one, BoolSetSemiring.toSet_one, evalBoolSetOn_sum_atoms] at hset
      dsimp only at hset
      have hmem : (⟨j, hjS⟩ : S) ∈ ({ x : S | x.1 ∈ B₂ } : Set S) := by
        rw [← hset]; exact Set.mem_univ _
      exact hj_notB hmem
    · exfalso
      obtain ⟨j, hj_good, hj_notB⟩ : ∃ j ∈ Finset.univ \ badSet, j ∉ B₁ := by
        by_contra hall; push Not at hall; exact hB₁.2 hall
      have hjS : j ∈ S := (Finset.mem_sdiff.1 hj_good).2
      have hset := congrArg BoolSetSemiring.toSet heq
      rw [map_one, BoolSetSemiring.toSet_one, evalBoolSetOn_sum_atoms] at hset
      dsimp only at hset
      have hmem : (⟨j, hjS⟩ : S) ∈ ({ x : S | x.1 ∈ B₁ } : Set S) := by
        rw [hset]; exact Set.mem_univ _
      exact hj_notB hmem
    · have hB_eq : B₁ = B₂ := by
        ext j
        have hset := congrArg BoolSetSemiring.toSet heq
        rw [evalBoolSetOn_sum_atoms, evalBoolSetOn_sum_atoms] at hset
        by_cases hjS : j ∈ S
        · have := congrArg (fun T : Set S ↦ (⟨j, hjS⟩ : S) ∈ T) hset
          simpa using this
        · have hj1 : j ∉ B₁ := fun hj ↦ hjS (Finset.mem_sdiff.1 (hB₁.1 hj)).2
          have hj2 : j ∉ B₂ := fun hj ↦ hjS (Finset.mem_sdiff.1 (hB₂.1 hj)).2
          simp [hj1, hj2]
      rw [hB_eq]
  have hΨ_comp : Ψ ∘ irrQuotVec k (paperMonomialOrder n) R =
      fun w : Irr (paperMonomialOrder n) R ↦ Finsupp.single (φ w.1) (1 : k) := by
    ext w b
    simp [Ψ, Φ, irrQuotVec_apply]
  have hli_comp : LinearIndependent k (Ψ ∘ irrQuotVec k (paperMonomialOrder n) R) := by
    rw [hΨ_comp]
    have hbasis : LinearIndependent k (fun b : BoolSetSemiring S ↦ Finsupp.single b (1 : k)) := by
      rw [linearIndependent_iff]
      intro l hl
      ext b
      have hval := congrArg (fun g : BoolSetSemiring S →₀ k ↦ g b) hl
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply'] at hval
      by_cases hb : b ∈ l.support
      · rw [Finset.sum_eq_single b] at hval
        · simpa using hval
        · intro b' _ hne'
          simp [Finsupp.single_eq_of_ne (Ne.symm hne')]
        · intro hnot; exact (hnot hb).elim
      · exact Finsupp.notMem_support_iff.1 hb
    have hinj : Function.Injective (fun w : Irr (paperMonomialOrder n) R ↦ φ w.1) := by
      intro w₁ w₂ h
      exact Subtype.ext (hinj_on (hIrr ▸ w₁.2) (hIrr ▸ w₂.2) h)
    exact hbasis.comp _ hinj
  exact LinearIndependent.of_comp Ψ hli_comp

end Papers.arxiv_2401_05731
