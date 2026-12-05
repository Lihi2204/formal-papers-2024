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

public import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.Congruence.Hom
public import Papers.arxiv_2401_05731.NormalFormCriteria

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Congruence.Basic

/-!
# Gröbner-Shirshov Basis and Universal Property of `S_c[X]`

This module proves Theorem 3.1, Remark 3.1, Corollaries 3.1–3.2, and Remarks 3.4–3.5 of
Xiaohui Niu, Wenxi Li, and Zhongzhi Wang, *On Gröbner-Shirshov bases for Markov semirings*
(`arXiv:2401.05731`).

## Main results

- `theorem3_1_ideal_eq`, `theorem3_1_isGroebnerShirshovBasis`: Theorem 3.1.
- `remark3_1_ideal_eq`, `remark3_1_isReducedGroebnerShirshovBasis`: Remark 3.1.
- `corollary3_1_normalForm`, `corollary3_1_normalForm_bijective`: Corollary 3.1.
- `scSemiringEquivBoolSet`: canonical isomorphism `S_c[X] ≃+* BoolSetSemiring (Fin (2^n))`.
- `corollary3_2_existsUnique_complement`: Corollary 3.2.
- `remark3_4_scSemiring_isIdempotentComplement`, `remark3_5_eta_injective`,
  `remark3_5_universal`: Remarks 3.4–3.5.
- `section3_nonvacuity_witness`: concrete joint non-vacuity witness at `n = 2` over `ℚ`.
-/

public section

namespace Papers.arxiv_2401_05731

universe u v

variable {k : Type v}

theorem corollary3_1_normalForm [Field k] (n : ℕ) :
    Irr (paperMonomialOrder n) (r1Polys k n) = normalFormSet n Finset.univ := by
  have huniv : (Finset.univ \ (∅ : Finset (Fin (2 ^ n))) : Finset (Fin (2 ^ n))) = Finset.univ :=
    Finset.sdiff_empty
  have hgood : (Finset.univ \ (∅ : Finset (Fin (2 ^ n)))).Nonempty := by
    rw [huniv]; exact ⟨⟨0, Nat.two_pow_pos n⟩, Finset.mem_univ _⟩
  ext w
  rw [← huniv, ← mem_irr_iff_mem_normalFormSet (∅ : Finset (Fin (2 ^ n))) hgood w, mem_irr_iff]
  constructor
  · intro hw
    have hrule : ∀ {u v}, Rho2Rel n u v → ∀ a z, w ≠ MvPolynomial.monomial a 1 * u + z := by
      intro u v huv a z
      have hmem : Finsupp.single u (1 : k) - Finsupp.single v 1 ∈ r1Polys k n :=
        mem_r1Polys_iff.2 ⟨u, v, huv, rfl⟩
      have hlm := (paperMonomialOrder n).leadingMonomial_sub_single (k := k) (rho2Rel_lt huv)
      simpa [hlm] using hw _ hmem a z
    refine ⟨fun k ↦ hrule (Rho2Rel.r1_mul_self k),
      fun k j hkj ↦ hrule (Rho2Rel.r2_mul_ne k j hkj),
      fun i ↦ hrule (Rho2Rel.r4_pos i),
      fun i ↦ hrule (Rho2Rel.r5_comp i),
      by simpa [huniv] using hrule Rho2Rel.r6_sum_all,
      fun k ↦ hrule (Rho2Rel.r7_one_add_atom k),
      hrule Rho2Rel.r8_one_add_one,
      fun p hp ↦ (Finset.notMem_empty p hp).elim⟩
  · rintro ⟨h1, h2, h4, h5, h6, h7, h8, _⟩ r hr a z
    rcases mem_r1Polys_iff.1 hr with ⟨u, v, huv, rfl⟩
    rw [(paperMonomialOrder n).leadingMonomial_sub_single (rho2Rel_lt huv)]
    cases huv with
    | r1_mul_self k => exact h1 k a z
    | r2_mul_ne k j hkj => exact h2 k j hkj a z
    | r3_add_self k =>
      have hrew : MvPolynomial.monomial a 1 *
            (MvPolynomial.X (GenXY.atom k) + MvPolynomial.X (GenXY.atom k)) + z =
          MvPolynomial.monomial (a + Finsupp.single (GenXY.atom k) 1) 1 * (1 + 1) + z := by
        rw [mul_add, mul_add, mul_one, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hrew]
      exact h8 _ z
    | r4_pos i => exact h4 i a z
    | r5_comp i => exact h5 i a z
    | r6_sum_all => simpa [huniv] using h6 a z
    | r7_one_add_atom k => exact h7 k a z
    | r8_one_add_one => exact h8 a z

/-- `Irr(R₁^comp) = {1} ∪ {∑_{k ∈ B} yₖ | B ⊊ D}` (Remark 3.1). -/
theorem irr_r1CompPolys_eq [Field k] (n : ℕ) :
    Irr (paperMonomialOrder n) (r1CompPolys k n) = normalFormSet n Finset.univ := by
  have huniv : (Finset.univ \ (∅ : Finset (Fin (2 ^ n))) : Finset (Fin (2 ^ n))) = Finset.univ :=
    Finset.sdiff_empty
  have hgood : (Finset.univ \ (∅ : Finset (Fin (2 ^ n)))).Nonempty := by
    rw [huniv]; exact ⟨⟨0, Nat.two_pow_pos n⟩, Finset.mem_univ _⟩
  ext w
  rw [← huniv, ← mem_irr_iff_mem_normalFormSet (∅ : Finset (Fin (2 ^ n))) hgood w, mem_irr_iff]
  constructor
  · intro hw
    have hrule : ∀ {u v}, R1CompRel n u v → ∀ a z, w ≠ MvPolynomial.monomial a 1 * u + z := by
      intro u v huv a z
      have hmem : Finsupp.single u (1 : k) - Finsupp.single v 1 ∈ r1CompPolys k n :=
        mem_r1CompPolys_iff.2 ⟨u, v, huv, rfl⟩
      have hlm := (paperMonomialOrder n).leadingMonomial_sub_single (k := k) (r1CompRel_lt huv)
      simpa [hlm] using hw _ hmem a z
    refine ⟨fun k ↦ hrule (R1CompRel.r1_mul_self k),
      fun k j hkj ↦ hrule (R1CompRel.r2_mul_ne k j hkj),
      fun i ↦ hrule (R1CompRel.r3_pos i),
      fun i ↦ hrule (R1CompRel.r4_comp i),
      by simpa [huniv] using hrule R1CompRel.r5_sum_all,
      fun k ↦ hrule (R1CompRel.r6_one_add_atom k),
      hrule R1CompRel.r7_one_add_one,
      fun p hp ↦ (Finset.notMem_empty p hp).elim⟩
  · rintro ⟨h1, h2, h4, h5, h6, h7, h8, _⟩ r hr a z
    rcases mem_r1CompPolys_iff.1 hr with ⟨u, v, huv, rfl⟩
    rw [(paperMonomialOrder n).leadingMonomial_sub_single (r1CompRel_lt huv)]
    cases huv with
    | r1_mul_self k => exact h1 k a z
    | r2_mul_ne k j hkj => exact h2 k j hkj a z
    | r3_pos i => exact h4 i a z
    | r4_comp i => exact h5 i a z
    | r5_sum_all => simpa [huniv] using h6 a z
    | r6_one_add_atom k => exact h7 k a z
    | r7_one_add_one => exact h8 a z

/-- **Theorem 3.1 (part 1)**: For `n ≥ 1`, `k Rig[X̃ ∪ Y | ρ₁] = k Rig[X̃ ∪ Y | R₁]`
(their defining ideals in `k Rig[X̃ ∪ Y]` are equal). -/
theorem theorem3_1_ideal_eq [CommRing k] {n : ℕ} (hn : 0 < n) :
    semiringIdeal (relPolys k (Rho1Rel n)) = semiringIdeal (r1Polys k n) := by
  rw [r1Polys_eq]
  apply semiringIdeal_relPolys_eq_of_ringConGen_eq
  rw [← rho1Con_eq_ringConGen, ← rho2Con_eq_ringConGen]
  exact proposition3_1_rho1Con_eq_rho2Con hn

/-- **Theorem 3.1 (part 2)**: Under the monomial ordering `paperMonomialOrder n`, `R₁` is a
Gröbner-Shirshov basis in `k Rig[X̃ ∪ Y]`. -/
theorem theorem3_1_isGroebnerShirshovBasis [Field k] (n : ℕ) :
    IsGroebnerShirshovBasis (paperMonomialOrder n) (r1Polys k n) := by
  refine isGroebnerShirshovBasis_of_linearIndependent_irr (paperMonomialOrder n)
    (r1Polys_monic n) ?_
  refine linearIndependent_irr_of_evalBoolSetOn (∅ : Finset (Fin (2 ^ n))) ?_
    (by simpa using corollary3_1_normalForm (k := k) n)
  intro r hr
  rcases mem_r1Polys_iff.1 hr with ⟨u, v, huv, rfl⟩
  rw [map_sub]
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [evalBoolSetOn_respects_rho2Rel _ huv, sub_self]

/-- **Remark 3.1 (part 1)**: `R₁^comp` generates the exact same ideal in `k Rig[X̃ ∪ Y]` as `R₁`. -/
theorem remark3_1_ideal_eq [CommRing k] (n : ℕ) :
    semiringIdeal (r1CompPolys k n) = semiringIdeal (r1Polys k n) := by
  apply le_antisymm
  · rw [semiringIdeal_le_iff]
    intro r hr
    rcases mem_r1CompPolys_iff.1 hr with ⟨u, v, huv, rfl⟩
    refine mem_semiringIdeal_of_mem (mem_r1Polys_iff.2 ⟨u, v, ?_, rfl⟩)
    cases huv with
    | r1_mul_self k => exact Rho2Rel.r1_mul_self k
    | r2_mul_ne k j h => exact Rho2Rel.r2_mul_ne k j h
    | r3_pos i => exact Rho2Rel.r4_pos i
    | r4_comp i => exact Rho2Rel.r5_comp i
    | r5_sum_all => exact Rho2Rel.r6_sum_all
    | r6_one_add_atom k => exact Rho2Rel.r7_one_add_atom k
    | r7_one_add_one => exact Rho2Rel.r8_one_add_one
  · rw [semiringIdeal_le_iff]
    intro r hr
    rcases mem_r1Polys_iff.1 hr with ⟨u, v, huv, rfl⟩
    cases huv with
    | r1_mul_self k =>
      exact mem_semiringIdeal_of_mem (mem_r1CompPolys_iff.2 ⟨_, _, R1CompRel.r1_mul_self k, rfl⟩)
    | r2_mul_ne k j h =>
      exact mem_semiringIdeal_of_mem (mem_r1CompPolys_iff.2 ⟨_, _, R1CompRel.r2_mul_ne k j h, rfl⟩)
    | r3_add_self j =>
      have hgen := generator_mem_semiringIdeal (R := r1CompPolys k n)
        (mem_r1CompPolys_iff.2 ⟨1 + 1, 1, R1CompRel.r7_one_add_one, rfl⟩)
        (Finsupp.single (GenXY.atom j) 1) 0
      simpa [monomialMul_sub, circAdd_sub, mul_add, mul_one, MvPolynomial.X] using hgen
    | r4_pos i =>
      exact mem_semiringIdeal_of_mem (mem_r1CompPolys_iff.2 ⟨_, _, R1CompRel.r3_pos i, rfl⟩)
    | r5_comp i =>
      exact mem_semiringIdeal_of_mem (mem_r1CompPolys_iff.2 ⟨_, _, R1CompRel.r4_comp i, rfl⟩)
    | r6_sum_all =>
      exact mem_semiringIdeal_of_mem (mem_r1CompPolys_iff.2 ⟨_, _, R1CompRel.r5_sum_all, rfl⟩)
    | r7_one_add_atom k =>
      exact mem_semiringIdeal_of_mem
        (mem_r1CompPolys_iff.2 ⟨_, _, R1CompRel.r6_one_add_atom k, rfl⟩)
    | r8_one_add_one =>
      exact mem_semiringIdeal_of_mem (mem_r1CompPolys_iff.2 ⟨_, _, R1CompRel.r7_one_add_one, rfl⟩)

/-- **Remark 3.1 (part 2)**: For `n ≥ 1`, `R₁^comp` is the reduced Gröbner-Shirshov basis for
`Id(R₁)` in `k Rig[X̃ ∪ Y]`. -/
theorem remark3_1_isReducedGroebnerShirshovBasis [Field k] {n : ℕ} (hn : 0 < n) :
    IsReducedGroebnerShirshovBasis (paperMonomialOrder n) (r1CompPolys k n) := by
  classical
  have hGS : IsGroebnerShirshovBasis (paperMonomialOrder n) (r1CompPolys k n) := by
    refine isGroebnerShirshovBasis_of_linearIndependent_irr (paperMonomialOrder n)
      (r1CompPolys_monic n) ?_
    refine linearIndependent_irr_of_evalBoolSetOn (∅ : Finset (Fin (2 ^ n))) ?_
      (by simpa using irr_r1CompPolys_eq (k := k) n)
    intro r hr
    rcases mem_r1CompPolys_iff.1 hr with ⟨u, v, huv, rfl⟩
    rw [map_sub]
    simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    have h2 : Rho2Rel n u v := by
      cases huv with
      | r1_mul_self k => exact Rho2Rel.r1_mul_self k
      | r2_mul_ne k j h => exact Rho2Rel.r2_mul_ne k j h
      | r3_pos i => exact Rho2Rel.r4_pos i
      | r4_comp i => exact Rho2Rel.r5_comp i
      | r5_sum_all => exact Rho2Rel.r6_sum_all
      | r6_one_add_atom k => exact Rho2Rel.r7_one_add_atom k
      | r7_one_add_one => exact Rho2Rel.r8_one_add_one
    rw [evalBoolSetOn_respects_rho2Rel _ h2, sub_self]
  rw [isReducedGroebnerShirshovBasis_iff]
  refine ⟨hGS, ?_⟩
  -- For any `r = u - v ∈ R₁^comp`, `supp(r) = {u, v}`. Check `v ∈ Irr(R₁^comp)` and
  -- `u ∈ Irr(R₁^comp \ {r})`.
  have h2pow : 2 ≤ 2 ^ n := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have hrhs_irr : ∀ {u v : MvPolynomial (GenXY n) ℕ}, R1CompRel n u v →
      v ∈ Irr (paperMonomialOrder n) (r1CompPolys k n) := by
    intro u v huv
    rw [irr_r1CompPolys_eq, mem_normalFormSet_iff]
    cases huv with
    | r1_mul_self k =>
      right
      refine ⟨{k}, ?_, by simp⟩
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
      have hcard := congrArg Finset.card heq
      simp at hcard
      omega
    | r2_mul_ne _ _ _ =>
      right
      exact ⟨∅, Finset.empty_ssubset.2 ⟨⟨0, Nat.two_pow_pos n⟩, Finset.mem_univ _⟩, by simp⟩
    | r3_pos i =>
      right
      refine ⟨bitSetA n i, ?_, rfl⟩
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
      have h0 : (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) ∈ bitSetA n i := by
        rw [heq]; exact Finset.mem_univ _
      rw [mem_bitSetA_iff] at h0
      simp at h0
    | r4_comp i =>
      right
      refine ⟨bitSetAc n i, ?_, rfl⟩
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
      have h1 : (⟨2 ^ i.val, Nat.pow_lt_pow_right (by omega) i.isLt⟩ : Fin (2 ^ n)) ∈
          bitSetAc n i := by
        rw [heq]; exact Finset.mem_univ _
      rw [mem_bitSetAc_iff] at h1
      simp at h1
    | r5_sum_all => left; rfl
    | r6_one_add_atom _ => left; rfl
    | r7_one_add_one => left; rfl
  intro r hr w hw
  rw [mem_irr_iff]
  rintro s ⟨hs, hsne⟩ a z hdiv
  rcases mem_r1CompPolys_iff.1 hr with ⟨u, v, huv, rfl⟩
  rcases mem_r1CompPolys_iff.1 hs with ⟨u', v', huv', rfl⟩
  have hw_cases : w = u ∨ w = v := by
    rcases Finset.mem_union.1 (Finsupp.support_sub hw) with h1 | h2
    · exact Or.inl (by
        rw [Finsupp.mem_support_iff, Finsupp.single_apply] at h1
        by_contra hne; simp [Ne.symm hne] at h1)
    · exact Or.inr (by
        rw [Finsupp.mem_support_iff, Finsupp.single_apply] at h2
        by_contra hne; simp [Ne.symm hne] at h2)
  rw [(paperMonomialOrder n).leadingMonomial_sub_single (r1CompRel_lt huv')] at hdiv
  rcases hw_cases with rfl | rfl
  · -- `u = monomial a 1 * u' + z` with `r ≠ s`. Since `u` has minimal support among all leading
    -- terms, this forces `u = u'` and `v = v'`, contradicting `s ≠ r`.
    have hcoeff_sum_le : ∀ p : MvPolynomial (GenXY n) ℕ, p.coeff.sum (fun _ c ↦ c) =
        ∑ m ∈ p.support, p.coeff m := fun _ ↦ rfl
    -- Case-split on `u` (which is a single monomial or sum of distinct monomials).
    have hsum_deg : ∀ (p q : MvPolynomial (GenXY n) ℕ),
        (MvPolynomial.monomial a (1 : ℕ) * p + q).coeff.sum (fun _ c ↦ c) =
          p.coeff.sum (fun _ c ↦ c) + q.coeff.sum (fun _ c ↦ c) := by
      intro p q
      have hadd : (MvPolynomial.monomial a (1 : ℕ) * p + q).coeff =
          (MvPolynomial.monomial a (1 : ℕ) * p).coeff + q.coeff := AddMonoidAlgebra.coeff_add _ _
      rw [hadd, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      congr 1
      have hmul_c : (MvPolynomial.monomial a (1 : ℕ) * p).coeff = p.coeff.mapDomain (a + ·) := by
        ext m
        rw [coeff_monomial_one_mul_eq]
        by_cases hle : a ≤ m
        · have hm_eq : m = a + (m - a) := (add_tsub_cancel_of_le hle).symm
          conv_rhs => rw [hm_eq]
          rw [Finsupp.mapDomain_apply_of_injective (add_right_injective a)]
          simp [hle]
        · simp only [hle, ↓reduceIte]
          symm
          refine Finsupp.mapDomain_of_notMem_range _ m ?_
          rintro ⟨x, rfl⟩
          exact hle le_self_add
      rw [hmul_c, Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    have hcard_u' : 1 ≤ u'.coeff.sum (fun _ c ↦ c) := by
      have hu'_ne : u' ≠ 0 := by
        intro h0
        have := r1CompRel_lt huv'
        rw [h0] at this
        by_cases hv0 : v' = 0
        · rw [hv0] at this; exact (paperMonomialOrder n).irrefl 0 this
        · exact (paperMonomialOrder n).asymm ((paperMonomialOrder n).zero_lt_of_ne_zero hv0) this
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.2 hu'_ne
      have hpos : 0 < u'.coeff m := Nat.pos_of_ne_zero (MvPolynomial.mem_support_iff.1 hm)
      have hle : u'.coeff m ≤ u'.coeff.sum (fun _ c ↦ c) :=
        Finset.single_le_sum (f := fun x ↦ u'.coeff x) (fun _ _ ↦ Nat.zero_le _) hm
      omega
    -- Every leading term `u'` has a specific monomial count `∑ coeff`:
    -- `1` for `r1, r2, r3, r4`, `2` for `r6, r7`, and `2^n ≥ 2` for `r5`.
    have hcnt_single : ∀ g : GenXY n,
        (MvPolynomial.X g : MvPolynomial (GenXY n) ℕ).coeff.sum (fun _ c ↦ c) = 1 := fun g ↦ by
      rw [MvPolynomial.X, ← MvPolynomial.single_eq_monomial, AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index rfl]
    have hcnt_mul : ∀ g₁ g₂ : GenXY n,
        (MvPolynomial.X g₁ * MvPolynomial.X g₂ : MvPolynomial (GenXY n) ℕ).coeff.sum
          (fun _ c ↦ c) = 1 := fun g₁ g₂ ↦ by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
        ← MvPolynomial.single_eq_monomial, AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index rfl]
    have hcnt_add_atoms : ∀ S : Finset (Fin (2 ^ n)),
        (∑ j ∈ S, MvPolynomial.X (GenXY.atom j) : MvPolynomial (GenXY n) ℕ).coeff.sum
          (fun _ c ↦ c) = S.card := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert j S hj ih =>
        rw [Finset.sum_insert hj, AddMonoidAlgebra.coeff_add,
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hcnt_single, ih,
          Finset.card_insert_of_notMem hj]
        omega
    have hcnt_one : (1 : MvPolynomial (GenXY n) ℕ).coeff.sum (fun _ c ↦ c) = 1 := by
      rw [MvPolynomial.one_def, ← MvPolynomial.single_eq_monomial, AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index rfl]
    have hcnt_ge2 : ∀ {p q : MvPolynomial (GenXY n) ℕ}, R1CompRel n p q →
        (p.coeff.sum (fun _ c ↦ c) = 1 →
          (∃ k, p = MvPolynomial.X (GenXY.atom k) * MvPolynomial.X (GenXY.atom k)) ∨
          (∃ k j, k ≠ j ∧ p = MvPolynomial.X (GenXY.atom k) * MvPolynomial.X (GenXY.atom j)) ∨
          (∃ i, p = MvPolynomial.X (GenXY.pos i)) ∨
          (∃ i, p = MvPolynomial.X (GenXY.comp i))) := by
      intro p q hpq hp1
      cases hpq with
      | r1_mul_self k => exact Or.inl ⟨k, rfl⟩
      | r2_mul_ne k j h => exact Or.inr (Or.inl ⟨k, j, h, rfl⟩)
      | r3_pos i => exact Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))
      | r4_comp i => exact Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))
      | r5_sum_all =>
        rw [hcnt_add_atoms, Finset.card_univ, Fintype.card_fin] at hp1
        omega
      | r6_one_add_atom k =>
        rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          hcnt_one, hcnt_single] at hp1
        omega
      | r7_one_add_one =>
        rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          hcnt_one] at hp1
        omega
    -- Helper: if `w` is a single monomial `monomial m 1`, then `z = 0` and `u'` is a single
    -- monomial `monomial m' 1` with `a + m' = m`.
    have hsingle_div : ∀ m : GenXY n →₀ ℕ, w = MvPolynomial.monomial m 1 →
        u'.coeff.sum (fun _ c ↦ c) = 1 ∧ z = 0 := by
      intro m hm
      have hw1 : w.coeff.sum (fun _ c ↦ c) = 1 := by
        rw [hm, ← MvPolynomial.single_eq_monomial, AddMonoidAlgebra.coeff_single,
          Finsupp.sum_single_index rfl]
      have htot := congrArg (fun p : MvPolynomial (GenXY n) ℕ ↦ p.coeff.sum (fun _ c ↦ c)) hdiv
      rw [hw1, hsum_deg] at htot
      have hz0 : z.coeff.sum (fun _ c ↦ c) = 0 := by omega
      have hz_eq : z = 0 := by
        ext t
        by_contra hzt
        have hpos : 0 < z.coeff t := Nat.pos_of_ne_zero hzt
        have hle : z.coeff t ≤ z.coeff.sum (fun _ c ↦ c) :=
          Finset.single_le_sum (f := fun x ↦ z.coeff x) (fun _ _ ↦ Nat.zero_le _)
            (MvPolynomial.mem_support_iff.2 hzt)
        omega
      exact ⟨by omega, hz_eq⟩
    cases huv with
    | r1_mul_self k =>
      have hm : MvPolynomial.X (GenXY.atom k) * MvPolynomial.X (GenXY.atom k) =
          MvPolynomial.monomial (Finsupp.single (GenXY.atom k) 2) 1 := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add]
      obtain ⟨hu'1, hz0⟩ := hsingle_div _ hm
      subst hz0
      rw [add_zero] at hdiv
      cases huv' with
      | r1_mul_self k' =>
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one] at hdiv
        have hexp := MvPolynomial.monomial_left_injective (by decide : (1 : ℕ) ≠ 0) hdiv
        have hk_eq : k' = k := by
          by_contra hne
          have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.atom k')) hexp
          simp [Finsupp.single_eq_of_ne (fun h ↦ hne (GenXY.atom.inj h))] at this
        subst hk_eq; exact hsne rfl
      | r2_mul_ne k' j' hkj' =>
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one] at hdiv
        have hexp := MvPolynomial.monomial_left_injective (by decide : (1 : ℕ) ≠ 0) hdiv
        have h1 : k' = k := by
          by_contra hne
          have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.atom k')) hexp
          simp [Finsupp.single_eq_of_ne (fun h ↦ hne (GenXY.atom.inj h))] at this
          omega
        have h2 : j' = k := by
          by_contra hne
          have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.atom j')) hexp
          simp [Finsupp.single_eq_of_ne (fun h ↦ hne (GenXY.atom.inj h))] at this
        exact hkj' (h1.trans h2.symm)
      | r3_pos i' =>
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one] at hdiv
        have hexp := MvPolynomial.monomial_left_injective (by decide : (1 : ℕ) ≠ 0) hdiv
        have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.pos i')) hexp
        have hne : GenXY.pos i' ≠ GenXY.atom k := by simp
        simp [Finsupp.single_eq_of_ne hne] at this
      | r4_comp i' =>
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one] at hdiv
        have hexp := MvPolynomial.monomial_left_injective (by decide : (1 : ℕ) ≠ 0) hdiv
        have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.comp i')) hexp
        have hne : GenXY.comp i' ≠ GenXY.atom k := by simp
        simp [Finsupp.single_eq_of_ne hne] at this
      | r5_sum_all =>
        rw [hcnt_add_atoms, Finset.card_univ, Fintype.card_fin] at hu'1; omega
      | r6_one_add_atom _ =>
        rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          hcnt_one, hcnt_single] at hu'1; omega
      | r7_one_add_one =>
        rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          hcnt_one] at hu'1; omega
    | r2_mul_ne k j hkj =>
      have hm : MvPolynomial.X (GenXY.atom k) * MvPolynomial.X (GenXY.atom j) =
          MvPolynomial.monomial (Finsupp.single (GenXY.atom k) 1 + Finsupp.single (GenXY.atom j) 1)
            1 := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      obtain ⟨hu'1, hz0⟩ := hsingle_div _ hm
      subst hz0
      rw [add_zero] at hdiv
      cases huv' with
      | r1_mul_self k' =>
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one] at hdiv
        have hexp := MvPolynomial.monomial_left_injective (by decide : (1 : ℕ) ≠ 0) hdiv
        have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.atom k')) hexp
        by_cases h1 : k' = k
        · subst h1
          have hne : GenXY.atom k' ≠ GenXY.atom j := fun h ↦ hkj (GenXY.atom.inj h)
          simp [Finsupp.single_eq_of_ne hne] at this
        · by_cases h2 : k' = j
          · subst h2
            have hne : GenXY.atom k' ≠ GenXY.atom k := fun h ↦ hkj (GenXY.atom.inj h).symm
            simp [Finsupp.single_eq_of_ne hne] at this
          · simp [Finsupp.single_eq_of_ne (fun h ↦ h1 (GenXY.atom.inj h)),
              Finsupp.single_eq_of_ne (fun h ↦ h2 (GenXY.atom.inj h))] at this
      | r2_mul_ne k' j' hkj' =>
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one] at hdiv
        have hexp := MvPolynomial.monomial_left_injective (by decide : (1 : ℕ) ≠ 0) hdiv
        have hmem_k' : k' = k ∨ k' = j := by
          by_contra hne
          push Not at hne
          have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.atom k')) hexp
          simp [Finsupp.single_eq_of_ne (fun h ↦ hne.1 (GenXY.atom.inj h)),
            Finsupp.single_eq_of_ne (fun h ↦ hne.2 (GenXY.atom.inj h))] at this
          omega
        have hmem_j' : j' = k ∨ j' = j := by
          by_contra hne
          push Not at hne
          have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.atom j')) hexp
          simp [Finsupp.single_eq_of_ne (fun h ↦ hne.1 (GenXY.atom.inj h)),
            Finsupp.single_eq_of_ne (fun h ↦ hne.2 (GenXY.atom.inj h))] at this
        rcases hmem_k' with rfl | rfl <;> rcases hmem_j' with rfl | rfl
        · exact hkj' rfl
        · exact hsne rfl
        · exact hsne (by rw [mul_comm]; rfl)
        · exact hkj' rfl
      | r3_pos i' =>
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one] at hdiv
        have hexp := MvPolynomial.monomial_left_injective (by decide : (1 : ℕ) ≠ 0) hdiv
        have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.pos i')) hexp
        have h1 : GenXY.pos i' ≠ GenXY.atom k := by simp
        have h2 : GenXY.pos i' ≠ GenXY.atom j := by simp
        simp [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2] at this
      | r4_comp i' =>
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one] at hdiv
        have hexp := MvPolynomial.monomial_left_injective (by decide : (1 : ℕ) ≠ 0) hdiv
        have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.comp i')) hexp
        have h1 : GenXY.comp i' ≠ GenXY.atom k := by simp
        have h2 : GenXY.comp i' ≠ GenXY.atom j := by simp
        simp [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2] at this
      | r5_sum_all =>
        rw [hcnt_add_atoms, Finset.card_univ, Fintype.card_fin] at hu'1; omega
      | r6_one_add_atom _ =>
        rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          hcnt_one, hcnt_single] at hu'1; omega
      | r7_one_add_one =>
        rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          hcnt_one] at hu'1; omega
    | r3_pos i =>
      obtain ⟨hu'1, hz0⟩ := hsingle_div (Finsupp.single (GenXY.pos i) 1) rfl
      subst hz0; rw [add_zero] at hdiv
      cases huv' with
      | r1_mul_self k' =>
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one, mul_one] at hdiv
        have hexp := MvPolynomial.monomial_left_injective (by decide : (1 : ℕ) ≠ 0) hdiv
        have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.atom k')) hexp
        have hne : GenXY.atom k' ≠ GenXY.pos i := by simp
        simp [Finsupp.single_eq_of_ne hne] at this
      | r2_mul_ne k' _ _ =>
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one, mul_one] at hdiv
        have hexp := MvPolynomial.monomial_left_injective (by decide : (1 : ℕ) ≠ 0) hdiv
        have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.atom k')) hexp
        have hne : GenXY.atom k' ≠ GenXY.pos i := by simp
        simp [Finsupp.single_eq_of_ne hne] at this
        omega
      | r3_pos i' =>
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one] at hdiv
        have hexp := MvPolynomial.monomial_left_injective (by decide : (1 : ℕ) ≠ 0) hdiv
        have hi_eq : i' = i := by
          by_contra hne
          have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.pos i')) hexp
          simp [Finsupp.single_eq_of_ne (fun h ↦ hne (GenXY.pos.inj h))] at this
        subst hi_eq; exact hsne rfl
      | r4_comp i' =>
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one] at hdiv
        have hexp := MvPolynomial.monomial_left_injective (by decide : (1 : ℕ) ≠ 0) hdiv
        have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.comp i')) hexp
        have hne : GenXY.comp i' ≠ GenXY.pos i := by simp
        simp [Finsupp.single_eq_of_ne hne] at this
      | r5_sum_all =>
        rw [hcnt_add_atoms, Finset.card_univ, Fintype.card_fin] at hu'1; omega
      | r6_one_add_atom _ =>
        rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          hcnt_one, hcnt_single] at hu'1; omega
      | r7_one_add_one =>
        rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          hcnt_one] at hu'1; omega
    | r4_comp i =>
      obtain ⟨hu'1, hz0⟩ := hsingle_div (Finsupp.single (GenXY.comp i) 1) rfl
      subst hz0; rw [add_zero] at hdiv
      cases huv' with
      | r1_mul_self k' =>
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one, mul_one] at hdiv
        have hexp := MvPolynomial.monomial_left_injective (by decide : (1 : ℕ) ≠ 0) hdiv
        have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.atom k')) hexp
        have hne : GenXY.atom k' ≠ GenXY.comp i := by simp
        simp [Finsupp.single_eq_of_ne hne] at this
      | r2_mul_ne k' _ _ =>
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one, mul_one] at hdiv
        have hexp := MvPolynomial.monomial_left_injective (by decide : (1 : ℕ) ≠ 0) hdiv
        have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.atom k')) hexp
        have hne : GenXY.atom k' ≠ GenXY.comp i := by simp
        simp [Finsupp.single_eq_of_ne hne] at this
        omega
      | r3_pos i' =>
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one] at hdiv
        have hexp := MvPolynomial.monomial_left_injective (by decide : (1 : ℕ) ≠ 0) hdiv
        have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.pos i')) hexp
        have hne : GenXY.pos i' ≠ GenXY.comp i := by simp
        simp [Finsupp.single_eq_of_ne hne] at this
      | r4_comp i' =>
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one] at hdiv
        have hexp := MvPolynomial.monomial_left_injective (by decide : (1 : ℕ) ≠ 0) hdiv
        have hi_eq : i' = i := by
          by_contra hne
          have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.comp i')) hexp
          simp [Finsupp.single_eq_of_ne (fun h ↦ hne (GenXY.comp.inj h))] at this
        subst hi_eq; exact hsne rfl
      | r5_sum_all =>
        rw [hcnt_add_atoms, Finset.card_univ, Fintype.card_fin] at hu'1; omega
      | r6_one_add_atom _ =>
        rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          hcnt_one, hcnt_single] at hu'1; omega
      | r7_one_add_one =>
        rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          hcnt_one] at hu'1; omega
    | r5_sum_all =>
      -- `∑ j, y_j` is only divisible by `r5_sum_all` itself (every monomial is a distinct `y_j`).
      have hall_form : ∀ m : GenXY n →₀ ℕ,
          (∑ j : Fin (2 ^ n), MvPolynomial.X (GenXY.atom j) : MvPolynomial (GenXY n) ℕ).coeff m ≤
            1 ∧
          ((∑ j : Fin (2 ^ n), MvPolynomial.X (GenXY.atom j) : MvPolynomial (GenXY n) ℕ).coeff m ≠
            0 → ∃ k, m = Finsupp.single (GenXY.atom k) 1) := by
        intro m
        rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
        by_cases hex : ∃ k : Fin (2 ^ n), Finsupp.single (GenXY.atom k) 1 = m
        · obtain ⟨k, rfl⟩ := hex
          have h1 : (∑ j : Fin (2 ^ n), (MvPolynomial.X (GenXY.atom j) :
              MvPolynomial (GenXY n) ℕ).coeff (Finsupp.single (GenXY.atom k) 1)) = 1 := by
            rw [Finset.sum_eq_single k]
            · simp [MvPolynomial.X, MvPolynomial.coeff_monomial]
            · intro j _ hjk
              have hne : Finsupp.single (GenXY.atom j) 1 ≠ Finsupp.single (GenXY.atom k) 1 := by
                intro h'
                have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.atom j)) h'
                simp [Finsupp.single_eq_of_ne (fun h ↦ hjk (GenXY.atom.inj h))] at this
              simp [MvPolynomial.X, MvPolynomial.coeff_monomial, hne]
            · intro hnot; exact (hnot (Finset.mem_univ k)).elim
          rw [h1]; exact ⟨le_rfl, fun _ ↦ ⟨k, rfl⟩⟩
        · have h0 : (∑ j : Fin (2 ^ n), (MvPolynomial.X (GenXY.atom j) :
              MvPolynomial (GenXY n) ℕ).coeff m) = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hne : Finsupp.single (GenXY.atom j) 1 ≠ m := fun h ↦ hex ⟨j, h⟩
            simp [MvPolynomial.X, MvPolynomial.coeff_monomial, hne]
          rw [h0]; exact ⟨Nat.zero_le _, fun h ↦ (h rfl).elim⟩
      have hdeg1 : ∀ m,
          (∑ j : Fin (2 ^ n), MvPolynomial.X (GenXY.atom j) : MvPolynomial (GenXY n) ℕ).coeff m ≠
            0 → m.sum (fun _ c ↦ c) = 1 := by
        intro m hm
        obtain ⟨k, rfl⟩ := (hall_form m).2 hm
        simp
      cases huv' with
      | r1_mul_self k' =>
        set m := a + (Finsupp.single (GenXY.atom k') 1 + Finsupp.single (GenXY.atom k') 1)
        have hm : (∑ j : Fin (2 ^ n), MvPolynomial.X (GenXY.atom j) :
            MvPolynomial (GenXY n) ℕ).coeff m ≠ 0 := by
          rw [hdiv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
            mul_one, mul_one, MvPolynomial.coeff_monomial]
          simp only [m, ↓reduceIte]; omega
        have h1 := hdeg1 m hm
        have hge2 : 2 ≤ m.sum (fun _ c ↦ c) := by
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; simp
        omega
      | r2_mul_ne k' j' _ =>
        set m := a + (Finsupp.single (GenXY.atom k') 1 + Finsupp.single (GenXY.atom j') 1)
        have hm : (∑ j : Fin (2 ^ n), MvPolynomial.X (GenXY.atom j) :
            MvPolynomial (GenXY n) ℕ).coeff m ≠ 0 := by
          rw [hdiv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.X, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
            mul_one, mul_one, MvPolynomial.coeff_monomial]
          simp only [m, ↓reduceIte]; omega
        have h1 := hdeg1 m hm
        have hge2 : 2 ≤ m.sum (fun _ c ↦ c) := by
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; simp
        omega
      | r3_pos i' =>
        set m := a + Finsupp.single (GenXY.pos i') 1
        have hm : (∑ j : Fin (2 ^ n), MvPolynomial.X (GenXY.atom j) :
            MvPolynomial (GenXY n) ℕ).coeff m ≠ 0 := by
          rw [hdiv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          simp only [m, ↓reduceIte]; omega
        obtain ⟨k, hmk⟩ := (hall_form m).2 hm
        have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.pos i')) hmk
        have hne : GenXY.pos i' ≠ GenXY.atom k := by simp
        simp [m, Finsupp.single_eq_of_ne hne] at this
      | r4_comp i' =>
        set m := a + Finsupp.single (GenXY.comp i') 1
        have hm : (∑ j : Fin (2 ^ n), MvPolynomial.X (GenXY.atom j) :
            MvPolynomial (GenXY n) ℕ).coeff m ≠ 0 := by
          rw [hdiv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          simp only [m, ↓reduceIte]; omega
        obtain ⟨k, hmk⟩ := (hall_form m).2 hm
        have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.comp i')) hmk
        have hne : GenXY.comp i' ≠ GenXY.atom k := by simp
        simp [m, Finsupp.single_eq_of_ne hne] at this
      | r5_sum_all => exact hsne rfl
      | r6_one_add_atom k' =>
        have h1 : (∑ j : Fin (2 ^ n), MvPolynomial.X (GenXY.atom j) :
            MvPolynomial (GenXY n) ℕ).coeff a ≠ 0 := by
          rw [hdiv, mul_add, mul_one, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply, Finsupp.add_apply, MvPolynomial.coeff_monomial]
          simp only [↓reduceIte]; omega
        have h2 : (∑ j : Fin (2 ^ n), MvPolynomial.X (GenXY.atom j) :
            MvPolynomial (GenXY n) ℕ).coeff (a + Finsupp.single (GenXY.atom k') 1) ≠ 0 := by
          rw [hdiv, mul_add, mul_one, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply, Finsupp.add_apply, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, mul_one,
            MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
          simp only [↓reduceIte]; omega
        have hd1 := hdeg1 a h1
        have hd2 := hdeg1 _ h2
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at hd2
        simp only [Finsupp.sum_single_index] at hd2
        omega
      | r7_one_add_one =>
        have hge2 : 2 ≤ (∑ j : Fin (2 ^ n), MvPolynomial.X (GenXY.atom j) :
            MvPolynomial (GenXY n) ℕ).coeff a := by
          rw [hdiv, mul_add, mul_one, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply, Finsupp.add_apply, MvPolynomial.coeff_monomial]
          simp only [↓reduceIte]; omega
        have hle := (hall_form a).1
        omega
    | r6_one_add_atom k =>
      have h1k_form : ∀ m : GenXY n →₀ ℕ,
          (1 + MvPolynomial.X (GenXY.atom k) : MvPolynomial (GenXY n) ℕ).coeff m ≤ 1 ∧
          ((1 + MvPolynomial.X (GenXY.atom k) : MvPolynomial (GenXY n) ℕ).coeff m ≠ 0 →
            m = 0 ∨ m = Finsupp.single (GenXY.atom k) 1) := by
        intro m
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.one_def, MvPolynomial.X,
          MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        have hne : (0 : GenXY n →₀ ℕ) ≠ Finsupp.single (GenXY.atom k) 1 :=
          (Finsupp.single_ne_zero.2 one_ne_zero).symm
        split_ifs with h1 h2 h3
        · exact (hne (h1.trans h2.symm)).elim
        · exact ⟨le_rfl, fun _ ↦ Or.inl h1.symm⟩
        · exact ⟨le_rfl, fun _ ↦ Or.inr h3.symm⟩
        · exact ⟨Nat.zero_le _, fun h ↦ (h rfl).elim⟩
      have hdeg_le1 : ∀ m,
          (1 + MvPolynomial.X (GenXY.atom k) : MvPolynomial (GenXY n) ℕ).coeff m ≠ 0 →
            m.sum (fun _ c ↦ c) ≤ 1 := fun m hm ↦ by
        rcases (h1k_form m).2 hm with rfl | rfl <;> simp
      cases huv' with
      | r1_mul_self k' =>
        set m := a + (Finsupp.single (GenXY.atom k') 1 + Finsupp.single (GenXY.atom k') 1)
        have hm : (1 + MvPolynomial.X (GenXY.atom k) : MvPolynomial (GenXY n) ℕ).coeff m ≠ 0 := by
          rw [hdiv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
            mul_one, mul_one, MvPolynomial.coeff_monomial]
          simp only [m, ↓reduceIte]; omega
        have hd := hdeg_le1 m hm
        have hge2 : 2 ≤ m.sum (fun _ c ↦ c) := by
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; simp
        omega
      | r2_mul_ne k' j' _ =>
        set m := a + (Finsupp.single (GenXY.atom k') 1 + Finsupp.single (GenXY.atom j') 1)
        have hm : (1 + MvPolynomial.X (GenXY.atom k) : MvPolynomial (GenXY n) ℕ).coeff m ≠ 0 := by
          rw [hdiv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.X, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
            mul_one, mul_one, MvPolynomial.coeff_monomial]
          simp only [m, ↓reduceIte]; omega
        have hd := hdeg_le1 m hm
        have hge2 : 2 ≤ m.sum (fun _ c ↦ c) := by
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; simp
        omega
      | r3_pos i' =>
        set m := a + Finsupp.single (GenXY.pos i') 1
        have hm : (1 + MvPolynomial.X (GenXY.atom k) : MvPolynomial (GenXY n) ℕ).coeff m ≠ 0 := by
          rw [hdiv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          simp only [m, ↓reduceIte]; omega
        rcases (h1k_form m).2 hm with h0 | hmk
        · have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.pos i')) h0; simp [m] at this
        · have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.pos i')) hmk
          have hne : GenXY.pos i' ≠ GenXY.atom k := by simp
          simp [m, Finsupp.single_eq_of_ne hne] at this
      | r4_comp i' =>
        set m := a + Finsupp.single (GenXY.comp i') 1
        have hm : (1 + MvPolynomial.X (GenXY.atom k) : MvPolynomial (GenXY n) ℕ).coeff m ≠ 0 := by
          rw [hdiv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          simp only [m, ↓reduceIte]; omega
        rcases (h1k_form m).2 hm with h0 | hmk
        · have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.comp i')) h0; simp [m] at this
        · have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.comp i')) hmk
          have hne : GenXY.comp i' ≠ GenXY.atom k := by simp
          simp [m, Finsupp.single_eq_of_ne hne] at this
      | r5_sum_all =>
        -- Pick `j ≠ k` (possible since `2^n ≥ 2`).
        have hex : ∃ j : Fin (2 ^ n), j ≠ k := by
          by_cases hk0 : k.val = 0
          · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
            have hval : (1 : ℕ) = k.val := congrArg Fin.val h
            omega
          · refine ⟨⟨0, Nat.two_pow_pos n⟩, fun h ↦ ?_⟩
            have hval : (0 : ℕ) = k.val := congrArg Fin.val h
            omega
        obtain ⟨j, hjk⟩ := hex
        set m := a + Finsupp.single (GenXY.atom j) 1
        have hm : (1 + MvPolynomial.X (GenXY.atom k) : MvPolynomial (GenXY n) ℕ).coeff m ≠ 0 := by
          rw [hdiv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finset.mul_sum,
            AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
          have hle : (MvPolynomial.monomial a (1 : ℕ) * MvPolynomial.X (GenXY.atom j)).coeff m ≤
              ∑ l : Fin (2 ^ n),
                (MvPolynomial.monomial a (1 : ℕ) * MvPolynomial.X (GenXY.atom l)).coeff m :=
            Finset.single_le_sum (f := fun l ↦
              (MvPolynomial.monomial a (1 : ℕ) * MvPolynomial.X (GenXY.atom l)).coeff m)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          have h1 : (MvPolynomial.monomial a (1 : ℕ) * MvPolynomial.X (GenXY.atom j)).coeff m =
            1 := by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
              MvPolynomial.coeff_monomial]
            simp [m]
          omega
        rcases (h1k_form m).2 hm with h0 | hmk
        · have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.atom j)) h0; simp [m] at this
        · have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.atom j)) hmk
          have hne : GenXY.atom j ≠ GenXY.atom k := fun h ↦ hjk (GenXY.atom.inj h)
          simp [m, Finsupp.single_eq_of_ne hne] at this
      | r6_one_add_atom k' =>
        have h2 : (1 + MvPolynomial.X (GenXY.atom k) : MvPolynomial (GenXY n) ℕ).coeff
            (a + Finsupp.single (GenXY.atom k') 1) ≠ 0 := by
          rw [hdiv, mul_add, mul_one, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply, Finsupp.add_apply, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, mul_one,
            MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
          simp only [↓reduceIte]; omega
        rcases (h1k_form _).2 h2 with h0 | hmk
        · have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.atom k')) h0; simp at this
        · have hk_eq : k' = k := by
            by_contra hne
            have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.atom k')) hmk
            simp [Finsupp.single_eq_of_ne (fun h ↦ hne (GenXY.atom.inj h))] at this
          subst hk_eq; exact hsne rfl
      | r7_one_add_one =>
        have hge2 : 2 ≤ (1 + MvPolynomial.X (GenXY.atom k) : MvPolynomial (GenXY n) ℕ).coeff a := by
          rw [hdiv, mul_add, mul_one, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply, Finsupp.add_apply, MvPolynomial.coeff_monomial]
          simp only [↓reduceIte]; omega
        have hle := (h1k_form a).1
        omega
    | r7_one_add_one =>
      -- Every monomial in `1 + 1` is `0`, so no rule containing any generator can divide `1 + 1`.
      have h11_zero : ∀ m : GenXY n →₀ ℕ,
          (1 + 1 : MvPolynomial (GenXY n) ℕ).coeff m ≠ 0 → m = 0 := by
        intro m hm
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.one_def,
          MvPolynomial.coeff_monomial] at hm
        by_contra hne
        simp [Ne.symm hne] at hm
      cases huv' with
      | r1_mul_self k' =>
        have hm : (1 + 1 : MvPolynomial (GenXY n) ℕ).coeff
            (a + (Finsupp.single (GenXY.atom k') 1 + Finsupp.single (GenXY.atom k') 1)) ≠ 0 := by
          rw [hdiv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
            mul_one, mul_one, MvPolynomial.coeff_monomial]
          simp only [↓reduceIte]; omega
        have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.atom k')) (h11_zero _ hm); simp at this
      | r2_mul_ne k' j' _ =>
        have hm : (1 + 1 : MvPolynomial (GenXY n) ℕ).coeff
            (a + (Finsupp.single (GenXY.atom k') 1 + Finsupp.single (GenXY.atom j') 1)) ≠ 0 := by
          rw [hdiv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.X, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
            mul_one, mul_one, MvPolynomial.coeff_monomial]
          simp only [↓reduceIte]; omega
        have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.atom k')) (h11_zero _ hm); simp at this
      | r3_pos i' =>
        have hm : (1 + 1 : MvPolynomial (GenXY n) ℕ).coeff (a + Finsupp.single (GenXY.pos i') 1) ≠
            0 := by
          rw [hdiv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          simp only [↓reduceIte]; omega
        have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.pos i')) (h11_zero _ hm); simp at this
      | r4_comp i' =>
        have hm : (1 + 1 : MvPolynomial (GenXY n) ℕ).coeff (a + Finsupp.single (GenXY.comp i') 1) ≠
            0 := by
          rw [hdiv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          simp only [↓reduceIte]; omega
        have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.comp i')) (h11_zero _ hm); simp at this
      | r5_sum_all =>
        let j₀ : Fin (2 ^ n) := ⟨0, Nat.two_pow_pos n⟩
        have hm : (1 + 1 : MvPolynomial (GenXY n) ℕ).coeff (a + Finsupp.single (GenXY.atom j₀) 1) ≠
            0 := by
          rw [hdiv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finset.mul_sum,
            AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
          have hle : (MvPolynomial.monomial a (1 : ℕ) * MvPolynomial.X (GenXY.atom j₀)).coeff
              (a + Finsupp.single (GenXY.atom j₀) 1) ≤
              ∑ l : Fin (2 ^ n),
                (MvPolynomial.monomial a (1 : ℕ) * MvPolynomial.X (GenXY.atom l)).coeff
                (a + Finsupp.single (GenXY.atom j₀) 1) :=
            Finset.single_le_sum (f := fun l ↦
              (MvPolynomial.monomial a (1 : ℕ) * MvPolynomial.X (GenXY.atom l)).coeff
                (a + Finsupp.single (GenXY.atom j₀) 1)) (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_univ j₀)
          have h1 : (MvPolynomial.monomial a (1 : ℕ) * MvPolynomial.X (GenXY.atom j₀)).coeff
              (a + Finsupp.single (GenXY.atom j₀) 1) = 1 := by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
              MvPolynomial.coeff_monomial]; simp
          omega
        have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.atom j₀)) (h11_zero _ hm); simp at this
      | r6_one_add_atom k' =>
        have hm : (1 + 1 : MvPolynomial (GenXY n) ℕ).coeff (a + Finsupp.single (GenXY.atom k') 1) ≠
            0 := by
          rw [hdiv, mul_add, mul_one, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply, Finsupp.add_apply, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, mul_one,
            MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
          simp only [↓reduceIte]; omega
        have := congrArg (fun f : GenXY n →₀ ℕ ↦ f (GenXY.atom k')) (h11_zero _ hm); simp at this
      | r7_one_add_one => exact hsne rfl
  · -- `w = v ∈ Irr(R₁^comp)`, contradicting `v = monomial a 1 * u' + z`.
    exact (mem_irr_iff.1 (hrhs_irr huv)) _ (mem_r1CompPolys_iff.2 ⟨u', v', huv', rfl⟩) a z
      (by rwa [(paperMonomialOrder n).leadingMonomial_sub_single (r1CompRel_lt huv')])

/-- Canonical semiring isomorphism `S_c[X] ≃+* BoolSetSemiring (Fin (2 ^ n))` for `n ≥ 1`. -/
noncomputable def scSemiringEquivBoolSet {n : ℕ} (hn : 0 < n) :
    ScSemiring n ≃+* BoolSetSemiring (Fin (2 ^ n)) := by
  classical
  let e1 : ScSemiring n ≃+* (rho2Con n).Quotient :=
    (scEquivRho1 n).trans (RingCon.congr (RingEquiv.refl _) (by
      ext x y
      exact Iff.of_eq (congrArg (fun c : RingCon _ ↦ c x y)
        (proposition3_1_rho1Con_eq_rho2Con hn))))
  let φ₀ : MvPolynomial (GenXY n) ℕ →+* BoolSetSemiring (Fin (2 ^ n)) :=
    MvPolynomial.eval₂Hom (Nat.castRingHom _) fun g ↦ match g with
      | GenXY.pos i => ⟨{ k : Fin (2 ^ n) | k.val.testBit i.val = true }⟩
      | GenXY.comp i => ⟨{ k : Fin (2 ^ n) | k.val.testBit i.val = false }⟩
      | GenXY.atom j => ⟨{ k : Fin (2 ^ n) | k = j }⟩
  have hφ₀_rel : ∀ u v, Rho2Rel n u v → φ₀ u = φ₀ v := by
    intro u v huv
    let equivUniv : BoolSetSemiring (Fin (2 ^ n)) ≃+*
        BoolSetSemiring { x : Fin (2 ^ n) | x ∉ (∅ : Finset (Fin (2 ^ n))) } :=
      { toFun := fun s ↦ ⟨{ x | x.1 ∈ s.toSet }⟩
        invFun := fun s ↦ ⟨{ k | ⟨k, Finset.notMem_empty k⟩ ∈ s.toSet }⟩
        left_inv := fun s ↦ by ext k; rfl
        right_inv := fun s ↦ by ext x; rfl
        map_mul' := fun a b ↦ by ext x; rfl
        map_add' := fun a b ↦ by ext x; rfl }
    apply equivUniv.injective
    have hcomp : ∀ w, equivUniv (φ₀ w) = evalBoolSetOn _ w := by
      intro w
      induction w using MvPolynomial.induction_on with
      | C a =>
        have hC : MvPolynomial.C a = (a : MvPolynomial (GenXY n) ℕ) := by simp
        rw [hC, map_natCast, map_natCast, map_natCast]
      | add p q ihp ihq => rw [map_add, map_add, map_add, ihp, ihq]
      | mul_X p g ih =>
        rw [map_mul, map_mul, map_mul, ih]
        congr 1
        cases g with
        | pos i => rw [evalBoolSetOn_X_pos]; ext x; simp [equivUniv, φ₀]
        | comp i => rw [evalBoolSetOn_X_comp]; ext x; simp [equivUniv, φ₀]
        | atom j => rw [evalBoolSetOn_X_atom]; ext x; simp [equivUniv, φ₀]
    rw [hcomp u, hcomp v]
    exact evalBoolSetOn_respects_rho2Rel _ huv
  let toBool : (rho2Con n).Quotient →+* BoolSetSemiring (Fin (2 ^ n)) :=
    (rho2Con n).lift φ₀ (by
      rw [rho2Con_le]
      intro u v huv
      exact hφ₀_rel u v huv)
  have hbij : Function.Bijective toBool := by
    have hGS' : IsGroebnerShirshovBasis (paperMonomialOrder n) (relPolys ℚ (Rho2Rel n)) := by
      simpa [r1Polys_eq] using theorem3_1_isGroebnerShirshovBasis (k := ℚ) n
    have hnf_bij := irr_bijective_to_quotient (k := ℚ) (paperMonomialOrder n) hGS'
    have hsurj : Function.Surjective (fun w : Irr (paperMonomialOrder n) (r1Polys ℚ n) ↦
        (rho2Con n).mk' w.1) := by
      rw [r1Polys_eq, rho2Con_eq_ringConGen]
      exact hnf_bij.2
    constructor
    · intro q₁ q₂ heq
      obtain ⟨w₁, rfl⟩ := hsurj q₁
      obtain ⟨w₂, rfl⟩ := hsurj q₂
      have hw₁ : w₁.1 ∈ normalFormSet n Finset.univ := by
        rw [← corollary3_1_normalForm (k := ℚ)]; exact w₁.2
      have hw₂ : w₂.1 ∈ normalFormSet n Finset.univ := by
        rw [← corollary3_1_normalForm (k := ℚ)]; exact w₂.2
      rw [mem_normalFormSet_iff] at hw₁ hw₂
      have hφ : φ₀ w₁.1 = φ₀ w₂.1 := by simpa [toBool] using heq
      have hφ_sum : ∀ B : Finset (Fin (2 ^ n)),
          φ₀ (∑ k ∈ B, MvPolynomial.X (GenXY.atom k)) = ⟨(B : Set (Fin (2 ^ n)))⟩ := by
        intro B
        rw [map_sum]
        ext k
        simp [BoolSetSemiring.toSet_finset_sum, φ₀]
      have hw_eq : w₁.1 = w₂.1 := by
        rcases hw₁ with h1 | ⟨B₁, hB₁, h1⟩ <;> rcases hw₂ with h2 | ⟨B₂, hB₂, h2⟩
        · rw [h1, h2]
        · exfalso
          rw [h1, h2, map_one, hφ_sum] at hφ
          have hset := congrArg BoolSetSemiring.toSet hφ
          rw [BoolSetSemiring.toSet_one] at hset
          dsimp only at hset
          have hB_univ : B₂ = Finset.univ := by
            ext k
            have : k ∈ (B₂ : Set (Fin (2 ^ n))) := by rw [← hset]; exact Set.mem_univ k
            simpa using this
          exact hB₂.2 (by rw [hB_univ])
        · exfalso
          rw [h1, h2, map_one, hφ_sum] at hφ
          have hset := congrArg BoolSetSemiring.toSet hφ
          rw [BoolSetSemiring.toSet_one] at hset
          dsimp only at hset
          have hB_univ : B₁ = Finset.univ := by
            ext k
            have : k ∈ (B₁ : Set (Fin (2 ^ n))) := by rw [hset]; exact Set.mem_univ k
            simpa using this
          exact hB₁.2 (by rw [hB_univ])
        · rw [h1, h2, hφ_sum, hφ_sum] at hφ
          have hset := congrArg BoolSetSemiring.toSet hφ
          dsimp only at hset
          have hBeq : B₁ = B₂ := Finset.coe_injective hset
          rw [h1, h2, hBeq]
      exact congrArg (rho2Con n).mk' hw_eq
    · intro S
      let B : Finset (Fin (2 ^ n)) := Finset.univ.filter fun k ↦ k ∈ S.toSet
      refine ⟨(rho2Con n).mk' (∑ k ∈ B, MvPolynomial.X (GenXY.atom k)), ?_⟩
      simp only [toBool, RingCon.lift_mk', map_sum]
      ext k
      simp [BoolSetSemiring.toSet_finset_sum, φ₀, B]
  exact e1.trans (RingEquiv.ofBijective toBool hbij)

/-- **Corollary 3.1 (bijection)**: The normal forms `{1} ∪ {∑_{k ∈ B} yₖ | B ⊊ D}` map
bijectively onto `S_c[X]` for `n ≥ 1`. -/
theorem corollary3_1_normalForm_bijective [Field k] {n : ℕ} (hn : 0 < n) :
    Function.Bijective
      (fun w : Irr (paperMonomialOrder n) (r1Polys k n) ↦
        (scEquivRho1 n).symm ((RingCon.congr (RingEquiv.refl _) (by
          ext x y
          exact Iff.of_eq (congrArg (fun c : RingCon _ ↦ c x y)
            (proposition3_1_rho1Con_eq_rho2Con hn).symm))) ((rho2Con n).mk' w.1))) := by
  have hGS' : IsGroebnerShirshovBasis (paperMonomialOrder n) (relPolys k (Rho2Rel n)) := by
    simpa [r1Polys_eq] using theorem3_1_isGroebnerShirshovBasis (k := k) n
  have h1 : Function.Bijective (fun w : Irr (paperMonomialOrder n) (r1Polys k n) ↦
      (rho2Con n).mk' w.1) := by
    rw [r1Polys_eq, rho2Con_eq_ringConGen]
    exact irr_bijective_to_quotient (k := k) (paperMonomialOrder n) hGS'
  exact ((scEquivRho1 n).symm.bijective).comp
    ((RingCon.congr (RingEquiv.refl _) (by
      ext x y
      exact Iff.of_eq (congrArg (fun c : RingCon _ ↦ c x y)
        (proposition3_1_rho1Con_eq_rho2Con hn).symm))).bijective.comp h1)

/-- **Corollary 3.2**: For every `s ∈ S_c[X]` (`n ≥ 1`), there exists a unique `t ∈ S_c[X]`
satisfying (1) `s · t = θ`, (2) `s ∘ t = 1`, (3) `s · s = s`, and (4) `s ∘ s = s`. -/
theorem corollary3_2_existsUnique_complement {n : ℕ} (hn : 0 < n) (s : ScSemiring n) :
    ∃! t : ScSemiring n, s * t = 0 ∧ s + t = 1 ∧ s * s = s ∧ s + s = s := by
  let e := scSemiringEquivBoolSet hn
  have : Nonempty (Fin (2 ^ n)) := ⟨⟨0, Nat.two_pow_pos n⟩⟩
  obtain ⟨u, hu1, hu2, hu3, hu4⟩ := IsIdempotentComplementSemiring.exists_complement (e s)
  refine ⟨e.symm u, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · apply e.injective; simpa using hu1
  · apply e.injective; simpa using hu2
  · apply e.injective; simpa using hu3
  · apply e.injective; simpa using hu4
  · rintro t ⟨ht1, ht2, _, _⟩
    exact remark3_3_unique_complement ht1 ht2
      (by apply e.injective; simpa using hu1)
      (by apply e.injective; simpa using hu2)

/-- **Remark 3.4**: For `n ≥ 1`, `S_c[X]` is an idempotent complement semiring. -/
theorem remark3_4_scSemiring_isIdempotentComplement {n : ℕ} (hn : 0 < n) :
    IsIdempotentComplementSemiring (ScSemiring n) where
  one_ne_zero h := by
    let e := scSemiringEquivBoolSet hn
    have : Nonempty (Fin (2 ^ n)) := ⟨⟨0, Nat.two_pow_pos n⟩⟩
    have h1 : (1 : BoolSetSemiring (Fin (2 ^ n))) = 0 := by
      simpa using congrArg e h
    exact IsIdempotentComplementSemiring.one_ne_zero h1
  exists_complement s := by
    obtain ⟨t, ht, _⟩ := corollary3_2_existsUnique_complement hn s
    exact ⟨t, ht⟩

/-- Canonical generator insertion `η : X → S_c[X]`, `i ↦ x̄ᵢ` (Remark 3.5). -/
noncomputable def scEta (n : ℕ) (i : Fin n) : ScSemiring n :=
  (rhoCon n).mk' (MvPolynomial.X (GenX.pos i))

/-- Canonical complement generator `x̄ᵢᶜ ∈ S_c[X]`. -/
noncomputable def scCompl (n : ℕ) (i : Fin n) : ScSemiring n :=
  (rhoCon n).mk' (MvPolynomial.X (GenX.comp i))

theorem scEta_apply (n : ℕ) (i : Fin n) :
    scEta n i = (rhoCon n).mk' (MvPolynomial.X (GenX.pos i)) := by
  rfl

theorem scCompl_apply (n : ℕ) (i : Fin n) :
    scCompl n i = (rhoCon n).mk' (MvPolynomial.X (GenX.comp i)) := by
  rfl

theorem scSemiringEquivBoolSet_scEta {n : ℕ} (hn : 0 < n) (r : Fin n) :
    (scSemiringEquivBoolSet hn (scEta n r)).toSet =
      { k : Fin (2 ^ n) | k.val.testBit r.val = true } := by
  unfold scSemiringEquivBoolSet scEta
  simp only [RingEquiv.trans_apply]
  rw [scEquivRho1_mk', inclXToXY_pos_apply]
  change (MvPolynomial.eval₂Hom (Nat.castRingHom (BoolSetSemiring (Fin (2 ^ n)))) (fun g ↦
    match g with
    | GenXY.pos i => ⟨{ k : Fin (2 ^ n) | k.val.testBit i.val = true }⟩
    | GenXY.comp i => ⟨{ k : Fin (2 ^ n) | k.val.testBit i.val = false }⟩
    | GenXY.atom j => ⟨{ k : Fin (2 ^ n) | k = j }⟩)
    (MvPolynomial.X (GenXY.pos r))).toSet = _
  simp

theorem scSemiringEquivBoolSet_scCompl {n : ℕ} (hn : 0 < n) (r : Fin n) :
    (scSemiringEquivBoolSet hn (scCompl n r)).toSet =
      { k : Fin (2 ^ n) | k.val.testBit r.val = false } := by
  unfold scSemiringEquivBoolSet scCompl
  simp only [RingEquiv.trans_apply]
  rw [scEquivRho1_mk', inclXToXY_comp_apply]
  change (MvPolynomial.eval₂Hom (Nat.castRingHom (BoolSetSemiring (Fin (2 ^ n)))) (fun g ↦
    match g with
    | GenXY.pos i => ⟨{ k : Fin (2 ^ n) | k.val.testBit i.val = true }⟩
    | GenXY.comp i => ⟨{ k : Fin (2 ^ n) | k.val.testBit i.val = false }⟩
    | GenXY.atom j => ⟨{ k : Fin (2 ^ n) | k = j }⟩)
    (MvPolynomial.X (GenXY.comp r))).toSet = _
  simp

theorem scEta_mul_scCompl (n : ℕ) (i : Fin n) :
    scEta n i * scCompl n i = 0 := by
  rw [scEta, scCompl, ← map_mul, ← map_zero (rhoCon n).mk']
  simpa only [RingCon.coe_mk'] using (rhoCon n).eq.2 (rhoCon_of (RhoRel.mul_compl i))

theorem scEta_add_scCompl (n : ℕ) (i : Fin n) :
    scEta n i + scCompl n i = 1 := by
  rw [scEta, scCompl, ← map_add, ← map_one (rhoCon n).mk']
  simpa only [RingCon.coe_mk'] using (rhoCon n).eq.2 (rhoCon_of (RhoRel.add_compl i))

theorem scCompl_eq_semiringCompl {n : ℕ} (hn : 0 < n) (i : Fin n) :
    scCompl n i =
      @semiringCompl (ScSemiring n) _
        (remark3_4_scSemiring_isIdempotentComplement hn) (scEta n i) :=
  @semiringCompl_eq_of (ScSemiring n) _ (remark3_4_scSemiring_isIdempotentComplement hn)
    (scEta n i) (scCompl n i) (scEta_mul_scCompl n i) (scEta_add_scCompl n i)

/-- **Remark 3.5 (part 1)**: The insertion map `η : X → S_c[X]` is injective. -/
theorem remark3_5_eta_injective (n : ℕ) : Function.Injective (scEta n) := by
  intro i j hij
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 i)
  let e := scSemiringEquivBoolSet hn
  have he : e (scEta n i) = e (scEta n j) := congrArg e hij
  have hset := congrArg BoolSetSemiring.toSet he
  rw [scSemiringEquivBoolSet_scEta hn i, scSemiringEquivBoolSet_scEta hn j] at hset
  let k₀ : Fin (2 ^ n) := ⟨2 ^ i.val, Nat.pow_lt_pow_right (by omega) i.isLt⟩
  have hmem : k₀ ∈ { k : Fin (2 ^ n) | k.val.testBit j.val = true } := by
    rw [← hset]
    simp [k₀]
  have htb : (2 ^ i.val).testBit j.val = true := hmem
  rw [Nat.testBit_two_pow] at htb
  exact Fin.ext (of_decide_eq_true htb)

/-- **Remark 3.5 (part 2)**: Universal property of the free idempotent complement semiring
`S_c[X]`: for any idempotent complement semiring `S` and any map `f : X → S`, there exists a
unique semiring homomorphism `f̄ : S_c[X] →+* S` satisfying `f̄ ∘ η = f`. -/
theorem remark3_5_universal {n : ℕ} {S : Type u} [CommSemiring S]
    [IsIdempotentComplementSemiring S] (f : Fin n → S) :
    ∃! φ : ScSemiring n →+* S, ∀ i : Fin n, φ (scEta n i) = f i := by
  let raw : MvPolynomial (GenX n) ℕ →+* S :=
    MvPolynomial.eval₂Hom (Nat.castRingHom S) fun g ↦ match g with
      | GenX.pos i => f i
      | GenX.comp i => semiringCompl (f i)
  have hle : rhoCon n ≤ RingCon.ker raw := by
    rw [rhoCon_le]
    intro u v huv
    rw [RingCon.ker_apply]
    cases huv with
    | mul_compl i => simp [raw, mul_semiringCompl]
    | add_compl i => simp [raw, add_semiringCompl]
    | add_self_pos i => simp [raw, add_self_eq_of_ic]
    | add_self_comp i => simp [raw, add_self_eq_of_ic]
  let φ : ScSemiring n →+* S := (rhoCon n).lift raw hle
  refine ⟨φ, fun i ↦ by simp [φ, scEta, raw], fun ψ hψ ↦ ?_⟩
  apply RingCon.Quotient.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro m; simp [φ, raw]
  · intro g
    cases g with
    | pos i => simpa [φ, raw, scEta] using hψ i
    | comp i =>
      simp only [RingHom.comp_apply, φ, RingCon.lift_mk', raw, MvPolynomial.eval₂Hom_X']
      have hmul : f i * ψ ((rhoCon n).mk' (MvPolynomial.X (GenX.comp i))) = 0 := by
        rw [← hψ i, scEta, ← map_mul, ← map_mul]
        have hrel : (rhoCon n).mk' (MvPolynomial.X (GenX.pos i) * MvPolynomial.X (GenX.comp i)) =
            0 := by
          rw [← map_zero (rhoCon n).mk']
          simpa [RingCon.coe_mk'] using (rhoCon n).eq.2 (rhoCon_of (RhoRel.mul_compl i))
        rw [hrel, map_zero]
      have hadd : f i + ψ ((rhoCon n).mk' (MvPolynomial.X (GenX.comp i))) = 1 := by
        rw [← hψ i, scEta, ← map_add, ← map_add]
        have hrel : (rhoCon n).mk' (MvPolynomial.X (GenX.pos i) + MvPolynomial.X (GenX.comp i)) =
            1 := by
          rw [← map_one (rhoCon n).mk']
          simpa [RingCon.coe_mk'] using (rhoCon n).eq.2 (rhoCon_of (RhoRel.add_compl i))
        rw [hrel, map_one]
      exact semiringCompl_eq_of hmul hadd

/-- Joint non-vacuity witness for Section 3: for `n = 2` over `ℚ`, `S_c[X]` is a nontrivial
idempotent complement semiring with `R₁` a Gröbner-Shirshov basis and `R₁^comp` reduced. -/
theorem section3_nonvacuity_witness :
    IsIdempotentComplementSemiring (ScSemiring 2) ∧
    IsGroebnerShirshovBasis (paperMonomialOrder 2) (r1Polys ℚ 2) ∧
    IsReducedGroebnerShirshovBasis (paperMonomialOrder 2) (r1CompPolys ℚ 2) :=
  ⟨remark3_4_scSemiring_isIdempotentComplement (by omega),
   theorem3_1_isGroebnerShirshovBasis (k := ℚ) 2,
   remark3_1_isReducedGroebnerShirshovBasis (k := ℚ) (by omega)⟩

end Papers.arxiv_2401_05731

