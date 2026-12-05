module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Andrzej Kukla and Piotr Miska,
"On practical sets and $A$-practical numbers", arXiv:2405.18225 (v1),
https://arxiv.org/abs/2405.18225. Original paper copyright (c) 2024 Andrzej Kukla and Piotr Miska,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2405_18225.APracticalOrder

import PaperLib.NumberTheory.Chebotarev.Polynomial.FrobeniusDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.PrimesInAP
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# The Image of the $A$-Practical Mapping $\mathcal{PR}$

This module formalizes Section 4.1 (*"The image of $\mathcal{PR}$"*) of Andrzej Kukla and Piotr
Miska, *"On practical sets and $A$-practical numbers"* (`arXiv:2405.18225v1`).

## Main declarations

- **Non-surjectivity and non-injectivity of $\mathcal{PR}$**:
  `not_surjective_practicalOf`, `not_injective_practicalOf`.
- **Classification of preimages of $\mathbb{N}^+$**:
  `practicalOf_eq_univ_iff`,
  `eq_empty_or_divisorsSet_two_pow_or_twoPowSet_of_practicalOf_eq_univ`.
- **Cardinality of $\Pr(A)$**:
  `isAPractical_of_forall_coprime`, `infinite_practicalOf_of_finite`,
  `exists_compl_finite_practicalOf_finite`, `exists_compl_infinite_practicalOf_finite`.
- **Prime-power downward closure and polynomial images in $\mathrm{Im}(\mathcal{PR})$**:
  `prime_pow_mem_of_mem_range_practicalOf`, `practicalOf_singleton_two`,
  `mem_range_practicalOf_of_polynomial_image_iff`.
- **Preimage hypothesis for $\Pr(\mathbb{N}^+)$**:
  `PracticalUnivPreimageHypothesis`.

## Source correspondence

- `arXiv:2405.18225v1`, Section 4.1 (`main.tex` lines 496–502):
  `not_surjective_practicalOf`, `not_injective_practicalOf`.
- `arXiv:2405.18225v1`, Section 4.1, Observation `\label{4: D(2^n)}` (`main.tex` lines 504–511):
  `eq_empty_or_divisorsSet_two_pow_or_twoPowSet_of_practicalOf_eq_univ`,
  `practicalOf_eq_univ_iff`.
- `arXiv:2405.18225v1`, Section 4.1, cardinality remark and theorems (`main.tex` lines 515–537):
  `isAPractical_of_forall_coprime`, `infinite_practicalOf_of_finite`,
  `exists_compl_finite_practicalOf_finite`, `exists_compl_infinite_practicalOf_finite`.
- `arXiv:2405.18225v1`, Section 4.1, prime-power observation (`main.tex` lines 541–543):
  `prime_pow_mem_of_mem_range_practicalOf`.
- `arXiv:2405.18225v1`, Section 4.1, polynomial image theorem (`main.tex` lines 544–556):
  `practicalOf_singleton_two`, `odd_set_eq_two_mul_sub_one`,
  `mem_range_practicalOf_of_polynomial_image_iff`.
- `arXiv:2405.18225v1`, Section 4.1, Hypothesis (`main.tex` lines 558–560):
  `PracticalUnivPreimageHypothesis`.
-/

public section

namespace Papers.arxiv_2405_18225

open scoped Polynomial NumberField Topology
open Polynomial Filter

/-! ### Non-Surjectivity, Non-Injectivity, and Preimages of `Set.univ` -/

section BasicImageAndUniv

/-- The mapping $\mathcal{PR} : A \mapsto \Pr(A)$ is not surjective: `∅` is never in its range
since `1 ∈ practicalOf A` for every `A`. -/
theorem not_surjective_practicalOf : ¬ Function.Surjective practicalOf := by
  intro hsurj
  rcases hsurj ∅ with ⟨A, hA⟩
  have h1 : (1 : ℕ+) ∈ (∅ : Set ℕ+) := hA ▸ one_mem_practicalOf A
  exact h1

/-- The mapping $\mathcal{PR} : A \mapsto \Pr(A)$ is not injective: distinct sets can share the
same image (for instance `∅ ≠ {1}` both map to `Set.univ`). -/
theorem not_injective_practicalOf : ¬ Function.Injective practicalOf := by
  intro hinj
  have hEq : (∅ : Set ℕ+) = {1} := hinj (by simp)
  have h1 : (1 : ℕ+) ∈ (∅ : Set ℕ+) := hEq ▸ Set.mem_singleton (1 : ℕ+)
  exact h1

private lemma divisorsSet_two_pow_eq_image (n : ℕ) :
    divisorsSet ((2 : ℕ+) ^ n) = {x : ℕ+ | ∃ j ≤ n, (2 : ℕ+) ^ j = x} := by
  ext x
  simp only [mem_divisorsSet, PNat.dvd_iff, PNat.pow_coe, PNat.val_ofNat, Set.mem_ofPred_eq]
  constructor
  · intro hd
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hd with ⟨j, hjn, hjx⟩
    exact ⟨j, hjn, PNat.eq (by rw [hjx, PNat.pow_coe, PNat.val_ofNat])⟩
  · rintro ⟨j, hjn, rfl⟩
    simpa only [PNat.pow_coe, PNat.val_ofNat] using Nat.pow_dvd_pow 2 hjn

private lemma sum_two_pow_lt_eq (j : ℕ) :
    setSum {x : ℕ+ | ∃ i < j, (2 : ℕ+) ^ i = x} = ((2 ^ j - 1 : ℕ) : ℕ∞) := by
  have hsum : ∑ i ∈ Finset.range j, (((2 : ℕ+) ^ i : ℕ+) : ℕ) = 2 ^ j - 1 := by
    induction j with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, PNat.pow_coe, PNat.val_ofNat, pow_succ']
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
  have hfin : {x : ℕ+ | ∃ i < j, (2 : ℕ+) ^ i = x} =
      (((Finset.range j).image fun i : ℕ ↦ (2 : ℕ+) ^ i : Finset ℕ+) : Set ℕ+) := by
    ext x; simp
  rw [hfin, setSum_coe_finset]
  have hinj : Set.InjOn (fun i : ℕ ↦ (2 : ℕ+) ^ i) (Finset.range j : Set ℕ) := by
    intro a _ b _ hab
    have hnat : 2 ^ a = 2 ^ b := by
      simpa only [PNat.pow_coe, PNat.val_ofNat] using congrArg PNat.val hab
    exact Nat.pow_right_injective (by decide : 1 < 2) hnat
  rw [Finset.sum_image (fun a ha b hb hab ↦ hinj ha hb hab)]
  rw [← Nat.cast_sum, hsum]

/-- Observation `\label{4: D(2^n)}`: if every positive integer is $A$-practical, then `A = ∅`,
`A = divisorsSet (2 ^ n)` for some `n : ℕ`, or `A = twoPowSet`. -/
theorem eq_empty_or_divisorsSet_two_pow_or_twoPowSet_of_practicalOf_eq_univ {A : Set ℕ+}
    (hA : practicalOf A = Set.univ) :
    A = ∅ ∨ (∃ n : ℕ, A = divisorsSet ((2 : ℕ+) ^ n)) ∨ A = twoPowSet := by
  classical
  by_cases hsub : A ⊆ twoPowSet
  · by_cases hne : A.Nonempty
    · right
      have hdown : ∀ m : ℕ, (2 : ℕ+) ^ m ∈ A → ∀ j < m, (2 : ℕ+) ^ j ∈ A := by
        intro m hm j hjm
        by_contra hjnot
        have hex : ∃ l : ℕ, j < l ∧ (2 : ℕ+) ^ l ∈ A := ⟨m, hjm, hm⟩
        set l : ℕ := Nat.find hex
        have hl : j < l ∧ (2 : ℕ+) ^ l ∈ A := Nat.find_spec hex
        have hl_min : ∀ t, j < t → (2 : ℕ+) ^ t ∈ A → l ≤ t := fun t ht hta ↦
          Nat.find_min' hex ⟨ht, hta⟩
        have hprac : IsPracticalSet (divisorsSet ((2 : ℕ+) ^ m) ∩ A) := by
          have : (2 : ℕ+) ^ m ∈ practicalOf A := hA ▸ Set.mem_univ _
          exact isAPractical_iff.mp (mem_practicalOf.mp this)
        have hlm : l ≤ m := hl_min m hjm hm
        have hl_in : (2 : ℕ+) ^ l ∈ divisorsSet ((2 : ℕ+) ^ m) ∩ A := by
          refine ⟨?_, hl.2⟩
          rw [divisorsSet_two_pow_eq_image]
          exact ⟨l, hlm, rfl⟩
        have hle := hprac.le_setSum_inter_Iio_add_one hl_in
        have hsub_lt : (divisorsSet ((2 : ℕ+) ^ m) ∩ A) ∩ Set.Iio ((2 : ℕ+) ^ l) ⊆
            {x : ℕ+ | ∃ i < j, (2 : ℕ+) ^ i = x} := by
          rintro x ⟨⟨_, hxA⟩, hxl⟩
          rcases mem_twoPowSet.mp (hsub hxA) with ⟨i, rfl⟩
          have hil : i < l := by
            by_contra hge; push Not at hge
            have hlt_nat : 2 ^ i < 2 ^ l := by
              have h1 : (((2 : ℕ+) ^ i : ℕ+) : ℕ) < (((2 : ℕ+) ^ l : ℕ+) : ℕ) := hxl
              simpa only [PNat.pow_coe, PNat.val_ofNat] using h1
            exact not_le_of_gt hlt_nat (Nat.pow_le_pow_right (by decide) hge)
          have hij : i < j := by
            rcases lt_trichotomy i j with hlt | rfl | hgt
            · exact hlt
            · exact absurd hxA hjnot
            · exact absurd (hl_min i hgt hxA) (not_le_of_gt hil)
          exact ⟨i, hij, rfl⟩
        have hsum_le := (setSum_mono hsub_lt).trans_eq (sum_two_pow_lt_eq j)
        have hbound : (((2 : ℕ+) ^ l : ℕ+) : ℕ∞) ≤ ((2 ^ j - 1 : ℕ) : ℕ∞) + 1 :=
          hle.trans (by gcongr)
        have hnat : 2 ^ l ≤ (2 ^ j - 1) + 1 := by
          simpa only [PNat.pow_coe, PNat.val_ofNat] using (by exact_mod_cast hbound :
            (((2 : ℕ+) ^ l : ℕ+) : ℕ) ≤ (2 ^ j - 1) + 1)
        have h2j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        have hpow_lt : 2 ^ j < 2 ^ l := Nat.pow_lt_pow_right (by decide) hl.1
        omega
      by_cases hall : ∀ n : ℕ, (2 : ℕ+) ^ n ∈ A
      · right
        refine Set.Subset.antisymm hsub fun x hx ↦ ?_
        rcases mem_twoPowSet.mp hx with ⟨n, rfl⟩
        exact hall n
      · left
        push Not at hall
        set s : ℕ := Nat.find hall
        have hs_not : (2 : ℕ+) ^ s ∉ A := Nat.find_spec hall
        have hs_pos : 0 < s := by
          by_contra h0
          have hs0 : s = 0 := by omega
          rcases hne with ⟨x, hxA⟩
          rcases mem_twoPowSet.mp (hsub hxA) with ⟨m, rfl⟩
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · exact hs_not (hs0 ▸ hxA)
          · exact hs_not (hs0 ▸ hdown m hxA 0 hm)
        refine ⟨s - 1, ?_⟩
        ext x
        rw [divisorsSet_two_pow_eq_image]
        constructor
        · intro hxA
          rcases mem_twoPowSet.mp (hsub hxA) with ⟨j, rfl⟩
          refine ⟨j, ?_, rfl⟩
          by_contra hgt
          have hs_le : s ≤ j := by omega
          rcases eq_or_lt_of_le hs_le with rfl | hlt
          · exact hs_not hxA
          · exact hs_not (hdown j hxA s hlt)
        · rintro ⟨j, hj, rfl⟩
          by_contra hj_not
          have hle_s : s ≤ j := Nat.find_min' hall hj_not
          omega
    · left
      exact Set.not_nonempty_iff_eq_empty.mp hne
  · exfalso
    have hdiff : (A \ twoPowSet).Nonempty := Set.sdiff_nonempty.mpr hsub
    set k : ℕ+ := WellFounded.min (wellFounded_lt (α := ℕ+)) (A \ twoPowSet) hdiff
    have hk_mem : k ∈ A \ twoPowSet :=
      WellFounded.min_mem (wellFounded_lt (α := ℕ+)) (A \ twoPowSet) hdiff
    have hk_min : ∀ x ∈ A \ twoPowSet, k ≤ x := fun x hx ↦
      not_lt.mp (WellFounded.not_lt_min (wellFounded_lt (α := ℕ+)) (A \ twoPowSet) hx)
    set r : ℕ := (k : ℕ).factorization 2
    have h2r_dvd : 2 ^ r ∣ (k : ℕ) := Nat.ordProj_dvd (k : ℕ) 2
    rcases h2r_dvd with ⟨u, hu⟩
    have hu_odd : ¬ 2 ∣ u := by
      intro h2u
      have hpow : 2 ^ (r + 1) ∣ (k : ℕ) := by
        rcases h2u with ⟨v, rfl⟩
        exact ⟨v, by rw [hu, pow_succ]; ring⟩
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two k.ne_zero).mp hpow
      omega
    have hu_ne1 : u ≠ 1 := by
      intro hu1
      apply hk_mem.2
      exact mem_twoPowSet.mpr ⟨r, PNat.eq (by rw [PNat.pow_coe, PNat.val_ofNat, hu, hu1, mul_one])⟩
    have hu_pos : 0 < u := by
      by_contra h0
      have hu0 : u = 0 := by omega
      have : (k : ℕ) = 0 := by rw [hu, hu0, mul_zero]
      exact k.ne_zero this
    have hu3 : 3 ≤ u := by omega
    have hk_ge : 3 * 2 ^ r ≤ (k : ℕ) := by rw [hu]; nlinarith
    have hprac : IsPracticalSet (divisorsSet k ∩ A) := by
      have : k ∈ practicalOf A := hA ▸ Set.mem_univ k
      exact isAPractical_iff.mp (mem_practicalOf.mp this)
    have hle := hprac.le_setSum_inter_Iio_add_one ⟨self_mem_divisorsSet k, hk_mem.1⟩
    have hsub_r : (divisorsSet k ∩ A) ∩ Set.Iio k ⊆ divisorsSet ((2 : ℕ+) ^ r) := by
      rintro d ⟨⟨hd_dvd, hdA⟩, hdk⟩
      have hd_pow : d ∈ twoPowSet := by
        by_contra hnot
        exact not_le_of_gt hdk (hk_min d ⟨hdA, hnot⟩)
      rcases mem_twoPowSet.mp hd_pow with ⟨j, rfl⟩
      rw [mem_divisorsSet, PNat.dvd_iff, PNat.pow_coe, PNat.val_ofNat] at hd_dvd ⊢
      have hjr : j ≤ r :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two k.ne_zero).mp hd_dvd
      exact Nat.pow_dvd_pow 2 hjr
    have hsum_le : setSum ((divisorsSet k ∩ A) ∩ Set.Iio k) ≤ (2 ^ (r + 1) - 1 : ℕ) := by
      calc setSum ((divisorsSet k ∩ A) ∩ Set.Iio k)
        _ ≤ setSum (divisorsSet ((2 : ℕ+) ^ r)) := setSum_mono hsub_r
        _ = (sigmaOne ((2 : ℕ+) ^ r) : ℕ∞) := setSum_divisorsSet _
        _ = ((2 ^ (r + 1) - 1 : ℕ) : ℕ∞) := by rw [sigmaOne_two_pow]
    have hbound : ((k : ℕ) : ℕ∞) ≤ ((2 ^ (r + 1) - 1 : ℕ) : ℕ∞) + 1 :=
      hle.trans (by gcongr)
    have hnat : (k : ℕ) ≤ (2 ^ (r + 1) - 1) + 1 := by exact_mod_cast hbound
    have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    rw [pow_succ'] at hnat
    omega

/-- Complete characterization of subsets `A : Set ℕ+` with `practicalOf A = Set.univ`. -/
theorem practicalOf_eq_univ_iff {A : Set ℕ+} :
    practicalOf A = Set.univ ↔
      A = ∅ ∨ (∃ n : ℕ, A = divisorsSet ((2 : ℕ+) ^ n)) ∨ A = twoPowSet := by
  refine ⟨eq_empty_or_divisorsSet_two_pow_or_twoPowSet_of_practicalOf_eq_univ, ?_⟩
  rintro (rfl | ⟨n, rfl⟩ | rfl)
  · exact practicalOf_empty
  · exact practicalOf_divisorsSet_two_pow n
  · exact practicalOf_twoPowSet

end BasicImageAndUniv

/-! ### Cardinality of $\Pr(A)$ -/

section Cardinality

/-- Any positive integer `n` that is coprime to every element of `A` is $A$-practical. -/
theorem isAPractical_of_forall_coprime {A : Set ℕ+} {n : ℕ+} (h : ∀ a ∈ A, n.Coprime a) :
    IsAPractical A n := by
  rw [isAPractical_iff]
  have hsub : divisorsSet n ∩ A ⊆ {1} := by
    rintro d ⟨hdn, hdA⟩
    have hdn' : (d : ℕ) ∣ (n : ℕ) := PNat.dvd_iff.mp (mem_divisorsSet.mp hdn)
    have hcop : Nat.Coprime (n : ℕ) (d : ℕ) := PNat.coprime_coe.mpr (h d hdA)
    have hd1 : (d : ℕ) ∣ 1 := hcop.symm.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdn'
    exact Set.mem_singleton_iff.mpr (PNat.eq (Nat.dvd_one.mp hd1))
  by_cases h1 : (1 : ℕ+) ∈ divisorsSet n ∩ A
  · rw [Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr h1)]
    exact isPracticalSet_singleton_iff.mpr rfl
  · have hempty : divisorsSet n ∩ A = ∅ :=
      Set.eq_empty_of_forall_notMem fun d hd ↦ h1 (Set.mem_singleton_iff.mp (hsub hd) ▸ hd)
    rw [hempty]
    exact isPracticalSet_empty

/-- If `A : Set ℕ+` is finite, then `practicalOf A` is infinite. -/
theorem infinite_practicalOf_of_finite {A : Set ℕ+} (hA : A.Finite) :
    (practicalOf A).Infinite := by
  set P : ℕ := ∏ a ∈ hA.toFinset, (a : ℕ)
  have hP_pos : 0 < P := Finset.prod_pos fun a _ ↦ a.pos
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ ↦ (⟨t * P + 1, by positivity⟩ : ℕ+))
    (fun t₁ t₂ h ↦ ?_) (fun t ↦ ?_)
  · have hnat : t₁ * P + 1 = t₂ * P + 1 := congrArg PNat.val h
    exact mul_right_cancel₀ hP_pos.ne' (by omega)
  · refine mem_practicalOf.mpr (isAPractical_of_forall_coprime fun a ha ↦ ?_)
    refine PNat.coprime_coe.mp ?_
    have haP : (a : ℕ) ∣ P := Finset.dvd_prod_of_mem (fun x : ℕ+ ↦ (x : ℕ)) (hA.mem_toFinset.mpr ha)
    have hcop_P : Nat.Coprime (t * P + 1) P := by
      rw [add_comm, Nat.coprime_add_mul_right_left]
      exact Nat.coprime_one_left P
    exact hcop_P.coprime_dvd_right haP

private lemma setSum_Iio_pnat (k : ℕ+) :
    setSum (Set.Iio k) = (((k : ℕ) * ((k : ℕ) - 1) / 2 : ℕ) : ℕ∞) := by
  have hfin : Set.Iio k = ((Finset.Iio k : Finset ℕ+) : Set ℕ+) := by ext x; simp
  rw [hfin, setSum_coe_finset]
  have himg : (Finset.Iio k).image ((↑) : ℕ+ → ℕ) = Finset.Ico 1 (k : ℕ) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_Iio, Finset.mem_Ico]
    constructor
    · rintro ⟨d, hdk, rfl⟩
      exact ⟨d.pos, hdk⟩
    · rintro ⟨hx1, hxk⟩
      exact ⟨⟨x, hx1⟩, hxk, rfl⟩
  have hsum : ∑ x ∈ Finset.Iio k, (x : ℕ) = (k : ℕ) * ((k : ℕ) - 1) / 2 := by
    have h1 : ∑ x ∈ Finset.Iio k, (x : ℕ) = ∑ x ∈ (Finset.Iio k).image ((↑) : ℕ+ → ℕ), x := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ PNat.coe_injective h)]
    rw [h1, himg]
    have h0 : ∑ x ∈ Finset.Ico 1 (k : ℕ), x = ∑ x ∈ Finset.range (k : ℕ), x := by
      have : Finset.range (k : ℕ) = insert 0 (Finset.Ico 1 (k : ℕ)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        have := k.pos; omega
      rw [this, Finset.sum_insert (by simp), zero_add]
    rw [h0, Finset.sum_range_id]
  rw [← Nat.cast_sum, hsum]

private lemma not_mem_practicalOf_of_gap {A : Set ℕ+} {k m : ℕ+} {M : ℕ}
    (hM : M = (k : ℕ) * ((k : ℕ) - 1) / 2 + 1)
    (hgap : ∀ x ∈ A, (x : ℕ) ≤ M → x < k)
    (hmem_gt : ∃ x ∈ divisorsSet m ∩ A, M < (x : ℕ)) :
    m ∉ practicalOf A := by
  intro hm
  have hprac : IsPracticalSet (divisorsSet m ∩ A) := isAPractical_iff.mp (mem_practicalOf.mp hm)
  set S : Set ℕ+ := {x : ℕ+ | x ∈ divisorsSet m ∩ A ∧ M < (x : ℕ)}
  have hSne : S.Nonempty := hmem_gt
  set x₀ : ℕ+ := WellFounded.min (wellFounded_lt (α := ℕ+)) S hSne
  have hx₀ : x₀ ∈ S := WellFounded.min_mem (wellFounded_lt (α := ℕ+)) S hSne
  have hx₀_min : ∀ y ∈ S, x₀ ≤ y := fun y hy ↦
    not_lt.mp (WellFounded.not_lt_min (wellFounded_lt (α := ℕ+)) S hy)
  have hle := hprac.le_setSum_inter_Iio_add_one hx₀.1
  have hsub : (divisorsSet m ∩ A) ∩ Set.Iio x₀ ⊆ Set.Iio k := by
    rintro y ⟨hy, hyx₀⟩
    have hyM : (y : ℕ) ≤ M := by
      by_contra hgt; push Not at hgt
      exact not_le_of_gt hyx₀ (hx₀_min y ⟨hy, hgt⟩)
    exact hgap y hy.2 hyM
  have hsum_le : setSum ((divisorsSet m ∩ A) ∩ Set.Iio x₀) ≤
      (((k : ℕ) * ((k : ℕ) - 1) / 2 : ℕ) : ℕ∞) :=
    (setSum_mono hsub).trans_eq (setSum_Iio_pnat k)
  have hbound : ((x₀ : ℕ) : ℕ∞) ≤ (((k : ℕ) * ((k : ℕ) - 1) / 2 : ℕ) : ℕ∞) + 1 :=
    hle.trans (by gcongr)
  have hnat : (x₀ : ℕ) ≤ (k : ℕ) * ((k : ℕ) - 1) / 2 + 1 := by exact_mod_cast hbound
  have hx₀_gt : M < (x₀ : ℕ) := hx₀.2
  omega

private lemma le_triangular_add_one (k : ℕ+) : (k : ℕ) ≤ (k : ℕ) * ((k : ℕ) - 1) / 2 + 1 := by
  have hk : 1 ≤ (k : ℕ) := k.pos
  rcases eq_or_lt_of_le hk with hk1 | hk2
  · rw [← hk1]
  · have h2 : 2 * ((k : ℕ) - 1) ≤ (k : ℕ) * ((k : ℕ) - 1) :=
      Nat.mul_le_mul_right ((k : ℕ) - 1) hk2
    omega

/-- Theorem (`main.tex` lines 519–521): for every `k : ℕ+`, there exists `A : Set ℕ+` containing
`{1, ..., k - 1}` and omitting `k` such that both `Aᶜ` and `practicalOf A` are finite. -/
theorem exists_compl_finite_practicalOf_finite (k : ℕ+) :
    ∃ A : Set ℕ+, Set.Iio k ⊆ A ∧ k ∉ A ∧ Aᶜ.Finite ∧ (practicalOf A).Finite := by
  set M : ℕ := (k : ℕ) * ((k : ℕ) - 1) / 2 + 1
  let A : Set ℕ+ := {x : ℕ+ | (x : ℕ) < (k : ℕ) ∨ M < (x : ℕ)}
  have hkM : (k : ℕ) ≤ M := le_triangular_add_one k
  let M_p : ℕ+ := ⟨M, by positivity⟩
  have hfinM : (Set.Iic M_p).Finite := Set.finite_Iic M_p
  refine ⟨A, fun x hx ↦ Or.inl hx, ?_, ?_, ?_⟩
  · intro hkA; rcases hkA with h1 | h2 <;> omega
  · refine hfinM.subset fun x hx ↦ ?_
    change ¬ ((x : ℕ) < (k : ℕ) ∨ M < (x : ℕ)) at hx
    rw [Set.mem_Iic, ← PNat.coe_le_coe]
    change (x : ℕ) ≤ M; omega
  · refine hfinM.subset fun m hm ↦ ?_
    rw [Set.mem_Iic, ← PNat.coe_le_coe]
    have hM_val : (M_p : ℕ) = M := rfl
    rw [hM_val]
    by_contra hgt; push Not at hgt
    refine not_mem_practicalOf_of_gap (k := k) (M := M) rfl (fun x hx hxM ↦ ?_)
      ⟨m, ⟨self_mem_divisorsSet m, Or.inr hgt⟩, hgt⟩ hm
    rcases hx with h1 | h2
    · exact h1
    · omega

/-- Theorem (`main.tex` lines 529–531): for every `k : ℕ+`, there exists `A : Set ℕ+` containing
`{1, ..., k - 1}` and omitting `k` such that `Aᶜ` is infinite while `practicalOf A` is finite. -/
theorem exists_compl_infinite_practicalOf_finite (k : ℕ+) :
    ∃ A : Set ℕ+, Set.Iio k ⊆ A ∧ k ∉ A ∧ Aᶜ.Infinite ∧ (practicalOf A).Finite := by
  set M : ℕ := (k : ℕ) * ((k : ℕ) - 1) / 2 + 1
  let B : Set ℕ+ := {x : ℕ+ | ((k : ℕ) ≤ (x : ℕ) ∧ (x : ℕ) ≤ M) ∨
    ∃ n : ℕ, 2 ≤ n ∧ (x : ℕ) = n * (M + 1)}
  let A : Set ℕ+ := Bᶜ
  have hkM : (k : ℕ) ≤ M := le_triangular_add_one k
  let M1_p : ℕ+ := ⟨M + 1, by positivity⟩
  have hM1_val : (M1_p : ℕ) = M + 1 := rfl
  have hM1_mem : M1_p ∈ A := by
    rintro (⟨_, hle⟩ | ⟨n, hn2, heq⟩)
    · rw [hM1_val] at hle; omega
    · rw [hM1_val] at heq
      have hge : 2 * (M + 1) ≤ n * (M + 1) := Nat.mul_le_mul_right (M + 1) hn2
      omega
  let M_p : ℕ+ := ⟨M, by positivity⟩
  have hfinM : (Set.Iic M_p).Finite := Set.finite_Iic M_p
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rintro (⟨hle, _⟩ | ⟨n, hn2, heq⟩)
    · exact not_le_of_gt hx hle
    · have hge : 2 * (M + 1) ≤ n * (M + 1) := Nat.mul_le_mul_right (M + 1) hn2
      have : (x : ℕ) < (k : ℕ) := hx
      omega
  · intro hkA; exact hkA (Or.inl ⟨le_rfl, hkM⟩)
  · rw [compl_compl]
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ (⟨(n + 2) * (M + 1), by positivity⟩ : ℕ+))
      (fun a b hab ↦ ?_) (fun n ↦ Or.inr ⟨n + 2, by omega, rfl⟩)
    have hnat : (a + 2) * (M + 1) = (b + 2) * (M + 1) := congrArg PNat.val hab
    have hne : M + 1 ≠ 0 := by omega
    have := mul_right_cancel₀ hne hnat
    omega
  · refine hfinM.subset fun m hm ↦ ?_
    rw [Set.mem_Iic, ← PNat.coe_le_coe]
    have hM_val : (M_p : ℕ) = M := rfl
    rw [hM_val]
    by_contra hgt; push Not at hgt
    have hex : ∃ x ∈ divisorsSet m ∩ A, M < (x : ℕ) := by
      by_cases hmA : m ∈ A
      · exact ⟨m, ⟨self_mem_divisorsSet m, hmA⟩, hgt⟩
      · have hmB : m ∈ B := not_not.mp hmA
        rcases hmB with ⟨_, hle⟩ | ⟨n, _, heq⟩
        · exact absurd hle (not_le_of_gt hgt)
        · refine ⟨M1_p, ⟨?_, hM1_mem⟩, by rw [hM1_val]; omega⟩
          rw [mem_divisorsSet, PNat.dvd_iff, hM1_val]
          exact ⟨n, by rw [heq, mul_comm]⟩
    refine not_mem_practicalOf_of_gap (k := k) (M := M) rfl (fun x hx hxM ↦ ?_) hex hm
    by_contra hge
    have hle : (k : ℕ) ≤ (x : ℕ) := not_lt.mp hge
    exact hx (Or.inl ⟨hle, hxM⟩)

end Cardinality

/-! ### Prime-Power Downward Closure and Polynomial Images -/

section PolynomialImages

/-- Observation (`main.tex` lines 541–543): if `B ∈ Set.range practicalOf` and `p ^ m ∈ B` for a
prime `p : ℕ+`, then `p ^ k ∈ B` for every `k ≤ m` (in particular every `0 ≤ k < m`). -/
theorem prime_pow_mem_of_mem_range_practicalOf {B : Set ℕ+} (hB : B ∈ Set.range practicalOf)
    {p : ℕ+} (hp : p.Prime) {m k : ℕ} (hm : p ^ m ∈ B) (hkm : k ≤ m) :
    p ^ k ∈ B := by
  rcases hB with ⟨A, rfl⟩
  have hprac : IsPracticalSet (divisorsSet (p ^ m) ∩ A) :=
    isAPractical_iff.mp (mem_practicalOf.mp hm)
  have heq : divisorsSet (p ^ k) ∩ A = (divisorsSet (p ^ m) ∩ A) ∩ Set.Iio (p ^ (k + 1)) := by
    ext d
    simp only [Set.mem_inter_iff, mem_divisorsSet, Set.mem_Iio, PNat.dvd_iff, ← PNat.coe_lt_coe,
      PNat.pow_coe]
    constructor
    · rintro ⟨hdk, hdA⟩
      refine ⟨⟨dvd_trans hdk (Nat.pow_dvd_pow (p : ℕ) hkm), hdA⟩, ?_⟩
      calc (d : ℕ) ≤ (p : ℕ) ^ k := Nat.le_of_dvd (by positivity) hdk
        _ < (p : ℕ) ^ (k + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k)
    · rintro ⟨⟨hdm, hdA⟩, hdlt⟩
      refine ⟨?_, hdA⟩
      rcases (Nat.dvd_prime_pow hp).mp hdm with ⟨j, _, hdj⟩
      have hjk : j ≤ k := by
        by_contra hgt; push Not at hgt
        exact not_le_of_gt hdlt (hdj ▸ Nat.pow_le_pow_right hp.pos hgt)
      exact hdj ▸ Nat.pow_dvd_pow (p : ℕ) hjk
  rw [mem_practicalOf, isAPractical_iff, heq]
  exact hprac.inter_Iio (p ^ (k + 1))

/-- The set of `{2}`-practical positive integers is the set of odd positive integers. -/
theorem practicalOf_singleton_two : practicalOf ({2} : Set ℕ+) = {n : ℕ+ | Odd (n : ℕ)} := by
  ext n
  rw [mem_practicalOf, isAPractical_iff_inter_eq_empty_of_one_notMem (by simp), Set.mem_ofPred_eq]
  rw [Set.inter_singleton_eq_empty, mem_divisorsSet, PNat.dvd_iff, PNat.val_ofNat,
    ← Nat.not_even_iff_odd, even_iff_two_dvd]

/-- The set of odd positive integers coincides with `{2 * k - 1 | k : ℕ+}`. -/
theorem odd_set_eq_two_mul_sub_one :
    {n : ℕ+ | Odd (n : ℕ)} = {n : ℕ+ | ∃ k : ℕ+, (n : ℕ) = 2 * (k : ℕ) - 1} := by
  ext n
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨⟨m + 1, by positivity⟩, by dsimp; omega⟩
  · rintro ⟨k, hk⟩
    refine ⟨(k : ℕ) - 1, ?_⟩
    have := k.pos
    omega

private lemma not_mem_practicalOf_of_odd_of_odd_prime_mem {A : Set ℕ+} {n p : ℕ+}
    (hn_odd : Odd (n : ℕ)) (hp_ge3 : 3 ≤ p) (hpdvd : p ∣ n) (hpA : p ∈ A) :
    n ∉ practicalOf A := by
  intro hn
  have hprac : IsPracticalSet (divisorsSet n ∩ A) := isAPractical_iff.mp (mem_practicalOf.mp hn)
  have hp_in : p ∈ divisorsSet n ∩ A := ⟨mem_divisorsSet.mpr hpdvd, hpA⟩
  have h1_in : (1 : ℕ+) ∈ divisorsSet n ∩ A := hprac.one_mem_of_nonempty ⟨p, hp_in⟩
  have hp_ne1 : p ≠ 1 := fun h ↦ absurd (h ▸ hp_ge3 : (3 : ℕ+) ≤ 1) (by decide)
  have h2_in : (2 : ℕ+) ∈ divisorsSet n ∩ A :=
    hprac.two_mem_of_nontrivial ⟨p, hp_in, 1, h1_in, hp_ne1⟩
  have h2_dvd : 2 ∣ (n : ℕ) := by
    simpa only [mem_divisorsSet, PNat.dvd_iff, PNat.val_ofNat] using h2_in.1
  exact (Nat.not_even_iff_odd.mpr hn_odd) (even_iff_two_dvd.mpr h2_dvd)

private lemma natAbs_finset_sum_le {ι : Type*} (s : Finset ι) (g : ι → ℤ) :
    (∑ i ∈ s, g i).natAbs ≤ ∑ i ∈ s, (g i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma poly_tail_natAbs_le (f : ℤ[X]) (m : ℤ) :
    (∑ i ∈ Finset.range f.natDegree, f.coeff i * m ^ i).natAbs ≤
      (∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs) *
        (max 1 m.natAbs) ^ (f.natDegree - 1) := by
  calc (∑ i ∈ Finset.range f.natDegree, f.coeff i * m ^ i).natAbs
    _ ≤ ∑ i ∈ Finset.range f.natDegree, (f.coeff i * m ^ i).natAbs :=
      natAbs_finset_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range f.natDegree,
          (f.coeff i).natAbs * (max 1 m.natAbs) ^ (f.natDegree - 1) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Int.natAbs_mul, Int.natAbs_pow]
      have hi_le : i ≤ f.natDegree - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
      refine Nat.mul_le_mul_left _ ?_
      calc m.natAbs ^ i ≤ (max 1 m.natAbs) ^ i := Nat.pow_le_pow_left (le_max_right _ _) i
        _ ≤ (max 1 m.natAbs) ^ (f.natDegree - 1) :=
          Nat.pow_le_pow_right (by omega) hi_le
    _ = (∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs) *
          (max 1 m.natAbs) ^ (f.natDegree - 1) := (Finset.sum_mul _ _ _).symm

private lemma poly_eval_split (f : ℤ[X]) (m : ℤ) :
    f.eval m = f.leadingCoeff * m ^ f.natDegree +
      ∑ i ∈ Finset.range f.natDegree, f.coeff i * m ^ i := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm, Polynomial.coeff_natDegree]

private lemma poly_eval_natAbs_ge_sq {f : ℤ[X]} (hdeg : 2 ≤ f.natDegree) (m : ℤ)
    (hm : ∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs < m.natAbs) :
    (m.natAbs - ∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs) ^ 2 ≤ (f.eval m).natAbs := by
  set C : ℕ := ∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs
  have hf0 : f ≠ 0 := by intro h; subst h; simp at hdeg
  have hlc : 1 ≤ f.leadingCoeff.natAbs :=
    Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf0)
  have hm1 : 1 ≤ m.natAbs := by omega
  have hmax : max 1 m.natAbs = m.natAbs := max_eq_right hm1
  have htail : (∑ i ∈ Finset.range f.natDegree, f.coeff i * m ^ i).natAbs ≤
      C * m.natAbs ^ (f.natDegree - 1) := by
    simpa only [hmax] using poly_tail_natAbs_le f m
  have hlead : m.natAbs * m.natAbs ^ (f.natDegree - 1) ≤
      (f.leadingCoeff * m ^ f.natDegree).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    have hpow : m.natAbs ^ f.natDegree = m.natAbs * m.natAbs ^ (f.natDegree - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hpow]
    exact Nat.le_mul_of_pos_left _ hlc
  have htri : (f.leadingCoeff * m ^ f.natDegree).natAbs ≤
      (f.eval m).natAbs + (∑ i ∈ Finset.range f.natDegree, f.coeff i * m ^ i).natAbs := by
    have heq : f.leadingCoeff * m ^ f.natDegree =
        f.eval m + -(∑ i ∈ Finset.range f.natDegree, f.coeff i * m ^ i) := by
      rw [poly_eval_split]; ring
    calc (f.leadingCoeff * m ^ f.natDegree).natAbs
      _ ≤ (f.eval m).natAbs + (-(∑ i ∈ Finset.range f.natDegree, f.coeff i * m ^ i)).natAbs := by
        rw [heq]; exact Int.natAbs_add_le _ _
      _ = (f.eval m).natAbs + (∑ i ∈ Finset.range f.natDegree, f.coeff i * m ^ i).natAbs := by
        rw [Int.natAbs_neg]
  have hdiff : (m.natAbs - C) * m.natAbs ^ (f.natDegree - 1) ≤ (f.eval m).natAbs := by
    rw [Nat.sub_mul]
    omega
  have hpow_ge : m.natAbs - C ≤ m.natAbs ^ (f.natDegree - 1) := by
    calc m.natAbs - C ≤ m.natAbs := Nat.sub_le _ _
      _ = m.natAbs ^ 1 := (pow_one _).symm
      _ ≤ m.natAbs ^ (f.natDegree - 1) := Nat.pow_le_pow_right hm1 (by omega)
  calc (m.natAbs - C) ^ 2 = (m.natAbs - C) * (m.natAbs - C) := sq _
    _ ≤ (m.natAbs - C) * m.natAbs ^ (f.natDegree - 1) := Nat.mul_le_mul_left _ hpow_ge
    _ ≤ (f.eval m).natAbs := hdiff

private lemma absNorm_asIdeal_rat_injective :
    Function.Injective
      (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm v.asIdeal) := by
  intro v w h
  dsimp only at h
  apply IsDedekindDomain.HeightOneSpectrum.ext
  rw [Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator v,
    Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator w,
    ← Rat.HeightOneSpectrum.absNorm_asIdeal v, ← Rat.HeightOneSpectrum.absNorm_asIdeal w, h]

private lemma hasNaturalDensity_zero_polyImagePrimes {f : ℤ[X]} (hdeg : 2 ≤ f.natDegree) :
    NumberField.Set.HasNaturalDensity
      {v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) |
        ∃ m : ℤ, f.eval m = (Ideal.absNorm v.asIdeal : ℤ)} 0 := by
  classical
  set S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :=
    {v | ∃ m : ℤ, f.eval m = (Ideal.absNorm v.asIdeal : ℤ)}
  set C : ℕ := ∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs
  rw [NumberField.Set.hasNaturalDensity_zero_iff_isLittleO]
  have hbound : ∀ x : ℝ, 0 ≤ x →
      ‖TauCeti.primeCount ℚ S x‖ ≤ ((2 * C + 1 : ℕ) : ℝ) + 2 * Real.sqrt x := by
    intro x hx
    rw [Real.norm_of_nonneg (TauCeti.primeCount_nonneg S x), TauCeti.primeCount_eq_card]
    set K : ℕ := C + Nat.sqrt ⌊x⌋₊
    set F : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :=
      (TauCeti.primesLE ℚ x).filter (· ∈ S)
    have hcard : F.card ≤ (Finset.Icc (-(K : ℤ)) (K : ℤ)).card := by
      have hex : ∀ v ∈ F, ∃ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          f.eval m = (Ideal.absNorm v.asIdeal : ℤ) := by
        intro v hv
        have hv_le : (Ideal.absNorm v.asIdeal : ℝ) ≤ x := by
          simpa only [TauCeti.primesLE, TauCeti.mem_normLE] using (Finset.mem_filter.mp hv).1
        have hv_nat : Ideal.absNorm v.asIdeal ≤ ⌊x⌋₊ := Nat.le_floor hv_le
        rcases (Finset.mem_filter.mp hv).2 with ⟨m, hm⟩
        refine ⟨m, Finset.mem_Icc.mpr ?_, hm⟩
        have hm_abs : m.natAbs ≤ K := by
          by_cases hC : m.natAbs ≤ C
          · omega
          · push Not at hC
            have hsq := poly_eval_natAbs_ge_sq hdeg m hC
            have heval_abs : (f.eval m).natAbs = Ideal.absNorm v.asIdeal := by
              rw [hm, Int.natAbs_natCast]
            have hsq_le : (m.natAbs - C) ^ 2 ≤ ⌊x⌋₊ := by
              calc (m.natAbs - C) ^ 2 ≤ (f.eval m).natAbs := hsq
                _ = Ideal.absNorm v.asIdeal := heval_abs
                _ ≤ ⌊x⌋₊ := hv_nat
            have hsub_le : m.natAbs - C ≤ Nat.sqrt ⌊x⌋₊ :=
              Nat.le_sqrt.mpr (by simpa only [sq] using hsq_le)
            omega
        omega
      choose g hg_mem hg_eval using hex
      refine Finset.card_le_card_of_injOn (fun v ↦ if hv : v ∈ F then g v hv else 0)
        (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_)
      · have hv' : v ∈ F := Finset.mem_coe.mp hv
        simpa [hv'] using hg_mem v hv'
      · have hv₁' : v₁ ∈ F := Finset.mem_coe.mp hv₁
        have hv₂' : v₂ ∈ F := Finset.mem_coe.mp hv₂
        simp only [hv₁', hv₂', ↓reduceDIte] at heq
        have hnorm : (Ideal.absNorm v₁.asIdeal : ℤ) = (Ideal.absNorm v₂.asIdeal : ℤ) := by
          rw [← hg_eval v₁ hv₁', ← hg_eval v₂ hv₂', heq]
        exact absNorm_asIdeal_rat_injective (Int.ofNat.inj hnorm)
    have hIcc_card : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
      rw [Int.card_Icc]; omega
    have hsqrt_le : (Nat.sqrt ⌊x⌋₊ : ℝ) ≤ Real.sqrt x := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) hx, ← Nat.cast_pow, sq]
      exact (Nat.cast_le.mpr (Nat.sqrt_le ⌊x⌋₊)).trans (Nat.floor_le hx)
    have hF_nat : F.card ≤ 2 * C + 1 + 2 * Nat.sqrt ⌊x⌋₊ := by omega
    calc (F.card : ℝ)
      _ ≤ ((2 * C + 1 + 2 * Nat.sqrt ⌊x⌋₊ : ℕ) : ℝ) := Nat.cast_le.mpr hF_nat
      _ = ((2 * C + 1 : ℕ) : ℝ) + 2 * (Nat.sqrt ⌊x⌋₊ : ℝ) := by push_cast; ring
      _ ≤ ((2 * C + 1 : ℕ) : ℝ) + 2 * Real.sqrt x := by linarith
  have hO : TauCeti.primeCount ℚ S =O[atTop]
      fun x : ℝ ↦ ((2 * C + 1 : ℕ) : ℝ) + 2 * Real.sqrt x := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    have hnn : 0 ≤ ((2 * C + 1 : ℕ) : ℝ) + 2 * Real.sqrt x := by positivity
    rw [one_mul, Real.norm_of_nonneg hnn]
    exact hbound x hx
  have hlo : (fun x : ℝ ↦ ((2 * C + 1 : ℕ) : ℝ) + 2 * Real.sqrt x) =o[atTop]
      fun x : ℝ ↦ x / Real.log x := by
    have hlog : Real.log =o[atTop] fun x : ℝ ↦ x ^ (1 / 2 : ℝ) :=
      isLittleO_log_rpow_atTop (by norm_num)
    have h1 : (fun _ : ℝ ↦ ((2 * C + 1 : ℕ) : ℝ)) =o[atTop] fun x : ℝ ↦ x / Real.log x := by
      rw [Asymptotics.isLittleO_iff_tendsto']
      · have hlim : Tendsto (fun x : ℝ ↦ ((2 * C + 1 : ℕ) : ℝ) * (Real.log x / x)) atTop
            (𝓝 (((2 * C + 1 : ℕ) : ℝ) * 0)) := by
          refine Tendsto.const_mul _ ?_
          have hlog1 := (isLittleO_log_rpow_atTop (r := 1) (by norm_num)).tendsto_div_nhds_zero
          refine hlog1.congr' ?_
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
          simp [Real.rpow_one]
        rw [mul_zero] at hlim
        refine hlim.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
        have hlog_ne : Real.log x ≠ 0 := (Real.log_pos hx).ne'
        field_simp
      · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx h0
        exfalso
        exact (div_pos (by linarith) (Real.log_pos hx)).ne' h0
    have h2 : (fun x : ℝ ↦ 2 * Real.sqrt x) =o[atTop] fun x : ℝ ↦ x / Real.log x := by
      rw [Asymptotics.isLittleO_iff_tendsto']
      · have hlim : Tendsto (fun x : ℝ ↦ 2 * (Real.log x / x ^ (1 / 2 : ℝ))) atTop (𝓝 (2 * 0)) :=
          Tendsto.const_mul 2 hlog.tendsto_div_nhds_zero
        rw [mul_zero] at hlim
        refine hlim.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
        have hx0 : 0 < x := by linarith
        rw [Real.sqrt_eq_rpow]
        have hmul : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
          rw [← Real.rpow_add hx0]; norm_num
        have hpow_ne : x ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
        have hlog_ne : Real.log x ≠ 0 := (Real.log_pos hx).ne'
        field_simp
        nlinarith [hmul]
      · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx h0
        exfalso
        exact (div_pos (by linarith) (Real.log_pos hx)).ne' h0
    exact h1.add h2
  exact hO.trans_isLittleO hlo

private lemma exists_monic_irred_factor_scaled {f : ℤ[X]} (hdeg : 2 ≤ f.natDegree) :
    ∃ g : ℤ[X], g.Monic ∧ g.discr ≠ 0 ∧ 1 ≤ g.natDegree ∧
      ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ f.leadingCoeff) →
        (∃ r : ZMod p, (g.map (Int.castRingHom (ZMod p))).IsRoot r) →
        ∃ m : ℤ, (p : ℤ) ∣ f.eval m := by
  set d : ℕ := f.natDegree
  set a : ℤ := f.leadingCoeff
  have hf0 : f ≠ 0 := by intro h; subst h; simp [d] at hdeg
  have ha0 : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  let F : ℤ[X] :=
    Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.C (f.coeff i * a ^ (d - 1 - i)) * X ^ i
  have hsum_deg : (∑ i ∈ Finset.range d,
      Polynomial.C (f.coeff i * a ^ (d - 1 - i)) * X ^ i).natDegree < d := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun i hi ↦ ?_⟩
    have hid : i < d := Finset.mem_range.mp hi
    exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) hid
  have hF_monic : F.Monic :=
    (Polynomial.monic_X_pow d).add_of_left (Polynomial.degree_lt_degree (by
      rwa [Polynomial.natDegree_X_pow]))
  have hF_deg : F.natDegree = d := by
    have hlt : (∑ i ∈ Finset.range d,
        Polynomial.C (f.coeff i * a ^ (d - 1 - i)) * X ^ i).natDegree <
        (Polynomial.X ^ d : ℤ[X]).natDegree := by
      rwa [Polynomial.natDegree_X_pow]
    have h := Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt
    rwa [Polynomial.natDegree_X_pow] at h
  have hF_eval : ∀ x : ℤ, F.eval (a * x) = a ^ (d - 1) * f.eval x := by
    intro x
    change (Polynomial.evalRingHom (a * x)) F = _
    dsimp only [F]
    rw [map_add, map_pow, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_X]
    rw [poly_eval_split, mul_add]
    congr 1
    · rw [mul_pow, ← mul_assoc, show f.leadingCoeff = a from rfl, show f.natDegree = d from rfl,
        ← pow_succ, Nat.sub_add_cancel (by omega)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hid : i ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
      rw [Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, mul_pow]
      have hexp : a ^ (d - 1 - i) * a ^ i = a ^ (d - 1) := by
        rw [← pow_add, Nat.sub_add_cancel hid]
      calc f.coeff i * a ^ (d - 1 - i) * (a ^ i * x ^ i)
        _ = f.coeff i * (a ^ (d - 1 - i) * a ^ i) * x ^ i := by ring
        _ = f.coeff i * a ^ (d - 1) * x ^ i := by rw [hexp]
        _ = a ^ (d - 1) * (f.coeff i * x ^ i) := by ring
  have hF_not_unit : ¬ IsUnit F := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hF_ne0 : F ≠ 0 := hF_monic.ne_zero
  rcases WfDvdMonoid.exists_irreducible_factor hF_not_unit hF_ne0 with ⟨q, hq_irred, hq_dvd⟩
  have hq_lc_unit : IsUnit q.leadingCoeff := by
    rcases hq_dvd with ⟨r, hr⟩
    have hlc : q.leadingCoeff * r.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hr, hF_monic.leadingCoeff]
    exact IsUnit.of_mul_eq_one r.leadingCoeff hlc
  have hlift : ∀ g : ℤ[X], g ∣ F → ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ f.leadingCoeff) →
      (∃ r : ZMod p, (g.map (Int.castRingHom (ZMod p))).IsRoot r) →
      ∃ m : ℤ, (p : ℤ) ∣ f.eval m := by
    intro g hg_dvd p hp hpndvd ⟨r, hr⟩
    have : Fact p.Prime := ⟨hp⟩
    have hF_root : (F.map (Int.castRingHom (ZMod p))).IsRoot r := by
      rcases hg_dvd with ⟨s, hs⟩
      rw [hs, Polynomial.IsRoot, Polynomial.map_mul, Polynomial.eval_mul, hr, zero_mul]
    have ha_ne : (a : ZMod p) ≠ 0 := fun h0 ↦
      hpndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
    set x : ZMod p := (a : ZMod p)⁻¹ * r
    set m : ℤ := (x.val : ℤ)
    have hm_cast : (m : ZMod p) = x := by simp [m]
    have ham_cast : ((a * m : ℤ) : ZMod p) = r := by
      rw [Int.cast_mul, hm_cast, mul_inv_cancel_left₀ ha_ne]
    have hF_zero : ((F.eval (a * m) : ℤ) : ZMod p) = 0 := by
      change (Int.castRingHom (ZMod p)) (F.eval (a * m)) = 0
      rw [← Polynomial.eval_map_apply, eq_intCast, ham_cast]
      exact hF_root
    rw [hF_eval, Int.cast_mul, Int.cast_pow] at hF_zero
    have hf_zero : ((f.eval m : ℤ) : ZMod p) = 0 :=
      (mul_eq_zero.mp hF_zero).resolve_left (pow_ne_zero _ ha_ne)
    exact ⟨m, (ZMod.intCast_zmod_eq_zero_iff_dvd (f.eval m) p).mp hf_zero⟩
  have hdeg_pos : ∀ g : ℤ[X], Irreducible g → g.Monic → 1 ≤ g.natDegree := by
    intro g hg_irr hg_mon
    by_contra h0
    have hdeg0 : g.natDegree = 0 := by omega
    have hg1 : g = 1 := by
      have hc := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hlc : g.coeff 0 = 1 := by
        rw [← hdeg0, Polynomial.coeff_natDegree, hg_mon.leadingCoeff]
      rw [hc, hlc, map_one]
    exact hg_irr.not_isUnit (hg1 ▸ isUnit_one)
  rcases Int.isUnit_iff.mp hq_lc_unit with hlc1 | hlc_neg1
  · exact ⟨q, hlc1, hq_irred.squarefree.discr_ne_zero, hdeg_pos q hq_irred hlc1,
      hlift q hq_dvd⟩
  · have hneg_irred : Irreducible (-q) :=
      (Associated.irreducible ⟨-1, by simp⟩ hq_irred)
    have hneg_monic : (-q).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, hlc_neg1, neg_neg]
    exact ⟨-q, hneg_monic, hneg_irred.squarefree.discr_ne_zero, hdeg_pos (-q) hneg_irred hneg_monic,
      hlift (-q) (neg_dvd.mpr hq_dvd)⟩

private lemma exists_odd_prime_dvd_poly_notMem_image {f : ℤ[X]} (hdeg : 2 ≤ f.natDegree) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ (∀ m : ℤ, f.eval m ≠ (p : ℤ)) ∧
      ∃ m₂ : ℤ, (p : ℤ) ∣ f.eval m₂ := by
  rcases exists_monic_irred_factor_scaled hdeg with ⟨g, hg_monic, hg_discr, hg_deg, hg_lift⟩
  set S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :=
    g.factorDegreesPrimeSet (Multiset.replicate g.natDegree 1)
  set δ : ℝ := 1 / (Nat.card (g.map (Int.castRingHom ℚ)).Gal : ℝ)
  have hS_dens : NumberField.Set.HasNaturalDensity S δ :=
    Polynomial.hasNaturalDensity_factorDegreesPrimeSet_replicate_one hg_monic hg_discr
  have hδ_pos : 0 < δ := one_div_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)
  set Bad : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :=
    {v | Ideal.absNorm v.asIdeal = 2 ∨ (Ideal.absNorm v.asIdeal : ℤ) ∣ f.leadingCoeff}
  have hBad_fin : Bad.Finite := by
    have hf0 : f ≠ 0 := by intro h; subst h; simp at hdeg
    have hlc0 : f.leadingCoeff.natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf0)
    have hU : ({2} ∪ (f.leadingCoeff.natAbs.divisors : Set ℕ)).Finite :=
      (Set.finite_singleton 2).union (Finset.finite_toSet _)
    refine hU.preimage (absNorm_asIdeal_rat_injective.injOn) |>.subset fun v hv ↦ ?_
    rcases hv with h2 | hdvd
    · exact Or.inl h2
    · refine Or.inr (Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨?_, hlc0⟩))
      exact Int.ofNat_dvd_left.mp hdvd
  set Img : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :=
    {v | ∃ m : ℤ, f.eval m = (Ideal.absNorm v.asIdeal : ℤ)}
  have hBad_dens : NumberField.Set.HasNaturalDensity Bad 0 :=
    NumberField.Set.hasNaturalDensity_of_finite hBad_fin
  have hImg_dens : NumberField.Set.HasNaturalDensity Img 0 :=
    hasNaturalDensity_zero_polyImagePrimes hdeg
  have hUnion_dens : NumberField.Set.HasNaturalDensity (Bad ∪ Img) 0 := by
    have hEq : Bad ∪ Img = Bad ∪ (Img \ Bad) := (Set.union_sdiff_self).symm
    rw [hEq, show (0 : ℝ) = 0 + 0 by ring]
    exact hBad_dens.union (hImg_dens.zero_of_subset Set.sdiff_subset) disjoint_sdiff_self_right
  have hnot_sub : ¬ S ⊆ Bad ∪ Img := by
    intro hsub
    have h0 := hUnion_dens.zero_of_subset hsub
    exact hδ_pos.ne' (hS_dens.unique h0)
  rcases Set.not_subset.mp hnot_sub with ⟨v, hvS, hvNot⟩
  set p : ℕ := Ideal.absNorm v.asIdeal
  have hp : p.Prime := (Rat.HeightOneSpectrum.instFactPrimeAbsNormAsIdeal v).out
  have hp_ne2 : p ≠ 2 := fun h2 ↦ hvNot (Or.inl (Or.inl h2))
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_ndvd : ¬ ((p : ℤ) ∣ f.leadingCoeff) := fun hd ↦ hvNot (Or.inl (Or.inr hd))
  have hp_notImg : ∀ m : ℤ, f.eval m ≠ (p : ℤ) := fun m hm ↦ hvNot (Or.inr ⟨m, hm⟩)
  have hv_root : v ∈ g.modRootPrimeSet := by
    rw [Polynomial.mem_modRootPrimeSet_iff_one_mem_factorDegrees hg_monic]
    have hfd := Polynomial.mem_factorDegreesPrimeSet_iff.mp hvS
    rw [hfd, Multiset.mem_replicate]
    exact ⟨by omega, rfl⟩
  rcases Polynomial.mem_modRootPrimeSet_iff.mp hv_root with ⟨r, hr⟩
  rcases hg_lift p hp hp_ndvd ⟨r, hr⟩ with ⟨m₂, hm₂⟩
  exact ⟨p, hp, hp3, hp_notImg, m₂, hm₂⟩

private lemma poly_eval_modEq {f : ℤ[X]} {x y m : ℤ} (h : x ≡ y [ZMOD m]) :
    f.eval x ≡ f.eval y [ZMOD m] := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  have hsum : ∀ s : Finset ℕ,
      (∑ i ∈ s, f.coeff i * x ^ i) ≡ (∑ i ∈ s, f.coeff i * y ^ i) [ZMOD m] := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Int.ModEq.refl]
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat]
      exact ((Int.ModEq.refl _).mul (h.pow a)).add ih
  exact hsum _

private lemma poly_pos_of_large_pos {f : ℤ[X]} (hdeg : 1 ≤ f.natDegree) (hlc : 0 < f.leadingCoeff)
    (m : ℤ) (hm : ((∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs : ℕ) : ℤ) < m) :
    0 < f.eval m := by
  set C : ℕ := ∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs
  have hm_pos : 0 < m := by omega
  have hm_abs : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_pos.le
  have hmax : max 1 m.natAbs = m.natAbs := max_eq_right (by omega)
  have htail_nat : (∑ i ∈ Finset.range f.natDegree, f.coeff i * m ^ i).natAbs ≤
      C * m.natAbs ^ (f.natDegree - 1) := by
    simpa only [hmax] using poly_tail_natAbs_le f m
  have htail : -((C : ℤ) * m ^ (f.natDegree - 1)) ≤
      ∑ i ∈ Finset.range f.natDegree, f.coeff i * m ^ i := by
    have habs : |∑ i ∈ Finset.range f.natDegree, f.coeff i * m ^ i| ≤
        (C : ℤ) * m ^ (f.natDegree - 1) := by
      rw [← Int.natCast_natAbs]
      calc ((∑ i ∈ Finset.range f.natDegree, f.coeff i * m ^ i).natAbs : ℤ)
        _ ≤ ((C * m.natAbs ^ (f.natDegree - 1) : ℕ) : ℤ) := Nat.cast_le.mpr htail_nat
        _ = (C : ℤ) * (m.natAbs : ℤ) ^ (f.natDegree - 1) := by push_cast; ring
        _ = (C : ℤ) * m ^ (f.natDegree - 1) := by rw [hm_abs]
    exact neg_le_of_abs_le habs
  have hlead : m * m ^ (f.natDegree - 1) ≤ f.leadingCoeff * m ^ f.natDegree := by
    have hpow : m ^ f.natDegree = m * m ^ (f.natDegree - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hdeg]
    rw [hpow]
    have hpow_pos : 0 ≤ m * m ^ (f.natDegree - 1) := by positivity
    nlinarith
  rw [poly_eval_split]
  have hpow_pos : 0 < m ^ (f.natDegree - 1) := pow_pos hm_pos _
  have hdiff : (C : ℤ) * m ^ (f.natDegree - 1) < m * m ^ (f.natDegree - 1) :=
    mul_lt_mul_of_pos_right hm hpow_pos
  linarith

private lemma poly_neg_of_large_pos {f : ℤ[X]} (hdeg : 1 ≤ f.natDegree) (hlc : f.leadingCoeff < 0)
    (m : ℤ) (hm : ((∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs : ℕ) : ℤ) < m) :
    f.eval m < 0 := by
  have hpos : 0 < (-f).eval m := by
    refine poly_pos_of_large_pos (by rwa [Polynomial.natDegree_neg]) ?_ m ?_
    · rw [Polynomial.leadingCoeff_neg]; omega
    · simpa only [Polynomial.natDegree_neg, Polynomial.coeff_neg, Int.natAbs_neg] using hm
  rw [Polynomial.eval_neg] at hpos
  omega

private lemma poly_tail_abs_le_of_neg (f : ℤ[X]) (m : ℤ) (hm : m < 0) :
    |∑ i ∈ Finset.range f.natDegree, f.coeff i * m ^ i| ≤
      ((∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs : ℕ) : ℤ) *
        (-m) ^ (f.natDegree - 1) := by
  have hm_abs : (m.natAbs : ℤ) = -m := by omega
  have hmax : max 1 m.natAbs = m.natAbs := max_eq_right (by omega)
  have htail_nat := poly_tail_natAbs_le f m
  rw [hmax] at htail_nat
  rw [← Int.natCast_natAbs]
  calc ((∑ i ∈ Finset.range f.natDegree, f.coeff i * m ^ i).natAbs : ℤ)
    _ ≤ (((∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs) *
          m.natAbs ^ (f.natDegree - 1) : ℕ) : ℤ) := Nat.cast_le.mpr htail_nat
    _ = ((∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs : ℕ) : ℤ) *
          (m.natAbs : ℤ) ^ (f.natDegree - 1) := by push_cast; ring
    _ = _ := by rw [hm_abs]

private lemma poly_pos_of_large_neg_odd {f : ℤ[X]} (hdeg : 1 ≤ f.natDegree)
    (hodd : Odd f.natDegree) (hlc : f.leadingCoeff < 0) (m : ℤ)
    (hm : m < -((∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs : ℕ) : ℤ)) :
    0 < f.eval m := by
  set C : ℕ := ∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs
  have hm_neg : m < 0 := by omega
  have hu_pos : 0 < -m := by omega
  have htail := neg_le_of_abs_le (poly_tail_abs_le_of_neg f m hm_neg)
  have hpow_neg : m ^ f.natDegree = -((-m) ^ f.natDegree) := by
    have := hodd.neg_pow (-m)
    simpa only [neg_neg] using this
  have hlead : (-m) * (-m) ^ (f.natDegree - 1) ≤ f.leadingCoeff * m ^ f.natDegree := by
    rw [hpow_neg]
    have hpow : (-m) ^ f.natDegree = (-m) * (-m) ^ (f.natDegree - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hdeg]
    rw [hpow]
    have hnn : 0 ≤ (-m) * (-m) ^ (f.natDegree - 1) := by positivity
    nlinarith
  rw [poly_eval_split]
  have hpow_pos : 0 < (-m) ^ (f.natDegree - 1) := pow_pos hu_pos _
  have hdiff : (C : ℤ) * (-m) ^ (f.natDegree - 1) < (-m) * (-m) ^ (f.natDegree - 1) :=
    mul_lt_mul_of_pos_right (by omega) hpow_pos
  linarith

private lemma poly_neg_of_large_neg_even {f : ℤ[X]} (hdeg : 1 ≤ f.natDegree)
    (heven : Even f.natDegree) (hlc : f.leadingCoeff < 0) (m : ℤ)
    (hm : m < -((∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs : ℕ) : ℤ)) :
    f.eval m < 0 := by
  set C : ℕ := ∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs
  have hm_neg : m < 0 := by omega
  have hu_pos : 0 < -m := by omega
  have htail := le_of_abs_le (poly_tail_abs_le_of_neg f m hm_neg)
  have hpow_even : m ^ f.natDegree = (-m) ^ f.natDegree := by
    have := heven.neg_pow (-m)
    simpa only [neg_neg] using this
  have hlead : f.leadingCoeff * m ^ f.natDegree ≤ -((-m) * (-m) ^ (f.natDegree - 1)) := by
    rw [hpow_even]
    have hpow : (-m) ^ f.natDegree = (-m) * (-m) ^ (f.natDegree - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hdeg]
    rw [hpow]
    have hnn : 0 ≤ (-m) * (-m) ^ (f.natDegree - 1) := by positivity
    nlinarith
  rw [poly_eval_split]
  have hpow_pos : 0 < (-m) ^ (f.natDegree - 1) := pow_pos hu_pos _
  have hdiff : (C : ℤ) * (-m) ^ (f.natDegree - 1) < (-m) * (-m) ^ (f.natDegree - 1) :=
    mul_lt_mul_of_pos_right (by omega) hpow_pos
  linarith

private lemma exists_crt_int_two_odd_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (m₁ m₂ : ℤ) :
    ∃ m₀ : ℤ, m₀ ≡ m₁ [ZMOD 2] ∧ m₀ ≡ m₂ [ZMOD (p : ℤ)] := by
  have hcop : Nat.Coprime 2 p := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2p ↦ by
    have := (hp.eq_one_or_self_of_dvd 2 h2p).resolve_left (by decide)
    omega
  set a₁ : ℕ := (m₁ % 2).toNat
  set a₂ : ℕ := (m₂ % (p : ℤ)).toNat
  have ha₁ : (a₁ : ℤ) ≡ m₁ [ZMOD 2] := by
    have hnn : 0 ≤ m₁ % 2 := Int.emod_nonneg m₁ (by decide)
    rw [Int.toNat_of_nonneg hnn]
    exact Int.mod_modEq m₁ 2
  have ha₂ : (a₂ : ℤ) ≡ m₂ [ZMOD (p : ℤ)] := by
    have hnn : 0 ≤ m₂ % (p : ℤ) := Int.emod_nonneg m₂ (by positivity)
    rw [Int.toNat_of_nonneg hnn]
    exact Int.mod_modEq m₂ (p : ℤ)
  set c := Nat.chineseRemainder hcop a₁ a₂
  refine ⟨(c.1 : ℤ), ?_, ?_⟩
  · exact (Int.natCast_modEq_iff.mpr c.2.1).trans ha₁
  · exact (Int.natCast_modEq_iff.mpr c.2.2).trans ha₂

/-- Theorem (`main.tex` lines 544–546): let `f : ℤ[X]` and let `B : Set ℕ+` be an infinite set of
the form `f(ℤ) ∩ ℕ+` or `f(ℕ+) ∩ ℕ+`. Then `B ∈ Set.range practicalOf` if and only if
`B = Set.univ` or `B = {n : ℕ+ | Odd (n : ℕ)}`. -/
theorem mem_range_practicalOf_of_polynomial_image_iff {f : ℤ[X]} {B : Set ℕ+}
    (hB : B = {n : ℕ+ | ∃ x : ℤ, f.eval x = (n : ℤ)} ∨
      B = {n : ℕ+ | ∃ x : ℕ+, f.eval (x : ℤ) = (n : ℤ)})
    (hinf : B.Infinite) :
    B ∈ Set.range practicalOf ↔ B = Set.univ ∨ B = {n : ℕ+ | Odd (n : ℕ)} := by
  constructor
  · rintro ⟨A, hA⟩
    have h1B : (1 : ℕ+) ∈ B := hA ▸ one_mem_practicalOf A
    by_cases hdeg0 : f.natDegree = 0
    · exfalso
      have hconst : ∀ x : ℤ, f.eval x = f.coeff 0 := fun x ↦ by
        conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
        simp
      have hsub : B ⊆ {n : ℕ+ | (n : ℤ) = f.coeff 0} := fun n hn ↦ by
        rcases hB with rfl | rfl
        · rcases hn with ⟨x, hx⟩; exact hx.symm.trans (hconst x)
        · rcases hn with ⟨x, hx⟩; exact hx.symm.trans (hconst x)
      have hfin : ({n : ℕ+ | (n : ℤ) = f.coeff 0} : Set ℕ+).Finite :=
        (Set.finite_singleton (f.coeff 0)).preimage
          (fun a _ b _ h ↦ PNat.eq (Int.ofNat.inj h))
      exact hinf (hfin.subset hsub)
    · by_cases hdeg1 : f.natDegree = 1
      · set a : ℤ := f.coeff 1
        set c : ℤ := f.coeff 0
        have ha0 : a ≠ 0 := by
          simpa only [a, ← hdeg1, Polynomial.coeff_natDegree] using
            Polynomial.leadingCoeff_ne_zero.mpr (by intro hf0; subst hf0; simp at hdeg1)
        have hlin : ∀ x : ℤ, f.eval x = a * x + c := fun x ↦ by
          rw [Polynomial.eval_eq_sum_range, hdeg1]
          simp [Finset.sum_range_succ, a, c, add_comm]
        set q : ℕ := a.natAbs
        have hq_pos : 1 ≤ q := Int.natAbs_pos.mpr ha0
        have hB_ap : B = {n : ℕ+ | q ∣ (n : ℕ) - 1} := by
          rcases hB with rfl | rfl
          · rcases h1B with ⟨x₀, hx₀⟩
            rw [hlin, PNat.one_coe, Nat.cast_one] at hx₀
            ext n
            simp only [Set.mem_ofPred_eq]
            constructor
            · rintro ⟨x, hx⟩
              rw [hlin] at hx
              have hdvd : a ∣ (((n : ℕ) - 1 : ℕ) : ℤ) := by
                refine ⟨x - x₀, ?_⟩
                have hpos := n.pos
                have : (((n : ℕ) - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
                rw [this]; linarith
              simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdvd
            · rintro ⟨t, ht⟩
              have hpos := n.pos
              have hnt : (n : ℤ) - 1 = (q : ℤ) * (t : ℤ) := by
                have h1 : ((n : ℕ) : ℤ) - 1 = (((n : ℕ) - 1 : ℕ) : ℤ) := by omega
                rw [h1, ht]; push_cast; ring
              rcases le_or_gt 0 a with ha_pos | ha_neg
              · have haq : a = (q : ℤ) := (Int.natAbs_of_nonneg ha_pos).symm
                refine ⟨x₀ + (t : ℤ), ?_⟩
                rw [hlin]; nlinarith
              · have haq : a = -(q : ℤ) := by omega
                refine ⟨x₀ - (t : ℤ), ?_⟩
                rw [hlin]; nlinarith
          · have ha_pos : 0 < a := by
              by_contra hle; push Not at hle
              have hneg : a < 0 := lt_of_le_of_ne hle ha0
              have hsub : {n : ℕ+ | ∃ x : ℕ+, f.eval (x : ℤ) = (n : ℤ)} ⊆
                  Set.Iic (⟨c.natAbs + 1, by positivity⟩ : ℕ+) := by
                rintro n ⟨x, hx⟩
                rw [hlin] at hx
                change (n : ℕ) ≤ c.natAbs + 1
                have hxpos : (1 : ℤ) ≤ (x : ℤ) := by exact_mod_cast x.pos
                have : (n : ℤ) ≤ c := by nlinarith
                omega
              exact hinf ((Set.finite_Iic _).subset hsub)
            have haq : a = (q : ℤ) := (Int.natAbs_of_nonneg ha_pos.le).symm
            rcases h1B with ⟨x₀, hx₀⟩
            rw [hlin, PNat.one_coe, Nat.cast_one] at hx₀
            ext n
            simp only [Set.mem_ofPred_eq]
            constructor
            · rintro ⟨x, hx⟩
              rw [hlin] at hx
              have hge : (x₀ : ℕ) ≤ (x : ℕ) := by
                have hn1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast n.pos
                by_contra hlt; push Not at hlt
                have hltZ : (x : ℤ) < (x₀ : ℤ) := by exact_mod_cast hlt
                nlinarith
              refine ⟨(x : ℕ) - (x₀ : ℕ), ?_⟩
              have hn1 := n.pos
              have hdiff : ((n : ℕ) : ℤ) - 1 = (q : ℤ) * (((x : ℕ) - (x₀ : ℕ) : ℕ) : ℤ) := by
                rw [Nat.cast_sub hge]; nlinarith
              have hcast : (((n : ℕ) - 1 : ℕ) : ℤ) = ((q * ((x : ℕ) - (x₀ : ℕ)) : ℕ) : ℤ) := by
                push_cast; omega
              exact Int.ofNat.inj hcast
            · rintro ⟨t, ht⟩
              refine ⟨⟨(x₀ : ℕ) + t, by have := x₀.pos; omega⟩, ?_⟩
              rw [hlin]
              have hn1 := n.pos
              have hnt : (n : ℤ) - 1 = (q : ℤ) * (t : ℤ) := by
                have h1 : ((n : ℕ) : ℤ) - 1 = (((n : ℕ) - 1 : ℕ) : ℤ) := by omega
                rw [h1, ht]; push_cast; ring
              change a * (((x₀ : ℕ) + t : ℕ) : ℤ) + c = (n : ℤ)
              push_cast
              nlinarith
        rcases eq_or_lt_of_le hq_pos with hq1 | hq2
        · left
          rw [hB_ap, ← hq1]
          ext n; simp
        · rcases eq_or_lt_of_le (show 2 ≤ q by omega) with hq2eq | hq3
          · right
            rw [hB_ap, ← hq2eq]
            ext n
            simp only [Set.mem_ofPred_eq]
            have hn1 := n.pos
            constructor
            · rintro ⟨k, hk⟩; exact ⟨k, by omega⟩
            · rintro ⟨k, hk⟩; exact ⟨k, by omega⟩
          · exfalso
            have : NeZero q := ⟨by omega⟩
            have hunit : IsUnit (-1 : ZMod q) := isUnit_one.neg
            rcases Nat.forall_exists_prime_gt_and_eq_mod (q := q) hunit 2 with
              ⟨p₀, hp₀_gt2, hp₀_prime, hp₀_mod⟩
            let p : ℕ+ := ⟨p₀, hp₀_prime.pos⟩
            have hp_prime : p.Prime := hp₀_prime
            have hp_ge3 : 3 ≤ p := by change 3 ≤ p₀; omega
            have hpval : (p : ℕ) = p₀ := rfl
            have hp_notB : p ∉ B := by
              rw [hB_ap, Set.mem_ofPred_eq, hpval]
              rintro ⟨t, ht⟩
              have hp1 : (p₀ : ZMod q) = 1 := by
                have hnat : p₀ = q * t + 1 := by omega
                rw [hnat]; push_cast; simp
              have h2zero : (2 : ZMod q) = 0 := by
                have h1 : (-1 : ZMod q) = 1 := hp₀_mod.symm.trans hp1
                calc (2 : ZMod q) = 1 - (-1) := by ring
                  _ = 1 - 1 := by rw [h1]
                  _ = 0 := sub_self 1
              have hq_dvd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2zero
              have hle2 : q ≤ 2 := Nat.le_of_dvd (by decide) hq_dvd2
              omega
            have hpA : p ∈ A := by
              have hnot : ¬ IsAPractical A p := fun h ↦ hp_notB (hA ▸ mem_practicalOf.mpr h)
              exact not_not.mp (mt (odd_prime_isAPractical_iff_notMem hp_prime hp_ge3).mpr hnot)
            have hp2_inB : p ^ 2 ∈ B := by
              rw [hB_ap, Set.mem_ofPred_eq, PNat.pow_coe, hpval]
              have hsq_mod : ((p₀ ^ 2 : ℕ) : ZMod q) = 1 := by
                push_cast; rw [hp₀_mod]; ring
              have hsub_zero : ((p₀ ^ 2 - 1 : ℕ) : ZMod q) = 0 := by
                have hge1 : 1 ≤ p₀ ^ 2 := by nlinarith
                rw [Nat.cast_sub hge1, hsq_mod, Nat.cast_one, sub_self]
              exact (ZMod.natCast_eq_zero_iff (p₀ ^ 2 - 1) q).mp hsub_zero
            have hp2_odd : Odd ((p ^ 2 : ℕ+) : ℕ) := by
              rw [PNat.pow_coe]
              exact (hp₀_prime.odd_of_ne_two (by omega)).pow
            exact not_mem_practicalOf_of_odd_of_odd_prime_mem hp2_odd hp_ge3
              (dvd_pow_self p (by decide)) hpA (hA ▸ hp2_inB)
      · exfalso
        have hdeg2 : 2 ≤ f.natDegree := by omega
        rcases exists_odd_prime_dvd_poly_notMem_image hdeg2 with
          ⟨p₀, hp₀_prime, hp₀_ge3, hp₀_notImg, m₂, hm₂⟩
        let p : ℕ+ := ⟨p₀, hp₀_prime.pos⟩
        have hp_prime : p.Prime := hp₀_prime
        have hp_ge3 : 3 ≤ p := hp₀_ge3
        have hp_notB : p ∉ B := by
          intro hpB
          rcases hB with rfl | rfl
          · rcases hpB with ⟨x, hx⟩; exact hp₀_notImg x hx
          · rcases hpB with ⟨x, hx⟩; exact hp₀_notImg (x : ℤ) hx
        have hpA : p ∈ A := by
          have hnot : ¬ IsAPractical A p := fun h ↦ hp_notB (hA ▸ mem_practicalOf.mpr h)
          exact not_not.mp (mt (odd_prime_isAPractical_iff_notMem hp_prime hp_ge3).mpr hnot)
        have hex_m₁ : ∃ m₁ : ℤ, f.eval m₁ = 1 := by
          rcases hB with rfl | rfl
          · rcases h1B with ⟨x, hx⟩; exact ⟨x, hx⟩
          · rcases h1B with ⟨x, hx⟩; exact ⟨(x : ℤ), hx⟩
        rcases hex_m₁ with ⟨m₁, hm₁⟩
        rcases exists_crt_int_two_odd_prime hp₀_prime hp₀_ge3 m₁ m₂ with ⟨m₀, hm₀_2, hm₀_p⟩
        set C : ℕ := ∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs
        have hf0 : f ≠ 0 := by intro h; subst h; simp at hdeg2
        have hlc0 : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
        have hstep_props : ∀ t : ℤ,
            let m := m₀ + (2 * (p₀ : ℤ)) * t
            f.eval m ≡ 1 [ZMOD 2] ∧ (p₀ : ℤ) ∣ f.eval m := fun t ↦ by
          dsimp
          constructor
          · have h2 : m₀ + (2 * (p₀ : ℤ)) * t ≡ m₁ [ZMOD 2] := by
              have : m₀ + (2 * (p₀ : ℤ)) * t ≡ m₀ [ZMOD 2] := by
                rw [Int.modEq_iff_dvd]; exact ⟨-((p₀ : ℤ) * t), by ring⟩
              exact this.trans hm₀_2
            exact hm₁ ▸ poly_eval_modEq h2
          · have hpmod : m₀ + (2 * (p₀ : ℤ)) * t ≡ m₂ [ZMOD (p₀ : ℤ)] := by
              have : m₀ + (2 * (p₀ : ℤ)) * t ≡ m₀ [ZMOD (p₀ : ℤ)] := by
                rw [Int.modEq_iff_dvd]; exact ⟨-(2 * t), by ring⟩
              exact this.trans hm₀_p
            have hev := poly_eval_modEq (f := f) hpmod
            exact (Int.modEq_zero_iff_dvd.mp (hev.trans (Int.modEq_zero_iff_dvd.mpr hm₂)))
        have hex_n : ∃ n : ℕ+, n ∈ B ∧ Odd (n : ℕ) ∧ p ∣ n := by
          rcases hB with rfl | rfl
          · rcases lt_or_gt_of_ne hlc0 with hlc_neg | hlc_pos
            · rcases Nat.even_or_odd f.natDegree with heven | hodd
              · exfalso
                have hfin_dom : ({x : ℤ | -(C : ℤ) ≤ x ∧ x ≤ (C : ℤ)} : Set ℤ).Finite :=
                  Set.finite_Icc (-(C : ℤ)) (C : ℤ)
                have hsub : {n : ℕ+ | ∃ x : ℤ, f.eval x = (n : ℤ)} ⊆
                    (fun x : ℤ ↦ (⟨max 1 (f.eval x).toNat, by omega⟩ : ℕ+)) ''
                      {x : ℤ | -(C : ℤ) ≤ x ∧ x ≤ (C : ℤ)} := by
                  rintro n ⟨x, hx⟩
                  have hx_bounds : -(C : ℤ) ≤ x ∧ x ≤ (C : ℤ) := by
                    refine ⟨?_, ?_⟩
                    · by_contra hlt; push Not at hlt
                      have := poly_neg_of_large_neg_even (by omega) heven hlc_neg x hlt
                      have := n.pos; omega
                    · by_contra hgt; push Not at hgt
                      have := poly_neg_of_large_pos (by omega) hlc_neg x hgt
                      have := n.pos; omega
                  refine ⟨x, hx_bounds, PNat.eq ?_⟩
                  dsimp; rw [hx, Int.toNat_natCast]
                  have := n.pos; omega
                exact hinf ((hfin_dom.image _).subset hsub)
              · set t : ℤ := -((m₀.natAbs + C + 1 : ℕ) : ℤ)
                set m : ℤ := m₀ + (2 * (p₀ : ℤ)) * t
                have hm_lt : m < -(C : ℤ) := by
                  dsimp [m, t]
                  have : (p₀ : ℤ) ≥ 3 := by exact_mod_cast hp₀_ge3
                  have h1 : -|m₀| ≤ m₀ := neg_abs_le m₀
                  have h2 : m₀ ≤ |m₀| := le_abs_self m₀
                  have h3 : (0 : ℤ) ≤ |m₀| := abs_nonneg m₀
                  push_cast
                  nlinarith
                have hpos : 0 < f.eval m :=
                  poly_pos_of_large_neg_odd (by omega) hodd hlc_neg m hm_lt
                let n : ℕ+ := ⟨(f.eval m).toNat, by omega⟩
                have hn_eq : (n : ℤ) = f.eval m := by
                  change ((f.eval m).toNat : ℤ) = f.eval m; exact Int.toNat_of_nonneg hpos.le
                have ⟨hmod2, hdvd_p⟩ := hstep_props t
                refine ⟨n, ⟨m, hn_eq.symm⟩, ?_, ?_⟩
                · rw [← hn_eq] at hmod2
                  have hoddZ : Odd (n : ℤ) := Int.odd_iff.mpr (by simpa [Int.ModEq] using hmod2)
                  exact_mod_cast hoddZ
                · rw [PNat.dvd_iff]; exact Int.ofNat_dvd.mp (hn_eq.symm ▸ hdvd_p)
            · set t : ℤ := ((m₀.natAbs + C + 1 : ℕ) : ℤ)
              set m : ℤ := m₀ + (2 * (p₀ : ℤ)) * t
              have hm_gt : (C : ℤ) < m := by
                dsimp [m, t]
                have : (p₀ : ℤ) ≥ 3 := by exact_mod_cast hp₀_ge3
                have h1 : -|m₀| ≤ m₀ := neg_abs_le m₀
                have h2 : m₀ ≤ |m₀| := le_abs_self m₀
                have h3 : (0 : ℤ) ≤ |m₀| := abs_nonneg m₀
                push_cast
                nlinarith
              have hpos : 0 < f.eval m := poly_pos_of_large_pos (by omega) hlc_pos m hm_gt
              let n : ℕ+ := ⟨(f.eval m).toNat, by omega⟩
              have hn_eq : (n : ℤ) = f.eval m := by
                change ((f.eval m).toNat : ℤ) = f.eval m; exact Int.toNat_of_nonneg hpos.le
              have ⟨hmod2, hdvd_p⟩ := hstep_props t
              refine ⟨n, ⟨m, hn_eq.symm⟩, ?_, ?_⟩
              · rw [← hn_eq] at hmod2
                have hoddZ : Odd (n : ℤ) := Int.odd_iff.mpr (by simpa [Int.ModEq] using hmod2)
                exact_mod_cast hoddZ
              · rw [PNat.dvd_iff]; exact Int.ofNat_dvd.mp (hn_eq.symm ▸ hdvd_p)
          · have hlc_pos : 0 < f.leadingCoeff := by
              by_contra hle; push Not at hle
              have hlc_neg : f.leadingCoeff < 0 := lt_of_le_of_ne hle hlc0
              have hsub : {n : ℕ+ | ∃ x : ℕ+, f.eval (x : ℤ) = (n : ℤ)} ⊆
                  (fun x : ℕ+ ↦ (⟨max 1 (f.eval (x : ℤ)).toNat, by omega⟩ : ℕ+)) ''
                    Set.Iic (⟨C + 1, by positivity⟩ : ℕ+) := by
                rintro n ⟨x, hx⟩
                have hx_le : (x : ℕ) ≤ C + 1 := by
                  by_contra hgt; push Not at hgt
                  have hgtZ : (C : ℤ) < (x : ℤ) := by omega
                  have := poly_neg_of_large_pos (by omega) hlc_neg (x : ℤ) hgtZ
                  have := n.pos; omega
                refine ⟨x, hx_le, PNat.eq ?_⟩
                dsimp; rw [hx, Int.toNat_natCast]
                have := n.pos; omega
              exact hinf (((Set.finite_Iic _).image _).subset hsub)
            set t : ℤ := ((m₀.natAbs + C + 1 : ℕ) : ℤ)
            set m : ℤ := m₀ + (2 * (p₀ : ℤ)) * t
            have hm_gt : (C : ℤ) < m := by
              dsimp [m, t]
              have : (p₀ : ℤ) ≥ 3 := by exact_mod_cast hp₀_ge3
              have h1 : -|m₀| ≤ m₀ := neg_abs_le m₀
              have h2 : m₀ ≤ |m₀| := le_abs_self m₀
              have h3 : (0 : ℤ) ≤ |m₀| := abs_nonneg m₀
              push_cast
              nlinarith
            have hm_pos : 0 < m := by omega
            have hpos : 0 < f.eval m := poly_pos_of_large_pos (by omega) hlc_pos m hm_gt
            let x : ℕ+ := ⟨m.toNat, by omega⟩
            have hx_eq : (x : ℤ) = m := Int.toNat_of_nonneg hm_pos.le
            let n : ℕ+ := ⟨(f.eval m).toNat, by omega⟩
            have hn_eq : (n : ℤ) = f.eval m := by
              change ((f.eval m).toNat : ℤ) = f.eval m; exact Int.toNat_of_nonneg hpos.le
            have ⟨hmod2, hdvd_p⟩ := hstep_props t
            refine ⟨n, ⟨x, by rw [hx_eq, hn_eq]⟩, ?_, ?_⟩
            · rw [← hn_eq] at hmod2
              have hoddZ : Odd (n : ℤ) := Int.odd_iff.mpr (by simpa [Int.ModEq] using hmod2)
              exact_mod_cast hoddZ
            · rw [PNat.dvd_iff]; exact Int.ofNat_dvd.mp (hn_eq.symm ▸ hdvd_p)
        rcases hex_n with ⟨n, hnB, hn_odd, hp_dvd_n⟩
        exact not_mem_practicalOf_of_odd_of_odd_prime_mem hn_odd hp_ge3 hp_dvd_n hpA (hA ▸ hnB)
  · rintro (rfl | rfl)
    · exact ⟨∅, practicalOf_empty⟩
    · exact ⟨{2}, practicalOf_singleton_two⟩

end PolynomialImages

/-! ### Open Hypothesis on the Preimage of $\Pr(\mathbb{N}^+)$ -/

section OpenHypothesis

/-- Hypothesis (`main.tex` lines 558–560): if `A : Set ℕ+` satisfies `practicalOf A =
practicalOf Set.univ` (so the $A$-practical numbers coincide with the classical practical numbers),
then `A = Set.univ`. -/
def PracticalUnivPreimageHypothesis : Prop :=
  ∀ A : Set ℕ+, practicalOf A = practicalOf Set.univ → A = Set.univ

/-- Definitional unfolding of `PracticalUnivPreimageHypothesis`. -/
theorem practicalUnivPreimageHypothesis_iff :
    PracticalUnivPreimageHypothesis ↔
      ∀ A : Set ℕ+, practicalOf A = practicalOf Set.univ → A = Set.univ := by
  unfold PracticalUnivPreimageHypothesis
  rfl

end OpenHypothesis

end Papers.arxiv_2405_18225
