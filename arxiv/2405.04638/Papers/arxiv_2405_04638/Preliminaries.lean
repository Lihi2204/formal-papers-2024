module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Huczynska, Jonathan Jedwab, Laura
   Johnson, "Additive triples in groups of odd prime order", arXiv:2405.04638,
   https://arxiv.org/abs/2405.04638. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.PollardDenseConvolution
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.Additive.CauchyDavenport
public import Papers.arxiv_2405_04638.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Additive Triples: Section 1 Citations and Section 2 Preliminary Results

Formalizes the cited Section 1 additive combinatorics theorems (Cauchy–Davenport and Pollard)
and all Section 2 preliminary identities for additive triples in finite and arbitrary groups.

## Main declarations

- `Papers.arxiv_2405_04638.cauchy_davenport_zmod`: Cauchy–Davenport theorem in `ZMod p`
  (`thm:c-d`).
- `Papers.arxiv_2405_04638.pollard_zmod`: Pollard's theorem in `ZMod p` (`thm:Pollard`).
- `Papers.arxiv_2405_04638.addTripleCount_eq_sum_card_vadd_inter`: Proposition 2.1(i),
  `r(A, B, B) = ∑ a ∈ A, |((a +ᵥ B) ∩ B)|`.
- `Papers.arxiv_2405_04638.addTripleCount_eq_finsum_popularAdd_inter` and
  `Papers.arxiv_2405_04638.addTripleCount_eq_sum_Icc_popularAdd_inter`: Proposition 2.1(ii),
  `r(A, B, B) = ∑_{i ≥ 1} |S_i ∩ B|`.
- `Papers.arxiv_2405_04638.addTripleCount_add_compl_eq` and
  `Papers.arxiv_2405_04638.addTripleCount_add_compl_add_eq`: Theorem 2.2, relating
  `r(A, B, B)` and `r(Aᶜ, Bᶜ, Bᶜ)`.

## Source correspondence

Corresponds to `HucyznskaJedwabJohnson.tex`:
- Section 1 (`thm:c-d`): `cauchy_davenport_zmod`
- Section 1 (`thm:Pollard`): `pollard_zmod`
- Section 2 (`prop:twoexp` `(i)`): `addTripleCount_eq_sum_card_vadd_inter`
- Section 2 (`prop:twoexp` `(ii)`): `addTripleCount_eq_finsum_popularAdd_inter`,
  `addTripleCount_eq_sum_Icc_popularAdd_inter`, `sum_Icc_card_popularAdd_inter_le`
- Section 2 (`thm:relation`): `addTripleCount_add_compl_eq`, `addTripleCount_add_compl_add_eq`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_04638

open Finset
open scoped Pointwise

section CitedTheorems

/-- **Cauchy–Davenport theorem in `ZMod p`**: for prime `p` and nonempty subsets `A, B ⊆ ZMod p`,
`min p (#A + #B - 1) ≤ #(A + B)`. -/
theorem cauchy_davenport_zmod {p : ℕ} (hp : p.Prime) {A B : Finset (ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    min p (#A + #B - 1) ≤ #(A + B) :=
  ZMod.cauchy_davenport hp hA hB

/-- **Pollard's theorem in `ZMod p`**: for prime `p`, subsets `A, B ⊆ ZMod p`, and
`j ≤ min #A #B`, `j * min p (#A + #B - j) ≤ ∑ i ∈ Finset.Icc 1 j, #(A.popularAdd B i)`. -/
theorem pollard_zmod {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)} {j : ℕ}
    (hj : j ≤ min (#A) (#B)) :
    j * min p (#A + #B - j) ≤ ∑ i ∈ Finset.Icc 1 j, #(A.popularAdd B i) :=
  ZMod.pollard (hj.trans (min_le_left _ _)) (hj.trans (min_le_right _ _))

end CitedTheorems

section PreliminaryGroupIdentities

variable {G : Type*} [AddGroup G] [DecidableEq G]

/-- Generalization of Proposition 2.1(i): for finite subsets `A, B, C` of an additive group `G`,
`r(A, B, C) = ∑ a ∈ A, #((a +ᵥ B) ∩ C)`. -/
theorem addTripleCount_eq_sum_card_vadd_inter_right (A B C : Finset G) :
    addTripleCount A B C = ∑ a ∈ A, #((a +ᵥ B) ∩ C) := by
  rw [addTripleCount_eq_card_filter, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.card_filter]
  refine Finset.card_nbij' (fun b ↦ a + b) (fun c ↦ -a + c) ?_ ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_coe, Finset.mem_filter] at hb
    rw [Finset.mem_coe, Finset.mem_inter, Finset.mem_vadd_finset]
    exact ⟨⟨b, hb.1, rfl⟩, hb.2⟩
  · intro c hc
    rw [Finset.mem_coe, Finset.mem_inter, Finset.mem_vadd_finset] at hc
    obtain ⟨⟨b, hbB, hba⟩, hcC⟩ := hc
    have hbc : -a + c = b := by
      rw [vadd_eq_add] at hba
      rw [← hba, neg_add_cancel_left]
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [hbc]
      exact hbB
    · dsimp only
      rw [vadd_eq_add] at hba
      rw [hbc, hba]
      exact hcC
  · intro b _
    exact neg_add_cancel_left a b
  · intro c _
    exact add_neg_cancel_left a c

/-- **Proposition 2.1(i)**: for finite subsets `A, B` of an additive group `G`,
`r(A, B, B) = ∑ a ∈ A, #((a +ᵥ B) ∩ B)`. -/
theorem addTripleCount_eq_sum_card_vadd_inter (A B : Finset G) :
    addTripleCount A B B = ∑ a ∈ A, #((a +ᵥ B) ∩ B) :=
  addTripleCount_eq_sum_card_vadd_inter_right A B B

private lemma popularAdd_inter_eq_empty_of_gt (A B : Finset G) {i : ℕ} (hi : #A < i) :
    A.popularAdd B i ∩ B = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hxpop : x ∈ A.popularAdd B i := (Finset.mem_inter.mp hx).1
  have hle : i ≤ A.addConvolution B x := (Finset.mem_popularAdd_iff.mp hxpop).2
  have hleA : A.addConvolution B x ≤ #A := Finset.addConvolution_le_card_left
  omega

/-- Finite-range version of Proposition 2.1(ii): for any `N ≥ #A`,
`r(A, B, B) = ∑ i ∈ Finset.Icc 1 N, #(A.popularAdd B i ∩ B)`. -/
theorem addTripleCount_eq_sum_Icc_popularAdd_inter (A B : Finset G) {N : ℕ} (hN : #A ≤ N) :
    addTripleCount A B B = ∑ i ∈ Finset.Icc 1 N, #(A.popularAdd B i ∩ B) := by
  rw [addTripleCount_eq_sum_addConvolution]
  have hterm : ∀ c ∈ B, A.addConvolution B c =
      ∑ i ∈ Finset.Icc 1 N, if c ∈ A.popularAdd B i ∩ B then 1 else 0 := fun c hc ↦ by
    have hfilt : (Finset.Icc 1 N).filter (fun i ↦ c ∈ A.popularAdd B i ∩ B) =
        Finset.Icc 1 (A.addConvolution B c) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_inter]
      constructor
      · rintro ⟨⟨hi1, _⟩, hpop, _⟩
        exact ⟨hi1, (Finset.mem_popularAdd_iff.mp hpop).2⟩
      · rintro ⟨hi1, hic⟩
        have hleA : A.addConvolution B c ≤ #A := Finset.addConvolution_le_card_left
        refine ⟨⟨hi1, hic.trans (hleA.trans hN)⟩, ?_, hc⟩
        exact (Finset.mem_popularAdd_of_pos hi1).mpr hic
    rw [← Finset.card_filter, hfilt, Nat.card_Icc]
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.card_filter]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_inter]
  tauto

/-- Partial-sum lower bound extracted from Proposition 2.1(ii): for every `j : ℕ`,
`∑ i ∈ Finset.Icc 1 j, #(A.popularAdd B i ∩ B) ≤ r(A, B, B)`. -/
theorem sum_Icc_card_popularAdd_inter_le (A B : Finset G) (j : ℕ) :
    ∑ i ∈ Finset.Icc 1 j, #(A.popularAdd B i ∩ B) ≤ addTripleCount A B B := by
  rw [addTripleCount_eq_sum_Icc_popularAdd_inter A B (le_max_left (#A) j)]
  exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (le_max_right (#A) j))

/-- **Proposition 2.1(ii)**: for finite subsets `A, B` of an additive group `G`,
`r(A, B, B) = ∑ᶠ i : ℕ+, #(A.popularAdd B i ∩ B)`. -/
theorem addTripleCount_eq_finsum_popularAdd_inter (A B : Finset G) :
    addTripleCount A B B = ∑ᶠ i : ℕ+, #(A.popularAdd B i ∩ B) := by
  let toPNat : ℕ → ℕ+ := fun n ↦ ⟨max 1 n, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 n)⟩
  have hsupp : Function.support (fun i : ℕ+ ↦ #(A.popularAdd B i ∩ B)) ⊆
      ↑((Finset.Icc 1 (#A)).image toPNat) := by
    intro i hi
    simp only [Function.mem_support, ne_eq, Finset.card_eq_zero] at hi
    have hi_le : (i : ℕ) ≤ #A := by
      by_contra hgt
      exact hi (popularAdd_inter_eq_empty_of_gt A B (not_le.mp hgt))
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(i : ℕ), Finset.mem_Icc.mpr ⟨i.pos, hi_le⟩, PNat.eq ?_⟩
    exact Nat.max_eq_right i.pos
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image,
    addTripleCount_eq_sum_Icc_popularAdd_inter A B le_rfl]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hval : ((toPNat n : ℕ+) : ℕ) = n := Nat.max_eq_right hn1
    rw [hval]
  · intro x hx y hy hxy
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
    have hy1 : 1 ≤ y := (Finset.mem_Icc.mp hy).1
    have hval := congrArg PNat.val hxy
    change max 1 x = max 1 y at hval
    omega

/-- Subtraction-free `ℕ` form of **Theorem 2.2**: for subsets `A, B` of a finite additive group
`G`, `r(A, B, B) + r(Aᶜ, Bᶜ, Bᶜ) + #A * #Bᶜ = #A * #B + #Bᶜ ^ 2`. -/
theorem addTripleCount_add_compl_add_eq [Fintype G] (A B : Finset G) :
    addTripleCount A B B + addTripleCount Aᶜ Bᶜ Bᶜ + #A * #Bᶜ = #A * #B + #Bᶜ ^ 2 := by
  have h1 : addTripleCount A B B + addTripleCount A B Bᶜ = #A * #B := by
    rw [← addTripleCount_union_right disjoint_compl_right, Finset.union_compl,
      addTripleCount_univ_right]
  have h2 : addTripleCount A B Bᶜ + addTripleCount A Bᶜ Bᶜ = #A * #Bᶜ := by
    rw [← addTripleCount_union_mid disjoint_compl_right, Finset.union_compl,
      addTripleCount_eq_card_right_of_univ_mid]
  have h3 : addTripleCount A Bᶜ Bᶜ + addTripleCount Aᶜ Bᶜ Bᶜ = #Bᶜ ^ 2 := by
    rw [← addTripleCount_union_left disjoint_compl_right, Finset.union_compl,
      addTripleCount_eq_card_left_of_univ_left, sq]
  omega

/-- **Theorem 2.2**: for subsets `A, B` of a finite additive group `G`,
`r(A, B, B) + r(Aᶜ, Bᶜ, Bᶜ) = #A * #B - #A * #Bᶜ + #Bᶜ ^ 2` (in `ℤ`, avoiding `ℕ` truncation). -/
theorem addTripleCount_add_compl_eq [Fintype G] (A B : Finset G) :
    (addTripleCount A B B : ℤ) + (addTripleCount Aᶜ Bᶜ Bᶜ : ℤ) =
      (#A : ℤ) * #B - (#A : ℤ) * #Bᶜ + (#Bᶜ : ℤ) ^ 2 := by
  have h := addTripleCount_add_compl_add_eq A B
  zify at h
  linarith

end PreliminaryGroupIdentities

end Papers.arxiv_2405_04638
