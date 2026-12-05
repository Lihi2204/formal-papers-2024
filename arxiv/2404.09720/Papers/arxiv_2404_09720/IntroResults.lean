module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Guo, Hongliang Lu, "A Stability
   Result for Almost Perfect Matchings", arXiv:2404.09720, https://arxiv.org/abs/2404.09720,
   DOI: https://doi.org/10.1002/jgt.70007. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_09720/README.md.
-/

public import Papers.arxiv_2404_09720.ExtremalFamilies
public import PaperLib.Combinatorics.SetFamily.ErdosMatching
public import PaperLib.Combinatorics.SetFamily.MatchingSaturation
public import PaperLib.Combinatorics.SetFamily.MatchingStability

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Introductory Bounds, Stability Theorems, and Graph Case (*arXiv:2404.09720*)

This module formalizes the introductory results and conjectures from Section 1 of Mingyang Guo
and Hongliang Lu, *"A Stability Result for Almost Perfect Matchings"* (`arXiv:2404.09720`,
*J. Graph Theory* 2026), entirely under standard Lean axioms:

1. Consequences of the Erdős Matching Conjecture (`card_le_of_erdosMatchingConjecture`).
2. Bollobás–Daykin–Erdős stability on `Fin n` (`bollobas_daykin_erdos_stability`), tightness via
   `finMatchingHiltonMilner` (`hiltonMilner_tightness`), and star containment
   (`isPermSubfamily_finMatchingStar_of_setVertexCoverNum_le`,
   `isPermSubfamily_finMatchingStar_of_gt_hiltonMilner`).
3. Frankl–Kupavskii matching stability in known regimes
   (`franklKupavskiiStability_known_regimes`).
4. Equivalence between `FranklNonTrivialMatchingConjecture` and the `#(extremalFamilyE0 n k s)`
   formulation (`franklNonTrivialMatchingConjecture_iff_extremalFamilyE0`).
5. Frankl's non-trivial `2`-graph matching stability result via Tutte's theorem
   (`frankl_clique_stability_two` and `exists_frankl_clique_stability_two`).
-/

public section

namespace Papers.arxiv_2404_09720

open Finset

/-! ### 1. Erdős Matching Conjecture, Bollobás–Daykin–Erdős stability, and open conjectures -/

section IntroBounds

/-- Conditional on `ErdosMatchingConjecture`, every `k`-uniform family `ℱ` on `Fin n` with
`2 ≤ k`, `1 ≤ s`, `k * (s + 1) - 1 ≤ n`, and `setMatchingNum ℱ ≤ s` has cardinality at most
`max (n.choose k - (n - s).choose k) ((k * (s + 1) - 1).choose k)`. -/
theorem card_le_of_erdosMatchingConjecture {n k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    (hn : k * (s + 1) - 1 ≤ n) (hEMC : ErdosMatchingConjecture)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hm : setMatchingNum ℱ ≤ s) :
    #ℱ ≤ max (n.choose k - (n - s).choose k) ((k * (s + 1) - 1).choose k) := by
  have hle : #ℱ ≤ erdosMatchingExtremal n k s := card_le_erdosMatchingExtremal_fin hsz hm
  by_cases hlt : n < k * (s + 1)
  · have hEq : n = k * (s + 1) - 1 := by omega
    rw [erdosMatchingExtremal_eq_choose_of_lt_mul_succ hlt] at hle
    exact hle.trans (by rw [← hEq]; exact le_max_right _ _)
  · push Not at hlt
    exact hle.trans ((erdosMatchingConjecture_iff.mp hEMC) (by omega) hs hlt)

/-- Bollobás–Daykin–Erdős stability bound on `Fin n`: for `2 ≤ k`, `1 ≤ s`, and
`2 * k ^ 3 * s < n`, any `k`-uniform family `ℱ` on `Fin n` with `setMatchingNum ℱ ≤ s` and
`s < setVertexCoverNum ℱ` satisfies
`#ℱ ≤ n.choose k - (n - s).choose k - (n - s - k).choose (k - 1) + 1`. -/
theorem bollobas_daykin_erdos_stability {n k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    (hn : 2 * k ^ 3 * s < n) {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k) (hm : setMatchingNum ℱ ≤ s)
    (hτ : s < setVertexCoverNum ℱ) :
    #ℱ ≤ n.choose k - (n - s).choose k - (n - s - k).choose (k - 1) + 1 := by
  simpa only [Fintype.card_fin] using
    card_le_bollobas_daykin_erdos_stability hk hs (α := Fin n) (by simpa using hn) hsz hm hτ

/-- Tightness of the Bollobás–Daykin–Erdős stability bound: when `1 ≤ s`, `2 ≤ k`, `s + k ≤ n`,
and `k * s ≤ n`, `finMatchingHiltonMilner n k s` attains the exact edge bound, matching number
`s`, and transversal number `s + 1`. -/
theorem hiltonMilner_tightness {n k s : ℕ} (hs : 1 ≤ s) (hk : 2 ≤ k) (hsk : s + k ≤ n)
    (hks : k * s ≤ n) :
    #(finMatchingHiltonMilner n k s) =
        n.choose k - (n - s).choose k - (n - s - k).choose (k - 1) + 1 ∧
      setMatchingNum (finMatchingHiltonMilner n k s) = s ∧
      setVertexCoverNum (finMatchingHiltonMilner n k s) = s + 1 :=
  ⟨card_finMatchingHiltonMilner hs (by omega) hsk,
    setMatchingNum_finMatchingHiltonMilner hs (by omega) hsk hks,
    setVertexCoverNum_finMatchingHiltonMilner hs hk hsk⟩

/-- Any `k`-uniform family (`1 ≤ k`) on `Fin n` with transversal number `setVertexCoverNum ℱ ≤ s`
(and `s ≤ n`) is up to vertex permutation a subfamily of `finMatchingStar n k s`. -/
theorem isPermSubfamily_finMatchingStar_of_setVertexCoverNum_le {n k s : ℕ} (hk : 1 ≤ k)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hτ : setVertexCoverNum ℱ ≤ s) (hsn : s ≤ n) :
    IsPermSubfamily ℱ (finMatchingStar n k s) := by
  classical
  have h0 : (∅ : Finset (Fin n)) ∉ ℱ := fun h ↦ by
    have := hsz h; rw [card_empty] at this; omega
  obtain ⟨T, hTcov, hTcard⟩ := exists_isSetVertexCover_card_eq h0
  have hTs : #T ≤ s := hTcard.symm ▸ hτ
  let S₀ : Finset (Fin n) := finInitialSegment n s
  have hS₀card : #S₀ = s := card_finInitialSegment_of_le hsn
  obtain ⟨B, hBS₀, hBcard⟩ := exists_subset_card_eq (hTs.trans_eq hS₀card.symm)
  have hcard_c : #(univ \ T) = #(univ \ B) := by
    rw [card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin, hBcard]
  let e₁ : T ≃ B := Fintype.equivOfCardEq (by simp [hBcard])
  let e₂ : (univ \ T : Finset (Fin n)) ≃ (univ \ B : Finset (Fin n)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard_c])
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun x ↦
        if hx : x ∈ T then (e₁ ⟨x, hx⟩).1
        else (e₂ ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩).1
      invFun := fun y ↦
        if hy : y ∈ B then (e₁.symm ⟨y, hy⟩).1
        else (e₂.symm ⟨y, mem_sdiff.mpr ⟨mem_univ y, hy⟩⟩).1
      left_inv := fun x ↦ by
        by_cases hx : x ∈ T
        · have hyB : (e₁ ⟨x, hx⟩).1 ∈ B := (e₁ ⟨x, hx⟩).2
          simp [hx, hyB]
        · have hyB : (e₂ ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩).1 ∉ B :=
            (mem_sdiff.mp (e₂ ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩).2).2
          simp [hx, hyB]
      right_inv := fun y ↦ by
        by_cases hy : y ∈ B
        · have hxT : (e₁.symm ⟨y, hy⟩).1 ∈ T := (e₁.symm ⟨y, hy⟩).2
          simp [hy, hxT]
        · have hxT : (e₂.symm ⟨y, mem_sdiff.mpr ⟨mem_univ y, hy⟩⟩).1 ∉ T :=
            (mem_sdiff.mp (e₂.symm ⟨y, mem_sdiff.mpr ⟨mem_univ y, hy⟩⟩).2).2
          simp [hy, hxT] }
  refine IsPermSubfamily.subset_of_perm σ fun A' hA' ↦ ?_
  obtain ⟨A, hAℱ, rfl⟩ := mem_image.mp hA'
  rw [mem_finMatchingStar]
  refine ⟨by rw [card_map, hsz hAℱ], ?_⟩
  obtain ⟨x, hxA, hxT⟩ := not_disjoint_iff.mp (isSetVertexCover_iff.mp hTcov hAℱ)
  have hσxB : σ x ∈ B := by simp [σ, hxT]
  exact ⟨σ x, mem_finInitialSegment.mp (hBS₀ hσxB), mem_map_of_mem _ hxA⟩

/-- Bollobás–Daykin–Erdős structural stability: under `2 ≤ k`, `1 ≤ s`, and
`2 * k ^ 3 * s < n`, any `k`-uniform family `ℱ` on `Fin n` with `setMatchingNum ℱ ≤ s` and
`#(finMatchingHiltonMilner n k s) < #ℱ` is up to permutation a subfamily of
`finMatchingStar n k s`. -/
theorem isPermSubfamily_finMatchingStar_of_gt_hiltonMilner {n k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    (hn : 2 * k ^ 3 * s < n) {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k) (hm : setMatchingNum ℱ ≤ s)
    (hgt : #(finMatchingHiltonMilner n k s) < #ℱ) :
    IsPermSubfamily ℱ (finMatchingStar n k s) := by
  have hk3 : k ≤ k ^ 3 := Nat.le_self_pow (by decide) k
  have h1 : k ≤ k * s := Nat.le_mul_of_pos_right k hs
  have h2 : s ≤ k ^ 3 * s := Nat.le_mul_of_pos_left s (by omega)
  have h3 : k * s ≤ k ^ 3 * s := Nat.mul_le_mul_right s hk3
  have h4 : 2 * k ^ 3 * s = k ^ 3 * s + k ^ 3 * s := by ring
  have hsk : s + k ≤ n := by omega
  have hsn : s ≤ n := by omega
  have hτ_le : setVertexCoverNum ℱ ≤ s := by
    by_contra hτ
    push Not at hτ
    have hbd := bollobas_daykin_erdos_stability hk hs hn hsz hm hτ
    rw [← card_finMatchingHiltonMilner hs (by omega) hsk] at hbd
    omega
  exact isPermSubfamily_finMatchingStar_of_setVertexCoverNum_le (by omega) hsz hτ_le hsn

/-- Unconditional verification of the Frankl–Kupavskii matching stability bound in the regimes
`n < k * (s + 1)` and `2 * k ^ 3 * s < n` (`1 ≤ s`), together with the equivalence reducing
`Finset.FranklKupavskiiStabilityConjecture` to the remaining middle range
`k * (s + 1) ≤ n ≤ 2 * k ^ 3 * s`. -/
theorem franklKupavskiiStability_known_regimes :
    (∀ ⦃n k s : ℕ⦄, 2 ≤ k → (n < k * (s + 1) ∨ (1 ≤ s ∧ 2 * k ^ 3 * s < n)) →
      ∀ ⦃ℱ : Finset (Finset (Fin n))⦄, (ℱ : Set (Finset (Fin n))).Sized k →
        setMatchingNum ℱ = s → s < setVertexCoverNum ℱ →
        #ℱ ≤ max (#(finMatchingHiltonMilner n k s))
          ((Finset.Icc 2 k).sup fun i ↦ #(finMatchingGeneralized n k s i))) ∧
    (FranklKupavskiiStabilityConjecture ↔
      ∀ ⦃n k s : ℕ⦄, 2 ≤ k → 1 ≤ s → k * (s + 1) ≤ n → n ≤ 2 * k ^ 3 * s →
        ∀ ⦃ℱ : Finset (Finset (Fin n))⦄, (ℱ : Set (Finset (Fin n))).Sized k →
          setMatchingNum ℱ = s → s < setVertexCoverNum ℱ →
          #ℱ ≤ max (#(finMatchingHiltonMilner n k s))
            ((Finset.Icc 2 k).sup fun i ↦ #(finMatchingGeneralized n k s i))) := by
  have hknown : ∀ ⦃n k s : ℕ⦄, 2 ≤ k → (n < k * (s + 1) ∨ (1 ≤ s ∧ 2 * k ^ 3 * s < n)) →
      ∀ ⦃ℱ : Finset (Finset (Fin n))⦄, (ℱ : Set (Finset (Fin n))).Sized k →
        setMatchingNum ℱ = s → s < setVertexCoverNum ℱ →
        #ℱ ≤ max (#(finMatchingHiltonMilner n k s))
          ((Finset.Icc 2 k).sup fun i ↦ #(finMatchingGeneralized n k s i)) := by
    intro n k s hk hreg ℱ hsz hm hτ
    rcases hreg with hn | ⟨hs, hn⟩
    · exact card_le_franklKupavskiiStability_of_lt_mul_succ hk hn hsz
    · exact card_le_franklKupavskiiStability_of_two_mul_cube_lt hk hs hn hsz hm.le hτ
  refine ⟨hknown, ?_⟩
  rw [franklKupavskiiStabilityConjecture_iff]
  refine ⟨fun h n k s hk _ _ _ ℱ hsz hm hτ ↦ h hk hsz hm hτ, fun hmid n k s hk ℱ hsz hm hτ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hℱ : ℱ = ∅ := setMatchingNum_eq_zero_iff.mp hm
    simp [hℱ]
  · by_cases hlt : n < k * (s + 1)
    · exact hknown hk (Or.inl hlt) hsz hm hτ
    · by_cases hgt : 2 * k ^ 3 * s < n
      · exact hknown hk (Or.inr ⟨hs, hgt⟩) hsz hm hτ
      · exact hmid hk hs (by omega) (by omega) hsz hm hτ

/-- Equivalence between `Finset.FranklNonTrivialMatchingConjecture` and its formulation using
`#(extremalFamilyE0 n k s)`. -/
theorem franklNonTrivialMatchingConjecture_iff_extremalFamilyE0 :
    FranklNonTrivialMatchingConjecture ↔
      ∀ ℓ : ℕ, 1 ≤ ℓ → ∃ k₀ : ℕ, 0 < k₀ ∧
        ∀ ⦃n s k : ℕ⦄, 5 ≤ s → k₀ < k → n = k * (s + 1) + ℓ →
          ∀ ⦃ℱ : Finset (Finset (Fin n))⦄,
            (ℱ : Set (Finset (Fin n))).Sized k →
            HasNoIsolatedVertex ℱ →
            setMatchingNum ℱ ≤ s →
            #ℱ ≤ #(extremalFamilyE0 n k s) := by
  rw [franklNonTrivialMatchingConjecture_iff]
  have hrhs : ∀ ⦃ℓ k₀ n s k : ℕ⦄, 1 ≤ ℓ → 0 < k₀ → 5 ≤ s → k₀ < k →
      n = k * (s + 1) + ℓ →
      #(extremalFamilyE0 n k s) =
        (k * s + k - 2).choose k + (k * s + k - 2).choose (k - 1) -
          (k * s - 1).choose (k - 1) + ℓ + 1 := by
    intro ℓ k₀ n s k hℓ hk₀ hs hk hnk
    have h2k : 2 ≤ k := by omega
    have h1s : 1 ≤ s := by omega
    have hks : k * s + k ≤ n := by rw [hnk, mul_add, mul_one]; omega
    have hcard := card_extremalFamilyE0 h2k h1s hks
    have hpos : 1 ≤ k * s + k := by nlinarith
    have hdiff : n - (k * s + k - 1) = ℓ + 1 := by rw [hnk, mul_add, mul_one]; omega
    rw [hcard, hdiff, Nat.add_assoc]
  constructor
  · intro h ℓ hℓ
    obtain ⟨k₀, hk₀, hbody⟩ := h ℓ hℓ
    refine ⟨k₀, hk₀, fun n s k hs hk hnk ℱ hsz hiso hm ↦ ?_⟩
    rw [hrhs hℓ hk₀ hs hk hnk]
    exact hbody hs hk hnk hsz hiso hm
  · intro h ℓ hℓ
    obtain ⟨k₀, hk₀, hbody⟩ := h ℓ hℓ
    refine ⟨k₀, hk₀, fun n s k hs hk hnk ℱ hsz hiso hm ↦ ?_⟩
    rw [← hrhs hℓ hk₀ hs hk hnk]
    exact hbody hs hk hnk hsz hiso hm

end IntroBounds

/-! ### 2. Frankl's `2`-graph non-trivial matching stability via Tutte's theorem -/

section GraphCliqueStability

private lemma exists_mk_eq_sym2 {α : Type*} (e : Sym2 α) : ∃ a b, e = s(a, b) := by
  induction e using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩

private lemma sym2_toFinset_mk {α : Type*} [DecidableEq α] (a b : α) :
    s(a, b).toFinset = {a, b} := by
  ext x; simp

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have hsq : f a ^ 2 + (∑ i ∈ s, f i) ^ 2 ≤ (f a + ∑ i ∈ s, f i) ^ 2 := by
      rw [add_sq]; omega
    exact (Nat.add_le_add_left ih _).trans hsq

private lemma two_mul_choose_two_le (m : ℕ) : 2 * m.choose 2 ≤ m * (m - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_le (m * (m - 1)) 2

private lemma two_mul_card_extremalFamilyE0_two {s : ℕ} (hs : 1 ≤ s) :
    2 * #(extremalFamilyE0 (2 * s + 2) 2 s) = (2 * s) * (2 * s - 1) + 4 := by
  have hcard := card_extremalFamilyE0 (n := 2 * s + 2) (k := 2) (s := s) (by decide) hs (by omega)
  rw [show 2 * s + 2 - 2 = 2 * s by omega, show 2 - 1 = 1 by rfl,
    show 2 * s + 2 - 1 = 2 * s + 1 by omega] at hcard
  simp only [Nat.choose_one_right] at hcard
  rw [Nat.choose_two_right] at hcard
  have hmul : (2 * s) * (2 * s - 1) / 2 = s * (2 * s - 1) := by
    rw [show (2 * s) * (2 * s - 1) = 2 * (s * (2 * s - 1)) by ring,
      Nat.mul_div_right _ (by decide)]
  rw [hmul] at hcard
  have h2mul : 2 * (s * (2 * s - 1)) = (2 * s) * (2 * s - 1) := by ring
  omega

private lemma nat_case_zero_arith {s m B : ℕ} (hs : 1 ≤ s) (hm2 : 2 ≤ m)
    (hB : B + 2 * m = 2 * s + 2) :
    B ^ 2 + 3 * B + 2 * m ≤ (2 * s) * (2 * s - 1) + 2 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  have h2m : 2 * (m' + 2) ≤ 2 * s + 2 := by omega
  have hm_ub : m' + 2 + 1 ≤ 2 * s + 2 := by omega
  have hs_pos : 1 ≤ 2 * s := by omega
  have hB_eq : B = 2 * s + 2 - 2 * (m' + 2) := by omega
  have hdiff : ((2 * s : ℤ) * (2 * (s : ℤ) - 1) + 2) -
      ((B : ℤ) ^ 2 + 3 * (B : ℤ) + 2 * ((m' : ℤ) + 2)) =
      4 * (m' : ℤ) * ((2 * (s : ℤ) + 2) - ((m' : ℤ) + 2) - 1) := by
    zify [h2m, hs_pos] at hB_eq ⊢
    rw [hB_eq]; ring
  have hprod : 0 ≤ 4 * (m' : ℤ) * ((2 * (s : ℤ) + 2) - ((m' : ℤ) + 2) - 1) := by
    have h1 : (0 : ℤ) ≤ m' := Int.natCast_nonneg m'
    have h2 : (0 : ℤ) ≤ (2 * (s : ℤ) + 2) - ((m' : ℤ) + 2) - 1 := by omega
    exact mul_nonneg (mul_nonneg (by decide) h1) h2
  zify [hs_pos]
  linarith

private lemma nat_case_pos_arith {s kU : ℕ} (hs : 4 < s) (hkU1 : 1 ≤ kU) (hkUs : kU ≤ s) :
    kU * (kU - 1) + 2 * kU * (2 * s + 2 - kU) + ((2 * s - 2 * kU) ^ 2 + (2 * s - 2 * kU)) ≤
      (2 * s) * (2 * s - 1) + 4 := by
  obtain ⟨u', rfl⟩ : ∃ u', kU = u' + 1 := ⟨kU - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, s = u' + 1 + d := ⟨s - (u' + 1), by omega⟩
  have h1 : u' + 1 ≤ 2 * (u' + 1 + d) + 2 := by omega
  have h2 : 2 * (u' + 1) ≤ 2 * (u' + 1 + d) := by omega
  have h3 : 1 ≤ 2 * (u' + 1 + d) := by omega
  have hdiff : ((2 * ((u' + 1 + d : ℕ) : ℤ)) * (2 * ((u' + 1 + d : ℕ) : ℤ) - 1) + 4) -
      (((u' + 1 : ℕ) : ℤ) * (((u' + 1 : ℕ) : ℤ) - 1) +
        2 * ((u' + 1 : ℕ) : ℤ) * (2 * ((u' + 1 + d : ℕ) : ℤ) + 2 - ((u' + 1 : ℕ) : ℤ)) +
        ((2 * ((u' + 1 + d : ℕ) : ℤ) - 2 * ((u' + 1 : ℕ) : ℤ)) ^ 2 +
          (2 * ((u' + 1 + d : ℕ) : ℤ) - 2 * ((u' + 1 : ℕ) : ℤ)))) =
      (u' : ℤ) * ((u' : ℤ) + 4 * (d : ℤ) - 3) := by
    push_cast; ring
  have hnonneg : 0 ≤ (u' : ℤ) * ((u' : ℤ) + 4 * (d : ℤ) - 3) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have : (4 : ℤ) ≤ (u' : ℤ) := by omega
      nlinarith
    · have : (1 : ℤ) ≤ (d : ℤ) := by omega
      nlinarith
  zify [hkU1, h1, h2, h3]
  linarith

private lemma sym2_toFinset_injOn {α : Type*} [DecidableEq α] :
    Set.InjOn (Sym2.toFinset : Sym2 α → Finset α) {e | ¬ e.IsDiag} := by
  intro e₁ he₁ e₂ he₂ hEq
  obtain ⟨a₁, b₁, rfl⟩ := exists_mk_eq_sym2 e₁
  obtain ⟨a₂, b₂, rfl⟩ := exists_mk_eq_sym2 e₂
  have hne₁ : a₁ ≠ b₁ := by simpa [Sym2.mk_isDiag_iff] using he₁
  have hmem : a₁ ∈ ({a₂, b₂} : Finset α) ∧ b₁ ∈ ({a₂, b₂} : Finset α) := by
    have h1 : a₁ ∈ s(a₁, b₁).toFinset := by simp
    have h2 : b₁ ∈ s(a₁, b₁).toFinset := by simp
    rw [hEq] at h1 h2
    exact ⟨by simpa using h1, by simpa using h2⟩
  rcases hmem with ⟨ha₁, hb₁⟩
  simp only [mem_insert, mem_singleton] at ha₁ hb₁
  rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl
  · exact (hne₁ rfl).elim
  · rfl
  · exact Sym2.eq_swap
  · exact (hne₁ rfl).elim

private def graphOfTwoSized {n : ℕ} (ℱ : Finset (Finset (Fin n))) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ({u, v} : Finset (Fin n)) ∈ ℱ
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma card_edgeFinset_graphOfTwoSized {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized 2)
    [DecidableRel (graphOfTwoSized ℱ).Adj] :
    #(graphOfTwoSized ℱ).edgeFinset = #ℱ := by
  let G := graphOfTwoSized ℱ
  refine Finset.card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_
  · intro e he
    obtain ⟨u, v, rfl⟩ := exists_mk_eq_sym2 e
    have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    rw [sym2_toFinset_mk]
    exact hadj.2
  · intro e₁ he₁ e₂ he₂ hEq
    exact sym2_toFinset_injOn (G.not_isDiag_of_mem_edgeFinset he₁)
      (G.not_isDiag_of_mem_edgeFinset he₂) hEq
  · intro A hA
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (hsz hA)
    exact ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr ⟨huv, hA⟩, sym2_toFinset_mk u v⟩

private lemma adj_exists_of_hasNoIsolatedVertex {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized 2) (hiso : HasNoIsolatedVertex ℱ) (v : Fin n) :
    ∃ w : Fin n, (graphOfTwoSized ℱ).Adj v w := by
  obtain ⟨F, hFℱ, hvF⟩ := hasNoIsolatedVertex_iff.mp hiso v
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hsz hFℱ)
  rcases mem_insert.mp hvF with rfl | hv_b
  · exact ⟨b, hab, hFℱ⟩
  · rw [mem_singleton.mp hv_b]
    exact ⟨a, hab.symm, by rwa [pair_comm]⟩

private lemma no_perfectMatching_graphOfTwoSized {s : ℕ}
    {ℱ : Finset (Finset (Fin (2 * s + 2)))} (hm : setMatchingNum ℱ ≤ s)
    (M : (graphOfTwoSized ℱ).Subgraph) : ¬ M.IsPerfectMatching := by
  classical
  intro hM
  let G := graphOfTwoSized ℱ
  let N : Finset (Finset (Fin (2 * s + 2))) := M.spanningCoe.edgeFinset.image Sym2.toFinset
  have hdeg : ∀ v : Fin (2 * s + 2), M.spanningCoe.degree v = 1 := fun v ↦ by
    rw [SimpleGraph.Subgraph.degree_spanningCoe]
    exact (SimpleGraph.Subgraph.isPerfectMatching_iff_forall_degree.mp hM) v
  have hsum := M.spanningCoe.sum_degrees_eq_twice_card_edges
  simp_rw [hdeg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  have hEcard : #M.spanningCoe.edgeFinset = s + 1 := by omega
  have hNcard : #N = s + 1 := by
    rw [Finset.card_image_of_injOn (fun e₁ he₁ e₂ he₂ hEq ↦
      sym2_toFinset_injOn (M.spanningCoe.not_isDiag_of_mem_edgeFinset he₁)
        (M.spanningCoe.not_isDiag_of_mem_edgeFinset he₂) hEq), hEcard]
  have hNmatch : IsSetMatching N ℱ := by
    rw [isSetMatching_iff]
    refine ⟨fun A hA ↦ ?_, fun A hA B hB hAB ↦ ?_⟩
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hA
      obtain ⟨u, v, rfl⟩ := exists_mk_eq_sym2 e
      have hadj : G.Adj u v := M.adj_sub (SimpleGraph.mem_edgeFinset.mp he)
      rw [sym2_toFinset_mk]
      exact hadj.2
    · obtain ⟨e₁, he₁, rfl⟩ := mem_image.mp hA
      obtain ⟨e₂, he₂, rfl⟩ := mem_image.mp hB
      obtain ⟨u₁, v₁, rfl⟩ := exists_mk_eq_sym2 e₁
      obtain ⟨u₂, v₂, rfl⟩ := exists_mk_eq_sym2 e₂
      have hM₁ : M.Adj u₁ v₁ := SimpleGraph.mem_edgeFinset.mp he₁
      have hM₂ : M.Adj u₂ v₂ := SimpleGraph.mem_edgeFinset.mp he₂
      rw [disjoint_left]
      intro x hx₁ hx₂
      simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
      · have hvv := hM.1.eq_of_adj_left hM₁ hM₂
        exact hAB (by simp [hvv])
      · have hvv := hM.1.eq_of_adj_left hM₁ hM₂.symm
        exact hAB (by rw [hvv, Sym2.eq_swap])
      · have hvv := hM.1.eq_of_adj_left hM₁.symm hM₂
        exact hAB (by rw [hvv, Sym2.eq_swap])
      · have hvv := hM.1.eq_of_adj_left hM₁.symm hM₂.symm
        exact hAB (by simp [hvv])
  have hle := (le_setMatchingNum_of_isSetMatching hNmatch).trans hm
  omega

private lemma edge_bound_of_isTutteViolator {s : ℕ} (hs : 4 < s)
    (G : SimpleGraph (Fin (2 * s + 2))) [DecidableRel G.Adj]
    (hisoG : ∀ v : Fin (2 * s + 2), ∃ w : Fin (2 * s + 2), G.Adj v w)
    {u : Set (Fin (2 * s + 2))} (hviol : G.IsTutteViolator u) :
    2 * #G.edgeFinset ≤ (2 * s) * (2 * s - 1) + 4 := by
  classical
  let V := Fin (2 * s + 2)
  let U : Finset V := u.toFinset
  let Hsub := (⊤ : G.Subgraph).deleteVerts u
  let H := Hsub.coe
  let O : Finset H.ConnectedComponent := H.oddComponents.toFinset
  have hU_lt_O : #U < #O := by
    have h1 : u.ncard = #U := Set.ncard_eq_toFinset_card' u
    have h2 : H.oddComponents.ncard = #O := Set.ncard_eq_toFinset_card' H.oddComponents
    simpa [SimpleGraph.IsTutteViolator, h1, h2, H, Hsub] using hviol
  have hH_card : Nat.card Hsub.verts = 2 * s + 2 - #U := by
    rw [Nat.card_coe_set_eq]
    have hEq : Hsub.verts = ((univ \ U : Finset V) : Set V) := by
      ext x
      simp [Hsub, U]
    change Hsub.verts.ncard = 2 * s + 2 - #U
    rw [hEq, Set.ncard_coe_finset, card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin]
  have hU_le_n : #U ≤ 2 * s + 2 := by simpa [V] using U.card_le_univ
  have hparity : Odd #O ↔ Odd #U := by
    have hodd := H.odd_ncard_oddComponents
    rw [Set.ncard_eq_toFinset_card' H.oddComponents] at hodd
    change Odd #O ↔ Odd (Nat.card Hsub.verts) at hodd
    rw [hH_card] at hodd
    rcases Nat.even_or_odd #U with hU | hU
    · have hEv : Even (2 * s + 2 - #U) := by
        obtain ⟨a, ha⟩ := hU
        exact ⟨s + 1 - a, by omega⟩
      have hNotOdd : ¬ Odd (2 * s + 2 - #U) := Nat.not_odd_iff_even.mpr hEv
      have hNotOddO : ¬ Odd #O := fun h ↦ hNotOdd (hodd.mp h)
      have hNotOddU : ¬ Odd #U := Nat.not_odd_iff_even.mpr hU
      exact ⟨fun h ↦ (hNotOddO h).elim, fun h ↦ (hNotOddU h).elim⟩
    · have hOddSub : Odd (2 * s + 2 - #U) := by
        obtain ⟨a, ha⟩ := hU
        exact ⟨s - a, by omega⟩
      exact ⟨fun _ ↦ hU, fun _ ↦ hodd.mpr hOddSub⟩
  have hU2_le_O : #U + 2 ≤ #O := by
    by_contra hlt
    have hEq : #O = #U + 1 := by omega
    rw [hEq] at hparity
    rcases Nat.even_or_odd #U with ⟨a, ha⟩ | ⟨a, ha⟩
    · have : Odd (#U + 1) := ⟨a, by omega⟩
      have : Odd #U := hparity.mp this
      obtain ⟨b, hb⟩ := this
      omega
    · have : ¬ Odd (#U + 1) := Nat.not_odd_iff_even.mpr ⟨a + 1, by omega⟩
      exact this (hparity.mpr ⟨a, ha⟩)
  let m : ℕ := Fintype.card H.ConnectedComponent
  have hO_le_m : #O ≤ m := card_le_univ O
  have hsupp_pos : ∀ c : H.ConnectedComponent, 1 ≤ c.supp.ncard := fun c ↦
    (Set.ncard_pos (Set.toFinite _)).mpr c.nonempty_supp
  have hsum_supp : ∑ c : H.ConnectedComponent, c.supp.ncard = 2 * s + 2 - #U := by
    rw [H.sum_connectedComponent_ncard_supp]; exact hH_card
  have hm_le : m ≤ 2 * s + 2 - #U := by
    calc m = ∑ _c : H.ConnectedComponent, 1 := by simp [m]
      _ ≤ ∑ c : H.ConnectedComponent, c.supp.ncard := sum_le_sum fun c _ ↦ hsupp_pos c
      _ = 2 * s + 2 - #U := hsum_supp
  have hU2_le_m : #U + 2 ≤ m := hU2_le_O.trans hO_le_m
  have hU_le_s : #U ≤ s := by omega
  let EU : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ ∃ x ∈ U, x ∈ e
  let EH : Finset (Sym2 V) := G.edgeFinset \ EU
  let EUU : Finset (Sym2 V) := EU.filter fun e ↦ ∀ x ∈ e, x ∈ U
  let EUV : Finset (Sym2 V) := EU \ EUU
  have hG_split : #G.edgeFinset = #EUU + #EUV + #EH := by
    have h1 : #G.edgeFinset = #EU + #EH := by
      rw [← card_sdiff_add_card_eq_card (filter_subset (fun e ↦ ∃ x ∈ U, x ∈ e) G.edgeFinset)]
      exact Nat.add_comm _ _
    have h2 : #EU = #EUU + #EUV := by
      rw [← card_sdiff_add_card_eq_card (filter_subset (fun e ↦ ∀ x ∈ e, x ∈ U) EU)]
      exact Nat.add_comm _ _
    omega
  have hEUU_le : 2 * #EUU ≤ #U * (#U - 1) := by
    have hinj : Set.InjOn Sym2.toFinset (EUU : Set (Sym2 V)) := fun e₁ he₁ e₂ he₂ hEq ↦
      sym2_toFinset_injOn
        (G.not_isDiag_of_mem_edgeFinset (filter_subset _ _ (filter_subset _ _ he₁)))
        (G.not_isDiag_of_mem_edgeFinset (filter_subset _ _ (filter_subset _ _ he₂))) hEq
    have hsub : EUU.image Sym2.toFinset ⊆ U.powersetCard 2 := fun A hA ↦ by
      obtain ⟨e, he, rfl⟩ := mem_image.mp hA
      have heG : e ∈ G.edgeFinset := filter_subset _ _ (filter_subset _ _ he)
      refine mem_powersetCard.mpr ⟨fun x hx ↦ ?_, G.card_toFinset_mem_edgeFinset ⟨e, heG⟩⟩
      exact (mem_filter.mp he).2 x (Sym2.mem_toFinset.mp hx)
    have hcard : #EUU ≤ (#U).choose 2 := by
      calc #EUU = #(EUU.image Sym2.toFinset) := (card_image_of_injOn hinj).symm
        _ ≤ #(U.powersetCard 2) := card_le_card hsub
        _ = (#U).choose 2 := card_powersetCard 2 U
    exact (Nat.mul_le_mul_left 2 hcard).trans (two_mul_choose_two_le #U)
  have hEUV_le : #EUV ≤ #U * (2 * s + 2 - #U) := by
    have hsub : EUV ⊆ (U ×ˢ (univ \ U)).image (fun p : V × V ↦ s(p.1, p.2)) := fun e he ↦ by
      obtain ⟨heEU, heUU⟩ := mem_sdiff.mp he
      obtain ⟨_, x, hxU, hxe⟩ := mem_filter.mp heEU
      have hnot : ∃ y ∈ e, y ∉ U := by
        by_contra hno
        push Not at hno
        exact heUU (mem_filter.mpr ⟨heEU, hno⟩)
      obtain ⟨y, hye, hyU⟩ := hnot
      obtain ⟨a, b, rfl⟩ := exists_mk_eq_sym2 e
      simp only [Sym2.mem_iff] at hxe hye
      rcases hxe with rfl | rfl
      · rcases hye with rfl | rfl
        · exact (hyU hxU).elim
        · exact mem_image.mpr
            ⟨(x, y), mem_product.mpr ⟨hxU, mem_sdiff.mpr ⟨mem_univ _, hyU⟩⟩, rfl⟩
      · rcases hye with rfl | rfl
        · exact mem_image.mpr
            ⟨(x, y), mem_product.mpr ⟨hxU, mem_sdiff.mpr ⟨mem_univ _, hyU⟩⟩, Sym2.eq_swap⟩
        · exact (hyU hxU).elim
    calc #EUV ≤ #((U ×ˢ (univ \ U)).image (fun p : V × V ↦ s(p.1, p.2))) := card_le_card hsub
      _ ≤ #(U ×ˢ (univ \ U)) := card_image_le
      _ = #U * (2 * s + 2 - #U) := by
          rw [card_product, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hEH_le : #EH ≤ #H.edgeFinset := by
    have hsub : EH ⊆ H.edgeFinset.image (Sym2.map Subtype.val) := fun e he ↦ by
      obtain ⟨heG, heEU⟩ := mem_sdiff.mp he
      obtain ⟨a, b, rfl⟩ := exists_mk_eq_sym2 e
      have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp heG
      have haU : a ∉ U := fun h ↦ heEU (mem_filter.mpr ⟨heG, a, h, by simp⟩)
      have hbU : b ∉ U := fun h ↦ heEU (mem_filter.mpr ⟨heG, b, h, by simp⟩)
      have hau : a ∉ u := fun h ↦ haU ((Set.mem_toFinset).mpr h)
      have hbu : b ∉ u := fun h ↦ hbU ((Set.mem_toFinset).mpr h)
      have haH : a ∈ Hsub.verts := ⟨Set.mem_univ a, hau⟩
      have hbH : b ∈ Hsub.verts := ⟨Set.mem_univ b, hbu⟩
      have hHadj : H.Adj ⟨a, haH⟩ ⟨b, hbH⟩ :=
        SimpleGraph.Subgraph.deleteVerts_adj.mpr ⟨Set.mem_univ a, hau, Set.mem_univ b, hbu, hadj⟩
      exact mem_image.mpr ⟨s(⟨a, haH⟩, ⟨b, hbH⟩), SimpleGraph.mem_edgeFinset.mpr hHadj, rfl⟩
    exact (card_le_card hsub).trans card_image_le
  have hH_edges_sum :
      2 * #H.edgeFinset ≤ ∑ c : H.ConnectedComponent, c.supp.ncard * (c.supp.ncard - 1) := by
    have hH_ncard : #H.edgeFinset = H.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    rw [hH_ncard, ← H.sum_connectedComponent_ncard_edgeSet, Finset.mul_sum]
    refine sum_le_sum fun c _ ↦ ?_
    have hc_edge : c.toSimpleGraph.edgeSet.ncard ≤ (c.supp.ncard).choose 2 := by
      have hc_eq : c.toSimpleGraph.edgeSet.ncard = #c.toSimpleGraph.edgeFinset := by
        rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
      have hcard_c : Fintype.card c = c.supp.ncard := by
        rw [← Nat.card_eq_fintype_card, ← SimpleGraph.ConnectedComponent.ncard_supp]
      rw [hc_eq, ← hcard_c]
      exact c.toSimpleGraph.card_edgeFinset_le_card_choose_two
    exact (Nat.mul_le_mul_left 2 hc_edge).trans (two_mul_choose_two_le c.supp.ncard)
  rcases Nat.eq_zero_or_pos #U with hU0 | hU1
  · have hU_empty : U = ∅ := card_eq_zero.mp hU0
    have hu_empty : u = ∅ := by
      ext x; simp [← Set.mem_toFinset (a := x) (s := u), U, hU_empty]
    have hEU_empty : EU = ∅ := eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      obtain ⟨_, x, hxU, _⟩ := mem_filter.mp he
      simp [hU_empty] at hxU
    have hEUU0 : #EUU = 0 := by simp [EUU, hEU_empty]
    have hEUV0 : #EUV = 0 := by simp [EUV, hEU_empty]
    have h2_le_supp : ∀ c : H.ConnectedComponent, 2 ≤ c.supp.ncard := fun c ↦ by
      obtain ⟨v, hv⟩ := c.nonempty_supp
      obtain ⟨y, hGvy⟩ := hisoG v.1
      have hyu : y ∉ u := by simp [hu_empty]
      let w : Hsub.verts := ⟨y, ⟨Set.mem_univ y, hyu⟩⟩
      have hHvw : H.Adj v w := SimpleGraph.Subgraph.deleteVerts_adj.mpr
        ⟨Set.mem_univ v.1, v.2.2, Set.mem_univ y, hyu, hGvy⟩
      have hw : w ∈ c.supp := c.mem_supp_of_adj_mem_supp hv hHvw
      have hvw_ne : v ≠ w := fun hEq ↦ hGvy.ne (by simpa [w] using congrArg Subtype.val hEq)
      have hsub : ({v, w} : Set Hsub.verts) ⊆ c.supp := by
        intro z hz
        rcases hz with rfl | rfl <;> assumption
      calc 2 = ({v, w} : Set Hsub.verts).ncard := (Set.ncard_pair hvw_ne).symm
        _ ≤ c.supp.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    let b : H.ConnectedComponent → ℕ := fun c ↦ c.supp.ncard - 2
    have hsupp_eq : ∀ c : H.ConnectedComponent, c.supp.ncard = b c + 2 :=
      fun c ↦ (Nat.sub_add_cancel (h2_le_supp c)).symm
    have hB_eq : ∑ c : H.ConnectedComponent, b c + 2 * m = 2 * s + 2 := by
      have h1 : ∑ c : H.ConnectedComponent, (b c + 2) = 2 * s + 2 := by
        calc ∑ c : H.ConnectedComponent, (b c + 2)
            = ∑ c : H.ConnectedComponent, c.supp.ncard :=
                sum_congr rfl fun c _ ↦ (hsupp_eq c).symm
          _ = 2 * s + 2 - #U := hsum_supp
          _ = 2 * s + 2 := by rw [hU0]; omega
      rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul] at h1
      simpa [m, mul_comm] using h1
    let B : ℕ := ∑ c : H.ConnectedComponent, b c
    have hterm_eq : ∀ c : H.ConnectedComponent,
        c.supp.ncard * (c.supp.ncard - 1) = b c ^ 2 + 3 * b c + 2 := fun c ↦ by
      rw [hsupp_eq c, show b c + 2 - 1 = b c + 1 by omega]; ring
    have hH_bound : 2 * #H.edgeFinset ≤ B ^ 2 + 3 * B + 2 * m := by
      calc 2 * #H.edgeFinset
          ≤ ∑ c : H.ConnectedComponent, c.supp.ncard * (c.supp.ncard - 1) := hH_edges_sum
        _ = ∑ c : H.ConnectedComponent, (b c ^ 2 + 3 * b c + 2) :=
            sum_congr rfl fun c _ ↦ hterm_eq c
        _ = (∑ c : H.ConnectedComponent, b c ^ 2) + 3 * B + 2 * m := by
            simp only [sum_add_distrib, ← Finset.mul_sum, sum_const, card_univ, smul_eq_mul]
            dsimp [B, m]; omega
        _ ≤ B ^ 2 + 3 * B + 2 * m := by
            gcongr; exact sum_sq_le_sq_sum univ b
    have harith := nat_case_zero_arith (s := s) (m := m) (B := B) (by omega) (by omega) hB_eq
    have hG_le_H : 2 * #G.edgeFinset ≤ 2 * #H.edgeFinset := by
      rw [hG_split, hEUU0, hEUV0]; omega
    omega
  · let b : H.ConnectedComponent → ℕ := fun c ↦ c.supp.ncard - 1
    have hsupp_eq : ∀ c : H.ConnectedComponent, c.supp.ncard = b c + 1 :=
      fun c ↦ (Nat.sub_add_cancel (hsupp_pos c)).symm
    have hB_eq : ∑ c : H.ConnectedComponent, b c + m = 2 * s + 2 - #U := by
      have h1 : ∑ c : H.ConnectedComponent, (b c + 1) = 2 * s + 2 - #U := by
        calc ∑ c : H.ConnectedComponent, (b c + 1)
            = ∑ c : H.ConnectedComponent, c.supp.ncard :=
                sum_congr rfl fun c _ ↦ (hsupp_eq c).symm
          _ = 2 * s + 2 - #U := hsum_supp
      rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one] at h1
      exact h1
    let B : ℕ := ∑ c : H.ConnectedComponent, b c
    have hB_le : B ≤ 2 * s - 2 * #U := by change B + m = 2 * s + 2 - #U at hB_eq; omega
    have hterm_eq : ∀ c : H.ConnectedComponent,
        c.supp.ncard * (c.supp.ncard - 1) = b c ^ 2 + b c := fun c ↦ by
      rw [hsupp_eq c, show b c + 1 - 1 = b c by omega]; ring
    have hH_bound : 2 * #H.edgeFinset ≤ (2 * s - 2 * #U) ^ 2 + (2 * s - 2 * #U) := by
      calc 2 * #H.edgeFinset
          ≤ ∑ c : H.ConnectedComponent, c.supp.ncard * (c.supp.ncard - 1) := hH_edges_sum
        _ = ∑ c : H.ConnectedComponent, (b c ^ 2 + b c) := sum_congr rfl fun c _ ↦ hterm_eq c
        _ = (∑ c : H.ConnectedComponent, b c ^ 2) + B := by rw [sum_add_distrib]
        _ ≤ B ^ 2 + B := Nat.add_le_add_right (sum_sq_le_sq_sum univ b) B
        _ ≤ (2 * s - 2 * #U) ^ 2 + (2 * s - 2 * #U) :=
            Nat.add_le_add (Nat.pow_le_pow_left hB_le 2) hB_le
    have hG_bound : 2 * #G.edgeFinset ≤
        #U * (#U - 1) + 2 * #U * (2 * s + 2 - #U) +
          ((2 * s - 2 * #U) ^ 2 + (2 * s - 2 * #U)) := by
      have hEH2 : 2 * #EH ≤ 2 * #H.edgeFinset := Nat.mul_le_mul_left 2 hEH_le
      have hEUV2 : 2 * #EUV ≤ 2 * #U * (2 * s + 2 - #U) := by
        calc 2 * #EUV ≤ 2 * (#U * (2 * s + 2 - #U)) := Nat.mul_le_mul_left 2 hEUV_le
          _ = 2 * #U * (2 * s + 2 - #U) := (Nat.mul_assoc 2 #U _).symm
      omega
    exact hG_bound.trans (nat_case_pos_arith hs hU1 hU_le_s)

/-- Frankl's `2`-graph non-trivial matching stability theorem (`s₀ = 4`): for every `4 < s` and
every `2`-uniform family `ℱ` on `Fin (2 * s + 2)` with no isolated vertex and
`setMatchingNum ℱ ≤ s`, `#ℱ ≤ #(extremalFamilyE0 (2 * s + 2) 2 s)`. -/
theorem frankl_clique_stability_two {s : ℕ} (hs : 4 < s)
    {ℱ : Finset (Finset (Fin (2 * s + 2)))}
    (hsz : (ℱ : Set (Finset (Fin (2 * s + 2)))).Sized 2) (hiso : HasNoIsolatedVertex ℱ)
    (hm : setMatchingNum ℱ ≤ s) :
    #ℱ ≤ #(extremalFamilyE0 (2 * s + 2) 2 s) := by
  classical
  let G := graphOfTwoSized ℱ
  have hnoPM : ∀ M : G.Subgraph, ¬ M.IsPerfectMatching := no_perfectMatching_graphOfTwoSized hm
  have hvEven : Even (Nat.card (Fin (2 * s + 2))) := by
    rw [Nat.card_fin]
    exact ⟨s + 1, by omega⟩
  obtain ⟨u, hviol⟩ := SimpleGraph.exists_isTutteViolator hnoPM hvEven
  have hisoG : ∀ v : Fin (2 * s + 2), ∃ w : Fin (2 * s + 2), G.Adj v w :=
    adj_exists_of_hasNoIsolatedVertex hsz hiso
  have hG_edges := edge_bound_of_isTutteViolator hs G hisoG hviol
  have hℱ_edges : #ℱ = #G.edgeFinset := (card_edgeFinset_graphOfTwoSized hsz).symm
  have hE0 := two_mul_card_extremalFamilyE0_two (s := s) (by omega)
  omega

/-- Existential form of Frankl's `2`-graph non-trivial matching stability theorem: there exists
`s₀ > 0` (witnessed by `s₀ = 4`) such that for all `s > s₀` and every `2`-uniform family `ℱ` on
`Fin (2 * s + 2)` with no isolated vertex and `setMatchingNum ℱ ≤ s`,
`#ℱ ≤ #(extremalFamilyE0 (2 * s + 2) 2 s)`. -/
theorem exists_frankl_clique_stability_two :
    ∃ s₀ : ℕ, 0 < s₀ ∧
      ∀ ⦃s : ℕ⦄, s₀ < s →
        ∀ ⦃ℱ : Finset (Finset (Fin (2 * s + 2)))⦄,
          (ℱ : Set (Finset (Fin (2 * s + 2)))).Sized 2 →
          HasNoIsolatedVertex ℱ →
          setMatchingNum ℱ ≤ s →
          #ℱ ≤ #(extremalFamilyE0 (2 * s + 2) 2 s) :=
  ⟨4, by decide, fun _ hs _ hsz hiso hm ↦ frankl_clique_stability_two hs hsz hiso hm⟩

end GraphCliqueStability

end Papers.arxiv_2404_09720
