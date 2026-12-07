module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darsana N, S. S. Rout, "Zeros and $S$-units
   in sums of terms of recurrence sequences in function fields", arXiv:2408.09448,
   https://arxiv.org/abs/2408.09448. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2408_09448.Preliminaries

import TauCeti.FieldTheory.FunctionField.ConstantField

/-!
# Finiteness of `S`-Units in Sums of Terms of Recurrence Sequences (Theorem 2.1)

This module formalizes the minimal-vanishing-subsum combinatorial lemmas and proves Theorem 2.1
(`theorem1_sUnit_sum_bound` and `theorem1_sUnit_sum_bound_of_recurrence`) of Darsana N and
S. S. Rout, *"Zeros and $S$-units in sums of terms of recurrence sequences in function fields"*
(`arXiv:2408.09448v2`, `main.tex`, Sections 2 and 4),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2408.09448».exists_minimal_zeroSum_subset`: every nonempty finite vanishing sum
  contains a minimal nonempty vanishing subsum.
* `Papers.«arxiv-2408.09448».exists_minimal_zeroSum_mem`: every element of a finite vanishing sum
  belongs to a minimal nonempty vanishing subsum.
* `Papers.«arxiv-2408.09448».exists_minimal_zeroSum_pair_of_two_outside`: given two elements
  `x₁, x₂ ∈ s` and a distinguished index `u₀`, either both lie in a common minimal vanishing subsum
  or at least one lies in a minimal vanishing subsum avoiding `u₀`.
* `Papers.«arxiv-2408.09448».theorem1_sUnit_sum_bound`: uniform upper bound `n j ≤ C` on strictly
  decreasing indices `n₁ > ⋯ > nᵣ` satisfying `U_{n₁} + ⋯ + U_{nᵣ} ∈ O_S*`.
* `Papers.«arxiv-2408.09448».theorem1_sUnit_sum_bound_of_recurrence`: formulation directly in
  terms of `LinearRecurrence L`, `E.IsSolution U`, and distinct characteristic roots.

## Source correspondence

* `main.tex` (`arXiv:2408.09448v2`):
  * Section 2, Theorem 2.1 (`\label{thm1}`, `\label{maineq}`) and Section 4 (`\label{eq10}`):
    `theorem1_sUnit_sum_bound`, `theorem1_sUnit_sum_bound_of_recurrence`.
-/

@[expose] public section

noncomputable section

open Finset Polynomial TauCeti
open scoped BigOperators

namespace Papers.arxiv_2408_09448

/-! ### 1. Minimal nonempty vanishing subsums -/

section MinimalZeroSum

/-- Every nonempty finite set with zero sum contains a minimal nonempty subset with zero sum. -/
theorem exists_minimal_zeroSum_subset {M ι : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → M) (hsum : ∑ x ∈ s, f x = 0) (hs : s.Nonempty) :
    ∃ I : Finset ι, I.Nonempty ∧ I ⊆ s ∧ ∑ x ∈ I, f x = 0 ∧
      ∀ J : Finset ι, J.Nonempty → J ⊂ I → ∑ x ∈ J, f x ≠ 0 := by
  classical
  let P : Finset (Finset ι) := s.powerset.filter fun I ↦ I.Nonempty ∧ ∑ x ∈ I, f x = 0
  have hsP : s ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hs, hsum⟩
  obtain ⟨I, hIP, hmin⟩ := Finset.exists_min_image P Finset.card ⟨s, hsP⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hIP
  refine ⟨I, hIP.2.1, hIP.1, hIP.2.2, fun J hJne hJI hJsum ↦ ?_⟩
  have hJP : J ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hJI.subset.trans hIP.1), hJne, hJsum⟩
  have hlt : J.card < I.card := Finset.card_lt_card hJI
  have hle : I.card ≤ J.card := hmin J hJP
  omega

/-- Every element of a finite set with zero sum belongs to a minimal nonempty subset with zero
sum. -/
theorem exists_minimal_zeroSum_mem {M ι : Type*} [AddCommGroup M]
    (s : Finset ι) (f : ι → M) (hsum : ∑ x ∈ s, f x = 0) {x₀ : ι} (hx₀ : x₀ ∈ s) :
    ∃ I : Finset ι, x₀ ∈ I ∧ I ⊆ s ∧ ∑ x ∈ I, f x = 0 ∧
      ∀ J : Finset ι, J.Nonempty → J ⊂ I → ∑ x ∈ J, f x ≠ 0 := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    obtain ⟨I, hIne, hIs, hIsum, hImin⟩ :=
      exists_minimal_zeroSum_subset s f hsum ⟨x₀, hx₀⟩
    by_cases hxI : x₀ ∈ I
    · exact ⟨I, hxI, hIs, hIsum, hImin⟩
    · have hx_sdiff : x₀ ∈ s \ I := Finset.mem_sdiff.mpr ⟨hx₀, hxI⟩
      have hsum_sdiff : ∑ x ∈ s \ I, f x = 0 := by
        have hadd := Finset.sum_sdiff hIs (f := f)
        rw [hIsum, hsum, add_zero] at hadd
        exact hadd
      have hssub : s \ I ⊂ s := Finset.sdiff_ssubset hIs hIne
      have hcard_lt : (s \ I).card < n := hn ▸ Finset.card_lt_card hssub
      obtain ⟨I', hxI', hI'sub, hI'sum, hI'min⟩ :=
        ih (s \ I).card hcard_lt (s \ I) hsum_sdiff hx_sdiff rfl
      exact ⟨I', hxI', hI'sub.trans Finset.sdiff_subset, hI'sum, hI'min⟩

/-- Given a finite vanishing sum `s`, a distinguished index `u₀`, and elements `x₁, x₂ ∈ s`,
either there is a minimal nonempty vanishing subset `I ⊆ s` containing both `x₁` and `x₂`, or
there is a minimal nonempty vanishing subset `I ⊆ s` containing one of `x₁, x₂` and avoiding
`u₀`. -/
theorem exists_minimal_zeroSum_pair_of_two_outside {M ι : Type*} [AddCommGroup M]
    (s : Finset ι) (f : ι → M) (hsum : ∑ x ∈ s, f x = 0) (u₀ x₁ x₂ : ι)
    (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s) :
    (∃ I : Finset ι, x₁ ∈ I ∧ x₂ ∈ I ∧ I ⊆ s ∧ ∑ x ∈ I, f x = 0 ∧
      ∀ J : Finset ι, J.Nonempty → J ⊂ I → ∑ x ∈ J, f x ≠ 0) ∨
    (∃ I : Finset ι, (x₁ ∈ I ∨ x₂ ∈ I) ∧ u₀ ∉ I ∧ I ⊆ s ∧ ∑ x ∈ I, f x = 0 ∧
      ∀ J : Finset ι, J.Nonempty → J ⊂ I → ∑ x ∈ J, f x ≠ 0) := by
  classical
  obtain ⟨I₁, hx₁I₁, hI₁s, hI₁sum, hI₁min⟩ :=
    exists_minimal_zeroSum_mem s f hsum hx₁
  by_cases huI₁ : u₀ ∈ I₁
  · by_cases hx₂I₁ : x₂ ∈ I₁
    · exact Or.inl ⟨I₁, hx₁I₁, hx₂I₁, hI₁s, hI₁sum, hI₁min⟩
    · have hx₂_sdiff : x₂ ∈ s \ I₁ := Finset.mem_sdiff.mpr ⟨hx₂, hx₂I₁⟩
      have hsum_sdiff : ∑ x ∈ s \ I₁, f x = 0 := by
        have hadd := Finset.sum_sdiff hI₁s (f := f)
        rw [hI₁sum, hsum, add_zero] at hadd
        exact hadd
      obtain ⟨I₂, hx₂I₂, hI₂sub, hI₂sum, hI₂min⟩ :=
        exists_minimal_zeroSum_mem (s \ I₁) f hsum_sdiff hx₂_sdiff
      have huI₂ : u₀ ∉ I₂ := fun hu ↦ (Finset.mem_sdiff.mp (hI₂sub hu)).2 huI₁
      exact Or.inr ⟨I₂, Or.inr hx₂I₂, huI₂, hI₂sub.trans Finset.sdiff_subset, hI₂sum, hI₂min⟩
  · exact Or.inr ⟨I₁, Or.inl hx₁I₁, huI₁, hI₁s, hI₁sum, hI₁min⟩

end MinimalZeroSum

/-! ### 2. Main theorem on `S`-units in sums of recurrence terms (Theorem 1) -/

section Theorem1

private theorem coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private theorem not_sum_zpow_eq_zero_of_notMem_range {k L : Type*} [Field k] [IsAlgClosed k]
    [Field L] [Algebra k L] (hL : IsFunctionField k L) {α : Lˣ}
    (hα : (α : L) ∉ Set.range (algebraMap k L)) {ι : Type*} (K : Finset ι) (n : ι → ℕ)
    (hn : Function.Injective n) (hK : K.Nonempty) :
    ∑ j ∈ K, (α : L) ^ (n j) ≠ 0 := by
  classical
  intro hsum
  let P : k[X] := ∑ j ∈ K, Polynomial.X ^ (n j)
  obtain ⟨j₀, hj₀⟩ := hK
  have hPne : P ≠ 0 := by
    intro h0
    have hcoeff : (∑ j ∈ K, (Polynomial.X ^ (n j) : k[X])).coeff (n j₀) = 0 := by
      change P.coeff (n j₀) = 0
      rw [h0, Polynomial.coeff_zero]
    have h1 : (∑ j ∈ K, (Polynomial.X ^ (n j) : k[X]).coeff (n j₀)) = (1 : k) := by
      rw [Finset.sum_eq_single j₀
        (fun j _ hj ↦ by simp [Polynomial.coeff_X_pow, (hn.ne hj).symm])
        (fun hnot ↦ absurd hj₀ hnot)]
      simp
    rw [coeff_finset_sum, h1] at hcoeff
    exact one_ne_zero hcoeff
  have haeval : Polynomial.aeval (α : L) P = 0 := by
    simp only [P, map_sum, map_pow, Polynomial.aeval_X]
    exact hsum
  exact hα ((hL.isAlgebraic_iff_mem_range_algebraMap hL
    isIntegrallyClosedIn_of_isAlgClosed).mp ⟨P, hPne, haeval⟩)

/-- **Finiteness of `S`-units in sums of terms of simple non-degenerate recurrence sequences**:
let `k` be algebraically closed of characteristic `0`, `L / k` a function field of one variable,
`S` a finite set of places of `L`, and `U_n = ∑_{i=1}^d a_i α_i^n` (`d ≥ 2`, `a_i, α_i ∈ Lˣ`) a
simple non-degenerate recurrence whose characteristic roots lie outside `k` and are pairwise
multiplicatively independent modulo `kˣ`. Then for any `r : ℕ`, there exists `C : ℕ` such that
`U_{n₁} + ⋯ + U_{nᵣ} ∈ O_S*` with `n₁ > ⋯ > nᵣ` implies `nⱼ ≤ C` for all `j`. -/
theorem theorem1_sUnit_sum_bound {k L : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field L] [Algebra k L] (hL : IsFunctionField k L) (S : Finset (Place k L))
    {d : ℕ} (hd : 2 ≤ d) (a α : Fin d → Lˣ)
    (hnoConst : ∀ i : Fin d, (α i : L) ∉ Set.range (algebraMap k L))
    (hnondeg : IsNonDegenerate k L α)
    (hmulIndep : PairwiseMulIndepModConst k L α) (r : ℕ) :
    ∃ C : ℕ, ∀ (n : Fin r → ℕ), StrictAnti n →
      (∃ u ∈ Place.sUnits S,
        (∑ j : Fin r, LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) (n j)) =
          (u : L)) →
      ∀ j : Fin r, n j ≤ C := by
  classical
  let S' : Finset (Place k L) :=
    S ∪ (Finset.univ.biUnion fun i : Fin d ↦ (Divisor.principal hL (a i)).support) ∪
      (Finset.univ.biUnion fun i : Fin d ↦ (Divisor.principal hL (α i)).support)
  have hS_sub : S ⊆ S' := Finset.subset_union_left.trans Finset.subset_union_left
  have ha_mem : ∀ i : Fin d, a i ∈ Place.sUnits S' := fun i ↦
    mem_sUnits_of_principal_support_subset hL (u := a i) (S := S')
      ((Finset.subset_biUnion_of_mem (fun i' : Fin d ↦ (Divisor.principal hL (a i')).support)
        (Finset.mem_univ i)).trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have hα_mem : ∀ i : Fin d, α i ∈ Place.sUnits S' := fun i ↦
    mem_sUnits_of_principal_support_subset hL (u := α i) (S := S')
      ((Finset.subset_biUnion_of_mem (fun i' : Fin d ↦ (Divisor.principal hL (α i')).support)
        (Finset.mem_univ i)).trans Finset.subset_union_right)
  let M_BM : ℕ :=
    Nat.choose (r * d) 2 * (S'.card + Int.toNat (max 0 (2 * (genus k L : ℤ) - 2)))
  have hM_BM_int : ∀ m : ℕ, m ≤ r * d + 1 →
      (Nat.choose (m - 1) 2 : ℤ) * ((S'.card : ℤ) + max 0 (2 * (genus k L : ℤ) - 2)) ≤
        (M_BM : ℤ) := fun m hm ↦ by
    have hch : Nat.choose (m - 1) 2 ≤ Nat.choose (r * d) 2 :=
      Nat.choose_le_choose 2 (by omega)
    have hg_nonneg : (0 : ℤ) ≤ (S'.card : ℤ) + max 0 (2 * (genus k L : ℤ) - 2) := by
      have hs : (0 : ℤ) ≤ (S'.card : ℤ) := Nat.cast_nonneg _
      have hm0 : (0 : ℤ) ≤ max 0 (2 * (genus k L : ℤ) - 2) := le_max_left _ _
      omega
    have hcast : (M_BM : ℤ) = (Nat.choose (r * d) 2 : ℤ) *
        ((S'.card : ℤ) + max 0 (2 * (genus k L : ℤ) - 2)) := by
      simp only [M_BM, Nat.cast_mul, Nat.cast_add]
      congr 1
      rw [Int.toNat_of_nonneg (le_max_left _ _)]
    rw [hcast]
    exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hch) hg_nonneg
  let B_same : Fin d → Fin d → ℕ := fun i₁ i₂ ↦
    M_BM + Divisor.globalHeight hL (a i₂ / a i₁)
  have hB_diff_spec : ∀ p : Fin d × Fin d, p.1 ≠ p.2 →
      ∃ C_p : ℕ, ∀ m₂ m₁ : ℕ,
        Divisor.globalHeight hL (α p.1 ^ m₁ / α p.2 ^ m₂) ≤
          M_BM + Divisor.globalHeight hL (a p.2 / a p.1) →
        max m₁ m₂ ≤ C_p := fun p hp ↦
    exists_max_le_of_height_zpow_div_le hL (α p.1) (α p.2) (hmulIndep p.1 p.2 hp)
      (M_BM + Divisor.globalHeight hL (a p.2 / a p.1))
  let B_diff : Fin d → Fin d → ℕ := fun i₁ i₂ ↦
    @dite _ (i₁ ≠ i₂) (Classical.propDecidable (i₁ ≠ i₂))
      (fun h ↦ Classical.choose (hB_diff_spec (i₁, i₂) h))
      (fun _ ↦ 0)
  let C : ℕ := Finset.univ.sup fun p : Fin d × Fin d ↦ max (B_same p.1 p.2) (B_diff p.1 p.2)
  refine ⟨C, fun n hn ⟨u, huS, hu⟩ j ↦ ?_⟩
  let Idx := (Fin r × Fin d) ⊕ Unit
  have hneg_u_mem : -u ∈ Place.sUnits S' := Place.mem_sUnits_iff.mpr fun P hP ↦ by
    rw [Units.val_neg, P.ord_neg]
    exact Place.mem_sUnits_iff.mp huS P fun hPS ↦ hP (hS_sub hPS)
  let term : Idx → Lˣ := fun
    | Sum.inl (j', i') => a i' * (α i') ^ (n j')
    | Sum.inr () => -u
  have hterm_mem : ∀ x : Idx, term x ∈ Place.sUnits S' := fun x ↦ by
    rcases x with ⟨j', i'⟩ | ⟨⟩
    · exact (Place.sUnits S').mul_mem (ha_mem i') ((Place.sUnits S').pow_mem (hα_mem i') (n j'))
    · exact hneg_u_mem
  have hterm_inl : ∀ (j' : Fin r) (i' : Fin d),
      (term (Sum.inl (j', i')) : L) = (a i' : L) * (α i' : L) ^ (n j') := fun j' i' ↦ by
    simp [term, Units.val_pow_eq_pow_val]
  have hterm_inr : (term (Sum.inr ()) : L) = -(u : L) := rfl
  have hterm_sum : ∑ x ∈ (Finset.univ : Finset Idx), (term x : L) = 0 := by
    rw [Fintype.sum_sum_type, Finset.univ_unique (α := Unit), Finset.sum_singleton, hterm_inr,
      Fintype.sum_prod_type]
    have h1 : ∑ j' : Fin r, ∑ i' : Fin d, (term (Sum.inl (j', i')) : L) =
        ∑ j' : Fin r, ∑ i' : Fin d, (a i' : L) * (α i' : L) ^ (n j') :=
      Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun i' _ ↦ hterm_inl j' i'
    rw [h1]
    have hu_eq : ∑ j' : Fin r, ∑ i' : Fin d, (a i' : L) * (α i' : L) ^ (n j') = (u : L) := by
      simpa [LinearRecurrence.binetSeq_apply] using hu
    rw [hu_eq, add_neg_cancel]
  let iA : Fin d := ⟨0, by omega⟩
  let iB : Fin d := ⟨1, by omega⟩
  have hiAB : iA ≠ iB := fun h ↦ by
    have h01 : iA.1 = iB.1 := congrArg Fin.val h
    simp [iA, iB] at h01
  have hpair := exists_minimal_zeroSum_pair_of_two_outside Finset.univ
    (fun x : Idx ↦ (term x : L)) hterm_sum (Sum.inr ())
    (Sum.inl (j, iA)) (Sum.inl (j, iB))
    (Finset.mem_univ _) (Finset.mem_univ _)
  have hle_C_of_pair : ∀ (j₁ : Fin r) (i₀ i₁ : Fin d), i₀ ≠ i₁ →
      Divisor.globalHeight hL (term (Sum.inl (j, i₀)) / term (Sum.inl (j₁, i₁))) ≤ M_BM →
      n j ≤ C := fun j₁ i₀ i₁ hi₀₁ hH ↦ by
    have hC_ge : max (B_same i₀ i₁) (B_diff i₀ i₁) ≤ C :=
      Finset.le_sup (f := fun p : Fin d × Fin d ↦ max (B_same p.1 p.2) (B_diff p.1 p.2))
        (Finset.mem_univ (i₀, i₁))
    rcases eq_or_ne j₁ j with rfl | _
    · have hnj : n j₁ ≤ B_same i₀ i₁ :=
        height_ratio_zpow_bound hL (hnondeg i₀ i₁ hi₀₁) M_BM (n j₁) hH
      exact hnj.trans ((le_max_left _ _).trans hC_ge)
    · have hH_zpow : Divisor.globalHeight hL (α i₀ ^ (n j) / α i₁ ^ (n j₁)) ≤
          M_BM + Divisor.globalHeight hL (a i₁ / a i₀) := by
        have hident : term (Sum.inl (j, i₀)) / term (Sum.inl (j₁, i₁)) =
            (α i₀ ^ (n j) / α i₁ ^ (n j₁)) / (a i₁ / a i₀) := by
          apply Units.ext
          simp only [term, Units.val_div_eq_div_val, Units.val_mul, Units.val_pow_eq_pow_val]
          field_simp
        rw [hident] at hH
        have hsub := sub_height_le_div hL (α i₀ ^ (n j) / α i₁ ^ (n j₁)) (a i₁ / a i₀)
        have hH_z : (Divisor.globalHeight hL
            ((α i₀ ^ (n j) / α i₁ ^ (n j₁)) / (a i₁ / a i₀)) : ℤ) ≤ M_BM :=
          Int.ofNat_le.mpr hH
        omega
      have hmax_le : max (n j) (n j₁) ≤ B_diff i₀ i₁ := by
        rw [show B_diff i₀ i₁ = Classical.choose (hB_diff_spec (i₀, i₁) hi₀₁) from by
          simp [B_diff, hi₀₁]]
        exact Classical.choose_spec (hB_diff_spec (i₀, i₁) hi₀₁) (n j₁) (n j) hH_zpow
      exact (le_max_left _ _).trans (hmax_le.trans ((le_max_right _ _).trans hC_ge))
  rcases hpair with ⟨I, hxA, hxB, _, hIsum, hImin⟩ | ⟨I, hxAB, huI, _, hIsum, hImin⟩
  · have hIcard : I.card ≤ r * d + 1 := by
      calc I.card ≤ (Finset.univ : Finset Idx).card := Finset.card_le_univ I
        _ = r * d + 1 := by simp [Idx]
    have hBM := brownawellMasser_minimal_zeroSum_bound hL S' I term
      (fun x _ ↦ hterm_mem x) hIsum hImin hxA hxB
    have hBM' : Divisor.globalHeight hL
        (term (Sum.inl (j, iA)) / term (Sum.inl (j, iB))) ≤ M_BM := by
      exact_mod_cast hBM.trans (hM_BM_int I.card hIcard)
    exact hle_C_of_pair j iA iB hiAB hBM'
  · obtain ⟨i₀, hxi₀⟩ : ∃ i₀ : Fin d, Sum.inl (j, i₀) ∈ I := by
      rcases hxAB with hA | hB
      · exact ⟨iA, hA⟩
      · exact ⟨iB, hB⟩
    have hex_diff : ∃ x ∈ I, ∃ j₁ : Fin r, ∃ i₁ : Fin d, x = Sum.inl (j₁, i₁) ∧ i₁ ≠ i₀ := by
      by_contra hno
      push Not at hno
      have hall_i₀ : ∀ x ∈ I, ∃ j₁ : Fin r, x = Sum.inl (j₁, i₀) := by
        intro x hxI
        rcases x with ⟨j₁, i₁⟩ | ⟨⟩
        · have hi_eq : i₁ = i₀ := by
            by_contra hne
            exact hne (hno (Sum.inl (j₁, i₁)) hxI j₁ i₁ rfl)
          exact ⟨j₁, by rw [hi_eq]⟩
        · exact absurd hxI huI
      let K : Finset (Fin r) := I.image fun
        | Sum.inl (j₁, _) => j₁
        | Sum.inr () => j
      have hjK : j ∈ K := Finset.mem_image.mpr ⟨Sum.inl (j, i₀), hxi₀, rfl⟩
      have hsumK : ∑ j₁ ∈ K, (a i₀ : L) * (α i₀ : L) ^ (n j₁) = 0 := by
        have himg : ∑ j₁ ∈ K, (a i₀ : L) * (α i₀ : L) ^ (n j₁) =
            ∑ x ∈ I, (term x : L) := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun x hxI ↦ ?_
            obtain ⟨j₁, rfl⟩ := hall_i₀ x hxI
            exact (hterm_inl j₁ i₀).symm
          · intro x hxI y hyI hxy
            obtain ⟨j₁, rfl⟩ := hall_i₀ x hxI
            obtain ⟨j₂, rfl⟩ := hall_i₀ y hyI
            dsimp only at hxy
            rw [hxy]
        rw [himg, hIsum]
      rw [← Finset.mul_sum] at hsumK
      have hsum_zpow : ∑ j₁ ∈ K, (α i₀ : L) ^ (n j₁) = 0 :=
        (mul_eq_zero.mp hsumK).resolve_left (a i₀).ne_zero
      exact not_sum_zpow_eq_zero_of_notMem_range hL (hnoConst i₀) K n hn.injective
        ⟨j, hjK⟩ hsum_zpow
    obtain ⟨x₁, hx₁I, j₁, i₁, rfl, hi₁₀⟩ := hex_diff
    have hIcard : I.card ≤ r * d + 1 := by
      calc I.card ≤ (Finset.univ : Finset Idx).card := Finset.card_le_univ I
        _ = r * d + 1 := by simp [Idx]
    have hBM := brownawellMasser_minimal_zeroSum_bound hL S' I term
      (fun x _ ↦ hterm_mem x) hIsum hImin hxi₀ hx₁I
    have hBM' : Divisor.globalHeight hL
        (term (Sum.inl (j, i₀)) / term (Sum.inl (j₁, i₁))) ≤ M_BM := by
      exact_mod_cast hBM.trans (hM_BM_int I.card hIcard)
    exact hle_C_of_pair j₁ i₀ i₁ hi₁₀.symm hBM'

/-- **Linear-recurrence formulation of `S`-unit sum finiteness**: if `E : LinearRecurrence L` of
order `d ≥ 2` splits with distinct nonzero roots `α : Fin d → Lˣ` pairwise multiplicatively
independent modulo `kˣ`, and `U : ℕ → L` solves `E` with nonzero Binet coefficients, then any
strictly decreasing tuple `n₁ > ⋯ > nᵣ` with `U_{n₁} + ⋯ + U_{nᵣ} ∈ O_S*` satisfies `nⱼ ≤ C`. -/
theorem theorem1_sUnit_sum_bound_of_recurrence {k L : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field L] [Algebra k L] (hL : IsFunctionField k L) (S : Finset (Place k L))
    (E : LinearRecurrence L) (hd : 2 ≤ E.order) (U : ℕ → L) (hU : E.IsSolution U)
    (α : Fin E.order → Lˣ) (hα : Function.Injective α)
    (hchar : E.charPoly = ∏ i : Fin E.order, (Polynomial.X - Polynomial.C (α i : L)))
    (hcoeff_ne : ∀ a : Fin E.order → L,
      (∀ n : ℕ, U n = LinearRecurrence.binetSeq a (fun i ↦ (α i : L)) n) →
      ∀ i : Fin E.order, a i ≠ 0)
    (hmulIndep : PairwiseMulIndepModConst k L α) (r : ℕ) :
    ∃ C : ℕ, ∀ (n : Fin r → ℕ), StrictAnti n →
      (∃ u ∈ Place.sUnits S, (∑ j : Fin r, U (n j)) = (u : L)) →
      ∀ j : Fin r, n j ≤ C := by
  obtain ⟨a0, ha0, _⟩ := existsUnique_binetCoeff_of_simpleRecurrence E hα hchar hU
  let a : Fin E.order → Lˣ := fun i ↦ Units.mk0 (a0 i) (hcoeff_ne a0 ha0 i)
  have hnoConst : ∀ i : Fin E.order, (α i : L) ∉ Set.range (algebraMap k L) :=
    notMem_range_of_pairwiseMulIndepModConst hd hmulIndep
  have hnondeg : IsNonDegenerate k L α :=
    fun i j hij ↦ div_notMem_range_of_pairwiseMulIndepModConst hmulIndep hij
  obtain ⟨C, hC⟩ := theorem1_sUnit_sum_bound hL S hd a α hnoConst hnondeg hmulIndep r
  refine ⟨C, fun n hn ⟨u, huS, hu⟩ j ↦ hC n hn ⟨u, huS, ?_⟩ j⟩
  simpa only [a, Units.val_mk0, ← ha0] using hu

end Theorem1

end Papers.arxiv_2408_09448
