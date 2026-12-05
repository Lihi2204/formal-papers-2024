module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darsana N, S. S. Rout, "Zeros and $S$-units
   in sums of terms of recurrence sequences in function fields", arXiv:2408.09448,
   https://arxiv.org/abs/2408.09448. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2408_09448.Theorem1

import TauCeti.FieldTheory.FunctionField.ConstantField

/-!
# Exponential Rigidity and Two-Recurrence Equations (Section 5)

This module develops exponential root-of-unity rigidity for non-constant function-field units,
minimal vanishing subsum partitions, positive arithmetic-progression extraction for coupled
two-term exponential relations, the Fuchs–Pethő two-recurrence equation `U_n = V_m` (Lemma 5.1 of
`arXiv:2408.09448v1`), and the inhomogeneous two-recurrence bound `U_n + V_m = c` (`c ≠ 0`), all
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2408.09448».not_zpow_eq_one_of_notMem_range`, `zpow_inj_of_notMem_range`,
  `pow_inj_of_notMem_range`: non-constant units over an algebraically closed base field are not
  roots of unity.
* `Papers.«arxiv-2408.09448».exists_minimal_zeroSum_partition`: decomposition of any finite
  vanishing sum into pairwise disjoint minimal nonempty vanishing subsums.
* `Papers.«arxiv-2408.09448».twoTerm_eq_iff_and_zpow`, `exists_fst_gt_of_unbounded`,
  `twoTerm_snd_lt_of_fst_lt`: synchronization of positive arithmetic-progression steps across
  coupled two-term exponential equations.
* `Papers.«arxiv-2408.09448».fuchs_petho_two_recurrence_eq`,
  `Papers.«arxiv-2408.09448».infinite_solutions_two_recurrence_iff`: sharp dichotomy and
  characterization for `U_n = V_m` in `ℕ²` (repaired Lemma 5.1 of `arXiv:2408.09448v1`).
* `Papers.«arxiv-2408.09448».two_recurrence_eq_const_bound`: finiteness of solutions `(n, m) ∈ ℕ²`
  to `U_n + V_m = c` when `c ≠ 0`.

## Source correspondence

* `main.tex` (`arXiv:2408.09448v1`):
  * Section 5, Lemma 5.1 (`\label{lemfuchs}`): `fuchs_petho_two_recurrence_eq`,
    `infinite_solutions_two_recurrence_iff`.
-/

@[expose] public section

noncomputable section

open Finset Polynomial TauCeti
open scoped BigOperators

namespace Papers.arxiv_2408_09448

/-! ### 1. Non-constant units are not roots of unity -/

section RootOfUnityRigidity

variable {k L : Type*} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]

/-- Over an algebraically closed base field `k`, a unit `α : Lˣ` not lying in `k` satisfies
`α ^ z ≠ 1` for every nonzero integer `z : ℤ`. -/
theorem not_zpow_eq_one_of_notMem_range (hL : IsFunctionField k L) {α : Lˣ}
    (hα : (α : L) ∉ Set.range (algebraMap k L)) {z : ℤ} (hz : z ≠ 0) :
    (α : L) ^ z ≠ 1 := by
  intro heq
  obtain ⟨n, hn, hpow⟩ : ∃ n : ℕ, 0 < n ∧ (α : L) ^ n = 1 := by
    cases z with
    | ofNat m =>
      have hm : 0 < m := Nat.pos_of_ne_zero (fun h ↦ hz (by simp [h]))
      exact ⟨m, hm, by simpa using heq⟩
    | negSucc m =>
      have hinv : ((α : L) ^ (m + 1))⁻¹ = 1 := by simpa [zpow_negSucc] using heq
      exact ⟨m + 1, Nat.succ_pos m, inv_eq_one.mp hinv⟩
  let P : k[X] := Polynomial.X ^ n - Polynomial.C 1
  have hdeg : P.natDegree = n := Polynomial.natDegree_X_pow_sub_C 1
  have hPne : P ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have haeval : Polynomial.aeval (α : L) P = 0 := by
    simp only [P, map_sub, map_pow, Polynomial.aeval_X, map_one, hpow, sub_self]
  exact hα ((hL.isAlgebraic_iff_mem_range_algebraMap hL
    isIntegrallyClosedIn_of_isAlgClosed).mp ⟨P, hPne, haeval⟩)

/-- Over an algebraically closed base field `k`, `z ↦ (α : L) ^ z` is injective on `ℤ` whenever
`α ∉ k`. -/
theorem zpow_inj_of_notMem_range (hL : IsFunctionField k L) {α : Lˣ}
    (hα : (α : L) ∉ Set.range (algebraMap k L)) :
    Function.Injective (fun z : ℤ ↦ (α : L) ^ z) := by
  intro z₁ z₂ heq
  dsimp only at heq
  by_contra hne
  have hdiff : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hne
  have h1 : (α : L) ^ (z₁ - z₂) = 1 := by
    rw [zpow_sub₀ α.ne_zero, heq, div_self (zpow_ne_zero z₂ α.ne_zero)]
  exact not_zpow_eq_one_of_notMem_range hL hα hdiff h1

/-- Over an algebraically closed base field `k`, `n ↦ (α : L) ^ n` is injective on `ℕ` whenever
`α ∉ k`. -/
theorem pow_inj_of_notMem_range (hL : IsFunctionField k L) {α : Lˣ}
    (hα : (α : L) ∉ Set.range (algebraMap k L)) :
    Function.Injective (fun n : ℕ ↦ (α : L) ^ n) := by
  intro n₁ n₂ heq
  have hz : (α : L) ^ (n₁ : ℤ) = (α : L) ^ (n₂ : ℤ) := by simpa using heq
  exact_mod_cast zpow_inj_of_notMem_range hL hα hz

end RootOfUnityRigidity

/-! ### 2. Minimal vanishing subsum partitions and coupled two-term progressions -/

section PartitionAndTwoTerm

/-- Any finite set with zero sum decomposes into pairwise disjoint minimal nonempty vanishing
subsets. -/
theorem exists_minimal_zeroSum_partition {M ι : Type*} [AddCommGroup M] [DecidableEq ι]
    (s : Finset ι) (f : ι → M) (hsum : ∑ x ∈ s, f x = 0) :
    ∃ P : Finset (Finset ι),
      (∀ I ∈ P, I.Nonempty ∧ I ⊆ s ∧ ∑ x ∈ I, f x = 0 ∧
        ∀ J : Finset ι, J.Nonempty → J ⊂ I → ∑ x ∈ J, f x ≠ 0) ∧
      (P : Set (Finset ι)).PairwiseDisjoint id ∧
      P.biUnion id = s := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, by simp, by simp, rfl⟩
    · obtain ⟨I, hIne, hIs, hIsum, hImin⟩ :=
        exists_minimal_zeroSum_subset s f hsum hs
      have hsum_sdiff : ∑ x ∈ s \ I, f x = 0 := by
        have hadd := Finset.sum_sdiff hIs (f := f)
        rw [hIsum, hsum, add_zero] at hadd
        exact hadd
      have hcard_lt : (s \ I).card < n := hn ▸ Finset.card_lt_card (Finset.sdiff_ssubset hIs hIne)
      obtain ⟨P', hP'min, hP'disj, hP'union⟩ :=
        ih (s \ I).card hcard_lt (s \ I) hsum_sdiff rfl
      have hIP' : I ∉ P' := fun hmem ↦ by
        obtain ⟨x, hxI⟩ := hIne
        exact (Finset.mem_sdiff.mp ((hP'min I hmem).2.1 hxI)).2 hxI
      refine ⟨insert I P', ?_, ?_, ?_⟩
      · intro K hK
        rcases Finset.mem_insert.mp hK with rfl | hKP'
        · exact ⟨hIne, hIs, hIsum, hImin⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hP'min K hKP'
          exact ⟨h1, h2.trans Finset.sdiff_subset, h3, h4⟩
      · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem hIP']
        refine ⟨hP'disj, fun K hKP' ↦ Finset.disjoint_left.mpr fun x hxI hxK ↦
          (Finset.mem_sdiff.mp ((hP'min K hKP').2.1 hxK)).2 hxI⟩
      · rw [Finset.biUnion_insert, id_eq, hP'union, Finset.union_sdiff_of_subset hIs]

/-- In a two-term exponential equation `u₀ * u₁^n = v₀ * v₁^m` with `u₁, v₁ ∉ k`, each coordinate
uniquely determines the other and differences satisfy `u₁^(n₂ - n₁) = v₁^(m₂ - m₁)`. -/
theorem twoTerm_eq_iff_and_zpow {k L : Type*} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    (hL : IsFunctionField k L) {u₀ u₁ v₀ v₁ : Lˣ}
    (hu₁ : (u₁ : L) ∉ Set.range (algebraMap k L))
    (hv₁ : (v₁ : L) ∉ Set.range (algebraMap k L))
    {n₁ m₁ n₂ m₂ : ℕ}
    (h₁ : (u₀ : L) * (u₁ : L) ^ n₁ = (v₀ : L) * (v₁ : L) ^ m₁)
    (h₂ : (u₀ : L) * (u₁ : L) ^ n₂ = (v₀ : L) * (v₁ : L) ^ m₂) :
    (n₁ = n₂ ↔ m₁ = m₂) ∧
      (u₁ : L) ^ ((n₂ : ℤ) - n₁) = (v₁ : L) ^ ((m₂ : ℤ) - m₁) := by
  have hzpow : (u₁ : L) ^ ((n₂ : ℤ) - n₁) = (v₁ : L) ^ ((m₂ : ℤ) - m₁) := by
    rw [zpow_sub₀ u₁.ne_zero, zpow_sub₀ v₁.ne_zero, zpow_natCast, zpow_natCast,
      zpow_natCast, zpow_natCast]
    have hu0 : (u₀ : L) ≠ 0 := u₀.ne_zero
    have hv0 : (v₀ : L) ≠ 0 := v₀.ne_zero
    have hu1 : (u₁ : L) ^ n₁ ≠ 0 := pow_ne_zero n₁ u₁.ne_zero
    have hv1 : (v₁ : L) ^ m₁ ≠ 0 := pow_ne_zero m₁ v₁.ne_zero
    field_simp
    calc (u₁ : L) ^ n₂ * (v₁ : L) ^ m₁
        = ((u₀ : L) * (u₁ : L) ^ n₂) * ((v₀ : L) * (v₁ : L) ^ m₁) *
            ((u₀ : L) * (v₀ : L))⁻¹ := by field_simp
      _ = ((v₀ : L) * (v₁ : L) ^ m₂) * ((u₀ : L) * (u₁ : L) ^ n₁) *
            ((u₀ : L) * (v₀ : L))⁻¹ := by rw [h₁, h₂]
      _ = (u₁ : L) ^ n₁ * (v₁ : L) ^ m₂ := by field_simp
  refine ⟨⟨fun hn ↦ ?_, fun hm ↦ ?_⟩, hzpow⟩
  · subst hn
    exact pow_inj_of_notMem_range hL hv₁ (mul_left_cancel₀ v₀.ne_zero (h₁.symm.trans h₂))
  · subst hm
    exact pow_inj_of_notMem_range hL hu₁ (mul_left_cancel₀ u₀.ne_zero (h₁.trans h₂.symm))

/-- If `P : ℕ × ℕ → Prop` has first-coordinate uniqueness and is unbounded, then for every
`M : ℕ` there exists `(n, m)` with `M < n` and `P (n, m)`. -/
theorem exists_fst_gt_of_unbounded (P : ℕ × ℕ → Prop)
    (huniq : ∀ x y : ℕ × ℕ, P x → P y → x.1 = y.1 → x.2 = y.2)
    (hunb : ¬ ∃ C : ℕ, ∀ x : ℕ × ℕ, P x → max x.1 x.2 ≤ C) (M : ℕ) :
    ∃ x : ℕ × ℕ, M < x.1 ∧ P x := by
  classical
  by_contra hno
  push Not at hno
  let f : ℕ → ℕ := fun n ↦
    @dite _ (∃ m : ℕ, P (n, m)) (Classical.propDecidable _)
      (fun h ↦ Classical.choose h) (fun _ ↦ 0)
  let C : ℕ := max M ((Finset.range (M + 1)).sup f)
  refine hunb ⟨C, fun ⟨n, m⟩ hP ↦ ?_⟩
  have hn_le : n ≤ M := by
    by_contra hlt
    exact hno (n, m) (Nat.lt_of_not_ge hlt) hP
  have hex : ∃ m' : ℕ, P (n, m') := ⟨m, hP⟩
  have hm_eq : m = f n := by
    have heq := huniq (n, m) (n, Classical.choose hex) hP (Classical.choose_spec hex) rfl
    dsimp only at heq
    rw [heq]
    simp [f, hex]
  have hm_le : m ≤ (Finset.range (M + 1)).sup f := by
    rw [hm_eq]
    exact Finset.le_sup (Finset.mem_range.mpr (by omega))
  exact max_le (hn_le.trans (le_max_left _ _)) (hm_le.trans (le_max_right _ _))

/-- If `u₀ * u₁^n = v₀ * v₁^m` (`u₁, v₁ ∉ k`) admits solutions with arbitrarily large `n`, then
any two solutions `(n₀, m₀)` and `(n₁, m₁)` with `n₀ < n₁` satisfy `m₀ < m₁` and
`u₁ ^ (n₁ - n₀) = v₁ ^ (m₁ - m₀)`. -/
theorem twoTerm_snd_lt_of_fst_lt {k L : Type*} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    (hL : IsFunctionField k L) {u₀ u₁ v₀ v₁ : Lˣ}
    (hu₁ : (u₁ : L) ∉ Set.range (algebraMap k L))
    (hv₁ : (v₁ : L) ∉ Set.range (algebraMap k L))
    (hlarge : ∀ M : ℕ, ∃ n m : ℕ, M < n ∧ (u₀ : L) * (u₁ : L) ^ n = (v₀ : L) * (v₁ : L) ^ m)
    {n₀ m₀ n₁ m₁ : ℕ}
    (h₀ : (u₀ : L) * (u₁ : L) ^ n₀ = (v₀ : L) * (v₁ : L) ^ m₀)
    (h₁ : (u₀ : L) * (u₁ : L) ^ n₁ = (v₀ : L) * (v₁ : L) ^ m₁)
    (hnlt : n₀ < n₁) :
    m₀ < m₁ ∧ (u₁ : L) ^ (n₁ - n₀) = (v₁ : L) ^ (m₁ - m₀) := by
  obtain ⟨n₂, m₂, hn₂_gt, h₂⟩ := hlarge (n₀ + (n₁ - n₀) * m₀)
  have hz₁ := (twoTerm_eq_iff_and_zpow hL hu₁ hv₁ h₀ h₁).2
  have hz₂ := (twoTerm_eq_iff_and_zpow hL hu₁ hv₁ h₀ h₂).2
  have hpow_eq : (u₁ : L) ^ (((n₁ : ℤ) - n₀) * ((m₂ : ℤ) - m₀)) =
      (u₁ : L) ^ (((n₂ : ℤ) - n₀) * ((m₁ : ℤ) - m₀)) := by
    calc (u₁ : L) ^ (((n₁ : ℤ) - n₀) * ((m₂ : ℤ) - m₀))
        = ((u₁ : L) ^ ((n₁ : ℤ) - n₀)) ^ ((m₂ : ℤ) - m₀) := zpow_mul _ _ _
      _ = ((v₁ : L) ^ ((m₁ : ℤ) - m₀)) ^ ((m₂ : ℤ) - m₀) := by rw [hz₁]
      _ = ((v₁ : L) ^ ((m₂ : ℤ) - m₀)) ^ ((m₁ : ℤ) - m₀) := by
          rw [← zpow_mul, ← zpow_mul, mul_comm]
      _ = ((u₁ : L) ^ ((n₂ : ℤ) - n₀)) ^ ((m₁ : ℤ) - m₀) := by rw [hz₂]
      _ = (u₁ : L) ^ (((n₂ : ℤ) - n₀) * ((m₁ : ℤ) - m₀)) := (zpow_mul _ _ _).symm
  have hmul_eq : ((n₁ : ℤ) - n₀) * ((m₂ : ℤ) - m₀) = ((n₂ : ℤ) - n₀) * ((m₁ : ℤ) - m₀) :=
    zpow_inj_of_notMem_range hL hu₁ hpow_eq
  have hm_lt : m₀ < m₁ := by
    by_contra hm_le
    rw [not_lt] at hm_le
    rcases eq_or_lt_of_le hm_le with heq | hmlt
    · have hm₀₂ : m₀ = m₂ := by
        have hzero : ((n₁ : ℤ) - n₀) * ((m₂ : ℤ) - m₀) = 0 := by
          rw [hmul_eq, heq, sub_self, mul_zero]
        rcases mul_eq_zero.mp hzero with h1 | h2
        · omega
        · omega
      have hn₂_eq := (twoTerm_eq_iff_and_zpow hL hu₁ hv₁ h₀ h₂).1.mpr hm₀₂
      omega
    · have h2 : ((n₁ : ℤ) - n₀) * (m₀ : ℤ) + 1 ≤ (n₂ : ℤ) - n₀ := by
        have hcast : ((n₀ + (n₁ - n₀) * m₀ : ℕ) : ℤ) < (n₂ : ℤ) := Int.ofNat_lt.mpr hn₂_gt
        have hsub : ((n₁ - n₀ : ℕ) : ℤ) = (n₁ : ℤ) - n₀ := Int.ofNat_sub hnlt.le
        push_cast at hcast
        rw [hsub] at hcast
        omega
      have h4 : -(m₀ : ℤ) ≤ (m₂ : ℤ) - m₀ := by omega
      have hlhs : -(((n₁ : ℤ) - n₀) * (m₀ : ℤ)) ≤ ((n₁ : ℤ) - n₀) * ((m₂ : ℤ) - m₀) := by
        have hm := mul_le_mul_of_nonneg_left h4 (by omega : (0 : ℤ) ≤ (n₁ : ℤ) - n₀)
        linarith
      have hneg : (1 : ℤ) ≤ -((m₁ : ℤ) - m₀) := by omega
      have hrhs_neg : ((n₁ : ℤ) - n₀) * (m₀ : ℤ) + 1 ≤
          ((n₂ : ℤ) - n₀) * (-((m₁ : ℤ) - m₀)) := by
        simpa using mul_le_mul h2 hneg (by omega) (by omega)
      have hrhs : ((n₂ : ℤ) - n₀) * ((m₁ : ℤ) - m₀) ≤ -(((n₁ : ℤ) - n₀) * (m₀ : ℤ) + 1) := by
        linarith
      omega
  refine ⟨hm_lt, ?_⟩
  have hn_cast : ((n₁ - n₀ : ℕ) : ℤ) = (n₁ : ℤ) - n₀ := Int.ofNat_sub hnlt.le
  have hm_cast : ((m₁ - m₀ : ℕ) : ℤ) = (m₁ : ℤ) - m₀ := Int.ofNat_sub hm_lt.le
  rw [← zpow_natCast, ← zpow_natCast, hn_cast, hm_cast]
  exact hz₁

end PartitionAndTwoTerm

/-! ### 3. Fuchs–Pethő two-recurrence equation `U_n = V_m` (Lemma 5.1) -/

section TwoRecurrenceEquation

private theorem neg_mem_sUnits {k L : Type*} [Field k] [Field L] [Algebra k L]
    {S : Finset (Place k L)} {u : Lˣ} (hu : u ∈ Place.sUnits S) :
    -u ∈ Place.sUnits S :=
  Place.mem_sUnits_iff.mpr fun P hP ↦ by
    rw [Units.val_neg, P.ord_neg]
    exact Place.mem_sUnits_iff.mp hu P hP

private theorem sUnits_mono {k L : Type*} [Field k] [Field L] [Algebra k L]
    {S S' : Finset (Place k L)} (hsub : S ⊆ S') {u : Lˣ} (hu : u ∈ Place.sUnits S) :
    u ∈ Place.sUnits S' :=
  Place.mem_sUnits_iff.mpr fun P hP ↦ Place.mem_sUnits_iff.mp hu P fun h ↦ hP (hsub h)

private theorem choose_bm_mono {k L : Type*} [Field k] [Field L] [Algebra k L]
    (S : Finset (Place k L)) {m N : ℕ} (hm : m ≤ N + 1) :
    (Nat.choose (m - 1) 2 : ℤ) * ((S.card : ℤ) + max 0 (2 * (genus k L : ℤ) - 2)) ≤
      ((Nat.choose N 2 * (S.card + Int.toNat (max 0 (2 * (genus k L : ℤ) - 2))) : ℕ) : ℤ) := by
  have hch : Nat.choose (m - 1) 2 ≤ Nat.choose N 2 := Nat.choose_le_choose 2 (by omega)
  have hg : (0 : ℤ) ≤ (S.card : ℤ) + max 0 (2 * (genus k L : ℤ) - 2) := by
    have hs : (0 : ℤ) ≤ S.card := Nat.cast_nonneg _
    have hm0 : (0 : ℤ) ≤ max 0 (2 * (genus k L : ℤ) - 2) := le_max_left _ _
    omega
  have hcast : ((Nat.choose N 2 *
      (S.card + Int.toNat (max 0 (2 * (genus k L : ℤ) - 2))) : ℕ) : ℤ) =
      (Nat.choose N 2 : ℤ) * ((S.card : ℤ) + max 0 (2 * (genus k L : ℤ) - 2)) := by
    simp only [Nat.cast_mul, Nat.cast_add]
    congr 1
    rw [Int.toNat_of_nonneg (le_max_left _ _)]
  rw [hcast]
  exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hch) hg

private theorem single_recurrence_zero_bound {k L : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field L] [Algebra k L] (hL : IsFunctionField k L) (S : Finset (Place k L))
    {d : ℕ} (hd : 2 ≤ d) (a α : Fin d → Lˣ) (ha_mem : ∀ i, a i ∈ Place.sUnits S)
    (hα_mem : ∀ i, α i ∈ Place.sUnits S) (hnondeg : IsNonDegenerate k L α) :
    ∃ C : ℕ, ∀ n : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n = 0 → n ≤ C := by
  let M_BM : ℕ :=
    Nat.choose d 2 * (S.card + Int.toNat (max 0 (2 * (genus k L : ℤ) - 2)))
  let C : ℕ := Finset.univ.sup fun p : Fin d × Fin d ↦
    M_BM + Divisor.globalHeight hL (a p.2 / a p.1)
  refine ⟨C, fun n hsum ↦ ?_⟩
  let term : Fin d → Lˣ := fun i ↦ a i * (α i) ^ n
  have hterm_mem : ∀ i : Fin d, term i ∈ Place.sUnits S := fun i ↦
    (Place.sUnits S).mul_mem (ha_mem i) ((Place.sUnits S).pow_mem (hα_mem i) n)
  have hterm_val : ∀ i : Fin d, (term i : L) = (a i : L) * (α i : L) ^ n := fun i ↦ by
    simp [term, Units.val_pow_eq_pow_val]
  have hsum' : ∑ i ∈ (Finset.univ : Finset (Fin d)), (term i : L) = 0 := by
    simpa [LinearRecurrence.binetSeq_apply, hterm_val] using hsum
  have hne_univ : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨I, hIne, _, hIsum, hImin⟩ :=
    exists_minimal_zeroSum_subset Finset.univ (fun i : Fin d ↦ (term i : L)) hsum' hne_univ
  obtain ⟨i₁, hi₁⟩ := hIne
  have hcard2 : 2 ≤ I.card := by
    by_contra hlt
    have hle1 : I.card ≤ 1 := by omega
    have hIeq : I = {i₁} := Finset.Subset.antisymm
      (fun x hx ↦ Finset.mem_singleton.mpr ((Finset.card_le_one.mp hle1) x hx i₁ hi₁))
      (Finset.singleton_subset_iff.mpr hi₁)
    rw [hIeq, Finset.sum_singleton] at hIsum
    exact (term i₁).ne_zero hIsum
  obtain ⟨i₂, hi₂, hi₁₂⟩ : ∃ i₂ ∈ I, i₁ ≠ i₂ := by
    by_contra hno
    push Not at hno
    have hsub : I ⊆ {i₁} := fun x hx ↦ Finset.mem_singleton.mpr (hno x hx).symm
    have hcard1 : I.card ≤ 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton i₁)
    omega
  have hBM := brownawellMasser_minimal_zeroSum_bound hL S I term
    (fun i _ ↦ hterm_mem i) hIsum hImin hi₁ hi₂
  have hIcard : I.card ≤ d + 1 :=
    (Finset.card_le_univ I).trans (by simp)
  have hH : Divisor.globalHeight hL ((a i₁ * (α i₁) ^ n) / (a i₂ * (α i₂) ^ n)) ≤ M_BM := by
    exact_mod_cast hBM.trans (choose_bm_mono S hIcard)
  exact (height_ratio_zpow_bound hL (hnondeg i₁ i₂ hi₁₂) M_BM n hH).trans
    (Finset.le_sup (f := fun p : Fin d × Fin d ↦
      M_BM + Divisor.globalHeight hL (a p.2 / a p.1)) (Finset.mem_univ (i₁, i₂)))

private theorem single_recurrence_eq_const_bound {k L : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [Field L] [Algebra k L] (hL : IsFunctionField k L) (S : Finset (Place k L))
    {d : ℕ} (hd : 2 ≤ d) (a α : Fin d → Lˣ) (ha_mem : ∀ i, a i ∈ Place.sUnits S)
    (hα_mem : ∀ i, α i ∈ Place.sUnits S) (hα_nc : ∀ i, (α i : L) ∉ Set.range (algebraMap k L))
    (hα_nd : IsNonDegenerate k L α) (c : L) :
    ∃ C : ℕ, ∀ n : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n = c → n ≤ C := by
  classical
  rcases eq_or_ne c 0 with rfl | hc0
  · exact single_recurrence_zero_bound hL S hd a α ha_mem hα_mem hα_nd
  · let u₀ : Lˣ := Units.mk0 c hc0
    let S' : Finset (Place k L) := S ∪ (Divisor.principal hL u₀).support
    have hS_sub : S ⊆ S' := Finset.subset_union_left
    have hu₀_mem : u₀ ∈ Place.sUnits S' :=
      mem_sUnits_of_principal_support_subset hL (u := u₀) (S := S') Finset.subset_union_right
    let M_BM : ℕ :=
      Nat.choose d 2 * (S'.card + Int.toNat (max 0 (2 * (genus k L : ℤ) - 2)))
    let C_const : ℕ := Finset.univ.sup fun i : Fin d ↦
      M_BM + Divisor.globalHeight hL (u₀ / a i)
    refine ⟨C_const, fun n hsum ↦ ?_⟩
    let Idx := Fin d ⊕ Unit
    let term : Idx → Lˣ := fun
      | Sum.inl i => a i * (α i) ^ n
      | Sum.inr () => -u₀
    have hterm_mem : ∀ x : Idx, term x ∈ Place.sUnits S' := fun x ↦ by
      rcases x with i | ⟨⟩
      · exact (Place.sUnits S').mul_mem (sUnits_mono hS_sub (ha_mem i))
          ((Place.sUnits S').pow_mem (sUnits_mono hS_sub (hα_mem i)) n)
      · exact neg_mem_sUnits hu₀_mem
    have hterm_sum : ∑ x ∈ (Finset.univ : Finset Idx), (term x : L) = 0 := by
      rw [Fintype.sum_sum_type, Finset.univ_unique (α := Unit), Finset.sum_singleton]
      have h1 : ∑ i : Fin d, (term (Sum.inl i) : L) =
          LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n := by
        simp [term, LinearRecurrence.binetSeq_apply, Units.val_pow_eq_pow_val]
      rw [h1, hsum]
      change c + -c = 0
      exact add_neg_cancel c
    obtain ⟨I, huI, _, hIsum, hImin⟩ :=
      exists_minimal_zeroSum_mem Finset.univ (fun x : Idx ↦ (term x : L))
        hterm_sum (Finset.mem_univ (Sum.inr ()))
    have hIcard : I.card ≤ d + 1 := (Finset.card_le_univ I).trans_eq (by simp [Idx])
    obtain ⟨i₀, hi₀I⟩ : ∃ i₀ : Fin d, Sum.inl i₀ ∈ I := by
      by_contra hno
      push Not at hno
      have hIeq : I = {Sum.inr ()} := Finset.Subset.antisymm
        (fun x hx ↦ by
          rcases x with i | ⟨⟩
          · exact absurd hx (hno i)
          · exact Finset.mem_singleton_self _)
        (Finset.singleton_subset_iff.mpr huI)
      rw [hIeq, Finset.sum_singleton] at hIsum
      exact (-u₀).ne_zero hIsum
    have hBM := brownawellMasser_minimal_zeroSum_bound hL S' I term
      (fun x _ ↦ hterm_mem x) hIsum hImin hi₀I huI
    have hH : Divisor.globalHeight hL ((a i₀ * (α i₀) ^ n) / (-u₀)) ≤ M_BM := by
      exact_mod_cast hBM.trans (choose_bm_mono S' hIcard)
    have hn_le := height_unit_zpow_bound hL (hα_nc i₀) M_BM n hH
    have hneg_eq : (-u₀) / a i₀ = -(u₀ / a i₀) := Units.ext (by simp [neg_div])
    rw [hneg_eq, height_neg] at hn_le
    exact hn_le.trans (Finset.le_sup (f := fun i : Fin d ↦
      M_BM + Divisor.globalHeight hL (u₀ / a i)) (Finset.mem_univ i₀))

private theorem exists_bijection_of_partition_twoTerm {M : Type*} [AddCommGroup M]
    {d₁ d₂ : ℕ} (f₁ : Fin d₁ → M) (f₂ : Fin d₂ → M) (hf₁ : ∀ i, f₁ i ≠ 0) (hf₂ : ∀ j, f₂ j ≠ 0)
    (P : Finset (Finset (Fin d₁ ⊕ Fin d₂)))
    (hPmin : ∀ I ∈ P, I.Nonempty ∧ I ⊆ Finset.univ ∧
      (∑ x ∈ I, match x with | Sum.inl i => f₁ i | Sum.inr j => -f₂ j) = 0 ∧
      ∀ J : Finset (Fin d₁ ⊕ Fin d₂), J.Nonempty → J ⊂ I →
        (∑ x ∈ J, match x with | Sum.inl i => f₁ i | Sum.inr j => -f₂ j) ≠ 0)
    (hPdisj : (P : Set (Finset (Fin d₁ ⊕ Fin d₂))).PairwiseDisjoint id)
    (hPunion : P.biUnion id = Finset.univ)
    (hno_inl : ∀ I ∈ P, ∀ i₁ i₂ : Fin d₁, Sum.inl i₁ ∈ I → Sum.inl i₂ ∈ I → i₁ = i₂)
    (hno_inr : ∀ I ∈ P, ∀ j₁ j₂ : Fin d₂, Sum.inr j₁ ∈ I → Sum.inr j₂ ∈ I → j₁ = j₂) :
    d₁ = d₂ ∧ ∃ σ : Fin d₁ ≃ Fin d₂, ∀ i : Fin d₁, f₁ i = f₂ (σ i) := by
  classical
  have hI_pair : ∀ I ∈ P, ∃ (i : Fin d₁) (j : Fin d₂),
      I = {Sum.inl i, Sum.inr j} ∧ f₁ i = f₂ j := by
    intro I hIP
    obtain ⟨hIne, _, hIsum, _⟩ := hPmin I hIP
    obtain ⟨x₀, hx₀⟩ := hIne
    have hcard_ge2 : 2 ≤ I.card := by
      by_contra hlt
      have hle1 : I.card ≤ 1 := by omega
      have hIeq : I = {x₀} := Finset.Subset.antisymm
        (fun y hy ↦ Finset.mem_singleton.mpr ((Finset.card_le_one.mp hle1) y hy x₀ hx₀))
        (Finset.singleton_subset_iff.mpr hx₀)
      rw [hIeq, Finset.sum_singleton] at hIsum
      rcases x₀ with i | j
      · exact hf₁ i hIsum
      · exact neg_ne_zero.mpr (hf₂ j) hIsum
    obtain ⟨x₁, hx₁, hx₀₁⟩ : ∃ x₁ ∈ I, x₀ ≠ x₁ := by
      by_contra hno
      push Not at hno
      have hsub : I ⊆ {x₀} := fun y hy ↦ Finset.mem_singleton.mpr (hno y hy).symm
      have hle1 : I.card ≤ 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton x₀)
      omega
    obtain ⟨i, j, hiI, hjI⟩ : ∃ (i : Fin d₁) (j : Fin d₂), Sum.inl i ∈ I ∧ Sum.inr j ∈ I := by
      rcases x₀ with i₀ | j₀ <;> rcases x₁ with i₁ | j₁
      · exact absurd (hno_inl I hIP i₀ i₁ hx₀ hx₁) (fun heq ↦ hx₀₁ (by rw [heq]))
      · exact ⟨i₀, j₁, hx₀, hx₁⟩
      · exact ⟨i₁, j₀, hx₁, hx₀⟩
      · exact absurd (hno_inr I hIP j₀ j₁ hx₀ hx₁) (fun heq ↦ hx₀₁ (by rw [heq]))
    have hIeq : I = {Sum.inl i, Sum.inr j} := by
      refine Finset.Subset.antisymm (fun y hy ↦ ?_) ?_
      · rcases y with i' | j'
        · rw [hno_inl I hIP i' i hy hiI]
          exact Finset.mem_insert_self _ _
        · rw [hno_inr I hIP j' j hy hjI]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hiI
        · rw [Finset.mem_singleton.mp hy']
          exact hjI
    have heq : f₁ i = f₂ j := by
      rw [hIeq, Finset.sum_pair (by simp)] at hIsum
      exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hIsum)
    exact ⟨i, j, hIeq, heq⟩
  have hex_unique : ∀ i : Fin d₁, ∃! j : Fin d₂,
      ∃ I ∈ P, I = {Sum.inl i, Sum.inr j} := by
    intro i
    have hi_mem : Sum.inl i ∈ P.biUnion id := hPunion ▸ Finset.mem_univ (Sum.inl i)
    obtain ⟨I, hIP, hiI⟩ := Finset.mem_biUnion.mp hi_mem
    obtain ⟨i', j, hIeq, _⟩ := hI_pair I hIP
    have hii' : i = i' := by
      rcases Finset.mem_insert.mp (hIeq ▸ hiI) with h1 | h2
      · exact Sum.inl.inj h1
      · exact absurd (Finset.mem_singleton.mp h2) (by simp)
    subst hii'
    refine ⟨j, ⟨I, hIP, hIeq⟩, fun j' ⟨I', hI'P, hI'eq⟩ ↦ ?_⟩
    have hII' : I = I' := by
      by_contra hne
      exact Finset.not_disjoint_iff.mpr
        ⟨Sum.inl i, hIeq ▸ Finset.mem_insert_self _ _, hI'eq ▸ Finset.mem_insert_self _ _⟩
        (hPdisj hIP hI'P hne)
    rw [← hII', hIeq] at hI'eq
    rcases Finset.mem_insert.mp
        (hI'eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with h1 | h2
    · exact absurd h1 (by simp)
    · exact Sum.inr.inj (Finset.mem_singleton.mp h2)
  have hex_unique_inv : ∀ j : Fin d₂, ∃! i : Fin d₁,
      ∃ I ∈ P, I = {Sum.inl i, Sum.inr j} := by
    intro j
    have hj_mem : Sum.inr j ∈ P.biUnion id := hPunion ▸ Finset.mem_univ (Sum.inr j)
    obtain ⟨I, hIP, hjI⟩ := Finset.mem_biUnion.mp hj_mem
    obtain ⟨i, j', hIeq, _⟩ := hI_pair I hIP
    have hjj' : j = j' := by
      rcases Finset.mem_insert.mp (hIeq ▸ hjI) with h1 | h2
      · exact absurd h1 (by simp)
      · exact Sum.inr.inj (Finset.mem_singleton.mp h2)
    subst hjj'
    refine ⟨i, ⟨I, hIP, hIeq⟩, fun i' ⟨I', hI'P, hI'eq⟩ ↦ ?_⟩
    have hII' : I = I' := by
      by_contra hne
      exact Finset.not_disjoint_iff.mpr
        ⟨Sum.inr j, hIeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          hI'eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        (hPdisj hIP hI'P hne)
    rw [← hII', hIeq] at hI'eq
    rcases Finset.mem_insert.mp (hI'eq.symm ▸ Finset.mem_insert_self _ _) with h1 | h2
    · exact Sum.inl.inj h1
    · exact absurd (Finset.mem_singleton.mp h2) (by simp)
  let σ : Fin d₁ ≃ Fin d₂ :=
    { toFun := fun i ↦ Classical.choose (hex_unique i)
      invFun := fun j ↦ Classical.choose (hex_unique_inv j)
      left_inv := fun i ↦ ((Classical.choose_spec
        (hex_unique_inv (Classical.choose (hex_unique i)))).2 i
        (Classical.choose_spec (hex_unique i)).1).symm
      right_inv := fun j ↦ ((Classical.choose_spec
        (hex_unique (Classical.choose (hex_unique_inv j)))).2 j
        (Classical.choose_spec (hex_unique_inv j)).1).symm }
  refine ⟨by simpa using Fintype.card_congr σ, σ, fun i ↦ ?_⟩
  obtain ⟨⟨I, hIP, hIeq⟩, _⟩ := Classical.choose_spec (hex_unique i)
  obtain ⟨i', j', hIeq', heq'⟩ := hI_pair I hIP
  have hii' : i = i' := by
    rcases Finset.mem_insert.mp (hIeq' ▸ hIeq ▸ Finset.mem_insert_self _ _) with h1 | h2
    · exact Sum.inl.inj h1
    · exact absurd (Finset.mem_singleton.mp h2) (by simp)
  have hjj' : σ i = j' := by
    rcases Finset.mem_insert.mp
        (hIeq' ▸ hIeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with h1 | h2
    · exact absurd h1 (by simp)
    · exact Sum.inr.inj (Finset.mem_singleton.mp h2)
  subst hii'
  rwa [hjj']

/-- **Fuchs–Pethő two-recurrence dichotomy**: for simple non-degenerate recurrences
`U_n = ∑_{i=1}^{d₁} a_i α_i^n` and `V_m = ∑_{j=1}^{d₂} b_j β_j^m` (`d₁, d₂ ≥ 2`) with no root in
`kˣ`, either all solutions `(n, m) ∈ ℕ²` to `U_n = V_m` satisfy `max n m ≤ C`, or `d₁ = d₂` and
there exist `n₀, m₀ : ℕ`, positive integers `r, s : ℕ` (`0 < r`, `0 < s`), and `σ : Fin d₁ ≃ Fin d₂`
such that `a_i α_i^{n₀} = b_{σ i} β_{σ i}^{m₀}` and `α_i^r = β_{σ i}^s` for all `i`. -/
theorem fuchs_petho_two_recurrence_eq {k L : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field L] [Algebra k L] (hL : IsFunctionField k L) {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (a α : Fin d₁ → Lˣ) (b β : Fin d₂ → Lˣ)
    (hα_nc : ∀ i : Fin d₁, (α i : L) ∉ Set.range (algebraMap k L))
    (hβ_nc : ∀ j : Fin d₂, (β j : L) ∉ Set.range (algebraMap k L))
    (hα_nd : IsNonDegenerate k L α) (hβ_nd : IsNonDegenerate k L β) :
    (∃ C : ℕ, ∀ n m : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n =
        LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m →
      max n m ≤ C) ∨
    (d₁ = d₂ ∧ ∃ (n₀ m₀ r s : ℕ) (σ : Fin d₁ ≃ Fin d₂),
      0 < r ∧ 0 < s ∧
      (∀ i : Fin d₁, (a i : L) * (α i : L) ^ n₀ = (b (σ i) : L) * (β (σ i) : L) ^ m₀ ∧
        (α i : L) ^ r = (β (σ i) : L) ^ s)) := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨hunb, hno_prog⟩ := hnot
  let S : Finset (Place k L) :=
    (Finset.univ.biUnion fun i : Fin d₁ ↦ (Divisor.principal hL (a i)).support) ∪
    (Finset.univ.biUnion fun i : Fin d₁ ↦ (Divisor.principal hL (α i)).support) ∪
    (Finset.univ.biUnion fun j : Fin d₂ ↦ (Divisor.principal hL (b j)).support) ∪
    (Finset.univ.biUnion fun j : Fin d₂ ↦ (Divisor.principal hL (β j)).support)
  have ha_mem : ∀ i, a i ∈ Place.sUnits S := fun i ↦
    mem_sUnits_of_principal_support_subset hL (u := a i) (S := S)
      ((Finset.subset_biUnion_of_mem (fun i' : Fin d₁ ↦ (Divisor.principal hL (a i')).support)
        (Finset.mem_univ i)).trans
        (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)))
  have hα_mem : ∀ i, α i ∈ Place.sUnits S := fun i ↦
    mem_sUnits_of_principal_support_subset hL (u := α i) (S := S)
      ((Finset.subset_biUnion_of_mem (fun i' : Fin d₁ ↦ (Divisor.principal hL (α i')).support)
        (Finset.mem_univ i)).trans
        (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)))
  have hb_mem : ∀ j, b j ∈ Place.sUnits S := fun j ↦
    mem_sUnits_of_principal_support_subset hL (u := b j) (S := S)
      ((Finset.subset_biUnion_of_mem (fun j' : Fin d₂ ↦ (Divisor.principal hL (b j')).support)
        (Finset.mem_univ j)).trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have hβ_mem : ∀ j, β j ∈ Place.sUnits S := fun j ↦
    mem_sUnits_of_principal_support_subset hL (u := β j) (S := S)
      ((Finset.subset_biUnion_of_mem (fun j' : Fin d₂ ↦ (Divisor.principal hL (β j')).support)
        (Finset.mem_univ j)).trans Finset.subset_union_right)
  let M_BM : ℕ :=
    Nat.choose (d₁ + d₂) 2 * (S.card + Int.toNat (max 0 (2 * (genus k L : ℤ) - 2)))
  let B_fst : ℕ := Finset.univ.sup fun p : Fin d₁ × Fin d₁ ↦
    M_BM + Divisor.globalHeight hL (a p.2 / a p.1)
  let B_snd : ℕ := Finset.univ.sup fun p : Fin d₂ × Fin d₂ ↦
    M_BM + Divisor.globalHeight hL (b p.2 / b p.1)
  have hfixed_fst : ∀ n₀ : ℕ, ∃ C_m : ℕ, ∀ m : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n₀ =
        LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m →
      m ≤ C_m := fun n₀ ↦ by
    obtain ⟨C_m, hC_m⟩ := single_recurrence_eq_const_bound hL S hd₂ b β hb_mem hβ_mem hβ_nc hβ_nd
      (LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n₀)
    exact ⟨C_m, fun m hm ↦ hC_m m hm.symm⟩
  have hfixed_snd : ∀ m₀ : ℕ, ∃ C_n : ℕ, ∀ n : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n =
        LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m₀ →
      n ≤ C_n := fun m₀ ↦
    single_recurrence_eq_const_bound hL S hd₁ a α ha_mem hα_mem hα_nc hα_nd
      (LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m₀)
  have hdecomp : ∀ n m : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n =
        LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m →
      B_fst < n → B_snd < m →
      d₁ = d₂ ∧ ∃ σ : Fin d₁ ≃ Fin d₂,
        ∀ i : Fin d₁, (a i : L) * (α i : L) ^ n = (b (σ i) : L) * (β (σ i) : L) ^ m := by
    intro n m heq hn_gt hm_gt
    let Idx := Fin d₁ ⊕ Fin d₂
    let term : Idx → Lˣ := fun
      | Sum.inl i => a i * (α i) ^ n
      | Sum.inr j => -(b j) * (β j) ^ m
    have hterm_mem : ∀ x : Idx, term x ∈ Place.sUnits S := fun x ↦ by
      rcases x with i | j
      · exact (Place.sUnits S).mul_mem (ha_mem i) ((Place.sUnits S).pow_mem (hα_mem i) n)
      · exact (Place.sUnits S).mul_mem (neg_mem_sUnits (hb_mem j))
          ((Place.sUnits S).pow_mem (hβ_mem j) m)
    have hterm_val : (fun x : Idx ↦ (term x : L)) = fun x : Idx ↦ match x with
        | Sum.inl i => (a i : L) * (α i : L) ^ n
        | Sum.inr j => -((b j : L) * (β j : L) ^ m) := by
      ext x
      rcases x with i | j <;> simp [term, Units.val_pow_eq_pow_val]
    have hterm_sum : ∑ x ∈ (Finset.univ : Finset Idx), (term x : L) = 0 := by
      rw [hterm_val, Fintype.sum_sum_type, Finset.sum_neg_distrib]
      have heq' : ∑ i : Fin d₁, (a i : L) * (α i : L) ^ n =
          ∑ j : Fin d₂, (b j : L) * (β j : L) ^ m := by
        simpa [LinearRecurrence.binetSeq_apply] using heq
      rw [heq', add_neg_cancel]
    obtain ⟨P, hPmin, hPdisj, hPunion⟩ :=
      exists_minimal_zeroSum_partition Finset.univ (fun x : Idx ↦ (term x : L)) hterm_sum
    have hno_inl : ∀ I ∈ P, ∀ i₁ i₂ : Fin d₁, Sum.inl i₁ ∈ I → Sum.inl i₂ ∈ I → i₁ = i₂ := by
      intro I hIP i₁ i₂ hi₁ hi₂
      by_contra hi₁₂
      obtain ⟨_, _, hIsum, hImin⟩ := hPmin I hIP
      have hIcard : I.card ≤ d₁ + d₂ + 1 := (Finset.card_le_univ I).trans (by simp [Idx])
      have hBM := brownawellMasser_minimal_zeroSum_bound hL S I term
        (fun x _ ↦ hterm_mem x) hIsum hImin hi₁ hi₂
      have hH : Divisor.globalHeight hL ((a i₁ * (α i₁) ^ n) / (a i₂ * (α i₂) ^ n)) ≤ M_BM := by
        exact_mod_cast hBM.trans (choose_bm_mono S hIcard)
      have hn_le := (height_ratio_zpow_bound hL (hα_nd i₁ i₂ hi₁₂) M_BM n hH).trans
        (Finset.le_sup (f := fun p : Fin d₁ × Fin d₁ ↦
          M_BM + Divisor.globalHeight hL (a p.2 / a p.1)) (Finset.mem_univ (i₁, i₂)))
      omega
    have hno_inr : ∀ I ∈ P, ∀ j₁ j₂ : Fin d₂, Sum.inr j₁ ∈ I → Sum.inr j₂ ∈ I → j₁ = j₂ := by
      intro I hIP j₁ j₂ hj₁ hj₂
      by_contra hj₁₂
      obtain ⟨_, _, hIsum, hImin⟩ := hPmin I hIP
      have hIcard : I.card ≤ d₁ + d₂ + 1 := (Finset.card_le_univ I).trans (by simp [Idx])
      have hBM := brownawellMasser_minimal_zeroSum_bound hL S I term
        (fun x _ ↦ hterm_mem x) hIsum hImin hj₁ hj₂
      have hdiv_eq : term (Sum.inr j₁) / term (Sum.inr j₂) =
          (b j₁ * (β j₁) ^ m) / (b j₂ * (β j₂) ^ m) :=
        Units.ext (by simp [term, Units.val_div_eq_div_val, neg_div_neg_eq])
      rw [hdiv_eq] at hBM
      have hH : Divisor.globalHeight hL ((b j₁ * (β j₁) ^ m) / (b j₂ * (β j₂) ^ m)) ≤ M_BM := by
        exact_mod_cast hBM.trans (choose_bm_mono S hIcard)
      have hm_le := (height_ratio_zpow_bound hL (hβ_nd j₁ j₂ hj₁₂) M_BM m hH).trans
        (Finset.le_sup (f := fun p : Fin d₂ × Fin d₂ ↦
          M_BM + Divisor.globalHeight hL (b p.2 / b p.1)) (Finset.mem_univ (j₁, j₂)))
      omega
    rw [hterm_val] at hPmin
    exact exists_bijection_of_partition_twoTerm
      (fun i ↦ (a i : L) * (α i : L) ^ n) (fun j ↦ (b j : L) * (β j : L) ^ m)
      (fun i ↦ mul_ne_zero (a i).ne_zero (pow_ne_zero n (α i).ne_zero))
      (fun j ↦ mul_ne_zero (b j).ne_zero (pow_ne_zero m (β j).ne_zero))
      P hPmin hPdisj hPunion hno_inl hno_inr
  let C_fst : ℕ := (Finset.range (B_fst + 1)).sup fun n₀ ↦ Classical.choose (hfixed_fst n₀)
  let C_snd : ℕ := (Finset.range (B_snd + 1)).sup fun m₀ ↦ Classical.choose (hfixed_snd m₀)
  have hlarge_both : ∀ M : ℕ, ∃ n m : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n =
        LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m ∧
      B_fst < n ∧ B_snd < m ∧ M < max n m := by
    intro M
    obtain ⟨n, m, heq, hmax⟩ := hunb (max M (max B_fst (max B_snd (max C_fst C_snd))))
    have hn_gt : B_fst < n := by
      by_contra hn_le
      rw [not_lt] at hn_le
      have hm_le : m ≤ C_fst := (Classical.choose_spec (hfixed_fst n) m heq).trans
        (Finset.le_sup (f := fun n₀ ↦ Classical.choose (hfixed_fst n₀))
          (Finset.mem_range.mpr (by omega)))
      omega
    have hm_gt : B_snd < m := by
      by_contra hm_le
      rw [not_lt] at hm_le
      have hn_le : n ≤ C_snd := (Classical.choose_spec (hfixed_snd m) n heq).trans
        (Finset.le_sup (f := fun m₀ ↦ Classical.choose (hfixed_snd m₀))
          (Finset.mem_range.mpr (by omega)))
      omega
    exact ⟨n, m, heq, hn_gt, hm_gt, by omega⟩
  have hd_eq : d₁ = d₂ := by
    obtain ⟨n, m, heq, hn_gt, hm_gt, _⟩ := hlarge_both 0
    exact (hdecomp n m heq hn_gt hm_gt).1
  subst hd_eq
  let P_perm : (Fin d₁ ≃ Fin d₁) → (ℕ × ℕ) → Prop := fun σ x ↦
    ∀ i : Fin d₁, (a i : L) * (α i : L) ^ x.1 = (b (σ i) : L) * (β (σ i) : L) ^ x.2
  obtain ⟨σ, hσ_unb⟩ : ∃ σ : Fin d₁ ≃ Fin d₁,
      ¬ ∃ C : ℕ, ∀ x : ℕ × ℕ, P_perm σ x → max x.1 x.2 ≤ C := by
    by_contra hall_bdd
    push Not at hall_bdd
    let C_perm : ℕ := Finset.univ.sup fun σ : Fin d₁ ≃ Fin d₁ ↦ Classical.choose (hall_bdd σ)
    obtain ⟨n, m, heq, hn_gt, hm_gt, hmax⟩ := hlarge_both C_perm
    obtain ⟨_, σ, hσ⟩ := hdecomp n m heq hn_gt hm_gt
    have hle_perm : max n m ≤ C_perm :=
      (Classical.choose_spec (hall_bdd σ) (n, m) hσ).trans
        (Finset.le_sup (f := fun σ' : Fin d₁ ≃ Fin d₁ ↦ Classical.choose (hall_bdd σ'))
          (Finset.mem_univ σ))
    omega
  let i₀ : Fin d₁ := ⟨0, by omega⟩
  have huniq : ∀ x y : ℕ × ℕ, P_perm σ x → P_perm σ y → x.1 = y.1 → x.2 = y.2 :=
    fun x y hx hy hfst ↦
      (twoTerm_eq_iff_and_zpow hL (hα_nc i₀) (hβ_nc (σ i₀)) (hx i₀) (hy i₀)).1.mp hfst
  have hlarge := exists_fst_gt_of_unbounded (P_perm σ) huniq hσ_unb
  obtain ⟨⟨n₀, m₀⟩, _, h₀⟩ := hlarge 0
  obtain ⟨⟨n₁, m₁⟩, hnlt, h₁⟩ := hlarge n₀
  dsimp only at hnlt
  have hlarge_i : ∀ i : Fin d₁, ∀ M : ℕ, ∃ n m : ℕ,
      M < n ∧ (a i : L) * (α i : L) ^ n = (b (σ i) : L) * (β (σ i) : L) ^ m := by
    intro i M
    obtain ⟨⟨n, m⟩, hn_gt, hP⟩ := hlarge M
    exact ⟨n, m, hn_gt, hP i⟩
  obtain ⟨hmlt, _⟩ :=
    twoTerm_snd_lt_of_fst_lt hL (hα_nc i₀) (hβ_nc (σ i₀)) (hlarge_i i₀) (h₀ i₀) (h₁ i₀) hnlt
  obtain ⟨i_bad, hi_imp⟩ :=
    hno_prog rfl n₀ m₀ (n₁ - n₀) (m₁ - m₀) σ (Nat.sub_pos_of_lt hnlt) (Nat.sub_pos_of_lt hmlt)
  exact hi_imp (h₀ i_bad) (twoTerm_snd_lt_of_fst_lt hL (hα_nc i_bad) (hβ_nc (σ i_bad))
    (hlarge_i i_bad) (h₀ i_bad) (h₁ i_bad) hnlt).2

/-- **Exact characterization of infinitely many solutions to `U_n = V_m`**: for simple
non-degenerate recurrences `U_n` and `V_m` (`d₁, d₂ ≥ 2`) with no root in `kˣ`, `U_n = V_m` admits
solutions `(n, m) ∈ ℕ²` with arbitrarily large `max n m` if and only if `d₁ = d₂` and there exist
`n₀, m₀ : ℕ`, `r, s : ℕ` with `0 < r` and `0 < s`, and `σ : Fin d₁ ≃ Fin d₂` matching
`(a_i α_i^{n₀}, α_i^r)` with `(b_{σ i} β_{σ i}^{m₀}, β_{σ i}^s)`. -/
theorem infinite_solutions_two_recurrence_iff {k L : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field L] [Algebra k L] (hL : IsFunctionField k L) {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (a α : Fin d₁ → Lˣ) (b β : Fin d₂ → Lˣ)
    (hα_nc : ∀ i : Fin d₁, (α i : L) ∉ Set.range (algebraMap k L))
    (hβ_nc : ∀ j : Fin d₂, (β j : L) ∉ Set.range (algebraMap k L))
    (hα_nd : IsNonDegenerate k L α) (hβ_nd : IsNonDegenerate k L β) :
    (¬ ∃ C : ℕ, ∀ n m : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n =
        LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m →
      max n m ≤ C) ↔
    (d₁ = d₂ ∧ ∃ (n₀ m₀ r s : ℕ) (σ : Fin d₁ ≃ Fin d₂),
      0 < r ∧ 0 < s ∧
      (∀ i : Fin d₁, (a i : L) * (α i : L) ^ n₀ = (b (σ i) : L) * (β (σ i) : L) ^ m₀ ∧
        (α i : L) ^ r = (β (σ i) : L) ^ s)) := by
  refine ⟨fun hunb ↦ (fuchs_petho_two_recurrence_eq hL hd₁ hd₂ a α b β
    hα_nc hβ_nc hα_nd hβ_nd).resolve_left hunb, ?_⟩
  rintro ⟨rfl, n₀, m₀, r, s, σ, hr, hs, hmatch⟩ ⟨C, hC⟩
  have hsol : ∀ t : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) (n₀ + r * t) =
        LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) (m₀ + s * t) := by
    intro t
    simp only [LinearRecurrence.binetSeq_apply]
    rw [← Equiv.sum_comp σ (fun j ↦ (b j : L) * (β j : L) ^ (m₀ + s * t))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨hinit, hstep⟩ := hmatch i
    calc (a i : L) * (α i : L) ^ (n₀ + r * t)
        = ((a i : L) * (α i : L) ^ n₀) * ((α i : L) ^ r) ^ t := by
          rw [pow_add, pow_mul]
          ring
      _ = ((b (σ i) : L) * (β (σ i) : L) ^ m₀) * ((β (σ i) : L) ^ s) ^ t := by
          rw [hinit, hstep]
      _ = (b (σ i) : L) * (β (σ i) : L) ^ (m₀ + s * t) := by
          rw [pow_add, pow_mul]
          ring
  have hle := hC (n₀ + r * (C + 1)) (m₀ + s * (C + 1)) (hsol (C + 1))
  have h1 : C + 1 ≤ n₀ + r * (C + 1) := by nlinarith
  have h2 : n₀ + r * (C + 1) ≤ C := (le_max_left _ _).trans hle
  omega

/-- **Inhomogeneous two-recurrence bound**: for simple non-degenerate recurrences `U_n` and `V_m`
(`d₁, d₂ ≥ 2`) with no root in `kˣ` and any nonzero constant `c : Lˣ`, all solutions `(n, m) ∈ ℕ²`
to `U_n + V_m = c` satisfy `max n m ≤ C`. -/
theorem two_recurrence_eq_const_bound {k L : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field L] [Algebra k L] (hL : IsFunctionField k L) {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (a α : Fin d₁ → Lˣ) (b β : Fin d₂ → Lˣ)
    (hα_nc : ∀ i : Fin d₁, (α i : L) ∉ Set.range (algebraMap k L))
    (hβ_nc : ∀ j : Fin d₂, (β j : L) ∉ Set.range (algebraMap k L))
    (hα_nd : IsNonDegenerate k L α) (hβ_nd : IsNonDegenerate k L β) (c : Lˣ) :
    ∃ C : ℕ, ∀ n m : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n +
        LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m = (c : L) →
      max n m ≤ C := by
  classical
  let S : Finset (Place k L) :=
    (Divisor.principal hL c).support ∪
    (Finset.univ.biUnion fun i : Fin d₁ ↦ (Divisor.principal hL (a i)).support) ∪
    (Finset.univ.biUnion fun i : Fin d₁ ↦ (Divisor.principal hL (α i)).support) ∪
    (Finset.univ.biUnion fun j : Fin d₂ ↦ (Divisor.principal hL (b j)).support) ∪
    (Finset.univ.biUnion fun j : Fin d₂ ↦ (Divisor.principal hL (β j)).support)
  have hc_mem : c ∈ Place.sUnits S :=
    mem_sUnits_of_principal_support_subset hL (u := c) (S := S)
      (Finset.subset_union_left.trans (Finset.subset_union_left.trans
        (Finset.subset_union_left.trans Finset.subset_union_left)))
  have ha_mem : ∀ i, a i ∈ Place.sUnits S := fun i ↦
    mem_sUnits_of_principal_support_subset hL (u := a i) (S := S)
      ((Finset.subset_biUnion_of_mem (fun i' : Fin d₁ ↦ (Divisor.principal hL (a i')).support)
        (Finset.mem_univ i)).trans (Finset.subset_union_right.trans
          (Finset.subset_union_left.trans
            (Finset.subset_union_left.trans Finset.subset_union_left))))
  have hα_mem : ∀ i, α i ∈ Place.sUnits S := fun i ↦
    mem_sUnits_of_principal_support_subset hL (u := α i) (S := S)
      ((Finset.subset_biUnion_of_mem (fun i' : Fin d₁ ↦ (Divisor.principal hL (α i')).support)
        (Finset.mem_univ i)).trans (Finset.subset_union_right.trans
          (Finset.subset_union_left.trans Finset.subset_union_left)))
  have hb_mem : ∀ j, b j ∈ Place.sUnits S := fun j ↦
    mem_sUnits_of_principal_support_subset hL (u := b j) (S := S)
      ((Finset.subset_biUnion_of_mem (fun j' : Fin d₂ ↦ (Divisor.principal hL (b j')).support)
        (Finset.mem_univ j)).trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have hβ_mem : ∀ j, β j ∈ Place.sUnits S := fun j ↦
    mem_sUnits_of_principal_support_subset hL (u := β j) (S := S)
      ((Finset.subset_biUnion_of_mem (fun j' : Fin d₂ ↦ (Divisor.principal hL (β j')).support)
        (Finset.mem_univ j)).trans Finset.subset_union_right)
  let M_BM : ℕ :=
    Nat.choose (d₁ + d₂) 2 * (S.card + Int.toNat (max 0 (2 * (genus k L : ℤ) - 2)))
  let B_fst : ℕ := Finset.univ.sup fun i : Fin d₁ ↦ M_BM + Divisor.globalHeight hL (c / a i)
  let B_snd : ℕ := Finset.univ.sup fun j : Fin d₂ ↦ M_BM + Divisor.globalHeight hL (c / b j)
  have hfixed_fst : ∀ n₀ : ℕ, ∃ C_m : ℕ, ∀ m : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n₀ +
        LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m = (c : L) →
      m ≤ C_m := fun n₀ ↦ by
    obtain ⟨C_m, hC_m⟩ := single_recurrence_eq_const_bound hL S hd₂ b β hb_mem hβ_mem hβ_nc hβ_nd
      ((c : L) - LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n₀)
    exact ⟨C_m, fun m hm ↦ hC_m m (eq_sub_of_add_eq' hm)⟩
  have hfixed_snd : ∀ m₀ : ℕ, ∃ C_n : ℕ, ∀ n : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n +
        LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m₀ = (c : L) →
      n ≤ C_n := fun m₀ ↦ by
    obtain ⟨C_n, hC_n⟩ := single_recurrence_eq_const_bound hL S hd₁ a α ha_mem hα_mem hα_nc hα_nd
      ((c : L) - LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m₀)
    exact ⟨C_n, fun n hn ↦ hC_n n (eq_sub_of_add_eq hn)⟩
  let C_fst : ℕ := (Finset.range (B_fst + 1)).sup fun n₀ ↦ Classical.choose (hfixed_fst n₀)
  let C_snd : ℕ := (Finset.range (B_snd + 1)).sup fun m₀ ↦ Classical.choose (hfixed_snd m₀)
  refine ⟨max B_fst (max B_snd (max C_fst C_snd)), fun n m hsum ↦ ?_⟩
  have h_or : n ≤ B_fst ∨ m ≤ B_snd := by
    let Idx := (Fin d₁ ⊕ Fin d₂) ⊕ Unit
    let term : Idx → Lˣ := fun
      | Sum.inl (Sum.inl i) => a i * (α i) ^ n
      | Sum.inl (Sum.inr j) => b j * (β j) ^ m
      | Sum.inr () => -c
    have hterm_mem : ∀ x : Idx, term x ∈ Place.sUnits S := fun x ↦ by
      rcases x with (i | j) | ⟨⟩
      · exact (Place.sUnits S).mul_mem (ha_mem i) ((Place.sUnits S).pow_mem (hα_mem i) n)
      · exact (Place.sUnits S).mul_mem (hb_mem j) ((Place.sUnits S).pow_mem (hβ_mem j) m)
      · exact neg_mem_sUnits hc_mem
    have hterm_sum : ∑ x ∈ (Finset.univ : Finset Idx), (term x : L) = 0 := by
      rw [Fintype.sum_sum_type, Finset.univ_unique (α := Unit), Finset.sum_singleton,
        Fintype.sum_sum_type]
      have h1 : ∑ i : Fin d₁, (term (Sum.inl (Sum.inl i)) : L) =
          LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n := by
        simp [term, LinearRecurrence.binetSeq_apply, Units.val_pow_eq_pow_val]
      have h2 : ∑ j : Fin d₂, (term (Sum.inl (Sum.inr j)) : L) =
          LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m := by
        simp [term, LinearRecurrence.binetSeq_apply, Units.val_pow_eq_pow_val]
      rw [h1, h2, hsum]
      exact add_neg_cancel (c : L)
    obtain ⟨I, huI, _, hIsum, hImin⟩ :=
      exists_minimal_zeroSum_mem Finset.univ (fun x : Idx ↦ (term x : L))
        hterm_sum (Finset.mem_univ (Sum.inr ()))
    have hIcard : I.card ≤ d₁ + d₂ + 1 :=
      (Finset.card_le_univ I).trans_eq (by simp [Idx, add_assoc])
    obtain ⟨x₀, hx₀I, hx₀_ne⟩ : ∃ x₀ ∈ I, x₀ ≠ Sum.inr () := by
      by_contra hno
      push Not at hno
      have hIeq : I = {Sum.inr ()} := Finset.Subset.antisymm
        (fun x hx ↦ Finset.mem_singleton.mpr (hno x hx))
        (Finset.singleton_subset_iff.mpr huI)
      rw [hIeq, Finset.sum_singleton] at hIsum
      exact (-c).ne_zero hIsum
    have hBM := brownawellMasser_minimal_zeroSum_bound hL S I term
      (fun x _ ↦ hterm_mem x) hIsum hImin hx₀I huI
    rcases x₀ with (i | j) | ⟨⟩
    · refine Or.inl ?_
      have hH : Divisor.globalHeight hL ((a i * (α i) ^ n) / (-c)) ≤ M_BM := by
        exact_mod_cast hBM.trans (choose_bm_mono S hIcard)
      have hn_le := height_unit_zpow_bound hL (hα_nc i) M_BM n hH
      have hneg_eq : (-c) / a i = -(c / a i) := Units.ext (by simp [neg_div])
      rw [hneg_eq, height_neg] at hn_le
      exact hn_le.trans (Finset.le_sup (f := fun i' : Fin d₁ ↦
        M_BM + Divisor.globalHeight hL (c / a i')) (Finset.mem_univ i))
    · refine Or.inr ?_
      have hH : Divisor.globalHeight hL ((b j * (β j) ^ m) / (-c)) ≤ M_BM := by
        exact_mod_cast hBM.trans (choose_bm_mono S hIcard)
      have hm_le := height_unit_zpow_bound hL (hβ_nc j) M_BM m hH
      have hneg_eq : (-c) / b j = -(c / b j) := Units.ext (by simp [neg_div])
      rw [hneg_eq, height_neg] at hm_le
      exact hm_le.trans (Finset.le_sup (f := fun j' : Fin d₂ ↦
        M_BM + Divisor.globalHeight hL (c / b j')) (Finset.mem_univ j))
    · exact absurd rfl hx₀_ne
  rcases h_or with hn_le | hm_le
  · have hm_le : m ≤ C_fst := (Classical.choose_spec (hfixed_fst n) m hsum).trans
      (Finset.le_sup (f := fun n₀ ↦ Classical.choose (hfixed_fst n₀))
        (Finset.mem_range.mpr (by omega)))
    omega
  · have hn_le : n ≤ C_snd := (Classical.choose_spec (hfixed_snd m) n hsum).trans
      (Finset.le_sup (f := fun m₀ ↦ Classical.choose (hfixed_snd m₀))
        (Finset.mem_range.mpr (by omega)))
    omega

end TwoRecurrenceEquation

end Papers.arxiv_2408_09448
