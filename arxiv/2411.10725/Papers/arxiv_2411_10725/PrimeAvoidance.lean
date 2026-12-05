module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Nasehpour, "Covering conditions for
   ideals in semirings", arXiv:2411.10725, https://arxiv.org/abs/2411.10725, DOI:
   https://doi.org/10.1142/s0219498826502555. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2411_10725.Defs
public import Papers.arxiv_2411_10725.RingoidIdeals
public import Papers.arxiv_2411_10725.SemiringIdeals
import Mathlib.Tactic.FinCases

/-!
# Prime Avoidance Theorems for Ringoids and Semirings

This module formalizes Section 3 (`\label{sec:pat}`, lines 495–563) of Peyman Nasehpour's paper
*"Covering conditions for ideals in semirings"* (`arXiv:2411.10725`), establishing prime avoidance
for ringoids, nonassociative semirings, and associative semirings (with up to two non-prime
subtractive ideals), the austere-extension counterexample showing necessity of subtractivity,
prime covering of finite unions of proper semimodule annihilators under a.c.c., the Zariski-open
topological interpretation on `TwoSidedPrimeSpectrum`, and Davis' prime avoidance lemma. All
results are proved under standard Lean axioms.

## Main declarations

* `prime_avoidance_ringoid`, `prime_avoidance_ringoid_subset`: prime avoidance for ringoids.
* `prime_avoidance_nonAssocSemiring`: prime avoidance corollary for nonassociative semirings.
* `exists_mul_chain_notMem_prime`, `prime_avoidance_semiring_finset`, `prime_avoidance_semiring`,
  `prime_avoidance_semiring_of_isTwoSidedPrime`, `prime_avoidance_commSemiring`,
  `prime_avoidance_commSemiring_of_isPrime`: prime avoidance for semirings and commutative
  semirings with at most two non-prime subtractive ideals.
* `austereIdealOfMulIdeal`, `austereExtendIdeal`, `austereExtendUnion`, `nosubtractivenoPAL`,
  `nosubtractivenoPAL_zmod6`, `nosubtractivenoPAL_n_one_false`: failure of prime avoidance without
  subtractivity via `AustereExtension`, concrete witness on `ZMod 6`, and `n = 1` disproof on `ℚ`.
* `exists_maximal_proper_annihilator_ge`, `contained_proper_annihilator_union_contained_prime`,
  `containedannihilatorcontainedprime_unrepaired_false`: prime annihilator covering under a.c.c.
  on proper `M`-annihilator ideals and counterexample without properness on `ℤ` and `ZMod 2`.
* `principalOpen`, `mem_principalOpen_iff`, `isOpen_principalOpen`, `prime_avoidance_topology`:
  principal open subsets `D(x)` and topological prime avoidance on `TwoSidedPrimeSpectrum S`.
* `davis_prime_avoidance`, `davis_prime_avoidance_commSemiring`: Davis' prime avoidance lemma for
  semirings and commutative semirings.

## Source correspondence

* `main.tex` (`arXiv:2411.10725`), Section 3 (lines 495–563):
  * Theorem `\label{PALforringoids}` (lines 497–503): `prime_avoidance_ringoid`,
    `prime_avoidance_ringoid_subset`.
  * Corollary (lines 507–509): `prime_avoidance_nonAssocSemiring`.
  * Theorem `\label{PALforsemirings}` (lines 513–519): `prime_avoidance_semiring_finset`,
    `prime_avoidance_semiring`, `prime_avoidance_commSemiring`.
  * Example `\label{nosubtractivenoPAL}` (lines 521–523): `nosubtractivenoPAL`,
    `nosubtractivenoPAL_zmod6`, `nosubtractivenoPAL_n_one_false`.
  * Theorem `\label{containedannihilatorcontainedprime}` (lines 533–539):
    `contained_proper_annihilator_union_contained_prime`,
    `containedannihilatorcontainedprime_unrepaired_false`.
  * Theorem `\label{primeavoidancetopology}` (lines 545–551): `principalOpen`,
    `prime_avoidance_topology`.
  * Theorem `\label{Davisprimeavoidancelemma}` (lines 553–558): `davis_prime_avoidance`,
    `davis_prime_avoidance_commSemiring`.

## Formalization Notes formalized with counterexamples

1. **Example (`\label{nosubtractivenoPAL}`, line 522)**: requires `2 ≤ n` pairwise distinct
   maximal ideals (for `n = 1`, `I = M 0`, so `I ≤ M 0` holds). Formalized with the repaired
   construction `nosubtractivenoPAL`, non-vacuous witness `nosubtractivenoPAL_zmod6` on `ZMod 6`,
   and `n = 1` disproof `nosubtractivenoPAL_n_one_false` on `ℚ`.
2. **Theorem (`\label{containedannihilatorcontainedprime}`, line 534)**: requires the
   `M`-annihilator ideals in the finite union to be proper (`A i ≠ ⊤`), because `⊤ = Ann({0})` is
   always an `M`-annihilator ideal. Formalized with the repaired theorem
   `contained_proper_annihilator_union_contained_prime` and counterexample
   `containedannihilatorcontainedprime_unrepaired_false` on `S = ℤ`, `M = ZMod 2`, `I = 3ℤ`.
-/

public section

namespace Papers.arxiv_2411_10725

/-! ### Prime avoidance for ringoids and nonassociative semirings -/

section PrimeAvoidanceRingoid

/-- Prime avoidance for ringoids: if `P₁, …, Pₙ` are subtractive prime ideals of a ringoid `R` and
an ideal `I` satisfies `I ⊈ Pᵢ` for all `i`, then there exists `a ∈ I` outside `⋃ i, P i`. -/
theorem prime_avoidance_ringoid {R : Type*} [Distrib R] {n : ℕ}
    (P : Fin n → RingoidIdeal R)
    (hP : ∀ i : Fin n, (P i).IsSubtractive ∧ (P i).IsPrime)
    (I : RingoidIdeal R)
    (hnot : ∀ i : Fin n, ¬ (I : Set R) ⊆ (P i : Set R)) :
    ∃ a ∈ I, a ∉ ⋃ i : Fin n, (P i : Set R) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact let ⟨a, ha⟩ := I.nonempty; ⟨a, ha, by simp⟩
    | 1 =>
      obtain ⟨a, haI, haP⟩ := Set.not_subset.mp (hnot 0)
      exact ⟨a, haI, by
        simp only [Set.mem_iUnion, SetLike.mem_coe, not_exists]
        exact fun i ↦ Subsingleton.elim i 0 ▸ haP⟩
    | 2 =>
      by_contra h
      push Not at h
      have hsub : (I : Set R) ⊆ (P 0 : Set R) ∪ (P 1 : Set R) := fun a ha ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h a ha)
        fin_cases i
        · exact Or.inl hi
        · exact Or.inr hi
      rcases avoidance_of_subtractive_ideals hsub (hP 0).1 (hP 1).1 with h0 | h1
      · exact hnot 0 h0
      · exact hnot 1 h1
    | m + 3 =>
      have hstep : ∀ i : Fin (m + 3), ∃ a ∈ I, ∀ k : Fin (m + 3), k ≠ i → a ∉ P k := fun i ↦ by
        obtain ⟨a, haI, haNot⟩ := ih (m + 2) (Nat.lt_succ_self (m + 2))
          (fun j : Fin (m + 2) ↦ P (i.succAbove j))
          (fun j ↦ hP (i.succAbove j)) (fun j ↦ hnot (i.succAbove j))
        refine ⟨a, haI, fun k hki hkP ↦ haNot ?_⟩
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        exact Set.mem_iUnion.mpr ⟨j, hkP⟩
      classical
      choose a haI haNot using hstep
      by_cases hex : ∃ i : Fin (m + 3), a i ∉ P i
      · obtain ⟨i, hi⟩ := hex
        refine ⟨a i, haI i, ?_⟩
        simp only [Set.mem_iUnion, SetLike.mem_coe, not_exists]
        exact fun k ↦ if hki : k = i then hki ▸ hi else haNot i k hki
      · push Not at hex
        choose b hbI hbNotP hbP using
          behrens_lemma (by omega : 2 ≤ m + 3) P (fun i ↦ (hP i).2) I
            (fun i ↦ ⟨a i, haI i, hex i, haNot i⟩)
        obtain ⟨s, hs⟩ := parenthesizedSums_nonempty (xs := List.ofFn b) (by simp)
        refine ⟨s, mem_of_mem_parenthesizedSums hs fun y hy ↦ by
            obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hy; exact hbI l, ?_⟩
        simp only [Set.mem_iUnion, SetLike.mem_coe, not_exists]
        exact fun k hsk ↦ hbNotP k
          (general_subtractivity_fin (hP k).1 hs hsk k fun l hlk ↦ hbP l k hlk.symm)

/-- Contrapositive form of prime avoidance for ringoids: if an ideal `I` is contained in a finite
union of subtractive prime ideals `P₁, …, Pₙ`, then `I ⊆ Pᵢ` for some `i`. -/
theorem prime_avoidance_ringoid_subset {R : Type*} [Distrib R] {n : ℕ}
    (P : Fin n → RingoidIdeal R)
    (hP : ∀ i : Fin n, (P i).IsSubtractive ∧ (P i).IsPrime)
    (I : RingoidIdeal R)
    (hsub : (I : Set R) ⊆ ⋃ i : Fin n, (P i : Set R)) :
    ∃ i : Fin n, (I : Set R) ⊆ (P i : Set R) := by
  by_contra! hnot
  obtain ⟨a, haI, hanot⟩ := prime_avoidance_ringoid P hP I hnot
  exact hanot (hsub haI)

/-- Prime avoidance for nonassociative semirings (holds for every `NonAssocSemiring S`, and in
particular every nontrivial NA-semiring): if an ideal `I` is not contained in any subtractive
prime ideal `Pᵢ`, then `I` is not contained in their union. -/
theorem prime_avoidance_nonAssocSemiring {S : Type*} [NonAssocSemiring S] {n : ℕ}
    (P : Fin n → RingoidIdeal S)
    (hP : ∀ i : Fin n, (P i).IsSubtractive ∧ (P i).IsPrime)
    (I : RingoidIdeal S)
    (hnot : ∀ i : Fin n, ¬ (I : Set S) ⊆ (P i : Set S)) :
    ¬ (I : Set S) ⊆ ⋃ i : Fin n, (P i : Set S) := fun hsub ↦
  let ⟨_, haI, hanot⟩ := prime_avoidance_ringoid P hP I hnot
  hanot (hsub haI)

end PrimeAvoidanceRingoid

/-! ### Prime avoidance for semirings -/

section PrimeAvoidanceSemiring

/-- Iterated product criterion for a two-sided prime ideal `P` of a semiring `S`: given a nonempty
finite family of elements `x j ∈ I ∩ Q j` outside `P`, there exists `a ∈ I` lying in every `Q j`
with `a ∉ P`. -/
theorem exists_mul_chain_notMem_prime {S ι : Type*} [Semiring S] {P : Ideal S}
    (hP : P.IsTwoSidedPrime) {I : Ideal S} {t : Finset ι} (ht : t.Nonempty)
    {Q : ι → Ideal S} (hQ2 : ∀ j ∈ t, (Q j).IsTwoSided)
    {x : ι → S} (hxI : ∀ j ∈ t, x j ∈ I) (hxQ : ∀ j ∈ t, x j ∈ Q j)
    (hxP : ∀ j ∈ t, x j ∉ P) :
    ∃ a ∈ I, a ∉ P ∧ ∀ j ∈ t, a ∈ Q j := by
  have hprim := (Ideal.isTwoSidedPrime_iff_forall_mul_mem.mp hP).2.2
  refine Finset.Nonempty.cons_induction (s := t) ?_ ?_ ht hQ2 hxI hxQ hxP
  · intro j _ hxI' hxQ' hxP'
    exact ⟨x j, hxI' j (Finset.mem_singleton_self j), hxP' j (Finset.mem_singleton_self j),
      fun i hi ↦ Finset.mem_singleton.mp hi ▸ hxQ' j (Finset.mem_singleton_self j)⟩
  · intro j t' hj ht' ih hQ2' hxI' hxQ' hxP'
    obtain ⟨a, haI, haP, haQ⟩ := ih
      (fun i hi ↦ hQ2' i (Finset.mem_cons_of_mem hi))
      (fun i hi ↦ hxI' i (Finset.mem_cons_of_mem hi))
      (fun i hi ↦ hxQ' i (Finset.mem_cons_of_mem hi))
      (fun i hi ↦ hxP' i (Finset.mem_cons_of_mem hi))
    have hex : ∃ s : S, a * s * x j ∉ P := by
      by_contra! hall
      exact (hprim a (x j) hall).elim haP (hxP' j (Finset.mem_cons_self j t'))
    obtain ⟨s, hs⟩ := hex
    refine ⟨a * s * x j, I.mul_mem_left (a * s) (hxI' j (Finset.mem_cons_self j t')), hs,
      fun i hi ↦ ?_⟩
    rcases Finset.mem_cons.mp hi with rfl | hit'
    · exact (Q i).mul_mem_left (a * s) (hxQ' i (Finset.mem_cons_self i t'))
    · have hQi2 : (Q i).IsTwoSided := hQ2' i (Finset.mem_cons_of_mem hit')
      exact hQi2.mul_mem_of_left (x j) (hQi2.mul_mem_of_left s (haQ i hit'))

/-- Prime avoidance for semirings (finite-set form): if a two-sided ideal `I` is contained in a
finite union of subtractive two-sided ideals `P i` (`i ∈ s`) at most two of which fail to be
two-sided prime, then `I ≤ P i` for some `i ∈ s`. -/
theorem prime_avoidance_semiring_finset {S ι : Type*} [Semiring S] (s : Finset ι)
    (P : ι → Ideal S)
    (hP : ∀ i ∈ s, (P i).IsTwoSided ∧ (P i).IsSubtractive)
    (hnonprime : ∃ t : Finset ι, t.card ≤ 2 ∧ ∀ i ∈ s, i ∉ t → (P i).IsTwoSidedPrime)
    (I : Ideal S) [I.IsTwoSided]
    (hsub : (I : Set S) ⊆ ⋃ i ∈ s, (P i : Set S)) :
    ∃ i ∈ s, I ≤ P i := by
  classical
  generalize hn : s.card = n
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    match n with
    | 0 =>
      rcases Finset.card_eq_zero.mp hn with rfl
      have h0 : (0 : S) ∈ ⋃ i ∈ (∅ : Finset ι), (P i : Set S) := hsub I.zero_mem
      simp at h0
    | 1 =>
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hn
      exact ⟨i, Finset.mem_singleton_self i, fun a ha ↦ by simpa using hsub ha⟩
    | 2 =>
      obtain ⟨i, j, _, rfl⟩ := Finset.card_eq_two.mp hn
      have hi2 : (P i).IsTwoSided := (hP i (Finset.mem_insert_self i {j})).1
      have hj2 : (P j).IsTwoSided :=
        (hP j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))).1
      have hsub2 : (idealToRingoidIdeal I : Set S) ⊆
          (idealToRingoidIdeal (P i) : Set S) ∪ (idealToRingoidIdeal (P j) : Set S) := by
        rw [coe_idealToRingoidIdeal, coe_idealToRingoidIdeal, coe_idealToRingoidIdeal]
        intro a ha
        have hmem := hsub ha
        simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, SetLike.mem_coe,
          exists_prop] at hmem
        rcases hmem with ⟨k, rfl | rfl, hk⟩
        · exact Or.inl hk
        · exact Or.inr hk
      rcases avoidance_of_subtractive_ideals hsub2
          (idealToRingoidIdeal_isSubtractive_iff.mpr (hP i (Finset.mem_insert_self i {j})).2)
          (idealToRingoidIdeal_isSubtractive_iff.mpr
            (hP j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))).2) with hle | hle
      · rw [coe_idealToRingoidIdeal, coe_idealToRingoidIdeal] at hle
        exact ⟨i, Finset.mem_insert_self i {j}, fun a ha ↦ hle ha⟩
      · rw [coe_idealToRingoidIdeal, coe_idealToRingoidIdeal] at hle
        exact ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j), fun a ha ↦ hle ha⟩
    | m + 3 =>
      by_cases hred : ∃ i ∈ s, (I : Set S) ⊆ ⋃ j ∈ s.erase i, (P j : Set S)
      · obtain ⟨i, his, hsub'⟩ := hred
        obtain ⟨t, htcard, htprime⟩ := hnonprime
        have hnonprime' :
            ∃ t' : Finset ι, t'.card ≤ 2 ∧ ∀ j ∈ s.erase i, j ∉ t' → (P j).IsTwoSidedPrime :=
          ⟨t, htcard, fun j hj hjt ↦ htprime j (Finset.mem_of_mem_erase hj) hjt⟩
        obtain ⟨j, hj, hle⟩ := ih (m + 2) (Nat.lt_succ_self (m + 2)) (s.erase i)
          (fun k hk ↦ hP k (Finset.mem_of_mem_erase hk)) hnonprime' hsub'
          (by rw [Finset.card_erase_of_mem his, hn]; omega)
        exact ⟨j, Finset.mem_of_mem_erase hj, hle⟩
      · exfalso
        push Not at hred
        have hx_exists :
            ∀ i : ι, ∃ y : S, i ∈ s → y ∈ I ∧ y ∈ P i ∧ ∀ j ∈ s.erase i, y ∉ P j := fun i ↦ by
          by_cases his : i ∈ s
          · obtain ⟨y, hyI, hynot⟩ := Set.not_subset.mp (hred i his)
            have hyNotErase : ∀ j ∈ s.erase i, y ∉ P j :=
              fun j hj hyj ↦ hynot (Set.mem_iUnion₂.mpr ⟨j, hj, hyj⟩)
            have hyPi : y ∈ P i := by
              obtain ⟨j, hjs, hyj⟩ := Set.mem_iUnion₂.mp (hsub hyI)
              exact if hji : j = i then hji ▸ hyj
                else absurd hyj (hyNotErase j (Finset.mem_erase.mpr ⟨hji, hjs⟩))
            exact ⟨y, fun _ ↦ ⟨hyI, hyPi, hyNotErase⟩⟩
          · exact ⟨0, fun h ↦ absurd h his⟩
        choose x hx using hx_exists
        obtain ⟨t, htcard, htprime⟩ := hnonprime
        have hprime_exists : ∃ k ∈ s, (P k).IsTwoSidedPrime := by
          have hnot_sub : ¬ s ⊆ t := fun hst ↦ by
            have := Finset.card_le_card hst
            omega
          obtain ⟨k, hks, hkt⟩ := Finset.not_subset.mp hnot_sub
          exact ⟨k, hks, htprime k hks hkt⟩
        obtain ⟨k, hks, hkPrime⟩ := hprime_exists
        have hne : (s.erase k).Nonempty := Finset.card_pos.mp <| by
          rw [Finset.card_erase_of_mem hks, hn]; omega
        obtain ⟨a, haI, haPk, haPj⟩ := exists_mul_chain_notMem_prime hkPrime hne
          (fun j hj ↦ (hP j (Finset.mem_of_mem_erase hj)).1)
          (fun j hj ↦ (hx j (Finset.mem_of_mem_erase hj)).1)
          (fun j hj ↦ (hx j (Finset.mem_of_mem_erase hj)).2.1)
          (fun j hj ↦ (hx j (Finset.mem_of_mem_erase hj)).2.2 k
            (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hj).symm, hks⟩))
        obtain ⟨j, hjs, hsumPj⟩ := Set.mem_iUnion₂.mp (hsub (I.add_mem haI (hx k hks).1))
        have hPjsub : (P j).IsSubtractive := (hP j hjs).2
        by_cases hjk : j = k
        · subst hjk; exact haPk (Ideal.mem_of_add_mem_right hsumPj (hx j hjs).2.1)
        · have hjErase : j ∈ s.erase k := Finset.mem_erase.mpr ⟨hjk, hjs⟩
          exact (hx k hks).2.2 j hjErase (Ideal.mem_of_add_mem_left hsumPj (haPj j hjErase))

/-- Prime avoidance for semirings (`Fin n` form): if `P₀, …, Pₙ₋₁` are subtractive two-sided
ideals of a semiring `S` with `Pᵢ` two-sided prime for `i ≥ 2`, and a two-sided ideal `I`
satisfies `I ⊆ ⋃ i, P i`, then `I ≤ P i` for some `i`. -/
theorem prime_avoidance_semiring {S : Type*} [Semiring S] {n : ℕ}
    (P : Fin n → Ideal S)
    (hP : ∀ i : Fin n, (P i).IsTwoSided ∧ (P i).IsSubtractive)
    (hprime : ∀ i : Fin n, 2 ≤ i.val → (P i).IsTwoSidedPrime)
    (I : Ideal S) [I.IsTwoSided]
    (hsub : (I : Set S) ⊆ ⋃ i : Fin n, (P i : Set S)) :
    ∃ i : Fin n, I ≤ P i := by
  have hnonprime :
      ∃ t : Finset (Fin n), t.card ≤ 2 ∧ ∀ i ∈ Finset.univ, i ∉ t → (P i).IsTwoSidedPrime := by
    refine ⟨Finset.univ.filter fun i : Fin n ↦ i.val < 2, ?_, fun i _ hi ↦ ?_⟩
    · calc (Finset.univ.filter fun i : Fin n ↦ i.val < 2).card
        _ ≤ (Finset.range 2).card := by
            refine Finset.card_le_card_of_injOn Fin.val (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range] at hi ⊢
            exact hi
        _ = 2 := by simp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact hprime i hi
  obtain ⟨i, _, hle⟩ := prime_avoidance_semiring_finset Finset.univ P (fun i _ ↦ hP i) hnonprime I
    (by simpa using hsub)
  exact ⟨i, hle⟩

/-- All-prime finite-set version of prime avoidance for semirings. -/
theorem prime_avoidance_semiring_of_isTwoSidedPrime {S ι : Type*} [Semiring S] (s : Finset ι)
    (P : ι → Ideal S)
    (hP : ∀ i ∈ s, (P i).IsSubtractive ∧ (P i).IsTwoSidedPrime)
    (I : Ideal S) [I.IsTwoSided]
    (hsub : (I : Set S) ⊆ ⋃ i ∈ s, (P i : Set S)) :
    ∃ i ∈ s, I ≤ P i :=
  prime_avoidance_semiring_finset s P
    (fun i hi ↦ ⟨(hP i hi).2.toIsTwoSided, (hP i hi).1⟩)
    ⟨∅, by simp, fun i hi _ ↦ (hP i hi).2⟩ I hsub

/-- Prime avoidance for commutative semirings: if an ideal `I` is contained in a finite union of
subtractive ideals `P i` (`i ∈ s`) at most two of which fail to be prime, then `I ≤ P i` for some
`i ∈ s`. -/
theorem prime_avoidance_commSemiring {S ι : Type*} [CommSemiring S] (s : Finset ι)
    (P : ι → Ideal S)
    (hP : ∀ i ∈ s, (P i).IsSubtractive)
    (hnonprime : ∃ t : Finset ι, t.card ≤ 2 ∧ ∀ i ∈ s, i ∉ t → (P i).IsPrime)
    (I : Ideal S)
    (hsub : (I : Set S) ⊆ ⋃ i ∈ s, (P i : Set S)) :
    ∃ i ∈ s, I ≤ P i := by
  obtain ⟨t, htcard, htprime⟩ := hnonprime
  exact prime_avoidance_semiring_finset s P (fun i hi ↦ ⟨inferInstance, hP i hi⟩)
    ⟨t, htcard, fun i hi hit ↦ Ideal.isTwoSidedPrime_iff_isPrime.mpr (htprime i hi hit)⟩ I hsub

/-- All-prime finite-set version of prime avoidance for commutative semirings. -/
theorem prime_avoidance_commSemiring_of_isPrime {S ι : Type*} [CommSemiring S] (s : Finset ι)
    (P : ι → Ideal S)
    (hP : ∀ i ∈ s, (P i).IsSubtractive ∧ (P i).IsPrime)
    (I : Ideal S)
    (hsub : (I : Set S) ⊆ ⋃ i ∈ s, (P i : Set S)) :
    ∃ i ∈ s, I ≤ P i :=
  prime_avoidance_semiring_of_isTwoSidedPrime s P
    (fun i hi ↦ ⟨(hP i hi).1, Ideal.isTwoSidedPrime_iff_isPrime.mpr (hP i hi).2⟩) I hsub

end PrimeAvoidanceSemiring

/-! ### Failure of prime avoidance without subtractivity -/

section AustereIdeals

variable {R : Type*} [CommSemiring R]

/-- Given a multiplicative ideal `A` of a commutative semiring `R` containing `0`, the subset
`A ∪ {z}` is an ideal of the austere extension `AustereExtension R`. -/
def austereIdealOfMulIdeal (A : Set R) (h0 : (0 : R) ∈ A)
    (hmul : ∀ (r : R) ⦃a : R⦄, a ∈ A → r * a ∈ A) : Ideal (AustereExtension R) where
  carrier := {s : AustereExtension R | s = 0 ∨ ∃ r ∈ A, s = AustereExtension.of r}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro a b (rfl | ⟨x, hx, rfl⟩) (rfl | ⟨y, hy, rfl⟩)
    · exact Or.inl (zero_add 0)
    · rw [zero_add]; exact Or.inr ⟨y, hy, rfl⟩
    · rw [add_zero]; exact Or.inr ⟨x, hx, rfl⟩
    · rw [AustereExtension.of_add_of]; exact Or.inr ⟨0, h0, rfl⟩
  smul_mem' := by
    rintro r a (rfl | ⟨x, hx, rfl⟩)
    · rw [smul_eq_mul, mul_zero]; exact Or.inl rfl
    · rw [smul_eq_mul]
      induction r using AustereExtension.induction with
      | hz => rw [zero_mul]; exact Or.inl rfl
      | hof t => rw [AustereExtension.of_mul_of]; exact Or.inr ⟨t * x, hmul t hx, rfl⟩

/-- Membership characterization for `austereIdealOfMulIdeal`. -/
theorem mem_austereIdealOfMulIdeal_iff {A : Set R} {h0 : (0 : R) ∈ A}
    {hmul : ∀ (r : R) ⦃a : R⦄, a ∈ A → r * a ∈ A} {s : AustereExtension R} :
    s ∈ austereIdealOfMulIdeal A h0 hmul ↔ s = 0 ∨ ∃ r ∈ A, s = AustereExtension.of r :=
  Iff.rfl

/-- Membership of an embedded element `of r` in `austereIdealOfMulIdeal A`. -/
@[simp, grind =]
theorem of_mem_austereIdealOfMulIdeal_iff {A : Set R} {h0 : (0 : R) ∈ A}
    {hmul : ∀ (r : R) ⦃a : R⦄, a ∈ A → r * a ∈ A} {r : R} :
    AustereExtension.of r ∈ austereIdealOfMulIdeal A h0 hmul ↔ r ∈ A := by
  simp only [mem_austereIdealOfMulIdeal_iff, AustereExtension.of_ne_zero, false_or,
    AustereExtension.of_inj]
  exact ⟨fun ⟨_, ha, heq⟩ ↦ heq ▸ ha, fun hr ↦ ⟨r, hr, rfl⟩⟩

/-- The ideal `J ∪ {z}` of `AustereExtension R` induced by an ideal `J` of `R`. -/
def austereExtendIdeal (J : Ideal R) : Ideal (AustereExtension R) :=
  austereIdealOfMulIdeal (J : Set R) J.zero_mem fun r _ ha ↦ J.mul_mem_left r ha

/-- Unfolding lemma for `austereExtendIdeal`. -/
theorem austereExtendIdeal_def (J : Ideal R) :
    austereExtendIdeal J =
      austereIdealOfMulIdeal (J : Set R) J.zero_mem fun r _ ha ↦ J.mul_mem_left r ha :=
  (rfl)

/-- Membership characterization for `austereExtendIdeal`. -/
theorem mem_austereExtendIdeal_iff {J : Ideal R} {s : AustereExtension R} :
    s ∈ austereExtendIdeal J ↔ s = 0 ∨ ∃ r ∈ J, s = AustereExtension.of r :=
  Iff.rfl

/-- Membership of `of r` in `austereExtendIdeal J`. -/
@[simp, grind =]
theorem of_mem_austereExtendIdeal_iff {J : Ideal R} {r : R} :
    AustereExtension.of r ∈ austereExtendIdeal J ↔ r ∈ J :=
  of_mem_austereIdealOfMulIdeal_iff

/-- If `J` is a prime ideal of `R`, then `J ∪ {z}` is a prime ideal of `AustereExtension R`. -/
theorem austereExtendIdeal_isPrime {J : Ideal R} (hJ : J.IsPrime) :
    (austereExtendIdeal J).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨fun htop ↦ ?_, ?_⟩
  · have h1 : (1 : AustereExtension R) ∈ austereExtendIdeal J := htop ▸ Submodule.mem_top
    rw [AustereExtension.one_eq_of, of_mem_austereExtendIdeal_iff] at h1
    exact hJ.ne_top (Ideal.eq_top_of_isUnit_mem J h1 isUnit_one)
  · intro a b hab
    induction a using AustereExtension.induction with
    | hz => exact Or.inl (zero_mem _)
    | hof x =>
      induction b using AustereExtension.induction with
      | hz => exact Or.inr (zero_mem _)
      | hof y =>
        rw [AustereExtension.of_mul_of, of_mem_austereExtendIdeal_iff] at hab
        exact (hJ.mem_or_mem hab).imp
          of_mem_austereExtendIdeal_iff.mpr of_mem_austereExtendIdeal_iff.mpr

/-- Every proper ideal `J ∪ {z}` of `AustereExtension R` fails to be subtractive. -/
theorem austereExtendIdeal_not_isSubtractive {J : Ideal R} (hJ : J ≠ ⊤) :
    ¬ (austereExtendIdeal J).IsSubtractive := fun hsub ↦ by
  have h0 : AustereExtension.of (0 : R) ∈ austereExtendIdeal J :=
    of_mem_austereExtendIdeal_iff.mpr J.zero_mem
  have h1 : AustereExtension.of (1 : R) ∈ austereExtendIdeal J :=
    Ideal.mem_of_add_mem_right (by rwa [AustereExtension.of_add_of]) h0
  exact hJ (Ideal.eq_top_of_isUnit_mem J (of_mem_austereExtendIdeal_iff.mp h1) isUnit_one)

/-- The ideal `(⋃ i, m i) ∪ {z}` of `AustereExtension R` attached to a nonempty finite family of
ideals `m : Fin n → Ideal R`. -/
def austereExtendUnion {n : ℕ} (m : Fin n → Ideal R) (hn : 0 < n) : Ideal (AustereExtension R) :=
  austereIdealOfMulIdeal (⋃ i : Fin n, (m i : Set R))
    (Set.mem_iUnion.mpr ⟨⟨0, hn⟩, (m ⟨0, hn⟩).zero_mem⟩) fun r _ ha ↦
      let ⟨i, hi⟩ := Set.mem_iUnion.mp ha
      Set.mem_iUnion.mpr ⟨i, (m i).mul_mem_left r hi⟩

/-- Unfolding lemma for `austereExtendUnion`. -/
theorem austereExtendUnion_def {n : ℕ} (m : Fin n → Ideal R) (hn : 0 < n) :
    austereExtendUnion m hn =
      austereIdealOfMulIdeal (⋃ i : Fin n, (m i : Set R))
        (Set.mem_iUnion.mpr ⟨⟨0, hn⟩, (m ⟨0, hn⟩).zero_mem⟩) (fun r _ ha ↦
          let ⟨i, hi⟩ := Set.mem_iUnion.mp ha
          Set.mem_iUnion.mpr ⟨i, (m i).mul_mem_left r hi⟩) :=
  (rfl)

/-- Membership characterization for `austereExtendUnion`. -/
theorem mem_austereExtendUnion_iff {n : ℕ} {m : Fin n → Ideal R} {hn : 0 < n}
    {s : AustereExtension R} :
    s ∈ austereExtendUnion m hn ↔
      s = 0 ∨ ∃ r : R, (∃ i : Fin n, r ∈ m i) ∧ s = AustereExtension.of r := by
  simp only [austereExtendUnion_def, mem_austereIdealOfMulIdeal_iff, Set.mem_iUnion,
    SetLike.mem_coe]

/-- Membership of `of r` in `austereExtendUnion m hn`. -/
@[simp, grind =]
theorem of_mem_austereExtendUnion_iff {n : ℕ} {m : Fin n → Ideal R} {hn : 0 < n} {r : R} :
    AustereExtension.of r ∈ austereExtendUnion m hn ↔ ∃ i : Fin n, r ∈ m i := by
  simp only [austereExtendUnion_def, of_mem_austereIdealOfMulIdeal_iff, Set.mem_iUnion,
    SetLike.mem_coe]

end AustereIdeals

section AustereNonSubtractiveExample

/-- Failure of prime avoidance without subtractivity (repaired with `2 ≤ n` distinct maximal
ideals): if a commutative ring `R` has `n ≥ 2` pairwise distinct maximal ideals `m₀, …, mₙ₋₁`,
then in `AustereExtension R` the non-subtractive prime ideals `Mᵢ = mᵢ ∪ {z}` cover
`I = (⋃ i, mᵢ) ∪ {z}` without any `Mᵢ` containing `I`. -/
theorem nosubtractivenoPAL {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (m : Fin n → Ideal R) (hinj : Function.Injective m) (hmax : ∀ i : Fin n, (m i).IsMaximal) :
    let I : Ideal (AustereExtension R) := austereExtendUnion m (by omega)
    let M : Fin n → Ideal (AustereExtension R) := fun i ↦ austereExtendIdeal (m i)
    (∀ i : Fin n, (M i).IsPrime ∧ ¬ (M i).IsSubtractive) ∧
      (I : Set (AustereExtension R)) ⊆ ⋃ i : Fin n, (M i : Set (AustereExtension R)) ∧
      ∀ i : Fin n, ¬ I ≤ M i := by
  refine ⟨fun i ↦ ⟨austereExtendIdeal_isPrime (hmax i).isPrime,
      austereExtendIdeal_not_isSubtractive (hmax i).ne_top⟩, fun s hs ↦ ?_, fun i hle ↦ ?_⟩
  · rcases mem_austereExtendUnion_iff.mp hs with rfl | ⟨r, ⟨i, hri⟩, rfl⟩
    · exact Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, (austereExtendIdeal (m ⟨0, by omega⟩)).zero_mem⟩
    · exact Set.mem_iUnion.mpr ⟨i, of_mem_austereExtendIdeal_iff.mpr hri⟩
  · have hex_ne : ∃ j : Fin n, j ≠ i := by
      by_cases hi0 : i.val = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
    obtain ⟨j, hji⟩ := hex_ne
    have hnotle : ¬ m j ≤ m i := fun hjle ↦
      hji (hinj ((hmax j).eq_of_le (hmax i).ne_top hjle))
    obtain ⟨r, hrj, hri⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
    exact hri <|
      of_mem_austereExtendIdeal_iff.mp (hle (of_mem_austereExtendUnion_iff.mpr ⟨j, hrj⟩))

private theorem zmod6_cases (x : ZMod 6) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  have hlt : x.val < 6 := ZMod.val_lt x
  have hcast : (x.val : ZMod 6) = x := ZMod.natCast_zmod_val x
  match hv : x.val with
  | 0 => left; rw [← hcast, hv]; rfl
  | 1 => right; left; rw [← hcast, hv]; rfl
  | 2 => right; right; left; rw [← hcast, hv]; rfl
  | 3 => right; right; right; left; rw [← hcast, hv]; rfl
  | 4 => right; right; right; right; left; rw [← hcast, hv]; rfl
  | 5 => right; right; right; right; right; rw [← hcast, hv]; rfl
  | _ + 6 => omega

private theorem mem_span_two_zmod6_iff (x : ZMod 6) :
    x ∈ Ideal.span ({(2 : ZMod 6)} : Set (ZMod 6)) ↔ x = 0 ∨ x = 2 ∨ x = 4 := by
  rw [Ideal.mem_span_singleton]
  refine ⟨fun ⟨r, hr⟩ ↦ hr ▸ by fin_cases r <;> decide, ?_⟩
  rintro (rfl | rfl | rfl)
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩

private theorem mem_span_three_zmod6_iff (x : ZMod 6) :
    x ∈ Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6)) ↔ x = 0 ∨ x = 3 := by
  rw [Ideal.mem_span_singleton]
  refine ⟨fun ⟨r, hr⟩ ↦ hr ▸ by fin_cases r <;> decide, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩

private theorem isMaximal_span_two_zmod6 :
    (Ideal.span ({(2 : ZMod 6)} : Set (ZMod 6))).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨by rw [mem_span_two_zmod6_iff]; decide, fun J x hle hxnot hxJ ↦ ?_⟩
  have h2J : (2 : ZMod 6) ∈ J := hle (Ideal.subset_span rfl)
  have h4J : (4 : ZMod 6) ∈ J := (by decide : (2 : ZMod 6) * 2 = 4) ▸ J.mul_mem_left 2 h2J
  rcases zmod6_cases x with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (by rw [mem_span_two_zmod6_iff]; decide) hxnot
  · exact hxJ
  · exact absurd (by rw [mem_span_two_zmod6_iff]; decide) hxnot
  · exact (by decide : (3 : ZMod 6) + 4 = 1) ▸ J.add_mem hxJ h4J
  · exact absurd (by rw [mem_span_two_zmod6_iff]; decide) hxnot
  · exact (by decide : (5 : ZMod 6) + 2 = 1) ▸ J.add_mem hxJ h2J

private theorem isMaximal_span_three_zmod6 :
    (Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6))).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨by rw [mem_span_three_zmod6_iff]; decide, fun J x hle hxnot hxJ ↦ ?_⟩
  have h3J : (3 : ZMod 6) ∈ J := hle (Ideal.subset_span rfl)
  rcases zmod6_cases x with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (by rw [mem_span_three_zmod6_iff]; decide) hxnot
  · exact hxJ
  · exact (by decide : (2 : ZMod 6) * 2 + 3 = 1) ▸ J.add_mem (J.mul_mem_left 2 hxJ) h3J
  · exact absurd (by rw [mem_span_three_zmod6_iff]; decide) hxnot
  · exact (by decide : (4 : ZMod 6) + 3 = 1) ▸ J.add_mem hxJ h3J
  · exact (by decide : (5 : ZMod 6) * 5 = 1) ▸ J.mul_mem_left 5 hxJ

/-- Concrete non-vacuous witness of the non-subtractive prime-avoidance failure on `ZMod 6`:
`ZMod 6` is a semi-local commutative ring with exactly two maximal ideals `(2)` and `(3)`, and in
`AustereExtension (ZMod 6)` the resulting two non-subtractive prime ideals cover `I` without
either containing `I`. -/
theorem nosubtractivenoPAL_zmod6 :
    let m : Fin 2 → Ideal (ZMod 6) :=
      ![Ideal.span {(2 : ZMod 6)}, Ideal.span {(3 : ZMod 6)}]
    Function.Injective m ∧ (∀ i : Fin 2, (m i).IsMaximal) ∧
      {P : Ideal (ZMod 6) | P.IsMaximal} = Set.range m ∧
      ∃ (I : Ideal (AustereExtension (ZMod 6))) (M : Fin 2 → Ideal (AustereExtension (ZMod 6))),
        (∀ i : Fin 2, (M i).IsPrime ∧ ¬ (M i).IsSubtractive) ∧
          (I : Set (AustereExtension (ZMod 6))) ⊆
            ⋃ i : Fin 2, (M i : Set (AustereExtension (ZMod 6))) ∧
          ∀ i : Fin 2, ¬ I ≤ M i := by
  let m : Fin 2 → Ideal (ZMod 6) := ![Ideal.span {(2 : ZMod 6)}, Ideal.span {(3 : ZMod 6)}]
  have hne23 : Ideal.span ({(2 : ZMod 6)} : Set (ZMod 6)) ≠ Ideal.span {(3 : ZMod 6)} :=
    fun heq ↦ by
      have h2 : (2 : ZMod 6) ∈ Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6)) :=
        heq ▸ Ideal.subset_span rfl
      rw [mem_span_three_zmod6_iff] at h2; revert h2; decide
  have hinj : Function.Injective m := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hne23
    · exact absurd hij.symm hne23
    · rfl
  have hmax : ∀ i : Fin 2, (m i).IsMaximal := fun i ↦ by
    fin_cases i
    · exact isMaximal_span_two_zmod6
    · exact isMaximal_span_three_zmod6
  have hrange : {P : Ideal (ZMod 6) | P.IsMaximal} = Set.range m := by
    ext P
    refine ⟨fun hP ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ hmax i⟩
    have h0 : (2 : ZMod 6) * 3 ∈ P := (by decide : (2 : ZMod 6) * 3 = 0) ▸ P.zero_mem
    rcases hP.isPrime.mem_or_mem h0 with h2 | h3
    · exact ⟨0, isMaximal_span_two_zmod6.eq_of_le hP.ne_top
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2))⟩
    · exact ⟨1, isMaximal_span_three_zmod6.eq_of_le hP.ne_top
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h3))⟩
  exact ⟨hinj, hmax, hrange, austereExtendUnion m (by omega), fun i ↦ austereExtendIdeal (m i),
    nosubtractivenoPAL (by omega) m hinj hmax⟩

/-- Disproof of the `n = 1` case of the austere-extension construction: `ℚ` is a semi-local
commutative ring with `1 ≠ 0` and unique maximal ideal `⊥`, for which the constructed ideal `I`
satisfies `I = M 0`, so `I ≤ M 0` holds. -/
theorem nosubtractivenoPAL_n_one_false :
    let m : Fin 1 → Ideal ℚ := fun _ ↦ ⊥
    Function.Injective m ∧ (∀ i : Fin 1, (m i).IsMaximal) ∧
      {P : Ideal ℚ | P.IsMaximal} = Set.range m ∧
      ∃ i : Fin 1, austereExtendUnion m (by omega) ≤ austereExtendIdeal (m i) := by
  let m : Fin 1 → Ideal ℚ := fun _ ↦ ⊥
  have hrange : {P : Ideal ℚ | P.IsMaximal} = Set.range m :=
    Set.ext fun P ↦ ⟨fun hP ↦ ⟨0, Ideal.bot_isMaximal.eq_of_le hP.ne_top bot_le⟩,
      fun ⟨_, hi⟩ ↦ hi ▸ Ideal.bot_isMaximal⟩
  refine ⟨fun i j _ ↦ Subsingleton.elim i j, fun _ ↦ Ideal.bot_isMaximal, hrange, 0, ?_⟩
  intro s hs
  rcases mem_austereExtendUnion_iff.mp hs with rfl | ⟨r, ⟨_, hri⟩, rfl⟩
  · exact (austereExtendIdeal (m 0)).zero_mem
  · exact of_mem_austereExtendIdeal_iff.mpr hri

end AustereNonSubtractiveExample

/-! ### Finite unions of proper semimodule annihilators under a.c.c. -/

section AnnihilatorCovering

/-- Under the ascending chain condition on `M`-annihilator ideals of `S`, every proper
`M`-annihilator ideal `A` is contained in a maximal proper `M`-annihilator ideal `P`. -/
theorem exists_maximal_proper_annihilator_ge {S M : Type*} [Semiring S] [AddCommMonoid M]
    [Module S M] (hacc : AccOnMAnnihilators S M) {A : Ideal S}
    (hA : IsModuleAnnihilatorIdeal S M A) (hAtop : A ≠ ⊤) :
    ∃ P : Ideal S, A ≤ P ∧
      Maximal (fun J : Ideal S ↦ IsModuleAnnihilatorIdeal S M J ∧ J ≠ ⊤) P := by
  by_contra! hno
  let Q : Ideal S → Prop := fun J ↦ IsModuleAnnihilatorIdeal S M J ∧ J ≠ ⊤ ∧ A ≤ J
  have hstep : ∀ J : {K : Ideal S // Q K}, ∃ K : {K : Ideal S // Q K}, J.1 < K.1 := fun J ↦ by
    have hex : ∃ K : Ideal S, (IsModuleAnnihilatorIdeal S M K ∧ K ≠ ⊤) ∧ J.1 ≤ K ∧ ¬ K ≤ J.1 := by
      by_contra! hall
      exact hno J.1 J.2.2.2 ⟨⟨J.2.1, J.2.2.1⟩, fun K hK hJK ↦ hall K hK hJK⟩
    obtain ⟨K, ⟨hKann, hKtop⟩, hJK, hnotKJ⟩ := hex
    exact ⟨⟨K, hKann, hKtop, J.2.2.2.trans hJK⟩, lt_of_le_not_ge hJK hnotKJ⟩
  classical
  choose next hnext using hstep
  let seq : ℕ → {K : Ideal S // Q K} := Nat.rec ⟨A, hA, hAtop, le_rfl⟩ fun _ cur ↦ next cur
  let f : ℕ → Ideal S := fun k ↦ (seq k).1
  have hstrict : ∀ k : ℕ, f k < f (k + 1) := fun k ↦ hnext (seq k)
  obtain ⟨N, hN⟩ := accOnMAnnihilators_iff.mp hacc f (fun k ↦ (seq k).2.1)
    (monotone_nat_of_le_succ fun k ↦ (hstrict k).le)
  exact (hstrict N).ne (hN (N + 1) (Nat.le_succ N)).symm

/-- Repaired annihilator covering theorem: if `S` satisfies a.c.c. on `M`-annihilator ideals and
a two-sided ideal `I` is contained in a finite union of proper `M`-annihilator ideals, then `I` is
contained in a two-sided prime `M`-annihilator ideal. -/
theorem contained_proper_annihilator_union_contained_prime {S M : Type*} [Semiring S]
    [AddCommMonoid M] [Module S M] (hacc : AccOnMAnnihilators S M) {n : ℕ}
    (A : Fin n → Ideal S) (hA : ∀ i : Fin n, IsModuleAnnihilatorIdeal S M (A i) ∧ A i ≠ ⊤)
    (I : Ideal S) [I.IsTwoSided]
    (hsub : (I : Set S) ⊆ ⋃ i : Fin n, (A i : Set S)) :
    ∃ P : Ideal S, IsModuleAnnihilatorIdeal S M P ∧ P.IsTwoSidedPrime ∧ I ≤ P := by
  classical
  choose P hAP hPmax using fun i ↦ exists_maximal_proper_annihilator_ge hacc (hA i).1 (hA i).2
  have hPsp : ∀ i : Fin n, (P i).IsSubtractive ∧ (P i).IsTwoSidedPrime :=
    fun i ↦ maximal_proper_isModuleAnnihilatorIdeal_isSubtractive_isTwoSidedPrime (hPmax i)
  have hsubP : (I : Set S) ⊆ ⋃ i : Fin n, (P i : Set S) := fun a ha ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub ha); exact Set.mem_iUnion.mpr ⟨i, hAP i hi⟩
  obtain ⟨i, hle⟩ := prime_avoidance_semiring P
    (fun j ↦ ⟨(hPsp j).2.toIsTwoSided, (hPsp j).1⟩) (fun j _ ↦ (hPsp j).2) I hsubP
  exact ⟨P i, (hPmax i).prop.1, (hPsp i).2, hle⟩

private theorem zmod2_cases (m : ZMod 2) : m = 0 ∨ m = 1 := by
  have hlt : m.val < 2 := ZMod.val_lt m
  have hcast : (m.val : ZMod 2) = m := ZMod.natCast_zmod_val m
  match hv : m.val with
  | 0 => left; rw [← hcast, hv]; rfl
  | 1 => right; rw [← hcast, hv]; rfl
  | _ + 2 => omega

private theorem int_zmod2_annihilator_eq {J : Ideal ℤ}
    (hJ : IsModuleAnnihilatorIdeal ℤ (ZMod 2) J) :
    J = Ideal.span ({(2 : ℤ)} : Set ℤ) ∨ J = ⊤ := by
  obtain ⟨_, X, _, rfl⟩ := isModuleAnnihilatorIdeal_iff.mp hJ
  by_cases h1 : (1 : ZMod 2) ∈ X
  · left
    ext r
    rw [Submodule.mem_colon, Ideal.mem_span_singleton]
    refine ⟨fun hr ↦ ?_, fun hdvd m _ ↦ ?_⟩
    · have h10 : r • (1 : ZMod 2) = 0 := (Submodule.mem_bot ℤ).mp (hr 1 h1)
      rw [zsmul_eq_mul, mul_one] at h10
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd r 2).mp h10
    · rw [Submodule.mem_bot]
      rcases zmod2_cases m with rfl | rfl
      · exact smul_zero r
      · rw [zsmul_eq_mul, mul_one]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd r 2).mpr hdvd
  · right
    rw [eq_top_iff]
    intro r _
    rw [Submodule.mem_colon]
    intro m hm
    rw [Submodule.mem_bot]
    rcases zmod2_cases m with rfl | rfl
    · exact smul_zero r
    · exact absurd hm h1

/-- Counterexample showing that dropping the properness condition `A i ≠ ⊤` makes the annihilator
covering theorem false: for `S = ℤ`, `M = ZMod 2`, `I = 3ℤ`, and `A 0 = Ann({0}) = ⊤`, `ℤ`
satisfies a.c.c. on `ZMod 2`-annihilators and `I ⊆ A 0`, yet no prime `ZMod 2`-annihilator ideal
contains `3ℤ`. -/
theorem containedannihilatorcontainedprime_unrepaired_false :
    AccOnMAnnihilators ℤ (ZMod 2) ∧
      ∃ (I : Ideal ℤ) (A : Fin 1 → Ideal ℤ),
        (∀ i : Fin 1, IsModuleAnnihilatorIdeal ℤ (ZMod 2) (A i)) ∧
        (I : Set ℤ) ⊆ ⋃ i : Fin 1, (A i : Set ℤ) ∧
        ¬ ∃ P : Ideal ℤ, IsModuleAnnihilatorIdeal ℤ (ZMod 2) P ∧ P.IsTwoSidedPrime ∧ I ≤ P := by
  have hacc : AccOnMAnnihilators ℤ (ZMod 2) := accOnMAnnihilators_iff.mpr fun f hf hmono ↦ by
    by_cases htop : ∃ N : ℕ, f N = ⊤
    · obtain ⟨N, hN⟩ := htop
      exact ⟨N, fun n hn ↦ by rw [hN]; exact le_antisymm le_top (hN ▸ hmono hn)⟩
    · push Not at htop
      have hall : ∀ k : ℕ, f k = Ideal.span ({(2 : ℤ)} : Set ℤ) :=
        fun k ↦ (int_zmod2_annihilator_eq (hf k)).resolve_right (htop k)
      exact ⟨0, fun n _ ↦ (hall n).trans (hall 0).symm⟩
  have htopAnn : IsModuleAnnihilatorIdeal ℤ (ZMod 2) (⊤ : Ideal ℤ) := by
    refine isModuleAnnihilatorIdeal_iff.mpr ⟨inferInstance, {(0 : ZMod 2)}, ⟨0, rfl⟩, ?_⟩
    symm
    rw [eq_top_iff]
    intro r _
    rw [Submodule.mem_colon]
    intro m hm
    rw [Set.mem_singleton_iff.mp hm, smul_zero]
    exact Submodule.zero_mem ⊥
  refine ⟨hacc, Ideal.span {(3 : ℤ)}, fun _ ↦ ⊤, fun _ ↦ htopAnn,
    fun _ _ ↦ Set.mem_iUnion.mpr ⟨0, Submodule.mem_top⟩, ?_⟩
  rintro ⟨P, hPann, hPprime, hle⟩
  rcases int_zmod2_annihilator_eq hPann with rfl | rfl
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp
      (hle (Ideal.subset_span (Set.mem_singleton (3 : ℤ))))
    omega
  · exact hPprime.ne_top rfl

end AnnihilatorCovering

/-! ### Topological interpretation of prime avoidance -/

section PrimeAvoidanceTopology

variable {S : Type*} [Semiring S]

/-- The principal open subset `D(x) = Spec(S) \ V((x))` of `TwoSidedPrimeSpectrum S`. -/
def principalOpen (x : S) : Set (TwoSidedPrimeSpectrum S) :=
  (TwoSidedPrimeSpectrum.zeroLocus (twoSidedSpan ({x} : Set S) : Set S))ᶜ

/-- Unfolding lemma for `principalOpen`. -/
theorem principalOpen_def (x : S) :
    principalOpen x = (TwoSidedPrimeSpectrum.zeroLocus (twoSidedSpan ({x} : Set S) : Set S))ᶜ :=
  (rfl)

/-- A prime ideal `P ∈ TwoSidedPrimeSpectrum S` lies in `principalOpen x` iff `x ∉ P.asIdeal`. -/
@[simp, grind =]
theorem mem_principalOpen_iff {P : TwoSidedPrimeSpectrum S} {x : S} :
    P ∈ principalOpen x ↔ x ∉ P.asIdeal := by
  have hP2 : P.asIdeal.IsTwoSided := P.isTwoSidedPrime.toIsTwoSided
  rw [principalOpen_def, Set.mem_compl_iff, TwoSidedPrimeSpectrum.mem_zeroLocus_iff]
  change ¬ twoSidedSpan ({x} : Set S) ≤ P.asIdeal ↔ x ∉ P.asIdeal
  rw [twoSidedSpan_singleton_le_iff]

/-- Every principal open subset `D(x)` is open in the Zariski topology on
`TwoSidedPrimeSpectrum S`. -/
theorem isOpen_principalOpen (x : S) : IsOpen (principalOpen x) := by
  have h2 : (twoSidedSpan ({x} : Set S)).IsTwoSided := twoSidedSpan_isTwoSided {x}
  rw [principalOpen_def]
  exact (TwoSidedPrimeSpectrum.isClosed_zeroLocus_of_isTwoSided (twoSidedSpan {x})).isOpen_compl

/-- Topological prime avoidance: in the Zariski topology on `TwoSidedPrimeSpectrum S` for a
subtractive semiring `S`, any finite set of points contained in an open set `U` is contained in a
principal open subset `D(x) ⊆ U`. -/
theorem prime_avoidance_topology (hsub : IsSubtractiveSemiring S)
    (F : Finset (TwoSidedPrimeSpectrum S)) {U : Set (TwoSidedPrimeSpectrum S)}
    (hU : IsOpen U) (hFU : (F : Set (TwoSidedPrimeSpectrum S)) ⊆ U) :
    ∃ x : S, (F : Set (TwoSidedPrimeSpectrum S)) ⊆ principalOpen x ∧ principalOpen x ⊆ U := by
  obtain ⟨I, hI2, hUc⟩ := TwoSidedPrimeSpectrum.isOpen_iff.mp hU
  have hnot_sub : ¬ (I : Set S) ⊆ ⋃ P ∈ F, (P.asIdeal : Set S) := by
    intro hIsub
    obtain ⟨P, hPF, hIP⟩ := prime_avoidance_semiring_of_isTwoSidedPrime F (fun Q ↦ Q.asIdeal)
      (fun Q _ ↦ ⟨isSubtractiveSemiring_iff.mp hsub Q.asIdeal Q.isTwoSidedPrime.toIsTwoSided,
        Q.isTwoSidedPrime⟩) I hIsub
    have hPUc : P ∈ Uᶜ := hUc ▸ TwoSidedPrimeSpectrum.mem_zeroLocus_iff.mpr hIP
    exact hPUc (hFU hPF)
  obtain ⟨x, hxI, hxnot⟩ := Set.not_subset.mp hnot_sub
  refine ⟨x, fun P hPF ↦ mem_principalOpen_iff.mpr fun hxP ↦
      hxnot (Set.mem_iUnion₂.mpr ⟨P, hPF, hxP⟩), fun Q hQ ↦ ?_⟩
  by_contra hQU
  have hQUc : Q ∈ TwoSidedPrimeSpectrum.zeroLocus (I : Set S) := hUc ▸ hQU
  exact mem_principalOpen_iff.mp hQ (TwoSidedPrimeSpectrum.mem_zeroLocus_iff.mp hQUc hxI)

end PrimeAvoidanceTopology

/-! ### Davis' prime avoidance lemma -/

section DavisPrimeAvoidance

private theorem listProd_isTwoSided {S : Type*} [Semiring S] (L : List (Ideal S))
    (hL : ∀ K ∈ L, K.IsTwoSided) : L.prod.IsTwoSided := by
  induction L with
  | nil => rw [List.prod_nil, Ideal.one_eq_top]; infer_instance
  | cons K L' ih =>
    rw [List.prod_cons]
    have hK : K.IsTwoSided := hL K List.mem_cons_self
    have hL' : L'.prod.IsTwoSided := ih fun J hJ ↦ hL J (List.mem_cons_of_mem K hJ)
    infer_instance

private theorem listProd_le_of_mem {S : Type*} [Semiring S] (L : List (Ideal S))
    (hL : ∀ K ∈ L, K.IsTwoSided) {K : Ideal S} (hK : K ∈ L) : L.prod ≤ K := by
  induction L with
  | nil => cases hK
  | cons J L' ih =>
    rw [List.prod_cons]
    have hJ : J.IsTwoSided := hL J List.mem_cons_self
    rcases List.mem_cons.mp hK with rfl | hKL'
    · exact Ideal.mul_le_left
    · exact Ideal.mul_le_right.trans (ih (fun M hM ↦ hL M (List.mem_cons_of_mem J hM)) hKL')

private theorem exists_le_of_listProd_le_prime {S : Type*} [Semiring S] (L : List (Ideal S))
    (hL : ∀ K ∈ L, K.IsTwoSided) {Q : Ideal S} [Q.IsTwoSidedPrime] (hle : L.prod ≤ Q) :
    ∃ K ∈ L, K ≤ Q := by
  induction L with
  | nil =>
    rw [List.prod_nil, Ideal.one_eq_top] at hle
    exact absurd (top_le_iff.mp hle) Ideal.IsTwoSidedPrime.ne_top
  | cons J L' ih =>
    rw [List.prod_cons] at hle
    have hJ : J.IsTwoSided := hL J List.mem_cons_self
    have hL' : L'.prod.IsTwoSided :=
      listProd_isTwoSided L' fun M hM ↦ hL M (List.mem_cons_of_mem J hM)
    rcases Ideal.IsTwoSidedPrime.le_or_le_of_mul_le hle with hJQ | hL'Q
    · exact ⟨J, List.mem_cons_self, hJQ⟩
    · obtain ⟨K, hKL', hKQ⟩ := ih (fun M hM ↦ hL M (List.mem_cons_of_mem J hM)) hL'Q
      exact ⟨K, List.mem_cons_of_mem J hKL', hKQ⟩

private theorem finset_exists_maximal_ge {α : Type*} [PartialOrder α] (s : Finset α)
    {a : α} (ha : a ∈ s) : ∃ m ∈ s, a ≤ m ∧ ∀ b ∈ s, m ≤ b → m = b := by
  classical
  let T : Finset α := s.filter (a ≤ ·)
  obtain ⟨m, hmT, hmMax⟩ := T.exists_maximal ⟨a, Finset.mem_filter.mpr ⟨ha, le_rfl⟩⟩
  obtain ⟨hms, ham⟩ := Finset.mem_filter.mp hmT
  exact ⟨m, hms, ham, fun b hbs hmb ↦
    le_antisymm hmb (hmMax (Finset.mem_filter.mpr ⟨hbs, ham.trans hmb⟩) hmb)⟩

/-- Davis' prime avoidance lemma for semirings: if `P₀, …, Pₙ₋₁` are subtractive two-sided prime
ideals of a semiring `S`, `I` is a two-sided ideal, and `twoSidedSpan {x} ⊔ I ⊈ ⋃ i, P i`, then
there exists `y ∈ I` with `x + y ∉ ⋃ i, P i`. -/
theorem davis_prime_avoidance {S : Type*} [Semiring S] (x : S) (I : Ideal S) [I.IsTwoSided]
    {n : ℕ} (P : Fin n → Ideal S)
    (hP : ∀ i : Fin n, (P i).IsTwoSidedPrime ∧ (P i).IsSubtractive)
    (hnot : ¬ ((twoSidedSpan ({x} : Set S) ⊔ I : Ideal S) : Set S) ⊆ ⋃ i : Fin n, (P i : Set S)) :
    ∃ y ∈ I, x + y ∉ ⋃ i : Fin n, (P i : Set S) := by
  classical
  let SP : Finset (Ideal S) := Finset.image P Finset.univ
  have hSP_prop : ∀ Q ∈ SP, Q.IsTwoSidedPrime ∧ Q.IsSubtractive := fun Q hQ ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ; exact hP i
  let M : Finset (Ideal S) := SP.filter fun Q ↦ ∀ R ∈ SP, Q ≤ R → Q = R
  have hM_sub : M ⊆ SP := Finset.filter_subset _ SP
  have hM_antichain : ∀ K ∈ M, ∀ Q ∈ M, K ≤ Q → K = Q :=
    fun K hK Q hQ hKQ ↦ (Finset.mem_filter.mp hK).2 Q (hM_sub hQ) hKQ
  have hM_cover : ∀ i : Fin n, ∃ Q ∈ M, P i ≤ Q := fun i ↦ by
    obtain ⟨Q, hQSP, hPiQ, hQmax⟩ :=
      finset_exists_maximal_ge SP (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    exact ⟨Q, Finset.mem_filter.mpr ⟨hQSP, hQmax⟩, hPiQ⟩
  let A : Finset (Ideal S) := M.filter fun Q ↦ x ∈ Q
  let B : Finset (Ideal S) := M.filter fun Q ↦ x ∉ Q
  have hB2 : ∀ K ∈ B.toList, K.IsTwoSided := fun K hK ↦
    (hSP_prop K (hM_sub (Finset.mem_filter.mp (Finset.mem_toList.mp hK)).1)).1.toIsTwoSided
  have hBprod2 : B.toList.prod.IsTwoSided := listProd_isTwoSided B.toList hB2
  let J : Ideal S := I * B.toList.prod
  have hJ2 : J.IsTwoSided := inferInstance
  have hnot_le_A : ∀ Q ∈ A, ¬ J ≤ Q := fun Q hQA hJQ ↦ by
    obtain ⟨hQM, hxQ⟩ := Finset.mem_filter.mp hQA
    have hQprime : Q.IsTwoSidedPrime := (hSP_prop Q (hM_sub hQM)).1
    have hQ2 : Q.IsTwoSided := hQprime.toIsTwoSided
    rcases Ideal.IsTwoSidedPrime.le_or_le_of_mul_le hJQ with hIQ | hBQ
    · obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp (hM_sub hQM)
      have hsup : twoSidedSpan ({x} : Set S) ⊔ I ≤ P i₀ :=
        sup_le (twoSidedSpan_singleton_le_iff.mpr hxQ) hIQ
      exact hnot fun a ha ↦ Set.mem_iUnion.mpr ⟨i₀, hsup ha⟩
    · obtain ⟨K, hKBlist, hKQ⟩ := exists_le_of_listProd_le_prime B.toList hB2 hBQ
      obtain ⟨hKM, hxnotK⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hKBlist)
      exact hxnotK ((hM_antichain K hKM Q hQM hKQ) ▸ hxQ)
  have hJnot_sub : ¬ (J : Set S) ⊆ ⋃ Q ∈ A, (Q : Set S) := fun hJsub ↦ by
    obtain ⟨Q, hQA, hJQ⟩ := prime_avoidance_semiring_of_isTwoSidedPrime A id
      (fun Q hQ ↦
        let hp := hSP_prop Q (hM_sub (Finset.mem_filter.mp hQ).1)
        ⟨hp.2, hp.1⟩) J hJsub
    exact hnot_le_A Q hQA hJQ
  obtain ⟨y, hyJ, hynotA⟩ := Set.not_subset.mp hJnot_sub
  have hyB : ∀ Q ∈ B, y ∈ Q := fun Q hQB ↦
    listProd_le_of_mem B.toList hB2 (Finset.mem_toList.mpr hQB) (Ideal.mul_le_right hyJ)
  refine ⟨y, Ideal.mul_le_left hyJ, ?_⟩
  simp only [Set.mem_iUnion, SetLike.mem_coe, not_exists]
  intro i hxyPi
  obtain ⟨Q, hQM, hPiQ⟩ := hM_cover i
  have hQsub : Q.IsSubtractive := (hSP_prop Q (hM_sub hQM)).2
  by_cases hxQ : x ∈ Q
  · exact hynotA (Set.mem_iUnion₂.mpr
      ⟨Q, Finset.mem_filter.mpr ⟨hQM, hxQ⟩, Ideal.mem_of_add_mem_left (hPiQ hxyPi) hxQ⟩)
  · exact hxQ (Ideal.mem_of_add_mem_right (hPiQ hxyPi) (hyB Q (Finset.mem_filter.mpr ⟨hQM, hxQ⟩)))

/-- Commutative semiring specialization of Davis' prime avoidance lemma. -/
theorem davis_prime_avoidance_commSemiring {S : Type*} [CommSemiring S] (x : S) (I : Ideal S)
    {n : ℕ} (P : Fin n → Ideal S)
    (hP : ∀ i : Fin n, (P i).IsPrime ∧ (P i).IsSubtractive)
    (hnot : ¬ ((Ideal.span ({x} : Set S) ⊔ I : Ideal S) : Set S) ⊆ ⋃ i : Fin n, (P i : Set S)) :
    ∃ y ∈ I, x + y ∉ ⋃ i : Fin n, (P i : Set S) := by
  have hspan_eq : twoSidedSpan ({x} : Set S) = Ideal.span ({x} : Set S) :=
    le_antisymm (twoSidedSpan_def ({x} : Set S) ▸ Ideal.mul_le_left)
      (Ideal.span_le.mpr (subset_twoSidedSpan {x}))
  rw [← hspan_eq] at hnot
  exact davis_prime_avoidance x I P
    (fun i ↦ ⟨Ideal.isTwoSidedPrime_iff_isPrime.mpr (hP i).1, (hP i).2⟩) hnot

end DavisPrimeAvoidance

end Papers.arxiv_2411_10725
