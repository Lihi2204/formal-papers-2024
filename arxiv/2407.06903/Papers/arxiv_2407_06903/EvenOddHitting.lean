/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Vilkas, "Left-continuous random walk
   on $\mathbb{Z}$ and the parity of its hitting times", arXiv:2407.06903,
   https://arxiv.org/abs/2407.06903, DOI: https://doi.org/10.1007/s10959-025-01440-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06903.Basic

import Papers.arxiv_2407_06903.HittingRecurrence
import Papers.arxiv_2407_06903.ParitySplitting
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

/-!
# Even-Time and Odd-Time Negativity Probabilities (`arXiv:2407.06903`)

Formalization of even-time, odd-time, and joint negativity probabilities for left-continuous random
walks in Section 4 of Timo Vilkas,
*Left-continuous random walk on $\mathbb{Z}$ and the parity of its hitting times*
(`left-continuous_RW.tex`, lines 285--398, `arXiv:2407.06903`).

## Main declarations

* Path events for negative visits at even, odd, and arbitrary positive times:
  `evenNegEvent`, `oddNegEvent`, `negEvent`, their definitional and membership characterizations
  (`evenNegEvent_def`, `oddNegEvent_def`, `negEvent_def`, `mem_evenNegEvent_iff`,
  `mem_oddNegEvent_iff`, `mem_negEvent_iff`, `mem_evenNegEvent_iff_exists_even`,
  `mem_oddNegEvent_iff_exists_odd`, `evenNegEvent_union_oddNegEvent_eq_negEvent`), measurability
  (`measurableSet_evenNegEvent`, `measurableSet_oddNegEvent`, `measurableSet_negEvent`), and
  `HasLaw` transport lemmas to path space `ℕ → ℤ` (`measureReal_evenNegEvent_eq_of_hasLaw`,
  `measureReal_oddNegEvent_eq_of_hasLaw`, `measureReal_negEvent_eq_of_hasLaw`,
  `measureReal_evenNegEvent_inter_oddNegEvent_eq_of_hasLaw`).
* Exact probability of visiting `(-∞, 0)` at an even positive time starting from `0`:
  `theorem_even`.
* Exact probabilities of visiting `(-∞, 0)` at an odd positive time and at both even and odd
  positive times starting from `0`: `corollary_odd_prob`, `corollary_odd_inter`,
  `corollary_odd_inter_eq_div`, `corollary_odd`.
* General non-negative starting level `k : ℕ`: `corollary_generalstart_even`,
  `corollary_generalstart_odd`, `corollary_generalstart_inter`, `corollary_generalstart`.

## Source correspondence

* Section 4, Theorem `\label{even}` (`left-continuous_RW.tex`, lines 289--333): `theorem_even`.
* Section 4, Corollary `\label{odd}` (`left-continuous_RW.tex`, lines 335--360):
  `corollary_odd_prob`, `corollary_odd_inter`, `corollary_odd_inter_eq_div`, `corollary_odd`.
* Section 4, Corollary `\label{generalstart}` (`left-continuous_RW.tex`, lines 364--398):
  `corollary_generalstart_even`, `corollary_generalstart_odd`, `corollary_generalstart_inter`,
  `corollary_generalstart`.
-/

public section

namespace Papers.arxiv_2407_06903

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal ProbabilityTheory

section PathEvents

variable {Ω : Type*}

/-- Event that a `ℤ`-valued process `S` is strictly negative at some positive even time `2 * n`
(`n ≥ 1`). -/
def evenNegEvent (S : ℕ → Ω → ℤ) : Set Ω := {ω | ∃ n : ℕ, 1 ≤ n ∧ S (2 * n) ω < 0}

/-- Definitional expansion of `evenNegEvent`. -/
theorem evenNegEvent_def (S : ℕ → Ω → ℤ) :
    evenNegEvent S = {ω | ∃ n : ℕ, 1 ≤ n ∧ S (2 * n) ω < 0} := (rfl)

/-- Event that a `ℤ`-valued process `S` is strictly negative at some positive odd time `2 * n - 1`
(`n ≥ 1`). -/
def oddNegEvent (S : ℕ → Ω → ℤ) : Set Ω := {ω | ∃ n : ℕ, 1 ≤ n ∧ S (2 * n - 1) ω < 0}

/-- Definitional expansion of `oddNegEvent`. -/
theorem oddNegEvent_def (S : ℕ → Ω → ℤ) :
    oddNegEvent S = {ω | ∃ n : ℕ, 1 ≤ n ∧ S (2 * n - 1) ω < 0} := (rfl)

/-- Event that a `ℤ`-valued process `S` is strictly negative at some positive time `n ≥ 1`. -/
def negEvent (S : ℕ → Ω → ℤ) : Set Ω := {ω | ∃ n : ℕ, 1 ≤ n ∧ S n ω < 0}

/-- Definitional expansion of `negEvent`. -/
theorem negEvent_def (S : ℕ → Ω → ℤ) :
    negEvent S = {ω | ∃ n : ℕ, 1 ≤ n ∧ S n ω < 0} := (rfl)

/-- Membership characterization of `evenNegEvent`. -/
@[simp, grind =]
theorem mem_evenNegEvent_iff (S : ℕ → Ω → ℤ) (ω : Ω) :
    ω ∈ evenNegEvent S ↔ ∃ n : ℕ, 1 ≤ n ∧ S (2 * n) ω < 0 := Iff.rfl

/-- Membership characterization of `oddNegEvent`. -/
@[simp, grind =]
theorem mem_oddNegEvent_iff (S : ℕ → Ω → ℤ) (ω : Ω) :
    ω ∈ oddNegEvent S ↔ ∃ n : ℕ, 1 ≤ n ∧ S (2 * n - 1) ω < 0 := Iff.rfl

/-- Membership characterization of `negEvent`. -/
@[simp, grind =]
theorem mem_negEvent_iff (S : ℕ → Ω → ℤ) (ω : Ω) :
    ω ∈ negEvent S ↔ ∃ n : ℕ, 1 ≤ n ∧ S n ω < 0 := Iff.rfl

/-- Characterization of `evenNegEvent S` via an existential positive even index `k`. -/
theorem mem_evenNegEvent_iff_exists_even (S : ℕ → Ω → ℤ) (ω : Ω) :
    ω ∈ evenNegEvent S ↔ ∃ k : ℕ, 1 ≤ k ∧ Even k ∧ S k ω < 0 := by
  rw [mem_evenNegEvent_iff]
  constructor
  · rintro ⟨n, hn, hlt⟩
    exact ⟨2 * n, by omega, even_two_mul n, hlt⟩
  · rintro ⟨k, hk1, ⟨m, hm⟩, hlt⟩
    have hm2 : k = 2 * m := by omega
    refine ⟨m, by omega, ?_⟩
    rwa [← hm2]

/-- Characterization of `oddNegEvent S` via an existential odd index `k`. -/
theorem mem_oddNegEvent_iff_exists_odd (S : ℕ → Ω → ℤ) (ω : Ω) :
    ω ∈ oddNegEvent S ↔ ∃ k : ℕ, Odd k ∧ S k ω < 0 := by
  rw [mem_oddNegEvent_iff]
  constructor
  · rintro ⟨n, hn, hlt⟩
    refine ⟨2 * n - 1, ⟨n - 1, by omega⟩, hlt⟩
  · rintro ⟨k, ⟨m, hm⟩, hlt⟩
    refine ⟨m + 1, by omega, ?_⟩
    have hidx : 2 * (m + 1) - 1 = k := by omega
    rwa [hidx]

/-- Partition of `negEvent S` into even-time and odd-time negativity events. -/
theorem evenNegEvent_union_oddNegEvent_eq_negEvent (S : ℕ → Ω → ℤ) :
    evenNegEvent S ∪ oddNegEvent S = negEvent S := by
  ext ω
  simp only [Set.mem_union, mem_evenNegEvent_iff_exists_even, mem_oddNegEvent_iff_exists_odd,
    mem_negEvent_iff]
  constructor
  · rintro (⟨k, hk1, _, hlt⟩ | ⟨k, hk_odd, hlt⟩)
    · exact ⟨k, hk1, hlt⟩
    · obtain ⟨m, hm⟩ := hk_odd
      exact ⟨k, by omega, hlt⟩
  · rintro ⟨k, hk1, hlt⟩
    rcases Nat.even_or_odd k with he | ho
    · exact Or.inl ⟨k, hk1, he, hlt⟩
    · exact Or.inr ⟨k, ho, hlt⟩

/-- Measurability of `evenNegEvent S` when every coordinate `S n` is measurable. -/
theorem measurableSet_evenNegEvent [MeasurableSpace Ω] {S : ℕ → Ω → ℤ}
    (hS : ∀ n, Measurable (S n)) : MeasurableSet (evenNegEvent S) := by
  have heq : evenNegEvent S = ⋃ n : ℕ, ⋃ (_ : 1 ≤ n), (S (2 * n)) ⁻¹' Set.Iio 0 := by
    ext ω
    simp [mem_evenNegEvent_iff]
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_Iio.preimage (hS (2 * n))

/-- Measurability of `oddNegEvent S` when every coordinate `S n` is measurable. -/
theorem measurableSet_oddNegEvent [MeasurableSpace Ω] {S : ℕ → Ω → ℤ}
    (hS : ∀ n, Measurable (S n)) : MeasurableSet (oddNegEvent S) := by
  have heq : oddNegEvent S = ⋃ n : ℕ, ⋃ (_ : 1 ≤ n), (S (2 * n - 1)) ⁻¹' Set.Iio 0 := by
    ext ω
    simp [mem_oddNegEvent_iff]
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_Iio.preimage (hS (2 * n - 1))

/-- Measurability of `negEvent S` when every coordinate `S n` is measurable. -/
theorem measurableSet_negEvent [MeasurableSpace Ω] {S : ℕ → Ω → ℤ}
    (hS : ∀ n, Measurable (S n)) : MeasurableSet (negEvent S) := by
  rw [← evenNegEvent_union_oddNegEvent_eq_negEvent S]
  exact (measurableSet_evenNegEvent hS).union (measurableSet_oddNegEvent hS)

private lemma measureReal_preimage_eq_of_hasLaw [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (ℕ → ℤ)} {S : ℕ → Ω → ℤ} (hS : HasLaw (fun ω n ↦ S n ω) ν P)
    {A : Set (ℕ → ℤ)} (hA : MeasurableSet A) :
    P.real ((fun ω n ↦ S n ω) ⁻¹' A) = ν.real A := by
  rw [← hS.map_eq, map_measureReal_apply_of_aemeasurable hS.aemeasurable hA]

private lemma measurableSet_coord_evenNegEvent :
    MeasurableSet (evenNegEvent fun n (w : ℕ → ℤ) ↦ w n) :=
  measurableSet_evenNegEvent fun n ↦ measurable_pi_apply n

private lemma measurableSet_coord_oddNegEvent :
    MeasurableSet (oddNegEvent fun n (w : ℕ → ℤ) ↦ w n) :=
  measurableSet_oddNegEvent fun n ↦ measurable_pi_apply n

private lemma measurableSet_coord_negEvent :
    MeasurableSet (negEvent fun n (w : ℕ → ℤ) ↦ w n) :=
  measurableSet_negEvent fun n ↦ measurable_pi_apply n

/-- Transporting `P.real (evenNegEvent S)` along `HasLaw` to path space `ℕ → ℤ`. -/
theorem measureReal_evenNegEvent_eq_of_hasLaw [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (ℕ → ℤ)} {S : ℕ → Ω → ℤ} (hS : HasLaw (fun ω n ↦ S n ω) ν P) :
    P.real (evenNegEvent S) = ν.real (evenNegEvent fun n (w : ℕ → ℤ) ↦ w n) := by
  have hpre : (fun ω n ↦ S n ω) ⁻¹' (evenNegEvent fun n (w : ℕ → ℤ) ↦ w n) =
      evenNegEvent S := by
    ext ω
    simp
  rw [← hpre]
  exact measureReal_preimage_eq_of_hasLaw hS measurableSet_coord_evenNegEvent

/-- Transporting `P.real (oddNegEvent S)` along `HasLaw` to path space `ℕ → ℤ`. -/
theorem measureReal_oddNegEvent_eq_of_hasLaw [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (ℕ → ℤ)} {S : ℕ → Ω → ℤ} (hS : HasLaw (fun ω n ↦ S n ω) ν P) :
    P.real (oddNegEvent S) = ν.real (oddNegEvent fun n (w : ℕ → ℤ) ↦ w n) := by
  have hpre : (fun ω n ↦ S n ω) ⁻¹' (oddNegEvent fun n (w : ℕ → ℤ) ↦ w n) =
      oddNegEvent S := by
    ext ω
    simp
  rw [← hpre]
  exact measureReal_preimage_eq_of_hasLaw hS measurableSet_coord_oddNegEvent

/-- Transporting `P.real (negEvent S)` along `HasLaw` to path space `ℕ → ℤ`. -/
theorem measureReal_negEvent_eq_of_hasLaw [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (ℕ → ℤ)} {S : ℕ → Ω → ℤ} (hS : HasLaw (fun ω n ↦ S n ω) ν P) :
    P.real (negEvent S) = ν.real (negEvent fun n (w : ℕ → ℤ) ↦ w n) := by
  have hpre : (fun ω n ↦ S n ω) ⁻¹' (negEvent fun n (w : ℕ → ℤ) ↦ w n) = negEvent S := by
    ext ω
    simp
  rw [← hpre]
  exact measureReal_preimage_eq_of_hasLaw hS measurableSet_coord_negEvent

/-- Transporting `P.real (evenNegEvent S ∩ oddNegEvent S)` along `HasLaw` to path space
`ℕ → ℤ`. -/
theorem measureReal_evenNegEvent_inter_oddNegEvent_eq_of_hasLaw [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Measure (ℕ → ℤ)} {S : ℕ → Ω → ℤ}
    (hS : HasLaw (fun ω n ↦ S n ω) ν P) :
    P.real (evenNegEvent S ∩ oddNegEvent S) =
      ν.real ((evenNegEvent fun n (w : ℕ → ℤ) ↦ w n) ∩
        (oddNegEvent fun n (w : ℕ → ℤ) ↦ w n)) := by
  have hpre : (fun ω n ↦ S n ω) ⁻¹'
      ((evenNegEvent fun n (w : ℕ → ℤ) ↦ w n) ∩ (oddNegEvent fun n (w : ℕ → ℤ) ↦ w n)) =
      evenNegEvent S ∩ oddNegEvent S := by
    ext ω
    simp
  rw [← hpre]
  exact measureReal_preimage_eq_of_hasLaw hS
    (measurableSet_coord_evenNegEvent.inter measurableSet_coord_oddNegEvent)

end PathEvents

section WalkLawStrongMarkov

private lemma withTop_coe_eq_natCast (n : ℕ) : (WithTop.some n : WithTop ℕ) = (n : WithTop ℕ) :=
  rfl

private lemma hittingAfter_congr {Ω₁ Ω₂ : Type*} {u₁ : ℕ → Ω₁ → ℤ} {u₂ : ℕ → Ω₂ → ℤ}
    {s : Set ℤ} {m : ℕ} {ω₁ : Ω₁} {ω₂ : Ω₂} (h : ∀ j, u₁ j ω₁ = u₂ j ω₂) :
    hittingAfter u₁ s m ω₁ = hittingAfter u₂ s m ω₂ := by
  classical
  simp only [hittingAfter_def, h]

private lemma disjoint_isEvenTime_isOddTime {α : Type*} (f : α → WithTop ℕ) :
    Disjoint {x | IsEvenTime (f x)} {x | IsOddTime (f x)} := by
  refine Set.disjoint_left.2 fun x he ho ↦ ?_
  simp only [Set.mem_ofPred_eq] at he ho
  obtain ⟨n, hn, hfn⟩ := isEvenTime_iff_exists.1 he
  rw [hfn, isOddTime_coe] at ho
  exact Nat.not_even_iff_odd.2 ho hn

private lemma stoppedValue_hittingAfter_singleton {s : Set ℤ} {y : ℤ} {m : ℕ}
    (hs : s = {y}) {w : ℕ → ℤ}
    (hw : hittingAfter (fun n (x : ℕ → ℤ) ↦ x n) s m w ≠ ⊤) :
    stoppedValue (fun n (x : ℕ → ℤ) ↦ x n)
      (hittingAfter (fun n (x : ℕ → ℤ) ↦ x n) s m) w = y := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hw
  rw [stoppedValue_of_eq hr.symm]
  have hmem : w (hittingAfter (fun n (x : ℕ → ℤ) ↦ x n) s m w).untopA ∈ s :=
    hittingAfter_mem_set_of_ne_top hw
  have huntop : (hittingAfter (fun n (x : ℕ → ℤ) ↦ x n) s m w).untopA = r := by
    rw [← hr]; rfl
  rwa [huntop, hs, Set.mem_singleton_iff] at hmem

private lemma walkLaw_inter_stoppedValue_shift (μ : Measure ℤ) [IsProbabilityMeasure μ]
    (a y : ℤ) {τ : (ℕ → ℤ) → WithTop ℕ}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℤ)) τ)
    {A : Set (ℕ → ℤ)} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hy : ∀ w ∈ A ∩ {w | τ w ≠ ⊤}, stoppedValue (fun n (x : ℕ → ℤ) ↦ x n) τ w = y)
    {B : Set (ℕ → ℤ)} (hB : MeasurableSet B) :
    (walkLaw μ a).real
        (A ∩ {w | τ w ≠ ⊤} ∩ stoppedValue (fun n ↦ (shift ℤ)^[n]) τ ⁻¹' B) =
      (walkLaw μ a).real (A ∩ {w | τ w ≠ ⊤}) * (walkLaw μ y).real B := by
  have hsm := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul
    (Measure.dirac a) (Measure.additiveWalk μ) hτ hA hy
  rw [← walkLaw_def μ a, ← walkLaw_def μ y] at hsm
  have hθ : Measurable (stoppedValue (fun n ↦ (shift ℤ)^[n]) τ) :=
    measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n) hτ.measurable'
  have hS : MeasurableSet (A ∩ {w | τ w ≠ ⊤}) :=
    (hτ.measurableSpace_le _ hA).inter ((measurableSet_singleton ⊤).preimage hτ.measurable').compl
  have hev := congrArg (fun ν : Measure (ℕ → ℤ) ↦ (ν B).toReal) hsm
  rw [Measure.map_apply hθ hB, Measure.restrict_apply' hS, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul] at hev
  rw [Set.inter_comm (A ∩ {w | τ w ≠ ⊤}) (stoppedValue (fun n ↦ (shift ℤ)^[n]) τ ⁻¹' B)]
  simpa only [measureReal_def] using hev

private lemma walkLaw_zero_eval_one_eq (μ : Measure ℤ) [IsProbabilityMeasure μ] (c : ℤ) :
    (walkLaw μ 0).real {w : ℕ → ℤ | w 1 = c} = μ.real {c} := by
  let B : Set (ℕ → ℤ) := {v | v 0 = c}
  have hB : MeasurableSet B := (measurableSet_singleton c).preimage (measurable_pi_apply 0)
  have hpre : {w : ℕ → ℤ | w 1 = c} = shift ℤ ⁻¹' B := rfl
  rw [hpre, walkLaw_shift_preimage_eq_tsum μ 0 hB]
  have hsingle : ∀ k : ℤ,
      μ.real {k} * (walkLaw μ (0 + k)).real B = if k = c then μ.real {c} else 0 := by
    intro k
    rw [zero_add]
    by_cases hkc : k = c
    · subst hkc
      have hae : B =ᵐ[walkLaw μ k] (Set.univ : Set (ℕ → ℤ)) := by
        filter_upwards [walkLaw_ae_apply_zero μ k] with v hv0
        simp [B, hv0]
      simp [measureReal_congr hae, probReal_univ]
    · have hae : B =ᵐ[walkLaw μ k] (∅ : Set (ℕ → ℤ)) := by
        filter_upwards [walkLaw_ae_apply_zero μ k] with v hv0
        simp [B, hv0, hkc]
      simp [hkc, measureReal_congr hae]
  rw [tsum_congr hsingle]
  simp

private lemma oddNegEvent_shift_even_iff_of_nonneg_before {u : ℕ → ℤ} {m : ℕ}
    (hm : Even m) (hpre : ∀ j : ℕ, 1 ≤ j → j < m → 0 ≤ u j) :
    u ∈ oddNegEvent (fun n (x : ℕ → ℤ) ↦ x n) ↔
      (shift ℤ)^[m] u ∈ oddNegEvent (fun n (x : ℕ → ℤ) ↦ x n) := by
  simp only [mem_oddNegEvent_iff_exists_odd]
  constructor
  · rintro ⟨j, hj_odd, hju⟩
    have hj1 : 1 ≤ j := by
      obtain ⟨r, rfl⟩ := hj_odd
      omega
    have hge : m ≤ j := by
      by_contra hlt
      exact absurd hju (not_lt_of_ge (hpre j hj1 (not_le.1 hlt)))
    have hne : j ≠ m := fun heq ↦ Nat.not_even_iff_odd.2 hj_odd (heq ▸ hm)
    let k := j - m
    have hmk : m + k = j := Nat.add_sub_cancel' hge
    have hk_odd : Odd k := by
      have hodd_sum : Odd (m + k) := hmk ▸ hj_odd
      exact Nat.not_even_iff_odd.1 fun hk_even ↦
        Nat.not_even_iff_odd.2 hodd_sum (hm.add hk_even)
    refine ⟨k, hk_odd, ?_⟩
    rw [shift_iterate_apply, Nat.add_comm, hmk]
    exact hju
  · rintro ⟨k, hk_odd, hku⟩
    rw [shift_iterate_apply, Nat.add_comm] at hku
    exact ⟨m + k, hm.add_odd hk_odd, hku⟩

private lemma nonneg_before_return_of_lt_neg_two {u : ℕ → ℤ}
    (hu0 : u 0 = -1) (hstep : ∀ n : ℕ, (-1 : ℤ) ≤ u (n + 1) - u n)
    {m : ℕ}
    (hret : hittingAfter (fun n (x : ℕ → ℤ) ↦ x n) {(-1 : ℤ)} 1 u = (m : WithTop ℕ))
    (hlt : hittingAfter (fun n (x : ℕ → ℤ) ↦ x n) {(-1 : ℤ)} 1 u <
      hittingAfter (fun n (x : ℕ → ℤ) ↦ x n) {(-2 : ℤ)} 0 u)
    {j : ℕ} (hj1 : 1 ≤ j) (hjm : j < m) : 0 ≤ u j := by
  by_contra hneg
  rw [not_le] at hneg
  have hjm' : (j : WithTop ℕ) < hittingAfter (fun n (x : ℕ → ℤ) ↦ x n) {(-1 : ℤ)} 1 u := by
    rw [hret]
    exact Nat.cast_lt.2 hjm
  have hne1 : u j ≠ -1 := by
    rw [← withTop_coe_eq_natCast] at hjm'
    have hnot := notMem_of_lt_hittingAfter hjm' hj1
    simpa [Set.mem_singleton_iff] using hnot
  have hjle2 : u j ≤ -2 := by omega
  obtain ⟨i, hi, hi2⟩ := exists_eq_of_le_of_le_of_neg_one_le_step hstep (Nat.zero_le j)
    hjle2 (by omega : (-2 : ℤ) ≤ u 0)
  have hle_neg2 : hittingAfter (fun n (x : ℕ → ℤ) ↦ x n) {(-2 : ℤ)} 0 u ≤ (i : WithTop ℕ) := by
    rw [← withTop_coe_eq_natCast]
    exact hittingAfter_le_of_mem (Nat.zero_le i) hi2
  have him : (i : WithTop ℕ) < (m : WithTop ℕ) := Nat.cast_lt.2 (lt_of_le_of_lt hi.2 hjm)
  exact not_le_of_gt (hlt.trans_le (hle_neg2.trans (him.trans_eq hret.symm).le)) le_rfl

private lemma walkLaw_neg_one_cover (μ : Measure ℤ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ k ∂μ, (-1 : ℤ) ≤ k) :
    let coord : ℕ → (ℕ → ℤ) → ℤ := fun n u ↦ u n
    let τ_ret := hittingAfter coord {(-1 : ℤ)} 1
    let τ_neg2 := hittingAfter coord {(-2 : ℤ)} 0
    ∀ᵐ u ∂walkLaw μ (-1),
      u 1 = -2 ∨ (∀ n : ℕ, 1 ≤ n → 0 ≤ u n) ∨
        (IsOddTime (τ_ret u) ∧ τ_ret u < τ_neg2 u) ∨
        (IsEvenTime (τ_ret u) ∧ τ_ret u < τ_neg2 u) := by
  intro coord τ_ret τ_neg2
  let φ : (ℕ → ℤ) → (ℕ → ℤ) := fun u n ↦ u n + 1
  have hret_shift : ∀ u, returnZeroPos coord (φ u) = τ_ret u := fun u ↦ by
    rw [returnZeroPos_def]
    have h1 : hittingAfter coord {(0 : ℤ)} 1 (φ u) =
        hittingAfter (fun n x ↦ coord n x + 1) {(-1 : ℤ) + 1} 1 u :=
      hittingAfter_congr fun j ↦ by simp [coord, φ]
    rw [h1, hittingAfter_add_const_singleton]
  have hneg_shift : ∀ u, hittingNegOne coord (φ u) = τ_neg2 u := fun u ↦ by
    rw [hittingNegOne_def]
    have h1 : hittingAfter coord {(-1 : ℤ)} 0 (φ u) =
        hittingAfter (fun n x ↦ coord n x + 1) {(-2 : ℤ) + 1} 0 u :=
      hittingAfter_congr fun j ↦ by simp [coord, φ]
    rw [h1, hittingAfter_add_const_singleton]
  filter_upwards [walkLaw_ae_apply_zero μ (-1), walkLaw_ae_neg_one_le_step hμ (-1)] with
    u hu0 hstep
  have hw0 : φ u 0 = 0 := by simp [φ, hu0]
  have hw_step : ∀ n : ℕ, (-1 : ℤ) ≤ φ u (n + 1) - φ u n := fun n ↦ by
    simp only [φ]
    linarith [hstep n]
  rcases leftContinuous_start_zero_trichotomy hw_step hw0 with h1 | hlt | hpos
  · exact Or.inl (by simp [φ] at h1; omega)
  · have hlt' : τ_ret u < τ_neg2 u := by
      rw [← hret_shift u, ← hneg_shift u, returnZeroPos_def, hittingNegOne_def]
      rw [returnZeroPos_def, hittingNegOne_def] at hlt
      rwa [hittingAfter_congr (u₁ := coord) (u₂ := fun n (_ : Unit) ↦ φ u n) (fun _ ↦ rfl),
        hittingAfter_congr (u₁ := coord) (u₂ := fun n (_ : Unit) ↦ φ u n) (fun _ ↦ rfl)]
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt')
    have hm' : τ_ret u = (m : WithTop ℕ) := by rw [← hm]; rfl
    rcases Nat.even_or_odd m with he | ho
    · exact Or.inr (Or.inr (Or.inr ⟨by rw [hm', isEvenTime_coe]; exact he, hlt'⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨by rw [hm', isOddTime_coe]; exact ho, hlt'⟩))
  · exact Or.inr (Or.inl fun n hn ↦ by
      have hpn := hpos n hn
      simp only [φ] at hpn
      omega)

private lemma walkLaw_neg_one_tau_pieces (μ : Measure ℤ) [IsProbabilityMeasure μ] :
    let coord : ℕ → (ℕ → ℤ) → ℤ := fun n u ↦ u n
    let τ_ret := hittingAfter coord {(-1 : ℤ)} 1
    let τ_neg2 := hittingAfter coord {(-2 : ℤ)} 0
    (walkLaw μ (-1)).real {u | IsOddTime (τ_ret u) ∧ τ_ret u < τ_neg2 u} =
        tauProb (walkLaw μ 0) coord * tauOddProb (walkLaw μ 0) coord ∧
      (walkLaw μ (-1)).real {u | IsEvenTime (τ_ret u) ∧ τ_ret u < τ_neg2 u} =
        tauProb (walkLaw μ 0) coord * (1 - tauOddProb (walkLaw μ 0) coord) := by
  intro coord τ_ret τ_neg2
  let hτ_ret := isStoppingTime_hittingAfter_singleton_piLE (-1 : ℤ) 1
  let hτ_neg2 := isStoppingTime_hittingAfter_singleton_piLE (-2 : ℤ) 0
  let E₃ : Set (ℕ → ℤ) := {u | IsOddTime (τ_ret u) ∧ τ_ret u < τ_neg2 u}
  let E₄ : Set (ℕ → ℤ) := {u | IsEvenTime (τ_ret u) ∧ τ_ret u < τ_neg2 u}
  have hlt_filt : MeasurableSet[hτ_ret.measurableSpace] {u | τ_ret u < τ_neg2 u} := by
    have hcompl : {u : ℕ → ℤ | τ_ret u < τ_neg2 u} = {u | τ_neg2 u ≤ τ_ret u}ᶜ := by
      ext u; simp [not_le]
    rw [hcompl]
    exact (hτ_neg2.measurableSet_stopping_time_le hτ_ret).compl
  have hE₄ : MeasurableSet E₄ :=
    hτ_ret.measurableSpace_le _ ((measurableSet_stopping_isEvenTime hτ_ret).inter hlt_filt)
  have hd34 : Disjoint E₃ E₄ :=
    (disjoint_isEvenTime_isOddTime τ_ret).symm.mono (fun _ hu ↦ hu.1) (fun _ hu ↦ hu.1)
  let φ : (ℕ → ℤ) → (ℕ → ℤ) := fun u n ↦ u n + 1
  have hφ : Measurable φ := Measurable.of_eval fun n ↦ (measurable_pi_apply n).add_const 1
  have hmap : (walkLaw μ (-1)).map φ = walkLaw μ 0 := by
    simpa [φ] using walkLaw_map_add μ (-1) 1
  have hret_shift : ∀ u, returnZeroPos coord (φ u) = τ_ret u := fun u ↦ by
    rw [returnZeroPos_def]
    have h1 : hittingAfter coord {(0 : ℤ)} 1 (φ u) =
        hittingAfter (fun n x ↦ coord n x + 1) {(-1 : ℤ) + 1} 1 u :=
      hittingAfter_congr fun j ↦ by simp [coord, φ]
    rw [h1, hittingAfter_add_const_singleton]
  have hneg_shift : ∀ u, hittingNegOne coord (φ u) = τ_neg2 u := fun u ↦ by
    rw [hittingNegOne_def]
    have h1 : hittingAfter coord {(-1 : ℤ)} 0 (φ u) =
        hittingAfter (fun n x ↦ coord n x + 1) {(-2 : ℤ) + 1} 0 u :=
      hittingAfter_congr fun j ↦ by simp [coord, φ]
    rw [h1, hittingAfter_add_const_singleton]
  let F₀ : Set (ℕ → ℤ) := {w | returnZeroPos coord w < hittingNegOne coord w}
  have hF₀ : MeasurableSet F₀ := by
    have hlt_set : MeasurableSet {p : WithTop ℕ × WithTop ℕ | p.1 < p.2} :=
      MeasurableSet.of_discrete
    exact hlt_set.preimage ((measurable_returnZeroPos fun n ↦ measurable_pi_apply n).prodMk
      (measurable_hittingNegOne fun n ↦ measurable_pi_apply n))
  let O₀ : Set (ℕ → ℤ) := {w | IsOddTime (returnZeroPos coord w)}
  have hO₀ : MeasurableSet O₀ :=
    MeasurableSet.of_discrete.preimage (measurable_returnZeroPos fun n ↦ measurable_pi_apply n)
  have h3_val : (walkLaw μ (-1)).real E₃ =
      tauProb (walkLaw μ 0) coord * tauOddProb (walkLaw μ 0) coord := by
    have hpre : E₃ = φ ⁻¹' (F₀ ∩ O₀) := by
      ext u
      simp only [E₃, F₀, O₀, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
        hret_shift u, hneg_shift u, and_comm]
    rw [hpre, ← map_measureReal_apply hφ (hF₀.inter hO₀), hmap]
    have hmul := ProbabilityTheory.cond_mul_eq_inter hF₀ O₀ (walkLaw μ 0)
    have hto := congrArg ENNReal.toReal hmul
    rw [ENNReal.toReal_mul, mul_comm] at hto
    rw [tauProb_def, tauOddProb_def]
    change (walkLaw μ 0).real (F₀ ∩ O₀) = (walkLaw μ 0).real F₀ * ((walkLaw μ 0)[|F₀]).real O₀
    simpa only [measureReal_def] using hto.symm
  have h4_val : (walkLaw μ (-1)).real E₄ =
      tauProb (walkLaw μ 0) coord * (1 - tauOddProb (walkLaw μ 0) coord) := by
    have hpre_union : (E₃ ∪ E₄) = φ ⁻¹' F₀ := by
      ext u
      simp only [E₃, E₄, F₀, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq,
        hret_shift u, hneg_shift u]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h
        obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h)
        have hm' : τ_ret u = (m : WithTop ℕ) := by rw [← hm]; rfl
        rcases Nat.even_or_odd m with he | ho
        · exact Or.inr ⟨by rw [hm', isEvenTime_coe]; exact he, h⟩
        · exact Or.inl ⟨by rw [hm', isOddTime_coe]; exact ho, h⟩
    have hunion_val : (walkLaw μ (-1)).real (E₃ ∪ E₄) = tauProb (walkLaw μ 0) coord := by
      rw [hpre_union, ← map_measureReal_apply hφ hF₀, hmap, tauProb_def]
    rw [measureReal_union hd34 hE₄] at hunion_val
    linarith
  exact ⟨h3_val, h4_val⟩

private lemma walkLaw_neg_one_e4_inter_odd (μ : Measure ℤ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ k ∂μ, (-1 : ℤ) ≤ k) :
    let coord : ℕ → (ℕ → ℤ) → ℤ := fun n u ↦ u n
    let τ_ret := hittingAfter coord {(-1 : ℤ)} 1
    let τ_neg2 := hittingAfter coord {(-2 : ℤ)} 0
    (walkLaw μ (-1)).real
        ({u | IsEvenTime (τ_ret u) ∧ τ_ret u < τ_neg2 u} ∩ oddNegEvent coord) =
      (walkLaw μ (-1)).real {u | IsEvenTime (τ_ret u) ∧ τ_ret u < τ_neg2 u} *
        (walkLaw μ (-1)).real (oddNegEvent coord) := by
  intro coord τ_ret τ_neg2
  let hτ_ret := isStoppingTime_hittingAfter_singleton_piLE (-1 : ℤ) 1
  let hτ_neg2 := isStoppingTime_hittingAfter_singleton_piLE (-2 : ℤ) 0
  let θ := stoppedValue (fun n ↦ (shift ℤ)^[n]) τ_ret
  let E₄ : Set (ℕ → ℤ) := {u | IsEvenTime (τ_ret u) ∧ τ_ret u < τ_neg2 u}
  let O : Set (ℕ → ℤ) := oddNegEvent coord
  have hlt_filt : MeasurableSet[hτ_ret.measurableSpace] {u | τ_ret u < τ_neg2 u} := by
    have hcompl : {u : ℕ → ℤ | τ_ret u < τ_neg2 u} = {u | τ_neg2 u ≤ τ_ret u}ᶜ := by
      ext u; simp [not_le]
    rw [hcompl]
    exact (hτ_neg2.measurableSet_stopping_time_le hτ_ret).compl
  have hE₄_filt : MeasurableSet[hτ_ret.measurableSpace] E₄ :=
    (measurableSet_stopping_isEvenTime hτ_ret).inter hlt_filt
  have hE₄_sub : E₄ ∩ {u | τ_ret u ≠ ⊤} = E₄ := by
    refine Set.inter_eq_left.2 fun u hu ↦ ?_
    obtain ⟨m, hm⟩ := isEvenTime_iff_exists.1 hu.1
    simp only [Set.mem_ofPred_eq]
    rw [hm.2]
    exact WithTop.natCast_ne_top m
  have hae_E4 : (E₄ ∩ O) =ᵐ[walkLaw μ (-1)] (E₄ ∩ {u | τ_ret u ≠ ⊤} ∩ θ ⁻¹' O) := by
    rw [hE₄_sub]
    filter_upwards [walkLaw_ae_apply_zero μ (-1), walkLaw_ae_neg_one_le_step hμ (-1)] with
      u hu0 hstep
    simp only [Set.mem_inter_iff, Set.mem_preimage, and_congr_right_iff]
    intro hu4
    obtain ⟨m, hm_even, hm_eq⟩ := isEvenTime_iff_exists.1 hu4.1
    have hθ_eq : θ u = (shift ℤ)^[m] u := stoppedValue_of_eq hm_eq
    rw [hθ_eq]
    exact oddNegEvent_shift_even_iff_of_nonneg_before hm_even fun j hj1 hjm ↦
      nonneg_before_return_of_lt_neg_two hu0 hstep hm_eq hu4.2 hj1 hjm
  rw [measureReal_congr hae_E4,
    walkLaw_inter_stoppedValue_shift μ (-1) (-1) hτ_ret hE₄_filt
      (fun u hu ↦ stoppedValue_hittingAfter_singleton rfl hu.2) measurableSet_coord_oddNegEvent,
    hE₄_sub]

private lemma walkLaw_neg_one_oddNegEvent_eq (μ : Measure ℤ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ k ∂μ, (-1 : ℤ) ≤ k) :
    let coord : ℕ → (ℕ → ℤ) → ℤ := fun n u ↦ u n
    (walkLaw μ (-1)).real (oddNegEvent coord) =
      μ.real {(-1 : ℤ)} + tauProb (walkLaw μ 0) coord * tauOddProb (walkLaw μ 0) coord +
        tauProb (walkLaw μ 0) coord * (1 - tauOddProb (walkLaw μ 0) coord) *
          (walkLaw μ (-1)).real (oddNegEvent coord) := by
  intro coord
  let τ_ret : (ℕ → ℤ) → WithTop ℕ := hittingAfter coord {(-1 : ℤ)} 1
  let τ_neg2 : (ℕ → ℤ) → WithTop ℕ := hittingAfter coord {(-2 : ℤ)} 0
  let hτ_ret := isStoppingTime_hittingAfter_singleton_piLE (-1 : ℤ) 1
  let hτ_neg2 := isStoppingTime_hittingAfter_singleton_piLE (-2 : ℤ) 0
  let E₁ : Set (ℕ → ℤ) := {u | u 1 = -2}
  let E₂ : Set (ℕ → ℤ) := {u | ∀ n : ℕ, 1 ≤ n → 0 ≤ u n}
  let E₃ : Set (ℕ → ℤ) := {u | IsOddTime (τ_ret u) ∧ τ_ret u < τ_neg2 u}
  let E₄ : Set (ℕ → ℤ) := {u | IsEvenTime (τ_ret u) ∧ τ_ret u < τ_neg2 u}
  let O : Set (ℕ → ℤ) := oddNegEvent coord
  have hlt_m : MeasurableSet {u : ℕ → ℤ | τ_ret u < τ_neg2 u} :=
    (MeasurableSet.of_discrete (s := {p : WithTop ℕ × WithTop ℕ | p.1 < p.2})).preimage
      (hτ_ret.measurable'.prodMk hτ_neg2.measurable')
  have hE₂ : MeasurableSet E₂ := by
    have heq : E₂ = ⋂ n : ℕ, ⋂ (_ : 1 ≤ n), (fun u : ℕ → ℤ ↦ u n) ⁻¹' Set.Ici 0 := by
      ext u; simp [E₂]
    rw [heq]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_Ici.preimage (measurable_pi_apply n)
  have hE₃ : MeasurableSet E₃ :=
    (MeasurableSet.of_discrete.preimage hτ_ret.measurable').inter hlt_m
  have hE₄ : MeasurableSet E₄ :=
    (MeasurableSet.of_discrete.preimage hτ_ret.measurable').inter hlt_m
  have hd12 : Disjoint E₁ E₂ := Set.disjoint_left.2 fun u h1 h2 ↦ by
    have h0 := h2 1 le_rfl; simp only [Set.mem_ofPred_eq, E₁] at h1; omega
  have hd1_lt : Disjoint E₁ {u | τ_ret u < τ_neg2 u} := Set.disjoint_left.2 fun u h1 hlt ↦ by
    simp only [Set.mem_ofPred_eq, E₁] at h1
    have hle1 : (1 : WithTop ℕ) ≤ τ_ret u := by
      rw [← WithTop.coe_one]
      exact le_hittingAfter u
    have hle2 : τ_neg2 u ≤ (1 : WithTop ℕ) := by
      rw [← WithTop.coe_one]
      exact hittingAfter_le_of_mem (Nat.zero_le 1) (by simp [coord, h1])
    exact not_le_of_gt hlt (hle2.trans hle1)
  have hd2_lt : Disjoint E₂ {u | τ_ret u < τ_neg2 u} := Set.disjoint_left.2 fun u h2 hlt ↦ by
    have hne : τ_ret u ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hne
    have hm' : τ_ret u = (m : WithTop ℕ) := by rw [← hm]; rfl
    have hle1 : (1 : WithTop ℕ) ≤ τ_ret u := by
      rw [← WithTop.coe_one]
      exact le_hittingAfter u
    have hm1 : 1 ≤ m := Nat.cast_le.1 (hm' ▸ hle1)
    have hmem : u (τ_ret u).untopA = -1 := by
      simpa only [Set.mem_singleton_iff] using hittingAfter_mem_set_of_ne_top hne
    have huntop : (τ_ret u).untopA = m := by rw [← hm]; rfl
    have hm0 := h2 m hm1
    rw [huntop] at hmem; omega
  have hd13 : Disjoint E₁ E₃ := hd1_lt.mono_right fun _ hu ↦ hu.2
  have hd14 : Disjoint E₁ E₄ := hd1_lt.mono_right fun _ hu ↦ hu.2
  have hd23 : Disjoint E₂ E₃ := hd2_lt.mono_right fun _ hu ↦ hu.2
  have hd24 : Disjoint E₂ E₄ := hd2_lt.mono_right fun _ hu ↦ hu.2
  have hd34 : Disjoint E₃ E₄ :=
    (disjoint_isEvenTime_isOddTime τ_ret).symm.mono (fun _ hu ↦ hu.1) (fun _ hu ↦ hu.1)
  have hae_O : O =ᵐ[walkLaw μ (-1)] (E₁ ∩ O) ∪ (E₂ ∩ O) ∪ (E₃ ∩ O) ∪ (E₄ ∩ O) := by
    filter_upwards [walkLaw_neg_one_cover μ hμ] with u hu
    simp only [Set.mem_union, Set.mem_inter_iff]
    constructor
    · intro h
      rcases hu with h1 | h2 | h3 | h4
      · exact Or.inl (Or.inl (Or.inl ⟨h1, h⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨h2, h⟩))
      · exact Or.inl (Or.inr ⟨h3, h⟩)
      · exact Or.inr ⟨h4, h⟩
    · rintro (((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
  have hO_m : MeasurableSet O := measurableSet_coord_oddNegEvent
  have hsum : (walkLaw μ (-1)).real O =
      (walkLaw μ (-1)).real (E₁ ∩ O) + (walkLaw μ (-1)).real (E₂ ∩ O) +
        (walkLaw μ (-1)).real (E₃ ∩ O) + (walkLaw μ (-1)).real (E₄ ∩ O) := by
    rw [measureReal_congr hae_O,
      measureReal_union (((hd14.mono Set.inter_subset_left Set.inter_subset_left).union_left
        (hd24.mono Set.inter_subset_left Set.inter_subset_left)).union_left
        (hd34.mono Set.inter_subset_left Set.inter_subset_left)) (hE₄.inter hO_m),
      measureReal_union ((hd13.mono Set.inter_subset_left Set.inter_subset_left).union_left
        (hd23.mono Set.inter_subset_left Set.inter_subset_left)) (hE₃.inter hO_m),
      measureReal_union (hd12.mono Set.inter_subset_left Set.inter_subset_left) (hE₂.inter hO_m)]
  let φ : (ℕ → ℤ) → (ℕ → ℤ) := fun u n ↦ u n + 1
  have hφ : Measurable φ := Measurable.of_eval fun n ↦ (measurable_pi_apply n).add_const 1
  have h1_sub : E₁ ⊆ O := fun u hu ↦
    (mem_oddNegEvent_iff_exists_odd coord u).2 ⟨1, odd_one, by
      simp only [Set.mem_ofPred_eq, E₁] at hu; simp [coord, hu]⟩
  have h1_val : (walkLaw μ (-1)).real (E₁ ∩ O) = μ.real {(-1 : ℤ)} := by
    rw [Set.inter_eq_left.2 h1_sub]
    have hpre : E₁ = φ ⁻¹' {w : ℕ → ℤ | w 1 = -1} := by ext u; simp [E₁, φ]; omega
    have hset : MeasurableSet {w : ℕ → ℤ | w 1 = -1} :=
      (measurableSet_singleton (-1 : ℤ)).preimage (measurable_pi_apply 1)
    rw [hpre, ← map_measureReal_apply hφ hset, show (walkLaw μ (-1)).map φ = walkLaw μ 0 from by
      simpa [φ] using walkLaw_map_add μ (-1) 1, walkLaw_zero_eval_one_eq]
  have h2_val : (walkLaw μ (-1)).real (E₂ ∩ O) = 0 := by
    have h2_empty : E₂ ∩ O = ∅ := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and,
        Set.mem_ofPred_eq, E₂, O, mem_oddNegEvent_iff_exists_odd]
      rintro h2 ⟨j, ⟨r, rfl⟩, hj⟩
      have h0 := h2 (2 * r + 1) (by omega); simp only [coord] at hj; omega
    rw [h2_empty, measureReal_empty]
  have h3_sub : E₃ ⊆ O := fun u hu ↦ by
    obtain ⟨m, hm⟩ := isOddTime_iff_exists.1 hu.1
    have hne : τ_ret u ≠ ⊤ := hm.2 ▸ WithTop.natCast_ne_top m
    have hmem : u (τ_ret u).untopA = -1 := by
      simpa only [Set.mem_singleton_iff] using hittingAfter_mem_set_of_ne_top hne
    have huntop : (τ_ret u).untopA = m := by rw [hm.2]; rfl
    exact (mem_oddNegEvent_iff_exists_odd coord u).2 ⟨m, hm.1, by
      rw [huntop] at hmem; simp [coord, hmem]⟩
  obtain ⟨h3_prob, h4_prob⟩ := walkLaw_neg_one_tau_pieces μ
  have h3_val : (walkLaw μ (-1)).real (E₃ ∩ O) =
      tauProb (walkLaw μ 0) coord * tauOddProb (walkLaw μ 0) coord := by
    rw [Set.inter_eq_left.2 h3_sub]; exact h3_prob
  have h4_val : (walkLaw μ (-1)).real (E₄ ∩ O) =
      tauProb (walkLaw μ 0) coord * (1 - tauOddProb (walkLaw μ 0) coord) *
        (walkLaw μ (-1)).real O := by
    rw [walkLaw_neg_one_e4_inter_odd μ hμ]
    exact congrArg (· * (walkLaw μ (-1)).real O) h4_prob
  nth_rw 1 [hsum]; rw [h1_val, h2_val, h3_val, h4_val]; ring

private lemma evenNegEvent_shift_odd_iff_of_nonneg_before {w : ℕ → ℤ} {m : ℕ}
    (hm : Odd m) (hpre : ∀ j : ℕ, j < m → 0 ≤ w j) :
    w ∈ evenNegEvent (fun n (x : ℕ → ℤ) ↦ x n) ↔
      (shift ℤ)^[m] w ∈ oddNegEvent (fun n (x : ℕ → ℤ) ↦ x n) := by
  simp only [mem_evenNegEvent_iff_exists_even, mem_oddNegEvent_iff_exists_odd]
  constructor
  · rintro ⟨r, _, hr_even, hrw⟩
    have hge : m ≤ r := by
      by_contra hlt
      exact absurd hrw (not_lt_of_ge (hpre r (not_le.1 hlt)))
    let s := r - m
    have hms : m + s = r := Nat.add_sub_cancel' hge
    have hs_odd : Odd s := by
      have heven_sum : Even (m + s) := hms ▸ hr_even
      rw [Nat.even_add] at heven_sum
      exact Nat.not_even_iff_odd.1 fun he ↦ Nat.not_even_iff_odd.2 hm (heven_sum.2 he)
    refine ⟨s, hs_odd, ?_⟩
    rw [shift_iterate_apply, Nat.add_comm, hms]
    exact hrw
  · rintro ⟨s, hs_odd, hsw⟩
    rw [shift_iterate_apply, Nat.add_comm] at hsw
    have hm1 : 1 ≤ m := by
      obtain ⟨r, rfl⟩ := hm
      omega
    exact ⟨m + s, by omega, hm.add_odd hs_odd, hsw⟩

private lemma hittingNegOne_coe_spec {w : ℕ → ℤ} (h0 : 0 ≤ w 0)
    (hstep : ∀ n : ℕ, (-1 : ℤ) ≤ w (n + 1) - w n) {m : ℕ}
    (hm : hittingAfter (fun n (x : ℕ → ℤ) ↦ x n) {(-1 : ℤ)} 0 w = (m : WithTop ℕ)) :
    1 ≤ m ∧ w m = -1 ∧ ∀ j : ℕ, j < m → 0 ≤ w j := by
  have hne : hittingAfter (fun n (x : ℕ → ℤ) ↦ x n) {(-1 : ℤ)} 0 w ≠ ⊤ :=
    hm ▸ WithTop.natCast_ne_top m
  have hmem := hittingAfter_mem_set_of_ne_top hne
  have huntop : (hittingAfter (fun n (x : ℕ → ℤ) ↦ x n) {(-1 : ℤ)} 0 w).untopA = m := by
    rw [hm]; rfl
  rw [huntop, Set.mem_singleton_iff] at hmem
  have hm1 : 1 ≤ m := by
    by_contra hlt
    have hm0 : m = 0 := by omega
    rw [hm0] at hmem
    omega
  refine ⟨hm1, hmem, fun j hj ↦ nonneg_of_lt_hittingAfter_neg_one hstep h0 ?_⟩
  change (j : WithTop ℕ) < hittingAfter (fun n (x : ℕ → ℤ) ↦ x n) {(-1 : ℤ)} 0 w
  rw [hm]
  exact Nat.cast_lt.2 hj

private lemma walkLaw_nat_ae_even_odd_decomp {μ : Measure ℤ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ k ∂μ, (-1 : ℤ) ≤ k) (k : ℕ) :
    let coord : ℕ → (ℕ → ℤ) → ℤ := fun n w ↦ w n
    let τ := hittingAfter coord {(-1 : ℤ)} 0
    let θ := stoppedValue (fun n ↦ (shift ℤ)^[n]) τ
    let AE : Set (ℕ → ℤ) := {w | IsEvenTime (τ w)}
    let AO : Set (ℕ → ℤ) := {w | IsOddTime (τ w)}
    evenNegEvent coord =ᵐ[walkLaw μ (k : ℤ)] (AE ∪ (AO ∩ θ ⁻¹' oddNegEvent coord)) ∧
      oddNegEvent coord =ᵐ[walkLaw μ (k : ℤ)] (AO ∪ (AE ∩ θ ⁻¹' oddNegEvent coord)) ∧
      (evenNegEvent coord ∪ oddNegEvent coord) =ᵐ[walkLaw μ (k : ℤ)] {w | τ w ≠ ⊤} := by
  intro coord τ θ AE AO
  let E := evenNegEvent coord
  let O := oddNegEvent coord
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [walkLaw_ae_apply_zero μ (k : ℤ), walkLaw_ae_neg_one_le_step hμ (k : ℤ)] with
      w hw0 hstep
    have h0 : 0 ≤ w 0 := hw0 ▸ Int.natCast_nonneg k
    cases hτw : τ w with
    | top =>
      have hnE : w ∉ E := fun hwE ↦ by
        obtain ⟨n, _, _, hwn⟩ := (mem_evenNegEvent_iff_exists_even coord w).1 hwE
        have hle := hittingAfter_neg_one_le_of_lt_zero hstep h0 hwn
        have hτ_det : τ w = hittingAfter (fun n (_ : Unit) ↦ w n) {(-1 : ℤ)} 0 () := rfl
        rw [← hτ_det, hτw] at hle
        exact absurd hle (not_le_of_gt (WithTop.coe_lt_top n))
      simp [E, AE, AO, hτw, hnE]
    | coe m =>
      have hm_eq : τ w = (m : WithTop ℕ) := by rw [hτw]; rfl
      obtain ⟨hm1, hw_hit, hpre⟩ := hittingNegOne_coe_spec h0 hstep hm_eq
      have hθ_eq : θ w = (shift ℤ)^[m] w := stoppedValue_of_eq hm_eq
      rcases Nat.even_or_odd m with he | ho
      · have hwE : w ∈ E := (mem_evenNegEvent_iff_exists_even coord w).2 ⟨m, hm1, he, by
          simp [coord, hw_hit]⟩
        simp [E, AE, hm_eq, he, hwE]
      · have hnot_even : ¬ Even m := Nat.not_even_iff_odd.2 ho
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, AE, AO,
          hm_eq, isEvenTime_coe, isOddTime_coe, hnot_even, ho, true_and, false_or, hθ_eq]
        exact evenNegEvent_shift_odd_iff_of_nonneg_before ho hpre
  · filter_upwards [walkLaw_ae_apply_zero μ (k : ℤ), walkLaw_ae_neg_one_le_step hμ (k : ℤ)] with
      w hw0 hstep
    have h0 : 0 ≤ w 0 := hw0 ▸ Int.natCast_nonneg k
    cases hτw : τ w with
    | top =>
      have hnO : w ∉ O := fun hwO ↦ by
        obtain ⟨n, _, hwn⟩ := (mem_oddNegEvent_iff_exists_odd coord w).1 hwO
        have hle := hittingAfter_neg_one_le_of_lt_zero hstep h0 hwn
        have hτ_det : τ w = hittingAfter (fun n (_ : Unit) ↦ w n) {(-1 : ℤ)} 0 () := rfl
        rw [← hτ_det, hτw] at hle
        exact absurd hle (not_le_of_gt (WithTop.coe_lt_top n))
      simp [O, AE, AO, hτw, hnO]
    | coe m =>
      have hm_eq : τ w = (m : WithTop ℕ) := by rw [hτw]; rfl
      obtain ⟨_, hw_hit, hpre⟩ := hittingNegOne_coe_spec h0 hstep hm_eq
      have hθ_eq : θ w = (shift ℤ)^[m] w := stoppedValue_of_eq hm_eq
      rcases Nat.even_or_odd m with he | ho
      · have hnot_odd : ¬ Odd m := Nat.not_odd_iff_even.2 he
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, AE, AO,
          hm_eq, isEvenTime_coe, isOddTime_coe, he, hnot_odd, true_and, false_or, hθ_eq]
        exact oddNegEvent_shift_even_iff_of_nonneg_before he fun j _ hjm ↦ hpre j hjm
      · have hwO : w ∈ O := (mem_oddNegEvent_iff_exists_odd coord w).2 ⟨m, ho, by
          simp [coord, hw_hit]⟩
        simp [O, AO, hm_eq, ho, hwO]
  · filter_upwards [walkLaw_ae_apply_zero μ (k : ℤ), walkLaw_ae_neg_one_le_step hμ (k : ℤ)] with
      w hw0 hstep
    have h0 : 0 ≤ w 0 := hw0 ▸ Int.natCast_nonneg k
    rw [evenNegEvent_union_oddNegEvent_eq_negEvent, mem_negEvent_iff]
    constructor
    · rintro ⟨n, _, hwn⟩
      have hle := hittingAfter_neg_one_le_of_lt_zero hstep h0 hwn
      have hτ_det : τ w = hittingAfter (fun n (_ : Unit) ↦ w n) {(-1 : ℤ)} 0 () := rfl
      rw [← hτ_det] at hle
      exact ne_top_of_le_ne_top (WithTop.natCast_ne_top n) hle
    · intro hne
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hne
      have hm_eq : τ w = (m : WithTop ℕ) := by rw [← hm]; rfl
      obtain ⟨hm1, hw_hit, _⟩ := hittingNegOne_coe_spec h0 hstep hm_eq
      exact ⟨m, hm1, by simp [coord, hw_hit]⟩

private lemma walkLaw_nat_even_odd_inter_in_terms_of_q {μ : Measure ℤ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ k ∂μ, (-1 : ℤ) ≤ k) (k : ℕ) :
    let coord : ℕ → (ℕ → ℤ) → ℤ := fun n w ↦ w n
    let q := (walkLaw μ (-1)).real (oddNegEvent coord)
    let p_even := (walkLaw μ (k : ℤ)).real {w | IsEvenTime (hittingNegOne coord w)}
    let p_odd := (walkLaw μ (k : ℤ)).real {w | IsOddTime (hittingNegOne coord w)}
    (walkLaw μ (k : ℤ)).real (evenNegEvent coord) = p_even + p_odd * q ∧
      (walkLaw μ (k : ℤ)).real (oddNegEvent coord) = p_odd + p_even * q ∧
      (walkLaw μ (k : ℤ)).real (evenNegEvent coord ∩ oddNegEvent coord) =
        (rhoProb (walkLaw μ 0) coord) ^ (k + 1) * q := by
  intro coord q p_even p_odd
  let τ : (ℕ → ℤ) → WithTop ℕ := hittingAfter coord {(-1 : ℤ)} 0
  let hτ := isStoppingTime_hittingAfter_singleton_piLE (-1 : ℤ) 0
  let θ := stoppedValue (fun n ↦ (shift ℤ)^[n]) τ
  let AE : Set (ℕ → ℤ) := {w | IsEvenTime (τ w)}
  let AO : Set (ℕ → ℤ) := {w | IsOddTime (τ w)}
  let E := evenNegEvent coord
  let O := oddNegEvent coord
  have hAE_filt : MeasurableSet[hτ.measurableSpace] AE := measurableSet_stopping_isEvenTime hτ
  have hAO_filt : MeasurableSet[hτ.measurableSpace] AO := measurableSet_stopping_isOddTime hτ
  have hAE_m : MeasurableSet AE := hτ.measurableSpace_le _ hAE_filt
  have hAO_m : MeasurableSet AO := hτ.measurableSpace_le _ hAO_filt
  have hAE_sub : AE ∩ {w | τ w ≠ ⊤} = AE := Set.inter_eq_left.2 fun w hw ↦ by
    obtain ⟨m, hm⟩ := isEvenTime_iff_exists.1 hw
    simp only [Set.mem_ofPred_eq]; rw [hm.2]; exact WithTop.natCast_ne_top m
  have hAO_sub : AO ∩ {w | τ w ≠ ⊤} = AO := Set.inter_eq_left.2 fun w hw ↦ by
    obtain ⟨m, hm⟩ := isOddTime_iff_exists.1 hw
    simp only [Set.mem_ofPred_eq]; rw [hm.2]; exact WithTop.natCast_ne_top m
  have hθ : Measurable θ :=
    measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n) hτ.measurable'
  have hdisj : Disjoint AE AO := disjoint_isEvenTime_isOddTime τ
  obtain ⟨hae_E, hae_O, hae_EO⟩ := walkLaw_nat_ae_even_odd_decomp hμ k
  have hO_m : MeasurableSet O := measurableSet_coord_oddNegEvent
  have hAE_eq_pe : (walkLaw μ (k : ℤ)).real AE = p_even := by
    simp only [p_even, AE, τ, hittingNegOne_def]
  have hAO_eq_po : (walkLaw μ (k : ℤ)).real AO = p_odd := by
    simp only [p_odd, AO, τ, hittingNegOne_def]
  have hE_eq : (walkLaw μ (k : ℤ)).real E = p_even + p_odd * q := by
    have hsm := walkLaw_inter_stoppedValue_shift μ (k : ℤ) (-1) hτ hAO_filt
      (fun w hw ↦ stoppedValue_hittingAfter_singleton rfl hw.2) hO_m
    rw [hAO_sub] at hsm
    rw [measureReal_congr hae_E,
      measureReal_union (hdisj.mono_right Set.inter_subset_left) (hAO_m.inter (hO_m.preimage hθ)),
      hsm, hAE_eq_pe, hAO_eq_po]
  have hO_eq : (walkLaw μ (k : ℤ)).real O = p_odd + p_even * q := by
    have hsm := walkLaw_inter_stoppedValue_shift μ (k : ℤ) (-1) hτ hAE_filt
      (fun w hw ↦ stoppedValue_hittingAfter_singleton rfl hw.2) hO_m
    rw [hAE_sub] at hsm
    rw [measureReal_congr hae_O,
      measureReal_union (hdisj.symm.mono_right Set.inter_subset_left)
        (hAE_m.inter (hO_m.preimage hθ)),
      hsm, hAE_eq_pe, hAO_eq_po]
  have h_union : (walkLaw μ (k : ℤ)).real (E ∪ O) = (rhoProb (walkLaw μ 0) coord) ^ (k + 1) := by
    rw [measureReal_congr hae_EO]
    simpa only [τ, hittingNegOne_def] using walkLaw_hittingNegOne_ne_top_eq_pow μ hμ k
  have h_peo : p_even + p_odd = (rhoProb (walkLaw μ 0) coord) ^ (k + 1) := by
    have hp := walkLaw_isEvenTime_hittingNegOne hμ k
    have ho := walkLaw_isOddTime_hittingNegOne hμ k
    change p_even = _ at hp
    change p_odd = _ at ho
    rw [hp, ho]
    ring
  have h_ie := measureReal_union_add_inter (μ := walkLaw μ (k : ℤ)) (s := E) (t := O) hO_m
  refine ⟨hE_eq, hO_eq, ?_⟩
  calc
    (walkLaw μ (k : ℤ)).real (E ∩ O)
      = (walkLaw μ (k : ℤ)).real E + (walkLaw μ (k : ℤ)).real O -
          (walkLaw μ (k : ℤ)).real (E ∪ O) := by linarith
    _ = (p_even + p_odd) + (p_even + p_odd) * q - (rhoProb (walkLaw μ 0) coord) ^ (k + 1) := by
          rw [hE_eq, hO_eq, h_union]; ring
    _ = (rhoProb (walkLaw μ 0) coord) ^ (k + 1) * q := by rw [h_peo]; ring

end WalkLawStrongMarkov

section MainTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}

private lemma one_sub_tauProb_mul_pos
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    0 < 1 - tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X)) := by
  have := hindep.isProbabilityMeasure
  have hp : 0 < stepProb P (X 0) (-1) := (stepProb_neg_one_pos_iff (hXm 0) hlc).2 hnm
  obtain ⟨hρ_pos, _, _, _⟩ := lemma_rhorec hXm hindep hident hlc hnm hdrift
  have hτ_eq := (lemma_calc_b hXm hindep hident hlc hnm hdrift).2
  have hτ_lt : tauProb P (walkSum X) < 1 := by
    rw [hτ_eq]
    linarith [div_pos hp hρ_pos]
  have hτ_nn : 0 ≤ tauProb P (walkSum X) := tauProb_nonneg P (walkSum X)
  have hτo_nn : 0 ≤ tauOddProb P (walkSum X) := tauOddProb_nonneg P (walkSum X)
  have hmul_le : tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X)) ≤
      tauProb P (walkSum X) := mul_le_of_le_one_right hτ_nn (by linarith)
  linarith

private lemma generalstart_walk_probs
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) (k : ℕ) :
    P.real (evenNegEvent (walkFrom X (k : ℤ))) =
      rhoProb P (walkSum X) ^ (k + 1) *
        (1 - (sigmaProb P (walkSum X) / 2) *
          ((1 - (1 - 2 * rhoOddProb P (walkSum X)) ^ (k + 1)) /
            (1 - tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X))))) ∧
    P.real (oddNegEvent (walkFrom X (k : ℤ))) =
      rhoProb P (walkSum X) ^ (k + 1) *
        (1 - (sigmaProb P (walkSum X) / 2) *
          ((1 + (1 - 2 * rhoOddProb P (walkSum X)) ^ (k + 1)) /
            (1 - tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X))))) ∧
    P.real (evenNegEvent (walkFrom X (k : ℤ)) ∩ oddNegEvent (walkFrom X (k : ℤ))) =
      rhoProb P (walkSum X) ^ (k + 1) *
        (1 - sigmaProb P (walkSum X) /
          (1 - tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X)))) := by
  have := hindep.isProbabilityMeasure
  let μ : Measure ℤ := P.map (X 0)
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).2 ‹_›
  have hlaw : ∀ n, HasLaw (X n) μ P := fun n ↦ ⟨(hXm n).aemeasurable, (hident n).map_eq⟩
  have hμ_lc : ∀ᵐ x ∂μ, (-1 : ℤ) ≤ x := by
    change ∀ᵐ x ∂P.map (X 0), (-1 : ℤ) ≤ x
    rw [ae_map_iff (hXm 0).aemeasurable (measurableSet_Ici : MeasurableSet (Set.Ici (-1 : ℤ)))]
    exact hlc
  let coord : ℕ → (ℕ → ℤ) → ℤ := fun n w ↦ w n
  have hS0 := walkSum_hasLaw_walkLaw hXm hindep hlaw
  have hSk := walkFrom_hasLaw_walkLaw hXm hindep hlaw (k : ℤ)
  have hp_eq : stepProb P (X 0) (-1) = μ.real {(-1 : ℤ)} :=
    stepProb_eq_measureReal_map (hXm 0).aemeasurable (-1)
  have hρ_eq : rhoProb P (walkSum X) = rhoProb (walkLaw μ 0) coord := rhoProb_eq_of_hasLaw hS0
  have hρo_eq : rhoOddProb P (walkSum X) = rhoOddProb (walkLaw μ 0) coord :=
    rhoOddProb_eq_of_hasLaw hS0
  have hσ_eq : sigmaProb P (walkSum X) = sigmaProb (walkLaw μ 0) coord :=
    sigmaProb_eq_of_hasLaw hS0
  have hτ_eq : tauProb P (walkSum X) = tauProb (walkLaw μ 0) coord := tauProb_eq_of_hasLaw hS0
  have hτo_eq : tauOddProb P (walkSum X) = tauOddProb (walkLaw μ 0) coord :=
    tauOddProb_eq_of_hasLaw hS0
  have hD_pos := one_sub_tauProb_mul_pos hXm hindep hident hlc hnm hdrift
  have ha := lemma_calc_a hXm hindep hident hlc hnm hdrift
  let q := (walkLaw μ (-1)).real (oddNegEvent coord)
  have hq_rec := walkLaw_neg_one_oddNegEvent_eq μ hμ_lc
  change q = μ.real {(-1 : ℤ)} + tauProb (walkLaw μ 0) coord * tauOddProb (walkLaw μ 0) coord +
    tauProb (walkLaw μ 0) coord * (1 - tauOddProb (walkLaw μ 0) coord) * q at hq_rec
  rw [← hp_eq, ← hτ_eq, ← hτo_eq] at hq_rec
  have hq_eq : q = 1 - sigmaProb P (walkSum X) /
      (1 - tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X))) := by
    have hD_ne : 1 - tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X)) ≠ 0 := hD_pos.ne'
    have hlin : q * (1 - tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X))) =
        1 - tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X)) - sigmaProb P (walkSum X) := by
      linarith
    field_simp [hD_ne]
    linarith
  obtain ⟨hE_k, hO_k, hEO_k⟩ := walkLaw_nat_even_odd_inter_in_terms_of_q hμ_lc k
  have hpe_val := walkLaw_isEvenTime_hittingNegOne hμ_lc k
  have hpo_val := walkLaw_isOddTime_hittingNegOne hμ_lc k
  rw [← hρ_eq, ← hρo_eq] at hpe_val hpo_val
  rw [← hρ_eq] at hEO_k
  rw [measureReal_evenNegEvent_eq_of_hasLaw hSk, measureReal_oddNegEvent_eq_of_hasLaw hSk,
    measureReal_evenNegEvent_inter_oddNegEvent_eq_of_hasLaw hSk]
  change (walkLaw μ (k : ℤ)).real (evenNegEvent coord) = _ ∧
    (walkLaw μ (k : ℤ)).real (oddNegEvent coord) = _ ∧
    (walkLaw μ (k : ℤ)).real (evenNegEvent coord ∩ oddNegEvent coord) = _
  have hq_eq' : (walkLaw μ (-1)).real (oddNegEvent fun n (w : ℕ → ℤ) ↦ w n) =
      1 - sigmaProb P (walkSum X) /
        (1 - tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X))) := hq_eq
  rw [hE_k, hO_k, hEO_k, hpe_val, hpo_val, hq_eq']
  refine ⟨by ring, by ring, by ring⟩

/-- Exact probability that a left-continuous, non-monotonic random walk with positive drift
started at `0` takes a strictly negative value at some positive even time. -/
theorem theorem_even
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    P.real (evenNegEvent (walkSum X)) =
      rhoProb P (walkSum X) *
        (1 - (sigmaProb P (walkSum X) * rhoOddProb P (walkSum X)) /
          (1 - tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X)))) := by
  have h0 := (generalstart_walk_probs hXm hindep hident hlc hnm hdrift 0).1
  have hsum : walkSum X = walkFrom X ((0 : ℕ) : ℤ) := by
    funext n ω
    rw [walkSum_def, Nat.cast_zero]
  rw [show evenNegEvent (walkSum X) = evenNegEvent (walkFrom X ((0 : ℕ) : ℤ)) by rw [hsum], h0]
  ring

/-- Exact probability that a left-continuous, non-monotonic random walk with positive drift
started at `0` takes a strictly negative value at some positive odd time. -/
theorem corollary_odd_prob
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    P.real (oddNegEvent (walkSum X)) =
      rhoProb P (walkSum X) *
        (1 - (sigmaProb P (walkSum X) * (1 - rhoOddProb P (walkSum X))) /
          (1 - tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X)))) := by
  have h0 := (generalstart_walk_probs hXm hindep hident hlc hnm hdrift 0).2.1
  have hsum : walkSum X = walkFrom X ((0 : ℕ) : ℤ) := by
    funext n ω
    rw [walkSum_def, Nat.cast_zero]
  rw [show oddNegEvent (walkSum X) = oddNegEvent (walkFrom X ((0 : ℕ) : ℤ)) by rw [hsum], h0]
  ring

/-- Exact probability that a left-continuous, non-monotonic random walk with positive drift
started at `0` visits `(-∞, 0)` at both an even positive time and an odd positive time,
expressed via `σ`. -/
theorem corollary_odd_inter
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    P.real (evenNegEvent (walkSum X) ∩ oddNegEvent (walkSum X)) =
      rhoProb P (walkSum X) *
        (1 - sigmaProb P (walkSum X) /
          (1 - tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X)))) := by
  have h0 := (generalstart_walk_probs hXm hindep hident hlc hnm hdrift 0).2.2
  have hsum : walkSum X = walkFrom X ((0 : ℕ) : ℤ) := by
    funext n ω
    rw [walkSum_def, Nat.cast_zero]
  rw [show evenNegEvent (walkSum X) ∩ oddNegEvent (walkSum X) =
    evenNegEvent (walkFrom X ((0 : ℕ) : ℤ)) ∩ oddNegEvent (walkFrom X ((0 : ℕ) : ℤ)) by
      rw [hsum], h0]
  ring

/-- Exact probability that a left-continuous, non-monotonic random walk with positive drift
started at `0` visits `(-∞, 0)` at both an even positive time and an odd positive time,
expressed via `p_{-1}` and `τ_odd`. -/
theorem corollary_odd_inter_eq_div
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    P.real (evenNegEvent (walkSum X) ∩ oddNegEvent (walkSum X)) =
      rhoProb P (walkSum X) *
        ((stepProb P (X 0) (-1) + tauProb P (walkSum X) * tauOddProb P (walkSum X)) /
          (1 - tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X)))) := by
  have hinter := corollary_odd_inter hXm hindep hident hlc hnm hdrift
  have ha := lemma_calc_a hXm hindep hident hlc hnm hdrift
  have hD_ne : 1 - tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X)) ≠ 0 :=
    (one_sub_tauProb_mul_pos hXm hindep hident hlc hnm hdrift).ne'
  rw [hinter]
  congr 1
  field_simp [hD_ne]
  linarith

/-- Bundled formulas for `P(oddNegEvent (walkSum X))` and
`P(evenNegEvent (walkSum X) ∩ oddNegEvent (walkSum X))` for a left-continuous, non-monotonic
random walk with positive drift started at `0`. -/
theorem corollary_odd
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    P.real (oddNegEvent (walkSum X)) =
      rhoProb P (walkSum X) *
        (1 - (sigmaProb P (walkSum X) * (1 - rhoOddProb P (walkSum X))) /
          (1 - tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X)))) ∧
    P.real (evenNegEvent (walkSum X) ∩ oddNegEvent (walkSum X)) =
      rhoProb P (walkSum X) *
        (1 - sigmaProb P (walkSum X) /
          (1 - tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X)))) ∧
    P.real (evenNegEvent (walkSum X) ∩ oddNegEvent (walkSum X)) =
      rhoProb P (walkSum X) *
        ((stepProb P (X 0) (-1) + tauProb P (walkSum X) * tauOddProb P (walkSum X)) /
          (1 - tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X)))) :=
  ⟨corollary_odd_prob hXm hindep hident hlc hnm hdrift,
    corollary_odd_inter hXm hindep hident hlc hnm hdrift,
    corollary_odd_inter_eq_div hXm hindep hident hlc hnm hdrift⟩

/-- Exact probability that a left-continuous, non-monotonic random walk with positive drift
started at `k : ℕ` visits `(-∞, 0)` at some positive even time. -/
theorem corollary_generalstart_even
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) (k : ℕ) :
    P.real (evenNegEvent (walkFrom X (k : ℤ))) =
      rhoProb P (walkSum X) ^ (k + 1) *
        (1 - (sigmaProb P (walkSum X) / 2) *
          ((1 - (1 - 2 * rhoOddProb P (walkSum X)) ^ (k + 1)) /
            (1 - tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X))))) :=
  (generalstart_walk_probs hXm hindep hident hlc hnm hdrift k).1

/-- Exact probability that a left-continuous, non-monotonic random walk with positive drift
started at `k : ℕ` visits `(-∞, 0)` at some positive odd time. -/
theorem corollary_generalstart_odd
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) (k : ℕ) :
    P.real (oddNegEvent (walkFrom X (k : ℤ))) =
      rhoProb P (walkSum X) ^ (k + 1) *
        (1 - (sigmaProb P (walkSum X) / 2) *
          ((1 + (1 - 2 * rhoOddProb P (walkSum X)) ^ (k + 1)) /
            (1 - tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X))))) :=
  (generalstart_walk_probs hXm hindep hident hlc hnm hdrift k).2.1

/-- Exact probability that a left-continuous, non-monotonic random walk with positive drift
started at `k : ℕ` visits `(-∞, 0)` at both an even positive time and an odd positive time. -/
theorem corollary_generalstart_inter
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) (k : ℕ) :
    P.real (evenNegEvent (walkFrom X (k : ℤ)) ∩ oddNegEvent (walkFrom X (k : ℤ))) =
      rhoProb P (walkSum X) ^ (k + 1) *
        (1 - sigmaProb P (walkSum X) /
          (1 - tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X)))) :=
  (generalstart_walk_probs hXm hindep hident hlc hnm hdrift k).2.2

/-- Bundled formulas for `evenNegEvent`, `oddNegEvent`, and `evenNegEvent ∩ oddNegEvent` for a
left-continuous, non-monotonic random walk with positive drift started at `k : ℕ`. -/
theorem corollary_generalstart
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) (k : ℕ) :
    P.real (evenNegEvent (walkFrom X (k : ℤ))) =
      rhoProb P (walkSum X) ^ (k + 1) *
        (1 - (sigmaProb P (walkSum X) / 2) *
          ((1 - (1 - 2 * rhoOddProb P (walkSum X)) ^ (k + 1)) /
            (1 - tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X))))) ∧
    P.real (oddNegEvent (walkFrom X (k : ℤ))) =
      rhoProb P (walkSum X) ^ (k + 1) *
        (1 - (sigmaProb P (walkSum X) / 2) *
          ((1 + (1 - 2 * rhoOddProb P (walkSum X)) ^ (k + 1)) /
            (1 - tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X))))) ∧
    P.real (evenNegEvent (walkFrom X (k : ℤ)) ∩ oddNegEvent (walkFrom X (k : ℤ))) =
      rhoProb P (walkSum X) ^ (k + 1) *
        (1 - sigmaProb P (walkSum X) /
          (1 - tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X)))) :=
  generalstart_walk_probs hXm hindep hident hlc hnm hdrift k

end MainTheorems

end Papers.arxiv_2407_06903
