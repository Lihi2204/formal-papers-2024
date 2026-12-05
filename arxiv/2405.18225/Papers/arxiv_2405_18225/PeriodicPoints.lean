module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Andrzej Kukla and Piotr Miska,
"On practical sets and $A$-practical numbers", arXiv:2405.18225 (v1),
https://arxiv.org/abs/2405.18225. Original paper copyright (c) 2024 Andrzej Kukla and Piotr Miska,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2405_18225.PracticalSets

/-!
# Periodic Points of the $A$-Practical Mapping $\mathcal{PR}$

This module formalizes Section 4.3 (*"Periodic points of $\mathcal{PR}$"*) of Andrzej Kukla and
Piotr Miska, *"On practical sets and $A$-practical numbers"* (`arXiv:2405.18225v1`).

Given `A : Set ℕ+`, `practicalOf A` denotes the set $\Pr(A)$ of all $A$-practical positive
integers, defining the dynamical mapping $\mathcal{PR} : \mathcal{P}(\mathbb{N}^+) \to
\mathcal{P}(\mathbb{N}^+)$. We formalize the characterization of membership in $\Pr(A)$ via the
proper divisor intersection $S(n) \cap A$, prove that every periodic cycle of $\mathcal{PR}$ has
even length and collapses to a $2$-periodic orbit (so every periodic point has minimal period $2$),
construct a family of $2$-periodic points `(periodicPointA I, periodicPointB I)` indexed by subsets
`I : Set ℕ+`, establish that the set of $2$-periodic points has cardinality `Cardinal.continuum`,
and compute the explicit initial segments up to $72$ for the canonical parameter
`I = Set.univ \ {1}`.

## Main declarations

- **Proper-divisor characterization of $A$-practicality**:
  `mem_practicalOf_of_properDivisors_practical_and_ge`,
  `mem_symmDiff_practicalOf_of_properDivisors_practical_and_lt`,
  `notMem_practicalOf_of_properDivisors_not_practical`.
- **Period-$2$ rigidity of periodic orbits of $\mathcal{PR}$**:
  `isPeriodicPt_practicalOf_iff_even_and_iter_two`,
  `periodic_cycle_even_and_two_periodic`,
  `minimalPeriod_practicalOf_of_two_periodic`.
- **Inductive construction of $2$-periodic pairs**:
  `periodicStepAB`, `periodicSeqAB`, `periodicPointA`, `periodicPointB`,
  `practicalOf_periodicPointA_eq_periodicPointB`,
  `practicalOf_periodicPointB_eq_periodicPointA`,
  `practicalOf_practicalOf_periodicPointA`,
  `exists_two_periodic_point_practicalOf`.
- **Continuum cardinality of $2$-periodic points**:
  `odd_prime_mem_periodicPointA_iff`,
  `periodicPointA_empty_eq_singleton_two`,
  `periodicPointA_injOn_odd_primes`,
  `cardinal_two_periodic_points_practicalOf`.
- **Explicit prefix computation for $I = \mathbb{N}^+ \setminus \{1\}$**:
  `defaultPeriodicParam`,
  `periodicPointA_default_inter_Iic_72`,
  `practicalOf_periodicPointA_default_inter_Iic_25`,
  `compl_practicalOf_periodicPointA_default_inter_Iic_72`,
  `not_mem_union_default_18_54_66`,
  `union_default_periodicPoint_ne_univ`.

## Source correspondence

- `arXiv:2405.18225v1`, Section 4.3 (*"Periodic points of $\mathcal{PR}$"*):
  - `\label{4: S(n) characterization of A-practicality}`:
    `mem_practicalOf_of_properDivisors_practical_and_ge`,
    `mem_symmDiff_practicalOf_of_properDivisors_practical_and_lt`,
    `notMem_practicalOf_of_properDivisors_not_practical`.
  - Cycle period rigidity theorem:
    `periodic_cycle_even_and_two_periodic`,
    `isPeriodicPt_practicalOf_iff_even_and_iter_two`,
    `minimalPeriod_practicalOf_of_two_periodic`.
  - `\label{4: existance of 2-periodic point}`:
    `periodicSeqAB`, `periodicPointA`, `periodicPointB`,
    `practicalOf_periodicPointA_eq_periodicPointB`,
    `practicalOf_periodicPointB_eq_periodicPointA`,
    `practicalOf_practicalOf_periodicPointA`,
    `exists_two_periodic_point_practicalOf`.
  - Continuum many $2$-periodic points theorem:
    `odd_prime_mem_periodicPointA_iff`,
    `periodicPointA_injOn_odd_primes`,
    `cardinal_two_periodic_points_practicalOf`.
  - `\label{pairexample}`:
    `defaultPeriodicParam`,
    `periodicPointA_default_inter_Iic_72`,
    `practicalOf_periodicPointA_default_inter_Iic_25`,
    `compl_practicalOf_periodicPointA_default_inter_Iic_72`,
    `not_mem_union_default_18_54_66`,
    `union_default_periodicPoint_ne_univ`.

## Formalization Notes

- In `arXiv:2405.18225v1`, the proof of the continuum cardinality theorem takes distinct subsets
  $I_1, I_2 \subset \mathbb{P}$ and selects an odd prime $p \in I_1 \mathbin{\triangle} I_2$. When
  $I_1 \mathbin{\triangle} I_2 = \{2\}$ (for instance $I_1 = \emptyset$ and $I_2 = \{2\}$), no odd
  prime lies in $I_1 \mathbin{\triangle} I_2$, and at $n = 2$ one has
  $S_{S(2) \cap A_1} = 1 = 2 - 1$, which enters Case $1.1^\circ$ rather than Case $2.2^\circ$, so
  `periodicPointA ∅ = periodicPointA {2}` (`periodicPointA_empty_eq_singleton_two`).
  Restricting the parameter family to subsets of the odd primes `{p : ℕ+ | p.Prime ∧ 3 ≤ p}` makes
  `periodicPointA` injective (`periodicPointA_injOn_odd_primes`) and establishes the stated
  continuum cardinality (`cardinal_two_periodic_points_practicalOf`) without change to the
  theorem statement.
-/

@[expose] public section

namespace Papers.arxiv_2405_18225

/-! ### Proper-Divisor Characterization of $A$-Practicality -/

section ProperDivisorCharacterization

private lemma divisorsSet_inter_of_mem {A : Set ℕ+} {n : ℕ+} (hn : n ∈ A) :
    divisorsSet n ∩ A = (properDivisorsSet n ∩ A) ∪ {n} := by
  rw [divisorsSet_eq_properDivisorsSet_union_singleton, Set.union_inter_distrib_right,
    Set.singleton_inter_of_mem hn]

private lemma divisorsSet_inter_of_notMem {A : Set ℕ+} {n : ℕ+} (hn : n ∉ A) :
    divisorsSet n ∩ A = properDivisorsSet n ∩ A := by
  rw [divisorsSet_eq_properDivisorsSet_union_singleton, Set.union_inter_distrib_right,
    Set.singleton_inter_of_notMem hn, Set.union_empty]

/-- If $S(n) \cap A$ is a practical set and its sum is at least $n - 1$, then $n \in \Pr(A)$. -/
theorem mem_practicalOf_of_properDivisors_practical_and_ge {A : Set ℕ+} {n : ℕ+}
    (hp : IsPracticalSet (properDivisorsSet n ∩ A))
    (hge : (((n : ℕ) - 1 : ℕ) : ℕ∞) ≤ setSum (properDivisorsSet n ∩ A)) :
    n ∈ practicalOf A := by
  rw [mem_practicalOf, isAPractical_iff]
  by_cases hn : n ∈ A
  · rw [divisorsSet_inter_of_mem hn, isPracticalSet_union_singleton_iff hp]
    have hn_eq : ((n : ℕ) : ℕ∞) = (((n : ℕ) - 1 : ℕ) : ℕ∞) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel n.pos).symm
    rw [hn_eq]
    gcongr
  · rwa [divisorsSet_inter_of_notMem hn]

/-- If $S(n) \cap A$ is a practical set and its sum is strictly less than $n - 1$, then $n$ belongs
to the symmetric difference $A \mathbin{\triangle} \Pr(A)$. -/
theorem mem_symmDiff_practicalOf_of_properDivisors_practical_and_lt {A : Set ℕ+} {n : ℕ+}
    (hp : IsPracticalSet (properDivisorsSet n ∩ A))
    (hlt : setSum (properDivisorsSet n ∩ A) < (((n : ℕ) - 1 : ℕ) : ℕ∞)) :
    n ∈ symmDiff A (practicalOf A) := by
  rw [Set.mem_symmDiff]
  by_cases hn : n ∈ A
  · left
    refine ⟨hn, fun hmem ↦ ?_⟩
    rw [mem_practicalOf, isAPractical_iff, divisorsSet_inter_of_mem hn,
      isPracticalSet_union_singleton_iff hp] at hmem
    have hne_top : setSum (properDivisorsSet n ∩ A) ≠ ⊤ := ne_top_of_lt hlt
    lift setSum (properDivisorsSet n ∩ A) to ℕ using hne_top with S hS
    have hlt_nat : S < (n : ℕ) - 1 := by exact_mod_cast hlt
    have hle_nat : (n : ℕ) ≤ S + 1 := by exact_mod_cast hmem
    have := n.pos
    omega
  · right
    refine ⟨?_, hn⟩
    rw [mem_practicalOf, isAPractical_iff, divisorsSet_inter_of_notMem hn]
    exact hp

/-- If $S(n) \cap A$ is not a practical set, then $n \notin \Pr(A)$. -/
theorem notMem_practicalOf_of_properDivisors_not_practical {A : Set ℕ+} {n : ℕ+}
    (hnp : ¬ IsPracticalSet (properDivisorsSet n ∩ A)) :
    n ∉ practicalOf A := by
  intro hmem
  rw [mem_practicalOf, isAPractical_iff] at hmem
  have hinter : (divisorsSet n ∩ A) ∩ Set.Iio n = properDivisorsSet n ∩ A := by
    ext d
    simp only [Set.mem_inter_iff, mem_divisorsSet, Set.mem_Iio, mem_properDivisorsSet]
    tauto
  exact hnp (hinter ▸ hmem.inter_Iio n)

private lemma odd_prime_mem_practicalOf_iff (A : Set ℕ+) {p : ℕ+} (hp : p.Prime) (hp3 : 3 ≤ p) :
    p ∈ practicalOf A ↔ p ∉ A := by
  have hp_inter : IsPracticalSet (properDivisorsSet p ∩ A) ∧
      setSum (properDivisorsSet p ∩ A) < (((p : ℕ) - 1 : ℕ) : ℕ∞) := by
    rw [properDivisorsSet_prime hp]
    have hp3_nat : 3 ≤ (p : ℕ) := hp3
    by_cases h1 : (1 : ℕ+) ∈ A
    · rw [Set.singleton_inter_of_mem h1]
      refine ⟨isPracticalSet_singleton_iff.mpr rfl, ?_⟩
      rw [setSum_singleton, PNat.one_coe]
      exact_mod_cast (show 1 < (p : ℕ) - 1 by omega)
    · rw [Set.singleton_inter_of_notMem h1]
      refine ⟨isPracticalSet_empty, ?_⟩
      rw [setSum_empty]
      exact_mod_cast (show 0 < (p : ℕ) - 1 by omega)
  have hsd := mem_symmDiff_practicalOf_of_properDivisors_practical_and_lt hp_inter.1 hp_inter.2
  rw [Set.mem_symmDiff] at hsd
  tauto

end ProperDivisorCharacterization

/-! ### Period-$2$ Rigidity of Periodic Orbits of $\mathcal{PR}$ -/

section PeriodicOrbits

private lemma not_isFixedPt_practicalOf (A : Set ℕ+) : ¬ Function.IsFixedPt practicalOf A := by
  intro hfix
  have h3_iff := odd_prime_mem_practicalOf_iff A PNat.prime_three le_rfl
  rw [hfix.eq] at h3_iff
  exact iff_not_self h3_iff

private lemma even_of_isPeriodicPt_practicalOf {D : ℕ} {A : Set ℕ+}
    (hper : Function.IsPeriodicPt practicalOf D A) : Even D := by
  have hparity : ∀ i : ℕ, ((3 : ℕ+) ∈ practicalOf^[i] A) ↔ (Even i ↔ (3 : ℕ+) ∈ A) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', odd_prime_mem_practicalOf_iff _ PNat.prime_three le_rfl,
        ih, Nat.even_add_one]
      tauto
  have hD_iff := hparity D
  rw [hper.eq] at hD_iff
  tauto

private lemma iterate_add_period {D : ℕ} {A : Set ℕ+}
    (hper : Function.IsPeriodicPt practicalOf D A) (i k : ℕ) :
    practicalOf^[i + k * D] A = practicalOf^[i] A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc, Function.iterate_add_apply, hper.eq, ih]

private lemma iter_two_of_isPeriodicPt_practicalOf {d : ℕ} (hd : 1 ≤ d) {A : Set ℕ+}
    (hper : Function.IsPeriodicPt practicalOf (2 * d) A) :
    practicalOf (practicalOf A) = A := by
  set D := 2 * d
  let C : ℕ → Set ℕ+ := fun i ↦ practicalOf^[i] A
  have hC_step : ∀ i : ℕ, C (i + 1) = practicalOf (C i) :=
    fun i ↦ Function.iterate_succ_apply' practicalOf i A
  have hC_per : ∀ i k : ℕ, C (i + k * D) = C i :=
    fun i k ↦ iterate_add_period hper i k
  have hmain : ∀ m : ℕ, ∀ n : ℕ+, (n : ℕ) = m → ∀ i : ℕ, n ∈ C (i + 2) ↔ n ∈ C i := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro n hnm i
      have hprop_two : ∀ j : ℕ, properDivisorsSet n ∩ C (j + 2) = properDivisorsSet n ∩ C j := by
        intro j
        ext k
        simp only [Set.mem_inter_iff, mem_properDivisorsSet]
        refine and_congr_right fun ⟨_, hkn⟩ ↦ ?_
        have hkn_nat : (k : ℕ) < m := hnm ▸ hkn
        exact ih (k : ℕ) hkn_nat k rfl j
      have hprop_mul : ∀ j t : ℕ,
          properDivisorsSet n ∩ C (j + 2 * t) = properDivisorsSet n ∩ C j := by
        intro j t
        induction t with
        | zero => simp
        | succ t iht =>
          rw [Nat.mul_succ, ← add_assoc, hprop_two (j + 2 * t), iht]
      by_cases hAll : ∀ j : ℕ, IsPracticalSet (properDivisorsSet n ∩ C j) ∧
          setSum (properDivisorsSet n ∩ C j) < (((n : ℕ) - 1 : ℕ) : ℕ∞)
      · have hflip : ∀ j : ℕ, n ∈ C (j + 1) ↔ n ∉ C j := by
          intro j
          have hsd := mem_symmDiff_practicalOf_of_properDivisors_practical_and_lt
            (hAll j).1 (hAll j).2
          rw [← hC_step j, Set.mem_symmDiff] at hsd
          tauto
        rw [show i + 2 = (i + 1) + 1 by omega, hflip (i + 1), hflip i, not_not]
      · push Not at hAll
        rcases hAll with ⟨j₀, hj₀⟩
        have hodd : ∀ t : ℕ, n ∈ C (j₀ + 2 * t + 1) ↔ n ∈ C (j₀ + 1) := by
          intro t
          rw [hC_step (j₀ + 2 * t), hC_step j₀]
          by_cases hp : IsPracticalSet (properDivisorsSet n ∩ C j₀)
          · have hge₀ : (((n : ℕ) - 1 : ℕ) : ℕ∞) ≤ setSum (properDivisorsSet n ∩ C j₀) :=
              hj₀ hp
            have hp_t : IsPracticalSet (properDivisorsSet n ∩ C (j₀ + 2 * t)) := by
              rwa [hprop_mul]
            have hge_t :
                (((n : ℕ) - 1 : ℕ) : ℕ∞) ≤ setSum (properDivisorsSet n ∩ C (j₀ + 2 * t)) := by
              rwa [hprop_mul]
            exact iff_of_true
              (mem_practicalOf_of_properDivisors_practical_and_ge hp_t hge_t)
              (mem_practicalOf_of_properDivisors_practical_and_ge hp hge₀)
          · have hnp_t : ¬ IsPracticalSet (properDivisorsSet n ∩ C (j₀ + 2 * t)) := by
              rwa [hprop_mul]
            exact iff_of_false
              (notMem_practicalOf_of_properDivisors_not_practical hnp_t)
              (notMem_practicalOf_of_properDivisors_not_practical hp)
        have hdiv_odd : ∀ t : ℕ,
            divisorsSet n ∩ C (j₀ + 2 * t + 1) = divisorsSet n ∩ C (j₀ + 1) := by
          intro t
          have hprop_t := hprop_mul (j₀ + 1) t
          rw [show j₀ + 1 + 2 * t = j₀ + 2 * t + 1 by omega] at hprop_t
          ext k
          rw [divisorsSet_eq_properDivisorsSet_union_singleton]
          simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff]
          rcases eq_or_ne k n with rfl | hne
          · simp [hodd t]
          · simp only [hne, or_false]
            have hk := Set.ext_iff.mp hprop_t k
            simpa only [Set.mem_inter_iff] using hk
        have heven_succ : ∀ t : ℕ, n ∈ C (j₀ + 2 * t + 2) ↔ n ∈ C (j₀ + 2) := by
          intro t
          rw [show j₀ + 2 * t + 2 = (j₀ + 2 * t + 1) + 1 by omega,
            show j₀ + 2 = (j₀ + 1) + 1 by omega,
            hC_step (j₀ + 2 * t + 1), hC_step (j₀ + 1),
            mem_practicalOf, mem_practicalOf, isAPractical_iff, isAPractical_iff, hdiv_odd t]
        have hj₀_two : n ∈ C (j₀ + 2) ↔ n ∈ C j₀ := by
          have hwrap := (heven_succ (d - 1)).symm
          have hd_eq : j₀ + 2 * (d - 1) + 2 = j₀ + 1 * D := by dsimp [D]; omega
          rw [hd_eq, hC_per j₀ 1] at hwrap
          exact hwrap
        have heven : ∀ t : ℕ, n ∈ C (j₀ + 2 * t) ↔ n ∈ C j₀ := by
          intro t
          rcases t with _ | t
          · simp
          · rw [Nat.mul_succ, ← add_assoc, heven_succ t, hj₀_two]
        set q := i + j₀ * D
        have hCq : C q = C i := hC_per i j₀
        have hCq2 : C (q + 2) = C (i + 2) := by
          rw [show q + 2 = (i + 2) + j₀ * D by dsimp [q]; omega, hC_per (i + 2) j₀]
        have hj₀_le_q : j₀ ≤ q := by
          have hD1 : 1 ≤ D := by dsimp [D]; omega
          have : j₀ * 1 ≤ j₀ * D := Nat.mul_le_mul_left j₀ hD1
          dsimp [q]; omega
        rw [← hCq, ← hCq2]
        rcases Nat.even_or_odd' (q - j₀) with ⟨t, ht | ht⟩
        · have hq_eq : q = j₀ + 2 * t := by omega
          have hq2_eq : q + 2 = j₀ + 2 * (t + 1) := by omega
          rw [hq2_eq, hq_eq, heven (t + 1), heven t]
        · have hq_eq : q = j₀ + 2 * t + 1 := by omega
          have hq2_eq : q + 2 = j₀ + 2 * (t + 1) + 1 := by omega
          rw [hq2_eq, hq_eq, hodd (t + 1), hodd t]
  ext n
  simpa [C] using hmain (n : ℕ) n rfl 0

/-- For every positive period `D ≥ 1`, `A` is a `D`-periodic point of `practicalOf` if and only if
`D` is even and `practicalOf (practicalOf A) = A`. -/
theorem isPeriodicPt_practicalOf_iff_even_and_iter_two {D : ℕ} (hD : 1 ≤ D) {A : Set ℕ+} :
    Function.IsPeriodicPt practicalOf D A ↔ Even D ∧ practicalOf (practicalOf A) = A := by
  constructor
  · intro hper
    have heven : Even D := even_of_isPeriodicPt_practicalOf hper
    rcases heven with ⟨d, rfl⟩
    have hd : 1 ≤ d := by omega
    have hper' : Function.IsPeriodicPt practicalOf (2 * d) A := by
      rwa [two_mul]
    exact ⟨⟨d, rfl⟩, iter_two_of_isPeriodicPt_practicalOf hd hper'⟩
  · rintro ⟨⟨d, rfl⟩, h2⟩
    have hper2 : Function.IsPeriodicPt practicalOf 2 A := h2
    rw [← two_mul]
    exact hper2.mul_const d

/-- Any `1`-indexed periodic cycle `A 1, ..., A D` of `practicalOf` of length `D ≥ 1` has even
length `D = 2 * d` (`d ≥ 1`) and alternates between `A 1` at odd indices and `A 2` at even
indices. -/
theorem periodic_cycle_even_and_two_periodic {D : ℕ} (hD : 1 ≤ D) {A : ℕ → Set ℕ+}
    (hwrap : A 1 = practicalOf (A D))
    (hstep : ∀ j ∈ Set.Icc 1 (D - 1), A (j + 1) = practicalOf (A j)) :
    ∃ d : ℕ, 1 ≤ d ∧ D = 2 * d ∧
      ∀ j ∈ Set.Icc 1 d, A (2 * j - 1) = A 1 ∧ A (2 * j) = A 2 := by
  have hiter : ∀ k : ℕ, k ≤ D - 1 → A (k + 1) = practicalOf^[k] (A 1) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [hstep (k + 1) ⟨by omega, by omega⟩, ih (by omega), Function.iterate_succ_apply']
  have hAD : A D = practicalOf^[D - 1] (A 1) := by
    have := hiter (D - 1) le_rfl
    rwa [Nat.sub_add_cancel hD] at this
  have hperD : Function.IsPeriodicPt practicalOf D (A 1) := by
    change practicalOf^[D] (A 1) = A 1
    conv_lhs => rw [← Nat.sub_add_cancel hD, Function.iterate_succ_apply']
    rw [← hAD, ← hwrap]
  rcases (isPeriodicPt_practicalOf_iff_even_and_iter_two hD).mp hperD with ⟨⟨d, hd_eq⟩, h2⟩
  have hD2d : D = 2 * d := by omega
  have hd1 : 1 ≤ d := by omega
  have hper2 : Function.IsPeriodicPt practicalOf 2 (A 1) := h2
  have hA2 : A 2 = practicalOf (A 1) := hstep 1 ⟨le_rfl, by omega⟩
  refine ⟨d, hd1, hD2d, fun j hj ↦ ?_⟩
  rcases hj with ⟨hj1, hjd⟩
  have hodd_idx : A (2 * j - 1) = A 1 := by
    have h1 := hiter (2 * j - 2) (by omega)
    rw [show 2 * j - 2 + 1 = 2 * j - 1 by omega,
      show 2 * j - 2 = 2 * (j - 1) by omega] at h1
    rw [h1, (hper2.mul_const (j - 1)).eq]
  have heven_idx : A (2 * j) = A 2 := by
    have h1 := hiter (2 * j - 1) (by omega)
    rw [show 2 * j - 1 + 1 = 2 * j by omega,
      show 2 * j - 1 = 2 * (j - 1) + 1 by omega] at h1
    rw [h1, Function.iterate_succ_apply', (hper2.mul_const (j - 1)).eq, hA2]
  exact ⟨hodd_idx, heven_idx⟩

/-- Every $2$-periodic set `A` of `practicalOf` has minimal period equal to `2`. -/
theorem minimalPeriod_practicalOf_of_two_periodic {A : Set ℕ+}
    (h : practicalOf (practicalOf A) = A) :
    Function.minimalPeriod practicalOf A = 2 :=
  @Function.minimalPeriod_eq_prime _ _ _ 2 ⟨Nat.prime_two⟩ h (not_isFixedPt_practicalOf A)

end PeriodicOrbits

/-! ### Inductive Construction of $2$-Periodic Pairs -/

section TwoPeriodicConstruction

/-- Single inductive step constructing `(A_n, B_n)` from `(A_{n-1}, B_{n-1})` at index `n : ℕ+` for
a parameter set `I : Set ℕ+`, following the nine-case proper-divisor splitting. -/
noncomputable def periodicStepAB (I : Set ℕ+) (n : ℕ+)
    (AB : Set ℕ+ × Set ℕ+) : Set ℕ+ × Set ℕ+ := by
  classical
  let A := AB.1
  let B := AB.2
  let SA := properDivisorsSet n ∩ A
  let SB := properDivisorsSet n ∩ B
  let bnd : ℕ∞ := (((n : ℕ) - 1 : ℕ) : ℕ∞)
  exact
    if IsPracticalSet SA then
      if bnd ≤ setSum SA then
        if IsPracticalSet SB then
          if bnd ≤ setSum SB then (A ∪ {n}, B ∪ {n})
          else (A, B ∪ {n})
        else (A, B ∪ {n})
      else
        if IsPracticalSet SB then
          if bnd ≤ setSum SB then (A ∪ {n}, B)
          else if n ∈ I then (A, B ∪ {n}) else (A ∪ {n}, B)
        else (A, B ∪ {n})
    else
      if IsPracticalSet SB then
        if bnd ≤ setSum SB then (A ∪ {n}, B)
        else (A ∪ {n}, B)
      else (A, B)

/-- The nondecreasing sequence `(A_n, B_n)_{n ∈ ℕ+}` of finite subsets of `ℕ+` parameterized by
`I : Set ℕ+`, starting from `A_1 = B_1 = {1}`. -/
noncomputable def periodicSeqAB (I : Set ℕ+) (n : ℕ+) : Set ℕ+ × Set ℕ+ :=
  Nat.rec ({1}, {1}) (fun k acc ↦ periodicStepAB I (Nat.succPNat (k + 1)) acc) n.natPred

theorem periodicSeqAB_def (I : Set ℕ+) (n : ℕ+) :
    periodicSeqAB I n =
      Nat.rec ({1}, {1}) (fun k acc ↦ periodicStepAB I (Nat.succPNat (k + 1)) acc)
        n.natPred := rfl

@[simp]
theorem periodicSeqAB_one (I : Set ℕ+) :
    periodicSeqAB I 1 = ({1}, {1}) := rfl

/-- Recurrence relation for `periodicSeqAB` at `n + 1`. -/
theorem periodicSeqAB_succ (I : Set ℕ+) (n : ℕ+) :
    periodicSeqAB I (n + 1) = periodicStepAB I (n + 1) (periodicSeqAB I n) := by
  have hk : (n + 1).natPred = n.natPred + 1 := by
    change (n : ℕ) = (n : ℕ) - 1 + 1
    have := n.pos
    omega
  have hn_eq : Nat.succPNat (n.natPred + 1) = n + 1 := by
    apply PNat.eq
    rw [Nat.succPNat_coe, PNat.add_coe, PNat.one_coe]
    change (n : ℕ) - 1 + 1 + 1 = (n : ℕ) + 1
    have := n.pos
    omega
  rw [periodicSeqAB_def, hk]
  dsimp only
  rw [hn_eq, ← periodicSeqAB_def]

/-- The union `A = ⋃ n, A_n` of the first components of `periodicSeqAB I`. -/
noncomputable def periodicPointA (I : Set ℕ+) : Set ℕ+ :=
  ⋃ n : ℕ+, (periodicSeqAB I n).1

theorem periodicPointA_def (I : Set ℕ+) :
    periodicPointA I = ⋃ n : ℕ+, (periodicSeqAB I n).1 := rfl

/-- The union `B = ⋃ n, B_n` of the second components of `periodicSeqAB I`. -/
noncomputable def periodicPointB (I : Set ℕ+) : Set ℕ+ :=
  ⋃ n : ℕ+, (periodicSeqAB I n).2

theorem periodicPointB_def (I : Set ℕ+) :
    periodicPointB I = ⋃ n : ℕ+, (periodicSeqAB I n).2 := rfl

private lemma periodicStepAB_sub_and_step (I : Set ℕ+) (n : ℕ+) (AB : Set ℕ+ × Set ℕ+) :
    (AB.1 ⊆ (periodicStepAB I n AB).1 ∧ (periodicStepAB I n AB).1 ⊆ AB.1 ∪ {n}) ∧
      (AB.2 ⊆ (periodicStepAB I n AB).2 ∧ (periodicStepAB I n AB).2 ⊆ AB.2 ∪ {n}) := by
  classical
  unfold periodicStepAB
  dsimp only
  split_ifs <;>
    exact ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩⟩

private lemma step_cases_for_set {Y : Set ℕ+} {n : ℕ+} (hnY : n ∉ Y) :
    n ∈ Y ∪ {n} ∧
      (IsPracticalSet (properDivisorsSet n ∩ Y) →
        (((n : ℕ) - 1 : ℕ) : ℕ∞) ≤ setSum (properDivisorsSet n ∩ Y) →
        n ∈ practicalOf Y ∧ n ∈ practicalOf (Y ∪ {n})) ∧
      (IsPracticalSet (properDivisorsSet n ∩ Y) →
        ¬ ((((n : ℕ) - 1 : ℕ) : ℕ∞) ≤ setSum (properDivisorsSet n ∩ Y)) →
        n ∈ practicalOf Y ∧ n ∉ practicalOf (Y ∪ {n})) ∧
      (¬ IsPracticalSet (properDivisorsSet n ∩ Y) →
        n ∉ practicalOf Y ∧ n ∉ practicalOf (Y ∪ {n})) := by
  have hdiv : properDivisorsSet n ∩ (Y ∪ {n}) = properDivisorsSet n ∩ Y := by
    rw [Set.inter_union_distrib_left]
    have hempty : properDivisorsSet n ∩ {n} = ∅ :=
      Set.inter_singleton_eq_empty.mpr (notMem_properDivisorsSet_self n)
    rw [hempty, Set.union_empty]
  have hmem_u : n ∈ Y ∪ {n} := Set.mem_union_right Y rfl
  refine ⟨hmem_u, fun hp hge ↦ ?_, fun hp hnge ↦ ?_, fun hnp ↦ ?_⟩
  · exact ⟨mem_practicalOf_of_properDivisors_practical_and_ge hp hge,
      mem_practicalOf_of_properDivisors_practical_and_ge (hdiv.symm ▸ hp) (hdiv.symm ▸ hge)⟩
  · have hlt := not_le.mp hnge
    have hsd1 := mem_symmDiff_practicalOf_of_properDivisors_practical_and_lt hp hlt
    have hsd2 := mem_symmDiff_practicalOf_of_properDivisors_practical_and_lt
      (hdiv.symm ▸ hp) (hdiv.symm ▸ hlt)
    rw [Set.mem_symmDiff] at hsd1 hsd2
    tauto
  · exact ⟨notMem_practicalOf_of_properDivisors_not_practical hnp,
      notMem_practicalOf_of_properDivisors_not_practical (hdiv.symm ▸ hnp)⟩

private lemma periodicStepAB_eq_three (I : Set ℕ+) (n : ℕ+) (AB : Set ℕ+ × Set ℕ+)
    (hnA : n ∉ AB.1) (hnB : n ∉ AB.2) :
    (n ∈ (periodicStepAB I n AB).2 ↔ n ∈ practicalOf (periodicStepAB I n AB).1) ∧
      (n ∈ (periodicStepAB I n AB).1 ↔ n ∈ practicalOf (periodicStepAB I n AB).2) := by
  rcases step_cases_for_set hnA with ⟨huA, hA1, hA2, hA3⟩
  rcases step_cases_for_set hnB with ⟨huB, hB1, hB2, hB3⟩
  unfold periodicStepAB
  dsimp only
  split_ifs with hpA hgeA hpB hgeB hpB2 hgeB2 hnI hpB3 hgeB3
  · exact ⟨iff_of_true huB (hA1 hpA hgeA).2, iff_of_true huA (hB1 hpB hgeB).2⟩
  · exact ⟨iff_of_true huB (hA1 hpA hgeA).1, iff_of_false hnA (hB2 hpB hgeB).2⟩
  · exact ⟨iff_of_true huB (hA1 hpA hgeA).1, iff_of_false hnA (hB3 hpB).2⟩
  · exact ⟨iff_of_false hnB (hA2 hpA hgeA).2, iff_of_true huA (hB1 hpB2 hgeB2).1⟩
  · exact ⟨iff_of_true huB (hA2 hpA hgeA).1, iff_of_false hnA (hB2 hpB2 hgeB2).2⟩
  · exact ⟨iff_of_false hnB (hA2 hpA hgeA).2, iff_of_true huA (hB2 hpB2 hgeB2).1⟩
  · exact ⟨iff_of_true huB (hA2 hpA hgeA).1, iff_of_false hnA (hB3 hpB2).2⟩
  · exact ⟨iff_of_false hnB (hA3 hpA).2, iff_of_true huA (hB1 hpB3 hgeB3).1⟩
  · exact ⟨iff_of_false hnB (hA3 hpA).2, iff_of_true huA (hB2 hpB3 hgeB3).1⟩
  · exact ⟨iff_of_false hnB (hA3 hpA).1, iff_of_false hnA (hB3 hpB3).1⟩

private lemma periodicSeqAB_bounds_and_one (I : Set ℕ+) (n : ℕ+) :
    (1 : ℕ+) ∈ (periodicSeqAB I n).1 ∧ (periodicSeqAB I n).1 ⊆ Set.Iic n ∧
      (1 : ℕ+) ∈ (periodicSeqAB I n).2 ∧ (periodicSeqAB I n).2 ⊆ Set.Iic n := by
  induction n using PNat.recOn with
  | one =>
    simp
  | succ k ih =>
    rcases ih with ⟨h1A, hA_le, h1B, hB_le⟩
    rw [periodicSeqAB_succ]
    rcases periodicStepAB_sub_and_step I (k + 1) (periodicSeqAB I k) with
      ⟨⟨hA_sub, hA_sup⟩, ⟨hB_sub, hB_sup⟩⟩
    have hk_le : Set.Iic k ⊆ Set.Iic (k + 1) :=
      fun _ hx ↦ le_trans hx (PNat.lt_add_right k 1).le
    refine ⟨hA_sub h1A, hA_sup.trans (Set.union_subset (hA_le.trans hk_le) (by simp)),
      hB_sub h1B, hB_sup.trans (Set.union_subset (hB_le.trans hk_le) (by simp))⟩

private lemma periodicSeqAB_inter_Iic_of_le (I : Set ℕ+) {m n : ℕ+} (hmn : m ≤ n) :
    (periodicSeqAB I n).1 ∩ Set.Iic m = (periodicSeqAB I m).1 ∧
      (periodicSeqAB I n).2 ∩ Set.Iic m = (periodicSeqAB I m).2 := by
  induction n using PNat.recOn with
  | one =>
    obtain rfl : m = 1 := le_antisymm hmn one_le
    simp
  | succ k ih =>
    rcases lt_or_eq_of_le hmn with hlt | rfl
    · have hmk : m ≤ k := PNat.lt_add_one_iff.mp hlt
      rcases ih hmk with ⟨ihA, ihB⟩
      rw [periodicSeqAB_succ]
      rcases periodicStepAB_sub_and_step I (k + 1) (periodicSeqAB I k) with
        ⟨⟨hA_sub, hA_sup⟩, ⟨hB_sub, hB_sup⟩⟩
      have hnot_le : k + 1 ∉ Set.Iic m := by
        simp only [Set.mem_Iic, not_le]
        exact lt_of_le_of_lt hmk (PNat.lt_add_right k 1)
      constructor
      · refine Set.Subset.antisymm ?_ ?_
        · intro x ⟨hx1, hxm⟩
          rcases hA_sup hx1 with hxk | rfl
          · exact ihA ▸ ⟨hxk, hxm⟩
          · exact absurd hxm hnot_le
        · rw [← ihA]
          exact fun x ⟨hxk, hxm⟩ ↦ ⟨hA_sub hxk, hxm⟩
      · refine Set.Subset.antisymm ?_ ?_
        · intro x ⟨hx2, hxm⟩
          rcases hB_sup hx2 with hxk | rfl
          · exact ihB ▸ ⟨hxk, hxm⟩
          · exact absurd hxm hnot_le
        · rw [← ihB]
          exact fun x ⟨hxk, hxm⟩ ↦ ⟨hB_sub hxk, hxm⟩
    · rcases periodicSeqAB_bounds_and_one I (k + 1) with ⟨_, hA_le, _, hB_le⟩
      exact ⟨Set.inter_eq_left.mpr hA_le, Set.inter_eq_left.mpr hB_le⟩

private lemma periodicPoint_inter_Iic (I : Set ℕ+) (m : ℕ+) :
    periodicPointA I ∩ Set.Iic m = (periodicSeqAB I m).1 ∧
      periodicPointB I ∩ Set.Iic m = (periodicSeqAB I m).2 := by
  rcases periodicSeqAB_bounds_and_one I m with ⟨_, hAm_le, _, hBm_le⟩
  constructor
  · ext x
    simp only [periodicPointA_def, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Iic]
    refine ⟨?_, fun hx ↦ ⟨⟨m, hx⟩, hAm_le hx⟩⟩
    rintro ⟨⟨n, hxn⟩, hxm⟩
    rcases le_total n m with hnm | hmn
    · have heq := (periodicSeqAB_inter_Iic_of_le I hnm).1
      rw [← heq] at hxn
      exact hxn.1
    · have heq := (periodicSeqAB_inter_Iic_of_le I hmn).1
      rw [← heq]
      exact ⟨hxn, hxm⟩
  · ext x
    simp only [periodicPointB_def, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Iic]
    refine ⟨?_, fun hx ↦ ⟨⟨m, hx⟩, hBm_le hx⟩⟩
    rintro ⟨⟨n, hxn⟩, hxm⟩
    rcases le_total n m with hnm | hmn
    · have heq := (periodicSeqAB_inter_Iic_of_le I hnm).2
      rw [← heq] at hxn
      exact hxn.1
    · have heq := (periodicSeqAB_inter_Iic_of_le I hmn).2
      rw [← heq]
      exact ⟨hxn, hxm⟩

private lemma mem_practicalOf_congr_Iic {X Y : Set ℕ+} {m : ℕ+}
    (h : X ∩ Set.Iic m = Y ∩ Set.Iic m) :
    m ∈ practicalOf X ↔ m ∈ practicalOf Y := by
  have hdiv : divisorsSet m ∩ X = divisorsSet m ∩ Y := by
    have hsub := divisorsSet_subset_Iic m
    calc divisorsSet m ∩ X
      _ = divisorsSet m ∩ (X ∩ Set.Iic m) := by
        ext d; simp only [Set.mem_inter_iff]
        exact ⟨fun ⟨hd, hx⟩ ↦ ⟨hd, hx, hsub hd⟩, fun ⟨hd, hx, _⟩ ↦ ⟨hd, hx⟩⟩
      _ = divisorsSet m ∩ (Y ∩ Set.Iic m) := by rw [h]
      _ = divisorsSet m ∩ Y := by
        ext d; simp only [Set.mem_inter_iff]
        exact ⟨fun ⟨hd, hy, _⟩ ↦ ⟨hd, hy⟩, fun ⟨hd, hy⟩ ↦ ⟨hd, hy, hsub hd⟩⟩
  rw [mem_practicalOf, mem_practicalOf, isAPractical_iff, isAPractical_iff, hdiv]

/-- For every parameter set `I : Set ℕ+`, the set of `(periodicPointA I)`-practical numbers equals
`periodicPointB I`. -/
theorem practicalOf_periodicPointA_eq_periodicPointB (I : Set ℕ+) :
    practicalOf (periodicPointA I) = periodicPointB I := by
  ext m
  rcases periodicPoint_inter_Iic I m with ⟨hA_iic, hB_iic⟩
  have hm_pr : m ∈ practicalOf (periodicPointA I) ↔ m ∈ practicalOf (periodicSeqAB I m).1 :=
    mem_practicalOf_congr_Iic (by rw [hA_iic, Set.inter_eq_left.mpr
      (periodicSeqAB_bounds_and_one I m).2.1])
  have hm_B : m ∈ periodicPointB I ↔ m ∈ (periodicSeqAB I m).2 := by
    have := Set.ext_iff.mp hB_iic m
    simpa only [Set.mem_inter_iff, Set.mem_Iic, le_rfl, and_true] using this
  rw [hm_pr, hm_B]
  induction m using PNat.recOn with
  | one =>
    simp
  | succ k _ =>
    rcases periodicSeqAB_bounds_and_one I k with ⟨_, hAk_le, _, hBk_le⟩
    have hnotA : k + 1 ∉ (periodicSeqAB I k).1 := fun h ↦
      not_le_of_gt (PNat.lt_add_right k 1) (hAk_le h)
    have hnotB : k + 1 ∉ (periodicSeqAB I k).2 := fun h ↦
      not_le_of_gt (PNat.lt_add_right k 1) (hBk_le h)
    rw [periodicSeqAB_succ]
    exact (periodicStepAB_eq_three I (k + 1) (periodicSeqAB I k) hnotA hnotB).1.symm

/-- For every parameter set `I : Set ℕ+`, the set of `(periodicPointB I)`-practical numbers equals
`periodicPointA I`. -/
theorem practicalOf_periodicPointB_eq_periodicPointA (I : Set ℕ+) :
    practicalOf (periodicPointB I) = periodicPointA I := by
  ext m
  rcases periodicPoint_inter_Iic I m with ⟨hA_iic, hB_iic⟩
  have hm_pr : m ∈ practicalOf (periodicPointB I) ↔ m ∈ practicalOf (periodicSeqAB I m).2 :=
    mem_practicalOf_congr_Iic (by rw [hB_iic, Set.inter_eq_left.mpr
      (periodicSeqAB_bounds_and_one I m).2.2.2])
  have hm_A : m ∈ periodicPointA I ↔ m ∈ (periodicSeqAB I m).1 := by
    have := Set.ext_iff.mp hA_iic m
    simpa only [Set.mem_inter_iff, Set.mem_Iic, le_rfl, and_true] using this
  rw [hm_pr, hm_A]
  induction m using PNat.recOn with
  | one =>
    simp
  | succ k _ =>
    rcases periodicSeqAB_bounds_and_one I k with ⟨_, hAk_le, _, hBk_le⟩
    have hnotA : k + 1 ∉ (periodicSeqAB I k).1 := fun h ↦
      not_le_of_gt (PNat.lt_add_right k 1) (hAk_le h)
    have hnotB : k + 1 ∉ (periodicSeqAB I k).2 := fun h ↦
      not_le_of_gt (PNat.lt_add_right k 1) (hBk_le h)
    rw [periodicSeqAB_succ]
    exact (periodicStepAB_eq_three I (k + 1) (periodicSeqAB I k) hnotA hnotB).2.symm

/-- For every parameter set `I : Set ℕ+`, `periodicPointA I` is a $2$-periodic point of
`practicalOf`. -/
theorem practicalOf_practicalOf_periodicPointA (I : Set ℕ+) :
    practicalOf (practicalOf (periodicPointA I)) = periodicPointA I := by
  rw [practicalOf_periodicPointA_eq_periodicPointB, practicalOf_periodicPointB_eq_periodicPointA]

/-- There exists a subset `A : Set ℕ+` satisfying `practicalOf (practicalOf A) = A`. -/
theorem exists_two_periodic_point_practicalOf :
    ∃ A : Set ℕ+, practicalOf (practicalOf A) = A :=
  ⟨periodicPointA ∅, practicalOf_practicalOf_periodicPointA ∅⟩

end TwoPeriodicConstruction

/-! ### Continuum Cardinality of $2$-Periodic Points -/

section ContinuumPeriodicPoints

/-- For every parameter set `I : Set ℕ+` and every odd prime `p ≥ 3`, `p ∈ periodicPointA I` holds
if and only if `p ∉ I`. -/
theorem odd_prime_mem_periodicPointA_iff (I : Set ℕ+) {p : ℕ+} (hp : p.Prime) (hp3 : 3 ≤ p) :
    p ∈ periodicPointA I ↔ p ∉ I := by
  have hp3_nat : 3 ≤ (p : ℕ) := hp3
  let k : ℕ+ := Nat.succPNat ((p : ℕ) - 2)
  have hpk : p = k + 1 := PNat.eq (by
    rw [PNat.add_coe, PNat.one_coe, Nat.succPNat_coe]
    omega)
  have hp_mem_iff : p ∈ periodicPointA I ↔ p ∈ (periodicSeqAB I p).1 := by
    have := Set.ext_iff.mp (periodicPoint_inter_Iic I p).1 p
    simpa only [Set.mem_inter_iff, Set.mem_Iic, le_rfl, and_true] using this
  rw [hp_mem_iff, hpk, periodicSeqAB_succ, ← hpk]
  rcases periodicSeqAB_bounds_and_one I k with ⟨h1A, hAk_le, h1B, _⟩
  have hnotA : p ∉ (periodicSeqAB I k).1 := fun h ↦ by
    have hle : (p : ℕ) ≤ (k : ℕ) := hAk_le h
    rw [Nat.succPNat_coe] at hle
    omega
  have hSA : properDivisorsSet p ∩ (periodicSeqAB I k).1 = {1} := by
    rw [properDivisorsSet_prime hp, Set.singleton_inter_of_mem h1A]
  have hSB : properDivisorsSet p ∩ (periodicSeqAB I k).2 = {1} := by
    rw [properDivisorsSet_prime hp, Set.singleton_inter_of_mem h1B]
  have hp_SA : IsPracticalSet (properDivisorsSet p ∩ (periodicSeqAB I k).1) := by
    rw [hSA]; exact isPracticalSet_singleton_iff.mpr rfl
  have hp_SB : IsPracticalSet (properDivisorsSet p ∩ (periodicSeqAB I k).2) := by
    rw [hSB]; exact isPracticalSet_singleton_iff.mpr rfl
  have hnot_geA :
      ¬ ((((p : ℕ) - 1 : ℕ) : ℕ∞) ≤ setSum (properDivisorsSet p ∩ (periodicSeqAB I k).1)) := by
    rw [hSA, setSum_singleton, PNat.one_coe]
    exact_mod_cast (show ¬ ((p : ℕ) - 1 ≤ 1) by omega)
  have hnot_geB :
      ¬ ((((p : ℕ) - 1 : ℕ) : ℕ∞) ≤ setSum (properDivisorsSet p ∩ (periodicSeqAB I k).2)) := by
    rw [hSB, setSum_singleton, PNat.one_coe]
    exact_mod_cast (show ¬ ((p : ℕ) - 1 ≤ 1) by omega)
  set res := periodicStepAB I p (periodicSeqAB I k) with hres
  unfold periodicStepAB at hres
  dsimp only at hres
  split_ifs at hres
  · rw [hres]
    simp [hnotA, ‹p ∈ I›]
  · rw [hres]
    simp [‹p ∉ I›]

/-- At `n = 2`, the recurrence enters Case $1.1^\circ$, so `periodicPointA ∅` and
`periodicPointA {2}` coincide. -/
theorem periodicPointA_empty_eq_singleton_two :
    periodicPointA ∅ = periodicPointA {2} := by
  have hseq : ∀ n : ℕ+, periodicSeqAB ∅ n = periodicSeqAB {2} n := by
    intro n
    induction n using PNat.recOn with
    | one => rfl
    | succ k ih =>
      rw [periodicSeqAB_succ, periodicSeqAB_succ, ih]
      by_cases hk1 : k = 1
      · subst hk1
        have h2 : ((1 : ℕ+) + 1) = 2 := rfl
        rw [h2, periodicSeqAB_one]
        have hS2 : properDivisorsSet 2 ∩ ({1} : Set ℕ+) = {1} := by
          rw [properDivisorsSet_prime PNat.prime_two, Set.inter_self]
        have hp2 : IsPracticalSet (properDivisorsSet 2 ∩ ({1} : Set ℕ+)) := by
          rw [hS2]; exact isPracticalSet_singleton_iff.mpr rfl
        have hge2 :
            ((((2 : ℕ+) : ℕ) - 1 : ℕ) : ℕ∞) ≤ setSum (properDivisorsSet 2 ∩ ({1} : Set ℕ+)) := by
          rw [hS2]; simp
        unfold periodicStepAB
        dsimp only
        split_ifs
        rfl
      · have hne2 : k + 1 ≠ 2 := fun h ↦ hk1 (PNat.eq (by
          rw [PNat.one_coe]
          have := congrArg PNat.val h
          rw [PNat.add_coe, PNat.one_coe, PNat.val_ofNat] at this
          omega))
        have hnot0 : k + 1 ∉ (∅ : Set ℕ+) := Set.notMem_empty _
        have hnot2 : k + 1 ∉ ({2} : Set ℕ+) := Set.notMem_singleton_iff.mpr hne2
        unfold periodicStepAB
        dsimp only
        split_ifs <;> rfl
  simp only [periodicPointA_def, hseq]

/-- `periodicPointA` is injective on the family of subsets of odd primes
`{p : ℕ+ | p.Prime ∧ 3 ≤ p}`. -/
theorem periodicPointA_injOn_odd_primes :
    Set.InjOn periodicPointA {I : Set ℕ+ | I ⊆ {p : ℕ+ | p.Prime ∧ 3 ≤ p}} := by
  intro I₁ hI₁ I₂ hI₂ hEq
  ext x
  by_cases hx : x.Prime ∧ 3 ≤ x
  · have h1 := odd_prime_mem_periodicPointA_iff I₁ hx.1 hx.2
    have h2 := odd_prime_mem_periodicPointA_iff I₂ hx.1 hx.2
    rw [hEq] at h1
    tauto
  · exact iff_of_false (fun h ↦ hx (hI₁ h)) (fun h ↦ hx (hI₂ h))

private lemma infinite_odd_primes_pnat : {p : ℕ+ | p.Prime ∧ 3 ≤ p}.Infinite := by
  intro hfin
  let M : ℕ := (hfin.toFinset.sup PNat.val) + 3
  rcases Nat.exists_infinite_primes M with ⟨p, hpM, hp_prime⟩
  let p' : ℕ+ := ⟨p, hp_prime.pos⟩
  have hp'_mem : p' ∈ {q : ℕ+ | q.Prime ∧ 3 ≤ q} :=
    ⟨hp_prime, show 3 ≤ p by dsimp [M] at hpM; omega⟩
  have hp_le : p ≤ hfin.toFinset.sup PNat.val :=
    Finset.le_sup (f := PNat.val) (hfin.mem_toFinset.mpr hp'_mem)
  dsimp [M] at hpM
  omega

/-- The set of $2$-periodic points of `practicalOf` on `Set ℕ+` has cardinality equal to
`Cardinal.continuum`. -/
theorem cardinal_two_periodic_points_practicalOf :
    Cardinal.mk {A : Set ℕ+ | practicalOf (practicalOf A) = A} = Cardinal.continuum := by
  have hcard_pnat : Cardinal.mk ℕ+ = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 ℕ+
  have hcard_set_pnat : Cardinal.mk (Set ℕ+) = Cardinal.continuum := by
    rw [Cardinal.mk_set, hcard_pnat, Cardinal.two_power_aleph0]
  have hle : Cardinal.mk {A : Set ℕ+ | practicalOf (practicalOf A) = A} ≤ Cardinal.continuum :=
    hcard_set_pnat ▸ Cardinal.mk_set_le _
  set OddPrimes : Set ℕ+ := {p : ℕ+ | p.Prime ∧ 3 ≤ p}
  have hinf_sub : Infinite OddPrimes := infinite_odd_primes_pnat.to_subtype
  have hcard_odd : Cardinal.mk OddPrimes = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 OddPrimes
  have hcard_set_odd : Cardinal.mk (Set OddPrimes) = Cardinal.continuum := by
    rw [Cardinal.mk_set, hcard_odd, Cardinal.two_power_aleph0]
  let f : Set OddPrimes → {A : Set ℕ+ | practicalOf (practicalOf A) = A} :=
    fun J ↦ ⟨periodicPointA (Subtype.val '' J), practicalOf_practicalOf_periodicPointA _⟩
  have hf_inj : Function.Injective f := by
    intro J₁ J₂ hJ
    have hA_eq : periodicPointA (Subtype.val '' J₁) = periodicPointA (Subtype.val '' J₂) :=
      congrArg Subtype.val hJ
    have himg_eq : (Subtype.val '' J₁ : Set ℕ+) = Subtype.val '' J₂ :=
      periodicPointA_injOn_odd_primes (Subtype.coe_image_subset OddPrimes J₁)
        (Subtype.coe_image_subset OddPrimes J₂) hA_eq
    exact Set.image_injective.mpr Subtype.val_injective himg_eq
  have hge : Cardinal.continuum ≤ Cardinal.mk {A : Set ℕ+ | practicalOf (practicalOf A) = A} :=
    hcard_set_odd ▸ Cardinal.mk_le_of_injective hf_inj
  exact le_antisymm hle hge

end ContinuumPeriodicPoints

/-! ### Explicit Prefix Computation for $I = \mathbb{N}^+ \setminus \{1\}$ -/

section DefaultPairExample

/-- The default parameter set $I = \mathbb{N}^+ \setminus \{1\}$ for constructing the canonical
$2$-periodic pair. -/
def defaultPeriodicParam : Set ℕ+ := Set.univ \ {1}

theorem defaultPeriodicParam_def : defaultPeriodicParam = Set.univ \ {1} := rfl

@[simp, grind =]
theorem mem_defaultPeriodicParam {n : ℕ+} : n ∈ defaultPeriodicParam ↔ n ≠ 1 := by
  simp [defaultPeriodicParam]

private def toPNatSet (L : List ℕ) : Set ℕ+ := {x : ℕ+ | (x : ℕ) ∈ L}

private def isPracticalSortedAux : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, acc => decide (x ≤ acc + 1) && isPracticalSortedAux xs (acc + x)

private lemma isPracticalSortedAux_append_singleton (init : List ℕ) (x acc : ℕ) :
    isPracticalSortedAux (init ++ [x]) acc =
      (isPracticalSortedAux init acc && decide (x ≤ acc + init.sum + 1)) := by
  induction init generalizing acc with
  | nil => simp [isPracticalSortedAux]
  | cons y ys ih =>
    simp only [List.cons_append, isPracticalSortedAux, ih, List.sum_cons, Bool.and_assoc]
    congr 2
    exact decide_eq_decide.mpr (by omega)

private lemma setSum_toPNatSet {L : List ℕ} (hpos : ∀ m ∈ L, 1 ≤ m)
    (hsorted : L.Pairwise (· < ·)) :
    setSum (toPNatSet L) = ((L.sum : ℕ) : ℕ∞) := by
  induction L with
  | nil =>
    have hempty : toPNatSet [] = ∅ := by ext x; simp [toPNatSet]
    simp [hempty]
  | cons a T ih =>
    rw [List.pairwise_cons] at hsorted
    have ha_pos : 0 < a := hpos a List.mem_cons_self
    let a' : ℕ+ := ⟨a, ha_pos⟩
    have ha_notMem : a' ∉ toPNatSet T := fun hmem ↦
      lt_irrefl a (hsorted.1 a hmem)
    have hins : toPNatSet (a :: T) = insert a' (toPNatSet T) := by
      ext x
      simp only [toPNatSet, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff, ← PNat.coe_inj]
      rfl
    rw [hins, setSum_insert_of_notMem ha_notMem,
      ih (fun m hm ↦ hpos m (List.mem_cons_of_mem a hm)) hsorted.2, List.sum_cons, Nat.cast_add]
    rfl

private lemma isPracticalSortedAux_zero_eq_true_iff {L : List ℕ} (hpos : ∀ m ∈ L, 1 ≤ m)
    (hsorted : L.Pairwise (· < ·)) :
    isPracticalSortedAux L 0 = true ↔ IsPracticalSet (toPNatSet L) := by
  induction L using List.reverseRecOn with
  | nil =>
    have hempty : toPNatSet [] = ∅ := by ext x; simp [toPNatSet]
    simp [isPracticalSortedAux, hempty]
  | append_singleton init x ih =>
    rw [List.pairwise_append] at hsorted
    rcases hsorted with ⟨hinit_sort, _, hlt_x⟩
    have hinit_pos : ∀ m ∈ init, 1 ≤ m :=
      fun m hm ↦ hpos m (List.mem_append_left [x] hm)
    have hx_pos : 0 < x := hpos x (List.mem_append_right init (List.mem_singleton_self x))
    let x' : ℕ+ := ⟨x, hx_pos⟩
    have hunion : toPNatSet (init ++ [x]) = toPNatSet init ∪ {x'} := by
      ext y
      simp only [toPNatSet, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton,
        Set.mem_union, Set.mem_singleton_iff, ← PNat.coe_inj]
      rfl
    have hinter : toPNatSet (init ++ [x]) ∩ Set.Iio x' = toPNatSet init := by
      ext y
      simp only [toPNatSet, Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_append,
        List.mem_singleton, Set.mem_Iio, ← PNat.coe_lt_coe]
      refine ⟨?_, fun hy ↦ ⟨Or.inl hy, hlt_x (y : ℕ) hy x (List.mem_singleton_self x)⟩⟩
      rintro ⟨hy | heq, hylt⟩
      · exact hy
      · exact absurd heq hylt.ne
    rw [isPracticalSortedAux_append_singleton, zero_add, Bool.and_eq_true,
      ih hinit_pos hinit_sort, decide_eq_true_eq]
    constructor
    · rintro ⟨hp_init, hx_le⟩
      rw [hunion, isPracticalSet_union_singleton_iff hp_init, setSum_toPNatSet hinit_pos hinit_sort]
      exact_mod_cast hx_le
    · intro hp_all
      have hp_init : IsPracticalSet (toPNatSet init) := hinter ▸ hp_all.inter_Iio x'
      refine ⟨hp_init, ?_⟩
      rw [hunion, isPracticalSet_union_singleton_iff hp_init,
        setSum_toPNatSet hinit_pos hinit_sort] at hp_all
      exact_mod_cast hp_all

private def listStepDefault (n : ℕ) : List ℕ × List ℕ → List ℕ × List ℕ
  | (A, B) =>
    let SA := A.filter (fun d ↦ n % d == 0)
    let SB := B.filter (fun d ↦ n % d == 0)
    let pA := isPracticalSortedAux SA 0
    let geA := decide (n - 1 ≤ SA.sum)
    let pB := isPracticalSortedAux SB 0
    let geB := decide (n - 1 ≤ SB.sum)
    if pA then
      if geA then
        if pB then
          if geB then (A ++ [n], B ++ [n]) else (A, B ++ [n])
        else (A, B ++ [n])
      else
        if pB then
          if geB then (A ++ [n], B) else (A, B ++ [n])
        else (A, B ++ [n])
    else
      if pB then (A ++ [n], B) else (A, B)

private def listSeqDefault : ℕ → List ℕ × List ℕ
  | 0 => ([1], [1])
  | k + 1 => listStepDefault (k + 2) (listSeqDefault k)

private def listSeqSteps : ℕ → ℕ → List ℕ × List ℕ → List ℕ × List ℕ
  | _, 0, AB => AB
  | n, s + 1, AB => listSeqSteps (n + 1) s (listStepDefault n AB)

private lemma listSeqSteps_add (n s₁ s₂ : ℕ) (AB : List ℕ × List ℕ) :
    listSeqSteps n (s₁ + s₂) AB = listSeqSteps (n + s₁) s₂ (listSeqSteps n s₁ AB) := by
  induction s₁ generalizing n AB with
  | zero => simp [listSeqSteps]
  | succ s₁ ih =>
    rw [Nat.succ_add, listSeqSteps, ih, listSeqSteps, show n + 1 + s₁ = n + (s₁ + 1) by omega]

private lemma listSeqDefault_eq_steps (k : ℕ) :
    listSeqDefault k = listSeqSteps 2 k ([1], [1]) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [listSeqDefault, ih, listSeqSteps_add 2 k 1, listSeqSteps, listSeqSteps]
    rw [show 2 + k = k + 2 by omega]

private lemma listSeqDefault_wf (k : ℕ) :
    (∀ m ∈ (listSeqDefault k).1, 1 ≤ m ∧ m ≤ k + 1) ∧ (listSeqDefault k).1.Pairwise (· < ·) ∧
      (∀ m ∈ (listSeqDefault k).2, 1 ≤ m ∧ m ≤ k + 1) ∧ (listSeqDefault k).2.Pairwise (· < ·) := by
  induction k with
  | zero => simp [listSeqDefault]
  | succ k ih =>
    rcases ih with ⟨hA_bnd, hA_sort, hB_bnd, hB_sort⟩
    have hA_ext : (∀ m ∈ (listSeqDefault k).1 ++ [k + 2], 1 ≤ m ∧ m ≤ k + 2) ∧
        ((listSeqDefault k).1 ++ [k + 2]).Pairwise (· < ·) := by
      refine ⟨?_, List.pairwise_append.mpr ⟨hA_sort, List.pairwise_singleton _ _, ?_⟩⟩
      · intro m hm
        rcases List.mem_append.mp hm with hmA | hm_eq
        · exact ⟨(hA_bnd m hmA).1, (hA_bnd m hmA).2.trans (by omega)⟩
        · obtain rfl := List.mem_singleton.mp hm_eq
          omega
      · intro a ha b hb
        obtain rfl := List.mem_singleton.mp hb
        exact lt_of_le_of_lt (hA_bnd a ha).2 (by omega)
    have hA_keep : ∀ m ∈ (listSeqDefault k).1, 1 ≤ m ∧ m ≤ k + 2 :=
      fun m hm ↦ ⟨(hA_bnd m hm).1, (hA_bnd m hm).2.trans (by omega)⟩
    have hB_ext : (∀ m ∈ (listSeqDefault k).2 ++ [k + 2], 1 ≤ m ∧ m ≤ k + 2) ∧
        ((listSeqDefault k).2 ++ [k + 2]).Pairwise (· < ·) := by
      refine ⟨?_, List.pairwise_append.mpr ⟨hB_sort, List.pairwise_singleton _ _, ?_⟩⟩
      · intro m hm
        rcases List.mem_append.mp hm with hmB | hm_eq
        · exact ⟨(hB_bnd m hmB).1, (hB_bnd m hmB).2.trans (by omega)⟩
        · obtain rfl := List.mem_singleton.mp hm_eq
          omega
      · intro a ha b hb
        obtain rfl := List.mem_singleton.mp hb
        exact lt_of_le_of_lt (hB_bnd a ha).2 (by omega)
    have hB_keep : ∀ m ∈ (listSeqDefault k).2, 1 ≤ m ∧ m ≤ k + 2 :=
      fun m hm ↦ ⟨(hB_bnd m hm).1, (hB_bnd m hm).2.trans (by omega)⟩
    rcases heq : listSeqDefault k with ⟨LA, LB⟩
    rw [heq] at hA_ext hA_keep hA_sort hB_ext hB_keep hB_sort
    simp only [listSeqDefault, heq, listStepDefault]
    split_ifs <;>
      exact ⟨by first | exact hA_ext.1 | exact hA_keep,
        by first | exact hA_ext.2 | exact hA_sort,
        by first | exact hB_ext.1 | exact hB_keep,
        by first | exact hB_ext.2 | exact hB_sort⟩

private lemma properDivisors_toPNatSet_eq {L : List ℕ} {n : ℕ+}
    (hbnd : ∀ m ∈ L, 1 ≤ m ∧ m < (n : ℕ)) :
    properDivisorsSet n ∩ toPNatSet L = toPNatSet (L.filter (fun d ↦ (n : ℕ) % d == 0)) := by
  ext d
  simp only [Set.mem_inter_iff, mem_properDivisorsSet, toPNatSet, Set.mem_ofPred_eq,
    List.mem_filter, PNat.dvd_iff, ← PNat.coe_lt_coe, beq_iff_eq, Nat.dvd_iff_mod_eq_zero]
  refine ⟨fun ⟨⟨hdvd, _⟩, hdL⟩ ↦ ⟨hdL, hdvd⟩, fun ⟨hdL, hdvd⟩ ↦ ⟨⟨hdvd, (hbnd _ hdL).2⟩, hdL⟩⟩

private lemma periodicSeqAB_default_eq_list (k : ℕ) :
    periodicSeqAB defaultPeriodicParam (Nat.succPNat k) =
      (toPNatSet (listSeqDefault k).1, toPNatSet (listSeqDefault k).2) := by
  induction k with
  | zero =>
    have h1 : Nat.succPNat 0 = 1 := rfl
    have hset1 : toPNatSet [1] = ({1} : Set ℕ+) := by
      ext x
      simp only [toPNatSet, Set.mem_ofPred_eq, List.mem_singleton, Set.mem_singleton_iff,
        ← PNat.coe_inj, PNat.one_coe]
    rw [h1, periodicSeqAB_one, listSeqDefault]
    dsimp only
    rw [hset1]
  | succ k ih =>
    let n : ℕ+ := Nat.succPNat (k + 1)
    have hn_succ : Nat.succPNat (k + 1) = Nat.succPNat k + 1 := PNat.eq rfl
    have hn_mem_param : n ∈ defaultPeriodicParam := by
      rw [mem_defaultPeriodicParam]
      intro h
      have := congrArg PNat.val h
      rw [PNat.one_coe] at this
      dsimp [n] at this
      omega
    rcases listSeqDefault_wf k with ⟨hA_bnd, hA_sort, hB_bnd, hB_sort⟩
    rcases hpair : listSeqDefault k with ⟨LA, LB⟩
    rw [hpair] at hA_bnd hA_sort hB_bnd hB_sort ih
    dsimp only at hA_bnd hA_sort hB_bnd hB_sort ih
    set SA := LA.filter (fun d ↦ (k + 2) % d == 0)
    set SB := LB.filter (fun d ↦ (k + 2) % d == 0)
    have hSA_set : properDivisorsSet n ∩ toPNatSet LA = toPNatSet SA :=
      properDivisors_toPNatSet_eq fun x hx ↦ ⟨(hA_bnd x hx).1,
        lt_of_le_of_lt (hA_bnd x hx).2 (by dsimp [n]; omega)⟩
    have hSB_set : properDivisorsSet n ∩ toPNatSet LB = toPNatSet SB :=
      properDivisors_toPNatSet_eq fun x hx ↦ ⟨(hB_bnd x hx).1,
        lt_of_le_of_lt (hB_bnd x hx).2 (by dsimp [n]; omega)⟩
    have hSA_pos : ∀ x ∈ SA, 1 ≤ x := fun x hx ↦ (hA_bnd x (List.mem_of_mem_filter hx)).1
    have hSB_pos : ∀ x ∈ SB, 1 ≤ x := fun x hx ↦ (hB_bnd x (List.mem_of_mem_filter hx)).1
    have hSA_sort : SA.Pairwise (· < ·) := hA_sort.filter _
    have hSB_sort : SB.Pairwise (· < ·) := hB_sort.filter _
    have hpA_iff : IsPracticalSet (properDivisorsSet n ∩ toPNatSet LA) ↔
        isPracticalSortedAux SA 0 = true := by
      rw [hSA_set, isPracticalSortedAux_zero_eq_true_iff hSA_pos hSA_sort]
    have hpB_iff : IsPracticalSet (properDivisorsSet n ∩ toPNatSet LB) ↔
        isPracticalSortedAux SB 0 = true := by
      rw [hSB_set, isPracticalSortedAux_zero_eq_true_iff hSB_pos hSB_sort]
    have hgeA_iff : ((((n : ℕ) - 1 : ℕ) : ℕ∞) ≤ setSum (properDivisorsSet n ∩ toPNatSet LA)) ↔
        decide (k + 2 - 1 ≤ SA.sum) = true := by
      rw [hSA_set, setSum_toPNatSet hSA_pos hSA_sort, Nat.cast_le, decide_eq_true_eq]
      rfl
    have hgeB_iff : ((((n : ℕ) - 1 : ℕ) : ℕ∞) ≤ setSum (properDivisorsSet n ∩ toPNatSet LB)) ↔
        decide (k + 2 - 1 ≤ SB.sum) = true := by
      rw [hSB_set, setSum_toPNatSet hSB_pos hSB_sort, Nat.cast_le, decide_eq_true_eq]
      rfl
    have happA : toPNatSet (LA ++ [k + 2]) = toPNatSet LA ∪ {n} := by
      ext x
      simp only [toPNatSet, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton,
        Set.mem_union, Set.mem_singleton_iff, ← PNat.coe_inj]
      rfl
    have happB : toPNatSet (LB ++ [k + 2]) = toPNatSet LB ∪ {n} := by
      ext x
      simp only [toPNatSet, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton,
        Set.mem_union, Set.mem_singleton_iff, ← PNat.coe_inj]
      rfl
    rw [hn_succ, periodicSeqAB_succ, ih, ← hn_succ, listSeqDefault, hpair]
    dsimp only [n, SA, SB] at hpA_iff hpB_iff hgeA_iff hgeB_iff happA happB hn_mem_param ⊢
    unfold periodicStepAB
    dsimp only
    split_ifs with hpA hgeA hpB hgeB hpB2 hgeB2 hpB3
    · rw [hpA_iff] at hpA; rw [hgeA_iff] at hgeA; rw [hpB_iff] at hpB; rw [hgeB_iff] at hgeB
      simp only [listStepDefault, hpA, hgeA, hpB, hgeB, ↓reduceIte, happA, happB]
    · rw [hpA_iff] at hpA; rw [hgeA_iff] at hgeA; rw [hpB_iff] at hpB
      have hgeB' := Bool.eq_false_iff.mpr (hgeB_iff.not.mp hgeB)
      simp only [listStepDefault, hpA, hgeA, hpB, hgeB', Bool.false_eq_true, ↓reduceIte, happB]
    · rw [hpA_iff] at hpA; rw [hgeA_iff] at hgeA
      have hpB' := Bool.eq_false_iff.mpr (hpB_iff.not.mp hpB)
      simp only [listStepDefault, hpA, hgeA, hpB', Bool.false_eq_true, ↓reduceIte, happB]
    · rw [hpA_iff] at hpA; rw [hpB_iff] at hpB2; rw [hgeB_iff] at hgeB2
      have hgeA' := Bool.eq_false_iff.mpr (hgeA_iff.not.mp hgeA)
      simp only [listStepDefault, hpA, hgeA', hpB2, hgeB2, Bool.false_eq_true, ↓reduceIte, happA]
    · rw [hpA_iff] at hpA; rw [hpB_iff] at hpB2
      have hgeA' := Bool.eq_false_iff.mpr (hgeA_iff.not.mp hgeA)
      have hgeB2' := Bool.eq_false_iff.mpr (hgeB_iff.not.mp hgeB2)
      simp only [listStepDefault, hpA, hgeA', hpB2, hgeB2', Bool.false_eq_true, ↓reduceIte, happB]
    · rw [hpA_iff] at hpA
      have hgeA' := Bool.eq_false_iff.mpr (hgeA_iff.not.mp hgeA)
      have hpB2' := Bool.eq_false_iff.mpr (hpB_iff.not.mp hpB2)
      simp only [listStepDefault, hpA, hgeA', hpB2', Bool.false_eq_true, ↓reduceIte, happB]
    · rw [hpB_iff] at hpB3
      have hpA' := Bool.eq_false_iff.mpr (hpA_iff.not.mp hpA)
      simp only [listStepDefault, hpA', hpB3, Bool.false_eq_true, ↓reduceIte, happA]
    · rw [hpB_iff] at hpB3
      have hpA' := Bool.eq_false_iff.mpr (hpA_iff.not.mp hpA)
      simp only [listStepDefault, hpA', hpB3, Bool.false_eq_true, ↓reduceIte, happA]
    · have hpA' := Bool.eq_false_iff.mpr (hpA_iff.not.mp hpA)
      have hpB3' := Bool.eq_false_iff.mpr (hpB_iff.not.mp hpB3)
      simp only [listStepDefault, hpA', hpB3', Bool.false_eq_true, ↓reduceIte]

private def cp8 : List ℕ × List ℕ :=
  ([1, 2, 4, 6, 8], [1, 2, 3, 4, 5, 7, 8, 9])

private def cp16 : List ℕ × List ℕ :=
  ([1, 2, 4, 6, 8, 16], [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17])

private def cp24 : List ℕ × List ℕ :=
  ([1, 2, 4, 6, 8, 16, 20, 24],
    [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 25])

private def cp32 : List ℕ × List ℕ :=
  ([1, 2, 4, 6, 8, 16, 20, 24, 28, 30, 32],
    [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 25,
      26, 27, 29, 31, 32, 33])

private def cp40 : List ℕ × List ℕ :=
  ([1, 2, 4, 6, 8, 16, 20, 24, 28, 30, 32, 40],
    [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 25,
      26, 27, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41])

private def cp48 : List ℕ × List ℕ :=
  ([1, 2, 4, 6, 8, 16, 20, 24, 28, 30, 32, 40, 42],
    [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 25,
      26, 27, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 43, 44, 45, 46, 47, 48, 49])

private def cp56 : List ℕ × List ℕ :=
  ([1, 2, 4, 6, 8, 16, 20, 24, 28, 30, 32, 40, 42, 56],
    [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 25,
      26, 27, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 43, 44, 45, 46, 47, 48, 49,
      50, 51, 52, 53, 55, 57])

private def cp64 : List ℕ × List ℕ :=
  ([1, 2, 4, 6, 8, 16, 20, 24, 28, 30, 32, 40, 42, 56, 60, 64],
    [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 25,
      26, 27, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 43, 44, 45, 46, 47, 48, 49,
      50, 51, 52, 53, 55, 57, 58, 59, 61, 62, 63, 64, 65])

private def cp71 : List ℕ × List ℕ :=
  ([1, 2, 4, 6, 8, 16, 20, 24, 28, 30, 32, 40, 42, 56, 60, 64, 72],
    [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 25,
      26, 27, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 43, 44, 45, 46, 47, 48, 49,
      50, 51, 52, 53, 55, 57, 58, 59, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71])

private lemma step_0_8 : listSeqSteps 2 8 ([1], [1]) = cp8 := rfl
private lemma step_8_16 : listSeqSteps 10 8 cp8 = cp16 := rfl
private lemma step_16_24 : listSeqSteps 18 8 cp16 = cp24 := rfl
private lemma step_24_32 : listSeqSteps 26 8 cp24 = cp32 := rfl
private lemma step_32_40 : listSeqSteps 34 8 cp32 = cp40 := rfl
private lemma step_40_48 : listSeqSteps 42 8 cp40 = cp48 := rfl
private lemma step_48_56 : listSeqSteps 50 8 cp48 = cp56 := rfl
private lemma step_56_64 : listSeqSteps 58 8 cp56 = cp64 := rfl
private lemma step_64_71 : listSeqSteps 66 7 cp64 = cp71 := rfl

private lemma listSeqDefault_24_eq : listSeqDefault 24 = cp24 := by
  rw [listSeqDefault_eq_steps 24, show (24 : ℕ) = 8 + (8 + 8) from rfl,
    listSeqSteps_add 2 8 (8 + 8), step_0_8, listSeqSteps_add 10 8 8, step_8_16, step_16_24]

private lemma listSeqDefault_71_eq : listSeqDefault 71 = cp71 := by
  rw [listSeqDefault_eq_steps 71,
    show (71 : ℕ) = 8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 7))))))) from rfl,
    listSeqSteps_add 2 8 _, step_0_8,
    listSeqSteps_add 10 8 _, step_8_16,
    listSeqSteps_add 18 8 _, step_16_24,
    listSeqSteps_add 26 8 _, step_24_32,
    listSeqSteps_add 34 8 _, step_32_40,
    listSeqSteps_add 42 8 _, step_40_48,
    listSeqSteps_add 50 8 _, step_48_56,
    listSeqSteps_add 58 8 7, step_56_64,
    step_64_71]

private lemma cp71_snd_compl :
    (List.range 73).filter (fun m ↦ decide (1 ≤ m) && !decide (m ∈ cp71.2)) =
      [6, 18, 20, 24, 28, 30, 40, 42, 54, 56, 60, 66, 72] := rfl

/-- Initial segment up to `72` of `periodicPointA defaultPeriodicParam`. -/
theorem periodicPointA_default_inter_Iic_72 :
    periodicPointA defaultPeriodicParam ∩ Set.Iic 72 =
      ({1, 2, 4, 6, 8, 16, 20, 24, 28, 30, 32, 40, 42, 56, 60, 64, 72} : Set ℕ+) := by
  rw [(periodicPoint_inter_Iic defaultPeriodicParam 72).1]
  have hseq72 : periodicSeqAB defaultPeriodicParam 72 =
      (toPNatSet (listSeqDefault 71).1, toPNatSet (listSeqDefault 71).2) :=
    periodicSeqAB_default_eq_list 71
  rw [hseq72, listSeqDefault_71_eq]
  ext x
  simp only [cp71, toPNatSet, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    Set.mem_insert_iff, Set.mem_singleton_iff, ← PNat.coe_inj, PNat.val_ofNat]

/-- Initial segment up to `25` of `practicalOf (periodicPointA defaultPeriodicParam)`. -/
theorem practicalOf_periodicPointA_default_inter_Iic_25 :
    practicalOf (periodicPointA defaultPeriodicParam) ∩ Set.Iic 25 =
      ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 25} : Set ℕ+) := by
  rw [practicalOf_periodicPointA_eq_periodicPointB,
    (periodicPoint_inter_Iic defaultPeriodicParam 25).2]
  have hseq25 : periodicSeqAB defaultPeriodicParam 25 =
      (toPNatSet (listSeqDefault 24).1, toPNatSet (listSeqDefault 24).2) :=
    periodicSeqAB_default_eq_list 24
  rw [hseq25, listSeqDefault_24_eq]
  ext x
  simp only [cp24, toPNatSet, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    Set.mem_insert_iff, Set.mem_singleton_iff, ← PNat.coe_inj, PNat.val_ofNat]

/-- Elements up to `72` outside `practicalOf (periodicPointA defaultPeriodicParam)`. -/
theorem compl_practicalOf_periodicPointA_default_inter_Iic_72 :
    (Set.Iic 72) \ practicalOf (periodicPointA defaultPeriodicParam) =
      ({6, 18, 20, 24, 28, 30, 40, 42, 54, 56, 60, 66, 72} : Set ℕ+) := by
  rw [practicalOf_periodicPointA_eq_periodicPointB]
  have hB72 := (periodicPoint_inter_Iic defaultPeriodicParam 72).2
  have hseq72 : periodicSeqAB defaultPeriodicParam 72 =
      (toPNatSet (listSeqDefault 71).1, toPNatSet (listSeqDefault 71).2) :=
    periodicSeqAB_default_eq_list 71
  rw [hseq72, listSeqDefault_71_eq] at hB72
  ext x
  have hx_mem_B : x ≤ 72 → (x ∈ periodicPointB defaultPeriodicParam ↔
      (x : ℕ) ∈ cp71.2) := fun hxle ↦ by
    have h := Set.ext_iff.mp hB72 x
    rw [Set.mem_inter_iff, Set.mem_Iic] at h
    exact (and_iff_left hxle).symm.trans h
  have hx_compl : x ∈ Set.Iic 72 \ periodicPointB defaultPeriodicParam ↔
      (x : ℕ) ∈ (List.range 73).filter
        (fun m ↦ decide (1 ≤ m) && !decide (m ∈ cp71.2)) := by
    simp only [Set.mem_sdiff, Set.mem_Iic, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨fun ⟨hxle, hxnot⟩ ↦ ?_, fun ⟨hxlt, ⟨_, hxnot⟩⟩ ↦ ?_⟩
    · have hxle_nat : (x : ℕ) ≤ 72 := hxle
      exact ⟨by omega, x.pos, (hx_mem_B hxle).not.mp hxnot⟩
    · have hxle : x ≤ 72 := show (x : ℕ) ≤ 72 by omega
      exact ⟨hxle, (hx_mem_B hxle).not.mpr hxnot⟩
  rw [hx_compl, cp71_snd_compl]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff,
    ← PNat.coe_inj, PNat.val_ofNat]

/-- None of `18`, `54`, or `66` belongs to
`periodicPointA defaultPeriodicParam ∪ practicalOf (periodicPointA defaultPeriodicParam)`. -/
theorem not_mem_union_default_18_54_66 :
    (18 : ℕ+) ∉ periodicPointA defaultPeriodicParam ∪
        practicalOf (periodicPointA defaultPeriodicParam) ∧
      (54 : ℕ+) ∉ periodicPointA defaultPeriodicParam ∪
        practicalOf (periodicPointA defaultPeriodicParam) ∧
      (66 : ℕ+) ∉ periodicPointA defaultPeriodicParam ∪
        practicalOf (periodicPointA defaultPeriodicParam) := by
  have hnot : ∀ m : ℕ+, m ≤ 72 →
      m ∉ ({1, 2, 4, 6, 8, 16, 20, 24, 28, 30, 32, 40, 42, 56, 60, 64, 72} : Set ℕ+) →
      m ∈ ({6, 18, 20, 24, 28, 30, 40, 42, 54, 56, 60, 66, 72} : Set ℕ+) →
      m ∉ periodicPointA defaultPeriodicParam ∪
        practicalOf (periodicPointA defaultPeriodicParam) := by
    intro m hmle hmA hmB hmem
    rcases hmem with hm_in_A | hm_in_Pr
    · have hm_iic : m ∈ periodicPointA defaultPeriodicParam ∩ Set.Iic 72 := ⟨hm_in_A, hmle⟩
      rw [periodicPointA_default_inter_Iic_72] at hm_iic
      exact hmA hm_iic
    · rw [← compl_practicalOf_periodicPointA_default_inter_Iic_72] at hmB
      exact hmB.2 hm_in_Pr
  refine ⟨hnot 18 (by decide) (by simp) (by simp),
    hnot 54 (by decide) (by simp) (by simp),
    hnot 66 (by decide) (by simp) (by simp)⟩

/-- For `I = defaultPeriodicParam`, the union
`periodicPointA I ∪ practicalOf (periodicPointA I)` is a proper subset of `ℕ+`. -/
theorem union_default_periodicPoint_ne_univ :
    periodicPointA defaultPeriodicParam ∪ practicalOf (periodicPointA defaultPeriodicParam) ≠
      Set.univ := by
  intro heq
  exact not_mem_union_default_18_54_66.1 (heq ▸ Set.mem_univ (18 : ℕ+))

end DefaultPairExample

end Papers.arxiv_2405_18225
