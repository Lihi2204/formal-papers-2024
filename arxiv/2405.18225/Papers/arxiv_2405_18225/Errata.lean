module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Andrzej Kukla and Piotr Miska,
"On practical sets and $A$-practical numbers", arXiv:2405.18225 (v1),
https://arxiv.org/abs/2405.18225. Original paper copyright (c) 2024 Andrzej Kukla and Piotr Miska,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2405_18225.PracticalSets

/-!
# Statement Discrepancy Counterexamples for Practical Sets and $A$-Practical Numbers

This module formalizes compiling counterexamples on genuine `Set ℕ+` carriers documenting the three
statement discrepancies noted during the Lean 4 formalization of Andrzej Kukla and Piotr Miska,
*"On practical sets and $A$-practical numbers"* (`arXiv:2405.18225v1`). Each counterexample
instantiates all standing and local hypotheses of the corresponding source statement in Lean with
standard axioms while refuting the stated conclusion.

## Main declarations

- **Empty practical set $A = \emptyset$ in multiplicative extension**:
  `erratum_second_extension_empty_counterexample`,
  `erratum_second_extension_infinite_empty_counterexample`.
- **Vacuous material implication in multiplier scaling for $\Pr(A)$**:
  `erratum_remark_3_16_vacuous_counterexample`.
- **Subset least common multiples vs. reduced-divisor least common multiples**:
  `erratum_remark_3_17_lcm_counterexample`.

## Source correspondence

- `arXiv:2405.18225v1`, Section 2, Second Extension Lemma
  (`\label{3: second extension lemma}`, `main.tex` lines 199–202) and infinite-set remark
  (`main.tex` lines 216–218):
  `erratum_second_extension_empty_counterexample`,
  `erratum_second_extension_infinite_empty_counterexample`.
- `arXiv:2405.18225v1`, Section 3, Remark 3.16 following
  `\label{4: expand theorem 2}` (`main.tex` lines 418–420):
  `erratum_remark_3_16_vacuous_counterexample`.
- `arXiv:2405.18225v1`, Section 3, Remark 3.17 following
  `\label{4: expand theorem 2}` (`main.tex` lines 421–423):
  `erratum_remark_3_17_lcm_counterexample`.

## Formalization Notes

1. **Empty practical set $A = \emptyset$ in the Second Extension Lemma
   (`\label{3: second extension lemma}`, `main.tex` lines 199–202) and its infinite-set remark
   (`main.tex` lines 216–218)**:
   Section 2 defines $\emptyset$ to be practical (`main.tex` line 115) and states that for a
   practical set $A \subset \mathbb{N}$ and $B = \{1, b_1, \dots, b_m\}$ with
   $1 < b_1 < \dots < b_m$, the product $A B$ is practical if and only if
   $b_r \le S_{A B_{r-1}} + 1$ for every $r \in \{1, \dots, m\}$ (and analogously for infinite $B$).
   When $A = \emptyset$ and $m \ge 1$, $A B = \emptyset$ is practical while
   $S_{A B_{r-1}} + 1 = 1 < b_r$ since $b_r \ge 2$. Requiring `A.Nonempty`
   (`isPracticalSet_mul_insert_one_range_fin_iff`,
   `isPracticalSet_mul_insert_one_range_nat_iff`) or disjoining `A = ∅`
   (`isPracticalSet_mul_insert_one_range_fin_iff_or_empty`,
   `isPracticalSet_mul_insert_one_range_nat_iff_or_empty`) yields the exact characterization.
2. **Vacuous material implication in the first sentence of Remark 3.16
   (`main.tex` lines 418–420)**:
   Following `\label{4: expand theorem 2}`, the first sentence states that if $b n \in \Pr(A)$
   implies $b n \in \Pr(A \cup \{n\})$, then $a b n \in \Pr(A)$ implies
   $a b n \in \Pr(A \cup \{n\})$ for every $a \in \mathbb{N}$. When $b n \notin \Pr(A)$, the
   hypothesis holds vacuously as a material implication without bounding $n$ by
   $S_{D(b n) \cap A} + 1$: for $A = \{1, 2, 3\}$, $n = 9$, $b = 1$, and $a = 2$, one has
   $9 \notin \Pr(A)$, while $18 \in \Pr(A)$ and $18 \notin \Pr(A \cup \{9\})$. Strengthening the
   premise to the conjunction $b n \in \Pr(A) \wedge b n \in \Pr(A \cup \{n\})$ (or assuming
   $n \le S_{D(b n) \cap A} + 1$) restores the intended upward-scaling implication.
3. **Subset least common multiples vs. reduced-divisor least common multiples in Remark 3.17
   (`main.tex` lines 421–423)**:
   Following `\label{4: expand theorem 2}`, Remark 3.17 states that to check
   $\forall a \in \mathbb{N},\, (a n \in \Pr(A) \Rightarrow a n \in \Pr(A \cup \{n\}))$ for
   $n \notin A$, it suffices to test multipliers $a$ equal to least common multiples of elements
   from $A \setminus D(n)$ (including $\mathrm{lcm}(\emptyset) = 1$). Because $d \mid a n$ is
   equivalent to $d / \gcd(d, n) \mid a$ rather than $d \mid a$, least common multiples of raw
   subsets of $A \setminus D(n)$ can miss intermediate intersections $D(a n) \cap A$: for
   $A = \{1, 2, 4, 5, 40\}$ and $n = 30$, $A \setminus D(30) = \{4, 40\}$ has subset least common
   multiples $a \in \{1, 4, 40\}$, for all of which $a n \notin \Pr(A)$, whereas $a = 2$ yields
   $60 \in \Pr(A) \setminus \Pr(A \cup \{30\})$ and $A \not\prec (A \cup \{30\})$. Testing least
   common multiples of finite subsets of $\{d / \gcd(d, n) : d \in A \setminus D(n)\}$ gives a
   valid sufficient (and, for finite $A \setminus D(n)$, finite) test family.
-/

@[expose] public section

namespace Papers.arxiv_2405_18225

open scoped Pointwise

/-! ### Discrepancy 1: Empty Practical Set in Multiplicative Extension -/

section EmptySecondExtension

/-- For the empty practical set `A = ∅` and the single-element strictly increasing multiplier
sequence `b : Fin 1 → ℕ+` with `b 0 = 2`, the product `A * insert 1 (Set.range b)` is practical
while the step bound `(b r : ℕ) ≤ setSum (A * insert 1 (b '' {i | i < r})) + 1` fails at `r = 0`. -/
theorem erratum_second_extension_empty_counterexample :
    let A : Set ℕ+ := ∅
    let b : Fin 1 → ℕ+ := fun _ ↦ 2
    IsPracticalSet A ∧
      StrictMono b ∧
      (∀ i : Fin 1, 1 < b i) ∧
      IsPracticalSet (A * insert 1 (Set.range b)) ∧
      ¬ (∀ r : Fin 1,
          ((b r : ℕ) : ℕ∞) ≤ setSum (A * insert 1 (b '' {i : Fin 1 | i < r})) + 1) := by
  intro A b
  refine ⟨isPracticalSet_empty, ?_, fun _ ↦ by decide, ?_, ?_⟩
  · exact fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne
  · simp only [A, Set.empty_mul, isPracticalSet_empty]
  · intro h
    have h0 := h 0
    have hempty : A * insert 1 (b '' {i : Fin 1 | i < 0}) = ∅ := Set.empty_mul
    rw [hempty, setSum_empty, zero_add] at h0
    change ((2 : ℕ) : ℕ∞) ≤ 1 at h0
    norm_num at h0

/-- For the empty practical set `A = ∅` and the countably infinite strictly increasing multiplier
sequence `b : ℕ → ℕ+` with `b i = i + 2`, the product `A * insert 1 (Set.range b)` is practical
while the step bound `(b r : ℕ) ≤ setSum (A * insert 1 (b '' {i | i < r})) + 1` fails (in
particular at `r = 0`). -/
theorem erratum_second_extension_infinite_empty_counterexample :
    let A : Set ℕ+ := ∅
    let b : ℕ → ℕ+ := fun i ↦ ⟨i + 2, by omega⟩
    IsPracticalSet A ∧
      StrictMono b ∧
      (∀ i : ℕ, 1 < b i) ∧
      IsPracticalSet (A * insert 1 (Set.range b)) ∧
      ¬ (∀ r : ℕ,
          ((b r : ℕ) : ℕ∞) ≤ setSum (A * insert 1 (b '' {i : ℕ | i < r})) + 1) := by
  intro A b
  refine ⟨isPracticalSet_empty, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [← PNat.coe_lt_coe]
    exact Nat.add_lt_add_right hij 2
  · intro i
    rw [← PNat.coe_lt_coe]
    change 1 < i + 2
    omega
  · simp only [A, Set.empty_mul, isPracticalSet_empty]
  · intro h
    have h0 := h 0
    have hempty : A * insert 1 (b '' {i : ℕ | i < 0}) = ∅ := Set.empty_mul
    rw [hempty, setSum_empty, zero_add] at h0
    change ((2 : ℕ) : ℕ∞) ≤ 1 at h0
    norm_num at h0

end EmptySecondExtension

/-! ### Finite Divisor-Intersection Helpers -/

section FiniteDivisorHelpers

private lemma divisorsSet_inter_eq_right {m : ℕ+} {S : Set ℕ+}
    (h : ∀ d ∈ S, (d : ℕ) ∣ (m : ℕ)) :
    divisorsSet m ∩ S = S :=
  Set.inter_eq_self_of_subset_right fun d hd ↦ mem_divisorsSet.mpr (PNat.dvd_iff.mpr (h d hd))

private lemma divisorsSet_inter_eq_of_union {m : ℕ+} {S T U : Set ℕ+}
    (hSTU : S = T ∪ U) (hT : ∀ d ∈ T, (d : ℕ) ∣ (m : ℕ))
    (hU : ∀ d ∈ U, ¬ (d : ℕ) ∣ (m : ℕ)) :
    divisorsSet m ∩ S = T := by
  ext d
  rw [hSTU]
  simp only [Set.mem_inter_iff, mem_divisorsSet, PNat.dvd_iff, Set.mem_union]
  exact ⟨fun ⟨hd, hTU⟩ ↦ hTU.resolve_right fun hdU ↦ hU d hdU hd,
    fun hdT ↦ ⟨hT d hdT, Or.inl hdT⟩⟩

private lemma sdiff_divisorsSet_eq_of_union {m : ℕ+} {S T U : Set ℕ+}
    (hSTU : S = T ∪ U) (hT : ∀ d ∈ T, (d : ℕ) ∣ (m : ℕ))
    (hU : ∀ d ∈ U, ¬ (d : ℕ) ∣ (m : ℕ)) :
    S \ divisorsSet m = U := by
  ext d
  rw [hSTU]
  simp only [Set.mem_sdiff, Set.mem_union, mem_divisorsSet, PNat.dvd_iff]
  exact ⟨fun ⟨hTU, hnd⟩ ↦ hTU.resolve_left fun hdT ↦ hnd (hT d hdT),
    fun hdU ↦ ⟨Or.inr hdU, hU d hdU⟩⟩

private lemma isPracticalSet_one_two : IsPracticalSet ({1, 2} : Set ℕ+) := by
  have heq : ({1, 2} : Set ℕ+) = Set.Icc 1 2 := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc, one_le, true_and,
      ← PNat.coe_inj, ← PNat.coe_le_coe, PNat.val_ofNat]
    have := x.pos
    omega
  rw [heq]
  exact isPracticalSet_Icc_one 2

private lemma setSum_one_two : setSum ({1, 2} : Set ℕ+) = 3 := by
  rw [setSum_insert_of_notMem (by simp), setSum_singleton]
  norm_num

end FiniteDivisorHelpers

/-! ### Discrepancy 2: Vacuous Material Implication in Multiplier Scaling -/

section VacuousMaterialImplication

private lemma isPracticalSet_one_two_three : IsPracticalSet ({1, 2, 3} : Set ℕ+) := by
  have heq : ({1, 2, 3} : Set ℕ+) = Set.Icc 1 3 := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc, one_le, true_and,
      ← PNat.coe_inj, ← PNat.coe_le_coe, PNat.val_ofNat]
    have := x.pos
    omega
  rw [heq]
  exact isPracticalSet_Icc_one 3

private lemma setSum_one_two_three : setSum ({1, 2, 3} : Set ℕ+) = 6 := by
  rw [setSum_insert_of_notMem (by simp), setSum_insert_of_notMem (by simp), setSum_singleton]
  norm_num

private lemma not_isPracticalSet_one_three : ¬ IsPracticalSet ({1, 3} : Set ℕ+) := by
  intro hp
  have hnt : ({1, 3} : Set ℕ+).Nontrivial := ⟨1, by simp, 3, by simp, by decide⟩
  have h2 := hp.two_mem_of_nontrivial hnt
  simp at h2

private lemma not_isPracticalSet_one_two_three_union_nine :
    ¬ IsPracticalSet (({1, 2, 3} : Set ℕ+) ∪ {9}) := by
  rw [isPracticalSet_union_singleton_iff isPracticalSet_one_two_three 9, setSum_one_two_three]
  norm_num

/-- For the finite practical set `A = {1, 2, 3}`, `n = 9 ∉ A`, `b = 1`, and `a = 2`, the material
implication `b * n ∈ practicalOf A → b * n ∈ practicalOf (A ∪ {n})` holds vacuously because
`9 ∉ practicalOf A`, while `a * (b * n) = 18` belongs to `practicalOf A` yet not to
`practicalOf (A ∪ {n})`, refuting
`a * (b * n) ∈ practicalOf A → a * (b * n) ∈ practicalOf (A ∪ {n})`. -/
theorem erratum_remark_3_16_vacuous_counterexample :
    let A : Set ℕ+ := {1, 2, 3}
    let n : ℕ+ := 9
    let b : ℕ+ := 1
    let a : ℕ+ := 2
    A.Finite ∧
      IsPracticalSet A ∧
      n ∉ A ∧
      b * n ∉ practicalOf A ∧
      (b * n ∈ practicalOf A → b * n ∈ practicalOf (A ∪ {n})) ∧
      a * (b * n) ∈ practicalOf A ∧
      a * (b * n) ∉ practicalOf (A ∪ {n}) ∧
      ¬ (a * (b * n) ∈ practicalOf A → a * (b * n) ∈ practicalOf (A ∪ {n})) := by
  intro A n b a
  have hbn_not : b * n ∉ practicalOf A := by
    have hinter : divisorsSet (b * n) ∩ A = {1, 3} := by
      rw [show b * n = 9 by decide]
      refine divisorsSet_inter_eq_of_union (U := {2}) ?_ ?_ ?_
      · ext x; simp only [A, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      · rintro d (rfl | rfl) <;> decide
      · rintro d rfl; decide
    rw [mem_practicalOf, isAPractical_iff, hinter]
    exact not_isPracticalSet_one_three
  have habn_mem : a * (b * n) ∈ practicalOf A := by
    have hinter : divisorsSet (a * (b * n)) ∩ A = A := by
      rw [show a * (b * n) = 18 by decide]
      exact divisorsSet_inter_eq_right (by rintro d (rfl | rfl | rfl) <;> decide)
    rw [mem_practicalOf, isAPractical_iff, hinter]
    exact isPracticalSet_one_two_three
  have habn_not : a * (b * n) ∉ practicalOf (A ∪ {n}) := by
    have hinter : divisorsSet (a * (b * n)) ∩ (A ∪ {n}) = A ∪ {n} := by
      rw [show a * (b * n) = 18 by decide]
      exact divisorsSet_inter_eq_right (by rintro d ((rfl | rfl | rfl) | rfl) <;> decide)
    rw [mem_practicalOf, isAPractical_iff, hinter]
    exact not_isPracticalSet_one_two_three_union_nine
  refine ⟨by simp [A], isPracticalSet_one_two_three, by simp [A, n], hbn_not,
    fun h ↦ absurd h hbn_not, habn_mem, habn_not, fun h ↦ habn_not (h habn_mem)⟩

end VacuousMaterialImplication

/-! ### Discrepancy 3: Subset LCMs vs. Reduced-Divisor LCMs -/

section SubsetLcmCounterexample

private lemma isPracticalSet_one_two_four : IsPracticalSet ({1, 2, 4} : Set ℕ+) := by
  have heq : ({1, 2, 4} : Set ℕ+) = ({1, 2} : Set ℕ+) ∪ {4} := by
    ext x
    simp only [Set.union_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [heq, isPracticalSet_union_singleton_iff isPracticalSet_one_two 4, setSum_one_two]
  norm_num

private lemma setSum_one_two_four : setSum ({1, 2, 4} : Set ℕ+) = 7 := by
  rw [setSum_insert_of_notMem (by simp), setSum_insert_of_notMem (by simp), setSum_singleton]
  norm_num

private lemma isPracticalSet_one_two_four_five : IsPracticalSet ({1, 2, 4, 5} : Set ℕ+) := by
  have heq : ({1, 2, 4, 5} : Set ℕ+) = ({1, 2, 4} : Set ℕ+) ∪ {5} := by
    ext x
    simp only [Set.union_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [heq, isPracticalSet_union_singleton_iff isPracticalSet_one_two_four 5, setSum_one_two_four]
  norm_num

private lemma setSum_one_two_four_five : setSum ({1, 2, 4, 5} : Set ℕ+) = 12 := by
  rw [setSum_insert_of_notMem (by simp), setSum_insert_of_notMem (by simp),
    setSum_insert_of_notMem (by simp), setSum_singleton]
  norm_num

private lemma not_isPracticalSet_one_two_five : ¬ IsPracticalSet ({1, 2, 5} : Set ℕ+) := by
  have heq : ({1, 2, 5} : Set ℕ+) = ({1, 2} : Set ℕ+) ∪ {5} := by
    ext x
    simp only [Set.union_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [heq, isPracticalSet_union_singleton_iff isPracticalSet_one_two 5, setSum_one_two]
  norm_num

private lemma not_isPracticalSet_one_two_four_five_forty :
    ¬ IsPracticalSet ({1, 2, 4, 5, 40} : Set ℕ+) := by
  have heq : ({1, 2, 4, 5, 40} : Set ℕ+) = ({1, 2, 4, 5} : Set ℕ+) ∪ {40} := by
    ext x
    simp only [Set.union_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [heq, isPracticalSet_union_singleton_iff isPracticalSet_one_two_four_five 40,
    setSum_one_two_four_five]
  norm_num

private lemma not_isPracticalSet_one_two_four_five_union_thirty :
    ¬ IsPracticalSet (({1, 2, 4, 5} : Set ℕ+) ∪ {30}) := by
  rw [isPracticalSet_union_singleton_iff isPracticalSet_one_two_four_five 30,
    setSum_one_two_four_five]
  norm_num

private lemma lcm_eq_of_subset_four_forty {F : Finset ℕ+}
    (hF : (F : Set ℕ+) ⊆ ({4, 40} : Set ℕ+)) :
    F.lcm (fun d : ℕ+ ↦ (d : ℕ)) = 1 ∨
      F.lcm (fun d : ℕ+ ↦ (d : ℕ)) = 4 ∨
      F.lcm (fun d : ℕ+ ↦ (d : ℕ)) = 40 := by
  have hmem : ∀ d ∈ F, d = 4 ∨ d = 40 := fun d hd ↦ by simpa using hF hd
  by_cases h40 : (40 : ℕ+) ∈ F
  · right; right
    refine Nat.dvd_antisymm (Finset.lcm_dvd fun d hd ↦ ?_) (Finset.dvd_lcm h40)
    rcases hmem d hd with rfl | rfl <;> decide
  · by_cases h4 : (4 : ℕ+) ∈ F
    · right; left
      refine Nat.dvd_antisymm (Finset.lcm_dvd fun d hd ↦ ?_) (Finset.dvd_lcm h4)
      rcases hmem d hd with rfl | rfl
      · decide
      · exact absurd hd h40
    · left
      have hempty : F = ∅ := Finset.eq_empty_of_forall_notMem fun d hd ↦ by
        rcases hmem d hd with rfl | rfl
        · exact h4 hd
        · exact h40 hd
      rw [hempty, Finset.lcm_empty]

/-- For the finite set `A = {1, 2, 4, 5, 40}` and `n = 30 ∉ A`, one has
`A \ divisorsSet n = {4, 40}`, and for every finite subset `F ⊆ A \ divisorsSet n` the least common
multiple `a` of `F` satisfies `a * n ∈ practicalOf A → a * n ∈ practicalOf (A ∪ {n})` vacuously,
whereas `(2 : ℕ+) * n = 60` lies in `practicalOf A \ practicalOf (A ∪ {n})`, so
`¬ (A ≺ₚ (A ∪ {n}))`. -/
theorem erratum_remark_3_17_lcm_counterexample :
    let A : Set ℕ+ := {1, 2, 4, 5, 40}
    let n : ℕ+ := 30
    A.Finite ∧
      (1 : ℕ+) ∈ A ∧
      (2 : ℕ+) ∈ A ∧
      n ∉ A ∧
      A \ divisorsSet n = {4, 40} ∧
      (∀ F : Finset ℕ+, (F : Set ℕ+) ⊆ A \ divisorsSet n →
        let a : ℕ+ :=
          ⟨F.lcm (fun d : ℕ+ ↦ (d : ℕ)),
            Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun d _ ↦ d.ne_zero)⟩
        a * n ∈ practicalOf A → a * n ∈ practicalOf (A ∪ {n})) ∧
      (2 : ℕ+) * n ∈ practicalOf A ∧
      (2 : ℕ+) * n ∉ practicalOf (A ∪ {n}) ∧
      ¬ (A ≺ₚ (A ∪ {n})) := by
  intro A n
  have hA_split30 : A = ({1, 2, 5} : Set ℕ+) ∪ {4, 40} := by
    ext x; simp only [A, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hA_split60 : A = ({1, 2, 4, 5} : Set ℕ+) ∪ {40} := by
    ext x; simp only [A, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hsdiff : A \ divisorsSet n = {4, 40} :=
    sdiff_divisorsSet_eq_of_union hA_split30
      (by rintro d (rfl | rfl | rfl) <;> decide)
      (by rintro d (rfl | rfl) <;> decide)
  have h60_inter : divisorsSet ((2 : ℕ+) * n) ∩ A = {1, 2, 4, 5} := by
    rw [show (2 : ℕ+) * n = 60 by decide]
    exact divisorsSet_inter_eq_of_union hA_split60
      (by rintro d (rfl | rfl | rfl | rfl) <;> decide)
      (by rintro d rfl; decide)
  have h60_mem : (2 : ℕ+) * n ∈ practicalOf A := by
    rw [mem_practicalOf, isAPractical_iff, h60_inter]
    exact isPracticalSet_one_two_four_five
  have h60_not : (2 : ℕ+) * n ∉ practicalOf (A ∪ {n}) := by
    have hinter : divisorsSet ((2 : ℕ+) * n) ∩ (A ∪ {n}) = ({1, 2, 4, 5} : Set ℕ+) ∪ {30} := by
      rw [Set.inter_union_distrib_left, h60_inter, show (2 : ℕ+) * n = 60 by decide,
        divisorsSet_inter_eq_right (S := {n}) (by rintro d rfl; decide)]
    rw [mem_practicalOf, isAPractical_iff, hinter]
    exact not_isPracticalSet_one_two_four_five_union_thirty
  refine ⟨by simp [A], by simp [A], by simp [A], by simp [A, n], hsdiff, ?_,
    h60_mem, h60_not, fun hle ↦ h60_not (hle.practicalOf_subset h60_mem)⟩
  intro F hF a ha_mem
  rw [hsdiff] at hF
  exfalso
  rcases lcm_eq_of_subset_four_forty hF with ha1 | ha4 | ha40
  · have hinter : divisorsSet (a * n) ∩ A = {1, 2, 5} := by
      rw [show a = 1 from PNat.eq ha1, one_mul]
      exact divisorsSet_inter_eq_of_union hA_split30
        (by rintro d (rfl | rfl | rfl) <;> decide)
        (by rintro d (rfl | rfl) <;> decide)
    rw [mem_practicalOf, isAPractical_iff, hinter] at ha_mem
    exact not_isPracticalSet_one_two_five ha_mem
  · have hinter : divisorsSet (a * n) ∩ A = A := by
      rw [show a = 4 from PNat.eq ha4, show (4 : ℕ+) * n = 120 by decide]
      exact divisorsSet_inter_eq_right (by rintro d (rfl | rfl | rfl | rfl | rfl) <;> decide)
    rw [mem_practicalOf, isAPractical_iff, hinter] at ha_mem
    exact not_isPracticalSet_one_two_four_five_forty ha_mem
  · have hinter : divisorsSet (a * n) ∩ A = A := by
      rw [show a = 40 from PNat.eq ha40, show (40 : ℕ+) * n = 1200 by decide]
      exact divisorsSet_inter_eq_right (by rintro d (rfl | rfl | rfl | rfl | rfl) <;> decide)
    rw [mem_practicalOf, isAPractical_iff, hinter] at ha_mem
    exact not_isPracticalSet_one_two_four_five_forty ha_mem

end SubsetLcmCounterexample

end Papers.arxiv_2405_18225
