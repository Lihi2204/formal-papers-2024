module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seamus Albion, Theresia Eisenkölbl, Ilse
   Fischer, Moritz Gangl, Hans Höngesberg, Christian Krattenthaler, Martin Rubey, "A
   Generalization of Conjugation of Integer Partitions", arXiv:2407.16043,
   https://arxiv.org/abs/2407.16043, DOI: https://doi.org/10.37236/13489. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16043.RemainderDiagramBlowUp
public import Papers.arxiv_2407_16043.WeakMajorSum

/-!
# Source Discrepancy Witnesses (`arXiv:2407.16043`)

Formalizes concrete counterexamples on genuine carriers under standard Lean axioms for the three
boundary and definitional omissions in `rc.tex`
(`arXiv:2407.16043`).

## Main declarations

- **Erratum E1 (`Theorem \ref{coefficient}`, `rc.tex:487-498`)**:
  `qBinomInt`, `partition_two_singleton_one_zero_zero_iff`,
  `sum_partition_two_singleton_one_zero_zero`, `erratum_E1_one_zero_zero`,
  `partition_two_nil_zero_zero_iff`, `not_partition_two_nil_zero_one`,
  `erratum_E1_zero_zero_zero`, `erratum_E1_zero_zero_one`.
- **Erratum E3 (`Theorem \ref{theogen}`, `rc.tex:921-934`)**:
  `sCellCount_pos_of_remSeq_eq_nil`, `partition_two_size_two_remSeq_nil_iff`,
  `sum_partition_two_size_two_remSeq_nil`, `erratum_E3_empty_rem`.
- **Erratum E4 (Compatibility prose vs. blow-up insertion, `rc.tex:1103-1105`)**:
  `RemainderDiagram.IsProseCompatible`, `RemainderDiagram.IsCompatible.isProseCompatible`,
  `erratumE4Diagram`, `isProseCompatible_erratumE4Diagram`,
  `not_isRowCompatible_erratumE4Diagram`, `not_isCompatible_erratumE4Diagram`,
  `erratum_E4_incompatibility`.
-/

public section

namespace Papers.arxiv_2407_16043

open QAnalogue
open YoungDiagram hiding ofPartition transpose

private lemma sort_ge_coe_list_eq {l : List ℕ} (hl : l.SortedGE) :
    (l : Multiset ℕ).sort (· ≥ ·) = l := by
  rw [Multiset.coe_sort]; exact List.mergeSort_eq_self _ hl.pairwise

/-! ### Signed-Integer Gaussian Binomial Convention and Erratum E1 (`rc.tex:487-498`) -/

/-- Standard partition-generating-function extension of the Gaussian binomial to integer indices
`n, k : ℤ`: equals `qBinom Q n.toNat k.toNat` when `0 ≤ k ≤ n`, and `0` otherwise. -/
@[expose] def qBinomInt {A : Type*} [CommSemiring A] (Q : A) (n k : ℤ) : A :=
  if 0 ≤ k ∧ k ≤ n then qBinom Q n.toNat k.toNat else 0

/-- Explicit unfolding of `qBinomInt`. -/
theorem qBinomInt_def {A : Type*} [CommSemiring A] (Q : A) (n k : ℤ) :
    qBinomInt Q n k = if 0 ≤ k ∧ k ≤ n then qBinom Q n.toNat k.toNat else 0 := rfl

@[simp, grind =] theorem qBinomInt_natCast {A : Type*} [CommSemiring A] (Q : A) (n k : ℕ) :
    qBinomInt Q (n : ℤ) (k : ℤ) = qBinom Q n k := by
  rw [qBinomInt_def]
  by_cases hle : k ≤ n
  · simp [hle]
  · simp [hle, qBinom_eq_zero_of_lt Q (Nat.lt_of_not_ge hle)]

/-- Concrete partition `(1) ⊢ 1`. -/
@[expose] def lam1 : Nat.Partition 1 := Nat.Partition.ofSums 1 {1} (by decide)

/-- Explicit unfolding of `lam1`. -/
theorem lam1_def : lam1 = Nat.Partition.ofSums 1 {1} (by decide) := rfl

@[simp, grind =] theorem partsList_lam1 : partsList lam1 = [1] := by
  rw [partsList_def, lam1_def]
  have hp : (Nat.Partition.ofSums 1 {1} (by decide)).parts = {1} := by simp
  rw [hp]; exact sort_ge_coe_list_eq (by decide)

/-- Every partition of `1` has `partsList = [1]` and equals `lam1`. -/
theorem eq_lam1 (lam : Nat.Partition 1) : lam = lam1 := by
  apply partsList_injective
  have hsum := sum_partsList lam
  rcases h : partsList lam with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp [h] at hsum
  · simp only [h, List.sum_cons, List.sum_nil, add_zero] at hsum
    rw [hsum, partsList_lam1]
  · have ha : 0 < a := pos_of_mem_partsList (by rw [h]; simp)
    have hb : 0 < b := pos_of_mem_partsList (by rw [h]; simp)
    simp only [h, List.sum_cons] at hsum; omega

/-- Classification of partitions `lam : Nat.Partition n` with `remSeq 2 lam = [1]`,
`partDivCount 2 lam = 0`, and `sCellCount 2 lam = 0`: this holds if and only if `n = 1`. -/
theorem partition_two_singleton_one_zero_zero_iff {n : ℕ} (lam : Nat.Partition n) :
    remSeq 2 lam = [1] ∧ partDivCount 2 lam = 0 ∧ sCellCount 2 lam = 0 ↔ n = 1 := by
  constructor
  · rintro ⟨hrem, hr, hc⟩
    have hcard := partDivCount_add_length_remSeq 2 lam
    rw [hr, hrem, zero_add, List.length_singleton, ← length_partsList] at hcard
    obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp hcard.symm
    have hsum := sum_partsList lam
    rw [hp, List.sum_singleton] at hsum
    have hmod : p % 2 = 1 := by
      rw [remSeq_def, hp, List.map_singleton] at hrem
      by_cases hz : (p % 2 != 0) = true
      · simpa [hz] using hrem
      · simp [hz] at hrem
    have hdiv : p / 2 = 0 := by
      have hs := sCellCount_eq_sum_range (by decide : 0 < 2) lam
      rw [hc, ← length_partsList, hp, List.length_singleton, Finset.sum_range_one,
        rowLen_ofPartition_eq_getD_partsList, rowLen_ofPartition_eq_getD_partsList, hp] at hs
      simpa using hs.symm
    have hdm := Nat.div_add_mod p 2
    omega
  · rintro rfl
    rw [eq_lam1 lam]
    refine ⟨by rw [remSeq_def, partsList_lam1]; decide,
      by rw [partDivCount_eq_countP_partsList, partsList_lam1]; decide, ?_⟩
    rw [sCellCount_eq_sum_range (by decide : 0 < 2), ← length_partsList, partsList_lam1,
      List.length_singleton, Finset.sum_range_one, rowLen_ofPartition_eq_getD_partsList,
      rowLen_ofPartition_eq_getD_partsList, partsList_lam1]
    decide

/-- Exact count of partitions of `n` with `remSeq 2 lam = [1]`, `partDivCount 2 lam = 0`, and
`sCellCount 2 lam = 0`. -/
theorem card_partition_two_singleton_one_zero_zero (n : ℕ) :
    ((Finset.univ : Finset (Nat.Partition n)).filter fun lam ↦
      remSeq 2 lam = [1] ∧ partDivCount 2 lam = 0 ∧ sCellCount 2 lam = 0).card =
      if n = 1 then 1 else 0 := by
  by_cases hn : n = 1
  · subst hn
    have heq : ((Finset.univ : Finset (Nat.Partition 1)).filter fun lam ↦
        remSeq 2 lam = [1] ∧ partDivCount 2 lam = 0 ∧ sCellCount 2 lam = 0) = {lam1} := by
      ext lam
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        partition_two_singleton_one_zero_zero_iff, eq_lam1 lam]
    rw [heq]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro lam _ h; exact hn ((partition_two_singleton_one_zero_zero_iff lam).mp h)

/-- Generating function over `n < N` (`2 ≤ N`) of partitions with `remSeq 2 lam = [1]`,
`partDivCount 2 lam = 0`, and `sCellCount 2 lam = 0` equals `q`. -/
theorem sum_partition_two_singleton_one_zero_zero {A : Type*} [CommSemiring A] (q : A)
    {N : ℕ} (hN : 2 ≤ N) :
    ∑ n ∈ Finset.range N,
      ∑ _lam ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun lam ↦
        remSeq 2 lam = [1] ∧ partDivCount 2 lam = 0 ∧ sCellCount 2 lam = 0), q ^ n = q := by
  simp_rw [Finset.sum_const, card_partition_two_singleton_one_zero_zero]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro b _ hb; simp [hb]
  · intro h1; exact absurd (Finset.mem_range.mpr (by omega : 1 < N)) h1

/-- Counterexample at `(s, rem, r, c) = (2, [1], 0, 0)` (`m = 1`, `r + c + m = 1 < 2`): the true
generating function is `X : Polynomial ℚ`, whereas the `qBinomInt` (`0 ≤ k ≤ n`) formula evaluates
to `0 ≠ X`. -/
theorem erratum_E1_one_zero_zero :
    let q : Polynomial ℚ := Polynomial.X
    let Q : Polynomial ℚ := q ^ 2
    let rem : List ℕ := [1]
    let m : ℕ := rem.length
    let r : ℕ := 0
    let c : ℕ := 0
    (∑ n ∈ Finset.range 2,
      ∑ _lam ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun lam ↦
        remSeq 2 lam = rem ∧ partDivCount 2 lam = r ∧ sCellCount 2 lam = c), q ^ n = q) ∧
    (q ^ rem.sum * Q ^ (m.choose 2 + r + c - wmaj rem) *
      (qBinomInt Q ((r : ℤ) + m - 1) ((m : ℤ) - 1) *
          qBinomInt Q ((r : ℤ) + c + m - 2) c +
        Q ^ (m - 1) * (qBinomInt Q ((r : ℤ) + m) m *
          qBinomInt Q ((r : ℤ) + c + m - 2) ((c : ℤ) - 1))) = 0) ∧
    ((0 : Polynomial ℚ) ≠ q) :=
  ⟨sum_partition_two_singleton_one_zero_zero Polynomial.X le_rfl,
    by simp [wmaj_singleton, qBinomInt_def], Polynomial.X_ne_zero.symm⟩

/-- Empty partition of `0`. -/
@[expose] def lam0 : Nat.Partition 0 := Nat.Partition.ofSums 0 ∅ rfl

/-- Every partition of `0` equals `lam0`. -/
theorem eq_lam0 (lam : Nat.Partition 0) : lam = lam0 :=
  partsList_injective (by simp)

/-- Classification of partitions `lam : Nat.Partition n` with `remSeq 2 lam = []`,
`partDivCount 2 lam = 0`, and `sCellCount 2 lam = 0`: this holds if and only if `n = 0`. -/
theorem partition_two_nil_zero_zero_iff {n : ℕ} (lam : Nat.Partition n) :
    remSeq 2 lam = [] ∧ partDivCount 2 lam = 0 ∧ sCellCount 2 lam = 0 ↔ n = 0 := by
  constructor
  · rintro ⟨hrem, hr, _⟩
    have hcard := partDivCount_add_length_remSeq 2 lam
    rw [hr, hrem, List.length_nil, add_zero, ← length_partsList] at hcard
    exact (partsList_eq_nil_iff lam).mp (List.length_eq_zero_iff.mp hcard.symm)
  · rintro rfl
    have hcard : lam.parts.card = 0 := by rw [← length_partsList, partsList_zero]; rfl
    exact ⟨by rw [remSeq_def, partsList_zero]; rfl,
      by rw [partDivCount_eq_countP_partsList, partsList_zero]; rfl,
      by rw [sCellCount_eq_sum_range (by decide : 0 < 2), hcard, Finset.sum_range_zero]⟩

/-- Exact count of partitions of `n` with `remSeq 2 lam = []`, `partDivCount 2 lam = 0`, and
`sCellCount 2 lam = 0`. -/
theorem card_partition_two_nil_zero_zero (n : ℕ) :
    ((Finset.univ : Finset (Nat.Partition n)).filter fun lam ↦
      remSeq 2 lam = [] ∧ partDivCount 2 lam = 0 ∧ sCellCount 2 lam = 0).card =
      if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    have heq : ((Finset.univ : Finset (Nat.Partition 0)).filter fun lam ↦
        remSeq 2 lam = [] ∧ partDivCount 2 lam = 0 ∧ sCellCount 2 lam = 0) = {lam0} := by
      ext lam
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        partition_two_nil_zero_zero_iff, eq_lam0 lam]
    rw [heq]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro lam _ h; exact hn ((partition_two_nil_zero_zero_iff lam).mp h)

/-- No partition of any integer `n` has `remSeq 2 lam = []`, `partDivCount 2 lam = 0`, and
`sCellCount 2 lam = 1`. -/
theorem not_partition_two_nil_zero_one {n : ℕ} (lam : Nat.Partition n) :
    ¬ (remSeq 2 lam = [] ∧ partDivCount 2 lam = 0 ∧ sCellCount 2 lam = 1) := by
  rintro ⟨hrem, hr, hc⟩
  have hcard := partDivCount_add_length_remSeq 2 lam
  rw [hr, hrem, List.length_nil, add_zero, ← length_partsList] at hcard
  have hn0 : n = 0 := (partsList_eq_nil_iff lam).mp (List.length_eq_zero_iff.mp hcard.symm)
  subst hn0
  have hc0 := ((partition_two_nil_zero_zero_iff lam).mpr rfl).2.2
  omega

/-- Counterexample at `(s, rem, r, c) = (2, [], 0, 0)` (`m = 0`): the true generating function is
`1 : Polynomial ℚ`, whereas `qBinomInt` evaluates to `0 ≠ 1` and any `ℤ`-indexed extension `B`
vanishing at `k = -1` evaluates to `0 ≠ 1` at `Q = 1 : ℚ`. -/
theorem erratum_E1_zero_zero_zero :
    let q : Polynomial ℚ := Polynomial.X
    let Q : Polynomial ℚ := q ^ 2
    let rem : List ℕ := []
    let m : ℕ := rem.length
    let r : ℕ := 0
    let c : ℕ := 0
    (∑ n ∈ Finset.range 2,
      ∑ _lam ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun lam ↦
        remSeq 2 lam = rem ∧ partDivCount 2 lam = r ∧ sCellCount 2 lam = c), q ^ n = 1) ∧
    (qBinomInt Q ((r : ℤ) + m - 1) ((m : ℤ) - 1) * qBinomInt Q ((r : ℤ) + c + m - 2) c +
      Q ^ (m - 1) * (qBinomInt Q ((r : ℤ) + m) m *
        qBinomInt Q ((r : ℤ) + c + m - 2) ((c : ℤ) - 1)) = 0) ∧
    ((0 : Polynomial ℚ) ≠ 1) ∧
    (∀ B : ℤ → ℤ → ℚ, (∀ n, B n (-1) = 0) →
      B (-1) (-1) * B (-2) 0 + (1 : ℚ)⁻¹ * (B 0 0 * B (-2) (-1)) = 0 ∧ (0 : ℚ) ≠ 1) := by
  refine ⟨?_, ?_, zero_ne_one, fun B hB ↦ ⟨by simp [hB], zero_ne_one⟩⟩
  · simp_rw [Finset.sum_const, card_partition_two_nil_zero_zero]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · simp [qBinomInt_def]

/-- Companion counterexample at `(s, rem, r, c) = (2, [], 0, 1)` (`m = 0, r = 0, c = 1`): no
partition exists (true weight sum `0`), whereas any upper-negation extension `B : ℤ → ℤ → ℚ`
satisfying `B (-1) (-1) = 0`, `B 0 0 = 1`, and `B (-1) 0 = 1` evaluates at `Q = 1 : ℚ` to
`1 ≠ 0`. -/
theorem erratum_E1_zero_zero_one (N : ℕ) :
    (∑ n ∈ Finset.range N,
      ∑ _lam ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun lam ↦
        remSeq 2 lam = [] ∧ partDivCount 2 lam = 0 ∧ sCellCount 2 lam = 1), (1 : ℚ) = 0) ∧
    (∀ B : ℤ → ℤ → ℚ, B (-1) (-1) = 0 → B 0 0 = 1 → B (-1) 0 = 1 →
      (1 : ℚ) ^ (1 : ℤ) * (B (-1) (-1) * B (-1) 1 + (1 : ℚ) ^ (-1 : ℤ) * (B 0 0 * B (-1) 0)) = 1 ∧
        (1 : ℚ) ≠ 0) :=
  ⟨Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun lam hlam ↦
    absurd (Finset.mem_filter.mp hlam).2 (not_partition_two_nil_zero_one lam),
    fun _ h1 h2 h3 ↦ ⟨by simp [h1, h2, h3], one_ne_zero⟩⟩

/-! ### Empty-Remainder Witnesses (`Erratum E3`, `Theorem \ref{theogen}`, `rc.tex:921-934`) -/

/-- Every nonempty partition `lam : Nat.Partition n` (`0 < n`) with `remSeq s lam = []` (`0 < s`)
has `1 ≤ partDivCount s lam` and `1 ≤ sCellCount s lam`. -/
theorem sCellCount_pos_of_remSeq_eq_nil {s n : ℕ} (hs : 0 < s) (hn : 0 < n)
    {lam : Nat.Partition n} (hrem : remSeq s lam = []) :
    1 ≤ partDivCount s lam ∧ 1 ≤ sCellCount s lam := by
  have hne : partsList lam ≠ [] := fun h ↦ hn.ne' ((partsList_eq_nil_iff lam).mp h)
  have hlen_pos : 0 < (partsList lam).length := List.length_pos_iff.mpr hne
  have hk_lt : (partsList lam).length - 1 < (partsList lam).length := by omega
  have hp_mem : (partsList lam)[(partsList lam).length - 1] ∈ partsList lam :=
    List.getElem_mem hk_lt
  have hp_pos : 0 < (partsList lam)[(partsList lam).length - 1] := pos_of_mem_partsList hp_mem
  have hp_mod : (partsList lam)[(partsList lam).length - 1] % s = 0 := by
    by_contra hmod
    have hmem_rem : (partsList lam)[(partsList lam).length - 1] % s ∈ remSeq s lam := by
      rw [remSeq_def, List.mem_filter]
      exact ⟨List.mem_map_of_mem hp_mem, bne_iff_ne.mpr hmod⟩
    rw [hrem] at hmem_rem; exact List.not_mem_nil hmem_rem
  have hs_le_p : s ≤ (partsList lam)[(partsList lam).length - 1] :=
    Nat.le_of_dvd hp_pos (Nat.dvd_of_mod_eq_zero hp_mod)
  have hr_eq := remSeq_eq_nil_iff_partDivCount.mp hrem
  rw [← length_partsList] at hr_eq
  refine ⟨by omega, ?_⟩
  rw [sCellCount_eq_sum_range hs lam, ← length_partsList]
  let f : ℕ → ℕ := fun i ↦
    ((YoungDiagram.ofPartition lam).rowLen i - (YoungDiagram.ofPartition lam).rowLen (i + 1)) / s
  have hterm : 1 ≤ f ((partsList lam).length - 1) := by
    dsimp only [f]
    rw [show (partsList lam).length - 1 + 1 = (partsList lam).length by omega,
      rowLen_ofPartition_eq_getD_partsList, rowLen_ofPartition_eq_getD_partsList,
      List.getD_eq_getElem _ _ hk_lt, List.getD_eq_default _ _ le_rfl, Nat.sub_zero]
    exact (Nat.le_div_iff_mul_le hs).mpr (by rwa [one_mul])
  exact hterm.trans (Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr hk_lt))

/-- Concrete partition `(2) ⊢ 2`. -/
@[expose] def lam2 : Nat.Partition 2 := Nat.Partition.ofSums 2 {2} (by decide)

/-- Explicit unfolding of `lam2`. -/
theorem lam2_def : lam2 = Nat.Partition.ofSums 2 {2} (by decide) := rfl

@[simp, grind =] theorem partsList_lam2 : partsList lam2 = [2] := by
  rw [partsList_def, lam2_def]
  have hp : (Nat.Partition.ofSums 2 {2} (by decide)).parts = {2} := by simp
  rw [hp]; exact sort_ge_coe_list_eq (by decide)

/-- Among partitions of `2`, `remSeq 2 lam = []` holds if and only if `lam = lam2`, which has
`partDivCount 2 lam2 = 1` and `sCellCount 2 lam2 = 1`. -/
theorem partition_two_size_two_remSeq_nil_iff (lam : Nat.Partition 2) :
    (remSeq 2 lam = [] ↔ lam = lam2) ∧
      partDivCount 2 lam2 = 1 ∧ sCellCount 2 lam2 = 1 := by
  refine ⟨⟨fun hrem ↦ ?_, fun h ↦ by subst h; rw [remSeq_def, partsList_lam2]; decide⟩,
    by rw [partDivCount_eq_countP_partsList, partsList_lam2]; decide, ?_⟩
  · apply partsList_injective
    have hsum := sum_partsList lam
    have heven : ∀ x ∈ partsList lam, 2 ≤ x := fun x hx ↦ by
      have hx_pos := pos_of_mem_partsList hx
      by_contra! hlt
      have hx1 : x = 1 := by omega
      have hmem : (1 : ℕ) ∈ remSeq 2 lam := by
        rw [remSeq_def, List.mem_filter]
        exact ⟨List.mem_map.mpr ⟨1, hx1 ▸ hx, rfl⟩, by decide⟩
      rw [hrem] at hmem; exact List.not_mem_nil hmem
    rcases h : partsList lam with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp [h] at hsum
    · simp only [h, List.sum_cons, List.sum_nil, add_zero] at hsum
      rw [hsum, partsList_lam2]
    · have ha := heven a (by rw [h]; simp)
      have hb := heven b (by rw [h]; simp)
      simp only [h, List.sum_cons] at hsum; omega
  · rw [sCellCount_eq_sum_range (by decide : 0 < 2), ← length_partsList, partsList_lam2,
      List.length_singleton, Finset.sum_range_one, rowLen_ofPartition_eq_getD_partsList,
      rowLen_ofPartition_eq_getD_partsList, partsList_lam2]
    decide

/-- Exact bivariate `(R, C)` weight sum at `s = 2, n = 2` for empty remainder sequence `rem = []`:
equals `R * C` (no `R^1 C^0` term exists since `1 ≤ sCellCount 2 lam` whenever `n > 0`). -/
theorem sum_partition_two_size_two_remSeq_nil {A : Type*} [CommSemiring A] (R C : A) :
    ∑ lam ∈ (Finset.univ : Finset (Nat.Partition 2)).filter (fun lam ↦ remSeq 2 lam = []),
      R ^ partDivCount 2 lam * C ^ sCellCount 2 lam = R * C := by
  have heq : ((Finset.univ : Finset (Nat.Partition 2)).filter fun lam ↦ remSeq 2 lam = []) =
      {lam2} := by
    ext lam
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      (partition_two_size_two_remSeq_nil_iff lam).1]
  rcases (partition_two_size_two_remSeq_nil_iff lam2).2 with ⟨hr, hc⟩
  rw [heq, Finset.sum_singleton, hr, hc, pow_one, pow_one]

/-- Counterexample for empty remainder sequence `rem = []` (`m = 0`) at `s = 2` in
`Theorem \ref{theogen}` (`rc.tex:921-934`): the true `q^2` (`Q^1`) weight over
`{lam : Nat.Partition 2 | remSeq 2 lam = []}` is `R * C`, and the `n = 0` empty-partition weight is
`1`, whereas under `qBinomInt` (`0 ≤ k ≤ n`) every summand `i ≥ 0` has
`qBinomInt Q (i - 1) (-1) = 0`, contradicting the `n = 0` empty-partition weight `1`. -/
theorem erratum_E3_empty_rem :
    let R : Polynomial ℚ := Polynomial.X
    let C : Polynomial ℚ := 1
    (∑ lam ∈ (Finset.univ : Finset (Nat.Partition 2)).filter (fun lam ↦ remSeq 2 lam = []),
      R ^ partDivCount 2 lam * C ^ sCellCount 2 lam = R * C) ∧
    (∀ i : ℕ, qBinomInt (1 : ℚ) ((i : ℤ) - 1) ((0 : ℤ) - 1) = 0) ∧
    (∑ _lam ∈ (Finset.univ : Finset (Nat.Partition 0)).filter (fun lam ↦ remSeq 2 lam = []),
      (1 : ℚ) = 1) ∧
    ((0 : ℚ) ≠ 1) := by
  refine ⟨sum_partition_two_size_two_remSeq_nil _ _, fun i ↦ by simp [qBinomInt_def], ?_,
    zero_ne_one⟩
  have heq : ((Finset.univ : Finset (Nat.Partition 0)).filter fun lam ↦ remSeq 2 lam = []) =
      {lam0} := by
    ext lam
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, eq_lam0 lam]
    exact ⟨fun _ ↦ trivial, fun _ ↦ by rw [remSeq_def, partsList_zero]; rfl⟩
  rw [heq]; simp

/-! ### Compatibility Prose vs. Blow-Up Insertion (`Erratum E4`, `rc.tex:1103-1105`) -/

namespace RemainderDiagram

/-- Literal prose compatibility predicate: `D` has `rem.length` coloured cells, and at every weak
descent `rem[k - 1] ≥ rem[k]` (`0 < k`), the `k`-th coloured cell is yellow if and only if
`colouredRowsList[k - 1] + 1 = colouredRowsList[k]` (omitting the prohibition of yellow cells at
`k = 0` and at strict ascents `rem[k - 1] < rem[k]`). -/
@[expose] def IsProseCompatible (D : RemainderDiagram) (rem : List ℕ) : Prop :=
  D.coloured.card = rem.length ∧
    ∀ k (hk : k < D.colouredRowsList.length),
      0 < k → rem.getD (k - 1) 0 ≥ rem.getD k 0 →
        let r := D.colouredRowsList[k]
        ((r, D.interior.rowLen r) ∈ D.yellow ↔
          D.colouredRowsList.getD (k - 1) 0 + 1 = r)

/-- Explicit unfolding of `RemainderDiagram.IsProseCompatible`. -/
theorem isProseCompatible_def (D : RemainderDiagram) (rem : List ℕ) :
    D.IsProseCompatible rem ↔
      D.coloured.card = rem.length ∧
        ∀ k (hk : k < D.colouredRowsList.length),
          0 < k → rem.getD (k - 1) 0 ≥ rem.getD k 0 →
            let r := D.colouredRowsList[k]
            ((r, D.interior.rowLen r) ∈ D.yellow ↔
              D.colouredRowsList.getD (k - 1) 0 + 1 = r) := Iff.rfl

/-- Full compatibility (`IsCompatible`) implies prose compatibility (`IsProseCompatible`). -/
theorem IsCompatible.isProseCompatible {D : RemainderDiagram} {rem : List ℕ}
    (h : D.IsCompatible rem) : D.IsProseCompatible rem := by
  rcases (isCompatible_def D rem).mp h with ⟨hcard, hiff⟩
  refine ⟨hcard, fun k hk hk_pos hge ↦ ?_⟩
  have hk_iff := hiff k hk
  dsimp only at hk_iff ⊢
  rw [hk_iff]
  exact ⟨fun h' ↦ h'.2.2, fun hprev ↦ ⟨hk_pos, hge, hprev⟩⟩

end RemainderDiagram

/-- Two-row `1 × 2` interior Young diagram `[1, 1]` for the compatibility counterexample. -/
def erratumE4Interior : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun _ : Fin 2 ↦ 1) antitone_const

@[simp, grind =] theorem rowLen_erratumE4Interior (i : ℕ) :
    erratumE4Interior.rowLen i = if i < 2 then 1 else 0 := by
  dsimp only [erratumE4Interior]
  by_cases hi : i < 2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)

/-- Explicit remainder diagram `D` with `interior = [1, 1]`, `green = {(0, 1)}`, and
`yellow = {(1, 1)}`. -/
def erratumE4Diagram : RemainderDiagram where
  interior := erratumE4Interior
  green := {(0, 1)}
  yellow := {(1, 1)}
  green_mem_addables := by
    intro c hc; rw [Finset.mem_singleton.mp hc, isAddable_iff_rowLen]
    exact ⟨by simp, fun j hj ↦ by omega⟩
  yellow_notMem := by
    intro c hc; rw [Finset.mem_singleton.mp hc, mem_iff_lt_rowLen]; simp
  yellow_snd_eq_rowLen := by
    intro c hc; rw [Finset.mem_singleton.mp hc]; simp
  yellow_fst_pos := by
    intro c hc; rw [Finset.mem_singleton.mp hc]; decide
  yellow_prev_coloured := by
    intro c hc; rw [Finset.mem_singleton.mp hc]; simp
  green_yellow_disjoint := by decide

@[simp, grind =] theorem interior_erratumE4Diagram :
    erratumE4Diagram.interior = erratumE4Interior := by rfl

@[simp, grind =] theorem green_erratumE4Diagram :
    erratumE4Diagram.green = {(0, 1)} := by rfl

@[simp, grind =] theorem yellow_erratumE4Diagram :
    erratumE4Diagram.yellow = {(1, 1)} := by rfl

@[simp, grind =] theorem coloured_erratumE4Diagram :
    erratumE4Diagram.coloured = {(0, 1), (1, 1)} := by
  rw [RemainderDiagram.coloured_def, green_erratumE4Diagram, yellow_erratumE4Diagram]; decide

@[simp, grind =] theorem colouredRows_erratumE4Diagram :
    erratumE4Diagram.colouredRows = {0, 1} := by
  rw [RemainderDiagram.colouredRows_def, coloured_erratumE4Diagram]; decide

@[simp, grind =] theorem colouredRowsList_erratumE4Diagram :
    erratumE4Diagram.colouredRowsList = [0, 1] := by
  rw [RemainderDiagram.colouredRowsList_def, colouredRows_erratumE4Diagram]
  have htf : ({0, 1} : Finset ℕ) = ([0, 1] : List ℕ).toFinset := by decide
  rw [htf]
  exact (List.toFinset_sort (· ≤ ·) (by decide)).mpr (by decide)

@[simp, grind =] theorem colLen_zero_fullDiagram_erratumE4Diagram :
    erratumE4Diagram.fullDiagram.colLen 0 = 2 := by
  refine eq_of_forall_lt_iff fun i ↦ ?_
  rw [← mem_iff_lt_colLen, RemainderDiagram.mem_fullDiagram, interior_erratumE4Diagram,
    green_erratumE4Diagram, yellow_erratumE4Diagram, mem_iff_lt_rowLen, rowLen_erratumE4Interior]
  by_cases hi : i < 2 <;> simp [hi]

/-- `erratumE4Diagram` satisfies `IsProseCompatible [1, 2]` vacuously since `[1, 2]` has no weak
descent. -/
theorem isProseCompatible_erratumE4Diagram : erratumE4Diagram.IsProseCompatible [1, 2] := by
  rw [RemainderDiagram.isProseCompatible_def, coloured_erratumE4Diagram,
    colouredRowsList_erratumE4Diagram]
  refine ⟨by decide, fun k hk hk_pos hge ↦ ?_⟩
  have hk1 : k = 1 := by simp at hk; omega
  subst hk1; simp at hge

/-- `erratumE4Diagram` fails `IsRowCompatible [1, 2]`. -/
theorem not_isRowCompatible_erratumE4Diagram : ¬ erratumE4Diagram.IsRowCompatible [1, 2] := by
  rw [RemainderDiagram.isRowCompatible_def, colouredRowsList_erratumE4Diagram]
  intro h
  have h1 := h 1 (by decide)
  simp at h1

/-- `erratumE4Diagram` fails `IsCompatible [1, 2]`. -/
theorem not_isCompatible_erratumE4Diagram : ¬ erratumE4Diagram.IsCompatible [1, 2] := fun h ↦
  not_isRowCompatible_erratumE4Diagram fun k hk hy ↦ ((RemainderDiagram.isCompatible_def _ _).mp
    h).2 k hk |>.mp hy

/-- Complete witness for the prose compatibility omission at `s = 3`, `rem = [1, 2]`:
`erratumE4Diagram` satisfies `IsProseCompatible [1, 2]`, fails `IsRowCompatible [1, 2]` and
`IsCompatible [1, 2]`, yields non-antitone row lengths `[4, 5]` under $3$-blow-up insertion, and
is not in the image of `RemainderDiagram.ofPartition 3` on any partition with remainder sequence
`[1, 2]`. -/
theorem erratum_E4_incompatibility :
    let f : Fin (erratumE4Diagram.fullDiagram.colLen 0) → ℕ :=
      fun i ↦ 3 * erratumE4Diagram.interior.rowLen i + erratumE4Diagram.rowRem [1, 2] i
    erratumE4Diagram.IsProseCompatible [1, 2] ∧
    ¬ erratumE4Diagram.IsRowCompatible [1, 2] ∧
    ¬ erratumE4Diagram.IsCompatible [1, 2] ∧
    (f ⟨0, by simp⟩ = 4 ∧ f ⟨1, by simp⟩ = 5 ∧ ¬ Antitone f) ∧
    (∀ {n : ℕ} (lam : Nat.Partition n), remSeq 3 lam = [1, 2] →
      RemainderDiagram.ofPartition 3 lam ≠ erratumE4Diagram) := by
  dsimp only
  refine ⟨isProseCompatible_erratumE4Diagram, not_isRowCompatible_erratumE4Diagram,
    not_isCompatible_erratumE4Diagram, ?_, fun lam hrem hD ↦ ?_⟩
  · have hr0 : erratumE4Diagram.rowRem [1, 2] 0 = 1 := by
      simpa [colouredRowsList_erratumE4Diagram] using
        erratumE4Diagram.rowRem_colouredRowsList_getElem [1, 2]
          (k := 0) (by rw [colouredRowsList_erratumE4Diagram]; decide)
    have hr1 : erratumE4Diagram.rowRem [1, 2] 1 = 2 := by
      simpa [colouredRowsList_erratumE4Diagram] using
        erratumE4Diagram.rowRem_colouredRowsList_getElem [1, 2]
          (k := 1) (by rw [colouredRowsList_erratumE4Diagram]; decide)
    have hf0 : 3 * erratumE4Diagram.interior.rowLen 0 + erratumE4Diagram.rowRem [1, 2] 0 = 4 := by
      simp [hr0]
    have hf1 : 3 * erratumE4Diagram.interior.rowLen 1 + erratumE4Diagram.rowRem [1, 2] 1 = 5 := by
      simp [hr1]
    refine ⟨hf0, hf1, fun hanti ↦ ?_⟩
    have hle := @hanti ⟨0, by simp⟩ ⟨1, by simp⟩ (by rw [Fin.le_def]; decide)
    dsimp only at hle; rw [hf0, hf1] at hle; omega
  · have hcompat := RemainderDiagram.isCompatible_ofPartition 3 lam
    rw [hrem, hD] at hcompat
    exact not_isCompatible_erratumE4Diagram hcompat

end Papers.arxiv_2407_16043
