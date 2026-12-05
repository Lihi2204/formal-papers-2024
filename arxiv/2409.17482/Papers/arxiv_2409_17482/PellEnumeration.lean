module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, "On a conjecture about pattern
   avoidance of cycle permutations", arXiv:2409.17482, https://arxiv.org/abs/2409.17482v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Papers.arxiv_2409_17482.Lemma24
public import Papers.arxiv_2409_17482.ShiftBijections

/-!
# Pell Enumeration of `A°_n(2431; 1324)` (Theorem 1.2 and Conjecture 1.1)

Proves the main theorem of Pan (`arXiv:2409.17482v1`), settling the conjecture of Archer, Borsh,
Bridges, Graves, and Jeske that $|\mathcal{A}^\circ_n(2431; 1324)| = P_{n-1}$ is the
`(n - 1)`-st Pell number for every positive integer `n`.

## Main declarations

- `Papers.arxiv_2409_17482.card_cyclicAvoids2431_1324_one`,
  `Papers.arxiv_2409_17482.card_cyclicAvoids2431_1324_two`,
  `Papers.arxiv_2409_17482.card_cyclicAvoids2431_1324_three`,
  `Papers.arxiv_2409_17482.card_cyclicAvoids2431_1324_four`: the base-case counts
  `0, 1, 2, 5` for `n = 1, 2, 3, 4`.
- `Papers.arxiv_2409_17482.card_cyclicAvoids2431_1324_recurrence`: the Section 2 Pell
  recurrence $|\mathcal{A}^\circ_n(2431; 1324)| = 2|\mathcal{A}^\circ_{n-1}(2431; 1324)| +
  |\mathcal{A}^\circ_{n-2}(2431; 1324)|$ for all `n ≥ 5`.
- `card_cyclicAvoids2431_1324_eq_pell`: **Theorem 1.2**, $|\mathcal{A}^\circ_n(2431; 1324)| =
  \mathrm{Nat.pell}(n - 1)$ for all
  `1 ≤ n`.
- `Papers.arxiv_2409_17482.archerCycleAvoidancePellConjecture`,
  `archerCycleAvoidancePellConjecture_holds`: **Conjecture 1.1** and its unconditional proof.

## Source correspondence

`main.tex` (`arXiv:2409.17482v1`):
- Conjecture 1.1: `archerCycleAvoidancePellConjecture`,
  `archerCycleAvoidancePellConjecture_holds`.
- Theorem 1.2: `card_cyclicAvoids2431_1324_eq_pell`.
- Section 2 base cases (`n = 1, 2, 3, 4`): `card_cyclicAvoids2431_1324_one`,
  `card_cyclicAvoids2431_1324_two`, `card_cyclicAvoids2431_1324_three`,
  `card_cyclicAvoids2431_1324_four`.
- Section 2 Pell recurrence (`n ≥ 5`): `card_cyclicAvoids2431_1324_recurrence`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_17482

open Equiv Equiv.Perm

private lemma cyclicAvoidsFinset_eq_fullCycles_of_lt {n : ℕ} {σ τ : PatternPerm}
    (hσ : n < σ.size) (hτ : n < τ.size) :
    cyclicAvoidsFinset n σ τ = fullCycles n := by
  ext π
  simp only [mem_cyclicAvoidsFinset, mem_fullCycles, isCycleAvoidingAll_def]
  refine ⟨fun ⟨hn, hcyc, _⟩ ↦ ⟨hn, hcyc⟩,
    fun ⟨hn, hcyc⟩ ↦ ⟨hn, hcyc, π.avoidsPattern_of_lt hσ,
      fun a ↦ (π.cycleFormPerm hcyc a).avoidsPattern_of_lt hτ⟩⟩

section BaseCases

/-- Base case `n = 1`: `|A°_1(2431; 1324)| = 0`. -/
theorem card_cyclicAvoids2431_1324_one :
    (cyclicAvoidsFinset 1 PatternPerm.perm2431 PatternPerm.perm1324).card = 0 := by
  simp

/-- Base case `n = 2`: `|A°_2(2431; 1324)| = 1`. -/
theorem card_cyclicAvoids2431_1324_two :
    (cyclicAvoidsFinset 2 PatternPerm.perm2431 PatternPerm.perm1324).card = 1 := by
  rw [cyclicAvoidsFinset_eq_fullCycles_of_lt
    (by rw [PatternPerm.size_perm2431]; omega)
    (by rw [PatternPerm.size_perm1324]; omega), card_fullCycles]
  simp

/-- Base case `n = 3`: `|A°_3(2431; 1324)| = 2`. -/
theorem card_cyclicAvoids2431_1324_three :
    (cyclicAvoidsFinset 3 PatternPerm.perm2431 PatternPerm.perm1324).card = 2 := by
  rw [cyclicAvoidsFinset_eq_fullCycles_of_lt
    (by rw [PatternPerm.size_perm2431]; omega)
    (by rw [PatternPerm.size_perm1324]; omega), card_fullCycles]
  simp

/-- Base case `n = 4`: `|A°_4(2431; 1324)| = 5`. -/
theorem card_cyclicAvoids2431_1324_four :
    (cyclicAvoidsFinset 4 PatternPerm.perm2431 PatternPerm.perm1324).card = 5 := by
  have hsub : cyclicAvoidsFinset 4 PatternPerm.perm2431 PatternPerm.perm1324 =
      (fullCycles 4).filter
        (fun π ↦ π.IsCycleAvoidingAll PatternPerm.perm2431 PatternPerm.perm1324) := by
    ext π
    simp only [mem_cyclicAvoidsFinset, Finset.mem_filter, mem_fullCycles]
    exact ⟨fun h ↦ ⟨⟨by omega, h.isFullCycle⟩, h⟩, fun ⟨_, h⟩ ↦ h⟩
  rw [hsub, ← Fintype.card_coe]
  have hcard : Fintype.card
      ↥((fullCycles 4).filter
        fun π ↦ π.IsCycleAvoidingAll PatternPerm.perm2431 PatternPerm.perm1324) =
      (Finset.univ.filter fun e : Perm (Fin 3) ↦
        ((fullCyclesEquivPerm 2).symm e : Perm (Fin 4)).IsCycleAvoidingAll
          PatternPerm.perm2431 PatternPerm.perm1324).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨π, hπ⟩ ↦
          ⟨fullCyclesEquivPerm 2 ⟨π, (Finset.mem_filter.mp hπ).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa only [Equiv.symm_apply_apply] using (Finset.mem_filter.mp hπ).2⟩⟩
        invFun := fun ⟨e, he⟩ ↦
          let π := (fullCyclesEquivPerm 2).symm e
          ⟨π.1, Finset.mem_filter.mpr ⟨π.2, (Finset.mem_filter.mp he).2⟩⟩
        left_inv := by
          intro ⟨π, hπ⟩
          apply Subtype.ext
          dsimp only
          exact congrArg Subtype.val
            ((fullCyclesEquivPerm 2).symm_apply_apply ⟨π, (Finset.mem_filter.mp hπ).1⟩)
        right_inv := by
          intro ⟨e, _⟩
          exact Subtype.ext ((fullCyclesEquivPerm 2).apply_symm_apply e) }
  rw [hcard]
  decide

end BaseCases

section RecurrenceAndMain

private lemma sum_Icc_shift_pred (n : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.Icc 3 n, f (j - 1) = ∑ k ∈ Finset.Icc 2 (n - 1), f k := by
  refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨h3, hjn⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    rcases Finset.mem_Icc.mp hj₁ with ⟨h1, _⟩
    rcases Finset.mem_Icc.mp hj₂ with ⟨h2, _⟩
    omega
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk2, hkn⟩
    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
  · intro _ _; rfl

private lemma card_cyclicAvoids_eq_atTwo_add_sum {n : ℕ} (hn : 4 ≤ n) :
    (cyclicAvoidsFinset n PatternPerm.perm2431 PatternPerm.perm1324).card =
      (cyclicAvoidsAtTwo n PatternPerm.perm2431 PatternPerm.perm1324 2).card +
        ∑ k ∈ Finset.Icc 2 (n - 1),
          (cyclicAvoidsFinset k PatternPerm.perm2431 PatternPerm.perm1324).card := by
  rw [sum_card_cyclicAvoidsAtTwo (by omega : 2 ≤ n)]
  have hIcc : Finset.Icc 2 n = insert 2 (Finset.Icc 3 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : (2 : ℕ) ∉ Finset.Icc 3 n := by simp
  rw [hIcc, Finset.sum_insert hnotmem, ← sum_Icc_shift_pred n]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases Finset.mem_Icc.mp hj with ⟨hj3, hjn⟩
  exact card_cyclicAvoidsAtTwo_eq hn hj3 hjn

private lemma card_cyclicAvoidsAtTwo_two_rec {n : ℕ} (hn : 5 ≤ n) :
    (cyclicAvoidsAtTwo n PatternPerm.perm2431 PatternPerm.perm1324 2).card =
      (cyclicAvoidsAtTwo (n - 1) PatternPerm.perm2431 PatternPerm.perm1324 2).card +
        (cyclicAvoidsFinset (n - 2) PatternPerm.perm2431 PatternPerm.perm1324).card := by
  rw [sum_card_cyclicAvoidsAtTwoAtThree (by omega : 3 ≤ n)]
  have h3_mem : (3 : ℕ) ∈ Finset.Icc 3 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hn_mem : n ∈ (Finset.Icc 3 n).erase 3 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  rw [← Finset.add_sum_erase (Finset.Icc 3 n) _ h3_mem,
    ← Finset.add_sum_erase ((Finset.Icc 3 n).erase 3) _ hn_mem]
  have hmid_zero : ∑ j ∈ ((Finset.Icc 3 n).erase 3).erase n,
      (cyclicAvoidsAtTwoAtThree n PatternPerm.perm2431 PatternPerm.perm1324 j).card = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 := Finset.mem_erase.mp hj
    have hj2 := Finset.mem_erase.mp hj1.2
    rcases Finset.mem_Icc.mp hj2.2 with ⟨hj3, hjn⟩
    rw [cyclicAvoidsAtTwoAtThree_eq_empty hn (by omega) (by omega), Finset.card_empty]
  rw [hmid_zero, add_zero, card_cyclicAvoidsAtTwoAtThree_start hn,
    card_cyclicAvoidsAtTwoAtThree_end hn]

/-- **Section 2 Pell recurrence**: For all `n ≥ 5`,
`|\mathcal{A}^\circ_n(2431; 1324)| = 2 |\mathcal{A}^\circ_{n-1}(2431; 1324)| +
|\mathcal{A}^\circ_{n-2}(2431; 1324)|`. -/
theorem card_cyclicAvoids2431_1324_recurrence {n : ℕ} (hn : 5 ≤ n) :
    (cyclicAvoidsFinset n PatternPerm.perm2431 PatternPerm.perm1324).card =
      2 * (cyclicAvoidsFinset (n - 1) PatternPerm.perm2431 PatternPerm.perm1324).card +
        (cyclicAvoidsFinset (n - 2) PatternPerm.perm2431 PatternPerm.perm1324).card := by
  have hAn := card_cyclicAvoids_eq_atTwo_add_sum (by omega : 4 ≤ n)
  have hAn1 := card_cyclicAvoids_eq_atTwo_add_sum (by omega : 4 ≤ n - 1)
  have hIcc : Finset.Icc 2 (n - 1) = insert (n - 1) (Finset.Icc 2 (n - 2)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : n - 1 ∉ Finset.Icc 2 (n - 2) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnotmem] at hAn
  rw [show (n - 1) - 1 = n - 2 by omega] at hAn1
  have hBn := card_cyclicAvoidsAtTwo_two_rec hn
  omega

/-- **Theorem 1.2**: For every positive integer `n`,
$|\mathcal{A}^\circ_n(2431; 1324)|$ equals the `(n - 1)`-st Pell number `Nat.pell (n - 1)`. -/
theorem card_cyclicAvoids2431_1324_eq_pell {n : ℕ} (hn : 1 ≤ n) :
    (cyclicAvoidsFinset n PatternPerm.perm2431 PatternPerm.perm1324).card = Nat.pell (n - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n) with
      rfl | rfl | rfl | rfl | hn5
    · exact card_cyclicAvoids2431_1324_one
    · exact card_cyclicAvoids2431_1324_two
    · exact card_cyclicAvoids2431_1324_three
    · exact card_cyclicAvoids2431_1324_four
    · rw [card_cyclicAvoids2431_1324_recurrence hn5,
        ih (n - 1) (by omega) (by omega), ih (n - 2) (by omega) (by omega)]
      have hidx : n - 1 = (n - 3) + 2 := by omega
      rw [hidx, Nat.pell_add_two]
      simp [show (n - 3) + 1 = n - 2 by omega, show n - 2 - 1 = n - 3 by omega]

/-- **Conjecture 1.1**: The conjecture of Archer, Borsh, Bridges, Graves, and
Jeske stating that $|\mathcal{A}^\circ_n(2431; 1324)|$ is the `(n - 1)`-st Pell number for
every positive integer `n`. -/
@[expose] def archerCycleAvoidancePellConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (cyclicAvoidsFinset n PatternPerm.perm2431 PatternPerm.perm1324).card = Nat.pell (n - 1)

theorem archerCycleAvoidancePellConjecture_def :
    archerCycleAvoidancePellConjecture ↔
      ∀ n : ℕ, 1 ≤ n →
        (cyclicAvoidsFinset n PatternPerm.perm2431 PatternPerm.perm1324).card = Nat.pell (n - 1) :=
  Iff.rfl

/-- Positive resolution of **Conjecture 1.1** via Theorem 1.2. -/
theorem archerCycleAvoidancePellConjecture_holds : archerCycleAvoidancePellConjecture :=
  fun _ hn ↦ card_cyclicAvoids2431_1324_eq_pell hn

end RecurrenceAndMain

end Papers.arxiv_2409_17482
