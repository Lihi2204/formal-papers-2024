module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Cera Da Conceição, "Multinomial
   Catalan Numbers and Lucas Analogues", arXiv:2410.04857 (v1), https://arxiv.org/abs/2410.04857
   (J. Integer Sequences 26 (2023) Article 23.9.7). Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.LehmerSequence.BiluHanrotVoutierExt
public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Papers.arxiv_2410_04857.LowOrderMultiCatalan
public import Papers.arxiv_2410_04857.MultiCatalanSix

import Mathlib.Tactic.NormNum.Prime

/-!
# Classification of Multi-Catalan Lucas Sequences and Asymptotic Density Conjecture

This module completes Section 6 (`\label{Section6}`, `main.tex` lines 968–1031) and the primitive
divisor statement (`main.tex` lines 573–575) of Joaquim Cera Da Conceição, *"Multinomial Catalan
Numbers and Lucas Analogues"* (`arXiv:2410.04857v1`), combining the $l \in \{2, 3, 4\}$
classification (`LowOrderMultiCatalan`), the $l = 6$ classification (`MultiCatalanSix`), and the
Bilu–Hanrot–Voutier sporadic defective theorem (`LucasSequence.biluHanrotVoutier_defective`) to
prove the complete all-$l$ classification and state Conjecture 28 alongside the
unconditional density-one special cases.

## Main declarations

- `Papers.arxiv_2410_04857.not_isDefective_of_gt_thirty`: non-defectiveness of $\Delta$-regular
  Lucas sequences for $n > 30$.
- `Papers.arxiv_2410_04857.isMultiCatalan_iff_isTableCMultiCatalan_or_four`,
  `Papers.arxiv_2410_04857.isMultiCatalan_iff_isTableCMultiCatalanPos_or_four`,
  `Papers.arxiv_2410_04857.isMultiCatalan_iff_isTableCMultiCatalan_of_ne_four`,
  `Papers.arxiv_2410_04857.isMultiCatalan_iff_isTableCMultiCatalanPos_of_ne_four`,
  `Papers.arxiv_2410_04857.lucasnomialCatalan_int_of_ge_of_isMultiCatalan`: complete sharp
  classification of multi-Catalan $\Delta$-regular Lucas sequences for all $l \ge 2$ and
  integrality for all $n \ge l$.
- `Papers.arxiv_2410_04857.LucasnomialCatalanAlmostAllIntegralConjecture`,
  `Papers.arxiv_2410_04857.hasAsymptoticDensity_int_of_isMultiCatalan`,
  `Papers.arxiv_2410_04857.hasAsymptoticDensity_one_lucasnomialCatalan_one`,
  `Papers.arxiv_2410_04857.hasAsymptoticDensity_one_of_isTableCMultiCatalan`,
  `Papers.arxiv_2410_04857.fib_section6_witness`,
  `Papers.arxiv_2410_04857.tableB_five_witness`: asymptotic density-one conjecture, proved
  density-one families under standard Lean axioms, Fibonacci $l = 6, 7$ witness, and Table B
  $n = 5$ errata witness.

## Source correspondence

- Primitive divisor theorem (`main.tex` lines 573–575): `not_isDefective_of_gt_thirty`.
- `\label{TheTHM}` (`main.tex` lines 968–1018): `isMultiCatalan_iff_isTableCMultiCatalan_or_four`
  through `lucasnomialCatalan_int_of_ge_of_isMultiCatalan`.
- Conjecture 28 (`main.tex` lines 1026–1028): `LucasnomialCatalanAlmostAllIntegralConjecture`,
  `hasAsymptoticDensity_int_of_isMultiCatalan`, `hasAsymptoticDensity_one_lucasnomialCatalan_one`,
  `hasAsymptoticDensity_one_of_isTableCMultiCatalan`, `fib_section6_witness`.
- Appendix Table B (`\label{TableB}`, `main.tex` lines 1120–1122): `tableB_five_witness`.

## Formalization Notes

- In `arXiv:2410.04857v1` (`main.tex` lines 991–995 and Table 3 `\label{TableC}`, line 1150), case
  (1) ($l = 4$) of `\label{TheTHM}` overlooks the $P = \pm 2$, odd-$Q$ possibility
  $2 \mid P^2 - 2 Q$, omitting the valid $\Delta$-regular $4$-multi-Catalan pairs $U(\pm 2, 3)$ and
  $U(\pm 2, 5)$ (`isMultiCatalan_iff_isTableCMultiCatalan_or_four`).
- In Table 2 (`\label{TableB}`, `main.tex` lines 1120–1122), the $n = 5$ sporadic defective pairs
  $(12, 55)$ and $(12, 377)$ from Table 1 (`\label{TableA}`, line 1056) are misprinted as $(2, 55)$
  and $(2, 277)$; at $l = 5$ they are eliminated via $(p, \rho_U(p)) = (17, 4)$ and $(61, 4)$
  (`tableB_five_witness`, `isMultiCatalan_iff_isTableCMultiCatalan_or_four`).
-/

public section

namespace Papers.arxiv_2410_04857

/-- No $\Delta$-regular Lucas sequence $U(P, Q)$ is $n$-defective for $n > 30$. -/
theorem not_isDefective_of_gt_thirty {P Q : ℤ} (hU : LucasSequence.IsDeltaRegular P Q)
    {n : ℕ} (hn : 30 < n) : ¬ LucasSequence.IsDefective P Q n :=
  hU.not_isDefective_of_gt_thirty hn

private lemma isMultiCatalan_ge_five_ne_six_aux {P Q : ℤ}
    (hU : LucasSequence.IsDeltaRegular P Q) (hP : 0 < P) {l : ℕ} (hl5 : 5 ≤ l) (hl6 : l ≠ 6)
    (hmc : IsMultiCatalan P Q l) : IsTableCMultiCatalanPos l P Q := by
  have hnd := hU.1.1
  have hdef_or : LucasSequence.IsDefective P Q l ∨
      (3 < l - 1 ∧ (l - 1).Prime ∧ lucasRank P Q (l - 1) = l ∧
        LucasSequence.IsDefective P Q (l - 1)) := by
    by_cases hpr : (l - 1).Prime
    · by_cases hrank : lucasRank P Q (l - 1) = l
      · have hl4' : 3 < l - 1 := by
          have : l - 1 ≠ 2 := by omega
          have : l - 1 ≠ 3 := by omega
          omega
        exact Or.inr ⟨hl4', hpr, hrank,
          isDefective_pred_of_isMultiCatalan hU (by omega) hmc hpr hl4' hrank⟩
      · exact Or.inl (isDefective_of_isMultiCatalan hU (by omega) hmc (Or.inr hrank))
    · exact Or.inl (isDefective_of_isMultiCatalan hU (by omega) hmc (Or.inl hpr))
  rcases hdef_or with hdef | ⟨hl4', hpr, hrank, hdef_pred⟩
  · have hle30 : l ≤ 30 := by
      by_contra! hgt; exact hU.not_isDefective_of_gt_thirty hgt hdef
    have hspor := LucasSequence.biluHanrotVoutier_defective hU hl5 hl6 hdef
    rw [Int.natAbs_of_nonneg hP.le] at hspor
    rcases hspor with
        ⟨rfl, h5⟩ | ⟨rfl, h7⟩ | ⟨rfl, h8⟩ | ⟨rfl, h10⟩ | ⟨rfl, h12⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp
      · simp
      · exact False.elim (not_isMultiCatalan_by_witness hnd 7 4 5 (by decide) (by decide) hmc)
      · exact False.elim (not_isMultiCatalan_by_witness hnd 7 3 5 (by decide) (by decide) hmc)
      · exact False.elim (not_isMultiCatalan_by_witness hnd 17 4 5 (by decide) (by decide) hmc)
      · exact False.elim (not_isMultiCatalan_by_witness hnd 61 4 5 (by decide) (by decide) hmc)
    · rcases h7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · exact False.elim (not_isMultiCatalan_by_witness hnd 11 5 7 (by decide) (by decide) hmc)
    · rcases h8 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · exact False.elim (not_isMultiCatalan_by_witness hnd 17 6 8 (by decide) (by decide) hmc)
    · rcases h10 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (not_isMultiCatalan_by_witness hnd 73 9 10 (by decide) (by decide) hmc)
      · exact False.elim (not_isMultiCatalan_by_witness hnd 19 9 10 (by decide) (by decide) hmc)
      · exact False.elim (not_isMultiCatalan_by_witness hnd 31 8 10 (by decide) (by decide) hmc)
    · rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (not_isMultiCatalan_by_witness hnd 89 11 12 (by decide) (by decide) hmc)
      · exact False.elim (not_isMultiCatalan_by_witness hnd 17 9 12 (by decide) (by decide) hmc)
      · exact False.elim (not_isMultiCatalan_by_witness hnd 23 11 12 (by decide) (by decide) hmc)
      · exact False.elim (not_isMultiCatalan_by_witness hnd 43 11 12 (by decide) (by decide) hmc)
      · exact False.elim (not_isMultiCatalan_by_witness hnd 71 9 12 (by decide) (by decide) hmc)
      · exact False.elim (not_isMultiCatalan_by_witness hnd 43 11 12 (by decide) (by decide) hmc)
    · exact False.elim (not_isMultiCatalan_by_witness hnd 17 9 13 (by decide) (by decide) hmc)
    · exact False.elim (not_isMultiCatalan_by_witness hnd 31 16 18 (by decide) (by decide) hmc)
    · exact False.elim (not_isMultiCatalan_by_witness hnd 271 17 30 (by norm_num)
        ⟨by decide, by decide, by decide, by decide, fun k hk ↦ by
          obtain ⟨hk1, hk17⟩ := Finset.mem_Ico.mp hk
          interval_cases k <;> decide,
          by decide, by decide⟩ hmc)
  · have hle31 : l ≤ 31 := by
      by_contra! hgt; exact hU.not_isDefective_of_gt_thirty (by omega) hdef_pred
    have hl_cases : l = 8 ∨ l = 14 := by
      have hl5' : l ≠ 5 := fun h ↦ absurd (h ▸ hpr) (by decide)
      have hl7 : l ≠ 7 := fun h ↦ absurd (h ▸ hpr) (by decide)
      have hspor := LucasSequence.biluHanrotVoutier_defective hU (by omega) (by omega) hdef_pred
      rcases hspor with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        (try exact absurd (h ▸ hpr) (by decide)) <;> omega
    rcases hl_cases with rfl | rfl
    · have hspor := LucasSequence.biluHanrotVoutier_defective hU (by decide) (by decide) hdef_pred
      rw [Int.natAbs_of_nonneg hP.le] at hspor
      rcases LucasSequence.isSporadicDefective_seven.mp hspor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · exact False.elim (not_isMultiCatalan_by_witness hnd 11 5 8 (by decide) (by decide) hmc)
    · have hspor := LucasSequence.biluHanrotVoutier_defective hU (by decide) (by decide) hdef_pred
      rw [Int.natAbs_of_nonneg hP.le] at hspor
      rcases LucasSequence.isSporadicDefective_thirteen.mp hspor with ⟨rfl, rfl⟩
      exact False.elim (not_isMultiCatalan_by_witness hnd 17 9 14 (by decide) (by decide) hmc)

/-- Complete sign-invariant classification of multi-Catalan $\Delta$-regular Lucas sequences for all
$l \ge 2$: `IsMultiCatalan P Q l` holds if and only if either `(P, Q, l)` belongs to the parameter
table `IsTableCMultiCatalan l P Q` or `l = 4`, $|P| = 2$, and $Q \in \{3, 5\}$. -/
theorem isMultiCatalan_iff_isTableCMultiCatalan_or_four {P Q : ℤ} {l : ℕ}
    (hU : LucasSequence.IsDeltaRegular P Q) (hl : 2 ≤ l) :
    IsMultiCatalan P Q l ↔
      IsTableCMultiCatalan l P Q ∨ (l = 4 ∧ P.natAbs = 2 ∧ (Q = 3 ∨ Q = 5)) := by
  by_cases hl2 : l = 2
  · subst hl2; rw [isMultiCatalan_two_iff hU]; simp
  · by_cases hl3 : l = 3
    · subst hl3; rw [isMultiCatalan_three_iff hU]; simp
    · by_cases hl4 : l = 4
      · subst hl4; rw [isMultiCatalan_four_iff hU]; simp
      · by_cases hl6 : l = 6
        · subst hl6
          rw [isMultiCatalan_six_iff hU, isTableCMultiCatalan_iff, isTableCMultiCatalanPos_six]
          simp only [show ¬ (6 : ℕ) = 4 by decide, false_and, or_false]
          omega
        · have hl5 : 5 ≤ l := by omega
          refine ⟨fun hmc ↦ Or.inl ?_, fun h ↦ ?_⟩
          · rw [isTableCMultiCatalan_iff]
            rcases lt_trichotomy P 0 with hneg | rfl | hgt
            · have hU' := LucasSequence.isDeltaRegular_neg_left.mpr hU
              have h := isMultiCatalan_ge_five_ne_six_aux hU' (by omega) hl5 hl6
                ((isMultiCatalan_neg_left hU.1.1 l).mpr hmc)
              rwa [show (P.natAbs : ℤ) = -P by omega]
            · exact absurd rfl hU.1.1.1
            · have h := isMultiCatalan_ge_five_ne_six_aux hU hgt hl5 hl6 hmc
              rwa [Int.natAbs_of_nonneg hgt.le]
          · rcases h with hC | ⟨rfl, _⟩
            · exact isMultiCatalan_of_isTableCMultiCatalan hU hl hC
            · exact absurd rfl hl4

/-- Positive-$P$ classification of multi-Catalan $\Delta$-regular Lucas sequences for all
$l \ge 2$. -/
theorem isMultiCatalan_iff_isTableCMultiCatalanPos_or_four {P Q : ℤ} {l : ℕ}
    (hU : LucasSequence.IsDeltaRegular P Q) (hP : 0 < P) (hl : 2 ≤ l) :
    IsMultiCatalan P Q l ↔
      IsTableCMultiCatalanPos l P Q ∨ (l = 4 ∧ P = 2 ∧ (Q = 3 ∨ Q = 5)) := by
  rw [isMultiCatalan_iff_isTableCMultiCatalan_or_four hU hl, isTableCMultiCatalan_of_pos hP]
  have h2 : P.natAbs = 2 ↔ P = 2 := by omega
  rw [h2]

/-- For every $l \ge 2$ with $l \ne 4$, `IsMultiCatalan P Q l` is equivalent to
`IsTableCMultiCatalan l P Q`. -/
theorem isMultiCatalan_iff_isTableCMultiCatalan_of_ne_four {P Q : ℤ} {l : ℕ}
    (hU : LucasSequence.IsDeltaRegular P Q) (hl : 2 ≤ l) (hl4 : l ≠ 4) :
    IsMultiCatalan P Q l ↔ IsTableCMultiCatalan l P Q := by
  rw [isMultiCatalan_iff_isTableCMultiCatalan_or_four hU hl]
  simp [hl4]

/-- Positive-$P$ classification for all $l \ge 2$ with $l \ne 4$. -/
theorem isMultiCatalan_iff_isTableCMultiCatalanPos_of_ne_four {P Q : ℤ} {l : ℕ}
    (hU : LucasSequence.IsDeltaRegular P Q) (hP : 0 < P) (hl : 2 ≤ l) (hl4 : l ≠ 4) :
    IsMultiCatalan P Q l ↔ IsTableCMultiCatalanPos l P Q := by
  rw [isMultiCatalan_iff_isTableCMultiCatalan_of_ne_four hU hl hl4,
    isTableCMultiCatalan_of_pos hP]

/-- For every multi-Catalan $\Delta$-regular Lucas pair $(P, Q)$ with $l \ge 1$, every term
$C_{U,l}(n)$ with $n \ge l$ is an integer. -/
theorem lucasnomialCatalan_int_of_ge_of_isMultiCatalan {P Q : ℤ} {l n : ℕ}
    (hU : LucasSequence.IsDeltaRegular P Q) (hl : 1 ≤ l) (hmc : IsMultiCatalan P Q l)
    (hln : l ≤ n) :
    ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q l n := by
  rcases eq_or_lt_of_le hl with rfl | hl2
  · exact lucasnomialCatalan_one_int hU.1 n
  · rcases (isMultiCatalan_iff_isTableCMultiCatalan_or_four hU hl2).mp hmc with hC | ⟨rfl, hP, hQ⟩
    · exact lucasnomialCatalan_int_of_ge hU hl2 hC hln
    · exact (lucasnomialCatalan_four_two_three_five_int_iff hP hQ n).mpr ⟨by omega, by omega⟩

/-- The asymptotic density-one conjecture for Lucasnomial Catalan numbers: for every
$\Delta$-regular Lucas sequence $U(P, Q)$ and every integer $l \ge 1$, the set of $n \ge 1$ for
which $C_{U,l}(n) \in \mathbb{Z}$ has asymptotic natural density $1$. -/
def LucasnomialCatalanAlmostAllIntegralConjecture : Prop :=
  ∀ (P Q : ℤ) (l : ℕ), LucasSequence.IsDeltaRegular P Q → 1 ≤ l →
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 1 ≤ n ∧ ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q l n} 1

theorem lucasnomialCatalanAlmostAllIntegralConjecture_def :
    LucasnomialCatalanAlmostAllIntegralConjecture =
      (∀ (P Q : ℤ) (l : ℕ), LucasSequence.IsDeltaRegular P Q → 1 ≤ l →
        ProbabilityTheory.HasAsymptoticDensity
          {n : ℕ | 1 ≤ n ∧ ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q l n} 1) := by
  unfold LucasnomialCatalanAlmostAllIntegralConjecture; rfl

@[simp]
theorem lucasnomialCatalanAlmostAllIntegralConjecture_iff :
    LucasnomialCatalanAlmostAllIntegralConjecture ↔
      ∀ (P Q : ℤ) (l : ℕ), LucasSequence.IsDeltaRegular P Q → 1 ≤ l →
        ProbabilityTheory.HasAsymptoticDensity
          {n : ℕ | 1 ≤ n ∧ ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q l n} 1 := by
  rw [lucasnomialCatalanAlmostAllIntegralConjecture_def]

/-- Every multi-Catalan Lucas sequence $C_{U,l}$ is integral on a set of asymptotic natural
density $1$. -/
theorem hasAsymptoticDensity_int_of_isMultiCatalan {P Q : ℤ} {l : ℕ}
    (hmc : IsMultiCatalan P Q l) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 1 ≤ n ∧ ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q l n} 1 := by
  set S : Set ℕ := {n : ℕ | 1 ≤ n ∧ ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q l n}
  have hcompl : Sᶜ =
      insert 0 {n : ℕ | 1 ≤ n ∧ ¬ ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q l n} := by
    ext n; simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · intro hn; by_cases hn0 : n = 0
      · exact Or.inl hn0
      · exact Or.inr ⟨by omega, fun h ↦ hn ⟨by omega, h⟩⟩
    · rintro (rfl | ⟨h1, hnot⟩) ⟨h2, hex⟩
      · omega
      · exact hnot hex
  have hfin : Sᶜ.Finite := by
    rw [hcompl]; exact Set.Finite.insert 0 (isMultiCatalan_iff.mp hmc)
  simpa only [compl_compl, sub_zero] using hfin.hasAsymptoticDensity_zero.compl

/-- For every regular Lucas sequence $U(P, Q)$, $C_{U,1}(n)$ is integral for all $n \ge 1$ and
therefore on a set of asymptotic natural density $1$. -/
theorem hasAsymptoticDensity_one_lucasnomialCatalan_one {P Q : ℤ}
    (hU : LucasSequence.IsRegular P Q) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 1 ≤ n ∧ ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q 1 n} 1 :=
  hasAsymptoticDensity_int_of_isMultiCatalan (isMultiCatalan_one hU)

/-- For every $\Delta$-regular Lucas sequence $U(P, Q)$ and $l \ge 2$ satisfying
`IsTableCMultiCatalan l P Q`, the integrality set of $C_{U,l}(n)$ has asymptotic natural density
$1$ (proved under standard Lean axioms). -/
theorem hasAsymptoticDensity_one_of_isTableCMultiCatalan {P Q : ℤ} {l : ℕ}
    (hU : LucasSequence.IsDeltaRegular P Q) (hl : 2 ≤ l) (hC : IsTableCMultiCatalan l P Q) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 1 ≤ n ∧ ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q l n} 1 :=
  hasAsymptoticDensity_int_of_isMultiCatalan (isMultiCatalan_of_isTableCMultiCatalan hU hl hC)

/-- Fibonacci witness for the Section 6 classification and exceptions: $U(1, -1)$ is
$\Delta$-regular and $6$-multi-Catalan with $C_{F,6}(5) \notin \mathbb{Z}$,
$C_{F,6}(n) \in \mathbb{Z}$ for all $n \ge 1$ with $n \ne 5$, and $U(1, -1)$ is not
$7$-multi-Catalan (since $F_7 = 13$). -/
theorem fib_section6_witness :
    LucasSequence.IsDeltaRegular 1 (-1) ∧ IsMultiCatalan 1 (-1) 6 ∧
      (¬ ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan 1 (-1) 6 5) ∧
      (∀ n : ℕ, 1 ≤ n → n ≠ 5 → ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan 1 (-1) 6 n) ∧
      ¬ IsMultiCatalan 1 (-1) 7 := by
  have hfib := LucasSequence.isDeltaRegular_fib
  have h6C : IsTableCMultiCatalan 6 1 (-1) := by
    rw [isTableCMultiCatalan_iff, isTableCMultiCatalanPos_six]; exact Or.inl ⟨rfl, rfl⟩
  have hnot5 : ¬ ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan 1 (-1) 6 5 := by
    rw [lucasnomialCatalan_int_iff_not_isTableCException hfib (by decide) h6C 5, not_not,
      isTableCException_iff]
    exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
  have hint : ∀ n : ℕ, 1 ≤ n → n ≠ 5 → ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan 1 (-1) 6 n := by
    intro n _ hne5
    rw [lucasnomialCatalan_int_iff_not_isTableCException hfib (by decide) h6C n,
      isTableCException_iff]
    rintro (⟨hpr, _, _⟩ | ⟨hpr, _, _⟩ | ⟨_, _, _, hn5⟩)
    · exact absurd hpr (by decide)
    · exact absurd hpr (by decide)
    · exact hne5 hn5
  have hrank13 : lucasRank 1 (-1) 13 = 7 :=
    lucasRank_eq_of_first_dvd (by decide) (by decide) (by decide) (by decide) (by decide)
  have hnot7 : ¬ IsMultiCatalan 1 (-1) 7 :=
    not_isMultiCatalan_of_lucasRank_eq_lt_prime hfib.1.1 (by decide) (by decide) (by decide) hrank13
  exact ⟨hfib, isMultiCatalan_of_isTableCMultiCatalan hfib (by decide) h6C, hnot5, hint, hnot7⟩

/-- Witness for Appendix Table B (`\label{TableB}`, `main.tex` lines 1120–1122): the printed $n = 5$
pairs $(2, 55)$ and $(2, 277)$ are $\Delta$-regular but non-defective ($U_5(2, 55) = 2381$ and
$U_5(2, 277) = 73421$ are prime) and $31 \nmid U_3(2, 277)$, whereas the actual Table A
$5$-defective $\Delta$-regular pairs $(12, 55)$ and $(12, 377)$ fail $5$-multi-Catalanity via
$(p, \rho_U(p)) = (17, 4)$ and $(61, 4)$. -/
theorem tableB_five_witness :
    LucasSequence.IsDeltaRegular 2 55 ∧ LucasSequence.IsDeltaRegular 2 277 ∧
      ¬ LucasSequence.IsDefective 2 55 5 ∧ ¬ LucasSequence.IsDefective 2 277 5 ∧
      ¬ (31 : ℤ) ∣ lucasSeqInt 2 277 3 ∧
      LucasSequence.IsDeltaRegular 12 55 ∧ LucasSequence.IsDeltaRegular 12 377 ∧
      LucasSequence.IsDefective 12 55 5 ∧ LucasSequence.IsDefective 12 377 5 ∧
      ¬ IsMultiCatalan 12 55 5 ∧ ¬ IsMultiCatalan 12 377 5 := by
  have hreg2_55 : LucasSequence.IsDeltaRegular 2 55 :=
    LucasSequence.isDeltaRegular_of_one_lt_natAbs_Q (by decide) ⟨28, -1, by norm_num⟩ (by decide)
  have hreg2_277 : LucasSequence.IsDeltaRegular 2 277 :=
    LucasSequence.isDeltaRegular_of_one_lt_natAbs_Q (by decide) ⟨139, -1, by norm_num⟩ (by decide)
  have hndef2_55 : ¬ LucasSequence.IsDefective 2 55 5 := by
    rw [LucasSequence.isDefective_iff, not_not]
    refine ⟨2381, ?_⟩
    rw [isLucasPrimitiveDivisor_iff]
    refine ⟨by norm_num, by decide, by decide, fun k hk1 hk5 ↦ ?_⟩
    interval_cases k <;> decide
  have hndef2_277 : ¬ LucasSequence.IsDefective 2 277 5 := by
    rw [LucasSequence.isDefective_iff, not_not]
    refine ⟨73421, ?_⟩
    rw [isLucasPrimitiveDivisor_iff]
    refine ⟨by norm_num, by decide, by decide, fun k hk1 hk5 ↦ ?_⟩
    interval_cases k <;> decide
  have hndvd31 : ¬ (31 : ℤ) ∣ lucasSeqInt 2 277 3 := by decide
  have h12_55 : LucasSequence.IsDeltaRegular 12 55 ∧ LucasSequence.IsDefective 12 55 5 :=
    LucasSequence.isDeltaRegular_and_isDefective_of_isSporadicDefective
      (by simp : LucasSequence.IsSporadicDefective 5 12 55)
  have h12_377 : LucasSequence.IsDeltaRegular 12 377 ∧ LucasSequence.IsDefective 12 377 5 :=
    LucasSequence.isDeltaRegular_and_isDefective_of_isSporadicDefective
      (by simp : LucasSequence.IsSporadicDefective 5 12 377)
  have hnmc_55 : ¬ IsMultiCatalan 12 55 5 :=
    not_isMultiCatalan_by_witness h12_55.1.1.1 17 4 5 (by decide) (by decide)
  have hnmc_377 : ¬ IsMultiCatalan 12 377 5 :=
    not_isMultiCatalan_by_witness h12_377.1.1.1 61 4 5 (by decide) (by decide)
  exact ⟨hreg2_55, hreg2_277, hndef2_55, hndef2_277, hndvd31,
    h12_55.1, h12_377.1, h12_55.2, h12_377.2, hnmc_55, hnmc_377⟩

end Papers.arxiv_2410_04857
