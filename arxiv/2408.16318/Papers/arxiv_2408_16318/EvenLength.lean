module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias S. Kotsireas, Christoph Koutschan,
   Arne Winterhof, "Quaternary Legendre pairs II", arXiv:2408.16318,
   https://arxiv.org/abs/2408.16318v1, DOI: https://doi.org/10.1016/j.disc.2025.114501. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.LegendrePair
public import TauCeti.Data.Rat.SquarefreePart
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.FinCases

/-!
# Even-Length Quaternary Legendre Pairs, Parity Separation, and Divisible-by-Four Constraints

Formalization of Sections 2.1 and 3 and the Section 5.1–5.4 eligible power-spectral-density pair
classifications of Kotsireas, Koutschan, and Winterhof, *Quaternary Legendre pairs II*
(`arXiv:2408.16318v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_16318.seqSum`,
  `Papers.arxiv_2408_16318.IsBalancedQuaternaryLegendrePair`,
  `Papers.arxiv_2408_16318.exists_isBalancedQuaternaryLegendrePair`: sequence sum and balance
  normalization `α = 0`, `β = 1 + I` for even-length quaternary Legendre pairs.
- `Papers.arxiv_2408_16318.psd_eq_sum_paf_inv_primRoot`,
  `Papers.arxiv_2408_16318.psd_eq_sum_star_paf_primRoot`,
  `Papers.arxiv_2408_16318.not_psd_eq_sum_paf_pow_primRoot`: repaired Wiener–Khinchin formulas
  together with a normalized even-length counterexample disproving the unconjugated formula.
- `Papers.arxiv_2408_16318.evenSubseqSum`, `Papers.arxiv_2408_16318.oddSubseqSum`,
  `Papers.arxiv_2408_16318.evenSubseqCount`, `Papers.arxiv_2408_16318.evenNormSqNat`,
  `Papers.arxiv_2408_16318.psdHalfNat`: even/odd subsequence sums, symbol multiplicities `N_b`,
  and half-frequency power spectral density identities and modulo-`8` congruences.
- `Papers.arxiv_2408_16318.modFourSubseqSum`, `Papers.arxiv_2408_16318.psdQuarterNat`,
  `Papers.arxiv_2408_16318.psdThreeQuarterNat`: modulo-`4` subsequence sums and the `4 ∣ ℓ`
  congruences `PSD(A, ℓ / 4) ≡ 0 (mod 8)` and `PSD(A, ℓ / 2) ≡ 0 (mod 16)`.
- `Papers.arxiv_2408_16318.proposition_one`,
  `Papers.arxiv_2408_16318.proposition_one_up_to_balance`: balanced and unnormalized forms of
  Proposition 1.
- `Papers.arxiv_2408_16318.psd_half_fin_six`,
  `Papers.arxiv_2408_16318.example_five_psdHalfNat_fin_32`,
  `Papers.arxiv_2408_16318.eligible_psd_pairs_len_28`,
  `Papers.arxiv_2408_16318.eligible_psd_pairs_len_30`,
  `Papers.arxiv_2408_16318.eligible_psd_pairs_len_32`,
  `Papers.arxiv_2408_16318.eligible_psd_pairs_len_34`: exact eligible PSD-pair classifications
  for `ℓ = 6, 28, 30, 32, 34`.

## Source correspondence

- `main.tex`:
  - Section 2.1 (`main.tex:111-147`, Equations `\label{balance}`): `seqSum`,
    `IsBalancedQuaternaryLegendrePair`,
    `exists_isBalancedQuaternaryLegendrePair`, `psd_eq_sum_paf_inv_primRoot`,
    `psd_eq_sum_star_paf_primRoot`, `not_psd_eq_sum_paf_pow_primRoot`.
  - Section 3 (`main.tex:233-283`, Equations `\label{evenodd1}`, Example `\label{ex4}`):
    `evenSubseqSum`, `oddSubseqSum`, `dft_half_eq_evenSubseqSum_sub_oddSubseqSum`,
    `psd_half_A_eq`, `psd_half_B_eq`, `evenSubseqCount`, `evenNormSqNat`, `psdHalfNat`,
    `evenSubseqCount_identities`, `psdHalfNat_eq_four_mul_and_mod_eight`, `psd_half_fin_six`.
  - Section 3 (`main.tex:284-383`, Equations `\label{PSD14}`,
    Example 5, Proposition 1): `modFourSubseqSum`, `primRoot_pow_quarter`,
    `primRoot_pow_three_quarter`, `dft_quarter_eq`, `dft_three_quarter_eq`,
    `dft_and_psd_quarter_gaussian`, `psdQuarterNat_mod_eight`, `psdHalfNat_mod_sixteen`,
    `example_five_psdHalfNat_fin_32`, `proposition_one`, `proposition_one_up_to_balance`.
  - Sections 5.1–5.4 (`main.tex:501-504, 569-570, 641-646, 686-687`):
    `eligible_psd_pairs_len_28`, `eligible_psd_pairs_len_30`, `eligible_psd_pairs_len_32`,
    `eligible_psd_pairs_len_34`.

## Formalization Notes

- Section 2.1 (`main.tex:133`) writes the Wiener–Khinchin identity as
  `PSD(A, s) = ∑_{j=0}^{ℓ-1} PAF(A, j) ξ_ℓ^{j s}` instead of
  `∑_{j=0}^{ℓ-1} PAF(A, j) ξ_ℓ^{-j s} = ∑_{j=0}^{ℓ-1} conj(PAF(A, j)) ξ_ℓ^{j s}`. Disproved on a
  normalized balanced quaternary Legendre pair of even length `ℓ = 8` (`A 0 = 1`, `B 0 = 1`) at
  `s = 1` in `not_psd_eq_sum_paf_pow_primRoot`, and repaired in `psd_eq_sum_paf_inv_primRoot` and
  `psd_eq_sum_star_paf_primRoot`.
-/

public section

namespace Papers.arxiv_2408_16318

open LegendrePair

/-! ### Balance normalization and Wiener–Khinchin identities -/

/-- Total sum of the entries of a finite complex sequence `A : Fin ℓ → ℂ`. -/
def seqSum {ℓ : ℕ} (A : Fin ℓ → ℂ) : ℂ :=
  ∑ j : Fin ℓ, A j

theorem seqSum_def {ℓ : ℕ} (A : Fin ℓ → ℂ) :
    seqSum A = ∑ j : Fin ℓ, A j := by rfl

theorem seqSum_eq_dft_zero {ℓ : ℕ} (A : Fin ℓ → ℂ) :
    seqSum A = dft A 0 :=
  (dft_zero A).symm

@[simp]
theorem seqSum_smul {ℓ : ℕ} (u : ℂ) (A : Fin ℓ → ℂ) :
    seqSum (u • A) = u * seqSum A := by
  simp [seqSum_def, Finset.mul_sum]

/-- A quaternary Legendre pair `(A, B)` of length `ℓ` satisfying the canonical balance condition
`seqSum A = 0` and `seqSum B = 1 + I`. -/
def IsBalancedQuaternaryLegendrePair {ℓ : ℕ} (A B : Fin ℓ → ℂ) : Prop :=
  IsQuaternaryLegendrePair A B ∧ seqSum A = 0 ∧ seqSum B = 1 + Complex.I

theorem isBalancedQuaternaryLegendrePair_def {ℓ : ℕ} (A B : Fin ℓ → ℂ) :
    IsBalancedQuaternaryLegendrePair A B =
      (IsQuaternaryLegendrePair A B ∧ seqSum A = 0 ∧ seqSum B = 1 + Complex.I) := by rfl

@[simp, grind =]
theorem isBalancedQuaternaryLegendrePair_iff {ℓ : ℕ} {A B : Fin ℓ → ℂ} :
    IsBalancedQuaternaryLegendrePair A B ↔
      IsQuaternaryLegendrePair A B ∧ seqSum A = 0 ∧ seqSum B = 1 + Complex.I := Iff.rfl

theorem IsBalancedQuaternaryLegendrePair.isQuaternaryLegendrePair {ℓ : ℕ} {A B : Fin ℓ → ℂ}
    (h : IsBalancedQuaternaryLegendrePair A B) : IsQuaternaryLegendrePair A B :=
  h.1

theorem IsBalancedQuaternaryLegendrePair.seqSum_left {ℓ : ℕ} {A B : Fin ℓ → ℂ}
    (h : IsBalancedQuaternaryLegendrePair A B) : seqSum A = 0 :=
  h.2.1

theorem IsBalancedQuaternaryLegendrePair.seqSum_right {ℓ : ℕ} {A B : Fin ℓ → ℂ}
    (h : IsBalancedQuaternaryLegendrePair A B) : seqSum B = 1 + Complex.I :=
  h.2.2

/-- Up to swapping `A` and `B` and multiplying the second sequence by `u ∈ quaternaryAlphabet`,
every positive even-length quaternary Legendre pair is balanced (`seqSum A' = 0` and
`seqSum B' = 1 + I`). -/
theorem exists_isBalancedQuaternaryLegendrePair {ℓ : ℕ} {A B : Fin ℓ → ℂ}
    (hℓ : 0 < ℓ) (hEven : Even ℓ) (hAB : IsQuaternaryLegendrePair A B) :
    ∃ (A' B' : Fin ℓ → ℂ) (u : ℂ), u ∈ quaternaryAlphabet ∧
      ((A' = A ∧ B' = u • B) ∨ (A' = B ∧ B' = u • A)) ∧
      IsBalancedQuaternaryLegendrePair A' B' := by
  obtain ⟨A', B', u, hu, hrel, hLP', hA', hB'⟩ := hAB.exists_balanced hℓ hEven
  exact ⟨A', B', u, hu, hrel, hLP', hA', hB'⟩

private lemma star_primRoot_eq_inv (ℓ : ℕ) : star (primRoot ℓ) = (primRoot ℓ)⁻¹ := by
  have hnorm : Complex.normSq (primRoot ℓ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_primRoot, one_pow]
  have hmul : primRoot ℓ * star (primRoot ℓ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hnorm, Complex.ofReal_one]
  exact mul_left_cancel₀ (fun h0 ↦ by simp [h0] at hmul)
    (hmul.trans (mul_inv_cancel₀ fun h0 ↦ by simp [h0] at hmul).symm)

/-- Repaired Wiener–Khinchin identity in inverse-root form:
`psd A s = ∑ j : Fin ℓ, paf A j * (primRoot ℓ)⁻¹ ^ (j * s)`. -/
theorem psd_eq_sum_paf_inv_primRoot {ℓ : ℕ} (A : Fin ℓ → ℂ) (s : ℕ) :
    ((psd A s : ℝ) : ℂ) = ∑ j : Fin ℓ, paf A j.val * (primRoot ℓ)⁻¹ ^ (j.val * s) := by
  rw [psd_eq_sum_paf_inv, star_primRoot_eq_inv]

/-- Repaired Wiener–Khinchin identity in conjugated-autocorrelation form:
`psd A s = ∑ j : Fin ℓ, star (paf A j) * primRoot ℓ ^ (j * s)`. -/
theorem psd_eq_sum_star_paf_primRoot {ℓ : ℕ} (A : Fin ℓ → ℂ) (s : ℕ) :
    ((psd A s : ℝ) : ℂ) = ∑ j : Fin ℓ, star (paf A j.val) * primRoot ℓ ^ (j.val * s) :=
  psd_eq_sum_star_paf A s

/-- For positive length `ℓ` divisible by `4`, `primRoot ℓ ^ (ℓ / 4) = I`. -/
theorem primRoot_pow_quarter {ℓ : ℕ} (hℓ : 0 < ℓ) (h4 : 4 ∣ ℓ) :
    primRoot ℓ ^ (ℓ / 4) = Complex.I := by
  obtain ⟨m, rfl⟩ := h4
  have hm : 0 < m := by omega
  rw [Nat.mul_div_cancel_left m (by decide : 0 < 4), primRoot_mul_pow 4 hm, primRoot_def]
  have hexp : (2 : ℂ) * Real.pi * Complex.I / (4 : ℕ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_mul_I]
  push_cast; simp

/-- For positive length `ℓ` divisible by `4`, `primRoot ℓ ^ (3 * (ℓ / 4)) = -I`. -/
theorem primRoot_pow_three_quarter {ℓ : ℕ} (hℓ : 0 < ℓ) (h4 : 4 ∣ ℓ) :
    primRoot ℓ ^ (3 * (ℓ / 4)) = -Complex.I := by
  rw [mul_comm 3, pow_mul, primRoot_pow_quarter hℓ h4]
  calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
    _ = -Complex.I := by rw [Complex.I_sq]; ring

private def counterexampleA8 : Fin 8 → ℂ :=
  ![1, 1, -1, Complex.I, -1, 1, -1, -Complex.I]

private def counterexampleB8 : Fin 8 → ℂ :=
  ![1, 1, 1, -1, -1, 1, -1, Complex.I]

private lemma isBalancedQuaternaryLegendrePair_counterexample8 :
    IsBalancedQuaternaryLegendrePair counterexampleA8 counterexampleB8 := by
  refine ⟨isQuaternaryLegendrePair_iff.mpr
    ⟨fun j ↦ by fin_cases j <;> simp [counterexampleA8],
     fun j ↦ by fin_cases j <;> simp [counterexampleB8],
     isLegendrePair_iff.mpr fun s hs1 hs2 ↦ ?_⟩, ?_, ?_⟩
  · have hs : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
    rcases hs with rfl | rfl | rfl | rfl <;>
      · simp [paf_def, Fin.sum_univ_eight, counterexampleA8, counterexampleB8]
        ring
  · simp [seqSum_def, Fin.sum_univ_eight, counterexampleA8]
  · simp [seqSum_def, Fin.sum_univ_eight, counterexampleB8]

/-- Counterexample to the unconjugated Wiener–Khinchin formula on a normalized balanced
quaternary Legendre pair of even length `ℓ = 8` (`A 0 = 1`, `B 0 = 1`, `1 ≤ s < ℓ`). -/
theorem not_psd_eq_sum_paf_pow_primRoot :
    ¬ ∀ (ℓ : ℕ) (hℓ : 0 < ℓ) (_hEven : Even ℓ) (A B : Fin ℓ → ℂ),
      IsBalancedQuaternaryLegendrePair A B →
      A ⟨0, hℓ⟩ = 1 → B ⟨0, hℓ⟩ = 1 →
      ∀ s : ℕ, 1 ≤ s → s < ℓ →
        ((psd A s : ℝ) : ℂ) = ∑ j : Fin ℓ, paf A j.val * primRoot ℓ ^ (j.val * s) := by
  intro hall
  have h8 : 0 < 8 := by decide
  have heq := hall 8 h8 (by decide) counterexampleA8 counterexampleB8
    isBalancedQuaternaryLegendrePair_counterexample8 rfl rfl 1 (by decide) (by decide)
  rw [psd_eq_sum_star_paf] at heq
  have hpaf0 : paf counterexampleA8 0 = 8 := by
    have hA :=
      (isQuaternaryLegendrePair_iff.mp isBalancedQuaternaryLegendrePair_counterexample8.1).1
    exact (paf_zero_of_norm_eq_one fun j ↦ norm_eq_one_of_mem_quaternaryAlphabet (hA j)).trans
      (by norm_num)
  have hpaf1 : paf counterexampleA8 1 = -2 - 2 * Complex.I := by
    simp [paf_def, Fin.sum_univ_eight, counterexampleA8]; ring
  have hpaf2 : paf counterexampleA8 2 = 0 := by
    simp [paf_def, Fin.sum_univ_eight, counterexampleA8]
  have hpaf3 : paf counterexampleA8 3 = -2 - 2 * Complex.I := by
    simp [paf_def, Fin.sum_univ_eight, counterexampleA8]; ring
  have hpaf4 : paf counterexampleA8 4 = 0 := by
    simp [paf_def, Fin.sum_univ_eight, counterexampleA8]
  have hpaf5 : paf counterexampleA8 5 = -2 + 2 * Complex.I := by
    rw [(by decide : (5 : ℕ) = 8 - 3), paf_sub _ (by decide), hpaf3]; simp
  have hpaf6 : paf counterexampleA8 6 = 0 := by
    rw [(by decide : (6 : ℕ) = 8 - 2), paf_sub _ (by decide), hpaf2]; simp
  have hpaf7 : paf counterexampleA8 7 = -2 + 2 * Complex.I := by
    rw [(by decide : (7 : ℕ) = 8 - 1), paf_sub _ (by decide), hpaf1]; simp
  have hζ2 : primRoot 8 ^ 2 = Complex.I := primRoot_pow_quarter h8 (by decide)
  have hpow3 : primRoot 8 ^ 3 = Complex.I * primRoot 8 := by
    rw [(by ring : primRoot 8 ^ 3 = primRoot 8 ^ 2 * primRoot 8), hζ2]
  have hpow5 : primRoot 8 ^ 5 = -primRoot 8 := by
    rw [(by ring : primRoot 8 ^ 5 = (primRoot 8 ^ 2) ^ 2 * primRoot 8), hζ2, Complex.I_sq]; ring
  have hpow7 : primRoot 8 ^ 7 = -Complex.I * primRoot 8 := by
    rw [(by ring : primRoot 8 ^ 7 = primRoot 8 ^ 5 * primRoot 8 ^ 2), hpow5, hζ2]; ring
  have hsub : (∑ j : Fin 8, star (paf counterexampleA8 j.val) * primRoot 8 ^ (j.val * 1)) -
      (∑ j : Fin 8, paf counterexampleA8 j.val * primRoot 8 ^ (j.val * 1)) = 0 :=
    sub_eq_zero.mpr heq
  rw [Fin.sum_univ_eight, Fin.sum_univ_eight] at hsub
  change (star (paf counterexampleA8 0) * primRoot 8 ^ (0 * 1) +
        star (paf counterexampleA8 1) * primRoot 8 ^ (1 * 1) +
        star (paf counterexampleA8 2) * primRoot 8 ^ (2 * 1) +
        star (paf counterexampleA8 3) * primRoot 8 ^ (3 * 1) +
        star (paf counterexampleA8 4) * primRoot 8 ^ (4 * 1) +
        star (paf counterexampleA8 5) * primRoot 8 ^ (5 * 1) +
        star (paf counterexampleA8 6) * primRoot 8 ^ (6 * 1) +
        star (paf counterexampleA8 7) * primRoot 8 ^ (7 * 1)) -
      (paf counterexampleA8 0 * primRoot 8 ^ (0 * 1) +
        paf counterexampleA8 1 * primRoot 8 ^ (1 * 1) +
        paf counterexampleA8 2 * primRoot 8 ^ (2 * 1) +
        paf counterexampleA8 3 * primRoot 8 ^ (3 * 1) +
        paf counterexampleA8 4 * primRoot 8 ^ (4 * 1) +
        paf counterexampleA8 5 * primRoot 8 ^ (5 * 1) +
        paf counterexampleA8 6 * primRoot 8 ^ (6 * 1) +
        paf counterexampleA8 7 * primRoot 8 ^ (7 * 1)) = 0 at hsub
  simp only [mul_one] at hsub
  rw [hpaf0, hpaf1, hpaf2, hpaf3, hpaf4, hpaf5, hpaf6, hpaf7, hpow3, hpow5, hpow7] at hsub
  simp only [star_add, star_sub, star_mul', star_neg, star_ofNat, Complex.star_def,
    Complex.conj_I, map_zero, zero_mul] at hsub
  ring_nf at hsub
  rw [Complex.I_sq] at hsub
  have hprod : (-8 + 8 * Complex.I) * primRoot 8 = 0 := by linear_combination hsub
  rcases mul_eq_zero.mp hprod with hc | hζ0
  · norm_num [Complex.ext_iff] at hc
  · have hn := norm_primRoot 8
    simp [hζ0] at hn

/-! ### Even/odd subsequence sums and modulo-8 parity separation -/

/-- Sum of the even-indexed entries `∑_{2 ∣ j} A j` of `A : Fin ℓ → ℂ`. -/
def evenSubseqSum {ℓ : ℕ} (A : Fin ℓ → ℂ) : ℂ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ Even j.val), A j

theorem evenSubseqSum_def {ℓ : ℕ} (A : Fin ℓ → ℂ) :
    evenSubseqSum A = ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ Even j.val), A j := by rfl

/-- Sum of the odd-indexed entries `∑_{2 ∤ j} A j` of `A : Fin ℓ → ℂ`. -/
def oddSubseqSum {ℓ : ℕ} (A : Fin ℓ → ℂ) : ℂ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ Odd j.val), A j

theorem oddSubseqSum_def {ℓ : ℕ} (A : Fin ℓ → ℂ) :
    oddSubseqSum A = ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ Odd j.val), A j := by rfl

/-- Indexing bridge expressing `evenSubseqSum A` as `∑ r : Fin (ℓ / 2), A (2 * r)` when
`Even ℓ`. -/
theorem evenSubseqSum_eq_sum_fin_half {ℓ : ℕ} (hEven : Even ℓ) (A : Fin ℓ → ℂ) :
    evenSubseqSum A =
      ∑ r : Fin (ℓ / 2), A ⟨2 * r.val, by obtain ⟨k, rfl⟩ := hEven; omega⟩ := by
  rw [evenSubseqSum_def]
  symm
  refine Finset.sum_bij
    (fun (r : Fin (ℓ / 2)) _ ↦ ⟨2 * r.val, by obtain ⟨k, rfl⟩ := hEven; omega⟩)
    (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r.val, by ring⟩⟩)
    (fun r₁ _ r₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨_, m, hm⟩ := Finset.mem_filter.mp hj
  exact ⟨⟨m, by obtain ⟨k, rfl⟩ := hEven; have := j.isLt; omega⟩, Finset.mem_univ _,
    Fin.ext (by dsimp; omega)⟩

/-- Indexing bridge expressing `oddSubseqSum A` as `∑ r : Fin (ℓ / 2), A (2 * r + 1)` when
`Even ℓ`. -/
theorem oddSubseqSum_eq_sum_fin_half {ℓ : ℕ} (hEven : Even ℓ) (A : Fin ℓ → ℂ) :
    oddSubseqSum A =
      ∑ r : Fin (ℓ / 2), A ⟨2 * r.val + 1, by obtain ⟨k, rfl⟩ := hEven; omega⟩ := by
  rw [oddSubseqSum_def]
  symm
  refine Finset.sum_bij
    (fun (r : Fin (ℓ / 2)) _ ↦ ⟨2 * r.val + 1, by obtain ⟨k, rfl⟩ := hEven; omega⟩)
    (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r.val, rfl⟩⟩)
    (fun r₁ _ r₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨_, m, hm⟩ := Finset.mem_filter.mp hj
  exact ⟨⟨m, by obtain ⟨k, rfl⟩ := hEven; have := j.isLt; omega⟩, Finset.mem_univ _,
    Fin.ext (by dsimp; omega)⟩

/-- Decomposition `evenSubseqSum A + oddSubseqSum A = seqSum A`. -/
theorem evenSubseqSum_add_oddSubseqSum {ℓ : ℕ} (A : Fin ℓ → ℂ) :
    evenSubseqSum A + oddSubseqSum A = seqSum A := by
  rw [evenSubseqSum_def, oddSubseqSum_def, seqSum_def]
  have hodd : Finset.univ.filter (fun j : Fin ℓ ↦ Odd j.val) =
      Finset.univ.filter (fun j : Fin ℓ ↦ ¬ Even j.val) := by
    ext j; simp [Nat.not_even_iff_odd]
  rw [hodd, Finset.sum_filter_add_sum_filter_not]

/-- At frequency `ℓ / 2` for positive even `ℓ`,
`dft A (ℓ / 2) = evenSubseqSum A - oddSubseqSum A`. -/
theorem dft_half_eq_evenSubseqSum_sub_oddSubseqSum {ℓ : ℕ} (hℓ : 0 < ℓ) (hEven : Even ℓ)
    (A : Fin ℓ → ℂ) :
    dft A (ℓ / 2) = evenSubseqSum A - oddSubseqSum A := by
  rw [dft_half_of_even hℓ hEven, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin ℓ ↦ Even j.val)]
  have hev : ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ Even j.val), A j * (-1) ^ j.val =
      evenSubseqSum A := by
    rw [evenSubseqSum_def]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [((Finset.mem_filter.mp hj).2).neg_one_pow, mul_one]
  have hod : ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ ¬ Even j.val), A j * (-1) ^ j.val =
      -oddSubseqSum A := by
    rw [oddSubseqSum_def, ← Finset.sum_neg_distrib]
    have hf : Finset.univ.filter (fun j : Fin ℓ ↦ ¬ Even j.val) =
        Finset.univ.filter (fun j : Fin ℓ ↦ Odd j.val) := by
      ext j; simp [Nat.not_even_iff_odd]
    rw [hf]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [((Finset.mem_filter.mp hj).2).neg_one_pow, mul_neg_one]
  rw [hev, hod, sub_eq_add_neg]

/-- For a balanced first sequence (`seqSum A = 0`) of positive even length `ℓ`,
`psd A (ℓ / 2) = 4 * ‖evenSubseqSum A‖ ^ 2 = 4 * ‖oddSubseqSum A‖ ^ 2`. -/
theorem psd_half_A_eq {ℓ : ℕ} {A : Fin ℓ → ℂ} (hℓ : 0 < ℓ) (hEven : Even ℓ)
    (hα : seqSum A = 0) :
    psd A (ℓ / 2) = 4 * ‖evenSubseqSum A‖ ^ 2 ∧
      psd A (ℓ / 2) = 4 * ‖oddSubseqSum A‖ ^ 2 := by
  have hsum : evenSubseqSum A + oddSubseqSum A = 0 :=
    (evenSubseqSum_add_oddSubseqSum A).trans hα
  rw [psd_eq_norm_dft_sq, dft_half_eq_evenSubseqSum_sub_oddSubseqSum hℓ hEven]
  have h1 : evenSubseqSum A - oddSubseqSum A = 2 * evenSubseqSum A := by linear_combination -hsum
  have h2 : evenSubseqSum A - oddSubseqSum A = -(2 * oddSubseqSum A) := by linear_combination hsum
  exact ⟨by rw [h1, norm_mul, Complex.norm_ofNat]; ring,
    by rw [h2, norm_neg, norm_mul, Complex.norm_ofNat]; ring⟩

/-- For a balanced second sequence (`seqSum B = 1 + I`) of positive even length `ℓ`,
`psd B (ℓ / 2) = ‖2 * evenSubseqSum B - 1 - I‖ ^ 2 = ‖2 * oddSubseqSum B - 1 - I‖ ^ 2`. -/
theorem psd_half_B_eq {ℓ : ℕ} {B : Fin ℓ → ℂ} (hℓ : 0 < ℓ) (hEven : Even ℓ)
    (hβ : seqSum B = 1 + Complex.I) :
    psd B (ℓ / 2) = ‖2 * evenSubseqSum B - 1 - Complex.I‖ ^ 2 ∧
      psd B (ℓ / 2) = ‖2 * oddSubseqSum B - 1 - Complex.I‖ ^ 2 := by
  have hsum : evenSubseqSum B + oddSubseqSum B = 1 + Complex.I :=
    (evenSubseqSum_add_oddSubseqSum B).trans hβ
  rw [psd_eq_norm_dft_sq, dft_half_eq_evenSubseqSum_sub_oddSubseqSum hℓ hEven]
  have h1 : evenSubseqSum B - oddSubseqSum B = 2 * evenSubseqSum B - 1 - Complex.I := by
    linear_combination -hsum
  have h2 : evenSubseqSum B - oddSubseqSum B = -(2 * oddSubseqSum B - 1 - Complex.I) := by
    linear_combination hsum
  exact ⟨by rw [h1], by rw [h2, norm_neg]⟩

/-- Multiplicity `N_b` of a symbol `b : ℂ` among the even-indexed entries of `A`. -/
noncomputable def evenSubseqCount {ℓ : ℕ} (A : Fin ℓ → ℂ) (b : ℂ) : ℕ :=
  Nat.card {j : Fin ℓ // Even j.val ∧ A j = b}

theorem evenSubseqCount_def {ℓ : ℕ} (A : Fin ℓ → ℂ) (b : ℂ) :
    evenSubseqCount A b = Nat.card {j : Fin ℓ // Even j.val ∧ A j = b} := by rfl

/-- Natural-number squared norm `|α₀|² = (N₁ - N₋₁)² + (N_I - N₋_I)²` of `evenSubseqSum A`. -/
noncomputable def evenNormSqNat {ℓ : ℕ} (A : Fin ℓ → ℂ) : ℕ :=
  ((evenSubseqCount A 1 : ℤ) - evenSubseqCount A (-1)).natAbs ^ 2 +
    ((evenSubseqCount A Complex.I : ℤ) - evenSubseqCount A (-Complex.I)).natAbs ^ 2

theorem evenNormSqNat_def {ℓ : ℕ} (A : Fin ℓ → ℂ) :
    evenNormSqNat A =
      ((evenSubseqCount A 1 : ℤ) - evenSubseqCount A (-1)).natAbs ^ 2 +
        ((evenSubseqCount A Complex.I : ℤ) - evenSubseqCount A (-Complex.I)).natAbs ^ 2 := by rfl

private lemma int_natAbs_sq_cast_real (u : ℤ) : ((u.natAbs : ℝ) ^ 2) = (u : ℝ) ^ 2 := by
  rw [← Int.cast_natCast]; push_cast; exact sq_abs (u : ℝ)

private lemma norm_sq_int_add_mul_I (u v : ℤ) :
    ‖(u : ℂ) + (v : ℂ) * Complex.I‖ ^ 2 = ((u.natAbs ^ 2 + v.natAbs ^ 2 : ℕ) : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq]
  have h : (u : ℂ) + (v : ℂ) * Complex.I = ⟨(u : ℝ), (v : ℝ)⟩ := by apply Complex.ext <;> simp
  rw [h, Complex.normSq_mk]; push_cast
  rw [int_natAbs_sq_cast_real, int_natAbs_sq_cast_real]; ring

private lemma exists_int_sum_finset_of_mem_quaternaryAlphabet {ℓ : ℕ} {A : Fin ℓ → ℂ}
    (hA : ∀ j, A j ∈ quaternaryAlphabet) (S : Finset (Fin ℓ)) :
    ∃ u v : ℤ, ∑ j ∈ S, A j = (u : ℂ) + (v : ℂ) * Complex.I ∧
      (u + v) % 2 = (S.card : ℤ) % 2 := by
  classical
  let fu : Fin ℓ → ℤ := fun j ↦ if A j = 1 then 1 else if A j = -1 then -1 else 0
  let fv : Fin ℓ → ℤ := fun j ↦ if A j = Complex.I then 1 else if A j = -Complex.I then -1 else 0
  have h1ne : (1 : ℂ) ≠ -1 ∧ (1 : ℂ) ≠ Complex.I ∧ (1 : ℂ) ≠ -Complex.I ∧
      (-1 : ℂ) ≠ Complex.I ∧ (-1 : ℂ) ≠ -Complex.I ∧ (Complex.I : ℂ) ≠ -Complex.I := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> norm_num [Complex.ext_iff] at h
  have hspec : ∀ j : Fin ℓ, A j = (fu j : ℂ) + (fv j : ℂ) * Complex.I ∧
      (fu j + fv j) % 2 = 1 := fun j ↦ by
    rcases mem_quaternaryAlphabet_iff.mp (hA j) with hj | hj | hj | hj
    · simp [fu, fv, hj, h1ne.2.1, h1ne.2.2.1]
    · simp [fu, fv, hj, h1ne.1.symm, h1ne.2.2.2.1, h1ne.2.2.2.2.1]
    · simp [fu, fv, hj, h1ne.2.1.symm, h1ne.2.2.2.1.symm]
    · simp [fu, fv, hj, h1ne.2.2.1.symm, h1ne.2.2.2.2.1.symm, h1ne.2.2.2.2.2.symm]
  refine ⟨∑ j ∈ S, fu j, ∑ j ∈ S, fv j, ?_, ?_⟩
  · push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (hspec j).1
  · rw [← Finset.sum_add_distrib, Finset.sum_int_mod,
      Finset.sum_congr rfl fun j _ ↦ (hspec j).2]
    simp

private lemma card_filter_even {ℓ : ℕ} (hEven : Even ℓ) :
    (Finset.univ.filter (fun j : Fin ℓ ↦ Even j.val)).card = ℓ / 2 := by
  have hbij : (Finset.univ.filter (fun j : Fin ℓ ↦ Even j.val)).card =
      (Finset.univ : Finset (Fin (ℓ / 2))).card := by
    symm
    refine Finset.card_bij
      (fun (r : Fin (ℓ / 2)) _ ↦ ⟨2 * r.val, by obtain ⟨k, rfl⟩ := hEven; omega⟩)
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r.val, by ring⟩⟩)
      (fun r₁ _ r₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun j hj ↦ ?_)
    obtain ⟨_, m, hm⟩ := Finset.mem_filter.mp hj
    exact ⟨⟨m, by obtain ⟨k, rfl⟩ := hEven; have := j.isLt; omega⟩, Finset.mem_univ _,
      Fin.ext (by dsimp; omega)⟩
  simpa using hbij

private lemma sum_quaternaryAlphabet {M : Type*} [AddCommMonoid M] (f : ℂ → M) :
    ∑ b ∈ quaternaryAlphabet, f b = f 1 + f (-1) + f Complex.I + f (-Complex.I) := by
  classical
  have hset : quaternaryAlphabet = ({1, -1, Complex.I, -Complex.I} : Finset ℂ) := by
    ext z; simp
  have h1 : (1 : ℂ) ∉ ({-1, Complex.I, -Complex.I} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> norm_num [Complex.ext_iff] at h
  have h2 : (-1 : ℂ) ∉ ({Complex.I, -Complex.I} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_⟩ <;> intro h <;> norm_num [Complex.ext_iff] at h
  have h3 : (Complex.I : ℂ) ∉ ({-Complex.I} : Finset ℂ) := by
    simp only [Finset.mem_singleton]
    intro h; norm_num [Complex.ext_iff] at h
  rw [hset, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_singleton, add_assoc, add_assoc]

private lemma sub_sq_mod_two (a b : ℤ) : ((a - b) ^ 2) % 2 = (a + b) % 2 := by
  rcases Int.even_or_odd (a - b) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have : (a - b) ^ 2 - (a + b) = 2 * (k * (2 * k - 1) - b) := by
      calc (a - b) ^ 2 - (a + b) = (a - b) * (a - b - 1) - 2 * b := by ring
        _ = 2 * (k * (2 * k - 1) - b) := by rw [hk]; ring
    omega
  · have : (a - b) ^ 2 - (a + b) = 2 * ((2 * k + 1) * k - b) := by
      calc (a - b) ^ 2 - (a + b) = (a - b) * (a - b - 1) - 2 * b := by ring
        _ = 2 * ((2 * k + 1) * k - b) := by rw [hk]; ring
    omega

/-- Decomposition of `evenSubseqSum A` and its squared norm in terms of the quaternary symbol
multiplicities `N₁, N₋₁, N_I, N₋_I`, with the parity congruence `|α₀|² ≡ ℓ / 2 (mod 2)`. -/
theorem evenSubseqCount_identities {ℓ : ℕ} {A : Fin ℓ → ℂ} (hEven : Even ℓ)
    (hA : ∀ j, A j ∈ quaternaryAlphabet) :
    evenSubseqSum A =
        ((evenSubseqCount A 1 : ℂ) - evenSubseqCount A (-1)) +
          ((evenSubseqCount A Complex.I : ℂ) - evenSubseqCount A (-Complex.I)) * Complex.I ∧
      ‖evenSubseqSum A‖ ^ 2 =
        ((evenSubseqCount A 1 : ℝ) - evenSubseqCount A (-1)) ^ 2 +
          ((evenSubseqCount A Complex.I : ℝ) - evenSubseqCount A (-Complex.I)) ^ 2 ∧
      (evenNormSqNat A : ℝ) = ‖evenSubseqSum A‖ ^ 2 ∧
      evenSubseqCount A 1 + evenSubseqCount A (-1) +
          evenSubseqCount A Complex.I + evenSubseqCount A (-Complex.I) = ℓ / 2 ∧
      evenNormSqNat A % 2 = (ℓ / 2) % 2 := by
  classical
  let E : Finset (Fin ℓ) := Finset.univ.filter (fun j : Fin ℓ ↦ Even j.val)
  have hfilt : ∀ b : ℂ, (E.filter (fun j ↦ A j = b)).card = evenSubseqCount A b := fun b ↦ by
    rw [evenSubseqCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
  have hcard : E.card = ∑ b ∈ quaternaryAlphabet, evenSubseqCount A b := by
    rw [Finset.card_eq_sum_card_fiberwise (fun j _ ↦ hA j)]
    exact Finset.sum_congr rfl fun b _ ↦ hfilt b
  have hsumE : evenSubseqSum A = ∑ b ∈ quaternaryAlphabet, (evenSubseqCount A b : ℂ) * b := by
    rw [evenSubseqSum_def, ← Finset.sum_fiberwise_of_maps_to (fun j _ ↦ hA j)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2, Finset.sum_const,
      hfilt b, nsmul_eq_mul]
  rw [sum_quaternaryAlphabet] at hsumE
  rw [card_filter_even hEven, sum_quaternaryAlphabet] at hcard
  have hsumA : evenSubseqSum A =
      ((evenSubseqCount A 1 : ℂ) - evenSubseqCount A (-1)) +
        ((evenSubseqCount A Complex.I : ℂ) - evenSubseqCount A (-Complex.I)) * Complex.I := by
    linear_combination hsumE
  let u : ℤ := (evenSubseqCount A 1 : ℤ) - evenSubseqCount A (-1)
  let v : ℤ := (evenSubseqCount A Complex.I : ℤ) - evenSubseqCount A (-Complex.I)
  have hsumZ : evenSubseqSum A = (u : ℂ) + (v : ℂ) * Complex.I := by
    dsimp [u, v]; push_cast; exact hsumA
  have hnormNat : (evenNormSqNat A : ℝ) = ‖evenSubseqSum A‖ ^ 2 := by
    rw [hsumZ, norm_sq_int_add_mul_I, evenNormSqNat_def]
  have hnormReal : ‖evenSubseqSum A‖ ^ 2 =
      ((evenSubseqCount A 1 : ℝ) - evenSubseqCount A (-1)) ^ 2 +
        ((evenSubseqCount A Complex.I : ℝ) - evenSubseqCount A (-Complex.I)) ^ 2 := by
    rw [← hnormNat, evenNormSqNat_def]; push_cast
    rw [int_natAbs_sq_cast_real u, int_natAbs_sq_cast_real v]
    dsimp [u, v]; push_cast; rfl
  have hpar : evenNormSqNat A % 2 = (ℓ / 2) % 2 := by
    have hZ : ((evenNormSqNat A : ℤ) % 2) = ((ℓ / 2 : ℕ) : ℤ) % 2 := by
      have hNatZ : (evenNormSqNat A : ℤ) = u ^ 2 + v ^ 2 := by
        rw [evenNormSqNat_def]; push_cast; rw [sq_abs, sq_abs]
      have hcardZ : (evenSubseqCount A 1 : ℤ) + evenSubseqCount A (-1) +
          evenSubseqCount A Complex.I + evenSubseqCount A (-Complex.I) = (ℓ / 2 : ℕ) := by
        exact_mod_cast hcard.symm
      have hu_mod := sub_sq_mod_two (evenSubseqCount A 1) (evenSubseqCount A (-1))
      have hv_mod := sub_sq_mod_two (evenSubseqCount A Complex.I) (evenSubseqCount A (-Complex.I))
      rw [hNatZ]; dsimp [u, v]; omega
    omega
  exact ⟨hsumA, hnormReal, hnormNat, hcard.symm, hpar⟩

/-- Natural-number value of `psd A (ℓ / 2)` for even-length quaternary sequences. -/
noncomputable def psdHalfNat {ℓ : ℕ} (A : Fin ℓ → ℂ) : ℕ :=
  ⌊psd A (ℓ / 2)⌋₊

theorem psdHalfNat_def {ℓ : ℕ} (A : Fin ℓ → ℂ) :
    psdHalfNat A = ⌊psd A (ℓ / 2)⌋₊ := by rfl

/-- For any positive even-length quaternary sequence `C`, `psd C (ℓ / 2)` is the real cast of
`psdHalfNat C`, and `psdHalfNat C` is a sum of two natural-number squares. -/
theorem coe_psdHalfNat_and_eq_sq_add_sq {ℓ : ℕ} (C : Fin ℓ → ℂ)
    (hℓ : 0 < ℓ) (hEven : Even ℓ) (hC : ∀ j, C j ∈ quaternaryAlphabet) :
    (psdHalfNat C : ℝ) = psd C (ℓ / 2) ∧ ∃ x y : ℕ, psdHalfNat C = x ^ 2 + y ^ 2 := by
  obtain ⟨u₀, v₀, hev, _⟩ := exists_int_sum_finset_of_mem_quaternaryAlphabet hC
    (Finset.univ.filter (fun j : Fin ℓ ↦ Even j.val))
  obtain ⟨u₁, v₁, hod, _⟩ := exists_int_sum_finset_of_mem_quaternaryAlphabet hC
    (Finset.univ.filter (fun j : Fin ℓ ↦ Odd j.val))
  have hdft : dft C (ℓ / 2) = ((u₀ - u₁ : ℤ) : ℂ) + ((v₀ - v₁ : ℤ) : ℂ) * Complex.I := by
    rw [dft_half_eq_evenSubseqSum_sub_oddSubseqSum hℓ hEven, evenSubseqSum_def, oddSubseqSum_def,
      hev, hod]
    push_cast; ring
  have hpsd : psd C (ℓ / 2) =
      (((u₀ - u₁).natAbs ^ 2 + (v₀ - v₁).natAbs ^ 2 : ℕ) : ℝ) := by
    rw [psd_eq_norm_dft_sq, hdft, norm_sq_int_add_mul_I]
  have hnat : psdHalfNat C = (u₀ - u₁).natAbs ^ 2 + (v₀ - v₁).natAbs ^ 2 := by
    rw [psdHalfNat_def, hpsd, Nat.floor_natCast]
  exact ⟨by rw [hnat, hpsd], ⟨(u₀ - u₁).natAbs, (v₀ - v₁).natAbs, hnat⟩⟩

/-- When `seqSum A = 0` on a positive even-length quaternary sequence `A`,
`psdHalfNat A = 4 * evenNormSqNat A` and `psdHalfNat A ≡ 2 * ℓ (mod 8)`. -/
theorem psdHalfNat_eq_four_mul_and_mod_eight {ℓ : ℕ} {A : Fin ℓ → ℂ}
    (hℓ : 0 < ℓ) (hEven : Even ℓ) (hA : ∀ j, A j ∈ quaternaryAlphabet) (hα : seqSum A = 0) :
    psdHalfNat A = 4 * evenNormSqNat A ∧ psdHalfNat A % 8 = (2 * ℓ) % 8 := by
  have hpsdA := (psd_half_A_eq hℓ hEven hα).1
  have hnorm := (evenSubseqCount_identities hEven hA).2.2.1
  have hpar := (evenSubseqCount_identities hEven hA).2.2.2.2
  have hcast : psd A (ℓ / 2) = ((4 * evenNormSqNat A : ℕ) : ℝ) := by
    rw [hpsdA, ← hnorm]; push_cast; ring
  have heq : psdHalfNat A = 4 * evenNormSqNat A := by
    rw [psdHalfNat_def, hcast, Nat.floor_natCast]
  refine ⟨heq, ?_⟩
  obtain ⟨k, rfl⟩ := hEven
  have hk : (k + k) / 2 = k := by omega
  rw [hk] at hpar; omega

/-- Half-frequency PSD sum identity on `ℕ` for a positive even-length quaternary Legendre pair:
`psdHalfNat A + psdHalfNat B = 2 * ℓ + 2`. -/
theorem psdHalfNat_add_eq {ℓ : ℕ} {A B : Fin ℓ → ℂ}
    (hℓ : 0 < ℓ) (hEven : Even ℓ) (hAB : IsQuaternaryLegendrePair A B) :
    psdHalfNat A + psdHalfNat B = 2 * ℓ + 2 := by
  obtain ⟨hA_mem, hB_mem, _⟩ := isQuaternaryLegendrePair_iff.mp hAB
  have hA := (coe_psdHalfNat_and_eq_sq_add_sq A hℓ hEven hA_mem).1
  have hB := (coe_psdHalfNat_and_eq_sq_add_sq B hℓ hEven hB_mem).1
  have h1 : 1 ≤ ℓ / 2 := by obtain ⟨k, rfl⟩ := hEven; omega
  have h2 : ℓ / 2 < ℓ := by obtain ⟨k, rfl⟩ := hEven; omega
  have hsum := hAB.psd_add_eq h1 h2
  rw [← hA, ← hB] at hsum
  exact_mod_cast hsum

private lemma eq_sq_add_sq_iff_fin_nine {n : ℕ} (hn : n ≤ 70) :
    (∃ x y : ℕ, n = x ^ 2 + y ^ 2) ↔ ∃ x y : Fin 9, n = x.val ^ 2 + y.val ^ 2 := by
  constructor
  · rintro ⟨x, y, rfl⟩
    exact ⟨⟨x, by nlinarith⟩, ⟨y, by nlinarith⟩, rfl⟩
  · rintro ⟨x, y, h⟩
    exact ⟨x.val, y.val, h⟩

/-- At length `ℓ = 6`, the natural numbers `a ≤ 14` with `a ≡ 4 (mod 8)` are `4` and `12`,
`12` is not a sum of two squares, and every balanced quaternary Legendre pair of length `6`
satisfies `(psd A 3, psd B 3) = (4, 10)`. -/
theorem psd_half_fin_six :
    (∀ a : ℕ, a ≤ 14 ∧ a % 8 = 4 ↔ a = 4 ∨ a = 12) ∧
      (¬ ∃ x y : ℕ, 12 = x ^ 2 + y ^ 2) ∧
      ∀ A B : Fin 6 → ℂ, IsBalancedQuaternaryLegendrePair A B →
        (psd A 3, psd B 3) = (4, 10) := by
  have hno12 : ¬ ∃ x y : ℕ, 12 = x ^ 2 + y ^ 2 := by
    rw [eq_sq_add_sq_iff_fin_nine (by decide)]; decide
  refine ⟨fun a ↦ ⟨fun ⟨h1, h2⟩ ↦ by omega, by rintro (rfl | rfl) <;> omega⟩, hno12,
    fun A B hAB ↦ ?_⟩
  have hℓ : 0 < 6 := by decide
  have hEven : Even 6 := by decide
  obtain ⟨hA_mem, hB_mem, _⟩ := isQuaternaryLegendrePair_iff.mp hAB.1
  have hsum := psdHalfNat_add_eq hℓ hEven hAB.1
  have hmod := (psdHalfNat_eq_four_mul_and_mod_eight hℓ hEven hA_mem hAB.2.1).2
  obtain ⟨cA, hsqA⟩ := coe_psdHalfNat_and_eq_sq_add_sq A hℓ hEven hA_mem
  obtain ⟨cB, _⟩ := coe_psdHalfNat_and_eq_sq_add_sq B hℓ hEven hB_mem
  rcases (by omega : psdHalfNat A = 4 ∨ psdHalfNat A = 12) with ha | ha
  · have hb : psdHalfNat B = 10 := by omega
    change (psd A (6 / 2), psd B (6 / 2)) = (4, 10)
    rw [← cA, ← cB, ha, hb]; norm_num
  · rw [ha] at hsqA; exact absurd hsqA hno12

/-! ### Divisible-by-4 speed-up and quarter-frequency congruences -/

/-- Sum of entries of `A : Fin ℓ → ℂ` at indices congruent to `r` modulo `4` (`α'_r`). -/
def modFourSubseqSum {ℓ : ℕ} (A : Fin ℓ → ℂ) (r : Fin 4) : ℂ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ j.val % 4 = r.val), A j

theorem modFourSubseqSum_def {ℓ : ℕ} (A : Fin ℓ → ℂ) (r : Fin 4) :
    modFourSubseqSum A r =
      ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ j.val % 4 = r.val), A j := by rfl

/-- Indexing bridge expressing `modFourSubseqSum A r` as `∑ s : Fin (ℓ / 4), A (4 * s + r)` when
`4 ∣ ℓ`. -/
theorem modFourSubseqSum_eq_sum_fin_quarter {ℓ : ℕ} (h4 : 4 ∣ ℓ) (A : Fin ℓ → ℂ) (r : Fin 4) :
    modFourSubseqSum A r =
      ∑ s : Fin (ℓ / 4), A ⟨4 * s.val + r.val, by have := r.isLt; omega⟩ := by
  rw [modFourSubseqSum_def]
  symm
  refine Finset.sum_bij
    (fun (s : Fin (ℓ / 4)) _ ↦ ⟨4 * s.val + r.val, by have := r.isLt; omega⟩)
    (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := r.isLt; omega⟩)
    (fun s₁ _ s₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  have hjr : j.val % 4 = r.val := (Finset.mem_filter.mp hj).2
  exact ⟨⟨j.val / 4, by have := j.isLt; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

private lemma card_filter_mod_four {ℓ : ℕ} (h4 : 4 ∣ ℓ) (r : Fin 4) :
    (Finset.univ.filter (fun j : Fin ℓ ↦ j.val % 4 = r.val)).card = ℓ / 4 := by
  have hbij : (Finset.univ.filter (fun j : Fin ℓ ↦ j.val % 4 = r.val)).card =
      (Finset.univ : Finset (Fin (ℓ / 4))).card := by
    symm
    refine Finset.card_bij
      (fun (s : Fin (ℓ / 4)) _ ↦ ⟨4 * s.val + r.val, by have := r.isLt; omega⟩)
      (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := r.isLt; omega⟩)
      (fun s₁ _ s₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun j hj ↦ ⟨⟨j.val / 4, by have := j.isLt; omega⟩, Finset.mem_univ _,
        Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
  simpa using hbij

/-- Identity `α'_0 + α'_2 = α_0`. -/
theorem modFourSubseqSum_zero_add_two {ℓ : ℕ} (A : Fin ℓ → ℂ) :
    modFourSubseqSum A 0 + modFourSubseqSum A 2 = evenSubseqSum A := by
  rw [modFourSubseqSum_def, modFourSubseqSum_def, evenSubseqSum_def]
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin ℓ ↦ j.val % 4 = 0))
      (Finset.univ.filter (fun j : Fin ℓ ↦ j.val % 4 = 2)) :=
    Finset.disjoint_filter.mpr fun j _ h0 h2 ↦ by omega
  have hunion : Finset.univ.filter (fun j : Fin ℓ ↦ j.val % 4 = 0) ∪
      Finset.univ.filter (fun j : Fin ℓ ↦ j.val % 4 = 2) =
      Finset.univ.filter (fun j : Fin ℓ ↦ Even j.val) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.even_iff]; omega
  simpa [hunion] using (Finset.sum_union hdisj (f := A)).symm

/-- Identity `α'_1 + α'_3 = α_1`. -/
theorem modFourSubseqSum_one_add_three {ℓ : ℕ} (A : Fin ℓ → ℂ) :
    modFourSubseqSum A 1 + modFourSubseqSum A 3 = oddSubseqSum A := by
  rw [modFourSubseqSum_def, modFourSubseqSum_def, oddSubseqSum_def]
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin ℓ ↦ j.val % 4 = 1))
      (Finset.univ.filter (fun j : Fin ℓ ↦ j.val % 4 = 3)) :=
    Finset.disjoint_filter.mpr fun j _ h1 h3 ↦ by omega
  have hunion : Finset.univ.filter (fun j : Fin ℓ ↦ j.val % 4 = 1) ∪
      Finset.univ.filter (fun j : Fin ℓ ↦ j.val % 4 = 3) =
      Finset.univ.filter (fun j : Fin ℓ ↦ Odd j.val) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.odd_iff]; omega
  simpa [hunion] using (Finset.sum_union hdisj (f := A)).symm

/-- Total sum `∑ r : Fin 4, modFourSubseqSum A r = seqSum A`. -/
theorem sum_modFourSubseqSum {ℓ : ℕ} (A : Fin ℓ → ℂ) :
    ∑ r : Fin 4, modFourSubseqSum A r = seqSum A := by
  rw [Fin.sum_univ_four]
  calc modFourSubseqSum A 0 + modFourSubseqSum A 1 + modFourSubseqSum A 2 + modFourSubseqSum A 3
      = (modFourSubseqSum A 0 + modFourSubseqSum A 2) +
          (modFourSubseqSum A 1 + modFourSubseqSum A 3) := by ring
    _ = seqSum A := by
        rw [modFourSubseqSum_zero_add_two, modFourSubseqSum_one_add_three,
          evenSubseqSum_add_oddSubseqSum]

private lemma dft_with_fourth_root {ℓ : ℕ} {w : ℂ} (hw4 : w ^ 4 = 1) (A : Fin ℓ → ℂ) :
    ∑ j : Fin ℓ, A j * w ^ j.val =
      ∑ r : Fin 4, modFourSubseqSum A r * w ^ r.val := by
  have hpow : ∀ n : ℕ, w ^ n = w ^ (n % 4) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, hw4, one_pow, one_mul]
  let g : Fin ℓ → Fin 4 := fun j ↦ ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hf : Finset.univ.filter (fun j : Fin ℓ ↦ g j = r) =
      Finset.univ.filter (fun j : Fin ℓ ↦ j.val % 4 = r.val) := by
    ext j; simp [g, Fin.ext_iff]
  rw [hf, modFourSubseqSum_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hpow j.val, (Finset.mem_filter.mp hj).2]

/-- Quarter-frequency DFT expansion `dft A (ℓ / 4) = α'_0 - α'_2 + (α'_1 - α'_3) * I` when
`0 < ℓ` and `4 ∣ ℓ`. -/
theorem dft_quarter_eq {ℓ : ℕ} (hℓ : 0 < ℓ) (h4 : 4 ∣ ℓ) (A : Fin ℓ → ℂ) :
    dft A (ℓ / 4) = modFourSubseqSum A 0 - modFourSubseqSum A 2 +
      (modFourSubseqSum A 1 - modFourSubseqSum A 3) * Complex.I := by
  rw [dft_def, dftWith_def]
  have hstep : ∑ j : Fin ℓ, A j * primRoot ℓ ^ (j.val * (ℓ / 4)) =
      ∑ j : Fin ℓ, A j * Complex.I ^ j.val :=
    Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm j.val, pow_mul, primRoot_pow_quarter hℓ h4]
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; ring
  rw [hstep, dft_with_fourth_root hI4, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, Complex.I_sq]
  change modFourSubseqSum A 0 * 1 + modFourSubseqSum A 1 * Complex.I +
        modFourSubseqSum A 2 * -1 + modFourSubseqSum A 3 * Complex.I ^ 3 = _
  calc modFourSubseqSum A 0 * 1 + modFourSubseqSum A 1 * Complex.I +
        modFourSubseqSum A 2 * -1 + modFourSubseqSum A 3 * Complex.I ^ 3
      = modFourSubseqSum A 0 - modFourSubseqSum A 2 +
          modFourSubseqSum A 1 * Complex.I +
          modFourSubseqSum A 3 * (Complex.I ^ 2 * Complex.I) := by ring
    _ = modFourSubseqSum A 0 - modFourSubseqSum A 2 +
          (modFourSubseqSum A 1 - modFourSubseqSum A 3) * Complex.I := by
          rw [Complex.I_sq]; ring

/-- Three-quarter-frequency DFT expansion `dft A (3 * (ℓ / 4)) = α'_0 - α'_2 - (α'_1 - α'_3) * I`
when `0 < ℓ` and `4 ∣ ℓ`. -/
theorem dft_three_quarter_eq {ℓ : ℕ} (hℓ : 0 < ℓ) (h4 : 4 ∣ ℓ) (A : Fin ℓ → ℂ) :
    dft A (3 * (ℓ / 4)) = modFourSubseqSum A 0 - modFourSubseqSum A 2 -
      (modFourSubseqSum A 1 - modFourSubseqSum A 3) * Complex.I := by
  rw [dft_def, dftWith_def]
  have hstep : ∑ j : Fin ℓ, A j * primRoot ℓ ^ (j.val * (3 * (ℓ / 4))) =
      ∑ j : Fin ℓ, A j * (-Complex.I) ^ j.val :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_comm j.val, pow_mul, primRoot_pow_three_quarter hℓ h4]
  have hmI4 : (-Complex.I) ^ 4 = 1 := by
    calc (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; ring
  rw [hstep, dft_with_fourth_root hmI4, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  change modFourSubseqSum A 0 * 1 + modFourSubseqSum A 1 * -Complex.I +
        modFourSubseqSum A 2 * (-Complex.I) ^ 2 + modFourSubseqSum A 3 * (-Complex.I) ^ 3 = _
  calc modFourSubseqSum A 0 * 1 + modFourSubseqSum A 1 * -Complex.I +
        modFourSubseqSum A 2 * (-Complex.I) ^ 2 + modFourSubseqSum A 3 * (-Complex.I) ^ 3
      = modFourSubseqSum A 0 + modFourSubseqSum A 2 * Complex.I ^ 2 -
          modFourSubseqSum A 1 * Complex.I -
          modFourSubseqSum A 3 * (Complex.I ^ 2 * Complex.I) := by ring
    _ = modFourSubseqSum A 0 - modFourSubseqSum A 2 -
          (modFourSubseqSum A 1 - modFourSubseqSum A 3) * Complex.I := by
          rw [Complex.I_sq]; ring

/-- Natural-number value of `psd A (ℓ / 4)` for `4 ∣ ℓ`. -/
noncomputable def psdQuarterNat {ℓ : ℕ} (A : Fin ℓ → ℂ) : ℕ :=
  ⌊psd A (ℓ / 4)⌋₊

theorem psdQuarterNat_def {ℓ : ℕ} (A : Fin ℓ → ℂ) :
    psdQuarterNat A = ⌊psd A (ℓ / 4)⌋₊ := by rfl

/-- Natural-number value of `psd A (3 * (ℓ / 4))` for `4 ∣ ℓ`. -/
noncomputable def psdThreeQuarterNat {ℓ : ℕ} (A : Fin ℓ → ℂ) : ℕ :=
  ⌊psd A (3 * (ℓ / 4))⌋₊

theorem psdThreeQuarterNat_def {ℓ : ℕ} (A : Fin ℓ → ℂ) :
    psdThreeQuarterNat A = ⌊psd A (3 * (ℓ / 4))⌋₊ := by rfl

/-- When `0 < ℓ`, `4 ∣ ℓ`, and `C` takes values in `quaternaryAlphabet`, both `dft C (ℓ / 4)` and
`dft C (3 * (ℓ / 4))` are Gaussian integers, and `psdQuarterNat C` and `psdThreeQuarterNat C` are
exact casts of `psd C (ℓ / 4)` and `psd C (3 * (ℓ / 4))` equal to sums of two squares. -/
theorem dft_and_psd_quarter_gaussian {ℓ : ℕ} (C : Fin ℓ → ℂ)
    (hℓ : 0 < ℓ) (h4 : 4 ∣ ℓ) (hC : ∀ j, C j ∈ quaternaryAlphabet) :
    (∃ x y : ℤ, dft C (ℓ / 4) = (x : ℂ) + (y : ℂ) * Complex.I) ∧
      (∃ x y : ℤ, dft C (3 * (ℓ / 4)) = (x : ℂ) + (y : ℂ) * Complex.I) ∧
      (psdQuarterNat C : ℝ) = psd C (ℓ / 4) ∧
      (∃ x y : ℕ, psdQuarterNat C = x ^ 2 + y ^ 2) ∧
      (psdThreeQuarterNat C : ℝ) = psd C (3 * (ℓ / 4)) ∧
      (∃ x y : ℕ, psdThreeQuarterNat C = x ^ 2 + y ^ 2) := by
  obtain ⟨x₀, y₀, h0, _⟩ := exists_int_sum_finset_of_mem_quaternaryAlphabet hC
    (Finset.univ.filter (fun j : Fin ℓ ↦ j.val % 4 = 0))
  obtain ⟨x₁, y₁, h1, _⟩ := exists_int_sum_finset_of_mem_quaternaryAlphabet hC
    (Finset.univ.filter (fun j : Fin ℓ ↦ j.val % 4 = 1))
  obtain ⟨x₂, y₂, h2, _⟩ := exists_int_sum_finset_of_mem_quaternaryAlphabet hC
    (Finset.univ.filter (fun j : Fin ℓ ↦ j.val % 4 = 2))
  obtain ⟨x₃, y₃, h3, _⟩ := exists_int_sum_finset_of_mem_quaternaryAlphabet hC
    (Finset.univ.filter (fun j : Fin ℓ ↦ j.val % 4 = 3))
  let a₁ : ℤ := x₀ - x₂ - (y₁ - y₃)
  let b₁ : ℤ := y₀ - y₂ + (x₁ - x₃)
  let a₃ : ℤ := x₀ - x₂ + (y₁ - y₃)
  let b₃ : ℤ := y₀ - y₂ - (x₁ - x₃)
  have hdft1 : dft C (ℓ / 4) = (a₁ : ℂ) + (b₁ : ℂ) * Complex.I := by
    rw [dft_quarter_eq hℓ h4, modFourSubseqSum_def, modFourSubseqSum_def, modFourSubseqSum_def,
      modFourSubseqSum_def]
    dsimp [a₁, b₁] at *
    rw [h0, h1, h2, h3]; push_cast
    linear_combination ((y₁ : ℂ) - y₃) * Complex.I_sq
  have hdft3 : dft C (3 * (ℓ / 4)) = (a₃ : ℂ) + (b₃ : ℂ) * Complex.I := by
    rw [dft_three_quarter_eq hℓ h4, modFourSubseqSum_def, modFourSubseqSum_def,
      modFourSubseqSum_def, modFourSubseqSum_def]
    dsimp [a₃, b₃] at *
    rw [h0, h1, h2, h3]; push_cast
    linear_combination -((y₁ : ℂ) - y₃) * Complex.I_sq
  have hpsd1 : psd C (ℓ / 4) = ((a₁.natAbs ^ 2 + b₁.natAbs ^ 2 : ℕ) : ℝ) := by
    rw [psd_eq_norm_dft_sq, hdft1, norm_sq_int_add_mul_I]
  have hpsd3 : psd C (3 * (ℓ / 4)) = ((a₃.natAbs ^ 2 + b₃.natAbs ^ 2 : ℕ) : ℝ) := by
    rw [psd_eq_norm_dft_sq, hdft3, norm_sq_int_add_mul_I]
  have hnat1 : psdQuarterNat C = a₁.natAbs ^ 2 + b₁.natAbs ^ 2 := by
    rw [psdQuarterNat_def, hpsd1, Nat.floor_natCast]
  have hnat3 : psdThreeQuarterNat C = a₃.natAbs ^ 2 + b₃.natAbs ^ 2 := by
    rw [psdThreeQuarterNat_def, hpsd3, Nat.floor_natCast]
  exact ⟨⟨a₁, b₁, hdft1⟩, ⟨a₃, b₃, hdft3⟩, by rw [hnat1, hpsd1], ⟨a₁.natAbs, b₁.natAbs, hnat1⟩,
    by rw [hnat3, hpsd3], ⟨a₃.natAbs, b₃.natAbs, hnat3⟩⟩

/-- Quarter-frequency PSD identities in terms of `modFourSubseqSum` and `evenSubseqSum` when
`0 < ℓ`, `4 ∣ ℓ`, and `seqSum A = 0`. -/
theorem psd_quarter_A_eq {ℓ : ℕ} {A : Fin ℓ → ℂ} (hℓ : 0 < ℓ) (h4 : 4 ∣ ℓ)
    (hα : seqSum A = 0) :
    psd A (ℓ / 4) = ‖modFourSubseqSum A 0 - modFourSubseqSum A 2 +
        (modFourSubseqSum A 1 - modFourSubseqSum A 3) * Complex.I‖ ^ 2 ∧
      psd A (ℓ / 4) = ‖2 * modFourSubseqSum A 0 - evenSubseqSum A +
        (2 * modFourSubseqSum A 1 + evenSubseqSum A) * Complex.I‖ ^ 2 ∧
      psd A (3 * (ℓ / 4)) = ‖2 * modFourSubseqSum A 0 - evenSubseqSum A -
        (2 * modFourSubseqSum A 1 + evenSubseqSum A) * Complex.I‖ ^ 2 := by
  have h02 := modFourSubseqSum_zero_add_two A
  have h13 : modFourSubseqSum A 1 + modFourSubseqSum A 3 = -evenSubseqSum A := by
    have hsum := (evenSubseqSum_add_oddSubseqSum A).trans hα
    linear_combination modFourSubseqSum_one_add_three A + hsum
  have heq1 : modFourSubseqSum A 0 - modFourSubseqSum A 2 +
      (modFourSubseqSum A 1 - modFourSubseqSum A 3) * Complex.I =
      2 * modFourSubseqSum A 0 - evenSubseqSum A +
        (2 * modFourSubseqSum A 1 + evenSubseqSum A) * Complex.I := by
    linear_combination -h02 - h13 * Complex.I
  have heq3 : modFourSubseqSum A 0 - modFourSubseqSum A 2 -
      (modFourSubseqSum A 1 - modFourSubseqSum A 3) * Complex.I =
      2 * modFourSubseqSum A 0 - evenSubseqSum A -
        (2 * modFourSubseqSum A 1 + evenSubseqSum A) * Complex.I := by
    linear_combination -h02 + h13 * Complex.I
  exact ⟨by rw [psd_eq_norm_dft_sq, dft_quarter_eq hℓ h4],
    by rw [psd_eq_norm_dft_sq, dft_quarter_eq hℓ h4, heq1],
    by rw [psd_eq_norm_dft_sq, dft_three_quarter_eq hℓ h4, heq3]⟩

/-- Polarization identity `‖x + 2 * y‖ ^ 2 = ‖x‖ ^ 2 + 4 * ‖y‖ ^ 2 + 4 * (x * star y).re`. -/
theorem norm_add_two_mul_sq (x y : ℂ) :
    ‖x + 2 * y‖ ^ 2 = ‖x‖ ^ 2 + 4 * ‖y‖ ^ 2 + 4 * (x * star y).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma half_sum_two_squares {n : ℕ} (hEven : Even n) (hsq : ∃ x y : ℕ, n = x ^ 2 + y ^ 2) :
    ∃ a b : ℕ, n / 2 = a ^ 2 + b ^ 2 := by
  obtain ⟨x, y, rfl⟩ := hsq
  obtain ⟨m, hm⟩ := hEven
  have hmZ : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = (m : ℤ) + (m : ℤ) := by exact_mod_cast hm
  have hpar : ((x : ℤ) + y) % 2 = 0 ∧ ((x : ℤ) - y) % 2 = 0 := by
    rcases Int.even_or_odd ((x : ℤ) + y) with ⟨k, hk⟩ | ⟨k, hk⟩
    · omega
    · exfalso
      have h1 : (2 * k + 1) ^ 2 - ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) = 2 * x * y := by
        rw [← hk]; ring
      have h2 : (2 * k + 1) ^ 2 = 4 * k ^ 2 + 4 * k + 1 := by ring
      have hcon : 2 * ((m : ℤ) + (x : ℤ) * y - 2 * k ^ 2 - 2 * k) = 1 := by linarith
      omega
  obtain ⟨a, ha⟩ : 2 ∣ (x : ℤ) + y := Int.dvd_iff_emod_eq_zero.mpr hpar.1
  obtain ⟨b, hb⟩ : 2 ∣ (x : ℤ) - y := Int.dvd_iff_emod_eq_zero.mpr hpar.2
  have hid : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = 2 * ((a.natAbs ^ 2 + b.natAbs ^ 2 : ℕ) : ℤ) := by
    push_cast; rw [sq_abs, sq_abs]
    have h4 : 2 * ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) = ((x : ℤ) + y) ^ 2 + ((x : ℤ) - y) ^ 2 := by ring
    have h4' : 2 * ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) = 4 * (a ^ 2 + b ^ 2) := by
      rw [h4, ha, hb]; ring
    omega
  have hnat : x ^ 2 + y ^ 2 = 2 * (a.natAbs ^ 2 + b.natAbs ^ 2) := by exact_mod_cast hid
  exact ⟨a.natAbs, b.natAbs, by omega⟩

private lemma sq_add_sq_mod_four_ne_three (a b : ℕ) : (a ^ 2 + b ^ 2) % 4 ≠ 3 := by
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  have hsq : ∀ n : ℕ, (n ^ 2) % 4 = ((n % 4) ^ 2) % 4 := fun n ↦ by
    rw [pow_two, Nat.mul_mod, ← pow_two]
  rw [Nat.add_mod, hsq a, hsq b]
  rcases ha with h1 | h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 | h2 <;> simp [h1, h2]

private lemma quarter_expansion_mod_eight {ℓ : ℕ} {A : Fin ℓ → ℂ}
    (hℓ : 0 < ℓ) (h4 : 4 ∣ ℓ) (hA : ∀ j, A j ∈ quaternaryAlphabet) (hα : seqSum A = 0) :
    ∃ u v : ℤ, evenSubseqSum A = (u : ℂ) + (v : ℂ) * Complex.I ∧
      (u + v) % 2 = 0 ∧
      (psdQuarterNat A : ℤ) % 8 = (2 * (u ^ 2 + v ^ 2)) % 8 ∧
      (psdThreeQuarterNat A : ℤ) % 8 = (2 * (u ^ 2 + v ^ 2)) % 8 := by
  have hEven : Even ℓ := by obtain ⟨m, rfl⟩ := h4; exact ⟨2 * m, by ring⟩
  obtain ⟨u, v, huv, huv_par⟩ := exists_int_sum_finset_of_mem_quaternaryAlphabet hA
    (Finset.univ.filter (fun j : Fin ℓ ↦ Even j.val))
  rw [← evenSubseqSum_def] at huv
  rw [card_filter_even hEven] at huv_par
  have huv_even : (u + v) % 2 = 0 := by obtain ⟨m, rfl⟩ := h4; omega
  obtain ⟨x₀, y₀, h0, h0_par⟩ := exists_int_sum_finset_of_mem_quaternaryAlphabet hA
    (Finset.univ.filter (fun j : Fin ℓ ↦ j.val % 4 = (0 : Fin 4).val))
  obtain ⟨x₁, y₁, h1, h1_par⟩ := exists_int_sum_finset_of_mem_quaternaryAlphabet hA
    (Finset.univ.filter (fun j : Fin ℓ ↦ j.val % 4 = (1 : Fin 4).val))
  rw [← modFourSubseqSum_def] at h0 h1
  rw [card_filter_mod_four h4 0] at h0_par
  rw [card_filter_mod_four h4 1] at h1_par
  have hxy_even : (x₀ + y₀ + x₁ + y₁) % 2 = 0 := by omega
  have hpsd := psd_quarter_A_eq hℓ h4 hα
  obtain ⟨_, _, hc1, _, hc3, _⟩ := dft_and_psd_quarter_gaussian A hℓ h4 hA
  have hq1 : (psdQuarterNat A : ℤ) =
      (2 * x₀ - u - 2 * y₁ - v) ^ 2 + (2 * y₀ - v + 2 * x₁ + u) ^ 2 := by
    have hR : (psdQuarterNat A : ℝ) =
        (((2 * x₀ - u - 2 * y₁ - v).natAbs ^ 2 +
          (2 * y₀ - v + 2 * x₁ + u).natAbs ^ 2 : ℕ) : ℝ) := by
      rw [hc1, hpsd.2.1, h0, h1, huv]
      have hz : 2 * ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I) - ((u : ℂ) + (v : ℂ) * Complex.I) +
          (2 * ((x₁ : ℂ) + (y₁ : ℂ) * Complex.I) + ((u : ℂ) + (v : ℂ) * Complex.I)) *
            Complex.I =
          ((2 * x₀ - u - 2 * y₁ - v : ℤ) : ℂ) +
            ((2 * y₀ - v + 2 * x₁ + u : ℤ) : ℂ) * Complex.I := by
        push_cast; linear_combination (2 * (y₁ : ℂ) + v) * Complex.I_sq
      rw [hz, norm_sq_int_add_mul_I]
    have hN : psdQuarterNat A =
        (2 * x₀ - u - 2 * y₁ - v).natAbs ^ 2 + (2 * y₀ - v + 2 * x₁ + u).natAbs ^ 2 := by
      exact_mod_cast hR
    rw [hN]; push_cast; rw [sq_abs, sq_abs]
  have hq3 : (psdThreeQuarterNat A : ℤ) =
      (2 * x₀ - u + 2 * y₁ + v) ^ 2 + (2 * y₀ - v - 2 * x₁ - u) ^ 2 := by
    have hR : (psdThreeQuarterNat A : ℝ) =
        (((2 * x₀ - u + 2 * y₁ + v).natAbs ^ 2 +
          (2 * y₀ - v - 2 * x₁ - u).natAbs ^ 2 : ℕ) : ℝ) := by
      rw [hc3, hpsd.2.2, h0, h1, huv]
      have hz : 2 * ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I) - ((u : ℂ) + (v : ℂ) * Complex.I) -
          (2 * ((x₁ : ℂ) + (y₁ : ℂ) * Complex.I) + ((u : ℂ) + (v : ℂ) * Complex.I)) *
            Complex.I =
          ((2 * x₀ - u + 2 * y₁ + v : ℤ) : ℂ) +
            ((2 * y₀ - v - 2 * x₁ - u : ℤ) : ℂ) * Complex.I := by
        push_cast; linear_combination -(2 * (y₁ : ℂ) + v) * Complex.I_sq
      rw [hz, norm_sq_int_add_mul_I]
    have hN : psdThreeQuarterNat A =
        (2 * x₀ - u + 2 * y₁ + v).natAbs ^ 2 + (2 * y₀ - v - 2 * x₁ - u).natAbs ^ 2 := by
      exact_mod_cast hR
    rw [hN]; push_cast; rw [sq_abs, sq_abs]
  obtain ⟨k, hk⟩ : 2 ∣ u + v := Int.dvd_iff_emod_eq_zero.mpr huv_even
  obtain ⟨m, hm⟩ : 2 ∣ u - v := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨t₁, ht₁⟩ : 2 ∣ (x₀ - y₁) + (y₀ + x₁) := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨t₃, ht₃⟩ : 2 ∣ (x₀ + y₁) + (y₀ - x₁) := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  have h8_1 : (psdQuarterNat A : ℤ) =
      8 * ((2 * t₁ ^ 2 - (x₀ - y₁) * (y₀ + x₁)) - ((x₀ - y₁) * k - (x₁ + y₀) * m)) +
        2 * (u ^ 2 + v ^ 2) := by
    rw [hq1]
    calc (2 * x₀ - u - 2 * y₁ - v) ^ 2 + (2 * y₀ - v + 2 * x₁ + u) ^ 2
        = 4 * (((x₀ - y₁) + (y₀ + x₁)) ^ 2 - 2 * ((x₀ - y₁) * (y₀ + x₁))) -
            4 * ((x₀ - y₁) * (u + v) - (x₁ + y₀) * (u - v)) + 2 * (u ^ 2 + v ^ 2) := by ring
      _ = 8 * ((2 * t₁ ^ 2 - (x₀ - y₁) * (y₀ + x₁)) - ((x₀ - y₁) * k - (x₁ + y₀) * m)) +
            2 * (u ^ 2 + v ^ 2) := by rw [ht₁, hk, hm]; ring
  have h8_3 : (psdThreeQuarterNat A : ℤ) =
      8 * ((2 * t₃ ^ 2 - (x₀ + y₁) * (y₀ - x₁)) - ((x₀ + y₁) * m + (y₀ - x₁) * k)) +
        2 * (u ^ 2 + v ^ 2) := by
    rw [hq3]
    calc (2 * x₀ - u + 2 * y₁ + v) ^ 2 + (2 * y₀ - v - 2 * x₁ - u) ^ 2
        = 4 * (((x₀ + y₁) + (y₀ - x₁)) ^ 2 - 2 * ((x₀ + y₁) * (y₀ - x₁))) -
            4 * ((x₀ + y₁) * (u - v) + (y₀ - x₁) * (u + v)) + 2 * (u ^ 2 + v ^ 2) := by ring
      _ = 8 * ((2 * t₃ ^ 2 - (x₀ + y₁) * (y₀ - x₁)) - ((x₀ + y₁) * m + (y₀ - x₁) * k)) +
            2 * (u ^ 2 + v ^ 2) := by rw [ht₃, hk, hm]; ring
  exact ⟨u, v, huv, huv_even, by rw [h8_1]; omega, by rw [h8_3]; omega⟩

/-- Quarter-frequency PSD congruences when `0 < ℓ` and `4 ∣ ℓ` on a balanced quaternary Legendre
pair: `psdQuarterNat A ≡ 0 (mod 8)` and `psdThreeQuarterNat A ≡ 0 (mod 8)`, with half-values
`psdQuarterNat B / 2` and `psdThreeQuarterNat B / 2` equal to sums of two squares. -/
theorem psdQuarterNat_mod_eight {ℓ : ℕ} {A B : Fin ℓ → ℂ}
    (hℓ : 0 < ℓ) (h4 : 4 ∣ ℓ) (hAB : IsQuaternaryLegendrePair A B) (hα : seqSum A = 0) :
    psdQuarterNat A + psdQuarterNat B = 2 * ℓ + 2 ∧
      psdThreeQuarterNat A + psdThreeQuarterNat B = 2 * ℓ + 2 ∧
      psdQuarterNat A % 4 = 0 ∧
      (∃ a b : ℕ, psdQuarterNat B / 2 = a ^ 2 + b ^ 2) ∧
      psdQuarterNat B % 8 ≠ 6 ∧
      psdQuarterNat A % 8 = 0 ∧
      psdThreeQuarterNat A % 8 = 0 := by
  obtain ⟨hA_mem, hB_mem, _⟩ := isQuaternaryLegendrePair_iff.mp hAB
  obtain ⟨u, v, _, huv_even, hmod1, hmod3⟩ := quarter_expansion_mod_eight hℓ h4 hA_mem hα
  obtain ⟨_, _, hcA1, _, hcA3, _⟩ := dft_and_psd_quarter_gaussian A hℓ h4 hA_mem
  obtain ⟨_, _, hcB1, hsqB1, hcB3, hsqB3⟩ := dft_and_psd_quarter_gaussian B hℓ h4 hB_mem
  have hsum1 : psdQuarterNat A + psdQuarterNat B = 2 * ℓ + 2 := by
    have h := hAB.psd_add_eq (s := ℓ / 4) (by omega) (by omega)
    rw [← hcA1, ← hcB1] at h; exact_mod_cast h
  have hsum3 : psdThreeQuarterNat A + psdThreeQuarterNat B = 2 * ℓ + 2 := by
    have h := hAB.psd_add_eq (s := 3 * (ℓ / 4)) (by omega) (by omega)
    rw [← hcA3, ← hcB3] at h; exact_mod_cast h
  obtain ⟨k, hk⟩ : 2 ∣ u + v := Int.dvd_iff_emod_eq_zero.mpr huv_even
  have ht : u ^ 2 + v ^ 2 = 2 * (2 * k ^ 2 - u * v) := by
    calc u ^ 2 + v ^ 2 = (u + v) ^ 2 - 2 * (u * v) := by ring
      _ = 2 * (2 * k ^ 2 - u * v) := by rw [hk]; ring
  have hA1_mod4 : psdQuarterNat A % 4 = 0 := by rw [ht] at hmod1; omega
  have hA3_mod4 : psdThreeQuarterNat A % 4 = 0 := by rw [ht] at hmod3; omega
  have hhalfB1 := half_sum_two_squares (Nat.even_iff.mpr (by omega)) hsqB1
  have hhalfB3 := half_sum_two_squares (Nat.even_iff.mpr (by omega)) hsqB3
  have hB1_ne6 : psdQuarterNat B % 8 ≠ 6 := by
    obtain ⟨a, b, hab⟩ := hhalfB1
    have := sq_add_sq_mod_four_ne_three a b; omega
  have hB3_ne6 : psdThreeQuarterNat B % 8 ≠ 6 := by
    obtain ⟨a, b, hab⟩ := hhalfB3
    have := sq_add_sq_mod_four_ne_three a b; omega
  exact ⟨hsum1, hsum3, hA1_mod4, hhalfB1, hB1_ne6, by omega, by omega⟩

/-- Divisible-by-`4` parity refinement: when `0 < ℓ` and `4 ∣ ℓ` on a balanced quaternary Legendre
pair, `evenSubseqSum A = u + v * I` has even integer coordinates `u, v`, and
`psdHalfNat A ≡ 0 (mod 16)`. -/
theorem psdHalfNat_mod_sixteen {ℓ : ℕ} {A B : Fin ℓ → ℂ}
    (hℓ : 0 < ℓ) (h4 : 4 ∣ ℓ) (hAB : IsQuaternaryLegendrePair A B) (hα : seqSum A = 0) :
    (∃ u v : ℤ, evenSubseqSum A = (u : ℂ) + (v : ℂ) * Complex.I ∧ Even u ∧ Even v) ∧
      psdHalfNat A % 16 = 0 := by
  obtain ⟨hA_mem, _, _⟩ := isQuaternaryLegendrePair_iff.mp hAB
  obtain ⟨u, v, huv, huv_even, hmod1, _⟩ := quarter_expansion_mod_eight hℓ h4 hA_mem hα
  have hA8 := (psdQuarterNat_mod_eight hℓ h4 hAB hα).2.2.2.2.2.1
  have hnot_odd : ¬ (Odd u ∧ Odd v) := by
    rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    have hsq : 2 * ((2 * a + 1) ^ 2 + (2 * b + 1) ^ 2) = 8 * (a ^ 2 + a + b ^ 2 + b) + 4 := by
      ring
    rw [hsq] at hmod1; omega
  have hev_u : Even u := by
    rcases Int.even_or_odd u with hu | hu
    · exact hu
    · exfalso; apply hnot_odd ⟨hu, ?_⟩
      rcases Int.even_or_odd v with ⟨b, rfl⟩ | hv
      · obtain ⟨a, rfl⟩ := hu; omega
      · exact hv
  have hev_v : Even v := by
    rcases Int.even_or_odd v with hv | hv
    · exact hv
    · exfalso; obtain ⟨a, rfl⟩ := hev_u; obtain ⟨b, rfl⟩ := hv; omega
  have hEven : Even ℓ := by obtain ⟨m, rfl⟩ := h4; exact ⟨2 * m, by ring⟩
  have hpsd_half := (psdHalfNat_eq_four_mul_and_mod_eight hℓ hEven hA_mem hα).1
  have hnorm_eq : (evenNormSqNat A : ℝ) = ((u.natAbs ^ 2 + v.natAbs ^ 2 : ℕ) : ℝ) := by
    rw [(evenSubseqCount_identities hEven hA_mem).2.2.1, huv, norm_sq_int_add_mul_I]
  have hnorm_nat : evenNormSqNat A = u.natAbs ^ 2 + v.natAbs ^ 2 := by exact_mod_cast hnorm_eq
  obtain ⟨a, rfl⟩ := hev_u
  obtain ⟨b, rfl⟩ := hev_v
  have hdiv4 : (evenNormSqNat A : ℤ) = 4 * (a ^ 2 + b ^ 2) := by
    rw [hnorm_nat]; push_cast; rw [sq_abs, sq_abs]; ring
  exact ⟨⟨a + a, b + b, huv, ⟨a, rfl⟩, ⟨b, rfl⟩⟩, by rw [hpsd_half]; omega⟩

/-- Equivalence between sum-of-two-squares representability of `n ≠ 0` and absence of prime
divisors `p ≡ 3 (mod 4)` in `(n : ℚ).squarefreePart`. -/
theorem eq_sq_add_sq_iff_not_dvd_squarefreePart {n : ℕ} (hn : n ≠ 0) :
    (∃ x y : ℕ, n = x ^ 2 + y ^ 2) ↔
      ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ ((p : ℤ) ∣ (n : ℚ).squarefreePart) := by
  rw [Nat.eq_sq_add_sq_iff]
  have hq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  constructor
  · intro h p hp hp3 hdvd
    have : Fact p.Prime := ⟨hp⟩
    have hval : padicValRat p (n : ℚ) = (padicValNat p n : ℤ) := by
      rw [Nat.padicValNat_def]; exact padicValRat.of_nat
    rw [Rat.prime_dvd_squarefreePart_iff hq, hval, Int.odd_natCast, ← Nat.not_even_iff_odd]
      at hdvd
    by_cases hpn : p ∣ n
    · exact hdvd (h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩) hp3)
    · rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hpn] at hdvd
      exact hdvd Even.zero
  · intro h p hp hp3
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hp_prime⟩
    have hval : padicValRat p (n : ℚ) = (padicValNat p n : ℤ) := by
      rw [Nat.padicValNat_def]; exact padicValRat.of_nat
    have hndvd := h p hp_prime hp3
    rw [Rat.prime_dvd_squarefreePart_iff hq, hval, Int.odd_natCast, Nat.not_odd_iff_even] at hndvd
    exact hndvd

/-- At length `ℓ = 32`, the pairs `(a, 66 - a)` with `a ≤ 66` and `a ≡ 0 (mod 16)` are
`{(0, 66), (16, 50), (32, 34), (48, 18), (64, 2)}`, `48` and `66` are not sums of two squares, and
every balanced quaternary Legendre pair of length `32` satisfies
`(psdHalfNat A, psdHalfNat B) ∈ {(16, 50), (32, 34), (64, 2)}`. -/
theorem example_five_psdHalfNat_fin_32 :
    (∀ a : ℕ, a ≤ 66 ∧ a % 16 = 0 ↔
        (a, 66 - a) ∈ ({(0, 66), (16, 50), (32, 34), (48, 18), (64, 2)} : Set (ℕ × ℕ))) ∧
      (¬ ∃ x y : ℕ, 48 = x ^ 2 + y ^ 2) ∧
      (¬ ∃ x y : ℕ, 66 = x ^ 2 + y ^ 2) ∧
      ∀ A B : Fin 32 → ℂ, IsBalancedQuaternaryLegendrePair A B →
        (psdHalfNat A, psdHalfNat B) ∈ ({(16, 50), (32, 34), (64, 2)} : Set (ℕ × ℕ)) := by
  have hno48 : ¬ ∃ x y : ℕ, 48 = x ^ 2 + y ^ 2 := by
    rw [eq_sq_add_sq_iff_fin_nine (by decide)]; decide
  have hno66 : ¬ ∃ x y : ℕ, 66 = x ^ 2 + y ^ 2 := by
    rw [eq_sq_add_sq_iff_fin_nine (by decide)]; decide
  refine ⟨fun a ↦ ?_, hno48, hno66, fun A B hAB ↦ ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; omega
  · have hℓ : 0 < 32 := by decide
    have hEven : Even 32 := by decide
    obtain ⟨hA_mem, hB_mem, _⟩ := isQuaternaryLegendrePair_iff.mp hAB.1
    have hsum := psdHalfNat_add_eq hℓ hEven hAB.1
    have h16 := (psdHalfNat_mod_sixteen hℓ (by decide) hAB.1 hAB.2.1).2
    obtain ⟨_, hsqA⟩ := coe_psdHalfNat_and_eq_sq_add_sq A hℓ hEven hA_mem
    obtain ⟨_, hsqB⟩ := coe_psdHalfNat_and_eq_sq_add_sq B hℓ hEven hB_mem
    rcases (by omega : psdHalfNat A = 0 ∨ psdHalfNat A = 16 ∨ psdHalfNat A = 32 ∨
        psdHalfNat A = 48 ∨ psdHalfNat A = 64) with h0 | h16' | h32 | h48 | h64
    · exfalso; have hb : psdHalfNat B = 66 := by omega
      rw [hb] at hsqB; exact hno66 hsqB
    · simp [h16', (by omega : psdHalfNat B = 50)]
    · simp [h32, (by omega : psdHalfNat B = 34)]
    · exfalso; rw [h48] at hsqA; exact hno48 hsqA
    · simp [h64, (by omega : psdHalfNat B = 2)]

/-- Spectral and arithmetic properties of balanced even-length quaternary Legendre pairs at
frequencies `ℓ / 2`, `ℓ / 4`, and `3 * (ℓ / 4)`. -/
theorem proposition_one {ℓ : ℕ} {A B : Fin ℓ → ℂ}
    (hℓ_pos : 0 < ℓ) (hEven : Even ℓ) (hAB : IsQuaternaryLegendrePair A B)
    (hα : seqSum A = 0) (hβ : seqSum B = 1 + Complex.I) :
    (∃ mA mB : ℕ,
        psd A (ℓ / 2) = (mA : ℝ) ∧
        psd B (ℓ / 2) = (mB : ℝ) ∧
        mA % 8 = (2 * ℓ) % 8 ∧
        mB = 2 * ℓ + 2 - mA ∧
        (∃ x y : ℕ, mA = x ^ 2 + y ^ 2) ∧
        (∃ x y : ℕ, mB = x ^ 2 + y ^ 2) ∧
        (∀ p : ℕ, p.Prime → p % 4 = 3 → mA ≠ 0 → ¬ ((p : ℤ) ∣ (mA : ℚ).squarefreePart)) ∧
        (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ ((p : ℤ) ∣ (mB : ℚ).squarefreePart))) ∧
      (psd A (ℓ / 2) = 4 * ‖evenSubseqSum A‖ ^ 2 ∧
        psd A (ℓ / 2) = 4 * ‖oddSubseqSum A‖ ^ 2 ∧
        psd B (ℓ / 2) = ‖2 * evenSubseqSum B - 1 - Complex.I‖ ^ 2 ∧
        psd B (ℓ / 2) = ‖2 * oddSubseqSum B - 1 - Complex.I‖ ^ 2) ∧
      (4 ∣ ℓ →
        (∃ mA : ℕ, psd A (ℓ / 2) = (mA : ℝ) ∧ mA % 16 = 0) ∧
        (∃ qA qB : ℕ,
          psd A (ℓ / 4) = (qA : ℝ) ∧
          psd B (ℓ / 4) = (qB : ℝ) ∧
          qA % 8 = 0 ∧
          qB = 2 * ℓ + 2 - qA ∧
          (∃ x y : ℕ, qA = x ^ 2 + y ^ 2) ∧
          (∃ x y : ℕ, qB = x ^ 2 + y ^ 2) ∧
          (∀ p : ℕ, p.Prime → p % 4 = 3 → qA ≠ 0 → ¬ ((p : ℤ) ∣ (qA : ℚ).squarefreePart)) ∧
          (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ ((p : ℤ) ∣ (qB : ℚ).squarefreePart))) ∧
        (∃ rA rB : ℕ,
          psd A (3 * (ℓ / 4)) = (rA : ℝ) ∧
          psd B (3 * (ℓ / 4)) = (rB : ℝ) ∧
          rA % 8 = 0 ∧
          rB = 2 * ℓ + 2 - rA ∧
          (∃ x y : ℕ, rA = x ^ 2 + y ^ 2) ∧
          (∃ x y : ℕ, rB = x ^ 2 + y ^ 2) ∧
          (∀ p : ℕ, p.Prime → p % 4 = 3 → rA ≠ 0 → ¬ ((p : ℤ) ∣ (rA : ℚ).squarefreePart)) ∧
          (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ ((p : ℤ) ∣ (rB : ℚ).squarefreePart)))) := by
  obtain ⟨hA_mem, hB_mem, _⟩ := isQuaternaryLegendrePair_iff.mp hAB
  obtain ⟨cA, hsqA⟩ := coe_psdHalfNat_and_eq_sq_add_sq A hℓ_pos hEven hA_mem
  obtain ⟨cB, hsqB⟩ := coe_psdHalfNat_and_eq_sq_add_sq B hℓ_pos hEven hB_mem
  have hsum := psdHalfNat_add_eq hℓ_pos hEven hAB
  have hmod8 := (psdHalfNat_eq_four_mul_and_mod_eight hℓ_pos hEven hA_mem hα).2
  have hmB_ne : psdHalfNat B ≠ 0 := by obtain ⟨k, rfl⟩ := hEven; omega
  have hpA := psd_half_A_eq hℓ_pos hEven hα
  have hpB := psd_half_B_eq hℓ_pos hEven hβ
  refine ⟨⟨psdHalfNat A, psdHalfNat B, cA.symm, cB.symm, hmod8, by omega, hsqA, hsqB,
    fun p hp hp3 hmA ↦ (eq_sq_add_sq_iff_not_dvd_squarefreePart hmA).mp hsqA p hp hp3,
    fun p hp hp3 ↦ (eq_sq_add_sq_iff_not_dvd_squarefreePart hmB_ne).mp hsqB p hp hp3⟩,
    ⟨hpA.1, hpA.2, hpB.1, hpB.2⟩, fun h4 ↦ ?_⟩
  have h16 := (psdHalfNat_mod_sixteen hℓ_pos h4 hAB hα).2
  have hq := psdQuarterNat_mod_eight hℓ_pos h4 hAB hα
  obtain ⟨_, _, qcA, qsqA, rcA, rsqA⟩ := dft_and_psd_quarter_gaussian A hℓ_pos h4 hA_mem
  obtain ⟨_, _, qcB, qsqB, rcB, rsqB⟩ := dft_and_psd_quarter_gaussian B hℓ_pos h4 hB_mem
  have hqA8 := hq.2.2.2.2.2.1
  have hrA8 := hq.2.2.2.2.2.2
  have hqsum := hq.1
  have hrsum := hq.2.1
  have hqB_ne : psdQuarterNat B ≠ 0 := by omega
  have hrB_ne : psdThreeQuarterNat B ≠ 0 := by omega
  refine ⟨⟨psdHalfNat A, cA.symm, h16⟩,
    ⟨psdQuarterNat A, psdQuarterNat B, qcA.symm, qcB.symm, hqA8, by omega, qsqA, qsqB,
      fun p hp hp3 hne ↦ (eq_sq_add_sq_iff_not_dvd_squarefreePart hne).mp qsqA p hp hp3,
      fun p hp hp3 ↦ (eq_sq_add_sq_iff_not_dvd_squarefreePart hqB_ne).mp qsqB p hp hp3⟩,
    ⟨psdThreeQuarterNat A, psdThreeQuarterNat B, rcA.symm, rcB.symm, hrA8, by omega, rsqA, rsqB,
      fun p hp hp3 hne ↦ (eq_sq_add_sq_iff_not_dvd_squarefreePart hne).mp rsqA p hp hp3,
      fun p hp hp3 ↦ (eq_sq_add_sq_iff_not_dvd_squarefreePart hrB_ne).mp rsqB p hp hp3⟩⟩

/-- Unnormalized spectral and arithmetic properties of even-length quaternary Legendre pairs: for
any quaternary Legendre pair `(A, B)` of positive even length `ℓ`, up to swapping `A` and `B` and
scaling the second sequence by `u ∈ quaternaryAlphabet`, the resulting pair `(A', B')` is balanced
and satisfies all half-frequency and quarter-frequency conditions. -/
theorem proposition_one_up_to_balance {ℓ : ℕ} {A B : Fin ℓ → ℂ}
    (hℓ_pos : 0 < ℓ) (hEven : Even ℓ) (hAB : IsQuaternaryLegendrePair A B) :
    ∃ (A' B' : Fin ℓ → ℂ) (u : ℂ), u ∈ quaternaryAlphabet ∧
      ((A' = A ∧ B' = u • B) ∨ (A' = B ∧ B' = u • A)) ∧
      IsBalancedQuaternaryLegendrePair A' B' ∧
      ((∃ mA mB : ℕ,
          psd A' (ℓ / 2) = (mA : ℝ) ∧
          psd B' (ℓ / 2) = (mB : ℝ) ∧
          mA % 8 = (2 * ℓ) % 8 ∧
          mB = 2 * ℓ + 2 - mA ∧
          (∃ x y : ℕ, mA = x ^ 2 + y ^ 2) ∧
          (∃ x y : ℕ, mB = x ^ 2 + y ^ 2) ∧
          (∀ p : ℕ, p.Prime → p % 4 = 3 → mA ≠ 0 → ¬ ((p : ℤ) ∣ (mA : ℚ).squarefreePart)) ∧
          (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ ((p : ℤ) ∣ (mB : ℚ).squarefreePart))) ∧
        (psd A' (ℓ / 2) = 4 * ‖evenSubseqSum A'‖ ^ 2 ∧
          psd A' (ℓ / 2) = 4 * ‖oddSubseqSum A'‖ ^ 2 ∧
          psd B' (ℓ / 2) = ‖2 * evenSubseqSum B' - 1 - Complex.I‖ ^ 2 ∧
          psd B' (ℓ / 2) = ‖2 * oddSubseqSum B' - 1 - Complex.I‖ ^ 2) ∧
        (4 ∣ ℓ →
          (∃ mA : ℕ, psd A' (ℓ / 2) = (mA : ℝ) ∧ mA % 16 = 0) ∧
          (∃ qA qB : ℕ,
            psd A' (ℓ / 4) = (qA : ℝ) ∧
            psd B' (ℓ / 4) = (qB : ℝ) ∧
            qA % 8 = 0 ∧
            qB = 2 * ℓ + 2 - qA ∧
            (∃ x y : ℕ, qA = x ^ 2 + y ^ 2) ∧
            (∃ x y : ℕ, qB = x ^ 2 + y ^ 2) ∧
            (∀ p : ℕ, p.Prime → p % 4 = 3 → qA ≠ 0 → ¬ ((p : ℤ) ∣ (qA : ℚ).squarefreePart)) ∧
            (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ ((p : ℤ) ∣ (qB : ℚ).squarefreePart))) ∧
          (∃ rA rB : ℕ,
            psd A' (3 * (ℓ / 4)) = (rA : ℝ) ∧
            psd B' (3 * (ℓ / 4)) = (rB : ℝ) ∧
            rA % 8 = 0 ∧
            rB = 2 * ℓ + 2 - rA ∧
            (∃ x y : ℕ, rA = x ^ 2 + y ^ 2) ∧
            (∃ x y : ℕ, rB = x ^ 2 + y ^ 2) ∧
            (∀ p : ℕ, p.Prime → p % 4 = 3 → rA ≠ 0 → ¬ ((p : ℤ) ∣ (rA : ℚ).squarefreePart)) ∧
            (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ ((p : ℤ) ∣ (rB : ℚ).squarefreePart))))) := by
  obtain ⟨A', B', u, hu, hrel, hBal⟩ := exists_isBalancedQuaternaryLegendrePair hℓ_pos hEven hAB
  exact ⟨A', B', u, hu, hrel, hBal, proposition_one hℓ_pos hEven hBal.1 hBal.2.1 hBal.2.2⟩

/-! ### Eligible PSD-pair classifications for `ℓ = 28, 30, 32, 34` -/

private def isTwoSqUnder70 (n : ℕ) : Bool :=
  decide (∃ x y : Fin 9, n = x.val ^ 2 + y.val ^ 2)

private lemma isTwoSqUnder70_of_eq_sq_add_sq {n : ℕ} (hn : n ≤ 70)
    (hsq : ∃ x y : ℕ, n = x ^ 2 + y ^ 2) : isTwoSqUnder70 n = true := by
  rw [isTwoSqUnder70, decide_eq_true_eq]
  exact (eq_sq_add_sq_iff_fin_nine hn).mp hsq

/-- For any balanced quaternary Legendre pair `(A, B)` of length `28`,
`(psd A 14, psd B 14) ∈ {(0, 58), (32, 26)}` and both `(psd A 7, psd B 7)` and
`(psd A 21, psd B 21)` belong to `{(0, 58), (8, 50), (32, 26), (40, 18)}`. -/
theorem eligible_psd_pairs_len_28 {A B : Fin 28 → ℂ}
    (hAB : IsBalancedQuaternaryLegendrePair A B) :
    (psd A 14, psd B 14) ∈ ({(0, 58), (32, 26)} : Set (ℝ × ℝ)) ∧
      (psd A 7, psd B 7) ∈ ({(0, 58), (8, 50), (32, 26), (40, 18)} : Set (ℝ × ℝ)) ∧
      (psd A 21, psd B 21) ∈ ({(0, 58), (8, 50), (32, 26), (40, 18)} : Set (ℝ × ℝ)) := by
  have hprop := proposition_one (by decide) (by decide) hAB.1 hAB.2.1 hAB.2.2
  obtain ⟨mA, mB, hmA, hmB, _, hmB_eq, hsqA, hsqB, _, _⟩ := hprop.1
  obtain ⟨⟨mA', hmA', h16⟩, ⟨qA, qB, hqA, hqB, hq8, hqB_eq, hqsqA, hqsqB, _, _⟩,
    ⟨rA, rB, hrA, hrB, hr8, hrB_eq, hrsqA, hrsqB, _, _⟩⟩ := hprop.2.2 (by decide)
  have hm_eq : mA = mA' := by exact_mod_cast hmA.symm.trans hmA'
  rw [← hm_eq] at h16
  have hm_le : mA ≤ 58 := by
    have := (hAB.1.psd_le (s := 14) (by decide) (by decide)).1
    rw [hmA] at this; exact_mod_cast this
  have hq_le : qA ≤ 58 := by
    have := (hAB.1.psd_le (s := 7) (by decide) (by decide)).1
    rw [hqA] at this; exact_mod_cast this
  have hr_le : rA ≤ 58 := by
    have := (hAB.1.psd_le (s := 21) (by decide) (by decide)).1
    rw [hrA] at this; exact_mod_cast this
  have hdec14 : ∀ m : Fin 59, m.val % 16 = 0 → isTwoSqUnder70 m.val = true →
      isTwoSqUnder70 (58 - m.val) = true → m.val = 0 ∨ m.val = 32 := by decide
  have hdec7 : ∀ q : Fin 59, q.val % 8 = 0 → isTwoSqUnder70 q.val = true →
      isTwoSqUnder70 (58 - q.val) = true →
      q.val = 0 ∨ q.val = 8 ∨ q.val = 32 ∨ q.val = 40 := by decide
  have hm_cases := hdec14 ⟨mA, by omega⟩ h16
    (isTwoSqUnder70_of_eq_sq_add_sq (by omega) hsqA)
    (isTwoSqUnder70_of_eq_sq_add_sq (by omega) (by rwa [← hmB_eq]))
  have hq_cases := hdec7 ⟨qA, by omega⟩ hq8
    (isTwoSqUnder70_of_eq_sq_add_sq (by omega) hqsqA)
    (isTwoSqUnder70_of_eq_sq_add_sq (by omega) (by rwa [← hqB_eq]))
  have hr_cases := hdec7 ⟨rA, by omega⟩ hr8
    (isTwoSqUnder70_of_eq_sq_add_sq (by omega) hrsqA)
    (isTwoSqUnder70_of_eq_sq_add_sq (by omega) (by rwa [← hrB_eq]))
  dsimp only at hm_cases hq_cases hr_cases
  refine ⟨?_, ?_, ?_⟩
  · change (psd A (28 / 2), psd B (28 / 2)) ∈ _
    rw [hmA, hmB]; rcases hm_cases with rfl | rfl <;> simp [hmB_eq]
  · change (psd A (28 / 4), psd B (28 / 4)) ∈ _
    rw [hqA, hqB]; rcases hq_cases with rfl | rfl | rfl | rfl <;> simp [hqB_eq]
  · change (psd A (3 * (28 / 4)), psd B (3 * (28 / 4))) ∈ _
    rw [hrA, hrB]; rcases hr_cases with rfl | rfl | rfl | rfl <;> simp [hrB_eq]

/-- For any balanced quaternary Legendre pair `(A, B)` of length `30`,
`(psd A 15, psd B 15) ∈ {(4, 58), (36, 26), (52, 10)}`. -/
theorem eligible_psd_pairs_len_30 {A B : Fin 30 → ℂ}
    (hAB : IsBalancedQuaternaryLegendrePair A B) :
    (psd A 15, psd B 15) ∈ ({(4, 58), (36, 26), (52, 10)} : Set (ℝ × ℝ)) := by
  have hprop := proposition_one (by decide) (by decide) hAB.1 hAB.2.1 hAB.2.2
  obtain ⟨mA, mB, hmA, hmB, hm8, hmB_eq, hsqA, hsqB, _, _⟩ := hprop.1
  have hm_le : mA ≤ 62 := by
    have := (hAB.1.psd_le (s := 15) (by decide) (by decide)).1
    rw [hmA] at this; exact_mod_cast this
  have hdec : ∀ m : Fin 63, m.val % 8 = 4 → isTwoSqUnder70 m.val = true →
      isTwoSqUnder70 (62 - m.val) = true → m.val = 4 ∨ m.val = 36 ∨ m.val = 52 := by decide
  have hm_cases := hdec ⟨mA, by omega⟩ hm8
    (isTwoSqUnder70_of_eq_sq_add_sq (by omega) hsqA)
    (isTwoSqUnder70_of_eq_sq_add_sq (by omega) (by rwa [← hmB_eq]))
  dsimp only at hm_cases
  change (psd A (30 / 2), psd B (30 / 2)) ∈ _
  rw [hmA, hmB]; rcases hm_cases with rfl | rfl | rfl <;> simp [hmB_eq]

/-- For any balanced quaternary Legendre pair `(A, B)` of length `32`,
`(psd A 16, psd B 16) ∈ {(16, 50), (32, 34), (64, 2)}` and both `(psd A 8, psd B 8)` and
`(psd A 24, psd B 24)` belong to `{(8, 58), (16, 50), (32, 34), (40, 26), (64, 2)}`. -/
theorem eligible_psd_pairs_len_32 {A B : Fin 32 → ℂ}
    (hAB : IsBalancedQuaternaryLegendrePair A B) :
    (psd A 16, psd B 16) ∈ ({(16, 50), (32, 34), (64, 2)} : Set (ℝ × ℝ)) ∧
      (psd A 8, psd B 8) ∈ ({(8, 58), (16, 50), (32, 34), (40, 26), (64, 2)} : Set (ℝ × ℝ)) ∧
      (psd A 24, psd B 24) ∈
        ({(8, 58), (16, 50), (32, 34), (40, 26), (64, 2)} : Set (ℝ × ℝ)) := by
  have hprop := proposition_one (by decide) (by decide) hAB.1 hAB.2.1 hAB.2.2
  obtain ⟨mA, mB, hmA, hmB, _, hmB_eq, hsqA, hsqB, _, _⟩ := hprop.1
  obtain ⟨⟨mA', hmA', h16⟩, ⟨qA, qB, hqA, hqB, hq8, hqB_eq, hqsqA, hqsqB, _, _⟩,
    ⟨rA, rB, hrA, hrB, hr8, hrB_eq, hrsqA, hrsqB, _, _⟩⟩ := hprop.2.2 (by decide)
  have hm_eq : mA = mA' := by exact_mod_cast hmA.symm.trans hmA'
  rw [← hm_eq] at h16
  have hm_le : mA ≤ 66 := by
    have := (hAB.1.psd_le (s := 16) (by decide) (by decide)).1
    rw [hmA] at this; exact_mod_cast this
  have hq_le : qA ≤ 66 := by
    have := (hAB.1.psd_le (s := 8) (by decide) (by decide)).1
    rw [hqA] at this; exact_mod_cast this
  have hr_le : rA ≤ 66 := by
    have := (hAB.1.psd_le (s := 24) (by decide) (by decide)).1
    rw [hrA] at this; exact_mod_cast this
  have hdec16 : ∀ m : Fin 67, m.val % 16 = 0 → isTwoSqUnder70 m.val = true →
      isTwoSqUnder70 (66 - m.val) = true →
      m.val = 16 ∨ m.val = 32 ∨ m.val = 64 := by decide
  have hdec8 : ∀ q : Fin 67, q.val % 8 = 0 → isTwoSqUnder70 q.val = true →
      isTwoSqUnder70 (66 - q.val) = true →
      q.val = 8 ∨ q.val = 16 ∨ q.val = 32 ∨ q.val = 40 ∨ q.val = 64 := by decide
  have hm_cases := hdec16 ⟨mA, by omega⟩ h16
    (isTwoSqUnder70_of_eq_sq_add_sq (by omega) hsqA)
    (isTwoSqUnder70_of_eq_sq_add_sq (by omega) (by rwa [← hmB_eq]))
  have hq_cases := hdec8 ⟨qA, by omega⟩ hq8
    (isTwoSqUnder70_of_eq_sq_add_sq (by omega) hqsqA)
    (isTwoSqUnder70_of_eq_sq_add_sq (by omega) (by rwa [← hqB_eq]))
  have hr_cases := hdec8 ⟨rA, by omega⟩ hr8
    (isTwoSqUnder70_of_eq_sq_add_sq (by omega) hrsqA)
    (isTwoSqUnder70_of_eq_sq_add_sq (by omega) (by rwa [← hrB_eq]))
  dsimp only at hm_cases hq_cases hr_cases
  refine ⟨?_, ?_, ?_⟩
  · change (psd A (32 / 2), psd B (32 / 2)) ∈ _
    rw [hmA, hmB]; rcases hm_cases with rfl | rfl | rfl <;> simp [hmB_eq]
  · change (psd A (32 / 4), psd B (32 / 4)) ∈ _
    rw [hqA, hqB]; rcases hq_cases with rfl | rfl | rfl | rfl | rfl <;> simp [hqB_eq]
  · change (psd A (3 * (32 / 4)), psd B (3 * (32 / 4))) ∈ _
    rw [hrA, hrB]; rcases hr_cases with rfl | rfl | rfl | rfl | rfl <;> simp [hrB_eq]

/-- For any balanced quaternary Legendre pair `(A, B)` of length `34`,
`(psd A 17, psd B 17) ∈ {(20, 50), (36, 34), (52, 18), (68, 2)}`. -/
theorem eligible_psd_pairs_len_34 {A B : Fin 34 → ℂ}
    (hAB : IsBalancedQuaternaryLegendrePair A B) :
    (psd A 17, psd B 17) ∈ ({(20, 50), (36, 34), (52, 18), (68, 2)} : Set (ℝ × ℝ)) := by
  have hprop := proposition_one (by decide) (by decide) hAB.1 hAB.2.1 hAB.2.2
  obtain ⟨mA, mB, hmA, hmB, hm8, hmB_eq, hsqA, hsqB, _, _⟩ := hprop.1
  have hm_le : mA ≤ 70 := by
    have := (hAB.1.psd_le (s := 17) (by decide) (by decide)).1
    rw [hmA] at this; exact_mod_cast this
  have hdec : ∀ m : Fin 71, m.val % 8 = 4 → isTwoSqUnder70 m.val = true →
      isTwoSqUnder70 (70 - m.val) = true →
      m.val = 20 ∨ m.val = 36 ∨ m.val = 52 ∨ m.val = 68 := by decide
  have hm_cases := hdec ⟨mA, by omega⟩ hm8
    (isTwoSqUnder70_of_eq_sq_add_sq (by omega) hsqA)
    (isTwoSqUnder70_of_eq_sq_add_sq (by omega) (by rwa [← hmB_eq]))
  dsimp only at hm_cases
  change (psd A (34 / 2), psd B (34 / 2)) ∈ _
  rw [hmA, hmB]; rcases hm_cases with rfl | rfl | rfl | rfl <;> simp [hmB_eq]

end Papers.arxiv_2408_16318
