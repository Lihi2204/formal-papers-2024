module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Joaquim Cera Da Conceição, "Primitive Divisors of Lucas Sequences in Polynomial Rings",
arXiv:2410.04957, https://arxiv.org/abs/2410.04957. Original paper copyright (c) 2025 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2410_04957.CyclotomicDivisibility

import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Data.Nat.Totient

/-!
# Main Theorem on Primitive Prime Divisors of Polynomial Lucas Sequences

This module completes the formalization of `arXiv:2410.04957`, proving the main classification
theorem of Section 3 (`\label{Section3}`) and the introduction counterexamples to Sha's theorem
(`\label{Sha's Theorem}`, Section 1):

1. **Degree analysis of `lucasCyclotomic P Q n` for `n ≥ 3`**: over an integral domain `A` with
   `¬ ringChar A ∣ n` and `0 < P.natDegree ∨ 0 < Q.natDegree`, working in
   `AlgebraicClosure (FractionRing A)` where a primitive `n`-th root of unity `ζ` exists, we show
   that each coefficient factor `θ_k = 2 + ζ ^ k + ζ ^ (n - k)` (`0 < 2 * k < n`) is nonzero
   (`two_add_pow_add_sub_ne_zero`). Consequently, `lucasCyclotomic P Q n` has positive degree
   whenever `2 * P.natDegree ≠ Q.natDegree`
   (`pos_natDegree_lucasCyclotomic_of_two_mul_natDegree_ne`), and also whenever `2 < n.totient` and
   `(P, Q)` is non-degenerate (`pos_natDegree_lucasCyclotomic_of_two_lt_totient`).
2. **Main theorem and uniqueness of the exceptional index**: combining the degree analysis with
   `TauCeti.Nat.totient_le_two_iff` (`n.totient ≤ 2 ↔ n ∈ {0, 1, 2, 3, 4, 6}`), we prove that for
   a regular Lucas sequence `(P, Q)` over `A[X]` (`A` a UFD, `0 < P.natDegree ∨ 0 < Q.natDegree`),
   `n ≥ 2`, and `¬ ringChar A ∣ n`, `LinearRecurrence.lucasU P Q n` lacks a primitive prime divisor
   if and only if `MainTheoremException P Q n` holds (`n = 2` with `P = C lam` and
   `0 < Q.natDegree`, or `n = 3, 4, 6` with `P ^ 2 = Q + C lam`, `P ^ 2 = 2 * Q + C lam`,
   `P ^ 2 = 3 * Q + C lam` for some nonzero `lam : A`). Moreover, at most one such `n` can occur
   under `¬ ringChar A ∣ n` (`atMostOne_mainTheoremException`,
   `exists_at_most_one_exceptional_index`), and every `n > 6` with `¬ ringChar A ∣ n` admits a
   primitive prime divisor (`exists_isPrimitivePrimeDivisor_of_six_lt`).
3. **Introduction counterexamples and benchmarks**: formalization of both counterexamples to Sha's
   theorem from Section 1 (`sha_counterexample_three`, `sha_counterexample_three_charRoots`,
   `sha_counterexample_char_seven`, `sha_counterexample_zmod_seven`), concrete realizations of all
   four exceptional cases `n ∈ {2, 3, 4, 6}` over `ℤ[X]`, positive existence for `(X, -1)` at
   `n = 5` and `n ≥ 7`, and characteristic-2 / characteristic-3 sharpness checks.

## Main declarations (in `Papers.«arxiv-2410.04957»`)

* `two_add_pow_add_sub_ne_zero`, `pos_natDegree_lucasCyclotomic_of_two_mul_natDegree_ne`,
  `pos_natDegree_lucasCyclotomic_of_two_lt_totient`.
* `MainTheoremException`, `mainTheoremException_def`, `mainTheoremException_iff`,
  `MainTheoremException.mem_finset`.
* `not_exists_isPrimitivePrimeDivisor_iff_mainTheoremException`,
  `not_exists_isPrimitivePrimeDivisor_iff_mainTheoremException_of_span_sup_eq_top`.
* `atMostOne_mainTheoremException`, `exists_isPrimitivePrimeDivisor_of_six_lt`,
  `mem_exceptionalFinset_of_not_exists_isPrimitivePrimeDivisor`,
  `exists_at_most_one_exceptional_index`,
  `exists_mem_finset_forall_ne_exists_isPrimitivePrimeDivisor`.
* `sha_counterexample_three`, `sha_counterexample_three_charRoots`,
  `sha_counterexample_char_seven`, `sha_counterexample_zmod_seven`.

## Source correspondence

* `arXiv:2410.04957`, Section 1 (`\label{Sha's Theorem}` and introduction, lines 70–86):
  `sha_counterexample_three`, `sha_counterexample_three_charRoots`,
  `sha_counterexample_char_seven`, `sha_counterexample_zmod_seven`.
* `arXiv:2410.04957`, Section 3 (`\label{Section3}`, lines 408–465):
  `two_add_pow_add_sub_ne_zero`, `pos_natDegree_lucasCyclotomic_of_two_mul_natDegree_ne`,
  `pos_natDegree_lucasCyclotomic_of_two_lt_totient`, `MainTheoremException`,
  `not_exists_isPrimitivePrimeDivisor_iff_mainTheoremException`,
  `not_exists_isPrimitivePrimeDivisor_iff_mainTheoremException_of_span_sup_eq_top`,
  `atMostOne_mainTheoremException`, `exists_isPrimitivePrimeDivisor_of_six_lt`,
  `exists_at_most_one_exceptional_index`.
-/

public section

namespace Papers.arxiv_2410_04957

open LinearRecurrence

/-! ### Cyclotomic factor degree analysis for `n ≥ 3` -/

section DegreeAnalysis

open Polynomial

private theorem algebraMap_injective_algebraicClosure {A : Type*} [CommRing A] [IsDomain A] :
    Function.Injective (algebraMap A (AlgebraicClosure (FractionRing A))) := by
  rw [IsScalarTower.algebraMap_eq A (FractionRing A) (AlgebraicClosure (FractionRing A)),
    RingHom.coe_comp]
  exact (RingHom.injective _).comp (IsFractionRing.injective A (FractionRing A))

private theorem exists_isPrimitiveRoot_algebraicClosure_of_not_dvd
    {A : Type*} [CommRing A] [IsDomain A] {n : ℕ} (hpn : ¬ ringChar A ∣ n) :
    ∃ ζ : AlgebraicClosure (FractionRing A), IsPrimitiveRoot ζ n := by
  have hn_castA : (n : A) ≠ 0 := mt (ringChar.spec A n).mp hpn
  have hn_castF : (n : FractionRing A) ≠ 0 := by
    intro h0
    apply hn_castA
    apply IsFractionRing.injective A (FractionRing A)
    simpa only [map_natCast, map_zero] using h0
  have hne : NeZero (n : FractionRing A) := ⟨hn_castF⟩
  have hhas : HasEnoughRootsOfUnity (AlgebraicClosure (FractionRing A)) n :=
    AlgebraicClosure.hasEnoughRootsOfUnity (FractionRing A) n
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure (FractionRing A)) n

/-- In an integral domain `L` containing a primitive `n`-th root of unity `ζ`, the symmetric
coefficient `2 + ζ ^ k + ζ ^ (n - k)` is nonzero whenever `0 < k` and `2 * k < n`. -/
theorem two_add_pow_add_sub_ne_zero {L : Type*} [CommRing L] [IsDomain L]
    {ζ : L} {n k : ℕ} (hζ : IsPrimitiveRoot ζ n) (hk0 : 0 < k) (hk2 : 2 * k < n) :
    2 + ζ ^ k + ζ ^ (n - k) ≠ 0 := by
  intro hzero
  have hmul : ζ ^ k * (2 + ζ ^ k + ζ ^ (n - k)) = (ζ ^ k + 1) ^ 2 := by
    have hpow : ζ ^ k * ζ ^ (n - k) = 1 := by
      rw [← pow_add, show k + (n - k) = n by omega, hζ.pow_eq_one]
    calc
      ζ ^ k * (2 + ζ ^ k + ζ ^ (n - k))
        = 2 * ζ ^ k + (ζ ^ k) ^ 2 + ζ ^ k * ζ ^ (n - k) := by ring
      _ = (ζ ^ k + 1) ^ 2 := by rw [hpow]; ring
  rw [hzero, mul_zero] at hmul
  have hadd : ζ ^ k + 1 = 0 := eq_zero_of_pow_eq_zero hmul.symm
  have hneg : ζ ^ k = -1 := eq_neg_of_add_eq_zero_left hadd
  have h2k : ζ ^ (2 * k) = 1 := by
    rw [mul_comm 2 k, pow_mul, hneg, neg_one_sq]
  have hdvd : n ∣ 2 * k := hζ.dvd_of_pow_eq_one (2 * k) h2k
  have hle : n ≤ 2 * k := Nat.le_of_dvd (by omega) hdvd
  omega

private theorem half_factor_ne_zero_and_pos_natDegree_of_ne
    {Fbar : Type*} [Field Fbar] {P Q : Fbar[X]}
    (hdeg : 0 < P.natDegree ∨ 0 < Q.natDegree) (hne : 2 * P.natDegree ≠ Q.natDegree)
    {θ : Fbar} (hθ : θ ≠ 0) :
    P ^ 2 - C θ * Q ≠ 0 ∧ 0 < (P ^ 2 - C θ * Q).natDegree := by
  have hP2_deg : (P ^ 2).natDegree = 2 * P.natDegree := natDegree_pow P 2
  by_cases hQ0 : Q = 0
  · subst hQ0
    have hPpos : 0 < P.natDegree := hdeg.resolve_right (by simp)
    have hdeg_pos : 0 < (P ^ 2 - C θ * 0).natDegree := by
      rw [mul_zero, sub_zero, hP2_deg]
      omega
    refine ⟨?_, hdeg_pos⟩
    intro h0
    rw [h0, natDegree_zero] at hdeg_pos
    exact lt_irrefl 0 hdeg_pos
  · have hCθ : C θ ≠ 0 := C_ne_zero.mpr hθ
    have hθQ_deg : (C θ * Q).natDegree = Q.natDegree := by
      rw [natDegree_mul hCθ hQ0, natDegree_C, zero_add]
    have hdeg_pos : 0 < (P ^ 2 - C θ * Q).natDegree := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt' : (P ^ 2).natDegree < (C θ * Q).natDegree := by rw [hP2_deg, hθQ_deg]; exact hlt
        rw [natDegree_sub_eq_right_of_natDegree_lt hlt', hθQ_deg]
        omega
      · have hgt' : (C θ * Q).natDegree < (P ^ 2).natDegree := by rw [hP2_deg, hθQ_deg]; exact hgt
        rw [natDegree_sub_eq_left_of_natDegree_lt hgt', hP2_deg]
        omega
    refine ⟨?_, hdeg_pos⟩
    intro h0
    rw [h0, natDegree_zero] at hdeg_pos
    exact lt_irrefl 0 hdeg_pos

/-- Over an integral domain `A`, if `0 < P.natDegree ∨ 0 < Q.natDegree`,
`2 * P.natDegree ≠ Q.natDegree`, `3 ≤ n`, and `¬ ringChar A ∣ n`, then
`0 < (lucasCyclotomic P Q n).natDegree`. -/
theorem pos_natDegree_lucasCyclotomic_of_two_mul_natDegree_ne
    {A : Type*} [CommRing A] [IsDomain A] {P Q : A[X]}
    (hdeg : 0 < P.natDegree ∨ 0 < Q.natDegree)
    (hne : 2 * P.natDegree ≠ Q.natDegree)
    {n : ℕ} (hn : 3 ≤ n) (hpn : ¬ ringChar A ∣ n) :
    0 < (lucasCyclotomic P Q n).natDegree := by
  let Fbar := AlgebraicClosure (FractionRing A)
  let φ : A →+* Fbar := algebraMap A Fbar
  have hinj : Function.Injective φ := algebraMap_injective_algebraicClosure
  let PF : Fbar[X] := P.map φ
  let QF : Fbar[X] := Q.map φ
  have hPF_deg : PF.natDegree = P.natDegree := natDegree_map_eq_of_injective hinj P
  have hQF_deg : QF.natDegree = Q.natDegree := natDegree_map_eq_of_injective hinj Q
  have hdegF : 0 < PF.natDegree ∨ 0 < QF.natDegree := by rwa [hPF_deg, hQF_deg]
  have hneF : 2 * PF.natDegree ≠ QF.natDegree := by rwa [hPF_deg, hQF_deg]
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_algebraicClosure_of_not_dvd hpn
  have hCζ : IsPrimitiveRoot (C ζ : Fbar[X]) n := hζ.map_of_injective C_injective
  have hmap : (lucasCyclotomic P Q n).map φ = lucasCyclotomic PF QF n := by
    simpa only [PF, QF, coe_mapRingHom] using map_lucasCyclotomic (mapRingHom φ) P Q n
  have hprod := lucasCyclotomic_eq_prod_halfCoprimeRange PF QF hn hCζ
  let f : ℕ → Fbar[X] := fun k ↦ PF ^ 2 - C (2 + ζ ^ k + ζ ^ (n - k)) * QF
  have hprod_f : lucasCyclotomic PF QF n = ∏ k ∈ halfCoprimeRange n, f k := by
    rw [hprod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [f, C_add, C_pow, C_ofNat]
  have hfac : ∀ k ∈ halfCoprimeRange n, f k ≠ 0 ∧ 0 < (f k).natDegree := by
    intro k hk
    rw [mem_halfCoprimeRange_iff] at hk
    have hθ : 2 + ζ ^ k + ζ ^ (n - k) ≠ 0 :=
      two_add_pow_add_sub_ne_zero hζ hk.1 hk.2.1
    exact half_factor_ne_zero_and_pos_natDegree_of_ne hdegF hneF hθ
  have h1mem : 1 ∈ halfCoprimeRange n :=
    mem_halfCoprimeRange_iff.mpr ⟨Nat.zero_lt_one, by omega, Nat.coprime_one_left n⟩
  have hdeg_sum : (lucasCyclotomic PF QF n).natDegree =
      ∑ k ∈ halfCoprimeRange n, (f k).natDegree := by
    rw [hprod_f]
    exact natDegree_prod (halfCoprimeRange n) f (fun k hk ↦ (hfac k hk).1)
  have hpos_sum : 0 < ∑ k ∈ halfCoprimeRange n, (f k).natDegree :=
    lt_of_lt_of_le (hfac 1 h1mem).2
      (Finset.single_le_sum (fun k _ ↦ Nat.zero_le ((f k).natDegree)) h1mem)
  rw [← natDegree_map_eq_of_injective hinj (lucasCyclotomic P Q n), hmap, hdeg_sum]
  exact hpos_sum

/-- Over an integral domain `A`, if `(P, Q)` is non-degenerate,
`0 < P.natDegree ∨ 0 < Q.natDegree`, `2 < n.totient`, and `¬ ringChar A ∣ n`, then
`0 < (lucasCyclotomic P Q n).natDegree`. -/
theorem pos_natDegree_lucasCyclotomic_of_two_lt_totient
    {A : Type*} [CommRing A] [IsDomain A] {P Q : A[X]}
    (hnd : ¬ IsDegenerateLucas P Q)
    (hdeg : 0 < P.natDegree ∨ 0 < Q.natDegree)
    {n : ℕ} (ht : 2 < n.totient) (hpn : ¬ ringChar A ∣ n) :
    0 < (lucasCyclotomic P Q n).natDegree := by
  have hn3 : 3 ≤ n := by
    by_contra hn_lt
    have hn_cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hn_cases with rfl | rfl | rfl <;> simp at ht
  by_cases hne : 2 * P.natDegree ≠ Q.natDegree
  · exact pos_natDegree_lucasCyclotomic_of_two_mul_natDegree_ne hdeg hne hn3 hpn
  · push Not at hne
    have hQ_pos : 0 < Q.natDegree := by
      rcases hdeg with hP_pos | hQ_pos
      · omega
      · exact hQ_pos
    by_contra hdeg_zero
    have hQn_deg : (lucasCyclotomic P Q n).natDegree = 0 := by omega
    let Fbar := AlgebraicClosure (FractionRing A)
    let φ : A →+* Fbar := algebraMap A Fbar
    have hinj : Function.Injective φ := algebraMap_injective_algebraicClosure
    let PF : Fbar[X] := P.map φ
    let QF : Fbar[X] := Q.map φ
    have hQF_deg : QF.natDegree = Q.natDegree := natDegree_map_eq_of_injective hinj Q
    have hQF_pos : 0 < QF.natDegree := hQF_deg ▸ hQ_pos
    have hQF_ne : QF ≠ 0 := fun h0 ↦ by simp [h0] at hQF_pos
    obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_algebraicClosure_of_not_dvd hpn
    have hCζ : IsPrimitiveRoot (C ζ : Fbar[X]) n := hζ.map_of_injective C_injective
    have hmap : (lucasCyclotomic P Q n).map φ = lucasCyclotomic PF QF n := by
      simpa only [PF, QF, coe_mapRingHom] using map_lucasCyclotomic (mapRingHom φ) P Q n
    have hQnF_ne : lucasCyclotomic PF QF n ≠ 0 := by
      rw [← hmap]
      exact (map_ne_zero_iff (mapRingHom φ) (Polynomial.map_injective φ hinj)).mpr
        (lucasCyclotomic_ne_zero hnd n)
    have hQnF_deg : (lucasCyclotomic PF QF n).natDegree = 0 := by
      rw [← hmap, natDegree_map_eq_of_injective hinj, hQn_deg]
    let θ : ℕ → Fbar := fun k ↦ 2 + ζ ^ k + ζ ^ (n - k)
    let f : ℕ → Fbar[X] := fun k ↦ PF ^ 2 - C (θ k) * QF
    have hprod_f : lucasCyclotomic PF QF n = ∏ k ∈ halfCoprimeRange n, f k := by
      rw [lucasCyclotomic_eq_prod_halfCoprimeRange PF QF hn3 hCζ]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp [f, θ, C_add, C_pow, C_ofNat]
    have hfac_ne : ∀ k ∈ halfCoprimeRange n, f k ≠ 0 := by
      intro k hk hfk0
      have hdvd : f k ∣ lucasCyclotomic PF QF n := by
        rw [hprod_f]
        exact Finset.dvd_prod_of_mem f hk
      rw [hfk0, zero_dvd_iff] at hdvd
      exact hQnF_ne hdvd
    have hsum_deg : ∑ k ∈ halfCoprimeRange n, (f k).natDegree = 0 := by
      rw [← natDegree_prod (halfCoprimeRange n) f hfac_ne, ← hprod_f, hQnF_deg]
    have hfac_deg : ∀ k ∈ halfCoprimeRange n, (f k).natDegree = 0 := by
      intro k hk
      exact Nat.eq_zero_of_le_zero
        (hsum_deg ▸ Finset.single_le_sum (fun m _ ↦ Nat.zero_le ((f m).natDegree)) hk)
    have hcard : 2 ≤ (halfCoprimeRange n).card :=
      two_le_card_halfCoprimeRange_of_two_lt_totient hn3 ht
    obtain ⟨i, j, hi, hj, hij⟩ :=
      Finset.one_lt_card_iff.mp (by omega : 1 < (halfCoprimeRange n).card)
    have hfi : f i = C ((f i).coeff 0) := eq_C_of_natDegree_eq_zero (hfac_deg i hi)
    have hfj : f j = C ((f j).coeff 0) := eq_C_of_natDegree_eq_zero (hfac_deg j hj)
    have hdiff : C (θ j - θ i) * QF = C ((f i).coeff 0 - (f j).coeff 0) := by
      calc
        C (θ j - θ i) * QF = (PF ^ 2 - C (θ i) * QF) - (PF ^ 2 - C (θ j) * QF) := by
            rw [C_sub]
            ring
        _ = f i - f j := rfl
        _ = C ((f i).coeff 0) - C ((f j).coeff 0) := congrArg₂ (· - ·) hfi hfj
        _ = C ((f i).coeff 0 - (f j).coeff 0) := C_sub.symm
    have hθ_eq : θ i = θ j := by
      by_contra hθ_ne
      have hsub_ne : θ j - θ i ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ_ne)
      have hdeg_lhs : (C (θ j - θ i) * QF).natDegree = QF.natDegree := by
        rw [natDegree_mul (C_ne_zero.mpr hsub_ne) hQF_ne, natDegree_C, zero_add]
      have hdeg_rhs : (C ((f i).coeff 0 - (f j).coeff 0)).natDegree = 0 := natDegree_C _
      have hdeg_eq := congrArg natDegree hdiff
      rw [hdeg_lhs, hdeg_rhs] at hdeg_eq
      omega
    rw [mem_halfCoprimeRange_iff] at hi hj
    have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
    have hζi0 : ζ ^ i ≠ 0 := pow_ne_zero i hζ0
    have hζj0 : ζ ^ j ≠ 0 := pow_ne_zero j hζ0
    have hinv_i : ζ ^ (n - i) = (ζ ^ i)⁻¹ := by
      apply mul_left_cancel₀ hζi0
      rw [← pow_add, show i + (n - i) = n by omega, hζ.pow_eq_one, mul_inv_cancel₀ hζi0]
    have hinv_j : ζ ^ (n - j) = (ζ ^ j)⁻¹ := by
      apply mul_left_cancel₀ hζj0
      rw [← pow_add, show j + (n - j) = n by omega, hζ.pow_eq_one, mul_inv_cancel₀ hζj0]
    have hadd_inv : ζ ^ i + (ζ ^ i)⁻¹ = ζ ^ j + (ζ ^ j)⁻¹ := by
      have hθ' : 2 + ζ ^ i + ζ ^ (n - i) = 2 + ζ ^ j + ζ ^ (n - j) := hθ_eq
      rw [hinv_i, hinv_j] at hθ'
      linear_combination hθ'
    rw [add_inv_eq_iff_of_ne_zero hζi0 hζj0] at hadd_inv
    rcases hadd_inv with hpow | hpow
    · exact hij (hζ.pow_inj (by omega) (by omega) hpow)
    · have hpow' : ζ ^ i = ζ ^ (n - j) := by rw [hpow, hinv_j]
      have heq_idx : i = n - j := hζ.pow_inj (by omega) (by omega) hpow'
      omega

end DegreeAnalysis

/-! ### Main Theorem (`arXiv:2410.04957`, Section 3) -/

section MainTheoremSection

open Polynomial

section MainTheorem

private theorem natDegree_eq_zero_iff_exists_C_ne_zero {A : Type*} [CommRing A] {f : A[X]}
    (hf : f ≠ 0) :
    f.natDegree = 0 ↔ ∃ lam : A, lam ≠ 0 ∧ f = C lam := by
  constructor
  · intro hdeg
    refine ⟨f.coeff 0, ?_, eq_C_of_natDegree_eq_zero hdeg⟩
    intro hc0
    apply hf
    rw [eq_C_of_natDegree_eq_zero hdeg, hc0, C_0]
  · rintro ⟨lam, _, rfl⟩
    exact natDegree_C lam

/-- Classification predicate for the four exceptional cases in which a regular Lucas sequence
`lucasU P Q` over `A[X]` (`n ≥ 2`, `¬ ringChar A ∣ n`) has no primitive prime divisor at index
`n`:
1. `n = 2`, `P = C lam`, and `0 < Q.natDegree`;
2. `n = 3` and `P ^ 2 = Q + C lam`;
3. `n = 4` and `P ^ 2 = 2 * Q + C lam`;
4. `n = 6` and `P ^ 2 = 3 * Q + C lam`,
for some nonzero constant `lam : A`. -/
def MainTheoremException {A : Type*} [CommRing A] (P Q : A[X]) (n : ℕ) : Prop :=
  ∃ lam : A, lam ≠ 0 ∧
    ((n = 2 ∧ P = C lam ∧ 0 < Q.natDegree) ∨
      (n = 3 ∧ P ^ 2 = Q + C lam) ∨
      (n = 4 ∧ P ^ 2 = 2 * Q + C lam) ∨
      (n = 6 ∧ P ^ 2 = 3 * Q + C lam))

/-- Definitional unfolding of `MainTheoremException`. -/
theorem mainTheoremException_def {A : Type*} [CommRing A] (P Q : A[X]) (n : ℕ) :
    MainTheoremException P Q n =
      ∃ lam : A, lam ≠ 0 ∧
        ((n = 2 ∧ P = C lam ∧ 0 < Q.natDegree) ∨
          (n = 3 ∧ P ^ 2 = Q + C lam) ∨
          (n = 4 ∧ P ^ 2 = 2 * Q + C lam) ∨
          (n = 6 ∧ P ^ 2 = 3 * Q + C lam)) := by
  unfold MainTheoremException
  rfl

@[simp, grind =]
theorem mainTheoremException_iff {A : Type*} [CommRing A] (P Q : A[X]) (n : ℕ) :
    MainTheoremException P Q n ↔
      ∃ lam : A, lam ≠ 0 ∧
        ((n = 2 ∧ P = C lam ∧ 0 < Q.natDegree) ∨
          (n = 3 ∧ P ^ 2 = Q + C lam) ∨
          (n = 4 ∧ P ^ 2 = 2 * Q + C lam) ∨
          (n = 6 ∧ P ^ 2 = 3 * Q + C lam)) :=
  Iff.rfl

/-- Any index `n` satisfying `MainTheoremException P Q n` belongs to `{2, 3, 4, 6}`. -/
theorem MainTheoremException.mem_finset {A : Type*} [CommRing A] {P Q : A[X]} {n : ℕ}
    (h : MainTheoremException P Q n) :
    n ∈ ({2, 3, 4, 6} : Finset ℕ) := by
  obtain ⟨_, _, ⟨rfl, _, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ :=
    (mainTheoremException_iff P Q n).mp h <;> decide

private theorem two_ne_zero_of_not_dvd_four {A : Type*} [CommRing A] (h4 : ¬ ringChar A ∣ 4) :
    (2 : A) ≠ 0 := by
  intro h2
  have hdvd2 : ringChar A ∣ 2 := ringChar.dvd (by simpa using h2)
  exact h4 (hdvd2.trans (by decide : 2 ∣ 4))

private theorem three_ne_zero_of_not_dvd_six {A : Type*} [CommRing A] (h6 : ¬ ringChar A ∣ 6) :
    (3 : A) ≠ 0 := by
  intro h3
  have hdvd3 : ringChar A ∣ 3 := ringChar.dvd (by simpa using h3)
  exact h6 (hdvd3.trans (by decide : 3 ∣ 6))

private theorem two_ne_zero_of_not_dvd_six {A : Type*} [CommRing A] (h6 : ¬ ringChar A ∣ 6) :
    (2 : A) ≠ 0 := by
  intro h2
  have hdvd2 : ringChar A ∣ 2 := ringChar.dvd (by simpa using h2)
  exact h6 (hdvd2.trans (by decide : 2 ∣ 6))

private theorem pos_natDegree_Q_of_mainTheoremException {A : Type*} [CommRing A] [IsDomain A]
    {P Q : A[X]} (hdeg : 0 < P.natDegree ∨ 0 < Q.natDegree)
    {n : ℕ} (hpn : ¬ ringChar A ∣ n) (h : MainTheoremException P Q n) :
    0 < Q.natDegree := by
  obtain ⟨lam, _, ⟨rfl, _, hQ⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩⟩ :=
    (mainTheoremException_iff P Q n).mp h
  · exact hQ
  · by_contra hQ0
    have hQz : Q.natDegree = 0 := by omega
    have hPpos : 0 < P.natDegree := hdeg.resolve_right hQ0
    have hLHS : (P ^ 2).natDegree = 2 * P.natDegree := natDegree_pow P 2
    have hRHS : (Q + C lam).natDegree = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact le_trans (natDegree_add_le Q (C lam)) (by simp [hQz])
    rw [heq, hRHS] at hLHS
    omega
  · by_contra hQ0
    have hQz : Q.natDegree = 0 := by omega
    have hPpos : 0 < P.natDegree := hdeg.resolve_right hQ0
    have hLHS : (P ^ 2).natDegree = 2 * P.natDegree := natDegree_pow P 2
    have hRHS : (2 * Q + C lam).natDegree = 0 := by
      apply Nat.eq_zero_of_le_zero
      have h2Q : (2 * Q).natDegree = 0 := by
        have h2mul : (2 * Q).natDegree ≤ (2 : A[X]).natDegree + Q.natDegree := natDegree_mul_le
        have h2deg : (2 : A[X]).natDegree = 0 := by
          rw [← C_ofNat]
          exact natDegree_C _
        omega
      exact le_trans (natDegree_add_le (2 * Q) (C lam)) (by simp [h2Q])
    rw [heq, hRHS] at hLHS
    omega
  · by_contra hQ0
    have hQz : Q.natDegree = 0 := by omega
    have hPpos : 0 < P.natDegree := hdeg.resolve_right hQ0
    have hLHS : (P ^ 2).natDegree = 2 * P.natDegree := natDegree_pow P 2
    have hRHS : (3 * Q + C lam).natDegree = 0 := by
      apply Nat.eq_zero_of_le_zero
      have h3Q : (3 * Q).natDegree = 0 := by
        have h3mul : (3 * Q).natDegree ≤ (3 : A[X]).natDegree + Q.natDegree := natDegree_mul_le
        have h3deg : (3 : A[X]).natDegree = 0 := by
          rw [← C_ofNat]
          exact natDegree_C _
        omega
      exact le_trans (natDegree_add_le (3 * Q) (C lam)) (by simp [h3Q])
    rw [heq, hRHS] at hLHS
    omega

/-- **Main Theorem (`arXiv:2410.04957`, Section 3)**: over `A[X]` where `A` is a unique
factorization domain, let `(P, Q)` be a regular Lucas sequence with
`0 < P.natDegree ∨ 0 < Q.natDegree`, and let `n ≥ 2` with `¬ ringChar A ∣ n`. Then `lucasU P Q n`
has no primitive prime divisor in `A[X]` if and only if `MainTheoremException P Q n` holds. -/
theorem not_exists_isPrimitivePrimeDivisor_iff_mainTheoremException
    {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    {P Q : A[X]} (hreg : IsRegularLucas P Q)
    (hdeg : 0 < P.natDegree ∨ 0 < Q.natDegree)
    {n : ℕ} (hn : 2 ≤ n) (hpn : ¬ ringChar A ∣ n) :
    ¬ (∃ ϖ : A[X], IsPrimitivePrimeDivisor P Q n ϖ) ↔ MainTheoremException P Q n := by
  rw [exists_isPrimitivePrimeDivisor_iff_pos_natDegree_lucasCyclotomic hreg hn hpn, not_lt,
    Nat.le_zero]
  constructor
  · intro hdeg0
    have hQn_ne : lucasCyclotomic P Q n ≠ 0 :=
      lucasCyclotomic_ne_zero hreg.not_isDegenerate n
    obtain ⟨lam, hlam, hQn_eq⟩ := (natDegree_eq_zero_iff_exists_C_ne_zero hQn_ne).mp hdeg0
    have htot : n.totient ≤ 2 := by
      by_contra hgt
      have hpos := pos_natDegree_lucasCyclotomic_of_two_lt_totient hreg.not_isDegenerate hdeg
        (Nat.lt_of_not_ge hgt) hpn
      omega
    rcases TauCeti.Nat.totient_le_two_iff.mp htot with
        rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · rw [lucasCyclotomic_two] at hQn_eq
      have hP_deg : P.natDegree = 0 := by rw [hQn_eq, natDegree_C]
      have hQ_pos : 0 < Q.natDegree := by rcases hdeg with hP_pos | hQ_pos <;> omega
      exact (mainTheoremException_iff P Q 2).mpr
        ⟨lam, hlam, Or.inl ⟨rfl, hQn_eq, hQ_pos⟩⟩
    · rw [lucasCyclotomic_three] at hQn_eq
      exact (mainTheoremException_iff P Q 3).mpr
        ⟨lam, hlam, Or.inr (Or.inl ⟨rfl, eq_add_of_sub_eq' hQn_eq⟩)⟩
    · rw [lucasCyclotomic_four] at hQn_eq
      exact (mainTheoremException_iff P Q 4).mpr
        ⟨lam, hlam, Or.inr (Or.inr (Or.inl ⟨rfl, eq_add_of_sub_eq' hQn_eq⟩))⟩
    · rw [lucasCyclotomic_six] at hQn_eq
      exact (mainTheoremException_iff P Q 6).mpr
        ⟨lam, hlam, Or.inr (Or.inr (Or.inr ⟨rfl, eq_add_of_sub_eq' hQn_eq⟩))⟩
  · intro h
    obtain ⟨lam, _, ⟨rfl, hP, _⟩ | ⟨rfl, h3⟩ | ⟨rfl, h4⟩ | ⟨rfl, h6⟩⟩ :=
      (mainTheoremException_iff P Q n).mp h
    · rw [lucasCyclotomic_two, hP, natDegree_C]
    · rw [lucasCyclotomic_three, h3, add_sub_cancel_left, natDegree_C]
    · rw [lucasCyclotomic_four, h4, add_sub_cancel_left, natDegree_C]
    · rw [lucasCyclotomic_six, h6, add_sub_cancel_left, natDegree_C]

/-- Ideal-coprimality variant of `not_exists_isPrimitivePrimeDivisor_iff_mainTheoremException`:
over `A[X]` (`A` a UFD), if `P, Q : A[X]` are nonzero coprime polynomials with
`0 < P.natDegree ∨ 0 < Q.natDegree`, `2 ≤ n`, and `¬ ringChar A ∣ n`, then `lucasU P Q n` has no
primitive prime divisor if and only if `MainTheoremException P Q n` holds. -/
theorem not_exists_isPrimitivePrimeDivisor_iff_mainTheoremException_of_span_sup_eq_top
    {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    {P Q : A[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hcop : Ideal.span ({P} : Set A[X]) ⊔ Ideal.span ({Q} : Set A[X]) = ⊤)
    (hdeg : 0 < P.natDegree ∨ 0 < Q.natDegree)
    {n : ℕ} (hn : 2 ≤ n) (hpn : ¬ ringChar A ∣ n) :
    ¬ (∃ ϖ : A[X], IsPrimitivePrimeDivisor P Q n ϖ) ↔ MainTheoremException P Q n :=
  not_exists_isPrimitivePrimeDivisor_iff_mainTheoremException
    (isRegularLucas_of_span_sup_eq_top_of_pos_natDegree hP hQ hcop hdeg) hdeg hn hpn

private theorem C_mul_eq_C_contradiction {A : Type*} [CommRing A] [IsDomain A]
    {Q : A[X]} (hQ_pos : 0 < Q.natDegree) {c d : A} (hc : c ≠ 0)
    (heq : C c * Q = C d) : False := by
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQ_pos
  have hdeg_eq := congrArg natDegree heq
  rw [natDegree_mul (C_ne_zero.mpr hc) hQ_ne, natDegree_C, zero_add, natDegree_C] at hdeg_eq
  omega

private theorem contra_of_C_sq_eq {A : Type*} [CommRing A] [IsDomain A]
    {P Q : A[X]} (hQ_pos : 0 < Q.natDegree) {lam₁ lam₂ c : A} (hc : c ≠ 0)
    (hP : P = C lam₁) (heq : P ^ 2 = C c * Q + C lam₂) : False := by
  have hmul : C c * Q = C (lam₁ ^ 2 - lam₂) := by
    have hsq : P ^ 2 = C (lam₁ ^ 2) := by rw [hP, C_pow]
    rw [hsq] at heq
    rw [C_sub]
    linear_combination -heq
  exact C_mul_eq_C_contradiction hQ_pos hc hmul

private theorem contra_of_two_sq_eq {A : Type*} [CommRing A] [IsDomain A]
    {P Q : A[X]} (hQ_pos : 0 < Q.natDegree) {a b : ℕ} {lam₁ lam₂ : A}
    (hab : ((b - a : ℤ) : A) ≠ 0)
    (h₁ : P ^ 2 = ((a : ℤ) : A[X]) * Q + C lam₁)
    (h₂ : P ^ 2 = ((b : ℤ) : A[X]) * Q + C lam₂) : False := by
  have hmul : C ((b - a : ℤ) : A) * Q = C (lam₁ - lam₂) := by
    have hsub : ((b : ℤ) : A[X]) * Q - ((a : ℤ) : A[X]) * Q = C (lam₁ - lam₂) := by
      rw [C_sub]
      linear_combination h₁ - h₂
    rwa [← sub_mul, ← Int.cast_sub, ← C_eq_intCast] at hsub
  exact C_mul_eq_C_contradiction hQ_pos hab hmul

/-- Uniqueness of the exceptional index in `MainTheoremException` (`arXiv:2410.04957`, Section 3):
over `A[X]` (`A` an integral domain), if `0 < P.natDegree ∨ 0 < Q.natDegree`,
`¬ ringChar A ∣ n₁`, `¬ ringChar A ∣ n₂`, and both `MainTheoremException P Q n₁` and
`MainTheoremException P Q n₂` hold, then `n₁ = n₂`.

Note that the hypotheses `¬ ringChar A ∣ n₁` and `¬ ringChar A ∣ n₂` cannot be dropped, since in
characteristic `2` (respectively `3`) the `n = 4` (respectively `n = 6`) clause collapses to
`P ^ 2 = C lam` and can coexist with `n = 2`. -/
theorem atMostOne_mainTheoremException
    {A : Type*} [CommRing A] [IsDomain A] {P Q : A[X]}
    (hdeg : 0 < P.natDegree ∨ 0 < Q.natDegree)
    {n₁ n₂ : ℕ} (hn₁ : ¬ ringChar A ∣ n₁) (hn₂ : ¬ ringChar A ∣ n₂)
    (h₁ : MainTheoremException P Q n₁) (h₂ : MainTheoremException P Q n₂) :
    n₁ = n₂ := by
  have hQ_pos : 0 < Q.natDegree := pos_natDegree_Q_of_mainTheoremException hdeg hn₁ h₁
  obtain ⟨lam₁, _, ⟨rfl, hP₁, _⟩ | ⟨rfl, heq₁⟩ | ⟨rfl, heq₁⟩ | ⟨rfl, heq₁⟩⟩ :=
    (mainTheoremException_iff P Q n₁).mp h₁ <;>
  obtain ⟨lam₂, _, ⟨rfl, hP₂, _⟩ | ⟨rfl, heq₂⟩ | ⟨rfl, heq₂⟩ | ⟨rfl, heq₂⟩⟩ :=
    (mainTheoremException_iff P Q n₂).mp h₂
  · rfl
  · exact absurd (by simpa using heq₂)
      (fun h ↦ contra_of_C_sq_eq hQ_pos one_ne_zero hP₁ h)
  · exact absurd (by simpa [C_ofNat] using heq₂)
      (fun h ↦ contra_of_C_sq_eq hQ_pos (two_ne_zero_of_not_dvd_four hn₂) hP₁ h)
  · exact absurd (by simpa [C_ofNat] using heq₂)
      (fun h ↦ contra_of_C_sq_eq hQ_pos (three_ne_zero_of_not_dvd_six hn₂) hP₁ h)
  · exact absurd (by simpa using heq₁)
      (fun h ↦ contra_of_C_sq_eq hQ_pos one_ne_zero hP₂ h)
  · rfl
  · exact absurd (by simpa using heq₂) (fun h ↦
      contra_of_two_sq_eq hQ_pos (a := 1) (b := 2) (by norm_num) (by simpa using heq₁) h)
  · exact absurd (by simpa using heq₂) (fun h ↦
      contra_of_two_sq_eq hQ_pos (a := 1) (b := 3)
        (by simpa using two_ne_zero_of_not_dvd_six hn₂) (by simpa using heq₁) h)
  · exact absurd (by simpa [C_ofNat] using heq₁)
      (fun h ↦ contra_of_C_sq_eq hQ_pos (two_ne_zero_of_not_dvd_four hn₁) hP₂ h)
  · exact absurd (by simpa using heq₁) (fun h ↦
      contra_of_two_sq_eq hQ_pos (a := 1) (b := 2) (by norm_num) (by simpa using heq₂) h)
  · rfl
  · exact absurd (by simpa using heq₂) (fun h ↦
      contra_of_two_sq_eq hQ_pos (a := 2) (b := 3) (by norm_num) (by simpa using heq₁) h)
  · exact absurd (by simpa [C_ofNat] using heq₁)
      (fun h ↦ contra_of_C_sq_eq hQ_pos (three_ne_zero_of_not_dvd_six hn₁) hP₂ h)
  · exact absurd (by simpa using heq₁) (fun h ↦
      contra_of_two_sq_eq hQ_pos (a := 1) (b := 3)
        (by simpa using two_ne_zero_of_not_dvd_six hn₁) (by simpa using heq₂) h)
  · exact absurd (by simpa using heq₁) (fun h ↦
      contra_of_two_sq_eq hQ_pos (a := 2) (b := 3) (by norm_num) (by simpa using heq₂) h)
  · rfl

/-- Over `A[X]` (`A` a UFD), if `(P, Q)` is a regular Lucas sequence with
`0 < P.natDegree ∨ 0 < Q.natDegree`, then `lucasU P Q n` admits a primitive prime divisor for
every `n > 6` with `¬ ringChar A ∣ n`. -/
theorem exists_isPrimitivePrimeDivisor_of_six_lt
    {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    {P Q : A[X]} (hreg : IsRegularLucas P Q)
    (hdeg : 0 < P.natDegree ∨ 0 < Q.natDegree)
    {n : ℕ} (hn : 6 < n) (hpn : ¬ ringChar A ∣ n) :
    ∃ ϖ : A[X], IsPrimitivePrimeDivisor P Q n ϖ := by
  by_contra hnone
  have hex : MainTheoremException P Q n :=
    (not_exists_isPrimitivePrimeDivisor_iff_mainTheoremException hreg hdeg (by omega) hpn).mp hnone
  have hmem := hex.mem_finset
  have hle : n ≤ 6 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  omega

/-- Any index `n ≥ 2` with `¬ ringChar A ∣ n` at which a regular Lucas sequence `(P, Q)` over
`A[X]` (`0 < P.natDegree ∨ 0 < Q.natDegree`) fails to have a primitive prime divisor belongs to
`{2, 3, 4, 6}`. -/
theorem mem_exceptionalFinset_of_not_exists_isPrimitivePrimeDivisor
    {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    {P Q : A[X]} (hreg : IsRegularLucas P Q)
    (hdeg : 0 < P.natDegree ∨ 0 < Q.natDegree)
    {n : ℕ} (hn : 2 ≤ n) (hpn : ¬ ringChar A ∣ n)
    (hnone : ¬ ∃ ϖ : A[X], IsPrimitivePrimeDivisor P Q n ϖ) :
    n ∈ ({2, 3, 4, 6} : Finset ℕ) :=
  ((not_exists_isPrimitivePrimeDivisor_iff_mainTheoremException hreg hdeg hn hpn).mp
    hnone).mem_finset

/-- Uniqueness of the exceptional index (`arXiv:2410.04957`, Section 3): for a regular Lucas
sequence `(P, Q)` over `A[X]` (`A` a UFD) with `0 < P.natDegree ∨ 0 < Q.natDegree`, there is at
most one index `n ≥ 2` with `¬ ringChar A ∣ n` at which `lucasU P Q n` fails to have a primitive
prime divisor (and any such index lies in `{2, 3, 4, 6}`). -/
theorem exists_at_most_one_exceptional_index
    {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    {P Q : A[X]} (hreg : IsRegularLucas P Q)
    (hdeg : 0 < P.natDegree ∨ 0 < Q.natDegree)
    {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (hpn₁ : ¬ ringChar A ∣ n₁) (hpn₂ : ¬ ringChar A ∣ n₂)
    (h₁ : ¬ ∃ ϖ : A[X], IsPrimitivePrimeDivisor P Q n₁ ϖ)
    (h₂ : ¬ ∃ ϖ : A[X], IsPrimitivePrimeDivisor P Q n₂ ϖ) :
    n₁ = n₂ := by
  have he₁ :=
    (not_exists_isPrimitivePrimeDivisor_iff_mainTheoremException hreg hdeg hn₁ hpn₁).mp h₁
  have he₂ :=
    (not_exists_isPrimitivePrimeDivisor_iff_mainTheoremException hreg hdeg hn₂ hpn₂).mp h₂
  exact atMostOne_mainTheoremException hdeg hpn₁ hpn₂ he₁ he₂

/-- Existence of a single candidate exceptional index `n₀ ∈ {2, 3, 4, 6}` such that `lucasU P Q n`
admits a primitive prime divisor for all `n ≥ 2` with `¬ ringChar A ∣ n` and `n ≠ n₀`. -/
theorem exists_mem_finset_forall_ne_exists_isPrimitivePrimeDivisor
    {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    {P Q : A[X]} (hreg : IsRegularLucas P Q)
    (hdeg : 0 < P.natDegree ∨ 0 < Q.natDegree) :
    ∃ n₀ ∈ ({2, 3, 4, 6} : Finset ℕ),
      ∀ n : ℕ, 2 ≤ n → ¬ ringChar A ∣ n → n ≠ n₀ →
        ∃ ϖ : A[X], IsPrimitivePrimeDivisor P Q n ϖ := by
  classical
  by_cases hex :
      ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ¬ ringChar A ∣ n₀ ∧ ¬ ∃ ϖ : A[X], IsPrimitivePrimeDivisor P Q n₀ ϖ
  · obtain ⟨n₀, hn₀, hpn₀, hnone⟩ := hex
    refine ⟨n₀, mem_exceptionalFinset_of_not_exists_isPrimitivePrimeDivisor
      hreg hdeg hn₀ hpn₀ hnone, fun n hn hpn hne ↦ ?_⟩
    by_contra hnot
    exact hne (exists_at_most_one_exceptional_index hreg hdeg hn hn₀ hpn hpn₀ hnot hnone)
  · push Not at hex
    exact ⟨2, by decide, fun n hn hpn _ ↦ hex n hn hpn⟩

end MainTheorem

/-! ### Introduction counterexamples to Sha's theorem (`arXiv:2410.04957`, Section 1) -/

section Counterexamples

/-- **First counterexample to Sha's theorem (`arXiv:2410.04957`, Section 1)**: over `A[X]` for any
integral domain `A` with `ringChar A ≠ 3`, any non-constant polynomial `P : A[X]`, and any unit
`lam : Aˣ`, taking `Q = P ^ 2 - C (lam : A)` yields a `Δ`-regular Lucas sequence with
`¬ ringChar A ∣ 3`, `lucasU P Q 2 = P`, `lucasU P Q 3 = C (lam : A)`,
`lucasCyclotomic P Q 3 = C (lam : A)`, and no primitive prime divisor at `n = 3`. -/
theorem sha_counterexample_three {A : Type*} [CommRing A] [IsDomain A]
    (hchar3 : ringChar A ≠ 3) {P : A[X]} (hP : 0 < P.natDegree) (lam : Aˣ) :
    let Q : A[X] := P ^ 2 - C (lam : A)
    IsDeltaRegularLucas P Q ∧
      ¬ ringChar A ∣ 3 ∧
      lucasU P Q 2 = P ∧
      lucasU P Q 3 = C (lam : A) ∧
      lucasCyclotomic P Q 3 = C (lam : A) ∧
      ¬ ∃ ϖ : A[X], IsPrimitivePrimeDivisor P Q 3 ϖ := by
  let Q : A[X] := P ^ 2 - C (lam : A)
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hP
  have hQ_deg : Q.natDegree = 2 * P.natDegree := by
    have hlt : (C (lam : A)).natDegree < (P ^ 2).natDegree := by
      rw [natDegree_C, natDegree_pow]
      omega
    dsimp [Q]
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_pow]
  have hQ0 : Q ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hQ_deg
    omega
  have hcop : Ideal.span ({P} : Set A[X]) ⊔ Ideal.span ({Q} : Set A[X]) = ⊤ := by
    rw [ideal_span_sup_eq_top_iff_isCoprime]
    refine ⟨C ((lam⁻¹ : Aˣ) : A) * P, -C ((lam⁻¹ : Aˣ) : A), ?_⟩
    calc
      C ((lam⁻¹ : Aˣ) : A) * P * P + -C ((lam⁻¹ : Aˣ) : A) * Q
        = C ((lam⁻¹ : Aˣ) : A) * (P ^ 2 - (P ^ 2 - C (lam : A))) := by
            dsimp [Q]
            ring
      _ = C (((lam⁻¹ : Aˣ) : A) * (lam : A)) := by
            rw [sub_sub_cancel, ← C_mul]
      _ = 1 := by simp
  have hdreg : IsDeltaRegularLucas P Q :=
    isDeltaRegularLucas_of_span_sup_eq_top_of_pos_natDegree hP0 hQ0 hcop (Or.inl hP)
  have hp3 : ¬ ringChar A ∣ 3 := by
    intro hdvd
    rcases (CharP.char_is_prime_or_zero A (ringChar A)) with hprime | hzero
    · have hle : ringChar A ≤ 3 := Nat.le_of_dvd (by decide) hdvd
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h1 | h3
      · exact hprime.ne_one h1
      · exact hchar3 h3
    · rw [hzero, zero_dvd_iff] at hdvd
      omega
  have hU2 : lucasU P Q 2 = P := by
    simp [lucasU_add_two]
  have hU3 : lucasU P Q 3 = C (lam : A) := by
    have h3 : lucasU P Q 3 =
        P * lucasU P Q 2 - Q * lucasU P Q 1 :=
      lucasU_add_two P Q 1
    rw [hU2, lucasU_one, mul_one, ← sq] at h3
    rw [h3]
    dsimp [Q]
    ring
  have hQ3 : lucasCyclotomic P Q 3 = C (lam : A) := by
    rw [lucasCyclotomic_three]
    dsimp [Q]
    ring
  have hno : ¬ ∃ ϖ : A[X], IsPrimitivePrimeDivisor P Q 3 ϖ := by
    rintro ⟨ϖ, hϖ⟩
    have hdvd : ϖ ∣ C (lam : A) := by simpa only [hU3] using hϖ.dvd
    have hC0 : C (lam : A) ≠ 0 := C_ne_zero.mpr lam.ne_zero
    have hle := natDegree_le_of_dvd hdvd hC0
    rw [natDegree_C] at hle
    exact (hϖ.pos_natDegree.not_ge hle)
  exact ⟨hdreg, hp3, hU2, hU3, hQ3, hno⟩

/-- **Characteristic-root calculation for `sha_counterexample_three`**: over a field `K` with
`ringChar K ≠ 2`, the characteristic polynomial of `(P, P ^ 2 - C (lam : K))` in
`Kbar := AlgebraicClosure (FractionRing K[X])` has roots `a = (P - s) / 2` and `b = (P + s) / 2`
where `s ^ 2 = 4 * lam - 3 * P ^ 2`, and `TauCeti.homogeneousCyclotomic 3 a b = C (lam : K)`. -/
theorem sha_counterexample_three_charRoots {K : Type*} [Field K]
    (hchar2 : ringChar K ≠ 2) (P : K[X]) (lam : Kˣ) :
    let Q : K[X] := P ^ 2 - C (lam : K)
    let Kbar := AlgebraicClosure (FractionRing K[X])
    let φ : K[X] →+* Kbar := algebraMap K[X] Kbar
    ∃ a b s : Kbar,
      s ^ 2 = φ (C (4 * (lam : K)) - 3 * P ^ 2) ∧
        a = (φ P - s) / 2 ∧
        b = (φ P + s) / 2 ∧
        a + b = φ P ∧
        a * b = φ Q ∧
        TauCeti.homogeneousCyclotomic 3 a b = φ (C (lam : K)) := by
  let Q : K[X] := P ^ 2 - C (lam : K)
  let Kbar := AlgebraicClosure (FractionRing K[X])
  let φ : K[X] →+* Kbar := algebraMap K[X] Kbar
  have h2K : (2 : K) ≠ 0 := by
    intro h2
    have hdvd : ringChar K ∣ 2 := ringChar.dvd (by simpa using h2)
    rcases (CharP.char_is_prime_or_zero K (ringChar K)) with hprime | hzero
    · rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
      · exact hprime.ne_one h1
      · exact hchar2 h2'
    · rw [hzero, zero_dvd_iff] at hdvd
      omega
  have h2Kbar : (2 : Kbar) ≠ 0 := by
    have hinj : Function.Injective φ := algebraMap_injective_algebraicClosure
    intro h0
    apply h2K
    apply C_injective
    apply hinj
    rw [C_ofNat, C_0, map_ofNat, map_zero, h0]
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (φ (C (4 * (lam : K)) - 3 * P ^ 2))
  have hs2 : s ^ 2 = φ (C (4 * (lam : K)) - 3 * P ^ 2) := by rw [sq, ← hs]
  let a : Kbar := (φ P - s) / 2
  let b : Kbar := (φ P + s) / 2
  have hsum : a + b = φ P := by
    dsimp [a, b]
    field_simp [h2Kbar]
    ring
  have hprod : a * b = φ Q := by
    dsimp [a, b, Q]
    have hsub : φ (C (4 * (lam : K)) - 3 * P ^ 2) =
        4 * φ (C (lam : K)) - 3 * (φ P) ^ 2 := by
      have hC4 : (C (4 * (lam : K)) : K[X]) = 4 * C (lam : K) := by
        rw [C_mul, C_ofNat]
      rw [hC4]
      simp [map_sub, map_mul, map_pow, map_ofNat]
    have h4 : (4 : Kbar) ≠ 0 := by
      rw [show (4 : Kbar) = 2 * 2 by norm_num]
      exact mul_ne_zero h2Kbar h2Kbar
    calc
      (φ P - s) / 2 * ((φ P + s) / 2) = ((φ P) ^ 2 - s ^ 2) / 4 := by
          field_simp [h2Kbar]
          ring
      _ = ((φ P) ^ 2 - (4 * φ (C (lam : K)) - 3 * (φ P) ^ 2)) / 4 := by rw [hs2, hsub]
      _ = 4 * ((φ P) ^ 2 - φ (C (lam : K))) / 4 := by ring
      _ = φ (P ^ 2 - C (lam : K)) := by
          rw [mul_div_cancel_left₀ _ h4, map_sub, map_pow]
  have hcyc : TauCeti.homogeneousCyclotomic 3 a b = φ (C (lam : K)) := by
    rw [← lucasCyclotomic_eq_homogeneousCyclotomic hsum hprod (by decide : 2 ≤ 3),
      lucasCyclotomic_three, map_sub, map_pow]
    dsimp [Q]
    rw [map_sub, map_pow]
    ring
  exact ⟨a, b, s, hs2, rfl, rfl, hsum, hprod, hcyc⟩

/-- **Second counterexample to Sha's theorem (`arXiv:2410.04957`, Section 1)**: over `F[X]` for any
field `F` of characteristic `7` (in particular any finite field `𝔽_{7 ^ s}`), taking `P = 4 * X`
and `Q = 3 * X ^ 2 - 1` yields a `Δ`-regular Lucas sequence with `lucasCyclotomic P Q 6 = 3`,
`lucasU P Q 6 = 3 * lucasU P Q 2 * lucasU P Q 3`, and no primitive prime divisor at `n = 6`. -/
theorem sha_counterexample_char_seven {F : Type*} [Field F] [CharP F 7] :
    let P : F[X] := 4 * X
    let Q : F[X] := 3 * X ^ 2 - 1
    IsDeltaRegularLucas P Q ∧
      lucasCyclotomic P Q 6 = 3 ∧
      lucasU P Q 6 =
        3 * lucasU P Q 2 * lucasU P Q 3 ∧
      ¬ ∃ ϖ : F[X], IsPrimitivePrimeDivisor P Q 6 ϖ := by
  let P : F[X] := 4 * X
  let Q : F[X] := 3 * X ^ 2 - 1
  have h7_F : (7 : F) = 0 := by
    simpa using CharP.cast_eq_zero F 7
  have h7_poly : (7 : F[X]) = 0 := by
    rw [← C_ofNat, h7_F, C_0]
  have h4_F : (4 : F) ≠ 0 := by
    intro h4
    have h4' : ((4 : ℕ) : F) = 0 := by simpa using h4
    rw [CharP.cast_eq_zero_iff F 7 4] at h4'
    revert h4'
    decide
  have hP0 : P ≠ 0 := by
    dsimp [P]
    rw [show (4 : F[X]) = C 4 from rfl]
    exact mul_ne_zero (C_ne_zero.mpr h4_F) X_ne_zero
  have h3_F : (3 : F) ≠ 0 := by
    intro h3
    have h3' : ((3 : ℕ) : F) = 0 := by simpa using h3
    rw [CharP.cast_eq_zero_iff F 7 3] at h3'
    revert h3'
    decide
  have hQ_deg : Q.natDegree = 2 := by
    dsimp [Q]
    rw [show (3 : F[X]) = C 3 from rfl, show (1 : F[X]) = C 1 from rfl]
    have hlt : (C (1 : F)).natDegree < (C (3 : F) * X ^ 2).natDegree := by
      rw [natDegree_C, natDegree_mul (C_ne_zero.mpr h3_F) (pow_ne_zero 2 X_ne_zero),
        natDegree_C, natDegree_X_pow, zero_add]
      decide
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt,
      natDegree_mul (C_ne_zero.mpr h3_F) (pow_ne_zero 2 X_ne_zero), natDegree_C,
      natDegree_X_pow, zero_add]
  have hQ0 : Q ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hQ_deg
    omega
  have hcop : Ideal.span ({P} : Set F[X]) ⊔ Ideal.span ({Q} : Set F[X]) = ⊤ := by
    rw [ideal_span_sup_eq_top_iff_isCoprime]
    refine ⟨5 * P, -1, ?_⟩
    have h77 : (77 : F[X]) = 0 := by
      rw [show (77 : F[X]) = 11 * (7 : F[X]) by ring, h7_poly, mul_zero]
    calc
      5 * P * P + (-1) * Q = 77 * X ^ 2 + 1 := by dsimp [P, Q]; ring
      _ = 1 := by rw [h77, zero_mul, zero_add]
  have hdreg : IsDeltaRegularLucas P Q :=
    isDeltaRegularLucas_of_span_sup_eq_top_of_pos_natDegree hP0 hQ0 hcop (Or.inr (by omega))
  have hQ6 : lucasCyclotomic P Q 6 = 3 := by
    rw [lucasCyclotomic_six]
    calc
      P ^ 2 - 3 * Q = 7 * X ^ 2 + 3 := by dsimp [P, Q]; ring
      _ = 3 := by rw [h7_poly, zero_mul, zero_add]
  have hU2 : lucasU P Q 2 = P := by
    simp [lucasU_add_two]
  have hU3 : lucasU P Q 3 = P ^ 2 - Q := by
    have h3 := lucasU_add_two P Q 1
    rw [hU2, lucasU_one, mul_one, ← sq] at h3
    exact h3
  have hU6 : lucasU P Q 6 =
      3 * lucasU P Q 2 * lucasU P Q 3 := by
    have hprod := prod_divisors_lucasCyclotomic_eq_lucasU P Q (by decide : 1 ≤ 6)
    have hdiv : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
    rw [← hprod, hdiv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton,
      lucasCyclotomic_one, lucasCyclotomic_two,
      lucasCyclotomic_three, hQ6, hU2, hU3]
    ring
  have hp6 : ¬ ringChar F ∣ 6 := by
    rw [ringChar.eq F 7]
    decide
  have hno : ¬ ∃ ϖ : F[X], IsPrimitivePrimeDivisor P Q 6 ϖ := by
    rw [exists_isPrimitivePrimeDivisor_iff_pos_natDegree_lucasCyclotomic hdreg.isRegular
      (by decide : 2 ≤ 6) hp6, hQ6]
    rw [show (3 : F[X]) = C 3 from rfl, natDegree_C]
    exact lt_irrefl 0
  exact ⟨hdreg, hQ6, hU6, hno⟩

/-- Concrete instantiation of `sha_counterexample_char_seven` over `(ZMod 7)[X]`. -/
theorem sha_counterexample_zmod_seven :
    let P : (ZMod 7)[X] := 4 * X
    let Q : (ZMod 7)[X] := 3 * X ^ 2 - 1
    IsDeltaRegularLucas P Q ∧
      lucasCyclotomic P Q 6 = 3 ∧
      lucasU P Q 6 =
        3 * lucasU P Q 2 * lucasU P Q 3 ∧
      ¬ ∃ ϖ : (ZMod 7)[X], IsPrimitivePrimeDivisor P Q 6 ϖ := by
  have h7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact sha_counterexample_char_seven

end Counterexamples

/-! ### Concrete benchmarks for all exceptional cases and positive existence -/

section Benchmarks

private theorem isDeltaRegularLucas_int_of_coprime {P Q : ℤ[X]}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hcop : IsCoprime P Q)
    (hdeg : 0 < P.natDegree ∨ 0 < Q.natDegree) :
    IsDeltaRegularLucas P Q :=
  isDeltaRegularLucas_of_span_sup_eq_top_of_pos_natDegree hP hQ
    ((ideal_span_sup_eq_top_iff_isCoprime P Q).mpr hcop) hdeg

/-- Exceptional case `(1)` (`n = 2`) over `ℤ[X]`: `(P, Q) = (C 2, 2 * X + 1)` is `Δ`-regular,
satisfies `MainTheoremException P Q 2` with `λ = 2`, and has no primitive prime divisor at `n = 2`,
while admitting primitive prime divisors at every `n ≥ 3`. -/
example :
    let P : ℤ[X] := C 2
    let Q : ℤ[X] := 2 * X + 1
    IsDeltaRegularLucas P Q ∧
      MainTheoremException P Q 2 ∧
      (¬ ∃ ϖ : ℤ[X], IsPrimitivePrimeDivisor P Q 2 ϖ) ∧
      (∀ n : ℕ, 3 ≤ n → ∃ ϖ : ℤ[X], IsPrimitivePrimeDivisor P Q n ϖ) := by
  let P : ℤ[X] := C 2
  let Q : ℤ[X] := 2 * X + 1
  have hP0 : P ≠ 0 := C_ne_zero.mpr (by decide)
  have hQ_deg : Q.natDegree = 1 := by
    dsimp [Q]
    have hlt : (1 : ℤ[X]).natDegree < (2 * X : ℤ[X]).natDegree := by
      rw [natDegree_one, show (2 : ℤ[X]) = C 2 from rfl,
        natDegree_mul (C_ne_zero.mpr (by decide)) X_ne_zero, natDegree_C, natDegree_X]
      decide
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, show (2 : ℤ[X]) = C 2 from rfl,
      natDegree_mul (C_ne_zero.mpr (by decide)) X_ne_zero, natDegree_C, natDegree_X]
  have hQ0 : Q ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hQ_deg; omega
  have hcop : IsCoprime P Q := ⟨-X, 1, by dsimp [P, Q]; rw [C_ofNat]; ring⟩
  have hdreg := isDeltaRegularLucas_int_of_coprime hP0 hQ0 hcop (Or.inr (by omega))
  have hex : MainTheoremException P Q 2 :=
    ⟨2, by decide, Or.inl ⟨rfl, rfl, by omega⟩⟩
  have hpn : ∀ n : ℕ, 1 ≤ n → ¬ ringChar ℤ ∣ n := by
    intro n hn
    rw [ringChar.eq_zero, zero_dvd_iff]
    omega
  have hno2 : ¬ ∃ ϖ : ℤ[X], IsPrimitivePrimeDivisor P Q 2 ϖ :=
    (not_exists_isPrimitivePrimeDivisor_iff_mainTheoremException hdreg.isRegular
      (Or.inr (by omega)) le_rfl (hpn 2 (by decide))).mpr hex
  have hall : ∀ n : ℕ, 3 ≤ n → ∃ ϖ : ℤ[X], IsPrimitivePrimeDivisor P Q n ϖ := by
    intro n hn
    by_contra hnone
    have heq := exists_at_most_one_exceptional_index hdreg.isRegular (Or.inr (by omega))
      (by omega : 2 ≤ n) le_rfl (hpn n (by omega)) (hpn 2 (by decide)) hnone hno2
    omega
  exact ⟨hdreg, hex, hno2, hall⟩

/-- Exceptional case `(2)` (`n = 3`) over `ℤ[X]`: `(P, Q) = (X, X ^ 2 - 1)` is `Δ`-regular,
satisfies `MainTheoremException P Q 3` with `λ = 1`, and has no primitive prime divisor at
`n = 3`. -/
example :
    let P : ℤ[X] := X
    let Q : ℤ[X] := X ^ 2 - 1
    IsDeltaRegularLucas P Q ∧
      MainTheoremException P Q 3 ∧
      ¬ ∃ ϖ : ℤ[X], IsPrimitivePrimeDivisor P Q 3 ϖ := by
  let P : ℤ[X] := X
  let Q : ℤ[X] := X ^ 2 - 1
  have hQ_deg : Q.natDegree = 2 := by
    dsimp [Q]
    rw [show (1 : ℤ[X]) = C 1 from rfl,
      natDegree_sub_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
  have hQ0 : Q ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hQ_deg; omega
  have hdreg := isDeltaRegularLucas_int_of_coprime X_ne_zero hQ0
    ⟨X, -1, by dsimp [P, Q]; ring⟩ (Or.inl (by simp))
  have hex : MainTheoremException P Q 3 :=
    ⟨1, one_ne_zero, Or.inr (Or.inl ⟨rfl, by dsimp [P, Q]; rw [C_1]; ring⟩)⟩
  have hno : ¬ ∃ ϖ : ℤ[X], IsPrimitivePrimeDivisor P Q 3 ϖ :=
    (not_exists_isPrimitivePrimeDivisor_iff_mainTheoremException hdreg.isRegular
      (Or.inl (by simp)) (by decide) (by rw [ringChar.eq_zero]; decide)).mpr hex
  exact ⟨hdreg, hex, hno⟩

/-- Exceptional case `(3)` (`n = 4`) over `ℤ[X]`: `(P, Q) = (2 * X, 2 * X ^ 2 - 1)` is
`Δ`-regular, satisfies `MainTheoremException P Q 4` with `λ = 2`, and has no primitive prime
divisor at `n = 4`. -/
example :
    let P : ℤ[X] := 2 * X
    let Q : ℤ[X] := 2 * X ^ 2 - 1
    IsDeltaRegularLucas P Q ∧
      MainTheoremException P Q 4 ∧
      ¬ ∃ ϖ : ℤ[X], IsPrimitivePrimeDivisor P Q 4 ϖ := by
  let P : ℤ[X] := 2 * X
  let Q : ℤ[X] := 2 * X ^ 2 - 1
  have hP_deg : P.natDegree = 1 := by
    dsimp [P]
    rw [show (2 : ℤ[X]) = C 2 from rfl, natDegree_mul (C_ne_zero.mpr (by decide)) X_ne_zero,
      natDegree_C, natDegree_X]
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hP_deg; omega
  have hQ_deg : Q.natDegree = 2 := by
    dsimp [Q]
    rw [show (2 : ℤ[X]) = C 2 from rfl, show (1 : ℤ[X]) = C 1 from rfl]
    have hlt : (C (1 : ℤ)).natDegree < (C (2 : ℤ) * X ^ 2).natDegree := by
      rw [natDegree_C, natDegree_mul (C_ne_zero.mpr (by decide)) (pow_ne_zero 2 X_ne_zero),
        natDegree_C, natDegree_X_pow]
      decide
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt,
      natDegree_mul (C_ne_zero.mpr (by decide)) (pow_ne_zero 2 X_ne_zero),
      natDegree_C, natDegree_X_pow]
  have hQ0 : Q ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hQ_deg; omega
  have hdreg := isDeltaRegularLucas_int_of_coprime hP0 hQ0
    ⟨X, -1, by dsimp [P, Q]; ring⟩ (Or.inl (by omega))
  have hex : MainTheoremException P Q 4 :=
    ⟨2, by decide, Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp [P, Q]; rw [C_ofNat]; ring⟩))⟩
  have hno : ¬ ∃ ϖ : ℤ[X], IsPrimitivePrimeDivisor P Q 4 ϖ :=
    (not_exists_isPrimitivePrimeDivisor_iff_mainTheoremException hdreg.isRegular
      (Or.inl (by omega)) (by decide) (by rw [ringChar.eq_zero]; decide)).mpr hex
  exact ⟨hdreg, hex, hno⟩

/-- Exceptional case `(4)` (`n = 6`) over `ℤ[X]`: `(P, Q) = (3 * X, 3 * X ^ 2 - 1)` is
`Δ`-regular, satisfies `MainTheoremException P Q 6` with `λ = 3`, and has no primitive prime
divisor at `n = 6`. -/
example :
    let P : ℤ[X] := 3 * X
    let Q : ℤ[X] := 3 * X ^ 2 - 1
    IsDeltaRegularLucas P Q ∧
      MainTheoremException P Q 6 ∧
      ¬ ∃ ϖ : ℤ[X], IsPrimitivePrimeDivisor P Q 6 ϖ := by
  let P : ℤ[X] := 3 * X
  let Q : ℤ[X] := 3 * X ^ 2 - 1
  have hP_deg : P.natDegree = 1 := by
    dsimp [P]
    rw [show (3 : ℤ[X]) = C 3 from rfl, natDegree_mul (C_ne_zero.mpr (by decide)) X_ne_zero,
      natDegree_C, natDegree_X]
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hP_deg; omega
  have hQ_deg : Q.natDegree = 2 := by
    dsimp [Q]
    rw [show (3 : ℤ[X]) = C 3 from rfl, show (1 : ℤ[X]) = C 1 from rfl]
    have hlt : (C (1 : ℤ)).natDegree < (C (3 : ℤ) * X ^ 2).natDegree := by
      rw [natDegree_C, natDegree_mul (C_ne_zero.mpr (by decide)) (pow_ne_zero 2 X_ne_zero),
        natDegree_C, natDegree_X_pow]
      decide
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt,
      natDegree_mul (C_ne_zero.mpr (by decide)) (pow_ne_zero 2 X_ne_zero),
      natDegree_C, natDegree_X_pow]
  have hQ0 : Q ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hQ_deg; omega
  have hdreg := isDeltaRegularLucas_int_of_coprime hP0 hQ0
    ⟨X, -1, by dsimp [P, Q]; ring⟩ (Or.inl (by omega))
  have hex : MainTheoremException P Q 6 :=
    ⟨3, by decide, Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp [P, Q]; rw [C_ofNat]; ring⟩))⟩
  have hno : ¬ ∃ ϖ : ℤ[X], IsPrimitivePrimeDivisor P Q 6 ϖ :=
    (not_exists_isPrimitivePrimeDivisor_iff_mainTheoremException hdreg.isRegular
      (Or.inl (by omega)) (by decide) (by rw [ringChar.eq_zero]; decide)).mpr hex
  exact ⟨hdreg, hex, hno⟩

/-- Positive existence benchmarks on `(X, -1)` over `ℤ[X]`: primitive prime divisors exist at
`n = 5` and for every `n ≥ 7`. -/
example :
    (∃ ϖ : ℤ[X], IsPrimitivePrimeDivisor (X : ℤ[X]) (-1) 5 ϖ) ∧
      (∀ n : ℕ, 7 ≤ n → ∃ ϖ : ℤ[X], IsPrimitivePrimeDivisor (X : ℤ[X]) (-1) n ϖ) := by
  have hreg : IsRegularLucas (X : ℤ[X]) (-1) := isRegularLucas_X_neg_one_int
  have hdeg : 0 < (X : ℤ[X]).natDegree ∨ 0 < (-1 : ℤ[X]).natDegree := Or.inl (by simp)
  constructor
  · by_contra hno
    have hex := (not_exists_isPrimitivePrimeDivisor_iff_mainTheoremException hreg hdeg
      (by decide) (by rw [ringChar.eq_zero]; decide)).mp hno
    have hmem := hex.mem_finset
    revert hmem
    decide
  · intro n hn
    exact exists_isPrimitivePrimeDivisor_of_six_lt hreg hdeg (by omega)
      (by rw [ringChar.eq_zero, zero_dvd_iff]; omega)

/-- Sharpness check in characteristic `2` and `3`: without `¬ ringChar A ∣ n`,
`MainTheoremException (1 : (ZMod 2)[X]) X 2` and `MainTheoremException (1 : (ZMod 2)[X]) X 4`
both hold simultaneously (and similarly for `n = 2` and `n = 6` over `(ZMod 3)[X]`), whereas
`ringChar (ZMod 2) ∣ 4` and `ringChar (ZMod 3) ∣ 6`. -/
example :
    MainTheoremException (1 : (ZMod 2)[X]) X 2 ∧
      MainTheoremException (1 : (ZMod 2)[X]) X 4 ∧
      ringChar (ZMod 2) ∣ 4 ∧
      MainTheoremException (1 : (ZMod 3)[X]) X 2 ∧
      MainTheoremException (1 : (ZMod 3)[X]) X 6 ∧
      ringChar (ZMod 3) ∣ 6 := by
  have h2_char : (2 : (ZMod 2)[X]) = 0 := by
    rw [← C_ofNat, show (2 : ZMod 2) = 0 from by decide, C_0]
  have h3_char : (3 : (ZMod 3)[X]) = 0 := by
    rw [← C_ofNat, show (3 : ZMod 3) = 0 from by decide, C_0]
  refine ⟨⟨1, one_ne_zero, Or.inl ⟨rfl, C_1.symm, by simp⟩⟩,
    ⟨1, one_ne_zero, Or.inr (Or.inr (Or.inl ⟨rfl, by rw [h2_char, zero_mul, zero_add, C_1,
      one_pow]⟩))⟩,
    by rw [ringChar.eq (ZMod 2) 2]; decide,
    ⟨1, one_ne_zero, Or.inl ⟨rfl, C_1.symm, by simp⟩⟩,
    ⟨1, one_ne_zero, Or.inr (Or.inr (Or.inr ⟨rfl, by rw [h3_char, zero_mul, zero_add, C_1,
      one_pow]⟩))⟩,
    by rw [ringChar.eq (ZMod 3) 3]; decide⟩

end Benchmarks

end MainTheoremSection

end Papers.arxiv_2410_04957
