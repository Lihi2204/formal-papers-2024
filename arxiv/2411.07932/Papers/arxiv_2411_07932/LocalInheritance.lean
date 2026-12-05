module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seongmin Kim, "Inhomogeneous
   Khintchine–Groshev theorem without monotonicity", arXiv:2411.07932,
   https://arxiv.org/abs/2411.07932, DOI: https://doi.org/10.1112/blms.70114. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2411_07932.Preliminaries

import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Local Lower Bounds and Full Measure from QIA for Moving-Target Inhomogeneous Approximation

This module formalizes Section 3.2 of Seongmin Kim, *Inhomogeneous Khintchine–Groshev theorem
without monotonicity* (`KG.tex`), establishing local measure lower
bounds on open subsets of `[0, 1)^{n × m}` and deducing full Lebesgue measure from QIA in the
general setting of moving targets and multivariate approximating functions:

1. **Local lower bound on open $\ell^\infty$-balls (`\label{1st}`, `\label{2nd}`, `\label{3rd}`)**:
   splitting off a coordinate row attaining `Int.supNorm q`, counting admissible lattice centers via
   Möbius inversion and `Int.card_lattice_mem_openBox_sub_le`, and using
   `Nat.tendsto_card_divisors_div_totient` to show `C * |A_tilde_q| * |W| ≤ |A_tilde_q ∩ W|` for
   every `C < (1 / 2)^m` and large `|q|`.
2. **Local lower bound on open subsets of `[0, 1)^{n × m}` (Section 3.2 Lemma)**: upgrading the
   open-ball estimate to arbitrary open sets `U ⊆ DiophantineApproximation.unitCube (Fin n × Fin m)`
   (and unrestricted open sets intersecting `DiophantineApproximation.unitCube`) via
   `MeasureTheory.exists_finset_disjoint_openBalls_subset_of_isOpen`.
3. **Moving-target coprime approximable set and Theorem 4 (`\label{thm4}`)**: defining
   `coprimeApproximableSetMultivariate` and proving that divergence together with
   `ProbabilityTheory.IsShellQuasiIndepOnAverage` forces full Lebesgue measure `1`.
4. **Non-vacuity witnesses**: positive and negative membership witnesses on `Fin 2 × Fin 1 → ℝ`.

## Main declarations

- `Papers.«arxiv-2411.07932».exists_local_lower_bound_openBall_of_lt`,
  `Papers.«arxiv-2411.07932».exists_local_lower_bound_openBall`
- `Papers.«arxiv-2411.07932».volume_unitCube_sdiff_interior_eq_zero`,
  `Papers.«arxiv-2411.07932».exists_local_lower_bound_isOpen_of_lt`,
  `Papers.«arxiv-2411.07932».exists_local_lower_bound_isOpen`,
  `Papers.«arxiv-2411.07932».exists_local_lower_bound_isOpen_inter`
- `Papers.«arxiv-2411.07932».coprimeApproximableSetMultivariate`,
  `Papers.«arxiv-2411.07932».tendsto_shellMeasureSum_atTop_iff_not_summable`,
  `Papers.«arxiv-2411.07932».volume_coprimeApproximableSetMultivariate_eq_one`,
  `Papers.«arxiv-2411.07932».volume_real_coprimeApproximableSetMultivariate_eq_one`, and
`Papers.«arxiv-2411.07932».volume_coprimeApproximableSetMultivariate_eq_one_of_not_summable`
- `Papers.«arxiv-2411.07932».zero_mem_coprimeApproximableSetMultivariate_fin_two_one`,
  `Papers.«arxiv-2411.07932».zero_notMem_coprimeApproximableSetMultivariate_fin_two_one`

## Source correspondence

Corresponds to Section 3.2 of `KG.tex`:
- `(\ref{1st})`, `(\ref{2nd})`, `(\ref{3rd})` and ball step:
  `exists_local_lower_bound_openBall_of_lt`, `exists_local_lower_bound_openBall`.
- Section 3.2 unlabelled Lemma: `exists_local_lower_bound_isOpen_of_lt`,
  `exists_local_lower_bound_isOpen`, `exists_local_lower_bound_isOpen_inter`.
- `\label{thm4}`: `coprimeApproximableSetMultivariate`,
  `volume_coprimeApproximableSetMultivariate_eq_one`,
  `volume_real_coprimeApproximableSetMultivariate_eq_one`,
  `volume_coprimeApproximableSetMultivariate_eq_one_of_not_summable`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Measure Set
open scoped ENNReal

namespace Papers.arxiv_2411_07932

open DiophantineApproximation

/-! ### Section 1: Möbius Inversion and Shifted Lattice Counting Helpers -/

section ArithmeticHelpers

private lemma sum_moebius_divisors_eq_ite {k : ℕ} :
    ∑ l ∈ k.divisors, (ArithmeticFunction.moebius l : ℝ) = if k = 1 then 1 else 0 := by
  have hz : (∑ l ∈ k.divisors, ArithmeticFunction.moebius l : ℤ) = if k = 1 then 1 else 0 := by
    have hm := congrArg (fun f : ArithmeticFunction ℤ ↦ f k) ArithmeticFunction.moebius_mul_coe_zeta
    rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hm
  have hc := congrArg (fun z : ℤ ↦ (z : ℝ)) hz; push_cast at hc
  split_ifs at hc ⊢ <;> simpa using hc

private lemma sum_moebius_coprime_squarefree_inv_pow {d m b : ℕ} (hd : d ≠ 0) :
    ∑ l ∈ d.divisors.filter (fun l ↦ Nat.Coprime l b ∧ Squarefree l),
        (ArithmeticFunction.moebius l : ℝ) / ((l : ℝ) ^ m) =
      ∏ p ∈ d.primeFactors.filter (fun p ↦ ¬ p ∣ b), (1 - ((p : ℝ) ^ m)⁻¹) := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun l ↦ if l = 0 then 0 else if Nat.Coprime l b then ((l : ℝ) ^ m)⁻¹ else 0, by simp⟩
  have hf (l : ℕ) : f l = if l = 0 then 0 else if Nat.Coprime l b then ((l : ℝ) ^ m)⁻¹ else 0 := rfl
  have hf_mult : f.IsMultiplicative := ⟨by simp [f], fun {x y} _ ↦ by
    rcases eq_or_ne x 0 with rfl | hx; · simp [f]
    rcases eq_or_ne y 0 with rfl | hy; · simp [f]
    by_cases hxb : Nat.Coprime x b <;> by_cases hyb : Nat.Coprime y b <;>
      simp only [hf] <;> split_ifs <;> simp_all [Nat.coprime_mul_iff_left, mul_pow, mul_comm]⟩
  have hLHS : ∏ p ∈ d.primeFactors, (1 - f p) =
      ∏ p ∈ d.primeFactors.filter (fun p ↦ ¬ p ∣ b), (1 - ((p : ℝ) ^ m)⁻¹) := by
    rw [← Finset.prod_filter_mul_prod_filter_not d.primeFactors (fun p ↦ ¬ p ∣ b)]
    have h1 : ∏ p ∈ d.primeFactors.filter (fun p ↦ ¬ p ∣ b), (1 - f p) =
        ∏ p ∈ d.primeFactors.filter (fun p ↦ ¬ p ∣ b), (1 - ((p : ℝ) ^ m)⁻¹) :=
      Finset.prod_congr rfl fun p hp ↦ by
        have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        simp [hf, hpr.ne_zero, hpr.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hp).2]
    have h2 : ∏ p ∈ d.primeFactors.filter (fun p ↦ ¬ ¬ p ∣ b), (1 - f p) = 1 :=
      Finset.prod_eq_one fun p hp ↦ by
        have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        simp [hf, hpr.ne_zero, show ¬ Nat.Coprime p b from
          fun h ↦ (Finset.mem_filter.mp hp).2 (hpr.coprime_iff_not_dvd.mp h)]
    rw [h1, h2, mul_one]
  have hRHS : ∑ l ∈ d.divisors, (ArithmeticFunction.moebius l : ℝ) * f l =
      ∑ l ∈ d.divisors.filter (fun l ↦ Nat.Coprime l b),
        (ArithmeticFunction.moebius l : ℝ) / ((l : ℝ) ^ m) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [hf, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.pos_of_mem_divisors hl).ne']
    split_ifs <;> simp [div_eq_mul_inv]
  rw [← hRHS.symm.trans ((hf_mult.prodPrimeFactors_one_sub f hd).symm.trans hLHS)]
  refine Finset.sum_subset (fun l hl ↦ by
    simp only [Finset.mem_filter] at hl ⊢; exact ⟨hl.1, hl.2.1⟩) fun l hl hns ↦ ?_
  rw [Finset.mem_filter] at hl hns
  simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun hsq ↦ hns ⟨hl.1, hl.2, hsq⟩]

private lemma totient_div_le_prod_coprime_inv_pow {d m b K : ℕ} (hm : 1 ≤ m) (hdK : d ∣ K)
    (hK : K ≠ 0) : (K.totient : ℝ) / (K : ℝ) ≤
      ∏ p ∈ d.primeFactors.filter (fun p ↦ ¬ p ∣ b), (1 - ((p : ℝ) ^ m)⁻¹) := by
  have hsub : d.primeFactors.filter (fun p ↦ ¬ p ∣ b) ⊆ K.primeFactors :=
    (Finset.filter_subset _ _).trans (Nat.primeFactors_mono hdK hK)
  have hnn : ∀ p ∈ K.primeFactors, (0 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ (p : ℝ))]
  have htot : (K.totient : ℝ) / (K : ℝ) = ∏ p ∈ K.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ ↦ (x : ℝ)) (Nat.totient_eq_mul_prod_factors K).symm
    push_cast at h; rw [← h, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)).ne']
  rw [htot]
  calc ∏ p ∈ K.primeFactors, (1 - (p : ℝ)⁻¹)
      ≤ ∏ p ∈ d.primeFactors.filter (fun p ↦ ¬ p ∣ b), (1 - (p : ℝ)⁻¹) := by
          rw [← Finset.prod_sdiff hsub]
          exact (mul_le_mul_of_nonneg_right (Finset.prod_le_one₀ (fun p hp ↦
            hnn p (Finset.mem_sdiff.mp hp).1) (fun p _ ↦ by
              linarith [show (0 : ℝ) ≤ (p : ℝ)⁻¹ by positivity]))
            (Finset.prod_nonneg fun p hp ↦ hnn p (hsub hp))).trans_eq (one_mul _)
    _ ≤ ∏ p ∈ d.primeFactors.filter (fun p ↦ ¬ p ∣ b), (1 - ((p : ℝ) ^ m)⁻¹) :=
          Finset.prod_le_prod₀ (fun p hp ↦ hnn p (hsub hp)) fun p hp ↦ by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
            linarith [inv_anti₀ (by linarith : (0 : ℝ) < (p : ℝ))
              (le_self_pow₀ (by linarith : (1 : ℝ) ≤ (p : ℝ)) (by omega : m ≠ 0))]

private lemma exists_shift_iff_dvd_mul_add {m l b : ℕ} (hl : 1 ≤ l) (hlb : Nat.Coprime l b)
    (a : Fin m → ℤ) : ∃ s : Fin m → ℤ, ∀ p : Fin m → ℤ,
      (l ∣ Int.vecGcd fun j ↦ (b : ℤ) * p j + a j) ↔
        ∃ k : Fin m → ℤ, p = fun j ↦ (l : ℤ) * k j + s j := by
  have : NeZero l := ⟨Nat.pos_iff_ne_zero.mp hl⟩
  have hunit : IsUnit (b : ZMod l) := (ZMod.isUnit_iff_coprime b l).mpr hlb.symm
  let s : Fin m → ℤ := fun j ↦ ((-(a j : ZMod l) * ((hunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l)).val : ℤ)
  have hs_mod (j : Fin m) : (l : ℤ) ∣ (b : ℤ) * s j + a j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast [s]
    rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_comm (b : ZMod l) (-(a j : ZMod l)), mul_assoc,
      hunit.mul_val_inv, mul_one, neg_add_cancel]
  have hcoord (p : Fin m → ℤ) (j : Fin m) :
      ((l : ℤ) ∣ (b : ℤ) * p j + a j) ↔ ∃ k : ℤ, p j = (l : ℤ) * k + s j := by
    refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · have hsub : (l : ℤ) ∣ (b : ℤ) * (p j - s j) := by
        simpa [mul_sub, sub_add_sub_cancel] using dvd_sub h (hs_mod j)
      have hc : IsCoprime (l : ℤ) (b : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hlb)
      obtain ⟨k, hk⟩ := hc.dvd_of_dvd_mul_left hsub; exact ⟨k, by linarith⟩
    · rw [hk, show (b : ℤ) * ((l : ℤ) * k + s j) + a j =
        (l : ℤ) * ((b : ℤ) * k) + ((b : ℤ) * s j + a j) by ring]
      exact dvd_add (dvd_mul_right _ _) (hs_mod j)
  refine ⟨s, fun p ↦ ?_⟩
  rw [Int.dvd_vecGcd_iff]; simp only [← Int.natCast_dvd, hcoord]
  exact ⟨fun h ↦ let ⟨k, hk⟩ := Classical.skolem.mp h; ⟨k, funext hk⟩,
    fun ⟨k, hk⟩ j ↦ ⟨k j, congrFun hk j⟩⟩

private lemma card_filter_dvd_eq_zero_of_not_coprime {m l b : ℕ} {a : Fin m → ℤ}
    (hab : Nat.gcd (Int.vecGcd a) b = 1) (hnc : ¬ Nat.Coprime l b) (B : Finset (Fin m → ℤ)) :
    (B.filter fun p ↦ l ∣ Int.vecGcd fun j ↦ (b : ℤ) * p j + a j).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _ hdiv
  have hga : Nat.gcd l b ∣ Int.vecGcd a := Int.dvd_vecGcd_iff.mpr fun j ↦ Int.natCast_dvd.mp
    ((dvd_add_right ((Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right l b)).mul_right (p j))).mp
      (Int.natCast_dvd.mpr ((Nat.gcd_dvd_left l b).trans (hdiv.trans (Int.vecGcd_dvd_natAbs _ j)))))
  exact hnc (Nat.dvd_one.mp (hab ▸ Nat.dvd_gcd hga (Nat.gcd_dvd_right l b)))

private lemma card_filter_dvd_box_sub_le {m l K b : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l)
    (hK : 0 < K) {r : ℝ} (hr : 0 < r) (hlb : Nat.Coprime l b) (a : Fin m → ℤ) (α : Fin m → ℝ)
    (B : Finset (Fin m → ℤ))
    (hB : ∀ p : Fin m → ℤ, p ∈ B ↔ ∀ j, (p j : ℝ) ∈ Set.Ioo (α j) (α j + (K : ℝ) * r)) :
    |((B.filter fun p ↦ l ∣ Int.vecGcd fun j ↦ (b : ℤ) * p j + a j).card : ℝ) -
        ((K : ℝ) * r / (l : ℝ)) ^ m| ≤
      ((m + 2 : ℝ) * (2 : ℝ) ^ m) * (((K : ℝ) * r / (l : ℝ)) ^ (m - 1) + 1) := by
  classical
  obtain ⟨s, hs⟩ := exists_shift_iff_dvd_mul_add hl hlb a
  have hcnt := Int.card_lattice_mem_openBox_sub_le (l := l) hm hl (by positivity : 0 ≤ (K : ℝ) * r)
    (fun j ↦ α j - (s j : ℝ))
  let T : Set (Fin m → ℤ) := {k | ∀ j, ((l : ℝ) * (k j : ℝ)) ∈
    Set.Ioo (α j - (s j : ℝ)) (α j - (s j : ℝ) + (K : ℝ) * r)}
  let f : (Fin m → ℤ) → (Fin m → ℤ) := fun k j ↦ (l : ℤ) * k j + s j
  have hf_inj : Function.Injective f := fun k₁ k₂ heq ↦ funext fun j ↦ mul_left_cancel₀
    (Int.natCast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hl))
    (by have := congrFun heq j; dsimp [f] at this; linarith)
  have himg : ((B.filter fun p ↦ l ∣ Int.vecGcd fun j ↦ (b : ℤ) * p j + a j) : Set (Fin m → ℤ)) =
      f '' T := by
    ext p; simp only [Finset.mem_coe, Finset.mem_filter, hB, hs, Set.mem_image, mem_ofPred_eq, T]
    constructor
    · rintro ⟨hpB, k, rfl⟩; refine ⟨k, fun j ↦ ?_, rfl⟩
      have hj := hpB j; rw [Set.mem_Ioo] at hj ⊢; push_cast [f] at hj
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨k, hkT, rfl⟩; refine ⟨fun j ↦ ?_, k, rfl⟩
      have hj := hkT j; rw [Set.mem_Ioo] at hj ⊢; push_cast [f]; exact ⟨by linarith, by linarith⟩
  rw [← Set.ncard_coe_finset, himg, Set.ncard_image_of_injective T hf_inj] at *
  exact hcnt.2

private lemma card_filter_coprimeCoordCond_ge {n m b : ℕ} (hm : 1 ≤ m) {q : Fin n → ℤ}
    (hq : q ≠ 0) (a : Fin m → ℤ) (hab : Nat.gcd (Int.vecGcd a) b = 1) {r : ℝ} (hr : 0 < r)
    (α : Fin m → ℝ) (B : Finset (Fin m → ℤ))
    (hB : ∀ p : Fin m → ℤ,
      p ∈ B ↔ ∀ j, (p j : ℝ) ∈ Set.Ioo (α j) (α j + (Int.supNorm q : ℝ) * r)) :
    ((Int.supNorm q : ℝ) * r) ^ m *
          ∏ p ∈ (Int.vecGcd q).primeFactors.filter (fun p ↦ ¬ p ∣ b), (1 - ((p : ℝ) ^ m)⁻¹) -
        ((Int.supNorm q).divisors.card : ℝ) * ((m + 2 : ℝ) * (2 : ℝ) ^ m) *
          (((Int.supNorm q : ℝ) * r) ^ (m - 1) + 1) ≤
      ((B.filter fun p ↦
        Nat.gcd (Int.vecGcd q) (Int.vecGcd fun j ↦ (b : ℤ) * p j + a j) = 1).card : ℝ) := by
  classical
  set d : ℕ := Int.vecGcd q; set K : ℕ := Int.supNorm q
  have hd_pos : 1 ≤ d := Int.vecGcd_pos_iff.mpr hq
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd_pos
  have hK_pos : 1 ≤ K := Int.supNorm_pos_of_ne_zero hq
  let cnt (l : ℕ) : ℝ :=
    ((B.filter fun p ↦ l ∣ Int.vecGcd fun j ↦ (b : ℤ) * p j + a j).card : ℝ)
  let Dgood : Finset ℕ := d.divisors.filter (fun l ↦ Nat.Coprime l b ∧ Squarefree l)
  have hswap :
      ((B.filter fun p ↦ Nat.gcd d (Int.vecGcd fun j ↦ (b : ℤ) * p j + a j) = 1).card : ℝ) =
        ∑ l ∈ Dgood, (ArithmeticFunction.moebius l : ℝ) * cnt l := by
    rw [Finset.card_filter, Nat.cast_sum]; simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hcard :
        (∑ p ∈ B, if Nat.gcd d (Int.vecGcd fun j ↦ (b : ℤ) * p j + a j) = 1 then (1 : ℝ) else 0) =
          ∑ p ∈ B, ∑ l ∈ d.divisors, if l ∣ Int.vecGcd fun j ↦ (b : ℤ) * p j + a j
            then (ArithmeticFunction.moebius l : ℝ) else 0 := Finset.sum_congr rfl fun p _ ↦ by
      rw [← sum_moebius_divisors_eq_ite, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext l; simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hd0,
        (Nat.gcd_pos_of_pos_left _ hd_pos).ne']) fun _ _ ↦ rfl
    rw [hcard, Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not d.divisors
      (fun l ↦ Nat.Coprime l b ∧ Squarefree l)]
    have h1 (l : ℕ) : (∑ p ∈ B, if l ∣ Int.vecGcd fun j ↦ (b : ℤ) * p j + a j
          then (ArithmeticFunction.moebius l : ℝ) else 0) =
        (ArithmeticFunction.moebius l : ℝ) * cnt l := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have h0 : ∑ l ∈ d.divisors.filter (fun l ↦ ¬ (Nat.Coprime l b ∧ Squarefree l)),
        ∑ p ∈ B, (if l ∣ Int.vecGcd fun j ↦ (b : ℤ) * p j + a j
          then (ArithmeticFunction.moebius l : ℝ) else 0) = 0 := Finset.sum_eq_zero fun l hl ↦ by
      rw [h1 l]; by_cases hcop : Nat.Coprime l b
      · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun hsq ↦
          (Finset.mem_filter.mp hl).2 ⟨hcop, hsq⟩]
      · simp [cnt, card_filter_dvd_eq_zero_of_not_coprime hab hcop B]
    rw [h0, add_zero]; exact Finset.sum_congr rfl fun l _ ↦ h1 l
  have hmain : ∑ l ∈ Dgood, (ArithmeticFunction.moebius l : ℝ) * (((K : ℝ) * r / (l : ℝ)) ^ m) =
      ((K : ℝ) * r) ^ m * ∏ p ∈ d.primeFactors.filter (fun p ↦ ¬ p ∣ b), (1 - ((p : ℝ) ^ m)⁻¹) := by
    rw [Finset.sum_congr rfl (fun l _ ↦ show (ArithmeticFunction.moebius l : ℝ) *
        (((K : ℝ) * r / (l : ℝ)) ^ m) = ((K : ℝ) * r) ^ m *
          ((ArithmeticFunction.moebius l : ℝ) / ((l : ℝ) ^ m)) by rw [div_pow]; ring),
      ← Finset.mul_sum]
    exact congrArg (((K : ℝ) * r) ^ m * ·) (sum_moebius_coprime_squarefree_inv_pow hd0)
  have herr_abs :
      |∑ l ∈ Dgood, (ArithmeticFunction.moebius l : ℝ) * (cnt l - ((K : ℝ) * r / (l : ℝ)) ^ m)| ≤
        (K.divisors.card : ℝ) * ((m + 2 : ℝ) * (2 : ℝ) ^ m) * (((K : ℝ) * r) ^ (m - 1) + 1) := by
    have hbound : ∀ l ∈ Dgood,
        |(ArithmeticFunction.moebius l : ℝ) * (cnt l - ((K : ℝ) * r / (l : ℝ)) ^ m)| ≤
          ((m + 2 : ℝ) * (2 : ℝ) ^ m) * (((K : ℝ) * r) ^ (m - 1) + 1) := fun l hl ↦ by
      rcases Finset.mem_filter.mp hl with ⟨hl_div, hlb, _⟩
      have hl1 : 1 ≤ l := Nat.pos_of_mem_divisors hl_div
      have hmoeb : |(ArithmeticFunction.moebius l : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := l)
      have hdiv_le : ((K : ℝ) * r / (l : ℝ)) ^ (m - 1) ≤ ((K : ℝ) * r) ^ (m - 1) :=
        pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) (by exact_mod_cast hl1)) _
      rw [abs_mul]
      exact (mul_le_mul hmoeb (card_filter_dvd_box_sub_le hm hl1 hK_pos hr hlb a α B hB)
        (abs_nonneg _) zero_le_one).trans (by rw [one_mul]; gcongr)
    have hD_card : (Dgood.card : ℝ) ≤ (K.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ _).trans
        (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hK_pos) (Int.vecGcd_dvd_supNorm q)))
    have hsum_le : ∑ l ∈ Dgood, |(ArithmeticFunction.moebius l : ℝ) *
        (cnt l - ((K : ℝ) * r / (l : ℝ)) ^ m)| ≤
        (Dgood.card : ℝ) * (((m + 2 : ℝ) * (2 : ℝ) ^ m) * (((K : ℝ) * r) ^ (m - 1) + 1)) :=
      (Finset.sum_le_sum hbound).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hsum_le.trans (by
      nlinarith [show 0 ≤ ((m + 2 : ℝ) * (2 : ℝ) ^ m) * (((K : ℝ) * r) ^ (m - 1) + 1) by
        positivity]))
  have hsplit : ((B.filter fun p ↦ Nat.gcd d (Int.vecGcd fun j ↦ (b : ℤ) * p j + a j) = 1).card :
      ℝ) = ∑ l ∈ Dgood, (ArithmeticFunction.moebius l : ℝ) * (((K : ℝ) * r / (l : ℝ)) ^ m) +
        ∑ l ∈ Dgood, (ArithmeticFunction.moebius l : ℝ) *
          (cnt l - ((K : ℝ) * r / (l : ℝ)) ^ m) := by
    rw [hswap, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsplit, hmain]; linarith [(abs_le.mp herr_abs).1]

private lemma exists_nat_threshold_error_le {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r)
    {η : ℝ} (hη : η < 1) :
    ∃ Q₀ : ℕ, 0 < Q₀ ∧ (∀ K : ℕ, Q₀ ≤ K → 1 ≤ (K : ℝ) * r) ∧
      ∀ {n b : ℕ} (q : Fin n → ℤ), Q₀ ≤ Int.supNorm q →
        ((Int.supNorm q).divisors.card : ℝ) * ((m + 2 : ℝ) * (2 : ℝ) ^ m) *
            (((Int.supNorm q : ℝ) * r) ^ (m - 1) + 1) ≤
          (1 - η) * ((Int.supNorm q : ℝ) * r) ^ m *
            ∏ p ∈ (Int.vecGcd q).primeFactors.filter (fun p ↦ ¬ p ∣ b), (1 - ((p : ℝ) ^ m)⁻¹) := by
  let ε₀ : ℝ := (1 - η) * r / (2 * (m + 2 : ℝ) * (2 : ℝ) ^ m)
  obtain ⟨Q₁, hQ₁⟩ := (Metric.tendsto_atTop.mp Nat.tendsto_card_divisors_div_totient) ε₀
    (by positivity [sub_pos.mpr hη, hr])
  have hKr_of {K : ℕ} (h : ⌈1 / r⌉₊ ≤ K) : 1 ≤ (K : ℝ) * r :=
    (div_le_iff₀ hr).mp ((Nat.le_ceil (1 / r)).trans (by exact_mod_cast h))
  refine ⟨max Q₁ (max 1 ⌈1 / r⌉₊), by positivity,
    fun K hK ↦ hKr_of ((le_max_right 1 _).trans ((le_max_right Q₁ _).trans hK)),
    fun {n b} q hq ↦ ?_⟩
  set K : ℕ := Int.supNorm q
  have hK1 : 1 ≤ K := (le_max_left 1 ⌈1 / r⌉₊).trans ((le_max_right Q₁ _).trans hq)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have htot_pos : (0 : ℝ) < (K.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hK1)
  have htau_le : (K.divisors.card : ℝ) / (K.totient : ℝ) ≤ ε₀ := by
    have hd := hQ₁ K ((le_max_left Q₁ _).trans hq)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd; exact hd.le
  have hmain_fac : (2 * (m + 2 : ℝ) * (2 : ℝ) ^ m / r) * ((K.divisors.card : ℝ) / (K : ℝ)) ≤
      (1 - η) * ((K.totient : ℝ) / (K : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right htau_le
      (by positivity : 0 ≤ 2 * (m + 2 : ℝ) * (2 : ℝ) ^ m / r * (K.totient : ℝ) / (K : ℝ))
    rw [show (K.divisors.card : ℝ) / (K.totient : ℝ) *
        (2 * (m + 2 : ℝ) * (2 : ℝ) ^ m / r * (K.totient : ℝ) / (K : ℝ)) =
        (2 * (m + 2 : ℝ) * (2 : ℝ) ^ m / r) * ((K.divisors.card : ℝ) / (K : ℝ)) by
      field_simp [htot_pos.ne', hK_pos.ne'], show ε₀ * (2 * (m + 2 : ℝ) * (2 : ℝ) ^ m / r *
        (K.totient : ℝ) / (K : ℝ)) = (1 - η) * ((K.totient : ℝ) / (K : ℝ)) by
      dsimp [ε₀]; field_simp [hr.ne', hK_pos.ne']] at hmul
    exact hmul
  have hKr1 : 1 ≤ (K : ℝ) * r := hKr_of ((le_max_right 1 _).trans ((le_max_right Q₁ _).trans hq))
  have hKr_m : ((K : ℝ) * r) ^ m = ((K : ℝ) * r) * ((K : ℝ) * r) ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  have hpow1 : 1 ≤ ((K : ℝ) * r) ^ (m - 1) := one_le_pow₀ hKr1
  have hprod_ge := totient_div_le_prod_coprime_inv_pow hm (Int.vecGcd_dvd_supNorm q)
    (Nat.ne_of_gt hK1) (b := b)
  calc (K.divisors.card : ℝ) * ((m + 2 : ℝ) * (2 : ℝ) ^ m) * (((K : ℝ) * r) ^ (m - 1) + 1)
      ≤ (K.divisors.card : ℝ) * ((m + 2 : ℝ) * (2 : ℝ) ^ m) * (2 * ((K : ℝ) * r) ^ (m - 1)) := by
          gcongr; linarith
    _ = ((2 * (m + 2 : ℝ) * (2 : ℝ) ^ m / r) * ((K.divisors.card : ℝ) / (K : ℝ))) *
          ((K : ℝ) * r) ^ m := by rw [hKr_m]; field_simp [hr.ne', hK_pos.ne']
    _ ≤ ((1 - η) * ∏ p ∈ (Int.vecGcd q).primeFactors.filter (fun p ↦ ¬ p ∣ b),
            (1 - ((p : ℝ) ^ m)⁻¹)) * ((K : ℝ) * r) ^ m :=
          mul_le_mul_of_nonneg_right (hmain_fac.trans (mul_le_mul_of_nonneg_left hprod_ge
            (sub_nonneg.mpr hη.le))) (by positivity)
    _ = _ := by ring

end ArithmeticHelpers

/-! ### Section 2: Coordinate Splitting and Local Lower Bound on Open Balls -/

section OpenBallLocalLowerBound

private lemma volume_ne_top_of_subset_unitCube {ι : Type*} [Fintype ι] {s : Set (ι → ℝ)}
    (hs : s ⊆ unitCube ι) : volume s ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [volume_unitCube]; exact ENNReal.one_ne_top) (measure_mono hs)

private def splitRowIdxEquiv {n : ℕ} (m : ℕ) (i₀ : Fin n) :
    Fin m ⊕ ({i : Fin n // i ≠ i₀} × Fin m) ≃ Fin n × Fin m where
  toFun | Sum.inl j => (i₀, j) | Sum.inr (i, j) => (i.1, j)
  invFun p := if h : p.1 = i₀ then Sum.inl p.2 else Sum.inr (⟨p.1, h⟩, p.2)
  left_inv | Sum.inl _ => by simp | Sum.inr ⟨⟨_, hi⟩, _⟩ => by simp [hi]
  right_inv p := by
    dsimp; split_ifs with h
    · exact Prod.ext h.symm rfl
    · rfl

private noncomputable def splitRowMeasEquiv {n : ℕ} (m : ℕ) (i₀ : Fin n) :
    (Fin n × Fin m → ℝ) ≃ᵐ ((Fin m → ℝ) × ({i : Fin n // i ≠ i₀} × Fin m → ℝ)) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (splitRowIdxEquiv m i₀)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi _)

private lemma splitRowMeasEquiv_symm_apply_row {n m : ℕ} (i₀ : Fin n) (x₀ : Fin m → ℝ)
    (z : {i : Fin n // i ≠ i₀} × Fin m → ℝ) (j : Fin m) :
    (splitRowMeasEquiv m i₀).symm (x₀, z) (i₀, j) = x₀ j := by
  rw [splitRowMeasEquiv, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
    MeasurableEquiv.symm_symm]
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) (splitRowIdxEquiv m i₀)
    ((MeasurableEquiv.sumPiEquivProdPi _).symm (x₀, z)) (Sum.inl j)

private lemma splitRowMeasEquiv_symm_apply_ne {n m : ℕ} (i₀ : Fin n) (x₀ : Fin m → ℝ)
    (z : {i : Fin n // i ≠ i₀} × Fin m → ℝ) {i : Fin n} (hi : i ≠ i₀) (j : Fin m) :
    (splitRowMeasEquiv m i₀).symm (x₀, z) (i, j) = z (⟨i, hi⟩, j) := by
  rw [splitRowMeasEquiv, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
    MeasurableEquiv.symm_symm]
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) (splitRowIdxEquiv m i₀)
    ((MeasurableEquiv.sumPiEquivProdPi _).symm (x₀, z)) (Sum.inr (⟨i, hi⟩, j))

private lemma realLinearForm_splitRow {n m : ℕ} (q : Fin n → ℤ) (i₀ : Fin n)
    (x₀ : Fin m → ℝ) (z : {i : Fin n // i ≠ i₀} × Fin m → ℝ) (j : Fin m) :
    realLinearForm q ((splitRowMeasEquiv m i₀).symm (x₀, z)) j =
      (q i₀ : ℝ) * x₀ j + ∑ i : {i : Fin n // i ≠ i₀}, (q i.1 : ℝ) * z (i, j) := by
  rw [realLinearForm_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    splitRowMeasEquiv_symm_apply_row]; congr 1
  rw [← Finset.sum_attach (Finset.univ.erase i₀)
    (fun i ↦ (q i : ℝ) * (splitRowMeasEquiv m i₀).symm (x₀, z) (i, j))]
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun i ↦ by simp [Finset.mem_erase])
    _ _ fun i ↦ ?_
  rw [splitRowMeasEquiv_symm_apply_ne i₀ x₀ z ((Finset.mem_erase.mp i.2).1) j]; rfl

private lemma mem_ball_splitRow_iff {n m : ℕ} (c : Fin n × Fin m → ℝ) {r : ℝ} (hr : 0 < r)
    (i₀ : Fin n) (x₀ : Fin m → ℝ) (z : {i : Fin n // i ≠ i₀} × Fin m → ℝ) :
    (splitRowMeasEquiv m i₀).symm (x₀, z) ∈ Metric.ball c r ↔
      x₀ ∈ Metric.ball (fun j : Fin m ↦ c (i₀, j)) r ∧
        z ∈ Metric.ball (fun p : {i : Fin n // i ≠ i₀} × Fin m ↦ c (p.1.1, p.2)) r := by
  simp only [Metric.mem_ball, dist_pi_lt_iff hr, Real.dist_eq]
  refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun ⟨⟨i, hi⟩, j⟩ ↦ ?_⟩, fun ⟨hx₀, hz⟩ ⟨i, j⟩ ↦ ?_⟩
  · simpa only [splitRowMeasEquiv_symm_apply_row] using h (i₀, j)
  · simpa only [splitRowMeasEquiv_symm_apply_ne i₀ x₀ z hi j] using h (i, j)
  · by_cases hi : i = i₀
    · subst hi; simpa only [splitRowMeasEquiv_symm_apply_row] using hx₀ j
    · simpa only [splitRowMeasEquiv_symm_apply_ne i₀ x₀ z hi j] using hz (⟨i, hi⟩, j)

private lemma ball_xCenter_disjoint {m : ℕ} {q₀ : ℤ} {K : ℕ} (hK : (0 : ℝ) < K)
    (hq0 : |(q₀ : ℝ)| = (K : ℝ)) (β : Fin m → ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin m → ℤ))
      fun p ↦ Metric.ball (fun j ↦ ((p j : ℝ) - β j) / (q₀ : ℝ)) (δ / (K : ℝ)) := by
  have hq0_ne : (q₀ : ℝ) ≠ 0 := fun h0 ↦ by simp [h0] at hq0; linarith
  intro p₁ _ p₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro x₀ hx₁ hx₂
  apply hne; funext j
  have h1 : |x₀ j - ((p₁ j : ℝ) - β j) / (q₀ : ℝ)| < δ / (K : ℝ) := by
    simpa only [Real.dist_eq] using (dist_pi_lt_iff (div_pos hδ0 hK)).mp (Metric.mem_ball.mp hx₁) j
  have h2 : |x₀ j - ((p₂ j : ℝ) - β j) / (q₀ : ℝ)| < δ / (K : ℝ) := by
    simpa only [Real.dist_eq] using (dist_pi_lt_iff (div_pos hδ0 hK)).mp (Metric.mem_ball.mp hx₂) j
  have hdiff_eq : ((p₁ j : ℝ) - (p₂ j : ℝ)) =
      (q₀ : ℝ) * ((x₀ j - ((p₂ j : ℝ) - β j) / (q₀ : ℝ)) -
        (x₀ j - ((p₁ j : ℝ) - β j) / (q₀ : ℝ))) := by field_simp [hq0_ne]; ring
  have hdiff_lt : |((p₁ j : ℝ) - (p₂ j : ℝ))| < 1 := by
    rw [hdiff_eq, abs_mul, hq0]
    have hlt := mul_lt_mul_of_pos_left ((abs_sub _ _).trans_lt (add_lt_add h2 h1)) hK
    have heq : (K : ℝ) * (δ / (K : ℝ) + δ / (K : ℝ)) = 2 * δ := by field_simp [hK.ne']; ring
    linarith
  rcases abs_lt.mp (by exact_mod_cast hdiff_lt : |p₁ j - p₂ j| < 1) with ⟨_, _⟩; omega

private lemma slice_volume_lower_bound {n m : ℕ} (hm : 0 < m)
    (c : Fin n × Fin m → ℝ) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball c r ⊆ unitCube (Fin n × Fin m))
    (a : Fin m → ℤ) (b : ℕ) (y : Fin m → ℝ) (q : Fin n → ℤ)
    (hab : Nat.gcd (Int.vecGcd a) b = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (hKr : 1 ≤ (Int.supNorm q : ℝ) * r) (η : ℝ)
    (herr : ((Int.supNorm q).divisors.card : ℝ) * ((m + 2 : ℝ) * (2 : ℝ) ^ m) *
        (((Int.supNorm q : ℝ) * r) ^ (m - 1) + 1) ≤
      (1 - η) * ((Int.supNorm q : ℝ) * r) ^ m *
        ∏ p ∈ (Int.vecGcd q).primeFactors.filter (fun p ↦ ¬ p ∣ b), (1 - ((p : ℝ) ^ m)⁻¹))
    (i₀ : Fin n) (hi₀ : (q i₀).natAbs = Int.supNorm q)
    (z : {i : Fin n // i ≠ i₀} × Fin m → ℝ)
    (hz : z ∈ Metric.ball (fun p : {i : Fin n // i ≠ i₀} × Fin m ↦ c (p.1.1, p.2)) r) :
    ENNReal.ofReal (η * r ^ m * volume.real (coprimeTargetSet n m a b y q δ)) ≤
      volume {x₀ : Fin m → ℝ | (splitRowMeasEquiv m i₀).symm (x₀, z) ∈
        coprimeTargetSet n m a b y q δ ∩ Metric.ball c r} := by
  classical
  set K : ℕ := Int.supNorm q
  have hK_pos : 0 < K := Nat.cast_pos.mp (pos_of_mul_pos_left (zero_lt_one.trans_le hKr) hr.le)
  have hq0 : q ≠ 0 := fun h0 ↦ by simp [K, h0] at hK_pos
  have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hqi₀_abs : |(q i₀ : ℝ)| = (K : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, hi₀, Int.cast_natCast]
  have hqi₀_ne : (q i₀ : ℝ) ≠ 0 := fun h0 ↦ by simp [h0] at hqi₀_abs; linarith
  let c₀ : Fin m → ℝ := fun j ↦ c (i₀, j)
  let β : Fin m → ℝ := fun j ↦ ∑ i : {i : Fin n // i ≠ i₀}, (q i.1 : ℝ) * z (i, j) - y j
  let α : Fin m → ℝ := fun j ↦ (β j + (q i₀ : ℝ) * c₀ j) - (K : ℝ) * (r / 2)
  let xCenter (p : Fin m → ℤ) : Fin m → ℝ := fun j ↦ ((p j : ℝ) - β j) / (q i₀ : ℝ)
  have hbox_fin : {p : Fin m → ℤ | ∀ j, (p j : ℝ) ∈ Set.Ioo (α j) (α j + (K : ℝ) * r)}.Finite := by
    simpa only [Nat.cast_one, one_mul] using
      (Int.card_lattice_mem_openBox_sub_le (l := 1) hm le_rfl (by positivity) α).1
  let B : Finset (Fin m → ℤ) := hbox_fin.toFinset
  have hB_iff (p : Fin m → ℤ) :
      p ∈ B ↔ ∀ j, (p j : ℝ) ∈ Set.Ioo (α j) (α j + (K : ℝ) * r) := by simp [B]
  let S : Finset (Fin m → ℤ) :=
    B.filter fun p ↦ Nat.gcd (Int.vecGcd q) (Int.vecGcd fun j ↦ (b : ℤ) * p j + a j) = 1
  have hball_sub (p : Fin m → ℤ) (hp : p ∈ S) :
      Metric.ball (xCenter p) (δ / (K : ℝ)) ⊆ {x₀ : Fin m → ℝ |
        (splitRowMeasEquiv m i₀).symm (x₀, z) ∈ coprimeTargetSet n m a b y q δ ∩ Metric.ball c r} :=
    fun x₀ hx₀ ↦ by
      have hc_mem : xCenter p ∈ Metric.ball c₀ (r / 2) := by
        rw [Metric.mem_ball, dist_pi_lt_iff (half_pos hr)]; intro j
        have hpj := (hB_iff p).mp (Finset.mem_filter.mp hp).1 j
        rw [Set.mem_Ioo] at hpj; dsimp [α] at hpj
        rw [Real.dist_eq, show xCenter p j - c₀ j = ((p j : ℝ) - (β j + (q i₀ : ℝ) * c₀ j)) /
            (q i₀ : ℝ) by dsimp [xCenter]; field_simp [hqi₀_ne]; ring,
          abs_div, hqi₀_abs, div_lt_iff₀ hK_real, abs_lt]
        constructor <;> linarith [hpj.1, hpj.2]
      have hx₀_c₀ : x₀ ∈ Metric.ball c₀ r := by
        have htri := dist_triangle x₀ (xCenter p) c₀
        have h1 : dist x₀ (xCenter p) < δ / (K : ℝ) := Metric.mem_ball.mp hx₀
        have h2 : dist (xCenter p) c₀ < r / 2 := Metric.mem_ball.mp hc_mem
        have hrad : δ / (K : ℝ) < r / 2 := (div_lt_div_of_pos_right hδ hK_real).trans_le
          ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith))
        exact Metric.mem_ball.mpr (by linarith)
      have hmemW : (splitRowMeasEquiv m i₀).symm (x₀, z) ∈ Metric.ball c r :=
        (mem_ball_splitRow_iff c hr i₀ x₀ z).mpr ⟨hx₀_c₀, hz⟩
      refine ⟨⟨hsub hmemW, p, fun j ↦ ?_, (Finset.mem_filter.mp hp).2⟩, hmemW⟩
      have hxj : |x₀ j - xCenter p j| < δ / (K : ℝ) := by
        simpa only [Real.dist_eq] using
          (dist_pi_lt_iff (div_pos hδ0 hK_real)).mp (Metric.mem_ball.mp hx₀) j
      have hlin : realLinearForm q ((splitRowMeasEquiv m i₀).symm (x₀, z)) j -
            (p j : ℝ) - y j = (q i₀ : ℝ) * (x₀ j - xCenter p j) := by
        rw [realLinearForm_splitRow]; dsimp [xCenter, β]; field_simp [hqi₀_ne]; ring
      rw [hlin, abs_mul, hqi₀_abs, mul_comm]; exact (lt_div_iff₀ hK_real).mp hxj
  have hS_lower : η * ((K : ℝ) * r) ^ m *
      ∏ p ∈ (Int.vecGcd q).primeFactors.filter (fun p ↦ ¬ p ∣ b), (1 - ((p : ℝ) ^ m)⁻¹) ≤
      (S.card : ℝ) := by
    have hge := card_filter_coprimeCoordCond_ge hm hq0 a hab hr α B hB_iff
    have hK_eq : Int.supNorm q = K := rfl; linarith [hge, herr, hK_eq]
  have hdisj : (S : Set (Fin m → ℤ)).PairwiseDisjoint
      (fun p ↦ Metric.ball (xCenter p) (δ / (K : ℝ))) :=
    (ball_xCenter_disjoint hK_real hqi₀_abs β hδ0 hδ).subset (Set.subset_univ _)
  have hvol_union : ENNReal.ofReal ((S.card : ℝ) * (2 * (δ / (K : ℝ))) ^ m) ≤ volume
      {x₀ : Fin m → ℝ | (splitRowMeasEquiv m i₀).symm (x₀, z) ∈
        coprimeTargetSet n m a b y q δ ∩ Metric.ball c r} :=
    calc ENNReal.ofReal ((S.card : ℝ) * (2 * (δ / (K : ℝ))) ^ m)
        = ∑ _p ∈ S, ENNReal.ofReal ((2 * (δ / (K : ℝ))) ^ m) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ = ∑ p ∈ S, volume (Metric.ball (xCenter p) (δ / (K : ℝ))) := Finset.sum_congr rfl fun _ _ ↦
            by rw [Real.volume_pi_ball _ (div_pos hδ0 hK_real), Fintype.card_fin]
      _ = volume (⋃ p ∈ S, Metric.ball (xCenter p) (δ / (K : ℝ))) :=
            (measure_biUnion_finset hdisj fun _ _ ↦ Metric.isOpen_ball.measurableSet).symm
      _ ≤ _ := measure_mono (Set.iUnion₂_subset hball_sub)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hvol_union
  rw [volume_real_coprimeTargetSet hq0 a hab y hδ0.le hδ, show η * r ^ m * ((2 * δ) ^ m *
      ∏ p ∈ (Int.vecGcd q).primeFactors.filter (fun p ↦ ¬ p ∣ b), (1 - ((p : ℝ) ^ m)⁻¹)) =
      (η * ((K : ℝ) * r) ^ m * ∏ p ∈ (Int.vecGcd q).primeFactors.filter (fun p ↦ ¬ p ∣ b),
        (1 - ((p : ℝ) ^ m)⁻¹)) * (2 * (δ / (K : ℝ))) ^ m by
    rw [mul_pow, mul_pow, mul_pow, div_pow]; field_simp [hK_real.ne']]
  exact mul_le_mul_of_nonneg_right hS_lower (by positivity)

/-- Local lower bound on open $\ell^\infty$-balls: for `0 < n`, `0 < m`, any open $\ell^\infty$-ball
`Metric.ball c r ⊆ DiophantineApproximation.unitCube (Fin n × Fin m)` with `0 < r`, any
moving-target data `(a, b, y, Ψ)` satisfying `Nat.gcd (Int.vecGcd (a q)) (b q) = 1` and
`0 ≤ Ψ q < 1 / 2` for `q ≠ 0`, and any `C < (1 / 2) ^ m`, there exists `Q₀ > 0` such that for all
`q` with `Q₀ ≤ Int.supNorm q`,
`C * volume.real (coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q)) * volume.real (Metric.ball c r) ≤`
`volume.real (coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q) ∩ Metric.ball c r)`. -/
theorem exists_local_lower_bound_openBall_of_lt {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (c : Fin n × Fin m → ℝ) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball c r ⊆ unitCube (Fin n × Fin m))
    (a : (Fin n → ℤ) → (Fin m → ℤ)) (b : (Fin n → ℤ) → ℕ)
    (y : (Fin n → ℤ) → (Fin m → ℝ)) (Ψ : (Fin n → ℤ) → ℝ)
    (hb_cop : ∀ q, q ≠ 0 → Nat.gcd (Int.vecGcd (a q)) (b q) = 1)
    (hΨ : ∀ q, q ≠ 0 → 0 ≤ Ψ q ∧ Ψ q < 1 / 2) {C : ℝ} (hC : C < (1 / 2 : ℝ) ^ m) :
    ∃ Q₀ : ℕ, 0 < Q₀ ∧ ∀ q : Fin n → ℤ, Q₀ ≤ Int.supNorm q →
      C * volume.real (coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q)) *
          volume.real (Metric.ball c r) ≤
        volume.real (coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q) ∩ Metric.ball c r) := by
  let C' : ℝ := max C ((1 / 2 : ℝ) ^ (m + 1))
  have hC_le : C ≤ C' := le_max_left _ _
  have hC'_lt : C' < (1 / 2 : ℝ) ^ m := max_lt hC (by
    rw [pow_succ]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ m by positivity])
  let η : ℝ := C' * (2 : ℝ) ^ m
  have hη_lt : η < 1 := by
    have hpow : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    nlinarith [mul_lt_mul_of_pos_right hC'_lt (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  obtain ⟨Q₀, hQ₀_pos, hKr, herr⟩ := exists_nat_threshold_error_le hm hr hη_lt
  refine ⟨Q₀, hQ₀_pos, fun q hq ↦ ?_⟩
  have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0, Int.supNorm_zero] at hq; omega
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le
    measureReal_nonneg) measureReal_nonneg).trans ?_
  rcases eq_or_lt_of_le (hΨ q hq0).1 with hΨ0 | hΨ_pos
  · rw [← hΨ0, coprimeTargetSet_eq_empty_of_nonpos hm (a q) (b q) (y q) q le_rfl]; simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, hi₀⟩ := Int.exists_natAbs_eq_supNorm q
  let e := splitRowMeasEquiv (n := n) m i₀
  let A := coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q) ∩ Metric.ball c r
  have hA_meas : MeasurableSet A :=
    (measurableSet_coprimeTargetSet _ _ _ _ _ _ _).inter Metric.isOpen_ball.measurableSet
  have hA_fin : volume A ≠ ⊤ := volume_ne_top_of_subset_unitCube
    (Set.inter_subset_left.trans (coprimeTargetSet_subset_unitCube _ _ _ _ _ _ _))
  have hmp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_measurePreserving_sumPiEquivProdPi _).comp
      (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (splitRowIdxEquiv m i₀)).symm
  let Y : Set ({i : Fin n // i ≠ i₀} × Fin m → ℝ) := Metric.ball (fun p ↦ c (p.1.1, p.2)) r
  let constVal : ℝ≥0∞ :=
    ENNReal.ofReal (η * r ^ m * volume.real (coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q)))
  have hslice (z : {i : Fin n // i ≠ i₀} × Fin m → ℝ) :
      Y.indicator (fun _ ↦ constVal) z ≤ volume {x₀ : Fin m → ℝ | e.symm (x₀, z) ∈ A} := by
    by_cases hz : z ∈ Y
    · rw [Set.indicator_of_mem hz]
      exact slice_volume_lower_bound hm c hr hsub (a q) (b q) (y q) q (hb_cop q hq0) hΨ_pos
        (hΨ q hq0).2 (hKr (Int.supNorm q) hq) η (herr q hq) i₀ hi₀ z hz
    · rw [Set.indicator_of_notMem hz]; exact bot_le
  have hvol_W : volume.real (Metric.ball c r) = (2 * r) ^ (n * m) := by
    rw [Measure.real, Real.volume_pi_ball c hr, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, ENNReal.toReal_ofReal (by positivity)]
  have hvol_Y : volume Y = ENNReal.ofReal ((2 * r) ^ ((n - 1) * m)) := by
    rw [Real.volume_pi_ball _ hr]; congr 3; simp
  have hnm : (n - 1) * m + m = n * m := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hn]
  have hvol_ENN :
      ENNReal.ofReal (C' * volume.real (coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q)) *
          volume.real (Metric.ball c r)) ≤ volume A :=
    calc ENNReal.ofReal (C' * volume.real (coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q)) *
            volume.real (Metric.ball c r))
        = constVal * volume Y := by
            rw [hvol_W, hvol_Y, ← ENNReal.ofReal_mul (by positivity)]; congr 1
            dsimp [constVal, η]; rw [← hnm, pow_add, mul_pow]; ring
      _ = ∫⁻ z, Y.indicator (fun _ ↦ constVal) z ∂volume := by
            rw [lintegral_indicator Metric.isOpen_ball.measurableSet, setLIntegral_const]
      _ ≤ ∫⁻ z, volume {x₀ : Fin m → ℝ | e.symm (x₀, z) ∈ A} ∂volume := lintegral_mono hslice
      _ = volume A := by
            rw [← hmp.symm.measure_preimage hA_meas.nullMeasurableSet, Measure.volume_eq_prod,
              Measure.prod_apply_symm (hA_meas.preimage e.symm.measurable)]; rfl
  rw [Measure.real]; exact (ENNReal.ofReal_le_iff_le_toReal hA_fin).mp hvol_ENN

/-- Explicit-constant local lower bound on open $\ell^\infty$-balls `Metric.ball c r` inside
`DiophantineApproximation.unitCube (Fin n × Fin m)` (`0 < n`, `0 < m`, `0 < r`, `hb_cop`, `hΨ`),
specializing `exists_local_lower_bound_openBall_of_lt` to `C = 1 / 4 ^ m`. -/
theorem exists_local_lower_bound_openBall {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (c : Fin n × Fin m → ℝ) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball c r ⊆ unitCube (Fin n × Fin m))
    (a : (Fin n → ℤ) → (Fin m → ℤ)) (b : (Fin n → ℤ) → ℕ)
    (y : (Fin n → ℤ) → (Fin m → ℝ)) (Ψ : (Fin n → ℤ) → ℝ)
    (hb_cop : ∀ q, q ≠ 0 → Nat.gcd (Int.vecGcd (a q)) (b q) = 1)
    (hΨ : ∀ q, q ≠ 0 → 0 ≤ Ψ q ∧ Ψ q < 1 / 2) :
    ∃ Q₀ : ℕ, 0 < Q₀ ∧ ∀ q : Fin n → ℤ, Q₀ ≤ Int.supNorm q →
      (1 / (4 : ℝ) ^ m) * volume.real (coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q)) *
          volume.real (Metric.ball c r) ≤
        volume.real (coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q) ∩ Metric.ball c r) :=
  exists_local_lower_bound_openBall_of_lt hn hm c hr hsub a b y Ψ hb_cop hΨ (by
    simpa only [one_div, inv_pow] using
      pow_lt_pow_left₀ (by norm_num : (4 : ℝ)⁻¹ < 2⁻¹) (by positivity) hm.ne')

end OpenBallLocalLowerBound

/-! ### Section 3: Local Lower Bound on Arbitrary Open Sets (Section 3.2 Lemma) -/

section OpenSetLocalLowerBound

/-- The boundary slice
`DiophantineApproximation.unitCube ι \ interior (DiophantineApproximation.unitCube ι)` has Lebesgue
measure zero for every finite index type `ι`. -/
theorem volume_unitCube_sdiff_interior_eq_zero (ι : Type*) [Fintype ι] :
    volume (unitCube ι \ interior (unitCube ι)) = 0 := by
  classical
  have hsub : unitCube ι \ interior (unitCube ι) ⊆
      ⋃ i : ι, {x : ι → ℝ | x i = 0} := fun x ⟨hx_cube, hx_nint⟩ ↦ by
    rw [unitCube_def] at hx_cube hx_nint
    rw [interior_pi_set Set.finite_univ] at hx_nint
    simp only [interior_Ico, Set.mem_univ_pi, Set.mem_Ico, Set.mem_Ioo, not_forall,
      not_and] at hx_cube hx_nint
    obtain ⟨i, hi⟩ := hx_nint
    exact Set.mem_iUnion.mpr ⟨i, le_antisymm (not_lt.mp fun h ↦ hi h (hx_cube i).2) (hx_cube i).1⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  have hpi : {x : ι → ℝ | x i = 0} =
      Set.univ.pi (Function.update (fun _ : ι ↦ (Set.univ : Set ℝ)) i {(0 : ℝ)}) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    refine ⟨fun h j ↦ ?_, fun h ↦ by simpa using h i⟩
    by_cases hij : j = i
    · subst hij; simp [h]
    · simp [Function.update_of_ne hij]
  rw [hpi, MeasureTheory.volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Sharp local lower bound on open subsets of `[0, 1)^{n × m}`: for `0 < n`, `0 < m`,
moving-target data `(a, b, y, Ψ)` satisfying `Nat.gcd (Int.vecGcd (a q)) (b q) = 1` and
`0 ≤ Ψ q < 1 / 2` for `q ≠ 0`, any `C < (1 / 2)^m`, and any open set
`U ⊆ DiophantineApproximation.unitCube (Fin n × Fin m)`, there exists `Q_U > 0` such that
`C * volume.real (coprimeTargetSet ...) * volume.real U ≤ volume.real (coprimeTargetSet ... ∩ U)`
for all `q` with `Q_U ≤ Int.supNorm q`. -/
theorem exists_local_lower_bound_isOpen_of_lt {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a : (Fin n → ℤ) → (Fin m → ℤ)) (b : (Fin n → ℤ) → ℕ)
    (y : (Fin n → ℤ) → (Fin m → ℝ)) (Ψ : (Fin n → ℤ) → ℝ)
    (hb_cop : ∀ q, q ≠ 0 → Nat.gcd (Int.vecGcd (a q)) (b q) = 1)
    (hΨ : ∀ q, q ≠ 0 → 0 ≤ Ψ q ∧ Ψ q < 1 / 2)
    {C : ℝ} (hC : C < (1 / 2 : ℝ) ^ m)
    (U : Set (Fin n × Fin m → ℝ)) (hU_open : IsOpen U)
    (hU_sub : U ⊆ unitCube (Fin n × Fin m)) :
    ∃ Q_U : ℕ, 0 < Q_U ∧ ∀ q : Fin n → ℤ, Q_U ≤ Int.supNorm q →
      C * volume.real (coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q)) * volume.real U ≤
        volume.real (coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q) ∩ U) := by
  classical
  let C₀ : ℝ := max C ((1 / 2 : ℝ) ^ (m + 1))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hC₀_lt : C₀ < (1 / 2 : ℝ) ^ m := max_lt hC (by
    rw [pow_succ]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ m by positivity])
  let C₁ : ℝ := (C₀ + (1 / 2 : ℝ) ^ m) / 2
  have hC₀_lt_C₁ : C₀ < C₁ := by dsimp [C₁]; linarith
  have hC₁_pos : 0 < C₁ := hC₀_pos.trans hC₀_lt_C₁
  obtain ⟨F, hw_pos, hw_sub, hF_disj, hF_vol⟩ :=
    MeasureTheory.exists_finset_disjoint_openBalls_subset_of_isOpen hU_open
      (volume_ne_top_of_subset_unitCube hU_sub) ((div_lt_one hC₁_pos).mpr hC₀_lt_C₁)
  have hball (w : F) : ∃ Q_w : ℕ, 0 < Q_w ∧ ∀ q : Fin n → ℤ, Q_w ≤ Int.supNorm q →
      C₁ * volume.real (coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q)) *
          volume.real (Metric.ball w.1.1 w.1.2) ≤
        volume.real (coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q) ∩
          Metric.ball w.1.1 w.1.2) :=
    exists_local_lower_bound_openBall_of_lt hn hm w.1.1 (hw_pos w.1 w.2)
      ((hw_sub w.1 w.2).trans hU_sub) a b y Ψ hb_cop hΨ (by dsimp [C₁]; linarith)
  choose Q_w hQ_w using hball
  refine ⟨max 1 (F.attach.sup Q_w), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun q hq ↦ ?_⟩
  have hC_le : C ≤ C₀ := le_max_left _ _
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC_le measureReal_nonneg) measureReal_nonneg).trans ?_
  let T := coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q)
  have hT_fin : volume T ≠ ∞ :=
    volume_ne_top_of_subset_unitCube (coprimeTargetSet_subset_unitCube _ _ _ _ _ _ _)
  calc C₀ * volume.real T * volume.real U
      = (C₁ * volume.real T) * ((C₀ / C₁) * volume.real U) := by field_simp [hC₁_pos.ne']
    _ ≤ (C₁ * volume.real T) * ∑ w ∈ F, volume.real (Metric.ball w.1 w.2) :=
        mul_le_mul_of_nonneg_left hF_vol
          (mul_nonneg hC₁_pos.le (measureReal_nonneg (μ := volume) (s := T)))
    _ = ∑ w ∈ F.attach, C₁ * volume.real T * volume.real (Metric.ball w.1.1 w.1.2) := by
        rw [Finset.mul_sum, ← Finset.sum_attach F]
    _ ≤ ∑ w ∈ F.attach, volume.real (T ∩ Metric.ball w.1.1 w.1.2) := Finset.sum_le_sum fun w _ ↦
        (hQ_w w).2 q ((Finset.le_sup (Finset.mem_attach F w)).trans ((le_max_right 1 _).trans hq))
    _ = volume.real (⋃ w ∈ F, (T ∩ Metric.ball w.1 w.2)) := by
        rw [Finset.sum_attach F (fun w ↦ volume.real (T ∩ Metric.ball w.1 w.2)),
          measureReal_biUnion_finset (fun w₁ hw₁ w₂ hw₂ hne ↦
            (hF_disj hw₁ hw₂ hne).mono Set.inter_subset_right Set.inter_subset_right)
          (fun _ _ ↦ (measurableSet_coprimeTargetSet _ _ _ _ _ _ _).inter
            Metric.isOpen_ball.measurableSet)
          (fun _ _ ↦ ne_top_of_le_ne_top hT_fin (measure_mono Set.inter_subset_left))]
    _ ≤ volume.real (T ∩ U) := measureReal_mono
          (Set.iUnion₂_subset fun w hw ↦ Set.inter_subset_inter_right T (hw_sub w hw))
          (ne_top_of_le_ne_top hT_fin (measure_mono Set.inter_subset_left))

/-- Local lower bound on open subsets of `[0, 1)^{n × m}`: for `0 < n`, `0 < m`, and moving-target
data `(a, b, y, Ψ)` satisfying `Nat.gcd (Int.vecGcd (a q)) (b q) = 1` and `0 ≤ Ψ q < 1 / 2` for
`q ≠ 0`, there exists `C_m > 0` such that for every open set
`U ⊆ DiophantineApproximation.unitCube (Fin n × Fin m)`,
`C_m * volume.real (coprimeTargetSet ...) * volume.real U ≤ volume.real (coprimeTargetSet ... ∩ U)`
for all sufficiently large `Int.supNorm q`. -/
theorem exists_local_lower_bound_isOpen {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a : (Fin n → ℤ) → (Fin m → ℤ)) (b : (Fin n → ℤ) → ℕ)
    (y : (Fin n → ℤ) → (Fin m → ℝ)) (Ψ : (Fin n → ℤ) → ℝ)
    (hb_cop : ∀ q, q ≠ 0 → Nat.gcd (Int.vecGcd (a q)) (b q) = 1)
    (hΨ : ∀ q, q ≠ 0 → 0 ≤ Ψ q ∧ Ψ q < 1 / 2) :
    ∃ C_m : ℝ, 0 < C_m ∧ ∀ U : Set (Fin n × Fin m → ℝ), IsOpen U →
      U ⊆ unitCube (Fin n × Fin m) →
      ∃ Q_U : ℕ, 0 < Q_U ∧ ∀ q : Fin n → ℤ, Q_U ≤ Int.supNorm q →
        C_m * volume.real (coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q)) * volume.real U ≤
          volume.real (coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q) ∩ U) :=
  ⟨(1 / 2 : ℝ) ^ (m + 1), by positivity, fun U hU hU_sub ↦
    exists_local_lower_bound_isOpen_of_lt hn hm a b y Ψ hb_cop hΨ (by
      rw [pow_succ]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ m by positivity]) U hU hU_sub⟩

/-- Unrestricted open-set local lower bound: for `0 < n`, `0 < m`, moving-target data `(a, b, y, Ψ)`
satisfying `Nat.gcd (Int.vecGcd (a q)) (b q) = 1` and `0 ≤ Ψ q < 1 / 2` for `q ≠ 0`, and every
open `U : Set (Fin n × Fin m → ℝ)`, there exists `Q_U > 0` such that for all `q` with
`Q_U ≤ Int.supNorm q`,
`((1 / 2) ^ (m + 1)) * volume.real (coprimeTargetSet ...) * volume.real (U ∩ unitCube _) ≤`
`volume.real (coprimeTargetSet ... ∩ U)`. -/
theorem exists_local_lower_bound_isOpen_inter {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a : (Fin n → ℤ) → (Fin m → ℤ)) (b : (Fin n → ℤ) → ℕ)
    (y : (Fin n → ℤ) → (Fin m → ℝ)) (Ψ : (Fin n → ℤ) → ℝ)
    (hb_cop : ∀ q, q ≠ 0 → Nat.gcd (Int.vecGcd (a q)) (b q) = 1)
    (hΨ : ∀ q, q ≠ 0 → 0 ≤ Ψ q ∧ Ψ q < 1 / 2)
    (U : Set (Fin n × Fin m → ℝ)) (hU_open : IsOpen U) :
    ∃ Q_U : ℕ, 0 < Q_U ∧ ∀ q : Fin n → ℤ, Q_U ≤ Int.supNorm q →
      (1 / 2 : ℝ) ^ (m + 1) * volume.real (coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q)) *
          volume.real (U ∩ unitCube (Fin n × Fin m)) ≤
        volume.real (coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q) ∩ U) := by
  let S := unitCube (Fin n × Fin m)
  obtain ⟨Q_U, hQ_U_pos, hQ_U⟩ := exists_local_lower_bound_isOpen_of_lt hn hm a b y Ψ hb_cop hΨ
    (C := (1 / 2 : ℝ) ^ (m + 1))
    (by rw [pow_succ]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ m by positivity])
    (U ∩ interior S) (hU_open.inter isOpen_interior) (Set.inter_subset_right.trans interior_subset)
  have hvol_eq : volume.real (U ∩ S) = volume.real (U ∩ interior S) := by
    have hdiff_sub : (U ∩ S) \ (U ∩ interior S) ⊆ S \ interior S :=
      fun _ ⟨⟨hxU, hxS⟩, hnot⟩ ↦ ⟨hxS, fun h ↦ hnot ⟨hxU, h⟩⟩
    have hms : MeasurableSet (U ∩ interior S) :=
      hU_open.measurableSet.inter isOpen_interior.measurableSet
    have hadd := measure_sdiff_add_inter (μ := volume) (U ∩ S) hms
    rw [Set.inter_eq_right.mpr (Set.inter_subset_inter_right U interior_subset),
      measure_mono_null hdiff_sub (volume_unitCube_sdiff_interior_eq_zero _), zero_add] at hadd
    simp only [Measure.real, hadd]
  refine ⟨Q_U, hQ_U_pos, fun q hq ↦ ?_⟩
  rw [hvol_eq]; exact (hQ_U q hq).trans (measureReal_mono
    (Set.inter_subset_inter_right _ Set.inter_subset_left) (volume_ne_top_of_subset_unitCube
      (Set.inter_subset_left.trans (coprimeTargetSet_subset_unitCube _ _ _ _ _ _ _))))

end OpenSetLocalLowerBound

/-! ### Section 4: Moving-Target Coprime Approximable Set and Theorem 4 (`\label{thm4}`) -/

section TheoremFour

/-- Canonical probability-measure instance for Lebesgue measure restricted to
`DiophantineApproximation.unitCube`. -/
scoped instance instIsProbabilityMeasureVolumeRestrictUnitCube (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure ((volume : Measure (ι → ℝ)).restrict (unitCube ι)) :=
  isProbabilityMeasure_volume_restrict_unitCube ι

/-- The moving-target coprime $\Psi$-approximable set $\limsup_{|\mathbf{q}| \to \infty}
\tilde{A}_\mathbf{q}$ inside `[0, 1)^{n × m}`, defined as the shell $\limsup$ of
`coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q)` over `Int.shellFinset (Fin n)`. -/
noncomputable def coprimeApproximableSetMultivariate (n m : ℕ)
    (a : (Fin n → ℤ) → (Fin m → ℤ)) (b : (Fin n → ℤ) → ℕ) (y : (Fin n → ℤ) → (Fin m → ℝ))
    (Ψ : (Fin n → ℤ) → ℝ) : Set (Fin n × Fin m → ℝ) :=
  ProbabilityTheory.shellLimsup (Int.shellFinset (Fin n))
    (fun q ↦ coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q))

lemma coprimeApproximableSetMultivariate_def (n m : ℕ) (a : (Fin n → ℤ) → (Fin m → ℤ))
    (b : (Fin n → ℤ) → ℕ) (y : (Fin n → ℤ) → (Fin m → ℝ)) (Ψ : (Fin n → ℤ) → ℝ) :
    coprimeApproximableSetMultivariate n m a b y Ψ =
      ProbabilityTheory.shellLimsup (Int.shellFinset (Fin n))
        (fun q ↦ coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q)) := rfl

@[grind =]
lemma mem_coprimeApproximableSetMultivariate {n m : ℕ} {a : (Fin n → ℤ) → (Fin m → ℤ)}
    {b : (Fin n → ℤ) → ℕ} {y : (Fin n → ℤ) → (Fin m → ℝ)} {Ψ : (Fin n → ℤ) → ℝ}
    {x : Fin n × Fin m → ℝ} :
    x ∈ coprimeApproximableSetMultivariate n m a b y Ψ ↔
      ∀ Q : ℕ, ∃ k ≥ Q + 1, ∃ q ∈ Int.shellFinset (Fin n) k,
        x ∈ coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q) := by
  rw [coprimeApproximableSetMultivariate_def, ProbabilityTheory.mem_shellLimsup]

/-- Every point of `coprimeApproximableSetMultivariate` lies in
`DiophantineApproximation.unitCube`. -/
theorem coprimeApproximableSetMultivariate_subset_unitCube (n m : ℕ)
    (a : (Fin n → ℤ) → (Fin m → ℤ)) (b : (Fin n → ℤ) → ℕ)
    (y : (Fin n → ℤ) → (Fin m → ℝ)) (Ψ : (Fin n → ℤ) → ℝ) :
    coprimeApproximableSetMultivariate n m a b y Ψ ⊆ unitCube (Fin n × Fin m) := fun _ hx ↦
  let ⟨_, _, q, _, hq⟩ := mem_coprimeApproximableSetMultivariate.mp hx 0
  coprimeTargetSet_subset_unitCube _ _ _ _ _ q _ hq

/-- For a constant inhomogeneous shift `y₀ : Fin m → ℝ`, `coprimeApproximableSetMultivariate` is
contained in `DiophantineApproximation.inhomApproximableSetMultivariate n m y₀ Ψ`. -/
theorem coprimeApproximableSetMultivariate_subset_inhomApproximableSetMultivariate (n m : ℕ)
    (a : (Fin n → ℤ) → (Fin m → ℤ)) (b : (Fin n → ℤ) → ℕ) (y₀ : Fin m → ℝ)
    (Ψ : (Fin n → ℤ) → ℝ) :
    coprimeApproximableSetMultivariate n m a b (fun _ ↦ y₀) Ψ ⊆
      inhomApproximableSetMultivariate n m y₀ Ψ := by
  rw [inhomApproximableSetMultivariate_eq_shellLimsup]; intro x hx
  rw [ProbabilityTheory.mem_shellLimsup]; intro Q
  obtain ⟨k, hk, q, hq, hxq⟩ := mem_coprimeApproximableSetMultivariate.mp hx Q
  exact ⟨k, hk, q, hq, coprimeTargetSet_subset_inhomLinearFormSet _ _ _ _ _ _ _ hxq⟩

/-- Every `coprimeApproximableSetMultivariate` set is measurable. -/
theorem measurableSet_coprimeApproximableSetMultivariate (n m : ℕ)
    (a : (Fin n → ℤ) → (Fin m → ℤ)) (b : (Fin n → ℤ) → ℕ)
    (y : (Fin n → ℤ) → (Fin m → ℝ)) (Ψ : (Fin n → ℤ) → ℝ) :
    MeasurableSet (coprimeApproximableSetMultivariate n m a b y Ψ) := by
  rw [coprimeApproximableSetMultivariate_def]
  exact ProbabilityTheory.measurableSet_shellLimsup fun _ _ q _ ↦
    measurableSet_coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q)

/-- Equivalence between shell-measure divergence
(`Filter.Tendsto (shellMeasureSum ...) atTop atTop`) and non-summability of
`∑_{q ≠ 0} volume.real (coprimeTargetSet ...)`. -/
theorem tendsto_shellMeasureSum_atTop_iff_not_summable {n m : ℕ}
    (a : (Fin n → ℤ) → (Fin m → ℤ)) (b : (Fin n → ℤ) → ℕ)
    (y : (Fin n → ℤ) → (Fin m → ℝ)) (Ψ : (Fin n → ℤ) → ℝ) :
    Filter.Tendsto
        (ProbabilityTheory.shellMeasureSum (volume.restrict (unitCube (Fin n × Fin m)))
          (Int.shellFinset (Fin n)) (fun q ↦ coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q)))
        Filter.atTop Filter.atTop ↔
      ¬ Summable fun q : {q : Fin n → ℤ // q ≠ 0} ↦
          volume.real (coprimeTargetSet n m (a q.1) (b q.1) (y q.1) q.1 (Ψ q.1)) := by
  let ν := volume.restrict (unitCube (Fin n × Fin m))
  let B : (Fin n → ℤ) → Set (Fin n × Fin m → ℝ) :=
    fun q ↦ coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q)
  have hν_eq (q : Fin n → ℤ) : ν.real (B q) = volume.real (B q) := by
    rw [Measure.real, Measure.real, Measure.restrict_apply
        (measurableSet_coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q)),
      Set.inter_eq_left.mpr (coprimeTargetSet_subset_unitCube n m (a q) (b q) (y q) q (Ψ q))]
  let S := ProbabilityTheory.shellMeasureSum ν (Int.shellFinset (Fin n)) B
  have hS_eq (Q : ℕ) : S Q =
      ∑ q ∈ ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin n)) Q, volume.real (B q) := by
    dsimp [S]; rw [ProbabilityTheory.shellMeasureSum_def]
    exact Finset.sum_congr rfl fun q _ ↦ hν_eq q
  constructor
  · intro hdiv hsum
    have hle (Q : ℕ) : S Q ≤ ∑' q : {q : Fin n → ℤ // q ≠ 0}, volume.real (B q.1) := by
      rw [hS_eq Q]
      let f : (ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin n)) Q) →
          {q : Fin n → ℤ // q ≠ 0} := fun q ↦ ⟨q.1, fun h0 ↦ by
        obtain ⟨k, hk, hmem⟩ := ProbabilityTheory.mem_shellIndexBall.mp q.2
        rw [Finset.mem_Icc] at hk; rw [Int.mem_shellFinset, h0, Int.supNorm_zero] at hmem; omega⟩
      have hf_inj : Function.Injective f := fun _ _ h ↦
        Subtype.ext (congrArg (Subtype.val : {q : Fin n → ℤ // q ≠ 0} → Fin n → ℤ) h)
      rw [show (∑ q ∈ ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin n)) Q,
          volume.real (B q)) = ∑ q ∈ Finset.univ.image f, volume.real (B q.1) by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h), ← Finset.sum_coe_sort]]
      exact hsum.sum_le_tsum _ (fun _ _ ↦ measureReal_nonneg)
    obtain ⟨Q, hQ⟩ := (hdiv.eventually_gt_atTop
      (∑' q : {q : Fin n → ℤ // q ≠ 0}, volume.real (B q.1))).exists
    have hleQ := hle Q; dsimp [S] at hleQ; linarith
  · intro hnsum; refine Filter.tendsto_atTop_atTop.mpr fun M ↦ ?_; by_contra hnot; push Not at hnot
    have hbdd (Q : ℕ) : S Q ≤ M := let ⟨Q', hQQ', hQ'M⟩ := hnot Q
      ((ProbabilityTheory.shellMeasureSum_mono ν (Int.shellFinset (Fin n)) B) hQQ').trans hQ'M.le
    refine hnsum (summable_of_sum_le (c := M) (fun _ ↦ measureReal_nonneg) fun F ↦ ?_)
    let Q : ℕ := F.sup fun q ↦ Int.supNorm q.1
    have hsub :
        F.image Subtype.val ⊆ ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin n)) Q := by
      intro q hq; obtain ⟨q', hq'F, rfl⟩ := Finset.mem_image.mp hq
      exact ProbabilityTheory.mem_shellIndexBall.mpr ⟨Int.supNorm q'.1, Finset.mem_Icc.mpr
        ⟨Int.supNorm_pos_of_ne_zero q'.2, Finset.le_sup
          (f := fun x : {x : Fin n → ℤ // x ≠ 0} ↦ Int.supNorm x.1) hq'F⟩,
        Int.mem_shellFinset.mpr rfl⟩
    calc ∑ q ∈ F, volume.real (B q.1)
        = ∑ q ∈ F.image Subtype.val, volume.real (B q) := (Finset.sum_image
            (f := fun q ↦ volume.real (B q)) (fun _ _ _ _ h ↦ Subtype.ext h)).symm
      _ ≤ ∑ q ∈ ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin n)) Q, volume.real (B q) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ measureReal_nonneg
      _ = S Q := (hS_eq Q).symm
      _ ≤ M := hbdd Q

/-- Moving-target local-inheritance full-measure criterion: for `0 < n`, `0 < m`, moving-target
data `(a, b, y)` satisfying `Nat.gcd (Int.vecGcd (a q)) (b q) = 1` for `q ≠ 0`, and
`Ψ : (Fin n → ℤ) → ℝ` satisfying `0 ≤ Ψ q < 1 / 2` for `q ≠ 0`, if the shell measure sum diverges
and the sequence `coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q)` is quasi-independent on average,
then `coprimeApproximableSetMultivariate n m a b y Ψ` has full Lebesgue measure `1`. -/
theorem volume_coprimeApproximableSetMultivariate_eq_one {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a : (Fin n → ℤ) → (Fin m → ℤ)) (b : (Fin n → ℤ) → ℕ)
    (y : (Fin n → ℤ) → (Fin m → ℝ)) (Ψ : (Fin n → ℤ) → ℝ)
    (hb_cop : ∀ q, q ≠ 0 → Nat.gcd (Int.vecGcd (a q)) (b q) = 1)
    (hΨ : ∀ q, q ≠ 0 → 0 ≤ Ψ q ∧ Ψ q < 1 / 2)
    (hdiv : Filter.Tendsto
      (ProbabilityTheory.shellMeasureSum (volume.restrict (unitCube (Fin n × Fin m)))
        (Int.shellFinset (Fin n)) (fun q ↦ coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q)))
      Filter.atTop Filter.atTop)
    (hQIA : ProbabilityTheory.IsShellQuasiIndepOnAverage
      (volume.restrict (unitCube (Fin n × Fin m)))
      (Int.shellFinset (Fin n)) (fun q ↦ coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q))) :
    volume (coprimeApproximableSetMultivariate n m a b y Ψ) = 1 := by
  obtain ⟨C_m, hC_pos, hloc⟩ := exists_local_lower_bound_isOpen hn hm a b y Ψ hb_cop hΨ
  have hfull := ProbabilityTheory.measure_shellLimsup_eq_of_local_lower_bound_subset
    (μ := volume) (S := unitCube (Fin n × Fin m))
    (volume_unitCube_sdiff_interior_eq_zero (Fin n × Fin m))
    (B := fun q ↦ coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q))
    (fun _ _ q _ ↦ ⟨measurableSet_coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q),
      coprimeTargetSet_subset_unitCube n m (a q) (b q) (y q) q (Ψ q)⟩)
    hdiv hQIA ⟨C_m, hC_pos, fun U hU_open hU_sub ↦ by
      obtain ⟨Q_U, _, hQ_U⟩ := hloc U hU_open hU_sub
      exact ⟨Q_U, fun k hk q hq ↦ hQ_U q (by rw [Int.mem_shellFinset.mp hq]; exact hk)⟩⟩
  rw [coprimeApproximableSetMultivariate_def, hfull, volume_unitCube]

/-- Real-valued form of `volume_coprimeApproximableSetMultivariate_eq_one` under `0 < n`, `0 < m`,
coprimality `hb_cop`, `0 ≤ Ψ q < 1 / 2` for `q ≠ 0`, shell-measure divergence `hdiv`, and
quasi-independence on average `hQIA`. -/
theorem volume_real_coprimeApproximableSetMultivariate_eq_one {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a : (Fin n → ℤ) → (Fin m → ℤ)) (b : (Fin n → ℤ) → ℕ)
    (y : (Fin n → ℤ) → (Fin m → ℝ)) (Ψ : (Fin n → ℤ) → ℝ)
    (hb_cop : ∀ q, q ≠ 0 → Nat.gcd (Int.vecGcd (a q)) (b q) = 1)
    (hΨ : ∀ q, q ≠ 0 → 0 ≤ Ψ q ∧ Ψ q < 1 / 2)
    (hdiv : Filter.Tendsto
      (ProbabilityTheory.shellMeasureSum (volume.restrict (unitCube (Fin n × Fin m)))
        (Int.shellFinset (Fin n)) (fun q ↦ coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q)))
      Filter.atTop Filter.atTop)
    (hQIA : ProbabilityTheory.IsShellQuasiIndepOnAverage
      (volume.restrict (unitCube (Fin n × Fin m)))
      (Int.shellFinset (Fin n)) (fun q ↦ coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q))) :
    volume.real (coprimeApproximableSetMultivariate n m a b y Ψ) = 1 := by
  rw [Measure.real,
    volume_coprimeApproximableSetMultivariate_eq_one hn hm a b y Ψ hb_cop hΨ hdiv hQIA,
    ENNReal.toReal_one]

/-- Companion to `volume_coprimeApproximableSetMultivariate_eq_one` taking non-summability of
`∑_{q ≠ 0} volume.real (coprimeTargetSet ...)` in place of
`Filter.Tendsto (shellMeasureSum ...) atTop atTop`. -/
theorem volume_coprimeApproximableSetMultivariate_eq_one_of_not_summable {n m : ℕ} (hn : 0 < n)
    (hm : 0 < m) (a : (Fin n → ℤ) → (Fin m → ℤ)) (b : (Fin n → ℤ) → ℕ)
    (y : (Fin n → ℤ) → (Fin m → ℝ)) (Ψ : (Fin n → ℤ) → ℝ)
    (hb_cop : ∀ q, q ≠ 0 → Nat.gcd (Int.vecGcd (a q)) (b q) = 1)
    (hΨ : ∀ q, q ≠ 0 → 0 ≤ Ψ q ∧ Ψ q < 1 / 2)
    (hnsum : ¬ Summable fun q : {q : Fin n → ℤ // q ≠ 0} ↦
      volume.real (coprimeTargetSet n m (a q.1) (b q.1) (y q.1) q.1 (Ψ q.1)))
    (hQIA : ProbabilityTheory.IsShellQuasiIndepOnAverage
      (volume.restrict (unitCube (Fin n × Fin m)))
      (Int.shellFinset (Fin n)) (fun q ↦ coprimeTargetSet n m (a q) (b q) (y q) q (Ψ q))) :
    volume (coprimeApproximableSetMultivariate n m a b y Ψ) = 1 :=
  volume_coprimeApproximableSetMultivariate_eq_one hn hm a b y Ψ hb_cop hΨ
    ((tendsto_shellMeasureSum_atTop_iff_not_summable a b y Ψ).mpr hnsum) hQIA

end TheoremFour

/-! ### Section 5: Non-Vacuity Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `coprimeApproximableSetMultivariate` on
`Fin 2 × Fin 1 → ℝ`: with `a q = finOneVec 1`, `b q = 1`, `y = 0`, and `Ψ q = 1 / 4`, the origin
belongs to the approximable set via `q = ![(k + 1 : ℤ), 0]` and `p = 0`. -/
theorem zero_mem_coprimeApproximableSetMultivariate_fin_two_one :
    (0 : Fin 2 × Fin 1 → ℝ) ∈ coprimeApproximableSetMultivariate
      2 1 (fun _ ↦ finOneVec 1) (fun _ ↦ 1) 0 (fun _ ↦ 1 / 4) := by
  rw [mem_coprimeApproximableSetMultivariate]; intro Q
  let q : Fin 2 → ℤ := ![(Q + 1 : ℤ), 0]
  have hnat : ((Q : ℤ) + 1).natAbs = Q + 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add, Int.natAbs_natCast]
  refine ⟨Q + 1, le_rfl, q, Int.mem_shellFinset.mpr (le_antisymm
    (Finset.sup_le fun i _ ↦ by fin_cases i <;> simp [q, hnat])
    (by simpa [q, hnat] using Int.natAbs_le_supNorm q 0)), by simp, 0, fun _ ↦ ?_, ?_⟩
  · simp [realLinearForm_apply]
  · rw [coprimeCoordCond_iff, show (fun j : Fin 1 ↦ ((1 : ℕ) : ℤ) * (0 : Fin 1 → ℤ) j +
      finOneVec 1 j) = finOneVec 1 by ext j; simp, vecGcd_finOneVec]; simp

/-- Negative `[Nontrivial]` witness for `coprimeApproximableSetMultivariate` on `Fin 2 × Fin 1 → ℝ`:
with `a q = finOneVec 1`, `b q = 1`, `y _ _ = 1 / 2`, and `Ψ q = 1 / 4`, the origin is excluded
since every integer `p 0` is at distance at least `1 / 2` from `-1 / 2`. -/
theorem zero_notMem_coprimeApproximableSetMultivariate_fin_two_one :
    (0 : Fin 2 × Fin 1 → ℝ) ∉ coprimeApproximableSetMultivariate 2 1 (fun _ ↦ finOneVec 1)
      (fun _ ↦ 1) (fun _ _ ↦ (1 / 2 : ℝ)) (fun _ ↦ 1 / 4) := by
  intro hx; obtain ⟨_, _, q, _, _, p, hp, _⟩ := mem_coprimeApproximableSetMultivariate.mp hx 0
  have h0 := hp 0; simp only [realLinearForm_apply, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_sub] at h0
  rcases le_or_gt (p 0) (-1) with hle | hgt
  · have : (p 0 : ℝ) ≤ -1 := by exact_mod_cast hle
    rw [abs_of_nonneg (by linarith)] at h0; linarith
  · have : (0 : ℝ) ≤ (p 0 : ℝ) := by exact_mod_cast (by omega : 0 ≤ p 0)
    rw [abs_of_neg (by linarith)] at h0; linarith

end Witnesses

end Papers.arxiv_2411_07932
