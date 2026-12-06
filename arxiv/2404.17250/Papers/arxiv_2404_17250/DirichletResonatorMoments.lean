module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Shengbo Zhao, "Omega Theorems
   for Logarithmic Derivatives of Zeta and L-functions Near the 1-line", arXiv:2404.17250,
   https://arxiv.org/abs/2404.17250. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17250.Defs
public import Papers.arxiv_2404_17250.Resonator

import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
# Character Resonator Moments and Orthogonality Lower Bounds

This module defines the first and second Dirichlet character resonator moments $S_1(R, q)$,
$S_2(R, q)$ and their subset variants $S_1^*(R, q)$, $S_2^*(R, q)$ from Sections 5 and 6 of
Zhonghua Li and Shengbo Zhao, *Omega Theorems for Logarithmic Derivatives of Zeta and $L$-Functions
Near the $1$-Line* (`arXiv:2404.17250v1`), and proves their character-orthogonality lower bounds
unconditionally under standard Lean axioms.

## Main declarations

- `dirichletResonatorMoment1`, `dirichletResonatorMoment2`: full character moments $S_1(R, q)$
  and $S_2(R, q)$ over all Dirichlet characters modulo $q$.
- `dirichletResonatorSubsetMoment1`, `dirichletResonatorSubsetMoment2`: restricted moments
  $S_1^*(R, q)$ and $S_2^*(R, q)$ over a subset $S$ of Dirichlet characters modulo $q$.
- `dirichletResonatorMoment1_ge_totient`: diagonal lower bound $S_1(R, q) \ge \varphi(q)$ via
  character orthogonality.
- `dirichletResonatorMoment2_ge_prime_sum_mul_moment1`: prime-shift lower bound
  $S_2(R, q) \ge (\sum_{p \le X} (\log p / p^\sigma) r(p)) S_1(R, q)$ for prime $q > X$.
- `exists_mem_re_truncVonMangoldtTwistSum_ge_div`: averaging lower bound on any character subset
  $S$ with $S_1^*(R, q) > 0$.

## Source correspondence

- `PNMLB.tex` (`arXiv:2404.17250v1`), Section 5
  (`\label{proofthm3}`, equations `\eqref{finalq2}`, `\eqref{finalq5}`, lines 570–633) and
  Section 6 (`\label{proofthm4}`, lines 655–696).

## Formalization Notes

None.
-/

public section

open Complex Real Filter Set Finset
open scoped Topology ArithmeticFunction

namespace Papers.arxiv_2404_17250

/-! ### 1. Character Resonator Moment Definitions -/

/-- First character resonator moment `S_1(R, q) = ∑_{χ (mod q)} ‖R(χ)‖^2`. -/
noncomputable def dirichletResonatorMoment1 (q : ℕ) (X : ℝ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ q, ‖nearOneResonatorDirichlet X χ‖ ^ 2

theorem dirichletResonatorMoment1_def (q : ℕ) (X : ℝ) :
    dirichletResonatorMoment1 q X =
      ∑ χ : DirichletCharacter ℂ q, ‖nearOneResonatorDirichlet X χ‖ ^ 2 := by
  unfold dirichletResonatorMoment1
  congr 1

/-- Second character resonator moment
`S_2(R, q) = ∑_{χ (mod q)} Re(∑_{n ≤ Y} Λ(n) χ(n) n^{-σ}) ‖R(χ)‖^2`. -/
noncomputable def dirichletResonatorMoment2 (q : ℕ) (X Y σ : ℝ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ q,
    (truncVonMangoldtTwistSum χ Y σ 0).re * ‖nearOneResonatorDirichlet X χ‖ ^ 2

theorem dirichletResonatorMoment2_def (q : ℕ) (X Y σ : ℝ) :
    dirichletResonatorMoment2 q X Y σ =
      ∑ χ : DirichletCharacter ℂ q,
        (truncVonMangoldtTwistSum χ Y σ 0).re * ‖nearOneResonatorDirichlet X χ‖ ^ 2 := by
  unfold dirichletResonatorMoment2
  congr 1

/-- Subset first character resonator moment `S_1^*(R, q) = ∑_{χ ∈ S} ‖R(χ)‖^2`. -/
noncomputable def dirichletResonatorSubsetMoment1 {q : ℕ}
    (S : Finset (DirichletCharacter ℂ q)) (X : ℝ) : ℝ :=
  ∑ χ ∈ S, ‖nearOneResonatorDirichlet X χ‖ ^ 2

theorem dirichletResonatorSubsetMoment1_def {q : ℕ}
    (S : Finset (DirichletCharacter ℂ q)) (X : ℝ) :
    dirichletResonatorSubsetMoment1 S X = ∑ χ ∈ S, ‖nearOneResonatorDirichlet X χ‖ ^ 2 := by
  unfold dirichletResonatorSubsetMoment1
  rfl

/-- Subset second character resonator moment
`S_2^*(R, q) = ∑_{χ ∈ S} Re(∑_{n ≤ Y} Λ(n) χ(n) n^{-σ}) ‖R(χ)‖^2`. -/
noncomputable def dirichletResonatorSubsetMoment2 {q : ℕ}
    (S : Finset (DirichletCharacter ℂ q)) (X Y σ : ℝ) : ℝ :=
  ∑ χ ∈ S,
    (truncVonMangoldtTwistSum χ Y σ 0).re * ‖nearOneResonatorDirichlet X χ‖ ^ 2

theorem dirichletResonatorSubsetMoment2_def {q : ℕ}
    (S : Finset (DirichletCharacter ℂ q)) (X Y σ : ℝ) :
    dirichletResonatorSubsetMoment2 S X Y σ =
      ∑ χ ∈ S,
        (truncVonMangoldtTwistSum χ Y σ 0).re * ‖nearOneResonatorDirichlet X χ‖ ^ 2 := by
  unfold dirichletResonatorSubsetMoment2
  rfl

theorem dirichletResonatorMoment1_nonneg (q : ℕ) (X : ℝ) :
    0 ≤ dirichletResonatorMoment1 q X :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem dirichletResonatorSubsetMoment1_nonneg {q : ℕ}
    (S : Finset (DirichletCharacter ℂ q)) (X : ℝ) :
    0 ≤ dirichletResonatorSubsetMoment1 S X :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem dirichletResonatorSubsetMoment1_le_moment1 {q : ℕ}
    (S : Finset (DirichletCharacter ℂ q)) (X : ℝ) :
    dirichletResonatorSubsetMoment1 S X ≤ dirichletResonatorMoment1 q X :=
  Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-! ### 2. Character Orthogonality and Double-Series Expansion -/

private lemma summable_nearOneResonatorCoeff_prod (X : ℝ) :
    Summable fun p : ℕ × ℕ ↦ nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 :=
  Summable.mul_of_nonneg (summable_nearOneResonatorCoeff X) (summable_nearOneResonatorCoeff X)
    (nearOneResonatorCoeff_nonneg X) (nearOneResonatorCoeff_nonneg X)

private lemma sum_dirichletChar_mul_star_eq (q : ℕ) [NeZero q] (a b : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, χ a * star (χ b) =
      if IsUnit b ∧ a = b then (q.totient : ℂ) else 0 := by
  by_cases hb : IsUnit b
  · have hstar : ∀ χ : DirichletCharacter ℂ q, χ a * star (χ b) = χ b⁻¹ * χ a := fun χ ↦ by
      obtain ⟨u, rfl⟩ := hb
      have hinv1 : χ (u : ZMod q) * χ (u : ZMod q)⁻¹ = 1 := by
        rw [ZMod.inv_coe_unit u, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      have hne : χ (u : ZMod q) ≠ 0 := left_ne_zero_of_mul_eq_one hinv1
      have hnorm : ‖χ (u : ZMod q)‖ = 1 := by
        have hle1 : ‖χ (u : ZMod q)‖ ≤ 1 := χ.norm_le_one (u : ZMod q)
        have hge1 : 1 ≤ ‖χ (u : ZMod q)‖ := by
          have h1 : (1 : ℝ) = ‖χ (u : ZMod q)‖ * ‖χ (u : ZMod q)⁻¹‖ := by
            rw [← norm_mul, hinv1, norm_one]
          have h2 : ‖χ (u : ZMod q)‖ * ‖χ (u : ZMod q)⁻¹‖ ≤ ‖χ (u : ZMod q)‖ * 1 :=
            mul_le_mul_of_nonneg_left (χ.norm_le_one _) (norm_nonneg _)
          linarith
        linarith
      have hmul1 : χ (u : ZMod q) * star (χ (u : ZMod q)) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm,
          one_pow, Complex.ofReal_one]
      have hstar_eq : star (χ (u : ZMod q)) = χ (u : ZMod q)⁻¹ :=
        mul_left_cancel₀ hne (hmul1.trans hinv1.symm)
      rw [hstar_eq, mul_comm]
    simp_rw [hstar]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (ha := hb) a]
    by_cases hab : a = b <;> simp [hb, hab, eq_comm]
  · simp only [hb, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun χ _ ↦ ?_
    rw [χ.map_nonunit hb, star_zero, mul_zero]

private lemma norm_sq_nearOneResonatorDirichlet_eq {q : ℕ}
    (X : ℝ) (χ : DirichletCharacter ℂ q) :
    ‖nearOneResonatorDirichlet X χ‖ ^ 2 =
      (∑' p : ℕ × ℕ,
        ((nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 : ℝ) : ℂ) *
          (χ p.1 * star (χ p.2))).re := by
  have hsum_r : Summable (nearOneResonatorCoeff X) := summable_nearOneResonatorCoeff X
  have hsum_f : Summable fun n : ℕ ↦ (nearOneResonatorCoeff X n : ℂ) * χ n := by
    rw [← summable_norm_iff]
    refine hsum_r.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (nearOneResonatorCoeff_nonneg X n)]
    exact mul_le_of_le_one_right (nearOneResonatorCoeff_nonneg X n) (χ.norm_le_one n)
  let g_char : ℕ → ℂ := fun n ↦ star ((nearOneResonatorCoeff X n : ℂ) * χ n)
  have hsum_g_norm : Summable fun n : ℕ ↦ ‖g_char n‖ := by
    simpa only [g_char, norm_star] using hsum_f.norm
  have hprod := tsum_mul_tsum_of_summable_norm hsum_f.norm hsum_g_norm
  have hnorm_sq : ((‖nearOneResonatorDirichlet X χ‖ ^ 2 : ℝ) : ℂ) =
      nearOneResonatorDirichlet X χ * star (nearOneResonatorDirichlet X χ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hstar_tsum : star (nearOneResonatorDirichlet X χ) =
      ∑' n : ℕ, g_char n := by
    rw [nearOneResonatorDirichlet_def]
    simp only [g_char, Complex.star_def]
    exact Complex.conj_tsum fun n : ℕ ↦ (nearOneResonatorCoeff X n : ℂ) * χ n
  have hre : ‖nearOneResonatorDirichlet X χ‖ ^ 2 =
      (nearOneResonatorDirichlet X χ * star (nearOneResonatorDirichlet X χ)).re := by
    rw [← hnorm_sq, Complex.ofReal_re]
  rw [hre, hstar_tsum, nearOneResonatorDirichlet_def, hprod]
  congr 1
  refine tsum_congr fun p ↦ ?_
  simp only [g_char, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

private lemma summable_nearOneResonatorCoeff_prod_mul_ite (q : ℕ) (X : ℝ) (P : ℕ × ℕ → Prop)
    [DecidablePred P] :
    Summable fun p : ℕ × ℕ ↦
      nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 *
        (if P p then (q.totient : ℝ) else 0) :=
  ((summable_nearOneResonatorCoeff_prod X).mul_right (q.totient : ℝ)).of_nonneg_of_le
    (fun p ↦ mul_nonneg (mul_nonneg (nearOneResonatorCoeff_nonneg X p.1)
      (nearOneResonatorCoeff_nonneg X p.2)) (by split_ifs <;> simp [Nat.cast_nonneg]))
    fun p ↦ mul_le_mul_of_nonneg_left (by split_ifs <;> simp [Nat.cast_nonneg])
      (mul_nonneg (nearOneResonatorCoeff_nonneg X p.1) (nearOneResonatorCoeff_nonneg X p.2))

private lemma sum_char_mul_norm_sq_eq (q : ℕ) [NeZero q] (X : ℝ) (n : ℕ) :
    (∑ χ : DirichletCharacter ℂ q,
      (χ n * ((‖nearOneResonatorDirichlet X χ‖ ^ 2 : ℝ) : ℂ)).re) =
      ∑' p : ℕ × ℕ,
        nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 *
          (if IsUnit (p.2 : ZMod q) ∧ ((n * p.1 : ℕ) : ZMod q) = (p.2 : ZMod q)
           then (q.totient : ℝ) else 0) := by
  have hsum_r : Summable (nearOneResonatorCoeff X) := summable_nearOneResonatorCoeff X
  have hsum_pair_r := summable_nearOneResonatorCoeff_prod X
  have hinner_summable : ∀ χ : DirichletCharacter ℂ q,
      Summable fun p : ℕ × ℕ ↦
        ((nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 : ℝ) : ℂ) *
          (χ p.1 * star (χ p.2)) := fun χ ↦ by
    rw [← summable_norm_iff]
    refine hsum_pair_r.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (nearOneResonatorCoeff_nonneg X p.1)
        (nearOneResonatorCoeff_nonneg X p.2)), norm_mul, norm_star]
    have hχ_prod : ‖χ p.1‖ * ‖χ p.2‖ ≤ 1 :=
      (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one p.1)).trans (χ.norm_le_one p.2)
    exact mul_le_of_le_one_right
      (mul_nonneg (nearOneResonatorCoeff_nonneg X p.1) (nearOneResonatorCoeff_nonneg X p.2)) hχ_prod
  have hterm_summable : ∀ χ : DirichletCharacter ℂ q,
      Summable fun p : ℕ × ℕ ↦
        χ n * (((nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 : ℝ) : ℂ) *
          (χ p.1 * star (χ p.2))) := fun χ ↦
    (hinner_summable χ).mul_left (χ n)
  have h1 : ∀ χ : DirichletCharacter ℂ q,
      χ n * ((‖nearOneResonatorDirichlet X χ‖ ^ 2 : ℝ) : ℂ) =
        ∑' p : ℕ × ℕ,
          χ n * (((nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 : ℝ) : ℂ) *
            (χ p.1 * star (χ p.2))) := fun χ ↦ by
    have hnsq : ((‖nearOneResonatorDirichlet X χ‖ ^ 2 : ℝ) : ℂ) =
        ∑' p : ℕ × ℕ,
          ((nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 : ℝ) : ℂ) *
            (χ p.1 * star (χ p.2)) := by
      have hre := norm_sq_nearOneResonatorDirichlet_eq X χ
      have him : (∑' p : ℕ × ℕ,
          ((nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 : ℝ) : ℂ) *
            (χ p.1 * star (χ p.2))).im = 0 := by
        have hnsq0 : ((‖nearOneResonatorDirichlet X χ‖ ^ 2 : ℝ) : ℂ) =
            nearOneResonatorDirichlet X χ * star (nearOneResonatorDirichlet X χ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        have hsum_f : Summable fun m : ℕ ↦ (nearOneResonatorCoeff X m : ℂ) * χ m := by
          rw [← summable_norm_iff]
          refine hsum_r.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (nearOneResonatorCoeff_nonneg X m)]
          exact mul_le_of_le_one_right (nearOneResonatorCoeff_nonneg X m) (χ.norm_le_one m)
        let g_char : ℕ → ℂ := fun m ↦ star ((nearOneResonatorCoeff X m : ℂ) * χ m)
        have hsum_g_norm : Summable fun m : ℕ ↦ ‖g_char m‖ := by
          simpa only [g_char, norm_star] using hsum_f.norm
        have hprod := tsum_mul_tsum_of_summable_norm hsum_f.norm hsum_g_norm
        have heq_tsum : nearOneResonatorDirichlet X χ * star (nearOneResonatorDirichlet X χ) =
            ∑' p : ℕ × ℕ,
              ((nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 : ℝ) : ℂ) *
                (χ p.1 * star (χ p.2)) := by
          rw [nearOneResonatorDirichlet_def]
          simp only [Complex.star_def]
          rw [Complex.conj_tsum fun m : ℕ ↦ (nearOneResonatorCoeff X m : ℂ) * χ m]
          change (∑' m : ℕ, (nearOneResonatorCoeff X m : ℂ) * χ m) * ∑' m : ℕ, g_char m = _
          rw [hprod]
          refine tsum_congr fun p ↦ ?_
          simp only [g_char, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
          ring
        rw [← heq_tsum, ← hnsq0, Complex.ofReal_im]
      apply Complex.ext
      · rw [Complex.ofReal_re]; exact hre
      · rw [Complex.ofReal_im]; exact him.symm
    rw [hnsq, ← (hinner_summable χ).tsum_mul_left (χ n)]
  have hsum_swap :
      (∑ χ : DirichletCharacter ℂ q, χ n * ((‖nearOneResonatorDirichlet X χ‖ ^ 2 : ℝ) : ℂ)) =
        ∑' p : ℕ × ℕ,
          ((nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 : ℝ) : ℂ) *
            (if IsUnit (p.2 : ZMod q) ∧ ((n * p.1 : ℕ) : ZMod q) = (p.2 : ZMod q)
             then (q.totient : ℂ) else 0) := by
    simp_rw [h1]
    rw [← Summable.tsum_finsetSum fun χ _ ↦ hterm_summable χ]
    refine tsum_congr fun p ↦ ?_
    have hfactor :
        (∑ χ : DirichletCharacter ℂ q,
          χ n * (((nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 : ℝ) : ℂ) *
            (χ p.1 * star (χ p.2)))) =
        ((nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 : ℝ) : ℂ) *
          ∑ χ : DirichletCharacter ℂ q, χ ((n * p.1 : ℕ) : ZMod q) * star (χ p.2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [Nat.cast_mul, map_mul]
      ring
    rw [hfactor, sum_dirichletChar_mul_star_eq]
  have hsum_real_summable : Summable fun p : ℕ × ℕ ↦
      nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 *
        (if IsUnit (p.2 : ZMod q) ∧ ((n * p.1 : ℕ) : ZMod q) = (p.2 : ZMod q)
         then (q.totient : ℝ) else 0) :=
    summable_nearOneResonatorCoeff_prod_mul_ite q X _
  have hsum_cplx_summable : Summable fun p : ℕ × ℕ ↦
      ((nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 : ℝ) : ℂ) *
        (if IsUnit (p.2 : ZMod q) ∧ ((n * p.1 : ℕ) : ZMod q) = (p.2 : ZMod q)
         then (q.totient : ℂ) else 0) := by
    rw [← summable_norm_iff]
    refine hsum_real_summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (nearOneResonatorCoeff_nonneg X p.1)
        (nearOneResonatorCoeff_nonneg X p.2))]
    split_ifs <;> simp
  rw [← Complex.re_sum, hsum_swap, Complex.re_tsum hsum_cplx_summable]
  refine tsum_congr fun p ↦ ?_
  split_ifs <;> simp

/-! ### 3. Diagonal and Prime-Shift Moment Lower Bounds -/

/-- **Diagonal lower bound (`S_1(R, q) ≥ φ(q)`)**: for every modulus `q ≥ 1` and parameter `X`,
`dirichletResonatorMoment1 q X ≥ q.totient`. -/
theorem dirichletResonatorMoment1_ge_totient (q : ℕ) [NeZero q] (X : ℝ) :
    (q.totient : ℝ) ≤ dirichletResonatorMoment1 q X := by
  have h1 : dirichletResonatorMoment1 q X =
      ∑' p : ℕ × ℕ,
        nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 *
          (if IsUnit (p.2 : ZMod q) ∧ ((1 * p.1 : ℕ) : ZMod q) = (p.2 : ZMod q)
           then (q.totient : ℝ) else 0) := by
    have h := sum_char_mul_norm_sq_eq q X 1
    simp only [Nat.cast_one, MulChar.map_one, one_mul, Complex.ofReal_re] at h
    unfold dirichletResonatorMoment1
    simpa only [one_mul] using h
  rw [h1]
  have hsum_term : Summable fun p : ℕ × ℕ ↦
      nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 *
        (if IsUnit (p.2 : ZMod q) ∧ ((1 * p.1 : ℕ) : ZMod q) = (p.2 : ZMod q)
         then (q.totient : ℝ) else 0) :=
    summable_nearOneResonatorCoeff_prod_mul_ite q X _
  have hle := hsum_term.le_tsum (1, 1) fun p _ ↦
    mul_nonneg (mul_nonneg (nearOneResonatorCoeff_nonneg X p.1)
      (nearOneResonatorCoeff_nonneg X p.2)) (by split_ifs <;> simp [Nat.cast_nonneg])
  simpa using hle

/-- **Prime-shift lower bound**: for a prime modulus `q` with `X < q` and
`0 < X ≤ Y`,
`S_2(R, q) ≥ (∑_{p ≤ X} (log p / p^σ) * r(p)) * S_1(R, q)`. -/
theorem dirichletResonatorMoment2_ge_prime_sum_mul_moment1 {q : ℕ} [NeZero q] (hq : q.Prime)
    {X Y : ℝ} (hX : 0 < X) (hXY : X ≤ Y) (hXq : X < (q : ℝ)) (σ : ℝ) :
    (∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
        (Real.log p / (p : ℝ) ^ σ) * nearOneResonatorCoeff X p) *
      dirichletResonatorMoment1 q X ≤
    dirichletResonatorMoment2 q X Y σ := by
  have hS1_eq : dirichletResonatorMoment1 q X =
      ∑' p : ℕ × ℕ,
        nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 *
          (if IsUnit (p.2 : ZMod q) ∧ (p.1 : ZMod q) = (p.2 : ZMod q)
           then (q.totient : ℝ) else 0) := by
    have h := sum_char_mul_norm_sq_eq q X 1
    simp only [Nat.cast_one, MulChar.map_one, one_mul, Complex.ofReal_re] at h
    unfold dirichletResonatorMoment1
    exact h
  have hsum_s1 : Summable fun p : ℕ × ℕ ↦
      nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 *
        (if IsUnit (p.2 : ZMod q) ∧ (p.1 : ZMod q) = (p.2 : ZMod q)
         then (q.totient : ℝ) else 0) :=
    summable_nearOneResonatorCoeff_prod_mul_ite q X _
  have hS2_expand : dirichletResonatorMoment2 q X Y σ =
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        (Λ n / (n : ℝ) ^ σ) *
          ∑' p : ℕ × ℕ,
            nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 *
              (if IsUnit (p.2 : ZMod q) ∧ ((n * p.1 : ℕ) : ZMod q) = (p.2 : ZMod q)
               then (q.totient : ℝ) else 0) := by
    unfold dirichletResonatorMoment2
    simp_rw [truncVonMangoldtTwistSum_def, Complex.re_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hterm_re : ∀ χ : DirichletCharacter ℂ q,
        ((Λ n : ℂ) * χ n / (n : ℂ) ^ ((σ : ℂ) + ((0 : ℝ) : ℂ) * I)).re *
          ‖nearOneResonatorDirichlet X χ‖ ^ 2 =
        (Λ n / (n : ℝ) ^ σ) * (χ n * ((‖nearOneResonatorDirichlet X χ‖ ^ 2 : ℝ) : ℂ)).re :=
      fun χ ↦ by
        have hexp : ((σ : ℂ) + ((0 : ℝ) : ℂ) * I) = (σ : ℂ) := by simp
        rw [hexp, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
          mul_div_right_comm, ← Complex.ofReal_div, Complex.re_ofReal_mul,
          mul_comm (χ n) _, Complex.re_ofReal_mul]
        ring
    have hsum_eq : (∑ χ : DirichletCharacter ℂ q,
        ((Λ n : ℂ) * χ n / (n : ℂ) ^ ((σ : ℂ) + ((0 : ℝ) : ℂ) * I)).re *
          ‖nearOneResonatorDirichlet X χ‖ ^ 2) =
        ∑ χ : DirichletCharacter ℂ q,
          (Λ n / (n : ℝ) ^ σ) * (χ n * ((‖nearOneResonatorDirichlet X χ‖ ^ 2 : ℝ) : ℂ)).re :=
      Finset.sum_congr rfl fun χ _ ↦ hterm_re χ
    rw [hsum_eq, ← Finset.mul_sum, sum_char_mul_norm_sq_eq q X n]
  rw [hS2_expand]
  have hprimes_sub : (Finset.Iic ⌊X⌋₊).filter Nat.Prime ⊆ Finset.Icc 1 ⌊Y⌋₊ := by
    intro p hp
    obtain ⟨hp_le, hp_pr⟩ := Finset.mem_filter.mp hp
    rw [Finset.mem_Icc]
    exact ⟨hp_pr.pos, (Finset.mem_Iic.mp hp_le).trans (Nat.floor_le_floor hXY)⟩
  have hprime_term_le : ∀ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
      (Real.log p / (p : ℝ) ^ σ) * nearOneResonatorCoeff X p * dirichletResonatorMoment1 q X ≤
        (Λ p / (p : ℝ) ^ σ) *
          ∑' q_pair : ℕ × ℕ,
            nearOneResonatorCoeff X q_pair.1 * nearOneResonatorCoeff X q_pair.2 *
              (if IsUnit (q_pair.2 : ZMod q) ∧ ((p * q_pair.1 : ℕ) : ZMod q) = (q_pair.2 : ZMod q)
               then (q.totient : ℝ) else 0) := by
    intro p hp
    obtain ⟨hp_le, hp_pr⟩ := Finset.mem_filter.mp hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp_pr, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hp_lt_q : p < q := by
      have hp_real : (p : ℝ) ≤ X :=
        (Nat.cast_le.mpr (Finset.mem_Iic.mp hp_le)).trans (Nat.floor_le hX.le)
      exact Nat.cast_lt.mp (lt_of_le_of_lt hp_real hXq)
    have hp_coprime : Nat.Coprime p q :=
      ((hq.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hp_pr.pos hp_lt_q)).symm
    have hp_unit : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hp_coprime
    rw [hS1_eq, ← hsum_s1.tsum_mul_left (nearOneResonatorCoeff X p)]
    set f : ℕ × ℕ → ℝ := fun a ↦
      nearOneResonatorCoeff X p *
        (nearOneResonatorCoeff X a.1 * nearOneResonatorCoeff X a.2 *
          (if IsUnit (a.2 : ZMod q) ∧ (a.1 : ZMod q) = (a.2 : ZMod q)
           then (q.totient : ℝ) else 0))
    set g : ℕ × ℕ → ℝ := fun b ↦
      nearOneResonatorCoeff X b.1 * nearOneResonatorCoeff X b.2 *
        (if IsUnit (b.2 : ZMod q) ∧ ((p * b.1 : ℕ) : ZMod q) = (b.2 : ZMod q)
         then (q.totient : ℝ) else 0)
    have hg_sum : Summable g :=
      summable_nearOneResonatorCoeff_prod_mul_ite q X _
    let ι : ℕ × ℕ → ℕ × ℕ := fun a ↦ (a.1, p * a.2)
    have hinj : Function.Injective ι := by
      intro a₁ a₂ hEq
      obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
      exact Prod.ext h1 (Nat.mul_left_cancel hp_pr.pos h2)
    have hmatch : ∀ a : ℕ × ℕ, f a = g (ι a) := by
      intro a
      dsimp only [f, g, ι]
      rw [nearOneResonatorCoeff_mul X p a.2]
      have hcond : (IsUnit (a.2 : ZMod q) ∧ (a.1 : ZMod q) = (a.2 : ZMod q)) ↔
          (IsUnit ((p * a.2 : ℕ) : ZMod q) ∧
            ((p * a.1 : ℕ) : ZMod q) = ((p * a.2 : ℕ) : ZMod q)) := by
        simp only [Nat.cast_mul, IsUnit.mul_iff, and_iff_right hp_unit]
        exact and_congr_right fun _ ↦
          ⟨fun h ↦ by rw [h], fun h ↦ hp_unit.mul_left_cancel h⟩
      by_cases hc : IsUnit (a.2 : ZMod q) ∧ (a.1 : ZMod q) = (a.2 : ZMod q)
      · have hc' := hcond.mp hc
        simp only [hc, hc']
        ring
      · have hc' : ¬ (IsUnit ((p * a.2 : ℕ) : ZMod q) ∧
            ((p * a.1 : ℕ) : ZMod q) = ((p * a.2 : ℕ) : ZMod q)) :=
          fun h ↦ hc (hcond.mpr h)
        simp only [hc, hc', ↓reduceIte, mul_zero]
    have hmatch_fn : f = fun a ↦ g (ι a) := funext hmatch
    rw [hmatch_fn]
    exact Summable.tsum_le_tsum_of_inj ι hinj
      (fun b _ ↦ mul_nonneg (mul_nonneg (nearOneResonatorCoeff_nonneg X b.1)
        (nearOneResonatorCoeff_nonneg X b.2)) (by split_ifs <;> simp [Nat.cast_nonneg]))
      (fun _ ↦ le_rfl) (hg_sum.comp_injective hinj) hg_sum
  calc (∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
          (Real.log p / (p : ℝ) ^ σ) * nearOneResonatorCoeff X p) *
        dirichletResonatorMoment1 q X
      = ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
          (Real.log p / (p : ℝ) ^ σ) * nearOneResonatorCoeff X p * dirichletResonatorMoment1 q X :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
          (Λ p / (p : ℝ) ^ σ) *
            ∑' q_pair : ℕ × ℕ,
              nearOneResonatorCoeff X q_pair.1 * nearOneResonatorCoeff X q_pair.2 *
                (if IsUnit (q_pair.2 : ZMod q) ∧ ((p * q_pair.1 : ℕ) : ZMod q) = (q_pair.2 : ZMod q)
                 then (q.totient : ℝ) else 0) :=
        Finset.sum_le_sum hprime_term_le
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
          (Λ n / (n : ℝ) ^ σ) *
            ∑' q_pair : ℕ × ℕ,
              nearOneResonatorCoeff X q_pair.1 * nearOneResonatorCoeff X q_pair.2 *
                (if IsUnit (q_pair.2 : ZMod q) ∧ ((n * q_pair.1 : ℕ) : ZMod q) = (q_pair.2 : ZMod q)
                 then (q.totient : ℝ) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hprimes_sub fun n _ _ ↦
          mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
            (Real.rpow_nonneg (Nat.cast_nonneg n) σ))
            (tsum_nonneg fun b ↦ mul_nonneg (mul_nonneg (nearOneResonatorCoeff_nonneg X b.1)
              (nearOneResonatorCoeff_nonneg X b.2)) (by split_ifs <;> simp [Nat.cast_nonneg]))

/-- **Subset averaging lower bound**: if `S_1^*(R, q) > 0`, there exists
`χ ∈ S` such that `Re(∑_{n ≤ Y} Λ(n) χ(n) n^{-σ}) ≥ S_2^*(R, q) / S_1^*(R, q)`. -/
theorem exists_mem_re_truncVonMangoldtTwistSum_ge_div {q : ℕ}
    {S : Finset (DirichletCharacter ℂ q)} {X Y σ : ℝ}
    (hS1 : 0 < dirichletResonatorSubsetMoment1 S X) :
    ∃ χ ∈ S,
      dirichletResonatorSubsetMoment2 S X Y σ / dirichletResonatorSubsetMoment1 S X ≤
        (truncVonMangoldtTwistSum χ Y σ 0).re := by
  by_contra hnot
  push Not at hnot
  set M : ℝ := dirichletResonatorSubsetMoment2 S X Y σ / dirichletResonatorSubsetMoment1 S X
  have hex_pos : ∃ χ₀ ∈ S, 0 < ‖nearOneResonatorDirichlet X χ₀‖ ^ 2 := by
    by_contra hall0
    push Not at hall0
    have hzero : dirichletResonatorSubsetMoment1 S X = 0 :=
      Finset.sum_eq_zero fun χ hχ ↦ le_antisymm (hall0 χ hχ) (sq_nonneg _)
    linarith
  obtain ⟨χ₀, hχ₀S, hχ₀_pos⟩ := hex_pos
  have hstrict :
      dirichletResonatorSubsetMoment2 S X Y σ < M * dirichletResonatorSubsetMoment1 S X := by
    unfold dirichletResonatorSubsetMoment2 dirichletResonatorSubsetMoment1
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum
      (fun χ hχ ↦ mul_le_mul_of_nonneg_right (hnot χ hχ).le (sq_nonneg _))
      ⟨χ₀, hχ₀S, mul_lt_mul_of_pos_right (hnot χ₀ hχ₀S) hχ₀_pos⟩
  have hMeq : M * dirichletResonatorSubsetMoment1 S X =
      dirichletResonatorSubsetMoment2 S X Y σ := div_mul_cancel₀ _ hS1.ne'
  linarith

end Papers.arxiv_2404_17250
