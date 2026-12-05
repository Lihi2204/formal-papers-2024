module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alex Kalbach, Ted Chinburg,
"LLL Algorithm for Lattice Basis Reduction", arXiv:2410.22196 (v1),
https://arxiv.org/abs/2410.22196v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2410_22196.LLLAlgorithm
public import Papers.arxiv_2410_22196.RatExecution
public import Papers.arxiv_2410_22196.SizeBitBounds

import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Rational Bit-Size Bounds, Trace Norm Invariants, and Gram–Schmidt Integrality

Binary bit-size arithmetic on `ℚ` via denominator clearing, uniform Gram–Schmidt and basis norm
invariants along `Papers.arxiv_2410_22196.lllTrace`, `O(k²)` bit-size bounds on intermediate
rational basis entries along `Papers.arxiv_2410_22196.lllRatTrace`, adjugate/Cramer Gram–Schmidt
integrality via prefix Gram determinants `gramDetPrefix`, and prefix accumulator helpers for Section
4 of Alex Kalbach and Ted Chinburg, *LLL Algorithm for Lattice Basis Reduction*
(`arXiv:2410.22196v1`).

## Main declarations

- **Rational binary bit-size and denominator clearing**:
  `Papers.arxiv_2410_22196.ratBitSize`,
  `Papers.arxiv_2410_22196.den_le_and_natAbs_num_le_of_mul_eq_intCast`,
  `Papers.arxiv_2410_22196.ratBitSize_le_of_mul_int_and_real_bound`,
  `Papers.arxiv_2410_22196.ratBitSize_mul_le`, `Papers.arxiv_2410_22196.ratBitSize_add_le`,
  `Papers.arxiv_2410_22196.ratBitSize_sub_le`,
  `Papers.arxiv_2410_22196.ratBitSize_nearestIntRat_le`.
- **Trace norm invariants and `O(k²)` intermediate basis bit bounds**:
  `Papers.arxiv_2410_22196.norm_sq_eq_gsoVec_add_sum_gsoMu_sq`,
  `Papers.arxiv_2410_22196.gsoVec_lllTrace_norm_sq_le_sup`,
  `Papers.arxiv_2410_22196.norm_lllTrace_sq_le`,
  `Papers.arxiv_2410_22196.natBitLen_den_lllRatTrace_basis_le`,
  `Papers.arxiv_2410_22196.natBitLen_num_lllRatTrace_basis_le`,
  `Papers.arxiv_2410_22196.ratBitSize_lllRatTrace_basis_le`.
- **Adjugate Gram–Schmidt integrality and partial accumulators**:
  `Papers.arxiv_2410_22196.gramDetPrefix`, `Papers.arxiv_2410_22196.gramDetPrefix_pos`,
  `Papers.arxiv_2410_22196.gramDetPrefix_cast_real`,
  `Papers.arxiv_2410_22196.gramDetPrefix_smul_gsoVec_int`,
  `Papers.arxiv_2410_22196.gramDetPrefix_succ_mul_projectionCoeff_int`,
  `Papers.arxiv_2410_22196.gramDetPrefix_succ_mul_gsoMu_int`,
  `Papers.arxiv_2410_22196.abs_gsoMu_lllReduceFrom_add_one_le`,
  `Papers.arxiv_2410_22196.ratDotPartial`, `Papers.arxiv_2410_22196.lllRatGsoPartial`.

## Source correspondence

Corresponds to Section 4 (`main.tex:598-606, 610-636`) of `main.tex`
(`arXiv:2410.22196v1`): `natBitLen_den_lllRatTrace_basis_le`, `natBitLen_num_lllRatTrace_basis_le`,
`ratBitSize_lllRatTrace_basis_le`, `gramDetPrefix_smul_gsoVec_int`,
`gramDetPrefix_succ_mul_gsoMu_int`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_22196

open ZLattice
open scoped Matrix

section RatBitSize

/-- Total binary bit-size `natBitLen q.num.natAbs + natBitLen q.den` of `q : ℚ`. -/
def ratBitSize (q : ℚ) : ℕ := natBitLen q.num.natAbs + natBitLen q.den

theorem ratBitSize_def (q : ℚ) : ratBitSize q = natBitLen q.num.natAbs + natBitLen q.den := rfl

@[simp] theorem ratBitSize_zero : ratBitSize 0 = 1 := by
  rw [ratBitSize_def, Rat.num_zero, Int.natAbs_zero, natBitLen_zero, zero_add, Rat.den_zero,
    natBitLen_def]; decide

private lemma rat_den_cast_mul_self (x : ℚ) : ((x.den : ℚ) * x) = (x.num : ℚ) := by
  nth_rw 2 [← Rat.num_div_den x]; exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr x.den_nz)

/-- Clearing-denominator lemma: `(N : ℚ) * q = (z : ℚ)` (`0 < N`) gives
`q.den ∣ N`, `q.den ≤ N`, and `q.num.natAbs ≤ z.natAbs`. -/
theorem den_le_and_natAbs_num_le_of_mul_eq_intCast {q : ℚ} {N : ℕ} (hN : 0 < N) {z : ℤ}
    (hmul : (N : ℚ) * q = (z : ℚ)) : q.den ∣ N ∧ q.den ≤ N ∧ q.num.natAbs ≤ z.natAbs := by
  have hq : (N : ℚ) * (q.num : ℚ) = (z : ℚ) * (q.den : ℚ) := by
    calc (N : ℚ) * (q.num : ℚ) = ((N : ℚ) * q) * (q.den : ℚ) := by
          rw [← rat_den_cast_mul_self q]; ring
      _ = (z : ℚ) * (q.den : ℚ) := congrArg (· * (q.den : ℚ)) hmul
  have hnat : N * q.num.natAbs = z.natAbs * q.den := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using
      congrArg Int.natAbs (by exact_mod_cast hq : (N : ℤ) * q.num = z * (q.den : ℤ))
  obtain ⟨m, hm_eq⟩ := q.reduced.symm.dvd_of_dvd_mul_right ⟨z.natAbs, by rw [hnat, mul_comm]⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hm_eq; omega
  have hnum_eq : m * q.num.natAbs = z.natAbs := Nat.eq_of_mul_eq_mul_right q.pos <| by
    calc (m * q.num.natAbs) * q.den = (q.den * m) * q.num.natAbs := by ring
      _ = z.natAbs * q.den := by rw [← hm_eq, hnat]
  exact ⟨⟨m, hm_eq⟩, Nat.le_of_dvd hN ⟨m, hm_eq⟩, hnum_eq ▸ Nat.le_mul_of_pos_left _ hm_pos⟩

/-- Real-valued denominator-clearing bit-size bound from `0 < N < 2^bN` and `N * |q| < 2^bz`. -/
theorem ratBitSize_le_of_mul_int_and_real_bound {q : ℚ} {N bN bz : ℕ} (hN : 0 < N)
    (hbN : N < 2 ^ bN) (hint : ∃ z : ℤ, (N : ℝ) * (q : ℝ) = (z : ℝ))
    (hbz : (N : ℝ) * |(q : ℝ)| < (2 : ℝ) ^ bz) :
    natBitLen q.den ≤ bN ∧ natBitLen q.num.natAbs ≤ bz ∧ ratBitSize q ≤ bz + bN := by
  obtain ⟨z, hz⟩ := hint
  obtain ⟨_, hden, hnum⟩ := den_le_and_natAbs_num_le_of_mul_eq_intCast hN
    (Rat.cast_injective (α := ℝ) (by simpa using hz) : (N : ℚ) * q = (z : ℚ))
  have hz_abs : ((z.natAbs : ℕ) : ℝ) < ((2 ^ bz : ℕ) : ℝ) := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, ← hz, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg N)]; simpa only [Nat.cast_pow, Nat.cast_ofNat] using hbz
  have h1 := (natBitLen_le_iff_lt_two_pow q.den bN).mpr (hden.trans_lt hbN)
  have h2 :=
    (natBitLen_le_iff_lt_two_pow q.num.natAbs bz).mpr (hnum.trans_lt (Nat.cast_lt.mp hz_abs))
  exact ⟨h1, h2, by rw [ratBitSize_def]; omega⟩

/-- Coordinate bit-size bound from clearing `q` into coordinate `r` of a vector `v` with
`‖v‖ < 2^bz`. -/
theorem ratBitSize_le_of_mul_coord_and_norm_lt {k D bD bz : ℕ} {q : ℚ}
    {v : EuclideanSpace ℝ (Fin k)} (hD : 0 < D) (hbD : D < 2 ^ bD)
    (hint : ∃ z : ℤ, (D : ℝ) * (q : ℝ) = (z : ℝ)) (r : Fin k) (heq : (D : ℝ) * (q : ℝ) = v r)
    (hv : ‖v‖ < (2 : ℝ) ^ bz) :
    natBitLen q.den ≤ bD ∧ natBitLen q.num.natAbs ≤ bz ∧ ratBitSize q ≤ bz + bD :=
  ratBitSize_le_of_mul_int_and_real_bound hD hbD hint <| by
    calc (D : ℝ) * |(q : ℝ)| = |(D : ℝ) * (q : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
      _ = ‖v.ofLp r‖ := by rw [heq]; rfl
      _ ≤ ‖v‖ := PiLp.norm_apply_le v r
      _ < (2 : ℝ) ^ bz := hv

@[simp] theorem ratBitSize_neg (q : ℚ) : ratBitSize (-q) = ratBitSize q := by
  rw [ratBitSize_def, ratBitSize_def, Rat.num_neg_eq_neg_num, Int.natAbs_neg, Rat.den_neg_eq_den]

/-- Multiplying two rationals satisfies `ratBitSize (x * y) ≤ ratBitSize x + ratBitSize y`. -/
theorem ratBitSize_mul_le (x y : ℚ) : ratBitSize (x * y) ≤ ratBitSize x + ratBitSize y := by
  obtain ⟨_, hden, hnum⟩ := den_le_and_natAbs_num_le_of_mul_eq_intCast (Nat.mul_pos x.pos y.pos)
    (by push_cast; rw [mul_mul_mul_comm, rat_den_cast_mul_self x, rat_den_cast_mul_self y] :
      ((x.den * y.den : ℕ) : ℚ) * (x * y) = ((x.num * y.num : ℤ) : ℚ))
  have hdb := (natBitLen_le_iff_lt_two_pow _ _).mpr
    (hden.trans_lt ((natBitLen_le_iff_lt_two_pow _ _).mp (natBitLen_mul_le x.den y.den)))
  have hnb := (natBitLen_le_iff_lt_two_pow _ _).mpr (Nat.lt_of_le_of_lt (Int.natAbs_mul _ _ ▸ hnum)
    ((natBitLen_le_iff_lt_two_pow _ _).mp (natBitLen_mul_le x.num.natAbs y.num.natAbs)))
  rw [ratBitSize_def, ratBitSize_def, ratBitSize_def]; omega

/-- Adding two rationals satisfies `ratBitSize (x + y) ≤ 2 * (ratBitSize x + ratBitSize y) + 1`. -/
theorem ratBitSize_add_le (x y : ℚ) :
    ratBitSize (x + y) ≤ 2 * (ratBitSize x + ratBitSize y) + 1 := by
  let z : ℤ := x.num * (y.den : ℤ) + y.num * (x.den : ℤ)
  have hmul : ((x.den * y.den : ℕ) : ℚ) * (x + y) = (z : ℚ) := by
    dsimp only [z]; push_cast
    rw [mul_add, mul_assoc (x.den : ℚ), mul_comm (y.den : ℚ) x, ← mul_assoc (x.den : ℚ),
      rat_den_cast_mul_self x, mul_assoc (x.den : ℚ), rat_den_cast_mul_self y, mul_comm (x.den : ℚ)]
  obtain ⟨_, hden, hnum⟩ :=
    den_le_and_natAbs_num_le_of_mul_eq_intCast (Nat.mul_pos x.pos y.pos) hmul
  have hdb := (natBitLen_le_iff_lt_two_pow _ _).mpr
    (hden.trans_lt ((natBitLen_le_iff_lt_two_pow _ _).mp (natBitLen_mul_le x.den y.den)))
  have hz_le : z.natAbs ≤ x.num.natAbs * y.den + y.num.natAbs * x.den := by
    simpa only [z, Int.natAbs_mul, Int.natAbs_natCast] using
      Int.natAbs_add_le (x.num * (y.den : ℤ)) (y.num * (x.den : ℤ))
  have hml : ∀ a b : ℚ, a.num.natAbs * b.den < 2 ^ (ratBitSize a + ratBitSize b) := fun a b ↦
    (mul_lt_two_pow ((natBitLen_le_iff_lt_two_pow _ _).mp le_rfl)
      ((natBitLen_le_iff_lt_two_pow _ _).mp le_rfl)).trans_le
      (Nat.pow_le_pow_right (by decide) (by rw [ratBitSize_def, ratBitSize_def]; omega))
  have hnb := (natBitLen_le_iff_lt_two_pow (x + y).num.natAbs (ratBitSize x + ratBitSize y + 1)).mpr
    ((hnum.trans hz_le).trans_lt (add_lt_two_pow_succ (hml x y)
      (by rw [add_comm (ratBitSize x)]; exact hml y x)))
  rw [ratBitSize_def, ratBitSize_def, ratBitSize_def] at *; omega

/-- Subtracting two rationals satisfies
`ratBitSize (x - y) ≤ 2 * (ratBitSize x + ratBitSize y) + 1`. -/
theorem ratBitSize_sub_le (x y : ℚ) :
    ratBitSize (x - y) ≤ 2 * (ratBitSize x + ratBitSize y) + 1 := by
  simpa only [sub_eq_add_neg, ratBitSize_neg] using ratBitSize_add_le x (-y)

/-- Rounding a rational `q` via `nearestIntRat` never increases `ratBitSize`. -/
theorem ratBitSize_nearestIntRat_le (q : ℚ) : ratBitSize (nearestIntRat q : ℚ) ≤ ratBitSize q := by
  have hlt_real : (((nearestIntRat q).natAbs : ℕ) : ℝ) < ((q.num.natAbs + 1 : ℕ) : ℝ) := by
    have hnear := abs_nearestInt_le (q : ℝ); rw [nearestInt_ratCast] at hnear
    have hq_le : |(q : ℝ)| ≤ (q.num.natAbs : ℝ) := by
      rw [show (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) by
        simpa [Rat.cast_div] using congrArg ((↑) : ℚ → ℝ) (Rat.num_div_den q).symm, abs_div,
        show |(q.num : ℝ)| = (q.num.natAbs : ℝ) by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
      exact div_le_self (Nat.cast_nonneg _)
        (by rw [abs_of_pos (by exact_mod_cast q.pos)]; exact_mod_cast q.pos)
    rw [show (((nearestIntRat q).natAbs : ℕ) : ℝ) = |((nearestIntRat q : ℤ) : ℝ)| by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]; push_cast; linarith
  have hbit_num : natBitLen (nearestIntRat q).natAbs ≤ natBitLen q.num.natAbs :=
    (natBitLen_le_iff_lt_two_pow _ _).mpr ((Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt_real)).trans_lt
      ((natBitLen_le_iff_lt_two_pow _ _).mp le_rfl))
  have hbit_den : 1 ≤ natBitLen q.den := by
    rw [natBitLen_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 q.den_nz)]; omega
  have hbit_one : natBitLen 1 = 1 := by rw [natBitLen_def]; decide
  rw [ratBitSize_def, ratBitSize_def, Rat.num_intCast, Rat.den_intCast, hbit_one]; omega

end RatBitSize

section TraceNormBounds

private lemma norm_sum_sq_of_orthogonal {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : Finset (Fin d)) (v : Fin d → E)
    (horth : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → inner ℝ (v a) (v b) = 0) :
    ‖∑ s ∈ S, v s‖ ^ 2 = ∑ s ∈ S, ‖v s‖ ^ 2 := by
  classical induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hinner0 : inner ℝ (v a) (∑ s ∈ S, v s) = 0 := by
      rw [inner_sum]; exact Finset.sum_eq_zero fun s hs ↦
        horth a (Finset.mem_insert_self a S) s (Finset.mem_insert_of_mem hs) fun h ↦ ha (h ▸ hs)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real,
      ih (fun x hx y hy ↦ horth x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)),
      hinner0, mul_zero, add_zero]

/-- Pythagorean Gram–Schmidt expansion:
`‖B i‖² = ‖gsoVec B i‖² + ∑_{s < i} gsoMu B i s ^ 2 * ‖gsoVec B s‖²`. -/
theorem norm_sq_eq_gsoVec_add_sum_gsoMu_sq {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (B : Fin d → E) (i : Fin d) :
    ‖B i‖ ^ 2 = ‖gsoVec B i‖ ^ 2 + ∑ s ∈ Finset.Iio i, gsoMu B i s ^ 2 * ‖gsoVec B s‖ ^ 2 := by
  let v : Fin d → E := fun s ↦ if s = i then gsoVec B i else gsoMu B i s • gsoVec B s
  have hsum : B i = ∑ s ∈ insert i (Finset.Iio i), v s := by
    rw [Finset.sum_insert (by simp)]; simp only [v, ↓reduceIte]; rw [eq_gsoVec_add_sum B i]
    exact congrArg (gsoVec B i + ·)
      (Finset.sum_congr rfl fun s hs ↦ by simp [(Finset.mem_Iio.mp hs).ne])
  have horth : ∀ a ∈ insert i (Finset.Iio i), ∀ b ∈ insert i (Finset.Iio i),
      a ≠ b → inner ℝ (v a) (v b) = 0 := by
    intro a _ b _ hab; dsimp only [v]
    by_cases hai : a = i <;> by_cases hbi : b = i <;> simp only [hai, hbi, ↓reduceIte]
    · exact absurd (hai.trans hbi.symm) hab
    · rw [inner_smul_right, gsoVec_orthogonal B (hai ▸ hab), mul_zero]
    · rw [inner_smul_left, RCLike.conj_to_real, gsoVec_orthogonal B (hbi ▸ hab), mul_zero]
    · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, gsoVec_orthogonal B hab,
        mul_zero, mul_zero]
  rw [hsum, norm_sum_sq_of_orthogonal _ v horth, Finset.sum_insert (by simp)]
  simp only [v, ↓reduceIte]; congr 1
  exact Finset.sum_congr rfl fun s hs ↦ by
    simp only [(Finset.mem_Iio.mp hs).ne, ↓reduceIte, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Uniform Gram–Schmidt norm invariant along `lllTrace` (`δ ≤ 1`, `0 < n`). -/
theorem gsoVec_lllTrace_norm_sq_le_sup {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {δ : ℝ} (hδ : δ ≤ 1) (hn : 0 < n) {M₀ : Fin n → E}
    (hM₀ : LinearIndependent ℝ M₀) (t : ℕ) (r : Fin n) :
    ‖gsoVec (lllTrace δ M₀ t).basis r‖ ^ 2 ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun s ↦ ‖M₀ s‖ ^ 2 := by
  induction t generalizing r with
  | zero =>
    rw [lllTrace_zero, lllInitState_basis]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_gsoVec_le_norm M₀ r) 2).trans
      (Finset.le_sup' (fun s : Fin n ↦ ‖M₀ s‖ ^ 2) (Finset.mem_univ r))
  | succ t ih =>
    rw [lllTrace_succ]; set st := lllTrace δ M₀ t; have h1 := one_le_lllTrace_idx δ M₀ t
    by_cases hlt : st.idx < n
    · let i : Fin n := ⟨st.idx, hlt⟩; let B' := lllReduceStep st.basis i
      by_cases hswap : lllDidSwap δ st
      · obtain ⟨h1', _, hnot_ord⟩ := (lllDidSwap_iff δ st).mp hswap
        let iprev : Fin n := ⟨st.idx - 1, Nat.lt_of_le_of_lt (Nat.sub_le st.idx 1) hlt⟩
        have hiprev_lt : iprev.1 + 1 < n := by dsimp [iprev]; omega
        have hi_eq : (⟨iprev.1 + 1, hiprev_lt⟩ : Fin n) = i := Fin.ext (by dsimp [iprev, i]; omega)
        have hB'_li := (linearIndependent_lllReduceStep_iff i).mpr
          ((linearIndependent_lllTrace_iff δ t).mpr hM₀)
        have hfail : ‖gsoVec B' ⟨iprev.1 + 1, hiprev_lt⟩‖ ^ 2 <
            (δ - gsoMu B' ⟨iprev.1 + 1, hiprev_lt⟩ iprev ^ 2) * ‖gsoVec B' iprev‖ ^ 2 := by
          rw [hi_eq]; exact not_le.mp ((lllOrderingCond_iff δ B' i h1').not.mp hnot_ord)
        rw [lllStep_of_didSwap hswap]
        have hstep := gsoVec_swap_norm_sq_le_max hB'_li hδ hiprev_lt hfail r; rw [hi_eq] at hstep
        exact hstep.trans (max_le (by rw [gsoVec_lllReduceStep]; exact ih r)
          (by rw [gsoVec_lllReduceStep]; exact ih iprev))
      · have hord : lllOrderingCond δ B' i h1 := by
          by_contra hnot; exact hswap ((lllDidSwap_iff δ st).mpr ⟨h1, hlt, hnot⟩)
        rw [lllStep_of_ordering h1 hlt hord, gsoVec_lllReduceStep]; exact ih r
    · rw [lllStep_of_not_lt (not_lt.mp hlt)]; exact ih r

private lemma finset_Iio_card_succ_le {n : ℕ} (q : Fin n) : (Finset.Iio q).card + 1 ≤ n := by
  have hc := Finset.card_le_card fun s (hs : s ∈ Finset.Iio q) ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_Iio.mp hs).ne, Finset.mem_univ s⟩
  have he := Finset.card_erase_add_one (Finset.mem_univ q); rw [Finset.card_fin] at he; omega

/-- Start-of-iteration basis vector norm invariant along `lllTrace` (`δ ≤ 1`, `0 < n`). -/
theorem norm_lllTrace_sq_le {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {δ : ℝ} (hδ : δ ≤ 1) (hn : 0 < n) {M₀ : Fin n → E} (hM₀ : LinearIndependent ℝ M₀)
    (t : ℕ) (r : Fin n) :
    ‖(lllTrace δ M₀ t).basis r‖ ^ 2 ≤
      (n : ℝ) * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun s ↦ ‖M₀ s‖ ^ 2 := by
  let Bsq : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun s ↦ ‖M₀ s‖ ^ 2
  have hBsq_nn : 0 ≤ Bsq :=
    (sq_nonneg ‖M₀ ⟨0, hn⟩‖).trans (Finset.le_sup' (fun s : Fin n ↦ ‖M₀ s‖ ^ 2) (Finset.mem_univ _))
  induction t generalizing r with
  | zero =>
    rw [lllTrace_zero, lllInitState_basis]
    exact (Finset.le_sup' (fun s : Fin n ↦ ‖M₀ s‖ ^ 2) (Finset.mem_univ r)).trans
      (le_mul_of_one_le_left hBsq_nn (by exact_mod_cast hn))
  | succ t ih =>
    rw [lllTrace_succ]; set st := lllTrace δ M₀ t; have h1 := one_le_lllTrace_idx δ M₀ t
    have hred_le : ∀ (i q : Fin n), ‖lllReduceStep st.basis i q‖ ^ 2 ≤ (n : ℝ) * Bsq := fun i q ↦ by
      by_cases hqi : q = i
      · subst hqi; set B' := lllReduceStep st.basis q; rw [norm_sq_eq_gsoVec_add_sum_gsoMu_sq B' q]
        have hgso : ∀ s : Fin n, ‖gsoVec B' s‖ ^ 2 ≤ Bsq := fun s ↦ by
          rw [gsoVec_lllReduceStep]; exact gsoVec_lllTrace_norm_sq_le_sup hδ hn hM₀ t s
        have hsum_le : ∑ s ∈ Finset.Iio q, gsoMu B' q s ^ 2 * ‖gsoVec B' s‖ ^ 2 ≤
            ((Finset.Iio q).card : ℝ) * Bsq :=
          (Finset.sum_le_sum fun s hs ↦ by
            have hmu_sq : gsoMu B' q s ^ 2 ≤ 1 := by
              rw [← sq_abs]
              exact (pow_le_pow_left₀ (abs_nonneg _)
                (abs_gsoMu_lllReduceStep_le_half st.basis q s (Finset.mem_Iio.mp hs)) 2).trans
                (by norm_num)
            simpa only [one_mul] using mul_le_mul hmu_sq (hgso s) (sq_nonneg _) zero_le_one).trans
            (by rw [Finset.sum_const, nsmul_eq_mul])
        calc ‖gsoVec B' q‖ ^ 2 + ∑ s ∈ Finset.Iio q, gsoMu B' q s ^ 2 * ‖gsoVec B' s‖ ^ 2
            ≤ Bsq + ((Finset.Iio q).card : ℝ) * Bsq := add_le_add (hgso q) hsum_le
          _ = (((Finset.Iio q).card + 1 : ℕ) : ℝ) * Bsq := by push_cast; ring
          _ ≤ (n : ℝ) * Bsq :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast finset_Iio_card_succ_le q) hBsq_nn
      · rw [lllReduceStep_apply_ne hqi]; exact ih q
    by_cases hlt : st.idx < n
    · by_cases hswap : lllDidSwap δ st
      · rw [lllStep_of_didSwap hswap]; exact hred_le ⟨st.idx, hswap.idx_lt⟩ _
      · have hord : lllOrderingCond δ (lllReduceStep st.basis ⟨st.idx, hlt⟩) ⟨st.idx, hlt⟩ h1 := by
          by_contra hnot; exact hswap ((lllDidSwap_iff δ st).mpr ⟨h1, hlt, hnot⟩)
        rw [lllStep_of_ordering h1 hlt hord]; exact hred_le ⟨st.idx, hlt⟩ r
    · rw [lllStep_of_not_lt (not_lt.mp hlt)]; exact ih r

/-- Scaling a family of vectors by a nonzero real scalar preserves `ℝ`-linear independence. -/
theorem linearIndependent_smul_iff {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : c ≠ 0) (B : Fin n → E) :
    LinearIndependent ℝ (c • B) ↔ LinearIndependent ℝ B := by
  simp only [Fintype.linearIndependent_iff]; refine ⟨fun h a ha ↦ h a ?_, fun h a ha ↦ h a ?_⟩
  · simp only [Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum, ha, smul_zero]
  · have hsum : c • ∑ s : Fin n, a s • B s = 0 := by
      rw [Finset.smul_sum]; simpa only [Pi.smul_apply, smul_comm c] using ha
    exact (smul_eq_zero.mp hsum).resolve_left hc

/-- For rational `(δ : ℝ) ≤ 1`, `0 < n`, `1 ≤ k`, and a `c`-bit rational table
`Q₀ : Fin n → Fin k → ℚ` with `ℝ`-linearly independent `ratBasisToReal Q₀`, every vector in
`(lllTrace (δ : ℝ) ((ratBasisDenomLCM Q₀ : ℝ) • ratBasisToReal Q₀) t).basis` has squared norm
strictly below `(2 : ℝ) ^ (2 * (c * n * k + c + k))`. -/
theorem norm_lllTrace_ratBasisDenomLCM_smul_sq_lt {n k c : ℕ} {δ : ℚ} (hδ : (δ : ℝ) ≤ 1)
    (hn : 0 < n) (hk : 1 ≤ k) {Q₀ : Fin n → Fin k → ℚ} (hQ₀ : IsBitBoundedRat c Q₀)
    (hli : LinearIndependent ℝ (ratBasisToReal Q₀)) (t : ℕ) (q : Fin n) :
    ‖(lllTrace (δ : ℝ) ((ratBasisDenomLCM Q₀ : ℝ) • ratBasisToReal Q₀) t).basis q‖ ^ 2 <
      (2 : ℝ) ^ (2 * (c * n * k + c + k)) := by
  have hN_ne : (ratBasisDenomLCM Q₀ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ratBasisDenomLCM_pos Q₀).ne'
  have hB₀_int := isBitBoundedInt_ratBasisDenomLCM_smul_of_eq hQ₀ (ratBasisToReal_apply Q₀)
  have hB₀_li : LinearIndependent ℝ ((ratBasisDenomLCM Q₀ : ℝ) • ratBasisToReal Q₀) :=
    (linearIndependent_smul_iff hN_ne _).mpr hli
  have hn_lt : (n : ℝ) ≤ (2 : ℝ) ^ k :=
    by exact_mod_cast (rank_le_dim_of_linearIndependent hli).trans (Nat.lt_two_pow_self (n := k)).le
  have hsup_lt : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      (fun s ↦ ‖((ratBasisDenomLCM Q₀ : ℝ) • ratBasisToReal Q₀) s‖ ^ 2) <
      (2 : ℝ) ^ (2 * (c * n * k + c) + k - 1) :=
    (Finset.sup'_lt_iff _).mpr fun s _ ↦ norm_sq_lt_two_pow_of_isBitBoundedInt hB₀_int hk s
  calc ‖(lllTrace (δ : ℝ) ((ratBasisDenomLCM Q₀ : ℝ) • ratBasisToReal Q₀) t).basis q‖ ^ 2
      < (n : ℝ) * (2 : ℝ) ^ (2 * (c * n * k + c) + k - 1) :=
        (norm_lllTrace_sq_le hδ hn hB₀_li t q).trans_lt
          (mul_lt_mul_of_pos_left hsup_lt (by exact_mod_cast hn))
    _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (2 * (c * n * k + c) + k - 1) :=
        mul_le_mul_of_nonneg_right hn_lt (by positivity)
    _ ≤ (2 : ℝ) ^ (2 * (c * n * k + c + k)) := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)

private lemma lllRatTrace_entry_bit_bounds {n k c : ℕ} {δ : ℚ} (hδ : (δ : ℝ) ≤ 1) (hk : 1 ≤ k)
    {Q₀ : Fin n → Fin k → ℚ} (hQ₀ : IsBitBoundedRat c Q₀)
    (hli : LinearIndependent ℝ (ratBasisToReal Q₀)) (t : ℕ) (j : Fin n) (r : Fin k) :
    natBitLen ((lllRatTrace δ Q₀ t).basis j r).den ≤ c * n * k ∧
      natBitLen ((lllRatTrace δ Q₀ t).basis j r).num.natAbs ≤ c * n * k + c + k ∧
      ratBitSize ((lllRatTrace δ Q₀ t).basis j r) ≤ 2 * c * n * k + c + k := by
  have hn : 0 < n := Fin.pos j
  let N := ratBasisDenomLCM Q₀; let M₀ := ratBasisToReal Q₀; let q := (lllRatTrace δ Q₀ t).basis j r
  have hN_pos := ratBasisDenomLCM_pos Q₀
  have hN_lt := ratBasisDenomLCM_lt_two_pow_of_isBitBoundedRat hQ₀ hn hk
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hq_eq : (lllTrace (δ : ℝ) M₀ t).basis j r = (q : ℝ) := by
    rw [lllTrace_ratBasisToReal, ratBasisToReal_apply]
  have hw_mem : (lllTrace (δ : ℝ) M₀ t).basis j ∈ latticeOf M₀ := by
    rw [← latticeOf_lllTrace (δ : ℝ) M₀ t]; exact basis_mem_latticeOf _ j
  obtain ⟨z, hz_div⟩ :=
    exists_int_div_ratBasisDenomLCM_of_mem_latticeOf Q₀ (ratBasisToReal_apply Q₀) hw_mem r
  have hnorm_lt : ‖(lllTrace (δ : ℝ) ((N : ℝ) • M₀) t).basis j‖ < (2 : ℝ) ^ (c * n * k + c + k) :=
    (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      rw [← pow_mul, mul_comm _ 2]
      exact norm_lllTrace_ratBasisDenomLCM_smul_sq_lt hδ hn hk hQ₀ hli t j
  obtain ⟨h1, h2, h3⟩ := ratBitSize_le_of_mul_coord_and_norm_lt hN_pos hN_lt
    ⟨z, by rw [← hq_eq, hz_div, mul_div_cancel₀ _ hN_ne]⟩ r
    (by rw [lllTrace_basis_smul hN_ne, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, hq_eq]) hnorm_lt
  exact ⟨h1, h2, h3.trans_eq (by ring)⟩

/-- For rational `(δ : ℝ) ≤ 1`, `1 ≤ k`, and a `c`-bit rational table `Q₀ : Fin n → Fin k → ℚ`
with `ℝ`-linearly independent `ratBasisToReal Q₀`, every denominator along `lllRatTrace δ Q₀ t`
has binary bit-length at most `c * n * k`. -/
theorem natBitLen_den_lllRatTrace_basis_le {n k c : ℕ} {δ : ℚ} (hδ : (δ : ℝ) ≤ 1) (hk : 1 ≤ k)
    {Q₀ : Fin n → Fin k → ℚ} (hQ₀ : IsBitBoundedRat c Q₀)
    (hli : LinearIndependent ℝ (ratBasisToReal Q₀)) (t : ℕ) (j : Fin n) (r : Fin k) :
    natBitLen ((lllRatTrace δ Q₀ t).basis j r).den ≤ c * n * k :=
  (lllRatTrace_entry_bit_bounds hδ hk hQ₀ hli t j r).1

/-- For rational `(δ : ℝ) ≤ 1`, `1 ≤ k`, and a `c`-bit rational table `Q₀ : Fin n → Fin k → ℚ`
with `ℝ`-linearly independent `ratBasisToReal Q₀`, every numerator along `lllRatTrace δ Q₀ t`
has binary bit-length at most `c * n * k + c + k`. -/
theorem natBitLen_num_lllRatTrace_basis_le {n k c : ℕ} {δ : ℚ} (hδ : (δ : ℝ) ≤ 1) (hk : 1 ≤ k)
    {Q₀ : Fin n → Fin k → ℚ} (hQ₀ : IsBitBoundedRat c Q₀)
    (hli : LinearIndependent ℝ (ratBasisToReal Q₀)) (t : ℕ) (j : Fin n) (r : Fin k) :
    natBitLen ((lllRatTrace δ Q₀ t).basis j r).num.natAbs ≤ c * n * k + c + k :=
  (lllRatTrace_entry_bit_bounds hδ hk hQ₀ hli t j r).2.1

/-- For rational `(δ : ℝ) ≤ 1`, `1 ≤ k`, and a `c`-bit rational table `Q₀ : Fin n → Fin k → ℚ`
with `ℝ`-linearly independent `ratBasisToReal Q₀`, every entry along `lllRatTrace δ Q₀ t` has
total rational bit-size at most `(3 * c + 4) * k ^ 2`. -/
theorem ratBitSize_lllRatTrace_basis_le {n k c : ℕ} {δ : ℚ} (hδ : (δ : ℝ) ≤ 1) (hk : 1 ≤ k)
    {Q₀ : Fin n → Fin k → ℚ} (hQ₀ : IsBitBoundedRat c Q₀)
    (hli : LinearIndependent ℝ (ratBasisToReal Q₀)) (t : ℕ) (j : Fin n) (r : Fin k) :
    ratBitSize ((lllRatTrace δ Q₀ t).basis j r) ≤ (3 * c + 4) * k ^ 2 := by
  have hnk := rank_le_dim_of_linearIndependent hli
  have htot := (lllRatTrace_entry_bit_bounds hδ hk hQ₀ hli t j r).2.2
  have hnk_sq : n * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k hnk
  have hk_sq : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left k hk
  have h1_sq : 1 ≤ k ^ 2 := by nlinarith
  nlinarith

end TraceNormBounds

section GramIntegrality

/-- Natural-number prefix Gram determinant `det(A_mᵀ A_m).toNat` for `m ≤ n`. -/
def gramDetPrefix {n k : ℕ} (A : Matrix (Fin k) (Fin n) ℤ) (m : ℕ) (hm : m ≤ n) : ℕ :=
  (A.gramPrefix m hm).det.toNat

theorem gramDetPrefix_def {n k : ℕ} (A : Matrix (Fin k) (Fin n) ℤ) (m : ℕ) (hm : m ≤ n) :
    gramDetPrefix A m hm = (A.gramPrefix m hm).det.toNat := rfl

@[simp] theorem gramDetPrefix_zero {n k : ℕ} (A : Matrix (Fin k) (Fin n) ℤ) (h0 : 0 ≤ n) :
    gramDetPrefix A 0 h0 = 1 := by rw [gramDetPrefix_def, Matrix.det_fin_zero]; rfl

private lemma gramPrefix_det_pos {n k : ℕ} {A : Matrix (Fin k) (Fin n) ℤ}
    (hA : LinearIndependent ℝ A.colVec) (m : ℕ) (hm : m ≤ n) :
    (0 : ℝ) < ((A.gramPrefix m hm).det : ℝ) := by
  rw [A.det_gramPrefix_eq_prod_gsoVec_norm_sq m hm]
  exact Finset.prod_pos fun _ _ ↦ gsoVec_norm_sq_pos hA _

/-- Positivity `0 < gramDetPrefix A m hm` when `A` has linearly independent columns. -/
theorem gramDetPrefix_pos {n k : ℕ} {A : Matrix (Fin k) (Fin n) ℤ}
    (hA : LinearIndependent ℝ A.colVec) (m : ℕ) (hm : m ≤ n) : 0 < gramDetPrefix A m hm := by
  rw [gramDetPrefix_def, Int.lt_toNat]; exact_mod_cast gramPrefix_det_pos hA m hm

private lemma gramDetPrefix_cast_int {n k : ℕ} {A : Matrix (Fin k) (Fin n) ℤ}
    (hA : LinearIndependent ℝ A.colVec) (m : ℕ) (hm : m ≤ n) :
    (gramDetPrefix A m hm : ℤ) = (A.gramPrefix m hm).det := by
  rw [gramDetPrefix_def, Int.toNat_of_nonneg (by exact_mod_cast (gramPrefix_det_pos hA m hm).le)]

/-- Over `ℝ`, `gramDetPrefix A m hm` equals `∏ s : Fin m, ‖gsoVec A.colVec s‖²`. -/
theorem gramDetPrefix_cast_real {n k : ℕ} {A : Matrix (Fin k) (Fin n) ℤ}
    (hA : LinearIndependent ℝ A.colVec) (m : ℕ) (hm : m ≤ n) :
    (gramDetPrefix A m hm : ℝ) = ∏ s : Fin m, ‖gsoVec A.colVec (Fin.castLE hm s)‖ ^ 2 := by
  rw [← Int.cast_natCast (R := ℝ), gramDetPrefix_cast_int hA m hm,
    A.det_gramPrefix_eq_prod_gsoVec_norm_sq m hm]

/-- Prefix Gram determinant recurrence `D_{j+1} = D_j * ‖gsoVec A.colVec j‖²`. -/
theorem gramDetPrefix_succ_cast_real {n k : ℕ} {A : Matrix (Fin k) (Fin n) ℤ}
    (hA : LinearIndependent ℝ A.colVec) (j : Fin n) :
    (gramDetPrefix A (j.1 + 1) (Nat.succ_le_of_lt j.2) : ℝ) =
      (gramDetPrefix A j.1 j.2.le : ℝ) * ‖gsoVec A.colVec j‖ ^ 2 := by
  rw [gramDetPrefix_cast_real hA (j.1 + 1) (Nat.succ_le_of_lt j.2),
    gramDetPrefix_cast_real hA j.1 j.2.le, Fin.prod_univ_castSucc]; rfl

/-- Adjugate integrality of the orthogonal projection `w` of an integer vector `u` onto the first
`m` columns of `A`: scaling `w` by `gramDetPrefix A m hm` yields integer coordinates. -/
theorem gramDetPrefix_smul_proj_int {n k : ℕ} {A : Matrix (Fin k) (Fin n) ℤ}
    (hA : LinearIndependent ℝ A.colVec) {m : ℕ} (hm : m ≤ n)
    {u w : EuclideanSpace ℝ (Fin k)} (hu : ∀ r : Fin k, ∃ z : ℤ, u r = (z : ℝ))
    (hw_mem : w ∈ Submodule.span ℝ (Set.range fun s : Fin m ↦ A.colVec (Fin.castLE hm s)))
    (hw_orth : ∀ p : Fin m, inner ℝ (A.colVec (Fin.castLE hm p)) (u - w) = 0) (r : Fin k) :
    ∃ z : ℤ, (((gramDetPrefix A m hm : ℝ) • w) r) = (z : ℝ) := by
  let G := A.gramPrefix m hm
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw_mem
  choose zu hzu using hu; let v_int : Fin m → ℤ := fun p ↦ ∑ q : Fin k, A q (Fin.castLE hm p) * zu q
  have hGx : G.map (Int.cast : ℤ → ℝ) *ᵥ x = fun p ↦ (v_int p : ℝ) := by
    ext p; have hp := hw_orth p; rw [inner_sub_right, ← hx, inner_sum] at hp
    have hv : inner ℝ (A.colVec (Fin.castLE hm p)) u = (v_int p : ℝ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Int.cast_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by
        rw [star_trivial, Matrix.colVec_apply, hzu q, Int.cast_mul, mul_comm]
    rw [hv.symm, sub_eq_zero.mp hp, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [Matrix.map_apply, show ((G p s : ℤ) : ℝ) = inner ℝ (A.colVec (Fin.castLE hm p))
        (A.colVec (Fin.castLE hm s)) from by
        change (((A.submatrix id (Fin.castLE hm))ᵀ * A.submatrix id (Fin.castLE hm)) p s : ℝ) = _
        simp [Matrix.inner_colVec, Matrix.mul_apply, Matrix.submatrix_apply], inner_smul_right,
        mul_comm]
  let w_int : Fin m → ℤ := G.adjugate *ᵥ v_int
  have hw_eq : ∀ s : Fin m, (gramDetPrefix A m hm : ℝ) * x s = (w_int s : ℝ) := by
    have hadj := congrArg (G.adjugate.map (Int.castRingHom ℝ) *ᵥ ·) hGx
    rw [Matrix.mulVec_mulVec] at hadj
    change (G.adjugate.map (Int.castRingHom ℝ) * G.map (Int.castRingHom ℝ)) *ᵥ x =
      G.adjugate.map (Int.castRingHom ℝ) *ᵥ fun p ↦ (v_int p : ℝ) at hadj
    have hadj_lhs : ∀ p q : Fin m, ((G.det • (1 : Matrix (Fin m) (Fin m) ℤ)).map
        (Int.castRingHom ℝ)) p q = if p = q then (G.det : ℝ) else 0 := fun p q ↦ by
      rw [Matrix.map_apply, Matrix.smul_apply, zsmul_eq_mul, Matrix.one_apply]; split_ifs <;> simp
    rw [← Matrix.map_mul, Matrix.adjugate_mul] at hadj; intro s; have hs := congrFun hadj s
    simp only [Matrix.mulVec, dotProduct, hadj_lhs, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte] at hs
    rw [← Int.cast_natCast (R := ℝ) (gramDetPrefix A m hm), gramDetPrefix_cast_int hA m hm, hs]
    simp [w_int, Matrix.mulVec, dotProduct]
  refine ⟨∑ s : Fin m, w_int s * A r (Fin.castLE hm s), ?_⟩
  rw [← hx, Finset.smul_sum, show (∑ s : Fin m, (gramDetPrefix A m hm : ℝ) •
    (x s • A.colVec (Fin.castLE hm s))) =
    ∑ s : Fin m, (w_int s : ℝ) • A.colVec (Fin.castLE hm s) from
    Finset.sum_congr rfl fun s _ ↦ by rw [smul_smul, hw_eq s]]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.colVec_apply, Int.cast_sum, Int.cast_mul]

/-- The `ℝ`-span of the first `m` Gram–Schmidt vectors of `A.colVec` equals the `ℝ`-span of the
first `m` columns of `A`. -/
theorem span_gsoVec_eq_span_cols {n k : ℕ} (A : Matrix (Fin k) (Fin n) ℤ) {m : ℕ}
    (hm : m < n) : Submodule.span ℝ (gsoVec A.colVec '' {s : Fin n | s.1 < m}) =
      Submodule.span ℝ (Set.range fun s : Fin m ↦ A.colVec (Fin.castLE hm.le s)) := by
  have h1 : Submodule.span ℝ (gsoVec A.colVec '' {s : Fin n | s.1 < m}) =
      Submodule.span ℝ (A.colVec '' {s : Fin n | s.1 < m}) := by
    rw [show {s : Fin n | s.1 < m} = Set.Iio ⟨m, hm⟩ from rfl,
      show gsoVec A.colVec = InnerProductSpace.gramSchmidt ℝ A.colVec from
        funext (gsoVec_def A.colVec)]
    exact InnerProductSpace.span_gramSchmidt_Iio ℝ A.colVec ⟨m, hm⟩
  rw [h1]; congr 1; ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
  exact ⟨fun ⟨s, hs, hsv⟩ ↦ ⟨⟨s.1, hs⟩, hsv⟩, fun ⟨s, hsv⟩ ↦ ⟨Fin.castLE hm.le s, s.2, hsv⟩⟩

/-- Adjugate/Cramer Gram–Schmidt integrality for `(gramDetPrefix A j.1 j.2.le : ℝ) • gsoVec`. -/
theorem gramDetPrefix_smul_gsoVec_int {n k : ℕ} {A : Matrix (Fin k) (Fin n) ℤ}
    (hA : LinearIndependent ℝ A.colVec) (j : Fin n) (r : Fin k) :
    ∃ z : ℤ, (((gramDetPrefix A j.1 j.2.le : ℝ) • gsoVec A.colVec j) r) = (z : ℝ) := by
  let w := A.colVec j - gsoVec A.colVec j
  have hw_mem : w ∈ Submodule.span ℝ
      (Set.range fun s : Fin j.1 ↦ A.colVec (Fin.castLE j.2.le s)) := by
    rw [← span_gsoVec_eq_span_cols A j.2, show w =
        ∑ s ∈ Finset.Iio j, gsoMu A.colVec j s • gsoVec A.colVec s by
      simp only [w, eq_gsoVec_add_sum A.colVec j, add_sub_cancel_left]]
    exact Submodule.sum_mem _ fun s hs ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, Finset.mem_Iio.mp hs, rfl⟩)
  have hw_orth : ∀ p : Fin j.1, inner ℝ (A.colVec (Fin.castLE j.2.le p)) (A.colVec j - w) = 0 := by
    intro p; rw [show A.colVec j - w = gsoVec A.colVec j by simp [w]]
    have hmu0 :=
      gsoMu_eq_zero_of_lt A.colVec (i := Fin.castLE j.2.le p) (j := j) (Fin.lt_def.mpr p.2)
    rw [gsoMu_def, div_eq_zero_iff] at hmu0; exact hmu0.resolve_right (gsoVec_norm_sq_pos hA j).ne'
  obtain ⟨zw, hzw⟩ := gramDetPrefix_smul_proj_int hA j.2.le (fun q ↦ ⟨A q j, rfl⟩) hw_mem hw_orth r
  refine ⟨(gramDetPrefix A j.1 j.2.le : ℤ) * A r j - zw, ?_⟩
  rw [show (gramDetPrefix A j.1 j.2.le : ℝ) • gsoVec A.colVec j =
      (gramDetPrefix A j.1 j.2.le : ℝ) • A.colVec j - (gramDetPrefix A j.1 j.2.le : ℝ) • w by
    simp [w, smul_sub], PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hzw, Matrix.colVec_apply]
  push_cast; rfl

/-- Integrality of `gramDetPrefix A (j + 1) * projectionCoeff u (gsoVec A.colVec j)` when `u` has
integer coordinates. -/
theorem gramDetPrefix_succ_mul_projectionCoeff_int {n k : ℕ} {A : Matrix (Fin k) (Fin n) ℤ}
    (hA : LinearIndependent ℝ A.colVec) {u : EuclideanSpace ℝ (Fin k)}
    (hu : ∀ r : Fin k, ∃ z : ℤ, u r = (z : ℝ)) (j : Fin n) :
    (gramDetPrefix A (j.1 + 1) (Nat.succ_le_of_lt j.2) : ℝ) *
        projectionCoeff u (gsoVec A.colVec j) =
      inner ℝ u ((gramDetPrefix A j.1 j.2.le : ℝ) • gsoVec A.colVec j) ∧
      ∃ z : ℤ, (gramDetPrefix A (j.1 + 1) (Nat.succ_le_of_lt j.2) : ℝ) *
        projectionCoeff u (gsoVec A.colVec j) = (z : ℝ) := by
  have heq : (gramDetPrefix A (j.1 + 1) (Nat.succ_le_of_lt j.2) : ℝ) *
      projectionCoeff u (gsoVec A.colVec j) =
      inner ℝ u ((gramDetPrefix A j.1 j.2.le : ℝ) • gsoVec A.colVec j) := by
    rw [gramDetPrefix_succ_cast_real hA j, projectionCoeff_def, real_inner_self_eq_norm_sq,
      inner_smul_right, mul_assoc, mul_div_cancel₀ _ (gsoVec_norm_sq_pos hA j).ne', mul_comm]
  refine ⟨heq, ?_⟩
  choose zu hzu using hu; choose zv hzv using gramDetPrefix_smul_gsoVec_int hA j
  refine ⟨∑ r : Fin k, zu r * zv r, ?_⟩
  rw [heq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Int.cast_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [star_trivial, hzu r, hzv r, Int.cast_mul, mul_comm]

/-- Integrality of `(gramDetPrefix A (j.1 + 1) _ : ℝ) * gsoMu A.colVec i j`. -/
theorem gramDetPrefix_succ_mul_gsoMu_int {n k : ℕ} {A : Matrix (Fin k) (Fin n) ℤ}
    (hA : LinearIndependent ℝ A.colVec) (i j : Fin n) :
    ∃ z : ℤ, (gramDetPrefix A (j.1 + 1) (Nat.succ_le_of_lt j.2) : ℝ) * gsoMu A.colVec i j =
      (z : ℝ) := by
  rw [gsoMu_eq_projectionCoeff]
  exact (gramDetPrefix_succ_mul_projectionCoeff_int hA (fun r ↦ ⟨A r i, rfl⟩) j).2

/-- Pairwise size-reduction at `k' < i` preserves `IsPrefixLLLReduced δ · i.1`. -/
theorem isPrefixLLLReduced_lllReducePair {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {δ : ℝ} {B : Fin n → E} {i k' : Fin n} (hki : k' < i)
    (hpref : IsPrefixLLLReduced δ B i.1) : IsPrefixLLLReduced δ (lllReducePair B i k') i.1 := by
  have heq : ∀ j : Fin n, j.1 < i.1 → lllReducePair B i k' j = B j := fun j hj ↦
    lllReducePair_apply_ne B i k' (Fin.ne_of_val_ne hj.ne)
  have hgso_lt : ∀ r : Fin n, r.1 < i.1 → gsoVec (lllReducePair B i k') r = gsoVec B r :=
    fun r _ ↦ congrFun (gsoVec_lllReducePair hki) r
  rw [isPrefixLLLReduced_iff] at hpref ⊢; refine ⟨fun r q hr hqr ↦ ?_, fun r hr hlt ↦ ?_⟩
  · rw [gsoMu_def, heq r hr, hgso_lt q ((show q.1 < r.1 from hqr).trans hr), ← gsoMu_def]
    exact hpref.1 r q hr hqr
  · rw [gsoMu_def, heq ⟨r.1 + 1, hr⟩ hlt, hgso_lt r (by omega), hgso_lt ⟨r.1 + 1, hr⟩ hlt,
      ← gsoMu_def]; exact hpref.2 r hr hlt

private lemma abs_gsoMu_lllReducePair_add_one_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {δ : ℝ} {B : Fin n → E} {i m' : Fin n} (hmi : m' < i)
    (hpref : IsPrefixLLLReduced δ B i.1) (s : Fin n) :
    |gsoMu (lllReducePair B i m') i s| + 1 ≤ 4 * (|gsoMu B i s| + |gsoMu B i m'| + 1) := by
  have hmu_eq : gsoMu (lllReducePair B i m') i s =
      gsoMu B i s - (nearestInt (gsoMu B i m') : ℝ) * gsoMu B m' s := by
    conv_lhs => rw [gsoMu_def]
    rw [gsoVec_lllReducePair hmi, lllReducePair_apply_same, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real, sub_div, mul_div_assoc, ← gsoMu_def, ← gsoMu_def]
  have hm_bound : |gsoMu B m' s| ≤ 1 := by
    rcases lt_trichotomy s m' with hsm | rfl | hms
    · exact (hpref.1 m' s hmi hsm).trans (by norm_num)
    · by_cases hm0 : gsoVec B s = 0
      · rw [gsoMu_def, hm0, inner_zero_right, zero_div, abs_zero]; norm_num
      · have hself : inner ℝ (B s) (gsoVec B s) = ‖gsoVec B s‖ ^ 2 := by
          conv_lhs => rw [eq_gsoVec_add_sum B s]
          rw [inner_add_left, real_inner_self_eq_norm_sq, sum_inner, Finset.sum_eq_zero fun q hq ↦
            by rw [inner_smul_left, gsoVec_orthogonal B (Finset.mem_Iio.mp hq).ne, mul_zero],
            add_zero]
        rw [gsoMu_def, hself, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hm0)), abs_one]
    · rw [gsoMu_eq_zero_of_lt B hms, abs_zero]; norm_num
  have hmul : |(nearestInt (gsoMu B i m') : ℝ)| * |gsoMu B m' s| ≤ |gsoMu B i m'| + 1 / 2 := by
    simpa using mul_le_mul (abs_nearestInt_le (gsoMu B i m')) hm_bound (abs_nonneg _)
      (by positivity)
  have htri : |gsoMu B i s - (nearestInt (gsoMu B i m') : ℝ) * gsoMu B m' s| ≤
      |gsoMu B i s| + |(nearestInt (gsoMu B i m') : ℝ)| * |gsoMu B m' s| := by
    rw [← abs_mul]; exact abs_sub _ _
  rw [hmu_eq]; linarith [abs_nonneg (gsoMu B i s), abs_nonneg (gsoMu B i m')]

/-- One pairwise size-reduction step `lllReducePair B i k'` (`k' < i`) under `IsPrefixLLLReduced`
increases `sup_q |gsoMu · i q| + 1` by at most a factor of `8`. -/
theorem sup_abs_gsoMu_lllReducePair_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {δ : ℝ} {B : Fin n → E} {i k' : Fin n} (hki : k' < i)
    (hpref : IsPrefixLLLReduced δ B i.1) :
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨i⟩) (fun q ↦ |gsoMu (lllReducePair B i k') i q|)
      + 1 ≤ 8 *
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨i⟩) (fun q ↦ |gsoMu B i q|) + 1) := by
  let M' := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨i⟩) fun q ↦ |gsoMu B i q|
  have h1 : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨i⟩)
      (fun q ↦ |gsoMu (lllReducePair B i k') i q|) ≤ 8 * (M' + 1) - 1 :=
    Finset.sup'_le _ _ fun q _ ↦ by
      have := abs_gsoMu_lllReducePair_add_one_le hki hpref q
      have := Finset.le_sup' (fun r : Fin n ↦ |gsoMu B i r|) (Finset.mem_univ q)
      have := Finset.le_sup' (fun r : Fin n ↦ |gsoMu B i r|) (Finset.mem_univ k'); linarith
  linarith

/-- Uniform growth bound on Gram–Schmidt coefficients along `lllReduceFrom` under prefix LLL
reduction. -/
theorem abs_gsoMu_lllReduceFrom_add_one_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {δ : ℝ} {B : Fin n → E} (i : Fin n)
    (hpref : IsPrefixLLLReduced δ B i.1) (m : ℕ) (hm : m ≤ i.1) (s : Fin n) :
    |gsoMu (lllReduceFrom B i m hm) i s| + 1 ≤
      (8 : ℝ) ^ m *
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨i⟩) (fun q ↦ |gsoMu B i q|) + 1) := by
  induction m generalizing B with
  | zero =>
    change |gsoMu B i s| + 1 ≤ (8 : ℝ) ^ 0 * _; rw [pow_zero, one_mul]
    exact add_le_add_left (Finset.le_sup' (fun q : Fin n ↦ |gsoMu B i q|) (Finset.mem_univ s)) 1
  | succ m ih =>
    let k' : Fin n := ⟨m, (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm).trans i.2⟩
    have hki : k' < i := Fin.lt_def.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm)
    calc |gsoMu (lllReduceFrom B i (m + 1) hm) i s| + 1
        = |gsoMu (lllReduceFrom (lllReducePair B i k') i m (Nat.le_of_succ_le hm)) i s| + 1 := rfl
      _ ≤ (8 : ℝ) ^ m * ((Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨i⟩)
              fun q ↦ |gsoMu (lllReducePair B i k') i q|) + 1) :=
          ih (isPrefixLLLReduced_lllReducePair hki hpref) (Nat.le_of_succ_le hm)
      _ ≤ (8 : ℝ) ^ m * (8 * (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨i⟩)
              (fun q ↦ |gsoMu B i q|) + 1)) :=
          mul_le_mul_of_nonneg_left (sup_abs_gsoMu_lllReducePair_le hki hpref) (by positivity)
      _ = (8 : ℝ) ^ (m + 1) * _ := by ring

/-- Prefix accumulator `∑ r < m, u r * v r` matching `Fin.foldl` inside `ratDot`. -/
def ratDotPartial {k : ℕ} (u v : Fin k → ℚ) (m : ℕ) (hm : m ≤ k) : ℚ :=
  Fin.foldl m (fun acc r ↦ acc + u (Fin.castLE hm r) * v (Fin.castLE hm r)) 0

theorem ratDotPartial_def {k : ℕ} (u v : Fin k → ℚ) (m : ℕ) (hm : m ≤ k) :
    ratDotPartial u v m hm =
      Fin.foldl m (fun acc r ↦ acc + u (Fin.castLE hm r) * v (Fin.castLE hm r)) 0 := rfl

@[simp] theorem ratDotPartial_self {k : ℕ} (u v : Fin k → ℚ) :
    ratDotPartial u v k le_rfl = ratDot u v := by rw [ratDotPartial_def, ratDot_def]; rfl

private lemma foldl_add_eq_sum {α : Type*} [AddCommMonoid α] :
    ∀ (d : ℕ) (f : Fin d → α), Fin.foldl d (fun acc r ↦ acc + f r) 0 = ∑ r : Fin d, f r
  | 0, _ => by simp
  | d + 1, f => by
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, foldl_add_eq_sum d (fun r ↦ f r.castSucc)]

/-- Bit-size bound on `ratDotPartial u v m hm` via Cauchy–Schwarz and denominator clearing. -/
theorem ratBitSize_ratDotPartial_le {k D₁ D₂ b₁ b₂ e₁ e₂ : ℕ} {u v : Fin k → ℚ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hb₁ : D₁ < 2 ^ b₁) (hb₂ : D₂ < 2 ^ b₂)
    (hu_int : ∀ r : Fin k, ∃ z : ℤ, (D₁ : ℝ) * (u r : ℝ) = (z : ℝ))
    (hv_int : ∀ r : Fin k, ∃ z : ℤ, (D₂ : ℝ) * (v r : ℝ) = (z : ℝ))
    (hu_norm : ‖WithLp.toLp 2 (fun r ↦ (D₁ : ℝ) * (u r : ℝ))‖ < (2 : ℝ) ^ e₁)
    (hv_norm : ‖WithLp.toLp 2 (fun r ↦ (D₂ : ℝ) * (v r : ℝ))‖ < (2 : ℝ) ^ e₂)
    (m : ℕ) (hm : m ≤ k) : ratBitSize (ratDotPartial u v m hm) ≤ e₁ + e₂ + (b₁ + b₂) := by
  choose zu hzu using hu_int; choose zv hzv using hv_int
  have hcast : (ratDotPartial u v m hm : ℝ) =
      ∑ r : Fin m, (u (Fin.castLE hm r) : ℝ) * (v (Fin.castLE hm r) : ℝ) := by
    rw [ratDotPartial_def, foldl_add_eq_sum, Rat.cast_sum]; push_cast; rfl
  have hint : ∃ z : ℤ, ((D₁ * D₂ : ℕ) : ℝ) * (ratDotPartial u v m hm : ℝ) = (z : ℝ) := by
    refine ⟨∑ r : Fin m, zu (Fin.castLE hm r) * zv (Fin.castLE hm r), ?_⟩
    rw [hcast, Nat.cast_mul, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Int.cast_mul, ← hzu _, ← hzv _]; ring
  have hsub_sq : ∀ (D : ℕ) (w : Fin k → ℚ),
      ∑ r : Fin m, ((D : ℝ) * (w (Fin.castLE hm r) : ℝ)) ^ 2 ≤
        ‖(WithLp.toLp 2 fun r ↦ (D : ℝ) * (w r : ℝ) : EuclideanSpace ℝ (Fin k))‖ ^ 2 := fun D w ↦ by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp_rw [star_trivial, ← sq]
    rw [← Finset.sum_image (f := fun r ↦ ((D : ℝ) * (w r : ℝ)) ^ 2)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hm h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hcs : |∑ r : Fin m, (D₁ : ℝ) * (u (Fin.castLE hm r) : ℝ) *
      ((D₂ : ℝ) * (v (Fin.castLE hm r) : ℝ))| ≤
      ‖(WithLp.toLp 2 fun r ↦ (D₁ : ℝ) * (u r : ℝ) : EuclideanSpace ℝ (Fin k))‖ *
      ‖(WithLp.toLp 2 fun r ↦ (D₂ : ℝ) * (v r : ℝ) : EuclideanSpace ℝ (Fin k))‖ :=
    (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp <| by
      rw [sq_abs, mul_pow]; exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans
        (mul_le_mul (hsub_sq D₁ u) (hsub_sq D₂ v) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (sq_nonneg _))
  have hreal : ((D₁ * D₂ : ℕ) : ℝ) * |(ratDotPartial u v m hm : ℝ)| < (2 : ℝ) ^ (e₁ + e₂) := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (D₁ * D₂) : (0 : ℝ) ≤ _), ← abs_mul, hcast, Nat.cast_mul,
      Finset.mul_sum, show ∑ r : Fin m, (D₁ : ℝ) * (D₂ : ℝ) * ((u (Fin.castLE hm r) : ℝ) *
        (v (Fin.castLE hm r) : ℝ)) = ∑ r : Fin m, (D₁ : ℝ) * (u (Fin.castLE hm r) : ℝ) *
        ((D₂ : ℝ) * (v (Fin.castLE hm r) : ℝ)) from Finset.sum_congr rfl fun r _ ↦ by ring, pow_add]
    exact hcs.trans_lt (mul_lt_mul'' hu_norm hv_norm (norm_nonneg _) (norm_nonneg _))
  exact (ratBitSize_le_of_mul_int_and_real_bound (Nat.mul_pos hD₁ hD₂) (mul_lt_two_pow hb₁ hb₂)
    hint hreal).2.2

/-- Intermediate partial residual `Q i r - ∑_{s < p} lllRatMu Q i s * lllRatGso Q s r`. -/
def lllRatGsoPartial {n k : ℕ} (Q : Fin n → Fin k → ℚ) (i : Fin n) (p : ℕ) (hp : p ≤ i.1)
    (r : Fin k) : ℚ :=
  Q i r - Fin.foldl p (fun acc s ↦
    let j : Fin n := ⟨s.1, (s.2.trans_le hp).trans i.2⟩; acc + lllRatMu Q i j * lllRatGso Q j r) 0

theorem lllRatGsoPartial_def {n k : ℕ} (Q : Fin n → Fin k → ℚ) (i : Fin n) (p : ℕ) (hp : p ≤ i.1)
    (r : Fin k) :
    lllRatGsoPartial Q i p hp r = Q i r - Fin.foldl p (fun acc s ↦
      let j : Fin n := ⟨s.1, (s.2.trans_le hp).trans i.2⟩
      acc + lllRatMu Q i j * lllRatGso Q j r) 0 := rfl

/-- Real cast expansion of `lllRatGsoPartial Q i p hp r`. -/
theorem lllRatGsoPartial_cast {n k : ℕ} (Q : Fin n → Fin k → ℚ) (i : Fin n) (p : ℕ) (hp : p ≤ i.1)
    (r : Fin k) :
    (lllRatGsoPartial Q i p hp r : ℝ) = (Q i r : ℝ) - ∑ s : Fin p,
      (lllRatMu Q i ⟨s.1, (s.2.trans_le hp).trans i.2⟩ *
        lllRatGso Q ⟨s.1, (s.2.trans_le hp).trans i.2⟩ r : ℝ) := by
  rw [lllRatGsoPartial_def, foldl_add_eq_sum, Rat.cast_sub, Rat.cast_sum]
  simp only [Rat.cast_mul]

end GramIntegrality

end Papers.arxiv_2410_22196
