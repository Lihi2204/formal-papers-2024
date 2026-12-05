module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gedeana Pantoja da Silva, Alexandre
   Casassola Gonçalves, Ferreira da Silva Rafael, "On the Calculus of the Spectrum of the
   Laplacian for functions in Lens Spaces", arXiv:2411.03525, https://arxiv.org/abs/2411.03525.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03525.NegMultSlices
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# Main Counting Formula for Lens Space Congruence Lattices

This module formalizes Section 3 (*Main Results*) of Gedeana Pantoja da Silva, Alexandre Casassola
Gonçalves, and Ferreira da Silva Rafael, *"On the Calculus of the spectrum of the Laplacian for
functions in Lens Spaces"* (`arXiv:2411.03525`, 2025-03-12 revision), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_03525.signedMod`: the signed residue reduction $\overline{x_i}$ modulo $p$
  taking values in $(-p, p) \cap \mathbb{Z}$, preserving sign and satisfying
  $|x_i| = |\overline{x_i}| + |\alpha_i| p$ whenever $x_i$ is not a negative multiple of $p$.
- `Papers.arxiv_2411_03525.restrictCompl`, `Papers.arxiv_2411_03525.sliceShift`,
  `Papers.arxiv_2411_03525.sliceReductionMap`: the slice reduction maps
  $f_N : \Omega_N(M, k + n p) \to \bigsqcup_{t \ge 0} C(\overline{N}, k + t p)$ and
  $f : \Omega(M, k + n p) \to \bigsqcup_{U \subseteq M,\, t \ge 0} C(U, k + t p)$.
- `Papers.arxiv_2411_03525.restrictCompl_mem_boundedSliceFinset`,
  `Papers.arxiv_2411_03525.restrictCompl_surjOn`,
  `Papers.arxiv_2411_03525.card_fiber_restrictCompl`,
  `Papers.arxiv_2411_03525.card_fiber_sliceReductionMap`: well-definedness, surjectivity onto
  $\bigsqcup_{t = 0}^{n - |N|} C(\overline{N}, k + t p)$, and exact fiber cardinality
  $\binom{n - t + |\overline{N}| - 1}{m - 1}$ via weak compositions of $n - t - |N|$ into $m$ parts.
- `Papers.arxiv_2411_03525.card_omegaNegSliceFinset_eq_sum`,
  `Papers.arxiv_2411_03525.totalCongruenceCount_add_mul_eq_sum`,
  `Papers.arxiv_2411_03525.totalCongruenceCount_add_mul_eq_sum_of_two_le`: the main counting
  formula
  $$N_{\mathcal{L}}(k + n p) = \sum_{t=0}^{m-1} \sum_{U \subseteq M}
    \binom{n - t + |U| - 1}{m - 1} \gamma(U, k + t p).$$

## Source correspondence

- Source file: `article-Gede-v5_4-3-2025.tex` (Section 3, lines
  194–344).
- Signed residue convention $\overline{x_i}$ (`\label{def-xibar}`, Eq. (10), lines 206–213):
  `signedMod`, `abs_signedMod_lt_of_not_neg_dvd`, `exists_quot_signedMod`.
- Reduction maps $f_N$ and $f$ (Eqs. (11)–(12), lines 201–226): `restrictCompl`, `sliceShift`,
  `sliceReductionMap`.
- Lemma 3.1 (`\label{main-th}`, lines 228–316): `restrictCompl_mem_boundedSliceFinset`,
  `restrictCompl_surjOn`, `card_fiber_restrictCompl`, `card_fiber_sliceReductionMap`.
- Theorem 3.2 (`\label{formula}`, Eq. `\label{NLknp}`, lines 319–344):
  `card_omegaNegSliceFinset_eq_sum`, `totalCongruenceCount_add_mul_eq_sum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_03525

/-! ### Signed residue reduction modulo $p$ -/

section SignedMod

/-- The signed residue reduction $\overline{x}$ modulo $p$, equal to $x \bmod p \in [0, p)$ when
$x \ge 0$ and $(x \bmod p) - p \in (-p, 0]$ when $x < 0$. -/
def signedMod (p : ℕ) (x : ℤ) : ℤ :=
  if 0 ≤ x then x % (p : ℤ) else x % (p : ℤ) - (p : ℤ)

/-- Definitional unfolding of `signedMod`. -/
theorem signedMod_def (p : ℕ) (x : ℤ) :
    signedMod p x = if 0 ≤ x then x % (p : ℤ) else x % (p : ℤ) - (p : ℤ) := rfl

@[simp]
theorem signedMod_of_nonneg (p : ℕ) {x : ℤ} (hx : 0 ≤ x) :
    signedMod p x = x % (p : ℤ) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
theorem signedMod_of_neg (p : ℕ) {x : ℤ} (hx : x < 0) :
    signedMod p x = x % (p : ℤ) - (p : ℤ) :=
  ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt_of_ge h)

theorem signedMod_zero (p : ℕ) :
    signedMod p 0 = 0 := by
  simp [signedMod]

/-- `signedMod p x` is congruent to `x` modulo `p`. -/
theorem signedMod_modEq (p : ℕ) (x : ℤ) :
    signedMod p x ≡ x [ZMOD (p : ℤ)] := by
  by_cases hx : 0 ≤ x
  · rw [signedMod_of_nonneg p hx]
    exact Int.mod_modEq x p
  · rw [signedMod_of_neg p (not_le.mp hx), Int.modEq_iff_dvd]
    have hdiv : (p : ℤ) * (x / (p : ℤ)) + x % (p : ℤ) = x := Int.mul_ediv_add_emod x (p : ℤ)
    refine ⟨x / (p : ℤ) + 1, ?_⟩
    have hmul : (p : ℤ) * (x / (p : ℤ) + 1) = (p : ℤ) * (x / (p : ℤ)) + (p : ℤ) := by ring
    omega

/-- For `0 ≤ x`, `signedMod p x` is non-negative. -/
theorem signedMod_nonneg_of_nonneg (p : ℕ) {x : ℤ} (hx : 0 ≤ x) :
    0 ≤ signedMod p x := by
  rw [signedMod_of_nonneg p hx]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simpa using hx
  · exact Int.emod_nonneg x (by omega)

/-- For `0 < p` and `x < 0`, `signedMod p x` is strictly negative. -/
theorem signedMod_neg_of_neg {p : ℕ} (hp : 0 < p) {x : ℤ} (hx : x < 0) :
    signedMod p x < 0 := by
  rw [signedMod_of_neg p hx]
  have hlt : x % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos x (by omega)
  omega

/-- For `0 < p`, `signedMod p x` preserves the sign predicate `0 ≤ ·`. -/
@[simp]
theorem signedMod_nonneg_iff {p : ℕ} (hp : 0 < p) (x : ℤ) :
    0 ≤ signedMod p x ↔ 0 ≤ x := by
  refine ⟨fun h ↦ ?_, signedMod_nonneg_of_nonneg p⟩
  by_contra hx
  exact not_lt_of_ge h (signedMod_neg_of_neg hp (not_le.mp hx))

/-- Whenever `0 < p` and `x` is not a negative multiple of `p`, `|signedMod p x| < p`. -/
theorem abs_signedMod_lt_of_not_neg_dvd {p : ℕ} (hp : 0 < p) {x : ℤ}
    (hx : ¬(x < 0 ∧ (p : ℤ) ∣ x)) :
    |signedMod p x| < (p : ℤ) := by
  have hp' : (0 : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr hp
  have hmod_nonneg : 0 ≤ x % (p : ℤ) := Int.emod_nonneg x hp'.ne'
  have hmod_lt : x % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos x hp'
  by_cases hx0 : 0 ≤ x
  · rw [signedMod_of_nonneg p hx0, abs_of_nonneg hmod_nonneg]
    exact hmod_lt
  · have hxneg : x < 0 := not_le.mp hx0
    have hndvd : ¬((p : ℤ) ∣ x) := fun hdvd ↦ hx ⟨hxneg, hdvd⟩
    have hmod_ne : x % (p : ℤ) ≠ 0 := fun h0 ↦ hndvd (Int.dvd_of_emod_eq_zero h0)
    rw [signedMod_of_neg p hxneg, abs_of_neg (by omega)]
    omega

/-- Whenever `0 < p` and `x` is not a negative multiple of `p`, there exists `α : ℤ` such that
`signedMod p x = x - α * p` and `|x| = |signedMod p x| + |α| * p`. -/
theorem exists_quot_signedMod {p : ℕ} (hp : 0 < p) {x : ℤ}
    (_hx : ¬(x < 0 ∧ (p : ℤ) ∣ x)) :
    ∃ α : ℤ, signedMod p x = x - α * (p : ℤ) ∧ |x| = |signedMod p x| + |α| * (p : ℤ) := by
  have hp' : (0 : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr hp
  have hdiv_mod : (p : ℤ) * (x / (p : ℤ)) + x % (p : ℤ) = x := Int.mul_ediv_add_emod x (p : ℤ)
  by_cases hx0 : 0 ≤ x
  · refine ⟨x / (p : ℤ), ?_, ?_⟩
    · rw [signedMod_of_nonneg p hx0]
      have hcomm : x / (p : ℤ) * (p : ℤ) = (p : ℤ) * (x / (p : ℤ)) := mul_comm _ _
      omega
    · have hq : 0 ≤ x / (p : ℤ) := Int.ediv_nonneg hx0 hp'.le
      have hsm : 0 ≤ signedMod p x := signedMod_nonneg_of_nonneg p hx0
      rw [abs_of_nonneg hx0, abs_of_nonneg hsm, abs_of_nonneg hq, signedMod_of_nonneg p hx0]
      have hcomm : x / (p : ℤ) * (p : ℤ) = (p : ℤ) * (x / (p : ℤ)) := mul_comm _ _
      omega
  · have hxneg : x < 0 := not_le.mp hx0
    have hsm : signedMod p x < 0 := signedMod_neg_of_neg hp hxneg
    have hq : x / (p : ℤ) < 0 := Int.ediv_neg_of_neg_of_pos hxneg hp'
    refine ⟨x / (p : ℤ) + 1, ?_, ?_⟩
    · rw [signedMod_of_neg p hxneg]
      have hmul : (x / (p : ℤ) + 1) * (p : ℤ) = (p : ℤ) * (x / (p : ℤ)) + (p : ℤ) := by ring
      omega
    · rw [abs_of_neg hxneg, abs_of_neg hsm, abs_of_nonpos (by omega), signedMod_of_neg p hxneg]
      have hmul1 : -(x / (p : ℤ) + 1) * (p : ℤ) = -((p : ℤ) * (x / (p : ℤ)) + (p : ℤ)) := by ring
      omega

end SignedMod

/-! ### Private coordinate-lifting helpers for fiber bijections -/

section CoordinateLifting

/-- Lift a non-negative multiplicity `c : ℕ` on an index `i ∈ N` to the negative multiple
`-(c + 1) * p`. -/
private def liftNegCoord (p : ℕ) (c : ℕ) : ℤ :=
  -((c + 1 : ℕ) : ℤ) * (p : ℤ)

private theorem liftNegCoord_neg {p : ℕ} (hp : 0 < p) (c : ℕ) :
    liftNegCoord p c < 0 := by
  unfold liftNegCoord
  rw [neg_mul]
  exact neg_lt_zero.mpr
    (mul_pos (Int.ofNat_lt.mpr (Nat.succ_pos c)) (Int.ofNat_lt.mpr hp))

private theorem dvd_liftNegCoord (p : ℕ) (c : ℕ) :
    (p : ℤ) ∣ liftNegCoord p c :=
  ⟨-((c + 1 : ℕ) : ℤ), by unfold liftNegCoord; ring⟩

private theorem natAbs_liftNegCoord (p : ℕ) (c : ℕ) :
    (liftNegCoord p c).natAbs = (c + 1) * p := by
  unfold liftNegCoord
  rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast]

private theorem toNat_neg_liftNegCoord_div_sub_one {p : ℕ} (hp : 0 < p) (c : ℕ) :
    (-liftNegCoord p c).toNat / p - 1 = c := by
  have hneg : -liftNegCoord p c = (((c + 1) * p : ℕ) : ℤ) := by
    unfold liftNegCoord
    push_cast
    ring
  rw [hneg, Int.toNat_natCast, Nat.mul_div_cancel _ hp, Nat.add_sub_cancel]

private theorem liftNegCoord_toNat_neg_div_sub_one {p : ℕ} (hp : 0 < p) {x : ℤ}
    (hx_neg : x < 0) (hx_dvd : (p : ℤ) ∣ x) :
    liftNegCoord p ((-x).toNat / p - 1) = x := by
  obtain ⟨r, rfl⟩ := hx_dvd
  have hp' : (0 : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr hp
  have hr : r ≤ -1 := by
    have hr_neg : r < 0 := by
      by_contra hr_nonneg
      have hmul_nonneg : 0 ≤ (p : ℤ) * r := mul_nonneg hp'.le (not_lt.mp hr_nonneg)
      omega
    omega
  have hneg : -((p : ℤ) * r) = (((-r).toNat * p : ℕ) : ℤ) := by
    have h1 : ((-r).toNat : ℤ) = -r := Int.toNat_of_nonneg (by omega)
    push_cast
    rw [h1]
    ring
  have hr_pos : 1 ≤ (-r).toNat := by omega
  rw [hneg, Int.toNat_natCast, Nat.mul_div_cancel _ hp]
  unfold liftNegCoord
  have hsub : (-r).toNat - 1 + 1 = (-r).toNat := Nat.sub_add_cancel hr_pos
  have h1 : ((-r).toNat : ℤ) = -r := Int.toNat_of_nonneg (by omega)
  rw [hsub, h1]
  ring

/-- Lift a reduced coordinate `y : ℤ` (`|y| < p`) and multiplicity `c : ℕ` on `j ∈ Nᶜ` to
`y + c * p` when `0 ≤ y` and `y - c * p` when `y < 0`. -/
private def liftComplCoord (p : ℕ) (y : ℤ) (c : ℕ) : ℤ :=
  if 0 ≤ y then y + (c : ℤ) * (p : ℤ) else y - (c : ℤ) * (p : ℤ)

private theorem liftComplCoord_modEq (p : ℕ) (y : ℤ) (c : ℕ) :
    liftComplCoord p y c ≡ y [ZMOD (p : ℤ)] := by
  unfold liftComplCoord
  rw [Int.modEq_iff_dvd]
  split_ifs
  · exact ⟨-(c : ℤ), by ring⟩
  · exact ⟨(c : ℤ), by ring⟩

private theorem not_neg_dvd_liftComplCoord {p : ℕ} (hp : 0 < p) {y : ℤ}
    (hy : |y| < (p : ℤ)) (c : ℕ) :
    ¬(liftComplCoord p y c < 0 ∧ (p : ℤ) ∣ liftComplCoord p y c) := by
  unfold liftComplCoord
  have hp' : (0 : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr hp
  have hcp : (0 : ℤ) ≤ (c : ℤ) * (p : ℤ) := mul_nonneg (Int.natCast_nonneg c) hp'.le
  split_ifs with hy0
  · omega
  · rintro ⟨_, ⟨r, hr⟩⟩
    have hy_bounds := abs_lt.mp hy
    have hy_eq : y = (p : ℤ) * (r + (c : ℤ)) := by
      have hmul : (p : ℤ) * (r + (c : ℤ)) = (p : ℤ) * r + (c : ℤ) * (p : ℤ) := by ring
      omega
    have hrc_neg : r + (c : ℤ) < 0 := by
      by_contra hrc_nonneg
      have : 0 ≤ (p : ℤ) * (r + (c : ℤ)) := mul_nonneg hp'.le (not_lt.mp hrc_nonneg)
      omega
    have hrc_le : r + (c : ℤ) ≤ -1 := by omega
    have hmul : (p : ℤ) * (r + (c : ℤ)) ≤ (p : ℤ) * (-1) :=
      mul_le_mul_of_nonneg_left hrc_le hp'.le
    rw [mul_neg_one] at hmul
    omega

private theorem signedMod_liftComplCoord {p : ℕ} (hp : 0 < p) {y : ℤ}
    (hy : |y| < (p : ℤ)) (c : ℕ) :
    signedMod p (liftComplCoord p y c) = y := by
  unfold liftComplCoord
  have hp' : (0 : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr hp
  have hcp : (0 : ℤ) ≤ (c : ℤ) * (p : ℤ) := mul_nonneg (Int.natCast_nonneg c) hp'.le
  have hy_bounds := abs_lt.mp hy
  split_ifs with hy0
  · rw [signedMod_of_nonneg p (by omega)]
    have heq : y + (c : ℤ) * (p : ℤ) = y + (p : ℤ) * (c : ℤ) := by ring
    rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hy0 hy_bounds.2]
  · rw [signedMod_of_neg p (by omega)]
    have heq : y - (c : ℤ) * (p : ℤ) = (y + (p : ℤ)) + (p : ℤ) * (-(c : ℤ) - 1) := by ring
    rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    ring

private theorem natAbs_liftComplCoord {p : ℕ} (hp : 0 < p) (y : ℤ) (c : ℕ) :
    (liftComplCoord p y c).natAbs = y.natAbs + c * p := by
  unfold liftComplCoord
  have hp' : (0 : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr hp
  have hcp : (0 : ℤ) ≤ (c : ℤ) * (p : ℤ) := mul_nonneg (Int.natCast_nonneg c) hp'.le
  apply (Nat.cast_inj (R := ℤ)).mp
  push_cast
  split_ifs with hy0
  · rw [abs_of_nonneg (by omega), abs_of_nonneg hy0]
  · rw [abs_of_neg (by omega), abs_of_neg (not_le.mp hy0)]
    ring

private theorem toNat_abs_liftComplCoord_sub_div {p : ℕ} (hp : 0 < p) (y : ℤ) (c : ℕ) :
    |liftComplCoord p y c - y|.toNat / p = c := by
  unfold liftComplCoord
  have hcp : (0 : ℤ) ≤ (c : ℤ) * (p : ℤ) :=
    mul_nonneg (Int.natCast_nonneg c) (Int.natCast_nonneg p)
  have habs : |if 0 ≤ y then y + (c : ℤ) * (p : ℤ) - y else y - (c : ℤ) * (p : ℤ) - y| =
      ((c * p : ℕ) : ℤ) := by
    push_cast
    split_ifs
    · have h1 : y + (c : ℤ) * (p : ℤ) - y = (c : ℤ) * (p : ℤ) := by ring
      rw [h1, abs_of_nonneg hcp]
    · have h1 : y - (c : ℤ) * (p : ℤ) - y = -((c : ℤ) * (p : ℤ)) := by ring
      rw [h1, abs_neg, abs_of_nonneg hcp]
  have hsplit : (if 0 ≤ y then y + (c : ℤ) * (p : ℤ) else y - (c : ℤ) * (p : ℤ)) - y =
      if 0 ≤ y then y + (c : ℤ) * (p : ℤ) - y else y - (c : ℤ) * (p : ℤ) - y := by
    split_ifs <;> rfl
  rw [hsplit, habs, Int.toNat_natCast, Nat.mul_div_cancel _ hp]

private theorem liftComplCoord_signedMod_sub_div {p : ℕ} (hp : 0 < p) {x : ℤ}
    (hx : ¬(x < 0 ∧ (p : ℤ) ∣ x)) :
    liftComplCoord p (signedMod p x) (|x - signedMod p x|.toNat / p) = x := by
  obtain ⟨α, hα_eq, hα_abs⟩ := exists_quot_signedMod hp hx
  have hdiff : x - signedMod p x = α * (p : ℤ) := by omega
  have habs : |x - signedMod p x|.toNat = α.natAbs * p := by
    apply (Nat.cast_inj (R := ℤ)).mp
    have hnonneg : 0 ≤ |x - signedMod p x| := abs_nonneg _
    rw [Int.toNat_of_nonneg hnonneg, hdiff, abs_mul, Nat.cast_mul, Int.natCast_natAbs,
      Nat.abs_cast]
  have hdiv : |x - signedMod p x|.toNat / p = α.natAbs := by
    rw [habs, Nat.mul_div_cancel _ hp]
  rw [hdiv]
  unfold liftComplCoord
  split_ifs with hsm0
  · have hx0 : 0 ≤ x := (signedMod_nonneg_iff hp x).mp hsm0
    have hα_nonneg : 0 ≤ α := by
      have hp' : (0 : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr hp
      have hsm_lt : signedMod p x < (p : ℤ) := by
        rw [signedMod_of_nonneg p hx0]
        exact Int.emod_lt_of_pos x hp'
      by_contra hα_neg
      have hα_le : α ≤ -1 := by omega
      have hmul_le : α * (p : ℤ) ≤ -(p : ℤ) := by
        have h1 : α * (p : ℤ) ≤ (-1) * (p : ℤ) := mul_le_mul_of_nonneg_right hα_le hp'.le
        have h2 : (-1 : ℤ) * (p : ℤ) = -(p : ℤ) := by ring
        omega
      omega
    have hcast : (α.natAbs : ℤ) = α := by
      rw [Int.natCast_natAbs, abs_of_nonneg hα_nonneg]
    rw [hcast]
    omega
  · have hxneg : x < 0 := not_le.mp ((signedMod_nonneg_iff hp x).not.mp hsm0)
    have hα_nonpos : α ≤ 0 := by
      have hp' : (0 : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr hp
      rw [abs_of_neg hxneg, abs_of_neg (signedMod_neg_of_neg hp hxneg), hα_eq] at hα_abs
      have hzero : (α + |α|) * (p : ℤ) = 0 := by
        have hmul : (α + |α|) * (p : ℤ) = α * (p : ℤ) + |α| * (p : ℤ) := add_mul _ _ _
        omega
      have hsum_zero : α + |α| = 0 := (mul_eq_zero.mp hzero).resolve_right hp'.ne'
      have hα_abs_nonneg : 0 ≤ |α| := abs_nonneg α
      omega
    have hcast : (α.natAbs : ℤ) = -α := by
      rw [Int.natCast_natAbs, abs_of_nonpos hα_nonpos]
    have hneg_mul : -α * (p : ℤ) = -(α * (p : ℤ)) := neg_mul α (p : ℤ)
    rw [hcast]
    omega

end CoordinateLifting

/-! ### Reduction maps $f_N$ and $f$ and Lemma 3.1 -/

section ReductionMaps

/-- The slice reduction map $f_N(x_1, \dots, x_m) = (\overline{x_j})_{j \in \overline{N}}$
suppressing the coordinates in $N$ and reducing the remaining coordinates via `signedMod p`. -/
def restrictCompl (p : ℕ) {m : ℕ} (N : Finset (Fin m))
    (x : ↥(Finset.univ : Finset (Fin m)) → ℤ) :
    ↥(Nᶜ : Finset (Fin m)) → ℤ :=
  fun j ↦ signedMod p (x ⟨j.1, Finset.mem_univ j.1⟩)

/-- Definitional unfolding of `restrictCompl`. -/
theorem restrictCompl_def (p : ℕ) {m : ℕ} (N : Finset (Fin m))
    (x : ↥(Finset.univ : Finset (Fin m)) → ℤ) :
    restrictCompl p N x = fun j ↦ signedMod p (x ⟨j.1, Finset.mem_univ j.1⟩) := rfl

@[simp, grind =]
theorem restrictCompl_apply (p : ℕ) {m : ℕ} (N : Finset (Fin m))
    (x : ↥(Finset.univ : Finset (Fin m)) → ℤ) (j : ↥(Nᶜ : Finset (Fin m))) :
    restrictCompl p N x j = signedMod p (x ⟨j.1, Finset.mem_univ j.1⟩) := rfl

/-- The shift index $t = (\|f_N(x)\|_1 - k) / p$ such that $f_N(x) \in C(\overline{N}, k + t p)$. -/
def sliceShift (p : ℕ) {m : ℕ} (N : Finset (Fin m)) (k : ℕ)
    (x : ↥(Finset.univ : Finset (Fin m)) → ℤ) : ℕ :=
  (l1Norm (restrictCompl p N x) - k) / p

/-- Definitional unfolding of `sliceShift`. -/
theorem sliceShift_def (p : ℕ) {m : ℕ} (N : Finset (Fin m)) (k : ℕ)
    (x : ↥(Finset.univ : Finset (Fin m)) → ℤ) :
    sliceShift p N k x = (l1Norm (restrictCompl p N x) - k) / p := rfl

/-- If `0 < p` and `restrictCompl p N x ∈ boundedSliceFinset p q (Nᶜ) (k + t * p)`, then
`sliceShift p N k x = t`. -/
theorem sliceShift_eq_of_mem_boundedSliceFinset {p m : ℕ} (hp : 0 < p) {q : Fin m → ℕ}
    {N : Finset (Fin m)} {k t : ℕ} {x : ↥(Finset.univ : Finset (Fin m)) → ℤ}
    (hmem : restrictCompl p N x ∈ boundedSliceFinset p q (Nᶜ) (k + t * p)) :
    sliceShift p N k x = t := by
  have hnorm : l1Norm (restrictCompl p N x) = k + t * p :=
    (mem_omegaFinset_iff.mp (mem_boundedSliceFinset_iff.mp hmem).1).2
  rw [sliceShift_def, hnorm, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hp]

/-- Well-definedness of $f_N$ (`\label{main-th}`, part 1): for `0 < p`, `k < p`, and
`x ∈ omegaNegSliceFinset p q N (k + n * p)`, there exists `t : ℕ` with `t + N.card ≤ n` such that
`restrictCompl p N x ∈ boundedSliceFinset p q (Nᶜ) (k + t * p)`. -/
theorem restrictCompl_mem_boundedSliceFinset {p m : ℕ} (hp : 0 < p) {q : Fin m → ℕ}
    {N : Finset (Fin m)} {k n : ℕ} (hk : k < p)
    {x : ↥(Finset.univ : Finset (Fin m)) → ℤ}
    (hx : x ∈ omegaNegSliceFinset p q N (k + n * p)) :
    ∃ t : ℕ, t + N.card ≤ n ∧
      restrictCompl p N x ∈ boundedSliceFinset p q (Nᶜ) (k + t * p) := by
  obtain ⟨hxΩ, hN⟩ := mem_omegaNegSliceFinset_iff.mp hx
  obtain ⟨hxL, hnorm_x⟩ := mem_omegaFinset_iff.mp hxΩ
  have hp' : (0 : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr hp
  have hdvd_full : (p : ℤ) ∣ ∑ i : ↥(Finset.univ : Finset (Fin m)), x i * (q i.1 : ℤ) :=
    mem_congruenceLattice_iff.mp hxL
  rw [weightedSum_univ_eq_add_compl q N x] at hdvd_full
  have hdvd_N : (p : ℤ) ∣ ∑ i : N, x ⟨i.1, Finset.mem_univ i.1⟩ * (q i.1 : ℤ) := by
    refine Finset.dvd_sum fun i _ ↦ ?_
    exact dvd_mul_of_dvd_left ((hN ⟨i.1, Finset.mem_univ i.1⟩).mpr i.2).2 _
  have hdvd_compl_x :
      (p : ℤ) ∣ ∑ j : ↥(Nᶜ : Finset (Fin m)), x ⟨j.1, Finset.mem_univ j.1⟩ * (q j.1 : ℤ) :=
    (dvd_add_right hdvd_N).mp hdvd_full
  have hdvd_compl_y :
      (p : ℤ) ∣ ∑ j : ↥(Nᶜ : Finset (Fin m)), restrictCompl p N x j * (q j.1 : ℤ) := by
    have hdiff :
        (p : ℤ) ∣
          (∑ j : ↥(Nᶜ : Finset (Fin m)), restrictCompl p N x j * (q j.1 : ℤ)) -
            (∑ j : ↥(Nᶜ : Finset (Fin m)), x ⟨j.1, Finset.mem_univ j.1⟩ * (q j.1 : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun j _ ↦ ?_
      rw [restrictCompl_apply, ← sub_mul]
      exact dvd_mul_of_dvd_left
        (dvd_sub_comm.mp (Int.modEq_iff_dvd.mp
          (signedMod_modEq p (x ⟨j.1, Finset.mem_univ j.1⟩)))) _
    exact (dvd_sub_left hdvd_compl_x).mp hdiff
  have hbound_y : ∀ j : ↥(Nᶜ : Finset (Fin m)), |restrictCompl p N x j| < (p : ℤ) := by
    intro j
    rw [restrictCompl_apply]
    refine abs_signedMod_lt_of_not_neg_dvd hp fun hneg ↦ ?_
    exact Finset.mem_compl.mp j.2 ((hN ⟨j.1, Finset.mem_univ j.1⟩).mp hneg)
  have hnorm_split := l1Norm_univ_eq_add_compl N x
  rw [hnorm_x] at hnorm_split
  let β : N → ℕ := fun i ↦ (-x ⟨i.1, Finset.mem_univ i.1⟩).toNat / p
  have hβ_spec : ∀ i : N, (x ⟨i.1, Finset.mem_univ i.1⟩).natAbs = β i * p ∧ 1 ≤ β i := by
    intro i
    obtain ⟨hneg_i, hdvd_i⟩ := (hN ⟨i.1, Finset.mem_univ i.1⟩).mpr i.2
    have hlift := liftNegCoord_toNat_neg_div_sub_one hp hneg_i hdvd_i
    have hβ_pos : 1 ≤ β i := by
      obtain ⟨r, hr⟩ := hdvd_i
      have hr_neg : r ≤ -1 := by
        have hr_lt : r < 0 := by
          by_contra hr_nonneg
          have hmul_nonneg : 0 ≤ (p : ℤ) * r := mul_nonneg hp'.le (not_lt.mp hr_nonneg)
          omega
        omega
      have hneg_eq : -((p : ℤ) * r) = (((-r).toNat * p : ℕ) : ℤ) := by
        have h1 : ((-r).toNat : ℤ) = -r := Int.toNat_of_nonneg (by omega)
        push_cast
        rw [h1]
        ring
      have hβ_eq : β i = (-((p : ℤ) * r)).toNat / p := by
        dsimp [β]
        rw [hr]
      rw [hβ_eq, hneg_eq, Int.toNat_natCast, Nat.mul_div_cancel _ hp]
      omega
    have hsub : β i - 1 + 1 = β i := Nat.sub_add_cancel hβ_pos
    have habs_i := natAbs_liftNegCoord p (β i - 1)
    rw [hlift, hsub] at habs_i
    exact ⟨habs_i, hβ_pos⟩
  have hsum_N :
      (∑ i : N, (x ⟨i.1, Finset.mem_univ i.1⟩).natAbs) = (∑ i : N, β i) * p ∧
        N.card ≤ ∑ i : N, β i := by
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ (hβ_spec i).1
    · calc
        N.card = ∑ _i : N, 1 := by simp
        _ ≤ ∑ i : N, β i := Finset.sum_le_sum fun i _ ↦ (hβ_spec i).2
  have hα_exists :
      ∀ j : ↥(Nᶜ : Finset (Fin m)),
        ∃ c : ℕ, (x ⟨j.1, Finset.mem_univ j.1⟩).natAbs =
          (restrictCompl p N x j).natAbs + c * p := by
    intro j
    have hnot : ¬(x ⟨j.1, Finset.mem_univ j.1⟩ < 0 ∧ (p : ℤ) ∣ x ⟨j.1, Finset.mem_univ j.1⟩) :=
      fun hneg ↦ Finset.mem_compl.mp j.2 ((hN ⟨j.1, Finset.mem_univ j.1⟩).mp hneg)
    obtain ⟨α, _, hα_abs⟩ := exists_quot_signedMod hp hnot
    refine ⟨α.natAbs, ?_⟩
    apply (Nat.cast_inj (R := ℤ)).mp
    push_cast
    rw [restrictCompl_apply, hα_abs]
  choose γ hγ_spec using hα_exists
  have hsum_compl :
      (∑ j : ↥(Nᶜ : Finset (Fin m)), (x ⟨j.1, Finset.mem_univ j.1⟩).natAbs) =
        l1Norm (restrictCompl p N x) + (∑ j : ↥(Nᶜ : Finset (Fin m)), γ j) * p := by
    rw [l1Norm_def, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hγ_spec j
  let s : ℕ := (∑ i : N, β i) + ∑ j : ↥(Nᶜ : Finset (Fin m)), γ j
  have hs_ge : N.card ≤ s := le_trans hsum_N.2 (Nat.le_add_right _ _)
  have hnorm_eq : k + n * p = l1Norm (restrictCompl p N x) + s * p := by
    rw [hnorm_split, hsum_N.1, hsum_compl]
    dsimp [s]
    ring
  have hs_le_n : s ≤ n := by
    have hlt : s * p < (n + 1) * p := by
      have : s * p ≤ k + n * p := by omega
      have : k + n * p < (n + 1) * p := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt)
  refine ⟨n - s, by omega, ?_⟩
  rw [mem_boundedSliceFinset_iff, mem_omegaFinset_iff, mem_congruenceLattice_iff]
  refine ⟨⟨hdvd_compl_y, ?_⟩, hbound_y⟩
  have hts : (n - s) * p + s * p = n * p := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hs_le_n]
  omega

/-- Uniqueness of the shift index `t` in `restrictCompl_mem_boundedSliceFinset`. -/
theorem existsUnique_mem_boundedSliceFinset_restrictCompl {p m : ℕ} (hp : 0 < p)
    {q : Fin m → ℕ} {N : Finset (Fin m)} {k n : ℕ} (hk : k < p)
    {x : ↥(Finset.univ : Finset (Fin m)) → ℤ}
    (hx : x ∈ omegaNegSliceFinset p q N (k + n * p)) :
    ∃! t : ℕ, t + N.card ≤ n ∧
      restrictCompl p N x ∈ boundedSliceFinset p q (Nᶜ) (k + t * p) := by
  obtain ⟨t, ht_le, hmem⟩ := restrictCompl_mem_boundedSliceFinset hp hk hx
  refine ⟨t, ⟨ht_le, hmem⟩, fun t' ⟨_, hmem'⟩ ↦ ?_⟩
  exact (sliceShift_eq_of_mem_boundedSliceFinset hp hmem').symm.trans
    (sliceShift_eq_of_mem_boundedSliceFinset hp hmem)

/-- The global reduction map $f : \Omega(M, k + n p) \to \bigsqcup_{U \subseteq M,\, t \ge 0}
C(U, k + t p)$ routing each `x` via `N = negMultIndices p x` to `(Nᶜ, sliceShift p N k x,
restrictCompl p N x)` (Eqs. (11)–(12)). -/
def sliceReductionMap {p m : ℕ} (hp : 0 < p) (q : Fin m → ℕ) (k n : ℕ) (hk : k < p)
    (x : omegaFinset p q Finset.univ (k + n * p)) :
    Σ (U : Finset (Fin m)) (t : ℕ), boundedSliceFinset p q U (k + t * p) :=
  let N := negMultIndices p x.1
  have hxN : x.1 ∈ omegaNegSliceFinset p q N (k + n * p) :=
    mem_omegaNegSliceFinset_negMultIndices x.2
  have hmem :
      restrictCompl p N x.1 ∈ boundedSliceFinset p q (Nᶜ) (k + sliceShift p N k x.1 * p) := by
    obtain ⟨t, _, hmem⟩ := restrictCompl_mem_boundedSliceFinset hp hk hxN
    have hteq : sliceShift p N k x.1 = t := sliceShift_eq_of_mem_boundedSliceFinset hp hmem
    simpa [hteq] using hmem
  ⟨Nᶜ, sliceShift p N k x.1, ⟨restrictCompl p N x.1, hmem⟩⟩

/-- Lift a target tuple `y : ↥(Nᶜ : Finset (Fin m)) → ℤ` and weak composition `c : Fin m → ℕ`
to a full tuple on `↥(Finset.univ : Finset (Fin m)) → ℤ` lying in the fiber of `restrictCompl`. -/
private def liftFiberTuple (p : ℕ) {m : ℕ} (N : Finset (Fin m))
    (y : ↥(Nᶜ : Finset (Fin m)) → ℤ) (c : Fin m → ℕ) :
    ↥(Finset.univ : Finset (Fin m)) → ℤ :=
  fun i ↦
    if hi : i.1 ∈ N then liftNegCoord p (c i.1)
    else liftComplCoord p (y ⟨i.1, Finset.mem_compl.mpr hi⟩) (c i.1)

/-- Extract the coordinate multiplicity vector `c : Fin m → ℕ` from a tuple `x` in the fiber over
`y : ↥(Nᶜ : Finset (Fin m)) → ℤ`. -/
private def fiberMultiplicity (p : ℕ) {m : ℕ} (N : Finset (Fin m))
    (y : ↥(Nᶜ : Finset (Fin m)) → ℤ) (x : ↥(Finset.univ : Finset (Fin m)) → ℤ) :
    Fin m → ℕ :=
  fun i ↦
    if hi : i ∈ N then (-x ⟨i, Finset.mem_univ i⟩).toNat / p - 1
    else |x ⟨i, Finset.mem_univ i⟩ - y ⟨i, Finset.mem_compl.mpr hi⟩|.toNat / p

private theorem liftFiberTuple_mem_omegaNegSliceFinset {p m : ℕ} (hp : 0 < p) {q : Fin m → ℕ}
    {N : Finset (Fin m)} {k n t : ℕ} (ht : t + N.card ≤ n)
    {y : ↥(Nᶜ : Finset (Fin m)) → ℤ} (hy : y ∈ boundedSliceFinset p q (Nᶜ) (k + t * p))
    {c : Fin m → ℕ} (hc : ∑ i : Fin m, c i = n - t - N.card) :
    liftFiberTuple p N y c ∈ omegaNegSliceFinset p q N (k + n * p) := by
  obtain ⟨hyΩ, hy_bound⟩ := mem_boundedSliceFinset_iff.mp hy
  obtain ⟨hyL, hy_norm⟩ := mem_omegaFinset_iff.mp hyΩ
  rw [mem_omegaNegSliceFinset_iff, mem_omegaFinset_iff, mem_congruenceLattice_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [weightedSum_univ_eq_add_compl q N]
    refine dvd_add ?_ ?_
    · refine Finset.dvd_sum fun i _ ↦ ?_
      have hcoord : liftFiberTuple p N y c ⟨i.1, Finset.mem_univ i.1⟩ = liftNegCoord p (c i.1) := by
        simp [liftFiberTuple, i.2]
      rw [hcoord]
      exact dvd_mul_of_dvd_left (dvd_liftNegCoord p (c i.1)) _
    · have hdvd_y : (p : ℤ) ∣ ∑ j : ↥(Nᶜ : Finset (Fin m)), y j * (q j.1 : ℤ) :=
        mem_congruenceLattice_iff.mp hyL
      have hdiff :
          (p : ℤ) ∣
            (∑ j : ↥(Nᶜ : Finset (Fin m)),
                liftFiberTuple p N y c ⟨j.1, Finset.mem_univ j.1⟩ * (q j.1 : ℤ)) -
              (∑ j : ↥(Nᶜ : Finset (Fin m)), y j * (q j.1 : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun j _ ↦ ?_
        have hj : j.1 ∉ N := Finset.mem_compl.mp j.2
        have hcoord :
            liftFiberTuple p N y c ⟨j.1, Finset.mem_univ j.1⟩ = liftComplCoord p (y j) (c j.1) := by
          simp [liftFiberTuple, hj]
        rw [hcoord, ← sub_mul]
        exact dvd_mul_of_dvd_left
          (dvd_sub_comm.mp (Int.modEq_iff_dvd.mp (liftComplCoord_modEq p (y j) (c j.1)))) _
      exact (dvd_sub_left hdvd_y).mp hdiff
  · rw [l1Norm_univ_eq_add_compl N]
    have hsum_N :
        (∑ i : N, (liftFiberTuple p N y c ⟨i.1, Finset.mem_univ i.1⟩).natAbs) =
          (∑ i : N, (c i.1 + 1)) * p := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord : liftFiberTuple p N y c ⟨i.1, Finset.mem_univ i.1⟩ = liftNegCoord p (c i.1) := by
        simp [liftFiberTuple, i.2]
      rw [hcoord, natAbs_liftNegCoord]
    have hsum_compl :
        (∑ j : ↥(Nᶜ : Finset (Fin m)),
            (liftFiberTuple p N y c ⟨j.1, Finset.mem_univ j.1⟩).natAbs) =
          l1Norm y + (∑ j : ↥(Nᶜ : Finset (Fin m)), c j.1) * p := by
      rw [l1Norm_def, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : j.1 ∉ N := Finset.mem_compl.mp j.2
      have hcoord :
          liftFiberTuple p N y c ⟨j.1, Finset.mem_univ j.1⟩ = liftComplCoord p (y j) (c j.1) := by
        simp [liftFiberTuple, hj]
      rw [hcoord, natAbs_liftComplCoord hp (y j) (c j.1)]
    have hc_split :
        (∑ i : N, c i.1) + (∑ j : ↥(Nᶜ : Finset (Fin m)), c j.1) = n - t - N.card := by
      rw [Finset.sum_coe_sort N c, Finset.sum_coe_sort Nᶜ c, Finset.sum_add_sum_compl, hc]
    have hN_sum_plus : (∑ i : N, (c i.1 + 1)) = (∑ i : N, c i.1) + N.card := by
      rw [Finset.sum_add_distrib]
      simp
    rw [hsum_N, hsum_compl, hy_norm, hN_sum_plus]
    have htotal : (∑ i : N, c i.1) + N.card + (∑ j : ↥(Nᶜ : Finset (Fin m)), c j.1) = n - t := by
      omega
    have hmul :
        ((∑ i : N, c i.1) + N.card) * p + (∑ j : ↥(Nᶜ : Finset (Fin m)), c j.1) * p =
          (n - t) * p := by
      rw [← Nat.add_mul, htotal]
    have htn : t * p + (n - t) * p = n * p := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    omega
  · intro i
    unfold liftFiberTuple
    split_ifs with hi
    · exact iff_of_true ⟨liftNegCoord_neg hp (c i.1), dvd_liftNegCoord p (c i.1)⟩ hi
    · refine iff_of_false ?_ hi
      exact not_neg_dvd_liftComplCoord hp (hy_bound ⟨i.1, Finset.mem_compl.mpr hi⟩) (c i.1)

private theorem restrictCompl_liftFiberTuple {p m : ℕ} (hp : 0 < p) {q : Fin m → ℕ}
    {N : Finset (Fin m)} {h : ℕ} {y : ↥(Nᶜ : Finset (Fin m)) → ℤ}
    (hy : y ∈ boundedSliceFinset p q (Nᶜ) h) (c : Fin m → ℕ) :
    restrictCompl p N (liftFiberTuple p N y c) = y := by
  have hy_bound := (mem_boundedSliceFinset_iff.mp hy).2
  ext j
  have hj : j.1 ∉ N := Finset.mem_compl.mp j.2
  rw [restrictCompl_apply]
  have hcoord :
      liftFiberTuple p N y c ⟨j.1, Finset.mem_univ j.1⟩ = liftComplCoord p (y j) (c j.1) := by
    simp [liftFiberTuple, hj]
  rw [hcoord, signedMod_liftComplCoord hp (hy_bound j) (c j.1)]

private theorem fiberMultiplicity_liftFiberTuple {p m : ℕ} (hp : 0 < p) (N : Finset (Fin m))
    (y : ↥(Nᶜ : Finset (Fin m)) → ℤ) (c : Fin m → ℕ) :
    fiberMultiplicity p N y (liftFiberTuple p N y c) = c := by
  ext i
  unfold fiberMultiplicity liftFiberTuple
  split_ifs with hi
  · exact toNat_neg_liftNegCoord_div_sub_one hp (c i)
  · exact toNat_abs_liftComplCoord_sub_div hp _ (c i)

private theorem liftFiberTuple_fiberMultiplicity {p m : ℕ} (hp : 0 < p) {q : Fin m → ℕ}
    {N : Finset (Fin m)} {h : ℕ} {y : ↥(Nᶜ : Finset (Fin m)) → ℤ}
    {x : ↥(Finset.univ : Finset (Fin m)) → ℤ}
    (hx : x ∈ omegaNegSliceFinset p q N h) (hxy : restrictCompl p N x = y) :
    liftFiberTuple p N y (fiberMultiplicity p N y x) = x := by
  have hN := (mem_omegaNegSliceFinset_iff.mp hx).2
  ext i
  unfold liftFiberTuple fiberMultiplicity
  split_ifs with hi
  · obtain ⟨hx_neg, hx_dvd⟩ := (hN i).mpr hi
    exact liftNegCoord_toNat_neg_div_sub_one hp hx_neg hx_dvd
  · have hnot : ¬(x i < 0 ∧ (p : ℤ) ∣ x i) := fun hneg ↦ hi ((hN i).mp hneg)
    have hy_eq : y ⟨i.1, Finset.mem_compl.mpr hi⟩ = signedMod p (x i) := by
      have hcongr := congr_fun hxy ⟨i.1, Finset.mem_compl.mpr hi⟩
      simpa [restrictCompl_apply] using hcongr.symm
    rw [hy_eq]
    exact liftComplCoord_signedMod_sub_div hp hnot

private theorem sum_fiberMultiplicity_eq {p m : ℕ} (hp : 0 < p) {q : Fin m → ℕ}
    {N : Finset (Fin m)} {k n t : ℕ} (ht : t + N.card ≤ n)
    {y : ↥(Nᶜ : Finset (Fin m)) → ℤ} (hy : y ∈ boundedSliceFinset p q (Nᶜ) (k + t * p))
    {x : ↥(Finset.univ : Finset (Fin m)) → ℤ}
    (hx : x ∈ omegaNegSliceFinset p q N (k + n * p)) (hxy : restrictCompl p N x = y) :
    ∑ i : Fin m, fiberMultiplicity p N y x i = n - t - N.card := by
  have hy_norm : l1Norm y = k + t * p :=
    (mem_omegaFinset_iff.mp (mem_boundedSliceFinset_iff.mp hy).1).2
  have hy_bound := (mem_boundedSliceFinset_iff.mp hy).2
  have hx_norm : l1Norm x = k + n * p :=
    (mem_omegaFinset_iff.mp (mem_omegaNegSliceFinset_iff.mp hx).1).2
  have hback := liftFiberTuple_fiberMultiplicity hp hx hxy
  have hnorm_split :
      l1Norm (liftFiberTuple p N y (fiberMultiplicity p N y x)) = k + n * p := by
    rw [hback, hx_norm]
  rw [l1Norm_univ_eq_add_compl N] at hnorm_split
  let c := fiberMultiplicity p N y x
  have hsum_N :
      (∑ i : N, (liftFiberTuple p N y c ⟨i.1, Finset.mem_univ i.1⟩).natAbs) =
        (∑ i : N, (c i.1 + 1)) * p := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : liftFiberTuple p N y c ⟨i.1, Finset.mem_univ i.1⟩ = liftNegCoord p (c i.1) := by
      simp [liftFiberTuple, i.2]
    rw [hcoord, natAbs_liftNegCoord]
  have hsum_compl :
      (∑ j : ↥(Nᶜ : Finset (Fin m)),
          (liftFiberTuple p N y c ⟨j.1, Finset.mem_univ j.1⟩).natAbs) =
        l1Norm y + (∑ j : ↥(Nᶜ : Finset (Fin m)), c j.1) * p := by
    rw [l1Norm_def, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.1 ∉ N := Finset.mem_compl.mp j.2
    have hcoord :
        liftFiberTuple p N y c ⟨j.1, Finset.mem_univ j.1⟩ = liftComplCoord p (y j) (c j.1) := by
      simp [liftFiberTuple, hj]
    rw [hcoord, natAbs_liftComplCoord hp (y j) (c j.1)]
  change
    (∑ i : N, (liftFiberTuple p N y c ⟨i.1, Finset.mem_univ i.1⟩).natAbs) +
      (∑ j : ↥(Nᶜ : Finset (Fin m)),
        (liftFiberTuple p N y c ⟨j.1, Finset.mem_univ j.1⟩).natAbs) = k + n * p at hnorm_split
  rw [hsum_N, hsum_compl, hy_norm, Finset.sum_add_distrib] at hnorm_split
  have hN_ones : (∑ _i : N, 1) = N.card := by simp
  rw [hN_ones] at hnorm_split
  have hmul :
      ((∑ i : N, c i.1) + N.card + (∑ j : ↥(Nᶜ : Finset (Fin m)), c j.1)) * p =
        (n - t) * p := by
    have htn : t * p + (n - t) * p = n * p := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    have hadd_mul :
        ((∑ i : N, c i.1) + N.card + (∑ j : ↥(Nᶜ : Finset (Fin m)), c j.1)) * p =
          ((∑ i : N, c i.1) + N.card) * p + (∑ j : ↥(Nᶜ : Finset (Fin m)), c j.1) * p := by
      rw [Nat.add_mul]
    omega
  have hsum_eq :
      (∑ i : N, c i.1) + N.card + (∑ j : ↥(Nᶜ : Finset (Fin m)), c j.1) = n - t :=
    Nat.eq_of_mul_eq_mul_right hp hmul
  have hsum_full :
      ∑ i : Fin m, c i = (∑ i : N, c i.1) + (∑ j : ↥(Nᶜ : Finset (Fin m)), c j.1) := by
    rw [Finset.sum_coe_sort N c, Finset.sum_coe_sort Nᶜ c, Finset.sum_add_sum_compl]
  change ∑ i : Fin m, c i = n - t - N.card
  omega

/-- Surjectivity of $f|_{\Omega_N(k + n p)}$ onto
$\bigsqcup_{t = 0}^{n - |N|} C(\overline{N}, k + t p)$ (`\label{main-th}`, part 2). -/
theorem restrictCompl_surjOn {p m : ℕ} (hp : 0 < p) (hm : 0 < m) (q : Fin m → ℕ)
    (N : Finset (Fin m)) (k n t : ℕ) (ht : t + N.card ≤ n)
    {y : ↥(Nᶜ : Finset (Fin m)) → ℤ} (hy : y ∈ boundedSliceFinset p q (Nᶜ) (k + t * p)) :
    ∃ x ∈ omegaNegSliceFinset p q N (k + n * p), restrictCompl p N x = y := by
  let i₀ : Fin m := ⟨0, hm⟩
  let c₀ : Fin m → ℕ := fun i ↦ if i = i₀ then n - t - N.card else 0
  have hc₀ : ∑ i : Fin m, c₀ i = n - t - N.card := by
    simp [c₀]
  exact ⟨liftFiberTuple p N y c₀,
    liftFiberTuple_mem_omegaNegSliceFinset hp ht hy hc₀,
    restrictCompl_liftFiberTuple hp hy c₀⟩

/-- Fiber cardinality of $f_N$ (`\label{main-th}`, part 3): for $y \in C(\overline{N}, k + t p)$
with $t + |N| \le n$, the preimage of $y$ in $\Omega_N(k + n p)$ has cardinality
$\binom{n - t + |\overline{N}| - 1}{m - 1}$. -/
theorem card_fiber_restrictCompl {p m : ℕ} (hp : 0 < p) (hm : 0 < m) (q : Fin m → ℕ)
    (N : Finset (Fin m)) (k n t : ℕ) (ht : t + N.card ≤ n)
    {y : ↥(Nᶜ : Finset (Fin m)) → ℤ} (hy : y ∈ boundedSliceFinset p q (Nᶜ) (k + t * p)) :
    ((omegaNegSliceFinset p q N (k + n * p)).filter fun x ↦ restrictCompl p N x = y).card =
      (n - t + (Nᶜ : Finset (Fin m)).card - 1).choose (m - 1) := by
  let a := n - t - N.card
  have hbij :
      ((omegaNegSliceFinset p q N (k + n * p)).filter fun x ↦ restrictCompl p N x = y).card =
        ((Finset.univ : Finset (Fin m)).finsuppAntidiag a).card := by
    refine Finset.card_bij
      (fun x _ ↦ Finsupp.equivFunOnFinite.symm (fiberMultiplicity p N y x)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_finsuppAntidiag]
      refine ⟨?_, Finset.subset_univ _⟩
      change ∑ i : Fin m, fiberMultiplicity p N y x i = a
      exact sum_fiberMultiplicity_eq hp ht hy hx.1 hx.2
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_filter] at hx₁ hx₂
      have hcomp : fiberMultiplicity p N y x₁ = fiberMultiplicity p N y x₂ :=
        Finsupp.equivFunOnFinite.symm.injective heq
      calc
        x₁ = liftFiberTuple p N y (fiberMultiplicity p N y x₁) :=
          (liftFiberTuple_fiberMultiplicity hp hx₁.1 hx₁.2).symm
        _ = liftFiberTuple p N y (fiberMultiplicity p N y x₂) := by rw [hcomp]
        _ = x₂ := liftFiberTuple_fiberMultiplicity hp hx₂.1 hx₂.2
    · intro f hf
      rw [Finset.mem_finsuppAntidiag] at hf
      refine ⟨liftFiberTuple p N y f, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨liftFiberTuple_mem_omegaNegSliceFinset hp ht hy hf.1,
          restrictCompl_liftFiberTuple hp hy f⟩
      · ext i
        exact congr_fun (fiberMultiplicity_liftFiberTuple hp N y f) i
  rw [hbij, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin]
  have hcompl : N.card + (Nᶜ : Finset (Fin m)).card = Fintype.card (Fin m) :=
    Finset.card_add_card_compl N
  rw [Fintype.card_fin] at hcompl
  have htop : m + a - 1 = n - t + (Nᶜ : Finset (Fin m)).card - 1 := by
    dsimp [a]
    omega
  have hsub : m + a - 1 - a = m - 1 := by omega
  rw [← Nat.choose_symm (by omega : a ≤ m + a - 1), hsub, htop]

private theorem sigma_coord_eq_of_eq {p m : ℕ} {q : Fin m → ℕ}
    {N₁ N₂ : Finset (Fin m)} {t₁ t₂ k : ℕ}
    {y₁ : boundedSliceFinset p q (N₁ᶜ) (k + t₁ * p)}
    {y₂ : boundedSliceFinset p q (N₂ᶜ) (k + t₂ * p)}
    (h : (⟨N₁ᶜ, t₁, y₁⟩ :
        Σ (U : Finset (Fin m)) (t : ℕ), boundedSliceFinset p q U (k + t * p)) =
      ⟨N₂ᶜ, t₂, y₂⟩) (hN : N₁ = N₂) :
    ∀ j : ↥(N₂ᶜ : Finset (Fin m)), y₁.1 ⟨j.1, hN ▸ j.2⟩ = y₂.1 j := by
  subst hN
  cases h
  intro j
  rfl

private theorem sigma_eq_of_eq {p m : ℕ} {q : Fin m → ℕ}
    {N₁ N₂ : Finset (Fin m)} {t₁ t₂ k : ℕ}
    {y₁ : boundedSliceFinset p q (N₁ᶜ) (k + t₁ * p)}
    {y₂ : boundedSliceFinset p q (N₂ᶜ) (k + t₂ * p)}
    (hN : N₁ = N₂) (ht : t₁ = t₂)
    (hy : ∀ j : ↥(N₂ᶜ : Finset (Fin m)), y₁.1 ⟨j.1, hN ▸ j.2⟩ = y₂.1 j) :
    (⟨N₁ᶜ, t₁, y₁⟩ :
        Σ (U : Finset (Fin m)) (t : ℕ), boundedSliceFinset p q U (k + t * p)) =
      ⟨N₂ᶜ, t₂, y₂⟩ := by
  subst hN
  subst ht
  congr 1
  congr 1
  exact Subtype.ext (funext hy)

/-- Global fiber cardinality of $f = \text{sliceReductionMap}$: for
$y \in C(\overline{N}, k + t p)$ with $t + |N| \le n$, the preimage of $(\overline{N}, t, y)$ in
$\Omega(M, k + n p)$ has cardinality $\binom{n - t + |\overline{N}| - 1}{m - 1}$. -/
theorem card_fiber_sliceReductionMap {p m : ℕ} (hp : 0 < p) (hm : 0 < m) (q : Fin m → ℕ)
    (N : Finset (Fin m)) (k n t : ℕ) (hk : k < p) (ht : t + N.card ≤ n)
    {y : ↥(Nᶜ : Finset (Fin m)) → ℤ} (hy : y ∈ boundedSliceFinset p q (Nᶜ) (k + t * p)) :
    (Finset.univ.filter fun x : omegaFinset p q Finset.univ (k + n * p) ↦
        sliceReductionMap hp q k n hk x =
          (⟨Nᶜ, t, ⟨y, hy⟩⟩ :
            Σ (U : Finset (Fin m)) (t' : ℕ), boundedSliceFinset p q U (k + t' * p))).card =
      (n - t + (Nᶜ : Finset (Fin m)).card - 1).choose (m - 1) := by
  rw [← card_fiber_restrictCompl hp hm q N k n t ht hy]
  refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    have hU : (negMultIndices p x.1)ᶜ = Nᶜ := congrArg Sigma.fst hx.2
    have hN : negMultIndices p x.1 = N := compl_injective hU
    refine ⟨mem_omegaNegSliceFinset_iff_negMultIndices_eq.mpr ⟨x.2, hN⟩, ?_⟩
    ext j
    exact sigma_coord_eq_of_eq hx.2 hN j
  · intro x₁ _ x₂ _ h12
    exact Subtype.ext h12
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxΩ, hN⟩ := mem_omegaNegSliceFinset_iff_negMultIndices_eq.mp hx.1
    refine ⟨⟨x, hxΩ⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hshift : sliceShift p (negMultIndices p x) k x = t := by
      rw [hN]
      exact sliceShift_eq_of_mem_boundedSliceFinset hp (hx.2 ▸ hy)
    exact sigma_eq_of_eq hN hshift fun j ↦ congr_fun hx.2 j

end ReductionMaps

/-! ### Main counting formula (`\label{formula}`, Theorem 3.2) -/

section MainCountingFormula

private theorem card_omegaNegSliceFinset_eq_sum_of_guard {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    (q : Fin m → ℕ) (N : Finset (Fin m)) {k n : ℕ} (hk : k < p)
    (hguard : n = 0 → m = 1 → k = 0 → False) :
    (omegaNegSliceFinset p q N (k + n * p)).card =
      ∑ t ∈ Finset.range m,
        (n + (Nᶜ : Finset (Fin m)).card - (t + 1)).choose (m - 1) *
          gammaCoeff p q (Nᶜ) (k + t * p) := by
  generalize hS : omegaNegSliceFinset p q N (k + n * p) = S
  have hmaps : ∀ x ∈ S, sliceShift p N k x ∈ Finset.range m := by
    intro x hx
    rw [← hS] at hx
    obtain ⟨t, _, hmem⟩ := restrictCompl_mem_boundedSliceFinset hp hk hx
    have hshift : sliceShift p N k x = t := sliceShift_eq_of_mem_boundedSliceFinset hp hmem
    rw [hshift, Finset.mem_range]
    by_contra hge
    have hempty := boundedSliceFinset_eq_empty_of_ge hp hm q (Nᶜ) k (not_lt.mp hge)
    rw [hempty] at hmem
    exact Finset.notMem_empty _ hmem
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun t ht_mem ↦ ?_
  have ht_lt : t < m := Finset.mem_range.mp ht_mem
  by_cases ht_le : t + N.card ≤ n
  · generalize hT : boundedSliceFinset p q (Nᶜ) (k + t * p) = T
    have hmaps_y :
        ∀ x ∈ S.filter fun x ↦ sliceShift p N k x = t, restrictCompl p N x ∈ T := by
      intro x hx
      rw [Finset.mem_filter, ← hS] at hx
      obtain ⟨t', _, hmem'⟩ := restrictCompl_mem_boundedSliceFinset hp hk hx.1
      have hshift' : sliceShift p N k x = t' := sliceShift_eq_of_mem_boundedSliceFinset hp hmem'
      rw [← hT, ← hx.2, hshift']
      exact hmem'
    rw [Finset.card_eq_sum_card_fiberwise hmaps_y]
    have hterm :
        ∀ y ∈ T,
          ((S.filter fun x ↦ sliceShift p N k x = t).filter fun x ↦ restrictCompl p N x = y).card =
            (n + (Nᶜ : Finset (Fin m)).card - (t + 1)).choose (m - 1) := by
      intro y hy
      rw [← hT] at hy
      have hfilter_eq :
          ((S.filter fun x ↦ sliceShift p N k x = t).filter fun x ↦ restrictCompl p N x = y) =
            S.filter fun x ↦ restrictCompl p N x = y := by
        ext x
        simp only [Finset.mem_filter]
        refine ⟨fun ⟨⟨hxS, _⟩, hxy⟩ ↦ ⟨hxS, hxy⟩, fun ⟨hxS, hxy⟩ ↦ ⟨⟨hxS, ?_⟩, hxy⟩⟩
        exact sliceShift_eq_of_mem_boundedSliceFinset hp (hxy ▸ hy)
      rw [hfilter_eq, ← hS, card_fiber_restrictCompl hp hm q N k n t ht_le hy]
      have hcompl : N.card + (Nᶜ : Finset (Fin m)).card = Fintype.card (Fin m) :=
        Finset.card_add_card_compl N
      rw [Fintype.card_fin] at hcompl
      have hidx : n - t + (Nᶜ : Finset (Fin m)).card - 1 =
          n + (Nᶜ : Finset (Fin m)).card - (t + 1) := by omega
      rw [hidx]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm, ← hT, gammaCoeff_def]
  · have hnot : n < t + N.card := not_le.mp ht_le
    have hempty_S : S.filter (fun x ↦ sliceShift p N k x = t) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_filter, ← hS] at hx
      obtain ⟨t', ht'_le, hmem'⟩ := restrictCompl_mem_boundedSliceFinset hp hk hx.1
      have hshift' : sliceShift p N k x = t' := sliceShift_eq_of_mem_boundedSliceFinset hp hmem'
      rw [← hshift', hx.2] at ht'_le
      omega
    rw [hempty_S, Finset.card_empty]
    have hcompl : N.card + (Nᶜ : Finset (Fin m)).card = Fintype.card (Fin m) :=
      Finset.card_add_card_compl N
    rw [Fintype.card_fin] at hcompl
    by_cases hm1 : m = 1
    · have ht0 : t = 0 := by omega
      have hn0 : n = 0 := by omega
      have hN1 : N.card = 1 := by omega
      have hNuniv : N = Finset.univ :=
        Finset.eq_univ_of_card N (by simpa [hm1] using hN1)
      have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hguard hn0 hm1 hk0
      rw [ht0, hNuniv, Finset.compl_univ, zero_mul, add_zero, gammaCoeff_empty_of_pos p q hk_pos,
        mul_zero]
    · have hchoose_zero :
          (n + (Nᶜ : Finset (Fin m)).card - (t + 1)).choose (m - 1) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [hchoose_zero, zero_mul]

/-- Per-slice counting identity (`\label{formula}`, Eq. (17)): for `0 < p`, `0 < m`, `k < p`,
and `1 ≤ n`,
$$|\Omega_N(M, k + n p)| = \sum_{t = 0}^{m - 1} \binom{n + |\overline{N}| - (t + 1)}{m - 1}
\gamma(\overline{N}, k + t p).$$ -/
theorem card_omegaNegSliceFinset_eq_sum {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    (q : Fin m → ℕ) (N : Finset (Fin m)) {k n : ℕ} (hk : k < p) (hn : 1 ≤ n) :
    (omegaNegSliceFinset p q N (k + n * p)).card =
      ∑ t ∈ Finset.range m,
        (n + (Nᶜ : Finset (Fin m)).card - (t + 1)).choose (m - 1) *
          gammaCoeff p q (Nᶜ) (k + t * p) :=
  card_omegaNegSliceFinset_eq_sum_of_guard hp hm q N hk fun hn0 _ _ ↦ by omega

/-- Per-slice counting identity valid for all `n : ℕ` (including `n = 0`) whenever `2 ≤ m`. -/
theorem card_omegaNegSliceFinset_eq_sum_of_two_le {p m : ℕ} (hp : 0 < p) (hm : 2 ≤ m)
    (q : Fin m → ℕ) (N : Finset (Fin m)) {k : ℕ} (hk : k < p) (n : ℕ) :
    (omegaNegSliceFinset p q N (k + n * p)).card =
      ∑ t ∈ Finset.range m,
        (n + (Nᶜ : Finset (Fin m)).card - (t + 1)).choose (m - 1) *
          gammaCoeff p q (Nᶜ) (k + t * p) :=
  card_omegaNegSliceFinset_eq_sum_of_guard hp (by omega) q N hk fun _ hm1 _ ↦ by omega

private theorem totalCongruenceCount_add_mul_eq_sum_of_guard {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    (q : Fin m → ℕ) {k n : ℕ} (hk : k < p)
    (hguard : n = 0 → m = 1 → k = 0 → False) :
    totalCongruenceCount p q (k + n * p) =
      ∑ t ∈ Finset.range m, ∑ U : Finset (Fin m),
        (n + U.card - (t + 1)).choose (m - 1) * gammaCoeff p q U (k + t * p) := by
  rw [totalCongruenceCount_eq_sum_card_omegaNegSliceFinset]
  simp_rw [card_omegaNegSliceFinset_eq_sum_of_guard hp hm q _ hk hguard]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact Fintype.sum_bijective compl compl_bijective _ _ fun _ ↦ rfl

/-- Main counting formula (`\label{formula}`, Theorem 3.2, Eq. `\label{NLknp}`): for `0 < p`,
`0 < m`, `k < p`, and `1 ≤ n`,
$$N_{\mathcal{L}}(k + n p) = \sum_{t = 0}^{m - 1} \sum_{U \subseteq M}
\binom{n + |U| - (t + 1)}{m - 1} \gamma(U, k + t p).$$ -/
theorem totalCongruenceCount_add_mul_eq_sum {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    (q : Fin m → ℕ) {k n : ℕ} (hk : k < p) (hn : 1 ≤ n) :
    totalCongruenceCount p q (k + n * p) =
      ∑ t ∈ Finset.range m, ∑ U : Finset (Fin m),
        (n + U.card - (t + 1)).choose (m - 1) * gammaCoeff p q U (k + t * p) :=
  totalCongruenceCount_add_mul_eq_sum_of_guard hp hm q hk fun hn0 _ _ ↦ by omega

/-- Main counting formula valid for all `n : ℕ` (including `n = 0`) whenever `2 ≤ m`. -/
theorem totalCongruenceCount_add_mul_eq_sum_of_two_le {p m : ℕ} (hp : 0 < p) (hm : 2 ≤ m)
    (q : Fin m → ℕ) {k : ℕ} (hk : k < p) (n : ℕ) :
    totalCongruenceCount p q (k + n * p) =
      ∑ t ∈ Finset.range m, ∑ U : Finset (Fin m),
        (n + U.card - (t + 1)).choose (m - 1) * gammaCoeff p q U (k + t * p) :=
  totalCongruenceCount_add_mul_eq_sum_of_guard hp (by omega) q hk fun _ hm1 _ ↦ by omega

end MainCountingFormula

/-! ### Concrete verification on the lens space $L(3; 1, 1)$ -/

section ConcreteVerification

/-- Concrete `decide` verification of Theorem 3.2 on the lens space $L(3; 1, 1)$ at $k = 0, n = 1$,
where both sides evaluate to $N_{\mathcal{L}}(3) = 8$. -/
theorem totalCongruenceCount_three_one_one_formula_check :
    totalCongruenceCount 3 ![1, 1] (0 + 1 * 3) =
      ∑ t ∈ Finset.range 2, ∑ U : Finset (Fin 2),
        (1 + U.card - (t + 1)).choose (2 - 1) * gammaCoeff 3 ![1, 1] U (0 + t * 3) := by
  decide

end ConcreteVerification

end Papers.arxiv_2411_03525

end
