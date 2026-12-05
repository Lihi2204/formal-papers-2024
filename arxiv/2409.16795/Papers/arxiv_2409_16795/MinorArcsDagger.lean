module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Jörg Brüdern and Simon L. Rydin Myerson, "Expander estimates for cubes",
arXiv:2409.16795v2, https://arxiv.org/abs/2409.16795v2.
Original paper copyright (c) 2024-2025 Jörg Brüdern and Simon L. Rydin Myerson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv-2409.16795/README.md.
-/

public import Papers.arxiv_2409_16795.Dissection
public import Papers.arxiv_2409_16795.WeylReduction

import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Minor-Arc Rational Approximation Sets and First-Regime Sum Bound

This module formalizes the minor-arc rational approximation quality predicate, the divisor
partition into $\mathscr{D}^\dagger$ and $\mathscr{D}^\ddagger$, the weighted sums
$\mathfrak{f}_w^\dagger$ and $\mathfrak{f}_w^\ddagger$, and the Dirichlet-approximation endgame
bound $\mathfrak{f}_w^\dagger \ll H^{\varepsilon - 1}$ on minor arcs from Sections 6 and 7 of
Jörg Brüdern and Simon L. Rydin Myerson, *"Expander estimates for cubes"* (`arXiv:2409.16795`).

## Main declarations

- `Papers.«arxiv-2409.16795».isMinorGoodDivisor`: rational approximation quality predicate for a
  squarefree divisor $d \le \sqrt{P}$.
- `Papers.«arxiv-2409.16795».minorDaggerSet`, `Papers.«arxiv-2409.16795».minorDdoubleDaggerSet`:
  complementary minor-arc divisor subsets $\mathscr{D}^\dagger$ and $\mathscr{D}^\ddagger$.
- `Papers.«arxiv-2409.16795».minorSumDagger`, `Papers.«arxiv-2409.16795».minorSumDdoubleDagger`:
  weighted minor-arc sums $\mathfrak{f}_w^\dagger$ and $\mathfrak{f}_w^\ddagger$ at $H = \sqrt{P}$.
- `Papers.«arxiv-2409.16795».minorSumDagger_le`: uniform minor-arc bound
  $\mathfrak{f}_w^\dagger \ll (\sqrt{P})^{\varepsilon - 1}$.

## Source correspondence

- `expander-accepted-arxiv.tex` (`\eqref{714}`, `\eqref{714a}`,
  `\eqref{714b}`, lines 896–905): `isMinorGoodDivisor`, `minorDaggerSet`,
  `minorDdoubleDaggerSet`, `minorSumDagger`, `minorSumDdoubleDagger`.
- `expander-accepted-arxiv.tex` (`\eqref{81}`, `\label{L81}`,
  lines 913–951): `minorSumDagger_le`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_16795

open Finset

/-! ### Minor-arc rational approximation sets and sums -/

/-- Rational approximation quality predicate for a squarefree divisor $d \le \sqrt{P}$:
$1 \le r \le P^{1 - 2\eta} d^{-4} d_q^2$, $\gcd(|b|, r) = 1$, and
$|d^3 \alpha - b / r| \le r^{-1/2} P^{-2 - \eta} d d_q$, where $d_q = d / \gcd(d, q)$. -/
def isMinorGoodDivisor (P η : ℝ) (q d : ℕ) (r : ℕ) (b : ℤ) (α : ℝ) : Prop :=
  Squarefree d ∧ 1 ≤ d ∧ (d : ℝ) ≤ Real.sqrt P ∧ 1 ≤ r ∧ Nat.Coprime b.natAbs r ∧
    (r : ℝ) ≤ P ^ (1 - 2 * η) * (d : ℝ) ^ (-4 : ℝ) * (coprimePart d q : ℝ) ^ 2 ∧
    |(d : ℝ) ^ 3 * α - (b : ℝ) / (r : ℝ)| ≤
      (r : ℝ) ^ (-(1 / 2 : ℝ)) * P ^ (-2 - η) * (d : ℝ) * (coprimePart d q : ℝ)

/-- Definitional equality for `isMinorGoodDivisor`. -/
theorem isMinorGoodDivisor_def (P η : ℝ) (q d : ℕ) (r : ℕ) (b : ℤ) (α : ℝ) :
    isMinorGoodDivisor P η q d r b α =
      (Squarefree d ∧ 1 ≤ d ∧ (d : ℝ) ≤ Real.sqrt P ∧ 1 ≤ r ∧ Nat.Coprime b.natAbs r ∧
        (r : ℝ) ≤ P ^ (1 - 2 * η) * (d : ℝ) ^ (-4 : ℝ) * (coprimePart d q : ℝ) ^ 2 ∧
        |(d : ℝ) ^ 3 * α - (b : ℝ) / (r : ℝ)| ≤
          (r : ℝ) ^ (-(1 / 2 : ℝ)) * P ^ (-2 - η) * (d : ℝ) * (coprimePart d q : ℝ)) := rfl

/-- First minor-arc divisor subset $\mathscr{D}^\dagger$: divisors $d \mid w$ satisfying
`isMinorGoodDivisor` together with $d_q^2 d^{-1} \le \gcd(|b_d|, d^3) P^{1/4}$. -/
noncomputable def minorDaggerSet (P η : ℝ) (w q : ℕ) (r_d : ℕ → ℕ) (b_d : ℕ → ℤ) (α : ℝ) :
    Finset ℕ := by
  classical
  exact w.divisors.filter fun d ↦
    isMinorGoodDivisor P η q d (r_d d) (b_d d) α ∧
      (coprimePart d q : ℝ) ^ 2 * (d : ℝ)⁻¹ ≤
        (Nat.gcd (b_d d).natAbs (d ^ 3) : ℝ) * P ^ (1 / 4 : ℝ)

/-- Membership characterization for `minorDaggerSet`. -/
@[simp, grind =]
theorem mem_minorDaggerSet_iff {P η : ℝ} {w q : ℕ} {r_d : ℕ → ℕ} {b_d : ℕ → ℤ} {α : ℝ} {d : ℕ} :
    d ∈ minorDaggerSet P η w q r_d b_d α ↔
      d ∈ w.divisors ∧ isMinorGoodDivisor P η q d (r_d d) (b_d d) α ∧
        (coprimePart d q : ℝ) ^ 2 * (d : ℝ)⁻¹ ≤
          (Nat.gcd (b_d d).natAbs (d ^ 3) : ℝ) * P ^ (1 / 4 : ℝ) := by
  classical
  rw [minorDaggerSet, Finset.mem_filter]

/-- Second minor-arc divisor subset $\mathscr{D}^\ddagger$: divisors $d \mid w$ satisfying
`isMinorGoodDivisor` together with $\gcd(|b_d|, d^3) P^{1/4} < d_q^2 d^{-1}$. -/
noncomputable def minorDdoubleDaggerSet (P η : ℝ) (w q : ℕ) (r_d : ℕ → ℕ) (b_d : ℕ → ℤ) (α : ℝ) :
    Finset ℕ := by
  classical
  exact w.divisors.filter fun d ↦
    isMinorGoodDivisor P η q d (r_d d) (b_d d) α ∧
      (Nat.gcd (b_d d).natAbs (d ^ 3) : ℝ) * P ^ (1 / 4 : ℝ) <
        (coprimePart d q : ℝ) ^ 2 * (d : ℝ)⁻¹

/-- Membership characterization for `minorDdoubleDaggerSet`. -/
@[simp, grind =]
theorem mem_minorDdoubleDaggerSet_iff {P η : ℝ} {w q : ℕ} {r_d : ℕ → ℕ} {b_d : ℕ → ℤ} {α : ℝ}
    {d : ℕ} :
    d ∈ minorDdoubleDaggerSet P η w q r_d b_d α ↔
      d ∈ w.divisors ∧ isMinorGoodDivisor P η q d (r_d d) (b_d d) α ∧
        (Nat.gcd (b_d d).natAbs (d ^ 3) : ℝ) * P ^ (1 / 4 : ℝ) <
          (coprimePart d q : ℝ) ^ 2 * (d : ℝ)⁻¹ := by
  classical
  rw [minorDdoubleDaggerSet, Finset.mem_filter]

/-- Weighted minor-arc sum $\mathfrak{f}_w^\dagger$ over $\mathscr{D}^\dagger$ at $H = \sqrt{P}$. -/
noncomputable def minorSumDagger (P η : ℝ) (w q : ℕ) (r_d : ℕ → ℕ) (b_d : ℕ → ℤ) (α : ℝ) : ℝ :=
  ∑ d ∈ minorDaggerSet P η w q r_d b_d α,
    (r_d d : ℝ) ^ (-(1 / 2 : ℝ)) / (d : ℝ) ^ 2 *
      (1 + Real.sqrt P * P ^ 2 * |α - (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3)|)⁻¹

/-- Definitional equality for `minorSumDagger`. -/
theorem minorSumDagger_def (P η : ℝ) (w q : ℕ) (r_d : ℕ → ℕ) (b_d : ℕ → ℤ) (α : ℝ) :
    minorSumDagger P η w q r_d b_d α =
      ∑ d ∈ minorDaggerSet P η w q r_d b_d α,
        (r_d d : ℝ) ^ (-(1 / 2 : ℝ)) / (d : ℝ) ^ 2 *
          (1 + Real.sqrt P * P ^ 2 *
            |α - (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3)|)⁻¹ := rfl

/-- Nonnegativity of `minorSumDagger`. -/
theorem minorSumDagger_nonneg (P η : ℝ) (w q : ℕ) (r_d : ℕ → ℕ) (b_d : ℕ → ℤ) (α : ℝ) :
    0 ≤ minorSumDagger P η w q r_d b_d α := by
  rw [minorSumDagger_def]
  exact Finset.sum_nonneg fun d _ ↦ by positivity

/-- Weighted minor-arc sum $\mathfrak{f}_w^\ddagger$ over $\mathscr{D}^\ddagger$ at
$H = \sqrt{P}$. -/
noncomputable def minorSumDdoubleDagger (P η : ℝ) (w q : ℕ) (r_d : ℕ → ℕ) (b_d : ℕ → ℤ)
    (α : ℝ) : ℝ :=
  ∑ d ∈ minorDdoubleDaggerSet P η w q r_d b_d α,
    (r_d d : ℝ) ^ (-(1 / 2 : ℝ)) / (d : ℝ) ^ 2 *
      (1 + Real.sqrt P * P ^ 2 * |α - (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3)|)⁻¹

/-- Definitional equality for `minorSumDdoubleDagger`. -/
theorem minorSumDdoubleDagger_def (P η : ℝ) (w q : ℕ) (r_d : ℕ → ℕ) (b_d : ℕ → ℤ) (α : ℝ) :
    minorSumDdoubleDagger P η w q r_d b_d α =
      ∑ d ∈ minorDdoubleDaggerSet P η w q r_d b_d α,
        (r_d d : ℝ) ^ (-(1 / 2 : ℝ)) / (d : ℝ) ^ 2 *
          (1 + Real.sqrt P * P ^ 2 *
            |α - (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3)|)⁻¹ := rfl

/-- Nonnegativity of `minorSumDdoubleDagger`. -/
theorem minorSumDdoubleDagger_nonneg (P η : ℝ) (w q : ℕ) (r_d : ℕ → ℕ) (b_d : ℕ → ℤ) (α : ℝ) :
    0 ≤ minorSumDdoubleDagger P η w q r_d b_d α := by
  rw [minorSumDdoubleDagger_def]
  exact Finset.sum_nonneg fun d _ ↦ by positivity

/-! ### Dirichlet-approximation collapse and minor-arc bound on $\mathfrak{f}_w^\dagger$ -/

private lemma exists_dirichlet_approx {P α : ℝ} (hP : 1 ≤ P) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (s : ℕ) (m : ℤ), 1 ≤ s ∧ (s : ℝ) ≤ P ^ (5 / 4 : ℝ) ∧ 0 ≤ m ∧ m ≤ (s : ℤ) ∧
      Nat.Coprime m.natAbs s ∧ |(s : ℝ) * α - (m : ℝ)| ≤ P ^ (-(5 / 4 : ℝ)) := by
  have hPp : 0 < P := zero_lt_one.trans_le hP
  set N : ℕ := ⌊P ^ (5 / 4 : ℝ)⌋₊
  have hN_pos : 0 < N := Nat.floor_pos.mpr (Real.one_le_rpow hP (by positivity))
  obtain ⟨rat, hrat_approx, hrat_den⟩ := Real.exists_rat_abs_sub_le_and_den_le α hN_pos
  have hsp : (0 : ℝ) < rat.den := Nat.cast_pos.mpr rat.pos
  have hN1_ge2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN_pos; linarith
  have hmul : |(rat.den : ℝ) * α - (rat.num : ℝ)| = (rat.den : ℝ) * |α - (rat : ℝ)| := by
    rw [Rat.cast_def, show (rat.den : ℝ) * α - (rat.num : ℝ) =
        (rat.den : ℝ) * (α - (rat.num : ℝ) / (rat.den : ℝ)) by field_simp [hsp.ne'],
      abs_mul, abs_of_pos hsp]
  have happrox1 : |(rat.den : ℝ) * α - (rat.num : ℝ)| ≤ 1 / ((N : ℝ) + 1) :=
    hmul ▸ (mul_le_mul_of_nonneg_left hrat_approx hsp.le).trans_eq (by field_simp [hsp.ne'])
  have hdiff_lt1 : |(rat.den : ℝ) * α - (rat.num : ℝ)| < 1 :=
    happrox1.trans_lt (by rw [div_lt_one (by linarith)]; linarith)
  refine ⟨rat.den, rat.num, rat.pos,
    (Nat.cast_le.mpr hrat_den).trans (Nat.floor_le (by positivity)), ?_, ?_, rat.reduced, ?_⟩
  · have hm_gt : (-1 : ℝ) < (rat.num : ℝ) := by
      have := le_abs_self ((rat.den : ℝ) * α - (rat.num : ℝ))
      have := mul_nonneg hsp.le hα.1; linarith
    exact Int.lt_iff_add_one_le.mp (Int.cast_lt.mp (by simpa using hm_gt : ((-1 : ℤ) : ℝ) < _))
  · have hm_lt : (rat.num : ℝ) < ((rat.den : ℤ) : ℝ) + 1 := by
      have : (rat.num : ℝ) - (rat.den : ℝ) * α ≤ |(rat.den : ℝ) * α - (rat.num : ℝ)| := by
        rw [abs_sub_comm]; exact le_abs_self _
      have := mul_le_mul_of_nonneg_left hα.2 hsp.le; push_cast; linarith
    have hm_ltZ : rat.num < (rat.den : ℤ) + 1 := Int.cast_lt.mp (by simpa using hm_lt)
    omega
  · refine happrox1.trans ?_
    rw [Real.rpow_neg hPp.le, one_div]; exact inv_anti₀ (by positivity) (Nat.lt_floor_add_one _).le

private lemma dagger_approx_eq_of_large {P η α : ℝ} {w q : ℕ} {r_d : ℕ → ℕ} {b_d : ℕ → ℤ}
    {s : ℕ} {m : ℤ} (hP : 1 ≤ P) (hη : 0 < η) (hP_large : 2 ^ (1 / η) < P)
    (hs1 : 1 ≤ s) (hsP : (s : ℝ) ≤ P ^ (5 / 4 : ℝ))
    (hcop_ms : Nat.Coprime m.natAbs s) (hsα : |(s : ℝ) * α - (m : ℝ)| ≤ P ^ (-(5 / 4 : ℝ)))
    {d : ℕ} (hd : d ∈ minorDaggerSet P η w q r_d b_d α) :
    (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3) = (m : ℝ) / (s : ℝ) ∧
      r_d d = s / Nat.gcd s (d ^ 3) := by
  have hPp : 0 < P := zero_lt_one.trans_le hP
  rcases mem_minorDaggerSet_iff.mp hd with ⟨_, ⟨_, hd1, _, hr1, hcop_br, hr_le, hα_le⟩, hdag⟩
  set r : ℕ := r_d d; set b : ℤ := b_d d
  have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr hr1; have hsp : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have htri : |(m : ℝ) * (r : ℝ) * (d : ℝ) ^ 3 - (b : ℝ) * (s : ℝ)| ≤
      (r : ℝ) * (d : ℝ) ^ 3 * |(s : ℝ) * α - (m : ℝ)| +
        (r : ℝ) * (s : ℝ) * |(d : ℝ) ^ 3 * α - (b : ℝ) / (r : ℝ)| := by
    rw [show (m : ℝ) * (r : ℝ) * (d : ℝ) ^ 3 - (b : ℝ) * (s : ℝ) =
        (r : ℝ) * (d : ℝ) ^ 3 * ((m : ℝ) - (s : ℝ) * α) +
          (r : ℝ) * (s : ℝ) * ((d : ℝ) ^ 3 * α - (b : ℝ) / (r : ℝ)) by field_simp [hrp.ne']; ring]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < (r : ℝ) * (d : ℝ) ^ 3),
      abs_sub_comm (m : ℝ), abs_mul, abs_of_pos (by positivity : 0 < (r : ℝ) * (s : ℝ))]
  have hterm1 : (r : ℝ) * (d : ℝ) ^ 3 * |(s : ℝ) * α - (m : ℝ)| ≤
      P ^ (-(1 / 4 : ℝ) - η) * (coprimePart d q : ℝ) ^ 2 * (d : ℝ)⁻¹ := by
    have hd_pow4 : (d : ℝ) ^ (-4 : ℝ) * (d : ℝ) ^ 3 = (d : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast (d : ℝ) 3, ← Real.rpow_add hdp,
        show (-4 : ℝ) + (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    have hP1 : P ^ (1 - 2 * η) * P ^ (-(5 / 4 : ℝ)) ≤ P ^ (-(1 / 4 : ℝ) - η) := by
      rw [← Real.rpow_add hPp]; exact Real.rpow_le_rpow_of_exponent_le hP (by linarith)
    calc (r : ℝ) * (d : ℝ) ^ 3 * |(s : ℝ) * α - (m : ℝ)|
        ≤ (P ^ (1 - 2 * η) * (d : ℝ) ^ (-4 : ℝ) * (coprimePart d q : ℝ) ^ 2) *
            (d : ℝ) ^ 3 * P ^ (-(5 / 4 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hr_le (by positivity)) hsα (abs_nonneg _)
            (by positivity)
      _ = (P ^ (1 - 2 * η) * P ^ (-(5 / 4 : ℝ))) * (coprimePart d q : ℝ) ^ 2 *
            ((d : ℝ) ^ (-4 : ℝ) * (d : ℝ) ^ 3) := by ring
      _ ≤ P ^ (-(1 / 4 : ℝ) - η) * (coprimePart d q : ℝ) ^ 2 * (d : ℝ)⁻¹ := by
          rw [hd_pow4]; gcongr
  have hterm2 : (r : ℝ) * (s : ℝ) * |(d : ℝ) ^ 3 * α - (b : ℝ) / (r : ℝ)| ≤
      P ^ (-(1 / 4 : ℝ) - η) * (coprimePart d q : ℝ) ^ 2 * (d : ℝ)⁻¹ := by
    have hr_half : (r : ℝ) ^ (1 / 2 : ℝ) ≤
        P ^ (1 / 2 - η) * (d : ℝ) ^ (-2 : ℝ) * (coprimePart d q : ℝ) :=
      (Real.rpow_le_rpow hrp.le hr_le (by positivity)).trans_eq (by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hPp.le,
          ← Real.rpow_mul hdp.le, ← Real.rpow_natCast (coprimePart d q : ℝ) 2,
          ← Real.rpow_mul (Nat.cast_nonneg _), show (1 - 2 * η) * (1 / 2 : ℝ) = 1 / 2 - η by ring,
          show (-4 : ℝ) * (1 / 2 : ℝ) = -2 by norm_num,
          show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one])
    have hr_split : (r : ℝ) * (r : ℝ) ^ (-(1 / 2 : ℝ)) = (r : ℝ) ^ (1 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (r : ℝ)]
      rw [← Real.rpow_add hrp]; congr 1; norm_num
    have hd_pow2 : (d : ℝ) ^ (-2 : ℝ) * (d : ℝ) = (d : ℝ)⁻¹ := by
      conv_lhs => arg 2; rw [← Real.rpow_one (d : ℝ)]
      rw [← Real.rpow_add hdp, show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    have hP_comb :
        P ^ (1 / 2 - η) * (P ^ (5 / 4 : ℝ) * P ^ (-2 - η)) ≤ P ^ (-(1 / 4 : ℝ) - η) := by
      rw [← Real.rpow_add hPp, ← Real.rpow_add hPp]
      exact Real.rpow_le_rpow_of_exponent_le hP (by linarith)
    calc (r : ℝ) * (s : ℝ) * |(d : ℝ) ^ 3 * α - (b : ℝ) / (r : ℝ)|
        ≤ (r : ℝ) * P ^ (5 / 4 : ℝ) *
            ((r : ℝ) ^ (-(1 / 2 : ℝ)) * P ^ (-2 - η) * (d : ℝ) * (coprimePart d q : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsP hrp.le) hα_le (abs_nonneg _) (by positivity)
      _ = ((r : ℝ) * (r : ℝ) ^ (-(1 / 2 : ℝ))) * (P ^ (5 / 4 : ℝ) * P ^ (-2 - η)) *
            (d : ℝ) * (coprimePart d q : ℝ) := by ring
      _ ≤ (P ^ (1 / 2 - η) * (d : ℝ) ^ (-2 : ℝ) * (coprimePart d q : ℝ)) *
            (P ^ (5 / 4 : ℝ) * P ^ (-2 - η)) * (d : ℝ) * (coprimePart d q : ℝ) := by
          rw [hr_split]; gcongr
      _ = (P ^ (1 / 2 - η) * (P ^ (5 / 4 : ℝ) * P ^ (-2 - η))) *
            (coprimePart d q : ℝ) ^ 2 * ((d : ℝ) ^ (-2 : ℝ) * (d : ℝ)) := by ring
      _ ≤ P ^ (-(1 / 4 : ℝ) - η) * (coprimePart d q : ℝ) ^ 2 * (d : ℝ)⁻¹ := by
          rw [hd_pow2]; gcongr
  set g : ℕ := Nat.gcd b.natAbs (d ^ 3)
  have hgp : (0 : ℝ) < g := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_right _ (pow_pos hd1 3))
  have h2P_lt1 : 2 * P ^ (-η) < 1 := by
    have h2_lt : (2 : ℝ) < P ^ η :=
      (show (2 : ℝ) = ((2 : ℝ) ^ (1 / η)) ^ η by
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hη.ne', Real.rpow_one]).symm ▸
        Real.rpow_lt_rpow (by positivity) hP_large hη
    rw [Real.rpow_neg hPp.le, ← div_eq_mul_inv, div_lt_one (by positivity)]; exact h2_lt
  have hdiff_lt_g : |(m : ℝ) * (r : ℝ) * (d : ℝ) ^ 3 - (b : ℝ) * (s : ℝ)| < (g : ℝ) := by
    have hP_eta : P ^ (-(1 / 4 : ℝ) - η) * P ^ (1 / 4 : ℝ) = P ^ (-η) := by
      rw [← Real.rpow_add hPp]; congr 1; ring
    have hstep : 2 * P ^ (-(1 / 4 : ℝ) - η) * ((coprimePart d q : ℝ) ^ 2 * (d : ℝ)⁻¹) ≤
        (2 * P ^ (-η)) * (g : ℝ) :=
      (mul_le_mul_of_nonneg_left hdag (by positivity)).trans_eq (by rw [← hP_eta]; ring)
    have hlt : (2 * P ^ (-η)) * (g : ℝ) < (g : ℝ) :=
      (mul_lt_mul_of_pos_right h2P_lt1 hgp).trans_eq (one_mul _)
    linarith
  have hdiff_lt_gZ : |m * (r : ℤ) * (d : ℤ) ^ 3 - b * (s : ℤ)| < (g : ℤ) :=
    Int.cast_lt.mp (by push_cast; exact hdiff_lt_g :
      ((|m * (r : ℤ) * (d : ℤ) ^ 3 - b * (s : ℤ)| : ℤ) : ℝ) < ((g : ℤ) : ℝ))
  have hg_dvd_diff : (g : ℤ) ∣ m * (r : ℤ) * (d : ℤ) ^ 3 - b * (s : ℤ) :=
    dvd_sub (dvd_mul_of_dvd_right (by exact_mod_cast Nat.gcd_dvd_right b.natAbs (d ^ 3)) _)
      (dvd_mul_of_dvd_left (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)) _)
  have heqZ : m * (r : ℤ) * (d : ℤ) ^ 3 = b * (s : ℤ) := sub_eq_zero.mp (by
    by_contra hne; have := Int.le_abs_of_dvd hne hg_dvd_diff; linarith)
  have heqR : (m : ℝ) * (r : ℝ) * (d : ℝ) ^ 3 = (b : ℝ) * (s : ℝ) := by exact_mod_cast heqZ
  refine ⟨by rw [div_eq_div_iff (by positivity) hsp.ne']; linarith, ?_⟩
  have heqN : m.natAbs * r * d ^ 3 = b.natAbs * s := by
    simpa [Int.natAbs_mul, mul_assoc] using congrArg Int.natAbs heqZ
  set gs : ℕ := Nat.gcd s (d ^ 3); have hgs_pos : 0 < gs := Nat.gcd_pos_of_pos_left _ hs1
  set s' : ℕ := s / gs; set u : ℕ := d ^ 3 / gs
  have hs_eq : s = gs * s' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left s (d ^ 3))).symm
  have hd3_eq : d ^ 3 = gs * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_right s (d ^ 3))).symm
  have heq_cancel : m.natAbs * r * u = b.natAbs * s' :=
    Nat.eq_of_mul_eq_mul_left hgs_pos (by
      calc gs * (m.natAbs * r * u) = m.natAbs * r * (gs * u) := by ring
        _ = b.natAbs * s := by rw [← hd3_eq, heqN]
        _ = gs * (b.natAbs * s') := by rw [hs_eq]; ring)
  exact Nat.dvd_antisymm (hcop_br.symm.dvd_of_dvd_mul_left ⟨m.natAbs * u, by linarith⟩)
    (((hcop_ms.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left s (d ^ 3)))).symm.mul_right
      (Nat.coprime_div_gcd_div_gcd hgs_pos)).dvd_of_dvd_mul_left
      ⟨b.natAbs, by rw [mul_comm s' b.natAbs, ← heq_cancel]; dsimp [u]; ring⟩)

private lemma sum_dagger_gcd_div_sq_le {P η α : ℝ} {w q s : ℕ} {r_d : ℕ → ℕ} {b_d : ℕ → ℤ}
    (hP : 1 ≤ P) (hw : 1 ≤ w) (hs1 : 1 ≤ s) (hsP : (s : ℝ) ≤ P ^ (5 / 4 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∑ d ∈ minorDaggerSet P η w q r_d b_d α,
      (Nat.gcd s (d ^ 3) : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ 2 ≤
        3 * Nat.divisorRpowBoundConst (2 * ε / 5) * (Real.sqrt P) ^ ε := by
  have hs0 : s ≠ 0 := by omega
  have hPp : 0 < P := zero_lt_one.trans_le hP
  set Dset := minorDaggerSet P η w q r_d b_d α
  let f : ℕ → ℕ × ℕ := fun d ↦ (Nat.gcd d s, coprimePart d s)
  have hinj : Set.InjOn f (Dset : Set ℕ) := fun d₁ _ d₂ _ heq ↦ by
    obtain ⟨hg_eq, hm_eq⟩ := Prod.mk.inj heq
    rw [← coprimePart_mul_gcd d₁ s, ← coprimePart_mul_gcd d₂ s, hm_eq, hg_eq]
  have hsub : Dset.image f ⊆ s.divisors ×ˢ Finset.Icc 1 w := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨d, hd, rfl⟩
    rcases mem_minorDaggerSet_iff.mp hd with ⟨hdw, ⟨_, hd1, _, _, _, _, _⟩, _⟩
    have hm_pos : 0 < coprimePart d s := by
      have hprod := coprimePart_mul_gcd d s
      by_contra! hm0
      have : coprimePart d s = 0 := by omega
      rw [this, zero_mul] at hprod; omega
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d s, hs0⟩,
      Finset.mem_Icc.mpr ⟨hm_pos, (Nat.div_le_self d _).trans
        (Nat.le_of_dvd hw (Nat.mem_divisors.mp hdw).1)⟩⟩
  have hterm : ∀ d ∈ Dset,
      (Nat.gcd s (d ^ 3) : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ 2 ≤ ((coprimePart d s : ℝ) ^ 2)⁻¹ := by
    intro d hd
    rcases mem_minorDaggerSet_iff.mp hd with ⟨_, ⟨hsq, hd1, _, _, _, _, _⟩, _⟩
    set d' : ℕ := Nat.gcd d s; set d'' : ℕ := coprimePart d s
    have hd_eq : d'' * d' = d := coprimePart_mul_gcd d s
    have hd'1 : 1 ≤ d' := Nat.gcd_pos_of_pos_left s hd1
    have hd''1 : 1 ≤ d'' := by
      by_contra! h0
      have : d'' = 0 := by omega
      rw [this, zero_mul] at hd_eq; omega
    have hcop_d''s : Nat.Coprime d'' s := by
      rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
      obtain ⟨p, hp, hpdvd⟩ :=
        Nat.Prime.not_coprime_iff_dvd.mp (by rwa [Nat.coprime_iff_gcd_eq_one])
      exact hp.not_isUnit (hsq p (by
        rw [← hd_eq]; exact mul_dvd_mul hpdvd.1
          (Nat.dvd_gcd (dvd_trans hpdvd.1 (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d s))) hpdvd.2)))
    have hgcd_le : (Nat.gcd s (d ^ 3) : ℝ) ≤ (d' : ℝ) ^ 3 := by
      have hd3 : d ^ 3 = d' ^ 3 * d'' ^ 3 := by rw [← hd_eq]; ring
      rw [hd3, Nat.gcd_comm, (hcop_d''s.pow_left 3).gcd_mul_right_cancel (d' ^ 3), Nat.gcd_comm]
      exact_mod_cast Nat.le_of_dvd (pow_pos hd'1 3) (Nat.gcd_dvd_right s (d' ^ 3))
    have hd'p : (0 : ℝ) < d' := Nat.cast_pos.mpr hd'1
    have hd''p : (0 : ℝ) < d'' := Nat.cast_pos.mpr hd''1
    have hhalf_le : (Nat.gcd s (d ^ 3) : ℝ) ^ (1 / 2 : ℝ) ≤ (d' : ℝ) ^ 2 :=
      (((Real.rpow_le_rpow (Nat.cast_nonneg _) hgcd_le (by positivity)).trans_eq
        (by rw [← Real.rpow_natCast (d' : ℝ) 3, ← Real.rpow_mul hd'p.le])).trans
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hd'1) (by norm_num))).trans_eq
        (Real.rpow_natCast (d' : ℝ) 2)
    have hd_cast : (d : ℝ) ^ 2 = (d' : ℝ) ^ 2 * (d'' : ℝ) ^ 2 := by
      have : (d : ℝ) = (d'' : ℝ) * (d' : ℝ) := by exact_mod_cast hd_eq.symm
      rw [this]; ring
    rw [hd_cast, div_le_iff₀ (by positivity)]
    exact hhalf_le.trans_eq (by field_simp [hd''p.ne'])
  have hsum_inv : ∑ m ∈ Finset.Icc 1 w, ((m : ℝ) ^ 2)⁻¹ ≤ 3 := by
    refine (Finset.sum_le_sum fun m hm ↦ ?_).trans (Real.sum_Icc_one_inv_mul_sqrt_le w)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hmR1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
    have hsqrt_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) := Real.sqrt_le_iff.mpr ⟨hmp.le, by nlinarith⟩
    rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]; nlinarith
  have hs_rpow : (s : ℝ) ^ (2 * ε / 5) ≤ (Real.sqrt P) ^ ε :=
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hsP (by positivity)).trans_eq (by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hPp.le, ← Real.rpow_mul hPp.le]; congr 1; ring)
  have hdiv_pos := Nat.divisorRpowBoundConst_pos (show 0 < 2 * ε / 5 by positivity)
  calc ∑ d ∈ Dset, (Nat.gcd s (d ^ 3) : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ 2
      ≤ ∑ d ∈ Dset, ((coprimePart d s : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hterm
    _ = ∑ p ∈ Dset.image f, ((p.2 : ℝ) ^ 2)⁻¹ := by
        symm; exact Finset.sum_image fun _ h₁ _ h₂ heq ↦ hinj h₁ h₂ heq
    _ ≤ ∑ p ∈ s.divisors ×ˢ Finset.Icc 1 w, ((p.2 : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = (s.divisors.card : ℝ) * ∑ m ∈ Finset.Icc 1 w, ((m : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_product]; simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Nat.divisorRpowBoundConst (2 * ε / 5) * (s : ℝ) ^ (2 * ε / 5)) * 3 :=
        mul_le_mul (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (by positivity) s)
          hsum_inv (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ ≤ 3 * Nat.divisorRpowBoundConst (2 * ε / 5) * (Real.sqrt P) ^ ε :=
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hs_rpow hdiv_pos.le) (by norm_num : (0 : ℝ) ≤ 3)).trans_eq
          (by ring)

private lemma minorArc_dirichlet_lower_bound {P α : ℝ} (hP : 1 ≤ P)
    (hα : α ∈ cubeMinorArcs P (Real.sqrt P)) {s : ℕ} {m : ℤ} (hs1 : 1 ≤ s)
    (hm0 : 0 ≤ m) (hms : m ≤ (s : ℤ)) (hcop : Nat.Coprime m.natAbs s) :
    (1 / 6 : ℝ) * Real.sqrt P ≤
      (s : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.sqrt P * P ^ 2 * |α - (m : ℝ) / (s : ℝ)|) := by
  by_contra! hlt
  have hPp : 0 < P := zero_lt_one.trans_le hP; set H : ℝ := Real.sqrt P
  have hH_ge1 : 1 ≤ H := Real.one_le_sqrt.mpr hP; have hHp : 0 < H := zero_lt_one.trans_le hH_ge1
  have hH_sq : H ^ 2 = P := Real.sq_sqrt hPp.le; have hsp : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hs_half_lt : (s : ℝ) ^ (1 / 2 : ℝ) < (1 / 6 : ℝ) * H := by
    have : 1 ≤ 1 + H * P ^ 2 * |α - (m : ℝ) / (s : ℝ)| := le_add_of_nonneg_right (by positivity)
    nlinarith [show 0 < (s : ℝ) ^ (1 / 2 : ℝ) by positivity]
  have hs_lt_P : (s : ℝ) < P := by
    have hsq := pow_lt_pow_left₀ hs_half_lt (by positivity) (by decide : 2 ≠ 0)
    rw [← Real.rpow_natCast ((s : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hsp.le,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hsq
    nlinarith
  have hmid : (s : ℝ) ^ (1 / 2 : ℝ) * P ^ 2 * |α - (m : ℝ) / (s : ℝ)| ≤ 1 / 6 := by
    have := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one :
        H * P ^ 2 * |α - (m : ℝ) / (s : ℝ)| ≤ 1 + H * P ^ 2 * |α - (m : ℝ) / (s : ℝ)|)
      (show 0 ≤ (s : ℝ) ^ (1 / 2 : ℝ) by positivity)
    nlinarith
  have habs_le : |(s : ℝ) * α - (m : ℝ)| ≤ 1 / (6 * H * P) := by
    have hs_split : (s : ℝ) = (s : ℝ) ^ (1 / 2 : ℝ) * (s : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hsp]; norm_num [Real.rpow_one]
    have hmul : |(s : ℝ) * α - (m : ℝ)| = (s : ℝ) * |α - (m : ℝ) / (s : ℝ)| := by
      rw [show (s : ℝ) * α - (m : ℝ) = (s : ℝ) * (α - (m : ℝ) / (s : ℝ)) by
          field_simp [hsp.ne'],
        abs_mul, abs_of_pos hsp]
    have h2 : (s : ℝ) ^ (1 / 2 : ℝ) * |α - (m : ℝ) / (s : ℝ)| ≤ (1 / 6 : ℝ) / P ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : ((1 / 6 : ℝ) * H) * ((1 / 6 : ℝ) / P ^ 2) ≤ 1 / (6 * H * P) := by
      rw [show ((1 / 6 : ℝ) * H) * ((1 / 6 : ℝ) / P ^ 2) = H / (36 * P ^ 2) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show H * H = P by nlinarith]
    conv_lhs => rw [hmul]; arg 1; rw [hs_split]
    rw [mul_assoc]
    exact (mul_le_mul hs_half_lt.le h2 (by positivity) (by positivity)).trans h3
  set a : ℕ := m.toNat; have ha_cast : (a : ℤ) = m := Int.toNat_of_nonneg hm0
  have ha_mem : a ∈ (Finset.Icc 0 s).filter (Nat.Coprime · s) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.zero_le a, Int.ofNat_le.mp (by rw [ha_cast]; exact hms)⟩, ?_⟩
    have : m.natAbs = a := by simpa using (congrArg Int.natAbs ha_cast).symm
    rwa [← this]
  rw [cubeMinorArcs_def, Set.mem_sdiff, cubeMajorArcs_def] at hα
  refine hα.2 (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hs1, Nat.le_floor hs_lt_P.le⟩)
    (Set.mem_biUnion ha_mem ?_))
  rw [mem_cubeMajorArc_iff]
  exact ⟨hα.1, by rwa [show (a : ℝ) = (m : ℝ) by exact_mod_cast ha_cast]⟩

private lemma minorSumDagger_le_three_of_ge_one (η : ℝ) {w : ℕ} (hw : 1 ≤ w)
    (q : ℕ) (r_d : ℕ → ℕ) (b_d : ℕ → ℤ) (α : ℝ) (P : ℝ) :
    minorSumDagger P η w q r_d b_d α ≤ 3 := by
  rw [minorSumDagger_def]
  have hsub : minorDaggerSet P η w q r_d b_d α ⊆ Finset.Icc 1 w := fun d hd ↦
    Finset.mem_Icc.mpr ⟨(mem_minorDaggerSet_iff.mp hd).2.1.2.1,
      Nat.le_of_dvd hw (Nat.mem_divisors.mp (mem_minorDaggerSet_iff.mp hd).1).1⟩
  refine (Finset.sum_le_sum fun d hd ↦ ?_).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (Real.sum_Icc_one_inv_mul_sqrt_le w))
  have hd_good := (mem_minorDaggerSet_iff.mp hd).2.1
  have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr hd_good.2.1
  have hdR1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd_good.2.1
  have hr_le1 : (r_d d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hd_good.2.2.2.1) (by norm_num)
  have hden_le1 :
      (1 + Real.sqrt P * P ^ 2 * |α - (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3)|)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have hd_le : 1 / (d : ℝ) ^ 2 ≤ 1 / ((d : ℝ) * Real.sqrt d) := by
    have hsqrt_le : Real.sqrt (d : ℝ) ≤ (d : ℝ) := Real.sqrt_le_iff.mpr ⟨hdp.le, by nlinarith⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hmul := mul_le_mul (div_le_div_of_nonneg_right hr_le1 (by positivity : 0 ≤ (d : ℝ) ^ 2))
    hden_le1 (by positivity) (by positivity)
  linarith

/-- Uniform minor-arc bound on $\mathfrak{f}_w^\dagger$: for $\varepsilon > 0$ and $\eta > 0$,
there exists $C > 0$ such that for all $P \ge 1$, $w \ge 1$, $q \in \mathbb{N}$, approximation
maps $r_d, b_d$, and $\alpha \in \mathfrak{m}$ with $H = \sqrt{P}$,
$\mathfrak{f}_w^\dagger \le C (\sqrt{P})^{\varepsilon - 1}$. -/
theorem minorSumDagger_le {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ C > (0 : ℝ), ∀ (P : ℝ) (w q : ℕ) (r_d : ℕ → ℕ) (b_d : ℕ → ℤ) (α : ℝ),
      1 ≤ P → 1 ≤ w → α ∈ cubeMinorArcs P (Real.sqrt P) →
        minorSumDagger P η w q r_d b_d α ≤ C * (Real.sqrt P) ^ (ε - 1) := by
  set P₀ : ℝ := max 1 (2 ^ (1 / η) + 1)
  have hdiv_pos := Nat.divisorRpowBoundConst_pos (show 0 < 2 * ε / 5 by positivity)
  set C₁ : ℝ := 18 * Nat.divisorRpowBoundConst (2 * ε / 5)
  set C₂ : ℝ := 3 * max 1 ((Real.sqrt P₀) ^ (1 - ε))
  refine ⟨C₁ + C₂, by positivity, fun P w q r_d b_d α hP hw hα ↦ ?_⟩
  have hH_ge1 : 1 ≤ Real.sqrt P := Real.one_le_sqrt.mpr hP
  have hHp : 0 < Real.sqrt P := by positivity
  by_cases hP_large : P₀ ≤ P
  · have hP_gt : 2 ^ (1 / η) < P := by linarith [le_max_right (1 : ℝ) (2 ^ (1 / η) + 1)]
    obtain ⟨s, m, hs1, hsP, hm0, hms, hcop_ms, hsα⟩ :=
      exists_dirichlet_approx hP ((Set.mem_sdiff _).mp hα).1
    have hsp : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
    have hsum_eq : minorSumDagger P η w q r_d b_d α =
        (∑ d ∈ minorDaggerSet P η w q r_d b_d α,
          (Nat.gcd s (d ^ 3) : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ 2) *
          ((s : ℝ) ^ (-(1 / 2 : ℝ)) *
            (1 + Real.sqrt P * P ^ 2 * |α - (m : ℝ) / (s : ℝ)|)⁻¹) := by
      rw [minorSumDagger_def, Finset.sum_mul]; refine Finset.sum_congr rfl fun d hd ↦ ?_
      obtain ⟨hfrac, hr_eq⟩ := dagger_approx_eq_of_large hP hη hP_gt hs1 hsP hcop_ms hsα hd
      have hgp : (0 : ℝ) < Nat.gcd s (d ^ 3) := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ hs1)
      have hr_rpow : (r_d d : ℝ) ^ (-(1 / 2 : ℝ)) =
          (Nat.gcd s (d ^ 3) : ℝ) ^ (1 / 2 : ℝ) * (s : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [hr_eq, Nat.cast_div (Nat.gcd_dvd_left s (d ^ 3)) hgp.ne', div_eq_mul_inv,
          Real.mul_rpow hsp.le (inv_nonneg.mpr hgp.le), Real.inv_rpow hgp.le,
          ← Real.rpow_neg hgp.le, neg_neg, mul_comm]
      rw [hfrac, hr_rpow]; ring
    have hden_le : (s : ℝ) ^ (-(1 / 2 : ℝ)) *
        (1 + Real.sqrt P * P ^ 2 * |α - (m : ℝ) / (s : ℝ)|)⁻¹ ≤ 6 * (Real.sqrt P)⁻¹ := by
      rw [Real.rpow_neg hsp.le, ← mul_inv]
      exact (inv_anti₀ (by positivity)
        (minorArc_dirichlet_lower_bound hP hα hs1 hm0 hms hcop_ms)).trans_eq
        (by rw [mul_inv, inv_div]; ring)
    have hH_exp : (Real.sqrt P) ^ ε * (Real.sqrt P)⁻¹ = (Real.sqrt P) ^ (ε - 1) := by
      rw [← Real.rpow_neg_one (Real.sqrt P), ← Real.rpow_add hHp, sub_eq_add_neg]
    have hmain : minorSumDagger P η w q r_d b_d α ≤ C₁ * (Real.sqrt P) ^ (ε - 1) := by
      rw [hsum_eq, ← hH_exp]
      exact (mul_le_mul (sum_dagger_gcd_div_sq_le hP hw hs1 hsP hε) hden_le
        (by positivity) (by positivity)).trans_eq (by dsimp [C₁]; ring)
    nlinarith [show 0 ≤ C₂ * (Real.sqrt P) ^ (ε - 1) by positivity]
  · have hP_lt : P < P₀ := lt_of_not_ge hP_large
    have hsum3 := minorSumDagger_le_three_of_ge_one η hw q r_d b_d α P
    have h3_le : 3 ≤ C₂ * (Real.sqrt P) ^ (ε - 1) := by
      rcases le_or_gt 1 ε with hε1 | hε1
      · have := Real.one_le_rpow hH_ge1 (sub_nonneg.mpr hε1)
        have hC₂ : 3 ≤ C₂ := by
          have := le_max_left (1 : ℝ) ((Real.sqrt P₀) ^ (1 - ε)); dsimp [C₂]; linarith
        nlinarith
      · have hrpow_le : (Real.sqrt P) ^ (1 - ε) ≤ (Real.sqrt P₀) ^ (1 - ε) :=
          Real.rpow_le_rpow hHp.le (Real.sqrt_le_sqrt hP_lt.le) (by linarith)
        have hprod : 1 ≤ (Real.sqrt P₀) ^ (1 - ε) * (Real.sqrt P) ^ (ε - 1) := by
          have hinv : (Real.sqrt P) ^ (ε - 1) = ((Real.sqrt P) ^ (1 - ε))⁻¹ := by
            rw [← Real.rpow_neg hHp.le]; congr 1; ring
          rw [hinv, ← div_eq_mul_inv, one_le_div (by positivity)]; exact hrpow_le
        have hC₂ : 3 * (Real.sqrt P₀) ^ (1 - ε) ≤ C₂ := by
          have := le_max_right (1 : ℝ) ((Real.sqrt P₀) ^ (1 - ε)); dsimp [C₂]; linarith
        nlinarith [show (0 : ℝ) ≤ (Real.sqrt P) ^ (ε - 1) by positivity]
    nlinarith [show 0 ≤ C₁ * (Real.sqrt P) ^ (ε - 1) by positivity]

end Papers.arxiv_2409_16795
