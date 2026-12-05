module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Clifford geometric
   algebra: Real and complex spinor data tables", arXiv:2412.14677 (v1),
   https://arxiv.org/abs/2412.14677. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14677.SpinorRepEngine
public import TauCeti.LinearAlgebra.CliffordAlgebra.Classification
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Radon–Hurwitz Numbers, Canonical Blade Idempotents, and Division-Ring Corners

This module formalizes the Radon–Hurwitz generating series, integer-indexed Radon–Hurwitz
recurrences (Table II), and the general $(p, q)$ theorem constructing $k = q - r_{q-p}$ commuting
standard-basis blades squaring to $+1$ whose $2^k$ idempotent cube yields primitive idempotents,
minimal left ideals of dimension $2^{p+q-k}$, and division-ring corners isomorphic to
$\mathbb{R}$, $\mathbb{C}$, or $\mathbb{H}$ according to Bott periodicity, following Sections I
and V.B of A. Acus and A. Dargys, *"Clifford geometric algebra: Real and complex spinor data
tables"*, `arXiv:2412.14677v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_14677.radonHurwitzGenSeries_mul_denom` and
  `Papers.arxiv_2412_14677.isUnit_radonHurwitzDenom`: generating series identity and unit
  denominator in $\mathbb{Q}\llbracket X \rrbracket$.
* `Papers.arxiv_2412_14677.signedRadonHurwitz_neg_one`,
  `Papers.arxiv_2412_14677.signedRadonHurwitz_neg_of_pos`,
  `Papers.arxiv_2412_14677.signedRadonHurwitz_add_eight`,
  `Papers.arxiv_2412_14677.signedRadonHurwitz_sub_eight`, and
  `Papers.arxiv_2412_14677.signedRadonHurwitz_table_two`: negative-index reflection formula,
  mod-$8$ periodicity shift $r_{i+8} = r_i + 4$, and Table II.
* `Papers.arxiv_2412_14677.idempotentFactorCount_nonneg`,
  `Papers.arxiv_2412_14677.idempotentFactorCount_le_add`,
  `Papers.arxiv_2412_14677.idempotentFactorCount_add_one_add_one`,
  `Papers.arxiv_2412_14677.idempotentFactorCount_add_eight_left`, and
  `Papers.arxiv_2412_14677.idempotentFactorCount_add_eight_right`: bounds and Bott shifts for
  $k = q - r_{q-p}$.
* `Papers.arxiv_2412_14677.exists_canonical_primitiveIdempotent_realCl`: general $(p, q)$
  canonical-blade primitive idempotents, minimal left ideals, and corner division rings.
* `Papers.arxiv_2412_14677.complexCl_zero_one_idempotentFactorCount_exception` and
  `Papers.arxiv_2412_14677.realClifford_semisimple_residue_iff`: complex $(0, 1)$ exception and
  Section V.B semisimple residue criterion $p - q \equiv 1 \pmod{4}$.

## Source correspondence

* `AlgebraicSpinors.tex` Section I (`\label{definitions}`, lines 212–259, Table II
  `\label{Hurwitz}`): Radon–Hurwitz numbers, primitive idempotents, minimal left ideals, corners.
* `AlgebraicSpinors.tex` Section V.B (lines 649–650): semisimple criterion $p - q \equiv 1
  \pmod{4}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_14677

open scoped Matrix ComplexConjugate Quaternion symmDiff

/-! ### Generating series of Radon–Hurwitz numbers -/

/-- Rational generating-function identity $(1 - X)(1 - X^8) \sum_{n \ge 0} r_n X^n =
X(1 + X + X^3 + X^7)$ in $\mathbb{Q}\llbracket X \rrbracket$ (`AlgebraicSpinors.tex` lines
219–221). -/
theorem radonHurwitzGenSeries_mul_denom :
    ((1 : PowerSeries ℚ) - PowerSeries.X) * (1 - PowerSeries.X ^ 8) * radonHurwitzGenSeries =
      PowerSeries.X * (1 + PowerSeries.X + PowerSeries.X ^ 3 + PowerSeries.X ^ 7) := by
  have hlhs : ((1 : PowerSeries ℚ) - PowerSeries.X) * (1 - PowerSeries.X ^ 8) *
      radonHurwitzGenSeries = radonHurwitzGenSeries - radonHurwitzGenSeries * PowerSeries.X ^ 1 -
        radonHurwitzGenSeries * PowerSeries.X ^ 8 + radonHurwitzGenSeries * PowerSeries.X ^ 9 := by
    ring
  have hrhs : (PowerSeries.X : PowerSeries ℚ) *
      (1 + PowerSeries.X + PowerSeries.X ^ 3 + PowerSeries.X ^ 7) =
        PowerSeries.X ^ 1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4 + PowerSeries.X ^ 8 := by ring
  rw [hlhs, hrhs]; ext n
  simp only [map_add, map_sub, PowerSeries.coeff_mul_X_pow', coeff_radonHurwitzGenSeries,
    PowerSeries.coeff_X_pow]
  rcases lt_or_ge n 9 with hn | hn
  · interval_cases n <;> simp only [TauCeti.adamsCliffordExp_zero, TauCeti.adamsCliffordExp_one,
      TauCeti.adamsCliffordExp_two, TauCeti.adamsCliffordExp_three, TauCeti.adamsCliffordExp_four,
      TauCeti.adamsCliffordExp_five, TauCeti.adamsCliffordExp_six, TauCeti.adamsCliffordExp_seven,
      TauCeti.adamsCliffordExp_eight] <;> norm_num
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
      ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
      ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
      show 9 + m - 1 = m + 8 by omega, show 9 + m - 8 = m + 1 by omega,
      show 9 + m - 9 = m by omega, show 9 + m = (m + 1) + 8 by omega,
      TauCeti.adamsCliffordExp_add_eight, TauCeti.adamsCliffordExp_add_eight]
    push_cast; ring

/-- The denominator $(1 - X)(1 - X^8)$ of the Radon–Hurwitz generating function is a unit in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem isUnit_radonHurwitzDenom :
    IsUnit (((1 : PowerSeries ℚ) - PowerSeries.X) * (1 - PowerSeries.X ^ 8)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]; simp

/-! ### Signed Radon–Hurwitz recurrences, Table II, and `idempotentFactorCount` arithmetic -/

/-- Base value $r_{-1} = -1$ (`AlgebraicSpinors.tex` line 224). -/
@[simp]
theorem signedRadonHurwitz_neg_one : signedRadonHurwitz (-1) = -1 := by
  rw [signedRadonHurwitz_def]; decide

/-- Negative-index Radon–Hurwitz reflection formula $r_{-i} = 1 - i + r_{i-2}$ for all $i > 0$
(`AlgebraicSpinors.tex` line 224). -/
theorem signedRadonHurwitz_neg_of_pos {i : ℕ} (hi : 0 < i) :
    signedRadonHurwitz (-(i : ℤ)) = 1 - (i : ℤ) + signedRadonHurwitz ((i : ℤ) - 2) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with rfl | hi2
  · simp
  · have hneg : ¬ (0 ≤ -(i : ℤ)) := by omega
    have hne1 : -(i : ℤ) ≠ -1 := by omega
    have hpos : 0 ≤ (i : ℤ) - 2 := by omega
    rw [signedRadonHurwitz_def (-(i : ℤ)), signedRadonHurwitz_def ((i : ℤ) - 2)]
    simp only [hneg, hne1, hpos, ↓reduceIte,
      show (- -(i : ℤ) - 2).toNat = ((i : ℤ) - 2).toNat by omega]
    ring

/-- All seventeen integer-indexed Radon–Hurwitz values $r_i$ for $-8 \le i \le 8$ listed in
Table II (`AlgebraicSpinors.tex` lines 225–233). -/
theorem signedRadonHurwitz_table_two :
    signedRadonHurwitz (-8) = -4 ∧ signedRadonHurwitz (-7) = -3 ∧ signedRadonHurwitz (-6) = -2 ∧
      signedRadonHurwitz (-5) = -2 ∧ signedRadonHurwitz (-4) = -1 ∧ signedRadonHurwitz (-3) = -1 ∧
      signedRadonHurwitz (-2) = -1 ∧ signedRadonHurwitz (-1) = -1 ∧ signedRadonHurwitz 0 = 0 ∧
      signedRadonHurwitz 1 = 1 ∧ signedRadonHurwitz 2 = 2 ∧ signedRadonHurwitz 3 = 2 ∧
      signedRadonHurwitz 4 = 3 ∧ signedRadonHurwitz 5 = 3 ∧ signedRadonHurwitz 6 = 3 ∧
      signedRadonHurwitz 7 = 3 ∧ signedRadonHurwitz 8 = 4 := by
  simp only [signedRadonHurwitz_def, TauCeti.adamsCliffordExp_def]; decide

/-- Bott-periodicity recurrence $r_{i+8} = r_i + 4$ for every integer $i \in \mathbb{Z}$
(`AlgebraicSpinors.tex` line 223). -/
theorem signedRadonHurwitz_add_eight (i : ℤ) :
    signedRadonHurwitz (i + 8) = signedRadonHurwitz i + 4 := by
  rcases le_or_gt 0 i with hi0 | hi0
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
    rw [show (n : ℤ) + 8 = ((n + 8 : ℕ) : ℤ) by omega, signedRadonHurwitz_natCast,
      signedRadonHurwitz_natCast, TauCeti.adamsCliffordExp_add_eight, Nat.cast_add, Nat.cast_ofNat]
  · rcases le_or_gt (-8) i with hi8 | hi8
    · obtain ⟨h_8, h_7, h_6, h_5, h_4, h_3, h_2, h_1, h0, h1, h2, h3, h4, h5, h6, h7, _⟩ :=
        signedRadonHurwitz_table_two
      interval_cases i <;> norm_num at * <;> omega
    · rcases eq_or_lt_of_le (Int.le_sub_one_of_lt hi8) with rfl | hi9
      · norm_num [signedRadonHurwitz_def, TauCeti.adamsCliffordExp_seven]
      · have h1 : ¬ (0 ≤ i + 8) := by omega
        have h2 : i + 8 ≠ -1 := by omega
        have h3 : ¬ (0 ≤ i) := by omega
        have h4 : i ≠ -1 := by omega
        rw [signedRadonHurwitz_def (i + 8), signedRadonHurwitz_def i]
        simp only [h1, h2, h3, h4, ↓reduceIte,
          show (-i - 2).toNat = (-(i + 8) - 2).toNat + 8 by omega,
          TauCeti.adamsCliffordExp_add_eight, Nat.cast_add, Nat.cast_ofNat]
        ring

/-- Inverse Bott-periodicity shift $r_{i-8} = r_i - 4$ for all $i \in \mathbb{Z}$. -/
theorem signedRadonHurwitz_sub_eight (i : ℤ) :
    signedRadonHurwitz (i - 8) = signedRadonHurwitz i - 4 := by
  have h := signedRadonHurwitz_add_eight (i - 8)
  rw [show i - 8 + 8 = i by omega] at h; omega

/-- Hyperbolic-plane shift: $k(p + 1, q + 1) = k(p, q) + 1$. -/
@[simp]
theorem idempotentFactorCount_add_one_add_one (p q : ℕ) :
    idempotentFactorCount (p + 1) (q + 1) = idempotentFactorCount p q + 1 := by
  rw [idempotentFactorCount_def, idempotentFactorCount_def,
    show ((q + 1 : ℕ) : ℤ) - ((p + 1 : ℕ) : ℤ) = (q : ℤ) - (p : ℤ) by omega]
  push_cast; ring

/-- Eightfold positive Bott shift: $k(p + 8, q) = k(p, q) + 4$. -/
@[simp]
theorem idempotentFactorCount_add_eight_left (p q : ℕ) :
    idempotentFactorCount (p + 8) q = idempotentFactorCount p q + 4 := by
  rw [idempotentFactorCount_def, idempotentFactorCount_def,
    show (q : ℤ) - ((p + 8 : ℕ) : ℤ) = (q : ℤ) - (p : ℤ) - 8 by omega,
    signedRadonHurwitz_sub_eight]; ring

/-- Eightfold negative Bott shift: $k(p, q + 8) = k(p, q) + 4$. -/
@[simp]
theorem idempotentFactorCount_add_eight_right (p q : ℕ) :
    idempotentFactorCount p (q + 8) = idempotentFactorCount p q + 4 := by
  rw [idempotentFactorCount_def, idempotentFactorCount_def,
    show ((q + 8 : ℕ) : ℤ) - (p : ℤ) = (q : ℤ) - (p : ℤ) + 8 by omega,
    signedRadonHurwitz_add_eight]; push_cast; ring

private lemma two_mul_idempotentFactorCount (p q : ℕ) :
    2 * idempotentFactorCount p q = (p : ℤ) + (q : ℤ) +
      ((TauCeti.realCliffordResidue p q : ℤ) -
        2 * signedRadonHurwitz (TauCeti.realCliffordResidue p q)) := by
  set r := ((q : ℤ) - (p : ℤ)) % 8
  have hmul : ∀ m : ℤ,
      (r + 8 * m) - 2 * signedRadonHurwitz (r + 8 * m) = r - 2 * signedRadonHurwitz r := by
    intro m; induction m using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [show r + 8 * ((m : ℤ) + 1) = (r + 8 * (m : ℤ)) + 8 by ring, signedRadonHurwitz_add_eight]
      linarith
    | pred m ih =>
      rw [show r + 8 * (-(m : ℤ) - 1) = (r + 8 * -(m : ℤ)) - 8 by ring,
        signedRadonHurwitz_sub_eight]; linarith
  have hper : ((q : ℤ) - (p : ℤ)) - 2 * signedRadonHurwitz ((q : ℤ) - (p : ℤ)) =
      r - 2 * signedRadonHurwitz r := by
    conv_lhs => rw [show (q : ℤ) - (p : ℤ) = r + 8 * (((q : ℤ) - (p : ℤ)) / 8) by dsimp [r]; omega]
    exact hmul _
  rw [show r = (TauCeti.realCliffordResidue p q : ℤ) by
    dsimp [r]; rw [TauCeti.realCliffordResidue_def]; omega] at hper
  rw [idempotentFactorCount_def]; linarith

private lemma two_mul_idempotentFactorCount_bounds (p q : ℕ) :
    0 ≤ 2 * idempotentFactorCount p q ∧ 2 * idempotentFactorCount p q ≤ 2 * ((p : ℤ) + q) := by
  have h2 := two_mul_idempotentFactorCount p q
  have hlt := TauCeti.realCliffordResidue_lt_eight p q
  have hdef := TauCeti.realCliffordResidue_def p q
  obtain ⟨_, _, _, _, _, _, _, _, h0, h1, h2t, h3, h4, h5, h6, h7, _⟩ :=
    signedRadonHurwitz_table_two
  rcases hres : TauCeti.realCliffordResidue p q with _ | _ | _ | _ | _ | _ | _ | _ | n
  all_goals rw [hres] at h2 hlt hdef; norm_num [h0, h1, h2t, h3, h4, h5, h6, h7] at h2; omega

/-- The number of commuting blade factors $k = q - r_{q-p}$ is nonnegative for all $(p, q)$. -/
theorem idempotentFactorCount_nonneg (p q : ℕ) : 0 ≤ idempotentFactorCount p q :=
  by have := (two_mul_idempotentFactorCount_bounds p q).1; omega

/-- The number of commuting blade factors satisfies $k = q - r_{q-p} \le p + q$ for all
$(p, q)$. -/
theorem idempotentFactorCount_le_add (p q : ℕ) : idempotentFactorCount p q ≤ (p + q : ℤ) :=
  by have := (two_mul_idempotentFactorCount_bounds p q).2; omega

/-- Section V.B semisimple signature criterion (`AlgebraicSpinors.tex` lines 649–650): a real
Clifford algebra $Cl_{p,q}$ lies in the two-block semisimple Bott classes ($q - p \equiv 3, 7
\pmod{8}$) if and only if $p - q \equiv 1 \pmod{4}$. -/
theorem realClifford_semisimple_residue_iff (p q : ℕ) :
    ((p : ℤ) - (q : ℤ)) ≡ 1 [ZMOD 4] ↔
      TauCeti.realCliffordResidue p q = 3 ∨ TauCeti.realCliffordResidue p q = 7 := by
  rw [Int.ModEq, TauCeti.realCliffordResidue_def]; omega

/-! ### Canonical commuting blade families and scalar-trace cube identity -/

private lemma two_mul_choose2 (n : ℕ) :
    (2 : ℤ) * ((n * (n - 1) / 2 : ℕ) : ℤ) = n * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ r =>
      have hdiv : (r + 2) * (r + 1) / 2 = (r + 1) * r / 2 + (r + 1) := by
        rw [show (r + 2) * (r + 1) = (r + 1) * r + 2 * (r + 1) by ring,
          Nat.add_mul_div_left _ _ (by decide)]
      simp only [Nat.add_sub_cancel] at ih ⊢; rw [hdiv]; push_cast at ih ⊢; linarith

private lemma neg_one_pow_eq_of_mod_two_eq {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  have hred : ∀ n : ℕ, (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n % 2) := fun n ↦ by
    conv_lhs => rw [← Nat.mod_add_div n 2]
    rw [pow_add, pow_mul]; norm_num
  rw [hred a, hred b, h]

private lemma prod_realCliffordWeight_eq_neg_one_pow (p q : ℕ) (s : Finset (Fin (p + q))) :
    (∏ i ∈ s, TauCeti.realCliffordWeight p q i) =
      (-1 : ℝ) ^ (s.filter fun i : Fin (p + q) ↦ p ≤ i.val).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, ih, Finset.filter_insert]
    rcases lt_or_ge a.val p with hap | hap
    · simp [TauCeti.realCliffordWeight_of_lt hap, not_le_of_gt hap]
    · have hna : a ∉ s.filter fun i : Fin (p + q) ↦ p ≤ i.val :=
        fun h ↦ has (Finset.mem_filter.mp h).1
      rw [TauCeti.realCliffordWeight_of_le hap]
      simp [hap, Finset.card_insert_of_notMem hna, pow_succ, mul_comm]

private lemma realBlade_mul_self_eq_one_of_mod {p q : ℕ} {s : Finset (Fin (p + q))}
    (h : (s.card * (s.card - 1) / 2 + (s.filter fun i : Fin (p + q) ↦ p ≤ i.val).card) % 2 = 0) :
    realBlade p q s * realBlade p q s = 1 := by
  have hortho := CliffordAlgebra.scalarTrace_reverse_basis_mul_basis
    (TauCeti.isOrthoᵢ_associated_realCliffordForm p q) s s
  simp only [↓reduceIte, ← realBlade_def, reverse_realBlade, smul_mul_assoc, map_smul,
    realBlade_mul_realBlade, symmDiff_self, Finset.bot_eq_empty, scalarTrace_realBlade,
    smul_eq_mul, mul_one] at hortho
  have hprod : (∏ x ∈ s, TauCeti.realCliffordForm p q (Pi.basisFun ℝ (Fin (p + q)) x)) =
      (-1 : ℝ) ^ (s.filter fun i : Fin (p + q) ↦ p ≤ i.val).card := by
    rw [← prod_realCliffordWeight_eq_neg_one_pow]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Pi.basisFun_apply, TauCeti.realCliffordForm_apply_single, one_pow, mul_one]
  rw [hprod] at hortho
  have hm := congrArg (((-1 : ℝ) ^ (s.card * (s.card - 1) / 2)) * ·) hortho
  rw [← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow ⟨_, two_mul _⟩, one_mul,
    ← pow_add] at hm
  rw [realBlade_mul_realBlade, symmDiff_self, Finset.bot_eq_empty, realBlade_empty, hm,
    neg_one_pow_eq_of_mod_two_eq (h.trans (Nat.zero_mod 2).symm), pow_zero, one_smul]

private lemma commute_realBlade_of_mod {p q : ℕ} {s t : Finset (Fin (p + q))}
    (h : (s.card * t.card + (s ∩ t).card) % 2 = 0) :
    Commute (realBlade p q s) (realBlade p q t) := by
  set cs := s.card * (s.card - 1) / 2
  set ct := t.card * (t.card - 1) / 2
  set cd := (s ∆ t).card * ((s ∆ t).card - 1) / 2
  have hcard : (s ∆ t).card + 2 * (s ∩ t).card = s.card + t.card := by
    have h1 := Finset.card_union_add_card_inter s t
    have h2 : s ∪ t = (s ∆ t) ∪ (s ∩ t) := by
      ext x; simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]; tauto
    have hdisj : Disjoint (s ∆ t) (s ∩ t) := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [Finset.mem_symmDiff, Finset.mem_inter] at hx1 hx2; tauto
    rw [h2, Finset.card_union_of_disjoint hdisj] at h1; omega
  have hmod : (ct + cs) % 2 = cd % 2 := by
    have hcs := two_mul_choose2 s.card; have hct := two_mul_choose2 t.card
    have hcd := two_mul_choose2 (s ∆ t).card
    rw [show ((s ∆ t).card : ℤ) = (s.card : ℤ) + t.card - 2 * (s ∩ t).card by omega] at hcd
    have hquad : (2 : ℤ) * ((cs : ℤ) + ct + cd - ((s.card : ℤ) * t.card + (s ∩ t).card)) =
        4 * ((cs : ℤ) + ct - (s ∩ t).card * ((s.card : ℤ) + t.card - (s ∩ t).card)) := by
      have hid : (s.card : ℤ) * ((s.card : ℤ) - 1) + t.card * ((t.card : ℤ) - 1) +
          ((s.card : ℤ) + t.card - 2 * (s ∩ t).card) *
            ((s.card : ℤ) + t.card - 2 * (s ∩ t).card - 1) -
          2 * ((s.card : ℤ) * t.card + (s ∩ t).card) =
          2 * ((s.card : ℤ) * ((s.card : ℤ) - 1) + t.card * ((t.card : ℤ) - 1)) -
            4 * (s ∩ t).card * ((s.card : ℤ) + t.card - (s ∩ t).card) := by ring
      linarith
    omega
  have hrev1 : CliffordAlgebra.reverse (realBlade p q s * realBlade p q t) =
      (-1 : ℝ) ^ (ct + cs) • (realBlade p q t * realBlade p q s) := by
    rw [CliffordAlgebra.reverse.map_mul, reverse_realBlade, reverse_realBlade, smul_mul_smul_comm,
      ← pow_add]
  have hrev2 : CliffordAlgebra.reverse (realBlade p q s * realBlade p q t) =
      (-1 : ℝ) ^ cd • (realBlade p q s * realBlade p q t) := by
    rw [realBlade_mul_realBlade, map_smul, reverse_realBlade, smul_comm]
  rw [neg_one_pow_eq_of_mod_two_eq hmod] at hrev1
  have hsmul := congrArg (((-1 : ℝ) ^ cd) • ·) (hrev1.symm.trans hrev2)
  rw [Commute, SemiconjBy]
  simpa only [smul_smul, ← pow_add, ← two_mul, Even.neg_one_pow ⟨_, two_mul _⟩, one_smul]
    using hsmul.symm

private def GoodBladeFamily (p q k : ℕ) (T : Fin k → Finset (Fin (p + q))) : Prop :=
  (∀ i : Fin k, ((T i).card * ((T i).card - 1) / 2 +
      ((T i).filter fun a : Fin (p + q) ↦ p ≤ a.val).card) % 2 = 0) ∧
    (∀ i j : Fin k, ((T i).card * (T j).card + (T i ∩ T j).card) % 2 = 0) ∧
    (∀ i : Fin k, ∃ x ∈ T i, ∀ j : Fin k, j < i → x ∉ T j)

private lemma exists_goodBladeFamily_congr {p₁ q₁ k₁ p₂ q₂ k₂ : ℕ}
    (hp : p₁ = p₂) (hq : q₁ = q₂) (hk : k₁ = k₂)
    (h : ∃ T, GoodBladeFamily p₁ q₁ k₁ T) : ∃ T, GoodBladeFamily p₂ q₂ k₂ T := by
  subst hp; subst hq; subst hk; exact h

private def embLeft (p₁ q₁ p₂ q₂ : ℕ) : Fin (p₁ + q₁) ↪ Fin ((p₁ + p₂) + (q₁ + q₂)) where
  toFun i := ⟨if i.val < p₁ then i.val else (p₁ + p₂) + (i.val - p₁), by split_ifs <;> omega⟩
  inj' i j hij := by ext; have h := congrArg Fin.val hij; dsimp only at h; split_ifs at h <;> omega

private def embRight (p₁ q₁ p₂ q₂ : ℕ) : Fin (p₂ + q₂) ↪ Fin ((p₁ + p₂) + (q₁ + q₂)) where
  toFun i := ⟨if i.val < p₂ then p₁ + i.val else (p₁ + p₂) + q₁ + (i.val - p₂),
    by split_ifs <;> omega⟩
  inj' i j hij := by ext; have h := congrArg Fin.val hij; dsimp only at h; split_ifs at h <;> omega

private lemma embLeft_ne_embRight (p₁ q₁ p₂ q₂ : ℕ) (i : Fin (p₁ + q₁)) (j : Fin (p₂ + q₂)) :
    embLeft p₁ q₁ p₂ q₂ i ≠ embRight p₁ q₁ p₂ q₂ j := by
  intro h; have hv := congrArg Fin.val h
  change (if i.val < p₁ then i.val else (p₁ + p₂) + (i.val - p₁)) =
    (if j.val < p₂ then p₁ + j.val else (p₁ + p₂) + q₁ + (j.val - p₂)) at hv
  split_ifs at hv <;> omega

private lemma goodBladeFamily_combine {p₁ q₁ k₁ p₂ q₂ k₂ : ℕ}
    {T₁ : Fin k₁ → Finset (Fin (p₁ + q₁))} {T₂ : Fin k₂ → Finset (Fin (p₂ + q₂))}
    (h₁ : GoodBladeFamily p₁ q₁ k₁ T₁) (h₂ : GoodBladeFamily p₂ q₂ k₂ T₂)
    (heven₂ : ∀ j : Fin k₂, (T₂ j).card % 2 = 0) :
    ∃ T : Fin (k₁ + k₂) → Finset (Fin ((p₁ + p₂) + (q₁ + q₂))),
      GoodBladeFamily (p₁ + p₂) (q₁ + q₂) (k₁ + k₂) T := by
  obtain ⟨hsq₁, hcomm₁, hpiv₁⟩ := h₁; obtain ⟨hsq₂, hcomm₂, hpiv₂⟩ := h₂
  let T : Fin (k₁ + k₂) → Finset (Fin ((p₁ + p₂) + (q₁ + q₂))) :=
    fun idx ↦ idx.addCases (fun i ↦ (T₁ i).map (embLeft p₁ q₁ p₂ q₂))
      (fun j ↦ (T₂ j).map (embRight p₁ q₁ p₂ q₂))
  have hdisj : ∀ (i : Fin k₁) (j : Fin k₂),
      ((T₁ i).map (embLeft p₁ q₁ p₂ q₂)) ∩ ((T₂ j).map (embRight p₁ q₁ p₂ q₂)) = ∅ := by
    intro i j; ext x; simp only [Finset.mem_inter, Finset.mem_map, Finset.notMem_empty,
      iff_false, not_and]
    rintro ⟨a, _, rfl⟩ ⟨b, _, hb⟩; exact embLeft_ne_embRight _ _ _ _ a b hb.symm
  have hnegL : ∀ i : Fin (p₁ + q₁), p₁ + p₂ ≤ (embLeft p₁ q₁ p₂ q₂ i).val ↔ p₁ ≤ i.val := fun i ↦ by
    change p₁ + p₂ ≤ (if i.val < p₁ then i.val else (p₁ + p₂) + (i.val - p₁)) ↔ p₁ ≤ i.val
    split_ifs <;> omega
  have hnegR : ∀ i : Fin (p₂ + q₂),
      p₁ + p₂ ≤ (embRight p₁ q₁ p₂ q₂ i).val ↔ p₂ ≤ i.val := fun i ↦ by
    change p₁ + p₂ ≤
      (if i.val < p₂ then p₁ + i.val else (p₁ + p₂) + q₁ + (i.val - p₂)) ↔ p₂ ≤ i.val
    split_ifs <;> omega
  refine ⟨T, fun idx ↦ ?_, fun i₁ i₂ ↦ ?_, fun idx ↦ ?_⟩
  · induction idx using Fin.addCases with
    | left i =>
      simpa only [T, Fin.addCases_left, Finset.card_map, Finset.filter_map, Function.comp_def,
        hnegL] using hsq₁ i
    | right j =>
      simpa only [T, Fin.addCases_right, Finset.card_map, Finset.filter_map, Function.comp_def,
        hnegR] using hsq₂ j
  · induction i₁ using Fin.addCases with
    | left a₁ =>
      induction i₂ using Fin.addCases with
      | left a₂ =>
        simpa only [T, Fin.addCases_left, ← Finset.map_inter, Finset.card_map] using
          hcomm₁ a₁ a₂
      | right b₂ =>
        simp only [T, Fin.addCases_left, Fin.addCases_right, hdisj a₁ b₂, Finset.card_empty,
          Finset.card_map, add_zero, Nat.mul_mod, heven₂ b₂, mul_zero, Nat.zero_mod]
    | right b₁ =>
      induction i₂ using Fin.addCases with
      | left a₂ =>
        simp only [T, Fin.addCases_left, Fin.addCases_right, Finset.inter_comm, hdisj a₂ b₁,
          Finset.card_empty, Finset.card_map, add_zero, Nat.mul_mod, heven₂ b₁, zero_mul,
          Nat.zero_mod]
      | right b₂ =>
        simpa only [T, Fin.addCases_right, ← Finset.map_inter, Finset.card_map] using
          hcomm₂ b₁ b₂
  · induction idx using Fin.addCases with
    | left i =>
      obtain ⟨x, hxi, hxlt⟩ := hpiv₁ i
      refine ⟨embLeft p₁ q₁ p₂ q₂ x, by simp [T, hxi], fun idx' hlt ↦ ?_⟩
      induction idx' using Fin.addCases with
      | left i' =>
        dsimp only [T]
        rw [Fin.addCases_left, Finset.mem_map]
        rintro ⟨a, ha, heq⟩
        have ha' : a = x := (embLeft p₁ q₁ p₂ q₂).injective heq
        subst ha'
        exact hxlt i' (by rw [Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd] at hlt; exact hlt) ha
      | right j' =>
        exfalso; simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hlt; omega
    | right j =>
      obtain ⟨y, hyj, hylt⟩ := hpiv₂ j
      refine ⟨embRight p₁ q₁ p₂ q₂ y, by simp [T, hyj], fun idx' hlt ↦ ?_⟩
      induction idx' using Fin.addCases with
      | left i' =>
        dsimp only [T]; rw [Fin.addCases_left, Finset.mem_map]
        rintro ⟨a, _, ha⟩; exact embLeft_ne_embRight _ _ _ _ a y ha
      | right j' =>
        dsimp only [T]
        rw [Fin.addCases_right, Finset.mem_map]
        rintro ⟨a, ha, heq⟩
        have ha' : a = y := (embRight p₁ q₁ p₂ q₂).injective heq
        subst ha'
        exact hylt j'
          (by rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hlt; omega) ha

private lemma exists_goodBladeFamily (p q : ℕ) :
    ∃ T : Fin (idempotentFactorCount p q).toNat → Finset (Fin (p + q)),
      GoodBladeFamily p q (idempotentFactorCount p q).toNat T := by
  let ham : Fin 4 → Finset (Fin 8) := ![{0, 1, 2, 3}, {0, 1, 4, 5}, {0, 2, 4, 6}, {1, 2, 4, 7}]
  have h8p : GoodBladeFamily 8 0 4 ham ∧ ∀ i, (ham i).card % 2 = 0 := by
    unfold GoodBladeFamily; decide
  have h8n : GoodBladeFamily 0 8 4 ham ∧ ∀ i, (ham i).card % 2 = 0 := by
    unfold GoodBladeFamily; decide
  have h11 : GoodBladeFamily 1 1 1 ![(({0, 1} : Finset (Fin 2)))] ∧
      ∀ i : Fin 1, (![(({0, 1} : Finset (Fin 2)))] i).card % 2 = 0 := by
    unfold GoodBladeFamily; decide
  obtain ⟨_, h_7, h_6, h_5, h_4, h_3, h_2, h_1, h0, h1, h2, h3, h4, h5, h6, h7, _⟩ :=
    signedRadonHurwitz_table_two
  have hpos₀ : ∀ r < 8, ∃ T, GoodBladeFamily r 0 (idempotentFactorCount r 0).toNat T :=
    fun r hr ↦ by
    interval_cases r
    · have hk : (idempotentFactorCount 0 0).toNat = 0 := by
        rw [idempotentFactorCount_def]; norm_num [h0]
      rw [hk]; let T : Fin 0 → Finset (Fin 0) := Fin.elim0
      exact ⟨T, by unfold GoodBladeFamily; decide⟩
    · have hk : (idempotentFactorCount 1 0).toNat = 1 := by
        rw [idempotentFactorCount_def]; norm_num [h_1]
      rw [hk]; let T : Fin 1 → Finset (Fin 1) := ![{0}]
      exact ⟨T, by unfold GoodBladeFamily; decide⟩
    · have hk : (idempotentFactorCount 2 0).toNat = 1 := by
        rw [idempotentFactorCount_def]; norm_num [h_2]
      rw [hk]; let T : Fin 1 → Finset (Fin 2) := ![{0}]
      exact ⟨T, by unfold GoodBladeFamily; decide⟩
    · have hk : (idempotentFactorCount 3 0).toNat = 1 := by
        rw [idempotentFactorCount_def]; norm_num [h_3]
      rw [hk]; let T : Fin 1 → Finset (Fin 3) := ![{0}]
      exact ⟨T, by unfold GoodBladeFamily; decide⟩
    · have hk : (idempotentFactorCount 4 0).toNat = 1 := by
        rw [idempotentFactorCount_def]; norm_num [h_4]
      rw [hk]; let T : Fin 1 → Finset (Fin 4) := ![{0}]
      exact ⟨T, by unfold GoodBladeFamily; decide⟩
    · have hk : (idempotentFactorCount 5 0).toNat = 2 := by
        rw [idempotentFactorCount_def]; norm_num [h_5]
      rw [hk]; let T : Fin 2 → Finset (Fin 5) := ![{0}, {1, 2, 3, 4}]
      exact ⟨T, by unfold GoodBladeFamily; decide⟩
    · have hk : (idempotentFactorCount 6 0).toNat = 2 := by
        rw [idempotentFactorCount_def]; norm_num [h_6]
      rw [hk]; let T : Fin 2 → Finset (Fin 6) := ![{0}, {1, 2, 3, 4}]
      exact ⟨T, by unfold GoodBladeFamily; decide⟩
    · have hk : (idempotentFactorCount 7 0).toNat = 3 := by
        rw [idempotentFactorCount_def]; norm_num [h_7]
      rw [hk]; let T : Fin 3 → Finset (Fin 7) := ![{0, 1, 2, 3}, {0, 1, 4, 5}, {0, 2, 4, 6}]
      exact ⟨T, by unfold GoodBladeFamily; decide⟩
  have hneg₀ : ∀ r < 8, ∃ T, GoodBladeFamily 0 r (idempotentFactorCount 0 r).toNat T :=
    fun r hr ↦ by
    interval_cases r
    · have hk : (idempotentFactorCount 0 0).toNat = 0 := by
        rw [idempotentFactorCount_def]; norm_num [h0]
      rw [hk]; let T : Fin 0 → Finset (Fin 0) := Fin.elim0
      exact ⟨T, by unfold GoodBladeFamily; decide⟩
    · have hk : (idempotentFactorCount 0 1).toNat = 0 := by
        rw [idempotentFactorCount_def]; norm_num [h1]
      rw [hk]; let T : Fin 0 → Finset (Fin 1) := Fin.elim0
      exact ⟨T, by unfold GoodBladeFamily; decide⟩
    · have hk : (idempotentFactorCount 0 2).toNat = 0 := by
        rw [idempotentFactorCount_def]; norm_num [h2]
      rw [hk]; let T : Fin 0 → Finset (Fin 2) := Fin.elim0
      exact ⟨T, by unfold GoodBladeFamily; decide⟩
    · have hk : (idempotentFactorCount 0 3).toNat = 1 := by
        rw [idempotentFactorCount_def]; norm_num [h3]
      rw [hk]; let T : Fin 1 → Finset (Fin 3) := ![{0, 1, 2}]
      exact ⟨T, by unfold GoodBladeFamily; decide⟩
    · have hk : (idempotentFactorCount 0 4).toNat = 1 := by
        rw [idempotentFactorCount_def]; norm_num [h4]
      rw [hk]; let T : Fin 1 → Finset (Fin 4) := ![{0, 1, 2}]
      exact ⟨T, by unfold GoodBladeFamily; decide⟩
    · have hk : (idempotentFactorCount 0 5).toNat = 2 := by
        rw [idempotentFactorCount_def]; norm_num [h5]
      rw [hk]; let T : Fin 2 → Finset (Fin 5) := ![{0, 1, 2}, {0, 3, 4}]
      exact ⟨T, by unfold GoodBladeFamily; decide⟩
    · have hk : (idempotentFactorCount 0 6).toNat = 3 := by
        rw [idempotentFactorCount_def]; norm_num [h6]
      rw [hk]; let T : Fin 3 → Finset (Fin 6) := ![{0, 1, 2}, {0, 3, 4}, {1, 3, 5}]
      exact ⟨T, by unfold GoodBladeFamily; decide⟩
    · have hk : (idempotentFactorCount 0 7).toNat = 4 := by
        rw [idempotentFactorCount_def]; norm_num [h7]
      rw [hk]; let T : Fin 4 → Finset (Fin 7) := ![{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {1, 4, 6}]
      exact ⟨T, by unfold GoodBladeFamily; decide⟩
  have hpos : ∀ n : ℕ, ∃ T, GoodBladeFamily n 0 (idempotentFactorCount n 0).toNat T := fun n ↦ by
    have hstep : ∀ d : ℕ, ∃ T, GoodBladeFamily (n % 8 + 8 * d) 0
        (idempotentFactorCount (n % 8 + 8 * d) 0).toNat T := fun d ↦ by
      induction d with
      | zero => simpa using hpos₀ (n % 8) (Nat.mod_lt n (by decide))
      | succ d ih =>
        obtain ⟨T₀, hT₀⟩ := ih
        have hnn := idempotentFactorCount_nonneg (n % 8 + 8 * d) 0
        have hsh : idempotentFactorCount (n % 8 + 8 * (d + 1)) 0 =
            idempotentFactorCount (n % 8 + 8 * d) 0 + 4 := by
          rw [show n % 8 + 8 * (d + 1) = (n % 8 + 8 * d) + 8 by omega]
          exact idempotentFactorCount_add_eight_left (n % 8 + 8 * d) 0
        exact exists_goodBladeFamily_congr (by omega) rfl (by omega)
          (goodBladeFamily_combine hT₀ h8p.1 h8p.2)
    have hd := hstep (n / 8); rwa [Nat.mod_add_div n 8] at hd
  have hneg : ∀ n : ℕ, ∃ T, GoodBladeFamily 0 n (idempotentFactorCount 0 n).toNat T := fun n ↦ by
    have hstep : ∀ d : ℕ, ∃ T, GoodBladeFamily 0 (n % 8 + 8 * d)
        (idempotentFactorCount 0 (n % 8 + 8 * d)).toNat T := fun d ↦ by
      induction d with
      | zero => simpa using hneg₀ (n % 8) (Nat.mod_lt n (by decide))
      | succ d ih =>
        obtain ⟨T₀, hT₀⟩ := ih
        have hnn := idempotentFactorCount_nonneg 0 (n % 8 + 8 * d)
        have hsh : idempotentFactorCount 0 (n % 8 + 8 * (d + 1)) =
            idempotentFactorCount 0 (n % 8 + 8 * d) + 4 := by
          rw [show n % 8 + 8 * (d + 1) = (n % 8 + 8 * d) + 8 by omega]
          exact idempotentFactorCount_add_eight_right 0 (n % 8 + 8 * d)
        exact exists_goodBladeFamily_congr rfl (by omega) (by omega)
          (goodBladeFamily_combine hT₀ h8n.1 h8n.2)
    have hd := hstep (n / 8); rwa [Nat.mod_add_div n 8] at hd
  have hpairs : ∀ p₀ q₀ : ℕ,
      (∃ T, GoodBladeFamily p₀ q₀ (idempotentFactorCount p₀ q₀).toNat T) →
      ∀ m : ℕ, ∃ T, GoodBladeFamily (p₀ + m) (q₀ + m)
        (idempotentFactorCount (p₀ + m) (q₀ + m)).toNat T := fun p₀ q₀ hbase m ↦ by
    induction m with
    | zero => simpa using hbase
    | succ m ih =>
      obtain ⟨T₀, hT₀⟩ := ih
      have hnn := idempotentFactorCount_nonneg (p₀ + m) (q₀ + m)
      have hsh : idempotentFactorCount (p₀ + (m + 1)) (q₀ + (m + 1)) =
          idempotentFactorCount (p₀ + m) (q₀ + m) + 1 := by
        rw [show p₀ + (m + 1) = (p₀ + m) + 1 by omega, show q₀ + (m + 1) = (q₀ + m) + 1 by omega]
        exact idempotentFactorCount_add_one_add_one (p₀ + m) (q₀ + m)
      exact exists_goodBladeFamily_congr (by omega) (by omega) (by omega)
        (goodBladeFamily_combine hT₀ h11.1 h11.2)
  rcases le_or_gt q p with hqp | hqp
  · have h := hpairs (p - q) 0 (hpos (p - q)) q; rwa [Nat.sub_add_cancel hqp, Nat.zero_add] at h
  · have h := hpairs 0 (q - p) (hneg (q - p)) p; rwa [Nat.zero_add, Nat.sub_add_cancel hqp.le] at h

private lemma finRange_succ_last (m : ℕ) :
    List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    conv_lhs => rw [List.finRange_succ, ih, List.map_append, List.map_map, List.map_singleton,
      Fin.succ_last]
    conv_rhs => rw [List.finRange_succ, List.map_cons, Fin.castSucc_zero, List.cons_append]
    congr 1; congr 1; rw [List.map_map]
    exact List.map_congr_left fun x _ ↦ Fin.succ_castSucc x

private lemma involutionCube_snoc {R : Type*} [Ring R] [Invertible (2 : R)] {m : ℕ}
    (u : Fin (m + 1) → R) (ε : Fin (m + 1) → Bool) :
    involutionCube u ε = involutionCube (fun j ↦ u j.castSucc) (fun j ↦ ε j.castSucc) *
      involutionFactor (u (Fin.last m)) (ε (Fin.last m)) := by
  rw [involutionCube_def, involutionCube_def, finRange_succ_last, List.map_append, List.prod_append,
    List.map_map]; simp [Function.comp_def]

private lemma span_and_scalarTrace_involutionCube {p q : ℕ} :
    ∀ {k : ℕ} (T : Fin k → Finset (Fin (p + q))) (ε : Fin k → Bool),
      (∀ i : Fin k, ∃ x ∈ T i, ∀ j : Fin k, j < i → x ∉ T j) →
      involutionCube (fun j ↦ realBlade p q (T j)) ε ∈
        Submodule.span ℝ (realBlade p q '' {s | s ⊆ Finset.univ.biUnion T}) ∧
      CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q)
        (involutionCube (fun j ↦ realBlade p q (T j)) ε) = (2 : ℝ)⁻¹ ^ k
  | 0, _, _, _ =>
    ⟨by rw [involutionCube_zero, ← realBlade_empty p q]
        exact Submodule.subset_span ⟨∅, Finset.empty_subset _, rfl⟩,
     by rw [involutionCube_zero, pow_zero, ← realBlade_empty p q, scalarTrace_realBlade]; simp⟩
  | m + 1, T, ε, hpiv => by
    obtain ⟨hmem, htr⟩ := span_and_scalarTrace_involutionCube (fun j ↦ T j.castSucc)
      (fun j ↦ ε j.castSucc) fun i ↦ by
        obtain ⟨x, hxi, hxlt⟩ := hpiv i.castSucc
        exact ⟨x, hxi, fun j hj ↦ hxlt j.castSucc (by simpa using hj)⟩
    set U₀ : Finset (Fin (p + q)) := Finset.univ.biUnion fun j : Fin m ↦ T j.castSucc
    set U₁ : Finset (Fin (p + q)) := Finset.univ.biUnion T
    set P₀ : RealCl p q :=
      involutionCube (fun j : Fin m ↦ realBlade p q (T j.castSucc)) (fun j ↦ ε j.castSucc)
    have hU₀_sub : U₀ ⊆ U₁ := fun x hx ↦ by
      obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨j.castSucc, Finset.mem_univ _, hxj⟩
    have hlast_sub : T (Fin.last m) ⊆ U₁ := fun x hx ↦
      Finset.mem_biUnion.mpr ⟨Fin.last m, Finset.mem_univ _, hx⟩
    obtain ⟨xpiv, hxpiv, hxpiv_lt⟩ := hpiv (Fin.last m)
    have hxpiv_not : xpiv ∉ U₀ := fun hx ↦ by
      obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
      exact hxpiv_lt j.castSucc (Fin.castSucc_lt_last j) hxj
    have hmul : ∀ y ∈ Submodule.span ℝ (realBlade p q '' {s | s ⊆ U₀}),
        y * realBlade p q (T (Fin.last m)) ∈ Submodule.span ℝ (realBlade p q '' {s | s ⊆ U₁}) ∧
          CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q)
            (y * realBlade p q (T (Fin.last m))) = 0 := by
      intro y hy; induction hy using Submodule.span_induction with
      | mem _ hz =>
        obtain ⟨s, hs, rfl⟩ := hz; rw [realBlade_mul_realBlade]
        have hs_sub := Finset.symmDiff_subset_union.trans
          (Finset.union_subset (hs.trans hU₀_sub) hlast_sub)
        have hs_ne : s ∆ T (Fin.last m) ≠ ∅ := fun he ↦ Finset.notMem_empty xpiv
          (he ▸ Finset.mem_symmDiff.mpr (Or.inr ⟨hxpiv, fun hxs ↦ hxpiv_not (hs hxs)⟩))
        refine ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hs_sub, rfl⟩), ?_⟩
        rw [map_smul, scalarTrace_realBlade, ite_eq_right_iff.mpr fun h ↦ absurd h hs_ne, smul_zero]
      | zero => simp
      | add _ _ _ _ ha hb =>
        rw [add_mul, map_add, ha.2, hb.2, add_zero]; exact ⟨Submodule.add_mem _ ha.1 hb.1, rfl⟩
      | smul c _ _ ha =>
        rw [smul_mul_assoc, map_smul, ha.2, smul_zero]; exact ⟨Submodule.smul_mem _ c ha.1, rfl⟩
    have hfac : P₀ * involutionFactor (realBlade p q (T (Fin.last m))) (ε (Fin.last m)) =
        (2 : ℝ)⁻¹ • P₀ + ((2 : ℝ)⁻¹ * if ε (Fin.last m) then (1 : ℝ) else -1) •
          (P₀ * realBlade p q (T (Fin.last m))) := by
      cases ε (Fin.last m)
      · simp only [involutionFactor_false, invOf_two_realCl, Bool.false_eq_true, ↓reduceIte,
          mul_neg, mul_one, neg_smul]
        rw [← Algebra.smul_def, mul_smul_comm, mul_sub, mul_one, smul_sub, sub_eq_add_neg]
      · simp only [involutionFactor_true, invOf_two_realCl, ↓reduceIte, mul_one]
        rw [← Algebra.smul_def, mul_smul_comm, mul_add, mul_one, smul_add]
    have hcube : involutionCube (fun j ↦ realBlade p q (T j)) ε =
        P₀ * involutionFactor (realBlade p q (T (Fin.last m))) (ε (Fin.last m)) :=
      involutionCube_snoc _ _
    have hsub_set : ({s : Finset (Fin (p + q)) | s ⊆ U₀} : Set _) ⊆ {s | s ⊆ U₁} :=
      fun _ hs ↦ hs.trans hU₀_sub
    have hmono := Submodule.span_mono (R := ℝ) (Set.image_mono (f := realBlade p q) hsub_set)
    rw [hcube, hfac]
    refine ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ (hmono hmem))
      (Submodule.smul_mem _ _ (hmul P₀ hmem).1), ?_⟩
    rw [map_add, map_smul, map_smul, htr, (hmul P₀ hmem).2, smul_eq_mul, smul_zero, add_zero,
      pow_succ']

/-! ### Division-ring matrix minimal left ideals, corners, and the general $(p, q)$ theorem -/

private lemma colMat_mul_apply {d : ℕ} {D : Type*} [Semiring D] (r₀ : Fin d) (w : Fin d → D)
    (M : Matrix (Fin d) (Fin d) D) (u c : Fin d) :
    (colMat r₀ w * M) u c = w u * M r₀ c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single r₀]
  · simp
  · intro k _ hkr; simp [hkr]
  · intro hr; exact absurd (Finset.mem_univ r₀) hr

private def matrixColOrbitMap {d : ℕ} {D : Type*} [DivisionRing D] [Algebra ℝ D]
    {J : Ideal (Matrix (Fin d) (Fin d) D)} {x : Matrix (Fin d) (Fin d) D} (hxJ : x ∈ J)
    (r₀ c₀ : Fin d) : (Fin d → D) →ₗ[ℝ] J.restrictScalars ℝ where
  toFun v := ⟨colMat r₀ (fun u ↦ v u * (x r₀ c₀)⁻¹) * x, J.smul_mem _ hxJ⟩
  map_add' v₁ v₂ := by ext u c; simp [colMat_mul_apply, add_mul]
  map_smul' a v := by ext u c; simp [colMat_mul_apply]

private lemma finrank_matrix_ideal_ge {d : ℕ} {D : Type*} [DivisionRing D] [Algebra ℝ D]
    [FiniteDimensional ℝ D] {J : Ideal (Matrix (Fin d) (Fin d) D)} (hJ : J ≠ ⊥) :
    d * Module.finrank ℝ D ≤ Module.finrank ℝ J := by
  obtain ⟨x, hxJ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  have ⟨r₀, c₀, hrc⟩ : ∃ r₀ c₀ : Fin d, x r₀ c₀ ≠ 0 := by
    by_contra! hall; exact hx0 (Matrix.ext fun r c ↦ hall r c)
  have hinj : Function.Injective (matrixColOrbitMap hxJ r₀ c₀) := fun v₁ v₂ h ↦ by
    ext u; have huc := congrFun (congrFun (congrArg Subtype.val h) u) c₀
    simpa [matrixColOrbitMap, colMat_mul_apply, mul_assoc, inv_mul_cancel₀ hrc] using huc
  have hdom : Module.finrank ℝ (Fin d → D) = d * Module.finrank ℝ D := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  rw [← hdom]; exact LinearMap.finrank_le_finrank_of_injective hinj

private lemma matrix_minimal_and_corner_of_finrank {d : ℕ} {D : Type*} [DivisionRing D]
    [Algebra ℝ D] [FiniteDimensional ℝ D] (hd : 0 < d) {M : Matrix (Fin d) (Fin d) D}
    (hM : IsIdempotentElem M)
    (hdim : Module.finrank ℝ (Ideal.span {M} : Ideal (Matrix (Fin d) (Fin d) D)) =
      d * Module.finrank ℝ D) :
    TauCeti.IsPrimitiveIdempotent M ∧
      IsSimpleModule (Matrix (Fin d) (Fin d) D)
        (Ideal.span {M} : Ideal (Matrix (Fin d) (Fin d) D)) ∧
      Nonempty (hM.Corner ≃+* D) := by
  set I : Ideal (Matrix (Fin d) (Fin d) D) := Ideal.span {M}
  have hdD_pos : 0 < d * Module.finrank ℝ D := Nat.mul_pos hd Module.finrank_pos
  have hI_ne : I ≠ ⊥ := fun hb ↦ by
    have h0 : Module.finrank ℝ (I.restrictScalars ℝ) = 0 := by
      rw [hb, Submodule.restrictScalars_bot, finrank_bot]
    exact absurd (hdim.symm.trans h0) (Nat.ne_of_gt hdD_pos)
  have hM_ne : M ≠ 0 := fun h0 ↦ hI_ne (by subst h0; exact Ideal.span_singleton_eq_bot.mpr rfl)
  have hatom : IsAtom I := ⟨hI_ne, fun J hJI ↦ by
    by_contra hJ0
    have hge : d * Module.finrank ℝ D ≤ Module.finrank ℝ (J.restrictScalars ℝ) :=
      finrank_matrix_ideal_ge hJ0
    have hdim' : Module.finrank ℝ (I.restrictScalars ℝ) = d * Module.finrank ℝ D := hdim
    have heq := @Submodule.eq_of_le_of_finrank_le ℝ _ _ _ _ (J.restrictScalars ℝ)
      (I.restrictScalars ℝ) _ hJI.le (by omega)
    exact hJI.ne (by ext x; exact Submodule.ext_iff.mp heq x)⟩
  have hsimple : IsSimpleModule (Matrix (Fin d) (Fin d) D) I := isSimpleModule_iff_isAtom.mpr hatom
  have hprim : TauCeti.IsPrimitiveIdempotent M :=
    @TauCeti.isPrimitiveIdempotent_of_isSimpleModule _ _ M hM hsimple
  have ⟨r₀, c₀, hrc⟩ : ∃ r₀ c₀ : Fin d, M r₀ c₀ ≠ 0 := by
    by_contra! hall; exact hM_ne (Matrix.ext fun r c ↦ hall r c)
  have hMI : M ∈ I := Ideal.subset_span rfl
  let φ := matrixColOrbitMap hMI r₀ c₀
  have hφ_inj : Function.Injective φ := fun v₁ v₂ h ↦ by
    ext u; have huc := congrFun (congrFun (congrArg Subtype.val h) u) c₀
    simpa [φ, matrixColOrbitMap, colMat_mul_apply, mul_assoc, inv_mul_cancel₀ hrc] using huc
  have hdom : Module.finrank ℝ (Fin d → D) = Module.finrank ℝ (I.restrictScalars ℝ) := by
    change Module.finrank ℝ (Fin d → D) = Module.finrank ℝ I
    rw [hdim, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  obtain ⟨v₀, hv₀⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdom).mp hφ_inj
    ⟨M, hMI⟩
  have hv₀_mat : ∀ u w : Fin d, M u w = v₀ u * (M r₀ c₀)⁻¹ * M r₀ w := fun u w ↦ by
    simpa [φ, matrixColOrbitMap, colMat_mul_apply] using
      congrFun (congrFun (congrArg Subtype.val hv₀).symm u) w
  set a : Fin d → D := fun u ↦ M u c₀
  set c : Fin d → D := fun w ↦ (M r₀ c₀)⁻¹ * M r₀ w
  have hM_fac : ∀ u w : Fin d, M u w = a u * c w := fun u w ↦ by
    have hv₀_eq : v₀ u = a u := by
      simpa [a, mul_assoc, inv_mul_cancel₀ hrc] using (hv₀_mat u c₀).symm
    rw [hv₀_mat u w, hv₀_eq, mul_assoc]
  have hca_sum : ∑ k : Fin d, c k * a k = 1 := by
    have hidem := congrFun (congrFun hM.eq r₀) c₀; rw [Matrix.mul_apply] at hidem
    have hsum : (∑ k : Fin d, M r₀ k * M k c₀) = a r₀ * ∑ k : Fin d, c k * a k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hM_fac r₀ k, mul_assoc]
    rw [hsum] at hidem; exact mul_left_cancel₀ hrc (hidem.trans (mul_one (M r₀ c₀)).symm)
  let ψMat : D → Matrix (Fin d) (Fin d) D := fun δ ↦ Matrix.of fun u w ↦ a u * δ * c w
  have hψ_one : ψMat 1 = M := Matrix.ext fun u w ↦ by simp [ψMat, hM_fac u w]
  have hψ_mul : ∀ x y : D, ψMat x * ψMat y = ψMat (x * y) := fun x y ↦ by
    ext u w; rw [Matrix.mul_apply]
    calc ∑ k : Fin d, (a u * x * c k) * (a k * y * c w)
        = ∑ k : Fin d, (a u * x) * (c k * a k) * (y * c w) :=
          Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_assoc]
      _ = (a u * x) * (∑ k : Fin d, c k * a k) * (y * c w) := by rw [Finset.mul_sum, Finset.sum_mul]
      _ = a u * (x * y) * c w := by rw [hca_sum, mul_one]; simp only [mul_assoc]
  have hψ_mem : ∀ δ : D, ψMat δ ∈ Subsemigroup.corner M := fun δ ↦
    (Subsemigroup.mem_corner_iff hM).mpr
      ⟨by rw [← hψ_one, hψ_mul, one_mul], by rw [← hψ_one, hψ_mul, mul_one]⟩
  let toCorner : D ≃+* hM.Corner :=
    { toFun δ := ⟨ψMat δ, hψ_mem δ⟩
      invFun Y := (M r₀ c₀)⁻¹ * Y.1 r₀ c₀
      left_inv δ := by simp [ψMat, a, c, inv_mul_cancel₀ hrc, inv_mul_cancel_left₀ hrc]
      right_inv Y := Subtype.ext <| by
        let Ym : Matrix (Fin d) (Fin d) D := Y.1
        obtain ⟨hYL, hYR⟩ := (Subsemigroup.mem_corner_iff hM).mp Y.2
        set d₀ : D := ∑ i : Fin d, ∑ j : Fin d, c i * Ym i j * a j
        have hYd : Ym = ψMat d₀ := by
          ext u w; have hY : Ym u w = (M * Ym * M) u w := by rw [hYL, hYR]
          rw [hY]; simp only [ψMat, d₀, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
            rw [hM_fac u j, hM_fac i w]; simp only [mul_assoc]
        have hd₀ : (M r₀ c₀)⁻¹ * Ym r₀ c₀ = d₀ := by
          rw [hYd]; simp [ψMat, a, c, inv_mul_cancel₀ hrc, inv_mul_cancel_left₀ hrc]
        dsimp only; rw [hd₀, ← hYd]
      map_mul' δ₁ δ₂ := Subtype.ext (hψ_mul δ₁ δ₂).symm
      map_add' δ₁ δ₂ := by
        apply Subtype.ext
        refine Matrix.ext fun u w ↦ ?_
        change ψMat (δ₁ + δ₂) u w = ψMat δ₁ u w + ψMat δ₂ u w
        simp [ψMat, mul_add, add_mul] }
  exact ⟨hprim, hsimple, ⟨toCorner.symm⟩⟩

private lemma transfer_of_algEquiv {A B D : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]
    [Ring D] (σ : A ≃ₐ[ℝ] B) {P : A} (hP : IsIdempotentElem P) :
    Module.finrank ℝ (Ideal.span {σ P} : Ideal B) = Module.finrank ℝ (Ideal.span {P} : Ideal A) ∧
      (TauCeti.IsPrimitiveIdempotent (σ P) ∧
        IsSimpleModule B (Ideal.span {σ P} : Ideal B) ∧
        Nonempty ((hP.map σ.toRingEquiv).Corner ≃+* D) →
        TauCeti.IsPrimitiveIdempotent P ∧
          IsSimpleModule A (Ideal.span {P} : Ideal A) ∧ Nonempty (hP.Corner ≃+* D)) := by
  let hQ : IsIdempotentElem (σ P) := hP.map σ.toRingEquiv
  let eSpan : (Ideal.span {P} : Ideal A) ≃ₗ[ℝ] (Ideal.span {σ P} : Ideal B) :=
    { toFun x := ⟨σ x.1, by
        rw [TauCeti.mem_span_singleton_iff_mul_eq_self hQ, ← map_mul,
          (TauCeti.mem_span_singleton_iff_mul_eq_self hP).mp x.2]⟩
      invFun y := ⟨σ.symm y.1, by
        rw [TauCeti.mem_span_singleton_iff_mul_eq_self hP]
        simpa [map_mul] using
          congrArg σ.symm ((TauCeti.mem_span_singleton_iff_mul_eq_self hQ).mp y.2)⟩
      left_inv x := Subtype.ext (σ.symm_apply_apply x.1)
      right_inv y := Subtype.ext (σ.apply_symm_apply y.1)
      map_add' x₁ x₂ := Subtype.ext (map_add σ x₁.1 x₂.1)
      map_smul' r x := Subtype.ext (map_smul σ r x.1) }
  have hsurj : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  let lSemi : (Ideal.span {P} : Ideal A) →ₛₗ[σ.toRingHom] (Ideal.span {σ P} : Ideal B) :=
    { toFun := eSpan, map_add' := eSpan.map_add, map_smul' a x := Subtype.ext (map_mul σ a x.1) }
  exact ⟨(LinearEquiv.finrank_eq eSpan).symm, fun ⟨hQp, hQs, ⟨eC⟩⟩ ↦
    ⟨TauCeti.IsPrimitiveIdempotent.of_map σ σ.injective hQp,
      (LinearMap.isSimpleModule_iff_of_bijective lSemi eSpan.bijective).mpr hQs,
      ⟨(hP.cornerEquiv σ.toRingEquiv).trans eC⟩⟩⟩

private lemma prod_fst_minimal_and_corner {R D : Type*} [Ring R] [Ring D] {M₁ : R}
    (hM₁ : IsIdempotentElem M₁) (hprim₁ : TauCeti.IsPrimitiveIdempotent M₁)
    (hsimple₁ : IsSimpleModule R (Ideal.span {M₁} : Ideal R))
    (hcorner₁ : Nonempty (hM₁.Corner ≃+* D)) :
    let hP : IsIdempotentElem ((M₁, (0 : R)) : R × R) := by ext <;> simp [hM₁.eq]
    TauCeti.IsPrimitiveIdempotent ((M₁, (0 : R)) : R × R) ∧
      IsSimpleModule (R × R) (Ideal.span {((M₁, (0 : R)) : R × R)} : Ideal (R × R)) ∧
      Nonempty (hP.Corner ≃+* D) := by
  intro hP; obtain ⟨eC⟩ := hcorner₁
  let eCorner : hP.Corner ≃+* hM₁.Corner :=
    { toFun x := ⟨x.1.1, by
        obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff hP).mp x.2
        exact (Subsemigroup.mem_corner_iff hM₁).mpr ⟨congrArg Prod.fst hl, congrArg Prod.fst hr⟩⟩
      invFun y := ⟨(y.1, 0), by
        obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff hM₁).mp y.2
        exact (Subsemigroup.mem_corner_iff hP).mpr
          ⟨Prod.ext hl (mul_zero 0), Prod.ext hr (mul_zero 0)⟩⟩
      left_inv x := by
        apply Subtype.ext
        obtain ⟨hl, _⟩ := (Subsemigroup.mem_corner_iff hP).mp x.2
        have h2 : (0 : R) * x.1.2 = x.1.2 := congrArg Prod.snd hl
        rw [zero_mul] at h2; exact Prod.ext rfl h2
      right_inv _ := Subtype.ext rfl
      map_mul' _ _ := Subtype.ext rfl, map_add' _ _ := Subtype.ext rfl }
  have hsurj : RingHomSurjective (RingHom.fst R R) := ⟨fun r ↦ ⟨(r, 0), rfl⟩⟩
  let lSemi : (Ideal.span {((M₁, (0 : R)) : R × R)} : Ideal (R × R)) →ₛₗ[RingHom.fst R R]
      (Ideal.span {M₁} : Ideal R) :=
    { toFun x := ⟨x.1.1, (TauCeti.mem_span_singleton_iff_mul_eq_self hM₁).mpr
        (congrArg Prod.fst ((TauCeti.mem_span_singleton_iff_mul_eq_self hP).mp x.2))⟩
      map_add' _ _ := Subtype.ext rfl, map_smul' _ _ := Subtype.ext rfl }
  have hbij : Function.Bijective lSemi := Function.bijective_iff_has_inverse.mpr
    ⟨fun z ↦ ⟨(z.1, 0), (TauCeti.mem_span_singleton_iff_mul_eq_self hP).mpr
        (Prod.ext ((TauCeti.mem_span_singleton_iff_mul_eq_self hM₁).mp z.2) (mul_zero 0))⟩,
      fun x ↦ Subtype.ext <| by
        have hx := (TauCeti.mem_span_singleton_iff_mul_eq_self hP).mp x.2
        have h2 : x.1.2 * (0 : R) = x.1.2 := congrArg Prod.snd hx
        rw [mul_zero] at h2; exact Prod.ext rfl h2,
      fun _ ↦ Subtype.ext rfl⟩
  exact ⟨isPrimitiveIdempotent_prod_fst hprim₁,
    (LinearMap.isSimpleModule_iff_of_bijective lSemi hbij).mpr hsimple₁, ⟨eCorner.trans eC⟩⟩

private lemma prod_matrix_minimal_and_corner_of_finrank {d : ℕ} {D : Type*} [DivisionRing D]
    [Algebra ℝ D] [FiniteDimensional ℝ D] (hd : 0 < d)
    {Q : Matrix (Fin d) (Fin d) D × Matrix (Fin d) (Fin d) D} (hQ : IsIdempotentElem Q)
    (hdim : Module.finrank ℝ (Ideal.span {Q} :
        Ideal (Matrix (Fin d) (Fin d) D × Matrix (Fin d) (Fin d) D)) =
      d * Module.finrank ℝ D) :
    TauCeti.IsPrimitiveIdempotent Q ∧
      IsSimpleModule (Matrix (Fin d) (Fin d) D × Matrix (Fin d) (Fin d) D)
        (Ideal.span {Q} : Ideal (Matrix (Fin d) (Fin d) D × Matrix (Fin d) (Fin d) D)) ∧
      Nonempty (hQ.Corner ≃+* D) := by
  rcases Q with ⟨M₁, M₂⟩
  have hM₁ : IsIdempotentElem M₁ := congrArg Prod.fst hQ.eq
  have hM₂ : IsIdempotentElem M₂ := congrArg Prod.snd hQ.eq
  let eSpan : (Ideal.span {((M₁, M₂) : Matrix (Fin d) (Fin d) D × Matrix (Fin d) (Fin d) D)} :
      Ideal _) ≃ₗ[ℝ]
      (Ideal.span {M₁} : Ideal (Matrix (Fin d) (Fin d) D)) ×
        (Ideal.span {M₂} : Ideal (Matrix (Fin d) (Fin d) D)) :=
    { toFun x :=
        have hx := (TauCeti.mem_span_singleton_iff_mul_eq_self hQ).mp x.2
        (⟨x.1.1, (TauCeti.mem_span_singleton_iff_mul_eq_self hM₁).mpr (congrArg Prod.fst hx)⟩,
         ⟨x.1.2, (TauCeti.mem_span_singleton_iff_mul_eq_self hM₂).mpr (congrArg Prod.snd hx)⟩)
      invFun y := ⟨(y.1.1, y.2.1), (TauCeti.mem_span_singleton_iff_mul_eq_self hQ).mpr
        (Prod.ext ((TauCeti.mem_span_singleton_iff_mul_eq_self hM₁).mp y.1.2)
          ((TauCeti.mem_span_singleton_iff_mul_eq_self hM₂).mp y.2.2))⟩
      left_inv _ := Subtype.ext (Prod.ext rfl rfl)
      right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_add' _ _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_smul' _ _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  have hsum : Module.finrank ℝ (Ideal.span {M₁} : Ideal (Matrix (Fin d) (Fin d) D)) +
      Module.finrank ℝ (Ideal.span {M₂} : Ideal (Matrix (Fin d) (Fin d) D)) =
      d * Module.finrank ℝ D := by
    rw [← Module.finrank_prod, ← LinearEquiv.finrank_eq eSpan, hdim]
  have hzero_span : Module.finrank ℝ (Ideal.span {(0 : Matrix (Fin d) (Fin d) D)} :
      Ideal (Matrix (Fin d) (Fin d) D)) = 0 := by
    let I₀ : Ideal (Matrix (Fin d) (Fin d) D) := Ideal.span {0}
    change Module.finrank ℝ (I₀.restrictScalars ℝ) = 0
    rw [show I₀ = ⊥ from Ideal.span_singleton_eq_bot.mpr rfl, Submodule.restrictScalars_bot,
      finrank_bot]
  by_cases h₂0 : M₂ = 0
  · subst h₂0; rw [hzero_span, add_zero] at hsum
    obtain ⟨hp₁, hs₁, hc₁⟩ := matrix_minimal_and_corner_of_finrank hd hM₁ hsum
    exact prod_fst_minimal_and_corner hM₁ hp₁ hs₁ hc₁
  · have h₁0 : M₁ = 0 := by
      by_contra h₁ne
      have h1 := finrank_matrix_ideal_ge (mt Ideal.span_singleton_eq_bot.mp h₁ne)
      have h2 := finrank_matrix_ideal_ge (mt Ideal.span_singleton_eq_bot.mp h₂0)
      have hdD_pos : 0 < d * Module.finrank ℝ D := Nat.mul_pos hd Module.finrank_pos
      omega
    subst h₁0; rw [hzero_span, zero_add] at hsum
    obtain ⟨hp₂, hs₂, hc₂⟩ := matrix_minimal_and_corner_of_finrank hd hM₂ hsum
    let σ : (Matrix (Fin d) (Fin d) D × Matrix (Fin d) (Fin d) D) ≃ₐ[ℝ]
        (Matrix (Fin d) (Fin d) D × Matrix (Fin d) (Fin d) D) :=
      { toFun p := (p.2, p.1), invFun p := (p.2, p.1), left_inv _ := rfl, right_inv _ := rfl,
        map_mul' _ _ := rfl, map_add' _ _ := rfl, commutes' _ := rfl }
    exact (transfer_of_algEquiv (D := D) σ hQ).2 (prod_fst_minimal_and_corner hM₂ hp₂ hs₂ hc₂)

/-- General $(p, q)$ canonical-blade primitive idempotent, minimal left ideal, and division-ring
corner theorem (`AlgebraicSpinors.tex` Section I, lines 212–216, 234–259): in every real Clifford
algebra $Cl_{p,q}$, there exist $k = q - r_{q-p}$ standard basis blades $\mathbf{e}_{T_j}$
squaring to $+1$ and pairwise commuting such that every cube idempotent $P_\varepsilon$ has scalar
part $2^{-k}$, is primitive, generates a minimal left ideal of real dimension $2^{p+q-k}$, and has
corner division ring $P_\varepsilon Cl_{p,q} P_\varepsilon$ isomorphic to $\mathbb{R}$ (for
$q - p \equiv 0, 6, 7 \pmod{8}$), $\mathbb{C}$ (for $q - p \equiv 1, 5 \pmod{8}$), or $\mathbb{H}$
(for $q - p \equiv 2, 3, 4 \pmod{8}$). -/
theorem exists_canonical_primitiveIdempotent_realCl (p q : ℕ) :
    ∃ (T : Fin (idempotentFactorCount p q).toNat → Finset (Fin (p + q)))
      (hsq : ∀ j, realBlade p q (T j) * realBlade p q (T j) = 1)
      (hcomm : Pairwise fun i j ↦ Commute (realBlade p q (T i)) (realBlade p q (T j))),
      (∀ ε : Fin (idempotentFactorCount p q).toNat → Bool,
        CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q)
          (involutionCube (fun j ↦ realBlade p q (T j)) ε) =
          (2 : ℝ)⁻¹ ^ (idempotentFactorCount p q).toNat) ∧
      ∀ ε : Fin (idempotentFactorCount p q).toNat → Bool,
        let P := involutionCube (fun j ↦ realBlade p q (T j)) ε
        let hP := isIdempotentElem_involutionCube hsq hcomm ε
        TauCeti.IsPrimitiveIdempotent P ∧
          IsSimpleModule (RealCl p q) (Ideal.span {P} : Ideal (RealCl p q)) ∧
          Module.finrank ℝ (Ideal.span {P} : Ideal (RealCl p q)) =
            2 ^ (p + q - (idempotentFactorCount p q).toNat) ∧
          (TauCeti.realCliffordResidue p q ∈ ({0, 6, 7} : Set ℕ) → Nonempty (hP.Corner ≃+* ℝ)) ∧
          (TauCeti.realCliffordResidue p q ∈ ({1, 5} : Set ℕ) → Nonempty (hP.Corner ≃+* ℂ)) ∧
          (TauCeti.realCliffordResidue p q ∈ ({2, 3, 4} : Set ℕ) → Nonempty (hP.Corner ≃+* ℍ[ℝ])) ∧
          (Nonempty (hP.Corner ≃+* ℝ) ∨ Nonempty (hP.Corner ≃+* ℂ) ∨
            Nonempty (hP.Corner ≃+* ℍ[ℝ])) := by
  obtain ⟨T, hgood⟩ := exists_goodBladeFamily p q
  have hsq : ∀ j, realBlade p q (T j) * realBlade p q (T j) = 1 :=
    fun j ↦ realBlade_mul_self_eq_one_of_mod (hgood.1 j)
  have hcomm : Pairwise fun i j ↦ Commute (realBlade p q (T i)) (realBlade p q (T j)) :=
    fun i j _ ↦ commute_realBlade_of_mod (hgood.2.1 i j)
  have htr : ∀ ε, CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q)
      (involutionCube (fun j ↦ realBlade p q (T j)) ε) =
      (2 : ℝ)⁻¹ ^ (idempotentFactorCount p q).toNat :=
    fun ε ↦ (span_and_scalarTrace_involutionCube T ε hgood.2.2).2
  have hk_nn := idempotentFactorCount_nonneg p q
  have hk_le : (idempotentFactorCount p q).toNat ≤ p + q := by
    have hle := idempotentFactorCount_le_add p q; omega
  refine ⟨T, hsq, hcomm, htr, fun ε ↦ ?_⟩
  let P := involutionCube (fun j ↦ realBlade p q (T j)) ε
  let hP := isIdempotentElem_involutionCube hsq hcomm ε
  have hfinP : Module.finrank ℝ (Ideal.span {P} : Ideal (RealCl p q)) =
      2 ^ (p + q - (idempotentFactorCount p q).toNat) :=
    finrank_span_realCl_of_scalarTrace hk_le hP (htr ε)
  have hfinC : Module.finrank ℝ ℂ = 2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
  have hsimpleCase : ∀ (m : ℕ) (D : Type) [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D],
      Nonempty (RealCl p q ≃ₐ[ℝ] Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) D) →
      2 ^ (p + q - (idempotentFactorCount p q).toNat) = 2 ^ m * Module.finrank ℝ D →
      TauCeti.IsPrimitiveIdempotent P ∧
        IsSimpleModule (RealCl p q) (Ideal.span {P} : Ideal (RealCl p q)) ∧
        Nonempty (hP.Corner ≃+* D) := by
    rintro m D _ _ _ ⟨ρ⟩ hdim; obtain ⟨hf, htrf⟩ := transfer_of_algEquiv (D := D) ρ hP
    exact htrf (matrix_minimal_and_corner_of_finrank (Nat.two_pow_pos m) (hP.map ρ.toRingEquiv)
      (hf.trans (hfinP.trans hdim)))
  have hprodCase : ∀ (m : ℕ) (D : Type) [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D],
      Nonempty (RealCl p q ≃ₐ[ℝ]
        Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) D × Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) D) →
      2 ^ (p + q - (idempotentFactorCount p q).toNat) = 2 ^ m * Module.finrank ℝ D →
      TauCeti.IsPrimitiveIdempotent P ∧
        IsSimpleModule (RealCl p q) (Ideal.span {P} : Ideal (RealCl p q)) ∧
        Nonempty (hP.Corner ≃+* D) := by
    rintro m D _ _ _ ⟨ρ⟩ hdim; obtain ⟨hf, htrf⟩ := transfer_of_algEquiv (D := D) ρ hP
    exact htrf (prod_matrix_minimal_and_corner_of_finrank (Nat.two_pow_pos m)
      (hP.map ρ.toRingEquiv) (hf.trans (hfinP.trans hdim)))
  have h2k := two_mul_idempotentFactorCount p q
  rw [← Int.toNat_of_nonneg hk_nn] at h2k
  have hres_lt := TauCeti.realCliffordResidue_lt_eight p q
  have hres_def := TauCeti.realCliffordResidue_def p q
  obtain ⟨_, _, _, _, _, _, _, _, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, _⟩ :=
    signedRadonHurwitz_table_two
  rcases hres : TauCeti.realCliffordResidue p q with _ | _ | _ | _ | _ | _ | _ | _ | n
  · obtain ⟨hpP, hsP, hcP⟩ := hsimpleCase ((p + q) / 2) ℝ
      (TauCeti.realClifford_classification_of_residue_eq_zero p q hres)
      (by
        rw [hres] at h2k; norm_num [hr0] at h2k
        rw [Module.finrank_self, mul_one]; congr 1; omega)
    exact ⟨hpP, hsP, hfinP, fun _ ↦ hcP, fun hm ↦ by simp at hm, fun hm ↦ by simp at hm, Or.inl hcP⟩
  · obtain ⟨hpP, hsP, hcP⟩ := hsimpleCase ((p + q - 1) / 2) ℂ
      (TauCeti.realClifford_classification_of_residue_eq_one p q hres)
      (by rw [hres] at h2k hres_def; norm_num [hr1] at h2k; rw [hfinC, ← pow_succ]; congr 1; omega)
    exact ⟨hpP, hsP, hfinP, fun hm ↦ by simp at hm, fun _ ↦ hcP, fun hm ↦ by simp at hm,
      Or.inr (Or.inl hcP)⟩
  · obtain ⟨hpP, hsP, hcP⟩ := hsimpleCase ((p + q - 2) / 2) ℍ[ℝ]
      (TauCeti.realClifford_classification_of_residue_eq_two p q hres)
      (by rw [hres] at h2k hres_def; norm_num [hr2] at h2k
          rw [finrank_quaternion_real, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega)
    exact ⟨hpP, hsP, hfinP, fun hm ↦ by simp at hm, fun hm ↦ by simp at hm, fun _ ↦ hcP,
      Or.inr (Or.inr hcP)⟩
  · obtain ⟨hpP, hsP, hcP⟩ := hprodCase ((p + q - 3) / 2) ℍ[ℝ]
      (TauCeti.realClifford_classification_of_residue_eq_three p q hres)
      (by rw [hres] at h2k hres_def; norm_num [hr3] at h2k
          rw [finrank_quaternion_real, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega)
    exact ⟨hpP, hsP, hfinP, fun hm ↦ by simp at hm, fun hm ↦ by simp at hm, fun _ ↦ hcP,
      Or.inr (Or.inr hcP)⟩
  · obtain ⟨hpP, hsP, hcP⟩ := hsimpleCase ((p + q - 2) / 2) ℍ[ℝ]
      (TauCeti.realClifford_classification_of_residue_eq_four p q hres)
      (by rw [hres] at h2k hres_def; norm_num [hr4] at h2k
          rw [finrank_quaternion_real, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega)
    exact ⟨hpP, hsP, hfinP, fun hm ↦ by simp at hm, fun hm ↦ by simp at hm, fun _ ↦ hcP,
      Or.inr (Or.inr hcP)⟩
  · obtain ⟨hpP, hsP, hcP⟩ := hsimpleCase ((p + q - 1) / 2) ℂ
      (TauCeti.realClifford_classification_of_residue_eq_five p q hres)
      (by rw [hres] at h2k hres_def; norm_num [hr5] at h2k; rw [hfinC, ← pow_succ]; congr 1; omega)
    exact ⟨hpP, hsP, hfinP, fun hm ↦ by simp at hm, fun _ ↦ hcP, fun hm ↦ by simp at hm,
      Or.inr (Or.inl hcP)⟩
  · obtain ⟨hpP, hsP, hcP⟩ := hsimpleCase ((p + q) / 2) ℝ
      (TauCeti.realClifford_classification_of_residue_eq_six p q hres)
      (by
        rw [hres] at h2k; norm_num [hr6] at h2k
        rw [Module.finrank_self, mul_one]; congr 1; omega)
    exact ⟨hpP, hsP, hfinP, fun _ ↦ hcP, fun hm ↦ by simp at hm, fun hm ↦ by simp at hm, Or.inl hcP⟩
  · obtain ⟨hpP, hsP, hcP⟩ := hprodCase ((p + q - 1) / 2) ℝ
      (TauCeti.realClifford_classification_of_residue_eq_seven p q hres)
      (by rw [hres] at h2k hres_def; norm_num [hr7] at h2k
          rw [Module.finrank_self, mul_one]; congr 1; omega)
    exact ⟨hpP, hsP, hfinP, fun _ ↦ hcP, fun hm ↦ by simp at hm, fun hm ↦ by simp at hm, Or.inl hcP⟩
  · omega

/-- Section I complex Clifford exception (`AlgebraicSpinors.tex` line 239): at $(p, q) = (0, 1)$
the real Radon–Hurwitz formula gives $k = q - r_{q-p} = 0$, yet $1 \in \mathbb{C}
\otimes_{\mathbb{R}} Cl_{0,1}$ is not primitive because $\frac{1}{2}(1 + i \mathbf{e}_1)$ is a
nontrivial primitive idempotent. -/
theorem complexCl_zero_one_idempotentFactorCount_exception :
    idempotentFactorCount 0 1 = 0 ∧
      ¬ TauCeti.IsPrimitiveIdempotent (1 : ComplexCl 0 1) ∧
      TauCeti.IsPrimitiveIdempotent (involutionFactor (Complex.I • complexGen 0 1 0) true) := by
  have hk0 : idempotentFactorCount 0 1 = 0 := by
    have h1 := signedRadonHurwitz_table_two.2.2.2.2.2.2.2.2.2.1
    rw [idempotentFactorCount_def]; norm_num [h1]
  let ρ : ComplexCl 0 1 →ₐ[ℂ] ℂ × ℂ :=
    complexClLiftAlgHom (fun _ ↦ (-Complex.I, Complex.I))
      (fun i ↦ by
        fin_cases i; rw [TauCeti.realCliffordWeight_of_le (Nat.zero_le _)]
        ext <;> simp [Complex.I_mul_I])
      (fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd rfl (ne_of_lt hij))
  have hgen : ρ (complexGen 0 1 0) = (-Complex.I, Complex.I) := complexClLiftAlgHom_gen _ _ _ 0
  have hρ_surj : Function.Surjective ρ.toLinearMap := by
    rintro ⟨z₁, z₂⟩
    refine ⟨((2 : ℂ)⁻¹ * (z₁ + z₂)) • (1 : ComplexCl 0 1) +
      ((2 : ℂ)⁻¹ * (z₁ - z₂)) • (Complex.I • complexGen 0 1 0), ?_⟩
    change ρ _ = (z₁, z₂)
    rw [map_add, map_smul, map_one, map_smul, map_smul, hgen]
    ext <;> simp [Complex.I_mul_I] <;> ring
  have hfin : Module.finrank ℂ (ComplexCl 0 1) = Module.finrank ℂ (ℂ × ℂ) := by
    rw [finrank_complexCl, Module.finrank_prod, Module.finrank_self]; rfl
  have hρ_inj : Function.Injective ρ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hρ_surj
  have hmap_P : ρ (involutionFactor (Complex.I • complexGen 0 1 0) true) = (1, 0) := by
    rw [involutionFactor_true, invOf_two_complexCl, ← Algebra.smul_def, map_smul, map_add,
      map_one, map_smul, hgen]
    ext
    · simp [Complex.I_mul_I]; norm_num
    · simp
  have hprim_P : TauCeti.IsPrimitiveIdempotent
      (involutionFactor (Complex.I • complexGen 0 1 0) true) := by
    apply TauCeti.IsPrimitiveIdempotent.of_map ρ hρ_inj; rw [hmap_P]
    exact isPrimitiveIdempotent_prod_fst TauCeti.isPrimitiveIdempotent_one
  have hnot_one : ¬ TauCeti.IsPrimitiveIdempotent (1 : ComplexCl 0 1) := fun h1 ↦ by
    set P := involutionFactor (Complex.I • complexGen 0 1 0) true
    rcases h1.eq_zero_or_eq hprim_P.isIdempotentElem (one_mul P) (mul_one P) with h0 | he1
    · exact hprim_P.ne_zero h0
    · have h10 : ((1 : ℂ), (0 : ℂ)) = 1 := by rw [← hmap_P, he1, map_one]
      exact one_ne_zero (congrArg Prod.snd h10).symm
  exact ⟨hk0, hnot_one, hprim_P⟩

end Papers.arxiv_2412_14677
