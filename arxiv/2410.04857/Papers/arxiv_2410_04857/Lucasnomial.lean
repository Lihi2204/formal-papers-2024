module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Cera Da Conceição, "Multinomial
   Catalan Numbers and Lucas Analogues", arXiv:2410.04857 (v1), https://arxiv.org/abs/2410.04857
   (J. Integer Sequences 26 (2023) Article 23.9.7). Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.LehmerSequence.RegularLucas
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Papers.arxiv_2410_04857.Carries

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Positivity

/-!
# Lucasnomial Coefficients, Kummer's Rule for Lucasnomials, and Valuation Formulas

Section 4 of Joaquim Cera Da Conceição, *"Multinomial Catalan Numbers and Lucas Analogues"*
(`arXiv:2410.04857v1`), formalized under standard Lean axioms (`main.tex` lines 470–685):
Lucas factorials, Lucasnomial/multinomial coefficients, and `IsMultiCatalan`; Proposition 13
(`\label{lawsAandR}`: `lucasDyadicDelta`, `lucasDyadicDeltaAt`, `lucasRank_dvd_sub_legendreSym`,
`lucasRank_two_of_dvd_disc`, `lucasRank_two_of_not_dvd_disc`, `dvd_lucasSeqInt_iff_lucasRank_dvd`,
`padicValInt_lucasSeqInt_lucasRank_mul`); Theorem 14 & Corollary 15; and
Lemmas 17–18 (`\label{valuationlucasnomials}`, with sharp all-$j$
formulas, $\delta_j$ specializations, lower bounds, and Fibonacci $j = 0$ counterexamples).
-/

public section

namespace Papers.arxiv_2410_04857

private lemma coprime_natAbs {p : ℕ} {Q : ℤ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q) :
    Nat.Coprime p Q.natAbs :=
  hp.coprime_iff_not_dvd.mpr fun h ↦ hpQ (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))
private lemma pv_mul {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  have : Fact p.Prime := ⟨hp⟩; simp only [Nat.padicValNat_def]; exact Nat.multiplicity_mul ha hb
private lemma pv_zero {p a : ℕ} (hp : p.Prime) (h : ¬ p ∣ a) : padicValNat p a = 0 := by
  have : Fact p.Prime := ⟨hp⟩; rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd h
private lemma pv_pow {p k : ℕ} (hp : p.Prime) : padicValNat p (p ^ k) = k := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def]; exact multiplicity_pow_self_of_prime hp.prime k
private lemma pv_pos_iff {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) : 0 < padicValNat p a ↔ p ∣ a := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def, show 0 < multiplicity p a ↔ 1 ≤ multiplicity p a by omega,
    ← multiplicity_dvd_iff_le ha, pow_one]

/-! ### 1. Lucas Factorials, Lucasnomial Coefficients, and Multi-Catalan Sequences -/

/-- Generalized factorial $n!_U = \prod_{k=1}^n U_k(P, Q)$ associated with `lucasSeqInt P Q`. -/
def lucasFactorial (P Q : ℤ) (n : ℕ) : ℤ := ∏ k ∈ Finset.Icc 1 n, lucasSeqInt P Q k
theorem lucasFactorial_def (P Q : ℤ) (n : ℕ) :
    lucasFactorial P Q n = ∏ k ∈ Finset.Icc 1 n, lucasSeqInt P Q k := by unfold lucasFactorial; rfl
@[simp, grind =] theorem lucasFactorial_zero (P Q : ℤ) : lucasFactorial P Q 0 = 1 := by
  simp [lucasFactorial]
@[simp, grind =] theorem lucasFactorial_one (P Q : ℤ) : lucasFactorial P Q 1 = 1 := by
  simp [lucasFactorial]
/-- One-step recurrence $(n + 1)!_U = n!_U \cdot U_{n + 1}(P, Q)$. -/
theorem lucasFactorial_succ (P Q : ℤ) (n : ℕ) :
    lucasFactorial P Q (n + 1) = lucasFactorial P Q n * lucasSeqInt P Q (n + 1) := by
  rw [lucasFactorial_def, lucasFactorial_def, show Finset.Icc 1 (n + 1) = insert (n + 1)
    (Finset.Icc 1 n) by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.prod_insert (by simp), mul_comm]
/-- Non-vanishing of `lucasFactorial` for any non-degenerate Lucas sequence. -/
theorem lucasFactorial_ne_zero {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q) (n : ℕ) :
    lucasFactorial P Q n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k hk ↦ hU.2.2 k (Finset.mem_Icc.mp hk).1
/-- Sign transformation $n!_{U(-P, Q)} = (-1)^{n(n-1)/2} n!_{U(P, Q)}$ under $P \mapsto -P$. -/
theorem lucasFactorial_neg_left (P Q : ℤ) (n : ℕ) :
    lucasFactorial (-P) Q n = (-1 : ℤ) ^ (n * (n - 1) / 2) * lucasFactorial P Q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lucasFactorial_succ, lucasFactorial_succ, ih,
      LucasSequence.lucasSeqInt_neg_left P Q (Nat.succ_pos n), Nat.add_sub_cancel,
      show (n + 1) * n / 2 = n * (n - 1) / 2 + n by
        cases n with | zero => simp | succ k =>
          rw [Nat.add_sub_cancel, show (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
            Nat.add_mul_div_left _ _ (by decide : 0 < 2)], pow_add]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
private lemma lucasSeqInt_two_one (n : ℕ) : lucasSeqInt 2 1 n = (n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more k ih0 ih1 => rw [lucasSeqInt_add_two, ih0, ih1]; push_cast; ring
private lemma lucasFactorial_two_one (n : ℕ) : lucasFactorial 2 1 n = (n.factorial : ℤ) := by
  induction n with | zero => simp | succ n ih =>
    rw [lucasFactorial_succ, ih, lucasSeqInt_two_one, Nat.factorial_succ]; push_cast; ring
/-- Rational Lucasnomial coefficient $\binom{m}{n}_U \in \mathbb{Q}$ defined via `genBinom`. -/
def lucasBinom (P Q : ℤ) (m n : ℕ) : ℚ := genBinom (lucasSeqInt P Q) m n
theorem lucasBinom_def (P Q : ℤ) (m n : ℕ) :
    lucasBinom P Q m n = genBinom (lucasSeqInt P Q) m n := by unfold lucasBinom; rfl
@[simp, grind =] theorem lucasBinom_zero_right (P Q : ℤ) (m : ℕ) : lucasBinom P Q m 0 = 1 := by
  simp [lucasBinom]
@[simp] theorem lucasBinom_of_lt (P Q : ℤ) {m n : ℕ} (h : m < n) : lucasBinom P Q m n = 0 := by
  simp [lucasBinom, h]
/-- Integer Lucasnomial coefficient $\binom{m}{n}_U \in \mathbb{Z}$ via Lucas-Pascal recurrence. -/
def lucasBinomInt (P Q : ℤ) : ℕ → ℕ → ℤ
  | _, 0 => 1 | 0, _ + 1 => 0
  | m + 1, n + 1 => if m < n then 0 else if m = n then 1
    else lucasSeqInt P Q (n + 2) * lucasBinomInt P Q m (n + 1) -
      Q * lucasSeqInt P Q (m - n - 1) * lucasBinomInt P Q m n
theorem lucasBinomInt_def (P Q : ℤ) (m n : ℕ) :
    lucasBinomInt P Q m n = match m, n with
      | _, 0 => 1 | 0, _ + 1 => 0
      | m + 1, n + 1 => if m < n then 0 else if m = n then 1
        else lucasSeqInt P Q (n + 2) * lucasBinomInt P Q m (n + 1) -
          Q * lucasSeqInt P Q (m - n - 1) * lucasBinomInt P Q m n := by
  cases m <;> cases n <;> rfl
@[simp, grind =] theorem lucasBinomInt_zero_right (P Q : ℤ) (m : ℕ) :
    lucasBinomInt P Q m 0 = 1 := by cases m <;> rfl
@[simp] theorem lucasBinomInt_of_lt (P Q : ℤ) {m n : ℕ} (h : m < n) :
    lucasBinomInt P Q m n = 0 := by
  cases m with
  | zero => cases n with | zero => omega | succ _ => rfl
  | succ m => cases n with | zero => omega | succ n => simp [lucasBinomInt, show m < n by omega]
@[simp, grind =] theorem lucasBinomInt_self (P Q : ℤ) (n : ℕ) :
    lucasBinomInt P Q n n = 1 := by cases n <;> simp [lucasBinomInt]
/-- Recurrence step for `lucasBinomInt P Q (m + 1) (n + 1)` when `n < m`. -/
theorem lucasBinomInt_succ_succ_of_lt (P Q : ℤ) {m n : ℕ} (h : n < m) :
    lucasBinomInt P Q (m + 1) (n + 1) = lucasSeqInt P Q (n + 2) * lucasBinomInt P Q m (n + 1) -
      Q * lucasSeqInt P Q (m - n - 1) * lucasBinomInt P Q m n := by
  simp [lucasBinomInt, show ¬ m < n by omega, show m ≠ n by omega]
@[simp] theorem lucasBinomInt_one_right (P Q : ℤ) (m : ℕ) :
    lucasBinomInt P Q m 1 = lucasSeqInt P Q m := by
  induction m using Nat.twoStepInduction with
  | zero => rfl | one => simp
  | more k _ ih1 =>
    rw [lucasBinomInt_succ_succ_of_lt P Q (Nat.succ_pos k), ih1, lucasBinomInt_zero_right,
      lucasSeqInt_two, show k + 1 - 0 - 1 = k by omega, lucasSeqInt_add_two]; ring
/-- Sign transformation $\binom{m}{n}_{U(-P, Q)} = (-1)^{n(m-n)} \binom{m}{n}_{U(P, Q)}$. -/
theorem lucasBinomInt_neg_left (P Q : ℤ) (m n : ℕ) :
    lucasBinomInt (-P) Q m n = (-1 : ℤ) ^ (n * (m - n)) * lucasBinomInt P Q m n := by
  induction m generalizing n with
  | zero => cases n <;> simp [lucasBinomInt]
  | succ m ih =>
    cases n with
    | zero => simp
    | succ n =>
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · simp [lucasBinomInt_of_lt _ _ (Nat.succ_lt_succ hlt)]
      · simp
      · rw [lucasBinomInt_succ_succ_of_lt (-P) Q hgt, lucasBinomInt_succ_succ_of_lt P Q hgt,
          ih (n + 1), ih n, LucasSequence.lucasSeqInt_neg_left P Q (by omega : 1 ≤ n + 2)]
        have h1 : (-1 : ℤ) ^ (n + 2 - 1) * (-1 : ℤ) ^ ((n + 1) * (m - (n + 1))) =
            (-1 : ℤ) ^ ((n + 1) * (m + 1 - (n + 1))) := by
          rw [← pow_add, show n + 2 - 1 + (n + 1) * (m - (n + 1)) = (n + 1) * (m + 1 - (n + 1)) by
            rw [Nat.add_sub_add_right, show m - n = m - (n + 1) + 1 by omega, mul_add]; omega]
        rcases eq_or_lt_of_le (show n + 1 ≤ m by omega) with rfl | hgt2
        · simp [show n + 2 - 1 = n + 1 by omega]
        · rw [LucasSequence.lucasSeqInt_neg_left P Q (by omega : 1 ≤ m - n - 1)]
          have h2 : (-1 : ℤ) ^ (m - n - 1 - 1) * (-1 : ℤ) ^ (n * (m - n)) =
              (-1 : ℤ) ^ ((n + 1) * (m + 1 - (n + 1))) := by
            rw [show (n + 1) * (m + 1 - (n + 1)) = (m - n - 1 - 1) + n * (m - n) + 2
                by rw [Nat.add_sub_add_right, add_mul, one_mul]; omega, pow_add, pow_add]; simp
          linear_combination lucasSeqInt P Q (n + 2) * lucasBinomInt P Q m (n + 1) * h1 -
            Q * lucasSeqInt P Q (m - n - 1) * lucasBinomInt P Q m n * h2
/-- Fundamental Lucas-factorial identity $\binom{m}{n}_U \cdot n!_U \cdot (m - n)!_U = m!_U$. -/
theorem lucasBinomInt_mul_lucasFactorial (P Q : ℤ) {m n : ℕ} (h : n ≤ m) :
    lucasBinomInt P Q m n * lucasFactorial P Q n * lucasFactorial P Q (m - n) =
      lucasFactorial P Q m := by
  induction m generalizing n with
  | zero => obtain rfl : n = 0 := by omega
            simp
  | succ m ih =>
    cases n with
    | zero => simp
    | succ n =>
      rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ h) with rfl | hlt
      · simp
      · rw [lucasBinomInt_succ_succ_of_lt P Q hlt, Nat.add_sub_add_right]
        have hadd := LucasSequence.lucasSeqInt_add_one P Q (n + 1) (m - n - 1)
        rw [show (n + 1) + (m - n - 1) + 1 = m + 1 by omega,
          show m - n - 1 + 1 = m - n by omega] at hadd
        have hfac_mn : lucasFactorial P Q (m - n) =
            lucasFactorial P Q (m - (n + 1)) * lucasSeqInt P Q (m - n) := by
          have hsub : m - n = m - (n + 1) + 1 := by omega
          conv_lhs => rw [hsub]; rw [lucasFactorial_succ, ← hsub]
        rw [lucasFactorial_succ P Q m, hadd]
        linear_combination lucasSeqInt P Q (n + 2) * lucasSeqInt P Q (m - n) *
            ih (show n + 1 ≤ m by omega) -
          Q * lucasSeqInt P Q (n + 1) * lucasSeqInt P Q (m - n - 1) * ih (show n ≤ m by omega) +
          lucasSeqInt P Q (n + 2) * lucasBinomInt P Q m (n + 1) * lucasFactorial P Q (n + 1) *
            hfac_mn - Q * lucasSeqInt P Q (m - n - 1) * lucasBinomInt P Q m n *
            lucasFactorial P Q (m - n) * lucasFactorial_succ P Q n
private lemma prod_range_sub_mul_lucasFactorial (P Q : ℤ) {m n : ℕ} (h : n ≤ m) :
    (∏ k ∈ Finset.range n, lucasSeqInt P Q (m - k)) * lucasFactorial P Q (m - n) =
      lucasFactorial P Q m := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsub : m - n = m - (n + 1) + 1 := by omega
    rw [Finset.prod_range_succ, mul_assoc,
      show lucasSeqInt P Q (m - n) * lucasFactorial P Q (m - (n + 1)) = lucasFactorial P Q (m - n)
        by conv_rhs => rw [hsub]; rw [lucasFactorial_succ, ← hsub, mul_comm], ih (by omega)]
/-- Casting `lucasBinomInt P Q m n` to `ℚ` equals `lucasBinom P Q m n` under non-degeneracy. -/
theorem cast_lucasBinomInt_eq_lucasBinom {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q)
    (m n : ℕ) : (lucasBinomInt P Q m n : ℚ) = lucasBinom P Q m n := by
  rcases lt_or_ge m n with hlt | hle
  · rw [lucasBinomInt_of_lt P Q hlt, lucasBinom_of_lt P Q hlt, Int.cast_zero]
  · rw [lucasBinom_def, genBinom_of_le _ hle,
      show (∏ k ∈ Finset.Icc 1 n, (lucasSeqInt P Q k : ℚ)) = (lucasFactorial P Q n : ℚ) by
        rw [lucasFactorial_def, Int.cast_prod],
      eq_div_iff (Int.cast_ne_zero.mpr (lucasFactorial_ne_zero hU n))]
    apply mul_right_cancel₀ (Int.cast_ne_zero.mpr (lucasFactorial_ne_zero hU (m - n)))
    have h1 : ((lucasBinomInt P Q m n : ℚ) * (lucasFactorial P Q n : ℚ)) *
        (lucasFactorial P Q (m - n) : ℚ) = (lucasFactorial P Q m : ℚ) := by
      exact_mod_cast lucasBinomInt_mul_lucasFactorial P Q hle
    rw [h1]; exact_mod_cast (prod_range_sub_mul_lucasFactorial P Q hle).symm
/-- Non-vanishing of `lucasBinomInt P Q m n` for `n ≤ m` when `U(P, Q)` is non-degenerate. -/
theorem lucasBinomInt_ne_zero {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q) {m n : ℕ}
    (h : n ≤ m) : lucasBinomInt P Q m n ≠ 0 := fun h0 ↦
  lucasFactorial_ne_zero hU m (by
    have hid := lucasBinomInt_mul_lucasFactorial P Q h
    rwa [h0, zero_mul, zero_mul, eq_comm] at hid)
/-- Rational $l$-Lucasnomial coefficient $\binom{\sum_i a_i}{a_1, \dots, a_k}_U \in \mathbb{Q}$. -/
def lucasMultinom (P Q : ℤ) {k : ℕ} (a : Fin k → ℕ) : ℚ :=
  (lucasFactorial P Q (∑ i, a i) : ℚ) / ∏ i, (lucasFactorial P Q (a i) : ℚ)
theorem lucasMultinom_def (P Q : ℤ) {k : ℕ} (a : Fin k → ℕ) :
    lucasMultinom P Q a =
      (lucasFactorial P Q (∑ i, a i) : ℚ) / ∏ i, (lucasFactorial P Q (a i) : ℚ) := by
  unfold lucasMultinom; rfl
/-- Integer $l$-Lucasnomial coefficient as product of Lucasnomials of partial sums. -/
def lucasMultinomInt (P Q : ℤ) {k : ℕ} (a : Fin k → ℕ) : ℤ :=
  ∏ i : Fin k, lucasBinomInt P Q (∑ j ∈ Finset.univ.filter (· ≤ i), a j) (a i)
theorem lucasMultinomInt_def (P Q : ℤ) {k : ℕ} (a : Fin k → ℕ) :
    lucasMultinomInt P Q a =
      ∏ i : Fin k, lucasBinomInt P Q (∑ j ∈ Finset.univ.filter (· ≤ i), a j) (a i) := by
  unfold lucasMultinomInt; rfl
/-- Generalized factorial identity for `lucasMultinomInt`. -/
theorem lucasMultinomInt_mul_prod_lucasFactorial (P Q : ℤ) {k : ℕ} (a : Fin k → ℕ) :
    lucasMultinomInt P Q a * (∏ i : Fin k, lucasFactorial P Q (a i)) =
      lucasFactorial P Q (∑ i : Fin k, a i) := by
  induction k with
  | zero => simp [lucasMultinomInt]
  | succ k ih =>
    rw [lucasMultinomInt_def, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hcast : (∏ i : Fin k, lucasBinomInt P Q
          (∑ j ∈ (Finset.univ : Finset (Fin (k + 1))).filter (· ≤ i.castSucc), a j)
          (a i.castSucc)) = lucasMultinomInt P Q (a ∘ Fin.castSucc) := by
      rw [lucasMultinomInt_def]; refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 1
      rw [show (Finset.univ : Finset (Fin (k + 1))).filter (· ≤ i.castSucc) =
          ((Finset.univ : Finset (Fin k)).filter (· ≤ i)).image Fin.castSucc by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hj ↦ ⟨⟨j.val, lt_of_le_of_lt hj i.isLt⟩, hj, Fin.ext rfl⟩,
          fun ⟨j', hj', hEq⟩ ↦ hEq ▸ Fin.castSucc_le_castSucc_iff.mpr hj'⟩,
        Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective k h)]; rfl
    rw [hcast, show (Finset.univ : Finset (Fin (k + 1))).filter (· ≤ Fin.last k) = Finset.univ by
        ext; simp [Fin.le_last], Fin.sum_univ_castSucc]
    have ih' : lucasMultinomInt P Q (a ∘ Fin.castSucc) *
        (∏ i : Fin k, lucasFactorial P Q (a i.castSucc)) =
        lucasFactorial P Q (∑ i : Fin k, a i.castSucc) := ih (a ∘ Fin.castSucc)
    have hbin := lucasBinomInt_mul_lucasFactorial P Q
      (Nat.le_add_left (a (Fin.last k)) (∑ i : Fin k, a i.castSucc))
    rw [Nat.add_sub_cancel] at hbin
    linear_combination lucasBinomInt P Q ((∑ i : Fin k, a i.castSucc) + a (Fin.last k))
      (a (Fin.last k)) * lucasFactorial P Q (a (Fin.last k)) * ih' + hbin
/-- Casting `lucasMultinomInt P Q a` to `ℚ` equals `lucasMultinom P Q a` under non-degeneracy. -/
theorem cast_lucasMultinomInt_eq_lucasMultinom {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q)
    {k : ℕ} (a : Fin k → ℕ) : (lucasMultinomInt P Q a : ℚ) = lucasMultinom P Q a := by
  rw [lucasMultinom_def, eq_div_iff (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Int.cast_ne_zero.mpr (lucasFactorial_ne_zero hU (a i))), ← Int.cast_prod]
  exact_mod_cast lucasMultinomInt_mul_prod_lucasFactorial P Q a
/-- Non-vanishing of `lucasMultinomInt P Q a` when `U(P, Q)` is non-degenerate. -/
theorem lucasMultinomInt_ne_zero {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q) {k : ℕ}
    (a : Fin k → ℕ) : lucasMultinomInt P Q a ≠ 0 := fun h0 ↦
  lucasFactorial_ne_zero hU (∑ i, a i) (by
    have hid := lucasMultinomInt_mul_prod_lucasFactorial P Q a; rwa [h0, zero_mul, eq_comm] at hid)
/-- Rational central $l$-Lucasnomial coefficient $\binom{(l+1)n}{n}_{U,l} \in \mathbb{Q}$. -/
def centralLucasMultinom (P Q : ℤ) (l n : ℕ) : ℚ := lucasMultinom P Q (fun _ : Fin (l + 1) ↦ n)
theorem centralLucasMultinom_def (P Q : ℤ) (l n : ℕ) :
    centralLucasMultinom P Q l n = lucasMultinom P Q (fun _ : Fin (l + 1) ↦ n) := by
  unfold centralLucasMultinom; rfl
/-- Integer central $l$-Lucasnomial coefficient $\binom{(l+1)n}{n}_{U,l} \in \mathbb{Z}$. -/
def centralLucasMultinomInt (P Q : ℤ) (l n : ℕ) : ℤ :=
  lucasMultinomInt P Q (fun _ : Fin (l + 1) ↦ n)
theorem centralLucasMultinomInt_def (P Q : ℤ) (l n : ℕ) :
    centralLucasMultinomInt P Q l n = lucasMultinomInt P Q (fun _ : Fin (l + 1) ↦ n) := by
  unfold centralLucasMultinomInt; rfl
/-- Product expansion $\binom{(l+1)n}{n}_{U,l} = \prod_{i=1}^l \binom{(i+1)n}{n}_U$. -/
theorem centralLucasMultinomInt_eq_prod_Icc (P Q : ℤ) (l n : ℕ) :
    centralLucasMultinomInt P Q l n =
      ∏ i ∈ Finset.Icc 1 l, lucasBinomInt P Q ((i + 1) * n) n := by
  rw [centralLucasMultinomInt_def, lucasMultinomInt_def]
  trans ∏ i : Fin (l + 1), lucasBinomInt P Q ((i.val + 1) * n) n
  · refine Finset.prod_congr rfl fun i _ ↦ by
      rw [show (Finset.univ : Finset (Fin (l + 1))).filter (· ≤ i) = Finset.Iic i by ext; simp,
        Finset.sum_const, Fin.card_Iic, smul_eq_mul]
  · induction l with
    | zero => simp
    | succ m ih =>
      rw [Fin.prod_univ_castSucc, show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp), ← ih]; simp [Fin.val_last, mul_comm]
@[simp] theorem centralLucasMultinomInt_zero_left (P Q : ℤ) (n : ℕ) :
    centralLucasMultinomInt P Q 0 n = 1 := by rw [centralLucasMultinomInt_eq_prod_Icc]; simp
@[simp] theorem centralLucasMultinomInt_zero_right (P Q : ℤ) (l : ℕ) :
    centralLucasMultinomInt P Q l 0 = 1 := by rw [centralLucasMultinomInt_eq_prod_Icc]; simp
theorem cast_centralLucasMultinomInt_eq {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q)
    (l n : ℕ) : (centralLucasMultinomInt P Q l n : ℚ) = centralLucasMultinom P Q l n :=
  cast_lucasMultinomInt_eq_lucasMultinom hU _
theorem centralLucasMultinomInt_ne_zero {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q)
    (l n : ℕ) : centralLucasMultinomInt P Q l n ≠ 0 := lucasMultinomInt_ne_zero hU _
@[simp] theorem centralLucasMultinom_zero_right (P Q : ℤ) (l : ℕ) :
    centralLucasMultinom P Q l 0 = 1 := by simp [centralLucasMultinom, lucasMultinom]
/-- The $l$-Lucasnomial Catalan number $C_{U,l}(n) = U_{n+1}^{-l} \binom{(l+1)n}{n}_{U,l}$. -/
def lucasnomialCatalan (P Q : ℤ) (l n : ℕ) : ℚ :=
  centralLucasMultinom P Q l n / ((lucasSeqInt P Q (n + 1) : ℚ) ^ l)
theorem lucasnomialCatalan_def (P Q : ℤ) (l n : ℕ) :
    lucasnomialCatalan P Q l n =
      centralLucasMultinom P Q l n / ((lucasSeqInt P Q (n + 1) : ℚ) ^ l) := by
  unfold lucasnomialCatalan; rfl
@[simp] theorem lucasnomialCatalan_zero_right (P Q : ℤ) (l : ℕ) :
    lucasnomialCatalan P Q l 0 = 1 := by simp [lucasnomialCatalan]
@[simp] theorem lucasnomialCatalan_zero_left_of_ne_zero {P Q : ℤ} {n : ℕ}
    (hn : lucasFactorial P Q n ≠ 0) : lucasnomialCatalan P Q 0 n = 1 := by
  simp [lucasnomialCatalan_def, centralLucasMultinom_def, lucasMultinom_def, hn]
theorem lucasnomialCatalan_zero_left {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q) (n : ℕ) :
    lucasnomialCatalan P Q 0 n = 1 :=
  lucasnomialCatalan_zero_left_of_ne_zero (lucasFactorial_ne_zero hU n)
/-- Integrality of `lucasnomialCatalan` is equivalent to divisibility by `U_{n+1} ^ l`. -/
theorem exists_int_cast_eq_lucasnomialCatalan_iff {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) (l n : ℕ) :
    (∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q l n) ↔
      (lucasSeqInt P Q (n + 1)) ^ l ∣ centralLucasMultinomInt P Q l n := by
  have hden_ne : (lucasSeqInt P Q (n + 1) : ℚ) ^ l ≠ 0 :=
    pow_ne_zero l (Int.cast_ne_zero.mpr (hU.2.2 (n + 1) (Nat.succ_pos n)))
  rw [lucasnomialCatalan_def, ← cast_centralLucasMultinomInt_eq hU]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, Int.cast_injective (α := ℚ) (by
      rw [eq_div_iff hden_ne] at hz; push_cast; rw [mul_comm, hz])⟩,
    fun ⟨z, hz⟩ ↦ ⟨z, by rw [eq_div_iff hden_ne, hz]; push_cast; ring⟩⟩
/-- Sign invariance of integrality of $C_{U,l}(n)$ under $P \mapsto -P$ (`main.tex:494-497`). -/
theorem exists_int_cast_eq_lucasnomialCatalan_neg_left {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) (l n : ℕ) :
    (∃ z : ℤ, (z : ℚ) = lucasnomialCatalan (-P) Q l n) ↔
      (∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q l n) := by
  rw [exists_int_cast_eq_lucasnomialCatalan_iff (LucasSequence.isNonDegenerate_neg_left.mpr hU),
    exists_int_cast_eq_lucasnomialCatalan_iff hU, ← Int.natAbs_dvd_natAbs, ← Int.natAbs_dvd_natAbs,
    Int.natAbs_pow, Int.natAbs_pow, LucasSequence.lucasSeqInt_neg_left P Q (Nat.succ_pos n),
    centralLucasMultinomInt_eq_prod_Icc, centralLucasMultinomInt_eq_prod_Icc, Int.natAbs_prod,
    Int.natAbs_prod]
  have hprod : (∏ i ∈ Finset.Icc 1 l, (lucasBinomInt (-P) Q ((i + 1) * n) n).natAbs) =
      ∏ i ∈ Finset.Icc 1 l, (lucasBinomInt P Q ((i + 1) * n) n).natAbs :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [lucasBinomInt_neg_left, Int.natAbs_mul, Int.natAbs_pow]; simp
  rw [hprod, Int.natAbs_mul, Int.natAbs_pow]; simp
/-- Specializing `lucasnomialCatalan` to $(P, Q) = (2, 1)$ recovers `multinomialCatalan l n`. -/
theorem lucasnomialCatalan_two_one (l n : ℕ) :
    lucasnomialCatalan 2 1 l n = multinomialCatalan l n := by
  rw [lucasnomialCatalan_def, multinomialCatalan_def, centralLucasMultinom_def, lucasMultinom_def,
    lucasSeqInt_two_one]
  simp only [Finset.sum_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    lucasFactorial_two_one, Int.cast_natCast]
  congr 1
  · rw [div_eq_iff (pow_ne_zero (l + 1) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))]
    exact_mod_cast (centralMultinomial_mul_factorial_pow l n).symm
  · push_cast; rfl
/-- Multi-Catalan predicate: $C_{U,l}(n) \in \mathbb{Z}$ for all but finitely many $n \ge 1$. -/
def IsMultiCatalan (P Q : ℤ) (l : ℕ) : Prop :=
  {n : ℕ | 1 ≤ n ∧ ¬ ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q l n}.Finite
theorem isMultiCatalan_def (P Q : ℤ) (l : ℕ) :
    IsMultiCatalan P Q l =
      {n : ℕ | 1 ≤ n ∧ ¬ ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q l n}.Finite := by
  unfold IsMultiCatalan; rfl
@[simp, grind =] theorem isMultiCatalan_iff {P Q : ℤ} {l : ℕ} :
    IsMultiCatalan P Q l ↔
      {n : ℕ | 1 ≤ n ∧ ¬ ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q l n}.Finite := Iff.rfl
/-- Sign invariance of `IsMultiCatalan` under $P \mapsto -P$ for non-degenerate Lucas sequences. -/
theorem isMultiCatalan_neg_left {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q) (l : ℕ) :
    IsMultiCatalan (-P) Q l ↔ IsMultiCatalan P Q l := by
  simp only [isMultiCatalan_iff, exists_int_cast_eq_lucasnomialCatalan_neg_left hU]
private lemma dvd_lucasSeqInt_sub_pow_of_dvd_Q (P : ℤ) {Q d : ℤ} (hd : d ∣ Q) :
    ∀ k : ℕ, d ∣ lucasSeqInt P Q (k + 1) - P ^ k
  | 0 | 1 => by simp
  | k + 2 => by
    rw [show lucasSeqInt P Q (k + 3) - P ^ (k + 2) =
      P * (lucasSeqInt P Q (k + 2) - P ^ (k + 1)) - Q * lucasSeqInt P Q (k + 1) by
        rw [show k + 3 = (k + 1) + 2 from rfl, lucasSeqInt_add_two, pow_succ']; ring]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_lucasSeqInt_sub_pow_of_dvd_Q P hd (k + 1)) P)
      (dvd_mul_of_dvd_left hd _)
/-- Prime appearance characterization for regular Lucas sequences (`main.tex` line 499). -/
theorem exists_pos_dvd_lucasSeqInt_iff {P Q : ℤ} (hU : LucasSequence.IsRegular P Q) {p : ℕ}
    (hp : p.Prime) : (∃ n : ℕ, 1 ≤ n ∧ (p : ℤ) ∣ lucasSeqInt P Q n) ↔ ¬ (p : ℤ) ∣ Q := by
  refine ⟨fun ⟨n, hn, hdvd⟩ hpQ ↦ ?_, fun hpQ ↦
    ⟨lucasRank P Q p, lucasRank_pos P hp.one_lt.le (coprime_natAbs hp hpQ),
      dvd_lucasSeqInt_lucasRank P hp.one_lt.le (coprime_natAbs hp hpQ)⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hpow : (p : ℤ) ∣ P ^ k := by
    have h := dvd_sub hdvd (dvd_lucasSeqInt_sub_pow_of_dvd_Q P hpQ k); rwa [sub_sub_cancel] at h
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit
    (hU.2.isUnit_of_dvd' ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpow) hpQ)

/-! ### 2. Proposition 13: Laws of Apparition and Repetition -/

/-- Dyadic correction constant $\delta$ from Proposition 13 (`main.tex` line 512). -/
noncomputable def lucasDyadicDelta (P Q : ℤ) (p : ℕ) : ℕ :=
  if p = 2 ∧ ¬ (2 : ℤ) ∣ P then padicValInt 2 ((P ^ 2 - 3 * Q) / 2) else 0
theorem lucasDyadicDelta_def (P Q : ℤ) (p : ℕ) :
    lucasDyadicDelta P Q p =
      if p = 2 ∧ ¬ (2 : ℤ) ∣ P then padicValInt 2 ((P ^ 2 - 3 * Q) / 2) else 0 := by
  unfold lucasDyadicDelta; rfl
@[simp, grind =] theorem lucasDyadicDelta_of_ne_two (P Q : ℤ) {p : ℕ} (hp : p ≠ 2) :
    lucasDyadicDelta P Q p = 0 := by simp [lucasDyadicDelta, hp]
@[simp, grind =] theorem lucasDyadicDelta_of_dvd_P {P : ℤ} (Q : ℤ) (p : ℕ) (hP : (2 : ℤ) ∣ P) :
    lucasDyadicDelta P Q p = 0 := by simp [lucasDyadicDelta, hP]
theorem lucasDyadicDelta_two_of_not_dvd_P {P : ℤ} (Q : ℤ) (hP : ¬ (2 : ℤ) ∣ P) :
    lucasDyadicDelta P Q 2 = padicValInt 2 ((P ^ 2 - 3 * Q) / 2) := by simp [lucasDyadicDelta, hP]
@[simp] theorem lucasDyadicDelta_neg_left (P Q : ℤ) (p : ℕ) :
    lucasDyadicDelta (-P) Q p = lucasDyadicDelta P Q p := by simp [lucasDyadicDelta]
/-- Gated dyadic correction $\delta_x = \delta \cdot [x > 0]$ (`main.tex` line 514). -/
noncomputable def lucasDyadicDeltaAt (P Q : ℤ) (p x : ℕ) : ℕ :=
  if 0 < x then lucasDyadicDelta P Q p else 0
theorem lucasDyadicDeltaAt_def (P Q : ℤ) (p x : ℕ) :
    lucasDyadicDeltaAt P Q p x = if 0 < x then lucasDyadicDelta P Q p else 0 := by
  unfold lucasDyadicDeltaAt; rfl
@[simp, grind =] theorem lucasDyadicDeltaAt_zero (P Q : ℤ) (p : ℕ) :
    lucasDyadicDeltaAt P Q p 0 = 0 := by simp [lucasDyadicDeltaAt]
@[simp] theorem lucasDyadicDeltaAt_of_pos (P Q : ℤ) (p : ℕ) {x : ℕ} (hx : 0 < x) :
    lucasDyadicDeltaAt P Q p x = lucasDyadicDelta P Q p := by simp [lucasDyadicDeltaAt, hx]
@[simp] theorem lucasDyadicDeltaAt_of_ne_two (P Q : ℤ) {p : ℕ} (hp : p ≠ 2) (x : ℕ) :
    lucasDyadicDeltaAt P Q p x = 0 := by simp [lucasDyadicDeltaAt, hp]
@[simp] theorem lucasDyadicDeltaAt_of_dvd_P {P : ℤ} (Q : ℤ) (p x : ℕ) (hP : (2 : ℤ) ∣ P) :
    lucasDyadicDeltaAt P Q p x = 0 := by simp [lucasDyadicDeltaAt, hP]
private def lucasCompanion (P Q : ℤ) (n : ℕ) : ℤ :=
  2 * lucasSeqInt P Q (n + 1) - P * lucasSeqInt P Q n
private lemma lucasCompanion_add_two (P Q : ℤ) (n : ℕ) :
    lucasCompanion P Q (n + 2) = P * lucasCompanion P Q (n + 1) - Q * lucasCompanion P Q n := by
  simp only [lucasCompanion, show n + 2 + 1 = (n + 1) + 2 from rfl, lucasSeqInt_add_two]; ring
private lemma two_mul_lucasSeqInt_and_companion_add (P Q : ℤ) (m n : ℕ) :
    2 * lucasSeqInt P Q (m + n) =
        lucasSeqInt P Q m * lucasCompanion P Q n + lucasCompanion P Q m * lucasSeqInt P Q n ∧
      2 * lucasCompanion P Q (m + n) = lucasCompanion P Q m * lucasCompanion P Q n +
        (P ^ 2 - 4 * Q) * lucasSeqInt P Q m * lucasSeqInt P Q n := by
  induction m using Nat.twoStepInduction with
  | zero => simp [lucasCompanion]
  | one =>
    rw [show 1 + n = n + 1 by omega]
    dsimp only [lucasCompanion]
    simp only [Nat.reduceAdd, lucasSeqInt_add_two, lucasSeqInt_one, lucasSeqInt_zero]
    exact ⟨by ring, by ring⟩
  | more k ih0 ih1 =>
    rw [show k + 2 + n = (k + n) + 2 by omega, lucasSeqInt_add_two, lucasSeqInt_add_two,
      lucasCompanion_add_two, lucasCompanion_add_two]
    rw [show k + 1 + n = k + n + 1 by omega] at ih1
    exact ⟨by linear_combination P * ih1.1 - Q * ih0.1, by linear_combination P * ih1.2 - Q * ih0.2⟩
private lemma lucasCompanion_sq_sub_disc_mul_sq (P Q : ℤ) (n : ℕ) :
    lucasCompanion P Q n ^ 2 - (P ^ 2 - 4 * Q) * lucasSeqInt P Q n ^ 2 = 4 * Q ^ n := by
  induction n with
  | zero => simp [lucasCompanion]
  | succ n ih =>
    have h1 : 2 * lucasSeqInt P Q (n + 1) = P * lucasSeqInt P Q n + lucasCompanion P Q n := by
      simp only [lucasCompanion]; ring
    have h2 := (two_mul_lucasSeqInt_and_companion_add P Q 1 n).2
    rw [show 1 + n = n + 1 by omega, lucasSeqInt_one,
      show lucasCompanion P Q 1 = P by simp [lucasCompanion]; ring] at h2
    apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0); rw [pow_succ']
    linear_combination (2 * lucasCompanion P Q (n + 1) + P * lucasCompanion P Q n +
        (P ^ 2 - 4 * Q) * lucasSeqInt P Q n) * h2 - (P ^ 2 - 4 * Q) *
        (2 * lucasSeqInt P Q (n + 1) + P * lucasSeqInt P Q n + lucasCompanion P Q n) * h1 +
      4 * Q * ih
private lemma lucasSeqInt_two_mul (P Q : ℤ) (n : ℕ) :
    lucasSeqInt P Q (2 * n) = lucasSeqInt P Q n * lucasCompanion P Q n :=
  mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (by
    have h := (two_mul_lucasSeqInt_and_companion_add P Q n n).1; rw [← two_mul] at h; linarith)
private lemma lucasCompanion_two_mul (P Q : ℤ) (n : ℕ) :
    lucasCompanion P Q (2 * n) = lucasCompanion P Q n ^ 2 - 2 * Q ^ n :=
  mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (by
    have h := (two_mul_lucasSeqInt_and_companion_add P Q n n).2; rw [← two_mul] at h
    linear_combination h - lucasCompanion_sq_sub_disc_mul_sq P Q n)
private lemma lucasSeqInt_mul (P Q : ℤ) (k m : ℕ) :
    lucasSeqInt P Q (k * m) =
      lucasSeqInt P Q k * lucasSeqInt (lucasCompanion P Q k) (Q ^ k) m := by
  induction m using Nat.twoStepInduction with
  | zero | one => simp
  | more m ih0 ih1 =>
    rw [lucasSeqInt_add_two]; apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
    have h1 := two_mul_lucasSeqInt_and_companion_add P Q (k * m) k
    have h2 := (two_mul_lucasSeqInt_and_companion_add P Q (k * (m + 1)) k).1
    rw [show k * m + k = k * (m + 1) by ring] at h1
    rw [show k * (m + 1) + k = k * (m + 2) by ring] at h2
    linear_combination 2 * h2 + lucasSeqInt P Q k * h1.2 - lucasCompanion P Q k * h1.1 -
      lucasSeqInt P Q (k * m) * lucasCompanion_sq_sub_disc_mul_sq P Q k +
      4 * lucasCompanion P Q k * ih1 - 4 * Q ^ k * ih0
private lemma zsqrtd_pow_lucas (P Q : ℤ) (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (⟨lucasCompanion P Q k, lucasSeqInt P Q k⟩ : ℤ√(P ^ 2 - 4 * Q)) ^ m =
      ⟨2 ^ (m - 1) * lucasCompanion P Q (k * m), 2 ^ (m - 1) * lucasSeqInt P Q (k * m)⟩ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction n with
  | zero => simp
  | succ n ih =>
    have hadd := two_mul_lucasSeqInt_and_companion_add P Q (k * (n + 1)) k
    rw [show k * (n + 1) + k = k * (n + 1 + 1) by ring] at hadd
    rw [pow_succ _ (n + 1), ih (Nat.succ_pos n)]; ext <;> simp [pow_succ]
    · linear_combination -((2 : ℤ) ^ n * hadd.2)
    · linear_combination -((2 : ℤ) ^ n * hadd.1)
private lemma zsqrtd_zero_pow {d : ℤ} (u : ℤ) (j : ℕ) :
    (⟨0, u⟩ : ℤ√d) ^ j =
      if Even j then ⟨u ^ j * d ^ (j / 2), 0⟩ else ⟨0, u ^ j * d ^ (j / 2)⟩ := by
  induction j with
  | zero => ext <;> simp
  | succ j ih =>
    rw [pow_succ, ih]; rcases Nat.even_or_odd j with he | ho
    · simp only [he, Nat.not_even_iff_odd.mpr he.add_one, ↓reduceIte,
        show (j + 1) / 2 = j / 2 by obtain ⟨r, rfl⟩ := he; omega]; ext <;> simp [pow_succ]; ring
    · simp only [Nat.not_even_iff_odd.mpr ho, ho.add_one, ↓reduceIte,
        show (j + 1) / 2 = j / 2 + 1 by obtain ⟨r, rfl⟩ := ho; omega]; ext <;> simp [pow_succ]; ring
private lemma zsqrtd_pow_re_im {d : ℤ} (v u : ℤ) (m : ℕ) :
    ((⟨v, u⟩ : ℤ√d) ^ m).re = ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℤ) * v ^ (m - j) * ((⟨0, u⟩ : ℤ√d) ^ j).re ∧
      ((⟨v, u⟩ : ℤ√d) ^ m).im = ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℤ) * v ^ (m - j) * ((⟨0, u⟩ : ℤ√d) ^ j).im := by
  have hv : ∀ k : ℕ, (⟨v, 0⟩ : ℤ√d) ^ k = ⟨v ^ k, 0⟩ := fun k ↦ by
    induction k with
    | zero => ext <;> simp | succ k ih => rw [pow_succ, ih]; ext <;> simp [pow_succ]
  have hpow : (⟨v, u⟩ : ℤ√d) ^ m = ∑ j ∈ Finset.range (m + 1),
      (⟨(m.choose j : ℤ) * v ^ (m - j), 0⟩ : ℤ√d) * (⟨0, u⟩ : ℤ√d) ^ j := by
    rw [show (⟨v, u⟩ : ℤ√d) = ⟨0, u⟩ + ⟨v, 0⟩ by ext <;> simp, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hv, mul_comm ((⟨0, u⟩ : ℤ√d) ^ j), mul_comm _ (m.choose j : ℤ√d), ← mul_assoc]
    congr 1; ext <;> simp
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℤ√d),
      (∑ j ∈ s, f j).re = ∑ j ∈ s, (f j).re ∧ (∑ j ∈ s, f j).im = ∑ j ∈ s, (f j).im := by
    classical intro s f; induction s using Finset.induction_on with
    | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih.1, ih.2]
  rw [hpow]; exact ⟨(hsum _ _).1.trans (Finset.sum_congr rfl fun j _ ↦ by simp),
    (hsum _ _).2.trans (Finset.sum_congr rfl fun j _ ↦ by simp)⟩
private lemma cassini_lucasSeqInt (P Q : ℤ) (k : ℕ) :
    lucasSeqInt P Q (k + 1) ^ 2 - P * lucasSeqInt P Q (k + 1) * lucasSeqInt P Q k +
        Q * lucasSeqInt P Q k ^ 2 = Q ^ k := by
  induction k with | zero => simp | succ k ih =>
    rw [show k + 1 + 1 = k + 2 from rfl, lucasSeqInt_add_two, pow_succ']; linear_combination Q * ih
/-- Proposition 13(2) (`\label{lawsAandR}`, `main.tex:506`): $p \mid U_n \iff \rho \mid n$. -/
theorem dvd_lucasSeqInt_iff_lucasRank_dvd {P Q : ℤ} {p : ℕ} (hp : p.Prime)
    (hpQ : ¬ (p : ℤ) ∣ Q) (n : ℕ) : (p : ℤ) ∣ lucasSeqInt P Q n ↔ lucasRank P Q p ∣ n := by
  set ρ := lucasRank P Q p; have hcop := coprime_natAbs hp hpQ
  have hρ_pos : 1 ≤ ρ := lucasRank_pos P hp.one_lt.le hcop
  have hp_Uρ : (p : ℤ) ∣ lucasSeqInt P Q ρ := dvd_lucasSeqInt_lucasRank P hp.one_lt.le hcop
  refine ⟨fun hdvd ↦ ?_, fun hρn ↦ dvd_trans hp_Uρ (LucasSequence.lucasSeqInt_dvd_of_dvd P Q hρn)⟩
  rcases Nat.eq_zero_or_pos (n % ρ) with hrem0 | hr
  · exact Nat.dvd_of_mod_eq_zero hrem0
  · set q := n / ρ; set r := n % ρ
    obtain ⟨c, hc⟩ : (p : ℤ) ∣ lucasSeqInt P Q (ρ * q) :=
      dvd_trans hp_Uρ (LucasSequence.lucasSeqInt_dvd_of_dvd P Q ⟨q, rfl⟩)
    have hp_ndvd_succ : ¬ (p : ℤ) ∣ lucasSeqInt P Q (ρ * q + 1) := fun hsucc ↦
      hpQ ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n := ρ * q) (by
        rw [← cassini_lucasSeqInt P Q (ρ * q)]
        exact dvd_add (dvd_sub (dvd_pow hsucc two_ne_zero)
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hsucc P) _))
          (dvd_mul_of_dvd_right (dvd_pow ⟨c, hc⟩ two_ne_zero) Q)))
    have hadd := LucasSequence.lucasSeqInt_add_one P Q (ρ * q) (r - 1)
    rw [show ρ * q + (r - 1) + 1 = n by dsimp [q, r]; have := Nat.div_add_mod n ρ; omega,
      Nat.sub_add_cancel hr] at hadd
    have hp_mul : (p : ℤ) ∣ lucasSeqInt P Q (ρ * q + 1) * lucasSeqInt P Q r := by
      have hsub : (p : ℤ) ∣ lucasSeqInt P Q (ρ * q + 1) * lucasSeqInt P Q r - lucasSeqInt P Q n :=
        ⟨Q * lucasSeqInt P Q (r - 1) * c, by rw [hadd, hc]; ring⟩
      simpa using dvd_add hsub hdvd
    exact absurd (Nat.mod_lt n hρ_pos) (not_lt.mpr (lucasRank_le_of_dvd hp.one_lt.le hcop hr
      (((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hp_mul).resolve_left hp_ndvd_succ)))
/-- Proposition 13, part (1), $p = 2, 2 \mid \Delta$ (`main.tex` line 504): $\rho_U(2) = 2$. -/
theorem lucasRank_two_of_dvd_disc {P Q : ℤ} (hpQ : ¬ (2 : ℤ) ∣ Q)
    (hdisc : (2 : ℤ) ∣ P ^ 2 - 4 * Q) : lucasRank P Q 2 = 2 :=
  lucasRank_eq_two_of_dvd_P Nat.prime_two ((Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow
    (by have h := dvd_add hdisc (⟨2 * Q, by ring⟩ : (2 : ℤ) ∣ 4 * Q); rwa [sub_add_cancel] at h))
    hpQ
/-- Proposition 13, part (1), $p = 2, 2 \nmid \Delta$ (`main.tex` line 504): $\rho_U(2) = 3$. -/
theorem lucasRank_two_of_not_dvd_disc {P Q : ℤ} (hpQ : ¬ (2 : ℤ) ∣ Q)
    (hdisc : ¬ (2 : ℤ) ∣ P ^ 2 - 4 * Q) : lucasRank P Q 2 = 3 :=
  lucasRank_two_of_not_dvd_P
    (fun hP ↦ hdisc (dvd_sub (dvd_pow hP two_ne_zero) (⟨2 * Q, by ring⟩ : (2 : ℤ) ∣ 4 * Q))) hpQ
/-- Proposition 13, part (1), $p > 2$ (`\label{lawsAandR}`, `main.tex` line 504). -/
theorem lucasRank_dvd_sub_legendreSym {P Q : ℤ} {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (hpQ : ¬ (p : ℤ) ∣ Q) :
    (lucasRank P Q p : ℤ) ∣ (p : ℤ) - legendreSym p (P ^ 2 - 4 * Q) := by
  have hp : p.Prime := Fact.out; have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  set Δ := P ^ 2 - 4 * Q; have hpow := zsqrtd_pow_lucas P Q 1 hp.one_lt.le
  rw [one_mul, show lucasCompanion P Q 1 = P by simp [lucasCompanion]; ring, lucasSeqInt_one]
    at hpow
  obtain ⟨hre, him⟩ := zsqrtd_pow_re_im (d := Δ) P 1 p; rw [hpow] at hre him
  have h2_ne : (2 : ZMod p) ≠ 0 :=
    Ring.two_ne_zero (R := ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega)
  have h2_zmod : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne
  have hch0 : ∀ j, 0 < j → j < p → ((p.choose j : ℕ) : ZMod p) = 0 := fun j h0 hlt ↦
    (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.Prime.dvd_choose_self hp h0.ne' hlt)
  have hUp_zmod : (lucasSeqInt P Q p : ZMod p) = (legendreSym p Δ : ZMod p) := by
    have hcast := congrArg (Int.cast (R := ZMod p)) him; push_cast at hcast
    rw [h2_zmod, one_mul, Finset.sum_eq_single p (fun j hj hjp ↦ by
        rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj0
        · simp
        · simp [hch0 j hj0 (by have := Finset.mem_range.mp hj; omega)])
      (by simp), zsqrtd_zero_pow] at hcast
    simp only [Nat.not_even_iff_odd.mpr hp_odd, ↓reduceIte, Nat.choose_self, Nat.cast_one,
      Nat.sub_self, pow_zero, one_pow, mul_one, one_mul, Int.cast_pow] at hcast
    rw [hcast, legendreSym.eq_pow]
  have hVp_zmod : (lucasCompanion P Q p : ZMod p) = (P : ZMod p) := by
    have hcast := congrArg (Int.cast (R := ZMod p)) hre; push_cast at hcast
    rw [h2_zmod, one_mul, Finset.sum_eq_single 0 (fun j hj hj0 ↦ by
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) with hlt | rfl
        · simp [hch0 j (Nat.pos_of_ne_zero hj0) hlt]
        · simp [zsqrtd_zero_pow, Nat.not_even_iff_odd.mpr hp_odd])
      (by simp)] at hcast
    simpa [ZMod.pow_card] using hcast
  have hQ_ne : (Q : ZMod p) ≠ 0 := fun h0 ↦ hpQ ((ZMod.intCast_zmod_eq_zero_iff_dvd Q p).mp h0)
  have hrank : ∀ m : ℕ, (lucasSeqInt P Q m : ZMod p) = 0 → (lucasRank P Q p : ℤ) ∣ (m : ℤ) :=
    fun m h0 ↦ Int.ofNat_dvd.mpr ((dvd_lucasSeqInt_iff_lucasRank_dvd hp hpQ m).mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0))
  by_cases hΔ0 : (Δ : ZMod p) = 0
  · have hleg0 : legendreSym p Δ = 0 := (legendreSym.eq_zero_iff p Δ).mpr hΔ0
    rw [hleg0, sub_zero]; rw [hleg0, Int.cast_zero] at hUp_zmod; exact hrank p hUp_zmod
  · rcases legendreSym.eq_one_or_neg_one p hΔ0 with h1 | hm1
    · rw [h1, show (p : ℤ) - 1 = ((p - 1 : ℕ) : ℤ) by omega]; rw [h1, Int.cast_one] at hUp_zmod
      have hid := congrArg (Int.cast (R := ZMod p)) (show 2 * Q * lucasSeqInt P Q (p - 1) =
        P * lucasSeqInt P Q p - lucasCompanion P Q p by
          simp only [lucasCompanion, show p + 1 = (p - 1) + 2 by omega, lucasSeqInt_add_two,
            show p - 1 + 1 = p by omega]; ring)
      push_cast at hid; rw [hUp_zmod, hVp_zmod, mul_one, sub_self] at hid
      exact hrank (p - 1) ((mul_eq_zero.mp hid).resolve_left (mul_ne_zero h2_ne hQ_ne))
    · rw [hm1, sub_neg_eq_add, show (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) by push_cast; rfl]
      rw [hm1, Int.cast_neg, Int.cast_one] at hUp_zmod
      have hid := congrArg (Int.cast (R := ZMod p)) (show 2 * lucasSeqInt P Q (p + 1) =
        P * lucasSeqInt P Q p + lucasCompanion P Q p by simp only [lucasCompanion]; ring)
      push_cast at hid; rw [hUp_zmod, hVp_zmod, mul_neg_one, neg_add_cancel] at hid
      exact hrank (p + 1) ((mul_eq_zero.mp hid).resolve_left h2_ne)

private lemma padicValInt_add_of_pow_succ_dvd {p : ℕ} [Fact p.Prime] {a b : ℤ} (ha : a ≠ 0)
    (hb : (p : ℤ) ^ (padicValInt p a + 1) ∣ b) : padicValInt p (a + b) = padicValInt p a := by
  set e := padicValInt p a
  have hnot_a : ¬ (p : ℤ) ^ (e + 1) ∣ a := by
    rw [padicValInt_dvd_iff (e + 1) a]; push Not; exact ⟨ha, Nat.lt_succ_self e⟩
  have hnot_ab : ¬ (p : ℤ) ^ (e + 1) ∣ a + b := fun hab ↦
    hnot_a (by have h := dvd_sub hab hb; rwa [add_sub_cancel_right] at h)
  have hle : e ≤ padicValInt p (a + b) :=
    ((padicValInt_dvd_iff e (a + b)).mp (dvd_add (padicValInt_dvd a)
      (dvd_trans (pow_dvd_pow _ (Nat.le_succ e)) hb))).resolve_left
      fun h0 ↦ hnot_ab (h0 ▸ dvd_zero _)
  have : ¬ e + 1 ≤ padicValInt p (a + b) := fun hge ↦
    hnot_ab ((padicValInt_dvd_iff (e + 1) (a + b)).mpr (Or.inr hge))
  omega
private lemma padicValInt_lucasSeqInt_mul_of_odd_prime {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpQ : ¬ (p : ℤ) ∣ Q) {k m : ℕ} (hk : 1 ≤ k) (hpk : (p : ℤ) ∣ lucasSeqInt P Q k)
    (hm : 1 ≤ m) (hvm : padicValInt p (m : ℤ) ≤ 1) :
    padicValInt p (lucasSeqInt P Q (k * m)) =
      padicValInt p (lucasSeqInt P Q k) + padicValInt p (m : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  set u := lucasSeqInt P Q k; set v := lucasCompanion P Q k; set d := P ^ 2 - 4 * Q
  have hu_ne : u ≠ 0 := hU.2.2 k hk; set e := padicValInt p u
  have he_pos : 1 ≤ e := ((padicValInt_dvd_iff 1 u).mp (by simpa using hpk)).resolve_left hu_ne
  have hp_ndvd_2 : ¬ (p : ℤ) ∣ 2 := fun h2 ↦
    hp2 ((Nat.dvd_prime Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h2) |>.resolve_left hp.ne_one)
  have hp_ndvd_v : ¬ (p : ℤ) ∣ v := fun hpv ↦ by
    have h4Q : (p : ℤ) ∣ 4 * Q ^ k := by
      rw [← lucasCompanion_sq_sub_disc_mul_sq P Q k]
      exact dvd_sub (dvd_pow hpv two_ne_zero) (dvd_mul_of_dvd_right (dvd_pow hpk two_ne_zero) d)
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h4Q with hp4 | hpQk
    · exact hp_ndvd_2 ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n := 2) (by simpa using hp4))
    · exact hpQ ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpQk)
  have him := (zsqrtd_pow_re_im (d := d) v u m).2
  rw [zsqrtd_pow_lucas P Q k hm] at him; dsimp only at him
  have hsplit : 2 ^ (m - 1) * lucasSeqInt P Q (k * m) = (m : ℤ) * v ^ (m - 1) * u +
      ∑ j ∈ Finset.Ico 2 (m + 1), (m.choose j : ℤ) * v ^ (m - j) * ((⟨0, u⟩ : ℤ√d) ^ j).im := by
    rw [him, show Finset.range (m + 1) = {0, 1} ∪ Finset.Ico 2 (m + 1) by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_Ico]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp)]; simp [Finset.sum_insert]
  have hndvd_pow : ∀ {a : ℤ}, ¬ (p : ℤ) ∣ a → ∀ r : ℕ, padicValInt p (a ^ r) = 0 := fun ha r ↦
    padicValInt.eq_zero_of_not_dvd fun hd ↦ ha ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd)
  set T1 : ℤ := (m : ℤ) * v ^ (m - 1) * u
  have hm_ne : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv_ne : v ^ (m - 1) ≠ 0 := pow_ne_zero _ fun hv0 ↦ hp_ndvd_v (hv0 ▸ dvd_zero _)
  have hT1_val : padicValInt p T1 = e + padicValInt p (m : ℤ) := by
    rw [padicValInt.mul (mul_ne_zero hm_ne hv_ne) hu_ne, padicValInt.mul hm_ne hv_ne,
      hndvd_pow hp_ndvd_v, add_zero, add_comm]
  have htail : (p : ℤ) ^ (padicValInt p T1 + 1) ∣ ∑ j ∈ Finset.Ico 2 (m + 1),
      (m.choose j : ℤ) * v ^ (m - j) * ((⟨0, u⟩ : ℤ√d) ^ j).im := by
    refine Finset.dvd_sum fun j hj ↦ ?_; rw [zsqrtd_zero_pow]
    by_cases he : Even j
    · simp [he]
    · have hj3 : 3 ≤ j := by
        rcases eq_or_lt_of_le (Finset.mem_Ico.mp hj).1 with rfl | _
        · exact absurd even_two he
        · omega
      simp only [he, ↓reduceIte]
      have hle : padicValInt p T1 + 1 ≤ e * j := by rw [hT1_val]; nlinarith
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow _ hle)
        (by rw [pow_mul]; exact pow_dvd_pow_of_dvd (padicValInt_dvd u) j)) _) _
  have hsum := padicValInt_add_of_pow_succ_dvd (mul_ne_zero (mul_ne_zero hm_ne hv_ne) hu_ne) htail
  rw [← hsplit, padicValInt.mul (pow_ne_zero _ (by decide)) (hU.2.2 (k * m) (Nat.mul_pos hk hm)),
    hndvd_pow hp_ndvd_2, zero_add] at hsum; exact hsum.trans hT1_val
private lemma padicValInt_two_eq_one_of_sq_sub_two_mul {a b : ℤ} (h2a : (2 : ℤ) ∣ a)
    (h2b : ¬ (2 : ℤ) ∣ b) : padicValInt 2 (a ^ 2 - 2 * b) = 1 ∧ (2 : ℤ) ∣ a ^ 2 - 2 * b := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; obtain ⟨c, rfl⟩ := h2a
  have h2d : (2 : ℤ) ∣ (2 * c) ^ 2 - 2 * b := ⟨2 * c ^ 2 - b, by ring⟩
  have h4n : ¬ (4 : ℤ) ∣ (2 * c) ^ 2 - 2 * b := fun ⟨m, hm⟩ ↦
    h2b ⟨c ^ 2 - m, mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (by linear_combination -hm)⟩
  have hge1 := ((padicValInt_dvd_iff (p := 2) 1 ((2 * c) ^ 2 - 2 * b)).mp
    (by simpa using h2d)).resolve_left fun h0 ↦ h4n (h0 ▸ dvd_zero _)
  have : ¬ 2 ≤ padicValInt 2 ((2 * c) ^ 2 - 2 * b) := fun hge2 ↦
    h4n (by simpa using (padicValInt_dvd_iff (p := 2) 2 _).mpr (Or.inr hge2))
  exact ⟨by omega, h2d⟩
private lemma padicValInt_two_mul_pow_of_even_companion {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) (h2Q : ¬ (2 : ℤ) ∣ Q) {k : ℕ} (hk : 1 ≤ k)
    (hvk_dvd : (2 : ℤ) ∣ lucasCompanion P Q k) :
    ∀ t : ℕ, padicValInt 2 (lucasSeqInt P Q (2 * k * 2 ^ t)) =
      padicValInt 2 (lucasSeqInt P Q (2 * k)) + t := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  suffices hall : ∀ t : ℕ,
      padicValInt 2 (lucasSeqInt P Q (2 * k * 2 ^ t)) =
        padicValInt 2 (lucasSeqInt P Q (2 * k)) + t ∧
      padicValInt 2 (lucasCompanion P Q (2 * k * 2 ^ t)) = 1 ∧
      (2 : ℤ) ∣ lucasCompanion P Q (2 * k * 2 ^ t) from fun t ↦ (hall t).1
  have hQpow : ∀ r : ℕ, ¬ (2 : ℤ) ∣ Q ^ r := fun r h ↦
    h2Q ((Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h)
  intro t; induction t with
  | zero =>
    obtain ⟨hv, hd⟩ := padicValInt_two_eq_one_of_sq_sub_two_mul hvk_dvd (hQpow k)
    rw [← lucasCompanion_two_mul] at hv hd; simp [hv, hd]
  | succ t ih =>
    rcases ih with ⟨ihU, ihV_val, ihV_dvd⟩
    have hidx : 2 * k * 2 ^ (t + 1) = 2 * (2 * k * 2 ^ t) := by ring
    have hpos : 0 < 2 * k * 2 ^ t :=
      Nat.mul_pos (Nat.mul_pos (by decide) hk) (pow_pos (by decide) t)
    have hV_ne : lucasCompanion P Q (2 * k * 2 ^ t) ≠ 0 := fun h0 ↦
      hU.2.2 (2 * (2 * k * 2 ^ t)) (Nat.mul_pos (by decide) hpos)
        (by rw [lucasSeqInt_two_mul, h0, mul_zero])
    obtain ⟨hv, hd⟩ := padicValInt_two_eq_one_of_sq_sub_two_mul ihV_dvd (hQpow _)
    rw [← lucasCompanion_two_mul] at hv hd
    refine ⟨?_, hidx ▸ hv, hidx ▸ hd⟩
    rw [hidx, lucasSeqInt_two_mul, padicValInt.mul (hU.2.2 _ hpos) hV_ne, ihU, ihV_val, add_assoc]

/-- Proposition 13, part (3) (`\label{lawsAandR}`, `main.tex` line 508): for any non-degenerate
Lucas sequence $U(P, Q)$, prime $p \nmid Q$ of rank $\rho = \rho_U(p)$, and $m \ge 1$,
$v_p(U_{\rho m}) = v_p(U_\rho) + v_p(m) + \delta_{v_p(m)}$. -/
theorem padicValInt_lucasSeqInt_lucasRank_mul {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q)
    {p : ℕ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q) {m : ℕ} (hm : 1 ≤ m) :
    padicValInt p (lucasSeqInt P Q (lucasRank P Q p * m)) =
      padicValInt p (lucasSeqInt P Q (lucasRank P Q p)) + padicValNat p m +
        lucasDyadicDeltaAt P Q p (padicValNat p m) := by
  have : Fact p.Prime := ⟨hp⟩; set ρ := lucasRank P Q p; have hcop := coprime_natAbs hp hpQ
  have hρ_pos : 1 ≤ ρ := lucasRank_pos P hp.one_lt.le hcop
  have hp_Uρ : (p : ℤ) ∣ lucasSeqInt P Q ρ := dvd_lucasSeqInt_lucasRank P hp.one_lt.le hcop
  set x := padicValNat p m; have hm_ne : m ≠ 0 := by omega
  have hpx_dvd : p ^ x ∣ m := by
    rw [show x = multiplicity p m from Nat.padicValNat_def]; exact pow_multiplicity_dvd p m
  set M := m / p ^ x; have hm_eq : m = p ^ x * M := (Nat.mul_div_cancel' hpx_dvd).symm
  have hM_pos : 1 ≤ M := Nat.pos_of_ne_zero fun hM0 ↦ hm_ne (by rw [hm_eq, hM0, mul_zero])
  have hp_ndvd_M : ¬ p ∣ M := fun ⟨c, hc⟩ ↦ by
    have hle : x + 1 ≤ multiplicity p m :=
      (multiplicity_dvd_iff_le hm_ne).mp ⟨c, by rw [hm_eq, hc, pow_succ]; ring⟩
    rw [← Nat.padicValNat_def] at hle; change x + 1 ≤ x at hle; omega
  by_cases hp2 : p = 2
  · subst hp2
    have hpow_step : ∀ y : ℕ, padicValInt 2 (lucasSeqInt P Q (ρ * 2 ^ y)) =
        padicValInt 2 (lucasSeqInt P Q ρ) + y + lucasDyadicDeltaAt P Q 2 y := fun y ↦ by
      by_cases h2P : (2 : ℤ) ∣ P
      · rw [lucasDyadicDeltaAt_of_dvd_P Q 2 y h2P, add_zero,
          show ρ = 2 from lucasRank_eq_two_of_dvd_P Nat.prime_two h2P hpQ]
        exact padicValInt_two_mul_pow_of_even_companion hU hpQ le_rfl
          (by rw [show lucasCompanion P Q 1 = P by simp [lucasCompanion]; ring]; exact h2P) y
      · rw [show ρ = 3 from lucasRank_two_of_not_dvd_P h2P hpQ]
        cases y with
        | zero => simp
        | succ s =>
          rw [lucasDyadicDeltaAt_of_pos P Q 2 (Nat.succ_pos s),
            lucasDyadicDelta_two_of_not_dvd_P Q h2P]
          have hV3 : lucasCompanion P Q 3 = P * (P ^ 2 - 3 * Q) := by
            rw [lucasCompanion, LucasSequence.lucasSeqInt_four, lucasSeqInt_three]; ring
          have hP2_3Q_ne : P ^ 2 - 3 * Q ≠ 0 := right_ne_zero_of_mul
            (by rw [← LucasSequence.lucasSeqInt_six]; exact hU.2.2 6 (by decide))
          obtain ⟨c, hc⟩ : (2 : ℤ) ∣ P ^ 2 - 3 * Q := by
            rw [show P = 2 * (P / 2) + 1 by omega, show Q = 2 * (Q / 2) + 1 by omega]
            exact ⟨2 * (P / 2) ^ 2 + 2 * (P / 2) - 3 * (Q / 2) - 1, by ring⟩
          have hU6_val : padicValInt 2 (lucasSeqInt P Q 6) =
              padicValInt 2 (lucasSeqInt P Q 3) + (1 + padicValInt 2 c) := by
            rw [show (6 : ℕ) = 2 * 3 from rfl, lucasSeqInt_two_mul,
              padicValInt.mul (hU.2.2 3 (by decide)) (hV3 ▸ mul_ne_zero hU.1 hP2_3Q_ne), hV3,
              padicValInt.mul hU.1 hP2_3Q_ne, padicValInt.eq_zero_of_not_dvd h2P, zero_add, hc,
              padicValInt.mul (by decide) fun h0 ↦ hP2_3Q_ne (by simp [hc, h0]),
              show padicValInt 2 2 = 1 from padicValInt_self]
          rw [show 3 * 2 ^ (s + 1) = 2 * 3 * 2 ^ s by ring,
            padicValInt_two_mul_pow_of_even_companion hU hpQ (by decide)
              (by rw [hV3, hc]; exact ⟨P * c, by ring⟩) s,
            show 2 * 3 = 6 from rfl, hU6_val, hc, Int.mul_ediv_cancel_left c (by decide)]; omega
    set k := ρ * 2 ^ x
    have h2_WM : ¬ (2 : ℤ) ∣ lucasSeqInt (lucasCompanion P Q k) (Q ^ k) M := fun hd ↦
      hp_ndvd_M ((dvd_lucasSeqInt_iff_even_of_dvd_P Nat.prime_two
        (dvd_sub ⟨lucasSeqInt P Q (k + 1), rfl⟩ (dvd_mul_of_dvd_right
          (dvd_trans hp_Uρ (LucasSequence.lucasSeqInt_dvd_of_dvd P Q ⟨2 ^ x, rfl⟩)) P))
        (fun hq ↦ hpQ ((Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow hq)) M).mp hd)
    have hUkM_ne : lucasSeqInt P Q k * lucasSeqInt (lucasCompanion P Q k) (Q ^ k) M ≠ 0 := by
      rw [← lucasSeqInt_mul]
      exact hU.2.2 _ (Nat.mul_pos (Nat.mul_pos hρ_pos (pow_pos (by decide) x)) hM_pos)
    rw [show ρ * m = k * M by rw [hm_eq]; ring, lucasSeqInt_mul P Q k M,
      padicValInt.mul (left_ne_zero_of_mul hUkM_ne) (right_ne_zero_of_mul hUkM_ne),
      padicValInt.eq_zero_of_not_dvd h2_WM, add_zero]; exact hpow_step x
  · rw [lucasDyadicDeltaAt_of_ne_two P Q hp2, add_zero]
    have hpow_step : ∀ s : ℕ, padicValInt p (lucasSeqInt P Q (ρ * p ^ s)) =
        padicValInt p (lucasSeqInt P Q ρ) + s := fun s ↦ by
      induction s with | zero => simp | succ s ih =>
        have hstep := padicValInt_lucasSeqInt_mul_of_odd_prime hU hp hp2 hpQ
          (Nat.mul_pos hρ_pos (pow_pos hp.pos s))
          (dvd_trans hp_Uρ (LucasSequence.lucasSeqInt_dvd_of_dvd P Q ⟨p ^ s, rfl⟩)) hp.one_lt.le
          (by rw [padicValInt_self])
        rw [show ρ * p ^ (s + 1) = (ρ * p ^ s) * p by ring, hstep, padicValInt_self, ih, add_assoc]
    have hvM : padicValInt p (M : ℤ) = 0 :=
      padicValInt.eq_zero_of_not_dvd fun hd ↦ hp_ndvd_M (Int.natCast_dvd_natCast.mp hd)
    have hfin := padicValInt_lucasSeqInt_mul_of_odd_prime hU hp hp2 hpQ
      (Nat.mul_pos hρ_pos (pow_pos hp.pos x))
      (dvd_trans hp_Uρ (LucasSequence.lucasSeqInt_dvd_of_dvd P Q ⟨p ^ x, rfl⟩)) hM_pos
      (by rw [hvM]; exact Nat.zero_le 1)
    rw [hm_eq, show ρ * (p ^ x * M) = (ρ * p ^ x) * M by ring, hfin, hvM, add_zero, hpow_step]

/-! ### 3. Theorem 14 (Kummer's Rule for Lucasnomials) and Corollary 15 -/

private lemma padicValNat_choose_three {p : ℕ} (hp : p.Prime) (a b c : ℕ) :
    padicValNat p ((a + b + c).factorial) =
      padicValNat p a.factorial + padicValNat p b.factorial + padicValNat p c.factorial +
        multinomialCarries p ![a, b, c] := by
  have hmul : ∀ x y : ℕ, padicValNat p (x + y).factorial =
      padicValNat p x.factorial + padicValNat p y.factorial + baseCarries p x y := fun x y ↦ by
    rw [← padicValNat_choose_add_eq_baseCarries hp x y,
      ← Nat.add_choose_mul_factorial_mul_factorial x y,
      pv_mul hp (mul_ne_zero (Nat.choose_pos (Nat.le_add_left y x)).ne' (Nat.factorial_ne_zero x))
        (Nat.factorial_ne_zero y),
      pv_mul hp (Nat.choose_pos (Nat.le_add_left y x)).ne' (Nat.factorial_ne_zero x)]; omega
  rw [multinomialCarries_three, hmul (a + b) c, hmul a b]; omega

/-- Valuation of `lucasFactorial P Q N` (`main.tex` lines 529–539). -/
theorem padicValInt_lucasFactorial {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q)
    {p : ℕ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q) (N : ℕ) :
    padicValInt p (lucasFactorial P Q N) =
      (N / lucasRank P Q p) * padicValInt p (lucasSeqInt P Q (lucasRank P Q p)) +
        padicValNat p (N / lucasRank P Q p).factorial +
        lucasDyadicDelta P Q p * (N / (lucasRank P Q p * p)) := by
  have : Fact p.Prime := ⟨hp⟩; set ρ := lucasRank P Q p
  have hρ_pos : 1 ≤ ρ := lucasRank_pos P hp.one_lt.le (coprime_natAbs hp hpQ)
  induction N with | zero => simp [Nat.padicValNat_def] | succ N ih =>
    rw [lucasFactorial_succ, padicValInt.mul (lucasFactorial_ne_zero hU N)
        (hU.2.2 (N + 1) (Nat.succ_pos N)), ih]
    by_cases hdiv : ρ ∣ N + 1
    · obtain ⟨m, hm⟩ := hdiv
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hm
      have hN_div : N / ρ = m - 1 := by
        rw [show N = ρ * (m - 1) + (ρ - 1) by
          have := Nat.le_mul_of_pos_right ρ hm_pos; rw [Nat.mul_sub, mul_one]; omega,
          Nat.mul_add_div hρ_pos, Nat.div_eq_of_lt (by omega), add_zero]
      have hm_eq : (N + 1) / ρ = m := by rw [hm, Nat.mul_div_cancel_left m hρ_pos]
      have hfac_val : padicValNat p m.factorial =
          padicValNat p (m - 1).factorial + padicValNat p m := by
        conv_lhs => rw [← Nat.sub_add_cancel hm_pos]
        rw [Nat.factorial_succ, Nat.sub_add_cancel hm_pos, pv_mul hp (by omega)
          (Nat.factorial_ne_zero _), add_comm]
      have hdiv_step : (N + 1) / (ρ * p) = N / (ρ * p) + (if p ∣ m then 1 else 0) := by
        rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hm_eq, hN_div]
        conv_lhs => rw [← Nat.sub_add_cancel hm_pos]
        by_cases hpm : p ∣ m
        · simpa [hpm] using Nat.succ_div_of_dvd (by rwa [Nat.sub_add_cancel hm_pos])
        · simpa [hpm] using Nat.succ_div_of_not_dvd (by rwa [Nat.sub_add_cancel hm_pos])
      have hdelta : lucasDyadicDeltaAt P Q p (padicValNat p m) =
          lucasDyadicDelta P Q p * (if p ∣ m then 1 else 0) := by
        by_cases hpm : p ∣ m <;> simp [hpm, pv_pos_iff hp (by omega : m ≠ 0), pv_zero hp]
      have hm_mul : m * padicValInt p (lucasSeqInt P Q ρ) =
          (m - 1) * padicValInt p (lucasSeqInt P Q ρ) + padicValInt p (lucasSeqInt P Q ρ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm_pos]; rw [add_mul, one_mul]
      rw [hm_eq, hN_div, hdiv_step, mul_add, hfac_val, hm,
        padicValInt_lucasSeqInt_lucasRank_mul hU hp hpQ hm_pos, hdelta]
      dsimp only [ρ] at hm_mul ⊢; omega
    · rw [padicValInt.eq_zero_of_not_dvd (z := lucasSeqInt P Q (N + 1))
          (by rwa [dvd_lucasSeqInt_iff_lucasRank_dvd hp hpQ]),
        add_zero, Nat.succ_div_of_not_dvd hdiv,
        Nat.succ_div_of_not_dvd fun h ↦ hdiv (dvd_trans ⟨p, rfl⟩ h)]
/-- Fractional-part threshold equivalence `1 ≤ fract(m / ρ) + fract(n / ρ) ↔ ρ ≤ m % ρ + n % ρ`. -/
theorem one_le_fract_div_add_fract_div_iff {ρ : ℕ} (hρ : 1 ≤ ρ) (m n : ℕ) :
    (1 : ℚ) ≤ Int.fract ((m : ℚ) / ρ) + Int.fract ((n : ℚ) / ρ) ↔ ρ ≤ m % ρ + n % ρ := by
  rw [Int.fract_div_natCast_eq_div_natCast_mod, Int.fract_div_natCast_eq_div_natCast_mod,
    ← add_div, one_le_div (by exact_mod_cast hρ)]; exact_mod_cast Iff.rfl
private lemma div_add_add_of_carry {d : ℕ} (hd : 0 < d) (a b c : ℕ) (hc : c ≤ 1) :
    (a + b + c) / d = a / d + b / d + (if d ≤ a % d + b % d + c then 1 else 0) := by
  have ha := Nat.div_add_mod a d; have hb := Nat.div_add_mod b d
  have := Nat.mod_lt a hd; have := Nat.mod_lt b hd
  by_cases hcarry : d ≤ a % d + b % d + c
  · simp only [hcarry, ↓reduceIte]
    rw [show a + b + c = d * (a / d + b / d + 1) + (a % d + b % d + c - d) by
        rw [mul_add, mul_add, mul_one]; omega,
      Nat.mul_add_div hd, Nat.div_eq_of_lt (show a % d + b % d + c - d < d by omega), add_zero]
  · simp only [hcarry, ↓reduceIte, add_zero]
    rw [show a + b + c = d * (a / d + b / d) + (a % d + b % d + c) by rw [mul_add]; omega,
      Nat.mul_add_div hd, Nat.div_eq_of_lt (show a % d + b % d + c < d by omega), add_zero]
/-- Theorem 14 (Kummer's rule for Lucasnomials, `main.tex` lines 529–539). -/
theorem padicValInt_lucasBinomInt {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q)
    {p : ℕ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q) (m n : ℕ) :
    let ρ := lucasRank P Q p; let c0 := if ρ ≤ m % ρ + n % ρ then 1 else 0
    padicValInt p (lucasBinomInt P Q (m + n) n) =
      c0 * padicValInt p (lucasSeqInt P Q ρ) + multinomialCarries p ![m / ρ, n / ρ, c0] +
        (if p ≤ (m / ρ) % p + (n / ρ) % p + c0 then lucasDyadicDelta P Q p else 0) := by
  intro ρ c0; have : Fact p.Prime := ⟨hp⟩
  have hρ_pos : 1 ≤ ρ := lucasRank_pos P hp.one_lt.le (coprime_natAbs hp hpQ)
  have hmul := lucasBinomInt_mul_lucasFactorial P Q (Nat.le_add_left n m)
  rw [Nat.add_sub_cancel] at hmul; have hval := congrArg (padicValInt p) hmul
  rw [padicValInt.mul (mul_ne_zero (lucasBinomInt_ne_zero hU (Nat.le_add_left n m))
      (lucasFactorial_ne_zero hU n)) (lucasFactorial_ne_zero hU m),
    padicValInt.mul (lucasBinomInt_ne_zero hU (Nat.le_add_left n m)) (lucasFactorial_ne_zero hU n),
    padicValInt_lucasFactorial hU hp hpQ (m + n), padicValInt_lucasFactorial hU hp hpQ n,
    padicValInt_lucasFactorial hU hp hpQ m] at hval
  change _ + (n / ρ * padicValInt p (lucasSeqInt P Q ρ) + padicValNat p (n / ρ).factorial +
      _ * (n / (ρ * p))) + (m / ρ * padicValInt p (lucasSeqInt P Q ρ) +
      padicValNat p (m / ρ).factorial + _ * (m / (ρ * p))) =
    (m + n) / ρ * padicValInt p (lucasSeqInt P Q ρ) + padicValNat p ((m + n) / ρ).factorial +
      _ * ((m + n) / (ρ * p)) at hval
  have hdivρ : (m + n) / ρ = m / ρ + n / ρ + c0 := by
    simpa [c0] using div_add_add_of_carry hρ_pos m n 0 (Nat.zero_le 1)
  have hdivρp : (m + n) / (ρ * p) =
      m / (ρ * p) + n / (ρ * p) + (if p ≤ (m / ρ) % p + (n / ρ) % p + c0 then 1 else 0) := by
    rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdivρ]
    exact div_add_add_of_carry hp.pos (m / ρ) (n / ρ) c0 (by dsimp [c0]; split_ifs <;> omega)
  have hc0_fac : padicValNat p c0.factorial = 0 := by
    rw [show c0.factorial = 1 by dsimp [c0]; split_ifs <;> simp]; exact pv_zero hp hp.not_dvd_one
  rw [show padicValNat p ((m + n) / ρ).factorial = padicValNat p (m / ρ).factorial +
      padicValNat p (n / ρ).factorial + multinomialCarries p ![m / ρ, n / ρ, c0] by
        rw [hdivρ, padicValNat_choose_three hp (m / ρ) (n / ρ) c0, hc0_fac, add_zero],
    hdivρ, hdivρp, add_mul, add_mul, mul_add, mul_add] at hval
  by_cases hcarry : p ≤ (m / ρ) % p + (n / ρ) % p + c0 <;> simp only [hcarry, ↓reduceIte] at hval ⊢
  · rw [mul_one] at hval; omega
  · rw [mul_zero, add_zero] at hval; omega
/-- Literal fractional-part / floor form of Theorem 14 (`main.tex` lines 529–539). -/
theorem padicValInt_lucasBinomInt_fract {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q)
    {p : ℕ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q) (m n : ℕ) :
    let ρ := lucasRank P Q p
    let c0 := if (1 : ℚ) ≤ Int.fract ((m : ℚ) / ρ) + Int.fract ((n : ℚ) / ρ) then 1 else 0
    padicValInt p (lucasBinomInt P Q (m + n) n) =
      c0 * padicValInt p (lucasSeqInt P Q ρ) +
        multinomialCarries p ![⌊(m : ℚ) / ρ⌋₊, ⌊(n : ℚ) / ρ⌋₊, c0] +
        (if p ≤ ⌊(m : ℚ) / ρ⌋₊ % p + ⌊(n : ℚ) / ρ⌋₊ % p + c0 then
          lucasDyadicDelta P Q p else 0) := by
  simpa only [Nat.floor_div_eq_div (K := ℚ),
      one_le_fract_div_add_fract_div_iff (lucasRank_pos P hp.one_lt.le (coprime_natAbs hp hpQ))]
    using padicValInt_lucasBinomInt hU hp hpQ m n
private lemma padicValInt_prod_ne_zero {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι)
    (f : ι → ℤ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValInt p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValInt p (f i) := by
  have : Fact p.Prime := ⟨hp⟩; classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    have hs : ∀ y ∈ s, f y ≠ 0 := fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)
    rw [Finset.prod_insert hxs, Finset.sum_insert hxs,
      padicValInt.mul (hf x (Finset.mem_insert_self x s)) (Finset.prod_ne_zero_iff.mpr hs), ih hs]
/-- Corollary 15 (`\label{TLucMultiVal}`, `main.tex:544-565`) for `lucasMultinomInt`. -/
theorem padicValInt_lucasMultinomInt {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q)
    {p : ℕ} (hp : p.Prime) (l : ℕ) (a : Fin (l + 1) → ℕ) :
    padicValInt p (lucasMultinomInt P Q a) = ∑ i : Fin l, padicValInt p
      (lucasBinomInt P Q (∑ j ∈ Finset.univ.filter (· ≤ i.succ), a j) (a i.succ)) := by
  rw [lucasMultinomInt_def, Fin.prod_univ_succ,
    show lucasBinomInt P Q (∑ j ∈ Finset.univ.filter (· ≤ 0), a j) (a 0) = 1 by
      rw [show (Finset.univ : Finset (Fin (l + 1))).filter (· ≤ 0) = {0} by ext; simp,
        Finset.sum_singleton, lucasBinomInt_self], one_mul]
  exact padicValInt_prod_ne_zero hp Finset.univ _ fun i _ ↦
    lucasBinomInt_ne_zero hU (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (by simp))
/-- Corollary 15 (`\label{TLucMultiVal}`, `main.tex:544-565`) for `centralLucasMultinomInt`. -/
theorem padicValInt_centralLucasMultinomInt {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q)
    {p : ℕ} (hp : p.Prime) (l n : ℕ) :
    padicValInt p (centralLucasMultinomInt P Q l n) =
      ∑ i ∈ Finset.Icc 1 l, padicValInt p (lucasBinomInt P Q ((i + 1) * n) n) := by
  rw [centralLucasMultinomInt_eq_prod_Icc]
  exact padicValInt_prod_ne_zero hp (Finset.Icc 1 l) _ fun i hi ↦
    lucasBinomInt_ne_zero hU (Nat.le_mul_of_pos_left n (by have := (Finset.mem_Icc.mp hi).1; omega))

/-! ### 4. Lemmas 17 and 18: Valuation Formulas for `lucasBinomInt P Q ((i + 1) * n) n` -/

private lemma two_le_lucasRank {P : ℤ} (Q : ℤ) {p : ℕ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q) :
    2 ≤ lucasRank P Q p := by
  have hcop := coprime_natAbs hp hpQ; have hpos := lucasRank_pos P hp.one_lt.le hcop
  by_contra! hlt; have hd := dvd_lucasSeqInt_lucasRank P hp.one_lt.le hcop
  rw [show lucasRank P Q p = 1 by omega, lucasSeqInt_one] at hd
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd)
private lemma add_one_carries_eq_padicValNat {p : ℕ} (hp : p.Prime) (A : ℕ) :
    baseCarries p A 1 = padicValNat p (A + 1) := by
  rw [← padicValNat_choose_add_eq_baseCarries hp A 1, Nat.choose_one_right]
private lemma baseCarries_assoc {p : ℕ} (hp : p.Prime) (a b c : ℕ) :
    baseCarries p a b + baseCarries p (a + b) c =
      baseCarries p b c + baseCarries p a (b + c) := by
  have h1 := padicValNat_choose_three hp a b c; have h2 := padicValNat_choose_three hp b c a
  rw [multinomialCarries_three] at h1 h2
  rw [show b + c + a = a + b + c by ring, baseCarries_comm p (b + c) a] at h2; omega
private lemma not_dvd_mul_pow_sub_one {p j K : ℕ} (hp : p.Prime) (hj : 1 ≤ j) (hK : 1 ≤ K) :
    ¬ p ∣ K * p ^ j - 1 := fun hd ↦
  hp.not_dvd_one (by
    have h := Nat.dvd_sub (dvd_mul_of_dvd_right (dvd_pow_self p (by omega : j ≠ 0)) K) hd
    rwa [Nat.sub_sub_self (Nat.mul_pos hK (pow_pos hp.pos j))] at h)
private lemma baseCarries_mul_add_N_add_one {p j A B : ℕ} (hp : p.Prime) (hj : 1 ≤ j) :
    baseCarries p (A * p ^ j + (p ^ j - 1)) (B * p ^ j + (p ^ j - 1)) =
      baseCarries p A B + j + padicValNat p (A + B + 1) := by
  set N := p ^ j - 1
  have hpj2 : 2 ≤ p ^ j := le_trans hp.two_le (le_self_pow₀ hp.one_lt.le (by omega))
  have hlt : ∀ {r}, r < p ^ j → ∀ X, baseCarries p (X * p ^ j) r = 0 := fun hr X ↦
    baseCarries_mul_pow_add_lt hp.two_le j X _ hr
  have hN : N < p ^ j := by dsimp [N]; omega
  have hM : p ^ j - 2 < p ^ j := by omega
  have hself : baseCarries p N N = j := by
    simpa [N, mFoldCarries_two_left] using
      mFoldCarries_prime_pow_sub_one_of_le_prime hp hj (by decide : 1 ≤ 2) hp.two_le
  have hscale : ∀ X Y, baseCarries p (X * p ^ j) (Y * p ^ j) = baseCarries p X Y := fun X Y ↦ by
    rw [mul_comm X, mul_comm Y]; exact baseCarries_mul_prime_pow hp.two_le j X Y
  have hstep1 := baseCarries_assoc hp ((A + B) * p ^ j) (1 * p ^ j) (p ^ j - 2)
  rw [hscale (A + B) 1, add_one_carries_eq_padicValNat hp,
    show (A + B) * p ^ j + 1 * p ^ j = (A + B + 1) * p ^ j by ring, hlt hM (A + B + 1), hlt hM 1,
    show 1 * p ^ j + (p ^ j - 2) = N + N by dsimp [N]; rw [one_mul]; omega] at hstep1
  have hstep2 := baseCarries_assoc hp ((A + B) * p ^ j) N N
  rw [hlt hN (A + B), hself] at hstep2
  have hstep3 := baseCarries_assoc hp (B * p ^ j) (A * p ^ j) N
  rw [hscale B A, baseCarries_comm p B A, show B * p ^ j + A * p ^ j = (A + B) * p ^ j by ring,
    hlt hN (A + B), hlt hN A] at hstep3
  have hstep4 := baseCarries_assoc hp (A * p ^ j + N) (B * p ^ j) N
  rw [baseCarries_comm p (A * p ^ j + N) (B * p ^ j), hlt hN B,
    show A * p ^ j + N + B * p ^ j = (A + B) * p ^ j + N by ring] at hstep4
  omega
private lemma carry_N_M_plus_one {p j A B : ℕ} (hp : p.Prime) (hj : 1 ≤ j) :
    baseCarries p (A * p ^ j + (p ^ j - 1)) (B * p ^ j + (p ^ j - 2)) +
      padicValNat p ((A + B + 1) * p ^ j + (p ^ j - 2)) =
        baseCarries p A B + j + padicValNat p (A + B + 1) := by
  have hpj2 : 2 ≤ p ^ j := le_trans hp.two_le (le_self_pow₀ hp.one_lt.le (by omega))
  have hassoc := baseCarries_assoc hp (A * p ^ j + (p ^ j - 1)) (B * p ^ j + (p ^ j - 2)) 1
  have hc1 : baseCarries p (B * p ^ j + (p ^ j - 2)) 1 = 0 := by
    rw [add_one_carries_eq_padicValNat hp,
      show B * p ^ j + (p ^ j - 2) + 1 = (B + 1) * p ^ j - 1 by rw [add_mul, one_mul]; omega]
    exact pv_zero hp (not_dvd_mul_pow_sub_one hp hj (Nat.succ_pos B))
  rw [add_one_carries_eq_padicValNat hp,
    show A * p ^ j + (p ^ j - 1) + (B * p ^ j + (p ^ j - 2)) + 1 =
      (A + B + 1) * p ^ j + (p ^ j - 2) by rw [add_mul, add_mul, one_mul]; omega,
    hc1, zero_add, show B * p ^ j + (p ^ j - 2) + 1 = B * p ^ j + (p ^ j - 1) by omega,
    baseCarries_mul_add_N_add_one hp hj] at hassoc
  exact hassoc
private lemma baseCarries_mul_add_N_add_M {p j A B : ℕ} (hp : p.Prime) (hj : 1 ≤ j) :
    baseCarries p (A * p ^ j + (p ^ j - 1)) (B * p ^ j + (p ^ j - 2)) =
      if 2 < p then baseCarries p A B + j + padicValNat p (A + B + 1)
      else if 1 < j then baseCarries 2 A B + (j - 1) + padicValNat 2 (A + B + 1)
      else baseCarries 2 A B := by
  have h := carry_N_M_plus_one (A := A) (B := B) hp hj
  by_cases hp2 : 2 < p
  · have hnd : ¬ p ∣ (A + B + 1) * p ^ j + (p ^ j - 2) := fun hd ↦ by
      have hp3 : 3 ≤ p ^ j := le_trans hp2 (le_self_pow₀ hp.one_lt.le (by omega))
      have hs := Nat.dvd_sub (dvd_mul_of_dvd_right (dvd_pow_self p (by omega : j ≠ 0)) (A + B + 2))
        hd
      rw [show (A + B + 2) * p ^ j - ((A + B + 1) * p ^ j + (p ^ j - 2)) = 2 by
        rw [show A + B + 2 = (A + B + 1) + 1 from rfl, add_mul, one_mul]; omega] at hs
      have := Nat.le_of_dvd (by decide) hs; omega
    simp only [hp2, ↓reduceIte]; rw [pv_zero hp hnd] at h; omega
  · obtain rfl : p = 2 := by have := hp.two_le; omega
    simp only [lt_self_iff_false, ↓reduceIte]
    rcases eq_or_lt_of_le hj with rfl | hj2
    · simp only [lt_self_iff_false, ↓reduceIte, pow_one, Nat.sub_self, add_zero] at h ⊢
      rw [show (A + B + 1) * 2 = (A + B + 1) * 2 ^ 1 from rfl,
        pv_mul Nat.prime_two (by omega) (by decide), pv_pow Nat.prime_two] at h; omega
    · have hpj : 2 ^ j = 2 * 2 ^ (j - 1) := by rw [← pow_succ', Nat.sub_add_cancel hj]
      have h2pos : 2 ≤ 2 ^ (j - 1) := le_self_pow₀ (by decide) (by omega)
      have hprod_ge : 2 ≤ (A + B + 2) * 2 ^ (j - 1) :=
        le_trans h2pos (Nat.le_mul_of_pos_left _ (by omega))
      have hv1 : padicValNat 2 ((A + B + 1) * 2 ^ j + (2 ^ j - 2)) = 1 := by
        rw [show (A + B + 1) * 2 ^ j + (2 ^ j - 2) = 2 ^ 1 * ((A + B + 2) * 2 ^ (j - 1) - 1) by
            rw [pow_one, hpj, Nat.mul_sub_one]
            have : (A + B + 1) * (2 * 2 ^ (j - 1)) + 2 * 2 ^ (j - 1) =
              2 * ((A + B + 2) * 2 ^ (j - 1)) := by ring
            omega,
          pv_mul Nat.prime_two (by decide) (by omega), pv_pow Nat.prime_two,
          pv_zero Nat.prime_two (not_dvd_mul_pow_sub_one Nat.prime_two (by omega) (by omega))]
      simp only [hj2, ↓reduceIte]; rw [hv1] at h; omega
private lemma div_mod_mul_sub {ρ q b c : ℕ} (hρ : 0 < ρ) (hc : 1 ≤ c) (hq : c ≤ q)
    (hb : (c - 1) * ρ < b) (hble : b ≤ c * ρ) :
    (ρ * q - b) / ρ = q - c ∧ (ρ * q - b) % ρ = c * ρ - b := by
  have hle : c * ρ ≤ ρ * q := by rw [mul_comm]; exact Nat.mul_le_mul_left ρ hq
  have heq : ρ * q - b = ρ * (q - c) + (c * ρ - b) := by
    rw [Nat.mul_sub, show ρ * c = c * ρ by ring]; omega
  rcases lt_or_eq_of_le hble with hlt | rfl
  · have hr : c * ρ - b < ρ := by
      have : c * ρ = (c - 1) * ρ + ρ := by
        conv_lhs => rw [← Nat.sub_add_cancel hc]; rw [add_mul, one_mul]
      omega
    exact ⟨by rw [heq, Nat.mul_add_div hρ, Nat.div_eq_of_lt hr, add_zero],
           by rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
  · rw [Nat.sub_self, add_zero] at heq
    exact ⟨by rw [heq, Nat.mul_div_cancel_left _ hρ], by rw [heq, Nat.mul_mod_right, Nat.sub_self]⟩
private lemma lucas_param_div_mod {p lam ρ j i : ℕ} (hp : p.Prime) (hlam : 1 ≤ lam)
    (h2ρ : 2 ≤ ρ) :
    let n := lam * ρ * p ^ j - 1
    n / ρ = (lam - 1) * p ^ j + (p ^ j - 1) ∧ n % ρ = ρ - 1 ∧
    (1 ≤ i → i ≤ ρ →
      (i * n) / ρ = (lam * i - 1) * p ^ j + (p ^ j - 1) ∧ (i * n) % ρ = ρ - i) ∧
    (ρ < i → i ≤ 2 * ρ →
      (i * n) / ρ = (if j = 0 then lam * i - 2 else (lam * i - 1) * p ^ j + (p ^ j - 2)) ∧
      (i * n) % ρ = 2 * ρ - i) := by
  intro n; have hpj : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos; have hρ_pos : 0 < ρ := by omega
  have h1 := div_mod_mul_sub (q := lam * p ^ j) (b := 1) (c := 1) hρ_pos le_rfl
    (Nat.mul_pos hlam hpj) (by simp) (by omega)
  rw [show ρ * (lam * p ^ j) - 1 = n by dsimp [n]; ring_nf, one_mul] at h1
  have hq1 : ∀ a : ℕ, 1 ≤ a → a * p ^ j - 1 = (a - 1) * p ^ j + (p ^ j - 1) := fun a ha ↦ by
    rw [Nat.sub_mul, one_mul]; have := Nat.le_mul_of_pos_left (p ^ j) ha; omega
  refine ⟨h1.1.trans (hq1 lam hlam), h1.2, fun hi1 hi_le ↦ ?_, fun hi_gt hi_le ↦ ?_⟩
  · have h := div_mod_mul_sub (q := lam * i * p ^ j) (b := i) (c := 1) hρ_pos le_rfl
      (Nat.mul_pos (Nat.mul_pos hlam hi1) hpj) (by simp; omega) (by omega)
    rw [show ρ * (lam * i * p ^ j) - i = i * n by dsimp [n]; rw [Nat.mul_sub_one]; congr 1; ring,
      one_mul] at h
    exact ⟨h.1.trans (hq1 (lam * i) (Nat.mul_pos hlam hi1)), h.2⟩
  · have hli2 : 2 ≤ lam * i := by nlinarith
    have h := div_mod_mul_sub (q := lam * i * p ^ j) (b := i) (c := 2) hρ_pos (by decide)
      (le_trans hli2 (Nat.le_mul_of_pos_right _ hpj)) (by simp; omega) hi_le
    rw [show ρ * (lam * i * p ^ j) - i = i * n by dsimp [n]; rw [Nat.mul_sub_one]; congr 1; ring]
      at h
    refine ⟨?_, h.2⟩; rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa using h.1
    · simp only [hj.ne', ↓reduceIte]; rw [h.1, Nat.sub_mul, one_mul]
      have : 2 ≤ p ^ j := le_trans hp.two_le (le_self_pow₀ hp.one_lt.le hj.ne')
      have : p ^ j ≤ lam * i * p ^ j := Nat.le_mul_of_pos_left _ (by omega); omega
private lemma mod_p_mul_pow_add {p j X r : ℕ} (hj : 1 ≤ j) : (X * p ^ j + r) % p = r % p := by
  rw [show X * p ^ j + r = p * (X * p ^ (j - 1)) + r by
      rw [← mul_assoc, mul_comm p X, mul_assoc, ← pow_succ', Nat.sub_add_cancel hj],
    Nat.mul_add_mod]
private lemma pow_sub_one_mod {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) : (p ^ j - 1) % p = p - 1 := by
  have hpj : p ^ j = p * p ^ (j - 1) := by rw [← pow_succ', Nat.sub_add_cancel hj]
  have hp_le : p ≤ p * p ^ (j - 1) := Nat.le_mul_of_pos_right p (Nat.one_le_pow _ p hp.pos)
  rw [show p ^ j - 1 = p * (p ^ (j - 1) - 1) + (p - 1) by
      rw [hpj, Nat.mul_sub_one]; have := hp.two_le; omega,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hp.pos zero_lt_one)]
private lemma dyadic_j0_iff {P Q : ℤ} {p lam B : ℕ} (hp : p.Prime) (hp_lam : ¬ p ∣ lam) :
    (if p ≤ B % p + (lam - 1) % p + 1 then lucasDyadicDelta P Q p else 0) =
      if 0 < padicValNat p (B + lam) then lucasDyadicDelta P Q p else 0 := by
  by_cases hp2 : p = 2
  · subst hp2
    have : lam % 2 = 1 := Nat.mod_two_ne_zero.mp fun h ↦ hp_lam (Nat.dvd_of_mod_eq_zero h)
    simp only [pv_pos_iff Nat.prime_two (by omega : B + lam ≠ 0),
      show 2 ≤ B % 2 + (lam - 1) % 2 + 1 ↔ 2 ∣ B + lam by omega]
  · simp [lucasDyadicDelta_of_ne_two P Q hp2]
private lemma dyadic_j0_zero {P Q : ℤ} {p lam B : ℕ} (hp_lam : ¬ p ∣ lam) :
    (if p ≤ B % p + (lam - 1) % p then lucasDyadicDelta P Q p else 0) = 0 := by
  by_cases hp2 : p = 2
  · subst hp2
    have : lam % 2 = 1 := Nat.mod_two_ne_zero.mp fun h ↦ hp_lam (Nat.dvd_of_mod_eq_zero h)
    have := Nat.mod_lt B (by decide : 0 < 2); rw [ite_eq_right_iff]; intro; omega
  · simp [lucasDyadicDelta_of_ne_two P Q hp2]
private lemma dyadic_or_eq_deltaAt {P Q : ℤ} {p j : ℕ} {q : Prop} [Decidable q]
    (hj : 0 < j ∨ p ≠ 2 ∨ (2 : ℤ) ∣ P ∨ lucasDyadicDelta P Q p = 0) :
    (if 0 < j ∨ q then lucasDyadicDelta P Q p else 0) = lucasDyadicDeltaAt P Q p j := by
  rcases hj with hpos | hp2 | h2P | hd0
  · simp [hpos]
  · simp [lucasDyadicDelta_of_ne_two P Q hp2, lucasDyadicDeltaAt_of_ne_two P Q hp2]
  · simp [lucasDyadicDelta_of_dvd_P Q p h2P, lucasDyadicDeltaAt_of_dvd_P Q p j h2P]
  · simp [lucasDyadicDeltaAt_def, hd0]
private lemma pv_binom_step {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q) {p : ℕ}
    (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q) {ρ i n qm qn rm rn : ℕ} (hρ : lucasRank P Q p = ρ)
    (hqm : (i * n) / ρ = qm) (hqn : n / ρ = qn) (hrm : (i * n) % ρ = rm) (hrn : n % ρ = rn) :
    padicValInt p (lucasBinomInt P Q ((i + 1) * n) n) =
      (if ρ ≤ rm + rn then 1 else 0) * padicValInt p (lucasSeqInt P Q ρ) +
        multinomialCarries p ![qm, qn, if ρ ≤ rm + rn then 1 else 0] +
        (if p ≤ qm % p + qn % p + (if ρ ≤ rm + rn then 1 else 0) then
          lucasDyadicDelta P Q p else 0) := by
  have h := padicValInt_lucasBinomInt hU hp hpQ (i * n) n; dsimp only at h
  rw [show (i + 1) * n = i * n + n by ring, h, hρ, hqm, hqn, hrm, hrn]

/-- Sharp Lemma 17 (`\label{valuationlucasnomials}`, `main.tex` line 585) for all $j \ge 0$. -/
theorem padicValInt_lucasBinomInt_le_rank {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q)
    {p : ℕ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q) {lam j i : ℕ} (hlam : 1 ≤ lam)
    (hp_lam : ¬ p ∣ lam) (hi1 : 1 ≤ i) (hi_le : i ≤ lucasRank P Q p) :
    let ρ := lucasRank P Q p; let n := lam * ρ * p ^ j - 1
    padicValInt p (lucasBinomInt P Q ((i + 1) * n) n) =
      j + (if 0 < j ∨ (i < ρ ∧ 0 < padicValNat p (lam * (i + 1) - 1)) then
        lucasDyadicDelta P Q p else 0) +
      (if i < ρ then padicValInt p (lucasSeqInt P Q ρ) else 0) +
      (if 0 < j ∨ i < ρ then padicValNat p (lam * (i + 1) - 1) else 0) +
      baseCarries p (lam - 1) (lam * i - 1) := by
  intro ρ n
  obtain ⟨hn_div, hn_mod, hle_dm, _⟩ :=
    lucas_param_div_mod (lam := lam) (ρ := ρ) (j := j) (i := i) hp hlam (two_le_lucasRank Q hp hpQ)
  obtain ⟨hm_div, hm_mod⟩ := hle_dm hi1 hi_le
  rw [pv_binom_step (ρ := ρ) hU hp hpQ rfl hm_div hn_div hm_mod hn_mod]
  set N := p ^ j - 1; set A := lam - 1; set B := lam * i - 1
  have hAB : A + B + 1 = lam * (i + 1) - 1 := by
    dsimp [A, B]; have := Nat.mul_pos hlam hi1; rw [mul_add, mul_one]; omega
  rcases lt_or_eq_of_le (show i ≤ ρ from hi_le) with hi_lt | rfl
  · simp only [show ρ ≤ ρ - i + (ρ - 1) by omega, ↓reduceIte, one_mul, hi_lt, or_true]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hdy := dyadic_j0_iff (P := P) (Q := Q) (B := B) hp hp_lam
      rw [show B + lam = lam * (i + 1) - 1 by omega] at hdy; dsimp only [N]
      simp only [pow_zero, mul_one, Nat.sub_self, add_zero, lt_self_iff_false, false_or, true_and,
        multinomialCarries_three, add_one_carries_eq_padicValNat hp, baseCarries_comm p B A,
        show B + A + 1 = lam * (i + 1) - 1 by omega]
      rw [show (if p ≤ B % p + A % p + 1 then lucasDyadicDelta P Q p else 0) = _ from hdy]; omega
    · have hdy : p ≤ (B * p ^ j + N) % p + (A * p ^ j + N) % p + 1 := by
        rw [mod_p_mul_pow_add hj, mod_p_mul_pow_add hj, pow_sub_one_mod hp hj]
        have := hp.two_le; omega
      have hcar3 : baseCarries p ((B * p ^ j + N) + (A * p ^ j + N)) 1 = 0 := by
        have hpj : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
        rw [add_one_carries_eq_padicValNat hp,
          show (B * p ^ j + N) + (A * p ^ j + N) + 1 = (B + A + 2) * p ^ j - 1 by
            dsimp [N]; rw [add_mul, add_mul, show 2 * p ^ j = p ^ j + p ^ j by ring]; omega]
        exact pv_zero hp (not_dvd_mul_pow_sub_one hp hj (by omega))
      simp only [hj, true_or, ↓reduceIte, hdy, multinomialCarries_three, hcar3, add_zero,
        baseCarries_comm p (B * p ^ j + N) (A * p ^ j + N)]
      dsimp only [N]; rw [baseCarries_mul_add_N_add_one hp hj, hAB]; omega
  · simp only [show ¬ ρ ≤ ρ - ρ + (ρ - 1) by omega, ↓reduceIte, zero_mul, lt_self_iff_false,
      or_false, zero_add]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · dsimp only [N]
      simp only [pow_zero, mul_one, Nat.sub_self, add_zero, lt_self_iff_false, false_and, or_self,
        ↓reduceIte, multinomialCarries_three, baseCarries_zero_right, baseCarries_comm p B A]
      rw [show (if p ≤ B % p + A % p then lucasDyadicDelta P Q p else 0) = 0 from
        dyadic_j0_zero hp_lam]; omega
    · have hdy : p ≤ (B * p ^ j + N) % p + (A * p ^ j + N) % p := by
        rw [mod_p_mul_pow_add hj, mod_p_mul_pow_add hj, pow_sub_one_mod hp hj]
        have := hp.two_le; omega
      simp only [hj, true_or, ↓reduceIte, multinomialCarries_three, baseCarries_zero_right,
        add_zero, hdy, baseCarries_comm p (B * p ^ j + N) (A * p ^ j + N)]
      dsimp only [N]; rw [baseCarries_mul_add_N_add_one hp hj, hAB]; omega
/-- Verbatim $\delta_j$ form of Lemma 17 (`\label{valuationlucasnomials}`, `main.tex:585`). -/
theorem padicValInt_lucasBinomInt_le_rank_deltaAt {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) {p : ℕ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q)
    {lam j i : ℕ} (hlam : 1 ≤ lam) (hp_lam : ¬ p ∣ lam) (hi1 : 1 ≤ i) (hi_le : i ≤ lucasRank P Q p)
    (hj : 0 < j ∨ p ≠ 2 ∨ (2 : ℤ) ∣ P ∨ lucasDyadicDelta P Q p = 0) :
    let ρ := lucasRank P Q p; let n := lam * ρ * p ^ j - 1
    padicValInt p (lucasBinomInt P Q ((i + 1) * n) n) =
      j + lucasDyadicDeltaAt P Q p j + (if i < ρ then padicValInt p (lucasSeqInt P Q ρ) else 0) +
      (if 0 < j ∨ i < ρ then padicValNat p (lam * (i + 1) - 1) else 0) +
      baseCarries p (lam - 1) (lam * i - 1) := by
  dsimp only
  rw [padicValInt_lucasBinomInt_le_rank hU hp hpQ hlam hp_lam hi1 hi_le, dyadic_or_eq_deltaAt hj]
/-- Universal lower-bound form of Lemma 17 (`\label{valuationlucasnomials}`, `main.tex:585`). -/
theorem le_padicValInt_lucasBinomInt_le_rank {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) {p : ℕ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q)
    {lam j i : ℕ} (hlam : 1 ≤ lam) (hp_lam : ¬ p ∣ lam) (hi1 : 1 ≤ i)
    (hi_le : i ≤ lucasRank P Q p) :
    let ρ := lucasRank P Q p; let n := lam * ρ * p ^ j - 1
    j + lucasDyadicDeltaAt P Q p j + (if i < ρ then padicValInt p (lucasSeqInt P Q ρ) else 0) +
      (if 0 < j ∨ i < ρ then padicValNat p (lam * (i + 1) - 1) else 0) +
      baseCarries p (lam - 1) (lam * i - 1) ≤
      padicValInt p (lucasBinomInt P Q ((i + 1) * n) n) := by
  dsimp only; rw [padicValInt_lucasBinomInt_le_rank hU hp hpQ hlam hp_lam hi1 hi_le]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [lucasDyadicDeltaAt_zero, add_zero, lt_self_iff_false, false_or]; split_ifs <;> omega
  · simp [hj]
private lemma fib_dyadic_basics :
    lucasRank 1 (-1) 2 = 3 ∧ lucasDyadicDelta 1 (-1) 2 = 1 ∧
      padicValInt 2 (lucasSeqInt 1 (-1) 3) = 1 :=
  ⟨lucasRank_two_of_not_dvd_disc (by decide) (by decide),
   by rw [lucasDyadicDelta_two_of_not_dvd_P (-1) (by decide)]; norm_num [padicValInt],
   by rw [lucasSeqInt_three]; norm_num [padicValInt]⟩
/-- Counterexample to literal $j = 0$ Lemma 17 (`main.tex:585`) for $U(1, -1)$ at $p = 2, i = 2$. -/
theorem lemma17_fib_j0_counterexample :
    LucasSequence.IsDeltaRegular 1 (-1) ∧ (0 : ℤ) < 1 ∧ Nat.Prime 2 ∧ ¬ (2 : ℤ) ∣ -1 ∧
      lucasRank 1 (-1) 2 = 3 ∧ lucasDyadicDelta 1 (-1) 2 = 1 ∧
      padicValInt 2 (lucasBinomInt 1 (-1) ((2 + 1) * (1 * lucasRank 1 (-1) 2 * 2 ^ 0 - 1))
        (1 * lucasRank 1 (-1) 2 * 2 ^ 0 - 1)) = 3 ∧
      0 + lucasDyadicDeltaAt 1 (-1) 2 0 +
        (if 2 < lucasRank 1 (-1) 2 then
          padicValInt 2 (lucasSeqInt 1 (-1) (lucasRank 1 (-1) 2)) else 0) +
        (if 0 < 0 ∨ 2 < lucasRank 1 (-1) 2 then padicValNat 2 (1 * (2 + 1) - 1) else 0) +
        baseCarries 2 (1 - 1) (1 * 2 - 1) = 2 := by
  obtain ⟨hrank, hdel, hU3⟩ := fib_dyadic_basics
  refine ⟨LucasSequence.isDeltaRegular_fib, by decide, Nat.prime_two, by decide, hrank, hdel,
    ?_, ?_⟩
  · rw [hrank, show lucasBinomInt 1 (-1) ((2 + 1) * (1 * 3 * 2 ^ 0 - 1)) (1 * 3 * 2 ^ 0 - 1) =
        ((2 ^ 3 * 5 : ℕ) : ℤ) by decide, padicValInt.of_nat, ← Nat.padicValNat_def,
      pv_mul Nat.prime_two (by decide) (by decide), pv_pow Nat.prime_two,
      pv_zero Nat.prime_two (by decide)]
  · rw [hrank, hU3, show 1 * (2 + 1) - 1 = 2 ^ 1 from rfl, pv_pow Nat.prime_two]; simp
/-- Sharp Lemma 18 for $\rho < i < 2\rho$ (`\label{valuationlucasnomials2}`, `main.tex:622`). -/
theorem padicValInt_lucasBinomInt_gt_rank_lt_two_rank {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) {p : ℕ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q)
    {lam j i : ℕ} (hlam : 1 ≤ lam) (hp_lam : ¬ p ∣ lam)
    (hi_gt : lucasRank P Q p < i) (hi_lt : i < 2 * lucasRank P Q p) :
    let ρ := lucasRank P Q p; let n := lam * ρ * p ^ j - 1
    let s0 := if j = 0 then 1 else 0; let Λ := lam * (i + 1) - 1 - s0
    padicValInt p (lucasBinomInt P Q ((i + 1) * n) n) =
      j + (if 0 < j ∨ 0 < padicValNat p Λ then lucasDyadicDelta P Q p else 0) +
      padicValInt p (lucasSeqInt P Q ρ) + padicValNat p Λ +
      baseCarries p (lam - 1) (lam * i - 1 - s0) := by
  intro ρ n s0 Λ; have h2ρ : 2 ≤ ρ := two_le_lucasRank (P := P) Q hp hpQ
  obtain ⟨hn_div, hn_mod, _, hgt_dm⟩ :=
    lucas_param_div_mod (lam := lam) (ρ := ρ) (j := j) (i := i) hp hlam h2ρ
  obtain ⟨hm_div, hm_mod⟩ := hgt_dm hi_gt hi_lt.le
  rw [pv_binom_step (ρ := ρ) hU hp hpQ rfl hm_div hn_div hm_mod hn_mod]
  set N := p ^ j - 1; set A := lam - 1; set B := lam * i - 1
  have hli2 : 2 ≤ lam * i := by nlinarith
  simp only [show ρ ≤ 2 * ρ - i + (ρ - 1) by omega, ↓reduceIte, one_mul]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hdy := dyadic_j0_iff (P := P) (Q := Q) (B := lam * i - 2) hp hp_lam
    rw [show lam * i - 2 + lam = Λ by dsimp [Λ, s0]; rw [mul_add, mul_one]; omega] at hdy
    dsimp only [N]
    simp only [↓reduceIte, pow_zero, mul_one, Nat.sub_self, add_zero, lt_self_iff_false, false_or,
      multinomialCarries_three, add_one_carries_eq_padicValNat hp,
      baseCarries_comm p (lam * i - 2) A,
      show lam * i - 2 + A + 1 = Λ by dsimp [Λ, s0, A]; rw [mul_add, mul_one]; omega,
      show B - s0 = lam * i - 2 by dsimp [B, s0]; omega]
    rw [show (if p ≤ (lam * i - 2) % p + A % p + 1 then lucasDyadicDelta P Q p else 0) = _ from hdy]
    omega
  · have hs0 : s0 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hj.ne'
    have hΛ_eq : A + B + 1 = Λ := by
      dsimp [Λ, A, B]; rw [hs0, Nat.sub_zero, mul_add, mul_one]; omega
    have hpj2 : 2 ≤ p ^ j := le_trans hp.two_le (le_self_pow₀ hp.one_lt.le hj.ne')
    have hdy : p ≤ (B * p ^ j + (p ^ j - 2)) % p + (A * p ^ j + N) % p + 1 := by
      rw [mod_p_mul_pow_add hj, mod_p_mul_pow_add hj, pow_sub_one_mod hp hj]; omega
    have hmult : multinomialCarries p ![B * p ^ j + (p ^ j - 2), A * p ^ j + N, 1] =
        j + padicValNat p Λ + baseCarries p A B := by
      rw [multinomialCarries_three, baseCarries_comm p (B * p ^ j + (p ^ j - 2)) (A * p ^ j + N),
        add_one_carries_eq_padicValNat hp]; dsimp only [N]
      rw [show B * p ^ j + (p ^ j - 2) + (A * p ^ j + (p ^ j - 1)) + 1 =
          (A + B + 1) * p ^ j + (p ^ j - 2) by rw [add_mul, add_mul, one_mul]; omega,
        carry_N_M_plus_one hp hj, hΛ_eq]; omega
    simp only [hj.ne', ↓reduceIte, hj, true_or, hdy, hmult, hs0, Nat.sub_zero]; omega
/-- Verbatim $\delta_j$ specialization of Lemma 18 ($\rho < i < 2\rho$, `main.tex` line 622). -/
theorem padicValInt_lucasBinomInt_gt_rank_lt_two_rank_deltaAt {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) {p : ℕ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q)
    {lam j i : ℕ} (hlam : 1 ≤ lam) (hp_lam : ¬ p ∣ lam)
    (hi_gt : lucasRank P Q p < i) (hi_lt : i < 2 * lucasRank P Q p)
    (hj : 0 < j ∨ p ≠ 2 ∨ (2 : ℤ) ∣ P ∨ lucasDyadicDelta P Q p = 0) :
    let ρ := lucasRank P Q p; let n := lam * ρ * p ^ j - 1
    let s0 := if j = 0 then 1 else 0; let Λ := lam * (i + 1) - 1 - s0
    padicValInt p (lucasBinomInt P Q ((i + 1) * n) n) =
      j + lucasDyadicDeltaAt P Q p j + padicValInt p (lucasSeqInt P Q ρ) + padicValNat p Λ +
      baseCarries p (lam - 1) (lam * i - 1 - s0) := by
  dsimp only
  rw [padicValInt_lucasBinomInt_gt_rank_lt_two_rank hU hp hpQ hlam hp_lam hi_gt hi_lt,
    dyadic_or_eq_deltaAt hj]
/-- Universal lower-bound form of Lemma 18 ($\rho < i < 2\rho$, `main.tex` line 622). -/
theorem le_padicValInt_lucasBinomInt_gt_rank_lt_two_rank {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) {p : ℕ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q)
    {lam j i : ℕ} (hlam : 1 ≤ lam) (hp_lam : ¬ p ∣ lam)
    (hi_gt : lucasRank P Q p < i) (hi_lt : i < 2 * lucasRank P Q p) :
    let ρ := lucasRank P Q p; let n := lam * ρ * p ^ j - 1
    let s0 := if j = 0 then 1 else 0; let Λ := lam * (i + 1) - 1 - s0
    j + lucasDyadicDeltaAt P Q p j + padicValInt p (lucasSeqInt P Q ρ) + padicValNat p Λ +
      baseCarries p (lam - 1) (lam * i - 1 - s0) ≤
      padicValInt p (lucasBinomInt P Q ((i + 1) * n) n) := by
  dsimp only; rw [padicValInt_lucasBinomInt_gt_rank_lt_two_rank hU hp hpQ hlam hp_lam hi_gt hi_lt]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [lucasDyadicDeltaAt_zero, add_zero, lt_self_iff_false, false_or]; split_ifs <;> omega
  · simp [hj]
/-- Counterexample to literal $j = 0$ Lemma 18 (`main.tex:622`) for $U(1, -1)$ at $p = 2, i = 5$. -/
theorem lemma18_fib_j0_counterexample :
    LucasSequence.IsDeltaRegular 1 (-1) ∧ (0 : ℤ) < 1 ∧ Nat.Prime 2 ∧ ¬ (2 : ℤ) ∣ -1 ∧
      lucasRank 1 (-1) 2 = 3 ∧ lucasDyadicDelta 1 (-1) 2 = 1 ∧
      padicValInt 2 (lucasBinomInt 1 (-1) ((5 + 1) * (1 * lucasRank 1 (-1) 2 * 2 ^ 0 - 1))
        (1 * lucasRank 1 (-1) 2 * 2 ^ 0 - 1)) = 4 ∧
      0 + lucasDyadicDeltaAt 1 (-1) 2 0 +
        padicValInt 2 (lucasSeqInt 1 (-1) (lucasRank 1 (-1) 2)) +
        padicValNat 2 (1 * (5 + 1) - 1 - 1) + baseCarries 2 (1 - 1) (1 * 5 - 1 - 1) = 3 := by
  obtain ⟨hrank, hdel, hU3⟩ := fib_dyadic_basics
  refine ⟨LucasSequence.isDeltaRegular_fib, by decide, Nat.prime_two, by decide, hrank, hdel,
    ?_, ?_⟩
  · rw [hrank, show lucasBinomInt 1 (-1) ((5 + 1) * (1 * 3 * 2 ^ 0 - 1)) (1 * 3 * 2 ^ 0 - 1) =
        ((2 ^ 4 * 801 : ℕ) : ℤ) by decide, padicValInt.of_nat, ← Nat.padicValNat_def,
      pv_mul Nat.prime_two (by decide) (by decide), pv_pow Nat.prime_two,
      pv_zero Nat.prime_two (by decide)]
  · rw [hrank, hU3, show 1 * (5 + 1) - 1 - 1 = 2 ^ 2 from rfl, pv_pow Nat.prime_two]; simp
/-- Lemma 18 for $i = 2\rho$ (`\label{valuationlucasnomials2}`, `main.tex` lines 625–633). -/
theorem padicValInt_lucasBinomInt_eq_two_rank {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) {p : ℕ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q)
    {lam j : ℕ} (hlam : 1 ≤ lam) (hp_lam : ¬ p ∣ lam) :
    let ρ := lucasRank P Q p; let n := lam * ρ * p ^ j - 1
    padicValInt p (lucasBinomInt P Q ((2 * ρ + 1) * n) n) =
      baseCarries p (lam - 1) (lam * (2 * ρ) - 1 - (if j = 0 then 1 else 0)) +
      if 2 < p then j + (if 0 < j then padicValNat p (lam * (2 * ρ + 1) - 1) else 0)
      else if 1 < j then j + padicValNat 2 (lam * (2 * ρ + 1) - 1) - 1 else 0 := by
  intro ρ n; have h2ρ : 2 ≤ ρ := two_le_lucasRank Q hp hpQ
  obtain ⟨hn_div, hn_mod, _, hgt_dm⟩ :=
    lucas_param_div_mod (lam := lam) (ρ := ρ) (j := j) (i := 2 * ρ) hp hlam h2ρ
  obtain ⟨hm_div, hm_mod⟩ := hgt_dm (by omega) le_rfl
  rw [pv_binom_step (ρ := ρ) hU hp hpQ rfl hm_div hn_div hm_mod hn_mod]
  set N := p ^ j - 1; set A := lam - 1; set B := lam * (2 * ρ) - 1
  have hAB : A + B + 1 = lam * (2 * ρ + 1) - 1 := by
    dsimp [A, B]; have : 4 ≤ lam * (2 * ρ) := by nlinarith
    rw [mul_add, mul_one]; omega
  simp only [show ¬ ρ ≤ 2 * ρ - 2 * ρ + (ρ - 1) by omega, ↓reduceIte, zero_mul, zero_add,
    multinomialCarries_three, baseCarries_zero_right, add_zero]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · dsimp only [N]
    simp only [↓reduceIte, pow_zero, mul_one, Nat.sub_self, add_zero, lt_self_iff_false,
      Nat.not_lt_zero, baseCarries_comm p (lam * (2 * ρ) - 2) A,
      show B - 1 = lam * (2 * ρ) - 2 by dsimp [B]; omega]
    rw [show (if p ≤ (lam * (2 * ρ) - 2) % p + A % p then lucasDyadicDelta P Q p else 0) = 0 from
      dyadic_j0_zero hp_lam]; split_ifs <;> omega
  · have hdy0 : (if p ≤ (B * p ^ j + (p ^ j - 2)) % p + (A * p ^ j + N) % p then
        lucasDyadicDelta P Q p else 0) = 0 := by
      by_cases hp2 : p = 2
      · subst hp2
        rw [mod_p_mul_pow_add hj, mod_p_mul_pow_add hj, pow_sub_one_mod Nat.prime_two hj,
          show 2 ^ j - 2 = 2 * (2 ^ (j - 1) - 1) by
            rw [Nat.mul_sub_one, ← pow_succ', Nat.sub_add_cancel hj], Nat.mul_mod_right]; simp
      · simp [lucasDyadicDelta_of_ne_two P Q hp2]
    simp only [hj.ne', ↓reduceIte, hj, Nat.sub_zero, hdy0, add_zero,
      baseCarries_comm p (B * p ^ j + (p ^ j - 2)) (A * p ^ j + N)]
    dsimp only [N]; rw [baseCarries_mul_add_N_add_M hp hj, hAB]
    by_cases hp2 : 2 < p
    · simp only [hp2, ↓reduceIte]; omega
    · obtain rfl : p = 2 := by have := hp.two_le; omega
      simp only [lt_self_iff_false, ↓reduceIte]; split_ifs <;> omega

end Papers.arxiv_2410_04857
