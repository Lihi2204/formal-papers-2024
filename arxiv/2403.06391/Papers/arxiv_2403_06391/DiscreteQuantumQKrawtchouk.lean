module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Towards verifications of
   Krylov complexity", arXiv:2403.06391 (v2), https://arxiv.org/abs/2403.06391v2, DOI:
   https://doi.org/10.1093/ptep/ptae073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06391.DiscreteMomentsGeneral
public import Papers.arxiv_2403_06391.DiscreteAffineDualQ

/-!
# Sections 5.3–5.4: Quantum `q`-Krawtchouk and `q`-Krawtchouk Krylov Moments

Formalizes Sections 5.3 (`\label{sec:qqKr}`, `main.tex:1018-1049`) and 5.4 (`\label{sec:qKr}`,
`main.tex:1055-1092`) of Ryu Sasaki, *Towards verifications of Krylov complexity*
(`arXiv:2403.06391v2`), under standard Lean axioms:

1. The quantum `q`-Krawtchouk system (`0 < q < 1`, `q^(-N) < p`): birth-death rates, orthogonal
   polynomials `P_n(η(x))`, bidiagonal difference equation, three-term recurrence, double-commutator
   closure, closed-form norm squared denominator, and exact Krylov moments `\eqref{qqKr}`.
2. The `q`-Krawtchouk system (`0 < q < 1`, `0 < p`): birth-death rates, orthogonal polynomials
   `P_n(η(x))`, bidiagonal difference equation, three-term recurrence, double-commutator closure,
   closed-form norm squared denominator, and exact Krylov moments `\eqref{qKr}`.

## Main declarations

- `quantumQKrawtchoukB`, `quantumQKrawtchoukD`, `quantumQKrawtchoukE`, `quantumQKrawtchoukA`,
  `quantumQKrawtchoukC`, `quantumQKrawtchoukP`, `quantumQKrawtchoukR0`, `quantumQKrawtchoukR1`,
  `quantumQKrawtchoukRm1`: quantum `q`-Krawtchouk system data.
- `quantumQKrawtchouk_moments`, `krylovMoment_quantumQKrawtchouk`,
  `krylovMoment_quantumQKrawtchouk_closedDenom`: full eigenbasis, commutator closure, and exact
  moments `\eqref{qqKr}`.
- `qKrawtchoukB`, `qKrawtchoukD`, `qKrawtchoukE`, `qKrawtchoukA`, `qKrawtchoukC`,
  `qKrawtchoukP`, `qKrawtchoukR0`, `qKrawtchoukR1`, `qKrawtchoukRm1`: `q`-Krawtchouk system data.
- `qKrawtchouk_moments`, `krylovMoment_qKrawtchouk`, `krylovMoment_qKrawtchouk_closedDenom`: full
  eigenbasis, commutator closure, and exact moments `\eqref{qKr}`.

## Source correspondence

- `main.tex` `\label{sec:qqKr}` (`main.tex:1018-1049`), equation `\eqref{qqKr}`.
- `main.tex` `\label{sec:qKr}` (`main.tex:1055-1092`), equation `\eqref{qKr}`.

## Formalization Notes

- The repeated closed-form expression for `\norm{\eta}^2` at `main.tex:1048` and `main.tex:1091`
  repeats the sign error `(1 - q^N(1 - 2q))` of `\eqref{aqK2}` (`main.tex:990`), where the true
  factor is `(1 - q^N(1 + 2q))` (see `normSq_qInv_sub_one` and `normSq_qInv_sub_one_erratum` in
  `DiscreteAffineDualQ.lean`). The moment formulas `\eqref{qqKr}` and `\eqref{qKr}` hold verbatim
  with the true `\norm{\eta}^2`.
-/

noncomputable section

open Complex Finset Matrix Polynomial
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2403_06391

public section

section QPowerHelpers

private lemma one_lt_zpow_of_neg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℤ} (hz : z < 0) :
    1 < q ^ z := by
  let m : ℕ := (-z).toNat
  rw [show z = -(m : ℤ) by omega, _root_.zpow_neg, zpow_natCast]
  exact (one_lt_inv₀ (pow_pos hq0 m)).mpr (pow_lt_one₀ hq0.le hq1 (by omega : m ≠ 0))

private lemma zpow_le_one_of_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℤ} (hz : 0 ≤ z) :
    q ^ z ≤ 1 := by
  rw [show z = (z.toNat : ℤ) by omega, zpow_natCast]
  exact pow_le_one₀ hq0.le hq1.le

private lemma q_zpow_neg_nat (q : ℝ) (n : ℕ) : q ^ (-(n : ℤ)) = (q ^ n)⁻¹ := by
  rw [_root_.zpow_neg, zpow_natCast]

private lemma q_zpow_neg_succ (q : ℝ) (n : ℕ) :
    q ^ (-((n + 1 : ℕ) : ℤ)) = q⁻¹ * (q ^ n)⁻¹ := by
  rw [_root_.zpow_neg, zpow_natCast, pow_succ', mul_inv]

private lemma q_zpow_sub_nat {q : ℝ} (hq : q ≠ 0) (a b : ℕ) :
    q ^ ((a : ℤ) - b) = q ^ a * (q ^ b)⁻¹ := by
  rw [sub_eq_add_neg, zpow_add₀ hq, zpow_natCast, _root_.zpow_neg, zpow_natCast]

private lemma q_pow_sub_nat {q : ℝ} (hq : q ≠ 0) {N n : ℕ} (hn : n ≤ N) :
    q ^ (N - n) = q ^ N * (q ^ n)⁻¹ := by
  rw [← zpow_natCast, Nat.cast_sub hn, q_zpow_sub_nat hq]

private lemma q_zpow_neg_sub_sub_one {q : ℝ} (hq : q ≠ 0) (n N : ℕ) :
    q ^ (-(n : ℤ) - N - 1) = (q ^ n)⁻¹ * (q ^ N)⁻¹ * q⁻¹ := by
  rw [show -(n : ℤ) - N - 1 = -(n : ℤ) + -(N : ℤ) + (-1 : ℤ) by omega,
    zpow_add₀ hq, zpow_add₀ hq, q_zpow_neg_nat, q_zpow_neg_nat, _root_.zpow_neg_one]

private lemma qPochhammer_zpow_neg_eq_zero {q : ℝ} (hq : q ≠ 0) {m k : ℕ} (hm : m < k) :
    QAnalogue.qPochhammer (q ^ (-(m : ℤ))) q k = 0 := by
  rw [QAnalogue.qPochhammer_def]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hm) ?_
  rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero m hq), sub_self]

private lemma qPochhammer_zpow_neg_succ_div {q : ℝ} (hq : q ≠ 0) (n k : ℕ) :
    QAnalogue.qPochhammer (q ^ (-((n + 1 : ℕ) : ℤ))) q k *
        (1 - q ^ (-(n : ℤ) + (k : ℤ) - 1)) =
      (1 - q ^ (-((n + 1 : ℕ) : ℤ))) * QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k := by
  have h1 := QAnalogue.qPochhammer_succ_left (q ^ (-((n + 1 : ℕ) : ℤ))) q k
  have h2 := QAnalogue.qPochhammer_succ_right (q ^ (-((n + 1 : ℕ) : ℤ))) q k
  rw [show q ^ (-((n + 1 : ℕ) : ℤ)) * q = q ^ (-(n : ℤ)) by
    rw [← zpow_add_one₀ hq]; congr 1; omega] at h1
  rw [show q ^ (-((n + 1 : ℕ) : ℤ)) * q ^ k = q ^ (-(n : ℤ) + (k : ℤ) - 1) by
    rw [← zpow_natCast, ← zpow_add₀ hq]; congr 1; omega] at h2
  exact h2.symm.trans h1

private lemma qPochhammer_zpow_neg_pred {q : ℝ} (hq : q ≠ 0) {n k : ℕ} (hn : 1 ≤ n) :
    QAnalogue.qPochhammer (q ^ (-((n - 1 : ℕ) : ℤ))) q k * (1 - q ^ (-(n : ℤ))) =
      QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k * (1 - q ^ (-(n : ℤ) + (k : ℤ))) := by
  have h1 := QAnalogue.qPochhammer_succ_left (q ^ (-(n : ℤ))) q k
  have h2 := QAnalogue.qPochhammer_succ_right (q ^ (-(n : ℤ))) q k
  rw [show q ^ (-(n : ℤ)) * q = q ^ (-((n - 1 : ℕ) : ℤ)) by
    rw [← zpow_add_one₀ hq]; congr 1; omega] at h1
  rw [show q ^ (-(n : ℤ)) * q ^ k = q ^ (-(n : ℤ) + (k : ℤ)) by
    rw [← zpow_natCast, ← zpow_add₀ hq]] at h2
  rw [mul_comm, ← h1, h2]

private def qInvPochBasis (q : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  ∏ j ∈ range k, (1 - (y + 1) * q ^ j)

private lemma qInvPochBasis_eta (q : ℝ) (k x : ℕ) :
    qInvPochBasis q k (qInvSubOne q x) = QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q k := by
  rw [qInvPochBasis, QAnalogue.qPochhammer_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [qInvSubOne_def, sub_add_cancel]

private lemma qInvPochBasis_mul_eta {q : ℝ} (hq : q ≠ 0) (k x : ℕ) :
    qInvSubOne q x * qInvPochBasis q k (qInvSubOne q x) =
      (q ^ (-(k : ℤ)) - 1) * qInvPochBasis q k (qInvSubOne q x) -
        q ^ (-(k : ℤ)) * qInvPochBasis q (k + 1) (qInvSubOne q x) := by
  rw [qInvPochBasis_eta, qInvPochBasis_eta, QAnalogue.qPochhammer_succ_right, qInvSubOne_def,
    q_zpow_neg_nat, q_zpow_neg_nat]
  field_simp [pow_ne_zero k hq, pow_ne_zero x hq]; ring

private lemma qInvPochBasis_diff_succ {q : ℝ} (hq : q ≠ 0) (r x : ℕ) :
    QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q (r + 1) -
        QAnalogue.qPochhammer (q ^ (-((x + 1 : ℕ) : ℤ))) q (r + 1) =
      QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q r * (q ^ (-(x : ℤ) - 1) * (1 - q ^ (r + 1))) := by
  rw [QAnalogue.qPochhammer_succ_right, QAnalogue.qPochhammer_succ_left,
    show q ^ (-((x + 1 : ℕ) : ℤ)) * q = q ^ (-(x : ℤ)) by
      rw [← zpow_add_one₀ hq]; congr 1; omega,
    show q ^ (-((x + 1 : ℕ) : ℤ)) = q ^ (-(x : ℤ) - 1) by congr 1; omega,
    show q ^ (-(x : ℤ)) * q ^ r = q ^ (-(x : ℤ) - 1) * q ^ (r + 1) by
      rw [← zpow_natCast q r, ← zpow_natCast q (r + 1), ← zpow_add₀ hq, ← zpow_add₀ hq]
      congr 1; omega]
  ring

private lemma qInvPochBasis_diff_pred {q : ℝ} (hq : q ≠ 0) (r x : ℕ) :
    (1 - q ^ x) *
        (QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q (r + 1) -
          QAnalogue.qPochhammer (q ^ (-((x - 1 : ℕ) : ℤ))) q (r + 1)) =
      (1 - q ^ (r + 1)) * QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q (r + 1) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [qPochhammer_zpow_neg_eq_zero hq (m := 0) (k := r + 1) (by omega)]
    simp
  · have hg_l := QAnalogue.qPochhammer_succ_left (q ^ (-(x : ℤ))) q r
    have hg_m := QAnalogue.qPochhammer_succ_right (q ^ (-((x - 1 : ℕ) : ℤ))) q r
    have hp_eq : q ^ (-(x : ℤ)) * q = q ^ (-((x - 1 : ℕ) : ℤ)) := by
      rw [← zpow_add_one₀ hq]; congr 1; omega
    have hpow_m : q ^ (-((x - 1 : ℕ) : ℤ)) * q ^ r = q ^ (-(x : ℤ)) * q ^ (r + 1) := by
      rw [← hp_eq, mul_assoc, ← pow_succ']
    have hsub : (1 - q ^ x) * q ^ (-(x : ℤ)) = -(1 - q ^ (-(x : ℤ))) := by
      rw [q_zpow_neg_nat]; field_simp [pow_ne_zero x hq]; ring
    set Pm := QAnalogue.qPochhammer (q ^ (-((x - 1 : ℕ) : ℤ))) q r
    rw [hg_l, hp_eq, hg_m, hpow_m]
    calc (1 - q ^ x) *
          ((1 - q ^ (-(x : ℤ))) * Pm - Pm * (1 - q ^ (-(x : ℤ)) * q ^ (r + 1)))
        = ((1 - q ^ x) * q ^ (-(x : ℤ))) * (q ^ (r + 1) - 1) * Pm := by ring
      _ = -(1 - q ^ (-(x : ℤ))) * (q ^ (r + 1) - 1) * Pm := by rw [hsub]
      _ = (1 - q ^ (r + 1)) * ((1 - q ^ (-(x : ℤ))) * Pm) := by ring

private lemma qInvPoch_threeTerm_of_coeff {q : ℝ} (hq : q ≠ 0) {N n x : ℕ}
    (hn : n ≤ N) (hx : x ≤ N) (P : ℕ → ℝ → ℝ) (A C : ℕ → ℝ) (c : ℕ → ℕ → ℝ)
    (hP : ∀ m, P m (qInvSubOne q x) =
      ∑ k ∈ range (m + 1), c m k * qInvPochBasis q k (qInvSubOne q x))
    (hc0 : ∀ m, c m 0 = 1) (hc_zero : ∀ m k, m < k → c m k = 0) (hAN : A N = 0)
    (hc_top : n < N → -c n n * q ^ (-(n : ℤ)) = A n * c (n + 1) (n + 1))
    (hc_int : ∀ r, r + 1 ≤ n →
      c n (r + 1) * (q ^ (-((r + 1 : ℕ) : ℤ)) - 1) - c n r * q ^ (-(r : ℤ)) =
        A n * (c (n + 1) (r + 1) - c n (r + 1)) + C n * (c (n - 1) (r + 1) - c n (r + 1))) :
    qInvSubOne q x * P n (qInvSubOne q x) =
      A n * (P (n + 1) (qInvSubOne q x) - P n (qInvSubOne q x)) +
        C n * (P (n - 1) (qInvSubOne q x) - P n (qInvSubOne q x)) := by
  set y : ℝ := qInvSubOne q x
  have hP_sum : ∀ m, m ≤ N →
      P m y = ∑ k ∈ range (N + 1), c m k * qInvPochBasis q k y := fun m hm ↦ by
    rw [hP m]
    exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) fun k _ hkm ↦ by
      rw [hc_zero m k (by rw [Finset.mem_range] at hkm; omega), zero_mul]
  have hN1_zero : qInvPochBasis q (N + 1) y = 0 := by
    rw [qInvPochBasis_eta, qPochhammer_zpow_neg_eq_zero hq (by omega : x < N + 1)]
  have hyP : y * P n y = ∑ k ∈ range (N + 1),
      (c n k * (q ^ (-(k : ℤ)) - 1) -
        (if 1 ≤ k then c n (k - 1) * q ^ (-((k - 1 : ℕ) : ℤ)) else 0)) *
        qInvPochBasis q k y := by
    rw [hP_sum n hn, Finset.mul_sum]
    simp_rw [fun k ↦ show y * (c n k * qInvPochBasis q k y) =
        c n k * (q ^ (-(k : ℤ)) - 1) * qInvPochBasis q k y -
          c n k * q ^ (-(k : ℤ)) * qInvPochBasis q (k + 1) y by
      rw [mul_left_comm, qInvPochBasis_mul_eta hq k x]; ring, Finset.sum_sub_distrib]
    have hshift :
        (∑ k ∈ range (N + 1), c n k * q ^ (-(k : ℤ)) * qInvPochBasis q (k + 1) y) =
        ∑ k ∈ range (N + 1),
          (if 1 ≤ k then c n (k - 1) * q ^ (-((k - 1 : ℕ) : ℤ)) else 0) *
            qInvPochBasis q k y := by
      rw [Finset.sum_range_succ, hN1_zero, mul_zero, add_zero, Finset.sum_range_succ',
        ite_eq_right_iff.mpr (by omega), zero_mul, add_zero]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [ite_eq_left_iff.mpr (by omega), Nat.add_sub_cancel]
    rw [hshift, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hlin : ∀ m, m ≤ N → ∀ c0 : ℝ,
      c0 * (P m y - P n y) =
        ∑ k ∈ range (N + 1), c0 * (c m k - c n k) * qInvPochBasis q k y := fun m hm c0 ↦ by
    rw [hP_sum m hm, hP_sum n hn, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hA_term : A n * (P (n + 1) y - P n y) =
      ∑ k ∈ range (N + 1), A n * (c (n + 1) k - c n k) * qInvPochBasis q k y := by
    rcases eq_or_lt_of_le hn with hn_eq | hn_lt
    · simp [hn_eq, hAN]
    · exact hlin (n + 1) hn_lt _
  have hRHS : A n * (P (n + 1) y - P n y) + C n * (P (n - 1) y - P n y) =
      ∑ k ∈ range (N + 1),
        (A n * (c (n + 1) k - c n k) + C n * (c (n - 1) k - c n k)) *
          qInvPochBasis q k y := by
    rw [hA_term, hlin (n - 1) (by omega) _, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hyP, hRHS]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  congr 1
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp [hc0]
  · rw [ite_eq_left_iff.mpr (by omega)]
    rcases lt_trichotomy k (n + 1) with hkn | hkn | hkn
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      rw [Nat.add_sub_cancel]; exact hc_int r (by omega)
    · rw [hkn, hc_zero n (n + 1) (Nat.lt_succ_self n), hc_zero (n - 1) (n + 1) (by omega),
        zero_mul, zero_sub, sub_zero, sub_self, mul_zero, add_zero, Nat.add_sub_cancel]
      rw [← neg_mul]; exact hc_top (by omega)
    · rw [hc_zero n k (by omega), hc_zero n (k - 1) (by omega), hc_zero (n + 1) k hkn,
        hc_zero (n - 1) k (by omega)]; ring

private lemma qInv_etaMat_facts {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) (hN : 1 ≤ N) :
    let ηMat := realDiagOp fun x : Fin (N + 1) ↦ qInvSubOne q x.val
    ηMat ≠ 0 ∧
      ‖ηMat‖ ^ 2 =
        (N : ℝ) + q ^ (-2 * (N : ℤ)) * (1 - q ^ N) * (1 - q ^ N * (1 + 2 * q)) /
          (1 - q ^ 2) := by
  intro ηMat
  have hnorm_pos := normSq_qInv_sub_one_zpow_pos hq0 hq1 hN
  have hnorm_sum : ‖ηMat‖ ^ 2 = ∑ x ∈ range (N + 1), (q ^ (-(x : ℤ)) - 1) ^ 2 := by
    rw [norm_sq_realDiagOp_nat]; simp only [qInvSubOne_def]
  have hη0 : ηMat ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm_sum; linarith
  exact ⟨hη0, hnorm_sum.trans (normSq_qInv_sub_one hq0 hq1 N)⟩

end QPowerHelpers

section QuantumQKrawtchouk

/-- Birth rate `B(x) = p⁻¹ q^x (q^{x - N} - 1)` for quantum `q`-Krawtchouk. -/
def quantumQKrawtchoukB (q : ℝ) (N : ℕ) (p : ℝ) (x : ℕ) : ℝ :=
  p⁻¹ * q ^ x * (q ^ ((x : ℤ) - N) - 1)

lemma quantumQKrawtchoukB_def (q : ℝ) (N : ℕ) (p : ℝ) (x : ℕ) :
    quantumQKrawtchoukB q N p x = p⁻¹ * q ^ x * (q ^ ((x : ℤ) - N) - 1) := by rfl

/-- Death rate `D(x) = (1 - q^x)(1 - p⁻¹ q^{x - N - 1})` for quantum `q`-Krawtchouk. -/
def quantumQKrawtchoukD (q : ℝ) (N : ℕ) (p : ℝ) (x : ℕ) : ℝ :=
  (1 - q ^ x) * (1 - p⁻¹ * q ^ ((x : ℤ) - N - 1))

lemma quantumQKrawtchoukD_def (q : ℝ) (N : ℕ) (p : ℝ) (x : ℕ) :
    quantumQKrawtchoukD q N p x = (1 - q ^ x) * (1 - p⁻¹ * q ^ ((x : ℤ) - N - 1)) := by rfl

/-- Energy eigenvalue `E(n) = 1 - q^n` for quantum `q`-Krawtchouk. -/
def quantumQKrawtchoukE (q : ℝ) (n : ℕ) : ℝ := 1 - q ^ n

lemma quantumQKrawtchoukE_def (q : ℝ) (n : ℕ) : quantumQKrawtchoukE q n = 1 - q ^ n := by rfl

@[simp]
lemma quantumQKrawtchoukE_zero (q : ℝ) : quantumQKrawtchoukE q 0 = 0 := by
  simp [quantumQKrawtchoukE_def]

/-- Three-term recurrence coefficient `A_n = -p⁻¹ q^{-n - N - 1} (1 - q^{N - n})`. -/
def quantumQKrawtchoukA (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  -p⁻¹ * q ^ (-(n : ℤ) - N - 1) * (1 - q ^ (N - n))

lemma quantumQKrawtchoukA_def (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) :
    quantumQKrawtchoukA q N p n = -p⁻¹ * q ^ (-(n : ℤ) - N - 1) * (1 - q ^ (N - n)) := by rfl

/-- Three-term recurrence coefficient `C_n = -(q^{-n} - 1)(1 - p⁻¹ q^{-n})`. -/
def quantumQKrawtchoukC (q p : ℝ) (n : ℕ) : ℝ :=
  -(q ^ (-(n : ℤ)) - 1) * (1 - p⁻¹ * q ^ (-(n : ℤ)))

lemma quantumQKrawtchoukC_def (q p : ℝ) (n : ℕ) :
    quantumQKrawtchoukC q p n = -(q ^ (-(n : ℤ)) - 1) * (1 - p⁻¹ * q ^ (-(n : ℤ))) := by rfl

/-- Quantum `q`-Krawtchouk polynomial `P_n(y)` in the coordinate `y = q^{-x} - 1`. -/
def quantumQKrawtchoukP (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1),
    (QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k * (p * q ^ (n + 1)) ^ k /
      (QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer (q ^ (-(N : ℤ))) q k)) *
    ∏ j ∈ range k, (1 - (y + 1) * q ^ j)

lemma quantumQKrawtchoukP_def (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) (y : ℝ) :
    quantumQKrawtchoukP q N p n y =
      ∑ k ∈ range (n + 1),
        (QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k * (p * q ^ (n + 1)) ^ k /
          (QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer (q ^ (-(N : ℤ))) q k)) *
        ∏ j ∈ range k, (1 - (y + 1) * q ^ j) := by rfl

/-- Polynomial `R₀(H) = ((q - 1)^2 / q) (H - 1)^2` for quantum `q`-Krawtchouk. -/
def quantumQKrawtchoukR0 (q : ℝ) : ℝ[X] := C ((q - 1) ^ 2 / q) * (X - 1) ^ 2

lemma quantumQKrawtchoukR0_def (q : ℝ) :
    quantumQKrawtchoukR0 q = C ((q - 1) ^ 2 / q) * (X - 1) ^ 2 := by rfl

/-- Polynomial `R₁(H) = ((q - 1)^2 / q) (H - 1)` for quantum `q`-Krawtchouk. -/
def quantumQKrawtchoukR1 (q : ℝ) : ℝ[X] := C ((q - 1) ^ 2 / q) * (X - 1)

lemma quantumQKrawtchoukR1_def (q : ℝ) :
    quantumQKrawtchoukR1 q = C ((q - 1) ^ 2 / q) * (X - 1) := by rfl

/-- Polynomial `R_{-1}(H)` for the quantum `q`-Krawtchouk double-commutator closure. -/
def quantumQKrawtchoukRm1 (q : ℝ) (N : ℕ) (p : ℝ) : ℝ[X] :=
  C ((q - 1) ^ 2 * (q ^ N - 1) / (p * q ^ 2 * q ^ N)) +
    C (-(q - 1) ^ 2 * (p * q * q ^ N - q * q ^ N - 1) / (p * q ^ 2 * q ^ N)) * X +
    C ((q - 1) ^ 2 / q) * X ^ 2

lemma quantumQKrawtchoukRm1_def (q : ℝ) (N : ℕ) (p : ℝ) :
    quantumQKrawtchoukRm1 q N p =
      C ((q - 1) ^ 2 * (q ^ N - 1) / (p * q ^ 2 * q ^ N)) +
        C (-(q - 1) ^ 2 * (p * q * q ^ N - q * q ^ N - 1) / (p * q ^ 2 * q ^ N)) * X +
        C ((q - 1) ^ 2 / q) * X ^ 2 := by rfl

/-- Frequency root `α₊(E(n)) = (1 - q) q^n`. -/
def quantumQKrawtchoukAlphaPlus (q : ℝ) (n : ℕ) : ℝ := (1 - q) * q ^ n

lemma quantumQKrawtchoukAlphaPlus_def (q : ℝ) (n : ℕ) :
    quantumQKrawtchoukAlphaPlus q n = (1 - q) * q ^ n := by rfl

/-- Frequency root `α₋(E(n)) = -(q⁻¹ - 1) q^n`. -/
def quantumQKrawtchoukAlphaMinus (q : ℝ) (n : ℕ) : ℝ := -(q⁻¹ - 1) * q ^ n

lemma quantumQKrawtchoukAlphaMinus_def (q : ℝ) (n : ℕ) :
    quantumQKrawtchoukAlphaMinus q n = -(q⁻¹ - 1) * q ^ n := by rfl

/-- Birth-death rate verification for quantum `q`-Krawtchouk (`0 < q < 1`, `q^(-N) < p`). -/
theorem quantumQKrawtchouk_isBirthDeathRates {N : ℕ} {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : q ^ (-(N : ℤ)) < p) :
    IsBirthDeathRates N (quantumQKrawtchoukB q N p) (quantumQKrawtchoukD q N p) := by
  have hp0 : 0 < p := (zpow_pos hq0 _).trans hp
  have hpinv : p⁻¹ < q ^ N := by
    have hp' : (q ^ N)⁻¹ < p := by rwa [← q_zpow_neg_nat]
    simpa [inv_inv] using inv_lt_of_inv_lt₀ (pow_pos hq0 N) hp'
  rw [isBirthDeathRates_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx1 _ ↦ ?_, by simp [quantumQKrawtchoukD_def],
    by simp [quantumQKrawtchoukB_def]⟩
  · rw [quantumQKrawtchoukB_def]
    exact mul_pos (mul_pos (inv_pos.mpr hp0) (pow_pos hq0 x))
      (sub_pos.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega)))
  · rw [quantumQKrawtchoukD_def]
    have hq_exp : q ^ ((x : ℤ) - N - 1) = (q ^ N)⁻¹ * q ^ ((x : ℤ) - 1) := by
      rw [← q_zpow_neg_nat, ← zpow_add₀ hq0.ne']; congr 1; omega
    have hprod_lt : p⁻¹ * q ^ ((x : ℤ) - N - 1) < 1 := by
      have hx1_le : q ^ ((x : ℤ) - 1) ≤ 1 := zpow_le_one_of_nonneg hq0 hq1 (by omega)
      calc p⁻¹ * q ^ ((x : ℤ) - N - 1)
          = p⁻¹ * (q ^ N)⁻¹ * q ^ ((x : ℤ) - 1) := by rw [hq_exp]; ring
        _ < q ^ N * (q ^ N)⁻¹ * q ^ ((x : ℤ) - 1) := by gcongr
        _ = q ^ ((x : ℤ) - 1) := by rw [mul_inv_cancel₀ (pow_pos hq0 N).ne', one_mul]
        _ ≤ 1 := hx1_le
    exact mul_pos (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))) (sub_pos.mpr hprod_lt)

/-- Strict monotonicity of the quantum `q`-Krawtchouk energy spectrum `E(n) = 1 - q^n`. -/
lemma quantumQKrawtchoukE_strictMono {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    StrictMono (quantumQKrawtchoukE q) := fun _ _ hmn ↦ by
  simp_rw [quantumQKrawtchoukE_def]
  exact sub_lt_sub_left (pow_lt_pow_right_of_lt_one₀ hq0 hq1 hmn) 1

/-- Normalization `quantumQKrawtchoukP q N p n 0 = 1`. -/
@[simp]
theorem quantumQKrawtchoukP_zero_arg (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) :
    quantumQKrawtchoukP q N p n 0 = 1 := by
  rw [quantumQKrawtchoukP_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hk0)) (by simp), mul_zero]
  · simp

/-- Normalization `P_n(η(0)) = 1` for quantum `q`-Krawtchouk. -/
theorem quantumQKrawtchoukP_eta_zero (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) :
    quantumQKrawtchoukP q N p n (qInvSubOne q 0) = 1 := by
  rw [qInvSubOne_zero, quantumQKrawtchoukP_zero_arg]

private def quantumQKrawtchoukCoeff (q : ℝ) (N : ℕ) (p : ℝ) (n k : ℕ) : ℝ :=
  QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k * (p * q ^ (n + 1)) ^ k /
    (QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer (q ^ (-(N : ℤ))) q k)

private lemma quantumQKrawtchoukP_eta_eq (q : ℝ) (N : ℕ) (p : ℝ) (n x : ℕ) :
    quantumQKrawtchoukP q N p n (qInvSubOne q x) =
      ∑ k ∈ range (n + 1),
        quantumQKrawtchoukCoeff q N p n k * QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q k := by
  rw [quantumQKrawtchoukP_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; exact qInvPochBasis_eta q k x

private lemma quantumQKrawtchoukCoeff_succ_k {q : ℝ} (hq : q ≠ 0) (N : ℕ) (p : ℝ) (n k : ℕ) :
    quantumQKrawtchoukCoeff q N p n (k + 1) =
      quantumQKrawtchoukCoeff q N p n k * ((1 - q ^ (-(n : ℤ)) * q ^ k) * (p * q ^ (n + 1)) /
        ((1 - q ^ (k + 1)) * (1 - q ^ (((k + 1 : ℕ) : ℤ) - 1 - N)))) := by
  have hpN : q ^ (-(N : ℤ)) * q ^ k = q ^ (((k + 1 : ℕ) : ℤ) - 1 - N) := by
    rw [← zpow_natCast, ← zpow_add₀ hq]; congr 1; omega
  rw [quantumQKrawtchoukCoeff, quantumQKrawtchoukCoeff, QAnalogue.qPochhammer_succ_right _ q k,
    QAnalogue.qPochhammer_succ_right q q k, QAnalogue.qPochhammer_succ_right (q ^ (-(N : ℤ))) q k,
    hpN, show 1 - q * q ^ k = 1 - q ^ (k + 1) by rw [pow_succ'], pow_succ, div_mul_div_comm]
  congr 1 <;> ring

private noncomputable def quantumQKrawtchoukDiffOp (q : ℝ) (N : ℕ) (p : ℝ) :
    (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun f x :=
    quantumQKrawtchoukB q N p x * (f x - f (x + 1)) +
      quantumQKrawtchoukD q N p x * (f x - f (x - 1))
  map_add' f g := by ext x; simp only [Pi.add_apply]; ring
  map_smul' r f := by ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma quantumQKrawtchoukDiffOp_basis_step {q : ℝ} (hq0 : 0 < q) (N : ℕ) {p : ℝ}
    (hp0 : p ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    quantumQKrawtchoukDiffOp q N p (fun x : ℕ ↦ QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q k) =
      (1 - q ^ k) • (fun x : ℕ ↦ QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q k) +
        (-(1 - q ^ k) * (1 - q ^ ((k : ℤ) - 1 - N)) / (p * q)) •
          (fun x : ℕ ↦ QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q (k - 1)) := by
  ext x
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel, quantumQKrawtchoukDiffOp, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hq_ne : q ≠ 0 := hq0.ne'
  rw [qInvPochBasis_diff_succ hq_ne r x, quantumQKrawtchoukD_def,
    mul_comm (1 - q ^ x), mul_assoc (1 - p⁻¹ * q ^ ((x : ℤ) - N - 1)),
    qInvPochBasis_diff_pred hq_ne r x, QAnalogue.qPochhammer_succ_right, quantumQKrawtchoukB_def]
  have hx1 : q ^ (-(x : ℤ) - 1) = (q ^ x)⁻¹ * q⁻¹ := by
    rw [show (-(x : ℤ) - 1) = -(x : ℤ) + (-1 : ℤ) by omega, zpow_add₀ hq_ne, q_zpow_neg_nat,
      _root_.zpow_neg_one]
  have hxN1 : q ^ ((x : ℤ) - N - 1) = q ^ x * (q ^ N)⁻¹ * q⁻¹ := by
    rw [show (x : ℤ) - N - 1 = (x : ℤ) + -(N : ℤ) + (-1 : ℤ) by omega, zpow_add₀ hq_ne,
      zpow_add₀ hq_ne, zpow_natCast, q_zpow_neg_nat, _root_.zpow_neg_one]
  have hkN : q ^ (((r + 1 : ℕ) : ℤ) - 1 - N) = q ^ r * (q ^ N)⁻¹ := by
    rw [show (((r + 1 : ℕ) : ℤ) - 1 - N) = (r : ℤ) - N by omega, q_zpow_sub_nat hq_ne]
  rw [q_zpow_sub_nat hq_ne x N, q_zpow_neg_nat q x, hx1, hxN1, hkN]
  field_simp [hp0, hq_ne, pow_ne_zero x hq_ne, pow_ne_zero N hq_ne]; ring

/-- Difference equation for quantum `q`-Krawtchouk polynomials on `{0, …, N}`. -/
theorem quantumQKrawtchouk_diff {N : ℕ} {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) {n x : ℕ} (hn : n ≤ N) :
    quantumQKrawtchoukB q N p x *
        (quantumQKrawtchoukP q N p n (qInvSubOne q x) -
          quantumQKrawtchoukP q N p n (qInvSubOne q (x + 1))) +
      quantumQKrawtchoukD q N p x *
        (quantumQKrawtchoukP q N p n (qInvSubOne q x) -
          quantumQKrawtchoukP q N p n (qInvSubOne q (x - 1))) =
      quantumQKrawtchoukE q n * quantumQKrawtchoukP q N p n (qInvSubOne q x) := by
  let φ : ℕ → ℕ → ℝ := fun k y ↦ QAnalogue.qPochhammer (q ^ (-(y : ℤ))) q k
  let eig : ℕ → ℝ := fun k ↦ 1 - q ^ k
  let sub : ℕ → ℝ := fun k ↦ -(1 - q ^ k) * (1 - q ^ ((k : ℤ) - 1 - N)) / (p * q)
  let c : ℕ → ℝ := quantumQKrawtchoukCoeff q N p n
  have h0 : quantumQKrawtchoukDiffOp q N p (φ 0) = eig 0 • φ 0 := by
    ext y; simp [quantumQKrawtchoukDiffOp, φ, eig]
  have hstep : ∀ k, 1 ≤ k → k ≤ n →
      quantumQKrawtchoukDiffOp q N p (φ k) = eig k • φ k + sub k • φ (k - 1) :=
    fun k hk _ ↦ quantumQKrawtchoukDiffOp_basis_step hq0 N hp0.ne' hk
  have hrec : ∀ k, k < n → c k * eig k + c (k + 1) * sub (k + 1) = c k * eig n := by
    intro k hkn
    have hq_ne : q ≠ 0 := hq0.ne'
    have hf_q : 1 - q ^ (k + 1) ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq1 (by omega)).ne'
    have hf_N : 1 - q ^ (((k + 1 : ℕ) : ℤ) - 1 - N) ≠ 0 :=
      sub_ne_zero.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega)).ne
    have hD_ne : (1 - q ^ (k + 1)) * (1 - q ^ (((k + 1 : ℕ) : ℤ) - 1 - N)) ≠ 0 :=
      mul_ne_zero hf_q hf_N
    have hpq_ne : p * q ≠ 0 := mul_ne_zero hp0.ne' hq_ne
    have hcs : c (k + 1) * sub (k + 1) = c k * (-(1 - q ^ (-(n : ℤ)) * q ^ k) * q ^ n) := by
      dsimp only [c, sub]
      rw [quantumQKrawtchoukCoeff_succ_k hq_ne N p n k, mul_assoc]
      congr 1
      rw [pow_succ']
      field_simp [hpq_ne, hD_ne]
    rw [hcs, show -(1 - q ^ (-(n : ℤ)) * q ^ k) * q ^ n = q ^ k - q ^ n by
      rw [q_zpow_neg_nat]; field_simp [(pow_pos hq0 n).ne']; ring]
    dsimp only [eig]; ring
  have heval := congr_fun (Hypergeometric.map_sum_eq_smul_of_bidiagonal
    (quantumQKrawtchoukDiffOp q N p) φ eig sub c n h0 hstep hrec) x
  have hsum_fn : ∀ y, (∑ k ∈ range (n + 1), c k • φ k) y =
      quantumQKrawtchoukP q N p n (qInvSubOne q y) := fun y ↦ by
    rw [quantumQKrawtchoukP_eta_eq, Finset.sum_apply]; rfl
  simpa only [quantumQKrawtchoukDiffOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
    smul_eq_mul, hsum_fn, eig, quantumQKrawtchoukE_def] using heval

private lemma quantumQKrawtchouk_threeTerm_interior_alg (q p u M K : ℝ)
    (hq : q ≠ 0) (hp : p ≠ 0) (hu : u ≠ 0) (hM : M ≠ 0) (hK : K ≠ 0)
    (hfnr : 1 - u⁻¹ * K ≠ 0) (hfn0 : 1 - u⁻¹ ≠ 0) :
    (q⁻¹ * K⁻¹ - 1) -
        ((1 - K * q) * (1 - M⁻¹ * K) / ((1 - u⁻¹ * K) * (p * (u * q)))) * K⁻¹ =
      -p⁻¹ * (u⁻¹ * M⁻¹ * q⁻¹) * (1 - M * u⁻¹) *
          ((1 - u⁻¹ * q⁻¹) * (K * q) / (1 - u⁻¹ * K) - 1) +
        -(u⁻¹ - 1) * (1 - p⁻¹ * u⁻¹) *
          ((1 - u⁻¹ * K * q) * (K * q)⁻¹ / (1 - u⁻¹) - 1) := by
  have hUK : u - K ≠ 0 := fun h ↦ hfnr (by
    rw [show 1 - u⁻¹ * K = (u - K) / u by field_simp [hu], h, zero_div])
  have hU1 : u - 1 ≠ 0 := fun h ↦ hfn0 (by
    rw [show 1 - u⁻¹ = (u - 1) / u by field_simp [hu], h, zero_div])
  rw [show 1 - u⁻¹ * K = (u - K) / u by field_simp [hu],
    show 1 - u⁻¹ = (u - 1) / u by field_simp [hu]]
  field_simp [hq, hp, hu, hM, hK, hUK, hU1]; ring

private lemma quantumQKrawtchouk_threeTerm_interior {N n r : ℕ} {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hn : n ≤ N) (hrn : r + 1 ≤ n) :
    quantumQKrawtchoukCoeff q N p n (r + 1) * (q ^ (-((r + 1 : ℕ) : ℤ)) - 1) -
        quantumQKrawtchoukCoeff q N p n r * q ^ (-(r : ℤ)) =
      quantumQKrawtchoukA q N p n *
          (quantumQKrawtchoukCoeff q N p (n + 1) (r + 1) -
            quantumQKrawtchoukCoeff q N p n (r + 1)) +
        quantumQKrawtchoukC q p n *
          (quantumQKrawtchoukCoeff q N p (n - 1) (r + 1) -
            quantumQKrawtchoukCoeff q N p n (r + 1)) := by
  have hq_ne : q ≠ 0 := hq0.ne'
  have hn1 : 1 ≤ n := by omega
  have hf_q : 1 - q ^ (r + 1) ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq1 (by omega)).ne'
  have hf_N : 1 - q ^ (-(N : ℤ)) * q ^ r ≠ 0 := by
    rw [← zpow_natCast, ← zpow_add₀ hq_ne]
    exact sub_ne_zero.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega)).ne
  have hf_nr : 1 - q ^ (-(n : ℤ) + (r : ℤ)) ≠ 0 :=
    sub_ne_zero.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega)).ne
  have hf_n0 : 1 - q ^ (-(n : ℤ)) ≠ 0 :=
    sub_ne_zero.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega)).ne
  have hnr_ne : 1 - q ^ (-(n : ℤ)) * q ^ r ≠ 0 := by rwa [← zpow_natCast, ← zpow_add₀ hq_ne]
  have hpqn_ne : p * q ^ (n + 1) ≠ 0 := mul_ne_zero hp0.ne' (pow_pos hq0 _).ne'
  have hc_inv :
      quantumQKrawtchoukCoeff q N p n r =
        quantumQKrawtchoukCoeff q N p n (r + 1) *
          ((1 - q ^ (r + 1)) * (1 - q ^ (-(N : ℤ)) * q ^ r) /
            ((1 - q ^ (-(n : ℤ)) * q ^ r) * (p * q ^ (n + 1)))) := by
    have hc_curr := quantumQKrawtchoukCoeff_succ_k hq_ne N p n r
    rw [show (((r + 1 : ℕ) : ℤ) - 1 - N) = -(N : ℤ) + (r : ℤ) by omega,
      zpow_add₀ hq_ne (-(N : ℤ)) (r : ℤ), zpow_natCast q r] at hc_curr
    rw [hc_curr, mul_assoc, div_mul_div_cancel₀ (mul_ne_zero hf_q hf_N),
      div_self (mul_ne_zero hnr_ne hpqn_ne), mul_one]
  have hq_succ : QAnalogue.qPochhammer (q ^ (-((n + 1 : ℕ) : ℤ))) q (r + 1) =
      QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q (r + 1) *
        ((1 - q ^ (-((n + 1 : ℕ) : ℤ))) / (1 - q ^ (-(n : ℤ) + (r : ℤ)))) := by
    have hs := qPochhammer_zpow_neg_succ_div hq_ne n (r + 1)
    rw [show (-(n : ℤ) + ((r + 1 : ℕ) : ℤ) - 1) = -(n : ℤ) + (r : ℤ) by omega] at hs
    rw [← mul_div_assoc]
    exact eq_div_of_mul_eq hf_nr (hs.trans (mul_comm _ _))
  have hc_succ :
      quantumQKrawtchoukCoeff q N p (n + 1) (r + 1) =
        quantumQKrawtchoukCoeff q N p n (r + 1) *
          ((1 - q ^ (-((n + 1 : ℕ) : ℤ))) * q ^ (r + 1) / (1 - q ^ (-(n : ℤ) + (r : ℤ)))) := by
    rw [quantumQKrawtchoukCoeff, quantumQKrawtchoukCoeff, hq_succ,
      show (p * q ^ (n + 1 + 1)) ^ (r + 1) = (p * q ^ (n + 1)) ^ (r + 1) * q ^ (r + 1) by
        rw [← mul_pow]; congr 1; rw [pow_succ]; ring]
    ring
  have hq_pred : QAnalogue.qPochhammer (q ^ (-((n - 1 : ℕ) : ℤ))) q (r + 1) =
      QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q (r + 1) *
        ((1 - q ^ (-(n : ℤ) + ((r + 1 : ℕ) : ℤ))) / (1 - q ^ (-(n : ℤ)))) := by
    rw [← mul_div_assoc]
    exact eq_div_of_mul_eq hf_n0 (qPochhammer_zpow_neg_pred hq_ne (k := r + 1) hn1)
  have hc_pred :
      quantumQKrawtchoukCoeff q N p (n - 1) (r + 1) =
        quantumQKrawtchoukCoeff q N p n (r + 1) *
          ((1 - q ^ (-(n : ℤ) + ((r + 1 : ℕ) : ℤ))) * (q ^ (r + 1))⁻¹ /
            (1 - q ^ (-(n : ℤ)))) := by
    rw [quantumQKrawtchoukCoeff, quantumQKrawtchoukCoeff, hq_pred,
      show (p * q ^ (n - 1 + 1)) ^ (r + 1) = (p * q ^ (n + 1)) ^ (r + 1) * (q ^ (r + 1))⁻¹ by
        rw [Nat.sub_add_cancel hn1, mul_pow, mul_pow, pow_succ q n, mul_pow]
        field_simp [(pow_pos hq0 (r + 1)).ne']]
    ring
  have h6 : q ^ (-(n : ℤ) + (r : ℤ)) = (q ^ n)⁻¹ * q ^ r := by
    rw [zpow_add₀ hq_ne, q_zpow_neg_nat, zpow_natCast]
  have h7 : q ^ (-(n : ℤ) + ((r + 1 : ℕ) : ℤ)) = (q ^ n)⁻¹ * q ^ r * q := by
    rw [zpow_add₀ hq_ne, q_zpow_neg_nat, zpow_natCast, pow_succ]; ring
  have hNn := q_pow_sub_nat hq_ne hn
  have hnN1 := q_zpow_neg_sub_sub_one hq_ne n N
  have halg := quantumQKrawtchouk_threeTerm_interior_alg q p (q ^ n) (q ^ N) (q ^ r) hq_ne
    hp0.ne' (pow_pos hq0 n).ne' (pow_pos hq0 N).ne' (pow_pos hq0 r).ne'
    (by rwa [← h6]) (by rwa [← q_zpow_neg_nat q n])
  rw [hc_inv, hc_succ, hc_pred, quantumQKrawtchoukA_def, quantumQKrawtchoukC_def,
    q_zpow_neg_succ q r, q_zpow_neg_nat q r, q_zpow_neg_nat q N, q_zpow_neg_nat q n,
    q_zpow_neg_succ q n, h6, h7, hNn, hnN1, pow_succ q r, pow_succ q n]
  set C0 := quantumQKrawtchoukCoeff q N p n (r + 1)
  linear_combination C0 * halg

/-- Three-term recurrence for quantum `q`-Krawtchouk polynomials on `{0, …, N}`. -/
theorem quantumQKrawtchouk_threeTerm {N : ℕ} {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) {n x : ℕ} (hn : n ≤ N) (hx : x ≤ N) :
    qInvSubOne q x * quantumQKrawtchoukP q N p n (qInvSubOne q x) =
      quantumQKrawtchoukA q N p n *
          (quantumQKrawtchoukP q N p (n + 1) (qInvSubOne q x) -
            quantumQKrawtchoukP q N p n (qInvSubOne q x)) +
        quantumQKrawtchoukC q p n *
          (quantumQKrawtchoukP q N p (n - 1) (qInvSubOne q x) -
            quantumQKrawtchoukP q N p n (qInvSubOne q x)) := by
  have hq_ne : q ≠ 0 := hq0.ne'
  refine qInvPoch_threeTerm_of_coeff hq_ne hn hx (quantumQKrawtchoukP q N p)
    (quantumQKrawtchoukA q N p) (quantumQKrawtchoukC q p) (quantumQKrawtchoukCoeff q N p)
    (fun m ↦ by rw [quantumQKrawtchoukP_def]; rfl)
    (fun m ↦ by simp [quantumQKrawtchoukCoeff])
    (fun m k hmk ↦ by
      rw [quantumQKrawtchoukCoeff, qPochhammer_zpow_neg_eq_zero hq_ne hmk, zero_mul, zero_div])
    (by simp [quantumQKrawtchoukA_def])
    (fun hn_lt ↦ ?_)
    (fun r hrn ↦ quantumQKrawtchouk_threeTerm_interior hq0 hq1 hp0 hn hrn)
  set D := (1 - q ^ (n + 1)) * (1 - (q ^ N)⁻¹ * q ^ n)
  have hD_ne : D ≠ 0 := by
    refine mul_ne_zero (sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq1 (by omega)).ne') ?_
    rw [← q_zpow_neg_nat, ← zpow_natCast, ← zpow_add₀ hq_ne]
    exact sub_ne_zero.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega)).ne
  have hpow_step : (p * q ^ (n + 1 + 1)) ^ (n + 1) =
      (p * q ^ (n + 1)) ^ n * (p * q ^ n * q ^ (n + 2)) := by
    rw [pow_succ, mul_pow, mul_pow, pow_succ q (n + 1), mul_pow]; ring
  have hc_top : quantumQKrawtchoukCoeff q N p (n + 1) (n + 1) =
      quantumQKrawtchoukCoeff q N p n n *
        ((1 - q ^ (-((n + 1 : ℕ) : ℤ))) * (p * q ^ n * q ^ (n + 2)) / D) := by
    rw [quantumQKrawtchoukCoeff, quantumQKrawtchoukCoeff, QAnalogue.qPochhammer_succ_left,
      show q ^ (-((n + 1 : ℕ) : ℤ)) * q = q ^ (-(n : ℤ)) by
        rw [← zpow_add_one₀ hq_ne]; congr 1; omega,
      hpow_step, QAnalogue.qPochhammer_succ_right q q n,
      QAnalogue.qPochhammer_succ_right (q ^ (-(N : ℤ))) q n, q_zpow_neg_nat q N,
      show 1 - q * q ^ n = 1 - q ^ (n + 1) by rw [pow_succ'], div_mul_div_comm]
    dsimp only [D]; congr 1 <;> ring
  have hNn := q_pow_sub_nat hq_ne hn
  have hnN1 := q_zpow_neg_sub_sub_one hq_ne n N
  rw [hc_top, quantumQKrawtchoukA_def, hNn, hnN1, q_zpow_neg_nat q n, q_zpow_neg_succ q n]
  set Cnn := quantumQKrawtchoukCoeff q N p n n
  have hq_eq : -(q ^ n)⁻¹ =
      -p⁻¹ * ((q ^ n)⁻¹ * (q ^ N)⁻¹ * q⁻¹) * (1 - q ^ N * (q ^ n)⁻¹) *
        ((1 - q⁻¹ * (q ^ n)⁻¹) * (p * q ^ n * q ^ (n + 2)) / D) := by
    rw [mul_div_assoc', eq_div_iff hD_ne]; dsimp only [D]
    rw [pow_succ q n, pow_succ q (n + 1), pow_succ q n]
    field_simp [hp0.ne', hq_ne, (pow_pos hq0 n).ne', (pow_pos hq0 N).ne']; ring
  linear_combination Cnn * hq_eq

private lemma quantumQKrawtchouk_hR_diag {q : ℝ} (hq0 : 0 < q) (N : ℕ) {p : ℝ} (hp0 : p ≠ 0)
    {n : ℕ} (hn : n ≤ N) :
    (quantumQKrawtchoukR0 q).eval (quantumQKrawtchoukE q n) *
        (-(quantumQKrawtchoukA q N p n + quantumQKrawtchoukC q p n)) =
      -(quantumQKrawtchoukRm1 q N p).eval (quantumQKrawtchoukE q n) := by
  rw [quantumQKrawtchoukR0_def, quantumQKrawtchoukA_def, quantumQKrawtchoukC_def,
    quantumQKrawtchoukRm1_def, quantumQKrawtchoukE_def]
  simp only [eval_add, eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one]
  have hq_ne : q ≠ 0 := hq0.ne'
  have hNn := q_pow_sub_nat hq_ne hn
  have hnN1 := q_zpow_neg_sub_sub_one hq_ne n N
  rw [hNn, hnN1, q_zpow_neg_nat q n]
  field_simp [hq_ne, hp0, pow_ne_zero n hq_ne, pow_ne_zero N hq_ne]; ring

/-- End-to-end Krylov moment theorem and double-commutator closure for the quantum `q`-Krawtchouk
system (`\eqref{qqKr}`). -/
theorem quantumQKrawtchouk_moments {N : ℕ} (hN : 1 ≤ N) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : q ^ (-(N : ℤ)) < p) :
    let B := quantumQKrawtchoukB q N p
    let D := quantumQKrawtchoukD q N p
    let η := qInvSubOne q
    let H := birthDeathHam N B D
    let ηMat := realDiagOp fun x : Fin (N + 1) ↦ η x.val
    ∃ (U : OpMat N) (d : ℕ → ℝ),
      (∀ n, n ≤ N → 0 < d n) ∧
      Uᴴ * U = 1 ∧
      U * Uᴴ = 1 ∧
      H = spectralOp U (fun n ↦ (quantumQKrawtchoukE q n.val : ℂ)) ∧
      (∀ n, n ≤ N → 0 ≤ quantumQKrawtchoukE q n) ∧
      liouvillePow H 2 ηMat =
        ηMat * Polynomial.aeval H (quantumQKrawtchoukR0 q) +
          liouville H ηMat * Polynomial.aeval H (quantumQKrawtchoukR1 q) +
          Polynomial.aeval H (quantumQKrawtchoukRm1 q N p) ∧
      0 < ∑ x ∈ range (N + 1), (q ^ (-(x : ℤ)) - 1) ^ 2 ∧
      ∀ m : ℕ, 1 ≤ m →
        krylovMoment H ηMat (2 * m) =
          2 * (∑ n ∈ range N, quantumQKrawtchoukA q N p n * quantumQKrawtchoukC q p (n + 1) *
            quantumQKrawtchoukAlphaPlus q n ^ (2 * m)) /
            (∑ x ∈ range (N + 1), (q ^ (-(x : ℤ)) - 1) ^ 2) ∧
        krylovMoment H ηMat (2 * m - 1) = 0 := by
  have hp0 : 0 < p := (zpow_pos hq0 _).trans hp
  have hBD := quantumQKrawtchouk_isBirthDeathRates (N := N) hq0 hq1 hp
  have hE_inj : ∀ m n, m ≤ N → n ≤ N → m ≠ n →
      quantumQKrawtchoukE q m ≠ quantumQKrawtchoukE q n :=
    fun _ _ _ _ hmn ↦ (quantumQKrawtchoukE_strictMono hq0 hq1).injective.ne hmn
  have hf0 : ∀ n, n ≤ N → quantumQKrawtchoukP q N p n (qInvSubOne q 0) ≠ 0 := fun n _ ↦ by
    rw [quantumQKrawtchoukP_eta_zero]; exact one_ne_zero
  have hsum : ∀ n ≤ N, quantumQKrawtchoukAlphaPlus q n + quantumQKrawtchoukAlphaMinus q n =
      (quantumQKrawtchoukR1 q).eval (quantumQKrawtchoukE q n) := fun n _ ↦ by
    rw [quantumQKrawtchoukAlphaPlus_def, quantumQKrawtchoukAlphaMinus_def,
      quantumQKrawtchoukR1_def, quantumQKrawtchoukE_def]
    simp only [eval_mul, eval_C, eval_sub, eval_X, eval_one]; field_simp [hq0.ne']; ring
  have hprod : ∀ n ≤ N, quantumQKrawtchoukAlphaPlus q n * quantumQKrawtchoukAlphaMinus q n =
      -(quantumQKrawtchoukR0 q).eval (quantumQKrawtchoukE q n) := fun n _ ↦ by
    rw [quantumQKrawtchoukAlphaPlus_def, quantumQKrawtchoukAlphaMinus_def,
      quantumQKrawtchoukR0_def, quantumQKrawtchoukE_def]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one]; field_simp [hq0.ne']; ring
  have halp : ∀ n < N,
      quantumQKrawtchoukE q (n + 1) - quantumQKrawtchoukE q n =
        quantumQKrawtchoukAlphaPlus q n := fun n _ ↦ by
    rw [quantumQKrawtchoukE_def, quantumQKrawtchoukE_def, quantumQKrawtchoukAlphaPlus_def,
      pow_succ]; ring
  have halm : ∀ n, 1 ≤ n → n ≤ N →
      quantumQKrawtchoukE q (n - 1) - quantumQKrawtchoukE q n =
        quantumQKrawtchoukAlphaMinus q n := fun n hn1 _ ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    rw [Nat.add_sub_cancel, quantumQKrawtchoukE_def, quantumQKrawtchoukE_def,
      quantumQKrawtchoukAlphaMinus_def, pow_succ]; field_simp [hq0.ne']; ring
  have hshift : ∀ n < N,
      quantumQKrawtchoukAlphaMinus q (n + 1) = -quantumQKrawtchoukAlphaPlus q n := fun n _ ↦ by
    rw [quantumQKrawtchoukAlphaMinus_def, quantumQKrawtchoukAlphaPlus_def, pow_succ]
    field_simp [hq0.ne']
  have hη_nz : (realDiagOp fun x : Fin (N + 1) ↦ qInvSubOne q x.val) ≠ 0 :=
    realDiagOp_nat_ne_zero_of_ne (x := 1) hN (by
      rw [qInvSubOne_def]
      simp only [Nat.cast_one, Int.reduceNeg, _root_.zpow_neg, zpow_ofNat, pow_one, ne_eq]
      exact (sub_pos.mpr ((one_lt_inv₀ hq0).mpr hq1)).ne')
  have hmain := discrete_system_moments_of_data hBD hη_nz hE_inj hf0
    (fun n x hn _ ↦ quantumQKrawtchouk_diff hq0 hq1 hp0 hn)
    (fun n hn x hx ↦ quantumQKrawtchouk_threeTerm hq0 hq1 hp0 hn hx)
    (by simp [quantumQKrawtchoukC_def]) (by simp [quantumQKrawtchoukA_def])
    hsum hprod halp halm hshift (fun n hn ↦ quantumQKrawtchouk_hR_diag hq0 N hp0.ne' hn)
  rcases hmain with ⟨U, d, hd_pos, hUl, hUr, hHU, hEnn, htwocom, hnorm_pos, hmom⟩
  refine ⟨U, d, hd_pos, hUl, hUr, hHU, hEnn, htwocom,
    by simpa only [qInvSubOne_def] using hnorm_pos, fun m hm ↦ ?_⟩
  rcases hmom m hm with ⟨heven, hodd⟩
  exact ⟨by simpa only [qInvSubOne_def] using heven, hodd⟩

/-- Closed-form Krylov moments `\eqref{qqKr}` and norm squared denominator (`normSq_qInv_sub_one`)
for the quantum `q`-Krawtchouk Hamiltonian. -/
theorem krylovMoment_quantumQKrawtchouk {N : ℕ} (hN : 1 ≤ N) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : q ^ (-(N : ℤ)) < p) :
    let H := birthDeathHam N (quantumQKrawtchoukB q N p) (quantumQKrawtchoukD q N p)
    let ηMat := realDiagOp fun x : Fin (N + 1) ↦ qInvSubOne q x.val
    ηMat ≠ 0 ∧
      ‖ηMat‖ ^ 2 =
        (N : ℝ) + q ^ (-2 * (N : ℤ)) * (1 - q ^ N) * (1 - q ^ N * (1 + 2 * q)) /
          (1 - q ^ 2) ∧
      ∀ m : ℕ, 1 ≤ m →
        krylovMoment H ηMat (2 * m) =
          2 * p⁻¹ * (1 - q) ^ (2 * m) *
            (∑ n ∈ range N, q ^ (-(n : ℤ) - N - 1) * (1 - q ^ (N - n)) *
              (q ^ (-(n + 1 : ℤ)) - 1) * (1 - p⁻¹ * q ^ (-(n + 1 : ℤ))) * q ^ (2 * m * n)) /
            (∑ x ∈ range (N + 1), (q ^ (-(x : ℤ)) - 1) ^ 2) ∧
        krylovMoment H ηMat (2 * m - 1) = 0 ∧
        0 < krylovMoment H ηMat (2 * m) := by
  intro H ηMat
  obtain ⟨_, _, _, _, _, _, _, _, hnorm_pos, hmom⟩ := quantumQKrawtchouk_moments hN hq0 hq1 hp
  obtain ⟨hη0, hnorm_closed⟩ := qInv_etaMat_facts hq0 hq1 N hN
  have hp0 : 0 < p := (zpow_pos hq0 _).trans hp
  have hpinv : p⁻¹ < q ^ N := by
    have hp' : (q ^ N)⁻¹ < p := by rwa [← q_zpow_neg_nat]
    simpa [inv_inv] using inv_lt_of_inv_lt₀ (pow_pos hq0 N) hp'
  refine ⟨hη0, hnorm_closed, fun m hm ↦ ?_⟩
  obtain ⟨heven0, hodd⟩ := hmom m hm
  have heven :
      krylovMoment H ηMat (2 * m) =
        2 * p⁻¹ * (1 - q) ^ (2 * m) *
          (∑ n ∈ range N, q ^ (-(n : ℤ) - N - 1) * (1 - q ^ (N - n)) *
            (q ^ (-(n + 1 : ℤ)) - 1) * (1 - p⁻¹ * q ^ (-(n + 1 : ℤ))) * q ^ (2 * m * n)) /
          (∑ x ∈ range (N + 1), (q ^ (-(x : ℤ)) - 1) ^ 2) := by
    rw [heven0]
    have hsum_eq :
        ∑ n ∈ range N, quantumQKrawtchoukA q N p n * quantumQKrawtchoukC q p (n + 1) *
          quantumQKrawtchoukAlphaPlus q n ^ (2 * m) =
        p⁻¹ * (1 - q) ^ (2 * m) *
          ∑ n ∈ range N, q ^ (-(n : ℤ) - N - 1) * (1 - q ^ (N - n)) *
            (q ^ (-(n + 1 : ℤ)) - 1) * (1 - p⁻¹ * q ^ (-(n + 1 : ℤ))) * q ^ (2 * m * n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [quantumQKrawtchoukA_def, quantumQKrawtchoukC_def, quantumQKrawtchoukAlphaPlus_def,
        mul_pow, show (q ^ n) ^ (2 * m) = q ^ (2 * m * n) by rw [← pow_mul, mul_comm n (2 * m)],
        show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega]
      ring
    rw [hsum_eq]; ring
  have hpos : 0 < krylovMoment H ηMat (2 * m) := by
    rw [heven]
    refine div_pos (mul_pos (mul_pos (mul_pos two_pos (inv_pos.mpr hp0))
      (pow_pos (sub_pos.mpr hq1) (2 * m)))
      (Finset.sum_pos (fun n hn ↦ ?_) ⟨0, Finset.mem_range.mpr hN⟩)) hnorm_pos
    have hnN : n < N := Finset.mem_range.mp hn
    have h1 : 0 < q ^ (-(n : ℤ) - N - 1) := zpow_pos hq0 _
    have h2 : 0 < 1 - q ^ (N - n) := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))
    have h3 : 0 < q ^ (-((n : ℤ) + 1)) - 1 := sub_pos.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega))
    have h4 : 0 < 1 - p⁻¹ * q ^ (-((n : ℤ) + 1)) := by
      have hq_exp : q ^ (-((n : ℤ) + 1)) = (q ^ N)⁻¹ * q ^ ((N : ℤ) - (n + 1)) := by
        rw [← q_zpow_neg_nat, ← zpow_add₀ hq0.ne']; congr 1; omega
      have hle : q ^ ((N : ℤ) - (n + 1)) ≤ 1 := zpow_le_one_of_nonneg hq0 hq1 (by omega)
      have hlt : p⁻¹ * q ^ (-((n : ℤ) + 1)) < 1 := by
        calc p⁻¹ * q ^ (-((n : ℤ) + 1))
            = p⁻¹ * (q ^ N)⁻¹ * q ^ ((N : ℤ) - (n + 1)) := by rw [hq_exp]; ring
          _ < q ^ N * (q ^ N)⁻¹ * q ^ ((N : ℤ) - (n + 1)) := by gcongr
          _ = q ^ ((N : ℤ) - (n + 1)) := by rw [mul_inv_cancel₀ (pow_pos hq0 N).ne', one_mul]
          _ ≤ 1 := hle
      exact sub_pos.mpr hlt
    exact mul_pos (mul_pos (mul_pos (mul_pos h1 h2) (by simpa using h3)) (by simpa using h4))
      (pow_pos hq0 _)
  exact ⟨heven, hodd, hpos⟩

/-- Closed-form denominator form of `\eqref{qqKr}` using `normSq_qInv_sub_one`. -/
theorem krylovMoment_quantumQKrawtchouk_closedDenom {N : ℕ} (hN : 1 ≤ N) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : q ^ (-(N : ℤ)) < p) {m : ℕ} (hm : 1 ≤ m) :
    let H := birthDeathHam N (quantumQKrawtchoukB q N p) (quantumQKrawtchoukD q N p)
    let ηMat := realDiagOp fun x : Fin (N + 1) ↦ qInvSubOne q x.val
    krylovMoment H ηMat (2 * m) =
      2 * p⁻¹ * (1 - q) ^ (2 * m) *
        (∑ n ∈ range N, q ^ (-(n : ℤ) - N - 1) * (1 - q ^ (N - n)) *
          (q ^ (-(n + 1 : ℤ)) - 1) * (1 - p⁻¹ * q ^ (-(n + 1 : ℤ))) * q ^ (2 * m * n)) /
        ((N : ℝ) + q ^ (-2 * (N : ℤ)) * (1 - q ^ N) * (1 - q ^ N * (1 + 2 * q)) /
          (1 - q ^ 2)) := by
  intro H ηMat
  have h := ((krylovMoment_quantumQKrawtchouk hN hq0 hq1 hp).2.2 m hm).1
  rw [h, normSq_qInv_sub_one hq0 hq1 N]

end QuantumQKrawtchouk

section QKrawtchouk

/-- Birth rate `B(x) = q^{x - N} - 1` for `q`-Krawtchouk. -/
def qKrawtchoukB (q : ℝ) (N : ℕ) (x : ℕ) : ℝ := q ^ ((x : ℤ) - N) - 1

lemma qKrawtchoukB_def (q : ℝ) (N : ℕ) (x : ℕ) :
    qKrawtchoukB q N x = q ^ ((x : ℤ) - N) - 1 := by rfl

/-- Death rate `D(x) = p (1 - q^x)` for `q`-Krawtchouk. -/
def qKrawtchoukD (q p : ℝ) (x : ℕ) : ℝ := p * (1 - q ^ x)

lemma qKrawtchoukD_def (q p : ℝ) (x : ℕ) :
    qKrawtchoukD q p x = p * (1 - q ^ x) := by rfl

/-- Energy eigenvalue `E(n) = (q^{-n} - 1)(1 + p q^n)` for `q`-Krawtchouk. -/
def qKrawtchoukE (q p : ℝ) (n : ℕ) : ℝ := (q ^ (-(n : ℤ)) - 1) * (1 + p * q ^ n)

lemma qKrawtchoukE_def (q p : ℝ) (n : ℕ) :
    qKrawtchoukE q p n = (q ^ (-(n : ℤ)) - 1) * (1 + p * q ^ n) := by rfl

@[simp]
lemma qKrawtchoukE_zero (q p : ℝ) : qKrawtchoukE q p 0 = 0 := by
  simp [qKrawtchoukE_def]

/-- Three-term recurrence coefficient
`A_n = -(q^{n - N} - 1)(1 + p q^n) / ((1 + p q^{2n})(1 + p q^{2n + 1}))`. -/
def qKrawtchoukA (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  -(q ^ ((n : ℤ) - N) - 1) * (1 + p * q ^ n) /
    ((1 + p * q ^ (2 * n)) * (1 + p * q ^ (2 * n + 1)))

lemma qKrawtchoukA_def (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) :
    qKrawtchoukA q N p n =
      -(q ^ ((n : ℤ) - N) - 1) * (1 + p * q ^ n) /
        ((1 + p * q ^ (2 * n)) * (1 + p * q ^ (2 * n + 1))) := by rfl

/-- Three-term recurrence coefficient
`C_n = -p q^{2n - N - 1} (1 - q^n)(1 + p q^{n + N}) / ((1 + p q^{2n - 1})(1 + p q^{2n}))`. -/
def qKrawtchoukC (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  -p * q ^ (2 * (n : ℤ) - N - 1) * (1 - q ^ n) * (1 + p * q ^ (n + N)) /
    ((1 + p * q ^ (2 * (n : ℤ) - 1)) * (1 + p * q ^ (2 * n)))

lemma qKrawtchoukC_def (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) :
    qKrawtchoukC q N p n =
      -p * q ^ (2 * (n : ℤ) - N - 1) * (1 - q ^ n) * (1 + p * q ^ (n + N)) /
        ((1 + p * q ^ (2 * (n : ℤ) - 1)) * (1 + p * q ^ (2 * n))) := by rfl

/-- `q`-Krawtchouk polynomial `P_n(y)` in the coordinate `y = q^{-x} - 1`. -/
def qKrawtchoukP (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1),
    (QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k * QAnalogue.qPochhammer (-p * q ^ n) q k * q ^ k /
      (QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer (q ^ (-(N : ℤ))) q k)) *
    ∏ j ∈ range k, (1 - (y + 1) * q ^ j)

lemma qKrawtchoukP_def (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) (y : ℝ) :
    qKrawtchoukP q N p n y =
      ∑ k ∈ range (n + 1),
        (QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k *
            QAnalogue.qPochhammer (-p * q ^ n) q k * q ^ k /
          (QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer (q ^ (-(N : ℤ))) q k)) *
        ∏ j ∈ range k, (1 - (y + 1) * q ^ j) := by rfl

/-- Polynomial `R₀(H) = ((q - 1)^2 / q)((H + 1 - p)^2 + p(q + 2 + q⁻¹))` for `q`-Krawtchouk. -/
def qKrawtchoukR0 (q p : ℝ) : ℝ[X] :=
  C ((q - 1) ^ 2 / q) * ((X + C (1 - p)) ^ 2 + C (p * (q + 2 + q⁻¹)))

lemma qKrawtchoukR0_def (q p : ℝ) :
    qKrawtchoukR0 q p =
      C ((q - 1) ^ 2 / q) * ((X + C (1 - p)) ^ 2 + C (p * (q + 2 + q⁻¹))) := by rfl

/-- Polynomial `R₁(H) = ((q - 1)^2 / q)(H + 1 - p)` for `q`-Krawtchouk. -/
def qKrawtchoukR1 (q p : ℝ) : ℝ[X] :=
  C ((q - 1) ^ 2 / q) * (X + C (1 - p))

lemma qKrawtchoukR1_def (q p : ℝ) :
    qKrawtchoukR1 q p = C ((q - 1) ^ 2 / q) * (X + C (1 - p)) := by rfl

/-- Polynomial `R_{-1}(H)` for the `q`-Krawtchouk double-commutator closure. -/
def qKrawtchoukRm1 (q : ℝ) (N : ℕ) (p : ℝ) : ℝ[X] :=
  C ((p + q) * (q - 1) ^ 2 * (q ^ N - 1) / (q ^ 2 * q ^ N)) +
    C (-(q - 1) ^ 2 * (p * q ^ N - 2 * q ^ N + 1) / (q * q ^ N)) * X +
    C ((q - 1) ^ 2 / q) * X ^ 2

lemma qKrawtchoukRm1_def (q : ℝ) (N : ℕ) (p : ℝ) :
    qKrawtchoukRm1 q N p =
      C ((p + q) * (q - 1) ^ 2 * (q ^ N - 1) / (q ^ 2 * q ^ N)) +
        C (-(q - 1) ^ 2 * (p * q ^ N - 2 * q ^ N + 1) / (q * q ^ N)) * X +
        C ((q - 1) ^ 2 / q) * X ^ 2 := by rfl

/-- Frequency root `α₊(E(n)) = (q⁻¹ - 1)(q^{-n} + p q^{n + 1})`. -/
def qKrawtchoukAlphaPlus (q p : ℝ) (n : ℕ) : ℝ :=
  (q⁻¹ - 1) * (q ^ (-(n : ℤ)) + p * q ^ (n + 1))

lemma qKrawtchoukAlphaPlus_def (q p : ℝ) (n : ℕ) :
    qKrawtchoukAlphaPlus q p n = (q⁻¹ - 1) * (q ^ (-(n : ℤ)) + p * q ^ (n + 1)) := by rfl

/-- Frequency root `α₋(E(n)) = -(1 - q)(q^{-n} + p q^{n - 1})`. -/
def qKrawtchoukAlphaMinus (q p : ℝ) (n : ℕ) : ℝ :=
  -(1 - q) * (q ^ (-(n : ℤ)) + p * q ^ ((n : ℤ) - 1))

lemma qKrawtchoukAlphaMinus_def (q p : ℝ) (n : ℕ) :
    qKrawtchoukAlphaMinus q p n = -(1 - q) * (q ^ (-(n : ℤ)) + p * q ^ ((n : ℤ) - 1)) := by rfl

/-- Birth-death rate verification for `q`-Krawtchouk (`0 < q < 1`, `0 < p`). -/
theorem qKrawtchouk_isBirthDeathRates {N : ℕ} {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) :
    IsBirthDeathRates N (qKrawtchoukB q N) (qKrawtchoukD q p) := by
  rw [isBirthDeathRates_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx1 _ ↦ ?_, by simp [qKrawtchoukD_def],
    by simp [qKrawtchoukB_def]⟩
  · rw [qKrawtchoukB_def]
    exact sub_pos.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega))
  · rw [qKrawtchoukD_def]
    exact mul_pos hp0 (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega)))

/-- Strict monotonicity of the `q`-Krawtchouk energy spectrum `E(n) = (q^{-n} - 1)(1 + p q^n)`. -/
lemma qKrawtchoukE_strictMono {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) :
    StrictMono (qKrawtchoukE q p) := by
  intro m n hmn
  rw [qKrawtchoukE_def, qKrawtchoukE_def]
  have hdiff :
      (q ^ (-(n : ℤ)) - 1) * (1 + p * q ^ n) - (q ^ (-(m : ℤ)) - 1) * (1 + p * q ^ m) =
        (q ^ m - q ^ n) * (q ^ (-((m : ℤ) + n)) + p) := by
    rw [q_zpow_neg_nat q m, q_zpow_neg_nat q n, show q ^ (-((m : ℤ) + n)) = (q ^ m)⁻¹ * (q ^ n)⁻¹ by
      rw [neg_add, zpow_add₀ hq0.ne', q_zpow_neg_nat, q_zpow_neg_nat]]
    field_simp [(pow_pos hq0 m).ne', (pow_pos hq0 n).ne']; ring
  have h1 : 0 < q ^ m - q ^ n := sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ hq0 hq1 hmn)
  have h2 : 0 < q ^ (-((m : ℤ) + n)) + p := add_pos (zpow_pos hq0 _) hp0
  linarith [mul_pos h1 h2]

/-- Normalization `qKrawtchoukP q N p n 0 = 1`. -/
@[simp]
theorem qKrawtchoukP_zero_arg (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) :
    qKrawtchoukP q N p n 0 = 1 := by
  rw [qKrawtchoukP_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hk0)) (by simp), mul_zero]
  · simp

/-- Normalization `P_n(η(0)) = 1` for `q`-Krawtchouk. -/
theorem qKrawtchoukP_eta_zero (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) :
    qKrawtchoukP q N p n (qInvSubOne q 0) = 1 := by
  rw [qInvSubOne_zero, qKrawtchoukP_zero_arg]

private def qKrawtchoukCoeff (q : ℝ) (N : ℕ) (p : ℝ) (n k : ℕ) : ℝ :=
  QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k * QAnalogue.qPochhammer (-p * q ^ n) q k * q ^ k /
    (QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer (q ^ (-(N : ℤ))) q k)

private lemma qKrawtchoukP_eta_eq (q : ℝ) (N : ℕ) (p : ℝ) (n x : ℕ) :
    qKrawtchoukP q N p n (qInvSubOne q x) =
      ∑ k ∈ range (n + 1),
        qKrawtchoukCoeff q N p n k * QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q k := by
  rw [qKrawtchoukP_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; exact qInvPochBasis_eta q k x

private lemma qKrawtchoukCoeff_succ_k {q : ℝ} (hq : q ≠ 0) (N : ℕ) (p : ℝ) (n k : ℕ) :
    qKrawtchoukCoeff q N p n (k + 1) =
      qKrawtchoukCoeff q N p n k *
        ((1 - q ^ (-(n : ℤ)) * q ^ k) * (1 + p * q ^ (n + k)) * q /
          ((1 - q ^ (k + 1)) * (1 - q ^ (((k + 1 : ℕ) : ℤ) - 1 - N)))) := by
  have hpN : q ^ (-(N : ℤ)) * q ^ k = q ^ (((k + 1 : ℕ) : ℤ) - 1 - N) := by
    rw [← zpow_natCast, ← zpow_add₀ hq]; congr 1; omega
  rw [qKrawtchoukCoeff, qKrawtchoukCoeff, QAnalogue.qPochhammer_succ_right _ q k,
    QAnalogue.qPochhammer_succ_right (-p * q ^ n) q k, QAnalogue.qPochhammer_succ_right q q k,
    QAnalogue.qPochhammer_succ_right (q ^ (-(N : ℤ))) q k, hpN,
    show 1 - (-p * q ^ n) * q ^ k = 1 + p * q ^ (n + k) by rw [pow_add]; ring,
    show 1 - q * q ^ k = 1 - q ^ (k + 1) by rw [pow_succ'], pow_succ, div_mul_div_comm]
  congr 1 <;> ring

private noncomputable def qKrawtchoukDiffOp (q : ℝ) (N : ℕ) (p : ℝ) :
    (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun f x :=
    qKrawtchoukB q N x * (f x - f (x + 1)) + qKrawtchoukD q p x * (f x - f (x - 1))
  map_add' f g := by ext x; simp only [Pi.add_apply]; ring
  map_smul' r f := by ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma qKrawtchoukDiffOp_basis_step {q : ℝ} (hq0 : 0 < q) (N : ℕ) (p : ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    qKrawtchoukDiffOp q N p (fun x : ℕ ↦ QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q k) =
      ((q ^ (-(k : ℤ)) - 1) * (1 + p * q ^ k)) •
          (fun x : ℕ ↦ QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q k) +
        (-(1 - q ^ k) * (1 - q ^ ((k : ℤ) - 1 - N)) * q ^ (-(k : ℤ))) •
          (fun x : ℕ ↦ QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q (k - 1)) := by
  ext x
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel, qKrawtchoukDiffOp, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hq_ne : q ≠ 0 := hq0.ne'
  rw [qInvPochBasis_diff_succ hq_ne r x, qKrawtchoukD_def, mul_assoc p,
    qInvPochBasis_diff_pred hq_ne r x, QAnalogue.qPochhammer_succ_right, qKrawtchoukB_def]
  have hx1 : q ^ (-(x : ℤ) - 1) = (q ^ x)⁻¹ * q⁻¹ := by
    rw [show (-(x : ℤ) - 1) = -(x : ℤ) + (-1 : ℤ) by omega, zpow_add₀ hq_ne, q_zpow_neg_nat,
      _root_.zpow_neg_one]
  have hkN : q ^ (((r + 1 : ℕ) : ℤ) - 1 - N) = q ^ r * (q ^ N)⁻¹ := by
    rw [show (((r + 1 : ℕ) : ℤ) - 1 - N) = (r : ℤ) - N by omega, q_zpow_sub_nat hq_ne]
  rw [q_zpow_sub_nat hq_ne x N, q_zpow_neg_nat q x, hx1, hkN, q_zpow_neg_succ q r, pow_succ]
  field_simp [hq_ne, pow_ne_zero x hq_ne, pow_ne_zero N hq_ne, pow_ne_zero r hq_ne]; ring

/-- Difference equation for `q`-Krawtchouk polynomials on `{0, …, N}`. -/
theorem qKrawtchouk_diff {N : ℕ} {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n x : ℕ} (hn : n ≤ N) :
    qKrawtchoukB q N x *
        (qKrawtchoukP q N p n (qInvSubOne q x) -
          qKrawtchoukP q N p n (qInvSubOne q (x + 1))) +
      qKrawtchoukD q p x *
        (qKrawtchoukP q N p n (qInvSubOne q x) -
          qKrawtchoukP q N p n (qInvSubOne q (x - 1))) =
      qKrawtchoukE q p n * qKrawtchoukP q N p n (qInvSubOne q x) := by
  let φ : ℕ → ℕ → ℝ := fun k y ↦ QAnalogue.qPochhammer (q ^ (-(y : ℤ))) q k
  let eig : ℕ → ℝ := fun k ↦ (q ^ (-(k : ℤ)) - 1) * (1 + p * q ^ k)
  let sub : ℕ → ℝ := fun k ↦ -(1 - q ^ k) * (1 - q ^ ((k : ℤ) - 1 - N)) * q ^ (-(k : ℤ))
  let c : ℕ → ℝ := qKrawtchoukCoeff q N p n
  have h0 : qKrawtchoukDiffOp q N p (φ 0) = eig 0 • φ 0 := by
    ext y; simp [qKrawtchoukDiffOp, φ, eig]
  have hstep : ∀ k, 1 ≤ k → k ≤ n →
      qKrawtchoukDiffOp q N p (φ k) = eig k • φ k + sub k • φ (k - 1) :=
    fun k hk _ ↦ qKrawtchoukDiffOp_basis_step hq0 N p hk
  have hrec : ∀ k, k < n → c k * eig k + c (k + 1) * sub (k + 1) = c k * eig n := by
    intro k hkn
    have hq_ne : q ≠ 0 := hq0.ne'
    have hf_q : 1 - q ^ (k + 1) ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq1 (by omega)).ne'
    have hf_N : 1 - q ^ (((k + 1 : ℕ) : ℤ) - 1 - N) ≠ 0 :=
      sub_ne_zero.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega)).ne
    have hD_ne : (1 - q ^ (k + 1)) * (1 - q ^ (((k + 1 : ℕ) : ℤ) - 1 - N)) ≠ 0 :=
      mul_ne_zero hf_q hf_N
    have hcs : c (k + 1) * sub (k + 1) =
        c k * (-((1 - q ^ (-(n : ℤ)) * q ^ k) * (1 + p * q ^ (n + k)) * q ^ (-(k : ℤ)))) := by
      dsimp only [c, sub]
      rw [qKrawtchoukCoeff_succ_k hq_ne N p n k, mul_assoc]
      congr 1
      rw [q_zpow_neg_succ q k, q_zpow_neg_nat q k]
      field_simp [hq_ne, hD_ne]
    rw [hcs]
    dsimp only [eig]
    rw [q_zpow_neg_nat q k, q_zpow_neg_nat q n, pow_add]
    field_simp [(pow_pos hq0 k).ne', (pow_pos hq0 n).ne']; ring
  have heval := congr_fun (Hypergeometric.map_sum_eq_smul_of_bidiagonal
    (qKrawtchoukDiffOp q N p) φ eig sub c n h0 hstep hrec) x
  have hsum_fn : ∀ y, (∑ k ∈ range (n + 1), c k • φ k) y =
      qKrawtchoukP q N p n (qInvSubOne q y) := fun y ↦ by
    rw [qKrawtchoukP_eta_eq, Finset.sum_apply]; rfl
  simpa only [qKrawtchoukDiffOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
    smul_eq_mul, hsum_fn, eig, qKrawtchoukE_def] using heval

private lemma qPochhammer_neg_p_succ_n (q p : ℝ) (n k : ℕ) :
    (1 + p * q ^ n) * QAnalogue.qPochhammer (-p * q ^ (n + 1)) q k =
      QAnalogue.qPochhammer (-p * q ^ n) q k * (1 + p * q ^ (n + k)) := by
  have h1 := QAnalogue.qPochhammer_succ_left (-p * q ^ n) q k
  have h2 := QAnalogue.qPochhammer_succ_right (-p * q ^ n) q k
  rw [show (-p * q ^ n) * q = -p * q ^ (n + 1) by rw [pow_succ]; ring,
    show 1 - -p * q ^ n = 1 + p * q ^ n by ring] at h1
  rw [show 1 - -p * q ^ n * q ^ k = 1 + p * q ^ (n + k) by rw [pow_add]; ring] at h2
  exact h1.symm.trans h2

private lemma qKrawtchouk_threeTerm_interior_alg (q p u M K : ℝ)
    (hq : q ≠ 0) (hu : u ≠ 0) (hM : M ≠ 0) (hK : K ≠ 0)
    (hfnr : 1 - u⁻¹ * K ≠ 0) (hfn0 : 1 - u⁻¹ ≠ 0)
    (hp1 : 1 + p * u ≠ 0) (hpK : 1 + p * u * K ≠ 0)
    (hd1 : 1 + p * (u ^ 2 * q⁻¹) ≠ 0) (hd2 : 1 + p * u ^ 2 ≠ 0)
    (hd3 : 1 + p * (u ^ 2 * q) ≠ 0) :
    (q⁻¹ * K⁻¹ - 1) -
        ((1 - K * q) * (1 - M⁻¹ * K) / ((1 - u⁻¹ * K) * (1 + p * u * K) * q)) * K⁻¹ =
      -(u * M⁻¹ - 1) * (1 + p * u) / ((1 + p * u ^ 2) * (1 + p * (u ^ 2 * q))) *
          ((1 - u⁻¹ * q⁻¹) * (1 + p * u * K * q) / ((1 - u⁻¹ * K) * (1 + p * u)) - 1) +
        -p * (u ^ 2 * M⁻¹ * q⁻¹) * (1 - u) * (1 + p * (u * M)) /
          ((1 + p * (u ^ 2 * q⁻¹)) * (1 + p * u ^ 2)) *
          ((1 - u⁻¹ * K * q) * (1 + p * (u * q⁻¹)) / ((1 - u⁻¹) * (1 + p * u * K)) - 1) := by
  have hUK : u - K ≠ 0 := fun h ↦ hfnr (by
    rw [show 1 - u⁻¹ * K = (u - K) / u by field_simp [hu], h, zero_div])
  have hU1 : u - 1 ≠ 0 := fun h ↦ hfn0 (by
    rw [show 1 - u⁻¹ = (u - 1) / u by field_simp [hu], h, zero_div])
  rw [show 1 - u⁻¹ * K = (u - K) / u by field_simp [hu],
    show 1 - u⁻¹ = (u - 1) / u by field_simp [hu]]
  have hpK' : 1 + K * u * p ≠ 0 := fun h ↦ hpK (by linear_combination h)
  have hp1' : 1 + u * p ≠ 0 := fun h ↦ hp1 (by linear_combination h)
  have hd1' : q + u ^ 2 * p ≠ 0 := fun h ↦ hd1 (by
    rw [show 1 + p * (u ^ 2 * q⁻¹) = (q + u ^ 2 * p) / q by field_simp [hq], h, zero_div])
  have hd2' : 1 + u ^ 2 * p ≠ 0 := fun h ↦ hd2 (by linear_combination h)
  have hd3' : 1 + q * u ^ 2 * p ≠ 0 := fun h ↦ hd3 (by linear_combination h)
  field_simp [hq, hu, hM, hK, hUK, hU1, hp1', hpK', hd1', hd2', hd3']; ring

private lemma qKrawtchouk_threeTerm_interior {N n r : ℕ} {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hn : n ≤ N) (hrn : r + 1 ≤ n) :
    qKrawtchoukCoeff q N p n (r + 1) * (q ^ (-((r + 1 : ℕ) : ℤ)) - 1) -
        qKrawtchoukCoeff q N p n r * q ^ (-(r : ℤ)) =
      qKrawtchoukA q N p n *
          (qKrawtchoukCoeff q N p (n + 1) (r + 1) - qKrawtchoukCoeff q N p n (r + 1)) +
        qKrawtchoukC q N p n *
          (qKrawtchoukCoeff q N p (n - 1) (r + 1) - qKrawtchoukCoeff q N p n (r + 1)) := by
  have hq_ne : q ≠ 0 := hq0.ne'
  have hn1 : 1 ≤ n := by omega
  have hf_q : 1 - q ^ (r + 1) ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq1 (by omega)).ne'
  have hf_N : 1 - q ^ (-(N : ℤ)) * q ^ r ≠ 0 := by
    rw [← zpow_natCast, ← zpow_add₀ hq_ne]
    exact sub_ne_zero.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega)).ne
  have hf_nr : 1 - q ^ (-(n : ℤ) + (r : ℤ)) ≠ 0 :=
    sub_ne_zero.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega)).ne
  have hf_n0 : 1 - q ^ (-(n : ℤ)) ≠ 0 :=
    sub_ne_zero.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega)).ne
  have hnr_ne : 1 - q ^ (-(n : ℤ)) * q ^ r ≠ 0 := by rwa [← zpow_natCast, ← zpow_add₀ hq_ne]
  have hpu_ne : 1 + p * q ^ n ≠ 0 := (add_pos one_pos (mul_pos hp0 (pow_pos hq0 n))).ne'
  have hpuK_ne : 1 + p * q ^ (n + r) ≠ 0 :=
    (add_pos one_pos (mul_pos hp0 (pow_pos hq0 (n + r)))).ne'
  have hpuK_ne' : 1 + p * q ^ n * q ^ r ≠ 0 := by rwa [mul_assoc, ← pow_add]
  have hp_curr : 1 + p * q ^ (n - 1 + (r + 1)) = 1 + p * q ^ (n + r) := by
    rw [show n - 1 + (r + 1) = n + r by omega]
  have hc_inv :
      qKrawtchoukCoeff q N p n r =
        qKrawtchoukCoeff q N p n (r + 1) *
          ((1 - q ^ (r + 1)) * (1 - q ^ (-(N : ℤ)) * q ^ r) /
            ((1 - q ^ (-(n : ℤ)) * q ^ r) * (1 + p * q ^ n * q ^ r) * q)) := by
    have hc_curr := qKrawtchoukCoeff_succ_k hq_ne N p n r
    rw [show (((r + 1 : ℕ) : ℤ) - 1 - N) = -(N : ℤ) + (r : ℤ) by omega,
      zpow_add₀ hq_ne (-(N : ℤ)) (r : ℤ), zpow_natCast q r, pow_add, ← mul_assoc p] at hc_curr
    rw [hc_curr, mul_assoc, div_mul_div_cancel₀ (mul_ne_zero hf_q hf_N),
      div_self (mul_ne_zero (mul_ne_zero hnr_ne hpuK_ne') hq_ne), mul_one]
  have hq_succ : QAnalogue.qPochhammer (q ^ (-((n + 1 : ℕ) : ℤ))) q (r + 1) =
      QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q (r + 1) *
        ((1 - q ^ (-((n + 1 : ℕ) : ℤ))) / (1 - q ^ (-(n : ℤ) + (r : ℤ)))) := by
    have hs := qPochhammer_zpow_neg_succ_div hq_ne n (r + 1)
    rw [show (-(n : ℤ) + ((r + 1 : ℕ) : ℤ) - 1) = -(n : ℤ) + (r : ℤ) by omega] at hs
    rw [← mul_div_assoc]
    exact eq_div_of_mul_eq hf_nr (hs.trans (mul_comm _ _))
  have hp_succ : QAnalogue.qPochhammer (-p * q ^ (n + 1)) q (r + 1) =
      QAnalogue.qPochhammer (-p * q ^ n) q (r + 1) *
        ((1 + p * q ^ (n + (r + 1))) / (1 + p * q ^ n)) := by
    rw [← mul_div_assoc]
    exact eq_div_of_mul_eq hpu_ne ((mul_comm _ _).trans (qPochhammer_neg_p_succ_n q p n (r + 1)))
  have hc_succ :
      qKrawtchoukCoeff q N p (n + 1) (r + 1) =
        qKrawtchoukCoeff q N p n (r + 1) *
          ((1 - q ^ (-((n + 1 : ℕ) : ℤ))) * (1 + p * q ^ (n + (r + 1))) /
            ((1 - q ^ (-(n : ℤ) + (r : ℤ))) * (1 + p * q ^ n))) := by
    rw [qKrawtchoukCoeff, qKrawtchoukCoeff, hq_succ, hp_succ]
    field_simp [hf_nr, hpu_ne]
  have hq_pred : QAnalogue.qPochhammer (q ^ (-((n - 1 : ℕ) : ℤ))) q (r + 1) =
      QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q (r + 1) *
        ((1 - q ^ (-(n : ℤ) + ((r + 1 : ℕ) : ℤ))) / (1 - q ^ (-(n : ℤ)))) := by
    rw [← mul_div_assoc]
    exact eq_div_of_mul_eq hf_n0 (qPochhammer_zpow_neg_pred hq_ne (k := r + 1) hn1)
  have hp_pred : QAnalogue.qPochhammer (-p * q ^ (n - 1)) q (r + 1) =
      QAnalogue.qPochhammer (-p * q ^ n) q (r + 1) *
        ((1 + p * q ^ (n - 1)) / (1 + p * q ^ (n + r))) := by
    have hpr := qPochhammer_neg_p_succ_n q p (n - 1) (r + 1)
    rw [Nat.sub_add_cancel hn1, hp_curr] at hpr
    rw [← mul_div_assoc]
    exact eq_div_of_mul_eq hpuK_ne (hpr.symm.trans (mul_comm _ _))
  have hc_pred :
      qKrawtchoukCoeff q N p (n - 1) (r + 1) =
        qKrawtchoukCoeff q N p n (r + 1) *
          ((1 - q ^ (-(n : ℤ) + ((r + 1 : ℕ) : ℤ))) * (1 + p * q ^ (n - 1)) /
            ((1 - q ^ (-(n : ℤ))) * (1 + p * q ^ (n + r)))) := by
    rw [qKrawtchoukCoeff, qKrawtchoukCoeff, hq_pred, hp_pred]
    field_simp [hf_n0, hpuK_ne]
  have h6 : q ^ (-(n : ℤ) + (r : ℤ)) = (q ^ n)⁻¹ * q ^ r := by
    rw [zpow_add₀ hq_ne, q_zpow_neg_nat, zpow_natCast]
  have h7 : q ^ (-(n : ℤ) + ((r + 1 : ℕ) : ℤ)) = (q ^ n)⁻¹ * q ^ r * q := by
    rw [zpow_add₀ hq_ne, q_zpow_neg_nat, zpow_natCast, pow_succ]; ring
  have hd1 : 1 + p * ((q ^ n) ^ 2 * q⁻¹) ≠ 0 :=
    (add_pos one_pos (mul_pos hp0 (mul_pos (pow_pos (pow_pos hq0 n) 2) (inv_pos.mpr hq0)))).ne'
  have hd2 : 1 + p * (q ^ n) ^ 2 ≠ 0 :=
    (add_pos one_pos (mul_pos hp0 (pow_pos (pow_pos hq0 n) 2))).ne'
  have hd3 : 1 + p * ((q ^ n) ^ 2 * q) ≠ 0 :=
    (add_pos one_pos (mul_pos hp0 (mul_pos (pow_pos (pow_pos hq0 n) 2) hq0))).ne'
  have h2n : q ^ (2 * n) = (q ^ n) ^ 2 := by rw [mul_comm, pow_mul]
  have h2n1 : q ^ (2 * n + 1) = (q ^ n) ^ 2 * q := by rw [pow_succ, h2n]
  have h2n_m1 : q ^ (2 * (n : ℤ) - 1) = (q ^ n) ^ 2 * q⁻¹ := by
    rw [show 2 * (n : ℤ) - 1 = (2 * n : ℕ) + (-1 : ℤ) by omega, zpow_add₀ hq_ne,
      zpow_natCast, _root_.zpow_neg_one, h2n]
  have h2nN1 : q ^ (2 * (n : ℤ) - N - 1) = (q ^ n) ^ 2 * (q ^ N)⁻¹ * q⁻¹ := by
    rw [show 2 * (n : ℤ) - N - 1 = (2 * n : ℕ) + -(N : ℤ) + (-1 : ℤ) by omega,
      zpow_add₀ hq_ne, zpow_add₀ hq_ne, zpow_natCast, q_zpow_neg_nat, _root_.zpow_neg_one, h2n]
  have hn_m1 : q ^ (n - 1) = q ^ n * q⁻¹ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    rw [Nat.add_sub_cancel, pow_succ]; field_simp [hq_ne]
  have halg := qKrawtchouk_threeTerm_interior_alg q p (q ^ n) (q ^ N) (q ^ r) hq_ne
    (pow_pos hq0 n).ne' (pow_pos hq0 N).ne' (pow_pos hq0 r).ne'
    (by rwa [← h6]) (by rwa [← q_zpow_neg_nat q n]) hpu_ne hpuK_ne' hd1 hd2 hd3
  rw [hc_inv, hc_succ, hc_pred, qKrawtchoukA_def, qKrawtchoukC_def,
    q_zpow_neg_succ q r, q_zpow_neg_nat q r, q_zpow_neg_nat q N, q_zpow_neg_nat q n,
    q_zpow_neg_succ q n, h6, h7, q_zpow_sub_nat hq_ne, h2n, h2n1, h2n_m1, h2nN1, hn_m1,
    pow_add q n r, pow_add q n (r + 1), pow_succ q r, pow_add q n N]
  set C0 := qKrawtchoukCoeff q N p n (r + 1)
  linear_combination C0 * halg

/-- Three-term recurrence for `q`-Krawtchouk polynomials on `{0, …, N}`. -/
theorem qKrawtchouk_threeTerm {N : ℕ} {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) {n x : ℕ} (hn : n ≤ N) (hx : x ≤ N) :
    qInvSubOne q x * qKrawtchoukP q N p n (qInvSubOne q x) =
      qKrawtchoukA q N p n *
          (qKrawtchoukP q N p (n + 1) (qInvSubOne q x) -
            qKrawtchoukP q N p n (qInvSubOne q x)) +
        qKrawtchoukC q N p n *
          (qKrawtchoukP q N p (n - 1) (qInvSubOne q x) -
            qKrawtchoukP q N p n (qInvSubOne q x)) := by
  have hq_ne : q ≠ 0 := hq0.ne'
  refine qInvPoch_threeTerm_of_coeff hq_ne hn hx (qKrawtchoukP q N p)
    (qKrawtchoukA q N p) (qKrawtchoukC q N p) (qKrawtchoukCoeff q N p)
    (fun m ↦ by rw [qKrawtchoukP_def]; rfl)
    (fun m ↦ by simp [qKrawtchoukCoeff])
    (fun m k hmk ↦ by
      rw [qKrawtchoukCoeff, qPochhammer_zpow_neg_eq_zero hq_ne hmk, zero_mul, zero_mul, zero_div])
    (by simp [qKrawtchoukA_def])
    (fun hn_lt ↦ ?_)
    (fun r hrn ↦ qKrawtchouk_threeTerm_interior hq0 hq1 hp0 hn hrn)
  have hpu_ne : 1 + p * q ^ n ≠ 0 := (add_pos one_pos (mul_pos hp0 (pow_pos hq0 n))).ne'
  have hp2n_ne : 1 + p * q ^ (2 * n) ≠ 0 :=
    (add_pos one_pos (mul_pos hp0 (pow_pos hq0 (2 * n)))).ne'
  have hp2n1_ne : 1 + p * q ^ (2 * n + 1) ≠ 0 :=
    (add_pos one_pos (mul_pos hp0 (pow_pos hq0 (2 * n + 1)))).ne'
  set D := (1 - q ^ (n + 1)) * (1 - (q ^ N)⁻¹ * q ^ n)
  have hD_ne : D ≠ 0 := by
    refine mul_ne_zero (sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq1 (by omega)).ne') ?_
    rw [← q_zpow_neg_nat, ← zpow_natCast, ← zpow_add₀ hq_ne]
    exact sub_ne_zero.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega)).ne
  have hp_top : QAnalogue.qPochhammer (-p * q ^ (n + 1)) q (n + 1) =
      QAnalogue.qPochhammer (-p * q ^ n) q n *
        ((1 + p * q ^ (2 * n)) * (1 + p * q ^ (2 * n + 1)) / (1 + p * q ^ n)) := by
    have h1 := QAnalogue.qPochhammer_succ_left (-p * q ^ n) q n
    have h2 := QAnalogue.qPochhammer_succ_right (-p * q ^ n) q n
    have h3 := QAnalogue.qPochhammer_succ_right (-p * q ^ (n + 1)) q n
    rw [show (-p * q ^ n) * q = -p * q ^ (n + 1) by rw [pow_succ]; ring,
      show 1 - -p * q ^ n = 1 + p * q ^ n by ring] at h1
    rw [show 1 - -p * q ^ n * q ^ n = 1 + p * q ^ (2 * n) by rw [two_mul, pow_add]; ring] at h2
    rw [show 1 - -p * q ^ (n + 1) * q ^ n = 1 + p * q ^ (2 * n + 1) by
      rw [show 2 * n + 1 = (n + 1) + n by omega, pow_add]; ring] at h3
    rw [← mul_div_assoc]
    refine eq_div_of_mul_eq hpu_ne ?_
    calc QAnalogue.qPochhammer (-p * q ^ (n + 1)) q (n + 1) * (1 + p * q ^ n)
        = ((1 + p * q ^ n) * QAnalogue.qPochhammer (-p * q ^ (n + 1)) q n) *
            (1 + p * q ^ (2 * n + 1)) := by rw [h3]; ring
      _ = QAnalogue.qPochhammer (-p * q ^ n) q (n + 1) * (1 + p * q ^ (2 * n + 1)) := by rw [h1]
      _ = QAnalogue.qPochhammer (-p * q ^ n) q n *
            ((1 + p * q ^ (2 * n)) * (1 + p * q ^ (2 * n + 1))) := by rw [h2]; ring
  have hc_top : qKrawtchoukCoeff q N p (n + 1) (n + 1) =
      qKrawtchoukCoeff q N p n n *
        ((1 - q ^ (-((n + 1 : ℕ) : ℤ))) * q *
          ((1 + p * q ^ (2 * n)) * (1 + p * q ^ (2 * n + 1)) / (1 + p * q ^ n)) / D) := by
    rw [qKrawtchoukCoeff, qKrawtchoukCoeff, QAnalogue.qPochhammer_succ_left,
      show q ^ (-((n + 1 : ℕ) : ℤ)) * q = q ^ (-(n : ℤ)) by
        rw [← zpow_add_one₀ hq_ne]; congr 1; omega,
      hp_top, pow_succ q n, QAnalogue.qPochhammer_succ_right q q n,
      QAnalogue.qPochhammer_succ_right (q ^ (-(N : ℤ))) q n, q_zpow_neg_nat q N,
      show 1 - q * q ^ n = 1 - q ^ (n + 1) by rw [pow_succ'], div_mul_div_comm]
    dsimp only [D]; congr 1 <;> ring
  rw [hc_top, qKrawtchoukA_def, q_zpow_sub_nat hq_ne, q_zpow_neg_nat q n, q_zpow_neg_succ q n]
  set Cnn := qKrawtchoukCoeff q N p n n
  have hq_eq : -(q ^ n)⁻¹ =
      -(q ^ n * (q ^ N)⁻¹ - 1) * (1 + p * q ^ n) /
          ((1 + p * q ^ (2 * n)) * (1 + p * q ^ (2 * n + 1))) *
        ((1 - q⁻¹ * (q ^ n)⁻¹) * q *
          ((1 + p * q ^ (2 * n)) * (1 + p * q ^ (2 * n + 1)) / (1 + p * q ^ n)) / D) := by
    rw [mul_div_assoc', eq_div_iff hD_ne]; dsimp only [D]; rw [pow_succ']
    field_simp [hq_ne, (pow_pos hq0 n).ne', (pow_pos hq0 N).ne', hpu_ne, hp2n_ne, hp2n1_ne]
    ring
  linear_combination Cnn * hq_eq

private lemma qKrawtchouk_hR_diag {q : ℝ} (hq0 : 0 < q) (N : ℕ) {p : ℝ} (hp0 : 0 < p) (n : ℕ) :
    (qKrawtchoukR0 q p).eval (qKrawtchoukE q p n) *
        (-(qKrawtchoukA q N p n + qKrawtchoukC q N p n)) =
      -(qKrawtchoukRm1 q N p).eval (qKrawtchoukE q p n) := by
  rw [qKrawtchoukR0_def, qKrawtchoukA_def, qKrawtchoukC_def, qKrawtchoukRm1_def, qKrawtchoukE_def]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have hq_ne : q ≠ 0 := hq0.ne'
  have hp2n_ne : 1 + p * q ^ (2 * n) ≠ 0 :=
    (add_pos one_pos (mul_pos hp0 (pow_pos hq0 (2 * n)))).ne'
  have hp2n1_ne : 1 + p * q ^ (2 * n + 1) ≠ 0 :=
    (add_pos one_pos (mul_pos hp0 (pow_pos hq0 (2 * n + 1)))).ne'
  have hp2nm1_ne : 1 + p * q ^ (2 * (n : ℤ) - 1) ≠ 0 :=
    (add_pos one_pos (mul_pos hp0 (zpow_pos hq0 _))).ne'
  have h2n : q ^ (2 * n) = (q ^ n) ^ 2 := by rw [mul_comm, pow_mul]
  have h2n1 : q ^ (2 * n + 1) = (q ^ n) ^ 2 * q := by rw [pow_succ, h2n]
  have h2n_m1 : q ^ (2 * (n : ℤ) - 1) = (q ^ n) ^ 2 * q⁻¹ := by
    rw [show 2 * (n : ℤ) - 1 = (2 * n : ℕ) + (-1 : ℤ) by omega, zpow_add₀ hq_ne,
      zpow_natCast, _root_.zpow_neg_one, h2n]
  have h2nN1 : q ^ (2 * (n : ℤ) - N - 1) = (q ^ n) ^ 2 * (q ^ N)⁻¹ * q⁻¹ := by
    rw [show 2 * (n : ℤ) - N - 1 = (2 * n : ℕ) + -(N : ℤ) + (-1 : ℤ) by omega,
      zpow_add₀ hq_ne, zpow_add₀ hq_ne, zpow_natCast, q_zpow_neg_nat, _root_.zpow_neg_one, h2n]
  rw [h2n] at hp2n_ne; rw [h2n1] at hp2n1_ne; rw [h2n_m1] at hp2nm1_ne
  rw [h2n, h2n1, h2n_m1, q_zpow_neg_nat q n, q_zpow_sub_nat hq_ne n N, h2nN1, pow_add q n N]
  field_simp [hq_ne, pow_ne_zero n hq_ne, pow_ne_zero N hq_ne, hp2n_ne, hp2n1_ne, hp2nm1_ne]
  ring

/-- End-to-end Krylov moment theorem and double-commutator closure for the `q`-Krawtchouk system
(`\eqref{qKr}`). -/
theorem qKrawtchouk_moments {N : ℕ} (hN : 1 ≤ N) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) :
    let B := qKrawtchoukB q N
    let D := qKrawtchoukD q p
    let η := qInvSubOne q
    let H := birthDeathHam N B D
    let ηMat := realDiagOp fun x : Fin (N + 1) ↦ η x.val
    ∃ (U : OpMat N) (d : ℕ → ℝ),
      (∀ n, n ≤ N → 0 < d n) ∧
      Uᴴ * U = 1 ∧
      U * Uᴴ = 1 ∧
      H = spectralOp U (fun n ↦ (qKrawtchoukE q p n.val : ℂ)) ∧
      (∀ n, n ≤ N → 0 ≤ qKrawtchoukE q p n) ∧
      liouvillePow H 2 ηMat =
        ηMat * Polynomial.aeval H (qKrawtchoukR0 q p) +
          liouville H ηMat * Polynomial.aeval H (qKrawtchoukR1 q p) +
          Polynomial.aeval H (qKrawtchoukRm1 q N p) ∧
      0 < ∑ x ∈ range (N + 1), (q ^ (-(x : ℤ)) - 1) ^ 2 ∧
      ∀ m : ℕ, 1 ≤ m →
        krylovMoment H ηMat (2 * m) =
          2 * (∑ n ∈ range N, qKrawtchoukA q N p n * qKrawtchoukC q N p (n + 1) *
            qKrawtchoukAlphaPlus q p n ^ (2 * m)) /
            (∑ x ∈ range (N + 1), (q ^ (-(x : ℤ)) - 1) ^ 2) ∧
        krylovMoment H ηMat (2 * m - 1) = 0 := by
  have hBD := qKrawtchouk_isBirthDeathRates (N := N) hq0 hq1 hp0
  have hE_inj : ∀ m n, m ≤ N → n ≤ N → m ≠ n →
      qKrawtchoukE q p m ≠ qKrawtchoukE q p n :=
    fun _ _ _ _ hmn ↦ (qKrawtchoukE_strictMono hq0 hq1 hp0).injective.ne hmn
  have hf0 : ∀ n, n ≤ N → qKrawtchoukP q N p n (qInvSubOne q 0) ≠ 0 := fun n _ ↦ by
    rw [qKrawtchoukP_eta_zero]; exact one_ne_zero
  have hsum : ∀ n, n ≤ N → qKrawtchoukAlphaPlus q p n + qKrawtchoukAlphaMinus q p n =
      (qKrawtchoukR1 q p).eval (qKrawtchoukE q p n) := fun n _ ↦ by
    rw [qKrawtchoukAlphaPlus_def, qKrawtchoukAlphaMinus_def, qKrawtchoukR1_def, qKrawtchoukE_def]
    simp only [eval_mul, eval_C, eval_add, eval_X]
    rw [q_zpow_neg_nat q n, show q ^ ((n : ℤ) - 1) = q ^ n * q⁻¹ by
      rw [sub_eq_add_neg, zpow_add₀ hq0.ne', zpow_natCast, _root_.zpow_neg_one], pow_succ]
    field_simp [hq0.ne', (pow_pos hq0 n).ne']; ring
  have hprod : ∀ n, n ≤ N → qKrawtchoukAlphaPlus q p n * qKrawtchoukAlphaMinus q p n =
      -(qKrawtchoukR0 q p).eval (qKrawtchoukE q p n) := fun n _ ↦ by
    rw [qKrawtchoukAlphaPlus_def, qKrawtchoukAlphaMinus_def, qKrawtchoukR0_def, qKrawtchoukE_def]
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
    rw [q_zpow_neg_nat q n, show q ^ ((n : ℤ) - 1) = q ^ n * q⁻¹ by
      rw [sub_eq_add_neg, zpow_add₀ hq0.ne', zpow_natCast, _root_.zpow_neg_one], pow_succ]
    field_simp [hq0.ne', (pow_pos hq0 n).ne']; ring
  have halp : ∀ n, n < N →
      qKrawtchoukE q p (n + 1) - qKrawtchoukE q p n = qKrawtchoukAlphaPlus q p n := fun n _ ↦ by
    rw [qKrawtchoukE_def, qKrawtchoukE_def, qKrawtchoukAlphaPlus_def, q_zpow_neg_succ,
      q_zpow_neg_nat, pow_succ]
    field_simp [hq0.ne', (pow_pos hq0 n).ne']; ring
  have halm : ∀ n, 1 ≤ n → n ≤ N →
      qKrawtchoukE q p (n - 1) - qKrawtchoukE q p n = qKrawtchoukAlphaMinus q p n :=
    fun n hn1 _ ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
      rw [Nat.add_sub_cancel, qKrawtchoukE_def, qKrawtchoukE_def, qKrawtchoukAlphaMinus_def,
        show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega, zpow_natCast, q_zpow_neg_succ,
        q_zpow_neg_nat, pow_succ]
      field_simp [hq0.ne', (pow_pos hq0 k).ne']; ring
  have hshift : ∀ n, n < N →
      qKrawtchoukAlphaMinus q p (n + 1) = -qKrawtchoukAlphaPlus q p n := fun n _ ↦ by
    rw [qKrawtchoukAlphaMinus_def, qKrawtchoukAlphaPlus_def,
      show (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) by omega, zpow_natCast, q_zpow_neg_succ,
      q_zpow_neg_nat, pow_succ]
    field_simp [hq0.ne', (pow_pos hq0 n).ne']
  have hη_nz : (realDiagOp fun x : Fin (N + 1) ↦ qInvSubOne q x.val) ≠ 0 :=
    realDiagOp_nat_ne_zero_of_ne (x := 1) hN (by
      rw [qInvSubOne_def]
      simp only [Nat.cast_one, Int.reduceNeg, _root_.zpow_neg, zpow_ofNat, pow_one, ne_eq]
      exact (sub_pos.mpr ((one_lt_inv₀ hq0).mpr hq1)).ne')
  have hmain := discrete_system_moments_of_data hBD hη_nz hE_inj hf0
    (fun n x hn _ ↦ qKrawtchouk_diff hq0 hq1 hn)
    (fun n hn x hx ↦ qKrawtchouk_threeTerm hq0 hq1 hp0 hn hx)
    (by simp [qKrawtchoukC_def]) (by simp [qKrawtchoukA_def])
    hsum hprod halp halm hshift (fun n _ ↦ qKrawtchouk_hR_diag hq0 N hp0 n)
  rcases hmain with ⟨U, d, hd_pos, hUl, hUr, hHU, hEnn, htwocom, hnorm_pos, hmom⟩
  refine ⟨U, d, hd_pos, hUl, hUr, hHU, hEnn, htwocom,
    by simpa only [qInvSubOne_def] using hnorm_pos, fun m hm ↦ ?_⟩
  rcases hmom m hm with ⟨heven, hodd⟩
  exact ⟨by simpa only [qInvSubOne_def] using heven, hodd⟩

/-- Closed-form Krylov moments `\eqref{qKr}` and norm squared denominator (`normSq_qInv_sub_one`)
for the `q`-Krawtchouk Hamiltonian. -/
theorem krylovMoment_qKrawtchouk {N : ℕ} (hN : 1 ≤ N) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) :
    let H := birthDeathHam N (qKrawtchoukB q N) (qKrawtchoukD q p)
    let ηMat := realDiagOp fun x : Fin (N + 1) ↦ qInvSubOne q x.val
    ηMat ≠ 0 ∧
      ‖ηMat‖ ^ 2 =
        (N : ℝ) + q ^ (-2 * (N : ℤ)) * (1 - q ^ N) * (1 - q ^ N * (1 + 2 * q)) /
          (1 - q ^ 2) ∧
      ∀ m : ℕ, 1 ≤ m →
        krylovMoment H ηMat (2 * m) =
          2 * p * (q⁻¹ - 1) ^ (2 * m) *
            (∑ n ∈ range N, q ^ (2 * (n : ℤ) - N + 1) *
              ((q ^ ((n : ℤ) - N) - 1) * (1 + p * q ^ n) /
                ((1 + p * q ^ (2 * n)) * (1 + p * q ^ (2 * n + 1)))) *
              ((1 - q ^ (n + 1)) * (1 + p * q ^ (n + 1 + N)) /
                ((1 + p * q ^ (2 * n + 1)) * (1 + p * q ^ (2 * n + 2)))) *
              (q ^ (-(n : ℤ)) + p * q ^ (n + 1)) ^ (2 * m)) /
            (∑ x ∈ range (N + 1), (q ^ (-(x : ℤ)) - 1) ^ 2) ∧
        krylovMoment H ηMat (2 * m - 1) = 0 ∧
        0 < krylovMoment H ηMat (2 * m) := by
  intro H ηMat
  obtain ⟨_, _, _, _, _, _, _, _, hnorm_pos, hmom⟩ := qKrawtchouk_moments hN hq0 hq1 hp0
  obtain ⟨hη0, hnorm_closed⟩ := qInv_etaMat_facts hq0 hq1 N hN
  refine ⟨hη0, hnorm_closed, fun m hm ↦ ?_⟩
  obtain ⟨heven0, hodd⟩ := hmom m hm
  have heven :
      krylovMoment H ηMat (2 * m) =
        2 * p * (q⁻¹ - 1) ^ (2 * m) *
          (∑ n ∈ range N, q ^ (2 * (n : ℤ) - N + 1) *
            ((q ^ ((n : ℤ) - N) - 1) * (1 + p * q ^ n) /
              ((1 + p * q ^ (2 * n)) * (1 + p * q ^ (2 * n + 1)))) *
            ((1 - q ^ (n + 1)) * (1 + p * q ^ (n + 1 + N)) /
              ((1 + p * q ^ (2 * n + 1)) * (1 + p * q ^ (2 * n + 2)))) *
            (q ^ (-(n : ℤ)) + p * q ^ (n + 1)) ^ (2 * m)) /
          (∑ x ∈ range (N + 1), (q ^ (-(x : ℤ)) - 1) ^ 2) := by
    rw [heven0]
    have hsum_eq :
        ∑ n ∈ range N, qKrawtchoukA q N p n * qKrawtchoukC q N p (n + 1) *
          qKrawtchoukAlphaPlus q p n ^ (2 * m) =
        p * (q⁻¹ - 1) ^ (2 * m) *
          ∑ n ∈ range N, q ^ (2 * (n : ℤ) - N + 1) *
            ((q ^ ((n : ℤ) - N) - 1) * (1 + p * q ^ n) /
              ((1 + p * q ^ (2 * n)) * (1 + p * q ^ (2 * n + 1)))) *
            ((1 - q ^ (n + 1)) * (1 + p * q ^ (n + 1 + N)) /
              ((1 + p * q ^ (2 * n + 1)) * (1 + p * q ^ (2 * n + 2)))) *
            (q ^ (-(n : ℤ)) + p * q ^ (n + 1)) ^ (2 * m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [qKrawtchoukA_def, qKrawtchoukC_def, qKrawtchoukAlphaPlus_def, mul_pow,
        show 2 * ((n + 1 : ℕ) : ℤ) - N - 1 = 2 * (n : ℤ) - N + 1 by omega,
        show q ^ (2 * ((n + 1 : ℕ) : ℤ) - 1) = q ^ (2 * n + 1) by
          rw [show 2 * ((n + 1 : ℕ) : ℤ) - 1 = ((2 * n + 1 : ℕ) : ℤ) by omega, zpow_natCast],
        show 2 * (n + 1) = 2 * n + 2 by omega]
      ring
    rw [hsum_eq]; ring
  have hpos : 0 < krylovMoment H ηMat (2 * m) := by
    rw [heven]
    refine div_pos (mul_pos (mul_pos (mul_pos two_pos hp0)
      (pow_pos (sub_pos.mpr ((one_lt_inv₀ hq0).mpr hq1)) (2 * m)))
      (Finset.sum_pos (fun n hn ↦ ?_) ⟨0, Finset.mem_range.mpr hN⟩)) hnorm_pos
    have hnN : n < N := Finset.mem_range.mp hn
    have hqpow : ∀ k : ℕ, 0 < 1 + p * q ^ k := fun k ↦ add_pos one_pos (mul_pos hp0 (pow_pos hq0 k))
    exact mul_pos (mul_pos (mul_pos (zpow_pos hq0 _) (div_pos
      (mul_pos (sub_pos.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega))) (hqpow n))
      (mul_pos (hqpow (2 * n)) (hqpow (2 * n + 1)))))
      (div_pos (mul_pos (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))) (hqpow (n + 1 + N)))
        (mul_pos (hqpow (2 * n + 1)) (hqpow (2 * n + 2)))))
      (pow_pos (add_pos (zpow_pos hq0 _) (mul_pos hp0 (pow_pos hq0 (n + 1)))) (2 * m))
  exact ⟨heven, hodd, hpos⟩

/-- Closed-form denominator form of `\eqref{qKr}` using `normSq_qInv_sub_one`. -/
theorem krylovMoment_qKrawtchouk_closedDenom {N : ℕ} (hN : 1 ≤ N) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) {m : ℕ} (hm : 1 ≤ m) :
    let H := birthDeathHam N (qKrawtchoukB q N) (qKrawtchoukD q p)
    let ηMat := realDiagOp fun x : Fin (N + 1) ↦ qInvSubOne q x.val
    krylovMoment H ηMat (2 * m) =
      2 * p * (q⁻¹ - 1) ^ (2 * m) *
        (∑ n ∈ range N, q ^ (2 * (n : ℤ) - N + 1) *
          ((q ^ ((n : ℤ) - N) - 1) * (1 + p * q ^ n) /
            ((1 + p * q ^ (2 * n)) * (1 + p * q ^ (2 * n + 1)))) *
          ((1 - q ^ (n + 1)) * (1 + p * q ^ (n + 1 + N)) /
            ((1 + p * q ^ (2 * n + 1)) * (1 + p * q ^ (2 * n + 2)))) *
          (q ^ (-(n : ℤ)) + p * q ^ (n + 1)) ^ (2 * m)) /
        ((N : ℝ) + q ^ (-2 * (N : ℤ)) * (1 - q ^ N) * (1 - q ^ N * (1 + 2 * q)) /
          (1 - q ^ 2)) := by
  intro H ηMat
  have h := ((krylovMoment_qKrawtchouk hN hq0 hq1 hp0).2.2 m hm).1
  rw [h, normSq_qInv_sub_one hq0 hq1 N]

end QKrawtchouk

end

end Papers.arxiv_2403_06391
