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
# Section 5.5: `q`-Hahn and `q`-Racah Krylov Moments

Formalizes Section 5.5 (`\label{sec:qHnqRa}`, `main.tex:1168-1252`) of Ryu Sasaki, *Towards
verifications of Krylov complexity* (`arXiv:2403.06391v2`), under standard Lean axioms:

1. `q`-Hahn (`1 ≤ N`, `0 < q, a, b < 1`, `a * b ≠ q`): rates, polynomials, difference equation
   via `Hypergeometric.map_sum_eq_smul_of_bidiagonal`, three-term recurrence via duality with
   `dualQHahn_diff`, double-commutator closure, and exact even Krylov moments (`\eqref{qHn}`).
2. `q`-Racah (`1 ≤ N`, `0 < q, d < 1`, `0 < a < q^N d`, `q d < b < 1`, `a b ≠ d q^(N+1)`): rates,
   polynomials, unified eigenlemma `qRacahGen_eigen` for difference equation and self-dual
   three-term recurrence (`d ↔ td`), closure, and exact even Krylov moments (`\eqref{qRa}`).

## Main declarations

- `qHahnB`, `qHahnD`, `qHahnEta`, `qHahnE`, `qHahnA`, `qHahnC`, `qHahnP`, `qHahnR0`, `qHahnR1`,
  `qHahnRm1`, `qHahn_system_moments`, `krylovMoment_qHahn`: `q`-Hahn system data, spectral/closure
  theorem, and `\eqref{qHn}`.
- `qRacahTd`, `qRacahB`, `qRacahD`, `qRacahEta`, `qRacahE`, `qRacahA`, `qRacahC`, `qRacahP`,
  `qRacahR0`, `qRacahR1`, `qRacahRm1`, `qRacah_system_moments`, `krylovMoment_qRacah`: `q`-Racah
  system data, spectral/closure theorem, and `\eqref{qRa}`.

## Source correspondence

- `main.tex` `\label{sec:qHnqRa}` (`main.tex:1168-1252`), equations `\eqref{qHn}` and
  `\eqref{qRa}` (`arXiv:2403.06391v2`).

## Formalization Notes

None.
-/

noncomputable section

open Complex Finset Matrix Polynomial
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2403_06391

public section

section QPowerHelpers

private lemma one_lt_zpow_of_neg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℤ} (hz : z < 0) :
    1 < q ^ z := by
  rw [show z = -((-z).toNat : ℤ) by omega, _root_.zpow_neg, zpow_natCast]
  exact (one_lt_inv₀ (pow_pos hq0 _)).mpr (pow_lt_one₀ hq0.le hq1 (by omega))

private lemma zpow_le_one_of_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℤ} (hz : 0 ≤ z) :
    q ^ z ≤ 1 := by
  rw [show z = (z.toNat : ℤ) by omega, zpow_natCast]; exact pow_le_one₀ hq0.le hq1.le

private lemma one_sub_mul_pow_pos {c q : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) : 0 < 1 - c * q ^ k :=
  sub_pos.mpr (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (pow_le_one₀ hq0.le hq1.le) hc0.le) (by linarith))

private lemma one_sub_mul_zpow_pos {c q : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hq0 : 0 < q) (hq1 : q < 1) {z : ℤ} (hz : 0 ≤ z) : 0 < 1 - c * q ^ z :=
  sub_pos.mpr (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (zpow_le_one_of_nonneg hq0 hq1 hz) hc0.le) (by linarith))

private lemma one_sub_mul_pow_pos_of_lt_inv {c q : ℝ} (hc0 : 0 < c) (hc_lt : c < q⁻¹)
    (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} (hk : 1 ≤ k) : 0 < 1 - c * q ^ k := by
  have hqk : q ^ k ≤ q := by simpa only [pow_one] using pow_le_pow_of_le_one hq0.le hq1.le hk
  have hcq : c * q < 1 := (mul_lt_mul_of_pos_right hc_lt hq0).trans_eq (inv_mul_cancel₀ hq0.ne')
  exact sub_pos.mpr (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hqk hc0.le) hcq)

private lemma one_sub_mul_zpow_pos_of_lt_inv {c q : ℝ} (hc0 : 0 < c) (hc_lt : c < q⁻¹)
    (hq0 : 0 < q) (hq1 : q < 1) {z : ℤ} (hz : 1 ≤ z) : 0 < 1 - c * q ^ z := by
  rw [show z = (z.toNat : ℤ) by omega, zpow_natCast]
  exact one_sub_mul_pow_pos_of_lt_inv hc0 hc_lt hq0 hq1 (by omega)

private lemma q_zpow_neg_nat (q : ℝ) (n : ℕ) : q ^ (-(n : ℤ)) = (q ^ n)⁻¹ := by
  rw [_root_.zpow_neg, zpow_natCast]

private lemma one_le_zpow_neg_nat {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    1 ≤ q ^ (-(n : ℤ)) := by
  rw [q_zpow_neg_nat]; exact (one_le_inv₀ (pow_pos hq0 _)).mpr (pow_le_one₀ hq0.le hq1.le)

private lemma q_zpow_neg_succ (q : ℝ) (n : ℕ) : q ^ (-((n + 1 : ℕ) : ℤ)) = q⁻¹ * (q ^ n)⁻¹ := by
  rw [_root_.zpow_neg, zpow_natCast, pow_succ', mul_inv]

private lemma q_zpow_sub_nat {q : ℝ} (hq : q ≠ 0) (a b : ℕ) :
    q ^ ((a : ℤ) - b) = q ^ a * (q ^ b)⁻¹ := by
  rw [sub_eq_add_neg, zpow_add₀ hq, zpow_natCast, _root_.zpow_neg, zpow_natCast]

private lemma q_zpow_sub_one {q : ℝ} (hq : q ≠ 0) (x : ℕ) : q ^ ((x : ℤ) - 1) = q ^ x * q⁻¹ := by
  rw [sub_eq_add_neg, zpow_add₀ hq, zpow_natCast, _root_.zpow_neg_one]

private lemma q_zpow_two_sub_one {q : ℝ} (hq : q ≠ 0) (n : ℕ) :
    q ^ (2 * (n : ℤ) - 1) = (q ^ n) ^ 2 * q⁻¹ := by
  rw [show 2 * (n : ℤ) - 1 = (n : ℤ) * 2 + -1 by omega, zpow_add₀ hq, _root_.zpow_mul,
    zpow_ofNat, zpow_natCast, _root_.zpow_neg_one]

private lemma q_zpow_two_sub_two {q : ℝ} (hq : q ≠ 0) (n : ℕ) :
    q ^ (2 * (n : ℤ) - 2) = (q ^ n) ^ 2 * q⁻¹ * q⁻¹ := by
  rw [show 2 * (n : ℤ) - 2 = (n : ℤ) * 2 + -1 + -1 by omega, zpow_add₀ hq, zpow_add₀ hq,
    _root_.zpow_mul, zpow_ofNat, zpow_natCast, _root_.zpow_neg_one]

private lemma qPochhammer_zpow_neg_eq_zero {q : ℝ} (hq : q ≠ 0) {m k : ℕ} (hm : m < k) :
    QAnalogue.qPochhammer (q ^ (-(m : ℤ))) q k = 0 := by
  rw [QAnalogue.qPochhammer_def]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hm) ?_
  rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero m hq), sub_self]

private lemma q_E_inj_core {q td : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (htd : td < q⁻¹)
    {m n : ℕ} (hmn : m ≠ n) :
    (q ^ (-(m : ℤ)) - 1) * (1 - td * q ^ m) ≠ (q ^ (-(n : ℤ)) - 1) * (1 - td * q ^ n) := by
  have hq_ne : q ≠ 0 := hq0.ne'
  intro heq
  have h1 : ((q ^ m)⁻¹ - 1) * (1 - td * q ^ m) - ((q ^ n)⁻¹ - 1) * (1 - td * q ^ n) = 0 := by
    rw [q_zpow_neg_nat, q_zpow_neg_nat] at heq; exact sub_eq_zero.mpr heq
  have hdiff : (q ^ n - q ^ m) * (q ^ (-((m + n : ℕ) : ℤ)) - td) = 0 := by
    rw [Nat.cast_add, neg_add, zpow_add₀ hq_ne, q_zpow_neg_nat, q_zpow_neg_nat, ← h1]
    field_simp [pow_ne_zero m hq_ne, pow_ne_zero n hq_ne]; ring
  rcases mul_eq_zero.mp hdiff with hpow | hpos
  · have hanti : StrictAnti (fun k : ℕ ↦ q ^ k) :=
      fun _ _ h ↦ pow_lt_pow_right_of_lt_one₀ hq0 hq1 h
    exact hmn (hanti.injective (sub_eq_zero.mp hpow).symm)
  · have hle : q ^ (m + n) ≤ q := by
      simpa only [pow_one] using pow_le_pow_of_le_one hq0.le hq1.le (by omega : 1 ≤ m + n)
    have hlt1 : q⁻¹ ≤ q ^ (-((m + n : ℕ) : ℤ)) := by
      rw [q_zpow_neg_nat]; exact (inv_le_inv₀ hq0 (pow_pos hq0 _)).mpr hle
    linarith

private lemma q_hrec_step {ck ck1 subk1 td q D : ℝ} {k m : ℕ} (hq : q ≠ 0) (hD : D ≠ 0)
    (hc : ck1 = ck * ((1 - (q ^ m)⁻¹ * q ^ k) * (1 - td * q ^ m * q ^ k) * q / D))
    (hs : subk1 = -q ^ (-((k + 1 : ℕ) : ℤ)) * D) :
    ck * (((q ^ k)⁻¹ - 1) * (1 - td * q ^ k)) + ck1 * subk1 =
      ck * (((q ^ m)⁻¹ - 1) * (1 - td * q ^ m)) := by
  rw [hc, hs, q_zpow_neg_succ]
  field_simp [hq, hD, pow_ne_zero k hq, pow_ne_zero m hq]; ring

private lemma sum_range_subset_eq {N m : ℕ} (hm : m ≤ N) (f : ℕ → ℝ) (hf : ∀ k, m < k → f k = 0) :
    ∑ k ∈ range (m + 1), f k = ∑ k ∈ range (N + 1), f k :=
  Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) fun k _ hkm ↦
    hf k (by rw [Finset.mem_range] at hkm; omega)

private lemma mul_add_div_cancel_outer {d0 d1 d2 x y : ℝ} (h0 : d0 ≠ 0) (h2 : d2 ≠ 0) :
    d0 * d2 * (x / (d1 * d2) + y / (d0 * d1)) = (d0 * x + d2 * y) / d1 := by
  rw [mul_add, mul_div_assoc', mul_div_assoc', show d0 * d2 * x = d0 * x * d2 by ring,
    mul_div_mul_right _ _ h2, show d0 * d2 * y = d2 * y * d0 by ring,
    show d0 * d1 = d1 * d0 by ring, mul_div_mul_right _ _ h0, add_div]

private lemma q_td_system_identities {q td : ℝ} (hq : q ≠ 0) (n : ℕ) :
    let E : ℕ → ℝ := fun k ↦ (q ^ (-(k : ℤ)) - 1) * (1 - td * q ^ k)
    let ap : ℕ → ℝ := fun k ↦ (q⁻¹ - 1) * (q ^ (-(k : ℤ)) - td * q ^ (k + 1))
    let am : ℕ → ℝ := fun k ↦ -(1 - q) * (q ^ (-(k : ℤ)) - td * q ^ ((k : ℤ) - 1))
    (ap n + am n = (q - 1) ^ 2 / q * (E n + (1 + td))) ∧
    (ap n * am n = -((q - 1) ^ 2 / q * ((E n + (1 + td)) ^ 2 - (q + 2 + q⁻¹) * td))) ∧
    (E (n + 1) - E n = ap n) ∧
    (1 ≤ n → E (n - 1) - E n = am n) ∧
    (am (n + 1) = -ap n) := by
  have hu : q ^ n ≠ 0 := pow_ne_zero n hq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [q_zpow_neg_nat, q_zpow_sub_one hq, pow_succ]; field_simp [hq, hu]; ring
  · dsimp only; rw [q_zpow_neg_nat, q_zpow_sub_one hq, pow_succ]; field_simp [hq, hu]; ring
  · dsimp only; rw [q_zpow_neg_succ, q_zpow_neg_nat, pow_succ]; field_simp [hq, hu]; ring
  · intro hn1; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1; dsimp only
    rw [Nat.add_sub_cancel, q_zpow_neg_succ, q_zpow_neg_nat,
      show q ^ (((k + 1 : ℕ) : ℤ) - 1) = q ^ k by simp, pow_succ]
    field_simp [hq, pow_ne_zero k hq]; ring
  · dsimp only; rw [q_zpow_neg_succ, q_zpow_neg_nat,
      show q ^ (((n + 1 : ℕ) : ℤ) - 1) = q ^ n by simp, pow_succ]; field_simp [hq, hu]

private lemma q_ap_pow_sq {q c : ℝ} (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (f : ℝ)
    (hfac : q ^ (-(n : ℤ)) - c = q ^ (-(n : ℤ)) * f) :
    ((q⁻¹ - 1) * (q ^ (-(n : ℤ)) - c)) ^ (2 * m) =
      (q⁻¹ - 1) ^ (2 * m) * q ^ (-2 * (m : ℤ) * n) * f ^ 2 * f ^ (2 * (m - 1)) := by
  have hqp : (q ^ (-(n : ℤ))) ^ (2 * m) = q ^ (-2 * (m : ℤ) * n) := by
    rw [← zpow_natCast, ← _root_.zpow_mul]; congr 1; push_cast; ring
  rw [hfac, mul_pow, mul_pow, hqp, show 2 * m = 2 + 2 * (m - 1) by omega, pow_add]; ring

private lemma qHahn_term_cancel {a qshift p1a p1b p1c d1 p2a p2b p2c d2 dmid c qfac prem : ℝ}
    (hdmid : dmid ≠ 0) :
    (-(p1a) * p1b * p1c / (d1 * dmid)) * (-a * qshift * p2a * p2b * p2c / (dmid * d2)) *
        (c * qfac * dmid ^ 2 * prem) =
      a * c * ((qfac * qshift) * (p1a * p1b * p1c / d1) * prem * (p2a * p2b * p2c / d2)) := by
  trans a * c * ((qfac * qshift) * (p1a * p1b * p1c / d1) * prem * (p2a * p2b * p2c / d2)) *
      (dmid * dmid⁻¹) ^ 2
  · simp only [div_eq_mul_inv, mul_inv]; ring
  · rw [mul_inv_cancel₀ hdmid, one_pow, mul_one]

private lemma qRacah_term_cancel {d p1 d1 p2a p2b p2c p2d d2 dmid c qfac prem : ℝ}
    (hdmid : dmid ≠ 0) :
    (p1 / (d1 * dmid)) * (d * p2a * p2b * p2c * p2d / (dmid * d2)) *
        (c * qfac * dmid ^ 2 * prem) =
      d * c * (qfac * (p1 / d1) * prem * (p2a * p2b * p2c * p2d / d2)) := by
  trans d * c * (qfac * (p1 / d1) * prem * (p2a * p2b * p2c * p2d / d2)) * (dmid * dmid⁻¹) ^ 2
  · simp only [div_eq_mul_inv, mul_inv]; ring
  · rw [mul_inv_cancel₀ hdmid, one_pow, mul_one]

end QPowerHelpers

section QHahnSystem

/-- Birth rate `B(x) = (1 - a q^x)(q^{x - N} - 1)` for `q`-Hahn. -/
def qHahnB (q : ℝ) (N : ℕ) (a : ℝ) (x : ℕ) : ℝ :=
  (1 - a * q ^ x) * (q ^ ((x : ℤ) - N) - 1)

lemma qHahnB_def (q : ℝ) (N : ℕ) (a : ℝ) (x : ℕ) :
    qHahnB q N a x = (1 - a * q ^ x) * (q ^ ((x : ℤ) - N) - 1) := by rfl

/-- Death rate `D(x) = a q⁻¹ (1 - q^x)(q^{x - N} - b)` for `q`-Hahn. -/
def qHahnD (q : ℝ) (N : ℕ) (a b : ℝ) (x : ℕ) : ℝ :=
  a * q⁻¹ * (1 - q ^ x) * (q ^ ((x : ℤ) - N) - b)

lemma qHahnD_def (q : ℝ) (N : ℕ) (a b : ℝ) (x : ℕ) :
    qHahnD q N a b x = a * q⁻¹ * (1 - q ^ x) * (q ^ ((x : ℤ) - N) - b) := by rfl

/-- Sinusoidal coordinate `η(x) = q⁻ˣ - 1` for the `q`-Hahn system. -/
def qHahnEta (q : ℝ) (x : ℕ) : ℝ := q ^ (-(x : ℤ)) - 1

lemma qHahnEta_def (q : ℝ) (x : ℕ) : qHahnEta q x = q ^ (-(x : ℤ)) - 1 := by rfl

@[simp]
lemma qHahnEta_zero (q : ℝ) : qHahnEta q 0 = 0 := by simp [qHahnEta_def]

/-- Energy `ℰ(n) = (q⁻ⁿ - 1)(1 - a b q^{n - 1})` for `q`-Hahn. -/
def qHahnE (q a b : ℝ) (n : ℕ) : ℝ :=
  (q ^ (-(n : ℤ)) - 1) * (1 - a * b * q ^ ((n : ℤ) - 1))

lemma qHahnE_def (q a b : ℝ) (n : ℕ) :
    qHahnE q a b n = (q ^ (-(n : ℤ)) - 1) * (1 - a * b * q ^ ((n : ℤ) - 1)) := by rfl

/-- Upper recurrence coeff `A_n` for `q`-Hahn. -/
def qHahnA (q : ℝ) (N : ℕ) (a b : ℝ) (n : ℕ) : ℝ :=
  -(q ^ ((n : ℤ) - N) - 1) * (1 - a * q ^ n) * (1 - a * b * q ^ ((n : ℤ) - 1)) /
    ((1 - a * b * q ^ (2 * (n : ℤ) - 1)) * (1 - a * b * q ^ (2 * n)))

lemma qHahnA_def (q : ℝ) (N : ℕ) (a b : ℝ) (n : ℕ) : qHahnA q N a b n =
    -(q ^ ((n : ℤ) - N) - 1) * (1 - a * q ^ n) * (1 - a * b * q ^ ((n : ℤ) - 1)) /
      ((1 - a * b * q ^ (2 * (n : ℤ) - 1)) * (1 - a * b * q ^ (2 * n))) := by rfl

/-- Lower recurrence coeff `C_n` for `q`-Hahn. -/
def qHahnC (q : ℝ) (N : ℕ) (a b : ℝ) (n : ℕ) : ℝ :=
  -a * q ^ ((n : ℤ) - N - 1) * (1 - q ^ n) * (1 - a * b * q ^ (n + N - 1)) *
    (1 - b * q ^ ((n : ℤ) - 1)) /
    ((1 - a * b * q ^ (2 * (n : ℤ) - 2)) * (1 - a * b * q ^ (2 * (n : ℤ) - 1)))

lemma qHahnC_def (q : ℝ) (N : ℕ) (a b : ℝ) (n : ℕ) :
    qHahnC q N a b n = -a * q ^ ((n : ℤ) - N - 1) * (1 - q ^ n) *
      (1 - a * b * q ^ (n + N - 1)) * (1 - b * q ^ ((n : ℤ) - 1)) /
        ((1 - a * b * q ^ (2 * (n : ℤ) - 2)) * (1 - a * b * q ^ (2 * (n : ℤ) - 1))) := by rfl

/-- `q`-Hahn eigenpolynomial `P_n(y)` in the sinusoidal coordinate `y = q⁻ˣ - 1`. -/
def qHahnP (q : ℝ) (N : ℕ) (a b : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1),
    (QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k *
        QAnalogue.qPochhammer (a * b * q ^ ((n : ℤ) - 1)) q k * q ^ k /
      (QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer a q k *
        QAnalogue.qPochhammer (q ^ (-(N : ℤ))) q k)) *
    ∏ j ∈ range k, (1 - (y + 1) * q ^ j)

lemma qHahnP_def (q : ℝ) (N : ℕ) (a b : ℝ) (n : ℕ) (y : ℝ) :
    qHahnP q N a b n y = ∑ k ∈ range (n + 1),
      (QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k *
          QAnalogue.qPochhammer (a * b * q ^ ((n : ℤ) - 1)) q k * q ^ k /
        (QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer a q k *
          QAnalogue.qPochhammer (q ^ (-(N : ℤ))) q k)) *
      ∏ j ∈ range k, (1 - (y + 1) * q ^ j) := by rfl

/-- Double-commutator polynomial `R₀(H)` for the `q`-Hahn system. -/
def qHahnR0 (q a b : ℝ) : ℝ[X] :=
  C ((q - 1) ^ 2 / q) * ((X + C (1 + a * b * q⁻¹)) ^ 2 - C (a * b * (1 + q⁻¹) ^ 2))

lemma qHahnR0_def (q a b : ℝ) : qHahnR0 q a b =
    C ((q - 1) ^ 2 / q) * ((X + C (1 + a * b * q⁻¹)) ^ 2 - C (a * b * (1 + q⁻¹) ^ 2)) := by rfl

/-- Double-commutator polynomial `R₁(H)` for the `q`-Hahn system. -/
def qHahnR1 (q a b : ℝ) : ℝ[X] :=
  C ((q - 1) ^ 2 / q) * (X + C (1 + a * b * q⁻¹))

lemma qHahnR1_def (q a b : ℝ) :
    qHahnR1 q a b = C ((q - 1) ^ 2 / q) * (X + C (1 + a * b * q⁻¹)) := by rfl

/-- Double-commutator polynomial `R_{-1}(H)` for the `q`-Hahn system. -/
def qHahnRm1 (q : ℝ) (N : ℕ) (a b : ℝ) : ℝ[X] :=
  C (-(a - 1) * (q - 1) ^ 2 * (q ^ N - 1) * (-a * b + q ^ 2) / (q ^ 3 * q ^ N)) +
    C (-(q - 1) ^ 2 * (-a * b * q ^ N + a * q * q ^ N + a - 2 * q * q ^ N + q) /
      (q ^ 2 * q ^ N)) * X +
    C ((q - 1) ^ 2 / q) * X ^ 2

lemma qHahnRm1_def (q : ℝ) (N : ℕ) (a b : ℝ) :
    qHahnRm1 q N a b =
      C (-(a - 1) * (q - 1) ^ 2 * (q ^ N - 1) * (-a * b + q ^ 2) / (q ^ 3 * q ^ N)) +
        C (-(q - 1) ^ 2 * (-a * b * q ^ N + a * q * q ^ N + a - 2 * q * q ^ N + q) /
          (q ^ 2 * q ^ N)) * X +
        C ((q - 1) ^ 2 / q) * X ^ 2 := by rfl

/-- Birth-death rate verification for `q`-Hahn (`0 < q < 1`, `0 < a < 1`, `b < 1`). -/
theorem qHahn_isBirthDeathRates {N : ℕ} {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1) (hb1 : b < 1) :
    IsBirthDeathRates N (qHahnB q N a) (qHahnD q N a b) := by
  rw [isBirthDeathRates_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx1 hxN ↦ ?_, by simp [qHahnD_def], by simp [qHahnB_def]⟩
  · rw [qHahnB_def]
    exact mul_pos (one_sub_mul_pow_pos ha0 ha1 hq0 hq1 x)
      (sub_pos.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega)))
  · rw [qHahnD_def]
    have hqN : 1 ≤ q ^ ((x : ℤ) - N) := by
      rw [show (x : ℤ) - N = -((N - x : ℕ) : ℤ) by omega]; exact one_le_zpow_neg_nat hq0 hq1 _
    have hqx : 0 < 1 - q ^ x := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))
    exact mul_pos (mul_pos (mul_pos ha0 (inv_pos.mpr hq0)) hqx) (by linarith)

/-- Distinctness of `q`-Hahn energy eigenvalues `ℰ(n)` for `0 < q < 1`, `0 < a < 1`, `b < 1`. -/
theorem qHahnE_inj {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hb1 : b < 1) {m n : ℕ} (hmn : m ≠ n) :
    qHahnE q a b m ≠ qHahnE q a b n := by
  have hab1 : a * b < 1 := by nlinarith
  have htd : a * b * q⁻¹ < q⁻¹ :=
    (mul_lt_mul_of_pos_right hab1 (inv_pos.mpr hq0)).trans_eq (one_mul _)
  have hrew : ∀ k, qHahnE q a b k = (q ^ (-(k : ℤ)) - 1) * (1 - (a * b * q⁻¹) * q ^ k) :=
    fun k ↦ by rw [qHahnE_def, q_zpow_sub_one hq0.ne']; ring
  rw [hrew m, hrew n]
  exact q_E_inj_core hq0 hq1 htd hmn

/-- Normalization `qHahnP q N a b n 0 = 1`. -/
@[simp]
theorem qHahnP_zero_arg (q : ℝ) (N : ℕ) (a b : ℝ) (n : ℕ) : qHahnP q N a b n 0 = 1 := by
  rw [qHahnP_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hk0)) (by simp), mul_zero]
  · simp

/-- Normalization `P_n(η(0)) = 1` for `q`-Hahn. -/
theorem qHahnP_eta_zero (q : ℝ) (N : ℕ) (a b : ℝ) (n : ℕ) :
    qHahnP q N a b n (qHahnEta q 0) = 1 := by
  rw [qHahnEta_zero, qHahnP_zero_arg]

private lemma qHahnP_eta_eq (q : ℝ) (N : ℕ) (a b : ℝ) (n x : ℕ) :
    qHahnP q N a b n (qHahnEta q x) =
      ∑ k ∈ range (n + 1),
        (QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k *
            QAnalogue.qPochhammer (a * b * q ^ ((n : ℤ) - 1)) q k * q ^ k /
          (QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer a q k *
            QAnalogue.qPochhammer (q ^ (-(N : ℤ))) q k)) *
        QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q k := by
  rw [qHahnP_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; rw [QAnalogue.qPochhammer_def]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [qHahnEta_def, sub_add_cancel]

private noncomputable def qHahnDiffOp (q : ℝ) (N : ℕ) (a b : ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun f x := qHahnB q N a x * (f x - f (x + 1)) + qHahnD q N a b x * (f x - f (x - 1))
  map_add' f g := by ext x; simp only [Pi.add_apply]; ring
  map_smul' r f := by ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma qHahn_diff_alg (q u M K a b : ℝ)
    (hq : q ≠ 0) (hu : u ≠ 0) (hM : M ≠ 0) (hK : K ≠ 0) :
    (1 - a * u) * (u * M⁻¹ - 1) * ((u⁻¹ * q⁻¹) * (1 - K * q)) +
        a * q⁻¹ * (u * M⁻¹ - b) * (1 - K * q) * (1 - u⁻¹ * K) =
      (q⁻¹ * K⁻¹ - 1) * (1 - a * b * K) * (1 - u⁻¹ * K) +
        -(q⁻¹ * K⁻¹) * (1 - K * q) * (1 - a * K) * (1 - K * M⁻¹) := by
  field_simp [hq, hu, hM, hK]; ring

private lemma qHahnDiffOp_basis_step {q : ℝ} (hq0 : 0 < q) (N : ℕ) (a b : ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    qHahnDiffOp q N a b (fun x : ℕ ↦ QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q k) =
      ((q ^ (-(k : ℤ)) - 1) * (1 - a * b * q ^ ((k : ℤ) - 1))) •
          (fun x : ℕ ↦ QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q k) +
        (-q ^ (-(k : ℤ)) * (1 - q ^ k) * (1 - a * q ^ (k - 1)) *
            (1 - q ^ ((k : ℤ) - 1 - N))) •
          (fun x : ℕ ↦ QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q (k - 1)) := by
  ext x
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel, qHahnDiffOp, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hq_ne : q ≠ 0 := hq0.ne'
  set Pq := QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q r
  have hgk := QAnalogue.qPochhammer_succ_right (q ^ (-(x : ℤ))) q r
  have hBdiff : QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q (r + 1) -
      QAnalogue.qPochhammer (q ^ (-((x + 1 : ℕ) : ℤ))) q (r + 1) =
      Pq * (q ^ (-(x : ℤ) - 1) * (1 - q ^ (r + 1))) := by
    have hs := QAnalogue.qPochhammer_succ_left (q ^ (-((x + 1 : ℕ) : ℤ))) q r
    rw [show q ^ (-((x + 1 : ℕ) : ℤ)) * q = q ^ (-(x : ℤ)) by
      rw [← zpow_add_one₀ hq_ne]; congr 1; omega] at hs
    rw [hgk, hs, show q ^ (-((x + 1 : ℕ) : ℤ)) = q ^ (-(x : ℤ) - 1) by congr 1; omega,
      show q ^ (-(x : ℤ)) * q ^ r = q ^ (-(x : ℤ) - 1) * q ^ (r + 1) by
        rw [← zpow_natCast q r, ← zpow_natCast q (r + 1), ← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne]
        congr 1; omega]
    ring
  have hDterm :
      qHahnD q N a b x *
          (QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q (r + 1) -
            QAnalogue.qPochhammer (q ^ (-((x - 1 : ℕ) : ℤ))) q (r + 1)) =
        a * q⁻¹ * (q ^ ((x : ℤ) - N) - b) * (1 - q ^ (r + 1)) *
          QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q (r + 1) := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · rw [qHahnD_def, qPochhammer_zpow_neg_eq_zero hq_ne (m := 0) (k := r + 1) (by omega)]; simp
    · have hp_eq : q ^ (-(x : ℤ)) * q = q ^ (-((x - 1 : ℕ) : ℤ)) := by
        rw [← zpow_add_one₀ hq_ne]; congr 1; omega
      have hpow_m : q ^ (-((x - 1 : ℕ) : ℤ)) * q ^ r = q ^ (-(x : ℤ)) * q ^ (r + 1) := by
        rw [← hp_eq, mul_assoc, ← pow_succ']
      have hsub : (1 - q ^ x) * q ^ (-(x : ℤ)) = -(1 - q ^ (-(x : ℤ))) := by
        rw [q_zpow_neg_nat]; field_simp [pow_ne_zero x hq_ne]; ring
      rw [qHahnD_def, QAnalogue.qPochhammer_succ_left (q ^ (-(x : ℤ))) q r, hp_eq,
        QAnalogue.qPochhammer_succ_right (q ^ (-((x - 1 : ℕ) : ℤ))) q r, hpow_m]
      set Pm := QAnalogue.qPochhammer (q ^ (-((x - 1 : ℕ) : ℤ))) q r
      calc _ = a * q⁻¹ * (q ^ ((x : ℤ) - N) - b) * ((1 - q ^ x) * q ^ (-(x : ℤ))) *
            (q ^ (r + 1) - 1) * Pm := by ring
        _ = _ := by rw [hsub]; ring
  have hfactor : ∀ A B C D : ℝ, A * (Pq * B) + D * (Pq * C) = Pq * (A * B + D * C) :=
    fun _ _ _ _ ↦ by ring
  have hfactorR : ∀ A B C : ℝ, A * (Pq * B) + C * Pq = Pq * (A * B + C) := fun _ _ _ ↦ by ring
  rw [hBdiff, hDterm, hgk, hfactor, hfactorR]; congr 1
  rw [qHahnB_def, q_zpow_sub_nat hq_ne x N, q_zpow_neg_nat q x,
    show q ^ (-(x : ℤ) - 1) = (q ^ x)⁻¹ * q⁻¹ by
      rw [show -(x : ℤ) - 1 = -(x : ℤ) + -1 by omega, zpow_add₀ hq_ne, q_zpow_neg_nat]; simp,
    show q ^ (((r + 1 : ℕ) : ℤ) - 1 - N) = q ^ r * (q ^ N)⁻¹ by
      rw [show (((r + 1 : ℕ) : ℤ) - 1 - N) = (r : ℤ) - N by omega, q_zpow_sub_nat hq_ne],
    show q ^ (((r + 1 : ℕ) : ℤ) - 1) = q ^ r by simp, q_zpow_neg_succ q r, pow_succ]
  exact qHahn_diff_alg q (q ^ x) (q ^ N) (q ^ r) a b hq_ne
    (pow_ne_zero x hq_ne) (pow_ne_zero N hq_ne) (pow_ne_zero r hq_ne)

/-- Difference equation for `q`-Hahn polynomials via bidiagonal action. -/
theorem qHahn_diff {N : ℕ} {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (ha1 : a < 1) {n x : ℕ} (hn : n ≤ N) :
    qHahnB q N a x * (qHahnP q N a b n (qHahnEta q x) - qHahnP q N a b n (qHahnEta q (x + 1))) +
      qHahnD q N a b x *
        (qHahnP q N a b n (qHahnEta q x) - qHahnP q N a b n (qHahnEta q (x - 1))) =
      qHahnE q a b n * qHahnP q N a b n (qHahnEta q x) := by
  let φ : ℕ → ℕ → ℝ := fun k y ↦ QAnalogue.qPochhammer (q ^ (-(y : ℤ))) q k
  let eig : ℕ → ℝ := fun k ↦ (q ^ (-(k : ℤ)) - 1) * (1 - a * b * q ^ ((k : ℤ) - 1))
  let sub : ℕ → ℝ := fun k ↦
    -q ^ (-(k : ℤ)) * (1 - q ^ k) * (1 - a * q ^ (k - 1)) * (1 - q ^ ((k : ℤ) - 1 - N))
  let c : ℕ → ℝ := fun k ↦
    QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k *
        QAnalogue.qPochhammer (a * b * q ^ ((n : ℤ) - 1)) q k * q ^ k /
      (QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer a q k *
        QAnalogue.qPochhammer (q ^ (-(N : ℤ))) q k)
  have h0 : qHahnDiffOp q N a b (φ 0) = eig 0 • φ 0 := by ext y; simp [qHahnDiffOp, φ, eig]
  have hstep : ∀ k, 1 ≤ k → k ≤ n →
      qHahnDiffOp q N a b (φ k) = eig k • φ k + sub k • φ (k - 1) :=
    fun k hk _ ↦ qHahnDiffOp_basis_step hq0 N a b hk
  have hrec : ∀ k, k < n → c k * eig k + c (k + 1) * sub (k + 1) = c k * eig n := by
    intro k hkn; have hq_ne : q ≠ 0 := hq0.ne'
    let D := (1 - q ^ (k + 1)) * (1 - a * q ^ k) * (1 - q ^ (((k + 1 : ℕ) : ℤ) - 1 - N))
    have hD_ne : D ≠ 0 := mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq1 (by omega)).ne')
      (one_sub_mul_pow_pos ha0 ha1 hq0 hq1 k).ne')
      (sub_ne_zero.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega)).ne)
    have hpN : q ^ (-(N : ℤ)) * q ^ k = q ^ (((k + 1 : ℕ) : ℤ) - 1 - N) := by
      rw [← zpow_natCast, ← zpow_add₀ hq_ne]; congr 1; omega
    have hc_step : c (k + 1) =
        c k * ((1 - (q ^ n)⁻¹ * q ^ k) * (1 - (a * b * q⁻¹) * q ^ n * q ^ k) * q / D) := by
      dsimp only [c, D]
      rw [QAnalogue.qPochhammer_succ_right _ q k, QAnalogue.qPochhammer_succ_right _ q k,
        QAnalogue.qPochhammer_succ_right q q k, QAnalogue.qPochhammer_succ_right a q k,
        QAnalogue.qPochhammer_succ_right (q ^ (-(N : ℤ))) q k, hpN,
        show 1 - q * q ^ k = 1 - q ^ (k + 1) by rw [pow_succ'], pow_succ,
        q_zpow_neg_nat, q_zpow_sub_one hq_ne, div_mul_div_comm]
      congr 1 <;> ring
    dsimp only [eig]
    rw [q_zpow_neg_nat, q_zpow_neg_nat, q_zpow_sub_one hq_ne, q_zpow_sub_one hq_ne,
      show a * b * (q ^ k * q⁻¹) = a * b * q⁻¹ * q ^ k by ring,
      show a * b * (q ^ n * q⁻¹) = a * b * q⁻¹ * q ^ n by ring]
    exact q_hrec_step hq_ne hD_ne hc_step (by dsimp only [sub, D]; rw [Nat.add_sub_cancel]; ring)
  have heval := congr_fun (Hypergeometric.map_sum_eq_smul_of_bidiagonal
    (qHahnDiffOp q N a b) φ eig sub c n h0 hstep hrec) x
  have hsum_fn : ∀ y, (∑ k ∈ range (n + 1), c k • φ k) y =
      qHahnP q N a b n (qHahnEta q y) := fun y ↦ by rw [qHahnP_eta_eq, Finset.sum_apply]; rfl
  simpa only [qHahnDiffOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
    smul_eq_mul, hsum_fn, eig, qHahnE_def] using heval

private lemma qHahnP_eta_eq_dualQHahnP {N : ℕ} {q a b : ℝ} (hq : q ≠ 0)
    {n x : ℕ} (hn : n ≤ N) (hx : x ≤ N) :
    qHahnP q N a b n (qHahnEta q x) = dualQHahnP q N a b x (dualQHahnEta q a b n) := by
  have hbasis : ∀ k : ℕ,
      ∏ j ∈ range k,
        (1 + a * b * q ^ (2 * (j : ℤ) - 1) - q ^ j * (dualQHahnEta q a b n + 1 + a * b * q⁻¹)) =
      QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k *
        QAnalogue.qPochhammer (a * b * q ^ ((n : ℤ) - 1)) q k := fun k ↦ by
    rw [QAnalogue.qPochhammer_def, QAnalogue.qPochhammer_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [dualQHahnEta_def, q_zpow_two_sub_one hq, q_zpow_sub_one hq n, q_zpow_neg_nat]
    field_simp [hq, pow_ne_zero n hq]; ring
  rw [qHahnP_eta_eq, dualQHahnP_def]
  simp_rw [hbasis]
  rw [sum_range_subset_eq hn _ fun k hnk ↦ by rw [qPochhammer_zpow_neg_eq_zero hq hnk]; simp,
    sum_range_subset_eq hx _ fun k hxk ↦ by rw [qPochhammer_zpow_neg_eq_zero hq hxk]; simp]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Three-term recurrence for `q`-Hahn polynomials via duality with `dualQHahn_diff`. -/
theorem qHahn_threeTerm {N : ℕ} (hN : 1 ≤ N) {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hab : a * b ≠ q)
    {n x : ℕ} (hn : n ≤ N) (hx : x ≤ N) :
    qHahnEta q x * qHahnP q N a b n (qHahnEta q x) =
      qHahnA q N a b n * (qHahnP q N a b (n + 1) (qHahnEta q x) -
        qHahnP q N a b n (qHahnEta q x)) +
      qHahnC q N a b n * (qHahnP q N a b (n - 1) (qHahnEta q x) -
        qHahnP q N a b n (qHahnEta q x)) := by
  have hdual := dualQHahn_diff hN hq0 hq1 ha0 ha1 hb0 hb1 hab hx hn
  have hA_eq : qHahnA q N a b n = -dualQHahnB q N a b n := by
    rw [qHahnA_def, dualQHahnB_def]; ring
  have hC_eq : qHahnC q N a b n = -dualQHahnD q N a b n := by
    rw [qHahnC_def, dualQHahnD_def]; ring
  have hEta_eq : qHahnEta q x = qInvSubOne q x := by rw [qHahnEta_def, qInvSubOne_def]
  rw [hA_eq, hC_eq, qHahnP_eta_eq_dualQHahnP hq0.ne' hn hx,
    qHahnP_eta_eq_dualQHahnP hq0.ne' (Nat.le_trans (Nat.sub_le n 1) hn) hx]
  rcases eq_or_lt_of_le hn with rfl | hn_lt
  · have hB0 : dualQHahnB q n a b n = 0 := by simp [dualQHahnB_def]
    simp only [hB0, neg_zero, zero_mul, zero_add] at hdual ⊢
    rw [hEta_eq]; linear_combination -hdual
  · rw [qHahnP_eta_eq_dualQHahnP hq0.ne' hn_lt hx, hEta_eq]; linear_combination -hdual

private lemma qHahn_hR_diag_alg (q u M a b : ℝ) (hq : q ≠ 0) (hu : u ≠ 0) (hM : M ≠ 0)
    (hd0 : 1 - a * b * (u ^ 2 * q⁻¹ * q⁻¹) ≠ 0) (hd1 : 1 - a * b * (u ^ 2 * q⁻¹) ≠ 0)
    (hd2 : 1 - a * b * u ^ 2 ≠ 0) :
    ((q - 1) ^ 2 / q * (((u⁻¹ - 1) * (1 - a * b * (u * q⁻¹)) + (1 + a * b * q⁻¹)) ^ 2 -
          a * b * (1 + q⁻¹) ^ 2)) *
        (-(-(u * M⁻¹ - 1) * (1 - a * u) * (1 - a * b * (u * q⁻¹)) /
            ((1 - a * b * (u ^ 2 * q⁻¹)) * (1 - a * b * u ^ 2)) +
          -a * (u * M⁻¹ * q⁻¹) * (1 - u) * (1 - a * b * (u * M * q⁻¹)) * (1 - b * (u * q⁻¹)) /
            ((1 - a * b * (u ^ 2 * q⁻¹ * q⁻¹)) * (1 - a * b * (u ^ 2 * q⁻¹))))) =
      -(-(a - 1) * (q - 1) ^ 2 * (M - 1) * (-a * b + q ^ 2) / (q ^ 3 * M) +
          -(q - 1) ^ 2 * (-a * b * M + a * q * M + a - 2 * q * M + q) / (q ^ 2 * M) *
            ((u⁻¹ - 1) * (1 - a * b * (u * q⁻¹))) +
          (q - 1) ^ 2 / q * ((u⁻¹ - 1) * (1 - a * b * (u * q⁻¹))) ^ 2) := by
  have hR0 :
      (q - 1) ^ 2 / q * (((u⁻¹ - 1) * (1 - a * b * (u * q⁻¹)) + (1 + a * b * q⁻¹)) ^ 2 -
          a * b * (1 + q⁻¹) ^ 2) =
        ((q - 1) ^ 2 / q * u⁻¹ ^ 2) *
          ((1 - a * b * (u ^ 2 * q⁻¹ * q⁻¹)) * (1 - a * b * u ^ 2)) := by
    field_simp [hq, hu]; ring
  rw [hR0, mul_neg, mul_assoc, mul_add_div_cancel_outer hd0 hd2, neg_inj]
  apply mul_right_cancel₀ hd1
  rw [mul_assoc, div_mul_cancel₀ _ hd1]; field_simp [hq, hu, hM]; ring

private lemma qHahn_hR_diag {N : ℕ} {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (hab : a * b ≠ q) (n : ℕ) :
    (qHahnR0 q a b).eval (qHahnE q a b n) * (-(qHahnA q N a b n + qHahnC q N a b n)) =
      -(qHahnRm1 q N a b).eval (qHahnE q a b n) := by
  have hq_ne : q ≠ 0 := hq0.ne'
  have hab0 : 0 < a * b := mul_pos ha0 hb0
  have hab1 : a * b < 1 := by nlinarith
  rw [qHahnR0_def, qHahnRm1_def, qHahnE_def, qHahnA_def, qHahnC_def]
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · have hqN : q ^ N ≠ 0 := pow_ne_zero N hq_ne
    have habq : 1 - a * b * q⁻¹ ≠ 0 := fun h0 ↦ hab (by field_simp [hq_ne] at h0; linarith)
    have hab_ne : 1 - a * b ≠ 0 := sub_ne_zero.mpr hab1.ne'
    simp only [Nat.cast_zero, neg_zero, zpow_zero, sub_self, zero_mul, zero_sub, pow_zero,
      mul_one, mul_zero, _root_.zpow_neg_one, zero_div, add_zero, zero_pow two_ne_zero]
    rw [q_zpow_neg_nat]; field_simp [hq_ne, hqN, habq, hab_ne]; ring
  · have hp7 := q_zpow_two_sub_two hq_ne n
    have hp8 := q_zpow_two_sub_one hq_ne n
    have hp12 : q ^ (2 * n) = (q ^ n) ^ 2 := by rw [mul_comm, pow_mul]
    have hd0 : 1 - a * b * ((q ^ n) ^ 2 * q⁻¹ * q⁻¹) ≠ 0 :=
      hp7 ▸ (one_sub_mul_zpow_pos hab0 hab1 hq0 hq1 (by omega)).ne'
    have hd1 : 1 - a * b * ((q ^ n) ^ 2 * q⁻¹) ≠ 0 :=
      hp8 ▸ (one_sub_mul_zpow_pos hab0 hab1 hq0 hq1 (by omega)).ne'
    have hd2 : 1 - a * b * (q ^ n) ^ 2 ≠ 0 :=
      hp12 ▸ (one_sub_mul_pow_pos hab0 hab1 hq0 hq1 (2 * n)).ne'
    rw [q_zpow_neg_nat, q_zpow_sub_one hq_ne, q_zpow_sub_nat hq_ne, hp7, hp8,
      show q ^ ((n : ℤ) - N - 1) = q ^ n * (q ^ N)⁻¹ * q⁻¹ by
        rw [show (n : ℤ) - N - 1 = (n : ℤ) - N + -1 by omega, zpow_add₀ hq_ne,
          q_zpow_sub_nat hq_ne, _root_.zpow_neg_one],
      show q ^ (n + N - 1) = q ^ n * q ^ N * q⁻¹ by
        rw [← div_eq_mul_inv, eq_div_iff hq_ne, ← pow_succ, Nat.sub_add_cancel (by omega),
          pow_add],
      hp12]
    exact qHahn_hR_diag_alg q (q ^ n) (q ^ N) a b hq_ne (pow_ne_zero n hq_ne)
      (pow_ne_zero N hq_ne) hd0 hd1 hd2

/-- Spectral, closure, and Krylov moments for `q`-Hahn. -/
theorem qHahn_system_moments {N : ℕ} (hN : 1 ≤ N) {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hab : a * b ≠ q) :
    let B := qHahnB q N a
    let D := qHahnD q N a b
    let η := qHahnEta q
    let E := qHahnE q a b
    let H := birthDeathHam N B D
    let ηMat := realDiagOp fun x : Fin (N + 1) ↦ η x.val
    let ap : ℕ → ℝ := fun n ↦ (q⁻¹ - 1) * (q ^ (-(n : ℤ)) - a * b * q ^ n)
    ∃ (U : OpMat N) (d : ℕ → ℝ),
      (∀ n, n ≤ N → 0 < d n) ∧
      Uᴴ * U = 1 ∧
      U * Uᴴ = 1 ∧
      H = spectralOp U (fun n ↦ (E n.val : ℂ)) ∧
      (∀ n, n ≤ N → 0 ≤ E n) ∧
      liouvillePow H 2 ηMat =
        ηMat * Polynomial.aeval H (qHahnR0 q a b) +
          liouville H ηMat * Polynomial.aeval H (qHahnR1 q a b) +
          Polynomial.aeval H (qHahnRm1 q N a b) ∧
      0 < ∑ x ∈ range (N + 1), η x ^ 2 ∧
      ∀ m : ℕ, 1 ≤ m →
        krylovMoment H ηMat (2 * m) =
          2 * (∑ n ∈ range N, qHahnA q N a b n * qHahnC q N a b (n + 1) * ap n ^ (2 * m)) /
            (∑ x ∈ range (N + 1), η x ^ 2) ∧
        krylovMoment H ηMat (2 * m - 1) = 0 := by
  let ap : ℕ → ℝ := fun n ↦ (q⁻¹ - 1) * (q ^ (-(n : ℤ)) - a * b * q ^ n)
  let am : ℕ → ℝ := fun n ↦ -(1 - q) * (q ^ (-(n : ℤ)) - a * b * q ^ ((n : ℤ) - 2))
  have hq_ne : q ≠ 0 := hq0.ne'
  have hE_eq : ∀ k, qHahnE q a b k = (q ^ (-(k : ℤ)) - 1) * (1 - (a * b * q⁻¹) * q ^ k) :=
    fun k ↦ by rw [qHahnE_def, q_zpow_sub_one hq_ne]; ring
  have hap_eq : ∀ k, ap k = (q⁻¹ - 1) * (q ^ (-(k : ℤ)) - (a * b * q⁻¹) * q ^ (k + 1)) :=
    fun k ↦ by dsimp only [ap]; rw [pow_succ]; field_simp [hq_ne]
  have ham_eq : ∀ k, am k = -(1 - q) * (q ^ (-(k : ℤ)) - (a * b * q⁻¹) * q ^ ((k : ℤ) - 1)) :=
    fun k ↦ by dsimp only [am]; rw [show (k : ℤ) - 2 = -1 + ((k : ℤ) - 1) by omega,
      zpow_add₀ hq_ne, _root_.zpow_neg_one]; ring
  have hid := fun n ↦ q_td_system_identities (td := a * b * q⁻¹) hq_ne n
  have hη_nz : (realDiagOp fun x : Fin (N + 1) ↦ qHahnEta q x.val) ≠ 0 :=
    realDiagOp_nat_ne_zero_of_ne (x := 1) hN (by
      rw [qHahnEta_def]
      simp only [Nat.cast_one, Int.reduceNeg, _root_.zpow_neg, zpow_ofNat, pow_one, ne_eq]
      exact (sub_pos.mpr ((one_lt_inv₀ hq0).mpr hq1)).ne')
  obtain ⟨U, d, hd_pos, hUl, hUr, hHU, hEnn, htwocom, hnorm_pos, hmom⟩ :=
    discrete_system_moments_of_data (ap := ap) (am := am)
      (R0 := qHahnR0 q a b) (R1 := qHahnR1 q a b) (Rm1 := qHahnRm1 q N a b)
      (qHahn_isBirthDeathRates (N := N) hq0 hq1 ha0 ha1 hb1) hη_nz
      (fun _ _ _ _ hmn ↦ qHahnE_inj hq0 hq1 ha0 ha1 hb1 hmn)
      (fun n _ ↦ by rw [qHahnP_eta_zero]; exact one_ne_zero)
      (fun _ _ hn _ ↦ qHahn_diff hq0 hq1 ha0 ha1 hn)
      (fun _ hn _ hx ↦ qHahn_threeTerm hN hq0 hq1 ha0 ha1 hb0 hb1 hab hn hx)
      (by simp [qHahnC_def]) (by simp [qHahnA_def])
      (fun n _ ↦ by
        rw [qHahnR1_def, hap_eq, ham_eq, hE_eq]
        simpa only [eval_mul, eval_C, eval_add, eval_X] using (hid n).1)
      (fun n _ ↦ by
        rw [qHahnR0_def, hap_eq, ham_eq, hE_eq,
          show a * b * (1 + q⁻¹) ^ 2 = (q + 2 + q⁻¹) * (a * b * q⁻¹) by field_simp [hq_ne]; ring]
        simpa only [eval_mul, eval_sub, eval_C, eval_pow, eval_add, eval_X] using (hid n).2.1)
      (fun n _ ↦ by rw [hE_eq, hE_eq, hap_eq]; exact (hid n).2.2.1)
      (fun n hn1 _ ↦ by rw [hE_eq, hE_eq, ham_eq]; exact (hid n).2.2.2.1 hn1)
      (fun n _ ↦ by rw [ham_eq, hap_eq]; exact (hid n).2.2.2.2)
      (fun n _ ↦ qHahn_hR_diag hq0 hq1 ha0 ha1 hb0 hb1 hab n)
  exact ⟨U, d, hd_pos, hUl, hUr, hHU, hEnn, htwocom, hnorm_pos, hmom⟩

/-- **Exact Krylov moments for `q`-Hahn (`\eqref{qHn}`)**, with `ηMat ≠ 0`, exact `‖ηMat‖^2`,
vanishing odd moments, and positivity of even moments for `m ≥ 1`. -/
theorem krylovMoment_qHahn {N : ℕ} (hN : 1 ≤ N) {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hab : a * b ≠ q) :
    let H := birthDeathHam N (qHahnB q N a) (qHahnD q N a b)
    let ηMat := realDiagOp fun x : Fin (N + 1) ↦ qHahnEta q x.val
    ηMat ≠ 0 ∧
      ‖ηMat‖ ^ 2 = ∑ x ∈ range (N + 1), (q ^ (-(x : ℤ)) - 1) ^ 2 ∧
      ∀ m : ℕ, 1 ≤ m →
        krylovMoment H ηMat (2 * m) =
          2 * a * (q⁻¹ - 1) ^ (2 * m) *
            (∑ n ∈ range N,
              q ^ (-2 * (m : ℤ) * n + n - N) *
                ((q ^ ((n : ℤ) - N) - 1) * (1 - a * q ^ n) * (1 - a * b * q ^ ((n : ℤ) - 1)) /
                  (1 - a * b * q ^ (2 * (n : ℤ) - 1))) *
                (1 - a * b * q ^ (2 * n)) ^ (2 * (m - 1)) *
                ((1 - q ^ (n + 1)) * (1 - a * b * q ^ (n + N)) * (1 - b * q ^ n) /
                  (1 - a * b * q ^ (2 * n + 1)))) /
            (∑ x ∈ range (N + 1), (q ^ (-(x : ℤ)) - 1) ^ 2) ∧
        krylovMoment H ηMat (2 * m - 1) = 0 ∧
        0 < krylovMoment H ηMat (2 * m) := by
  intro H ηMat
  obtain ⟨_, _, _, _, _, _, _, _, hnorm_pos, hmom⟩ :=
    qHahn_system_moments hN hq0 hq1 ha0 ha1 hb0 hb1 hab
  have hnorm_sum : ∑ x ∈ range (N + 1), qHahnEta q x ^ 2 =
      ∑ x ∈ range (N + 1), (q ^ (-(x : ℤ)) - 1) ^ 2 := by simp only [qHahnEta_def]
  have hnorm_sq : ‖ηMat‖ ^ 2 = ∑ x ∈ range (N + 1), (q ^ (-(x : ℤ)) - 1) ^ 2 := by
    rw [norm_sq_realDiagOp_nat, hnorm_sum]
  have hη0 : ηMat ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero, ← hnorm_sum] at hnorm_sq; linarith
  have hab0 : 0 < a * b := mul_pos ha0 hb0
  have hab1 : a * b < 1 := by nlinarith
  have hq_ne : q ≠ 0 := hq0.ne'
  refine ⟨hη0, hnorm_sq, fun m hm ↦ ?_⟩
  obtain ⟨heven, hodd⟩ := hmom m hm
  refine ⟨?_, hodd, ?_⟩
  · rw [heven, hnorm_sum]; congr 1
    rw [mul_assoc 2 a, mul_assoc 2]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hd2n : 1 - a * b * q ^ (2 * n) ≠ 0 := (one_sub_mul_pow_pos hab0 hab1 hq0 hq1 (2 * n)).ne'
    have hpow_ap := q_ap_pow_sq (c := a * b * q ^ n) n hm (1 - a * b * q ^ (2 * n)) (by
      rw [q_zpow_neg_nat, mul_comm 2 n, pow_mul]; field_simp [pow_ne_zero n hq_ne])
    have hpow6 : q ^ (-2 * (m : ℤ) * n) * q ^ ((n : ℤ) - N) = q ^ (-2 * (m : ℤ) * n + n - N) := by
      rw [← zpow_add₀ hq_ne]; congr 1; omega
    dsimp only
    rw [qHahnA_def, qHahnC_def, hpow_ap,
      show (((n + 1 : ℕ) : ℤ) - N - 1) = (n : ℤ) - N by omega,
      show n + 1 + N - 1 = n + N by omega, show (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) by omega,
      show (2 * ((n + 1 : ℕ) : ℤ) - 2) = (2 * n : ℕ) by omega,
      show (2 * ((n + 1 : ℕ) : ℤ) - 1) = (2 * n + 1 : ℕ) by omega,
      zpow_natCast, zpow_natCast, zpow_natCast, qHahn_term_cancel hd2n, hpow6]
  · rw [heven]
    refine div_pos (mul_pos two_pos (sum_pos (fun n hn ↦ ?_) ⟨0, mem_range.mpr hN⟩)) hnorm_pos
    have hnN : n < N := mem_range.mp hn
    have hA_neg : qHahnA q N a b n < 0 := by
      have h12 : 0 < (q ^ ((n : ℤ) - N) - 1) * (1 - a * q ^ n) :=
        mul_pos (sub_pos.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega)))
          (one_sub_mul_pow_pos ha0 ha1 hq0 hq1 n)
      have hratio : 0 < (q ^ ((n : ℤ) - N) - 1) * (1 - a * q ^ n) *
          (1 - a * b * q ^ ((n : ℤ) - 1)) / (1 - a * b * q ^ (2 * (n : ℤ) - 1)) := by
        rcases Nat.eq_zero_or_pos n with rfl | hn1
        · have habq : 1 - a * b * q⁻¹ ≠ 0 := fun h0 ↦ hab (by field_simp [hq_ne] at h0; linarith)
          simp only [Nat.cast_zero, zero_sub, pow_zero, mul_one, mul_zero, _root_.zpow_neg_one]
          rw [mul_div_assoc, div_self habq, mul_one]; simpa using h12
        · exact div_pos (mul_pos h12 (one_sub_mul_zpow_pos hab0 hab1 hq0 hq1 (by omega)))
            (one_sub_mul_zpow_pos hab0 hab1 hq0 hq1 (by omega))
      rw [qHahnA_def, ← div_div, neg_mul, neg_mul, neg_div]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hratio)
        (one_sub_mul_pow_pos hab0 hab1 hq0 hq1 _)
    have hC_neg : qHahnC q N a b (n + 1) < 0 := by
      rw [qHahnC_def, show (((n + 1 : ℕ) : ℤ) - N - 1) = (n : ℤ) - N by omega,
        show n + 1 + N - 1 = n + N by omega, show (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) by omega,
        show (2 * ((n + 1 : ℕ) : ℤ) - 2) = (2 * n : ℕ) by omega,
        show (2 * ((n + 1 : ℕ) : ℤ) - 1) = (2 * n + 1 : ℕ) by omega,
        zpow_natCast, zpow_natCast, zpow_natCast]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha0) (zpow_pos hq0 _))
          (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))))
        (one_sub_mul_pow_pos hab0 hab1 hq0 hq1 _)) (one_sub_mul_pow_pos hb0 hb1 hq0 hq1 _))
        (mul_pos (one_sub_mul_pow_pos hab0 hab1 hq0 hq1 _)
          (one_sub_mul_pow_pos hab0 hab1 hq0 hq1 _))
    have hap_pos : 0 < (q⁻¹ - 1) * (q ^ (-(n : ℤ)) - a * b * q ^ n) := mul_pos
      (sub_pos.mpr ((one_lt_inv₀ hq0).mpr hq1))
      (by linarith [one_le_zpow_neg_nat hq0 hq1 n, one_sub_mul_pow_pos hab0 hab1 hq0 hq1 n])
    exact mul_pos (mul_pos_of_neg_of_neg hA_neg hC_neg) (pow_pos hap_pos _)

end QHahnSystem

section QRacahSystem

/-- Dual parameter `\tilde{d} = a b d⁻¹ q^{-N-1}` for `q`-Racah. -/
def qRacahTd (N : ℕ) (q d a b : ℝ) : ℝ := a * b / (d * q ^ (N + 1))

lemma qRacahTd_def (N : ℕ) (q d a b : ℝ) :
    qRacahTd N q d a b = a * b / (d * q ^ (N + 1)) := by rfl

/-- Birth rate `B(x)` for the `q`-Racah system. -/
def qRacahB (q : ℝ) (N : ℕ) (d a b : ℝ) (x : ℕ) : ℝ :=
  -(1 - a * q ^ x) * (1 - b * q ^ x) * (1 - q ^ ((x : ℤ) - N)) * (1 - d * q ^ x) /
    ((1 - d * q ^ (2 * x)) * (1 - d * q ^ (2 * x + 1)))

lemma qRacahB_def (q : ℝ) (N : ℕ) (d a b : ℝ) (x : ℕ) :
    qRacahB q N d a b x = -(1 - a * q ^ x) * (1 - b * q ^ x) * (1 - q ^ ((x : ℤ) - N)) *
      (1 - d * q ^ x) / ((1 - d * q ^ (2 * x)) * (1 - d * q ^ (2 * x + 1))) := by rfl

/-- Death rate `D(x)` for the `q`-Racah system. -/
def qRacahD (q : ℝ) (N : ℕ) (d a b : ℝ) (x : ℕ) : ℝ :=
  -qRacahTd N q d a b * (1 - a⁻¹ * d * q ^ x) * (1 - b⁻¹ * d * q ^ x) * (1 - d * q ^ (N + x)) *
    (1 - q ^ x) / ((1 - d * q ^ (2 * (x : ℤ) - 1)) * (1 - d * q ^ (2 * x)))

lemma qRacahD_def (q : ℝ) (N : ℕ) (d a b : ℝ) (x : ℕ) :
    qRacahD q N d a b x = -qRacahTd N q d a b * (1 - a⁻¹ * d * q ^ x) * (1 - b⁻¹ * d * q ^ x) *
      (1 - d * q ^ (N + x)) * (1 - q ^ x) /
        ((1 - d * q ^ (2 * (x : ℤ) - 1)) * (1 - d * q ^ (2 * x))) := by rfl

/-- Sinusoidal coordinate `η(x) = (q⁻ˣ - 1)(1 - d qˣ)` for `q`-Racah. -/
def qRacahEta (q d : ℝ) (x : ℕ) : ℝ := (q ^ (-(x : ℤ)) - 1) * (1 - d * q ^ x)

lemma qRacahEta_def (q d : ℝ) (x : ℕ) :
    qRacahEta q d x = (q ^ (-(x : ℤ)) - 1) * (1 - d * q ^ x) := by rfl

@[simp]
lemma qRacahEta_zero (q d : ℝ) : qRacahEta q d 0 = 0 := by simp [qRacahEta_def]

/-- Energy `ℰ(n) = (q⁻ⁿ - 1)(1 - \tilde{d} qⁿ)` for `q`-Racah. -/
def qRacahE (q : ℝ) (N : ℕ) (d a b : ℝ) (n : ℕ) : ℝ :=
  (q ^ (-(n : ℤ)) - 1) * (1 - qRacahTd N q d a b * q ^ n)

lemma qRacahE_def (q : ℝ) (N : ℕ) (d a b : ℝ) (n : ℕ) :
    qRacahE q N d a b n = (q ^ (-(n : ℤ)) - 1) * (1 - qRacahTd N q d a b * q ^ n) := by rfl

/-- Upper recurrence coeff `A_n` for `q`-Racah. -/
def qRacahA (q : ℝ) (N : ℕ) (d a b : ℝ) (n : ℕ) : ℝ :=
  (1 - a * q ^ n) * (1 - b * q ^ n) * (1 - q ^ ((n : ℤ) - N)) *
      (1 - qRacahTd N q d a b * q ^ n) /
    ((1 - qRacahTd N q d a b * q ^ (2 * n)) * (1 - qRacahTd N q d a b * q ^ (2 * n + 1)))

lemma qRacahA_def (q : ℝ) (N : ℕ) (d a b : ℝ) (n : ℕ) :
    qRacahA q N d a b n = (1 - a * q ^ n) * (1 - b * q ^ n) * (1 - q ^ ((n : ℤ) - N)) *
      (1 - qRacahTd N q d a b * q ^ n) /
        ((1 - qRacahTd N q d a b * q ^ (2 * n)) * (1 - qRacahTd N q d a b * q ^ (2 * n + 1))) :=
  by rfl

/-- Lower recurrence coeff `C_n` for `q`-Racah. -/
def qRacahC (q : ℝ) (N : ℕ) (d a b : ℝ) (n : ℕ) : ℝ :=
  d * (1 - a⁻¹ * qRacahTd N q d a b * q ^ n) * (1 - b⁻¹ * qRacahTd N q d a b * q ^ n) *
      (1 - qRacahTd N q d a b * q ^ (n + N)) * (1 - q ^ n) /
    ((1 - qRacahTd N q d a b * q ^ (2 * (n : ℤ) - 1)) *
      (1 - qRacahTd N q d a b * q ^ (2 * n)))

lemma qRacahC_def (q : ℝ) (N : ℕ) (d a b : ℝ) (n : ℕ) :
    qRacahC q N d a b n = d * (1 - a⁻¹ * qRacahTd N q d a b * q ^ n) *
      (1 - b⁻¹ * qRacahTd N q d a b * q ^ n) * (1 - qRacahTd N q d a b * q ^ (n + N)) *
      (1 - q ^ n) / ((1 - qRacahTd N q d a b * q ^ (2 * (n : ℤ) - 1)) *
        (1 - qRacahTd N q d a b * q ^ (2 * n))) := by rfl

/-- `q`-Racah eigenpolynomial `P_n(y)` explicitly expressed as a polynomial in `y = η(x)`. -/
def qRacahP (q : ℝ) (N : ℕ) (d a b : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1),
    (QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k *
        QAnalogue.qPochhammer (qRacahTd N q d a b * q ^ n) q k * q ^ k /
      (QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer a q k * QAnalogue.qPochhammer b q k *
        QAnalogue.qPochhammer (q ^ (-(N : ℤ))) q k)) *
    ∏ j ∈ range k, (1 + d * q ^ (2 * j) - q ^ j * (y + 1 + d))

lemma qRacahP_def (q : ℝ) (N : ℕ) (d a b : ℝ) (n : ℕ) (y : ℝ) :
    qRacahP q N d a b n y = ∑ k ∈ range (n + 1),
      (QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k *
          QAnalogue.qPochhammer (qRacahTd N q d a b * q ^ n) q k * q ^ k /
        (QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer a q k * QAnalogue.qPochhammer b q k *
          QAnalogue.qPochhammer (q ^ (-(N : ℤ))) q k)) *
      ∏ j ∈ range k, (1 + d * q ^ (2 * j) - q ^ j * (y + 1 + d)) := by rfl

/-- Double-commutator polynomial `R₀(H)` for the `q`-Racah system. -/
def qRacahR0 (N : ℕ) (q d a b : ℝ) : ℝ[X] :=
  C ((q - 1) ^ 2 / q) *
    ((X + C (1 + qRacahTd N q d a b)) ^ 2 - C ((q + 2 + q⁻¹) * qRacahTd N q d a b))

lemma qRacahR0_def (N : ℕ) (q d a b : ℝ) : qRacahR0 N q d a b = C ((q - 1) ^ 2 / q) *
    ((X + C (1 + qRacahTd N q d a b)) ^ 2 - C ((q + 2 + q⁻¹) * qRacahTd N q d a b)) := by rfl

/-- Double-commutator polynomial `R₁(H)` for the `q`-Racah system. -/
def qRacahR1 (N : ℕ) (q d a b : ℝ) : ℝ[X] :=
  C ((q - 1) ^ 2 / q) * (X + C (1 + qRacahTd N q d a b))

lemma qRacahR1_def (N : ℕ) (q d a b : ℝ) :
    qRacahR1 N q d a b = C ((q - 1) ^ 2 / q) * (X + C (1 + qRacahTd N q d a b)) := by rfl

/-- Double-commutator polynomial `R_{-1}(H)` for the `q`-Racah system. -/
def qRacahRm1 (q : ℝ) (N : ℕ) (d a b : ℝ) : ℝ[X] :=
  C ((q ^ N - 1) * (a - 1) * (b - 1) * (q - 1) ^ 2 * (q ^ N * d * q ^ 2 - a * b) /
      ((q ^ N) ^ 2 * d * q ^ 3)) +
    C (-(q - 1) ^ 2 *
        (q ^ N * a * b * d + q ^ N * a * d * q + q ^ N * b * d * q - q ^ N * d ^ 2 * q -
          2 * q ^ N * d * q - 2 * a * b * d - a * b + a * d + b * d + d * q) /
        (q ^ N * d * q ^ 2)) * X +
    C ((d + 1) * (q - 1) ^ 2 / q) * X ^ 2

lemma qRacahRm1_def (q : ℝ) (N : ℕ) (d a b : ℝ) :
    qRacahRm1 q N d a b =
      C ((q ^ N - 1) * (a - 1) * (b - 1) * (q - 1) ^ 2 * (q ^ N * d * q ^ 2 - a * b) /
          ((q ^ N) ^ 2 * d * q ^ 3)) +
        C (-(q - 1) ^ 2 *
            (q ^ N * a * b * d + q ^ N * a * d * q + q ^ N * b * d * q - q ^ N * d ^ 2 * q -
              2 * q ^ N * d * q - 2 * a * b * d - a * b + a * d + b * d + d * q) /
            (q ^ N * d * q ^ 2)) * X +
        C ((d + 1) * (q - 1) ^ 2 / q) * X ^ 2 := by rfl

private lemma qRacah_a_lt_one {N : ℕ} {q d a : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hd0 : 0 < d) (hd1 : d < 1) (ha1 : a < q ^ N * d) : a < 1 := by
  have hqN : q ^ N ≤ 1 := pow_le_one₀ hq0.le hq1.le; nlinarith

private lemma qRacahTd_pos {N : ℕ} {q d a b : ℝ}
    (hq0 : 0 < q) (hd0 : 0 < d) (ha0 : 0 < a) (hb0 : 0 < b) : 0 < qRacahTd N q d a b := by
  rw [qRacahTd_def]; exact div_pos (mul_pos ha0 hb0) (mul_pos hd0 (pow_pos hq0 _))

private lemma qRacahTd_lt_inv {N : ℕ} {q d a b : ℝ}
    (hq0 : 0 < q) (hd0 : 0 < d) (ha0 : 0 < a) (ha1 : a < q ^ N * d) (hb1 : b < 1) :
    qRacahTd N q d a b < q⁻¹ := by
  rw [qRacahTd_def, div_lt_iff₀ (mul_pos hd0 (pow_pos hq0 _)), pow_succ]
  have hab : a * b < q ^ N * d := by nlinarith
  have hcancel : q⁻¹ * (d * (q ^ N * q)) = q ^ N * d := by field_simp [hq0.ne']
  linarith

private lemma qRacahTd_ne_one {N : ℕ} {q d a b : ℝ}
    (hq0 : 0 < q) (hd0 : 0 < d) (hab : a * b ≠ d * q ^ (N + 1)) :
    qRacahTd N q d a b ≠ 1 := by
  rw [qRacahTd_def]
  exact fun h1 ↦ hab ((div_eq_one_iff_eq (mul_pos hd0 (pow_pos hq0 _)).ne').mp h1)

/-- Birth-death rate verification for `q`-Racah. -/
theorem qRacah_isBirthDeathRates {N : ℕ} {q d a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hd0 : 0 < d) (hd1 : d < 1)
    (ha0 : 0 < a) (ha1 : a < q ^ N * d) (hb0 : q * d < b) (hb1 : b < 1) :
    IsBirthDeathRates N (qRacahB q N d a b) (qRacahD q N d a b) := by
  have ha_lt1 : a < 1 := qRacah_a_lt_one hq0 hq1 hd0 hd1 ha1
  have hb_pos : 0 < b := lt_trans (mul_pos hq0 hd0) hb0
  have htd_pos : 0 < qRacahTd N q d a b := qRacahTd_pos hq0 hd0 ha0 hb_pos
  rw [isBirthDeathRates_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx1 hxN ↦ ?_, by simp [qRacahD_def], by simp [qRacahB_def]⟩
  · rw [qRacahB_def]
    have hqN : 1 - q ^ ((x : ℤ) - N) < 0 := sub_neg.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega))
    have h12 := mul_pos (one_sub_mul_pow_pos ha0 ha_lt1 hq0 hq1 x)
      (one_sub_mul_pow_pos hb_pos hb1 hq0 hq1 x)
    have hnum : 0 < -(1 - a * q ^ x) * (1 - b * q ^ x) * (1 - q ^ ((x : ℤ) - N)) *
        (1 - d * q ^ x) := by
      nlinarith [mul_pos (neg_pos.mpr hqN) (one_sub_mul_pow_pos hd0 hd1 hq0 hq1 x)]
    exact div_pos hnum (mul_pos (one_sub_mul_pow_pos hd0 hd1 hq0 hq1 (2 * x))
      (one_sub_mul_pow_pos hd0 hd1 hq0 hq1 (2 * x + 1)))
  · rw [qRacahD_def]
    have hqx_le : q ^ x ≤ q := by
      simpa only [pow_one] using pow_le_pow_of_le_one hq0.le hq1.le hx1
    have hqN_le : q ^ N ≤ q ^ x := pow_le_pow_of_le_one hq0.le hq1.le hxN
    have h1 : 1 - a⁻¹ * d * q ^ x < 0 := by
      rw [sub_neg, mul_assoc, inv_mul_eq_div, one_lt_div ha0]
      exact ha1.trans_le ((mul_le_mul_of_nonneg_right hqN_le hd0.le).trans_eq (mul_comm _ _))
    have h2 : 0 < 1 - b⁻¹ * d * q ^ x := by
      rw [sub_pos, mul_assoc, inv_mul_eq_div, div_lt_one hb_pos]
      exact (mul_le_mul_of_nonneg_left hqx_le hd0.le).trans_lt (by linarith)
    have h4 : 0 < 1 - q ^ x := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))
    have hp1 := mul_pos htd_pos (neg_pos.mpr h1)
    have hp2 := mul_pos (mul_pos h2 (one_sub_mul_pow_pos hd0 hd1 hq0 hq1 (N + x))) h4
    exact div_pos (by nlinarith) (mul_pos (one_sub_mul_zpow_pos hd0 hd1 hq0 hq1 (by omega))
      (one_sub_mul_pow_pos hd0 hd1 hq0 hq1 (2 * x)))

/-- Distinctness of `q`-Racah energy eigenvalues `ℰ(n)`. -/
theorem qRacahE_inj {N : ℕ} {q d a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hd0 : 0 < d) (ha0 : 0 < a) (ha1 : a < q ^ N * d) (hb1 : b < 1)
    {m n : ℕ} (hmn : m ≠ n) :
    qRacahE q N d a b m ≠ qRacahE q N d a b n := by
  rw [qRacahE_def, qRacahE_def]
  exact q_E_inj_core hq0 hq1 (qRacahTd_lt_inv hq0 hd0 ha0 ha1 hb1) hmn

/-- Normalization `qRacahP q N d a b n 0 = 1`. -/
@[simp]
theorem qRacahP_zero_arg (q : ℝ) (N : ℕ) (d a b : ℝ) (n : ℕ) :
    qRacahP q N d a b n 0 = 1 := by
  rw [qRacahP_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hk0)) (by simp), mul_zero]
  · simp

/-- Normalization `P_n(η(0)) = 1` for `q`-Racah. -/
theorem qRacahP_eta_zero (q : ℝ) (N : ℕ) (d a b : ℝ) (n : ℕ) :
    qRacahP q N d a b n (qRacahEta q d 0) = 1 := by
  rw [qRacahEta_zero, qRacahP_zero_arg]

private def qRacahBGen (q : ℝ) (N : ℕ) (a b dv : ℝ) (x : ℕ) : ℝ :=
  -(1 - a * q ^ x) * (1 - b * q ^ x) * (1 - q ^ ((x : ℤ) - N)) * (1 - dv * q ^ x) /
    ((1 - dv * q ^ (2 * x)) * (1 - dv * q ^ (2 * x + 1)))

private def qRacahDGen (q : ℝ) (N : ℕ) (a b dv tdv : ℝ) (x : ℕ) : ℝ :=
  -tdv * (1 - a⁻¹ * dv * q ^ x) * (1 - b⁻¹ * dv * q ^ x) * (1 - dv * q ^ (N + x)) *
    (1 - q ^ x) / ((1 - dv * q ^ (2 * (x : ℤ) - 1)) * (1 - dv * q ^ (2 * x)))

private def qRacahCoeffGen (q : ℝ) (N : ℕ) (a b tdv : ℝ) (n k : ℕ) : ℝ :=
  QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k * QAnalogue.qPochhammer (tdv * q ^ n) q k * q ^ k /
    (QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer a q k * QAnalogue.qPochhammer b q k *
      QAnalogue.qPochhammer (q ^ (-(N : ℤ))) q k)

private abbrev qRacahPhi (q dv : ℝ) (k x : ℕ) : ℝ :=
  QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q k * QAnalogue.qPochhammer (dv * q ^ x) q k

private def qRacahGenPoly (q : ℝ) (N : ℕ) (a b dv tdv : ℝ) (m y : ℕ) : ℝ :=
  ∑ k ∈ range (m + 1), qRacahCoeffGen q N a b tdv m k * qRacahPhi q dv k y

private lemma qRacahP_eta_eq {q : ℝ} (hq : q ≠ 0) (N : ℕ) (d a b : ℝ) (n x : ℕ) :
    qRacahP q N d a b n (qRacahEta q d x) =
      qRacahGenPoly q N a b d (qRacahTd N q d a b) n x := by
  rw [qRacahP_def, qRacahGenPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [qRacahCoeffGen, qRacahPhi]; congr 1
  rw [QAnalogue.qPochhammer_def, QAnalogue.qPochhammer_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [qRacahEta_def, q_zpow_neg_nat, mul_comm 2 j, pow_mul]; field_simp [pow_ne_zero x hq]; ring

private noncomputable def qRacahDiffOpGen (q : ℝ) (N : ℕ) (a b dv tdv : ℝ) :
    (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun f x :=
    qRacahBGen q N a b dv x * (f x - f (x + 1)) +
      qRacahDGen q N a b dv tdv x * (f x - f (x - 1))
  map_add' f g := by ext x; simp only [Pi.add_apply]; ring
  map_smul' r f := by ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma qRacahGen_diff_alg (q u M K a b dv tdv : ℝ)
    (hq : q ≠ 0) (hu : u ≠ 0) (hM : M ≠ 0) (hK : K ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hdv : dv ≠ 0)
    (htdv : tdv = a * b / (dv * M * q)) (hdu2 : 1 - dv * u ^ 2 ≠ 0) :
    -(1 - a * u) * (1 - b * u) * (1 - u * M⁻¹) * (1 - dv * u * K) * (1 - K * q) *
          (u⁻¹ * q⁻¹) / (1 - dv * u ^ 2) +
        -tdv * (1 - a⁻¹ * dv * u) * (1 - b⁻¹ * dv * u) * (1 - dv * (M * u)) * (1 - K * q) *
          (1 - u⁻¹ * K) / (1 - dv * u ^ 2) =
      (q⁻¹ * K⁻¹ - 1) * (1 - tdv * (K * q)) * (1 - u⁻¹ * K) * (1 - dv * u * K) +
        -(q⁻¹ * K⁻¹) * (1 - K * q) * (1 - a * K) * (1 - b * K) * (1 - K * M⁻¹) := by
  rw [htdv, ← add_div, div_eq_iff hdu2]
  field_simp [hq, hu, hM, hK, ha, hb, hdv]; ring

private lemma qRacahGen_basis_step_pos {N : ℕ} {q a b dv tdv : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (hb0 : 0 < b)
    (hdv0 : 0 < dv) (hdv_lt : dv < q⁻¹) (htdv : tdv = a * b / (dv * q ^ (N + 1)))
    {r x : ℕ} (hx1 : 1 ≤ x) :
    qRacahBGen q N a b dv x * (qRacahPhi q dv (r + 1) x - qRacahPhi q dv (r + 1) (x + 1)) +
        qRacahDGen q N a b dv tdv x *
          (qRacahPhi q dv (r + 1) x - qRacahPhi q dv (r + 1) (x - 1)) =
      (q ^ (-((r + 1 : ℕ) : ℤ)) - 1) * (1 - tdv * q ^ (r + 1)) * qRacahPhi q dv (r + 1) x +
        -q ^ (-((r + 1 : ℕ) : ℤ)) * (1 - q ^ (r + 1)) * (1 - a * q ^ r) * (1 - b * q ^ r) *
          (1 - q ^ (((r + 1 : ℕ) : ℤ) - 1 - N)) * qRacahPhi q dv r x := by
  have hq_ne : q ≠ 0 := hq0.ne'
  have hu_ne : q ^ x ≠ 0 := pow_ne_zero x hq_ne
  have hd_2x1 : 1 - dv * q ^ (2 * (x : ℤ) - 1) ≠ 0 :=
    (one_sub_mul_zpow_pos_of_lt_inv hdv0 hdv_lt hq0 hq1 (by omega)).ne'
  have hd_2xp1 : 1 - dv * q ^ (2 * x + 1) ≠ 0 :=
    (one_sub_mul_pow_pos_of_lt_inv hdv0 hdv_lt hq0 hq1 (by omega)).ne'
  set Pq := QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q r
  set Pq1 := QAnalogue.qPochhammer (q ^ (-(x : ℤ)) * q) q r
  set Pd := QAnalogue.qPochhammer (dv * q ^ x) q r
  set Pd1 := QAnalogue.qPochhammer (dv * q ^ x * q) q r
  have hqxr := QAnalogue.qPochhammer_succ_right (q ^ (-(x : ℤ))) q r
  have hqxr' := QAnalogue.qPochhammer_succ_left (q ^ (-(x : ℤ))) q r
  have hdr := QAnalogue.qPochhammer_succ_right (dv * q ^ x) q r
  have hdr' := QAnalogue.qPochhammer_succ_left (dv * q ^ x) q r
  have hp3 : q ^ (-(x : ℤ) - 1) = (q ^ x)⁻¹ * q⁻¹ := by
    rw [show (-(x : ℤ) - 1) = -(x : ℤ) + -1 by omega, zpow_add₀ hq_ne, q_zpow_neg_nat]; simp
  have hp8 := q_zpow_two_sub_one hq_ne x
  have hp12 : q ^ (2 * x) = (q ^ x) ^ 2 := by rw [mul_comm 2 x, pow_mul]
  have hB_eq :
      qRacahBGen q N a b dv x * (qRacahPhi q dv (r + 1) x - qRacahPhi q dv (r + 1) (x + 1)) =
        Pq * Pd * (-(1 - a * q ^ x) * (1 - b * q ^ x) * (1 - q ^ ((x : ℤ) - N)) *
          (1 - dv * q ^ x * q ^ r) * (1 - q ^ (r + 1)) * q ^ (-(x : ℤ) - 1) /
          (1 - dv * q ^ (2 * x))) := by
    have hd_step : (1 - dv * q ^ x) * Pd1 = Pd * (1 - dv * q ^ x * q ^ r) := by rw [← hdr', hdr]
    have hpoly : (1 - q ^ (-(x : ℤ)) * q ^ r) * (1 - dv * q ^ x) -
        (1 - q ^ (-((x + 1 : ℕ) : ℤ))) * (1 - dv * q ^ x * q * q ^ r) =
        (1 - q ^ (r + 1)) * q ^ (-(x : ℤ) - 1) * (1 - dv * q ^ (2 * x + 1)) := by
      rw [q_zpow_neg_nat, q_zpow_neg_succ, hp3, pow_succ,
        show q ^ (2 * x + 1) = (q ^ x) ^ 2 * q by rw [pow_succ, hp12]]
      field_simp [hq_ne, hu_ne]; ring
    have hdiffB : qRacahPhi q dv (r + 1) x - qRacahPhi q dv (r + 1) (x + 1) =
        Pq * Pd1 * ((1 - q ^ (r + 1)) * q ^ (-(x : ℤ) - 1) * (1 - dv * q ^ (2 * x + 1))) := by
      dsimp only [qRacahPhi]
      rw [hqxr, hdr', QAnalogue.qPochhammer_succ_left (q ^ (-((x + 1 : ℕ) : ℤ))),
        show q ^ (-((x + 1 : ℕ) : ℤ)) * q = q ^ (-(x : ℤ)) by
          rw [← zpow_add_one₀ hq_ne]; congr 1; omega,
        show dv * q ^ (x + 1) = dv * q ^ x * q by rw [pow_succ]; ring,
        QAnalogue.qPochhammer_succ_right (dv * q ^ x * q), ← hpoly]; ring
    rw [hdiffB, qRacahBGen]
    calc _ = Pq * ((1 - dv * q ^ x) * Pd1) *
            (-(1 - a * q ^ x) * (1 - b * q ^ x) * (1 - q ^ ((x : ℤ) - N)) *
              (1 - q ^ (r + 1)) * q ^ (-(x : ℤ) - 1) * (1 - dv * q ^ (2 * x + 1)) /
              ((1 - dv * q ^ (2 * x)) * (1 - dv * q ^ (2 * x + 1)))) := by ring
      _ = _ := by rw [hd_step, mul_div_mul_right _ _ hd_2xp1]; ring
  have hD_eq :
      qRacahDGen q N a b dv tdv x * (qRacahPhi q dv (r + 1) x - qRacahPhi q dv (r + 1) (x - 1)) =
        Pq * Pd * (-tdv * (1 - a⁻¹ * dv * q ^ x) * (1 - b⁻¹ * dv * q ^ x) *
          (1 - dv * q ^ (N + x)) * (1 - q ^ (r + 1)) * (1 - q ^ (-(x : ℤ)) * q ^ r) /
          (1 - dv * q ^ (2 * x))) := by
    have hq_step : (1 - q ^ (-(x : ℤ))) * Pq1 = Pq * (1 - q ^ (-(x : ℤ)) * q ^ r) := by
      rw [← hqxr', hqxr]
    have hqm : q ^ (x - 1) = q ^ x * q⁻¹ := by
      rw [← div_eq_mul_inv, eq_div_iff hq_ne, ← pow_succ, Nat.sub_add_cancel hx1]
    have hpoly_d : (1 - q ^ x) * ((1 - q ^ (-(x : ℤ))) * (1 - dv * q ^ x * q ^ r) -
        (1 - q ^ (-(x : ℤ)) * q * q ^ r) * (1 - dv * q ^ (x - 1))) =
        (1 - q ^ (-(x : ℤ))) * (1 - q ^ (r + 1)) * (1 - dv * q ^ (2 * (x : ℤ) - 1)) := by
      rw [q_zpow_neg_nat, hqm, hp8, pow_succ']; field_simp [hq_ne, hu_ne]; ring
    dsimp only [qRacahPhi]
    rw [hqxr', hdr, show q ^ (-((x - 1 : ℕ) : ℤ)) = q ^ (-(x : ℤ)) * q by
        rw [← zpow_add_one₀ hq_ne]; congr 1; omega,
      QAnalogue.qPochhammer_succ_right (q ^ (-(x : ℤ)) * q),
      QAnalogue.qPochhammer_succ_left (dv * q ^ (x - 1)),
      show dv * q ^ (x - 1) * q = dv * q ^ x by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hx1],
      qRacahDGen]
    set cD := -tdv * (1 - a⁻¹ * dv * q ^ x) * (1 - b⁻¹ * dv * q ^ x) * (1 - dv * q ^ (N + x))
    calc _ = Pd * Pq1 * (cD * ((1 - q ^ x) * ((1 - q ^ (-(x : ℤ))) * (1 - dv * q ^ x * q ^ r) -
          (1 - q ^ (-(x : ℤ)) * q * q ^ r) * (1 - dv * q ^ (x - 1)))) /
            ((1 - dv * q ^ (2 * (x : ℤ) - 1)) * (1 - dv * q ^ (2 * x)))) := by ring
      _ = Pd * ((1 - q ^ (-(x : ℤ))) * Pq1) * (cD * (1 - q ^ (r + 1)) *
            (1 - dv * q ^ (2 * (x : ℤ) - 1)) /
            ((1 - dv * q ^ (2 * x)) * (1 - dv * q ^ (2 * (x : ℤ) - 1)))) := by rw [hpoly_d]; ring
      _ = _ := by rw [hq_step, mul_div_mul_right _ _ hd_2x1]; ring
  have hfactor : ∀ A B C D : ℝ,
      A * (Pq * B * (Pd * C)) + D * (Pq * Pd) = Pq * Pd * (A * B * C + D) := fun _ _ _ _ ↦ by ring
  dsimp only [qRacahPhi]
  rw [hB_eq, hD_eq, hqxr, hdr, ← mul_add, hfactor]; congr 1
  have hdu2 : 1 - dv * (q ^ x) ^ 2 ≠ 0 :=
    hp12 ▸ (one_sub_mul_pow_pos_of_lt_inv hdv0 hdv_lt hq0 hq1 (by omega)).ne'
  rw [q_zpow_neg_nat, hp3, hp12, q_zpow_sub_nat hq_ne, pow_add q N x, q_zpow_neg_succ q r,
    pow_succ q r, show q ^ (((r + 1 : ℕ) : ℤ) - 1 - N) = q ^ r * (q ^ N)⁻¹ by
      rw [show (((r + 1 : ℕ) : ℤ) - 1 - N) = (r : ℤ) - N by omega, q_zpow_sub_nat hq_ne]]
  exact qRacahGen_diff_alg q (q ^ x) (q ^ N) (q ^ r) a b dv tdv hq_ne hu_ne
    (pow_pos hq0 N).ne' (pow_pos hq0 r).ne' ha0.ne' hb0.ne' hdv0.ne'
    (by rw [htdv, pow_succ]; ring) hdu2

private lemma qRacahGen_basis_step {N : ℕ} {q a b dv tdv : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (hb0 : 0 < b)
    (hdv0 : 0 < dv) (hdv_lt : dv < q⁻¹) (hdv_ne : dv ≠ 1)
    (htdv : tdv = a * b / (dv * q ^ (N + 1))) {k : ℕ} (hk : 1 ≤ k) :
    qRacahDiffOpGen q N a b dv tdv (qRacahPhi q dv k) =
      ((q ^ (-(k : ℤ)) - 1) * (1 - tdv * q ^ k)) • qRacahPhi q dv k +
        (-q ^ (-(k : ℤ)) * (1 - q ^ k) * (1 - a * q ^ (k - 1)) * (1 - b * q ^ (k - 1)) *
            (1 - q ^ ((k : ℤ) - 1 - N))) • qRacahPhi q dv (k - 1) := by
  ext x
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel, qRacahDiffOpGen, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases Nat.eq_zero_or_pos x with rfl | hx1
  · have hq_ne : q ≠ 0 := hq0.ne'
    rw [show qRacahDGen q N a b dv tdv 0 = 0 by simp [qRacahDGen], zero_mul, add_zero]
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · dsimp only [qRacahPhi]; rw [qRacahBGen]
      simp only [QAnalogue.qPochhammer_one, QAnalogue.qPochhammer_zero, Nat.cast_zero,
        zero_add, neg_zero, zpow_zero, sub_self, zero_mul, pow_zero, mul_one, zero_sub, pow_one]
      have hdv1_ne : 1 - dv ≠ 0 := sub_ne_zero.mpr hdv_ne.symm
      have hdvq_ne : 1 - dv * q ≠ 0 := by
        simpa only [pow_one] using (one_sub_mul_pow_pos_of_lt_inv hdv0 hdv_lt hq0 hq1 le_rfl).ne'
      rw [q_zpow_neg_nat, show q ^ (-((1 : ℕ) : ℤ)) = q⁻¹ by simp,
        show (((1 : ℕ) : ℤ) - 1 - N) = -(N : ℤ) by omega, q_zpow_neg_nat]
      field_simp [hq_ne, hdv1_ne, hdvq_ne]; ring
    · dsimp only [qRacahPhi]
      rw [qPochhammer_zpow_neg_eq_zero hq_ne (m := 0) (k := r + 1) (by omega),
        qPochhammer_zpow_neg_eq_zero hq_ne (m := 0) (k := r) hr1,
        qPochhammer_zpow_neg_eq_zero hq_ne (m := 1) (k := r + 1) (by omega)]; simp
  · exact qRacahGen_basis_step_pos hq0 hq1 ha0 hb0 hdv0 hdv_lt htdv hx1

private lemma qRacahGen_eigen {N : ℕ} {q a b dv tdv : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hdv0 : 0 < dv) (hdv_lt : dv < q⁻¹) (hdv_ne : dv ≠ 1)
    (htdv : tdv = a * b / (dv * q ^ (N + 1))) {m : ℕ} (hm : m ≤ N) (t : ℕ) :
    qRacahBGen q N a b dv t *
        (qRacahGenPoly q N a b dv tdv m t - qRacahGenPoly q N a b dv tdv m (t + 1)) +
      qRacahDGen q N a b dv tdv t *
        (qRacahGenPoly q N a b dv tdv m t - qRacahGenPoly q N a b dv tdv m (t - 1)) =
      (q ^ (-(m : ℤ)) - 1) * (1 - tdv * q ^ m) * qRacahGenPoly q N a b dv tdv m t := by
  let eig : ℕ → ℝ := fun k ↦ (q ^ (-(k : ℤ)) - 1) * (1 - tdv * q ^ k)
  let sub : ℕ → ℝ := fun k ↦
    -q ^ (-(k : ℤ)) * (1 - q ^ k) * (1 - a * q ^ (k - 1)) * (1 - b * q ^ (k - 1)) *
      (1 - q ^ ((k : ℤ) - 1 - N))
  let c : ℕ → ℝ := qRacahCoeffGen q N a b tdv m
  have h0 : qRacahDiffOpGen q N a b dv tdv (qRacahPhi q dv 0) = eig 0 • qRacahPhi q dv 0 := by
    ext y; simp [qRacahDiffOpGen, eig, qRacahPhi]
  have hstep : ∀ k, 1 ≤ k → k ≤ m →
      qRacahDiffOpGen q N a b dv tdv (qRacahPhi q dv k) =
        eig k • qRacahPhi q dv k + sub k • qRacahPhi q dv (k - 1) :=
    fun k hk _ ↦ qRacahGen_basis_step hq0 hq1 ha0 hb0 hdv0 hdv_lt hdv_ne htdv hk
  have hrec : ∀ k, k < m → c k * eig k + c (k + 1) * sub (k + 1) = c k * eig m := by
    intro k hkm; have hq_ne : q ≠ 0 := hq0.ne'
    let D := (1 - q ^ (k + 1)) * (1 - a * q ^ k) * (1 - b * q ^ k) *
      (1 - q ^ (((k + 1 : ℕ) : ℤ) - 1 - N))
    have hD_ne : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq1 (by omega)).ne')
      (one_sub_mul_pow_pos ha0 ha1 hq0 hq1 k).ne') (one_sub_mul_pow_pos hb0 hb1 hq0 hq1 k).ne')
      (sub_ne_zero.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega)).ne)
    have hpN : q ^ (-(N : ℤ)) * q ^ k = q ^ (((k + 1 : ℕ) : ℤ) - 1 - N) := by
      rw [← zpow_natCast, ← zpow_add₀ hq_ne]; congr 1; omega
    have hc_step : c (k + 1) =
        c k * ((1 - (q ^ m)⁻¹ * q ^ k) * (1 - tdv * q ^ m * q ^ k) * q / D) := by
      dsimp only [c, qRacahCoeffGen, D]
      rw [QAnalogue.qPochhammer_succ_right _ q k, QAnalogue.qPochhammer_succ_right _ q k,
        QAnalogue.qPochhammer_succ_right q q k, QAnalogue.qPochhammer_succ_right a q k,
        QAnalogue.qPochhammer_succ_right b q k,
        QAnalogue.qPochhammer_succ_right (q ^ (-(N : ℤ))) q k, hpN,
        show 1 - q * q ^ k = 1 - q ^ (k + 1) by rw [pow_succ'], pow_succ, q_zpow_neg_nat,
        div_mul_div_comm]
      congr 1 <;> ring
    dsimp only [eig]; rw [q_zpow_neg_nat, q_zpow_neg_nat]
    exact q_hrec_step hq_ne hD_ne hc_step (by dsimp only [sub, D]; rw [Nat.add_sub_cancel]; ring)
  have heval := congr_fun (Hypergeometric.map_sum_eq_smul_of_bidiagonal
    (qRacahDiffOpGen q N a b dv tdv) (qRacahPhi q dv) eig sub c m h0 hstep hrec) t
  simpa only [qRacahDiffOpGen, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, eig, c, qRacahGenPoly] using heval

/-- Difference equation for `q`-Racah polynomials via `qRacahGen_eigen` at `(d, td)`. -/
theorem qRacah_diff {N : ℕ} {q d a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hd0 : 0 < d) (hd1 : d < 1) (ha0 : 0 < a) (ha1 : a < q ^ N * d)
    (hb0 : q * d < b) (hb1 : b < 1) {n x : ℕ} (hn : n ≤ N) :
    qRacahB q N d a b x *
        (qRacahP q N d a b n (qRacahEta q d x) - qRacahP q N d a b n (qRacahEta q d (x + 1))) +
      qRacahD q N d a b x *
        (qRacahP q N d a b n (qRacahEta q d x) - qRacahP q N d a b n (qRacahEta q d (x - 1))) =
      qRacahE q N d a b n * qRacahP q N d a b n (qRacahEta q d x) := by
  have hgen := qRacahGen_eigen (N := N) hq0 hq1 ha0 (qRacah_a_lt_one hq0 hq1 hd0 hd1 ha1)
    (lt_trans (mul_pos hq0 hd0) hb0) hb1 hd0 (hd1.trans ((one_lt_inv₀ hq0).mpr hq1))
    hd1.ne (qRacahTd_def N q d a b) hn x
  simpa only [qRacahBGen, qRacahB_def, qRacahDGen, qRacahD_def, qRacahP_eta_eq hq0.ne',
    qRacahE_def] using hgen

/-- Three-term recurrence for `q`-Racah polynomials via self-duality `(td, d)`. -/
theorem qRacah_threeTerm {N : ℕ} {q d a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hd0 : 0 < d) (hd1 : d < 1) (ha0 : 0 < a) (ha1 : a < q ^ N * d)
    (hb0 : q * d < b) (hb1 : b < 1) (hab : a * b ≠ d * q ^ (N + 1))
    {n x : ℕ} (hn : n ≤ N) (hx : x ≤ N) :
    qRacahEta q d x * qRacahP q N d a b n (qRacahEta q d x) =
      qRacahA q N d a b n * (qRacahP q N d a b (n + 1) (qRacahEta q d x) -
        qRacahP q N d a b n (qRacahEta q d x)) +
      qRacahC q N d a b n * (qRacahP q N d a b (n - 1) (qRacahEta q d x) -
        qRacahP q N d a b n (qRacahEta q d x)) := by
  have ha_lt1 : a < 1 := qRacah_a_lt_one hq0 hq1 hd0 hd1 ha1
  have hb_pos : 0 < b := lt_trans (mul_pos hq0 hd0) hb0
  have hd_eq : d = a * b / (qRacahTd N q d a b * q ^ (N + 1)) := by
    rw [qRacahTd_def]; field_simp [hq0.ne', hd0.ne', ha0.ne', hb_pos.ne']
  have hgen := qRacahGen_eigen (N := N) hq0 hq1 ha0 ha_lt1 hb_pos hb1
    (qRacahTd_pos hq0 hd0 ha0 hb_pos) (qRacahTd_lt_inv hq0 hd0 ha0 ha1 hb1)
    (qRacahTd_ne_one hq0 hd0 hab) hd_eq hx n
  have hS_symm : ∀ m ≤ N, qRacahGenPoly q N a b (qRacahTd N q d a b) d x m =
      qRacahP q N d a b m (qRacahEta q d x) := fun m hm ↦ by
    rw [qRacahP_eta_eq hq0.ne', qRacahGenPoly, qRacahGenPoly,
      sum_range_subset_eq hx _ fun k hxk ↦ by
        dsimp only [qRacahCoeffGen]; rw [qPochhammer_zpow_neg_eq_zero hq0.ne' hxk]; simp,
      sum_range_subset_eq hm _ fun k hmk ↦ by
        dsimp only [qRacahCoeffGen]; rw [qPochhammer_zpow_neg_eq_zero hq0.ne' hmk]; simp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [qRacahCoeffGen]; ring
  have hA_eq : qRacahBGen q N a b (qRacahTd N q d a b) n = -qRacahA q N d a b n := by
    rw [qRacahBGen, qRacahA_def]; ring
  have hC_eq : qRacahDGen q N a b (qRacahTd N q d a b) d n = -qRacahC q N d a b n := by
    rw [qRacahDGen, qRacahC_def, Nat.add_comm N n]; ring
  rw [hA_eq, hC_eq, hS_symm n hn, hS_symm (n - 1) (Nat.le_trans (Nat.sub_le n 1) hn),
    ← qRacahEta_def q d x] at hgen
  rcases eq_or_lt_of_le hn with rfl | hn_lt
  · simp [qRacahA_def] at hgen ⊢; linear_combination -hgen
  · rw [hS_symm (n + 1) hn_lt] at hgen; linear_combination -hgen

private lemma qRacah_hR_diag_alg (q u M d a b : ℝ) (hq : q ≠ 0) (hu : u ≠ 0) (hM : M ≠ 0)
    (hd : d ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : 1 - a * b / (d * (M * q)) * (u ^ 2 * q⁻¹) ≠ 0)
    (h2 : 1 - a * b / (d * (M * q)) * u ^ 2 ≠ 0)
    (h3 : 1 - a * b / (d * (M * q)) * (u ^ 2 * q) ≠ 0) :
    ((q - 1) ^ 2 / q *
          (((u⁻¹ - 1) * (1 - a * b / (d * (M * q)) * u) + (1 + a * b / (d * (M * q)))) ^ 2 -
            (q + 2 + q⁻¹) * (a * b / (d * (M * q))))) *
        (-((1 - a * u) * (1 - b * u) * (1 - u * M⁻¹) * (1 - a * b / (d * (M * q)) * u) /
            ((1 - a * b / (d * (M * q)) * u ^ 2) * (1 - a * b / (d * (M * q)) * (u ^ 2 * q))) +
          d * (1 - a⁻¹ * (a * b / (d * (M * q))) * u) *
              (1 - b⁻¹ * (a * b / (d * (M * q))) * u) *
              (1 - a * b / (d * (M * q)) * (u * M)) * (1 - u) /
            ((1 - a * b / (d * (M * q)) * (u ^ 2 * q⁻¹)) *
              (1 - a * b / (d * (M * q)) * u ^ 2)))) =
      -((M - 1) * (a - 1) * (b - 1) * (q - 1) ^ 2 * (M * d * q ^ 2 - a * b) /
            (M ^ 2 * d * q ^ 3) +
          -(q - 1) ^ 2 *
              (M * a * b * d + M * a * d * q + M * b * d * q - M * d ^ 2 * q - 2 * M * d * q -
                2 * a * b * d - a * b + a * d + b * d + d * q) / (M * d * q ^ 2) *
            ((u⁻¹ - 1) * (1 - a * b / (d * (M * q)) * u)) +
          (d + 1) * (q - 1) ^ 2 / q *
            ((u⁻¹ - 1) * (1 - a * b / (d * (M * q)) * u)) ^ 2) := by
  set td := a * b / (d * (M * q))
  have hR0 : (q - 1) ^ 2 / q * (((u⁻¹ - 1) * (1 - td * u) + (1 + td)) ^ 2 - (q + 2 + q⁻¹) * td) =
      ((q - 1) ^ 2 / q * u⁻¹ ^ 2) * ((1 - td * (u ^ 2 * q⁻¹)) * (1 - td * (u ^ 2 * q))) := by
    field_simp [hq, hu]; ring
  rw [hR0, mul_neg, mul_assoc, mul_add_div_cancel_outer h1 h3, neg_inj]
  apply mul_right_cancel₀ h2; rw [mul_assoc, div_mul_cancel₀ _ h2]
  dsimp only [td]; field_simp [hq, hu, hM, hd, ha, hb]; ring

private lemma qRacah_hR_diag {N : ℕ} {q d a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hd0 : 0 < d) (ha0 : 0 < a) (ha1 : a < q ^ N * d)
    (hb0 : 0 < b) (hb1 : b < 1) (hab : a * b ≠ d * q ^ (N + 1)) (n : ℕ) :
    (qRacahR0 N q d a b).eval (qRacahE q N d a b n) *
        (-(qRacahA q N d a b n + qRacahC q N d a b n)) =
      -(qRacahRm1 q N d a b).eval (qRacahE q N d a b n) := by
  have hq_ne : q ≠ 0 := hq0.ne'
  have htd_pos := qRacahTd_pos (N := N) hq0 hd0 ha0 hb0
  have htd_lt := qRacahTd_lt_inv (N := N) hq0 hd0 ha0 ha1 hb1
  have htd_ne := qRacahTd_ne_one (N := N) hq0 hd0 hab
  rw [qRacahR0_def, qRacahRm1_def, qRacahE_def, qRacahA_def, qRacahC_def]
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · have h1_ne : 1 - qRacahTd N q d a b ≠ 0 := sub_ne_zero.mpr htd_ne.symm
    have hq_td : 1 - qRacahTd N q d a b * q ≠ 0 := by
      simpa only [pow_one] using (one_sub_mul_pow_pos_of_lt_inv htd_pos htd_lt hq0 hq1 le_rfl).ne'
    have hcancel :
        (q - 1) ^ 2 / q *
            ((1 + qRacahTd N q d a b) ^ 2 - (q + 2 + q⁻¹) * qRacahTd N q d a b) *
            -((1 - a) * (1 - b) * (1 - q ^ (-(N : ℤ))) * (1 - qRacahTd N q d a b) /
              ((1 - qRacahTd N q d a b) * (1 - qRacahTd N q d a b * q))) =
          -((q - 1) ^ 2 / q * (1 - qRacahTd N q d a b * q⁻¹) *
            (1 - a) * (1 - b) * (1 - q ^ (-(N : ℤ)))) := by
      rw [mul_neg, neg_inj, mul_div_assoc', div_eq_iff (mul_ne_zero h1_ne hq_td)]
      field_simp [hq_ne]; ring
    simp only [Nat.cast_zero, neg_zero, zpow_zero, sub_self, zero_mul, zero_sub, pow_zero,
      mul_one, mul_zero, zero_div, add_zero, zero_add, pow_one, zero_pow two_ne_zero]
    rw [hcancel, qRacahTd_def, q_zpow_neg_nat, pow_succ q N]
    field_simp [hq_ne, pow_ne_zero N hq_ne, hd0.ne']; ring
  · have hp8 := q_zpow_two_sub_one hq_ne n
    have hp12 : q ^ (2 * n) = (q ^ n) ^ 2 := by rw [mul_comm 2 n, pow_mul]
    have hp13 : q ^ (2 * n + 1) = (q ^ n) ^ 2 * q := by rw [pow_succ, hp12]
    have h1 : 1 - qRacahTd N q d a b * ((q ^ n) ^ 2 * q⁻¹) ≠ 0 :=
      hp8 ▸ (one_sub_mul_zpow_pos_of_lt_inv htd_pos htd_lt hq0 hq1 (by omega)).ne'
    have h2 : 1 - qRacahTd N q d a b * (q ^ n) ^ 2 ≠ 0 :=
      hp12 ▸ (one_sub_mul_pow_pos_of_lt_inv htd_pos htd_lt hq0 hq1 (by omega)).ne'
    have h3 : 1 - qRacahTd N q d a b * ((q ^ n) ^ 2 * q) ≠ 0 :=
      hp13 ▸ (one_sub_mul_pow_pos_of_lt_inv htd_pos htd_lt hq0 hq1 (by omega)).ne'
    rw [qRacahTd_def, pow_succ q N] at h1 h2 h3 ⊢
    rw [q_zpow_neg_nat, q_zpow_sub_nat hq_ne, hp13, hp12, pow_add, hp8]
    exact qRacah_hR_diag_alg q (q ^ n) (q ^ N) d a b hq_ne (pow_ne_zero n hq_ne)
      (pow_ne_zero N hq_ne) hd0.ne' ha0.ne' hb0.ne' h1 h2 h3

/-- Spectral, closure, and Krylov moments for `q`-Racah. -/
theorem qRacah_system_moments {N : ℕ} (hN : 1 ≤ N) {q d a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hd0 : 0 < d) (hd1 : d < 1)
    (ha0 : 0 < a) (ha1 : a < q ^ N * d) (hb0 : q * d < b) (hb1 : b < 1)
    (hab : a * b ≠ d * q ^ (N + 1)) :
    let td := qRacahTd N q d a b
    let B := qRacahB q N d a b
    let D := qRacahD q N d a b
    let η := qRacahEta q d
    let E := qRacahE q N d a b
    let H := birthDeathHam N B D
    let ηMat := realDiagOp fun x : Fin (N + 1) ↦ η x.val
    let ap : ℕ → ℝ := fun n ↦ (q⁻¹ - 1) * (q ^ (-(n : ℤ)) - td * q ^ (n + 1))
    ∃ (U : OpMat N) (dc : ℕ → ℝ),
      (∀ n, n ≤ N → 0 < dc n) ∧
      Uᴴ * U = 1 ∧
      U * Uᴴ = 1 ∧
      H = spectralOp U (fun n ↦ (E n.val : ℂ)) ∧
      (∀ n, n ≤ N → 0 ≤ E n) ∧
      liouvillePow H 2 ηMat =
        ηMat * Polynomial.aeval H (qRacahR0 N q d a b) +
          liouville H ηMat * Polynomial.aeval H (qRacahR1 N q d a b) +
          Polynomial.aeval H (qRacahRm1 q N d a b) ∧
      0 < ∑ x ∈ range (N + 1), η x ^ 2 ∧
      ∀ m : ℕ, 1 ≤ m →
        krylovMoment H ηMat (2 * m) =
          2 * (∑ n ∈ range N, qRacahA q N d a b n * qRacahC q N d a b (n + 1) * ap n ^ (2 * m)) /
            (∑ x ∈ range (N + 1), η x ^ 2) ∧
        krylovMoment H ηMat (2 * m - 1) = 0 := by
  let td := qRacahTd N q d a b
  let ap : ℕ → ℝ := fun n ↦ (q⁻¹ - 1) * (q ^ (-(n : ℤ)) - td * q ^ (n + 1))
  let am : ℕ → ℝ := fun n ↦ -(1 - q) * (q ^ (-(n : ℤ)) - td * q ^ ((n : ℤ) - 1))
  have hb_pos : 0 < b := lt_trans (mul_pos hq0 hd0) hb0
  have hid := fun n ↦ q_td_system_identities (td := td) hq0.ne' n
  have hη_nz : (realDiagOp fun x : Fin (N + 1) ↦ qRacahEta q d x.val) ≠ 0 :=
    realDiagOp_nat_ne_zero_of_ne (x := 1) hN (by
      rw [qRacahEta_def, Nat.cast_one, _root_.zpow_neg_one, pow_one]
      have h1dq : 1 - d * q ≠ 0 := by
        simpa only [pow_one] using (one_sub_mul_pow_pos hd0 hd1 hq0 hq1 1).ne'
      exact mul_ne_zero (sub_pos.mpr ((one_lt_inv₀ hq0).mpr hq1)).ne' h1dq)
  obtain ⟨U, dc, hdc_pos, hUl, hUr, hHU, hEnn, htwocom, hnorm_pos, hmom⟩ :=
    discrete_system_moments_of_data (ap := ap) (am := am)
      (R0 := qRacahR0 N q d a b) (R1 := qRacahR1 N q d a b) (Rm1 := qRacahRm1 q N d a b)
      (qRacah_isBirthDeathRates (N := N) hq0 hq1 hd0 hd1 ha0 ha1 hb0 hb1) hη_nz
      (fun _ _ _ _ hmn ↦ qRacahE_inj hq0 hq1 hd0 ha0 ha1 hb1 hmn)
      (fun n _ ↦ by rw [qRacahP_eta_zero]; exact one_ne_zero)
      (fun _ _ hn _ ↦ qRacah_diff hq0 hq1 hd0 hd1 ha0 ha1 hb0 hb1 hn)
      (fun _ hn _ hx ↦ qRacah_threeTerm hq0 hq1 hd0 hd1 ha0 ha1 hb0 hb1 hab hn hx)
      (by simp [qRacahC_def]) (by simp [qRacahA_def])
      (fun n _ ↦ by
        rw [qRacahR1_def, qRacahE_def]
        simpa only [eval_mul, eval_C, eval_add, eval_X] using (hid n).1)
      (fun n _ ↦ by
        rw [qRacahR0_def, qRacahE_def]
        simpa only [eval_mul, eval_sub, eval_C, eval_pow, eval_add, eval_X] using (hid n).2.1)
      (fun n _ ↦ by rw [qRacahE_def, qRacahE_def]; exact (hid n).2.2.1)
      (fun n hn1 _ ↦ by rw [qRacahE_def, qRacahE_def]; exact (hid n).2.2.2.1 hn1)
      (fun n _ ↦ (hid n).2.2.2.2)
      (fun n _ ↦ qRacah_hR_diag hq0 hq1 hd0 ha0 ha1 hb_pos hb1 hab n)
  exact ⟨U, dc, hdc_pos, hUl, hUr, hHU, hEnn, htwocom, hnorm_pos, hmom⟩

/-- **Exact Krylov moments for `q`-Racah (`\eqref{qRa}`)**, with `ηMat ≠ 0`, exact `‖ηMat‖^2`,
vanishing odd moments, and positivity of even moments for `m ≥ 1`. -/
theorem krylovMoment_qRacah {N : ℕ} (hN : 1 ≤ N) {q d a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hd0 : 0 < d) (hd1 : d < 1)
    (ha0 : 0 < a) (ha1 : a < q ^ N * d) (hb0 : q * d < b) (hb1 : b < 1)
    (hab : a * b ≠ d * q ^ (N + 1)) :
    let td := qRacahTd N q d a b
    let H := birthDeathHam N (qRacahB q N d a b) (qRacahD q N d a b)
    let ηMat := realDiagOp fun x : Fin (N + 1) ↦ qRacahEta q d x.val
    ηMat ≠ 0 ∧
      ‖ηMat‖ ^ 2 = ∑ x ∈ range (N + 1), (q ^ (-(x : ℤ)) - 1) ^ 2 * (1 - d * q ^ x) ^ 2 ∧
      ∀ m : ℕ, 1 ≤ m →
        krylovMoment H ηMat (2 * m) =
          2 * d * (q⁻¹ - 1) ^ (2 * m) *
            (∑ n ∈ range N,
              q ^ (-2 * (m : ℤ) * n) *
                ((1 - a * q ^ n) * (1 - b * q ^ n) * (1 - q ^ ((n : ℤ) - N)) *
                  (1 - td * q ^ n) / (1 - td * q ^ (2 * n))) *
                (1 - td * q ^ (2 * n + 1)) ^ (2 * (m - 1)) *
                ((1 - a⁻¹ * td * q ^ (n + 1)) * (1 - b⁻¹ * td * q ^ (n + 1)) *
                  (1 - td * q ^ (n + 1 + N)) * (1 - q ^ (n + 1)) /
                  (1 - td * q ^ (2 * n + 2)))) /
            (∑ x ∈ range (N + 1), (q ^ (-(x : ℤ)) - 1) ^ 2 * (1 - d * q ^ x) ^ 2) ∧
        krylovMoment H ηMat (2 * m - 1) = 0 ∧
        0 < krylovMoment H ηMat (2 * m) := by
  intro td H ηMat
  obtain ⟨_, _, _, _, _, _, _, _, hnorm_pos, hmom⟩ :=
    qRacah_system_moments hN hq0 hq1 hd0 hd1 ha0 ha1 hb0 hb1 hab
  have hnorm_sum : ∑ x ∈ range (N + 1), qRacahEta q d x ^ 2 =
      ∑ x ∈ range (N + 1), (q ^ (-(x : ℤ)) - 1) ^ 2 * (1 - d * q ^ x) ^ 2 :=
    Finset.sum_congr rfl fun x _ ↦ by rw [qRacahEta_def, mul_pow]
  have hnorm_sq : ‖ηMat‖ ^ 2 =
      ∑ x ∈ range (N + 1), (q ^ (-(x : ℤ)) - 1) ^ 2 * (1 - d * q ^ x) ^ 2 := by
    rw [norm_sq_realDiagOp_nat, hnorm_sum]
  have hη0 : ηMat ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero, ← hnorm_sum] at hnorm_sq; linarith
  have ha_lt1 : a < 1 := qRacah_a_lt_one hq0 hq1 hd0 hd1 ha1
  have hb_pos : 0 < b := lt_trans (mul_pos hq0 hd0) hb0
  have htd_pos : 0 < td := qRacahTd_pos hq0 hd0 ha0 hb_pos
  have htd_lt : td < q⁻¹ := qRacahTd_lt_inv hq0 hd0 ha0 ha1 hb1
  have htd_ne : td ≠ 1 := qRacahTd_ne_one hq0 hd0 hab
  have hq_ne : q ≠ 0 := hq0.ne'
  refine ⟨hη0, hnorm_sq, fun m hm ↦ ?_⟩
  obtain ⟨heven, hodd⟩ := hmom m hm
  refine ⟨?_, hodd, ?_⟩
  · rw [heven, hnorm_sum]; congr 1
    rw [mul_assoc 2 d, mul_assoc 2]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hd2n1 : 1 - td * q ^ (2 * n + 1) ≠ 0 :=
      (one_sub_mul_pow_pos_of_lt_inv htd_pos htd_lt hq0 hq1 (by omega)).ne'
    have hpow_ap := q_ap_pow_sq (c := td * q ^ (n + 1)) n hm (1 - td * q ^ (2 * n + 1)) (by
      rw [q_zpow_neg_nat, show 2 * n + 1 = n + n + 1 by omega, pow_succ, pow_add, pow_succ]
      field_simp [pow_ne_zero n hq_ne]; ring)
    dsimp only [td]
    rw [qRacahA_def, qRacahC_def, hpow_ap,
      show (2 * ((n + 1 : ℕ) : ℤ) - 1) = (2 * n + 1 : ℕ) by omega, zpow_natCast,
      show 2 * (n + 1) = 2 * n + 2 by omega, qRacah_term_cancel hd2n1]
  · rw [heven]
    refine div_pos (mul_pos two_pos (sum_pos (fun n hn ↦ ?_) ⟨0, mem_range.mpr hN⟩)) hnorm_pos
    have hnN : n < N := mem_range.mp hn
    have hA_neg : qRacahA q N d a b n < 0 := by
      have h12 := mul_pos (one_sub_mul_pow_pos ha0 ha_lt1 hq0 hq1 n)
        (one_sub_mul_pow_pos hb_pos hb1 hq0 hq1 n)
      have h3 : 1 - q ^ ((n : ℤ) - N) < 0 := sub_neg.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega))
      have hratio : 0 < (1 - td * q ^ n) / (1 - td * q ^ (2 * n)) := by
        rcases Nat.eq_zero_or_pos n with rfl | hn1
        · simp [div_self (sub_ne_zero.mpr htd_ne.symm)]
        · exact div_pos (one_sub_mul_pow_pos_of_lt_inv htd_pos htd_lt hq0 hq1 hn1)
            (one_sub_mul_pow_pos_of_lt_inv htd_pos htd_lt hq0 hq1 (by omega))
      rw [qRacahA_def, ← div_div, mul_div_assoc ((1 - a * q ^ n) * (1 - b * q ^ n) *
        (1 - q ^ ((n : ℤ) - N))) (1 - td * q ^ n)]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h12 h3) hratio)
        (one_sub_mul_pow_pos_of_lt_inv htd_pos htd_lt hq0 hq1 (by omega))
    have hC_neg : qRacahC q N d a b (n + 1) < 0 := by
      have hq_split : q ^ (N + 1) = q ^ (N - n) * q ^ (n + 1) := by
        rw [← pow_add, show (N - n) + (n + 1) = N + 1 by omega]
      have hqNm_le : q ^ (N - n) ≤ q := by
        simpa only [pow_one] using pow_le_pow_of_le_one hq0.le hq1.le (by omega : 1 ≤ N - n)
      have hc1 : 1 - a⁻¹ * td * q ^ (n + 1) < 0 := by
        have heq : a⁻¹ * td * q ^ (n + 1) = b / (d * q ^ (N - n)) := by
          dsimp only [td]; rw [qRacahTd_def, hq_split]
          field_simp [hq_ne, ha0.ne', hd0.ne', (pow_pos hq0 _).ne']
        linarith [(one_lt_div (mul_pos hd0 (pow_pos hq0 _))).mpr
          ((mul_le_mul_of_nonneg_left hqNm_le hd0.le).trans_lt (by rw [mul_comm]; exact hb0))]
      have hc2 : 0 < 1 - b⁻¹ * td * q ^ (n + 1) := by
        have heq : b⁻¹ * td * q ^ (n + 1) = a / (d * q ^ (N - n)) := by
          dsimp only [td]; rw [qRacahTd_def, hq_split]
          field_simp [hq_ne, hb_pos.ne', hd0.ne', (pow_pos hq0 _).ne']
        have hlt : a < d * q ^ (N - n) := ha1.trans_le ((mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hq0.le hq1.le (Nat.sub_le N n)) hd0.le).trans_eq (mul_comm _ _))
        linarith [(div_lt_one (mul_pos hd0 (pow_pos hq0 _))).mpr hlt]
      rw [qRacahC_def, show (2 * ((n + 1 : ℕ) : ℤ) - 1) = (2 * n + 1 : ℕ) by omega, zpow_natCast,
        show 2 * (n + 1) = 2 * n + 2 by omega]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd0 hc1) hc2)
        (one_sub_mul_pow_pos_of_lt_inv htd_pos htd_lt hq0 hq1 (by omega)))
        (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))))
        (mul_pos (one_sub_mul_pow_pos_of_lt_inv htd_pos htd_lt hq0 hq1 (by omega))
          (one_sub_mul_pow_pos_of_lt_inv htd_pos htd_lt hq0 hq1 (by omega)))
    have hap_pos : 0 < (q⁻¹ - 1) * (q ^ (-(n : ℤ)) - td * q ^ (n + 1)) := mul_pos
      (sub_pos.mpr ((one_lt_inv₀ hq0).mpr hq1))
      (by linarith [one_le_zpow_neg_nat hq0 hq1 n,
        one_sub_mul_pow_pos_of_lt_inv htd_pos htd_lt hq0 hq1 (by omega : 1 ≤ n + 1)])
    exact mul_pos (mul_pos_of_neg_of_neg hA_neg hC_neg) (pow_pos hap_pos _)

end QRacahSystem

end

end Papers.arxiv_2403_06391
