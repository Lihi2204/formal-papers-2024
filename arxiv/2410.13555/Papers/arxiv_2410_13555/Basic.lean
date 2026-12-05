module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Abdo Saeed Bulkhali, Gedela Kavya
   Keerthana, Ranganatha Dasappa, "On a product of three theta functions and the number of
   representations of integers as mixed ternary sums involving squares, triangular, pentagonal
   and octagonal numbers", arXiv:2410.13555v1, https://arxiv.org/abs/2410.13555, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129676. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.QGauss
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct

import PaperLib.NumberTheory.QSeries.ThetaAsymptotics

/-!
# Basic Definitions and Series Expansions for Ramanujan Theta Functions

Complex definitions of Ramanujan's general theta function $f(a,b)$, its parity-signed variant
$f_\delta(a,b)$, and the classical theta functions $\varphi(q)$, $\psi(q)$, $f(-q)$, $X(q)$, and
$Y(q)$, together with absolute summability, symmetry, special values, Jacobi's triple product
identity, and bilateral/unilateral $q$-series expansions.

## Main declarations

* `Papers.arxiv_2410_13555.ramanujanF`, `Papers.arxiv_2410_13555.ramanujanFδ`: Ramanujan's
  general theta function and its parity-signed variant.
* `Papers.arxiv_2410_13555.phiC`, `psiC`, `fNegC`, `thetaXC`, `thetaYC`: special cases on `ℂ`.
* `Papers.arxiv_2410_13555.jacobiTerm_zpow`, `jacobiTerm_zpow_quad`,
  `norm_zpow_mul_zpow_lt_one`, `summable_norm_jacobiTerm`: `q`-power term identities and
  summability.
* `Papers.arxiv_2410_13555.ramanujanF_eq_qPochhammerInf`: Jacobi's triple product identity.
* `Papers.arxiv_2410_13555.phiC_eq_tsum`, `phiC_ne_zero`, `psiC_eq_tsum_nat`,
  `psiC_eq_tsum_int`, `tsum_tri_int_eq_two_mul_psiC`, `thetaXC_eq_tsum`, `fNegC_eq_tsum`,
  `thetaYC_eq_tsum`: series expansions and nonvanishing.

## Source correspondence

* `pro-3theta-repers.tex` (`arXiv:2410.13555v1`): Eq. `(2.1)`,
  Eq. `(2.1a)`, Eq. `(2.5)`, Eq. `(2.4)`, Eq. `(2.8)`, and Section 2 series definitions.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_13555

open QAnalogue

/-! ### Arithmetic Helpers -/

private lemma nat_tri_mul_two (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma nat_triPred_mul_two (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases n with _ | m
  · rfl
  · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]; exact nat_tri_mul_two m

private lemma int_mul_succ_div_two (k : ℤ) : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
  obtain ⟨m, hm⟩ := (Int.even_mul_succ_self k).two_dvd; omega

private lemma int_mul_pred_div_two (k : ℤ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self k).two_dvd; omega

private lemma int_ediv_two_eq_natCast {a : ℤ} {b : ℕ} (h : a = (b : ℤ)) :
    a / 2 = ((b / 2 : ℕ) : ℤ) := by
  subst h; exact (Int.natCast_ediv b 2).symm

private lemma neg_one_zpow_natAbs (n : ℤ) : (-1 : ℂ) ^ n = (-1 : ℂ) ^ n.natAbs := by
  cases n with
  | ofNat k => simp
  | negSucc k => rw [zpow_negSucc, ← inv_pow, inv_neg, inv_one, Int.natAbs_negSucc]

/-! ### Ramanujan's Theta Functions on `ℂ` -/

/-- Ramanujan's general theta function
$f(a, b) := \sum_{n=-\infty}^{\infty} a^{n(n+1)/2} b^{n(n-1)/2}$ on `ℂ`. -/
noncomputable def ramanujanF (a b : ℂ) : ℂ :=
  ∑' n : ℤ, QAnalogue.jacobiTerm a b n

/-- Definitional unfolding of `ramanujanF`. -/
theorem ramanujanF_def (a b : ℂ) :
    ramanujanF a b = ∑' n : ℤ, QAnalogue.jacobiTerm a b n := rfl

/-- Parity-signed Ramanujan theta function $f_\delta(a, b)$: equals $f(a, b)$ for even $\delta$
and $f(-a, -b)$ for odd $\delta$. -/
noncomputable def ramanujanFδ (δ : ℤ) (a b : ℂ) : ℂ :=
  if δ % 2 = 0 then ramanujanF a b else ramanujanF (-a) (-b)

/-- Definitional unfolding of `ramanujanFδ`. -/
theorem ramanujanFδ_def (δ : ℤ) (a b : ℂ) :
    ramanujanFδ δ a b = if δ % 2 = 0 then ramanujanF a b else ramanujanF (-a) (-b) := rfl

/-- Evaluation of `ramanujanFδ` at even parity $\delta \equiv 0 \pmod 2$. -/
@[simp] theorem ramanujanFδ_even {δ : ℤ} (h : δ % 2 = 0) (a b : ℂ) :
    ramanujanFδ δ a b = ramanujanF a b := by
  rw [ramanujanFδ_def]; exact ite_eq_left_iff.mpr fun h' ↦ absurd h h'

/-- Evaluation of `ramanujanFδ` at odd parity $\delta \equiv 1 \pmod 2$. -/
@[simp] theorem ramanujanFδ_odd {δ : ℤ} (h : δ % 2 ≠ 0) (a b : ℂ) :
    ramanujanFδ δ a b = ramanujanF (-a) (-b) := by
  rw [ramanujanFδ_def]; exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h

/-- Evaluation of `ramanujanFδ` at $\delta = 0$. -/
theorem ramanujanFδ_zero (a b : ℂ) : ramanujanFδ 0 a b = ramanujanF a b :=
  ramanujanFδ_even rfl a b

/-- Evaluation of `ramanujanFδ` at $\delta = 1$. -/
theorem ramanujanFδ_one (a b : ℂ) : ramanujanFδ 1 a b = ramanujanF (-a) (-b) :=
  ramanujanFδ_odd (by norm_num) a b

/-- Congruence invariance of `ramanujanFδ` modulo `2`. -/
theorem ramanujanFδ_congr {δ₁ δ₂ : ℤ} (h : δ₁ % 2 = δ₂ % 2) (a b : ℂ) :
    ramanujanFδ δ₁ a b = ramanujanFδ δ₂ a b := by
  simp only [ramanujanFδ_def, h]

/-- Ramanujan's classical theta function $\varphi(q) := f(q, q)$. -/
noncomputable def phiC (q : ℂ) : ℂ := ramanujanF q q

/-- Definitional unfolding of `phiC`. -/
theorem phiC_def (q : ℂ) : phiC q = ramanujanF q q := rfl

/-- Ramanujan's classical theta function $\psi(q) := f(q, q^3)$. -/
noncomputable def psiC (q : ℂ) : ℂ := ramanujanF q (q ^ 3)

/-- Definitional unfolding of `psiC`. -/
theorem psiC_def (q : ℂ) : psiC q = ramanujanF q (q ^ 3) := rfl

/-- Euler's function $f(-q) := f(-q, -q^2)$. -/
noncomputable def fNegC (q : ℂ) : ℂ := ramanujanF (-q) (-q ^ 2)

/-- Definitional unfolding of `fNegC`. -/
theorem fNegC_def (q : ℂ) : fNegC q = ramanujanF (-q) (-q ^ 2) := rfl

/-- Generalized pentagonal theta function $X(q) := f(q, q^2)$. -/
noncomputable def thetaXC (q : ℂ) : ℂ := ramanujanF q (q ^ 2)

/-- Definitional unfolding of `thetaXC`. -/
theorem thetaXC_def (q : ℂ) : thetaXC q = ramanujanF q (q ^ 2) := rfl

/-- Generalized octagonal theta function $Y(q) := f(q, q^5)$. -/
noncomputable def thetaYC (q : ℂ) : ℂ := ramanujanF q (q ^ 5)

/-- Definitional unfolding of `thetaYC`. -/
theorem thetaYC_def (q : ℂ) : thetaYC q = ramanujanF q (q ^ 5) := rfl

/-! ### Summability, Symmetry, and Jacobi Triple Product -/

private lemma zpow_tri_eq (a b : ℂ) (ha : a ≠ 0) (n : ℤ) :
    (a * b) ^ (n * (n - 1) / 2) * a ^ n = QAnalogue.jacobiTerm a b n := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, jacobiTerm_natCast]
    have hdiv : ((k : ℤ) * ((k : ℤ) - 1) / 2) = ((k * (k - 1) / 2 : ℕ) : ℤ) :=
      int_ediv_two_eq_natCast <| by rcases k with _ | m <;> [simp; (push_cast; ring)]
    rw [hdiv, zpow_natCast, zpow_natCast, mul_pow, mul_right_comm, ← pow_add]
    congr 2
    have h1 := nat_tri_mul_two k; have h2 := nat_triPred_mul_two k
    have hsum : 2 * (k * (k - 1) / 2 + k) = 2 * (k * (k + 1) / 2) := by
      rcases k with _ | m <;> [simp; (rw [Nat.add_sub_cancel] at h2 ⊢; linarith)]
    exact Nat.eq_of_mul_eq_mul_left two_pos hsum
  | negSucc k =>
    rw [jacobiTerm_negSucc]
    have hdiv : Int.negSucc k * (Int.negSucc k - 1) / 2 = (((k + 1) * (k + 2) / 2 : ℕ) : ℤ) :=
      int_ediv_two_eq_natCast <| by rw [Int.negSucc_eq]; push_cast; ring
    rw [hdiv, zpow_natCast, zpow_negSucc, mul_pow]
    have h1 := nat_tri_mul_two k; have h2 := nat_tri_mul_two (k + 1)
    have hsum : k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 2) / 2 :=
      Nat.eq_of_mul_eq_mul_left two_pos (by
        rw [mul_add, h1, show k + 2 = k + 1 + 1 by ring, h2]; ring)
    rw [← hsum, pow_add]
    have ha' : a ^ (k + 1) ≠ 0 := pow_ne_zero _ ha
    field_simp [ha']

/-- Expresses `QAnalogue.jacobiTerm a b k` using integer division powers of `a` and `b`. -/
theorem jacobiTerm_eq_zpow_mul_zpow (a b : ℂ) (k : ℤ) :
    QAnalogue.jacobiTerm a b k = a ^ (k * (k + 1) / 2) * b ^ (k * (k - 1) / 2) := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, jacobiTerm_natCast]
    have h1 : ((n : ℤ) * ((n : ℤ) + 1) / 2) = ((n * (n + 1) / 2 : ℕ) : ℤ) :=
      int_ediv_two_eq_natCast (by push_cast; ring)
    have h2 : ((n : ℤ) * ((n : ℤ) - 1) / 2) = ((n * (n - 1) / 2 : ℕ) : ℤ) :=
      int_ediv_two_eq_natCast <| by rcases n with _ | m <;> [simp; (push_cast; ring)]
    rw [h1, h2, zpow_natCast, zpow_natCast]
  | negSucc n =>
    rw [jacobiTerm_negSucc]
    have h1 : Int.negSucc n * (Int.negSucc n + 1) / 2 = ((n * (n + 1) / 2 : ℕ) : ℤ) :=
      int_ediv_two_eq_natCast <| by rw [Int.negSucc_eq]; push_cast; ring
    have h2 : Int.negSucc n * (Int.negSucc n - 1) / 2 = (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) :=
      int_ediv_two_eq_natCast <| by rw [Int.negSucc_eq]; push_cast; ring
    rw [h1, h2, zpow_natCast, zpow_natCast]

/-- Expresses `QAnalogue.jacobiTerm (q ^ A) (q ^ B) k` as a single power `q ^ (...)` for
`q ≠ 0` and any `A, B, k : ℤ`. -/
theorem jacobiTerm_zpow {q : ℂ} (hq : q ≠ 0) (A B k : ℤ) :
    QAnalogue.jacobiTerm (q ^ A) (q ^ B) k =
      q ^ (A * (k * (k + 1) / 2) + B * (k * (k - 1) / 2)) := by
  rw [jacobiTerm_eq_zpow_mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hq]

/-- Quadratic-form version of `jacobiTerm_zpow`: for `q ≠ 0`,
`jacobiTerm (q ^ A) (q ^ B) k = q ^ (((A + B) * k ^ 2 + (A - B) * k) / 2)`. -/
theorem jacobiTerm_zpow_quad {q : ℂ} (hq : q ≠ 0) (A B k : ℤ) :
    QAnalogue.jacobiTerm (q ^ A) (q ^ B) k =
      q ^ (((A + B) * k ^ 2 + (A - B) * k) / 2) := by
  rw [jacobiTerm_zpow hq A B k]; congr 1
  have h1 := int_mul_succ_div_two k; have h2 := int_mul_pred_div_two k
  have hd : 2 * (A * (k * (k + 1) / 2) + B * (k * (k - 1) / 2)) =
      (A + B) * k ^ 2 + (A - B) * k := by
    linear_combination A * h1 + B * h2
  omega

/-- For `q ≠ 0`, `‖q‖ < 1`, and `0 < A + B`, we have `‖q ^ A * q ^ B‖ < 1`. -/
theorem norm_zpow_mul_zpow_lt_one {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {A B : ℤ}
    (hAB : 0 < A + B) : ‖q ^ A * q ^ B‖ < 1 := by
  rw [← zpow_add₀ hq0]
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ A + B)
  have hn0 : n ≠ 0 := by omega
  rw [hn, zpow_natCast, norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq1 hn0

private lemma jacobiTerm_zero_left (b : ℂ) :
    ∀ n : ℤ, n ≠ 0 → n ≠ -1 → QAnalogue.jacobiTerm 0 b n = 0 := by
  intro n hn0 hn1
  cases n with
  | ofNat k =>
    rcases k with _ | m
    · exact absurd rfl hn0
    · have h1 := nat_tri_mul_two (m + 1)
      have hpos0 : 2 ≤ (m + 1) * (m + 1 + 1) := by nlinarith
      have hpos : (m + 1) * (m + 1 + 1) / 2 ≠ 0 := by omega
      rw [Int.ofNat_eq_natCast, jacobiTerm_natCast, zero_pow hpos, zero_mul]
  | negSucc k =>
    rcases k with _ | m
    · exact absurd rfl hn1
    · have h1 := nat_tri_mul_two (m + 1)
      have hpos0 : 2 ≤ (m + 1) * (m + 1 + 1) := by nlinarith
      have hpos : (m + 1) * (m + 1 + 1) / 2 ≠ 0 := by omega
      rw [jacobiTerm_negSucc, zero_pow hpos, zero_mul]

private lemma jacobiTerm_zero_right (a : ℂ) :
    ∀ n : ℤ, n ≠ 0 → n ≠ 1 → QAnalogue.jacobiTerm a 0 n = 0 := by
  intro n hn0 hn1
  cases n with
  | ofNat k =>
    rcases k with _ | _ | m
    · exact absurd rfl hn0
    · exact absurd rfl hn1
    · have h1 := nat_triPred_mul_two (m + 2)
      have hpos0 : 2 ≤ (m + 2) * (m + 2 - 1) := by
        have hm1 : 1 ≤ m + 2 - 1 := by omega
        nlinarith
      have hpos : (m + 2) * (m + 2 - 1) / 2 ≠ 0 := by omega
      rw [Int.ofNat_eq_natCast, jacobiTerm_natCast, zero_pow hpos, mul_zero]
  | negSucc k =>
    have h1 := nat_tri_mul_two (k + 1)
    have hpos0 : 2 ≤ (k + 1) * (k + 1 + 1) := by nlinarith
    have hpos : (k + 1) * (k + 1 + 1) / 2 ≠ 0 := by omega
    rw [jacobiTerm_negSucc, zero_pow hpos, mul_zero]

/-- Absolute summability of `QAnalogue.jacobiTerm a b` whenever `‖a * b‖ < 1`. -/
theorem summable_norm_jacobiTerm {a b : ℂ} (hab : ‖a * b‖ < 1) :
    Summable fun n : ℤ ↦ ‖QAnalogue.jacobiTerm a b n‖ := by
  by_cases ha : a = 0
  · subst ha
    refine summable_of_ne_finset_zero (s := {0, -1}) fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [jacobiTerm_zero_left b n hn.1 hn.2, norm_zero]
  · by_cases hb : b = 0
    · subst hb
      refine summable_of_ne_finset_zero (s := {0, 1}) fun n hn ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [jacobiTerm_zero_right a n hn.1 hn.2, norm_zero]
    · refine (QCalculus.summable_norm_jacobi_triple_product hab ha).congr fun n ↦ ?_
      have hz := zpow_tri_eq a b ha n
      have h1 : (-1 : ℂ) ^ n * (a * b) ^ (n * (n - 1) / 2) * a ^ n =
          (-1 : ℂ) ^ n * QAnalogue.jacobiTerm a b n := by
        rw [← hz]; ring
      rw [h1, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]

/-- `HasSum` expansion of `ramanujanF a b` when `‖a * b‖ < 1`. -/
theorem hasSum_ramanujanF {a b : ℂ} (hab : ‖a * b‖ < 1) :
    HasSum (QAnalogue.jacobiTerm a b) (ramanujanF a b) :=
  (summable_norm_jacobiTerm hab).of_norm.hasSum

/-- `HasSum` expansion of `ramanujanFδ δ a b` when `‖a * b‖ < 1`. -/
theorem hasSum_ramanujanFδ {δ : ℤ} {a b : ℂ} (hab : ‖a * b‖ < 1) :
    HasSum (fun n : ℤ ↦ (-1 : ℂ) ^ (δ * n) * QAnalogue.jacobiTerm a b n)
      (ramanujanFδ δ a b) := by
  have hs : Summable fun n : ℤ ↦ (-1 : ℂ) ^ (δ * n) * QAnalogue.jacobiTerm a b n := by
    refine Summable.of_norm ((summable_norm_jacobiTerm hab).congr fun n ↦ ?_)
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  convert hs.hasSum using 1
  by_cases h : δ % 2 = 0
  · rw [ramanujanFδ_even h, ramanujanF_def]
    refine tsum_congr fun n ↦ ?_
    obtain ⟨m, rfl⟩ := Int.dvd_of_emod_eq_zero h
    rw [mul_assoc, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow, one_mul]
  · rw [ramanujanFδ_odd h, ramanujanF_def]
    refine tsum_congr fun n ↦ ?_
    rw [jacobiTerm_neg_neg, ← neg_one_zpow_natAbs]
    have hpow : (-1 : ℂ) ^ (δ * n) = (-1 : ℂ) ^ n := by
      have hm : δ = 2 * (δ / 2) + 1 := by omega
      conv_lhs => rw [hm, add_mul, one_mul, zpow_add₀ (by norm_num), mul_assoc, zpow_mul,
        zpow_two, neg_mul_neg, one_mul, one_zpow, one_mul]
    rw [hpow]

/-- Parity-signed `jacobiTerm` series for `ramanujanFδ`. -/
theorem ramanujanFδ_eq_tsum {δ : ℤ} {a b : ℂ} (hab : ‖a * b‖ < 1) :
    ramanujanFδ δ a b = ∑' n : ℤ, (-1 : ℂ) ^ (δ * n) * QAnalogue.jacobiTerm a b n :=
  (hasSum_ramanujanFδ hab).tsum_eq.symm

/-- Symmetry of Ramanujan's theta function: $f(a, b) = f(b, a)$. -/
theorem ramanujanF_comm (a b : ℂ) : ramanujanF a b = ramanujanF b a := by
  rw [ramanujanF_def, ramanujanF_def, ← (Equiv.neg ℤ).tsum_eq (QAnalogue.jacobiTerm b a)]
  exact tsum_congr fun n ↦ (jacobiTerm_swap a b n).symm

/-- Symmetry of the signed Ramanujan theta function: $f_\delta(a, b) = f_\delta(b, a)$. -/
theorem ramanujanFδ_comm (δ : ℤ) (a b : ℂ) : ramanujanFδ δ a b = ramanujanFδ δ b a := by
  simp only [ramanujanFδ_def, ramanujanF_comm]

/-- Evaluation at $a = 0$: $f(0, b) = 1 + b$. -/
@[simp] theorem ramanujanF_zero_left (b : ℂ) : ramanujanF 0 b = 1 + b := by
  rw [ramanujanF_def, tsum_eq_sum (s := ({0, -1} : Finset ℤ)) fun n hn ↦ ?_]
  · rw [Finset.sum_pair (by decide), jacobiTerm_zero]
    change 1 + jacobiTerm 0 b (Int.negSucc 0) = 1 + b
    rw [jacobiTerm_negSucc]; norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact jacobiTerm_zero_left b n hn.1 hn.2

/-- Evaluation at $b = 0$: $f(a, 0) = 1 + a$. -/
@[simp] theorem ramanujanF_zero_right (a : ℂ) : ramanujanF a 0 = 1 + a := by
  rw [ramanujanF_comm, ramanujanF_zero_left]

/-- Jacobi's triple product identity in Ramanujan's notation (Entry 19):
for $\lVert ab \rVert < 1$, $f(a, b) = (-a; ab)_\infty (-b; ab)_\infty (ab; ab)_\infty$. -/
theorem ramanujanF_eq_qPochhammerInf {a b : ℂ} (hab : ‖a * b‖ < 1) :
    ramanujanF a b =
      TauCeti.qPochhammerInf (-a) (a * b) * TauCeti.qPochhammerInf (-b) (a * b) *
        TauCeti.qPochhammerInf (a * b) (a * b) := by
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul, neg_zero, ramanujanF_zero_left, TauCeti.qPochhammerInf_zero_right,
      sub_zero, sub_neg_eq_add, one_mul, mul_one]
  · by_cases hb : b = 0
    · subst hb
      simp only [mul_zero, neg_zero, ramanujanF_zero_right, TauCeti.qPochhammerInf_zero_right,
        sub_zero, sub_neg_eq_add, mul_one]
    · have h := QCalculus.tsum_jacobi_triple_product_pos hab ha
      have hdiv : -(a * b) / a = -b := by field_simp [ha]
      rw [hdiv] at h
      have hsum : ramanujanF a b = ∑' n : ℤ, (a * b) ^ (n * (n - 1) / 2) * a ^ n := by
        rw [ramanujanF_def]; exact tsum_congr fun n ↦ (zpow_tri_eq a b ha n).symm
      rw [hsum, h]; ring

/-- Vanishing at $a = -1$: $f(-1, a) = 0$ for $\lVert a \rVert < 1$ (`\eqref{2.5}`). -/
theorem ramanujanF_neg_one_left {a : ℂ} (ha : ‖a‖ < 1) : ramanujanF (-1) a = 0 := by
  rw [ramanujanF_eq_qPochhammerInf (by simpa using ha), neg_neg,
    TauCeti.qPochhammerInf_one_left, zero_mul, zero_mul]

/-- Doubling identity at $a = 1$: $f(1, a) = 2 f(a, a^3)$ for $\lVert a \rVert < 1$
(`\eqref{2.4}`). -/
theorem ramanujanF_one_left {a : ℂ} (ha : ‖a‖ < 1) :
    ramanujanF 1 a = 2 * ramanujanF a (a ^ 3) := by
  let e : Bool × ℤ ≃ ℤ :=
    { toFun := fun p ↦ if p.1 then 2 * p.2 + 1 else -(2 * p.2)
      invFun := fun n ↦ if n % 2 = 0 then (false, -(n / 2)) else (true, (n - 1) / 2)
      left_inv := by
        rintro ⟨_ | _, k⟩
        · have h : -(2 * k) % 2 = 0 := by omega
          simp [h]; omega
        · simp
      right_inv := fun n ↦ by by_cases h : n % 2 = 0 <;> simp [h] <;> omega }
  have hs_e : Summable fun p : Bool × ℤ ↦ QAnalogue.jacobiTerm 1 a (e p) :=
    e.summable_iff.mpr (summable_norm_jacobiTerm (a := 1) (b := a) (by simpa using ha)).of_norm
  have h1 : ramanujanF 1 a = ∑' p : Bool × ℤ, QAnalogue.jacobiTerm 1 a (e p) := by
    rw [ramanujanF_def, ← e.tsum_eq]
  rw [h1, hs_e.tsum_prod, tsum_fintype, Fintype.sum_bool]
  have hodd : ∀ k : ℤ,
      QAnalogue.jacobiTerm 1 a (2 * k + 1) = QAnalogue.jacobiTerm (a ^ 3) a k := by
    intro k; cases k with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, show 2 * (n : ℤ) + 1 = ((2 * n + 1 : ℕ) : ℤ) by omega,
        jacobiTerm_natCast, jacobiTerm_natCast, one_pow, one_mul, Nat.add_sub_cancel, ← pow_mul,
        ← pow_add]
      congr 1
      have h1 := nat_triPred_mul_two (2 * n + 1)
      have h2 := nat_tri_mul_two n; have h3 := nat_triPred_mul_two n
      have hprod : (2 * n + 1) * (2 * n + 1 - 1) = 3 * (n * (n + 1)) + n * (n - 1) := by
        rcases n with _ | m
        · simp
        · simp only [Nat.add_sub_cancel]; ring
      have heq : 2 * ((2 * n + 1) * (2 * n + 1 - 1) / 2) =
          2 * (3 * (n * (n + 1) / 2) + n * (n - 1) / 2) := by linarith
      exact Nat.eq_of_mul_eq_mul_left two_pos heq
    | negSucc n =>
      rw [show 2 * Int.negSucc n + 1 = Int.negSucc (2 * n) by
        rw [Int.negSucc_eq, Int.negSucc_eq]; omega]
      rw [jacobiTerm_negSucc, jacobiTerm_negSucc, one_pow, one_mul, ← pow_mul, ← pow_add]
      congr 1
      have h1 := nat_tri_mul_two (2 * n + 1)
      have h2 := nat_tri_mul_two n; have h3 := nat_tri_mul_two (n + 1)
      have hprod : (2 * n + 1) * (2 * n + 1 + 1) = 3 * (n * (n + 1)) + (n + 1) * (n + 1 + 1) := by
        ring
      have heq : 2 * ((2 * n + 1) * (2 * n + 1 + 1) / 2) =
          2 * (3 * (n * (n + 1) / 2) + (n + 1) * (n + 1 + 1) / 2) := by linarith
      exact Nat.eq_of_mul_eq_mul_left two_pos heq
  have heven : ∀ k : ℤ,
      QAnalogue.jacobiTerm 1 a (-(2 * k)) = QAnalogue.jacobiTerm (a ^ 3) a k := by
    intro k; cases k with
    | ofNat n =>
      rcases n with _ | m
      · simp
      · rw [Int.ofNat_eq_natCast, show -(2 * ((m + 1 : ℕ) : ℤ)) = Int.negSucc (2 * m + 1) by
          rw [Int.negSucc_eq]; omega, jacobiTerm_negSucc, one_pow, one_mul, jacobiTerm_natCast,
          Nat.add_sub_cancel, ← pow_mul, ← pow_add]
        congr 1
        have h1 := nat_tri_mul_two (2 * m + 2)
        have h2 := nat_tri_mul_two (m + 1); have h3 := nat_tri_mul_two m
        have hprod : (2 * m + 1 + 1) * (2 * m + 1 + 2) =
            3 * ((m + 1) * (m + 1 + 1)) + (m + 1) * m := by ring
        have h1' : 2 * ((2 * m + 1 + 1) * (2 * m + 1 + 2) / 2) =
            (2 * m + 1 + 1) * (2 * m + 1 + 2) := by
          rw [show (2 * m + 1 + 1 : ℕ) = 2 * m + 2 by ring,
            show (2 * m + 1 + 2 : ℕ) = 2 * m + 2 + 1 by ring]; exact h1
        have heq : 2 * ((2 * m + 1 + 1) * (2 * m + 1 + 2) / 2) =
            2 * (3 * ((m + 1) * (m + 1 + 1) / 2) + (m + 1) * m / 2) := by
          rw [Nat.mul_comm (m + 1) m] at hprod ⊢; linarith
        exact Nat.eq_of_mul_eq_mul_left two_pos heq
    | negSucc n =>
      rw [show -(2 * Int.negSucc n) = ((2 * n + 2 : ℕ) : ℤ) by rw [Int.negSucc_eq]; omega,
        jacobiTerm_natCast, jacobiTerm_negSucc, one_pow, one_mul,
        show (2 * n + 2 : ℕ) - 1 = 2 * n + 1 by omega, ← pow_mul, ← pow_add]
      congr 1
      have h1 := nat_tri_mul_two (2 * n + 1)
      have h2 := nat_tri_mul_two n; have h3 := nat_tri_mul_two (n + 1)
      have hprod : (2 * n + 2) * (2 * n + 1) = 3 * (n * (n + 1)) + (n + 1) * (n + 1 + 1) := by
        ring
      have h1' : 2 * ((2 * n + 2) * (2 * n + 1) / 2) = (2 * n + 2) * (2 * n + 1) := by
        rw [Nat.mul_comm (2 * n + 2) (2 * n + 1)]; exact h1
      have heq : 2 * ((2 * n + 2) * (2 * n + 1) / 2) =
          2 * (3 * (n * (n + 1) / 2) + (n + 1) * (n + 1 + 1) / 2) := by linarith
      exact Nat.eq_of_mul_eq_mul_left two_pos heq
  have ht1 : (∑' b : ℤ, QAnalogue.jacobiTerm 1 a (e (true, b))) = ramanujanF (a ^ 3) a :=
    tsum_congr hodd
  have ht2 : (∑' b : ℤ, QAnalogue.jacobiTerm 1 a (e (false, b))) = ramanujanF (a ^ 3) a :=
    tsum_congr heven
  rw [ht1, ht2, ← two_mul, ramanujanF_comm]

/-! ### Special Theta Function Series Expansions -/

/-- Bilateral series expansion $\varphi(q) = \sum_{n \in \mathbb{Z}} q^{n^2}$. -/
theorem phiC_eq_tsum {q : ℂ} : phiC q = ∑' n : ℤ, q ^ n.natAbs ^ 2 := by
  rw [phiC_def, ramanujanF_def]
  refine tsum_congr fun n ↦ ?_
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, jacobiTerm_natCast, Int.natAbs_natCast, ← pow_add]
    congr 1
    have h1 := nat_tri_mul_two k; have h2 := nat_triPred_mul_two k
    have heq : 2 * (k * (k + 1) / 2 + k * (k - 1) / 2) = 2 * k ^ 2 := by
      rw [mul_add, h1, h2]; rcases k with _ | m <;> [simp; (simp only [Nat.add_sub_cancel]; ring)]
    exact Nat.eq_of_mul_eq_mul_left two_pos heq
  | negSucc k =>
    rw [jacobiTerm_negSucc, Int.natAbs_negSucc, ← pow_add]
    congr 1
    have h1 := nat_tri_mul_two k; have h2 := nat_tri_mul_two (k + 1)
    have heq : 2 * (k * (k + 1) / 2 + (k + 1) * (k + 1 + 1) / 2) = 2 * (k + 1) ^ 2 := by
      rw [mul_add, h1, h2]; ring
    exact Nat.eq_of_mul_eq_mul_left two_pos heq

/-- Nonvanishing $\varphi(q) \ne 0$ for $\lVert q \rVert < 1$. -/
theorem phiC_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : phiC q ≠ 0 := by
  have hq2 : ‖q * q‖ < 1 := by
    rw [norm_mul, ← sq]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  rw [phiC_def, ramanujanF_eq_qPochhammerInf hq2]
  have h1 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (show ‖-q‖ < 1 by simpa using hq)
  have h2 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  exact mul_ne_zero (mul_ne_zero h1 h1) h2

/-- Series expansion $\psi(q) = \sum_{n=0}^{\infty} q^{n(n+1)/2}$ for $\lVert q \rVert < 1$. -/
theorem psiC_eq_tsum_nat {q : ℂ} (hq : ‖q‖ < 1) :
    psiC q = ∑' n : ℕ, q ^ (n * (n + 1) / 2) := by
  have h1 := ramanujanF_one_left hq
  rw [← psiC_def] at h1
  have hs : Summable (QAnalogue.jacobiTerm 1 q) :=
    (summable_norm_jacobiTerm (a := 1) (b := q) (by simpa using hq)).of_norm
  let e : Bool × ℕ ≃ ℤ :=
    { toFun := fun p ↦ if p.1 then ((p.2 + 1 : ℕ) : ℤ) else -((p.2 : ℕ) : ℤ)
      invFun := fun n ↦ if 0 < n then (true, (n - 1).toNat) else (false, (-n).toNat)
      left_inv := by rintro ⟨_ | _, k⟩ <;> simp
      right_inv := fun n ↦ by by_cases h : 0 < n <;> [simp [h]; (simp [h]; omega)] }
  have hs_e : Summable fun p : Bool × ℕ ↦ QAnalogue.jacobiTerm 1 q (e p) :=
    e.summable_iff.mpr hs
  have hsum : ramanujanF 1 q =
      (∑' k : ℕ, q ^ (k * (k + 1) / 2)) + (∑' k : ℕ, q ^ (k * (k + 1) / 2)) := by
    rw [ramanujanF_def, ← e.tsum_eq, hs_e.tsum_prod, tsum_fintype, Fintype.sum_bool]
    congr 1
    · refine tsum_congr fun k ↦ ?_
      change jacobiTerm 1 q ((k + 1 : ℕ) : ℤ) = q ^ (k * (k + 1) / 2)
      rw [jacobiTerm_natCast, one_pow, one_mul, Nat.add_sub_cancel, Nat.mul_comm (k + 1) k]
    · refine tsum_congr fun k ↦ ?_
      rcases k with _ | m
      · simp [e]
      · change jacobiTerm 1 q (Int.negSucc m) = q ^ ((m + 1) * (m + 2) / 2)
        rw [jacobiTerm_negSucc, one_pow, one_mul]
  rw [hsum, ← two_mul] at h1
  exact mul_left_cancel₀ (two_ne_zero (α := ℂ)) h1.symm

/-- Bilateral series expansion $\psi(q) = \sum_{n \in \mathbb{Z}} q^{n(2n+1)}$. -/
theorem psiC_eq_tsum_int {q : ℂ} :
    psiC q = ∑' n : ℤ, q ^ (n * (2 * n + 1)).toNat := by
  rw [psiC_def, ramanujanF_def, ← (Equiv.neg ℤ).tsum_eq fun n : ℤ ↦ q ^ (n * (2 * n + 1)).toNat]
  refine tsum_congr fun n ↦ ?_
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, jacobiTerm_natCast, ← pow_mul, ← pow_add]
    have ht : ((-((k : ℤ))) * (2 * (-((k : ℤ))) + 1)).toNat = k * (2 * k - 1) := by
      rcases k with _ | m
      · simp
      · have heq : (-((m + 1 : ℕ) : ℤ)) * (2 * (-((m + 1 : ℕ) : ℤ)) + 1) =
            (((m + 1) * (2 * (m + 1) - 1) : ℕ) : ℤ) := by
          zify [show 1 ≤ 2 * (m + 1) by omega]; ring
        rw [heq, Int.toNat_natCast]
    rw [Equiv.neg_apply, ht]; congr 1
    have h1 := nat_tri_mul_two k; have h2 := nat_triPred_mul_two k
    have heq : 2 * (k * (k + 1) / 2 + 3 * (k * (k - 1) / 2)) = 2 * (k * (2 * k - 1)) := by
      rw [mul_add, h1, mul_left_comm 2 3, h2]
      rcases k with _ | m
      · simp
      · simp only [Nat.add_sub_cancel]; zify [show 1 ≤ 2 * (m + 1) by omega]; ring
    exact Nat.eq_of_mul_eq_mul_left two_pos heq
  | negSucc k =>
    rw [jacobiTerm_negSucc, ← pow_mul, ← pow_add]
    have ht : (-Int.negSucc k * (2 * -Int.negSucc k + 1)).toNat = (k + 1) * (2 * k + 3) := by
      rw [Int.negSucc_eq, show -(-(k + 1 : ℤ)) * (2 * -(-(k + 1 : ℤ)) + 1) =
        (((k + 1) * (2 * k + 3) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    rw [Equiv.neg_apply, ht]; congr 1
    have h1 := nat_tri_mul_two k; have h2 := nat_tri_mul_two (k + 1)
    have heq : 2 * (k * (k + 1) / 2 + 3 * ((k + 1) * (k + 1 + 1) / 2)) =
        2 * ((k + 1) * (2 * k + 3)) := by
      rw [mul_add, h1, mul_left_comm 2 3, h2]; ring
    exact Nat.eq_of_mul_eq_mul_left two_pos heq

/-- Bilateral triangular sum $\sum_{n \in \mathbb{Z}} q^{n(n+1)/2} = 2 \psi(q)$
for $\lVert q \rVert < 1$. -/
theorem tsum_tri_int_eq_two_mul_psiC {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℤ, q ^ (n * (n + 1) / 2).toNat) = 2 * psiC q := by
  rw [psiC_def, ← ramanujanF_one_left hq, ramanujanF_comm, ramanujanF_def]
  refine tsum_congr fun n ↦ ?_
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, jacobiTerm_natCast, one_pow, mul_one]
    have hnat : ((k : ℤ) * ((k : ℤ) + 1)) = ((k * (k + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [int_ediv_two_eq_natCast hnat, Int.toNat_natCast]
  | negSucc k =>
    rw [jacobiTerm_negSucc, one_pow, mul_one]
    have hnat : Int.negSucc k * (Int.negSucc k + 1) = ((k * (k + 1) : ℕ) : ℤ) := by
      rw [Int.negSucc_eq]; push_cast; ring
    rw [int_ediv_two_eq_natCast hnat, Int.toNat_natCast]

/-- Bilateral series expansion $X(q) = \sum_{x \in \mathbb{Z}} q^{x(3x+1)/2}$. -/
theorem thetaXC_eq_tsum {q : ℂ} :
    thetaXC q = ∑' x : ℤ, q ^ (x * (3 * x + 1) / 2).toNat := by
  rw [thetaXC_def, ramanujanF_def,
    ← (Equiv.neg ℤ).tsum_eq fun x : ℤ ↦ q ^ (x * (3 * x + 1) / 2).toNat]
  refine tsum_congr fun x ↦ ?_
  cases x with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, jacobiTerm_natCast, ← pow_mul, ← pow_add]
    have ht : ((-((k : ℤ))) * (3 * (-((k : ℤ))) + 1) / 2).toNat = k * (3 * k - 1) / 2 := by
      rcases k with _ | m
      · simp
      · have hnat : (-((m + 1 : ℕ) : ℤ)) * (3 * (-((m + 1 : ℕ) : ℤ)) + 1) =
            (((m + 1) * (3 * (m + 1) - 1) : ℕ) : ℤ) := by
          zify [show 1 ≤ 3 * (m + 1) by omega]; ring
        rw [int_ediv_two_eq_natCast hnat, Int.toNat_natCast]
    rw [Equiv.neg_apply, ht]; congr 1
    have h1 := nat_tri_mul_two k; have h2 := nat_triPred_mul_two k
    have h3 : 2 * (k * (3 * k - 1) / 2) = k * (3 * k - 1) := by
      rcases k with _ | m
      · simp
      · obtain ⟨t, ht'⟩ := Nat.even_mul_succ_self m
        rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega]
        have : (m + 1) * (3 * m + 2) = 2 * (t + m * m + 2 * m + 1) := by nlinarith
        omega
    have heq : 2 * (k * (k + 1) / 2 + 2 * (k * (k - 1) / 2)) = 2 * (k * (3 * k - 1) / 2) := by
      rw [mul_add, h1, mul_left_comm 2 2, h2, h3]
      rcases k with _ | m
      · simp
      · simp only [Nat.add_sub_cancel]; zify [show 1 ≤ 3 * (m + 1) by omega]; ring
    exact Nat.eq_of_mul_eq_mul_left two_pos heq
  | negSucc k =>
    rw [jacobiTerm_negSucc, ← pow_mul, ← pow_add]
    have ht : (-Int.negSucc k * (3 * -Int.negSucc k + 1) / 2).toNat =
        (k + 1) * (3 * k + 4) / 2 := by
      have hnat : (-Int.negSucc k) * (3 * (-Int.negSucc k) + 1) =
          (((k + 1) * (3 * k + 4) : ℕ) : ℤ) := by
        rw [Int.negSucc_eq]; push_cast; ring
      rw [int_ediv_two_eq_natCast hnat, Int.toNat_natCast]
    rw [Equiv.neg_apply, ht]; congr 1
    have h1 := nat_tri_mul_two k; have h2 := nat_tri_mul_two (k + 1)
    have h3 : 2 * ((k + 1) * (3 * k + 4) / 2) = (k + 1) * (3 * k + 4) := by
      obtain ⟨t, ht'⟩ := Nat.even_mul_succ_self k
      have : (k + 1) * (3 * k + 4) = 2 * (t + k * k + 3 * k + 2) := by nlinarith
      omega
    have heq : 2 * (k * (k + 1) / 2 + 2 * ((k + 1) * (k + 1 + 1) / 2)) =
        2 * ((k + 1) * (3 * k + 4) / 2) := by
      rw [mul_add, h1, mul_left_comm 2 2, h2, h3]; ring
    exact Nat.eq_of_mul_eq_mul_left two_pos heq

/-- Series expansion $f(-q) = \sum_{n \in \mathbb{Z}} (-1)^n q^{n(3n+1)/2}$. -/
theorem fNegC_eq_tsum {q : ℂ} :
    fNegC q = ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2).toNat := by
  rw [fNegC_def, ramanujanF_def,
    ← (Equiv.neg ℤ).tsum_eq fun n : ℤ ↦ (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2).toNat]
  refine tsum_congr fun n ↦ ?_
  rw [Equiv.neg_apply, jacobiTerm_neg_neg]
  congr 1
  · rw [neg_one_zpow_natAbs (-n), Int.natAbs_neg]
  · cases n with
    | ofNat k =>
      rw [Int.ofNat_eq_natCast, jacobiTerm_natCast, ← pow_mul, ← pow_add]
      have ht : ((-((k : ℤ))) * (3 * (-((k : ℤ))) + 1) / 2).toNat = k * (3 * k - 1) / 2 := by
        rcases k with _ | m
        · simp
        · have hnat : (-((m + 1 : ℕ) : ℤ)) * (3 * (-((m + 1 : ℕ) : ℤ)) + 1) =
              (((m + 1) * (3 * (m + 1) - 1) : ℕ) : ℤ) := by
            zify [show 1 ≤ 3 * (m + 1) by omega]; ring
          rw [int_ediv_two_eq_natCast hnat, Int.toNat_natCast]
      rw [ht]; congr 1
      have h1 := nat_tri_mul_two k; have h2 := nat_triPred_mul_two k
      have h3 : 2 * (k * (3 * k - 1) / 2) = k * (3 * k - 1) := by
        rcases k with _ | m
        · simp
        · obtain ⟨t, ht'⟩ := Nat.even_mul_succ_self m
          rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega]
          have : (m + 1) * (3 * m + 2) = 2 * (t + m * m + 2 * m + 1) := by nlinarith
          omega
      have heq : 2 * (k * (k + 1) / 2 + 2 * (k * (k - 1) / 2)) = 2 * (k * (3 * k - 1) / 2) := by
        rw [mul_add, h1, mul_left_comm 2 2, h2, h3]
        rcases k with _ | m
        · simp
        · simp only [Nat.add_sub_cancel]; zify [show 1 ≤ 3 * (m + 1) by omega]; ring
      exact Nat.eq_of_mul_eq_mul_left two_pos heq
    | negSucc k =>
      rw [jacobiTerm_negSucc, ← pow_mul, ← pow_add]
      have ht : (-Int.negSucc k * (3 * -Int.negSucc k + 1) / 2).toNat =
          (k + 1) * (3 * k + 4) / 2 := by
        have hnat : (-Int.negSucc k) * (3 * (-Int.negSucc k) + 1) =
            (((k + 1) * (3 * k + 4) : ℕ) : ℤ) := by
          rw [Int.negSucc_eq]; push_cast; ring
        rw [int_ediv_two_eq_natCast hnat, Int.toNat_natCast]
      rw [ht]; congr 1
      have h1 := nat_tri_mul_two k; have h2 := nat_tri_mul_two (k + 1)
      have h3 : 2 * ((k + 1) * (3 * k + 4) / 2) = (k + 1) * (3 * k + 4) := by
        obtain ⟨t, ht'⟩ := Nat.even_mul_succ_self k
        have : (k + 1) * (3 * k + 4) = 2 * (t + k * k + 3 * k + 2) := by nlinarith
        omega
      have heq : 2 * (k * (k + 1) / 2 + 2 * ((k + 1) * (k + 1 + 1) / 2)) =
          2 * ((k + 1) * (3 * k + 4) / 2) := by
        rw [mul_add, h1, mul_left_comm 2 2, h2, h3]; ring
      exact Nat.eq_of_mul_eq_mul_left two_pos heq

/-- Bilateral series expansion $Y(q) = \sum_{x \in \mathbb{Z}} q^{x(3x+2)}$. -/
theorem thetaYC_eq_tsum {q : ℂ} :
    thetaYC q = ∑' x : ℤ, q ^ (x * (3 * x + 2)).toNat := by
  rw [thetaYC_def, ramanujanF_def, ← (Equiv.neg ℤ).tsum_eq fun x : ℤ ↦ q ^ (x * (3 * x + 2)).toNat]
  refine tsum_congr fun x ↦ ?_
  cases x with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, jacobiTerm_natCast, ← pow_mul, ← pow_add]
    have ht : ((-((k : ℤ))) * (3 * (-((k : ℤ))) + 2)).toNat = k * (3 * k - 2) := by
      rcases k with _ | m
      · simp
      · have heq : (-((m + 1 : ℕ) : ℤ)) * (3 * (-((m + 1 : ℕ) : ℤ)) + 2) =
            (((m + 1) * (3 * (m + 1) - 2) : ℕ) : ℤ) := by
          zify [show 2 ≤ 3 * (m + 1) by omega]; ring
        rw [heq, Int.toNat_natCast]
    rw [Equiv.neg_apply, ht]; congr 1
    have h1 := nat_tri_mul_two k; have h2 := nat_triPred_mul_two k
    have heq : 2 * (k * (k + 1) / 2 + 5 * (k * (k - 1) / 2)) = 2 * (k * (3 * k - 2)) := by
      rw [mul_add, h1, mul_left_comm 2 5, h2]
      rcases k with _ | m
      · simp
      · simp only [Nat.add_sub_cancel]; zify [show 2 ≤ 3 * (m + 1) by omega]; ring
    exact Nat.eq_of_mul_eq_mul_left two_pos heq
  | negSucc k =>
    rw [jacobiTerm_negSucc, ← pow_mul, ← pow_add]
    have ht : (-Int.negSucc k * (3 * -Int.negSucc k + 2)).toNat = (k + 1) * (3 * k + 5) := by
      rw [Int.negSucc_eq, show -(-(k + 1 : ℤ)) * (3 * -(-(k + 1 : ℤ)) + 2) =
        (((k + 1) * (3 * k + 5) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    rw [Equiv.neg_apply, ht]; congr 1
    have h1 := nat_tri_mul_two k; have h2 := nat_tri_mul_two (k + 1)
    have heq : 2 * (k * (k + 1) / 2 + 5 * ((k + 1) * (k + 1 + 1) / 2)) =
        2 * ((k + 1) * (3 * k + 5)) := by
      rw [mul_add, h1, mul_left_comm 2 5, h2]; ring
    exact Nat.eq_of_mul_eq_mul_left two_pos heq

end Papers.arxiv_2410_13555
