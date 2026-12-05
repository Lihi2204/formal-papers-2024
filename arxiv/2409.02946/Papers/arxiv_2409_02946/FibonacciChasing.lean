module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Crista Arangala, Stephen Bailey, Kristen
   Mazur, "Winning Lights Out with Fibonacci", arXiv:2409.02946 (v1),
   https://arxiv.org/abs/2409.02946. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.PisanoPeriod.Defs
public import PaperLib.NumberTheory.PisanoPeriod.Divisibility
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2409_02946.CylinderChasing

/-!
# Connecting Cylindrical One-Pass Light Chasing to Fibonacci Numbers

This module formalizes Section 4 (lines 138–242) of Arangala, Bailey, and Mazur
(`arXiv:2409.02946v1`), expressing the cylindrical one-pass light-chasing recurrence `S_i` in
terms of Fibonacci numbers and characterizing one-pass solvability via the restricted period
`\alpha(k)` (`LinearRecurrence.pisanoRank 1 1 k`):

1. **Cassini's Identity (`ArxivVersion1.tex:144-146`)**:
   `F_{i-1} * F_{i+1} - F_i^2 = (-1)^i` for `i ≥ 1`.
2. **Theorem 4.1 (Fibonacci formula for `S_i`)**:
   `S_i = (-1)^i * q * F_i * F_{i+1}` for all `q : ℤ` and `i : ℕ`.
3. **Theorem 4.2 (Wall's Theorem 3)**:
   `F_i ≡ 0 (mod k)` if and only if `\alpha(k) ∣ i`.
4. **Theorem 4.3 (Sufficient condition for one-pass solvability)**:
   if `i ≡ 0 (mod \alpha(k))` or `i ≡ -1 (mod \alpha(k))`, then the cylindrical game with `i` rows,
   `n ≥ 3` columns, and `k ≥ 1` states is one-pass solvable.
5. **Theorem 4.4 (Integral-domain equivalence)**:
   when `\mathbb{Z}_k` is an integral domain (`IsDomain (ZMod k)`, `1 ≤ k`) and `1 ≤ q ≤ k - 1`,
   one-pass solvability holds if and only if `i ≡ 0 (mod \alpha(k))` or `i ≡ -1 (mod \alpha(k))`,
   together with the worked cases `k = 2` (`\alpha(2) = 3`) and `k = 3` (`\alpha(3) = 4`).

## Main declarations

* `Papers.arxiv_2409_02946.cassini_identity`: Cassini's identity (`ArxivVersion1.tex:144-146`).
* `Papers.arxiv_2409_02946.lightSeq_eq_fib`: closed-form formula (Theorem 4.1).
* `Papers.arxiv_2409_02946.fibRestrictedPeriod`: restricted period `\alpha(k)` of Fibonacci mod
  `k`.
* `Papers.arxiv_2409_02946.fib_modEq_zero_iff_restrictedPeriod_dvd`: Theorem 4.2 (Wall's Theorem 3).
* `Papers.arxiv_2409_02946.isOnePassSolvable_of_restrictedPeriod_dvd`: sufficient condition
  (Theorem 4.3).
* `Papers.arxiv_2409_02946.isOnePassSolvable_iff_of_isDomain`: integral-domain characterization
  (Theorem 4.4).

## Source correspondence

* `ArxivVersion1.tex`:
  * Cassini's Identity (lines 144–146): `cassini_identity_succ`, `cassini_identity`.
  * Theorem 4.1 (lines 159–196): `lightSeq_eq_fib`.
  * Theorem 4.2 (lines 205–206, Theorem 3 of Wall 1960):
    `fibRestrictedPeriod`, `fib_modEq_zero_iff_restrictedPeriod_dvd`,
    `fib_zmod_eq_zero_iff_restrictedPeriod_dvd`.
  * Theorem 4.3 (lines 225–230): `isOnePassSolvable_of_restrictedPeriod_dvd`,
    `isOnePassSolvable_of_intModEq_restrictedPeriod`.
  * Theorem 4.4 (lines 238–239): `isOnePassSolvable_iff_of_isDomain`,
    `isOnePassSolvable_iff_of_prime`.
  * Line 198 (`k = 2`) and Line 241 (`k = 3`): `twoStates_onePassSolvable_iff`,
    `threeStates_onePassSolvable_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2409_02946

section CassiniAndFibonacciFormula

/-- Shifted Cassini identity for Fibonacci numbers: `F_n * F_{n+2} - F_{n+1}^2 = (-1)^(n+1)` for
all `n : ℕ`. -/
theorem cassini_identity_succ (n : ℕ) :
    (Nat.fib n : ℤ) * (Nat.fib (n + 2) : ℤ) - (Nat.fib (n + 1) : ℤ) ^ 2 =
      (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero =>
    simp [Nat.fib_zero, Nat.fib_one, Nat.fib_two]
  | succ n ih =>
    have hfib2 : (Nat.fib (n + 3) : ℤ) = (Nat.fib (n + 2) : ℤ) + (Nat.fib (n + 1) : ℤ) := by
      exact_mod_cast (Nat.fib_add_two (n := n + 1)).trans (add_comm _ _)
    have hfib1 : (Nat.fib (n + 2) : ℤ) = (Nat.fib (n + 1) : ℤ) + (Nat.fib n : ℤ) := by
      exact_mod_cast (Nat.fib_add_two (n := n)).trans (add_comm _ _)
    calc
      (Nat.fib (n + 1) : ℤ) * (Nat.fib (n + 3) : ℤ) - (Nat.fib (n + 2) : ℤ) ^ 2
          = -((Nat.fib n : ℤ) * (Nat.fib (n + 2) : ℤ) - (Nat.fib (n + 1) : ℤ) ^ 2) := by
            rw [hfib2, hfib1]
            ring
      _ = -((-1 : ℤ) ^ (n + 1)) := by rw [ih]
      _ = (-1 : ℤ) ^ (n + 2) := by rw [pow_succ]; ring

/-- **Cassini's Identity (`ArxivVersion1.tex:144-146`).** For every `i ≥ 1`,
`F_{i-1} * F_{i+1} - F_i^2 = (-1)^i`. -/
theorem cassini_identity {i : ℕ} (hi : 1 ≤ i) :
    (Nat.fib (i - 1) : ℤ) * (Nat.fib (i + 1) : ℤ) - (Nat.fib i : ℤ) ^ 2 = (-1 : ℤ) ^ i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  simpa [Nat.add_sub_cancel] using cassini_identity_succ n

/-- **Theorem 4.1.** For all `q : ℤ` and `i : ℕ`, the row-state
recurrence `S_i` satisfies `S_i = (-1)^i * q * F_i * F_{i+1}`. -/
theorem lightSeq_eq_fib (q : ℤ) (i : ℕ) :
    lightSeq q i = (-1 : ℤ) ^ i * q * (Nat.fib i : ℤ) * (Nat.fib (i + 1) : ℤ) := by
  induction i using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    simp [Nat.fib_one, Nat.fib_two]
  | more n ih0 ih1 =>
    rw [lightSeq_add_two, ih0, ih1, show n + 1 + 1 = n + 2 by omega]
    have hfib1 : (Nat.fib (n + 2) : ℤ) = (Nat.fib (n + 1) : ℤ) + (Nat.fib n : ℤ) := by
      exact_mod_cast (Nat.fib_add_two (n := n)).trans (add_comm _ _)
    have hfib2 : (Nat.fib (n + 3) : ℤ) = (Nat.fib (n + 2) : ℤ) + (Nat.fib (n + 1) : ℤ) := by
      exact_mod_cast (Nat.fib_add_two (n := n + 1)).trans (add_comm _ _)
    have hcass := cassini_identity_succ n
    have hpow2 : (-1 : ℤ) ^ (n + 2) = (-1 : ℤ) ^ n := by
      rw [pow_add]
      norm_num
    have hpow1 : (-1 : ℤ) ^ (n + 1) = -((-1 : ℤ) ^ n) := by
      rw [pow_succ]
      ring
    calc
      -q - (-1 : ℤ) ^ n * q * (Nat.fib n : ℤ) * (Nat.fib (n + 1) : ℤ) -
          3 * ((-1 : ℤ) ^ (n + 1) * q * (Nat.fib (n + 1) : ℤ) * (Nat.fib (n + 2) : ℤ))
          = (-1 : ℤ) ^ (n + 2) * q *
              ((-1 : ℤ) ^ (n + 1) - (Nat.fib n : ℤ) * (Nat.fib (n + 1) : ℤ) +
                3 * (Nat.fib (n + 1) : ℤ) * (Nat.fib (n + 2) : ℤ)) := by
            rw [hpow2, hpow1]
            ring_nf
            rw [mul_comm n 2, pow_mul]
            norm_num
            ring
      _ = (-1 : ℤ) ^ (n + 2) * q *
            (((Nat.fib n : ℤ) * (Nat.fib (n + 2) : ℤ) - (Nat.fib (n + 1) : ℤ) ^ 2) -
              (Nat.fib n : ℤ) * (Nat.fib (n + 1) : ℤ) +
              3 * (Nat.fib (n + 1) : ℤ) * (Nat.fib (n + 2) : ℤ)) := by
            rw [← hcass]
      _ = (-1 : ℤ) ^ (n + 2) * q * (Nat.fib (n + 2) : ℤ) * (Nat.fib (n + 3) : ℤ) := by
            rw [hfib2, hfib1]
            ring

end CassiniAndFibonacciFormula

section RestrictedPeriodSolvability

/-- The restricted period `\alpha(k)` (rank of apparition) of the Fibonacci sequence modulo `k`:
the least positive integer `r ≥ 1` such that `F_r ≡ 0 (mod k)` when `1 ≤ k` (and `0` at `k = 0`),
instantiating `LinearRecurrence.pisanoRank 1 1 k`. -/
noncomputable def fibRestrictedPeriod (k : ℕ) : ℕ :=
  LinearRecurrence.pisanoRank 1 1 k

/-- Definitional unfolding of `fibRestrictedPeriod`. -/
theorem fibRestrictedPeriod_def (k : ℕ) :
    fibRestrictedPeriod k = LinearRecurrence.pisanoRank 1 1 k :=
  rfl

/-- Boundary value `fibRestrictedPeriod 0 = 0`. -/
@[simp, grind =]
theorem fibRestrictedPeriod_zero : fibRestrictedPeriod 0 = 0 :=
  LinearRecurrence.pisanoRank_zero 1 1

/-- Boundary value `fibRestrictedPeriod 1 = 1`. -/
@[simp, grind =]
theorem fibRestrictedPeriod_one : fibRestrictedPeriod 1 = 1 :=
  LinearRecurrence.pisanoRank_one 1 1

/-- Positivity `0 < fibRestrictedPeriod k` for `1 ≤ k`. -/
theorem fibRestrictedPeriod_pos {k : ℕ} (hk : 1 ≤ k) : 0 < fibRestrictedPeriod k :=
  LinearRecurrence.pisanoRank_pos hk (by simp)

/-- **Theorem 4.2 (Theorem 3 of Wall 1960).** For every modulus `k` and index `i`,
`F_i ≡ 0 (mod k)` (`k ∣ Nat.fib i`) if and only if `i ≡ 0 (mod \alpha(k))`
(`fibRestrictedPeriod k ∣ i`). -/
theorem fib_modEq_zero_iff_restrictedPeriod_dvd (k i : ℕ) :
    k ∣ Nat.fib i ↔ fibRestrictedPeriod k ∣ i := by
  rw [fibRestrictedPeriod_def]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Nat.fib_eq_zero]
  · exact PaperLib.LinearRecurrence.fib_dvd_iff_pisanoRank_dvd hk i

/-- Residue-ring form of Theorem 4.2 (Wall's Theorem 3): `(Nat.fib i : ZMod k) = 0` if and
only if `fibRestrictedPeriod k ∣ i`. -/
theorem fib_zmod_eq_zero_iff_restrictedPeriod_dvd (k i : ℕ) :
    (Nat.fib i : ZMod k) = 0 ↔ fibRestrictedPeriod k ∣ i := by
  rw [ZMod.natCast_eq_zero_iff, fib_modEq_zero_iff_restrictedPeriod_dvd]

/-- **Theorem 4.3.** A cylindrical Lights Out game with `i` rows, `n ≥ 3`
columns, and `k ≥ 1` light states starting uniformly at `-q (mod k)` is one-pass solvable if
`i ≡ 0 (mod \alpha(k))` or `i ≡ -1 (mod \alpha(k))` (`\alpha(k) ∣ i ∨ \alpha(k) ∣ i + 1`). -/
theorem isOnePassSolvable_of_restrictedPeriod_dvd {i n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (q : ℤ)
    (h : fibRestrictedPeriod k ∣ i ∨ fibRestrictedPeriod k ∣ i + 1) :
    IsOnePassSolvable i n k q := by
  rw [keyFact_onePassSolvable_iff_zmod hn hk q, lightSeq_eq_fib]
  push_cast
  rcases h with h0 | h1
  · have hF : (Nat.fib i : ZMod k) = 0 :=
      (fib_zmod_eq_zero_iff_restrictedPeriod_dvd k i).mpr h0
    simp [hF]
  · have hF : (Nat.fib (i + 1) : ZMod k) = 0 :=
      (fib_zmod_eq_zero_iff_restrictedPeriod_dvd k (i + 1)).mpr h1
    simp [hF]

/-- Integer-congruence phrasing of Theorem 4.3: if `(i : ℤ) ≡ 0 [ZMOD \alpha(k)]` or
`(i : ℤ) ≡ -1 [ZMOD \alpha(k)]`, then the cylindrical game is one-pass solvable. -/
theorem isOnePassSolvable_of_intModEq_restrictedPeriod {i n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (q : ℤ)
    (h : (i : ℤ) ≡ 0 [ZMOD fibRestrictedPeriod k] ∨
      (i : ℤ) ≡ -1 [ZMOD fibRestrictedPeriod k]) :
    IsOnePassSolvable i n k q := by
  refine isOnePassSolvable_of_restrictedPeriod_dvd hn hk q ?_
  rcases h with h0 | h1
  · left
    rw [Int.modEq_zero_iff_dvd] at h0
    exact Int.natCast_dvd_natCast.mp h0
  · right
    rw [Int.modEq_iff_dvd, show (-1 : ℤ) - (i : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast; ring,
      dvd_neg] at h1
    exact Int.natCast_dvd_natCast.mp h1

/-- **Theorem 4.4.** If `\mathbb{Z}_k` is an integral domain
(`[IsDomain (ZMod k)]` with `1 ≤ k`) and all lights start uniformly at `k - q` with
`1 ≤ q ≤ k - 1`, then a cylindrical Lights Out game with `i` rows, `n ≥ 3` columns, and `k`
states is one-pass solvable if and only if `i ≡ 0 (mod \alpha(k))` or `i ≡ -1 (mod \alpha(k))`. -/
theorem isOnePassSolvable_iff_of_isDomain {i n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    [IsDomain (ZMod k)] {q : ℤ} (hq1 : 1 ≤ q) (hq2 : q ≤ (k : ℤ) - 1) :
    IsOnePassSolvable i n k q ↔
      fibRestrictedPeriod k ∣ i ∨ fibRestrictedPeriod k ∣ i + 1 := by
  refine ⟨fun hsolv ↦ ?_, isOnePassSolvable_of_restrictedPeriod_dvd hn hk q⟩
  rw [keyFact_onePassSolvable_iff_zmod hn hk q, lightSeq_eq_fib] at hsolv
  push_cast at hsolv
  have hsign : (-1 : ZMod k) ^ i ≠ 0 := (isUnit_one.neg.pow i).ne_zero
  have hq_ne : (q : ZMod k) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hdvd
    have := Int.le_of_dvd (by omega) hdvd
    omega
  have hprod : (Nat.fib i : ZMod k) * (Nat.fib (i + 1) : ZMod k) = 0 := by
    have h1 : ((-1 : ZMod k) ^ i * (q : ZMod k)) *
        ((Nat.fib i : ZMod k) * (Nat.fib (i + 1) : ZMod k)) = 0 := by
      simpa [mul_assoc] using hsolv
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hsign hq_ne)
  rcases mul_eq_zero.mp hprod with hF0 | hF1
  · exact Or.inl ((fib_zmod_eq_zero_iff_restrictedPeriod_dvd k i).mp hF0)
  · exact Or.inr ((fib_zmod_eq_zero_iff_restrictedPeriod_dvd k (i + 1)).mp hF1)

/-- Prime-modulus specialization of Theorem 4.4: when `k` is prime and all lights
start uniformly at `k - q` with `1 ≤ q ≤ k - 1`, one-pass solvability holds if and only if
`i ≡ 0 (mod \alpha(k))` or `i ≡ -1 (mod \alpha(k))`. -/
theorem isOnePassSolvable_iff_of_prime {i n k : ℕ} (hn : 3 ≤ n) (hk : k.Prime)
    {q : ℤ} (hq1 : 1 ≤ q) (hq2 : q ≤ (k : ℤ) - 1) :
    IsOnePassSolvable i n k q ↔
      fibRestrictedPeriod k ∣ i ∨ fibRestrictedPeriod k ∣ i + 1 := by
  have hk1 : 1 ≤ k := hk.pos
  refine ⟨fun hsolv ↦ ?_, isOnePassSolvable_of_restrictedPeriod_dvd hn hk1 q⟩
  rw [keyFact_onePassSolvable_iff_zmod hn hk1 q, lightSeq_eq_fib] at hsolv
  push_cast at hsolv
  have hu_sign : IsUnit ((-1 : ZMod k) ^ i) := isUnit_one.neg.pow i
  have hu_q : IsUnit (q : ZMod k) := by
    have hq_eq : (q : ZMod k) = ((q.toNat : ℕ) : ZMod k) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [hq_eq, ZMod.isUnit_iff_coprime]
    refine (hk.coprime_iff_not_dvd.mpr ?_).symm
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hprod : (Nat.fib i * Nat.fib (i + 1) : ZMod k) = 0 := by
    have h1 : ((-1 : ZMod k) ^ i * (q : ZMod k)) *
        (Nat.fib i * Nat.fib (i + 1) : ZMod k) = 0 := by
      simpa [mul_assoc] using hsolv
    exact (hu_sign.mul hu_q).mul_right_eq_zero.mp h1
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hprod
  rcases hk.dvd_mul.mp hprod with hF0 | hF1
  · exact Or.inl ((fib_modEq_zero_iff_restrictedPeriod_dvd k i).mp hF0)
  · exact Or.inr ((fib_modEq_zero_iff_restrictedPeriod_dvd k (i + 1)).mp hF1)

private lemma fibRestrictedPeriod_eq_of_witness {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hdvd : k ∣ Nat.fib r) (hlt : ∀ j : Fin r, 1 ≤ j.1 → ¬ k ∣ Nat.fib j.1) :
    fibRestrictedPeriod k = r := by
  have hr_dvd : fibRestrictedPeriod k ∣ r :=
    (fib_modEq_zero_iff_restrictedPeriod_dvd k r).mp hdvd
  have hle : fibRestrictedPeriod k ≤ r := Nat.le_of_dvd hr hr_dvd
  rcases eq_or_lt_of_le hle with heq | hlt_r
  · exact heq
  · exact absurd ((fib_modEq_zero_iff_restrictedPeriod_dvd k _).mpr dvd_rfl)
      (hlt ⟨fibRestrictedPeriod k, hlt_r⟩ (fibRestrictedPeriod_pos hk))

/-- Concrete evaluation `\alpha(2) = 3` and two-state characterization (line 198): with `2`
states (`q = 1`) and `n ≥ 3` columns, a board with `i` rows is one-pass solvable if and only if
`i % 3 = 0 ∨ i % 3 = 2` (i.e., `i ≡ 0` or `i ≡ -1 (mod 3)`). -/
theorem twoStates_onePassSolvable_iff {i n : ℕ} (hn : 3 ≤ n) :
    fibRestrictedPeriod 2 = 3 ∧
      (IsOnePassSolvable i n 2 1 ↔ i % 3 = 0 ∨ i % 3 = 2) := by
  have hα : fibRestrictedPeriod 2 = 3 :=
    fibRestrictedPeriod_eq_of_witness (by decide) (by decide) (by decide) (by decide)
  refine ⟨hα, ?_⟩
  rw [isOnePassSolvable_iff_of_prime hn Nat.prime_two (by decide) (by decide), hα,
    Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  omega

/-- Concrete evaluation `\alpha(3) = 4` and three-state characterization (line 241): with `3`
states (`1 ≤ q ≤ 2`) and `n ≥ 3` columns, a board with `i` rows is one-pass solvable if and only
if `i % 4 = 0 ∨ i % 4 = 3`. -/
theorem threeStates_onePassSolvable_iff {i n : ℕ} (hn : 3 ≤ n) {q : ℤ}
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    fibRestrictedPeriod 3 = 4 ∧
      (IsOnePassSolvable i n 3 q ↔ i % 4 = 0 ∨ i % 4 = 3) := by
  have hα : fibRestrictedPeriod 3 = 4 :=
    fibRestrictedPeriod_eq_of_witness (by decide) (by decide) (by decide) (by decide)
  refine ⟨hα, ?_⟩
  rw [isOnePassSolvable_iff_of_prime hn Nat.prime_three hq1 hq2, hα,
    Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  omega

end RestrictedPeriodSolvability

end Papers.arxiv_2409_02946
