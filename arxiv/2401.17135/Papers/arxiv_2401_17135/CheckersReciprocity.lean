module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Billiards, Checkers, and
   Quadratic Reciprocity", arXiv:2401.17135, https://arxiv.org/abs/2401.17135. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17135.CheckersInverse
public import Papers.arxiv_2401_17135.CheckersParity

import Mathlib.Tactic.Ring

/-!
# Checker-Count Formula for the Billiard Symbol and Parity Checkers Quadratic Reciprocity

This module completes the Parity Checkers development of Johan Wästlund's paper *Billiards,
Checkers, and Quadratic Reciprocity* (`arXiv:2401.17135v1`) under standard Lean axioms, connecting
the checker-count parity of bottom-row puzzle solutions to the generalized billiard and Legendre
symbols and deducing the Law of Quadratic Reciprocity directly via superposition of Parity
Checkers solutions:

1. **Bottom-row checker-count parity**: for positive coprime integers $m$ and $n$, superposing
   the single-pebble billiard split colorings `splitColoring` across all bottom-row light squares
   shows that the unique solution $c$ to `bottomRowPuzzle m n` on the $(m - 1) \times (n - 1)$
   checkerboard satisfies $(m \mid n) = (-1)^{\mathrm{checkerCount}(c)}$, and for prime
   $p \nmid m$ that $\left(\frac{m}{p}\right) = (-1)^{\mathrm{checkerCount}(c)}$ (so $c$ has an
   even number of checkers if and only if $m$ is a square modulo $p$).
2. **Parity Checkers proof of Quadratic Reciprocity**: for odd coprime integers $m$ and $n$,
   transposing identifies the leftmost-column puzzle `leftColPuzzle m n` with $(n \mid m)$, while
   modulo-$2$ superposition of the bottom-row and leftmost-column solutions produces the unique
   solution `oddGridChecker m n` to `bottomAndLeftPuzzle m n` of cardinality
   $(m - 1)(n - 1) / 4$, yielding
   $$(m \mid n)(n \mid m) = (-1)^{(m - 1)(n - 1) / 4}$$
   and hence the Law of Quadratic Reciprocity for distinct odd primes $p$ and $q$ without
   importing any external reciprocity theorem.
3. **Concrete $6 \times 10$ superposition witness** (`m = 7, n = 11`): explicit verification of
   the $17$-checker bottom-row solution, the $18$-checker leftmost-column solution, their
   modulo-$2$ superposition into the $15$-checker regular odd-grid pattern `oddGridChecker 7 11`,
   and the resulting reciprocity identity $(7 \mid 11)(11 \mid 7) = (-1)^{15} = -1$.

## Main declarations

* `Papers.arxiv_2401_17135.neg_one_pow_checkerCount_splitColoring`: single-pebble checker-count
  sign identity `(-1) ^ checkerCount (checkerOfColoring (splitColoring ...)) =
  bottomBounceSign m n (2 * k)`.
* `Papers.arxiv_2401_17135.billiardSym_eq_neg_one_pow_checkerCount`,
  `Papers.arxiv_2401_17135.legendreSym_eq_neg_one_pow_checkerCount`,
  `Papers.arxiv_2401_17135.even_checkerCount_iff_isSquare_zmod`: bottom-row puzzle checker-count
  parity formulas for `billiardSym m n` and `legendreSym p m`.
* `Papers.arxiv_2401_17135.billiardSym_leftColPuzzle_eq_neg_one_pow_checkerCount`:
  leftmost-column puzzle checker-count parity formula for `billiardSym n m`.
* `Papers.arxiv_2401_17135.billiardSym_reciprocity_via_checkers`,
  `Papers.arxiv_2401_17135.quadratic_reciprocity_via_checkers`,
  `Papers.arxiv_2401_17135.quadratic_reciprocity_mod_four`: general coprime-odd billiard
  reciprocity and the Law of Quadratic Reciprocity proved via Parity Checkers superposition.
* `Papers.arxiv_2401_17135.bottomCheckerSevenEleven`,
  `Papers.arxiv_2401_17135.leftCheckerSevenEleven`,
  `Papers.arxiv_2401_17135.bottomCheckerSevenEleven_add_leftCheckerSevenEleven`,
  `Papers.arxiv_2401_17135.billiardSym_seven_eleven_reciprocity_witness`,
  `Papers.arxiv_2401_17135.legendreSym_seven_eleven_reciprocity_witness`: concrete $6 \times 10$
  checkerboard (`m = 7, n = 11`) superposition and reciprocity witnesses.

## Source correspondence

* `main.tex` (`arXiv:2401.17135v1`): Section 1 (prime bottom-row parity characterization),
  Section 2, Theorem 2, Section 5, Theorem 11, and the final figure in Section 5.
-/

public section

namespace Papers.arxiv_2401_17135

/-! ### 1. Single-Pebble Parity and Bottom-Row Checker-Count Formula -/

private lemma neg_one_pow_checkerCount_sum {ι : Type*} {m n : ℕ} (s : Finset ι)
    (f : ι → CheckerConfig m n) :
    (-1 : ℤ) ^ checkerCount (∑ i ∈ s, f i) = ∏ i ∈ s, (-1 : ℤ) ^ checkerCount (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : checkerCount (0 : CheckerConfig m n) = 0 := by
      rw [checkerCount_def]
      simp
    simp [hzero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, neg_one_pow_checkerCount_add, ih, Finset.prod_insert ha]

private lemma bottomRowPuzzle_eq_sum_singleBottomPebble (m n : ℕ) :
    bottomRowPuzzle m n = ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), singleBottomPebble m n k := by
  ext u
  rw [bottomRowPuzzle_apply, Finset.sum_apply]
  by_cases hr0 : (u.1.1 : ℕ) = 0
  · have hpar := u.add_mod_two
    rw [hr0, Nat.zero_add] at hpar
    have hclt : (u.1.2 : ℕ) < n - 1 := u.1.2.isLt
    let k₀ : ℕ := (u.1.2 : ℕ) / 2 + 1
    have hk₀_mem : k₀ ∈ Finset.Icc 1 ((n - 1) / 2) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hk₀_col : 2 * k₀ - 1 = (u.1.2 : ℕ) := by omega
    simp only [hr0, ↓reduceIte]
    rw [Finset.sum_eq_single_of_mem k₀ hk₀_mem]
    · simp [singleBottomPebble_apply, hr0, hk₀_col]
    · intro k hk hne
      rw [Finset.mem_Icc] at hk
      have hcol_ne : (u.1.2 : ℕ) ≠ 2 * k - 1 := by omega
      simp [singleBottomPebble_apply, hr0, hcol_ne]
  · simp only [hr0, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [singleBottomPebble_apply, hr0]

/-- For coprime dimensions `m` and `n` (`1 < m`, `0 < n`), the checker-count sign
`(-1) ^ checkerCount` of the single-pebble solution induced by `splitColoring` at `(2 * k, 0)`
(`1 ≤ k`, `2 * k < n`) equals `bottomBounceSign m n (2 * k)`. -/
theorem neg_one_pow_checkerCount_splitColoring {m n k : ℕ} (hm : 1 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) (hk : 1 ≤ k) (hkn : 2 * k < n) :
    (-1 : ℤ) ^
        checkerCount (checkerOfColoring (splitColoring (by omega : 0 < m) hn hcop hk hkn)) =
      bottomBounceSign m n (2 * k) := by
  rw [splitColoring_def]
  exact neg_one_pow_checkerCount_pathPredColoring_lt hm hn hcop hk hkn
    (hcop.lcm_eq_mul ▸ bounceTime_mem_Ioo hcop hk hkn) (billiardPos_bounceTime hcop hk hkn)

/-- For positive coprime integers `m` and `n`, if `c` solves `bottomRowPuzzle m n` on the
`(m - 1) × (n - 1)` checkerboard, then `billiardSym m n = (-1) ^ checkerCount c`. -/
theorem billiardSym_eq_neg_one_pow_checkerCount {m n : ℕ} {c : CheckerConfig m n}
    (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (hc : IsPuzzleSolution m n (bottomRowPuzzle m n) c) :
    billiardSym m n = (-1 : ℤ) ^ checkerCount c := by
  rcases eq_or_lt_of_le (show 1 ≤ m by omega) with rfl | hm1
  · have hcount : checkerCount c = 0 := by
      rw [checkerCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro d _
      exact Fin.elim0 d.1.1
    rw [hcount, pow_zero, billiardSym_eq_prod_times hm hn hcop]
    refine Finset.prod_eq_one fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hlt : 2 * j * 1 < n := by omega
    rw [billiardDir_def, Nat.div_eq_of_lt hlt]
    rfl
  · set K := Finset.Icc 1 ((n - 1) / 2)
    let f : {k // k ∈ K} → CheckerConfig m n := fun k ↦
      checkerOfColoring
        (splitColoring hm hn hcop (Finset.mem_Icc.mp k.2).1
          (by have := (Finset.mem_Icc.mp k.2).2; omega))
    let cBot : CheckerConfig m n := ∑ k ∈ K.attach, f k
    have hcBot_sol : pebbleMap m n cBot = bottomRowPuzzle m n := by
      dsimp only [cBot, f]
      rw [map_sum]
      have hcongr :
          ∑ k ∈ K.attach,
              pebbleMap m n
                (checkerOfColoring
                  (splitColoring hm hn hcop (Finset.mem_Icc.mp k.2).1
                    (by have := (Finset.mem_Icc.mp k.2).2; omega))) =
            ∑ k ∈ K.attach, singleBottomPebble m n k.1 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact pebbleMap_checkerOfColoring_splitColoring hm1 hn hcop
          (Finset.mem_Icc.mp k.2).1 (by have := (Finset.mem_Icc.mp k.2).2; omega)
      rw [hcongr, Finset.sum_attach K (singleBottomPebble m n),
        ← bottomRowPuzzle_eq_sum_singleBottomPebble m n]
    have hc_eq : c = cBot :=
      (bijective_pebbleMap_of_coprime hm hn hcop).injective (hc.trans hcBot_sol.symm)
    rw [hc_eq, billiardSym_of_pos_of_coprime hm hn hcop]
    dsimp only [cBot]
    rw [neg_one_pow_checkerCount_sum]
    have hprod :
        ∏ k ∈ K.attach, (-1 : ℤ) ^ checkerCount (f k) =
          ∏ k ∈ K.attach, bottomBounceSign m n (2 * k.1) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      exact neg_one_pow_checkerCount_splitColoring hm1 hn hcop
        (Finset.mem_Icc.mp k.2).1 (by have := (Finset.mem_Icc.mp k.2).2; omega)
    rw [hprod, Finset.prod_attach K (fun k ↦ bottomBounceSign m n (2 * k))]

/-- For a prime `p` and positive `m` coprime to `p`, if `c` solves `bottomRowPuzzle m p` on the
`(m - 1) × (p - 1)` checkerboard, then `legendreSym p m = (-1) ^ checkerCount c`. -/
theorem legendreSym_eq_neg_one_pow_checkerCount {m p : ℕ} [Fact p.Prime]
    {c : CheckerConfig m p} (hm : 0 < m) (hcop : Nat.Coprime m p)
    (hc : IsPuzzleSolution m p (bottomRowPuzzle m p) c) :
    legendreSym p m = (-1 : ℤ) ^ checkerCount c := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  rw [← billiardSym_eq_legendreSym hm p,
    billiardSym_eq_neg_one_pow_checkerCount hm hp_pos hcop hc]

/-- For a prime `p` and positive `m` coprime to `p`, a solution `c` to `bottomRowPuzzle m p` has
an even number of checkers if and only if `m` is congruent to a square modulo `p`. -/
theorem even_checkerCount_iff_isSquare_zmod {m p : ℕ} [Fact p.Prime] {c : CheckerConfig m p}
    (hm : 0 < m) (hcop : Nat.Coprime m p)
    (hc : IsPuzzleSolution m p (bottomRowPuzzle m p) c) :
    Even (checkerCount c) ↔ IsSquare (m : ZMod p) := by
  have hp_prime : p.Prime := Fact.out
  have hndvd : ¬ p ∣ m := fun hdvd ↦
    hp_prime.not_dvd_one (hcop ▸ Nat.dvd_gcd hdvd (dvd_refl p))
  have hm_ne : ((m : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    exact hndvd ((ZMod.natCast_eq_zero_iff m p).mp (by exact_mod_cast h0))
  have hleg := legendreSym_eq_neg_one_pow_checkerCount hm hcop hc
  have hpow : (-1 : ℤ) ^ checkerCount c = 1 ↔ Even (checkerCount c) := by
    rcases Nat.even_or_odd' (checkerCount c) with ⟨t, ht | ht⟩ <;> rw [ht]
    · simp [pow_mul]
    · simp [pow_add, pow_mul, Nat.not_even_bit1]
  rw [← hpow, ← hleg, legendreSym.eq_one_iff p hm_ne, Int.cast_natCast]

/-! ### 2. Parity Checkers Proof of Quadratic Reciprocity -/

/-- For positive coprime integers `m` and `n`, if `c` solves `leftColPuzzle m n` on the
`(m - 1) × (n - 1)` checkerboard, then `billiardSym n m = (-1) ^ checkerCount c`. -/
theorem billiardSym_leftColPuzzle_eq_neg_one_pow_checkerCount {m n : ℕ}
    {c : CheckerConfig m n} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (hc : IsPuzzleSolution m n (leftColPuzzle m n) c) :
    billiardSym n m = (-1 : ℤ) ^ checkerCount c := by
  have htr := isPuzzleSolution_transpose hc
  have hpuz : leftColPuzzle m n ∘ transposeLightSquare n m = bottomRowPuzzle n m := by
    rw [leftColPuzzle_eq_bottomRowPuzzle_transpose]
    ext v
    have hid : transposeLightSquare m n (transposeLightSquare n m v) = v :=
      LightSquare.ext (Prod.swap_swap v.1)
    simp [hid]
  rw [hpuz] at htr
  rw [billiardSym_eq_neg_one_pow_checkerCount hn hm hcop.symm htr, checkerCount_transpose]

/-- Reciprocity for the generalized billiard symbol on odd coprime integers, proved via modulo-`2`
superposition of the bottom-row and leftmost-column Parity Checkers solutions into
`oddGridChecker m n`. -/
theorem billiardSym_reciprocity_via_checkers {m n : ℕ} (hm : Odd m) (hn : Odd n)
    (hcop : Nat.Coprime m n) :
    billiardSym m n * billiardSym n m = (-1 : ℤ) ^ ((m - 1) * (n - 1) / 4) := by
  have hm0 : 0 < m := hm.pos
  have hn0 : 0 < n := hn.pos
  obtain ⟨cBot, hcBot⟩ :=
    (existsUnique_isPuzzleSolution_of_coprime hm0 hn0 hcop (bottomRowPuzzle m n)).exists
  obtain ⟨cLeft, hcLeft⟩ :=
    (existsUnique_isPuzzleSolution_of_coprime hm0 hn0 hcop (leftColPuzzle m n)).exists
  have hsum_sol : IsPuzzleSolution m n (bottomAndLeftPuzzle m n) (cBot + cLeft) := by
    rw [bottomAndLeftPuzzle_eq_add]
    exact isPuzzleSolution_add hcBot hcLeft
  have hsum_eq : cBot + cLeft = oddGridChecker m n :=
    (existsUnique_isPuzzleSolution_of_coprime hm0 hn0 hcop (bottomAndLeftPuzzle m n)).unique
      hsum_sol (isPuzzleSolution_oddGridChecker hm hn)
  calc
    billiardSym m n * billiardSym n m
      = (-1 : ℤ) ^ checkerCount cBot * (-1 : ℤ) ^ checkerCount cLeft := by
          rw [billiardSym_eq_neg_one_pow_checkerCount hm0 hn0 hcop hcBot,
            billiardSym_leftColPuzzle_eq_neg_one_pow_checkerCount hm0 hn0 hcop hcLeft]
    _ = (-1 : ℤ) ^ checkerCount (cBot + cLeft) :=
          (neg_one_pow_checkerCount_add cBot cLeft).symm
    _ = (-1 : ℤ) ^ checkerCount (oddGridChecker m n) := by rw [hsum_eq]
    _ = (-1 : ℤ) ^ ((m - 1) * (n - 1) / 4) := by rw [checkerCount_oddGridChecker hm hn]

/-- **Law of Quadratic Reciprocity** proved via Parity Checkers: for distinct odd primes `p` and
`q`, `legendreSym q p * legendreSym p q = (-1) ^ ((p - 1) * (q - 1) / 4)`. -/
theorem quadratic_reciprocity_via_checkers (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1 : ℤ) ^ ((p - 1) * (q - 1) / 4) := by
  have hp_prime : p.Prime := Fact.out
  have hq_prime : q.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp
  have hq_odd : Odd q := hq_prime.odd_of_ne_two hq
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq
  rw [← billiardSym_eq_legendreSym hp_prime.pos q,
    ← billiardSym_eq_legendreSym hq_prime.pos p]
  exact billiardSym_reciprocity_via_checkers hp_odd hq_odd hcop

/-- Congruence-modulo-`4` formulation of the Law of Quadratic Reciprocity deduced from
`quadratic_reciprocity_via_checkers`: `legendreSym q p = legendreSym p q` when at least one of
`p` or `q` is congruent to `1` modulo `4`, and `legendreSym q p = -legendreSym p q` when both are
congruent to `3` modulo `4`. -/
theorem quadratic_reciprocity_mod_four (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    (p % 4 = 1 ∨ q % 4 = 1 → legendreSym q p = legendreSym p q) ∧
      (p % 4 = 3 ∧ q % 4 = 3 → legendreSym q p = -legendreSym p q) := by
  have hp_prime : p.Prime := Fact.out
  have hq_prime : q.Prime := Fact.out
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp_prime.odd_of_ne_two hp)
  have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hq_prime.odd_of_ne_two hq)
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq
  have hqr := quadratic_reciprocity_via_checkers p q hp hq hpq
  have hpm1 : legendreSym p q = 1 ∨ legendreSym p q = -1 := by
    rw [← billiardSym_eq_legendreSym hq_prime.pos p]
    exact billiardSym_eq_one_or_neg_one hq_prime.pos hp_prime.pos hcop.symm
  have hsq : legendreSym p q * legendreSym p q = 1 := by
    rcases hpm1 with h1 | h1 <;> simp [h1]
  have hrel : legendreSym q p = (-1 : ℤ) ^ ((p - 1) * (q - 1) / 4) * legendreSym p q := by
    calc
      legendreSym q p = legendreSym q p * (legendreSym p q * legendreSym p q) := by
        rw [hsq, mul_one]
      _ = (legendreSym q p * legendreSym p q) * legendreSym p q := by ring
      _ = (-1 : ℤ) ^ ((p - 1) * (q - 1) / 4) * legendreSym p q := by rw [hqr]
  have hp_ge : 1 ≤ p := hp_prime.pos
  have hq_ge : 1 ≤ q := hq_prime.pos
  constructor
  · rintro (hp4 | hq4)
    · obtain ⟨a, ha⟩ : ∃ a, p - 1 = 4 * a := ⟨(p - 1) / 4, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, q - 1 = 2 * b := ⟨(q - 1) / 2, by omega⟩
      have hev : Even ((p - 1) * (q - 1) / 4) := by
        refine ⟨a * b, ?_⟩
        have hmul : (p - 1) * (q - 1) = 4 * (2 * (a * b)) := by rw [ha, hb]; ring
        rw [hmul, Nat.mul_div_right _ (by decide)]
        omega
      rw [hrel, hev.neg_one_pow, one_mul]
    · obtain ⟨a, ha⟩ : ∃ a, p - 1 = 2 * a := ⟨(p - 1) / 2, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, q - 1 = 4 * b := ⟨(q - 1) / 4, by omega⟩
      have hev : Even ((p - 1) * (q - 1) / 4) := by
        refine ⟨a * b, ?_⟩
        have hmul : (p - 1) * (q - 1) = 4 * (2 * (a * b)) := by rw [ha, hb]; ring
        rw [hmul, Nat.mul_div_right _ (by decide)]
        omega
      rw [hrel, hev.neg_one_pow, one_mul]
  · rintro ⟨hp4, hq4⟩
    obtain ⟨a, ha⟩ : ∃ a, p - 1 = 4 * a + 2 := ⟨(p - 1) / 4, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, q - 1 = 4 * b + 2 := ⟨(q - 1) / 4, by omega⟩
    have hodd : Odd ((p - 1) * (q - 1) / 4) := by
      refine ⟨2 * a * b + a + b, ?_⟩
      have hmul : (p - 1) * (q - 1) = 4 * (2 * (2 * a * b + a + b) + 1) := by
        rw [ha, hb]; ring
      rw [hmul, Nat.mul_div_right _ (by decide)]
    rw [hrel, hodd.neg_one_pow, neg_one_mul]

/-! ### 3. Concrete Superposition and Reciprocity Witnesses (`m = 7, n = 11`) -/

/-- Explicit $17$-checker configuration on the $6 \times 10$ checkerboard (`m = 7`, `n = 11`)
solving `bottomRowPuzzle 7 11`. -/
def bottomCheckerSevenEleven : CheckerConfig 7 11 :=
  fun d ↦
    if ((d.1.1 : ℕ), (d.1.2 : ℕ)) ∈
        ({(0, 0), (2, 0), (4, 0), (5, 1), (2, 2), (1, 3), (3, 3), (5, 3), (2, 4), (5, 5),
          (0, 6), (2, 6), (4, 6), (2, 8), (4, 8), (1, 9), (5, 9)} : Finset (ℕ × ℕ)) then
      1
    else 0

/-- Definitional unfolding of `bottomCheckerSevenEleven`. -/
lemma bottomCheckerSevenEleven_def :
    bottomCheckerSevenEleven = fun d : DarkSquare 7 11 ↦
      if ((d.1.1 : ℕ), (d.1.2 : ℕ)) ∈
          ({(0, 0), (2, 0), (4, 0), (5, 1), (2, 2), (1, 3), (3, 3), (5, 3), (2, 4), (5, 5),
            (0, 6), (2, 6), (4, 6), (2, 8), (4, 8), (1, 9), (5, 9)} : Finset (ℕ × ℕ)) then
        1
      else 0 := by rfl

/-- Evaluation of `bottomCheckerSevenEleven` at a dark square. -/
@[simp, grind =]
lemma bottomCheckerSevenEleven_apply (d : DarkSquare 7 11) :
    bottomCheckerSevenEleven d =
      if ((d.1.1 : ℕ), (d.1.2 : ℕ)) ∈
          ({(0, 0), (2, 0), (4, 0), (5, 1), (2, 2), (1, 3), (3, 3), (5, 3), (2, 4), (5, 5),
            (0, 6), (2, 6), (4, 6), (2, 8), (4, 8), (1, 9), (5, 9)} : Finset (ℕ × ℕ)) then
        1
      else 0 := by rfl

/-- `bottomCheckerSevenEleven` solves `bottomRowPuzzle 7 11` on the $6 \times 10$ checkerboard. -/
theorem isPuzzleSolution_bottomCheckerSevenEleven :
    IsPuzzleSolution 7 11 (bottomRowPuzzle 7 11) bottomCheckerSevenEleven := by
  rw [isPuzzleSolution_iff]
  decide

/-- `bottomCheckerSevenEleven` places `17` checkers (`s = 17`) on the $6 \times 10$
checkerboard. -/
theorem checkerCount_bottomCheckerSevenEleven : checkerCount bottomCheckerSevenEleven = 17 := by
  decide

/-- Explicit $18$-checker configuration on the $6 \times 10$ checkerboard (`m = 7`, `n = 11`)
solving `leftColPuzzle 7 11`. -/
def leftCheckerSevenEleven : CheckerConfig 7 11 :=
  fun d ↦
    if ((d.1.1 : ℕ), (d.1.2 : ℕ)) ∈
        ({(0, 0), (2, 0), (4, 0), (1, 1), (3, 1), (2, 2), (2, 4), (1, 5), (3, 5), (0, 6),
          (2, 6), (4, 6), (1, 7), (3, 7), (5, 7), (2, 8), (4, 8), (3, 9)} : Finset (ℕ × ℕ)) then
      1
    else 0

/-- Definitional unfolding of `leftCheckerSevenEleven`. -/
lemma leftCheckerSevenEleven_def :
    leftCheckerSevenEleven = fun d : DarkSquare 7 11 ↦
      if ((d.1.1 : ℕ), (d.1.2 : ℕ)) ∈
          ({(0, 0), (2, 0), (4, 0), (1, 1), (3, 1), (2, 2), (2, 4), (1, 5), (3, 5), (0, 6),
            (2, 6), (4, 6), (1, 7), (3, 7), (5, 7), (2, 8), (4, 8), (3, 9)} :
            Finset (ℕ × ℕ)) then
        1
      else 0 := by rfl

/-- Evaluation of `leftCheckerSevenEleven` at a dark square. -/
@[simp, grind =]
lemma leftCheckerSevenEleven_apply (d : DarkSquare 7 11) :
    leftCheckerSevenEleven d =
      if ((d.1.1 : ℕ), (d.1.2 : ℕ)) ∈
          ({(0, 0), (2, 0), (4, 0), (1, 1), (3, 1), (2, 2), (2, 4), (1, 5), (3, 5), (0, 6),
            (2, 6), (4, 6), (1, 7), (3, 7), (5, 7), (2, 8), (4, 8), (3, 9)} :
            Finset (ℕ × ℕ)) then
        1
      else 0 := by rfl

/-- `leftCheckerSevenEleven` solves `leftColPuzzle 7 11` on the $6 \times 10$ checkerboard. -/
theorem isPuzzleSolution_leftCheckerSevenEleven :
    IsPuzzleSolution 7 11 (leftColPuzzle 7 11) leftCheckerSevenEleven := by
  rw [isPuzzleSolution_iff]
  ext u
  rw [leftColPuzzle_apply]
  revert u
  decide

/-- `leftCheckerSevenEleven` places `18` checkers (`t = 18`) on the $6 \times 10$ checkerboard. -/
theorem checkerCount_leftCheckerSevenEleven : checkerCount leftCheckerSevenEleven = 18 := by
  decide

/-- Superposing `bottomCheckerSevenEleven` (`17` checkers) and `leftCheckerSevenEleven`
(`18` checkers) modulo `2` cancels the `10` shared even-row checkers and leaves the `15`-checker
regular odd-grid solution `oddGridChecker 7 11`. -/
theorem bottomCheckerSevenEleven_add_leftCheckerSevenEleven :
    bottomCheckerSevenEleven + leftCheckerSevenEleven = oddGridChecker 7 11 := by
  have hsum :
      IsPuzzleSolution 7 11 (bottomAndLeftPuzzle 7 11)
        (bottomCheckerSevenEleven + leftCheckerSevenEleven) := by
    rw [bottomAndLeftPuzzle_eq_add]
    exact isPuzzleSolution_add isPuzzleSolution_bottomCheckerSevenEleven
      isPuzzleSolution_leftCheckerSevenEleven
  exact (existsUnique_isPuzzleSolution_of_coprime (by decide : 0 < 7) (by decide : 0 < 11)
    (by decide) (bottomAndLeftPuzzle 7 11)).unique hsum
    isPuzzleSolution_oddGridChecker_seven_eleven

/-- Concrete reciprocity witness on the $6 \times 10$ checkerboard (`m = 7`, `n = 11`):
`billiardSym 7 11 = (-1) ^ 17 = -1`, `billiardSym 11 7 = (-1) ^ 18 = 1`, and their product equals
`(-1) ^ ((7 - 1) * (11 - 1) / 4) = (-1) ^ 15 = -1`. -/
theorem billiardSym_seven_eleven_reciprocity_witness :
    billiardSym 7 11 = -1 ∧
      billiardSym 11 7 = 1 ∧
      billiardSym 7 11 * billiardSym 11 7 = -1 ∧
      (-1 : ℤ) ^ ((7 - 1) * (11 - 1) / 4) = -1 := by
  have hb : billiardSym 7 11 = -1 := by
    rw [billiardSym_eq_neg_one_pow_checkerCount (by decide : 0 < 7) (by decide : 0 < 11)
      (by decide) isPuzzleSolution_bottomCheckerSevenEleven,
      checkerCount_bottomCheckerSevenEleven]
    norm_num
  have hl : billiardSym 11 7 = 1 := by
    rw [billiardSym_leftColPuzzle_eq_neg_one_pow_checkerCount (by decide : 0 < 7)
      (by decide : 0 < 11) (by decide) isPuzzleSolution_leftCheckerSevenEleven,
      checkerCount_leftCheckerSevenEleven]
    norm_num
  exact ⟨hb, hl, by rw [hb, hl]; norm_num, by norm_num⟩

/-- Concrete Legendre-symbol reciprocity witness on the prime pair `(7, 11)` deduced from
`quadratic_reciprocity_via_checkers` and `quadratic_reciprocity_mod_four`. -/
theorem legendreSym_seven_eleven_reciprocity_witness :
    @legendreSym 11 ⟨by decide⟩ 7 * @legendreSym 7 ⟨by decide⟩ 11 = -1 ∧
      @legendreSym 11 ⟨by decide⟩ 7 = -@legendreSym 7 ⟨by decide⟩ 11 := by
  have hprod :=
    @quadratic_reciprocity_via_checkers 7 11 ⟨by decide⟩ ⟨by decide⟩
      (by decide) (by decide) (by decide)
  have hmod4 :=
    (@quadratic_reciprocity_mod_four 7 11 ⟨by decide⟩ ⟨by decide⟩
      (by decide) (by decide) (by decide)).2 ⟨by decide, by decide⟩
  norm_num at hprod
  exact ⟨hprod, hmod4⟩

end Papers.arxiv_2401_17135
