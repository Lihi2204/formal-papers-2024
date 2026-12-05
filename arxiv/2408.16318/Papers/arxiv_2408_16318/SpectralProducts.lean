module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias S. Kotsireas, Christoph Koutschan,
   Arne Winterhof, "Quaternary Legendre pairs II", arXiv:2408.16318,
   https://arxiv.org/abs/2408.16318v1, DOI: https://doi.org/10.1016/j.disc.2025.114501. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.LegendrePair
public import TauCeti.Data.Rat.SquarefreePart
public import Papers.arxiv_2408_16318.EvenLength
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Explicit Length-28 Quaternary Legendre Pair and Spectral Product Factorizations

Formalization of the explicit length-`28` balanced quaternary Legendre pair, its quarter- and
half-frequency power spectral density values, and all eight cyclotomic spectral product
factorizations and squarefree-part prime congruences modulo `28` from Section 5.1 of Kotsireas,
Koutschan, and Winterhof, *Quaternary Legendre pairs II* (`arXiv:2408.16318v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_16318.seqA28`, `Papers.arxiv_2408_16318.seqB28`: the explicit length-`28`
  quaternary sequences over `{1, -1, I, -I}`.
- `Papers.arxiv_2408_16318.isBalancedQuaternaryLegendrePair_seq28`,
  `Papers.arxiv_2408_16318.isQuaternaryLegendrePair_seq28`: proof that `(seqA28, seqB28)` is a
  balanced quaternary Legendre pair of length `28`.
- `Papers.arxiv_2408_16318.psd_multiples_of_seven_seq28`,
  `Papers.arxiv_2408_16318.not_psd_eq_sum_paf_pow_seqA28`: exact PSD pairs `(32, 26)`,
  `(8, 50)`, `(40, 18)` at frequencies `14, 7, 21`, and direct verification on `seqA28` at `s = 7`
  that the unconjugated autocorrelation sum equals `40 ≠ 8 = psd seqA28 7`.
- `Papers.arxiv_2408_16318.psd_prod_mul_four_seq28`,
  `Papers.arxiv_2408_16318.psd_prod_four_mul_add_two_seq28`,
  `Papers.arxiv_2408_16318.psd_prod_odd_one_mod_four_seq28`,
  `Papers.arxiv_2408_16318.psd_prod_odd_three_mod_four_seq28`,
  `Papers.arxiv_2408_16318.shifted_psd_prod_seq28`: all eight exact PSD product values, their
  prime-power factorizations, and the corresponding `58 - PSD` product identities.
- `Papers.arxiv_2408_16318.prime_factors_psd_prod_seq28`,
  `Papers.arxiv_2408_16318.squarefreePart_psd_prod_even_seq28`,
  `Papers.arxiv_2408_16318.squarefreePart_psd_prod_odd_seq28`,
  `Papers.arxiv_2408_16318.prime_dvd_squarefreePart_psd_prod_mod_28`: primality of all thirteen
  odd prime factors, exact rational squarefree parts of all eight products, and proof that every
  prime dividing any of the eight squarefree parts satisfies `p ≡ 1 (mod 28)`.

## Source correspondence

- `main.tex`:
  - Section 5.1 (`main.tex:505-524`): `shifted_psd_prod_seq28`,
    `prime_dvd_squarefreePart_psd_prod_mod_28`.
  - Section 5.1, Example (`main.tex:530-543`) and Section 2.1 (`main.tex:133`): `seqA28`,
    `seqB28`, `isBalancedQuaternaryLegendrePair_seq28`, `isQuaternaryLegendrePair_seq28`,
    `psd_multiples_of_seven_seq28`, `not_psd_eq_sum_paf_pow_seqA28`.
  - Section 5.1, Example (`main.tex:545-564`): `psd_prod_mul_four_seq28`,
    `psd_prod_four_mul_add_two_seq28`, `psd_prod_odd_one_mod_four_seq28`,
    `psd_prod_odd_three_mod_four_seq28`, `prime_factors_psd_prod_seq28`,
    `squarefreePart_psd_prod_even_seq28`, `squarefreePart_psd_prod_odd_seq28`,
    `prime_dvd_squarefreePart_psd_prod_mod_28`.
-/

public section

namespace Papers.arxiv_2408_16318

open LegendrePair

/-! ### Explicit length-28 balanced quaternary Legendre pair -/

/-- First sequence `A` of the explicit balanced quaternary Legendre pair of length `28`. -/
noncomputable def seqA28 : Fin 28 → ℂ :=
  ![-1, -1, -Complex.I, -1, -Complex.I, -Complex.I, -Complex.I, 1, Complex.I, -Complex.I,
    -1, 1, Complex.I, 1, -Complex.I, -1, -1, Complex.I, Complex.I, Complex.I,
    -Complex.I, Complex.I, 1, 1, Complex.I, Complex.I, -Complex.I, 1]

theorem seqA28_def :
    seqA28 = ![-1, -1, -Complex.I, -1, -Complex.I, -Complex.I, -Complex.I, 1, Complex.I,
      -Complex.I, -1, 1, Complex.I, 1, -Complex.I, -1, -1, Complex.I, Complex.I, Complex.I,
      -Complex.I, Complex.I, 1, 1, Complex.I, Complex.I, -Complex.I, 1] := by rfl

/-- Second sequence `B` of the explicit balanced quaternary Legendre pair of length `28`. -/
noncomputable def seqB28 : Fin 28 → ℂ :=
  ![-1, Complex.I, -Complex.I, 1, Complex.I, -Complex.I, Complex.I, Complex.I, Complex.I, -1,
    -Complex.I, 1, -Complex.I, -1, Complex.I, Complex.I, -Complex.I, Complex.I, -Complex.I, 1,
    -Complex.I, 1, 1, -1, -Complex.I, -1, Complex.I, 1]

theorem seqB28_def :
    seqB28 = ![-1, Complex.I, -Complex.I, 1, Complex.I, -Complex.I, Complex.I, Complex.I,
      Complex.I, -1, -Complex.I, 1, -Complex.I, -1, Complex.I, Complex.I, -Complex.I, Complex.I,
      -Complex.I, 1, -Complex.I, 1, 1, -1, -Complex.I, -1, Complex.I, 1] := by rfl

private noncomputable def gaussEval (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

private def gaussConj (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1, -p.2)

private def gaussMul (p q : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)

private def isQuatCode (p : ℤ × ℤ) : Bool :=
  p == (1, 0) || p == (-1, 0) || p == (0, 1) || p == (0, -1)

private lemma gaussEval_zero : gaussEval (0 : ℤ × ℤ) = 0 := by
  simp [gaussEval]

private lemma gaussEval_add (p q : ℤ × ℤ) :
    gaussEval (p + q) = gaussEval p + gaussEval q := by
  simp [gaussEval]
  ring

private lemma gaussEval_sum {ι : Type*} (S : Finset ι) (f : ι → ℤ × ℤ) :
    gaussEval (∑ i ∈ S, f i) = ∑ i ∈ S, gaussEval (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [gaussEval_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, gaussEval_add, ih]

private lemma star_gaussEval (p : ℤ × ℤ) :
    star (gaussEval p) = gaussEval (gaussConj p) := by
  simp [gaussEval, gaussConj, mul_neg]

private lemma gaussEval_mul (p q : ℤ × ℤ) :
    gaussEval p * gaussEval q = gaussEval (gaussMul p q) := by
  simp only [gaussEval, gaussMul, Int.cast_sub, Int.cast_add, Int.cast_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma mem_quaternaryAlphabet_of_isQuatCode {p : ℤ × ℤ} (hp : isQuatCode p = true) :
    gaussEval p ∈ quaternaryAlphabet := by
  simp only [isQuatCode, Bool.or_eq_true, beq_iff_eq] at hp
  rcases hp with ((rfl | rfl) | rfl) | rfl <;> simp [gaussEval, mem_quaternaryAlphabet_iff]

private def cA28List : List (ℤ × ℤ) :=
  [(-1, 0), (-1, 0), (0, -1), (-1, 0), (0, -1), (0, -1), (0, -1), (1, 0), (0, 1), (0, -1),
   (-1, 0), (1, 0), (0, 1), (1, 0), (0, -1), (-1, 0), (-1, 0), (0, 1), (0, 1), (0, 1),
   (0, -1), (0, 1), (1, 0), (1, 0), (0, 1), (0, 1), (0, -1), (1, 0)]

private def cB28List : List (ℤ × ℤ) :=
  [(-1, 0), (0, 1), (0, -1), (1, 0), (0, 1), (0, -1), (0, 1), (0, 1), (0, 1), (-1, 0),
   (0, -1), (1, 0), (0, -1), (-1, 0), (0, 1), (0, 1), (0, -1), (0, 1), (0, -1), (1, 0),
   (0, -1), (1, 0), (1, 0), (-1, 0), (0, -1), (-1, 0), (0, 1), (1, 0)]

private def cA28 (j : Fin 28) : ℤ × ℤ :=
  cA28List.getD j.val (0, 0)

private def cB28 (j : Fin 28) : ℤ × ℤ :=
  cB28List.getD j.val (0, 0)

private lemma seqA28_eq_gaussEval (j : Fin 28) : seqA28 j = gaussEval (cA28 j) := by
  fin_cases j <;> simp [seqA28, cA28, cA28List, gaussEval]

private lemma seqB28_eq_gaussEval (j : Fin 28) : seqB28 j = gaussEval (cB28 j) := by
  fin_cases j <;> simp [seqB28, cB28, cB28List, gaussEval]

private def codePaf (c : Fin 28 → ℤ × ℤ) (s : ℕ) : ℤ × ℤ :=
  ∑ j : Fin 28, gaussMul (c j) (gaussConj (c ⟨(j.val + s) % 28, Nat.mod_lt _ (by decide)⟩))

private lemma paf_seqA28_eq_codePaf (s : ℕ) :
    paf seqA28 s = gaussEval (codePaf cA28 s) := by
  rw [paf_def, codePaf, gaussEval_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [seqA28_eq_gaussEval, seqA28_eq_gaussEval, star_gaussEval, gaussEval_mul]

private lemma paf_seqB28_eq_codePaf (s : ℕ) :
    paf seqB28 s = gaussEval (codePaf cB28 s) := by
  rw [paf_def, codePaf, gaussEval_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [seqB28_eq_gaussEval, seqB28_eq_gaussEval, star_gaussEval, gaussEval_mul]

/-- The explicit length-`28` sequences `(seqA28, seqB28)` form a balanced quaternary Legendre
pair (`seqSum seqA28 = 0` and `seqSum seqB28 = 1 + I`). -/
theorem isBalancedQuaternaryLegendrePair_seq28 :
    IsBalancedQuaternaryLegendrePair seqA28 seqB28 := by
  have hA_alph : ∀ j : Fin 28, isQuatCode (cA28 j) = true := by decide
  have hB_alph : ∀ j : Fin 28, isQuatCode (cB28 j) = true := by decide
  have hpaf_dec : ∀ s : Fin 15, 1 ≤ s.val →
      codePaf cA28 s.val + codePaf cB28 s.val = (-2, 0) := by decide
  have hsumA_dec : (∑ j : Fin 28, cA28 j) = (0, 0) := by decide
  have hsumB_dec : (∑ j : Fin 28, cB28 j) = (1, 1) := by decide
  rw [isBalancedQuaternaryLegendrePair_iff, isQuaternaryLegendrePair_iff]
  refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_, isLegendrePair_iff.mpr fun s hs1 hs2 ↦ ?_⟩, ?_, ?_⟩
  · rw [seqA28_eq_gaussEval]
    exact mem_quaternaryAlphabet_of_isQuatCode (hA_alph j)
  · rw [seqB28_eq_gaussEval]
    exact mem_quaternaryAlphabet_of_isQuatCode (hB_alph j)
  · rw [paf_seqA28_eq_codePaf, paf_seqB28_eq_codePaf, ← gaussEval_add,
      hpaf_dec ⟨s, by omega⟩ hs1]
    simp [gaussEval]
  · simp only [seqSum_def, seqA28_eq_gaussEval, ← gaussEval_sum, hsumA_dec]
    simp [gaussEval]
  · simp only [seqSum_def, seqB28_eq_gaussEval, ← gaussEval_sum, hsumB_dec]
    simp [gaussEval]

/-- The explicit length-`28` sequences `(seqA28, seqB28)` form a quaternary Legendre pair. -/
theorem isQuaternaryLegendrePair_seq28 : IsQuaternaryLegendrePair seqA28 seqB28 :=
  isBalancedQuaternaryLegendrePair_seq28.isQuaternaryLegendrePair

/-! ### Exact arithmetic in the 28th cyclotomic ring -/

private lemma primRoot_28_pow_12 :
    primRoot 28 ^ 12 =
      primRoot 28 ^ 10 - primRoot 28 ^ 8 + primRoot 28 ^ 6 -
        primRoot 28 ^ 4 + primRoot 28 ^ 2 - 1 := by
  have hprim := isPrimitiveRoot_primRoot (by decide : 0 < 28)
  have h14 : primRoot 28 ^ 14 = -1 :=
    primRoot_pow_half_of_even (by decide : 0 < 28) (by decide : Even 28)
  have h2_ne : primRoot 28 ^ 2 + 1 ≠ 0 := by
    intro h0
    have hsq : primRoot 28 ^ 2 = -1 := eq_neg_of_add_eq_zero_left h0
    have h4 : primRoot 28 ^ 4 = 1 := by
      calc primRoot 28 ^ 4 = (primRoot 28 ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hsq]; ring
    have hdvd : 28 ∣ 4 := hprim.dvd_of_pow_eq_one 4 h4
    omega
  have hprod : (primRoot 28 ^ 2 + 1) *
      (primRoot 28 ^ 12 - (primRoot 28 ^ 10 - primRoot 28 ^ 8 + primRoot 28 ^ 6 -
        primRoot 28 ^ 4 + primRoot 28 ^ 2 - 1)) = 0 := by
    calc (primRoot 28 ^ 2 + 1) *
          (primRoot 28 ^ 12 - (primRoot 28 ^ 10 - primRoot 28 ^ 8 + primRoot 28 ^ 6 -
            primRoot 28 ^ 4 + primRoot 28 ^ 2 - 1))
        = primRoot 28 ^ 14 + 1 := by ring
      _ = 0 := by rw [h14]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left h2_ne)

private lemma primRoot_28_pow_13 :
    primRoot 28 ^ 13 =
      primRoot 28 ^ 11 - primRoot 28 ^ 9 + primRoot 28 ^ 7 -
        primRoot 28 ^ 5 + primRoot 28 ^ 3 - primRoot 28 := by
  calc primRoot 28 ^ 13 = primRoot 28 ^ 12 * primRoot 28 := by ring
    _ = (primRoot 28 ^ 10 - primRoot 28 ^ 8 + primRoot 28 ^ 6 -
          primRoot 28 ^ 4 + primRoot 28 ^ 2 - 1) * primRoot 28 := by rw [primRoot_28_pow_12]
    _ = primRoot 28 ^ 11 - primRoot 28 ^ 9 + primRoot 28 ^ 7 -
          primRoot 28 ^ 5 + primRoot 28 ^ 3 - primRoot 28 := by ring

private abbrev Cyc28 := Fin 12 → ℤ

private noncomputable def evalCyc28 (v : Cyc28) : ℂ :=
  ∑ r : Fin 12, (v r : ℂ) * primRoot 28 ^ r.val

private def constCyc28 (n : ℤ) : Cyc28 :=
  fun r ↦ if r = 0 then n else 0

private lemma evalCyc28_const (n : ℤ) : evalCyc28 (constCyc28 n) = (n : ℂ) := by
  simp [evalCyc28, constCyc28]

private lemma evalCyc28_neg (v : Cyc28) :
    evalCyc28 (fun r ↦ -v r) = -evalCyc28 v := by
  simp [evalCyc28, Finset.sum_neg_distrib]

private lemma evalCyc28_add (u v : Cyc28) :
    evalCyc28 (fun r ↦ u r + v r) = evalCyc28 u + evalCyc28 v := by
  simp [evalCyc28, add_mul, Finset.sum_add_distrib]

private lemma evalCyc28_smul (z : ℤ) (v : Cyc28) :
    evalCyc28 (fun r ↦ z * v r) = (z : ℂ) * evalCyc28 v := by
  simp [evalCyc28, mul_assoc, Finset.mul_sum]

private lemma evalCyc28_sum {ι : Type*} (S : Finset ι) (f : ι → Cyc28) :
    evalCyc28 (fun r ↦ ∑ i ∈ S, f i r) = ∑ i ∈ S, evalCyc28 (f i) := by
  simp only [evalCyc28, Int.cast_sum, Finset.sum_mul]
  exact Finset.sum_comm

private def basisCyc14 (k : ℕ) : Cyc28 :=
  if h : k < 12 then
    fun r ↦ if r = ⟨k, h⟩ then 1 else 0
  else if k = 12 then
    fun r ↦ if r.val % 2 = 0 then (if r.val % 4 = 0 then -1 else 1) else 0
  else
    fun r ↦ if r.val % 2 = 1 then (if r.val % 4 = 1 then -1 else 1) else 0

private lemma evalCyc28_basisCyc14 {k : ℕ} (hk : k < 14) :
    evalCyc28 (basisCyc14 k) = primRoot 28 ^ k := by
  by_cases h12 : k < 12
  · simp [basisCyc14, h12, evalCyc28]
  · have hk_cases : k = 12 ∨ k = 13 := by omega
    have huniv : (Finset.univ : Finset (Fin 12)) =
        {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
    rcases hk_cases with rfl | rfl
    · rw [evalCyc28, huniv, primRoot_28_pow_12]
      simp [basisCyc14]
      ring
    · rw [evalCyc28, huniv, primRoot_28_pow_13]
      simp [basisCyc14]
      ring

private def basisCyc28 (m : ℕ) : Cyc28 :=
  let rem := m % 28
  if rem < 14 then basisCyc14 rem
  else fun r ↦ -basisCyc14 (rem - 14) r

private lemma evalCyc28_basis (m : ℕ) :
    evalCyc28 (basisCyc28 m) = primRoot 28 ^ m := by
  have hpow28 : primRoot 28 ^ m = primRoot 28 ^ (m % 28) := by
    conv_lhs => rw [← Nat.div_add_mod m 28]
    rw [pow_add, pow_mul, primRoot_pow_eq_one, one_pow, one_mul]
  rw [hpow28]
  dsimp only [basisCyc28]
  have hlt : m % 28 < 28 := Nat.mod_lt m (by decide)
  split_ifs with h14
  · exact evalCyc28_basisCyc14 h14
  · rw [evalCyc28_neg, evalCyc28_basisCyc14 (by omega)]
    have hsplit : m % 28 = (m % 28 - 14) + 14 := by omega
    conv_rhs => rw [hsplit, pow_add]
    rw [primRoot_pow_half_of_even (by decide : 0 < 28) (by decide : Even 28)]
    ring

private def sum12 (f : Fin 12 → ℤ) : ℤ :=
  ((f 0 + f 1) + (f 2 + f 3)) + ((f 4 + f 5) + (f 6 + f 7)) +
    ((f 8 + f 9) + (f 10 + f 11))

private lemma sum12_eq_sum (f : Fin 12 → ℤ) : sum12 f = ∑ i : Fin 12, f i := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change sum12 f = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 +
    (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + 0)))))))))))
  rw [sum12]
  ring

private def sum28 (f : Fin 28 → ℤ) : ℤ :=
  (((f 0 + f 1) + (f 2 + f 3)) + ((f 4 + f 5) + (f 6 + f 7))) +
    (((f 8 + f 9) + (f 10 + f 11)) + ((f 12 + f 13) + (f 14 + f 15))) +
    ((((f 16 + f 17) + (f 18 + f 19)) + ((f 20 + f 21) + (f 22 + f 23))) +
      ((f 24 + f 25) + (f 26 + f 27)))

private lemma sum28_eq_sum (f : Fin 28 → ℤ) : sum28 f = ∑ i : Fin 28, f i := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change sum28 f = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 +
    (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + (f 17 + (f 18 + (f 19 +
    (f 20 + (f 21 + (f 22 + (f 23 + (f 24 + (f 25 + (f 26 + (f 27 + 0)))))))))))))))))))))))))))
  rw [sum28]
  ring

private def mulCyc28 (u v : Cyc28) : Cyc28 :=
  fun r ↦ sum12 (fun i ↦ sum12 (fun j ↦ u i * v j * basisCyc28 (i.val + j.val) r))

private lemma mulCyc28_eq_sum (u v : Cyc28) :
    mulCyc28 u v =
      fun r ↦ ∑ i : Fin 12, ∑ j : Fin 12, u i * v j * basisCyc28 (i.val + j.val) r := by
  funext r
  simp only [mulCyc28, sum12_eq_sum]

private lemma evalCyc28_mul (u v : Cyc28) :
    evalCyc28 (mulCyc28 u v) = evalCyc28 u * evalCyc28 v := by
  rw [mulCyc28_eq_sum, evalCyc28_sum]
  have hinner : ∀ i : Fin 12,
      evalCyc28 (fun r ↦ ∑ j : Fin 12, u i * v j * basisCyc28 (i.val + j.val) r) =
        ∑ j : Fin 12,
          ((u i : ℂ) * primRoot 28 ^ i.val) * ((v j : ℂ) * primRoot 28 ^ j.val) := by
    intro i
    rw [evalCyc28_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [evalCyc28_smul, evalCyc28_basis, pow_add, Int.cast_mul]
    ring
  calc (∑ i : Fin 12,
          evalCyc28 (fun r ↦ ∑ j : Fin 12, u i * v j * basisCyc28 (i.val + j.val) r))
      = ∑ i : Fin 12, ∑ j : Fin 12,
          ((u i : ℂ) * primRoot 28 ^ i.val) * ((v j : ℂ) * primRoot 28 ^ j.val) :=
        Finset.sum_congr rfl fun i _ ↦ hinner i
    _ = evalCyc28 u * evalCyc28 v := by
        rw [evalCyc28, evalCyc28, Finset.sum_mul_sum]

private structure Cyc12 where
  (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : ℤ)
  deriving DecidableEq

private def Cyc12.toFn (w : Cyc12) : Cyc28 :=
  fun r ↦ match r.val with
    | 0 => w.c0 | 1 => w.c1 | 2 => w.c2 | 3 => w.c3
    | 4 => w.c4 | 5 => w.c5 | 6 => w.c6 | 7 => w.c7
    | 8 => w.c8 | 9 => w.c9 | 10 => w.c10 | _ => w.c11

private def Cyc12.ofFn (f : Cyc28) : Cyc12 :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11⟩

private lemma Cyc12.toFn_ofFn (f : Cyc28) : (Cyc12.ofFn f).toFn = f := by
  funext r
  fin_cases r <;> rfl

private noncomputable def evalCyc12 (w : Cyc12) : ℂ :=
  evalCyc28 w.toFn

private def constCyc12 (n : ℤ) : Cyc12 :=
  Cyc12.ofFn (constCyc28 n)

private def mulCyc12 (u v : Cyc12) : Cyc12 :=
  Cyc12.ofFn (mulCyc28 u.toFn v.toFn)

private lemma evalCyc12_const (n : ℤ) : evalCyc12 (constCyc12 n) = (n : ℂ) := by
  rw [evalCyc12, constCyc12, Cyc12.toFn_ofFn, evalCyc28_const]

private lemma evalCyc12_mul (u v : Cyc12) :
    evalCyc12 (mulCyc12 u v) = evalCyc12 u * evalCyc12 v := by
  rw [evalCyc12, mulCyc12, Cyc12.toFn_ofFn, evalCyc28_mul, evalCyc12, evalCyc12]

private def gaussShiftCyc28 (q : ℤ × ℤ) (m : ℕ) : Cyc28 :=
  fun r ↦ q.1 * basisCyc28 m r + q.2 * basisCyc28 (m + 7) r

private lemma evalCyc28_gaussShift (q : ℤ × ℤ) (m : ℕ) :
    evalCyc28 (gaussShiftCyc28 q m) = gaussEval q * primRoot 28 ^ m := by
  change evalCyc28 (fun r ↦ q.1 * basisCyc28 m r + q.2 * basisCyc28 (m + 7) r) = _
  rw [evalCyc28_add, evalCyc28_smul, evalCyc28_smul,
    evalCyc28_basis, evalCyc28_basis, pow_add,
    primRoot_pow_quarter (by decide : 0 < 28) (by decide : 4 ∣ 28), gaussEval]
  ring

private def pafListA : List (ℤ × ℤ) :=
  [(28, 0), (2, 0), (0, 0), (-2, -2), (2, 4), (0, 0), (0, 0), (-2, 0), (-6, 0), (-2, -2),
   (-2, -2), (-2, -2), (0, 0), (-2, 6), (0, 0), (-2, -6), (0, 0), (-2, 2), (-2, 2), (-2, 2),
   (-6, 0), (-2, 0), (0, 0), (0, 0), (2, -4), (-2, 2), (0, 0), (2, 0)]

private def pafListB : List (ℤ × ℤ) :=
  [(28, 0), (-4, 0), (-2, 0), (0, 2), (-4, -4), (-2, 0), (-2, 0), (0, 0), (4, 0), (0, 2),
   (0, 2), (0, 2), (-2, 0), (0, -6), (-2, 0), (0, 6), (-2, 0), (0, -2), (0, -2), (0, -2),
   (4, 0), (0, 0), (-2, 0), (-2, 0), (-4, 4), (0, -2), (-2, 0), (-4, 0)]

private lemma getD_pafListA :
    ∀ j : Fin 28, pafListA.getD j.val (0, 0) = gaussConj (codePaf cA28 j.val) := by
  decide

private lemma getD_pafListB :
    ∀ j : Fin 28, pafListB.getD j.val (0, 0) = gaussConj (codePaf cB28 j.val) := by
  decide

private def psdCyc12FromList (L : List (ℤ × ℤ)) (s : ℕ) : Cyc12 :=
  Cyc12.ofFn (fun r ↦ sum28 (fun j ↦ gaussShiftCyc28 (L.getD j.val (0, 0)) (j.val * s) r))

private lemma evalCyc12_psdA (s : ℕ) :
    evalCyc12 (psdCyc12FromList pafListA s) = ((psd seqA28 s : ℝ) : ℂ) := by
  have hsum : (fun r ↦ sum28 (fun j ↦
        gaussShiftCyc28 (pafListA.getD j.val (0, 0)) (j.val * s) r)) =
      (fun r ↦ ∑ j : Fin 28, gaussShiftCyc28 (pafListA.getD j.val (0, 0)) (j.val * s) r) := by
    funext r; exact sum28_eq_sum _
  rw [evalCyc12, psdCyc12FromList, Cyc12.toFn_ofFn, hsum, evalCyc28_sum, psd_eq_sum_star_paf]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [getD_pafListA j, evalCyc28_gaussShift, paf_seqA28_eq_codePaf, star_gaussEval]

private lemma evalCyc12_psdB (s : ℕ) :
    evalCyc12 (psdCyc12FromList pafListB s) = ((psd seqB28 s : ℝ) : ℂ) := by
  have hsum : (fun r ↦ sum28 (fun j ↦
        gaussShiftCyc28 (pafListB.getD j.val (0, 0)) (j.val * s) r)) =
      (fun r ↦ ∑ j : Fin 28, gaussShiftCyc28 (pafListB.getD j.val (0, 0)) (j.val * s) r) := by
    funext r; exact sum28_eq_sum _
  rw [evalCyc12, psdCyc12FromList, Cyc12.toFn_ofFn, hsum, evalCyc28_sum, psd_eq_sum_star_paf]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [getD_pafListB j, evalCyc28_gaussShift, paf_seqB28_eq_codePaf, star_gaussEval]

private lemma psd_seqA28_eq_of_cyc12 {s : ℕ} {n : ℤ}
    (h : psdCyc12FromList pafListA s = constCyc12 n) :
    psd seqA28 s = (n : ℝ) := by
  apply Complex.ofReal_injective
  rw [← evalCyc12_psdA, h, evalCyc12_const, Complex.ofReal_intCast]

private lemma psd_seqB28_eq_of_cyc12 {s : ℕ} {n : ℤ}
    (h : psdCyc12FromList pafListB s = constCyc12 n) :
    psd seqB28 s = (n : ℝ) := by
  apply Complex.ofReal_injective
  rw [← evalCyc12_psdB, h, evalCyc12_const, Complex.ofReal_intCast]

/-! ### Quarter- and half-frequency PSD values and unconjugated-sum counterexample -/

/-- Exact PSD values of `(seqA28, seqB28)` at the nonzero multiples `14, 7, 21` of `28 / 4`. -/
theorem psd_multiples_of_seven_seq28 :
    (psd seqA28 14, psd seqB28 14) = (32, 26) ∧
      (psd seqA28 7, psd seqB28 7) = (8, 50) ∧
      (psd seqA28 21, psd seqB28 21) = (40, 18) := by
  have hA14 : psd seqA28 14 = (32 : ℤ) := psd_seqA28_eq_of_cyc12 (by decide)
  have hB14 : psd seqB28 14 = (26 : ℤ) := psd_seqB28_eq_of_cyc12 (by decide)
  have hA7 : psd seqA28 7 = (8 : ℤ) := psd_seqA28_eq_of_cyc12 (by decide)
  have hB7 : psd seqB28 7 = (50 : ℤ) := psd_seqB28_eq_of_cyc12 (by decide)
  have hA21 : psd seqA28 21 = (40 : ℤ) := psd_seqA28_eq_of_cyc12 (by decide)
  have hB21 : psd seqB28 21 = (18 : ℤ) := psd_seqB28_eq_of_cyc12 (by decide)
  norm_num [hA14, hB14, hA7, hB7, hA21, hB21]

private def powICode (m : ℕ) : ℤ × ℤ :=
  match m % 4 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | _ => (0, -1)

private lemma gaussEval_powICode (m : ℕ) : gaussEval (powICode m) = Complex.I ^ m := by
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; ring
  have hpow : Complex.I ^ m = Complex.I ^ (m % 4) := by
    conv_lhs => rw [← Nat.div_add_mod m 4]
    rw [pow_add, pow_mul, hI4, one_pow, one_mul]
  rw [hpow]
  have hlt : m % 4 < 4 := Nat.mod_lt m (by decide)
  have hcases : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hcases with h | h | h | h <;>
    · simp only [powICode, h]
      norm_num [gaussEval, pow_three]

/-- On `seqA28` at `s = 7`, `psd seqA28 7 = 8` whereas the unconjugated autocorrelation sum
`∑ j : Fin 28, paf seqA28 j * primRoot 28 ^ (j * 7)` equals `40`, witnessing their inequality. -/
theorem not_psd_eq_sum_paf_pow_seqA28 :
    psd seqA28 7 = 8 ∧
      (∑ j : Fin 28, paf seqA28 j.val * primRoot 28 ^ (j.val * 7)) = 40 ∧
      ((psd seqA28 7 : ℝ) : ℂ) ≠
        ∑ j : Fin 28, paf seqA28 j.val * primRoot 28 ^ (j.val * 7) := by
  have hpsd7 : psd seqA28 7 = 8 := (Prod.mk.inj psd_multiples_of_seven_seq28.2.1).1
  have hζ7 : primRoot 28 ^ 7 = Complex.I :=
    primRoot_pow_quarter (by decide : 0 < 28) (by decide : 4 ∣ 28)
  have hdec : (∑ j : Fin 28, gaussMul (codePaf cA28 j.val) (powICode j.val)) = (40, 0) := by
    decide
  have hsum : (∑ j : Fin 28, paf seqA28 j.val * primRoot 28 ^ (j.val * 7)) = 40 := by
    calc (∑ j : Fin 28, paf seqA28 j.val * primRoot 28 ^ (j.val * 7))
        = ∑ j : Fin 28, gaussEval (gaussMul (codePaf cA28 j.val) (powICode j.val)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_comm j.val 7, pow_mul, hζ7, ← gaussEval_powICode,
            paf_seqA28_eq_codePaf, gaussEval_mul]
      _ = gaussEval (∑ j : Fin 28, gaussMul (codePaf cA28 j.val) (powICode j.val)) :=
          (gaussEval_sum _ _).symm
      _ = 40 := by rw [hdec]; simp [gaussEval]
  refine ⟨hpsd7, hsum, ?_⟩
  rw [hpsd7, hsum]
  norm_num

/-! ### Exact spectral products and prime-power factorizations -/

private def checkFinset6 (S : Finset ℕ) (i1 i2 i3 i4 i5 i6 : ℕ) : Bool :=
  decide (S = {i1, i2, i3, i4, i5, i6}) &&
    decide (i1 ∉ ({i2, i3, i4, i5, i6} : Finset ℕ)) &&
    decide (i2 ∉ ({i3, i4, i5, i6} : Finset ℕ)) &&
    decide (i3 ∉ ({i4, i5, i6} : Finset ℕ)) &&
    decide (i4 ∉ ({i5, i6} : Finset ℕ)) &&
    decide (i5 ≠ i6)

private lemma prod_of_checkFinset6 {M : Type*} [CommMonoid M] (S : Finset ℕ) (g : ℕ → M)
    {i1 i2 i3 i4 i5 i6 : ℕ} (h : checkFinset6 S i1 i2 i3 i4 i5 i6 = true) :
    (∏ j ∈ S, g j) = g i1 * g i2 * g i3 * g i4 * g i5 * g i6 := by
  simp only [checkFinset6, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3,
    Finset.prod_insert h4, Finset.prod_pair h5]
  simp only [mul_assoc]

private def checkProd6Steps (L : List (ℤ × ℤ)) (s1 s2 s3 s4 s5 s6 : ℕ)
    (v1 v2 v3 v4 v5 v6 p12 p34 p56 p1234 : Cyc12) (n : ℤ) : Bool :=
  decide (psdCyc12FromList L s1 = v1) && decide (psdCyc12FromList L s2 = v2) &&
    decide (psdCyc12FromList L s3 = v3) && decide (psdCyc12FromList L s4 = v4) &&
    decide (psdCyc12FromList L s5 = v5) && decide (psdCyc12FromList L s6 = v6) &&
    decide (mulCyc12 v1 v2 = p12) && decide (mulCyc12 v3 v4 = p34) &&
    decide (mulCyc12 v5 v6 = p56) && decide (mulCyc12 p12 p34 = p1234) &&
    decide (mulCyc12 p1234 p56 = constCyc12 n)

private lemma psd_finset_prod6_seqA28 (S : Finset ℕ) (f : ℕ → ℕ) (i1 i2 i3 i4 i5 i6 : ℕ)
    (v1 v2 v3 v4 v5 v6 p12 p34 p56 p1234 : Cyc12) (N : ℕ)
    (hS : checkFinset6 S i1 i2 i3 i4 i5 i6 = true)
    (hP : checkProd6Steps pafListA (f i1) (f i2) (f i3) (f i4) (f i5) (f i6)
      v1 v2 v3 v4 v5 v6 p12 p34 p56 p1234 (N : ℤ) = true) :
    (∏ j ∈ S, psd seqA28 (f j)) = (N : ℝ) := by
  simp only [checkProd6Steps, Bool.and_eq_true, decide_eq_true_eq] at hP
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv1, hv2⟩, hv3⟩, hv4⟩, hv5⟩, hv6⟩, hp12⟩, hp34⟩, hp56⟩, hp1234⟩, hfin⟩ := hP
  rw [prod_of_checkFinset6 S (fun j ↦ psd seqA28 (f j)) hS]
  apply Complex.ofReal_injective
  have heval : evalCyc12 (mulCyc12 p1234 p56) =
      ((psd seqA28 (f i1) * psd seqA28 (f i2) * psd seqA28 (f i3) *
        psd seqA28 (f i4) * psd seqA28 (f i5) * psd seqA28 (f i6) : ℝ) : ℂ) := by
    rw [evalCyc12_mul, ← hp1234, ← hp56, evalCyc12_mul, evalCyc12_mul,
      ← hp12, ← hp34, evalCyc12_mul, evalCyc12_mul, ← hv1, ← hv2, ← hv3, ← hv4, ← hv5, ← hv6]
    simp only [evalCyc12_psdA, Complex.ofReal_mul]
    ring
  rw [← heval, hfin, evalCyc12_const]
  norm_cast

private lemma psd_finset_prod6_seqB28 (S : Finset ℕ) (f : ℕ → ℕ) (i1 i2 i3 i4 i5 i6 : ℕ)
    (v1 v2 v3 v4 v5 v6 p12 p34 p56 p1234 : Cyc12) (N : ℕ)
    (hS : checkFinset6 S i1 i2 i3 i4 i5 i6 = true)
    (hP : checkProd6Steps pafListB (f i1) (f i2) (f i3) (f i4) (f i5) (f i6)
      v1 v2 v3 v4 v5 v6 p12 p34 p56 p1234 (N : ℤ) = true) :
    (∏ j ∈ S, psd seqB28 (f j)) = (N : ℝ) := by
  simp only [checkProd6Steps, Bool.and_eq_true, decide_eq_true_eq] at hP
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv1, hv2⟩, hv3⟩, hv4⟩, hv5⟩, hv6⟩, hp12⟩, hp34⟩, hp56⟩, hp1234⟩, hfin⟩ := hP
  rw [prod_of_checkFinset6 S (fun j ↦ psd seqB28 (f j)) hS]
  apply Complex.ofReal_injective
  have heval : evalCyc12 (mulCyc12 p1234 p56) =
      ((psd seqB28 (f i1) * psd seqB28 (f i2) * psd seqB28 (f i3) *
        psd seqB28 (f i4) * psd seqB28 (f i5) * psd seqB28 (f i6) : ℝ) : ℂ) := by
    rw [evalCyc12_mul, ← hp1234, ← hp56, evalCyc12_mul, evalCyc12_mul,
      ← hp12, ← hp34, evalCyc12_mul, evalCyc12_mul, ← hv1, ← hv2, ← hv3, ← hv4, ← hv5, ← hv6]
    simp only [evalCyc12_psdB, Complex.ofReal_mul]
    ring
  rw [← heval, hfin, evalCyc12_const]
  norm_cast

/-- Exact values and factorizations of the PSD products of `seqA28` and `seqB28` over
`4 * j` for `1 ≤ j ≤ 6`. -/
theorem psd_prod_mul_four_seq28 :
    ((∏ j ∈ Finset.Icc 1 6, psd seqA28 (4 * j)) = (164204096 : ℝ) ∧
      (164204096 : ℕ) = 2 ^ 6 * 7 ^ 2 * 52361) ∧
    ((∏ j ∈ Finset.Icc 1 6, psd seqB28 (4 * j)) = (315341888 : ℝ) ∧
      (315341888 : ℕ) = 2 ^ 6 * 1933 * 2549) := by
  exact ⟨⟨psd_finset_prod6_seqA28 (Finset.Icc 1 6) (4 * ·) 1 2 3 4 5 6
      ⟨28, 4, 0, 4, -2, 8, -2, -2, 2, -4, 2, -8⟩ ⟨26, 12, 0, -12, -2, 4, 4, -6, -4, 8, 2, 0⟩
      ⟨30, 12, 0, -8, 4, 12, -2, -6, 2, 0, -4, -4⟩ ⟨30, -12, 0, 8, 4, -12, -2, 6, 2, 0, -4, 4⟩
      ⟨26, -12, 0, 12, -2, -4, 4, 6, -4, -8, 2, 0⟩ ⟨28, -4, 0, -4, -2, -8, -2, 2, 2, 4, 2, 8⟩
      ⟨640, 480, 0, -260, -44, 292, 108, -240, -108, 188, 44, -220⟩
      ⟨780, 0, 0, 0, 236, 0, -228, 0, 228, 0, -236, 0⟩
      ⟨640, -480, 0, 260, -44, -292, 108, 240, -108, -188, 44, 220⟩
      ⟨489328, 365792, 0, -125440, 141344, 208544, -111440, -182896, 111440, 157248, -141344,
        -240352⟩
      164204096 (by decide) (by decide), by norm_num⟩,
   ⟨psd_finset_prod6_seqB28 (Finset.Icc 1 6) (4 * ·) 1 2 3 4 5 6
      ⟨30, -4, 0, -4, 2, -8, 2, 2, -2, 4, -2, 8⟩ ⟨32, -12, 0, 12, 2, -4, -4, 6, 4, -8, -2, 0⟩
      ⟨28, -12, 0, 8, -4, -12, 2, 6, -2, 0, 4, 4⟩ ⟨28, 12, 0, -8, -4, 12, 2, -6, -2, 0, 4, -4⟩
      ⟨32, 12, 0, -12, 2, 4, -4, -6, 4, 8, -2, 0⟩ ⟨30, 4, 0, 4, 2, 8, 2, -2, -2, -4, -2, -8⟩
      ⟨872, -448, 0, 204, 188, -404, -8, 224, 8, -44, -188, 244⟩
      ⟨664, 0, 0, 0, -228, 0, 4, 0, -4, 0, 228, 0⟩
      ⟨872, 448, 0, -204, 188, 404, -8, -224, 8, 44, -188, -244⟩
      ⟨495824, -207712, 0, 142288, -73952, -214160, 38432, 103856, -38432, 6448, 73952, 65424⟩
      315341888 (by decide) (by decide), by norm_num⟩⟩

/-- Exact values and factorizations of the PSD products of `seqA28` and `seqB28` over
`4 * j + 2` for `0 ≤ j ≤ 6` with `j ≠ 3`. -/
theorem psd_prod_four_mul_add_two_seq28 :
    ((∏ j ∈ (Finset.range 7).erase 3, psd seqA28 (4 * j + 2)) = (340963904 : ℝ) ∧
      (340963904 : ℕ) = 2 ^ 6 * 29 * 183709) ∧
    ((∏ j ∈ (Finset.range 7).erase 3, psd seqB28 (4 * j + 2)) = (20892992 : ℝ) ∧
      (20892992 : ℕ) = 2 ^ 6 * 29 * 11257) := by
  exact ⟨⟨psd_finset_prod6_seqA28 ((Finset.range 7).erase 3) (fun j ↦ 4 * j + 2) 0 1 2 4 5 6
      ⟨38, -12, 0, 4, 8, 0, -10, 6, 10, -12, -8, 8⟩ ⟨30, 12, 0, 0, 2, 4, 8, -6, -8, 8, -2, -12⟩
      ⟨28, 4, 0, 4, -10, -4, 2, -2, -2, 8, 10, -8⟩ ⟨28, -4, 0, -4, -10, 4, 2, 2, -2, -8, 10, 8⟩
      ⟨30, -12, 0, 0, 2, -4, 8, 6, -8, -8, -2, 12⟩ ⟨38, 12, 0, -4, 8, 0, -10, -6, 10, 12, -8, -8⟩
      ⟨972, 312, 0, -96, 364, 268, -96, -156, 96, 44, -364, -216⟩
      ⟨840, 0, 0, 0, -484, 0, -72, 0, 72, 0, 484, 0⟩
      ⟨972, -312, 0, 96, 364, -268, -96, 156, 96, -44, -364, 216⟩
      ⟨491296, 79456, 0, -61088, -171600, 105600, 12208, -39728, -12208, -26144, 171600, -18368⟩
      340963904 (by decide) (by decide), by norm_num⟩,
   ⟨psd_finset_prod6_seqB28 ((Finset.range 7).erase 3) (fun j ↦ 4 * j + 2) 0 1 2 4 5 6
      ⟨20, 12, 0, -4, -8, 0, 10, -6, -10, 12, 8, -8⟩ ⟨28, -12, 0, 0, -2, -4, -8, 6, 8, -8, 2, 12⟩
      ⟨30, -4, 0, -4, 10, 4, -2, 2, 2, -8, -10, 8⟩ ⟨30, 4, 0, 4, 10, -4, -2, -2, 2, 8, -10, -8⟩
      ⟨28, 12, 0, 0, -2, 4, -8, -6, 8, 8, 2, -12⟩ ⟨20, -12, 0, 4, -8, 0, 10, 6, -10, -12, 8, 8⟩
      ⟨392, 312, 0, -328, -216, 36, 20, -156, -20, 276, 216, 16⟩
      ⟨956, 0, 0, 0, 676, 0, -304, 0, 304, 0, -676, 0⟩
      ⟨392, -312, 0, 328, -216, -36, 20, 156, -20, -276, 216, -16⟩
      ⟨155824, -23552, 0, -31392, 64576, -39632, -39296, 11776, 39296, 16080, -64576, 54944⟩
      20892992 (by decide) (by decide), by norm_num⟩⟩

/-- Exact values and factorizations of the PSD products of `seqA28` and `seqB28` over
`{1, 5, 9, 13, 17, 25}`. -/
theorem psd_prod_odd_one_mod_four_seq28 :
    ((∏ j ∈ ({1, 5, 9, 13, 17, 25} : Finset ℕ), psd seqA28 j) = (120847168 : ℝ) ∧
      (120847168 : ℕ) = 2 ^ 6 * 13 ^ 2 * 11173) ∧
    ((∏ j ∈ ({1, 5, 9, 13, 17, 25} : Finset ℕ), psd seqB28 j) = (510607168 : ℝ) ∧
      (510607168 : ℕ) = 2 ^ 6 * 7978237) := by
  exact ⟨⟨psd_finset_prod6_seqA28 {1, 5, 9, 13, 17, 25} id 1 5 9 13 17 25
      ⟨30, 8, 0, -6, 10, 6, -2, -4, 2, 2, -10, -2⟩ ⟨28, 4, 0, 0, -2, 6, -8, -2, 8, -2, 2, -4⟩
      ⟨28, -4, 0, 0, -2, -6, -8, 2, 8, 2, 2, 4⟩ ⟨30, -8, 0, 6, 10, -6, -2, 4, 2, -2, -10, 2⟩
      ⟨20, 4, 0, -6, -8, 0, 10, -2, -10, 4, 8, 2⟩ ⟨20, -4, 0, 6, -8, 0, 10, 2, -10, -4, 8, -2⟩
      ⟨772, 416, 0, -156, 228, 312, -172, -208, 172, 104, -228, -260⟩
      ⟨772, -416, 0, 156, 228, -312, -172, 208, 172, -104, -228, 260⟩
      ⟨416, 0, 0, 0, -396, 0, 608, 0, -608, 0, 396, 0⟩
      ⟨461824, 0, 0, 0, 192656, 0, -168976, 0, 168976, 0, -192656, 0⟩
      120847168 (by decide) (by decide), by norm_num⟩,
   ⟨psd_finset_prod6_seqB28 {1, 5, 9, 13, 17, 25} id 1 5 9 13 17 25
      ⟨28, -8, 0, 6, -10, -6, 2, 4, -2, -2, 10, 2⟩ ⟨30, -4, 0, 0, 2, -6, 8, 2, -8, 2, -2, 4⟩
      ⟨30, 4, 0, 0, 2, 6, 8, -2, -8, -2, -2, -4⟩ ⟨28, 8, 0, -6, -10, 6, 2, -4, -2, 2, 10, -2⟩
      ⟨38, -4, 0, 6, 8, 0, -10, 2, 10, -4, -8, -2⟩ ⟨38, 4, 0, -6, 8, 0, -10, -2, 10, 4, -8, 2⟩
      ⟨772, -280, 0, 192, -236, -384, 408, 140, -408, 104, 236, 88⟩
      ⟨772, 280, 0, -192, -236, 384, 408, -140, -408, -104, 236, -88⟩
      ⟨1460, 0, 0, 0, 532, 0, -552, 0, 552, 0, -532, 0⟩
      ⟨537920, 0, 0, 0, -504736, 0, 816560, 0, -816560, 0, 504736, 0⟩
      510607168 (by decide) (by decide), by norm_num⟩⟩

/-- Exact values and factorizations of the PSD products of `seqA28` and `seqB28` over
`{3, 11, 15, 19, 23, 27}`. -/
theorem psd_prod_odd_three_mod_four_seq28 :
    ((∏ j ∈ ({3, 11, 15, 19, 23, 27} : Finset ℕ), psd seqA28 j) = (288564032 : ℝ) ∧
      (288564032 : ℕ) = 2 ^ 6 * 113 * 39901) ∧
    ((∏ j ∈ ({3, 11, 15, 19, 23, 27} : Finset ℕ), psd seqB28 j) = (36675136 : ℝ) ∧
      (36675136 : ℕ) = 2 ^ 6 * 757 ^ 2) := by
  exact ⟨⟨psd_finset_prod6_seqA28 {3, 11, 15, 19, 23, 27} id 3 11 15 19 23 27
      ⟨28, -4, 0, 6, -12, -4, -2, 2, 2, 0, 12, -2⟩ ⟨28, 4, 0, -6, -12, 4, -2, -2, 2, 0, 12, 2⟩
      ⟨26, -8, 0, 2, -2, -6, 14, 4, -14, -2, 2, 6⟩ ⟨40, 4, 0, -4, 14, -2, -12, -2, 12, 6, -14, 0⟩
      ⟨40, -4, 0, 4, 14, 2, -12, 2, 12, -6, -14, 0⟩ ⟨26, 8, 0, -2, -2, 6, 14, -4, -14, 2, 2, -6⟩
      ⟨1104, 0, 0, 0, -636, 0, -368, 0, 368, 0, 636, 0⟩
      ⟨1052, -368, 0, 20, 468, -328, -116, 184, 116, -40, -468, 348⟩
      ⟨1052, 368, 0, -20, 468, 328, -116, -184, 116, 40, -468, -348⟩
      ⟨510352, 91488, 0, -102416, -195088, -80432, -76416, -45744, 76416, 171920, 195088, 10928⟩
      288564032 (by decide) (by decide), by norm_num⟩,
   ⟨psd_finset_prod6_seqB28 {3, 11, 15, 19, 23, 27} id 3 11 15 19 23 27
      ⟨30, 4, 0, -6, 12, 4, 2, -2, -2, 0, -12, 2⟩ ⟨30, -4, 0, 6, 12, -4, 2, 2, -2, 0, -12, -2⟩
      ⟨32, 8, 0, -2, 2, 6, -14, -4, 14, 2, -2, -6⟩ ⟨18, -4, 0, 4, -14, 2, 12, 2, -12, -6, 14, 0⟩
      ⟨18, 4, 0, -4, -14, -2, 12, -2, -12, 6, 14, 0⟩ ⟨32, -8, 0, 2, 2, -6, -14, 4, 14, -2, -2, 6⟩
      ⟨1220, 0, 0, 0, 756, 0, -136, 0, 136, 0, -756, 0⟩
      ⟨588, -136, 0, 136, -228, 136, -232, 68, 232, -272, 228, 0⟩
      ⟨588, 136, 0, -136, -228, -136, -232, -68, 232, 272, 228, 0⟩
      ⟨259792, 189856, 0, -44880, 134816, 156672, -14704, -94928, 14704, 33184, -134816, -144976⟩
      36675136 (by decide) (by decide), by norm_num⟩⟩

private lemma sub_psd_seq28_eq {s : ℕ} (hs1 : 1 ≤ s) (hs28 : s < 28) :
    58 - psd seqA28 s = psd seqB28 s ∧ 58 - psd seqB28 s = psd seqA28 s := by
  have hsum : psd seqA28 s + psd seqB28 s = 58 := by
    have h := isQuaternaryLegendrePair_seq28.psd_add_eq hs1 hs28
    norm_num at h
    exact h
  exact ⟨by linarith, by linarith⟩

private lemma shifted_prod_eq_A (S : Finset ℕ) (f : ℕ → ℕ)
    (hS : ∀ j ∈ S, 1 ≤ f j ∧ f j < 28) :
    (∏ j ∈ S, (58 - psd seqA28 (f j))) = ∏ j ∈ S, psd seqB28 (f j) :=
  Finset.prod_congr rfl fun j hj ↦ (sub_psd_seq28_eq (hS j hj).1 (hS j hj).2).1

private lemma shifted_prod_eq_B (S : Finset ℕ) (f : ℕ → ℕ)
    (hS : ∀ j ∈ S, 1 ≤ f j ∧ f j < 28) :
    (∏ j ∈ S, (58 - psd seqB28 (f j))) = ∏ j ∈ S, psd seqA28 (f j) :=
  Finset.prod_congr rfl fun j hj ↦ (sub_psd_seq28_eq (hS j hj).1 (hS j hj).2).2

/-- The eight `58 - PSD` spectral products of `(seqA28, seqB28)` match the swapped PSD products
`315341888, 164204096, 20892992, 340963904, 510607168, 120847168, 36675136, 288564032`. -/
theorem shifted_psd_prod_seq28 :
    (∏ j ∈ Finset.Icc 1 6, (58 - psd seqA28 (4 * j))) = (315341888 : ℝ) ∧
    (∏ j ∈ Finset.Icc 1 6, (58 - psd seqB28 (4 * j))) = (164204096 : ℝ) ∧
    (∏ j ∈ (Finset.range 7).erase 3, (58 - psd seqA28 (4 * j + 2))) = (20892992 : ℝ) ∧
    (∏ j ∈ (Finset.range 7).erase 3, (58 - psd seqB28 (4 * j + 2))) = (340963904 : ℝ) ∧
    (∏ j ∈ ({1, 5, 9, 13, 17, 25} : Finset ℕ), (58 - psd seqA28 j)) = (510607168 : ℝ) ∧
    (∏ j ∈ ({1, 5, 9, 13, 17, 25} : Finset ℕ), (58 - psd seqB28 j)) = (120847168 : ℝ) ∧
    (∏ j ∈ ({3, 11, 15, 19, 23, 27} : Finset ℕ), (58 - psd seqA28 j)) = (36675136 : ℝ) ∧
    (∏ j ∈ ({3, 11, 15, 19, 23, 27} : Finset ℕ), (58 - psd seqB28 j)) = (288564032 : ℝ) := by
  exact ⟨(shifted_prod_eq_A _ (4 * ·) (by decide)).trans psd_prod_mul_four_seq28.2.1,
    (shifted_prod_eq_B _ (4 * ·) (by decide)).trans psd_prod_mul_four_seq28.1.1,
    (shifted_prod_eq_A _ (fun j ↦ 4 * j + 2) (by decide)).trans
      psd_prod_four_mul_add_two_seq28.2.1,
    (shifted_prod_eq_B _ (fun j ↦ 4 * j + 2) (by decide)).trans
      psd_prod_four_mul_add_two_seq28.1.1,
    (shifted_prod_eq_A _ id (by decide)).trans psd_prod_odd_one_mod_four_seq28.2.1,
    (shifted_prod_eq_B _ id (by decide)).trans psd_prod_odd_one_mod_four_seq28.1.1,
    (shifted_prod_eq_A _ id (by decide)).trans psd_prod_odd_three_mod_four_seq28.2.1,
    (shifted_prod_eq_B _ id (by decide)).trans psd_prod_odd_three_mod_four_seq28.1.1⟩

/-! ### Primality, squarefree parts, and modulo-28 congruences -/

private lemma prime_29 : Nat.Prime 29 := by norm_num
private lemma prime_113 : Nat.Prime 113 := by norm_num
private lemma prime_1933 : Nat.Prime 1933 := by norm_num
private lemma prime_2549 : Nat.Prime 2549 := by norm_num
private lemma prime_11173 : Nat.Prime 11173 := by norm_num
private lemma prime_11257 : Nat.Prime 11257 := by norm_num
private lemma prime_39901 : Nat.Prime 39901 := by norm_num
private lemma prime_52361 : Nat.Prime 52361 := by norm_num
private lemma prime_183709 : Nat.Prime 183709 := by norm_num
private lemma prime_7978237 : Nat.Prime 7978237 := by norm_num

/-- All thirteen odd factors `7, 13, 29, 113, 757, 1933, 2549, 11173, 11257, 39901, 52361,
183709, 7978237` occurring in the eight length-`28` spectral product factorizations are prime. -/
theorem prime_factors_psd_prod_seq28 :
    ∀ p ∈ ({7, 13, 29, 113, 757, 1933, 2549, 11173, 11257, 39901, 52361, 183709,
        7978237} : Finset ℕ), Nat.Prime p := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private lemma squarefreePart_of_eq_mul_sq {N d m : ℕ} (hm : m ≠ 0)
    (hN : N = d * m ^ 2) (hd : Squarefree d) :
    ((N : ℚ)).squarefreePart = (d : ℤ) := by
  have hcast : (N : ℚ) = ((d : ℤ) : ℚ) * (m : ℚ) ^ 2 := by
    exact_mod_cast hN
  have hdz : Squarefree (d : ℤ) := Int.squarefree_natCast.mpr hd
  rw [hcast, Rat.squarefreePart_mul_sq _ (Nat.cast_ne_zero.mpr hm),
    Rat.squarefreePart_intCast_of_squarefree hdz]

private lemma squarefree_mul_of_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hcop : p.Coprime q) : Squarefree (p * q) :=
  Nat.squarefree_mul_iff.mpr ⟨hcop, hp.prime.squarefree, hq.prime.squarefree⟩

/-- Exact rational squarefree parts of the four even-frequency spectral products of
`(seqA28, seqB28)`. -/
theorem squarefreePart_psd_prod_even_seq28 :
    ((164204096 : ℕ) : ℚ).squarefreePart = 52361 ∧
      ((315341888 : ℕ) : ℚ).squarefreePart = 1933 * 2549 ∧
      ((340963904 : ℕ) : ℚ).squarefreePart = 29 * 183709 ∧
      ((20892992 : ℕ) : ℚ).squarefreePart = 29 * 11257 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact squarefreePart_of_eq_mul_sq (m := 56) (by decide) (by norm_num)
      prime_52361.prime.squarefree
  · exact (squarefreePart_of_eq_mul_sq (d := 1933 * 2549) (m := 8) (by decide) (by norm_num)
      (squarefree_mul_of_primes prime_1933 prime_2549 (by decide))).trans (by norm_num)
  · exact (squarefreePart_of_eq_mul_sq (d := 29 * 183709) (m := 8) (by decide) (by norm_num)
      (squarefree_mul_of_primes prime_29 prime_183709 (by decide))).trans (by norm_num)
  · exact (squarefreePart_of_eq_mul_sq (d := 29 * 11257) (m := 8) (by decide) (by norm_num)
      (squarefree_mul_of_primes prime_29 prime_11257 (by decide))).trans (by norm_num)

/-- Exact rational squarefree parts of the four odd-frequency spectral products of
`(seqA28, seqB28)`. -/
theorem squarefreePart_psd_prod_odd_seq28 :
    ((120847168 : ℕ) : ℚ).squarefreePart = 11173 ∧
      ((510607168 : ℕ) : ℚ).squarefreePart = 7978237 ∧
      ((288564032 : ℕ) : ℚ).squarefreePart = 113 * 39901 ∧
      ((36675136 : ℕ) : ℚ).squarefreePart = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact squarefreePart_of_eq_mul_sq (m := 104) (by decide) (by norm_num)
      prime_11173.prime.squarefree
  · exact squarefreePart_of_eq_mul_sq (m := 8) (by decide) (by norm_num)
      prime_7978237.prime.squarefree
  · exact (squarefreePart_of_eq_mul_sq (d := 113 * 39901) (m := 8) (by decide) (by norm_num)
      (squarefree_mul_of_primes prime_113 prime_39901 (by decide))).trans (by norm_num)
  · exact squarefreePart_of_eq_mul_sq (d := 1) (m := 6056) (by decide) (by norm_num)
      squarefree_one

private lemma eq_of_prime_dvd_prime_int {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : (p : ℤ) ∣ (q : ℤ)) : p = q :=
  (Nat.prime_dvd_prime_iff_eq hp hq).mp (Int.natCast_dvd_natCast.mp h)

private lemma eq_or_eq_of_prime_dvd_mul_int {p q₁ q₂ : ℕ} (hp : p.Prime)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (h : (p : ℤ) ∣ (q₁ : ℤ) * (q₂ : ℤ)) :
    p = q₁ ∨ p = q₂ := by
  have hdvd : p ∣ q₁ * q₂ := Int.natCast_dvd_natCast.mp (by simpa [Int.natCast_mul] using h)
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq₁).mp h1)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp hq₂).mp h2)

/-- Every prime `p` dividing the squarefree part of any of the eight length-`28` spectral
products satisfies `p ≡ 1 (mod 28)`. -/
theorem prime_dvd_squarefreePart_psd_prod_mod_28 :
    ∀ N ∈ ({164204096, 315341888, 340963904, 20892992,
        120847168, 510607168, 288564032, 36675136} : Finset ℕ),
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ ((N : ℚ).squarefreePart) → p % 28 = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := squarefreePart_psd_prod_even_seq28
  obtain ⟨h5, h6, h7, h8⟩ := squarefreePart_psd_prod_odd_seq28
  intro N hN p hp hdvd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h1] at hdvd
    rw [eq_of_prime_dvd_prime_int hp prime_52361 hdvd]
  · rw [h2] at hdvd
    rcases eq_or_eq_of_prime_dvd_mul_int hp prime_1933 prime_2549 hdvd with rfl | rfl <;> rfl
  · rw [h3] at hdvd
    rcases eq_or_eq_of_prime_dvd_mul_int hp prime_29 prime_183709 hdvd with rfl | rfl <;> rfl
  · rw [h4] at hdvd
    rcases eq_or_eq_of_prime_dvd_mul_int hp prime_29 prime_11257 hdvd with rfl | rfl <;> rfl
  · rw [h5] at hdvd
    rw [eq_of_prime_dvd_prime_int hp prime_11173 hdvd]
  · rw [h6] at hdvd
    rw [eq_of_prime_dvd_prime_int hp prime_7978237 hdvd]
  · rw [h7] at hdvd
    rcases eq_or_eq_of_prime_dvd_mul_int hp prime_113 prime_39901 hdvd with rfl | rfl <;> rfl
  · rw [h8] at hdvd
    exact absurd (Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hdvd)) hp.ne_one

end Papers.arxiv_2408_16318
