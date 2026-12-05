module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anay Aggarwal, Manu Isaacs,
   "An Elementary Method For Fast Modular Exponentiation With Factored Modulus",
   arXiv:2401.10497, https://arxiv.org/abs/2401.10497. Original paper copyright (c) 2024
   Anay Aggarwal, Manu Isaacs, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Papers.arxiv_2401_10497.InversePairs
public import Papers.arxiv_2401_10497.Machines
public import Papers.arxiv_2401_10497.Preliminaries

import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Modular Exponentiation: Matrices, Linear Recurrences, and Ring Extensions

Formalization of Section 5 of Anay Aggarwal and Manu Isaacs, *An Elementary Method For Fast Modular
Exponentiation With Factored Modulus* (`arXiv:2401.10497`), proved under standard Lean axioms:

1. **General linear group modular exponentiation**: lifting `A : GL (Fin d) (ZMod m)` to the
   submodulus `T = ∏ j, p_j ^ (t j)` yields `(A ^ |GL_d(ZMod T)| - 1) ^ ℓ = 0`, giving a
   straight-line program `fastMatExpSLP` computing `A ^ n` with explicit logarithmic multiplication
   step bounds (`mulSteps_fastMatExpSLP_le` and `mulSteps_fastMatExpSLP_le_nice`).
2. **Linear recurrence sequences and Fibonacci numbers**: encoding degree-`d` recurrences over
   `ZMod m` via their `d × d` companion matrices in `GL (Fin d) (ZMod m)` (whenever `IsUnit (c 0)`),
   specializing to Fibonacci numbers modulo prime powers in `O(k + log p)` matrix multiplications
   (`fastLinearRec_eval`, `fastLinearRec_mulSteps_le`, `fastFib_eval`,
   `fastFib_mulSteps_prime_pow_le`).
3. **Finite ring extensions over `ZMod (p ^ k)` and Gaussian integers**: reducing modulo `p` to a
   finite field `F` gives `(x ^ (|F| - 1) - 1) ^ k = 0` when `π x ≠ 0` and `x ^ k = 0` when
   `π x = 0`, yielding unconditional `O(k + log |F|)` exponentiation for every `x : R`
   (`evalAlgSLP_ringExt_fastExp`, `algFastExpSLP_ringExt_length_le`), instantiated on Gaussian
   integers `GaussianZMod (p ^ k)` for primes `p ≡ 3 (mod 4)` together with their `2 × 2` matrix
   representation `gaussianToMatrix`.

## Main declarations

- **Matrix modular exponentiation**:
  - `Papers.arxiv_2401_10497.gl_pow_card_sub_one_pow_truncLen_eq_zero`,
    `Papers.arxiv_2401_10497.fastMatExpSLP`,
    `Papers.arxiv_2401_10497.evalMatSLP_fastMatExpSLP`,
    `Papers.arxiv_2401_10497.mulSteps_fastMatExpSLP_le`,
    `Papers.arxiv_2401_10497.mulSteps_fastMatExpSLP_le_nice`,
    `Papers.arxiv_2401_10497.mulSteps_fastMatExpSLP_d_one_le`.
- **Linear recurrences and Fibonacci numbers**:
  - `Papers.arxiv_2401_10497.linearRecSeq`,
    `Papers.arxiv_2401_10497.companionMatrix`,
    `Papers.arxiv_2401_10497.det_companionMatrix`,
    `Papers.arxiv_2401_10497.isUnit_det_companionMatrix`,
    `Papers.arxiv_2401_10497.companionGL`,
    `Papers.arxiv_2401_10497.companionMatrix_pow_mulVec`,
    `Papers.arxiv_2401_10497.fastLinearRec_eval`,
    `Papers.arxiv_2401_10497.fastLinearRec_mulSteps_le`,
    `Papers.arxiv_2401_10497.fastLinearRec_mulSteps_le_nice`.
  - `Papers.arxiv_2401_10497.fibModSeq`,
    `Papers.arxiv_2401_10497.fibCompanionGL`,
    `Papers.arxiv_2401_10497.fastFib_eval`,
    `Papers.arxiv_2401_10497.primePowModulus`,
    `Papers.arxiv_2401_10497.fastFib_mulSteps_prime_pow_le`.
- **Finite ring extensions and Gaussian integers**:
  - `Papers.arxiv_2401_10497.alg_pow_card_sub_one_sub_one_pow_eq_zero`,
    `Papers.arxiv_2401_10497.evalAlgSLP_ringExt_fastExp`,
    `Papers.arxiv_2401_10497.algFastExpSLP_ringExt_length_le`,
    `Papers.arxiv_2401_10497.ringExt_mod_cardF_counterexample`.
  - `Papers.arxiv_2401_10497.GaussianZMod`,
    `Papers.arxiv_2401_10497.gaussianModPrimeHom`,
    `Papers.arxiv_2401_10497.ker_gaussianModPrimeHom_le`,
    `Papers.arxiv_2401_10497.gaussianZModField`,
    `Papers.arxiv_2401_10497.evalAlgSLP_gaussian_fastExp`,
    `Papers.arxiv_2401_10497.algFastExpSLP_gaussian_length_le`,
    `Papers.arxiv_2401_10497.gaussianToMatrix`,
    `Papers.arxiv_2401_10497.gaussianUnitsToGL`.

## Source correspondence

- Section 5, Theorem 5.1 (`main.tex` lines 572–577):
  `gl_pow_card_sub_one_pow_truncLen_eq_zero`, `fastMatExpSLP`, `evalMatSLP_fastMatExpSLP`,
  `mulSteps_fastMatExpSLP_le`.
- Section 5, Corollary 5.2 and Remark (`main.tex` lines 582–590):
  `mulSteps_fastMatExpSLP_le_nice`, `mulSteps_fastMatExpSLP_d_one_le`.
- Section 5, Corollary 5.3 and Remark (`main.tex` lines 592–602):
  `linearRecSeq`, `companionMatrix`, `det_companionMatrix`, `isUnit_det_companionMatrix`,
  `companionGL`, `companionMatrix_pow_mulVec`, `fastLinearRec_eval`, `fastLinearRec_mulSteps_le`,
  `fibModSeq`, `fibCompanionGL`, `fastFib_eval`, `fastFib_mulSteps_prime_pow_le`.
- Section 5, Theorem 5.4 and Gaussian integer example (`main.tex` lines 606–612):
  `alg_pow_card_sub_one_sub_one_pow_eq_zero`, `evalAlgSLP_ringExt_fastExp`,
  `algFastExpSLP_ringExt_length_le`, `GaussianZMod`, `gaussianModPrimeHom`,
  `ker_gaussianModPrimeHom_le`, `gaussianZModField`, `evalAlgSLP_gaussian_fastExp`,
  `algFastExpSLP_gaussian_length_le`, `gaussianToMatrix`, `gaussianUnitsToGL`.

## Formalization Notes

- In the proof of the ring-extension exponentiation theorem (`main.tex` line 610), the text writes
  "except that we decompose the exponent modulo $|F|$" instead of $|F| - 1 = |F^\times|$. Because
  $|F|$ and $|F| - 1$ are coprime, decomposing modulo $|F|$ fails even for
  $R = \mathbb{Z}/9\mathbb{Z}$, $F = \mathbb{F}_3$, and $x = 2$, where
  $(2^3 - 1)^2 \equiv 4 \not\equiv 0 \pmod{9}$ whereas $(2^{3 - 1} - 1)^2 \equiv 0 \pmod{9}$;
  see `ringExt_mod_cardF_counterexample`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2401_10497

private lemma nat_log2_cast_le_log_div_log_two {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.log2 n : ℕ) : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow : (2 : ℕ) ^ Nat.log2 n ≤ n := by
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 (by omega)
  have hpow_real : ((2 : ℝ) ^ Nat.log2 n) ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog : Real.log ((2 : ℝ) ^ Nat.log2 n) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hpow_real
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ hlog2_pos).mpr hlog

private lemma ringHom_mapMatrix_mul {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {d : ℕ} (M N : Matrix (Fin d) (Fin d) R) :
    RingHom.mapMatrix f (M * N) = RingHom.mapMatrix f M * RingHom.mapMatrix f N := by
  ext i j
  simp [RingHom.mapMatrix, Matrix.mul_apply, map_mul]

private lemma ringHom_mapMatrix_sub {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    {d : ℕ} (M N : Matrix (Fin d) (Fin d) R) :
    RingHom.mapMatrix f (M - N) = RingHom.mapMatrix f M - RingHom.mapMatrix f N := by
  ext i j
  simp [RingHom.mapMatrix, map_sub]

private lemma ringHom_mapMatrix_one {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {d : ℕ} : RingHom.mapMatrix f (1 : Matrix (Fin d) (Fin d) R) = 1 := by
  ext i j
  simp [RingHom.mapMatrix, Matrix.one_apply]

private lemma ringHom_mapMatrix_pow {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {d : ℕ} (M : Matrix (Fin d) (Fin d) R) (n : ℕ) :
    RingHom.mapMatrix f (M ^ n) = (RingHom.mapMatrix f M) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ringHom_mapMatrix_mul, ih, pow_succ]

/-! ### 1. Matrix Modular Exponentiation -/

/-- For any invertible matrix `A` over `ZMod F.modulus` and submodulus parameters
`1 ≤ t j ≤ F.exps j`, `(A ^ |GL_d(ZMod T)| - 1) ^ F.truncLen t = 0`. -/
theorem gl_pow_card_sub_one_pow_truncLen_eq_zero {k : ℕ} (F : Nat.FactoredModulus k)
    (t : Fin k → ℕ) (ht : ∀ j, 1 ≤ t j ∧ t j ≤ F.exps j) (d : ℕ)
    (A : Matrix.GeneralLinearGroup (Fin d) (ZMod F.modulus)) :
    (A.val ^ Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod (F.subModulus t))) - 1) ^
      F.truncLen t = 0 := by
  let T := F.subModulus t
  let G_ord := Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod T))
  have hdvd_T : T ∣ F.modulus := F.subModulus_dvd_modulus fun j ↦ (ht j).2
  let π : ZMod F.modulus →+* ZMod T := ZMod.castHom hdvd_T (ZMod T)
  let φ : Matrix.GeneralLinearGroup (Fin d) (ZMod F.modulus) →*
      Matrix.GeneralLinearGroup (Fin d) (ZMod T) := Matrix.GeneralLinearGroup.map π
  have hord : (φ A) ^ G_ord = 1 := Group.pow_order_eq_one rfl (φ A)
  have hmap_pow : RingHom.mapMatrix π (A.val ^ G_ord) = 1 := by
    have h1 : ((φ A) ^ G_ord).val = (1 : Matrix (Fin d) (Fin d) (ZMod T)) :=
      congrArg Units.val hord
    rw [Units.val_pow_eq_pow_val] at h1
    have h2 : (φ A).val = RingHom.mapMatrix π A.val := rfl
    rw [h2] at h1
    exact (ringHom_mapMatrix_pow π A.val G_ord).trans h1
  let B : Matrix (Fin d) (Fin d) (ZMod F.modulus) := A.val ^ G_ord - 1
  have hB_entry : ∀ i j : Fin d, ∃ c : ZMod F.modulus, B i j = (T : ZMod F.modulus) * c := by
    intro i j
    have hπ0 : π (B i j) = 0 := by
      have hsub : RingHom.mapMatrix π B = 0 := by
        dsimp [B]
        rw [ringHom_mapMatrix_sub, hmap_pow, ringHom_mapMatrix_one, sub_self]
      exact congr_fun (congr_fun hsub i) j
    have hdvd_val : T ∣ (B i j).val := by
      have hcast : ((B i j).val : ZMod T) = 0 := by
        have h := hπ0
        conv_lhs at h => rw [← ZMod.natCast_zmod_val (B i j)]
        simpa [π] using h
      exact (ZMod.natCast_eq_zero_iff (B i j).val T).mp hcast
    obtain ⟨q, hq⟩ := hdvd_val
    refine ⟨(q : ZMod F.modulus), ?_⟩
    conv_lhs => rw [← ZMod.natCast_zmod_val (B i j), hq, Nat.cast_mul]
  choose C hC using hB_entry
  let C' : Matrix (Fin d) (Fin d) (ZMod F.modulus) := C
  have hB_smul : B = (T : ZMod F.modulus) • C' := by
    ext i j
    exact hC i j
  have hT_pow : (T : ZMod F.modulus) ^ F.truncLen t = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr
      (F.modulus_dvd_subModulus_pow_truncLen fun j ↦ (ht j).1)
  change B ^ F.truncLen t = 0
  rw [hB_smul, smul_pow, hT_pow, zero_smul]

/-- Fast matrix exponentiation straight-line program modulo `F.modulus` using subgroup order
`|GL_d(ZMod (F.subModulus t))|` and binomial truncation length `F.truncLen t`. -/
noncomputable def fastMatExpSLP {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) (d n : ℕ) :
    List (Matrix.MatInstr d F.modulus) :=
  Matrix.matFastExpSLP d F.modulus
    (Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod (F.subModulus t))))
    (F.truncLen t) n

/-- Definitional unfolding of `fastMatExpSLP`. -/
theorem fastMatExpSLP_def {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) (d n : ℕ) :
    fastMatExpSLP F t d n = Matrix.matFastExpSLP d F.modulus
      (Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod (F.subModulus t))))
      (F.truncLen t) n := rfl

/-- Functional correctness of `fastMatExpSLP`: evaluates to `A.val ^ n` for every
`A : GL (Fin d) (ZMod F.modulus)` when `1 ≤ t j ≤ F.exps j` for all `j`. -/
theorem evalMatSLP_fastMatExpSLP {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ)
    (ht : ∀ j, 1 ≤ t j ∧ t j ≤ F.exps j) (d : ℕ)
    (A : Matrix.GeneralLinearGroup (Fin d) (ZMod F.modulus)) (n : ℕ) :
    Matrix.evalMatSLP A.val (fastMatExpSLP F t d n) = A.val ^ n :=
  Matrix.evalMatSLP_matFastExpSLP A.val Nat.card_pos (F.truncLen_pos t)
    (gl_pow_card_sub_one_pow_truncLen_eq_zero F t ht d A) n

private lemma log_card_GL_subModulus {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ)
    (ht : ∀ j, 1 ≤ t j) (d : ℕ) :
    Real.log ((Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod (F.subModulus t))) : ℕ) : ℝ) =
      ∑ j, ((t j - 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * Real.log (F.primes j : ℝ) +
        ∑ j, ∑ i : Fin d, Real.log ((F.primes j : ℝ) ^ d - (F.primes j : ℝ) ^ i.val) := by
  rw [Matrix.card_GL_zmod_of_prod_prime_pow F.prime_primes F.injective_primes ht
    (F.subModulus_def t) d, Nat.cast_prod, Real.log_prod]
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow_ne : ((F.primes j ^ ((t j - 1) * d ^ 2) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (F.prime_primes j).ne_zero)
    have hprod_pos : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        0 < ((F.primes j ^ d - F.primes j ^ i.val : ℕ) : ℝ) := fun i _ ↦ by
      have hlt : F.primes j ^ i.val < F.primes j ^ d :=
        Nat.pow_lt_pow_right (F.prime_primes j).one_lt i.isLt
      exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
    have hprod_ne : ((∏ i : Fin d, (F.primes j ^ d - F.primes j ^ i.val) : ℕ) : ℝ) ≠ 0 := by
      rw [Nat.cast_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ (hprod_pos i hi).ne'
    rw [Nat.cast_mul, Real.log_mul hpow_ne hprod_ne, Nat.cast_pow, Real.log_pow,
      Nat.cast_prod, Real.log_prod fun i hi ↦ (hprod_pos i hi).ne']
    have hfirst : (((t j - 1) * d ^ 2 : ℕ) : ℝ) * Real.log (F.primes j : ℝ) =
        ((t j - 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * Real.log (F.primes j : ℝ) := by
      push_cast; ring
    have hsecond : ∑ i : Fin d, Real.log (((F.primes j ^ d - F.primes j ^ i.val : ℕ) : ℝ)) =
        ∑ i : Fin d, Real.log ((F.primes j : ℝ) ^ d - (F.primes j : ℝ) ^ i.val) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hle : F.primes j ^ i.val ≤ F.primes j ^ d :=
        Nat.pow_le_pow_right (F.prime_primes j).pos i.isLt.le
      rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]
    rw [hfirst, hsecond]
  · intro j _
    have hp_pos : 0 < F.primes j := (F.prime_primes j).pos
    have hprod_pos : 0 < ∏ i : Fin d, (F.primes j ^ d - F.primes j ^ i.val) :=
      Finset.prod_pos fun i _ ↦
        Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (F.prime_primes j).one_lt i.isLt)
    exact Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.pow_pos hp_pos) hprod_pos).ne'

/-- **Matrix modular exponentiation step bound**: `fastMatExpSLP F t d n` performs at most
`(4 / log 2) * (∑ j, (t_j - 1) d^2 log p_j + ∑ j, ∑ i < d, log(p_j^d - p_j^i)) + ℓ + 6`
matrix multiplications, independent of the exponent `n`. -/
theorem mulSteps_fastMatExpSLP_le {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ)
    (ht : ∀ j, 1 ≤ t j ∧ t j ≤ F.exps j) (d n : ℕ) :
    ((Matrix.mulSteps (fastMatExpSLP F t d n) : ℕ) : ℝ) ≤
      4 / Real.log 2 *
        (∑ j, ((t j - 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * Real.log (F.primes j : ℝ) +
          ∑ j, ∑ i : Fin d, Real.log ((F.primes j : ℝ) ^ d - (F.primes j : ℝ) ^ i.val)) +
        (F.truncLen t : ℝ) + 6 := by
  let G_ord := Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod (F.subModulus t)))
  have hG_pos : 1 ≤ G_ord := Nat.card_pos
  have hsteps : Matrix.mulSteps (fastMatExpSLP F t d n) ≤ 4 * Nat.log2 G_ord + F.truncLen t + 6 :=
    Matrix.mulSteps_matFastExpSLP_le d F.modulus G_ord (F.truncLen t) n hG_pos
  have hsteps_real : ((Matrix.mulSteps (fastMatExpSLP F t d n) : ℕ) : ℝ) ≤
      4 * ((Nat.log2 G_ord : ℕ) : ℝ) + (F.truncLen t : ℝ) + 6 := by exact_mod_cast hsteps
  have hlog2 := nat_log2_cast_le_log_div_log_two hG_pos
  have hcard_log : Real.log (G_ord : ℝ) =
      ∑ j, ((t j - 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * Real.log (F.primes j : ℝ) +
        ∑ j, ∑ i : Fin d, Real.log ((F.primes j : ℝ) ^ d - (F.primes j : ℝ) ^ i.val) :=
    log_card_GL_subModulus F t (fun j ↦ (ht j).1) d
  have h4 : 4 * ((Nat.log2 G_ord : ℕ) : ℝ) ≤ 4 / Real.log 2 * Real.log (G_ord : ℝ) := by
    calc 4 * ((Nat.log2 G_ord : ℕ) : ℝ)
        ≤ 4 * (Real.log (G_ord : ℝ) / Real.log 2) := by linarith
      _ = 4 / Real.log 2 * Real.log (G_ord : ℝ) := by ring
  rw [hcard_log] at h4
  linarith

/-- **Simplified matrix modular exponentiation step bound**: using `log(p_j^d - p_j^i) ≤ d log p_j`,
`fastMatExpSLP F t d n` performs at most `(4 / log 2) * d^2 * ∑ j, t_j log p_j + ℓ + 6`
matrix multiplications. -/
theorem mulSteps_fastMatExpSLP_le_nice {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ)
    (ht : ∀ j, 1 ≤ t j ∧ t j ≤ F.exps j) (d n : ℕ) :
    ((Matrix.mulSteps (fastMatExpSLP F t d n) : ℕ) : ℝ) ≤
      4 / Real.log 2 * ((d : ℝ) ^ 2 * ∑ j, (t j : ℝ) * Real.log (F.primes j : ℝ)) +
        (F.truncLen t : ℝ) + 6 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbase := mulSteps_fastMatExpSLP_le F t ht d n
  have hsum_le :
      (∑ j, ((t j - 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * Real.log (F.primes j : ℝ) +
        ∑ j, ∑ i : Fin d, Real.log ((F.primes j : ℝ) ^ d - (F.primes j : ℝ) ^ i.val)) ≤
        (d : ℝ) ^ 2 * ∑ j, (t j : ℝ) * Real.log (F.primes j : ℝ) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hp_pos : (0 : ℝ) < F.primes j := Nat.cast_pos.mpr (F.prime_primes j).pos
    have hinner : ∑ i : Fin d, Real.log ((F.primes j : ℝ) ^ d - (F.primes j : ℝ) ^ i.val) ≤
        (d : ℝ) ^ 2 * Real.log (F.primes j : ℝ) := by
      calc ∑ i : Fin d, Real.log ((F.primes j : ℝ) ^ d - (F.primes j : ℝ) ^ i.val)
          ≤ ∑ _i : Fin d, ((d : ℝ) * Real.log (F.primes j : ℝ)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hdiff_pos : 0 < (F.primes j : ℝ) ^ d - (F.primes j : ℝ) ^ i.val := by
              have hlt : F.primes j ^ i.val < F.primes j ^ d :=
                Nat.pow_lt_pow_right (F.prime_primes j).one_lt i.isLt
              have hlt' : (F.primes j : ℝ) ^ i.val < (F.primes j : ℝ) ^ d := by exact_mod_cast hlt
              linarith
            have hdiff_le : (F.primes j : ℝ) ^ d - (F.primes j : ℝ) ^ i.val ≤
                (F.primes j : ℝ) ^ d := by
              linarith [show (0 : ℝ) < (F.primes j : ℝ) ^ i.val by positivity]
            calc Real.log ((F.primes j : ℝ) ^ d - (F.primes j : ℝ) ^ i.val)
                ≤ Real.log ((F.primes j : ℝ) ^ d) := Real.log_le_log hdiff_pos hdiff_le
              _ = (d : ℝ) * Real.log (F.primes j : ℝ) := Real.log_pow (F.primes j : ℝ) d
        _ = (d : ℝ) ^ 2 * Real.log (F.primes j : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have ht1 : ((t j - 1 : ℕ) : ℝ) = (t j : ℝ) - 1 := by
      rw [Nat.cast_sub (ht j).1, Nat.cast_one]
    rw [ht1]
    nlinarith
  have hmul : 4 / Real.log 2 *
      (∑ j, ((t j - 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * Real.log (F.primes j : ℝ) +
        ∑ j, ∑ i : Fin d, Real.log ((F.primes j : ℝ) ^ d - (F.primes j : ℝ) ^ i.val)) ≤
      4 / Real.log 2 * ((d : ℝ) ^ 2 * ∑ j, (t j : ℝ) * Real.log (F.primes j : ℝ)) :=
    mul_le_mul_of_nonneg_left hsum_le (by positivity)
  linarith

/-- Specialization of `mulSteps_fastMatExpSLP_le_nice` to `d = 1`, recovering the scalar
factored-modulus exponentiation step bound `(4 / log 2) * ∑ j, t_j log p_j + ℓ + 6`. -/
theorem mulSteps_fastMatExpSLP_d_one_le {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ)
    (ht : ∀ j, 1 ≤ t j ∧ t j ≤ F.exps j) (n : ℕ) :
    ((Matrix.mulSteps (fastMatExpSLP F t 1 n) : ℕ) : ℝ) ≤
      4 / Real.log 2 * (∑ j, (t j : ℝ) * Real.log (F.primes j : ℝ)) +
        (F.truncLen t : ℝ) + 6 := by
  have h := mulSteps_fastMatExpSLP_le_nice F t ht 1 n
  simpa using h

/-! ### 2. Linear Recurrence Sequences and Fibonacci Numbers -/

/-- Degree-`d` homogeneous linear recurrence sequence over `ZMod m` with coefficients `c` and
initial values `init : Fin d → ZMod m`, satisfying `u_{n + d} = ∑ i < d, c_i * u_{n + i}`. -/
def linearRecSeq {m d : ℕ} (c : Fin d → ZMod m) (init : Fin d → ZMod m) : ℕ → ZMod m
  | n =>
    if h : n < d then init ⟨n, h⟩
    else ∑ i : Fin d, c i * linearRecSeq c init (n - d + i.val)
termination_by n => n
decreasing_by
  have := i.isLt
  omega

/-- Definitional unfolding of `linearRecSeq`. -/
theorem linearRecSeq_def {m d : ℕ} (c : Fin d → ZMod m) (init : Fin d → ZMod m) (n : ℕ) :
    linearRecSeq c init n =
      if h : n < d then init ⟨n, h⟩
      else ∑ i : Fin d, c i * linearRecSeq c init (n - d + i.val) := by
  rw [linearRecSeq]

@[simp, grind =]
theorem linearRecSeq_of_lt {m d : ℕ} (c : Fin d → ZMod m) (init : Fin d → ZMod m)
    {n : ℕ} (hn : n < d) : linearRecSeq c init n = init ⟨n, hn⟩ := by
  rw [linearRecSeq_def]
  split_ifs
  rfl

@[simp, grind =]
theorem linearRecSeq_add {m d : ℕ} (c : Fin d → ZMod m) (init : Fin d → ZMod m) (n : ℕ) :
    linearRecSeq c init (n + d) = ∑ i : Fin d, c i * linearRecSeq c init (n + i.val) := by
  rw [linearRecSeq_def]
  split_ifs with h
  · omega
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    omega

/-- Companion matrix of a degree-`d` linear recurrence `u_{n + d} = ∑ i < d, c_i * u_{n + i}` over
`ZMod m`, shifting `(u_n, ..., u_{n+d-1})^T` to `(u_{n+1}, ..., u_{n+d})^T`. -/
def companionMatrix {m d : ℕ} (c : Fin d → ZMod m) : Matrix (Fin d) (Fin d) (ZMod m) :=
  fun i j ↦ if i.val + 1 < d then (if j.val = i.val + 1 then 1 else 0) else c j

/-- Definitional unfolding of `companionMatrix`. -/
theorem companionMatrix_def {m d : ℕ} (c : Fin d → ZMod m) :
    companionMatrix c =
      fun i j ↦ if i.val + 1 < d then (if j.val = i.val + 1 then 1 else 0) else c j := rfl

lemma companionMatrix_apply_lt {m d : ℕ} (c : Fin d → ZMod m) {i : Fin d}
    (hi : i.val + 1 < d) (j : Fin d) :
    companionMatrix c i j = if j.val = i.val + 1 then 1 else 0 := by
  simp [companionMatrix_def, hi]

lemma companionMatrix_apply_last {m d : ℕ} (c : Fin d → ZMod m) {i : Fin d}
    (hi : ¬ i.val + 1 < d) (j : Fin d) :
    companionMatrix c i j = c j := by
  simp [companionMatrix_def, hi]

/-- The determinant of the `d × d` companion matrix (`1 ≤ d`) equals `(-1) ^ (d - 1) * c 0`. -/
theorem det_companionMatrix {m d : ℕ} (hd : 1 ≤ d) (c : Fin d → ZMod m) :
    (companionMatrix c).det = (-1 : ZMod m) ^ (d - 1) * c ⟨0, hd⟩ := by
  cases d with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      rw [Matrix.det_fin_one]
      simp [companionMatrix_def]
    | succ n =>
      rw [Matrix.det_succ_column_zero]
      have hsingle : ∀ i ∈ (Finset.univ : Finset (Fin (n + 2))),
          i ≠ Fin.last (n + 1) →
            (-1 : ZMod m) ^ i.val * companionMatrix c i 0 *
              ((companionMatrix c).submatrix i.succAbove Fin.succ).det = 0 := by
        intro i _ hi
        have hilt : i.val + 1 < n + 2 := by
          have hval : i.val ≠ n + 1 := fun h ↦ hi (Fin.ext h)
          omega
        simp [companionMatrix_apply_lt c hilt]
      rw [Finset.sum_eq_single (Fin.last (n + 1)) hsingle (fun h ↦ (h (Finset.mem_univ _)).elim)]
      have hlast_entry : companionMatrix c (Fin.last (n + 1)) 0 = c ⟨0, hd⟩ := by
        rw [companionMatrix_apply_last c (by simp)]
        rfl
      have hminor :
          (companionMatrix c).submatrix (Fin.last (n + 1)).succAbove Fin.succ = 1 := by
        ext i' j'
        rw [Matrix.submatrix_apply, Fin.succAbove_last]
        have hilt : i'.castSucc.val + 1 < n + 2 := by
          have := i'.isLt
          simp only [Fin.val_castSucc]
          omega
        rw [companionMatrix_apply_lt c hilt]
        simp only [Fin.val_castSucc, Fin.val_succ, add_left_inj, Matrix.one_apply]
        by_cases hij : i' = j'
        · subst hij; simp
        · have hv : j'.val ≠ i'.val := fun h ↦ hij (Fin.ext h.symm)
          simp [hij, hv]
      rw [hlast_entry, hminor, Matrix.det_one, mul_one, Fin.val_last]
      simp

/-- When `IsUnit (c 0)`, the companion matrix is invertible in `Matrix (Fin d) (Fin d) (ZMod m)`. -/
theorem isUnit_det_companionMatrix {m d : ℕ} (hd : 1 ≤ d) (c : Fin d → ZMod m)
    (hc₀ : IsUnit (c ⟨0, hd⟩)) : IsUnit (companionMatrix c).det := by
  rw [det_companionMatrix hd c]
  exact (isUnit_neg_one.pow (d - 1)).mul hc₀

/-- Companion matrix viewed as an element of `GL (Fin d) (ZMod m)` when `IsUnit (c 0)`. -/
noncomputable def companionGL {m d : ℕ} (hd : 1 ≤ d) (c : Fin d → ZMod m)
    (hc₀ : IsUnit (c ⟨0, hd⟩)) : Matrix.GeneralLinearGroup (Fin d) (ZMod m) :=
  Matrix.GeneralLinearGroup.mk'' (companionMatrix c) (isUnit_det_companionMatrix hd c hc₀)

@[simp, grind =]
theorem companionGL_val {m d : ℕ} (hd : 1 ≤ d) (c : Fin d → ZMod m) (hc₀ : IsUnit (c ⟨0, hd⟩)) :
    (companionGL hd c hc₀).val = companionMatrix c := rfl

/-- Applying `companionMatrix c ^ N` to `init` shifts the recurrence window by `N` steps. -/
theorem companionMatrix_pow_mulVec_entry {m d : ℕ} (c : Fin d → ZMod m) (init : Fin d → ZMod m)
    (N : ℕ) (i : Fin d) :
    ((companionMatrix c ^ N) *ᵥ init) i = linearRecSeq c init (N + i.val) := by
  induction N generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec, zero_add, linearRecSeq_of_lt c init i.isLt]
  | succ N ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    change ∑ j : Fin d, companionMatrix c i j * ((companionMatrix c ^ N) *ᵥ init) j = _
    simp_rw [ih]
    by_cases hi : i.val + 1 < d
    · simp_rw [companionMatrix_apply_lt c hi]
      let j₀ : Fin d := ⟨i.val + 1, hi⟩
      rw [Finset.sum_eq_single j₀]
      · simp only [j₀, ↓reduceIte, one_mul]
        congr 1; omega
      · intro j _ hj
        have hv : j.val ≠ i.val + 1 := fun h ↦ hj (Fin.ext h)
        simp [hv]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp_rw [companionMatrix_apply_last c hi]
      have hid : i.val + 1 = d := by have := i.isLt; omega
      have hidx : (N + 1) + i.val = N + d := by omega
      rw [hidx, linearRecSeq_add]

/-- The `0`-th coordinate of `(companionMatrix c ^ N) *ᵥ init` equals the `N`-th term
`linearRecSeq c init N`. -/
theorem companionMatrix_pow_mulVec {m d : ℕ} (hd : 1 ≤ d) (c : Fin d → ZMod m)
    (init : Fin d → ZMod m) (N : ℕ) :
    ((companionMatrix c ^ N) *ᵥ init) ⟨0, hd⟩ = linearRecSeq c init N := by
  simpa using companionMatrix_pow_mulVec_entry c init N ⟨0, hd⟩

/-- Fast evaluation of the `N`-th term of a degree-`d` linear recurrence modulo `F.modulus` via
`fastMatExpSLP`. -/
theorem fastLinearRec_eval {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ)
    (ht : ∀ j, 1 ≤ t j ∧ t j ≤ F.exps j) {d : ℕ} (hd : 1 ≤ d)
    (c : Fin d → ZMod F.modulus) (hc₀ : IsUnit (c ⟨0, hd⟩))
    (init : Fin d → ZMod F.modulus) (N : ℕ) :
    (Matrix.evalMatSLP (companionMatrix c) (fastMatExpSLP F t d N) *ᵥ init) ⟨0, hd⟩ =
      linearRecSeq c init N := by
  have heval : Matrix.evalMatSLP (companionGL hd c hc₀).val (fastMatExpSLP F t d N) =
      (companionGL hd c hc₀).val ^ N :=
    evalMatSLP_fastMatExpSLP F t ht d (companionGL hd c hc₀) N
  rw [companionGL_val] at heval
  rw [heval, companionMatrix_pow_mulVec hd c init N]

/-- Multiplication step bound for evaluating the `N`-th term of a degree-`d` linear recurrence
modulo `F.modulus` via `fastMatExpSLP`. -/
theorem fastLinearRec_mulSteps_le {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ)
    (ht : ∀ j, 1 ≤ t j ∧ t j ≤ F.exps j) (d N : ℕ) :
    ((Matrix.mulSteps (fastMatExpSLP F t d N) : ℕ) : ℝ) ≤
      4 / Real.log 2 *
        (∑ j, ((t j - 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * Real.log (F.primes j : ℝ) +
          ∑ j, ∑ i : Fin d, Real.log ((F.primes j : ℝ) ^ d - (F.primes j : ℝ) ^ i.val)) +
        (F.truncLen t : ℝ) + 6 :=
  mulSteps_fastMatExpSLP_le F t ht d N

/-- Simplified multiplication step bound for evaluating the `N`-th term of a degree-`d` linear
recurrence modulo `F.modulus` via `fastMatExpSLP`. -/
theorem fastLinearRec_mulSteps_le_nice {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ)
    (ht : ∀ j, 1 ≤ t j ∧ t j ≤ F.exps j) (d N : ℕ) :
    ((Matrix.mulSteps (fastMatExpSLP F t d N) : ℕ) : ℝ) ≤
      4 / Real.log 2 * ((d : ℝ) ^ 2 * ∑ j, (t j : ℝ) * Real.log (F.primes j : ℝ)) +
        (F.truncLen t : ℝ) + 6 :=
  mulSteps_fastMatExpSLP_le_nice F t ht d N

/-- Fibonacci sequence modulo `m`, defined as a degree-`2` linear recurrence with coefficients
`(1, 1)` and initial values `(0, 1)`. -/
def fibModSeq (m : ℕ) : ℕ → ZMod m :=
  linearRecSeq (m := m) (d := 2) (fun _ ↦ 1) (fun | 0 => 0 | 1 => 1)

theorem fibModSeq_def (m : ℕ) :
    fibModSeq m = linearRecSeq (m := m) (d := 2) (fun _ ↦ 1) (fun | 0 => 0 | 1 => 1) := rfl

@[simp, grind =]
theorem fibModSeq_zero (m : ℕ) : fibModSeq m 0 = 0 := by
  rw [fibModSeq_def, linearRecSeq_of_lt _ _ (by omega)]

@[simp, grind =]
theorem fibModSeq_one (m : ℕ) : fibModSeq m 1 = 1 := by
  rw [fibModSeq_def, linearRecSeq_of_lt _ _ (by omega)]

@[simp, grind =]
theorem fibModSeq_add_two (m n : ℕ) :
    fibModSeq m (n + 2) = fibModSeq m n + fibModSeq m (n + 1) := by
  rw [fibModSeq_def, linearRecSeq_add, Fin.sum_univ_two]
  simp

/-- `fibModSeq m n` agrees with the residue `(Nat.fib n : ZMod m)` for every `n`. -/
theorem fibModSeq_eq_natCast_fib (m n : ℕ) : fibModSeq m n = (Nat.fib n : ZMod m) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      rw [fibModSeq_add_two, ih n (by omega), ih (n + 1) (by omega),
        Nat.fib_add_two, Nat.cast_add]

/-- Invertible `2 × 2` Fibonacci companion matrix in `GL (Fin 2) (ZMod m)` for every modulus `m`. -/
noncomputable def fibCompanionGL (m : ℕ) : Matrix.GeneralLinearGroup (Fin 2) (ZMod m) :=
  companionGL (by omega : 1 ≤ 2) (fun _ : Fin 2 ↦ (1 : ZMod m)) isUnit_one

@[simp, grind =]
theorem fibCompanionGL_val (m : ℕ) :
    (fibCompanionGL m).val = companionMatrix (fun _ : Fin 2 ↦ (1 : ZMod m)) := rfl

/-- Fast evaluation of the `N`-th Fibonacci number modulo `F.modulus` via `fastMatExpSLP`. -/
theorem fastFib_eval {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ)
    (ht : ∀ j, 1 ≤ t j ∧ t j ≤ F.exps j) (N : ℕ) :
    (Matrix.evalMatSLP (fibCompanionGL F.modulus).val (fastMatExpSLP F t 2 N) *ᵥ
      (fun | 0 => (0 : ZMod F.modulus) | 1 => 1)) 0 = (Nat.fib N : ZMod F.modulus) := by
  rw [fibCompanionGL_val]
  have h := fastLinearRec_eval F t ht (by omega : 1 ≤ 2) (fun _ : Fin 2 ↦ (1 : ZMod F.modulus))
    isUnit_one (fun | 0 => (0 : ZMod F.modulus) | 1 => 1) N
  exact h.trans (fibModSeq_eq_natCast_fib F.modulus N)

/-- Canonical `FactoredModulus 1` representing a prime power `p ^ k` (`p` prime, `1 ≤ k`). -/
def primePowModulus {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : Nat.FactoredModulus 1 where
  primes := fun _ ↦ p
  exps := fun _ ↦ k
  injective_primes := fun _ _ _ ↦ Subsingleton.elim _ _
  prime_primes := fun _ ↦ hp
  one_le_exps := fun _ ↦ hk

@[simp, grind =]
theorem modulus_primePowModulus {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (primePowModulus hp hk).modulus = p ^ k := by
  simp [primePowModulus, Nat.FactoredModulus.modulus_def]

@[simp, grind =]
theorem truncLen_primePowModulus_one {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (primePowModulus hp hk).truncLen (fun _ ↦ 1) = k + 1 := by
  simp [primePowModulus, Nat.FactoredModulus.truncLen_def, Nat.add_comm]

/-- Computing the `N`-th Fibonacci number modulo `p ^ k` with `t = 1` takes at most
`(16 / log 2) * log p + k + 7` matrix multiplications (`O(k + log p)` steps). -/
theorem fastFib_mulSteps_prime_pow_le {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (N : ℕ) :
    ((Matrix.mulSteps (fastMatExpSLP (primePowModulus hp hk) (fun _ ↦ 1) 2 N) : ℕ) : ℝ) ≤
      (16 / Real.log 2) * Real.log (p : ℝ) + (k : ℝ) + 7 := by
  have ht : ∀ j : Fin 1, 1 ≤ (1 : ℕ) ∧ 1 ≤ (primePowModulus hp hk).exps j :=
    fun _ ↦ ⟨le_rfl, hk⟩
  have h := mulSteps_fastMatExpSLP_le_nice (primePowModulus hp hk) (fun _ ↦ 1) ht 2 N
  rw [truncLen_primePowModulus_one] at h
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Nat.cast_one, one_mul, Nat.cast_add] at h
  change ((Matrix.mulSteps (fastMatExpSLP (primePowModulus hp hk) (fun _ ↦ 1) 2 N) : ℕ) :
      ℝ) ≤ 4 / Real.log 2 * ((2 : ℝ) ^ 2 * Real.log (p : ℝ)) + ((k : ℝ) + 1) + 6 at h
  ring_nf at h ⊢
  linarith

/-! ### 3. Finite Ring Extensions over `ZMod (p ^ k)` and Gaussian Integers -/

/-- If `π : R →+* F` maps a `ZMod (p ^ k)`-algebra `R` (`p` prime, `1 ≤ k`) to a finite field `F`
with `RingHom.ker π ≤ Ideal.span {(p : R)}`, then `(x ^ (|F| - 1) - 1) ^ k = 0` whenever
`π x ≠ 0`. -/
theorem alg_pow_card_sub_one_sub_one_pow_eq_zero {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {R F : Type*} [CommRing R] [Algebra (ZMod (p ^ k)) R] [Field F] [Fintype F]
    (π : R →+* F) (hker : RingHom.ker π ≤ Ideal.span {(p : R)})
    (x : R) (hx : π x ≠ 0) :
    (x ^ (Fintype.card F - 1) - 1) ^ k = 0 := by
  classical
  have _ := hp
  have _ := hk
  have hu : Units.mk0 (π x) hx ^ (Fintype.card F - 1) = 1 := by
    rw [← Fintype.card_units]
    exact pow_card_eq_one
  have hπ : π (x ^ (Fintype.card F - 1) - 1) = 0 := by
    rw [map_sub, map_pow, map_one, ← Units.val_mk0 hx, ← Units.val_pow_eq_pow_val, hu,
      Units.val_one, sub_self]
  have hmem : x ^ (Fintype.card F - 1) - 1 ∈ Ideal.span {(p : R)} := hker hπ
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hmem
  have hpk : ((p : R)) ^ k = 0 := by
    rw [← Nat.cast_pow, ← map_natCast (algebraMap (ZMod (p ^ k)) R) (p ^ k),
      ZMod.natCast_self, map_zero]
  rw [hz, mul_pow, hpk, zero_mul]

/-- If `π : R →+* F` maps a `ZMod (p ^ k)`-algebra `R` to a finite field `F` with
`RingHom.ker π ≤ Ideal.span {(p : R)}`, then every `x : R` satisfies either
`(x ^ (|F| - 1) - 1) ^ k = 0` (when `π x ≠ 0`) or `x ^ k = 0` (when `π x = 0`). -/
theorem alg_pow_card_sub_one_or_pow_eq_zero {p k : ℕ}
    {R F : Type*} [CommRing R] [Algebra (ZMod (p ^ k)) R] [Field F] [Fintype F]
    (π : R →+* F) (hker : RingHom.ker π ≤ Ideal.span {(p : R)}) (x : R) :
    (x ^ (Fintype.card F - 1) - 1) ^ k = 0 ∨ x ^ k = 0 := by
  classical
  have hpk : ((p : R)) ^ k = 0 := by
    rw [← Nat.cast_pow, ← map_natCast (algebraMap (ZMod (p ^ k)) R) (p ^ k),
      ZMod.natCast_self, map_zero]
  by_cases hx : π x = 0
  · right
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (hker hx)
    rw [hz, mul_pow, hpk, zero_mul]
  · left
    have hu : Units.mk0 (π x) hx ^ (Fintype.card F - 1) = 1 := by
      rw [← Fintype.card_units]
      exact pow_card_eq_one
    have hπ : π (x ^ (Fintype.card F - 1) - 1) = 0 := by
      rw [map_sub, map_pow, map_one, ← Units.val_mk0 hx, ← Units.val_pow_eq_pow_val, hu,
        Units.val_one, sub_self]
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (hker hπ)
    rw [hz, mul_pow, hpk, zero_mul]

/-- Fast exponentiation in a finite `ZMod (p ^ k)`-algebra `R` reducing to a finite field `F`:
`Algebra.algFastExpSLP p k (Fintype.card F) N` evaluates to `x ^ N` for every `x : R` (handling
both units modulo `p` via `(x ^ (|F| - 1) - 1) ^ k = 0` and non-units modulo `p` via
`x ^ k = 0`). -/
theorem evalAlgSLP_ringExt_fastExp {p k : ℕ} (hp : p.Prime)
    {R F : Type*} [CommRing R] [Algebra (ZMod (p ^ k)) R] [Field F] [Fintype F]
    (π : R →+* F) (hker : RingHom.ker π ≤ Ideal.span {(p : R)})
    (x : R) (N : ℕ) :
    Algebra.evalAlgSLP x (Algebra.algFastExpSLP p k (Fintype.card F) N) = x ^ N := by
  have _ := hp
  exact Algebra.evalAlgSLP_algFastExpSLP (Or.inr (Fintype.one_lt_card (α := F))) x
    (alg_pow_card_sub_one_or_pow_eq_zero π hker x)

/-- Instruction count bound for `Algebra.algFastExpSLP p k (Fintype.card F) N`: at most
`10 * k + (10 / log 2) * log |F| + 20` operations in `R` (`O(k + log |F|)` steps). -/
theorem algFastExpSLP_ringExt_length_le (p k : ℕ) {F : Type*} [Field F] [Fintype F] (N : ℕ) :
    ((Algebra.algFastExpSLP p k (Fintype.card F) N).length : ℝ) ≤
      10 * (k : ℝ) + (10 / Real.log 2) * Real.log (Fintype.card F : ℝ) + 20 := by
  have h1lt : 1 < Fintype.card F := Fintype.one_lt_card (α := F)
  have hlen : (Algebra.algFastExpSLP p k (Fintype.card F) N).length ≤
      10 * k + 10 * Nat.log2 (Fintype.card F) + 20 :=
    Algebra.algFastExpSLP_length_le p k (Fintype.card F) N (Or.inr h1lt)
  have hlen_real : ((Algebra.algFastExpSLP p k (Fintype.card F) N).length : ℝ) ≤
      10 * (k : ℝ) + 10 * ((Nat.log2 (Fintype.card F) : ℕ) : ℝ) + 20 := by
    exact_mod_cast hlen
  have hlog2 := nat_log2_cast_le_log_div_log_two (Nat.one_le_of_lt h1lt)
  have h10 : 10 * ((Nat.log2 (Fintype.card F) : ℕ) : ℝ) ≤
      (10 / Real.log 2) * Real.log (Fintype.card F : ℝ) := by
    calc 10 * ((Nat.log2 (Fintype.card F) : ℕ) : ℝ)
        ≤ 10 * (Real.log (Fintype.card F : ℝ) / Real.log 2) := by linarith
      _ = (10 / Real.log 2) * Real.log (Fintype.card F : ℝ) := by ring
  linarith

/-- Counterexample showing that decomposing modulo `|F|` rather than `|F| - 1` (`main.tex` line 610)
does not annihilate `(x ^ e - 1) ^ k`: for `p = 3`, `k = 2`, `R = ZMod 9`, `F = ZMod 3`, `x = 2`,
`(2 ^ |F| - 1) ^ 2 = (2 ^ 3 - 1) ^ 2 = 4 ≠ 0` in `ZMod 9`, whereas
`(2 ^ (|F| - 1) - 1) ^ 2 = 0`. -/
theorem ringExt_mod_cardF_counterexample :
    Nat.Prime 3 ∧ Fintype.card (ZMod 3) = 3 ∧
      ((2 : ZMod 9) ^ Fintype.card (ZMod 3) - 1) ^ 2 ≠ 0 ∧
      ((2 : ZMod 9) ^ (Fintype.card (ZMod 3) - 1) - 1) ^ 2 = 0 := by
  refine ⟨Nat.prime_three, ZMod.card 3, ?_, ?_⟩ <;> decide

/-- Gaussian integers modulo `m`: elements `a + b i` with `a, b ∈ ZMod m` and `i ^ 2 = -1`. -/
@[ext]
structure GaussianZMod (m : ℕ) : Type where
  /-- Real coordinate `a ∈ ZMod m`. -/
  re : ZMod m
  /-- Imaginary coordinate `b ∈ ZMod m`. -/
  im : ZMod m
  deriving DecidableEq

instance (m : ℕ) : Zero (GaussianZMod m) := ⟨⟨0, 0⟩⟩
instance (m : ℕ) : One (GaussianZMod m) := ⟨⟨1, 0⟩⟩
instance (m : ℕ) : Add (GaussianZMod m) := ⟨fun x y ↦ ⟨x.re + y.re, x.im + y.im⟩⟩
instance (m : ℕ) : Neg (GaussianZMod m) := ⟨fun x ↦ ⟨-x.re, -x.im⟩⟩
instance (m : ℕ) : Sub (GaussianZMod m) := ⟨fun x y ↦ ⟨x.re - y.re, x.im - y.im⟩⟩
instance (m : ℕ) : Mul (GaussianZMod m) :=
  ⟨fun x y ↦ ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance (m : ℕ) : SMul (ZMod m) (GaussianZMod m) := ⟨fun r x ↦ ⟨r * x.re, r * x.im⟩⟩

instance (m : ℕ) : NatCast (GaussianZMod m) := ⟨fun n ↦ ⟨n, 0⟩⟩
instance (m : ℕ) : IntCast (GaussianZMod m) := ⟨fun z ↦ ⟨z, 0⟩⟩

@[simp, grind =] lemma GaussianZMod.zero_re (m : ℕ) : (0 : GaussianZMod m).re = 0 := rfl
@[simp, grind =] lemma GaussianZMod.zero_im (m : ℕ) : (0 : GaussianZMod m).im = 0 := rfl
@[simp, grind =] lemma GaussianZMod.one_re (m : ℕ) : (1 : GaussianZMod m).re = 1 := rfl
@[simp, grind =] lemma GaussianZMod.one_im (m : ℕ) : (1 : GaussianZMod m).im = 0 := rfl
@[simp, grind =] lemma GaussianZMod.add_re {m : ℕ} (x y : GaussianZMod m) :
    (x + y).re = x.re + y.re := rfl
@[simp, grind =] lemma GaussianZMod.add_im {m : ℕ} (x y : GaussianZMod m) :
    (x + y).im = x.im + y.im := rfl
@[simp, grind =] lemma GaussianZMod.neg_re {m : ℕ} (x : GaussianZMod m) : (-x).re = -x.re := rfl
@[simp, grind =] lemma GaussianZMod.neg_im {m : ℕ} (x : GaussianZMod m) : (-x).im = -x.im := rfl
@[simp, grind =] lemma GaussianZMod.sub_re {m : ℕ} (x y : GaussianZMod m) :
    (x - y).re = x.re - y.re := rfl
@[simp, grind =] lemma GaussianZMod.sub_im {m : ℕ} (x y : GaussianZMod m) :
    (x - y).im = x.im - y.im := rfl
@[simp, grind =] lemma GaussianZMod.mul_re {m : ℕ} (x y : GaussianZMod m) :
    (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp, grind =] lemma GaussianZMod.mul_im {m : ℕ} (x y : GaussianZMod m) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp, grind =] lemma GaussianZMod.smul_re {m : ℕ} (r : ZMod m) (x : GaussianZMod m) :
    (r • x).re = r * x.re := rfl
@[simp, grind =] lemma GaussianZMod.smul_im {m : ℕ} (r : ZMod m) (x : GaussianZMod m) :
    (r • x).im = r * x.im := rfl
@[simp, grind =] lemma GaussianZMod.natCast_re (m n : ℕ) :
    ((n : GaussianZMod m).re) = (n : ZMod m) := rfl
@[simp, grind =] lemma GaussianZMod.natCast_im (m n : ℕ) :
    ((n : GaussianZMod m).im) = 0 := rfl
@[simp, grind =] lemma GaussianZMod.intCast_re (m : ℕ) (z : ℤ) :
    ((z : GaussianZMod m).re) = (z : ZMod m) := rfl
@[simp, grind =] lemma GaussianZMod.intCast_im (m : ℕ) (z : ℤ) :
    ((z : GaussianZMod m).im) = 0 := rfl

instance (m : ℕ) : CommRing (GaussianZMod m) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  add_comm a b := by ext <;> simp [add_comm]
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Nat.cast_add]
  mul_comm a b := by ext <;> simp <;> ring

instance (m : ℕ) : Algebra (ZMod m) (GaussianZMod m) where
  algebraMap :=
    { toFun := fun a ↦ ⟨a, 0⟩
      map_one' := rfl
      map_mul' := fun a b ↦ by ext <;> simp
      map_zero' := rfl
      map_add' := fun a b ↦ by ext <;> simp }
  commutes' r x := mul_comm _ _
  smul_def' r x := by ext <;> simp

instance (m : ℕ) [NeZero m] : Fintype (GaussianZMod m) :=
  Fintype.ofEquiv (ZMod m × ZMod m)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun x ↦ (x.re, x.im)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Cardinality of `GaussianZMod m` for `NeZero m`: `|GaussianZMod m| = m ^ 2`. -/
@[simp, grind =]
theorem card_gaussianZMod (m : ℕ) [NeZero m] : Fintype.card (GaussianZMod m) = m ^ 2 := by
  let e : ZMod m × ZMod m ≃ GaussianZMod m :=
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun x ↦ (x.re, x.im)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_congr e, Fintype.card_prod, ZMod.card, sq]

/-- Coordinatewise reduction modulo `p` from `GaussianZMod (p ^ k)` to `GaussianZMod p`. -/
def gaussianModPrimeHom {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    GaussianZMod (p ^ k) →+* GaussianZMod p :=
  let _ := hp
  let π₀ : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hk)) (ZMod p)
  { toFun := fun x ↦ ⟨π₀ x.re, π₀ x.im⟩
    map_one' := by ext <;> simp
    map_mul' := fun x y ↦ by ext <;> simp [map_sub, map_add, map_mul]
    map_zero' := by ext <;> simp
    map_add' := fun x y ↦ by ext <;> simp [map_add] }

/-- The kernel of `gaussianModPrimeHom hp hk` is contained in the principal ideal generated by
`p`. -/
theorem ker_gaussianModPrimeHom_le {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    RingHom.ker (gaussianModPrimeHom hp hk) ≤ Ideal.span {(p : GaussianZMod (p ^ k))} := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  intro x hx
  rw [RingHom.mem_ker, GaussianZMod.ext_iff] at hx
  dsimp [gaussianModPrimeHom] at hx
  have hdvd_coord : ∀ a : ZMod (p ^ k),
      ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hk)) (ZMod p) a = 0 →
        ∃ u : ZMod (p ^ k), a = (p : ZMod (p ^ k)) * u := fun a ha ↦ by
    have hcast : ((a.val : ℕ) : ZMod p) = 0 := by
      have h := ha
      conv_lhs at h => rw [← ZMod.natCast_zmod_val a]
      simpa using h
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff a.val p).mp hcast
    refine ⟨(q : ZMod (p ^ k)), ?_⟩
    conv_lhs => rw [← ZMod.natCast_zmod_val a, hq, Nat.cast_mul]
  obtain ⟨u, hu⟩ := hdvd_coord x.re hx.1
  obtain ⟨v, hv⟩ := hdvd_coord x.im hx.2
  rw [Ideal.mem_span_singleton]
  refine ⟨⟨u, v⟩, ?_⟩
  ext <;> simp [hu, hv]

lemma gaussianZMod_norm_ne_zero {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    {x : GaussianZMod p} (hx : x ≠ 0) : x.re ^ 2 + x.im ^ 2 ≠ 0 := by
  intro hnorm
  by_cases him : x.im = 0
  · have hre2 : x.re ^ 2 = 0 := by simpa [him] using hnorm
    have hre : x.re = 0 := sq_eq_zero_iff.mp hre2
    exact hx (GaussianZMod.ext hre him)
  · have hsq : (x.re / x.im) ^ 2 = -1 := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 him)]
      linear_combination hnorm
    have hnot_sq : ¬ IsSquare (-1 : ZMod p) :=
      ZMod.exists_sq_eq_neg_one_iff.not.mpr (not_not.mpr hp4)
    exact hnot_sq ⟨x.re / x.im, by rw [← sq, hsq]⟩

lemma gaussianZMod_isUnit_of_ne_zero {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    {x : GaussianZMod p} (hx : x ≠ 0) : IsUnit x := by
  have hn : x.re ^ 2 + x.im ^ 2 ≠ 0 := gaussianZMod_norm_ne_zero hp4 hx
  let invX : GaussianZMod p :=
    ⟨x.re * (x.re ^ 2 + x.im ^ 2)⁻¹, -x.im * (x.re ^ 2 + x.im ^ 2)⁻¹⟩
  have hmul : x * invX = 1 := by
    ext
    · simp only [invX, GaussianZMod.mul_re, GaussianZMod.one_re]
      calc x.re * (x.re * (x.re ^ 2 + x.im ^ 2)⁻¹) -
              x.im * (-x.im * (x.re ^ 2 + x.im ^ 2)⁻¹)
          = (x.re ^ 2 + x.im ^ 2) * (x.re ^ 2 + x.im ^ 2)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ (G₀ := ZMod p) hn
    · simp only [invX, GaussianZMod.mul_im, GaussianZMod.one_im]
      ring
  exact ⟨⟨x, invX, hmul, (mul_comm x invX).symm.trans hmul⟩, rfl⟩

/-- When `p` is prime with `p % 4 = 3`, `-1` is a quadratic nonresidue modulo `p`, so
`GaussianZMod p` is a field of order `p ^ 2`. -/
@[instance_reducible]
noncomputable def gaussianZModField {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    Field (GaussianZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial (GaussianZMod p) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg GaussianZMod.re h)⟩⟩
  refine Field.ofIsUnitOrEqZero fun x ↦ ?_
  by_cases hx : x = 0
  · exact Or.inr hx
  · exact Or.inl (gaussianZMod_isUnit_of_ne_zero hp4 hx)

/-- Fast modular exponentiation in `GaussianZMod (p ^ k)` for a prime `p ≡ 3 (mod 4)` and
every Gaussian integer `x : GaussianZMod (p ^ k)`. -/
theorem evalAlgSLP_gaussian_fastExp {p k : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (x : GaussianZMod (p ^ k)) (N : ℕ) :
    Algebra.evalAlgSLP x (Algebra.algFastExpSLP p k (p ^ 2) N) = x ^ N := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hzero : (x ^ 0 : GaussianZMod 1) = 0 := by
      ext <;> exact Subsingleton.elim _ _
    exact Algebra.evalAlgSLP_algFastExpSLP (Or.inl rfl) x (Or.inr hzero)
  · have : NeZero p := ⟨hp.ne_zero⟩
    let _ : Field (GaussianZMod p) := gaussianZModField hp hp4
    rw [← card_gaussianZMod p]
    exact evalAlgSLP_ringExt_fastExp hp (gaussianModPrimeHom hp hk)
      (ker_gaussianModPrimeHom_le hp hk) x N

/-- Step-count bound for `Algebra.algFastExpSLP p k (p ^ 2) N` on `GaussianZMod (p ^ k)`:
at most `10 * k + (20 / log 2) * log p + 20` ring operations (`O(k + log p)` steps). -/
theorem algFastExpSLP_gaussian_length_le {p : ℕ} (hp : p.Prime) (k N : ℕ) :
    ((Algebra.algFastExpSLP p k (p ^ 2) N).length : ℝ) ≤
      10 * (k : ℝ) + (20 / Real.log 2) * Real.log (p : ℝ) + 20 := by
  have hp2 : 2 ≤ p ^ 2 := by nlinarith [hp.two_le]
  have hlen : (Algebra.algFastExpSLP p k (p ^ 2) N).length ≤ 10 * k + 10 * Nat.log2 (p ^ 2) + 20 :=
    Algebra.algFastExpSLP_length_le p k (p ^ 2) N (Or.inr hp2)
  have hlen_real : ((Algebra.algFastExpSLP p k (p ^ 2) N).length : ℝ) ≤
      10 * (k : ℝ) + 10 * ((Nat.log2 (p ^ 2) : ℕ) : ℝ) + 20 := by exact_mod_cast hlen
  have hlog2 := nat_log2_cast_le_log_div_log_two (by omega : 1 ≤ p ^ 2)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [Nat.cast_pow, Real.log_pow] at hlog2
  have h10 : 10 * ((Nat.log2 (p ^ 2) : ℕ) : ℝ) ≤
      (20 / Real.log 2) * Real.log (p : ℝ) := by
    calc 10 * ((Nat.log2 (p ^ 2) : ℕ) : ℝ)
        ≤ 10 * ((2 : ℕ) * Real.log (p : ℝ) / Real.log 2) := by linarith
      _ = (20 / Real.log 2) * Real.log (p : ℝ) := by push_cast; ring
  linarith

/-- Standard `2 × 2` matrix representation of `GaussianZMod m`, sending
`a + b i ↦ [[a, -b], [b, a]]`. -/
def gaussianToMatrix (m : ℕ) : GaussianZMod m →+* Matrix (Fin 2) (Fin 2) (ZMod m) where
  toFun x := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then x.re else -x.im) else (if j = 0 then x.im else x.re)
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp; ring

/-- `gaussianToMatrix m` is an injective ring homomorphism. -/
theorem gaussianToMatrix_injective (m : ℕ) : Function.Injective (gaussianToMatrix m) := by
  intro x y hxy
  have h00 : gaussianToMatrix m x 0 0 = gaussianToMatrix m y 0 0 :=
    congr_fun (congr_fun hxy 0) 0
  have h10 : gaussianToMatrix m x 1 0 = gaussianToMatrix m y 1 0 :=
    congr_fun (congr_fun hxy 1) 0
  simp only [gaussianToMatrix, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.of_apply, ↓reduceIte, one_ne_zero] at h00 h10
  exact GaussianZMod.ext h00 h10

/-- The determinant of `gaussianToMatrix m x` is the norm `x.re ^ 2 + x.im ^ 2`. -/
theorem det_gaussianToMatrix (m : ℕ) (x : GaussianZMod m) :
    (gaussianToMatrix m x).det = x.re ^ 2 + x.im ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [gaussianToMatrix]
  ring

/-- Group homomorphism embedding `(GaussianZMod m)ˣ` into `GL (Fin 2) (ZMod m)`. -/
def gaussianUnitsToGL (m : ℕ) : (GaussianZMod m)ˣ →* Matrix.GeneralLinearGroup (Fin 2) (ZMod m) :=
  Units.map (gaussianToMatrix m).toMonoidHom

end Papers.arxiv_2401_10497

end
