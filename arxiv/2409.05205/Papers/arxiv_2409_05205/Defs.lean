module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Akherati, Xinmiao Zhang, "Efficient
   Homomorphically Encrypted Convolutional Neural Network Without Rotation", arXiv:2409.05205,
   https://arxiv.org/abs/2409.05205. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.SIS.Polynomial
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import Mathlib.Basic.Real.Sign
public import TauCeti.Geometry.Neuromanifold.Activation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Rotation-Free Homomorphically Encrypted CNNs

This module establishes the shared algebraic and domain definitions for the formalization of
Sajjad Akherati and Xinmiao Zhang, *Efficient Homomorphically Encrypted Convolutional Neural
Network Without Rotation* (`arXiv:2409.05205`, Sections II.A–II.B and III.B).

## Main definitions

* `Papers.arxiv_2409_05205.negacyclicMonomial`: canonical integer powers `X ^ e mod (X ^ N + 1)`
  in `Cslib.Negacyclic R N`.
* `Papers.arxiv_2409_05205.CkksPublicKey`, `Papers.arxiv_2409_05205.CkksCiphertext`,
  `Papers.arxiv_2409_05205.ckksKeyGen`, `Papers.arxiv_2409_05205.ckksEncrypt`,
  `Papers.arxiv_2409_05205.ckksDecryptInner`, `Papers.arxiv_2409_05205.ckksAdd`,
  `Papers.arxiv_2409_05205.ckksMulPlain`: algebraic CKKS encryption, decryption, addition, and
  ciphertext-plaintext multiplication over `Cslib.Negacyclic R N` (`main.tex:101-130`).
* `Papers.arxiv_2409_05205.sisoConv`, `Papers.arxiv_2409_05205.batchConv`: single-channel and
  multi-channel 2D CNN convolution (`eq:siso_conv_formula`, `eq:batch_conv_formula`,
  `main.tex:136-144`).
* `Papers.arxiv_2409_05205.fcEval`: fully-connected layer evaluation `W *ᵥ I + B`
  (`main.tex:149-150`).
* `Papers.arxiv_2409_05205.reluSignFormula`: ReLU written as `(x + sign(x) * x) / 2`
  (`main.tex:152`).

## Main results

* `Papers.arxiv_2409_05205.negacyclicMonomial_add`: integer-exponent multiplicativity in
  `Cslib.Negacyclic R N`.
* `Papers.arxiv_2409_05205.negacyclicEquiv_negacyclicMonomial_nat`: exact agreement with powers
  of `AdjoinRoot.root (X ^ N + 1)` under `Cslib.Crypto.negacyclicEquiv`.
* `Papers.arxiv_2409_05205.coeffs_mul_eq_sub_sum`: explicit negacyclic convolution formula
  (`eq:rho_k formula`, `main.tex:294`).
* `Papers.arxiv_2409_05205.ckksDecryptInner_encrypt`, `ckksDecryptInner_add`,
  `ckksDecryptInner_mulPlain`: exact algebraic decryption and homomorphism identities.
* `Papers.arxiv_2409_05205.reluSignFormula_eq_max` and `reluSignFormula_eq_reluActivation`:
  equivalence of the sign-based ReLU formula with `max 0 x` and
  `TauCeti.Neuromanifold.reluActivation`.
-/

public section

namespace Papers.arxiv_2409_05205

open Cslib Polynomial
open scoped Matrix

/-! ### Negacyclic Monomials `X ^ e mod (X ^ N + 1)` -/

section NegacyclicMonomial

variable {R : Type*}

/-- Parity sign `(-1) ^ q` in any ring, determined by the parity of `q : ℤ`. -/
def intParitySign [Ring R] (q : ℤ) : R :=
  if q % 2 = 0 then 1 else -1

@[simp] theorem intParitySign_zero [Ring R] : intParitySign (R := R) 0 = 1 := by
  simp [intParitySign]

@[simp] theorem intParitySign_one [Ring R] : intParitySign (R := R) 1 = -1 := by
  simp [intParitySign]

theorem intParitySign_add [Ring R] (a b : ℤ) :
    intParitySign (R := R) (a + b) = intParitySign a * intParitySign b := by
  simp only [intParitySign]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := Int.emod_two_eq_zero_or_one a
  have hb : b % 2 = 0 ∨ b % 2 = 1 := Int.emod_two_eq_zero_or_one b
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [Int.add_emod, ha, hb]

theorem intParitySign_add_one [Ring R] (a : ℤ) :
    intParitySign (R := R) (a + 1) = -intParitySign a := by
  rw [intParitySign_add, intParitySign_one, mul_neg_one]

/-- Canonical element `X ^ e mod (X ^ N + 1)` in `Cslib.Negacyclic R N` for any integer
exponent `e : ℤ`. When `N = 0`, `Negacyclic R 0` is the zero ring and this returns `0`. -/
def negacyclicMonomial [Ring R] (N : ℕ) (e : ℤ) : Negacyclic R N :=
  if N = 0 then
    0
  else
    let q : ℤ := e / (N : ℤ)
    let r : ℕ := (e % (N : ℤ)).toNat
    Negacyclic.ofCoeffs fun i : Fin N ↦ if (i : ℕ) = r then intParitySign q else 0

theorem coeffs_negacyclicMonomial [Ring R] {N : ℕ} (hN : N ≠ 0) (e : ℤ) (i : Fin N) :
    (negacyclicMonomial (R := R) N e).coeffs i =
      if (i : ℕ) = (e % (N : ℤ)).toNat then intParitySign (e / (N : ℤ)) else 0 := by
  simp [negacyclicMonomial, hN]

theorem coeffs_negacyclicMonomial_nat_of_lt [Ring R] {N e : ℕ} (he : e < N) (i : Fin N) :
    (negacyclicMonomial (R := R) N (e : ℤ)).coeffs i = if (i : ℕ) = e then 1 else 0 := by
  have hN : N ≠ 0 := by omega
  rw [coeffs_negacyclicMonomial hN]
  have hdiv : (e : ℤ) / (N : ℤ) = 0 :=
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg e) (by omega)
  have hmod : (e : ℤ) % (N : ℤ) = (e : ℤ) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg e) (by omega)
  simp [hdiv, hmod]

@[simp] theorem negacyclicMonomial_zero [Ring R] (N : ℕ) :
    negacyclicMonomial (R := R) N 0 = 1 := by
  ext i
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  simpa [Negacyclic.coeffs_one] using coeffs_negacyclicMonomial_nat_of_lt (R := R) hN i

theorem negacyclicMonomial_self [Ring R] {N : ℕ} (hN : N ≠ 0) :
    negacyclicMonomial (R := R) N (N : ℤ) = -1 := by
  ext i
  rw [coeffs_negacyclicMonomial hN, Negacyclic.coeffs_neg, Pi.neg_apply, Negacyclic.coeffs_one]
  have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN
  rw [Int.ediv_self hNz, Int.emod_self, Int.toNat_zero, intParitySign_one]
  split_ifs <;> simp

theorem negacyclicMonomial_add_nat [Ring R] {N : ℕ} (hN : N ≠ 0) (e : ℤ) :
    negacyclicMonomial (R := R) N (e + (N : ℤ)) = -negacyclicMonomial (R := R) N e := by
  ext i
  have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN
  rw [coeffs_negacyclicMonomial hN, Negacyclic.coeffs_neg, Pi.neg_apply,
    coeffs_negacyclicMonomial hN, Int.add_ediv_of_dvd_right (dvd_refl (N : ℤ)),
    Int.ediv_self hNz, Int.add_emod_right, intParitySign_add_one]
  split_ifs <;> simp

theorem negacyclicMonomial_eq_smul_emod [Ring R] {N : ℕ} (hN : N ≠ 0) (e : ℤ) :
    negacyclicMonomial (R := R) N e =
      intParitySign (R := R) (e / (N : ℤ)) •
        negacyclicMonomial (R := R) N ((e % (N : ℤ)).toNat : ℤ) := by
  have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hlt : (e % (N : ℤ)).toNat < N := by
    have h1 := Int.emod_lt_of_pos e hNpos
    have h2 := Int.emod_nonneg e (ne_of_gt hNpos)
    omega
  ext i
  rw [coeffs_negacyclicMonomial hN, Negacyclic.coeffs_smul, Pi.smul_apply,
    coeffs_negacyclicMonomial_nat_of_lt hlt, smul_eq_mul]
  split_ifs <;> simp

/-- Multiplying a negacyclic polynomial on the right by `X ^ d` (`d < N`) selects column `d`
of `rotMatrix`. -/
theorem coeffs_mul_negacyclicMonomial_nat [Ring R] {N d : ℕ} (hd : d < N)
    (a : Negacyclic R N) (i : Fin N) :
    (a * negacyclicMonomial (R := R) N (d : ℤ)).coeffs i =
      rotMatrix a.coeffs i ⟨d, hd⟩ := by
  rw [Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (⟨d, hd⟩ : Fin N)]
  · simp [coeffs_negacyclicMonomial_nat_of_lt hd]
  · intro j _ hj
    have hjval : (j : ℕ) ≠ d := fun h ↦ hj (Fin.ext h)
    simp [coeffs_negacyclicMonomial_nat_of_lt hd, hjval]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Shifting by `X ^ d` (`d < N`) maps coefficient `t` to slot `t + d` without sign flip
whenever `t + d < N`. -/
theorem coeffs_negacyclicMonomial_mul_of_add_lt [CommRing R] {N t d : ℕ} (h : t + d < N)
    (a : Negacyclic R N) :
    (negacyclicMonomial (R := R) N (d : ℤ) * a).coeffs ⟨t + d, h⟩ =
      a.coeffs ⟨t, by omega⟩ := by
  rw [mul_comm, coeffs_mul_negacyclicMonomial_nat (by omega)]
  simp only [rotMatrix, Matrix.of_apply]
  have hle : d ≤ t + d := by omega
  rw [dite_eq_left hle]
  congr 1
  ext
  simp

private theorem negacyclicMonomial_nat_add_nat [CommRing R] {N a b : ℕ} (ha : a < N) (hb : b < N) :
    negacyclicMonomial (R := R) N ((a : ℤ) + (b : ℤ)) =
      negacyclicMonomial (R := R) N (a : ℤ) * negacyclicMonomial (R := R) N (b : ℤ) := by
  have hN : N ≠ 0 := by omega
  have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN
  ext i
  rw [coeffs_mul_negacyclicMonomial_nat hb, coeffs_negacyclicMonomial hN]
  simp only [rotMatrix, Matrix.of_apply]
  by_cases hab : a + b < N
  · have hdiv : ((a : ℤ) + (b : ℤ)) / (N : ℤ) = 0 :=
      Int.ediv_eq_zero_of_lt (by omega) (by omega)
    have hmod : ((a : ℤ) + (b : ℤ)) % (N : ℤ) = ((a + b : ℕ) : ℤ) := by
      rw [← Nat.cast_add]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hdiv, hmod, Int.toNat_natCast, intParitySign_zero]
    split_ifs with h1 h2 h3
    · rw [coeffs_negacyclicMonomial_nat_of_lt ha]
      have : i.val - b = a := by omega
      simp [this]
    · omega
    · rw [coeffs_negacyclicMonomial_nat_of_lt ha]
      have : i.val - b ≠ a := by omega
      simp [this]
    · rw [coeffs_negacyclicMonomial_nat_of_lt ha]
      have : N + i.val - b ≠ a := by omega
      simp [this]
  · have hdiv : ((a : ℤ) + (b : ℤ)) / (N : ℤ) = 1 := by
      have h1 : (a : ℤ) + (b : ℤ) = ((a + b - N : ℕ) : ℤ) + (N : ℤ) := by omega
      rw [h1, Int.add_ediv_of_dvd_right (dvd_refl (N : ℤ)), Int.ediv_self hNz]
      have h2 : ((a + b - N : ℕ) : ℤ) / (N : ℤ) = 0 :=
        Int.ediv_eq_zero_of_lt (by omega) (by omega)
      omega
    have hmod : ((a : ℤ) + (b : ℤ)) % (N : ℤ) = ((a + b - N : ℕ) : ℤ) := by
      have h1 : (a : ℤ) + (b : ℤ) = ((a + b - N : ℕ) : ℤ) + (N : ℤ) := by omega
      rw [h1, Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hdiv, hmod, Int.toNat_natCast, intParitySign_one]
    split_ifs with h1 h2 h3
    · omega
    · rw [coeffs_negacyclicMonomial_nat_of_lt ha]
      have : N + i.val - b = a := by omega
      simp [this]
    · rw [coeffs_negacyclicMonomial_nat_of_lt ha]
      have : i.val - b ≠ a := by omega
      simp [this]
    · rw [coeffs_negacyclicMonomial_nat_of_lt ha]
      have : N + i.val - b ≠ a := by omega
      simp [this]

/-- Multiplicativity of integer-exponent monomials in `Cslib.Negacyclic R N`:
`X ^ (a + b) = X ^ a * X ^ b` in `R[X] / (X ^ N + 1)`. -/
theorem negacyclicMonomial_add [CommRing R] {N : ℕ} (hN : N ≠ 0) (a b : ℤ) :
    negacyclicMonomial (R := R) N (a + b) =
      negacyclicMonomial (R := R) N a * negacyclicMonomial (R := R) N b := by
  have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hNz : (N : ℤ) ≠ 0 := ne_of_gt hNpos
  set qa := a / (N : ℤ)
  set qb := b / (N : ℤ)
  set ra := (a % (N : ℤ)).toNat
  set rb := (b % (N : ℤ)).toNat
  have hra_lt : ra < N := by
    have h1 := Int.emod_lt_of_pos a hNpos
    have h2 := Int.emod_nonneg a hNz
    omega
  have hrb_lt : rb < N := by
    have h1 := Int.emod_lt_of_pos b hNpos
    have h2 := Int.emod_nonneg b hNz
    omega
  have ha_eq : a = (N : ℤ) * qa + (ra : ℤ) := by
    have h2 := Int.emod_nonneg a hNz
    have h := Int.ediv_mul_add_emod a (N : ℤ)
    have h3 : ((a % (N : ℤ)).toNat : ℤ) = a % (N : ℤ) := Int.toNat_of_nonneg h2
    change a = (N : ℤ) * (a / (N : ℤ)) + ((a % (N : ℤ)).toNat : ℤ)
    linarith
  have hb_eq : b = (N : ℤ) * qb + (rb : ℤ) := by
    have h2 := Int.emod_nonneg b hNz
    have h := Int.ediv_mul_add_emod b (N : ℤ)
    have h3 : ((b % (N : ℤ)).toNat : ℤ) = b % (N : ℤ) := Int.toNat_of_nonneg h2
    change b = (N : ℤ) * (b / (N : ℤ)) + ((b % (N : ℤ)).toNat : ℤ)
    linarith
  rw [negacyclicMonomial_eq_smul_emod hN a, negacyclicMonomial_eq_smul_emod hN b,
    smul_mul_smul_comm, ← negacyclicMonomial_nat_add_nat hra_lt hrb_lt, ← intParitySign_add]
  have hab : a + b = (N : ℤ) * (qa + qb) + ((ra : ℤ) + (rb : ℤ)) := by
    rw [ha_eq, hb_eq]; ring
  have hdiv_ab : (a + b) / (N : ℤ) = (qa + qb) + ((ra : ℤ) + (rb : ℤ)) / (N : ℤ) := by
    rw [hab, mul_comm (N : ℤ) (qa + qb), Int.mul_add_ediv_right _ _ hNz]
  have hmod_ab : (a + b) % (N : ℤ) = ((ra : ℤ) + (rb : ℤ)) % (N : ℤ) := by
    rw [hab, mul_comm (N : ℤ) (qa + qb), Int.mul_add_emod_self_right]
  rw [negacyclicMonomial_eq_smul_emod hN (a + b),
    negacyclicMonomial_eq_smul_emod hN ((ra : ℤ) + (rb : ℤ)),
    hdiv_ab, hmod_ab, intParitySign_add, mul_smul]

/-- Natural-number powers of `X` in `Cslib.Negacyclic R N`. -/
theorem negacyclicMonomial_natCast_eq_pow [CommRing R] {N : ℕ} (hN : N ≠ 0) (e : ℕ) :
    negacyclicMonomial (R := R) N (e : ℤ) = (negacyclicMonomial (R := R) N 1) ^ e := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, negacyclicMonomial_add hN, ih, pow_succ]

/-- `negacyclicMonomial N e` matches `AdjoinRoot.root (X ^ N + 1) ^ e` under
`Cslib.Crypto.negacyclicEquiv`. -/
theorem negacyclicEquiv_negacyclicMonomial_nat [CommRing R] [Nontrivial R] {N : ℕ}
    (hN : N ≠ 0) (e : ℕ) :
    Cslib.Crypto.negacyclicEquiv (R := R) hN (negacyclicMonomial N (e : ℤ)) =
      AdjoinRoot.root ((X : R[X]) ^ N + 1) ^ e := by
  rw [negacyclicMonomial_natCast_eq_pow hN, map_pow]
  congr 1
  by_cases h1 : N = 1
  · subst h1
    have hmono : negacyclicMonomial (R := R) 1 1 = -1 := by
      simpa using negacyclicMonomial_self (R := R) (N := 1) one_ne_zero
    rw [hmono, map_neg, map_one]
    have hroot : AdjoinRoot.root ((X : R[X]) ^ 1 + 1) + 1 = 0 := by
      have h := AdjoinRoot.eval₂_root ((X : R[X]) ^ 1 + 1)
      simpa only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one, pow_one] using h
    exact (eq_neg_of_add_eq_zero_left hroot).symm
  · have hlt : 1 < N := by omega
    rw [Cslib.Crypto.negacyclicEquiv_apply]
    rw [Finset.sum_eq_single (⟨1, hlt⟩ : Fin N)]
    · have hcoeff : (negacyclicMonomial (R := R) N 1).coeffs ⟨1, hlt⟩ = 1 := by
        simpa using coeffs_negacyclicMonomial_nat_of_lt (R := R) hlt ⟨1, hlt⟩
      rw [hcoeff, map_one, one_mul, pow_one]
    · intro j _ hj
      have hjval : (j : ℕ) ≠ 1 := fun h ↦ hj (Fin.ext h)
      have hcoeff : (negacyclicMonomial (R := R) N 1).coeffs j = 0 := by
        have hc := coeffs_negacyclicMonomial_nat_of_lt (R := R) hlt j
        simpa [hjval] using hc
      rw [hcoeff, map_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- **No-wraparound coefficient extraction lemma**: when an integer exponent `e` lies strictly
within `(-N, N)` of target degree `k < N`, the `k`-th coefficient of `X ^ e mod (X ^ N + 1)` is
`1` iff `e = k`, and `0` otherwise. -/
theorem coeffs_negacyclicMonomial_of_bounds [Ring R] {N k : ℕ} (hk : k < N) {e : ℤ}
    (hlo : (k : ℤ) - (N : ℤ) < e) (hhi : e < (k : ℤ) + (N : ℤ)) :
    (negacyclicMonomial (R := R) N e).coeffs ⟨k, hk⟩ = if e = (k : ℤ) then 1 else 0 := by
  have hN : N ≠ 0 := by omega
  have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  rw [coeffs_negacyclicMonomial hN]
  by_cases he : e = (k : ℤ)
  · subst he
    have hdiv : (k : ℤ) / (N : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    have hmod : (k : ℤ) % (N : ℤ) = (k : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    simp [hdiv, hmod]
  · simp only [he, ↓reduceIte]
    have hne : k ≠ (e % (N : ℤ)).toNat := by
      intro heq
      have hmod_nonneg : 0 ≤ e % (N : ℤ) := Int.emod_nonneg e (ne_of_gt hNpos)
      have hmod_eq : e % (N : ℤ) = (k : ℤ) := by omega
      have hdiv_eq := Int.ediv_mul_add_emod e (N : ℤ)
      rw [hmod_eq] at hdiv_eq
      set q := e / (N : ℤ)
      have hq0 : q = 0 := by
        by_contra hq
        rcases lt_or_gt_of_ne hq with hql | hqg
        · have : q * (N : ℤ) ≤ -(N : ℤ) := by nlinarith
          linarith
        · have : q * (N : ℤ) ≥ (N : ℤ) := by nlinarith
          linarith
      rw [hq0, zero_mul, zero_add] at hdiv_eq
      exact he hdiv_eq.symm
    simp [hne]

/-- Explicit split-sum formula for negacyclic polynomial multiplication (`eq:rho_k formula`,
`main.tex:294`):
`(a * b).coeffs k = ∑ l ∈ Icc 0 k, a_l * b_{k - l} - ∑ l ∈ Ioo k N, a_l * b_{N - l + k}`. -/
theorem coeffs_mul_eq_sub_sum [CommRing R] {N : ℕ} (a b : Negacyclic R N) (k : Fin N) :
    (a * b).coeffs k =
      (∑ l ∈ (Finset.Icc 0 k.val).attach,
          a.coeffs ⟨l.1, by have := (Finset.mem_Icc.mp l.2).2; omega⟩ *
            b.coeffs ⟨k.val - l.1, by omega⟩) -
      (∑ l ∈ (Finset.Ioo k.val N).attach,
          a.coeffs ⟨l.1, (Finset.mem_Ioo.mp l.2).2⟩ *
            b.coeffs ⟨N - l.1 + k.val, by have := (Finset.mem_Ioo.mp l.2).1; omega⟩) := by
  rw [mul_comm, Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun l : Fin N ↦ l.val ≤ k.val)
    (f := fun l : Fin N ↦ rotMatrix b.coeffs k l * a.coeffs l)).symm
  rw [hsplit, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_bij (fun l hl ↦ ⟨l.val, Finset.mem_Icc.mpr ⟨Nat.zero_le _,
        (Finset.mem_filter.mp hl).2⟩⟩) (fun _ _ ↦ Finset.mem_attach _ _) ?_ ?_ ?_
    · intro l₁ _ l₂ _ h
      exact Fin.ext (congrArg Subtype.val h)
    · intro l _
      have hle : l.1 ≤ k.val := (Finset.mem_Icc.mp l.2).2
      exact ⟨⟨l.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, by ext; rfl⟩
    · intro l hl
      have hle : l.val ≤ k.val := (Finset.mem_filter.mp hl).2
      simp only [rotMatrix, Matrix.of_apply, dite_eq_left hle, mul_comm]
  · refine Finset.sum_bij (fun l hl ↦ ⟨l.val, Finset.mem_Ioo.mpr ⟨by
        have := (Finset.mem_filter.mp hl).2; omega, l.isLt⟩⟩)
        (fun _ _ ↦ Finset.mem_attach _ _) ?_ ?_ ?_
    · intro l₁ _ l₂ _ h
      exact Fin.ext (congrArg Subtype.val h)
    · intro l _
      have hmem := Finset.mem_Ioo.mp l.2
      exact ⟨⟨l.1, hmem.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, show ¬ l.1 ≤ k.val by omega⟩, by ext; rfl⟩
    · intro l hl
      have hnotle : ¬ l.val ≤ k.val := (Finset.mem_filter.mp hl).2
      simp only [rotMatrix, Matrix.of_apply, dite_eq_right hnotle, neg_mul]
      congr 1
      rw [mul_comm]
      congr 2
      ext
      dsimp
      omega

end NegacyclicMonomial

/-! ### Algebraic CKKS Homomorphic Encryption Primitives (Section II.A) -/

section Ckks

variable {R : Type*} {N : ℕ}

/-- A CKKS public key `pk = (b(X), a(X)) ∈ R_Q^2` (`main.tex:107`). -/
@[ext]
structure CkksPublicKey (R : Type*) (N : ℕ) where
  /-- The LWE mask polynomial `b(X) = -a(X) * s(X) + e(X)`. -/
  b : Negacyclic R N
  /-- The random public polynomial `a(X)`. -/
  a : Negacyclic R N

/-- A CKKS ciphertext `[m] = (c_0(X), c_1(X)) ∈ R_Q^2` (`main.tex:109`). -/
@[ext]
structure CkksCiphertext (R : Type*) (N : ℕ) where
  /-- First ciphertext component `c_0(X)`. -/
  c0 : Negacyclic R N
  /-- Second ciphertext component `c_1(X)`. -/
  c1 : Negacyclic R N

/-- CKKS public-key generation: `pk = (-a * s + e, a)` (`main.tex:107`). -/
def ckksKeyGen [CommRing R] (s a e : Negacyclic R N) : CkksPublicKey R N :=
  ⟨-a * s + e, a⟩

@[simp] theorem ckksKeyGen_b [CommRing R] (s a e : Negacyclic R N) :
    (ckksKeyGen s a e).b = -a * s + e := by
  simp [ckksKeyGen]

@[simp] theorem ckksKeyGen_a [CommRing R] (s a e : Negacyclic R N) :
    (ckksKeyGen s a e).a = a := by
  simp [ckksKeyGen]

/-- First component of CKKS encryption: `c_0(X) = v(X) * b(X) + m(X) + e_0(X)`
(`eq:encryption`, `main.tex:114`). -/
def ckksEncryptC0 [CommRing R] (pk : CkksPublicKey R N)
    (v e0 m : Negacyclic R N) : Negacyclic R N :=
  v * pk.b + (m + e0)

/-- Second component of CKKS encryption: `c_1(X) = v(X) * a(X) + e_1(X)`
(`eq:encryption`, `main.tex:114`). -/
def ckksEncryptC1 [CommRing R] (pk : CkksPublicKey R N)
    (v e1 : Negacyclic R N) : Negacyclic R N :=
  v * pk.a + e1

/-- Full CKKS encryption `[m] = (c_0(X), c_1(X))` (`eq:encryption`, `main.tex:114`). -/
def ckksEncrypt [CommRing R] (pk : CkksPublicKey R N)
    (v e0 e1 m : Negacyclic R N) : CkksCiphertext R N :=
  ⟨ckksEncryptC0 pk v e0 m, ckksEncryptC1 pk v e1⟩

@[simp] theorem ckksEncrypt_c0 [CommRing R] (pk : CkksPublicKey R N)
    (v e0 e1 m : Negacyclic R N) :
    (ckksEncrypt pk v e0 e1 m).c0 = ckksEncryptC0 pk v e0 m := by
  simp [ckksEncrypt]

@[simp] theorem ckksEncrypt_c1 [CommRing R] (pk : CkksPublicKey R N)
    (v e0 e1 m : Negacyclic R N) :
    (ckksEncrypt pk v e0 e1 m).c1 = ckksEncryptC1 pk v e1 := by
  simp [ckksEncrypt]

/-- Inner polynomial expression of CKKS decryption: `c_0(X) + c_1(X) * s(X)`
(`eq:decryption`, `main.tex:120`). -/
def ckksDecryptInner [CommRing R] (s : Negacyclic R N) (ct : CkksCiphertext R N) :
    Negacyclic R N :=
  ct.c0 + ct.c1 * s

/-- CKKS ciphertext addition (`main.tex:122`). -/
def ckksAdd [CommRing R] (ct1 ct2 : CkksCiphertext R N) : CkksCiphertext R N :=
  ⟨ct1.c0 + ct2.c0, ct1.c1 + ct2.c1⟩

/-- CKKS ciphertext-plaintext multiplication (`main.tex:123`). -/
def ckksMulPlain [CommRing R] (ct : CkksCiphertext R N) (p : Negacyclic R N) :
    CkksCiphertext R N :=
  ⟨ct.c0 * p, ct.c1 * p⟩

/-- Exact CKKS decryption identity: decrypting an encrypted plaintext `m` yields
`m + (v * e + e_0 + e_1 * s)` with exact cancellation of `v * a * s`. -/
theorem ckksDecryptInner_encrypt [CommRing R] (s a e v e0 e1 m : Negacyclic R N) :
    ckksDecryptInner s (ckksEncrypt (ckksKeyGen s a e) v e0 e1 m) =
      m + (v * e + e0 + e1 * s) := by
  simp only [ckksDecryptInner, ckksEncrypt, ckksEncryptC0, ckksEncryptC1, ckksKeyGen]
  ring

/-- Exact additivity of CKKS inner decryption under ciphertext addition (`main.tex:122`). -/
theorem ckksDecryptInner_add [CommRing R] (s : Negacyclic R N)
    (ct1 ct2 : CkksCiphertext R N) :
    ckksDecryptInner s (ckksAdd ct1 ct2) =
      ckksDecryptInner s ct1 + ckksDecryptInner s ct2 := by
  simp only [ckksDecryptInner, ckksAdd]
  ring

/-- Exact multiplicativity of CKKS inner decryption under ciphertext-plaintext multiplication
(`main.tex:123`). -/
theorem ckksDecryptInner_mulPlain [CommRing R] (s : Negacyclic R N)
    (ct : CkksCiphertext R N) (p : Negacyclic R N) :
    ckksDecryptInner s (ckksMulPlain ct p) = ckksDecryptInner s ct * p := by
  simp only [ckksDecryptInner, ckksMulPlain]
  ring

/-- Core split server-client decryption identity shared by Algorithms 1 and 2 (`main.tex:209-242`,
`main.tex:309-332`): combining the server-side `c_0 * p` with the client-side
`v * s * (p * a + e_Δ)` cancels `v * a * s * p` identically and yields
`m * p + (v * e * p + e_0 * p + v * s * e_Δ)`. -/
theorem ckksSplitDecrypt_eq [CommRing R] (s a e v e0 m p eDelta : Negacyclic R N) :
    ckksEncryptC0 (ckksKeyGen s a e) v e0 m * p + v * s * (p * a + eDelta) =
      m * p + (v * e * p + e0 * p + v * s * eDelta) := by
  simp only [ckksEncryptC0, ckksKeyGen]
  ring

/-- Subtracting an additive mask from the `c_0`-encryption of a masked plaintext recovers the
exact `c_0`-encryption of the unmasked plaintext (`main.tex:360`). -/
theorem ckksEncryptC0_add_sub [CommRing R] (pk : CkksPublicKey R N)
    (v e0 m mask : Negacyclic R N) :
    ckksEncryptC0 pk v e0 (m + mask) - mask = ckksEncryptC0 pk v e0 m := by
  simp only [ckksEncryptC0]
  ring

/-- Explicit expansion of `c_1 * p` (`eq:cfx`, `main.tex:247`). -/
theorem ckksEncryptC1_mul_plain [CommRing R] (pk : CkksPublicKey R N)
    (v e1 p : Negacyclic R N) :
    ckksEncryptC1 pk v e1 * p = p * v * pk.a + p * e1 := by
  simp only [ckksEncryptC1]
  ring

end Ckks

/-! ### CNN Linear Layers and ReLU Activation (Section II.B) -/

section Cnn

variable {R : Type*}

/-- Valid single-input single-output 2D CNN convolution (`eq:siso_conv_formula`,
`main.tex:136-138`):
`Conv(I, F)_{k, l} = ∑_{0 ≤ k' < f_w} ∑_{0 ≤ l' < f_h} F_{k', l'} * I_{k + k', l + l'}`. -/
def sisoConv [Semiring R] {wi hi fw fh : ℕ}
    (I : Fin wi → Fin hi → R) (F : Fin fw → Fin fh → R)
    (k : Fin (wi - fw + 1)) (l : Fin (hi - fh + 1))
    (hfw : fw ≤ wi) (hfh : fh ≤ hi) : R :=
  ∑ k' : Fin fw, ∑ l' : Fin fh,
    F k' l' * I ⟨k.val + k'.val, by omega⟩ ⟨l.val + l'.val, by omega⟩

/-- Expansion of `sisoConv` as an explicit double sum over filter coordinates. -/
theorem sisoConv_eq_sum [Semiring R] {wi hi fw fh : ℕ}
    (I : Fin wi → Fin hi → R) (F : Fin fw → Fin fh → R)
    (k : Fin (wi - fw + 1)) (l : Fin (hi - fh + 1))
    (hfw : fw ≤ wi) (hfh : fh ≤ hi) :
    sisoConv I F k l hfw hfh =
      ∑ k' : Fin fw, ∑ l' : Fin fh,
        F k' l' * I ⟨k.val + k'.val, by omega⟩ ⟨l.val + l'.val, by omega⟩ := by
  simp [sisoConv]

/-- Multi-channel batch CNN convolution (`eq:batch_conv_formula`, `main.tex:140-144`):
`Conv(I^(·), F^(·, n))_{k, l} = ∑_{0 ≤ m < c_i} Conv(I^(m), F^(m, n))_{k, l}`. -/
def batchConv [Semiring R] {ci wi hi fw fh : ℕ}
    (I : Fin ci → Fin wi → Fin hi → R) (F : Fin ci → Fin fw → Fin fh → R)
    (k : Fin (wi - fw + 1)) (l : Fin (hi - fh + 1))
    (hfw : fw ≤ wi) (hfh : fh ≤ hi) : R :=
  ∑ m : Fin ci, sisoConv (I m) (F m) k l hfw hfh

/-- Expansion of `batchConv` as a sum over input channels of single-channel convolutions. -/
theorem batchConv_eq_sum_sisoConv [Semiring R] {ci wi hi fw fh : ℕ}
    (I : Fin ci → Fin wi → Fin hi → R) (F : Fin ci → Fin fw → Fin fh → R)
    (k : Fin (wi - fw + 1)) (l : Fin (hi - fh + 1))
    (hfw : fw ≤ wi) (hfh : fh ≤ hi) :
    batchConv I F k l hfw hfh = ∑ m : Fin ci, sisoConv (I m) (F m) k l hfw hfh := by
  simp [batchConv]

/-- Fully-connected (FC) layer evaluation `R = W *ᵥ I + B` (`main.tex:149-150`). -/
def fcEval [CommSemiring R] {ni no : ℕ}
    (W : Matrix (Fin no) (Fin ni) R) (I : Fin ni → R) (B : Fin no → R) : Fin no → R :=
  W *ᵥ I + B

theorem fcEval_apply [CommSemiring R] {ni no : ℕ}
    (W : Matrix (Fin no) (Fin ni) R) (I : Fin ni → R) (B : Fin no → R) (k : Fin no) :
    fcEval W I B k = (∑ l : Fin ni, W k l * I l) + B k := by
  simp [fcEval, Matrix.mulVec, dotProduct]

/-- Sign-based ReLU formula `Y = (x + sign(x) * x) / 2` (`main.tex:152`). -/
noncomputable def reluSignFormula (x : ℝ) : ℝ :=
  (x + Real.sign x * x) / 2

/-- The paper's sign formula `(x + sign(x) * x) / 2` equals `max 0 x` for every real `x`. -/
theorem reluSignFormula_eq_max (x : ℝ) : reluSignFormula x = max 0 x := by
  unfold reluSignFormula
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, max_eq_left (le_of_lt hx)]
    ring
  · simp
  · rw [Real.sign_of_pos hx, max_eq_right (le_of_lt hx)]
    ring

/-- Coordinatewise `reluSignFormula` coincides with `TauCeti.Neuromanifold.reluActivation`. -/
theorem reluSignFormula_eq_reluActivation {ι : Type*} (x : ι → ℝ) (i : ι) :
    reluSignFormula (x i) = TauCeti.Neuromanifold.reluActivation PUnit.unit x i := by
  rw [reluSignFormula_eq_max, TauCeti.Neuromanifold.reluActivation_apply]

end Cnn

end Papers.arxiv_2409_05205
