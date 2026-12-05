module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Yu-Ao Chen, Zhiping Liu, Zhan
   Yu, Zanqiu Shen, Xin Wang, "Amortized Stabilizer Rényi Entropy of Quantum Dynamics",
   arXiv:2409.06659, https://arxiv.org/abs/2409.06659. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Fourier
public import Papers.arxiv_2409_06659.TCountBounds

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Fourier Transform `T`-Count Lower Bound (`main.tex:636`)

Formalizes the `n`-qubit Quantum Fourier Transform gate `qftGate n` directly by reindexing
upstream `Cslib.Quantum.qft (2 ^ n)` (`CslibFrontier.Foundations.Quantum.Fourier`), computes
the exact Choi-state 2nd Pauli moment `R_2(|Φ_{QFT_3}⟩) = 29 / 128` via a kernel-verified
Walsh–Hadamard transform over `ℤ[e^{iπ/4}]`, and applies Corollary `cor:M2U_Tlowerbound`
to prove the concrete lower bound `t(QFT_3) ≥ 6` (`main.tex:636`).

## Main definitions

* `Papers.arxiv_2409_06659.bitsToNat` and `Papers.arxiv_2409_06659.bitsToZMod`: canonical
  binary encoding `(Fin n → Bool) ≃ ZMod (2 ^ n)`.
* `Papers.arxiv_2409_06659.qftGate`: the `n`-qubit Quantum Fourier Transform gate built from
  `Cslib.Quantum.qft (2 ^ n)`.

## Main results

* `Papers.arxiv_2409_06659.pauliMoment_two_choi_qft3`:
  `pauliMoment 2 (choiState (qftGate 3)) = 29 / 128`.
* `Papers.arxiv_2409_06659.stabilizerRenyiEntropy_two_choi_qft3`:
  `M_2(|Φ_{QFT_3}⟩) = 7 - log_2 29`.
* `Papers.arxiv_2409_06659.tCount_qft3_ge_six`: `(6 : ℕ∞) ≤ tCount (qftGate 3)`
  (`main.tex:636`).
-/

public section

namespace Papers.arxiv_2409_06659

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped BigOperators

private theorem bool_add_eq12 (a b : Bool) : a + b = (a ^^ b) := rfl
private theorem bool_mul_eq12 (a b : Bool) : a * b = (a && b) := rfl

/-! ### `n`-qubit Quantum Fourier Transform gate from `Cslib.Quantum.qft` -/

/-- Little-endian binary encoding of an `n`-bit string as a natural number `< 2 ^ n`. -/
def bitsToNat {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ i.1 else 0

/-- Decoding a natural number `< 2 ^ n` into its little-endian `n`-bit string. -/
def natToBits (n : ℕ) (k : ℕ) : Fin n → Bool :=
  fun i => (k / 2 ^ i.1) % 2 == 1

/-- Componentwise evaluation of `natToBits`. -/
theorem natToBits_apply (n k : ℕ) (i : Fin n) :
    natToBits n k i = ((k / 2 ^ i.1) % 2 == 1) := by rfl

theorem bitsToNat_lt {n : ℕ} (x : Fin n → Bool) : bitsToNat x < 2 ^ n := by
  induction n with
  | zero => simp [bitsToNat]
  | succ n ih =>
    have hsplit : bitsToNat x =
        bitsToNat (fun i : Fin n => x i.castSucc) + if x (Fin.last n) then 2 ^ n else 0 := by
      simp only [bitsToNat, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    have hlt := ih (fun i : Fin n => x i.castSucc)
    rw [hsplit]
    cases x (Fin.last n) <;> simp [pow_succ] <;> omega

theorem natToBits_bitsToNat {n : ℕ} (x : Fin n → Bool) : natToBits n (bitsToNat x) = x := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    have hsplit : bitsToNat x =
        bitsToNat (fun i : Fin n => x i.castSucc) + if x (Fin.last n) then 2 ^ n else 0 := by
      simp only [bitsToNat, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    have hlt := bitsToNat_lt (fun i : Fin n => x i.castSucc)
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [natToBits, hsplit, Fin.val_last]
      cases hx : x (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have hdiv : bitsToNat (fun k : Fin n => x k.castSucc) / 2 ^ n = 0 :=
          Nat.div_eq_of_lt hlt
        simp [hdiv]
      · simp only [↓reduceIte, Nat.add_div_right _ (by positivity : 0 < 2 ^ n)]
        have hdiv : bitsToNat (fun k : Fin n => x k.castSucc) / 2 ^ n = 0 :=
          Nat.div_eq_of_lt hlt
        simp [hdiv]
    · have hj := congrFun (ih (fun k : Fin n => x k.castSucc)) j
      simp only [natToBits, Fin.val_castSucc] at hj ⊢
      rw [hsplit, ← hj]
      cases x (Fin.last n)
      · simp
      · have hdvd : 2 ^ (j.1 + 1) ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
        obtain ⟨q, hq⟩ := hdvd
        have hq' : 2 ^ n = (2 * q) * 2 ^ j.1 := by rw [hq, pow_succ]; ring
        simp only [↓reduceIte, hq', Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ j.1)]
        have hmod : (bitsToNat (fun k : Fin n => x k.castSucc) / 2 ^ j.1 + 2 * q) % 2 =
            (bitsToNat (fun k : Fin n => x k.castSucc) / 2 ^ j.1) % 2 := by omega
        rw [hmod]

theorem bitsToNat_natToBits {n : ℕ} {k : ℕ} (hk : k < 2 ^ n) :
    bitsToNat (natToBits n k) = k := by
  induction n generalizing k with
  | zero => simp [bitsToNat]; omega
  | succ n ih =>
    have hsplit : bitsToNat (natToBits (n + 1) k) =
        bitsToNat (natToBits n (k % 2 ^ n)) + if (k / 2 ^ n) % 2 = 1 then 2 ^ n else 0 := by
      simp only [bitsToNat, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, natToBits]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hdvd : 2 ^ (j.1 + 1) ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
        obtain ⟨q, hq⟩ := hdvd
        have hdiv_eq : (k / 2 ^ j.1) % 2 = ((k % 2 ^ n) / 2 ^ j.1) % 2 := by
          have hk' : k = k % 2 ^ n + 2 ^ n * (k / 2 ^ n) := (Nat.mod_add_div k (2 ^ n)).symm
          have hq' : 2 ^ n * (k / 2 ^ n) = (2 * (q * (k / 2 ^ n))) * 2 ^ j.1 := by
            rw [hq, pow_succ]; ring
          conv_lhs => rw [hk', hq', Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ j.1)]
          omega
        simp [hdiv_eq]
      · simp
    have hih := ih (Nat.mod_lt k (by positivity : 0 < 2 ^ n))
    rw [hsplit, hih]
    have hq_lt : k / 2 ^ n < 2 := by
      refine Nat.div_lt_of_lt_mul ?_
      have hpow : 2 ^ n * 2 = 2 ^ (n + 1) := by ring
      omega
    have hk_eq := Nat.mod_add_div k (2 ^ n)
    have hq_cases : k / 2 ^ n = 0 ∨ k / 2 ^ n = 1 := by
      generalize k / 2 ^ n = q at hq_lt ⊢; omega
    rcases hq_cases with hq | hq <;> · rw [← hk_eq, hq]; simp

/-- Canonical equivalence `(Fin n → Bool) ≃ ZMod (2 ^ n)` via little-endian binary encoding. -/
def bitsToZMod (n : ℕ) : (Fin n → Bool) ≃ ZMod (2 ^ n) where
  toFun x := (bitsToNat x : ZMod (2 ^ n))
  invFun z := natToBits n z.val
  left_inv x := by
    have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by norm_num)⟩
    dsimp only
    rw [ZMod.val_natCast_of_lt (bitsToNat_lt x)]
    exact natToBits_bitsToNat x
  right_inv z := by
    have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by norm_num)⟩
    dsimp only
    rw [bitsToNat_natToBits z.val_lt, ZMod.natCast_zmod_val]

theorem bitsToZMod_val {n : ℕ} (x : Fin n → Bool) :
    (bitsToZMod n x).val = bitsToNat x := by
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by norm_num)⟩
  exact ZMod.val_natCast_of_lt (bitsToNat_lt x)

/-- The `n`-qubit Quantum Fourier Transform gate `QFT_n`, defined directly by reindexing
upstream `Cslib.Quantum.qft (2 ^ n)` along `bitsToZMod n`. -/
noncomputable def qftGate (n : ℕ) : Gate n := by
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by norm_num)⟩
  refine ⟨(Cslib.Quantum.qft (2 ^ n) : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ).submatrix
    (bitsToZMod n) (bitsToZMod n), ?_⟩
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.submatrix_apply, Matrix.one_apply]
  have hsum : (∑ z : Fin n → Bool,
      (Cslib.Quantum.qft (2 ^ n) : Matrix _ _ ℂ) (bitsToZMod n y) (bitsToZMod n z) *
        star ((Cslib.Quantum.qft (2 ^ n) : Matrix _ _ ℂ) (bitsToZMod n x) (bitsToZMod n z))) =
      ∑ w : ZMod (2 ^ n),
        (Cslib.Quantum.qft (2 ^ n) : Matrix _ _ ℂ) (bitsToZMod n y) w *
          star ((Cslib.Quantum.qft (2 ^ n) : Matrix _ _ ℂ) (bitsToZMod n x) w) :=
    Fintype.sum_equiv (bitsToZMod n) _ _ fun _ => rfl
  rw [hsum]
  have hu := Matrix.mem_unitaryGroup_iff.mp (Cslib.Quantum.qft (2 ^ n)).2
  have hEntry := congrFun (congrFun hu (bitsToZMod n y)) (bitsToZMod n x)
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hEntry
  rw [hEntry]
  exact if_congr (bitsToZMod n).injective.eq_iff rfl rfl

theorem qftGate_apply {n : ℕ} (y x : Fin n → Bool) :
    (qftGate n).1 y x =
      Complex.exp (2 * Real.pi * Complex.I * (bitsToNat y : ℂ) * (bitsToNat x : ℂ) /
        ((2 ^ n : ℕ) : ℂ)) / (Real.sqrt (2 ^ n) : ℂ) := by
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by norm_num)⟩
  change (Cslib.Quantum.qft (2 ^ n) : Matrix _ _ ℂ) (bitsToZMod n y) (bitsToZMod n x) = _
  rw [Cslib.Quantum.qft_apply_eq_exp, bitsToZMod_val, bitsToZMod_val]
  simp

/-! ### Exact `ℤ[e^{iπ/4}]` arithmetic and kernel-verified 3-qubit Walsh–Hadamard transform -/

/-- Element `c0 + c1 ω + c2 ω² + c3 ω³ ∈ ℤ[ω]` where `ω = e^{iπ/4}` (`ω⁴ = -1`). -/
private structure ZOmega8 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  deriving DecidableEq

private def ZOmega8.add (x y : ZOmega8) : ZOmega8 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

private def ZOmega8.sub (x y : ZOmega8) : ZOmega8 :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩

private def ZOmega8.wpow (k : ℕ) : ZOmega8 :=
  match k % 8 with
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | 3 => ⟨0, 0, 0, 1⟩
  | 4 => ⟨-1, 0, 0, 0⟩
  | 5 => ⟨0, -1, 0, 0⟩
  | 6 => ⟨0, 0, -1, 0⟩
  | _ => ⟨0, 0, 0, -1⟩

private def ZOmega8.norm2P (x : ZOmega8) : ℤ :=
  x.c0 * x.c0 + x.c1 * x.c1 + x.c2 * x.c2 + x.c3 * x.c3

private def ZOmega8.norm2Q (x : ZOmega8) : ℤ :=
  x.c0 * x.c1 + x.c1 * x.c2 + x.c2 * x.c3 - x.c3 * x.c0

private def ZOmega8.norm4P (x : ZOmega8) : ℤ :=
  let p := x.norm2P
  let q := x.norm2Q
  p * p + 2 * q * q

private def ZOmega8.norm4Q (x : ZOmega8) : ℤ :=
  2 * x.norm2P * x.norm2Q

private noncomputable def omega8 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 8)

private theorem omega8_eq :
    omega8 = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [omega8, show 2 * (Real.pi : ℂ) * Complex.I / 8 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]

private theorem omega8_pow_four : omega8 ^ 4 = -1 := by
  rw [omega8, ← Complex.exp_nat_mul,
    show (4 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 8) = (Real.pi : ℂ) * Complex.I by
      push_cast; ring]
  exact Complex.exp_pi_mul_I

private theorem omega8_pow_eight : omega8 ^ 8 = 1 := by
  rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, omega8_pow_four]; norm_num

private noncomputable def evalZ8 (x : ZOmega8) : ℂ :=
  (x.c0 : ℂ) + (x.c1 : ℂ) * omega8 + (x.c2 : ℂ) * omega8 ^ 2 + (x.c3 : ℂ) * omega8 ^ 3

private theorem evalZ8_add (x y : ZOmega8) :
    evalZ8 (ZOmega8.add x y) = evalZ8 x + evalZ8 y := by
  simp only [evalZ8, ZOmega8.add, Int.cast_add]; ring

private theorem evalZ8_sub (x y : ZOmega8) :
    evalZ8 (ZOmega8.sub x y) = evalZ8 x - evalZ8 y := by
  simp only [evalZ8, ZOmega8.sub, Int.cast_sub]; ring

private theorem evalZ8_wpow (k : ℕ) : evalZ8 (ZOmega8.wpow k) = omega8 ^ k := by
  have hmod : omega8 ^ k = omega8 ^ (k % 8) := by
    conv_lhs => rw [← Nat.div_add_mod k 8]
    rw [pow_add, pow_mul, omega8_pow_eight, one_pow, one_mul]
  rw [hmod]
  have hlt : k % 8 < 8 := Nat.mod_lt k (by norm_num)
  have hcases : k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨
      k % 8 = 4 ∨ k % 8 = 5 ∨ k % 8 = 6 ∨ k % 8 = 7 := by omega
  rcases hcases with h | h | h | h | h | h | h | h <;>
    simp only [ZOmega8.wpow, h, evalZ8]
  · simp
  · simp
  · simp
  · simp
  · rw [omega8_pow_four]; simp
  · rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, omega8_pow_four]; simp
  · rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, omega8_pow_four]; simp
  · rw [show (7 : ℕ) = 4 + 3 by rfl, pow_add, omega8_pow_four]; simp

private theorem norm_sq_evalZ8 (x : ZOmega8) :
    ‖evalZ8 x‖ ^ 2 = (x.norm2P : ℝ) + (x.norm2Q : ℝ) * Real.sqrt 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hw2 : omega8 ^ 2 = Complex.I := by
    rw [omega8, ← Complex.exp_nat_mul,
      show (2 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 8) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hw3 : omega8 ^ 3 = -((Real.sqrt 2 / 2 : ℝ) : ℂ) +
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hw2, omega8_eq, pow_one]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination ((Real.sqrt 2 / 2 : ℝ) : ℂ) * hI2
  have hre : (evalZ8 x).re =
      (x.c0 : ℝ) + ((x.c1 : ℝ) - (x.c3 : ℝ)) * (Real.sqrt 2 / 2) := by
    rw [evalZ8, hw2, hw3, omega8_eq]
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.intCast_re,
      Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : (evalZ8 x).im =
      (x.c2 : ℝ) + ((x.c1 : ℝ) + (x.c3 : ℝ)) * (Real.sqrt 2 / 2) := by
    rw [evalZ8, hw2, hw3, omega8_eq]
    simp only [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.intCast_re,
      Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  simp only [ZOmega8.norm2P, ZOmega8.norm2Q, Int.cast_add, Int.cast_sub, Int.cast_mul]
  linear_combination (((x.c1 : ℝ) ^ 2 + (x.c3 : ℝ) ^ 2) / 2) * hs2

private theorem norm_pow_four_evalZ8 (x : ZOmega8) :
    ‖evalZ8 x‖ ^ 4 = (x.norm4P : ℝ) + (x.norm4Q : ℝ) * Real.sqrt 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h4 : ‖evalZ8 x‖ ^ 4 = (‖evalZ8 x‖ ^ 2) ^ 2 := by ring
  rw [h4, norm_sq_evalZ8]
  simp only [ZOmega8.norm4P, ZOmega8.norm4Q, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  linear_combination (x.norm2Q : ℝ) ^ 2 * hs2

/-- Fast unboxed 8-vector for kernel-verified 3-qubit Walsh–Hadamard transforms. -/
private structure Vec8 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
  v5 : α
  v6 : α
  v7 : α

private def Vec8.get {α : Type} (v : Vec8 α) : Fin 8 → α
  | ⟨0, _⟩ => v.v0
  | ⟨1, _⟩ => v.v1
  | ⟨2, _⟩ => v.v2
  | ⟨3, _⟩ => v.v3
  | ⟨4, _⟩ => v.v4
  | ⟨5, _⟩ => v.v5
  | ⟨6, _⟩ => v.v6
  | ⟨7, _⟩ => v.v7

private def Vec8.ofFn {α : Type} (f : Fin 8 → α) : Vec8 α :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩

private def Vec8.map {α β : Type} (f : α → β) (v : Vec8 α) : Vec8 β :=
  ⟨f v.v0, f v.v1, f v.v2, f v.v3, f v.v4, f v.v5, f v.v6, f v.v7⟩

private def Vec8.wht (v : Vec8 ZOmega8) : Vec8 ZOmega8 :=
  -- Step 1: bit 0 (pairs (0,1), (2,3), (4,5), (6,7))
  let a0 := ZOmega8.add v.v0 v.v1; let a1 := ZOmega8.sub v.v0 v.v1
  let a2 := ZOmega8.add v.v2 v.v3; let a3 := ZOmega8.sub v.v2 v.v3
  let a4 := ZOmega8.add v.v4 v.v5; let a5 := ZOmega8.sub v.v4 v.v5
  let a6 := ZOmega8.add v.v6 v.v7; let a7 := ZOmega8.sub v.v6 v.v7
  -- Step 2: bit 1 (pairs (0,2), (1,3), (4,6), (5,7))
  let b0 := ZOmega8.add a0 a2; let b2 := ZOmega8.sub a0 a2
  let b1 := ZOmega8.add a1 a3; let b3 := ZOmega8.sub a1 a3
  let b4 := ZOmega8.add a4 a6; let b6 := ZOmega8.sub a4 a6
  let b5 := ZOmega8.add a5 a7; let b7 := ZOmega8.sub a5 a7
  -- Step 3: bit 2 (pairs (0,4), (1,5), (2,6), (3,7))
  ⟨ZOmega8.add b0 b4, ZOmega8.add b1 b5, ZOmega8.add b2 b6, ZOmega8.add b3 b7,
   ZOmega8.sub b0 b4, ZOmega8.sub b1 b5, ZOmega8.sub b2 b6, ZOmega8.sub b3 b7⟩

private def Vec8.whtRows (m : Vec8 (Vec8 ZOmega8)) : Vec8 (Vec8 ZOmega8) :=
  m.map Vec8.wht

private def Vec8.transpose (m : Vec8 (Vec8 ZOmega8)) : Vec8 (Vec8 ZOmega8) :=
  ⟨⟨m.v0.v0, m.v1.v0, m.v2.v0, m.v3.v0, m.v4.v0, m.v5.v0, m.v6.v0, m.v7.v0⟩,
   ⟨m.v0.v1, m.v1.v1, m.v2.v1, m.v3.v1, m.v4.v1, m.v5.v1, m.v6.v1, m.v7.v1⟩,
   ⟨m.v0.v2, m.v1.v2, m.v2.v2, m.v3.v2, m.v4.v2, m.v5.v2, m.v6.v2, m.v7.v2⟩,
   ⟨m.v0.v3, m.v1.v3, m.v2.v3, m.v3.v3, m.v4.v3, m.v5.v3, m.v6.v3, m.v7.v3⟩,
   ⟨m.v0.v4, m.v1.v4, m.v2.v4, m.v3.v4, m.v4.v4, m.v5.v4, m.v6.v4, m.v7.v4⟩,
   ⟨m.v0.v5, m.v1.v5, m.v2.v5, m.v3.v5, m.v4.v5, m.v5.v5, m.v6.v5, m.v7.v5⟩,
   ⟨m.v0.v6, m.v1.v6, m.v2.v6, m.v3.v6, m.v4.v6, m.v5.v6, m.v6.v6, m.v7.v6⟩,
   ⟨m.v0.v7, m.v1.v7, m.v2.v7, m.v3.v7, m.v4.v7, m.v5.v7, m.v6.v7, m.v7.v7⟩⟩

private def Vec8.wht2D (m : Vec8 (Vec8 ZOmega8)) : Vec8 (Vec8 ZOmega8) :=
  (m.whtRows.transpose).whtRows

private def Vec8.sumNorm4 (v : Vec8 ZOmega8) : ℤ × ℤ :=
  (v.v0.norm4P + v.v1.norm4P + v.v2.norm4P + v.v3.norm4P +
    v.v4.norm4P + v.v5.norm4P + v.v6.norm4P + v.v7.norm4P,
   v.v0.norm4Q + v.v1.norm4Q + v.v2.norm4Q + v.v3.norm4Q +
    v.v4.norm4Q + v.v5.norm4Q + v.v6.norm4Q + v.v7.norm4Q)

private def pairAdd (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 + q.1, p.2 + q.2)

private def Vec8.sumNorm4_2D (m : Vec8 (Vec8 ZOmega8)) : ℤ × ℤ :=
  pairAdd (pairAdd (pairAdd m.v0.sumNorm4 m.v1.sumNorm4) (pairAdd m.v2.sumNorm4 m.v3.sumNorm4))
    (pairAdd (pairAdd m.v4.sumNorm4 m.v5.sumNorm4) (pairAdd m.v6.sumNorm4 m.v7.sumNorm4))

private def qft3Phase (a c u y : ℕ) : ℕ :=
  ((u ^^^ c) * (y ^^^ a) + 7 * u * y) % 8

private def qft3Grid (a c : ℕ) : Vec8 (Vec8 ZOmega8) :=
  Vec8.ofFn fun u => Vec8.ofFn fun y => ZOmega8.wpow (qft3Phase a c u.1 y.1)

private def qft3ACSum (a c : ℕ) : ℤ × ℤ :=
  ((qft3Grid a c).wht2D).sumNorm4_2D

private def qft3Total4x4 : ℤ × ℤ :=
  let row := fun a =>
    pairAdd (pairAdd (qft3ACSum a 0) (qft3ACSum a 1)) (pairAdd (qft3ACSum a 2) (qft3ACSum a 3))
  pairAdd (pairAdd (row 0) (row 1)) (pairAdd (row 2) (row 3))

private theorem qft3Total4x4_eq : qft3Total4x4 = (60817408, 0) := by decide

private theorem evalZ8_wht_get (v : Vec8 ZOmega8) (d : Fin 8) :
    evalZ8 (v.wht.get d) =
      ∑ u : Fin 8, evalZ8 (v.get u) * (signVal (natToBits 3 d.1 ⬝ᵥ natToBits 3 u.1) : ℂ) := by
  have hsum : ∀ f : Fin 8 → ℂ,
      ∑ u : Fin 8, f u = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := fun f => by
    simp [Fin.sum_univ_eight]
  rw [hsum]
  fin_cases d <;>
    simp only [Vec8.wht, Vec8.get, evalZ8_add, evalZ8_sub, natToBits, dotProduct,
      Fin.sum_univ_three, bool_mul_eq12, bool_add_eq12] <;>
    norm_num <;> ring

private theorem evalZ8_wht2D_get (m : Vec8 (Vec8 ZOmega8)) (b d : Fin 8) :
    evalZ8 ((m.wht2D.get b).get d) =
      ∑ u : Fin 8, ∑ y : Fin 8,
        evalZ8 ((m.get u).get y) *
          (signVal (natToBits 3 b.1 ⬝ᵥ natToBits 3 y.1 +
            natToBits 3 d.1 ⬝ᵥ natToBits 3 u.1) : ℂ) := by
  have htr : ∀ u y : Fin 8, ((m.whtRows.transpose).get b).get u = (m.get u).wht.get b := by
    intro u y; fin_cases b <;> fin_cases u <;> rfl
  have h1 : (m.wht2D.get b).get d = ((m.whtRows.transpose).get b).wht.get d := by
    fin_cases b <;> rfl
  rw [h1, evalZ8_wht_get]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [htr u 0, evalZ8_wht_get, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hs : (signVal (natToBits 3 b.1 ⬝ᵥ natToBits 3 y.1 +
      natToBits 3 d.1 ⬝ᵥ natToBits 3 u.1) : ℂ) =
      (signVal (natToBits 3 b.1 ⬝ᵥ natToBits 3 y.1) : ℂ) *
        (signVal (natToBits 3 d.1 ⬝ᵥ natToBits 3 u.1) : ℂ) := by
    exact_mod_cast signVal_xor _ _
  rw [hs]; ring

private theorem sum_norm4_vec8 (v : Vec8 ZOmega8) :
    (∑ i : Fin 8, ‖evalZ8 (v.get i)‖ ^ 4) =
      (v.sumNorm4.1 : ℝ) + (v.sumNorm4.2 : ℝ) * Real.sqrt 2 := by
  have hsum : ∀ f : Fin 8 → ℝ,
      ∑ i : Fin 8, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := fun f => by
    simp [Fin.sum_univ_eight]
  rw [hsum]
  simp only [Vec8.get, Vec8.sumNorm4, norm_pow_four_evalZ8, Int.cast_add]
  ring

private theorem sum_norm4_vec8_2D (m : Vec8 (Vec8 ZOmega8)) :
    (∑ b : Fin 8, ∑ d : Fin 8, ‖evalZ8 ((m.get b).get d)‖ ^ 4) =
      (m.sumNorm4_2D.1 : ℝ) + (m.sumNorm4_2D.2 : ℝ) * Real.sqrt 2 := by
  simp_rw [sum_norm4_vec8]
  have hsum : ∀ f : Fin 8 → ℝ,
      ∑ i : Fin 8, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := fun f => by
    simp [Fin.sum_univ_eight]
  rw [hsum]
  simp only [Vec8.get, Vec8.sumNorm4_2D, pairAdd, Int.cast_add]
  ring

private def xor1Fin8 (d : Fin 8) : Fin 8 :=
  ⟨d.1 ^^^ 1, by fin_cases d <;> decide⟩

/-! ### Exact Choi 2nd Pauli moment and `T`-count lower bound for `QFT_3` (`main.tex:636`) -/

/-- Bitwise addition on `Fin n → Bool` corresponds to `Nat.xor` under `bitsToNat`. -/
theorem bitsToNat_add_eq_xor {n : ℕ} (x y : Fin n → Bool) :
    bitsToNat (x + y) = bitsToNat x ^^^ bitsToNat y := by
  have hbit : ∀ (z : Fin n → Bool) (j : ℕ),
      (bitsToNat z).testBit j = if h : j < n then z ⟨j, h⟩ else false := by
    intro z j
    by_cases hj : j < n
    · rw [dite_eq_left hj, Nat.testBit_eq_decide_div_mod_eq]
      have hnb := congrFun (natToBits_bitsToNat z) ⟨j, hj⟩
      rw [natToBits_apply] at hnb
      rw [← hnb]
      by_cases hc : (bitsToNat z / 2 ^ j) % 2 = 1 <;> simp [hc]
    · rw [dite_eq_right hj, Nat.testBit_eq_decide_div_mod_eq]
      have hlt : bitsToNat z < 2 ^ j :=
        lt_of_lt_of_le (bitsToNat_lt z) (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.div_eq_of_lt hlt]
      decide
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_xor, hbit, hbit, hbit]
  by_cases hj : j < n
  · simp [hj, bool_add_eq12]
  · simp [hj]

/-- Exact 2nd Pauli moment of the Choi state of `QFT_3`:
`R_2(|Φ_{QFT_3}⟩) = 29 / 128`. -/
theorem pauliMoment_two_choi_qft3 :
    pauliMoment 2 (choiState (qftGate 3)) = 29 / 128 := by
  -- Step 1: express `pauliMoment 2 (choiState (qftGate 3))` in terms of `Fin 8` bit-integers.
  have htr_norm : ∀ a b c d : Fin 3 → Bool,
      |pauliExpect (choiState (qftGate 3)) (Fin.append a c) (Fin.append b d)| =
        (64 : ℝ)⁻¹ * ‖∑ u : Fin 8, ∑ y : Fin 8,
          omega8 ^ qft3Phase (bitsToNat a) (bitsToNat c) u.1 y.1 *
            (signVal (b ⬝ᵥ natToBits 3 y.1 + d ⬝ᵥ natToBits 3 u.1) : ℂ)‖ := by
    intro a b c d
    rw [← norm_trace_pureState_mul_hermPauli, pauliExpect_maxEntangled_tensor_mul]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_signVal, one_mul,
      norm_pow, Complex.norm_ofNat]
    -- Compute `((qftGate 3).1ᴴ * hermPauli a b * (qftGate 3).1 * hermPauli c d).trace`.
    have htr_eq : ((qftGate 3).1ᴴ * hermPauli a b * (qftGate 3).1 * hermPauli c d).trace =
        (8 : ℂ)⁻¹ * (Complex.I ^ (bitOverlapCount a b + bitOverlapCount c d) *
          (signVal (b ⬝ᵥ a) : ℂ)) *
        ∑ u : Fin 8, ∑ y : Fin 8,
          omega8 ^ qft3Phase (bitsToNat a) (bitsToNat c) u.1 y.1 *
            (signVal (b ⬝ᵥ natToBits 3 y.1 + d ⬝ᵥ natToBits 3 u.1) : ℂ) := by
      have hs8 : ((Real.sqrt (2 ^ 3) : ℝ) : ℂ) * ((Real.sqrt (2 ^ 3) : ℝ) : ℂ) = 8 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hinv8 : ((Real.sqrt (2 ^ 3) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 ^ 3) : ℝ) : ℂ)⁻¹ =
          (8 : ℂ)⁻¹ := by
        rw [← mul_inv, hs8]
      have hphase : ∀ u y : Fin 3 → Bool,
          star (Complex.exp (2 * Real.pi * Complex.I * (bitsToNat y : ℂ) * (bitsToNat u : ℂ) /
              ((2 ^ 3 : ℕ) : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * (bitsToNat (y + a) : ℂ) *
              (bitsToNat (u + c) : ℂ) / ((2 ^ 3 : ℕ) : ℂ)) =
            omega8 ^ qft3Phase (bitsToNat a) (bitsToNat c) (bitsToNat u) (bitsToNat y) := by
        intro u y
        rw [Complex.star_def, ← Complex.exp_conj]
        have hconj : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (bitsToNat y : ℂ) *
            (bitsToNat u : ℂ) / ((2 ^ 3 : ℕ) : ℂ)) =
            -(2 * Real.pi * Complex.I * (bitsToNat y : ℂ) * (bitsToNat u : ℂ) /
              ((2 ^ 3 : ℕ) : ℂ)) := by
          simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
            map_natCast]; ring
        rw [hconj, ← Complex.exp_add, bitsToNat_add_eq_xor y a, bitsToNat_add_eq_xor u c]
        have hmod : omega8 ^ qft3Phase (bitsToNat a) (bitsToNat c) (bitsToNat u) (bitsToNat y) =
            omega8 ^ ((bitsToNat u ^^^ bitsToNat c) * (bitsToNat y ^^^ bitsToNat a) +
              7 * bitsToNat u * bitsToNat y) := by
          simp only [qft3Phase]
          conv_rhs => rw [← Nat.div_add_mod ((bitsToNat u ^^^ bitsToNat c) *
            (bitsToNat y ^^^ bitsToNat a) + 7 * bitsToNat u * bitsToNat y) 8]
          rw [pow_add, pow_mul, omega8_pow_eight, one_pow, one_mul]
        rw [hmod, omega8, ← Complex.exp_nat_mul]
        have hdiff : Complex.exp (-(2 * Real.pi * Complex.I * (bitsToNat y : ℂ) *
            (bitsToNat u : ℂ) / ((2 ^ 3 : ℕ) : ℂ)) +
            2 * Real.pi * Complex.I * ((bitsToNat y ^^^ bitsToNat a : ℕ) : ℂ) *
              ((bitsToNat u ^^^ bitsToNat c : ℕ) : ℂ) / ((2 ^ 3 : ℕ) : ℂ)) =
            Complex.exp ((((bitsToNat u ^^^ bitsToNat c) * (bitsToNat y ^^^ bitsToNat a) +
              7 * bitsToNat u * bitsToNat y : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 8)) := by
          have hexp_shift :
              (((bitsToNat u ^^^ bitsToNat c) * (bitsToNat y ^^^ bitsToNat a) +
                7 * bitsToNat u * bitsToNat y : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 8) =
              (-(2 * Real.pi * Complex.I * (bitsToNat y : ℂ) * (bitsToNat u : ℂ) /
                ((2 ^ 3 : ℕ) : ℂ)) +
              2 * Real.pi * Complex.I * ((bitsToNat y ^^^ bitsToNat a : ℕ) : ℂ) *
                ((bitsToNat u ^^^ bitsToNat c : ℕ) : ℂ) / ((2 ^ 3 : ℕ) : ℂ)) +
              ((bitsToNat u * bitsToNat y : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast; ring
          conv_rhs =>
            rw [hexp_shift, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I,
              one_pow, mul_one]
        exact hdiff
      -- Expand the trace over `u, y : Fin 3 → Bool`, then reindex via `Fin 8`.
      let e3 : (Fin 3 → Bool) ≃ Fin 8 :=
        { toFun := fun x => ⟨bitsToNat x, bitsToNat_lt x⟩
          invFun := fun k => natToBits 3 k.1
          left_inv := natToBits_bitsToNat
          right_inv := fun k => Fin.ext (bitsToNat_natToBits k.2) }
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply]
      have hterm_u : ∀ u : Fin 3 → Bool,
          (∑ x : Fin 3 → Bool,
            (∑ w : Fin 3 → Bool,
              (∑ y : Fin 3 → Bool, star ((qftGate 3).1 y u) * hermPauli a b y w) *
                (qftGate 3).1 w x) *
            hermPauli c d x u) =
          (8 : ℂ)⁻¹ * (Complex.I ^ (bitOverlapCount a b + bitOverlapCount c d) *
            (signVal (b ⬝ᵥ a) : ℂ)) *
          ∑ y : Fin 3 → Bool,
            omega8 ^ qft3Phase (bitsToNat a) (bitsToNat c) (bitsToNat u) (bitsToNat y) *
              (signVal (b ⬝ᵥ y + d ⬝ᵥ u) : ℂ) := by
        intro u
        rw [Finset.sum_eq_single (u + c) (fun x _ hx => by
          have hne : u ≠ x + c := fun h => hx (by simpa using congrArg (· + c) h.symm)
          rw [hermPauli_apply, ite_eq_right hne, mul_zero]) (by simp)]
        have huc : u = u + c + c := by simp
        rw [hermPauli_apply, ite_eq_left huc]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single (y + a) (fun w _ hw => by
          rw [hermPauli_apply, ite_eq_right hw, mul_zero, zero_mul, zero_mul]) (by simp)]
        rw [hermPauli_apply, ite_eq_left rfl, qftGate_apply, qftGate_apply,
          Complex.star_def, map_div₀, Complex.conj_ofReal, ← Complex.star_def]
        have hya : (signVal (b ⬝ᵥ (y + a)) : ℂ) * (signVal (d ⬝ᵥ u) : ℂ) =
            (signVal (b ⬝ᵥ a) : ℂ) * (signVal (b ⬝ᵥ y + d ⬝ᵥ u) : ℂ) := by
          have h1 : (signVal (b ⬝ᵥ (y + a)) : ℂ) =
              (signVal (b ⬝ᵥ y) : ℂ) * (signVal (b ⬝ᵥ a) : ℂ) := by
            rw [dotProduct_add]; exact_mod_cast signVal_xor _ _
          have h2 : (signVal (b ⬝ᵥ y + d ⬝ᵥ u) : ℂ) =
              (signVal (b ⬝ᵥ y) : ℂ) * (signVal (d ⬝ᵥ u) : ℂ) := by
            exact_mod_cast signVal_xor _ _
          rw [h1, h2]; ring
        rw [div_eq_mul_inv, div_eq_mul_inv, pow_add]
        calc star (Complex.exp (2 * Real.pi * Complex.I * (bitsToNat y : ℂ) *
                (bitsToNat u : ℂ) / ((2 ^ 3 : ℕ) : ℂ))) *
              ((Real.sqrt (2 ^ 3) : ℝ) : ℂ)⁻¹ *
              (Complex.I ^ bitOverlapCount a b * (signVal (b ⬝ᵥ (y + a)) : ℂ)) *
              (Complex.exp (2 * Real.pi * Complex.I * (bitsToNat (y + a) : ℂ) *
                (bitsToNat (u + c) : ℂ) / ((2 ^ 3 : ℕ) : ℂ)) *
                ((Real.sqrt (2 ^ 3) : ℝ) : ℂ)⁻¹) *
              (Complex.I ^ bitOverlapCount c d * (signVal (d ⬝ᵥ u) : ℂ))
            = (((Real.sqrt (2 ^ 3) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 ^ 3) : ℝ) : ℂ)⁻¹) *
              (Complex.I ^ bitOverlapCount a b * Complex.I ^ bitOverlapCount c d) *
              ((signVal (b ⬝ᵥ (y + a)) : ℂ) * (signVal (d ⬝ᵥ u) : ℂ)) *
              (star (Complex.exp (2 * Real.pi * Complex.I * (bitsToNat y : ℂ) *
                (bitsToNat u : ℂ) / ((2 ^ 3 : ℕ) : ℂ))) *
                Complex.exp (2 * Real.pi * Complex.I * (bitsToNat (y + a) : ℂ) *
                  (bitsToNat (u + c) : ℂ) / ((2 ^ 3 : ℕ) : ℂ))) := by ring
          _ = (8 : ℂ)⁻¹ * (Complex.I ^ bitOverlapCount a b * Complex.I ^ bitOverlapCount c d) *
              ((signVal (b ⬝ᵥ a) : ℂ) * (signVal (b ⬝ᵥ y + d ⬝ᵥ u) : ℂ)) *
              omega8 ^ qft3Phase (bitsToNat a) (bitsToNat c) (bitsToNat u) (bitsToNat y) := by
              rw [hinv8, hya, hphase u y]
          _ = _ := by ring
      simp_rw [hterm_u, ← Finset.mul_sum]
      congr 1
      refine Fintype.sum_equiv e3 _ _ fun u => ?_
      refine Fintype.sum_equiv e3 _ _ fun y => ?_
      simp [e3, natToBits_bitsToNat]
    rw [htr_eq, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_ofNat, norm_pow,
      Complex.norm_I, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_signVal,
      mul_one]
    ring
  -- Step 2: rewrite `pauliMoment 2` as `(2 ^ 30)⁻¹` times the sum over `Fin 8 ^ 4`.
  rw [pauliMoment_two_eq]
  let ePair : (Fin (3 + 3) → Bool) ≃ (Fin 8 × Fin 8) :=
    (Fin.appendEquiv 3 3).symm.trans
      (Equiv.prodCongr
        { toFun := fun x => ⟨bitsToNat x, bitsToNat_lt x⟩
          invFun := fun k => natToBits 3 k.1
          left_inv := natToBits_bitsToNat
          right_inv := fun k => Fin.ext (bitsToNat_natToBits k.2) }
        { toFun := fun x => ⟨bitsToNat x, bitsToNat_lt x⟩
          invFun := fun k => natToBits 3 k.1
          left_inv := natToBits_bitsToNat
          right_inv := fun k => Fin.ext (bitsToNat_natToBits k.2) })
  have hsum_eq : (∑ a : Fin (3 + 3) → Bool, ∑ b : Fin (3 + 3) → Bool,
      pauliExpect (choiState (qftGate 3)) a b ^ 4) =
      (64 ^ 4 : ℝ)⁻¹ * ∑ a : Fin 8, ∑ c : Fin 8, ∑ b : Fin 8, ∑ d : Fin 8,
        ‖evalZ8 (((qft3Grid a.1 c.1).wht2D.get b).get d)‖ ^ 4 := by
    rw [Fintype.sum_equiv ePair _ (fun p : Fin 8 × Fin 8 =>
        ∑ q : Fin 8 × Fin 8,
          pauliExpect (choiState (qftGate 3))
            (Fin.append (natToBits 3 p.1.1) (natToBits 3 p.2.1))
            (Fin.append (natToBits 3 q.1.1) (natToBits 3 q.2.1)) ^ 4)
      fun a => Fintype.sum_equiv ePair _ _ fun b => by
        have ha : a = Fin.append (natToBits 3 (ePair a).1.1) (natToBits 3 (ePair a).2.1) := by
          have h1 : (ePair a).1.1 = bitsToNat (fstBits a) := rfl
          have h2 : (ePair a).2.1 = bitsToNat (sndBits a) := rfl
          rw [h1, h2, natToBits_bitsToNat, natToBits_bitsToNat]
          exact (append_fstBits_sndBits a).symm
        have hb : b = Fin.append (natToBits 3 (ePair b).1.1) (natToBits 3 (ePair b).2.1) := by
          have h1 : (ePair b).1.1 = bitsToNat (fstBits b) := rfl
          have h2 : (ePair b).2.1 = bitsToNat (sndBits b) := rfl
          rw [h1, h2, natToBits_bitsToNat, natToBits_bitsToNat]
          exact (append_fstBits_sndBits b).symm
        conv_lhs => rw [ha, hb]]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have h4 : pauliExpect (choiState (qftGate 3))
        (Fin.append (natToBits 3 a.1) (natToBits 3 c.1))
        (Fin.append (natToBits 3 b.1) (natToBits 3 d.1)) ^ 4 =
        |pauliExpect (choiState (qftGate 3))
          (Fin.append (natToBits 3 a.1) (natToBits 3 c.1))
          (Fin.append (natToBits 3 b.1) (natToBits 3 d.1))| ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    rw [h4, htr_norm, bitsToNat_natToBits a.2, bitsToNat_natToBits c.2, mul_pow, inv_pow,
      evalZ8_wht2D_get]
    congr 3
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => ?_
    have hget : ((qft3Grid a.1 c.1).get u).get y = ZOmega8.wpow (qft3Phase a.1 c.1 u.1 y.1) := by
      fin_cases u <;> fin_cases y <;> rfl
    rw [hget, evalZ8_wpow]
  -- Step 3: Period-4 symmetry in `a` and `c` (`a ↦ a + 4`, `c ↦ c + 4`).
  let acVal : Fin 8 → Fin 8 → ℝ := fun a c =>
    ∑ b : Fin 8, ∑ d : Fin 8, ‖evalZ8 (((qft3Grid a.1 c.1).wht2D.get b).get d)‖ ^ 4
  have hper_a : ∀ a c : Fin 4, acVal ⟨a.1 + 4, by omega⟩ ⟨c.1, by omega⟩ =
      acVal ⟨a.1, by omega⟩ ⟨c.1, by omega⟩ := by
    intro a c
    have hrel : ∀ (b d : Fin 8),
        ‖evalZ8 (((qft3Grid (a.1 + 4) c.1).wht2D.get b).get d)‖ =
          ‖evalZ8 (((qft3Grid a.1 c.1).wht2D.get b).get (xor1Fin8 d))‖ := by
      intro b d
      rw [evalZ8_wht2D_get, evalZ8_wht2D_get]
      have hfactor : ∀ u y : Fin 8,
          evalZ8 (((qft3Grid (a.1 + 4) c.1).get u).get y) *
            (signVal (natToBits 3 b.1 ⬝ᵥ natToBits 3 y.1 +
              natToBits 3 d.1 ⬝ᵥ natToBits 3 u.1) : ℂ) =
          (signVal (c.1 % 2 == 1) : ℂ) *
            (evalZ8 (((qft3Grid a.1 c.1).get u).get y) *
              (signVal (natToBits 3 b.1 ⬝ᵥ natToBits 3 y.1 +
                natToBits 3 (d.1 ^^^ 1) ⬝ᵥ natToBits 3 u.1) : ℂ)) := by
        intro u y
        have hget1 : ((qft3Grid (a.1 + 4) c.1).get u).get y =
            ZOmega8.wpow (qft3Phase (a.1 + 4) c.1 u.1 y.1) := by
          fin_cases u <;> fin_cases y <;> rfl
        have hget2 : ((qft3Grid a.1 c.1).get u).get y =
            ZOmega8.wpow (qft3Phase a.1 c.1 u.1 y.1) := by
          fin_cases u <;> fin_cases y <;> rfl
        rw [hget1, hget2, evalZ8_wpow, evalZ8_wpow]
        have hph : qft3Phase (a.1 + 4) c.1 u.1 y.1 =
            (qft3Phase a.1 c.1 u.1 y.1 + if (u.1 ^^^ c.1) % 2 == 1 then 4 else 0) % 8 := by
          have hy4 : ∀ (a' : Fin 4) (y' : Fin 8),
              (y'.1 ^^^ (a'.1 + 4)) % 8 = ((y'.1 ^^^ a'.1) + 4) % 8 := by decide
          have hy4' := hy4 a y
          simp only [qft3Phase]
          have hmul : ((u.1 ^^^ c.1) * (y.1 ^^^ (a.1 + 4))) % 8 =
              ((u.1 ^^^ c.1) * ((y.1 ^^^ a.1) + 4)) % 8 := by
            rw [Nat.mul_mod, hy4', ← Nat.mul_mod]
          rw [Nat.add_mod, hmul, ← Nat.add_mod]
          have h4 : (u.1 ^^^ c.1) * ((y.1 ^^^ a.1) + 4) + 7 * u.1 * y.1 =
              ((u.1 ^^^ c.1) * (y.1 ^^^ a.1) + 7 * u.1 * y.1) + 4 * (u.1 ^^^ c.1) := by ring
          rw [h4, Nat.add_mod]
          have h4mod : (4 * (u.1 ^^^ c.1)) % 8 =
              (if (u.1 ^^^ c.1) % 2 == 1 then 4 else 0) % 8 := by
            cases hpar : ((u.1 ^^^ c.1) % 2 == 1)
            · simp only [beq_eq_false_iff_ne] at hpar; simp; omega
            · simp only [beq_iff_eq] at hpar; simp; omega
          rw [h4mod]
          conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
        have hpow : omega8 ^ qft3Phase (a.1 + 4) c.1 u.1 y.1 =
            (signVal ((u.1 ^^^ c.1) % 2 == 1) : ℂ) * omega8 ^ qft3Phase a.1 c.1 u.1 y.1 := by
          rw [hph]
          have hmod : ∀ n : ℕ, omega8 ^ (n % 8) = omega8 ^ n := fun n => by
            conv_rhs => rw [← Nat.div_add_mod n 8]
            rw [pow_add, pow_mul, omega8_pow_eight, one_pow, one_mul]
          rw [hmod, pow_add]
          cases huc : ((u.1 ^^^ c.1) % 2 == 1) <;> simp [omega8_pow_four, mul_comm]
        have hsign : (signVal ((u.1 ^^^ c.1) % 2 == 1) : ℂ) *
            (signVal (natToBits 3 b.1 ⬝ᵥ natToBits 3 y.1 +
              natToBits 3 d.1 ⬝ᵥ natToBits 3 u.1) : ℂ) =
            (signVal (c.1 % 2 == 1) : ℂ) *
              (signVal (natToBits 3 b.1 ⬝ᵥ natToBits 3 y.1 +
                natToBits 3 (d.1 ^^^ 1) ⬝ᵥ natToBits 3 u.1) : ℂ) := by
          have hdot_flip : ∀ d' u' : Fin 8,
              natToBits 3 (d'.1 ^^^ 1) ⬝ᵥ natToBits 3 u'.1 =
                ((natToBits 3 d'.1 ⬝ᵥ natToBits 3 u'.1) ^^ (u'.1 % 2 == 1)) := by decide
          have huc_mod : ∀ (c' : Fin 4) (u' : Fin 8),
              ((u'.1 ^^^ c'.1) % 2 == 1) = ((u'.1 % 2 == 1) ^^ (c'.1 % 2 == 1)) := by decide
          have hb : (((u.1 ^^^ c.1) % 2 == 1) ^^
                (natToBits 3 b.1 ⬝ᵥ natToBits 3 y.1 + natToBits 3 d.1 ⬝ᵥ natToBits 3 u.1)) =
              ((c.1 % 2 == 1) ^^
                (natToBits 3 b.1 ⬝ᵥ natToBits 3 y.1 +
                  natToBits 3 (d.1 ^^^ 1) ⬝ᵥ natToBits 3 u.1)) := by
            rw [hdot_flip d u, huc_mod c u, bool_add_eq12, bool_add_eq12]
            cases (u.1 % 2 == 1) <;> cases (c.1 % 2 == 1) <;>
              cases (natToBits 3 b.1 ⬝ᵥ natToBits 3 y.1) <;>
              cases (natToBits 3 d.1 ⬝ᵥ natToBits 3 u.1) <;> rfl
          have h1 : (signVal ((u.1 ^^^ c.1) % 2 == 1) : ℂ) *
              (signVal (natToBits 3 b.1 ⬝ᵥ natToBits 3 y.1 +
                natToBits 3 d.1 ⬝ᵥ natToBits 3 u.1) : ℂ) =
              (signVal (((u.1 ^^^ c.1) % 2 == 1) ^^
                (natToBits 3 b.1 ⬝ᵥ natToBits 3 y.1 +
                  natToBits 3 d.1 ⬝ᵥ natToBits 3 u.1)) : ℂ) := by
            exact_mod_cast (signVal_xor _ _).symm
          have h2 : (signVal (c.1 % 2 == 1) : ℂ) *
              (signVal (natToBits 3 b.1 ⬝ᵥ natToBits 3 y.1 +
                natToBits 3 (d.1 ^^^ 1) ⬝ᵥ natToBits 3 u.1) : ℂ) =
              (signVal ((c.1 % 2 == 1) ^^
                (natToBits 3 b.1 ⬝ᵥ natToBits 3 y.1 +
                  natToBits 3 (d.1 ^^^ 1) ⬝ᵥ natToBits 3 u.1)) : ℂ) := by
            exact_mod_cast (signVal_xor _ _).symm
          rw [h1, h2, hb]
        rw [hpow, mul_assoc, mul_comm (omega8 ^ _), ← mul_assoc, hsign]; ring
      simp_rw [hfactor, ← Finset.mul_sum]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_signVal, one_mul]
      rfl
    simp only [acVal]
    refine Finset.sum_congr rfl fun b _ => ?_
    let ed : Fin 8 ≃ Fin 8 :=
      { toFun := xor1Fin8
        invFun := xor1Fin8
        left_inv := fun d => by fin_cases d <;> rfl
        right_inv := fun d => by fin_cases d <;> rfl }
    refine Fintype.sum_equiv ed _ _ fun d => ?_
    rw [hrel b d]; rfl
  have hper_c : ∀ a : Fin 8, ∀ c : Fin 4, acVal a ⟨c.1 + 4, by omega⟩ =
      acVal a ⟨c.1, by omega⟩ := by
    intro a c
    have hrel : ∀ (b d : Fin 8),
        ‖evalZ8 (((qft3Grid a.1 (c.1 + 4)).wht2D.get b).get d)‖ =
          ‖evalZ8 (((qft3Grid a.1 c.1).wht2D.get (xor1Fin8 b)).get d)‖ := by
      intro b d
      rw [evalZ8_wht2D_get, evalZ8_wht2D_get]
      have hfactor : ∀ u y : Fin 8,
          evalZ8 (((qft3Grid a.1 (c.1 + 4)).get u).get y) *
            (signVal (natToBits 3 b.1 ⬝ᵥ natToBits 3 y.1 +
              natToBits 3 d.1 ⬝ᵥ natToBits 3 u.1) : ℂ) =
          (signVal (a.1 % 2 == 1) : ℂ) *
            (evalZ8 (((qft3Grid a.1 c.1).get u).get y) *
              (signVal (natToBits 3 (b.1 ^^^ 1) ⬝ᵥ natToBits 3 y.1 +
                natToBits 3 d.1 ⬝ᵥ natToBits 3 u.1) : ℂ)) := by
        intro u y
        have hget1 : ((qft3Grid a.1 (c.1 + 4)).get u).get y =
            ZOmega8.wpow (qft3Phase a.1 (c.1 + 4) u.1 y.1) := by
          fin_cases u <;> fin_cases y <;> rfl
        have hget2 : ((qft3Grid a.1 c.1).get u).get y =
            ZOmega8.wpow (qft3Phase a.1 c.1 u.1 y.1) := by
          fin_cases u <;> fin_cases y <;> rfl
        rw [hget1, hget2, evalZ8_wpow, evalZ8_wpow]
        have hph : qft3Phase a.1 (c.1 + 4) u.1 y.1 =
            (qft3Phase a.1 c.1 u.1 y.1 + if (y.1 ^^^ a.1) % 2 == 1 then 4 else 0) % 8 := by
          have hu4 : ∀ (c' : Fin 4) (u' : Fin 8),
              (u'.1 ^^^ (c'.1 + 4)) % 8 = ((u'.1 ^^^ c'.1) + 4) % 8 := by decide
          have hu4' := hu4 c u
          simp only [qft3Phase]
          have hmul : ((u.1 ^^^ (c.1 + 4)) * (y.1 ^^^ a.1)) % 8 =
              (((u.1 ^^^ c.1) + 4) * (y.1 ^^^ a.1)) % 8 := by
            rw [Nat.mul_mod, hu4', ← Nat.mul_mod]
          rw [Nat.add_mod, hmul, ← Nat.add_mod]
          have h4 : ((u.1 ^^^ c.1) + 4) * (y.1 ^^^ a.1) + 7 * u.1 * y.1 =
              ((u.1 ^^^ c.1) * (y.1 ^^^ a.1) + 7 * u.1 * y.1) + 4 * (y.1 ^^^ a.1) := by ring
          rw [h4, Nat.add_mod]
          have h4mod : (4 * (y.1 ^^^ a.1)) % 8 =
              (if (y.1 ^^^ a.1) % 2 == 1 then 4 else 0) % 8 := by
            cases hpar : ((y.1 ^^^ a.1) % 2 == 1)
            · simp only [beq_eq_false_iff_ne] at hpar; simp; omega
            · simp only [beq_iff_eq] at hpar; simp; omega
          rw [h4mod]
          conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
        have hpow : omega8 ^ qft3Phase a.1 (c.1 + 4) u.1 y.1 =
            (signVal ((y.1 ^^^ a.1) % 2 == 1) : ℂ) * omega8 ^ qft3Phase a.1 c.1 u.1 y.1 := by
          rw [hph]
          have hmod : ∀ n : ℕ, omega8 ^ (n % 8) = omega8 ^ n := fun n => by
            conv_rhs => rw [← Nat.div_add_mod n 8]
            rw [pow_add, pow_mul, omega8_pow_eight, one_pow, one_mul]
          rw [hmod, pow_add]
          cases hya : ((y.1 ^^^ a.1) % 2 == 1) <;> simp [omega8_pow_four, mul_comm]
        have hsign : (signVal ((y.1 ^^^ a.1) % 2 == 1) : ℂ) *
            (signVal (natToBits 3 b.1 ⬝ᵥ natToBits 3 y.1 +
              natToBits 3 d.1 ⬝ᵥ natToBits 3 u.1) : ℂ) =
            (signVal (a.1 % 2 == 1) : ℂ) *
              (signVal (natToBits 3 (b.1 ^^^ 1) ⬝ᵥ natToBits 3 y.1 +
                natToBits 3 d.1 ⬝ᵥ natToBits 3 u.1) : ℂ) := by
          have hdot_flip : ∀ b' y' : Fin 8,
              natToBits 3 (b'.1 ^^^ 1) ⬝ᵥ natToBits 3 y'.1 =
                ((natToBits 3 b'.1 ⬝ᵥ natToBits 3 y'.1) ^^ (y'.1 % 2 == 1)) := by decide
          have hya_mod : ∀ (a' y' : Fin 8),
              ((y'.1 ^^^ a'.1) % 2 == 1) = ((y'.1 % 2 == 1) ^^ (a'.1 % 2 == 1)) := by decide
          have hb : (((y.1 ^^^ a.1) % 2 == 1) ^^
                (natToBits 3 b.1 ⬝ᵥ natToBits 3 y.1 + natToBits 3 d.1 ⬝ᵥ natToBits 3 u.1)) =
              ((a.1 % 2 == 1) ^^
                (natToBits 3 (b.1 ^^^ 1) ⬝ᵥ natToBits 3 y.1 +
                  natToBits 3 d.1 ⬝ᵥ natToBits 3 u.1)) := by
            rw [hdot_flip b y, hya_mod a y, bool_add_eq12, bool_add_eq12]
            cases (y.1 % 2 == 1) <;> cases (a.1 % 2 == 1) <;>
              cases (natToBits 3 b.1 ⬝ᵥ natToBits 3 y.1) <;>
              cases (natToBits 3 d.1 ⬝ᵥ natToBits 3 u.1) <;> rfl
          have h1 : (signVal ((y.1 ^^^ a.1) % 2 == 1) : ℂ) *
              (signVal (natToBits 3 b.1 ⬝ᵥ natToBits 3 y.1 +
                natToBits 3 d.1 ⬝ᵥ natToBits 3 u.1) : ℂ) =
              (signVal (((y.1 ^^^ a.1) % 2 == 1) ^^
                (natToBits 3 b.1 ⬝ᵥ natToBits 3 y.1 +
                  natToBits 3 d.1 ⬝ᵥ natToBits 3 u.1)) : ℂ) := by
            exact_mod_cast (signVal_xor _ _).symm
          have h2 : (signVal (a.1 % 2 == 1) : ℂ) *
              (signVal (natToBits 3 (b.1 ^^^ 1) ⬝ᵥ natToBits 3 y.1 +
                natToBits 3 d.1 ⬝ᵥ natToBits 3 u.1) : ℂ) =
              (signVal ((a.1 % 2 == 1) ^^
                (natToBits 3 (b.1 ^^^ 1) ⬝ᵥ natToBits 3 y.1 +
                  natToBits 3 d.1 ⬝ᵥ natToBits 3 u.1)) : ℂ) := by
            exact_mod_cast (signVal_xor _ _).symm
          rw [h1, h2, hb]
        rw [hpow, mul_assoc, mul_comm (omega8 ^ _), ← mul_assoc, hsign]; ring
      simp_rw [hfactor, ← Finset.mul_sum]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_signVal, one_mul]
      rfl
    simp only [acVal]
    let eb : Fin 8 ≃ Fin 8 :=
      { toFun := xor1Fin8
        invFun := xor1Fin8
        left_inv := fun b => by fin_cases b <;> rfl
        right_inv := fun b => by fin_cases b <;> rfl }
    refine Fintype.sum_equiv eb _ _ fun b => Finset.sum_congr rfl fun d _ => ?_
    rw [hrel b d]; rfl
  -- Step 4: collapse `8 × 8` to `4 * (4 × 4)` and evaluate via `qft3Total4x4_eq`.
  have hsum8 : ∀ f : Fin 8 → ℝ,
      ∑ i : Fin 8, f i =
        ∑ i : Fin 4, (f ⟨i.1, by omega⟩ + f ⟨i.1 + 4, by omega⟩) := by
    intro f; simp [Fin.sum_univ_eight, Fin.sum_univ_four]; ring
  have hfold : (∑ a : Fin 8, ∑ c : Fin 8, acVal a c) =
      4 * ((qft3Total4x4.1 : ℝ) + (qft3Total4x4.2 : ℝ) * Real.sqrt 2) := by
    have hrow : ∀ a : Fin 8, ∑ c : Fin 8, acVal a c =
        2 * ∑ c : Fin 4, acVal a ⟨c.1, by omega⟩ := by
      intro a
      rw [hsum8, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hper_c a c]; ring
    simp_rw [hrow, ← Finset.mul_sum]
    rw [hsum8]
    have houter : (∑ a : Fin 4,
        ((∑ c : Fin 4, acVal ⟨a.1, by omega⟩ ⟨c.1, by omega⟩) +
          ∑ c : Fin 4, acVal ⟨a.1 + 4, by omega⟩ ⟨c.1, by omega⟩)) =
        2 * ∑ a : Fin 4, ∑ c : Fin 4, acVal ⟨a.1, by omega⟩ ⟨c.1, by omega⟩ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hs : ∑ c : Fin 4, acVal ⟨a.1 + 4, by omega⟩ ⟨c.1, by omega⟩ =
          ∑ c : Fin 4, acVal ⟨a.1, by omega⟩ ⟨c.1, by omega⟩ :=
        Finset.sum_congr rfl fun c _ => hper_a a c
      rw [hs]; ring
    rw [houter]
    have h4x4 : ∀ a c : Fin 4,
        acVal ⟨a.1, by omega⟩ ⟨c.1, by omega⟩ =
          ((qft3ACSum a.1 c.1).1 : ℝ) + ((qft3ACSum a.1 c.1).2 : ℝ) * Real.sqrt 2 := fun a c =>
      sum_norm4_vec8_2D ((qft3Grid a.1 c.1).wht2D)
    simp_rw [h4x4]
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).1 = 3 from rfl, qft3Total4x4, pairAdd, Int.cast_add]
    ring
  rw [hsum_eq]
  change (2 ^ (3 + 3) : ℝ)⁻¹ * ((64 ^ 4 : ℝ)⁻¹ * ∑ a : Fin 8, ∑ c : Fin 8, acVal a c) = 29 / 128
  rw [hfold, qft3Total4x4_eq]
  norm_num

/-- Exact 2-stabilizer Rényi entropy of the Choi state of `QFT_3`:
`M_2(|Φ_{QFT_3}⟩) = 7 - log_2 29`. -/
theorem stabilizerRenyiEntropy_two_choi_qft3 :
    stabilizerRenyiEntropy 2 (choiState (qftGate 3)) = 7 - Real.logb 2 29 := by
  rw [stabilizerRenyiEntropy_two_eq, pauliMoment_two_choi_qft3,
    Real.logb_div (by norm_num) (by norm_num),
    show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  norm_num

/-- **Concrete `T`-count lower bound for `QFT_3` (`main.tex:636`)**:
applying Corollary `cor:M2U_Tlowerbound` to `|Φ_{QFT_3}⟩` gives `t(QFT_3) ≥ 6`. -/
theorem tCount_qft3_ge_six : (6 : ℕ∞) ≤ tCount (qftGate 3) := by
  have hgt5 : (5 : ℝ) <
      stabilizerRenyiEntropy 2 (choiState (qftGate 3)) / (2 - Real.logb 2 3) := by
    rw [stabilizerRenyiEntropy_two_choi_qft3]
    have hdenom : 0 < 2 - Real.logb 2 3 := by
      have hlog3 : Real.logb 2 3 < 2 := by
        have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3)
          (by norm_num : (3 : ℝ) < 2 ^ (2 : ℕ))
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
      linarith
    rw [lt_div_iff₀ hdenom]
    -- `5 * (2 - log_2 3) < 7 - log_2 29 ↔ log_2 (29 * 8) < log_2 (3 ^ 5) ↔ 232 < 243`!
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 29 * 8) (by norm_num : (29 * 8 : ℝ) < 3 ^ (5 : ℕ))
    rw [Real.logb_mul (by norm_num) (by norm_num),
      show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at hlog
    norm_num at hlog
    linarith
  rw [le_tCount_iff]
  intro k hk
  have hbd := le_trans (cor_M2U_Tlowerbound_of_decomp hk).1 (cor_M2U_Tlowerbound_of_decomp hk).2
  have h5lt : (5 : ℝ) < (k : ℝ) := lt_of_lt_of_le hgt5 hbd
  have hk6 : 6 ≤ k := by
    have : 5 < k := by exact_mod_cast h5lt
    omega
  exact_mod_cast hk6

end Papers.arxiv_2409_06659
