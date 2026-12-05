module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Pérez-Salinas, Mahtab Yaghubi Rad,
   Alice Barthe, Vedran Dunjko, "Universal approximation of continuous functions with minimal
   quantum circuits", arXiv:2411.19152, https://arxiv.org/abs/2411.19152, DOI:
   https://doi.org/10.1103/t49h-jmty. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19152.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multivariate Multi-Qubit Fixed-Encoding Bernstein Circuit (Theorem A5)

This module proves **Theorem A5** (`th.dru_multi_fixed`, `main.tex:604-606`, adapted from
Yu et al. 2024): there exists an explicit sequence of unitary quantum circuits
`bernsteinCircuit m L θ₁ θ₂ x` acting on `bernsteinQubits m L = m * ⌈log₂(L + 1)⌉ + 1` qubits
(`O(m log L)`), with `bernsteinParamCount m L = 2 * (L + 1)^m` trainable parameters (`O(m L^m)`)
and structured gate depth `bernsteinDepthBound m L = 2 * bernsteinQubits m L * (L + 1)^m`
(`O(m L^m log L)`), whose output function family `h_L(x) = ⟨0| W_L(x, θ) |0⟩` is uniformly
universal for all continuous `f : [0, 1]^m → ℂ` satisfying `|f(x)|² ≤ 1`.

## Construction

1. Given `x : Cube m`, the real unit vector `ψ_k(x) = ∏_{j=1}^m √(bernstein L (k j) (x j))`
   (`k : Fin m → Fin (L + 1)`) is prepared from `|0⟩` by an explicit real Householder unitary
   `U_prep(x) ∈ U((L + 1)^m)` (tensor-extended by `I₂` to `U_enc(x)` on `2 (L + 1)^m` states).
2. A block-diagonal `2×2` `SU(2)` controlled-rotation layer
   `U_param(θ₁, θ₂) = ⨁_k (rotZ (θ₁ k) * rotY (θ₂ k))` encodes arbitrary unit-disk coefficients
   `e^{i θ₁ k} cos (θ₂ k)` using `2 * (L + 1)^m` real parameters.
3. Embedding `U_enc(x)ᴴ * U_param(θ₁, θ₂) * U_enc(x)` into `2 ^ bernsteinQubits m L` dimensions
   via `padWithIdentity` yields a unitary quantum circuit whose `(0, 0)` entry equals the
   multivariate Bernstein polynomial `∑_k (∏_j bernstein L (k j) (x j)) * (e^{i θ₁ k} cos (θ₂ k))`.
4. Strict monotonicity in `L` follows from exact multivariate Bernstein degree elevation, and
   uniform convergence follows from Mathlib's `bernstein.probability` and `bernstein.variance`.
-/

public section

open scoped BigOperators ComplexConjugate Topology Matrix
open Complex

namespace Papers.arxiv_2411_19152

/-! ### Resource Counts and Explicit Big-O Bounds -/

/-- Number of qubits `m * ⌈log₂(L + 1)⌉ + 1` used by `bernsteinCircuit m L`. -/
def bernsteinQubits (m L : ℕ) : ℕ :=
  m * Nat.clog 2 (L + 1) + 1

/-- Number of real trainable parameters `2 * (L + 1)^m` in `bernsteinCircuit m L`. -/
def bernsteinParamCount (m L : ℕ) : ℕ :=
  2 * (L + 1) ^ m

/-- Structured multi-controlled-gate depth `2 * bernsteinQubits m L * (L + 1)^m` of
`bernsteinCircuit m L`. -/
def bernsteinDepthBound (m L : ℕ) : ℕ :=
  2 * bernsteinQubits m L * (L + 1) ^ m

/-- The working space `2 * (L + 1)^m` embeds into `2 ^ bernsteinQubits m L`. -/
theorem two_mul_pow_le_two_pow_bernsteinQubits (m L : ℕ) :
    2 * (L + 1) ^ m ≤ 2 ^ bernsteinQubits m L := by
  have hclog : L + 1 ≤ 2 ^ Nat.clog 2 (L + 1) := Nat.le_pow_clog (by norm_num : 1 < 2) (L + 1)
  have hpow : (L + 1) ^ m ≤ 2 ^ (m * Nat.clog 2 (L + 1)) := by
    calc (L + 1) ^ m
        ≤ (2 ^ Nat.clog 2 (L + 1)) ^ m := Nat.pow_le_pow_left hclog m
      _ = 2 ^ (Nat.clog 2 (L + 1) * m) := (pow_mul 2 _ m).symm
      _ = 2 ^ (m * Nat.clog 2 (L + 1)) := by rw [mul_comm]
  calc 2 * (L + 1) ^ m
      ≤ 2 * 2 ^ (m * Nat.clog 2 (L + 1)) := Nat.mul_le_mul_left 2 hpow
    _ = 2 ^ (m * Nat.clog 2 (L + 1) + 1) := by rw [pow_succ, mul_comm]

/-- Explicit `O(m log L)` qubit scaling for `m ≥ 1` and `L ≥ 2`. -/
theorem bernsteinQubits_le_bigO {m L : ℕ} (hm : 1 ≤ m) (hL : 2 ≤ L) :
    (bernsteinQubits m L : ℝ) ≤ 6 * (m : ℝ) * Real.log (L : ℝ) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : Real.exp (1 : ℝ) < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h := Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) hexp
    rwa [Real.log_exp] at h
  have hlogL : (1 / 2 : ℝ) ≤ Real.log (L : ℝ) := by
    have h2L : (2 : ℝ) ≤ L := by exact_mod_cast hL
    exact hlog2.trans (Real.log_le_log (by norm_num) h2L)
  have hclog_le : (Nat.clog 2 (L + 1) : ℝ) ≤ 4 * Real.log (L : ℝ) := by
    by_cases hc : Nat.clog 2 (L + 1) = 0
    · simp only [hc, Nat.cast_zero]; linarith
    · have hpred_lt : 2 ^ (Nat.clog 2 (L + 1) - 1) < L + 1 := by
        have hlt : Nat.clog 2 (L + 1) - 1 < Nat.clog 2 (L + 1) := Nat.sub_lt (Nat.pos_of_ne_zero hc)
          zero_lt_one
        exact (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp hlt
      have hpred_le : (2 : ℝ) ^ (Nat.clog 2 (L + 1) - 1) ≤ (L : ℝ) := by
        have : 2 ^ (Nat.clog 2 (L + 1) - 1) ≤ L := Nat.lt_succ_iff.mp hpred_lt
        exact_mod_cast this
      have hlog_le : ((Nat.clog 2 (L + 1) - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (L : ℝ) := by
        have h := Real.log_le_log (by positivity) hpred_le
        rwa [Real.log_pow] at h
      have hsub : ((Nat.clog 2 (L + 1) - 1 : ℕ) : ℝ) = (Nat.clog 2 (L + 1) : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hc), Nat.cast_one]
      rw [hsub] at hlog_le
      nlinarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  simp only [bernsteinQubits, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  nlinarith

/-- Explicit `O(m L^m)` parameter scaling for `1 ≤ m ≤ L`. -/
theorem bernsteinParamCount_le_bigO {m L : ℕ} (hm : 1 ≤ m) (hml : m ≤ L) :
    (bernsteinParamCount m L : ℝ) ≤ 6 * (m : ℝ) * (L : ℝ) ^ m := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast lt_of_lt_of_le hm hml
  have hratio : ((L : ℝ) + 1) / (L : ℝ) ≤ Real.exp (1 / (L : ℝ)) := by
    have h := Real.add_one_le_exp (1 / (L : ℝ))
    have heq : 1 / (L : ℝ) + 1 = ((L : ℝ) + 1) / (L : ℝ) := by
      field_simp [hLpos.ne']
      ring
    linarith
  have hpow : (((L : ℝ) + 1) / (L : ℝ)) ^ m ≤ 3 := by
    calc (((L : ℝ) + 1) / (L : ℝ)) ^ m
        ≤ (Real.exp (1 / (L : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) hratio m
      _ = Real.exp ((m : ℝ) / (L : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp 1 := by
          refine Real.exp_le_exp.mpr ((div_le_one hLpos).mpr ?_)
          exact_mod_cast hml
      _ ≤ 3 := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
  have hLm : ((L + 1 : ℕ) : ℝ) ^ m ≤ 3 * (L : ℝ) ^ m := by
    have hrew : ((L + 1 : ℕ) : ℝ) ^ m = (((L : ℝ) + 1) / (L : ℝ)) ^ m * (L : ℝ) ^ m := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero m hLpos.ne')]
      push_cast
      rfl
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  simp only [bernsteinParamCount, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  nlinarith [pow_nonneg hLpos.le m]

/-- Explicit `O(m L^m log L)` depth scaling for `1 ≤ m ≤ L` and `2 ≤ L`. -/
theorem bernsteinDepthBound_le_bigO {m L : ℕ} (hm : 1 ≤ m) (hml : m ≤ L) (hL : 2 ≤ L) :
    (bernsteinDepthBound m L : ℝ) ≤ 36 * (m : ℝ) * (L : ℝ) ^ m * Real.log (L : ℝ) := by
  have hq := bernsteinQubits_le_bigO hm hL
  have hp := bernsteinParamCount_le_bigO hm hml
  have hLpos : (0 : ℝ) < L := by exact_mod_cast lt_of_lt_of_le hm hml
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hLm : ((L + 1 : ℕ) : ℝ) ^ m ≤ 3 * (L : ℝ) ^ m := by
    have hratio : ((L : ℝ) + 1) / (L : ℝ) ≤ Real.exp (1 / (L : ℝ)) := by
      have h := Real.add_one_le_exp (1 / (L : ℝ))
      have heq : 1 / (L : ℝ) + 1 = ((L : ℝ) + 1) / (L : ℝ) := by
        field_simp [hLpos.ne']
        ring
      linarith
    have hpow : (((L : ℝ) + 1) / (L : ℝ)) ^ m ≤ 3 := by
      calc (((L : ℝ) + 1) / (L : ℝ)) ^ m
          ≤ (Real.exp (1 / (L : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) hratio m
        _ = Real.exp ((m : ℝ) / (L : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp 1 := Real.exp_le_exp.mpr ((div_le_one hLpos).mpr (by exact_mod_cast hml))
        _ ≤ 3 := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
    have hrew : ((L + 1 : ℕ) : ℝ) ^ m = (((L : ℝ) + 1) / (L : ℝ)) ^ m * (L : ℝ) ^ m := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero m hLpos.ne')]
      push_cast
      rfl
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  simp only [bernsteinDepthBound, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one]
  have hmul : (bernsteinQubits m L : ℝ) * ((L : ℝ) + 1) ^ m ≤
      (6 * (m : ℝ) * Real.log (L : ℝ)) * (3 * (L : ℝ) ^ m) := by
    refine mul_le_mul hq ?_ (by positivity) (by positivity)
    simpa [Nat.cast_add, Nat.cast_one] using hLm
  nlinarith

/-! ### Explicit Householder Unitary State Preparation and Circuit Definition -/

/-- Real Householder reflection unitary `H(v) ∈ U(N)` mapping `|0⟩ ↦ v` for any unit vector
`v : Fin N → ℝ` (`∑ i, v i ^ 2 = 1`). -/
private noncomputable def householderPrep {N : ℕ} [NeZero N] (v : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  if v 0 = 1 then 1
  else
    let u : Fin N → ℝ := fun i ↦ v i - (if i = 0 then 1 else 0)
    Matrix.of (fun i j : Fin N ↦
      (if i = j then (1 : ℂ) else 0) - (((u i * u j) / (1 - v 0) : ℝ) : ℂ))

private lemma householderPrep_mem_unitaryGroup {N : ℕ} [NeZero N] {v : Fin N → ℝ}
    (hv : ∑ i : Fin N, v i ^ 2 = 1) :
    householderPrep v ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  by_cases hv0 : v 0 = 1
  · simp [householderPrep, hv0]
  · have hv0_lt : v 0 < 1 := by
      have hsq : v 0 ^ 2 ≤ 1 := by
        rw [← hv]
        exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ (0 : Fin N))
      rcases lt_or_eq_of_le (show v 0 ≤ 1 by nlinarith) with hlt | heq
      · exact hlt
      · exact absurd heq hv0
    have hden : 1 - v 0 ≠ 0 := by linarith
    let u : Fin N → ℝ := fun i ↦ v i - (if i = 0 then 1 else 0)
    have hu_sq : ∑ k : Fin N, u k ^ 2 = 2 * (1 - v 0) := by
      have hterm : ∀ k : Fin N, u k ^ 2 =
          v k ^ 2 - (if k = 0 then 2 * v 0 - 1 else 0) := fun k ↦ by
        dsimp only [u]
        split_ifs with hk
        · subst hk; ring
        · ring
      simp_rw [hterm]
      simp only [Finset.sum_sub_distrib, hv, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    have hH_conj : (householderPrep v)ᴴ = householderPrep v := by
      ext r c
      simp only [householderPrep, hv0, ↓reduceIte, Matrix.conjTranspose_apply, Matrix.of_apply,
        Complex.star_def, map_sub, apply_ite conj, map_one, map_zero, Complex.conj_ofReal,
        eq_comm (a := c) (b := r)]
      congr 2
      ring
    rw [Matrix.star_eq_conjTranspose, hH_conj]
    simp only [householderPrep, hv0, ↓reduceIte, Matrix.mul_apply, Matrix.of_apply,
      Matrix.one_apply]
    change ∑ k : Fin N,
        ((if i = k then (1 : ℂ) else 0) - (((u i * u k) / (1 - v 0) : ℝ) : ℂ)) *
        ((if k = j then (1 : ℂ) else 0) - (((u k * u j) / (1 - v 0) : ℝ) : ℂ)) =
      if i = j then (1 : ℂ) else 0
    have hsum_expand : ∑ k : Fin N,
        ((if i = k then (1 : ℂ) else 0) - (((u i * u k) / (1 - v 0) : ℝ) : ℂ)) *
        ((if k = j then (1 : ℂ) else 0) - (((u k * u j) / (1 - v 0) : ℝ) : ℂ)) =
        (if i = j then (1 : ℂ) else 0) - (((u i * u j) / (1 - v 0) : ℝ) : ℂ) -
        (((u i * u j) / (1 - v 0) : ℝ) : ℂ) +
        ((((∑ k : Fin N, u k ^ 2) * (u i * u j) / (1 - v 0) ^ 2 : ℝ)) : ℂ) := by
      have hterm : ∀ k : Fin N,
          ((if i = k then (1 : ℂ) else 0) - (((u i * u k) / (1 - v 0) : ℝ) : ℂ)) *
          ((if k = j then (1 : ℂ) else 0) - (((u k * u j) / (1 - v 0) : ℝ) : ℂ)) =
          (if i = k then (if k = j then (1 : ℂ) else 0) else 0) -
          (if i = k then (((u k * u j) / (1 - v 0) : ℝ) : ℂ) else 0) -
          (if k = j then (((u i * u k) / (1 - v 0) : ℝ) : ℂ) else 0) +
          ((((u k ^ 2) * (u i * u j) / (1 - v 0) ^ 2 : ℝ)) : ℂ) := fun k ↦ by
        have hdenC : (1 : ℂ) - (v 0 : ℂ) ≠ 0 := by exact_mod_cast hden
        split_ifs <;> (push_cast; field_simp [hdenC]; ring)
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      congr 1
      rw [← Complex.ofReal_sum]
      congr 1
      rw [← Finset.sum_div, ← Finset.sum_mul]
    rw [hsum_expand, hu_sq]
    have hcancel : 2 * (1 - v 0) * (u i * u j) / (1 - v 0) ^ 2 =
        2 * ((u i * u j) / (1 - v 0)) := by
      field_simp [hden]
    rw [hcancel]
    push_cast
    ring

private lemma householderPrep_apply_zero {N : ℕ} [NeZero N] {v : Fin N → ℝ}
    (hv : ∑ i : Fin N, v i ^ 2 = 1) (i : Fin N) :
    householderPrep v i 0 = (v i : ℂ) := by
  by_cases hv0 : v 0 = 1
  · simp only [householderPrep, hv0, ↓reduceIte, Matrix.one_apply]
    by_cases hi : i = 0
    · subst hi; simp [hv0]
    · simp only [hi, ↓reduceIte]
      have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin N), v k ^ 2 = 0 := by
        have h := Finset.add_sum_erase Finset.univ (fun k : Fin N ↦ v k ^ 2) (Finset.mem_univ 0)
        rw [hv, hv0, one_pow] at h
        linarith
      have hvi_sq : v i ^ 2 = 0 := by
        have hle : v i ^ 2 ≤ ∑ k ∈ Finset.univ.erase (0 : Fin N), v k ^ 2 :=
          Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k))
            (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
        linarith [sq_nonneg (v i)]
      have hvi : v i = 0 := sq_eq_zero_iff.mp hvi_sq
      simp [hvi]
  · have hden : 1 - v 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hv0)
    simp only [householderPrep, hv0, ↓reduceIte, Matrix.of_apply]
    have hcalc : (if i = 0 then (1 : ℝ) else 0) -
        ((v i - if i = 0 then 1 else 0) * (v 0 - 1) / (1 - v 0)) = v i := by
      have hquot : (v 0 - 1) / (1 - v 0) = -1 := by
        field_simp [hden]
        ring
      rw [mul_div_assoc, hquot]
      ring
    have hcast : (if i = 0 then (1 : ℂ) else 0) -
        ((((v i - if i = 0 then 1 else 0) * (v 0 - 1)) / (1 - v 0) : ℝ) : ℂ) =
        (((if i = 0 then (1 : ℝ) else 0) -
          ((v i - if i = 0 then 1 else 0) * (v 0 - 1) / (1 - v 0)) : ℝ) : ℂ) := by
      split_ifs <;> push_cast <;> ring
    rw [hcast, hcalc]

/-- Canonical bijection between multi-indices `(Fin m → Fin (L + 1))` and `Fin ((L + 1) ^ m)`. -/
private noncomputable def bernsteinIdxEquiv (m L : ℕ) :
    (Fin m → Fin (L + 1)) ≃ Fin ((L + 1) ^ m) :=
  (Fintype.equivFin (Fin m → Fin (L + 1))).trans
    (finCongr (by simp [Fintype.card_pi, Fintype.card_fin]))

/-- Unit amplitude vector `ψ_i(x) = ∏_j √(bernstein L (k_i j) (x j))` for `x : Cube m`. -/
private noncomputable def bernsteinAmpVec (m L : ℕ) (x : Cube m) : Fin ((L + 1) ^ m) → ℝ :=
  fun i ↦ ∏ j : Fin m, Real.sqrt (bernstein L ((bernsteinIdxEquiv m L).symm i j) ⟨x.1 j, x.2 j⟩)

private lemma bernsteinAmpVec_sq_sum (m L : ℕ) (x : Cube m) :
    ∑ i : Fin ((L + 1) ^ m), bernsteinAmpVec m L x i ^ 2 = 1 := by
  rw [← Equiv.sum_comp (bernsteinIdxEquiv m L)]
  have hterm : ∀ k : Fin m → Fin (L + 1),
      bernsteinAmpVec m L x (bernsteinIdxEquiv m L k) ^ 2 =
        ∏ j : Fin m, bernstein L (k j) ⟨x.1 j, x.2 j⟩ := fun k ↦ by
    simp only [bernsteinAmpVec, Equiv.symm_apply_apply]
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ ↦ Real.sq_sqrt bernstein_nonneg
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun j (r : Fin (L + 1)) ↦ bernstein L r ⟨x.1 j, x.2 j⟩)]
  exact Finset.prod_eq_one fun j _ ↦ bernstein.probability L ⟨x.1 j, x.2 j⟩

/-- Core `2 (L + 1)^m × 2 (L + 1)^m` unitary matrix `U_enc(x)ᴴ * U_param(θ₁, θ₂) * U_enc(x)`
before padding to `2 ^ bernsteinQubits m L` dimensions. -/
private noncomputable def bernsteinCoreCircuit (m L : ℕ)
    (θ₁ θ₂ : (Fin m → Fin (L + 1)) → ℝ) (x : Cube m) :
    Matrix (Fin (2 * (L + 1) ^ m)) (Fin (2 * (L + 1) ^ m)) ℂ :=
  have : NeZero ((L + 1) ^ m) := ⟨pow_ne_zero m (Nat.succ_ne_zero L)⟩
  let N := (L + 1) ^ m
  let Uprep : Matrix (Fin N) (Fin N) ℂ := householderPrep (bernsteinAmpVec m L x)
  let Uenc : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
    Matrix.of (fun r c : Fin (2 * N) ↦
      if r.1 % 2 = c.1 % 2 then
        Uprep ⟨r.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
          ⟨c.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
      else 0)
  let Uparam : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
    Matrix.of (fun r c : Fin (2 * N) ↦
      if r.1 / 2 = c.1 / 2 then
        let k := (bernsteinIdxEquiv m L).symm ⟨r.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
        (rotZ (θ₁ k) * rotY (θ₂ k)) ⟨r.1 % 2, Nat.mod_lt _ (by norm_num)⟩
          ⟨c.1 % 2, Nat.mod_lt _ (by norm_num)⟩
      else 0)
  Uencᴴ * Uparam * Uenc

private lemma bernsteinCoreCircuit_mem_unitaryGroup (m L : ℕ)
    (θ₁ θ₂ : (Fin m → Fin (L + 1)) → ℝ) (x : Cube m) :
    bernsteinCoreCircuit m L θ₁ θ₂ x ∈ Matrix.unitaryGroup (Fin (2 * (L + 1) ^ m)) ℂ := by
  have hNpos : 0 < (L + 1) ^ m := pow_pos (Nat.succ_pos L) m
  have : NeZero ((L + 1) ^ m) := ⟨hNpos.ne'⟩
  let N := (L + 1) ^ m
  let e : Fin N × Fin 2 ≃ Fin (2 * N) :=
    { toFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩
      invFun := fun i ↦ (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
      left_inv := fun ⟨a, b⟩ ↦ by ext <;> simp <;> omega
      right_inv := fun i ↦ by ext; simp; omega }
  let Uprep : Matrix (Fin N) (Fin N) ℂ := householderPrep (bernsteinAmpVec m L x)
  have hUp : Uprep ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    householderPrep_mem_unitaryGroup (bernsteinAmpVec_sq_sum m L x)
  have hUp_mul : Uprep * Uprepᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hUp
  let Uenc : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
    Matrix.of (fun r c : Fin (2 * N) ↦
      if r.1 % 2 = c.1 % 2 then
        Uprep ⟨r.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
          ⟨c.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
      else 0)
  let Uparam : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
    Matrix.of (fun r c : Fin (2 * N) ↦
      if r.1 / 2 = c.1 / 2 then
        let k := (bernsteinIdxEquiv m L).symm ⟨r.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
        (rotZ (θ₁ k) * rotY (θ₂ k)) ⟨r.1 % 2, Nat.mod_lt _ (by norm_num)⟩
          ⟨c.1 % 2, Nat.mod_lt _ (by norm_num)⟩
      else 0)
  have hUenc_mem : Uenc ∈ Matrix.unitaryGroup (Fin (2 * N)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext r c
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hterm : ∀ (a : Fin N) (b : Fin 2),
        Uenc r (e (a, b)) * Uencᴴ (e (a, b)) c =
          (if r.1 % 2 = b.1 ∧ c.1 % 2 = b.1 then
            Uprep ⟨r.1 / 2, by omega⟩ a * Uprepᴴ a ⟨c.1 / 2, by omega⟩
          else 0) := fun a b ↦ by
      have hdiv : (2 * a.1 + b.1) / 2 = a.1 := by omega
      have hmod : (2 * a.1 + b.1) % 2 = b.1 := by omega
      simp only [Uenc, e, Equiv.coe_fn_mk, Matrix.conjTranspose_apply, Matrix.of_apply,
        hdiv, hmod]
      by_cases hr : r.1 % 2 = b.1 <;> by_cases hc : c.1 % 2 = b.1
      · simp [hr, hc, Fin.eta]
      · simp [hr, hc]
      · simp [hr, hc]
      · simp [hr, hc]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    by_cases hmod : r.1 % 2 = c.1 % 2
    · rw [Finset.sum_eq_single (⟨r.1 % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2)]
      · have hsum_eq : ∑ a : Fin N,
            (if r.1 % 2 = r.1 % 2 ∧ c.1 % 2 = r.1 % 2 then
              Uprep ⟨r.1 / 2, by omega⟩ a * Uprepᴴ a ⟨c.1 / 2, by omega⟩ else 0) =
            (Uprep * Uprepᴴ) ⟨r.1 / 2, by omega⟩ ⟨c.1 / 2, by omega⟩ := by
          simp only [hmod, and_self, ↓reduceIte, Matrix.mul_apply]
        rw [hsum_eq, hUp_mul, Matrix.one_apply, Matrix.one_apply]
        have hiff : (⟨r.1 / 2, by omega⟩ : Fin N) = ⟨c.1 / 2, by omega⟩ ↔ r = c := by
          constructor
          · intro h; apply Fin.ext; have := congr_arg Fin.val h; dsimp at this; omega
          · intro h; subst h; rfl
        simp [hiff]
      · intro b _ hb
        have hne : r.1 % 2 ≠ b.1 := fun heq ↦ hb (Fin.ext heq.symm)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · have hne_rc : r ≠ c := fun h ↦ hmod (by rw [h])
      rw [Matrix.one_apply_ne hne_rc]
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
      have hnot : ¬ (r.1 % 2 = b.1 ∧ c.1 % 2 = b.1) := fun ⟨h1, h2⟩ ↦ hmod (h1.trans h2.symm)
      simp [hnot]
  have hUparam_mem : Uparam ∈ Matrix.unitaryGroup (Fin (2 * N)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext r c
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hterm : ∀ (a : Fin N) (b : Fin 2),
        Uparam r (e (a, b)) * Uparamᴴ (e (a, b)) c =
          (if r.1 / 2 = a.1 ∧ c.1 / 2 = a.1 then
            let k := (bernsteinIdxEquiv m L).symm a
            (rotZ (θ₁ k) * rotY (θ₂ k)) ⟨r.1 % 2, by omega⟩ b *
              (rotZ (θ₁ k) * rotY (θ₂ k))ᴴ b ⟨c.1 % 2, by omega⟩
          else 0) := fun a b ↦ by
      have hdiv : (2 * a.1 + b.1) / 2 = a.1 := by omega
      have hmod : (2 * a.1 + b.1) % 2 = b.1 := by omega
      simp only [Uparam, e, Equiv.coe_fn_mk, Matrix.conjTranspose_apply, Matrix.of_apply,
        hdiv, hmod]
      by_cases hr : r.1 / 2 = a.1 <;> by_cases hc : c.1 / 2 = a.1
      · have hca : (⟨c.1 / 2, by omega⟩ : Fin N) = a := Fin.ext hc
        have hca_eq : a.1 = c.1 / 2 := hc.symm
        simp only [hr, hca_eq, ↓reduceIte, and_self, hca, Fin.eta]
      · simp [hr, hc]
      · simp [hr, hc]
      · simp [hr, hc]
    simp_rw [hterm]
    by_cases hdiv : r.1 / 2 = c.1 / 2
    · rw [Finset.sum_eq_single (⟨r.1 / 2, by omega⟩ : Fin N)]
      · let k := (bernsteinIdxEquiv m L).symm ⟨r.1 / 2, by omega⟩
        have hM_u : rotZ (θ₁ k) * rotY (θ₂ k) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
          (Matrix.mem_specialUnitaryGroup_iff.mp
            (mul_mem (rotZ_mem_specialUnitaryGroup _) (rotY_mem_specialUnitaryGroup _))).1
        have hM_mul : (rotZ (θ₁ k) * rotY (θ₂ k)) * (rotZ (θ₁ k) * rotY (θ₂ k))ᴴ = 1 := by
          rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hM_u
        have hsum_eq : ∑ b : Fin 2,
            (if r.1 / 2 = r.1 / 2 ∧ c.1 / 2 = r.1 / 2 then
              (rotZ (θ₁ k) * rotY (θ₂ k)) ⟨r.1 % 2, by omega⟩ b *
                (rotZ (θ₁ k) * rotY (θ₂ k))ᴴ b ⟨c.1 % 2, by omega⟩ else 0) =
            ((rotZ (θ₁ k) * rotY (θ₂ k)) * (rotZ (θ₁ k) * rotY (θ₂ k))ᴴ)
              ⟨r.1 % 2, by omega⟩ ⟨c.1 % 2, by omega⟩ := by
          simp only [hdiv, and_self, ↓reduceIte, Matrix.mul_apply]
        rw [hsum_eq, hM_mul, Matrix.one_apply, Matrix.one_apply]
        have hiff : (⟨r.1 % 2, by omega⟩ : Fin 2) = ⟨c.1 % 2, by omega⟩ ↔ r = c := by
          constructor
          · intro h; apply Fin.ext; have := congr_arg Fin.val h; dsimp at this; omega
          · intro h; subst h; rfl
        simp [hiff]
      · intro a _ ha
        have hne : r.1 / 2 ≠ a.1 := fun heq ↦ ha (Fin.ext heq.symm)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · have hne_rc : r ≠ c := fun h ↦ hdiv (by rw [h])
      rw [Matrix.one_apply_ne hne_rc]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have hnot : ¬ (r.1 / 2 = a.1 ∧ c.1 / 2 = a.1) := fun ⟨h1, h2⟩ ↦ hdiv (h1.trans h2.symm)
      simp [hnot]
  have hUenc_star : Uencᴴ ∈ Matrix.unitaryGroup (Fin (2 * N)) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hUenc_mem
  exact mul_mem (mul_mem hUenc_star hUparam_mem) hUenc_mem

/-- Multi-qubit fixed-encoding Bernstein circuit `W_L(x, θ)` on `bernsteinQubits m L` qubits
(`th.dru_multi_fixed`, `main.tex:604-606`). -/
noncomputable def bernsteinCircuit (m L : ℕ)
    (θ₁ θ₂ : (Fin m → Fin (L + 1)) → ℝ) (x : Cube m) :
    Matrix (Fin (2 ^ bernsteinQubits m L)) (Fin (2 ^ bernsteinQubits m L)) ℂ :=
  padWithIdentity (D := 2 ^ bernsteinQubits m L) (bernsteinCoreCircuit m L θ₁ θ₂ x)

/-- `bernsteinCircuit m L θ₁ θ₂ x` is a unitary matrix on `2 ^ bernsteinQubits m L` states. -/
theorem bernsteinCircuit_mem_unitaryGroup (m L : ℕ)
    (θ₁ θ₂ : (Fin m → Fin (L + 1)) → ℝ) (x : Cube m) :
    bernsteinCircuit m L θ₁ θ₂ x ∈ Matrix.unitaryGroup (Fin (2 ^ bernsteinQubits m L)) ℂ :=
  padWithIdentity_mem_unitaryGroup (two_mul_pow_le_two_pow_bernsteinQubits m L)
    (bernsteinCoreCircuit_mem_unitaryGroup m L θ₁ θ₂ x)

/-- Exact output amplitude of `bernsteinCircuit`:
`⟨0| W_L(x, θ) |0⟩ = ∑_k (∏_j bernstein L (k j) (x j)) * (e^{i θ₁ k} cos (θ₂ k))`. -/
theorem bernsteinCircuit_output_eq (m L : ℕ)
    (θ₁ θ₂ : (Fin m → Fin (L + 1)) → ℝ) (x : Cube m) :
    circuitOutput (bernsteinCircuit m L θ₁ θ₂ x) =
      ∑ k : Fin m → Fin (L + 1),
        ((∏ j : Fin m, bernstein L (k j) ⟨x.1 j, x.2 j⟩ : ℝ) : ℂ) *
          (Complex.exp (I * θ₁ k) * (Real.cos (θ₂ k) : ℂ)) := by
  have hNpos : 0 < (L + 1) ^ m := pow_pos (Nat.succ_pos L) m
  have : NeZero ((L + 1) ^ m) := ⟨hNpos.ne'⟩
  have : NeZero (2 * (L + 1) ^ m) := ⟨by positivity⟩
  have : NeZero (2 ^ bernsteinQubits m L) := ⟨pow_ne_zero _ two_ne_zero⟩
  rw [circuitOutput_eq, bernsteinCircuit, padWithIdentity_apply_00]
  let N := (L + 1) ^ m
  let e : Fin N × Fin 2 ≃ Fin (2 * N) :=
    { toFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩
      invFun := fun i ↦ (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
      left_inv := fun ⟨a, b⟩ ↦ by ext <;> simp <;> omega
      right_inv := fun i ↦ by ext; simp; omega }
  have hU0 : ∀ a : Fin N,
      householderPrep (bernsteinAmpVec m L x) a 0 = (bernsteinAmpVec m L x a : ℂ) :=
    householderPrep_apply_zero (bernsteinAmpVec_sq_sum m L x)
  dsimp only [bernsteinCoreCircuit]
  rw [Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hinner : ∀ (a : Fin N) (b : Fin 2),
      ((Matrix.of (fun r c : Fin (2 * N) ↦
          if r.1 % 2 = c.1 % 2 then
            householderPrep (bernsteinAmpVec m L x)
              ⟨r.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
              ⟨c.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
          else 0))ᴴ *
        Matrix.of (fun r c : Fin (2 * N) ↦
          if r.1 / 2 = c.1 / 2 then
            let k := (bernsteinIdxEquiv m L).symm ⟨r.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
            (rotZ (θ₁ k) * rotY (θ₂ k)) ⟨r.1 % 2, Nat.mod_lt _ (by norm_num)⟩
              ⟨c.1 % 2, Nat.mod_lt _ (by norm_num)⟩
          else 0)) 0 (e (a, b)) *
        Matrix.of (fun r c : Fin (2 * N) ↦
          if r.1 % 2 = c.1 % 2 then
            householderPrep (bernsteinAmpVec m L x)
              ⟨r.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
              ⟨c.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
          else 0) (e (a, b)) 0 =
      if b = 0 then
        ((bernsteinAmpVec m L x a : ℝ) ^ 2 : ℂ) *
          (Complex.exp (I * θ₁ ((bernsteinIdxEquiv m L).symm a)) *
            (Real.cos (θ₂ ((bernsteinIdxEquiv m L).symm a)) : ℂ))
      else 0 := by
    intro a b
    by_cases hb : b = 0
    · subst hb
      simp only [↓reduceIte, e, Equiv.coe_fn_mk, Fin.val_zero, add_zero, Matrix.of_apply,
        Nat.mul_mod_right, Nat.zero_mod, Nat.mul_div_right _ zero_lt_two,
        Nat.zero_div, Fin.eta]
      rw [Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single (0 : Fin 2)]
        · have h00 : (rotZ (θ₁ ((bernsteinIdxEquiv m L).symm a)) *
              rotY (θ₂ ((bernsteinIdxEquiv m L).symm a))) 0 0 =
              Complex.exp (I * θ₁ ((bernsteinIdxEquiv m L).symm a)) *
                (Real.cos (θ₂ ((bernsteinIdxEquiv m L).symm a)) : ℂ) := by
            simp [Matrix.mul_apply, Fin.sum_univ_two]
          simp only [e, Equiv.coe_fn_mk, Matrix.conjTranspose_apply, Matrix.of_apply,
            Fin.val_zero, add_zero, Nat.mul_mod_right, Nat.zero_mod,
            Nat.mul_div_right _ zero_lt_two, Nat.zero_div, ↓reduceIte, Fin.eta]
          change star (householderPrep (bernsteinAmpVec m L x) a 0) *
              (rotZ (θ₁ ((bernsteinIdxEquiv m L).symm a)) *
                rotY (θ₂ ((bernsteinIdxEquiv m L).symm a))) 0 0 *
              householderPrep (bernsteinAmpVec m L x) a 0 = _
          rw [hU0 a, h00]
          simp only [Complex.star_def, Complex.conj_ofReal]
          ring
        · intro c _ hc
          have hc1 : c.1 ≠ 0 := fun h ↦ hc (Fin.ext h)
          simp only [e, Equiv.coe_fn_mk, Matrix.conjTranspose_apply, Matrix.of_apply,
            Fin.val_zero, Nat.zero_mod]
          have hcmod : c.1 % 2 ≠ 0 := by omega
          simp [hcmod]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        simp only [e, Equiv.coe_fn_mk, Matrix.of_apply, Nat.mul_div_right _ zero_lt_two]
        have hdiv' : (2 * a'.1 + c.1) / 2 ≠ a.1 := by
          have : a'.1 ≠ a.1 := fun h ↦ ha' (Fin.ext h)
          omega
        simp [hdiv']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · have hb1 : b.1 ≠ 0 := fun h ↦ hb (Fin.ext h)
      simp only [hb, ↓reduceIte, e, Equiv.coe_fn_mk, Matrix.of_apply, Fin.val_zero, Nat.zero_mod]
      have hbmod : b.1 % 2 ≠ 0 := by omega
      simp [hbmod]
  refine (Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun b _ ↦ hinner a b).trans ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Equiv.sum_comp (bernsteinIdxEquiv m L)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Equiv.symm_apply_apply]
  congr 1
  simp only [bernsteinAmpVec, Equiv.symm_apply_apply]
  rw [← Complex.ofReal_pow, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ Real.sq_sqrt bernstein_nonneg

/-! ### Monotonicity via Multivariate Bernstein Degree Elevation -/

/-- Family `ℋ_L` of output functions `x ↦ ⟨0| W_L(x, θ) |0⟩` of `bernsteinCircuit m L`. -/
def bernsteinFamily (m L : ℕ) : Set (Cube m → ℂ) :=
  {h | ∃ θ₁ θ₂ : (Fin m → Fin (L + 1)) → ℝ,
    h = fun x : Cube m ↦ circuitOutput (bernsteinCircuit m L θ₁ θ₂ x)}

private noncomputable def elevWeight (L : ℕ) (r : Fin (L + 2)) (k : Fin (L + 1)) : ℝ :=
  if k.castSucc = r then ((L + 1 - k.1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)
  else if k.succ = r then ((k.1 + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)
  else 0

private lemma elevWeight_nonneg (L : ℕ) (r : Fin (L + 2)) (k : Fin (L + 1)) :
    0 ≤ elevWeight L r k := by
  dsimp only [elevWeight]
  split_ifs <;> positivity

private lemma elevWeight_sum_k (L : ℕ) (r : Fin (L + 2)) :
    ∑ k : Fin (L + 1), elevWeight L r k = 1 := by
  by_cases hr0 : r.1 = 0
  · have hr_eq : r = 0 := Fin.ext hr0
    subst hr_eq
    rw [Finset.sum_eq_single (0 : Fin (L + 1))]
    · simp only [elevWeight, Fin.castSucc_zero, ↓reduceIte, Fin.val_zero, Nat.sub_zero]
      exact div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero L))
    · intro k _ hk
      have hk1 : k.castSucc ≠ 0 := fun h ↦ hk (Fin.ext (by simpa using congr_arg Fin.val h))
      have hk2 : k.succ ≠ 0 := Fin.succ_ne_zero k
      simp [elevWeight, hk1, hk2]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · by_cases hrL : r.1 = L + 1
    · have hr_eq : r = Fin.last (L + 1) := Fin.ext hrL
      subst hr_eq
      rw [Finset.sum_eq_single (Fin.last L)]
      · have hne : (Fin.last L).castSucc ≠ Fin.last (L + 1) := Fin.castSucc_ne_last _
        have hsucc : (Fin.last L).succ = Fin.last (L + 1) := by ext; simp
        simp only [elevWeight, hne, hsucc, ↓reduceIte, Fin.val_last]
        exact div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero L))
      · intro k _ hk
        have hk1 : k.castSucc ≠ Fin.last (L + 1) := Fin.castSucc_ne_last k
        have hk2 : k.succ ≠ Fin.last (L + 1) := fun h ↦ by
          have hv := congr_arg Fin.val h
          simp only [Fin.val_succ, Fin.val_last] at hv
          exact hk (Fin.ext (by simp only [Fin.val_last]; omega))
        simp [elevWeight, hk1, hk2]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · let k₁ : Fin (L + 1) := ⟨r.1 - 1, by omega⟩
      let k₂ : Fin (L + 1) := ⟨r.1, by omega⟩
      have hk_ne : k₁ ≠ k₂ := fun h ↦ by
        have := congr_arg Fin.val h; dsimp [k₁, k₂] at this; omega
      have hsub : ({k₁, k₂} : Finset (Fin (L + 1))) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hk_ne]
        have h1a : k₁.castSucc ≠ r := fun h ↦ by
          have := congr_arg Fin.val h; dsimp [k₁] at this; omega
        have h1b : k₁.succ = r := Fin.ext (by dsimp [k₁]; omega)
        have h2a : k₂.castSucc = r := Fin.ext rfl
        simp only [elevWeight, h1a, h1b, h2a, ↓reduceIte, k₁, k₂]
        have hL1 : ((L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hsub1 : (r.1 - 1 + 1 : ℕ) = r.1 := by omega
        rw [hsub1, ← add_div, ← Nat.cast_add]
        have hsum : r.1 + (L + 1 - r.1) = L + 1 := by omega
        rw [hsum, div_self hL1]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have h1 : k.castSucc ≠ r := fun h ↦ hk.2 (Fin.ext (by simpa using congr_arg Fin.val h))
        have h2 : k.succ ≠ r := fun h ↦
          hk.1 (Fin.ext (by have := congr_arg Fin.val h; dsimp [k₁] at *; omega))
        simp [elevWeight, h1, h2]

private lemma elevWeight_bernstein_identity (L : ℕ) (k : Fin (L + 1)) (x : unitInterval) :
    ∑ r : Fin (L + 2), bernstein (L + 1) r x * elevWeight L r k = bernstein L k x := by
  have hne : k.castSucc ≠ k.succ := fun h ↦ by
    have := congr_arg Fin.val h; simp at this
  have hsub : ({k.castSucc, k.succ} : Finset (Fin (L + 2))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne]
    simp only [elevWeight, ↓reduceIte, hne, bernstein_apply, Fin.val_castSucc, Fin.val_succ]
    have hL1 : ((L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hch1 : ((L + 1).choose k.1 : ℝ) * ((L + 1 - k.1 : ℕ) : ℝ) =
        ((L + 1 : ℕ) : ℝ) * (L.choose k.1 : ℝ) := by
      have hnat : (L + 1).choose k.1 * (L + 1 - k.1) = (L + 1) * L.choose k.1 := by
        rw [← Nat.choose_mul_succ_eq L k.1, mul_comm]
      exact_mod_cast hnat
    have hch2 : ((L + 1).choose (k.1 + 1) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) =
        ((L + 1 : ℕ) : ℝ) * (L.choose k.1 : ℝ) := by
      have hnat : (L + 1).choose (k.1 + 1) * (k.1 + 1) = (L + 1) * L.choose k.1 :=
        (Nat.add_one_mul_choose_eq L k.1).symm
      exact_mod_cast hnat
    have hpow1 : (1 - (x : ℝ)) ^ (L + 1 - k.1) = (1 - (x : ℝ)) * (1 - (x : ℝ)) ^ (L - k.1) := by
      have hsub : L + 1 - k.1 = (L - k.1) + 1 := by omega
      rw [hsub, pow_succ']
    have hpow2 : (x : ℝ) ^ (k.1 + 1) = (x : ℝ) * (x : ℝ) ^ k.1 := pow_succ' _ _
    have hsub2 : L + 1 - (k.1 + 1) = L - k.1 := by omega
    rw [hpow1, hpow2, hsub2]
    calc ((L + 1).choose k.1 : ℝ) * (x : ℝ) ^ k.1 * ((1 - (x : ℝ)) * (1 - (x : ℝ)) ^ (L - k.1)) *
            (((L + 1 - k.1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)) +
          ((L + 1).choose (k.1 + 1) : ℝ) * ((x : ℝ) * (x : ℝ) ^ k.1) * (1 - (x : ℝ)) ^ (L - k.1) *
            (((k.1 + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ))
        = ((((L + 1).choose k.1 : ℝ) * ((L + 1 - k.1 : ℕ) : ℝ)) / ((L + 1 : ℕ) : ℝ)) *
            (1 - (x : ℝ)) * (x : ℝ) ^ k.1 * (1 - (x : ℝ)) ^ (L - k.1) +
          ((((L + 1).choose (k.1 + 1) : ℝ) * ((k.1 + 1 : ℕ) : ℝ)) / ((L + 1 : ℕ) : ℝ)) *
            (x : ℝ) * (x : ℝ) ^ k.1 * (1 - (x : ℝ)) ^ (L - k.1) := by ring
      _ = (L.choose k.1 : ℝ) * (1 - (x : ℝ)) * (x : ℝ) ^ k.1 * (1 - (x : ℝ)) ^ (L - k.1) +
          (L.choose k.1 : ℝ) * (x : ℝ) * (x : ℝ) ^ k.1 * (1 - (x : ℝ)) ^ (L - k.1) := by
            rw [hch1, hch2, mul_div_cancel_left₀ _ hL1]
      _ = (L.choose k.1 : ℝ) * (x : ℝ) ^ k.1 * (1 - (x : ℝ)) ^ (L - k.1) := by ring
  · intro r _ hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    simp [elevWeight, Ne.symm hr.1, Ne.symm hr.2]

private lemma exists_polar_angles_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ a b : ℝ, Complex.exp (I * a) * (Real.cos b : ℂ) = z := by
  refine ⟨z.arg, Real.arccos ‖z‖, ?_⟩
  rw [Real.cos_arccos (by linarith [norm_nonneg z]) hz, mul_comm,
    mul_comm I (z.arg : ℂ), Complex.norm_mul_exp_arg_mul_I]

/-- Strict monotonicity of `bernsteinFamily m L` in degree `L`. -/
theorem bernsteinFamily_mono (m L : ℕ) :
    bernsteinFamily m L ⊆ bernsteinFamily m (L + 1) := by
  rintro h ⟨θ₁, θ₂, rfl⟩
  let c : (Fin m → Fin (L + 1)) → ℂ := fun k ↦
    Complex.exp (I * θ₁ k) * (Real.cos (θ₂ k) : ℂ)
  have hc_bd : ∀ k, ‖c k‖ ≤ 1 := fun k ↦ by
    dsimp only [c]
    rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  let c' : (Fin m → Fin (L + 2)) → ℂ := fun r ↦
    ∑ k : Fin m → Fin (L + 1), ((∏ j : Fin m, elevWeight L (r j) (k j) : ℝ) : ℂ) * c k
  have hc'_bd : ∀ r, ‖c' r‖ ≤ 1 := fun r ↦ by
    calc ‖c' r‖
        ≤ ∑ k : Fin m → Fin (L + 1),
            ‖((∏ j : Fin m, elevWeight L (r j) (k j) : ℝ) : ℂ) * c k‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin m → Fin (L + 1), ∏ j : Fin m, elevWeight L (r j) (k j) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ elevWeight_nonneg L (r j) (k j))]
          exact mul_le_of_le_one_right
            (Finset.prod_nonneg fun j _ ↦ elevWeight_nonneg L (r j) (k j)) (hc_bd k)
      _ = ∏ j : Fin m, ∑ k : Fin (L + 1), elevWeight L (r j) k := (Fintype.prod_sum _).symm
      _ = 1 := Finset.prod_eq_one fun j _ ↦ elevWeight_sum_k L (r j)
  choose θ₁' θ₂' hθ' using fun r ↦ exists_polar_angles_of_norm_le_one (hc'_bd r)
  refine ⟨θ₁', θ₂', funext fun x ↦ ?_⟩
  rw [bernsteinCircuit_output_eq, bernsteinCircuit_output_eq]
  simp_rw [hθ']
  dsimp only [c']
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfactor : ∑ r : Fin m → Fin (L + 2),
      ((∏ j : Fin m, bernstein (L + 1) (r j) ⟨x.1 j, x.2 j⟩ : ℝ) : ℂ) *
        (((∏ j : Fin m, elevWeight L (r j) (k j) : ℝ) : ℂ) * c k) =
      ((∑ r : Fin m → Fin (L + 2),
        ∏ j : Fin m, bernstein (L + 1) (r j) ⟨x.1 j, x.2 j⟩ * elevWeight L (r j) (k j) : ℝ) : ℂ) *
        c k := by
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
  rw [hfactor]
  congr 2
  rw [← Fintype.prod_sum
    (fun j (r : Fin (L + 2)) ↦ bernstein (L + 1) r ⟨x.1 j, x.2 j⟩ * elevWeight L r (k j))]
  exact Finset.prod_congr rfl fun j _ ↦ (elevWeight_bernstein_identity L (k j) ⟨x.1 j, x.2 j⟩).symm

/-! ### Theorem A5: Multivariate Fixed-Encoding Multi-Qubit Universality (`th.dru_multi_fixed`) -/

/-- **Theorem A5** (`th.dru_multi_fixed`, `main.tex:604-606`, adapted from Yu et al. 2024):
the monotone sequence of output function families `bernsteinFamily m` realized by the unitary
quantum circuits `bernsteinCircuit m L` (using `O(m log L)` qubits, `O(m L^m)` trainable
parameters, and `O(m L^m log L)` depth) is uniformly universal for all continuous
`f : [0, 1]^m → ℂ` with `|f(x)|² ≤ 1`. -/
theorem universal_multiQubit_bernstein (m : ℕ) :
    IsUniversalUniform (bernsteinFamily m)
      {f : Cube m → ℂ | Continuous f ∧ ∀ x : Cube m, ‖f x‖ ^ 2 ≤ 1} := by
  rw [isUniversalUniform_iff]
  refine ⟨bernsteinFamily_mono m, fun f ⟨hf_cont, hf_bd⟩ ε hε ↦ ?_⟩
  have hf_norm : ∀ x : Cube m, ‖f x‖ ≤ 1 := fun x ↦ by
    have := hf_bd x; nlinarith [norm_nonneg (f x)]
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf_cont
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε)
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt ((m : ℝ) / (ε * δ ^ 2))
  let L : ℕ := L₀ + 1
  have hL_pos : 0 < L := Nat.succ_pos L₀
  have hL_bound : (m : ℝ) / (2 * (L : ℝ) * δ ^ 2) ≤ ε / 2 := by
    have hL_gt : (m : ℝ) / (ε * δ ^ 2) < (L : ℝ) := by
      have : (L₀ : ℝ) < (L : ℝ) := by dsimp [L]; push_cast; linarith
      linarith
    have h1 := (div_lt_iff₀ (show (0 : ℝ) < ε * δ ^ 2 by positivity)).mp hL_gt
    rw [div_le_iff₀ (by positivity)]
    linarith
  let gridPt : (Fin m → Fin (L + 1)) → Cube m := fun k ↦
    ⟨fun j ↦ (bernstein.z (k j) : ℝ), fun j ↦ (bernstein.z (k j)).2⟩
  choose θ₁ θ₂ hθ using fun k ↦ exists_polar_angles_of_norm_le_one (hf_norm (gridPt k))
  refine ⟨L, fun x : Cube m ↦ circuitOutput (bernsteinCircuit m L θ₁ θ₂ x),
    ⟨θ₁, θ₂, rfl⟩, fun x ↦ ?_⟩
  dsimp only
  rw [bernsteinCircuit_output_eq]
  simp_rw [hθ]
  let P : (Fin m → Fin (L + 1)) → ℝ := fun k ↦ ∏ j : Fin m, bernstein L (k j) ⟨x.1 j, x.2 j⟩
  have hP_nn : ∀ k, 0 ≤ P k := fun k ↦ Finset.prod_nonneg fun j _ ↦ bernstein_nonneg
  have hP_sum : ∑ k : Fin m → Fin (L + 1), P k = 1 := by
    dsimp only [P]
    rw [← Fintype.prod_sum (fun j (r : Fin (L + 1)) ↦ bernstein L r ⟨x.1 j, x.2 j⟩)]
    exact Finset.prod_eq_one fun j _ ↦ bernstein.probability L ⟨x.1 j, x.2 j⟩
  have hfx_rew : f x = ∑ k : Fin m → Fin (L + 1), (P k : ℂ) * f x := by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hP_sum, Complex.ofReal_one, one_mul]
  have hdiff : f x - ∑ k : Fin m → Fin (L + 1), (P k : ℂ) * f (gridPt k) =
      ∑ k : Fin m → Fin (L + 1), (P k : ℂ) * (f x - f (gridPt k)) := by
    conv_lhs => rw [hfx_rew]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [show (∑ k : Fin m → Fin (L + 1),
      ((∏ j : Fin m, bernstein L (k j) ⟨x.1 j, x.2 j⟩ : ℝ) : ℂ) * f (gridPt k)) =
      ∑ k : Fin m → Fin (L + 1), (P k : ℂ) * f (gridPt k) from rfl, hdiff]
  let G : Finset (Fin m → Fin (L + 1)) :=
    Finset.univ.filter (fun k ↦ dist x (gridPt k) < δ)
  have hnorm_split : ‖∑ k : Fin m → Fin (L + 1), (P k : ℂ) * (f x - f (gridPt k))‖ ≤
      (∑ k ∈ G, P k * ‖f x - f (gridPt k)‖) + (∑ k ∈ Gᶜ, P k * ‖f x - f (gridPt k)‖) := by
    calc ‖∑ k : Fin m → Fin (L + 1), (P k : ℂ) * (f x - f (gridPt k))‖
        ≤ ∑ k : Fin m → Fin (L + 1), ‖(P k : ℂ) * (f x - f (gridPt k))‖ := norm_sum_le _ _
      _ = ∑ k : Fin m → Fin (L + 1), P k * ‖f x - f (gridPt k)‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP_nn k)]
      _ = (∑ k ∈ G, P k * ‖f x - f (gridPt k)‖) + (∑ k ∈ Gᶜ, P k * ‖f x - f (gridPt k)‖) :=
          (Finset.sum_add_sum_compl G _).symm
  have hG_bound : ∑ k ∈ G, P k * ‖f x - f (gridPt k)‖ ≤ ε / 2 := by
    calc ∑ k ∈ G, P k * ‖f x - f (gridPt k)‖
        ≤ ∑ k ∈ G, P k * (ε / 2) := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (hP_nn k)
          have hlt : dist x (gridPt k) < δ := (Finset.mem_filter.mp hk).2
          have := hδ hlt
          rw [dist_eq_norm] at this
          exact this.le
      _ = (∑ k ∈ G, P k) * (ε / 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (ε / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (half_pos hε).le
          rw [← hP_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G) (fun _ _ _ ↦ hP_nn _)
      _ = ε / 2 := one_mul _
  have hGc_bound : ∑ k ∈ Gᶜ, P k * ‖f x - f (gridPt k)‖ ≤ ε / 2 := by
    have hcheb : ∀ k ∈ Gᶜ,
        P k ≤ ∑ j : Fin m, (((x.1 j - (bernstein.z (k j) : ℝ)) ^ 2 / δ ^ 2) * P k) := by
      intro k hk
      have hge : δ ≤ dist x (gridPt k) := by
        have hnot : ¬ dist x (gridPt k) < δ := by
          simpa [G] using hk
        linarith
      have hdist_le : dist x (gridPt k) ≤ ∑ j : Fin m, |x.1 j - (gridPt k).1 j| := by
        change dist x.1 (gridPt k).1 ≤ _
        rw [dist_pi_le_iff (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
        intro j
        rw [Real.dist_eq]
        exact Finset.single_le_sum (f := fun i : Fin m ↦ |x.1 i - (gridPt k).1 i|)
          (fun i _ ↦ abs_nonneg _) (Finset.mem_univ j)
      have hex_j : ∃ j : Fin m, δ ≤ |x.1 j - (bernstein.z (k j) : ℝ)| := by
        by_contra hall
        push Not at hall
        have hlt : dist x (gridPt k) < δ := by
          change dist x.1 (gridPt k).1 < δ
          rw [dist_pi_lt_iff hδ_pos]
          intro j
          rw [Real.dist_eq]
          exact hall j
        linarith
      obtain ⟨j₀, hj₀⟩ := hex_j
      have h1_le : 1 ≤ (x.1 j₀ - (bernstein.z (k j₀) : ℝ)) ^ 2 / δ ^ 2 := by
        rw [one_le_div (pow_pos hδ_pos 2)]
        have hsq := pow_le_pow_left₀ hδ_pos.le hj₀ 2
        rwa [sq_abs] at hsq
      calc P k = 1 * P k := (one_mul _).symm
        _ ≤ ((x.1 j₀ - (bernstein.z (k j₀) : ℝ)) ^ 2 / δ ^ 2) * P k :=
            mul_le_mul_of_nonneg_right h1_le (hP_nn k)
        _ ≤ ∑ j : Fin m, (((x.1 j - (bernstein.z (k j) : ℝ)) ^ 2 / δ ^ 2) * P k) :=
            Finset.single_le_sum
              (f := fun j : Fin m ↦ ((x.1 j - (bernstein.z (k j) : ℝ)) ^ 2 / δ ^ 2) * P k)
              (fun j _ ↦ mul_nonneg (by positivity) (hP_nn k))
              (Finset.mem_univ j₀)
    have hvar_j : ∀ j : Fin m,
        ∑ k : Fin m → Fin (L + 1), (x.1 j - (bernstein.z (k j) : ℝ)) ^ 2 * P k ≤
          1 / (4 * (L : ℝ)) := by
      intro j
      have hprod_factor : ∀ k : Fin m → Fin (L + 1),
          (x.1 j - (bernstein.z (k j) : ℝ)) ^ 2 * P k =
            ∏ i : Fin m,
              if i = j then (x.1 i - (bernstein.z (k i) : ℝ)) ^ 2 * bernstein L (k i) ⟨x.1 i, x.2 i⟩
              else bernstein L (k i) ⟨x.1 i, x.2 i⟩ := fun k ↦ by
        dsimp only [P]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [↓reduceIte, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ j := (Finset.mem_erase.mp hi).1
        simp [hne]
      simp_rw [hprod_factor]
      rw [← Fintype.prod_sum (fun i (r : Fin (L + 1)) ↦
        if i = j then (x.1 i - (bernstein.z r : ℝ)) ^ 2 * bernstein L r ⟨x.1 i, x.2 i⟩
        else bernstein L r ⟨x.1 i, x.2 i⟩)]
      rw [Finset.prod_eq_single j]
      · simp only [↓reduceIte]
        have hv := bernstein.variance (n := L) hL_pos.ne' ⟨x.1 j, x.2 j⟩
        dsimp only at hv
        rw [hv]
        have hx := x.2 j
        have hquad : x.1 j * (1 - x.1 j) ≤ 1 / 4 := by nlinarith [sq_nonneg (x.1 j - 1 / 2)]
        calc x.1 j * (1 - x.1 j) / (L : ℝ)
            ≤ (1 / 4) / (L : ℝ) := div_le_div_of_nonneg_right hquad (Nat.cast_nonneg L)
          _ = 1 / (4 * (L : ℝ)) := by ring
      · intro i _ hi
        simp only [hi, ↓reduceIte]
        exact bernstein.probability L ⟨x.1 i, x.2 i⟩
      · intro hm; exact absurd (Finset.mem_univ j) hm
    calc ∑ k ∈ Gᶜ, P k * ‖f x - f (gridPt k)‖
        ≤ ∑ k ∈ Gᶜ, P k * 2 := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hP_nn k)
          calc ‖f x - f (gridPt k)‖
              ≤ ‖f x‖ + ‖f (gridPt k)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add (hf_norm x) (hf_norm (gridPt k))
            _ = 2 := by norm_num
      _ = 2 * ∑ k ∈ Gᶜ, P k := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ 2 * ∑ k ∈ Gᶜ,
            ∑ j : Fin m, (((x.1 j - (bernstein.z (k j) : ℝ)) ^ 2 / δ ^ 2) * P k) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcheb) (by norm_num)
      _ ≤ 2 * ∑ k : Fin m → Fin (L + 1),
            ∑ j : Fin m, (((x.1 j - (bernstein.z (k j) : ℝ)) ^ 2 / δ ^ 2) * P k) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦
              Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hP_nn k)) (by norm_num)
      _ = 2 * ∑ j : Fin m,
            ((∑ k : Fin m → Fin (L + 1), (x.1 j - (bernstein.z (k j) : ℝ)) ^ 2 * P k) / δ ^ 2) := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ 2 * ∑ _j : Fin m, ((1 / (4 * (L : ℝ))) / δ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            div_le_div_of_nonneg_right (hvar_j j) (sq_nonneg δ)) (by norm_num)
      _ = (m : ℝ) / (2 * (L : ℝ) * δ ^ 2) := by simp; ring
      _ ≤ ε / 2 := hL_bound
  linarith

end Papers.arxiv_2411_19152
