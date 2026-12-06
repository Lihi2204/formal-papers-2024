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
public import Papers.arxiv_2411_19152.QuantumGates
import Papers.arxiv_2411_19152.MultiControlledGates

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multivariate Multi-Qubit Fixed-Encoding Bernstein Circuit (Theorem A5)

This module proves **Theorem A5** (`th.dru_multi_fixed`, `main.tex:604-606`, adapted from
Yu et al. 2024): there exists an explicit sequence of unitary quantum circuits
`bernsteinCircuit m L θ₁ θ₂ x`, constructed directly as a product of elementary 1-qubit and
2-qubit quantum gates (`bernsteinGateList m L θ₁ θ₂ x : List (ElemGate (bernsteinQubits m L))`)
acting on `bernsteinQubits m L = m * ⌈log₂(L + 1)⌉ + 2` qubits (`O(m log L)`), with
`bernsteinParamCount m L = 2 * (L + 1)^m` trainable parameters (`O(m L^m)`) and elementary gate
count bounded by `bernsteinDepthBound m L = 108 * bernsteinQubits m L * (L + 1)^m`
(`O(m L^m log L)`), whose output function family `h_L(x) = ⟨0| W_L(x, θ) |0⟩` is uniformly
universal for all continuous `f : [0, 1]^m → ℂ` satisfying `|f(x)|² ≤ 1`.

## Construction

1. `ElemGate q` models elementary 1-qubit (`U ∈ U(2)`) and 2-qubit (`V ∈ U(4)`) quantum gates
   acting on `q` qubits.
2. Given `x : Cube m`, each coordinate register `j : Fin m` of `b = ⌈log₂(L + 1)⌉` qubits
   prepares `∑_r √(bernstein L r (x j)) |r⟩` from `|0⟩` via Grover–Rudolph state preparation
   decomposed into uniformly controlled `R_y` rotations (`ucrYGates`), using `< 12 L` elementary
   gates per coordinate (`≤ 12 m L` total).
3. The parameterized layer applies `rotZ (θ₁ k) * rotY (θ₂ k)` to the target qubit controlled on
   each multi-index `k : Fin m → Fin (L + 1)`, decomposed via Barenco's linear-depth
   ancilla-assisted multi-controlled gate construction (`mcRotGates`) into `O(m log L)` elementary
   1-qubit and 2-qubit gates per `k`, for `O(m L^m log L)` gates in total.
4. Conjugating the parameterized layer by the state-preparation circuit yields the unitary
   `bernsteinCircuit m L θ₁ θ₂ x` with `(0, 0)` entry equal to the multivariate Bernstein
   polynomial `∑_k (∏_j bernstein L (k j) (x j)) * (e^{i θ₁ k} cos (θ₂ k))`.
5. Strict monotonicity in `L` follows from exact multivariate Bernstein degree elevation, and
   uniform convergence follows from Mathlib's `bernstein.probability` and `bernstein.variance`.
-/

public section

open scoped BigOperators ComplexConjugate Topology Matrix
open Complex

namespace Papers.arxiv_2411_19152

/-! ### Resource Counts and Explicit Big-O Bounds -/

/-- Number of qubits `m * ⌈log₂(L + 1)⌉ + 2` used by `bernsteinCircuit m L`:
`m * ⌈log₂(L + 1)⌉` register qubits, `1` target qubit, and `1` ancilla qubit. -/
def bernsteinQubits (m L : ℕ) : ℕ :=
  m * Nat.clog 2 (L + 1) + 2

/-- Explicit formula for `bernsteinQubits`. -/
theorem bernsteinQubits_eq (m L : ℕ) :
    bernsteinQubits m L = m * Nat.clog 2 (L + 1) + 2 := by rfl

/-- Number of real trainable parameters `2 * (L + 1)^m` in `bernsteinCircuit m L`. -/
def bernsteinParamCount (m L : ℕ) : ℕ :=
  2 * (L + 1) ^ m

/-- Explicit formula for `bernsteinParamCount`. -/
theorem bernsteinParamCount_eq (m L : ℕ) :
    bernsteinParamCount m L = 2 * (L + 1) ^ m := by rfl

/-- Elementary 1- and 2-qubit gate-count (and sequential depth) upper bound
`108 * bernsteinQubits m L * (L + 1)^m` of `bernsteinCircuit m L`. -/
def bernsteinDepthBound (m L : ℕ) : ℕ :=
  108 * bernsteinQubits m L * (L + 1) ^ m

/-- Explicit formula for `bernsteinDepthBound`. -/
theorem bernsteinDepthBound_eq (m L : ℕ) :
    bernsteinDepthBound m L = 108 * bernsteinQubits m L * (L + 1) ^ m := by rfl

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
    _ ≤ 4 * 2 ^ (m * Nat.clog 2 (L + 1)) := by omega
    _ = 2 ^ (m * Nat.clog 2 (L + 1) + 2) := by rw [pow_add]; ring

/-- Explicit `O(m log L)` qubit scaling for `m ≥ 1` and `L ≥ 2`. -/
theorem bernsteinQubits_le_bigO {m L : ℕ} (hm : 1 ≤ m) (hL : 2 ≤ L) :
    (bernsteinQubits m L : ℝ) ≤ 6 * (m : ℝ) * Real.log (L : ℝ) := by
  have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (1 : ℝ) < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : Real.exp (2 / 3 : ℝ) ^ 3 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
    have hexp : Real.exp (2 / 3 : ℝ) < 2 := by
      by_contra hge; push Not at hge
      have hcube : (2 : ℝ) ^ 3 ≤ Real.exp (2 / 3 : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
      have hsq : Real.exp (1 : ℝ) ^ 2 < (2.7183 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
      linarith [show (2.7183 : ℝ) ^ 2 < (2 : ℝ) ^ 3 by norm_num]
    have h := Real.log_le_log (Real.exp_pos (2 / 3 : ℝ)) hexp.le
    rwa [Real.log_exp] at h
  have hlogL : (2 / 3 : ℝ) ≤ Real.log (L : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hL))
  have hclog_le : (Nat.clog 2 (L + 1) : ℝ) ≤ 3 * Real.log (L : ℝ) := by
    by_cases hc : Nat.clog 2 (L + 1) = 0
    · simp only [hc, Nat.cast_zero]; linarith
    · have hpred_lt : 2 ^ (Nat.clog 2 (L + 1) - 1) < L + 1 :=
        (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp
          (Nat.sub_lt (Nat.pos_of_ne_zero hc) one_pos)
      have hpred_le : (2 : ℝ) ^ (Nat.clog 2 (L + 1) - 1) ≤ (L : ℝ) := by
        exact_mod_cast Nat.lt_succ_iff.mp hpred_lt
      have hlog_le : ((Nat.clog 2 (L + 1) - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (L : ℝ) := by
        have h := Real.log_le_log (by positivity) hpred_le; rwa [Real.log_pow] at h
      have hsub : ((Nat.clog 2 (L + 1) - 1 : ℕ) : ℝ) = (Nat.clog 2 (L + 1) : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hc), Nat.cast_one]
      rw [hsub] at hlog_le; nlinarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  simp only [bernsteinQubits, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith

private lemma succ_pow_le_three_mul_pow {m L : ℕ} (hm : 1 ≤ m) (hml : m ≤ L) :
    ((L + 1 : ℕ) : ℝ) ^ m ≤ 3 * (L : ℝ) ^ m := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast lt_of_lt_of_le hm hml
  have hratio : ((L : ℝ) + 1) / (L : ℝ) ≤ Real.exp (1 / (L : ℝ)) := by
    have h := Real.add_one_le_exp (1 / (L : ℝ))
    have heq : 1 / (L : ℝ) + 1 = ((L : ℝ) + 1) / (L : ℝ) := by field_simp [hLpos.ne']; ring
    linarith
  have hpow : (((L : ℝ) + 1) / (L : ℝ)) ^ m ≤ 3 := by
    calc (((L : ℝ) + 1) / (L : ℝ)) ^ m
        ≤ (Real.exp (1 / (L : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) hratio m
      _ = Real.exp ((m : ℝ) / (L : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr ((div_le_one hLpos).mpr (by exact_mod_cast hml))
      _ ≤ 3 := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
  have hrew : ((L + 1 : ℕ) : ℝ) ^ m = (((L : ℝ) + 1) / (L : ℝ)) ^ m * (L : ℝ) ^ m := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero m hLpos.ne')]; push_cast; rfl
  rw [hrew]
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

/-- Explicit `O(m L^m)` parameter scaling for `1 ≤ m ≤ L`. -/
theorem bernsteinParamCount_le_bigO {m L : ℕ} (hm : 1 ≤ m) (hml : m ≤ L) :
    (bernsteinParamCount m L : ℝ) ≤ 6 * (m : ℝ) * (L : ℝ) ^ m := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast lt_of_lt_of_le hm hml
  have hLm := succ_pow_le_three_mul_pow hm hml
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  simp only [bernsteinParamCount, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  nlinarith [pow_nonneg hLpos.le m]

/-- Explicit `O(m L^m log L)` depth scaling for `1 ≤ m ≤ L` and `2 ≤ L`. -/
theorem bernsteinDepthBound_le_bigO {m L : ℕ} (hm : 1 ≤ m) (hml : m ≤ L) (hL : 2 ≤ L) :
    (bernsteinDepthBound m L : ℝ) ≤ 1944 * (m : ℝ) * (L : ℝ) ^ m * Real.log (L : ℝ) := by
  have hq := bernsteinQubits_le_bigO hm hL
  have hLm := succ_pow_le_three_mul_pow hm hml
  simp only [bernsteinDepthBound, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one]
  have hmul : (bernsteinQubits m L : ℝ) * ((L : ℝ) + 1) ^ m ≤
      (6 * (m : ℝ) * Real.log (L : ℝ)) * (3 * (L : ℝ) ^ m) := by
    refine mul_le_mul hq ?_ (by positivity) (by positivity)
    simpa [Nat.cast_add, Nat.cast_one] using hLm
  nlinarith

/-! ### Explicit Elementary 1- and 2-Qubit Circuit Construction -/

private def flatRegEquiv (m b : ℕ) : (Fin m × Fin b) ≃ Fin (m * b) where
  toFun p := ⟨p.1.1 * b + p.2.1, by
    have hb : p.2.1 < b := p.2.2
    have hm : p.1.1 + 1 ≤ m := p.1.2
    calc p.1.1 * b + p.2.1
        < p.1.1 * b + b := Nat.add_lt_add_left hb _
      _ = (p.1.1 + 1) * b := by ring
      _ ≤ m * b := Nat.mul_le_mul_right b hm⟩
  invFun idx :=
    have hb_pos : 0 < b := Nat.pos_of_ne_zero fun hb ↦ by
      have h := idx.2; simp only [hb, mul_zero] at h; omega
    (⟨idx.1 / b, Nat.div_lt_of_lt_mul (Nat.mul_comm m b ▸ idx.2)⟩,
      ⟨idx.1 % b, Nat.mod_lt _ hb_pos⟩)
  left_inv p := by
    have hb_pos : 0 < b := lt_of_le_of_lt (Nat.zero_le _) p.2.2
    ext
    · dsimp only
      rw [mul_comm _ b, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt p.2.2, add_zero]
    · dsimp only
      rw [mul_comm _ b, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv idx := by
    ext
    dsimp only
    rw [mul_comm (idx.1 / b) b, Nat.div_add_mod]

private def regQubit (m L : ℕ) (j : Fin m) (d : Fin (Nat.clog 2 (L + 1))) :
    Fin (bernsteinQubits m L) :=
  ⟨(flatRegEquiv m (Nat.clog 2 (L + 1)) (j, d)).1, by
    have h := (flatRegEquiv m (Nat.clog 2 (L + 1)) (j, d)).2
    dsimp [bernsteinQubits]
    omega⟩

private def allRegQubit (m L : ℕ) (idx : Fin (m * Nat.clog 2 (L + 1))) :
    Fin (bernsteinQubits m L) :=
  ⟨idx.1, by dsimp [bernsteinQubits]; omega⟩

private def tgtQubit (m L : ℕ) : Fin (bernsteinQubits m L) :=
  ⟨m * Nat.clog 2 (L + 1), by dsimp [bernsteinQubits]; omega⟩

private def ancQubit (m L : ℕ) : Fin (bernsteinQubits m L) :=
  ⟨m * Nat.clog 2 (L + 1) + 1, by dsimp [bernsteinQubits]; omega⟩

private lemma regQubit_inj (m L : ℕ) (j : Fin m) : Function.Injective (regQubit m L j) := by
  intro d₁ d₂ h
  have hv := congr_arg Fin.val h
  exact congr_arg Prod.snd ((flatRegEquiv m (Nat.clog 2 (L + 1))).injective (Fin.ext hv))

private lemma regQubit_inj_pair {m L : ℕ} {j₁ j₂ : Fin m}
    {d₁ d₂ : Fin (Nat.clog 2 (L + 1))} (h : regQubit m L j₁ d₁ = regQubit m L j₂ d₂) :
    j₁ = j₂ ∧ d₁ = d₂ := by
  have hv := congr_arg Fin.val h
  have h2 := (flatRegEquiv m (Nat.clog 2 (L + 1))).injective (Fin.ext hv)
  exact ⟨congr_arg Prod.fst h2, congr_arg Prod.snd h2⟩

private lemma allRegQubit_inj (m L : ℕ) : Function.Injective (allRegQubit m L) := by
  intro i₁ i₂ h; have hv := congr_arg Fin.val h; exact Fin.ext hv

private lemma allRegQubit_ne_tgt (m L : ℕ) (idx : Fin (m * Nat.clog 2 (L + 1))) :
    allRegQubit m L idx ≠ tgtQubit m L := fun h ↦ by
  have := congr_arg Fin.val h; dsimp [allRegQubit, tgtQubit] at this; omega

private lemma allRegQubit_ne_anc (m L : ℕ) (idx : Fin (m * Nat.clog 2 (L + 1))) :
    allRegQubit m L idx ≠ ancQubit m L := fun h ↦ by
  have := congr_arg Fin.val h; dsimp [allRegQubit, ancQubit] at this; omega

private lemma tgtQubit_ne_anc (m L : ℕ) : tgtQubit m L ≠ ancQubit m L := fun h ↦ by
  have := congr_arg Fin.val h; dsimp [tgtQubit, ancQubit] at this; omega

private lemma regQubit_ne_tgt (m L : ℕ) (j : Fin m) (d : Fin (Nat.clog 2 (L + 1))) :
    regQubit m L j d ≠ tgtQubit m L := fun h ↦
  allRegQubit_ne_tgt m L (flatRegEquiv m (Nat.clog 2 (L + 1)) (j, d)) h

private lemma regQubit_ne_anc (m L : ℕ) (j : Fin m) (d : Fin (Nat.clog 2 (L + 1))) :
    regQubit m L j d ≠ ancQubit m L := fun h ↦
  allRegQubit_ne_anc m L (flatRegEquiv m (Nat.clog 2 (L + 1)) (j, d)) h

private noncomputable def bernsteinProb (L : ℕ) (u : unitInterval)
    (r : Fin (2 ^ Nat.clog 2 (L + 1))) : ℝ :=
  if r.1 < L + 1 then bernstein L r.1 u else 0

private lemma bernsteinProb_nonneg (L : ℕ) (u : unitInterval)
    (r : Fin (2 ^ Nat.clog 2 (L + 1))) : 0 ≤ bernsteinProb L u r := by
  dsimp only [bernsteinProb]; split_ifs <;> [exact bernstein_nonneg; exact le_rfl]

private lemma bernsteinProb_sum (L : ℕ) (u : unitInterval) :
    ∑ r : Fin (2 ^ Nat.clog 2 (L + 1)), bernsteinProb L u r = 1 := by
  let hle : L + 1 ≤ 2 ^ Nat.clog 2 (L + 1) := Nat.le_pow_clog (by norm_num : 1 < 2) (L + 1)
  let emb : Fin (L + 1) → Fin (2 ^ Nat.clog 2 (L + 1)) := Fin.castLE hle
  have hemb_inj : Function.Injective emb := Fin.castLE_injective hle
  rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
  · rw [Finset.sum_image (fun x _ y _ hxy ↦ hemb_inj hxy)]
    have hcongr : ∑ k : Fin (L + 1), bernsteinProb L u (emb k) =
        ∑ k : Fin (L + 1), bernstein L k u := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [bernsteinProb, emb, Fin.castLE]
      split_ifs with h
      · rfl
      · exact absurd k.2 h
    rw [hcongr]
    exact bernstein.probability L u
  · intro r _ hr
    have hnot : ¬ r.1 < L + 1 := fun hlt ↦ by
      apply hr
      rw [Finset.mem_image]
      exact ⟨⟨r.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simp [bernsteinProb, hnot]

private noncomputable def prepGates (m L : ℕ) (x : Cube m) :
    List (ElemGate (bernsteinQubits m L)) :=
  (List.finRange m).flatMap fun j ↦
    groverRudolphGates (Nat.clog 2 (L + 1)) (regQubit m L j) (regQubit_inj m L j)
      (bernsteinProb L ⟨x.1 j, x.2 j⟩)

private lemma prepGates_length_le (m L : ℕ) (x : Cube m) :
    (prepGates m L x).length ≤ 6 * bernsteinQubits m L * (L + 1) ^ m := by
  by_cases hm : m = 0
  · subst hm; simp [prepGates]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    by_cases hL : L = 0
    · subst hL
      have hlen0 : ∀ (b : ℕ), b = 0 → ∀ (regs : Fin b → Fin (bernsteinQubits m 0))
          (hinj : Function.Injective regs) (p : Fin (2 ^ b) → ℝ),
          (groverRudolphGates b regs hinj p).length = 0 := by
        rintro b rfl regs hinj p; simp
      have hlen : (prepGates m 0 x).length = 0 := by
        dsimp [prepGates]
        rw [List.length_flatMap, List.sum_eq_zero]
        intro n hn
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hn
        exact hlen0 _ (by norm_num) _ _ _
      rw [hlen]
      exact Nat.zero_le _
    · have hL_pos : 0 < L := Nat.pos_of_ne_zero hL
      have hb_pos : 0 < Nat.clog 2 (L + 1) :=
        Nat.clog_pos (by norm_num : 1 < 2) (by omega)
      have hpow_le : 2 ^ Nat.clog 2 (L + 1) ≤ 2 * L := by
        have hlt : 2 ^ (Nat.clog 2 (L + 1) - 1) < L + 1 :=
          (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp
            (Nat.sub_lt hb_pos zero_lt_one)
        have hle1 : 2 ^ (Nat.clog 2 (L + 1) - 1) ≤ L := Nat.lt_succ_iff.mp hlt
        have hrew : Nat.clog 2 (L + 1) = (Nat.clog 2 (L + 1) - 1) + 1 := by omega
        calc 2 ^ Nat.clog 2 (L + 1)
            = 2 ^ (Nat.clog 2 (L + 1) - 1 + 1) := congrArg (2 ^ ·) hrew
          _ = 2 * 2 ^ (Nat.clog 2 (L + 1) - 1) := pow_succ' 2 _
          _ ≤ 2 * L := Nat.mul_le_mul_left 2 hle1
      have h_each : ∀ j : Fin m,
          (groverRudolphGates (Nat.clog 2 (L + 1)) (regQubit m L j) (regQubit_inj m L j)
            (bernsteinProb L ⟨x.1 j, x.2 j⟩)).length ≤ 6 * L := fun j ↦ by
        calc (groverRudolphGates (Nat.clog 2 (L + 1)) (regQubit m L j) (regQubit_inj m L j)
              (bernsteinProb L ⟨x.1 j, x.2 j⟩)).length
            ≤ 3 * 2 ^ Nat.clog 2 (L + 1) := groverRudolphGates_length _ _ _ _
          _ ≤ 3 * (2 * L) := Nat.mul_le_mul_left 3 hpow_le
          _ = 6 * L := by ring
      have hlen_le : (prepGates m L x).length ≤ m * (6 * L) := by
        dsimp only [prepGates]
        rw [List.length_flatMap]
        calc ((List.finRange m).map fun j ↦ (groverRudolphGates (Nat.clog 2 (L + 1))
              (regQubit m L j) (regQubit_inj m L j) (bernsteinProb L ⟨x.1 j, x.2 j⟩)).length).sum
            ≤ ((List.finRange m).map fun _ ↦ 6 * L).sum :=
              List.sum_le_sum fun j _ ↦ h_each j
          _ = m * (6 * L) := by simp
      have hm_le_q : m ≤ bernsteinQubits m L := by
        dsimp [bernsteinQubits]
        have h1 : m ≤ m * Nat.clog 2 (L + 1) := Nat.le_mul_of_pos_right m hb_pos
        omega
      have hL_le_pow : L ≤ (L + 1) ^ m := by
        calc L ≤ L + 1 := Nat.le_succ L
          _ = (L + 1) ^ 1 := (pow_one _).symm
          _ ≤ (L + 1) ^ m := Nat.pow_le_pow_right (Nat.succ_pos L) hm_pos
      calc (prepGates m L x).length
          ≤ m * (6 * L) := hlen_le
        _ = 6 * m * L := by ring
        _ ≤ 6 * bernsteinQubits m L * L :=
            Nat.mul_le_mul_right L (Nat.mul_le_mul_left 6 hm_le_q)
        _ ≤ 6 * bernsteinQubits m L * (L + 1) ^ m := Nat.mul_le_mul_left _ hL_le_pow

private noncomputable def prepListGates (m L : ℕ) (x : Cube m) (l : List (Fin m)) :
    List (ElemGate (bernsteinQubits m L)) :=
  l.flatMap fun j ↦
    groverRudolphGates (Nat.clog 2 (L + 1)) (regQubit m L j) (regQubit_inj m L j)
      (bernsteinProb L ⟨x.1 j, x.2 j⟩)

private def clearRegs (m L : ℕ) (l : List (Fin m)) (r : Fin (2 ^ bernsteinQubits m L)) :
    Fin (2 ^ bernsteinQubits m L) :=
  (bitsEquiv (bernsteinQubits m L)).symm fun k ↦
    if ∃ j ∈ l, ∃ d, regQubit m L j d = k then 0 else bitsEquiv (bernsteinQubits m L) r k

private lemma clearRegs_cons {m L : ℕ} (j₀ : Fin m) (l : List (Fin m))
    (r : Fin (2 ^ bernsteinQubits m L)) :
    clearRegs m L l ((bitsEquiv (bernsteinQubits m L)).symm fun k ↦
        if k ∈ Set.range (regQubit m L j₀) then 0 else bitsEquiv (bernsteinQubits m L) r k) =
      clearRegs m L (j₀ :: l) r := by
  apply (bitsEquiv (bernsteinQubits m L)).injective
  funext k
  simp only [clearRegs, Equiv.apply_symm_apply]
  by_cases hk : ∃ j ∈ l, ∃ d, regQubit m L j d = k
  · have hk' : ∃ j ∈ j₀ :: l, ∃ d, regQubit m L j d = k := by
      obtain ⟨j, hj, d, hd⟩ := hk
      exact ⟨j, List.mem_cons_of_mem j₀ hj, d, hd⟩
    simp only [eq_true hk, eq_true hk', ↓reduceIte]
  · by_cases hk0 : k ∈ Set.range (regQubit m L j₀)
    · have hk' : ∃ j ∈ j₀ :: l, ∃ d, regQubit m L j d = k := by
        obtain ⟨d, hd⟩ := hk0
        exact ⟨j₀, List.mem_cons_self, d, hd⟩
      simp only [eq_false hk, eq_true hk0, eq_true hk', ↓reduceIte]
    · have hk' : ¬ ∃ j ∈ j₀ :: l, ∃ d, regQubit m L j d = k := by
        rintro ⟨j, hj, d, hd⟩
        rcases List.mem_cons.mp hj with rfl | hmem
        · exact hk0 ⟨d, hd⟩
        · exact hk ⟨j, hmem, d, hd⟩
      simp only [eq_false hk, eq_false hk0, eq_false hk', ↓reduceIte]

private lemma prepListGates_mulVec {m L : ℕ} (x : Cube m) (l : List (Fin m)) (hl : l.Nodup)
    (v : Fin (2 ^ bernsteinQubits m L) → ℂ)
    (hv : ∀ s, v s ≠ 0 → ∀ j ∈ l, ∀ d : Fin (Nat.clog 2 (L + 1)),
      bitsEquiv (bernsteinQubits m L) s (regQubit m L j d) = 0)
    (r : Fin (2 ^ bernsteinQubits m L)) :
    ((evalGateList (prepListGates m L x l)).mulVec v) r =
      ((∏ j ∈ l.toFinset,
        Real.sqrt (bernsteinProb L ⟨x.1 j, x.2 j⟩ (regVal (regQubit m L j) r)) : ℝ) : ℂ) *
        v (clearRegs m L l r) := by
  induction l generalizing v r with
  | nil =>
    simp only [prepListGates, List.flatMap_nil, evalGateList_nil, Matrix.one_mulVec,
      List.toFinset_nil, Finset.prod_empty, Complex.ofReal_one, one_mul]
    congr 1
    apply (bitsEquiv (bernsteinQubits m L)).injective
    funext k
    simp [clearRegs]
  | cons j₀ l' ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨hj0_notin, hl'⟩ := hl
    dsimp only [prepListGates]
    rw [List.flatMap_cons, evalGateList_append, ← Matrix.mulVec_mulVec]
    let w := (evalGateList (prepListGates m L x l')).mulVec v
    have hw_eval : ∀ s, w s =
        ((∏ j ∈ l'.toFinset, Real.sqrt (bernsteinProb L ⟨x.1 j, x.2 j⟩
          (regVal (regQubit m L j) s)) : ℝ) : ℂ) * v (clearRegs m L l' s) := fun s ↦
      ih hl' v (fun u hu j hj d ↦ hv u hu j (List.mem_cons_of_mem j₀ hj) d) s
    have hw_zero : ∀ s, w s ≠ 0 → ∀ d : Fin (Nat.clog 2 (L + 1)),
        bitsEquiv (bernsteinQubits m L) s (regQubit m L j₀ d) = 0 := fun s hs d ↦ by
      rw [hw_eval] at hs
      have hv0 : v (clearRegs m L l' s) ≠ 0 := right_ne_zero_of_mul hs
      have hclear := hv (clearRegs m L l' s) hv0 j₀ List.mem_cons_self d
      have hnot : ¬ ∃ j ∈ l', ∃ d', regQubit m L j d' = regQubit m L j₀ d := by
        rintro ⟨j, hj, d', hd'⟩
        exact hj0_notin ((regQubit_inj_pair hd').1 ▸ hj)
      simpa [clearRegs, hnot] using hclear
    change ((evalGateList (groverRudolphGates (Nat.clog 2 (L + 1)) (regQubit m L j₀)
        (regQubit_inj m L j₀) (bernsteinProb L ⟨x.1 j₀, x.2 j₀⟩))).mulVec w) r = _
    rw [groverRudolphGates_mulVec_basis (Nat.clog 2 (L + 1)) (regQubit m L j₀)
      (regQubit_inj m L j₀) (bernsteinProb L ⟨x.1 j₀, x.2 j₀⟩)
      (bernsteinProb_nonneg L ⟨x.1 j₀, x.2 j₀⟩)
      (bernsteinProb_sum L ⟨x.1 j₀, x.2 j₀⟩) w hw_zero r]
    let r' := (bitsEquiv (bernsteinQubits m L)).symm fun k ↦
      if k ∈ Set.range (regQubit m L j₀) then 0 else bitsEquiv (bernsteinQubits m L) r k
    change (Real.sqrt (bernsteinProb L ⟨x.1 j₀, x.2 j₀⟩ (regVal (regQubit m L j₀) r)) : ℂ) *
        w r' = _
    rw [hw_eval r']
    have hreg_eq : ∀ j ∈ l'.toFinset, regVal (regQubit m L j) r' = regVal (regQubit m L j) r := by
      intro j hj
      rw [List.mem_toFinset] at hj
      apply (bitsEquiv (Nat.clog 2 (L + 1))).injective
      funext d
      have hnotin : regQubit m L j d ∉ Set.range (regQubit m L j₀) := by
        rintro ⟨d', hd'⟩
        exact hj0_notin ((regQubit_inj_pair hd').1.symm ▸ hj)
      simp only [bitsEquiv_regVal, r', Equiv.apply_symm_apply, eq_false hnotin, ↓reduceIte]
    have hprod_eq : ∏ j ∈ l'.toFinset, Real.sqrt (bernsteinProb L ⟨x.1 j, x.2 j⟩
        (regVal (regQubit m L j) r')) =
        ∏ j ∈ l'.toFinset, Real.sqrt (bernsteinProb L ⟨x.1 j, x.2 j⟩
          (regVal (regQubit m L j) r)) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [hreg_eq j hj]
    have hj0_not_fin : j₀ ∉ l'.toFinset := by simpa using hj0_notin
    rw [hprod_eq, ← mul_assoc, ← Complex.ofReal_mul, List.toFinset_cons,
      Finset.prod_insert hj0_not_fin, clearRegs_cons]

private def expectedRegBit (m L : ℕ) (k : Fin m → Fin (L + 1))
    (idx : Fin (m * Nat.clog 2 (L + 1))) : Fin 2 :=
  let p := (flatRegEquiv m (Nat.clog 2 (L + 1))).symm idx
  let k_fin : Fin (2 ^ Nat.clog 2 (L + 1)) :=
    ⟨(k p.1).1, lt_of_lt_of_le (k p.1).2 (Nat.le_pow_clog (by norm_num : 1 < 2) (L + 1))⟩
  bitsEquiv (Nat.clog 2 (L + 1)) k_fin p.2

private noncomputable def ctrlFlipList (m L : ℕ) (k : Fin m → Fin (L + 1))
    (l : List (Fin (m * Nat.clog 2 (L + 1)))) : List (ElemGate (bernsteinQubits m L)) :=
  l.filterMap fun idx ↦
    if expectedRegBit m L k idx = 0 then some (ElemGate.single (allRegQubit m L idx) pauliXU)
    else none

private noncomputable def ctrlFlipGates (m L : ℕ) (k : Fin m → Fin (L + 1)) :
    List (ElemGate (bernsteinQubits m L)) :=
  ctrlFlipList m L k (List.finRange (m * Nat.clog 2 (L + 1)))

private lemma ctrlFlipList_length_le (m L : ℕ) (k : Fin m → Fin (L + 1))
    (l : List (Fin (m * Nat.clog 2 (L + 1)))) : (ctrlFlipList m L k l).length ≤ l.length := by
  induction l with
  | nil => simp [ctrlFlipList]
  | cons idx l ih =>
    dsimp only [ctrlFlipList] at ih ⊢
    rw [List.filterMap_cons]
    split_ifs <;> simp <;> omega

private lemma ctrlFlipGates_length_le (m L : ℕ) (k : Fin m → Fin (L + 1)) :
    (ctrlFlipGates m L k).length ≤ m * Nat.clog 2 (L + 1) := by
  calc (ctrlFlipGates m L k).length
      ≤ (List.finRange (m * Nat.clog 2 (L + 1))).length := ctrlFlipList_length_le m L k _
    _ = m * Nat.clog 2 (L + 1) := List.length_finRange

private def flipMaskState {m L : ℕ} (k : Fin m → Fin (L + 1))
    (l : List (Fin (m * Nat.clog 2 (L + 1)))) (s : Fin (2 ^ bernsteinQubits m L)) :
    Fin (2 ^ bernsteinQubits m L) :=
  (bitsEquiv (bernsteinQubits m L)).symm fun i ↦
    if ∃ idx ∈ l, allRegQubit m L idx = i ∧ expectedRegBit m L k idx = 0 then
      1 - bitsEquiv (bernsteinQubits m L) s i
    else bitsEquiv (bernsteinQubits m L) s i

private lemma flipMaskState_flipBit {m L : ℕ} (k : Fin m → Fin (L + 1))
    {idx₀ : Fin (m * Nat.clog 2 (L + 1))} {l : List (Fin (m * Nat.clog 2 (L + 1)))}
    (hnotin : idx₀ ∉ l) (hexp : expectedRegBit m L k idx₀ = 0)
    (r : Fin (2 ^ bernsteinQubits m L)) :
    flipMaskState k l (flipBit r (allRegQubit m L idx₀)) =
      flipMaskState k (idx₀ :: l) r := by
  apply (bitsEquiv (bernsteinQubits m L)).injective
  funext i
  simp only [flipMaskState, Equiv.apply_symm_apply]
  by_cases hi0 : i = allRegQubit m L idx₀
  · subst hi0
    have hnot_l : ¬ ∃ idx ∈ l, allRegQubit m L idx = allRegQubit m L idx₀ ∧
        expectedRegBit m L k idx = 0 := by
      rintro ⟨idx, hmem, heq, _⟩
      exact hnotin ((allRegQubit_inj m L heq) ▸ hmem)
    have hin_cons : ∃ idx ∈ idx₀ :: l, allRegQubit m L idx = allRegQubit m L idx₀ ∧
        expectedRegBit m L k idx = 0 := ⟨idx₀, List.mem_cons_self, rfl, hexp⟩
    simp only [eq_false hnot_l, eq_true hin_cons, ↓reduceIte, bitsEquiv_flipBit_self]
  · have hiff : (∃ idx ∈ l, allRegQubit m L idx = i ∧ expectedRegBit m L k idx = 0) ↔
        (∃ idx ∈ idx₀ :: l, allRegQubit m L idx = i ∧ expectedRegBit m L k idx = 0) := by
      constructor
      · rintro ⟨idx, hmem, h1, h2⟩
        exact ⟨idx, List.mem_cons_of_mem idx₀ hmem, h1, h2⟩
      · rintro ⟨idx, hmem, h1, h2⟩
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact absurd h1.symm hi0
        · exact ⟨idx, hmem', h1, h2⟩
    simp only [hiff, bitsEquiv_flipBit_of_ne r hi0]

private lemma ctrlFlipList_mulVec {m L : ℕ} (k : Fin m → Fin (L + 1))
    (l : List (Fin (m * Nat.clog 2 (L + 1)))) (hl : l.Nodup)
    (v : Fin (2 ^ bernsteinQubits m L) → ℂ) (r : Fin (2 ^ bernsteinQubits m L)) :
    ((evalGateList (ctrlFlipList m L k l)).mulVec v) r = v (flipMaskState k l r) := by
  induction l generalizing r with
  | nil =>
    simp only [ctrlFlipList, List.filterMap_nil, evalGateList_nil, Matrix.one_mulVec]
    congr 1
    apply (bitsEquiv (bernsteinQubits m L)).injective
    funext i
    simp [flipMaskState]
  | cons idx₀ l' ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨hnotin, hl'⟩ := hl
    dsimp only [ctrlFlipList]
    rw [List.filterMap_cons]
    by_cases hexp : expectedRegBit m L k idx₀ = 0
    · simp only [eq_true hexp, ↓reduceIte, evalGateList_cons, ← Matrix.mulVec_mulVec,
        pauliX_mulVec]
      change ((evalGateList (ctrlFlipList m L k l')).mulVec v)
        (flipBit r (allRegQubit m L idx₀)) = _
      rw [ih hl' (flipBit r (allRegQubit m L idx₀)), flipMaskState_flipBit k hnotin hexp r]
    · simp only [eq_false hexp, ↓reduceIte]
      change ((evalGateList (ctrlFlipList m L k l')).mulVec v) r = _
      rw [ih hl' r]
      congr 1
      apply (bitsEquiv (bernsteinQubits m L)).injective
      funext i
      simp only [flipMaskState, Equiv.apply_symm_apply]
      have hiff : (∃ idx ∈ l', allRegQubit m L idx = i ∧ expectedRegBit m L k idx = 0) ↔
          (∃ idx ∈ idx₀ :: l', allRegQubit m L idx = i ∧ expectedRegBit m L k idx = 0) := by
        constructor
        · rintro ⟨idx, hm, h1, h2⟩; exact ⟨idx, List.mem_cons_of_mem idx₀ hm, h1, h2⟩
        · rintro ⟨idx, hm, h1, h2⟩
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact absurd h2 hexp
          · exact ⟨idx, hm', h1, h2⟩
      simp only [hiff]

private def ctrlFlipState (m L : ℕ) (k : Fin m → Fin (L + 1))
    (s : Fin (2 ^ bernsteinQubits m L)) : Fin (2 ^ bernsteinQubits m L) :=
  flipMaskState k (List.finRange (m * Nat.clog 2 (L + 1))) s

private lemma ctrlFlipGates_mulVec {m L : ℕ} (k : Fin m → Fin (L + 1))
    (v : Fin (2 ^ bernsteinQubits m L) → ℂ) (r : Fin (2 ^ bernsteinQubits m L)) :
    ((evalGateList (ctrlFlipGates m L k)).mulVec v) r = v (ctrlFlipState m L k r) :=
  ctrlFlipList_mulVec k _ (List.nodup_finRange _) v r

private lemma ctrlFlipState_invol (m L : ℕ) (k : Fin m → Fin (L + 1))
    (s : Fin (2 ^ bernsteinQubits m L)) :
    ctrlFlipState m L k (ctrlFlipState m L k s) = s := by
  apply (bitsEquiv (bernsteinQubits m L)).injective
  funext i
  simp only [ctrlFlipState, flipMaskState, Equiv.apply_symm_apply]
  split_ifs
  · rcases fin2_cases (bitsEquiv (bernsteinQubits m L) s i) with h | h <;> simp [h]
  · rfl

private lemma ctrlFlipState_bit_reg (m L : ℕ) (k : Fin m → Fin (L + 1))
    (s : Fin (2 ^ bernsteinQubits m L)) (idx : Fin (m * Nat.clog 2 (L + 1))) :
    bitsEquiv (bernsteinQubits m L) (ctrlFlipState m L k s) (allRegQubit m L idx) = 1 ↔
      bitsEquiv (bernsteinQubits m L) s (allRegQubit m L idx) = expectedRegBit m L k idx := by
  simp only [ctrlFlipState, flipMaskState, Equiv.apply_symm_apply]
  have hmem : (∃ idx' ∈ List.finRange (m * Nat.clog 2 (L + 1)),
      allRegQubit m L idx' = allRegQubit m L idx ∧ expectedRegBit m L k idx' = 0) ↔
      expectedRegBit m L k idx = 0 := by
    constructor
    · rintro ⟨idx', _, heq, hexp⟩
      rw [allRegQubit_inj m L heq] at hexp; exact hexp
    · intro hexp
      exact ⟨idx, List.mem_finRange idx, rfl, hexp⟩
  simp only [hmem]
  rcases fin2_cases (expectedRegBit m L k idx) with he | he <;>
    rcases fin2_cases (bitsEquiv (bernsteinQubits m L) s (allRegQubit m L idx)) with hs | hs <;>
    simp [he, hs]

private lemma ctrlFlipState_bit_tgt (m L : ℕ) (k : Fin m → Fin (L + 1))
    (s : Fin (2 ^ bernsteinQubits m L)) :
    bitsEquiv (bernsteinQubits m L) (ctrlFlipState m L k s) (tgtQubit m L) =
      bitsEquiv (bernsteinQubits m L) s (tgtQubit m L) := by
  have hnot : ¬ ∃ idx ∈ List.finRange (m * Nat.clog 2 (L + 1)),
      allRegQubit m L idx = tgtQubit m L ∧ expectedRegBit m L k idx = 0 := by
    rintro ⟨idx, _, h, _⟩
    exact allRegQubit_ne_tgt m L idx h
  simp only [ctrlFlipState, flipMaskState, Equiv.apply_symm_apply, eq_false hnot, ↓reduceIte]

private lemma ctrlFlipState_bit_anc (m L : ℕ) (k : Fin m → Fin (L + 1))
    (s : Fin (2 ^ bernsteinQubits m L)) :
    bitsEquiv (bernsteinQubits m L) (ctrlFlipState m L k s) (ancQubit m L) =
      bitsEquiv (bernsteinQubits m L) s (ancQubit m L) := by
  have hnot : ¬ ∃ idx ∈ List.finRange (m * Nat.clog 2 (L + 1)),
      allRegQubit m L idx = ancQubit m L ∧ expectedRegBit m L k idx = 0 := by
    rintro ⟨idx, _, h, _⟩
    exact allRegQubit_ne_anc m L idx h
  simp only [ctrlFlipState, flipMaskState, Equiv.apply_symm_apply, eq_false hnot, ↓reduceIte]

private lemma ctrlFlipState_setBit_tgt (m L : ℕ) (k : Fin m → Fin (L + 1))
    (s : Fin (2 ^ bernsteinQubits m L)) (t : Fin 2) :
    setBit (ctrlFlipState m L k s) (tgtQubit m L) t =
      ctrlFlipState m L k (setBit s (tgtQubit m L) t) := by
  apply (bitsEquiv (bernsteinQubits m L)).injective
  funext i
  by_cases hi : i = tgtQubit m L
  · subst hi; simp [ctrlFlipState_bit_tgt]
  · simp only [ctrlFlipState, flipMaskState, Equiv.apply_symm_apply, bitsEquiv_setBit_of_ne _ hi]

private lemma ctrlFlipState_all_ones_iff (m L : ℕ) (k : Fin m → Fin (L + 1))
    (s : Fin (2 ^ bernsteinQubits m L)) :
    (∀ idx : Fin (m * Nat.clog 2 (L + 1)),
        bitsEquiv (bernsteinQubits m L) (ctrlFlipState m L k s) (allRegQubit m L idx) = 1) ↔
      (∀ j : Fin m, regVal (regQubit m L j) s =
        ⟨(k j).1, lt_of_lt_of_le (k j).2 (Nat.le_pow_clog (by norm_num : 1 < 2) (L + 1))⟩) := by
  simp_rw [ctrlFlipState_bit_reg]
  constructor
  · intro h j
    apply (bitsEquiv (Nat.clog 2 (L + 1))).injective
    funext d
    have hidx := h (flatRegEquiv m (Nat.clog 2 (L + 1)) (j, d))
    simpa [regQubit, allRegQubit, expectedRegBit] using hidx
  · intro h idx
    let p := (flatRegEquiv m (Nat.clog 2 (L + 1))).symm idx
    have hp : flatRegEquiv m (Nat.clog 2 (L + 1)) p = idx :=
      (flatRegEquiv m (Nat.clog 2 (L + 1))).apply_symm_apply idx
    have hj := congr_fun (congr_arg (bitsEquiv (Nat.clog 2 (L + 1))) (h p.1)) p.2
    simp only [bitsEquiv_regVal] at hj
    simpa [expectedRegBit, p, regQubit, allRegQubit, hp] using hj

private noncomputable def singleParamGates (m L : ℕ)
    (θ₁ θ₂ : (Fin m → Fin (L + 1)) → ℝ) (k : Fin m → Fin (L + 1)) :
    List (ElemGate (bernsteinQubits m L)) :=
  let nb := m * Nat.clog 2 (L + 1)
  ctrlFlipGates m L k ++
    mcRotGates rotZU nb (allRegQubit m L) (tgtQubit m L) (ancQubit m L)
      (allRegQubit_inj m L) (allRegQubit_ne_tgt m L) (allRegQubit_ne_anc m L)
      (tgtQubit_ne_anc m L) (θ₁ k) ++
    mcRotGates rotYU nb (allRegQubit m L) (tgtQubit m L) (ancQubit m L)
      (allRegQubit_inj m L) (allRegQubit_ne_tgt m L) (allRegQubit_ne_anc m L)
      (tgtQubit_ne_anc m L) (θ₂ k) ++
    ctrlFlipGates m L k

private lemma singleParamGates_length_le (m L : ℕ)
    (θ₁ θ₂ : (Fin m → Fin (L + 1)) → ℝ) (k : Fin m → Fin (L + 1)) :
    (singleParamGates m L θ₁ θ₂ k).length ≤ 84 * bernsteinQubits m L := by
  have hf := ctrlFlipGates_length_le m L k
  have hz := mcRotGates_length rotZU (m * Nat.clog 2 (L + 1)) (allRegQubit m L)
    (tgtQubit m L) (ancQubit m L) (allRegQubit_inj m L) (allRegQubit_ne_tgt m L)
    (allRegQubit_ne_anc m L) (tgtQubit_ne_anc m L) (θ₁ k)
  have hy := mcRotGates_length rotYU (m * Nat.clog 2 (L + 1)) (allRegQubit m L)
    (tgtQubit m L) (ancQubit m L) (allRegQubit_inj m L) (allRegQubit_ne_tgt m L)
    (allRegQubit_ne_anc m L) (tgtQubit_ne_anc m L) (θ₂ k)
  calc (singleParamGates m L θ₁ θ₂ k).length
      = (ctrlFlipGates m L k).length +
          (mcRotGates rotZU (m * Nat.clog 2 (L + 1)) (allRegQubit m L) (tgtQubit m L)
            (ancQubit m L) (allRegQubit_inj m L) (allRegQubit_ne_tgt m L)
            (allRegQubit_ne_anc m L) (tgtQubit_ne_anc m L) (θ₁ k)).length +
          (mcRotGates rotYU (m * Nat.clog 2 (L + 1)) (allRegQubit m L) (tgtQubit m L)
            (ancQubit m L) (allRegQubit_inj m L) (allRegQubit_ne_tgt m L)
            (allRegQubit_ne_anc m L) (tgtQubit_ne_anc m L) (θ₂ k)).length +
          (ctrlFlipGates m L k).length := by
        simp only [singleParamGates, List.length_append]
    _ ≤ m * Nat.clog 2 (L + 1) + (40 * (m * Nat.clog 2 (L + 1)) + 46) +
          (40 * (m * Nat.clog 2 (L + 1)) + 46) + m * Nat.clog 2 (L + 1) := by
        omega
    _ ≤ 84 * bernsteinQubits m L := by
        dsimp only [bernsteinQubits]; omega

private lemma singleParamGates_mulVec {m L : ℕ}
    (θ₁ θ₂ : (Fin m → Fin (L + 1)) → ℝ) (k : Fin m → Fin (L + 1))
    (v : Fin (2 ^ bernsteinQubits m L) → ℂ)
    (hv : ∀ s, bitsEquiv (bernsteinQubits m L) s (ancQubit m L) ≠ 0 → v s = 0)
    (r : Fin (2 ^ bernsteinQubits m L)) :
    ((evalGateList (singleParamGates m L θ₁ θ₂ k)).mulVec v) r =
      if bitsEquiv (bernsteinQubits m L) r (ancQubit m L) = 0 then
        if ∀ j : Fin m, regVal (regQubit m L j) r =
            ⟨(k j).1, lt_of_lt_of_le (k j).2 (Nat.le_pow_clog (by norm_num : 1 < 2) (L + 1))⟩ then
          ∑ t : Fin 2, (rotZ (θ₁ k) * rotY (θ₂ k))
            (bitsEquiv (bernsteinQubits m L) r (tgtQubit m L)) t *
            v (setBit r (tgtQubit m L) t)
        else v r
      else 0 := by
  dsimp only [singleParamGates]
  simp only [evalGateList_append, ← Matrix.mulVec_mulVec, ctrlFlipGates_mulVec]
  let u1 := (evalGateList (ctrlFlipGates m L k)).mulVec v
  have hu1_eq : ∀ s, u1 s = v (ctrlFlipState m L k s) := fun s ↦ ctrlFlipGates_mulVec k v s
  have hu1_zero : ∀ s, bitsEquiv (bernsteinQubits m L) s (ancQubit m L) ≠ 0 → u1 s = 0 :=
    fun s hs ↦ by rw [hu1_eq, hv _ (by rwa [ctrlFlipState_bit_anc])]
  let u2 := (evalGateList (mcRotGates rotYU (m * Nat.clog 2 (L + 1)) (allRegQubit m L)
    (tgtQubit m L) (ancQubit m L) (allRegQubit_inj m L) (allRegQubit_ne_tgt m L)
    (allRegQubit_ne_anc m L) (tgtQubit_ne_anc m L) (θ₂ k))).mulVec u1
  have hu2_spec := mcRotGates_mulVec rotYU (fun a b ↦ by simp [rotY_add])
    (fun a ↦ by simp [pauliX_mul_rotY_mul_pauliX]) (by simp [rotY_zero])
    (m * Nat.clog 2 (L + 1)) (allRegQubit m L) (tgtQubit m L) (ancQubit m L)
    (allRegQubit_inj m L) (allRegQubit_ne_tgt m L) (allRegQubit_ne_anc m L)
    (tgtQubit_ne_anc m L) (θ₂ k) u1
  have hu2_zero : ∀ s, bitsEquiv (bernsteinQubits m L) s (ancQubit m L) ≠ 0 → u2 s = 0 :=
    fun s hs ↦ (hu2_spec s).2 hu1_zero hs
  have hu3_spec := mcRotGates_mulVec rotZU (fun a b ↦ by simp [rotZ_add])
    (fun a ↦ by simp [pauliX_mul_rotZ_mul_pauliX]) (by simp [rotZ_zero])
    (m * Nat.clog 2 (L + 1)) (allRegQubit m L) (tgtQubit m L) (ancQubit m L)
    (allRegQubit_inj m L) (allRegQubit_ne_tgt m L) (allRegQubit_ne_anc m L)
    (tgtQubit_ne_anc m L) (θ₁ k) u2 (ctrlFlipState m L k r)
  have hset_idem : ∀ (s : Fin (2 ^ bernsteinQubits m L)) (b₁ b₂ : Fin 2),
      setBit (setBit s (tgtQubit m L) b₁) (tgtQubit m L) b₂ = setBit s (tgtQubit m L) b₂ :=
    fun s b₁ b₂ ↦ by
      apply (bitsEquiv (bernsteinQubits m L)).injective; ext i
      by_cases hi : i = tgtQubit m L
      · subst hi; simp
      · simp [hi]
  by_cases hanc : bitsEquiv (bernsteinQubits m L) r (ancQubit m L) = 0
  · simp only [eq_true hanc, ↓reduceIte]
    have hanc' : bitsEquiv (bernsteinQubits m L) (ctrlFlipState m L k r) (ancQubit m L) = 0 := by
      rwa [ctrlFlipState_bit_anc]
    have hu3 := hu3_spec.1 hanc'
    change ((evalGateList (mcRotGates rotZU _ _ _ _ _ _ _ _ _)).mulVec u2)
        (ctrlFlipState m L k r) = _
    rw [hu3]
    simp only [ctrlFlipState_all_ones_iff, rotZU_coe, rotYU_coe] at hu2_spec ⊢
    by_cases hmatch : ∀ j : Fin m, regVal (regQubit m L j) r =
        ⟨(k j).1, lt_of_lt_of_le (k j).2 (Nat.le_pow_clog (by norm_num : 1 < 2) (L + 1))⟩
    · simp only [eq_true hmatch, ↓reduceIte]
      have h_eq : ∀ t : Fin 2, u2 (setBit (ctrlFlipState m L k r) (tgtQubit m L) t) =
          ∑ t' : Fin 2, rotY (θ₂ k) t t' * v (setBit r (tgtQubit m L) t') := fun t ↦ by
        have hanc_t : bitsEquiv (bernsteinQubits m L)
            (setBit (ctrlFlipState m L k r) (tgtQubit m L) t) (ancQubit m L) = 0 := by
          rw [bitsEquiv_setBit_of_ne _ (tgtQubit_ne_anc m L).symm, ctrlFlipState_bit_anc]
          exact hanc
        have hall_t : ∀ idx : Fin (m * Nat.clog 2 (L + 1)),
            bitsEquiv (bernsteinQubits m L)
              (setBit (ctrlFlipState m L k r) (tgtQubit m L) t) (allRegQubit m L idx) = 1 :=
          fun idx ↦ by
            rw [bitsEquiv_setBit_of_ne _ (allRegQubit_ne_tgt m L idx),
              (ctrlFlipState_all_ones_iff m L k r).mpr hmatch idx]
        dsimp only [u2]
        rw [(hu2_spec _).1 hanc_t]
        simp only [eq_true hall_t, ↓reduceIte]
        rw [bitsEquiv_setBit_self]
        refine Finset.sum_congr rfl fun t' _ ↦ ?_
        rw [hu1_eq, hset_idem, ctrlFlipState_setBit_tgt, ctrlFlipState_invol]
      simp_rw [h_eq, ctrlFlipState_bit_tgt]
      change ∑ t : Fin 2, rotZ (θ₁ k) (bitsEquiv (bernsteinQubits m L) r (tgtQubit m L)) t *
          ∑ t' : Fin 2, rotY (θ₂ k) t t' * v (setBit r (tgtQubit m L) t') =
        ∑ t' : Fin 2, (rotZ (θ₁ k) * rotY (θ₂ k))
          (bitsEquiv (bernsteinQubits m L) r (tgtQubit m L)) t' *
          v (setBit r (tgtQubit m L) t')
      simp only [Fin.sum_univ_two, Matrix.mul_apply]
      ring
    · simp only [eq_false hmatch, ↓reduceIte]
      dsimp only [u2]
      rw [(hu2_spec _).1 hanc']
      simp only [ctrlFlipState_all_ones_iff, eq_false hmatch, ↓reduceIte]
      rw [hu1_eq, ctrlFlipState_invol]
  · simp only [eq_false hanc, ↓reduceIte]
    exact hu3_spec.2 hu2_zero (by rwa [ctrlFlipState_bit_anc])

private noncomputable def indexList (m L : ℕ) : List (Fin m → Fin (L + 1)) :=
  List.ofFn (Fintype.equivFin (Fin m → Fin (L + 1))).symm

private lemma indexList_nodup (m L : ℕ) : (indexList m L).Nodup :=
  List.nodup_ofFn.mpr (Fintype.equivFin (Fin m → Fin (L + 1))).symm.injective

private lemma mem_indexList (m L : ℕ) (k : Fin m → Fin (L + 1)) : k ∈ indexList m L :=
  List.mem_ofFn.mpr ⟨Fintype.equivFin (Fin m → Fin (L + 1)) k, Equiv.symm_apply_apply _ k⟩

private lemma indexList_length (m L : ℕ) : (indexList m L).length = (L + 1) ^ m := by
  simp [indexList]

private noncomputable def paramListGates (m L : ℕ)
    (θ₁ θ₂ : (Fin m → Fin (L + 1)) → ℝ) (ks : List (Fin m → Fin (L + 1))) :
    List (ElemGate (bernsteinQubits m L)) :=
  ks.flatMap (singleParamGates m L θ₁ θ₂)

private lemma paramListGates_length_le (m L : ℕ)
    (θ₁ θ₂ : (Fin m → Fin (L + 1)) → ℝ) (ks : List (Fin m → Fin (L + 1))) :
    (paramListGates m L θ₁ θ₂ ks).length ≤ 84 * bernsteinQubits m L * ks.length := by
  induction ks with
  | nil => simp [paramListGates]
  | cons k ks ih =>
    simp only [paramListGates, List.flatMap_cons, List.length_append, List.length_cons]
    have hs := singleParamGates_length_le m L θ₁ θ₂ k
    dsimp [paramListGates] at ih
    rw [Nat.mul_succ]
    omega

private lemma paramListGates_mulVec {m L : ℕ}
    (θ₁ θ₂ : (Fin m → Fin (L + 1)) → ℝ) (ks : List (Fin m → Fin (L + 1))) (hks : ks.Nodup)
    (v : Fin (2 ^ bernsteinQubits m L) → ℂ)
    (hv : ∀ s, bitsEquiv (bernsteinQubits m L) s (ancQubit m L) ≠ 0 → v s = 0)
    (r : Fin (2 ^ bernsteinQubits m L)) :
    (bitsEquiv (bernsteinQubits m L) r (ancQubit m L) ≠ 0 →
      ((evalGateList (paramListGates m L θ₁ θ₂ ks)).mulVec v) r = 0) ∧
    (bitsEquiv (bernsteinQubits m L) r (ancQubit m L) = 0 →
      ∀ k ∈ ks, (∀ j : Fin m, regVal (regQubit m L j) r =
        ⟨(k j).1, lt_of_lt_of_le (k j).2 (Nat.le_pow_clog (by norm_num : 1 < 2) (L + 1))⟩) →
      ((evalGateList (paramListGates m L θ₁ θ₂ ks)).mulVec v) r =
        ∑ t : Fin 2, (rotZ (θ₁ k) * rotY (θ₂ k))
          (bitsEquiv (bernsteinQubits m L) r (tgtQubit m L)) t *
          v (setBit r (tgtQubit m L) t)) ∧
    (bitsEquiv (bernsteinQubits m L) r (ancQubit m L) = 0 →
      (∀ k ∈ ks, ¬ ∀ j : Fin m, regVal (regQubit m L j) r =
        ⟨(k j).1, lt_of_lt_of_le (k j).2 (Nat.le_pow_clog (by norm_num : 1 < 2) (L + 1))⟩) →
      ((evalGateList (paramListGates m L θ₁ θ₂ ks)).mulVec v) r = v r) := by
  induction ks generalizing r with
  | nil =>
    refine ⟨fun hr ↦ ?_, fun _ _ hk ↦ absurd hk (List.not_mem_nil), fun _ _ ↦ ?_⟩
    · simp only [paramListGates, List.flatMap_nil, evalGateList_nil, Matrix.one_mulVec]
      exact hv r hr
    · simp [paramListGates]
  | cons k₀ ks' ih =>
    rw [List.nodup_cons] at hks
    obtain ⟨hk0_notin, hks'⟩ := hks
    dsimp only [paramListGates]
    rw [List.flatMap_cons, evalGateList_append, ← Matrix.mulVec_mulVec]
    let w := (evalGateList (paramListGates m L θ₁ θ₂ ks')).mulVec v
    have hw_zero : ∀ s, bitsEquiv (bernsteinQubits m L) s (ancQubit m L) ≠ 0 → w s = 0 :=
      fun s hs ↦ (ih hks' s).1 hs
    refine ⟨fun hr ↦ ?_, fun hanc k hk hmatch ↦ ?_, fun hanc hno ↦ ?_⟩
    · change ((evalGateList (singleParamGates m L θ₁ θ₂ k₀)).mulVec w) r = 0
      rw [singleParamGates_mulVec θ₁ θ₂ k₀ w hw_zero r]; simp [hr]
    · change ((evalGateList (singleParamGates m L θ₁ θ₂ k₀)).mulVec w) r = _
      rw [singleParamGates_mulVec θ₁ θ₂ k₀ w hw_zero r]
      simp only [eq_true hanc, ↓reduceIte]
      rcases List.mem_cons.mp hk with rfl | hk'
      · simp only [eq_true hmatch, ↓reduceIte]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        congr 1
        have hanc_t : bitsEquiv (bernsteinQubits m L)
            (setBit r (tgtQubit m L) t) (ancQubit m L) = 0 := by
          rw [bitsEquiv_setBit_of_ne r (tgtQubit_ne_anc m L).symm t]
          exact hanc
        have hno_t : ∀ k' ∈ ks', ¬ ∀ j : Fin m,
            regVal (regQubit m L j) (setBit r (tgtQubit m L) t) =
              ⟨(k' j).1, lt_of_lt_of_le (k' j).2 (Nat.le_pow_clog (by norm_num : 1 < 2) (L + 1))⟩ :=
          fun k' hk' hm' ↦ by
            apply hk0_notin
            have heq : k' = k := funext fun j ↦ Fin.ext (by
              have h1 := congr_arg Fin.val (hmatch j)
              have h2 := congr_arg Fin.val (hm' j)
              have hreg : regVal (regQubit m L j) (setBit r (tgtQubit m L) t) =
                  regVal (regQubit m L j) r := by
                apply (bitsEquiv (Nat.clog 2 (L + 1))).injective
                funext d
                simp [bitsEquiv_setBit_of_ne r (regQubit_ne_tgt m L j d) t]
              rw [hreg] at h2
              exact h2.symm.trans h1)
            rwa [← heq]
        exact (ih hks' (setBit r (tgtQubit m L) t)).2.2 hanc_t hno_t
      · have hnot0 : ¬ ∀ j : Fin m, regVal (regQubit m L j) r =
            ⟨(k₀ j).1, lt_of_lt_of_le (k₀ j).2
              (Nat.le_pow_clog (by norm_num : 1 < 2) (L + 1))⟩ := fun hm0 ↦ by
          apply hk0_notin
          have heq : k = k₀ := funext fun j ↦ Fin.ext (by
            have h1 := congr_arg Fin.val (hmatch j)
            have h2 := congr_arg Fin.val (hm0 j)
            exact h1.symm.trans h2)
          rwa [← heq]
        simp only [eq_false hnot0, ↓reduceIte]
        exact (ih hks' r).2.1 hanc k hk' hmatch
    · change ((evalGateList (singleParamGates m L θ₁ θ₂ k₀)).mulVec w) r = _
      rw [singleParamGates_mulVec θ₁ θ₂ k₀ w hw_zero r]
      have hnot0 : ¬ ∀ j : Fin m, regVal (regQubit m L j) r =
          ⟨(k₀ j).1, lt_of_lt_of_le (k₀ j).2
            (Nat.le_pow_clog (by norm_num : 1 < 2) (L + 1))⟩ :=
        hno k₀ List.mem_cons_self
      simp only [eq_true hanc, eq_false hnot0, ↓reduceIte]
      exact (ih hks' r).2.2 hanc fun k' hk' ↦ hno k' (List.mem_cons_of_mem k₀ hk')

private noncomputable def paramGates (m L : ℕ)
    (θ₁ θ₂ : (Fin m → Fin (L + 1)) → ℝ) : List (ElemGate (bernsteinQubits m L)) :=
  paramListGates m L θ₁ θ₂ (indexList m L)

private lemma paramGates_length_le (m L : ℕ) (θ₁ θ₂ : (Fin m → Fin (L + 1)) → ℝ) :
    (paramGates m L θ₁ θ₂).length ≤ 84 * bernsteinQubits m L * (L + 1) ^ m := by
  calc (paramGates m L θ₁ θ₂).length
      ≤ 84 * bernsteinQubits m L * (indexList m L).length :=
          paramListGates_length_le m L θ₁ θ₂ (indexList m L)
    _ = 84 * bernsteinQubits m L * (L + 1) ^ m := by rw [indexList_length]

/-- Explicit elementary 1-qubit and 2-qubit gate list decomposing `bernsteinCircuit m L θ₁ θ₂ x`. -/
noncomputable def bernsteinGateList (m L : ℕ)
    (θ₁ θ₂ : (Fin m → Fin (L + 1)) → ℝ) (x : Cube m) : List (ElemGate (bernsteinQubits m L)) :=
  adjGateList (prepGates m L x) ++ paramGates m L θ₁ θ₂ ++ prepGates m L x

/-- Unitary matrix `W_L(x, θ) ∈ U(2^q)` realized by `bernsteinGateList m L θ₁ θ₂ x`. -/
noncomputable def bernsteinCircuit (m L : ℕ) (θ₁ θ₂ : (Fin m → Fin (L + 1)) → ℝ)
    (x : Cube m) : Matrix (Fin (2 ^ bernsteinQubits m L)) (Fin (2 ^ bernsteinQubits m L)) ℂ :=
  evalGateList (bernsteinGateList m L θ₁ θ₂ x)

/-- Evaluation formula for `bernsteinCircuit`. -/
theorem bernsteinCircuit_eq (m L : ℕ) (θ₁ θ₂ : (Fin m → Fin (L + 1)) → ℝ) (x : Cube m) :
    bernsteinCircuit m L θ₁ θ₂ x = evalGateList (bernsteinGateList m L θ₁ θ₂ x) := by rfl

/-- The elementary 1- and 2-qubit gate count of `bernsteinGateList m L θ₁ θ₂ x` is at most
`bernsteinDepthBound m L = 108 * bernsteinQubits m L * (L + 1)^m`. -/
theorem bernsteinGateList_length_le (m L : ℕ)
    (θ₁ θ₂ : (Fin m → Fin (L + 1)) → ℝ) (x : Cube m) :
    (bernsteinGateList m L θ₁ θ₂ x).length ≤ bernsteinDepthBound m L := by
  simp only [bernsteinGateList, List.length_append, adjGateList_length]
  have hp := prepGates_length_le m L x
  have hpar := paramGates_length_le m L θ₁ θ₂
  dsimp only [bernsteinDepthBound]
  calc (prepGates m L x).length + (paramGates m L θ₁ θ₂).length + (prepGates m L x).length
      ≤ 6 * bernsteinQubits m L * (L + 1) ^ m + 84 * bernsteinQubits m L * (L + 1) ^ m +
          6 * bernsteinQubits m L * (L + 1) ^ m := by omega
    _ ≤ 108 * bernsteinQubits m L * (L + 1) ^ m := by linarith

/-- `bernsteinCircuit m L θ₁ θ₂ x` is unitary in `U(2 ^ bernsteinQubits m L)`. -/
theorem bernsteinCircuit_mem_unitaryGroup (m L : ℕ)
    (θ₁ θ₂ : (Fin m → Fin (L + 1)) → ℝ) (x : Cube m) :
    bernsteinCircuit m L θ₁ θ₂ x ∈ Matrix.unitaryGroup (Fin (2 ^ bernsteinQubits m L)) ℂ :=
  evalGateList_mem_unitaryGroup (bernsteinGateList m L θ₁ θ₂ x)

private def stateOfIndex (m L : ℕ) (k : Fin m → Fin (L + 1)) : Fin (2 ^ bernsteinQubits m L) :=
  (bitsEquiv (bernsteinQubits m L)).symm fun i ↦
    if h : i.1 < m * Nat.clog 2 (L + 1) then expectedRegBit m L k ⟨i.1, h⟩ else 0

private lemma stateOfIndex_tgt (m L : ℕ) (k : Fin m → Fin (L + 1)) :
    bitsEquiv (bernsteinQubits m L) (stateOfIndex m L k) (tgtQubit m L) = 0 := by
  simp [stateOfIndex, tgtQubit]

private lemma stateOfIndex_anc (m L : ℕ) (k : Fin m → Fin (L + 1)) :
    bitsEquiv (bernsteinQubits m L) (stateOfIndex m L k) (ancQubit m L) = 0 := by
  simp [stateOfIndex, ancQubit]

private lemma stateOfIndex_regVal (m L : ℕ) (k : Fin m → Fin (L + 1)) (j : Fin m) :
    regVal (regQubit m L j) (stateOfIndex m L k) =
      ⟨(k j).1, lt_of_lt_of_le (k j).2 (Nat.le_pow_clog (by norm_num : 1 < 2) (L + 1))⟩ := by
  apply (bitsEquiv (Nat.clog 2 (L + 1))).injective
  funext d
  simp only [bitsEquiv_regVal, stateOfIndex, Equiv.apply_symm_apply]
  have hlt : (regQubit m L j d).1 < m * Nat.clog 2 (L + 1) :=
    (flatRegEquiv m (Nat.clog 2 (L + 1)) (j, d)).2
  split_ifs
  have hidx : (⟨(regQubit m L j d).1, hlt⟩ : Fin (m * Nat.clog 2 (L + 1))) =
      flatRegEquiv m (Nat.clog 2 (L + 1)) (j, d) := Fin.ext rfl
  simp [expectedRegBit, hidx]

private lemma stateOfIndex_inj (m L : ℕ) : Function.Injective (stateOfIndex m L) := by
  intro k₁ k₂ h
  funext j
  apply Fin.ext
  have := congr_arg (fun s ↦ (regVal (regQubit m L j) s).1) h
  simpa [stateOfIndex_regVal] using this

private lemma clearRegs_finRange_eq_zero_iff {m L : ℕ} (r : Fin (2 ^ bernsteinQubits m L)) :
    clearRegs m L (List.finRange m) r = 0 ↔
      bitsEquiv (bernsteinQubits m L) r (tgtQubit m L) = 0 ∧
        bitsEquiv (bernsteinQubits m L) r (ancQubit m L) = 0 := by
  constructor
  · intro h
    constructor
    · have hnot : ¬ ∃ j ∈ List.finRange m, ∃ d, regQubit m L j d = tgtQubit m L := by
        rintro ⟨j, _, d, hd⟩; exact regQubit_ne_tgt m L j d hd
      have ht := congr_fun (congr_arg (bitsEquiv (bernsteinQubits m L)) h) (tgtQubit m L)
      simpa only [clearRegs, Equiv.apply_symm_apply, eq_false hnot, ↓reduceIte,
        bitsEquiv_zero] using ht
    · have hnot : ¬ ∃ j ∈ List.finRange m, ∃ d, regQubit m L j d = ancQubit m L := by
        rintro ⟨j, _, d, hd⟩; exact regQubit_ne_anc m L j d hd
      have ha := congr_fun (congr_arg (bitsEquiv (bernsteinQubits m L)) h) (ancQubit m L)
      simpa only [clearRegs, Equiv.apply_symm_apply, eq_false hnot, ↓reduceIte,
        bitsEquiv_zero] using ha
  · rintro ⟨htgt, hanc⟩
    apply (bitsEquiv (bernsteinQubits m L)).injective
    funext i
    rw [bitsEquiv_zero]
    simp only [clearRegs, Equiv.apply_symm_apply]
    by_cases hi : i.1 < m * Nat.clog 2 (L + 1)
    · let p := (flatRegEquiv m (Nat.clog 2 (L + 1))).symm ⟨i.1, hi⟩
      have hex : ∃ j ∈ List.finRange m, ∃ d, regQubit m L j d = i := by
        refine ⟨p.1, List.mem_finRange _, p.2, Fin.ext ?_⟩
        dsimp [regQubit, p]
        exact congr_arg Fin.val
          ((flatRegEquiv m (Nat.clog 2 (L + 1))).apply_symm_apply ⟨i.1, hi⟩)
      simp only [eq_true hex, ↓reduceIte]
    · have hi_ge : m * Nat.clog 2 (L + 1) ≤ i.1 := Nat.le_of_not_lt hi
      have hi_lt : i.1 < m * Nat.clog 2 (L + 1) + 2 := i.2
      have hnot : ¬ ∃ j ∈ List.finRange m, ∃ d, regQubit m L j d = i := by
        rintro ⟨j, _, d, rfl⟩
        have := (flatRegEquiv m (Nat.clog 2 (L + 1)) (j, d)).2
        dsimp [regQubit] at hi_ge
        omega
      simp only [eq_false hnot, ↓reduceIte]
      have hcases : i = tgtQubit m L ∨ i = ancQubit m L := by
        rcases Nat.lt_or_eq_of_le (show i.1 ≤ m * Nat.clog 2 (L + 1) + 1 by omega) with h | h
        · left; exact Fin.ext (by dsimp [tgtQubit]; omega)
        · right; exact Fin.ext (by dsimp [ancQubit]; omega)
      rcases hcases with rfl | rfl <;> assumption

/-- Exact evaluation of `circuitOutput (bernsteinCircuit m L θ₁ θ₂ x)` as the multivariate
Bernstein polynomial with coefficients `exp (i θ₁ k) * cos (θ₂ k)`. -/
theorem bernsteinCircuit_output_eq (m L : ℕ) (θ₁ θ₂ : (Fin m → Fin (L + 1)) → ℝ)
    (x : Cube m) :
    circuitOutput (bernsteinCircuit m L θ₁ θ₂ x) =
      ∑ k : Fin m → Fin (L + 1),
        ((∏ j : Fin m, bernstein L (k j) ⟨x.1 j, x.2 j⟩ : ℝ) : ℂ) *
          (Complex.exp (I * θ₁ k) * (Real.cos (θ₂ k) : ℂ)) := by
  let P := evalGateList (prepGates m L x)
  let M := evalGateList (paramGates m L θ₁ θ₂)
  let e0 : Fin (2 ^ bernsteinQubits m L) → ℂ := fun r ↦ if r = 0 then 1 else 0
  let ψ : Fin (2 ^ bernsteinQubits m L) → ℂ := P.mulVec e0
  have hP_e0 : ∀ r, P r 0 = ψ r := fun r ↦ by
    dsimp only [ψ, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single 0]
    · simp [e0]
    · intro c _ hc; simp [e0, hc]
    · intro hm; exact absurd (Finset.mem_univ 0) hm
  have hcirc : circuitOutput (bernsteinCircuit m L θ₁ θ₂ x) =
      ∑ r : Fin (2 ^ bernsteinQubits m L), star (ψ r) * (M.mulVec ψ) r := by
    rw [circuitOutput_eq]
    dsimp only [bernsteinCircuit, bernsteinGateList]
    rw [evalGateList_append, evalGateList_append, evalGateList_adjGateList, Matrix.mul_assoc]
    change (Pᴴ * (M * P)) 0 0 = _
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.conjTranspose_apply, hP_e0 r]
    congr 1
    rw [Matrix.mul_apply]
    dsimp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hP_e0 c]
  have hψ_eval : ∀ r, ψ r =
      if bitsEquiv (bernsteinQubits m L) r (tgtQubit m L) = 0 ∧
          bitsEquiv (bernsteinQubits m L) r (ancQubit m L) = 0 then
        ((∏ j : Fin m,
          Real.sqrt (bernsteinProb L ⟨x.1 j, x.2 j⟩ (regVal (regQubit m L j) r)) : ℝ) : ℂ)
      else 0 := fun r ↦ by
    dsimp only [ψ, P, prepGates]
    change ((evalGateList (prepListGates m L x (List.finRange m))).mulVec e0) r = _
    rw [prepListGates_mulVec x (List.finRange m) (List.nodup_finRange m) e0
      (fun s hs _ _ _ ↦ by
        have hs0 : s = 0 := by by_contra hne; simp [e0, hne] at hs
        subst hs0; simp) r]
    have hto : (List.finRange m).toFinset = Finset.univ := by ext j; simp
    rw [hto]
    dsimp only [e0]
    simp only [clearRegs_finRange_eq_zero_iff]
    split_ifs <;> simp
  have hψ_anc : ∀ s, bitsEquiv (bernsteinQubits m L) s (ancQubit m L) ≠ 0 → ψ s = 0 :=
    fun s hs ↦ by rw [hψ_eval]; simp [hs]
  have hψ_tgt : ∀ s, bitsEquiv (bernsteinQubits m L) s (tgtQubit m L) ≠ 0 → ψ s = 0 :=
    fun s hs ↦ by rw [hψ_eval]; simp [hs]
  rw [hcirc, ← Finset.sum_subset (s₁ := Finset.univ.image (stateOfIndex m L))
      (Finset.subset_univ _)]
  · rw [Finset.sum_image (fun k₁ _ k₂ _ hk ↦ stateOfIndex_inj m L hk)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hψ_k : ψ (stateOfIndex m L k) =
        ((∏ j : Fin m, Real.sqrt (bernstein L (k j) ⟨x.1 j, x.2 j⟩) : ℝ) : ℂ) := by
      rw [hψ_eval]
      simp only [stateOfIndex_tgt, stateOfIndex_anc, and_self, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [stateOfIndex_regVal]
      dsimp only [bernsteinProb]
      split_ifs with hlt
      · rfl
      · exact absurd (k j).2 hlt
    have hM_k : (M.mulVec ψ) (stateOfIndex m L k) =
        (Complex.exp (I * θ₁ k) * (Real.cos (θ₂ k) : ℂ)) * ψ (stateOfIndex m L k) := by
      dsimp only [M, paramGates]
      rw [(paramListGates_mulVec θ₁ θ₂ (indexList m L) (indexList_nodup m L) ψ hψ_anc
        (stateOfIndex m L k)).2.1 (stateOfIndex_anc m L k) k (mem_indexList m L k)
        (stateOfIndex_regVal m L k)]
      rw [stateOfIndex_tgt, Fin.sum_univ_two]
      have hs1 : ψ (setBit (stateOfIndex m L k) (tgtQubit m L) 1) = 0 :=
        hψ_tgt _ (by simp)
      have hs0 : setBit (stateOfIndex m L k) (tgtQubit m L) 0 = stateOfIndex m L k := by
        calc setBit (stateOfIndex m L k) (tgtQubit m L) 0
            = setBit (stateOfIndex m L k) (tgtQubit m L)
                (bitsEquiv (bernsteinQubits m L) (stateOfIndex m L k) (tgtQubit m L)) := by
              rw [stateOfIndex_tgt]
          _ = stateOfIndex m L k := setBit_self _ _
      have h00 : (rotZ (θ₁ k) * rotY (θ₂ k)) 0 0 =
          Complex.exp (I * θ₁ k) * (Real.cos (θ₂ k) : ℂ) := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, rotZ_apply_00]
      rw [hs1, mul_zero, add_zero, hs0, h00]
    rw [hM_k, hψ_k]
    simp only [Complex.star_def, Complex.conj_ofReal]
    rw [mul_comm (Complex.exp (I * θ₁ k) * (Real.cos (θ₂ k) : ℂ)), ← mul_assoc,
      ← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
    have hsq : ∏ j : Fin m,
        Real.sqrt (bernstein L (k j) ⟨x.1 j, x.2 j⟩) *
          Real.sqrt (bernstein L (k j) ⟨x.1 j, x.2 j⟩) =
        ∏ j : Fin m, bernstein L (k j) ⟨x.1 j, x.2 j⟩ :=
      Finset.prod_congr rfl fun j _ ↦ Real.mul_self_sqrt bernstein_nonneg
    rw [hsq]
  · intro r _ hr
    suffices h0 : ψ r = 0 by simp [h0]
    rw [hψ_eval]
    split_ifs with hta
    · have hex_ge : ∃ j : Fin m, L + 1 ≤ (regVal (regQubit m L j) r).1 := by
        by_contra hlt
        push Not at hlt
        apply hr
        rw [Finset.mem_image]
        let k : Fin m → Fin (L + 1) := fun j ↦ ⟨(regVal (regQubit m L j) r).1, hlt j⟩
        refine ⟨k, Finset.mem_univ _, ?_⟩
        apply (bitsEquiv (bernsteinQubits m L)).injective
        funext i
        simp only [stateOfIndex, Equiv.apply_symm_apply]
        by_cases hi : i.1 < m * Nat.clog 2 (L + 1)
        · split_ifs
          let p := (flatRegEquiv m (Nat.clog 2 (L + 1))).symm ⟨i.1, hi⟩
          have hp : flatRegEquiv m (Nat.clog 2 (L + 1)) p = ⟨i.1, hi⟩ :=
            (flatRegEquiv m (Nat.clog 2 (L + 1))).apply_symm_apply ⟨i.1, hi⟩
          have hi_eq : regQubit m L p.1 p.2 = i :=
            Fin.ext (by simpa [regQubit] using congr_arg Fin.val hp)
          have hval := bitsEquiv_regVal (regQubit m L p.1) r p.2
          rw [hi_eq] at hval
          rw [← hval]
          rfl
        · split_ifs
          have hi_ge : m * Nat.clog 2 (L + 1) ≤ i.1 := Nat.le_of_not_lt hi
          have hi_lt : i.1 < m * Nat.clog 2 (L + 1) + 2 := i.2
          rcases Nat.lt_or_eq_of_le (show i.1 ≤ m * Nat.clog 2 (L + 1) + 1 by omega) with h | h
          · have : i = tgtQubit m L := Fin.ext (by dsimp [tgtQubit]; omega)
            subst this; exact hta.1.symm
          · have : i = ancQubit m L := Fin.ext (by dsimp [ancQubit]; omega)
            subst this; exact hta.2.symm
      obtain ⟨j₀, hj₀⟩ := hex_ge
      have hprob0 : bernsteinProb L ⟨x.1 j₀, x.2 j₀⟩ (regVal (regQubit m L j₀) r) = 0 := by
        dsimp [bernsteinProb]; split_ifs with h
        · omega
        · rfl
      have hprod0 : ∏ j : Fin m,
          Real.sqrt (bernsteinProb L ⟨x.1 j, x.2 j⟩ (regVal (regQubit m L j) r)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hprob0, Real.sqrt_zero])
      rw [hprod0, Complex.ofReal_zero]
    · rfl

/-- Family `ℋ_L` of output functions `x ↦ ⟨0| W_L(x, θ) |0⟩` of `bernsteinCircuit m L`. -/
def bernsteinFamily (m L : ℕ) : Set (Cube m → ℂ) :=
  {h | ∃ θ₁ θ₂ : (Fin m → Fin (L + 1)) → ℝ,
    h = fun x : Cube m ↦ circuitOutput (bernsteinCircuit m L θ₁ θ₂ x)}

/-- Membership characterization for `bernsteinFamily`. -/
theorem mem_bernsteinFamily_iff {m L : ℕ} {h : Cube m → ℂ} :
    h ∈ bernsteinFamily m L ↔ ∃ θ₁ θ₂ : (Fin m → Fin (L + 1)) → ℝ,
      h = fun x : Cube m ↦ circuitOutput (bernsteinCircuit m L θ₁ θ₂ x) := by rfl

private noncomputable def elevWeight (L : ℕ) (r : Fin (L + 2)) (k : Fin (L + 1)) : ℝ :=
  if k.castSucc = r then ((L + 1 - k.1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)
  else if k.succ = r then ((k.1 + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)
  else 0

private lemma elevWeight_nonneg (L : ℕ) (r : Fin (L + 2)) (k : Fin (L + 1)) :
    0 ≤ elevWeight L r k := by
  dsimp only [elevWeight]; split_ifs <;> positivity

private lemma elevWeight_sum_k (L : ℕ) (r : Fin (L + 2)) :
    ∑ k : Fin (L + 1), elevWeight L r k = 1 := by
  by_cases hr0 : r.1 = 0
  · obtain rfl : r = 0 := Fin.ext hr0
    rw [Finset.sum_eq_single (0 : Fin (L + 1))]
    · simp only [elevWeight, Fin.castSucc_zero, ↓reduceIte, Fin.val_zero, Nat.sub_zero]
      exact div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero L))
    · intro k _ hk
      have hk1 : k.castSucc ≠ 0 := fun h ↦ hk (Fin.ext (by simpa using congr_arg Fin.val h))
      simp [elevWeight, hk1, Fin.succ_ne_zero k]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · by_cases hrL : r.1 = L + 1
    · obtain rfl : r = Fin.last (L + 1) := Fin.ext hrL
      rw [Finset.sum_eq_single (Fin.last L)]
      · have hne : (Fin.last L).castSucc ≠ Fin.last (L + 1) := Fin.castSucc_ne_last _
        have hsucc : (Fin.last L).succ = Fin.last (L + 1) := by ext; simp
        simp only [elevWeight, hne, hsucc, ↓reduceIte, Fin.val_last]
        exact div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero L))
      · intro k _ hk
        have hk2 : k.succ ≠ Fin.last (L + 1) := fun h ↦
          hk (Fin.ext (by have hv := congr_arg Fin.val h; simp at hv; simp; omega))
        simp [elevWeight, Fin.castSucc_ne_last k, hk2]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · let k₁ : Fin (L + 1) := ⟨r.1 - 1, by omega⟩
      let k₂ : Fin (L + 1) := ⟨r.1, by omega⟩
      have hk_ne : k₁ ≠ k₂ := fun h ↦ by
        have := congr_arg Fin.val h; dsimp [k₁, k₂] at this; omega
      rw [← Finset.sum_subset (s₁ := ({k₁, k₂} : Finset (Fin (L + 1)))) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hk_ne]
        have h1a : k₁.castSucc ≠ r := fun h ↦ by
          have := congr_arg Fin.val h; dsimp [k₁] at this; omega
        have h1b : k₁.succ = r := Fin.ext (by dsimp [k₁]; omega)
        have h2a : k₂.castSucc = r := Fin.ext rfl
        simp only [elevWeight, h1a, h1b, h2a, ↓reduceIte, k₁, k₂]
        have hL1 : ((L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hsub1 : (r.1 - 1 + 1 : ℕ) = r.1 := by omega
        rw [hsub1, ← add_div, ← Nat.cast_add,
          show r.1 + (L + 1 - r.1) = L + 1 by omega, div_self hL1]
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
