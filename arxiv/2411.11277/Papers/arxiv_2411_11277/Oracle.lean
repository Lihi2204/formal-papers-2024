module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Bui, Hoa T. Vu, "Massively Parallel
   Maximum Coverage Revisited", arXiv:2411.11277, https://arxiv.org/abs/2411.11277. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11277.Defs
public import Papers.arxiv_2411_11277.PrefixCoverage
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Oracle for the Maximum-Coverage Packing LP (Lemma 4)

Formalizes the weighted-feasibility oracle for problem `Ψ₂` (`eq:oracle-prob`,
`main.tex:329-384`), including dyadic bit truncation of `p_i = w_i / f_i`, exact binary
minimization over the convex region `P`, and constructive MPC protocols in `O(1)` rounds
under received-message memory bounds (`WithinMemory`, Lemma 4 `lem:oracle`) as well as
`O(log m)` rounds under strict symmetric bandwidth (`WithinStrictBandwidth`).

## Main definitions

- `oracleLHS`, `oracleLHSHat`, `truncBits`, `truncNat`, `truncVal`: Exact and truncated
  weighted constraint sums (`main.tex:346-365`).
- `oracleEval`: Pure functional approximate oracle solving `Ψ₂`.
- `oracleProtocol`, `oracleStrictProtocol`: Constructive bitstring MPC protocols implementing
  Lemma 4 (`lem:oracle`, `main.tex:375-384`).

## Main results

- `oracleLHS_eq`: Double-sum identity
  `∑ i, (w_i / f_i)(x_i + ∑_{S_j ∋ i} z_j) = ∑ p_i x_i + ∑ q_j z_j`.
- `oracleLHSHat_bounds`: Truncation accuracy `LHS - 1 / N^5 ≤ LHS_hat ≤ LHS` (`main.tex:361-365`).
- `min_linear_over_box`: Greedy binary selection via `bottomKIndices` minimizes any linear
  functional over `{v ∈ [0,1]^r : ∑ v_i = t}` (`main.tex:365-370`).
- `oracleEval_infeasible_sound`, `oracleEval_feasible_spec`: Soundness and approximate
  feasibility (`eq:oracle-prob`) of `oracleEval`.
- `lem_oracle`, `lem_oracle_strict`: Constructive MPC proofs of Lemma 4 (`main.tex:375-384`).
-/

public section

namespace Papers.arxiv_2411_11277

open scoped BigOperators
open Cslib.Probability.PMF

/-! ### Exact Weighted Constraint Sum and Double-Sum Identity -/

/-- Element-wise coefficient `p_i = w_i / f_i` (`main.tex:353`). -/
@[expose] noncomputable def oracleP {n m : ℕ} (S : Fin m → Finset (Fin n)) (w : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  w i / (freq S i : ℝ)

/-- Set-wise coefficient `q_j = ∑_{i ∈ S_j} w_i / f_i` (`main.tex:353`). -/
@[expose] noncomputable def oracleQ {n m : ℕ} (S : Fin m → Finset (Fin n)) (w : Fin n → ℝ)
    (j : Fin m) : ℝ :=
  ∑ i ∈ S j, oracleP S w i

/-- Exact weighted constraint sum `LHS(x, z) = ∑_i (w_i / f_i) * (x_i + ∑_{S_j ∋ i} z_j)`
(`main.tex:347-357`). -/
@[expose] noncomputable def oracleLHS {n m : ℕ} (S : Fin m → Finset (Fin n)) (w : Fin n → ℝ)
    (x : Fin n → ℝ) (z : Fin m → ℝ) : ℝ :=
  ∑ i : Fin n, oracleP S w i * (x i + ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z j)

/-- Double-sum identity (`main.tex:347-357`):
`LHS(x, z) = ∑_i p_i x_i + ∑_j q_j z_j`. -/
theorem oracleLHS_eq {n m : ℕ} (S : Fin m → Finset (Fin n)) (w : Fin n → ℝ)
    (x : Fin n → ℝ) (z : Fin m → ℝ) :
    oracleLHS S w x z =
      ∑ i : Fin n, oracleP S w i * x i + ∑ j : Fin m, oracleQ S w j * z j := by
  unfold oracleLHS oracleQ
  have h1 :
      ∑ i : Fin n, oracleP S w i * (x i + ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z j) =
        ∑ i : Fin n, oracleP S w i * x i +
        ∑ i : Fin n, oracleP S w i * ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h1]
  congr 1
  calc
    ∑ i : Fin n, oracleP S w i * ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z j
        = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), oracleP S w i * z j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum ..
    _ = ∑ i : Fin n, ∑ j : Fin m, if i ∈ S j then oracleP S w i * z j else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_filter]
    _ = ∑ j : Fin m, ∑ i : Fin n, if i ∈ S j then oracleP S w i * z j else 0 := Finset.sum_comm
    _ = ∑ j : Fin m, ∑ i ∈ S j, oracleP S w i * z j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_filter]
          congr 1
          ext i
          simp
    _ = ∑ j : Fin m, (∑ i ∈ S j, oracleP S w i) * z j := by
          refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul ..).symm

/-- Any exact `Π₁`-feasible solution `(x, z)` satisfies `oracleLHS S w x z ≤ ∑ i, w i`
whenever `w ≥ 0` (`main.tex:340-343`). -/
theorem oracleLHS_le_of_pi1Feasible {n m : ℕ} (S : Fin m → Finset (Fin n)) (hcov : AllCovered S)
    {k : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {x : Fin n → ℝ} {z : Fin m → ℝ} (hfeas : Pi1Feasible S k x z) :
    oracleLHS S w x z ≤ ∑ i : Fin n, w i := by
  unfold oracleLHS oracleP
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hfi : (0 : ℝ) < (freq S i : ℝ) := Nat.cast_pos.mpr (hcov i)
  have hcons := hfeas.2.1 i
  have hrew :
      w i / (freq S i : ℝ) * (x i + ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z j) =
        w i * (x i / (freq S i : ℝ) +
          (1 / (freq S i : ℝ)) * ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z j) := by
    ring
  rw [hrew]
  calc
    w i * (x i / (freq S i : ℝ) +
        (1 / (freq S i : ℝ)) * ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z j)
        ≤ w i * 1 := mul_le_mul_of_nonneg_left hcons (hw i)
    _ = w i := mul_one _

/-! ### Dyadic Truncation and Accuracy Bound (`main.tex:359-365`) -/

/-- Number of fractional binary bits `b` for precision `2^(-b) ≤ 1 / (2 * N ^ 10)`. -/
@[expose] def truncBits (N : ℕ) : ℕ :=
  Nat.clog 2 (2 * N ^ 10) + 1

/-- Natural-number numerator `⌊2^b * u⌋` of a truncated nonnegative real `u`. -/
@[expose] noncomputable def truncNat (b : ℕ) (u : ℝ) : ℕ :=
  Nat.floor (u * (2 : ℝ) ^ b)

/-- Truncated dyadic value `⌊2^b * u⌋ / 2^b`. -/
@[expose] noncomputable def truncVal (b : ℕ) (u : ℝ) : ℝ :=
  (truncNat b u : ℝ) / (2 : ℝ) ^ b

/-- `truncVal b u` lies in `[u - 2^(-b), u]` for every `u ≥ 0`. -/
theorem truncVal_bounds (b : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u - 1 / (2 : ℝ) ^ b ≤ truncVal b u ∧ truncVal b u ≤ u := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hprod_nn : 0 ≤ u * (2 : ℝ) ^ b := mul_nonneg hu h2pos.le
  refine ⟨?_, ?_⟩
  · unfold truncVal truncNat
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2pos]
    have hlt := Nat.lt_floor_add_one (u * (2 : ℝ) ^ b)
    linarith
  · unfold truncVal truncNat
    rw [div_le_iff₀ h2pos]
    exact Nat.floor_le hprod_nn

/-- `1 / 2^(truncBits N) ≤ 1 / (2 * N^10)` for `0 < N`. -/
theorem inv_two_pow_truncBits_le {N : ℕ} (hN : 0 < N) :
    (1 : ℝ) / (2 : ℝ) ^ truncBits N ≤ 1 / (2 * (N : ℝ) ^ 10) := by
  have h1 : 2 * N ^ 10 ≤ 2 ^ truncBits N := by
    have ha : 2 * N ^ 10 ≤ 2 ^ Nat.clog 2 (2 * N ^ 10) := Nat.le_pow_clog (by decide) _
    have hb : 2 ^ Nat.clog 2 (2 * N ^ 10) ≤ 2 ^ truncBits N :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    exact ha.trans hb
  have h1R : (2 : ℝ) * (N : ℝ) ^ 10 ≤ (2 : ℝ) ^ truncBits N := by exact_mod_cast h1
  have hpos : (0 : ℝ) < 2 * (N : ℝ) ^ 10 := by positivity
  exact one_div_le_one_div_of_le hpos h1R

/-- Truncated integer numerators `pHatNat i = ⌊2^b * p_i⌋`. -/
@[expose] noncomputable def pHatNat {n m : ℕ} (S : Fin m → Finset (Fin n)) (w : Fin n → ℝ)
    (b : ℕ) (i : Fin n) : ℕ :=
  truncNat b (oracleP S w i)

/-- Truncated integer numerators `qHatNat j = ∑_{i ∈ S_j} pHatNat i`. -/
@[expose] noncomputable def qHatNat {n m : ℕ} (S : Fin m → Finset (Fin n)) (w : Fin n → ℝ)
    (b : ℕ) (j : Fin m) : ℕ :=
  ∑ i ∈ S j, pHatNat S w b i

/-- Truncated element coefficient `p̂_i = pHatNat i / 2^b`. -/
@[expose] noncomputable def pHat {n m : ℕ} (S : Fin m → Finset (Fin n)) (w : Fin n → ℝ)
    (b : ℕ) (i : Fin n) : ℝ :=
  (pHatNat S w b i : ℝ) / (2 : ℝ) ^ b

/-- Truncated set coefficient `q̂_j = ∑_{i ∈ S_j} p̂_i = qHatNat j / 2^b`. -/
@[expose] noncomputable def qHat {n m : ℕ} (S : Fin m → Finset (Fin n)) (w : Fin n → ℝ)
    (b : ℕ) (j : Fin m) : ℝ :=
  (qHatNat S w b j : ℝ) / (2 : ℝ) ^ b

/-- `qHat S w b j = ∑ i ∈ S j, pHat S w b i`. -/
theorem qHat_eq_sum_pHat {n m : ℕ} (S : Fin m → Finset (Fin n)) (w : Fin n → ℝ)
    (b : ℕ) (j : Fin m) :
    qHat S w b j = ∑ i ∈ S j, pHat S w b i := by
  unfold qHat qHatNat pHat
  rw [Nat.cast_sum, Finset.sum_div]

/-- Truncated weighted constraint sum `LHS_hat(x, z) = ∑_i p̂_i x_i + ∑_j q̂_j z_j`. -/
@[expose] noncomputable def oracleLHSHat {n m : ℕ} (S : Fin m → Finset (Fin n)) (w : Fin n → ℝ)
    (b : ℕ) (x : Fin n → ℝ) (z : Fin m → ℝ) : ℝ :=
  ∑ i : Fin n, pHat S w b i * x i + ∑ j : Fin m, qHat S w b j * z j

/-- Truncation error bound (`main.tex:361-365`): for `n, m ≤ N` (`N ≥ 2`), `w ≥ 0`, and
`(x, z) ∈ [0, 1]^n × [0, 1]^m`,
`LHS(x, z) - 1 / N^5 ≤ LHS_hat(x, z) ≤ LHS(x, z)`. -/
theorem oracleLHSHat_bounds {n m N : ℕ} (S : Fin m → Finset (Fin n))
    (hN : 2 ≤ N) (hn : n ≤ N) (hm : m ≤ N)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {x : Fin n → ℝ} {z : Fin m → ℝ} (hbox : InUnitBox x z) :
    oracleLHS S w x z - 1 / (N : ℝ) ^ 5 ≤ oracleLHSHat S w (truncBits N) x z ∧
    oracleLHSHat S w (truncBits N) x z ≤ oracleLHS S w x z := by
  let b := truncBits N
  have hp_nn : ∀ i : Fin n, 0 ≤ oracleP S w i := fun i ↦
    div_nonneg (hw i) (Nat.cast_nonneg _)
  have hp_bds : ∀ i : Fin n, oracleP S w i - 1 / (2 : ℝ) ^ b ≤ pHat S w b i ∧
      pHat S w b i ≤ oracleP S w i := fun i ↦ truncVal_bounds b (hp_nn i)
  rw [oracleLHS_eq]
  unfold oracleLHSHat
  refine ⟨?_, ?_⟩
  · have hx_diff :
        ∑ i : Fin n, oracleP S w i * x i - (n : ℝ) * (1 / (2 : ℝ) ^ b) ≤
          ∑ i : Fin n, pHat S w b i * x i := by
      have hsum :
          ∑ i : Fin n, (oracleP S w i - 1 / (2 : ℝ) ^ b) * x i ≤
            ∑ i : Fin n, pHat S w b i * x i :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (hp_bds i).1 (hbox.1 i).1
      have hlow :
          ∑ i : Fin n, oracleP S w i * x i - (n : ℝ) * (1 / (2 : ℝ) ^ b) ≤
            ∑ i : Fin n, (oracleP S w i - 1 / (2 : ℝ) ^ b) * x i := by
        have hexp :
            ∑ i : Fin n, (oracleP S w i - 1 / (2 : ℝ) ^ b) * x i =
              ∑ i : Fin n, oracleP S w i * x i - ∑ i : Fin n, (1 / (2 : ℝ) ^ b) * x i := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hexp]
        have hle : ∑ i : Fin n, (1 / (2 : ℝ) ^ b) * x i ≤ (n : ℝ) * (1 / (2 : ℝ) ^ b) := by
          calc
            ∑ i : Fin n, (1 / (2 : ℝ) ^ b) * x i
                ≤ ∑ _i : Fin n, (1 / (2 : ℝ) ^ b) * 1 :=
                  Finset.sum_le_sum fun i _ ↦
                    mul_le_mul_of_nonneg_left (hbox.1 i).2 (by positivity)
            _ = (n : ℝ) * (1 / (2 : ℝ) ^ b) := by simp
        linarith
      exact hlow.trans hsum
    have hz_diff :
        ∑ j : Fin m, oracleQ S w j * z j - ((m : ℝ) * (n : ℝ)) * (1 / (2 : ℝ) ^ b) ≤
          ∑ j : Fin m, qHat S w b j * z j := by
      have hq_low : ∀ j : Fin m,
          oracleQ S w j - (n : ℝ) * (1 / (2 : ℝ) ^ b) ≤ qHat S w b j := by
        intro j
        rw [qHat_eq_sum_pHat]
        unfold oracleQ
        have hcard : ((S j).card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by simpa using Finset.card_le_univ (S j) : (S j).card ≤ n)
        have h1 :
            ∑ i ∈ S j, (oracleP S w i - 1 / (2 : ℝ) ^ b) ≤ ∑ i ∈ S j, pHat S w b i :=
          Finset.sum_le_sum fun i _ ↦ (hp_bds i).1
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
        have h2 : ((S j).card : ℝ) * (1 / (2 : ℝ) ^ b) ≤ (n : ℝ) * (1 / (2 : ℝ) ^ b) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        linarith
      have hsum :
          ∑ j : Fin m, (oracleQ S w j - (n : ℝ) * (1 / (2 : ℝ) ^ b)) * z j ≤
            ∑ j : Fin m, qHat S w b j * z j :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (hq_low j) (hbox.2 j).1
      have hexp :
          ∑ j : Fin m, (oracleQ S w j - (n : ℝ) * (1 / (2 : ℝ) ^ b)) * z j =
            ∑ j : Fin m, oracleQ S w j * z j -
              ∑ j : Fin m, ((n : ℝ) * (1 / (2 : ℝ) ^ b)) * z j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp] at hsum
      have hle :
          ∑ j : Fin m, ((n : ℝ) * (1 / (2 : ℝ) ^ b)) * z j ≤
            ((m : ℝ) * (n : ℝ)) * (1 / (2 : ℝ) ^ b) := by
        calc
          ∑ j : Fin m, ((n : ℝ) * (1 / (2 : ℝ) ^ b)) * z j
              ≤ ∑ _j : Fin m, ((n : ℝ) * (1 / (2 : ℝ) ^ b)) * 1 :=
                Finset.sum_le_sum fun j _ ↦
                  mul_le_mul_of_nonneg_left (hbox.2 j).2 (by positivity)
          _ = ((m : ℝ) * (n : ℝ)) * (1 / (2 : ℝ) ^ b) := by simp [mul_assoc]
      linarith
    have herr : ((n : ℝ) + (m : ℝ) * (n : ℝ)) * (1 / (2 : ℝ) ^ b) ≤ 1 / (N : ℝ) ^ 5 := by
      have hNpos : 0 < N := by omega
      have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hnR : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
      have hmR : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm
      have hnum : (n : ℝ) + (m : ℝ) * (n : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by nlinarith
      have hinv := inv_two_pow_truncBits_le hNpos
      have h1 : ((n : ℝ) + (m : ℝ) * (n : ℝ)) * (1 / (2 : ℝ) ^ b) ≤
          (2 * (N : ℝ) ^ 2) * (1 / (2 * (N : ℝ) ^ 10)) :=
        mul_le_mul hnum hinv (by positivity) (by positivity)
      have hNne : (N : ℝ) ≠ 0 := by positivity
      have h2 : (2 * (N : ℝ) ^ 2) * (1 / (2 * (N : ℝ) ^ 10)) ≤ 1 / (N : ℝ) ^ 5 := by
        have hN3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := by
          have : (1 : ℝ) ≤ (N : ℝ) := by linarith
          exact one_le_pow₀ this
        have hrew : (2 * (N : ℝ) ^ 2) * (1 / (2 * (N : ℝ) ^ 10)) = 1 / (N : ℝ) ^ 8 := by
          field_simp
        rw [hrew]
        refine one_div_le_one_div_of_le (by positivity) ?_
        calc
          (N : ℝ) ^ 5 = (N : ℝ) ^ 5 * 1 := (mul_one _).symm
          _ ≤ (N : ℝ) ^ 5 * (N : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hN3 (by positivity)
          _ = (N : ℝ) ^ 8 := by ring
      exact h1.trans h2
    linarith
  · apply add_le_add
    · exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hp_bds i).2 (hbox.1 i).1
    · refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hbox.2 j).1
      rw [qHat_eq_sum_pHat]
      exact Finset.sum_le_sum fun i _ ↦ (hp_bds i).2

/-! ### Exact Binary Minimization Over Box-Constrained Sum Slices -/

/-- Greedy binary selection (`bottomKIndices a r`) minimizes `∑ i, a i * v i` over all
fractional vectors `v ∈ [0, 1]^N` with `∑ i, v i = r` (`main.tex:365-370`). -/
theorem min_linear_over_box {N r : ℕ} (hr : r ≤ N) (a : Fin N → ℝ)
    {v : Fin N → ℝ} (hv : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1) (hsum : ∑ i : Fin N, v i = (r : ℝ)) :
    ∑ i ∈ bottomKIndices a r, a i ≤ ∑ i : Fin N, a i * v i := by
  let I := bottomKIndices a r
  have hIcard : I.card = r := by rw [card_bottomKIndices, Nat.min_eq_left hr]
  by_cases hr0 : r = 0
  · subst hr0
    have hIempty : I = ∅ := Finset.card_eq_zero.mp hIcard
    have hv0 : ∀ i : Fin N, v i = 0 := by
      have hzero : ∑ i : Fin N, v i = 0 := by simpa using hsum
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ (hv j).1)).mp hzero i (Finset.mem_univ i)
    change ∑ i ∈ I, a i ≤ ∑ i : Fin N, a i * v i
    simp [hIempty, hv0]
  · have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀I, hi₀max⟩ := Finset.exists_max_image I a hIne
    let θ := a i₀
    have hle_I : ∀ i ∈ I, a i ≤ θ := fun i hi ↦ hi₀max i hi
    have hge_Ic : ∀ i : Fin N, i ∉ I → θ ≤ a i := fun i hi ↦
      bottomKIndices_le_outside a r hi₀I hi
    have hdiff :
        ∑ i : Fin N, a i * v i - ∑ i ∈ I, a i =
          ∑ i ∈ I, (a i - θ) * (v i - 1) + ∑ i ∈ Finset.univ \ I, (a i - θ) * v i := by
      have hsplit : ∑ i : Fin N, a i * v i =
          ∑ i ∈ I, a i * v i + ∑ i ∈ Finset.univ \ I, a i * v i := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ I)]
      have hsplit_v : ∑ i : Fin N, v i = ∑ i ∈ I, v i + ∑ i ∈ Finset.univ \ I, v i := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ I)]
      have hbal : ∑ i ∈ I, (v i - 1) + ∑ i ∈ Finset.univ \ I, v i = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hIcard]
        linarith
      have h1 : ∑ i ∈ I, (a i - θ) * (v i - 1) =
          ∑ i ∈ I, a i * v i - ∑ i ∈ I, a i - θ * ∑ i ∈ I, (v i - 1) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : ∑ i ∈ Finset.univ \ I, (a i - θ) * v i =
          ∑ i ∈ Finset.univ \ I, a i * v i - θ * ∑ i ∈ Finset.univ \ I, v i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsplit, h1, h2]
      have hθ : θ * ∑ i ∈ I, (v i - 1) + θ * ∑ i ∈ Finset.univ \ I, v i = 0 := by
        rw [← mul_add, hbal, mul_zero]
      linarith
    have hnonneg1 : 0 ≤ ∑ i ∈ I, (a i - θ) * (v i - 1) :=
      Finset.sum_nonneg fun i hi ↦
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hle_I i hi)) (sub_nonpos.mpr (hv i).2)
    have hnonneg2 : 0 ≤ ∑ i ∈ Finset.univ \ I, (a i - θ) * v i :=
      Finset.sum_nonneg fun i hi ↦
        mul_nonneg (sub_nonneg.mpr (hge_Ic i (Finset.mem_sdiff.mp hi).2)) (hv i).1
    linarith

/-! ### Functional Approximate Oracle (`oracleEval`) -/

/-- Pure functional approximate oracle for `Ψ₂` (`main.tex:365-372`):
using natural-number truncated numerators `pHatNat` and `qHatNat`, picks the `L` smallest
`pHatNat` indices `X` and `m - k` smallest `qHatNat` indices `Z`, and returns `some (X, Z)`
iff `∑_{i ∈ X} pHatNat i + ∑_{j ∈ Z} qHatNat j ≤ ⌊2^b * ∑_i w_i⌋`. -/
@[expose] noncomputable def oracleEval {n m : ℕ} (S : Fin m → Finset (Fin n)) (k L N : ℕ)
    (w : Fin n → ℝ) : Option (Finset (Fin n) × Finset (Fin m)) :=
  let b := truncBits N
  let X := bottomKIndices (pHatNat S w b) L
  let Z := bottomKIndices (qHatNat S w b) (m - k)
  let lhsNat := ∑ i ∈ X, pHatNat S w b i + ∑ j ∈ Z, qHatNat S w b j
  let rhsNat := Nat.floor ((∑ i : Fin n, w i) * (2 : ℝ) ^ b)
  if lhsNat ≤ rhsNat then some (X, Z) else none

/-- Real-valued `0-1` indicator vector of a `Finset`. -/
@[expose] def indicatorVec {r : ℕ} (A : Finset (Fin r)) : Fin r → ℝ :=
  fun i ↦ if i ∈ A then 1 else 0

/-- `bottomKIndices` on `pHatNat` equals `bottomKIndices` on `pHat`. -/
theorem bottomKIndices_pHatNat_eq {n m : ℕ} (S : Fin m → Finset (Fin n)) (w : Fin n → ℝ)
    (b L : ℕ) :
    bottomKIndices (pHatNat S w b) L = bottomKIndices (pHat S w b) L := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  refine bottomKIndices_congr_le (fun x y ↦ ?_) L
  simp [pHat, div_le_div_iff_of_pos_right h2pos]

/-- `bottomKIndices` on `qHatNat` equals `bottomKIndices` on `qHat`. -/
theorem bottomKIndices_qHatNat_eq {n m : ℕ} (S : Fin m → Finset (Fin n)) (w : Fin n → ℝ)
    (b t : ℕ) :
    bottomKIndices (qHatNat S w b) t = bottomKIndices (qHat S w b) t := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  refine bottomKIndices_congr_le (fun x y ↦ ?_) t
  simp [qHat, div_le_div_iff_of_pos_right h2pos]

/-- Exact equality relating integer sum `lhsNat` to `oracleLHSHat` on the indicator vectors. -/
private theorem oracleLHSHat_indicator {n m : ℕ} (S : Fin m → Finset (Fin n)) (w : Fin n → ℝ)
    (b : ℕ) (X : Finset (Fin n)) (Z : Finset (Fin m)) :
    oracleLHSHat S w b (indicatorVec X) (indicatorVec Z) =
      ((∑ i ∈ X, pHatNat S w b i + ∑ j ∈ Z, qHatNat S w b j : ℕ) : ℝ) / (2 : ℝ) ^ b := by
  unfold oracleLHSHat pHat qHat indicatorVec
  have h1 : ∑ i : Fin n, ((pHatNat S w b i : ℝ) / (2 : ℝ) ^ b) * (if i ∈ X then 1 else 0) =
      (∑ i ∈ X, (pHatNat S w b i : ℝ)) / (2 : ℝ) ^ b := by
    rw [Finset.sum_div]
    calc
      ∑ i : Fin n, ((pHatNat S w b i : ℝ) / (2 : ℝ) ^ b) * (if i ∈ X then 1 else 0)
          = ∑ i : Fin n, if i ∈ X then (pHatNat S w b i : ℝ) / (2 : ℝ) ^ b else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      _ = ∑ i ∈ X, (pHatNat S w b i : ℝ) / (2 : ℝ) ^ b := by simp
  have h2 : ∑ j : Fin m, ((qHatNat S w b j : ℝ) / (2 : ℝ) ^ b) * (if j ∈ Z then 1 else 0) =
      (∑ j ∈ Z, (qHatNat S w b j : ℝ)) / (2 : ℝ) ^ b := by
    rw [Finset.sum_div]
    calc
      ∑ j : Fin m, ((qHatNat S w b j : ℝ) / (2 : ℝ) ^ b) * (if j ∈ Z then 1 else 0)
          = ∑ j : Fin m, if j ∈ Z then (qHatNat S w b j : ℝ) / (2 : ℝ) ^ b else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      _ = ∑ j ∈ Z, (qHatNat S w b j : ℝ) / (2 : ℝ) ^ b := by simp
  rw [h1, h2, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, add_div]

/-- Soundness of `Infeasible` (`main.tex:372`): if `oracleEval` returns `none`, then NO
`(x, z) ∈ P` satisfies `oracleLHS S w x z ≤ ∑ i, w i`. -/
theorem oracleEval_infeasible_sound {n m N k L : ℕ} (S : Fin m → Finset (Fin n))
    (hN : 2 ≤ N) (hn : n ≤ N) (hm : m ≤ N) (hk : k ≤ m) (hL : L ≤ n)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hnone : oracleEval S k L N w = none) :
    ∀ x : Fin n → ℝ, ∀ z : Fin m → ℝ,
      ConvexRegionP n m k (L : ℝ) x z → ∑ i : Fin n, w i < oracleLHS S w x z := by
  intro x z hP
  let b := truncBits N
  let X := bottomKIndices (pHatNat S w b) L
  let Z := bottomKIndices (qHatNat S w b) (m - k)
  let lhsNat := ∑ i ∈ X, pHatNat S w b i + ∑ j ∈ Z, qHatNat S w b j
  let rhsNat := Nat.floor ((∑ i : Fin n, w i) * (2 : ℝ) ^ b)
  have hgt_nat : ¬ lhsNat ≤ rhsNat := by
    intro hle
    simp only [oracleEval, b, X, Z, lhsNat, rhsNat, hle, ↓reduceIte] at hnone
    cases hnone
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hsumw_nn : 0 ≤ ∑ i : Fin n, w i := Finset.sum_nonneg fun i _ ↦ hw i
  have hgt_real : ∑ i : Fin n, w i < (lhsNat : ℝ) / (2 : ℝ) ^ b := by
    rw [lt_div_iff₀ h2pos]
    by_contra hle
    push Not at hle
    exact hgt_nat ((Nat.le_floor_iff (mul_nonneg hsumw_nn h2pos.le)).mpr hle)
  have hmin_x :
      ∑ i ∈ bottomKIndices (pHat S w b) L, pHat S w b i ≤ ∑ i : Fin n, pHat S w b i * x i :=
    min_linear_over_box hL (pHat S w b) hP.1.1 hP.2.1
  have hmk_sum : ∑ j : Fin m, z j = ((m - k : ℕ) : ℝ) := by
    rw [hP.2.2, Nat.cast_sub hk]
  have hmin_z :
      ∑ j ∈ bottomKIndices (qHat S w b) (m - k), qHat S w b j ≤ ∑ j : Fin m, qHat S w b j * z j :=
    min_linear_over_box (Nat.sub_le m k) (qHat S w b) hP.1.2 hmk_sum
  have hlhs_eq :
      (lhsNat : ℝ) / (2 : ℝ) ^ b =
        ∑ i ∈ bottomKIndices (pHat S w b) L, pHat S w b i +
        ∑ j ∈ bottomKIndices (qHat S w b) (m - k), qHat S w b j := by
    rw [← bottomKIndices_pHatNat_eq, ← bottomKIndices_qHatNat_eq]
    simp only [lhsNat, X, Z, pHat, qHat, Nat.cast_add, Nat.cast_sum, add_div, Finset.sum_div]
  have hhat_le := (oracleLHSHat_bounds S hN hn hm hw hP.1).2
  unfold oracleLHSHat at hhat_le
  linarith

/-- Approximate feasibility of `oracleEval` (`eq:oracle-prob`, `main.tex:335, 372`):
whenever `oracleEval` returns `some (X, Z)`, the binary vectors `(indicatorVec X, indicatorVec Z)`
lie in `ConvexRegionP n m k L` and satisfy `oracleLHS ≤ ∑ i, w i + 1 / N^5`. -/
theorem oracleEval_feasible_spec {n m N k L : ℕ} (S : Fin m → Finset (Fin n))
    (hN : 2 ≤ N) (hn : n ≤ N) (hm : m ≤ N) (hk : k ≤ m) (hL : L ≤ n)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {X : Finset (Fin n)} {Z : Finset (Fin m)}
    (hsome : oracleEval S k L N w = some (X, Z)) :
    X.card = L ∧ Z.card = m - k ∧
    ConvexRegionP n m k (L : ℝ) (indicatorVec X) (indicatorVec Z) ∧
    oracleLHS S w (indicatorVec X) (indicatorVec Z) ≤ ∑ i : Fin n, w i + 1 / (N : ℝ) ^ 5 := by
  let b := truncBits N
  let X₀ := bottomKIndices (pHatNat S w b) L
  let Z₀ := bottomKIndices (qHatNat S w b) (m - k)
  let lhsNat := ∑ i ∈ X₀, pHatNat S w b i + ∑ j ∈ Z₀, qHatNat S w b j
  let rhsNat := Nat.floor ((∑ i : Fin n, w i) * (2 : ℝ) ^ b)
  have hle_nat : lhsNat ≤ rhsNat := by
    by_contra hgt
    simp only [oracleEval, b, X₀, Z₀, lhsNat, rhsNat, hgt, ↓reduceIte] at hsome
    cases hsome
  have hXZ : X = X₀ ∧ Z = Z₀ := by
    simp only [oracleEval, b, X₀, Z₀, lhsNat, rhsNat, hle_nat, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at hsome
    exact ⟨hsome.1.symm, hsome.2.symm⟩
  rcases hXZ with ⟨rfl, rfl⟩
  have hXcard : X₀.card = L := by rw [card_bottomKIndices, Nat.min_eq_left hL]
  have hZcard : Z₀.card = m - k := by rw [card_bottomKIndices, Nat.min_eq_left (Nat.sub_le m k)]
  have hbox : InUnitBox (indicatorVec X₀) (indicatorVec Z₀) := by
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · by_cases hi : i ∈ X₀ <;> simp [indicatorVec, hi]
    · by_cases hj : j ∈ Z₀ <;> simp [indicatorVec, hj]
  have hP : ConvexRegionP n m k (L : ℝ) (indicatorVec X₀) (indicatorVec Z₀) := by
    refine ⟨hbox, ?_, ?_⟩
    · simp [indicatorVec, hXcard]
    · simp [indicatorVec, hZcard, Nat.cast_sub hk]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hsumw_nn : 0 ≤ ∑ i : Fin n, w i := Finset.sum_nonneg fun i _ ↦ hw i
  have hhat_le_w : oracleLHSHat S w b (indicatorVec X₀) (indicatorVec Z₀) ≤ ∑ i : Fin n, w i := by
    rw [oracleLHSHat_indicator, div_le_iff₀ h2pos]
    exact (Nat.le_floor_iff (mul_nonneg hsumw_nn h2pos.le)).mp hle_nat
  have hlow := (oracleLHSHat_bounds S hN hn hm hw hbox).1
  refine ⟨hXcard, hZcard, hP, by linarith⟩

/-- Contrapositive completeness: if an exact `Π₁`-feasible solution exists in `P`, then
`oracleEval` returns `some (X, Z)`. -/
theorem oracleEval_isSome_of_pi1Feasible {n m N k L : ℕ} (S : Fin m → Finset (Fin n))
    (hcov : AllCovered S) (hN : 2 ≤ N) (hn : n ≤ N) (hm : m ≤ N) (hk : k ≤ m) (hL : L ≤ n)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {x : Fin n → ℝ} {z : Fin m → ℝ}
    (hP : ConvexRegionP n m k (L : ℝ) x z) (hfeas : Pi1Feasible S k x z) :
    ∃ X Z, oracleEval S k L N w = some (X, Z) := by
  cases h : oracleEval S k L N w with
  | none =>
    have hlt := oracleEval_infeasible_sound S hN hn hm hk hL hw h x z hP
    have hle := oracleLHS_le_of_pi1Feasible S hcov hw hfeas
    linarith
  | some p => exact ⟨p.1, p.2, rfl⟩

/-! ### Constructive MPC Implementation of Lemma 4 (`lem:oracle`, `main.tex:375-384`) -/

/-- Input held by machine `j : Fin m` at the start of the oracle call: its set `S_j`, the
shared frequency vector `f`, and the shared nonnegative weight vector `w`. -/
structure OracleInput (n m : ℕ) where
  /-- The set `S_j ⊆ [n]` stored on machine `j`. -/
  setJ : Finset (Fin n)
  /-- The shared frequency vector `f_i` (`main.tex:381`). -/
  freqs : Fin n → ℕ
  /-- The shared weight vector `w_i` (`main.tex:376`). -/
  weights : Fin n → ℝ

/-- Encode an `Option (Finset (Fin n) × Finset (Fin m))` into `1 + n + m` bits:
leading bit `true` iff `some (X, Z)`, followed by `encodeFinset X ++ encodeFinset Z`. -/
def encodeOracleOut {n m : ℕ} : Option (Finset (Fin n) × Finset (Fin m)) → List Bool
  | none => false :: List.replicate (n + m) false
  | some (X, Z) => true :: (encodeFinset X ++ encodeFinset Z)

/-- Decode a `1 + n + m`-bit oracle response back to `Option (Finset (Fin n) × Finset (Fin m))`. -/
def decodeOracleOut (n m : ℕ) : List Bool → Option (Finset (Fin n) × Finset (Fin m))
  | [] => none
  | false :: _ => none
  | true :: bs => some (decodeFinset n (bs.take n), decodeFinset m (bs.drop n))

/-- `encodeOracleOut` has exact length `1 + n + m`. -/
@[simp] theorem length_encodeOracleOut {n m : ℕ}
    (o : Option (Finset (Fin n) × Finset (Fin m))) :
    (encodeOracleOut o).length = 1 + n + m := by
  cases o with
  | none => simp [encodeOracleOut]; omega
  | some p => simp [encodeOracleOut]; omega

/-- Exact round-trip decoding for `encodeOracleOut`. -/
@[simp] theorem decodeOracleOut_encodeOracleOut {n m : ℕ}
    (o : Option (Finset (Fin n) × Finset (Fin m))) :
    decodeOracleOut n m (encodeOracleOut o) = o := by
  cases o with
  | none => simp [encodeOracleOut, decodeOracleOut]
  | some p =>
    rcases p with ⟨X, Z⟩
    simp only [encodeOracleOut, decodeOracleOut]
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
      List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
      List.nil_append, decodeFinset_encodeFinset, decodeFinset_encodeFinset]

/-- Local truncated numerator `⌊2^b * w_i / f_i⌋` computed from shared `(freqs, weights)`. -/
noncomputable def localPHatNat {n : ℕ} (freqs : Fin n → ℕ) (weights : Fin n → ℝ) (b : ℕ)
    (i : Fin n) : ℕ :=
  truncNat b (weights i / (freqs i : ℝ))

/-- Round 1 of Lemma 4 (`main.tex:381`): each machine `j` sends its `wQ`-bit integer
`qHatNat j` to coordinator machine `0`, which locally decodes `pHatNat`, `rhsNat`, and all
`qHatNat j` to compute `encodeOracleOut (oracleEval ...)`. -/
noncomputable def oracleGatherRound (n m k L wQ : ℕ) : MPCRound m :=
  MPCRound.det
    (fun _ mem v ↦ if v.val = 0 then mem.take wQ else [])
    (fun v mem inbox ↦
      if v.val = 0 then
        let rest := mem.drop wQ
        let pVec := decodeNatVec n wQ (rest.take (n * wQ))
        let rhsNat := decodeNat (rest.drop (n * wQ))
        let qVec : Fin m → ℕ := fun j ↦ decodeNat (inbox j)
        let X := bottomKIndices pVec L
        let Z := bottomKIndices qVec (m - k)
        let lhsNat := ∑ i ∈ X, pVec i + ∑ j ∈ Z, qVec j
        encodeOracleOut (if lhsNat ≤ rhsNat then some (X, Z) else none)
      else [])

/-- Round 2 of Lemma 4 (`main.tex:383`, 1-round broadcast under `WithinMemory`):
machine `0` broadcasts the `(1 + n + m)`-bit binary oracle result to all machines. -/
noncomputable def oracleBroadcastRound (m : ℕ) : MPCRound m :=
  MPCRound.det
    (fun u mem _ ↦ if u.val = 0 then mem else [])
    (fun _ _ inbox ↦ if h : 0 < m then inbox ⟨0, h⟩ else [])

/-- Initial local memory encoding for Lemma 4:
machine `0` stores `qHatNat 0 ++ pHatNat_vec ++ rhsNat` (width `wQ` for scalars/entries and
`wW` for `rhsNat`), while non-central machine `j > 0` stores `qHatNat j` (`wQ` bits). -/
noncomputable def oracleInit (n m N wQ wW : ℕ) (u : Fin m) (inp : OracleInput n m) : List Bool :=
  let b := truncBits N
  let pVec := localPHatNat inp.freqs inp.weights b
  let qVal := ∑ i ∈ inp.setJ, pVec i
  if u.val = 0 then
    let rhsNat := Nat.floor ((∑ i : Fin n, inp.weights i) * (2 : ℝ) ^ b)
    encodeNat wQ qVal ++ encodeNatVec wQ pVec ++ encodeNat wW rhsNat
  else
    encodeNat wQ qVal

/-- Constructive 2-round (`O(1)`-round) MPC protocol for Lemma 4 (`lem:oracle`,
`main.tex:375-384`) in the paper's received-bandwidth MPC model (`WithinMemory`). -/
noncomputable def oracleProtocol (n m k L N wQ wW : ℕ) :
    MPCProtocol m (fun _ ↦ OracleInput n m)
      (fun _ ↦ Option (Finset (Fin n) × Finset (Fin m))) where
  init := oracleInit n m N wQ wW
  steps := [oracleGatherRound n m k L wQ, oracleBroadcastRound m]
  output := fun _ bs ↦ decodeOracleOut n m bs

/-- Constructive `(1 + Nat.clog 2 m)`-round MPC protocol for Lemma 4 under strict symmetric
bandwidth (`WithinStrictBandwidth`), replacing Round 2 by `broadcastTreeSteps m`. -/
noncomputable def oracleStrictProtocol (n m k L N wQ wW : ℕ) :
    MPCProtocol m (fun _ ↦ OracleInput n m)
      (fun _ ↦ Option (Finset (Fin n) × Finset (Fin m))) where
  init := oracleInit n m N wQ wW
  steps := [oracleGatherRound n m k L wQ] ++ broadcastTreeSteps m
  output := fun _ bs ↦ decodeOracleOut n m bs

/-- Common Round-1 evaluation and strict-bandwidth lemma shared by `oracleProtocol` and
`oracleStrictProtocol`. -/
private theorem oracleGatherRound_spec {n m N k L wQ wW : ℕ} (hm : 0 < m)
    (S : Fin m → Finset (Fin n)) (w : Fin n → ℝ)
    (hp_lt : ∀ i : Fin n, pHatNat S w (truncBits N) i < 2 ^ wQ)
    (hq_lt : ∀ j : Fin m, qHatNat S w (truncBits N) j < 2 ^ wQ)
    (hrhs_lt : Nat.floor ((∑ i : Fin n, w i) * (2 : ℝ) ^ truncBits N) < 2 ^ wW) :
    let inp : Fin m → OracleInput n m := fun j ↦ ⟨S j, freq S, w⟩
    let mem₀ : Fin m → List Bool := fun u ↦ oracleInit n m N wQ wW u (inp u)
    let outBits := encodeOracleOut (oracleEval S k L N w)
    let B := max (max ((n + 1) * wQ + wW) (m * wQ)) (1 + n + m)
    (oracleGatherRound n m k L wQ).step mem₀ =
      PMF.pure (fun v : Fin m ↦ if v.val = 0 then outBits else []) ∧
    WithinStrictBandwidth B [oracleGatherRound n m k L wQ] mem₀ := by
  intro inp mem₀ outBits B
  let b := truncBits N
  have hlocal_p : localPHatNat (freq S) w b = pHatNat S w b := rfl
  have hmem₀_take : ∀ u : Fin m, (mem₀ u).take wQ = encodeNat wQ (qHatNat S w b u) := by
    intro u
    by_cases hu : u.val = 0
    · simp only [mem₀, oracleInit, inp, hu, ↓reduceIte, b]
      rw [List.append_assoc, List.take_append_of_le_length (by simp),
        List.take_of_length_le (by simp)]
      rfl
    · simp only [mem₀, oracleInit, inp, hu, ↓reduceIte, b]
      rw [List.take_of_length_le (by simp)]
      rfl
  have hmem₀_len : ∀ u : Fin m, (mem₀ u).length ≤ B := by
    intro u
    by_cases hu : u.val = 0
    · have hlen : (mem₀ u).length = (n + 1) * wQ + wW := by
        simp only [mem₀, oracleInit, inp, hu, ↓reduceIte, List.length_append, length_encodeNat,
          length_encodeNatVec]
        ring
      rw [hlen]
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    · have hlen : (mem₀ u).length = wQ := by
        simp only [mem₀, oracleInit, inp, hu, ↓reduceIte, length_encodeNat]
      rw [hlen]
      have h1 : wQ ≤ (n + 1) * wQ + wW := by
        have : 1 * wQ ≤ (n + 1) * wQ := Nat.mul_le_mul_right wQ (Nat.succ_pos n)
        omega
      exact h1.trans (le_trans (le_max_left _ _) (le_max_left _ _))
  have hstep : (oracleGatherRound n m k L wQ).step mem₀ =
      PMF.pure (fun v : Fin m ↦ if v.val = 0 then outBits else []) := by
    unfold oracleGatherRound
    rw [MPCRound.step_det]
    congr 1
    funext v
    by_cases hv : v.val = 0
    · simp only [hv, ↓reduceIte]
      have hdrop0 : (mem₀ v).drop wQ =
          encodeNatVec wQ (pHatNat S w b) ++
            encodeNat wW (Nat.floor ((∑ i : Fin n, w i) * (2 : ℝ) ^ b)) := by
        simp only [mem₀, oracleInit, inp, hv, ↓reduceIte, b]
        rw [List.append_assoc, List.drop_append_of_le_length (by simp),
          List.drop_of_length_le (by simp), List.nil_append]
        rfl
      have hdecP : decodeNatVec n wQ (((mem₀ v).drop wQ).take (n * wQ)) = pHatNat S w b := by
        rw [hdrop0, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
        exact decodeNatVec_encodeNatVec hp_lt
      have hdecR : decodeNat (((mem₀ v).drop wQ).drop (n * wQ)) =
          Nat.floor ((∑ i : Fin n, w i) * (2 : ℝ) ^ b) := by
        rw [hdrop0, List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
          List.nil_append]
        exact decodeNat_encodeNat hrhs_lt
      have hdecQ : (fun j : Fin m ↦ decodeNat ((mem₀ j).take wQ)) = qHatNat S w b := by
        funext j
        rw [hmem₀_take j]
        exact decodeNat_encodeNat (hq_lt j)
      simp only [hdecP, hdecR, hdecQ, outBits, oracleEval, b]
    · simp only [hv, ↓reduceIte]
  refine ⟨hstep, ?_⟩
  unfold oracleGatherRound
  refine withinStrictBandwidth_det_singleton _ _ mem₀ hmem₀_len ?_ ?_ ?_
  · intro u
    let z : Fin m := ⟨0, hm⟩
    have hsum : ∑ v : Fin m, (if v.val = 0 then (mem₀ u).take wQ else []).length = wQ := by
      rw [Finset.sum_eq_single z]
      · simp [z, hmem₀_take u]
      · intro v _ hne
        have hv : v.val ≠ 0 := fun h ↦ hne (Fin.ext h)
        simp [hv]
      · intro h; exact absurd (Finset.mem_univ z) h
    rw [hsum]
    have h1 : wQ ≤ m * wQ := by
      have := Nat.mul_le_mul_right wQ hm
      omega
    exact h1.trans (le_trans (le_max_right _ _) (le_max_left _ _))
  · intro v
    by_cases hv : v.val = 0
    · have hsum : ∑ u : Fin m, (if v.val = 0 then (mem₀ u).take wQ else []).length = m * wQ := by
        calc
          ∑ u : Fin m, (if v.val = 0 then (mem₀ u).take wQ else []).length
              = ∑ _u : Fin m, wQ := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                simp [hv, hmem₀_take u]
          _ = m * wQ := by simp
      rw [hsum]
      exact le_trans (le_max_right _ _) (le_max_left _ _)
    · simp [hv]
  · intro v
    have hnext :
        (fun v : Fin m ↦
          if v.val = 0 then
            let rest := (mem₀ v).drop wQ
            let pVec := decodeNatVec n wQ (rest.take (n * wQ))
            let rhsNat := decodeNat (rest.drop (n * wQ))
            let qVec : Fin m → ℕ := fun j ↦ decodeNat (if v.val = 0 then (mem₀ j).take wQ else [])
            let X := bottomKIndices pVec L
            let Z := bottomKIndices qVec (m - k)
            let lhsNat := ∑ i ∈ X, pVec i + ∑ j ∈ Z, qVec j
            encodeOracleOut (if lhsNat ≤ rhsNat then some (X, Z) else none)
          else []) v = if v.val = 0 then outBits else [] := by
      have hstep' := hstep
      unfold oracleGatherRound at hstep'
      rw [MPCRound.step_det] at hstep'
      exact congrFun (pmf_pure_inj hstep') v
    dsimp only at hnext ⊢
    rw [hnext]
    split_ifs
    · simp only [outBits, length_encodeOracleOut]
      exact le_max_right _ _
    · simp

/-- Explicit bit-width bound for `pHatNat`, `qHatNat`, and `rhsNat` whenever
`∀ i, w i ≤ (N : ℝ) ^ C` (`main.tex:381-382`). -/
theorem oracle_bit_bounds {n m N C : ℕ} (S : Fin m → Finset (Fin n))
    (hcov : AllCovered S) (hN : 2 ≤ N) (hn : n ≤ N)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hw_ub : ∀ i, w i ≤ (N : ℝ) ^ C) :
    let b := truncBits N
    let wB := b + (C + 1) * (Nat.clog 2 N + 1) + 1
    (∀ i : Fin n, pHatNat S w b i < 2 ^ wB) ∧
    (∀ j : Fin m, qHatNat S w b j < 2 ^ wB) ∧
    Nat.floor ((∑ i : Fin n, w i) * (2 : ℝ) ^ b) < 2 ^ wB := by
  intro b wB
  have hNpow : (N : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 N + 1) := by
    have h1 : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by decide) N
    have h2 : 2 ^ Nat.clog 2 N ≤ 2 ^ (Nat.clog 2 N + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    exact_mod_cast h1.trans h2
  have hNC1 : (N : ℝ) ^ (C + 1) < (2 : ℝ) ^ ((C + 1) * (Nat.clog 2 N + 1) + 1) := by
    have h1 : (N : ℝ) ^ (C + 1) ≤ ((2 : ℝ) ^ (Nat.clog 2 N + 1)) ^ (C + 1) :=
      pow_le_pow_left₀ (by positivity) hNpow (C + 1)
    rw [← pow_mul, mul_comm (Nat.clog 2 N + 1) (C + 1)] at h1
    have h2 : (2 : ℝ) ^ ((C + 1) * (Nat.clog 2 N + 1)) <
        (2 : ℝ) ^ ((C + 1) * (Nat.clog 2 N + 1) + 1) := by
      rw [pow_succ]
      have : (0 : ℝ) < (2 : ℝ) ^ ((C + 1) * (Nat.clog 2 N + 1)) := by positivity
      linarith
    exact lt_of_le_of_lt h1 h2
  have hbound : (N : ℝ) ^ (C + 1) * (2 : ℝ) ^ b < (2 : ℝ) ^ wB := by
    calc
      (N : ℝ) ^ (C + 1) * (2 : ℝ) ^ b
          < (2 : ℝ) ^ ((C + 1) * (Nat.clog 2 N + 1) + 1) * (2 : ℝ) ^ b :=
            mul_lt_mul_of_pos_right hNC1 (by positivity)
      _ = (2 : ℝ) ^ wB := by
            rw [← pow_add]
            congr 1
            omega
  have hp_le_w : ∀ i : Fin n, oracleP S w i ≤ (N : ℝ) ^ C := by
    intro i
    unfold oracleP
    have hfi : (1 : ℝ) ≤ (freq S i : ℝ) := by exact_mod_cast hcov i
    calc
      w i / (freq S i : ℝ) ≤ w i / 1 := div_le_div_of_nonneg_left (hw i) (by norm_num) hfi
      _ = w i := div_one _
      _ ≤ (N : ℝ) ^ C := hw_ub i
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hsum_le : ∑ i : Fin n, w i ≤ (N : ℝ) ^ (C + 1) := by
    calc
      ∑ i : Fin n, w i ≤ ∑ _i : Fin n, (N : ℝ) ^ C := Finset.sum_le_sum fun i _ ↦ hw_ub i
      _ = (n : ℝ) * (N : ℝ) ^ C := by simp
      _ ≤ (N : ℝ) * (N : ℝ) ^ C := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
      _ = (N : ℝ) ^ (C + 1) := by rw [pow_succ']
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hlt : oracleP S w i * (2 : ℝ) ^ b < (2 : ℝ) ^ wB := by
      have h1 : oracleP S w i ≤ (N : ℝ) ^ (C + 1) := by
        calc
          oracleP S w i ≤ (N : ℝ) ^ C := hp_le_w i
          _ = 1 * (N : ℝ) ^ C := (one_mul _).symm
          _ ≤ (N : ℝ) * (N : ℝ) ^ C := mul_le_mul_of_nonneg_right hN1 (by positivity)
          _ = (N : ℝ) ^ (C + 1) := by rw [pow_succ']
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 (by positivity)) hbound
    have hfloor : (pHatNat S w b i : ℝ) < (2 : ℝ) ^ wB :=
      lt_of_le_of_lt
        (Nat.floor_le (mul_nonneg (div_nonneg (hw i) (Nat.cast_nonneg _)) (by positivity))) hlt
    exact_mod_cast hfloor
  · intro j
    have hq_le : (qHatNat S w b j : ℝ) ≤ (N : ℝ) ^ (C + 1) * (2 : ℝ) ^ b := by
      unfold qHatNat
      rw [Nat.cast_sum]
      calc
        ∑ i ∈ S j, (pHatNat S w b i : ℝ)
            ≤ ∑ i ∈ S j, (N : ℝ) ^ C * (2 : ℝ) ^ b := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact (Nat.floor_le (mul_nonneg (div_nonneg (hw i) (Nat.cast_nonneg _))
                (by positivity))).trans (mul_le_mul_of_nonneg_right (hp_le_w i) (by positivity))
        _ = ((S j).card : ℝ) * ((N : ℝ) ^ C * (2 : ℝ) ^ b) := by simp
        _ ≤ (N : ℝ) * ((N : ℝ) ^ C * (2 : ℝ) ^ b) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hcard : (S j).card ≤ N :=
                (by simpa using Finset.card_le_univ (S j) : (S j).card ≤ n).trans hn
              exact_mod_cast hcard
        _ = (N : ℝ) ^ (C + 1) * (2 : ℝ) ^ b := by rw [pow_succ', mul_assoc]
    have hlt : (qHatNat S w b j : ℝ) < (2 : ℝ) ^ wB := lt_of_le_of_lt hq_le hbound
    exact_mod_cast hlt
  · have hlt : (∑ i : Fin n, w i) * (2 : ℝ) ^ b < (2 : ℝ) ^ wB :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hsum_le (by positivity)) hbound
    have hfloor : (Nat.floor ((∑ i : Fin n, w i) * (2 : ℝ) ^ b) : ℝ) < (2 : ℝ) ^ wB :=
      lt_of_le_of_lt
        (Nat.floor_le (mul_nonneg (Finset.sum_nonneg fun i _ ↦ hw i) (by positivity))) hlt
    exact_mod_cast hfloor

/-- Lemma 4 (`lem:oracle`, `main.tex:375-384`): in 2 (`O(1)`) rounds under `WithinMemory`
with `O(N log N)` bits per machine (when `∀ i, w i ≤ N^C`), all machines learn either that
`Ψ₂` is infeasible or obtain a common binary solution `(X, Z) ∈ P` satisfying
`oracleLHS ≤ ∑ i, w i + 1 / N^5`. -/
theorem lem_oracle {n m N k L C : ℕ} (hm : 0 < m)
    (S : Fin m → Finset (Fin n)) (hcov : AllCovered S)
    (hN : 2 ≤ N) (hn : n ≤ N) (hmN : m ≤ N) (hk : k ≤ m) (hL : L ≤ n)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hw_ub : ∀ i, w i ≤ (N : ℝ) ^ C) :
    let wB := truncBits N + (C + 1) * (Nat.clog 2 N + 1) + 1
    let B := max (max ((n + 1) * wB + wB) (m * wB)) (1 + n + m)
    let proto := oracleProtocol n m k L N wB wB
    let inp : Fin m → OracleInput n m := fun j ↦ ⟨S j, freq S, w⟩
    proto.rounds = 2 ∧
    proto.WithinMemory B inp ∧
    proto.run inp = PMF.pure (fun _ ↦ oracleEval S k L N w) ∧
    (oracleEval S k L N w = none →
      ∀ x z, ConvexRegionP n m k (L : ℝ) x z → ∑ i : Fin n, w i < oracleLHS S w x z) ∧
    (∀ X Z, oracleEval S k L N w = some (X, Z) →
      ConvexRegionP n m k (L : ℝ) (indicatorVec X) (indicatorVec Z) ∧
      oracleLHS S w (indicatorVec X) (indicatorVec Z) ≤ ∑ i : Fin n, w i + 1 / (N : ℝ) ^ 5) := by
  intro wB B proto inp
  obtain ⟨hp_lt, hq_lt, hrhs_lt⟩ := oracle_bit_bounds S hcov hN hn hw hw_ub
  obtain ⟨hstep1, hbw1⟩ := oracleGatherRound_spec (k := k) (L := L) hm S w hp_lt hq_lt hrhs_lt
  let outBits := encodeOracleOut (oracleEval S k L N w)
  let mem₁ : Fin m → List Bool := fun v ↦ if v.val = 0 then outBits else []
  have hstep2 : (oracleBroadcastRound m).step mem₁ = PMF.pure (fun _ ↦ outBits) := by
    unfold oracleBroadcastRound
    rw [MPCRound.step_det]
    congr 1
    funext v
    simp [hm, mem₁]
  have hbw2 : WithinMemory B [oracleBroadcastRound m] mem₁ := by
    unfold oracleBroadcastRound
    refine withinMemory_det_singleton _ _ mem₁ ?_ ?_ ?_ ?_
    · intro u
      dsimp only [mem₁]
      split_ifs
      · simp only [outBits, length_encodeOracleOut]; exact le_max_right _ _
      · simp
    · intro u _
      split_ifs with hu
      · simp only [mem₁, hu, ↓reduceIte, outBits, length_encodeOracleOut]
        exact le_max_right _ _
      · simp
    · intro v
      let z : Fin m := ⟨0, hm⟩
      have hsum : ∑ u : Fin m, (if u.val = 0 then mem₁ u else []).length = 1 + n + m := by
        rw [Finset.sum_eq_single z]
        · simp [z, mem₁, outBits]
        · intro u _ hne
          have hu : u.val ≠ 0 := fun h ↦ hne (Fin.ext h)
          simp [hu]
        · intro h; exact absurd (Finset.mem_univ z) h
      rw [hsum]
      exact le_max_right _ _
    · intro _
      simp only [hm, ↓reduceDIte, mem₁, ↓reduceIte, outBits, length_encodeOracleOut]
      exact le_max_right _ _
  have hrun1 : runSteps [oracleGatherRound n m k L wB]
      (fun u ↦ oracleInit n m N wB wB u (inp u)) = PMF.pure mem₁ := by
    rw [runSteps_cons, hstep1, PMF.pure_bind, runSteps_nil]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rw [MPCProtocol.withinMemory_iff]; dsimp only [proto, oracleProtocol]
    have hsplit : [oracleGatherRound n m k L wB, oracleBroadcastRound m] =
        [oracleGatherRound n m k L wB] ++ [oracleBroadcastRound m] := rfl
    rw [hsplit]
    refine withinMemory_append (withinMemory_of_withinStrictBandwidth hbw1) ?_
    intro m' hm'
    rw [hrun1, PMF.support_pure, Set.mem_singleton_iff] at hm'
    subst hm'
    exact hbw2
  · rw [MPCProtocol.run_eq_map]; dsimp only [proto, oracleProtocol]
    have hsplit : [oracleGatherRound n m k L wB, oracleBroadcastRound m] =
        [oracleGatherRound n m k L wB] ++ [oracleBroadcastRound m] := rfl
    rw [hsplit, runSteps_append]
    rw [hrun1, PMF.pure_bind]
    have hrun2 : runSteps [oracleBroadcastRound m] mem₁ = PMF.pure (fun _ ↦ outBits) := by
      simp [hstep2]
    rw [hrun2]
    simp [PMF.map, PMF.pure_bind, Function.comp_apply, outBits]
  · exact oracleEval_infeasible_sound S hN hn hmN hk hL hw
  · intro X Z hsome
    exact ⟨(oracleEval_feasible_spec S hN hn hmN hk hL hw hsome).2.2.1,
      (oracleEval_feasible_spec S hN hn hmN hk hL hw hsome).2.2.2⟩

/-- Strict-symmetric-bandwidth variant of Lemma 4 (`oracleStrictProtocol`): runs in
`1 + Nat.clog 2 m` rounds under `WithinStrictBandwidth` with `O(N log N)` bits per machine. -/
theorem lem_oracle_strict {n m N k L C : ℕ} (hm : 0 < m)
    (S : Fin m → Finset (Fin n)) (hcov : AllCovered S)
    (hN : 2 ≤ N) (hn : n ≤ N)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hw_ub : ∀ i, w i ≤ (N : ℝ) ^ C) :
    let wB := truncBits N + (C + 1) * (Nat.clog 2 N + 1) + 1
    let B := max (max ((n + 1) * wB + wB) (m * wB)) (1 + n + m)
    let proto := oracleStrictProtocol n m k L N wB wB
    let inp : Fin m → OracleInput n m := fun j ↦ ⟨S j, freq S, w⟩
    proto.rounds = 1 + Nat.clog 2 m ∧
    proto.WithinStrictBandwidth B inp ∧
    proto.run inp = PMF.pure (fun _ ↦ oracleEval S k L N w) := by
  intro wB B proto inp
  obtain ⟨hp_lt, hq_lt, hrhs_lt⟩ := oracle_bit_bounds S hcov hN hn hw hw_ub
  obtain ⟨hstep1, hbw1⟩ := oracleGatherRound_spec (k := k) (L := L) hm S w hp_lt hq_lt hrhs_lt
  let outBits := encodeOracleOut (oracleEval S k L N w)
  let mem₁ : Fin m → List Bool := fun v ↦ if v.val = 0 then outBits else []
  have hmem₁_len : ∀ u : Fin m, (mem₁ u).length ≤ B := fun u ↦ by
    dsimp only [mem₁]
    split_ifs
    · simp only [outBits, length_encodeOracleOut]; exact le_max_right _ _
    · simp
  obtain ⟨hrun2, hbw2⟩ := broadcastTreeSteps_spec hm outBits mem₁ (by simp [mem₁]) hmem₁_len
  have hrun1 : runSteps [oracleGatherRound n m k L wB]
      (fun u ↦ oracleInit n m N wB wB u (inp u)) = PMF.pure mem₁ := by
    rw [runSteps_cons, hstep1, PMF.pure_bind, runSteps_nil]
  refine ⟨?_, ?_, ?_⟩
  · rw [MPCProtocol.rounds_eq_length]; simp only [proto, oracleStrictProtocol, List.length_append,
      List.length_singleton, length_broadcastTreeSteps]
  · rw [MPCProtocol.withinStrictBandwidth_iff]; dsimp only [proto, oracleStrictProtocol]
    refine withinStrictBandwidth_append hbw1 ?_
    intro m' hm'
    rw [hrun1, PMF.support_pure, Set.mem_singleton_iff] at hm'
    subst hm'
    exact hbw2
  · rw [MPCProtocol.run_eq_map]; dsimp only [proto, oracleStrictProtocol]
    rw [runSteps_append, hrun1, PMF.pure_bind, hrun2]
    simp [PMF.map, PMF.pure_bind, Function.comp_apply, outBits]


/-! ### Semantic API Lemmas for Oracle Quantities and Dyadic Truncation -/

/-- Coordinate formula for `oracleP`. -/
theorem oracleP_eq_div {n m : ℕ} (S : Fin m → Finset (Fin n)) (w : Fin n → ℝ) (i : Fin n) :
    oracleP S w i = w i / (freq S i : ℝ) := rfl

/-- Coordinate formula for `oracleQ`. -/
theorem oracleQ_eq_sum {n m : ℕ} (S : Fin m → Finset (Fin n)) (w : Fin n → ℝ) (j : Fin m) :
    oracleQ S w j = ∑ i ∈ S j, oracleP S w i := rfl

/-- Expansion of `oracleLHS`. -/
theorem oracleLHS_eq_sum {n m : ℕ} (S : Fin m → Finset (Fin n)) (w : Fin n → ℝ)
    (x : Fin n → ℝ) (z : Fin m → ℝ) :
    oracleLHS S w x z = ∑ i : Fin n,
      oracleP S w i * (x i + ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z j) := rfl

/-- Floor formula for `truncNat`. -/
theorem truncNat_eq_natFloor (b : ℕ) (r : ℝ) :
    truncNat b r = Nat.floor (r * (2 : ℝ) ^ b) := rfl

/-- Coordinate formula for `pHatNat`. -/
theorem pHatNat_eq_truncNat {n m : ℕ} (S : Fin m → Finset (Fin n)) (w : Fin n → ℝ)
    (b : ℕ) (i : Fin n) :
    pHatNat S w b i = truncNat b (oracleP S w i) := rfl

/-- Coordinate formula for `pHat`. -/
theorem pHat_eq_div {n m : ℕ} (S : Fin m → Finset (Fin n)) (w : Fin n → ℝ) (b : ℕ) (i : Fin n) :
    pHat S w b i = (pHatNat S w b i : ℝ) / (2 : ℝ) ^ b := rfl

/-- Coordinate formula for `qHatNat`. -/
theorem qHatNat_eq_sum {n m : ℕ} (S : Fin m → Finset (Fin n)) (w : Fin n → ℝ)
    (b : ℕ) (j : Fin m) :
    qHatNat S w b j = ∑ i ∈ S j, pHatNat S w b i := rfl

/-- Coordinate formula for `qHat`. -/
theorem qHat_eq_div {n m : ℕ} (S : Fin m → Finset (Fin n)) (w : Fin n → ℝ) (b : ℕ) (j : Fin m) :
    qHat S w b j = (qHatNat S w b j : ℝ) / (2 : ℝ) ^ b := rfl

/-- Expansion of `oracleLHSHat`. -/
theorem oracleLHSHat_eq_sum {n m : ℕ} (S : Fin m → Finset (Fin n)) (w : Fin n → ℝ)
    (b : ℕ) (x : Fin n → ℝ) (z : Fin m → ℝ) :
    oracleLHSHat S w b x z =
      ∑ i : Fin n, pHat S w b i * x i + ∑ j : Fin m, qHat S w b j * z j := rfl

/-- Coordinate formula for `indicatorVec`. -/
theorem indicatorVec_eq_ite {r : ℕ} (A : Finset (Fin r)) (i : Fin r) :
    indicatorVec A i = if i ∈ A then (1 : ℝ) else 0 := rfl

/-- Branch equation for `oracleEval`. -/
theorem oracleEval_eq_ite {n m : ℕ} (S : Fin m → Finset (Fin n)) (k L N : ℕ) (w : Fin n → ℝ) :
    oracleEval S k L N w =
      let b := truncBits N
      let X := bottomKIndices (pHatNat S w b) L
      let Z := bottomKIndices (qHatNat S w b) (m - k)
      if ∑ i ∈ X, pHatNat S w b i + ∑ j ∈ Z, qHatNat S w b j ≤
          Nat.floor ((∑ i : Fin n, w i) * (2 : ℝ) ^ b)
      then some (X, Z) else none := rfl

end Papers.arxiv_2411_11277

end
