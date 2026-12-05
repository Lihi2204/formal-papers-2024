module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02543.Defs
public import Papers.arxiv_2403_02543.DQMASimPoly
public import Papers.arxiv_2403_02543.FlowTheoryCore

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.DQMASimCore
import Papers.arxiv_2403_02543.DQMASimMarkov
import Papers.arxiv_2403_02543.PDQMASimCore
import Papers.arxiv_2403_02543.PDQMASimPoly

/-!
# Analytical Accuracy Proof for the `DQMA ⊆ NEXP` Verifier

Proves the `L¹` Born-marginal perturbation lemma (`l1_normSq_sub_le`), the exponential error budget
(`dqma_error_budget`), and the main simulation accuracy bound (`dqmaPaddedCheck_diff_lt`) showing
that whenever `dqmaPaddedCheck` accepts a witness `b`, the scaled history sum approximates
`V.acceptProb T_flow x φ` within `< 1 / 12`.

## Main results

* `Papers.arxiv_2403_02543.l1_normSq_sub_le`: `L¹` distance of squared amplitudes bounded by
  `‖u - v‖ * (‖u‖ + ‖v‖)`.
* `Papers.arxiv_2403_02543.dqmaPaddedCheck_diff_lt`: `< 1 / 12` accuracy bound for accepted
  `DQMAWitness` certificates.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.Quantum Cslib.Complexity Cslib.BitString
open Turing.MultiTapeTM ComputableInPolyTime
open Matrix Finset Real
open scoped BigOperators

/-! ### Part 1: Analytical Error Budget and Born-Marginal Perturbation -/

theorem l1_normSq_sub_le {m : ℕ} (u v : Qubits m) :
    (∑ i : Fin (2 ^ m),
      |‖u.ofLp ((BitString.equivFin m).symm i)‖ ^ 2 -
        ‖v.ofLp ((BitString.equivFin m).symm i)‖ ^ 2|) ≤
      ‖u - v‖ * (‖u‖ + ‖v‖) := by
  have heqv : (∑ i : Fin (2 ^ m),
      |‖u.ofLp ((BitString.equivFin m).symm i)‖ ^ 2 -
        ‖v.ofLp ((BitString.equivFin m).symm i)‖ ^ 2|) =
      ∑ x : Fin m → Bool, |‖u.ofLp x‖ ^ 2 - ‖v.ofLp x‖ ^ 2| :=
    Fintype.sum_equiv (BitString.equivFin m).symm _ _ fun _ => rfl
  rw [heqv]
  have hpt (x : Fin m → Bool) :
      |‖u.ofLp x‖ ^ 2 - ‖v.ofLp x‖ ^ 2| ≤ ‖(u - v).ofLp x‖ * (‖u.ofLp x‖ + ‖v.ofLp x‖) := by
    have hfac : ‖u.ofLp x‖ ^ 2 - ‖v.ofLp x‖ ^ 2 =
        (‖u.ofLp x‖ - ‖v.ofLp x‖) * (‖u.ofLp x‖ + ‖v.ofLp x‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
  have hsum_le : (∑ x : Fin m → Bool, |‖u.ofLp x‖ ^ 2 - ‖v.ofLp x‖ ^ 2|) ≤
      ∑ x : Fin m → Bool, ‖(u - v).ofLp x‖ * (‖u.ofLp x‖ + ‖v.ofLp x‖) :=
    Finset.sum_le_sum fun x _ => hpt x
  refine hsum_le.trans (le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (by positivity)))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m → Bool))
    (fun x => ‖(u - v).ofLp x‖) (fun x => ‖u.ofLp x‖ + ‖v.ofLp x‖)
  have hsum_uv : (∑ x : Fin m → Bool, (‖u.ofLp x‖ + ‖v.ofLp x‖) ^ 2) ≤ (‖u‖ + ‖v‖) ^ 2 := by
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m → Bool))
      (fun x => ‖u.ofLp x‖) (fun x => ‖v.ofLp x‖)
    rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq] at hcs2
    have hcross : (∑ x : Fin m → Bool, ‖u.ofLp x‖ * ‖v.ofLp x‖) ≤ ‖u‖ * ‖v‖ :=
      le_of_sq_le_sq (by simpa [mul_pow] using hcs2) (by positivity)
    have hexp : (∑ x : Fin m → Bool, (‖u.ofLp x‖ + ‖v.ofLp x‖) ^ 2) =
        (∑ x : Fin m → Bool, ‖u.ofLp x‖ ^ 2) +
          2 * (∑ x : Fin m → Bool, ‖u.ofLp x‖ * ‖v.ofLp x‖) +
          (∑ x : Fin m → Bool, ‖v.ofLp x‖ ^ 2) := by
      have (x : Fin m → Bool) :
          (‖u.ofLp x‖ + ‖v.ofLp x‖) ^ 2 =
            ‖u.ofLp x‖ ^ 2 + 2 * (‖u.ofLp x‖ * ‖v.ofLp x‖) + ‖v.ofLp x‖ ^ 2 := by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, ← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq]
    nlinarith
  rw [← EuclideanSpace.norm_sq_eq] at hcs
  calc (∑ x : Fin m → Bool, ‖(u - v).ofLp x‖ * (‖u.ofLp x‖ + ‖v.ofLp x‖)) ^ 2
      ≤ ‖u - v‖ ^ 2 * ∑ x : Fin m → Bool, (‖u.ofLp x‖ + ‖v.ofLp x‖) ^ 2 := hcs
    _ ≤ ‖u - v‖ ^ 2 * (‖u‖ + ‖v‖) ^ 2 := mul_le_mul_of_nonneg_left hsum_uv (sq_nonneg _)
    _ = (‖u - v‖ * (‖u‖ + ‖v‖)) ^ 2 := by ring

private theorem dqma_error_budget (m T : ℕ) :
    let P := 6 * m + 4 * T + 40
    let D : ℝ := (2 : ℝ) ^ P
    let N : ℝ := (2 : ℝ) ^ m
    8 * N / D ≤ 1 / 2 ∧
    (8 * N + 2 * (T : ℝ)) / D ≤ 1 ∧
    1600 * N ^ 5 * ((T + 1 : ℕ) : ℝ) / D ≤ (1 / (300 * ((T + 1 : ℕ) : ℝ))) ^ 2 ∧
    24 * N / D + 2 * (T : ℝ) * (1 / (300 * ((T + 1 : ℕ) : ℝ))) + 1 / 1024 < 1 / 12 := by
  intro P D N
  have h2_40 : (2 : ℝ) ^ 40 = 1099511627776 := by norm_num
  have hD_eq : D = N ^ 6 * (2 : ℝ) ^ (4 * T) * 1099511627776 := by
    dsimp only [D, P, N]
    rw [pow_add, pow_add, h2_40, mul_comm 6 m, pow_mul]
  have hN_ge : (1 : ℝ) ≤ N := one_le_pow₀ (by norm_num)
  have hN_le6 : N ≤ N ^ 6 := by
    have : N ^ 1 ≤ N ^ 6 := pow_le_pow_right₀ hN_ge (by omega)
    simpa using this
  have hN5_le6 : N ^ 5 ≤ N ^ 6 := pow_le_pow_right₀ hN_ge (by omega)
  have h2T_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * T) := one_le_pow₀ (by norm_num)
  have hT1_le : ((T + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ T := by
    have h1 : T + 1 ≤ 2 ^ (T + 1) := Nat.lt_two_pow_self.le
    have h2 : ((T + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (T + 1) := by exact_mod_cast h1
    rw [pow_succ'] at h2; exact h2
  have hT1_cube : ((T + 1 : ℕ) : ℝ) ^ 3 ≤ 8 * (2 : ℝ) ^ (4 * T) := by
    have h1 : ((T + 1 : ℕ) : ℝ) ^ 3 ≤ (2 * (2 : ℝ) ^ T) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hT1_le 3
    have h2 : (2 * (2 : ℝ) ^ T) ^ 3 = 8 * (2 : ℝ) ^ (3 * T) := by
      rw [mul_pow, ← pow_mul, mul_comm T 3]; norm_num
    have h3 : (2 : ℝ) ^ (3 * T) ≤ (2 : ℝ) ^ (4 * T) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hD_pos : (0 : ℝ) < D := by positivity
  have h1 : 8 * N / D ≤ 1 / 2 := by
    rw [div_le_iff₀ hD_pos, hD_eq]
    have : N ≤ N ^ 6 * (2 : ℝ) ^ (4 * T) := by nlinarith
    linarith
  have h2 : (8 * N + 2 * (T : ℝ)) / D ≤ 1 := by
    rw [div_le_iff₀ hD_pos, one_mul, hD_eq]
    have hT_le : (T : ℝ) ≤ (2 : ℝ) ^ (4 * T) := by
      have : T ≤ 2 ^ (4 * T) :=
        (Nat.le_mul_of_pos_left T (by norm_num)).trans Nat.lt_two_pow_self.le
      exact_mod_cast this
    have hN_prod : N ≤ N ^ 6 * (2 : ℝ) ^ (4 * T) := by nlinarith
    have hT_prod : (2 : ℝ) ^ (4 * T) ≤ N ^ 6 * (2 : ℝ) ^ (4 * T) := by nlinarith
    nlinarith
  have h3 : 1600 * N ^ 5 * ((T + 1 : ℕ) : ℝ) / D ≤ (1 / (300 * ((T + 1 : ℕ) : ℝ))) ^ 2 := by
    have hden_pos : (0 : ℝ) < (300 * ((T + 1 : ℕ) : ℝ)) ^ 2 := by positivity
    rw [_root_.one_div_pow, div_le_div_iff₀ hD_pos hden_pos, one_mul, hD_eq]
    have hlhs : 1600 * N ^ 5 * ((T + 1 : ℕ) : ℝ) * (300 * ((T + 1 : ℕ) : ℝ)) ^ 2 =
        144000000 * N ^ 5 * ((T + 1 : ℕ) : ℝ) ^ 3 := by ring
    rw [hlhs]
    have hmul1 : N ^ 5 * ((T + 1 : ℕ) : ℝ) ^ 3 ≤ N ^ 6 * (8 * (2 : ℝ) ^ (4 * T)) :=
      mul_le_mul hN5_le6 hT1_cube (by positivity) (by positivity)
    linarith
  have h4 : 24 * N / D + 2 * (T : ℝ) * (1 / (300 * ((T + 1 : ℕ) : ℝ))) + 1 / 1024 < 1 / 12 := by
    have hA : 24 * N / D ≤ 1 / 1000 := by
      rw [div_le_iff₀ hD_pos, hD_eq]
      have : N ≤ N ^ 6 * (2 : ℝ) ^ (4 * T) := by nlinarith
      linarith
    have hB : 2 * (T : ℝ) * (1 / (300 * ((T + 1 : ℕ) : ℝ))) ≤ 2 / 300 := by
      have hT1_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
      have hT_lt : (T : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by push_cast; linarith
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  exact ⟨h1, h2, h3, h4⟩

/-! ### Part 2: Main Simulation Accuracy Bound (`|acceptProb - totalScaled / 2^P_div| < 1/12`) -/

private theorem dqma_step_l1_bound {m T P D : ℕ} (hD_eq : D = 2 ^ P)
    (t : Fin T) (g : DQPGate) (hg_wf : g.WellFormed m)
    (ψt : Qubits m) (hψt_norm : ‖ψt‖ = 1)
    (vt vt1 : List (ℤ × ℤ)) (st : DQMAStepWitness)
    (hchk : dqmaStepCheck (2 ^ m) T P t.val g vt vt1 st = true)
    (hbud3 : 1600 * ((2 : ℝ) ^ m) ^ 5 * ((T + 1 : ℕ) : ℝ) / (2 : ℝ) ^ P ≤
      (1 / (300 * ((T + 1 : ℕ) : ℝ))) ^ 2)
    (p_ap_t p_ap_t1 : Fin (2 ^ m) → ℝ)
    (hp_ap_t : ∀ i : Fin (2 ^ m),
      p_ap_t i = ((vt.map normSqInt).getD i.val 0 : ℝ) / ((D : ℝ) ^ (t.val + 1)) ^ 2)
    (hp_ap_t1 : ∀ j : Fin (2 ^ m),
      p_ap_t1 j = ((vt1.map normSqInt).getD j.val 0 : ℝ) / ((D : ℝ) ^ (t.val + 1 + 1)) ^ 2)
    (hp_err_t : (∑ i : Fin (2 ^ m),
      |p_ap_t i - ‖ψt.ofLp ((BitString.equivFin m).symm i)‖ ^ 2|) ≤
      30 * ((2 ^ m : ℕ) : ℝ) * ((T + 1 : ℕ) : ℝ) / (D : ℝ))
    (hq_err_t : (∑ j : Fin (2 ^ m),
      |p_ap_t1 j - ‖(g.eval m ψt).ofLp ((BitString.equivFin m).symm j)‖ ^ 2|) ≤
      30 * ((2 ^ m : ℕ) : ℝ) * ((T + 1 : ℕ) : ℝ) / (D : ℝ)) :
    let N := 2 ^ m
    let p_t : Fin N → ℝ := fun i => ‖ψt.ofLp ((BitString.equivFin m).symm i)‖ ^ 2
    let S_t : Matrix (Fin N) (Fin N) ℝ := T_flow.S N (pureDensity ψt) (g.unitary m)
    let Phat : Matrix (Fin N) (Fin N) ℝ :=
      fun i j => (st.1.getD (i.val * N + j.val) 0 : ℝ) / (D : ℝ)
    let Shat : Matrix (Fin N) (Fin N) ℝ :=
      fun i j => if ∑ j' : Fin N, Phat i j' = 0 then 0 else Phat i j / ∑ j' : Fin N, Phat i j'
    (∑ i : Fin N, ∑ j : Fin N, p_t i * |S_t i j - Shat i j|) ≤
      2 * (1 / (300 * ((T + 1 : ℕ) : ℝ))) := by
  intro N p_t S_t Phat Shat
  have hD_pos : 0 < D := by rw [hD_eq]; exact Nat.pow_pos (by norm_num)
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hDcast : (D : ℝ) = (2 : ℝ) ^ P := by rw [hD_eq, Nat.cast_pow, Nat.cast_ofNat]
  have hNcast : (N : ℝ) = (2 : ℝ) ^ m := by simp only [N, Nat.cast_pow, Nat.cast_ofNat]
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by rw [hNcast]; exact one_le_pow₀ (by norm_num)
  have hT1_ge1 : (1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos T
  have hρ : IsDensityMatrix (pureDensity ψt) := isDensityMatrix_pureDensity hψt_norm
  have hS_t_nn (i j : Fin N) : 0 ≤ S_t i j := (T_flow.rowStochastic N _ _ hρ).1 i j
  have hS_t_row (i : Fin N) : ∑ j : Fin N, S_t i j = 1 := (T_flow.rowStochastic N _ _ hρ).2 i
  rw [dqmaStepCheck_eq_true_iff] at hchk
  rcases hchk with ⟨_, _, _, hdualsOk, hentriesOk, hrowOk, hcolOk, hgapOk⟩
  set α_int := st.2.1.map decodeSigned
  set β_int := st.2.2.map decodeSigned
  let Pvec : FlowVec N := WithLp.toLp 2 fun e : Fin N × Fin N => Phat e.1 e.2
  let α : Fin N → ℝ := fun i => (α_int.getD i.val 0 : ℝ) / (D : ℝ)
  let β : Fin N → ℝ := fun j => (β_int.getD j.val 0 : ℝ) / (D : ℝ)
  have hα_bd (i : Fin N) : |α i| ≤ 3 * (N : ℝ) := by
    have hi := hdualsOk i.val i.isLt
    have h1 : |(α_int.getD i.val 0 : ℝ)| ≤ 3 * (N : ℝ) * (D : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, hD_eq]
      exact_mod_cast hi.1
    dsimp only [α]; rw [abs_div, abs_of_pos hDr, div_le_iff₀ hDr]; exact h1
  have hβ_bd (j : Fin N) : |β j| ≤ 3 * (N : ℝ) := by
    have hj := hdualsOk j.val j.isLt
    have h1 : |(β_int.getD j.val 0 : ℝ)| ≤ 3 * (N : ℝ) * (D : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, hD_eq]
      exact_mod_cast hj.2
    dsimp only [β]; rw [abs_div, abs_of_pos hDr, div_le_iff₀ hDr]; exact h1
  have hcell (i j : Fin N) :
      Pvec.ofLp (i, j) ≤ 1 ∧
      (dqpGateSupp g i.val j.val = false → Pvec.ofLp (i, j) = 0) ∧
      (dqpGateSupp g i.val j.val = true → -(3 / (D : ℝ)) ≤ Pvec.ofLp (i, j) + α i + β j) := by
    have hij := hentriesOk i.val i.isLt j.val j.isLt
    refine ⟨?_, fun hoff => ?_, fun hon => ?_⟩
    · have hle : (st.1.getD (i.val * N + j.val) 0 : ℝ) ≤ (D : ℝ) := by
        rw [hD_eq]; exact_mod_cast hij.1
      change Phat i j ≤ 1; dsimp only [Phat]; rw [div_le_one hDr]; exact hle
    · have h0 : st.1.getD (i.val * N + j.val) 0 = 0 := by simpa [hoff] using hij.2
      change Phat i j = 0; dsimp only [Phat]; rw [h0, Nat.cast_zero, zero_div]
    · have hf : (0 : ℤ) ≤ (st.1.getD (i.val * N + j.val) 0 : ℤ) +
          α_int.getD i.val 0 + β_int.getD j.val 0 + 3 := by simpa [hon] using hij.2
      have hfr : (0 : ℝ) ≤ (st.1.getD (i.val * N + j.val) 0 : ℝ) +
          (α_int.getD i.val 0 : ℝ) + (β_int.getD j.val 0 : ℝ) + 3 := by exact_mod_cast hf
      change -(3 / (D : ℝ)) ≤ Phat i j + α i + β j
      have : Phat i j + α i + β j + 3 / (D : ℝ) =
          ((st.1.getD (i.val * N + j.val) 0 : ℝ) + (α_int.getD i.val 0 : ℝ) +
            (β_int.getD j.val 0 : ℝ) + 3) / (D : ℝ) := by
        dsimp only [Phat, α, β]; ring
      have hnn : 0 ≤ ((st.1.getD (i.val * N + j.val) 0 : ℝ) + (α_int.getD i.val 0 : ℝ) +
          (β_int.getD j.val 0 : ℝ) + 3) / (D : ℝ) := div_nonneg hfr hDr.le
      linarith
  have hlist_sum_fin (f : ℕ → ℕ) : ((List.range N).map f).sum = ∑ k : Fin N, f k.val := by
    have hfn : (List.range N).map f = List.ofFn fun k : Fin N => f k.val := by
      apply List.ext_getElem (by simp); intro k hk _; simp
    rw [hfn, List.sum_ofFn]
  have hlist_sum_finZ (f : ℕ → ℤ) : ((List.range N).map f).sum = ∑ k : Fin N, f k.val := by
    have hfn : (List.range N).map f = List.ofFn fun k : Fin N => f k.val := by
      apply List.ext_getElem (by simp); intro k hk _; simp
    rw [hfn, List.sum_ofFn]
  have hDp_eq (k : ℕ) : ((2 ^ (P * k) : ℕ) : ℝ) = (D : ℝ) ^ k := by
    rw [hDcast, ← pow_mul]; push_cast; rfl
  have hrow_ap :
      (∑ i : Fin N, |(∑ j : Fin N, Phat i j) - p_ap_t i|) ≤
        64 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := by
    have hleR : (((List.range N).map fun i =>
          let Ri := ((List.range N).map fun j => st.1.getD (i * N + j) 0).sum
          (((2 ^ (P * (2 * t.val + 1)) * Ri : ℕ) : ℤ) -
            ((vt.map normSqInt).getD i 0 : ℕ) : ℤ).natAbs).sum : ℝ) ≤
        ((64 * N * N * (T + 1) * 2 ^ (P * (2 * t.val + 1)) : ℕ) : ℝ) := by
      exact_mod_cast hrowOk
    rw [hlist_sum_fin, Nat.cast_sum] at hleR
    have hdiv_eq :
        (∑ i : Fin N, |(∑ j : Fin N, Phat i j) - p_ap_t i|) =
          (∑ i : Fin N, ((((2 ^ (P * (2 * t.val + 1)) *
            ((List.range N).map fun j => st.1.getD (i.val * N + j) 0).sum : ℕ) : ℤ) -
            ((vt.map normSqInt).getD i.val 0 : ℕ) : ℤ).natAbs : ℝ)) /
            (D : ℝ) ^ (2 * t.val + 2) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hp_ap_t i, hlist_sum_fin, ← Int.cast_natCast (Int.natAbs _),
        Int.natCast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        Nat.cast_mul, hDp_eq (2 * t.val + 1)]
      have hsumP : (∑ j : Fin N, Phat i j) =
          ((∑ j : Fin N, st.1.getD (i.val * N + j.val) 0 : ℕ) : ℝ) / (D : ℝ) := by
        dsimp only [Phat]; simp_rw [← Finset.sum_div, Nat.cast_sum]
      rw [hsumP]
      have hpow_pos : (0 : ℝ) < (D : ℝ) ^ (2 * t.val + 2) := pow_pos hDr _
      rw [← abs_of_pos hpow_pos, ← abs_div]
      apply congrArg abs
      have hexp1 : ((D : ℝ) ^ (t.val + 1)) ^ 2 = (D : ℝ) ^ (2 * t.val + 2) := by
        rw [← pow_mul]; exact congrArg ((D : ℝ) ^ ·) (by omega)
      have hexp2 : (D : ℝ) ^ (2 * t.val + 2) = (D : ℝ) ^ (2 * t.val + 1) * (D : ℝ) := by
        rw [← pow_succ]
      rw [hexp1, sub_div, hexp2, mul_div_mul_left _ _ (pow_pos hDr _).ne']
    rw [hdiv_eq]
    calc _ ≤ ((64 * N * N * (T + 1) * 2 ^ (P * (2 * t.val + 1)) : ℕ) : ℝ) /
            (D : ℝ) ^ (2 * t.val + 2) := div_le_div_of_nonneg_right hleR (by positivity)
      _ = 64 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := by
          simp only [Nat.cast_mul, Nat.cast_ofNat, hDp_eq (2 * t.val + 1)]
          rw [show (D : ℝ) ^ (2 * t.val + 2) = (D : ℝ) ^ (2 * t.val + 1) * (D : ℝ) by
            rw [← pow_succ]]
          field_simp [hDr.ne', (pow_pos hDr (2 * t.val + 1)).ne']
  have hcol_ap :
      (∑ j : Fin N, |(∑ i : Fin N, Phat i j) - p_ap_t1 j|) ≤
        64 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := by
    have hleR : (((List.range N).map fun j =>
          let Cj := ((List.range N).map fun i => st.1.getD (i * N + j) 0).sum
          (((2 ^ (P * (2 * t.val + 3)) * Cj : ℕ) : ℤ) -
            ((vt1.map normSqInt).getD j 0 : ℕ) : ℤ).natAbs).sum : ℝ) ≤
        ((64 * N * N * (T + 1) * 2 ^ (P * (2 * t.val + 3)) : ℕ) : ℝ) := by
      exact_mod_cast hcolOk
    rw [hlist_sum_fin, Nat.cast_sum] at hleR
    have hdiv_eq :
        (∑ j : Fin N, |(∑ i : Fin N, Phat i j) - p_ap_t1 j|) =
          (∑ j : Fin N, ((((2 ^ (P * (2 * t.val + 3)) *
            ((List.range N).map fun i => st.1.getD (i * N + j.val) 0).sum : ℕ) : ℤ) -
            ((vt1.map normSqInt).getD j.val 0 : ℕ) : ℤ).natAbs : ℝ)) /
            (D : ℝ) ^ (2 * t.val + 4) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hp_ap_t1 j, hlist_sum_fin, ← Int.cast_natCast (Int.natAbs _),
        Int.natCast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        Nat.cast_mul, hDp_eq (2 * t.val + 3)]
      have hsumP : (∑ i : Fin N, Phat i j) =
          ((∑ i : Fin N, st.1.getD (i.val * N + j.val) 0 : ℕ) : ℝ) / (D : ℝ) := by
        dsimp only [Phat]; simp_rw [← Finset.sum_div, Nat.cast_sum]
      rw [hsumP]
      have hpow_pos : (0 : ℝ) < (D : ℝ) ^ (2 * t.val + 4) := pow_pos hDr _
      rw [← abs_of_pos hpow_pos, ← abs_div]
      apply congrArg abs
      have hexp1 : ((D : ℝ) ^ (t.val + 1 + 1)) ^ 2 = (D : ℝ) ^ (2 * t.val + 4) := by
        rw [← pow_mul]; exact congrArg ((D : ℝ) ^ ·) (by omega)
      have hexp2 : (D : ℝ) ^ (2 * t.val + 4) = (D : ℝ) ^ (2 * t.val + 3) * (D : ℝ) := by
        rw [← pow_succ]
      rw [hexp1, sub_div, hexp2, mul_div_mul_left _ _ (pow_pos hDr _).ne']
    rw [hdiv_eq]
    calc _ ≤ ((64 * N * N * (T + 1) * 2 ^ (P * (2 * t.val + 3)) : ℕ) : ℝ) /
            (D : ℝ) ^ (2 * t.val + 4) := div_le_div_of_nonneg_right hleR (by positivity)
      _ = 64 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := by
          simp only [Nat.cast_mul, Nat.cast_ofNat, hDp_eq (2 * t.val + 3)]
          rw [show (D : ℝ) ^ (2 * t.val + 4) = (D : ℝ) ^ (2 * t.val + 3) * (D : ℝ) by
            rw [← pow_succ]]
          field_simp [hDr.ne', (pow_pos hDr (2 * t.val + 3)).ne']
  have hgap_ap :
      (∑ i : Fin N, ∑ j : Fin N, Phat i j ^ 2) +
        (∑ i : Fin N, α i * p_ap_t i) + (∑ j : Fin N, β j * p_ap_t1 j) ≤
        256 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := by
    have hgapR : (((2 ^ (P * (2 * t.val + 3)) * ((List.range N).map fun i =>
          ((List.range N).map fun j =>
            st.1.getD (i * N + j) 0 * st.1.getD (i * N + j) 0).sum).sum : ℕ) : ℝ) +
        ((D * D : ℕ) : ℝ) * (((List.range N).map fun i =>
          α_int.getD i 0 * ((vt.map normSqInt).getD i 0 : ℕ)).sum : ℝ) +
        (((List.range N).map fun j =>
          β_int.getD j 0 * ((vt1.map normSqInt).getD j 0 : ℕ)).sum : ℝ)) ≤
        ((256 * N * N * (T + 1) * 2 ^ (P * (2 * t.val + 4)) : ℕ) : ℝ) := by
      have hgapR' := Int.cast_le (R := ℝ).mpr hgapOk
      rw [← hD_eq] at hgapR'
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hgapR'
    have hdiv_lhs :
        (∑ i : Fin N, ∑ j : Fin N, Phat i j ^ 2) +
          (∑ i : Fin N, α i * p_ap_t i) + (∑ j : Fin N, β j * p_ap_t1 j) =
        (((2 ^ (P * (2 * t.val + 3)) * ((List.range N).map fun i =>
            ((List.range N).map fun j =>
              st.1.getD (i * N + j) 0 * st.1.getD (i * N + j) 0).sum).sum : ℕ) : ℝ) +
          ((D * D : ℕ) : ℝ) * (((List.range N).map fun i =>
            α_int.getD i 0 * ((vt.map normSqInt).getD i 0 : ℕ)).sum : ℝ) +
          (((List.range N).map fun j =>
            β_int.getD j 0 * ((vt1.map normSqInt).getD j 0 : ℕ)).sum : ℝ)) /
          (D : ℝ) ^ (2 * t.val + 5) := by
      rw [add_div, add_div]
      have h1 : (∑ i : Fin N, ∑ j : Fin N, Phat i j ^ 2) =
          ((2 ^ (P * (2 * t.val + 3)) * ((List.range N).map fun i =>
            ((List.range N).map fun j =>
              st.1.getD (i * N + j) 0 * st.1.getD (i * N + j) 0).sum).sum : ℕ) : ℝ) /
            (D : ℝ) ^ (2 * t.val + 5) := by
        rw [hlist_sum_fin]; simp_rw [hlist_sum_fin]
        simp only [Nat.cast_mul, Nat.cast_sum, hDp_eq (2 * t.val + 3)]
        rw [show (D : ℝ) ^ (2 * t.val + 5) = (D : ℝ) ^ (2 * t.val + 3) * (D : ℝ) ^ 2 by
          rw [← pow_add]]
        rw [mul_div_mul_left _ _ (pow_pos hDr _).ne']
        simp only [Phat, sq, div_mul_div_comm, ← Finset.sum_div]
      have h2 : (∑ i : Fin N, α i * p_ap_t i) =
          ((D * D : ℕ) : ℝ) * (((List.range N).map fun i =>
            α_int.getD i 0 * ((vt.map normSqInt).getD i 0 : ℕ)).sum : ℝ) /
            (D : ℝ) ^ (2 * t.val + 5) := by
        rw [hlist_sum_finZ]
        simp only [Nat.cast_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
        rw [show (D : ℝ) ^ (2 * t.val + 5) = (D : ℝ) ^ 2 * (D : ℝ) ^ (2 * t.val + 3) by
          rw [← pow_add]; exact congrArg ((D : ℝ) ^ ·) (by omega)]
        rw [show (D : ℝ) * (D : ℝ) = (D : ℝ) ^ 2 by ring,
          mul_div_mul_left _ _ (pow_pos hDr 2).ne', Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hp_ap_t i]; dsimp only [α]
        have hexp : (D : ℝ) * ((D : ℝ) ^ (t.val + 1)) ^ 2 = (D : ℝ) ^ (2 * t.val + 3) := by
          rw [← pow_mul, ← pow_succ']; exact congrArg ((D : ℝ) ^ ·) (by omega)
        rw [div_mul_div_comm, hexp]
      have h3 : (∑ j : Fin N, β j * p_ap_t1 j) =
          (((List.range N).map fun j =>
            β_int.getD j 0 * ((vt1.map normSqInt).getD j 0 : ℕ)).sum : ℝ) /
            (D : ℝ) ^ (2 * t.val + 5) := by
        rw [hlist_sum_finZ]
        simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hp_ap_t1 j]; dsimp only [β]
        have hexp : (D : ℝ) * ((D : ℝ) ^ (t.val + 1 + 1)) ^ 2 = (D : ℝ) ^ (2 * t.val + 5) := by
          rw [← pow_mul, ← pow_succ']; exact congrArg ((D : ℝ) ^ ·) (by omega)
        rw [div_mul_div_comm, hexp]
      rw [h1, h2, h3]
    rw [hdiv_lhs]
    calc _ ≤ ((256 * N * N * (T + 1) * 2 ^ (P * (2 * t.val + 4)) : ℕ) : ℝ) /
            (D : ℝ) ^ (2 * t.val + 5) := div_le_div_of_nonneg_right hgapR (by positivity)
      _ = 256 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := by
          simp only [Nat.cast_mul, Nat.cast_ofNat, hDp_eq (2 * t.val + 4)]
          rw [show (D : ℝ) ^ (2 * t.val + 5) = (D : ℝ) ^ (2 * t.val + 4) * (D : ℝ) by
            rw [← pow_succ]]
          field_simp [hDr.ne', (pow_pos hDr (2 * t.val + 4)).ne']
  let q_t : Fin N → ℝ := fun j => ‖(g.eval m ψt).ofLp ((BitString.equivFin m).symm j)‖ ^ 2
  have hp_err_t' : (∑ i : Fin N, |p_ap_t i - p_t i|) ≤
      30 * (N : ℝ) * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := hp_err_t
  have hq_err_t' : (∑ j : Fin N, |p_ap_t1 j - q_t j|) ≤
      30 * (N : ℝ) * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := hq_err_t
  have hpos_rhs : 0 ≤ (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := by positivity
  have hq_diag (j : Fin N) :
      ((((g.unitary m : Matrix (Fin N) (Fin N) ℂ) * pureDensity ψt *
        (g.unitary m : Matrix (Fin N) (Fin N) ℂ)ᴴ) j j).re) = q_t j := by
    rw [pureDensity_conj_eq, pureDensity_diag_re]
  have hmarg_true :
      (∑ i : Fin N, |(∑ j : Fin N, Pvec.ofLp (i, j)) - (pureDensity ψt i i).re|) +
        (∑ j : Fin N, |(∑ i : Fin N, Pvec.ofLp (i, j)) -
          (((g.unitary m : Matrix (Fin N) (Fin N) ℂ) * pureDensity ψt *
            (g.unitary m : Matrix (Fin N) (Fin N) ℂ)ᴴ) j j).re|) ≤
        200 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := by
    simp_rw [pureDensity_diag_re, hq_diag]
    have hrow_tr : (∑ i : Fin N, |(∑ j : Fin N, Phat i j) - p_t i|) ≤
        (∑ i : Fin N, |(∑ j : Fin N, Phat i j) - p_ap_t i|) +
          ∑ i : Fin N, |p_ap_t i - p_t i| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => abs_sub_le _ _ _
    have hcol_tr : (∑ j : Fin N, |(∑ i : Fin N, Phat i j) - q_t j|) ≤
        (∑ j : Fin N, |(∑ i : Fin N, Phat i j) - p_ap_t1 j|) +
          ∑ j : Fin N, |p_ap_t1 j - q_t j| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => abs_sub_le _ _ _
    have hN12 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN_ge1]
    have h30 : 30 * (N : ℝ) * ((T + 1 : ℕ) : ℝ) / (D : ℝ) ≤
        30 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := by gcongr
    have h188 : 64 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) +
        64 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) +
        30 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) +
        30 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) ≤
        200 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := by
      have hsub : 200 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) -
          (64 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) +
           64 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) +
           30 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) +
           30 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ)) =
          12 * ((N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ)) := by ring
      linarith only [hsub, hpos_rhs]
    change (∑ i : Fin N, |(∑ j : Fin N, Phat i j) - p_t i|) +
        (∑ j : Fin N, |(∑ i : Fin N, Phat i j) - q_t j|) ≤ _
    linarith only [hrow_tr, hcol_tr, hrow_ap, hcol_ap, hp_err_t', hq_err_t', h30, h188]
  have hgap_true :
      (∑ i : Fin N, ∑ j : Fin N, Pvec.ofLp (i, j) ^ 2) +
        (∑ i : Fin N, α i * (pureDensity ψt i i).re) +
        (∑ j : Fin N, β j *
          (((g.unitary m : Matrix (Fin N) (Fin N) ℂ) * pureDensity ψt *
            (g.unitary m : Matrix (Fin N) (Fin N) ℂ)ᴴ) j j).re) ≤
        500 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := by
    simp_rw [pureDensity_diag_re, hq_diag]
    have hα_shift :
        (∑ i : Fin N, α i * p_t i) - (∑ i : Fin N, α i * p_ap_t i) ≤
          3 * (N : ℝ) * (30 * (N : ℝ) * ((T + 1 : ℕ) : ℝ) / (D : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ i : Fin N, (α i * p_t i - α i * p_ap_t i)
          ≤ ∑ i : Fin N, 3 * (N : ℝ) * |p_ap_t i - p_t i| := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : α i * p_t i - α i * p_ap_t i ≤ |α i * (p_t i - p_ap_t i)| := by
              rw [mul_sub]; exact le_abs_self _
            rw [abs_mul, abs_sub_comm] at h1
            exact h1.trans (mul_le_mul_of_nonneg_right (hα_bd i) (abs_nonneg _))
        _ = 3 * (N : ℝ) * ∑ i : Fin N, |p_ap_t i - p_t i| := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hp_err_t' (by positivity)
    have hβ_shift :
        (∑ j : Fin N, β j * q_t j) - (∑ j : Fin N, β j * p_ap_t1 j) ≤
          3 * (N : ℝ) * (30 * (N : ℝ) * ((T + 1 : ℕ) : ℝ) / (D : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ j : Fin N, (β j * q_t j - β j * p_ap_t1 j)
          ≤ ∑ j : Fin N, 3 * (N : ℝ) * |p_ap_t1 j - q_t j| := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h1 : β j * q_t j - β j * p_ap_t1 j ≤ |β j * (q_t j - p_ap_t1 j)| := by
              rw [mul_sub]; exact le_abs_self _
            rw [abs_mul, abs_sub_comm] at h1
            exact h1.trans (mul_le_mul_of_nonneg_right (hβ_bd j) (abs_nonneg _))
        _ = 3 * (N : ℝ) * ∑ j : Fin N, |p_ap_t1 j - q_t j| := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hq_err_t' (by positivity)
    have hrew : 3 * (N : ℝ) * (30 * (N : ℝ) * ((T + 1 : ℕ) : ℝ) / (D : ℝ)) =
        90 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := by ring
    have hsum500 : 256 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) +
        90 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) +
        90 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) ≤
        500 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := by
      have hsub : 500 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) -
          (256 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) +
           90 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) +
           90 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ)) =
          64 * ((N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ)) := by ring
      linarith only [hsub, hpos_rhs]
    change (∑ i : Fin N, ∑ j : Fin N, Phat i j ^ 2) +
        (∑ i : Fin N, α i * p_t i) + (∑ j : Fin N, β j * q_t j) ≤ _
    linarith only [hgap_ap, hα_shift, hβ_shift, hrew, hsum500]
  have hkkt := flowJoint_norm_sq_sub_le_of_dqp_kkt hρ hg_wf Pvec
    (fun i j => by change 0 ≤ Phat i j; positivity)
    (fun i j => (hcell i j).1) (fun i j hoff => (hcell i j).2.1 hoff)
    (by positivity : (0 : ℝ) ≤ 3 / (D : ℝ)) hmarg_true α β
    (fun i j hon => (hcell i j).2.2 hon) hgap_true
  have hl2_sq : ‖Pvec - flowJoint (pureDensity ψt) (g.unitary m)‖ ^ 2 ≤
      1600 * (N : ℝ) ^ 3 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := by
    have hkkt' : ‖Pvec - flowJoint (pureDensity ψt) (g.unitary m)‖ ^ 2 ≤
        (4 * (N : ℝ) + 1) * (200 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ)) +
          500 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) + 3 / (D : ℝ) := hkkt
    have h4N : (4 * (N : ℝ) + 1 : ℝ) ≤ 5 * (N : ℝ) := by linarith only [hN_ge1]
    have hterm1 : (4 * (N : ℝ) + 1 : ℝ) * (200 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ)) ≤
        1000 * (N : ℝ) ^ 3 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := by
      calc _ ≤ (5 * (N : ℝ)) * (200 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ)) :=
            mul_le_mul_of_nonneg_right h4N (by positivity)
        _ = 1000 * (N : ℝ) ^ 3 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := by ring
    have hterm2 : 500 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) ≤
        500 * (N : ℝ) ^ 3 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := by gcongr; nlinarith only [hN_ge1]
    have hterm3 : 3 / (D : ℝ) ≤ 100 * (N : ℝ) ^ 3 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := by
      gcongr; nlinarith only [hN_ge1, hT1_ge1, show (1 : ℝ) ≤
        (N : ℝ) ^ 3 by exact one_le_pow₀ hN_ge1]
    have hsum1600 : 1000 * (N : ℝ) ^ 3 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) +
        500 * (N : ℝ) ^ 3 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) +
        100 * (N : ℝ) ^ 3 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) =
        1600 * (N : ℝ) ^ 3 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := by ring
    linarith only [hkkt', hterm1, hterm2, hterm3, hsum1600]
  have hP_l1 : (∑ i : Fin N, ∑ j : Fin N, |p_t i * S_t i j - Phat i j|) ≤
      1 / (300 * ((T + 1 : ℕ) : ℝ)) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hP_eq (i j : Fin N) :
        p_t i * S_t i j = (flowJoint (pureDensity ψt) (g.unitary m)).ofLp (i, j) := by
      dsimp only [p_t, S_t]; rw [mul_comm, ← pureDensity_diag_re]
      exact T_flow_jointProb_eq hρ (g.unitary m) i j
    simp_rw [hP_eq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N))
      (fun _ => (1 : ℝ))
      (fun e => |(flowJoint (pureDensity ψt) (g.unitary m)).ofLp e - Phat e.1 e.2|)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      one_pow, mul_one] at hcs
    have hl1_eq : (∑ i : Fin N, ∑ j : Fin N,
          |(flowJoint (pureDensity ψt) (g.unitary m)).ofLp (i, j) - Phat i j|) =
        ∑ e : Fin N × Fin N, 1 *
          |(flowJoint (pureDensity ψt) (g.unitary m)).ofLp e - Phat e.1 e.2| := by
      simp_rw [one_mul]
      exact (Fintype.sum_prod_type (f := fun e : Fin N × Fin N =>
        |(flowJoint (pureDensity ψt) (g.unitary m)).ofLp e - Phat e.1 e.2|)).symm
    have hsq_eq : (∑ e : Fin N × Fin N,
          |(flowJoint (pureDensity ψt) (g.unitary m)).ofLp e - Phat e.1 e.2| ^ 2) =
        ‖Pvec - flowJoint (pureDensity ψt) (g.unitary m)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_comm]
    rw [← hl1_eq, hsq_eq] at hcs
    calc _ ≤ ((N * N : ℕ) : ℝ) * (1600 * (N : ℝ) ^ 3 * ((T + 1 : ℕ) : ℝ) / (D : ℝ)) :=
          hcs.trans (mul_le_mul_of_nonneg_left hl2_sq (by positivity))
      _ = 1600 * (N : ℝ) ^ 5 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := by
          simp only [Nat.cast_mul]; ring
      _ ≤ (1 / (300 * ((T + 1 : ℕ) : ℝ))) ^ 2 := by rw [hDcast, hNcast]; exact hbud3
  have hrn := row_normalized_l1_sub_le p_t (fun _ => sq_nonneg _)
    S_t hS_t_nn hS_t_row Phat (fun _ _ => by positivity)
  exact hrn.trans (mul_le_mul_of_nonneg_left hP_l1 (by norm_num))

theorem dqmaPaddedCheck_diff_lt (V : DQPVerifier) (x : List Bool)
    {rNat : ℕ} {φVec : List (ℤ × ℤ)} {steps : List DQMAStepWitness}
    (hr : checkInvSqrt2Cert (2 ^ (6 * V.width x.length + 4 * (V.gates x).length + 40)) rNat = true)
    (hsteps_len : steps.length = (V.gates x).length)
    (hsteps_ok :
      let m := V.width x.length
      let gs := V.gates x
      let T := gs.length
      let P := 6 * m + 4 * T + 40
      let N := 2 ^ m
      let D := 2 ^ P
      let v0 := initStateVec N (2 ^ V.witnessLength x.length) φVec
      let traj := simDQPTrajectory N (D : ℤ) (rNat : ℤ) gs v0
      (List.range T).all (fun t =>
        dqmaStepCheck N T P t (gs.getD t (.not 0)) (traj.getD t []) (traj.getD (t + 1) [])
          (steps.getD t ([], [], []))) = true)
    (φ : Qubits (V.witnessLength x.length)) (hφ : ‖φ‖ = 1)
    (hφ_close : ‖φ - intVecToQubits (V.witnessLength x.length)
      ((2 : ℝ) ^ (6 * V.width x.length + 4 * (V.gates x).length + 40)) φVec‖ ≤
      8 * (2 : ℝ) ^ V.width x.length /
        (2 : ℝ) ^ (6 * V.width x.length + 4 * (V.gates x).length + 40)) :
    let w := V.witnessLength x.length
    let m := V.width x.length
    let gs := V.gates x
    let T := gs.length
    let P := 6 * m + 4 * T + 40
    let P_div := m * (T + 1) + 10
    let N := 2 ^ m
    let v0 := initStateVec N (2 ^ w) φVec
    let p0Nums := v0.map normSqInt
    let stepPNums := steps.map Prod.fst
    let stepRowSums := stepPNums.map (flatRowSums N)
    let totalScaled := ((List.range (N ^ (T + 1))).map fun idx =>
      dqmaHistoryTerm V.accept x m N T P P_div p0Nums stepPNums stepRowSums idx).sum
    |V.acceptProb T_flow x φ - (totalScaled : ℝ) / (2 ^ P_div : ℝ)| < 1 / 12 := by
  dsimp only at hsteps_ok ⊢
  let w := V.witnessLength x.length
  let m := V.width x.length
  let gs := V.gates x
  let T := gs.length
  let P := 6 * m + 4 * T + 40
  let P_div := m * (T + 1) + 10
  let N := 2 ^ m
  obtain ⟨D, hD_eq⟩ : ∃ D, D = 2 ^ P := ⟨_, rfl⟩
  let v0 := initStateVec N (2 ^ w) φVec
  let traj := simDQPTrajectory N (D : ℤ) (rNat : ℤ) gs v0
  let p0Nums := v0.map normSqInt
  let stepPNums := steps.map Prod.fst
  let stepRowSums := stepPNums.map (flatRowSums N)
  let totalScaled := ((List.range (N ^ (T + 1))).map fun idx =>
    dqmaHistoryTerm V.accept x m N T P P_div p0Nums stepPNums stepRowSums idx).sum
  have hD_pos : 0 < D := by rw [hD_eq]; exact Nat.pow_pos (by norm_num)
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hDcast : (D : ℝ) = (2 : ℝ) ^ P := by rw [hD_eq, Nat.cast_pow, Nat.cast_ofNat]
  have hNcast : (N : ℝ) = (2 : ℝ) ^ m := by simp only [N, Nat.cast_pow, Nat.cast_ofNat]
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by rw [hNcast]; exact one_le_pow₀ (by norm_num)
  have hT1_ge1 : (1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos T
  have ⟨hbud1, hbud2, hbud3, hbud4⟩ := dqma_error_budget m T
  have ⟨_, hr0, hr1, hr_err⟩ := checkInvSqrt2Cert_sound hr
  change 0 ≤ (rNat : ℝ) / ((2 ^ P : ℕ) : ℝ) at hr0
  change (rNat : ℝ) / ((2 ^ P : ℕ) : ℝ) ≤ (Real.sqrt 2)⁻¹ at hr1
  change (Real.sqrt 2)⁻¹ - (rNat : ℝ) / ((2 ^ P : ℕ) : ℝ) ≤ 1 / ((2 ^ P : ℕ) : ℝ) at hr_err
  rw [← hD_eq] at hr0 hr1 hr_err
  have hgs_wf : ∀ g ∈ gs, g.WellFormed m := V.wellFormed x
  let ψ0 := witnessInitState (anc := V.ancillaLength x.length) φ
  let φ_approx := intVecToQubits w (D : ℝ) φVec
  let ψ0' := witnessInitState (anc := V.ancillaLength x.length) φ_approx
  have hψ0_norm : ‖ψ0‖ = 1 := by rw [norm_witnessInitState, hφ]
  have hv0_eq : intVecToQubits m (D : ℝ) v0 = ψ0' := intVecToQubits_initStateVec hDr φVec
  have hψ0_diff : ‖ψ0' - ψ0‖ ≤ 8 * (N : ℝ) / (D : ℝ) := by
    rw [norm_sub_rev]
    have hlin : ψ0 - ψ0' = witnessInitState (anc := V.ancillaLength x.length) (φ - φ_approx) := by
      dsimp only [ψ0, ψ0']; rw [witnessInitState_eq, witnessInitState_eq, witnessInitState_eq,
        map_sub]
    rw [hlin, norm_witnessInitState]
    dsimp only [φ_approx]; rw [hDcast, hNcast]; exact hφ_close
  have ⟨htraj_len, htraj_spec⟩ := simDQPTrajectory_spec hD_pos (rNat : ℤ) gs hgs_wf v0
  let p_true : Fin (T + 1) → Fin N → ℝ := fun t i =>
    ‖(stateAt m gs ψ0 t.val).ofLp ((BitString.equivFin m).symm i)‖ ^ 2
  let p_approx : Fin (T + 1) → Fin N → ℝ := fun t i =>
    ‖(stateAtApprox m ((rNat : ℝ) / D) gs ψ0' t.val).ofLp ((BitString.equivFin m).symm i)‖ ^ 2
  have hp_approx_eq (t : Fin (T + 1)) (i : Fin N) :
      p_approx t i = (((traj.getD t.val []).map normSqInt).getD i.val 0 : ℝ) /
        ((D : ℝ) ^ (t.val + 1)) ^ 2 := by
    have htr := htraj_spec t.val (by omega)
    rw [hv0_eq, Int.cast_natCast] at htr
    dsimp only [p_approx]
    rw [← htr]
    have hS : (0 : ℝ) < (D : ℝ) ^ (t.val + 1) := pow_pos hDr _
    have hget : ((traj.getD t.val []).map normSqInt).getD i.val 0 =
        normSqInt ((traj.getD t.val []).getD i.val (0, 0)) := by
      by_cases hi : i.val < (traj.getD t.val []).length
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map,
          List.getD_eq_getElem _ _ hi]
      · rw [List.getD_eq_default _ _ (by rw [List.length_map]; exact Nat.le_of_not_lt hi),
          List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
        rfl
    rw [hget, intVecToQubits_apply]
    simp only [Equiv.apply_symm_apply]
    exact (normSqInt_eq_norm_sq _ hS).symm
  have hp_l1 (t : Fin (T + 1)) :
      (∑ i : Fin N, |p_approx t i - p_true t i|) ≤
        3 * (8 * (N : ℝ) + 2 * (t.val : ℝ)) / (D : ℝ) := by
    have hst := norm_stateAtApprox_sub_le hr0 hr1 gs hgs_wf ψ0 ψ0' t.val
    rw [hψ0_norm, mul_one] at hst
    have hdist : ‖stateAtApprox m ((rNat : ℝ) / D) gs ψ0' t.val - stateAt m gs ψ0 t.val‖ ≤
        (8 * (N : ℝ) + 2 * (t.val : ℝ)) / (D : ℝ) := by
      have hr2 : 2 * (t.val : ℝ) * ((Real.sqrt 2)⁻¹ - (rNat : ℝ) / D) ≤
          2 * (t.val : ℝ) * (1 / (D : ℝ)) :=
        mul_le_mul_of_nonneg_left hr_err (by positivity)
      calc _ ≤ 8 * (N : ℝ) / (D : ℝ) + 2 * (t.val : ℝ) * (1 / (D : ℝ)) := by linarith
        _ = (8 * (N : ℝ) + 2 * (t.val : ℝ)) / (D : ℝ) := by ring
    have hnorm_t : ‖stateAt m gs ψ0 t.val‖ = 1 := by rw [norm_stateAt, hψ0_norm]
    have hnorm_ap : ‖stateAtApprox m ((rNat : ℝ) / D) gs ψ0' t.val‖ ≤ 2 := by
      have h1 : ‖stateAtApprox m ((rNat : ℝ) / D) gs ψ0' t.val‖ -
          ‖stateAt m gs ψ0 t.val‖ ≤
          ‖stateAtApprox m ((rNat : ℝ) / D) gs ψ0' t.val - stateAt m gs ψ0 t.val‖ :=
        (abs_le.mp (abs_norm_sub_norm_le _ _)).2
      have h2 : (8 * (N : ℝ) + 2 * (t.val : ℝ)) / (D : ℝ) ≤ 1 := by
        have htT : (t.val : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : t.val ≤ T)
        calc (8 * (N : ℝ) + 2 * (t.val : ℝ)) / (D : ℝ)
            ≤ (8 * (N : ℝ) + 2 * (T : ℝ)) / (D : ℝ) := by gcongr
          _ ≤ 1 := by rw [hDcast, hNcast]; exact hbud2
      linarith
    calc ∑ i : Fin N, |p_approx t i - p_true t i|
        ≤ ‖stateAtApprox m ((rNat : ℝ) / D) gs ψ0' t.val - stateAt m gs ψ0 t.val‖ *
            (‖stateAtApprox m ((rNat : ℝ) / D) gs ψ0' t.val‖ + ‖stateAt m gs ψ0 t.val‖) :=
          l1_normSq_sub_le _ _
      _ ≤ ((8 * (N : ℝ) + 2 * (t.val : ℝ)) / (D : ℝ)) * (2 + 1) :=
          mul_le_mul hdist (by linarith) (by positivity) (by positivity)
      _ = 3 * (8 * (N : ℝ) + 2 * (t.val : ℝ)) / (D : ℝ) := by ring
  let S_true : Fin T → Matrix (Fin N) (Fin N) ℝ := fun t =>
    T_flow.S N (pureDensity (stateAt m gs ψ0 t.val)) ((gs[t.val]).unitary m)
  let Phat : Fin T → Matrix (Fin N) (Fin N) ℝ := fun t i j =>
    ((stepPNums.getD t.val []).getD (i.val * N + j.val) 0 : ℝ) / (D : ℝ)
  let Shat : Fin T → Matrix (Fin N) (Fin N) ℝ := fun t i j =>
    if ∑ j' : Fin N, Phat t i j' = 0 then 0 else Phat t i j / ∑ j' : Fin N, Phat t i j'
  have hS_true_nn (t : Fin T) (i j : Fin N) : 0 ≤ S_true t i j :=
    (T_flow.rowStochastic N _ _ (isDensityMatrix_pureDensity (by rw [norm_stateAt,
      hψ0_norm]))).1 i j
  have hS_true_row (t : Fin T) (i : Fin N) : ∑ j : Fin N, S_true t i j = 1 :=
    (T_flow.rowStochastic N _ _ (isDensityMatrix_pureDensity (by rw [norm_stateAt, hψ0_norm]))).2 i
  have hS_true_marg (t : Fin T) (j : Fin N) :
      ∑ i : Fin N, p_true ⟨t.val, by omega⟩ i * S_true t i j = p_true ⟨t.val + 1, by omega⟩ j := by
    have hρ : IsDensityMatrix (pureDensity (stateAt m gs ψ0 t.val)) :=
      isDensityMatrix_pureDensity (by rw [norm_stateAt, hψ0_norm])
    have hm := marginalization_T_flow N (pureDensity (stateAt m gs ψ0 t.val))
      ((gs[t.val]).unitary m) hρ j
    have hconj := pureDensity_conj_eq m (gs[t.val]) (stateAt m gs ψ0 t.val)
    have hnext : (gs[t.val]).eval m (stateAt m gs ψ0 t.val) = stateAt m gs ψ0 (t.val + 1) := by
      simp only [stateAt_succ, List.getElem?_eq_getElem t.isLt]
    rw [hconj, hnext, pureDensity_diag_re] at hm
    simp_rw [pureDensity_diag_re] at hm
    simpa only [S_true, p_true, mul_comm] using hm
  have hShat_nn (t : Fin T) (i j : Fin N) : 0 ≤ Shat t i j := by
    dsimp only [Shat]; split_ifs
    · exact le_rfl
    · exact div_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hShat_row (t : Fin T) (i : Fin N) : ∑ j : Fin N, Shat t i j ≤ 1 := by
    dsimp only [Shat]
    by_cases h0 : ∑ j' : Fin N, Phat t i j' = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, ← Finset.sum_div, div_self h0, le_rfl]
  have hstep_l1 (t : Fin T) :
      (∑ i : Fin N, ∑ j : Fin N,
        p_true ⟨t.val, by omega⟩ i * |S_true t i j - Shat t i j|) ≤
        2 * (1 / (300 * ((T + 1 : ℕ) : ℝ))) := by
    have hchk : dqmaStepCheck N T P t.val (gs.getD t.val (.not 0)) (traj.getD t.val [])
        (traj.getD (t.val + 1) []) (steps.getD t.val ([], [], [])) = true := by
      have hall := List.all_eq_true.mp hsteps_ok t.val (List.mem_range.mpr t.isLt)
      have hD_int : (D : ℤ) = (2 ^ (6 * V.width x.length + 4 * (V.gates x).length + 40) : ℤ) := by
        exact_mod_cast hD_eq
      rw [← hD_int] at hall
      exact hall
    have hg_eq : gs.getD t.val (.not 0) = gs[t.val] := List.getD_eq_getElem gs _ t.isLt
    have hg_wf : (gs[t.val]).WellFormed m := hgs_wf _ (List.getElem_mem t.isLt)
    have hPnum_eq : (steps.getD t.val ([], [], [])).1 = stepPNums.getD t.val [] := by
      have ht_st : t.val < steps.length := by rw [hsteps_len]; exact t.isLt
      rw [List.getD_eq_getElem steps _ ht_st,
        List.getD_eq_getElem stepPNums _ (by simp [stepPNums, ht_st])]
      simp [stepPNums]
    rw [hg_eq] at hchk
    have hp_err_t : (∑ i : Fin N, |p_approx ⟨t.val, by omega⟩ i - p_true ⟨t.val, by omega⟩ i|) ≤
        30 * (N : ℝ) * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := by
      have h1 := hp_l1 ⟨t.val, by omega⟩
      have ht_le : (t.val : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : t.val ≤ T + 1)
      have hnum : 3 * (8 * (N : ℝ) + 2 * (t.val : ℝ)) ≤ 30 * (N : ℝ) * ((T + 1 : ℕ) : ℝ) := by
        nlinarith only [hN_ge1, hT1_ge1, ht_le]
      exact h1.trans (div_le_div_of_nonneg_right hnum hDr.le)
    have hq_err_t :
        (∑ j : Fin N, |p_approx ⟨t.val + 1, by omega⟩ j - p_true ⟨t.val + 1, by omega⟩ j|) ≤
          30 * (N : ℝ) * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := by
      have h1 := hp_l1 ⟨t.val + 1, by omega⟩
      have ht_le : ((t.val + 1 : ℕ) : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : t.val + 1 ≤ T + 1)
      have hnum : 3 * (8 * (N : ℝ) + 2 * ((t.val + 1 : ℕ) : ℝ)) ≤
          30 * (N : ℝ) * ((T + 1 : ℕ) : ℝ) := by nlinarith only [hN_ge1, hT1_ge1, ht_le]
      exact h1.trans (div_le_div_of_nonneg_right hnum hDr.le)
    have hnext : (gs[t.val]).eval m (stateAt m gs ψ0 t.val) = stateAt m gs ψ0 (t.val + 1) := by
      simp only [stateAt_succ, List.getElem?_eq_getElem t.isLt]
    have hbd := dqma_step_l1_bound hD_eq t (gs[t.val]) hg_wf (stateAt m gs ψ0 t.val)
      (by rw [norm_stateAt, hψ0_norm]) (traj.getD t.val []) (traj.getD (t.val + 1) [])
      (steps.getD t.val ([], [], [])) hchk hbud3
      (p_approx ⟨t.val, by omega⟩) (p_approx ⟨t.val + 1, by omega⟩)
      (fun i => hp_approx_eq ⟨t.val, by omega⟩ i)
      (fun j => hp_approx_eq ⟨t.val + 1, by omega⟩ j)
      hp_err_t (by simpa only [p_true, hnext] using hq_err_t)
    simpa only [Phat, Shat, S_true, p_true, ← hPnum_eq] using hbd
  have hmarkov := markov_history_l1_sub_le T p_true (fun _ _ => sq_nonneg _)
    (fun i => (p0Nums.getD i.val 0 : ℝ) / (D : ℝ) ^ 2)
    S_true hS_true_nn hS_true_marg Shat hShat_nn hShat_row
  have hp0_eq (i : Fin N) : (p0Nums.getD i.val 0 : ℝ) / (D : ℝ) ^ 2 = p_approx 0 i := by
    have h := hp_approx_eq 0 i
    have htr0 : traj.getD 0 [] = v0 := by
      have htr := htraj_spec 0 (Nat.zero_le _)
      have : traj.getD 0 [] = [v0].getD 0 [] := by
        have := (simDQPTrajectory_spec hD_pos (rNat : ℤ) gs hgs_wf v0).1
        dsimp only [traj]; rw [simDQPTrajectory_eq]
        have haux : ∀ (l : List DQPGate) (a : List (List (ℤ × ℤ))), 0 < a.length →
            (l.foldl (fun acc g => acc ++ [simDQPGateStep N (D : ℤ) (rNat : ℤ)
              (acc.getD (acc.length - 1) v0) g]) a).getD 0 [] = a.getD 0 [] := by
          intro l; induction l with
          | nil => intro _ _; rfl
          | cons g ls ih =>
            intro a ha; rw [List.foldl_cons, ih _ (by simp)]
            rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_left ha,
              List.getD_eq_getElem _ _ ha]
        exact haux gs [v0] (by simp)
      rw [this]; rfl
    simp only [Fin.val_zero, Nat.zero_add, pow_one, htr0] at h
    simpa [p0Nums] using h.symm
  let approxProb : ℝ := ∑ h : Fin (T + 1) → Fin N,
    if V.accept (x, DQPVerifier.decodeHistory m (T + 1) h) then
      ((p0Nums.getD (h 0).val 0 : ℝ) / (D : ℝ) ^ 2) *
        ∏ t : Fin T, Shat t (h ⟨t.val, by omega⟩) (h ⟨t.val + 1, by omega⟩)
    else 0
  have hdiff1 : |V.acceptProb T_flow x φ - approxProb| ≤
      24 * (N : ℝ) / (D : ℝ) + 2 * (T : ℝ) * (1 / (300 * ((T + 1 : ℕ) : ℝ))) := by
    have hacc_eq : V.acceptProb T_flow x φ = ∑ h : Fin (T + 1) → Fin N,
        if V.accept (x, DQPVerifier.decodeHistory m (T + 1) h) then
          p_true 0 (h 0) * ∏ t : Fin T, S_true t (h ⟨t.val, by omega⟩) (h ⟨t.val + 1, by omega⟩)
        else 0 := rfl
    rw [hacc_eq, ← Finset.sum_sub_distrib]
    have hle_l1 : |∑ h : Fin (T + 1) → Fin N,
          ((if V.accept (x, DQPVerifier.decodeHistory m (T + 1) h) then
              p_true 0 (h 0) * ∏ t : Fin T, S_true t (h ⟨t.val, by omega⟩) (h ⟨t.val + 1, by omega⟩)
            else 0) -
           (if V.accept (x, DQPVerifier.decodeHistory m (T + 1) h) then
              ((p0Nums.getD (h 0).val 0 : ℝ) / (D : ℝ) ^ 2) *
                ∏ t : Fin T, Shat t (h ⟨t.val, by omega⟩) (h ⟨t.val + 1, by omega⟩)
            else 0))| ≤
        ∑ h : Fin (T + 1) → Fin N,
          |p_true 0 (h 0) * (∏ t : Fin T, S_true t (h ⟨t.val, by omega⟩) (h ⟨t.val +
            1, by omega⟩)) -
            ((p0Nums.getD (h 0).val 0 : ℝ) / (D : ℝ) ^ 2) *
              (∏ t : Fin T, Shat t (h ⟨t.val, by omega⟩) (h ⟨t.val + 1, by omega⟩))| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ => ?_)
      split_ifs
      · exact le_rfl
      · rw [sub_self, abs_zero]; exact abs_nonneg _
    have hδ0 : (∑ i : Fin N, |p_true 0 i - (p0Nums.getD i.val 0 : ℝ) / (D : ℝ) ^ 2|) ≤
        24 * (N : ℝ) / (D : ℝ) := by
      simp_rw [hp0_eq, abs_sub_comm (p_true 0 _)]
      have h0 := hp_l1 0
      have h0' : 3 * (8 * (N : ℝ) + 2 * ((0 : Fin (T + 1)).val : ℝ)) / (D : ℝ) =
          24 * (N : ℝ) / (D : ℝ) := by simp; ring
      exact h0.trans h0'.le
    have hsum_steps : (∑ t : Fin T, ∑ i : Fin N, ∑ j : Fin N,
          p_true ⟨t.val, by omega⟩ i * |S_true t i j - Shat t i j|) ≤
        2 * (T : ℝ) * (1 / (300 * ((T + 1 : ℕ) : ℝ))) := by
      calc _ ≤ ∑ _t : Fin T, 2 * (1 / (300 * ((T + 1 : ℕ) : ℝ))) :=
            Finset.sum_le_sum fun t _ => hstep_l1 t
        _ = 2 * (T : ℝ) * (1 / (300 * ((T + 1 : ℕ) : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact hle_l1.trans (hmarkov.trans (add_le_add hδ0 hsum_steps))
  have hfl := dqmaHistorySum_spec V.accept x m T P P_div p0Nums stepPNums
  dsimp only at hfl
  have hfl_err : |approxProb - (totalScaled : ℝ) / (2 ^ P_div : ℝ)| ≤ 1 / 1024 := by
    have happrox_eq : approxProb = ∑ h : Fin (T + 1) → Fin N,
        if V.accept (x, DQPVerifier.decodeHistory m (T + 1) h) then
          ((p0Nums.getD (h 0).val 0 : ℝ) / ((2 : ℝ) ^ P) ^ 2) *
            ∏ t : Fin T,
              (if ∑ j' : Fin N,
                  ((stepPNums.getD t.val []).getD ((h ⟨t.val, by omega⟩).val * N + j'.val) 0 : ℝ) /
                    (2 : ℝ) ^ P = 0 then 0
               else (((stepPNums.getD t.val []).getD
                  ((h ⟨t.val, by omega⟩).val * N + (h ⟨t.val + 1, by omega⟩).val) 0 : ℝ) /
                  (2 : ℝ) ^ P) /
                ∑ j' : Fin N,
                  ((stepPNums.getD t.val []).getD ((h ⟨t.val, by omega⟩).val * N + j'.val) 0 : ℝ) /
                    (2 : ℝ) ^ P)
        else 0 := by
      dsimp only [approxProb, Shat, Phat]; simp only [hDcast]
    rw [happrox_eq]
    have hdiv1024 : (((2 ^ m) ^ (T + 1) : ℕ) : ℝ) / (2 ^ P_div : ℝ) = 1 / 1024 := by
      dsimp only [P_div]
      push_cast; rw [← pow_mul, pow_add]
      have h10 : (2 : ℝ) ^ 10 = 1024 := by norm_num
      rw [h10]; field_simp
    rw [hdiv1024] at hfl
    exact abs_le.mpr ⟨by linarith only [hfl.1], by linarith only [hfl.2]⟩
  have htri : |V.acceptProb T_flow x φ - (totalScaled : ℝ) / (2 ^ P_div : ℝ)| ≤
      |V.acceptProb T_flow x φ - approxProb| +
        |approxProb - (totalScaled : ℝ) / (2 ^ P_div : ℝ)| := abs_sub_le _ _ _
  rw [hDcast, hNcast] at hdiff1
  linarith only [htri, hdiff1, hfl_err, hbud4]


end Papers.arxiv_2403_02543
