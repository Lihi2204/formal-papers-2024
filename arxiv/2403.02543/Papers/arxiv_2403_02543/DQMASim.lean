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

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import Papers.arxiv_2403_02543.Defs

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Padding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.DQMASimCore
import Papers.arxiv_2403_02543.DQMASimMarkov
import Papers.arxiv_2403_02543.DQMASimPoly
import Papers.arxiv_2403_02543.DQMASimProof
import Papers.arxiv_2403_02543.FlowTheoryCore
import Papers.arxiv_2403_02543.FlowTheoryRobust
import Papers.arxiv_2403_02543.PDQMASimCore
import Papers.arxiv_2403_02543.PDQMASimPoly

/-!
# Proof of `DQMA ⊆ NEXP`

Instantiates any `DQPVerifier` on Aaronson's Flow hidden-variable theory `T_flow`
(`isValidHiddenVariableTheory_T_flow`), combines the contractive integer trajectory simulator
(`DQMASimCore`), the `γ`-free KKT completeness/soundness and zero-threshold Markov `L¹`
telescoping bounds (`DQMASimMarkov`), the polynomial-time verifier (`DQMASimPoly`), and the
analytical `< 1 / 12` accuracy theorem (`DQMASimProof`) with exponential padding
(`Cslib.Complexity.preimage_pad_mem_NEXP`) to prove `DQMA_std ⊆ NEXP encBits`.

## Main results

* `Papers.arxiv_2403_02543.DQMA_subset_NEXP`: `DQMA_std ⊆ NEXP encBits`.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.Quantum Cslib.Complexity Cslib.BitString
open Turing.MultiTapeTM ComputableInPolyTime
open Matrix Finset Real
open scoped BigOperators

/-! ### Part 3: Witness Size Bound and `DQMA ⊆ NEXP` -/

private theorem natAbs_decodeSigned (p : Bool × ℕ) : (decodeSigned p).natAbs = p.2 := by
  rcases p with ⟨b, n⟩
  cases b <;> simp [decodeSigned_eq]

private theorem size_le_of_le_two_mul_pow {a P : ℕ} (h : a ≤ 2 * 2 ^ P) : a.size ≤ P + 2 := by
  have h1 : 2 * 2 ^ P ≤ 2 ^ (P + 1) := by rw [pow_succ']
  exact (Nat.size_le_size (h.trans h1)).trans (by rw [Nat.size_pow])

private theorem size_le_of_le_three_mul_pow {n m P : ℕ} (hmP : m ≤ P) (hn : n ≤ 3 * 2 ^ m * 2 ^ P) :
    n.size ≤ 2 * P + 4 := by
  have h1 : 3 * 2 ^ m * 2 ^ P ≤ 2 ^ (2 * P + 2) := by
    have h3 : 3 ≤ 2 ^ 2 := by norm_num
    calc 3 * 2 ^ m * 2 ^ P ≤ 2 ^ 2 * 2 ^ P * 2 ^ P := by gcongr
      _ = 2 ^ (2 * P + 2) := by rw [← pow_add, ← pow_add]; congr 1; omega
  exact (Nat.size_le_size (hn.trans h1)).trans (by rw [Nat.size_pow]; omega)

private theorem dqmaWitness_enc_poly_le (uLen P cP dP : ℕ) (hP : P ≤ cP * (uLen + 1) ^ dP) :
    2 * (P + 1) + 1 + (2 * (uLen * (12 * P + 49)) + 1 +
      P * (2 * (uLen * (16 * P + 80) + 10) + 1)) ≤
    (400 * (cP + 1) ^ 2 + 1000) * (uLen + 1) ^ (2 * dP + 4) := by
  have hu1 : uLen ≤ uLen + 1 := Nat.le_succ _
  have hP1 : P ≤ (cP + 1) * (uLen + 1) ^ dP :=
    hP.trans (Nat.mul_le_mul_right _ (Nat.le_succ cP))
  have hU : uLen ≤ (uLen + 1) ^ (2 * dP + 4) :=
    hu1.trans (Nat.le_self_pow (by omega : 2 * dP + 4 ≠ 0) (uLen + 1))
  have hP_pow : P ≤ (cP + 1) * (uLen + 1) ^ (2 * dP + 4) :=
    hP1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hPu : P * uLen ≤ (cP + 1) * (uLen + 1) ^ (2 * dP + 4) := by
    calc P * uLen ≤ ((cP + 1) * (uLen + 1) ^ dP) * (uLen + 1) :=
          Nat.mul_le_mul hP1 hu1
      _ = (cP + 1) * (uLen + 1) ^ (dP + 1) := by rw [pow_succ]; ring
      _ ≤ (cP + 1) * (uLen + 1) ^ (2 * dP + 4) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hP2u : P * P * uLen ≤ (cP + 1) ^ 2 * (uLen + 1) ^ (2 * dP + 4) := by
    calc P * P * uLen
        ≤ ((cP + 1) * (uLen + 1) ^ dP) * ((cP + 1) * (uLen + 1) ^ dP) *
            (uLen + 1) := Nat.mul_le_mul (Nat.mul_le_mul hP1 hP1) hu1
      _ = (cP + 1) ^ 2 * (uLen + 1) ^ (2 * dP + 1) := by
          rw [pow_succ, show 2 * dP = dP + dP by omega, pow_add]; ring
      _ ≤ (cP + 1) ^ 2 * (uLen + 1) ^ (2 * dP + 4) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have h_exp : 2 * (P + 1) + 1 + (2 * (uLen * (12 * P + 49)) + 1 +
        P * (2 * (uLen * (16 * P + 80) + 10) + 1)) =
      32 * (P * P * uLen) + 184 * (P * uLen) + 98 * uLen + 23 * P + 4 := by ring
  have hc1 : (cP + 1) ≤ (cP + 1) ^ 2 := by nlinarith
  have h1pow : 1 ≤ (uLen + 1) ^ (2 * dP + 4) := Nat.one_le_pow _ _ (by omega)
  have hP_sq : P ≤ (cP + 1) ^ 2 * (uLen + 1) ^ (2 * dP + 4) :=
    hP_pow.trans (Nat.mul_le_mul_right _ hc1)
  have hPu_sq : P * uLen ≤ (cP + 1) ^ 2 * (uLen + 1) ^ (2 * dP + 4) :=
    hPu.trans (Nat.mul_le_mul_right _ hc1)
  have hU_sq : uLen ≤ (cP + 1) ^ 2 * (uLen + 1) ^ (2 * dP + 4) :=
    hU.trans (Nat.le_mul_of_pos_left _ (by positivity))
  rw [h_exp]
  linarith only [hP2u, hPu_sq, hU_sq, hP_sq, h1pow]

private theorem dqmaPaddedCheck_sound (V : DQPVerifier) (x u : List Bool)
    (hunf : unframe u = x)
    (hNpow_le : 2 ^ V.width x.length ≤ u.length)
    (hN2pow_le : 2 ^ V.width x.length * 2 ^ V.width x.length ≤ u.length)
    (hNhpow_le : (2 ^ V.width x.length) ^ ((V.gates x).length + 1) ≤ u.length)
    (hNwpow_le : 2 ^ V.witnessLength x.length ≤ u.length)
    (hV_sound : ∀ φ : Qubits (V.witnessLength x.length), ‖φ‖ = 1 →
      V.acceptProb T_flow x φ ≤ 1 / 3)
    (b : DQMAWitness) (hb : dqmaPaddedCheck V (u, b) = true) : False := by
  rw [dqmaPaddedCheck_eq_true_of_padded V hunf hNpow_le hN2pow_le hNhpow_le hNwpow_le] at hb
  rcases hb with ⟨hcert, hlen, _, hN0_hi, hN0_lo, hsteps_len, hstOk, hb⟩
  set w := V.witnessLength x.length
  set m := V.width x.length
  set gs := V.gates x
  set P := 6 * m + 4 * gs.length + 40
  set P_div := m * (gs.length + 1) + 10
  set D : ℕ := 2 ^ P
  set φVec := b.2.1.map decodeIntPair
  set φ_approx := intVecToQubits w (D : ℝ) φVec
  have hDr : (0 : ℝ) < (D : ℝ) := by positivity
  have hDcast : (D : ℝ) = (2 : ℝ) ^ P := by simp only [D, Nat.cast_pow, Nat.cast_ofNat]
  have hφVec_len : φVec.length = 2 ^ w := by simp [φVec, hlen]
  have hN0_eq : ‖φ_approx‖ ^ 2 = ((φVec.map normSqInt).sum : ℝ) / (D : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : (∑ y : Fin w → Bool, ‖φ_approx.ofLp y‖ ^ 2) =
        ∑ i : Fin (2 ^ w), (normSqInt (φVec.getD i.val (0, 0)) : ℝ) / (D : ℝ) ^ 2 :=
      Fintype.sum_equiv (BitString.equivFin w) _ _ fun y => by
        dsimp only [φ_approx]; rw [intVecToQubits_apply]
        exact (normSqInt_eq_norm_sq _ hDr).symm
    rw [h1, ← Finset.sum_div]
    refine congrArg (· / (D : ℝ) ^ 2) ?_
    have hfn : φVec.map normSqInt =
        List.ofFn fun i : Fin (2 ^ w) => normSqInt (φVec.getD i.val (0, 0)) := by
      apply List.ext_getElem (by simp [hφVec_len])
      intro i hi _
      simp only [List.length_map, hφVec_len] at hi
      simp only [List.getElem_map, List.getElem_ofFn,
        List.getD_eq_getElem _ _ (by omega : i < φVec.length)]
    have hsum : (φVec.map normSqInt).sum =
        ∑ i : Fin (2 ^ w), normSqInt (φVec.getD i.val (0, 0)) := by rw [hfn, List.sum_ofFn]
    exact_mod_cast hsum.symm
  have hnorm_diff : |‖φ_approx‖ ^ 2 - 1| ≤ 8 * (2 : ℝ) ^ w / (D : ℝ) := by
    rw [hN0_eq, div_sub_one (sq_pos_of_pos hDr).ne', abs_div,
      abs_of_pos (sq_pos_of_pos hDr), div_le_iff₀ (sq_pos_of_pos hDr)]
    have hhi' : ((φVec.map normSqInt).sum : ℝ) ≤
        (D : ℝ) * (D : ℝ) + 8 * (2 : ℝ) ^ w * (D : ℝ) := by exact_mod_cast hN0_hi
    have hlo' : (D : ℝ) * (D : ℝ) ≤
        ((φVec.map normSqInt).sum : ℝ) + 8 * (2 : ℝ) ^ w * (D : ℝ) := by exact_mod_cast hN0_lo
    have hDsq : (D : ℝ) * (D : ℝ) = (D : ℝ) ^ 2 := (sq _).symm
    have habs : |((φVec.map normSqInt).sum : ℝ) - (D : ℝ) ^ 2| ≤ 8 * (2 : ℝ) ^ w * (D : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc |((φVec.map normSqInt).sum : ℝ) - (D : ℝ) ^ 2|
        ≤ 8 * (2 : ℝ) ^ w * (D : ℝ) := habs
      _ = 8 * (2 : ℝ) ^ w / (D : ℝ) * (D : ℝ) ^ 2 := by
          rw [sq, ← mul_assoc, div_mul_cancel₀ _ hDr.ne']
  have h2w_le : (2 : ℝ) ^ w ≤ (2 : ℝ) ^ m :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
  have hhalf : 8 * (2 : ℝ) ^ m / (D : ℝ) ≤ 1 / 2 := by
    rw [hDcast, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (2 : ℝ) ^ (m + 4) ≤ (2 : ℝ) ^ P := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at h1; norm_num at h1; linarith
  have hφ_pos : 0 < ‖φ_approx‖ := by
    have hsq_pos : 0 < ‖φ_approx‖ ^ 2 := by
      have h1 := (abs_le.mp hnorm_diff).1
      have h2 : 8 * (2 : ℝ) ^ w / (D : ℝ) ≤ 8 * (2 : ℝ) ^ m / (D : ℝ) := by gcongr
      linarith
    by_contra h; push Not at h
    have h0 : ‖φ_approx‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [h0] at hsq_pos; norm_num at hsq_pos
  let φ : Qubits w := (((‖φ_approx‖⁻¹ : ℝ) : ℂ)) • φ_approx
  have hφ_unit : ‖φ‖ = 1 := by
    simp only [φ, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hφ_pos), inv_mul_cancel₀ hφ_pos.ne']
  have hφ_close : ‖φ - intVecToQubits w ((2 : ℝ) ^ P) φVec‖ ≤
      8 * (2 : ℝ) ^ m / (2 : ℝ) ^ P := by
    rw [← hDcast]
    have hsub : φ - φ_approx = (((‖φ_approx‖⁻¹ - 1 : ℝ) : ℂ)) • φ_approx := by
      dsimp only [φ]; rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    change ‖φ - φ_approx‖ ≤ _
    rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hmul : |‖φ_approx‖⁻¹ - 1| * ‖φ_approx‖ = |‖φ_approx‖ - 1| := by
      calc |‖φ_approx‖⁻¹ - 1| * ‖φ_approx‖
          = |‖φ_approx‖⁻¹ - 1| * |‖φ_approx‖| := by rw [abs_of_pos hφ_pos]
        _ = |(‖φ_approx‖⁻¹ - 1) * ‖φ_approx‖| := (abs_mul _ _).symm
        _ = |‖φ_approx‖ - 1| := by
            rw [sub_mul, inv_mul_cancel₀ hφ_pos.ne', one_mul, abs_sub_comm]
    rw [hmul]
    have h1 : |‖φ_approx‖ - 1| ≤ |‖φ_approx‖ ^ 2 - 1| := by
      have hfac : |‖φ_approx‖ ^ 2 - 1| = |‖φ_approx‖ - 1| * (‖φ_approx‖ + 1) := by
        rw [show ‖φ_approx‖ ^ 2 - 1 = (‖φ_approx‖ - 1) * (‖φ_approx‖ + 1) by ring,
          abs_mul, abs_of_pos (show 0 < ‖φ_approx‖ + 1 by linarith only [hφ_pos])]
      rw [hfac]; nlinarith only [hφ_pos, abs_nonneg (‖φ_approx‖ - 1)]
    have h2 : 8 * (2 : ℝ) ^ w / (D : ℝ) ≤ 8 * (2 : ℝ) ^ m / (D : ℝ) := by gcongr
    linarith only [h1, hnorm_diff, h2]
  have hdiff := dqmaPaddedCheck_diff_lt V x hcert hsteps_len hstOk φ hφ_unit hφ_close
  have hge_half : (1 / 2 : ℝ) ≤
      (((List.range ((2 ^ m) ^ (gs.length + 1))).map fun idx =>
        dqmaHistoryTerm V.accept x m (2 ^ m) gs.length P P_div
          ((initStateVec (2 ^ m) (2 ^ w) φVec).map normSqInt)
          (b.2.2.map Prod.fst)
            ((b.2.2.map Prod.fst).map (flatRowSums (2 ^ m))) idx).sum : ℝ) /
        (2 ^ P_div : ℝ) := by
    have hbr : (2 ^ P_div : ℝ) ≤
        2 * (((List.range ((2 ^ m) ^ (gs.length + 1))).map fun idx =>
          dqmaHistoryTerm V.accept x m (2 ^ m) gs.length P P_div
            ((initStateVec (2 ^ m) (2 ^ w) φVec).map normSqInt)
            (b.2.2.map Prod.fst)
              ((b.2.2.map Prod.fst).map (flatRowSums (2 ^ m))) idx).sum : ℝ) := by
      exact_mod_cast hb
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hsound := hV_sound φ hφ_unit
  linarith [(abs_lt.mp hdiff).1]

private noncomputable def dqmaMkStep (m P : ℕ) (gs : List DQPGate) (ψ0 : Qubits m)
    (hψ0_norm : ‖ψ0‖ = 1) (hgs_wf : ∀ g ∈ gs, g.WellFormed m) (t : ℕ) : DQMAStepWitness :=
  let N : ℕ := 2 ^ m
  let D : ℕ := 2 ^ P
  let encodeInt : ℤ → Bool × ℕ := fun z => (decide (z < 0), z.natAbs)
  if ht : t < gs.length then
    let ρ := pureDensity (stateAt m gs ψ0 t)
    let g := gs[t]'ht
    let hρ : IsDensityMatrix ρ := isDensityMatrix_pureDensity (by rw [norm_stateAt, hψ0_norm])
    let hdual := exists_bounded_dqp_kkt_dual hρ (hgs_wf g (List.getElem_mem ht))
    let α := Classical.choose hdual
    let β := Classical.choose (Classical.choose_spec hdual)
    let Ptrue := flowJoint ρ (g.unitary m)
    let P_num := (List.range (N * N)).map fun k =>
      if hk : k < N * N then
        have hNpos : 0 < N := Nat.pow_pos (by norm_num)
        ⌊(D : ℝ) * Ptrue.ofLp (⟨k / N, (Nat.div_lt_iff_lt_mul hNpos).mpr hk⟩,
          ⟨k % N, Nat.mod_lt k hNpos⟩)⌋₊
      else 0
    let α_raw := (List.range N).map fun i =>
      if hi : i < N then encodeInt ⌊(D : ℝ) * α ⟨i, hi⟩⌋ else (false, 0)
    let β_raw := (List.range N).map fun j =>
      if hj : j < N then encodeInt ⌊(D : ℝ) * β ⟨j, hj⟩⌋ else (false, 0)
    (P_num, α_raw, β_raw)
  else ([], [], [])

private theorem dqmaStepCheck_gap_aux (N T P t : ℕ) (ht : t < T) (hN : 0 < N)
    (P_num : List ℕ) (α_dec β_dec : List ℤ) (p0_nums p1_nums : List ℕ)
    (Ptrue : Fin N × Fin N → ℝ) (α β p q : Fin N → ℝ)
    (hP_nn : ∀ i j, 0 ≤ Ptrue (i, j))
    (hp_nn : ∀ i, 0 ≤ p i) (hq_nn : ∀ j, 0 ≤ q j)
    (hP_get : ∀ i j : Fin N,
      P_num.getD (i.val * N + j.val) 0 = ⌊((2 ^ P : ℕ) : ℝ) * Ptrue (i, j)⌋₊)
    (hα_get : ∀ i : Fin N, α_dec.getD i.val 0 = ⌊((2 ^ P : ℕ) : ℝ) * α i⌋)
    (hβ_get : ∀ j : Fin N, β_dec.getD j.val 0 = ⌊((2 ^ P : ℕ) : ℝ) * β j⌋)
    (hα_bd : ∀ i : Fin N, ⌊((2 ^ P : ℕ) : ℝ) * α i⌋.natAbs ≤ 3 * N * 2 ^ P)
    (hβ_bd : ∀ j : Fin N, ⌊((2 ^ P : ℕ) : ℝ) * β j⌋.natAbs ≤ 3 * N * 2 ^ P)
    (hgap0 : (∑ i : Fin N, ∑ j : Fin N, Ptrue (i, j) ^ 2) +
        (∑ i : Fin N, α i * p i) + (∑ j : Fin N, β j * q j) = 0)
    (hp0_in : (∑ i : Fin N, |((p0_nums.getD i.val 0 : ℝ) /
        (((2 ^ P : ℕ) : ℝ) ^ (t + 1)) ^ 2) - p i|) ≤
      3 * (8 * (N : ℝ) + 2 * (t : ℝ)) / ((2 ^ P : ℕ) : ℝ))
    (hp1_in : (∑ j : Fin N, |((p1_nums.getD j.val 0 : ℝ) /
        (((2 ^ P : ℕ) : ℝ) ^ (t + 2)) ^ 2) - q j|) ≤
      3 * (8 * (N : ℝ) + 2 * ((t + 1 : ℕ) : ℝ)) / ((2 ^ P : ℕ) : ℝ)) :
    ((2 ^ (P * (2 * t + 3)) * ((List.range N).map fun i =>
        ((List.range N).map fun j =>
          let pij := P_num.getD (i * N + j) 0; pij * pij).sum).sum : ℕ) : ℤ) +
      ((2 ^ P * 2 ^ P : ℕ) : ℤ) * ((List.range N).map fun i =>
        α_dec.getD i 0 * (p0_nums.getD i 0 : ℕ)).sum +
      ((List.range N).map fun j =>
        β_dec.getD j 0 * (p1_nums.getD j 0 : ℕ)).sum ≤
      ((256 * N * N * (T + 1) * 2 ^ (P * (2 * t + 4)) : ℕ) : ℤ) := by
  let D : ℕ := 2 ^ P
  have hD_pos : 0 < D := Nat.pow_pos (by norm_num)
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hDcast : (D : ℝ) = (2 : ℝ) ^ P := by dsimp only [D]; push_cast; rfl
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hnatAbsR (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hlist_sum_fin (f : ℕ → ℕ) : ((List.range N).map f).sum = ∑ k : Fin N, f k.val := by
    have hfn : (List.range N).map f = List.ofFn fun k : Fin N => f k.val := by
      apply List.ext_getElem (by simp); intro k hk _; simp
    rw [hfn, List.sum_ofFn]
  have hlist_sum_finZ (f : ℕ → ℤ) : ((List.range N).map f).sum = ∑ k : Fin N, f k.val := by
    have hfn : (List.range N).map f = List.ofFn fun k : Fin N => f k.val := by
      apply List.ext_getElem (by simp); intro k hk _; simp
    rw [hfn, List.sum_ofFn]
  have hP2_le : (∑ i : Fin N, ∑ j : Fin N,
        ((P_num.getD (i.val * N + j.val) 0 : ℝ) / (D : ℝ)) ^ 2) ≤
      ∑ i : Fin N, ∑ j : Fin N, Ptrue (i, j) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [hP_get i j]
    have hle : (⌊(D : ℝ) * Ptrue (i, j)⌋₊ : ℝ) / (D : ℝ) ≤ Ptrue (i, j) := by
      rw [div_le_iff₀ hDr, mul_comm (Ptrue (i, j))]
      exact Nat.floor_le (mul_nonneg hDr.le (hP_nn i j))
    exact pow_le_pow_left₀ (by positivity) hle 2
  have hα_le : (∑ i : Fin N, ((⌊(D : ℝ) * α i⌋ : ℝ) / (D : ℝ)) * p i) ≤
      ∑ i : Fin N, α i * p i := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hp_nn i)
    rw [div_le_iff₀ hDr, mul_comm (α i)]; exact Int.floor_le _
  have hβ_le : (∑ j : Fin N, ((⌊(D : ℝ) * β j⌋ : ℝ) / (D : ℝ)) * q j) ≤
      ∑ j : Fin N, β j * q j := by
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hq_nn j)
    rw [div_le_iff₀ hDr, mul_comm (β j)]; exact Int.floor_le _
  have hα_abs (i : Fin N) : |(⌊(D : ℝ) * α i⌋ : ℝ) / (D : ℝ)| ≤ 3 * (N : ℝ) := by
    rw [abs_div, abs_of_pos hDr, div_le_iff₀ hDr, ← hnatAbsR]
    have : ((⌊(D : ℝ) * α i⌋.natAbs : ℕ) : ℝ) ≤ ((3 * N * D : ℕ) : ℝ) := by
      exact_mod_cast hα_bd i
    simp only [Nat.cast_mul, Nat.cast_ofNat] at this; linarith
  have hβ_abs (j : Fin N) : |(⌊(D : ℝ) * β j⌋ : ℝ) / (D : ℝ)| ≤ 3 * (N : ℝ) := by
    rw [abs_div, abs_of_pos hDr, div_le_iff₀ hDr, ← hnatAbsR]
    have : ((⌊(D : ℝ) * β j⌋.natAbs : ℕ) : ℝ) ≤ ((3 * N * D : ℕ) : ℝ) := by
      exact_mod_cast hβ_bd j
    simp only [Nat.cast_mul, Nat.cast_ofNat] at this; linarith
  have hα_shift :
      (∑ i : Fin N, ((⌊(D : ℝ) * α i⌋ : ℝ) / (D : ℝ)) *
        (p0_nums.getD i.val 0 : ℝ) / ((D : ℝ) ^ (t + 1)) ^ 2) -
      (∑ i : Fin N, ((⌊(D : ℝ) * α i⌋ : ℝ) / (D : ℝ)) * p i) ≤
      3 * (N : ℝ) * (3 * (8 * (N : ℝ) + 2 * (t : ℝ)) / (D : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i : Fin N, 3 * (N : ℝ) *
          |(p0_nums.getD i.val 0 : ℝ) / ((D : ℝ) ^ (t + 1)) ^ 2 - p i| := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [mul_div_assoc, ← mul_sub]
          exact (le_abs_self _).trans (by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hα_abs i) (abs_nonneg _))
      _ = 3 * (N : ℝ) * ∑ i : Fin N,
          |(p0_nums.getD i.val 0 : ℝ) / ((D : ℝ) ^ (t + 1)) ^ 2 - p i| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * (N : ℝ) * (3 * (8 * (N : ℝ) + 2 * (t : ℝ)) / (D : ℝ)) :=
          mul_le_mul_of_nonneg_left hp0_in (by positivity)
  have hβ_shift :
      (∑ j : Fin N, ((⌊(D : ℝ) * β j⌋ : ℝ) / (D : ℝ)) *
        (p1_nums.getD j.val 0 : ℝ) / ((D : ℝ) ^ (t + 2)) ^ 2) -
      (∑ j : Fin N, ((⌊(D : ℝ) * β j⌋ : ℝ) / (D : ℝ)) * q j) ≤
      3 * (N : ℝ) * (3 * (8 * (N : ℝ) + 2 * ((t + 1 : ℕ) : ℝ)) / (D : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ j : Fin N, 3 * (N : ℝ) *
          |(p1_nums.getD j.val 0 : ℝ) / ((D : ℝ) ^ (t + 2)) ^ 2 - q j| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [mul_div_assoc, ← mul_sub]
          exact (le_abs_self _).trans (by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hβ_abs j) (abs_nonneg _))
      _ = 3 * (N : ℝ) * ∑ j : Fin N,
          |(p1_nums.getD j.val 0 : ℝ) / ((D : ℝ) ^ (t + 2)) ^ 2 - q j| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * (N : ℝ) * (3 * (8 * (N : ℝ) + 2 * ((t + 1 : ℕ) : ℝ)) / (D : ℝ)) :=
          mul_le_mul_of_nonneg_left hp1_in (by positivity)
  have ht1_le : ((t + 1 : ℕ) : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : t + 1 ≤ T + 1)
  have ht_le : (t : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : t ≤ T + 1)
  have hT1_ge : (1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos T
  have hN2_ge_N : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hN2T : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) := by nlinarith
  have hNt : (N : ℝ) * (t : ℝ) ≤ (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) := by nlinarith
  have hNt1 : (N : ℝ) * ((t + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) := by nlinarith
  have hbd : 3 * (N : ℝ) * (3 * (8 * (N : ℝ) + 2 * (t : ℝ)) / (D : ℝ)) +
      3 * (N : ℝ) * (3 * (8 * (N : ℝ) + 2 * ((t + 1 : ℕ) : ℝ)) / (D : ℝ)) ≤
      256 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := by
    have hnum : 9 * (N : ℝ) * (8 * (N : ℝ) + 2 * (t : ℝ)) +
        9 * (N : ℝ) * (8 * (N : ℝ) + 2 * ((t + 1 : ℕ) : ℝ)) ≤
        256 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum hDr.le
    linarith [show 3 * (N : ℝ) * (3 * (8 * (N : ℝ) + 2 * (t : ℝ)) / (D : ℝ)) +
        3 * (N : ℝ) * (3 * (8 * (N : ℝ) + 2 * ((t + 1 : ℕ) : ℝ)) / (D : ℝ)) =
      (9 * (N : ℝ) * (8 * (N : ℝ) + 2 * (t : ℝ)) +
        9 * (N : ℝ) * (8 * (N : ℝ) + 2 * ((t + 1 : ℕ) : ℝ))) / (D : ℝ) by ring]
  have hgap_real :
      (∑ i : Fin N, ∑ j : Fin N, ((P_num.getD (i.val * N + j.val) 0 : ℝ) / (D : ℝ)) ^ 2) +
        (∑ i : Fin N, ((⌊(D : ℝ) * α i⌋ : ℝ) / (D : ℝ)) *
          (p0_nums.getD i.val 0 : ℝ) / ((D : ℝ) ^ (t + 1)) ^ 2) +
        (∑ j : Fin N, ((⌊(D : ℝ) * β j⌋ : ℝ) / (D : ℝ)) *
          (p1_nums.getD j.val 0 : ℝ) / ((D : ℝ) ^ (t + 2)) ^ 2) ≤
        256 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := by linarith
  have hterm1 : (((2 ^ (P * (2 * t + 3)) * ((List.range N).map fun i =>
        ((List.range N).map fun j =>
          P_num.getD (i * N + j) 0 * P_num.getD (i * N + j) 0).sum).sum : ℕ) : ℝ)) =
      (D : ℝ) ^ (2 * t + 5) *
        (∑ i : Fin N, ∑ j : Fin N, ((P_num.getD (i.val * N + j.val) 0 : ℝ) / (D : ℝ)) ^ 2) := by
    rw [hlist_sum_fin]; simp_rw [hlist_sum_fin]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum]
    rw [show ((2 : ℝ) ^ (P * (2 * t + 3))) = (D : ℝ) ^ (2 * t + 3) by rw [hDcast, ← pow_mul],
        show (D : ℝ) ^ (2 * t + 5) = (D : ℝ) ^ (2 * t + 3) * (D : ℝ) ^ 2 by rw [← pow_add]]
    simp_rw [div_pow, ← Finset.sum_div, sq]
    field_simp [hDr.ne']
  have hterm2 : (((2 ^ P * 2 ^ P : ℕ) : ℝ)) * (((List.range N).map fun i =>
        α_dec.getD i 0 * (p0_nums.getD i 0 : ℕ)).sum : ℝ) =
      (D : ℝ) ^ (2 * t + 5) *
        (∑ i : Fin N, ((⌊(D : ℝ) * α i⌋ : ℝ) / (D : ℝ)) *
          (p0_nums.getD i.val 0 : ℝ) / ((D : ℝ) ^ (t + 1)) ^ 2) := by
    rw [hlist_sum_finZ]; simp_rw [hα_get]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, ← hDcast]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hexp : (D : ℝ) ^ (2 * t + 5) = (D : ℝ) ^ 2 * ((D : ℝ) * ((D : ℝ) ^ (t + 1)) ^ 2) := by
      rw [← pow_mul, ← pow_succ', ← pow_add]; congr 1; omega
    rw [hexp]; field_simp [hDr.ne']
  have hterm3 : (((List.range N).map fun j =>
        β_dec.getD j 0 * (p1_nums.getD j 0 : ℕ)).sum : ℝ) =
      (D : ℝ) ^ (2 * t + 5) *
        (∑ j : Fin N, ((⌊(D : ℝ) * β j⌋ : ℝ) / (D : ℝ)) *
          (p1_nums.getD j.val 0 : ℝ) / ((D : ℝ) ^ (t + 2)) ^ 2) := by
    rw [hlist_sum_finZ]; simp_rw [hβ_get]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hexp : (D : ℝ) ^ (2 * t + 5) = (D : ℝ) * ((D : ℝ) ^ (t + 2)) ^ 2 := by
      rw [← pow_mul, ← pow_succ']; congr 1; omega
    rw [hexp]
    have hD2 : ((2 ^ P : ℕ) : ℝ) = (D : ℝ) := rfl
    rw [hD2]
    field_simp [hDr.ne']
  have hgap_intR : (((((2 ^ (P * (2 * t + 3)) * ((List.range N).map fun i =>
        ((List.range N).map fun j =>
          P_num.getD (i * N + j) 0 * P_num.getD (i * N + j) 0).sum).sum : ℕ) : ℤ) +
      ((2 ^ P * 2 ^ P : ℕ) : ℤ) * ((List.range N).map fun i =>
        α_dec.getD i 0 * (p0_nums.getD i 0 : ℕ)).sum +
      ((List.range N).map fun j =>
        β_dec.getD j 0 * (p1_nums.getD j 0 : ℕ)).sum : ℤ) : ℝ)) ≤
      (((256 * N * N * (T + 1) * 2 ^ (P * (2 * t + 4)) : ℕ) : ℤ) : ℝ) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [hterm1, hterm2, hterm3, ← mul_add, ← mul_add]
    calc _ ≤ (D : ℝ) ^ (2 * t + 5) * (256 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ)) :=
          mul_le_mul_of_nonneg_left hgap_real (by positivity)
      _ = ((256 * N * N * (T + 1) * 2 ^ (P * (2 * t + 4)) : ℕ) : ℝ) := by
          simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [show ((2 : ℝ) ^ (P * (2 * t + 4))) = (D : ℝ) ^ (2 * t + 4) by
            rw [hDcast, ← pow_mul],
            show (D : ℝ) ^ (2 * t + 5) = (D : ℝ) ^ (2 * t + 4) * (D : ℝ) by rw [← pow_succ]]
          field_simp [hDr.ne']
  exact Int.cast_le.mp hgap_intR

private theorem dqmaStepCheck_marg_aux (N T P s : ℕ) (hs : s ≤ T) (hN : 0 < N)
    (S_fn : ℕ → ℕ) (nums : List ℕ) (p : Fin N → ℝ)
    (hS_err : ∀ i : Fin N, |((S_fn i.val : ℕ) : ℝ) / ((2 ^ P : ℕ) : ℝ) - p i| ≤
      (N : ℝ) / ((2 ^ P : ℕ) : ℝ))
    (hp_in : (∑ i : Fin N, |((nums.getD i.val 0 : ℝ) /
        (((2 ^ P : ℕ) : ℝ) ^ (s + 1)) ^ 2) - p i|) ≤
      3 * (8 * (N : ℝ) + 2 * (s : ℝ)) / ((2 ^ P : ℕ) : ℝ)) :
    ((List.range N).map fun i =>
      (((2 ^ (P * (2 * s + 1)) * S_fn i : ℕ) : ℤ) - (nums.getD i 0 : ℕ) : ℤ).natAbs).sum ≤
      64 * N * N * (T + 1) * 2 ^ (P * (2 * s + 1)) := by
  let D : ℕ := 2 ^ P
  have hD_pos : 0 < D := Nat.pow_pos (by norm_num)
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hDcast : (D : ℝ) = (2 : ℝ) ^ P := by dsimp only [D]; push_cast; rfl
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hnatAbsR (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hlist_sum_fin (f : ℕ → ℕ) : ((List.range N).map f).sum = ∑ k : Fin N, f k.val := by
    have hfn : (List.range N).map f = List.ofFn fun k : Fin N => f k.val := by
      apply List.ext_getElem (by simp); intro k hk _; simp
    rw [hfn, List.sum_ofFn]
  have hmarg_real :
      (∑ i : Fin N,
        |(S_fn i.val : ℝ) / (D : ℝ) - (nums.getD i.val 0 : ℝ) / ((D : ℝ) ^ (s + 1)) ^ 2|) ≤
      64 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ) := by
    have htri : (∑ i : Fin N,
        |(S_fn i.val : ℝ) / (D : ℝ) - (nums.getD i.val 0 : ℝ) / ((D : ℝ) ^ (s + 1)) ^ 2|) ≤
        (∑ _i : Fin N, (N : ℝ) / (D : ℝ)) +
          ∑ i : Fin N, |(nums.getD i.val 0 : ℝ) / ((D : ℝ) ^ (s + 1)) ^ 2 - p i| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := abs_sub_le ((S_fn i.val : ℝ) / (D : ℝ)) (p i)
        ((nums.getD i.val 0 : ℝ) / ((D : ℝ) ^ (s + 1)) ^ 2)
      rw [abs_sub_comm (p i)] at this
      linarith [hS_err i]
    have hsumN : (∑ _i : Fin N, (N : ℝ) / (D : ℝ)) = (N : ℝ) ^ 2 / (D : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hs_le : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : s ≤ T + 1)
    have hT1_ge : (1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos T
    have hN2_ge_N : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hN2_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hNT : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) := by nlinarith
    have hsN : (s : ℝ) ≤ (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) := by nlinarith
    have hnum : (N : ℝ) ^ 2 + 3 * (8 * (N : ℝ) + 2 * (s : ℝ)) ≤
        64 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum hDr.le
    linarith [show (N : ℝ) ^ 2 / (D : ℝ) + 3 * (8 * (N : ℝ) + 2 * (s : ℝ)) / (D : ℝ) =
      ((N : ℝ) ^ 2 + 3 * (8 * (N : ℝ) + 2 * (s : ℝ))) / (D : ℝ) by ring]
  have hmul : (((List.range N).map fun i =>
        (((2 ^ (P * (2 * s + 1)) * S_fn i : ℕ) : ℤ) - (nums.getD i 0 : ℕ) : ℤ).natAbs).sum : ℝ) ≤
      ((64 * N * N * (T + 1) * 2 ^ (P * (2 * s + 1)) : ℕ) : ℝ) := by
    rw [hlist_sum_fin, Nat.cast_sum]
    have hdiv_eq :
        (∑ i : Fin N, ((((2 ^ (P * (2 * s + 1)) * S_fn i.val : ℕ) : ℤ) -
          (nums.getD i.val 0 : ℕ) : ℤ).natAbs : ℝ)) =
        (D : ℝ) ^ (2 * s + 2) *
          ∑ i : Fin N,
            |(S_fn i.val : ℝ) / (D : ℝ) - (nums.getD i.val 0 : ℝ) / ((D : ℝ) ^ (s + 1)) ^ 2| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [hnatAbsR]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [show ((2 : ℝ) ^ (P * (2 * s + 1))) = (D : ℝ) ^ (2 * s + 1) by rw [hDcast, ← pow_mul]]
      have hpow_pos : (0 : ℝ) < (D : ℝ) ^ (2 * s + 2) := pow_pos hDr _
      rw [← abs_of_pos hpow_pos, ← abs_mul, mul_sub]
      congr 1
      have hexp1 : ((D : ℝ) ^ (s + 1)) ^ 2 = (D : ℝ) ^ (2 * s + 2) := by
        rw [← pow_mul]; congr 1; omega
      have hexp2 : (D : ℝ) ^ (2 * s + 2) = (D : ℝ) ^ (2 * s + 1) * (D : ℝ) := by rw [← pow_succ]
      rw [hexp1, mul_div_cancel₀ _ hpow_pos.ne', hexp2, mul_assoc, mul_div_cancel₀ _ hDr.ne']
    rw [hdiv_eq]
    calc _ ≤ (D : ℝ) ^ (2 * s + 2) * (64 * (N : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) / (D : ℝ)) :=
          mul_le_mul_of_nonneg_left hmarg_real (by positivity)
      _ = ((64 * N * N * (T + 1) * 2 ^ (P * (2 * s + 1)) : ℕ) : ℝ) := by
          simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [show ((2 : ℝ) ^ (P * (2 * s + 1))) = (D : ℝ) ^ (2 * s + 1) by rw [hDcast, ← pow_mul],
              show (D : ℝ) ^ (2 * s + 2) = (D : ℝ) ^ (2 * s + 1) * (D : ℝ) by rw [← pow_succ]]
          field_simp [hDr.ne']
  exact_mod_cast hmul

private theorem dqmaStepCheck_of_flow (m T P t : ℕ) (ht : t < T)
    (gs : List DQPGate) (hgs_len : gs.length = T)
    (ψ0 : Qubits m) (hψ0_norm : ‖ψ0‖ = 1) (hgs_wf : ∀ g ∈ gs, g.WellFormed m)
    (traj_t traj_t1 : List (ℤ × ℤ))
    (hp0_in : (∑ i : Fin (2 ^ m),
      |((traj_t.map normSqInt).getD i.val 0 : ℝ) / (((2 ^ P : ℕ) : ℝ) ^ (t + 1)) ^ 2 -
        ‖(stateAt m gs ψ0 t).ofLp ((BitString.equivFin m).symm i)‖ ^ 2|) ≤
      3 * (8 * ((2 ^ m : ℕ) : ℝ) + 2 * (t : ℝ)) / ((2 ^ P : ℕ) : ℝ))
    (hp1_in : (∑ i : Fin (2 ^ m),
      |((traj_t1.map normSqInt).getD i.val 0 : ℝ) / (((2 ^ P : ℕ) : ℝ) ^ (t + 2)) ^ 2 -
        ‖(stateAt m gs ψ0 (t + 1)).ofLp ((BitString.equivFin m).symm i)‖ ^ 2|) ≤
      3 * (8 * ((2 ^ m : ℕ) : ℝ) + 2 * ((t + 1 : ℕ) : ℝ)) / ((2 ^ P : ℕ) : ℝ)) :
    dqmaStepCheck (2 ^ m) T P t (gs[t]'(by omega)) traj_t traj_t1
      (dqmaMkStep m P gs ψ0 hψ0_norm hgs_wf t) = true := by
  have ht_gs : t < gs.length := by omega
  unfold dqmaMkStep
  rw [dite_eq_left ht_gs]
  let N : ℕ := 2 ^ m
  let D : ℕ := 2 ^ P
  let encodeInt : ℤ → Bool × ℕ := fun z => (decide (z < 0), z.natAbs)
  let ρ := pureDensity (stateAt m gs ψ0 t)
  let g := gs[t]'ht_gs
  let hρ : IsDensityMatrix ρ := isDensityMatrix_pureDensity (by rw [norm_stateAt, hψ0_norm])
  let hdual := exists_bounded_dqp_kkt_dual hρ (hgs_wf g (List.getElem_mem ht_gs))
  let α := Classical.choose hdual
  let β := Classical.choose (Classical.choose_spec hdual)
  let Ptrue := flowJoint ρ (g.unitary m)
  let P_num := (List.range (N * N)).map fun k =>
    if hk : k < N * N then
      have hNpos : 0 < N := Nat.pow_pos (by norm_num)
      ⌊(D : ℝ) * Ptrue.ofLp (⟨k / N, (Nat.div_lt_iff_lt_mul hNpos).mpr hk⟩,
        ⟨k % N, Nat.mod_lt k hNpos⟩)⌋₊
    else 0
  let α_raw := (List.range N).map fun i =>
    if hi : i < N then encodeInt ⌊(D : ℝ) * α ⟨i, hi⟩⌋ else (false, 0)
  let β_raw := (List.range N).map fun j =>
    if hj : j < N then encodeInt ⌊(D : ℝ) * β ⟨j, hj⟩⌋ else (false, 0)
  change dqmaStepCheck N T P t g traj_t traj_t1 (P_num, α_raw, β_raw) = true
  have hD_pos : 0 < D := Nat.pow_pos (by norm_num)
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hNcast : (N : ℝ) = (2 : ℝ) ^ m := by dsimp only [N]; push_cast; rfl
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hNpos : 0 < N := Nat.pow_pos (by norm_num)
  have hdec_enc (z : ℤ) : decodeSigned (encodeInt z) = z := by
    dsimp only [encodeInt]; rw [decodeSigned_eq]
    split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega
  have ⟨hα_bd, hβ_bd, hP_off, hfeas, hgap0⟩ := Classical.choose_spec (Classical.choose_spec hdual)
  have hP_mem := flowJoint_mem hρ (g.unitary m)
  have hρ_diag (i : Fin N) :
      (ρ i i).re = ‖(stateAt m gs ψ0 t).ofLp ((BitString.equivFin m).symm i)‖ ^ 2 :=
    pureDensity_diag_re _ _
  have hP_le1 (i j : Fin N) : Ptrue.ofLp (i, j) ≤ 1 := by
    have h1 : Ptrue.ofLp (i, j) ≤ ∑ j' : Fin N, Ptrue.ofLp (i, j') :=
      Finset.single_le_sum (fun j' _ => (hP_mem.1 i j').1) (Finset.mem_univ j)
    rw [hP_mem.2.1 i] at h1
    have h2 : (ρ i i).re ≤ ∑ i' : Fin N, (ρ i' i').re :=
      Finset.single_le_sum (fun i' _ => density_diag_nonneg hρ i') (Finset.mem_univ i)
    rw [density_sum_diag hρ] at h2; exact h1.trans h2
  have hP_len : P_num.length = N * N := by
    dsimp only [P_num]; rw [List.length_map, List.length_range]
  have hα_len : α_raw.length = N := by dsimp only [α_raw]; rw [List.length_map, List.length_range]
  have hβ_len : β_raw.length = N := by dsimp only [β_raw]; rw [List.length_map, List.length_range]
  have hP_get (i j : Fin N) :
      P_num.getD (i.val * N + j.val) 0 = ⌊(D : ℝ) * Ptrue.ofLp (i, j)⌋₊ := by
    have hk : i.val * N + j.val < N * N := by nlinarith only [i.isLt, j.isLt]
    rw [List.getD_eq_getElem _ _ (by rw [hP_len]; exact hk)]
    dsimp only [P_num]
    rw [List.getElem_map, List.getElem_range, dite_eq_left hk]
    have hdiv : (i.val * N + j.val) / N = i.val := by
      rw [mul_comm, Nat.mul_add_div hNpos, Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (i.val * N + j.val) % N = j.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    exact congrArg (fun p : Fin N × Fin N => ⌊(D : ℝ) * Ptrue.ofLp p⌋₊)
      (Prod.ext (Fin.ext hdiv) (Fin.ext hmod))
  have hα_get (i : Fin N) : (α_raw.map decodeSigned).getD i.val 0 = ⌊(D : ℝ) * α i⌋ := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, hα_len]; exact i.isLt),
      List.getElem_map]
    dsimp only [α_raw]
    rw [List.getElem_map, List.getElem_range, dite_eq_left i.isLt, hdec_enc, Fin.eta]
  have hβ_get (j : Fin N) : (β_raw.map decodeSigned).getD j.val 0 = ⌊(D : ℝ) * β j⌋ := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, hβ_len]; exact j.isLt),
      List.getElem_map]
    dsimp only [β_raw]
    rw [List.getElem_map, List.getElem_range, dite_eq_left j.isLt, hdec_enc, Fin.eta]
  have hlist_sum_fin (f : ℕ → ℕ) : ((List.range N).map f).sum = ∑ k : Fin N, f k.val := by
    have hfn : (List.range N).map f = List.ofFn fun k : Fin N => f k.val := by
      apply List.ext_getElem (by simp); intro k hk _; simp
    rw [hfn, List.sum_ofFn]
  have hdual_floor (v : ℝ) (hv : |v| ≤ 2 * (N : ℝ)) : ⌊(D : ℝ) * v⌋.natAbs ≤ 3 * N * D := by
    have hlo : -((3 * N * D : ℕ) : ℝ) ≤ (⌊(D : ℝ) * v⌋ : ℝ) := by
      have h1 := Int.lt_floor_add_one ((D : ℝ) * v)
      have h2 : -(2 * (N : ℝ)) * (D : ℝ) ≤ (D : ℝ) * v := by
        have := (abs_le.mp hv).1; nlinarith
      have hND : (1 : ℝ) ≤ (N : ℝ) * (D : ℝ) := by
        have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
        nlinarith
      push_cast; linarith
    have hhi : (⌊(D : ℝ) * v⌋ : ℝ) ≤ ((3 * N * D : ℕ) : ℝ) := by
      have h1 := Int.floor_le ((D : ℝ) * v)
      have h2 : (D : ℝ) * v ≤ (2 * (N : ℝ)) * (D : ℝ) := by
        have := (abs_le.mp hv).2; nlinarith
      have hND : (0 : ℝ) ≤ (N : ℝ) * (D : ℝ) := by positivity
      push_cast; linarith
    have hloZ : -((3 * N * D : ℕ) : ℤ) ≤ ⌊(D : ℝ) * v⌋ := by
      have : ((-((3 * N * D : ℕ) : ℤ) : ℤ) : ℝ) ≤ (⌊(D : ℝ) * v⌋ : ℝ) := by
        push_cast at hlo ⊢; exact hlo
      exact_mod_cast this
    have hhiZ : ⌊(D : ℝ) * v⌋ ≤ ((3 * N * D : ℕ) : ℤ) := by exact_mod_cast hhi
    omega
  rw [dqmaStepCheck_eq_true_iff]
  refine ⟨hP_len, by simp [hα_len], by simp [hβ_len], ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hα_get ⟨i, hi⟩, hβ_get ⟨i, hi⟩]
    exact ⟨hdual_floor _ (by simpa [hNcast] using hα_bd ⟨i, hi⟩),
      hdual_floor _ (by simpa [hNcast] using hβ_bd ⟨i, hi⟩)⟩
  · intro i hi j hj
    rw [hP_get ⟨i, hi⟩ ⟨j, hj⟩, hα_get ⟨i, hi⟩, hβ_get ⟨j, hj⟩]
    refine ⟨?_, ?_⟩
    · exact Nat.floor_le_of_le (by have := hP_le1 ⟨i, hi⟩ ⟨j, hj⟩; nlinarith)
    · cases hs : dqpGateSupp g i j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hP_off ⟨i, hi⟩ ⟨j, hj⟩ hs, mul_zero, Nat.floor_zero]
      · simp only [↓reduceIte]
        have hf := hfeas ⟨i, hi⟩ ⟨j, hj⟩ hs
        have hP_lt : (D : ℝ) * Ptrue.ofLp (⟨i, hi⟩, ⟨j, hj⟩) <
            (⌊(D : ℝ) * Ptrue.ofLp (⟨i, hi⟩, ⟨j, hj⟩)⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hα_lt : (D : ℝ) * α ⟨i, hi⟩ < (⌊(D : ℝ) * α ⟨i, hi⟩⌋ : ℝ) + 1 :=
          Int.lt_floor_add_one _
        have hβ_lt : (D : ℝ) * β ⟨j, hj⟩ < (⌊(D : ℝ) * β ⟨j, hj⟩⌋ : ℝ) + 1 :=
          Int.lt_floor_add_one _
        have hsumR : (0 : ℝ) ≤ ((⌊(D : ℝ) * Ptrue.ofLp (⟨i, hi⟩, ⟨j, hj⟩)⌋₊ : ℤ) +
            ⌊(D : ℝ) * α ⟨i, hi⟩⌋ + ⌊(D : ℝ) * β ⟨j, hj⟩⌋ + 3 : ℤ) := by
          push_cast; nlinarith
        exact_mod_cast hsumR
  · have hfloor_err (i j : Fin N) :
        |(⌊(D : ℝ) * Ptrue.ofLp (i, j)⌋₊ : ℝ) / (D : ℝ) - Ptrue.ofLp (i, j)| ≤ 1 / (D : ℝ) := by
      have hlo : (⌊(D : ℝ) * Ptrue.ofLp (i, j)⌋₊ : ℝ) ≤ (D : ℝ) * Ptrue.ofLp (i, j) :=
        Nat.floor_le (mul_nonneg hDr.le (hP_mem.1 i j).1)
      have hhi := Nat.lt_floor_add_one ((D : ℝ) * Ptrue.ofLp (i, j))
      have h1 : (⌊(D : ℝ) * Ptrue.ofLp (i, j)⌋₊ : ℝ) / (D : ℝ) ≤ Ptrue.ofLp (i, j) :=
        (div_le_iff₀ hDr).mpr (by linarith)
      have h2 : Ptrue.ofLp (i, j) - 1 / (D : ℝ) ≤
          (⌊(D : ℝ) * Ptrue.ofLp (i, j)⌋₊ : ℝ) / (D : ℝ) := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hDr]; linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact dqmaStepCheck_marg_aux N T P t (by omega) hNpos
      (fun i => ((List.range N).map fun j => P_num.getD (i * N + j) 0).sum)
      (traj_t.map normSqInt)
      (fun i => ‖(stateAt m gs ψ0 t).ofLp ((BitString.equivFin m).symm i)‖ ^ 2)
      (fun i => by
        rw [hlist_sum_fin, ← hρ_diag i]
        have hrow_i : (ρ i i).re = ∑ j : Fin N, Ptrue.ofLp (i, j) := (hP_mem.2.1 i).symm
        rw [hrow_i, Nat.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _j : Fin N, (1 / (D : ℝ)) := Finset.sum_le_sum fun j _ => by
              rw [hP_get i j]; exact hfloor_err i j
          _ = (N : ℝ) / (D : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                mul_one_div])
      hp0_in
  · have hfloor_err (i j : Fin N) :
        |(⌊(D : ℝ) * Ptrue.ofLp (i, j)⌋₊ : ℝ) / (D : ℝ) - Ptrue.ofLp (i, j)| ≤ 1 / (D : ℝ) := by
      have hlo : (⌊(D : ℝ) * Ptrue.ofLp (i, j)⌋₊ : ℝ) ≤ (D : ℝ) * Ptrue.ofLp (i, j) :=
        Nat.floor_le (mul_nonneg hDr.le (hP_mem.1 i j).1)
      have hhi := Nat.lt_floor_add_one ((D : ℝ) * Ptrue.ofLp (i, j))
      have h1 : (⌊(D : ℝ) * Ptrue.ofLp (i, j)⌋₊ : ℝ) / (D : ℝ) ≤ Ptrue.ofLp (i, j) :=
        (div_le_iff₀ hDr).mpr (by linarith)
      have h2 : Ptrue.ofLp (i, j) - 1 / (D : ℝ) ≤
          (⌊(D : ℝ) * Ptrue.ofLp (i, j)⌋₊ : ℝ) / (D : ℝ) := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hDr]; linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hq_diag (j : Fin N) :
        (((g.unitary m : Matrix (Fin N) (Fin N) ℂ) * ρ *
          (g.unitary m : Matrix (Fin N) (Fin N) ℂ)ᴴ) j j).re =
          ‖(stateAt m gs ψ0 (t + 1)).ofLp ((BitString.equivFin m).symm j)‖ ^ 2 := by
      rw [pureDensity_conj_eq, show g.eval m (stateAt m gs ψ0 t) =
        stateAt m gs ψ0 (t + 1) by
          simp only [stateAt_succ, List.getElem?_eq_getElem (by omega : t < gs.length), g],
        pureDensity_diag_re]
    exact dqmaStepCheck_marg_aux N T P (t + 1) (by omega) hNpos
      (fun j => ((List.range N).map fun i => P_num.getD (i * N + j) 0).sum)
      (traj_t1.map normSqInt)
      (fun j => ‖(stateAt m gs ψ0 (t + 1)).ofLp ((BitString.equivFin m).symm j)‖ ^ 2)
      (fun j => by
        rw [hlist_sum_fin, ← hq_diag j]
        have hcol_j : (((g.unitary m : Matrix (Fin N) (Fin N) ℂ) * ρ *
            (g.unitary m : Matrix (Fin N) (Fin N) ℂ)ᴴ) j j).re =
            ∑ i : Fin N, Ptrue.ofLp (i, j) := (hP_mem.2.2 j).symm
        rw [hcol_j, Nat.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _i : Fin N, (1 / (D : ℝ)) := Finset.sum_le_sum fun i _ => by
              rw [hP_get i j]; exact hfloor_err i j
          _ = (N : ℝ) / (D : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                mul_one_div])
      hp1_in
  · have hq_diag (j : Fin N) :
        (((g.unitary m : Matrix (Fin N) (Fin N) ℂ) * ρ *
          (g.unitary m : Matrix (Fin N) (Fin N) ℂ)ᴴ) j j).re =
          ‖(stateAt m gs ψ0 (t + 1)).ofLp ((BitString.equivFin m).symm j)‖ ^ 2 := by
      rw [pureDensity_conj_eq, show g.eval m (stateAt m gs ψ0 t) =
        stateAt m gs ψ0 (t + 1) by
          simp only [stateAt_succ, List.getElem?_eq_getElem (by omega : t < gs.length), g],
        pureDensity_diag_re]
    have hgap0' : (∑ i : Fin N, ∑ j : Fin N, Ptrue.ofLp (i, j) ^ 2) +
        (∑ i : Fin N, α i * ‖(stateAt m gs ψ0 t).ofLp ((BitString.equivFin m).symm i)‖ ^ 2) +
        (∑ j : Fin N, β j * ‖(stateAt m gs ψ0 (t + 1)).ofLp ((BitString.equivFin m).symm j)‖ ^ 2) =
        0 := by
      simpa only [← hρ_diag, ← hq_diag] using hgap0
    exact dqmaStepCheck_gap_aux N T P t ht hNpos P_num (α_raw.map decodeSigned)
      (β_raw.map decodeSigned) (traj_t.map normSqInt) (traj_t1.map normSqInt)
      (fun p => Ptrue.ofLp p) α β
      (fun i => ‖(stateAt m gs ψ0 t).ofLp ((BitString.equivFin m).symm i)‖ ^ 2)
      (fun j => ‖(stateAt m gs ψ0 (t + 1)).ofLp ((BitString.equivFin m).symm j)‖ ^ 2)
      (fun i j => (hP_mem.1 i j).1) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
      hP_get hα_get hβ_get
      (fun i => hdual_floor (α i) (by simpa [hNcast] using hα_bd i))
      (fun j => hdual_floor (β j) (by simpa [hNcast] using hβ_bd j))
      hgap0' hp0_in hp1_in

private theorem dqmaPaddedCheck_complete (V : DQPVerifier) (x u : List Bool)
    (hunf : unframe u = x)
    (hNpow_le : 2 ^ V.width x.length ≤ u.length)
    (hN2pow_le : 2 ^ V.width x.length * 2 ^ V.width x.length ≤ u.length)
    (hNhpow_le : (2 ^ V.width x.length) ^ ((V.gates x).length + 1) ≤ u.length)
    (hNwpow_le : 2 ^ V.witnessLength x.length ≤ u.length)
    (φ : Qubits (V.witnessLength x.length)) (hφ_unit : ‖φ‖ = 1)
    (hφ_acc : (2 / 3 : ℝ) ≤ V.acceptProb T_flow x φ) :
    ∃ b : DQMAWitness, dqmaPaddedCheck V (u, b) = true := by
  let w := V.witnessLength x.length
  let m := V.width x.length
  let gs := V.gates x
  let T := gs.length
  let P := 6 * m + 4 * T + 40
  let P_div := m * (T + 1) + 10
  let N := 2 ^ m
  let D : ℕ := 2 ^ P
  have hD_pos : 0 < D := Nat.pow_pos (by norm_num)
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hDcast : (D : ℝ) = (2 : ℝ) ^ P := by simp only [D, Nat.cast_pow, Nat.cast_ofNat]
  have hNcast : (N : ℝ) = (2 : ℝ) ^ m := by simp only [N, Nat.cast_pow, Nat.cast_ofNat]
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by rw [hNcast]; exact one_le_pow₀ (by norm_num)
  let rNat : ℕ := Nat.sqrt (D * D / 2)
  have hcert : checkInvSqrt2Cert D rNat = true := checkInvSqrt2Cert_complete hD_pos
  have ⟨_, hr0, hr1, hr_err⟩ := checkInvSqrt2Cert_sound hcert
  let encodeInt (z : ℤ) : Bool × ℕ := (decide (z < 0), z.natAbs)
  have hdec_enc (z : ℤ) : decodeSigned (encodeInt z) = z := by
    cases z with
    | ofNat n => simp [decodeSigned_eq, encodeInt]
    | negSucc n => simp [decodeSigned_eq, encodeInt]; omega
  let rawVec : List ((Bool × ℕ) × (Bool × ℕ)) :=
    (List.range (2 ^ w)).map fun y =>
      if hy : y < 2 ^ w then
        let amp := φ.ofLp ((BitString.equivFin w).symm ⟨y, hy⟩)
        (encodeInt ⌊(D : ℝ) * amp.re⌋, encodeInt ⌊(D : ℝ) * amp.im⌋)
      else ((false, 0), (false, 0))
  let φVec := rawVec.map decodeIntPair
  let v0 := initStateVec N (2 ^ w) φVec
  let ψ0 := witnessInitState (anc := V.ancillaLength x.length) φ
  have hψ0_norm : ‖ψ0‖ = 1 := by rw [norm_witnessInitState, hφ_unit]
  have hgs_wf : ∀ g ∈ gs, g.WellFormed m := V.wellFormed x
  let steps : List DQMAStepWitness := (List.range T).map (dqmaMkStep m P gs ψ0 hψ0_norm hgs_wf)
  refine ⟨(rNat, rawVec, steps), ?_⟩
  rw [dqmaPaddedCheck_eq_true_of_padded V hunf hNpow_le hN2pow_le hNhpow_le hNwpow_le]
  have hφVec_len : φVec.length = 2 ^ w := by
    simp only [φVec, rawVec, List.length_map, List.length_range]
  have hφVec_get (y : Fin w → Bool) :
      φVec.getD (BitString.equivFin w y).val (0, 0) =
        (⌊(D : ℝ) * (φ.ofLp y).re⌋, ⌊(D : ℝ) * (φ.ofLp y).im⌋) := by
    have hlt := (BitString.equivFin w y).isLt
    rw [List.getD_eq_getElem _ _ (by rw [hφVec_len]; exact hlt)]
    simp only [φVec, rawVec, List.getElem_map, List.getElem_range, hlt, ↓reduceDIte,
      decodeIntPair_eq, hdec_enc, Fin.eta, Equiv.symm_apply_apply]
  set φ_approx := intVecToQubits w (D : ℝ) φVec
  have hcoord_err (y : Fin w → Bool) : ‖(φ - φ_approx).ofLp y‖ ^ 2 ≤ 2 / (D : ℝ) ^ 2 := by
    simp only [PiLp.sub_apply, φ_approx, intVecToQubits_apply, hφVec_get y]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      ← Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, mul_one, add_zero, zero_add, sub_zero]
    have hre_lo : (0 : ℝ) ≤ (φ.ofLp y).re - (⌊(D : ℝ) * (φ.ofLp y).re⌋ : ℝ) / (D : ℝ) := by
      have := Int.floor_le ((D : ℝ) * (φ.ofLp y).re); rw [sub_nonneg, div_le_iff₀ hDr]; linarith
    have hre_hi : (φ.ofLp y).re - (⌊(D : ℝ) * (φ.ofLp y).re⌋ : ℝ) / (D : ℝ) ≤ 1 / (D : ℝ) := by
      have := Int.lt_floor_add_one ((D : ℝ) * (φ.ofLp y).re)
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hDr]; linarith
    have him_lo : (0 : ℝ) ≤ (φ.ofLp y).im - (⌊(D : ℝ) * (φ.ofLp y).im⌋ : ℝ) / (D : ℝ) := by
      have := Int.floor_le ((D : ℝ) * (φ.ofLp y).im); rw [sub_nonneg, div_le_iff₀ hDr]; linarith
    have him_hi : (φ.ofLp y).im - (⌊(D : ℝ) * (φ.ofLp y).im⌋ : ℝ) / (D : ℝ) ≤ 1 / (D : ℝ) := by
      have := Int.lt_floor_add_one ((D : ℝ) * (φ.ofLp y).im)
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hDr]; linarith
    have h1 := pow_le_pow_left₀ hre_lo hre_hi 2
    have h2 := pow_le_pow_left₀ him_lo him_hi 2
    have hsq : (1 / (D : ℝ)) ^ 2 = 1 / (D : ℝ) ^ 2 := by ring
    have h2sq : 1 / (D : ℝ) ^ 2 + 1 / (D : ℝ) ^ 2 = 2 / (D : ℝ) ^ 2 := by ring
    simp only [← sq]
    linarith only [h1, h2, hsq, h2sq]
  have hφ_close_w : ‖φ - φ_approx‖ ≤ 2 * (2 : ℝ) ^ w / (D : ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ y : Fin w → Bool, ‖(φ - φ_approx).ofLp y‖ ^ 2
        ≤ ∑ _y : Fin w → Bool, 2 / (D : ℝ) ^ 2 := Finset.sum_le_sum fun y _ => hcoord_err y
      _ = (2 : ℝ) ^ w * (2 / (D : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
      _ ≤ (2 * (2 : ℝ) ^ w / (D : ℝ)) ^ 2 := by
          have h2w : (1 : ℝ) ≤ (2 : ℝ) ^ w := one_le_pow₀ (by norm_num)
          rw [div_pow, mul_div_assoc']; gcongr; nlinarith only [h2w]
  have h2w_le : (2 : ℝ) ^ w ≤ (2 : ℝ) ^ m :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
  have hφ_close_m : ‖φ - φ_approx‖ ≤ 8 * (2 : ℝ) ^ m / (D : ℝ) :=
    hφ_close_w.trans (by gcongr; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ w by positivity])
  have hcoordsOk : (φVec.all fun z =>
      decide (z.1.natAbs ≤ 2 * D ∧ z.2.natAbs ≤ 2 * D)) = true := by
    rw [List.all_eq_true]; intro z hz; simp only [decide_eq_true_eq]
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
    obtain ⟨y, hyr, rfl⟩ := List.mem_map.mp he
    rw [List.mem_range] at hyr
    simp only [hyr, ↓reduceDIte, decodeIntPair_eq, hdec_enc]
    set amp := φ.ofLp ((BitString.equivFin w).symm ⟨y, hyr⟩)
    have hamp_le : ‖amp‖ ≤ 1 := by
      have h1 : ‖amp‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.single_le_sum (f := fun i : Fin w → Bool => ‖φ.ofLp i‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
      rw [hφ_unit, one_pow] at h1
      exact le_of_sq_le_sq (by simpa using h1) (by norm_num)
    have hfb (r : ℝ) (hr : |r| ≤ 1) : ⌊(D : ℝ) * r⌋.natAbs ≤ 2 * D := by
      have h1 : -(D : ℝ) - 1 < (⌊(D : ℝ) * r⌋ : ℝ) := by
        have := Int.lt_floor_add_one ((D : ℝ) * r)
        have : -(D : ℝ) ≤ (D : ℝ) * r := by
          calc -(D : ℝ) = (D : ℝ) * (-1) := by ring
            _ ≤ (D : ℝ) * r := mul_le_mul_of_nonneg_left (abs_le.mp hr).1 hDr.le
        linarith
      have h2 : (⌊(D : ℝ) * r⌋ : ℝ) ≤ (D : ℝ) := by
        have := Int.floor_le ((D : ℝ) * r)
        have : (D : ℝ) * r ≤ (D : ℝ) := by
          calc (D : ℝ) * r ≤ (D : ℝ) * 1 := mul_le_mul_of_nonneg_left (abs_le.mp hr).2 hDr.le
            _ = (D : ℝ) := mul_one _
        linarith
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
      have hloZ : -((2 * D : ℕ) : ℤ) ≤ ⌊(D : ℝ) * r⌋ := by
        have : ((-((2 * D : ℕ) : ℤ) : ℤ) : ℝ) ≤ (⌊(D : ℝ) * r⌋ : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have hhiZ : ⌊(D : ℝ) * r⌋ ≤ ((2 * D : ℕ) : ℤ) := by
        have : (⌊(D : ℝ) * r⌋ : ℝ) ≤ (((2 * D : ℕ) : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    exact ⟨hfb amp.re ((Complex.abs_re_le_norm amp).trans hamp_le),
      hfb amp.im ((Complex.abs_im_le_norm amp).trans hamp_le)⟩
  have hN0_eq : ‖φ_approx‖ ^ 2 = ((φVec.map normSqInt).sum : ℝ) / (D : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : (∑ y : Fin w → Bool, ‖φ_approx.ofLp y‖ ^ 2) =
        ∑ i : Fin (2 ^ w), (normSqInt (φVec.getD i.val (0, 0)) : ℝ) / (D : ℝ) ^ 2 :=
      Fintype.sum_equiv (BitString.equivFin w) _ _ fun y => by
        dsimp only [φ_approx]; rw [intVecToQubits_apply]
        exact (normSqInt_eq_norm_sq _ hDr).symm
    rw [h1, ← Finset.sum_div]
    refine congrArg (· / (D : ℝ) ^ 2) ?_
    have hfn : φVec.map normSqInt =
        List.ofFn fun i : Fin (2 ^ w) => normSqInt (φVec.getD i.val (0, 0)) := by
      apply List.ext_getElem (by simp [hφVec_len])
      intro i hi _
      simp only [List.length_map, hφVec_len] at hi
      simp only [List.getElem_map, List.getElem_ofFn,
        List.getD_eq_getElem _ _ (by omega : i < φVec.length)]
    have hsum : (φVec.map normSqInt).sum =
        ∑ i : Fin (2 ^ w), normSqInt (φVec.getD i.val (0, 0)) := by rw [hfn, List.sum_ofFn]
    exact_mod_cast hsum.symm
  have hnormOk : (decide ((φVec.map normSqInt).sum ≤ D * D + 8 * 2 ^ w * D) &&
      decide (D * D ≤ (φVec.map normSqInt).sum + 8 * 2 ^ w * D)) = true := by
    have hhalf : 8 * (2 : ℝ) ^ m / (D : ℝ) ≤ 1 / 2 := by
      rw [hDcast, div_le_div_iff₀ (by positivity) (by norm_num)]
      have h16 : (16 : ℝ) * (2 : ℝ) ^ m = (2 : ℝ) ^ (m + 4) := by rw [pow_add]; ring
      have hpow : (2 : ℝ) ^ (m + 4) ≤ (2 : ℝ) ^ P :=
        pow_le_pow_right₀ (by norm_num) (by dsimp only [P]; omega)
      linarith
    have hdiff_le : |‖φ_approx‖ - 1| ≤ 2 * (2 : ℝ) ^ w / (D : ℝ) := by
      rw [← hφ_unit, abs_sub_comm]
      exact (abs_norm_sub_norm_le φ φ_approx).trans hφ_close_w
    have hnorm_hi : ‖φ_approx‖ ≤ 3 / 2 := by
      have := (abs_le.mp hdiff_le).2
      have : 2 * (2 : ℝ) ^ w / (D : ℝ) ≤ 8 * (2 : ℝ) ^ m / (D : ℝ) := by
        gcongr; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ w by positivity]
      linarith
    have hsq_diff : |‖φ_approx‖ ^ 2 - 1| ≤ 8 * (2 : ℝ) ^ w / (D : ℝ) := by
      have hpos_add : (0 : ℝ) < ‖φ_approx‖ + 1 := by positivity
      rw [show ‖φ_approx‖ ^ 2 - 1 = (‖φ_approx‖ - 1) * (‖φ_approx‖ + 1) by ring,
        abs_mul, abs_of_pos hpos_add]
      calc |‖φ_approx‖ - 1| * (‖φ_approx‖ + 1)
          ≤ (2 * (2 : ℝ) ^ w / (D : ℝ)) * (5 / 2) :=
            mul_le_mul hdiff_le (by linarith) hpos_add.le (by positivity)
        _ ≤ 8 * (2 : ℝ) ^ w / (D : ℝ) := by
            have hpos : (0 : ℝ) < (2 : ℝ) ^ w / (D : ℝ) := by positivity
            have h5 : 2 * (2 : ℝ) ^ w / (D : ℝ) * (5 / 2) = 5 * ((2 : ℝ) ^ w / (D : ℝ)) := by ring
            have h8 : 8 * (2 : ℝ) ^ w / (D : ℝ) = 8 * ((2 : ℝ) ^ w / (D : ℝ)) := by ring
            linarith only [hpos, h5, h8]
    rw [hN0_eq, div_sub_one (sq_pos_of_pos hDr).ne', abs_div,
      abs_of_pos (sq_pos_of_pos hDr), div_le_iff₀ (sq_pos_of_pos hDr)] at hsq_diff
    have hmul_eq : 8 * (2 : ℝ) ^ w / (D : ℝ) * (D : ℝ) ^ 2 = 8 * (2 : ℝ) ^ w * (D : ℝ) := by
      rw [sq, ← mul_assoc, div_mul_cancel₀ _ hDr.ne']
    rw [hmul_eq, abs_le] at hsq_diff
    have hDsq : (D : ℝ) * (D : ℝ) = (D : ℝ) ^ 2 := (sq _).symm
    have h1 : (φVec.map normSqInt).sum ≤ D * D + 8 * 2 ^ w * D := by
      have : ((φVec.map normSqInt).sum : ℝ) ≤ ((D * D + 8 * 2 ^ w * D : ℕ) : ℝ) := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [hDsq]; linarith [hsq_diff.2]
      exact_mod_cast this
    have h2 : D * D ≤ (φVec.map normSqInt).sum + 8 * 2 ^ w * D := by
      have : ((D * D : ℕ) : ℝ) ≤ (((φVec.map normSqInt).sum + 8 * 2 ^ w * D : ℕ) : ℝ) := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [hDsq]; linarith [hsq_diff.1]
      exact_mod_cast this
    simp [h1, h2]
  have hrawLen : rawVec.length = 2 ^ w := by
    dsimp only [rawVec]; rw [List.length_map, List.length_range]
  have hstepsLen : steps.length = T := by
    dsimp only [steps]; rw [List.length_map, List.length_range]
  set traj := simDQPTrajectory N (D : ℤ) (rNat : ℤ) gs v0
  have ⟨_, htraj_spec⟩ := simDQPTrajectory_spec hD_pos (rNat : ℤ) gs hgs_wf v0
  let ψ0' := witnessInitState (anc := V.ancillaLength x.length) φ_approx
  have hv0_eq : intVecToQubits m (D : ℝ) v0 = ψ0' := intVecToQubits_initStateVec hDr φVec
  have hψ0_diff : ‖ψ0' - ψ0‖ ≤ 8 * (N : ℝ) / (D : ℝ) := by
    rw [norm_sub_rev]
    have hlin : ψ0 - ψ0' = witnessInitState (anc :=
      V.ancillaLength x.length) (φ - φ_approx) := by
      dsimp only [ψ0, ψ0']
      rw [witnessInitState_eq, witnessInitState_eq, witnessInitState_eq, map_sub]
    rw [hlin, norm_witnessInitState, hNcast]; exact hφ_close_m
  have hp_l1 (t : ℕ) (ht : t ≤ T) :
      (∑ i : Fin N,
        |(((traj.getD t []).map normSqInt).getD i.val 0 : ℝ) / ((D : ℝ) ^ (t + 1)) ^ 2 -
          ‖(stateAt m gs ψ0 t).ofLp ((BitString.equivFin m).symm i)‖ ^ 2|) ≤
        3 * (8 * (N : ℝ) + 2 * (t : ℝ)) / (D : ℝ) := by
    have htr := htraj_spec t ht
    rw [hv0_eq] at htr
    simp only [Int.cast_natCast] at htr
    have hrew (i : Fin N) :
        (((traj.getD t []).map normSqInt).getD i.val 0 : ℝ) / ((D : ℝ) ^ (t + 1)) ^ 2 =
          ‖(stateAtApprox m ((rNat : ℝ) / D) gs ψ0' t).ofLp
            ((BitString.equivFin m).symm i)‖ ^ 2 := by
      rw [← htr]
      have hS : (0 : ℝ) < (D : ℝ) ^ (t + 1) := pow_pos hDr _
      have hget : ((traj.getD t []).map normSqInt).getD i.val 0 =
          normSqInt ((traj.getD t []).getD i.val (0, 0)) := by
        by_cases hi : i.val < (traj.getD t []).length
        · rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map,
            List.getD_eq_getElem _ _ hi]
        · rw [List.getD_eq_default _ _ (by rw [List.length_map]; exact Nat.le_of_not_lt hi),
            List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
          rfl
      rw [hget, intVecToQubits_apply, Equiv.apply_symm_apply]
      exact normSqInt_eq_norm_sq _ hS
    simp_rw [hrew]
    have hst := norm_stateAtApprox_sub_le hr0 hr1 gs hgs_wf ψ0 ψ0' t
    rw [hψ0_norm, mul_one] at hst
    have hdist : ‖stateAtApprox m ((rNat : ℝ) / D) gs ψ0' t - stateAt m gs ψ0 t‖ ≤
        (8 * (N : ℝ) + 2 * (t : ℝ)) / (D : ℝ) := by
      have hr2 : 2 * (t : ℝ) * ((Real.sqrt 2)⁻¹ - (rNat : ℝ) / D) ≤
          2 * (t : ℝ) * (1 / (D : ℝ)) := mul_le_mul_of_nonneg_left hr_err (by positivity)
      calc _ ≤ 8 * (N : ℝ) / (D : ℝ) + 2 * (t : ℝ) * (1 / (D : ℝ)) := by linarith
        _ = (8 * (N : ℝ) + 2 * (t : ℝ)) / (D : ℝ) := by ring
    have hnorm_t : ‖stateAt m gs ψ0 t‖ = 1 := by rw [norm_stateAt, hψ0_norm]
    have hnorm_ap : ‖stateAtApprox m ((rNat : ℝ) / D) gs ψ0' t‖ ≤ 2 := by
      have h1 := (abs_le.mp (abs_norm_sub_norm_le
        (stateAtApprox m ((rNat : ℝ) / D) gs ψ0' t) (stateAt m gs ψ0 t))).2
      have h2 : (8 * (N : ℝ) + 2 * (t : ℝ)) / (D : ℝ) ≤ 1 := by
        have htT : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
        calc (8 * (N : ℝ) + 2 * (t : ℝ)) / (D : ℝ)
            ≤ (8 * (N : ℝ) + 2 * (T : ℝ)) / (D : ℝ) := by gcongr
          _ ≤ 1 := by
              rw [div_le_one hDr, hDcast, hNcast]
              have h1 : 8 * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 3) := by
                rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add, add_comm]
              have h2 : 2 * (T : ℝ) ≤ (2 : ℝ) ^ (T + 2) := by
                have hnat : 2 * T ≤ 2 ^ (T + 2) := by
                  have := Nat.lt_two_pow_self (n := T)
                  rw [pow_add]; omega
                exact_mod_cast hnat
              have h3 : (2 : ℝ) ^ (m + 3) ≤ (2 : ℝ) ^ (P - 1) :=
                pow_le_pow_right₀ (by norm_num) (by dsimp only [P]; omega)
              have h4 : (2 : ℝ) ^ (T + 2) ≤ (2 : ℝ) ^ (P - 1) :=
                pow_le_pow_right₀ (by norm_num) (by dsimp only [P]; omega)
              have h5 : (2 : ℝ) ^ (P - 1) + (2 : ℝ) ^ (P - 1) = (2 : ℝ) ^ P := by
                have : P = (P - 1) + 1 := by dsimp only [P]; omega
                conv_rhs => rw [this, pow_succ]
                ring
              linarith only [h1, h2, h3, h4, h5]
      linarith
    calc _ ≤ ‖stateAtApprox m ((rNat : ℝ) / D) gs ψ0' t - stateAt m gs ψ0 t‖ *
          (‖stateAtApprox m ((rNat : ℝ) / D) gs ψ0' t‖ + ‖stateAt m gs ψ0 t‖) :=
        l1_normSq_sub_le _ _
      _ ≤ ((8 * (N : ℝ) + 2 * (t : ℝ)) / (D : ℝ)) * (2 + 1) :=
        mul_le_mul hdist (by linarith) (by positivity) (by positivity)
      _ = 3 * (8 * (N : ℝ) + 2 * (t : ℝ)) / (D : ℝ) := by ring
  have hstOk : (List.range T).all (fun t =>
      dqmaStepCheck N T P t (gs.getD t (.not 0)) (traj.getD t []) (traj.getD (t + 1) [])
        (steps.getD t ([], [], []))) = true := by
    rw [List.all_eq_true]; intro t ht_mem
    have ht : t < T := List.mem_range.mp ht_mem
    rw [List.getD_eq_getElem gs _ ht,
      List.getD_eq_getElem steps _ (by rw [hstepsLen]; exact ht)]
    simp only [steps, List.getElem_map, List.getElem_range]
    exact dqmaStepCheck_of_flow m T P t ht gs rfl ψ0 hψ0_norm hgs_wf
      (traj.getD t []) (traj.getD (t + 1) []) (hp_l1 t (by omega)) (hp_l1 (t + 1) (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnormOk
  simp only [List.all_eq_true, decide_eq_true_eq] at hcoordsOk
  refine ⟨hcert, hrawLen, hcoordsOk, hnormOk.1, hnormOk.2, hstepsLen, hstOk, ?_⟩
  have hφ_close_m' : ‖φ - intVecToQubits w ((2 : ℝ) ^ P) φVec‖ ≤
      8 * (2 : ℝ) ^ m / (2 : ℝ) ^ P := by
    dsimp only [φ_approx] at hφ_close_m; rwa [hDcast] at hφ_close_m
  have hdiff := dqmaPaddedCheck_diff_lt V x hcert hstepsLen hstOk φ hφ_unit hφ_close_m'
  have hgt_half : (1 / 2 : ℝ) <
      (((List.range (N ^ (T + 1))).map fun idx =>
        dqmaHistoryTerm V.accept x m N T P P_div (v0.map normSqInt)
          (steps.map Prod.fst) ((steps.map Prod.fst).map (flatRowSums N)) idx).sum : ℝ) /
        (2 ^ P_div : ℝ) := by
    linarith [(abs_lt.mp hdiff).2]
  have hcast : ((2 ^ P_div : ℕ) : ℝ) ≤
      ((2 * ((List.range (N ^ (T + 1))).map fun idx =>
        dqmaHistoryTerm V.accept x m N T P P_div (v0.map normSqInt)
          (steps.map Prod.fst) ((steps.map Prod.fst).map (flatRowSums N)) idx).sum : ℕ) : ℝ)
            := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)] at hgt_half
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  exact_mod_cast hcast

/-- **Theorem (`DQMA ⊆ NEXP`)**: every language in `DQMA_std` belongs to `NEXP encBits`. -/
theorem DQMA_subset_NEXP : DQMA_std ⊆ NEXP encBits := by
  intro L hL
  obtain ⟨V, hV_all⟩ := hL
  have hV := hV_all T_flow isValidHiddenVariableTheory_T_flow
  obtain ⟨bW, hbW_poly, hW_le⟩ := V.computableInPolyTime_witnessLength.polyBounded_length
  obtain ⟨kW, dW, hbW⟩ := Cslib.polynomiallyBounded_iff_le.mp hbW_poly
  have hW : ∀ n, (encUnary (V.witnessLength n)).length ≤ kW * (n + 1) ^ dW :=
    fun n => (hW_le n).trans (by simpa [encUnary_apply] using hbW (encUnary n).length)
  obtain ⟨bA, hbA_poly, hA_le⟩ := V.computableInPolyTime_ancillaLength.polyBounded_length
  obtain ⟨kA, dA, hbA⟩ := Cslib.polynomiallyBounded_iff_le.mp hbA_poly
  have hA : ∀ n, (encUnary (V.ancillaLength n)).length ≤ kA * (n + 1) ^ dA :=
    fun n => (hA_le n).trans (by simpa [encUnary_apply] using hbA (encUnary n).length)
  obtain ⟨bG, hbG_poly, hG_le⟩ := V.computableInPolyTime_gates.polyBounded_length
  obtain ⟨kG, dG, hbG⟩ := Cslib.polynomiallyBounded_iff_le.mp hbG_poly
  have hG : ∀ x : List Bool, (encList encDQPGate (V.gates x)).length ≤ kG * (x.length + 1) ^ dG :=
    fun x => (hG_le x).trans (by simpa [encBits_apply] using hbG (encBits x).length)
  let mBound (n : ℕ) : ℕ := kW * (n + 1) ^ dW + kA * (n + 1) ^ dA
  let TBound (n : ℕ) : ℕ := kG * (n + 1) ^ dG
  let f (n : ℕ) : ℕ := n + (mBound n + 1) * (TBound n + 2) + 1
  have hmBound_pt : ComputableInPolyTime mBound encUnary encUnary :=
    unary_add' (unary_mul' (const kW) ((unary_pow dW).comp (unary_add' id' (const 1))))
      (unary_mul' (const kA) ((unary_pow dA).comp (unary_add' id' (const 1))))
  have hTBound_pt : ComputableInPolyTime TBound encUnary encUnary :=
    unary_mul' (const kG) ((unary_pow dG).comp (unary_add' id' (const 1)))
  have hf_pt : ComputableInPolyTime f encUnary encUnary :=
    unary_add' (unary_add' id' (unary_mul' (unary_add' hmBound_pt (const 1))
      (unary_add' hTBound_pt (const 2)))) (const 1)
  have hf_ge (n : ℕ) : n ≤ f n := by dsimp only [f]; omega
  let B : Set (List Bool) := {u : List Bool | ∃ b : DQMAWitness, dqmaPaddedCheck V (u, b) = true}
  have hP_pt : ComputableInPolyTime
      (fun u : List Bool => 6 * V.width (unframe u).length +
        4 * (V.gates (unframe u)).length + 40) encBits encUnary := by
    have hx : ComputableInPolyTime Turing.MultiTapeTM.unframe encBits encBits :=
      ComputableInPolyTime.unframe
    have hn := length_bits.comp hx
    have hm := unary_add' (V.computableInPolyTime_witnessLength.comp hn)
      (V.computableInPolyTime_ancillaLength.comp hn)
    have hT := (length_list encDQPGate).comp (V.computableInPolyTime_gates.comp hx)
    exact unary_add' (unary_add' (unary_mul' (const 6) hm) (unary_mul' (const 4) hT)) (const 40)
  obtain ⟨bP, hbP_poly, hP_le_b⟩ := hP_pt.polyBounded_length
  obtain ⟨cP, dP, hbP⟩ := Cslib.polynomiallyBounded_iff_le.mp hbP_poly
  have hP_poly : ∀ u : List Bool,
      (encUnary (6 * V.width (unframe u).length + 4 * (V.gates (unframe u)).length + 40)).length ≤
        cP * (u.length + 1) ^ dP :=
    fun u => (hP_le_b u).trans (by simpa [encBits_apply] using hbP (encBits u).length)
  let witnessPoly : Polynomial ℕ :=
    Polynomial.C (400 * (cP + 1) ^ 2 + 1000) * (Polynomial.X + 1) ^ (2 * dP + 4)
  have hB_NP : B ∈ NP encBits := by
    refine mem_NP_of_check (p := witnessPoly) dqmaWitnessDecoder
      (computableInPolyTime_dqmaPaddedCheck V) (fun u b hb => ⟨b, hb⟩) ?_
    intro u ⟨b, hb⟩
    refine ⟨b, hb, ?_⟩
    have heval : witnessPoly.eval (encBits u).length =
        (400 * (cP + 1) ^ 2 + 1000) * (u.length + 1) ^ (2 * dP + 4) := by
      simp [witnessPoly, encBits]
    rw [heval]
    set x := unframe u
    set w := V.witnessLength x.length
    set m := V.width x.length
    set gs := V.gates x
    set T := gs.length
    set P := 6 * m + 4 * T + 40
    set D := 2 ^ P
    have hP_le : P ≤ cP * (u.length + 1) ^ dP := by
      have h1 := hP_poly u
      simp only [encUnary_apply, List.length_replicate] at h1
      exact h1
    have hT_le_P : T ≤ P := by omega
    obtain ⟨hN_le, hN2_le, _hNh_le, hcert, hraw_len, hcoords, hsteps_len, hstepsOk⟩ :=
      dqmaPaddedCheck_true_bounds V hb
    change 2 ^ m ≤ u.length at hN_le
    change 2 ^ m * 2 ^ m ≤ u.length at hN2_le
    change b.2.1.length = 2 ^ w at hraw_len
    change b.2.2.length = T at hsteps_len
    change ∀ t < T, dqmaStepCheck (2 ^ m) T P t (gs.getD t (.not 0)) _ _
      (b.2.2.getD t ([], [], [])) = true at hstepsOk
    have hNw_le : 2 ^ w ≤ u.length :=
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)).trans hN_le
    have hr_le : b.1 ≤ D := by
      rw [checkInvSqrt2Cert_eq] at hcert
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
      exact hcert.2
    have hr_len : (encNat b.1).length ≤ P + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le_size hr_le).trans (by rw [Nat.size_pow])
    have hraw_elem (z : (Bool × ℕ) × (Bool × ℕ)) (hz : z ∈ b.2.1) :
        (encPair (encPair encBool encNat) (encPair encBool encNat) z).length ≤ 6 * P + 24 := by
      have hzm := hcoords (decodeIntPair z) (List.mem_map_of_mem hz)
      simp only [decodeIntPair_eq, natAbs_decodeSigned] at hzm
      have hs1 : z.1.2.size ≤ P + 2 := size_le_of_le_two_mul_pow hzm.1
      have hs2 : z.2.2.size ≤ P + 2 := size_le_of_le_two_mul_pow hzm.2
      simp only [encPair_apply, List.length_append, length_frame, encBool_apply,
        List.length_singleton, encNat_apply, Nat.size_eq_bits_len]
      omega
    have hraw_total : (encList (encPair (encPair encBool encNat) (encPair encBool encNat))
          b.2.1).length ≤ u.length * (12 * P + 49) := by
      have h1 := length_encList_le (encPair (encPair encBool encNat) (encPair encBool encNat))
        b.2.1 (b := 6 * P + 24) hraw_elem
      have h2 : b.2.1.length ≤ u.length := by omega
      have h3 : 2 * (6 * P + 24) + 1 = 12 * P + 49 := by omega
      rw [h3] at h1
      exact h1.trans (Nat.mul_le_mul_right _ h2)
    have hstep_elem (st : DQMAStepWitness) (hst : st ∈ b.2.2) :
        (encDQMAStepWitness st).length ≤ u.length * (16 * P + 80) + 10 := by
      obtain ⟨t, ht_lt, rfl⟩ := List.mem_iff_getElem.mp hst
      have hchk := hstepsOk t (by omega)
      rw [List.getD_eq_getElem b.2.2 _ ht_lt, dqmaStepCheck_eq_true_iff] at hchk
      rcases hchk with ⟨hP_len, hα_len, hβ_len, hdualsOk, hentriesOk, _, _, _⟩
      simp only [List.length_map] at hα_len hβ_len
      have hP_el (a : ℕ) (ha : a ∈ b.2.2[t].1) : (encNat a).length ≤ P + 1 := by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
        have hk' : k < 2 ^ m * 2 ^ m := by omega
        have h2m_pos : 0 < 2 ^ m := Nat.pow_pos (by norm_num)
        have hi : k / 2 ^ m < 2 ^ m := (Nat.div_lt_iff_lt_mul h2m_pos).mpr hk'
        have hj : k % 2 ^ m < 2 ^ m := Nat.mod_lt k h2m_pos
        have hcell := hentriesOk _ hi _ hj
        have hidx_eq : k / 2 ^ m * 2 ^ m + k % 2 ^ m = k := by
          rw [mul_comm]; exact Nat.div_add_mod k (2 ^ m)
        rw [hidx_eq, List.getD_eq_getElem _ _ hk] at hcell
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact (Nat.size_le_size hcell.1).trans (by rw [Nat.size_pow])
      have hdual_le (n : ℕ) (hn : n ≤ 3 * 2 ^ m * 2 ^ P) : n.size ≤ 2 * P + 4 :=
        size_le_of_le_three_mul_pow (by omega : m ≤ P) hn
      have hα_el (z : Bool × ℕ) (hz : z ∈ b.2.2[t].2.1) :
          (encPair encBool encNat z).length ≤ 2 * P + 8 := by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
        have hd1 := (hdualsOk i (by omega)).1
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
          natAbs_decodeSigned] at hd1
        have hs := hdual_le _ hd1
        simp only [encPair_apply, List.length_append, length_frame, encBool_apply,
          List.length_singleton, encNat_apply, Nat.size_eq_bits_len]
        omega
      have hβ_el (z : Bool × ℕ) (hz : z ∈ b.2.2[t].2.2) :
          (encPair encBool encNat z).length ≤ 2 * P + 8 := by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
        have hd2 := (hdualsOk i (by omega)).2
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
          natAbs_decodeSigned] at hd2
        have hs := hdual_le _ hd2
        simp only [encPair_apply, List.length_append, length_frame, encBool_apply,
          List.length_singleton, encNat_apply, Nat.size_eq_bits_len]
        omega
      have hP_tot := (length_encList_le encNat _ (b := P + 1) hP_el).trans
        (Nat.mul_le_mul_right _ (by omega : b.2.2[t].1.length ≤ u.length))
      have hα_tot := (length_encList_le _ _ (b := 2 * P + 8) hα_el).trans
        (Nat.mul_le_mul_right _ (by omega : b.2.2[t].2.1.length ≤ u.length))
      have hβ_tot := (length_encList_le _ _ (b := 2 * P + 8) hβ_el).trans
        (Nat.mul_le_mul_right _ (by omega : b.2.2[t].2.2.length ≤ u.length))
      simp only [encDQMAStepWitness_apply, encPair_apply, List.length_append, length_frame]
      have hmul_sum : u.length * (2 * (P + 1) + 1) * 2 +
          (u.length * (2 * (2 * P + 8) + 1) * 2 + u.length * (2 * (2 * P + 8) + 1)) =
          u.length * (16 * P + 57) := by ring
      have hle_step : u.length * (16 * P + 57) ≤ u.length * (16 * P + 80) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have hsteps_tot : (encList encDQMAStepWitness b.2.2).length ≤
        P * (2 * (u.length * (16 * P + 80) + 10) + 1) :=
      (length_encList_le encDQMAStepWitness b.2.2
        (b := u.length * (16 * P + 80) + 10) hstep_elem).trans
        (Nat.mul_le_mul_right _ (by omega : b.2.2.length ≤ P))
    have htotal_enc : (encDQMAWitness b).length ≤
        2 * (P + 1) + 1 + (2 * (u.length * (12 * P + 49)) + 1 +
          P * (2 * (u.length * (16 * P + 80) + 10) + 1)) := by
      simp only [encDQMAWitness_apply, encPair_apply, List.length_append, length_frame]
      omega
    exact htotal_enc.trans (dqmaWitness_enc_poly_le u.length P cP dP hP_le)
  have hpre : (fun x : List Bool => frame x ++ List.replicate (2 ^ f x.length) true) ⁻¹' B = L := by
    ext x
    simp only [Set.mem_preimage, B, Set.mem_ofPred_eq]
    set u := frame x ++ List.replicate (2 ^ f x.length) true
    have hunf : unframe u = x := unframe_frame_append x _
    have huLen_ge : 2 ^ f x.length ≤ u.length := by
      simp only [u, List.length_append, List.length_replicate]; omega
    have hm_le_mB : V.width x.length ≤ mBound x.length := by
      have h1 := hW x.length
      have h2 := hA x.length
      simp only [encUnary_apply, List.length_replicate] at h1 h2
      rw [DQPVerifier.width_eq]; dsimp only [mBound]; omega
    have hT_le_TB : (V.gates x).length ≤ TBound x.length := by
      have h1 := length_le_length_encList encDQPGate (V.gates x)
      have h2 := hG x
      exact h1.trans h2
    have hNpow_le : 2 ^ V.width x.length ≤ u.length := by
      have h1 : V.width x.length ≤ f x.length := by
        dsimp only [f]; nlinarith [hm_le_mB]
      exact (Nat.pow_le_pow_right (by norm_num) h1).trans huLen_ge
    have hN2pow_le : 2 ^ V.width x.length * 2 ^ V.width x.length ≤ u.length := by
      rw [← pow_add]
      have h1 : V.width x.length + V.width x.length ≤ f x.length := by
        dsimp only [f]; nlinarith [hm_le_mB]
      exact (Nat.pow_le_pow_right (by norm_num) h1).trans huLen_ge
    have hNhpow_le : (2 ^ V.width x.length) ^ ((V.gates x).length + 1) ≤ u.length := by
      rw [← pow_mul]
      have h1 : V.width x.length * ((V.gates x).length + 1) ≤ f x.length := by
        dsimp only [f]; nlinarith [hm_le_mB, hT_le_TB]
      exact (Nat.pow_le_pow_right (by norm_num) h1).trans huLen_ge
    have hNwpow_le : 2 ^ V.witnessLength x.length ≤ u.length :=
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)).trans hNpow_le
    constructor
    · rintro ⟨b, hb⟩
      by_contra hxL
      exact dqmaPaddedCheck_sound V x u hunf hNpow_le hN2pow_le hNhpow_le hNwpow_le
        ((hV x).2 hxL) b hb
    · intro hxL
      obtain ⟨φ, hφ_unit, hφ_acc⟩ := (hV x).1 hxL
      exact dqmaPaddedCheck_complete V x u hunf hNpow_le hN2pow_le hNhpow_le hNwpow_le
        φ hφ_unit hφ_acc
  have hmem := preimage_pad_mem_NEXP (α := List Bool) (enc := encBits) hB_NP hf_pt hf_ge
  simpa only [encBits_apply, hpre] using hmem

end Papers.arxiv_2403_02543
