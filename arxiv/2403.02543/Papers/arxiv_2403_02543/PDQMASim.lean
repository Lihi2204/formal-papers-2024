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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.PDQMASimCore
import Papers.arxiv_2403_02543.PDQMASimPoly

/-!
# Proof of `PDQMA ⊆ NEXP`

Combines the analytical error bounds of `PDQMASimCore` and the polynomial-time fixed-point
simulator of `PDQMASimPoly` with exponential padding (`Cslib.Complexity.preimage_pad_mem_NEXP`)
to prove `PDQMA_std ⊆ NEXP encBits`.

## Main results

* `Papers.arxiv_2403_02543.PDQMA_subset_NEXP`: `PDQMA_std ⊆ NEXP encBits`.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.Quantum Cslib.Complexity Cslib.BitString
open Turing.MultiTapeTM ComputableInPolyTime
open Finset Real
open scoped BigOperators

private theorem sim_error_bound_small {m T q P : ℕ} (hP : P = m + T + q + 30) :
    let D : ℝ := (2 : ℝ) ^ P
    let ε : ℝ := 160 / D
    (1 + ε) ^ T ≤ 2 ∧
      8 * (2 : ℝ) ^ m / D ≤ 1 / 2 ∧
      3 * ((2 * q + 1 : ℕ) : ℝ) *
        (8 * (2 : ℝ) ^ m / D + (T : ℝ) * ε * 2 * 2) < 1 / 24 := by
  subst hP
  have h2_30 : (2 : ℝ) ^ 30 = 1073741824 := by norm_num
  have hD_eq : (2 : ℝ) ^ (m + T + q + 30) =
    (2 : ℝ) ^ m * (2 : ℝ) ^ T * (2 : ℝ) ^ q * 1073741824 := by
    rw [pow_add, pow_add, pow_add, h2_30]
  have h2m_ge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have h2T_ge : (1 : ℝ) ≤ (2 : ℝ) ^ T := one_le_pow₀ (by norm_num)
  have h2q_ge : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
  have hT_le : (T : ℝ) ≤ (2 : ℝ) ^ T := by exact_mod_cast Nat.lt_two_pow_self.le
  have h2q1_le : ((2 * q + 1 : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ q := by
    have hq_le : (q : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast Nat.lt_two_pow_self.le
    push_cast; linarith
  have hD_pos : (0 : ℝ) < (2 : ℝ) ^ (m + T + q + 30) := by positivity
  have hmq_ge : (1 : ℝ) ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ q := by nlinarith
  have hTq_ge : (1 : ℝ) ≤ (2 : ℝ) ^ T * (2 : ℝ) ^ q := by nlinarith
  have hT_le_prod : (2 : ℝ) ^ T ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ T * (2 : ℝ) ^ q := by nlinarith
  have hm_le_prod : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ T * (2 : ℝ) ^ q := by nlinarith
  have hTε : (T : ℝ) * (160 / (2 : ℝ) ^ (m + T + q + 30)) ≤ 1 / 4 := by
    rw [mul_div_assoc', div_le_iff₀ hD_pos, hD_eq]
    nlinarith
  have h1pε : (1 + 160 / (2 : ℝ) ^ (m + T + q + 30)) ^ T ≤ 2 := by
    have haux : ∀ k : ℕ, ∀ x : ℝ, 0 ≤ x → (k : ℝ) * x ≤ 1 / 2 →
        (1 + x) ^ k ≤ 1 + 2 * (k : ℝ) * x := by
      intro k x hx
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        have hk' : (k : ℝ) * x ≤ 1 / 2 := by push_cast at hk; nlinarith
        have h1 := ih hk'
        rw [pow_succ]
        have hkx : (2 * (k : ℝ) * x) * x ≤ x := by nlinarith
        push_cast; nlinarith
    have hle := haux T (160 / (2 : ℝ) ^ (m + T + q + 30)) (by positivity) (by linarith)
    linarith
  refine ⟨h1pε, ?_, ?_⟩
  · rw [div_le_iff₀ hD_pos, hD_eq]
    nlinarith
  · have hinner : 8 * (2 : ℝ) ^ m / (2 : ℝ) ^ (m + T + q + 30) +
        (T : ℝ) * (160 / (2 : ℝ) ^ (m + T + q + 30)) * 2 * 2 ≤
        648 * (2 : ℝ) ^ m * (2 : ℝ) ^ T / (2 : ℝ) ^ (m + T + q + 30) := by
      have : 8 * (2 : ℝ) ^ m / (2 : ℝ) ^ (m + T + q + 30) +
          (T : ℝ) * (160 / (2 : ℝ) ^ (m + T + q + 30)) * 2 * 2 =
          (8 * (2 : ℝ) ^ m + 640 * (T : ℝ)) / (2 : ℝ) ^ (m + T + q + 30) := by ring
      rw [this]
      gcongr
      nlinarith
    have hprod : 3 * ((2 * q + 1 : ℕ) : ℝ) *
        (648 * (2 : ℝ) ^ m * (2 : ℝ) ^ T / (2 : ℝ) ^ (m + T + q + 30)) ≤
        9 * (2 : ℝ) ^ q * (648 * (2 : ℝ) ^ m * (2 : ℝ) ^ T / (2 : ℝ) ^ (m + T + q + 30)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hsimp : 9 * (2 : ℝ) ^ q * (648 * (2 : ℝ) ^ m * (2 : ℝ) ^ T / (2 : ℝ) ^ (m + T + q + 30)) =
        5832 / 1073741824 := by
      rw [hD_eq]; field_simp; ring
    have hlt : (5832 / 1073741824 : ℝ) < 1 / 24 := by norm_num
    have h1 := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤
      3 * ((2 * q + 1 : ℕ) : ℝ))
    linarith

private theorem pdqmaPaddedCheck_diff_lt (V : PDQPVerifier) (x : List Bool)
    {cNat sNat : ℕ} {φVec : List (ℤ × ℤ)}
    (hc : checkTrigCert (2 ^ (V.width x.length + (V.gates x).length + V.samples x.length + 30))
      cNat sNat = true)
    (φ : Qubits (V.witnessLength x.length)) (hφ : ‖φ‖ = 1)
    (hφ_close : ‖φ - intVecToQubits (V.witnessLength x.length)
      ((2 : ℝ) ^ (V.width x.length + (V.gates x).length + V.samples x.length + 30)) φVec‖ ≤
      8 * (2 : ℝ) ^ V.width x.length /
        (2 : ℝ) ^ (V.width x.length + (V.gates x).length + V.samples x.length + 30)) :
    let w := V.witnessLength x.length
    let m := V.width x.length
    let q := V.samples x.length
    let gs := V.gates x
    let P := m + gs.length + q + 30
    let P_div := gs.length + 10
    let v0 := initStateVec (2 ^ m) (2 ^ w) φVec
    let D_branch := 2 ^ (P * (1 + countRots gs))
    let totalScaled := ((List.range (2 ^ countMeasures gs)).map fun bIdx =>
      let vFinal := simBranch (2 ^ m) (cNat : ℤ) (sNat : ℤ) bIdx gs v0
      branchScaledFloor V.accept x m (2 ^ m) q ((2 ^ m) ^ q) D_branch P_div vFinal).sum
    |V.acceptProb x φ - (totalScaled : ℝ) / (2 ^ P_div : ℝ)| < 1 / 12 := by
  dsimp only
  let w := V.witnessLength x.length
  let m := V.width x.length
  let q := V.samples x.length
  let gs := V.gates x
  let T := gs.length
  let P := m + T + q + 30
  let P_div := T + 10
  let D : ℕ := 2 ^ P
  let v0 := initStateVec (2 ^ m) (2 ^ w) φVec
  let D_branch := 2 ^ (P * (1 + countRots gs))
  let totalScaled := ((List.range (2 ^ countMeasures gs)).map fun bIdx =>
    let vFinal := simBranch (2 ^ m) (cNat : ℤ) (sNat : ℤ) bIdx gs v0
    branchScaledFloor V.accept x m (2 ^ m) q ((2 ^ m) ^ q) D_branch P_div vFinal).sum
  have hDr : (0 : ℝ) < (D : ℝ) := by positivity
  have hDcast : (D : ℝ) = (2 : ℝ) ^ P := by simp only [D, Nat.cast_pow, Nat.cast_ofNat]
  have hP_small := sim_error_bound_small (m := m) (T := T) (q := q) (P := P) rfl
  let c : ℝ := (cNat : ℝ) / (D : ℝ)
  let s : ℝ := (sNat : ℝ) / (D : ℝ)
  let ε : ℝ := 160 / (D : ℝ)
  have hεcast : ε = 160 / (2 : ℝ) ^ P := by dsimp only [ε]; rw [hDcast]
  have htrig := checkTrigCert_sound (D := D) (by positivity) hc
  have hrot_err : √((cos (π / 8) - c) ^ 2 + (sin (π / 8) - s) ^ 2) ≤ ε := by
    have h1 : (cos (π / 8) - c) ^ 2 + (sin (π / 8) - s) ^ 2 ≤
        (|c - cos (π / 8)| + |s - sin (π / 8)|) ^ 2 := by
      have ha : (cos (π / 8) - c) ^ 2 = |c - cos (π / 8)| ^ 2 := by rw [sq_abs]; ring
      have hb : (sin (π / 8) - s) ^ 2 = |s - sin (π / 8)| ^ 2 := by rw [sq_abs]; ring
      rw [ha, hb]; nlinarith [abs_nonneg (c - cos (π / 8)), abs_nonneg (s - sin (π / 8))]
    calc √((cos (π / 8) - c) ^ 2 + (sin (π / 8) - s) ^ 2)
        ≤ √((|c - cos (π / 8)| + |s - sin (π / 8)|) ^ 2) := Real.sqrt_le_sqrt h1
      _ = |c - cos (π / 8)| + |s - sin (π / 8)| := Real.sqrt_sq (by positivity)
      _ ≤ ε := htrig
  have hrot_norm : √(c ^ 2 + s ^ 2) ≤ 1 + ε := by
    have h1 : √(c ^ 2 + s ^ 2) ≤ √(cos (π / 8) ^ 2 + sin (π / 8) ^ 2) +
        √((c - cos (π / 8)) ^ 2 + (s - sin (π / 8)) ^ 2) := by
      have hmink : √((cos (π / 8) + (c - cos (π / 8))) ^ 2 + (sin (π / 8) +
        (s - sin (π / 8))) ^ 2) ≤
          √(cos (π / 8) ^ 2 + sin (π / 8) ^ 2) + √((c - cos (π / 8)) ^ 2 +
            (s - sin (π / 8)) ^ 2) := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have hcs : cos (π / 8) * (c - cos (π / 8)) + sin (π / 8) * (s - sin (π / 8)) ≤
            √(cos (π / 8) ^ 2 + sin (π / 8) ^ 2) *
              √((c - cos (π / 8)) ^ 2 + (s - sin (π / 8)) ^ 2) := by
          rw [← Real.sqrt_mul (by positivity)]
          refine Real.le_sqrt_of_sq_le ?_
          nlinarith [sq_nonneg (cos (π / 8) * (s - sin (π / 8)) - sin (π / 8) * (c - cos (π / 8)))]
        have hs1 := Real.sq_sqrt (show 0 ≤ cos (π / 8) ^ 2 + sin (π / 8) ^ 2 by positivity)
        have hs2 := Real.sq_sqrt
          (show 0 ≤ (c - cos (π / 8)) ^ 2 + (s - sin (π / 8)) ^ 2 by positivity)
        nlinarith
      simpa [add_sub_cancel] using hmink
    rw [Real.cos_sq_add_sin_sq, Real.sqrt_one] at h1
    have hsym : (c - cos (π / 8)) ^ 2 + (s - sin (π / 8)) ^ 2 =
        (cos (π / 8) - c) ^ 2 + (sin (π / 8) - s) ^ 2 := by ring
    rw [hsym] at h1
    linarith
  let ψ0 := witnessInitState (anc := V.ancillaLength x.length) φ
  let φ_approx := intVecToQubits w (D : ℝ) φVec
  let ψ0' := witnessInitState (anc := V.ancillaLength x.length) φ_approx
  have hψ0_norm : ‖ψ0‖ = 1 := by rw [norm_witnessInitState, hφ]
  have hψ0_diff : ‖ψ0 - ψ0'‖ ≤ 8 * (2 : ℝ) ^ m / (D : ℝ) := by
    have hlin : ψ0 - ψ0' = witnessInitState (anc := V.ancillaLength x.length) (φ - φ_approx) := by
      dsimp only [ψ0, ψ0', witnessInitState_eq]
      rw [map_sub]
    rw [hlin, norm_witnessInitState]
    dsimp only [φ_approx]
    rw [hDcast]
    exact hφ_close
  have hψ0'_norm : ‖ψ0'‖ ≤ 2 := by
    have : ‖ψ0'‖ - ‖ψ0‖ ≤ ‖ψ0 - ψ0'‖ := by
      have := abs_norm_sub_norm_le ψ0 ψ0'
      linarith [(abs_le.mp this).1]
    have hhalf : 8 * (2 : ℝ) ^ m / (D : ℝ) ≤ 1 / 2 := by rw [hDcast]; exact hP_small.2.1
    linarith
  set simProbExact : ℝ := ∑ bIdx : Fin (2 ^ countMeasures gs),
    branchAcceptWeight (q := q) V.accept x (evalSingleBranchApprox m c s gs bIdx.val 0 ψ0')
  have hacc_eq : V.acceptProb x φ = ∑ bIdx : Fin (2 ^ countMeasures gs),
      branchAcceptWeight (q := q) V.accept x (evalSingleBranch m gs bIdx.val 0 ψ0) :=
    sum_map_evalBranches_eq_sum_singleBranch m gs ψ0 _
  have herr_sim : |V.acceptProb x φ - simProbExact| < 1 / 24 := by
    rw [hacc_eq, ← Finset.sum_sub_distrib]
    set u : Fin (2 ^ countMeasures gs) → Qubits m := fun b => evalSingleBranch m gs b.val 0 ψ0
    set v : Fin (2 ^ countMeasures gs) → Qubits m :=
      fun b => evalSingleBranchApprox m c s gs b.val 0 ψ0'
    have hu_sq : (∑ b, ‖u b‖ ^ 2) = 1 := by
      have := sum_map_evalBranches_eq_sum_singleBranch m gs ψ0 (fun z => ‖z‖ ^ 2)
      rw [← this, sum_norm_sq_evalBranches m gs (V.wellFormed x) ψ0, hψ0_norm, one_pow]
    have hv_sq : √(∑ b, ‖v b‖ ^ 2) ≤ 2 := by
      have hsq_pow : √((c ^ 2 + s ^ 2) ^ countRots gs) = (√(c ^ 2 + s ^ 2)) ^ countRots gs := by
        have h1 : (c ^ 2 + s ^ 2) ^ countRots gs = ((√(c ^ 2 + s ^ 2)) ^ countRots gs) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by positivity)]
        rw [h1, Real.sqrt_sq (by positivity)]
      rw [sum_norm_sq_evalSingleBranchApprox m c s gs (V.wellFormed x) ψ0',
        Real.sqrt_mul (by positivity), hsq_pow, Real.sqrt_sq (norm_nonneg _)]
      have hR_le : countRots gs ≤ T := countRots_le_length gs
      have hD_eq : (D : ℝ) = (2 : ℝ) ^ m * (2 : ℝ) ^ T * (2 : ℝ) ^ q * 1073741824 := by
        rw [hDcast]; dsimp only [P]; simp only [pow_add]; norm_num
      have h1 : 8 * (2 : ℝ) ^ m / (D : ℝ) ≤ 1 / 100 := by
        rw [div_le_iff₀ hDr, hD_eq]
        have h2T : (1 : ℝ) ≤ (2 : ℝ) ^ T := one_le_pow₀ (by norm_num)
        have h2q : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
        have hTq : (1 : ℝ) ≤ (2 : ℝ) ^ T * (2 : ℝ) ^ q := one_le_mul_of_one_le_of_one_le h2T h2q
        have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have hm_le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ T * (2 : ℝ) ^ q := by
          calc (2 : ℝ) ^ m = (2 : ℝ) ^ m * 1 := (mul_one _).symm
            _ ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ T * (2 : ℝ) ^ q) :=
              mul_le_mul_of_nonneg_left hTq h2m_pos.le
            _ = (2 : ℝ) ^ m * (2 : ℝ) ^ T * (2 : ℝ) ^ q := by ring
        linarith
      have hψ0'_tight : ‖ψ0'‖ ≤ 101 / 100 := by
        have : ‖ψ0'‖ - ‖ψ0‖ ≤ ‖ψ0 - ψ0'‖ := by
          have := abs_norm_sub_norm_le ψ0 ψ0'; linarith [(abs_le.mp this).1]
        linarith
      have hpow_tight : (1 + ε) ^ T ≤ 3 / 2 := by
        have haux : ∀ k : ℕ, ∀ y : ℝ, 0 ≤ y → (k : ℝ) * y ≤ 1 / 4 →
            (1 + y) ^ k ≤ 1 + 2 * (k : ℝ) * y := by
          intro k y hy
          induction k with
          | zero => simp
          | succ k ih =>
            intro hk
            have hk' : (k : ℝ) * y ≤ 1 / 4 := by push_cast at hk; nlinarith
            have h1 := ih hk'
            rw [pow_succ]; push_cast; nlinarith
        have hTε : (T : ℝ) * ε ≤ 1 / 4 := by
          dsimp only [ε]
          rw [mul_div_assoc', div_le_iff₀ hDr, hD_eq]
          have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          have h2q : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
          have hmq : (1 : ℝ) ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ q := one_le_mul_of_one_le_of_one_le h2m h2q
          have hTle : (T : ℝ) ≤ (2 : ℝ) ^ T := by exact_mod_cast Nat.lt_two_pow_self.le
          have h2T_pos : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
          have hT_prod : (2 : ℝ) ^ T ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ T * (2 : ℝ) ^ q := by
            calc (2 : ℝ) ^ T = (2 : ℝ) ^ T * 1 := (mul_one _).symm
              _ ≤ (2 : ℝ) ^ T * ((2 : ℝ) ^ m * (2 : ℝ) ^ q) :=
                mul_le_mul_of_nonneg_left hmq h2T_pos.le
              _ = (2 : ℝ) ^ m * (2 : ℝ) ^ T * (2 : ℝ) ^ q := by ring
          linarith
        linarith [haux T ε (by positivity) hTε]
      have hpow2 : (√(c ^ 2 + s ^ 2)) ^ countRots gs ≤ 3 / 2 := by
        have h1le : (1 : ℝ) ≤ 1 + ε := by linarith [show (0 : ℝ) ≤ ε by positivity]
        calc (√(c ^ 2 + s ^ 2)) ^ countRots gs
            ≤ (1 + ε) ^ countRots gs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrot_norm _
          _ ≤ (1 + ε) ^ T := pow_le_pow_right₀ h1le hR_le
          _ ≤ 3 / 2 := hpow_tight
      calc (√(c ^ 2 + s ^ 2)) ^ countRots gs * ‖ψ0'‖
          ≤ (3 / 2 : ℝ) * (101 / 100) := mul_le_mul hpow2 hψ0'_tight (norm_nonneg _) (by norm_num)
        _ ≤ 2 := by norm_num
    have hdiff_l2 : √(∑ b, ‖u b - v b‖ ^ 2) ≤
        8 * (2 : ℝ) ^ m / (D : ℝ) + (T : ℝ) * ε * 2 * 2 := by
      have hbase := sqrt_sum_norm_sq_sub_le m (by positivity) hrot_err hrot_norm gs
        (V.wellFormed x) ψ0 ψ0'
      have hR_le : (countRots gs : ℝ) ≤ (T : ℝ) := by exact_mod_cast countRots_le_length gs
      have hpow : (1 + ε) ^ countRots gs ≤ 2 := by
        have h1le : (1 : ℝ) ≤ 1 + ε := by linarith [show (0 : ℝ) ≤ ε by positivity]
        calc (1 + ε) ^ countRots gs
            ≤ (1 + ε) ^ T := pow_le_pow_right₀ h1le (countRots_le_length gs)
          _ ≤ 2 := by rw [hεcast]; exact hP_small.1
      have h2 : (countRots gs : ℝ) * ε * (1 + ε) ^ countRots gs * ‖ψ0'‖ ≤
          (T : ℝ) * ε * 2 * 2 := by
        have ha : (countRots gs : ℝ) * ε ≤ (T : ℝ) * ε :=
          mul_le_mul_of_nonneg_right hR_le (by positivity)
        have hb : (1 + ε) ^ countRots gs * ‖ψ0'‖ ≤ 2 * 2 :=
          mul_le_mul hpow hψ0'_norm (norm_nonneg _) (by positivity)
        calc (countRots gs : ℝ) * ε * (1 + ε) ^ countRots gs * ‖ψ0'‖
            = ((countRots gs : ℝ) * ε) * ((1 + ε) ^ countRots gs * ‖ψ0'‖) := by ring
          _ ≤ ((T : ℝ) * ε) * (2 * 2) := mul_le_mul ha hb (by positivity) (by positivity)
          _ = (T : ℝ) * ε * 2 * 2 := by ring
      linarith
    calc |∑ b, (branchAcceptWeight (q := q) V.accept x (u b) -
            branchAcceptWeight (q := q) V.accept x (v b))|
        ≤ ∑ b, |branchAcceptWeight (q := q) V.accept x (u b) -
            branchAcceptWeight (q := q) V.accept x (v b)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, ((2 * q + 1 : ℕ) : ℝ) * ‖u b - v b‖ * (‖u b‖ + ‖v b‖) :=
          Finset.sum_le_sum fun b _ => abs_branchAcceptWeight_sub_le V.accept x (u b) (v b)
      _ = ((2 * q + 1 : ℕ) : ℝ) * ∑ b, ‖u b - v b‖ * (‖u b‖ + ‖v b‖) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      _ ≤ ((2 * q + 1 : ℕ) : ℝ) *
            (√(∑ b, ‖u b - v b‖ ^ 2) * √(∑ b, (‖u b‖ + ‖v b‖) ^ 2)) := by
          gcongr
          exact sum_mul_le_sqrt_mul_sqrt _ _ (fun _ => norm_nonneg _) (fun _ => by positivity)
      _ ≤ ((2 * q + 1 : ℕ) : ℝ) *
            (√(∑ b, ‖u b - v b‖ ^ 2) * (√(∑ b, ‖u b‖ ^ 2) + √(∑ b, ‖v b‖ ^ 2))) := by
          gcongr
          exact sqrt_sum_add_sq_le _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      _ ≤ ((2 * q + 1 : ℕ) : ℝ) * ((8 * (2 : ℝ) ^ m / (D : ℝ) + (T : ℝ) * ε * 2 * 2) * 3) := by
          rw [hu_sq, Real.sqrt_one]
          have hsum3 : (1 : ℝ) + √(∑ b, ‖v b‖ ^ 2) ≤ 3 := by linarith
          gcongr
      _ = 3 * ((2 * q + 1 : ℕ) : ℝ) * (8 * (2 : ℝ) ^ m / (D : ℝ) + (T : ℝ) * ε * 2 * 2) := by
          ring
      _ < 1 / 24 := by rw [hDcast, hεcast]; exact hP_small.2.2
  have herr_div : |simProbExact - (totalScaled : ℝ) / (2 ^ P_div : ℝ)| < 1 / 24 := by
    have htotal_eq : totalScaled = ∑ bIdx : Fin (2 ^ countMeasures gs),
        branchScaledFloor V.accept x m (2 ^ m) q ((2 ^ m) ^ q) D_branch P_div
          (simBranch (2 ^ m) (cNat : ℤ) (sNat : ℤ) bIdx.val gs v0) := by
      have hfn : ((List.range (2 ^ countMeasures gs)).map fun bIdx =>
          branchScaledFloor V.accept x m (2 ^ m) q ((2 ^ m) ^ q) D_branch P_div
            (simBranch (2 ^ m) (cNat : ℤ) (sNat : ℤ) bIdx gs v0)) =
          List.ofFn fun bIdx : Fin (2 ^ countMeasures gs) =>
            branchScaledFloor V.accept x m (2 ^ m) q ((2 ^ m) ^ q) D_branch P_div
              (simBranch (2 ^ m) (cNat : ℤ) (sNat : ℤ) bIdx.val gs v0) := by
        apply List.ext_getElem (by simp)
        intro i hi _; simp
      dsimp only [totalScaled]
      rw [hfn, List.sum_ofFn]
    have hdiv_term (bIdx : Fin (2 ^ countMeasures gs)) :
        let vFinal := simBranch (2 ^ m) (cNat : ℤ) (sNat : ℤ) bIdx.val gs v0
        let fl := branchScaledFloor V.accept x m (2 ^ m) q ((2 ^ m) ^ q) D_branch P_div vFinal
        (fl : ℝ) / (2 ^ P_div : ℝ) ≤
          branchAcceptWeight (q := q) V.accept x (evalSingleBranchApprox m c s gs bIdx.val 0 ψ0') ∧
        branchAcceptWeight (q := q) V.accept x (evalSingleBranchApprox m c s gs bIdx.val 0 ψ0') <
          ((fl : ℝ) + 1) / (2 ^ P_div : ℝ) := by
      have hv0_len : v0.length = 2 ^ m := length_initStateVec _ _ _
      have hfold_len : ∀ (L : List PDQPGate) (v : List (ℤ × ℤ)) (k0 : ℕ), v.length = 2 ^ m →
          (L.foldl (simGateStep (2 ^ m) (cNat : ℤ) (sNat : ℤ) bIdx.val) (v, k0)).1.length =
            2 ^ m := by
        intro L
        induction L with
        | nil => intro v k0 hv; exact hv
        | cons g L' ih =>
          intro v k0 _
          simp only [List.foldl_cons]
          exact ih _ _ (simGateStep_length _ _ _ _ _ _)
      have hvFinal_len : (simBranch (2 ^ m) (cNat : ℤ) (sNat : ℤ) bIdx.val gs v0).length =
        2 ^ m := hfold_len gs v0 0 hv0_len
      have hspec := branchScaledFloor_spec V.accept x (q := q) (P_div := P_div)
        (D_branch := D_branch) (by positivity)
        (simBranch (2 ^ m) (cNat : ℤ) (sNat : ℤ) bIdx.val gs v0) hvFinal_len
      have hstate : intVecToQubits m (D_branch : ℝ)
          (simBranch (2 ^ m) (cNat : ℤ) (sNat : ℤ) bIdx.val gs v0) =
          evalSingleBranchApprox m c s gs bIdx.val 0 ψ0' := by
        have hDb_eq : (D_branch : ℝ) = (D : ℝ) * (D : ℝ) ^ countRots gs := by
          dsimp only [D_branch, D]
          rw [mul_add, mul_one, pow_add, pow_mul]
          simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [hDb_eq]
        have hfold := intVecToQubits_foldl_simGateStep (m := m) (S := (D : ℝ)) hDr (D := D)
          (by positivity) (cNat : ℤ) (sNat : ℤ) bIdx.val 0 gs (V.wellFormed x) v0 hv0_len
        rw [intVecToQubits_initStateVec hDr φVec] at hfold
        simp only [Int.cast_natCast] at hfold
        exact hfold
      rwa [hstate] at hspec
    rw [htotal_eq, Nat.cast_sum, Finset.sum_div]
    have hlo : (∑ bIdx : Fin (2 ^ countMeasures gs),
        (branchScaledFloor V.accept x m (2 ^ m) q ((2 ^ m) ^ q) D_branch P_div
          (simBranch (2 ^ m) (cNat : ℤ) (sNat : ℤ) bIdx.val gs v0) : ℝ) / (2 ^ P_div : ℝ)) ≤
        simProbExact := Finset.sum_le_sum fun b _ => (hdiv_term b).1
    have hhi : simProbExact ≤
        (∑ bIdx : Fin (2 ^ countMeasures gs),
          (branchScaledFloor V.accept x m (2 ^ m) q ((2 ^ m) ^ q) D_branch P_div
            (simBranch (2 ^ m) (cNat : ℤ) (sNat : ℤ) bIdx.val gs v0) : ℝ) / (2 ^ P_div : ℝ)) +
        (2 ^ countMeasures gs : ℝ) / (2 ^ P_div : ℝ) := by
      have h1 : simProbExact ≤ ∑ bIdx : Fin (2 ^ countMeasures gs),
          ((branchScaledFloor V.accept x m (2 ^ m) q ((2 ^ m) ^ q) D_branch P_div
            (simBranch (2 ^ m) (cNat : ℤ) (sNat : ℤ) bIdx.val gs v0) : ℝ) / (2 ^ P_div : ℝ) +
            1 / (2 ^ P_div : ℝ)) :=
        Finset.sum_le_sum fun b _ => by
          have := (hdiv_term b).2; rw [add_div] at this; exact le_of_lt this
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one_div] at h1
      simpa using h1
    have hsmall : (2 ^ countMeasures gs : ℝ) / (2 ^ P_div : ℝ) < 1 / 24 := by
      have hMle : (2 : ℝ) ^ countMeasures gs ≤ (2 : ℝ) ^ T :=
        pow_le_pow_right₀ (by norm_num) (countMeasures_le_length gs)
      have hPdiv_eq : (2 : ℝ) ^ P_div = (2 : ℝ) ^ T * 1024 := by
        simp only [P_div, pow_add]; norm_num
      rw [hPdiv_eq, div_lt_iff₀ (by positivity)]
      have hposT : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
      linarith [hMle, hposT]
    rw [abs_of_nonneg (by linarith)]
    linarith
  calc |V.acceptProb x φ - (totalScaled : ℝ) / (2 ^ P_div : ℝ)|
      = |(V.acceptProb x φ - simProbExact) +
        (simProbExact - (totalScaled : ℝ) / (2 ^ P_div : ℝ))| := by
        ring_nf
    _ ≤ |V.acceptProb x φ - simProbExact| + |simProbExact - (totalScaled : ℝ) / (2 ^ P_div : ℝ)| :=
        abs_add_le _ _
    _ < 1 / 24 + 1 / 24 := add_lt_add herr_sim herr_div
    _ = 1 / 12 := by norm_num

/-- **Upper bound of Theorem `thm:pdqma`**: `PDQMA ⊆ NEXP`. -/
theorem PDQMA_subset_NEXP : PDQMA_std ⊆ NEXP encBits := by
  rintro L ⟨V, hV⟩
  obtain ⟨bG, hbG_poly, hG_le⟩ := V.computableInPolyTime_gates.polyBounded_length
  obtain ⟨cG, dG, hbG⟩ := Cslib.polynomiallyBounded_iff_le.mp hbG_poly
  have hG : ∀ x : List Bool, (encList encPDQPGate (V.gates x)).length ≤ cG * (x.length + 1) ^ dG :=
    fun x => (hG_le x).trans (by simpa [encBits] using hbG (encBits x).length)
  let f : ℕ → ℕ := fun n =>
    n + (V.width n + 1) * (V.samples n + 1) + cG * (n + 1) ^ dG + 40
  have hf_pt : ComputableInPolyTime f encUnary encUnary := by
    have hw := V.computableInPolyTime_witnessLength
    have hanc := V.computableInPolyTime_ancillaLength
    have hq := V.computableInPolyTime_samples
    change ComputableInPolyTime (fun n => n + (V.witnessLength n + V.ancillaLength n + 1) *
      (V.samples n + 1) + cG * (n + 1) ^ dG + 40) encUnary encUnary
    fun_prop
  have hf_ge : ∀ n, n ≤ f n := fun n => by dsimp only [f]; omega
  -- Define padded language B ∈ NP encBits
  let B : Set (List Bool) := {u : List Bool | ∃ b : PDQMAWitness, pdqmaPaddedCheck V (u, b) = true}
  -- Bound witness encoding size polynomially in u.length
  obtain ⟨bP, hbP_poly, hP_le_b⟩ :=
    (show ComputableInPolyTime (fun u : List Bool =>
        V.width (unframe u).length + (V.gates (unframe u)).length +
          V.samples (unframe u).length + 30) encBits encUnary by
      have hx : ComputableInPolyTime unframe encBits encBits := unframe
      have hn : ComputableInPolyTime (fun u : List Bool => (unframe u).length) encBits encUnary :=
        length_bits.comp hx
      have hw := V.computableInPolyTime_witnessLength.comp hn
      have hanc := V.computableInPolyTime_ancillaLength.comp hn
      have hq := V.computableInPolyTime_samples.comp hn
      have hT := (length_list encPDQPGate).comp (V.computableInPolyTime_gates.comp hx)
      change ComputableInPolyTime (fun u => V.witnessLength (unframe u).length +
        V.ancillaLength (unframe u).length + (V.gates (unframe u)).length +
        V.samples (unframe u).length + 30) encBits encUnary
      fun_prop).polyBounded
  obtain ⟨cP, dP, hbP⟩ := Cslib.polynomiallyBounded_iff_le.mp hbP_poly
  have hP_poly : ∀ u : List Bool,
      V.width (unframe u).length + (V.gates (unframe u)).length +
        V.samples (unframe u).length + 30 ≤ cP * ((encBits u).length + 1) ^ dP :=
    fun u => (hP_le_b u).trans (hbP (encBits u).length)
  let witnessPoly : Polynomial ℕ :=
    Polynomial.C (80 * (cP + 1)) * (Polynomial.X + 1) ^ (dP + 2) + Polynomial.C 200
  have hB_NP : B ∈ NP encBits := by
    refine mem_NP_of_check (p := witnessPoly) pdqmaWitnessDecoder
      (computableInPolyTime_pdqmaPaddedCheck V) (fun u b hb => ⟨b, hb⟩) ?_
    intro u ⟨b, hb⟩
    refine ⟨b, hb, ?_⟩
    -- Extract size bounds directly from hb : pdqmaPaddedCheck V (u, b) = true
    set x := unframe u
    set P := V.width x.length + (V.gates x).length + V.samples x.length + 30
    set D := 2 ^ P
    set Nw := min u.length (2 ^ V.witnessLength x.length)
    have hP_le : P ≤ cP * (u.length + 1) ^ dP := by
      simpa [P, x, encBits] using hP_poly u
    obtain ⟨htrig, hlen, hcoords⟩ := pdqmaPaddedCheck_true_bounds V hb
    simp only [checkTrigCert_eq, Bool.and_eq_true, decide_eq_true_eq] at htrig
    rcases htrig with ⟨⟨⟨⟨⟨⟨⟨_, hsc⟩, hcD⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    have hsz_c : b.1.1.size ≤ P := Nat.size_le.mpr (show b.1.1 < 2 ^ P from hcD)
    have hsz_s : b.1.2.size ≤ P := Nat.size_le.mpr (show b.1.2 < 2 ^ P from lt_trans hsc hcD)
    have hcoord_mem : ∀ e ∈ b.2,
        (encPair (encPair encBool encNat) (encPair encBool encNat) e).length ≤ 6 * P + 25 := by
      intro e he
      have hall := List.all_eq_true.mp hcoords (decodeIntPair e)
        (List.mem_map.mpr ⟨e, he, rfl⟩)
      simp only [decide_eq_true_eq] at hall
      have h1e : e.1.2.size ≤ P + 2 := by
        apply Nat.size_le.mpr
        have : e.1.2 ≤ 2 * 2 ^ P := by
          have := hall.1
          simp only [decodeIntPair_eq, decodeSigned_eq] at this
          cases h : e.1.1 <;>
            simp only [h, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast] at this <;> exact this
        have hpowP : 2 ^ (P + 2) = 4 * 2 ^ P := by rw [pow_add]; ring
        have hposP : 0 < 2 ^ P := Nat.pow_pos (by norm_num)
        omega
      have h2e : e.2.2.size ≤ P + 2 := by
        apply Nat.size_le.mpr
        have : e.2.2 ≤ 2 * 2 ^ P := by
          have := hall.2
          simp only [decodeIntPair_eq, decodeSigned_eq] at this
          cases h : e.2.1 <;>
            simp only [h, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast] at this <;> exact this
        have hpowP : 2 ^ (P + 2) = 4 * 2 ^ P := by rw [pow_add]; ring
        have hposP : 0 < 2 ^ P := Nat.pow_pos (by norm_num)
        omega
      simp only [encPair_apply, List.length_append, length_frame, encBool_apply,
        List.length_singleton, encNat_apply, Nat.size_eq_bits_len]
      omega
    have hlist_len :
        (encList (encPair (encPair encBool encNat) (encPair encBool encNat)) b.2).length ≤
          u.length * (12 * P + 51) := by
      have hle := length_encList_le
        (encPair (encPair encBool encNat) (encPair encBool encNat)) b.2 hcoord_mem
      rw [hlen] at hle
      have hmul : 2 * (6 * P + 25) + 1 = 12 * P + 51 := by ring
      rw [hmul] at hle
      exact hle.trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _))
    have hpair1_len : (encPair encNat encNat b.1).length ≤ 3 * P + 1 := by
      simp only [encPair_apply, List.length_append, length_frame, encNat_apply,
        Nat.size_eq_bits_len]
      omega
    have htot : (encPDQMAWitness b).length ≤
        6 * P + 3 + 12 * (u.length * P) + 51 * u.length := by
      have h1 : (encPDQMAWitness b).length =
          2 * (encPair encNat encNat b.1).length + 1 +
            (encList (encPair (encPair encBool encNat) (encPair encBool encNat)) b.2).length := by
        simp only [encPDQMAWitness_apply, encPair_apply, List.length_append, length_frame]
      have h2 : u.length * (12 * P + 51) = 12 * (u.length * P) + 51 * u.length := by ring
      omega
    have heval : witnessPoly.eval (encBits u).length =
        80 * (cP + 1) * (u.length + 1) ^ (dP + 2) + 200 := by
      simp [witnessPoly, encBits]
    rw [heval]
    have hpow1 : (u.length + 1) ^ dP ≤ (u.length + 1) ^ (dP + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow2 : (u.length + 1) * (u.length + 1) ^ dP ≤ (u.length + 1) ^ (dP + 2) := by
      have : (u.length + 1) * (u.length + 1) ^ dP = (u.length + 1) ^ (dP + 1) := by
        rw [pow_succ']
      rw [this]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have huP : u.length * P ≤ cP * (u.length + 1) ^ (dP + 2) := by
      calc u.length * P
          ≤ (u.length + 1) * (cP * (u.length + 1) ^ dP) :=
            Nat.mul_le_mul (Nat.le_succ _) hP_le
        _ = cP * ((u.length + 1) * (u.length + 1) ^ dP) := by ring
        _ ≤ cP * (u.length + 1) ^ (dP + 2) := Nat.mul_le_mul_left _ hpow2
    have hu1 : u.length ≤ (u.length + 1) ^ (dP + 2) :=
      (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
    have hP1 : P ≤ cP * (u.length + 1) ^ (dP + 2) :=
      hP_le.trans (Nat.mul_le_mul_left _ hpow1)
    have h80 : 80 * (cP + 1) * (u.length + 1) ^ (dP + 2) =
        80 * (cP * (u.length + 1) ^ (dP + 2)) + 80 * (u.length + 1) ^ (dP + 2) := by ring
    omega
  have hpre : (fun x : List Bool => frame x ++ List.replicate (2 ^ f x.length) true) ⁻¹' B = L := by
    ext x
    simp only [Set.mem_preimage, B, Set.mem_ofPred_eq]
    set u := frame x ++ List.replicate (2 ^ f x.length) true
    have hunf : unframe u = x := unframe_frame_append x _
    have huLen_ge : 2 ^ f x.length ≤ u.length := by
      simp only [u, List.length_append, List.length_replicate]; omega
    have hT_le_f : (V.gates x).length ≤ f x.length := by
      have h1 : (V.gates x).length ≤ (encList encPDQPGate (V.gates x)).length :=
        length_le_length_encList encPDQPGate (V.gates x)
      have h2 := hG x
      dsimp only [f]; omega
    have hm_le_f : V.width x.length ≤ f x.length := by
      dsimp only [f]
      have : V.width x.length ≤ (V.width x.length + 1) * (V.samples x.length + 1) := by nlinarith
      omega
    have hmq_le_f : V.width x.length * V.samples x.length ≤ f x.length := by
      dsimp only [f]
      have : V.width x.length * V.samples x.length ≤
          (V.width x.length + 1) * (V.samples x.length + 1) := by nlinarith
      omega
    have hNpow_le : 2 ^ V.width x.length ≤ u.length :=
      (Nat.pow_le_pow_right (by norm_num) hm_le_f).trans huLen_ge
    have hNwpow_le : 2 ^ V.witnessLength x.length ≤ u.length :=
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)).trans hNpow_le
    have hNmpow_le : 2 ^ countMeasures (V.gates x) ≤ u.length :=
      (Nat.pow_le_pow_right (by norm_num)
        ((countMeasures_le_length _).trans hT_le_f)).trans huLen_ge
    have hNqpow_le : (2 ^ V.width x.length) ^ V.samples x.length ≤ u.length := by
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right (by norm_num) hmq_le_f).trans huLen_ge
    constructor
    · -- Soundness: if check accepts some b on u, then x ∈ L
      rintro ⟨b, hb⟩
      by_contra hxL
      rw [pdqmaPaddedCheck_eq_true_of_padded V hunf hNpow_le hNwpow_le hNmpow_le hNqpow_le] at hb
      rcases hb with ⟨htrig, hlen, _, hN0_hi, hN0_lo, hb⟩
      set w := V.witnessLength x.length
      set m := V.width x.length
      set q := V.samples x.length
      set gs := V.gates x
      set P := m + gs.length + q + 30
      set P_div := gs.length + 10
      set D : ℕ := 2 ^ P
      set φVec := b.2.map decodeIntPair
      set φ_approx := intVecToQubits w (D : ℝ) φVec
      have hDr : (0 : ℝ) < (D : ℝ) := by positivity
      have hDcast : (D : ℝ) = (2 : ℝ) ^ P := by simp only [D, Nat.cast_pow, Nat.cast_ofNat]
      have hφVec_len : φVec.length = 2 ^ w := by simp [φVec, hlen]
      have hN0_eq : ‖φ_approx‖ ^ 2 = ((φVec.map normSqInt).sum : ℝ) / (D : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have h1 : (∑ y : Fin w → Bool, ‖φ_approx.ofLp y‖ ^ 2) =
            ∑ i : Fin (2 ^ w), (normSqInt (φVec.getD i.val (0, 0)) : ℝ) / (D : ℝ) ^ 2 := by
          refine Fintype.sum_equiv (BitString.equivFin w) _ _ fun y => ?_
          exact (normSqInt_eq_norm_sq _ hDr).symm
        rw [h1, ← Finset.sum_div]
        congr 1
        have hfn : φVec.map normSqInt =
            List.ofFn (fun i : Fin (2 ^ w) => normSqInt (φVec.getD i.val (0, 0))) := by
          apply List.ext_getElem (by simp [hφVec_len])
          intro i hi _
          simp only [List.length_map, hφVec_len] at hi
          simp only [List.getElem_map, List.getElem_ofFn]
          rw [List.getD_eq_getElem _ _ (by omega : i < φVec.length)]
        have hsum : (φVec.map normSqInt).sum =
            ∑ i : Fin (2 ^ w), normSqInt (φVec.getD i.val (0, 0)) := by
          rw [hfn, List.sum_ofFn]
        exact_mod_cast hsum.symm
      have hnorm_diff : |‖φ_approx‖ ^ 2 - 1| ≤ 8 * (2 : ℝ) ^ w / (D : ℝ) := by
        rw [hN0_eq, div_sub_one (sq_pos_of_pos hDr).ne', abs_div,
          abs_of_pos (sq_pos_of_pos hDr), div_le_iff₀ (sq_pos_of_pos hDr)]
        have hhi' : ((φVec.map normSqInt).sum : ℝ) ≤
          (D : ℝ) * (D : ℝ) + 8 * (2 : ℝ) ^ w * (D : ℝ) := by
          exact_mod_cast hN0_hi
        have hlo' : (D : ℝ) * (D : ℝ) ≤
          ((φVec.map normSqInt).sum : ℝ) + 8 * (2 : ℝ) ^ w * (D : ℝ) := by
          exact_mod_cast hN0_lo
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
        rw [hDcast]
        exact (sim_error_bound_small (m := m) (T := gs.length) (q := q) (P := P) rfl).2.1
      have hφ_pos : 0 < ‖φ_approx‖ := by
        have hsq_pos : 0 < ‖φ_approx‖ ^ 2 := by
          have h1 := (abs_le.mp hnorm_diff).1
          have h2 : 8 * (2 : ℝ) ^ w / (D : ℝ) ≤ 8 * (2 : ℝ) ^ m / (D : ℝ) := by gcongr
          linarith
        by_contra h
        push Not at h
        have h0 : ‖φ_approx‖ = 0 := le_antisymm h (norm_nonneg _)
        rw [h0] at hsq_pos
        norm_num at hsq_pos
      let φ : Qubits w := (((‖φ_approx‖⁻¹ : ℝ) : ℂ)) • φ_approx
      have hφ_unit : ‖φ‖ = 1 := by
        simp only [φ, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hφ_pos), inv_mul_cancel₀ (ne_of_gt hφ_pos)]
      have hφ_close : ‖φ - φ_approx‖ ≤ 8 * (2 : ℝ) ^ m / (D : ℝ) := by
        have hsub : φ - φ_approx = (((‖φ_approx‖⁻¹ - 1 : ℝ) : ℂ)) • φ_approx := by
          dsimp only [φ]; rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
        rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have hmul : |‖φ_approx‖⁻¹ - 1| * ‖φ_approx‖ = |1 - ‖φ_approx‖| := by
          calc |‖φ_approx‖⁻¹ - 1| * ‖φ_approx‖
              = |‖φ_approx‖⁻¹ - 1| * |‖φ_approx‖| := by rw [abs_of_pos hφ_pos]
            _ = |(‖φ_approx‖⁻¹ - 1) * ‖φ_approx‖| := (abs_mul _ _).symm
            _ = |1 - ‖φ_approx‖| := by rw [sub_mul, inv_mul_cancel₀ hφ_pos.ne', one_mul]
        rw [hmul, abs_sub_comm]
        have hfac : |‖φ_approx‖ ^ 2 - 1| = |‖φ_approx‖ - 1| * (‖φ_approx‖ + 1) := by
          have : ‖φ_approx‖ ^ 2 - 1 = (‖φ_approx‖ - 1) * (‖φ_approx‖ + 1) := by ring
          rw [this, abs_mul, abs_of_pos (show (0 : ℝ) < ‖φ_approx‖ + 1 by linarith)]
        have h1 : |‖φ_approx‖ - 1| ≤ |‖φ_approx‖ ^ 2 - 1| := by
          rw [hfac]
          calc |‖φ_approx‖ - 1| = |‖φ_approx‖ - 1| * 1 := (mul_one _).symm
            _ ≤ |‖φ_approx‖ - 1| * (‖φ_approx‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        have h2 : 8 * (2 : ℝ) ^ w / (D : ℝ) ≤ 8 * (2 : ℝ) ^ m / (D : ℝ) := by gcongr
        linarith
      have hφ_close' : ‖φ - intVecToQubits w ((2 : ℝ) ^ P) φVec‖ ≤
        8 * (2 : ℝ) ^ m / (2 : ℝ) ^ P := by
        dsimp only [φ_approx] at hφ_close
        rwa [hDcast] at hφ_close
      have hdiff := pdqmaPaddedCheck_diff_lt V x htrig φ hφ_unit hφ_close'
      have hge_half : (1 / 2 : ℝ) ≤
          (((List.range (2 ^ countMeasures gs)).map fun bIdx =>
            branchScaledFloor V.accept x m (2 ^ m) q ((2 ^ m) ^ q)
              (2 ^ (P * (1 + countRots gs))) P_div
              (simBranch (2 ^ m) (b.1.1 : ℤ) (b.1.2 : ℤ) bIdx gs
                (initStateVec (2 ^ m) (2 ^ w) φVec))).sum : ℝ) / (2 ^ P_div : ℝ) := by
        have hbr : (2 ^ P_div : ℝ) ≤
            2 * (((List.range (2 ^ countMeasures gs)).map fun bIdx =>
              branchScaledFloor V.accept x m (2 ^ m) q ((2 ^ m) ^ q)
                (2 ^ (P * (1 + countRots gs))) P_div
                (simBranch (2 ^ m) (b.1.1 : ℤ) (b.1.2 : ℤ) bIdx gs
                  (initStateVec (2 ^ m) (2 ^ w) φVec))).sum : ℝ) := by
          exact_mod_cast hb
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      have hsound := (hV x).2 hxL φ hφ_unit
      have hab := (abs_lt.mp hdiff).1
      linarith
    · intro hxL
      set w := V.witnessLength x.length
      set m := V.width x.length
      set q := V.samples x.length
      set gs := V.gates x
      set P := m + gs.length + q + 30
      set P_div := gs.length + 10
      set D : ℕ := 2 ^ P
      obtain ⟨φ, hφ_unit, hφ_acc⟩ := (hV x).1 hxL
      have hDr : (0 : ℝ) < (D : ℝ) := by positivity
      have hDcast : (D : ℝ) = (2 : ℝ) ^ P := by simp only [D, Nat.cast_pow, Nat.cast_ofNat]
      have hD64 : 64 ≤ D := by
        have h6 : 6 ≤ P := by omega
        calc 64 = 2 ^ 6 := by norm_num
          _ ≤ 2 ^ P := Nat.pow_le_pow_right (by norm_num) h6
      let cNat : ℕ := ⌊(D : ℝ) * cos (π / 8)⌋₊
      let sNat : ℕ := ⌊(D : ℝ) * sin (π / 8)⌋₊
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
      refine ⟨((cNat, sNat), rawVec), ?_⟩
      rw [pdqmaPaddedCheck_eq_true_of_padded V hunf hNpow_le hNwpow_le hNmpow_le hNqpow_le]
      dsimp only
      set φVec := rawVec.map decodeIntPair
      have hφVec_len : φVec.length = 2 ^ w := by
        dsimp only [φVec, rawVec]; rw [List.length_map, List.length_map, List.length_range]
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
          have := Int.floor_le ((D : ℝ) * (φ.ofLp y).re)
          rw [sub_nonneg, div_le_iff₀ hDr]; linarith
        have hre_hi : (φ.ofLp y).re - (⌊(D : ℝ) * (φ.ofLp y).re⌋ : ℝ) / (D : ℝ) ≤ 1 / (D : ℝ) := by
          have := Int.lt_floor_add_one ((D : ℝ) * (φ.ofLp y).re)
          rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hDr]; linarith
        have him_lo : (0 : ℝ) ≤ (φ.ofLp y).im - (⌊(D : ℝ) * (φ.ofLp y).im⌋ : ℝ) / (D : ℝ) := by
          have := Int.floor_le ((D : ℝ) * (φ.ofLp y).im)
          rw [sub_nonneg, div_le_iff₀ hDr]; linarith
        have him_hi : (φ.ofLp y).im - (⌊(D : ℝ) * (φ.ofLp y).im⌋ : ℝ) / (D : ℝ) ≤ 1 / (D : ℝ) := by
          have := Int.lt_floor_add_one ((D : ℝ) * (φ.ofLp y).im)
          rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hDr]; linarith
        have h1 : ((φ.ofLp y).re - (⌊(D : ℝ) * (φ.ofLp y).re⌋ : ℝ) / (D : ℝ)) ^ 2 ≤
            (1 / (D : ℝ)) ^ 2 := pow_le_pow_left₀ hre_lo hre_hi 2
        have h2 : ((φ.ofLp y).im - (⌊(D : ℝ) * (φ.ofLp y).im⌋ : ℝ) / (D : ℝ)) ^ 2 ≤
            (1 / (D : ℝ)) ^ 2 := pow_le_pow_left₀ him_lo him_hi 2
        have hsq1 : (1 / (D : ℝ)) ^ 2 = 1 / (D : ℝ) ^ 2 := by ring
        have hsum_sq :
            ((φ.ofLp y).re - (⌊(D : ℝ) * (φ.ofLp y).re⌋ : ℝ) / (D : ℝ)) *
              ((φ.ofLp y).re - (⌊(D : ℝ) * (φ.ofLp y).re⌋ : ℝ) / (D : ℝ)) +
            ((φ.ofLp y).im - (⌊(D : ℝ) * (φ.ofLp y).im⌋ : ℝ) / (D : ℝ)) *
              ((φ.ofLp y).im - (⌊(D : ℝ) * (φ.ofLp y).im⌋ : ℝ) / (D : ℝ)) =
            ((φ.ofLp y).re - (⌊(D : ℝ) * (φ.ofLp y).re⌋ : ℝ) / (D : ℝ)) ^ 2 +
            ((φ.ofLp y).im - (⌊(D : ℝ) * (φ.ofLp y).im⌋ : ℝ) / (D : ℝ)) ^ 2 := by ring
        have h2div : 1 / (D : ℝ) ^ 2 + 1 / (D : ℝ) ^ 2 = 2 / (D : ℝ) ^ 2 := by ring
        linarith
      have hφ_close_w : ‖φ - φ_approx‖ ≤ 2 * (2 : ℝ) ^ w / (D : ℝ) := by
        have hsq : ‖φ - φ_approx‖ ^ 2 ≤ (2 * (2 : ℝ) ^ w / (D : ℝ)) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ y : Fin w → Bool, ‖(φ - φ_approx).ofLp y‖ ^ 2
              ≤ ∑ _y : Fin w → Bool, 2 / (D : ℝ) ^ 2 := Finset.sum_le_sum fun y _ => hcoord_err y
            _ = (2 : ℝ) ^ w * (2 / (D : ℝ) ^ 2) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                  Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
            _ ≤ (2 * (2 : ℝ) ^ w / (D : ℝ)) ^ 2 := by
                have h2w : (1 : ℝ) ≤ (2 : ℝ) ^ w := one_le_pow₀ (by norm_num)
                have h2w_pos : (0 : ℝ) ≤ (2 : ℝ) ^ w := by positivity
                rw [div_pow, mul_div_assoc']
                gcongr
                calc (2 : ℝ) ^ w * 2 = 2 * (2 : ℝ) ^ w * 1 := by ring
                  _ ≤ 2 * (2 : ℝ) ^ w * (2 * (2 : ℝ) ^ w) :=
                    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
                  _ = (2 * (2 : ℝ) ^ w) ^ 2 := by ring
        exact le_of_sq_le_sq hsq (by positivity)
      have h2w_le : (2 : ℝ) ^ w ≤ (2 : ℝ) ^ m :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
      have hφ_close_m : ‖φ - φ_approx‖ ≤ 8 * (2 : ℝ) ^ m / (D : ℝ) := by
        have h1 : 2 * (2 : ℝ) ^ w / (D : ℝ) ≤ 8 * (2 : ℝ) ^ m / (D : ℝ) := by
          gcongr
          have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ w := by positivity
          linarith
        exact hφ_close_w.trans h1
      have htrig : checkTrigCert D cNat sNat = true := checkTrigCert_complete hD64
      have hcoordsOk : (φVec.all fun z =>
          decide (z.1.natAbs ≤ 2 * D ∧ z.2.natAbs ≤ 2 * D)) = true := by
        rw [List.all_eq_true]
        intro z hz
        simp only [decide_eq_true_eq]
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
        have hre_abs : |amp.re| ≤ 1 := (Complex.abs_re_le_norm amp).trans hamp_le
        have him_abs : |amp.im| ≤ 1 := (Complex.abs_im_le_norm amp).trans hamp_le
        have hfloor_bound (r : ℝ) (hr : |r| ≤ 1) : ⌊(D : ℝ) * r⌋.natAbs ≤ 2 * D := by
          have h1 : -(D : ℝ) - 1 < (⌊(D : ℝ) * r⌋ : ℝ) := by
            have hmul : -(D : ℝ) ≤ (D : ℝ) * r := by
              calc -(D : ℝ) = (D : ℝ) * (-1) := by ring
                _ ≤ (D : ℝ) * r := mul_le_mul_of_nonneg_left (abs_le.mp hr).1 hDr.le
            have := Int.lt_floor_add_one ((D : ℝ) * r)
            linarith
          have h2 : (⌊(D : ℝ) * r⌋ : ℝ) ≤ (D : ℝ) := by
            have hmul : (D : ℝ) * r ≤ (D : ℝ) := by
              calc (D : ℝ) * r ≤ (D : ℝ) * 1 := mul_le_mul_of_nonneg_left (abs_le.mp hr).2 hDr.le
                _ = (D : ℝ) := mul_one _
            have := Int.floor_le ((D : ℝ) * r)
            linarith
          have hDge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
          have hloZ : -((2 * D : ℕ) : ℤ) ≤ ⌊(D : ℝ) * r⌋ := by
            have : ((-((2 * D : ℕ) : ℤ) : ℤ) : ℝ) ≤ (⌊(D : ℝ) * r⌋ : ℝ) := by
              push_cast; linarith
            exact_mod_cast this
          have hhiZ : ⌊(D : ℝ) * r⌋ ≤ ((2 * D : ℕ) : ℤ) := by
            have : (⌊(D : ℝ) * r⌋ : ℝ) ≤ (((2 * D : ℕ) : ℤ) : ℝ) := by
              push_cast; linarith
            exact_mod_cast this
          omega
        exact ⟨hfloor_bound amp.re hre_abs, hfloor_bound amp.im him_abs⟩
      have hN0_eq : ‖φ_approx‖ ^ 2 = ((φVec.map normSqInt).sum : ℝ) / (D : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have h1 : (∑ y : Fin w → Bool, ‖φ_approx.ofLp y‖ ^ 2) =
            ∑ i : Fin (2 ^ w), (normSqInt (φVec.getD i.val (0, 0)) : ℝ) / (D : ℝ) ^ 2 := by
          refine Fintype.sum_equiv (BitString.equivFin w) _ _ fun y => ?_
          exact (normSqInt_eq_norm_sq _ hDr).symm
        rw [h1, ← Finset.sum_div]
        congr 1
        have hfn : φVec.map normSqInt =
            List.ofFn (fun i : Fin (2 ^ w) => normSqInt (φVec.getD i.val (0, 0))) := by
          apply List.ext_getElem (by simp [hφVec_len])
          intro i hi _
          simp only [List.length_map, hφVec_len] at hi
          simp only [List.getElem_map, List.getElem_ofFn]
          rw [List.getD_eq_getElem _ _ (by omega : i < φVec.length)]
        have hsum : (φVec.map normSqInt).sum =
            ∑ i : Fin (2 ^ w), normSqInt (φVec.getD i.val (0, 0)) := by
          rw [hfn, List.sum_ofFn]
        exact_mod_cast hsum.symm
      have hnormOk : (decide ((φVec.map normSqInt).sum ≤ D * D + 8 * 2 ^ w * D) &&
          decide (D * D ≤ (φVec.map normSqInt).sum + 8 * 2 ^ w * D)) = true := by
        have hhalf : 8 * (2 : ℝ) ^ m / (D : ℝ) ≤ 1 / 2 := by
          rw [hDcast]
          exact (sim_error_bound_small (m := m) (T := gs.length) (q := q) (P := P) rfl).2.1
        have hdiff_le : |‖φ_approx‖ - 1| ≤ 2 * (2 : ℝ) ^ w / (D : ℝ) := by
          rw [← hφ_unit, abs_sub_comm]
          exact (abs_norm_sub_norm_le φ φ_approx).trans hφ_close_w
        have hnorm_hi : ‖φ_approx‖ ≤ 3 / 2 := by
          have := (abs_le.mp hdiff_le).2
          have h1 : 2 * (2 : ℝ) ^ w / (D : ℝ) ≤ 8 * (2 : ℝ) ^ m / (D : ℝ) := by
            gcongr
            have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ w := by positivity
            linarith
          linarith
        have hsq_diff : |‖φ_approx‖ ^ 2 - 1| ≤ 8 * (2 : ℝ) ^ w / (D : ℝ) := by
          have hfac : ‖φ_approx‖ ^ 2 - 1 = (‖φ_approx‖ - 1) * (‖φ_approx‖ + 1) := by ring
          rw [hfac, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ ‖φ_approx‖ + 1 by positivity)]
          calc |‖φ_approx‖ - 1| * (‖φ_approx‖ + 1)
              ≤ (2 * (2 : ℝ) ^ w / (D : ℝ)) * (5 / 2) :=
                mul_le_mul hdiff_le (by linarith) (by positivity) (by positivity)
            _ ≤ 8 * (2 : ℝ) ^ w / (D : ℝ) := by
                have hpos : (0 : ℝ) < (2 : ℝ) ^ w / (D : ℝ) := by positivity
                linarith [show (2 * (2 : ℝ) ^ w / (D : ℝ)) * (5 / 2) =
                  5 * ((2 : ℝ) ^ w / (D : ℝ)) by ring,
                  show 8 * (2 : ℝ) ^ w / (D : ℝ) = 8 * ((2 : ℝ) ^ w / (D : ℝ)) by ring]
        rw [hN0_eq, div_sub_one (sq_pos_of_pos hDr).ne', abs_div,
          abs_of_pos (sq_pos_of_pos hDr), div_le_iff₀ (sq_pos_of_pos hDr)] at hsq_diff
        have hmul_eq : 8 * (2 : ℝ) ^ w / (D : ℝ) * (D : ℝ) ^ 2 = 8 * (2 : ℝ) ^ w * (D : ℝ) := by
          rw [sq, ← mul_assoc, div_mul_cancel₀ _ hDr.ne']
        rw [hmul_eq, abs_le] at hsq_diff
        have hDsq : (D : ℝ) * (D : ℝ) = (D : ℝ) ^ 2 := (sq _).symm
        have h1 : (φVec.map normSqInt).sum ≤ D * D + 8 * 2 ^ w * D := by
          have : ((φVec.map normSqInt).sum : ℝ) ≤ ((D * D + 8 * 2 ^ w * D : ℕ) : ℝ) := by
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
            linarith
          exact_mod_cast this
        have h2 : D * D ≤ (φVec.map normSqInt).sum + 8 * 2 ^ w * D := by
          have : ((D * D : ℕ) : ℝ) ≤ (((φVec.map normSqInt).sum + 8 * 2 ^ w * D : ℕ) : ℝ) := by
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
            linarith
          exact_mod_cast this
        simp [h1, h2]
      have hnormOk' := hnormOk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hnormOk'
      have hcoordsOk' : ∀ z ∈ φVec, z.1.natAbs ≤ 2 * D ∧ z.2.natAbs ≤ 2 * D := fun z hz => by
        simpa only [decide_eq_true_eq] using List.all_eq_true.mp hcoordsOk z hz
      refine ⟨htrig, by dsimp only [rawVec]; rw [List.length_map, List.length_range],
        hcoordsOk', hnormOk'.1, hnormOk'.2, ?_⟩
      have hφ_close_m' : ‖φ - intVecToQubits w ((2 : ℝ) ^ P) φVec‖ ≤
        8 * (2 : ℝ) ^ m / (2 : ℝ) ^ P := by
        dsimp only [φ_approx] at hφ_close_m
        rwa [hDcast] at hφ_close_m
      have hdiff := pdqmaPaddedCheck_diff_lt V x htrig φ hφ_unit hφ_close_m'
      have hgt_half : (1 / 2 : ℝ) <
          (((List.range (2 ^ countMeasures gs)).map fun bIdx =>
            branchScaledFloor V.accept x m (2 ^ m) q ((2 ^ m) ^ q)
              (2 ^ (P * (1 + countRots gs))) P_div
              (simBranch (2 ^ m) (cNat : ℤ) (sNat : ℤ) bIdx gs
                (initStateVec (2 ^ m) (2 ^ w) φVec))).sum : ℝ) / (2 ^ P_div : ℝ) := by
        have := (abs_lt.mp hdiff).2
        linarith
      have hcast : ((2 ^ P_div : ℕ) : ℝ) ≤
          ((2 * ((List.range (2 ^ countMeasures gs)).map fun bIdx =>
            branchScaledFloor V.accept x m (2 ^ m) q ((2 ^ m) ^ q)
              (2 ^ (P * (1 + countRots gs))) P_div
              (simBranch (2 ^ m) (cNat : ℤ) (sNat : ℤ) bIdx gs
                (initStateVec (2 ^ m) (2 ^ w) φVec))).sum : ℕ) : ℝ) := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)] at hgt_half
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        linarith
      exact_mod_cast hcast
  have hmem := preimage_pad_mem_NEXP (α := List Bool) (enc := encBits) hB_NP hf_pt hf_ge
  simpa only [encBits_apply, hpre] using hmem

end Papers.arxiv_2403_02543
