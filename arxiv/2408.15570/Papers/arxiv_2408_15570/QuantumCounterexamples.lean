module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "Direct sum theorems beyond
   query complexity", arXiv:2408.15570v1, https://arxiv.org/abs/2408.15570, DOI:
   https://doi.org/10.1109/ISIT63088.2025.11195428. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15570.ClassicalCounterexamples
public import Papers.arxiv_2408_15570.QuantumZeroError
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.LinearCombination
import Papers.arxiv_2408_15570.QuantumCombDefs

/-!
# Stochastic and Quantum Counterexamples to Problem-Independent Zero-Error Thresholds

Zero-`sorry` counterexamples under standard Lean axioms for Section 3 (`Results.tex:127–160`) of
Daiki Suruga, *Direct sum theorems beyond query complexity* (`arXiv:2408.15570v1`):

## Main results

* `not_thm_direct_sum_expec_0_d`, `not_thm_direct_sum_expec_0_r`,
  `not_thm_direct_sum_expec_0_qd`, `not_thm_direct_sum_expec_0_qr`: across all four scenarios
  `C ∈ {D, R, QD, QR}`, when stochastic/quantum oracles are permitted, the literal `μ_min`-only and
  `|Θ|`-only positive-`ε` thresholds of `Thm_direct_sum_expec_0` (`Results.tex:127–144`) do not
  admit any universal constant `c > 0` with `c · C̄([P_C, 0]) ≤ C̄([P_C^1, ε])` (motivating the
  problem-dependent small-`ε` formulation in `Introduction.tex:193–200` and deterministic-oracle
  formulation in `MainResults.lean`).
* `hybridRotZDistProblem`, `not_cor_direct_sum_worst_zero_qd`: refutation of the quantum
  distributional (`C = QD`) zero-error direct-sum claim in `Cor_direct_sum_worst`
  (`Results.tex:150–159`) at fixed error `1 / 100` on `|Θ| = 2` with uniform prior
  (`μ_min = 1 / 2 > 1 / 10`): for every `B ≥ 1`, `QD([P^1, 1 / 100]) ≤ 1` while
  `QD̄([P, 0]) ≥ B`.
-/

public section

namespace Papers.arxiv_2408_15570

open Finset Filter Matrix MeasureTheory Topology
open scoped ComplexOrder ENNReal Kronecker NNReal

/-! ### Part 1: Counterexamples to Problem-Independent Thresholds in `Thm_direct_sum_expec_0` -/

/-- **Counterexample to problem-independent threshold in `Thm_direct_sum_expec_0(i)` (`C = D`)**
(`Results.tex:130–136`, `arXiv:2408.15570v1`): for any `m ≥ 1`, at
`ε = 1 / (4 * (2 : ℝ) ^ (2 * m)) < min(99 / 100, μ_min ^ 2)`, `noisyRevealDistProblem m` satisfies
all standing hypotheses (`|Θ| = 2^m < ∞`, non-trivial uniform prior, `[P_D, 0] ≠ ∅`), yet
`D̄([P_D, 0]) = m` while `D̄([P_D^1, ε]) ≤ 1`. Hence no universal `c > 0` satisfies
`c · D̄([P_D, 0]) ≤ D̄([P_D^1, ε])` across all finite-`Θ` stochastic `DistProblem`s. -/
theorem not_thm_direct_sum_expec_0_d :
    ¬∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) [NeZero m] (hη0 : 0 < (1 : ℝ) / (4 * (2 : ℝ) ^ (2 * m)))
      (hη1 : (1 : ℝ) / (4 * (2 : ℝ) ^ (2 * m)) < 1),
      let P := noisyRevealDistProblem m hη0 hη1
      let ε := (1 : ℝ) / (4 * (2 : ℝ) ^ (2 * m))
      IsNontrivialDist P.dist → (P.feasible 0).Nonempty →
      ε < min (99 / 100) (minSupportProb P.dist ^ 2) →
      c * P.exp 0 ≤ P.expJoint 1 ε := by
  rintro ⟨c, hc, hall⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
  let m : ℕ := k + 1
  have : NeZero m := ⟨Nat.succ_ne_zero k⟩
  let η : ℝ := 1 / (4 * (2 : ℝ) ^ (2 * m))
  have hpow_ge : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
    have h2m : 2 ≤ 2 * m := by omega
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (2 * m) := pow_le_pow_right₀ (by norm_num) h2m
  have hη0 : 0 < η := by dsimp only [η]; positivity
  have hη1 : η < 1 := by dsimp only [η]; rw [div_lt_one (by positivity)]; linarith
  let P := noisyRevealDistProblem m hη0 hη1
  obtain ⟨hnontriv, _, hfeasD, _, hexp0, _, _, _, hjD⟩ := noisyReveal_specs m hη0 hη1
  have hμmin : (1 : ℝ) / (2 : ℝ) ^ m ≤ minSupportProb P.dist := by
    refine le_minSupportProb P.dist fun θ _ ↦ ?_
    change (1 : ℝ) / (2 : ℝ) ^ m ≤
      (uniformProb (Fin m → DFin 2) : Measure (Fin m → DFin 2)).real {θ}
    rw [uniformProb_real_singleton, Fintype.card_pi]; simp
  have hη_lt : η < min (99 / 100) (minSupportProb P.dist ^ 2) := by
    refine lt_min (by dsimp only [η]; rw [div_lt_iff₀ (by positivity)]; linarith) ?_
    have hsq : (1 : ℝ) / (2 : ℝ) ^ (2 * m) ≤ minSupportProb P.dist ^ 2 := by
      have h1 : ((1 : ℝ) / (2 : ℝ) ^ m) ^ 2 = (1 : ℝ) / (2 : ℝ) ^ (2 * m) := by
        rw [div_pow, one_pow, ← pow_mul, mul_comm m 2]
      rw [← h1]; exact pow_le_pow_left₀ (by positivity) hμmin 2
    have hstrict : η < (1 : ℝ) / (2 : ℝ) ^ (2 * m) := by
      dsimp only [η]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    exact hstrict.trans_le hsq
  have hle := hall m hη0 hη1 hnontriv hfeasD hη_lt
  rw [hexp0] at hle
  have h1 : c * (m : ℝ) ≤ 1 := hle.trans hjD
  have h2 : 1 < c * (m : ℝ) := by
    have hck : 1 < (k : ℝ) * c := (div_lt_iff₀ hc).mp hk
    have hkm : (k : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_succ_self k
    nlinarith
  linarith

/-- **Counterexample to problem-independent threshold in `Thm_direct_sum_expec_0(ii)` (`C = R`)**
(`Results.tex:138–143`, `arXiv:2408.15570v1`). -/
theorem not_thm_direct_sum_expec_0_r :
    ¬∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) [NeZero m]
      (hη0 : 0 < (1 : ℝ) / (256 * (2 : ℝ) ^ (2 * m)))
      (hη1 : (1 : ℝ) / (256 * (2 : ℝ) ^ (2 * m)) < 1),
      let P := noisyRevealRandProblem m hη0 hη1
      let ε := (1 : ℝ) / (256 * (2 : ℝ) ^ (2 * m))
      (P.feasible 0).Nonempty →
      ε < 1 / (128 * (Fintype.card (Fin m → DFin 2) : ℝ) ^ 2) →
      c * P.exp 0 ≤ P.expJoint 1 ε := by
  rintro ⟨c, hc, hall⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
  let m : ℕ := k + 1
  have : NeZero m := ⟨Nat.succ_ne_zero k⟩
  let η : ℝ := 1 / (256 * (2 : ℝ) ^ (2 * m))
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := one_le_pow₀ (by norm_num)
  have hη0 : 0 < η := by dsimp only [η]; positivity
  have hη1 : η < 1 := by
    dsimp only [η]; rw [div_lt_one (by positivity)]; linarith
  obtain ⟨_, hfeasR, _, hexp0, _, _, _, hjR, _⟩ := noisyReveal_specs m hη0 hη1
  have hcard_sq : (Fintype.card (Fin m → DFin 2) : ℝ) ^ 2 = (2 : ℝ) ^ (2 * m) := by
    rw [Fintype.card_pi]
    simp only [card_dFin, prod_const, card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, mul_comm m 2]
  have hη_lt : η < 1 / (128 * (Fintype.card (Fin m → DFin 2) : ℝ) ^ 2) := by
    rw [hcard_sq]
    dsimp only [η]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hle := hall m hη0 hη1 hfeasR hη_lt
  rw [hexp0] at hle
  have h1 : c * (m : ℝ) ≤ 1 := hle.trans hjR
  have hck : 1 < (k : ℝ) * c := (div_lt_iff₀ hc).mp hk
  have hkm : (k : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_succ_self k
  nlinarith

/-- **Counterexample to problem-independent threshold in `Thm_direct_sum_expec_0(i)` (`C = QD`)**
(`Results.tex:130–136`, `arXiv:2408.15570v1`). -/
theorem not_thm_direct_sum_expec_0_qd :
    ¬∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) [NeZero m] (hη0 : 0 < (1 : ℝ) / (4 * (2 : ℝ) ^ (2 * m)))
      (hη1 : (1 : ℝ) / (4 * (2 : ℝ) ^ (2 * m)) < 1),
      let P := QDistProblem.ofClassical (noisyRevealDistProblem m hη0 hη1)
      let ε := (1 : ℝ) / (4 * (2 : ℝ) ^ (2 * m))
      IsNontrivialDist P.dist → (P.feasible 0).Nonempty →
      ε < min (99 / 100) (minSupportProb P.dist ^ 2) →
      c * P.exp 0 ≤ P.expJoint 1 ε := by
  rintro ⟨c, hc, hall⟩
  refine not_thm_direct_sum_expec_0_d ⟨c, hc, fun m _ hη0 hη1 hnontriv hfeasD hlt ↦ ?_⟩
  let PD := noisyRevealDistProblem m hη0 hη1
  let QD := QDistProblem.ofClassical PD
  let ε := (1 : ℝ) / (4 * (2 : ℝ) ^ (2 * m))
  have hε : 0 < ε := hη0
  have hq_feas0 : (QD.feasible 0).Nonempty := by
    obtain ⟨π, hπ⟩ := hfeasD
    have hπ' : π.distErrorProb PD.oracle PD.target PD.dist ≤ 0 := hπ
    refine ⟨QuantumAlg.ofClassicalAlg π, ?_⟩
    change (QuantumAlg.ofClassicalAlg π).distErrorProb _ _ _ ≤ 0
    simpa [QD] using hπ'
  have hle := hall m hη0 hη1 hnontriv hq_feas0 hlt
  rw [exp_ofClassical_zero_eq_qd PD hfeasD] at hle
  have hj_le : QD.expJoint 1 ε ≤ PD.expJoint 1 ε := by
    have h1 : QD.expJoint 1 ε ≤ QD.expCoord 1 (ε / (1 : ℕ)) := by
      have : Nonempty (QD.feasibleCoord 1 (ε / (1 : ℕ))) :=
        (QD.feasibleCoord_nonempty 1 (QD.feasible_pos _ (by simpa using hε))).to_subtype
      exact le_ciInf fun ⟨π, hπ⟩ ↦
        ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
          (⟨π, QD.feasibleCoord_div_subset_feasibleJoint Nat.one_pos ε hπ⟩ : QD.feasibleJoint 1 ε)
    have h2 : QD.expCoord 1 (ε / (1 : ℕ)) = QD.exp ε := by
      rw [Nat.cast_one, div_one, prop_equal_qd QD 1 (QD.feasible_pos ε hε), Nat.cast_one, one_mul]
    have h3 : QD.exp ε ≤ PD.exp ε := QDistProblem.exp_ofClassical_le PD (PD.feasible_pos ε hε)
    have h4 : PD.exp ε = PD.expJoint 1 ε := by
      have hfeasC := PD.feasible_pos ε hε
      have heqJ : PD.feasibleJoint 1 ε = PD.feasibleCoord 1 ε :=
        Set.Subset.antisymm (PD.feasibleJoint_subset_feasibleCoord 1 ε)
          (by simpa using PD.feasibleCoord_div_subset_feasibleJoint Nat.one_pos ε)
      have hc1 : PD.expCoord 1 ε = PD.exp ε := by
        simpa using prop_equal_go PD 1 hfeasC
      rw [← hc1, DistProblem.expCoord_eq_iInf, DistProblem.expJoint_eq_iInf, heqJ]
    linarith
  exact hle.trans hj_le

/-- **Counterexample to problem-independent threshold in `Thm_direct_sum_expec_0(ii)` (`C = QR`)**
(`Results.tex:138–143`, `arXiv:2408.15570v1`). -/
theorem not_thm_direct_sum_expec_0_qr :
    ¬∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) [NeZero m]
      (hη0 : 0 < (1 : ℝ) / (256 * (2 : ℝ) ^ (2 * m)))
      (hη1 : (1 : ℝ) / (256 * (2 : ℝ) ^ (2 * m)) < 1),
      let P := QRandProblem.ofClassical (noisyRevealRandProblem m hη0 hη1)
      let ε := (1 : ℝ) / (256 * (2 : ℝ) ^ (2 * m))
      (P.feasible 0).Nonempty →
      ε < 1 / (128 * (Fintype.card (Fin m → DFin 2) : ℝ) ^ 2) →
      c * P.exp 0 ≤ P.expJoint 1 ε := by
  rintro ⟨c, hc, hall⟩
  refine not_thm_direct_sum_expec_0_r ⟨c, hc, fun m _ hη0 hη1 hfeasR hlt ↦ ?_⟩
  let PR := noisyRevealRandProblem m hη0 hη1
  let QR := QRandProblem.ofClassical PR
  let ε := (1 : ℝ) / (256 * (2 : ℝ) ^ (2 * m))
  have hε : 0 < ε := hη0
  have hq_feas0 : (QR.feasible 0).Nonempty := by
    obtain ⟨π, hπ⟩ := hfeasR
    refine ⟨QuantumAlg.ofClassicalAlg π, fun θ ↦ ?_⟩
    have hπ' : π.errorProbAt PR.oracle PR.target θ ≤ 0 := hπ θ
    change (QuantumAlg.ofClassicalAlg π).errorProbAt _ _ θ ≤ 0
    simpa [QR] using hπ'
  have hle := hall m hη0 hη1 hq_feas0 hlt
  rw [exp_ofClassical_zero_eq_qr PR hfeasR] at hle
  have hj_le : QR.expJoint 1 ε ≤ PR.expJoint 1 ε := by
    have h1 : QR.expJoint 1 ε ≤ QR.expCoord 1 (ε / (1 : ℕ)) := by
      have : Nonempty (QR.feasibleCoord 1 (ε / (1 : ℕ))) :=
        (QR.feasibleCoord_nonempty 1 (QR.feasible_pos _ (by simpa using hε))).to_subtype
      exact le_ciInf fun ⟨π, hπ⟩ ↦
        ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact Real.iSup_nonneg fun _ ↦
          σ.1.expectedCost_nonneg _ _⟩
          (⟨π, QR.feasibleCoord_div_subset_feasibleJoint Nat.one_pos ε hπ⟩ : QR.feasibleJoint 1 ε)
    have h2 : QR.expCoord 1 (ε / (1 : ℕ)) = QR.exp ε := by
      rw [Nat.cast_one, div_one, prop_equal_qr QR 1 (QR.feasible_pos ε hε), Nat.cast_one, one_mul]
    have h3 : QR.exp ε ≤ PR.exp ε := QRandProblem.exp_ofClassical_le PR (PR.feasible_pos ε hε)
    have h4 : PR.exp ε = PR.expJoint 1 ε := by
      have hfeasC := PR.feasible_pos ε hε
      have heqJ : PR.feasibleJoint 1 ε = PR.feasibleCoord 1 ε :=
        Set.Subset.antisymm (PR.feasibleJoint_subset_feasibleCoord 1 ε)
          (by simpa using PR.feasibleCoord_div_subset_feasibleJoint Nat.one_pos ε)
      have hc1 : PR.expCoord 1 ε = PR.exp ε := by
        simpa using prop_direct_sum_randomized_go PR 1 hfeasC
      rw [← hc1, RandProblem.expCoord_eq_iInf, RandProblem.expJoint_eq_iInf, heqJ]
    linarith
  exact hle.trans hj_le

/-! ### Part 2: Hybrid Coherent-Rotation / Z-Channel Refutation of `Cor_direct_sum_worst` (`QD`) -/

/-- Planar `2 × 2` real-angle unitary rotation `[[cos β, -sin β], [sin β, cos β]]`. -/
noncomputable def rotMat (β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (Real.cos β : ℂ)
    | 0, 1 => -(Real.sin β : ℂ)
    | 1, 0 => (Real.sin β : ℂ)
    | 1, 1 => (Real.cos β : ℂ)

private theorem rotMat_zero : rotMat 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat]

private theorem rotMat_unitary (β : ℝ) : (rotMat β)ᴴ * rotMat β = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, conjTranspose_apply, rotMat,
      Matrix.of_apply, Matrix.one_apply, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      ↓reduceIte, Complex.star_def, map_neg, Complex.conj_ofReal]
  · norm_cast; linear_combination Real.cos_sq_add_sin_sq β
  · ring
  · ring
  · norm_cast; linear_combination Real.cos_sq_add_sin_sq β

private theorem rotMat_mul (β₁ β₂ : ℝ) : rotMat β₁ * rotMat β₂ = rotMat (β₁ + β₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, rotMat, Matrix.of_apply,
      Real.cos_add, Real.sin_add] <;>
    push_cast <;> ring

private noncomputable abbrev rotChan (β : ℝ) : QuantumChannel (Fin 2) (Fin 2) :=
  QuantumChannel.ofIsometry (rotMat β) (rotMat_unitary β)

private noncomputable def zMixedState : DensityState (Fin 2) where
  mat := Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 / 50 : ℂ) else (49 / 50 : ℂ)
  isDensity := by
    refine ⟨?_, ?_⟩
    · have heq : (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 / 50 : ℂ) else (49 / 50 : ℂ)) =
          (Matrix.diagonal fun i : Fin 2 ↦
            if i = 0 then (Real.sqrt (1 / 50) : ℂ) else (Real.sqrt (49 / 50) : ℂ))ᴴ *
          Matrix.diagonal fun i : Fin 2 ↦
            if i = 0 then (Real.sqrt (1 / 50) : ℂ) else (Real.sqrt (49 / 50) : ℂ) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
            Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
            ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        · simp only [mul_zero, add_zero, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 50)]
          norm_num
        · norm_num
        · norm_num
        · simp only [← Complex.ofReal_mul,
            Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 49 / 50)]
          norm_num
      rw [heq]; exact posSemidef_conjTranspose_mul_self _
    · simp [Matrix.trace, Fin.sum_univ_two]; norm_num

private noncomputable def ctrlChannel (Φf Φt : QuantumChannel (Fin 2) (Fin 2)) :
    QuantumChannel (Bool × Fin 2) (Fin 2) where
  rank := Φf.rank + Φt.rank
  kraus r :=
    match finSumFinEquiv.symm r with
    | Sum.inl rf => Matrix.of fun y bx ↦ if bx.1 = false then Φf.kraus rf y bx.2 else 0
    | Sum.inr rt => Matrix.of fun y bx ↦ if bx.1 = true then Φt.kraus rt y bx.2 else 0
  trace_preserving := by
    ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
    rw [QuantumCPMap.dualOne_eq_sum, Matrix.sum_apply]
    dsimp only
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply]
    have hf := congrFun (congrFun Φf.trace_preserving x₁) x₂
    have ht := congrFun (congrFun Φt.trace_preserving x₁) x₂
    rw [QuantumCPMap.dualOne_eq_sum, Matrix.sum_apply] at hf ht
    cases b₁ <;> cases b₂
    · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.mul_apply, conjTranspose_apply,
        Matrix.of_apply, star_zero, zero_mul, sum_const_zero, add_zero]
      simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] using hf
    · simp [Matrix.mul_apply, conjTranspose_apply]
    · simp [Matrix.mul_apply, conjTranspose_apply]
    · simp only [↓reduceIte, Bool.true_eq_false, Matrix.mul_apply, conjTranspose_apply,
        Matrix.of_apply, star_zero, zero_mul, sum_const_zero, zero_add]
      simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] using ht

private theorem apply_ctrlChannel {Φf Φt : QuantumChannel (Fin 2) (Fin 2)}
    (ρ : Matrix (Bool × Fin 2) (Bool × Fin 2) ℂ) :
    (ctrlChannel Φf Φt).apply ρ =
      Φf.apply (Matrix.of fun x₁ x₂ ↦ ρ (false, x₁) (false, x₂)) +
        Φt.apply (Matrix.of fun x₁ x₂ ↦ ρ (true, x₁) (true, x₂)) := by
  ext y₁ y₂
  simp_rw [QuantumChannel.apply_eq_cpApply, QuantumCPMap.apply_eq_sum]
  dsimp only [ctrlChannel]
  rw [Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply, Matrix.sum_apply]
  change (∑ c : Fin (Φf.rank + Φt.rank), _) = _
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply]
  congr 1
  · refine sum_congr rfl fun rf _ ↦ ?_
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.of_apply,
      conjTranspose_apply, ↓reduceIte, Bool.true_eq_false, zero_mul, sum_const_zero, zero_add,
      star_zero, mul_zero]
  · refine sum_congr rfl fun rt _ ↦ ?_
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.of_apply,
      conjTranspose_apply, ↓reduceIte, Bool.false_eq_true, zero_mul, sum_const_zero, add_zero,
      star_zero, mul_zero]

private theorem amplified_ctrlChannel_kraus_inl (anc : ℕ)
    (Φf Φt : QuantumChannel (Fin 2) (Fin 2)) (rf : Fin Φf.rank) :
    ((ctrlChannel Φf Φt).amplified anc).kraus (finSumFinEquiv (Sum.inl rf)) =
      Matrix.reindex (QuantumChannel.ancProdEquiv anc (Fin 2)).symm
        (QuantumChannel.ancProdEquiv anc (Bool × Fin 2)).symm
        ((1 : Matrix (Fin anc) (Fin anc) ℂ) ⊗ₖ
          Matrix.of fun y bx ↦ if bx.1 = false then Φf.kraus rf y bx.2 else 0) := by
  refine (QuantumChannel.kraus_amplified anc (ctrlChannel Φf Φt)
    (finSumFinEquiv (Sum.inl rf))).trans ?_
  dsimp only [ctrlChannel]
  rw [Equiv.symm_apply_apply]

private theorem amplified_ctrlChannel_kraus_inr (anc : ℕ)
    (Φf Φt : QuantumChannel (Fin 2) (Fin 2)) (rt : Fin Φt.rank) :
    ((ctrlChannel Φf Φt).amplified anc).kraus (finSumFinEquiv (Sum.inr rt)) =
      Matrix.reindex (QuantumChannel.ancProdEquiv anc (Fin 2)).symm
        (QuantumChannel.ancProdEquiv anc (Bool × Fin 2)).symm
        ((1 : Matrix (Fin anc) (Fin anc) ℂ) ⊗ₖ
          Matrix.of fun y bx ↦ if bx.1 = true then Φt.kraus rt y bx.2 else 0) := by
  refine (QuantumChannel.kraus_amplified anc (ctrlChannel Φf Φt)
    (finSumFinEquiv (Sum.inr rt))).trans ?_
  dsimp only [ctrlChannel]
  rw [Equiv.symm_apply_apply]

/-- Hybrid coherent-rotation + Z-channel quantum oracle on `DFin 2` with rotation parameter
`N ≥ 1` (`α = π / (2 N)`). -/
noncomputable def hybridRotZOracle (N : ℕ) :
    QuantumOracle (DFin 2) (Bool × Fin 2) (Fin 2) where
  chan θ :=
    if θ.ofDFin = 0 then
      ctrlChannel (rotChan 0) (QuantumChannel.constState (Fin 2) (DensityState.basis 0))
    else
      ctrlChannel (rotChan (Real.pi / (2 * (N : ℝ))))
        (QuantumChannel.constState (Fin 2) zMixedState)
  continuous_apply _ := continuous_of_discreteTopology

private abbrev rotLeafOp : Fin 2 → QuantumCPMap (Fin 2) Unit := fun y ↦
  { rank := 1, kraus _ := Matrix.single () y 1 }

private theorem rotLeafOp_tp : IsTracePreservingFamily rotLeafOp := by
  ext i j; rw [Matrix.sum_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [rotLeafOp, QuantumCPMap.dualOne_eq_sum, Finset.univ_unique]

private theorem rotLeafOp_apply_single (y i : Fin 2) :
    ((rotLeafOp y).apply (Matrix.single i i (1 : ℂ))).trace = if y = i then 1 else 0 := by
  fin_cases y <;> fin_cases i <;>
    simp [rotLeafOp, QuantumCPMap.apply_eq_sum, Matrix.trace, Finset.univ_unique]

private noncomputable abbrev rotPrepFalse :
    QuantumCPMap (Fin 2) (Fin (1 * Fintype.card (Bool × Fin 2))) where
  rank := 1
  kraus _ := Matrix.of fun j x ↦
    if j = (QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (false, x)) then 1 else 0

private theorem rotPrepFalse_tp : IsTracePreservingFamily (fun _ : Fin 1 ↦ rotPrepFalse) := by
  rw [isTracePreservingFamily_iff, Finset.univ_unique, sum_singleton]; ext x₁ x₂
  simp only [rotPrepFalse, QuantumCPMap.dualOne_eq_sum, Finset.univ_unique, sum_singleton,
    Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases hx : x₁ = x₂
  · subst hx
    rw [sum_eq_single ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (false, x₁)))
      (fun j _ hj ↦ by simp [hj]) (by simp)]; simp
  · simp only [hx, ↓reduceIte]; refine sum_eq_zero fun j _ ↦ ?_
    by_cases h1 : j = (QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (false, x₁))
    · subst h1; simp [hx]
    · simp [h1]

private noncomputable abbrev rotUnbox :
    QuantumCPMap (Fin (1 * Fintype.card (Fin 2))) (Fin 2) where
  rank := 1
  kraus _ := Matrix.of fun y k' ↦
    if k' = (QuantumChannel.ancProdEquiv 1 (Fin 2)).symm (0, y) then 1 else 0

private theorem rotUnbox_tp : IsTracePreservingFamily (fun _ : Fin 1 ↦ rotUnbox) := by
  rw [isTracePreservingFamily_iff, Finset.univ_unique, sum_singleton]; ext k₁ k₂
  simp only [rotUnbox, QuantumCPMap.dualOne_eq_sum, Finset.univ_unique, sum_singleton,
    Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rcases hk₁ : QuantumChannel.ancProdEquiv 1 (Fin 2) k₁ with ⟨a₁, y₁⟩
  rcases hk₂ : QuantumChannel.ancProdEquiv 1 (Fin 2) k₂ with ⟨a₂, y₂⟩
  cases Subsingleton.elim a₁ 0; cases Subsingleton.elim a₂ 0
  have hk₁' : k₁ = (QuantumChannel.ancProdEquiv 1 (Fin 2)).symm (0, y₁) := by rw [← hk₁]; simp
  have hk₂' : k₂ = (QuantumChannel.ancProdEquiv 1 (Fin 2)).symm (0, y₂) := by rw [← hk₂]; simp
  rw [hk₁', hk₂']; fin_cases y₁ <;> fin_cases y₂ <;> simp

private abbrev rotInit0 : QuantumCPMap (Fin 1) (Fin 2) :=
  { rank := 1, kraus _ := Matrix.single 0 0 1 }

private theorem rotInit0_tp : IsTracePreservingFamily (fun _ : Fin 1 ↦ rotInit0) := by
  rw [isTracePreservingFamily_iff, Finset.univ_unique, sum_singleton]; ext i j
  cases Subsingleton.elim i 0; cases Subsingleton.elim j 0
  simp [rotInit0, QuantumCPMap.dualOne_eq_sum, Finset.univ_unique]

private theorem posSemidef_single_fin2 (i : Fin 2) :
    (Matrix.single i i (1 : ℂ)).PosSemidef := by
  have h1 : Matrix.single i i (1 : ℂ) =
      (Matrix.single i i (1 : ℂ))ᴴ * Matrix.single i i (1 : ℂ) := by simp
  rw [h1]; exact posSemidef_conjTranspose_mul_self _

private noncomputable def iterRotTree :
    ℕ → QuantumTree Unit (Bool × Fin 2) (Fin 2) Unit (EuclideanSpace ℝ (Fin 1)) 2
  | 0 => .halt 2 rotLeafOp rotLeafOp_tp fun y ↦ EuclideanSpace.single 0 (y.val : ℝ)
  | k + 1 =>
      .measure 1 _ (fun _ ↦ rotPrepFalse) rotPrepFalse_tp fun _ ↦
        .call 1 () (.measure 1 2 (fun _ ↦ rotUnbox) rotUnbox_tp fun _ ↦ iterRotTree k)

private noncomputable def startRotTree (N : ℕ) :
    QuantumTree Unit (Bool × Fin 2) (Fin 2) Unit (EuclideanSpace ℝ (Fin 1)) 1 :=
  .measure 1 2 (fun _ ↦ rotInit0) rotInit0_tp fun _ ↦ iterRotTree N

private theorem iterRotTree_errorProb (β : ℝ) (Φt : QuantumChannel (Fin 2) (Fin 2))
    (S : Set (DensityState Unit × EuclideanSpace ℝ (Fin 1))) :
    ∀ (k : ℕ) (γ : ℝ),
      (iterRotTree k).errorProb (fun _ ↦ ctrlChannel (rotChan β) Φt) S
        (rotMat γ * Matrix.single 0 0 1 * (rotMat γ)ᴴ) =
      (iterRotTree 0).errorProb (fun _ ↦ ctrlChannel (rotChan β) Φt) S
        (rotMat (γ + (k : ℝ) * β) * Matrix.single 0 0 1 * (rotMat (γ + (k : ℝ) * β))ᴴ) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro γ
    conv_lhs =>
      dsimp only [iterRotTree]
      simp only [QuantumTree.errorProb_measure, QuantumTree.errorProb_call,
        Finset.univ_unique, Fin.default_eq_zero, sum_singleton]
    let ργ : Matrix (Fin 2) (Fin 2) ℂ :=
      rotMat γ * (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℂ) * (rotMat γ)ᴴ
    have hstep : rotUnbox.apply (((ctrlChannel (rotChan β) Φt).amplified 1).apply
        (rotPrepFalse.apply ργ)) =
        rotMat (γ + β) * Matrix.single 0 0 1 * (rotMat (γ + β))ᴴ := by
      ext y₁ y₂
      simp only [rotUnbox, rotPrepFalse, QuantumCPMap.apply_eq_sum, Finset.univ_unique,
        sum_singleton, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
      rw [sum_eq_single ((QuantumChannel.ancProdEquiv 1 (Fin 2)).symm (0, y₂))
          (fun k₂ _ hk₂ ↦ by simp [hk₂]) (by simp),
        sum_eq_single ((QuantumChannel.ancProdEquiv 1 (Fin 2)).symm (0, y₁))
          (fun k₁ _ hk₁ ↦ by simp [hk₁]) (by simp)]
      simp only [↓reduceIte, one_mul, star_one, mul_one]
      rw [QuantumChannel.apply_amplified_eq]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Equiv.apply_symm_apply, Matrix.of_apply, apply_ctrlChannel]
      let K : Matrix (Fin (1 * Fintype.card (Bool × Fin 2))) (Fin 2) ℂ :=
        Matrix.of fun j x ↦
          if j = (QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (false, x))
            then 1 else 0
      have htrue0 : (Matrix.of fun x₁ x₂ : Fin 2 ↦
          (K * ργ * Kᴴ)
            ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (true, x₁)))
            ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (true, x₂)))) = 0 := by
        ext x₁ x₂
        simp only [K, Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.zero_apply]
        refine sum_eq_zero fun z₂ _ ↦ ?_
        rw [sum_eq_zero fun z₁ _ ↦ by
          have hne1 : (QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (true, x₁)) ≠
              (QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (false, z₁)) := fun hc ↦ by
            have := (QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm.injective hc
            simp at this
          simp [hne1]]
        simp
      have hfalse_eq : (Matrix.of fun x₁ x₂ : Fin 2 ↦
          (K * ργ * Kᴴ)
            ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (false, x₁)))
            ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (false, x₂)))) = ργ := by
        ext x₁ x₂
        simp only [K, Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply]
        rw [sum_eq_single x₂ (fun z₂ _ hz₂ ↦ by
            have hne : (QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (false, x₂)) ≠
                (QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (false, z₂)) :=
              fun hc ↦ hz₂ ((Prod.mk.inj (Prod.mk.inj
                ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm.injective hc)).2).2.symm)
            simp [hne]) (by simp),
          sum_eq_single x₁ (fun z₁ _ hz₁ ↦ by
            have hne : (QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (false, x₁)) ≠
                (QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (false, z₁)) :=
              fun hc ↦ hz₁ ((Prod.mk.inj (Prod.mk.inj
                ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm.injective hc)).2).2.symm)
            simp [hne]) (by simp)]
        simp
      change ((rotChan β).apply (Matrix.of fun x₁ x₂ ↦
          (K * ργ * Kᴴ)
            ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (false, x₁)))
            ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (false, x₂)))) +
        Φt.apply (Matrix.of fun x₁ x₂ ↦
          (K * ργ * Kᴴ)
            ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (true, x₁)))
            ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (true, x₂))))) y₁ y₂ = _
      rw [htrue0, hfalse_eq]
      have h0 : Φt.apply 0 = 0 := Φt.toQuantumCPMap.apply_zero
      rw [Matrix.add_apply, h0, Matrix.zero_apply, add_zero]
      have hiso : (rotChan β).apply ργ =
          rotMat (γ + β) * Matrix.single 0 0 1 * (rotMat (γ + β))ᴴ := by
        dsimp only [rotChan, ργ]
        rw [QuantumChannel.apply_ofIsometry]
        calc rotMat β * (rotMat γ * Matrix.single 0 0 1 * (rotMat γ)ᴴ) * (rotMat β)ᴴ
            = (rotMat β * rotMat γ) * Matrix.single 0 0 1 * (rotMat β * rotMat γ)ᴴ := by
              simp [conjTranspose_mul, Matrix.mul_assoc]
          _ = rotMat (γ + β) * Matrix.single 0 0 1 * (rotMat (γ + β))ᴴ := by
              rw [rotMat_mul, add_comm β γ]
      exact congrFun (congrFun hiso y₁) y₂
    have hang_eq : (γ + β) + (k : ℝ) * β = γ + ((k + 1 : ℕ) : ℝ) * β := by push_cast; ring
    change (iterRotTree k).errorProb _ S
      (rotUnbox.apply (((ctrlChannel (rotChan β) Φt).amplified 1).apply
        (rotPrepFalse.apply ργ))) = _
    rw [hstep, ih (γ + β), hang_eq]

private theorem startRotTree_zero_error (N : ℕ) [NeZero N] (θ : DFin 2) :
    (startRotTree N).errorProb (fun _ ↦ (hybridRotZOracle N).chan θ)
      (Set.univ ×ˢ {EuclideanSpace.single 0 (θ.ofDFin.val : ℝ)}) initAncilla = 0 := by
  classical
  have hinit : rotInit0.apply initAncilla = rotMat 0 * Matrix.single 0 0 1 * (rotMat 0)ᴴ := by
    rw [rotMat_zero, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotInit0, QuantumCPMap.apply_eq_sum, initAncilla_eq_one,
      Finset.univ_unique]
  dsimp only [startRotTree]
  rw [QuantumTree.errorProb_measure, Finset.univ_unique, sum_singleton, hinit]
  rcases θ with ⟨i⟩
  fin_cases i
  · simp only [hybridRotZOracle, Fin.zero_eta, ↓reduceIte]
    rw [iterRotTree_errorProb 0 _ _ N 0]
    simp only [mul_zero, add_zero, rotMat_zero, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
    dsimp only [iterRotTree]
    rw [QuantumTree.errorProb_halt_subsingleton _ _ (DensityState.basis ()) 2 rotLeafOp
      rotLeafOp_tp _ (posSemidef_single_fin2 0), Fin.sum_univ_two]
    simp [rotLeafOp_apply_single]
  · simp only [hybridRotZOracle, Fin.mk_one, one_ne_zero, ↓reduceIte]
    rw [iterRotTree_errorProb (Real.pi / (2 * (N : ℝ))) _ _ N 0]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hang : 0 + (N : ℝ) * (Real.pi / (2 * (N : ℝ))) = Real.pi / 2 := by
      field_simp [hN0]; ring
    rw [hang]
    have hmat : rotMat (Real.pi / 2) * Matrix.single 0 0 1 * (rotMat (Real.pi / 2))ᴴ =
        Matrix.single (1 : Fin 2) 1 (1 : ℂ) := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [rotMat, Real.cos_pi_div_two, Real.sin_pi_div_two, Matrix.mul_apply,
          Fin.sum_univ_two, conjTranspose_apply]
    rw [hmat]
    dsimp only [iterRotTree]
    rw [QuantumTree.errorProb_halt_subsingleton _ _ (DensityState.basis ()) 2 rotLeafOp
      rotLeafOp_tp _ (posSemidef_single_fin2 1), Fin.sum_univ_two]
    simp [rotLeafOp_apply_single]

/-- Quantum distributional problem `P_{QD}` on `DFin 2` (`|Θ| = 2`, uniform prior
`μ_min = 1 / 2 > 1 / 10`) with `hybridRotZOracle N`. -/
noncomputable def hybridRotZDistProblem (N : ℕ) [NeZero N] :
    QDistProblem (DFin 2) (Bool × Fin 2) (Fin 2) Unit 1 where
  target θ := Set.univ ×ˢ {EuclideanSpace.single 0 (θ.ofDFin.val : ℝ)}
  measurableSet_target := by
    have heq : {q : DFin 2 × (DensityState Unit × EuclideanSpace ℝ (Fin 1)) |
        q.2 ∈ Set.univ ×ˢ ({EuclideanSpace.single 0 (q.1.ofDFin.val : ℝ)} : Set _)} =
        ⋃ θ : DFin 2, ({θ} : Set _) ×ˢ
          (Set.univ ×ˢ ({EuclideanSpace.single 0 (θ.ofDFin.val : ℝ)} : Set _)) := by
      ext ⟨θ, _, v⟩; simp
    rw [heq]
    exact MeasurableSet.iUnion fun θ ↦
      (measurableSet_singleton θ).prod (MeasurableSet.univ.prod (measurableSet_singleton _))
  oracle := hybridRotZOracle N
  dist := uniformProb (DFin 2)
  feasible_pos ε hε := by
    refine ⟨QuantumAlg.ofTree (startRotTree N), ?_⟩
    rw [QuantumAlg.distErrorProb_eq_integral, integral_fintype_prob]
    simp [startRotTree_zero_error, hε.le]

private theorem oneQueryZTree_spec (N : ℕ) [NeZero N] :
    let P := hybridRotZDistProblem N
    P.worstJoint 1 (1 / 100) ≤ 1 := by
  classical
  intro P
  let prepTrue : QuantumCPMap (Fin 1) (Fin (1 * Fintype.card (Bool × Fin 2))) :=
    { rank := 1
      kraus _ := Matrix.single
        ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (true, 0))) 0 1 }
  have hTPp : IsTracePreservingFamily (fun _ : Fin 1 ↦ prepTrue) := by
    rw [isTracePreservingFamily_iff, Finset.univ_unique, sum_singleton]
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    simp only [prepTrue, QuantumCPMap.dualOne_eq_sum, Finset.univ_unique, sum_singleton,
      Matrix.mul_apply, conjTranspose_apply, Matrix.single_apply, Matrix.one_apply_eq]
    rw [sum_eq_single ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (true, 0)))
      (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
    simp
  let measOut : Fin 2 → QuantumCPMap (Fin (1 * Fintype.card (Fin 2))) Unit := fun y ↦
    { rank := 1
      kraus _ := Matrix.single () ((QuantumChannel.ancProdEquiv 1 (Fin 2)).symm (0, y)) 1 }
  have hTPm : IsTracePreservingFamily measOut := by
    rw [isTracePreservingFamily_iff]
    ext k₁ k₂
    rw [Matrix.sum_apply, Fin.sum_univ_two]
    rcases hk₁ : QuantumChannel.ancProdEquiv 1 (Fin 2) k₁ with ⟨a₁, y₁⟩
    rcases hk₂ : QuantumChannel.ancProdEquiv 1 (Fin 2) k₂ with ⟨a₂, y₂⟩
    have ha₁ : a₁ = 0 := Subsingleton.elim a₁ 0
    have ha₂ : a₂ = 0 := Subsingleton.elim a₂ 0
    subst ha₁ ha₂
    have hk₁' : k₁ = (QuantumChannel.ancProdEquiv 1 (Fin 2)).symm (0, y₁) := by rw [← hk₁]; simp
    have hk₂' : k₂ = (QuantumChannel.ancProdEquiv 1 (Fin 2)).symm (0, y₂) := by rw [← hk₂]; simp
    rw [hk₁', hk₂']
    fin_cases y₁ <;> fin_cases y₂ <;>
      simp [measOut, QuantumCPMap.dualOne_eq_sum, Finset.univ_unique]
  let t₁ : QuantumTree Unit (Bool × Fin 2) (Fin 2) Unit (EuclideanSpace ℝ (Fin 1)) 1 :=
    .measure 1 _ (fun _ ↦ prepTrue) hTPp fun _ ↦
      .call 1 () (.halt 2 measOut hTPm fun y ↦ EuclideanSpace.single 0 (y.val : ℝ))
  have ht₁_depth : t₁.queryDepth = 1 := by simp [t₁]
  have hneq01 : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) ≠
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    change (Pi.single (0 : Fin 1) (0 : ℝ) : Fin 1 → ℝ) 0 =
      (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) 0 at h0
    norm_num at h0
  have hprep_mat : prepTrue.apply initAncilla =
      Matrix.single ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (true, 0)))
        ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (true, 0))) 1 := by
    ext k₁ k₂
    simp only [prepTrue, QuantumCPMap.apply_eq_sum, Finset.univ_unique, sum_singleton,
      Matrix.mul_apply, conjTranspose_apply, Matrix.single_apply, initAncilla_eq_one,
      Matrix.one_apply_eq, Fin.default_eq_zero]
    by_cases h1 : (QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (true, 0)) = k₁ <;>
      by_cases h2 : (QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (true, 0)) = k₂ <;>
      simp [h1, h2]
  have htrue_sub : (Matrix.of fun x₁ x₂ : Fin 2 ↦
      (Matrix.single ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (true, 0)))
        ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (true, 0))) (1 : ℂ))
        ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (true, x₁)))
        ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (true, x₂)))) =
      Matrix.single 0 0 1 := by
    ext x₁ x₂
    fin_cases x₁ <;> fin_cases x₂ <;> simp [Matrix.single_apply]
  have hfalse_sub : (Matrix.of fun x₁ x₂ : Fin 2 ↦
      (Matrix.single ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (true, 0)))
        ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (true, 0))) (1 : ℂ))
        ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (false, x₁)))
        ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (false, x₂)))) = 0 := by
    ext x₁ x₂
    simp only [Matrix.of_apply, Matrix.single_apply, Matrix.zero_apply]
    have hne : (QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (true, 0)) ≠
        (QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (false, x₁)) := fun hc ↦ by
      have := (QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm.injective hc
      simp at this
    simp only [hne, false_and, ↓reduceIte]
  have herr0 : t₁.errorProb (fun _ ↦ P.oracle.chan ⟨0⟩) (P.target ⟨0⟩) initAncilla = 0 := by
    change ∑ _a : Fin 1, (QuantumTree.halt 2 measOut hTPm
        (fun y ↦ EuclideanSpace.single 0 (y.val : ℝ))).errorProb
      (fun _ ↦ P.oracle.chan ⟨0⟩) (P.target ⟨0⟩)
      (((P.oracle.chan ⟨0⟩).amplified 1).apply (prepTrue.apply initAncilla)) = 0
    rw [Finset.univ_unique, sum_singleton, hprep_mat]
    have hpsd := (((P.oracle.chan ⟨0⟩).amplified 1).posSemidef_apply
      (hprep_mat ▸ (prepTrue.posSemidef_apply posSemidef_initAncilla)))
    rw [QuantumTree.errorProb_halt_subsingleton _ _ (DensityState.basis ()) 2 measOut hTPm _ hpsd,
      Fin.sum_univ_two]
    have hm0 : (DensityState.basis (), EuclideanSpace.single 0 ((0 : Fin 2).val : ℝ)) ∈
        P.target ⟨0⟩ := by simp [P, hybridRotZDistProblem]
    have hm1 : (DensityState.basis (), EuclideanSpace.single 0 ((1 : Fin 2).val : ℝ)) ∉
        P.target ⟨0⟩ := by simp [P, hybridRotZDistProblem, hneq01.symm]
    simp only [hm0, ↓reduceIte, hm1, zero_add]
    have htr0 : ((measOut 1).apply (((P.oracle.chan ⟨0⟩).amplified 1).apply
        (Matrix.single ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (true, 0)))
          ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (true, 0))) 1))).trace = 0 := by
      simp only [measOut, QuantumCPMap.apply_eq_sum, Finset.univ_unique, sum_singleton,
        Matrix.trace, Fin.default_eq_zero, Matrix.diag_apply, Matrix.mul_apply,
        conjTranspose_apply, Matrix.single_apply]
      rw [sum_eq_single ((QuantumChannel.ancProdEquiv 1 (Fin 2)).symm (0, 1))
          (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp),
        sum_eq_single ((QuantumChannel.ancProdEquiv 1 (Fin 2)).symm (0, 1))
          (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
      simp only [and_self, ↓reduceIte, one_mul, star_one, mul_one]
      dsimp only [P, hybridRotZDistProblem, hybridRotZOracle]
      simp only [↓reduceIte, QuantumChannel.apply_amplified_eq,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
        Matrix.of_apply, apply_ctrlChannel, hfalse_sub, htrue_sub]
      have hf0 : (rotChan 0).apply 0 = 0 := (rotChan 0).toQuantumCPMap.apply_zero
      have hs1 : (Matrix.single (0 : Fin 2) 0 (1 : ℂ)).trace = 1 := by
        simp [Matrix.trace]
      rw [hf0, zero_add, QuantumChannel.apply_constState, hs1, one_smul]
      simp [DensityState.basis_mat_apply]
    rw [htr0]; simp
  have herr1 : t₁.errorProb (fun _ ↦ P.oracle.chan ⟨1⟩) (P.target ⟨1⟩) initAncilla = 1 / 50 := by
    change ∑ _a : Fin 1, (QuantumTree.halt 2 measOut hTPm
        (fun y ↦ EuclideanSpace.single 0 (y.val : ℝ))).errorProb
      (fun _ ↦ P.oracle.chan ⟨1⟩) (P.target ⟨1⟩)
      (((P.oracle.chan ⟨1⟩).amplified 1).apply (prepTrue.apply initAncilla)) = 1 / 50
    rw [Finset.univ_unique, sum_singleton, hprep_mat]
    have hpsd := (((P.oracle.chan ⟨1⟩).amplified 1).posSemidef_apply
      (hprep_mat ▸ (prepTrue.posSemidef_apply posSemidef_initAncilla)))
    rw [QuantumTree.errorProb_halt_subsingleton _ _ (DensityState.basis ()) 2 measOut hTPm _ hpsd,
      Fin.sum_univ_two]
    have hm0 : (DensityState.basis (), EuclideanSpace.single 0 ((0 : Fin 2).val : ℝ)) ∉
        P.target ⟨1⟩ := by simp [P, hybridRotZDistProblem, hneq01]
    have hm1 : (DensityState.basis (), EuclideanSpace.single 0 ((1 : Fin 2).val : ℝ)) ∈
        P.target ⟨1⟩ := by simp [P, hybridRotZDistProblem]
    simp only [hm0, ↓reduceIte, hm1, add_zero]
    have htr1 : ((measOut 0).apply (((P.oracle.chan ⟨1⟩).amplified 1).apply
        (Matrix.single ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (true, 0)))
          ((QuantumChannel.ancProdEquiv 1 (Bool × Fin 2)).symm (0, (true, 0))) 1))).trace =
        (1 / 50 : ℂ) := by
      simp only [measOut, QuantumCPMap.apply_eq_sum, Finset.univ_unique, sum_singleton,
        Matrix.trace, Fin.default_eq_zero, Matrix.diag_apply, Matrix.mul_apply,
        conjTranspose_apply, Matrix.single_apply]
      rw [sum_eq_single ((QuantumChannel.ancProdEquiv 1 (Fin 2)).symm (0, 0))
          (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp),
        sum_eq_single ((QuantumChannel.ancProdEquiv 1 (Fin 2)).symm (0, 0))
          (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
      simp only [and_self, ↓reduceIte, one_mul, star_one, mul_one]
      dsimp only [P, hybridRotZDistProblem, hybridRotZOracle]
      simp only [one_ne_zero, ↓reduceIte, QuantumChannel.apply_amplified_eq,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
        Matrix.of_apply, apply_ctrlChannel, hfalse_sub, htrue_sub]
      have hf0 : (rotChan (Real.pi / (2 * (N : ℝ)))).apply 0 = 0 :=
        (rotChan _).toQuantumCPMap.apply_zero
      have hs1 : (Matrix.single (0 : Fin 2) 0 (1 : ℂ)).trace = 1 := by
        simp [Matrix.trace]
      rw [hf0, zero_add, QuantumChannel.apply_constState, hs1, one_smul]
      simp [zMixedState]
    rw [htr1]; norm_num
  have hπ₁_feas : QuantumAlg.ofTree t₁ ∈ P.feasible (1 / 100) := by
    change (QuantumAlg.ofTree t₁).distErrorProb _ _ _ ≤ 1 / 100
    rw [QuantumAlg.distErrorProb_eq_integral, integral_fintype_prob,
      ← Equiv.sum_comp (DFin.equivFin 2).symm, Fin.sum_univ_two]
    simp only [DFin.equivFin_symm_apply, QuantumAlg.errorProbAt_ofTree, herr0, herr1]
    dsimp only [P, hybridRotZDistProblem]
    change (uniformProb (DFin 2) : Measure (DFin 2)).real {⟨0⟩} * 0 +
      (uniformProb (DFin 2) : Measure (DFin 2)).real {⟨1⟩} * (1 / 50) ≤ 1 / 100
    rw [uniformProb_real_singleton, uniformProb_real_singleton, card_dFin]
    norm_num
  let πJ := (QuantumAlg.ofTree t₁).repeatN 1
  have hπJ_coord : πJ ∈ P.feasibleCoord 1 ((1 / 100 : ℝ) / (1 : ℕ)) := by
    intro i
    have hiid : iidProb 1 P.dist = piProb fun _ : Fin 1 ↦ P.dist :=
      Subtype.ext (by simp [coe_iidProb, coe_piProb])
    rw [hiid, (QuantumAlg.ofTree t₁).distErrorProb_repeatN_coord P.oracle P.measurableSet_target i,
      Nat.cast_one, div_one]
    exact hπ₁_feas
  have hπJ_feas : πJ ∈ P.feasibleJoint 1 (1 / 100) :=
    P.feasibleCoord_div_subset_feasibleJoint Nat.one_pos (1 / 100) hπJ_coord
  have : Nonempty (P.feasibleJoint 1 (1 / 100)) := ⟨⟨πJ, hπJ_feas⟩⟩
  refine (ciInf_le (OrderBot.bddBelow _) (⟨πJ, hπJ_feas⟩ : P.feasibleJoint 1 (1 / 100))).trans ?_
  calc πJ.worstCost ≤ πJ.bound := πJ.worstCost_le_bound
    _ = 1 := by simp [πJ, ht₁_depth]

/-! ### Purification Frobenius-Norm Hybrid Lower Bound -/

private noncomputable def auxChan1 (N : ℕ) : QuantumChannel (Bool × Fin 2) (Fin 2) :=
  ctrlChannel (rotChan (Real.pi / (2 * (N : ℝ))))
    (QuantumChannel.constState (Fin 2) (DensityState.basis 0))

private noncomputable def remChan1 (N : ℕ) : QuantumChannel (Bool × Fin 2) (Fin 2) :=
  ctrlChannel (rotChan (Real.pi / (2 * (N : ℝ))))
    (QuantumChannel.constState (Fin 2) (DensityState.basis 1))

private theorem chan1_decomp (N anc : ℕ)
    (ρ : Matrix (Fin (anc * Fintype.card (Bool × Fin 2)))
      (Fin (anc * Fintype.card (Bool × Fin 2))) ℂ) :
    (((hybridRotZOracle N).chan ⟨1⟩).amplified anc).apply ρ =
      (1 / 50 : ℝ) • ((auxChan1 N).amplified anc).apply ρ +
        (49 / 50 : ℝ) • ((remChan1 N).amplified anc).apply ρ := by
  simp only [hybridRotZOracle, one_ne_zero, ↓reduceIte, auxChan1, remChan1]
  ext k₁ k₂
  rw [QuantumChannel.apply_amplified_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    QuantumChannel.apply_amplified_eq, QuantumChannel.apply_amplified_eq]
  rcases hk₁ : QuantumChannel.ancProdEquiv anc (Fin 2) k₁ with ⟨a₁, y₁⟩
  rcases hk₂ : QuantumChannel.ancProdEquiv anc (Fin 2) k₂ with ⟨a₂, y₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, hk₁, hk₂,
    Matrix.of_apply, apply_ctrlChannel, Matrix.add_apply, QuantumChannel.apply_constState,
    Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  have hz : zMixedState.mat y₁ y₂ =
      (1 / 50 : ℂ) * (DensityState.basis (0 : Fin 2)).mat y₁ y₂ +
        (49 / 50 : ℂ) * (DensityState.basis (1 : Fin 2)).mat y₁ y₂ := by
    fin_cases y₁ <;> fin_cases y₂ <;> simp [zMixedState, DensityState.basis_mat_apply]
  rw [hz]
  push_cast
  ring

private theorem errorProb_auxChan1_le (N : ℕ)
    (S : Set (DensityState Unit × EuclideanSpace ℝ (Fin 1))) :
    ∀ {anc : ℕ} (t : QuantumTree Unit (Bool × Fin 2) (Fin 2) Unit (EuclideanSpace ℝ (Fin 1)) anc)
      {ρ : Matrix (Fin anc) (Fin anc) ℂ} (_ : ρ.PosSemidef),
      (1 / 50 : ℝ) ^ t.queryDepth * t.errorProb (fun _ ↦ auxChan1 N) S ρ ≤
        t.errorProb (fun _ ↦ (hybridRotZOracle N).chan ⟨1⟩) S ρ
  | _, .halt _ _ _ _, _, _ => by
      rw [QuantumTree.queryDepth_halt, pow_zero, one_mul, QuantumTree.errorProb_halt,
        QuantumTree.errorProb_halt]
  | _, .measure m _ op hTP next, ρ, hρ => by
      simp only [QuantumTree.errorProb_measure, mul_sum]
      refine sum_le_sum fun a _ ↦ ?_
      have hpow : (1 / 50 : ℝ) ^ (QuantumTree.measure m _ op hTP next).queryDepth ≤
          (1 / 50 : ℝ) ^ (next a).queryDepth :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (le_sup (f := fun b ↦ (next b).queryDepth) (mem_univ a))
      exact (mul_le_mul_of_nonneg_right hpow
        ((next a).errorProb_nonneg _ _ ((op a).posSemidef_apply hρ))).trans
        (errorProb_auxChan1_le N S (next a) ((op a).posSemidef_apply hρ))
  | _, .call anc () next, ρ, hρ => by
      simp only [QuantumTree.queryDepth_call, QuantumTree.errorProb_call]
      rw [chan1_decomp N anc ρ,
        next.errorProb_add_posSemidef _ _
          ((((auxChan1 N).amplified anc).posSemidef_apply hρ).smul (by norm_num))
          ((((remChan1 N).amplified anc).posSemidef_apply hρ).smul (by norm_num)),
        next.errorProb_real_smul _ _ (by norm_num)
          (((auxChan1 N).amplified anc).posSemidef_apply hρ),
        pow_add, pow_one, mul_assoc]
      exact (mul_le_mul_of_nonneg_left
        (errorProb_auxChan1_le N S next (((auxChan1 N).amplified anc).posSemidef_apply hρ))
        (by norm_num)).trans
        (le_add_of_nonneg_right (next.errorProb_nonneg _ _
          ((((remChan1 N).amplified anc).posSemidef_apply hρ).smul (by norm_num))))

private noncomputable def frobSq {P α : Type*} [Fintype P] [Fintype α] (A : Matrix P α ℂ) : ℝ :=
  ∑ p : P, ∑ i : α, ‖A p i‖ ^ 2

private noncomputable def innerRe {P α : Type*} [Fintype P] [Fintype α]
    (A B : Matrix P α ℂ) : ℝ :=
  ∑ p : P, ∑ i : α, (star (A p i) * B p i).re

private theorem innerRe_self {Q γ : Type*} [Fintype Q] [Fintype γ] (X : Matrix Q γ ℂ) :
    innerRe X X = frobSq X := by
  simp only [innerRe, frobSq]
  refine sum_congr rfl fun q _ ↦ sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private theorem trace_re_conjTranspose_mul_self {P α : Type*} [Fintype P] [Fintype α]
    (A : Matrix P α ℂ) : (Aᴴ * A).trace.re = frobSq A := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum, frobSq]
  rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private theorem frobSq_sub_eq {P α : Type*} [Fintype P] [Fintype α] (A B : Matrix P α ℂ) :
    frobSq (A - B) = frobSq A + frobSq B - 2 * innerRe A B := by
  simp only [frobSq, innerRe, Matrix.sub_apply]
  have hpt : ∀ (x y : ℂ), ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (star x * y).re := fun x y ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum]

private def stackCP {P α β : Type*} [Fintype α] (Φ : QuantumCPMap α β) (A : Matrix P α ℂ) :
    Matrix (P × Fin Φ.rank) β ℂ :=
  Matrix.of fun pr b ↦ (A * (Φ.kraus pr.2)ᴴ) pr.1 b

private theorem trace_re_conjTranspose_mul_eq_innerRe {Q γ : Type*} [Fintype Q] [Fintype γ]
    (X Y : Matrix Q γ ℂ) : (Xᴴ * Y).trace.re = innerRe X Y := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum, innerRe]
  exact sum_comm

private theorem conjTranspose_mul_self_stackCP {P α β : Type*} [Fintype P] [Fintype α]
    (Φ : QuantumCPMap α β) (A : Matrix P α ℂ) :
    (stackCP Φ A)ᴴ * stackCP Φ A = Φ.apply (Aᴴ * A) := by
  ext b₁ b₂
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, stackCP,
    Matrix.of_apply, QuantumCPMap.apply_eq_sum, Matrix.sum_apply, star_sum, star_mul', star_star]
  rw [sum_comm]
  refine sum_congr rfl fun r _ ↦ ?_
  simp only [mul_sum, sum_mul]
  conv_lhs => rw [sum_comm]
  conv_lhs => enter [2, i₂]; rw [sum_comm]
  exact sum_congr rfl fun i₂ _ ↦ sum_congr rfl fun i₁ _ ↦ sum_congr rfl fun p _ ↦ by ring

private theorem sum_innerRe_stackCP {P α β : Type*} [Fintype P] [Fintype α] [DecidableEq α]
    [Fintype β] {m : ℕ} (op : Fin m → QuantumCPMap α β) (hTP : IsTracePreservingFamily op)
    (A B : Matrix P α ℂ) :
    ∑ a : Fin m, innerRe (stackCP (op a) A) (stackCP (op a) B) = innerRe A B := by
  have hall : (∑ a : Fin m, ((stackCP (op a) A)ᴴ * stackCP (op a) B).trace) =
      (Aᴴ * B).trace := by
    have htr : ∀ a : Fin m,
        ((stackCP (op a) A)ᴴ * stackCP (op a) B).trace = ((op a).dualOne * (Aᴴ * B)).trace :=
      fun a ↦ by
        have h1 : (stackCP (op a) A)ᴴ * stackCP (op a) B =
            ∑ r : Fin (op a).rank, (op a).kraus r * (Aᴴ * B) * ((op a).kraus r)ᴴ := by
          ext b₁ b₂
          simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, stackCP,
            Matrix.of_apply, Matrix.sum_apply, star_sum, star_mul', star_star]
          rw [sum_comm]
          refine sum_congr rfl fun r _ ↦ ?_
          simp only [mul_sum, sum_mul]
          conv_lhs => rw [sum_comm]
          conv_lhs => enter [2, i₂]; rw [sum_comm]
          exact sum_congr rfl fun i₂ _ ↦ sum_congr rfl fun i₁ _ ↦ sum_congr rfl fun p _ ↦ by ring
        rw [h1, QuantumCPMap.dualOne_eq_sum, Matrix.trace_sum, sum_mul, Matrix.trace_sum]
        exact sum_congr rfl fun r _ ↦ Matrix.trace_mul_cycle _ (Aᴴ * B) _
    simp_rw [htr]
    rw [← Matrix.trace_sum, ← sum_mul, hTP, Matrix.one_mul]
  have hre_all := congrArg Complex.re hall
  rw [Complex.re_sum, trace_re_conjTranspose_mul_eq_innerRe] at hre_all
  simp_rw [trace_re_conjTranspose_mul_eq_innerRe] at hre_all
  exact hre_all

private theorem sum_frobSq_stackCP {P α β : Type*} [Fintype P] [Fintype α] [DecidableEq α]
    [Fintype β] {m : ℕ} (op : Fin m → QuantumCPMap α β) (hTP : IsTracePreservingFamily op)
    (A : Matrix P α ℂ) :
    ∑ a : Fin m, frobSq (stackCP (op a) A) = frobSq A := by
  have h := sum_innerRe_stackCP op hTP A A
  simp_rw [innerRe_self] at h
  exact h

private theorem stackCP_sub {P α β : Type*} [Fintype α] (Φ : QuantumCPMap α β)
    (A B : Matrix P α ℂ) :
    stackCP Φ A - stackCP Φ B = stackCP Φ (A - B) := by
  ext pr b
  simp [stackCP, Matrix.sub_mul]

private theorem one_sub_cos_le_half_sq (α : ℝ) : 1 - Real.cos α ≤ α ^ 2 / 2 := by
  have hcos : Real.cos α = Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 := by
    conv_lhs => rw [show α = α / 2 + α / 2 by ring, Real.cos_add]
    ring
  have h1 : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
    linarith [hcos, Real.cos_sq_add_sin_sq (α / 2)]
  have hsin : Real.sin (α / 2) ^ 2 ≤ (α / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (α / 2)), ← sq_abs (α / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith [show (α / 2) ^ 2 = α ^ 2 / 4 by ring]

private theorem rot_diff_norm_sq_le (α : ℝ) (u₀ u₁ : ℂ) :
    ‖u₀ - (u₀ * (Real.cos α : ℂ) - u₁ * (Real.sin α : ℂ))‖ ^ 2 +
      ‖u₁ - (u₀ * (Real.sin α : ℂ) + u₁ * (Real.cos α : ℂ))‖ ^ 2 ≤
    α ^ 2 * (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2) := by
  have heq : ‖u₀ - (u₀ * (Real.cos α : ℂ) - u₁ * (Real.sin α : ℂ))‖ ^ 2 +
      ‖u₁ - (u₀ * (Real.sin α : ℂ) + u₁ * (Real.cos α : ℂ))‖ ^ 2 =
      2 * (1 - Real.cos α) * (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    have hcs := Real.cos_sq_add_sin_sq α
    linear_combination (u₀.re ^ 2 + u₀.im ^ 2 + u₁.re ^ 2 + u₁.im ^ 2) * hcs
  rw [heq]
  exact mul_le_mul_of_nonneg_right (by linarith [one_sub_cos_le_half_sq α]) (by positivity)

private theorem call_gap_step_le (N : ℕ) [NeZero N] {P : Type} [Fintype P] (anc : ℕ)
    (A₀ A₁ : Matrix P (Fin (anc * Fintype.card (Bool × Fin 2))) ℂ)
    (hrk : (((hybridRotZOracle N).chan ⟨0⟩).amplified anc).rank =
      ((auxChan1 N).amplified anc).rank) :
    (1 / 2 : ℝ) *
        frobSq (stackCP (((hybridRotZOracle N).chan ⟨0⟩).amplified anc).toQuantumCPMap A₀ -
          Matrix.of fun pr k ↦
            stackCP ((auxChan1 N).amplified anc).toQuantumCPMap A₁ (pr.1, hrk ▸ pr.2) k) ≤
      (1 / 2 : ℝ) * frobSq (A₀ - A₁) +
        (1 / 2 : ℝ) * (Real.pi / (2 * (N : ℝ))) * (frobSq A₀ + frobSq A₁) := by
  let Φ₀ := (((hybridRotZOracle N).chan ⟨0⟩).amplified anc).toQuantumCPMap
  let Φ₁ := ((auxChan1 N).amplified anc).toQuantumCPMap
  let A'₀ : Matrix (P × Fin Φ₀.rank) (Fin (anc * Fintype.card (Fin 2))) ℂ := stackCP Φ₀ A₀
  let A'₁ : Matrix (P × Fin Φ₀.rank) (Fin (anc * Fintype.card (Fin 2))) ℂ :=
    Matrix.of fun pr k ↦ stackCP Φ₁ A₁ (pr.1, hrk ▸ pr.2) k
  change (1 / 2 : ℝ) * frobSq (A'₀ - A'₁) ≤ _
  let α : ℝ := Real.pi / (2 * (N : ℝ))
  have hα_pos : 0 < α := div_pos Real.pi_pos (mul_pos (by norm_num)
    (Nat.cast_pos.mpr (NeZero.pos N)))
  have hTP₀ : IsTracePreservingFamily (fun _ : Fin 1 ↦ Φ₀) := by
    rw [isTracePreservingFamily_iff, Finset.univ_unique, sum_singleton]
    exact (((hybridRotZOracle N).chan ⟨0⟩).amplified anc).trace_preserving
  have hTP₁ : IsTracePreservingFamily (fun _ : Fin 1 ↦ Φ₁) := by
    rw [isTracePreservingFamily_iff, Finset.univ_unique, sum_singleton]
    exact ((auxChan1 N).amplified anc).trace_preserving
  have hf₀ : frobSq A'₀ = frobSq A₀ := by
    simpa [A'₀] using sum_frobSq_stackCP (fun _ : Fin 1 ↦ Φ₀) hTP₀ A₀
  have hf₁ : frobSq A'₁ = frobSq A₁ := by
    have h1 := sum_frobSq_stackCP (fun _ : Fin 1 ↦ Φ₁) hTP₁ A₁
    simp only [Finset.univ_unique, Fin.default_eq_zero, sum_singleton] at h1
    exact h1
  have hin₀ : innerRe A'₀ (stackCP Φ₀ A₁) = innerRe A₀ A₁ := by
    simpa [A'₀] using sum_innerRe_stackCP (fun _ : Fin 1 ↦ Φ₀) hTP₀ A₀ A₁
  let D : Matrix (P × Fin Φ₀.rank) (Fin (anc * Fintype.card (Fin 2))) ℂ := stackCP Φ₀ A₁ - A'₁
  have hdiff_eq : (1 / 2 : ℝ) * frobSq (A'₀ - A'₁) - (1 / 2 : ℝ) * frobSq (A₀ - A₁) =
      innerRe A'₀ D := by
    rw [frobSq_sub_eq A'₀ A'₁, frobSq_sub_eq A₀ A₁, hf₀, hf₁, ← hin₀]
    simp only [innerRe, D, Matrix.sub_apply, mul_sub, Complex.sub_re, sum_sub_distrib]
    ring
  have hyoung : innerRe A'₀ D ≤ (1 / 2 : ℝ) * α * frobSq A'₀ + (1 / (2 * α)) * frobSq D := by
    simp only [innerRe, frobSq, mul_sum]
    rw [← sum_add_distrib]
    refine sum_le_sum fun pr _ ↦ ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun k _ ↦ ?_
    have hre : (star (A'₀ pr k) * D pr k).re ≤ ‖A'₀ pr k‖ * ‖D pr k‖ := by
      calc (star (A'₀ pr k) * D pr k).re ≤ ‖star (A'₀ pr k) * D pr k‖ := Complex.re_le_norm _
        _ = ‖A'₀ pr k‖ * ‖D pr k‖ := by rw [norm_mul, norm_star]
    have hsq : 0 ≤ (α * ‖A'₀ pr k‖ - ‖D pr k‖) ^ 2 := sq_nonneg _
    have hdiv : 2 * α * (‖A'₀ pr k‖ * ‖D pr k‖) ≤ α ^ 2 * ‖A'₀ pr k‖ ^ 2 + ‖D pr k‖ ^ 2 := by
      nlinarith
    have hstep : ‖A'₀ pr k‖ * ‖D pr k‖ ≤
        (1 / 2 : ℝ) * α * ‖A'₀ pr k‖ ^ 2 + (1 / (2 * α)) * ‖D pr k‖ ^ 2 := by
      have hpos2 : 0 < 2 * α := by linarith
      rw [← le_div_iff₀' hpos2] at hdiv
      refine hdiv.trans_eq ?_
      field_simp [hα_pos.ne']
    linarith
  have hD_le : frobSq D ≤ α ^ 2 * frobSq A₁ := by
    dsimp only [frobSq]
    rw [Fintype.sum_prod_type]
    let Rreset := (QuantumChannel.constState (Fin 2) (DensityState.basis (0 : Fin 2))).rank
    let eRank : Fin 1 ⊕ Fin Rreset ≃ Fin Φ₀.rank := finSumFinEquiv.trans (finCongr rfl)
    have hr_eq : ∀ p : P, (∑ r : Fin Φ₀.rank,
        ∑ k : Fin (anc * Fintype.card (Fin 2)), ‖D (p, r) k‖ ^ 2) ≤
        α ^ 2 * ∑ j : Fin (anc * Fintype.card (Bool × Fin 2)), ‖A₁ p j‖ ^ 2 := fun p ↦ by
      have heq_r : (∑ r : Fin Φ₀.rank,
          ∑ k : Fin (anc * Fintype.card (Fin 2)), ‖D (p, r) k‖ ^ 2) =
          ∑ k : Fin (anc * Fintype.card (Fin 2)),
            ‖D (p, eRank (Sum.inl 0)) k‖ ^ 2 := by
        rw [← Equiv.sum_comp eRank, Fintype.sum_sum_type, Finset.univ_unique,
          Fin.default_eq_zero, sum_singleton]
        have hinr0 : ∑ rt : Fin Rreset,
            ∑ k : Fin (anc * Fintype.card (Fin 2)),
              ‖D (p, eRank (Sum.inr rt)) k‖ ^ 2 = 0 := by
          refine sum_eq_zero fun rt _ ↦ sum_eq_zero fun k _ ↦ ?_
          have hK_inr : Φ₀.kraus (eRank (Sum.inr rt)) =
              Φ₁.kraus (hrk ▸ eRank (Sum.inr rt)) :=
            (amplified_ctrlChannel_kraus_inr anc (rotChan 0) _ rt).trans
              (amplified_ctrlChannel_kraus_inr anc (rotChan α) _ rt).symm
          have h0 : D (p, eRank (Sum.inr rt)) k = 0 := by
            dsimp only [D, Matrix.sub_apply, A'₁, stackCP, Matrix.of_apply]
            rw [hK_inr]; exact sub_self _
          rw [h0]; simp
        rw [hinr0, add_zero]
      rw [heq_r, ← Equiv.sum_comp (QuantumChannel.ancProdEquiv anc (Fin 2)).symm,
        Fintype.sum_prod_type]
      have ha_le : ∀ a : Fin anc,
          (∑ y : Fin 2, ‖D (p, eRank (Sum.inl 0))
            ((QuantumChannel.ancProdEquiv anc (Fin 2)).symm (a, y))‖ ^ 2) ≤
          α ^ 2 * ∑ x : Fin 2,
            ‖A₁ p ((QuantumChannel.ancProdEquiv anc (Bool × Fin 2)).symm (a, (false, x)))‖ ^ 2 :=
        fun a ↦ by
          let u₀ := A₁ p ((QuantumChannel.ancProdEquiv anc (Bool × Fin 2)).symm (a, (false, 0)))
          let u₁ := A₁ p ((QuantumChannel.ancProdEquiv anc (Bool × Fin 2)).symm (a, (false, 1)))
          have hD_val : ∀ y : Fin 2,
              D (p, eRank (Sum.inl 0))
                ((QuantumChannel.ancProdEquiv anc (Fin 2)).symm (a, y)) =
              (u₀ * star (rotMat 0 y 0) + u₁ * star (rotMat 0 y 1)) -
                (u₀ * star (rotMat α y 0) + u₁ * star (rotMat α y 1)) := fun y ↦ by
            have hK : ∀ (β : ℝ) (Φt : QuantumChannel (Fin 2) (Fin 2)),
                (A₁ * ((((ctrlChannel (rotChan β) Φt).amplified anc).toQuantumCPMap).kraus
                  (finSumFinEquiv (Sum.inl ⟨0, Nat.zero_lt_one⟩)))ᴴ) p
                  ((QuantumChannel.ancProdEquiv anc (Fin 2)).symm (a, y)) =
                u₀ * star (rotMat β y 0) + u₁ * star (rotMat β y 1) := fun β Φt ↦ by
              rw [amplified_ctrlChannel_kraus_inl]
              simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.reindex_apply,
                Matrix.submatrix_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
                kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, rotChan]
              rw [← Equiv.sum_comp (QuantumChannel.ancProdEquiv anc (Bool × Fin 2)).symm,
                Fintype.sum_prod_type]
              simp only [Equiv.apply_symm_apply]
              rw [sum_eq_single a
                (fun a' _ ha' ↦ sum_eq_zero fun _ _ ↦ by simp [Ne.symm ha']) (by simp)]
              rw [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two]
              simp [u₀, u₁]
            have h0 := hK 0 (QuantumChannel.constState (Fin 2) (DensityState.basis 0))
            have hα := hK α (QuantumChannel.constState (Fin 2) (DensityState.basis 0))
            exact congrArg₂ Sub.sub h0 hα
          rw [Fin.sum_univ_two, Fin.sum_univ_two, hD_val 0, hD_val 1]
          have hd0 : (u₀ * star (rotMat 0 0 0) + u₁ * star (rotMat 0 0 1)) -
              (u₀ * star (rotMat α 0 0) + u₁ * star (rotMat α 0 1)) =
              u₀ - (u₀ * (Real.cos α : ℂ) - u₁ * (Real.sin α : ℂ)) := by
            simp only [rotMat, Matrix.of_apply, Fin.isValue, Real.cos_zero, Real.sin_zero,
              Complex.ofReal_one, Complex.ofReal_zero, star_one, star_zero, star_neg,
              Complex.star_def, Complex.conj_ofReal]; ring
          have hd1 : (u₀ * star (rotMat 0 1 0) + u₁ * star (rotMat 0 1 1)) -
              (u₀ * star (rotMat α 1 0) + u₁ * star (rotMat α 1 1)) =
              u₁ - (u₀ * (Real.sin α : ℂ) + u₁ * (Real.cos α : ℂ)) := by
            simp only [rotMat, Matrix.of_apply, Fin.isValue, Real.cos_zero, Real.sin_zero,
              Complex.ofReal_one, Complex.ofReal_zero, star_one, star_zero,
              Complex.star_def, Complex.conj_ofReal]; ring
          rw [hd0, hd1]
          exact rot_diff_norm_sq_le α u₀ u₁
      calc (∑ a : Fin anc, ∑ y : Fin 2, ‖D (p, eRank (Sum.inl 0))
            ((QuantumChannel.ancProdEquiv anc (Fin 2)).symm (a, y))‖ ^ 2)
          ≤ ∑ a : Fin anc, α ^ 2 * ∑ x : Fin 2,
              ‖A₁ p ((QuantumChannel.ancProdEquiv anc (Bool × Fin 2)).symm (a, (false, x)))‖ ^ 2 :=
            sum_le_sum fun a _ ↦ ha_le a
        _ ≤ α ^ 2 * ∑ j : Fin (anc * Fintype.card (Bool × Fin 2)), ‖A₁ p j‖ ^ 2 := by
            rw [← mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg α)
            rw [← Equiv.sum_comp (QuantumChannel.ancProdEquiv anc (Bool × Fin 2)).symm,
              Fintype.sum_prod_type]
            refine sum_le_sum fun a _ ↦ ?_
            rw [Fintype.sum_prod_type, Fintype.sum_bool]
            exact le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc ∑ p : P, ∑ r : Fin Φ₀.rank, ∑ k, ‖D (p, r) k‖ ^ 2
        ≤ ∑ p : P, α ^ 2 * ∑ j, ‖A₁ p j‖ ^ 2 := sum_le_sum fun p _ ↦ hr_eq p
      _ = α ^ 2 * frobSq A₁ := by rw [← mul_sum]; rfl
  have hmulD : (1 / (2 * α)) * frobSq D ≤ (1 / 2 : ℝ) * α * frobSq A₁ := by
    calc (1 / (2 * α)) * frobSq D
        ≤ (1 / (2 * α)) * (α ^ 2 * frobSq A₁) :=
          mul_le_mul_of_nonneg_left hD_le (by positivity)
      _ = (1 / 2 : ℝ) * α * frobSq A₁ := by field_simp [hα_pos.ne']
  rw [hf₀] at hyoung
  linarith

private theorem hybrid_frobSq_lb (N : ℕ) [NeZero N] :
    let F₀ : Set (DensityState Unit × EuclideanSpace ℝ (Fin 1)) :=
      Set.univ ×ˢ {EuclideanSpace.single 0 (0 : ℝ)}
    let F₁ : Set (DensityState Unit × EuclideanSpace ℝ (Fin 1)) :=
      Set.univ ×ˢ {EuclideanSpace.single 0 (1 : ℝ)}
    let E₀ := (hybridRotZOracle N).chan ⟨0⟩
    let E'₁ := auxChan1 N
    let α : ℝ := Real.pi / (2 * (N : ℝ))
    ∀ {anc : ℕ} (u : QuantumTree Unit (Bool × Fin 2) (Fin 2) Unit (EuclideanSpace ℝ (Fin 1)) anc)
      {P : Type} [Fintype P] (A₀ A₁ : Matrix P (Fin anc) ℂ),
      (1 / 4 : ℝ) * (frobSq A₀ + frobSq A₁) ≤
        u.errorProb (fun _ ↦ E₀) F₀ (A₀ᴴ * A₀) +
          u.errorProb (fun _ ↦ E'₁) F₁ (A₁ᴴ * A₁) +
          (1 / 2 : ℝ) * frobSq (A₀ - A₁) +
          (1 / 2 : ℝ) * α *
            (u.expectedCost (fun _ ↦ E₀) (A₀ᴴ * A₀) +
              u.expectedCost (fun _ ↦ E'₁) (A₁ᴴ * A₁)) := by
  intro F₀ F₁ E₀ E'₁ α anc u
  induction u with
  | halt m op hTP cout =>
    intro P _ A₀ A₁
    classical
    let σ₀ : DensityState Unit := DensityState.basis ()
    rw [QuantumTree.errorProb_halt_subsingleton _ _ σ₀ m op hTP cout
        (posSemidef_conjTranspose_mul_self A₀),
      QuantumTree.errorProb_halt_subsingleton _ _ σ₀ m op hTP cout
        (posSemidef_conjTranspose_mul_self A₁)]
    simp only [QuantumTree.expectedCost_halt, add_zero, mul_zero]
    rw [← sum_frobSq_stackCP op hTP A₀, ← sum_frobSq_stackCP op hTP A₁,
      ← sum_frobSq_stackCP op hTP (A₀ - A₁)]
    simp_rw [← stackCP_sub]
    have htr_eq : ∀ (a : Fin m) (A : Matrix P (Fin _) ℂ),
        ((op a).apply (Aᴴ * A)).trace.re = frobSq (stackCP (op a) A) := fun a A ↦ by
      rw [← conjTranspose_mul_self_stackCP, trace_re_conjTranspose_mul_self]
    simp_rw [htr_eq]
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun a _ ↦ ?_
    have hdisj : ¬((σ₀, cout a) ∈ F₀ ∧ (σ₀, cout a) ∈ F₁) := by
      rintro ⟨h0, h1⟩
      simp only [F₀, F₁, Set.mem_prod, Set.mem_univ, true_and, Set.mem_singleton_iff] at h0 h1
      have hv := congrFun (congrArg WithLp.ofLp (h0.symm.trans h1)) 0
      change (Pi.single (0 : Fin 1) (0 : ℝ) : Fin 1 → ℝ) 0 =
        (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) 0 at hv
      norm_num at hv
    have hp_ineq : ∀ (x y : ℂ),
        (1 / 4 : ℝ) * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖x - y‖ ^ 2 ∧
          (1 / 4 : ℝ) * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ ‖y‖ ^ 2 + (1 / 2 : ℝ) * ‖x - y‖ ^ 2 :=
      fun x y ↦ by
        have hxy : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (star x * y).re := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
            ← Complex.normSq_eq_norm_sq]
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
            Complex.star_def, Complex.conj_re, Complex.conj_im]
          ring
        have hre : (star x * y).re ≤ ‖x‖ * ‖y‖ := by
          calc (star x * y).re ≤ ‖star x * y‖ := Complex.re_le_norm _
            _ = ‖x‖ * ‖y‖ := by rw [norm_mul, norm_star]
        refine ⟨?_, ?_⟩
        · have : 0 ≤ (2 * ‖x‖ - ‖y‖) ^ 2 + ‖x‖ ^ 2 := by positivity
          nlinarith
        · have : 0 ≤ (‖x‖ - 2 * ‖y‖) ^ 2 + ‖y‖ ^ 2 := by positivity
          nlinarith
    by_cases h0 : (σ₀, cout a) ∈ F₀
    · have h1 : (σ₀, cout a) ∉ F₁ := fun hc ↦ hdisj ⟨h0, hc⟩
      simp only [h0, ↓reduceIte, h1, zero_add, frobSq, ← sum_add_distrib, mul_sum]
      refine sum_le_sum fun pr _ ↦ sum_le_sum fun u _ ↦ ?_
      rw [Matrix.sub_apply]
      exact (hp_ineq _ _).2
    · simp only [h0, ↓reduceIte]
      have hnn : 0 ≤ (if (σ₀, cout a) ∈ F₁ then (0 : ℝ) else frobSq (stackCP (op a) A₁)) := by
        split_ifs <;> simp [frobSq, sum_nonneg]
      suffices (1 / 4 : ℝ) * (frobSq (stackCP (op a) A₀) + frobSq (stackCP (op a) A₁)) ≤
          frobSq (stackCP (op a) A₀) + (1 / 2 : ℝ) * frobSq (stackCP (op a) A₀ - stackCP (op a) A₁)
        by linarith
      simp only [frobSq, ← sum_add_distrib, mul_sum]
      refine sum_le_sum fun pr _ ↦ sum_le_sum fun u _ ↦ ?_
      rw [Matrix.sub_apply]
      exact (hp_ineq _ _).1
  | measure m _ op hTP next ih =>
    intro P _ A₀ A₁
    rw [← sum_frobSq_stackCP op hTP A₀, ← sum_frobSq_stackCP op hTP A₁,
      ← sum_frobSq_stackCP op hTP (A₀ - A₁)]
    simp_rw [← stackCP_sub]
    simp only [QuantumTree.errorProb_measure, QuantumTree.expectedCost_measure,
      ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun a _ ↦ ?_
    rw [← conjTranspose_mul_self_stackCP (op a) A₀, ← conjTranspose_mul_self_stackCP (op a) A₁]
    linarith [ih a (stackCP (op a) A₀) (stackCP (op a) A₁)]
  | call anc _ next ih =>
    intro P _ A₀ A₁
    let Φ₀ := (E₀.amplified anc).toQuantumCPMap
    let Φ₁ := (E'₁.amplified anc).toQuantumCPMap
    have hrk : Φ₀.rank = Φ₁.rank := rfl
    let A'₀ : Matrix (P × Fin Φ₀.rank) (Fin (anc * Fintype.card (Fin 2))) ℂ := stackCP Φ₀ A₀
    let A'₁ : Matrix (P × Fin Φ₀.rank) (Fin (anc * Fintype.card (Fin 2))) ℂ :=
      Matrix.of fun pr k ↦ stackCP Φ₁ A₁ (pr.1, hrk ▸ pr.2) k
    have hA'₀ : A'₀ᴴ * A'₀ = (E₀.amplified anc).apply (A₀ᴴ * A₀) :=
      conjTranspose_mul_self_stackCP Φ₀ A₀
    have hA'₁ : A'₁ᴴ * A'₁ = (E'₁.amplified anc).apply (A₁ᴴ * A₁) :=
      conjTranspose_mul_self_stackCP Φ₁ A₁
    have hstep := call_gap_step_le N anc A₀ A₁ rfl
    have hih := ih A'₀ A'₁
    have hTP₀ : IsTracePreservingFamily (fun _ : Fin 1 ↦ Φ₀) := by
      rw [isTracePreservingFamily_iff, Finset.univ_unique, sum_singleton]
      exact (E₀.amplified anc).trace_preserving
    have hf₀ : frobSq A'₀ = frobSq A₀ := by
      simpa [A'₀] using sum_frobSq_stackCP (fun _ : Fin 1 ↦ Φ₀) hTP₀ A₀
    have hTP₁ : IsTracePreservingFamily (fun _ : Fin 1 ↦ Φ₁) := by
      rw [isTracePreservingFamily_iff, Finset.univ_unique, sum_singleton]
      exact (E'₁.amplified anc).trace_preserving
    have hf₁ : frobSq A'₁ = frobSq A₁ := by
      have h1 := sum_frobSq_stackCP (fun _ : Fin 1 ↦ Φ₁) hTP₁ A₁
      simp only [Finset.univ_unique, Fin.default_eq_zero, sum_singleton] at h1
      exact h1
    simp only [QuantumTree.errorProb_call, QuantumTree.expectedCost_call]
    rw [← hA'₀, ← hA'₁, trace_re_conjTranspose_mul_self A₀, trace_re_conjTranspose_mul_self A₁]
    rw [hf₀, hf₁] at hih
    linarith

private theorem errorProb_truncate_le_of_mem
    (E : Unit → QuantumChannel (Bool × Fin 2) (Fin 2)) :
    let σ₀ : DensityState Unit := DensityState.basis ()
    let c₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let F₁ : Set (DensityState Unit × EuclideanSpace ℝ (Fin 1)) := Set.univ ×ˢ {c₁}
    ∀ (L : ℕ) {anc : ℕ}
      (t : QuantumTree Unit (Bool × Fin 2) (Fin 2) Unit (EuclideanSpace ℝ (Fin 1)) anc)
      {ρ : Matrix (Fin anc) (Fin anc) ℂ} (_ : ρ.PosSemidef),
      (t.truncate σ₀ c₁ L).errorProb E F₁ ρ ≤ t.errorProb E F₁ ρ := by
  intro σ₀ c₁ F₁ L anc t
  induction t generalizing L with
  | halt => intro _ _; exact le_rfl
  | measure _ _ op _ _ ih =>
    intro _ hρ
    exact sum_le_sum fun a _ ↦ ih a L ((op a).posSemidef_apply hρ)
  | call anc idx _ ih =>
    intro ρ hρ
    cases L with
    | zero =>
      classical
      rw [QuantumTree.truncate_call_zero, QuantumTree.haltConst_eq,
        QuantumTree.errorProb_halt_subsingleton _ _ σ₀ _ _ _ _ hρ]
      have hm : (σ₀, c₁) ∈ F₁ := by simp [F₁]
      simp only [Finset.univ_unique, Fin.default_eq_zero, sum_singleton, hm, ↓reduceIte]
      exact QuantumTree.errorProb_nonneg E F₁ _ hρ
    | succ L =>
      exact ih L (((E idx).amplified anc).posSemidef_apply hρ)

private theorem hybridRotZ_zero_error_cost_ge (B : ℕ) [NeZero B] :
    have : NeZero (128 * B) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne B)⟩
    let P := hybridRotZDistProblem (128 * B)
    (B : ℝ) ≤ P.exp 0 := by
  intro _ P
  let N : ℕ := 128 * B
  let L : ℕ := 8 * B
  have hπ₀_feas : QuantumAlg.ofTree (startRotTree N) ∈ P.feasible 0 := by
    change (QuantumAlg.ofTree (startRotTree N)).distErrorProb _ _ _ ≤ 0
    rw [QuantumAlg.distErrorProb_eq_integral, integral_fintype_prob]
    dsimp only [P, N, hybridRotZDistProblem]
    simp [startRotTree_zero_error]
  have : Nonempty (P.feasible 0) := ⟨⟨QuantumAlg.ofTree (startRotTree N), hπ₀_feas⟩⟩
  refine le_ciInf fun ⟨π, hπ⟩ ↦ ?_
  let eSeed : π.Seed → ℝ := fun r ↦
    ∑ θ : DFin 2, (P.dist : Measure (DFin 2)).real {θ} *
      (π.tree r).errorProb (fun _ ↦ P.oracle.chan θ) (P.target θ) initAncilla
  have he_int : Integrable eSeed (π.law : Measure π.Seed) :=
    integrable_finsetSum _ fun θ _ ↦
      (π.integrable_seed_errorProb _ P.measurableSet_target θ).const_mul _
  have he0 : ∫ r, eSeed r ∂(π.law : Measure π.Seed) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun r ↦ sum_nonneg fun θ _ ↦
      mul_nonneg measureReal_nonneg ((π.tree r).errorProb_nonneg _ _ posSemidef_initAncilla))
    dsimp only [eSeed]
    rw [integral_finsetSum _ fun θ _ ↦
      (π.integrable_seed_errorProb _ P.measurableSet_target θ).const_mul _]
    have : (∑ θ : DFin 2, ∫ r, (P.dist : Measure (DFin 2)).real {θ} *
        (π.tree r).errorProb (fun _ ↦ P.oracle.chan θ) (P.target θ) initAncilla
          ∂(π.law : Measure π.Seed)) =
        π.distErrorProb (fun _ ↦ P.oracle) P.target P.dist := by
      rw [QuantumAlg.distErrorProb_eq_integral, integral_fintype_prob]
      simp_rw [QuantumAlg.errorProbAt_eq_integral]
      exact sum_congr rfl fun θ _ ↦ integral_const_mul _ _
    exact this.trans_le hπ
  have hae : eSeed =ᵐ[(π.law : Measure π.Seed)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun r ↦ sum_nonneg fun θ _ ↦
        mul_nonneg measureReal_nonneg ((π.tree r).errorProb_nonneg _ _ posSemidef_initAncilla))
      he_int).mp he0
  have hae_cost : ∀ᵐ r ∂(π.law : Measure π.Seed),
      (B : ℝ) ≤ ∑ θ : DFin 2, (P.dist : Measure (DFin 2)).real {θ} *
        (π.tree r).expectedCost (fun _ ↦ P.oracle.chan θ) initAncilla := by
    filter_upwards [hae] with r hr
    let t := π.tree r
    have herr_θ : ∀ θ : DFin 2,
        t.errorProb (fun _ ↦ P.oracle.chan θ) (P.target θ) initAncilla = 0 := fun θ ↦ by
      have hterm := (single_le_sum (fun θ' _ ↦ mul_nonneg measureReal_nonneg
        (t.errorProb_nonneg (fun _ ↦ P.oracle.chan θ') (P.target θ') posSemidef_initAncilla))
        (mem_univ θ)).trans_eq hr
      have hp : (P.dist : Measure (DFin 2)).real {θ} = 1 / 2 := by
        change (uniformProb (DFin 2) : Measure (DFin 2)).real {θ} = 1 / 2
        rw [uniformProb_real_singleton, card_dFin]; norm_num
      have h0r : (0 : π.Seed → ℝ) r = 0 := rfl
      rw [hp, h0r] at hterm
      exact le_antisymm (by linarith) (t.errorProb_nonneg _ _ posSemidef_initAncilla)
    have herr_aux : t.errorProb (fun _ ↦ auxChan1 N) (P.target ⟨1⟩) initAncilla = 0 := by
      have h1 := (errorProb_auxChan1_le N (P.target ⟨1⟩) t posSemidef_initAncilla).trans_eq
        (herr_θ ⟨1⟩)
      have hpow_pos : (0 : ℝ) < (1 / 50 : ℝ) ^ t.queryDepth := by positivity
      exact le_antisymm
        (by by_contra hgt; push Not at hgt; linarith [mul_pos hpow_pos hgt])
        (t.errorProb_nonneg _ _ posSemidef_initAncilla)
    let σ₀ : DensityState Unit := DensityState.basis ()
    let c₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let u := t.truncate σ₀ c₁ L
    have hu_depth : u.queryDepth ≤ L := t.queryDepth_truncate_le σ₀ c₁ L
    have hu_err1 : u.errorProb (fun _ ↦ auxChan1 N)
        (Set.univ ×ˢ {EuclideanSpace.single 0 (1 : ℝ)}) initAncilla = 0 := by
      dsimp only [P, hybridRotZDistProblem] at herr_aux
      simp only [Fin.val_one, Nat.cast_one] at herr_aux
      exact le_antisymm
        ((errorProb_truncate_le_of_mem (fun _ ↦ auxChan1 N) L t posSemidef_initAncilla).trans_eq
          herr_aux)
        (u.errorProb_nonneg _ _ posSemidef_initAncilla)
    have hu_err0 : u.errorProb (fun _ ↦ P.oracle.chan ⟨0⟩) (P.target ⟨0⟩) initAncilla ≤
        t.expectedCost (fun _ ↦ P.oracle.chan ⟨0⟩) initAncilla / ((L : ℝ) + 1) := by
      have h1 := t.errorProb_truncate_le σ₀ c₁ (fun _ ↦ P.oracle.chan ⟨0⟩) (P.target ⟨0⟩) L
        posSemidef_initAncilla
      rw [herr_θ ⟨0⟩, zero_add] at h1
      have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
      exact h1.trans ((le_div_iff₀ hL1).mpr
        (by rw [mul_comm]; exact t.succ_mul_tailProb_le_expectedCost _ L))
    let Ainit : Matrix Unit (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    have hAinit_sq : Ainitᴴ * Ainit = initAncilla := by
      ext i j
      have hi : i = 0 := Subsingleton.elim i 0
      have hj : j = 0 := Subsingleton.elim j 0
      subst hi hj
      simp [Ainit, Matrix.mul_apply, initAncilla_eq_one]
    have hfAinit : frobSq Ainit = 1 := by simp [frobSq, Ainit]
    have hf0 : frobSq (Ainit - Ainit) = 0 := by simp [frobSq]
    have hlb := hybrid_frobSq_lb N u Ainit Ainit
    rw [hAinit_sq, hfAinit, hf0, mul_zero, add_zero] at hlb
    have hu_c0 : u.expectedCost (fun _ ↦ (hybridRotZOracle N).chan ⟨0⟩) initAncilla ≤ (L : ℝ) :=
      ((u.expectedCost_le_queryDepth _ posSemidef_initAncilla).trans_eq
        (by rw [trace_re_initAncilla, mul_one])).trans (Nat.cast_le.mpr hu_depth)
    have hu_c1 : u.expectedCost (fun _ ↦ auxChan1 N) initAncilla ≤ (L : ℝ) :=
      ((u.expectedCost_le_queryDepth _ posSemidef_initAncilla).trans_eq
        (by rw [trace_re_initAncilla, mul_one])).trans (Nat.cast_le.mpr hu_depth)
    have hrot_term : (1 / 2 : ℝ) * (Real.pi / (2 * (N : ℝ))) *
        (u.expectedCost (fun _ ↦ (hybridRotZOracle N).chan ⟨0⟩) initAncilla +
          u.expectedCost (fun _ ↦ auxChan1 N) initAncilla) < 1 / 4 := by
      have hN_pos : 0 < N := Nat.mul_pos (by norm_num) (NeZero.pos B)
      have hα_pos : (0 : ℝ) < Real.pi / (2 * (N : ℝ)) :=
        div_pos Real.pi_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hN_pos))
      have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
      calc (1 / 2 : ℝ) * (Real.pi / (2 * (N : ℝ))) *
            (u.expectedCost (fun _ ↦ (hybridRotZOracle N).chan ⟨0⟩) initAncilla +
              u.expectedCost (fun _ ↦ auxChan1 N) initAncilla)
          ≤ (1 / 2 : ℝ) * (Real.pi / (2 * (N : ℝ))) * ((L : ℝ) + (L : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add hu_c0 hu_c1) (by positivity)
        _ = Real.pi / 32 := by
            dsimp only [N, L]; push_cast; field_simp [hB_pos.ne']; ring
        _ ≤ 4 / 32 := by linarith [Real.pi_le_four]
        _ < 1 / 4 := by norm_num
    have hcost0_ge : 2 * (B : ℝ) ≤
        t.expectedCost (fun _ ↦ P.oracle.chan ⟨0⟩) initAncilla := by
      have h1 : (1 / 4 : ℝ) ≤
          t.expectedCost (fun _ ↦ P.oracle.chan ⟨0⟩) initAncilla / ((L : ℝ) + 1) := by
        have hF0 : u.errorProb (fun _ ↦ (hybridRotZOracle N).chan ⟨0⟩)
            (Set.univ ×ˢ {EuclideanSpace.single 0 (0 : ℝ)}) initAncilla =
            u.errorProb (fun _ ↦ P.oracle.chan ⟨0⟩) (P.target ⟨0⟩) initAncilla := by
          dsimp only [P, N, hybridRotZDistProblem]
          simp only [Fin.val_zero, Nat.cast_zero]
        rw [hF0, hu_err1, add_zero] at hlb
        linarith
      have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
      have h2 := (le_div_iff₀ hL1).mp h1
      dsimp only [L] at h2
      push_cast at h2
      linarith
    rw [← Equiv.sum_comp (DFin.equivFin 2).symm, Fin.sum_univ_two]
    simp only [DFin.equivFin_symm_apply]
    have hp0 : (P.dist : Measure (DFin 2)).real {⟨0⟩} = 1 / 2 := by
      change (uniformProb (DFin 2) : Measure (DFin 2)).real {⟨0⟩} = 1 / 2
      rw [uniformProb_real_singleton, card_dFin]; norm_num
    have hp1 : (P.dist : Measure (DFin 2)).real {⟨1⟩} = 1 / 2 := by
      change (uniformProb (DFin 2) : Measure (DFin 2)).real {⟨1⟩} = 1 / 2
      rw [uniformProb_real_singleton, card_dFin]; norm_num
    rw [hp0, hp1]
    have hc1_nn := t.expectedCost_nonneg (fun _ ↦ P.oracle.chan ⟨1⟩) posSemidef_initAncilla
    linarith
  have hint_c : ∀ θ : DFin 2, Integrable
      (fun r ↦ (π.tree r).expectedCost (fun _ ↦ P.oracle.chan θ) initAncilla)
      (π.law : Measure π.Seed) :=
    fun θ ↦ π.integrable_seed_expectedCost (fun _ ↦ P.oracle) θ
  calc (B : ℝ)
      = ∫ _r, (B : ℝ) ∂(π.law : Measure π.Seed) := by simp
    _ ≤ ∫ r, (∑ θ : DFin 2, (P.dist : Measure (DFin 2)).real {θ} *
          (π.tree r).expectedCost (fun _ ↦ P.oracle.chan θ) initAncilla)
          ∂(π.law : Measure π.Seed) :=
        integral_mono_ae (integrable_const _)
          (integrable_finsetSum _ fun θ _ ↦ (hint_c θ).const_mul _) hae_cost
    _ = π.expectedCost (fun _ ↦ P.oracle) P.dist := by
        rw [integral_finsetSum _ fun θ _ ↦ (hint_c θ).const_mul _,
          QuantumAlg.expectedCost_eq_integral, integral_fintype_prob]
        exact sum_congr rfl fun θ _ ↦ by
          rw [integral_const_mul, π.integral_expectedCost_eq]

/-- Family witness for the quantum (`QD`) refutation of `Cor_direct_sum_worst`: for every
`B ≥ 1`, `hybridRotZDistProblem (128 * B)` on `|Θ| = 2` satisfies all standing hypotheses
(`IsNontrivialDist`, `minSupportProb > 1 / 10`, zero-error feasibility) with
`QD([P_{QD}^1, 1 / 100]) ≤ 1` while `QD̄([P_{QD}, 0]) ≥ B`. -/
theorem hybridRotZDistProblem_witness (B : ℕ) [NeZero B] :
    have : NeZero (128 * B) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne B)⟩
    let P := hybridRotZDistProblem (128 * B)
    IsNontrivialDist P.dist ∧ (P.feasible 0).Nonempty ∧
      1 / 10 < minSupportProb P.dist ∧
      P.worstJoint 1 (1 / 100) ≤ 1 ∧ (B : ℝ) ≤ P.exp 0 := by
  have : NeZero (128 * B) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne B)⟩
  let P := hybridRotZDistProblem (128 * B)
  have hnontriv : IsNontrivialDist P.dist := fun θ ↦ by
    change (uniformProb (DFin 2) : Measure (DFin 2)).real {θ} < 1
    rw [uniformProb_real_singleton, card_dFin]; norm_num
  have hfeas0 : (P.feasible 0).Nonempty := by
    refine ⟨QuantumAlg.ofTree (startRotTree (128 * B)), ?_⟩
    change (QuantumAlg.ofTree (startRotTree (128 * B))).distErrorProb _ _ _ ≤ 0
    rw [QuantumAlg.distErrorProb_eq_integral, integral_fintype_prob]
    dsimp only [P, hybridRotZDistProblem]; simp [startRotTree_zero_error]
  have hmin : 1 / 10 < minSupportProb P.dist := by
    have hle : (1 / 2 : ℝ) ≤ minSupportProb P.dist :=
      le_minSupportProb P.dist fun θ _ ↦ by
        change (1 / 2 : ℝ) ≤ (uniformProb (DFin 2) : Measure (DFin 2)).real {θ}
        rw [uniformProb_real_singleton, card_dFin]; norm_num
    linarith
  exact ⟨hnontriv, hfeas0, hmin, oneQueryZTree_spec (128 * B), hybridRotZ_zero_error_cost_ge B⟩

/-- **Refutation of the Quantum (`QD`) Zero-Error Direct-Sum Claim in `Cor_direct_sum_worst`**
(`Results.tex:150–159`, `arXiv:2408.15570v1`): there is no universal positive constant `c > 0` such
that for every finite-`Θ` quantum distributional problem `P_{QD}` with non-trivial prior satisfying
`μ_min > 1 / 10` and `[P_{QD}, 0] ≠ ∅`, `c · QD̄([P_{QD}, 0]) ≤ QD([P_{QD}^1, 1 / 100])`. -/
theorem not_cor_direct_sum_worst_zero_qd :
    ¬∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N],
      let P := hybridRotZDistProblem N
      IsNontrivialDist P.dist → (P.feasible 0).Nonempty →
      1 / 10 < minSupportProb P.dist →
      c * P.exp 0 ≤ (P.worstJoint 1 (1 / 100) : ℝ) := by
  rintro ⟨c, hc, hall⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
  let B : ℕ := k + 1
  have : NeZero B := ⟨Nat.succ_ne_zero k⟩
  have : NeZero (128 * B) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne B)⟩
  obtain ⟨hnontriv, hfeas0, hmin, hworst, hexp⟩ := hybridRotZDistProblem_witness B
  have hle := hall (128 * B) hnontriv hfeas0 hmin
  have hw1 : ((hybridRotZDistProblem (128 * B)).worstJoint 1 (1 / 100) : ℝ) ≤ 1 := by
    exact_mod_cast hworst
  have hcB : c * (B : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left hexp hc.le).trans (hle.trans hw1)
  have hck : 1 < (k : ℝ) * c := (div_lt_iff₀ hc).mp hk
  have hkB : (k : ℝ) < (B : ℝ) := by exact_mod_cast Nat.lt_succ_self k
  nlinarith

end Papers.arxiv_2408_15570
