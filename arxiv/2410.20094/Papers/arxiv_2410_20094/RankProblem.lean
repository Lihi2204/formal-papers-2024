module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Sherstov, Andrey A.
   Storozhenko, "The Communication Complexity of Approximating Matrix Rank", arXiv:2410.20094,
   https://arxiv.org/abs/2410.20094. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.MultiPass
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2410_20094.Problems
public import Papers.arxiv_2410_20094.RankDual

import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Matrix Rank Problem: Lower Bounds and Streaming Complexity

Formalization of Sections 1.1, 1.2, 3.5, 3.6, and 3.8 of Alexander A. Sherstov and Andrey A.
Storozhenko, *The Communication Complexity of Approximating Matrix Rank* (`arXiv:2410.20094`),
under standard Lean axioms.

## Main results

* `specNorm_rankDualMat_phiDual_le`: spectral norm bound (`eq:E-phi-spectral-norm-bound`) for the
  rank dual matrix `E_φ`.
* `approxTraceNorm_rankProblem_ge`, `approxTraceNorm_rankProblem_ge_alt`
  (`thm:approx-norm-rank-problem`): approximate trace norm lower bounds for `RANK_{k, n}`.
* `qcc_rankProblem_canonical_ge` (`thm:rank-lower-bound-CANONICAL`): quantum lower bound for
  `RANK_{k, n}^{F, n, n}`.
* `qcc_rankProblem_ge` (`thm:RANK-lowerbound-intro`): general quantum lower bound for
  `RANK_{r, R}^{F, n, m}` (including `Q^*_{1/4}`).
* `streaming_rank_space_passes_ge` (`thm:RANK-streaming-intro`), `streaming_rank_delta_ge`
  (`cor:streaming`), and `streaming_rank_approx_factor_ge` (Corollary 1.4).
-/

public section

namespace Papers.arxiv_2410_20094

open Finset Module Matrix Cslib Cslib.Communication Cslib.Probability Cslib.Streaming

/-! ### Section 3.5: Approximate trace norm of the rank problem -/

section RankApproxTraceNorm

/-- **Spectral norm bound for `E_φ`** (`eq:E-phi-spectral-norm-bound`, `ff-rank.tex:3220`):
for `φ = phiDual q n k ℓ m` with `ℓ + m ≤ k < n`,
`‖E_φ‖ ≤ 128 * ‖φ‖₁ * q^{-(ℓ * (k - ℓ - m + 1)) / 2} * q^{-n^2}`. -/
theorem specNorm_rankDualMat_phiDual_le (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n k ℓ m : ℕ} (hℓm : ℓ + m ≤ k) (hkn : k < n) :
    let q : ℝ := Fintype.card F
    let φ : ℕ → ℝ := phiDual q n k ℓ m
    specNorm (rankDualMat F n φ) ≤
      128 * (∑ r ∈ Finset.range (n + 1), |φ r|) *
        q ^ (-(((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2)) * (q ^ (n ^ 2))⁻¹ := by
  intro q φ
  have hq2 : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  refine specNorm_rankDualMat_le F n φ (by positivity) fun s hs ↦ ?_
  by_cases hs_le : s ≤ k - ℓ - m
  · obtain ⟨p, hpdeg, hpeval⟩ := gammaMat_poly F hs
    have hdeg : p.degree ≤ (k - ℓ - m : ℕ) :=
      hpdeg.trans (by exact_mod_cast hs_le)
    have hsum0 : ∑ t ∈ Finset.range (n + 1), (φ t : ℂ) * gammaMat F n s t = 0 := by
      have hC : ∑ t ∈ Finset.range (n + 1), (φ t : ℂ) * gammaMat F n s t =
          ((∑ t ∈ Finset.range (n + 1), φ t * p.eval (q ^ (-(t : ℤ))) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htn : t ≤ n := by have := Finset.mem_range.mp ht; omega
        rw [hpeval t htn, Complex.ofReal_mul]
      rw [hC, sum_phiDual_poly_eq_zero hq1 hℓm hkn p hdeg, Complex.ofReal_zero]
    rw [hsum0, norm_zero, mul_zero]
    positivity
  · push Not at hs_le
    have hsum_eq :
        ∑ t ∈ Finset.range (n + 1), (φ t : ℂ) * gammaMat F n s t =
        ∑ t ∈ Finset.Ico ℓ (n + 1), (φ t : ℂ) * gammaMat F n s t := by
      have hsub : Finset.Ico ℓ (n + 1) ⊆ Finset.range (n + 1) := by
        intro t ht; rw [Finset.mem_Ico] at ht; rw [Finset.mem_range]; omega
      refine (Finset.sum_subset hsub fun t ht hnot ↦ ?_).symm
      rw [Finset.mem_range] at ht
      rw [Finset.mem_Ico, not_and_or] at hnot
      have hlt : t < ℓ := by omega
      have h0 : φ t = 0 := phiDual_eq_zero (by omega) (by omega) (by omega) (by omega)
      simp [h0]
    rw [hsum_eq]
    have hnorm_sum :
        ‖∑ t ∈ Finset.Ico ℓ (n + 1), (φ t : ℂ) * gammaMat F n s t‖ ≤
        128 * (∑ r ∈ Finset.range (n + 1), |φ r|) *
          q ^ (-(((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2)) := by
      calc ‖∑ t ∈ Finset.Ico ℓ (n + 1), (φ t : ℂ) * gammaMat F n s t‖
          ≤ ∑ t ∈ Finset.Ico ℓ (n + 1), ‖(φ t : ℂ) * gammaMat F n s t‖ := norm_sum_le _ _
        _ = ∑ t ∈ Finset.Ico ℓ (n + 1), |φ t| * ‖gammaMat F n s t‖ := by
            refine Finset.sum_congr rfl fun t _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ∑ t ∈ Finset.Ico ℓ (n + 1),
              |φ t| * (128 * q ^ (-(((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2))) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            rw [Finset.mem_Ico] at ht
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hgb := gammaMat_norm_le F hs (show t ≤ n by omega)
            refine hgb.trans ?_
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
            have h1 : ((k - ℓ - m + 1 : ℕ) : ℝ) ≤ (s : ℝ) := by
              exact_mod_cast (show k - ℓ - m + 1 ≤ s by omega)
            have h2 : (ℓ : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.1
            have hprod : (ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ) ≤ (s : ℝ) * (t : ℝ) := by
              calc (ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ) ≤ (t : ℝ) * (s : ℝ) :=
                    mul_le_mul h2 h1 (by positivity) (by positivity)
                _ = (s : ℝ) * (t : ℝ) := mul_comm _ _
            linarith
        _ = (∑ t ∈ Finset.Ico ℓ (n + 1), |φ t|) *
              (128 * q ^ (-(((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2))) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ r ∈ Finset.range (n + 1), |φ r|) *
              (128 * q ^ (-(((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ ?_) (fun _ _ _ ↦ abs_nonneg _)
            rw [Finset.mem_Ico] at ht; rw [Finset.mem_range]; omega
        _ = _ := by ring
    calc (q ^ (n ^ 2))⁻¹ * ‖∑ t ∈ Finset.Ico ℓ (n + 1), (φ t : ℂ) * gammaMat F n s t‖
        ≤ (q ^ (n ^ 2))⁻¹ * (128 * (∑ r ∈ Finset.range (n + 1), |φ r|) *
            q ^ (-(((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2))) :=
          mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
      _ = _ := by ring

/-- Intermediate approximate trace norm bound (`eq:F-trace-norm-intermediate`,
`ff-rank.tex:3227`). -/
private theorem approxTraceNorm_rankProblem_intermediate (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {n k ℓ m : ℕ} (hℓm : ℓ + m ≤ k) (hkn : k < n) {δ : ℝ} (hδ : 0 ≤ δ) :
    let q : ℝ := Fintype.card F
    let φ : ℕ → ℝ := phiDual q n k ℓ m
    (1 / 128 : ℝ) *
      (1 - δ - 2 * ∑ r ∈ ((Finset.range (n + 1)).erase k).erase n, |φ r|) *
      q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) * q ^ (n ^ 2) ≤
      approxTraceNorm (rankProblem F n n k n) δ := by
  intro q φ
  have hq2 : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  set tail := ∑ r ∈ ((Finset.range (n + 1)).erase k).erase n, |φ r|
  by_cases hneg : 1 - δ - 2 * tail ≤ 0
  · have hle : (1 / 128 : ℝ) * (1 - δ - 2 * tail) *
        q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) * q ^ (n ^ 2) ≤ 0 := by
      have hpos : 0 ≤ q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) * q ^ (n ^ 2) := by positivity
      nlinarith
    exact hle.trans (approxTraceNorm_nonneg _ _)
  push Not at hneg
  set Φ := rankDualMat F n φ
  set N1 := ∑ r ∈ Finset.range (n + 1), |φ r|
  have hφn : φ n = 1 := phiDual_at_n hq1 hℓm hkn
  have hφk : φ k < 0 := phiDual_at_k_neg hq2 hℓm hkn
  have hN1_ge1 : 1 ≤ N1 := by
    have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    have h1 := Finset.single_le_sum (f := fun r ↦ |φ r|) (fun _ _ ↦ abs_nonneg _) hmem
    rw [hφn, abs_one] at h1
    exact h1
  have hΦ_l1 : l1Norm Φ = N1 := l1Norm_rankDualMat F n φ
  have hΦ_ne : Φ ≠ 0 := by
    intro h0
    have hl1 : l1Norm Φ = 0 := by simp [h0, l1Norm_eq_sum]
    linarith
  have hspec_pos : 0 < specNorm Φ := specNorm_pos_of_ne_zero hΦ_ne
  have hspec_le : specNorm Φ ≤
      128 * N1 * q ^ (-(((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2)) * (q ^ (n ^ 2))⁻¹ :=
    specNorm_rankDualMat_phiDual_le F hℓm hkn
  have hN1_split : N1 = |φ n| + |φ k| + tail := by
    have hn_mem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    have hk_mem : k ∈ (Finset.range (n + 1)).erase n :=
      Finset.mem_erase.mpr ⟨hkn.ne, Finset.mem_range.mpr (by omega)⟩
    have h1 := Finset.add_sum_erase (Finset.range (n + 1)) (fun r ↦ |φ r|) hn_mem
    have h2 := Finset.add_sum_erase ((Finset.range (n + 1)).erase n) (fun r ↦ |φ r|) hk_mem
    have heq : ((Finset.range (n + 1)).erase n).erase k =
        ((Finset.range (n + 1)).erase k).erase n := Finset.erase_right_comm
    rw [heq] at h2
    dsimp only [N1, tail]
    linarith
  have hdom :
      ∑ A : Matrix (Fin n) (Fin n) F, ∑ B : Matrix (Fin n) (Fin n) F,
        (match rankProblem F n n k n A B with | some b => signVal b * Φ A B | none => 0) =
      φ n - φ k := by
    have hpt (A B : Matrix (Fin n) (Fin n) F) :
        (match rankProblem F n n k n A B with | some b => signVal b * Φ A B | none => 0) =
        (if (A + B).rank = n then Φ A B else 0) - (if (A + B).rank = k then Φ A B else 0) := by
      simp only [rankProblem_apply, rankFn_apply]
      by_cases hk : (A + B).rank = k
      · simp [hk, hkn.ne, signVal_false]
      · by_cases hn : (A + B).rank = n
        · simp [hn, hkn.ne', signVal_true]
        · simp [hk, hn]
    simp_rw [hpt, Finset.sum_sub_distrib]
    rw [sum_rankDualMat_of_rank F le_rfl φ, sum_rankDualMat_of_rank F hkn.le φ]
  have hcomp :
      ∑ A : Matrix (Fin n) (Fin n) F, ∑ B : Matrix (Fin n) (Fin n) F,
        (if rankProblem F n n k n A B = none then |Φ A B| else 0) = tail := by
    have hpt (A B : Matrix (Fin n) (Fin n) F) :
        (if rankProblem F n n k n A B = none then |Φ A B| else 0) =
        ∑ r ∈ ((Finset.range (n + 1)).erase k).erase n,
          (if (A + B).rank = r then |Φ A B| else 0) := by
      have hle : (A + B).rank ≤ n := by
        simpa [Matrix.rank, finrank_fin_fun] using Submodule.finrank_le
          (LinearMap.range (A + B).mulVecLin)
      simp only [rankProblem_apply, rankFn_apply]
      by_cases hk : (A + B).rank = k
      · simp only [hk, ↓reduceIte, reduceCtorEq]
        symm; refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hne : r ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [Ne.symm hne]
      · by_cases hn : (A + B).rank = n
        · simp only [hn, hkn.ne', ↓reduceIte, reduceCtorEq]
          symm; refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hne : r ≠ n := (Finset.mem_erase.mp hr).1
          simp [Ne.symm hne]
        · simp only [hk, hn, ↓reduceIte]
          have hmem : (A + B).rank ∈ ((Finset.range (n + 1)).erase k).erase n :=
            Finset.mem_erase.mpr ⟨hn, Finset.mem_erase.mpr ⟨hk, Finset.mem_range.mpr (by omega)⟩⟩
          rw [Finset.sum_eq_single (A + B).rank]
          · simp
          · intro r _ hne; simp [Ne.symm hne]
          · intro h; exact absurd hmem h
    simp_rw [hpt]
    calc ∑ A : Matrix (Fin n) (Fin n) F, ∑ B : Matrix (Fin n) (Fin n) F,
            ∑ r ∈ ((Finset.range (n + 1)).erase k).erase n,
              (if (A + B).rank = r then |Φ A B| else 0)
        = ∑ A : Matrix (Fin n) (Fin n) F,
            ∑ r ∈ ((Finset.range (n + 1)).erase k).erase n,
              ∑ B : Matrix (Fin n) (Fin n) F, (if (A + B).rank = r then |Φ A B| else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r ∈ ((Finset.range (n + 1)).erase k).erase n,
            ∑ A : Matrix (Fin n) (Fin n) F, ∑ B : Matrix (Fin n) (Fin n) F,
              (if (A + B).rank = r then |Φ A B| else 0) := Finset.sum_comm
      _ = tail := Finset.sum_congr rfl fun r hr ↦ sum_abs_rankDualMat_of_rank F
          (by have := Finset.mem_range.mp
                (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2
              omega) φ
  have hnum_ge : (1 - δ - 2 * tail) * N1 ≤
      (∑ A : Matrix (Fin n) (Fin n) F, ∑ B : Matrix (Fin n) (Fin n) F,
        (match rankProblem F n n k n A B with | some b => signVal b * Φ A B | none => 0)) -
      δ * l1Norm Φ -
      ∑ A : Matrix (Fin n) (Fin n) F, ∑ B : Matrix (Fin n) (Fin n) F,
        (if rankProblem F n n k n A B = none then |Φ A B| else 0) := by
    rw [hdom, hΦ_l1, hcomp]
    have habs_n : |φ n| = φ n := by rw [hφn, abs_one]
    have habs_k : |φ k| = -φ k := abs_of_neg hφk
    have htail_nn : 0 ≤ tail := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith
  have hwit := approxTraceNorm_ge_of_witness (rankProblem F n n k n) hδ hΦ_ne
  refine le_trans ?_ hwit
  rw [approxTraceWitnessVal_eq_div]
  have hden_pos : 0 < 128 * N1 * q ^ (-(((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2)) *
      (q ^ (n ^ 2))⁻¹ := by
    have : 0 < N1 := by linarith
    positivity
  calc (1 / 128 : ℝ) * (1 - δ - 2 * tail) *
          q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) * q ^ (n ^ 2)
      = ((1 - δ - 2 * tail) * N1) /
          (128 * N1 * q ^ (-(((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2)) * (q ^ (n ^ 2))⁻¹) := by
        have hN1_ne : N1 ≠ 0 := by linarith
        have hqpow_ne : q ^ (n ^ 2) ≠ 0 := (pow_pos hq0 _).ne'
        have hrpow : q ^ (-(((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2)) =
            (q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2))⁻¹ := Real.rpow_neg hq0.le _
        rw [hrpow]
        field_simp [hN1_ne, hqpow_ne, (Real.rpow_pos_of_pos hq0 _).ne']
    _ ≤ ((1 - δ - 2 * tail) * N1) / specNorm Φ :=
        div_le_div_of_nonneg_left (mul_nonneg hneg.le (by linarith)) hspec_pos hspec_le
    _ ≤ _ := div_le_div_of_nonneg_right hnum_ge hspec_pos.le

/-- **Approximate trace norm lower bound for `RANK_{k, n}`** (`thm:approx-norm-rank-problem`,
`eq:F-m-l-trace-norm-rank`, `ff-rank.tex:3179`):
for `ℓ + m ≤ k < n` and `δ ≥ 0`,
`‖RANK_{k, n}‖_{Σ, δ} ≥ (1 / 150) * (1 - δ - 64 / q^{m + 1}) * q^{ℓ (k - ℓ - m + 1) / 2} * q^{n^2}`.
-/
theorem approxTraceNorm_rankProblem_ge (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n k ℓ m : ℕ} (hℓm : ℓ + m ≤ k) (hkn : k < n) {δ : ℝ} (hδ : 0 ≤ δ) :
    let q : ℝ := Fintype.card F
    (1 / 150 : ℝ) * (1 - δ - 64 / q ^ (m + 1)) *
      q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) * q ^ (n ^ 2) ≤
      approxTraceNorm (rankProblem F n n k n) δ := by
  intro q
  have hq2 : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq0 : 0 < q := by linarith
  by_cases hneg : 1 - δ - 64 / q ^ (m + 1) ≤ 0
  · have hle : (1 / 150 : ℝ) * (1 - δ - 64 / q ^ (m + 1)) *
        q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) * q ^ (n ^ 2) ≤ 0 := by
      have hpos : 0 ≤ q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) * q ^ (n ^ 2) := by positivity
      nlinarith
    exact hle.trans (approxTraceNorm_nonneg _ _)
  push Not at hneg
  have htail := sum_abs_phiDual_tail_le hq2 hℓm hkn
  have htail' : 2 * ∑ r ∈ ((Finset.range (n + 1)).erase k).erase n, |phiDual q n k ℓ m r| ≤
      64 / q ^ (m + 1) := by
    rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv] at htail
    have h64 : 2 * (32 / q ^ (m + 1)) = 64 / q ^ (m + 1) := by ring
    linarith
  have hint := approxTraceNorm_rankProblem_intermediate F hℓm hkn hδ
  refine le_trans ?_ hint
  have hfac : (1 / 150 : ℝ) * (1 - δ - 64 / q ^ (m + 1)) ≤
      (1 / 128 : ℝ) * (1 - δ - 2 * ∑ r ∈ ((Finset.range (n + 1)).erase k).erase n,
        |phiDual q n k ℓ m r|) := by nlinarith
  have hpos : 0 ≤ q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) * q ^ (n ^ 2) := by positivity
  calc (1 / 150 : ℝ) * (1 - δ - 64 / q ^ (m + 1)) *
          q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) * q ^ (n ^ 2)
      = ((1 / 150 : ℝ) * (1 - δ - 64 / q ^ (m + 1))) *
          (q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) * q ^ (n ^ 2)) := by ring
    _ ≤ ((1 / 128 : ℝ) * (1 - δ - 2 * ∑ r ∈ ((Finset.range (n + 1)).erase k).erase n,
          |phiDual q n k ℓ m r|)) *
          (q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) * q ^ (n ^ 2)) :=
        mul_le_mul_of_nonneg_right hfac hpos
    _ = _ := by ring

/-- **Alternative approximate trace norm lower bound for `RANK_{k, n}`**
(`thm:approx-norm-rank-problem`, `eq:F-m-l-trace-norm-rank-alt`, `ff-rank.tex:3180`):
for `k < n` and `δ ≥ 0`,
`‖RANK_{k, n}‖_{Σ, δ} ≥ ((1 - δ) / 150) * q^{k / 2} * q^{n^2}`. -/
theorem approxTraceNorm_rankProblem_ge_alt (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n k : ℕ} (hkn : k < n) {δ : ℝ} (hδ : 0 ≤ δ) :
    let q : ℝ := Fintype.card F
    ((1 - δ) / 150) * q ^ ((k : ℝ) / 2) * q ^ (n ^ 2) ≤
      approxTraceNorm (rankProblem F n n k n) δ := by
  intro q
  have hq0 : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  by_cases hneg : 1 - δ ≤ 0
  · have hle : ((1 - δ) / 150) * q ^ ((k : ℝ) / 2) * q ^ (n ^ 2) ≤ 0 := by
      have hpos : 0 ≤ q ^ ((k : ℝ) / 2) * q ^ (n ^ 2) := by positivity
      nlinarith
    exact hle.trans (approxTraceNorm_nonneg _ _)
  push Not at hneg
  have hint := approxTraceNorm_rankProblem_intermediate F (ℓ := k) (m := 0) (by omega) hkn hδ
  have htail0 : ∑ r ∈ ((Finset.range (n + 1)).erase k).erase n, |phiDual q n k k 0 r| = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_range] at hr
    rw [phiDual_eq_zero (by omega) (by omega) hr.2.1 hr.1, abs_zero]
  have hexp : ((k : ℝ) * ((k - k - 0 + 1 : ℕ) : ℝ)) / 2 = (k : ℝ) / 2 := by
    simp
  dsimp only at hint
  rw [htail0, hexp] at hint
  refine le_trans ?_ hint
  have hpos : 0 ≤ q ^ ((k : ℝ) / 2) * q ^ (n ^ 2) := by positivity
  have hfac : (1 - δ) / 150 ≤ (1 / 128 : ℝ) * (1 - δ - 2 * 0) := by linarith
  calc ((1 - δ) / 150) * q ^ ((k : ℝ) / 2) * q ^ (n ^ 2)
      = ((1 - δ) / 150) * (q ^ ((k : ℝ) / 2) * q ^ (n ^ 2)) := by ring
    _ ≤ ((1 / 128 : ℝ) * (1 - δ - 2 * 0)) * (q ^ ((k : ℝ) / 2) * q ^ (n ^ 2)) :=
        mul_le_mul_of_nonneg_right hfac hpos
    _ = _ := by ring

end RankApproxTraceNorm

/-! ### Section 3.6: Communication lower bounds for the rank problem -/

section RankLowerBounds

/-- Shared deduction of `Q^*_{1/2 - 1/(4 q^{k/3})}(F) ≥ c (1 + k^2 log₂ q)` from the two
approximate trace norm lower bounds of `thm:approx-norm-rank-problem` /
`thm:RANK-vs-DET-trace-norm`. -/
theorem qcc_ge_of_rank_approxTraceNorm_bounds (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n k : ℕ} (_hkn : k < n)
    (G : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F → Option Bool)
    (h1bit : (1 : ℕ∞) ≤ qcc (1 / 2 - 1 / (4 * (Fintype.card F : ℝ) ^ ((k : ℝ) / 3))) G)
    (hmain : ∀ {ℓ m : ℕ}, ℓ + m ≤ k → ∀ {δ : ℝ}, 0 ≤ δ →
      (1 / 150 : ℝ) * (1 - δ - 64 / (Fintype.card F : ℝ) ^ (m + 1)) *
        (Fintype.card F : ℝ) ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) *
        (Fintype.card F : ℝ) ^ (n ^ 2) ≤ approxTraceNorm G δ)
    (halt : ∀ {δ : ℝ}, 0 ≤ δ →
      ((1 - δ) / 150) * (Fintype.card F : ℝ) ^ ((k : ℝ) / 2) *
        (Fintype.card F : ℝ) ^ (n ^ 2) ≤ approxTraceNorm G δ) :
    (Nat.ceil ((1 / 5000 : ℝ) * (1 + (k : ℝ) ^ 2 * Real.logb 2 (Fintype.card F))) : ℕ∞) ≤
      qcc (1 / 2 - 1 / (4 * (Fintype.card F : ℝ) ^ ((k : ℝ) / 3))) G := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  set ε : ℝ := 1 / 2 - 1 / (4 * q ^ ((k : ℝ) / 3))
  have hε0 : 0 ≤ ε := by
    have hqge1 : (1 : ℝ) ≤ q ^ ((k : ℝ) / 3) := Real.one_le_rpow hq1.le (by positivity)
    have : 1 / (4 * q ^ ((k : ℝ) / 3)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp only [ε]; linarith
  have hlog2 : (1 : ℝ) ≤ Real.logb 2 q := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hq2
  have hcard : √((Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) *
      Fintype.card (Matrix (Fin n) (Fin n) F)) = q ^ (n ^ 2) := by
    have hmat : (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) = q ^ (n ^ 2) := by
      have : Fintype.card (Matrix (Fin n) (Fin n) F) = Fintype.card F ^ (n ^ 2) := by
        change Fintype.card (Fin n → Fin n → F) = Fintype.card F ^ (n ^ 2)
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul, sq]
      rw [this, Nat.cast_pow]
    rw [hmat, Real.sqrt_mul_self (by positivity)]
  refine le_qcc_of_forall fun P hP ↦ ?_
  have hP1 : (1 : ℝ) ≤ (P.cost : ℝ) := by
    have h1 : (1 : ℕ∞) ≤ P.cost := h1bit.trans (qcc_le_cost hP)
    exact_mod_cast h1
  have h4 := four_pow_cost_ge_approxTraceNorm hε0 hP
  rw [hcard] at h4
  have hlog4 (X : ℝ) (hXpos : 0 < X) (hX : X ≤ (4 : ℝ) ^ P.cost) :
      Real.logb 2 X ≤ 2 * (P.cost : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hXpos hX
    have h4eq : (4 : ℝ) ^ P.cost = (2 : ℝ) ^ (2 * P.cost) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h1
    push_cast at h1
    exact h1
  have hcost_ge : (1 / 5000 : ℝ) * (1 + (k : ℝ) ^ 2 * Real.logb 2 q) ≤ (P.cost : ℝ) := by
    by_cases hk50 : k ≤ 50
    · have hat := halt (δ := 2 * ε) (by linarith)
      have h1m : 1 - 2 * ε = 1 / (2 * q ^ ((k : ℝ) / 3)) := by dsimp only [ε]; ring
      rw [h1m] at hat
      have hcomb : q ^ ((k : ℝ) ^ 2 / 300) / 900 ≤ (4 : ℝ) ^ P.cost := by
        have hqp : q ^ ((k : ℝ) ^ 2 / 300) ≤ q ^ ((k : ℝ) / 6) := by
          refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
          have hkR : (k : ℝ) ≤ 50 := by exact_mod_cast hk50
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        have hstep : q ^ ((k : ℝ) / 6) / 300 * q ^ (n ^ 2) ≤
            (1 / (2 * q ^ ((k : ℝ) / 3)) / 150) * q ^ ((k : ℝ) / 2) * q ^ (n ^ 2) := by
          have hsub : q ^ ((k : ℝ) / 2) / q ^ ((k : ℝ) / 3) = q ^ ((k : ℝ) / 6) := by
            rw [← Real.rpow_sub hq0]; congr 1; ring
          have hre : (1 / (2 * q ^ ((k : ℝ) / 3)) / 150) * q ^ ((k : ℝ) / 2) * q ^ (n ^ 2) =
              (q ^ ((k : ℝ) / 2) / q ^ ((k : ℝ) / 3)) / 300 * q ^ (n ^ 2) := by ring
          rw [hre, hsub]
        have h1 : q ^ ((k : ℝ) ^ 2 / 300) / 300 * q ^ (n ^ 2) ≤ approxTraceNorm G (2 * ε) := by
          have : q ^ ((k : ℝ) ^ 2 / 300) / 300 * q ^ (n ^ 2) ≤
              q ^ ((k : ℝ) / 6) / 300 * q ^ (n ^ 2) := by gcongr
          exact this.trans (hstep.trans hat)
        calc q ^ ((k : ℝ) ^ 2 / 300) / 900
            = (q ^ ((k : ℝ) ^ 2 / 300) / 300 * q ^ (n ^ 2)) / (3 * q ^ (n ^ 2)) := by
              have : q ^ (n ^ 2) ≠ 0 := (pow_pos hq0 _).ne'
              field_simp [this]; ring
          _ ≤ approxTraceNorm G (2 * ε) / (3 * q ^ (n ^ 2)) :=
              div_le_div_of_nonneg_right h1 (by positivity)
          _ ≤ (4 : ℝ) ^ P.cost := h4
      have hlog := hlog4 _ (by positivity) hcomb
      rw [Real.logb_div (by positivity) (by norm_num),
        Real.logb_rpow_eq_mul_logb_of_pos hq0] at hlog
      have hlog900 : Real.logb 2 900 ≤ 10 := by
        have hlt : (900 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
        calc Real.logb 2 900 ≤ Real.logb 2 ((2 : ℝ) ^ (10 : ℕ)) :=
              Real.logb_le_logb_of_le (by norm_num) (by norm_num) hlt
          _ = 10 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      linarith
    · push Not at hk50
      let ℓ : ℕ := (k + 2) / 3
      let m : ℕ := k / 2
      have hℓm : ℓ + m ≤ k := by dsimp only [ℓ, m]; omega
      have hat := hmain hℓm (δ := 2 * ε) (by linarith)
      have h1m : 1 - 2 * ε = 1 / (2 * q ^ ((k : ℝ) / 3)) := by dsimp only [ε]; ring
      rw [h1m] at hat
      have hsub_lb : 1 / (4 * q ^ ((k : ℝ) / 3)) ≤
          1 / (2 * q ^ ((k : ℝ) / 3)) - 64 / q ^ (m + 1) := by
        have hm1 : (k : ℝ) / 3 + 8 ≤ ((m + 1 : ℕ) : ℝ) := by
          have : 3 * (m + 1) ≥ k + 24 := by dsimp only [m]; omega
          have hR : (3 : ℝ) * ((m + 1 : ℕ) : ℝ) ≥ (k : ℝ) + 24 := by exact_mod_cast this
          linarith
        have hq8 : 256 * q ^ ((k : ℝ) / 3) ≤ q ^ (m + 1) := by
          rw [← Real.rpow_natCast q (m + 1)]
          have h256 : (256 : ℝ) ≤ q ^ (8 : ℝ) := by
            have h28 : (2 : ℝ) ^ (8 : ℕ) ≤ q ^ (8 : ℕ) := pow_le_pow_left₀ (by norm_num) hq2 8
            rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            linarith [show (2 : ℝ) ^ (8 : ℕ) = 256 by norm_num]
          calc 256 * q ^ ((k : ℝ) / 3) ≤ q ^ (8 : ℝ) * q ^ ((k : ℝ) / 3) := by gcongr
            _ = q ^ (8 + (k : ℝ) / 3) := (Real.rpow_add hq0 _ _).symm
            _ ≤ q ^ ((m + 1 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)
        have hdiv : 64 / q ^ (m + 1) ≤ 1 / (4 * q ^ ((k : ℝ) / 3)) := by
          rw [div_le_div_iff₀ (pow_pos hq0 _) (by positivity)]
          linarith
        have hsub : 1 / (2 * q ^ ((k : ℝ) / 3)) - 1 / (4 * q ^ ((k : ℝ) / 3)) =
            1 / (4 * q ^ ((k : ℝ) / 3)) := by ring
        linarith
      have hexp_ge : (k : ℝ) ^ 2 / 48 + (k : ℝ) / 3 ≤
          ((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2 := by
        have hℓ_ge : (k : ℝ) / 3 ≤ (ℓ : ℝ) := by
          have : k ≤ 3 * ℓ := by dsimp only [ℓ]; omega
          have hR : (k : ℝ) ≤ 3 * (ℓ : ℝ) := by exact_mod_cast this
          linarith
        have hrem_ge : (k : ℝ) / 6 ≤ ((k - ℓ - m + 1 : ℕ) : ℝ) := by
          have : k ≤ 6 * (k - ℓ - m + 1) := by dsimp only [ℓ, m]; omega
          have hR : (k : ℝ) ≤ 6 * ((k - ℓ - m + 1 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have hprod : (k : ℝ) ^ 2 / 18 ≤ (ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ) := by
          calc (k : ℝ) ^ 2 / 18 = ((k : ℝ) / 3) * ((k : ℝ) / 6) := by ring
            _ ≤ (ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ) :=
              mul_le_mul hℓ_ge hrem_ge (by positivity) (by positivity)
        have hkR : (51 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk50
        nlinarith
      have hcomb : q ^ ((k : ℝ) ^ 2 / 48) / 1800 ≤ (4 : ℝ) ^ P.cost := by
        have h1 : q ^ ((k : ℝ) ^ 2 / 48) / 600 * q ^ (n ^ 2) ≤ approxTraceNorm G (2 * ε) := by
          have hrp : q ^ ((k : ℝ) ^ 2 / 48) * q ^ ((k : ℝ) / 3) ≤
              q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) := by
            rw [← Real.rpow_add hq0]
            exact Real.rpow_le_rpow_of_exponent_le hq1.le hexp_ge
          have h2 : q ^ ((k : ℝ) ^ 2 / 48) / 600 ≤
              (1 / 150 : ℝ) * (1 / (4 * q ^ ((k : ℝ) / 3))) *
                q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) := by
            have hqne : q ^ ((k : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
            rw [show (1 / 150 : ℝ) * (1 / (4 * q ^ ((k : ℝ) / 3))) *
                q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) =
                q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) / (600 * q ^ ((k : ℝ) / 3)) by ring]
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            linarith
          have h3 : (1 / 150 : ℝ) * (1 / (4 * q ^ ((k : ℝ) / 3))) *
                q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) ≤
              (1 / 150 : ℝ) * (1 / (2 * q ^ ((k : ℝ) / 3)) - 64 / q ^ (m + 1)) *
                q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) := by
            gcongr
          exact (mul_le_mul_of_nonneg_right (h2.trans h3) (by positivity)).trans hat
        calc q ^ ((k : ℝ) ^ 2 / 48) / 1800
            = (q ^ ((k : ℝ) ^ 2 / 48) / 600 * q ^ (n ^ 2)) / (3 * q ^ (n ^ 2)) := by
              have : q ^ (n ^ 2) ≠ 0 := (pow_pos hq0 _).ne'
              field_simp [this]; ring
          _ ≤ approxTraceNorm G (2 * ε) / (3 * q ^ (n ^ 2)) :=
              div_le_div_of_nonneg_right h1 (by positivity)
          _ ≤ (4 : ℝ) ^ P.cost := h4
      have hlog := hlog4 _ (by positivity) hcomb
      rw [Real.logb_div (by positivity) (by norm_num),
        Real.logb_rpow_eq_mul_logb_of_pos hq0] at hlog
      have hlog1800 : Real.logb 2 1800 ≤ 11 := by
        have hlt : (1800 : ℝ) ≤ (2 : ℝ) ^ (11 : ℕ) := by norm_num
        calc Real.logb 2 1800 ≤ Real.logb 2 ((2 : ℝ) ^ (11 : ℕ)) :=
              Real.logb_le_logb_of_le (by norm_num) (by norm_num) hlt
          _ = 11 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      linarith
  exact_mod_cast Nat.ceil_le.mpr hcost_ge

/-- **Canonical quantum lower bound for matrix rank** (`thm:rank-lower-bound-CANONICAL`,
`ff-rank.tex:3243`): there is an absolute constant `c > 0` such that for all finite fields `F`
and `k < n`, `Q^*_{1/2 - 1/(4 |F|^{k/3})}(RANK_{k, n}^{F, n, n}) ≥ c (1 + k^2 log₂ |F|)`. -/
theorem qcc_rankProblem_canonical_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : Type*) [Field F] [Fintype F] {n k : ℕ}, k < n →
      (Nat.ceil (c * (1 + (k : ℝ) ^ 2 * Real.logb 2 (Fintype.card F))) : ℕ∞) ≤
        qcc (1 / 2 - 1 / (4 * (Fintype.card F : ℝ) ^ ((k : ℝ) / 3)))
          (rankProblem F n n k n) := by
  refine ⟨1 / 5000, by norm_num, fun F _ _ n k hkn ↦ ?_⟩
  classical
  have hq0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  have hεlt : 1 / 2 - 1 / (4 * (Fintype.card F : ℝ) ^ ((k : ℝ) / 3)) < 1 / 2 := by
    have : (0 : ℝ) < 1 / (4 * (Fintype.card F : ℝ) ^ ((k : ℝ) / 3)) := by positivity
    linarith
  have h1bit : (1 : ℕ∞) ≤
      qcc (1 / 2 - 1 / (4 * (Fintype.card F : ℝ) ^ ((k : ℝ) / 3))) (rankProblem F n n k n) := by
    refine one_le_qcc_of_flips hεlt
      (x₁ := rankNormalForm F n n k) (x₂ := rankNormalForm F n n n) (y₀ := 0)
      (x₀ := 0) (y₁ := rankNormalForm F n n k) (y₂ := rankNormalForm F n n n) ?_ ?_
    · simp [rankProblem_apply, rankFn_apply, rank_rankNormalForm F hkn.le,
        rank_rankNormalForm F le_rfl,
        hkn.ne']
    · simp [rankProblem_apply, rankFn_apply, rank_rankNormalForm F hkn.le,
        rank_rankNormalForm F le_rfl,
        hkn.ne']
  exact qcc_ge_of_rank_approxTraceNorm_bounds F hkn (rankProblem F n n k n) h1bit
    (fun {ℓ m} hℓm {δ} hδ ↦ approxTraceNorm_rankProblem_ge F hℓm hkn hδ)
    (fun {δ} hδ ↦ approxTraceNorm_rankProblem_ge_alt F hkn hδ)

/-- **General quantum lower bound for matrix rank** (`thm:RANK-lowerbound-intro`,
`ff-rank.tex:423, 3290`): there is an absolute constant `c > 0` such that for all finite fields
`F` and `r < R ≤ min n m`,
`Q^*_{1/2 - 1/(4 |F|^{r/3})}(RANK_{r, R}^{F, n, m}) ≥ c (1 + r^2 log₂ |F|)` and in particular
`Q^*_{1/4}(RANK_{r, R}^{F, n, m}) ≥ c (1 + r^2 log₂ |F|)`. -/
theorem qcc_rankProblem_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : Type*) [Field F] [Fintype F] {n m r R : ℕ},
      r < R → R ≤ min n m →
      (Nat.ceil (c * (1 + (r : ℝ) ^ 2 * Real.logb 2 (Fintype.card F))) : ℕ∞) ≤
        qcc (1 / 2 - 1 / (4 * (Fintype.card F : ℝ) ^ ((r : ℝ) / 3)))
          (rankProblem F n m r R) ∧
      (Nat.ceil (c * (1 + (r : ℝ) ^ 2 * Real.logb 2 (Fintype.card F))) : ℕ∞) ≤
        qcc (1 / 4) (rankProblem F n m r R) := by
  obtain ⟨c, hc, hcan⟩ := qcc_rankProblem_canonical_ge
  refine ⟨c, hc, fun F _ _ n m r R hrR hRmin ↦ ?_⟩
  have hred := commReduces_rankProblem_pad F (r := r) (hRn := hRmin.trans (min_le_left _ _))
    (hRm := hRmin.trans (min_le_right _ _))
  have h1 := (hcan F hrR).trans (qcc_le_of_reduction hred)
  refine ⟨h1, h1.trans (qcc_anti ?_ (rankProblem F n m r R))⟩
  have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hge1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ ((r : ℝ) / 3) :=
    Real.one_le_rpow hq1.le (by positivity)
  have : 1 / (4 * (Fintype.card F : ℝ) ^ ((r : ℝ) / 3)) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

end RankLowerBounds


/-! ### Section 3.8 & Section 1.2: Multi-pass streaming lower bounds for matrix rank -/

section RankStreaming

/-- Row-major stream representation of an `n × n` matrix as a list of `n * n` field elements. -/
@[expose] def matrixRowMajor {F : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) F) : List F :=
  (List.finRange n).flatMap fun i ↦ (List.finRange n).map fun j ↦ M i j

theorem length_matrixRowMajor {F : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    (matrixRowMajor M).length = n * n := by
  simp [matrixRowMajor, List.length_flatMap]

/-- Entry extraction lemma for `matrixRowMajor`: entry `i * n + j` of `matrixRowMajor M` equals
`M i j`. -/
theorem getElem_matrixRowMajor {F : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) F)
    (i j : Fin n) (h : i.1 * n + j.1 < (matrixRowMajor M).length) :
    (matrixRowMajor M)[i.1 * n + j.1]'h = M i j := by
  have htake : ∀ (a : ℕ) (ha : a ≤ n),
      (((List.finRange n).take a).flatMap fun r ↦ (List.finRange n).map fun c ↦ M r c).length =
        a * n ∧
      ∀ (i' j' : Fin n) (hi' : i'.1 < a)
        (h' : i'.1 * n + j'.1 <
          (((List.finRange n).take a).flatMap fun r ↦
            (List.finRange n).map fun c ↦ M r c).length),
        (((List.finRange n).take a).flatMap fun r ↦
          (List.finRange n).map fun c ↦ M r c)[i'.1 * n + j'.1]'h' = M i' j' := by
    intro a
    induction a with
    | zero =>
      intro _; exact ⟨by simp, fun i' _ hi' _ ↦ by omega⟩
    | succ a ih =>
      intro ha
      have ⟨hlen_prev, hget_prev⟩ := ih (by omega)
      have hsplit : (List.finRange n).take (a + 1) =
          (List.finRange n).take a ++ [⟨a, ha⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp
      have hrow_len : ((List.finRange n).map fun c ↦ M ⟨a, ha⟩ c).length = n := by simp
      have hlen : (((List.finRange n).take (a + 1)).flatMap fun r ↦
          (List.finRange n).map fun c ↦ M r c).length = (a + 1) * n := by
        rw [hsplit, List.flatMap_append, List.length_append, hlen_prev, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, hrow_len]
        ring
      refine ⟨hlen, fun i' j' hi' h' ↦ ?_⟩
      simp only [hsplit, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      by_cases hlt : i'.1 < a
      · have hidx : i'.1 * n + j'.1 <
            (((List.finRange n).take a).flatMap fun r ↦
              (List.finRange n).map fun c ↦ M r c).length := by
          rw [hlen_prev]
          have : i'.1 * n + j'.1 < (i'.1 + 1) * n := by nlinarith [j'.2]
          have : (i'.1 + 1) * n ≤ a * n := Nat.mul_le_mul_right n (by omega)
          omega
        rw [List.getElem_append_left hidx]
        exact hget_prev i' j' hlt hidx
      · have heq : i'.1 = a := by omega
        have hidx : (((List.finRange n).take a).flatMap fun r ↦
            (List.finRange n).map fun c ↦ M r c).length ≤ i'.1 * n + j'.1 := by
          rw [hlen_prev, heq]; omega
        rw [List.getElem_append_right hidx]
        have hsub : i'.1 * n + j'.1 -
            (((List.finRange n).take a).flatMap fun r ↦
              (List.finRange n).map fun c ↦ M r c).length = j'.1 := by
          rw [hlen_prev, heq]; omega
        simp only [List.getElem_map, List.getElem_finRange]
        exact congrArg₂ M (Fin.ext heq.symm) (Fin.ext (by rw [Fin.val_cast]; exact hsub))
  have hfull := (htake n le_rfl).2 i j i.2
  have htake_eq : (List.finRange n).take n = List.finRange n := by
    rw [List.take_of_length_le]; simp
  simpa only [matrixRowMajor, htake_eq] using
    hfull (by simpa only [matrixRowMajor, htake_eq] using h)

/-- Li–Sun–Wang–Woodruff block embedding `M(A, B)` of `A, B ∈ F^{m × m}` (with `m = ⌊n/2⌋`) into
an `n × n` matrix with `rk M(A, B) = rk(A + B) + ⌈n/2⌉` (`ff-rank.tex:3511`). -/
def streamingBlockMat {F : Type*} [Ring F] {n : ℕ}
    (A B : Matrix (Fin (n / 2)) (Fin (n / 2)) F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦
    if hi : i.1 < n / 2 then
      if hj : j.1 < n / 2 then A ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else if j.1 = i.1 + n / 2 then -1
      else 0
    else if hi2 : i.1 < 2 * (n / 2) then
      if hj : j.1 < n / 2 then B ⟨i.1 - n / 2, by omega⟩ ⟨j.1, hj⟩
      else if i.1 = j.1 then 1
      else 0
    else
      if i.1 = j.1 then 1 else 0

private theorem rank_streamingBlockMat {F : Type*} [Field F] {n : ℕ}
    (A B : Matrix (Fin (n / 2)) (Fin (n / 2)) F) :
    (streamingBlockMat A B).rank = (A + B).rank + (n - n / 2) := by
  classical
  let m : ℕ := n / 2
  have h2m : 2 * m ≤ n := by dsimp only [m]; omega
  let E : Matrix (Fin n) (Fin n) F :=
    Matrix.of fun i j ↦
      if i = j then 1 else if i.1 < m ∧ j.1 = i.1 + m then 1 else 0
  let C : Matrix (Fin n) (Fin n) F :=
    Matrix.of fun i j ↦
      if i = j then 1
      else if hi : m ≤ i.1 ∧ i.1 < 2 * m then
        if hj : j.1 < m then -B ⟨i.1 - m, by omega⟩ ⟨j.1, hj⟩ else 0
      else 0
  have hE_upper : E.BlockTriangular id := by
    intro i j hij
    have hlt : j.1 < i.1 := hij
    have hne : i ≠ j := fun h ↦ by subst h; omega
    simp only [E, Matrix.of_apply, hne, ↓reduceIte]
    split_ifs with h
    · omega
    · rfl
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hE_upper]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [E]
  have hC_lower : C.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i.1 < j.1 := hij
    have hne : i ≠ j := fun h ↦ by subst h; omega
    simp only [C, Matrix.of_apply, hne, ↓reduceIte]
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl
  have hC_det : C.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular C hC_lower]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [C]
  let D : Matrix (Fin n) (Fin n) F :=
    Matrix.of fun i j ↦
      if hi : i.1 < m then
        if hj : j.1 < m then (A + B) ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if i = j then 1 else 0
  have hEMC : E * streamingBlockMat A B * C = D := by
    have hEM : E * streamingBlockMat A B =
        Matrix.of fun i j ↦
          if hi : i.1 < m then
            if hj : j.1 < m then (A + B) ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
          else if hi2 : i.1 < 2 * m then
            if hj : j.1 < m then B ⟨i.1 - m, by omega⟩ ⟨j.1, hj⟩
            else if i.1 = j.1 then 1 else 0
          else if i.1 = j.1 then 1 else 0 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply]
      by_cases hi : i.1 < m
      · let i' : Fin n := ⟨i.1 + m, by omega⟩
        have hii' : i ≠ i' := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp only [i', m] at hv hi; omega
        rw [Finset.sum_eq_add i i' hii']
        · have hnotlt : ¬(i.1 + n / 2 < n / 2) := by omega
          have hlt2m : i.1 + n / 2 < 2 * (n / 2) := by dsimp only [m] at hi; omega
          have hsubm : i.1 + n / 2 - n / 2 = i.1 := Nat.add_sub_cancel _ _
          have hne_i' : i ≠ ⟨i.1 + n / 2, by omega⟩ := hii'
          dsimp only [E, streamingBlockMat, Matrix.of_apply, i', m] at hi ⊢
          simp only [hi, ↓reduceIte, ↓reduceDIte, hne_i', and_self, one_mul, hnotlt, hlt2m]
          by_cases hj : j.1 < n / 2
          · simp only [hj, ↓reduceDIte, Matrix.add_apply]
            have hfin : (⟨i.1 + n / 2 - n / 2, by omega⟩ : Fin (n / 2)) = ⟨i.1, hi⟩ :=
              Fin.ext hsubm
            rw [hfin]
          · by_cases hj2 : j.1 = i.1 + n / 2
            · simp only [hj2, hnotlt, ↓reduceDIte, ↓reduceIte]; ring
            · have hj2' : i.1 + n / 2 ≠ j.1 := Ne.symm hj2
              simp only [hj, hj2, hj2', ↓reduceDIte, ↓reduceIte, add_zero]
        · rintro k _ ⟨hk1, hk2⟩
          have hk1' : i ≠ k := Ne.symm hk1
          have hk2' : k.1 ≠ i.1 + m := fun h ↦ hk2 (Fin.ext h)
          simp [E, hk1', hk2']
        · intro h; exact absurd (Finset.mem_univ i) h
        · intro h; exact absurd (Finset.mem_univ i') h
      · rw [Finset.sum_eq_single i]
        · have hi' : ¬(i.1 < n / 2) := hi
          simp only [E, streamingBlockMat, Matrix.of_apply, hi, hi', ↓reduceIte, ↓reduceDIte,
            one_mul]
          rfl
        · intro k _ hk
          simp [E, Ne.symm hk, hi]
        · intro h; exact absurd (Finset.mem_univ i) h
    rw [hEM]
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, D]
    by_cases hi : i.1 < m
    · by_cases hj : j.1 < m
      · rw [Finset.sum_eq_single j]
        · simp [C, hi, hj]
        · intro k _ hk
          by_cases hk1 : k.1 < m
          · simp [C, hi, hk, show ¬(m ≤ k.1 ∧ k.1 < 2 * m) by omega]
          · simp [hi, hk1]
        · intro h; exact absurd (Finset.mem_univ j) h
      · simp only [hi, hj, ↓reduceDIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk1 : k.1 < m
        · have hkj : k ≠ j := fun h ↦ hj (h ▸ hk1)
          simp [C, hk1, hkj, hj]
        · simp [hk1]
    · by_cases hi2 : i.1 < 2 * m
      · by_cases hj : j.1 < m
        · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
          rw [Finset.sum_eq_add j i (Ne.symm hij)]
          · simp [C, hi, hi2, hj, hij, show m ≤ i.1 by omega]
          · rintro k _ ⟨hkj, hki⟩
            by_cases hk1 : k.1 < m
            · simp [C, hkj, show ¬(m ≤ k.1 ∧ k.1 < 2 * m) by omega]
            · have hik : i.1 ≠ k.1 := fun h ↦ hki (Fin.ext h.symm)
              simp [hi, hi2, hk1, hik]
          · intro h; exact absurd (Finset.mem_univ j) h
          · intro h; exact absurd (Finset.mem_univ i) h
        · rw [Finset.sum_eq_single i]
          · by_cases hij : i = j
            · subst hij; simp [C, hi, hi2]
            · simp [C, hi, hi2, hj, hij]
          · intro k _ hki
            by_cases hk1 : k.1 < m
            · have hkj : k ≠ j := fun h ↦ hj (h ▸ hk1)
              simp [C, hkj, hj]
            · have hik : i.1 ≠ k.1 := fun h ↦ hki (Fin.ext h.symm)
              simp [hi, hi2, hk1, hik]
          · intro h; exact absurd (Finset.mem_univ i) h
      · rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst hij; simp [C, hi, hi2]
          · simp [C, hi, hi2, hij]
        · intro k _ hki
          have hik : i.1 ≠ k.1 := fun h ↦ hki (Fin.ext h.symm)
          simp [hi, hi2, hik]
        · intro h; exact absurd (Finset.mem_univ i) h
  have hrank_eq : (streamingBlockMat A B).rank = D.rank := by
    rw [← hEMC]
    have hE_unit : IsUnit E.det := by rw [hE_det]; exact isUnit_one
    have hC_unit : IsUnit C.det := by rw [hC_det]; exact isUnit_one
    have h1 := Matrix.rank_mul_eq_left_of_isUnit_det C (E * streamingBlockMat A B) hC_unit
    have h2 := Matrix.rank_mul_eq_right_of_isUnit_det E (streamingBlockMat A B) hE_unit
    rw [h1, h2]
  rw [hrank_eq]
  -- Compute `D.rank = (A + B).rank + (n - m)`.
  let e : (Fin n → F) ≃ₗ[F] (Fin m → F) × (Fin (n - m) → F) :=
    { toFun := fun v ↦ (fun i ↦ v ⟨i.1, by omega⟩, fun j ↦ v ⟨m + j.1, by omega⟩)
      invFun := fun p i ↦
        if hi : i.1 < m then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - m, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ by
        ext i; dsimp only; split_ifs with hi
        · rfl
        · congr 1; exact Fin.ext (Nat.add_sub_of_le (not_lt.mp hi))
      right_inv := fun p ↦ by
        apply Prod.ext <;> ext i <;> simp [i.2, show ¬(m + i.1 < m) by omega] }
  have hrange : (LinearMap.range D.mulVecLin).map e.toLinearMap =
      (LinearMap.range (A + B).mulVecLin).prod ⊤ := by
    ext ⟨u, w⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_prod, Submodule.mem_top,
      and_true]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, hx⟩
      refine ⟨fun j ↦ x ⟨j.1, by omega⟩, ?_⟩
      have h1 := congrArg Prod.fst hx
      dsimp only at h1
      rw [← h1]
      ext i
      have hi' : (⟨i.1, by omega⟩ : Fin n).1 < m := i.2
      simp only [e, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct, D, Matrix.of_apply, hi', ↓reduceDIte]
      symm
      rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE (by omega : m ≤ n)))
        (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective _ h)]
        refine Finset.sum_congr rfl fun j _ ↦ by
          simp only [Fin.val_castLE, Fin.is_lt, ↓reduceDIte, Fin.eta, Matrix.add_apply,
            mul_eq_mul_left_iff]
          left; rfl
      · intro k _ hk
        have hge : ¬(k.1 < m) := fun hlt ↦
          hk (Finset.mem_image.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hge]
    · rintro ⟨x, rfl⟩
      refine ⟨D.mulVecLin (e.symm (x, w)), ⟨e.symm (x, w), rfl⟩, ?_⟩
      apply Prod.ext <;> ext i
      · have hi' : (⟨i.1, by omega⟩ : Fin n).1 < m := i.2
        simp only [e, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
          dotProduct, D, Matrix.of_apply, hi', ↓reduceDIte]
        rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE (by omega : m ≤ n)))
          (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective _ h)]
          refine Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
        · intro k _ hk
          have hge : ¬(k.1 < m) := fun hlt ↦
            hk (Finset.mem_image.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [hge]
      · simp only [e, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
          dotProduct, D, Matrix.of_apply, show ¬(m + i.1 < m) by omega, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨m + i.1, by omega⟩]
        · simp [show ¬(m + i.1 < m) by omega]
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
  change finrank F (LinearMap.range D.mulVecLin) =
    finrank F (LinearMap.range (A + B).mulVecLin) + (n - m)
  let eProd : (LinearMap.range (A + B).mulVecLin).prod (⊤ : Submodule F (Fin (n - m) → F)) ≃ₗ[F]
      LinearMap.range (A + B).mulVecLin × (Fin (n - m) → F) :=
    { toFun := fun p ↦ (⟨p.1.1, p.2.1⟩, p.1.2)
      invFun := fun p ↦ ⟨(p.1.1, p.2), p.1.2, trivial⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq.symm, hrange,
    eProd.finrank_eq, Module.finrank_prod, finrank_fin_fun]

/-- **Multi-pass streaming lower bound for matrix rank** (`thm:RANK-streaming-intro`,
`ff-rank.tex:495, 3487`): there is an absolute constant `c > 0` such that for all finite fields `F`,
`n / 2 ≤ r < R ≤ n`, and any `k`-pass (`k ≥ 1`) randomized streaming algorithm `μ` using space
`≤ s` bits that distinguishes `rk M = r` from `rk M = R` (in row-major order) with error at most
`1/2 - 1/(4 |F|^{(r - ⌈n/2⌉)/3})`, we have
`c * (1 + (r - ⌈n/2⌉)^2 * log₂ |F|) ≤ s * k + 1`. -/
theorem streaming_rank_space_passes_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : Type*) [Field F] [Fintype F] {n r R : ℕ},
      (n + 1) / 2 ≤ r → r < R → R ≤ n →
      ∀ {σ β : Type*} (μ : MultiPass.Randomized σ F β) {k s : ℕ}, 0 < k →
        μ.SpaceLE k (n * n) s → ∀ (d : β → Bool),
        (∀ (M : Matrix (Fin n) (Fin n) F) (b : Bool),
          rankFn F n n r R M = some b →
          (μ.toOuterMeasure {A | d (A.run k (matrixRowMajor M)) ≠ b}).toReal ≤
            1 / 2 - 1 / (4 * (Fintype.card F : ℝ) ^ (((r - (n + 1) / 2 : ℕ) : ℝ) / 3))) →
        c * (1 + ((r - (n + 1) / 2 : ℕ) : ℝ) ^ 2 * Real.logb 2 (Fintype.card F)) ≤
          (s : ℝ) * (k : ℝ) + 1 := by
  obtain ⟨c0, hc0, hqcc⟩ := qcc_rankProblem_ge
  refine ⟨c0 / 4, by positivity, fun F _ _ n r R hr_lo hrR hRn σ β μ k s hk hspace d hacc ↦ ?_⟩
  set m : ℕ := n / 2
  set ceilHalf : ℕ := (n + 1) / 2
  have hceil_eq : n - m = ceilHalf := by dsimp only [m, ceilHalf]; omega
  set r' : ℕ := r - ceilHalf
  set R' : ℕ := R - ceilHalf
  have hr'R' : r' < R' := by dsimp only [r', R']; omega
  have hR'm : R' ≤ min m m := by dsimp only [R', m, ceilHalf]; omega
  set ε : ℝ := 1 / 2 - 1 / (4 * (Fintype.card F : ℝ) ^ ((r' : ℝ) / 3))
  have hε0 : 0 ≤ ε := by
    have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
    have hge : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ ((r' : ℝ) / 3) :=
      Real.one_le_rpow hq1.le (by positivity)
    have : 1 / (4 * (Fintype.card F : ℝ) ^ ((r' : ℝ) / 3)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp only [ε]; linarith
  let u (A : Matrix (Fin m) (Fin m) F) : List F :=
    ((List.finRange n).take m).flatMap fun i ↦
      (List.finRange n).map fun j ↦
        if hi : i.1 < m then
          if hj : j.1 < m then A ⟨i.1, hi⟩ ⟨j.1, hj⟩
          else if j.1 = i.1 + m then -1 else 0
        else 0
  let v (B : Matrix (Fin m) (Fin m) F) : List F :=
    ((List.finRange n).drop m).flatMap fun i ↦
      (List.finRange n).map fun j ↦
        if hi2 : i.1 < 2 * m then
          if hj : j.1 < m then B ⟨i.1 - m, by omega⟩ ⟨j.1, hj⟩
          else if i.1 = j.1 then 1 else 0
        else if i.1 = j.1 then 1 else 0
  have huv (A B : Matrix (Fin m) (Fin m) F) :
      u A ++ v B = matrixRowMajor (streamingBlockMat A B) := by
    rw [show matrixRowMajor (streamingBlockMat A B) =
        ((List.finRange n).take m ++ (List.finRange n).drop m).flatMap
          (fun i ↦ (List.finRange n).map fun j ↦ streamingBlockMat A B i j) by
        rw [List.take_append_drop]; rfl, List.flatMap_append]
    congr 1
    · refine List.flatMap_congr fun i hi ↦ ?_
      have him : i.1 < m := by
        obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hi
        rw [List.getElem_take, List.getElem_finRange] at heq
        rw [List.length_take, List.length_finRange] at hk
        have : k < m := lt_of_lt_of_le hk (Nat.min_le_left _ _)
        subst heq; exact this
      refine List.map_congr_left fun j _ ↦ ?_
      simp [streamingBlockMat, m, him]
    · refine List.flatMap_congr fun i hi ↦ ?_
      have him : ¬(i.1 < m) := by
        obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hi
        rw [List.getElem_drop, List.getElem_finRange] at heq
        have hval := congrArg Fin.val heq
        simp at hval
        omega
      refine List.map_congr_left fun j _ ↦ ?_
      simp [streamingBlockMat, m, him]
  have hrcc : rcc ε (rankProblem F m m r' R') ≤ (2 * k - 1) * s + 1 := by
    refine rcc_le_of_multiPass_spaceLE μ hk hspace u v
      (fun A B ↦ by rw [huv, length_matrixRowMajor]) d (rankProblem F m m r' R') hε0 ?_
    intro A B b hF
    rw [huv]
    refine hacc (streamingBlockMat A B) b ?_
    have hrk : (streamingBlockMat A B).rank = (A + B).rank + ceilHalf := by
      rw [rank_streamingBlockMat, hceil_eq]
    simp only [rankProblem_apply, rankFn_apply, hrk] at hF ⊢
    split_ifs at hF with h1 h2
    · have : (A + B).rank + ceilHalf = r := by dsimp only [r'] at h1; omega
      simp only [this, ↓reduceIte]; exact hF
    · have hne : (A + B).rank + ceilHalf ≠ r := by dsimp only [r'] at h1; omega
      have heq : (A + B).rank + ceilHalf = R := by dsimp only [R'] at h2; omega
      simp only [hne, ↓reduceIte]
      simp only [heq, ↓reduceIte]
      exact hF
  have hq := (hqcc F hr'R' hR'm).1
  have hq2 := hq.trans ((qcc_le_two_mul_rcc hε0).trans (mul_le_mul_right hrcc 2))
  have hnat : Nat.ceil (c0 * (1 + (r' : ℝ) ^ 2 * Real.logb 2 (Fintype.card F))) ≤
      2 * ((2 * k - 1) * s + 1) := by
    exact_mod_cast hq2
  have hreal : c0 * (1 + (r' : ℝ) ^ 2 * Real.logb 2 (Fintype.card F)) ≤
      (2 * ((2 * k - 1) * s + 1) : ℕ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  have hbound : ((2 * ((2 * k - 1) * s + 1) : ℕ) : ℝ) ≤ 4 * ((s : ℝ) * (k : ℝ) + 1) := by
    have hnat_le : 2 * ((2 * k - 1) * s + 1) ≤ 4 * (s * k + 1) := by
      have : (2 * k - 1) * s ≤ 2 * k * s := Nat.mul_le_mul_right s (Nat.sub_le _ _)
      nlinarith
    have hR : ((2 * ((2 * k - 1) * s + 1) : ℕ) : ℝ) ≤ ((4 * (s * k + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat_le
    push_cast at hR ⊢
    exact hR
  linarith

/-- **Streaming space lower bound for distinguishing rank `⌊δ n⌋` from `n`**
(`cor:streaming`, `ff-rank.tex:518`). -/
theorem streaming_rank_delta_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : Type*) [Field F] [Fintype F] {δ : ℝ} {n : ℕ},
      1 / 2 < δ → δ < 1 → 5 / (δ - 1 / 2) ≤ (n : ℝ) →
      ∀ {σ β : Type*} (μ : MultiPass.Randomized σ F β) {k s : ℕ}, 0 < k →
        μ.SpaceLE k (n * n) s → ∀ (d : β → Bool),
        (∀ (M : Matrix (Fin n) (Fin n) F) (b : Bool),
          rankFn F n n (Nat.floor (δ * n)) n M = some b →
          (μ.toOuterMeasure {A | d (A.run k (matrixRowMajor M)) ≠ b}).toReal ≤
            1 / 2 - (Fintype.card F : ℝ) ^ (-((δ - 1 / 2) * n / 5))) →
        c * ((δ - 1 / 2) ^ 2 * (n : ℝ) ^ 2 * Real.logb 2 (Fintype.card F)) ≤
          (s : ℝ) * (k : ℝ) + 1 := by
  obtain ⟨c0, hc0, hstr⟩ := streaming_rank_space_passes_ge
  refine ⟨c0 / 4, by positivity, fun F _ _ δ n hδlo hδhi hn σ β μ k s hk hspace d hacc ↦ ?_⟩
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hdn : 5 ≤ (δ - 1 / 2) * (n : ℝ) := by
    have hpos : 0 < δ - 1 / 2 := by linarith
    rwa [div_le_iff₀ hpos, mul_comm] at hn
  set r : ℕ := Nat.floor (δ * n)
  have hr_ge : (δ * n) - 1 < (r : ℝ) := Nat.sub_one_lt_floor _
  have hr_le : (r : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
  have hceil_le : (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 + 1 / 2 := by
    have : 2 * ((n + 1) / 2) ≤ n + 1 := Nat.mul_div_le (n + 1) 2
    have hR : (2 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hdiff_ge : (δ - 1 / 2) * (n : ℝ) - 3 / 2 ≤ (r : ℝ) - (((n + 1) / 2 : ℕ) : ℝ) := by linarith
  have hlo : (n + 1) / 2 ≤ r := by
    have : (((n + 1) / 2 : ℕ) : ℝ) ≤ (r : ℝ) := by linarith
    exact_mod_cast this
  have hrlt : r < n := by
    have hlt : (r : ℝ) < (n : ℝ) := by
      have hn_pos : (0 : ℝ) < n := by nlinarith
      nlinarith
    exact_mod_cast hlt
  have hdiffR : ((r - (n + 1) / 2 : ℕ) : ℝ) = (r : ℝ) - (((n + 1) / 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hlo]
  have hdiff_half : (δ - 1 / 2) * (n : ℝ) / 2 ≤ ((r - (n + 1) / 2 : ℕ) : ℝ) := by
    rw [hdiffR]; linarith
  have herr :
      1 / 2 - q ^ (-((δ - 1 / 2) * n / 5)) ≤
      1 / 2 - 1 / (4 * q ^ (((r - (n + 1) / 2 : ℕ) : ℝ) / 3)) := by
    have hle : q ^ ((δ - 1 / 2) * (n : ℝ) / 5) ≤ 4 * q ^ (((r - (n + 1) / 2 : ℕ) : ℝ) / 3) := by
      have h1 : q ^ ((δ - 1 / 2) * (n : ℝ) / 5) ≤ q ^ (((r - (n + 1) / 2 : ℕ) : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le hq1.le (by rw [hdiffR]; linarith)
      linarith [Real.rpow_pos_of_pos hq0 (((r - (n + 1) / 2 : ℕ) : ℝ) / 3)]
    have hinv : 1 / (4 * q ^ (((r - (n + 1) / 2 : ℕ) : ℝ) / 3)) ≤
        q ^ (-((δ - 1 / 2) * (n : ℝ) / 5)) := by
      rw [Real.rpow_neg hq0.le, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos hq0 _) hle
    linarith
  have hmain := hstr F hlo hrlt le_rfl μ hk hspace d (fun M b hb ↦ (hacc M b hb).trans herr)
  have hlog2_nn : 0 ≤ Real.logb 2 q := Real.logb_nonneg (by norm_num) hq1.le
  have hsq : ((δ - 1 / 2) * (n : ℝ)) ^ 2 / 4 ≤ ((r - (n + 1) / 2 : ℕ) : ℝ) ^ 2 := by
    nlinarith
  have hstep : (c0 / 4) * ((δ - 1 / 2) ^ 2 * (n : ℝ) ^ 2 * Real.logb 2 q) ≤
      c0 * (1 + ((r - (n + 1) / 2 : ℕ) : ℝ) ^ 2 * Real.logb 2 q) := by
    have h1 : (δ - 1 / 2) ^ 2 * (n : ℝ) ^ 2 / 4 * Real.logb 2 q ≤
        ((r - (n + 1) / 2 : ℕ) : ℝ) ^ 2 * Real.logb 2 q := by
      have : (δ - 1 / 2) ^ 2 * (n : ℝ) ^ 2 / 4 = ((δ - 1 / 2) * (n : ℝ)) ^ 2 / 4 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hsq hlog2_nn
    nlinarith
  exact hstep.trans hmain

/-- **Streaming space lower bound for multiplicative rank approximation**
(Corollary 1.4, `ff-rank.tex:554`): for any constant `c_apx ∈ [1, √2)` and any `k`-pass streaming
algorithm approximating `rk M` within a factor of `c_apx` with probability at least
`1/2 + |F|^{-(2 - c_apx^2) n / 40}` (for `n ≥ 40 / (2 - c_apx^2)`), the space `s` satisfies
`c * (2 - c_apx^2)^2 * n^2 * log₂ |F| ≤ s * k + 1`. -/
theorem streaming_rank_approx_factor_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : Type*) [Field F] [Fintype F] {c_apx : ℝ} {n : ℕ},
      1 ≤ c_apx → c_apx ^ 2 < 2 → 40 / (2 - c_apx ^ 2) ≤ (n : ℝ) →
      ∀ {σ : Type*} (μ : MultiPass.Randomized σ F ℝ) {k s : ℕ}, 0 < k →
        μ.SpaceLE k (n * n) s →
        (∀ M : Matrix (Fin n) (Fin n) F,
          (μ.toOuterMeasure {A | ¬((M.rank : ℝ) / c_apx ≤ A.run k (matrixRowMajor M) ∧
            A.run k (matrixRowMajor M) ≤ c_apx * (M.rank : ℝ))}).toReal ≤
          1 / 2 - (Fintype.card F : ℝ) ^ (-((2 - c_apx ^ 2) * n / 40))) →
        c * ((2 - c_apx ^ 2) ^ 2 * (n : ℝ) ^ 2 * Real.logb 2 (Fintype.card F)) ≤
          (s : ℝ) * (k : ℝ) + 1 := by
  obtain ⟨c0, hc0, hdel⟩ := streaming_rank_delta_ge
  refine ⟨c0 / 64, by positivity, fun F _ _ c_apx n hc1 hc2 hn σ μ k s hk hspace happrox ↦ ?_⟩
  set δ : ℝ := (1 / 2 + 1 / c_apx ^ 2) / 2
  have hc_pos : 0 < c_apx := by linarith
  have hcsq_pos : 0 < c_apx ^ 2 := by positivity
  have hcsq_ge1 : 1 ≤ c_apx ^ 2 := by nlinarith
  have hδ_lo : 1 / 2 < δ := by
    dsimp only [δ]
    have : 1 / 2 < 1 / c_apx ^ 2 := by rw [div_lt_div_iff₀ (by norm_num) hcsq_pos]; linarith
    linarith
  have hδ_hi : δ < 1 := by
    dsimp only [δ]
    have : 1 / c_apx ^ 2 ≤ 1 := by rw [div_le_one hcsq_pos]; linarith
    linarith
  have hδ_sub : δ - 1 / 2 = (2 - c_apx ^ 2) / (4 * c_apx ^ 2) := by
    dsimp only [δ]; field_simp [hcsq_pos.ne']; ring
  have hδ_lb : (2 - c_apx ^ 2) / 8 ≤ δ - 1 / 2 := by
    rw [hδ_sub, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hn_del : 5 / (δ - 1 / 2) ≤ (n : ℝ) := by
    calc 5 / (δ - 1 / 2) ≤ 5 / ((2 - c_apx ^ 2) / 8) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith) hδ_lb
      _ = 40 / (2 - c_apx ^ 2) := by
          have hne : (2 : ℝ) - c_apx ^ 2 ≠ 0 := by linarith
          field_simp [hne]; ring
      _ ≤ (n : ℝ) := hn
  have hdec_err :
      ∀ (M : Matrix (Fin n) (Fin n) F) (b : Bool),
        rankFn F n n (Nat.floor (δ * n)) n M = some b →
        (μ.toOuterMeasure {A | decide ((n : ℝ) / c_apx ≤ A.run k (matrixRowMajor M)) ≠ b}).toReal ≤
          1 / 2 - (Fintype.card F : ℝ) ^ (-((δ - 1 / 2) * n / 5)) := by
    intro M b hb
    have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
    have hq0 : (0 : ℝ) < Fintype.card F := by linarith
    have herr_cmp :
        1 / 2 - (Fintype.card F : ℝ) ^ (-((2 - c_apx ^ 2) * n / 40)) ≤
        1 / 2 - (Fintype.card F : ℝ) ^ (-((δ - 1 / 2) * n / 5)) := by
      have hexp : -((δ - 1 / 2) * n / 5) ≤ -((2 - c_apx ^ 2) * n / 40) := by
        have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      linarith [Real.rpow_le_rpow_of_exponent_le hq1.le hexp]
    refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (PMF.toOuterMeasure_mono _ ?_)).trans ((happrox M).trans herr_cmp)
    intro A ⟨hA, _⟩
    simp only [Set.mem_ofPred_eq] at hA ⊢
    rintro ⟨hlo_a, hhi_a⟩
    simp only [rankFn_apply] at hb
    split_ifs at hb with h1 h2
    · cases hb
      simp only [ne_eq, decide_eq_false_iff_not, not_lt, not_le] at hA
      have hfl : (Nat.floor (δ * n) : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
      have hlt_c : c_apx * (δ * n) < (n : ℝ) / c_apx := by
        have hn_pos : (0 : ℝ) < n := by
          have : (0 : ℝ) < 40 / (2 - c_apx ^ 2) := div_pos (by norm_num) (by linarith)
          linarith
        have hδ_lt : δ < 1 / c_apx ^ 2 := by
          dsimp only [δ]
          have : 1 / 2 < 1 / c_apx ^ 2 := by rw [div_lt_div_iff₀ (by norm_num) hcsq_pos]; linarith
          linarith
        have hmul : c_apx * δ < 1 / c_apx := by
          have := mul_lt_mul_of_pos_left hδ_lt hc_pos
          have hsimp : c_apx * (1 / c_apx ^ 2) = 1 / c_apx := by field_simp [hc_pos.ne']
          linarith
        have := mul_lt_mul_of_pos_right hmul hn_pos
        linarith [show (1 / c_apx) * (n : ℝ) = (n : ℝ) / c_apx by ring]
      rw [h1] at hhi_a
      have : c_apx * (Nat.floor (δ * n) : ℝ) ≤ c_apx * (δ * n) :=
        mul_le_mul_of_nonneg_left hfl hc_pos.le
      linarith
    · cases hb
      simp only [ne_eq, decide_eq_true_eq] at hA
      rw [h2] at hlo_a
      exact hA hlo_a
  have hmain := hdel F hδ_lo hδ_hi hn_del μ hk hspace
    (fun x ↦ decide ((n : ℝ) / c_apx ≤ x)) hdec_err
  have hlog2_nn : 0 ≤ Real.logb 2 (Fintype.card F : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (Fintype.one_lt_card (α := F)).le)
  have hsq : (2 - c_apx ^ 2) ^ 2 / 64 ≤ (δ - 1 / 2) ^ 2 := by nlinarith
  have hstep : (c0 / 64) * ((2 - c_apx ^ 2) ^ 2 * (n : ℝ) ^ 2 * Real.logb 2 (Fintype.card F)) ≤
      c0 * ((δ - 1 / 2) ^ 2 * (n : ℝ) ^ 2 * Real.logb 2 (Fintype.card F)) := by
    have hfac : 0 ≤ (n : ℝ) ^ 2 * Real.logb 2 (Fintype.card F) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hsq hfac
    nlinarith
  exact hstep.trans hmain

end RankStreaming

end Papers.arxiv_2410_20094
