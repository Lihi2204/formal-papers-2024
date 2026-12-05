module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safwan Labbi, Daniil Tiapkin, Lorenzo
   Mancini, Paul Mangold, Eric Moulines, "Federated UCBVI: Communication-Efficient Federated
   Regret Minimization with Heterogeneous Agents", arXiv:2410.22908,
   https://arxiv.org/abs/2410.22908. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22908.EmpiricalBernstein
public import Papers.arxiv_2410_22908.KLDeviation
public import Papers.arxiv_2410_22908.TapeModel

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fed-UCBVI Algorithm, Exploration Bonus, and Online Execution

This module formalizes the `Fed-UCBVI` algorithm (Algorithms 1–3 of `arXiv:2410.22908`, Section 4
and Appendix B): the logarithmic confidence radii, synchronization threshold `ν(δ, T)`, repaired
Bernstein exploration bonus, empirical transition kernel estimators, backward-induction policy
update, and step-by-step online execution on the pre-sampled random tape `FedTape`.

## Main definitions

* `betaKL`, `betaCommon`, `betaCount`, `betaStar`, `betaVar`, `betaAzuma`, `betaMax`:
  logarithmic confidence radii (Lemma C.1 and Eq. (33)).
* `syncThreshold`: synchronization switching threshold `ν(δ, T)` (Eq. (34)).
* `fedBonus`: Bernstein exploration bonus `b_{(r), h}(s, a)` (Eq. (30), with repaired `17 H β^c`).
* `empPMFOfCounts`: empirical transition distribution from visit counts (Eq. (9)).
* `fedPolicyUpdate`, `fedQUpdate`, `fedVUpdate`: server-client backward value iteration
  (Algorithms 2–3).
* `ExecState`, `execStep`, `execAt`, `execHistory`, `stepFiltration`, `agentFiltration`,
  `episodeFiltration`, `trajState`, `epPolicy`, `epQ`, `epV`, `didSync`, `commCount`.

## Main results

* Positivity, monotonicity, and `betaMax` upper bounds for all confidence radii.
* `empPMFOfCounts_expect_eq_empMean`, `empPMFOfCounts_var_eq_empVar`,
  `pmfTVDist_empPMFOfCounts_le_coin_avg`: empirical-PMF alignment and TV-by-coin bound.
* `fedVUpdate_bounds`, `fedQUpdate_eq_fedVUpdate_policy`, `fedQUpdate_eq_horizon_of_le_one`:
  value-table range and greedy-policy properties of the server update.
* `slotsBefore_eq_of_stepIdx`, `slotsBefore_mul_eq`: step-index arithmetic for online execution.
-/

public section

namespace Papers.arxiv_2410_22908

universe u v

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

/-! ### Confidence Radii, Synchronization Threshold, and Exploration Bonus -/

section RadiiAndBonus

/-- Logarithmic confidence radius `β^{KL}(δ, n)` for categorical KL deviation (Lemma C.1). -/
@[expose] noncomputable def betaKL (nS nA H : ℕ) (δ : ℝ) (n : ℕ) : ℝ :=
  Real.log (6 * (nS : ℝ) * (nA : ℝ) * (H : ℝ) / δ) +
    Real.log (Real.exp 1 * (1 + (n : ℝ)))

/-- Logarithmic confidence radius `β^c(δ, n)` for empirical kernel heterogeneity (Lemma C.1). -/
@[expose] noncomputable def betaCommon (nS nA H : ℕ) (δ : ℝ) (n : ℕ) : ℝ :=
  Real.log (6 * (nS : ℝ) * (nA : ℝ) * (H : ℝ) / δ) +
    Real.log (6 * Real.exp 1 * (2 * (n : ℝ) + 1))

/-- Logarithmic confidence radius `β^{count}(δ, n)` for counter estimation (Lemma C.1, repaired
to include the `M * T` union-bound factor over agents and starting episodes). -/
@[expose] noncomputable def betaCount (nS nA H M T : ℕ) (δ : ℝ) (n : ℕ) : ℝ :=
  Real.log (6 * (nS : ℝ) * (nA : ℝ) * (H : ℝ) * (M : ℝ) * (T : ℝ) / δ) +
    Real.log (6 * Real.exp 1 * (2 * (n : ℝ) + 1))

/-- Logarithmic confidence radius `β^⋆(δ)` for Empirical Bernstein on `V^{c,⋆}` (Lemma C.1,
repaired to include the `M * T` union-bound factor over sample sizes `N ∈ {2, ..., M T}` and
the two-sided factor `3`). -/
@[expose] noncomputable def betaStar (nS nA H M T : ℕ) (δ : ℝ) : ℝ :=
  Real.log (18 * (nS : ℝ) * (nA : ℝ) * (H : ℝ) * (M : ℝ) * (T : ℝ) / δ)

/-- Logarithmic confidence radius `β^{Var}(δ, t)` for cumulative variance concentration
(Lemma C.1). -/
@[expose] noncomputable def betaVar (M : ℕ) (δ : ℝ) (t : ℕ) : ℝ :=
  Real.log (24 * Real.exp 1 * (2 * (M : ℝ) * (t : ℝ) + 1) / δ)

/-- Logarithmic confidence radius `β(δ)` for Azuma–Hoeffding martingale sums (Lemma C.1). -/
@[expose] noncomputable def betaAzuma (H : ℕ) (δ : ℝ) : ℝ :=
  Real.log (48 * (H : ℝ) / δ)

/-- Worst-case logarithmic confidence factor `β^{max}(δ)` (Eq. (33), with nonnegative
`log(e M T)` pigeonhole factor). -/
@[expose] noncomputable def betaMax (nS nA H M T : ℕ) (δ : ℝ) : ℝ :=
  max (max (max (betaKL nS nA H δ (M * T)) (betaCommon nS nA H δ (M * T)))
      (max (betaStar nS nA H M T δ) (betaAzuma H δ)))
    (max (betaVar M δ T) (Real.log (Real.exp 1 * (M : ℝ) * (T : ℝ))))

/-- Synchronization switching threshold `ν(δ, T) = 14 ε_p T H M + 182 M β^{count}(δ, T)`
(Eq. (34)). -/
@[expose] noncomputable def syncThreshold (nS nA H M T : ℕ) (epsP δ : ℝ) : ℝ :=
  14 * epsP * (T : ℝ) * (H : ℝ) * (M : ℝ) + 182 * (M : ℝ) * betaCount nS nA H M T δ T

/-- Repaired Bernstein exploration bonus `b_{(r), h}(s, a)` (Eq. (30)): restores the missing
horizon factor `H` and variance-transfer term `6 H β^c` on `β^c` (`17 H β^c` total). -/
@[expose] noncomputable def fedBonus (nS nA H M T : ℕ) (δ : ℝ) (N : ℕ) (varVal : ℝ) : ℝ :=
  if 2 ≤ N then
    (28 * betaStar nS nA H M T δ * (H : ℝ) +
      17 * (H : ℝ) * betaCommon nS nA H δ N) / (N : ℝ) +
      Real.sqrt (8 * betaStar nS nA H M T δ * varVal / (N : ℝ))
  else
    (H : ℝ)

theorem betaKL_eq (nS nA H : ℕ) (δ : ℝ) (n : ℕ) :
    betaKL nS nA H δ n = Real.log (6 * (nS : ℝ) * (nA : ℝ) * (H : ℝ) / δ) +
      Real.log (Real.exp 1 * (1 + (n : ℝ))) := rfl

theorem betaCommon_eq (nS nA H : ℕ) (δ : ℝ) (n : ℕ) :
    betaCommon nS nA H δ n = Real.log (6 * (nS : ℝ) * (nA : ℝ) * (H : ℝ) / δ) +
      Real.log (6 * Real.exp 1 * (2 * (n : ℝ) + 1)) := rfl

theorem betaCount_eq (nS nA H M T : ℕ) (δ : ℝ) (n : ℕ) :
    betaCount nS nA H M T δ n =
      Real.log (6 * (nS : ℝ) * (nA : ℝ) * (H : ℝ) * (M : ℝ) * (T : ℝ) / δ) +
        Real.log (6 * Real.exp 1 * (2 * (n : ℝ) + 1)) := rfl

theorem betaStar_eq (nS nA H M T : ℕ) (δ : ℝ) :
    betaStar nS nA H M T δ =
      Real.log (18 * (nS : ℝ) * (nA : ℝ) * (H : ℝ) * (M : ℝ) * (T : ℝ) / δ) := rfl

theorem betaVar_eq (M : ℕ) (δ : ℝ) (t : ℕ) :
    betaVar M δ t = Real.log (24 * Real.exp 1 * (2 * (M : ℝ) * (t : ℝ) + 1) / δ) := rfl

theorem betaAzuma_eq (H : ℕ) (δ : ℝ) : betaAzuma H δ = Real.log (48 * (H : ℝ) / δ) := rfl

theorem syncThreshold_eq (nS nA H M T : ℕ) (epsP δ : ℝ) :
    syncThreshold nS nA H M T epsP δ =
      14 * epsP * (T : ℝ) * (H : ℝ) * (M : ℝ) +
        182 * (M : ℝ) * betaCount nS nA H M T δ T := rfl

theorem fedBonus_eq_of_two_le (nS nA H M T : ℕ) (δ : ℝ) {N : ℕ} (hN : 2 ≤ N) (varVal : ℝ) :
    fedBonus nS nA H M T δ N varVal =
      (28 * betaStar nS nA H M T δ * (H : ℝ) +
        17 * (H : ℝ) * betaCommon nS nA H δ N) / (N : ℝ) +
        Real.sqrt (8 * betaStar nS nA H M T δ * varVal / (N : ℝ)) := by
  unfold fedBonus; simp only [hN, ↓reduceIte]

theorem fedBonus_eq_of_lt_two (nS nA H M T : ℕ) (δ : ℝ) {N : ℕ} (hN : N < 2) (varVal : ℝ) :
    fedBonus nS nA H M T δ N varVal = (H : ℝ) := by
  unfold fedBonus; simp only [show ¬ 2 ≤ N by omega, ↓reduceIte]

theorem one_le_betaKL {nS nA H : ℕ} (hS : 0 < nS) (hA : 0 < nA) (hH : 0 < H)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (n : ℕ) :
    1 ≤ betaKL nS nA H δ n := by
  have hS1 : (1 : ℝ) ≤ (nS : ℝ) := by exact_mod_cast hS
  have hA1 : (1 : ℝ) ≤ (nA : ℝ) := by exact_mod_cast hA
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have h1 : 0 ≤ Real.log (6 * (nS : ℝ) * (nA : ℝ) * (H : ℝ) / δ) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hδ0]
    have hSA : (1 : ℝ) ≤ (nS : ℝ) * (nA : ℝ) := by nlinarith
    have : (1 : ℝ) ≤ (nS : ℝ) * (nA : ℝ) * (H : ℝ) := by nlinarith
    linarith
  have h2 : 1 ≤ Real.log (Real.exp 1 * (1 + (n : ℝ))) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * (1 + (n : ℝ))) := by
        refine Real.log_le_log (Real.exp_pos 1) ?_
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith [Real.exp_pos 1]
  unfold betaKL; linarith

theorem one_le_betaCommon {nS nA H : ℕ} (hS : 0 < nS) (hA : 0 < nA) (hH : 0 < H)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (n : ℕ) :
    1 ≤ betaCommon nS nA H δ n := by
  have hS1 : (1 : ℝ) ≤ (nS : ℝ) := by exact_mod_cast hS
  have hA1 : (1 : ℝ) ≤ (nA : ℝ) := by exact_mod_cast hA
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have h1 : 0 ≤ Real.log (6 * (nS : ℝ) * (nA : ℝ) * (H : ℝ) / δ) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hδ0]
    have hSA : (1 : ℝ) ≤ (nS : ℝ) * (nA : ℝ) := by nlinarith
    have : (1 : ℝ) ≤ (nS : ℝ) * (nA : ℝ) * (H : ℝ) := by nlinarith
    linarith
  have h2 : 1 ≤ Real.log (6 * Real.exp 1 * (2 * (n : ℝ) + 1)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (6 * Real.exp 1 * (2 * (n : ℝ) + 1)) := by
        refine Real.log_le_log (Real.exp_pos 1) ?_
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith [Real.exp_pos 1]
  unfold betaCommon; linarith

theorem one_le_betaCount {nS nA H M T : ℕ} (hS : 0 < nS) (hA : 0 < nA) (hH : 0 < H)
    (hM : 0 < M) (hT : 0 < T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (n : ℕ) :
    1 ≤ betaCount nS nA H M T δ n := by
  have hS1 : (1 : ℝ) ≤ (nS : ℝ) := by exact_mod_cast hS
  have hA1 : (1 : ℝ) ≤ (nA : ℝ) := by exact_mod_cast hA
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have h1 : 0 ≤ Real.log (6 * (nS : ℝ) * (nA : ℝ) * (H : ℝ) * (M : ℝ) * (T : ℝ) / δ) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hδ0]
    have hprod : (1 : ℝ) ≤ (nS : ℝ) * (nA : ℝ) * (H : ℝ) * (M : ℝ) * (T : ℝ) := by
      have p1 : (1 : ℝ) ≤ (nS : ℝ) * (nA : ℝ) := by nlinarith
      have p2 : (1 : ℝ) ≤ (nS : ℝ) * (nA : ℝ) * (H : ℝ) := by nlinarith
      have p3 : (1 : ℝ) ≤ (nS : ℝ) * (nA : ℝ) * (H : ℝ) * (M : ℝ) := by nlinarith
      nlinarith
    linarith
  have h2 : 1 ≤ Real.log (6 * Real.exp 1 * (2 * (n : ℝ) + 1)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (6 * Real.exp 1 * (2 * (n : ℝ) + 1)) := by
        refine Real.log_le_log (Real.exp_pos 1) ?_
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith [Real.exp_pos 1]
  unfold betaCount; linarith

theorem one_le_betaStar {nS nA H M T : ℕ} (hS : 0 < nS) (hA : 0 < nA) (hH : 0 < H)
    (hM : 0 < M) (hT : 0 < T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 ≤ betaStar nS nA H M T δ := by
  have hS1 : (1 : ℝ) ≤ (nS : ℝ) := by exact_mod_cast hS
  have hA1 : (1 : ℝ) ≤ (nA : ℝ) := by exact_mod_cast hA
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  unfold betaStar
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (18 * (nS : ℝ) * (nA : ℝ) * (H : ℝ) * (M : ℝ) * (T : ℝ) / δ) := by
      refine Real.log_le_log (Real.exp_pos 1) ?_
      rw [le_div_iff₀ hδ0]
      have hprod : (1 : ℝ) ≤ (nS : ℝ) * (nA : ℝ) * (H : ℝ) * (M : ℝ) * (T : ℝ) := by
        have p1 : (1 : ℝ) ≤ (nS : ℝ) * (nA : ℝ) := by nlinarith
        have p2 : (1 : ℝ) ≤ (nS : ℝ) * (nA : ℝ) * (H : ℝ) := by nlinarith
        have p3 : (1 : ℝ) ≤ (nS : ℝ) * (nA : ℝ) * (H : ℝ) * (M : ℝ) := by nlinarith
        nlinarith
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith

theorem one_le_betaVar {M : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (t : ℕ) :
    1 ≤ betaVar M δ t := by
  unfold betaVar
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (24 * Real.exp 1 * (2 * (M : ℝ) * (t : ℝ) + 1) / δ) := by
      refine Real.log_le_log (Real.exp_pos 1) ?_
      rw [le_div_iff₀ hδ0]
      have hmt : (0 : ℝ) ≤ (M : ℝ) * (t : ℝ) := by positivity
      nlinarith [Real.exp_pos 1]

theorem one_le_betaAzuma {H : ℕ} (hH : 0 < H) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 ≤ betaAzuma H δ := by
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  unfold betaAzuma
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (48 * (H : ℝ) / δ) := by
      refine Real.log_le_log (Real.exp_pos 1) ?_
      rw [le_div_iff₀ hδ0]
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith

theorem betaKL_mono (nS nA H : ℕ) (δ : ℝ) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    betaKL nS nA H δ n₁ ≤ betaKL nS nA H δ n₂ := by
  unfold betaKL
  have hle' : (n₁ : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hle
  have hpos : 0 < Real.exp 1 * (1 + (n₁ : ℝ)) := by positivity
  linarith [Real.log_le_log hpos (show Real.exp 1 * (1 + (n₁ : ℝ)) ≤
    Real.exp 1 * (1 + (n₂ : ℝ)) by nlinarith [Real.exp_pos 1])]

theorem betaCommon_mono (nS nA H : ℕ) (δ : ℝ) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    betaCommon nS nA H δ n₁ ≤ betaCommon nS nA H δ n₂ := by
  unfold betaCommon
  have hle' : (n₁ : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hle
  have hpos : 0 < 6 * Real.exp 1 * (2 * (n₁ : ℝ) + 1) := by positivity
  linarith [Real.log_le_log hpos (show 6 * Real.exp 1 * (2 * (n₁ : ℝ) + 1) ≤
    6 * Real.exp 1 * (2 * (n₂ : ℝ) + 1) by nlinarith [Real.exp_pos 1])]

theorem betaCount_mono (nS nA H M T : ℕ) (δ : ℝ) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    betaCount nS nA H M T δ n₁ ≤ betaCount nS nA H M T δ n₂ := by
  unfold betaCount
  have hle' : (n₁ : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hle
  have hpos : 0 < 6 * Real.exp 1 * (2 * (n₁ : ℝ) + 1) := by positivity
  linarith [Real.log_le_log hpos (show 6 * Real.exp 1 * (2 * (n₁ : ℝ) + 1) ≤
    6 * Real.exp 1 * (2 * (n₂ : ℝ) + 1) by nlinarith [Real.exp_pos 1])]

theorem one_le_betaMax {nS nA H M T : ℕ} (hM : 0 < M) (hT : 0 < T) (δ : ℝ) :
    1 ≤ betaMax nS nA H M T δ := by
  unfold betaMax
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_max_right _ _)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 * (M : ℝ) * (T : ℝ)) := by
      refine Real.log_le_log (Real.exp_pos 1) ?_
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have hMT : (1 : ℝ) ≤ (M : ℝ) * (T : ℝ) := by nlinarith
      nlinarith [Real.exp_pos 1]

theorem betaKL_le_betaMax (nS nA H M T : ℕ) (δ : ℝ) {n : ℕ} (hn : n ≤ M * T) :
    betaKL nS nA H δ n ≤ betaMax nS nA H M T δ :=
  (betaKL_mono nS nA H δ hn).trans
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))

theorem betaCommon_le_betaMax (nS nA H M T : ℕ) (δ : ℝ) {n : ℕ} (hn : n ≤ M * T) :
    betaCommon nS nA H δ n ≤ betaMax nS nA H M T δ :=
  (betaCommon_mono nS nA H δ hn).trans
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))

theorem betaStar_le_betaMax (nS nA H M T : ℕ) (δ : ℝ) :
    betaStar nS nA H M T δ ≤ betaMax nS nA H M T δ :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))

theorem betaAzuma_le_betaMax (nS nA H M T : ℕ) (δ : ℝ) :
    betaAzuma H δ ≤ betaMax nS nA H M T δ :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))

theorem betaVar_le_betaMax (nS nA H M T : ℕ) (δ : ℝ) :
    betaVar M δ T ≤ betaMax nS nA H M T δ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem log_exp_mul_le_betaMax (nS nA H M T : ℕ) (δ : ℝ) :
    Real.log (Real.exp 1 * (M : ℝ) * (T : ℝ)) ≤ betaMax nS nA H M T δ :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem syncThreshold_pos {nS nA H M T : ℕ} (hS : 0 < nS) (hA : 0 < nA) (hH : 0 < H)
    (hM : 0 < M) (hT : 0 < T) {epsP δ : ℝ} (heps : 0 ≤ epsP) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < syncThreshold nS nA H M T epsP δ := by
  have hbc := one_le_betaCount hS hA hH hM hT hδ0 hδ1 T
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hterm1 : 0 ≤ 14 * epsP * (T : ℝ) * (H : ℝ) * (M : ℝ) := by positivity
  unfold syncThreshold
  nlinarith

theorem fedBonus_nonneg {nS nA H M T : ℕ} (hS : 0 < nS) (hA : 0 < nA) (hH : 0 < H)
    (hM : 0 < M) (hT : 0 < T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (N : ℕ) (v : ℝ) :
    0 ≤ fedBonus nS nA H M T δ N v := by
  unfold fedBonus
  split_ifs
  · have h1 := one_le_betaStar hS hA hH hM hT hδ0 hδ1
    have h2 := one_le_betaCommon hS hA hH hδ0 hδ1 N
    positivity
  · exact Nat.cast_nonneg H

end RadiiAndBonus

/-! ### Empirical Transition Distribution from Counts -/

section EmpiricalKernel

/-- Empirical probability distribution determined by transition counts `c : S → ℕ`, defaulting to
the uniform distribution `1 / |S|` when the total count is zero (Eq. (9)). -/
noncomputable def empPMFOfCounts {S : Type*} [Fintype S] [Nonempty S] (c : S → ℕ) : PMF S :=
  if hN : ∑ x, c x = 0 then
    ⟨fun _ ↦ ((Fintype.card S : ℕ) : ℝ≥0∞)⁻¹, by
      have hpos : (Fintype.card S : ℕ) ≠ 0 := Fintype.card_ne_zero
      have hne0 : ((Fintype.card S : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hpos
      have hneT : ((Fintype.card S : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hs : ∑ _x : S, ((Fintype.card S : ℕ) : ℝ≥0∞)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel hne0 hneT]
      simpa [hs] using hasSum_fintype (fun _ : S ↦ ((Fintype.card S : ℕ) : ℝ≥0∞)⁻¹)⟩
  else
    ⟨fun s' ↦ (c s' : ℝ≥0∞) / ((∑ x, c x : ℕ) : ℝ≥0∞), by
      have hne0 : ((∑ x, c x : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have hneT : ((∑ x, c x : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hs : ∑ s' : S, (c s' : ℝ≥0∞) / ((∑ x, c x : ℕ) : ℝ≥0∞) = 1 := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← Nat.cast_sum, ENNReal.mul_inv_cancel hne0 hneT]
      have hhas := hasSum_fintype (fun s' : S ↦ (c s' : ℝ≥0∞) / ((∑ x, c x : ℕ) : ℝ≥0∞))
      rwa [hs] at hhas⟩

theorem empPMFOfCounts_toReal_of_pos {S : Type*} [Fintype S] [Nonempty S] {c : S → ℕ}
    (hpos : 0 < ∑ x, c x) (s' : S) :
    (empPMFOfCounts c s').toReal = (c s' : ℝ) / ((∑ x, c x : ℕ) : ℝ) := by
  have hne : ∑ x, c x ≠ 0 := Nat.ne_of_gt hpos
  unfold empPMFOfCounts
  simp only [hne, ↓reduceDIte]
  change ((c s' : ℝ≥0∞) / ((∑ x, c x : ℕ) : ℝ≥0∞)).toReal = _
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

theorem empPMFOfCounts_expect_of_pos {S : Type*} [Fintype S] [Nonempty S] {c : S → ℕ}
    (hpos : 0 < ∑ x, c x) (f : S → ℝ) :
    pmfExpect (empPMFOfCounts c) f =
      (∑ s', (c s' : ℝ) * f s') / ((∑ x, c x : ℕ) : ℝ) := by
  simp only [pmfExpect_eq_sum, empPMFOfCounts_toReal_of_pos hpos, div_mul_eq_mul_div,
    ← Finset.sum_div]

/-- When `c` counts occurrences of a length-`N` sample `X : Fin N → S`, expectation under
`empPMFOfCounts c` equals the sample mean `empMean (f ∘ X)`. -/
theorem empPMFOfCounts_expect_eq_empMean {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    {N : ℕ} (hN : 0 < N) (X : Fin N → S) {c : S → ℕ}
    (hc : ∀ s', c s' = (Finset.univ.filter fun j : Fin N ↦ X j = s').card) (f : S → ℝ) :
    pmfExpect (empPMFOfCounts c) f = empMean (fun j : Fin N ↦ f (X j)) := by
  have hsum : ∑ x, c x = N := by
    simp_rw [hc]
    have h := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin N)))
      (t := (Finset.univ : Finset S)) (g := X)
    simpa using h
  have hpos : 0 < ∑ x, c x := hsum ▸ hN
  rw [empPMFOfCounts_expect_of_pos hpos, hsum, empMean_eq_div_sum]
  congr 1
  have hfib := Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin N))) (g := X)
    (f := fun j ↦ f (X j))
  rw [← hfib]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [hc s', Finset.sum_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]),
    Finset.sum_const, nsmul_eq_mul]

/-- When `c` counts occurrences of a length-`N` sample `X : Fin N → S`, variance under
`empPMFOfCounts c` equals the sample variance `empVar (f ∘ X)`. -/
theorem empPMFOfCounts_var_eq_empVar {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    {N : ℕ} (hN : 0 < N) (X : Fin N → S) {c : S → ℕ}
    (hc : ∀ s', c s' = (Finset.univ.filter fun j : Fin N ↦ X j = s').card) (f : S → ℝ) :
    pmfVar (empPMFOfCounts c) f = empVar (fun j : Fin N ↦ f (X j)) := by
  rw [pmfVar_eq_expect_sq_sub_mean, empVar_eq_div_sum,
    empPMFOfCounts_expect_eq_empMean hN X hc f,
    empPMFOfCounts_expect_eq_empMean hN X hc (fun x ↦ (f x - empMean (fun j ↦ f (X j))) ^ 2),
    empMean_eq_div_sum]

/-- Deterministic TV-distance bound between two empirical distributions of length-`N` samples
`X₁, X₂` that agree whenever `coin j = false`: `TV(P̂₁, P̂₂) ≤ (1 / N) ∑_j 1_{coin j}`. -/
theorem pmfTVDist_empPMFOfCounts_le_coin_avg {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    {N : ℕ} (hN : 0 < N) (X₁ X₂ : Fin N → S) (coin : Fin N → Bool)
    (hagree : ∀ j : Fin N, coin j = false → X₁ j = X₂ j)
    {c₁ c₂ : S → ℕ}
    (hc₁ : ∀ s', c₁ s' = (Finset.univ.filter fun j : Fin N ↦ X₁ j = s').card)
    (hc₂ : ∀ s', c₂ s' = (Finset.univ.filter fun j : Fin N ↦ X₂ j = s').card) :
    pmfTVDist (empPMFOfCounts c₁) (empPMFOfCounts c₂) ≤
      (∑ j : Fin N, if coin j then (1 : ℝ) else 0) / (N : ℝ) := by
  have hsum1 : ∑ x, c₁ x = N := by
    simp_rw [hc₁]
    simpa using Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset S)) (g := X₁)
  have hsum2 : ∑ x, c₂ x = N := by
    simp_rw [hc₂]
    simpa using Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset S)) (g := X₂)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hl1 : pmfL1Dist (empPMFOfCounts c₁) (empPMFOfCounts c₂) ≤
      2 * (∑ j : Fin N, if coin j then (1 : ℝ) else 0) / (N : ℝ) := by
    have hrew : pmfL1Dist (empPMFOfCounts c₁) (empPMFOfCounts c₂) =
        (∑ s' : S, |(c₁ s' : ℝ) - (c₂ s' : ℝ)|) / (N : ℝ) := by
      rw [pmfL1Dist_eq_sum]
      simp_rw [empPMFOfCounts_toReal_of_pos (hsum1 ▸ hN),
        empPMFOfCounts_toReal_of_pos (hsum2 ▸ hN), hsum1, hsum2, ← sub_div, abs_div,
        abs_of_pos hNpos, ← Finset.sum_div]
    rw [hrew]
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    have hdiff : ∀ s' : S,
        (c₁ s' : ℝ) - (c₂ s' : ℝ) =
          ∑ j : Fin N, ((if X₁ j = s' then (1 : ℝ) else 0) -
            (if X₂ j = s' then (1 : ℝ) else 0)) := by
      intro s'
      rw [hc₁ s', hc₂ s', Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
    calc
      ∑ s' : S, |(c₁ s' : ℝ) - (c₂ s' : ℝ)|
          ≤ ∑ s' : S, ∑ j : Fin N, |(if X₁ j = s' then (1 : ℝ) else 0) -
              (if X₂ j = s' then (1 : ℝ) else 0)| := by
        refine Finset.sum_le_sum fun s' _ ↦ ?_
        rw [hdiff s']
        exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin N, ∑ s' : S, |(if X₁ j = s' then (1 : ℝ) else 0) -
            (if X₂ j = s' then (1 : ℝ) else 0)| := Finset.sum_comm
      _ ≤ ∑ j : Fin N, (if coin j then (2 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        cases hcj : coin j
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hagree j hcj]
          simp
        · simp only [↓reduceIte]
          calc
            ∑ s' : S, |(if X₁ j = s' then (1 : ℝ) else 0) -
                (if X₂ j = s' then (1 : ℝ) else 0)|
                ≤ ∑ s' : S, ((if X₁ j = s' then (1 : ℝ) else 0) +
                    (if X₂ j = s' then (1 : ℝ) else 0)) :=
              Finset.sum_le_sum fun s' _ ↦ by split_ifs <;> norm_num
            _ = 2 := by
              rw [Finset.sum_add_distrib]
              simp; norm_num
      _ = 2 * ∑ j : Fin N, if coin j then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [pmfTVDist_eq_half_l1]
  have hdiv2 : (2 * ∑ j : Fin N, if coin j then (1 : ℝ) else 0) / (N : ℝ) / 2 =
      (∑ j : Fin N, if coin j then (1 : ℝ) else 0) / (N : ℝ) := by ring
  linarith

end EmpiricalKernel

/-! ### Backward Value-Iteration Policy Update (Algorithms 2–3) -/

section PolicyUpdate

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] {H M : ℕ}

/-- One step of the central server's optimistic Q-value update (Eqs. (10)–(12), Algorithm 2). -/
noncomputable def fedQStep (E : FederatedMDP S A H M) (T : ℕ) (δ : ℝ)
    (localCnt : Fin M → Fin H → S → A → ℕ)
    (globalTransCnt : Fin H → S → A → S → ℕ)
    (h : Fin H) (vNext : S → ℝ) (s : S) (a : A) : ℝ :=
  let N : ℕ := ∑ i : Fin M, localCnt i h s a
  if N = 0 then
    (H : ℝ)
  else
    let empKer : PMF S := empPMFOfCounts (globalTransCnt h s a)
    let rHat : ℝ := (∑ i : Fin M, (localCnt i h s a : ℝ) * E.agentReward i h s a) / (N : ℝ)
    let bVal : ℝ := fedBonus (Fintype.card S) (Fintype.card A) H M T δ N (pmfVar empKer vNext)
    min (rHat + pmfExpect empKer vNext + bVal) (H : ℝ)

/-- Backward recursion computing `V̂_h(s)` at remaining horizon `d ≤ H` (Algorithm 2). -/
noncomputable def fedVUpdateAux (E : FederatedMDP S A H M) (T : ℕ) (δ : ℝ)
    (localCnt : Fin M → Fin H → S → A → ℕ)
    (globalTransCnt : Fin H → S → A → S → ℕ) :
    (d : ℕ) → d ≤ H → S → ℝ
  | 0, _, _ => 0
  | d + 1, hd, s =>
    let step : Fin H := ⟨H - (d + 1), by omega⟩
    let vNext : S → ℝ := fedVUpdateAux E T δ localCnt globalTransCnt d (by omega)
    Finset.univ.sup' Finset.univ_nonempty fun a ↦
      fedQStep E T δ localCnt globalTransCnt step vNext s a

/-- Updated global value estimate `V̂_h(s)` for `h : Fin (H + 1)`. -/
noncomputable def fedVUpdate (E : FederatedMDP S A H M) (T : ℕ) (δ : ℝ)
    (localCnt : Fin M → Fin H → S → A → ℕ)
    (globalTransCnt : Fin H → S → A → S → ℕ)
    (h : Fin (H + 1)) (s : S) : ℝ :=
  fedVUpdateAux E T δ localCnt globalTransCnt (H - h.1) (Nat.sub_le H h.1) s

/-- Updated global Q-value estimate `Q̂_h(s, a)` for `h : Fin H`. -/
noncomputable def fedQUpdate (E : FederatedMDP S A H M) (T : ℕ) (δ : ℝ)
    (localCnt : Fin M → Fin H → S → A → ℕ)
    (globalTransCnt : Fin H → S → A → S → ℕ)
    (h : Fin H) (s : S) (a : A) : ℝ :=
  fedQStep E T δ localCnt globalTransCnt h
    (fedVUpdate E T δ localCnt globalTransCnt h.succ) s a

/-- Updated greedy policy `π_h(s) ∈ argmax_a Q̂_h(s, a)` (Eq. (14)). -/
noncomputable def fedPolicyUpdate (E : FederatedMDP S A H M) (T : ℕ) (δ : ℝ)
    (localCnt : Fin M → Fin H → S → A → ℕ)
    (globalTransCnt : Fin H → S → A → S → ℕ) : Policy S A H :=
  fun h s ↦
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a ↦ fedQUpdate E T δ localCnt globalTransCnt h s a)).choose

@[simp]
theorem fedVUpdate_last (E : FederatedMDP S A H M) (T : ℕ) (δ : ℝ)
    (localCnt : Fin M → Fin H → S → A → ℕ)
    (globalTransCnt : Fin H → S → A → S → ℕ) (s : S) :
    fedVUpdate E T δ localCnt globalTransCnt (Fin.last H) s = 0 := by
  simp [fedVUpdate, fedVUpdateAux]

private theorem fedVUpdateAux_congr (E : FederatedMDP S A H M) (T : ℕ) (δ : ℝ)
    (localCnt : Fin M → Fin H → S → A → ℕ)
    (globalTransCnt : Fin H → S → A → S → ℕ)
    {d₁ d₂ : ℕ} (h1 : d₁ ≤ H) (h2 : d₂ ≤ H) (heq : d₁ = d₂) (s : S) :
    fedVUpdateAux E T δ localCnt globalTransCnt d₁ h1 s =
      fedVUpdateAux E T δ localCnt globalTransCnt d₂ h2 s := by
  subst heq; rfl

theorem fedVUpdate_castSucc (E : FederatedMDP S A H M) (T : ℕ) (δ : ℝ)
    (localCnt : Fin M → Fin H → S → A → ℕ)
    (globalTransCnt : Fin H → S → A → S → ℕ) (h : Fin H) (s : S) :
    fedVUpdate E T δ localCnt globalTransCnt h.castSucc s =
      Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ fedQUpdate E T δ localCnt globalTransCnt h s a) := by
  unfold fedVUpdate fedQUpdate
  have hsub : H - h.castSucc.1 = (H - (h.1 + 1)) + 1 := by
    rw [Fin.val_castSucc]; omega
  rw [fedVUpdateAux_congr E T δ localCnt globalTransCnt (Nat.sub_le H h.castSucc.1)
    (by omega) hsub s]
  unfold fedVUpdateAux
  have hfin : (⟨H - (H - (h.1 + 1) + 1), by omega⟩ : Fin H) = h := by ext; simp; omega
  simp only [hfin]
  rfl

theorem fedQUpdate_eq_fedVUpdate_policy (E : FederatedMDP S A H M) (T : ℕ) (δ : ℝ)
    (localCnt : Fin M → Fin H → S → A → ℕ)
    (globalTransCnt : Fin H → S → A → S → ℕ) (h : Fin H) (s : S) :
    fedQUpdate E T δ localCnt globalTransCnt h s
        (fedPolicyUpdate E T δ localCnt globalTransCnt h s) =
      fedVUpdate E T δ localCnt globalTransCnt h.castSucc s := by
  rw [fedVUpdate_castSucc]
  exact ((Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a ↦ fedQUpdate E T δ localCnt globalTransCnt h s a)).choose_spec.2).symm

theorem fedQUpdate_le_fedVUpdate (E : FederatedMDP S A H M) (T : ℕ) (δ : ℝ)
    (localCnt : Fin M → Fin H → S → A → ℕ)
    (globalTransCnt : Fin H → S → A → S → ℕ) (h : Fin H) (s : S) (a : A) :
    fedQUpdate E T δ localCnt globalTransCnt h s a ≤
      fedVUpdate E T δ localCnt globalTransCnt h.castSucc s := by
  rw [fedVUpdate_castSucc]
  exact Finset.le_sup' (fun a' ↦ fedQUpdate E T δ localCnt globalTransCnt h s a')
    (Finset.mem_univ a)

theorem fedVUpdate_bounds (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    {T : ℕ} (hT : 0 < T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (localCnt : Fin M → Fin H → S → A → ℕ)
    (globalTransCnt : Fin H → S → A → S → ℕ) :
    (∀ h s, 0 ≤ fedVUpdate E T δ localCnt globalTransCnt h s ∧
      fedVUpdate E T δ localCnt globalTransCnt h s ≤ (H : ℝ)) ∧
    (∀ h s a, 0 ≤ fedQUpdate E T δ localCnt globalTransCnt h s a ∧
      fedQUpdate E T δ localCnt globalTransCnt h s a ≤ (H : ℝ)) := by
  have hS : 0 < Fintype.card S := Fintype.card_pos
  have hA : 0 < Fintype.card A := Fintype.card_pos
  have hvAux : ∀ (d : ℕ) (hd : d ≤ H) (s : S),
      0 ≤ fedVUpdateAux E T δ localCnt globalTransCnt d hd s ∧
      fedVUpdateAux E T δ localCnt globalTransCnt d hd s ≤ (H : ℝ) := by
    intro d
    induction d with
    | zero => intro _ s; simp [fedVUpdateAux]
    | succ d ih =>
      intro hd s
      unfold fedVUpdateAux
      have hih := ih (by omega)
      have hq : ∀ a : A, 0 ≤ fedQStep E T δ localCnt globalTransCnt
            ⟨H - (d + 1), by omega⟩ (fedVUpdateAux E T δ localCnt globalTransCnt d (by omega))
            s a ∧
          fedQStep E T δ localCnt globalTransCnt ⟨H - (d + 1), by omega⟩
            (fedVUpdateAux E T δ localCnt globalTransCnt d (by omega)) s a ≤ (H : ℝ) := by
        intro a
        dsimp only [fedQStep]
        split_ifs
        · exact ⟨Nat.cast_nonneg H, le_rfl⟩
        · refine ⟨le_min ?_ (Nat.cast_nonneg H), min_le_right _ _⟩
          have hr0 : 0 ≤ (∑ i : Fin M, (localCnt i ⟨H - (d + 1), by omega⟩ s a : ℝ) *
              E.agentReward i ⟨H - (d + 1), by omega⟩ s a) /
              ((∑ i : Fin M, localCnt i ⟨H - (d + 1), by omega⟩ s a : ℕ) : ℝ) :=
            div_nonneg (Finset.sum_nonneg fun i _ ↦
              mul_nonneg (Nat.cast_nonneg _) (E.agentReward_nonneg i _ _ _))
              (Nat.cast_nonneg _)
          have he0 : 0 ≤ pmfExpect (empPMFOfCounts (globalTransCnt ⟨H - (d + 1), by omega⟩ s a))
              (fedVUpdateAux E T δ localCnt globalTransCnt d (by omega)) :=
            pmfExpect_nonneg _ fun x ↦ (hih x).1
          have hb0 := fedBonus_nonneg hS hA hH hM hT hδ0 hδ1
            (∑ i : Fin M, localCnt i ⟨H - (d + 1), by omega⟩ s a)
            (pmfVar (empPMFOfCounts (globalTransCnt ⟨H - (d + 1), by omega⟩ s a))
              (fedVUpdateAux E T δ localCnt globalTransCnt d (by omega)))
          linarith
      constructor
      · exact (hq (Classical.arbitrary A)).1.trans
          (Finset.le_sup' (fun a ↦ fedQStep E T δ localCnt globalTransCnt
            ⟨H - (d + 1), by omega⟩ _ s a) (Finset.mem_univ _))
      · exact Finset.sup'_le _ _ fun a _ ↦ (hq a).2
  have hv : ∀ h s, 0 ≤ fedVUpdate E T δ localCnt globalTransCnt h s ∧
      fedVUpdate E T δ localCnt globalTransCnt h s ≤ (H : ℝ) :=
    fun h s ↦ hvAux (H - h.1) (Nat.sub_le H h.1) s
  refine ⟨hv, fun h s a ↦ ?_⟩
  dsimp only [fedQUpdate, fedQStep]
  split_ifs
  · exact ⟨Nat.cast_nonneg H, le_rfl⟩
  · refine ⟨le_min ?_ (Nat.cast_nonneg H), min_le_right _ _⟩
    have hr0 : 0 ≤ (∑ i : Fin M, (localCnt i h s a : ℝ) * E.agentReward i h s a) /
        ((∑ i : Fin M, localCnt i h s a : ℕ) : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (Nat.cast_nonneg _) (E.agentReward_nonneg i _ _ _)) (Nat.cast_nonneg _)
    have he0 : 0 ≤ pmfExpect (empPMFOfCounts (globalTransCnt h s a))
        (fedVUpdate E T δ localCnt globalTransCnt h.succ) :=
      pmfExpect_nonneg _ fun x ↦ (hv h.succ x).1
    have hb0 := fedBonus_nonneg hS hA hH hM hT hδ0 hδ1 (∑ i : Fin M, localCnt i h s a)
      (pmfVar (empPMFOfCounts (globalTransCnt h s a))
        (fedVUpdate E T δ localCnt globalTransCnt h.succ))
    linarith

theorem fedQUpdate_eq_horizon_of_le_one (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    {T : ℕ} (hT : 0 < T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (localCnt : Fin M → Fin H → S → A → ℕ)
    (globalTransCnt : Fin H → S → A → S → ℕ) (h : Fin H) (s : S) (a : A)
    (hN : ∑ i : Fin M, localCnt i h s a ≤ 1) :
    fedQUpdate E T δ localCnt globalTransCnt h s a = (H : ℝ) := by
  have hv := (fedVUpdate_bounds E hH hM hT hδ0 hδ1 localCnt globalTransCnt).1
  dsimp only [fedQUpdate, fedQStep]
  split_ifs with h0
  · rfl
  · have hnot2 : ¬ 2 ≤ ∑ i : Fin M, localCnt i h s a := by omega
    simp only [fedBonus, hnot2, ↓reduceIte]
    have hr0 : 0 ≤ (∑ i : Fin M, (localCnt i h s a : ℝ) * E.agentReward i h s a) /
        ((∑ i : Fin M, localCnt i h s a : ℕ) : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (Nat.cast_nonneg _) (E.agentReward_nonneg i _ _ _)) (Nat.cast_nonneg _)
    have he0 : 0 ≤ pmfExpect (empPMFOfCounts (globalTransCnt h s a))
        (fedVUpdate E T δ localCnt globalTransCnt h.succ) :=
      pmfExpect_nonneg _ fun x ↦ (hv h.succ x).1
    exact min_eq_right (by linarith)

theorem fedQUpdate_eq_min_of_two_le (E : FederatedMDP S A H M) (T : ℕ) (δ : ℝ)
    (localCnt : Fin M → Fin H → S → A → ℕ)
    (globalTransCnt : Fin H → S → A → S → ℕ) (h : Fin H) (s : S) (a : A)
    (hN : 2 ≤ ∑ i : Fin M, localCnt i h s a) :
    let N := ∑ i : Fin M, localCnt i h s a
    let empKer := empPMFOfCounts (globalTransCnt h s a)
    let vNext := fedVUpdate E T δ localCnt globalTransCnt h.succ
    fedQUpdate E T δ localCnt globalTransCnt h s a =
      min ((∑ i : Fin M, (localCnt i h s a : ℝ) * E.agentReward i h s a) / (N : ℝ) +
          pmfExpect empKer vNext +
          fedBonus (Fintype.card S) (Fintype.card A) H M T δ N (pmfVar empKer vNext))
        (H : ℝ) := by
  have hne : ∑ i : Fin M, localCnt i h s a ≠ 0 := by omega
  dsimp only [fedQUpdate, fedQStep]
  simp only [hne, ↓reduceIte]

end PolicyUpdate

/-! ### Step-Index Arithmetic and Slot-Counting Helpers -/

/-- Linear step index `(t * M + i) * H + h`. -/
@[expose] def stepIdx (H M t i h : ℕ) : ℕ := (t * M + i) * H + h

/-- Arithmetic formula for `stepIdx`. -/
theorem stepIdx_eq (H M t i h : ℕ) : stepIdx H M t i h = (t * M + i) * H + h := rfl

section StepIdxHelpers

variable {H M T : ℕ}

theorem stepIdx_div_mul (hH : 0 < H) (hM : 0 < M) (t : ℕ) {i h : ℕ} (hi : i < M) (hh : h < H) :
    stepIdx H M t i h / (M * H) = t := by
  have hlt : i * H + h < M * H := by
    have h1 : (i + 1) * H ≤ M * H := Nat.mul_le_mul_right H hi
    linarith
  have heq : stepIdx H M t i h = (i * H + h) + (M * H) * t := by unfold stepIdx; ring
  rw [heq, Nat.add_mul_div_left _ _ (Nat.mul_pos hM hH), Nat.div_eq_of_lt hlt, zero_add]

theorem stepIdx_div_mod (hH : 0 < H) {t i h : ℕ} (hi : i < M) (hh : h < H) :
    (stepIdx H M t i h / H) % M = i := by
  have heq : stepIdx H M t i h = h + H * (t * M + i) := by unfold stepIdx; ring
  rw [heq, Nat.add_mul_div_left _ _ hH, Nat.div_eq_of_lt hh, zero_add,
    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]

theorem stepIdx_mod {t i h : ℕ} (hh : h < H) :
    stepIdx H M t i h % H = h := by
  have heq : stepIdx H M t i h = h + H * (t * M + i) := by unfold stepIdx; ring
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh]

theorem stepIdx_lt (t : Fin T) (i : Fin M) (h : Fin H) :
    stepIdx H M t.1 i.1 h.1 < T * (M * H) := by
  unfold stepIdx
  have h1 : t.1 * M + i.1 + 1 ≤ T * M := by
    have : (t.1 + 1) * M ≤ T * M := Nat.mul_le_mul_right M t.2
    linarith [i.2]
  have h2 : (t.1 * M + i.1) * H + h.1 < (t.1 * M + i.1 + 1) * H := by
    have : (t.1 * M + i.1 + 1) * H = (t.1 * M + i.1) * H + H := by ring
    linarith [h.2]
  have h3 : (t.1 * M + i.1 + 1) * H ≤ T * (M * H) := by
    calc (t.1 * M + i.1 + 1) * H ≤ (T * M) * H := Nat.mul_le_mul_right H h1
      _ = T * (M * H) := by ring
  exact lt_of_lt_of_le h2 h3

/-- Number of elementary steps `< n` assigned to agent `i'` and horizon `h'`. -/
def slotsBefore (H M : ℕ) (n : ℕ) (i' : Fin M) (h' : Fin H) : ℕ :=
  ((Finset.range n).filter fun m ↦ (m / H) % M = i'.1 ∧ m % H = h'.1).card

theorem slotsBefore_zero (H M : ℕ) (i' : Fin M) (h' : Fin H) :
    slotsBefore H M 0 i' h' = 0 := by
  simp [slotsBefore]

theorem slotsBefore_succ (H M n : ℕ) (i' : Fin M) (h' : Fin H) :
    slotsBefore H M (n + 1) i' h' =
      slotsBefore H M n i' h' + if (n / H) % M = i'.1 ∧ n % H = h'.1 then 1 else 0 := by
  unfold slotsBefore
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem slotsBefore_eq_of_stepIdx (hH : 0 < H) (hM : 0 < M) (t : ℕ) (i i' : Fin M)
    (h h' : Fin H) :
    slotsBefore H M (stepIdx H M t i.1 h.1) i' h' =
      t + if i'.1 < i.1 ∨ (i'.1 = i.1 ∧ h'.1 < h.1) then 1 else 0 := by
  set k : ℕ := t + if i'.1 < i.1 ∨ (i'.1 = i.1 ∧ h'.1 < h.1) then 1 else 0
  unfold slotsBefore
  have hbij : (Finset.range (stepIdx H M t i.1 h.1)).filter
      (fun m ↦ (m / H) % M = i'.1 ∧ m % H = h'.1) =
      (Finset.range k).image (fun u ↦ stepIdx H M u i'.1 h'.1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hm, hi', hh'⟩
      let u : ℕ := m / (M * H)
      have hdiv : m / H = u * M + i'.1 := by
        have h1 : m / H / M = u := by rw [Nat.div_div_eq_div_mul, mul_comm H M]
        have h2 := Nat.div_add_mod (m / H) M
        rw [h1, hi', mul_comm M u] at h2
        exact h2.symm
      have hm_eq : m = stepIdx H M u i'.1 h'.1 := by
        have h2 := Nat.div_add_mod m H
        rw [hdiv, hh', mul_comm H] at h2
        exact h2.symm
      refine ⟨u, ?_, hm_eq.symm⟩
      rw [hm_eq] at hm
      unfold stepIdx at hm
      dsimp [k]
      split_ifs with hlt
      · by_contra hge
        push Not at hge
        have h1 : (t + 1) * M ≤ u * M := Nat.mul_le_mul_right M hge
        have h2 : (t * M + i.1 + 1) * H ≤ (u * M + i'.1) * H :=
          Nat.mul_le_mul_right H (by linarith [i.2])
        have h3 : (t * M + i.1) * H + h.1 < (t * M + i.1 + 1) * H := by
          have : (t * M + i.1 + 1) * H = (t * M + i.1) * H + H := by ring
          linarith [h.2]
        omega
      · by_contra hge
        push Not at hge
        rcases lt_or_eq_of_le hge with hgt | hequ
        · have h1 : (t + 1) * M ≤ u * M := Nat.mul_le_mul_right M hgt
          have h2 : (t * M + i.1 + 1) * H ≤ (u * M + i'.1) * H :=
            Nat.mul_le_mul_right H (by linarith [i.2])
          have h3 : (t * M + i.1) * H + h.1 < (t * M + i.1 + 1) * H := by
            have : (t * M + i.1 + 1) * H = (t * M + i.1) * H + H := by ring
            linarith [h.2]
          omega
        · rw [← hequ] at hm
          simp only [add_zero] at hm
          rcases lt_or_eq_of_le (show i.1 ≤ i'.1 by omega) with hi_lt | hi_eq
          · have h2 : (t * M + i.1 + 1) * H ≤ (t * M + i'.1) * H :=
              Nat.mul_le_mul_right H (by omega)
            have h3 : (t * M + i.1) * H + h.1 < (t * M + i.1 + 1) * H := by
              have : (t * M + i.1 + 1) * H = (t * M + i.1) * H + H := by ring
              linarith [h.2]
            omega
          · have hh_ge : h.1 ≤ h'.1 := by omega
            rw [← hi_eq] at hm; omega
    · rintro ⟨u, hu, rfl⟩
      refine ⟨?_, stepIdx_div_mod hH i'.2 h'.2, stepIdx_mod h'.2⟩
      unfold stepIdx
      dsimp [k] at hu
      split_ifs at hu with hlt
      · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hlt_u | hequ
        · have h1 : (u + 1) * M ≤ t * M := Nat.mul_le_mul_right M hlt_u
          have h2 : (u * M + i'.1 + 1) * H ≤ (t * M + i.1) * H :=
            Nat.mul_le_mul_right H (by linarith [i'.2])
          have h3 : (u * M + i'.1) * H + h'.1 < (u * M + i'.1 + 1) * H := by
            have : (u * M + i'.1 + 1) * H = (u * M + i'.1) * H + H := by ring
            linarith [h'.2]
          omega
        · rw [hequ]
          rcases hlt with hi_lt | ⟨hi_eq, hh_lt⟩
          · have h2 : (t * M + i'.1 + 1) * H ≤ (t * M + i.1) * H :=
              Nat.mul_le_mul_right H (by omega)
            have h3 : (t * M + i'.1) * H + h'.1 < (t * M + i'.1 + 1) * H := by
              have : (t * M + i'.1 + 1) * H = (t * M + i'.1) * H + H := by ring
              linarith [h'.2]
            omega
          · rw [hi_eq]; omega
      · have h1 : (u + 1) * M ≤ t * M := Nat.mul_le_mul_right M hu
        have h2 : (u * M + i'.1 + 1) * H ≤ (t * M + i.1) * H :=
          Nat.mul_le_mul_right H (by linarith [i'.2])
        have h3 : (u * M + i'.1) * H + h'.1 < (u * M + i'.1 + 1) * H := by
          have : (u * M + i'.1 + 1) * H = (u * M + i'.1) * H + H := by ring
          linarith [h'.2]
        omega
  rw [hbij, Finset.card_image_of_injective _ (fun u₁ u₂ heq ↦ by
    have h1 := stepIdx_div_mul hH hM u₁ i'.2 h'.2
    have h2 := stepIdx_div_mul hH hM u₂ i'.2 h'.2
    rw [heq] at h1; exact h1.symm.trans h2), Finset.card_range]

theorem slotsBefore_mul_eq (hH : 0 < H) (hM : 0 < M) (t : ℕ) (i' : Fin M) (h' : Fin H) :
    slotsBefore H M (t * (M * H)) i' h' = t := by
  have heq : t * (M * H) = stepIdx H M t 0 0 := by unfold stepIdx; ring
  rw [heq]
  simpa using slotsBefore_eq_of_stepIdx hH hM t ⟨0, hM⟩ i' ⟨0, hH⟩ h'

/-- Strict slot-budget bounds `localCnt < T` and `globalCnt < M * T` before step `n < T * M * H`. -/
theorem local_global_bounds_of_slots {S A : Type*} {n : ℕ} (hn : n < T * (M * H))
    (hH : 0 < H) (hM : 0 < M)
    {localCnt : Fin M → Fin H → S → A → ℕ} {globalCnt : Fin H → S → A → ℕ}
    (hloc : ∀ i' h' s' a', localCnt i' h' s' a' ≤ slotsBefore H M n i' h')
    (hglob : ∀ h' s' a', globalCnt h' s' a' = ∑ i' : Fin M, localCnt i' h' s' a')
    (s : S) (a : A) :
    let iFin : Fin M := ⟨(n / H) % M, Nat.mod_lt _ hM⟩
    let hFin : Fin H := ⟨n % H, Nat.mod_lt _ hH⟩
    localCnt iFin hFin s a < T ∧ globalCnt hFin s a < M * T := by
  intro iFin hFin
  let t : ℕ := n / (M * H)
  have ht : t < T := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hn_eq : n = stepIdx H M t iFin.1 hFin.1 := by
    have h1 : n / H = t * M + iFin.1 := by
      have hd : n / H / M = t := by rw [Nat.div_div_eq_div_mul, mul_comm H M]
      have hm := Nat.div_add_mod (n / H) M
      rw [hd, mul_comm M t] at hm; exact hm.symm
    have h2 := Nat.div_add_mod n H
    rw [h1, mul_comm H] at h2; exact h2.symm
  have hslot_self : slotsBefore H M n iFin hFin = t := by
    rw [hn_eq, slotsBefore_eq_of_stepIdx hH hM t iFin iFin hFin hFin]
    simp
  have hloc_lt : localCnt iFin hFin s a < T :=
    lt_of_le_of_lt ((hloc iFin hFin s a).trans_eq hslot_self) ht
  have hglob_lt : globalCnt hFin s a < M * T := by
    rw [hglob hFin s a]
    have hle : ∑ i' : Fin M, localCnt i' hFin s a ≤
        ∑ i' : Fin M, (t + if i'.1 < iFin.1 then 1 else 0) := by
      refine Finset.sum_le_sum fun i' _ ↦ ?_
      refine (hloc i' hFin s a).trans_eq ?_
      rw [hn_eq, slotsBefore_eq_of_stepIdx hH hM t iFin i' hFin hFin]
      simp
    have hsum : ∑ i' : Fin M, (t + if i'.1 < iFin.1 then 1 else 0) = M * t + iFin.1 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, Finset.sum_boole]
      have hcard : (Finset.univ.filter fun i' : Fin M ↦ i'.1 < iFin.1).card = iFin.1 := by
        have hbij : (Finset.univ.filter fun i' : Fin M ↦ i'.1 < iFin.1) =
            (Finset.range iFin.1).attach.image (fun x ↦ ⟨x.1, lt_trans (Finset.mem_range.mp x.2)
              iFin.2⟩) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hj; exact ⟨j.1, hj, by ext; rfl⟩
          · rintro ⟨x, hx, rfl⟩; exact hx
        rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ by
          ext; exact congrArg Fin.val h), Finset.card_attach, Finset.card_range]
      simp only [Nat.cast_id]
      rw [hcard]
    have hlt_mt : M * t + iFin.1 < M * T := by
      have h1 : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M ht
      linarith [iFin.2]
    exact lt_of_le_of_lt (hle.trans_eq hsum) hlt_mt
  exact ⟨hloc_lt, hglob_lt⟩

end StepIdxHelpers

/-! ### Linear-Step Online Execution of `Fed-UCBVI` on `FedTape` -/

section Execution

/-- Mutable state of `Fed-UCBVI` after `n` elementary agent-horizon steps. -/
@[ext]
structure ExecState (S A : Type*) (H M : ℕ) where
  /-- Most recently sampled state (used for `h > 0` within an agent's trajectory). -/
  curState : S
  /-- Cumulative global visit counts `Ñ_{h}(s, a)`. -/
  globalCnt : Fin H → S → A → ℕ
  /-- Cumulative local visit counts `n^i_{h}(s, a)`. -/
  localCnt : Fin M → Fin H → S → A → ℕ
  /-- Cumulative global transition counts `Ñ_{h}(s, a, s')`. -/
  globalTransCnt : Fin H → S → A → S → ℕ
  /-- Cumulative virtual common-kernel transition counts (analysis-only shadow). -/
  commonTransCnt : Fin H → S → A → S → ℕ
  /-- Epoch-start global visit counts `N_{(r), h}(s, a)`. -/
  epochGlobalCnt : Fin H → S → A → ℕ
  /-- Epoch-start local visit counts `n^i_{(r), h}(s, a)`. -/
  epochLocalCnt : Fin M → Fin H → S → A → ℕ
  /-- Epoch-start global transition counts `N_{(r), h}(s, a, s')`. -/
  epochGlobalTransCnt : Fin H → S → A → S → ℕ
  /-- Epoch-start virtual common transition counts. -/
  epochCommonTransCnt : Fin H → S → A → S → ℕ
  /-- Active shared policy `π_{(r)}`. -/
  curPolicy : Policy S A H
  /-- Active optimistic Q-value table `Q̂_{(r), h}(s, a)`. -/
  curQ : Fin H → S → A → ℝ
  /-- Active optimistic value table `V̂_{(r), h}(s)`. -/
  curV : Fin (H + 1) → S → ℝ
  /-- First episode index (`0`-based) of the current epoch (`ψ_t = T_{r_t}`). -/
  epochStart : ℕ
  /-- Whether synchronization was triggered at the most recent step. -/
  lastDidSync : Bool

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
  [DecidableEq S] [DecidableEq A] {H M T : ℕ}

/-- Synchronization trigger predicate at the end of an episode (Eq. (20), Algorithms 1 & 3):
either some agent doubled its local count while `N_{(r), h}(s, a) < ν(δ, T)`, or its local
global-count estimator `N̂^i` reached `2 N_{(r), h}(s, a)` while `N_{(r), h}(s, a) ≥ ν(δ, T)`. -/
@[expose] noncomputable def syncTriggered (nS nA H M T : ℕ) (epsP δ : ℝ)
    (epochGlobalCnt : Fin H → S → A → ℕ)
    (epochLocalCnt localCnt : Fin M → Fin H → S → A → ℕ) : Prop :=
  ∃ (i : Fin M) (h : Fin H) (s : S) (a : A),
    let ν : ℝ := syncThreshold nS nA H M T epsP δ
    let nOld : ℕ := epochLocalCnt i h s a
    let nNew : ℕ := localCnt i h s a
    let nGlob : ℕ := epochGlobalCnt h s a
    let nEst : ℕ := nGlob + M * (nNew - nOld)
    ((nGlob : ℝ) < ν ∧ nOld < nNew ∧ 2 * nOld ≤ nNew) ∨
      (ν ≤ (nGlob : ℝ) ∧ 2 * nGlob ≤ nEst)

/-- Classical boolean decision of `syncTriggered`. -/
noncomputable def syncTriggeredBool (nS nA H M T : ℕ) (epsP δ : ℝ)
    (epochGlobalCnt : Fin H → S → A → ℕ)
    (epochLocalCnt localCnt : Fin M → Fin H → S → A → ℕ) : Bool :=
  @decide (syncTriggered nS nA H M T epsP δ epochGlobalCnt epochLocalCnt localCnt)
    (Classical.propDecidable _)

omit [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A] in
theorem syncTriggeredBool_eq_true (nS nA H M T : ℕ) (epsP δ : ℝ)
    (epochGlobalCnt : Fin H → S → A → ℕ)
    (epochLocalCnt localCnt : Fin M → Fin H → S → A → ℕ) :
    syncTriggeredBool nS nA H M T epsP δ epochGlobalCnt epochLocalCnt localCnt = true ↔
      syncTriggered nS nA H M T epsP δ epochGlobalCnt epochLocalCnt localCnt := by
  unfold syncTriggeredBool
  simp

/-- Initial execution state at step `n = 0` (Algorithm 2 initialization). -/
@[expose, simps] noncomputable def initExecState (H M : ℕ) (sInit0 : S)
    (initPolicy : Policy S A H) : ExecState S A H M where
  curState := sInit0
  globalCnt := fun _ _ _ ↦ 0
  localCnt := fun _ _ _ _ ↦ 0
  globalTransCnt := fun _ _ _ _ ↦ 0
  commonTransCnt := fun _ _ _ _ ↦ 0
  epochGlobalCnt := fun _ _ _ ↦ 0
  epochLocalCnt := fun _ _ _ _ ↦ 0
  epochGlobalTransCnt := fun _ _ _ _ ↦ 0
  epochCommonTransCnt := fun _ _ _ _ ↦ 0
  curPolicy := initPolicy
  curQ := fun _ _ _ ↦ (H : ℝ)
  curV := fun h _ ↦ if h = Fin.last H then 0 else (H : ℝ)
  epochStart := 0
  lastDidSync := false

/-- State of the active agent right before executing linear step `n`. -/
@[expose] def currentStateAt (hT : 0 < T) (s₀ : Fin T → S)
    (n : ℕ) (st : ExecState S A H M) : S :=
  let t : ℕ := n / (M * H)
  let h : ℕ := n % H
  if h = 0 then
    if ht : t < T then s₀ ⟨t, ht⟩ else s₀ ⟨0, hT⟩
  else
    st.curState

/-- Single elementary step `n ↦ n + 1` of `Fed-UCBVI` reading the next fresh cells from `ω`. -/
@[expose] noncomputable def execStep (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (n : ℕ) (st : ExecState S A H M)
    (ω : FedTape S A H M T) : ExecState S A H M :=
  let t : ℕ := n / (M * H)
  let iFin : Fin M := ⟨(n / H) % M, Nat.mod_lt _ hM⟩
  let hFin : Fin H := ⟨n % H, Nat.mod_lt _ hH⟩
  let s : S := currentStateAt hT s₀ n st
  let a : A := st.curPolicy hFin s
  let jIdx : Fin (M * T) :=
    if hj : st.globalCnt hFin s a < M * T then ⟨st.globalCnt hFin s a, hj⟩
    else ⟨0, Nat.mul_pos hM hT⟩
  let kIdx : Fin T :=
    if hk : st.localCnt iFin hFin s a < T then ⟨st.localCnt iFin hFin s a, hk⟩
    else ⟨0, hT⟩
  let sCommon : S := ω.commonNext hFin s a jIdx
  let sNext : S := if ω.mixCoin hFin s a jIdx then ω.indivNext iFin hFin s a kIdx else sCommon
  let globalCnt' : Fin H → S → A → ℕ := fun h' s' a' ↦
    st.globalCnt h' s' a' + if h' = hFin ∧ s' = s ∧ a' = a then 1 else 0
  let localCnt' : Fin M → Fin H → S → A → ℕ := fun i' h' s' a' ↦
    st.localCnt i' h' s' a' + if i' = iFin ∧ h' = hFin ∧ s' = s ∧ a' = a then 1 else 0
  let globalTransCnt' : Fin H → S → A → S → ℕ := fun h' s' a' s'' ↦
    st.globalTransCnt h' s' a' s'' +
      if h' = hFin ∧ s' = s ∧ a' = a ∧ s'' = sNext then 1 else 0
  let commonTransCnt' : Fin H → S → A → S → ℕ := fun h' s' a' s'' ↦
    st.commonTransCnt h' s' a' s'' +
      if h' = hFin ∧ s' = s ∧ a' = a ∧ s'' = sCommon then 1 else 0
  let doSync : Bool := decide ((n + 1) % (M * H) = 0) &&
    syncTriggeredBool (Fintype.card S) (Fintype.card A) H M T E.epsP δ
      st.epochGlobalCnt st.epochLocalCnt localCnt'
  if doSync then
    { curState := sNext
      globalCnt := globalCnt'
      localCnt := localCnt'
      globalTransCnt := globalTransCnt'
      commonTransCnt := commonTransCnt'
      epochGlobalCnt := globalCnt'
      epochLocalCnt := localCnt'
      epochGlobalTransCnt := globalTransCnt'
      epochCommonTransCnt := commonTransCnt'
      curPolicy := fedPolicyUpdate E T δ localCnt' globalTransCnt'
      curQ := fedQUpdate E T δ localCnt' globalTransCnt'
      curV := fedVUpdate E T δ localCnt' globalTransCnt'
      epochStart := t + 1
      lastDidSync := true }
  else
    { curState := sNext
      globalCnt := globalCnt'
      localCnt := localCnt'
      globalTransCnt := globalTransCnt'
      commonTransCnt := commonTransCnt'
      epochGlobalCnt := st.epochGlobalCnt
      epochLocalCnt := st.epochLocalCnt
      epochGlobalTransCnt := st.epochGlobalTransCnt
      epochCommonTransCnt := st.epochCommonTransCnt
      curPolicy := st.curPolicy
      curQ := st.curQ
      curV := st.curV
      epochStart := st.epochStart
      lastDidSync := false }

/-- Execution state of `Fed-UCBVI` after `n` elementary steps on tape `ω`. -/
@[expose] noncomputable def execAt (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) :
    ℕ → FedTape S A H M T → ExecState S A H M
  | 0, _ => initExecState H M (s₀ ⟨0, hT⟩) initPolicy
  | n + 1, ω => execStep E hH hM hT δ s₀ n (execAt E hH hM hT δ s₀ initPolicy n ω) ω

/-- Complete execution history up to step `n`. -/
@[expose] noncomputable def execHistory (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (n : ℕ) (ω : FedTape S A H M T) : Fin (n + 1) → ExecState S A H M :=
  fun m ↦ execAt E hH hM hT δ s₀ initPolicy m.1 ω

/-- Online step-level filtration `ℱ_n = σ(execHistory n)`. -/
@[expose] noncomputable def stepFiltration (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) :
    Filtration ℕ (instMeasurableSpaceFedTape (S := S) (A := A) (H := H) (M := M) (T := T)) where
  seq n := MeasurableSpace.comap (execHistory E hH hM hT δ s₀ initPolicy n) ⊤
  mono' i j hij :=
    comap_top_le_of_comp (fun (hist : Fin (j + 1) → ExecState S A H M) (m : Fin (i + 1)) ↦
      hist ⟨m.1, Nat.lt_of_lt_of_le m.2 (Nat.add_le_add_right hij 1)⟩)
      (fun _ ↦ rfl)
  le' _ := le_top

/-- Episode-agent filtration `ℱ_{m * H}` after `m` completed agent trajectories (`E^{Var}`). -/
@[expose] noncomputable def agentFiltration (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) :
    Filtration ℕ (instMeasurableSpaceFedTape (S := S) (A := A) (H := H) (M := M) (T := T)) where
  seq m := (stepFiltration E hH hM hT δ s₀ initPolicy) (m * H)
  mono' _ _ hij := (stepFiltration E hH hM hT δ s₀ initPolicy).mono (Nat.mul_le_mul_right H hij)
  le' _ := le_top

/-- Episode-level filtration `ℱ_{t * M * H}` after `t` completed episodes (`E^{count}`). -/
@[expose] noncomputable def episodeFiltration (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) :
    Filtration ℕ (instMeasurableSpaceFedTape (S := S) (A := A) (H := H) (M := M) (T := T)) where
  seq t := (stepFiltration E hH hM hT δ s₀ initPolicy) (t * (M * H))
  mono' _ _ hij :=
    (stepFiltration E hH hM hT δ s₀ initPolicy).mono (Nat.mul_le_mul_right (M * H) hij)
  le' _ := le_top

/-- State `s^i_{t, h}` visited by agent `i` at horizon `h : Fin (H + 1)` in episode `t`. -/
@[expose] noncomputable def trajState (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (ω : FedTape S A H M T) (t : Fin T) (i : Fin M) (h : Fin (H + 1)) : S :=
  if h.1 = 0 then
    s₀ t
  else
    (execAt E hH hM hT δ s₀ initPolicy ((t.1 * M + i.1) * H + h.1) ω).curState

/-- Active policy `π_t` during episode `t`. -/
@[expose] noncomputable def epPolicy (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (ω : FedTape S A H M T) (t : Fin T) : Policy S A H :=
  (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).curPolicy

/-- Active optimistic Q-table `Q̂_{t, h}(s, a)` during episode `t`. -/
@[expose] noncomputable def epQ (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (ω : FedTape S A H M T) (t : Fin T) : Fin H → S → A → ℝ :=
  (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).curQ

/-- Active optimistic value table `V̂_{t, h}(s)` during episode `t`. -/
@[expose] noncomputable def epV (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (ω : FedTape S A H M T) (t : Fin T) : Fin (H + 1) → S → ℝ :=
  (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).curV

/-- Action `a^i_{t, h} = π_{t, h}(s^i_{t, h})` taken by agent `i` at `(t, h)`. -/
@[expose] noncomputable def trajAction (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (ω : FedTape S A H M T) (t : Fin T) (i : Fin M) (h : Fin H) : A :=
  epPolicy E hH hM hT δ s₀ initPolicy ω t h
    (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)

/-- Epoch-start global visit count `N_{(r_t), h}(s, a)` frozen during episode `t`. -/
@[expose] noncomputable def epGlobalCnt (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (ω : FedTape S A H M T) (t : Fin T) : Fin H → S → A → ℕ :=
  (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).epochGlobalCnt

/-- Epoch-start local visit count `n^i_{(r_t), h}(s, a)` frozen during episode `t`. -/
@[expose] noncomputable def epLocalCnt (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (ω : FedTape S A H M T) (t : Fin T) : Fin M → Fin H → S → A → ℕ :=
  (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).epochLocalCnt

/-- Epoch-start empirical weighted kernel `P̂_{t, h}(· | s, a)`. -/
@[expose] noncomputable def epEmpKernel (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (ω : FedTape S A H M T) (t : Fin T) (h : Fin H) (s : S) (a : A) : PMF S :=
  empPMFOfCounts
    ((execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).epochGlobalTransCnt h s a)

/-- Epoch-start virtual common empirical kernel `P̂^c_{t, h}(· | s, a)` (Eq. (22)). -/
@[expose] noncomputable def epCommonEmpKernel (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (ω : FedTape S A H M T) (t : Fin T) (h : Fin H) (s : S) (a : A) : PMF S :=
  empPMFOfCounts
    ((execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).epochCommonTransCnt h s a)

/-- First episode index `ψ_t = T_{r_t}` of the epoch containing episode `t`. -/
@[expose] noncomputable def epStart (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (ω : FedTape S A H M T) (t : Fin T) : ℕ :=
  (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).epochStart

/-- Whether synchronization occurred at the end of episode `t`. -/
@[expose] noncomputable def didSync (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (ω : FedTape S A H M T) (t : Fin T) : Bool :=
  (execAt E hH hM hT δ s₀ initPolicy ((t.1 + 1) * (M * H)) ω).lastDidSync

/-- Communication complexity `ℭ(T)`: total number of synchronization episodes in `Fin T`. -/
@[expose] noncomputable def commCount (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (ω : FedTape S A H M T) : ℕ :=
  (Finset.univ.filter fun t : Fin T ↦
    didSync E hH hM hT δ s₀ initPolicy ω t = true).card

/-! ### Execution Projection and Characterization Lemmas -/

omit [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A] in
/-- Characterization of `syncTriggered`. -/
theorem syncTriggered_iff (nS nA H M T : ℕ) (epsP δ : ℝ)
    (epochGlobalCnt : Fin H → S → A → ℕ)
    (epochLocalCnt localCnt : Fin M → Fin H → S → A → ℕ) :
    syncTriggered nS nA H M T epsP δ epochGlobalCnt epochLocalCnt localCnt ↔
      ∃ (i : Fin M) (h : Fin H) (s : S) (a : A),
        let ν : ℝ := syncThreshold nS nA H M T epsP δ
        let nOld : ℕ := epochLocalCnt i h s a
        let nNew : ℕ := localCnt i h s a
        let nGlob : ℕ := epochGlobalCnt h s a
        let nEst : ℕ := nGlob + M * (nNew - nOld)
        ((nGlob : ℝ) < ν ∧ nOld < nNew ∧ 2 * nOld ≤ nNew) ∨
          (ν ≤ (nGlob : ℝ) ∧ 2 * nGlob ≤ nEst) := Iff.rfl

omit [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A] in
/-- Formula for `currentStateAt`. -/
theorem currentStateAt_eq (hT : 0 < T) (s₀ : Fin T → S) (n : ℕ) (st : ExecState S A H M) :
    currentStateAt hT s₀ n st =
      if n % H = 0 then
        if ht : n / (M * H) < T then s₀ ⟨n / (M * H), ht⟩ else s₀ ⟨0, hT⟩
      else st.curState := rfl

@[simp]
theorem execAt_zero (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T) :
    execAt E hH hM hT δ s₀ initPolicy 0 ω = initExecState H M (s₀ ⟨0, hT⟩) initPolicy := rfl

theorem execAt_succ (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (n : ℕ) (ω : FedTape S A H M T) :
    execAt E hH hM hT δ s₀ initPolicy (n + 1) ω =
      execStep E hH hM hT δ s₀ n (execAt E hH hM hT δ s₀ initPolicy n ω) ω := rfl

@[simp]
theorem execHistory_apply (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (n : ℕ) (ω : FedTape S A H M T)
    (m : Fin (n + 1)) :
    execHistory E hH hM hT δ s₀ initPolicy n ω m =
      execAt E hH hM hT δ s₀ initPolicy m.1 ω := rfl

theorem agentFiltration_apply (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (m : ℕ) :
    agentFiltration E hH hM hT δ s₀ initPolicy m =
      stepFiltration E hH hM hT δ s₀ initPolicy (m * H) := rfl

theorem trajState_eq (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T)
    (t : Fin T) (i : Fin M) (h : Fin (H + 1)) :
    trajState E hH hM hT δ s₀ initPolicy ω t i h =
      if h.1 = 0 then s₀ t
      else (execAt E hH hM hT δ s₀ initPolicy ((t.1 * M + i.1) * H + h.1) ω).curState := rfl

theorem epPolicy_eq (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T) (t : Fin T) :
    epPolicy E hH hM hT δ s₀ initPolicy ω t =
      (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).curPolicy := rfl

theorem epV_eq (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T) (t : Fin T) :
    epV E hH hM hT δ s₀ initPolicy ω t =
      (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).curV := rfl

theorem trajAction_eq (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T)
    (t : Fin T) (i : Fin M) (h : Fin H) :
    trajAction E hH hM hT δ s₀ initPolicy ω t i h =
      epPolicy E hH hM hT δ s₀ initPolicy ω t h
        (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc) := rfl

theorem epGlobalCnt_eq (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T) (t : Fin T) :
    epGlobalCnt E hH hM hT δ s₀ initPolicy ω t =
      (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).epochGlobalCnt := rfl

theorem epLocalCnt_eq (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T) (t : Fin T) :
    epLocalCnt E hH hM hT δ s₀ initPolicy ω t =
      (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).epochLocalCnt := rfl

theorem epEmpKernel_eq (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T)
    (t : Fin T) (h : Fin H) (s : S) (a : A) :
    epEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a = empPMFOfCounts
      ((execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).epochGlobalTransCnt h s a) := rfl

theorem epCommonEmpKernel_eq (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T)
    (t : Fin T) (h : Fin H) (s : S) (a : A) :
    epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a = empPMFOfCounts
      ((execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).epochCommonTransCnt h s a) := rfl

theorem didSync_eq (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T) (t : Fin T) :
    didSync E hH hM hT δ s₀ initPolicy ω t =
      (execAt E hH hM hT δ s₀ initPolicy ((t.1 + 1) * (M * H)) ω).lastDidSync := rfl

theorem commCount_eq (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T) :
    commCount E hH hM hT δ s₀ initPolicy ω =
      (Finset.univ.filter fun t : Fin T ↦
        didSync E hH hM hT δ s₀ initPolicy ω t = true).card := rfl

/-- `globalCnt` projection of a single `execStep`. -/
theorem execStep_globalCnt (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (n : ℕ) (st : ExecState S A H M)
    (ω : FedTape S A H M T) (h' : Fin H) (s' : S) (a' : A) :
    (execStep E hH hM hT δ s₀ n st ω).globalCnt h' s' a' =
      st.globalCnt h' s' a' +
        if h' = ⟨n % H, Nat.mod_lt _ hH⟩ ∧ s' = currentStateAt hT s₀ n st ∧
            a' = st.curPolicy ⟨n % H, Nat.mod_lt _ hH⟩ (currentStateAt hT s₀ n st)
        then 1 else 0 := by
  unfold execStep; dsimp only
  cases decide ((n + 1) % (M * H) = 0) &&
    syncTriggeredBool (Fintype.card S) (Fintype.card A) H M T E.epsP δ
      st.epochGlobalCnt st.epochLocalCnt _ <;> rfl

/-- `localCnt` projection of a single `execStep`. -/
theorem execStep_localCnt (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (n : ℕ) (st : ExecState S A H M)
    (ω : FedTape S A H M T) (i' : Fin M) (h' : Fin H) (s' : S) (a' : A) :
    (execStep E hH hM hT δ s₀ n st ω).localCnt i' h' s' a' =
      st.localCnt i' h' s' a' +
        if i' = ⟨(n / H) % M, Nat.mod_lt _ hM⟩ ∧ h' = ⟨n % H, Nat.mod_lt _ hH⟩ ∧
            s' = currentStateAt hT s₀ n st ∧
            a' = st.curPolicy ⟨n % H, Nat.mod_lt _ hH⟩ (currentStateAt hT s₀ n st)
        then 1 else 0 := by
  unfold execStep; dsimp only
  cases decide ((n + 1) % (M * H) = 0) &&
    syncTriggeredBool (Fintype.card S) (Fintype.card A) H M T E.epsP δ
      st.epochGlobalCnt st.epochLocalCnt _ <;> rfl

/-- `curState` projection of a single `execStep`. -/
theorem execStep_curState (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (n : ℕ) (st : ExecState S A H M)
    (ω : FedTape S A H M T) :
    let iFin : Fin M := ⟨(n / H) % M, Nat.mod_lt _ hM⟩
    let hFin : Fin H := ⟨n % H, Nat.mod_lt _ hH⟩
    let s : S := currentStateAt hT s₀ n st
    let a : A := st.curPolicy hFin s
    let jIdx : Fin (M * T) :=
      if hj : st.globalCnt hFin s a < M * T then ⟨st.globalCnt hFin s a, hj⟩
      else ⟨0, Nat.mul_pos hM hT⟩
    let kIdx : Fin T :=
      if hk : st.localCnt iFin hFin s a < T then ⟨st.localCnt iFin hFin s a, hk⟩
      else ⟨0, hT⟩
    (execStep E hH hM hT δ s₀ n st ω).curState =
      if ω.mixCoin hFin s a jIdx then ω.indivNext iFin hFin s a kIdx
      else ω.commonNext hFin s a jIdx := by
  unfold execStep; dsimp only
  cases decide ((n + 1) % (M * H) = 0) &&
    syncTriggeredBool (Fintype.card S) (Fintype.card A) H M T E.epsP δ
      st.epochGlobalCnt st.epochLocalCnt _ <;> rfl

/-- `lastDidSync` projection of a single `execStep`. -/
theorem execStep_lastDidSync (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (n : ℕ) (st : ExecState S A H M)
    (ω : FedTape S A H M T) :
    (execStep E hH hM hT δ s₀ n st ω).lastDidSync =
      (decide ((n + 1) % (M * H) = 0) &&
        syncTriggeredBool (Fintype.card S) (Fintype.card A) H M T E.epsP δ
          st.epochGlobalCnt st.epochLocalCnt (execStep E hH hM hT δ s₀ n st ω).localCnt) := by
  have hloc : (execStep E hH hM hT δ s₀ n st ω).localCnt =
      fun i' h' s' a' ↦ st.localCnt i' h' s' a' +
        if i' = ⟨(n / H) % M, Nat.mod_lt _ hM⟩ ∧ h' = ⟨n % H, Nat.mod_lt _ hH⟩ ∧
            s' = currentStateAt hT s₀ n st ∧
            a' = st.curPolicy ⟨n % H, Nat.mod_lt _ hH⟩ (currentStateAt hT s₀ n st)
        then 1 else 0 := by
    funext i' h' s' a'; exact execStep_localCnt E hH hM hT δ s₀ n st ω i' h' s' a'
  rw [hloc]
  unfold execStep; dsimp only
  cases decide ((n + 1) % (M * H) = 0) &&
    syncTriggeredBool (Fintype.card S) (Fintype.card A) H M T E.epsP δ
      st.epochGlobalCnt st.epochLocalCnt _ <;> rfl

/-- Synchronization flag and epoch-counter update relation for a single `execStep`. -/
theorem execStep_sync_fields (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (n : ℕ) (st : ExecState S A H M)
    (ω : FedTape S A H M T) :
    ((execStep E hH hM hT δ s₀ n st ω).lastDidSync = true →
      (execStep E hH hM hT δ s₀ n st ω).epochLocalCnt =
        (execStep E hH hM hT δ s₀ n st ω).localCnt ∧
      (execStep E hH hM hT δ s₀ n st ω).epochGlobalCnt =
        (execStep E hH hM hT δ s₀ n st ω).globalCnt) ∧
    ((execStep E hH hM hT δ s₀ n st ω).lastDidSync = false →
      (execStep E hH hM hT δ s₀ n st ω).epochGlobalCnt = st.epochGlobalCnt ∧
      (execStep E hH hM hT δ s₀ n st ω).epochLocalCnt = st.epochLocalCnt) := by
  unfold execStep; dsimp only
  set b : Bool := decide ((n + 1) % (M * H) = 0) &&
    syncTriggeredBool (Fintype.card S) (Fintype.card A) H M T E.epsP δ
      st.epochGlobalCnt st.epochLocalCnt _
  cases b <;> simp

/-- Epoch-frozen fields are unchanged by `execStep` when `(n + 1) % (M * H) ≠ 0`. -/
theorem execStep_epoch_of_mod_ne_zero (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) {n : ℕ} (hnot0 : (n + 1) % (M * H) ≠ 0)
    (st : ExecState S A H M) (ω : FedTape S A H M T) :
    (execStep E hH hM hT δ s₀ n st ω).curPolicy = st.curPolicy ∧
    (execStep E hH hM hT δ s₀ n st ω).curQ = st.curQ ∧
    (execStep E hH hM hT δ s₀ n st ω).curV = st.curV ∧
    (execStep E hH hM hT δ s₀ n st ω).epochGlobalCnt = st.epochGlobalCnt ∧
    (execStep E hH hM hT δ s₀ n st ω).epochLocalCnt = st.epochLocalCnt ∧
    (execStep E hH hM hT δ s₀ n st ω).epochGlobalTransCnt = st.epochGlobalTransCnt ∧
    (execStep E hH hM hT δ s₀ n st ω).epochCommonTransCnt = st.epochCommonTransCnt ∧
    (execStep E hH hM hT δ s₀ n st ω).epochStart = st.epochStart := by
  unfold execStep; dsimp only
  simp only [hnot0, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, and_self]

/-- `execStep` depends on `ω` only through the active transition cells at step `n`. -/
theorem execStep_congr_cells (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (n : ℕ) (st : ExecState S A H M)
    {ω ω' : FedTape S A H M T}
    (hglob : st.globalCnt ⟨n % H, Nat.mod_lt _ hH⟩ (currentStateAt hT s₀ n st)
      (st.curPolicy ⟨n % H, Nat.mod_lt _ hH⟩ (currentStateAt hT s₀ n st)) < M * T)
    (hloc : st.localCnt ⟨(n / H) % M, Nat.mod_lt _ hM⟩ ⟨n % H, Nat.mod_lt _ hH⟩
      (currentStateAt hT s₀ n st)
      (st.curPolicy ⟨n % H, Nat.mod_lt _ hH⟩ (currentStateAt hT s₀ n st)) < T)
    (hcom : ω.commonNext ⟨n % H, Nat.mod_lt _ hH⟩ (currentStateAt hT s₀ n st)
        (st.curPolicy ⟨n % H, Nat.mod_lt _ hH⟩ (currentStateAt hT s₀ n st)) ⟨_, hglob⟩ =
      ω'.commonNext ⟨n % H, Nat.mod_lt _ hH⟩ (currentStateAt hT s₀ n st)
        (st.curPolicy ⟨n % H, Nat.mod_lt _ hH⟩ (currentStateAt hT s₀ n st)) ⟨_, hglob⟩)
    (hcoin : ω.mixCoin ⟨n % H, Nat.mod_lt _ hH⟩ (currentStateAt hT s₀ n st)
        (st.curPolicy ⟨n % H, Nat.mod_lt _ hH⟩ (currentStateAt hT s₀ n st)) ⟨_, hglob⟩ =
      ω'.mixCoin ⟨n % H, Nat.mod_lt _ hH⟩ (currentStateAt hT s₀ n st)
        (st.curPolicy ⟨n % H, Nat.mod_lt _ hH⟩ (currentStateAt hT s₀ n st)) ⟨_, hglob⟩)
    (hind : ω.indivNext ⟨(n / H) % M, Nat.mod_lt _ hM⟩ ⟨n % H, Nat.mod_lt _ hH⟩
        (currentStateAt hT s₀ n st)
        (st.curPolicy ⟨n % H, Nat.mod_lt _ hH⟩ (currentStateAt hT s₀ n st)) ⟨_, hloc⟩ =
      ω'.indivNext ⟨(n / H) % M, Nat.mod_lt _ hM⟩ ⟨n % H, Nat.mod_lt _ hH⟩
        (currentStateAt hT s₀ n st)
        (st.curPolicy ⟨n % H, Nat.mod_lt _ hH⟩ (currentStateAt hT s₀ n st)) ⟨_, hloc⟩) :
    execStep E hH hM hT δ s₀ n st ω = execStep E hH hM hT δ s₀ n st ω' := by
  unfold execStep; dsimp only
  simp only [hglob, hloc, ↓reduceDIte]
  rw [hcom, hcoin, hind]

/-- Explicit branch equation for `execStep` when the active visit counters are in-bounds. -/
theorem execStep_eq_of_lt (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (n : ℕ) (st : ExecState S A H M)
    (ω : FedTape S A H M T)
    (hglob : st.globalCnt ⟨n % H, Nat.mod_lt _ hH⟩ (currentStateAt hT s₀ n st)
      (st.curPolicy ⟨n % H, Nat.mod_lt _ hH⟩ (currentStateAt hT s₀ n st)) < M * T)
    (hloc : st.localCnt ⟨(n / H) % M, Nat.mod_lt _ hM⟩ ⟨n % H, Nat.mod_lt _ hH⟩
      (currentStateAt hT s₀ n st)
      (st.curPolicy ⟨n % H, Nat.mod_lt _ hH⟩ (currentStateAt hT s₀ n st)) < T) :
    let t : ℕ := n / (M * H)
    let iFin : Fin M := ⟨(n / H) % M, Nat.mod_lt _ hM⟩
    let hFin : Fin H := ⟨n % H, Nat.mod_lt _ hH⟩
    let s : S := currentStateAt hT s₀ n st
    let a : A := st.curPolicy hFin s
    let jIdx : Fin (M * T) := ⟨st.globalCnt hFin s a, hglob⟩
    let kIdx : Fin T := ⟨st.localCnt iFin hFin s a, hloc⟩
    let sCommon : S := ω.commonNext hFin s a jIdx
    let sNext : S := if ω.mixCoin hFin s a jIdx then ω.indivNext iFin hFin s a kIdx else sCommon
    let globalCnt' : Fin H → S → A → ℕ := fun h' s' a' ↦
      st.globalCnt h' s' a' + if h' = hFin ∧ s' = s ∧ a' = a then 1 else 0
    let localCnt' : Fin M → Fin H → S → A → ℕ := fun i' h' s' a' ↦
      st.localCnt i' h' s' a' + if i' = iFin ∧ h' = hFin ∧ s' = s ∧ a' = a then 1 else 0
    let globalTransCnt' : Fin H → S → A → S → ℕ := fun h' s' a' s'' ↦
      st.globalTransCnt h' s' a' s'' +
        if h' = hFin ∧ s' = s ∧ a' = a ∧ s'' = sNext then 1 else 0
    let commonTransCnt' : Fin H → S → A → S → ℕ := fun h' s' a' s'' ↦
      st.commonTransCnt h' s' a' s'' +
        if h' = hFin ∧ s' = s ∧ a' = a ∧ s'' = sCommon then 1 else 0
    let doSync : Bool := decide ((n + 1) % (M * H) = 0) &&
      syncTriggeredBool (Fintype.card S) (Fintype.card A) H M T E.epsP δ
        st.epochGlobalCnt st.epochLocalCnt localCnt'
    execStep E hH hM hT δ s₀ n st ω =
      if doSync then
        { curState := sNext, globalCnt := globalCnt', localCnt := localCnt',
          globalTransCnt := globalTransCnt', commonTransCnt := commonTransCnt',
          epochGlobalCnt := globalCnt', epochLocalCnt := localCnt',
          epochGlobalTransCnt := globalTransCnt', epochCommonTransCnt := commonTransCnt',
          curPolicy := fedPolicyUpdate E T δ localCnt' globalTransCnt',
          curQ := fedQUpdate E T δ localCnt' globalTransCnt',
          curV := fedVUpdate E T δ localCnt' globalTransCnt',
          epochStart := t + 1, lastDidSync := true }
      else
        { curState := sNext, globalCnt := globalCnt', localCnt := localCnt',
          globalTransCnt := globalTransCnt', commonTransCnt := commonTransCnt',
          epochGlobalCnt := st.epochGlobalCnt, epochLocalCnt := st.epochLocalCnt,
          epochGlobalTransCnt := st.epochGlobalTransCnt,
          epochCommonTransCnt := st.epochCommonTransCnt,
          curPolicy := st.curPolicy, curQ := st.curQ, curV := st.curV,
          epochStart := st.epochStart, lastDidSync := false } := by
  unfold execStep; dsimp only
  simp only [hglob, hloc, ↓reduceDIte]

end Execution

end Papers.arxiv_2410_22908
