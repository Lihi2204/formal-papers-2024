module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. P. Zhiyanov, A. V. Shklyaev, "On
   Asymptotic Behavior of Extinction Moment of Critical Bisexual Branching Process in Random
   Environment", arXiv:2411.07737, https://arxiv.org/abs/2411.07737. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2411_07737.Model
public import TauCeti.Probability.Distributions.Levy.Cdf

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2411_07737.Auxiliary
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf
import TauCeti.Probability.Independence.InfinitePi

/-!
# Hitting Time of the Log-Mean Random Walk, Asymptotic Descent Law, and Strong Markov Shift

Formalizes the lower hitting time `θ` of the log-mean random walk `S_n = rwWalk xi n`, its
almost-sure finiteness, the scaled hitting-time convergence to the Lévy law, strong Markov shift
invariance for future walk minima after `θ`, and the exponential upper-bound decay from
`arXiv:2411.07737v1`.

Main declarations:
- `rwHittingExp`, `rwHittingThreshold`, `rwHittingTime`, `rwHittingTimeEnv`, `rwScaledHittingTime`
- `rwHittingThreshold_neg`, `rwHittingTime_pos`, `rwHittingTime_le_iff`,
  `rwHittingTime_eq_natCast_spec`, `rwHittingTime_lower_bound_of_eq`,
  `rwHittingTime_le_iff_inf'_range`, `rwHittingTime_measurable`, `rwScaledHittingTime_measurable`
- `memLp_two_of_integrable_abs_rpow_one_add`, `ae_rwHittingTime_lt_top`
- `tendsto_measureReal_rwHittingTime_le_natCast_floor_cdf_levy`,
  `tendsto_measureReal_rwHittingTime_le_cdf_levy`, `tendsto_rwScaledHittingTime_levyMeasure`
- `minWalkIncrement`, `rwHittingTime_eq_iff_prefix`, `identDistrib_minWalkIncrement`,
  `measureReal_minWalkIncrement_stopped_eq`
- `tendsto_measureReal_log_rpow_add_minWalkIncrement_gt`,
  `tendsto_measureReal_exp_log_rpow_add_minWalkIncrement_gt_zero`

Source correspondence (`arXiv:2411.07737v1`):
- `eq:theta-definition`: `rwHittingTime`, `rwHittingTime_eq_natCast_spec`,
  `rwHittingTime_lower_bound_of_eq`
- `lemma:rw-descent-asymptotics`: `tendsto_measureReal_rwHittingTime_le_cdf_levy`,
  `tendsto_rwScaledHittingTime_levyMeasure`
- `eq:extinction-upper-conv`: `tendsto_measureReal_log_rpow_add_minWalkIncrement_gt`,
  `tendsto_measureReal_exp_log_rpow_add_minWalkIncrement_gt_zero`

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_07737

/-! ### Hitting Time `rwHittingTime` and Basic API -/

section HittingTimeDefs

/-- Exponent `2 / (1 + β)` in the random walk hitting threshold. -/
def rwHittingExp (β : ℝ) : ℝ := 2 / (1 + β)

/-- Unfolding equality for `rwHittingExp`. -/
theorem rwHittingExp_def (β : ℝ) : rwHittingExp β = 2 / (1 + β) := by rfl

/-- Positivity of `rwHittingExp β` for `-1 < β`. -/
theorem rwHittingExp_pos {β : ℝ} (hβ : -1 < β) : 0 < rwHittingExp β := by
  rw [rwHittingExp_def]
  exact div_pos two_pos (by linarith)

/-- Strict upper bound `rwHittingExp β < 1` for `1 < β`. -/
theorem rwHittingExp_lt_one {β : ℝ} (hβ : 1 < β) : rwHittingExp β < 1 := by
  rw [rwHittingExp_def]
  exact (div_lt_one (by linarith)).mpr (by linarith)

/-- Lower hitting threshold `(log N) ^ (2 / (1 + β)) - log N` for the associated random walk. -/
def rwHittingThreshold (β : ℝ) (N : ℕ) : ℝ := (Real.log N) ^ (2 / (1 + β)) - Real.log N

/-- Unfolding equality for `rwHittingThreshold`. -/
theorem rwHittingThreshold_def (β : ℝ) (N : ℕ) :
    rwHittingThreshold β N = (Real.log N) ^ (2 / (1 + β)) - Real.log N := by rfl

/-- Expression of `rwHittingThreshold` in terms of `rwHittingExp`. -/
theorem rwHittingThreshold_eq_rpow_exp (β : ℝ) (N : ℕ) :
    rwHittingThreshold β N = (Real.log N) ^ (rwHittingExp β) - Real.log N := by
  rw [rwHittingThreshold_def, rwHittingExp_def]

/-- For `3 ≤ N`, we have `1 < Real.log N`. -/
theorem one_lt_log_of_three_le {N : ℕ} (hN : 3 ≤ N) : 1 < Real.log N := by
  have h1 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  exact h1.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hN))

/-- For `1 < β` and `3 ≤ N`, the threshold `rwHittingThreshold β N` is strictly negative. -/
theorem rwHittingThreshold_neg {β : ℝ} {N : ℕ} (hβ : 1 < β) (hN : 3 ≤ N) :
    rwHittingThreshold β N < 0 := by
  have hexp : 2 / (1 + β) < 1 := by
    have := rwHittingExp_lt_one hβ; rwa [rwHittingExp_def] at this
  have hlt := Real.rpow_lt_rpow_of_exponent_lt (one_lt_log_of_three_le hN) hexp
  rw [Real.rpow_one] at hlt
  rw [rwHittingThreshold_def]
  exact sub_neg.mpr hlt

/-- Hitting time `inf { n ≥ 1 | rwWalk xi n ω ≤ rwHittingThreshold β N }` in `ℕ∞`. -/
def rwHittingTime {Ω : Type*} (xi : ℕ → Ω → ℝ) (β : ℝ) (N : ℕ) (ω : Ω) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n ∧ rwWalk xi n ω ≤ rwHittingThreshold β N), (n : ℕ∞)

/-- Unfolding equality for `rwHittingTime`. -/
theorem rwHittingTime_def {Ω : Type*} (xi : ℕ → Ω → ℝ) (β : ℝ) (N : ℕ) (ω : Ω) :
    rwHittingTime xi β N ω =
      ⨅ (n : ℕ) (_ : 1 ≤ n ∧ rwWalk xi n ω ≤ rwHittingThreshold β N), (n : ℕ∞) := by rfl

/-- Canonical path-space hitting time on sequence space `ℕ → ℝ`. -/
def rwHittingTimeEnv (β : ℝ) (N : ℕ) (e : ℕ → ℝ) : ℕ∞ := rwHittingTime (fun n s ↦ s n) β N e

/-- Unfolding equality for `rwHittingTimeEnv`. -/
theorem rwHittingTimeEnv_def (β : ℝ) (N : ℕ) (e : ℕ → ℝ) :
    rwHittingTimeEnv β N e = rwHittingTime (fun n s ↦ s n) β N e := by rfl

/-- Factorization of `rwHittingTime` through the sample path map `ω ↦ (n ↦ xi n ω)`. -/
theorem rwHittingTime_eq_comap_env {Ω : Type*} (xi : ℕ → Ω → ℝ) (β : ℝ) (N : ℕ) (ω : Ω) :
    rwHittingTime xi β N ω = rwHittingTimeEnv β N (fun n ↦ xi n ω) := by
  rw [rwHittingTime_def, rwHittingTimeEnv_def, rwHittingTime_def]
  refine iInf_congr fun n ↦ ?_
  have hwalk : rwWalk xi n ω = rwWalk (fun m (s : ℕ → ℝ) ↦ s m) n (fun m ↦ xi m ω) := by
    rw [rwWalk_def, rwWalk_def]
  rw [hwalk]

/-- Normalized hitting time `((rwHittingTime xi β N ω).toNat : ℝ) / (Real.log N) ^ 2`. -/
def rwScaledHittingTime {Ω : Type*} (xi : ℕ → Ω → ℝ) (β : ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  ((rwHittingTime xi β N ω).toNat : ℝ) / (Real.log N) ^ 2

/-- Unfolding equality for `rwScaledHittingTime`. -/
theorem rwScaledHittingTime_def {Ω : Type*} (xi : ℕ → Ω → ℝ) (β : ℝ) (N : ℕ) :
    rwScaledHittingTime xi β N =
      fun ω ↦ ((rwHittingTime xi β N ω).toNat : ℝ) / (Real.log N) ^ 2 := by rfl

/-- Applied unfolding equality for `rwScaledHittingTime`. -/
@[simp]
theorem rwScaledHittingTime_apply {Ω : Type*} (xi : ℕ → Ω → ℝ) (β : ℝ) (N : ℕ) (ω : Ω) :
    rwScaledHittingTime xi β N ω =
      ((rwHittingTime xi β N ω).toNat : ℝ) / (Real.log N) ^ 2 := by rfl

end HittingTimeDefs

section HittingTimeAPI

/-- The hitting time `rwHittingTime` is always at least `1`. -/
theorem rwHittingTime_pos {Ω : Type*} (xi : ℕ → Ω → ℝ) (β : ℝ) (N : ℕ) (ω : Ω) :
    1 ≤ rwHittingTime xi β N ω := by
  rw [rwHittingTime_def]
  exact le_iInf fun n ↦ le_iInf fun hn ↦ by exact_mod_cast hn.1

/-- The hitting time `rwHittingTime` is strictly positive. -/
theorem zero_lt_rwHittingTime {Ω : Type*} (xi : ℕ → Ω → ℝ) (β : ℝ) (N : ℕ) (ω : Ω) :
    0 < rwHittingTime xi β N ω :=
  lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) (rwHittingTime_pos xi β N ω)

/-- Characterization of `rwHittingTime xi β N ω ≤ (k : ℕ∞)`. -/
theorem rwHittingTime_le_iff {Ω : Type*} (xi : ℕ → Ω → ℝ) (β : ℝ) (N k : ℕ) (ω : Ω) :
    rwHittingTime xi β N ω ≤ (k : ℕ∞) ↔
      ∃ n ∈ Finset.Icc 1 k, rwWalk xi n ω ≤ rwHittingThreshold β N := by
  constructor
  · intro hk
    rw [rwHittingTime_def] at hk
    have hlt_top := lt_of_le_of_lt hk (WithTop.coe_lt_top k)
    have hne : {n : ℕ | 1 ≤ n ∧ rwWalk xi n ω ≤ rwHittingThreshold β N}.Nonempty := by
      by_contra hempty
      exact hlt_top.ne (iInf_eq_top.mpr fun n ↦ iInf_eq_top.mpr fun hn ↦
        False.elim (hempty ⟨n, hn⟩))
    have hinf_eq : (⨅ (n : ℕ) (_ : 1 ≤ n ∧ rwWalk xi n ω ≤ rwHittingThreshold β N), (n : ℕ∞)) =
        ((sInf {n : ℕ | 1 ≤ n ∧ rwWalk xi n ω ≤ rwHittingThreshold β N} : ℕ) : ℕ∞) :=
      (ENat.natCast_sInf hne).symm
    rw [hinf_eq, Nat.cast_le] at hk
    have hmem := Nat.sInf_mem hne
    exact ⟨_, Finset.mem_Icc.mpr ⟨hmem.1, hk⟩, hmem.2⟩
  · rintro ⟨n, hn, hwalk⟩
    rw [Finset.mem_Icc] at hn; rw [rwHittingTime_def]
    exact (iInf_le _ n).trans ((iInf_le _ ⟨hn.1, hwalk⟩).trans (by exact_mod_cast hn.2))

/-- Characterization of `rwHittingTime xi β N ω = ⊤`. -/
theorem rwHittingTime_eq_top_iff {Ω : Type*} (xi : ℕ → Ω → ℝ) (β : ℝ) (N : ℕ) (ω : Ω) :
    rwHittingTime xi β N ω = ⊤ ↔ ∀ n : ℕ, 1 ≤ n → rwHittingThreshold β N < rwWalk xi n ω := by
  rw [rwHittingTime_def, iInf_eq_top]
  simp only [iInf_eq_top, ENat.natCast_ne_top, imp_false, not_and, not_le]

/-- Equivalence characterizing `rwHittingTime xi β N ω = (t : ℕ∞)` by first passage at `t`. -/
theorem rwHittingTime_eq_natCast_iff {Ω : Type*} (xi : ℕ → Ω → ℝ) (β : ℝ) (N t : ℕ) (ω : Ω) :
    rwHittingTime xi β N ω = (t : ℕ∞) ↔
      1 ≤ t ∧ rwWalk xi t ω ≤ rwHittingThreshold β N ∧
        ∀ i : ℕ, 1 ≤ i → i < t → rwHittingThreshold β N < rwWalk xi i ω := by
  constructor
  · intro ht
    have ht1 : 1 ≤ t := by
      have hpos := rwHittingTime_pos xi β N ω; rw [ht] at hpos; exact_mod_cast hpos
    obtain ⟨n, hn, hwalk_n⟩ := (rwHittingTime_le_iff xi β N t ω).mp ht.le
    rw [Finset.mem_Icc] at hn
    have htn : t ≤ n := by
      have hle_n : rwHittingTime xi β N ω ≤ (n : ℕ∞) :=
        (rwHittingTime_le_iff xi β N n ω).mpr ⟨n, Finset.mem_Icc.mpr ⟨hn.1, le_rfl⟩, hwalk_n⟩
      rw [ht] at hle_n; exact_mod_cast hle_n
    refine ⟨ht1, le_antisymm hn.2 htn ▸ hwalk_n, fun i hi1 hit ↦ ?_⟩
    by_contra! hle_i
    have hle_t : rwHittingTime xi β N ω ≤ (i : ℕ∞) :=
      (rwHittingTime_le_iff xi β N i ω).mpr ⟨i, Finset.mem_Icc.mpr ⟨hi1, le_rfl⟩, hle_i⟩
    rw [ht] at hle_t
    have : t ≤ i := by exact_mod_cast hle_t
    omega
  · rintro ⟨ht1, hwalk_t, hgt⟩
    refine le_antisymm ((rwHittingTime_le_iff xi β N t ω).mpr
      ⟨t, Finset.mem_Icc.mpr ⟨ht1, le_rfl⟩, hwalk_t⟩) ?_
    rw [rwHittingTime_def]
    refine le_iInf fun n ↦ le_iInf fun hn ↦ ?_
    by_contra! hlt
    exact absurd hn.2 (not_le_of_gt (hgt n hn.1 (by exact_mod_cast hlt)))

/-- Specification of `rwHittingTime xi β N ω = (t : ℕ∞)`: `1 ≤ t`, the walk is at or below the
threshold at `t`, and strictly above the threshold at every step `1 ≤ i < t`. -/
theorem rwHittingTime_eq_natCast_spec {Ω : Type*} {xi : ℕ → Ω → ℝ} {β : ℝ} {N t : ℕ} {ω : Ω}
    (ht : rwHittingTime xi β N ω = (t : ℕ∞)) :
    1 ≤ t ∧ rwWalk xi t ω ≤ rwHittingThreshold β N ∧
      ∀ i : ℕ, 1 ≤ i → i < t → rwHittingThreshold β N < rwWalk xi i ω :=
  (rwHittingTime_eq_natCast_iff xi β N t ω).mp ht

/-- When `1 < β`, `3 ≤ N`, and `rwHittingTime xi β N ω = (t : ℕ∞)`, we have
`rwWalk xi t ω ≤ rwWalk xi i ω` for all `i ≤ t`. -/
theorem rwWalk_hittingTime_le_of_eq {Ω : Type*} {xi : ℕ → Ω → ℝ} {β : ℝ} {N t : ℕ} {ω : Ω}
    (hβ : 1 < β) (hN : 3 ≤ N) (ht : rwHittingTime xi β N ω = (t : ℕ∞)) {i : ℕ} (hi : i ≤ t) :
    rwWalk xi t ω ≤ rwWalk xi i ω := by
  obtain ⟨_, hwalk_t, hgt⟩ := rwHittingTime_eq_natCast_spec ht
  rcases eq_or_lt_of_le hi with rfl | hit
  · exact le_rfl
  · rcases Nat.eq_zero_or_pos i with rfl | hi1
    · rw [rwWalk_zero]; exact hwalk_t.trans (rwHittingThreshold_neg hβ hN).le
    · exact hwalk_t.trans (hgt i hi1 hit).le

/-- When `1 < β`, `3 ≤ N`, and `rwHittingTime xi β N ω < ⊤`, we have
`rwWalk xi ((rwHittingTime xi β N ω).toNat) ω ≤ rwWalk xi i ω` for all
`i ≤ (rwHittingTime xi β N ω).toNat`. -/
theorem rwWalk_toNat_rwHittingTime_le {Ω : Type*} {xi : ℕ → Ω → ℝ} {β : ℝ} {N : ℕ} {ω : Ω}
    (hβ : 1 < β) (hN : 3 ≤ N) (hlt : rwHittingTime xi β N ω < ⊤)
    {i : ℕ} (hi : i ≤ (rwHittingTime xi β N ω).toNat) :
    rwWalk xi (rwHittingTime xi β N ω).toNat ω ≤ rwWalk xi i ω :=
  rwWalk_hittingTime_le_of_eq hβ hN (ENat.natCast_toNat hlt.ne).symm hi

/-- Lower bound on the stopped walk at a finite hitting time: if `1 < β`, `3 ≤ N`, and
`rwHittingTime xi β N ω = (t : ℕ∞)`, then
`rwHittingThreshold β N + xi (t - 1) ω < rwWalk xi t ω`. -/
theorem rwHittingTime_lower_bound_of_eq {Ω : Type*} {xi : ℕ → Ω → ℝ} {β : ℝ} {N t : ℕ} {ω : Ω}
    (hβ : 1 < β) (hN : 3 ≤ N) (ht : rwHittingTime xi β N ω = (t : ℕ∞)) :
    rwHittingThreshold β N + xi (t - 1) ω < rwWalk xi t ω := by
  obtain ⟨ht1, _, hgt⟩ := rwHittingTime_eq_natCast_spec ht
  have hneg : rwHittingThreshold β N < 0 := rwHittingThreshold_neg hβ hN
  have hsucc : rwWalk xi t ω = rwWalk xi (t - 1) ω + xi (t - 1) ω := by
    conv_lhs => rw [← Nat.sub_add_cancel ht1, rwWalk_succ]
  rw [hsucc]
  by_cases ht_eq : t = 1
  · subst ht_eq; simp only [Nat.sub_self, rwWalk_zero, zero_add]; linarith
  · linarith [hgt (t - 1) (by omega) (by omega)]

/-- Finite-hitting-time lower bound in `.toNat` form: if `1 < β`, `3 ≤ N`, and
`rwHittingTime xi β N ω < ⊤`, then
`rwHittingThreshold β N + xi ((rwHittingTime xi β N ω).toNat - 1) ω <
  rwWalk xi ((rwHittingTime xi β N ω).toNat) ω`. -/
theorem rwHittingTime_lower_bound_of_lt_top {Ω : Type*} {xi : ℕ → Ω → ℝ} {β : ℝ} {N : ℕ} {ω : Ω}
    (hβ : 1 < β) (hN : 3 ≤ N) (hlt : rwHittingTime xi β N ω < ⊤) :
    rwHittingThreshold β N + xi ((rwHittingTime xi β N ω).toNat - 1) ω <
      rwWalk xi (rwHittingTime xi β N ω).toNat ω :=
  rwHittingTime_lower_bound_of_eq hβ hN (ENat.natCast_toNat hlt.ne).symm

/-- Equivalence between `rwHittingTime ≤ k` and the running minimum `inf'_{i ≤ k} rwWalk xi i ω`
reaching `rwHittingThreshold β N`, whenever `1 < β` and `3 ≤ N`. -/
theorem rwHittingTime_le_iff_inf'_range {Ω : Type*} {xi : ℕ → Ω → ℝ} {β : ℝ} {N k : ℕ} {ω : Ω}
    (hβ : 1 < β) (hN : 3 ≤ N) :
    rwHittingTime xi β N ω ≤ (k : ℕ∞) ↔
      (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one (fun i ↦ rwWalk xi i ω) ≤
        rwHittingThreshold β N := by
  rw [rwHittingTime_le_iff, Finset.inf'_le_iff]
  have hneg : rwHittingThreshold β N < 0 := rwHittingThreshold_neg hβ hN
  constructor
  · rintro ⟨n, hn, hwalk⟩
    exact ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2), hwalk⟩
  · rintro ⟨i, hi, hwalk⟩
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · rw [rwWalk_zero] at hwalk; exact absurd hwalk (not_le_of_gt hneg)
    · exact ⟨i, Finset.mem_Icc.mpr ⟨hi1, hi⟩, hwalk⟩

/-- Measurability of `rwHittingTime xi β N` whenever every `xi n` is measurable. -/
theorem rwHittingTime_measurable {Ω : Type*} [MeasurableSpace Ω] {xi : ℕ → Ω → ℝ}
    (h_meas : ∀ n : ℕ, Measurable (xi n)) (β : ℝ) (N : ℕ) :
    Measurable (rwHittingTime xi β N) := by
  have hwalk : ∀ n : ℕ, Measurable (rwWalk xi n) := fun n ↦ rwWalk_measurable h_meas n
  have hle : ∀ k : ℕ, MeasurableSet {ω | rwHittingTime xi β N ω ≤ (k : ℕ∞)} := fun k ↦ by
    have heq : {ω | rwHittingTime xi β N ω ≤ (k : ℕ∞)} =
        ⋃ n ∈ Finset.Icc 1 k, {ω | rwWalk xi n ω ≤ rwHittingThreshold β N} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, exists_prop,
        rwHittingTime_le_iff]
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun n _ ↦ measurableSet_le (hwalk n) measurable_const
  intro s _
  rw [show s = ⋃ a ∈ s, ({a} : Set ℕ∞) by ext x; simp, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun a _ ↦ ?_
  by_cases ha : a = ⊤
  · subst ha
    have heq : rwHittingTime xi β N ⁻¹' {⊤} =
        (⋃ k : ℕ, {ω | rwHittingTime xi β N ω ≤ (k : ℕ∞)})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq, not_exists]
      refine ⟨fun h k ↦ by simp [h], fun h ↦ by_contra fun hne ↦ ?_⟩
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
      exact h k hk.symm.le
    rw [heq]; exact (MeasurableSet.iUnion hle).compl
  · obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    cases k with
    | zero =>
      have heq : rwHittingTime xi β N ⁻¹' {((0 : ℕ) : ℕ∞)} = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro h0
        have hpos := rwHittingTime_pos xi β N ω; rw [h0] at hpos; exact absurd hpos (by decide)
      rw [heq]; exact MeasurableSet.empty
    | succ k =>
      have heq : rwHittingTime xi β N ⁻¹' {((k + 1 : ℕ) : ℕ∞)} =
          {ω | rwHittingTime xi β N ω ≤ ((k + 1 : ℕ) : ℕ∞)} \
            {ω | rwHittingTime xi β N ω ≤ (k : ℕ∞)} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨h.le, by rw [h]; exact_mod_cast Nat.not_succ_le_self k⟩,
          fun ⟨h1, h2⟩ ↦ le_antisymm h1 ((ENat.add_one_le_iff (by simp)).mpr (not_le.mp h2))⟩
      rw [heq]; exact (hle (k + 1)).diff (hle k)

/-- Measurability of `(rwHittingTime xi β N ·).toNat` whenever every `xi n` is measurable. -/
theorem rwHittingTime_toNat_measurable {Ω : Type*} [MeasurableSpace Ω] {xi : ℕ → Ω → ℝ}
    (h_meas : ∀ n : ℕ, Measurable (xi n)) (β : ℝ) (N : ℕ) :
    Measurable (fun ω ↦ (rwHittingTime xi β N ω).toNat) := by
  have hhit := rwHittingTime_measurable h_meas β N
  refine measurable_to_countable' fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk
    have hpre : (fun ω ↦ (rwHittingTime xi β N ω).toNat) ⁻¹' {0} =
        rwHittingTime xi β N ⁻¹' {⊤} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun h0 ↦ by_contra fun hne ↦ ?_, fun htop ↦ by simp [htop]⟩
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
      have hpos := rwHittingTime_pos xi β N ω
      rw [← hm, ENat.toNat_natCast] at h0; rw [← hm, h0] at hpos
      exact absurd hpos (by decide)
    rw [hpre]; exact hhit (MeasurableSet.singleton ⊤)
  · have hpre : (fun ω ↦ (rwHittingTime xi β N ω).toNat) ⁻¹' {k} =
        rwHittingTime xi β N ⁻¹' {(k : ℕ∞)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun hto ↦ ?_, fun h ↦ by rw [h, ENat.toNat_natCast]⟩
      have hne : rwHittingTime xi β N ω ≠ ⊤ := fun htop ↦ by
        rw [htop, ENat.toNat_top] at hto; exact hk hto.symm
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← hm, ENat.toNat_natCast] at hto; rw [← hm, hto]
    rw [hpre]; exact hhit (MeasurableSet.singleton (k : ℕ∞))

/-- Measurability of `rwScaledHittingTime xi β N` whenever every `xi n` is measurable. -/
theorem rwScaledHittingTime_measurable {Ω : Type*} [MeasurableSpace Ω] {xi : ℕ → Ω → ℝ}
    (h_meas : ∀ n : ℕ, Measurable (xi n)) (β : ℝ) (N : ℕ) :
    Measurable (rwScaledHittingTime xi β N) := by
  rw [rwScaledHittingTime_def]
  exact ((measurable_from_top.comp (rwHittingTime_toNat_measurable h_meas β N)).div_const _)

end HittingTimeAPI

/-! ### `L²` Integrability, Almost-Sure Finiteness, and Scaled Hitting-Time Convergence -/

section HittingAsymptotics

private theorem measurable_finset_inf'_real {Ω ι : Type*} [MeasurableSpace Ω] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.inf' hs fun i ↦ f i ω) := by
  rw [show (fun ω ↦ s.inf' hs fun i ↦ f i ω) = s.inf' hs f by ext ω; simp]
  exact Finset.inf'_induction hs (p := fun g : Ω → ℝ ↦ Measurable g) f
    (fun _ hg₁ _ hg₂ ↦ hg₁.inf hg₂) hf

/-- On a finite measure space, finite `(1 + β)`-th absolute moment (`1 ≤ β`) implies `MemLp X 2 P`,
via `|x| ^ 2 ≤ 1 + |x| ^ (1 + β)`. -/
theorem memLp_two_of_integrable_abs_rpow_one_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {β : ℝ} (hβ : 1 ≤ β)
    (h_meas : AEMeasurable X P) (h_int : Integrable (fun ω ↦ |X ω| ^ (1 + β)) P) :
    MemLp X 2 P := by
  refine (memLp_two_iff_integrable_sq h_meas.aestronglyMeasurable).mpr ?_
  refine ((integrable_const (1 : ℝ)).add h_int).mono' (h_meas.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg (X ω))]; simp only [Pi.add_apply]
  rcases le_total |X ω| 1 with hle1 | hge1
  · have hsq_le : X ω ^ 2 ≤ 1 := by
      rw [← sq_abs, sq]
      linarith [mul_le_mul hle1 hle1 (abs_nonneg (X ω)) zero_le_one]
    linarith [Real.rpow_nonneg (abs_nonneg (X ω)) (1 + β)]
  · have hpow : |X ω| ^ (2 : ℝ) ≤ |X ω| ^ (1 + β) :=
      Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
    rw [← sq_abs, ← Real.rpow_two]; linarith

private theorem const_mul_finset_inf'_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    s.inf' hs (fun i ↦ c * f i) = c * s.inf' hs f := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [Finset.inf'_const]
  · refine le_antisymm ((inv_mul_le_iff₀ hc_pos).mp (Finset.le_inf' hs _ fun i hi ↦
      (inv_mul_le_iff₀ hc_pos).mpr (Finset.inf'_le (fun j ↦ c * f j) hi)))
      (Finset.le_inf' hs _ fun i hi ↦ mul_le_mul_of_nonneg_left (Finset.inf'_le f hi) hc)

private theorem tendsto_stdInfWalk
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {xi : ℕ → Ω → ℝ} (h_indep : iIndepFun xi P)
    (h_ident : ∀ n : ℕ, IdentDistrib (xi n) (xi 0) P P) (h_L2 : MemLp (xi 0) 2 P)
    (h_mean : ∫ ω, xi 0 ω ∂P = 0) (h_var : 0 < Var[xi 0; P]) :
    let σ := √(Var[xi 0; P])
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦ ⟨P.map (fun ω ↦ (σ * √(n : ℝ))⁻¹ *
        (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun i ↦ rwWalk xi i ω)),
        inferInstance⟩)
      atTop (𝓝 (stdWienerMeasure.map ContinuousMap.infVal)) := by
  intro σ
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr h_var
  let Xstd : ℕ → Ω → ℝ := fun k ω ↦ σ⁻¹ * xi k ω
  have hX_indep : iIndepFun Xstd P :=
    h_indep.comp (fun _ x ↦ σ⁻¹ * x) fun _ ↦ measurable_const_mul _
  have hX_ident : ∀ k : ℕ, IdentDistrib (Xstd k) (Xstd 0) P P := fun k ↦
    (h_ident k).comp (measurable_const_mul σ⁻¹)
  have hX_mean : P[Xstd 0] = 0 := by dsimp only [Xstd]; rw [integral_const_mul, h_mean, mul_zero]
  have hX_var : Var[Xstd 0; P] = ((1 : ℝ≥0) : ℝ) := by
    dsimp only [Xstd]
    rw [variance_const_mul, inv_pow, Real.sq_sqrt h_var.le, inv_mul_cancel₀ h_var.ne',
      NNReal.coe_one]
  refine (tendsto_inf'_sum_range_wienerMeasure hX_indep hX_ident (h_L2.const_mul σ⁻¹)
    hX_mean hX_var).congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  dsimp only [ProbabilityMeasure.coe_mk]
  congr 1; ext ω
  have hfun : (fun i ↦ ∑ j ∈ Finset.range i, Xstd j ω) = fun i ↦ σ⁻¹ * rwWalk xi i ω := by
    ext i; simp only [Xstd, ← Finset.mul_sum, rwWalk_def]
  rw [hfun, const_mul_finset_inf'_eq Finset.nonempty_range_add_one _ (inv_nonneg.mpr hσ_pos.le),
    ← mul_assoc, ← mul_inv, mul_comm (√(n : ℝ)) σ]

private theorem measureReal_inf'_mul_eq_cdf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {xi : ℕ → Ω → ℝ} (h_meas : ∀ n : ℕ, Measurable (xi n)) (c : ℝ) (n : ℕ) (x : ℝ) :
    P.real {ω | c⁻¹ * (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one
        (fun i ↦ rwWalk xi i ω) ≤ x} =
      cdf (P.map fun ω ↦ c⁻¹ * (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one
        (fun i ↦ rwWalk xi i ω)) x := by
  have hY_meas : Measurable (fun ω ↦ c⁻¹ *
      (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun i ↦ rwWalk xi i ω)) :=
    measurable_const.mul (measurable_finset_inf'_real Finset.nonempty_range_add_one
      fun i _ ↦ rwWalk_measurable h_meas i)
  exact (Measure.cdf_map P _ hY_meas.aemeasurable x).symm

/-- For every `N : ℕ`, the random walk hitting time `rwHittingTime xi β N` is almost surely
finite. -/
theorem ae_rwHittingTime_lt_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {xi : ℕ → Ω → ℝ} (h_indep : iIndepFun xi P) (h_meas : ∀ n : ℕ, Measurable (xi n))
    (h_ident : ∀ n : ℕ, IdentDistrib (xi n) (xi 0) P P) (h_L2 : MemLp (xi 0) 2 P)
    (h_mean : ∫ ω, xi 0 ω ∂P = 0) (h_var : 0 < Var[xi 0; P]) (β : ℝ) (N : ℕ) :
    ∀ᵐ ω ∂P, rwHittingTime xi β N ω < ⊤ := by
  let v : ℝ≥0 := ⟨Var[xi 0; P], variance_nonneg _ _⟩
  have hv_pos : 0 < v := NNReal.coe_pos.mp h_var
  let Y : ℕ → Ω → ℝ := fun m ω ↦
    (√(m : ℝ))⁻¹ * (Finset.range (m + 1)).inf' Finset.nonempty_range_add_one
      (fun i ↦ ∑ j ∈ Finset.range i, xi j ω)
  have hY_meas : ∀ m : ℕ, Measurable (Y m) := fun m ↦
    measurable_const.mul (measurable_finset_inf'_real Finset.nonempty_range_add_one
      fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ h_meas j)
  let μv : ProbabilityMeasure ℝ := (wienerMeasure v).map ContinuousMap.infVal
  have _ : NullSingletonClass (μv : Measure ℝ) := nullSingletonClass_map_infVal_wienerMeasure hv_pos
  have htend_cdf : ∀ t : ℝ, Tendsto (fun m : ℕ ↦ cdf (P.map (Y m)) t) atTop
      (𝓝 (cdf ((wienerMeasure v : Measure C(unitInterval, ℝ)).map ContinuousMap.infVal) t)) :=
    (MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_cdf
      (μs := fun m : ℕ ↦ ⟨P.map (Y m), inferInstance⟩) (μ := μv)).mp
      (tendsto_inf'_sum_range_wienerMeasure h_indep h_ident h_L2 h_mean (v := v) rfl)
  let A : Set Ω := {ω | rwHittingTime xi β N ω = ⊤}
  let C : ℝ := min (rwHittingThreshold β N) (-1)
  have hC_neg : C < 0 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hA_bound : ∀ {t : ℝ}, t < 0 →
      P.real A ≤ 1 - TauCeti.Real.erfc (-t / √(2 * (v : ℝ))) := fun {t} ht ↦ by
    have htend_C : Tendsto (fun m : ℕ ↦ (√(m : ℝ))⁻¹ * C) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ ↦ (√(m : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa only [zero_mul] using h0.mul_const C
    have hev_m : ∀ᶠ m : ℕ in atTop, P.real A ≤ 1 - cdf (P.map (Y m)) t := by
      filter_upwards [(tendsto_order.1 htend_C).1 (t / 2) (by linarith),
        Filter.Ici_mem_atTop 1] with m hmC hm1
      have hm_pos : (0 : ℝ) < √(m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm1)
      have hsub : A ⊆ {ω | Y m ω ≤ t}ᶜ := fun ω hω ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
        have hinf_gt : C < (Finset.range (m + 1)).inf' Finset.nonempty_range_add_one
            (fun i ↦ ∑ j ∈ Finset.range i, xi j ω) := by
          rw [Finset.lt_inf'_iff]; intro i _; rw [← rwWalk_def]
          rcases Nat.eq_zero_or_pos i with rfl | hi_pos
          · rw [rwWalk_zero]; exact hC_neg
          · exact (min_le_left _ _).trans_lt ((rwHittingTime_eq_top_iff xi β N ω).mp hω i hi_pos)
        linarith [mul_lt_mul_of_pos_left hinf_gt (inv_pos.mpr hm_pos)]
      calc
        P.real A ≤ P.real {ω | Y m ω ≤ t}ᶜ := measureReal_mono hsub
        _ = 1 - P.real {ω | Y m ω ≤ t} :=
            probReal_compl_eq_one_sub (measurableSet_le (hY_meas m) measurable_const)
        _ = 1 - cdf (P.map (Y m)) t := by
            rw [Measure.cdf_map P (Y m) (hY_meas m).aemeasurable t]; rfl
    have hlim_le := ge_of_tendsto (tendsto_const_nhds.sub (htend_cdf t)) hev_m
    rwa [cdf_map_infVal_wienerMeasure hv_pos t,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)] at hlim_le
  have htend_erfc : Tendsto (fun k : ℕ ↦ 1 - TauCeti.Real.erfc
      (-(-(1 / ((k : ℝ) + 1))) / √(2 * (v : ℝ)))) atTop (𝓝 0) := by
    have hk_zero : Tendsto (fun k : ℕ ↦ -(-(1 / ((k : ℝ) + 1))) / √(2 * (v : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg.neg).div_const _
    have hcomp : Tendsto (fun k : ℕ ↦ TauCeti.Real.erfc
        (-(-(1 / ((k : ℝ) + 1))) / √(2 * (v : ℝ)))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, TauCeti.Real.erfc_zero] using
        (TauCeti.Real.continuous_erfc.tendsto 0).comp hk_zero
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hcomp
  have hPA_le : P.real A ≤ 0 := ge_of_tendsto htend_erfc (Eventually.of_forall fun k ↦
    hA_bound (neg_lt_zero.mpr (by positivity : 0 < 1 / ((k : ℝ) + 1))))
  rw [ae_iff, show {ω | ¬ rwHittingTime xi β N ω < ⊤} = A by
    ext ω; simp only [Set.mem_ofPred_eq, not_lt, top_le_iff, A]]
  exact (measureReal_eq_zero_iff (measure_ne_top P A)).mp (le_antisymm hPA_le measureReal_nonneg)

private theorem tendsto_natCast_floor_mul_log_sq {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ ↦ ⌊x * (Real.log N) ^ 2⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop hx)

private theorem tendsto_floor_mul_log_sq_div_log_sq {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ ↦ (⌊x * (Real.log N) ^ 2⌋₊ : ℝ) / (Real.log N) ^ 2) atTop (𝓝 x) := by
  have hsq : Tendsto (fun N : ℕ ↦ (Real.log N) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hinv_zero : Tendsto (fun N : ℕ ↦ ((Real.log N) ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsq
  have hinv : Tendsto (fun N : ℕ ↦ x - ((Real.log N) ^ 2)⁻¹) atTop (𝓝 x) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.Ici_mem_atTop 2] with N hN2
    have hsq_pos : 0 < (Real.log N) ^ 2 :=
      sq_pos_of_pos (Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hN2))
    rw [sub_le_iff_le_add, inv_eq_one_div, ← add_div, le_div_iff₀ hsq_pos]
    exact (Nat.lt_floor_add_one (x * (Real.log N) ^ 2)).le
  · filter_upwards [Filter.Ici_mem_atTop 2] with N hN2
    have hsq_pos : 0 < (Real.log N) ^ 2 :=
      sq_pos_of_pos (Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hN2))
    exact (div_le_iff₀ hsq_pos).mpr (Nat.floor_le (mul_nonneg hx.le hsq_pos.le))

private theorem tendsto_rwHittingThreshold_div_sqrt_floor {β x σ : ℝ}
    (hβ : 1 < β) (hx : 0 < x) (hσ : 0 < σ) :
    Tendsto (fun N : ℕ ↦ rwHittingThreshold β N / (σ * √(⌊x * (Real.log N) ^ 2⌋₊ : ℝ)))
      atTop (𝓝 (-(σ * √x)⁻¹)) := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun N : ℕ ↦ rwHittingThreshold β N / Real.log N) atTop (𝓝 (-1)) := by
    have hexp_pos : 0 < 1 - 2 / (1 + β) := by
      have : 2 / (1 + β) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    have hrpow_zero : Tendsto (fun N : ℕ ↦ (Real.log N) ^ (2 / (1 + β) - 1)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop hexp_pos).comp hlog).congr fun N ↦ by
        simp only [Function.comp_apply, neg_sub]
    have hlim : Tendsto (fun N : ℕ ↦ (Real.log N) ^ (2 / (1 + β) - 1) - 1) atTop (𝓝 (-1)) := by
      simpa only [zero_sub] using hrpow_zero.sub tendsto_const_nhds
    refine hlim.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop 2] with N hN2
    have hlog_pos : 0 < Real.log N :=
      Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hN2)
    rw [rwHittingThreshold_def, sub_div, div_self hlog_pos.ne', Real.rpow_sub hlog_pos,
      Real.rpow_one]
  have hden : Tendsto (fun N : ℕ ↦
      σ * √((⌊x * (Real.log N) ^ 2⌋₊ : ℝ) / (Real.log N) ^ 2)) atTop (𝓝 (σ * √x)) :=
    tendsto_const_nhds.mul
      ((Real.continuous_sqrt.tendsto x).comp (tendsto_floor_mul_log_sq_div_log_sq hx))
  have hdiv : Tendsto (fun N : ℕ ↦
      (rwHittingThreshold β N / Real.log N) /
        (σ * √((⌊x * (Real.log N) ^ 2⌋₊ : ℝ) / (Real.log N) ^ 2)))
      atTop (𝓝 ((-1 : ℝ) / (σ * √x))) :=
    hnum.div hden (mul_pos hσ (Real.sqrt_pos.mpr hx)).ne'
  rw [show (-1 : ℝ) / (σ * √x) = -(σ * √x)⁻¹ by ring] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop 2] with N hN2
  have hlog_pos : 0 < Real.log N :=
    Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hN2)
  rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hlog_pos.le]; field_simp

private theorem tendsto_cdf_of_tendsto_eval
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} {ν : ProbabilityMeasure ℝ} [NullSingletonClass (ν : Measure ℝ)]
    (h_weak : Tendsto (β := ProbabilityMeasure ℝ) (fun n ↦ ⟨P.map (Y n), inferInstance⟩)
      atTop (𝓝 ν))
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {a : ℕ → ℝ} {c : ℝ}
    (ha : Tendsto a atTop (𝓝 c)) :
    Tendsto (fun N : ℕ ↦ cdf (P.map (Y (k N))) (a N)) atTop (𝓝 (cdf (ν : Measure ℝ) c)) := by
  have htend_cdf : ∀ y : ℝ,
      Tendsto (fun N : ℕ ↦ cdf (P.map (Y (k N))) y) atTop (𝓝 (cdf (ν : Measure ℝ) y)) :=
    fun y ↦ ((MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_cdf.mp h_weak) y).comp hk
  have hcont : Continuous (cdf (ν : Measure ℝ)) := Measure.continuous_cdf_of_noAtoms (ν : Measure ℝ)
  refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
  obtain ⟨ε, hε_pos, hε⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := c)) (δ / 2) (half_pos hδ)
  have h_hi : cdf (ν : Measure ℝ) (c + ε / 2) < cdf (ν : Measure ℝ) c + δ := by
    have := hε (x := c + ε / 2) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε_pos)]; linarith)
    rw [Real.dist_eq, abs_sub_lt_iff] at this; linarith
  have h_lo : cdf (ν : Measure ℝ) c - δ < cdf (ν : Measure ℝ) (c - ε / 2) := by
    have := hε (x := c - ε / 2) (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε_pos)]; linarith)
    rw [Real.dist_eq, abs_sub_lt_iff] at this; linarith
  filter_upwards [(tendsto_order.1 ha).1 (c - ε / 2) (by linarith),
    (tendsto_order.1 ha).2 (c + ε / 2) (by linarith),
    (tendsto_order.1 (htend_cdf (c - ε / 2))).1 (cdf (ν : Measure ℝ) c - δ) h_lo,
    (tendsto_order.1 (htend_cdf (c + ε / 2))).2 (cdf (ν : Measure ℝ) c + δ) h_hi] with
    N hlo hhi hcdf_lo hcdf_hi
  have hmono : Monotone (cdf (P.map (Y (k N)))) := ProbabilityTheory.monotone_cdf _
  have hle1 : cdf (P.map (Y (k N))) (c - ε / 2) ≤ cdf (P.map (Y (k N))) (a N) := hmono hlo.le
  have hle2 : cdf (P.map (Y (k N))) (a N) ≤ cdf (P.map (Y (k N))) (c + ε / 2) := hmono hhi.le
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- Asymptotic hitting-time distribution in `ENat` floor form: for every `x : ℝ`,
`P.real {ω | rwHittingTime xi β N ω ≤ ⌊x * (Real.log N) ^ 2⌋₊} →
  cdf (levyMeasure 0 (Var[xi 0; P])⁻¹) x` as `N → ∞`. -/
theorem tendsto_measureReal_rwHittingTime_le_natCast_floor_cdf_levy
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {xi : ℕ → Ω → ℝ} (h_indep : iIndepFun xi P) (h_meas : ∀ n : ℕ, Measurable (xi n))
    (h_ident : ∀ n : ℕ, IdentDistrib (xi n) (xi 0) P P) (h_L2 : MemLp (xi 0) 2 P)
    (h_mean : ∫ ω, xi 0 ω ∂P = 0) (h_var : 0 < Var[xi 0; P])
    {β : ℝ} (hβ : 1 < β) (x : ℝ) :
    Tendsto (fun N : ℕ ↦
        P.real {ω | rwHittingTime xi β N ω ≤ (⌊x * (Real.log N) ^ 2⌋₊ : ℕ∞)})
      atTop (𝓝 (cdf (TauCeti.Probability.levyMeasure 0 (Var[xi 0; P])⁻¹) x)) := by
  rcases le_or_gt x 0 with hx | hx
  · rw [TauCeti.Probability.cdf_levyMeasure_eq (inv_pos.mpr h_var) 0 x,
      ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    refine tendsto_const_nhds.congr fun N ↦ ?_
    have hfl : ⌊x * (Real.log N) ^ 2⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hx (sq_nonneg _))
        zero_lt_one)
    rw [show {ω | rwHittingTime xi β N ω ≤ (⌊x * (Real.log N) ^ 2⌋₊ : ℕ∞)} = ∅ by
      ext ω
      simp only [hfl, Nat.cast_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact zero_lt_rwHittingTime xi β N ω, measureReal_empty]
  · let σ := √(Var[xi 0; P])
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr h_var
    let k : ℕ → ℕ := fun N ↦ ⌊x * (Real.log N) ^ 2⌋₊
    let a : ℕ → ℝ := fun N ↦ rwHittingThreshold β N / (σ * √(k N : ℝ))
    let Y : ℕ → Ω → ℝ := fun n ω ↦
      (σ * √(n : ℝ))⁻¹ * (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one
        (fun i ↦ rwWalk xi i ω)
    have hk_top : Tendsto k atTop atTop := tendsto_natCast_floor_mul_log_sq hx
    let μstd : ProbabilityMeasure ℝ := stdWienerMeasure.map ContinuousMap.infVal
    have _ : NullSingletonClass (μstd : Measure ℝ) :=
      nullSingletonClass_map_infVal_wienerMeasure zero_lt_one
    have htend_eval := tendsto_cdf_of_tendsto_eval (ν := μstd)
      (tendsto_stdInfWalk h_indep h_ident h_L2 h_mean h_var) hk_top
      (tendsto_rwHittingThreshold_div_sqrt_floor hβ hx hσ_pos)
    have h_cdf_eq : cdf (μstd : Measure ℝ) (-(σ * √x)⁻¹) =
        cdf (TauCeti.Probability.levyMeasure 0 (Var[xi 0; P])⁻¹) x := by
      change cdf ((stdWienerMeasure : Measure C(unitInterval, ℝ)).map ContinuousMap.infVal)
        (-(σ * √x)⁻¹) = _
      rw [← Real.sq_sqrt h_var.le]
      exact cdf_map_infVal_stdWienerMeasure_neg_inv_sqrt hσ_pos hx
    rw [h_cdf_eq] at htend_eval
    refine htend_eval.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop 3, hk_top (Filter.Ici_mem_atTop 1)] with N hN3 hk1
    have hscale_pos : 0 < σ * √(k N : ℝ) :=
      mul_pos hσ_pos (Real.sqrt_pos.mpr (by exact_mod_cast hk1))
    have hset_eq : {ω | rwHittingTime xi β N ω ≤ (k N : ℕ∞)} = {ω | Y (k N) ω ≤ a N} := by
      ext ω
      simp only [Set.mem_ofPred_eq, rwHittingTime_le_iff_inf'_range hβ hN3, Y, a]
      rw [← div_eq_inv_mul, div_le_div_iff_of_pos_right hscale_pos]
    rw [hset_eq, measureReal_inf'_mul_eq_cdf h_meas (σ * √(k N : ℝ)) (k N) (a N)]

/-- Pointwise CDF convergence of the normalized hitting time to the Lévy distribution: for every
`x : ℝ`, `P.real {ω | ((rwHittingTime xi β N ω).toNat : ℝ) ≤ x * (Real.log N) ^ 2} →
  cdf (levyMeasure 0 (Var[xi 0; P])⁻¹) x` as `N → ∞`. -/
theorem tendsto_measureReal_rwHittingTime_le_cdf_levy
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {xi : ℕ → Ω → ℝ} (h_indep : iIndepFun xi P) (h_meas : ∀ n : ℕ, Measurable (xi n))
    (h_ident : ∀ n : ℕ, IdentDistrib (xi n) (xi 0) P P) (h_L2 : MemLp (xi 0) 2 P)
    (h_mean : ∫ ω, xi 0 ω ∂P = 0) (h_var : 0 < Var[xi 0; P])
    {β : ℝ} (hβ : 1 < β) (x : ℝ) :
    Tendsto (fun N : ℕ ↦
        P.real {ω | ((rwHittingTime xi β N ω).toNat : ℝ) ≤ x * (Real.log N) ^ 2})
      atTop (𝓝 (cdf (TauCeti.Probability.levyMeasure 0 (Var[xi 0; P])⁻¹) x)) := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [TauCeti.Probability.cdf_levyMeasure_eq (inv_pos.mpr h_var) 0 x,
      ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop 2] with N hN2
    have hneg : x * (Real.log N) ^ 2 < 0 := mul_neg_of_neg_of_pos hx
      (sq_pos_of_pos (Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hN2)))
    rw [show {ω | ((rwHittingTime xi β N ω).toNat : ℝ) ≤ x * (Real.log N) ^ 2} = ∅ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hneg (Nat.cast_nonneg _), measureReal_empty]
  · refine (tendsto_measureReal_rwHittingTime_le_natCast_floor_cdf_levy h_indep h_meas h_ident
      h_L2 h_mean h_var hβ x).congr fun N ↦ ?_
    refine measureReal_congr ((ae_rwHittingTime_lt_top h_indep h_meas h_ident h_L2 h_mean h_var
      β N).mono fun ω hω ↦ ?_)
    simp only [Set.mem_ofPred_eq, ← Nat.le_floor_iff (mul_nonneg hx (sq_nonneg _))]
    have hcast : ((rwHittingTime xi β N ω).toNat : ℕ∞) = rwHittingTime xi β N ω :=
      ENat.natCast_toNat hω.ne
    conv_lhs => rw [← hcast, Nat.cast_le]

/-- Weak convergence of the laws of `rwScaledHittingTime xi β N` in `ProbabilityMeasure ℝ` to
`TauCeti.Probability.levyMeasure 0 (Var[xi 0; P])⁻¹`. -/
theorem tendsto_rwScaledHittingTime_levyMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {xi : ℕ → Ω → ℝ} (h_indep : iIndepFun xi P) (h_meas : ∀ n : ℕ, Measurable (xi n))
    (h_ident : ∀ n : ℕ, IdentDistrib (xi n) (xi 0) P P) (h_L2 : MemLp (xi 0) 2 P)
    (h_mean : ∫ ω, xi 0 ω ∂P = 0) (h_var : 0 < Var[xi 0; P])
    {β : ℝ} (hβ : 1 < β) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun N : ℕ ↦ ⟨P.map (rwScaledHittingTime xi β N), inferInstance⟩)
      atTop
      (𝓝 ⟨TauCeti.Probability.levyMeasure 0 (Var[xi 0; P])⁻¹,
        TauCeti.Probability.isProbabilityMeasure_levyMeasure (inv_pos.mpr h_var) 0⟩) := by
  let hprob := TauCeti.Probability.isProbabilityMeasure_levyMeasure (inv_pos.mpr h_var) 0
  let μlevy : ProbabilityMeasure ℝ := ⟨TauCeti.Probability.levyMeasure 0 (Var[xi 0; P])⁻¹, hprob⟩
  have _ : NullSingletonClass (μlevy : Measure ℝ) :=
    nullSingletonClass_levyMeasure (inv_pos.mpr h_var)
  rw [MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_cdf
    (μs := fun N : ℕ ↦ ⟨P.map (rwScaledHittingTime xi β N), inferInstance⟩) (μ := μlevy)]
  intro x
  refine (tendsto_measureReal_rwHittingTime_le_cdf_levy h_indep h_meas h_ident h_L2 h_mean
    h_var hβ x).congr' ?_
  filter_upwards [Filter.Ici_mem_atTop 2] with N hN2
  have hsq_pos : 0 < (Real.log N) ^ 2 :=
    sq_pos_of_pos (Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hN2))
  dsimp only [ProbabilityMeasure.coe_mk]
  rw [Measure.cdf_map P (rwScaledHittingTime xi β N)
    (rwScaledHittingTime_measurable h_meas β N).aemeasurable x]
  congr 1; ext ω
  simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, rwScaledHittingTime_apply]
  exact (div_le_iff₀ hsq_pos).symm

end HittingAsymptotics

/-! ### Strong Markov Shift of Future Walk Minima and Extinction Upper-Bound Decay -/

section StrongMarkovShift

/-- Shifted running minimum `min_{i ≤ k} ∑_{j < i} xi (t + j) ω`. -/
def minWalkIncrement {Ω : Type*} (xi : ℕ → Ω → ℝ) (t k : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
    (fun i ↦ ∑ j ∈ Finset.range i, xi (t + j) ω)

/-- Unfolding equality for `minWalkIncrement`. -/
theorem minWalkIncrement_def {Ω : Type*} (xi : ℕ → Ω → ℝ) (t k : ℕ) (ω : Ω) :
    minWalkIncrement xi t k ω =
      (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
        (fun i ↦ ∑ j ∈ Finset.range i, xi (t + j) ω) := by rfl

/-- Expression of `minWalkIncrement` as `min_{i ≤ k} (rwWalk xi (t + i) ω - rwWalk xi t ω)`. -/
theorem minWalkIncrement_eq_inf'_rwWalk_sub {Ω : Type*} (xi : ℕ → Ω → ℝ) (t k : ℕ) (ω : Ω) :
    minWalkIncrement xi t k ω =
      (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
        (fun i ↦ rwWalk xi (t + i) ω - rwWalk xi t ω) := by
  rw [minWalkIncrement_def]
  congr 1; ext i; rw [rwWalk_def, rwWalk_def, Finset.sum_range_add, add_sub_cancel_left]

/-- At `t = 0`, `minWalkIncrement xi 0 k ω` is the unshifted running minimum of `rwWalk`. -/
theorem minWalkIncrement_zero {Ω : Type*} (xi : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    minWalkIncrement xi 0 k ω =
      (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one (fun i ↦ rwWalk xi i ω) := by
  rw [minWalkIncrement_eq_inf'_rwWalk_sub]; simp only [zero_add, rwWalk_zero, sub_zero]

/-- `minWalkIncrement` is always nonpositive (evaluating at `i = 0`). -/
theorem minWalkIncrement_nonpos {Ω : Type*} (xi : ℕ → Ω → ℝ) (t k : ℕ) (ω : Ω) :
    minWalkIncrement xi t k ω ≤ 0 := by
  rw [minWalkIncrement_def]
  exact (Finset.inf'_le (fun i ↦ ∑ j ∈ Finset.range i, xi (t + j) ω)
    (Finset.mem_range.mpr (Nat.zero_lt_succ k))).trans_eq (by simp)

/-- Pointwise bound `minWalkIncrement xi t k ω ≤ rwWalk xi (t + i) ω - rwWalk xi t ω`
for `i ≤ k`. -/
theorem minWalkIncrement_le_sub {Ω : Type*} (xi : ℕ → Ω → ℝ) {t k i : ℕ} (hi : i ≤ k) (ω : Ω) :
    minWalkIncrement xi t k ω ≤ rwWalk xi (t + i) ω - rwWalk xi t ω := by
  rw [minWalkIncrement_eq_inf'_rwWalk_sub]
  exact Finset.inf'_le (fun m ↦ rwWalk xi (t + m) ω - rwWalk xi t ω)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- Measurability of `minWalkIncrement xi t k`. -/
theorem minWalkIncrement_measurable {Ω : Type*} [MeasurableSpace Ω] {xi : ℕ → Ω → ℝ}
    (h_meas : ∀ n : ℕ, Measurable (xi n)) (t k : ℕ) :
    Measurable (minWalkIncrement xi t k) := by
  rw [show minWalkIncrement xi t k = fun ω ↦
      (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
        (fun i ↦ ∑ j ∈ Finset.range i, xi (t + j) ω) from funext (minWalkIncrement_def xi t k)]
  exact measurable_finset_inf'_real Finset.nonempty_range_add_one fun i _ ↦
    Finset.measurable_sum _ fun j _ ↦ h_meas (t + j)

private def prefixSumU {t : ℕ} (u : Set.Iio t → ℝ) (i : ℕ) (hi : i ≤ t) : ℝ :=
  ∑ j ∈ (Finset.range i).attach, u ⟨j.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp j.2) hi⟩

private theorem prefixSumU_measurable {t : ℕ} (i : ℕ) (hi : i ≤ t) :
    Measurable (fun u : Set.Iio t → ℝ ↦ prefixSumU u i hi) :=
  Finset.measurable_sum _ fun j _ ↦
    measurable_pi_apply (⟨j.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp j.2) hi⟩ : Set.Iio t)

private theorem prefixSumU_domRestrict {Ω : Type*} (xi : ℕ → Ω → ℝ) {t i : ℕ}
    (hi : i ≤ t) (ω : Ω) :
    prefixSumU (fun j : Set.Iio t ↦ xi j.1 ω) i hi = rwWalk xi i ω := by
  rw [prefixSumU, rwWalk_def]; exact Finset.sum_attach (Finset.range i) (fun j ↦ xi j ω)

private def hittingPrefixSet (β : ℝ) (N t : ℕ) : Set (Set.Iio t → ℝ) :=
  if t = 0 then ∅
  else {u : Set.Iio t → ℝ | prefixSumU u t le_rfl ≤ rwHittingThreshold β N ∧
    ∀ i : {i : ℕ // 1 ≤ i ∧ i < t}, rwHittingThreshold β N < prefixSumU u i.1 i.2.2.le}

private theorem measurableSet_hittingPrefixSet (β : ℝ) (N t : ℕ) :
    MeasurableSet (hittingPrefixSet β N t) := by
  by_cases ht0 : t = 0
  · rw [hittingPrefixSet, ite_eq_left_iff.mpr fun h ↦ absurd ht0 h]
    exact MeasurableSet.empty
  · rw [hittingPrefixSet, ite_eq_right_iff.mpr fun h ↦ absurd h ht0]
    have h1 : MeasurableSet
        {u : Set.Iio t → ℝ | prefixSumU u t le_rfl ≤ rwHittingThreshold β N} :=
      measurableSet_le (prefixSumU_measurable t le_rfl) measurable_const
    have h2 : MeasurableSet {u : Set.Iio t → ℝ |
        ∀ i : {i : ℕ // 1 ≤ i ∧ i < t}, rwHittingThreshold β N < prefixSumU u i.1 i.2.2.le} := by
      rw [show {u : Set.Iio t → ℝ | ∀ i : {i : ℕ // 1 ≤ i ∧ i < t},
          rwHittingThreshold β N < prefixSumU u i.1 i.2.2.le} =
          ⋂ i : {i : ℕ // 1 ≤ i ∧ i < t},
            {u : Set.Iio t → ℝ | rwHittingThreshold β N < prefixSumU u i.1 i.2.2.le} by
        ext u; simp]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_lt measurable_const (prefixSumU_measurable i.1 i.2.2.le)
    exact h1.inter h2

/-- Prefix measurability of `{ω | rwHittingTime xi β N ω = (t : ℕ∞)}`: the stopping event at time
`t` is measurable with respect to the prefix σ-algebra generated by `(i : Set.Iio t) ↦ xi i.1`. -/
theorem rwHittingTime_eq_iff_prefix {Ω : Type*} (xi : ℕ → Ω → ℝ) (β : ℝ) (N t : ℕ) :
    MeasurableSet[MeasurableSpace.comap (fun ω (i : Set.Iio t) ↦ xi i.1 ω) inferInstance]
        {ω | rwHittingTime xi β N ω = (t : ℕ∞)} ∧
      ∃ S : Set (Set.Iio t → ℝ), MeasurableSet S ∧
        {ω | rwHittingTime xi β N ω = (t : ℕ∞)} =
          (fun ω (i : Set.Iio t) ↦ xi i.1 ω) ⁻¹' S := by
  have hpre : {ω | rwHittingTime xi β N ω = (t : ℕ∞)} =
      (fun ω (i : Set.Iio t) ↦ xi i.1 ω) ⁻¹' hittingPrefixSet β N t := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    by_cases ht0 : t = 0
    · subst ht0
      rw [hittingPrefixSet, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      simp only [Nat.cast_zero, Set.mem_empty_iff_false, iff_false]
      intro h0
      have hpos := rwHittingTime_pos xi β N ω; rw [h0] at hpos; exact absurd hpos (by decide)
    · rw [hittingPrefixSet, ite_eq_right_iff.mpr fun h ↦ absurd h ht0, rwHittingTime_eq_natCast_iff]
      simp only [Set.mem_ofPred_eq, prefixSumU_domRestrict]
      exact ⟨fun ⟨_, hw, hgt⟩ ↦ ⟨hw, fun i ↦ hgt i.1 i.2.1 i.2.2⟩,
        fun ⟨hw, hgt⟩ ↦ ⟨Nat.pos_of_ne_zero ht0, hw, fun i hi1 hit ↦ hgt ⟨i, hi1, hit⟩⟩⟩
  exact ⟨MeasurableSpace.measurableSet_comap.mpr ⟨hittingPrefixSet β N t,
    measurableSet_hittingPrefixSet β N t, hpre.symm⟩, hittingPrefixSet β N t,
    measurableSet_hittingPrefixSet β N t, hpre⟩

/-- Shift invariance in distribution of `minWalkIncrement xi t k`: for i.i.d. `xi`,
`minWalkIncrement xi t k` and `minWalkIncrement xi 0 k` have the same law. -/
theorem identDistrib_minWalkIncrement {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {xi : ℕ → Ω → ℝ} (h_indep : iIndepFun xi P)
    (h_meas : ∀ n : ℕ, Measurable (xi n)) (h_ident : ∀ n : ℕ, IdentDistrib (xi n) (xi 0) P P)
    (t k : ℕ) :
    IdentDistrib (minWalkIncrement xi t k) (minWalkIncrement xi 0 k) P P := by
  refine ⟨(minWalkIncrement_measurable h_meas t k).aemeasurable,
    (minWalkIncrement_measurable h_meas 0 k).aemeasurable, ?_⟩
  let Φ : Ω → (ℕ → ℝ) := fun ω n ↦ xi n ω
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr h_meas
  have hΦ_map : P.map Φ = Measure.infinitePi (fun _ : ℕ ↦ P.map (xi 0)) := by
    rw [h_indep.map_fun_eq_infinitePi_map h_meas]
    exact congrArg Measure.infinitePi (funext fun n ↦ (h_ident n).map_eq)
  let shift : (ℕ → ℝ) → (ℕ → ℝ) := fun e n ↦ e (t + n)
  have hshift_law : P.map (fun ω n ↦ xi (t + n) ω) = P.map Φ := by
    change P.map (shift ∘ Φ) = P.map Φ
    rw [← Measure.map_map (measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (t + n)) hΦ_meas,
      hΦ_map, Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h ↦ Nat.add_left_cancel h)]
  let G : (ℕ → ℝ) → ℝ := minWalkIncrement (fun n (e : ℕ → ℝ) ↦ e n) 0 k
  have hG_meas : Measurable G := minWalkIncrement_measurable measurable_pi_apply 0 k
  have ht_comp : minWalkIncrement xi t k = G ∘ (fun ω n ↦ xi (t + n) ω) := by
    ext ω; simp only [Function.comp_apply, G, minWalkIncrement_def, zero_add]
  have h0_comp : minWalkIncrement xi 0 k = G ∘ Φ := by
    ext ω; simp only [Function.comp_apply, G, Φ, minWalkIncrement_def, zero_add]
  rw [ht_comp, h0_comp, ← Measure.map_map hG_meas (measurable_pi_iff.mpr fun n ↦ h_meas (t + n)),
    ← Measure.map_map hG_meas hΦ_meas, hshift_law]

/-- Independence of `{rwHittingTime xi β N = (t : ℕ∞)}` and `minWalkIncrement xi t k` at any fixed
deterministic time `t`. -/
theorem measure_rwHittingTime_eq_inter_minWalkIncrement
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {xi : ℕ → Ω → ℝ} (h_indep : iIndepFun xi P) (h_meas : ∀ n : ℕ, Measurable (xi n))
    (β : ℝ) (N t k : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    P ({ω | rwHittingTime xi β N ω = (t : ℕ∞)} ∩ {ω | minWalkIncrement xi t k ω ∈ B}) =
      P {ω | rwHittingTime xi β N ω = (t : ℕ∞)} * P {ω | minWalkIncrement xi t k ω ∈ B} := by
  let Φ : Ω → (ℕ → ℝ) := fun ω n ↦ xi n ω
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr h_meas
  obtain ⟨_, S, hS_meas, hpre_S⟩ := rwHittingTime_eq_iff_prefix xi β N t
  let F : (Set.Ici t → ℝ) → ℝ := fun v ↦
    (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
      (fun i ↦ ∑ j ∈ Finset.range i, v ⟨t + j, Nat.le_add_right t j⟩)
  have hF_meas : Measurable F :=
    measurable_finset_inf'_real Finset.nonempty_range_add_one fun i _ ↦
      Finset.measurable_sum _ fun j _ ↦
        measurable_pi_apply (⟨t + j, Nat.le_add_right t j⟩ : Set.Ici t)
  have hindep_dom : IndepFun
      (fun e : ℕ → ℝ ↦ (Set.Iio t).domRestrict e)
      (fun e : ℕ → ℝ ↦ (Set.Ici t).domRestrict e)
      (Measure.infinitePi fun n : ℕ ↦ P.map (xi n)) :=
    TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun n : ℕ ↦ P.map (xi n)) (Set.Iio_disjoint_Ici le_rfl)
  have hA1 : {ω | rwHittingTime xi β N ω = (t : ℕ∞)} =
      Φ ⁻¹' ((fun e : ℕ → ℝ ↦ (Set.Iio t).domRestrict e) ⁻¹' S) := by
    rw [hpre_S]; rfl
  have hA2 : {ω | minWalkIncrement xi t k ω ∈ B} =
      Φ ⁻¹' ((fun e : ℕ → ℝ ↦ (Set.Ici t).domRestrict e) ⁻¹' (F ⁻¹' B)) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, minWalkIncrement_def, F]; rfl
  have hmeas_dom1 : MeasurableSet ((fun e : ℕ → ℝ ↦ (Set.Iio t).domRestrict e) ⁻¹' S) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) hS_meas
  have hmeas_dom2 : MeasurableSet ((fun e : ℕ → ℝ ↦ (Set.Ici t).domRestrict e) ⁻¹' (F ⁻¹' B)) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) (hF_meas hB)
  rw [hA1, hA2, ← Set.preimage_inter, ← Measure.map_apply hΦ_meas (hmeas_dom1.inter hmeas_dom2),
    ← Measure.map_apply hΦ_meas hmeas_dom1, ← Measure.map_apply hΦ_meas hmeas_dom2,
    h_indep.map_fun_eq_infinitePi_map h_meas]
  exact hindep_dom.measure_inter_preimage_eq_mul S (F ⁻¹' B) hS_meas (hF_meas hB)

/-- Strong Markov shift invariance at the hitting time: on `{rwHittingTime xi β N ω < ⊤}` a.s.,
the stopped future minimum `minWalkIncrement xi ((rwHittingTime xi β N ω).toNat) k ω` has the
same distribution as `minWalkIncrement xi 0 k ω`. -/
theorem measureReal_minWalkIncrement_stopped_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {xi : ℕ → Ω → ℝ} (h_indep : iIndepFun xi P) (h_meas : ∀ n : ℕ, Measurable (xi n))
    (h_ident : ∀ n : ℕ, IdentDistrib (xi n) (xi 0) P P)
    {β : ℝ} {N k : ℕ} (h_lt_top : ∀ᵐ ω ∂P, rwHittingTime xi β N ω < ⊤)
    {B : Set ℝ} (hB : MeasurableSet B) :
    P.real {ω | minWalkIncrement xi ((rwHittingTime xi β N ω).toNat) k ω ∈ B} =
      P.real {ω | minWalkIncrement xi 0 k ω ∈ B} := by
  have hhit_meas := rwHittingTime_measurable h_meas β N
  have hfin_set : MeasurableSet {ω | rwHittingTime xi β N ω < ⊤} := by
    rw [show {ω | rwHittingTime xi β N ω < ⊤} = (rwHittingTime xi β N ⁻¹' {⊤})ᶜ by
      ext ω; simp [lt_top_iff_ne_top]]
    exact (hhit_meas (MeasurableSet.singleton ⊤)).compl
  have h_ae_eq : {ω | minWalkIncrement xi ((rwHittingTime xi β N ω).toNat) k ω ∈ B} =ᵐ[P]
      ({ω | minWalkIncrement xi ((rwHittingTime xi β N ω).toNat) k ω ∈ B} ∩
        {ω | rwHittingTime xi β N ω < ⊤}) :=
    h_lt_top.mono fun ω hω ↦ ⟨fun h ↦ ⟨h, hω⟩, fun h ↦ h.1⟩
  have h_decomp : {ω | minWalkIncrement xi ((rwHittingTime xi β N ω).toNat) k ω ∈ B} ∩
      {ω | rwHittingTime xi β N ω < ⊤} =
      ⋃ t : ℕ, {ω | rwHittingTime xi β N ω = (t : ℕ∞)} ∩
        {ω | minWalkIncrement xi t k ω ∈ B} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨hBω, hω⟩ ↦ ⟨_, (ENat.natCast_toNat hω.ne).symm, hBω⟩,
      fun ⟨t, ht, hBω⟩ ↦ ⟨by simpa [ht] using hBω, by rw [ht]; exact WithTop.coe_lt_top t⟩⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun t : ℕ ↦
      {ω | rwHittingTime xi β N ω = (t : ℕ∞)} ∩ {ω | minWalkIncrement xi t k ω ∈ B}) :=
    fun t₁ t₂ hne ↦ Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦
      hne (by exact_mod_cast h1.symm.trans h2)
  have hdisj_hit : Pairwise (Function.onFun Disjoint fun t : ℕ ↦
      {ω | rwHittingTime xi β N ω = (t : ℕ∞)}) :=
    fun t₁ t₂ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (by exact_mod_cast h1.symm.trans h2)
  have hsum_hit : (∑' t : ℕ, P {ω | rwHittingTime xi β N ω = (t : ℕ∞)}) = 1 := by
    rw [← measure_iUnion hdisj_hit (fun t ↦ hhit_meas (MeasurableSet.singleton (t : ℕ∞))),
      show (⋃ t : ℕ, {ω | rwHittingTime xi β N ω = (t : ℕ∞)}) =
        {ω | rwHittingTime xi β N ω < ⊤} by
        ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ WithTop.coe_lt_top t,
          fun hω ↦ ⟨_, (ENat.natCast_toNat hω.ne).symm⟩⟩]
    exact (mem_ae_iff_prob_eq_one hfin_set).mp h_lt_top
  have hmeas_parts : ∀ t : ℕ,
      MeasurableSet ({ω | rwHittingTime xi β N ω = (t : ℕ∞)} ∩
        {ω | minWalkIncrement xi t k ω ∈ B}) := fun t ↦
    (hhit_meas (MeasurableSet.singleton (t : ℕ∞))).inter
      ((minWalkIncrement_measurable h_meas t k) hB)
  have hident_set : ∀ t : ℕ,
      P {ω | minWalkIncrement xi t k ω ∈ B} = P {ω | minWalkIncrement xi 0 k ω ∈ B} := fun t ↦ by
    have hi := identDistrib_minWalkIncrement h_indep h_meas h_ident t k
    change P (minWalkIncrement xi t k ⁻¹' B) = P (minWalkIncrement xi 0 k ⁻¹' B)
    rw [← Measure.map_apply (minWalkIncrement_measurable h_meas t k) hB,
      ← Measure.map_apply (minWalkIncrement_measurable h_meas 0 k) hB, hi.map_eq]
  have hP_eq : P {ω | minWalkIncrement xi ((rwHittingTime xi β N ω).toNat) k ω ∈ B} =
      P {ω | minWalkIncrement xi 0 k ω ∈ B} := by
    calc
      P {ω | minWalkIncrement xi ((rwHittingTime xi β N ω).toNat) k ω ∈ B}
        = P ({ω | minWalkIncrement xi ((rwHittingTime xi β N ω).toNat) k ω ∈ B} ∩
            {ω | rwHittingTime xi β N ω < ⊤}) := measure_congr h_ae_eq
      _ = ∑' t : ℕ, P ({ω | rwHittingTime xi β N ω = (t : ℕ∞)} ∩
            {ω | minWalkIncrement xi t k ω ∈ B}) := by
          rw [h_decomp, measure_iUnion hdisj hmeas_parts]
      _ = ∑' t : ℕ, P {ω | rwHittingTime xi β N ω = (t : ℕ∞)} *
            P {ω | minWalkIncrement xi 0 k ω ∈ B} := by
          congr 1; ext t
          rw [measure_rwHittingTime_eq_inter_minWalkIncrement h_indep h_meas β N t k hB,
            hident_set t]
      _ = P {ω | minWalkIncrement xi 0 k ω ∈ B} := by rw [ENNReal.tsum_mul_right, hsum_hit, one_mul]
  rw [measureReal_def, measureReal_def, hP_eq]

/-- Tail decay of `(Real.log N) ^ (2 / (1 + β)) + minWalkIncrement` above any threshold `t : ℝ`
(including `t < 0`), along `k N = ⌊ε * (Real.log N) ^ 2⌋₊`. -/
theorem tendsto_measureReal_log_rpow_add_minWalkIncrement_gt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {xi : ℕ → Ω → ℝ} (h_indep : iIndepFun xi P) (h_meas : ∀ n : ℕ, Measurable (xi n))
    (h_ident : ∀ n : ℕ, IdentDistrib (xi n) (xi 0) P P) (h_L2 : MemLp (xi 0) 2 P)
    (h_mean : ∫ ω, xi 0 ω ∂P = 0) (h_var : 0 < Var[xi 0; P])
    {β ε : ℝ} (hβ : 1 < β) (hε : 0 < ε) (t : ℝ) :
    Tendsto (fun N : ℕ ↦ P.real {ω | t < (Real.log N) ^ (2 / (1 + β)) +
        minWalkIncrement xi ((rwHittingTime xi β N ω).toNat) (⌊ε * (Real.log N) ^ 2⌋₊) ω})
      atTop (𝓝 0) := by
  let σ := √(Var[xi 0; P])
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr h_var
  let k : ℕ → ℕ := fun N ↦ ⌊ε * (Real.log N) ^ 2⌋₊
  let Y : ℕ → Ω → ℝ := fun n ω ↦
    (σ * √(n : ℝ))⁻¹ * (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one
      (fun i ↦ rwWalk xi i ω)
  have hY_meas : ∀ n : ℕ, Measurable (Y n) := fun n ↦
    measurable_const.mul (measurable_finset_inf'_real Finset.nonempty_range_add_one
      fun i _ ↦ rwWalk_measurable h_meas i)
  have hweak := tendsto_stdInfWalk h_indep h_ident h_L2 h_mean h_var
  have hk_top : Tendsto k atTop atTop := tendsto_natCast_floor_mul_log_sq hε
  let μstd : ProbabilityMeasure ℝ := stdWienerMeasure.map ContinuousMap.infVal
  have _ : NullSingletonClass (μstd : Measure ℝ) :=
    nullSingletonClass_map_infVal_wienerMeasure zero_lt_one
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun _ ↦ ha.trans_le measureReal_nonneg,
    fun δ hδ ↦ ?_⟩
  have hcont_erfc : Continuous (fun x : ℝ ↦ 1 - TauCeti.Real.erfc (-x / √2)) :=
    continuous_const.sub (TauCeti.Real.continuous_erfc.comp (continuous_neg.div_const _))
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.continuousAt_iff.mp (hcont_erfc.continuousAt (x := 0)) (δ / 2) (half_pos hδ)
  let x : ℝ := -(r / 2)
  have hx_neg : x < 0 := neg_lt_zero.mpr (half_pos hr_pos)
  have hlim_x_lt : 1 - TauCeti.Real.erfc (-x / √2) < δ / 2 := by
    have hx_dist : dist x 0 < r := by
      simp only [x, dist_zero_right, norm_neg, Real.norm_of_nonneg (half_pos hr_pos).le]; linarith
    have := hr hx_dist
    rw [neg_zero, zero_div, TauCeti.Real.erfc_zero, sub_self, Real.dist_eq, sub_zero,
      abs_lt] at this
    exact this.2
  have htend_tail_x : Tendsto (fun N : ℕ ↦ 1 - cdf (P.map (Y (k N))) x) atTop
      (𝓝 (1 - TauCeti.Real.erfc (-x / √2))) := by
    have hc := ((MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_cdf
      (μs := fun n : ℕ ↦ ⟨P.map (Y n), inferInstance⟩) (μ := μstd)).mp hweak x).comp hk_top
    have hcdf_x : cdf (μstd : Measure ℝ) x = TauCeti.Real.erfc (-x / √2) := by
      change cdf ((stdWienerMeasure : Measure C(unitInterval, ℝ)).map ContinuousMap.infVal) x = _
      rw [cdf_map_infVal_stdWienerMeasure x,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx_neg)]
    rw [hcdf_x] at hc
    exact tendsto_const_nhds.sub hc
  have hlog : Tendsto (fun N : ℕ ↦ Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlhs_lim : Tendsto (fun N : ℕ ↦ x * σ * √((k N : ℝ) / (Real.log N) ^ 2)) atTop
      (𝓝 (x * σ * √ε)) :=
    tendsto_const_nhds.mul
      ((Real.continuous_sqrt.tendsto ε).comp (tendsto_floor_mul_log_sq_div_log_sq hε))
  have hrhs_lim : Tendsto (fun N : ℕ ↦
      t / Real.log N - (Real.log N) ^ (2 / (1 + β) - 1)) atTop (𝓝 0) := by
    have hexp_pos : 0 < 1 - 2 / (1 + β) := by
      have : 2 / (1 + β) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    have h2 : Tendsto (fun N : ℕ ↦ (Real.log N) ^ (2 / (1 + β) - 1)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop hexp_pos).comp hlog).congr fun N ↦ by
        simp only [Function.comp_apply, neg_sub]
    simpa only [sub_zero] using (tendsto_const_nhds.div_atTop hlog).sub h2
  have hneg_lim : x * σ * √ε < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hx_neg hσ_pos) (Real.sqrt_pos.mpr hε)
  have hdiff_lim := hrhs_lim.sub hlhs_lim
  rw [zero_sub] at hdiff_lim
  filter_upwards [Filter.Ici_mem_atTop 2, hk_top (Filter.Ici_mem_atTop 1),
    (tendsto_order.1 hdiff_lim).1 0 (neg_pos.mpr hneg_lim),
    (tendsto_order.1 htend_tail_x).2 δ (by linarith)] with N hN2 hk1 hdiff htail
  have hlog_pos : 0 < Real.log N :=
    Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hN2)
  have hscale_pos : 0 < σ * √(k N : ℝ) :=
    mul_pos hσ_pos (Real.sqrt_pos.mpr (by exact_mod_cast hk1))
  have hthresh : x * σ * √(k N : ℝ) ≤ t - (Real.log N) ^ (2 / (1 + β)) := by
    have hmul := mul_le_mul_of_nonneg_right (show x * σ * √((k N : ℝ) / (Real.log N) ^ 2) ≤
      t / Real.log N - (Real.log N) ^ (2 / (1 + β) - 1) by linarith) hlog_pos.le
    have hleft : x * σ * √((k N : ℝ) / (Real.log N) ^ 2) * Real.log N = x * σ * √(k N : ℝ) := by
      rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hlog_pos.le]; field_simp
    have hright : (t / Real.log N - (Real.log N) ^ (2 / (1 + β) - 1)) * Real.log N =
        t - (Real.log N) ^ (2 / (1 + β)) := by
      rw [sub_mul, div_mul_cancel₀ _ hlog_pos.ne', Real.rpow_sub hlog_pos, Real.rpow_one,
        div_mul_cancel₀ _ hlog_pos.ne']
    rwa [hleft, hright] at hmul
  have hae_lt := ae_rwHittingTime_lt_top h_indep h_meas h_ident h_L2 h_mean h_var β N
  have hshift := measureReal_minWalkIncrement_stopped_eq h_indep h_meas h_ident (N := N) (k := k N)
    hae_lt (measurableSet_Ioi (a := t - (Real.log N) ^ (2 / (1 + β))))
  have hev_eq : {ω | t < (Real.log N) ^ (2 / (1 + β)) +
      minWalkIncrement xi ((rwHittingTime xi β N ω).toNat) (k N) ω} =
      {ω | minWalkIncrement xi ((rwHittingTime xi β N ω).toNat) (k N) ω ∈
        Set.Ioi (t - (Real.log N) ^ (2 / (1 + β)))} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, sub_lt_iff_lt_add']
  have hsub : {ω | minWalkIncrement xi 0 (k N) ω ∈
      Set.Ioi (t - (Real.log N) ^ (2 / (1 + β)))} ⊆ {ω | Y (k N) ω ≤ x}ᶜ := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_compl_iff, not_le,
      minWalkIncrement_zero, Y] at hω ⊢
    have hassoc : x * (σ * √(k N : ℝ)) = x * σ * √(k N : ℝ) := by ring
    exact (lt_inv_mul_iff₀' hscale_pos).mpr (by linarith)
  calc
    P.real {ω | t < (Real.log N) ^ (2 / (1 + β)) +
        minWalkIncrement xi ((rwHittingTime xi β N ω).toNat) (k N) ω}
      = P.real {ω | minWalkIncrement xi 0 (k N) ω ∈
          Set.Ioi (t - (Real.log N) ^ (2 / (1 + β)))} := by rw [hev_eq, hshift]
    _ ≤ P.real {ω | Y (k N) ω ≤ x}ᶜ := measureReal_mono hsub
    _ = 1 - P.real {ω | Y (k N) ω ≤ x} :=
        probReal_compl_eq_one_sub (measurableSet_le (hY_meas (k N)) measurable_const)
    _ = 1 - cdf (P.map (Y (k N))) x := by
        rw [Measure.cdf_map P (Y (k N)) (hY_meas (k N)).aemeasurable x]; rfl
    _ < δ := htail

/-- Convergence in probability to zero of
`Real.exp ((Real.log N) ^ (2 / (1 + β)) + minWalkIncrement)` at the hitting time:
for every `ε > 0` and `c > 0`, letting `k N := ⌊ε * (Real.log N) ^ 2⌋₊`,
`P.real {ω | c < Real.exp ((Real.log N) ^ (2 / (1 + β)) +
  minWalkIncrement xi ((rwHittingTime xi β N ω).toNat) (k N) ω)} → 0`
as `N → ∞`. -/
theorem tendsto_measureReal_exp_log_rpow_add_minWalkIncrement_gt_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {xi : ℕ → Ω → ℝ} (h_indep : iIndepFun xi P) (h_meas : ∀ n : ℕ, Measurable (xi n))
    (h_ident : ∀ n : ℕ, IdentDistrib (xi n) (xi 0) P P) (h_L2 : MemLp (xi 0) 2 P)
    (h_mean : ∫ ω, xi 0 ω ∂P = 0) (h_var : 0 < Var[xi 0; P])
    {β ε c : ℝ} (hβ : 1 < β) (hε : 0 < ε) (hc : 0 < c) :
    Tendsto (fun N : ℕ ↦ P.real {ω | c < Real.exp ((Real.log N) ^ (2 / (1 + β)) +
        minWalkIncrement xi ((rwHittingTime xi β N ω).toNat) (⌊ε * (Real.log N) ^ 2⌋₊) ω)})
      atTop (𝓝 0) := by
  refine (tendsto_measureReal_log_rpow_add_minWalkIncrement_gt h_indep h_meas h_ident h_L2 h_mean
    h_var hβ hε (Real.log c)).congr fun N ↦ ?_
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, Real.log_lt_iff_lt_exp hc]

end StrongMarkovShift

end Papers.arxiv_2411_07737

end
