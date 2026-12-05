module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer,
   "Lebesgue constants for the Walsh system and the discrepancy of the van der Corput sequence",
   arXiv:2412.03164, https://arxiv.org/abs/2412.03164, DOI:
   https://doi.org/10.1007/s00013-024-02087-6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03164.FineTheorem
public import Papers.arxiv_2412_03164.VanDerCorputDiscrepancy
public import PaperLib.Dynamics.Ergodic.DyadicSolenoid

import PaperLib.NumberTheory.Equidistribution.NormalNumber
import PaperLib.NumberTheory.Equidistribution.Basic
import PaperLib.NumberTheory.Equidistribution.WeylCriterion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Basic

/-!
# Astashkin–Semenov Theorem for the Star Discrepancy of the van der Corput Sequence

Formalizes Astashkin–Semenov Theorem 5 (`[AS2, Theorem 5]`) transferred to the non-normalized star
discrepancy `d_n` of the van der Corput sequence along `n_t(m) = ⌊2^m (1 + t)⌋` for `t ∈ [0, 1]`,
under standard Lean axioms:

- `astashkinIndex`, `astashkinIndex_two_pow_le`, `astashkinIndex_lt_two_pow_succ`: bounds on
  `n_t(m)`.
- `abs_vanDerCorputNonnormDisc_astashkinIndex_sub_sum_le`: uniform elementary approximation
  `|d_{n_t(m)} - ∑_{k < m} ‖2^k t‖| ≤ 5 / 2` for all `t ∈ [0, 1)` and `m : ℕ`.
- `astashkin_ae_tendsto`: for Lebesgue-a.e. `t ∈ [0, 1]`, `d_{n_t(m)} / log n_t(m) → 1 / (4 log 2)`.
- `astashkin_dyadic_tendsto`: for every dyadic rational `t ∈ [0, 1]`,
  `d_{n_t(m)} / log n_t(m) → 0`.
- `astashkin_dense_extremal`: dense set `A ⊆ [0, 1]` on which
  `liminf d_{n_t(m)} / log n_t(m) = 0` and `limsup d_{n_t(m)} / log n_t(m) = 1 / (3 log 2)`.

## Source correspondence

- `main.tex` (`arXiv:2412.03164`), "Applications" (L166–171),
  Astashkin–Semenov Theorem 5 (`[AS2, Theorem 5]`).
-/

public section

namespace Papers.arxiv_2412_03164

open MeasureTheory Set Filter
open scoped BigOperators Topology

/-! ### 1. Astashkin–Semenov Index and Nearest-Integer Sum Approximation -/

/-- The dyadic index `n_t(m) = ⌊2^m (1 + t)⌋` appearing in Astashkin–Semenov's theorem. -/
noncomputable def astashkinIndex (t : ℝ) (m : ℕ) : ℕ :=
  Nat.floor ((2 : ℝ) ^ m * (1 + t))

/-- Definitional equality for `astashkinIndex`. -/
theorem astashkinIndex_def (t : ℝ) (m : ℕ) :
    astashkinIndex t m = Nat.floor ((2 : ℝ) ^ m * (1 + t)) := by rfl

/-- Lower bound `2 ^ m ≤ astashkinIndex t m` for `t ≥ 0`. -/
theorem astashkinIndex_two_pow_le {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    2 ^ m ≤ astashkinIndex t m := by
  rw [astashkinIndex_def]; refine Nat.le_floor ?_; push_cast
  exact le_mul_of_one_le_right (by positivity) (by linarith)

/-- Strict upper bound `astashkinIndex t m < 2 ^ (m + 1)` for `t ∈ [0, 1)`. -/
theorem astashkinIndex_lt_two_pow_succ {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) (m : ℕ) :
    astashkinIndex t m < 2 ^ (m + 1) := by
  rw [astashkinIndex_def, Nat.floor_lt (mul_nonneg (by positivity) (by linarith [ht.1]))]
  push_cast; rw [pow_succ]; exact mul_lt_mul_of_pos_left (by linarith [ht.2]) (by positivity)

/-- Upper bound `astashkinIndex t m ≤ 2 ^ (m + 1)` for `t ∈ [0, 1]`. -/
theorem astashkinIndex_le_two_pow_succ {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) :
    astashkinIndex t m ≤ 2 ^ (m + 1) := by
  rw [astashkinIndex_def]
  have hle : (Nat.floor ((2 : ℝ) ^ m * (1 + t)) : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
    refine (Nat.floor_le (mul_nonneg (by positivity) (by linarith [ht.1]))).trans ?_
    push_cast; rw [pow_succ]; exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
  exact_mod_cast hle

private lemma tendsto_const_div_atTop {α : Type*} (c : ℝ) {g : α → ℝ} {l : Filter α}
    (hg : Tendsto g l atTop) : Tendsto (fun x ↦ c / g x) l (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hg).const_mul c

private lemma tendsto_const_div_mul_log {g : ℕ → ℝ} (c : ℝ) (hg : Tendsto g atTop atTop) :
    Tendsto (fun n ↦ c / (g n * Real.log 2)) atTop (𝓝 0) := by
  simpa [← div_eq_mul_inv, div_div, mul_comm (Real.log 2)] using
    (tendsto_inv_atTop_zero.comp hg).const_mul (c / Real.log 2)

private lemma vanDerCorputNonnormDisc_nonneg (n : ℕ) : 0 ≤ vanDerCorputNonnormDisc n := by
  rw [vanDerCorputNonnormDisc_def]; exact nonnormStarDisc_nonneg _ _

private lemma vanDerCorputNonnormDisc_eq_nearestIntDyadicSum (n : ℕ) :
    vanDerCorputNonnormDisc n = nearestIntDyadicSum n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      set m : ℕ := Nat.log 2 (k + 1)
      have hm_le : 2 ^ m ≤ k + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)
      have hm_lt : k + 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (k + 1)
      set r : ℕ := (k + 1) - 2 ^ m
      have hr_lt : r < 2 ^ m := by rw [pow_succ'] at hm_lt; omega
      rw [(Nat.add_sub_of_le hm_le).symm, vanDerCorputNonnormDisc_two_pow_add hr_lt.le,
        nearestIntDyadicSum_two_pow_add hr_lt.le, ih r (by omega)]

private lemma vanDerCorputNonnormDisc_eq_walshLebesgueConst (n : ℕ) :
    vanDerCorputNonnormDisc n = walshLebesgueConst n := by
  rw [vanDerCorputNonnormDisc_eq_nearestIntDyadicSum, walshLebesgueConst_eq_nearestIntDyadicSum]

private lemma abs_distInt_sub_le (α β : ℝ) : |Real.distInt α - Real.distInt β| ≤ |α - β| := by
  have h (x y : ℝ) : Real.distInt x ≤ Real.distInt y + |x - y| :=
    calc Real.distInt x = Real.distInt (y + (x - y)) := by ring_nf
      _ ≤ Real.distInt y + Real.distInt (x - y) := Real.distInt_add_le y (x - y)
      _ ≤ Real.distInt y + |x - y| := by
          gcongr; simpa using Real.distInt_le_abs_sub_int (x - y) 0
  exact abs_sub_le_iff.2 ⟨by linarith [h α β], by rw [abs_sub_comm]; linarith [h β α]⟩

private lemma sum_range_inv_two_pow_succ (m : ℕ) :
    ∑ r ∈ Finset.range m, (1 : ℝ) / (2 : ℝ) ^ (r + 1) = 1 - 1 / (2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; field_simp; ring

/-- Uniform approximation `|d_{n_t(m)} - ∑_{k < m} ‖2^k t‖| ≤ 5 / 2` for every `t ∈ [0, 1)`
and `m : ℕ`. -/
theorem abs_vanDerCorputNonnormDisc_astashkinIndex_sub_sum_le {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) (m : ℕ) :
    |vanDerCorputNonnormDisc (astashkinIndex t m) -
        ∑ k ∈ Finset.range m, Real.distInt ((2 : ℝ) ^ k * t)| ≤ 5 / 2 := by
  set q : ℕ := Nat.floor ((2 : ℝ) ^ m * t)
  have h2mt : 0 ≤ (2 : ℝ) ^ m * t := mul_nonneg (by positivity) ht.1
  have hn_eq : astashkinIndex t m = 2 ^ m + q := by
    rw [astashkinIndex_def,
      show (2 : ℝ) ^ m * (1 + t) = (2 : ℝ) ^ m * t + ((2 ^ m : ℕ) : ℝ) by push_cast; ring,
      Nat.floor_add_natCast h2mt, Nat.add_comm]
  set n : ℕ := astashkinIndex t m
  have hn_ge : 1 ≤ n := Nat.one_le_two_pow.trans (astashkinIndex_two_pow_le ht.1 m)
  have hn_le : n ≤ 2 ^ (m + 1) := (astashkinIndex_lt_two_pow_succ ht m).le
  rw [vanDerCorputNonnormDisc_eq_nearestIntDyadicSum, nearestIntDyadicSum_eq_finset hn_ge hn_le,
    Finset.sum_range_succ]
  let f₁ : ℕ → ℝ := fun r ↦ Real.distInt ((q : ℝ) / (2 : ℝ) ^ (r + 1))
  let f₂ : ℕ → ℝ := fun r ↦ Real.distInt (((2 : ℝ) ^ m * t) / (2 : ℝ) ^ (r + 1))
  have hsum_eq : ∑ k ∈ Finset.range m, Real.distInt ((2 : ℝ) ^ k * t) =
      ∑ r ∈ Finset.range m, f₂ r := by
    rw [← Finset.sum_range_reflect (fun k ↦ Real.distInt ((2 : ℝ) ^ k * t)) m]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr; dsimp [f₂]
    rw [show (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1 - r) * (2 : ℝ) ^ (r + 1) from by
      rw [← pow_add]; congr 1; omega]
    congr 1; field_simp
  have hfront : ∑ r ∈ Finset.range m, Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1)) =
      ∑ r ∈ Finset.range m, f₁ r := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr; dsimp [f₁]
    have hpow : 2 ^ m = 2 ^ (m - (r + 1)) * 2 ^ (r + 1) := by rw [← pow_add]; congr 1; omega
    have hdiv : (n : ℝ) / (2 : ℝ) ^ (r + 1) =
        (q : ℝ) / (2 : ℝ) ^ (r + 1) + ((2 ^ (m - (r + 1)) : ℕ) : ℤ) := by
      rw [hn_eq]; conv_lhs => rw [hpow]
      push_cast; field_simp; ring
    rw [hdiv, Real.distInt_add_intCast]
  have hdiff_bd : |∑ r ∈ Finset.range m, f₁ r - ∑ r ∈ Finset.range m, f₂ r| ≤ 1 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ ↦
      abs_distInt_sub_le _ _).trans ?_)
    calc ∑ r ∈ Finset.range m,
          |(q : ℝ) / (2 : ℝ) ^ (r + 1) - ((2 : ℝ) ^ m * t) / (2 : ℝ) ^ (r + 1)|
        ≤ ∑ r ∈ Finset.range m, (1 : ℝ) / (2 : ℝ) ^ (r + 1) := Finset.sum_le_sum fun r _ ↦ by
          rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (r + 1))]
          gcongr; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.floor_le h2mt))]
          linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ m * t)]
      _ ≤ 1 := by
          rw [sum_range_inv_two_pow_succ]; linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ m by positivity]
  have htail_bd :
      |Real.distInt ((n : ℝ) / (2 : ℝ) ^ (m + 1)) + (n : ℝ) / (2 : ℝ) ^ (m + 1)| ≤ 3 / 2 := by
    have h4 : (n : ℝ) / (2 : ℝ) ^ (m + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by exact_mod_cast hn_le)
    rw [abs_of_nonneg (add_nonneg (Real.distInt_nonneg _) (by positivity))]
    linarith [Real.distInt_le_half ((n : ℝ) / (2 : ℝ) ^ (m + 1))]
  rw [hfront, hsum_eq, show (∑ r ∈ Finset.range m, f₁ r +
      Real.distInt ((n : ℝ) / (2 : ℝ) ^ (m + 1))) + (n : ℝ) / (2 : ℝ) ^ (m + 1) -
      ∑ r ∈ Finset.range m, f₂ r = (∑ r ∈ Finset.range m, f₁ r - ∑ r ∈ Finset.range m, f₂ r) +
      (Real.distInt ((n : ℝ) / (2 : ℝ) ^ (m + 1)) + (n : ℝ) / (2 : ℝ) ^ (m + 1)) by ring]
  exact (abs_add_le _ _).trans (by linarith)

/-! ### 2. Item 1: Almost-Everywhere Convergence on `[0, 1]` -/

private lemma distInt_eq_self_of_Icc_zero_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.distInt x = x := by
  refine le_antisymm (by simpa [abs_of_nonneg hx0] using Real.distInt_le_abs_sub_int x 0) ?_
  rw [Real.distInt_def]
  rcases le_or_gt (round x) 0 with hz | hz
  · exact (le_sub_self_iff x |>.mpr (by exact_mod_cast hz)).trans (le_abs_self _)
  · exact le_trans (by linarith [show (1 : ℝ) ≤ round x by exact_mod_cast hz]) (neg_le_abs _)

private lemma distInt_eq_one_sub_of_Icc_half_one {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    Real.distInt x = 1 - x := by
  rw [← Real.distInt_sub_one, ← Real.distInt_neg, neg_sub]
  exact distInt_eq_self_of_Icc_zero_half (by linarith) (by linarith)

private lemma integral_distInt_zero_one : ∫ x in (0 : ℝ)..1, Real.distInt x = 1 / 4 := by
  have h1 : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), Real.distInt x = ∫ x in (0 : ℝ)..(1 / 2 : ℝ), x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
      exact distInt_eq_self_of_Icc_zero_half hx.1 hx.2
  have h2 : ∫ x in (1 / 2 : ℝ)..1, Real.distInt x = ∫ x in (1 / 2 : ℝ)..1, (1 - x) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
      exact distInt_eq_one_sub_of_Icc_half_one hx.1 hx.2
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
    (Real.continuous_distInt.intervalIntegrable 0 (1 / 2))
    (Real.continuous_distInt.intervalIntegrable (1 / 2) 1), h1, h2,
    intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun x : ℝ ↦ x)
      intervalIntegrable_const (continuous_id.intervalIntegrable (1 / 2) 1),
    intervalIntegral.integral_const, integral_id]
  norm_num

private lemma sum_range_eq_sum_Icc_add_sub (g : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, g k = ∑ k ∈ Finset.Icc 1 m, g k + g 0 - g m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]; ring

private lemma log_astashkinIndex_bounds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {m : ℕ}
    (hm : 1 ≤ m) :
    (m : ℝ) * Real.log 2 ≤ Real.log (astashkinIndex t m : ℝ) ∧
      Real.log (astashkinIndex t m : ℝ) ≤ ((m : ℝ) + 1) * Real.log 2 := by
  have h2_le : 2 ≤ astashkinIndex t m :=
    (Nat.pow_le_pow_right (by norm_num) hm).trans (astashkinIndex_two_pow_le ht.1 m)
  have hlo : (m : ℝ) * Real.log 2 ≤ Real.log (astashkinIndex t m : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast astashkinIndex_two_pow_le ht.1 m)
  have hhi : Real.log (astashkinIndex t m : ℝ) ≤ ((m : ℝ) + 1) * Real.log 2 := by
    calc Real.log (astashkinIndex t m : ℝ) ≤ Real.log ((2 : ℝ) ^ (m + 1)) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < astashkinIndex t m))
            (by exact_mod_cast astashkinIndex_le_two_pow_succ ht m)
      _ = ((m : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  exact ⟨hlo, hhi⟩

private lemma tendsto_natCast_div_log_astashkinIndex {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) / Real.log (astashkinIndex t m : ℝ)) atTop
      (𝓝 (1 / Real.log 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo : Tendsto (fun m : ℕ ↦ (m : ℝ) / (((m : ℝ) + 1) * Real.log 2)) atTop
      (𝓝 (1 / Real.log 2)) := by
    have h1 : Tendsto (fun m : ℕ ↦ (1 - ((m : ℝ) + 1)⁻¹) / Real.log 2) atTop
        (𝓝 ((1 - 0) / Real.log 2)) :=
      (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))).div_const (Real.log 2)
    rw [sub_zero] at h1
    refine h1.congr' (eventually_atTop.2 ⟨1, fun m _ ↦ ?_⟩)
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    dsimp only; field_simp; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    (eventually_atTop.2 ⟨1, fun m hm ↦ ?_⟩) (eventually_atTop.2 ⟨1, fun m hm ↦ ?_⟩)
  · obtain ⟨h1, h2⟩ := log_astashkinIndex_bounds ht hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    exact div_le_div_of_nonneg_left hm_pos.le (lt_of_lt_of_le (by positivity) h1) h2
  · obtain ⟨h1, _⟩ := log_astashkinIndex_bounds ht hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h1) hlog2, one_mul]; exact h1

private lemma tendsto_astashkin_of_mem_Ico_of_isNormal {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (ht_norm : Real.IsNormalInBase 2 t) :
    Tendsto (fun m : ℕ ↦
      vanDerCorputNonnormDisc (astashkinIndex t m) / Real.log (astashkinIndex t m : ℝ))
      atTop (𝓝 (1 / (4 * Real.log 2))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heq : Real.IsEquidistributedModOne (fun k : ℕ ↦ (2 : ℝ) ^ k * t) := by
    simpa using ht_norm.isEquidistributedModOne
  have hper : Tendsto
      (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, Real.distInt ((2 : ℝ) ^ k * t))
      atTop (𝓝 (1 / 4)) := by
    rw [← integral_distInt_zero_one]
    exact (Real.isEquidistributedModOne_iff_forall_periodic _).mp heq Real.distInt
      Real.continuous_distInt Real.distInt_add_one
  have hshift : Tendsto (fun m : ℕ ↦ (Real.distInt t - Real.distInt ((2 : ℝ) ^ m * t)) / (m : ℝ))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := (0 : ℝ))) (tendsto_const_div_atTop 1 tendsto_natCast_atTop_atTop)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.2 ⟨1, fun m hm ↦ ?_⟩))
    have hbd : |Real.distInt t - Real.distInt ((2 : ℝ) ^ m * t)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [Real.distInt_nonneg t, Real.distInt_le_half t,
        Real.distInt_nonneg ((2 : ℝ) ^ m * t), Real.distInt_le_half ((2 : ℝ) ^ m * t)]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by exact_mod_cast hm : (0 : ℝ) < (m : ℝ))]
    exact div_le_div_of_nonneg_right hbd (by positivity)
  have havg : Tendsto
      (fun m : ℕ ↦ (∑ k ∈ Finset.range m, Real.distInt ((2 : ℝ) ^ k * t)) / (m : ℝ))
      atTop (𝓝 (1 / 4)) := by
    have hadd := hper.add hshift; rw [add_zero] at hadd
    refine hadd.congr' (eventually_atTop.2 ⟨1, fun m _ ↦ ?_⟩)
    dsimp only; rw [sum_range_eq_sum_Icc_add_sub (fun k ↦ Real.distInt ((2 : ℝ) ^ k * t)) m,
      pow_zero, one_mul, inv_mul_eq_div, ← add_div, add_sub_assoc]
  have herr : Tendsto (fun m : ℕ ↦ (vanDerCorputNonnormDisc (astashkinIndex t m) -
        ∑ k ∈ Finset.range m, Real.distInt ((2 : ℝ) ^ k * t)) /
      Real.log (astashkinIndex t m : ℝ)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := (0 : ℝ)))
      (tendsto_const_div_mul_log (5 / 2) tendsto_natCast_atTop_atTop)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.2 ⟨1, fun m hm ↦ ?_⟩))
    obtain ⟨hlog_lo, _⟩ := log_astashkinIndex_bounds ⟨ht.1, ht.2.le⟩ hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le (by positivity) hlog_lo)]
    exact div_le_div₀ (by norm_num) (abs_vanDerCorputNonnormDisc_astashkinIndex_sub_sum_le ht m)
      (by positivity) hlog_lo
  have hprod := herr.add (havg.mul (tendsto_natCast_div_log_astashkinIndex ⟨ht.1, ht.2.le⟩))
  rw [show 0 + (1 / 4 : ℝ) * (1 / Real.log 2) = 1 / (4 * Real.log 2) by ring] at hprod
  refine hprod.congr' (eventually_atTop.2 ⟨1, fun m hm ↦ ?_⟩)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  dsimp only; rw [div_mul_div_cancel₀ hm_pos.ne', ← add_div, sub_add_cancel]

/-- **Astashkin–Semenov Theorem 5 Item 1** (`main.tex`, L168):
for Lebesgue-a.e. `t ∈ [0, 1]`, `d_{n_t(m)} / log n_t(m) → 1 / (4 log 2)`. -/
theorem astashkin_ae_tendsto :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)), Filter.Tendsto (fun m : ℕ ↦
      vanDerCorputNonnormDisc (astashkinIndex t m) / Real.log (astashkinIndex t m : ℝ))
      Filter.atTop (nhds (1 / (4 * Real.log 2))) := by
  rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ico_ae_eq_Icc]
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ico,
    Real.ae_restrict_Ico_isNormalInBase (m := 2) one_lt_two] with t ht ht_norm
  exact tendsto_astashkin_of_mem_Ico_of_isNormal ht ht_norm

/-! ### 3. Item 2: Dyadic Rational Convergence to Zero -/

private lemma vanDerCorputNonnormDisc_mul_two_pow (n j : ℕ) :
    vanDerCorputNonnormDisc (n * 2 ^ j) = vanDerCorputNonnormDisc n := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_left_comm, vanDerCorputNonnormDisc_two_mul, ih]

/-- **Astashkin–Semenov Theorem 5 Item 2** (`main.tex`, L169):
for every dyadic rational `t ∈ [0, 1]`, `d_{n_t(m)} / log n_t(m) → 0`. -/
theorem astashkin_dyadic_tendsto {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ht_dyad : ∃ q ∈ Dynamics.dyadicRationals, (q : ℝ) = t) :
    Filter.Tendsto (fun m : ℕ ↦
      vanDerCorputNonnormDisc (astashkinIndex t m) / Real.log (astashkinIndex t m : ℝ))
      Filter.atTop (nhds 0) := by
  obtain ⟨q, hq_mem, hq_eq⟩ := ht_dyad
  obtain ⟨a, k, hq_rat⟩ := Dynamics.mem_dyadicRationals_iff.mp hq_mem
  have ha_nn : 0 ≤ a := by
    by_contra hneg; push Not at hneg
    have hq_neg : (q : ℝ) < 0 := by
      rw [hq_rat]; push_cast; exact div_neg_of_neg_of_pos (by exact_mod_cast hneg) (by positivity)
    linarith [ht.1]
  set a₀ : ℕ := a.toNat
  have ha₀ : (a₀ : ℤ) = a := Int.toNat_of_nonneg ha_nn
  have ht_eq : t = (a₀ : ℝ) / (2 : ℝ) ^ k := by rw [← hq_eq, hq_rat, ← ha₀]; push_cast; rfl
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_mul_log (vanDerCorputNonnormDisc (2 ^ k + a₀)) tendsto_natCast_atTop_atTop)
    (eventually_atTop.2 ⟨1, fun m hm ↦ ?_⟩) (eventually_atTop.2 ⟨max k 1, fun m hm ↦ ?_⟩)
  · obtain ⟨hlog_lo, _⟩ := log_astashkinIndex_bounds ht hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    exact div_nonneg (vanDerCorputNonnormDisc_nonneg _) (le_trans (by positivity) hlog_lo)
  · have hmk : k ≤ m := le_trans (le_max_left _ _) hm
    have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
    have hpow_eq : (2 : ℝ) ^ m * (1 + t) = (((2 ^ k + a₀) * 2 ^ (m - k) : ℕ) : ℝ) := by
      rw [ht_eq]; conv_lhs => rw [show m = k + (m - k) by omega, pow_add]
      push_cast; field_simp
    have hidx : astashkinIndex t m = (2 ^ k + a₀) * 2 ^ (m - k) := by
      rw [astashkinIndex_def, hpow_eq, Nat.floor_natCast]
    obtain ⟨hlog_lo, _⟩ := log_astashkinIndex_bounds ht hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    rw [hidx, vanDerCorputNonnormDisc_mul_two_pow]
    exact div_le_div_of_nonneg_left (vanDerCorputNonnormDisc_nonneg _) (by positivity)
      (by rwa [hidx] at hlog_lo)

/-! ### 4. Item 3: Dense Set of Extremizers with `liminf = 0` and `limsup = 1 / (3 log 2)` -/

private def extremalScale (M : ℕ) : ℕ → ℕ
  | 0 => M
  | k + 1 => (k + 4) * (extremalScale M k + 2)

private lemma extremalScale_strictMono (M : ℕ) : StrictMono (extremalScale M) :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [extremalScale]; nlinarith

private lemma extremalScale_ge_eight (M k : ℕ) : 8 ≤ extremalScale M (k + 1) := by
  rw [extremalScale]; nlinarith

private lemma tendsto_two_mul_add (c : ℕ) : Tendsto (fun s : ℕ ↦ 2 * s + c) atTop atTop :=
  tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun s _ ↦ by omega⟩

private def extremalBlock (M j : ℕ) : ℕ :=
  ((Finset.range (j + 1)).filter fun r ↦ extremalScale M r ≤ j).sup id

private lemma extremalBlock_eq_of_mem_Ico {M j k : ℕ} (hk1 : extremalScale M k ≤ j)
    (hk2 : j < extremalScale M (k + 1)) : extremalBlock M j = k :=
  le_antisymm (Finset.sup_le fun _ hu ↦ Nat.lt_succ_iff.1
    ((extremalScale_strictMono M).lt_iff_lt.1 ((Finset.mem_filter.1 hu).2.trans_lt hk2)))
    (Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_range.2
      (Nat.lt_succ_of_le ((extremalScale_strictMono M).id_le k |>.trans hk1)), hk1⟩))

private def extremalDigit (M p j : ℕ) : ℕ :=
  if j < M then QMC.digit 2 p (M - 1 - j)
  else if extremalBlock M j % 2 = 0 then 0 else (j - extremalScale M (extremalBlock M j)) % 2

private lemma extremalDigit_le_one (M p j : ℕ) : extremalDigit M p j ≤ 1 := by
  dsimp [extremalDigit]; split_ifs
  · exact Nat.lt_succ_iff.1 (QMC.digit_lt two_pos p _)
  · norm_num
  · exact Nat.lt_succ_iff.1 (Nat.mod_lt _ two_pos)

private lemma extremalDigit_even_block {M p s j : ℕ} (hj1 : extremalScale M (2 * s) ≤ j)
    (hj2 : j < extremalScale M (2 * s + 1)) : extremalDigit M p j = 0 := by
  have hjM : ¬ j < M :=
    not_lt.2 (((extremalScale_strictMono M).monotone (Nat.zero_le (2 * s))).trans hj1)
  simp [extremalDigit, hjM, extremalBlock_eq_of_mem_Ico hj1 hj2]

private lemma extremalDigit_odd_block {M p s j : ℕ} (hj1 : extremalScale M (2 * s + 1) ≤ j)
    (hj2 : j < extremalScale M (2 * s + 2)) :
    extremalDigit M p j = (j - extremalScale M (2 * s + 1)) % 2 := by
  have hjM : ¬ j < M :=
    not_lt.2 (((extremalScale_strictMono M).monotone (Nat.zero_le (2 * s + 1))).trans hj1)
  simp [extremalDigit, hjM, extremalBlock_eq_of_mem_Ico hj1 hj2]

private noncomputable def extremalPoint (M p : ℕ) : ℝ :=
  ∑' j : ℕ, (extremalDigit M p j : ℝ) / (2 : ℝ) ^ (j + 1)

private lemma hasSum_inv_two_pow_add (c : ℕ) :
    HasSum (fun u : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (u + c + 1)) (1 / (2 : ℝ) ^ c) := by
  have heq : (fun u : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (u + c + 1)) =
      fun u : ℕ ↦ (1 / (2 : ℝ) ^ (c + 1)) * (1 / 2 : ℝ) ^ u := by
    ext u; rw [show u + c + 1 = (c + 1) + u by omega, pow_add, one_div_pow]; ring
  rw [heq]
  convert (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (1 / (2 : ℝ) ^ (c + 1)) using 1
  rw [pow_succ']; ring

private lemma summable_tail_inv_two_pow (d : ℕ → ℕ) (hd : ∀ j, d j ≤ 1) (k : ℕ) :
    Summable (fun i : ℕ ↦ (d (k + i) : ℝ) / (2 : ℝ) ^ (i + 1)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
    (hasSum_inv_two_pow_add 0).summable
  simpa using div_le_div_of_nonneg_right
    ((by exact_mod_cast hd (k + i)) : (d (k + i) : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ _)

private lemma extremalPoint_mem_dyadicCell {M p : ℕ} (hp : p < 2 ^ M) :
    (p : ℝ) / (2 : ℝ) ^ M ≤ extremalPoint M p ∧
      extremalPoint M p < ((p + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M := by
  have hs_cast : Summable (fun j : ℕ ↦ (extremalDigit M p j : ℝ) / (2 : ℝ) ^ (j + 1)) := by
    simpa using summable_tail_inv_two_pow (extremalDigit M p) (extremalDigit_le_one M p) 0
  rw [extremalPoint, ← hs_cast.sum_add_tsum_nat_add M]
  have hhead : ∑ j ∈ Finset.range M, (extremalDigit M p j : ℝ) / (2 : ℝ) ^ (j + 1) =
      (p : ℝ) / (2 : ℝ) ^ M := by
    have hcongr : ∑ j ∈ Finset.range M, (extremalDigit M p j : ℝ) / (2 : ℝ) ^ (j + 1) =
        ∑ j ∈ Finset.range M,
          ((QMC.digit 2 p (M - 1 - j) : ℝ) * (2 : ℝ) ^ (M - 1 - j)) / (2 : ℝ) ^ M := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj; simp only [extremalDigit, hj, ↓reduceIte]
      rw [show (2 : ℝ) ^ M = (2 : ℝ) ^ (M - 1 - j) * (2 : ℝ) ^ (j + 1) from by
        rw [← pow_add]; congr 1; omega]; field_simp
    rw [hcongr, ← Finset.sum_div,
      Finset.sum_range_reflect (fun r ↦ (QMC.digit 2 p r : ℝ) * (2 : ℝ) ^ r) M]
    have hnat := congrArg (Nat.cast (R := ℝ)) (QMC.sum_digit_mul_pow one_lt_two hp)
    push_cast at hnat; rw [hnat]
  have hs_tail := (summable_nat_add_iff M).2 hs_cast
  have hzero : extremalDigit M p M = 0 :=
    extremalDigit_even_block (s := 0) (by simp [extremalScale]) (by simp [extremalScale]; omega)
  have htail_le : ∑' k : ℕ, (extremalDigit M p (k + M) : ℝ) / (2 : ℝ) ^ (k + M + 1) ≤
      1 / (2 : ℝ) ^ (M + 1) := by
    rw [hs_tail.tsum_eq_zero_add, zero_add, hzero, Nat.cast_zero, zero_div, zero_add,
      ← (hasSum_inv_two_pow_add (M + 1)).tsum_eq]
    refine ((summable_nat_add_iff 1).2 hs_tail).tsum_le_tsum (fun k ↦ ?_)
      (hasSum_inv_two_pow_add (M + 1)).summable
    rw [show k + 1 + M + 1 = k + (M + 1) + 1 by omega]
    exact div_le_div_of_nonneg_right (by exact_mod_cast extremalDigit_le_one M p _) (by positivity)
  have htail_nn : 0 ≤ ∑' k : ℕ, (extremalDigit M p (k + M) : ℝ) / (2 : ℝ) ^ (k + M + 1) :=
    tsum_nonneg fun _ ↦ by positivity
  have hlt : 1 / (2 : ℝ) ^ (M + 1) < 1 / (2 : ℝ) ^ M := by
    rw [pow_succ']; linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ M by positivity,
      show 1 / (2 * (2 : ℝ) ^ M) = (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ M) by ring]
  rw [hhead]; refine ⟨by linarith, ?_⟩; push_cast; rw [add_div]; linarith

private lemma extremalPoint_mem_Ico {M p : ℕ} (hp : p < 2 ^ M) :
    extremalPoint M p ∈ Set.Ico (0 : ℝ) 1 := by
  have hc := extremalPoint_mem_dyadicCell hp
  exact ⟨le_trans (by positivity) hc.1,
    hc.2.trans_le ((div_le_one (by positivity)).2 (by exact_mod_cast hp))⟩

private noncomputable def extremalTail (M p k : ℕ) : ℝ :=
  ∑' i : ℕ, (extremalDigit M p (k + i) : ℝ) / (2 : ℝ) ^ (i + 1)

private lemma distInt_two_pow_mul_extremalPoint (M p k : ℕ) :
    Real.distInt ((2 : ℝ) ^ k * extremalPoint M p) = Real.distInt (extremalTail M p k) := by
  have hs0 : Summable (fun j : ℕ ↦ (extremalDigit M p j : ℝ) / (2 : ℝ) ^ (j + 1)) := by
    simpa using summable_tail_inv_two_pow (extremalDigit M p) (extremalDigit_le_one M p) 0
  let Z : ℤ := ∑ j ∈ Finset.range k, (extremalDigit M p j : ℤ) * 2 ^ (k - 1 - j)
  have hmul : (2 : ℝ) ^ k * extremalPoint M p = extremalTail M p k + (Z : ℝ) := by
    rw [extremalPoint, ← tsum_mul_left, ← (hs0.mul_left ((2 : ℝ) ^ k)).sum_add_tsum_nat_add k]
    rw [show ∑ j ∈ Finset.range k, (2 : ℝ) ^ k * ((extremalDigit M p j : ℝ) / (2 : ℝ) ^ (j + 1)) =
        (Z : ℝ) from by
      dsimp [Z]; push_cast; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [show (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1 - j) * (2 : ℝ) ^ (j + 1) from by
        rw [← pow_add]; congr 1; omega]; field_simp,
      show ∑' i : ℕ, (2 : ℝ) ^ k * ((extremalDigit M p (i + k) : ℝ) / (2 : ℝ) ^ (i + k + 1)) =
        extremalTail M p k from by
      rw [extremalTail]; congr 1; ext i
      rw [add_comm i k, show k + i + 1 = k + (i + 1) by omega, pow_add]; field_simp,
      add_comm]
  rw [hmul, Real.distInt_add_intCast]

private lemma sum_Ico_inv_two_pow_sub_le (a m : ℕ) (ham : a ≤ m) :
    ∑ k ∈ Finset.Ico a m, (1 : ℝ) / (2 : ℝ) ^ (m - k) ≤ 1 := by
  have heq : ∑ k ∈ Finset.Ico a m, (1 : ℝ) / (2 : ℝ) ^ (m - k) =
      ∑ r ∈ Finset.range (m - a), (1 : ℝ) / (2 : ℝ) ^ (r + 1) := by
    rw [Finset.sum_Ico_eq_sum_range,
      ← Finset.sum_range_reflect (fun r ↦ (1 : ℝ) / (2 : ℝ) ^ (r + 1)) (m - a)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr; congr 2; omega
  rw [heq, sum_range_inv_two_pow_succ]
  linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (m - a) by positivity]

private lemma astashkin_upper_bound {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m) :
    vanDerCorputNonnormDisc (astashkinIndex t m) / Real.log (astashkinIndex t m : ℝ) ≤
      1 / (3 * Real.log 2) + 1 / ((m : ℝ) * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_lo := (log_astashkinIndex_bounds ⟨ht.1, ht.2.le⟩ hm).1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlog_pos : 0 < Real.log (astashkinIndex t m : ℝ) := lt_of_lt_of_le (by positivity) hlog_lo
  have hn1 : 1 ≤ astashkinIndex t m :=
    Nat.one_le_two_pow.trans (astashkinIndex_two_pow_le ht.1 m)
  rw [vanDerCorputNonnormDisc_eq_walshLebesgueConst]
  calc walshLebesgueConst (astashkinIndex t m) / Real.log (astashkinIndex t m : ℝ)
      ≤ (Real.log (astashkinIndex t m : ℝ) / (3 * Real.log 2) + 1) /
          Real.log (astashkinIndex t m : ℝ) :=
        div_le_div_of_nonneg_right (walshLebesgueConst_le_log_div_add_one hn1) hlog_pos.le
    _ = 1 / (3 * Real.log 2) + 1 / Real.log (astashkinIndex t m : ℝ) := by field_simp [hlog_pos.ne']
    _ ≤ 1 / (3 * Real.log 2) + 1 / ((m : ℝ) * Real.log 2) := by gcongr

private lemma extremalTail_even_le {M p s k : ℕ} (h1 : extremalScale M (2 * s) ≤ k)
    (h2 : k < extremalScale M (2 * s + 1)) :
    extremalTail M p k ≤ 1 / (2 : ℝ) ^ (extremalScale M (2 * s + 1) - k) := by
  set m := extremalScale M (2 * s + 1)
  have hs_tail := summable_tail_inv_two_pow (extremalDigit M p) (extremalDigit_le_one M p) k
  rw [extremalTail, ← hs_tail.sum_add_tsum_nat_add (m - k),
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_range] at hi
      rw [extremalDigit_even_block (s := s) (by omega) (by omega), Nat.cast_zero, zero_div],
    zero_add, ← (hasSum_inv_two_pow_add (m - k)).tsum_eq]
  exact ((summable_nat_add_iff (m - k)).2 hs_tail).tsum_le_tsum
    (fun _ ↦ div_le_div_of_nonneg_right
      (by exact_mod_cast extremalDigit_le_one M p _) (by positivity))
    (hasSum_inv_two_pow_add (m - k)).summable

private lemma extremalPoint_even_tendsto {M p : ℕ} (hp : p < 2 ^ M) :
    Tendsto (fun s : ℕ ↦
      vanDerCorputNonnormDisc (astashkinIndex (extremalPoint M p) (extremalScale M (2 * s + 1))) /
        Real.log (astashkinIndex (extremalPoint M p) (extremalScale M (2 * s + 1)) : ℝ))
      atTop (𝓝 0) := by
  set t : ℝ := extremalPoint M p
  have ht_Ico := extremalPoint_mem_Ico hp
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_Ico.1, ht_Ico.2.le⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbd := (tendsto_const_div_mul_log (1 / 2) (tendsto_atTop_add_const_right _ 4
    (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two))).add
    (tendsto_const_div_mul_log (7 / 2) (tendsto_natCast_atTop_atTop.comp
      ((extremalScale_strictMono M).tendsto_atTop.comp (tendsto_two_mul_add 1))))
  rw [add_zero] at hbd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd
    (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun s ↦ ?_)
  · have hm1 : 1 ≤ extremalScale M (2 * s + 1) := by have := extremalScale_ge_eight M (2 * s); omega
    obtain ⟨hlog_lo, _⟩ := log_astashkinIndex_bounds ht_Icc hm1
    have hm_pos : (0 : ℝ) < (extremalScale M (2 * s + 1) : ℝ) := by exact_mod_cast hm1
    exact div_nonneg (vanDerCorputNonnormDisc_nonneg _) (le_trans (by positivity) hlog_lo)
  · set a := extremalScale M (2 * s); set m := extremalScale M (2 * s + 1)
    have ham : a ≤ m := (extremalScale_strictMono M).monotone (Nat.le_succ (2 * s))
    have hm1 : 1 ≤ m := by have := extremalScale_ge_eight M (2 * s); omega
    have hsum_le : ∑ k ∈ Finset.range m, Real.distInt ((2 : ℝ) ^ k * t) ≤ (a : ℝ) / 2 + 1 := by
      rw [← Finset.sum_range_add_sum_Ico (fun k ↦ Real.distInt ((2 : ℝ) ^ k * t)) ham]
      refine add_le_add ((Finset.sum_le_sum fun _ _ ↦ Real.distInt_le_half _).trans_eq
          (by simp; ring)) ((Finset.sum_le_sum fun k hk ↦ ?_).trans
        (sum_Ico_inv_two_pow_sub_le a m ham))
      rw [Finset.mem_Ico] at hk; rw [distInt_two_pow_mul_extremalPoint]
      have htail_nn : 0 ≤ extremalTail M p k := tsum_nonneg fun _ ↦ by positivity
      exact (Real.distInt_le_abs _).trans
        (by rw [abs_of_nonneg htail_nn]; exact extremalTail_even_le hk.1 hk.2)
    have hdisc_le : vanDerCorputNonnormDisc (astashkinIndex t m) ≤ (a : ℝ) / 2 + 7 / 2 := by
      linarith [(abs_le.1 (abs_vanDerCorputNonnormDisc_astashkinIndex_sub_sum_le ht_Ico m)).2]
    obtain ⟨hlog_lo, _⟩ := log_astashkinIndex_bounds ht_Icc hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have ha_div_m : (a : ℝ) / (m : ℝ) ≤ 1 / (2 * (s : ℝ) + 4) := by
      have hm_eq : (m : ℝ) = (2 * (s : ℝ) + 4) * ((a : ℝ) + 2) := by
        change (extremalScale M (2 * s + 1) : ℝ) = _; rw [extremalScale]; push_cast; ring
      rw [hm_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0 : ℝ) ≤ (a : ℝ) by positivity]
    calc vanDerCorputNonnormDisc (astashkinIndex t m) / Real.log (astashkinIndex t m : ℝ)
        ≤ ((a : ℝ) / 2 + 7 / 2) / ((m : ℝ) * Real.log 2) :=
          div_le_div₀ (by positivity) hdisc_le (by positivity) hlog_lo
      _ = ((a : ℝ) / (m : ℝ)) / (2 * Real.log 2) + (7 / 2) / ((m : ℝ) * Real.log 2) := by
          field_simp
      _ ≤ (1 / (2 * (s : ℝ) + 4)) / (2 * Real.log 2) + (7 / 2) / ((m : ℝ) * Real.log 2) := by
          gcongr
      _ = (1 / 2) / ((2 * (s : ℝ) + 4) * Real.log 2) + (7 / 2) / ((m : ℝ) * Real.log 2) := by
          field_simp

private noncomputable def altSeq (u : ℕ) : ℝ :=
  ∑' i : ℕ, (((u + i) % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (i + 1)

private lemma summable_altSeq (u : ℕ) :
    Summable (fun i : ℕ ↦ (((u + i) % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (i + 1)) :=
  summable_tail_inv_two_pow (fun n ↦ n % 2) (fun n ↦ Nat.lt_succ_iff.1 (Nat.mod_lt n two_pos)) u

private lemma altSeq_zero : altSeq 0 = 1 / 3 := by
  have hpart : ∀ N : ℕ,
      ∑ i ∈ Finset.range (2 * N), (((0 + i) % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (i + 1) =
        ∑ k ∈ Finset.range N, (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, zero_add, Nat.mul_mod_right,
        Nat.cast_zero, zero_div, add_zero, zero_add, Nat.mul_add_mod,
        show (1 % 2 : ℕ) = 1 by decide, Nat.cast_one, show 2 * N + 1 + 1 = 2 + 2 * N by omega,
        pow_add, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, one_div_pow]; ring
  have ht1 : Tendsto
      (fun N : ℕ ↦ ∑ i ∈ Finset.range (2 * N), (((0 + i) % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (i + 1))
      atTop (𝓝 (altSeq 0)) :=
    (summable_altSeq 0).hasSum.tendsto_sum_nat.comp
      (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun N _ ↦ by omega⟩)
  have hgeom := ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
    (by norm_num)).mul_left (1 / 4 : ℝ)).hasSum.tendsto_sum_nat
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    show (1 / 4 : ℝ) * (1 - 1 / 4)⁻¹ = 1 / 3 by norm_num] at hgeom
  simp_rw [hpart] at ht1; exact tendsto_nhds_unique ht1 hgeom

private lemma distInt_altSeq (u : ℕ) : Real.distInt (altSeq u) = 1 / 3 := by
  rcases Nat.mod_two_eq_zero_or_one u with hu | hu
  · have heq : altSeq u = altSeq 0 := by
      dsimp [altSeq]; congr 1; ext i; rw [show (u + i) % 2 = (0 + i) % 2 by omega]
    rw [heq, altSeq_zero]; exact distInt_eq_self_of_Icc_zero_half (by norm_num) (by norm_num)
  · have hsum1 : altSeq u + altSeq 0 = 1 := by
      rw [altSeq, altSeq, ← (summable_altSeq u).tsum_add (summable_altSeq 0),
        ← (by simpa using (hasSum_inv_two_pow_add 0).tsum_eq :
          ∑' u : ℕ, (1 : ℝ) / (2 : ℝ) ^ (u + 1) = 1)]
      congr 1; ext i
      rw [← add_div, show (((u + i) % 2 : ℕ) : ℝ) + (((0 + i) % 2 : ℕ) : ℝ) = 1 by
        exact_mod_cast (by omega : (u + i) % 2 + (0 + i) % 2 = 1)]
    rw [show altSeq u = 2 / 3 by linarith [altSeq_zero],
      distInt_eq_one_sub_of_Icc_half_one (by norm_num) (by norm_num)]; norm_num

private lemma abs_extremalTail_sub_altSeq_le {M p s k : ℕ}
    (h1 : extremalScale M (2 * s + 1) ≤ k) (h2 : k < extremalScale M (2 * s + 2)) :
    |extremalTail M p k - altSeq (k - extremalScale M (2 * s + 1))| ≤
      1 / (2 : ℝ) ^ (extremalScale M (2 * s + 2) - k) := by
  set b := extremalScale M (2 * s + 1); set m := extremalScale M (2 * s + 2)
  have hs_tail := summable_tail_inv_two_pow (extremalDigit M p) (extremalDigit_le_one M p) k
  have hs_alt := summable_altSeq (k - b)
  rw [extremalTail, altSeq, ← hs_tail.sum_add_tsum_nat_add (m - k),
    ← hs_alt.sum_add_tsum_nat_add (m - k), show
      ∑ i ∈ Finset.range (m - k), (extremalDigit M p (k + i) : ℝ) / (2 : ℝ) ^ (i + 1) =
        ∑ i ∈ Finset.range (m - k), ((((k - b) + i) % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (i + 1) from
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_range] at hi; rw [extremalDigit_odd_block (s := s) (by omega) (by omega),
          show k + i - b = k - b + i by omega],
    add_sub_add_left_eq_sub]
  have hsub1 := (summable_nat_add_iff (m - k)).2 hs_tail
  have hsub2 := (summable_nat_add_iff (m - k)).2 hs_alt
  rw [← hsub1.tsum_sub hsub2]
  have hnorm : |∑' u : ℕ,
      ((extremalDigit M p (k + (u + (m - k))) : ℝ) / (2 : ℝ) ^ (u + (m - k) + 1) -
        (((k - b + (u + (m - k))) % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (u + (m - k) + 1))| ≤
      ∑' u : ℕ, |(extremalDigit M p (k + (u + (m - k))) : ℝ) / (2 : ℝ) ^ (u + (m - k) + 1) -
        (((k - b + (u + (m - k))) % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (u + (m - k) + 1)| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hsub1.sub hsub2).norm
  refine hnorm.trans (((hsub1.sub hsub2).norm.tsum_le_tsum (fun u ↦ ?_)
    (hasSum_inv_two_pow_add (m - k)).summable).trans_eq (hasSum_inv_two_pow_add (m - k)).tsum_eq)
  rw [← sub_div, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (u + (m - k) + 1))]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have ha0 : (0 : ℝ) ≤ (extremalDigit M p (k + (u + (m - k))) : ℝ) := Nat.cast_nonneg _
  have ha1 : (extremalDigit M p (k + (u + (m - k))) : ℝ) ≤ 1 := by
    exact_mod_cast extremalDigit_le_one M p _
  have hb0 : (0 : ℝ) ≤ (((k - b + (u + (m - k))) % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hb1 : (((k - b + (u + (m - k))) % 2 : ℕ) : ℝ) ≤ 1 := by
    exact_mod_cast Nat.lt_succ_iff.1 (Nat.mod_lt _ two_pos)
  rw [abs_le]; constructor <;> linarith

private lemma extremalPoint_odd_lower_tendsto {M p : ℕ} (hp : p < 2 ^ M) :
    ∃ lower : ℕ → ℝ, Tendsto lower atTop (𝓝 (1 / (3 * Real.log 2))) ∧
      ∀ s : ℕ, lower s ≤ vanDerCorputNonnormDisc
          (astashkinIndex (extremalPoint M p) (extremalScale M (2 * s + 2))) /
        Real.log (astashkinIndex (extremalPoint M p) (extremalScale M (2 * s + 2)) : ℝ) := by
  set t : ℝ := extremalPoint M p
  have ht_Ico := extremalPoint_mem_Ico hp
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_Ico.1, ht_Ico.2.le⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let lower : ℕ → ℝ := fun s ↦
    (((extremalScale M (2 * s + 2) - extremalScale M (2 * s + 1) : ℕ) : ℝ) / 3 - 7 / 2) /
      (((extremalScale M (2 * s + 2) : ℝ) + 1) * Real.log 2)
  refine ⟨lower, ?_, fun s ↦ ?_⟩
  · have hscale : Tendsto (fun s : ℕ ↦ (extremalScale M (2 * s + 2) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        ((extremalScale_strictMono M).tendsto_atTop.comp (tendsto_two_mul_add 2))
    have hb_div_m : Tendsto
        (fun s : ℕ ↦ (extremalScale M (2 * s + 1) : ℝ) / (extremalScale M (2 * s + 2) : ℝ))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_div_atTop 1 (tendsto_atTop_add_const_right _ 5
          (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)))
        (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun s ↦ ?_)
      have hm_eq : (extremalScale M (2 * s + 2) : ℝ) =
          (2 * (s : ℝ) + 5) * ((extremalScale M (2 * s + 1) : ℝ) + 2) := by
        change ((extremalScale M ((2 * s + 1) + 1) : ℕ) : ℝ) = _
        rw [extremalScale]; push_cast; ring
      rw [hm_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0 : ℝ) ≤ (extremalScale M (2 * s + 1) : ℝ) by positivity]
    have hlim := (((tendsto_const_nhds (x := (1 : ℝ)).sub hb_div_m).div_const 3).sub
      (tendsto_const_div_atTop (7 / 2) hscale)).div ((tendsto_const_nhds (x := (1 : ℝ)).add
        (tendsto_inv_atTop_zero.comp hscale)).mul_const (Real.log 2)) (by positivity)
    rw [show ((1 - 0 : ℝ) / 3 - 0) / ((1 + 0) * Real.log 2) =
      1 / (3 * Real.log 2) by ring] at hlim
    refine hlim.congr fun s ↦ ?_
    have hle : extremalScale M (2 * s + 1) ≤ extremalScale M (2 * s + 2) :=
      (extremalScale_strictMono M).monotone (Nat.le_succ _)
    have hm_pos : (extremalScale M (2 * s + 2) : ℝ) ≠ 0 := by
      have hm8 : 8 ≤ extremalScale M (2 * s + 2) := extremalScale_ge_eight M (2 * s + 1)
      exact_mod_cast (by omega : extremalScale M (2 * s + 2) ≠ 0)
    dsimp only [lower, Pi.div_apply, Function.comp_apply]; rw [Nat.cast_sub hle]; field_simp
  · set b := extremalScale M (2 * s + 1); set m := extremalScale M (2 * s + 2)
    have hbm : b ≤ m := (extremalScale_strictMono M).monotone (Nat.le_succ _)
    have hb8 : 8 ≤ b := extremalScale_ge_eight M (2 * s)
    have hm_eq : m = (2 * s + 5) * (b + 2) := by
      change extremalScale M (2 * s + 2) = _; rw [extremalScale]
    have hm1 : 1 ≤ m := by omega
    have hsum_ge : ((m - b : ℕ) : ℝ) / 3 - 1 ≤
        ∑ k ∈ Finset.range m, Real.distInt ((2 : ℝ) ^ k * t) := by
      have hsub : ∑ k ∈ Finset.Ico b m, Real.distInt ((2 : ℝ) ^ k * t) ≤
          ∑ k ∈ Finset.range m, Real.distInt ((2 : ℝ) ^ k * t) := by
        rw [← Finset.sum_range_add_sum_Ico _ hbm]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ Real.distInt_nonneg _)
      have hsum : ∑ k ∈ Finset.Ico b m, (1 / 3 - (1 : ℝ) / (2 : ℝ) ^ (m - k)) ≤
          ∑ k ∈ Finset.Ico b m, Real.distInt ((2 : ℝ) ^ k * t) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk; rw [distInt_two_pow_mul_extremalPoint]
        have hdiff := abs_distInt_sub_le (extremalTail M p k) (altSeq (k - b))
        rw [distInt_altSeq] at hdiff
        linarith [(abs_le.1 (hdiff.trans (abs_extremalTail_sub_altSeq_le hk.1 hk.2))).1]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
      linarith [sum_Ico_inv_two_pow_sub_le b m hbm]
    have hdisc_ge : ((m - b : ℕ) : ℝ) / 3 - 7 / 2 ≤
        vanDerCorputNonnormDisc (astashkinIndex t m) := by
      linarith [(abs_le.1 (abs_vanDerCorputNonnormDisc_astashkinIndex_sub_sum_le ht_Ico m)).1]
    have hnum_nn : 0 ≤ ((m - b : ℕ) : ℝ) / 3 - 7 / 2 := by
      have : 5 * (b + 2) ≤ m := by rw [hm_eq]; exact Nat.mul_le_mul_right _ (by omega)
      have hmb_r : (32 : ℝ) ≤ ((m - b : ℕ) : ℝ) := by exact_mod_cast (by omega : 32 ≤ m - b)
      linarith
    obtain ⟨hlog_lo, hlog_hi⟩ := log_astashkinIndex_bounds ht_Icc hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    exact div_le_div₀ (hnum_nn.trans hdisc_ge) hdisc_ge
      (lt_of_lt_of_le (by positivity) hlog_lo) hlog_hi

private lemma extremalPoint_liminf_limsup {M p : ℕ} (hp : p < 2 ^ M) :
    Filter.liminf (fun m : ℕ ↦ vanDerCorputNonnormDisc (astashkinIndex (extremalPoint M p) m) /
        Real.log (astashkinIndex (extremalPoint M p) m : ℝ)) Filter.atTop = 0 ∧
      Filter.limsup (fun m : ℕ ↦ vanDerCorputNonnormDisc (astashkinIndex (extremalPoint M p) m) /
        Real.log (astashkinIndex (extremalPoint M p) m : ℝ))
        Filter.atTop = 1 / (3 * Real.log 2) := by
  set t : ℝ := extremalPoint M p
  let f : ℕ → ℝ := fun m ↦
    vanDerCorputNonnormDisc (astashkinIndex t m) / Real.log (astashkinIndex t m : ℝ)
  have ht_Ico := extremalPoint_mem_Ico hp
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hf_nn : ∀ m : ℕ, 0 ≤ f m := fun m ↦ div_nonneg (vanDerCorputNonnormDisc_nonneg _)
    (Real.log_nonneg (by
      exact_mod_cast Nat.one_le_two_pow.trans (astashkinIndex_two_pow_le ht_Ico.1 m)))
  have hBdd_ge : atTop.IsBoundedUnder (· ≥ ·) f :=
    ⟨0, eventually_map.2 (Eventually.of_forall hf_nn)⟩
  have hCob_le : atTop.IsCoboundedUnder (· ≤ ·) f :=
    ⟨0, fun _ hb ↦ let ⟨N, hN⟩ := eventually_atTop.1 hb; (hf_nn N).trans (hN N le_rfl)⟩
  have hBdd_le : atTop.IsBoundedUnder (· ≤ ·) f :=
    ⟨1 / (3 * Real.log 2) + 1 / Real.log 2, eventually_map.2 (eventually_atTop.2 ⟨1, fun m hm ↦
      (astashkin_upper_bound ht_Ico hm).trans (by
        gcongr; exact le_mul_of_one_le_left hlog2.le (by exact_mod_cast hm))⟩)⟩
  have hliminf_ge : 0 ≤ Filter.liminf f atTop :=
    Filter.le_liminf_of_le hBdd_le.isCoboundedUnder_ge (Eventually.of_forall hf_nn)
  have hliminf_le : Filter.liminf f atTop ≤ 0 := by
    refine Filter.liminf_le_of_le hBdd_ge fun b hb ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨N, hN⟩ := eventually_atTop.1 hb
    obtain ⟨S₁, hS₁⟩ := eventually_atTop.1 (tendsto_atTop.1
      ((extremalScale_strictMono M).tendsto_atTop.comp (tendsto_two_mul_add 1)) N)
    obtain ⟨S₂, hS₂⟩ := Metric.tendsto_atTop.1 (extremalPoint_even_tendsto hp) ε hε
    have hdist := hS₂ (max S₁ S₂) (le_max_right _ _); rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    exact (hN _ (hS₁ (max S₁ S₂) (le_max_left _ _))).trans hdist.2.le
  have hlimsup_ge : 1 / (3 * Real.log 2) ≤ Filter.limsup f atTop := by
    obtain ⟨lower, hlower_lim, hle_seq⟩ := extremalPoint_odd_lower_tendsto hp
    refine Filter.le_limsup_of_le hBdd_le fun b hb ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [← sub_le_iff_le_add]
    obtain ⟨N, hN⟩ := eventually_atTop.1 hb
    obtain ⟨S₁, hS₁⟩ := eventually_atTop.1 (tendsto_atTop.1
      ((extremalScale_strictMono M).tendsto_atTop.comp (tendsto_two_mul_add 2)) N)
    obtain ⟨S₂, hS₂⟩ := Metric.tendsto_atTop.1 hlower_lim ε hε
    have hdist := hS₂ (max S₁ S₂) (le_max_right _ _); rw [Real.dist_eq, abs_lt] at hdist
    exact le_trans (by linarith [hdist.1])
      ((hle_seq (max S₁ S₂)).trans (hN _ (hS₁ (max S₁ S₂) (le_max_left _ _))))
  have hlimsup_le : Filter.limsup f atTop ≤ 1 / (3 * Real.log 2) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ Filter.limsup_le_of_le hCob_le ?_
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.1
      (tendsto_const_div_mul_log 1 tendsto_natCast_atTop_atTop) ε hε
    refine eventually_atTop.2 ⟨max M₀ 1, fun m hm ↦ ?_⟩
    have hdist := hM₀ m (le_trans (le_max_left _ _) hm)
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    exact (astashkin_upper_bound ht_Ico (le_trans (le_max_right _ _) hm)).trans
      (by linarith [hdist.2])
  exact ⟨le_antisymm hliminf_le hliminf_ge, le_antisymm hlimsup_le hlimsup_ge⟩

/-- **Astashkin–Semenov Theorem 5 Item 3** (`main.tex`, L170):
there exists a dense subset `A ⊆ [0, 1]` such that for every `t ∈ A`,
`liminf d_{n_t(m)} / log n_t(m) = 0` and `limsup d_{n_t(m)} / log n_t(m) = 1 / (3 log 2)`. -/
theorem astashkin_dense_extremal :
    ∃ A ⊆ Set.Icc (0 : ℝ) 1,
      (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ A, a ≤ t ∧ t ≤ b) ∧
      Dense (Subtype.val ⁻¹' A : Set (Set.Icc (0 : ℝ) 1)) ∧
      ∀ t ∈ A, Filter.liminf (fun m : ℕ ↦
          vanDerCorputNonnormDisc (astashkinIndex t m) / Real.log (astashkinIndex t m : ℝ))
          Filter.atTop = 0 ∧
        Filter.limsup (fun m : ℕ ↦
          vanDerCorputNonnormDisc (astashkinIndex t m) / Real.log (astashkinIndex t m : ℝ))
          Filter.atTop = 1 / (3 * Real.log 2) := by
  let A : Set ℝ := {t | ∃ M p : ℕ, p < 2 ^ M ∧ t = extremalPoint M p}
  have hA_sub : A ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro t ⟨M, p, hp, rfl⟩; have hIco := extremalPoint_mem_Ico hp; exact ⟨hIco.1, hIco.2.le⟩
  have hA_int : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ A, a ≤ t ∧ t ≤ b := by
    intro a b ha hab hb
    have hba : 0 < b - a := sub_pos.2 hab
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (2 / (b - a)) (by norm_num : (1 : ℝ) < 2)
    set p : ℕ := Nat.floor (a * (2 : ℝ) ^ M) + 1
    have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    have hp_lo : a < (p : ℝ) / (2 : ℝ) ^ M := by
      rw [lt_div_iff₀ h2M_pos]; dsimp [p]; push_cast; exact Nat.lt_floor_add_one _
    have hp1_hi : ((p + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M < b := by
      rw [div_lt_iff₀ h2M_pos]
      have h2_lt : 2 < (2 : ℝ) ^ M * (b - a) := (div_lt_iff₀ hba).1 hM
      have hfl := Nat.floor_le (mul_nonneg ha h2M_pos.le)
      dsimp [p]; push_cast; linarith
    have hp_lt : p < 2 ^ M := by
      have hp1_nat : p + 1 < 2 ^ M := by
        exact_mod_cast (show ((p + 1 : ℕ) : ℝ) < (2 : ℝ) ^ M from
          ((div_lt_iff₀ h2M_pos).1 hp1_hi).trans_le
            ((mul_le_mul_of_nonneg_right hb h2M_pos.le).trans_eq (one_mul _)))
      omega
    have hcell := extremalPoint_mem_dyadicCell hp_lt
    exact ⟨extremalPoint M p, ⟨M, p, hp_lt, rfl⟩, hp_lo.le.trans hcell.1,
      hcell.2.le.trans hp1_hi.le⟩
  have hA_dense : Dense (Subtype.val ⁻¹' A : Set (Set.Icc (0 : ℝ) 1)) := by
    rw [Metric.dense_iff]; intro x r hr
    let a : ℝ := max 0 (x.1 - r / 2); let b : ℝ := min 1 (x.1 + r / 2)
    have hab : a < b := by
      dsimp [a, b]; rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨by norm_num, by linarith [x.2.1]⟩, ⟨by linarith [x.2.2], by linarith⟩⟩
    obtain ⟨t, htA, hat, htb⟩ := hA_int a b (le_max_left 0 _) hab (min_le_left 1 _)
    refine ⟨⟨t, hA_sub htA⟩, ?_, htA⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;>
      linarith [le_max_right (0 : ℝ) (x.1 - r / 2), min_le_right (1 : ℝ) (x.1 + r / 2)]
  refine ⟨A, hA_sub, hA_int, hA_dense, ?_⟩
  rintro t ⟨M, p, hp, rfl⟩; exact extremalPoint_liminf_limsup hp

end Papers.arxiv_2412_03164
