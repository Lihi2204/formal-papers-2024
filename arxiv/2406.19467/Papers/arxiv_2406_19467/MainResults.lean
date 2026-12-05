module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ivanov, Emanuele Viola, "Resilient
   functions: Optimized, simplified, and generalized", arXiv:2406.19467,
   https://arxiv.org/abs/2406.19467. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19467.BalancingCircuit
public import Papers.arxiv_2406_19467.Defs
public import Papers.arxiv_2406_19467.ExpanderAndRS
public import Papers.arxiv_2406_19467.MatchKKL
public import Papers.arxiv_2406_19467.NonExplicitGenerator
public import Papers.arxiv_2406_19467.Resilience
public import Papers.arxiv_2406_19467.SamplerToBias
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Results: Non-Explicit Monotone Depth-3 Resilient Circuits (Theorem 2)

Formalizes the non-explicit headline theorem of `AL_june26.tex` (`arXiv:2406.19467`) together
with shared analytic alignment helpers and concrete joint-hypothesis non-vacuity witnesses:

- **Theorem 2 (`thm_resilient_balanced_main`, `thm_resilient_balanced_main_rpow`,
  `thm:resilient_balanced-main`, `AL_june26.tex:160-165`)**: non-explicit monotone depth-3
  polynomial-size circuits that are `(1920 · ln² n / n)`-tradeoff resilient under the uniform
  distribution with bias `O((ln n)^6 / n)` (hence `n^(-1 + o(1))`).
- Shared real-analytic helpers (`abs_pow_sub_half_le`, `pow_le_factorial_two_mul`,
  `exists_log_pow_six_le_rpow`) reused in `Papers.arxiv_2406_19467.ExplicitMain` for Theorem 4.
- Concrete joint-hypothesis non-vacuity theorems (`nonvacuity_lem_al_trick`,
  `nonvacuity_rs_design_repaired`).
-/

public section

namespace Papers.arxiv_2406_19467

open Finset
open Cslib.BitString
open Cslib.Circuits
open Cslib.Circuits.Boolean
open Cslib.Probability
open Cslib.Probability.PMF
open scoped BigOperators

/-! ### Elementary Real and Combinatorial Helpers -/

/-- Exact closeness of `(1 - p) ^ u` to `1 / 2` whenever `ln 2 - η ≤ u · p ≤ ln 2` with
`p, η ∈ (0, 1/2]`. -/
theorem abs_pow_sub_half_le {u : ℕ} {p η : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (hlo : Real.log 2 - η ≤ (u : ℝ) * p) (hhi : (u : ℝ) * p ≤ Real.log 2) :
    |(1 - p) ^ u - 1 / 2| ≤ p + η := by
  have h1p_nn : 0 ≤ 1 - p := by linarith
  have hexp_ln2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  have hupper : (1 - p) ^ u ≤ 1 / 2 + η := by
    have hexp_η : Real.exp η ≤ 1 + 2 * η := by
      have h1 : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
      have h2 : Real.exp η ≤ (1 - η)⁻¹ := by
        rw [le_inv_comm₀ (Real.exp_pos η) (by linarith), ← Real.exp_neg]; exact h1
      have h3 : (1 - η)⁻¹ ≤ 1 + 2 * η := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        have : (1 - η) * (1 + 2 * η) - 1 = η * (1 - 2 * η) := by ring
        nlinarith
      exact h2.trans h3
    calc (1 - p) ^ u ≤ (Real.exp (-p)) ^ u :=
          pow_le_pow_left₀ h1p_nn (by linarith [Real.add_one_le_exp (-p)]) u
      _ = Real.exp (-((u : ℝ) * p)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-Real.log 2 + η) := Real.exp_le_exp.mpr (by linarith)
      _ = (1 / 2 : ℝ) * Real.exp η := by rw [Real.exp_add, hexp_ln2]
      _ ≤ (1 / 2 : ℝ) * (1 + 2 * η) := mul_le_mul_of_nonneg_left hexp_η (by norm_num)
      _ = 1 / 2 + η := by ring
  have hlower : 1 / 2 - p ≤ (1 - p) ^ u := by
    have h1p_ge : Real.exp (-p * (1 + 2 * p)) ≤ 1 - p := by
      have h1 : 1 + p * (1 + 2 * p) ≤ Real.exp (p * (1 + 2 * p)) := by
        linarith [Real.add_one_le_exp (p * (1 + 2 * p))]
      have h2 : 1 ≤ (1 - p) * (1 + p * (1 + 2 * p)) := by
        have : (1 - p) * (1 + p * (1 + 2 * p)) - 1 = p ^ 2 * (1 - 2 * p) := by ring
        have hnn : 0 ≤ p ^ 2 * (1 - 2 * p) := mul_nonneg (sq_nonneg p) (by linarith)
        linarith
      have h3 : (1 + p * (1 + 2 * p))⁻¹ ≤ 1 - p := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
      calc Real.exp (-p * (1 + 2 * p)) = (Real.exp (p * (1 + 2 * p)))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
        _ ≤ (1 + p * (1 + 2 * p))⁻¹ := inv_anti₀ (by positivity) h1
        _ ≤ 1 - p := h3
    have hln2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    calc 1 / 2 - p ≤ (1 / 2 : ℝ) * (1 - 2 * Real.log 2 * p) := by nlinarith
      _ ≤ (1 / 2 : ℝ) * Real.exp (-2 * Real.log 2 * p) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-2 * Real.log 2 * p)])
            (by norm_num)
      _ = Real.exp (-Real.log 2 * (1 + 2 * p)) := by
          rw [← hexp_ln2, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-((u : ℝ) * p) * (1 + 2 * p)) :=
          Real.exp_le_exp.mpr (by nlinarith)
      _ = (Real.exp (-p * (1 + 2 * p))) ^ u := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 - p) ^ u := pow_le_pow_left₀ (Real.exp_pos _).le h1p_ge u
  rw [abs_le]
  constructor <;> linarith

/-- Elementary factorial lower bound: `m ^ m ≤ (2 * m)!`. -/
theorem pow_le_factorial_two_mul (m : ℕ) : m ^ m ≤ Nat.factorial (2 * m) := by
  have hprod : ∀ n : ℕ, ∏ i ∈ Finset.range n, (i + 1) = Nat.factorial n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]
  rw [← hprod (2 * m)]
  have hsub : Finset.Ico m (2 * m) ⊆ Finset.range (2 * m) := fun i hi =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  calc m ^ m = ∏ _i ∈ Finset.Ico m (2 * m), m := by
        rw [Finset.prod_const, Nat.card_Ico, show 2 * m - m = m by omega]
    _ ≤ ∏ i ∈ Finset.Ico m (2 * m), (i + 1) :=
        Finset.prod_le_prod fun i hi => by have := (Finset.mem_Ico.mp hi).1; omega
    _ ≤ ∏ i ∈ Finset.range (2 * m), (i + 1) :=
        Finset.prod_le_prod_of_subset_of_one_le hsub fun i _ _ => by omega

/-- Degree-5 Taylor lower bound `x ^ 5 / 120 ≤ exp x` for `0 ≤ x`. -/
private theorem pow_five_div_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 5 / 120 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 6
  have h5 :
      x ^ 5 / (Nat.factorial 5 : ℝ) ≤ ∑ i ∈ Finset.range 6, x ^ i / (Nat.factorial i : ℝ) :=
    Finset.single_le_sum (f := fun i => x ^ i / (Nat.factorial i : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))
  have hfac : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [hfac] at h5
  exact h5.trans h

/-- Elementary induction bound `25 * (2 * k + 1) ^ 4 ≤ 2 ^ k` for `k ≥ 40`. -/
private theorem poly_le_two_pow_ge40 {k : ℕ} (hk : 40 ≤ k) :
    25 * (2 * k + 1) ^ 4 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ihm =>
    rw [pow_succ' 2 m]
    have hlin : 10 * (2 * (m + 1) + 1) ≤ 11 * (2 * m + 1) := by omega
    have hpow4 : (10 * (2 * (m + 1) + 1)) ^ 4 ≤ (11 * (2 * m + 1)) ^ 4 :=
      Nat.pow_le_pow_left hlin 4
    have hstep : (2 * (m + 1) + 1) ^ 4 ≤ 2 * (2 * m + 1) ^ 4 := by
      have h1 : 10000 * (2 * (m + 1) + 1) ^ 4 ≤ 14641 * (2 * m + 1) ^ 4 := by
        simpa [mul_pow] using hpow4
      omega
    calc 25 * (2 * (m + 1) + 1) ^ 4 ≤ 25 * (2 * (2 * m + 1) ^ 4) := Nat.mul_le_mul_left 25 hstep
      _ = 2 * (25 * (2 * m + 1) ^ 4) := by ring
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ihm

/-- Constructive asymptotic absorption: for any `C ≥ 0` and `ε > 0`, there exists `N₀` such that
`C · (ln n)^6 / n ≤ n^(-(1 - ε))` for all `n ≥ N₀`. -/
theorem exists_log_pow_six_le_rpow (C : ℝ) (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      C * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) ≤ (n : ℝ) ^ (-(1 - ε)) := by
  set B : ℝ := max 1 (C * (12 / ε) ^ 6)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_ge : C * (12 / ε) ^ 6 ≤ B := le_max_right _ _
  refine ⟨max 2 (Nat.ceil (B ^ (2 / ε))), fun n hn => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_le : Real.log (n : ℝ) ≤ (12 / ε) * (n : ℝ) ^ (ε / 12) := by
    have h1 : Real.log ((n : ℝ) ^ (ε / 12)) ≤ (n : ℝ) ^ (ε / 12) := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (ε / 12))]
    rw [Real.log_rpow hn_pos] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 12 / ε)
    have hcancel : (12 / ε) * (ε / 12 * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
      field_simp [hε.ne']
    linarith
  have hlog6 : (Real.log (n : ℝ)) ^ 6 ≤ (12 / ε) ^ 6 * (n : ℝ) ^ (ε / 2) := by
    calc (Real.log (n : ℝ)) ^ 6
        ≤ ((12 / ε) * (n : ℝ) ^ (ε / 12)) ^ 6 := pow_le_pow_left₀ hlog_nn hlog_le 6
      _ = (12 / ε) ^ 6 * ((n : ℝ) ^ (ε / 12)) ^ 6 := mul_pow _ _ 6
      _ = (12 / ε) ^ 6 * (n : ℝ) ^ (ε / 2) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (ε / 12)) 6, ← Real.rpow_mul hn_pos.le]
          congr 2; norm_num; ring
  have hB_le_n : B ≤ (n : ℝ) ^ (ε / 2) := by
    have hceil : B ^ (2 / ε) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hn)
    have hrpow :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hceil (by positivity : 0 ≤ ε / 2)
    rw [← Real.rpow_mul (by linarith : 0 ≤ B),
      show (2 / ε) * (ε / 2) = 1 by field_simp [hε.ne'], Real.rpow_one] at hrpow
    exact hrpow
  have hnum : C * (Real.log (n : ℝ)) ^ 6 ≤ (n : ℝ) ^ ε := by
    calc C * (Real.log (n : ℝ)) ^ 6
        ≤ C * ((12 / ε) ^ 6 * (n : ℝ) ^ (ε / 2)) := mul_le_mul_of_nonneg_left hlog6 hC
      _ = (C * (12 / ε) ^ 6) * (n : ℝ) ^ (ε / 2) := by ring
      _ ≤ B * (n : ℝ) ^ (ε / 2) :=
          mul_le_mul_of_nonneg_right hB_ge (Real.rpow_nonneg hn_pos.le _)
      _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) :=
          mul_le_mul_of_nonneg_right hB_le_n (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ ε := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hrhs : (n : ℝ) ^ ε / (n : ℝ) = (n : ℝ) ^ (-(1 - ε)) := by
    conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_sub hn_pos]; congr 1; ring
  rw [← hrhs]
  exact div_le_div_of_nonneg_right hnum hn_pos.le

/-! ### Theorem 2: Non-Explicit Monotone Depth-3 Tradeoff Resilient Circuits -/

/-- Factored bias bound for Theorem 2, keeping tactic contexts lean. -/
private theorem thm_resilient_balanced_main_bias {w u : ℕ} (hw : 80 ≤ w)
    (G : Fin u → Fin w → Fin (5 * w * 2 ^ w))
    (hG_nz : IsSamplerNonzero G 2 1 6) (hG_des : IsDesign G ((w / 2 : ℕ) : ℝ))
    (hp_pos : 0 < tribeZeroProb (5 * w * 2 ^ w) w (1 / 2))
    (hp_half : tribeZeroProb (5 * w * 2 ^ w) w (1 / 2) ≤ 1 / 2)
    (hp_ub : tribeZeroProb (5 * w * 2 ^ w) w (1 / 2) ≤ Real.exp (-(5 * (w : ℝ))))
    (hup_le : (u : ℝ) * tribeZeroProb (5 * w * 2 ^ w) w (1 / 2) ≤ Real.log 2)
    (hup_ge : Real.log 2 - tribeZeroProb (5 * w * 2 ^ w) w (1 / 2) ≤
      (u : ℝ) * tribeZeroProb (5 * w * 2 ^ w) w (1 / 2))
    (hu_ge_exp : (1 / 4 : ℝ) * Real.exp (5 * (w : ℝ)) ≤ (u : ℝ))
    (hu_le_exp : (u : ℝ) ≤ Real.exp (6 * (w : ℝ)))
    (hu3 : 3 ≤ u) :
    let v := 5 * w * 2 ^ w
    let n := v * w
    |(𝔼 x : Fin n → Bool,
        if (alCircuit G).eval Unbounded.interpretation x 0 = true then (1 : ℝ) else 0) - 1 / 2| ≤
      6000000 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) := by
  intro v n
  have hw_r : (80 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have h2w_pos : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
  have hv_pos : 0 < v := by dsimp only [v]; positivity
  have hn_pos : 0 < n := Nat.mul_pos hv_pos (by omega)
  have : NeZero v := ⟨hv_pos.ne'⟩
  set p : ℝ := tribeZeroProb v w (1 / 2)
  have hln2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hln2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hσw_le_sixth : (1 / 2 : ℝ) ^ w ≤ 1 / 6 := by
    calc (1 / 2 : ℝ) ^ w ≤ (1 / 2 : ℝ) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ 1 / 6 := by norm_num
  have hv_σw : (v : ℝ) * (1 / 2 : ℝ) ^ w = 5 * (w : ℝ) := by
    dsimp only [v]; push_cast
    have hcancel : (2 : ℝ) ^ w * (1 / 2 : ℝ) ^ w = 1 := by rw [← mul_pow]; norm_num
    calc 5 * (w : ℝ) * (2 : ℝ) ^ w * (1 / 2 : ℝ) ^ w
        = 5 * (w : ℝ) * ((2 : ℝ) ^ w * (1 / 2 : ℝ) ^ w) := by ring
      _ = 5 * (w : ℝ) := by rw [hcancel, mul_one]
  set K : ℕ := 2 * w + 1
  have hKodd : Odd K := ⟨w, rfl⟩
  have hKu : K ≤ u := by
    have hK_r : (K : ℝ) ≤ (u : ℝ) := by
      have h1 : 4 * (2 * (w : ℝ) + 1) ≤ Real.exp (5 * (w : ℝ)) := by
        have h2 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 5 * (w : ℝ)) 3
        norm_num [Finset.sum_range_succ, Nat.factorial] at h2
        nlinarith only [hw_r, h2]
      dsimp only [K]; push_cast; linarith only [hu_ge_exp, h1]
    exact_mod_cast hK_r
  have hlnu_le : Real.log (u : ℝ) ≤ 6 * (w : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (by positivity) hu_le_exp
  have hwv_samp : (w : ℝ) / (v : ℝ) ≤ 1 / ((1 / 2 : ℝ)⁻¹ * 1 * Real.log (u : ℝ)) := by
    have hlnu_pos : 0 < Real.log (u : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < u))
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h2w_gt : 3 * (w : ℝ) ≤ (2 : ℝ) ^ w := by
      have hnat : 3 * w ≤ 2 ^ w := by
        have hgen : ∀ k : ℕ, 4 ≤ k → 3 * k ≤ 2 ^ k := by
          intro k hk; induction k, hk using Nat.le_induction with
          | base => norm_num
          | succ m hm ihm => rw [pow_succ' 2 m]; omega
        exact hgen w (by omega)
      exact_mod_cast hnat
    calc (w : ℝ) * ((1 / 2 : ℝ)⁻¹ * 1 * Real.log (u : ℝ))
        ≤ (w : ℝ) * (2 * (6 * (w : ℝ))) := by
          rw [inv_div, div_one, mul_one]; gcongr
      _ = 12 * (w : ℝ) ^ 2 := by ring
      _ ≤ 5 * (w : ℝ) * (3 * (w : ℝ)) := by nlinarith only [hw_r]
      _ ≤ 5 * (w : ℝ) * (2 : ℝ) ^ w := by gcongr
      _ = (v : ℝ) := by dsimp only [v]; push_cast; ring
  have hbias := lem_sampler_to_bias (K := K) (G := G) (σ := 1 / 2) (β := 1) (c_s := 6)
    (d := ((w / 2 : ℕ) : ℝ)) (by norm_num) (by norm_num)
    (by linarith only [hσw_le_sixth]) (by norm_num) (by norm_num) hKodd hKu
    (by simpa only [inv_div, div_one] using hG_nz) hG_des hwv_samp
  dsimp only at hbias
  have havg_eq :
      bernoulliAverage (1 / 2 : ℝ)
          (fun x : Fin (v * w) → Bool => if alFun G x = true then (1 : ℝ) else 0) =
        𝔼 x : Fin n → Bool,
          if (alCircuit G).eval Unbounded.interpretation x 0 = true then (1 : ℝ) else 0 := by
    rw [← sum_bernoulliDist_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num),
      bernoulliDist_one_half, Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul]
    rfl
  rw [havg_eq] at hbias
  set μ_Δ : ℝ :=
    6 * 1 * (1 / 2 : ℝ)⁻¹ * (K : ℝ) ^ 2 * (w : ℝ) * ((v : ℝ) * (1 / 2 : ℝ) ^ (2 * w))
  set M_Δ : ℝ :=
    (1 / 2 : ℝ) * (K : ℝ) ^ 2 * ((v : ℝ) * (1 / 2 : ℝ) ^ w) * (w : ℝ) *
      (1 / 2 : ℝ) ^ ((w / 2 : ℕ) : ℝ)
  set δ : ℝ := 2 * μ_Δ * Real.exp (2 * M_Δ)
  have hM_le1 : M_Δ ≤ 1 := by
    have hpow_half : (1 / 2 : ℝ) ^ ((w / 2 : ℕ) : ℝ) = ((2 : ℝ) ^ (w / 2))⁻¹ := by
      rw [Real.rpow_natCast, one_div, inv_pow]
    have hnum : (1 / 2 : ℝ) * (K : ℝ) ^ 2 * (5 * (w : ℝ)) * (w : ℝ) ≤
        25 * ((2 * (w / 2) + 1 : ℕ) : ℝ) ^ 4 := by
      have hw_le : (w : ℝ) ≤ ((2 * (w / 2) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : w ≤ 2 * (w / 2) + 1)
      have hK_le3 : (K : ℝ) ≤ 3 * (w : ℝ) := by dsimp only [K]; push_cast; linarith only [hw_r]
      have hK2 : (K : ℝ) ^ 2 ≤ 9 * (w : ℝ) ^ 2 := by
        have hK0 : (0 : ℝ) ≤ (K : ℝ) := by positivity
        nlinarith only [hK0, hK_le3, hw_r]
      have h1 : (1 / 2 : ℝ) * (K : ℝ) ^ 2 * (5 * (w : ℝ)) * (w : ℝ) ≤ 25 * (w : ℝ) ^ 4 := by
        have hw2 : (0 : ℝ) ≤ (w : ℝ) ^ 2 := sq_nonneg _
        nlinarith only [hK2, hw2]
      have h2 : (w : ℝ) ^ 4 ≤ ((2 * (w / 2) + 1 : ℕ) : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hw_le 4
      linarith only [h1, h2]
    have hpoly' : (25 : ℝ) * ((2 * (w / 2) + 1 : ℕ) : ℝ) ^ 4 ≤ (2 : ℝ) ^ (w / 2) := by
      exact_mod_cast poly_le_two_pow_ge40 (by omega : 40 ≤ w / 2)
    dsimp only [M_Δ]
    rw [hv_σw, hpow_half, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact hnum.trans hpoly'
  have hexp_2M : Real.exp (2 * M_Δ) ≤ 8 := by
    have he2 : Real.exp 2 ≤ 8 := by
      have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h2 : (Real.exp 1) ^ 2 ≤ (2.72 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 2
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h2
      norm_num at h2; linarith only [h2]
    exact (Real.exp_le_exp.mpr (by linarith only [hM_le1])).trans he2
  have h2w_le_n : 2 ^ w ≤ n := by
    calc 2 ^ w = 1 * 2 ^ w := (one_mul _).symm
      _ ≤ (5 * w) * 2 ^ w := Nat.mul_le_mul_right _ (by omega)
      _ = v := rfl
      _ ≤ v * w := Nat.le_mul_of_pos_right _ (by omega)
  have hlogn_ge : (1 / 2 : ℝ) * (w : ℝ) ≤ Real.log (n : ℝ) := by
    have hlog :=
      Real.log_le_log (by positivity) (by exact_mod_cast h2w_le_n : ((2 ^ w : ℕ) : ℝ) ≤ n)
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
    nlinarith only [hw_r, hln2_gt, hlog]
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by linarith only [hw_r, hlogn_ge]
  have hn_eq : (n : ℝ) * (1 / 2 : ℝ) ^ w = 5 * (w : ℝ) ^ 2 := by
    dsimp only [n, v]; push_cast
    have hcancel : (2 : ℝ) ^ w * (1 / 2 : ℝ) ^ w = 1 := by rw [← mul_pow]; norm_num
    calc 5 * (w : ℝ) * (2 : ℝ) ^ w * (w : ℝ) * (1 / 2 : ℝ) ^ w
        = 5 * (w : ℝ) ^ 2 * ((2 : ℝ) ^ w * (1 / 2 : ℝ) ^ w) := by ring
      _ = 5 * (w : ℝ) ^ 2 := by rw [hcancel, mul_one]
  have hσw_eq : (1 / 2 : ℝ) ^ w = 5 * (w : ℝ) ^ 2 / (n : ℝ) := by
    rw [eq_div_iff (by positivity : (n : ℝ) ≠ 0)]; linarith only [hn_eq]
  have hμ_le : μ_Δ ≤ 2700 * (w : ℝ) ^ 6 / (n : ℝ) := by
    have h2w : (v : ℝ) * (1 / 2 : ℝ) ^ (2 * w) = 25 * (w : ℝ) ^ 3 / (n : ℝ) := by
      rw [two_mul, pow_add, ← mul_assoc, hv_σw, hσw_eq]; ring
    have hK_le3 : (K : ℝ) ≤ 3 * (w : ℝ) := by dsimp only [K]; push_cast; linarith only [hw_r]
    have hK2 : (K : ℝ) ^ 2 ≤ 9 * (w : ℝ) ^ 2 := by
      have hK0 : (0 : ℝ) ≤ (K : ℝ) := by positivity
      nlinarith only [hK0, hK_le3, hw_r]
    dsimp only [μ_Δ]
    rw [inv_div, div_one, h2w]
    calc 6 * 1 * 2 * (K : ℝ) ^ 2 * (w : ℝ) * (25 * (w : ℝ) ^ 3 / (n : ℝ))
        = 300 * (K : ℝ) ^ 2 * (w : ℝ) ^ 4 / (n : ℝ) := by ring
      _ ≤ 300 * (9 * (w : ℝ) ^ 2) * (w : ℝ) ^ 4 / (n : ℝ) := by gcongr
      _ = 2700 * (w : ℝ) ^ 6 / (n : ℝ) := by ring
  have hw6_le : (w : ℝ) ^ 6 ≤ 64 * (Real.log (n : ℝ)) ^ 6 := by
    have h1 : (w : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith only [hlogn_ge]
    have h6 := pow_le_pow_left₀ (by positivity) h1 6
    rw [mul_pow] at h6; norm_num at h6; exact h6
  have hδ_le : δ ≤ 2764800 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) := by
    dsimp only [δ]
    calc 2 * μ_Δ * Real.exp (2 * M_Δ)
        ≤ 2 * (2700 * (w : ℝ) ^ 6 / (n : ℝ)) * 8 := by gcongr
      _ = 43200 * (w : ℝ) ^ 6 / (n : ℝ) := by ring
      _ ≤ 43200 * (64 * (Real.log (n : ℝ)) ^ 6) / (n : ℝ) := by gcongr
      _ = 2764800 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) := by ring
  have hδ_le1 : δ ≤ 1 := by
    have hδ_w : δ ≤ 43200 * (w : ℝ) ^ 6 / (n : ℝ) := by
      dsimp only [δ]
      calc 2 * μ_Δ * Real.exp (2 * M_Δ)
          ≤ 2 * (2700 * (w : ℝ) ^ 6 / (n : ℝ)) * 8 := by gcongr
        _ = 43200 * (w : ℝ) ^ 6 / (n : ℝ) := by ring
    refine hδ_w.trans ?_
    rw [div_le_one (by positivity)]
    have h40 : 25 * ((2 * (w / 2) + 1 : ℕ) : ℝ) ^ 4 ≤ (2 : ℝ) ^ (w / 2) := by
      exact_mod_cast poly_le_two_pow_ge40 (by omega : 40 ≤ w / 2)
    have hw_le : (w : ℝ) ≤ ((2 * (w / 2) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : w ≤ 2 * (w / 2) + 1)
    have h2half : (2 : ℝ) ^ (w / 2) * (2 : ℝ) ^ (w / 2) ≤ (2 : ℝ) ^ w := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hw4 : 25 * (w : ℝ) ^ 4 ≤ (2 : ℝ) ^ (w / 2) := by
      have hpow := pow_le_pow_left₀ (by positivity) hw_le 4
      linarith only [h40, hpow]
    have h2_ge : (8640 : ℝ) ≤ (2 : ℝ) ^ (w / 2) := by
      have hw4' : (80 : ℝ) ^ 4 ≤ (w : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hw_r 4
      linarith only [hw4, hw4']
    have hmul : 8640 * (w : ℝ) ^ 4 ≤ (2 : ℝ) ^ w := by
      have hprod : (8640 : ℝ) * (25 * (w : ℝ) ^ 4) ≤ (2 : ℝ) ^ (w / 2) * (2 : ℝ) ^ (w / 2) :=
        mul_le_mul h2_ge hw4 (by positivity) (by positivity)
      have hw4_nn : (0 : ℝ) ≤ (w : ℝ) ^ 4 := by positivity
      linarith only [hprod, h2half, hw4_nn]
    have hn_cast : (n : ℝ) = 5 * (w : ℝ) ^ 2 * (2 : ℝ) ^ w := by
      dsimp only [n, v]; push_cast; ring
    rw [hn_cast]
    have hw2_nn : (0 : ℝ) ≤ (w : ℝ) ^ 2 := sq_nonneg _
    nlinarith only [hmul, hw2_nn]
  have hfac_ge_n : (n : ℝ) ≤ (Nat.factorial K : ℝ) := by
    have hnat : n ≤ Nat.factorial K := by
      have h1 : w ^ w ≤ Nat.factorial K :=
        (pow_le_factorial_two_mul w).trans (Nat.factorial_le (by dsimp only [K]; omega))
      have h64 : (2 ^ 6) ^ w ≤ w ^ w := Nat.pow_le_pow_left (by omega : 2 ^ 6 ≤ w) w
      have h5w2 : 5 * w * w ≤ (2 ^ 5) ^ w := by
        have h40 := poly_le_two_pow_ge40 (by omega : 40 ≤ w)
        have h5 : 5 * w * w ≤ 25 * (2 * w + 1) ^ 4 := by
          calc 5 * w * w ≤ 25 * w ^ 2 := by nlinarith only [hw]
            _ ≤ 25 * (2 * w + 1) ^ 2 := Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left (by omega) 2)
            _ ≤ 25 * (2 * w + 1) ^ 4 :=
                Nat.mul_le_mul_left 25 (Nat.pow_le_pow_right (by omega) (by norm_num))
        have h2 : 2 ^ w ≤ (2 ^ 5) ^ w := Nat.pow_le_pow_left (by norm_num) w
        exact h5.trans (h40.trans h2)
      have hn_le : n ≤ (2 ^ 6) ^ w := by
        dsimp only [n, v]
        calc 5 * w * 2 ^ w * w = (5 * w * w) * 2 ^ w := by ring
          _ ≤ (2 ^ 5) ^ w * 2 ^ w := Nat.mul_le_mul_right _ h5w2
          _ = (2 ^ 5 * 2) ^ w := (mul_pow _ _ w).symm
          _ = (2 ^ 6) ^ w := by norm_num
      exact hn_le.trans (h64.trans h1)
    exact_mod_cast hnat
  have htail_le : (1 + δ) * ((u : ℝ) * p) ^ K / (Nat.factorial K : ℝ) ≤ 2 / (n : ℝ) := by
    have hup1 : ((u : ℝ) * p) ^ K ≤ 1 := pow_le_one₀ (by positivity) (hup_le.trans hln2_lt.le)
    calc (1 + δ) * ((u : ℝ) * p) ^ K / (Nat.factorial K : ℝ)
        ≤ (1 + 1) * 1 / (n : ℝ) := by gcongr
      _ = 2 / (n : ℝ) := by ring
  have hexp_up : Real.exp ((u : ℝ) * p) ≤ 2 := by
    calc Real.exp ((u : ℝ) * p) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hup_le
      _ = 2 := Real.exp_log (by norm_num)
  have htb : |targetBias u v w (1 / 2) - 1 / 2| ≤ 2 / (n : ℝ) := by
    have h1 := abs_pow_sub_half_le hp_pos hp_half hp_pos.le hp_half hup_ge hup_le
    have hp_le_n : p ≤ 1 / (n : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have hn_le_exp : (n : ℝ) ≤ Real.exp (5 * (w : ℝ)) := by
        have h2w_exp : (2 : ℝ) ^ w ≤ Real.exp (w : ℝ) := by
          calc (2 : ℝ) ^ w ≤ (Real.exp 1) ^ w :=
                pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) w
            _ = Real.exp (w : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
        have h5w2 : 5 * (w : ℝ) ^ 2 ≤ Real.exp (4 * (w : ℝ)) := by
          have h5 := pow_five_div_le_exp (by positivity : (0 : ℝ) ≤ 4 * (w : ℝ))
          have h1 : 5 * (w : ℝ) ^ 2 ≤ (4 * (w : ℝ)) ^ 5 / 120 := by
            have hpow : (4 * (w : ℝ)) ^ 5 / 120 = (128 / 15 : ℝ) * (w : ℝ) ^ 3 * (w : ℝ) ^ 2 := by
              ring
            have hw3 : (80 : ℝ) ^ 3 ≤ (w : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hw_r 3
            have hw2_nn : (0 : ℝ) ≤ (w : ℝ) ^ 2 := sq_nonneg _
            rw [hpow]; nlinarith only [hw3, hw2_nn]
          exact h1.trans h5
        calc (n : ℝ) = 5 * (w : ℝ) ^ 2 * (2 : ℝ) ^ w := by dsimp only [n, v]; push_cast; ring
          _ ≤ Real.exp (4 * (w : ℝ)) * Real.exp (w : ℝ) :=
              mul_le_mul h5w2 h2w_exp (by positivity) (Real.exp_pos _).le
          _ = Real.exp (5 * (w : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      calc p * (n : ℝ) ≤ Real.exp (-(5 * (w : ℝ))) * Real.exp (5 * (w : ℝ)) :=
            mul_le_mul hp_ub hn_le_exp (by positivity) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    change |(1 - p) ^ u - 1 / 2| ≤ 2 / (n : ℝ)
    calc |(1 - p) ^ u - 1 / 2| ≤ p + p := h1
      _ ≤ 1 / (n : ℝ) + 1 / (n : ℝ) := add_le_add hp_le_n hp_le_n
      _ = 2 / (n : ℝ) := by ring
  have htri := abs_sub_le
    (𝔼 x : Fin n → Bool,
      if (alCircuit G).eval Unbounded.interpretation x 0 = true then (1 : ℝ) else 0)
    (targetBias u v w (1 / 2)) (1 / 2)
  have hlog6_ge1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 6 := one_le_pow₀ hlogn_ge1
  have h4_le : 4 / (n : ℝ) ≤ 4 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) := by
    gcongr; linarith only [hlog6_ge1]
  have hδ_nn : 0 ≤ δ := by positivity
  calc |(𝔼 x : Fin n → Bool,
          if (alCircuit G).eval Unbounded.interpretation x 0 = true then (1 : ℝ) else 0) - 1 / 2|
      ≤ δ * Real.exp ((u : ℝ) * p) + (1 + δ) * ((u : ℝ) * p) ^ K / (Nat.factorial K : ℝ) +
          |targetBias u v w (1 / 2) - 1 / 2| := by linarith only [htri, hbias]
    _ ≤ δ * 2 + 2 / (n : ℝ) + 2 / (n : ℝ) := by gcongr
    _ = δ * 2 + 4 / (n : ℝ) := by ring
    _ ≤ (2764800 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ)) * 2 +
          4 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) := by gcongr
    _ = 5529604 * ((Real.log (n : ℝ)) ^ 6 / (n : ℝ)) := by ring
    _ ≤ 6000000 * ((Real.log (n : ℝ)) ^ 6 / (n : ℝ)) := by gcongr; norm_num
    _ = 6000000 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) := by ring

/-- **Theorem 2 (`thm:resilient_balanced-main`, `AL_june26.tex:160-165`, `538-549`)**, explicit
non-asymptotic polylog form: for every `w ≥ 80`, letting `v = 5 · w · 2 ^ w` and `n = v · w`,
there exists a syntactically monotone depth-`3` unbounded-fan-in circuit
`C : Circuit Unbounded.signature n 1` of size `≤ n ^ 10` which is
`(1920 · (ln n)^2 / n)`-tradeoff resilient under the uniform distribution with bias
`|𝔼[C] - 1 / 2| ≤ 6000000 · (ln n)^6 / n`. -/
theorem thm_resilient_balanced_main {w : ℕ} (hw : 80 ≤ w) :
    let v := 5 * w * 2 ^ w
    let n := v * w
    ∃ C : Circuit Unbounded.signature n 1,
      IsMonotoneUnbounded C ∧
      C.depth ≤ 3 ∧
      C.size ≤ n ^ 10 ∧
      IsUniformTradeoffResilient (1920 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ))
        (fun x => C.eval Unbounded.interpretation x 0) ∧
      |(𝔼 x : Fin n → Bool,
          if C.eval Unbounded.interpretation x 0 = true then (1 : ℝ) else 0) - 1 / 2| ≤
        6000000 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) := by
  intro v n
  have hw_r : (80 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have h2w_pos : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
  have hv_pos : 0 < v := by dsimp only [v]; positivity
  have hwv : w ≤ v := by
    have h2w1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by norm_num)
    calc w = 1 * w := (one_mul w).symm
      _ ≤ (5 * 2 ^ w) * w := Nat.mul_le_mul_right w (by omega)
      _ = v := by dsimp only [v]; ring
  have hn_pos : 0 < n := Nat.mul_pos hv_pos (by omega)
  have h2w_le_n : 2 ^ w ≤ n := by
    calc 2 ^ w = 1 * 2 ^ w := (one_mul _).symm
      _ ≤ (5 * w) * 2 ^ w := Nat.mul_le_mul_right _ (by omega)
      _ = v := rfl
      _ ≤ v * w := Nat.le_mul_of_pos_right _ (by omega)
  have : NeZero v := ⟨hv_pos.ne'⟩
  -- Pin `p = tribeZeroProb v w (1/2)` between `exp(-6w)` and `exp(-5w)`
  set p : ℝ := tribeZeroProb v w (1 / 2)
  have hσw_le_sixth : (1 / 2 : ℝ) ^ w ≤ 1 / 6 := by
    calc (1 / 2 : ℝ) ^ w ≤ (1 / 2 : ℝ) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ 1 / 6 := by norm_num
  have hp_pos : 0 < p := pow_pos (by linarith only [hσw_le_sixth]) v
  have hv_σw : (v : ℝ) * (1 / 2 : ℝ) ^ w = 5 * (w : ℝ) := by
    dsimp only [v]; push_cast
    have hcancel : (2 : ℝ) ^ w * (1 / 2 : ℝ) ^ w = 1 := by rw [← mul_pow]; norm_num
    calc 5 * (w : ℝ) * (2 : ℝ) ^ w * (1 / 2 : ℝ) ^ w
        = 5 * (w : ℝ) * ((2 : ℝ) ^ w * (1 / 2 : ℝ) ^ w) := by ring
      _ = 5 * (w : ℝ) := by rw [hcancel, mul_one]
  have hp_ub : p ≤ Real.exp (-(5 * (w : ℝ))) := by
    calc p = (1 - (1 / 2 : ℝ) ^ w) ^ v := rfl
      _ ≤ (Real.exp (-((1 / 2 : ℝ) ^ w))) ^ v :=
          pow_le_pow_left₀ (by linarith only [hσw_le_sixth])
            (by linarith [Real.add_one_le_exp (-((1 / 2 : ℝ) ^ w))]) v
      _ = Real.exp (-((v : ℝ) * (1 / 2 : ℝ) ^ w)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ = Real.exp (-(5 * (w : ℝ))) := by rw [hv_σw]
  have hp_lb : Real.exp (-(6 * (w : ℝ))) ≤ p := by
    have h1x : Real.exp (-(6 / 5 : ℝ) * (1 / 2 : ℝ) ^ w) ≤ 1 - (1 / 2 : ℝ) ^ w := by
      set x := (1 / 2 : ℝ) ^ w
      have h1 : 1 + (6 / 5 : ℝ) * x ≤ Real.exp ((6 / 5 : ℝ) * x) := by
        linarith [Real.add_one_le_exp ((6 / 5 : ℝ) * x)]
      have h2 : 1 ≤ (1 - x) * (1 + (6 / 5 : ℝ) * x) := by
        have hident : (1 - x) * (1 + (6 / 5 : ℝ) * x) - 1 = x * (1 - 6 * x) / 5 := by ring
        have hx0 : 0 ≤ x := by positivity
        nlinarith only [hident, hx0, hσw_le_sixth]
      have h3 : (1 + (6 / 5 : ℝ) * x)⁻¹ ≤ 1 - x := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith only [h2]
      calc Real.exp (-(6 / 5 : ℝ) * x) = (Real.exp ((6 / 5 : ℝ) * x))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
        _ ≤ (1 + (6 / 5 : ℝ) * x)⁻¹ := inv_anti₀ (by positivity) h1
        _ ≤ 1 - x := h3
    calc Real.exp (-(6 * (w : ℝ))) = (Real.exp (-(6 / 5 : ℝ) * (1 / 2 : ℝ) ^ w)) ^ v := by
          rw [← Real.exp_nat_mul]; congr 1; linarith only [hv_σw]
      _ ≤ (1 - (1 / 2 : ℝ) ^ w) ^ v := pow_le_pow_left₀ (Real.exp_pos _).le h1x v
  have hp_half : p ≤ 1 / 2 := by
    calc p ≤ Real.exp (-(5 * (w : ℝ))) := hp_ub
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith only [hw_r])
      _ ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
          linarith [Real.exp_one_gt_d9]
  -- Choose `u := ⌊ln 2 / p⌋`
  set u : ℕ := Nat.floor (Real.log 2 / p)
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hln2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hup_le : (u : ℝ) * p ≤ Real.log 2 := by
    have h := Nat.floor_le (div_nonneg hln2_pos.le hp_pos.le)
    exact (le_div_iff₀ hp_pos).mp h
  have hup_ge : Real.log 2 - p ≤ (u : ℝ) * p := by
    have h := Nat.lt_floor_add_one (Real.log 2 / p)
    have h1 := (div_lt_iff₀ hp_pos).mp h
    linarith only [h1]
  have hu_ge_exp : (1 / 4 : ℝ) * Real.exp (5 * (w : ℝ)) ≤ (u : ℝ) := by
    have hquot : (1 / 2 : ℝ) * Real.exp (5 * (w : ℝ)) ≤ Real.log 2 / p := by
      rw [le_div_iff₀ hp_pos]
      calc (1 / 2 : ℝ) * Real.exp (5 * (w : ℝ)) * p
          ≤ (1 / 2 : ℝ) * Real.exp (5 * (w : ℝ)) * Real.exp (-(5 * (w : ℝ))) := by gcongr
        _ = 1 / 2 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ Real.log 2 := hln2_gt.le
    have h1_le : (1 : ℝ) ≤ (1 / 4 : ℝ) * Real.exp (5 * (w : ℝ)) := by
      have h4 : (4 : ℝ) ≤ Real.exp (5 * (w : ℝ)) := by
        linarith [Real.add_one_le_exp (5 * (w : ℝ)), hw_r]
      linarith only [h4]
    have hfl := Nat.lt_floor_add_one (Real.log 2 / p)
    linarith only [hquot, h1_le, hfl]
  have hu_le_exp : (u : ℝ) ≤ Real.exp (6 * (w : ℝ)) := by
    calc (u : ℝ) ≤ Real.log 2 / p := Nat.floor_le (div_nonneg hln2_pos.le hp_pos.le)
      _ ≤ 1 / Real.exp (-(6 * (w : ℝ))) := by gcongr
      _ = Real.exp (6 * (w : ℝ)) := by rw [one_div, ← Real.exp_neg, neg_neg]
  have hu3 : 3 ≤ u := by
    have h3 : (3 : ℝ) ≤ (u : ℝ) := by
      have h1 : (12 : ℝ) ≤ Real.exp (5 * (w : ℝ)) := by
        linarith [Real.add_one_le_exp (5 * (w : ℝ)), hw_r]
      linarith only [hu_ge_exp, h1]
    exact_mod_cast h3
  -- Check `lem_exists_shifted_sampler` hypotheses
  have hu_lo : (v : ℝ) ^ 2 * (2 : ℝ) ^ (2 * w) * Real.log (v : ℝ) ≤ (u : ℝ) := by
    have hlogv_le : Real.log (v : ℝ) ≤ 3 * (w : ℝ) := by
      have hv_lt_exp : (v : ℝ) ≤ Real.exp (3 * (w : ℝ)) := by
        have h2w_exp : (2 : ℝ) ^ w ≤ Real.exp ((w : ℝ)) := by
          calc (2 : ℝ) ^ w ≤ (Real.exp 1) ^ w :=
                pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) w
            _ = Real.exp (w : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
        have h5w_exp : 5 * (w : ℝ) ≤ Real.exp (2 * (w : ℝ)) := by
          have h2 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (w : ℝ)) 3
          norm_num [Finset.sum_range_succ, Nat.factorial] at h2
          nlinarith only [hw_r, h2]
        calc (v : ℝ) = (5 * (w : ℝ)) * (2 : ℝ) ^ w := by dsimp only [v]; push_cast; ring
          _ ≤ Real.exp (2 * (w : ℝ)) * Real.exp (w : ℝ) :=
              mul_le_mul h5w_exp h2w_exp (by positivity) (Real.exp_pos _).le
          _ = Real.exp (3 * (w : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      simpa [Real.log_exp] using Real.log_le_log (by positivity) hv_lt_exp
    have h2_4w : (2 : ℝ) ^ (4 * w) ≤ Real.exp (3 * (w : ℝ)) := by
      have h2_4 : (2 : ℝ) ^ 4 ≤ Real.exp 3 := by
        have h1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h3 : (2.71 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1.le 3
        rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h3
        norm_num at h3; linarith only [h3]
      calc (2 : ℝ) ^ (4 * w) = ((2 : ℝ) ^ 4) ^ w := by rw [pow_mul]
        _ ≤ (Real.exp 3) ^ w := pow_le_pow_left₀ (by norm_num) h2_4 w
        _ = Real.exp (3 * (w : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h300 : 300 * (w : ℝ) ^ 3 ≤ Real.exp (2 * (w : ℝ)) := by
      have h5 := pow_five_div_le_exp (by positivity : (0 : ℝ) ≤ 2 * (w : ℝ))
      have hw2 : (6400 : ℝ) ≤ (w : ℝ) ^ 2 := by nlinarith only [hw_r]
      have hpow : 300 * (w : ℝ) ^ 3 ≤ (2 * (w : ℝ)) ^ 5 / 120 := by
        have h1 : (2 * (w : ℝ)) ^ 5 / 120 = (4 / 15 : ℝ) * (w : ℝ) ^ 2 * (w : ℝ) ^ 3 := by ring
        rw [h1]
        have hw3_nn : (0 : ℝ) ≤ (w : ℝ) ^ 3 := by positivity
        nlinarith only [hw2, hw3_nn]
      exact hpow.trans h5
    calc (v : ℝ) ^ 2 * (2 : ℝ) ^ (2 * w) * Real.log (v : ℝ)
        ≤ (v : ℝ) ^ 2 * (2 : ℝ) ^ (2 * w) * (3 * (w : ℝ)) := by gcongr
      _ = 75 * (w : ℝ) ^ 3 * (2 : ℝ) ^ (4 * w) := by
          dsimp only [v]; push_cast; rw [show 4 * w = 2 * w + 2 * w by omega, pow_add]; ring
      _ = (1 / 4 : ℝ) * ((300 * (w : ℝ) ^ 3) * (2 : ℝ) ^ (4 * w)) := by ring
      _ ≤ (1 / 4 : ℝ) * (Real.exp (2 * (w : ℝ)) * Real.exp (3 * (w : ℝ))) := by gcongr
      _ = (1 / 4 : ℝ) * Real.exp (5 * (w : ℝ)) := by rw [← Real.exp_add]; congr 2; ring
      _ ≤ (u : ℝ) := hu_ge_exp
  have hdes_small :
      ((u : ℝ) * (v : ℝ)) ^ 2 * (2 : ℝ) ^ w / (v : ℝ) ^ (w - w / 2 + 1) < 1 / 2 := by
    have hsub : w - w / 2 + 1 = 2 + (w - w / 2 - 1) := by omega
    have hv_pow_split : (v : ℝ) ^ (w - w / 2 + 1) = (v : ℝ) ^ 2 * (v : ℝ) ^ (w - w / 2 - 1) := by
      rw [hsub, pow_add]
    have hcancel :
        ((u : ℝ) * (v : ℝ)) ^ 2 * (2 : ℝ) ^ w / (v : ℝ) ^ (w - w / 2 + 1) =
          (u : ℝ) ^ 2 * (2 : ℝ) ^ w / (v : ℝ) ^ (w - w / 2 - 1) := by
      rw [hv_pow_split, mul_pow]
      have hv2_ne : (v : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hv2_ne]
    rw [hcancel, div_lt_iff₀ (by positivity)]
    have hexp_le_2 : Real.exp (12 * (w : ℝ)) ≤ (2 : ℝ) ^ (24 * w) := by
      have he4 : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp (12 * (w : ℝ)) = (Real.exp 1) ^ (12 * w) := by
            rw [← Real.exp_nat_mul]; push_cast; ring_nf
        _ ≤ ((2 : ℝ) ^ 2) ^ (12 * w) := pow_le_pow_left₀ (Real.exp_pos 1).le he4 _
        _ = (2 : ℝ) ^ (24 * w) := by rw [← pow_mul]; ring_nf
    have hu2 : (u : ℝ) ^ 2 ≤ (2 : ℝ) ^ (24 * w) := by
      calc (u : ℝ) ^ 2 ≤ (Real.exp (6 * (w : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hu_le_exp 2
        _ = Real.exp (12 * (w : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (24 * w) := hexp_le_2
    have hdenom : (2 : ℝ) ^ (39 * w) ≤ (v : ℝ) ^ (w - w / 2 - 1) := by
      have hv_ge : (2 : ℝ) ^ w ≤ (v : ℝ) := by
        dsimp only [v]; exact_mod_cast Nat.le_mul_of_pos_left (2 ^ w) (by omega)
      calc (2 : ℝ) ^ (39 * w) = ((2 : ℝ) ^ w) ^ 39 := by rw [← pow_mul, mul_comm]
        _ ≤ (v : ℝ) ^ 39 := pow_le_pow_left₀ (by positivity) hv_ge 39
        _ ≤ (v : ℝ) ^ (w - w / 2 - 1) :=
            pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ v)) (by omega)
    have hlt_pow : (2 : ℝ) ^ (25 * w + 1) < (2 : ℝ) ^ (39 * w) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    calc (u : ℝ) ^ 2 * (2 : ℝ) ^ w ≤ (2 : ℝ) ^ (24 * w) * (2 : ℝ) ^ w := by gcongr
      _ = (2 : ℝ) ^ (25 * w) := by rw [← pow_add]; congr 1; omega
      _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (25 * w + 1) := by rw [pow_succ]; ring
      _ < (1 / 2 : ℝ) * (2 : ℝ) ^ (39 * w) := by gcongr
      _ ≤ (1 / 2 : ℝ) * (v : ℝ) ^ (w - w / 2 - 1) := by gcongr
  obtain ⟨G, hG_nz, _, hG_des⟩ := lem_exists_shifted_sampler (by omega) hwv hu3 hu_lo hdes_small
  refine ⟨alCircuit G, isMonotoneUnbounded_alCircuit G, depth_alCircuit_le G, ?_, ?_, ?_⟩
  · -- Size `≤ n ^ 10`
    rw [size_alCircuit]
    have hu_le_9 : u ≤ (2 ^ w) ^ 9 := by
      have he2 : Real.exp 2 ≤ 8 := by
        have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
        have h2 : (Real.exp 1) ^ 2 ≤ (2.72 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 2
        rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h2
        norm_num at h2; linarith only [h2]
      have hu_r : (u : ℝ) ≤ ((2 ^ w) ^ 9 : ℕ) := by
        calc (u : ℝ) ≤ Real.exp (6 * (w : ℝ)) := hu_le_exp
          _ = (Real.exp 2) ^ (3 * w) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
          _ ≤ (8 : ℝ) ^ (3 * w) := pow_le_pow_left₀ (Real.exp_pos 2).le he2 _
          _ = (((2 ^ w) ^ 9 : ℕ) : ℝ) := by
              push_cast; rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul, ← pow_mul]
              congr 1; ring
      exact_mod_cast hu_r
    have h2v_le_n : v + 1 ≤ n / 2 := by
      dsimp only [n]
      have : 2 * (v + 1) ≤ v * w := by nlinarith only [hv_pos, hw]
      omega
    calc u * (v + 1) + 1 ≤ (2 ^ w) ^ 9 * (n / 2) + 1 := by
          have := Nat.mul_le_mul hu_le_9 h2v_le_n; omega
      _ ≤ n ^ 9 * (n / 2) + 1 := by
          have := Nat.mul_le_mul_right (n / 2) (Nat.pow_le_pow_left h2w_le_n 9); omega
      _ ≤ n ^ 9 * n := by
          have h1 : n ^ 9 ≥ 1 := Nat.one_le_pow 9 n hn_pos
          have h2 : n / 2 + 1 ≤ n := by omega
          nlinarith only [h1, h2]
      _ = n ^ 10 := by rw [← pow_succ]
  · -- Tradeoff resilience `≤ 1920 · (ln n)^2 / n`
    have hres0 := lem_resilience_nonzero_of_prob (by omega : 1 ≤ w) hu3 hv_pos
      (by norm_num : (0 : ℝ) < 1 / 2) le_rfl le_rfl (by norm_num : (1 : ℝ) ≤ 6)
      (hup_le.trans hln2_lt.le) (by simpa only [inv_div, div_one] using hG_nz)
    rw [bernoulliDist_one_half] at hres0
    refine hres0.mono ?_
    have hlogn_ge : (1 / 2 : ℝ) * (w : ℝ) ≤ Real.log (n : ℝ) := by
      have hlog :=
        Real.log_le_log (by positivity) (by exact_mod_cast h2w_le_n : ((2 ^ w : ℕ) : ℝ) ≤ n)
      simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
      nlinarith only [hw_r, hln2_gt, hlog]
    have hpow_eq : (1 / 2 : ℝ) ^ (w - 1) = 2 * (1 / 2 : ℝ) ^ w := by
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ w), pow_succ']
      ring
    have hn_eq : (n : ℝ) * (1 / 2 : ℝ) ^ w = 5 * (w : ℝ) ^ 2 := by
      dsimp only [n, v]; push_cast
      have hcancel : (2 : ℝ) ^ w * (1 / 2 : ℝ) ^ w = 1 := by rw [← mul_pow]; norm_num
      calc 5 * (w : ℝ) * (2 : ℝ) ^ w * (w : ℝ) * (1 / 2 : ℝ) ^ w
          = 5 * (w : ℝ) ^ 2 * ((2 : ℝ) ^ w * (1 / 2 : ℝ) ^ w) := by ring
        _ = 5 * (w : ℝ) ^ 2 := by rw [hcancel, mul_one]
    have hσw_eq : (1 / 2 : ℝ) ^ w = 5 * (w : ℝ) ^ 2 / (n : ℝ) := by
      rw [eq_div_iff (by positivity : (n : ℝ) ≠ 0)]; linarith only [hn_eq]
    have hw2_le : (w : ℝ) ^ 2 ≤ 4 * (Real.log (n : ℝ)) ^ 2 := by
      have hw0 : (0 : ℝ) ≤ (w : ℝ) := by positivity
      nlinarith only [hw0, hlogn_ge]
    calc 8 * 6 * 1 * (1 / 2 : ℝ) ^ (w - 1)
        = 96 * (1 / 2 : ℝ) ^ w := by rw [hpow_eq]; ring
      _ = 480 * (w : ℝ) ^ 2 / (n : ℝ) := by rw [hσw_eq]; ring
      _ ≤ 480 * (4 * (Real.log (n : ℝ)) ^ 2) / (n : ℝ) := by gcongr
      _ = 1920 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by ring
  · -- Bias `≤ 6000000 · (ln n)^6 / n`
    exact thm_resilient_balanced_main_bias hw G hG_nz hG_des hp_pos hp_half hp_ub hup_le hup_ge
      hu_ge_exp hu_le_exp hu3

/-- **Theorem 2 (`thm:resilient_balanced-main`, `AL_june26.tex:160-165`)**, `n^(-1 + o(1))` form:
for every `ε > 0` and every `M : ℕ`, there exist `n ≥ M` and a syntactically monotone depth-`3`
circuit `C : Circuit Unbounded.signature n 1` of size `≤ n ^ 10` which is
`(1920 · (ln n)^2 / n)`-tradeoff resilient under the uniform distribution with bias
`|𝔼[C] - 1 / 2| ≤ n ^ (-(1 - ε))`. -/
theorem thm_resilient_balanced_main_rpow {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    ∃ n : ℕ, M ≤ n ∧ ∃ C : Circuit Unbounded.signature n 1,
      IsMonotoneUnbounded C ∧
      C.depth ≤ 3 ∧
      C.size ≤ n ^ 10 ∧
      IsUniformTradeoffResilient (1920 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ))
        (fun x => C.eval Unbounded.interpretation x 0) ∧
      |(𝔼 x : Fin n → Bool,
          if C.eval Unbounded.interpretation x 0 = true then (1 : ℝ) else 0) - 1 / 2| ≤
        (n : ℝ) ^ (-(1 - ε)) := by
  obtain ⟨N₀, hN₀⟩ := exists_log_pow_six_le_rpow 6000000 (by norm_num) hε
  let w := max 80 (max M N₀)
  let n := (5 * w * 2 ^ w) * w
  obtain ⟨C, hmono, hdepth, hsize, hres, hbias⟩ :=
    thm_resilient_balanced_main (w := w) (le_max_left 80 _)
  have hw_le_n : w ≤ n := by
    have h2w1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by norm_num)
    have hv_pos : 1 ≤ 5 * w * 2 ^ w := by
      have hw1 : 1 ≤ w := by dsimp only [w]; omega
      nlinarith only [h2w1, hw1]
    calc w = 1 * w := (one_mul w).symm
      _ ≤ (5 * w * 2 ^ w) * w := Nat.mul_le_mul_right w hv_pos
  have hM_le_n : M ≤ n := ((le_max_left M N₀).trans (le_max_right 80 _)).trans hw_le_n
  have hN0_le_n : N₀ ≤ n := ((le_max_right M N₀).trans (le_max_right 80 _)).trans hw_le_n
  exact ⟨n, hM_le_n, C, hmono, hdepth, hsize, hres, hbias.trans (hN₀ n hN0_le_n)⟩

/-! ### Concrete Joint Non-Vacuity Witnesses -/

/-- Concrete non-degenerate joint-hypothesis witness for Lemma 31 (`lem_al_trick`) on genuine
unbounded-fan-in depth-`2` Tribes circuits `paddedTribesCircuit 2 2 4` and
`paddedTribesCircuit 1 2 4` (on `4` bits, balancing to an exact-`1/2` depth-`4` circuit on `8`
bits). -/
theorem nonvacuity_lem_al_trick :
    ∃ q m : ℕ, q < 2 ^ 4 ∧ m < 2 ^ 4 ∧
      let C₁ := paddedTribesCircuit 2 2 4 (by norm_num)
      let C₂ := paddedTribesCircuit 1 2 4 (by norm_num)
      let C' := alBalancedCircuit C₁ C₂ q m
      C'.depthWith Unbounded.andOrCost ≤ 4 ∧
      (𝔼 xy : Fin (4 + 4) → Bool,
          if C'.eval Unbounded.interpretation xy 0 = true then (1 : ℝ) else 0) = 1 / 2 := by
  let C₁ := paddedTribesCircuit 2 2 4 (by norm_num)
  let C₂ := paddedTribesCircuit 1 2 4 (by norm_num)
  have h1 : (𝔼 x : Fin 4 → Bool,
      if C₁.eval Unbounded.interpretation x 0 = true then (1 : ℝ) else 0) = 7 / 16 := by
    have hf := expect_paddedTribesCircuit_false (v' := 2) (w' := 2) (N := 4)
      (by norm_num) (by norm_num) (by norm_num)
    have hadd : (𝔼 x : Fin 4 → Bool,
        if C₁.eval Unbounded.interpretation x 0 = true then (1 : ℝ) else 0) +
      (𝔼 x : Fin 4 → Bool,
        if C₁.eval Unbounded.interpretation x 0 = false then (1 : ℝ) else 0) = 1 := by
      rw [← Finset.expect_add_distrib]
      have hpt : ∀ x : Fin 4 → Bool,
          (if C₁.eval Unbounded.interpretation x 0 = true then (1 : ℝ) else 0) +
          (if C₁.eval Unbounded.interpretation x 0 = false then (1 : ℝ) else 0) = 1 := fun x => by
        cases C₁.eval Unbounded.interpretation x 0 <;> simp
      simp [hpt]
    change (𝔼 x : Fin 4 → Bool,
      if C₁.eval Unbounded.interpretation x 0 = false then (1 : ℝ) else 0) = _ at hf
    norm_num at hf; linarith
  have h2 : (𝔼 y : Fin 4 → Bool,
      if C₂.eval Unbounded.interpretation y 0 = true then (1 : ℝ) else 0) = 1 / 4 := by
    have hf := expect_paddedTribesCircuit_false (v' := 1) (w' := 2) (N := 4)
      (by norm_num) (by norm_num) (by norm_num)
    have hadd : (𝔼 y : Fin 4 → Bool,
        if C₂.eval Unbounded.interpretation y 0 = true then (1 : ℝ) else 0) +
      (𝔼 y : Fin 4 → Bool,
        if C₂.eval Unbounded.interpretation y 0 = false then (1 : ℝ) else 0) = 1 := by
      rw [← Finset.expect_add_distrib]
      have hpt : ∀ y : Fin 4 → Bool,
          (if C₂.eval Unbounded.interpretation y 0 = true then (1 : ℝ) else 0) +
          (if C₂.eval Unbounded.interpretation y 0 = false then (1 : ℝ) else 0) = 1 := fun y => by
        cases C₂.eval Unbounded.interpretation y 0 <;> simp
      simp [hpt]
    change (𝔼 y : Fin 4 → Bool,
      if C₂.eval Unbounded.interpretation y 0 = false then (1 : ℝ) else 0) = _ at hf
    norm_num at hf; linarith
  obtain ⟨q, m, hq, hm, hdepth, hbal, _⟩ :=
    lem_al_trick (n := 4) (d := 2) (by norm_num) C₁ C₂ (depthWith_paddedTribesCircuit_le _)
      (depthWith_paddedTribesCircuit_le _) (ε₁ := 1 / 8)
      (by rw [h1]; norm_num) (by rw [h2]; norm_num)
  exact ⟨q, m, hq, hm, hdepth, hbal⟩

/-- Concrete non-degenerate witness for Fact 15 repaired (`fact_rs_design_repaired`) at prime
`v = 5`, length `w = 4`, degree `ℓ = 2` (`25` codewords over `Fin 5 → Fin 4`, `2`-wise uniform and
a `2`-design). -/
theorem nonvacuity_rs_design_repaired :
    IsKWiseUniform (rsCode 5 4 2) 2 ∧ IsDesign (rsCode 5 4 2) ((4 : ℝ) - (2 : ℝ)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact fact_rs_design_repaired (v := 5) (w := 4) (ℓ := 2) (by norm_num) (by norm_num)

end Papers.arxiv_2406_19467
