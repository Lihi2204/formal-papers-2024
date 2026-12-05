module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surendra Ghentiyala, Venkatesan Guruswami,
   "New constructions of pseudorandom codes", arXiv:2409.07580,
   https://arxiv.org/abs/2409.07580. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07580.BranchingProgramBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time-Space Hardness of `Θ(log n)`-Sparse LPN (Appendix A & Lemma 6.3)

This module formalizes Definition 6.1–6.2, Lemma 6.3 (`lem: TShardness`, `time-space.tex:3-16`),
and Lemma A.6 (`appendix.tex:30-39`) of Ghentiyala and Guruswami,
*New constructions of pseudorandom codes* (`arXiv:2409.07580`), combining `sphere_isEpsDeltaBiased`
(`lem: ts-lem1`), `l2Extractor_transpose_of_epsDeltaBiased` (`lem: ts-lem2`), and
`l2Extractor_bp_learning_and_nextBit_bound` (`lem: ts-lem3`) unconditionally under standard Lean
axioms.

## Main definitions

* `Papers.arxiv_2409_07580.sparseParityMatrix`: the parity matrix
  `M_n : {0,1}^n × S_{ℓ, n} → {-1, 1}` for `ℓ`-sparse LPN (`time-space.tex:4`).
* `Papers.arxiv_2409_07580.NextBitUnpredictable`: next-bit unpredictability of a family of
  binary distributions against a class of predictors (`time-space.tex:7-12`).

## Main results

* `sparseLPN_timeSpace_unlearnable` (Lemma A.6, `appendix.tex:30-37`): no polynomial-sample,
  `O(n log^{0.99}(n) / ε)`-space branching program learns a `Θ(log n)`-sparse LPN secret with
  non-negligible probability.
* `sparseLPN_timeSpace_nextBit_unpredictable` (Lemma 6.3, `lem: TShardness`,
  `time-space.tex:13-16`): noisy `Θ(log n)`-sparse LPN samples are next-bit unpredictable for
  polynomial-sample, `O(n log^{0.99}(n) / ε)`-space branching programs (including both upper and
  lower bias bounds `|Pr[pred = b] - 1 / 2| = negl(n)`).
-/

public section

namespace Papers.arxiv_2409_07580

open Cslib Cslib.Crypto
open scoped BigOperators NNReal

/-! ### Sparse-parity matrix and next-bit unpredictability (`time-space.tex:3-12`) -/

/-- The `±1` parity matrix `M(a, s) = (-1)^{a · s}` on queries `a ∈ {0, 1}^n` and `ℓ`-sparse
secrets `s ∈ S_{ℓ, n}` (`time-space.tex:4`). -/
@[expose]
def sparseParityMatrix (ℓ n : ℕ) : (Fin n → Bool) → ↥(hammingSphere ℓ n) → ℝ :=
  fun a s => paritySign (boolInnerProd a s.1)

theorem sparseParityMatrix_apply (ℓ n : ℕ) (a : Fin n → Bool) (s : ↥(hammingSphere ℓ n)) :
    sparseParityMatrix ℓ n a s = paritySign (boolInnerProd a s.1) :=
  rfl

/-- **Definition 6.2 (`time-space.tex:7-12`)**: a family of distributions
`D n : PMF (Fin (L n) → Bool)` is next-bit unpredictable for an adversary class `Admissible` if
for every bit index sequence `idx n : Fin (L n)` and every admissible predictor `A`,
`Pr[A(X_{< idx}) = X_{idx}] ≤ 1 / 2 + negl(n)`. -/
@[expose]
def NextBitUnpredictable {L : ℕ → ℕ} (D : ∀ n, PMF (Fin (L n) → Bool))
    (Admissible : (idx : ∀ n, Fin (L n)) →
      (∀ n, (Fin (idx n).val → Bool) → PMF Bool) → Prop) : Prop :=
  ∀ (idx : ∀ n, Fin (L n)) (A : ∀ n, (Fin (idx n).val → Bool) → PMF Bool),
    Admissible idx A →
      Negligible fun n =>
        Real.toNNReal ((((D n).bind fun x =>
          (A n (fun j => x ⟨j.val, lt_trans j.isLt (idx n).isLt⟩)).map fun g =>
            decide (g = x (idx n))) true).toReal - 1 / 2)

/-! ### Asymptotic helper bounds for `ℓ(n) = Θ(log n)` -/

private theorem log_log_tendsto_atTop :
    Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private theorem negligible_two_rpow_neg_log_loglog {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α) :
    Negligible fun n =>
      Real.toNNReal (C * (2 : ℝ) ^ (-(α * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))))) := by
  rw [negligible_iff_coe]
  intro d
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hllog_big : ∀ᶠ n : ℕ in Filter.atTop,
      ((d : ℝ) + 1) / (α * Real.log 2) ≤ Real.log (Real.log (n : ℝ)) :=
    log_log_tendsto_atTop.eventually_ge_atTop _
  have hinv_zero : Filter.Tendsto (fun n : ℕ => C / (n : ℝ)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun x : ℝ => C / x) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    exact h0.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ hinv_zero
  refine (hllog_big.and (Filter.eventually_ge_atTop 3)).mono fun n ⟨hll, hn3⟩ => ?_
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  dsimp only
  rw [Real.coe_toNNReal _ (by positivity)]
  have hexp_le : (2 : ℝ) ^ (-(α * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) ≤
      1 / ((n : ℝ) ^ (d + 1)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hpow : 1 / ((n : ℝ) ^ (d + 1)) = Real.exp (-((d : ℝ) + 1) * Real.log (n : ℝ)) := by
      rw [one_div, neg_mul, Real.exp_neg, ← Nat.cast_add_one, Real.exp_nat_mul,
        Real.exp_log hn_pos]
    rw [hpow]
    refine Real.exp_le_exp.mpr ?_
    have h1 : (d : ℝ) + 1 ≤ Real.log (Real.log (n : ℝ)) * (α * Real.log 2) :=
      (div_le_iff₀ (by positivity)).mp hll
    have h2 : ((d : ℝ) + 1) * Real.log (n : ℝ) ≤
        (Real.log (Real.log (n : ℝ)) * (α * Real.log 2)) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right h1 hlog_pos.le
    linarith
  have hmul : (n : ℝ) ^ d *
      (C * (2 : ℝ) ^ (-(α * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))))) ≤
      (n : ℝ) ^ d * (C * (1 / ((n : ℝ) ^ (d + 1)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hC) (by positivity)
  refine hmul.trans (le_of_eq ?_)
  rw [pow_succ]; field_simp

private theorem sparseLPN_extractor_params_eventually {ℓ : ℕ → ℕ} {ε : ℕ → ℝ}
    {c₀ c₁ c₂ C_W : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hCW : 0 ≤ C_W)
    (hℓ_lo : ∀ᶠ n : ℕ in Filter.atTop, c₁ * Real.log (n : ℝ) ≤ (ℓ n : ℝ))
    (hℓ_hi : ∀ᶠ n : ℕ in Filter.atTop, (ℓ n : ℝ) ≤ c₂ * Real.log (n : ℝ))
    (hε_pos : ∀ n, 0 < ε n)
    {q W : ℕ → ℕ} (hq_poly : Cslib.PolynomiallyBounded q)
    (hW_bound : ∀ᶠ n : ℕ in Filter.atTop,
      (W n : ℝ) ≤ (2 : ℝ) ^ (C_W * (n : ℝ) * (Real.log (n : ℝ)) ^ (0.99 : ℝ) / ε n)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ ℓ n ∧ (ℓ n : ℝ) ≤ (n : ℝ) ^ (0.9 : ℝ) ∧
      ∃ (k' ℓ' r' : ℝ),
        200 ≤ k' ∧ 200 ≤ ℓ' ∧ 200 ≤ r' ∧
        (2 : ℝ) ^ (2 * ℓ' + 2 * r') * ((ℓ n : ℝ) ^ (-c₀ * (ℓ n : ℝ))) ≤ 1 / 2 ∧
        2 * (2 : ℝ) ^ (2 * ℓ' + 2 * r') *
          ((2 : ℝ) ^ (-c₀ * (n : ℝ) / ((ℓ n : ℝ) ^ (0.01 : ℝ)))) ≤ (2 : ℝ) ^ (-k') ∧
        (q n : ℝ) ≤ (2 : ℝ) ^ (min (r' / 2) (min ((1 - (1 / 2 : ℝ)) * k' / 2)
          ((1 - (1 / 2 : ℝ)) * ℓ' / 2 - 1))) ∧
        (W n : ℝ) ≤ (2 : ℝ) ^ ((1 / 100 : ℝ) * k' * ℓ' / (2 * ε n)) ∧
        (c₀ * c₁ / 128) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
          min (r' / 2) (min ((1 - (1 / 2 : ℝ)) * k' / 2) ((1 - (1 / 2 : ℝ)) * ℓ' / 2 - 1)) := by
  rcases hq_poly with ⟨d_q, hq_ev⟩
  let C_q : ℕ := 1
  have hlog_atTop : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hℓ_atTop : Filter.Tendsto (fun n : ℕ => (ℓ n : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop hℓ_lo ?_
    exact Filter.Tendsto.const_mul_atTop hc₁ hlog_atTop
  have hℓ_le_n09 : ∀ᶠ n : ℕ in Filter.atTop, (ℓ n : ℝ) ≤ (n : ℝ) ^ (0.9 : ℝ) := by
    have h0 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (0.9 : ℝ)) Filter.atTop (nhds 0) :=
      isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.9) |>.tendsto_div_nhds_zero
    have h1 := ((tendsto_const_nhds (x := c₂)).mul h0).comp tendsto_natCast_atTop_atTop
    have hlt1 : ∀ᶠ n : ℕ in Filter.atTop, c₂ * (Real.log (n : ℝ) / (n : ℝ) ^ (0.9 : ℝ)) < 1 :=
      h1.eventually (gt_mem_nhds (by norm_num : c₂ * 0 < 1))
    refine (hℓ_hi.and (hlt1.and (Filter.eventually_ge_atTop 2))).mono fun n ⟨hhi, hlt, hn2⟩ => ?_
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hpow_pos : 0 < (n : ℝ) ^ (0.9 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have h2 : c₂ * Real.log (n : ℝ) < (n : ℝ) ^ (0.9 : ℝ) := by
      have : c₂ * (Real.log (n : ℝ) / (n : ℝ) ^ (0.9 : ℝ)) =
          (c₂ * Real.log (n : ℝ)) / (n : ℝ) ^ (0.9 : ℝ) := by ring
      rw [this] at hlt
      exact (div_lt_one hpow_pos).mp hlt
    linarith
  have hlog2_div_n09 : Filter.Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (0.9 : ℝ))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (0.45 : ℝ)) Filter.atTop (nhds 0) :=
      isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.45) |>.tendsto_div_nhds_zero
    have hsq := (h0.mul h0).comp tendsto_natCast_atTop_atTop
    have heq : ∀ᶠ n : ℕ in Filter.atTop,
        (Real.log (n : ℝ) / (n : ℝ) ^ (0.45 : ℝ)) * (Real.log (n : ℝ) / (n : ℝ) ^ (0.45 : ℝ)) =
          (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (0.9 : ℝ) :=
      (Filter.eventually_ge_atTop 1).mono fun n hn1 => by
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        rw [div_mul_div_comm, ← sq, ← Real.rpow_add hn_pos]; norm_num
    simpa using hsq.congr' heq
  have hlog_ge_big : ∀ᶠ n : ℕ in Filter.atTop,
      max (max 16 (2 / c₁)) (1 / c₁) ≤ Real.log (n : ℝ) :=
    hlog_atTop.eventually_ge_atTop _
  have hloglog_big : ∀ᶠ n : ℕ in Filter.atTop,
      max (max (max 100 (4 * |Real.log c₁|)) (1600 * ((d_q : ℝ) + 2) / (c₀ * c₁)))
        (160000 * C_W * c₂ ^ (0.01 : ℝ) / (c₀ ^ 2 * c₁)) ≤
      Real.log (Real.log (n : ℝ)) :=
    log_log_tendsto_atTop.eventually_ge_atTop _
  have hℓ_big : ∀ᶠ n : ℕ in Filter.atTop, (16 : ℝ) ≤ (ℓ n : ℝ) :=
    hℓ_atTop.eventually_ge_atTop 16
  have hratio_small : ∀ᶠ n : ℕ in Filter.atTop,
      (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (0.9 : ℝ) ≤ 1 / (16 * (c₂ ^ 2 + 1)) :=
    hlog2_div_n09.eventually (Iic_mem_nhds (by positivity))
  have hn_big : ∀ᶠ n : ℕ in Filter.atTop, max 16 (2 * (C_q + 1)) ≤ n :=
    Filter.eventually_ge_atTop _
  have hq_ev' : ∀ᶠ n : ℕ in Filter.atTop, (q n : ℝ) ≤ 2 * ((C_q : ℝ) + 1) * (n : ℝ) ^ d_q :=
    (hq_ev.and (Filter.eventually_ge_atTop 1)).mono fun n ⟨hqn, hn1⟩ => by
      have h1 : (q n : ℝ) ≤ (n : ℝ) ^ d_q := by exact_mod_cast hqn
      have h2 : (1 : ℝ) ≤ (n : ℝ) ^ d_q := one_le_pow₀ (by exact_mod_cast hn1)
      dsimp only [C_q]; push_cast; linarith
  refine (((((hℓ_lo.and hℓ_hi).and (hℓ_le_n09.and hW_bound)).and
    ((hlog_ge_big.and hloglog_big).and (hℓ_big.and hratio_small))).and
    (hn_big.and hq_ev'))).mono fun n ⟨⟨⟨⟨hlo, hhi⟩, ⟨hle09, hWn⟩⟩,
      ⟨⟨hlogb, hllogb⟩, ⟨hℓ16, hrat⟩⟩⟩, ⟨hnb, hqn⟩⟩ => ?_
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hnb
  have hn_Cq : 2 * (C_q + 1) ≤ n := le_trans (le_max_right _ _) hnb
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hℓ1 : 1 ≤ ℓ n := by exact_mod_cast (show (1 : ℝ) ≤ ℓ n by linarith)
  have hℓ_pos : (0 : ℝ) < ℓ n := by linarith
  have hlog_ge16 : (16 : ℝ) ≤ Real.log (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogb
  have hllog_ge100 : (100 : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hllogb
  have hllog_ge4 : 4 * |Real.log c₁| ≤ Real.log (Real.log (n : ℝ)) :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hllogb
  have hllog_dq : 1600 * ((d_q : ℝ) + 2) / (c₀ * c₁) ≤ Real.log (Real.log (n : ℝ)) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hllogb
  have hllog_W : 160000 * C_W * c₂ ^ (0.01 : ℝ) / (c₀ ^ 2 * c₁) ≤ Real.log (Real.log (n : ℝ)) :=
    le_trans (le_max_right _ _) hllogb
  set L_eps : ℝ := c₀ * (ℓ n : ℝ) * Real.logb 2 (ℓ n : ℝ)
  set L_del : ℝ := c₀ * (n : ℝ) / ((ℓ n : ℝ) ^ (0.01 : ℝ))
  set ℓ' : ℝ := L_eps / 8
  set r' : ℝ := L_eps / 8
  set k' : ℝ := L_del / 2 - 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog_ℓ_ge : (1 / 2 : ℝ) * Real.log (Real.log (n : ℝ)) ≤ Real.log (ℓ n : ℝ) := by
    have h1 : Real.log (c₁ * Real.log (n : ℝ)) ≤ Real.log (ℓ n : ℝ) :=
      Real.log_le_log (by positivity) hlo
    rw [Real.log_mul hc₁.ne' (by linarith)] at h1
    have h2 : -|Real.log c₁| ≤ Real.log c₁ := neg_abs_le _
    linarith
  have hlogb_ge : (1 / 2 : ℝ) * Real.log (Real.log (n : ℝ)) ≤ Real.logb 2 (ℓ n : ℝ) := by
    rw [Real.logb]
    have h1 : Real.log (ℓ n : ℝ) ≤ Real.log (ℓ n : ℝ) / Real.log 2 :=
      le_div_self (by linarith) hlog2_pos hlog2_le1
    linarith
  have hLeps_ge : (c₀ * c₁ / 2) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ L_eps := by
    have h1 : c₁ * Real.log (n : ℝ) * ((1 / 2 : ℝ) * Real.log (Real.log (n : ℝ))) ≤
        (ℓ n : ℝ) * Real.logb 2 (ℓ n : ℝ) :=
      mul_le_mul hlo hlogb_ge (by positivity) hℓ_pos.le
    have h2 := mul_le_mul_of_nonneg_left h1 hc₀.le
    dsimp only [L_eps]; linarith
  have hLeps_big : (25600 : ℝ) ≤ L_eps := by
    have h1 : 1600 * ((d_q : ℝ) + 2) ≤ Real.log (Real.log (n : ℝ)) * (c₀ * c₁) :=
      (div_le_iff₀ (by positivity)).mp hllog_dq
    have h2 : (3200 : ℝ) ≤ c₀ * c₁ * Real.log (Real.log (n : ℝ)) := by
      have : (2 : ℝ) ≤ (d_q : ℝ) + 2 := by
        linarith [show (0 : ℝ) ≤ d_q by exact_mod_cast Nat.zero_le _]
      linarith
    have h3 : (25600 : ℝ) ≤ (c₀ * c₁ / 2) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
      have h4 : (16 : ℝ) * 3200 ≤ Real.log (n : ℝ) * (c₀ * c₁ * Real.log (Real.log (n : ℝ))) :=
        mul_le_mul hlog_ge16 h2 (by norm_num) (by linarith)
      linarith
    linarith
  have hLeps_le : L_eps ≤ c₀ * (c₂ * Real.log (n : ℝ)) * (Real.log (n : ℝ) / Real.log 2) := by
    have hlogb_le : Real.logb 2 (ℓ n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
      rw [Real.logb]
      refine div_le_div_of_nonneg_right (Real.log_le_log hℓ_pos ?_) hlog2_pos.le
      exact hle09.trans (by
        have h1 : (n : ℝ) ^ (0.9 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1r (by norm_num)
        simpa using h1)
    have h1 : (ℓ n : ℝ) * Real.logb 2 (ℓ n : ℝ) ≤
        (c₂ * Real.log (n : ℝ)) * (Real.log (n : ℝ) / Real.log 2) :=
      mul_le_mul hhi hlogb_le (Real.logb_nonneg (by norm_num) (by linarith)) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 hc₀.le
    dsimp only [L_eps]; linarith
  have hLdel_ge_n09 : c₀ * (n : ℝ) ^ (0.9 : ℝ) ≤ L_del := by
    have h1 : (ℓ n : ℝ) ^ (0.01 : ℝ) ≤ (n : ℝ) ^ (0.1 : ℝ) := by
      calc (ℓ n : ℝ) ^ (0.01 : ℝ) ≤ ((n : ℝ) ^ (0.9 : ℝ)) ^ (0.01 : ℝ) :=
            Real.rpow_le_rpow hℓ_pos.le hle09 (by norm_num)
        _ = (n : ℝ) ^ (0.009 : ℝ) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
        _ ≤ (n : ℝ) ^ (0.1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1r (by norm_num)
    have hdiv : (n : ℝ) / (n : ℝ) ^ (0.1 : ℝ) ≤ (n : ℝ) / (ℓ n : ℝ) ^ (0.01 : ℝ) :=
      div_le_div_of_nonneg_left hn_pos.le (Real.rpow_pos_of_pos hℓ_pos _) h1
    have hpow : (n : ℝ) / (n : ℝ) ^ (0.1 : ℝ) = (n : ℝ) ^ (0.9 : ℝ) := by
      calc (n : ℝ) / (n : ℝ) ^ (0.1 : ℝ)
          = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (0.1 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 - 0.1 : ℝ) := (Real.rpow_sub hn_pos 1 0.1).symm
        _ = (n : ℝ) ^ (0.9 : ℝ) := by norm_num
    rw [hpow] at hdiv
    dsimp only [L_del]; rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hdiv hc₀.le
  have hLeps_le_Ldel : 4 * L_eps ≤ L_del := by
    have h1 : L_eps ≤ 2 * c₀ * c₂ * (Real.log (n : ℝ)) ^ 2 := by
      have hdiv : Real.log (n : ℝ) / Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
        rw [div_le_iff₀ hlog2_pos]; nlinarith only [hlog2_lo, hlog_ge16]
      have h2 : (c₂ * Real.log (n : ℝ)) * (Real.log (n : ℝ) / Real.log 2) ≤
          2 * c₂ * (Real.log (n : ℝ)) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hdiv
          (show 0 ≤ c₂ * Real.log (n : ℝ) by nlinarith only [hc₂, hlog_ge16])
        linarith only [hm, show (c₂ * Real.log (n : ℝ)) * (2 * Real.log (n : ℝ)) =
          2 * c₂ * (Real.log (n : ℝ)) ^ 2 by ring]
      have h3 := mul_le_mul_of_nonneg_left h2 hc₀.le
      linarith only [hLeps_le, h3]
    have h2 : (Real.log (n : ℝ)) ^ 2 ≤ (1 / (16 * (c₂ ^ 2 + 1))) * (n : ℝ) ^ (0.9 : ℝ) :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hrat
    have hsmall_c : 8 * c₂ * (1 / (16 * (c₂ ^ 2 + 1))) ≤ 1 := by
      have hpos : 0 < 16 * (c₂ ^ 2 + 1) := by positivity
      have h2c : c₂ ≤ c₂ ^ 2 + 1 := by nlinarith only [sq_nonneg (c₂ - 1)]
      rw [mul_one_div, div_le_one hpos]; linarith only [h2c, sq_nonneg c₂]
    have h3 : 4 * (2 * c₀ * c₂ * (Real.log (n : ℝ)) ^ 2) ≤ c₀ * (n : ℝ) ^ (0.9 : ℝ) := by
      calc 4 * (2 * c₀ * c₂ * (Real.log (n : ℝ)) ^ 2)
          = c₀ * (8 * c₂ * (Real.log (n : ℝ)) ^ 2) := by ring
        _ ≤ c₀ * (8 * c₂ * ((1 / (16 * (c₂ ^ 2 + 1))) * (n : ℝ) ^ (0.9 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) hc₀.le
        _ = c₀ * ((8 * c₂ * (1 / (16 * (c₂ ^ 2 + 1)))) * (n : ℝ) ^ (0.9 : ℝ)) := by ring
        _ ≤ c₀ * (1 * (n : ℝ) ^ (0.9 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall_c (by positivity)) hc₀.le
        _ = c₀ * (n : ℝ) ^ (0.9 : ℝ) := by ring
    linarith only [h1, h3, hLdel_ge_n09]
  have hr_ge : (c₀ * c₁ / 128) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
      min (r' / 2) (min ((1 - (1 / 2 : ℝ)) * k' / 2) ((1 - (1 / 2 : ℝ)) * ℓ' / 2 - 1)) := by
    have hbase : (c₀ * c₁ / 128) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ L_eps / 64 := by
      linarith
    apply le_min
    · dsimp only [r']; linarith
    · apply le_min
      · dsimp only [k']; linarith
      · dsimp only [ℓ']; linarith
  refine ⟨hℓ1, hle09, k', ℓ', r', ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr_ge⟩
  · dsimp only [k']; linarith
  · dsimp only [ℓ']; linarith
  · dsimp only [r']; linarith
  · have hℓ_pow : (ℓ n : ℝ) ^ (-c₀ * (ℓ n : ℝ)) = (2 : ℝ) ^ (-L_eps) := by
      have h2eq : (ℓ n : ℝ) = (2 : ℝ) ^ (Real.logb 2 (ℓ n : ℝ)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hℓ_pos).symm
      calc (ℓ n : ℝ) ^ (-c₀ * (ℓ n : ℝ))
          = ((2 : ℝ) ^ (Real.logb 2 (ℓ n : ℝ))) ^ (-c₀ * (ℓ n : ℝ)) := by rw [← h2eq]
        _ = (2 : ℝ) ^ (Real.logb 2 (ℓ n : ℝ) * (-c₀ * (ℓ n : ℝ))) :=
            (Real.rpow_mul (by norm_num) _ _).symm
        _ = (2 : ℝ) ^ (-L_eps) := by congr 1; dsimp only [L_eps]; ring
    rw [hℓ_pow, ← Real.rpow_add (by norm_num), show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    dsimp only [ℓ', r']; linarith
  · have hLdel_eq : -c₀ * (n : ℝ) / ((ℓ n : ℝ) ^ (0.01 : ℝ)) = -L_del := by
      dsimp only [L_del]; ring
    rw [hLdel_eq]
    have h2eq : 2 * (2 : ℝ) ^ (2 * ℓ' + 2 * r') * (2 : ℝ) ^ (-L_del) =
        (2 : ℝ) ^ (1 + (2 * ℓ' + 2 * r') + (-L_del)) := by
      calc 2 * (2 : ℝ) ^ (2 * ℓ' + 2 * r') * (2 : ℝ) ^ (-L_del)
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (2 * ℓ' + 2 * r') * (2 : ℝ) ^ (-L_del) := by
            rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (1 + (2 * ℓ' + 2 * r')) * (2 : ℝ) ^ (-L_del) := by
            rw [← Real.rpow_add (by norm_num)]
        _ = (2 : ℝ) ^ (1 + (2 * ℓ' + 2 * r') + (-L_del)) := by
            rw [← Real.rpow_add (by norm_num)]
    rw [h2eq]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    dsimp only [ℓ', r', k']; linarith
  · have hq_le_pow : (q n : ℝ) ≤ (n : ℝ) ^ (d_q + 2) := by
      have hCq_le : 2 * ((C_q : ℝ) + 1) ≤ (n : ℝ) ^ 2 := by
        have h1 : 2 * ((C_q : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hn_Cq
        have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1r]
        linarith only [h1, h2]
      calc (q n : ℝ) ≤ 2 * ((C_q : ℝ) + 1) * (n : ℝ) ^ d_q := hqn
        _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ d_q := mul_le_mul_of_nonneg_right hCq_le (by positivity)
        _ = (n : ℝ) ^ (d_q + 2) := by rw [← pow_add, add_comm]
    have hpow_le_two : (n : ℝ) ^ (d_q + 2) ≤
      (2 : ℝ) ^ (2 * ((d_q : ℝ) + 2) * Real.log (n : ℝ)) := by
      rw [show (n : ℝ) ^ (d_q + 2) = Real.exp (((d_q : ℝ) + 2) * Real.log (n : ℝ)) by
          rw [show (d_q : ℝ) + 2 = ((d_q + 2 : ℕ) : ℝ) by push_cast; rfl,
            Real.exp_nat_mul, Real.exp_log hn_pos],
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine Real.exp_le_exp.mpr ?_
      have h1 : ((d_q : ℝ) + 2) * Real.log (n : ℝ) ≤
          (2 * Real.log 2) * (((d_q : ℝ) + 2) * Real.log (n : ℝ)) :=
        le_mul_of_one_le_left (by positivity) (by linarith only [hlog2_lo])
      linarith only [h1]
    have hexp_le : 2 * ((d_q : ℝ) + 2) * Real.log (n : ℝ) ≤
        (c₀ * c₁ / 128) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
      have h1 : 1600 * ((d_q : ℝ) + 2) ≤ Real.log (Real.log (n : ℝ)) * (c₀ * c₁) :=
        (div_le_iff₀ (by positivity)).mp hllog_dq
      have h2 : 2 * ((d_q : ℝ) + 2) ≤ (c₀ * c₁ / 128) * Real.log (Real.log (n : ℝ)) := by
        linarith only [h1]
      have h3 := mul_le_mul_of_nonneg_right h2 (by linarith only [hlog_ge16] : 0 ≤ Real.log (n : ℝ))
      linarith only [h3]
    exact hq_le_pow.trans (hpow_le_two.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hexp_le.trans hr_ge)))
  · refine hWn.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hε_n : 0 < ε n := hε_pos n
    have hnum_le : C_W * (n : ℝ) * (Real.log (n : ℝ)) ^ (0.99 : ℝ) ≤ (1 / 200 : ℝ) * k' * ℓ' := by
      have hk'_ge : L_del / 4 ≤ k' := by dsimp only [k']; linarith
      have hℓ_rpow_le : (ℓ n : ℝ) ^ (0.01 : ℝ) ≤
        c₂ ^ (0.01 : ℝ) * (Real.log (n : ℝ)) ^ (0.01 : ℝ) := by
        rw [← Real.mul_rpow hc₂.le (by linarith)]
        exact Real.rpow_le_rpow hℓ_pos.le hhi (by norm_num)
      have hLdel_ge2 : c₀ * (n : ℝ) / (c₂ ^ (0.01 : ℝ) * (Real.log (n : ℝ)) ^ (0.01 : ℝ)) ≤ L_del :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hℓ_rpow_le
      have hlog_div : Real.log (n : ℝ) / (Real.log (n : ℝ)) ^ (0.01 : ℝ) =
          (Real.log (n : ℝ)) ^ (0.99 : ℝ) := by
        calc Real.log (n : ℝ) / (Real.log (n : ℝ)) ^ (0.01 : ℝ)
            = (Real.log (n : ℝ)) ^ (1 : ℝ) / (Real.log (n : ℝ)) ^ (0.01 : ℝ) := by
              rw [Real.rpow_one]
          _ = (Real.log (n : ℝ)) ^ (1 - 0.01 : ℝ) := (Real.rpow_sub (by linarith) 1 0.01).symm
          _ = (Real.log (n : ℝ)) ^ (0.99 : ℝ) := by norm_num
      have hprod_ge : (c₀ ^ 2 * c₁ / (12800 * c₂ ^ (0.01 : ℝ))) * (n : ℝ) *
            (Real.log (n : ℝ)) ^ (0.99 : ℝ) * Real.log (Real.log (n : ℝ)) ≤
          (1 / 200 : ℝ) * k' * ℓ' := by
        have hk_lo : (c₀ / (4 * c₂ ^ (0.01 : ℝ))) * ((n : ℝ) / (Real.log (n : ℝ)) ^ (0.01 : ℝ)) ≤
          k' := by
          have : (c₀ / (4 * c₂ ^ (0.01 : ℝ))) * ((n : ℝ) / (Real.log (n : ℝ)) ^ (0.01 : ℝ)) =
              (c₀ * (n : ℝ) / (c₂ ^ (0.01 : ℝ) * (Real.log (n : ℝ)) ^ (0.01 : ℝ))) / 4 := by ring
          rw [this]; linarith
        have hℓ'_lo : (c₀ * c₁ / 16) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ ℓ' := by
          dsimp only [ℓ']; linarith
        have hk'_nn : 0 ≤ k' := by dsimp only [k']; linarith only [hLeps_big, hLeps_le_Ldel]
        have hℓ'_lo_nn :
            0 ≤ (c₀ * c₁ / 16) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) :=
          mul_nonneg (mul_nonneg (by positivity) (by linarith only [hlog_ge16]))
            (by linarith only [hllog_ge100])
        have hmul := mul_le_mul hk_lo hℓ'_lo hℓ'_lo_nn hk'_nn
        have hmul2 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 1 / 200)
        rw [mul_assoc (1 / 200 : ℝ) k' ℓ']
        refine le_trans (le_of_eq ?_) hmul2
        rw [← hlog_div]; ring
      have hcoef : C_W ≤
        (c₀ ^ 2 * c₁ / (12800 * c₂ ^ (0.01 : ℝ))) * Real.log (Real.log (n : ℝ)) := by
        have h1 : 160000 * C_W * c₂ ^ (0.01 : ℝ) ≤
            Real.log (Real.log (n : ℝ)) * (c₀ ^ 2 * c₁) :=
          (div_le_iff₀ (by positivity)).mp hllog_W
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have hc2_nn : 0 ≤ c₂ ^ (0.01 : ℝ) := by positivity
        nlinarith only [h1, hCW, hc2_nn]
      have hfinal := mul_le_mul_of_nonneg_right hcoef
        (show 0 ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ (0.99 : ℝ) by positivity)
      calc C_W * (n : ℝ) * (Real.log (n : ℝ)) ^ (0.99 : ℝ)
          = C_W * ((n : ℝ) * (Real.log (n : ℝ)) ^ (0.99 : ℝ)) := by ring
        _ ≤ (c₀ ^ 2 * c₁ / (12800 * c₂ ^ (0.01 : ℝ))) * Real.log (Real.log (n : ℝ)) *
              ((n : ℝ) * (Real.log (n : ℝ)) ^ (0.99 : ℝ)) := hfinal
        _ = (c₀ ^ 2 * c₁ / (12800 * c₂ ^ (0.01 : ℝ))) * (n : ℝ) *
              (Real.log (n : ℝ)) ^ (0.99 : ℝ) * Real.log (Real.log (n : ℝ)) := by ring
        _ ≤ (1 / 200 : ℝ) * k' * ℓ' := hprod_ge
    rw [show (1 / 100 : ℝ) * k' * ℓ' / (2 * ε n) = ((1 / 200 : ℝ) * k' * ℓ') / ε n by ring]
    exact div_le_div_of_nonneg_right hnum_le hε_n.le

/-! ### Complement identity for `bpNextBitSuccess` -/

private theorem bpFullDist_sum_eq_one {A X : Type*} [Fintype A] [Fintype X]
    [Nonempty A] [Nonempty X] {m W : ℕ} (bp : LearningBP A m W) (M : A → X → ℝ) (β : ℝ) :
    ∑ v : Fin W, ∑ x : X, bpFullDist bp M β m le_rfl v x = 1 := by
  have hXpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hApos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hx : ∀ x : X, ∑ v : Fin W, bpFullDist bp M β m le_rfl v x = 1 / (Fintype.card X : ℝ) := by
    intro x
    have hrec : ∀ k (hk : k ≤ m),
        ∑ v : Fin W, bpFullDist bp M β k hk v x = 1 / (Fintype.card X : ℝ) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        simp only [bpFullDist_succ]; rw [Finset.sum_comm]
        have h1 : ∀ u : Fin W, ∑ w : Fin W, ∑ a : A, ∑ b : Bool,
              (if bp.step ⟨k, hk⟩ u a b = w then
                bpFullDist bp M β k (Nat.le_of_succ_le hk) u x *
                  ((1 / (Fintype.card A : ℝ)) * noisyBitProb M β a x b) else 0) =
            bpFullDist bp M β k (Nat.le_of_succ_le hk) u x := fun u => by
          rw [Finset.sum_comm]
          have h2 : ∀ a : A, ∑ w : Fin W, ∑ b : Bool,
                (if bp.step ⟨k, hk⟩ u a b = w then
                  bpFullDist bp M β k (Nat.le_of_succ_le hk) u x *
                    ((1 / (Fintype.card A : ℝ)) * noisyBitProb M β a x b) else 0) =
              bpFullDist bp M β k (Nat.le_of_succ_le hk) u x * (1 / (Fintype.card A : ℝ)) :=
                fun a => by
            rw [Finset.sum_comm]
            have h3 : ∀ b : Bool, ∑ w : Fin W, (if bp.step ⟨k, hk⟩ u a b = w then
                bpFullDist bp M β k (Nat.le_of_succ_le hk) u x *
                  ((1 / (Fintype.card A : ℝ)) * noisyBitProb M β a x b) else 0) =
                bpFullDist bp M β k (Nat.le_of_succ_le hk) u x *
                  ((1 / (Fintype.card A : ℝ)) * noisyBitProb M β a x b) := fun b => by simp
            simp_rw [h3, ← mul_assoc, ← Finset.mul_sum, noisyBitProb_sum_bool, mul_one]
          simp_rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
        simp_rw [h1]; exact ih (Nat.le_of_succ_le hk)
    exact hrec m le_rfl
  rw [Finset.sum_comm]; simp_rw [hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp

/-- Predicting `pred` and predicting `!pred` have probabilities summing to `1`. -/
theorem bpNextBitSuccess_add_not {A X : Type*} [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    {m W : ℕ} (bp : LearningBP A m W) (M : A → X → ℝ) (β : ℝ) (pred : Fin W → A → Bool) :
    bpNextBitSuccess bp M β pred + bpNextBitSuccess bp M β (fun v a => !(pred v a)) = 1 := by
  have hApos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  rw [bpNextBitSuccess_eq_sum, bpNextBitSuccess_eq_sum, ← Finset.sum_add_distrib]
  have h1 : ∀ v : Fin W,
      (∑ a : A, (1 / (Fintype.card A : ℝ)) *
          ∑ x : X, bpFullDist bp M β m le_rfl v x * noisyBitProb M β a x (pred v a)) +
        (∑ a : A, (1 / (Fintype.card A : ℝ)) *
          ∑ x : X, bpFullDist bp M β m le_rfl v x * noisyBitProb M β a x (!(pred v a))) =
      ∑ x : X, bpFullDist bp M β m le_rfl v x := fun v => by
    rw [← Finset.sum_add_distrib]
    have h2 : ∀ a : A,
        (1 / (Fintype.card A : ℝ)) *
            ∑ x : X, bpFullDist bp M β m le_rfl v x * noisyBitProb M β a x (pred v a) +
          (1 / (Fintype.card A : ℝ)) *
            ∑ x : X, bpFullDist bp M β m le_rfl v x * noisyBitProb M β a x (!(pred v a)) =
        (1 / (Fintype.card A : ℝ)) * ∑ x : X, bpFullDist bp M β m le_rfl v x := fun a => by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_add]
      have hsum : noisyBitProb M β a x (pred v a) + noisyBitProb M β a x (!(pred v a)) = 1 := by
        cases pred v a <;> simp [noisyBitProb_eq_div] <;> ring
      rw [hsum, mul_one]
    simp_rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  simp_rw [h1]
  exact bpFullDist_sum_eq_one bp M β

/-! ### Lemma A.6 (`appendix.tex:30-37`) and Lemma 6.3 (`lem: TShardness`,
  `time-space.tex:13-16`) -/

/-- **Lemma A.6 (`appendix.tex:30-37`)**: for `ℓ(n) = Θ(log n)` (`c₁ log n ≤ ℓ(n) ≤ c₂ log n`
eventually), `0 < ε(n) ≤ 1 / 2`, any polynomially bounded sample count `q(n)`, and any space bound
`W(n) ≤ 2^{C_W n (log n)^{0.99} / ε(n)}`, every branching-program learner succeeds in recovering
the `ℓ`-sparse LPN secret with only negligible probability. -/
theorem sparseLPN_timeSpace_unlearnable {ℓ : ℕ → ℕ} {ε : ℕ → ℝ} {c₁ c₂ C_W : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hCW : 0 ≤ C_W)
    (hℓ_lo : ∀ᶠ n : ℕ in Filter.atTop, c₁ * Real.log (n : ℝ) ≤ (ℓ n : ℝ))
    (hℓ_hi : ∀ᶠ n : ℕ in Filter.atTop, (ℓ n : ℝ) ≤ c₂ * Real.log (n : ℝ))
    (hε_pos : ∀ n, 0 < ε n) (hε_le : ∀ n, ε n ≤ 1 / 2)
    {q W : ℕ → ℕ} (hq_poly : Cslib.PolynomiallyBounded q)
    (hW_bound : ∀ᶠ n : ℕ in Filter.atTop,
      (W n : ℝ) ≤ (2 : ℝ) ^ (C_W * (n : ℝ) * (Real.log (n : ℝ)) ^ (0.99 : ℝ) / ε n))
    (bp : ∀ n, LearningBP (Fin n → Bool) (q n) (W n))
    (guess : ∀ n, Fin (W n) → ↥(hammingSphere (ℓ n) n)) :
    Negligible fun n =>
      Real.toNNReal (bpLearningSuccess (bp n) (sparseParityMatrix (ℓ n) n) (2 * ε n) (guess n))
        := by
  obtain ⟨c₀, hc₀, hbias⟩ := sphere_isEpsDeltaBiased
  have hparams := sparseLPN_extractor_params_eventually hc₀ hc₁ hc₂ hCW hℓ_lo hℓ_hi hε_pos
    hq_poly hW_bound
  have hneg := negligible_two_rpow_neg_log_loglog (C := 10) (α := c₀ * c₁ / 128)
    (by norm_num) (by positivity)
  rw [negligible_iff_coe] at hneg ⊢
  intro d
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ (hneg d)
  refine hparams.mono fun n ⟨hℓ1, hle09, k', ℓ', r', hk', hℓ', hr', hε_sm, hδ_sm, hqm, hWm,
    hr_ge⟩ => ?_
  dsimp only
  have hExt : IsL2Extractor (sparseParityMatrix (ℓ n) n) k' ℓ' r' :=
    l2Extractor_transpose_of_epsDeltaBiased (hbias n (ℓ n) hℓ1 hle09) (by positivity) hε_sm hδ_sm
  have hℓ_le_n : ℓ n ≤ n := by
    have hn1 : 1 ≤ n := by
      by_contra h0; push Not at h0
      have hn0 : n = 0 := by omega
      rw [hn0, Nat.cast_zero, Real.zero_rpow (by norm_num)] at hle09
      have : (1 : ℝ) ≤ ℓ 0 := by exact_mod_cast (hn0 ▸ hℓ1)
      linarith
    have hpow : (n : ℝ) ^ (0.9 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
    rw [Real.rpow_one] at hpow
    exact_mod_cast hle09.trans hpow
  have : Nonempty ↥(hammingSphere (ℓ n) n) := (hammingSphere_nonempty hℓ_le_n).to_subtype
  have hbound := (l2Extractor_bp_learning_and_nextBit_bound hExt
    (c := 1 / 100) (γ := 1 / 2) (β := 2 * ε n)
    le_rfl (by linarith [Real.log_two_gt_d9]) (by norm_num)
    (by rw [div_le_iff₀ (Real.log_pos (by norm_num))]; linarith [Real.log_two_gt_d9])
    (by norm_num) hk' hℓ' hr' (by linarith [hε_pos n]) (by linarith [hε_le n])
    (bp n) hqm hWm).1 (guess n)
  have hle_rhs : bpLearningSuccess (bp n) (sparseParityMatrix (ℓ n) n) (2 * ε n) (guess n) ≤
      10 * (2 : ℝ) ^ (-((c₀ * c₁ / 128) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
    hbound.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by norm_num))
  have hrhs_nn :
      0 ≤ 10 * (2 : ℝ) ^ (-((c₀ * c₁ / 128) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
    positivity
  have htoNN : (Real.toNNReal (bpLearningSuccess (bp n) (sparseParityMatrix (ℓ n) n)
      (2 * ε n) (guess n)) : ℝ) ≤
      10 * (2 : ℝ) ^ (-((c₀ * c₁ / 128) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
    rw [Real.coe_toNNReal']
    exact max_le hle_rhs hrhs_nn
  rw [Real.coe_toNNReal _ hrhs_nn]
  exact mul_le_mul_of_nonneg_left htoNN (by positivity)

/-- **Lemma 6.3 (`lem: TShardness`, `time-space.tex:13-16`)**: for `ℓ(n) = Θ(log n)`,
`0 < ε(n) ≤ 1 / 2`, polynomially many samples `q(n)`, and branching-program width
`W(n) ≤ 2^{C_W n (log n)^{0.99} / ε(n)}`, every predictor `pred` achieves next-bit prediction
probability within a negligible margin of `1 / 2`:
`|Pr[pred(state_q, a_{q+1}) = a_{q+1} · s ⊕ e_{q+1}] - 1 / 2| = negl(n)`. -/
theorem sparseLPN_timeSpace_nextBit_unpredictable {ℓ : ℕ → ℕ} {ε : ℕ → ℝ} {c₁ c₂ C_W : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hCW : 0 ≤ C_W)
    (hℓ_lo : ∀ᶠ n : ℕ in Filter.atTop, c₁ * Real.log (n : ℝ) ≤ (ℓ n : ℝ))
    (hℓ_hi : ∀ᶠ n : ℕ in Filter.atTop, (ℓ n : ℝ) ≤ c₂ * Real.log (n : ℝ))
    (hε_pos : ∀ n, 0 < ε n) (hε_le : ∀ n, ε n ≤ 1 / 2)
    {q W : ℕ → ℕ} (hq_poly : Cslib.PolynomiallyBounded q)
    (hW_bound : ∀ᶠ n : ℕ in Filter.atTop,
      (W n : ℝ) ≤ (2 : ℝ) ^ (C_W * (n : ℝ) * (Real.log (n : ℝ)) ^ (0.99 : ℝ) / ε n))
    (bp : ∀ n, LearningBP (Fin n → Bool) (q n) (W n))
    (pred : ∀ n, Fin (W n) → (Fin n → Bool) → Bool) :
    Negligible fun n =>
      Real.toNNReal |bpNextBitSuccess (bp n) (sparseParityMatrix (ℓ n) n) (2 * ε n) (pred n) -
        1 / 2| := by
  obtain ⟨c₀, hc₀, hbias⟩ := sphere_isEpsDeltaBiased
  have hparams := sparseLPN_extractor_params_eventually hc₀ hc₁ hc₂ hCW hℓ_lo hℓ_hi hε_pos
    hq_poly hW_bound
  have hneg := negligible_two_rpow_neg_log_loglog (C := 10) (α := c₀ * c₁ / 128)
    (by norm_num) (by positivity)
  rw [negligible_iff_coe] at hneg ⊢
  intro d
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ (hneg d)
  refine hparams.mono fun n ⟨hℓ1, hle09, k', ℓ', r', hk', hℓ', hr', hε_sm, hδ_sm, hqm, hWm,
    hr_ge⟩ => ?_
  dsimp only
  have hExt : IsL2Extractor (sparseParityMatrix (ℓ n) n) k' ℓ' r' :=
    l2Extractor_transpose_of_epsDeltaBiased (hbias n (ℓ n) hℓ1 hle09) (by positivity) hε_sm hδ_sm
  have hℓ_le_n : ℓ n ≤ n := by
    have hn1 : 1 ≤ n := by
      by_contra h0; push Not at h0
      have hn0 : n = 0 := by omega
      rw [hn0, Nat.cast_zero, Real.zero_rpow (by norm_num)] at hle09
      have : (1 : ℝ) ≤ ℓ 0 := by exact_mod_cast (hn0 ▸ hℓ1)
      linarith
    have hpow : (n : ℝ) ^ (0.9 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
    rw [Real.rpow_one] at hpow
    exact_mod_cast hle09.trans hpow
  have : Nonempty ↥(hammingSphere (ℓ n) n) := (hammingSphere_nonempty hℓ_le_n).to_subtype
  have hnb := (l2Extractor_bp_learning_and_nextBit_bound hExt
    (c := 1 / 100) (γ := 1 / 2) (β := 2 * ε n)
    le_rfl (by linarith [Real.log_two_gt_d9]) (by norm_num)
    (by rw [div_le_iff₀ (Real.log_pos (by norm_num))]; linarith [Real.log_two_gt_d9])
    (by norm_num) hk' hℓ' hr' (by linarith [hε_pos n]) (by linarith [hε_le n])
    (bp n) hqm hWm).2
  have hhi := hnb (pred n)
  have hlo_not := hnb (fun v a => !(pred n v a))
  have hsum1 := bpNextBitSuccess_add_not (bp n) (sparseParityMatrix (ℓ n) n) (2 * ε n) (pred n)
  have habs : |bpNextBitSuccess (bp n) (sparseParityMatrix (ℓ n) n) (2 * ε n) (pred n) - 1 / 2| ≤
      10 * (2 : ℝ) ^ (-((c₀ * c₁ / 128) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
    have h2r : (2 : ℝ) ^ (-min (r' / 2) (min ((1 - (1 / 2 : ℝ)) * k' / 2)
        ((1 - (1 / 2 : ℝ)) * ℓ' / 2 - 1))) ≤
        (2 : ℝ) ^ (-((c₀ * c₁ / 128) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [abs_le]
    constructor <;> linarith
  rw [Real.coe_toNNReal _ (abs_nonneg _), Real.coe_toNNReal _ (by positivity)]
  exact mul_le_mul_of_nonneg_left habs (by positivity)

end Papers.arxiv_2409_07580
