module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, Honghao Lin, David P. Woodruff,
   "Optimal Sketching for Residual Error Estimation for Matrix and Vector Norms",
   arXiv:2408.08494, https://arxiv.org/abs/2408.08494. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08494.FpFine
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Algorithm 1 & Theorem 4.4: `ℓ_p` Residual Error Estimation (`arXiv:2408.08494`, §4.1)

Formalizes Algorithm 1 (`main.tex:642–667`) and **Theorem 4.4** (`main.tex:733–735`): stacking an
`ℓ_p` CountSketch (`LpCountSketch.lean`) with the linear turnstile `(1 ± η)`-`F_p` estimator
(`FpFine.lean`), subtracting the top-`k` estimated coordinates `(j, -x̂_j)` via linearity of the
sketch `S_fp *ᵥ (x - x̂_J) = S_fp *ᵥ x - S_fp *ᵥ x̂_J`, and outputting the `F_p` estimate of the
residual `x - x̂_J`.

## Main definitions

- `Papers.arxiv_2408_08494.Alg1Seed`: product seed of CountSketch and the linear `F_p` sketch.
- `Papers.arxiv_2408_08494.alg1Dim`: total linear sketch dimension of Algorithm 1.
- `Papers.arxiv_2408_08494.alg1Matrix`: combined linear sketching matrix of Algorithm 1.
- `Papers.arxiv_2408_08494.alg1Decode`: Algorithm 1 decoder performing the turnstile subtraction
  `w_fp - fpSketchMatrix *ᵥ x̂_J`.
- `Papers.arxiv_2408_08494.alg1Prob`: uniform finite probability over `Alg1Seed`.

## Main results

- `Papers.arxiv_2408_08494.thm_fp_residual_upper`: **Theorem 4.4** (`main.tex:733–735`).
- `Papers.arxiv_2408_08494.thm_fp_residual_upper_witness`: unconditional non-degenerate witness
  for Theorem 4.4 at `p = 3`, `n = 4`, `k = 2`, `ε = 1 / 4`, `δ = 1 / 10`.
-/

open scoped BigOperators Matrix

namespace Papers.arxiv_2408_08494

public section

/-- Combined seed for Algorithm 1 (`main.tex:642–667`): a CountSketch seed for top-`k` heavy
hitters paired with an independent seed for the linear `(1 ± η)`-`F_p` estimator. -/
abbrev Alg1Seed (ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp n : ℕ) : Type :=
  CountSketchSeed ℓ_cs b_cs n × (Fin R_fp → FpTrialSeed ℓ₀ b₀ ℓ_fp b_fp n)

/-- Total linear sketch dimension (number of rows) of Algorithm 1. -/
abbrev alg1Dim (ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp : ℕ) : ℕ :=
  ℓ_cs * b_cs + R_fp * fpTrialDim ℓ₀ b₀ ℓ_fp b_fp

/-- Combined linear sketching matrix of Algorithm 1: vertically stacks `countSketchVecMatrix` and
`fpSketchMatrix`. -/
@[expose] noncomputable def alg1Matrix {ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp n : ℕ} (p : ℝ)
    (seed : Alg1Seed ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp n) :
    Matrix (Fin (alg1Dim ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp)) (Fin n) ℝ :=
  vstackMatrix (countSketchVecMatrix seed.1) (fpSketchMatrix p seed.2)

/-- Algorithm 1 decoder (`main.tex:658–665`): decodes `x̂` from the CountSketch block, selects its
top-`k` coordinates `J = topKSet k x̂`, subtracts `x̂_J` from the linear `F_p` sketch via
`w_fp - fpSketchMatrix *ᵥ x̂_J`, and evaluates `fpSketchDecode`. -/
@[expose] noncomputable def alg1Decode {ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp n : ℕ}
    (k : ℕ) (p η : ℝ) (seed : Alg1Seed ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp n)
    (w : Fin (alg1Dim ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp) → ℝ) : ℝ :=
  let xhat := countSketchDecodeVec seed.1 (vsplitL w)
  let xhat_J := restrictFinset xhat (topKSet k xhat)
  let w_res := vsplitR w - fpSketchMatrix p seed.2 *ᵥ xhat_J
  fpSketchDecode p η seed.2 w_res

/-- Uniform probability of an event over `Alg1Seed`. -/
@[expose] noncomputable def alg1Prob {ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp n : ℕ}
    (P : Alg1Seed ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp n → Prop) : ℝ :=
  ((Fintype.card (Alg1Seed ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp n) : ℝ))⁻¹ *
    ((@Finset.filter _ P (Classical.decPred P) Finset.univ).card : ℝ)

theorem alg1Decode_mulVec {ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp n : ℕ}
    (k : ℕ) (p η : ℝ) (seed : Alg1Seed ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp n) (x : Fin n → ℝ) :
    alg1Decode k p η seed (alg1Matrix p seed *ᵥ x) =
      fpSketchDecode p η seed.2
        (fpSketchMatrix p seed.2 *ᵥ
          (x - restrictFinset (countSketchVecEst seed.1 x)
            (topKSet k (countSketchVecEst seed.1 x)))) := by
  unfold alg1Decode alg1Matrix
  simp only [vsplitL_vstack_mulVec, vsplitR_vstack_mulVec, countSketchDecodeVec_mulVec]
  rw [Matrix.mulVec_sub]

/-- Helper choosing positive integer parameters for Algorithm 1 satisfying all bucket, depth,
repetition, and total sketch-dimension bounds. -/
private lemma alg1_params_exist {p : ℝ} (hp : 2 < p) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let c₁ : ℝ := p * (2 : ℝ) ^ (p + 2)
    let C : ℝ := 10 ^ 25 * (c₁ ^ 2 + p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)))
    let η : ℝ := ε / 4
    ∃ (ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp : ℕ),
      1 ≤ ℓ_cs ∧ 1 ≤ b_cs ∧ 1 ≤ R_fp ∧ 1 ≤ ℓ₀ ∧ 1 ≤ b₀ ∧ 1 ≤ ℓ_fp ∧ 1 ≤ b_fp ∧
      8 * k ≤ b_cs ∧
      8 * c₁ ^ 2 * η ^ (-2 : ℝ) * (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) ≤ (b_cs : ℝ) ∧
      16 * Real.log ((n : ℝ) / (δ / 2)) ≤ (ℓ_cs : ℝ) ∧
      160000 * p ^ 2 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) ≤ (b₀ : ℝ) ∧
      16 * Real.log (20 * (n : ℝ)) ≤ (ℓ₀ : ℝ) ∧
      fpFineBucketMin p η n ≤ (b_fp : ℝ) ∧
      16 * Real.log (40 * (n : ℝ)) ≤ (ℓ_fp : ℝ) ∧
      16 * Real.log (1 / (δ / 2)) ≤ (R_fp : ℝ) ∧
      (alg1Dim ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp : ℝ) ≤
        C * ε ^ (-(2 * p / (p - 1))) * (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) *
          (Real.log ((n : ℝ) / δ) + 1) ^ 2 := by
  intro c₁ C η
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have hpm2 : 0 < p - 2 := by linarith
  have hn : 1 ≤ n := hk.trans hkn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hη0 : 0 < η := by dsimp [η]; linarith
  have hη1 : η ≤ 1 / 2 := by dsimp [η]; linarith
  have hkn_rpow : (k : ℝ) ≤ (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) := by
    have h1 : (k : ℝ) ^ (1 - 2 / p) ≤ (n : ℝ) ^ (1 - 2 / p) := by
      refine Real.rpow_le_rpow hk_pos.le (by exact_mod_cast hkn) ?_
      have : 2 / p < 1 := (div_lt_one hp0).mpr hp
      linarith
    calc (k : ℝ) = (k : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = (k : ℝ) ^ (2 / p + (1 - 2 / p)) := by congr 1; ring
      _ = (k : ℝ) ^ (2 / p) * (k : ℝ) ^ (1 - 2 / p) := Real.rpow_add hk_pos _ _
      _ ≤ (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hk_pos.le _)
  have hc₁_ge1 : 1 ≤ c₁ := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (p + 2) := Real.one_le_rpow (by norm_num) (by linarith)
    dsimp [c₁]; nlinarith
  have hη_neg2_ge1 : (1 : ℝ) ≤ η ^ (-2 : ℝ) := by
    have h1 : η ^ (-2 : ℝ) = (η ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hη0.le, Real.rpow_natCast]
    rw [h1, one_le_inv₀ (sq_pos_of_pos hη0)]
    nlinarith [hη0, hη1]
  have hB_cs_ge_8k : 8 * (k : ℝ) ≤
      8 * c₁ ^ 2 * η ^ (-2 : ℝ) * (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) := by
    have hfac : (8 : ℝ) ≤ 8 * c₁ ^ 2 * η ^ (-2 : ℝ) := by nlinarith [hc₁_ge1, hη_neg2_ge1]
    calc 8 * (k : ℝ) ≤ 8 * ((k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p)) := by linarith
      _ ≤ (8 * c₁ ^ 2 * η ^ (-2 : ℝ)) * ((k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p)) :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = _ := by ring
  have hB₀_ge1 : (1 : ℝ) ≤ 160000 * p ^ 2 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) := by
    have hp2 : (4 : ℝ) ≤ p ^ 2 := by nlinarith
    have hdiv : (1 : ℝ) ≤ p / (p - 2) := by rw [one_le_div hpm2]; linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - 2 / p) := by
      refine Real.one_le_rpow (by exact_mod_cast hn) ?_
      have : 2 / p < 1 := (div_lt_one hp0).mpr hp
      linarith
    have h1p : (1 : ℝ) ≤ p ^ 2 * (p / (p - 2)) := by nlinarith [hp2, hdiv]
    nlinarith [h1p, hn1]
  have hB_fp_ge_B₀ : 160000 * p ^ 2 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) ≤
      fpFineBucketMin p η n := by
    rw [fpFineBucketMin_eq]
    have h24 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * p) := Real.one_le_rpow (by norm_num) (by positivity)
    have hη_ge1 : (1 : ℝ) ≤ η ^ (-(2 * p / (p - 1))) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη0 (by linarith) (by
        have : 0 < 2 * p / (p - 1) := by positivity
        linarith)
    have hprod : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * p) * η ^ (-(2 * p / (p - 1))) := by
      nlinarith [h24, hη_ge1]
    have hfac : 160000 * p ^ 2 * (p / (p - 2)) ≤
        (10 : ℝ) ^ 16 * p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) * η ^ (-(2 * p / (p - 1))) := by
      have hnn : 0 ≤ p ^ 2 * (p / (p - 2)) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hprod hnn
      nlinarith [h1, hnn]
    exact mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg hn_pos.le _)
  have hex_ceil : ∀ x : ℝ, 1 ≤ x → ∃ m : ℕ, 1 ≤ m ∧ x ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * x := by
    intro x hx
    refine ⟨⌈x⌉₊, by exact_mod_cast hx.trans (Nat.le_ceil x), Nat.le_ceil x, ?_⟩
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
    linarith
  have hex_log : ∀ x : ℝ, 0 ≤ x → ∃ m : ℕ, 1 ≤ m ∧ x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + 1 := by
    intro x hx
    refine ⟨max 1 ⌈x⌉₊, le_max_left 1 _,
      (Nat.le_ceil x).trans (by exact_mod_cast le_max_right 1 ⌈x⌉₊), ?_⟩
    have hmax : ((max 1 ⌈x⌉₊ : ℕ) : ℝ) = max (1 : ℝ) (⌈x⌉₊ : ℝ) := by push_cast; rfl
    rw [hmax]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hx).le
  have hBcs1 : 1 ≤ 8 * c₁ ^ 2 * η ^ (-2 : ℝ) * (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) := by
    have h1k : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  obtain ⟨b_cs, hb_cs1, hb_cs_ge, hb_cs_2⟩ := hex_ceil _ hBcs1
  obtain ⟨b₀, hb₀1, hb₀_ge, hb₀_2⟩ := hex_ceil _ hB₀_ge1
  obtain ⟨b_fp, hb_fp1, hb_fp_ge, hb_fp_2⟩ := hex_ceil _ (hB₀_ge1.trans hB_fp_ge_B₀)
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hLcs_nn : 0 ≤ 16 * Real.log ((n : ℝ) / (δ / 2)) := by
    have h1 : 0 ≤ Real.log ((n : ℝ) / (δ / 2)) :=
      Real.log_nonneg (by rw [one_le_div (by positivity)]; linarith)
    positivity
  have hL0_nn : 0 ≤ 16 * Real.log (20 * (n : ℝ)) := by
    have h1 : 0 ≤ Real.log (20 * (n : ℝ)) := Real.log_nonneg (by linarith)
    positivity
  have hLfp_nn : 0 ≤ 16 * Real.log (40 * (n : ℝ)) := by
    have h1 : 0 ≤ Real.log (40 * (n : ℝ)) := Real.log_nonneg (by linarith)
    positivity
  have hR_nn : 0 ≤ 16 * Real.log (1 / (δ / 2)) := by
    have h1 : 0 ≤ Real.log (1 / (δ / 2)) :=
      Real.log_nonneg (by rw [one_le_div (by positivity)]; linarith)
    positivity
  obtain ⟨ℓ_cs, hℓ_cs1, hℓ_cs_ge, hℓ_cs_add⟩ := hex_log _ hLcs_nn
  obtain ⟨ℓ₀, hℓ₀1, hℓ₀_ge, hℓ₀_add⟩ := hex_log _ hL0_nn
  obtain ⟨ℓ_fp, hℓ_fp1, hℓ_fp_ge, hℓ_fp_add⟩ := hex_log _ hLfp_nn
  obtain ⟨R_fp, hR_fp1, hR_fp_ge, hR_fp_add⟩ := hex_log _ hR_nn
  have hkb_cs : 8 * k ≤ b_cs := by
    have : ((8 * k : ℕ) : ℝ) ≤ (b_cs : ℝ) := by push_cast; exact hB_cs_ge_8k.trans hb_cs_ge
    exact_mod_cast this
  set LogN : ℝ := Real.log ((n : ℝ) / δ) + 1
  have hlognδ_nn : 0 ≤ Real.log ((n : ℝ) / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hLogN_ge1 : 1 ≤ LogN := by linarith
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog40_le4 : Real.log 40 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
    norm_num at h1; linarith
  have hℓ_cs_le : (ℓ_cs : ℝ) ≤ 33 * LogN := by
    have h1 : Real.log ((n : ℝ) / (δ / 2)) = Real.log 2 + Real.log ((n : ℝ) / δ) := by
      rw [show (n : ℝ) / (δ / 2) = 2 * ((n : ℝ) / δ) by ring,
        Real.log_mul (by norm_num) (by positivity)]
    have hLogEq : LogN = Real.log ((n : ℝ) / δ) + 1 := rfl
    linarith only [hℓ_cs_add, h1, hlog2_le1, hLogN_ge1, hLogEq]
  have hR_fp_le : (R_fp : ℝ) ≤ 33 * LogN := by
    have h1 : Real.log (1 / (δ / 2)) ≤ Real.log ((n : ℝ) / (δ / 2)) :=
      Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right h1n (by positivity))
    have h2 : Real.log ((n : ℝ) / (δ / 2)) = Real.log 2 + Real.log ((n : ℝ) / δ) := by
      rw [show (n : ℝ) / (δ / 2) = 2 * ((n : ℝ) / δ) by ring,
        Real.log_mul (by norm_num) (by positivity)]
    have hLogEq : LogN = Real.log ((n : ℝ) / δ) + 1 := rfl
    linarith only [hR_fp_add, h1, h2, hlog2_le1, hLogN_ge1, hLogEq]
  have hln_le : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) / δ) :=
    Real.log_le_log hn_pos (by rw [le_div_iff₀ hδ0]; nlinarith only [hn_pos, hδ1])
  have hℓ_fp_le : (ℓ_fp : ℝ) ≤ 80 * LogN := by
    have h1 : Real.log (40 * (n : ℝ)) = Real.log 40 + Real.log (n : ℝ) :=
      Real.log_mul (by norm_num) hn_pos.ne'
    have hLogEq : LogN = Real.log ((n : ℝ) / δ) + 1 := rfl
    linarith only [hℓ_fp_add, h1, hlog40_le4, hln_le, hLogN_ge1, hLogEq]
  have hℓ₀_le : (ℓ₀ : ℝ) ≤ 80 * LogN := by
    have hle : Real.log (20 * (n : ℝ)) ≤ Real.log (40 * (n : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith only [hn_pos])
    have h1 : Real.log (40 * (n : ℝ)) = Real.log 40 + Real.log (n : ℝ) :=
      Real.log_mul (by norm_num) hn_pos.ne'
    have hLogEq : LogN = Real.log ((n : ℝ) / δ) + 1 := rfl
    linarith only [hℓ₀_add, hle, h1, hlog40_le4, hln_le, hLogN_ge1, hLogEq]
  have hη_exp : η ^ (-(2 * p / (p - 1))) ≤ 256 * ε ^ (-(2 * p / (p - 1))) := by
    dsimp [η]
    rw [Real.div_rpow hε0.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
      neg_neg, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hε0.le _)
    have hexp_le4 : 2 * p / (p - 1) ≤ 4 := by rw [div_le_iff₀ hpm1]; linarith only [hp]
    calc (4 : ℝ) ^ (2 * p / (p - 1)) ≤ (4 : ℝ) ^ (4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le4
      _ = 256 := by norm_num
  have hb_cs_le : (b_cs : ℝ) ≤
      256 * c₁ ^ 2 * ε ^ (-(2 * p / (p - 1))) * (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) := by
    have hη2 : η ^ (-2 : ℝ) ≤ 16 * ε ^ (-(2 * p / (p - 1))) := by
      have h1 : η ^ (-2 : ℝ) = 16 * ε ^ (-2 : ℝ) := by
        dsimp [η]
        have h4 : (4 : ℝ) ^ (-2 : ℝ) = (16 : ℝ)⁻¹ := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
            Real.rpow_natCast]
          norm_num
        rw [Real.div_rpow hε0.le (by norm_num), h4]
        ring
      have h2 := (rpow_neg_le_optimal_exponent hp hε0 (by linarith only [hε1])).1
      linarith only [h1, h2]
    refine hb_cs_2.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hη2 (show 0 ≤ 2 * (8 * c₁ ^ 2) by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1
      (show 0 ≤ (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) by positivity)
    linarith only [h2]
  have hbfp_rhs : 2 * fpFineBucketMin p η n ≤
      512 * (10 : ℝ) ^ 16 * p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) *
        ε ^ (-(2 * p / (p - 1))) * (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) := by
    have hk_rpow_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ (2 / p) :=
      Real.one_le_rpow (by exact_mod_cast hk) (by positivity)
    rw [fpFineBucketMin_eq]
    have h1 := mul_le_mul_of_nonneg_left hη_exp
      (show 0 ≤ 2 * ((10 : ℝ) ^ 16 * p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2))) by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le (1 - 2 / p))
    have h3 := mul_le_mul_of_nonneg_left hk_rpow_ge1
      (show 0 ≤ 512 * (10 : ℝ) ^ 16 * p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) *
        ε ^ (-(2 * p / (p - 1))) * (n : ℝ) ^ (1 - 2 / p) by positivity)
    linarith only [h2, h3]
  have hb_fp_le : (b_fp : ℝ) ≤
      512 * (10 : ℝ) ^ 16 * p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) *
        ε ^ (-(2 * p / (p - 1))) * (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) :=
    hb_fp_2.trans hbfp_rhs
  have hb₀_le : (b₀ : ℝ) ≤
      512 * (10 : ℝ) ^ 16 * p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) *
        ε ^ (-(2 * p / (p - 1))) * (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) :=
    (hb₀_2.trans (mul_le_mul_of_nonneg_left hB_fp_ge_B₀ (by norm_num))).trans hbfp_rhs
  have hdim_le : (alg1Dim ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp : ℝ) ≤
      C * ε ^ (-(2 * p / (p - 1))) * (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) * LogN ^ 2 := by
    unfold alg1Dim
    rw [show fpTrialDim ℓ₀ b₀ ℓ_fp b_fp =
      48 * (ℓ₀ * b₀) + (ℓ_fp * b_fp + (b_fp + (ℓ_fp * b_fp + b_fp))) from rfl]
    push_cast
    set M := 512 * (10 : ℝ) ^ 16 * p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) *
        ε ^ (-(2 * p / (p - 1))) * (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p)
    have hM_nn : 0 ≤ M := by positivity
    have hLogN_le_sq : LogN ≤ LogN ^ 2 := by nlinarith only [hLogN_ge1]
    have hpart1 : (ℓ_cs : ℝ) * (b_cs : ℝ) ≤
        33 * 256 * c₁ ^ 2 * ε ^ (-(2 * p / (p - 1))) * (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) *
          LogN ^ 2 := by
      have h1 := mul_le_mul hℓ_cs_le hb_cs_le (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hLogN_le_sq
        (show 0 ≤ 33 * 256 * c₁ ^ 2 * ε ^ (-(2 * p / (p - 1))) * (k : ℝ) ^ (2 / p) *
          (n : ℝ) ^ (1 - 2 / p) by positivity)
      linarith only [h1, h2]
    have hprod0 : (ℓ₀ : ℝ) * (b₀ : ℝ) ≤ (80 * LogN) * M :=
      mul_le_mul hℓ₀_le hb₀_le (by positivity) (by positivity)
    have hprodfp : (ℓ_fp : ℝ) * (b_fp : ℝ) ≤ (80 * LogN) * M :=
      mul_le_mul hℓ_fp_le hb_fp_le (by positivity) (by positivity)
    have hbfp_le_prod : (b_fp : ℝ) ≤ (80 * LogN) * M :=
      hb_fp_le.trans (by nlinarith only [hLogN_ge1, hM_nn])
    have htrial_le : 48 * ((ℓ₀ : ℝ) * (b₀ : ℝ)) +
        ((ℓ_fp : ℝ) * (b_fp : ℝ) + ((b_fp : ℝ) + ((ℓ_fp : ℝ) * (b_fp : ℝ) + (b_fp : ℝ)))) ≤
        52 * ((80 * LogN) * M) := by linarith only [hprod0, hprodfp, hbfp_le_prod]
    have hpart2 : (R_fp : ℝ) * (48 * ((ℓ₀ : ℝ) * (b₀ : ℝ)) +
        ((ℓ_fp : ℝ) * (b_fp : ℝ) + ((b_fp : ℝ) + ((ℓ_fp : ℝ) * (b_fp : ℝ) + (b_fp : ℝ))))) ≤
        (33 * LogN) * (52 * ((80 * LogN) * M)) :=
      mul_le_mul hR_fp_le htrial_le (by positivity) (by positivity)
    have hsum := add_le_add hpart1 hpart2
    refine hsum.trans ?_
    dsimp [C, M]
    have hnn1 : 0 ≤ c₁ ^ 2 * ε ^ (-(2 * p / (p - 1))) * (k : ℝ) ^ (2 / p) *
        (n : ℝ) ^ (1 - 2 / p) * LogN ^ 2 := by positivity
    have hnn2 : 0 ≤ p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) *
        ε ^ (-(2 * p / (p - 1))) * (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) * LogN ^ 2 := by
      positivity
    linarith only [hnn1, hnn2]
  exact ⟨ℓ_cs, b_cs, R_fp, ℓ₀, b₀, ℓ_fp, b_fp, hℓ_cs1, hb_cs1, hR_fp1, hℓ₀1, hb₀1, hℓ_fp1, hb_fp1,
    hkb_cs, hb_cs_ge, hℓ_cs_ge, hb₀_ge, hℓ₀_ge, hb_fp_ge, hℓ_fp_ge, hR_fp_ge, hdim_le⟩

/-- **Theorem 4.4** (`main.tex:733–735`): for every `p > 2`, there exists `C_p > 0` such that
for all `1 ≤ k ≤ n`, `0 < ε ≤ 1 / 2`, and `0 < δ ≤ 1 / 2`, Algorithm 1 uses linear sketch dimension
at most `C_p * ε ^ (-(2 * p / (p - 1))) * k ^ (2 / p) * n ^ (1 - 2 / p) * (log (n / δ) + 1) ^ 2`
and outputs a `(1 ± ε)`-approximation to `‖x_{-k}‖_p^p` with probability at least `1 - δ`. -/
theorem thm_fp_residual_upper {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n k : ℕ}, 1 ≤ k → k ≤ n →
        ∀ {ε δ : ℝ}, 0 < ε → ε ≤ 1 / 2 → 0 < δ → δ ≤ 1 / 2 →
          ∃ (ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp : ℕ),
            1 ≤ ℓ_cs ∧ 1 ≤ b_cs ∧ 1 ≤ R_fp ∧ 1 ≤ ℓ₀ ∧ 1 ≤ b₀ ∧ 1 ≤ ℓ_fp ∧ 1 ≤ b_fp ∧
            (alg1Dim ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp : ℝ) ≤
              C * ε ^ (-(2 * p / (p - 1))) * (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) *
                (Real.log ((n : ℝ) / δ) + 1) ^ 2 ∧
            ∀ x : Fin n → ℝ,
              1 - δ ≤ alg1Prob (ℓ_cs := ℓ_cs) (b_cs := b_cs) (R_fp := R_fp)
                (ℓ₀ := ℓ₀) (b₀ := b₀) (ℓ_fp := ℓ_fp) (b_fp := b_fp) (n := n)
                (fun ω ↦
                  (1 - ε) * lpNormPow p (tailVec k x) ≤
                    alg1Decode k p (ε / 4) ω (alg1Matrix p ω *ᵥ x) ∧
                  alg1Decode k p (ε / 4) ω (alg1Matrix p ω *ᵥ x) ≤
                    (1 + ε) * lpNormPow p (tailVec k x)) := by
  have hp0 : 0 < p := by linarith
  have hpm2 : 0 < p - 2 := by linarith
  let c₁ : ℝ := p * (2 : ℝ) ^ (p + 2)
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₁_ge1 : 1 ≤ c₁ := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (p + 2) := Real.one_le_rpow (by norm_num) (by linarith)
    dsimp [c₁]; nlinarith
  let C : ℝ := 10 ^ 25 * (c₁ ^ 2 + p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)))
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro n k hk hkn ε δ hε0 hε1 hδ0 hδ1
  have hn : 1 ≤ n := hk.trans hkn
  let η : ℝ := ε / 4
  have hη0 : 0 < η := by dsimp [η]; linarith
  have hη1 : η ≤ 1 / 2 := by dsimp [η]; linarith
  obtain ⟨ℓ_cs, b_cs, R_fp, ℓ₀, b₀, ℓ_fp, b_fp,
      hℓ_cs1, hb_cs1, hR_fp1, hℓ₀1, hb₀1, hℓ_fp1, hb_fp1,
      hkb_cs, hb_cs_ge, hℓ_cs_ge, hb₀_ge, hℓ₀_ge, hb_fp_ge, hℓ_fp_ge, hR_fp_ge, hdim_le⟩ :=
    alg1_params_exist hp hk hkn hε0 hε1 hδ0 hδ1
  refine ⟨ℓ_cs, b_cs, R_fp, ℓ₀, b₀, ℓ_fp, b_fp,
    hℓ_cs1, hb_cs1, hR_fp1, hℓ₀1, hb₀1, hℓ_fp1, hb_fp1, hdim_le, ?_⟩
  intro x
  classical
  -- Bound the failure probability by `δ / 2 + δ / 2 = δ` via `card_prod_filter_le`.
  let BadCS := Finset.univ.filter fun ω_cs : CountSketchSeed ℓ_cs b_cs n ↦
    ¬ (∀ i : Fin n, |countSketchVecEst ω_cs x i - x i| ≤
        η * lpNorm p (tailVec k x) / (c₁ * (k : ℝ) ^ (1 / p)))
  have hBadCS : ((Fintype.card (CountSketchSeed ℓ_cs b_cs n) : ℝ))⁻¹ * (BadCS.card : ℝ) ≤
    δ / 2 := by
    have hcor := cor_countSketch_lp_error hk hb_cs1 hkb_cs hp hη0 hc₁_pos
      (δ := δ / 2) (by positivity) hb_cs_ge hℓ_cs_ge x
    have hcompl : (Finset.univ.filter fun ω_cs : CountSketchSeed ℓ_cs b_cs n ↦
        ∀ i : Fin n, |countSketchVecEst ω_cs x i - x i| ≤
          η * lpNorm p (tailVec k x) / (c₁ * (k : ℝ) ^ (1 / p))).card + BadCS.card =
        Fintype.card (CountSketchSeed ℓ_cs b_cs n) := by
      have : BadCS = (Finset.univ.filter fun ω_cs : CountSketchSeed ℓ_cs b_cs n ↦
          ∀ i : Fin n, |countSketchVecEst ω_cs x i - x i| ≤
            η * lpNorm p (tailVec k x) / (c₁ * (k : ℝ) ^ (1 / p)))ᶜ := by ext ω; simp [BadCS]
      rw [this, Finset.card_add_card_compl]
    have hcard_pos : (0 : ℝ) < Fintype.card (CountSketchSeed ℓ_cs b_cs n) := by
      have : Nonempty (Fin b_cs) := ⟨⟨0, hb_cs1⟩⟩
      exact_mod_cast Fintype.card_pos (α := CountSketchSeed ℓ_cs b_cs n)
    have hsum1 : ((Fintype.card (CountSketchSeed ℓ_cs b_cs n) : ℝ))⁻¹ *
          ((Finset.univ.filter fun ω_cs : CountSketchSeed ℓ_cs b_cs n ↦
            ∀ i : Fin n, |countSketchVecEst ω_cs x i - x i| ≤
              η * lpNorm p (tailVec k x) / (c₁ * (k : ℝ) ^ (1 / p))).card : ℝ) +
        ((Fintype.card (CountSketchSeed ℓ_cs b_cs n) : ℝ))⁻¹ * (BadCS.card : ℝ) = 1 := by
      rw [← mul_add, ← Nat.cast_add, hcompl]; exact inv_mul_cancel₀ hcard_pos.ne'
    rw [countSketchProb_eq] at hcor
    change 1 - δ / 2 ≤ ((Fintype.card (CountSketchSeed ℓ_cs b_cs n) : ℝ))⁻¹ * _ at hcor
    linarith only [hsum1, hcor]
  have hFail : ((Fintype.card (Alg1Seed ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp n) : ℝ))⁻¹ *
      ((Finset.univ.filter fun ω : Alg1Seed ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp n ↦
        ¬ ((1 - ε) * lpNormPow p (tailVec k x) ≤ alg1Decode k p η ω (alg1Matrix p ω *ᵥ x) ∧
           alg1Decode k p η ω (alg1Matrix p ω *ᵥ x) ≤ (1 + ε) * lpNormPow p (tailVec k x))).card :
        ℝ) ≤ δ := by
    have hFail_pair :
        ((Fintype.card (CountSketchSeed ℓ_cs b_cs n ×
            (Fin R_fp → FpTrialSeed ℓ₀ b₀ ℓ_fp b_fp n)) : ℝ))⁻¹ *
        ((Finset.univ.filter fun q : CountSketchSeed ℓ_cs b_cs n ×
              (Fin R_fp → FpTrialSeed ℓ₀ b₀ ℓ_fp b_fp n) ↦
          ¬ ((1 - ε) * lpNormPow p (tailVec k x) ≤
                alg1Decode k p η (q.1, q.2) (alg1Matrix p (q.1, q.2) *ᵥ x) ∧
             alg1Decode k p η (q.1, q.2) (alg1Matrix p (q.1, q.2) *ᵥ x) ≤
                (1 + ε) * lpNormPow p (tailVec k x))).card : ℝ) ≤ δ := by
      have hCond : ∀ ω_cs, ω_cs ∉ BadCS →
          ((Fintype.card (Fin R_fp → FpTrialSeed ℓ₀ b₀ ℓ_fp b_fp n) : ℝ))⁻¹ *
            ((Finset.univ.filter fun ω_fp : Fin R_fp → FpTrialSeed ℓ₀ b₀ ℓ_fp b_fp n ↦
              ¬ ((1 - ε) * lpNormPow p (tailVec k x) ≤
                    alg1Decode k p η (ω_cs, ω_fp) (alg1Matrix p (ω_cs, ω_fp) *ᵥ x) ∧
                 alg1Decode k p η (ω_cs, ω_fp) (alg1Matrix p (ω_cs, ω_fp) *ᵥ x) ≤
                    (1 + ε) * lpNormPow p (tailVec k x))).card : ℝ) ≤ δ / 2 := by
        intro ω_cs hω_cs
        have herr : ∀ i : Fin n, |countSketchVecEst ω_cs x i - x i| ≤
            η * lpNorm p (tailVec k x) / (c₁ * (k : ℝ) ^ (1 / p)) := by
          by_contra hnot; exact hω_cs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
        let xhat := countSketchVecEst ω_cs x
        let y_res := x - restrictFinset xhat (topKSet k xhat)
        have hres := lem_residual_hat_x_J_approx hk hp hη0.le hc₁_pos (by linarith [hc₁_ge1, hη1])
          (topKSet_spec k xhat) herr
        have hcancel : p * (2 : ℝ) ^ (p + 2) * (η / c₁) = η := by
          dsimp [c₁]; field_simp [hc₁_pos.ne']
        have hres_lo : lpNormPow p (tailVec k x) ≤ lpNormPow p y_res := hres.1
        have hres_hi : lpNormPow p y_res ≤ (1 + η) * lpNormPow p (tailVec k x) := by
          have h2 := hres.2; rw [hcancel] at h2; linarith
        have hfp := fpSketch_guarantee hn hb₀1 hb_fp1 hp hη0 hη1 (δ := δ / 2) (by positivity)
          hb₀_ge hℓ₀_ge hb_fp_ge hℓ_fp_ge hR_fp_ge y_res
        rw [Finset.filter_congr_decidable _ _ (Classical.decPred _)] at hfp
        refine le_trans ?_ hfp
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Nat.cast_le.mpr (Finset.card_le_card fun ω_fp hω_fp ↦ ?_)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro hgood
        refine (Finset.mem_filter.mp hω_fp).2 ?_
        rw [alg1Decode_mulVec]
        have hR_nn : 0 ≤ lpNormPow p (tailVec k x) := lpNormPow_nonneg p _
        constructor
        · calc (1 - ε) * lpNormPow p (tailVec k x)
              ≤ (1 - η) * lpNormPow p (tailVec k x) := by dsimp [η]; nlinarith [hR_nn, hε0]
            _ ≤ (1 - η) * lpNormPow p y_res := mul_le_mul_of_nonneg_left hres_lo (by linarith)
            _ ≤ fpSketchDecode p η ω_fp (fpSketchMatrix p ω_fp *ᵥ y_res) := hgood.1
        · calc fpSketchDecode p η ω_fp (fpSketchMatrix p ω_fp *ᵥ y_res)
              ≤ (1 + η) * lpNormPow p y_res := hgood.2
            _ ≤ (1 + η) * ((1 + η) * lpNormPow p (tailVec k x)) :=
                mul_le_mul_of_nonneg_left hres_hi (by linarith)
            _ ≤ (1 + ε) * lpNormPow p (tailVec k x) := by
                have h1 : (1 + η) * (1 + η) ≤ 1 + ε := by dsimp [η]; nlinarith [hε0, hε1]
                have h2 := mul_le_mul_of_nonneg_right h1 hR_nn
                linarith [h2]
      have hBound : ((Fintype.card (CountSketchSeed ℓ_cs b_cs n ×
            (Fin R_fp → FpTrialSeed ℓ₀ b₀ ℓ_fp b_fp n)) : ℝ))⁻¹ *
          ((Finset.univ.filter fun q : CountSketchSeed ℓ_cs b_cs n ×
                (Fin R_fp → FpTrialSeed ℓ₀ b₀ ℓ_fp b_fp n) ↦
            ¬ ((1 - ε) * lpNormPow p (tailVec k x) ≤
                  alg1Decode k p η (q.1, q.2) (alg1Matrix p (q.1, q.2) *ᵥ x) ∧
               alg1Decode k p η (q.1, q.2) (alg1Matrix p (q.1, q.2) *ᵥ x) ≤
                  (1 + ε) * lpNormPow p (tailVec k x))).card : ℝ) ≤ δ / 2 + δ / 2 := by
        exact card_prod_filter_le (pB := δ / 2)
          (P := fun (ω_cs : CountSketchSeed ℓ_cs b_cs n)
              (ω_fp : Fin R_fp → FpTrialSeed ℓ₀ b₀ ℓ_fp b_fp n) ↦
            ¬ ((1 - ε) * lpNormPow p (tailVec k x) ≤
                  alg1Decode k p η (ω_cs, ω_fp) (alg1Matrix p (ω_cs, ω_fp) *ᵥ x) ∧
               alg1Decode k p η (ω_cs, ω_fp) (alg1Matrix p (ω_cs, ω_fp) *ᵥ x) ≤
                  (1 + ε) * lpNormPow p (tailVec k x)))
          BadCS hBadCS hCond (by positivity)
      exact hBound.trans (show δ / 2 + δ / 2 ≤ δ by linarith only)
    convert hFail_pair using 3
  -- Convert failure bound `≤ δ` to success probability `≥ 1 - δ`.
  have hcard_pos : (0 : ℝ) < Fintype.card (Alg1Seed ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp n) := by
    have : Nonempty (FpTrialSeed ℓ₀ b₀ ℓ_fp b_fp n) :=
      ⟨⟨fun _ ↦ (fun _ ↦ ⟨0, by omega⟩, fun _ _ ↦ (⟨0, hb₀1⟩, false)),
        fun _ _ ↦ (⟨0, hb_fp1⟩, false), fun _ ↦ (⟨0, hb_fp1⟩, false),
        fun _ ↦ ⟨0, by omega⟩, fun _ _ ↦ (⟨0, hb_fp1⟩, false),
        fun _ ↦ (⟨0, hb_fp1⟩, false)⟩⟩
    have : Nonempty (Alg1Seed ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp n) :=
      ⟨(fun _ _ ↦ (⟨0, hb_cs1⟩, false), fun _ ↦ Classical.arbitrary _)⟩
    exact_mod_cast Fintype.card_pos (α := Alg1Seed ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp n)
  have hsum1 : alg1Prob (ℓ_cs := ℓ_cs) (b_cs := b_cs) (R_fp := R_fp)
      (ℓ₀ := ℓ₀) (b₀ := b₀) (ℓ_fp := ℓ_fp) (b_fp := b_fp) (n := n)
      (fun ω ↦
        (1 - ε) * lpNormPow p (tailVec k x) ≤ alg1Decode k p η ω (alg1Matrix p ω *ᵥ x) ∧
        alg1Decode k p η ω (alg1Matrix p ω *ᵥ x) ≤ (1 + ε) * lpNormPow p (tailVec k x)) +
      ((Fintype.card (Alg1Seed ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp n) : ℝ))⁻¹ *
        ((Finset.univ.filter fun ω : Alg1Seed ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp n ↦
          ¬ ((1 - ε) * lpNormPow p (tailVec k x) ≤ alg1Decode k p η ω (alg1Matrix p ω *ᵥ x) ∧
             alg1Decode k p η ω (alg1Matrix p ω *ᵥ x) ≤ (1 + ε) * lpNormPow p (tailVec k x))).card :
          ℝ) = 1 := by
    unfold alg1Prob
    rw [← mul_add, ← Nat.cast_add]
    have hcompl : ∀ (S T : Finset (Alg1Seed ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp n)),
        T = Sᶜ → S.card + T.card = Fintype.card (Alg1Seed ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp n) := by
      rintro S _ rfl; exact Finset.card_add_card_compl S
    rw [hcompl _ _ (by ext ω; simp)]
    exact inv_mul_cancel₀ hcard_pos.ne'
  linarith only [hsum1, hFail]

/-- Unconditional non-degenerate joint-hypothesis witness for `thm_fp_residual_upper`
(Theorem 4.4) at `p = 3`, `n = 4`, `k = 2`, `ε = 1 / 4`, `δ = 1 / 10`, and `x = ![3, 2, 1, 0]`. -/
theorem thm_fp_residual_upper_witness :
    ∃ (ℓ_cs b_cs R_fp ℓ₀ b₀ ℓ_fp b_fp : ℕ),
      1 ≤ ℓ_cs ∧ 1 ≤ b_cs ∧ 1 ≤ R_fp ∧ 1 ≤ ℓ₀ ∧ 1 ≤ b₀ ∧ 1 ≤ ℓ_fp ∧ 1 ≤ b_fp ∧
      9 / 10 ≤ alg1Prob (ℓ_cs := ℓ_cs) (b_cs := b_cs) (R_fp := R_fp)
        (ℓ₀ := ℓ₀) (b₀ := b₀) (ℓ_fp := ℓ_fp) (b_fp := b_fp) (n := 4)
        (fun ω ↦
          (3 / 4) * lpNormPow 3 (tailVec 2 ![3, 2, 1, 0]) ≤
            alg1Decode 2 3 (1 / 16) ω (alg1Matrix 3 ω *ᵥ ![3, 2, 1, 0]) ∧
          alg1Decode 2 3 (1 / 16) ω (alg1Matrix 3 ω *ᵥ ![3, 2, 1, 0]) ≤
            (5 / 4) * lpNormPow 3 (tailVec 2 ![3, 2, 1, 0])) := by
  obtain ⟨C, _, hthm⟩ := thm_fp_residual_upper (p := 3) (by norm_num)
  obtain ⟨ℓ_cs, b_cs, R_fp, ℓ₀, b₀, ℓ_fp, b_fp, h1, h2, h3, h4, h5, h6, h7, _, hprob⟩ :=
    hthm (n := 4) (k := 2) (by norm_num) (by norm_num)
      (ε := 1 / 4) (δ := 1 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ℓ_cs, b_cs, R_fp, ℓ₀, b₀, ℓ_fp, b_fp, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  have hp := hprob ![3, 2, 1, 0]
  norm_num at hp
  exact hp

end

end Papers.arxiv_2408_08494
