module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "ADMM for Nonconvex
   Optimization under Minimal Continuity Assumption", arXiv:2405.03233,
   https://arxiv.org/abs/2405.03233. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.MoreauSmoothing
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2405_03233.SequenceEstimates

/-!
# Increasing Penalization and Decreasing Moreau Smoothing Strategies

Formalizes Sections 3.1 and 3.2 of `arXiv:2405.03233`: the sublinear penalty update sequence
`β^t = β^0 (1 + ξ t^p)`, its summable ratio-variation and square-root ratio-variation bounds, the
coupled decreasing smoothing parameter schedule `μ^t = 1 / (λ_up δ β^t)`, and the paper's Moreau
envelope calculus lemmas instantiated on canonical `TauCeti.moreauYosida` and
`VariationalAnalysis.proximalOp` carriers.

## Main declarations

- `Papers.arxiv_2405_03233.penaltySeq`,
  `Papers.arxiv_2405_03233.penaltySeq_le_mul_succ`,
  `Papers.arxiv_2405_03233.lip_le_delta_mul_penaltySeq`,
  `Papers.arxiv_2405_03233.sum_penaltySeq_ratio_sub_one_sq_le`,
  `Papers.arxiv_2405_03233.tsum_penaltySeq_ratio_sub_one_sq_le`,
  `Papers.arxiv_2405_03233.sum_one_sub_sqrt_penaltySeq_ratio_sq_le`,
  `Papers.arxiv_2405_03233.tsum_one_sub_sqrt_penaltySeq_ratio_sq_le`: Section 3.1 sublinear
  penalty properties and ratio-variation series bounds.
- `Papers.arxiv_2405_03233.smoothingSeq`: decreasing smoothing schedule
  `μ^t = 1 / (lamUp * δ * penaltySeq β₀ ξ p t)` and its monotonicity and inverse-ratio identity.
- `Papers.arxiv_2405_03233.moreauEnv`,
  `Papers.arxiv_2405_03233.moreauEnv_properties`,
  `Papers.arxiv_2405_03233.moreauEnv_param_diff_quot_bounds`,
  `Papers.arxiv_2405_03233.norm_gradient_moreauEnv_sub_le`,
  `Papers.arxiv_2405_03233.moreauEnv_quad_reg_solution`: Section 3.2 Moreau smoothing properties
  and proximal composition identities.

## Source correspondence

Formalizes Section 3.1, Section 3.2, and Appendix C of `arXiv:2405.03233`
(`arxiv.tex`):
- `\label{eq:beta:t:beta:t}` & `\label{lemma:updating:Sublinear}` (lines 507–544, 1871–1890):
  `penaltySeq`, `penaltySeq_le_mul_succ`, `lip_le_delta_mul_penaltySeq`, plus ratio-sum estimates
  `\label{eq:mmmu:mu:sum}` (lines 2501–2508) and `\label{eq:beta:beta:sqrt}` (lines 2890–2896).
- Definition of Moreau envelope (lines 572–578): `moreauEnv`.
- `\label{lemma:lip:mu:2}` (lines 583–588): `moreauEnv_properties`.
- `\label{lemma:lip:mu0}` (lines 591–594, 1897–1940): `moreauEnv_param_diff_quot_bounds`.
- `\label{lemma:lip:mu}` (lines 596–598, 1945–1985): `norm_gradient_moreauEnv_sub_le`.
- `\label{lemma:smoothing:problem}` (lines 601–604, 1989–2027): `moreauEnv_quad_reg_solution`.
-/

public section

open Filter Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2405_03233

/-! ### Sublinear Penalty Update Sequence -/

section PenaltySequence

/-- Sublinear penalty parameter sequence `β t = β₀ * (1 + ξ * (t : ℝ) ^ p)`. -/
noncomputable def penaltySeq (β₀ ξ p : ℝ) (t : ℕ) : ℝ := β₀ * (1 + ξ * (t : ℝ) ^ p)

theorem penaltySeq_def (β₀ ξ p : ℝ) (t : ℕ) :
    penaltySeq β₀ ξ p t = β₀ * (1 + ξ * (t : ℝ) ^ p) := Eq.symm rfl

@[simp, grind =]
theorem penaltySeq_zero {β₀ ξ p : ℝ} (hp : p ≠ 0) : penaltySeq β₀ ξ p 0 = β₀ := by
  rw [penaltySeq_def]
  simp [Real.zero_rpow hp]

/-- Positivity of `penaltySeq β₀ ξ p t` when `0 < β₀` and `0 ≤ ξ`. -/
theorem penaltySeq_pos {β₀ ξ p : ℝ} (hβ₀ : 0 < β₀) (hξ : 0 ≤ ξ) (t : ℕ) :
    0 < penaltySeq β₀ ξ p t := by
  rw [penaltySeq_def]
  have hpow : 0 ≤ (t : ℝ) ^ p := Real.rpow_nonneg (Nat.cast_nonneg t) p
  have hfactor : 0 < 1 + ξ * (t : ℝ) ^ p := by nlinarith
  exact mul_pos hβ₀ hfactor

/-- Monotonicity of `penaltySeq β₀ ξ p` in the iteration index when `0 ≤ β₀`, `0 ≤ ξ`, and
`0 ≤ p`. -/
theorem penaltySeq_mono {β₀ ξ p : ℝ} (hβ₀ : 0 ≤ β₀) (hξ : 0 ≤ ξ) (hp : 0 ≤ p) :
    Monotone (penaltySeq β₀ ξ p) := by
  intro m n hmn
  rw [penaltySeq_def, penaltySeq_def]
  have hpow : (m : ℝ) ^ p ≤ (n : ℝ) ^ p :=
    Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn) hp
  have h1 : 1 + ξ * (m : ℝ) ^ p ≤ 1 + ξ * (n : ℝ) ^ p := by
    have := mul_le_mul_of_nonneg_left hpow hξ
    linarith
  exact mul_le_mul_of_nonneg_left h1 hβ₀

/-- Strict monotonicity of `penaltySeq β₀ ξ p` when `0 < β₀`, `0 < ξ`, and `0 < p`. -/
theorem penaltySeq_strictMono {β₀ ξ p : ℝ} (hβ₀ : 0 < β₀) (hξ : 0 < ξ) (hp : 0 < p) :
    StrictMono (penaltySeq β₀ ξ p) := by
  intro m n hmn
  rw [penaltySeq_def, penaltySeq_def]
  have hpow : (m : ℝ) ^ p < (n : ℝ) ^ p :=
    Real.rpow_lt_rpow (Nat.cast_nonneg m) (Nat.cast_lt.mpr hmn) hp
  have h1 : 1 + ξ * (m : ℝ) ^ p < 1 + ξ * (n : ℝ) ^ p := by
    have := mul_lt_mul_of_pos_left hpow hξ
    linarith
  exact mul_lt_mul_of_pos_left h1 hβ₀

/-- Every term of `penaltySeq β₀ ξ p` is at least the initial value `β₀`. -/
theorem penaltySeq_ge_initial {β₀ ξ p : ℝ} (hβ₀ : 0 ≤ β₀) (hξ : 0 ≤ ξ) (t : ℕ) :
    β₀ ≤ penaltySeq β₀ ξ p t := by
  rw [penaltySeq_def]
  have hpow : 0 ≤ (t : ℝ) ^ p := Real.rpow_nonneg (Nat.cast_nonneg t) p
  have hterm : 0 ≤ β₀ * (ξ * (t : ℝ) ^ p) := mul_nonneg hβ₀ (mul_nonneg hξ hpow)
  linarith

/-- One-step growth bounds `β t ≤ β (t + 1) ≤ (1 + ξ) * β t` for the sublinear penalty sequence. -/
theorem penaltySeq_le_mul_succ {β₀ ξ p : ℝ} (hβ₀ : 0 < β₀) (hξ : 0 < ξ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (t : ℕ) :
    penaltySeq β₀ ξ p t ≤ penaltySeq β₀ ξ p (t + 1) ∧
      penaltySeq β₀ ξ p (t + 1) ≤ (1 + ξ) * penaltySeq β₀ ξ p t := by
  constructor
  · exact penaltySeq_mono (le_of_lt hβ₀) (le_of_lt hξ) (le_of_lt hp.1) (Nat.le_succ t)
  · rw [penaltySeq_def, penaltySeq_def]
    have hsub : ((t + 1 : ℕ) : ℝ) ^ p - (t : ℝ) ^ p ≤ 1 := by
      have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      exact rpow_succ_sub_le_one hp (Nat.cast_nonneg t)
    have hpow : 0 ≤ (t : ℝ) ^ p := Real.rpow_nonneg (Nat.cast_nonneg t) p
    have hdiff :
        (1 + ξ) * (β₀ * (1 + ξ * (t : ℝ) ^ p)) - β₀ * (1 + ξ * ((t + 1 : ℕ) : ℝ) ^ p) =
          β₀ * ξ * (1 - (((t + 1 : ℕ) : ℝ) ^ p - (t : ℝ) ^ p)) +
            β₀ * ξ ^ 2 * (t : ℝ) ^ p := by ring
    have h1 : 0 ≤ β₀ * ξ * (1 - (((t + 1 : ℕ) : ℝ) ^ p - (t : ℝ) ^ p)) :=
      mul_nonneg (by positivity) (by linarith)
    have h2 : 0 ≤ β₀ * ξ ^ 2 * (t : ℝ) ^ p := by positivity
    linarith

/-- Lipschitz-dominance bound `Lₙ ≤ δ * penaltySeq β₀ ξ p t * lamUp` whenever
`Lₙ / (δ * lamUp) ≤ β₀`. -/
theorem lip_le_delta_mul_penaltySeq {β₀ ξ p δ lamUp Lₙ : ℝ}
    (hδ : 0 < δ) (hlam : 0 < lamUp) (hξ : 0 ≤ ξ) (hL : 0 ≤ Lₙ)
    (hβ₀ : Lₙ / (δ * lamUp) ≤ β₀) (t : ℕ) :
    Lₙ ≤ δ * penaltySeq β₀ ξ p t * lamUp := by
  have hprod_pos : 0 < δ * lamUp := mul_pos hδ hlam
  have hβ₀_nonneg : 0 ≤ β₀ := le_trans (div_nonneg hL (le_of_lt hprod_pos)) hβ₀
  have hL_le : Lₙ ≤ β₀ * (δ * lamUp) := (div_le_iff₀ hprod_pos).mp hβ₀
  have hge : β₀ ≤ penaltySeq β₀ ξ p t := penaltySeq_ge_initial hβ₀_nonneg hξ t
  have hmul : β₀ * (δ * lamUp) ≤ penaltySeq β₀ ξ p t * (δ * lamUp) :=
    mul_le_mul_of_nonneg_right hge (le_of_lt hprod_pos)
  linarith

private lemma penaltySeq_ratio_sub_one_sq_le_rel_diff {β₀ ξ p : ℝ} (hβ₀ : 0 < β₀) (hξ : 0 < ξ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :
    (penaltySeq β₀ ξ p (k + 1) / penaltySeq β₀ ξ p k - 1) ^ 2 ≤
      ((((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p) / (k : ℝ) ^ p) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hkp_pos : 0 < (k : ℝ) ^ p := Real.rpow_pos_of_pos hk_pos p
  have hden_pos : 0 < 1 + ξ * (k : ℝ) ^ p := by positivity
  have hξkp_pos : 0 < ξ * (k : ℝ) ^ p := mul_pos hξ hkp_pos
  have hnum_nonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p := by
    have : (k : ℝ) ^ p ≤ ((k + 1 : ℕ) : ℝ) ^ p :=
      Real.rpow_le_rpow (le_of_lt hk_pos) (by push_cast; linarith) (le_of_lt hp.1)
    linarith
  have hratio : penaltySeq β₀ ξ p (k + 1) / penaltySeq β₀ ξ p k - 1 =
      ξ * (((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p) / (1 + ξ * (k : ℝ) ^ p) := by
    rw [penaltySeq_def, penaltySeq_def]
    field_simp [ne_of_gt hβ₀, ne_of_gt hden_pos]
    ring
  rw [hratio]
  have hfrac_nonneg : 0 ≤ ξ * (((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p) / (1 + ξ * (k : ℝ) ^ p) :=
    div_nonneg (mul_nonneg (le_of_lt hξ) hnum_nonneg) (le_of_lt hden_pos)
  have hfrac_le :
      ξ * (((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p) / (1 + ξ * (k : ℝ) ^ p) ≤
        (((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p) / (k : ℝ) ^ p := by
    calc ξ * (((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p) / (1 + ξ * (k : ℝ) ^ p)
        ≤ ξ * (((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p) / (ξ * (k : ℝ) ^ p) :=
          div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hξ) hnum_nonneg) hξkp_pos (by linarith)
      _ = (((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p) / (k : ℝ) ^ p :=
          mul_div_mul_left _ _ (ne_of_gt hξ)
  nlinarith

/-- Partial-sum bound `∑_{t=1}^T (β t / β (t - 1) - 1) ^ 2 ≤ ξ ^ 2 + 2` for `0 < β₀`, `0 < ξ`,
and `p ∈ (0, 1)`. -/
theorem sum_penaltySeq_ratio_sub_one_sq_le {β₀ ξ p : ℝ} (hβ₀ : 0 < β₀) (hξ : 0 < ξ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (penaltySeq β₀ ξ p t / penaltySeq β₀ ξ p (t - 1) - 1) ^ 2 ≤
      ξ ^ 2 + 2 := by
  cases T with
  | zero =>
    have hempty : Finset.Icc 1 0 = ∅ := by simp
    rw [hempty, Finset.sum_empty]
    positivity
  | succ m =>
    have hsplit : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : 1 ∉ Finset.Icc 2 (m + 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem]
    have hterm1 : (penaltySeq β₀ ξ p 1 / penaltySeq β₀ ξ p 0 - 1) ^ 2 = ξ ^ 2 := by
      rw [penaltySeq_zero (ne_of_gt hp.1), penaltySeq_def]
      simp only [Nat.cast_one, Real.one_rpow, mul_one]
      have : β₀ * (1 + ξ) / β₀ - 1 = ξ := by field_simp [ne_of_gt hβ₀]; ring
      rw [this]
    simp only [Nat.sub_self, hterm1]
    have hshift :
        ∑ t ∈ Finset.Icc 2 (m + 1), (penaltySeq β₀ ξ p t / penaltySeq β₀ ξ p (t - 1) - 1) ^ 2 =
          ∑ k ∈ Finset.Icc 1 m, (penaltySeq β₀ ξ p (k + 1) / penaltySeq β₀ ξ p k - 1) ^ 2 := by
      refine Finset.sum_nbij (fun t ↦ t - 1) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        dsimp only at hab; omega
      · intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc] at hk
        exact ⟨k + 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by simp⟩
      · intro t ht; simp only [Finset.mem_Icc] at ht
        rw [show t - 1 + 1 = t by omega]
    rw [hshift]
    have hle :
        ∑ k ∈ Finset.Icc 1 m, (penaltySeq β₀ ξ p (k + 1) / penaltySeq β₀ ξ p k - 1) ^ 2 ≤
          ∑ k ∈ Finset.Icc 1 m, ((((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p) / (k : ℝ) ^ p) ^ 2 :=
      Finset.sum_le_sum (fun k hk ↦
        penaltySeq_ratio_sub_one_sq_le_rel_diff hβ₀ hξ hp (Finset.mem_Icc.mp hk).1)
    linarith [sum_rpow_rel_diff_sq_le hp m]

/-- Partial-sum bound `∑_{t=1}^T (β t / β (t - 1) - 1) ^ 2 ≤ 3` when `0 < ξ ≤ 1`. -/
theorem sum_penaltySeq_ratio_sub_one_sq_le_three {β₀ ξ p : ℝ} (hβ₀ : 0 < β₀) (hξ : 0 < ξ)
    (hξ1 : ξ ≤ 1) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (penaltySeq β₀ ξ p t / penaltySeq β₀ ξ p (t - 1) - 1) ^ 2 ≤ 3 := by
  have h := sum_penaltySeq_ratio_sub_one_sq_le hβ₀ hξ hp T
  nlinarith

/-- Summability of `(penaltySeq β₀ ξ p (t + 1) / penaltySeq β₀ ξ p t - 1) ^ 2` for `0 < β₀`,
`0 < ξ`, and `p ∈ (0, 1)`. -/
theorem summable_penaltySeq_ratio_sub_one_sq {β₀ ξ p : ℝ} (hβ₀ : 0 < β₀) (hξ : 0 < ξ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun t : ℕ ↦ (penaltySeq β₀ ξ p (t + 1) / penaltySeq β₀ ξ p t - 1) ^ 2) := by
  refine summable_of_sum_range_le (c := ξ ^ 2 + 2) (fun t ↦ sq_nonneg _) (fun n ↦ ?_)
  have hshift := sum_range_shift_eq_Icc
    (fun k : ℕ ↦ (penaltySeq β₀ ξ p k / penaltySeq β₀ ξ p (k - 1) - 1) ^ 2) n
  have heq : ∑ t ∈ Finset.range n, (penaltySeq β₀ ξ p (t + 1) / penaltySeq β₀ ξ p t - 1) ^ 2 =
      ∑ k ∈ Finset.Icc 1 n, (penaltySeq β₀ ξ p k / penaltySeq β₀ ξ p (k - 1) - 1) ^ 2 := by
    simpa only [Nat.add_sub_cancel] using hshift
  rw [heq]
  exact sum_penaltySeq_ratio_sub_one_sq_le hβ₀ hξ hp n

/-- Infinite-series bound `∑' t, (β (t + 1) / β t - 1) ^ 2 ≤ ξ ^ 2 + 2` for `0 < β₀`, `0 < ξ`,
and `p ∈ (0, 1)`. -/
theorem tsum_penaltySeq_ratio_sub_one_sq_le {β₀ ξ p : ℝ} (hβ₀ : 0 < β₀) (hξ : 0 < ξ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∑' t : ℕ, (penaltySeq β₀ ξ p (t + 1) / penaltySeq β₀ ξ p t - 1) ^ 2 ≤ ξ ^ 2 + 2 := by
  refine Real.tsum_le_of_sum_range_le (fun t ↦ sq_nonneg _) (fun n ↦ ?_)
  have hshift := sum_range_shift_eq_Icc
    (fun k : ℕ ↦ (penaltySeq β₀ ξ p k / penaltySeq β₀ ξ p (k - 1) - 1) ^ 2) n
  have heq : ∑ t ∈ Finset.range n, (penaltySeq β₀ ξ p (t + 1) / penaltySeq β₀ ξ p t - 1) ^ 2 =
      ∑ k ∈ Finset.Icc 1 n, (penaltySeq β₀ ξ p k / penaltySeq β₀ ξ p (k - 1) - 1) ^ 2 := by
    simpa only [Nat.add_sub_cancel] using hshift
  rw [heq]
  exact sum_penaltySeq_ratio_sub_one_sq_le hβ₀ hξ hp n

/-- Infinite-series bound `∑' t, (β (t + 1) / β t - 1) ^ 2 ≤ 3` when `0 < ξ ≤ 1`. -/
theorem tsum_penaltySeq_ratio_sub_one_sq_le_three {β₀ ξ p : ℝ} (hβ₀ : 0 < β₀) (hξ : 0 < ξ)
    (hξ1 : ξ ≤ 1) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∑' t : ℕ, (penaltySeq β₀ ξ p (t + 1) / penaltySeq β₀ ξ p t - 1) ^ 2 ≤ 3 := by
  have h := tsum_penaltySeq_ratio_sub_one_sq_le hβ₀ hξ hp
  nlinarith

private lemma one_sub_sqrt_penaltySeq_ratio_sq_le {β₀ ξ p : ℝ} (hβ₀ : 0 < β₀) (hξ : 0 < ξ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :
    (1 - Real.sqrt (penaltySeq β₀ ξ p k / penaltySeq β₀ ξ p (k + 1))) ^ 2 ≤
      (1 / 4 : ℝ) * (1 / (k : ℝ) ^ 2) := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk_real
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hkp_pos : 0 < (k : ℝ) ^ p := Real.rpow_pos_of_pos hk_pos p
  have hk1p_pos : 0 < ((k + 1 : ℕ) : ℝ) ^ p := Real.rpow_pos_of_pos hk1_pos p
  have hkp_le : (k : ℝ) ^ p ≤ ((k + 1 : ℕ) : ℝ) ^ p :=
    Real.rpow_le_rpow (le_of_lt hk_pos) (by push_cast; linarith) (le_of_lt hp.1)
  have hden1 : 0 < 1 + ξ * ((k + 1 : ℕ) : ℝ) ^ p := by positivity
  have hratio_eq : penaltySeq β₀ ξ p k / penaltySeq β₀ ξ p (k + 1) =
      (1 + ξ * (k : ℝ) ^ p) / (1 + ξ * ((k + 1 : ℕ) : ℝ) ^ p) := by
    rw [penaltySeq_def, penaltySeq_def]
    exact mul_div_mul_left _ _ (ne_of_gt hβ₀)
  have hratio_ge : (k : ℝ) ^ p / ((k + 1 : ℕ) : ℝ) ^ p ≤
      penaltySeq β₀ ξ p k / penaltySeq β₀ ξ p (k + 1) := by
    rw [hratio_eq, div_le_div_iff₀ hk1p_pos hden1]
    nlinarith
  have hratio_le_one : penaltySeq β₀ ξ p k / penaltySeq β₀ ξ p (k + 1) ≤ 1 := by
    rw [hratio_eq, div_le_one hden1]
    nlinarith
  have hsqrt_ge : Real.sqrt ((k : ℝ) ^ p / ((k + 1 : ℕ) : ℝ) ^ p) ≤
      Real.sqrt (penaltySeq β₀ ξ p k / penaltySeq β₀ ξ p (k + 1)) :=
    Real.sqrt_le_sqrt hratio_ge
  have hsqrt_le_one : Real.sqrt (penaltySeq β₀ ξ p k / penaltySeq β₀ ξ p (k + 1)) ≤ 1 :=
    (Real.sqrt_le_sqrt hratio_le_one).trans_eq Real.sqrt_one
  have h1_sub_nonneg : 0 ≤ 1 - Real.sqrt (penaltySeq β₀ ξ p k / penaltySeq β₀ ξ p (k + 1)) := by
    linarith
  have hsqrt_rpow_k : Real.sqrt ((k : ℝ) ^ p) = (k : ℝ) ^ (p / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hk_pos)]; ring_nf
  have hsqrt_rpow_k1 : Real.sqrt (((k + 1 : ℕ) : ℝ) ^ p) = ((k + 1 : ℕ) : ℝ) ^ (p / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hk1_pos)]; ring_nf
  have hsqrt_div : Real.sqrt ((k : ℝ) ^ p / ((k + 1 : ℕ) : ℝ) ^ p) =
      (k : ℝ) ^ (p / 2) / ((k + 1 : ℕ) : ℝ) ^ (p / 2) := by
    rw [Real.sqrt_div (le_of_lt hkp_pos), hsqrt_rpow_k, hsqrt_rpow_k1]
  have hk1p2_pos : 0 < ((k + 1 : ℕ) : ℝ) ^ (p / 2) := Real.rpow_pos_of_pos hk1_pos (p / 2)
  have hkp2_pos : 0 < (k : ℝ) ^ (p / 2) := Real.rpow_pos_of_pos hk_pos (p / 2)
  have hp2_mem : p / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hdiff_le : ((k + 1 : ℕ) : ℝ) ^ (p / 2) - (k : ℝ) ^ (p / 2) ≤
      (p / 2) * (k : ℝ) ^ (p / 2 - 1) := by
    rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
    exact rpow_succ_sub_le hp2_mem hk_real
  have hdiff_le' : ((k + 1 : ℕ) : ℝ) ^ (p / 2) - (k : ℝ) ^ (p / 2) ≤
      (1 / 2 : ℝ) * (k : ℝ) ^ (p / 2 - 1) := by
    have hpow_pos : 0 < (k : ℝ) ^ (p / 2 - 1) := Real.rpow_pos_of_pos hk_pos _
    nlinarith [hp.2]
  have hkp2_le : (k : ℝ) ^ (p / 2) ≤ ((k + 1 : ℕ) : ℝ) ^ (p / 2) :=
    Real.rpow_le_rpow (le_of_lt hk_pos) (by push_cast; linarith) (le_of_lt hp2_mem.1)
  have h1_sub_le : 1 - Real.sqrt (penaltySeq β₀ ξ p k / penaltySeq β₀ ξ p (k + 1)) ≤
      (1 / 2 : ℝ) * (1 / (k : ℝ)) := by
    calc 1 - Real.sqrt (penaltySeq β₀ ξ p k / penaltySeq β₀ ξ p (k + 1))
        ≤ 1 - Real.sqrt ((k : ℝ) ^ p / ((k + 1 : ℕ) : ℝ) ^ p) := by linarith
      _ = (((k + 1 : ℕ) : ℝ) ^ (p / 2) - (k : ℝ) ^ (p / 2)) / ((k + 1 : ℕ) : ℝ) ^ (p / 2) := by
          rw [hsqrt_div, one_sub_div (ne_of_gt hk1p2_pos)]
      _ ≤ (((k + 1 : ℕ) : ℝ) ^ (p / 2) - (k : ℝ) ^ (p / 2)) / (k : ℝ) ^ (p / 2) :=
          div_le_div_of_nonneg_left (by linarith) hkp2_pos hkp2_le
      _ ≤ ((1 / 2 : ℝ) * (k : ℝ) ^ (p / 2 - 1)) / (k : ℝ) ^ (p / 2) :=
          div_le_div_of_nonneg_right hdiff_le' (le_of_lt hkp2_pos)
      _ = (1 / 2 : ℝ) * (1 / (k : ℝ)) := by
          rw [Real.rpow_sub hk_pos, Real.rpow_one]
          field_simp [ne_of_gt hkp2_pos, ne_of_gt hk_pos]
  calc (1 - Real.sqrt (penaltySeq β₀ ξ p k / penaltySeq β₀ ξ p (k + 1))) ^ 2
      ≤ ((1 / 2 : ℝ) * (1 / (k : ℝ))) ^ 2 := by nlinarith
    _ = (1 / 4 : ℝ) * (1 / (k : ℝ) ^ 2) := by ring

/-- Partial-sum bound `∑_{t=1}^T (1 - √(β t / β (t + 1))) ^ 2 ≤ 1 / 2` for `0 < β₀`, `0 < ξ`,
and `p ∈ (0, 1)`. -/
theorem sum_one_sub_sqrt_penaltySeq_ratio_sq_le {β₀ ξ p : ℝ} (hβ₀ : 0 < β₀) (hξ : 0 < ξ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T,
      (1 - Real.sqrt (penaltySeq β₀ ξ p t / penaltySeq β₀ ξ p (t + 1))) ^ 2 ≤ 1 / 2 := by
  calc ∑ t ∈ Finset.Icc 1 T,
        (1 - Real.sqrt (penaltySeq β₀ ξ p t / penaltySeq β₀ ξ p (t + 1))) ^ 2
      ≤ ∑ t ∈ Finset.Icc 1 T, (1 / 4 : ℝ) * (1 / (t : ℝ) ^ 2) :=
        Finset.sum_le_sum (fun t ht ↦
          one_sub_sqrt_penaltySeq_ratio_sq_le hβ₀ hξ hp (Finset.mem_Icc.mp ht).1)
    _ = (1 / 4 : ℝ) * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / (t : ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (1 / 4 : ℝ) * 2 := by linarith [sum_inv_sq_le_two T]
    _ = 1 / 2 := by norm_num

/-- Summability of `(1 - √(β (t + 1) / β (t + 2))) ^ 2` for `0 < β₀`, `0 < ξ`, and
`p ∈ (0, 1)`. -/
theorem summable_one_sub_sqrt_penaltySeq_ratio_sq {β₀ ξ p : ℝ} (hβ₀ : 0 < β₀) (hξ : 0 < ξ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun t : ℕ ↦
      (1 - Real.sqrt (penaltySeq β₀ ξ p (t + 1) / penaltySeq β₀ ξ p (t + 2))) ^ 2) := by
  refine summable_of_sum_range_le (c := 1 / 2) (fun t ↦ sq_nonneg _) (fun n ↦ ?_)
  have hshift := sum_range_shift_eq_Icc
    (fun k : ℕ ↦ (1 - Real.sqrt (penaltySeq β₀ ξ p k / penaltySeq β₀ ξ p (k + 1))) ^ 2) n
  exact hshift.le.trans (sum_one_sub_sqrt_penaltySeq_ratio_sq_le hβ₀ hξ hp n)

/-- Infinite-series bound `∑' t, (1 - √(β (t + 1) / β (t + 2))) ^ 2 ≤ 1 / 2` for `0 < β₀`, `0 < ξ`,
and `p ∈ (0, 1)`. -/
theorem tsum_one_sub_sqrt_penaltySeq_ratio_sq_le {β₀ ξ p : ℝ} (hβ₀ : 0 < β₀) (hξ : 0 < ξ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∑' t : ℕ, (1 - Real.sqrt (penaltySeq β₀ ξ p (t + 1) / penaltySeq β₀ ξ p (t + 2))) ^ 2 ≤
      1 / 2 := by
  refine Real.tsum_le_of_sum_range_le (fun t ↦ sq_nonneg _) (fun n ↦ ?_)
  have hshift := sum_range_shift_eq_Icc
    (fun k : ℕ ↦ (1 - Real.sqrt (penaltySeq β₀ ξ p k / penaltySeq β₀ ξ p (k + 1))) ^ 2) n
  exact hshift.le.trans (sum_one_sub_sqrt_penaltySeq_ratio_sq_le hβ₀ hξ hp n)

end PenaltySequence

/-! ### Coupled Decreasing Smoothing Parameter Schedule -/

section SmoothingSchedule

/-- Decreasing smoothing parameter schedule `μ t = 1 / (lamUp * δ * penaltySeq β₀ ξ p t)`. -/
noncomputable def smoothingSeq (lamUp δ β₀ ξ p : ℝ) (t : ℕ) : ℝ :=
  1 / (lamUp * δ * penaltySeq β₀ ξ p t)

theorem smoothingSeq_def (lamUp δ β₀ ξ p : ℝ) (t : ℕ) :
    smoothingSeq lamUp δ β₀ ξ p t = 1 / (lamUp * δ * penaltySeq β₀ ξ p t) := Eq.symm rfl

/-- Positivity of `smoothingSeq lamUp δ β₀ ξ p t` when `0 < lamUp`, `0 < δ`, `0 < β₀`, `0 ≤ ξ`. -/
theorem smoothingSeq_pos {lamUp δ β₀ ξ : ℝ} (hlam : 0 < lamUp) (hδ : 0 < δ)
    (hβ₀ : 0 < β₀) (hξ : 0 ≤ ξ) (p : ℝ) (t : ℕ) :
    0 < smoothingSeq lamUp δ β₀ ξ p t := by
  rw [smoothingSeq_def]
  have hβ := penaltySeq_pos (p := p) hβ₀ hξ t
  positivity

/-- Strict antitonicity of `smoothingSeq` when `0 < lamUp`, `0 < δ`, `0 < β₀`, `0 < ξ`, `0 < p`. -/
theorem smoothingSeq_strictAnti {lamUp δ β₀ ξ p : ℝ} (hlam : 0 < lamUp) (hδ : 0 < δ)
    (hβ₀ : 0 < β₀) (hξ : 0 < ξ) (hp : 0 < p) :
    StrictAnti (smoothingSeq lamUp δ β₀ ξ p) := by
  intro m n hmn
  rw [smoothingSeq_def, smoothingSeq_def]
  have hm := penaltySeq_pos (p := p) hβ₀ hξ.le m
  have hlt := penaltySeq_strictMono hβ₀ hξ hp hmn
  exact one_div_lt_one_div_of_lt (by positivity)
    (mul_lt_mul_of_pos_left hlt (mul_pos hlam hδ))

/-- Antitonicity of `smoothingSeq` when `0 < lamUp`, `0 < δ`, `0 < β₀`, `0 ≤ ξ`, `0 ≤ p`. -/
theorem smoothingSeq_antitone {lamUp δ β₀ ξ p : ℝ} (hlam : 0 < lamUp) (hδ : 0 < δ)
    (hβ₀ : 0 < β₀) (hξ : 0 ≤ ξ) (hp : 0 ≤ p) :
    Antitone (smoothingSeq lamUp δ β₀ ξ p) := by
  intro m n hmn
  rw [smoothingSeq_def, smoothingSeq_def]
  have hm := penaltySeq_pos (p := p) hβ₀ hξ m
  have hle := penaltySeq_mono hβ₀.le hξ hp hmn
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left hle (mul_pos hlam hδ).le)

/-- Ratio identity `smoothingSeq m / smoothingSeq n = penaltySeq n / penaltySeq m`. -/
theorem smoothingSeq_div_eq_penaltySeq_div {lamUp δ β₀ ξ : ℝ}
    (hlam : 0 < lamUp) (hδ : 0 < δ) (hβ₀ : 0 < β₀) (hξ : 0 ≤ ξ) (p : ℝ) (m n : ℕ) :
    smoothingSeq lamUp δ β₀ ξ p m / smoothingSeq lamUp δ β₀ ξ p n =
      penaltySeq β₀ ξ p n / penaltySeq β₀ ξ p m := by
  rw [smoothingSeq_def, smoothingSeq_def]
  have hm := (penaltySeq_pos (p := p) hβ₀ hξ m).ne'
  have hn := (penaltySeq_pos (p := p) hβ₀ hξ n).ne'
  field_simp [hlam.ne', hδ.ne', hm, hn]

end SmoothingSchedule

/-! ### Moreau Envelope Smoothing Calculus (Section 3.2) -/

section MoreauSmoothingPaper

variable {H : Type*} [NormedAddCommGroup H]

/-- Real-valued Moreau envelope `h(u; μ) = re(e_μ h(u))` of a function `h : H → ℝ` for `μ : ℝ≥0`,
defined directly via `TauCeti.moreauYosida`. -/
noncomputable def moreauEnv (h : H → ℝ) (μ : ℝ≥0) (u : H) : ℝ :=
  (TauCeti.moreauYosida (fun v ↦ (h v : EReal)) μ u).toReal

theorem moreauEnv_def (h : H → ℝ) (μ : ℝ≥0) :
    moreauEnv h μ = fun u ↦ (TauCeti.moreauYosida (fun v ↦ (h v : EReal)) μ u).toReal :=
  Eq.symm rfl

@[simp, grind =]
theorem moreauEnv_apply (h : H → ℝ) (μ : ℝ≥0) (u : H) :
    moreauEnv h μ u = (TauCeti.moreauYosida (fun v ↦ (h v : EReal)) μ u).toReal :=
  Eq.symm rfl

variable [InnerProductSpace ℝ H]

/-- Convexity of `u ↦ moreauEnv h μ u` for convex continuous `h : H → ℝ` and `0 < μ`. -/
theorem convexOn_moreauEnv {h : H → ℝ} {μ : ℝ≥0} (hconv : ConvexOn ℝ Set.univ h)
    (hcont : Continuous h) (hμ : 0 < μ) :
    ConvexOn ℝ Set.univ (moreauEnv h μ) :=
  VariationalAnalysis.convexOn_toReal_moreauYosida
    (VariationalAnalysis.isProperPotential_coe h)
    (VariationalAnalysis.convex_epigraph_coe_of_convexOn hconv)
    (VariationalAnalysis.lowerSemicontinuous_coe_of_continuous hcont) hμ

variable [CompleteSpace H]

/-- Gradient formula `∇(moreauEnv h μ)(u) = μ⁻¹ • (u - proximalOp h μ u)`. -/
theorem hasGradientAt_moreauEnv {h : H → ℝ} {μ : ℝ≥0} (hconv : ConvexOn ℝ Set.univ h)
    (hcont : Continuous h) (hμ : 0 < μ) (u : H) :
    HasGradientAt (moreauEnv h μ)
      ((μ : ℝ)⁻¹ • (u - VariationalAnalysis.proximalOp (fun v ↦ (h v : EReal)) μ u)) u :=
  VariationalAnalysis.hasGradientAt_toReal_moreauYosida
    (VariationalAnalysis.isProperPotential_coe h)
    (VariationalAnalysis.convex_epigraph_coe_of_convexOn hconv)
    (VariationalAnalysis.lowerSemicontinuous_coe_of_continuous hcont) hμ u

/-- Fundamental properties of the Moreau envelope of a convex `C_h`-Lipschitz function `h`:
(a) `C_h`-Lipschitz continuity, (b) `(1 / μ)`-smoothness with explicit proximal gradient formula,
and (c) uniform approximation sandwich `0 ≤ h u - moreauEnv h μ u ≤ (1 / 2) * μ * C_h ^ 2`. -/
theorem moreauEnv_properties {h : H → ℝ} {C_h μ : ℝ≥0}
    (hconv : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith C_h h) (hμ : 0 < μ) :
    LipschitzWith C_h (moreauEnv h μ) ∧
      (TauCeti.HasLipschitzGrad (1 / (μ : ℝ)) (moreauEnv h μ) (gradient (moreauEnv h μ)) ∧
        ∀ u : H, gradient (moreauEnv h μ) u =
          (μ : ℝ)⁻¹ • (u - VariationalAnalysis.proximalOp (fun v ↦ (h v : EReal)) μ u)) ∧
      ∀ u : H, 0 ≤ h u - moreauEnv h μ u ∧
        h u - moreauEnv h μ u ≤ (1 / 2 : ℝ) * μ * (C_h : ℝ) ^ 2 := by
  have hprop := VariationalAnalysis.isProperPotential_coe h
  have hepi := VariationalAnalysis.convex_epigraph_coe_of_convexOn hconv
  have hlsc := VariationalAnalysis.lowerSemicontinuous_coe_of_continuous hlip.continuous
  refine ⟨VariationalAnalysis.lipschitzWith_toReal_moreauYosida hconv hlip hμ, ⟨?_, ?_⟩, ?_⟩
  · rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by positivity, fun u ↦ ?_, fun x y ↦ ?_⟩
    · exact ((hasGradientAt_moreauEnv hconv hlip.continuous hμ u).gradient ▸
        (hasGradientAt_moreauEnv hconv hlip.continuous hμ u)).hasFDerivAt
    · have hglip := VariationalAnalysis.lipschitzWith_gradient_toReal_moreauYosida
        hprop hepi hlsc hμ
      have hd := hglip.dist_le_mul x y
      simpa only [dist_eq_norm, NNReal.coe_inv, one_div, moreauEnv_def] using hd
  · intro u
    exact VariationalAnalysis.gradient_toReal_moreauYosida hprop hepi hlsc hμ u
  · intro u
    exact ⟨sub_nonneg.2
      (VariationalAnalysis.toReal_moreauYosida_le_self hconv hlip.continuous hμ u),
      VariationalAnalysis.sub_toReal_moreauYosida_le hconv hlip hμ u⟩

/-- Parameter difference-quotient bounds `0 ≤ (moreauEnv h μ₂ u - moreauEnv h μ₁ u) / (μ₁ - μ₂) ≤
(1 / 2) * C_h ^ 2` for `0 < μ₂ < μ₁`. -/
theorem moreauEnv_param_diff_quot_bounds {h : H → ℝ} {C_h μ₁ μ₂ : ℝ≥0}
    (hconv : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith C_h h)
    (hμ₂ : 0 < μ₂) (hμ : μ₂ < μ₁) (u : H) :
    0 ≤ (moreauEnv h μ₂ u - moreauEnv h μ₁ u) / ((μ₁ : ℝ) - μ₂) ∧
      (moreauEnv h μ₂ u - moreauEnv h μ₁ u) / ((μ₁ : ℝ) - μ₂) ≤ (1 / 2 : ℝ) * (C_h : ℝ) ^ 2 :=
  VariationalAnalysis.toReal_moreauYosida_sub_div_bounds hconv hlip hμ₂ hμ u

/-- Smoothing-parameter gradient variation bound
`‖∇(moreauEnv h μ₁)(u) - ∇(moreauEnv h μ₂)(u)‖ ≤ (μ₁ / μ₂ - 1) * C_h` for `0 < μ₂ < μ₁`. -/
theorem norm_gradient_moreauEnv_sub_le {h : H → ℝ} {C_h μ₁ μ₂ : ℝ≥0}
    (hconv : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith C_h h)
    (hμ₂ : 0 < μ₂) (hμ : μ₂ < μ₁) (u : H) :
    ‖gradient (moreauEnv h μ₁) u - gradient (moreauEnv h μ₂) u‖ ≤
      ((μ₁ : ℝ) / μ₂ - 1) * C_h :=
  VariationalAnalysis.norm_gradient_toReal_moreauYosida_sub_le_div_sub_one hconv hlip hμ₂ hμ u

/-- Closed-form proximal solution, subgradient inclusion, and proximity bound for the quadratically
regularized Moreau-envelope subproblem `min_x moreauEnv h μ x + (ρ / 2) * ‖x - c‖ ^ 2`. -/
theorem moreauEnv_quad_reg_solution {h : H → ℝ} {C_h μ ρ : ℝ≥0}
    (hconv : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith C_h h)
    (hμ : 0 < μ) (hρ : 0 < ρ) (c : H) :
    let xBreve := VariationalAnalysis.proximalOp (fun v ↦ (h v : EReal)) (μ + ρ⁻¹) c
    let xBar := ((1 : ℝ) / (1 + (μ : ℝ) * ρ)) • (xBreve + ((μ : ℝ) * ρ) • c)
    IsMinOn (fun x ↦ moreauEnv h μ x + ((ρ : ℝ) / 2) * ‖x - c‖ ^ 2) Set.univ xBar ∧
      (∀ y, IsMinOn (fun x ↦ moreauEnv h μ x + ((ρ : ℝ) / 2) * ‖x - c‖ ^ 2) Set.univ y →
        y = xBar) ∧
      (ρ : ℝ) • (c - xBar) ∈ TauCeti.subdifferential (innerₗ H) (fun v ↦ (h v : EReal)) xBreve ∧
      ‖xBar - xBreve‖ ≤ (μ : ℝ) * C_h := by
  have hprop := VariationalAnalysis.isProperPotential_coe h
  have hepi := VariationalAnalysis.convex_epigraph_coe_of_convexOn hconv
  have hlsc := VariationalAnalysis.lowerSemicontinuous_coe_of_continuous hlip.continuous
  dsimp only
  set xBreve := VariationalAnalysis.proximalOp (fun v ↦ (h v : EReal)) (μ + ρ⁻¹) c
  set xBar := ((1 : ℝ) / (1 + (μ : ℝ) * ρ)) • (xBreve + ((μ : ℝ) * ρ) • c)
  have hprox_eq : VariationalAnalysis.proximalOp
      (TauCeti.moreauYosida (fun v ↦ (h v : EReal)) μ) ρ⁻¹ c = xBar :=
    VariationalAnalysis.proximalOp_moreauYosida_eq hprop hepi hlsc hμ hρ c
  refine ⟨(VariationalAnalysis.isMinOn_toReal_moreauYosida_add_quad_iff
      hprop hepi hlsc hμ hρ c xBar).2 rfl,
    fun y hy ↦ (VariationalAnalysis.isMinOn_toReal_moreauYosida_add_quad_iff
      hprop hepi hlsc hμ hρ c y).1 hy,
    hprox_eq ▸ VariationalAnalysis.smul_sub_proximalOp_moreauYosida_mem_subdifferential
      hprop hepi hlsc hμ hρ c,
    hprox_eq ▸ VariationalAnalysis.norm_proximalOp_moreauYosida_sub_le hconv hlip hμ hρ c⟩

end MoreauSmoothingPaper

end Papers.arxiv_2405_03233

end
