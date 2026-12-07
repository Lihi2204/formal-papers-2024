module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca M. Crossley, Jan-Frederik
   Pietschmann, Markus Schmidtchen, "Existence of weak solutions for a volume-filling model of
   cell invasion into extracellular matrix", arXiv:2407.11228v3, https://arxiv.org/abs/2407.11228v3,
   DOI: https://doi.org/10.1016/j.jde.2025.02.023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_11228.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Nonlinear Algebraic ECM Step and Operator $S_2$

This module formalizes the nonlinear algebraic extracellular matrix (ECM) step and the
solution operator $S_2 : L^2(\Omega) \to L^2(\Omega) \times L^2(\Omega)$ for the time-discretized
volume-filling cell invasion system (`arXiv:2407.11228`).

## Main declarations

- `Papers.«arxiv-2407.11228».solveECMPointwise`: explicit pointwise quadratic root for the
  implicit Euler ECM equation `(m - m_prev) = -c * m * (1 - m)`.
- `Papers.«arxiv-2407.11228».existsUnique_ecmPointwise`: unique solvability in `[0, 1]` of the
  time-discretized nonlinear ECM relation `(m - m_prev) / τ = -lam * a * m * (1 - m)`.
- `Papers.«arxiv-2407.11228».ecmFromEntropy`, `Papers.«arxiv-2407.11228».cellFromEntropy`:
  pointwise ECM and cell densities recovered from the entropy variable $w$.
- `Papers.«arxiv-2407.11228».operatorS2M`, `Papers.«arxiv-2407.11228».operatorS2U`,
  `Papers.«arxiv-2407.11228».operatorS2`: the $L^2(\Omega)$ operator $S_2$ mapping an entropy
  variable $w$ to $(u, m)$ in the admissible box, together with its nonlinear algebraic
  identities, uniqueness, and global Lipschitz continuity.

## Source correspondence

- `\label{eq:u_from_m}`, `\label{eq:discretized_m_nonlinear}`, `\label{lem:s2}`:
  `solveECMPointwise`, `solveECMPointwise_def`, `disc_nonneg`, `solveECMPointwise_nonneg`,
  `solveECMPointwise_le_prev`, `solveECMPointwise_le_one`, `solveECMPointwise_eq`,
  `solveECMPointwise_fixedPt`, `solveECMPointwise_unique`, `existsUnique_ecmPointwise`,
  `abs_fixedPtMap_sub_le`, `abs_solveECMPointwise_sub_le`, `ecmFromEntropy`, `cellFromEntropy`,
  `abs_ecmFromEntropy_sub_le`, `abs_cellFromEntropy_sub_le`, `operatorS2M`, `operatorS2U`,
  `operatorS2`, `operatorS2M_apply_ae`, `operatorS2U_apply_ae`, `operatorS2_mem_box`,
  `operatorS2_inAdmissibleBox`, `operatorS2_eq_nonlinear`, `operatorS2M_unique`,
  `norm_operatorS2M_sub_le`, `norm_operatorS2U_sub_le`, `continuous_operatorS2`.
- `\label{thm:strict_bounds}` (algebraic propagation step):
  `ecmFromEntropy_ge_div`, `ecmFromEntropy_le_one_sub`, `cellFromEntropy_ge_mul`,
  `cellFromEntropy_le_one_sub`, `add_fromEntropy_ge`, `add_fromEntropy_le`,
  `strict_bounds_fromEntropy`.

## Formalization notes

In `arXiv:2407.11228`, Section 2.1 defines $\mathcal{A} \subset (L^\infty(\Omega))^2$ and Lemma
`\label{lem:s2}` claims continuity of $S_2 : L^2(\Omega) \to \mathcal{A}$; on any nonempty open
domain, $S_2$ is not continuous into $(L^\infty(\Omega))^2$, whereas equipping $\mathcal{A}$ with
the $L^2(\Omega) \times L^2(\Omega)$ topology makes $S_2$ globally Lipschitz continuous (proved
here) and keeps $S_1$ continuous and compact (see `README.md#formalization-notes` and
`Errata.lean`).
-/

public section

open MeasureTheory Set TauCeti TopologicalSpace
open scoped NNReal

namespace Papers.arxiv_2407_11228

/-! ### 1. Pointwise algebraic ECM solver -/

/-- Pointwise quadratic root solving `(m - m_prev) = -c * m * (1 - m)` in `[0, 1]`. -/
@[expose]
noncomputable def solveECMPointwise (c m_prev : ℝ) : ℝ :=
  2 * m_prev / ((1 + c) + Real.sqrt ((1 + c) ^ 2 - 4 * c * m_prev))

theorem solveECMPointwise_def (c m_prev : ℝ) :
    solveECMPointwise c m_prev =
      2 * m_prev / ((1 + c) + Real.sqrt ((1 + c) ^ 2 - 4 * c * m_prev)) :=
  rfl

/-- Nonnegativity of the quadratic discriminant `(1 + c)^2 - 4 c m_prev` for `c ≥ 0` and
`m_prev ≤ 1`. -/
theorem disc_nonneg {c m_prev : ℝ} (hc : 0 ≤ c) (hm1 : m_prev ≤ 1) :
    0 ≤ (1 + c) ^ 2 - 4 * c * m_prev := by
  have h_id : (1 + c) ^ 2 - 4 * c * m_prev = (1 - c) ^ 2 + 4 * c * (1 - m_prev) := by ring
  rw [h_id]
  nlinarith [sq_nonneg (1 - c)]

private lemma denom_pos {c m_prev : ℝ} (hc : 0 ≤ c) :
    0 < (1 + c) + Real.sqrt ((1 + c) ^ 2 - 4 * c * m_prev) := by
  linarith [Real.sqrt_nonneg ((1 + c) ^ 2 - 4 * c * m_prev)]

private lemma two_le_denom {c m_prev : ℝ} (hc : 0 ≤ c) (hm1 : m_prev ≤ 1) :
    2 ≤ (1 + c) + Real.sqrt ((1 + c) ^ 2 - 4 * c * m_prev) := by
  have hsq : |1 - c| ^ 2 ≤ (1 + c) ^ 2 - 4 * c * m_prev := by rw [sq_abs]; nlinarith
  linarith [Real.le_sqrt_of_sq_le hsq, le_abs_self (1 - c)]

/-- Pointwise ECM root is nonnegative whenever `0 ≤ c` and `0 ≤ m_prev`. -/
theorem solveECMPointwise_nonneg {c m_prev : ℝ} (hc : 0 ≤ c) (hm0 : 0 ≤ m_prev) :
    0 ≤ solveECMPointwise c m_prev := by
  rw [solveECMPointwise_def]
  exact div_nonneg (by linarith) (denom_pos hc).le

/-- Pointwise ECM root does not exceed `m_prev` whenever `0 ≤ c` and `0 ≤ m_prev ≤ 1`. -/
theorem solveECMPointwise_le_prev {c m_prev : ℝ} (hc : 0 ≤ c) (hm0 : 0 ≤ m_prev)
    (hm1 : m_prev ≤ 1) :
    solveECMPointwise c m_prev ≤ m_prev := by
  rw [solveECMPointwise_def, div_le_iff₀ (denom_pos hc)]
  nlinarith [two_le_denom hc hm1]

/-- Pointwise ECM root lies at most at `1` whenever `0 ≤ c` and `0 ≤ m_prev ≤ 1`. -/
theorem solveECMPointwise_le_one {c m_prev : ℝ} (hc : 0 ≤ c) (hm0 : 0 ≤ m_prev)
    (hm1 : m_prev ≤ 1) :
    solveECMPointwise c m_prev ≤ 1 :=
  (solveECMPointwise_le_prev hc hm0 hm1).trans hm1

/-- Pointwise ECM root belongs to `Set.Icc 0 1` whenever `0 ≤ c` and `m_prev ∈ Set.Icc 0 1`. -/
theorem solveECMPointwise_mem_Icc {c m_prev : ℝ} (hc : 0 ≤ c) (hm : m_prev ∈ Set.Icc 0 1) :
    solveECMPointwise c m_prev ∈ Set.Icc 0 1 :=
  ⟨solveECMPointwise_nonneg hc hm.1, solveECMPointwise_le_one hc hm.1 hm.2⟩

/-- Pointwise ECM root satisfies the quadratic equation `m - m_prev = -c * m * (1 - m)`. -/
theorem solveECMPointwise_eq {c m_prev : ℝ} (hc : 0 ≤ c) (hm1 : m_prev ≤ 1) :
    solveECMPointwise c m_prev - m_prev =
      -c * solveECMPointwise c m_prev * (1 - solveECMPointwise c m_prev) := by
  set s := Real.sqrt ((1 + c) ^ 2 - 4 * c * m_prev)
  set D := (1 + c) + s
  have hD : 0 < D := denom_pos hc
  have hs_sq : s ^ 2 = (1 + c) ^ 2 - 4 * c * m_prev := Real.sq_sqrt (disc_nonneg hc hm1)
  have h_quad : D * (2 * m_prev - m_prev * D) =
      -c * (2 * m_prev) * (D - 2 * m_prev) := by
    calc D * (2 * m_prev - m_prev * D)
        = m_prev * (2 * (1 + c + s) - ((1 + c) ^ 2 + 2 * (1 + c) * s + s ^ 2)) := by
          dsimp [D]; ring
      _ = m_prev * (2 * (1 + c + s) -
            ((1 + c) ^ 2 + 2 * (1 + c) * s + ((1 + c) ^ 2 - 4 * c * m_prev))) := by rw [hs_sq]
      _ = -c * (2 * m_prev) * ((1 + c + s) - 2 * m_prev) := by ring
      _ = -c * (2 * m_prev) * (D - 2 * m_prev) := rfl
  have hm_def : solveECMPointwise c m_prev = 2 * m_prev / D := rfl
  rw [hm_def]
  field_simp [hD.ne']
  linarith [h_quad]

/-- Fixed-point form `m = m_prev / (1 + c * (1 - m))` for `solveECMPointwise c m_prev`. -/
theorem solveECMPointwise_fixedPt {c m_prev : ℝ} (hc : 0 ≤ c) (hm0 : 0 ≤ m_prev)
    (hm1 : m_prev ≤ 1) :
    solveECMPointwise c m_prev =
      m_prev / (1 + c * (1 - solveECMPointwise c m_prev)) := by
  set m := solveECMPointwise c m_prev
  have hm_le : m ≤ 1 := solveECMPointwise_le_one hc hm0 hm1
  have h_pos : 0 < 1 + c * (1 - m) := by nlinarith
  rw [eq_div_iff h_pos.ne']
  have heq := solveECMPointwise_eq hc hm1
  change m - m_prev = -c * m * (1 - m) at heq
  linarith

/-- Contraction estimate for the fixed-point map `K(z) = m_prev / (1 + c * (1 - z))` on `[0, 1]`. -/
theorem abs_fixedPtMap_sub_le {c m_prev z₁ z₂ : ℝ} (hc : 0 ≤ c) (hm0 : 0 ≤ m_prev)
    (hz₁ : z₁ ∈ Set.Icc 0 1) (hz₂ : z₂ ∈ Set.Icc 0 1) :
    |m_prev / (1 + c * (1 - z₁)) - m_prev / (1 + c * (1 - z₂))| ≤
      c * m_prev * |z₁ - z₂| := by
  have hd₁ : 1 ≤ 1 + c * (1 - z₁) := by nlinarith [hz₁.2]
  have hd₂ : 1 ≤ 1 + c * (1 - z₂) := by nlinarith [hz₂.2]
  have hd₁_pos : 0 < 1 + c * (1 - z₁) := by linarith
  have hd₂_pos : 0 < 1 + c * (1 - z₂) := by linarith
  have hprod : 1 ≤ (1 + c * (1 - z₁)) * (1 + c * (1 - z₂)) :=
    one_le_mul_of_one_le_of_one_le hd₁ hd₂
  have hdiff : m_prev / (1 + c * (1 - z₁)) - m_prev / (1 + c * (1 - z₂)) =
      c * m_prev * (z₁ - z₂) / ((1 + c * (1 - z₁)) * (1 + c * (1 - z₂))) := by
    field_simp [hd₁_pos.ne', hd₂_pos.ne']; ring
  rw [hdiff, abs_div, abs_mul, abs_of_nonneg (mul_nonneg hc hm0),
    abs_of_pos (mul_pos hd₁_pos hd₂_pos)]
  exact div_le_self (by positivity) hprod

/-- Uniqueness of the solution in `[0, 1]` to `m - m_prev = -c * m * (1 - m)` when `0 ≤ c < 1`. -/
theorem solveECMPointwise_unique {c m_prev m : ℝ} (hc : 0 ≤ c) (hc1 : c < 1)
    (hm_prev0 : 0 ≤ m_prev) (hm_prev1 : m_prev ≤ 1) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (heq : m - m_prev = -c * m * (1 - m)) :
    m = solveECMPointwise c m_prev := by
  set m_star := solveECMPointwise c m_prev
  have hm_star0 : 0 ≤ m_star := solveECMPointwise_nonneg hc hm_prev0
  have hm_star1 : m_star ≤ 1 := solveECMPointwise_le_one hc hm_prev0 hm_prev1
  have hfp_m : m = m_prev / (1 + c * (1 - m)) := by
    have hd : 0 < 1 + c * (1 - m) := by nlinarith
    rw [eq_div_iff hd.ne']; linarith
  have hfp_star : m_star = m_prev / (1 + c * (1 - m_star)) :=
    solveECMPointwise_fixedPt hc hm_prev0 hm_prev1
  have hcontr : |m - m_star| ≤ c * m_prev * |m - m_star| := by
    have h1 := abs_fixedPtMap_sub_le hc hm_prev0 ⟨hm0, hm1⟩ ⟨hm_star0, hm_star1⟩
    rwa [← hfp_m, ← hfp_star] at h1
  have hcm : c * m_prev < 1 := (mul_le_of_le_one_right hc hm_prev1).trans_lt hc1
  have habs_zero : |m - m_star| = 0 := by nlinarith [abs_nonneg (m - m_star)]
  exact sub_eq_zero.mp (abs_eq_zero.mp habs_zero)

/-- Unique solvability of the pointwise nonlinear ECM step
`(m - m_prev) / τ = -lam * a * m * (1 - m)` in `[0, 1]` for `0 < τ`, `0 < lam`, `τ * lam < 1`,
`a ∈ [0, 1]`, and `m_prev ∈ [0, 1]`. -/
theorem existsUnique_ecmPointwise {τ lam a m_prev : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hτlam : τ * lam < 1) (ha : a ∈ Set.Icc 0 1) (hm_prev : m_prev ∈ Set.Icc 0 1) :
    ∃! m, m ∈ Set.Icc 0 1 ∧ (m - m_prev) / τ = -lam * a * m * (1 - m) := by
  have htl_pos : 0 < τ * lam := mul_pos hτ hlam
  have hc0 : 0 ≤ τ * lam * a := mul_nonneg htl_pos.le ha.1
  have hc1 : τ * lam * a < 1 := (mul_le_of_le_one_right htl_pos.le ha.2).trans_lt hτlam
  refine ⟨solveECMPointwise (τ * lam * a) m_prev, ⟨solveECMPointwise_mem_Icc hc0 hm_prev, ?_⟩, ?_⟩
  · rw [div_eq_iff hτ.ne']
    linarith [solveECMPointwise_eq hc0 hm_prev.2]
  · rintro m ⟨hm, hmeq⟩
    rw [div_eq_iff hτ.ne'] at hmeq
    exact solveECMPointwise_unique hc0 hc1 hm_prev.1 hm_prev.2 hm.1 hm.2 (by linarith)

/-- Global Lipschitz dependence of `solveECMPointwise (τ * lam * a) m_prev` with respect to
`a ∈ [0, 1]` when `τ * lam < 1`. -/
theorem abs_solveECMPointwise_sub_le {τ lam m_prev a₁ a₂ : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hτlam : τ * lam < 1) (hm_prev : m_prev ∈ Set.Icc 0 1)
    (ha₁ : a₁ ∈ Set.Icc 0 1) (ha₂ : a₂ ∈ Set.Icc 0 1) :
    |solveECMPointwise (τ * lam * a₁) m_prev - solveECMPointwise (τ * lam * a₂) m_prev| ≤
      (τ * lam / (1 - τ * lam)) * |a₁ - a₂| := by
  have htl_pos : 0 < τ * lam := mul_pos hτ hlam
  set c₁ := τ * lam * a₁
  set c₂ := τ * lam * a₂
  set m₁ := solveECMPointwise c₁ m_prev
  set m₂ := solveECMPointwise c₂ m_prev
  have hc₁ : 0 ≤ c₁ := mul_nonneg htl_pos.le ha₁.1
  have hc₂ : 0 ≤ c₂ := mul_nonneg htl_pos.le ha₂.1
  have hm₁ : m₁ ∈ Set.Icc 0 1 := solveECMPointwise_mem_Icc hc₁ hm_prev
  have hm₂ : m₂ ∈ Set.Icc 0 1 := solveECMPointwise_mem_Icc hc₂ hm_prev
  have heq₁ : m₁ - m_prev = -c₁ * m₁ * (1 - m₁) := solveECMPointwise_eq hc₁ hm_prev.2
  have heq₂ : m₂ - m_prev = -c₂ * m₂ * (1 - m₂) := solveECMPointwise_eq hc₂ hm_prev.2
  have hrel : (m₁ - m₂) * (1 + c₁ * (1 - m₁ - m₂)) =
      -(τ * lam * (a₁ - a₂)) * m₂ * (1 - m₂) := by
    have hsub : (m₁ - m_prev) - (m₂ - m_prev) =
        -c₁ * m₁ * (1 - m₁) - (-c₂ * m₂ * (1 - m₂)) := by rw [heq₁, heq₂]
    dsimp [c₁, c₂] at hsub ⊢
    linear_combination hsub
  have hc₁_lt : c₁ ≤ τ * lam := mul_le_of_le_one_right htl_pos.le ha₁.2
  have hcoef_lower : 1 - τ * lam ≤ 1 + c₁ * (1 - m₁ - m₂) := by nlinarith [hm₁.2, hm₂.2]
  have h1tl : 0 < 1 - τ * lam := sub_pos.mpr hτlam
  have hcoef_pos : 0 < 1 + c₁ * (1 - m₁ - m₂) := lt_of_lt_of_le h1tl hcoef_lower
  have hm₂_prod : m₂ * (1 - m₂) ≤ 1 := by nlinarith [hm₂.1, hm₂.2]
  have hm₂_prod_nonneg : 0 ≤ m₂ * (1 - m₂) := mul_nonneg hm₂.1 (sub_nonneg.mpr hm₂.2)
  have habs_rel : |m₁ - m₂| * (1 + c₁ * (1 - m₁ - m₂)) =
      τ * lam * |a₁ - a₂| * (m₂ * (1 - m₂)) := by
    calc |m₁ - m₂| * (1 + c₁ * (1 - m₁ - m₂))
        = |(m₁ - m₂) * (1 + c₁ * (1 - m₁ - m₂))| := by rw [abs_mul, abs_of_pos hcoef_pos]
      _ = |-(τ * lam * (a₁ - a₂)) * m₂ * (1 - m₂)| := by rw [hrel]
      _ = τ * lam * |a₁ - a₂| * (m₂ * (1 - m₂)) := by
          have hrew : -(τ * lam * (a₁ - a₂)) * m₂ * (1 - m₂) =
              -((τ * lam) * (a₁ - a₂) * (m₂ * (1 - m₂))) := by ring
          rw [hrew, abs_neg, abs_mul, abs_mul, abs_of_pos (mul_pos hτ hlam),
            abs_of_nonneg hm₂_prod_nonneg]
  have hstep : |m₁ - m₂| * (1 - τ * lam) ≤ τ * lam * |a₁ - a₂| := by
    calc |m₁ - m₂| * (1 - τ * lam)
        ≤ |m₁ - m₂| * (1 + c₁ * (1 - m₁ - m₂)) :=
          mul_le_mul_of_nonneg_left hcoef_lower (abs_nonneg _)
      _ = τ * lam * |a₁ - a₂| * (m₂ * (1 - m₂)) := habs_rel
      _ ≤ τ * lam * |a₁ - a₂| * 1 := mul_le_mul_of_nonneg_left hm₂_prod (by positivity)
      _ = τ * lam * |a₁ - a₂| := mul_one _
  rw [div_mul_eq_mul_div, le_div_iff₀ h1tl]
  exact hstep

/-! ### 2. Entropy-to-density recovery and global Lipschitz bounds -/

private lemma sigmoid_mem_Icc (w : ℝ) : sigmoid w ∈ Set.Icc 0 1 :=
  ⟨(sigmoid_pos w).le, (sigmoid_lt_one w).le⟩

private lemma abs_sigmoid_sub_le (w₁ w₂ : ℝ) : |sigmoid w₁ - sigmoid w₂| ≤ |w₁ - w₂| := by
  have h := lipschitzWith_sigmoid.dist_le_mul w₁ w₂
  simp only [Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h
  linarith [abs_nonneg (w₁ - w₂)]

/-- Pointwise ECM density `m` recovered from previous ECM density `m_prev` and entropy variable
`w` via `solveECMPointwise (τ * lam * sigmoid w) m_prev`. -/
@[expose]
noncomputable def ecmFromEntropy (τ lam m_prev w : ℝ) : ℝ :=
  solveECMPointwise (τ * lam * sigmoid w) m_prev

theorem ecmFromEntropy_def (τ lam m_prev w : ℝ) :
    ecmFromEntropy τ lam m_prev w = solveECMPointwise (τ * lam * sigmoid w) m_prev :=
  rfl

/-- Pointwise cell density `u = sigmoid w * (1 - m)` recovered from `m_prev` and entropy variable
`w`. -/
@[expose]
noncomputable def cellFromEntropy (τ lam m_prev w : ℝ) : ℝ :=
  sigmoid w * (1 - ecmFromEntropy τ lam m_prev w)

theorem cellFromEntropy_def (τ lam m_prev w : ℝ) :
    cellFromEntropy τ lam m_prev w = sigmoid w * (1 - ecmFromEntropy τ lam m_prev w) :=
  rfl

/-- Pointwise box membership `0 ≤ m ≤ 1` for `ecmFromEntropy`. -/
theorem ecmFromEntropy_mem_Icc {τ lam m_prev : ℝ} (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hm_prev : m_prev ∈ Set.Icc 0 1) (w : ℝ) :
    ecmFromEntropy τ lam m_prev w ∈ Set.Icc 0 1 := by
  rw [ecmFromEntropy_def]
  have ha : 0 ≤ sigmoid w := (sigmoid_pos w).le
  exact solveECMPointwise_mem_Icc (by positivity) hm_prev

/-- Pointwise nonnegativity of `cellFromEntropy`. -/
theorem cellFromEntropy_nonneg {τ lam m_prev : ℝ} (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hm_prev : m_prev ∈ Set.Icc 0 1) (w : ℝ) :
    0 ≤ cellFromEntropy τ lam m_prev w := by
  rw [cellFromEntropy_def]
  exact mul_nonneg (sigmoid_pos w).le (sub_nonneg.mpr (ecmFromEntropy_mem_Icc hτ hlam hm_prev w).2)

/-- Pointwise total-density upper bound `u + m ≤ 1` for `cellFromEntropy` and `ecmFromEntropy`. -/
theorem cellFromEntropy_add_ecmFromEntropy_le_one {τ lam m_prev : ℝ} (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hm_prev : m_prev ∈ Set.Icc 0 1) (w : ℝ) :
    cellFromEntropy τ lam m_prev w + ecmFromEntropy τ lam m_prev w ≤ 1 := by
  rw [cellFromEntropy_def]
  set m := ecmFromEntropy τ lam m_prev w
  have hm : m ∈ Set.Icc 0 1 := ecmFromEntropy_mem_Icc hτ hlam hm_prev w
  nlinarith [(sigmoid_lt_one w).le, sub_nonneg.mpr hm.2]

/-- Global Lipschitz bound of `ecmFromEntropy` with respect to the entropy variable `w`. -/
theorem abs_ecmFromEntropy_sub_le {τ lam m_prev : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hτlam : τ * lam < 1) (hm_prev : m_prev ∈ Set.Icc 0 1) (w₁ w₂ : ℝ) :
    |ecmFromEntropy τ lam m_prev w₁ - ecmFromEntropy τ lam m_prev w₂| ≤
      (τ * lam / (1 - τ * lam)) * |w₁ - w₂| := by
  rw [ecmFromEntropy_def, ecmFromEntropy_def]
  have h1 := abs_solveECMPointwise_sub_le hτ hlam hτlam hm_prev
    (sigmoid_mem_Icc w₁) (sigmoid_mem_Icc w₂)
  have h2 := abs_sigmoid_sub_le w₁ w₂
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg (by positivity) (sub_pos.mpr hτlam).le))

/-- Global Lipschitz bound of `cellFromEntropy` with respect to the entropy variable `w`. -/
theorem abs_cellFromEntropy_sub_le {τ lam m_prev : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hτlam : τ * lam < 1) (hm_prev : m_prev ∈ Set.Icc 0 1) (w₁ w₂ : ℝ) :
    |cellFromEntropy τ lam m_prev w₁ - cellFromEntropy τ lam m_prev w₂| ≤
      (1 / (1 - τ * lam)) * |w₁ - w₂| := by
  rw [cellFromEntropy_def, cellFromEntropy_def]
  set a₁ : ℝ := sigmoid w₁
  set a₂ : ℝ := sigmoid w₂
  set m₁ := ecmFromEntropy τ lam m_prev w₁
  set m₂ := ecmFromEntropy τ lam m_prev w₂
  have hm₂ : m₂ ∈ Set.Icc 0 1 := ecmFromEntropy_mem_Icc hτ.le hlam.le hm_prev w₂
  have ha₁ : a₁ ∈ Set.Icc 0 1 := sigmoid_mem_Icc w₁
  have hsplit : a₁ * (1 - m₁) - a₂ * (1 - m₂) = (a₁ - a₂) * (1 - m₂) - a₁ * (m₁ - m₂) := by ring
  change |a₁ * (1 - m₁) - a₂ * (1 - m₂)| ≤ (1 / (1 - τ * lam)) * |w₁ - w₂|
  rw [hsplit]
  have htri : |(a₁ - a₂) * (1 - m₂) - a₁ * (m₁ - m₂)| ≤
      |a₁ - a₂| * (1 - m₂) + a₁ * |m₁ - m₂| := by
    calc |(a₁ - a₂) * (1 - m₂) - a₁ * (m₁ - m₂)|
        ≤ |(a₁ - a₂) * (1 - m₂)| + |a₁ * (m₁ - m₂)| := abs_sub _ _
      _ = |a₁ - a₂| * (1 - m₂) + a₁ * |m₁ - m₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hm₂.2), abs_of_nonneg ha₁.1]
  have hterm1 : |a₁ - a₂| * (1 - m₂) ≤ |w₁ - w₂| :=
    (mul_le_mul_of_nonneg_left (by linarith [hm₂.1]) (abs_nonneg _)).trans
      ((mul_one _).le.trans (abs_sigmoid_sub_le w₁ w₂))
  have hterm2 : a₁ * |m₁ - m₂| ≤ (τ * lam / (1 - τ * lam)) * |w₁ - w₂| :=
    (mul_le_mul_of_nonneg_right ha₁.2 (abs_nonneg _)).trans
      ((one_mul _).le.trans (abs_ecmFromEntropy_sub_le hτ hlam hτlam hm_prev w₁ w₂))
  have hsum_coef : 1 + τ * lam / (1 - τ * lam) = 1 / (1 - τ * lam) := by
    field_simp [(sub_pos.mpr hτlam).ne']; ring
  calc |(a₁ - a₂) * (1 - m₂) - a₁ * (m₁ - m₂)|
      ≤ |a₁ - a₂| * (1 - m₂) + a₁ * |m₁ - m₂| := htri
    _ ≤ |w₁ - w₂| + (τ * lam / (1 - τ * lam)) * |w₁ - w₂| := add_le_add hterm1 hterm2
    _ = (1 + τ * lam / (1 - τ * lam)) * |w₁ - w₂| := by ring
    _ = (1 / (1 - τ * lam)) * |w₁ - w₂| := by rw [hsum_coef]

/-! ### 3. Pointwise strict-bounds algebraic propagation -/

/-- Strict positive lower bound propagation `m_lo / (1 + τ * lam) ≤ ecmFromEntropy τ lam m_prev w`
whenever `0 < m_lo ≤ m_prev ≤ 1 - τ` and `0 < τ < 1`, `0 < lam`. -/
theorem ecmFromEntropy_ge_div {τ lam m_prev w m_lo : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (hlam : 0 < lam) (hm_lo : 0 < m_lo) (hlo_prev : m_lo ≤ m_prev) (hprev_hi : m_prev ≤ 1 - τ) :
    m_lo / (1 + τ * lam) ≤ ecmFromEntropy τ lam m_prev w := by
  have hm_prev0 : 0 ≤ m_prev := hm_lo.le.trans hlo_prev
  have hm_prev1 : m_prev ≤ 1 := by linarith
  set a := sigmoid w
  have ha0 : 0 ≤ a := (sigmoid_pos w).le
  have ha1 : a ≤ 1 := (sigmoid_lt_one w).le
  have hc0 : 0 ≤ τ * lam * a := by positivity
  set m := ecmFromEntropy τ lam m_prev w
  have hm0 : 0 ≤ m := solveECMPointwise_nonneg hc0 hm_prev0
  have hm1 : m ≤ 1 := solveECMPointwise_le_one hc0 hm_prev0 hm_prev1
  have hfp : m = m_prev / (1 + τ * lam * a * (1 - m)) :=
    solveECMPointwise_fixedPt hc0 hm_prev0 hm_prev1
  have hden_pos : 0 < 1 + τ * lam * a * (1 - m) := by nlinarith
  have hden_le : 1 + τ * lam * a * (1 - m) ≤ 1 + τ * lam := by
    have ha1m : a * (1 - m) ≤ 1 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left ha1m (mul_pos hτ hlam).le]
  rw [hfp, div_le_div_iff₀ (by positivity) hden_pos]
  nlinarith

/-- Upper bound propagation `ecmFromEntropy τ lam m_prev w ≤ 1 - τ` whenever `m_prev ≤ 1 - τ`. -/
theorem ecmFromEntropy_le_one_sub {τ lam m_prev w : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hm_prev0 : 0 ≤ m_prev) (hprev_hi : m_prev ≤ 1 - τ) :
    ecmFromEntropy τ lam m_prev w ≤ 1 - τ := by
  have hm_prev1 : m_prev ≤ 1 := by linarith
  have hc0 : 0 ≤ τ * lam * sigmoid w := mul_nonneg (mul_pos hτ hlam).le (sigmoid_pos w).le
  exact (solveECMPointwise_le_prev hc0 hm_prev0 hm_prev1).trans hprev_hi

/-- Strict positive lower bound `(1 / (1 + exp C)) * τ ≤ cellFromEntropy τ lam m_prev w`
when `|w| ≤ C` and `0 ≤ m_prev ≤ 1 - τ`. -/
theorem cellFromEntropy_ge_mul {τ lam C m_prev w : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hw : |w| ≤ C) (hm_prev0 : 0 ≤ m_prev) (hprev_hi : m_prev ≤ 1 - τ) :
    (1 / (1 + Real.exp C)) * τ ≤ cellFromEntropy τ lam m_prev w := by
  rw [cellFromEntropy_def]
  have hm_hi : ecmFromEntropy τ lam m_prev w ≤ 1 - τ :=
    ecmFromEntropy_le_one_sub hτ hlam hm_prev0 hprev_hi
  exact mul_le_mul (sigmoid_bounds_of_abs_le hw).1 (by linarith) hτ.le (sigmoid_pos w).le

/-- Strict upper bound `cellFromEntropy τ lam m_prev w ≤ 1 - m_lo / (1 + τ * lam)` when
`0 < m_lo ≤ m_prev ≤ 1 - τ` and `0 < τ < 1`, `0 < lam`. -/
theorem cellFromEntropy_le_one_sub {τ lam m_prev w m_lo : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (hlam : 0 < lam) (hm_lo : 0 < m_lo) (hlo_prev : m_lo ≤ m_prev) (hprev_hi : m_prev ≤ 1 - τ) :
    cellFromEntropy τ lam m_prev w ≤ 1 - m_lo / (1 + τ * lam) := by
  have hm_prev0 : 0 ≤ m_prev := hm_lo.le.trans hlo_prev
  have hm_prev1 : m_prev ≤ 1 := by linarith
  have hm_lo_le : m_lo / (1 + τ * lam) ≤ ecmFromEntropy τ lam m_prev w :=
    ecmFromEntropy_ge_div hτ hτ1 hlam hm_lo hlo_prev hprev_hi
  have hm_le_one : ecmFromEntropy τ lam m_prev w ≤ 1 :=
    (ecmFromEntropy_mem_Icc hτ.le hlam.le ⟨hm_prev0, hm_prev1⟩ w).2
  rw [cellFromEntropy_def]
  calc sigmoid w * (1 - ecmFromEntropy τ lam m_prev w)
      ≤ 1 * (1 - ecmFromEntropy τ lam m_prev w) :=
        mul_le_mul_of_nonneg_right (sigmoid_lt_one w).le (sub_nonneg.mpr hm_le_one)
    _ ≤ 1 - m_lo / (1 + τ * lam) := by linarith

/-- Strict lower bound `1 / (1 + exp C) ≤ u + m` on the total density when `|w| ≤ C`. -/
theorem add_fromEntropy_ge {τ lam C m_prev w : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hw : |w| ≤ C) (hm_prev : m_prev ∈ Set.Icc 0 1) :
    1 / (1 + Real.exp C) ≤ cellFromEntropy τ lam m_prev w + ecmFromEntropy τ lam m_prev w := by
  rw [cellFromEntropy_def]
  set m := ecmFromEntropy τ lam m_prev w
  have hm0 : 0 ≤ m := (ecmFromEntropy_mem_Icc hτ.le hlam.le hm_prev w).1
  have ha1 : sigmoid w ≤ 1 := (sigmoid_lt_one w).le
  have ha_lo : 1 / (1 + Real.exp C) ≤ sigmoid w := (sigmoid_bounds_of_abs_le hw).1
  have hm1a : 0 ≤ m * (1 - sigmoid w) := mul_nonneg hm0 (sub_nonneg.mpr ha1)
  linarith

/-- Strict upper bound `u + m ≤ 1 - τ * (1 - 1 / (1 + exp (-C)))` on the total density
when `|w| ≤ C` and `0 ≤ m_prev ≤ 1 - τ`. -/
theorem add_fromEntropy_le {τ lam C m_prev w : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hw : |w| ≤ C) (hm_prev0 : 0 ≤ m_prev) (hprev_hi : m_prev ≤ 1 - τ) :
    cellFromEntropy τ lam m_prev w + ecmFromEntropy τ lam m_prev w ≤
      1 - τ * (1 - 1 / (1 + Real.exp (-C))) := by
  rw [cellFromEntropy_def]
  set m := ecmFromEntropy τ lam m_prev w
  have hm_hi : m ≤ 1 - τ := ecmFromEntropy_le_one_sub hτ hlam hm_prev0 hprev_hi
  have ha1 : sigmoid w ≤ 1 := (sigmoid_lt_one w).le
  have ha_hi : sigmoid w ≤ 1 / (1 + Real.exp (-C)) := (sigmoid_bounds_of_abs_le hw).2
  calc sigmoid w * (1 - m) + m
      = sigmoid w + m * (1 - sigmoid w) := by ring
    _ ≤ sigmoid w + (1 - τ) * (1 - sigmoid w) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hm_hi (sub_nonneg.mpr ha1)) _
    _ = 1 - τ * (1 - sigmoid w) := by ring
    _ ≤ 1 - τ * (1 - 1 / (1 + Real.exp (-C))) := by nlinarith

/-- Combined algebraic propagation of strict interior bounds for `(u, m, u + m)` from an
`L^∞` bound `|w| ≤ C` and previous ECM bounds `0 < m_lo ≤ m_prev ≤ 1 - τ`. -/
theorem strict_bounds_fromEntropy {τ lam C m_prev w m_lo : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (hlam : 0 < lam) (hw : |w| ≤ C) (hm_lo : 0 < m_lo)
    (hlo_prev : m_lo ≤ m_prev) (hprev_hi : m_prev ≤ 1 - τ) :
    m_lo / (1 + τ * lam) ≤ ecmFromEntropy τ lam m_prev w ∧
      ecmFromEntropy τ lam m_prev w ≤ 1 - τ ∧
      (1 / (1 + Real.exp C)) * τ ≤ cellFromEntropy τ lam m_prev w ∧
      cellFromEntropy τ lam m_prev w ≤ 1 - m_lo / (1 + τ * lam) ∧
      1 / (1 + Real.exp C) ≤ cellFromEntropy τ lam m_prev w + ecmFromEntropy τ lam m_prev w ∧
      cellFromEntropy τ lam m_prev w + ecmFromEntropy τ lam m_prev w ≤
        1 - τ * (1 - 1 / (1 + Real.exp (-C))) := by
  have hm_prev0 : 0 ≤ m_prev := hm_lo.le.trans hlo_prev
  have hm_prev1 : m_prev ≤ 1 := by linarith
  exact ⟨ecmFromEntropy_ge_div hτ hτ1 hlam hm_lo hlo_prev hprev_hi,
    ecmFromEntropy_le_one_sub hτ hlam hm_prev0 hprev_hi,
    cellFromEntropy_ge_mul hτ hlam hw hm_prev0 hprev_hi,
    cellFromEntropy_le_one_sub hτ hτ1 hlam hm_lo hlo_prev hprev_hi,
    add_fromEntropy_ge hτ hlam hw ⟨hm_prev0, hm_prev1⟩,
    add_fromEntropy_le hτ hlam hw hm_prev0 hprev_hi⟩

/-! ### 4. The $L^2(\Omega)$ operator $S_2$ -/

section OperatorS2

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

private def clampUnit (x : ℝ) : ℝ :=
  max 0 (min x 1)

private lemma clampUnit_mem_Icc (x : ℝ) : clampUnit x ∈ Set.Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private lemma clampUnit_eq_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 1) : clampUnit x = x := by
  dsimp [clampUnit]
  rw [min_eq_left hx.2, max_eq_right hx.1]

private lemma continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_id.min continuous_const)

private lemma continuous_solveECMPointwise :
    Continuous (fun p : ℝ × ℝ ↦ solveECMPointwise (max 0 p.1) (clampUnit p.2)) := by
  change Continuous (fun p : ℝ × ℝ ↦
    2 * clampUnit p.2 /
      ((1 + max 0 p.1) + Real.sqrt ((1 + max 0 p.1) ^ 2 - 4 * max 0 p.1 * clampUnit p.2)))
  refine Continuous.div ?_ ?_ fun p ↦ (denom_pos (le_max_left 0 p.1)).ne'
  · exact continuous_const.mul (continuous_clampUnit.comp continuous_snd)
  · refine (continuous_const.add (continuous_const.max continuous_fst)).add ?_
    refine Real.continuous_sqrt.comp ?_
    exact ((continuous_const.add (continuous_const.max continuous_fst)).pow 2).sub
      ((continuous_const.mul (continuous_const.max continuous_fst)).mul
        (continuous_clampUnit.comp continuous_snd))

private lemma continuous_ecmClamped (τ lam : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ ecmFromEntropy (max 0 τ) (max 0 lam) (clampUnit p.1) p.2) := by
  have h_arg : Continuous (fun p : ℝ × ℝ ↦
      (max 0 τ * max 0 lam * sigmoid p.2, p.1)) :=
    (continuous_const.mul (differentiable_sigmoid.continuous.comp continuous_snd)).prodMk
      continuous_fst
  refine (continuous_solveECMPointwise.comp h_arg).congr fun p ↦ ?_
  dsimp [ecmFromEntropy]
  have hnn : 0 ≤ max 0 τ * max 0 lam * sigmoid p.2 :=
    mul_nonneg (mul_nonneg (le_max_left 0 τ) (le_max_left 0 lam)) (sigmoid_pos p.2).le
  rw [max_eq_right hnn]

private lemma continuous_cellClamped (τ lam : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦
      sigmoid p.2 * (1 - ecmFromEntropy (max 0 τ) (max 0 lam) (clampUnit p.1) p.2)) :=
  (differentiable_sigmoid.continuous.comp continuous_snd).mul
    (continuous_const.sub (continuous_ecmClamped τ lam))

variable [IsFiniteMeasure μ]

private lemma memLp_ecmClamped (τ lam : ℝ) (m_prev w : Lp ℝ 2 μ) :
    MemLp (fun x ↦ ecmFromEntropy (max 0 τ) (max 0 lam) (clampUnit (m_prev x)) (w x)) 2 μ := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ ecmFromEntropy (max 0 τ) (max 0 lam) (clampUnit (m_prev x)) (w x)) μ :=
    (continuous_ecmClamped τ lam).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable m_prev).prodMk (Lp.aestronglyMeasurable w))
  refine MemLp.of_bound hmeas 1 (ae_of_all μ fun x ↦ ?_)
  have hm := ecmFromEntropy_mem_Icc (le_max_left 0 τ) (le_max_left 0 lam)
    (clampUnit_mem_Icc (m_prev x)) (w x)
  rw [Real.norm_eq_abs, abs_of_nonneg hm.1]
  exact hm.2

private lemma memLp_cellClamped (τ lam : ℝ) (m_prev w : Lp ℝ 2 μ) :
    MemLp (fun x ↦ sigmoid (w x) *
      (1 - ecmFromEntropy (max 0 τ) (max 0 lam) (clampUnit (m_prev x)) (w x))) 2 μ := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ sigmoid (w x) *
        (1 - ecmFromEntropy (max 0 τ) (max 0 lam) (clampUnit (m_prev x)) (w x))) μ :=
    (continuous_cellClamped τ lam).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable m_prev).prodMk (Lp.aestronglyMeasurable w))
  refine MemLp.of_bound hmeas 1 (ae_of_all μ fun x ↦ ?_)
  have hm := ecmFromEntropy_mem_Icc (le_max_left 0 τ) (le_max_left 0 lam)
    (clampUnit_mem_Icc (m_prev x)) (w x)
  have hu0 : 0 ≤ sigmoid (w x) *
      (1 - ecmFromEntropy (max 0 τ) (max 0 lam) (clampUnit (m_prev x)) (w x)) :=
    cellFromEntropy_nonneg (le_max_left 0 τ) (le_max_left 0 lam)
      (clampUnit_mem_Icc (m_prev x)) (w x)
  have hu1 : sigmoid (w x) *
      (1 - ecmFromEntropy (max 0 τ) (max 0 lam) (clampUnit (m_prev x)) (w x)) ≤ 1 := by
    have hsum := cellFromEntropy_add_ecmFromEntropy_le_one (le_max_left 0 τ) (le_max_left 0 lam)
      (clampUnit_mem_Icc (m_prev x)) (w x)
    dsimp [cellFromEntropy] at hsum
    linarith [hm.1]
  rw [Real.norm_eq_abs, abs_of_nonneg hu0]
  exact hu1

/-- ECM component `m ∈ L²(μ)` of the nonlinear operator `S₂(w) = (u, m)`. -/
noncomputable def operatorS2M (τ lam : ℝ) (m_prev w : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (memLp_ecmClamped τ lam m_prev w).toLp _

/-- Cell-density component `u ∈ L²(μ)` of the nonlinear operator `S₂(w) = (u, m)`. -/
noncomputable def operatorS2U (τ lam : ℝ) (m_prev w : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (memLp_cellClamped τ lam m_prev w).toLp _

/-- The nonlinear recovery operator `S₂ : L²(μ) → L²(μ) × L²(μ)` mapping an entropy variable
`w` to the density pair `(u, m)`. -/
@[expose]
noncomputable def operatorS2 (τ lam : ℝ) (m_prev : Lp ℝ 2 μ) (w : Lp ℝ 2 μ) :
    Lp ℝ 2 μ × Lp ℝ 2 μ :=
  (operatorS2U τ lam m_prev w, operatorS2M τ lam m_prev w)

theorem operatorS2_def (τ lam : ℝ) (m_prev w : Lp ℝ 2 μ) :
    operatorS2 τ lam m_prev w = (operatorS2U τ lam m_prev w, operatorS2M τ lam m_prev w) :=
  rfl

@[simp]
theorem operatorS2_fst (τ lam : ℝ) (m_prev w : Lp ℝ 2 μ) :
    (operatorS2 τ lam m_prev w).1 = operatorS2U τ lam m_prev w :=
  rfl

@[simp]
theorem operatorS2_snd (τ lam : ℝ) (m_prev w : Lp ℝ 2 μ) :
    (operatorS2 τ lam m_prev w).2 = operatorS2M τ lam m_prev w :=
  rfl

private lemma operatorS2M_coeFn_clamped (τ lam : ℝ) (m_prev w : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, operatorS2M τ lam m_prev w x =
      ecmFromEntropy (max 0 τ) (max 0 lam) (clampUnit (m_prev x)) (w x) :=
  MemLp.coeFn_toLp (memLp_ecmClamped τ lam m_prev w)

private lemma operatorS2U_coeFn_clamped (τ lam : ℝ) (m_prev w : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, operatorS2U τ lam m_prev w x =
      sigmoid (w x) * (1 - ecmFromEntropy (max 0 τ) (max 0 lam) (clampUnit (m_prev x)) (w x)) :=
  MemLp.coeFn_toLp (memLp_cellClamped τ lam m_prev w)

/-- Almost-everywhere evaluation formula for `operatorS2M` when `0 ≤ τ`, `0 ≤ lam`, and
`0 ≤ m_prev ≤ 1` a.e. -/
theorem operatorS2M_apply_ae {τ lam : ℝ} {m_prev : Lp ℝ 2 μ} (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hm_prev : ∀ᵐ x ∂μ, 0 ≤ m_prev x ∧ m_prev x ≤ 1) (w : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, operatorS2M τ lam m_prev w x = ecmFromEntropy τ lam (m_prev x) (w x) := by
  filter_upwards [operatorS2M_coeFn_clamped τ lam m_prev w, hm_prev] with x hx hmx
  rw [hx, max_eq_right hτ, max_eq_right hlam, clampUnit_eq_of_mem_Icc hmx]

/-- Almost-everywhere evaluation formula for `operatorS2U` when `0 ≤ τ`, `0 ≤ lam`, and
`0 ≤ m_prev ≤ 1` a.e. -/
theorem operatorS2U_apply_ae {τ lam : ℝ} {m_prev : Lp ℝ 2 μ} (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hm_prev : ∀ᵐ x ∂μ, 0 ≤ m_prev x ∧ m_prev x ≤ 1) (w : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, operatorS2U τ lam m_prev w x =
      sigmoid (w x) * (1 - operatorS2M τ lam m_prev w x) := by
  filter_upwards [operatorS2U_coeFn_clamped τ lam m_prev w,
    operatorS2M_apply_ae hτ hlam hm_prev w, hm_prev] with x hux hmx hmp
  rw [hux, hmx, max_eq_right hτ, max_eq_right hlam, clampUnit_eq_of_mem_Icc hmp]

/-- Well-definedness of `operatorS2` into the admissible density box
`{ (u, m) : 0 ≤ u, 0 ≤ m, u + m ≤ 1 }` almost everywhere. -/
theorem operatorS2_mem_box {τ lam : ℝ} {m_prev : Lp ℝ 2 μ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hm_prev : ∀ᵐ x ∂μ, 0 ≤ m_prev x ∧ m_prev x ≤ 1) (w : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, 0 ≤ (operatorS2 τ lam m_prev w).1 x ∧
      0 ≤ (operatorS2 τ lam m_prev w).2 x ∧
      (operatorS2 τ lam m_prev w).1 x + (operatorS2 τ lam m_prev w).2 x ≤ 1 := by
  filter_upwards [operatorS2U_apply_ae hτ.le hlam.le hm_prev w,
    operatorS2M_apply_ae hτ.le hlam.le hm_prev w, hm_prev] with x hux hmx hmp
  simp only [operatorS2_fst, operatorS2_snd]
  rw [hux, hmx]
  exact ⟨cellFromEntropy_nonneg hτ.le hlam.le hmp (w x),
    (ecmFromEntropy_mem_Icc hτ.le hlam.le hmp (w x)).1,
    cellFromEntropy_add_ecmFromEntropy_le_one hτ.le hlam.le hmp (w x)⟩

/-- Almost-everywhere nonlinear algebraic equations satisfied by
`(u, m) = operatorS2 τ lam m_prev w`:
1. `(m - m_prev) / τ = -lam * sigmoid w * m * (1 - m)`,
2. `(m - m_prev) / τ = -lam * m * u`,
3. `m = m_prev / (1 + lam * τ * u)`. -/
theorem operatorS2_eq_nonlinear {τ lam : ℝ} {m_prev : Lp ℝ 2 μ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hm_prev : ∀ᵐ x ∂μ, 0 ≤ m_prev x ∧ m_prev x ≤ 1) (w : Lp ℝ 2 μ) :
    let p := operatorS2 τ lam m_prev w
    (∀ᵐ x ∂μ, (p.2 x - m_prev x) / τ = -lam * sigmoid (w x) * p.2 x * (1 - p.2 x)) ∧
      (∀ᵐ x ∂μ, (p.2 x - m_prev x) / τ = -lam * p.2 x * p.1 x) ∧
      (∀ᵐ x ∂μ, p.2 x = m_prev x / (1 + lam * τ * p.1 x)) := by
  dsimp only
  have hae : ∀ᵐ x ∂μ,
      let p := operatorS2 τ lam m_prev w
      ((p.2 x - m_prev x) / τ = -lam * sigmoid (w x) * p.2 x * (1 - p.2 x)) ∧
        ((p.2 x - m_prev x) / τ = -lam * p.2 x * p.1 x) ∧
        (p.2 x = m_prev x / (1 + lam * τ * p.1 x)) := by
    filter_upwards [operatorS2U_apply_ae hτ.le hlam.le hm_prev w,
      operatorS2M_apply_ae hτ.le hlam.le hm_prev w, hm_prev] with x hux hmx hmp
    simp only [operatorS2_fst, operatorS2_snd]
    have hc0 : 0 ≤ τ * lam * sigmoid (w x) :=
      mul_nonneg (mul_pos hτ hlam).le (sigmoid_pos (w x)).le
    have heq := solveECMPointwise_eq hc0 hmp.2
    have hfp := solveECMPointwise_fixedPt hc0 hmp.1 hmp.2
    have h1 : (operatorS2M τ lam m_prev w x - m_prev x) / τ =
        -lam * sigmoid (w x) * operatorS2M τ lam m_prev w x *
          (1 - operatorS2M τ lam m_prev w x) := by
      rw [hmx, ecmFromEntropy_def, div_eq_iff hτ.ne']; linarith
    have h2 : (operatorS2M τ lam m_prev w x - m_prev x) / τ =
        -lam * operatorS2M τ lam m_prev w x * operatorS2U τ lam m_prev w x := by
      rw [h1, hux]; ring
    have h3 : operatorS2M τ lam m_prev w x =
        m_prev x / (1 + lam * τ * operatorS2U τ lam m_prev w x) := by
      rw [hux, hmx, ecmFromEntropy_def]; convert hfp using 2; ring
    exact ⟨h1, h2, h3⟩
  exact ⟨hae.mono fun _ hx ↦ hx.1, hae.mono fun _ hx ↦ hx.2.1, hae.mono fun _ hx ↦ hx.2.2⟩

/-- Almost-everywhere uniqueness in `L²(μ)` of the solution `m` with `0 ≤ m ≤ 1` a.e. to
`(m - m_prev) / τ = -lam * sigmoid w * m * (1 - m)`. -/
theorem operatorS2M_unique {τ lam : ℝ} {m_prev w m : Lp ℝ 2 μ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hτlam : τ * lam < 1) (hm_prev : ∀ᵐ x ∂μ, 0 ≤ m_prev x ∧ m_prev x ≤ 1)
    (hm_box : ∀ᵐ x ∂μ, 0 ≤ m x ∧ m x ≤ 1)
    (heq : ∀ᵐ x ∂μ, (m x - m_prev x) / τ = -lam * sigmoid (w x) * m x * (1 - m x)) :
    m = operatorS2M τ lam m_prev w := by
  rw [Lp.ext_iff]
  filter_upwards [operatorS2M_apply_ae hτ.le hlam.le hm_prev w, hm_prev, hm_box, heq]
    with x hmx hmp hmb hx_eq
  rw [hmx, ecmFromEntropy_def]
  have ha := sigmoid_mem_Icc (w x)
  have htl_pos : 0 < τ * lam := mul_pos hτ hlam
  have hc0 : 0 ≤ τ * lam * sigmoid (w x) := mul_nonneg htl_pos.le ha.1
  have hc1 : τ * lam * sigmoid (w x) < 1 :=
    (mul_le_of_le_one_right htl_pos.le ha.2).trans_lt hτlam
  rw [div_eq_iff hτ.ne'] at hx_eq
  exact solveECMPointwise_unique hc0 hc1 hmp.1 hmp.2 hmb.1 hmb.2 (by linarith)

/-- Global `L²(μ)` Lipschitz norm estimate for `operatorS2M`. -/
theorem norm_operatorS2M_sub_le {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hτlam : τ * lam < 1) (m_prev w₁ w₂ : Lp ℝ 2 μ) :
    ‖operatorS2M τ lam m_prev w₁ - operatorS2M τ lam m_prev w₂‖ ≤
      (τ * lam / (1 - τ * lam)) * ‖w₁ - w₂‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (operatorS2M τ lam m_prev w₁) (operatorS2M τ lam m_prev w₂),
    operatorS2M_coeFn_clamped τ lam m_prev w₁,
    operatorS2M_coeFn_clamped τ lam m_prev w₂,
    Lp.coeFn_sub w₁ w₂] with x hsub hm₁ hm₂ hwsub
  simp only [Pi.sub_apply, Real.norm_eq_abs] at hsub hwsub ⊢
  rw [hsub, hm₁, hm₂, hwsub, max_eq_right hτ.le, max_eq_right hlam.le]
  exact abs_ecmFromEntropy_sub_le hτ hlam hτlam (clampUnit_mem_Icc (m_prev x)) (w₁ x) (w₂ x)

/-- Global `L²(μ)` Lipschitz norm estimate for `operatorS2U`. -/
theorem norm_operatorS2U_sub_le {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hτlam : τ * lam < 1) (m_prev w₁ w₂ : Lp ℝ 2 μ) :
    ‖operatorS2U τ lam m_prev w₁ - operatorS2U τ lam m_prev w₂‖ ≤
      (1 / (1 - τ * lam)) * ‖w₁ - w₂‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (operatorS2U τ lam m_prev w₁) (operatorS2U τ lam m_prev w₂),
    operatorS2U_coeFn_clamped τ lam m_prev w₁,
    operatorS2U_coeFn_clamped τ lam m_prev w₂,
    Lp.coeFn_sub w₁ w₂] with x hsub hu₁ hu₂ hwsub
  simp only [Pi.sub_apply, Real.norm_eq_abs] at hsub hwsub ⊢
  rw [hsub, hu₁, hu₂, hwsub, max_eq_right hτ.le, max_eq_right hlam.le]
  exact abs_cellFromEntropy_sub_le hτ hlam hτlam (clampUnit_mem_Icc (m_prev x)) (w₁ x) (w₂ x)

/-- Continuity of `operatorS2M τ lam m_prev : L²(μ) → L²(μ)` for `τ * lam < 1`. -/
theorem continuous_operatorS2M {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hτlam : τ * lam < 1) (m_prev : Lp ℝ 2 μ) :
    Continuous (operatorS2M τ lam m_prev) := by
  have hlip : LipschitzWith ⟨τ * lam / (1 - τ * lam),
      div_nonneg (by positivity) (sub_pos.mpr hτlam).le⟩ (operatorS2M τ lam m_prev) := by
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
    simp only [dist_eq_norm]
    exact norm_operatorS2M_sub_le hτ hlam hτlam m_prev w₁ w₂
  exact hlip.continuous

/-- Continuity of `operatorS2U τ lam m_prev : L²(μ) → L²(μ)` for `τ * lam < 1`. -/
theorem continuous_operatorS2U {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hτlam : τ * lam < 1) (m_prev : Lp ℝ 2 μ) :
    Continuous (operatorS2U τ lam m_prev) := by
  have hlip : LipschitzWith ⟨1 / (1 - τ * lam),
      div_nonneg zero_le_one (sub_pos.mpr hτlam).le⟩ (operatorS2U τ lam m_prev) := by
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
    simp only [dist_eq_norm]
    exact norm_operatorS2U_sub_le hτ hlam hτlam m_prev w₁ w₂
  exact hlip.continuous

/-- Continuity of the nonlinear recovery operator
`operatorS2 τ lam m_prev : L²(μ) → L²(μ) × L²(μ)` for `0 < τ`, `0 < lam`, and `τ * lam < 1`. -/
theorem continuous_operatorS2 {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hτlam : τ * lam < 1) (m_prev : Lp ℝ 2 μ) :
    Continuous (operatorS2 τ lam m_prev) :=
  (continuous_operatorS2U hτ hlam hτlam m_prev).prodMk
    (continuous_operatorS2M hτ hlam hτlam m_prev)

end OperatorS2

section AdmissibleTarget

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- On a finite-measure open domain `Ω`, `operatorS2` maps `L²(Ω)` into `admissibleSet Ω`
whenever `0 < τ`, `0 < lam`, and `0 ≤ m_prev ≤ 1` a.e. on `Ω`. -/
theorem operatorS2_inAdmissibleBox (Ω : Opens E)
    [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {τ lam : ℝ} {m_prev : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hτ : 0 < τ) (hlam : 0 < lam)
    (hm_prev : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ m_prev x ∧ m_prev x ≤ 1)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    operatorS2 τ lam m_prev w ∈ admissibleSet Ω := by
  rw [mem_admissibleSet_iff, inAdmissibleBox_def]
  exact operatorS2_mem_box hτ hlam hm_prev w

end AdmissibleTarget

end Papers.arxiv_2407_11228

end
