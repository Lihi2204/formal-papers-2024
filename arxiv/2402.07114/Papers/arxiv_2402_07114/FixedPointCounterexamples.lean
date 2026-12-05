module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudrajit Das, Naman Agarwal, Sujay
   Sanghavi, Inderjit S. Dhillon, "Towards Quantifying the Preconditioning Effect of Adam",
   arXiv:2402.07114 (v1), https://arxiv.org/abs/2402.07114. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07114.FixedPointBalance

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Counterexamples and Non-Vacuity Witness for Adam Fixed Points

Counterexamples to unguarded Bullets 1 and 2 of `thm-fixed-pt` in Section 4.2 and Appendix H
(`pf-thm-fixed-pt`) of Rudrajit Das, Naman Agarwal, Sujay Sanghavi, and Inderjit S. Dhillon,
*Towards Quantifying the Preconditioning Effect of Adam* (`arXiv:2402.07114v1`, 2024), together
with a non-vacuity witness for `thm_fixed_pt_bullet2_of_limit`.

## Main declarations

- `Papers.«arxiv-2402.07114».thm_fixed_pt_bullet1_existence_counterexample`
- `Papers.«arxiv-2402.07114».thm_fixed_pt_bullet2_existence_counterexample`
- `Papers.«arxiv-2402.07114».thm_fixed_pt_bullet1_support_counterexample`
- `Papers.«arxiv-2402.07114».thm_fixed_pt_bullet2_nonvacuity_witness`

## Source correspondence

- `thm-fixed-pt` (`main-adam.tex`, lines 434–442, 1309–1388): counterexamples to unguarded
  existence and full-dimension `d` factor in Bullets 1–2, plus a joint non-vacuity witness for
  `thm_fixed_pt_bullet2_of_limit`.

-/

public section

noncomputable section

namespace Papers.arxiv_2402_07114

open Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### Counterexamples to unguarded Bullet 1 and Bullet 2 of `thm-fixed-pt` -/

section Counterexamples

private lemma eigMin_one {d : ℕ} [NeZero d] :
    eigMin (Matrix.PosDef.one : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef) = 1 := by
  have hnorm := opNorm_inv_posDef_eq_inv_eigMin
    (Matrix.PosDef.one : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef)
  have h1 : ‖(1 : Matrix (Fin d) (Fin d) ℝ)⁻¹‖ = 1 := by
    rw [inv_one, ← diagonal_one, l2_opNorm_diagonal]; simp
  rw [h1] at hnorm; simpa using congrArg Inv.inv hnorm.symm

private lemma unique_zero_fixedPoint_of_step_one {d : ℕ} {alpha beta2 phi : ℝ} {delta : ℕ → ℝ}
    {x0 : EuclideanSpace ℝ (Fin d)}
    (hx1 : adamNoMomIter (quadGrad (1 : Matrix (Fin d) (Fin d) ℝ) 0)
      alpha beta2 phi delta x0 1 = 0) :
    let Q : Matrix (Fin d) (Fin d) ℝ := 1
    let x := adamNoMomIter (quadGrad Q 0) alpha beta2 phi delta x0
    (∀ k ≥ 1, x k = 0) ∧ (∀ xBar, IsFixedPoint Q 0 x xBar → xBar = 0) ∧
      ¬ ∃ xBar ≠ (0 : EuclideanSpace ℝ (Fin d)), IsFixedPoint Q 0 x xBar := by
  intro Q x
  have hxk : ∀ k ≥ 1, x k = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    induction m with
    | zero => exact hx1
    | succ m ih =>
      apply WithLp.ofLp_injective 2; ext i
      dsimp [x] at ih ⊢; rw [adamNoMomIter_succ, ih (by omega), quadGrad_self]; simp
  have htend : Filter.Tendsto (fun k ↦ quadObj Q 0 (x k)) Filter.atTop (nhds 0) :=
    Filter.Tendsto.congr' (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ by
      dsimp only; rw [hxk k hk]; exact (quadObj_self Q 0).symm⟩) tendsto_const_nhds
  have huniq : ∀ xBar, IsFixedPoint Q 0 x xBar → xBar = 0 := fun xBar hfix ↦
    isFixedPoint_eq_xStar_of_tendsto_zero (Matrix.PosDef.one : Q.PosDef) htend hfix
  exact ⟨hxk, huniq, fun ⟨xBar, hne, hfix⟩ ↦ hne (huniq xBar hfix)⟩

/-- **Counterexample to Bullet 1 non-trivial fixed-point existence (`thm-fixed-pt`)**:
for every `d ≥ 1`, `Q = 1`, `x_* = 0`, `α = 1`, `β₂ = 1/2`, `φ = 0`, `δ_k ≡ 0`, and
`x_0 = (1, ..., 1)`, `x_k = 0` for all `k ≥ 1`, so `x_* = 0` is the unique fixed point. -/
theorem thm_fixed_pt_bullet1_existence_counterexample {d : ℕ} [NeZero d] :
    let Q : Matrix (Fin d) (Fin d) ℝ := 1
    let xStar : EuclideanSpace ℝ (Fin d) := 0
    let x0 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ 1
    let x := adamNoMomIter (quadGrad Q xStar) 1 (1 / 2) 0 (fun _k ↦ 0) x0
    Q.PosDef ∧ eigMin (Matrix.PosDef.one : Q.PosDef) = 1 ∧ (∀ k ≥ 1, x k = 0) ∧
      (∀ xBar, IsFixedPoint Q xStar x xBar → xBar = 0) ∧
      ¬ ∃ xBar ≠ xStar, IsFixedPoint Q xStar x xBar := by
  intro Q xStar x0 x
  have hx1 : x 1 = 0 := by
    apply WithLp.ofLp_injective 2; ext i; dsimp [x, x0, xStar, Q]
    rw [adamNoMomIter_succ, adamNoMomIter_zero, adamPaperV_eq_sum]
    simp [quadGrad_apply, one_mulVec]
  obtain ⟨hxk, huniq, hno⟩ := unique_zero_fixedPoint_of_step_one hx1
  exact ⟨Matrix.PosDef.one, eigMin_one, hxk, huniq, hno⟩

/-- **Counterexample to Bullet 2 non-trivial fixed-point existence (`thm-fixed-pt`)**:
for every `d ≥ 1`, `Q = 1`, `x_* = 0`, `α = 13/12`, `β₂ = 1/2`, `φ = 0`, `δ_k ≡ 5/12`, and
`x_0 = (1, ..., 1)`, we have `δ = 5/12 < α / (2 R̄) = 13/24`, yet `x_k = 0` for all `k ≥ 1`. -/
theorem thm_fixed_pt_bullet2_existence_counterexample {d : ℕ} [NeZero d] :
    let Q : Matrix (Fin d) (Fin d) ℝ := 1
    let xStar : EuclideanSpace ℝ (Fin d) := 0
    let x0 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ 1
    let x := adamNoMomIter (quadGrad Q xStar) (13 / 12) (1 / 2) 0 (fun _k ↦ 5 / 12) x0
    let RBar : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ max |quadGrad Q xStar x0 j| 0
    Q.PosDef ∧ eigMin (Matrix.PosDef.one : Q.PosDef) = 1 ∧
      (5 / 12 : ℝ) < (13 / 12) * eigMin (Matrix.PosDef.one : Q.PosDef) / (2 * RBar) ∧
      (∀ k ≥ 1, x k = 0) ∧ (∀ xBar, IsFixedPoint Q xStar x xBar → xBar = 0) ∧
      ¬ ∃ xBar ≠ xStar, IsFixedPoint Q xStar x xBar := by
  intro Q xStar x0 x RBar
  have hg_all : ∀ j : Fin d, quadGrad Q xStar x0 j = 1 := fun j ↦ by
    simp [Q, xStar, x0, quadGrad_apply, one_mulVec]
  have hR : RBar = 1 := by
    have h0 : ∀ j : Fin d, max |quadGrad Q xStar x0 j| 0 = 1 := fun j ↦ by simp [hg_all j]
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ (h0 j).le)
      ((h0 ⟨0, Nat.pos_of_neZero d⟩) ▸ Finset.le_sup' (fun j ↦ max |quadGrad Q xStar x0 j| 0)
        (Finset.mem_univ ⟨0, Nat.pos_of_neZero d⟩))
  have hx1 : x 1 = 0 := by
    apply WithLp.ofLp_injective 2; ext i; dsimp [x]
    rw [adamNoMomIter_succ, adamNoMomIter_zero, adamPaperV_eq_sum]
    have hsum : ∑ l ∈ Finset.range (0 + 1), (1 / 2 : ℝ) ^ (0 - l) *
          (quadGrad Q xStar (adamPaperIter (quadGrad Q xStar) (13 / 12) 0 (1 / 2) 0
            (fun _k ↦ 5 / 12) x0 l).params i) ^ 2 = 1 := by simp [hg_all i]
    have hsqrt : Real.sqrt (1 + max ((1 : ℝ) ^ 2) ((0 : ℝ) ^ 2) * (5 / 12 : ℝ) ^ 2) = 13 / 12 := by
      rw [show (1 : ℝ) + max ((1 : ℝ) ^ 2) ((0 : ℝ) ^ 2) * (5 / 12 : ℝ) ^ 2 = (13 / 12) ^ 2 by
        norm_num]
      exact Real.sqrt_sq (by norm_num)
    simp only [hsum, hg_all i]
    change (1 : ℝ) - 13 / 12 * 1 /
        Real.sqrt (1 + max ((1 : ℝ) ^ 2) ((0 : ℝ) ^ 2) * (5 / 12 : ℝ) ^ 2) = 0
    rw [hsqrt]; norm_num
  obtain ⟨hxk, huniq, hno⟩ := unique_zero_fixedPoint_of_step_one hx1
  exact ⟨Matrix.PosDef.one, eigMin_one, by rw [eigMin_one, hR]; norm_num, hxk, huniq, hno⟩

/-- **Counterexample to Bullet 1's full-dimension `d` factor (`thm-fixed-pt`)**:
for `d = 2`, `Q = I₂`, `x_* = 0`, `α = 2`, `β₂ = 1/9`, `φ = 0`, `δ_k ≡ 0`, and `x_0 = (0, 1)`,
coordinate `0` stays `0`, `|g_k^(1)| → √8 / 3`, `xBarLim = (0, √8 / 3)` is a non-zero fixed
point with `‖ḡ‖₁ = √8 / 3 < 2 √8 / 3`, and every `xBar` with `f(xBar) = 4/9` satisfies
`∑ i, |gBar_i| ≤ 4/3 < 2 √8 / 3`. -/
theorem thm_fixed_pt_bullet1_support_counterexample :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let x := adamNoMomIter (quadGrad Q xStar) 2 (1 / 9) 0 (fun _k ↦ 0) x0
    let gBarLim : Fin 2 → ℝ := ![0, Real.sqrt 8 / 3]
    let xBarLim : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 gBarLim
    Q.PosDef ∧ eigMin (Matrix.PosDef.one : Q.PosDef) = 1 ∧
      (∀ k, quadGrad Q xStar (x k) 0 = 0) ∧
      Filter.Tendsto (fun k ↦ |quadGrad Q xStar (x k) 1|) Filter.atTop (nhds (Real.sqrt 8 / 3)) ∧
      IsFixedPoint Q xStar x xBarLim ∧ xBarLim ≠ 0 ∧
      ∑ i : Fin 2, gBarLim i < 2 * Real.sqrt 8 / 3 ∧
      2 * Real.sqrt 8 / 3 = (2 : ℝ) * (2 : ℝ) * Real.sqrt (1 - 1 / 9) / 2 ∧
      ∀ xBar : EuclideanSpace ℝ (Fin 2), quadObj Q xStar xBar = 4 / 9 →
        ∑ i : Fin 2, |quadGrad Q xStar xBar i| ≤ 4 / 3 ∧ (4 / 3 : ℝ) < 2 * Real.sqrt 8 / 3 := by
  intro Q xStar x0 x gBarLim xBarLim
  have hx0_zero : ∀ k, x k 0 = 0 := fun k ↦ by
    induction k with
    | zero => dsimp [x]; rw [adamNoMomIter_zero]; simp [x0]
    | succ k ih =>
      rw [adamNoMomIter_succ]
      have hg0 : quadGrad Q xStar (x k) 0 = 0 := by simp [Q, xStar, quadGrad_apply, ih]
      change x k 0 - 2 * quadGrad Q xStar (x k) 0 / _ = 0; rw [ih, hg0]; ring
  have hg_zero : ∀ k, quadGrad Q xStar (x k) 0 = 0 := fun k ↦ by
    simp [Q, xStar, quadGrad_apply, hx0_zero k]
  have hg_one : ∀ k, quadGrad Q xStar (x k) 1 = x k 1 := fun k ↦ by simp [Q, xStar, quadGrad_apply]
  set v : ℕ → ℝ := fun k ↦ adamPaperV (quadGrad Q xStar) 2 0 (1 / 9) 0 (fun _j ↦ 0) x0 k 1
  set s : ℕ → ℝ := fun k ↦ (x k 1) ^ 2
  set w : ℕ → ℝ := fun k ↦ v k - 1
  set u : ℕ → ℝ := fun k ↦ (s k - 8 / 9) - (4 / 3) * w k
  have hv_succ : ∀ k, v (k + 1) = (1 / 9 : ℝ) * v k + s (k + 1) := fun k ↦ by
    dsimp [v, s]; rw [adamPaperV_eq_sum, adamPaperV_eq_sum, Finset.sum_range_succ, Nat.sub_self,
      pow_zero, one_mul, Finset.mul_sum]
    have hsum : ∑ l ∈ Finset.range (k + 1), (1 / 9 : ℝ) ^ (k + 1 - l) *
          (quadGrad Q xStar (adamPaperIter (quadGrad Q xStar) 2 0 (1 / 9) 0
            (fun _j ↦ 0) x0 l).params 1) ^ 2 =
        ∑ l ∈ Finset.range (k + 1), (1 / 9 : ℝ) * ((1 / 9 : ℝ) ^ (k - l) *
          (quadGrad Q xStar (adamPaperIter (quadGrad Q xStar) 2 0 (1 / 9) 0
            (fun _j ↦ 0) x0 l).params 1) ^ 2) := Finset.sum_congr rfl fun l hl ↦ by
      have hle : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [← mul_assoc, ← pow_succ', show k - l + 1 = k + 1 - l by omega]
    rw [hsum, hg_one]
  have hx1_succ : ∀ k, x (k + 1) 1 = x k 1 * (1 - 2 / Real.sqrt (v k)) := fun k ↦ by
    rw [adamNoMomIter_succ]
    have hden : adamPaperV (quadGrad Q xStar) 2 0 (1 / 9) 0 (fun _j ↦ 0) x0 k 1 +
        max ((quadGrad Q xStar x0 1) ^ 2) ((0 : ℝ) ^ 2) * ((fun _j ↦ (0 : ℝ)) k) ^ 2 = v k := by
      dsimp [v]; ring
    change x k 1 - 2 * quadGrad Q xStar (x k) 1 / Real.sqrt _ = _; rw [hden, hg_one]; ring
  have hv0 : v 0 = 1 := by
    dsimp [v, Q, xStar, x0]; rw [adamPaperV_eq_sum]; simp [quadGrad_apply, one_mulVec]
  have hs1 : s 1 = 1 := by
    dsimp [s]; rw [hx1_succ 0, hv0, show x 0 1 = 1 by dsimp [x]; rw [adamNoMomIter_zero]; simp [x0]]
    norm_num
  have hv1 : v 1 = 10 / 9 := by rw [hv_succ 0, hv0, hs1]; norm_num
  have hs2 : s 2 = (23 - 6 * Real.sqrt 10) / 5 := by
    dsimp [s]; rw [hx1_succ 1, hv1, mul_pow, show (x 1 1) ^ 2 = 1 from hs1, one_mul,
      Real.sqrt_div (by norm_num), show Real.sqrt 9 = 3 from by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have h10ne : Real.sqrt 10 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h10ne]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  have h10_lo : (3162 / 1000 : ℝ) < Real.sqrt 10 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h10_hi : Real.sqrt 10 < (3163 / 1000 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hphi2 : 6 * |u 2| + |w 2| ≤ 1 / 6 := by
    have hv2 : v 2 = 10 / 81 + s 2 := by rw [hv_succ 1, hv1]; ring
    have hw2_def : w 2 = 10 / 81 + (23 - 6 * Real.sqrt 10) / 5 - 1 := by dsimp [w]; rw [hv2, hs2]
    have hu2_def : u 2 = ((23 - 6 * Real.sqrt 10) / 5 - 8 / 9) - (4 / 3) * w 2 := by
      dsimp [u]; rw [hs2]
    have hwb : |w 2| ≤ 73 / 1000 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hub : |u 2| ≤ 14 / 1000 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hcontract : ∀ k, 6 * |u k| + |w k| ≤ 1 / 6 →
      6 * |u (k + 1)| + |w (k + 1)| ≤ (3 / 4) * (6 * |u k| + |w k|) := fun k hk ↦ by
    have hw_le : |w k| ≤ 1 / 6 := by linarith [abs_nonneg (u k)]
    have hv_lo : (5 / 6 : ℝ) ≤ v k := by have := (abs_le.mp hw_le).1; dsimp [w] at this; linarith
    set q : ℝ := Real.sqrt (v k); set h : ℝ := q - 1
    have hq_sq : q ^ 2 = v k := Real.sq_sqrt (by linarith)
    have hq_gt : (9 / 10 : ℝ) < q := Real.lt_sqrt_of_sq_lt (by linarith)
    have hh_gt : (19 / 10 : ℝ) < h + 2 := by dsimp [h]; linarith
    have hw_eq : w k = h * (h + 2) := by dsimp [w, h]; rw [← hq_sq]; ring
    have hh_abs_le : |h| ≤ (10 / 19) * |w k| := by
      have hmul : (19 / 10) * |h| ≤ |w k| := by
        rw [hw_eq, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < h + 2), mul_comm (19 / 10 : ℝ) |h|]
        exact mul_le_mul_of_nonneg_left hh_gt.le (abs_nonneg h)
      linarith
    have hh_bound : |h| ≤ 1 / 11 := by linarith
    have hh_sq_rel : |h ^ 2 + h - 1| ≤ 11 / 10 := by
      have := abs_le.mp hh_bound; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    set R : ℝ := (36 * u k * h - 16 * h ^ 2 * (h ^ 2 + h - 1)) / (27 * v k)
    have hh1 : h + 1 ≠ 0 := by linarith
    have hs_next : s (k + 1) = s k * ((h - 1) / (h + 1)) ^ 2 := by
      dsimp [s]; rw [hx1_succ k]
      change (x k 1 * (1 - 2 / q)) ^ 2 = _; rw [show q = h + 1 by dsimp [h]; ring]
      field_simp [hh1]; ring
    have hs_eq : s k = 8 / 9 + u k + (4 / 3) * w k := by dsimp [u]; ring
    have hv_eq : v k = (h + 1) ^ 2 := by dsimp [h]; rw [← hq_sq]; ring
    have hw_n : w (k + 1) = w k / 9 + (s (k + 1) - 8 / 9) := by dsimp [w]; rw [hv_succ k]; ring
    have hu_next : u (k + 1) = -(1 / 3) * u k + R := by
      dsimp [u, R]; rw [hw_n, hs_next, hs_eq, hw_eq, hv_eq]; field_simp [hh1]; ring
    have hw_next : w (k + 1) = u k - (1 / 3) * w k - 3 * R := by
      dsimp [R]; rw [hw_n, hs_next, hs_eq, hw_eq, hv_eq]; field_simp [hh1]; ring
    have hR_le : |R| ≤ (8 / 55) * |u k| + (32 / 855) * |w k| := by
      have h1 : |36 * u k * h| ≤ (36 / 11) * |u k| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 36)]
        calc _ ≤ 36 * |u k| * (1 / 11) :=
              mul_le_mul_of_nonneg_left hh_bound (mul_nonneg (by norm_num) (abs_nonneg _))
          _ = _ := by ring
      have h2 : |16 * h ^ 2 * (h ^ 2 + h - 1)| ≤ (16 / 19) * |w k| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_pow, sq |h|]
        calc _ ≤ 16 * ((1 / 11) * ((10 / 19) * |w k|)) * (11 / 10) := by gcongr
          _ = _ := by ring
      dsimp [R]; rw [abs_div, abs_of_pos (by linarith : 0 < 27 * v k)]
      calc _ ≤ ((36 / 11) * |u k| + (16 / 19) * |w k|) / (45 / 2) :=
            div_le_div₀ (by positivity) ((abs_sub _ _).trans (add_le_add h1 h2)) (by norm_num)
              (by linarith)
        _ = _ := by ring
    have hu_tri : |u (k + 1)| ≤ (1 / 3) * |u k| + |R| := by
      rw [hu_next]; refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    have hw_tri : |w (k + 1)| ≤ |u k| + (1 / 3) * |w k| + 3 * |R| := by
      rw [hw_next]; refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans_eq ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith [abs_nonneg (u k), abs_nonneg (w k)]
  have hphi_geom : ∀ m : ℕ, 6 * |u (m + 2)| + |w (m + 2)| ≤ (3 / 4 : ℝ) ^ m * (1 / 6) := fun m ↦ by
    induction m with
    | zero => simpa using hphi2
    | succ m ih =>
      have hm_le := ih.trans
        (mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))
      calc 6 * |u (m + 1 + 2)| + |w (m + 1 + 2)|
          = 6 * |u ((m + 2) + 1)| + |w ((m + 2) + 1)| := by ring_nf
        _ ≤ (3 / 4) * (6 * |u (m + 2)| + |w (m + 2)|) := hcontract (m + 2) hm_le
        _ ≤ (3 / 4) * ((3 / 4 : ℝ) ^ m * (1 / 6)) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (3 / 4 : ℝ) ^ (m + 1) * (1 / 6) := by rw [pow_succ']; ring
  have hpow_lim : Filter.Tendsto (fun m : ℕ ↦ (3 / 4 : ℝ) ^ m * (1 / 6)) Filter.atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const (1 / 6 : ℝ)
  have hphi_lim : Filter.Tendsto (fun k ↦ 6 * |u k| + |w k|) Filter.atTop (nhds 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 2]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_lim
      (fun m ↦ add_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (abs_nonneg _))
      (fun m ↦ by simpa [add_comm] using hphi_geom m)
  have hw_lim : Filter.Tendsto w Filter.atTop (nhds 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hphi_lim (fun k ↦ abs_nonneg _) fun k ↦ by
        change |w k| ≤ 6 * |u k| + |w k|; linarith [abs_nonneg (u k)])
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa using hphi_lim.const_mul (1 / 6 : ℝ))
      (fun k ↦ abs_nonneg _) fun k ↦ by
        change |u k| ≤ 6⁻¹ * (6 * |u k| + |w k|); linarith [abs_nonneg (w k)])
  have hs_lim : Filter.Tendsto s Filter.atTop (nhds (8 / 9)) := by
    have heq : s = fun k ↦ 8 / 9 + u k + (4 / 3) * w k := funext fun k ↦ by dsimp [u]; ring
    rw [heq]; simpa using (tendsto_const_nhds.add hu_lim).add (hw_lim.const_mul (4 / 3))
  have hsqrt_89 : Real.sqrt (8 / 9) = Real.sqrt 8 / 3 := by
    rw [Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hg1_lim : Filter.Tendsto (fun k ↦ |quadGrad Q xStar (x k) 1|)
      Filter.atTop (nhds (Real.sqrt 8 / 3)) :=
    hsqrt_89 ▸ Filter.Tendsto.congr
      (fun k ↦ by dsimp [s]; rw [hg_one k, Real.sqrt_sq_eq_abs])
      (Real.continuous_sqrt.continuousAt.tendsto.comp hs_lim)
  have hf_lim : Filter.Tendsto (fun k ↦ quadObj Q xStar (x k)) Filter.atTop (nhds (4 / 9)) := by
    have heq : ∀ k, quadObj Q xStar (x k) = (1 / 2 : ℝ) * s k := fun k ↦ by
      rw [quadObj_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp [Q, xStar, s, hx0_zero k, sq]
    simp_rw [heq]; have ht := hs_lim.const_mul (1 / 2 : ℝ)
    rwa [show (1 / 2 : ℝ) * (8 / 9) = 4 / 9 by norm_num] at ht
  have hfix : IsFixedPoint Q xStar x xBarLim := by
    rw [isFixedPoint_iff]
    have hxbar_val : quadObj Q xStar xBarLim = 4 / 9 := by
      rw [quadObj_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp only [xStar, sub_zero, Q, toLpLin_apply, one_mulVec, star_trivial, dotProduct,
        Fin.sum_univ_two, xBarLim, gBarLim, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_mul, zero_add]
      nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
    rwa [hxbar_val]
  have hxbar_ne : xBarLim ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0; simp [xBarLim, gBarLim] at h1
  have hsum_lt : ∑ i : Fin 2, gBarLim i < 2 * Real.sqrt 8 / 3 := by
    have hpos : (0 : ℝ) < Real.sqrt 8 / 3 := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
    simp only [gBarLim, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
    linarith
  have hformula : 2 * Real.sqrt 8 / 3 = (2 : ℝ) * (2 : ℝ) * Real.sqrt (1 - 1 / 9) / 2 := by
    rw [show (1 : ℝ) - 1 / 9 = 8 / 9 by norm_num, hsqrt_89]; ring
  have hall_xBar : ∀ xBar : EuclideanSpace ℝ (Fin 2), quadObj Q xStar xBar = 4 / 9 →
      ∑ i : Fin 2, |quadGrad Q xStar xBar i| ≤ 4 / 3 ∧ (4 / 3 : ℝ) < 2 * Real.sqrt 8 / 3 := by
    intro xBar hxBar
    rw [quadObj_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hxBar
    simp only [Q, xStar, sub_zero, toLpLin_apply, one_mulVec, star_trivial, dotProduct,
      Fin.sum_univ_two] at hxBar
    have hsq_sum : (xBar 0) ^ 2 + (xBar 1) ^ 2 = 8 / 9 := by nlinarith
    have hl1_sq : (|xBar 0| + |xBar 1|) ^ 2 ≤ (4 / 3 : ℝ) ^ 2 := by
      have hcs : (|xBar 0| + |xBar 1|) ^ 2 ≤ 2 * (|xBar 0| ^ 2 + |xBar 1| ^ 2) := by
        nlinarith [sq_nonneg (|xBar 0| - |xBar 1|)]
      rw [sq_abs, sq_abs, hsq_sum] at hcs; linarith
    have hl1 : ∑ i : Fin 2, |quadGrad Q xStar xBar i| ≤ 4 / 3 := by
      simp only [Q, xStar, quadGrad_apply, WithLp.ofLp_zero, sub_zero, one_mulVec, Fin.sum_univ_two]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hl1_sq
    have h43_lt : (4 / 3 : ℝ) < 2 * Real.sqrt 8 / 3 := lt_of_pow_lt_pow_left₀ 2 (by positivity) <|
      calc (4 / 3 : ℝ) ^ 2 = 16 / 9 := by norm_num
        _ < 4 * 8 / 9 := by norm_num
        _ = 4 * Real.sqrt 8 ^ 2 / 9 := by rw [Real.sq_sqrt (by norm_num)]
        _ = (2 * Real.sqrt 8 / 3) ^ 2 := by ring
    exact ⟨hl1, h43_lt⟩
  exact ⟨Matrix.PosDef.one, eigMin_one, hg_zero, hg1_lim, hfix, hxbar_ne,
    hsum_lt, hformula, hall_xBar⟩

/-- Joint non-vacuity witness for `thm_fixed_pt_bullet2_of_limit` on `d = 1`, `Q = 1`,
`x_* = 0`, `x_0 = 1`, `α = 5/2`, `β₂ = 0`, `φ = 0`, and `δ_k ≡ 3/4`: iterates satisfy
`x_k = (-1)^k`, `f(x_k) = 1/2`, `|g_k^(0)| = 1 → 1`, and `Bnd = 1 > 0`. -/
theorem thm_fixed_pt_bullet2_nonvacuity_witness :
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let x0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    let delta : ℕ → ℝ := fun _ ↦ 3 / 4
    let x := adamNoMomIter (quadGrad Q xStar) (5 / 2) 0 0 delta x0
    Q.PosDef ∧ x0 ≠ xStar ∧ IsFixedPoint Q xStar x x0 ∧
      (3 / 4 : ℝ) < (5 / 2) * eigMin (Matrix.PosDef.one : Q.PosDef) /
        (2 * Finset.univ.sup' Finset.univ_nonempty fun j ↦ max |quadGrad Q xStar x0 j| 0) ∧
      ∃ xBar' : EuclideanSpace ℝ (Fin 1),
        xBar' ≠ xStar ∧ IsFixedPoint Q xStar x xBar' ∧ quadGrad Q xStar xBar' ≠ 0 ∧
        (1 : ℝ) ≤ infNorm (quadGrad Q xStar xBar') := by
  intro Q xStar x0 delta x
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hx0_ne : x0 ≠ xStar := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [x0, xStar] at h0
  have hg_val : ∀ (u : EuclideanSpace ℝ (Fin 1)) (i : Fin 1), quadGrad Q xStar u i = u i :=
    fun u i ↦ by simp [Q, xStar, quadGrad_apply, one_mulVec]
  have hx_eq : ∀ k : ℕ, x k 0 = (-1 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => dsimp [x]; rw [adamNoMomIter_zero]; simp [x0]
    | succ k ih =>
      have hv_eq : adamPaperV (quadGrad Q xStar) (5 / 2) 0 0 0 delta x0 k 0 = 1 := by
        rw [adamPaperV_eq_sum, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul,
          Finset.sum_eq_zero (fun l hl ↦ by
            have hlt : 0 < k - l := Nat.sub_pos_of_lt (Finset.mem_range.mp hl)
            rw [zero_pow hlt.ne', zero_mul]), zero_add]
        change (quadGrad Q xStar (x k) 0) ^ 2 = 1
        rw [hg_val, ih, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      have hden_eq : adamPaperV (quadGrad Q xStar) (5 / 2) 0 0 0 delta x0 k 0 +
          max ((quadGrad Q xStar x0 0) ^ 2) ((0 : ℝ) ^ 2) * (delta k) ^ 2 = (5 / 4 : ℝ) ^ 2 := by
        rw [hv_eq]; simp [hg_val, x0, delta]; norm_num
      dsimp [x] at ih ⊢
      rw [adamNoMomIter_succ, hg_val, hden_eq, Real.sqrt_sq (by norm_num)]
      change x k 0 - (5 / 2 : ℝ) * x k 0 / (5 / 4 : ℝ) = (-1 : ℝ) ^ (k + 1)
      rw [ih, pow_succ']; ring
  have hobj_eq : ∀ u : EuclideanSpace ℝ (Fin 1), quadObj Q xStar u = (1 / 2 : ℝ) * (u 0) ^ 2 :=
    fun u ↦ by
      rw [quadObj_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp [Q, xStar, dotProduct, sq]
  have hfix : IsFixedPoint Q xStar x x0 := by
    rw [isFixedPoint_iff]
    have hx_obj : ∀ k : ℕ, quadObj Q xStar (x k) = 1 / 2 := fun k ↦ by
      rw [hobj_eq, hx_eq k, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow, mul_one]
    have hx0_obj : quadObj Q xStar x0 = 1 / 2 := by rw [hobj_eq]; simp [x0]
    simp_rw [hx_obj, hx0_obj]; exact tendsto_const_nhds
  have hglim : ∀ i : Fin 1, Filter.Tendsto
      (fun k ↦ |quadGrad Q xStar (x k) i|) Filter.atTop (nhds (1 : ℝ)) := fun i ↦ by
    fin_cases i
    refine Filter.Tendsto.congr (fun k ↦ ?_) tendsto_const_nhds
    symm; change |quadGrad Q xStar (x k) 0| = 1
    rw [hg_val, hx_eq k, abs_pow, abs_neg, abs_one, one_pow]
  have hR : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ max |quadGrad Q xStar x0 j| 0) = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by fin_cases j; simp [hg_val, x0])
      (by simp [hg_val, x0])
  have hδ_lt : (3 / 4 : ℝ) < (5 / 2) * eigMin hQ /
      (2 * Finset.univ.sup' Finset.univ_nonempty fun j ↦ max |quadGrad Q xStar x0 j| 0) := by
    rw [eigMin_one, hR]; norm_num
  obtain ⟨_, _, _, xBar', hxBar'_ne, hfix', hg'_ne, _, hinf_ge⟩ :=
    thm_fixed_pt_bullet2_of_limit hQ (by norm_num) ⟨le_rfl, zero_lt_one⟩ le_rfl
      (fun _ ↦ by norm_num) tendsto_const_nhds hfix hx0_ne hglim hδ_lt
  have hBnd_eq : Real.sqrt ((1 - (0 : ℝ)) *
      (((5 / 2 : ℝ) * eigMin hQ) ^ 2 / 4 -
        (Finset.univ.sup' Finset.univ_nonempty fun j ↦ max |quadGrad Q xStar x0 j| 0) ^ 2 *
          (3 / 4 : ℝ) ^ 2)) = 1 := by
    rw [eigMin_one, hR]; norm_num
  rw [hBnd_eq] at hinf_ge
  exact ⟨hQ, hx0_ne, hfix, hδ_lt, xBar', hxBar'_ne, hfix', hg'_ne, hinf_ge⟩

end Counterexamples

end Papers.arxiv_2402_07114
