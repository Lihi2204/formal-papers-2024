module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Qian, Beibei Zhang, "Gradient bounds
   and Liouville property for a class of hypoelliptic diffusion via coupling", arXiv:2411.13788,
   https://arxiv.org/abs/2411.13788, DOI: https://doi.org/10.1515/forum-2023-0413. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13788.Calculus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Bakry–Émery Type Estimates for Hypoelliptic Kolmogorov Diffusions

Section 2 of Bin Qian and Beibei Zhang, *Gradient bounds and Liouville property for a class of
hypoelliptic diffusion via coupling* (`arXiv:2411.13788`,
`main.tex`, lines 146–447):

- Directional Bakry–Émery identity and inequality (`directional_bakryEmery_eq`,
  `directional_bakryEmery_le`, `\eqref{BEM-3}`), $L^1$ norm bound (`bakryEmery_norm_l1`), and
  $L^q$ estimates (`remark_2_6_bakryEmery_lq`, Remark 2.6(2)).
- Quadratic Bakry–Émery estimates for general $r \ge 1$ (`proposition_2_5_bakryEmery`,
  `remark_2_6_bakryEmery_lipschitz`, `\eqref{BE-3}`) and $r = 1$
  (`proposition_2_1_bakryEmery_r1`, `remark_2_2_bakryEmery_r1_lipschitz`,
  `corollary_2_3_bakryEmery_r1_right`, `corollary_2_3_bakryEmery_r1_reverse`).
- Right and reverse Bakry–Émery estimates (`corollary_2_7_bakryEmery_right`,
  `corollary_2_7_bakryEmery_reverse`, `\eqref{zero-3}`, `\eqref{zero-t-3}`).
- Glaeser's inequality (`glaeser_inequality`) for nonnegative $C^2$ functions with bounded
  second derivative.
- Logarithmic Bakry–Émery estimates (`proposition_2_9_bakryEmery_log_ennreal`,
  `proposition_2_9_bakryEmery_log`, `proposition_2_9_bakryEmery_log_of_bounded_second_deriv`,
  `proposition_2_9_bakryEmery_log_of_pos_lower_bound`, `\eqref{BEln-3}`) and their right and
  reverse specializations (`corollary_2_10_bakryEmery_log_right*`,
  `corollary_2_10_bakryEmery_log_reverse*`, `\eqref{zero2-3}` and repaired `\eqref{zero-t2-3}`).

## Formalization Notes

- **Erratum 2 (`\eqref{zero-t2-3}`, line 438)**: The source prints
  $P_t f(x) \langle E(t) A E^*(t) \nabla P_t f(x), \nabla P_t f(x) \rangle \le
  2 P_t(f \Gamma(\ln f))(x)$ with $\nabla P_t f$ instead of $\nabla \ln P_t f$. The repaired
  inequality with $\nabla \ln P_t f$ is proved in `corollary_2_10_bakryEmery_log_reverse*`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Finset Topology Matrix
open scoped NNReal ENNReal ContDiff BigOperators InnerProductSpace

namespace Papers.arxiv_2411_13788

section BakryEmery

variable {r : ℕ} {m : Fin (r + 1) → ℕ}
  {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
  {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
  {t : ℝ} {f : KolmogorovSpace m → ℝ}

/-! ### 1. Private Helpers: Bounds, Integrability, Coefficients, and Log Gradients -/

private lemma inner_toEuclideanLin_transpose_right_be {ι₁ ι₂ : Type*} [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (M : Matrix ι₁ ι₂ ℝ)
    (x : EuclideanSpace ℝ ι₂) (y : EuclideanSpace ℝ ι₁) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply]
  change dotProduct y.ofLp (M.mulVec x.ofLp) = dotProduct (Mᵀ.mulVec y.ofLp) x.ofLp
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma continuous_blockGrad_sum (B : ∀ k : Fin r,
    Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ) (β : Fin (r + 1) → ℝ)
    (hf : ContDiff ℝ 1 f) :
    Continuous (fun y : KolmogorovSpace m ↦ ∑ k : Fin (r + 1),
      β k • (kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlockGrad k f y)) := by
  have hcg : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ (KolmogorovSpace m)).symm.continuous.comp
      (hf.continuous_fderiv one_ne_zero)
  simp_rw [kolmogorovBlockGrad_apply]
  refine continuous_finsetSum Finset.univ fun k _ ↦ Continuous.const_smul ?_ (β k)
  exact (kolmogorovBlockProd B k).toEuclideanLin.continuous_of_finiteDimensional.comp
    ((kolmogorovBlock k).continuous.comp hcg)

private lemma exists_kolmogorovNormA0_sum_le (hA₀ : A₀.PosDef)
    (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ) (β : Fin (r + 1) → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (g : KolmogorovSpace m → ℝ) (y : KolmogorovSpace m),
      kolmogorovNormA0 A₀ (∑ k : Fin (r + 1), β k • (kolmogorovBlockProd B k).toEuclideanLin
        (kolmogorovBlockGrad k g y)) ≤ K * ‖fderiv ℝ g y‖ := by
  set σT := (posDefFactor hA₀)ᵀ.toEuclideanLin.toContinuousLinearMap
  set K₁ : ℝ := ∑ k : Fin (r + 1), |β k| *
    ‖(kolmogorovBlockProd B k).toEuclideanLin.toContinuousLinearMap‖ * ‖kolmogorovBlock (m := m) k‖
  have hK₁ : 0 ≤ K₁ := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨‖σT‖ * K₁, by positivity, fun g y ↦ ?_⟩
  have hsum : ‖∑ k : Fin (r + 1), β k • (kolmogorovBlockProd B k).toEuclideanLin
      (kolmogorovBlockGrad k g y)‖ ≤ K₁ * ‖fderiv ℝ g y‖ := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    set Lk := (kolmogorovBlockProd B k).toEuclideanLin.toContinuousLinearMap
    have hgn : ‖gradient g y‖ = ‖fderiv ℝ g y‖ := by rw [gradient, LinearIsometryEquiv.norm_map]
    rw [kolmogorovBlockGrad_apply]
    calc ‖β k • Lk (kolmogorovBlock k (gradient g y))‖
        = |β k| * ‖Lk (kolmogorovBlock k (gradient g y))‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |β k| * (‖Lk‖ * (‖kolmogorovBlock (m := m) k‖ * ‖gradient g y‖)) :=
          mul_le_mul_of_nonneg_left ((Lk.le_opNorm _).trans (mul_le_mul_of_nonneg_left
            ((kolmogorovBlock k).le_opNorm _) (norm_nonneg _))) (abs_nonneg _)
      _ = |β k| * ‖Lk‖ * ‖kolmogorovBlock (m := m) k‖ * ‖fderiv ℝ g y‖ := by rw [hgn]; ring
  rw [kolmogorovNormA0_eq_norm_posDefFactor hA₀]
  calc ‖σT _‖ ≤ ‖σT‖ * ‖∑ k : Fin (r + 1), β k • (kolmogorovBlockProd B k).toEuclideanLin
          (kolmogorovBlockGrad k g y)‖ := σT.le_opNorm _
    _ ≤ ‖σT‖ * (K₁ * ‖fderiv ℝ g y‖) := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = (‖σT‖ * K₁) * ‖fderiv ℝ g y‖ := by ring

private lemma integrable_kolmogorovNormA0_rpow (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (t : ℝ) (x : KolmogorovSpace m)
    (hf : ContDiff ℝ 1 f) {C : ℝ} {d : ℕ} (hC_nn : 0 ≤ C)
    (hb_df : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖ ^ d))
    (β : Fin (r + 1) → ℝ) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun y ↦ (kolmogorovNormA0 A₀ (∑ k : Fin (r + 1),
      β k • (kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlockGrad k f y))) ^ q)
      (kolmogorovMeasure A₀ B t x) := by
  obtain ⟨K, hK_nn, hK⟩ := exists_kolmogorovNormA0_sum_le hA₀ B β
  have hcont_g : Continuous (fun y ↦ kolmogorovNormA0 A₀ (∑ k : Fin (r + 1),
      β k • (kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlockGrad k f y))) := by
    simp_rw [kolmogorovNormA0_eq_norm_posDefFactor hA₀]
    exact continuous_norm.comp
      ((posDefFactor hA₀)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.comp
        (continuous_blockGrad_sum B β hf))
  set p : ℕ := Nat.ceil q
  set A_c : ℝ := K * C
  have hA_nn : 0 ≤ A_c := mul_nonneg hK_nn hC_nn
  refine integrable_kolmogorovMeasure_of_norm_bound hA₀ hB t x
    ((Real.continuous_rpow_const hq).comp hcont_g)
    (C := 1 + (2 * A_c) ^ p) (k := d * p) (by positivity) fun y ↦ ?_
  set u := kolmogorovNormA0 A₀ (∑ k : Fin (r + 1),
    β k • (kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlockGrad k f y))
  have hu_nn : 0 ≤ u := kolmogorovNormA0_nonneg A₀ _
  rw [abs_of_nonneg (Real.rpow_nonneg hu_nn q)]
  have hu_le : u ≤ A_c * (1 + ‖y‖ ^ d) := (hK f y).trans
    (by dsimp only [A_c]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hb_df y) hK_nn)
  have hu_rpow : u ^ q ≤ 1 + u ^ p := by
    rcases le_total u 1 with h1 | h1
    · linarith [Real.rpow_le_one hu_nn h1 hq, pow_nonneg hu_nn p]
    · rw [← Real.rpow_natCast]; linarith [Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil q)]
  have hpow_le : (1 + ‖y‖ ^ d) ^ p ≤ 2 ^ p * (1 + ‖y‖ ^ (d * p)) := by
    have hmax : 1 + ‖y‖ ^ d ≤ 2 * max 1 (‖y‖ ^ d) := by
      linarith [le_max_left (1 : ℝ) (‖y‖ ^ d), le_max_right (1 : ℝ) (‖y‖ ^ d)]
    calc (1 + ‖y‖ ^ d) ^ p ≤ (2 * max 1 (‖y‖ ^ d)) ^ p :=
          pow_le_pow_left₀ (by positivity) hmax p
      _ = 2 ^ p * (max 1 (‖y‖ ^ d)) ^ p := mul_pow _ _ _
      _ ≤ 2 ^ p * (1 + ‖y‖ ^ (d * p)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total 1 (‖y‖ ^ d) with h | h
          · rw [max_eq_right h, ← pow_mul]; linarith
          · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg y) (d * p)]
  have hup : u ^ p ≤ (2 * A_c) ^ p * (1 + ‖y‖ ^ (d * p)) := by
    calc u ^ p ≤ (A_c * (1 + ‖y‖ ^ d)) ^ p := pow_le_pow_left₀ hu_nn hu_le p
      _ = A_c ^ p * (1 + ‖y‖ ^ d) ^ p := mul_pow _ _ _
      _ ≤ A_c ^ p * (2 ^ p * (1 + ‖y‖ ^ (d * p))) :=
          mul_le_mul_of_nonneg_left hpow_le (pow_nonneg hA_nn p)
      _ = (2 * A_c) ^ p * (1 + ‖y‖ ^ (d * p)) := by rw [mul_pow]; ring
  nlinarith [pow_nonneg (norm_nonneg y) (d * p), pow_nonneg (mul_nonneg zero_le_two hA_nn) p]

private lemma sum_ite_zero_blockGrad (B : ∀ k : Fin r,
    Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ) (g : KolmogorovSpace m → ℝ)
    (z : KolmogorovSpace m) :
    (∑ k : Fin (r + 1), (if k = 0 then (1 : ℝ) else 0) •
        (kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlockGrad k g z)) =
      kolmogorovBlockGrad 0 g z := by
  rw [Finset.sum_eq_single (0 : Fin (r + 1))]
  · simp [kolmogorovBlockProd_zero]
  · intro k _ hk; simp only [hk, ↓reduceIte, zero_smul]
  · intro h0; exact absurd (Finset.mem_univ _) h0

private lemma sum_ite_zero_mul (t : ℝ) (k : Fin (r + 1)) :
    (∑ i : Fin ((k : ℕ) + 1),
      (if (⟨(k : ℕ) - (i : ℕ), by omega⟩ : Fin (r + 1)) = 0 then (1 : ℝ) else 0) *
        (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) =
      t ^ (k : ℕ) / ((k : ℕ).factorial : ℝ) := by
  rw [Finset.sum_eq_single (Fin.last (k : ℕ))]
  · have hz : (⟨(k : ℕ) - (Fin.last (k : ℕ) : ℕ), by omega⟩ : Fin (r + 1)) = 0 :=
      Fin.ext (by simp)
    rw [hz]; simp
  · intro i _ hi
    have hne : (⟨(k : ℕ) - (i : ℕ), by omega⟩ : Fin (r + 1)) ≠ 0 := fun h ↦
      hi (Fin.ext (by have hv := congrArg Fin.val h; simp at hv ⊢; omega))
    simp only [hne, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_neg_pow_div_factorial_mul (t : ℝ) (k : Fin (r + 1)) :
    (∑ i : Fin ((k : ℕ) + 1),
      ((-t) ^ ((k : ℕ) - (i : ℕ)) / (((k : ℕ) - (i : ℕ)).factorial : ℝ)) *
        (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) =
      if k = 0 then 1 else 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp; rfl
  · simp only [hk0, ↓reduceIte]
    set n : ℕ := (k : ℕ)
    have hn : n ≠ 0 := fun h ↦ hk0 (Fin.ext h)
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : ℝ) ≠ 0)
    rw [mul_zero, Fin.sum_univ_eq_sum_range
      (fun i : ℕ ↦ ((-t) ^ (n - i) / ((n - i).factorial : ℝ)) * (t ^ i / (i.factorial : ℝ))),
      Finset.mul_sum]
    have hterm : ∑ i ∈ Finset.range (n + 1), (n.factorial : ℝ) *
          (((-t) ^ (n - i) / ((n - i).factorial : ℝ)) * (t ^ i / (i.factorial : ℝ))) =
        ∑ i ∈ Finset.range (n + 1), t ^ i * (-t) ^ (n - i) * (n.choose i : ℝ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hch : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) =
          (n.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      have h1 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have h2 : ((n - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
      rw [← hch]; field_simp
    rw [hterm, ← add_pow, add_neg_cancel, zero_pow hn]

private lemma kolmogorovBlockGrad_log_comp (k : Fin (r + 1)) {g : KolmogorovSpace m → ℝ}
    {z : KolmogorovSpace m} (hg : DifferentiableAt ℝ g z) (hg_pos : 0 < g z) :
    kolmogorovBlockGrad k (fun y ↦ Real.log (g y)) z = (g z)⁻¹ • kolmogorovBlockGrad k g z := by
  have hlog : HasFDerivAt (fun y ↦ Real.log (g y)) ((g z)⁻¹ • fderiv ℝ g z) z :=
    (Real.hasDerivAt_log hg_pos.ne').comp_hasFDerivAt z hg.hasFDerivAt
  rw [kolmogorovBlockGrad_apply, gradient, hlog.fderiv, map_smul, ← gradient, map_smul,
    ← kolmogorovBlockGrad_apply]

/-! ### 2. Directional Bakry–Émery (`\eqref{BEM-3}`), $L^1$, and $L^q$ (`Remark 2.6(2)`) -/

/-- Exact directional synchronous-coupling Bakry–Émery identity for $t \ge 0$ and $C^1$ functions
with polynomial value and derivative growth. -/
theorem directional_bakryEmery_eq (hA₀ : A₀.PosDef) (hB : ∀ k : Fin r, (B k).rank = m k.succ)
    (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f) {C : ℝ} {d : ℕ} (hC_nn : 0 ≤ C)
    (hb_f : ∀ y, |f y| ≤ C * (1 + ‖y‖ ^ d)) (hb_df : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖ ^ d))
    (α : Fin (r + 1) → ℝ) (x : KolmogorovSpace m) (v : EuclideanSpace ℝ (Fin (m 0))) :
    ⟪∑ k : Fin (r + 1), α k • (kolmogorovBlockProd B k).toEuclideanLin
          (kolmogorovBlockGrad k (kolmogorovSemigroup A₀ B t f) x), v⟫_ℝ =
      kolmogorovSemigroup A₀ B t
        (fun y ↦ ⟪∑ k : Fin (r + 1),
          (∑ i : Fin ((k : ℕ) + 1),
            α ⟨(k : ℕ) - (i : ℕ), by omega⟩ * (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) •
            (kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlockGrad k f y), v⟫_ℝ) x := by
  simp_rw [kolmogorovBlockGrad_apply]
  calc ⟪∑ k : Fin (r + 1), α k • (kolmogorovBlockProd B k).toEuclideanLin
          (kolmogorovBlock k (gradient (kolmogorovSemigroup A₀ B t f) x)), v⟫_ℝ
      = ⟪gradient (kolmogorovSemigroup A₀ B t f) x, kolmogorovCouplingDir B α v⟫_ℝ :=
        (inner_kolmogorovCouplingDir B _ α v).symm
    _ = kolmogorovSemigroup A₀ B t (fun y ↦ ⟪gradient f y,
          (kolmogorovExp B (-t)).toEuclideanLin (kolmogorovCouplingDir B α v)⟫_ℝ) x :=
        inner_gradient_kolmogorovSemigroup_comm hA₀ hB ht hf hC_nn hb_f hb_df x _
    _ = _ := by simp_rw [kolmogorovExp_neg_kolmogorovCouplingDir, inner_kolmogorovCouplingDir]

/-- Directional Bakry–Émery inequality (`\eqref{BEM-3}`, `main.tex` line 313). -/
theorem directional_bakryEmery_le (hA₀ : A₀.PosDef) (hB : ∀ k : Fin r, (B k).rank = m k.succ)
    (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f) {C : ℝ} {d : ℕ} (hC_nn : 0 ≤ C)
    (hb_f : ∀ y, |f y| ≤ C * (1 + ‖y‖ ^ d)) (hb_df : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖ ^ d))
    (α : Fin (r + 1) → ℝ) (x : KolmogorovSpace m) (v : EuclideanSpace ℝ (Fin (m 0))) :
    |⟪∑ k : Fin (r + 1), α k • (kolmogorovBlockProd B k).toEuclideanLin
          (kolmogorovBlockGrad k (kolmogorovSemigroup A₀ B t f) x), v⟫_ℝ| ≤
      kolmogorovSemigroup A₀ B t
        (fun y ↦ |⟪∑ k : Fin (r + 1),
          (∑ i : Fin ((k : ℕ) + 1),
            α ⟨(k : ℕ) - (i : ℕ), by omega⟩ * (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) •
            (kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlockGrad k f y), v⟫_ℝ|) x := by
  rw [directional_bakryEmery_eq hA₀ hB ht hf hC_nn hb_f hb_df α x v,
    kolmogorovSemigroup_apply, kolmogorovSemigroup_apply]
  exact abs_integral_le_integral_abs

/-- $L^1$ Bakry–Émery seminorm inequality $\|w\|_{A_0} \le P_t(\|G\|_{A_0})(x)$ derived from
`\eqref{BEM-3}` by testing against $v = A_0 w$. -/
theorem bakryEmery_norm_l1 (hA₀ : A₀.PosDef) (hB : ∀ k : Fin r, (B k).rank = m k.succ)
    (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f) {C : ℝ} {d : ℕ} (hC_nn : 0 ≤ C)
    (hb_f : ∀ y, |f y| ≤ C * (1 + ‖y‖ ^ d)) (hb_df : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖ ^ d))
    (α : Fin (r + 1) → ℝ) (x : KolmogorovSpace m) :
    kolmogorovNormA0 A₀ (∑ k : Fin (r + 1), α k • (kolmogorovBlockProd B k).toEuclideanLin
        (kolmogorovBlockGrad k (kolmogorovSemigroup A₀ B t f) x)) ≤
      kolmogorovSemigroup A₀ B t (fun y ↦ kolmogorovNormA0 A₀
        (∑ k : Fin (r + 1),
          (∑ i : Fin ((k : ℕ) + 1),
            α ⟨(k : ℕ) - (i : ℕ), by omega⟩ * (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) •
            (kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlockGrad k f y))) x := by
  set W := ∑ k : Fin (r + 1), α k • (kolmogorovBlockProd B k).toEuclideanLin
    (kolmogorovBlockGrad k (kolmogorovSemigroup A₀ B t f) x)
  set β : Fin (r + 1) → ℝ := fun k ↦ ∑ i : Fin ((k : ℕ) + 1),
    α ⟨(k : ℕ) - (i : ℕ), by omega⟩ * (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))
  set G : KolmogorovSpace m → EuclideanSpace ℝ (Fin (m 0)) := fun y ↦
    ∑ k : Fin (r + 1), β k • (kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlockGrad k f y)
  have hcs (y : KolmogorovSpace m) :
      |⟪G y, A₀.toEuclideanLin W⟫_ℝ| ≤ kolmogorovNormA0 A₀ W * kolmogorovNormA0 A₀ (G y) := by
    have hfac : ⟪G y, A₀.toEuclideanLin W⟫_ℝ =
        ⟪(posDefFactor hA₀)ᵀ.toEuclideanLin (G y), (posDefFactor hA₀)ᵀ.toEuclideanLin W⟫_ℝ := by
      conv_lhs => rw [← posDefFactor_mul_transpose hA₀]
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply,
        real_inner_comm, inner_toEuclideanLin_transpose_right_be, real_inner_comm]
    rw [hfac, kolmogorovNormA0_eq_norm_posDefFactor hA₀,
      kolmogorovNormA0_eq_norm_posDefFactor hA₀, mul_comm]
    exact abs_real_inner_le_norm _ _
  have hint_G : Integrable (fun y ↦ kolmogorovNormA0 A₀ (G y)) (kolmogorovMeasure A₀ B t x) := by
    simpa only [Real.rpow_one] using
      integrable_kolmogorovNormA0_rpow hA₀ hB t x hf hC_nn hb_df β (q := 1) zero_le_one
  have hint_lhs : Integrable (fun y ↦ |⟪G y, A₀.toEuclideanLin W⟫_ℝ|)
      (kolmogorovMeasure A₀ B t x) :=
    (hint_G.const_mul (kolmogorovNormA0 A₀ W)).mono'
      (continuous_abs.comp ((continuous_blockGrad_sum B β hf).inner
        continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hcs y)
  have hW_lhs : |⟪W, A₀.toEuclideanLin W⟫_ℝ| = (kolmogorovNormA0 A₀ W) ^ 2 := by
    rw [real_inner_comm, ← kolmogorovNormA0Sq_apply,
      abs_of_nonneg (kolmogorovNormA0Sq_nonneg hA₀.posSemidef W),
      sq_kolmogorovNormA0 hA₀.posSemidef W]
  have hle_sq : (kolmogorovNormA0 A₀ W) ^ 2 ≤
      kolmogorovNormA0 A₀ W * kolmogorovSemigroup A₀ B t (fun y ↦ kolmogorovNormA0 A₀ (G y)) x :=
    calc (kolmogorovNormA0 A₀ W) ^ 2
        = |⟪W, A₀.toEuclideanLin W⟫_ℝ| := hW_lhs.symm
      _ ≤ kolmogorovSemigroup A₀ B t (fun y ↦ |⟪G y, A₀.toEuclideanLin W⟫_ℝ|) x :=
          directional_bakryEmery_le hA₀ hB ht hf hC_nn hb_f hb_df α x (A₀.toEuclideanLin W)
      _ ≤ kolmogorovSemigroup A₀ B t
            (fun y ↦ kolmogorovNormA0 A₀ W * kolmogorovNormA0 A₀ (G y)) x :=
          kolmogorovSemigroup_mono _ _ hint_lhs (hint_G.const_mul _) hcs
      _ = kolmogorovNormA0 A₀ W *
            kolmogorovSemigroup A₀ B t (fun y ↦ kolmogorovNormA0 A₀ (G y)) x :=
          kolmogorovSemigroup_const_mul _ _ _ _ _ _
  rcases eq_or_lt_of_le (kolmogorovNormA0_nonneg A₀ W) with h0 | hpos
  · rw [← h0]; exact kolmogorovSemigroup_nonneg _ _ fun _ ↦ kolmogorovNormA0_nonneg A₀ _
  · nlinarith

/-- **Remark 2.6(2)** (`main.tex`, line 324): $L^q$ Bakry–Émery estimate for any $q \ge 1$ and
any $C^1$ function with polynomial value and derivative growth. -/
theorem remark_2_6_bakryEmery_lq (hA₀ : A₀.PosDef) (hB : ∀ k : Fin r, (B k).rank = m k.succ)
    (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f) {C : ℝ} {d : ℕ} (hC_nn : 0 ≤ C)
    (hb_f : ∀ y, |f y| ≤ C * (1 + ‖y‖ ^ d)) (hb_df : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖ ^ d))
    (α : Fin (r + 1) → ℝ) {q : ℝ} (hq : 1 ≤ q) (x : KolmogorovSpace m) :
    (kolmogorovNormA0 A₀ (∑ k : Fin (r + 1), α k • (kolmogorovBlockProd B k).toEuclideanLin
        (kolmogorovBlockGrad k (kolmogorovSemigroup A₀ B t f) x))) ^ q ≤
      kolmogorovSemigroup A₀ B t (fun y ↦ (kolmogorovNormA0 A₀
        (∑ k : Fin (r + 1),
          (∑ i : Fin ((k : ℕ) + 1),
            α ⟨(k : ℕ) - (i : ℕ), by omega⟩ * (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) •
            (kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlockGrad k f y))) ^ q) x := by
  have := isProbabilityMeasure_kolmogorovMeasure hA₀ hB t x
  set β : Fin (r + 1) → ℝ := fun k ↦ ∑ i : Fin ((k : ℕ) + 1),
    α ⟨(k : ℕ) - (i : ℕ), by omega⟩ * (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))
  have hl1 := bakryEmery_norm_l1 hA₀ hB ht hf hC_nn hb_f hb_df α x
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hg_int := by
    simpa only [Real.rpow_one] using
      integrable_kolmogorovNormA0_rpow hA₀ hB t x hf hC_nn hb_df β (q := 1) zero_le_one
  have hgq_int := integrable_kolmogorovNormA0_rpow hA₀ hB t x hf hC_nn hb_df β hq0
  have hjensen := (convexOn_rpow hq).map_integral_le (Real.continuous_rpow_const hq0).continuousOn
    isClosed_Ici (ae_of_all _ fun _ ↦ kolmogorovNormA0_nonneg A₀ _) hg_int hgq_int
  rw [kolmogorovSemigroup_apply] at hl1 ⊢
  exact (Real.rpow_le_rpow (kolmogorovNormA0_nonneg A₀ _) hl1 hq0).trans hjensen

private lemma bakryEmery_sq_of_norm_bound (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f)
    {C : ℝ} {d : ℕ} (hC_nn : 0 ≤ C) (hb_f : ∀ y, |f y| ≤ C * (1 + ‖y‖ ^ d))
    (hb_df : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖ ^ d))
    (α : Fin (r + 1) → ℝ) (x : KolmogorovSpace m) :
    kolmogorovNormA0Sq A₀ (∑ k : Fin (r + 1), α k • (kolmogorovBlockProd B k).toEuclideanLin
        (kolmogorovBlockGrad k (kolmogorovSemigroup A₀ B t f) x)) ≤
      kolmogorovSemigroup A₀ B t (fun y ↦ kolmogorovNormA0Sq A₀
        (∑ k : Fin (r + 1),
          (∑ i : Fin ((k : ℕ) + 1),
            α ⟨(k : ℕ) - (i : ℕ), by omega⟩ * (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) •
            (kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlockGrad k f y))) x := by
  set β : Fin (r + 1) → ℝ := fun k ↦ ∑ i : Fin ((k : ℕ) + 1),
    α ⟨(k : ℕ) - (i : ℕ), by omega⟩ * (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))
  have hl1 := bakryEmery_norm_l1 hA₀ hB ht hf hC_nn hb_f hb_df α x
  have hg_int := by
    simpa only [Real.rpow_one] using
      integrable_kolmogorovNormA0_rpow hA₀ hB t x hf hC_nn hb_df β (q := 1) zero_le_one
  have hg2_int := by
    simpa only [Real.rpow_two] using
      integrable_kolmogorovNormA0_rpow hA₀ hB t x hf hC_nn hb_df β (q := 2) zero_le_two
  have hsq := (pow_le_pow_left₀ (kolmogorovNormA0_nonneg A₀ _) hl1 2).trans
    (sq_kolmogorovSemigroup_le hA₀ hB hg_int hg2_int)
  simpa only [sq_kolmogorovNormA0 hA₀.posSemidef] using hsq

/-! ### 3. Proposition 2.5, Remark 2.6(1), Section 2.1 ($r = 1$), and Corollary 2.7 -/

/-- **Proposition 2.5** (`prop-BE-3`, `\eqref{BE-3}`, `main.tex` lines 261–265): Bakry–Émery type
estimate for $f \in C^2$ with bounded second derivative and arbitrary weights
$\alpha : \mathrm{Fin}(r + 1) \to \mathbb{R}$ (generalizing the normalization $\alpha_1 = 1$). -/
theorem proposition_2_5_bakryEmery (hA₀ : A₀.PosDef) (hB : ∀ k : Fin r, (B k).rank = m k.succ)
    (ht : 0 ≤ t) (hf : ContDiff ℝ 2 f) {M : ℝ} (hb2 : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ M)
    (α : Fin (r + 1) → ℝ) (x : KolmogorovSpace m) :
    kolmogorovNormA0Sq A₀ (∑ k : Fin (r + 1), α k • (kolmogorovBlockProd B k).toEuclideanLin
        (kolmogorovBlockGrad k (kolmogorovSemigroup A₀ B t f) x)) ≤
      kolmogorovSemigroup A₀ B t (fun y ↦ kolmogorovNormA0Sq A₀
        (∑ k : Fin (r + 1),
          (∑ i : Fin ((k : ℕ) + 1),
            α ⟨(k : ℕ) - (i : ℕ), by omega⟩ * (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) •
            (kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlockGrad k f y))) x := by
  obtain ⟨C, hC_nn, hb_f, hb_df⟩ :=
    norm_bounds_of_bounded_second_deriv hf ((norm_nonneg _).trans (hb2 0)) hb2
  exact bakryEmery_sq_of_norm_bound hA₀ hB ht (hf.of_le one_le_two) hC_nn hb_f hb_df α x

/-- **Remark 2.6(1)** (`main.tex`, line 322): Bakry–Émery type estimate `\eqref{BE-3}` for
globally Lipschitz $C^1$ functions and arbitrary weights
$\alpha : \mathrm{Fin}(r + 1) \to \mathbb{R}$. -/
theorem remark_2_6_bakryEmery_lipschitz (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f)
    {K : ℝ≥0} (hlip : LipschitzWith K f) (α : Fin (r + 1) → ℝ) (x : KolmogorovSpace m) :
    kolmogorovNormA0Sq A₀ (∑ k : Fin (r + 1), α k • (kolmogorovBlockProd B k).toEuclideanLin
        (kolmogorovBlockGrad k (kolmogorovSemigroup A₀ B t f) x)) ≤
      kolmogorovSemigroup A₀ B t (fun y ↦ kolmogorovNormA0Sq A₀
        (∑ k : Fin (r + 1),
          (∑ i : Fin ((k : ℕ) + 1),
            α ⟨(k : ℕ) - (i : ℕ), by omega⟩ * (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) •
            (kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlockGrad k f y))) x := by
  obtain ⟨C, hC_nn, hb_f, hb_df⟩ := norm_bounds_of_lipschitzWith hlip
  exact bakryEmery_sq_of_norm_bound hA₀ hB ht hf hC_nn hb_f hb_df α x

/-- Single-block drift family for the $r = 1$ Kolmogorov system with matrix
$B_1 \in \mathbb{R}^{m_0 \times m_1}$. -/
def kolmogorovDriftSingle {m₀ m₁ : ℕ} (B₁ : Matrix (Fin m₀) (Fin m₁) ℝ) :
    ∀ k : Fin 1, Matrix (Fin (![m₀, m₁] k.castSucc)) (Fin (![m₀, m₁] k.succ)) ℝ
  | ⟨0, _⟩ => B₁

lemma kolmogorovDriftSingle_def {m₀ m₁ : ℕ} (B₁ : Matrix (Fin m₀) (Fin m₁) ℝ) :
    kolmogorovDriftSingle B₁ 0 = B₁ := by rfl

@[simp] lemma kolmogorovDriftSingle_zero {m₀ m₁ : ℕ} (B₁ : Matrix (Fin m₀) (Fin m₁) ℝ) :
    kolmogorovDriftSingle B₁ 0 = B₁ := by rfl

/-- First block gradient $\nabla^{(1)} f(x) \in \mathbb{R}^{m_0}$ on
`KolmogorovSpace ![m₀, m₁]` ($r = 1$). -/
noncomputable def kolmogorovPairGrad₁ {m₀ m₁ : ℕ} (f : KolmogorovSpace ![m₀, m₁] → ℝ)
    (x : KolmogorovSpace ![m₀, m₁]) : EuclideanSpace ℝ (Fin m₀) :=
  kolmogorovBlockGrad 0 f x

lemma kolmogorovPairGrad₁_def {m₀ m₁ : ℕ} (f : KolmogorovSpace ![m₀, m₁] → ℝ) :
    kolmogorovPairGrad₁ f = fun x ↦ kolmogorovBlockGrad 0 f x := by rfl

@[simp] lemma kolmogorovPairGrad₁_apply {m₀ m₁ : ℕ} (f : KolmogorovSpace ![m₀, m₁] → ℝ)
    (x : KolmogorovSpace ![m₀, m₁]) :
    kolmogorovPairGrad₁ f x = kolmogorovBlockGrad 0 f x := by rfl

/-- Second block gradient $\nabla^{(2)} f(x) \in \mathbb{R}^{m_1}$ on
`KolmogorovSpace ![m₀, m₁]` ($r = 1$). -/
noncomputable def kolmogorovPairGrad₂ {m₀ m₁ : ℕ} (f : KolmogorovSpace ![m₀, m₁] → ℝ)
    (x : KolmogorovSpace ![m₀, m₁]) : EuclideanSpace ℝ (Fin m₁) :=
  kolmogorovBlockGrad 1 f x

lemma kolmogorovPairGrad₂_def {m₀ m₁ : ℕ} (f : KolmogorovSpace ![m₀, m₁] → ℝ) :
    kolmogorovPairGrad₂ f = fun x ↦ kolmogorovBlockGrad 1 f x := by rfl

@[simp] lemma kolmogorovPairGrad₂_apply {m₀ m₁ : ℕ} (f : KolmogorovSpace ![m₀, m₁] → ℝ)
    (x : KolmogorovSpace ![m₀, m₁]) :
    kolmogorovPairGrad₂ f x = kolmogorovBlockGrad 1 f x := by rfl

private lemma r1_sum_lhs {m₀ m₁ : ℕ} (B₁ : Matrix (Fin m₀) (Fin m₁) ℝ)
    (g : KolmogorovSpace ![m₀, m₁] → ℝ) (α₂ : ℝ) (z : KolmogorovSpace ![m₀, m₁]) :
    (∑ k : Fin 2, (![(1 : ℝ), α₂] k) •
        (kolmogorovBlockProd (kolmogorovDriftSingle B₁) k).toEuclideanLin
          (kolmogorovBlockGrad k g z)) =
      kolmogorovPairGrad₁ g z + α₂ • B₁.toEuclideanLin (kolmogorovPairGrad₂ g z) := by
  have h0 : (![(1 : ℝ), α₂] 0) •
      (kolmogorovBlockProd (kolmogorovDriftSingle B₁) 0).toEuclideanLin
        (kolmogorovBlockGrad 0 g z) =
      (kolmogorovPairGrad₁ g z : EuclideanSpace ℝ (Fin (![m₀, m₁] 0))) := by
    rw [show (![(1 : ℝ), α₂] 0) = 1 from rfl, kolmogorovBlockProd_zero, one_smul]
    ext i
    change ((1 : Matrix (Fin (![m₀, m₁] 0)) (Fin (![m₀, m₁] 0)) ℝ).mulVec
      (kolmogorovBlockGrad 0 g z).ofLp) i = (kolmogorovPairGrad₁ g z).ofLp i
    rw [Matrix.one_mulVec]
    rfl
  have h1 : (![(1 : ℝ), α₂] 1) •
      (kolmogorovBlockProd (kolmogorovDriftSingle B₁) 1).toEuclideanLin
        (kolmogorovBlockGrad 1 g z) =
      (α₂ • B₁.toEuclideanLin (kolmogorovPairGrad₂ g z) :
        EuclideanSpace ℝ (Fin (![m₀, m₁] 0))) := by
    rw [show (![(1 : ℝ), α₂] 1) = α₂ from rfl, kolmogorovBlockProd_one,
      kolmogorovDriftSingle_zero]
    rfl
  rw [Fin.sum_univ_two, h0, h1]
  rfl

private lemma r1_sum_rhs {m₀ m₁ : ℕ} (B₁ : Matrix (Fin m₀) (Fin m₁) ℝ)
    (f : KolmogorovSpace ![m₀, m₁] → ℝ) (α₂ t : ℝ) (y : KolmogorovSpace ![m₀, m₁]) :
    (∑ k : Fin 2, (∑ i : Fin ((k : ℕ) + 1),
          (![(1 : ℝ), α₂] ⟨(k : ℕ) - (i : ℕ), by omega⟩) *
            (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) •
        (kolmogorovBlockProd (kolmogorovDriftSingle B₁) k).toEuclideanLin
          (kolmogorovBlockGrad k f y)) =
      kolmogorovPairGrad₁ f y + (α₂ + t) • B₁.toEuclideanLin (kolmogorovPairGrad₂ f y) := by
  have hc0 : (∑ i : Fin ((0 : Fin 2) + 1 : ℕ),
      (![(1 : ℝ), α₂] ⟨(0 : Fin 2) - (i : ℕ), by omega⟩) *
        (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) = 1 := by
    simp
  have hc1 : (∑ i : Fin ((1 : Fin 2) + 1 : ℕ),
      (![(1 : ℝ), α₂] ⟨(1 : Fin 2) - (i : ℕ), by omega⟩) *
        (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) = α₂ + t := by
    change (∑ i : Fin 2, (![(1 : ℝ), α₂] ⟨1 - (i : ℕ), by omega⟩) *
      (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) = α₂ + t
    rw [Fin.sum_univ_two]; simp
  have h0 : (∑ i : Fin ((0 : Fin 2) + 1 : ℕ),
        (![(1 : ℝ), α₂] ⟨(0 : Fin 2) - (i : ℕ), by omega⟩) *
          (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) •
      (kolmogorovBlockProd (kolmogorovDriftSingle B₁) 0).toEuclideanLin
        (kolmogorovBlockGrad 0 f y) =
      (kolmogorovPairGrad₁ f y : EuclideanSpace ℝ (Fin (![m₀, m₁] 0))) := by
    rw [hc0, kolmogorovBlockProd_zero, one_smul]
    ext i
    change ((1 : Matrix (Fin (![m₀, m₁] 0)) (Fin (![m₀, m₁] 0)) ℝ).mulVec
      (kolmogorovBlockGrad 0 f y).ofLp) i = (kolmogorovPairGrad₁ f y).ofLp i
    rw [Matrix.one_mulVec]
    rfl
  have h1 : (∑ i : Fin ((1 : Fin 2) + 1 : ℕ),
        (![(1 : ℝ), α₂] ⟨(1 : Fin 2) - (i : ℕ), by omega⟩) *
          (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) •
      (kolmogorovBlockProd (kolmogorovDriftSingle B₁) 1).toEuclideanLin
        (kolmogorovBlockGrad 1 f y) =
      ((α₂ + t) • B₁.toEuclideanLin (kolmogorovPairGrad₂ f y) :
        EuclideanSpace ℝ (Fin (![m₀, m₁] 0))) := by
    rw [hc1, kolmogorovBlockProd_one, kolmogorovDriftSingle_zero]
    rfl
  rw [Fin.sum_univ_two, h0, h1]
  rfl

/-- **Proposition 2.1** (`prop-BE`, `\eqref{BE}`, `main.tex` lines 163–167): Bakry–Émery type
estimate for $r = 1$ and $f \in C^2(\mathbb{R}^{m_0} \times \mathbb{R}^{m_1})$ with bounded second
derivative. -/
theorem proposition_2_1_bakryEmery_r1 {m₀ m₁ : ℕ}
    {A₀ : Matrix (Fin m₀) (Fin m₀) ℝ} (hA₀ : A₀.PosDef)
    {B₁ : Matrix (Fin m₀) (Fin m₁) ℝ} (hB₁ : B₁.rank = m₁) {t : ℝ} (ht : 0 ≤ t)
    {f : KolmogorovSpace ![m₀, m₁] → ℝ} (hf : ContDiff ℝ 2 f)
    {M : ℝ} (hb2 : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ M) (α₂ : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin m₀)) (x₂ : EuclideanSpace ℝ (Fin m₁)) :
    kolmogorovNormA0Sq A₀
        (kolmogorovPairGrad₁ (kolmogorovSemigroup A₀ (kolmogorovDriftSingle B₁) t f)
            (kolmogorovPair x₁ x₂) +
          α₂ • B₁.toEuclideanLin (kolmogorovPairGrad₂
            (kolmogorovSemigroup A₀ (kolmogorovDriftSingle B₁) t f) (kolmogorovPair x₁ x₂))) ≤
      kolmogorovSemigroup A₀ (kolmogorovDriftSingle B₁) t
        (fun y ↦ kolmogorovNormA0Sq A₀ (kolmogorovPairGrad₁ f y +
          (α₂ + t) • B₁.toEuclideanLin (kolmogorovPairGrad₂ f y)))
        (kolmogorovPair x₁ x₂) := by
  have hB : ∀ k : Fin 1, (kolmogorovDriftSingle B₁ k).rank = ![m₀, m₁] k.succ := fun k ↦ by
    fin_cases k; exact hB₁
  have h := proposition_2_5_bakryEmery (m := ![m₀, m₁]) (A₀ := A₀) hA₀ hB ht hf hb2 ![1, α₂]
    (kolmogorovPair x₁ x₂)
  have hlhs : kolmogorovNormA0Sq A₀ (∑ k : Fin 2, (![(1 : ℝ), α₂] k) •
        (kolmogorovBlockProd (kolmogorovDriftSingle B₁) k).toEuclideanLin
          (kolmogorovBlockGrad k (kolmogorovSemigroup A₀ (kolmogorovDriftSingle B₁) t f)
            (kolmogorovPair x₁ x₂))) =
      kolmogorovNormA0Sq A₀ (kolmogorovPairGrad₁
          (kolmogorovSemigroup A₀ (kolmogorovDriftSingle B₁) t f) (kolmogorovPair x₁ x₂) +
        α₂ • B₁.toEuclideanLin (kolmogorovPairGrad₂
          (kolmogorovSemigroup A₀ (kolmogorovDriftSingle B₁) t f) (kolmogorovPair x₁ x₂))) :=
    congrArg (kolmogorovNormA0Sq A₀) (r1_sum_lhs B₁ _ α₂ _)
  have hrhs : (fun y ↦ kolmogorovNormA0Sq A₀ (∑ k : Fin 2, (∑ i : Fin ((k : ℕ) + 1),
        (![(1 : ℝ), α₂] ⟨(k : ℕ) - (i : ℕ), by omega⟩) *
          (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) •
        (kolmogorovBlockProd (kolmogorovDriftSingle B₁) k).toEuclideanLin
          (kolmogorovBlockGrad k f y))) =
      fun y ↦ kolmogorovNormA0Sq A₀ (kolmogorovPairGrad₁ f y +
        (α₂ + t) • B₁.toEuclideanLin (kolmogorovPairGrad₂ f y)) :=
    funext fun y ↦ congrArg (kolmogorovNormA0Sq A₀) (r1_sum_rhs B₁ f α₂ t y)
  exact hlhs ▸ hrhs ▸ h

/-- **Remark 2.2** (`main.tex`, lines 221–223): $r = 1$ Bakry–Émery estimate `\eqref{BE}` for
globally Lipschitz $C^1$ functions. -/
theorem remark_2_2_bakryEmery_r1_lipschitz {m₀ m₁ : ℕ}
    {A₀ : Matrix (Fin m₀) (Fin m₀) ℝ} (hA₀ : A₀.PosDef)
    {B₁ : Matrix (Fin m₀) (Fin m₁) ℝ} (hB₁ : B₁.rank = m₁) {t : ℝ} (ht : 0 ≤ t)
    {f : KolmogorovSpace ![m₀, m₁] → ℝ} (hf : ContDiff ℝ 1 f)
    {K : ℝ≥0} (hlip : LipschitzWith K f) (α₂ : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin m₀)) (x₂ : EuclideanSpace ℝ (Fin m₁)) :
    kolmogorovNormA0Sq A₀
        (kolmogorovPairGrad₁ (kolmogorovSemigroup A₀ (kolmogorovDriftSingle B₁) t f)
            (kolmogorovPair x₁ x₂) +
          α₂ • B₁.toEuclideanLin (kolmogorovPairGrad₂
            (kolmogorovSemigroup A₀ (kolmogorovDriftSingle B₁) t f) (kolmogorovPair x₁ x₂))) ≤
      kolmogorovSemigroup A₀ (kolmogorovDriftSingle B₁) t
        (fun y ↦ kolmogorovNormA0Sq A₀ (kolmogorovPairGrad₁ f y +
          (α₂ + t) • B₁.toEuclideanLin (kolmogorovPairGrad₂ f y)))
        (kolmogorovPair x₁ x₂) := by
  have hB : ∀ k : Fin 1, (kolmogorovDriftSingle B₁ k).rank = ![m₀, m₁] k.succ := fun k ↦ by
    fin_cases k; exact hB₁
  have h := remark_2_6_bakryEmery_lipschitz (m := ![m₀, m₁]) (A₀ := A₀) hA₀ hB ht hf hlip
    ![1, α₂] (kolmogorovPair x₁ x₂)
  have hlhs : kolmogorovNormA0Sq A₀ (∑ k : Fin 2, (![(1 : ℝ), α₂] k) •
        (kolmogorovBlockProd (kolmogorovDriftSingle B₁) k).toEuclideanLin
          (kolmogorovBlockGrad k (kolmogorovSemigroup A₀ (kolmogorovDriftSingle B₁) t f)
            (kolmogorovPair x₁ x₂))) =
      kolmogorovNormA0Sq A₀ (kolmogorovPairGrad₁
          (kolmogorovSemigroup A₀ (kolmogorovDriftSingle B₁) t f) (kolmogorovPair x₁ x₂) +
        α₂ • B₁.toEuclideanLin (kolmogorovPairGrad₂
          (kolmogorovSemigroup A₀ (kolmogorovDriftSingle B₁) t f) (kolmogorovPair x₁ x₂))) :=
    congrArg (kolmogorovNormA0Sq A₀) (r1_sum_lhs B₁ _ α₂ _)
  have hrhs : (fun y ↦ kolmogorovNormA0Sq A₀ (∑ k : Fin 2, (∑ i : Fin ((k : ℕ) + 1),
        (![(1 : ℝ), α₂] ⟨(k : ℕ) - (i : ℕ), by omega⟩) *
          (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) •
        (kolmogorovBlockProd (kolmogorovDriftSingle B₁) k).toEuclideanLin
          (kolmogorovBlockGrad k f y))) =
      fun y ↦ kolmogorovNormA0Sq A₀ (kolmogorovPairGrad₁ f y +
        (α₂ + t) • B₁.toEuclideanLin (kolmogorovPairGrad₂ f y)) :=
    funext fun y ↦ congrArg (kolmogorovNormA0Sq A₀) (r1_sum_rhs B₁ f α₂ t y)
  exact hlhs ▸ hrhs ▸ h

/-- **Corollary 2.3 (right inequality)** (`BE2-cor`, `\eqref{zero}`, `main.tex` line 228):
$2 \Gamma(P_t f)(x^{(1)}, x^{(2)}) \le P_t(\|\nabla^{(1)} f + t B_1 \nabla^{(2)} f\|_{A_0}^2)
(x^{(1)}, x^{(2)})$ for $r = 1$ and globally Lipschitz $C^1$ functions. -/
theorem corollary_2_3_bakryEmery_r1_right {m₀ m₁ : ℕ}
    {A₀ : Matrix (Fin m₀) (Fin m₀) ℝ} (hA₀ : A₀.PosDef)
    {B₁ : Matrix (Fin m₀) (Fin m₁) ℝ} (hB₁ : B₁.rank = m₁) {t : ℝ} (ht : 0 ≤ t)
    {f : KolmogorovSpace ![m₀, m₁] → ℝ} (hf : ContDiff ℝ 1 f)
    {K : ℝ≥0} (hlip : LipschitzWith K f)
    (x₁ : EuclideanSpace ℝ (Fin m₀)) (x₂ : EuclideanSpace ℝ (Fin m₁)) :
    2 * kolmogorovGamma A₀ (kolmogorovSemigroup A₀ (kolmogorovDriftSingle B₁) t f)
        (kolmogorovPair x₁ x₂) ≤
      kolmogorovSemigroup A₀ (kolmogorovDriftSingle B₁) t
        (fun y ↦ kolmogorovNormA0Sq A₀ (kolmogorovPairGrad₁ f y +
          t • B₁.toEuclideanLin (kolmogorovPairGrad₂ f y)))
        (kolmogorovPair x₁ x₂) := by
  have h := remark_2_2_bakryEmery_r1_lipschitz hA₀ hB₁ ht hf hlip 0 x₁ x₂
  have hgam : 2 * kolmogorovGamma (m := ![m₀, m₁]) A₀
      (kolmogorovSemigroup A₀ (kolmogorovDriftSingle B₁) t f) (kolmogorovPair x₁ x₂) =
      kolmogorovNormA0Sq A₀ (kolmogorovPairGrad₁
        (kolmogorovSemigroup A₀ (kolmogorovDriftSingle B₁) t f) (kolmogorovPair x₁ x₂)) := by
    rw [kolmogorovGamma_apply (m := ![m₀, m₁]) (A₀ := A₀)]
    have heq : kolmogorovNormA0Sq (m₀ := ![m₀, m₁] 0) A₀
        (kolmogorovBlockGrad 0 (kolmogorovSemigroup A₀ (kolmogorovDriftSingle B₁) t f)
          (kolmogorovPair x₁ x₂)) =
        kolmogorovNormA0Sq A₀ (kolmogorovPairGrad₁
          (kolmogorovSemigroup A₀ (kolmogorovDriftSingle B₁) t f) (kolmogorovPair x₁ x₂)) := rfl
    rw [heq]; ring
  rw [hgam]
  simpa only [zero_smul, add_zero, zero_add] using h

/-- **Corollary 2.3 (reverse inequality)** (`BE2-cor`, `\eqref{zero-t}`, `main.tex` line 232):
$\|\nabla^{(1)} P_t f - t B_1 \nabla^{(2)} P_t f\|_{A_0}^2(x^{(1)}, x^{(2)}) \le
2 P_t(\Gamma(f))(x^{(1)}, x^{(2)})$ for $r = 1$ and globally Lipschitz $C^1$ functions. -/
theorem corollary_2_3_bakryEmery_r1_reverse {m₀ m₁ : ℕ}
    {A₀ : Matrix (Fin m₀) (Fin m₀) ℝ} (hA₀ : A₀.PosDef)
    {B₁ : Matrix (Fin m₀) (Fin m₁) ℝ} (hB₁ : B₁.rank = m₁) {t : ℝ} (ht : 0 ≤ t)
    {f : KolmogorovSpace ![m₀, m₁] → ℝ} (hf : ContDiff ℝ 1 f)
    {K : ℝ≥0} (hlip : LipschitzWith K f)
    (x₁ : EuclideanSpace ℝ (Fin m₀)) (x₂ : EuclideanSpace ℝ (Fin m₁)) :
    kolmogorovNormA0Sq A₀
        (kolmogorovPairGrad₁ (kolmogorovSemigroup A₀ (kolmogorovDriftSingle B₁) t f)
            (kolmogorovPair x₁ x₂) -
          t • B₁.toEuclideanLin (kolmogorovPairGrad₂
            (kolmogorovSemigroup A₀ (kolmogorovDriftSingle B₁) t f) (kolmogorovPair x₁ x₂))) ≤
      2 * kolmogorovSemigroup A₀ (kolmogorovDriftSingle B₁) t (kolmogorovGamma A₀ f)
        (kolmogorovPair x₁ x₂) := by
  have h := remark_2_2_bakryEmery_r1_lipschitz hA₀ hB₁ ht hf hlip (-t) x₁ x₂
  simp only [neg_smul, ← sub_eq_add_neg, neg_add_cancel, zero_smul, add_zero] at h
  have hmul : 2 * kolmogorovSemigroup (m := ![m₀, m₁]) A₀ (kolmogorovDriftSingle B₁) t
      (kolmogorovGamma A₀ f) (kolmogorovPair x₁ x₂) =
      kolmogorovSemigroup (m := ![m₀, m₁]) A₀ (kolmogorovDriftSingle B₁) t
        (fun y ↦ 2 * kolmogorovGamma A₀ f y) (kolmogorovPair x₁ x₂) :=
    (kolmogorovSemigroup_const_mul (m := ![m₀, m₁]) A₀ (kolmogorovDriftSingle B₁) t 2
      (kolmogorovGamma A₀ f) (kolmogorovPair x₁ x₂)).symm
  rw [hmul]
  refine h.trans_eq (congrArg (fun g ↦ kolmogorovSemigroup (m := ![m₀, m₁]) A₀
    (kolmogorovDriftSingle B₁) t g (kolmogorovPair x₁ x₂)) (funext fun y ↦ ?_))
  rw [kolmogorovGamma_apply (m := ![m₀, m₁]) (A₀ := A₀)]
  have heq : kolmogorovNormA0Sq (m₀ := ![m₀, m₁] 0) A₀ (kolmogorovBlockGrad 0 f y) =
      kolmogorovNormA0Sq A₀ (kolmogorovPairGrad₁ f y) := rfl
  rw [heq]; ring

/-- **Corollary 2.7 (right inequality)** (`BE2-cor-3`, `\eqref{zero-3}`, `main.tex` line 332):
$2 \Gamma(P_t f)(x) \le P_t(\langle E(-t) A E^*(-t) \nabla f, \nabla f \rangle)(x)$ for globally
Lipschitz $C^1$ functions. -/
theorem corollary_2_7_bakryEmery_right (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f)
    {K : ℝ≥0} (hlip : LipschitzWith K f) (x : KolmogorovSpace m) :
    2 * kolmogorovGamma A₀ (kolmogorovSemigroup A₀ B t f) x ≤
      kolmogorovSemigroup A₀ B t
        (fun y ↦ ⟪(kolmogorovExp B (-t) * kolmogorovDiffMatrix A₀ *
          (kolmogorovExp B (-t))ᵀ).toEuclideanLin (gradient f y), gradient f y⟫_ℝ) x := by
  have h := remark_2_6_bakryEmery_lipschitz hA₀ hB ht hf hlip
    (fun k : Fin (r + 1) ↦ if k = 0 then (1 : ℝ) else 0) x
  rw [sum_ite_zero_blockGrad] at h
  rw [show 2 * kolmogorovGamma A₀ (kolmogorovSemigroup A₀ B t f) x =
    kolmogorovNormA0Sq A₀ (kolmogorovBlockGrad 0 (kolmogorovSemigroup A₀ B t f) x) by
    rw [kolmogorovGamma_apply]; ring]
  refine h.trans_eq ?_; congr 1; ext y
  simp_rw [sum_ite_zero_mul, kolmogorovBlockGrad_apply]
  exact (inner_kolmogorovExp_neg_diffMatrix_eq A₀ B t (gradient f y)).symm

/-- **Corollary 2.7 (reverse inequality)** (`BE2-cor-3`, `\eqref{zero-t-3}`, `main.tex` line 336):
$\langle E(t) A E^*(t) \nabla P_t f(x), \nabla P_t f(x) \rangle \le 2 P_t(\Gamma(f))(x)$ for
globally Lipschitz $C^1$ functions. -/
theorem corollary_2_7_bakryEmery_reverse (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f)
    {K : ℝ≥0} (hlip : LipschitzWith K f) (x : KolmogorovSpace m) :
    ⟪(kolmogorovExp B t * kolmogorovDiffMatrix A₀ *
        (kolmogorovExp B t)ᵀ).toEuclideanLin (gradient (kolmogorovSemigroup A₀ B t f) x),
      gradient (kolmogorovSemigroup A₀ B t f) x⟫_ℝ ≤
      2 * kolmogorovSemigroup A₀ B t (kolmogorovGamma A₀ f) x := by
  have h := remark_2_6_bakryEmery_lipschitz hA₀ hB ht hf hlip
    (fun k : Fin (r + 1) ↦ (-t) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) x
  rw [inner_kolmogorovExp_diffMatrix_eq, ← kolmogorovSemigroup_const_mul]
  simp_rw [← kolmogorovBlockGrad_apply]
  refine h.trans_eq ?_; congr 1; ext y
  simp_rw [sum_neg_pow_div_factorial_mul, sum_ite_zero_blockGrad]
  rw [kolmogorovGamma_apply]; ring

/-! ### 4. Glaeser's Inequality -/

/-- **Glaeser's inequality**: for any nonnegative $C^2$ function $f$ on a real Hilbert space with
bounded second derivative $\|D^2 f(y)\| \le M$, $\|\nabla f(x)\|^2 \le 2 M f(x)$. -/
theorem glaeser_inequality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hf_nn : ∀ y, 0 ≤ f y)
    {M : ℝ} (hb2 : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ M) (x : E) :
    ‖gradient f x‖ ^ 2 ≤ 2 * M * f x := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb2 x)
  set v : E := gradient f x
  by_cases hv : v = 0
  · rw [hv, norm_zero, sq, mul_zero]; exact mul_nonneg (by positivity) (hf_nn x)
  · have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    let γ : ℝ → E := fun s ↦ x - s • v
    let g : ℝ → ℝ := fun s ↦ f (γ s)
    have hdf : Differentiable ℝ f := hf.differentiable two_ne_zero
    have hdf2 : Differentiable ℝ (fderiv ℝ f) :=
      (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
    have hγ (s : ℝ) : HasDerivAt γ (-v) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u • v) v s := by
        simpa only [one_smul] using (hasDerivAt_id' s).smul_const v
      exact h1.const_sub x
    have hg1 (s : ℝ) : HasDerivAt g (-fderiv ℝ f (γ s) v) s := by
      have h := (hdf (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)
      rw [map_neg] at h; exact h
    have hg_deriv : deriv g = fun s ↦ -fderiv ℝ f (γ s) v := funext fun s ↦ (hg1 s).deriv
    have hg2 (s : ℝ) : HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ f) (γ s) v v) s := by
      rw [hg_deriv]
      have hcomp := (((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (γ s)
        (hdf2 (γ s)).hasFDerivAt).comp_hasDerivAt s (hγ s)).fun_neg
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, map_neg,
        neg_neg] at hcomp
      exact hcomp
    have hg2_le (s : ℝ) : deriv (deriv g) s ≤ M * ‖v‖ ^ 2 := by
      rw [(hg2 s).deriv, show fderiv ℝ (fderiv ℝ f) (γ s) v v =
        iteratedFDeriv ℝ 2 f (γ s) ![v, v] from by rw [iteratedFDeriv_two_apply]; rfl]
      refine (le_abs_self _).trans ?_; rw [← Real.norm_eq_abs]
      have hle := (iteratedFDeriv ℝ 2 f (γ s)).le_opNorm ![v, v]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← sq] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right (hb2 (γ s)) (sq_nonneg _))
    let φ' : ℝ → ℝ := fun s ↦ deriv g s - M * ‖v‖ ^ 2 * s + ‖v‖ ^ 2
    have hφ'_deriv (s : ℝ) : HasDerivAt φ' (deriv (deriv g) s - M * ‖v‖ ^ 2) s := by
      have hlin : HasDerivAt (fun u : ℝ ↦ M * ‖v‖ ^ 2 * u) (M * ‖v‖ ^ 2) s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul (M * ‖v‖ ^ 2)
      exact (((hg2 s).congr_deriv (hg2 s).deriv.symm).fun_sub hlin).add_const (‖v‖ ^ 2)
    have hφ'_anti : Antitone φ' :=
      antitone_of_deriv_nonpos (fun s ↦ (hφ'_deriv s).differentiableAt)
        (fun s ↦ by rw [(hφ'_deriv s).deriv]; linarith [hg2_le s])
    have hφ'0 : φ' 0 = 0 := by
      dsimp only [φ']; rw [(hg1 0).deriv]
      simp only [γ, zero_smul, sub_zero, mul_zero, ← inner_gradient_left,
        real_inner_self_eq_norm_sq, v]; ring
    let φ : ℝ → ℝ := fun s ↦ g s - (M * ‖v‖ ^ 2 / 2) * s ^ 2 + ‖v‖ ^ 2 * s - f x
    have hφ_deriv (s : ℝ) : HasDerivAt φ (φ' s) s := by
      have hq : HasDerivAt (fun u : ℝ ↦ (M * ‖v‖ ^ 2 / 2) * u ^ 2) (M * ‖v‖ ^ 2 * s) s :=
        ((hasDerivAt_pow 2 s).const_mul (M * ‖v‖ ^ 2 / 2)).congr_deriv (by push_cast; ring)
      have hl : HasDerivAt (fun u : ℝ ↦ ‖v‖ ^ 2 * u) (‖v‖ ^ 2) s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul (‖v‖ ^ 2)
      exact ((((hg1 s).congr_deriv (hg1 s).deriv.symm).fun_sub hq).fun_add hl).sub_const (f x)
    have hφ_anti : AntitoneOn φ (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Ici] at hs
          rw [(hφ_deriv s).deriv, ← hφ'0]
          exact hφ'_anti hs.le)
    have hφ_nonpos (s : ℝ) (hs : 0 ≤ s) : φ s ≤ 0 := by
      have hφ0 : φ 0 = 0 := by simp [φ, g, γ]
      rw [← hφ0]; exact hφ_anti Set.self_mem_Ici hs hs
    rcases eq_or_lt_of_le hM with rfl | hM_pos
    · have hle := hφ_nonpos ((f x + 1) / ‖v‖ ^ 2) (div_nonneg (by linarith [hf_nn x]) hv_pos.le)
      have hgx : 0 ≤ g ((f x + 1) / ‖v‖ ^ 2) := hf_nn _
      dsimp only [φ] at hle
      rw [zero_mul, zero_div, zero_mul, sub_zero, mul_div_cancel₀ _ hv_pos.ne'] at hle
      linarith
    · have hle := hφ_nonpos (1 / M) (by positivity)
      have hgx : 0 ≤ g (1 / M) := hf_nn _
      dsimp only [φ] at hle
      have hsimp : (M * ‖v‖ ^ 2 / 2) * (1 / M) ^ 2 - ‖v‖ ^ 2 * (1 / M) = -(‖v‖ ^ 2 / (2 * M)) := by
        field_simp [hM_pos.ne']; ring
      have hdiv : ‖v‖ ^ 2 / (2 * M) ≤ f x := by linarith
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp hdiv]

/-! ### 5. Logarithmic Bakry–Émery (`Proposition 2.9` and `Corollary 2.10`) -/

private lemma bakryEmery_log_ennreal_of_norm_bound (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f)
    (hf_pos : ∀ y, 0 < f y) {C : ℝ} {d : ℕ} (hC_nn : 0 ≤ C)
    (hb_f : ∀ y, |f y| ≤ C * (1 + ‖y‖ ^ d)) (hb_df : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖ ^ d))
    (α : Fin (r + 1) → ℝ) (x : KolmogorovSpace m) :
    ENNReal.ofReal (kolmogorovSemigroup A₀ B t f x * kolmogorovNormA0Sq A₀
        (∑ k : Fin (r + 1), α k • (kolmogorovBlockProd B k).toEuclideanLin
          (kolmogorovBlockGrad k (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x))) ≤
      kolmogorovSemigroupENNReal A₀ B t (fun y ↦ ENNReal.ofReal (f y * kolmogorovNormA0Sq A₀
        (∑ k : Fin (r + 1), (∑ i : Fin ((k : ℕ) + 1),
            α ⟨(k : ℕ) - (i : ℕ), by omega⟩ * (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) •
          (kolmogorovBlockProd B k).toEuclideanLin
            (kolmogorovBlockGrad k (fun z ↦ Real.log (f z)) y)))) x := by
  set μ := kolmogorovMeasure A₀ B t x
  set β : Fin (r + 1) → ℝ := fun k ↦ ∑ i : Fin ((k : ℕ) + 1),
    α ⟨(k : ℕ) - (i : ℕ), by omega⟩ * (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))
  set W := ∑ k : Fin (r + 1), α k • (kolmogorovBlockProd B k).toEuclideanLin
    (kolmogorovBlockGrad k (kolmogorovSemigroup A₀ B t f) x)
  set G : KolmogorovSpace m → EuclideanSpace ℝ (Fin (m 0)) := fun y ↦
    ∑ k : Fin (r + 1), β k • (kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlockGrad k f y)
  have hf_int : Integrable f μ :=
    integrable_kolmogorovMeasure_of_norm_bound hA₀ hB t x hf.continuous hC_nn hb_f
  have hPtf_pos : 0 < kolmogorovSemigroup A₀ B t f x :=
    kolmogorovSemigroup_pos hA₀ hB hf_int hf_pos
  have hPtf_diff : DifferentiableAt ℝ (kolmogorovSemigroup A₀ B t f) x :=
    (hasFDerivAt_kolmogorovSemigroup_comm hA₀ hB ht hf hC_nn hb_f hb_df x).differentiableAt
  have hW_log : (∑ k : Fin (r + 1), α k • (kolmogorovBlockProd B k).toEuclideanLin
        (kolmogorovBlockGrad k (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x)) =
      (kolmogorovSemigroup A₀ B t f x)⁻¹ • W := by
    dsimp only [W]; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [kolmogorovBlockGrad_log_comp k hPtf_diff hPtf_pos, map_smul, smul_comm]
  have hG_log (y : KolmogorovSpace m) : (∑ k : Fin (r + 1), β k •
        (kolmogorovBlockProd B k).toEuclideanLin
          (kolmogorovBlockGrad k (fun z ↦ Real.log (f z)) y)) = (f y)⁻¹ • G y := by
    dsimp only [G]; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [kolmogorovBlockGrad_log_comp k (hf.differentiable one_ne_zero y) (hf_pos y),
        map_smul, smul_comm]
  have hG_int : Integrable (fun y ↦ kolmogorovNormA0 A₀ (G y)) μ := by
    simpa only [Real.rpow_one] using
      integrable_kolmogorovNormA0_rpow hA₀ hB t x hf hC_nn hb_df β (q := 1) zero_le_one
  have hl1 : ENNReal.ofReal (kolmogorovNormA0 A₀ W) ≤
      ∫⁻ y, ENNReal.ofReal (kolmogorovNormA0 A₀ (G y)) ∂μ := by
    rw [← kolmogorovSemigroupENNReal_apply,
      kolmogorovSemigroupENNReal_eq_ofReal_of_integrable _ _
        (fun _ ↦ kolmogorovNormA0_nonneg A₀ _) hG_int]
    exact ENNReal.ofReal_le_ofReal (bakryEmery_norm_l1 hA₀ hB ht hf hC_nn hb_f hb_df α x)
  let u : KolmogorovSpace m → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.sqrt (f y))
  let v : KolmogorovSpace m → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (kolmogorovNormA0 A₀ (G y) / Real.sqrt (f y))
  have hcont_G : Continuous (fun y ↦ kolmogorovNormA0 A₀ (G y)) := by
    simp_rw [kolmogorovNormA0_eq_norm_posDefFactor hA₀]
    exact continuous_norm.comp
      ((posDefFactor hA₀)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.comp
        (continuous_blockGrad_sum B β hf))
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (f := u) (g := v) (p := 2) (q := 2)
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (ENNReal.continuous_ofReal.comp
      (Real.continuous_sqrt.comp hf.continuous)).measurable.aemeasurable
    (ENNReal.continuous_ofReal.comp (hcont_G.div (Real.continuous_sqrt.comp hf.continuous)
      fun y ↦ (Real.sqrt_pos.mpr (hf_pos y)).ne')).measurable.aemeasurable
  have hprod_eq : (fun y ↦ ENNReal.ofReal (kolmogorovNormA0 A₀ (G y))) = u * v := funext fun y ↦ by
    change ENNReal.ofReal (kolmogorovNormA0 A₀ (G y)) = u y * v y
    dsimp only [u, v]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hf_pos y)).ne']
  rw [← hprod_eq] at hcs
  have hsq : ENNReal.ofReal (kolmogorovNormA0 A₀ W) ^ 2 ≤
      (∫⁻ y, u y ^ (2 : ℝ) ∂μ) * (∫⁻ y, v y ^ (2 : ℝ) ∂μ) := by
    refine (pow_le_pow_left' (hl1.trans hcs) 2).trans_eq ?_
    rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul]; norm_num
  have hu2 : (∫⁻ y, u y ^ (2 : ℝ) ∂μ) = ENNReal.ofReal (kolmogorovSemigroup A₀ B t f x) := by
    have hfun : (fun y ↦ u y ^ (2 : ℝ)) = fun y ↦ ENNReal.ofReal (f y) := funext fun y ↦ by
      dsimp only [u]; rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (hf_pos y).le]
    rw [hfun, ← kolmogorovSemigroupENNReal_apply,
      kolmogorovSemigroupENNReal_eq_ofReal_of_integrable _ _ (fun y ↦ (hf_pos y).le) hf_int]
  have hv2 : (∫⁻ y, v y ^ (2 : ℝ) ∂μ) = kolmogorovSemigroupENNReal A₀ B t
      (fun y ↦ ENNReal.ofReal (f y * kolmogorovNormA0Sq A₀ (∑ k : Fin (r + 1), β k •
        (kolmogorovBlockProd B k).toEuclideanLin
          (kolmogorovBlockGrad k (fun z ↦ Real.log (f z)) y)))) x := by
    rw [kolmogorovSemigroupENNReal_apply]
    refine lintegral_congr fun y ↦ ?_
    dsimp only [v]
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (div_nonneg (kolmogorovNormA0_nonneg A₀ _)
        (Real.sqrt_nonneg _)), div_pow, Real.sq_sqrt (hf_pos y).le,
      sq_kolmogorovNormA0 hA₀.posSemidef, hG_log y, kolmogorovNormA0Sq_smul]
    congr 1; field_simp [(hf_pos y).ne']
  have hlhs : ENNReal.ofReal (kolmogorovNormA0 A₀ W) ^ 2 =
      ENNReal.ofReal (kolmogorovSemigroup A₀ B t f x) *
        ENNReal.ofReal (kolmogorovSemigroup A₀ B t f x *
          kolmogorovNormA0Sq A₀ ((kolmogorovSemigroup A₀ B t f x)⁻¹ • W)) := by
    rw [← ENNReal.ofReal_pow (kolmogorovNormA0_nonneg A₀ W),
      sq_kolmogorovNormA0 hA₀.posSemidef, ← ENNReal.ofReal_mul hPtf_pos.le,
      kolmogorovNormA0Sq_smul]
    congr 1; field_simp [hPtf_pos.ne']
  rw [hW_log]; rw [hlhs, hu2, hv2] at hsq
  exact (ENNReal.mul_le_mul_iff_right
    (ENNReal.ofReal_pos.mpr hPtf_pos).ne' ENNReal.ofReal_ne_top).mp hsq

/-- **Proposition 2.9 (`ℝ≥0∞` form)** (`prop-BEln-3`, `\eqref{BEln-3}`, `main.tex` line 385):
unconditional extended-real logarithmic Bakry–Émery estimate for all positive globally Lipschitz
$C^1$ functions and arbitrary weights $\alpha : \mathrm{Fin}(r + 1) \to \mathbb{R}$. -/
theorem proposition_2_9_bakryEmery_log_ennreal (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f)
    (hf_pos : ∀ y, 0 < f y) {K : ℝ≥0} (hlip : LipschitzWith K f)
    (α : Fin (r + 1) → ℝ) (x : KolmogorovSpace m) :
    ENNReal.ofReal (kolmogorovSemigroup A₀ B t f x * kolmogorovNormA0Sq A₀
        (∑ k : Fin (r + 1), α k • (kolmogorovBlockProd B k).toEuclideanLin
          (kolmogorovBlockGrad k (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x))) ≤
      kolmogorovSemigroupENNReal A₀ B t (fun y ↦ ENNReal.ofReal (f y * kolmogorovNormA0Sq A₀
        (∑ k : Fin (r + 1), (∑ i : Fin ((k : ℕ) + 1),
            α ⟨(k : ℕ) - (i : ℕ), by omega⟩ * (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) •
          (kolmogorovBlockProd B k).toEuclideanLin
            (kolmogorovBlockGrad k (fun z ↦ Real.log (f z)) y)))) x := by
  obtain ⟨C, hC_nn, hb_f, hb_df⟩ := norm_bounds_of_lipschitzWith hlip
  exact bakryEmery_log_ennreal_of_norm_bound hA₀ hB ht hf hf_pos hC_nn hb_f hb_df α x

private lemma bakryEmery_log_real_of_ennreal {x : KolmogorovSpace m} {lhs : ℝ}
    {rhs : KolmogorovSpace m → ℝ} (hrhs_nn : ∀ y, 0 ≤ rhs y)
    (hrhs_int : Integrable rhs (kolmogorovMeasure A₀ B t x))
    (hle : ENNReal.ofReal lhs ≤
      kolmogorovSemigroupENNReal A₀ B t (fun y ↦ ENNReal.ofReal (rhs y)) x) :
    lhs ≤ kolmogorovSemigroup A₀ B t rhs x := by
  rw [kolmogorovSemigroupENNReal_eq_ofReal_of_integrable _ _ hrhs_nn hrhs_int] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (kolmogorovSemigroup_nonneg _ _ hrhs_nn)).mp hle

private lemma integrable_log_rhs_of_bound (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (t : ℝ) (x : KolmogorovSpace m)
    (hf : ContDiff ℝ 1 f) (hf_pos : ∀ y, 0 < f y) (β : Fin (r + 1) → ℝ)
    {C_b : ℝ} (hC_b : 0 ≤ C_b)
    (hb : ∀ y, kolmogorovNormA0Sq A₀ (∑ k : Fin (r + 1), β k •
      (kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlockGrad k f y)) / f y ≤ C_b) :
    Integrable (fun y ↦ f y * kolmogorovNormA0Sq A₀ (∑ k : Fin (r + 1), β k •
      (kolmogorovBlockProd B k).toEuclideanLin
        (kolmogorovBlockGrad k (fun z ↦ Real.log (f z)) y))) (kolmogorovMeasure A₀ B t x) := by
  have hrew : (fun y ↦ f y * kolmogorovNormA0Sq A₀ (∑ k : Fin (r + 1), β k •
        (kolmogorovBlockProd B k).toEuclideanLin
          (kolmogorovBlockGrad k (fun z ↦ Real.log (f z)) y))) =
      fun y ↦ kolmogorovNormA0Sq A₀ (∑ k : Fin (r + 1), β k •
        (kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlockGrad k f y)) / f y :=
    funext fun y ↦ by
      have hsmul : (∑ k : Fin (r + 1), β k • (kolmogorovBlockProd B k).toEuclideanLin
            (kolmogorovBlockGrad k (fun z ↦ Real.log (f z)) y)) =
          (f y)⁻¹ • (∑ k : Fin (r + 1), β k • (kolmogorovBlockProd B k).toEuclideanLin
            (kolmogorovBlockGrad k f y)) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [kolmogorovBlockGrad_log_comp k (hf.differentiable one_ne_zero y) (hf_pos y),
            map_smul, smul_comm]
      rw [hsmul, kolmogorovNormA0Sq_smul]; field_simp [(hf_pos y).ne']
  rw [hrew]
  have hcont_num : Continuous (fun y ↦ kolmogorovNormA0Sq A₀ (∑ k : Fin (r + 1), β k •
      (kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlockGrad k f y))) := by
    simp_rw [kolmogorovNormA0Sq_eq_norm_posDefFactor_sq hA₀]
    exact (continuous_norm.comp
      ((posDefFactor hA₀)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.comp
        (continuous_blockGrad_sum B β hf))).pow 2
  refine integrable_kolmogorovMeasure_of_norm_bound hA₀ hB t x
    (hcont_num.div hf.continuous fun y ↦ (hf_pos y).ne') (C := C_b) (k := 0) hC_b fun y ↦ ?_
  rw [abs_of_nonneg (div_nonneg (kolmogorovNormA0Sq_nonneg hA₀.posSemidef _) (hf_pos y).le)]
  linarith [hb y]

/-- **Proposition 2.9 (`ℝ`-valued form)** (`prop-BEln-3`, `\eqref{BEln-3}`, `main.tex` line 385):
logarithmic Bakry–Émery estimate for positive globally Lipschitz $C^1$ functions under
integrability of the right-hand side against `kolmogorovMeasure A₀ B t x`. -/
theorem proposition_2_9_bakryEmery_log (hA₀ : A₀.PosDef) (hB : ∀ k : Fin r, (B k).rank = m k.succ)
    (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f) (hf_pos : ∀ y, 0 < f y)
    {K : ℝ≥0} (hlip : LipschitzWith K f) (α : Fin (r + 1) → ℝ) (x : KolmogorovSpace m)
    (hint : Integrable (fun y ↦ f y * kolmogorovNormA0Sq A₀ (∑ k : Fin (r + 1),
      (∑ i : Fin ((k : ℕ) + 1),
        α ⟨(k : ℕ) - (i : ℕ), by omega⟩ * (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) •
        (kolmogorovBlockProd B k).toEuclideanLin
          (kolmogorovBlockGrad k (fun z ↦ Real.log (f z)) y))) (kolmogorovMeasure A₀ B t x)) :
    kolmogorovSemigroup A₀ B t f x * kolmogorovNormA0Sq A₀
        (∑ k : Fin (r + 1), α k • (kolmogorovBlockProd B k).toEuclideanLin
          (kolmogorovBlockGrad k (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x)) ≤
      kolmogorovSemigroup A₀ B t (fun y ↦ f y * kolmogorovNormA0Sq A₀
        (∑ k : Fin (r + 1), (∑ i : Fin ((k : ℕ) + 1),
            α ⟨(k : ℕ) - (i : ℕ), by omega⟩ * (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) •
          (kolmogorovBlockProd B k).toEuclideanLin
            (kolmogorovBlockGrad k (fun z ↦ Real.log (f z)) y))) x :=
  bakryEmery_log_real_of_ennreal
    (fun y ↦ mul_nonneg (hf_pos y).le (kolmogorovNormA0Sq_nonneg hA₀.posSemidef _)) hint
    (proposition_2_9_bakryEmery_log_ennreal hA₀ hB ht hf hf_pos hlip α x)

/-- **Proposition 2.9 ($C^2$ bounded second derivative)** (`prop-BEln-3`, `\eqref{BEln-3}`,
`main.tex` lines 385 and 389): unconditional `ℝ`-valued logarithmic Bakry–Émery estimate for any
positive $C^2$ function with bounded second derivative (discharging integrability via
`glaeser_inequality`). -/
theorem proposition_2_9_bakryEmery_log_of_bounded_second_deriv (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ y, 0 < f y) {M : ℝ} (hb2 : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ M)
    (α : Fin (r + 1) → ℝ) (x : KolmogorovSpace m) :
    kolmogorovSemigroup A₀ B t f x * kolmogorovNormA0Sq A₀
        (∑ k : Fin (r + 1), α k • (kolmogorovBlockProd B k).toEuclideanLin
          (kolmogorovBlockGrad k (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x)) ≤
      kolmogorovSemigroup A₀ B t (fun y ↦ f y * kolmogorovNormA0Sq A₀
        (∑ k : Fin (r + 1), (∑ i : Fin ((k : ℕ) + 1),
            α ⟨(k : ℕ) - (i : ℕ), by omega⟩ * (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) •
          (kolmogorovBlockProd B k).toEuclideanLin
            (kolmogorovBlockGrad k (fun z ↦ Real.log (f z)) y))) x := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb2 0)
  obtain ⟨C, hC_nn, hb_f, hb_df⟩ := norm_bounds_of_bounded_second_deriv hf hM hb2
  set β : Fin (r + 1) → ℝ := fun k ↦ ∑ i : Fin ((k : ℕ) + 1),
    α ⟨(k : ℕ) - (i : ℕ), by omega⟩ * (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))
  obtain ⟨K, _, hK⟩ := exists_kolmogorovNormA0_sum_le hA₀ B β
  have hint : Integrable (fun y ↦ f y * kolmogorovNormA0Sq A₀ (∑ k : Fin (r + 1), β k •
      (kolmogorovBlockProd B k).toEuclideanLin
        (kolmogorovBlockGrad k (fun z ↦ Real.log (f z)) y))) (kolmogorovMeasure A₀ B t x) :=
    integrable_log_rhs_of_bound hA₀ hB t x (hf.of_le one_le_two) hf_pos β (C_b := 2 * M * K ^ 2)
      (by positivity) fun y ↦ by
        rw [div_le_iff₀ (hf_pos y), ← sq_kolmogorovNormA0 hA₀.posSemidef]
        have hgl := glaeser_inequality hf (fun z ↦ (hf_pos z).le) hb2 y
        have hgn : ‖fderiv ℝ f y‖ = ‖gradient f y‖ := by rw [gradient, LinearIsometryEquiv.norm_map]
        calc (kolmogorovNormA0 A₀ _) ^ 2 ≤ (K * ‖fderiv ℝ f y‖) ^ 2 :=
              pow_le_pow_left₀ (kolmogorovNormA0_nonneg A₀ _) (hK f y) 2
          _ = K ^ 2 * ‖gradient f y‖ ^ 2 := by rw [mul_pow, hgn]
          _ ≤ K ^ 2 * (2 * M * f y) := mul_le_mul_of_nonneg_left hgl (sq_nonneg K)
          _ = 2 * M * K ^ 2 * f y := by ring
  exact bakryEmery_log_real_of_ennreal
    (fun y ↦ mul_nonneg (hf_pos y).le (kolmogorovNormA0Sq_nonneg hA₀.posSemidef _)) hint
    (bakryEmery_log_ennreal_of_norm_bound hA₀ hB ht (hf.of_le one_le_two) hf_pos hC_nn hb_f hb_df
      α x)

/-- **Proposition 2.9 (uniformly positive $C^1$ globally Lipschitz)** (`prop-BEln-3`,
`\eqref{BEln-3}`): `ℝ`-valued logarithmic Bakry–Émery estimate for any globally Lipschitz $C^1$
function bounded below by $\delta > 0$. -/
theorem proposition_2_9_bakryEmery_log_of_pos_lower_bound (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f)
    {K : ℝ≥0} (hlip : LipschitzWith K f) {δ : ℝ} (hδ : 0 < δ) (hf_lb : ∀ y, δ ≤ f y)
    (α : Fin (r + 1) → ℝ) (x : KolmogorovSpace m) :
    kolmogorovSemigroup A₀ B t f x * kolmogorovNormA0Sq A₀
        (∑ k : Fin (r + 1), α k • (kolmogorovBlockProd B k).toEuclideanLin
          (kolmogorovBlockGrad k (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x)) ≤
      kolmogorovSemigroup A₀ B t (fun y ↦ f y * kolmogorovNormA0Sq A₀
        (∑ k : Fin (r + 1), (∑ i : Fin ((k : ℕ) + 1),
            α ⟨(k : ℕ) - (i : ℕ), by omega⟩ * (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) •
          (kolmogorovBlockProd B k).toEuclideanLin
            (kolmogorovBlockGrad k (fun z ↦ Real.log (f z)) y))) x := by
  set β : Fin (r + 1) → ℝ := fun k ↦ ∑ i : Fin ((k : ℕ) + 1),
    α ⟨(k : ℕ) - (i : ℕ), by omega⟩ * (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))
  obtain ⟨L, hL_nn, hL⟩ := exists_kolmogorovNormA0_sum_le hA₀ B β
  have hint := integrable_log_rhs_of_bound hA₀ hB t x hf (fun y ↦ hδ.trans_le (hf_lb y)) β
    (C_b := (L * (K : ℝ)) ^ 2 / δ) (by positivity) fun y ↦ by
      refine div_le_div₀ (by positivity) ?_ hδ (hf_lb y)
      rw [← sq_kolmogorovNormA0 hA₀.posSemidef]
      exact pow_le_pow_left₀ (kolmogorovNormA0_nonneg A₀ _)
        ((hL f y).trans (mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hlip) hL_nn)) 2
  exact proposition_2_9_bakryEmery_log hA₀ hB ht hf (fun y ↦ hδ.trans_le (hf_lb y)) hlip α x hint

private lemma log_right_lhs_eq (g : KolmogorovSpace m → ℝ) (x : KolmogorovSpace m) :
    g x * kolmogorovNormA0Sq A₀ (∑ k : Fin (r + 1), (if k = 0 then (1 : ℝ) else 0) •
        (kolmogorovBlockProd B k).toEuclideanLin
          (kolmogorovBlockGrad k (fun y ↦ Real.log (g y)) x)) =
      2 * g x * kolmogorovGamma A₀ (fun y ↦ Real.log (g y)) x := by
  rw [sum_ite_zero_blockGrad, kolmogorovGamma_apply]; ring

private lemma log_right_rhs_eq (t : ℝ) (y : KolmogorovSpace m) :
    f y * kolmogorovNormA0Sq A₀ (∑ k : Fin (r + 1), (∑ i : Fin ((k : ℕ) + 1),
          (if (⟨(k : ℕ) - (i : ℕ), by omega⟩ : Fin (r + 1)) = 0 then (1 : ℝ) else 0) *
            (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) •
        (kolmogorovBlockProd B k).toEuclideanLin
          (kolmogorovBlockGrad k (fun z ↦ Real.log (f z)) y)) =
      f y * ⟪(kolmogorovExp B (-t) * kolmogorovDiffMatrix A₀ *
        (kolmogorovExp B (-t))ᵀ).toEuclideanLin (gradient (fun z ↦ Real.log (f z)) y),
        gradient (fun z ↦ Real.log (f z)) y⟫_ℝ := by
  simp_rw [sum_ite_zero_mul, kolmogorovBlockGrad_apply]
  rw [inner_kolmogorovExp_neg_diffMatrix_eq]

private lemma log_reverse_rhs_eq (t : ℝ) (y : KolmogorovSpace m) :
    f y * kolmogorovNormA0Sq A₀ (∑ k : Fin (r + 1), (∑ i : Fin ((k : ℕ) + 1),
          ((-t) ^ ((k : ℕ) - (i : ℕ)) / (((k : ℕ) - (i : ℕ)).factorial : ℝ)) *
            (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) •
        (kolmogorovBlockProd B k).toEuclideanLin
          (kolmogorovBlockGrad k (fun z ↦ Real.log (f z)) y)) =
      2 * (f y * kolmogorovGamma A₀ (fun z ↦ Real.log (f z)) y) := by
  simp_rw [sum_neg_pow_div_factorial_mul, sum_ite_zero_blockGrad]
  rw [kolmogorovGamma_apply]; ring

/-- **Corollary 2.10 (right inequality, `ℝ≥0∞` form)** (`BEln-cor-3`, `\eqref{zero2-3}`,
`main.tex` line 434): unconditional extended-real right logarithmic Bakry–Émery estimate for all
positive globally Lipschitz $C^1$ functions. -/
theorem corollary_2_10_bakryEmery_log_right_ennreal (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f)
    (hf_pos : ∀ y, 0 < f y) {K : ℝ≥0} (hlip : LipschitzWith K f) (x : KolmogorovSpace m) :
    ENNReal.ofReal (2 * kolmogorovSemigroup A₀ B t f x *
        kolmogorovGamma A₀ (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x) ≤
      kolmogorovSemigroupENNReal A₀ B t (fun y ↦ ENNReal.ofReal (f y *
        ⟪(kolmogorovExp B (-t) * kolmogorovDiffMatrix A₀ *
          (kolmogorovExp B (-t))ᵀ).toEuclideanLin (gradient (fun z ↦ Real.log (f z)) y),
          gradient (fun z ↦ Real.log (f z)) y⟫_ℝ)) x := by
  have h := proposition_2_9_bakryEmery_log_ennreal hA₀ hB ht hf hf_pos hlip
    (fun k : Fin (r + 1) ↦ if k = 0 then (1 : ℝ) else 0) x
  simpa only [log_right_lhs_eq, log_right_rhs_eq] using h

/-- **Corollary 2.10 (right inequality, `ℝ`-valued form)** (`BEln-cor-3`, `\eqref{zero2-3}`,
`main.tex` line 434) under integrability of the right-hand side. -/
theorem corollary_2_10_bakryEmery_log_right (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f)
    (hf_pos : ∀ y, 0 < f y) {K : ℝ≥0} (hlip : LipschitzWith K f) (x : KolmogorovSpace m)
    (hint : Integrable (fun y ↦ f y * ⟪(kolmogorovExp B (-t) * kolmogorovDiffMatrix A₀ *
      (kolmogorovExp B (-t))ᵀ).toEuclideanLin (gradient (fun z ↦ Real.log (f z)) y),
      gradient (fun z ↦ Real.log (f z)) y⟫_ℝ) (kolmogorovMeasure A₀ B t x)) :
    2 * kolmogorovSemigroup A₀ B t f x *
        kolmogorovGamma A₀ (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x ≤
      kolmogorovSemigroup A₀ B t (fun y ↦ f y * ⟪(kolmogorovExp B (-t) * kolmogorovDiffMatrix A₀ *
        (kolmogorovExp B (-t))ᵀ).toEuclideanLin (gradient (fun z ↦ Real.log (f z)) y),
        gradient (fun z ↦ Real.log (f z)) y⟫_ℝ) x := by
  refine bakryEmery_log_real_of_ennreal (fun y ↦ ?_) hint
    (corollary_2_10_bakryEmery_log_right_ennreal hA₀ hB ht hf hf_pos hlip x)
  rw [inner_kolmogorovExp_neg_diffMatrix_eq]
  exact mul_nonneg (hf_pos y).le (kolmogorovNormA0Sq_nonneg hA₀.posSemidef _)

/-- **Corollary 2.10 (right inequality, $C^2$ bounded second derivative)** (`\eqref{zero2-3}`,
`main.tex` line 434). -/
theorem corollary_2_10_bakryEmery_log_right_of_bounded_second_deriv (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ y, 0 < f y) {M : ℝ} (hb2 : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ M)
    (x : KolmogorovSpace m) :
    2 * kolmogorovSemigroup A₀ B t f x *
        kolmogorovGamma A₀ (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x ≤
      kolmogorovSemigroup A₀ B t (fun y ↦ f y * ⟪(kolmogorovExp B (-t) * kolmogorovDiffMatrix A₀ *
        (kolmogorovExp B (-t))ᵀ).toEuclideanLin (gradient (fun z ↦ Real.log (f z)) y),
        gradient (fun z ↦ Real.log (f z)) y⟫_ℝ) x := by
  have h := proposition_2_9_bakryEmery_log_of_bounded_second_deriv hA₀ hB ht hf hf_pos hb2
    (fun k : Fin (r + 1) ↦ if k = 0 then (1 : ℝ) else 0) x
  simpa only [log_right_lhs_eq, log_right_rhs_eq] using h

/-- **Corollary 2.10 (right inequality, uniformly positive $C^1$ globally Lipschitz)**
(`\eqref{zero2-3}`, `main.tex` line 434). -/
theorem corollary_2_10_bakryEmery_log_right_of_pos_lower_bound (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f)
    {K : ℝ≥0} (hlip : LipschitzWith K f) {δ : ℝ} (hδ : 0 < δ) (hf_lb : ∀ y, δ ≤ f y)
    (x : KolmogorovSpace m) :
    2 * kolmogorovSemigroup A₀ B t f x *
        kolmogorovGamma A₀ (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x ≤
      kolmogorovSemigroup A₀ B t (fun y ↦ f y * ⟪(kolmogorovExp B (-t) * kolmogorovDiffMatrix A₀ *
        (kolmogorovExp B (-t))ᵀ).toEuclideanLin (gradient (fun z ↦ Real.log (f z)) y),
        gradient (fun z ↦ Real.log (f z)) y⟫_ℝ) x := by
  have h := proposition_2_9_bakryEmery_log_of_pos_lower_bound hA₀ hB ht hf hlip hδ hf_lb
    (fun k : Fin (r + 1) ↦ if k = 0 then (1 : ℝ) else 0) x
  simpa only [log_right_lhs_eq, log_right_rhs_eq] using h

/-- **Corollary 2.10 (repaired reverse inequality, `ℝ≥0∞` form)** (`BEln-cor-3`, repaired
`\eqref{zero-t2-3}`, `main.tex` line 438 with $\nabla \ln P_t f$ — Erratum 2 repair). -/
theorem corollary_2_10_bakryEmery_log_reverse_ennreal (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f)
    (hf_pos : ∀ y, 0 < f y) {K : ℝ≥0} (hlip : LipschitzWith K f) (x : KolmogorovSpace m) :
    ENNReal.ofReal (kolmogorovSemigroup A₀ B t f x * ⟪(kolmogorovExp B t * kolmogorovDiffMatrix A₀ *
        (kolmogorovExp B t)ᵀ).toEuclideanLin
          (gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x),
        gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x⟫_ℝ) ≤
      2 * kolmogorovSemigroupENNReal A₀ B t
        (fun y ↦ ENNReal.ofReal (f y * kolmogorovGamma A₀ (fun z ↦ Real.log (f z)) y)) x := by
  have h := proposition_2_9_bakryEmery_log_ennreal hA₀ hB ht hf hf_pos hlip
    (fun k : Fin (r + 1) ↦ (-t) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) x
  rw [inner_kolmogorovExp_diffMatrix_eq]; simp_rw [← kolmogorovBlockGrad_apply]
  simp only [log_reverse_rhs_eq] at h
  refine h.trans_eq ?_
  rw [kolmogorovSemigroupENNReal_apply, kolmogorovSemigroupENNReal_apply,
    ← lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top]
  exact lintegral_congr fun y ↦ by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

/-- **Corollary 2.10 (repaired reverse inequality, `ℝ`-valued form)** (`BEln-cor-3`, repaired
`\eqref{zero-t2-3}`, `main.tex` line 438 with $\nabla \ln P_t f$ — Erratum 2 repair) under
integrability of $f \Gamma(\ln f)$. -/
theorem corollary_2_10_bakryEmery_log_reverse (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f)
    (hf_pos : ∀ y, 0 < f y) {K : ℝ≥0} (hlip : LipschitzWith K f) (x : KolmogorovSpace m)
    (hint : Integrable (fun y ↦ f y * kolmogorovGamma A₀ (fun z ↦ Real.log (f z)) y)
      (kolmogorovMeasure A₀ B t x)) :
    kolmogorovSemigroup A₀ B t f x * ⟪(kolmogorovExp B t * kolmogorovDiffMatrix A₀ *
        (kolmogorovExp B t)ᵀ).toEuclideanLin
          (gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x),
        gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x⟫_ℝ ≤
      2 * kolmogorovSemigroup A₀ B t
        (fun y ↦ f y * kolmogorovGamma A₀ (fun z ↦ Real.log (f z)) y) x := by
  have hnn (y : KolmogorovSpace m) : 0 ≤ f y * kolmogorovGamma A₀ (fun z ↦ Real.log (f z)) y :=
    mul_nonneg (hf_pos y).le (kolmogorovGamma_nonneg hA₀.posSemidef _ _)
  have h := corollary_2_10_bakryEmery_log_reverse_ennreal hA₀ hB ht hf hf_pos hlip x
  rw [kolmogorovSemigroupENNReal_eq_ofReal_of_integrable _ _ hnn hint] at h
  have hrhs : (2 : ℝ≥0∞) * ENNReal.ofReal (kolmogorovSemigroup A₀ B t
      (fun y ↦ f y * kolmogorovGamma A₀ (fun z ↦ Real.log (f z)) y) x) =
      ENNReal.ofReal (2 * kolmogorovSemigroup A₀ B t
        (fun y ↦ f y * kolmogorovGamma A₀ (fun z ↦ Real.log (f z)) y) x) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  rw [hrhs] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by norm_num) (kolmogorovSemigroup_nonneg _ _ hnn))).mp h

/-- **Corollary 2.10 (repaired reverse inequality, $C^2$ bounded second derivative)** (repaired
`\eqref{zero-t2-3}`, `main.tex` line 438 with $\nabla \ln P_t f$). -/
theorem corollary_2_10_bakryEmery_log_reverse_of_bounded_second_deriv (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ y, 0 < f y) {M : ℝ} (hb2 : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ M)
    (x : KolmogorovSpace m) :
    kolmogorovSemigroup A₀ B t f x * ⟪(kolmogorovExp B t * kolmogorovDiffMatrix A₀ *
        (kolmogorovExp B t)ᵀ).toEuclideanLin
          (gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x),
        gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x⟫_ℝ ≤
      2 * kolmogorovSemigroup A₀ B t
        (fun y ↦ f y * kolmogorovGamma A₀ (fun z ↦ Real.log (f z)) y) x := by
  have h := proposition_2_9_bakryEmery_log_of_bounded_second_deriv hA₀ hB ht hf hf_pos hb2
    (fun k : Fin (r + 1) ↦ (-t) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) x
  rw [inner_kolmogorovExp_diffMatrix_eq, ← kolmogorovSemigroup_const_mul]
  simp_rw [← kolmogorovBlockGrad_apply]
  simpa only [log_reverse_rhs_eq] using h

/-- **Corollary 2.10 (repaired reverse inequality, uniformly positive $C^1$ globally Lipschitz)**
(repaired `\eqref{zero-t2-3}`, `main.tex` line 438 with $\nabla \ln P_t f$). -/
theorem corollary_2_10_bakryEmery_log_reverse_of_pos_lower_bound (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f)
    {K : ℝ≥0} (hlip : LipschitzWith K f) {δ : ℝ} (hδ : 0 < δ) (hf_lb : ∀ y, δ ≤ f y)
    (x : KolmogorovSpace m) :
    kolmogorovSemigroup A₀ B t f x * ⟪(kolmogorovExp B t * kolmogorovDiffMatrix A₀ *
        (kolmogorovExp B t)ᵀ).toEuclideanLin
          (gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x),
        gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x⟫_ℝ ≤
      2 * kolmogorovSemigroup A₀ B t
        (fun y ↦ f y * kolmogorovGamma A₀ (fun z ↦ Real.log (f z)) y) x := by
  have h := proposition_2_9_bakryEmery_log_of_pos_lower_bound hA₀ hB ht hf hlip hδ hf_lb
    (fun k : Fin (r + 1) ↦ (-t) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) x
  rw [inner_kolmogorovExp_diffMatrix_eq, ← kolmogorovSemigroup_const_mul]
  simp_rw [← kolmogorovBlockGrad_apply]
  simpa only [log_reverse_rhs_eq] using h

end BakryEmery

end Papers.arxiv_2411_13788
