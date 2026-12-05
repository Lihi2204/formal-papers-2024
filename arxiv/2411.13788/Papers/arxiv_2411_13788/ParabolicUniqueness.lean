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

public import Papers.arxiv_2411_13788.HeatKernelPDE

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Kolmogorov Semigroup Heat PDE, Generator Commutation, and Parabolic Uniqueness

This module establishes the parabolic PDE theory, generator–semigroup commutation, joint space-time
continuity, and quadratic-barrier Phragmén–Lindelöf uniqueness for the hypoelliptic Kolmogorov
semigroup $P_t$ and differential operator
$\mathcal{L} = \frac{1}{2} \mathrm{div}(A D) + \langle x, B D \rangle$ in Bin Qian and Beibei
Zhang, *Gradient bounds and Liouville property for a class of hypoelliptic diffusion via coupling*
(`arXiv:2411.13788`, `main.tex`):

- **Classical solutions and harmonic functions** (`IsKolmogorovHeatSolution`,
  `IsKolmogorovHarmonic`, `isKolmogorovHarmonic_iff`): Cauchy problem for `\eqref{heat}`
  $\mathcal{L} u = \partial_t u$ on $\mathbb{R}^N \times [0, \infty)$ and $\mathcal{L}$-harmonic
  functions $\mathcal{L} u = 0$.
- **Semigroup heat PDE, uniform derivative bounds, and commutation**
  (`hasDerivAt_kolmogorovSemigroup_time`, `hasDerivAt_kolmogorovSemigroup_time_of_bounded`,
  `exists_uniform_iteratedFDeriv_kolmogorovSemigroup_le`,
  `norm_kolmogorovOp_kolmogorovSemigroup_le`, `kolmogorovOp_kolmogorovSemigroup_comm_pos`,
  `kolmogorovOp_kolmogorovSemigroup_comm_of_contDiff_bounded`).
- **Joint continuity and Phragmén–Lindelöf parabolic uniqueness**
  (`continuousOn_kolmogorovSemigroup_of_continuous_bounded`,
  `isKolmogorovHeatSolution_kolmogorovSemigroup`,
  `eq_kolmogorovSemigroup_of_isKolmogorovHeatSolution`,
  `kolmogorovSemigroup_eq_of_isKolmogorovHarmonic`): uniqueness of bounded solutions to
  `\eqref{heat}` via the quadratic barrier $V(x) = 1 + \|x\|^2$, supplying $u(x, t) = P_t f(x)$
  and $P_t u = u$ for Proposition 3.4 (`Ham3`), Corollary 3.5 (`harn-ham3`), and Theorem 3.6
  (`Liou3`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Finset Topology Matrix
open scoped NNReal ENNReal ContDiff BigOperators InnerProductSpace

namespace Papers.arxiv_2411_13788

section ParabolicUniqueness

variable {r : ℕ} {m : Fin (r + 1) → ℕ}

/-! ### 1. Classical Heat Solutions and $\mathcal{L}$-Harmonic Functions -/

/-- Classical solution to the Cauchy problem for the hypoelliptic Kolmogorov heat equation
`\eqref{heat}` $\mathcal{L} u = \partial_t u$ on $\mathbb{R}^N \times [0, \infty)$ with initial
datum $u(\cdot, 0) = f$. -/
structure IsKolmogorovHeatSolution (A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ)
    (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ)
    (u : KolmogorovSpace m → ℝ → ℝ) (f : KolmogorovSpace m → ℝ) : Prop where
  continuousOn : ContinuousOn (fun p : KolmogorovSpace m × ℝ ↦ u p.1 p.2) (Set.univ ×ˢ Set.Ici 0)
  initial : ∀ x, u x 0 = f x
  contDiff_space : ∀ t > 0, ContDiff ℝ 2 (fun x ↦ u x t)
  hasDerivAt_time : ∀ x, ∀ t > 0,
    HasDerivAt (fun s ↦ u x s) (kolmogorovOp A₀ B (fun y ↦ u y t) x) t

/-- Classical harmonic function for `\eqref{op1}`: $u \in C^2$ satisfying $\mathcal{L} u = 0$
everywhere. -/
def IsKolmogorovHarmonic (A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ)
    (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ)
    (u : KolmogorovSpace m → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ ∀ x, kolmogorovOp A₀ B u x = 0

/-- Definitional characterization of `IsKolmogorovHarmonic`. -/
@[simp] lemma isKolmogorovHarmonic_iff (A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ)
    (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ)
    (u : KolmogorovSpace m → ℝ) :
    IsKolmogorovHarmonic A₀ B u ↔ ContDiff ℝ 2 u ∧ ∀ x, kolmogorovOp A₀ B u x = 0 := Iff.rfl

private lemma inner_toEuclideanLin_transpose_right_pu {ι₁ ι₂ : Type*} [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (M : Matrix ι₁ ι₂ ℝ)
    (x : EuclideanSpace ℝ ι₂) (y : EuclideanSpace ℝ ι₁) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply]
  change dotProduct y.ofLp (M.mulVec x.ofLp) = dotProduct (Mᵀ.mulVec y.ofLp) x.ofLp
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-! ### 2. Semigroup Heat PDE and Uniform Spatial Derivative Bounds -/

/-- **Kolmogorov heat PDE for polynomial-growth observables**: for $t > 0$ and any measurable
$f$ with $|f(y)| \le M (1 + \|y\|^d)$,
$\partial_t (P_t f)(x) = \mathcal{L}(P_t f)(x)$. -/
theorem hasDerivAt_kolmogorovSemigroup_time {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
    (hA₀ : A₀.PosDef) {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    {f : KolmogorovSpace m → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} {d : ℕ} (hM : 0 ≤ M) (hb : ∀ y, |f y| ≤ M * (1 + ‖y‖ ^ d))
    (x : KolmogorovSpace m) :
    HasDerivAt (fun s ↦ kolmogorovSemigroup A₀ B s f x)
      (kolmogorovOp A₀ B (kolmogorovSemigroup A₀ B t f) x) t := by
  by_cases hne : Nonempty (KolmogorovIndex m)
  · rw [kolmogorovOp_kolmogorovSemigroup_eq_integral_density hA₀ hB ht hf_meas hM hb x]
    set I : Set ℝ := Set.Ioo (t / 2) (2 * t)
    have hI_mem : I ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    obtain ⟨K₀, _, hK₀⟩ := exists_uniform_dom_iteratedFDeriv_kolmogorovDensity hA₀ hB
      (by linarith : 0 < t / 2) (by linarith : t / 2 ≤ 2 * t) x d 0
    obtain ⟨K₁, _, hK₁⟩ := exists_uniform_dom_iteratedFDeriv_kolmogorovDensity hA₀ hB
      (by linarith : 0 < t / 2) (by linarith : t / 2 ≤ 2 * t) x d 1
    obtain ⟨K₂, _, hK₂⟩ := exists_uniform_dom_iteratedFDeriv_kolmogorovDensity hA₀ hB
      (by linarith : 0 < t / 2) (by linarith : t / 2 ≤ 2 * t) x d 2
    let cB : ℝ := ‖(kolmogorovDriftMatrix B).toEuclideanLin.toContinuousLinearMap‖ * ‖x‖
    let cA : ℝ := (1 / 2 : ℝ) * ∑ i : Fin (m 0), ∑ j : Fin (m 0), |A₀ i j|
    let bound : KolmogorovSpace m → ℝ := fun y ↦
      (M * (cB * K₁ + cA * K₂)) *
        ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(Fintype.card (KolmogorovIndex m) + 1 : ℝ))
    have hF_meas : ∀ᶠ s in 𝓝 t,
        AEStronglyMeasurable (fun y ↦ f y * kolmogorovDensity A₀ B x s y 0) volume := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact hf_meas.mul ((continuous_kolmogorovDensity_prod A₀ B hs).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hF_int : Integrable (fun y ↦ f y * kolmogorovDensity A₀ B x t y 0) volume := by
      refine ((integrable_rpow_neg_card_succ (m := m)).const_mul (M * K₀)).mono'
        (hf_meas.mul ((continuous_kolmogorovDensity_prod A₀ B ht).comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
      have h0 := hK₀ t ⟨by linarith, by linarith⟩ y x (Metric.mem_ball_self zero_lt_one)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
      rw [Real.norm_eq_abs, abs_mul]
      calc |f y| * |kolmogorovDensity A₀ B x t y 0|
          ≤ (M * (1 + ‖y‖ ^ d)) * |kolmogorovDensity A₀ B x t y 0| :=
            mul_le_mul_of_nonneg_right (hb y) (abs_nonneg _)
        _ ≤ (M * K₀) * ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(Fintype.card (KolmogorovIndex m) + 1 : ℝ)) := by
            nlinarith [mul_le_mul_of_nonneg_left h0 hM]
    have hF'_meas : AEStronglyMeasurable (fun y ↦
        f y * kolmogorovOp A₀ B (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x) volume := by
      have hcont_Ly : Continuous (fun y : KolmogorovSpace m ↦
          kolmogorovOp A₀ B (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x) := by
        rw [funext (kolmogorovOp_kolmogorovDensity_eq hA₀ hB ht x)]
        have hp_cont : Continuous (fun y : KolmogorovSpace m ↦ kolmogorovDensity A₀ B x t y 0) :=
          (continuous_kolmogorovDensity_prod A₀ B ht).comp
            ((continuous_const (y := x)).prodMk continuous_id)
        fun_prop
      exact hf_meas.mul hcont_Ly.aestronglyMeasurable
    have hdiff_pt : ∀ᵐ y ∂volume, ∀ s ∈ I,
        HasDerivAt (fun s' ↦ f y * kolmogorovDensity A₀ B x s' y 0)
          (f y * kolmogorovOp A₀ B (fun x' ↦ kolmogorovDensity A₀ B x' s y 0) x) s :=
      ae_of_all _ fun y s hs ↦
        (hasDerivAt_kolmogorovDensity_time hA₀ hB (by linarith [hs.1]) x y).const_mul (f y)
    have hbound_pt : ∀ᵐ y ∂volume, ∀ s ∈ I,
        ‖f y * kolmogorovOp A₀ B (fun x' ↦ kolmogorovDensity A₀ B x' s y 0) x‖ ≤ bound y :=
      ae_of_all _ fun y s hs ↦ by
        have hs_pos : 0 < s := by linarith [hs.1]
        have hcd_h : ContDiff ℝ 2 (fun x' ↦ kolmogorovDensity A₀ B x' s y 0) := by
          rw [show (fun x' ↦ kolmogorovDensity A₀ B x' s y 0) = fun x' ↦
            gaussDensity ((kolmogorovExp B s).toEuclideanLin y).ofLp (kolmogorovCov A₀ B s) x'.ofLp
            from funext fun x' ↦ kolmogorovDensity_eq_gaussDensity_x hs_pos x' y]
          exact ((contDiff_gaussDensity _ _).comp
            (WithLp.linearEquiv 2 ℝ (KolmogorovIndex m → ℝ)).toContinuousLinearEquiv.contDiff).of_le
            (by simp)
        have h1 := hK₁ s (Set.Ioo_subset_Icc_self hs) y x (Metric.mem_ball_self zero_lt_one)
        have h2 := hK₂ s (Set.Ioo_subset_Icc_self hs) y x (Metric.mem_ball_self zero_lt_one)
        have hcB_nn : 0 ≤ cB := by dsimp only [cB]; positivity
        have hcA_nn : 0 ≤ cA := mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        rw [Real.norm_eq_abs, abs_mul]
        calc |f y| * |kolmogorovOp A₀ B (fun x' ↦ kolmogorovDensity A₀ B x' s y 0) x|
            ≤ (M * (1 + ‖y‖ ^ d)) *
                (cB * ‖iteratedFDeriv ℝ 1 (fun x' ↦ kolmogorovDensity A₀ B x' s y 0) x‖ +
                  cA * ‖iteratedFDeriv ℝ 2 (fun x' ↦ kolmogorovDensity A₀ B x' s y 0) x‖) :=
              mul_le_mul (hb y) (abs_kolmogorovOp_le_iteratedFDeriv A₀ B hcd_h x) (abs_nonneg _)
                (by positivity)
          _ ≤ bound y := by
              have h1' := mul_le_mul_of_nonneg_left h1 hcB_nn
              have h2' := mul_le_mul_of_nonneg_left h2 hcA_nn
              have htot := mul_le_mul_of_nonneg_left (add_le_add h1' h2') hM
              dsimp only [bound]; linarith
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hI_mem hF_meas hF_int hF'_meas
      hbound_pt ((integrable_rpow_neg_card_succ (m := m)).const_mul _) hdiff_pt).2
    refine hmain.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    rw [kolmogorovSemigroup_eq_integral_density hA₀ hB hs]
    exact integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)
  · have hconst : (fun s ↦ kolmogorovSemigroup A₀ B s f x) = fun _ ↦ f 0 :=
      funext fun s ↦ kolmogorovSemigroup_eq_const_of_isEmpty hne hA₀ hB f s x
    have hL0 : kolmogorovOp A₀ B (kolmogorovSemigroup A₀ B t f) x = 0 := by
      rw [not_nonempty_iff] at hne
      rw [kolmogorovOp_apply, multivariateDiffusionGenerator_apply]; simp
    rw [hconst, hL0]; exact hasDerivAt_const t (f 0)

/-- **Kolmogorov heat PDE for bounded measurable observables**: for $t > 0$ and bounded measurable
$f$, $\partial_t (P_t f)(x) = \mathcal{L}(P_t f)(x)$. -/
theorem hasDerivAt_kolmogorovSemigroup_time_of_bounded
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    {f : KolmogorovSpace m → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} (hb : ∀ y, |f y| ≤ M) (x : KolmogorovSpace m) :
    HasDerivAt (fun s ↦ kolmogorovSemigroup A₀ B s f x)
      (kolmogorovOp A₀ B (kolmogorovSemigroup A₀ B t f) x) t :=
  hasDerivAt_kolmogorovSemigroup_time hA₀ hB ht hf_meas ((abs_nonneg (f 0)).trans (hb 0))
    (d := 0) (fun y ↦ (hb y).trans (by linarith [(abs_nonneg (f 0)).trans (hb 0)])) x

private noncomputable def subKolmogorovExpEquiv
    (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ)
    (t : ℝ) (x : KolmogorovSpace m) : KolmogorovSpace m ≃ᵐ KolmogorovSpace m where
  toFun y := x - (kolmogorovExp B t).toEuclideanLin y
  invFun u := (kolmogorovExp B (-t)).toEuclideanLin (x - u)
  left_inv y := by
    simp only [sub_sub_cancel, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      kolmogorovExp_neg_mul, Matrix.toLpLin_one, LinearMap.id_apply]
  right_inv u := by
    simp only [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, mul_kolmogorovExp_neg,
      Matrix.toLpLin_one, LinearMap.id_apply, sub_sub_cancel]
  measurable_toFun := (continuous_const.sub
    (kolmogorovExp B t).toEuclideanLin.continuous_of_finiteDimensional).measurable
  measurable_invFun := ((kolmogorovExp B (-t)).toEuclideanLin.continuous_of_finiteDimensional.comp
    (continuous_const.sub continuous_id)).measurable

private lemma measurePreserving_subKolmogorovExpEquiv
    (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ)
    (t : ℝ) (x : KolmogorovSpace m) :
    MeasurePreserving (subKolmogorovExpEquiv B t x) volume volume := by
  have hL_mp : MeasurePreserving (Matrix.toLin' (kolmogorovExp B t)) volume volume := by
    refine ⟨(LinearMap.continuous_of_finiteDimensional _).measurable, ?_⟩
    have hdet : LinearMap.det (Matrix.toLin' (kolmogorovExp B t)) ≠ 0 := by
      rw [LinearMap.det_toLin', det_kolmogorovExp]; exact one_ne_zero
    rw [Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hdet volume, LinearMap.det_toLin',
      det_kolmogorovExp, inv_one, abs_one, ENNReal.ofReal_one, one_smul]
  have hcomp : (subKolmogorovExpEquiv B t x : KolmogorovSpace m → KolmogorovSpace m) =
      (WithLp.toLp 2) ∘ (fun v ↦ x.ofLp + v) ∘ Neg.neg ∘
        (Matrix.toLin' (kolmogorovExp B t)) ∘ (WithLp.ofLp (p := 2)) := by
    ext y i; simp [subKolmogorovExpEquiv, sub_eq_add_neg, Matrix.toLpLin_apply, Matrix.toLin'_apply]
  rw [hcomp]
  exact (((PiLp.volume_preserving_toLp (ι := KolmogorovIndex m)).comp
    (measurePreserving_add_left volume x.ofLp)).comp
    (Measure.measurePreserving_neg volume)).comp
    (hL_mp.comp (PiLp.volume_preserving_ofLp (ι := KolmogorovIndex m)))

/-- Uniform bound on `‖iteratedFDeriv ℝ k (kolmogorovSemigroup A₀ B t f) y‖` over any compact
interval $[t_1, t_2] \subset (0, \infty)$ for any bounded measurable observable $f$. -/
theorem exists_uniform_iteratedFDeriv_kolmogorovSemigroup_le
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂)
    {f : KolmogorovSpace m → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} (hb : ∀ y, |f y| ≤ M) (k : ℕ) :
    ∃ B_k : ℝ, 0 ≤ B_k ∧ ∀ t ∈ Set.Icc t₁ t₂, ∀ y : KolmogorovSpace m,
      ‖iteratedFDeriv ℝ k (kolmogorovSemigroup A₀ B t f) y‖ ≤ B_k := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hb 0)
  by_cases hne : Nonempty (KolmogorovIndex m)
  · let N : ℕ := Fintype.card (KolmogorovIndex m)
    let L_of := (WithLp.linearEquiv 2 ℝ
      (KolmogorovIndex m → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
    let I_ref : ℝ := ∫ u : KolmogorovSpace m, ((1 : ℝ) + ‖u‖ ^ 2) ^ (-(N + 1 : ℝ))
    have hI_ref_nn : 0 ≤ I_ref := integral_nonneg fun _ ↦ by positivity
    obtain ⟨C_g, hCg_nn, hCg⟩ :=
      exists_uniform_weighted_iteratedFDeriv_gaussDensity_le hA₀ hB ht₁ ht₁₂ k (N + 1)
    refine ⟨M * (C_g * ‖L_of‖ ^ k) * I_ref, by positivity, fun t ht y ↦ ?_⟩
    have ht_pos : 0 < t := lt_of_lt_of_le ht₁ ht.1
    have hcd := contDiff_and_iteratedFDeriv_kolmogorovSemigroup_of_norm_bound hA₀ hB ht_pos
      hf_meas hM (d := 0) (fun z ↦ (hb z).trans (by linarith))
    rw [hcd.2 k y]
    have hmp := measurePreserving_subKolmogorovExpEquiv B t y
    have hdom_int : Integrable (fun z : KolmogorovSpace m ↦
        M * (C_g * ‖L_of‖ ^ k) *
          ((1 : ℝ) + ‖subKolmogorovExpEquiv B t y z‖ ^ 2) ^ (-(N + 1 : ℝ))) volume :=
      (hmp.integrable_comp_of_integrable (integrable_rpow_neg_card_succ (m := m))).const_mul _
    have hpt (z : KolmogorovSpace m) :
        ‖f z • iteratedFDeriv ℝ k (fun x' ↦ kolmogorovDensity A₀ B x' t z 0) y‖ ≤
          M * (C_g * ‖L_of‖ ^ k) *
            ((1 : ℝ) + ‖subKolmogorovExpEquiv B t y z‖ ^ 2) ^ (-(N + 1 : ℝ)) := by
      set u := subKolmogorovExpEquiv B t y z
      have hiter_norm : ‖iteratedFDeriv ℝ k (fun x' ↦ kolmogorovDensity A₀ B x' t z 0) y‖ ≤
          ‖iteratedFDeriv ℝ k (gaussDensity 0 (kolmogorovCov A₀ B t)) u.ofLp‖ * ‖L_of‖ ^ k := by
        rw [iteratedFDeriv_kolmogorovDensity_eq ht_pos k y z]
        have hle := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
          (iteratedFDeriv ℝ k (gaussDensity 0 (kolmogorovCov A₀ B t)) u.ofLp)
          (fun _ : Fin k ↦ L_of)
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
        exact hle
      have h1u_pos : 0 < 1 + ‖u‖ ^ 2 := by positivity
      have hw := hCg t ht u.ofLp
      rw [show dotProduct u.ofLp u.ofLp = ‖u‖ ^ 2 by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]] at hw
      have hrpow : ((1 : ℝ) + ‖u‖ ^ 2) ^ (-(N + 1 : ℝ)) = ((1 + ‖u‖ ^ 2) ^ (N + 1))⁻¹ := by
        rw [show -(N + 1 : ℝ) = -((N + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg h1u_pos.le,
          Real.rpow_natCast]
      have hdiv : ‖iteratedFDeriv ℝ k (gaussDensity 0 (kolmogorovCov A₀ B t)) u.ofLp‖ ≤
          C_g * ((1 + ‖u‖ ^ 2) ^ (N + 1))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos h1u_pos (N + 1)), mul_comm]; exact hw
      rw [norm_smul, Real.norm_eq_abs, hrpow]
      exact (mul_le_mul (hb z) hiter_norm (norm_nonneg _) hM).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiv (by positivity)) hM).trans_eq
          (by ring))
    calc ‖∫ z, f z • iteratedFDeriv ℝ k (fun x' ↦ kolmogorovDensity A₀ B x' t z 0) y‖
        ≤ ∫ z, ‖f z • iteratedFDeriv ℝ k (fun x' ↦ kolmogorovDensity A₀ B x' t z 0) y‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z, M * (C_g * ‖L_of‖ ^ k) *
            ((1 : ℝ) + ‖subKolmogorovExpEquiv B t y z‖ ^ 2) ^ (-(N + 1 : ℝ)) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom_int (ae_of_all _ hpt)
      _ = M * (C_g * ‖L_of‖ ^ k) * I_ref := by
          rw [integral_const_mul,
            hmp.integral_comp (subKolmogorovExpEquiv B t y).measurableEmbedding
              (fun u : KolmogorovSpace m ↦ ((1 : ℝ) + ‖u‖ ^ 2) ^ (-(N + 1 : ℝ)))]
  · rw [not_nonempty_iff] at hne
    have hsub : Subsingleton (KolmogorovSpace m) :=
      ⟨fun a b ↦ by ext i; exact (IsEmpty.false i).elim⟩
    cases k with
    | zero =>
      refine ⟨M, hM, fun t _ y ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact abs_kolmogorovSemigroup_le hA₀ hB hb
    | succ k' =>
      refine ⟨0, le_rfl, fun t _ y ↦ ?_⟩
      have hzero : iteratedFDeriv ℝ (k' + 1) (kolmogorovSemigroup A₀ B t f) y = 0 := by
        ext w; have hw0 : w 0 = 0 := Subsingleton.elim _ _
        simp [ContinuousMultilinearMap.map_coord_zero _ (0 : Fin (k' + 1)) hw0]
      rw [hzero, norm_zero]

/-- Uniform linear spatial growth bound on $\mathcal{L}(P_t f)$ over any compact interval
$[t_1, t_2] \subset (0, \infty)$ for any bounded measurable $f$. -/
theorem norm_kolmogorovOp_kolmogorovSemigroup_le
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂)
    {f : KolmogorovSpace m → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} (hb : ∀ y, |f y| ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc t₁ t₂, ∀ y : KolmogorovSpace m,
      |kolmogorovOp A₀ B (kolmogorovSemigroup A₀ B t f) y| ≤ K * (1 + ‖y‖) := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hb 0)
  obtain ⟨B₁, hB₁_nn, hB₁⟩ :=
    exists_uniform_iteratedFDeriv_kolmogorovSemigroup_le hA₀ hB ht₁ ht₁₂ hf_meas hb 1
  obtain ⟨B₂, hB₂_nn, hB₂⟩ :=
    exists_uniform_iteratedFDeriv_kolmogorovSemigroup_le hA₀ hB ht₁ ht₁₂ hf_meas hb 2
  let cB : ℝ := ‖(kolmogorovDriftMatrix B).toEuclideanLin.toContinuousLinearMap‖ * B₁
  let cA : ℝ := (1 / 2 : ℝ) * (∑ i : Fin (m 0), ∑ j : Fin (m 0), |A₀ i j|) * B₂
  refine ⟨max cB cA, by positivity, fun t ht y ↦ ?_⟩
  have hcd : ContDiff ℝ 2 (kolmogorovSemigroup A₀ B t f) :=
    (contDiff_kolmogorovSemigroup_of_bounded hA₀ hB (lt_of_lt_of_le ht₁ ht.1) hf_meas hM hb).of_le
      (by simp)
  have hA_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin (m 0), ∑ j : Fin (m 0), |A₀ i j| :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hstep : |kolmogorovOp A₀ B (kolmogorovSemigroup A₀ B t f) y| ≤ cB * ‖y‖ + cA := by
    calc |kolmogorovOp A₀ B (kolmogorovSemigroup A₀ B t f) y|
        ≤ ‖(kolmogorovDriftMatrix B).toEuclideanLin.toContinuousLinearMap‖ * ‖y‖ * B₁ +
            (1 / 2 : ℝ) * (∑ i : Fin (m 0), ∑ j : Fin (m 0), |A₀ i j|) * B₂ :=
          (abs_kolmogorovOp_le_iteratedFDeriv A₀ B hcd y).trans
            (add_le_add (mul_le_mul_of_nonneg_left (hB₁ t ht y) (by positivity))
              (mul_le_mul_of_nonneg_left (hB₂ t ht y) hA_nn))
      _ = cB * ‖y‖ + cA := by dsimp only [cB, cA]; ring
  nlinarith [le_max_left cB cA, le_max_right cB cA, norm_nonneg y]

/-! ### 3. Generator–Semigroup Commutation -/

/-- **Generator–semigroup commutation** for positive times: for $s, t > 0$ and bounded measurable
$f$, $\mathcal{L}(P_{s+t} f)(x) = P_s(\mathcal{L}(P_t f))(x)$. -/
theorem kolmogorovOp_kolmogorovSemigroup_comm_pos
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {f : KolmogorovSpace m → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} (hb : ∀ y, |f y| ≤ M) (x : KolmogorovSpace m) :
    kolmogorovOp A₀ B (kolmogorovSemigroup A₀ B (s + t) f) x =
      kolmogorovSemigroup A₀ B s (kolmogorovOp A₀ B (kolmogorovSemigroup A₀ B t f)) x := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hb 0)
  have hprob : IsProbabilityMeasure (kolmogorovMeasure A₀ B s x) :=
    isProbabilityMeasure_kolmogorovMeasure hA₀ hB s x
  have hd_lhs : HasDerivAt (fun τ ↦ kolmogorovSemigroup A₀ B (s + τ) f x)
      (kolmogorovOp A₀ B (kolmogorovSemigroup A₀ B (s + t) f) x) t := by
    have h1 := (hasDerivAt_kolmogorovSemigroup_time_of_bounded hA₀ hB (add_pos hs ht)
      hf_meas hb x).comp t ((hasDerivAt_id t).const_add s)
    simpa only [Function.comp_def, id_eq, mul_one] using h1
  set I : Set ℝ := Set.Ioo (t / 2) (2 * t)
  have hI_mem : I ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  obtain ⟨K, hK_nn, hK⟩ := norm_kolmogorovOp_kolmogorovSemigroup_le hA₀ hB
    (by linarith : 0 < t / 2) (by linarith : t / 2 ≤ 2 * t) hf_meas hb
  have hbound_int : Integrable (fun y : KolmogorovSpace m ↦ K * (1 + ‖y‖))
      (kolmogorovMeasure A₀ B s x) :=
    integrable_kolmogorovMeasure_of_norm_bound hA₀ hB s x (by fun_prop) (C := K) (k := 1) hK_nn
      fun y ↦ by rw [abs_of_nonneg (by positivity), pow_one]
  have hF_meas : ∀ᶠ τ in 𝓝 t,
      AEStronglyMeasurable (kolmogorovSemigroup A₀ B τ f) (kolmogorovMeasure A₀ B s x) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with τ hτ
    exact (contDiff_kolmogorovSemigroup_of_bounded hA₀ hB hτ hf_meas hM
      hb).continuous.aestronglyMeasurable
  have hF_int : Integrable (kolmogorovSemigroup A₀ B t f) (kolmogorovMeasure A₀ B s x) :=
    Integrable.of_bound
      (contDiff_kolmogorovSemigroup_of_bounded hA₀ hB ht hf_meas hM
        hb).continuous.aestronglyMeasurable
      M (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact abs_kolmogorovSemigroup_le hA₀ hB hb)
  have hF'_meas : AEStronglyMeasurable (kolmogorovOp A₀ B (kolmogorovSemigroup A₀ B t f))
      (kolmogorovMeasure A₀ B s x) :=
    (continuous_kolmogorovOp_of_contDiff A₀ B
      ((contDiff_kolmogorovSemigroup_of_bounded hA₀ hB ht hf_meas hM hb).of_le
        (by simp))).aestronglyMeasurable
  have hd_rhs := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hI_mem hF_meas hF_int hF'_meas
    (ae_of_all _ fun y τ hτ ↦ by rw [Real.norm_eq_abs]; exact hK τ (Set.Ioo_subset_Icc_self hτ) y)
    hbound_int
    (ae_of_all _ fun y τ hτ ↦
      hasDerivAt_kolmogorovSemigroup_time_of_bounded hA₀ hB (by linarith [hτ.1]) hf_meas hb y)).2
  have hev : (fun τ ↦ ∫ y, kolmogorovSemigroup A₀ B τ f y ∂(kolmogorovMeasure A₀ B s x)) =ᶠ[𝓝 t]
      fun τ ↦ kolmogorovSemigroup A₀ B (s + τ) f x := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with τ hτ
    have := isProbabilityMeasure_kolmogorovMeasure hA₀ hB (s + τ) x
    have habs : kolmogorovMeasure A₀ B (s + τ) x ≪ volume := by
      rw [kolmogorovMeasure_of_pos _ _ (add_pos hs hτ)]; exact withDensity_absolutelyContinuous _ _
    have hint_f : Integrable f (kolmogorovMeasure A₀ B (s + τ) x) :=
      Integrable.of_bound (hf_meas.mono_ac habs) M
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hb y)
    rw [← kolmogorovSemigroup_apply]
    exact kolmogorovSemigroup_add_time hA₀ hB hs.le hτ.le hint_f
  rw [kolmogorovSemigroup_apply]
  exact hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hev.symm)

private lemma tendsto_finset_sum_pu {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_finset_sum_pu {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_finset_sum_pu {α ι : Type*} [TopologicalSpace α] {x : α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma exists_posDefFactor_kolmogorovForwardCov_opNorm_bound
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ)
    {C_cov : ℝ} (hCcov_nn : 0 ≤ C_cov)
    (hCcov : ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      ∀ i j : KolmogorovIndex m, |kolmogorovForwardCov A₀ B δ i j| ≤ C_cov * δ) :
    ∃ C_S : ℝ, 0 ≤ C_S ∧ ∀ {δ : ℝ} (hδ : 0 < δ), δ ≤ 1 →
      ‖(posDefFactor
        (posDef_kolmogorovForwardCov hA₀ hB hδ)).toEuclideanLin.toContinuousLinearMap‖ ≤
        C_S * Real.sqrt δ := by
  let N_dim : ℕ := Fintype.card (KolmogorovIndex m)
  let C_S : ℝ := Real.sqrt ((N_dim : ℝ) ^ 2 * C_cov)
  refine ⟨C_S, Real.sqrt_nonneg _, fun {δ} hδ hδ1 ↦ ?_⟩
  set S := posDefFactor (posDef_kolmogorovForwardCov hA₀ hB hδ)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  have hsq : ‖S.toEuclideanLin z‖ ^ 2 ≤ (C_S * Real.sqrt δ * ‖z‖) ^ 2 := by
    have h1 : ‖S.toEuclideanLin z‖ ^ 2 =
        dotProduct (S.mulVec z.ofLp) (S.mulVec z.ofLp) := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq, Matrix.toLpLin_apply]
    have hz_dot : dotProduct z.ofLp z.ofLp = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
    have hquad : dotProduct (S.mulVec z.ofLp) (S.mulVec z.ofLp) ≤
        ((N_dim : ℝ) ^ 2 * C_cov * δ) * dotProduct z.ofLp z.ofLp := by
      refine dotProduct_posDefFactor_mulVec_le (posDef_kolmogorovForwardCov hA₀ hB hδ)
        (fun v ↦ ?_) z.ofLp
      refine (dotProduct_mulVec_le_sum_abs _ v).trans (mul_le_mul_of_nonneg_right ?_
        (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
      calc ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m, |kolmogorovForwardCov A₀ B δ i j|
          ≤ ∑ _i : KolmogorovIndex m, ∑ _j : KolmogorovIndex m, (C_cov * δ) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              hCcov δ ⟨hδ, hδ1⟩ i j
        _ = (N_dim : ℝ) ^ 2 * C_cov * δ := by
            simp [N_dim, Finset.sum_const, nsmul_eq_mul]; ring
    have hCS_sq : C_S ^ 2 = (N_dim : ℝ) ^ 2 * C_cov := Real.sq_sqrt (by positivity)
    have hrt_sq : (Real.sqrt δ) ^ 2 = δ := Real.sq_sqrt hδ.le
    rw [← h1, hz_dot] at hquad
    calc ‖S.toEuclideanLin z‖ ^ 2
        ≤ ((N_dim : ℝ) ^ 2 * C_cov * δ) * ‖z‖ ^ 2 := hquad
      _ = (C_S * Real.sqrt δ * ‖z‖) ^ 2 := by
          calc ((N_dim : ℝ) ^ 2 * C_cov * δ) * ‖z‖ ^ 2
              = C_S ^ 2 * (Real.sqrt δ) ^ 2 * ‖z‖ ^ 2 := by rw [hCS_sq, hrt_sq]
            _ = (C_S * Real.sqrt δ * ‖z‖) ^ 2 := by ring
  have hsr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsr

private lemma tendsto_and_bound_semigroup_generator_quotient
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ)
    {H : KolmogorovSpace m → ℝ} (hH : ContDiff ℝ 3 H)
    {B₁ B₂ B₃ : ℝ}
    (hb₁ : ∀ y, ‖fderiv ℝ H y‖ ≤ B₁)
    (hb₂ : ∀ y, ‖iteratedFDeriv ℝ 2 H y‖ ≤ B₂)
    (hb₃ : ∀ y, ‖iteratedFDeriv ℝ 3 H y‖ ≤ B₃) :
    (∀ y : KolmogorovSpace m,
      Tendsto (fun δ ↦ (kolmogorovSemigroup A₀ B δ H y - H y) / δ)
        (𝓝[>] 0) (𝓝 (kolmogorovOp A₀ B H y))) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ y : KolmogorovSpace m,
      |(kolmogorovSemigroup A₀ B δ H y - H y) / δ| ≤ K * (1 + ‖y‖ ^ 3) := by
  have hH2 : ContDiff ℝ 2 H := hH.of_le (by norm_num)
  have hB₁_nn : 0 ≤ B₁ := (norm_nonneg _).trans (hb₁ 0)
  have hB₂_nn : 0 ≤ B₂ := (norm_nonneg _).trans (hb₂ 0)
  have hB₃_nn : 0 ≤ B₃ := (norm_nonneg _).trans (hb₃ 0)
  obtain ⟨C_H, hCH_nn, hbH, _⟩ := norm_bounds_of_bounded_second_deriv hH2 hB₂_nn hb₂
  have hd2_le : ∀ y u v, |fderiv ℝ (fderiv ℝ H) y u v| ≤ B₂ * ‖u‖ * ‖v‖ := fun y u v ↦ by
    have heq : fderiv ℝ (fderiv ℝ H) y u v = iteratedFDeriv ℝ 2 H y ![u, v] := by
      rw [iteratedFDeriv_two_apply]; rfl
    rw [heq, ← Real.norm_eq_abs]
    have hle := (iteratedFDeriv ℝ 2 H y).le_opNorm ![u, v]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    calc ‖iteratedFDeriv ℝ 2 H y ![u, v]‖
        ≤ ‖iteratedFDeriv ℝ 2 H y‖ * (‖u‖ * ‖v‖) := hle
      _ ≤ B₂ * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_right (hb₂ y) (by positivity)
      _ = B₂ * ‖u‖ * ‖v‖ := by ring
  let q_approx (δ : ℝ) (y : KolmogorovSpace m) : ℝ :=
    fderiv ℝ H y (δ⁻¹ • ((kolmogorovExp B (-δ) - 1).toEuclideanLin y)) +
      (1 / (2 * δ)) * fderiv ℝ (fderiv ℝ H) y
        ((kolmogorovExp B (-δ) - 1).toEuclideanLin y)
        ((kolmogorovExp B (-δ) - 1).toEuclideanLin y) +
      (1 / 2 : ℝ) * ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m,
        ((kolmogorovForwardCov A₀ B δ i j) / δ) *
          fderiv ℝ (fderiv ℝ H) y (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)
  have hexp_quot : ∀ {δ : ℝ} (hδ : 0 < δ) (y : KolmogorovSpace m),
      |(kolmogorovSemigroup A₀ B δ H y - H y) / δ - q_approx δ y| ≤
        (B₃ / (6 * δ)) * ∫ z : KolmogorovSpace m,
          ‖(kolmogorovExp B (-δ) - 1).toEuclideanLin y +
            (posDefFactor (posDef_kolmogorovForwardCov hA₀ hB hδ)).toEuclideanLin z‖ ^ 3
          ∂(stdGaussian (KolmogorovSpace m)) := by
    intro δ hδ y
    set a : KolmogorovSpace m := (kolmogorovExp B (-δ) - 1).toEuclideanLin y
    set S := posDefFactor (posDef_kolmogorovForwardCov hA₀ hB hδ)
    let SL := S.toEuclideanLin.toContinuousLinearMap
    let w : KolmogorovSpace m → KolmogorovSpace m := fun z ↦ SL z
    have hint_Hy : Integrable (fun _ : KolmogorovSpace m ↦ H y)
        (stdGaussian (KolmogorovSpace m)) := integrable_const _
    have hint_Hz : Integrable (fun z : KolmogorovSpace m ↦ H (y + (a + w z)))
        (stdGaussian (KolmogorovSpace m)) := by
      have h0 := integrable_comp_affine_stdGaussian hH.continuous hCH_nn hbH (y + a) SL
      refine h0.congr (ae_of_all _ fun z ↦ ?_); dsimp only [w]; rw [add_assoc]
    have hsem : kolmogorovSemigroup A₀ B δ H y - H y =
        ∫ z, (H (y + (a + w z)) - H y) ∂(stdGaussian (KolmogorovSpace m)) := by
      have h1 := kolmogorovSemigroup_eq_integral_stdGaussian hA₀ hB hδ y
        hH.continuous.aestronglyMeasurable
      have harg (z : KolmogorovSpace m) :
          (kolmogorovExp B (-δ)).toEuclideanLin y + S.toEuclideanLin z = y + (a + w z) := by
        dsimp only [a, w, SL]
        rw [LinearMap.coe_toContinuousLinearMap', map_sub (Matrix.toLpLin 2 2),
          LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply]
        abel
      have h1' : kolmogorovSemigroup A₀ B δ H y =
          ∫ z, H (y + (a + w z)) ∂(stdGaussian (KolmogorovSpace m)) := by
        rw [h1]; exact integral_congr_ae (ae_of_all _ fun z ↦ congrArg H (harg z))
      rw [h1', integral_sub hint_Hz hint_Hy, integral_const, probReal_univ, one_smul]
    let T₂ : KolmogorovSpace m → ℝ := fun z ↦
      fderiv ℝ H y (a + w z) + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ H) y (a + w z) (a + w z)
    let c₀ : ℝ := fderiv ℝ H y a + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ H) y a a
    let L_odd : KolmogorovSpace m → ℝ := fun z ↦
      fderiv ℝ H y (w z) +
        (1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ H) y a (w z) + fderiv ℝ (fderiv ℝ H) y (w z) a)
    let Q_even : KolmogorovSpace m → ℝ := fun z ↦
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ H) y (w z) (w z)
    have hL_cont : Continuous L_odd := by
      dsimp only [L_odd]
      exact ((fderiv ℝ H y).continuous.comp SL.continuous).add (continuous_const.mul
        (((fderiv ℝ (fderiv ℝ H) y a).continuous.comp SL.continuous).add
          ((((fderiv ℝ (fderiv ℝ H) y).flip a).continuous.comp SL.continuous))))
    have hL_int : Integrable L_odd (stdGaussian (KolmogorovSpace m)) := by
      refine integrable_stdGaussian_of_norm_bound hL_cont
        (C := (B₁ + B₂ * ‖a‖) * ‖SL‖) (d := 1) (by positivity) fun z ↦ ?_
      dsimp only [L_odd]
      have h1 : |fderiv ℝ H y (w z)| ≤ B₁ * ‖SL‖ * ‖z‖ := by
        rw [← Real.norm_eq_abs]
        calc ‖fderiv ℝ H y (w z)‖ ≤ ‖fderiv ℝ H y‖ * ‖w z‖ := (fderiv ℝ H y).le_opNorm _
          _ ≤ B₁ * (‖SL‖ * ‖z‖) := mul_le_mul (hb₁ y) (SL.le_opNorm z) (norm_nonneg _) hB₁_nn
          _ = B₁ * ‖SL‖ * ‖z‖ := by ring
      have h2 : |fderiv ℝ (fderiv ℝ H) y a (w z)| ≤ B₂ * ‖a‖ * ‖SL‖ * ‖z‖ :=
        (hd2_le y a (w z)).trans
          ((mul_le_mul_of_nonneg_left (SL.le_opNorm z) (by positivity)).trans_eq (by ring))
      have h3 : |fderiv ℝ (fderiv ℝ H) y (w z) a| ≤ B₂ * ‖a‖ * ‖SL‖ * ‖z‖ :=
        (hd2_le y (w z) a).trans
          ((mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (SL.le_opNorm z) hB₂_nn) (norm_nonneg a)).trans_eq (by ring))
      refine (abs_add_le _ _).trans ?_
      have h23 : |(1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ H) y a (w z) +
          fderiv ℝ (fderiv ℝ H) y (w z) a)| ≤ B₂ * ‖a‖ * ‖SL‖ * ‖z‖ := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith [abs_add_le (fderiv ℝ (fderiv ℝ H) y a (w z)) (fderiv ℝ (fderiv ℝ H) y (w z) a)]
      rw [pow_one]
      have hnonneg : 0 ≤ (B₁ + B₂ * ‖a‖) * ‖SL‖ := by positivity
      linarith [show (B₁ + B₂ * ‖a‖) * ‖SL‖ * (1 + ‖z‖) =
        (B₁ + B₂ * ‖a‖) * ‖SL‖ + (B₁ * ‖SL‖ * ‖z‖ + B₂ * ‖a‖ * ‖SL‖ * ‖z‖) by ring]
    have hL_zero : ∫ z, L_odd z ∂(stdGaussian (KolmogorovSpace m)) = 0 := by
      have hodd : (fun z ↦ L_odd (-z)) = fun z ↦ -L_odd z := funext fun z ↦ by
        dsimp only [L_odd, w]
        rw [map_neg SL, map_neg (fderiv ℝ H y), map_neg (fderiv ℝ (fderiv ℝ H) y a),
          map_neg (fderiv ℝ (fderiv ℝ H) y), neg_apply]; ring
      have hneg := integral_stdGaussian_neg_eq (m := m) (f := L_odd)
      rw [hodd, integral_neg] at hneg; linarith
    have hQ_int : Integrable Q_even (stdGaussian (KolmogorovSpace m)) := by
      refine integrable_stdGaussian_of_norm_bound
        (continuous_const.mul ((fderiv ℝ (fderiv ℝ H) y).continuous₂.comp
          (SL.continuous.prodMk SL.continuous)))
        (C := B₂ * ‖SL‖ ^ 2) (d := 2) (by positivity) fun z ↦ ?_
      dsimp only [Q_even]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h1 := hd2_le y (w z) (w z)
      have h2 : ‖w z‖ * ‖w z‖ ≤ (‖SL‖ * ‖z‖) ^ 2 := by
        rw [← sq]; exact pow_le_pow_left₀ (norm_nonneg _) (SL.le_opNorm z) 2
      nlinarith [sq_nonneg ‖SL‖, sq_nonneg ‖z‖]
    have hT₂_split : T₂ = fun z ↦ c₀ + L_odd z + Q_even z := funext fun z ↦ by
      dsimp only [T₂, c₀, L_odd, Q_even]
      rw [map_add (fderiv ℝ H y), map_add (fderiv ℝ (fderiv ℝ H) y),
        add_apply, map_add, map_add]; ring
    have hT₂_int : Integrable T₂ (stdGaussian (KolmogorovSpace m)) := by
      rw [hT₂_split]; exact ((integrable_const _).add hL_int).add hQ_int
    have hQ_val : ∫ z, Q_even z ∂(stdGaussian (KolmogorovSpace m)) =
        (1 / 2 : ℝ) * ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m,
          (kolmogorovForwardCov A₀ B δ i j) *
            fderiv ℝ (fderiv ℝ H) y (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) := by
      dsimp only [Q_even]; rw [integral_const_mul]; congr 1
      have hexp_w (z : KolmogorovSpace m) :
          fderiv ℝ (fderiv ℝ H) y (w z) (w z) =
            ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m,
              ((w z).ofLp i * (w z).ofLp j) *
                fderiv ℝ (fderiv ℝ H) y (EuclideanSpace.single i 1)
                  (EuclideanSpace.single j 1) := by
        have hw_sum : w z = ∑ i : KolmogorovIndex m,
            (w z).ofLp i • EuclideanSpace.single i (1 : ℝ) := by
          ext k; simp [Pi.single_apply]
        calc fderiv ℝ (fderiv ℝ H) y (w z) (w z)
            = fderiv ℝ (fderiv ℝ H) y (∑ i, (w z).ofLp i • EuclideanSpace.single i 1) (w z) := by
              rw [← hw_sum]
          _ = ∑ i, (w z).ofLp i * fderiv ℝ (fderiv ℝ H) y (EuclideanSpace.single i 1) (w z) := by
              rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul, smul_apply, smul_eq_mul]
          _ = ∑ i, ∑ j, ((w z).ofLp i * (w z).ofLp j) *
                fderiv ℝ (fderiv ℝ H) y (EuclideanSpace.single i 1)
                  (EuclideanSpace.single j 1) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hinner : fderiv ℝ (fderiv ℝ H) y (EuclideanSpace.single i 1) (w z) =
                  ∑ j, (w z).ofLp j *
                    fderiv ℝ (fderiv ℝ H) y (EuclideanSpace.single i 1)
                      (EuclideanSpace.single j 1) := by
                conv_lhs => rw [hw_sum]
                rw [map_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [map_smul, smul_eq_mul]
              rw [hinner, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hexp_w]
      have hint_ij (i j : KolmogorovIndex m) :
          Integrable (fun z ↦ ((w z).ofLp i * (w z).ofLp j) *
            fderiv ℝ (fderiv ℝ H) y (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1))
            (stdGaussian (KolmogorovSpace m)) := by
        refine integrable_stdGaussian_of_norm_bound
          (((PiLp.continuous_apply 2 _ i).comp SL.continuous).mul
            ((PiLp.continuous_apply 2 _ j).comp SL.continuous) |>.mul continuous_const)
          (C := ‖SL‖ ^ 2 * |fderiv ℝ (fderiv ℝ H) y (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)|)
          (d := 2) (by positivity) fun z ↦ ?_
        rw [abs_mul, abs_mul]
        have hwi : |(w z).ofLp i| ≤ ‖SL‖ * ‖z‖ :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (w z) i).trans (SL.le_opNorm z)
        have hwj : |(w z).ofLp j| ≤ ‖SL‖ * ‖z‖ :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (w z) j).trans (SL.le_opNorm z)
        have hsq : |(w z).ofLp i| * |(w z).ofLp j| ≤ ‖SL‖ ^ 2 * (1 + ‖z‖ ^ 2) := by
          have h1 : |(w z).ofLp i| * |(w z).ofLp j| ≤ (‖SL‖ * ‖z‖) ^ 2 := by
            rw [sq]; exact mul_le_mul hwi hwj (abs_nonneg _) (by positivity)
          nlinarith [sq_nonneg ‖SL‖, sq_nonneg ‖z‖]
        exact (mul_le_mul_of_nonneg_right hsq (abs_nonneg _)).trans_eq (by ring)
      rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_mul_const]; congr 1
      have hcov_eq := integral_stdGaussian_mul_coord S i j
      rw [posDefFactor_mul_transpose] at hcov_eq
      exact hcov_eq
    have hT₂_val : ∫ z, T₂ z ∂(stdGaussian (KolmogorovSpace m)) = δ * q_approx δ y := by
      have hint_cL : Integrable (fun z ↦ c₀ + L_odd z) (stdGaussian (KolmogorovSpace m)) :=
        (integrable_const c₀).add hL_int
      rw [hT₂_split, integral_add hint_cL hQ_int, integral_add (integrable_const c₀) hL_int,
        integral_const, probReal_univ, one_smul, hL_zero, add_zero, hQ_val]
      dsimp only [c₀, q_approx, a]
      have hδ_ne : δ ≠ 0 := hδ.ne'
      have hsum_div : ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m,
            (kolmogorovForwardCov A₀ B δ i j / δ) *
              fderiv ℝ (fderiv ℝ H) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          δ⁻¹ * ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m,
            kolmogorovForwardCov A₀ B δ i j *
              fderiv ℝ (fderiv ℝ H) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [map_smul, smul_eq_mul, hsum_div]; field_simp
    have hint_rem : Integrable (fun z : KolmogorovSpace m ↦ (B₃ / 6) * ‖a + w z‖ ^ 3)
        (stdGaussian (KolmogorovSpace m)) :=
      (integrable_and_integral_norm_affine_cube_le a SL
        (norm_nonneg a) (norm_nonneg SL) le_rfl le_rfl).1.const_mul _
    have hint_sub : Integrable (fun z ↦ H (y + (a + w z)) - H y)
        (stdGaussian (KolmogorovSpace m)) := hint_Hz.sub hint_Hy
    have hnum_bound : |kolmogorovSemigroup A₀ B δ H y - H y - δ * q_approx δ y| ≤
        (B₃ / 6) * ∫ z : KolmogorovSpace m, ‖a + w z‖ ^ 3 ∂(stdGaussian (KolmogorovSpace m)) := by
      rw [hsem, ← hT₂_val, ← integral_sub hint_sub hT₂_int,
        ← Real.norm_eq_abs, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint_rem
          (ae_of_all _ fun z ↦ ?_))
      dsimp only [T₂]
      rw [Real.norm_eq_abs, show H (y + (a + w z)) - H y -
          (fderiv ℝ H y (a + w z) + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ H) y (a + w z) (a + w z)) =
        H (y + (a + w z)) -
          (H y + fderiv ℝ H y (a + w z) +
            (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ H) y (a + w z) (a + w z)) by ring]
      exact taylor_two_line_bound hH hb₃ y (a + w z)
    have hdiv_eq : (kolmogorovSemigroup A₀ B δ H y - H y) / δ - q_approx δ y =
        (kolmogorovSemigroup A₀ B δ H y - H y - δ * q_approx δ y) / δ := by
      have hδ_ne : δ ≠ 0 := hδ.ne'; field_simp
    rw [hdiv_eq, abs_div, abs_of_pos hδ]
    calc |kolmogorovSemigroup A₀ B δ H y - H y - δ * q_approx δ y| / δ
        ≤ ((B₃ / 6) * ∫ z, ‖a + w z‖ ^ 3 ∂(stdGaussian (KolmogorovSpace m))) / δ :=
          div_le_div_of_nonneg_right hnum_bound hδ.le
      _ = (B₃ / (6 * δ)) * ∫ z, ‖a + w z‖ ^ 3 ∂(stdGaussian (KolmogorovSpace m)) := by ring
  have hE_coord_deriv (y : KolmogorovSpace m) (i : KolmogorovIndex m) :
      HasDerivAt (fun δ : ℝ ↦ ((kolmogorovExp B (-δ)).toEuclideanLin y).ofLp i)
        (((kolmogorovDriftMatrix B)ᵀ.toEuclideanLin y).ofLp i) 0 := by
    have hfun : (fun δ : ℝ ↦ ((kolmogorovExp B (-δ)).toEuclideanLin y).ofLp i) =
        fun δ ↦ ∑ j : KolmogorovIndex m, kolmogorovExp B (-δ) i j * y.ofLp j :=
      funext fun δ ↦ by simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hfun]
    have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (hasDerivAt_kolmogorovExp_neg_apply B 0 i j).mul_const (y.ofLp j)
    refine hsum.congr_deriv ?_
    simp only [neg_zero, kolmogorovExp_zero, Matrix.mul_one, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
  have hE_slope_tend (y : KolmogorovSpace m) :
      Tendsto (fun δ : ℝ ↦ δ⁻¹ • ((kolmogorovExp B (-δ) - 1).toEuclideanLin y))
        (𝓝[>] 0) (𝓝 ((kolmogorovDriftMatrix B)ᵀ.toEuclideanLin y)) := by
    have hpi : Tendsto (fun δ : ℝ ↦ fun i : KolmogorovIndex m ↦
          δ⁻¹ * ((kolmogorovExp B (-δ) - 1).toEuclideanLin y).ofLp i)
        (𝓝[>] 0) (𝓝 fun i ↦ ((kolmogorovDriftMatrix B)ᵀ.toEuclideanLin y).ofLp i) :=
      tendsto_pi_nhds.mpr fun i ↦ by
        have hs := (hasDerivAt_iff_tendsto_slope_zero.mp (hE_coord_deriv y i)).mono_left
          (nhdsGT_le_nhdsNE (0 : ℝ))
        refine hs.congr fun δ ↦ ?_
        simp [smul_eq_mul, Matrix.toLpLin_apply]
    exact (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp hpi
  obtain ⟨C_E, hCE_nn, hCE⟩ := exists_kolmogorovExp_sub_one_bound (m := m) B
  have hCfwd_slope_tend (i j : KolmogorovIndex m) :
      Tendsto (fun δ : ℝ ↦ kolmogorovForwardCov A₀ B δ i j / δ)
        (𝓝[>] 0) (𝓝 (kolmogorovDiffMatrix A₀ i j)) := by
    have hd := hasDerivAt_kolmogorovForwardCov_apply A₀ B 0 i j
    simp only [neg_zero, kolmogorovExp_zero, Matrix.one_mul, Matrix.transpose_one,
      Matrix.mul_one] at hd
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
    refine hs.congr fun δ ↦ ?_
    simp [smul_eq_mul, div_eq_inv_mul]
  obtain ⟨C_cov, hCcov_nn, hCcov⟩ := exists_kolmogorovForwardCov_bound (m := m) A₀ B
  obtain ⟨C_S, hCS_nn, hS_opNorm⟩ :=
    exists_posDefFactor_kolmogorovForwardCov_opNorm_bound hA₀ hB hCcov_nn hCcov
  let N_dim : ℕ := Fintype.card (KolmogorovIndex m)
  let I_z3 : ℝ := ∫ z : KolmogorovSpace m, (1 + ‖z‖ ^ 3) ∂(stdGaussian (KolmogorovSpace m))
  have hI_z3_nn : 0 ≤ I_z3 := integral_nonneg fun _ ↦ by positivity
  let C_m3 : ℝ := 16 * (C_E + C_S) ^ 3 * I_z3
  have hrem_bound : ∀ {δ : ℝ} (hδ : 0 < δ), δ ≤ 1 → ∀ y : KolmogorovSpace m,
      (B₃ / (6 * δ)) * ∫ z : KolmogorovSpace m,
        ‖(kolmogorovExp B (-δ) - 1).toEuclideanLin y +
          (posDefFactor (posDef_kolmogorovForwardCov hA₀ hB hδ)).toEuclideanLin z‖ ^ 3
        ∂(stdGaussian (KolmogorovSpace m)) ≤
      (B₃ / 6) * C_m3 * Real.sqrt δ * (1 + ‖y‖ ^ 3) := by
    intro δ hδ hδ1 y
    set SL :=
      (posDefFactor (posDef_kolmogorovForwardCov hA₀ hB hδ)).toEuclideanLin.toContinuousLinearMap
    have hδ_le_rt : δ ≤ Real.sqrt δ := by
      have hsq : δ ^ 2 ≤ (Real.sqrt δ) ^ 2 := by rw [Real.sq_sqrt hδ.le]; nlinarith
      have hsr := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hδ.le, Real.sqrt_sq (Real.sqrt_nonneg _)] at hsr
    have ha_le : ‖(kolmogorovExp B (-δ) - 1).toEuclideanLin y‖ ≤
        C_E * Real.sqrt δ * (1 + ‖y‖) := by
      calc ‖(kolmogorovExp B (-δ) - 1).toEuclideanLin y‖
          ≤ C_E * δ * ‖y‖ := hCE δ ⟨hδ.le, hδ1⟩ y
        _ ≤ (C_E * Real.sqrt δ) * (1 + ‖y‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hδ_le_rt hCE_nn)
              (by linarith [norm_nonneg y]) (norm_nonneg _) (by positivity)
        _ = C_E * Real.sqrt δ * (1 + ‖y‖) := by ring
    have hSL_le : ‖SL‖ ≤ C_S * Real.sqrt δ * (1 + ‖y‖) :=
      (hS_opNorm hδ hδ1).trans
        (le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg y]))
    have hint_le := (integrable_and_integral_norm_affine_cube_le
      ((kolmogorovExp B (-δ) - 1).toEuclideanLin y) SL
      (by positivity) (by positivity) ha_le hSL_le).2
    have hy3 : (1 + ‖y‖) ^ 3 ≤ 4 * (1 + ‖y‖ ^ 3) := by
      have h : 0 ≤ (‖y‖ - 1) ^ 2 * (3 * ‖y‖ + 3) := by positivity
      linarith [show (‖y‖ - 1) ^ 2 * (3 * ‖y‖ + 3) = 4 * (1 + ‖y‖ ^ 3) - (1 + ‖y‖) ^ 3 by ring]
    have hrt3 : (Real.sqrt δ) ^ 3 = δ * Real.sqrt δ := by
      calc (Real.sqrt δ) ^ 3 = (Real.sqrt δ) ^ 2 * Real.sqrt δ := by ring
        _ = δ * Real.sqrt δ := by rw [Real.sq_sqrt hδ.le]
    have hδ_ne : δ ≠ 0 := hδ.ne'
    calc (B₃ / (6 * δ)) * ∫ z, ‖(kolmogorovExp B (-δ) - 1).toEuclideanLin y + SL z‖ ^ 3
            ∂(stdGaussian (KolmogorovSpace m))
        ≤ (B₃ / (6 * δ)) * (4 * (C_E * Real.sqrt δ * (1 + ‖y‖) +
            C_S * Real.sqrt δ * (1 + ‖y‖)) ^ 3 * I_z3) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (B₃ / 6) * (4 * (C_E + C_S) ^ 3 * I_z3 * (1 + ‖y‖) ^ 3) * Real.sqrt δ := by
          have hexp : (C_E * Real.sqrt δ * (1 + ‖y‖) + C_S * Real.sqrt δ * (1 + ‖y‖)) ^ 3 =
              (C_E + C_S) ^ 3 * (Real.sqrt δ) ^ 3 * (1 + ‖y‖) ^ 3 := by ring
          rw [hexp, hrt3]; field_simp
      _ ≤ (B₃ / 6) * (4 * (C_E + C_S) ^ 3 * I_z3 * (4 * (1 + ‖y‖ ^ 3))) * Real.sqrt δ := by
          gcongr
      _ = (B₃ / 6) * C_m3 * Real.sqrt δ * (1 + ‖y‖ ^ 3) := by
          dsimp only [C_m3]; ring
  have hterm2_le : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ y : KolmogorovSpace m,
      |(1 / (2 * δ)) * fderiv ℝ (fderiv ℝ H) y
        ((kolmogorovExp B (-δ) - 1).toEuclideanLin y)
        ((kolmogorovExp B (-δ) - 1).toEuclideanLin y)| ≤
      (1 / 2 : ℝ) * B₂ * C_E ^ 2 * ‖y‖ ^ 2 * δ := by
    intro δ hδ hδ1 y
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * δ))]
    have h1 := hd2_le y ((kolmogorovExp B (-δ) - 1).toEuclideanLin y)
      ((kolmogorovExp B (-δ) - 1).toEuclideanLin y)
    have h2 := hCE δ ⟨hδ.le, hδ1⟩ y
    have hsq : ‖(kolmogorovExp B (-δ) - 1).toEuclideanLin y‖ *
        ‖(kolmogorovExp B (-δ) - 1).toEuclideanLin y‖ ≤ (C_E * δ * ‖y‖) ^ 2 := by
      rw [← sq]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hδ_ne : δ ≠ 0 := hδ.ne'
    calc 1 / (2 * δ) * |fderiv ℝ (fderiv ℝ H) y _ _|
        ≤ 1 / (2 * δ) * (B₂ * (C_E * δ * ‖y‖) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq hB₂_nn))
            (by positivity)
      _ = (1 / 2 : ℝ) * B₂ * C_E ^ 2 * ‖y‖ ^ 2 * δ := by field_simp
  refine ⟨fun y ↦ ?_, ?_⟩
  · -- Part A: pointwise convergence (P_δ H(y) - H(y)) / δ → L H(y) as δ → 0⁺
    have hq_tend : Tendsto (fun δ ↦ q_approx δ y) (𝓝[>] 0) (𝓝 (kolmogorovOp A₀ B H y)) := by
      have ht1 : Tendsto
          (fun δ ↦ fderiv ℝ H y (δ⁻¹ • ((kolmogorovExp B (-δ) - 1).toEuclideanLin y)))
          (𝓝[>] 0) (𝓝 (fderiv ℝ H y ((kolmogorovDriftMatrix B)ᵀ.toEuclideanLin y))) :=
        ((fderiv ℝ H y).continuous.tendsto _).comp (hE_slope_tend y)
      have ht2 : Tendsto (fun δ ↦ (1 / (2 * δ)) * fderiv ℝ (fderiv ℝ H) y
            ((kolmogorovExp B (-δ) - 1).toEuclideanLin y)
            ((kolmogorovExp B (-δ) - 1).toEuclideanLin y))
          (𝓝[>] 0) (𝓝 0) := by
        have hdom : Tendsto (fun δ : ℝ ↦ (1 / 2 : ℝ) * B₂ * C_E ^ 2 * ‖y‖ ^ 2 * δ)
            (𝓝[>] 0) (𝓝 0) := by
          have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) :=
            (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
          simpa only [mul_zero] using hid.const_mul ((1 / 2 : ℝ) * B₂ * C_E ^ 2 * ‖y‖ ^ 2)
        refine squeeze_zero_norm' ?_ hdom
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
        rw [Real.norm_eq_abs]; exact hterm2_le hδ.1 hδ.2.le y
      have ht3 : Tendsto (fun δ ↦ (1 / 2 : ℝ) * ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m,
            ((kolmogorovForwardCov A₀ B δ i j) / δ) *
              fderiv ℝ (fderiv ℝ H) y (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1))
          (𝓝[>] 0)
          (𝓝 ((1 / 2 : ℝ) * ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m,
            kolmogorovDiffMatrix A₀ i j *
              fderiv ℝ (fderiv ℝ H) y (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1))) :=
        tendsto_const_nhds.mul (tendsto_finset_sum_pu Finset.univ fun i _ ↦
          tendsto_finset_sum_pu Finset.univ fun j _ ↦
            (hCfwd_slope_tend i j).mul tendsto_const_nhds)
      have hsum_lim := (ht1.add ht2).add ht3
      rw [add_zero] at hsum_lim
      have hlim_eq : fderiv ℝ H y ((kolmogorovDriftMatrix B)ᵀ.toEuclideanLin y) +
          (1 / 2 : ℝ) * ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m,
            kolmogorovDiffMatrix A₀ i j *
              fderiv ℝ (fderiv ℝ H) y (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) = kolmogorovOp A₀ B H y := by
        rw [kolmogorovOp_eq_fderiv A₀ B hH2 y]
        congr 1
        · rw [real_inner_comm, inner_toEuclideanLin_transpose_right_pu, inner_gradient_left]
        · congr 1
          rw [Fintype.sum_sigma, Finset.sum_eq_single (0 : Fin (r + 1))]
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Fintype.sum_sigma, Finset.sum_eq_single (0 : Fin (r + 1))]
            · refine Finset.sum_congr rfl fun j _ ↦ ?_; simp
            · intro k _ hk; refine Finset.sum_eq_zero fun j _ ↦ ?_
              simp [kolmogorovDiffMatrix_def, hk]
            · intro h0; exact (h0 (Finset.mem_univ _)).elim
          · intro k _ hk
            refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
            simp [kolmogorovDiffMatrix_def, hk]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
      rwa [← hlim_eq]
    have hrem_tend : Tendsto (fun δ ↦ (kolmogorovSemigroup A₀ B δ H y - H y) / δ - q_approx δ y)
        (𝓝[>] 0) (𝓝 0) := by
      have hdom : Tendsto (fun δ : ℝ ↦ (B₃ / 6) * C_m3 * (1 + ‖y‖ ^ 3) * Real.sqrt δ)
          (𝓝[>] 0) (𝓝 0) := by
        simpa only [Real.sqrt_zero, mul_zero] using
          ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul
            ((B₃ / 6) * C_m3 * (1 + ‖y‖ ^ 3))
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
      rw [Real.norm_eq_abs]
      exact (hexp_quot hδ.1 y).trans
        ((hrem_bound hδ.1 hδ.2.le y).trans_eq (mul_right_comm _ (Real.sqrt δ) _))
    have htot := hrem_tend.add hq_tend
    rw [zero_add] at htot
    exact htot.congr fun δ ↦ sub_add_cancel _ _
  · -- Part B: uniform polynomial bound on δ ∈ (0, 1]
    let c₁ : ℝ := B₁ * C_E
    let c₂ : ℝ := (1 / 2 : ℝ) * B₂ * C_E ^ 2
    let c₃ : ℝ := (1 / 2 : ℝ) * (N_dim : ℝ) ^ 2 * C_cov * B₂
    let c₄ : ℝ := (B₃ / 6) * C_m3
    refine ⟨2 * (c₁ + c₂ + c₃ + c₄), by positivity, fun δ hδ y ↦ ?_⟩
    have hq_le : |q_approx δ y| ≤ (c₁ + c₂ + c₃) * (1 + ‖y‖ ^ 3) := by
      have hδ_ne : δ ≠ 0 := hδ.1.ne'
      have ht1 : |fderiv ℝ H y (δ⁻¹ • ((kolmogorovExp B (-δ) - 1).toEuclideanLin y))| ≤
          c₁ * ‖y‖ := by
        rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hδ.1]
        calc δ⁻¹ * |fderiv ℝ H y ((kolmogorovExp B (-δ) - 1).toEuclideanLin y)|
            ≤ δ⁻¹ * (B₁ * (C_E * δ * ‖y‖)) := by
              refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ.1.le)
              rw [← Real.norm_eq_abs]
              exact ((fderiv ℝ H y).le_opNorm _).trans
                (mul_le_mul (hb₁ y) (hCE δ ⟨hδ.1.le, hδ.2⟩ y) (norm_nonneg _) hB₁_nn)
          _ = c₁ * ‖y‖ := by dsimp only [c₁]; field_simp
      have ht2 : |(1 / (2 * δ)) * fderiv ℝ (fderiv ℝ H) y
            ((kolmogorovExp B (-δ) - 1).toEuclideanLin y)
            ((kolmogorovExp B (-δ) - 1).toEuclideanLin y)| ≤ c₂ * ‖y‖ ^ 2 := by
        calc |(1 / (2 * δ)) * fderiv ℝ (fderiv ℝ H) y _ _|
            ≤ (c₂ * ‖y‖ ^ 2) * δ := hterm2_le hδ.1 hδ.2 y
          _ ≤ (c₂ * ‖y‖ ^ 2) * 1 := mul_le_mul_of_nonneg_left hδ.2 (by positivity)
          _ = c₂ * ‖y‖ ^ 2 := mul_one _
      have ht3 : |(1 / 2 : ℝ) * ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m,
            ((kolmogorovForwardCov A₀ B δ i j) / δ) *
              fderiv ℝ (fderiv ℝ H) y (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)| ≤ c₃ := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have hsum_le : |∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m,
              ((kolmogorovForwardCov A₀ B δ i j) / δ) *
                fderiv ℝ (fderiv ℝ H) y (EuclideanSpace.single i 1)
                  (EuclideanSpace.single j 1)| ≤
            (N_dim : ℝ) ^ 2 * C_cov * B₂ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ i : KolmogorovIndex m, |∑ j : KolmogorovIndex m, _|
              ≤ ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m,
                  |((kolmogorovForwardCov A₀ B δ i j) / δ) *
                    fderiv ℝ (fderiv ℝ H) y (EuclideanSpace.single i 1)
                      (EuclideanSpace.single j 1)| :=
                Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : KolmogorovIndex m, ∑ _j : KolmogorovIndex m, (C_cov * B₂) := by
                refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
                rw [abs_mul, abs_div, abs_of_pos hδ.1]
                have hcov1 : |kolmogorovForwardCov A₀ B δ i j| / δ ≤ C_cov := by
                  rw [div_le_iff₀ hδ.1]; exact hCcov δ hδ i j
                have hd2_1 : |fderiv ℝ (fderiv ℝ H) y (EuclideanSpace.single i 1)
                    (EuclideanSpace.single j 1)| ≤ B₂ := by
                  have hni : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
                    (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 _
                  have hnj : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 :=
                    (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 _
                  simpa [hni, hnj] using hd2_le y (EuclideanSpace.single i 1)
                    (EuclideanSpace.single j 1)
                exact mul_le_mul hcov1 hd2_1 (abs_nonneg _) hCcov_nn
            _ = (N_dim : ℝ) ^ 2 * C_cov * B₂ := by
                simp [N_dim, Finset.sum_const, nsmul_eq_mul]; ring
        calc (1 / 2 : ℝ) * |∑ i, ∑ j, _| ≤ (1 / 2 : ℝ) * ((N_dim : ℝ) ^ 2 * C_cov * B₂) :=
              mul_le_mul_of_nonneg_left hsum_le (by norm_num)
          _ = c₃ := by dsimp only [c₃]; ring
      have hy_poly : ‖y‖ ^ 2 + ‖y‖ ≤ 1 + ‖y‖ ^ 3 := by
        have h : 0 ≤ (‖y‖ - 1) ^ 2 * (‖y‖ + 1) := by positivity
        linarith [show (‖y‖ - 1) ^ 2 * (‖y‖ + 1) = ‖y‖ ^ 3 - ‖y‖ ^ 2 - ‖y‖ + 1 by ring]
      have hsum_c : c₁ * ‖y‖ + c₂ * ‖y‖ ^ 2 + c₃ ≤ (c₁ + c₂ + c₃) * (1 + ‖y‖ ^ 3) := by
        have hc1_nn : 0 ≤ c₁ := by dsimp only [c₁]; positivity
        have hc2_nn : 0 ≤ c₂ := by dsimp only [c₂]; positivity
        have hc3_nn : 0 ≤ c₃ := by dsimp only [c₃]; positivity
        have h1 : c₁ * ‖y‖ ≤ c₁ * (1 + ‖y‖ ^ 3) :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖y‖]) hc1_nn
        have h2 : c₂ * ‖y‖ ^ 2 ≤ c₂ * (1 + ‖y‖ ^ 3) :=
          mul_le_mul_of_nonneg_left (by linarith [norm_nonneg y]) hc2_nn
        have h3 : c₃ ≤ c₃ * (1 + ‖y‖ ^ 3) :=
          le_mul_of_one_le_right hc3_nn (by linarith [pow_nonneg (norm_nonneg y) 3])
        linarith
      dsimp only [q_approx]
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
        ((add_le_add (add_le_add ht1 ht2) ht3).trans hsum_c)
    have hrem1 : |(kolmogorovSemigroup A₀ B δ H y - H y) / δ - q_approx δ y| ≤
        c₄ * (1 + ‖y‖ ^ 3) := by
      have hrt1 : Real.sqrt δ ≤ 1 := by simpa using Real.sqrt_le_sqrt hδ.2
      calc |(kolmogorovSemigroup A₀ B δ H y - H y) / δ - q_approx δ y|
          ≤ (B₃ / 6) * C_m3 * Real.sqrt δ * (1 + ‖y‖ ^ 3) :=
            (hexp_quot hδ.1 y).trans (hrem_bound hδ.1 hδ.2 y)
        _ = (c₄ * (1 + ‖y‖ ^ 3)) * Real.sqrt δ := by dsimp only [c₄]; ring
        _ ≤ (c₄ * (1 + ‖y‖ ^ 3)) * 1 := mul_le_mul_of_nonneg_left hrt1 (by positivity)
        _ = c₄ * (1 + ‖y‖ ^ 3) := mul_one _
    have htri := abs_sub_le ((kolmogorovSemigroup A₀ B δ H y - H y) / δ) (q_approx δ y) 0
    simp only [sub_zero] at htri
    have hc_nn : 0 ≤ (c₁ + c₂ + c₃ + c₄) * (1 + ‖y‖ ^ 3) := by
      dsimp only [c₁, c₂, c₃, c₄]; positivity
    linarith [show 2 * (c₁ + c₂ + c₃ + c₄) * (1 + ‖y‖ ^ 3) =
      2 * ((c₁ + c₂ + c₃ + c₄) * (1 + ‖y‖ ^ 3)) by ring,
      show (c₁ + c₂ + c₃) * (1 + ‖y‖ ^ 3) + c₄ * (1 + ‖y‖ ^ 3) =
      (c₁ + c₂ + c₃ + c₄) * (1 + ‖y‖ ^ 3) by ring]

/-- **Generator–semigroup commutation for $C^3$ bounded-derivative observables**: for all $s \ge 0$
and $H \in C^3$ with bounded $0$-th, $1$-st, $2$-nd, and $3$-rd derivatives,
$\mathcal{L}(P_s H)(x) = P_s(\mathcal{L} H)(x)$. -/
theorem kolmogorovOp_kolmogorovSemigroup_comm_of_contDiff_bounded
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ)
    {s : ℝ} (hs : 0 ≤ s)
    {H : KolmogorovSpace m → ℝ} (hH : ContDiff ℝ 3 H)
    {B₀ B₁ B₂ B₃ : ℝ}
    (hb₀ : ∀ y, |H y| ≤ B₀)
    (hb₁ : ∀ y, ‖fderiv ℝ H y‖ ≤ B₁)
    (hb₂ : ∀ y, ‖iteratedFDeriv ℝ 2 H y‖ ≤ B₂)
    (hb₃ : ∀ y, ‖iteratedFDeriv ℝ 3 H y‖ ≤ B₃)
    (x : KolmogorovSpace m) :
    kolmogorovOp A₀ B (kolmogorovSemigroup A₀ B s H) x =
      kolmogorovSemigroup A₀ B s (kolmogorovOp A₀ B H) x := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have h0 : kolmogorovSemigroup A₀ B 0 H = H := funext fun y ↦ kolmogorovSemigroup_zero A₀ B H y
    rw [h0, kolmogorovSemigroup_zero]
  · have hB₀_nn : 0 ≤ B₀ := (abs_nonneg (H 0)).trans (hb₀ 0)
    have hH2 : ContDiff ℝ 2 H := hH.of_le (by norm_num)
    have hd_lhs : HasDerivAt (fun τ ↦ kolmogorovSemigroup A₀ B τ H x)
        (kolmogorovOp A₀ B (kolmogorovSemigroup A₀ B s H) x) s :=
      hasDerivAt_kolmogorovSemigroup_time_of_bounded hA₀ hB hs_pos
        hH.continuous.aestronglyMeasurable hb₀ x
    have hslope_lhs : Tendsto (fun δ : ℝ ↦
          (kolmogorovSemigroup A₀ B (s + δ) H x - kolmogorovSemigroup A₀ B s H x) / δ)
        (𝓝[>] 0) (𝓝 (kolmogorovOp A₀ B (kolmogorovSemigroup A₀ B s H) x)) := by
      have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hd_lhs).mono_left
        (nhdsGT_le_nhdsNE (0 : ℝ))
      refine h1.congr fun δ ↦ ?_
      simp [smul_eq_mul, div_eq_inv_mul]
    obtain ⟨htend_pt, K_dom, hK_nn, hK_dom⟩ :=
      tendsto_and_bound_semigroup_generator_quotient hA₀ hB hH hb₁ hb₂ hb₃
    have hdom_int : Integrable (fun y : KolmogorovSpace m ↦ K_dom * (1 + ‖y‖ ^ 3))
        (kolmogorovMeasure A₀ B s x) :=
      integrable_kolmogorovMeasure_of_norm_bound hA₀ hB s x (by fun_prop) (C := K_dom) (k := 3)
        hK_nn fun y ↦ by rw [abs_of_nonneg (by positivity)]
    have hslope_rhs : Tendsto (fun δ : ℝ ↦
          ∫ y, (kolmogorovSemigroup A₀ B δ H y - H y) / δ ∂(kolmogorovMeasure A₀ B s x))
        (𝓝[>] 0) (𝓝 (kolmogorovSemigroup A₀ B s (kolmogorovOp A₀ B H) x)) := by
      rw [kolmogorovSemigroup_apply]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y ↦ K_dom * (1 + ‖y‖ ^ 3))
        ?_ ?_ hdom_int (ae_of_all _ htend_pt)
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
        have hcont_δ : Continuous (kolmogorovSemigroup A₀ B δ H) :=
          (contDiff_kolmogorovSemigroup_of_bounded hA₀ hB hδ.1 hH.continuous.aestronglyMeasurable
            hB₀_nn hb₀).continuous
        exact ((hcont_δ.sub hH.continuous).div_const δ).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
        exact ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]; exact hK_dom δ ⟨hδ.1, hδ.2.le⟩ y
    have hev : (fun δ : ℝ ↦
          ∫ y, (kolmogorovSemigroup A₀ B δ H y - H y) / δ ∂(kolmogorovMeasure A₀ B s x)) =ᶠ[𝓝[>] 0]
        fun δ : ℝ ↦
          (kolmogorovSemigroup A₀ B (s + δ) H x - kolmogorovSemigroup A₀ B s H x) / δ := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
      have _ := isProbabilityMeasure_kolmogorovMeasure hA₀ hB s x
      have _ := isProbabilityMeasure_kolmogorovMeasure hA₀ hB (s + δ) x
      have hint_Pδ : Integrable (kolmogorovSemigroup A₀ B δ H) (kolmogorovMeasure A₀ B s x) :=
        Integrable.of_bound
          (contDiff_kolmogorovSemigroup_of_bounded hA₀ hB hδ.1 hH.continuous.aestronglyMeasurable
            hB₀_nn hb₀).continuous.aestronglyMeasurable
          B₀ (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs]; exact abs_kolmogorovSemigroup_le hA₀ hB hb₀)
      have hint_H : Integrable H (kolmogorovMeasure A₀ B s x) :=
        Integrable.of_bound hH.continuous.aestronglyMeasurable B₀
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hb₀ y)
      have hint_H_sd : Integrable H (kolmogorovMeasure A₀ B (s + δ) x) :=
        Integrable.of_bound hH.continuous.aestronglyMeasurable B₀
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hb₀ y)
      simp_rw [div_eq_inv_mul]
      rw [integral_const_mul, integral_sub hint_Pδ hint_H,
        ← kolmogorovSemigroup_apply, ← kolmogorovSemigroup_apply,
        kolmogorovSemigroup_add_time hA₀ hB hs_pos.le hδ.1.le hint_H_sd]
    exact tendsto_nhds_unique hslope_lhs (Tendsto.congr' hev hslope_rhs)

/-! ### 4. Joint Continuity and Semigroup Heat Solution -/

/-- **Joint continuity of $(x, t) \mapsto P_t f(x)$** on $\mathbb{R}^N \times [0, \infty)$ for any
continuous bounded observable $f$. -/
theorem continuousOn_kolmogorovSemigroup_of_continuous_bounded
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ)
    {f : KolmogorovSpace m → ℝ} (hf_cont : Continuous f)
    {M : ℝ} (hb : ∀ y, |f y| ≤ M) :
    ContinuousOn (fun p : KolmogorovSpace m × ℝ ↦ kolmogorovSemigroup A₀ B p.2 f p.1)
      (Set.univ ×ˢ Set.Ici 0) := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hb 0)
  intro ⟨x₀, t₀⟩ hp₀
  rcases eq_or_lt_of_le hp₀.2 with rfl | ht₀_pos
  · let S_mat (t : ℝ) : Matrix (KolmogorovIndex m) (KolmogorovIndex m) ℝ :=
      if ht : 0 < t then posDefFactor (posDef_kolmogorovForwardCov hA₀ hB ht) else 0
    have hrew : Set.EqOn
        (fun p : KolmogorovSpace m × ℝ ↦ kolmogorovSemigroup A₀ B p.2 f p.1)
        (fun p : KolmogorovSpace m × ℝ ↦
          ∫ z, f ((kolmogorovExp B (-p.2)).toEuclideanLin p.1 + (S_mat p.2).toEuclideanLin z)
            ∂(stdGaussian (KolmogorovSpace m)))
        (Set.univ ×ˢ Set.Ici 0) := fun ⟨x, t⟩ hp ↦ by
      rcases eq_or_lt_of_le hp.2 with rfl | ht_pos
      · simp only [S_mat, lt_self_iff_false, ↓reduceDIte, neg_zero, kolmogorovExp_zero,
          Matrix.toLpLin_one, LinearMap.id_apply, map_zero, LinearMap.zero_apply, add_zero,
          kolmogorovSemigroup_zero, integral_const, probReal_univ, one_smul]
      · simp only [S_mat, ht_pos, ↓reduceDIte]
        exact kolmogorovSemigroup_eq_integral_stdGaussian hA₀ hB ht_pos x
          hf_cont.aestronglyMeasurable
    refine ContinuousWithinAt.congr ?_ hrew (hrew hp₀)
    change Tendsto (fun p : KolmogorovSpace m × ℝ ↦
        ∫ z, f ((kolmogorovExp B (-p.2)).toEuclideanLin p.1 + (S_mat p.2).toEuclideanLin z)
          ∂(stdGaussian (KolmogorovSpace m)))
      (𝓝[Set.univ ×ˢ Set.Ici 0] (x₀, 0))
      (𝓝 (∫ z, f ((kolmogorovExp B (-0)).toEuclideanLin x₀ + (S_mat 0).toEuclideanLin z)
        ∂(stdGaussian (KolmogorovSpace m))))
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
      (Filter.Eventually.of_forall fun p ↦ (hf_cont.comp (continuous_const.add
        (S_mat p.2).toEuclideanLin.continuous_of_finiteDimensional)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hb _)
      (integrable_const M) (ae_of_all _ fun z ↦ ?_)
    have hS0 : (kolmogorovExp B (-(0 : ℝ))).toEuclideanLin x₀ +
        (S_mat 0).toEuclideanLin z = x₀ := by
      simp [S_mat]
    rw [hS0]
    have hE_cont : Continuous (fun p : KolmogorovSpace m × ℝ ↦
        (kolmogorovExp B (-p.2)).toEuclideanLin p.1) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
        continuous_finset_sum_pu Finset.univ fun j _ ↦
          (((continuous_apply j).comp ((continuous_apply i).comp
            ((continuous_kolmogorovExp B).comp continuous_snd.neg))).mul
            ((PiLp.continuous_apply 2 _ j).comp continuous_fst)))
    have hE_tend : Tendsto (fun p : KolmogorovSpace m × ℝ ↦
        (kolmogorovExp B (-p.2)).toEuclideanLin p.1)
        (𝓝[Set.univ ×ˢ Set.Ici 0] (x₀, 0)) (𝓝 x₀) := by
      have h0 : (kolmogorovExp B (-(0 : ℝ))).toEuclideanLin x₀ = x₀ := by simp
      simpa only [h0] using (hE_cont.continuousAt (x := (x₀, 0))).tendsto.mono_left
        nhdsWithin_le_nhds
    have hS_tend : Tendsto (fun p : KolmogorovSpace m × ℝ ↦ (S_mat p.2).toEuclideanLin z)
        (𝓝[Set.univ ×ˢ Set.Ici 0] (x₀, 0)) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      let U (t : ℝ) : ℝ :=
        (∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m, |kolmogorovForwardCov A₀ B t i j|) *
          ‖z‖ ^ 2
      have hU_cont : Continuous (fun p : KolmogorovSpace m × ℝ ↦ U p.2) :=
        (continuous_finset_sum_pu Finset.univ fun i _ ↦
          continuous_finset_sum_pu Finset.univ fun j _ ↦
            (((continuous_apply j).comp ((continuous_apply i).comp
              (continuous_kolmogorovForwardCov A₀ B))).comp continuous_snd).abs).mul
          continuous_const
      have hU_tend : Tendsto (fun p : KolmogorovSpace m × ℝ ↦ U p.2)
          (𝓝[Set.univ ×ˢ Set.Ici 0] (x₀, 0)) (𝓝 0) := by
        simpa [U] using (hU_cont.continuousAt (x := (x₀, 0))).tendsto.mono_left nhdsWithin_le_nhds
      have hsq_tend : Tendsto (fun p : KolmogorovSpace m × ℝ ↦ ‖(S_mat p.2).toEuclideanLin z‖ ^ 2)
          (𝓝[Set.univ ×ˢ Set.Ici 0] (x₀, 0)) (𝓝 0) := by
        refine squeeze_zero (fun p ↦ sq_nonneg _) (fun p ↦ ?_) hU_tend
        by_cases hp : 0 < p.2
        · simp only [S_mat, hp, ↓reduceDIte]
          have hsq_eq :
              ‖(posDefFactor (posDef_kolmogorovForwardCov hA₀ hB hp)).toEuclideanLin z‖ ^ 2 =
              dotProduct ((posDefFactor (posDef_kolmogorovForwardCov hA₀ hB hp)).mulVec z.ofLp)
                ((posDefFactor (posDef_kolmogorovForwardCov hA₀ hB hp)).mulVec z.ofLp) := by
            rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq, Matrix.toLpLin_apply]
          have hz_eq : dotProduct z.ofLp z.ofLp = ‖z‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
          dsimp only [U]; rw [hsq_eq, ← hz_eq]
          exact dotProduct_posDefFactor_mulVec_le (posDef_kolmogorovForwardCov hA₀ hB hp)
            (dotProduct_mulVec_le_sum_abs (kolmogorovForwardCov A₀ B p.2)) z.ofLp
        · simp only [S_mat, hp, ↓reduceDIte, map_zero, LinearMap.zero_apply, norm_zero,
            zero_pow two_ne_zero]
          dsimp only [U]; positivity
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    have hadd := hE_tend.add hS_tend
    rw [add_zero] at hadd
    exact (hf_cont.continuousAt.tendsto).comp hadd
  · refine ContinuousAt.continuousWithinAt ?_
    by_cases hne : Nonempty (KolmogorovIndex m)
    · set U : Set (KolmogorovSpace m × ℝ) := Metric.ball x₀ 1 ×ˢ Set.Ioo (t₀ / 2) (2 * t₀)
      have hU_mem : U ∈ 𝓝 (x₀, t₀) := (Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds
        ⟨Metric.mem_ball_self zero_lt_one, by linarith, by linarith⟩
      obtain ⟨K, _, hK⟩ := exists_uniform_dom_iteratedFDeriv_kolmogorovDensity hA₀ hB
        (by linarith : 0 < t₀ / 2) (by linarith : t₀ / 2 ≤ 2 * t₀) x₀ 0 0
      have hcont_int : ContinuousAt (fun p : KolmogorovSpace m × ℝ ↦
          ∫ y, kolmogorovDensity A₀ B p.1 p.2 y 0 * f y) (x₀, t₀) := by
        refine continuousAt_of_dominated
          (bound := fun y ↦ (M * K) *
            ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(Fintype.card (KolmogorovIndex m) + 1 : ℝ))) ?_ ?_
          ((integrable_rpow_neg_card_succ (m := m)).const_mul (M * K)) (ae_of_all _ fun y ↦ ?_)
        · filter_upwards [hU_mem] with p hp
          exact (((continuous_kolmogorovDensity_prod A₀ B (by linarith [hp.2.1])).comp
            (continuous_const.prodMk continuous_id)).mul hf_cont).aestronglyMeasurable
        · filter_upwards [hU_mem] with p hp
          refine ae_of_all _ fun y ↦ ?_
          have h0 := hK p.2 (Set.Ioo_subset_Icc_self hp.2) y p.1 hp.1
          rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero] at h0
          have h0' : |kolmogorovDensity A₀ B p.1 p.2 y 0| ≤
              K * ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(Fintype.card (KolmogorovIndex m) + 1 : ℝ)) := by
            linarith [abs_nonneg (kolmogorovDensity A₀ B p.1 p.2 y 0)]
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          exact (mul_le_mul (hb y) h0' (abs_nonneg _) hM).trans_eq (by ring)
        · refine ContinuousAt.mul ?_ continuousAt_const
          have hev : (fun p : KolmogorovSpace m × ℝ ↦
                kolmogorovDensity A₀ B p.1 p.2 y 0) =ᶠ[𝓝 (x₀, t₀)]
              fun p ↦ (2 * Real.pi) ^ (-(Fintype.card (KolmogorovIndex m) : ℝ) / 2) *
                (Real.sqrt (kolmogorovCov A₀ B p.2).det)⁻¹ *
                Real.exp (-(1 / 2 : ℝ) * ⟪(kolmogorovCov A₀ B p.2)⁻¹.toEuclideanLin
                  (p.1 - (kolmogorovExp B p.2).toEuclideanLin y),
                  p.1 - (kolmogorovExp B p.2).toEuclideanLin y⟫_ℝ) := by
            filter_upwards [hU_mem] with p hp
            rw [kolmogorovDensity_apply, sub_zero,
              kolmogorovKernel_of_pos _ _ _ (by linarith [hp.2.1])]
          refine ContinuousAt.congr ?_ hev.symm
          have hdet_ca : ContinuousAt (fun p : KolmogorovSpace m × ℝ ↦
              (Real.sqrt (kolmogorovCov A₀ B p.2).det)⁻¹) (x₀, t₀) :=
            ((((continuous_kolmogorovCov A₀ B).matrix_det.continuousAt.comp
              continuousAt_snd).sqrt)).inv₀
              (Real.sqrt_pos.mpr (posDef_kolmogorovCov hA₀ hB ht₀_pos).det_pos).ne'
          have hu_cont : Continuous (fun p : KolmogorovSpace m × ℝ ↦
              p.1 - (kolmogorovExp B p.2).toEuclideanLin y) :=
            continuous_fst.sub ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
              continuous_finset_sum_pu Finset.univ fun j _ ↦
                (((continuous_apply j).comp ((continuous_apply i).comp
                  ((continuous_kolmogorovExp B).comp continuous_snd))).mul continuous_const)))
          have hinv_ca : ContinuousAt (fun p : KolmogorovSpace m × ℝ ↦
              (kolmogorovCov A₀ B p.2)⁻¹) (x₀, t₀) :=
            (continuousAt_kolmogorovCov_inv hA₀ hB ht₀_pos).comp continuousAt_snd
          have hCinv_u : ContinuousAt (fun p : KolmogorovSpace m × ℝ ↦
              (kolmogorovCov A₀ B p.2)⁻¹.toEuclideanLin
                (p.1 - (kolmogorovExp B p.2).toEuclideanLin y)) (x₀, t₀) := by
            refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr fun i ↦ ?_)
            change ContinuousAt (fun p : KolmogorovSpace m × ℝ ↦
              ∑ j : KolmogorovIndex m, (kolmogorovCov A₀ B p.2)⁻¹ i j *
                (p.1 - (kolmogorovExp B p.2).toEuclideanLin y).ofLp j) (x₀, t₀)
            refine continuousAt_finset_sum_pu Finset.univ fun j _ ↦ ?_
            have hproj : Continuous
                (fun M : Matrix (KolmogorovIndex m) (KolmogorovIndex m) ℝ ↦ M i j) :=
              (continuous_apply j).comp (continuous_apply i)
            have h1 : ContinuousAt (fun p : KolmogorovSpace m × ℝ ↦
                (kolmogorovCov A₀ B p.2)⁻¹ i j) (x₀, t₀) :=
              hproj.continuousAt.comp hinv_ca
            exact h1.mul ((PiLp.continuous_apply 2 _ j).continuousAt.comp hu_cont.continuousAt)
          exact (continuousAt_const.mul hdet_ca).mul
            (Real.continuous_exp.continuousAt.comp
              (continuousAt_const.mul (hCinv_u.inner hu_cont.continuousAt)))
      refine hcont_int.congr ?_
      filter_upwards [hU_mem] with p hp
      exact (kolmogorovSemigroup_eq_integral_density hA₀ hB (by linarith [hp.2.1]) f p.1).symm
    · rw [show (fun p : KolmogorovSpace m × ℝ ↦ kolmogorovSemigroup A₀ B p.2 f p.1) = fun _ ↦ f 0
        from funext fun p ↦ kolmogorovSemigroup_eq_const_of_isEmpty hne hA₀ hB f p.2 p.1]
      exact continuousAt_const

/-- For any continuous bounded initial datum $f$, $(x, t) \mapsto P_t f(x)$ is a classical
solution to the Kolmogorov heat Cauchy problem `\eqref{heat}`. -/
theorem isKolmogorovHeatSolution_kolmogorovSemigroup
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ)
    {f : KolmogorovSpace m → ℝ} (hf_cont : Continuous f)
    {M : ℝ} (hb : ∀ y, |f y| ≤ M) :
    IsKolmogorovHeatSolution A₀ B (fun x t ↦ kolmogorovSemigroup A₀ B t f x) f where
  continuousOn := continuousOn_kolmogorovSemigroup_of_continuous_bounded hA₀ hB hf_cont hb
  initial := fun x ↦ kolmogorovSemigroup_zero A₀ B f x
  contDiff_space := fun t ht ↦
    (contDiff_kolmogorovSemigroup_of_bounded hA₀ hB ht hf_cont.aestronglyMeasurable
      ((abs_nonneg (f 0)).trans (hb 0)) hb).of_le (by simp)
  hasDerivAt_time := fun x t ht ↦
    hasDerivAt_kolmogorovSemigroup_time_of_bounded hA₀ hB ht hf_cont.aestronglyMeasurable hb x

/-! ### 5. Quadratic-Barrier Phragmén–Lindelöf Uniqueness and Harmonic Invariance -/

private lemma nonpos_of_isKolmogorovHeatSolution_zero_step
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    {w : KolmogorovSpace m → ℝ → ℝ}
    (hw : IsKolmogorovHeatSolution A₀ B w (fun _ ↦ 0))
    {M C₀ : ℝ} (hM : 0 ≤ M) (hC₀_nn : 0 ≤ C₀)
    (hwb : ∀ x, ∀ t ≥ 0, |w x t| ≤ M)
    (hLV : ∀ x, kolmogorovOp A₀ B (fun y : KolmogorovSpace m ↦ 1 + ‖y‖ ^ 2) x ≤
      C₀ * (1 + ‖x‖ ^ 2))
    (x₀ : KolmogorovSpace m) {T : ℝ} (hT_pos : 0 < T)
    {ε : ℝ} (hε : 0 < ε) :
    w x₀ T ≤ ε * Real.exp ((C₀ + 1) * T) * (1 + ‖x₀‖ ^ 2) := by
  let V : KolmogorovSpace m → ℝ := fun x ↦ 1 + ‖x‖ ^ 2
  have hV_cd : ContDiff ℝ 2 V := by
    rw [show V = fun x ↦ 1 + ⟪x, x⟫_ℝ from funext fun x ↦ by
      dsimp only [V]; rw [real_inner_self_eq_norm_sq]]
    exact contDiff_const.add (ContDiff.inner (𝕜 := ℝ) contDiff_id contDiff_id)
  set R : ℝ := max (‖x₀‖ + 1) (Real.sqrt (M / ε) + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity : 0 < ‖x₀‖ + 1) (le_max_left _ _)
  have hx₀_lt_R : ‖x₀‖ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM_lt : M < ε * (1 + R ^ 2) := by
    have h2 : Real.sqrt (M / ε) < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h3 : M / ε < R ^ 2 := by
      have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (M / ε)]) h2
      rwa [Real.sq_sqrt (div_nonneg hM hε.le)] at hsq
    have h4 : M < ε * R ^ 2 := by rwa [div_lt_iff₀ hε, mul_comm] at h3
    nlinarith
  let W : KolmogorovSpace m × ℝ → ℝ := fun p ↦
    w p.1 p.2 - ε * Real.exp ((C₀ + 1) * p.2) * V p.1
  set K : Set (KolmogorovSpace m × ℝ) :=
    Metric.closedBall (0 : KolmogorovSpace m) R ×ˢ Set.Icc 0 T
  have hW_cont : ContinuousOn W K :=
    (hw.continuousOn.mono fun p (hp : p ∈ K) ↦ ⟨trivial, hp.2.1⟩).sub
      (((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_snd))).mul
        (continuous_const.add ((continuous_norm.comp continuous_fst).pow 2))).continuousOn)
  obtain ⟨⟨x_m, t_m⟩, hm_mem, hm_max⟩ :=
    ((isCompact_closedBall (0 : KolmogorovSpace m) R).prod isCompact_Icc).exists_isMaxOn
      ⟨(0, 0), Metric.mem_closedBall_self hR_pos.le, left_mem_Icc.mpr hT_pos.le⟩ hW_cont
  have hW_le : W (x₀, T) ≤ W (x_m, t_m) := hm_max
    ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx₀_lt_R.le,
      right_mem_Icc.mpr hT_pos.le⟩
  have hWm_nonpos : W (x_m, t_m) ≤ 0 := by
    rcases eq_or_lt_of_le hm_mem.2.1 with rfl | htm_pos
    · dsimp only [W, V]; rw [hw.initial]
      linarith [show 0 ≤ ε * Real.exp ((C₀ + 1) * 0) * (1 + ‖x_m‖ ^ 2) by positivity]
    · have hxm_le : ‖x_m‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hm_mem.1
      rcases eq_or_lt_of_le hxm_le with hxm_eq | hxm_lt
      · dsimp only [W, V]
        have hexp_ge : 1 ≤ Real.exp ((C₀ + 1) * t_m) := Real.one_le_exp (by positivity)
        have hw_le : w x_m t_m ≤ M := (le_abs_self _).trans (hwb x_m t_m hm_mem.2.1)
        have hbar : ε * (1 + R ^ 2) ≤ ε * Real.exp ((C₀ + 1) * t_m) * (1 + ‖x_m‖ ^ 2) := by
          rw [hxm_eq]; nlinarith [show (0 : ℝ) ≤ ε * (1 + R ^ 2) by positivity]
        linarith
      · exfalso
        have hloc_max : IsLocalMax (fun y ↦ W (y, t_m)) x_m := by
          have hxm_ball : x_m ∈ Metric.ball (0 : KolmogorovSpace m) R := by
            rw [Metric.mem_ball, dist_zero_right]; exact hxm_lt
          filter_upwards [Metric.isOpen_ball.mem_nhds hxm_ball] with y hy
          exact hm_max ⟨Metric.ball_subset_closedBall hy, hm_mem.2⟩
        have hLW_nonpos : kolmogorovOp A₀ B (fun y ↦ W (y, t_m)) x_m ≤ 0 :=
          kolmogorovOp_nonpos_of_isLocalMax B hA₀.posSemidef
            ((hw.contDiff_space t_m htm_pos).sub
              (hV_cd.const_smul (ε * Real.exp ((C₀ + 1) * t_m)))) hloc_max
        have hd_phi : HasDerivAt (fun s ↦ ε * Real.exp ((C₀ + 1) * s) * V x_m)
            ((C₀ + 1) * (ε * Real.exp ((C₀ + 1) * t_m) * V x_m)) t_m :=
          (((Real.hasDerivAt_exp ((C₀ + 1) * t_m)).comp t_m
            ((hasDerivAt_id t_m).const_mul (C₀ + 1))).const_mul ε |>.mul_const (V x_m)).congr_deriv
            (by simp only [mul_one]; ring)
        have hdW_nonneg : 0 ≤ kolmogorovOp A₀ B (fun y ↦ w y t_m) x_m -
            (C₀ + 1) * (ε * Real.exp ((C₀ + 1) * t_m) * V x_m) := by
          refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp
            ((hw.hasDerivAt_time x_m t_m htm_pos).sub hd_phi)).mono_left
            (nhdsLT_le_nhdsNE t_m)) ?_
          filter_upwards [Ioo_mem_nhdsLT htm_pos] with s hs
          have hle : W (x_m, s) ≤ W (x_m, t_m) :=
            hm_max ⟨hm_mem.1, hs.1.le, hs.2.le.trans hm_mem.2.2⟩
          rw [slope_def_field]
          exact div_nonneg_of_nonpos (by dsimp only [W, Pi.sub_apply] at hle ⊢; linarith)
            (by linarith [hs.2])
        have hLW_eq : kolmogorovOp A₀ B (fun y ↦ W (y, t_m)) x_m =
            kolmogorovOp A₀ B (fun y ↦ w y t_m) x_m -
              ε * Real.exp ((C₀ + 1) * t_m) * kolmogorovOp A₀ B V x_m := by
          dsimp only [W]
          rw [kolmogorovOp_sub A₀ B (hw.contDiff_space t_m htm_pos)
            (contDiff_const.mul hV_cd), kolmogorovOp_const_mul]
        have hLphi_le : ε * Real.exp ((C₀ + 1) * t_m) * kolmogorovOp A₀ B V x_m ≤
            C₀ * (ε * Real.exp ((C₀ + 1) * t_m) * V x_m) := by
          linarith [mul_le_mul_of_nonneg_left (hLV x_m)
            (by positivity : 0 ≤ ε * Real.exp ((C₀ + 1) * t_m))]
        have hpos_bar : 0 < ε * Real.exp ((C₀ + 1) * t_m) * V x_m := by
          dsimp only [V]; positivity
        linarith
  dsimp only [W, V] at hW_le; linarith

private lemma nonpos_of_isKolmogorovHeatSolution_zero
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    {w : KolmogorovSpace m → ℝ → ℝ}
    (hw : IsKolmogorovHeatSolution A₀ B w (fun _ ↦ 0))
    {M : ℝ} (hM : 0 ≤ M) (hwb : ∀ x, ∀ t ≥ 0, |w x t| ≤ M) :
    ∀ x, ∀ t ≥ 0, w x t ≤ 0 := by
  intro x₀ T hT
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · rw [hw.initial]
  let LB : KolmogorovSpace m →L[ℝ] KolmogorovSpace m :=
    (kolmogorovDriftMatrix B).toEuclideanLin.toContinuousLinearMap
  set C₀ : ℝ := max (2 * ‖LB‖) |A₀.trace|
  have hC₀_nn : 0 ≤ C₀ := le_trans (abs_nonneg _) (le_max_right _ _)
  have hLV (x : KolmogorovSpace m) :
      kolmogorovOp A₀ B (fun y : KolmogorovSpace m ↦ 1 + ‖y‖ ^ 2) x ≤ C₀ * (1 + ‖x‖ ^ 2) := by
    rw [kolmogorovOp_one_add_norm_sq A₀ B x]
    have h1 : ⟪x, (kolmogorovDriftMatrix B).toEuclideanLin x⟫_ℝ ≤ ‖LB‖ * ‖x‖ ^ 2 := by
      have h1' : ⟪x, LB x⟫_ℝ ≤ ‖LB‖ * ‖x‖ ^ 2 :=
        (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left (LB.le_opNorm _) (norm_nonneg _)).trans_eq (by ring)))
      simpa [LB] using h1'
    have h2 : A₀.trace ≤ C₀ := (le_abs_self _).trans (le_max_right _ _)
    have h3 : 2 * ‖LB‖ ≤ C₀ := le_max_left _ _
    nlinarith [sq_nonneg ‖x‖]
  by_contra hpos
  push Not at hpos
  have hV_pos : 0 < (1 : ℝ) + ‖x₀‖ ^ 2 := by positivity
  set ε : ℝ := w x₀ T / (2 * Real.exp ((C₀ + 1) * T) * (1 + ‖x₀‖ ^ 2))
  have hε_pos : 0 < ε := div_pos hpos (by positivity)
  have h1 := nonpos_of_isKolmogorovHeatSolution_zero_step hA₀ hw hM hC₀_nn hwb hLV x₀ hT_pos hε_pos
  have h2 : ε * Real.exp ((C₀ + 1) * T) * (1 + ‖x₀‖ ^ 2) = w x₀ T / 2 := by
    dsimp only [ε]; have hne1 : Real.exp ((C₀ + 1) * T) ≠ 0 := (Real.exp_pos _).ne'
    have hne2 : (1 : ℝ) + ‖x₀‖ ^ 2 ≠ 0 := hV_pos.ne'; field_simp
  linarith

/-- **Parabolic uniqueness for bounded solutions of `\eqref{heat}`** (quadratic-barrier
Phragmén–Lindelöf maximum principle): every bounded classical solution of $\mathcal{L} u =
\partial_t u$ with $u(\cdot, 0) = f$ equals $u(x, t) = P_t f(x)$ for all $x$ and $t \ge 0$
(used in Proposition 3.4 `Ham3`, Corollary 3.5 `harn-ham3`, and Theorem 3.6 `Liou3`). -/
theorem eq_kolmogorovSemigroup_of_isKolmogorovHeatSolution
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ)
    {u : KolmogorovSpace m → ℝ → ℝ} {f : KolmogorovSpace m → ℝ}
    (hu : IsKolmogorovHeatSolution A₀ B u f)
    (hub : ∃ M, ∀ x, ∀ t ≥ 0, |u x t| ≤ M) :
    ∀ x, ∀ t ≥ 0, u x t = kolmogorovSemigroup A₀ B t f x := by
  obtain ⟨M, hMb⟩ := hub
  have hM : 0 ≤ M := (abs_nonneg (u 0 0)).trans (hMb 0 0 le_rfl)
  have hf_cont : Continuous f := by
    rw [show f = (fun p : KolmogorovSpace m × ℝ ↦ u p.1 p.2) ∘ fun x ↦ (x, (0 : ℝ)) from
      funext fun x ↦ (hu.initial x).symm]
    exact hu.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ ↦ ⟨trivial, le_rfl⟩
  have hfb : ∀ y, |f y| ≤ M := fun y ↦ by rw [← hu.initial y]; exact hMb y 0 le_rfl
  have hv := isKolmogorovHeatSolution_kolmogorovSemigroup hA₀ hB hf_cont hfb
  have hvb : ∀ x, ∀ t ≥ 0, |kolmogorovSemigroup A₀ B t f x| ≤ M :=
    fun _ _ _ ↦ abs_kolmogorovSemigroup_le hA₀ hB hfb
  have hdiff_sol {u₁ u₂ : KolmogorovSpace m → ℝ → ℝ}
      (hu₁ : IsKolmogorovHeatSolution A₀ B u₁ f) (hu₂ : IsKolmogorovHeatSolution A₀ B u₂ f) :
      IsKolmogorovHeatSolution A₀ B (fun x t ↦ u₁ x t - u₂ x t) (fun _ ↦ 0) :=
    { continuousOn := hu₁.continuousOn.sub hu₂.continuousOn
      initial := fun x ↦ by rw [hu₁.initial, hu₂.initial, sub_self]
      contDiff_space := fun t ht ↦ (hu₁.contDiff_space t ht).sub (hu₂.contDiff_space t ht)
      hasDerivAt_time := fun x t ht ↦ by
        rw [kolmogorovOp_sub A₀ B (hu₁.contDiff_space t ht) (hu₂.contDiff_space t ht)]
        exact (hu₁.hasDerivAt_time x t ht).sub (hu₂.hasDerivAt_time x t ht) }
  have hle₁ := nonpos_of_isKolmogorovHeatSolution_zero hA₀ (hdiff_sol hu hv) (M := 2 * M)
    (by linarith) (fun x t ht ↦ (abs_sub _ _).trans (by linarith [hMb x t ht, hvb x t ht]))
  have hle₂ := nonpos_of_isKolmogorovHeatSolution_zero hA₀ (hdiff_sol hv hu) (M := 2 * M)
    (by linarith) (fun x t ht ↦ (abs_sub _ _).trans (by linarith [hMb x t ht, hvb x t ht]))
  intro x t ht; linarith [hle₁ x t ht, hle₂ x t ht]

/-- **Semigroup invariance of bounded $\mathcal{L}$-harmonic functions**: if $u \in C^2$ is
bounded and satisfies $\mathcal{L} u = 0$, then $P_t u = u$ for all $t \ge 0$ (Theorem 3.6
`Liou3`). -/
theorem kolmogorovSemigroup_eq_of_isKolmogorovHarmonic
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ)
    {u : KolmogorovSpace m → ℝ} (hu : IsKolmogorovHarmonic A₀ B u)
    (hub : ∃ M, ∀ x, |u x| ≤ M) :
    ∀ x, ∀ t ≥ 0, kolmogorovSemigroup A₀ B t u x = u x := by
  obtain ⟨M, hMb⟩ := hub
  have hU : IsKolmogorovHeatSolution A₀ B (fun x _ ↦ u x) u :=
    { continuousOn := (hu.1.continuous.comp continuous_fst).continuousOn
      initial := fun _ ↦ rfl
      contDiff_space := fun _ _ ↦ hu.1
      hasDerivAt_time := fun x t _ ↦ by rw [hu.2 x]; exact hasDerivAt_const t (u x) }
  have heq := eq_kolmogorovSemigroup_of_isKolmogorovHeatSolution hA₀ hB hU ⟨M, fun x _ _ ↦ hMb x⟩
  intro x t ht; exact (heq x t ht).symm

end ParabolicUniqueness

end Papers.arxiv_2411_13788
