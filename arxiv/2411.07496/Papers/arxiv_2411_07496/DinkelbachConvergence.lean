module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "ADMM for Structured
   Fractional Minimization", arXiv:2411.07496, https://arxiv.org/abs/2411.07496. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07496.IterateBounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2411_07496.MajorizationAndTrajectories

/-!
# Global Convergence of `FADMM-D` (`arXiv:2411.07496v2`)

Sufficient decrease lemmas, Lyapunov potential bounds, `O(T^{(p-1)/2})` ergodic and best-iterate
rates, and step-residual convergence to zero for `FADMM-D` in Ganzhao Yuan, *ADMM for Structured
Fractional Minimization* (`arXiv:2411.07496v2`). All results use standard Lean axioms.

## Main declarations and source correspondence (`main.tex`)

* `Papers.arxiv_2411_07496.epsXD`, `epsYD`, `epsZD`, `potentialTD`, `potentialUD`,
  `potentialD`, `potentialLowD` (`main.tex:540–543`).
* `Papers.arxiv_2411_07496.lemma_suff_dec_X` (Lemma 5.10, `main.tex:550, 1615`).
* `Papers.arxiv_2411_07496.lemma_suff_dec_DT`
  (Lemma 5.11, `main.tex:554, 1666`).
* `Papers.arxiv_2411_07496.lemma_dec_fun_DT` (Lemma 5.12, `main.tex:561, 1722`).
* `Papers.arxiv_2411_07496.theorem_conv_D` (Theorem 5.13, `main.tex:581, 1746`).
* `Papers.arxiv_2411_07496.remark_5_14_D` (Remark 5.14, `main.tex:595`).

See `Papers/arxiv_2411_07496/README.md` (`## Formalization Notes`) for statement notes.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_07496

open Filter Set Topology
open scoped InnerProductSpace

/-! ### Section 5.2 Constants and Lyapunov Potential -/

section ConstantsAndPotential

/-- Primal step decrease constant `ε_x = ℓ_ (θ - 1) / (2 d̄)` (`main.tex:540`). -/
def epsXD {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (θ d_up : ℝ) : ℝ :=
  ellLow A * (θ - 1) / (2 * d_up)

theorem epsXD_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (θ d_up : ℝ) :
    epsXD A θ d_up = ellLow A * (θ - 1) / (2 * d_up) := by rfl

theorem epsX_D_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (θ d_up : ℝ) :
    epsXD A θ d_up = ellLow A * (θ - 1) / (2 * d_up) := by rfl

/-- Dual-primal `y`-step decrease constant `ε_y = (1 - 4(1 + ξ) / χ²) / (2 d̄)`
(`main.tex:540`). -/
def epsYD (ξ χ d_up : ℝ) : ℝ := (1 - 4 * (1 + ξ) / χ ^ 2) / (2 * d_up)

theorem epsYD_def (ξ χ d_up : ℝ) :
    epsYD ξ χ d_up = (1 - 4 * (1 + ξ) / χ ^ 2) / (2 * d_up) := by rfl

theorem epsY_D_def (ξ χ d_up : ℝ) :
    epsYD ξ χ d_up = (1 - 4 * (1 + ξ) / χ ^ 2) / (2 * d_up) := by rfl

/-- Dual-feasibility decrease constant `ε_z = ξ / (2 d̄)` (`main.tex:540`). -/
def epsZD (ξ d_up : ℝ) : ℝ := ξ / (2 * d_up)

theorem epsZD_def (ξ d_up : ℝ) : epsZD ξ d_up = ξ / (2 * d_up) := by rfl

theorem epsZ_D_def (ξ d_up : ℝ) : epsZD ξ d_up = ξ / (2 * d_up) := by rfl

/-- Potential schedule term `𝕋^t = 12 (1 + ξ) C_h² / (β^0 d_ t)` (`main.tex:542`). -/
def potentialTD (β₀ ξ C_h d_low : ℝ) (t : ℕ) : ℝ :=
  12 * (1 + ξ) * C_h ^ 2 / (β₀ * d_low * (t : ℝ))

theorem potentialTD_def (β₀ ξ C_h d_low : ℝ) (t : ℕ) :
    potentialTD β₀ ξ C_h d_low t = 12 * (1 + ξ) * C_h ^ 2 / (β₀ * d_low * (t : ℝ)) := by rfl

theorem potentialT_D_def (β₀ ξ C_h d_low : ℝ) (t : ℕ) :
    potentialTD β₀ ξ C_h d_low t = 12 * (1 + ξ) * C_h ^ 2 / (β₀ * d_low * (t : ℝ)) := by rfl

/-- Potential smoothing term `𝕌^t = C_h² μ^t / (2 d_)` (`main.tex:542`). -/
def potentialUD (C_h β₀ ξ p χ d_low : ℝ) (t : ℕ) : ℝ :=
  C_h ^ 2 * smoothSeq β₀ ξ p χ t / (2 * d_low)

theorem potentialUD_def (C_h β₀ ξ p χ d_low : ℝ) (t : ℕ) :
    potentialUD C_h β₀ ξ p χ d_low t = C_h ^ 2 * smoothSeq β₀ ξ p χ t / (2 * d_low) := by rfl

theorem potentialU_D_def (C_h β₀ ξ p χ d_low : ℝ) (t : ℕ) :
    potentialUD C_h β₀ ξ p χ d_low t = C_h ^ 2 * smoothSeq β₀ ξ p χ t / (2 * d_low) := by rfl

/-- Lyapunov potential `ℙ^t = L(x^t, y^t; z^t; β^t, μ^t) + 𝕋^t + 𝕌^t` (`main.tex:541–543`). -/
def potentialD {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (h : Y → ℝ) (d : X → ℝ)
    (C_h β₀ ξ p χ d_low : ℝ) (x : ℕ → X) (y z : ℕ → Y) (t : ℕ) : ℝ :=
  modAugLagD f δ g A h d (x t) (y t) (z t) (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t) +
    potentialTD β₀ ξ C_h d_low t + potentialUD C_h β₀ ξ p χ d_low t

theorem potentialD_def {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (h : Y → ℝ) (d : X → ℝ)
    (C_h β₀ ξ p χ d_low : ℝ) (x : ℕ → X) (y z : ℕ → Y) (t : ℕ) :
    potentialD f δ g A h d C_h β₀ ξ p χ d_low x y z t =
      modAugLagD f δ g A h d (x t) (y t) (z t) (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t) +
        potentialTD β₀ ξ C_h d_low t + potentialUD C_h β₀ ξ p χ d_low t := by rfl

/-- Positive lower bound `ℙ_ = (F_ d_ - v_ / β^0) / d̄` on the potential `ℙ^t`
(`main.tex:1734`). -/
def potentialLowD (β₀ χ z_up d_low d_up F_low : ℝ) : ℝ :=
  (F_low * d_low - vDown χ z_up / β₀) / d_up

theorem potentialLowD_def (β₀ χ z_up d_low d_up F_low : ℝ) :
    potentialLowD β₀ χ z_up d_low d_up F_low =
      (F_low * d_low - vDown χ z_up / β₀) / d_up := by rfl

end ConstantsAndPotential

/-! ### Private Helpers -/

private lemma continuous_of_lipschitz_dc {E : Type*} [NormedAddCommGroup E] {φ : E → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hlip : ∀ x y : E, |φ x - φ y| ≤ C * ‖x - y‖) : Continuous φ :=
  (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y ↦ by
    rw [Real.coe_toNNReal C hC, Real.dist_eq, dist_eq_norm]; exact hlip x y).continuous

private lemma convexOn_hasGradientAt_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ψ : E → ℝ} (hconv : ConvexOn ℝ Set.univ ψ)
    {x g : E} (hgrad : HasGradientAt ψ g x) (y : E) : ψ x + ⟪g, y - x⟫_ℝ ≤ ψ y := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have h1 : HasFDerivAt ψ (InnerProductSpace.toDual ℝ E g) (x + (0 : ℝ) • (y - x)) := by
    simpa using hasGradientAt_iff_hasFDerivAt.1 hgrad
  have h2 : HasDerivAt (fun t : ℝ ↦ ψ (x + t • (y - x)))
      ((InnerProductSpace.toDual ℝ E g) (y - x)) 0 := h1.comp_hasDerivAt (0 : ℝ) hline
  have hd : HasDerivAt (fun t : ℝ ↦ ψ (x + t • (y - x))) ⟪g, y - x⟫_ℝ 0 := by
    simpa only [InnerProductSpace.toDual_apply_apply] using h2
  have hslope : ∀ᶠ t : ℝ in 𝓝[>] 0, (ψ (x + t • (y - x)) - ψ x) / t ≤ ψ y - ψ x := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ⟨ht0, ht1⟩
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by module
    have hle := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.2 ht1.le) ht0.le
      (sub_add_cancel 1 t)
    rw [← hcomb] at hle; rw [div_le_iff₀ ht0]; dsimp only [smul_eq_mul] at hle; linarith
  have hlim : Tendsto (fun t : ℝ ↦ (ψ (x + t • (y - x)) - ψ x) / t) (𝓝[>] 0)
      (𝓝 ⟪g, y - x⟫_ℝ) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right
  linarith [le_of_tendsto hlim hslope]

private lemma epsY_num_pos {ξ χ : ℝ} (hξ : 0 < ξ) (hχ_lt : 2 * Real.sqrt (1 + ξ) < χ) :
    0 < 1 - 4 * (1 + ξ) / χ ^ 2 := by
  have hχ : 0 < χ := lt_of_le_of_lt (by positivity) hχ_lt
  have hsq : (2 * Real.sqrt (1 + ξ)) ^ 2 < χ ^ 2 :=
    pow_lt_pow_left₀ hχ_lt (by positivity) two_ne_zero
  have h4 : (2 * Real.sqrt (1 + ξ)) ^ 2 = 4 * (1 + ξ) := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  rw [sub_pos, div_lt_one (sq_pos_of_pos hχ)]; linarith

private lemma penaltySeq_mono {β₀ ξ p : ℝ} (hβ₀ : 0 ≤ β₀) (hξ : 0 ≤ ξ) (hp : 0 ≤ p)
    {a b : ℕ} (hab : a ≤ b) : penaltySeq β₀ ξ p a ≤ penaltySeq β₀ ξ p b := by
  rw [penaltySeq_def, penaltySeq_def]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg a) (Nat.cast_le.2 hab) hp) hξ)) hβ₀

private lemma inv_mul_penalty_ge_one {β₀ ξ p : ℝ} (hβ₀ : 0 < β₀) (hξ : 0 ≤ ξ) (t : ℕ) :
    1 ≤ β₀⁻¹ * penaltySeq β₀ ξ p t := by
  have := penaltySeq_ge_initial hβ₀.le hξ p t
  rwa [← div_eq_inv_mul, one_le_div hβ₀]

private lemma three_sq_ge_add_sq (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma telescope_sub_Icc (P : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (P t - P (t + 1)) = P 1 - P (T + 1) := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring

/-! ### Sufficient Decrease and Convergence Rate for `FADMM-D` -/

section ConvergenceAnalysis

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Sufficient decrease of the modified augmented Lagrangian with respect to `x`. -/
theorem lemma_suff_dec_X {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {L_f C_d W_d C_h β₀ ξ θ p χ d_low d_up F_low F_up : ℝ}
    (hδ_bot : ∀ u : X, δ u ≠ ⊥) (hf : IsLSmooth f L_f) (hg : ConvexOn ℝ Set.univ g)
    (hconv_h : ConvexOn ℝ Set.univ h) (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hd : IsDenomRegularD d C_d W_d) (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {x : ℕ → X} {y z : ℕ → Y} {lam : ℕ → ℝ}
    (htraj : IsFADMMDTrajectory f δ g A h d L_f W_d β₀ ξ θ p χ x y z lam)
    (hbd : IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up)
    (hpen : IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) C_h)) F_low d_low) (t : ℕ) :
    epsXD A θ d_up * penaltySeq β₀ ξ p t * ‖x (t + 1) - x t‖ ^ 2 +
      modAugLagD f δ g A h d (x (t + 1)) (y t) (z t)
        (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t) ≤
      modAugLagD f δ g A h d (x t) (y t) (z t)
        (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t) := by
  have htr := htraj; rw [isFADMMDTrajectory_def] at htr
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  have hbd' := hbd; rw [isBoundedTrajectoryObjective_def] at hbd'
  have hd' := hd; rw [isDenomRegularD_def] at hd'
  set β_t := penaltySeq β₀ ξ p t; set μ_t := smoothSeq β₀ ξ p χ t
  have hβ : 0 < β_t := penaltySeq_pos hβ₀ hsc.1.le p t
  obtain ⟨hlam_eq, ⟨ξ_g, hξg, ξ_d, hξd, hx_min⟩, _, _⟩ := htr t
  have hlam_pos : 0 < lam t := hlam_eq ▸ modAugLagD_pos hδ_bot hconv_h hC hlip hsched hβ₀ hbd
    hpen (fun k ↦ (htr k).2.2.1) (fun k ↦ (htr k).2.2.2) t
  obtain ⟨hx_t_dom, hd_t_ge, _, _, _⟩ := hbd'.2.2 t
  obtain ⟨hx_n_dom, hd_n_ge, hd_n_le, _, _⟩ := hbd'.2.2 (t + 1)
  have hd_t_pos : 0 < d (x t) := lt_of_lt_of_le hbd'.1 hd_t_ge
  have hd_n_pos : 0 < d (x (t + 1)) := lt_of_lt_of_le hbd'.1 hd_n_ge
  have hδ_t : δ (x t) = ((δ (x t)).toReal : EReal) := (EReal.coe_toReal
    (ne_top_of_mem_effDom (mem_effDom_fractionalObj_iff.1 hx_t_dom).1) (hδ_bot (x t))).symm
  have hδ_n : δ (x (t + 1)) = ((δ (x (t + 1))).toReal : EReal) := (EReal.coe_toReal
    (ne_top_of_mem_effDom (mem_effDom_fractionalObj_iff.1 hx_n_dom).1) (hδ_bot (x (t + 1)))).symm
  have hmin_le : majObjD f δ g A d L_f W_d θ (y t) (z t) (penaltySeq β₀ ξ p t) (lam t) (x t)
        ξ_g ξ_d (x (t + 1)) ≤
      majObjD f δ g A d L_f W_d θ (y t) (z t) (penaltySeq β₀ ξ p t) (lam t) (x t)
        ξ_g ξ_d (x t) :=
    hx_min (Set.mem_univ (x t))
  rw [majObjD_def, hδ_n, ← EReal.coe_add,
    majObjD_self f δ g A d L_f W_d θ (y t) (z t) (penaltySeq β₀ ξ p t) (lam t) (x t) ξ_g ξ_d,
    hδ_t, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_le
  have hlam_d : lam t * d (x t) = modAugNumReal f δ g A h (x t) (y t) (z t) β_t μ_t := by
    rw [hlam_eq, modAugLagD_def, div_mul_cancel₀ _ hd_t_pos.ne']
  rw [modAugNumReal_def] at hlam_d
  have hmaj_s := lagSmooth_le_majSmooth hf A (y t) (z t) hβ.le (x (t + 1)) (x t)
  have hmaj_g := neg_le_majConcave hg hξg (x (t + 1))
  have hmaj_d := mul_le_mul_of_nonneg_left (neg_le_majDenomD hd hξd (x (t + 1))) hlam_pos.le
  have hcurv : β_t * ellLow A ≤ curvModulusD A L_f W_d β_t (lam t) := by
    rw [ellLow_def, curvModulusD_def]
    linarith [(isLSmooth_iff.1 hf).1, mul_nonneg hlam_pos.le hd'.2.1]
  have hquad_le : ((θ - 1) / 2) * (β_t * ellLow A) * ‖x (t + 1) - x t‖ ^ 2 ≤
      ((θ - 1) / 2) * curvModulusD A L_f W_d β_t (lam t) * ‖x (t + 1) - x t‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcurv (by linarith [hsc.2.1]))
      (sq_nonneg _)
  have hdiv_le : modAugLagD f δ g A h d (x (t + 1)) (y t) (z t) β_t μ_t +
      (((θ - 1) / 2) * (β_t * ellLow A) * ‖x (t + 1) - x t‖ ^ 2) / d (x (t + 1)) ≤ lam t := by
    rw [modAugLagD_def, ← add_div, div_le_iff₀ hd_n_pos, modAugNumReal_def]; linarith
  have hnn : 0 ≤ ((θ - 1) / 2) * (β_t * ellLow A) * ‖x (t + 1) - x t‖ ^ 2 := by
    rw [ellLow_def]; have := hsc.2.1; positivity
  have heps_le : epsXD A θ d_up * β_t * ‖x (t + 1) - x t‖ ^ 2 ≤
      (((θ - 1) / 2) * (β_t * ellLow A) * ‖x (t + 1) - x t‖ ^ 2) / d (x (t + 1)) := by
    rw [show epsXD A θ d_up * β_t * ‖x (t + 1) - x t‖ ^ 2 =
      (((θ - 1) / 2) * (β_t * ellLow A) * ‖x (t + 1) - x t‖ ^ 2) / d_up by rw [epsXD_def]; ring]
    exact div_le_div_of_nonneg_left hnn hd_n_pos hd_n_le
  linarith [hlam_eq]

/-- Sufficient decrease of the modified augmented Lagrangian with respect to `(y, z, β, μ)`. -/
theorem lemma_suff_dec_DT {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {L_f W_d C_h β₀ ξ θ p χ d_low d_up F_low F_up : ℝ}
    (hconv_h : ConvexOn ℝ Set.univ h) (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {x : ℕ → X} {y z : ℕ → Y} {lam : ℕ → ℝ}
    (htraj : IsFADMMDTrajectory f δ g A h d L_f W_d β₀ ξ θ p χ x y z lam)
    (hbd : IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up)
    {t : ℕ} (ht : 1 ≤ t) :
    epsYD ξ χ d_up * penaltySeq β₀ ξ p t * ‖y (t + 1) - y t‖ ^ 2 +
      epsZD ξ d_up * penaltySeq β₀ ξ p t * ‖A (x (t + 1)) - y (t + 1)‖ ^ 2 +
      modAugLagD f δ g A h d (x (t + 1)) (y (t + 1)) (z (t + 1))
        (penaltySeq β₀ ξ p (t + 1)) (smoothSeq β₀ ξ p χ (t + 1)) -
      modAugLagD f δ g A h d (x (t + 1)) (y t) (z t)
        (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t) ≤
      potentialUD C_h β₀ ξ p χ d_low t + potentialTD β₀ ξ C_h d_low t -
        potentialUD C_h β₀ ξ p χ d_low (t + 1) - potentialTD β₀ ξ C_h d_low (t + 1) := by
  have htr := htraj; rw [isFADMMDTrajectory_def] at htr
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  have hbd' := hbd; rw [isBoundedTrajectoryObjective_def] at hbd'
  have hy_min := fun k ↦ (htr k).2.2.1; have hz_upd := fun k ↦ (htr k).2.2.2
  have hcont_h := continuous_of_lipschitz_dc hC hlip
  set β_t := penaltySeq β₀ ξ p t; set β_next := penaltySeq β₀ ξ p (t + 1)
  set μ_t := smoothSeq β₀ ξ p χ t; set μ_next := smoothSeq β₀ ξ p χ (t + 1)
  set dx := d (x (t + 1))
  have hβ : 0 < β_t := penaltySeq_pos hβ₀ hsc.1.le p t
  have hμ_t : 0 < μ_t := smoothSeq_pos hsched hβ₀ t
  have hμ_n : 0 < μ_next := smoothSeq_pos hsched hβ₀ (t + 1)
  have hχ : 0 < χ := lt_of_le_of_lt (by positivity) hsc.2.2.2
  obtain ⟨_, hd_ge, hd_le, _, _⟩ := hbd'.2.2 (t + 1)
  have hdx : 0 < dx := lt_of_lt_of_le hbd'.1 hd_ge
  have hdup : 0 < d_up := lt_of_lt_of_le hdx hd_le
  have hz_grad := (lemma_zz hconv_h hC hlip hsched hβ₀ hy_min hz_upd t).2.2.1
  have hy_conv := convexOn_hasGradientAt_le (Optimization.convexOn_nesterovSmooth hconv_h hcont_h
    hμ_t) (hz_grad ▸ (Optimization.differentiable_nesterovSmooth hconv_h hcont_h hμ_t
    (y (t + 1))).hasGradientAt) (y t)
  have hpyth : (β_t / 2) * ‖A (x (t + 1)) - y (t + 1)‖ ^ 2 -
      (β_t / 2) * ‖A (x (t + 1)) - y t‖ ^ 2 = -(β_t / 2) * ‖y (t + 1) - y t‖ ^ 2 +
      ⟪y t - y (t + 1), β_t • (A (x (t + 1)) - y (t + 1))⟫_ℝ := by
    have hsum : A (x (t + 1)) - y t = (A (x (t + 1)) - y (t + 1)) + (y (t + 1) - y t) := by abel
    have hsq := norm_add_sq_real (A (x (t + 1)) - y (t + 1)) (y (t + 1) - y t)
    have hinn : -⟪A (x (t + 1)) - y (t + 1), y (t + 1) - y t⟫_ℝ =
        ⟪y t - y (t + 1), A (x (t + 1)) - y (t + 1)⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_left, neg_sub]
    rw [← hsum] at hsq
    rw [inner_smul_right, hsq, ← neg_neg ⟪A (x (t + 1)) - y (t + 1), y (t + 1) - y t⟫_ℝ, hinn]
    ring
  have hinn_z : ⟪A (x (t + 1)) - y (t + 1), z t⟫_ℝ - ⟪A (x (t + 1)) - y t, z t⟫_ℝ =
      ⟪y t - y (t + 1), z t⟫_ℝ := by rw [← inner_sub_left]; congr 1; abel
  have hcomb : ⟪y t - y (t + 1), z t⟫_ℝ +
      ⟪y t - y (t + 1), β_t • (A (x (t + 1)) - y (t + 1))⟫_ℝ =
      ⟪z (t + 1), y t - y (t + 1)⟫_ℝ := by
    rw [← inner_add_right, ← hz_upd t, real_inner_comm]
  have hy_step : modAugLagD f δ g A h d (x (t + 1)) (y (t + 1)) (z t) β_t μ_t -
      modAugLagD f δ g A h d (x (t + 1)) (y t) (z t) β_t μ_t ≤
      -(β_t / (2 * dx)) * ‖y (t + 1) - y t‖ ^ 2 := by
    rw [modAugLagD_def, modAugLagD_def, ← sub_div, div_le_iff₀ hdx]
    have hy_num : modAugNumReal f δ g A h (x (t + 1)) (y (t + 1)) (z t) β_t μ_t -
        modAugNumReal f δ g A h (x (t + 1)) (y t) (z t) β_t μ_t ≤
        -(β_t / 2) * ‖y (t + 1) - y t‖ ^ 2 := by
      rw [modAugNumReal_def, modAugNumReal_def, lagSmooth_def, lagSmooth_def]; linarith
    exact hy_num.trans_eq (by field_simp [hdx.ne'])
  have hres_eq : A (x (t + 1)) - y (t + 1) = β_t⁻¹ • (z (t + 1) - z t) := by
    rw [show z (t + 1) - z t = β_t • (A (x (t + 1)) - y (t + 1)) by rw [hz_upd t]; abel,
      inv_smul_smul₀ hβ.ne']
  have hres_sq : ‖A (x (t + 1)) - y (t + 1)‖ ^ 2 = ‖z (t + 1) - z t‖ ^ 2 / β_t ^ 2 := by
    rw [hres_eq, norm_smul, Real.norm_of_nonneg (inv_pos.2 hβ).le, mul_pow, inv_pow,
      div_eq_inv_mul]
  have hres_inn : ⟪A (x (t + 1)) - y (t + 1), z (t + 1) - z t⟫_ℝ =
      ‖z (t + 1) - z t‖ ^ 2 / β_t := by
    rw [hres_eq, inner_smul_left, real_inner_self_eq_norm_sq, div_eq_inv_mul]; simp
  have hβ_succ : β_next ≤ (1 + ξ) * β_t := penaltySeq_succ_le hβ₀.le hsc.1.le hsc.2.2.1 t
  have hz_num : epsZD ξ d_up * β_t * ‖A (x (t + 1)) - y (t + 1)‖ ^ 2 +
      (modAugLagD f δ g A h d (x (t + 1)) (y (t + 1)) (z (t + 1)) β_next μ_t -
        modAugLagD f δ g A h d (x (t + 1)) (y (t + 1)) (z t) β_t μ_t) ≤
      ((1 + ξ) / (dx * β_t)) * ‖z (t + 1) - z t‖ ^ 2 := by
    have hepsZ : epsZD ξ d_up * β_t * ‖A (x (t + 1)) - y (t + 1)‖ ^ 2 ≤
        (ξ / (2 * (dx * β_t))) * ‖z (t + 1) - z t‖ ^ 2 := by
      rw [show epsZD ξ d_up * β_t * ‖A (x (t + 1)) - y (t + 1)‖ ^ 2 =
          (ξ / (2 * β_t)) * ‖z (t + 1) - z t‖ ^ 2 / d_up by
        rw [epsZD_def, hres_sq]; field_simp [hβ.ne', hdup.ne']]
      exact (div_le_div_of_nonneg_left (by have := hsc.1; positivity) hdx hd_le).trans_eq
        (by ring)
    have hβ_quad : ((β_next - β_t) / 2) * ‖A (x (t + 1)) - y (t + 1)‖ ^ 2 ≤
        (ξ / (2 * β_t)) * ‖z (t + 1) - z t‖ ^ 2 := by
      refine (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith : β_next - β_t ≤ ξ * β_t) zero_le_two)
        (sq_nonneg _)).trans_eq ?_
      rw [hres_sq]; field_simp [hβ.ne']
    have hdiff_z : modAugNumReal f δ g A h (x (t + 1)) (y (t + 1)) (z (t + 1)) β_next μ_t -
        modAugNumReal f δ g A h (x (t + 1)) (y (t + 1)) (z t) β_t μ_t ≤
        (1 / β_t + ξ / (2 * β_t)) * ‖z (t + 1) - z t‖ ^ 2 := by
      have hdiff_eq : modAugNumReal f δ g A h (x (t + 1)) (y (t + 1)) (z (t + 1)) β_next μ_t -
          modAugNumReal f δ g A h (x (t + 1)) (y (t + 1)) (z t) β_t μ_t =
          ‖z (t + 1) - z t‖ ^ 2 / β_t +
            ((β_next - β_t) / 2) * ‖A (x (t + 1)) - y (t + 1)‖ ^ 2 := by
        have hzin : ⟪A (x (t + 1)) - y (t + 1), z (t + 1)⟫_ℝ -
            ⟪A (x (t + 1)) - y (t + 1), z t⟫_ℝ = ‖z (t + 1) - z t‖ ^ 2 / β_t := by
          rw [← inner_sub_right, hres_inn]
        rw [modAugNumReal_def, modAugNumReal_def, lagSmooth_def, lagSmooth_def]
        linarith
      exact (hdiff_eq ▸ add_le_add le_rfl hβ_quad).trans_eq (by ring)
    have hdiff_div : modAugLagD f δ g A h d (x (t + 1)) (y (t + 1)) (z (t + 1)) β_next μ_t -
        modAugLagD f δ g A h d (x (t + 1)) (y (t + 1)) (z t) β_t μ_t ≤
        ((1 / β_t + ξ / (2 * β_t)) / dx) * ‖z (t + 1) - z t‖ ^ 2 := by
      rw [modAugLagD_def, modAugLagD_def, ← sub_div, div_mul_eq_mul_div,
        div_le_div_iff_of_pos_right hdx]
      exact hdiff_z
    exact (add_le_add hepsZ hdiff_div).trans_eq (by
      rw [← add_mul, show ξ / (2 * (dx * β_t)) + (1 / β_t + ξ / (2 * β_t)) / dx =
        (1 + ξ) / (dx * β_t) by field_simp [hdx.ne', hβ.ne']; ring])
  have hdual_mul := mul_le_mul_of_nonneg_left
    (lemma_bound_dual hconv_h hC hlip hsched hβ₀ hy_min hz_upd ht)
    (by have := hsc.1; positivity : 0 ≤ (1 + ξ) / (dx * β_t))
  have hdual_y : ((1 + ξ) / (dx * β_t)) * (2 * β_t ^ 2 / χ ^ 2 * ‖y (t + 1) - y t‖ ^ 2) =
      (4 * (1 + ξ) / χ ^ 2) / (2 * dx) * β_t * ‖y (t + 1) - y t‖ ^ 2 := by
    field_simp [hdx.ne', hβ.ne', hχ.ne']; ring
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 (by omega)
  have htel_nn : 0 ≤ 6 / (t : ℝ) - 6 / ((t : ℝ) + 1) := by
    rw [sub_nonneg]; exact div_le_div_of_nonneg_left (by norm_num) ht_pos (by linarith)
  have hdual_T : ((1 + ξ) / (dx * β_t)) * (2 * C_h ^ 2 * (6 / (t : ℝ) - 6 / ((t : ℝ) + 1))) ≤
      potentialTD β₀ ξ C_h d_low t - potentialTD β₀ ξ C_h d_low (t + 1) := by
    have hcoeff : (1 + ξ) / (dx * β_t) ≤ (1 + ξ) / (d_low * β₀) :=
      div_le_div_of_nonneg_left (by have := hsc.1; positivity) (mul_pos hbd'.1 hβ₀)
        (mul_le_mul hd_ge (penaltySeq_ge_initial hβ₀.le hsc.1.le p t) hβ₀.le hdx.le)
    refine (mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans_eq ?_
    rw [potentialTD_def, potentialTD_def, Nat.cast_add, Nat.cast_one]
    field_simp [hbd'.1.ne', hβ₀.ne', ht_pos.ne', show (t : ℝ) + 1 ≠ 0 by positivity]; ring
  have hμ_step : modAugLagD f δ g A h d (x (t + 1)) (y (t + 1)) (z (t + 1)) β_next μ_next -
      modAugLagD f δ g A h d (x (t + 1)) (y (t + 1)) (z (t + 1)) β_next μ_t ≤
      potentialUD C_h β₀ ξ p χ d_low t - potentialUD C_h β₀ ξ p χ d_low (t + 1) := by
    have hns := Optimization.nesterovSmooth_sub_nesterovSmooth_le hconv_h hC hlip hμ_n
      (smoothSeq_succ_le hsched hβ₀ t) (y (t + 1))
    have hdiff_μ : modAugNumReal f δ g A h (x (t + 1)) (y (t + 1)) (z (t + 1)) β_next μ_next -
        modAugNumReal f δ g A h (x (t + 1)) (y (t + 1)) (z (t + 1)) β_next μ_t ≤
        ((μ_t - μ_next) / 2) * C_h ^ 2 := by
      rw [modAugNumReal_def, modAugNumReal_def]; linarith
    have hμ_nn : 0 ≤ ((μ_t - μ_next) / 2) * C_h ^ 2 :=
      mul_nonneg (div_nonneg (sub_nonneg.2 (smoothSeq_succ_le hsched hβ₀ t)) zero_le_two)
        (sq_nonneg C_h)
    rw [modAugLagD_def, modAugLagD_def, ← sub_div]
    refine ((div_le_div_of_nonneg_right hdiff_μ hdx.le).trans
      (div_le_div_of_nonneg_left hμ_nn hbd'.1 hd_ge)).trans_eq ?_
    rw [potentialUD_def, potentialUD_def]; ring
  have hepsY : epsYD ξ χ d_up * β_t * ‖y (t + 1) - y t‖ ^ 2 ≤
      (β_t / (2 * dx) - (4 * (1 + ξ) / χ ^ 2) / (2 * dx) * β_t) * ‖y (t + 1) - y t‖ ^ 2 := by
    have hdiv := div_le_div_of_nonneg_left (epsY_num_pos hsc.1 hsc.2.2.2).le
      (by positivity : 0 < 2 * dx) (by linarith : 2 * dx ≤ 2 * d_up)
    rw [show epsYD ξ χ d_up * β_t * ‖y (t + 1) - y t‖ ^ 2 =
      ((1 - 4 * (1 + ξ) / χ ^ 2) / (2 * d_up)) * (β_t * ‖y (t + 1) - y t‖ ^ 2) by
      rw [epsYD_def]; ring]
    exact (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans_eq (by ring)
  linarith

/-- Positivity of constants, uniform lower bound, and one-step potential decrease for `FADMM-D`. -/
theorem lemma_dec_fun_DT {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {L_f C_d W_d C_h β₀ ξ θ p χ d_low d_up F_low F_up : ℝ}
    (hδ_bot : ∀ u : X, δ u ≠ ⊥) (hf : IsLSmooth f L_f) (hg : ConvexOn ℝ Set.univ g)
    (hconv_h : ConvexOn ℝ Set.univ h) (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hd : IsDenomRegularD d C_d W_d) (hA : A ≠ 0)
    (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {x : ℕ → X} {y z : ℕ → Y} {lam : ℕ → ℝ}
    (htraj : IsFADMMDTrajectory f δ g A h d L_f W_d β₀ ξ θ p χ x y z lam)
    (hbd : IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up)
    (hpen : IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) C_h)) F_low d_low) :
    (0 < epsXD A θ d_up ∧ 0 < epsYD ξ χ d_up ∧ 0 < epsZD ξ d_up) ∧
    0 < potentialLowD β₀ χ (dualBound (z 0) C_h) d_low d_up F_low ∧
    (∀ t : ℕ, potentialLowD β₀ χ (dualBound (z 0) C_h) d_low d_up F_low ≤
      potentialD f δ g A h d C_h β₀ ξ p χ d_low x y z t) ∧
    (∀ t : ℕ, 1 ≤ t →
      min (epsXD A θ d_up) (min (epsYD ξ χ d_up) (epsZD ξ d_up)) *
        stepSqResidual A x y (penaltySeq β₀ ξ p) t ≤
        potentialD f δ g A h d C_h β₀ ξ p χ d_low x y z t -
          potentialD f δ g A h d C_h β₀ ξ p χ d_low x y z (t + 1)) := by
  have htr := htraj; rw [isFADMMDTrajectory_def] at htr
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  have hbd' := hbd; rw [isBoundedTrajectoryObjective_def] at hbd'
  have hpen' := hpen; rw [isLargeInitialPenalty_def] at hpen'
  have hd_up : 0 < d_up :=
    lt_of_lt_of_le (lt_of_lt_of_le hbd'.1 (hbd'.2.2 0).2.1) (hbd'.2.2 0).2.2.1
  have hepsX : 0 < epsXD A θ d_up := by
    rw [epsXD_def, ellLow_def]
    have := sq_pos_of_pos (norm_pos_iff.2 hA); have : 0 < θ - 1 := by linarith [hsc.2.1]
    positivity
  have hχ : 0 < χ := lt_of_le_of_lt (by positivity) hsc.2.2.2
  have hepsY : 0 < epsYD ξ χ d_up := by
    rw [epsYD_def]; exact div_pos (epsY_num_pos hsc.1 hsc.2.2.2) (by positivity)
  have hepsZ : 0 < epsZD ξ d_up := by rw [epsZD_def]; have := hsc.1; positivity
  set z_up := dualBound (z 0) C_h
  have hbase : 0 < F_low * d_low - vDown χ z_up / β₀ := by
    rw [sub_pos, div_lt_iff₀ hβ₀]
    nlinarith [(div_lt_iff₀ (mul_pos hbd'.2.1 hbd'.1)).1 (by linarith :
      vDown χ z_up / (F_low * d_low) < β₀)]
  have hlow_pos : 0 < potentialLowD β₀ χ z_up d_low d_up F_low :=
    by rw [potentialLowD_def]; exact div_pos hbase hd_up
  refine ⟨⟨hepsX, hepsY, hepsZ⟩, hlow_pos, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · have hT_nn : 0 ≤ potentialTD β₀ ξ C_h d_low t := by
      rw [potentialTD_def]; have := hsc.1; have := hbd'.1; positivity
    have hU_nn : 0 ≤ potentialUD C_h β₀ ξ p χ d_low t := by
      rw [potentialUD_def]
      exact div_nonneg (mul_nonneg (sq_nonneg _) (smoothSeq_pos hsched hβ₀ t).le) (by linarith)
    have hnum := modAugNumReal_ge_vDown hδ_bot hconv_h hC hlip hsched hβ₀ hbd
      (fun k ↦ (htr k).2.2.1) (fun k ↦ (htr k).2.2.2) t
    have hvd_nn : 0 ≤ vDown χ z_up := by rw [vDown_def]; positivity
    have hnum0 : F_low * d_low - vDown χ z_up / β₀ ≤
        modAugNumReal f δ g A h (x t) (y t) (z t) (penaltySeq β₀ ξ p t)
          (smoothSeq β₀ ξ p χ t) := by
      linarith [div_le_div_of_nonneg_left hvd_nn hβ₀
        (penaltySeq_ge_initial hβ₀.le hsc.1.le p t)]
    obtain ⟨_, hd_ge, hd_le, _, _⟩ := hbd'.2.2 t
    have hdx : 0 < d (x t) := lt_of_lt_of_le hbd'.1 hd_ge
    have hlag : potentialLowD β₀ χ z_up d_low d_up F_low ≤
        modAugLagD f δ g A h d (x t) (y t) (z t) (penaltySeq β₀ ξ p t)
          (smoothSeq β₀ ξ p χ t) := by
      rw [potentialLowD_def, modAugLagD_def]
      exact (div_le_div_of_nonneg_left hbase.le hdx hd_le).trans
        (div_le_div_of_nonneg_right hnum0 hdx.le)
    rw [potentialD_def]; linarith
  · have hx_dec := lemma_suff_dec_X hδ_bot hf hg hconv_h hC hlip hd hsched hβ₀ htraj hbd hpen t
    have hDT_dec := lemma_suff_dec_DT hconv_h hC hlip hsched hβ₀ htraj hbd ht
    set m := min (epsXD A θ d_up) (min (epsYD ξ χ d_up) (epsZD ξ d_up))
    have hβ_nn : 0 ≤ penaltySeq β₀ ξ p t := (penaltySeq_pos hβ₀ hsc.1.le p t).le
    have h1 := mul_le_mul_of_nonneg_right (min_le_left _ _ : m ≤ epsXD A θ d_up)
      (mul_nonneg hβ_nn (sq_nonneg ‖x (t + 1) - x t‖))
    have h2 := mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _) : m ≤ epsYD ξ χ d_up)
      (mul_nonneg hβ_nn (sq_nonneg ‖y (t + 1) - y t‖))
    have h3 := mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _) : m ≤ epsZD ξ d_up)
      (mul_nonneg hβ_nn (sq_nonneg ‖A (x (t + 1)) - y (t + 1)‖))
    rw [stepSqResidual_def] at *; rw [potentialD_def, potentialD_def]
    linarith

/-- Global `O(T^{(p-1)/2})` ergodic and best-iterate convergence rate for `FADMM-D`. -/
theorem theorem_conv_D {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {L_f C_d W_d C_h β₀ ξ θ p χ d_low d_up F_low F_up : ℝ}
    (hδ_bot : ∀ u : X, δ u ≠ ⊥) (hf : IsLSmooth f L_f) (hg : ConvexOn ℝ Set.univ g)
    (hconv_h : ConvexOn ℝ Set.univ h) (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hd : IsDenomRegularD d C_d W_d) (hA : A ≠ 0)
    (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {x : ℕ → X} {y z : ℕ → Y} {lam : ℕ → ℝ}
    (htraj : IsFADMMDTrajectory f δ g A h d L_f W_d β₀ ξ θ p χ x y z lam)
    (hbd : IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up)
    (hpen : IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) C_h)) F_low d_low) :
    let min_eps := min (epsXD A θ d_up) (min (epsYD ξ χ d_up) (epsZD ξ d_up))
    let P₁ := potentialD f δ g A h d C_h β₀ ξ p χ d_low x y z 1
    let P_low := potentialLowD β₀ χ (dualBound (z 0) C_h) d_low d_up F_low
    (∀ T : ℕ, 1 ≤ T →
      ∑ t ∈ Finset.Icc 1 T, stepSqResidual A x y (penaltySeq β₀ ξ p) t ≤
        (P₁ - P_low) / min_eps) ∧
    (∀ T : ℕ, 1 ≤ T →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, stepNormResidual A x y (penaltySeq β₀ ξ p) t ≤
        Real.sqrt (3 * ((P₁ - P_low) / min_eps) * β₀ * (1 + ξ)) *
          (T : ℝ) ^ ((p - 1) / 2)) ∧
    (∃ C > 0, ∀ T : ℕ, 1 ≤ T →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, stepNormResidual A x y (penaltySeq β₀ ξ p) t ≤
        C * (T : ℝ) ^ ((p - 1) / 2) ∧
      ∃ t_bar ∈ Finset.Icc 1 T,
        stepNormResidual A x y (penaltySeq β₀ ξ p) t_bar ≤ C * (T : ℝ) ^ ((p - 1) / 2)) := by
  intro min_eps P₁ P_low
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  obtain ⟨⟨hepsX, hepsY, hepsZ⟩, _, hP_low, hstep⟩ :=
    lemma_dec_fun_DT hδ_bot hf hg hconv_h hC hlip hd hA hsched hβ₀ htraj hbd hpen
  have hmin_pos : 0 < min_eps := lt_min hepsX (lt_min hepsY hepsZ)
  have hsum_sq : ∀ T : ℕ, 1 ≤ T →
      ∑ t ∈ Finset.Icc 1 T, stepSqResidual A x y (penaltySeq β₀ ξ p) t ≤
        (P₁ - P_low) / min_eps := by
    intro T hT
    rw [le_div_iff₀ hmin_pos, mul_comm, Finset.mul_sum]
    calc ∑ t ∈ Finset.Icc 1 T, min_eps * stepSqResidual A x y (penaltySeq β₀ ξ p) t
        ≤ ∑ t ∈ Finset.Icc 1 T,
            (potentialD f δ g A h d C_h β₀ ξ p χ d_low x y z t -
              potentialD f δ g A h d C_h β₀ ξ p χ d_low x y z (t + 1)) :=
          Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_Icc.1 ht).1
      _ = P₁ - potentialD f δ g A h d C_h β₀ ξ p χ d_low x y z (T + 1) :=
          telescope_sub_Icc _ hT
      _ ≤ P₁ - P_low := by linarith [hP_low (T + 1)]
  have hrate : ∀ T : ℕ, 1 ≤ T →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, stepNormResidual A x y (penaltySeq β₀ ξ p) t ≤
        Real.sqrt (3 * ((P₁ - P_low) / min_eps) * β₀ * (1 + ξ)) *
          (T : ℝ) ^ ((p - 1) / 2) := by
    intro T hT
    set β_T := penaltySeq β₀ ξ p T
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
    have hβ_T_bd : β_T ≤ β₀ * (1 + ξ) * (T : ℝ) ^ p := by
      have hTp : (1 : ℝ) ≤ (T : ℝ) ^ p := Real.one_le_rpow (Nat.one_le_cast.2 hT) hsc.2.2.1.1.le
      dsimp [β_T]; rw [penaltySeq_def]
      linarith [mul_le_mul_of_nonneg_left
        (by linarith : 1 + ξ * (T : ℝ) ^ p ≤ (1 + ξ) * (T : ℝ) ^ p) hβ₀.le]
    have hpt_sq : ∀ t ∈ Finset.Icc 1 T, stepNormResidual A x y (penaltySeq β₀ ξ p) t ^ 2 ≤
        3 * β_T * stepSqResidual A x y (penaltySeq β₀ ξ p) t := by
      intro t ht
      have hβ_le := penaltySeq_mono hβ₀.le hsc.1.le hsc.2.2.1.1.le (Finset.mem_Icc.1 ht).2
      have hres_nn : 0 ≤ stepSqResidual A x y (penaltySeq β₀ ξ p) t := by
        rw [stepSqResidual_def]; have := penaltySeq_pos hβ₀ hsc.1.le p t; positivity
      set s := ‖x (t + 1) - x t‖ + ‖y (t + 1) - y t‖ + ‖A (x (t + 1)) - y (t + 1)‖
      set q :=
        ‖x (t + 1) - x t‖ ^ 2 + ‖y (t + 1) - y t‖ ^ 2 + ‖A (x (t + 1)) - y (t + 1)‖ ^ 2
      rw [stepNormResidual_def]
      calc (penaltySeq β₀ ξ p t * s) ^ 2
          = penaltySeq β₀ ξ p t ^ 2 * s ^ 2 := by ring
        _ ≤ penaltySeq β₀ ξ p t ^ 2 * (3 * q) :=
            mul_le_mul_of_nonneg_left (three_sq_ge_add_sq _ _ _) (sq_nonneg _)
        _ = 3 * penaltySeq β₀ ξ p t * stepSqResidual A x y (penaltySeq β₀ ξ p) t := by
            rw [stepSqResidual_def]; dsimp [q]; ring
        _ ≤ 3 * β_T * stepSqResidual A x y (penaltySeq β₀ ξ p) t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_le (by norm_num)) hres_nn
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 T) (fun _ ↦ (1 : ℝ))
      (fun t ↦ stepNormResidual A x y (penaltySeq β₀ ξ p) t)
    have hcard : ∑ _t ∈ Finset.Icc 1 T, (1 : ℝ) ^ 2 = (T : ℝ) := by simp [Nat.card_Icc]
    simp only [one_mul, hcard] at hcs
    have hsum_bd : ∑ t ∈ Finset.Icc 1 T, stepNormResidual A x y (penaltySeq β₀ ξ p) t ^ 2 ≤
        3 * ((P₁ - P_low) / min_eps) * β₀ * (1 + ξ) * (T : ℝ) ^ p := by
      refine (Finset.sum_le_sum hpt_sq).trans ?_
      rw [← Finset.mul_sum]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hβ_T_bd (by norm_num)) (hsum_sq T hT)
        (Finset.sum_nonneg fun t _ ↦ by
          rw [stepSqResidual_def]; have := penaltySeq_pos hβ₀ hsc.1.le p t; positivity)
        (by have := hsc.1; positivity)).trans_eq (by ring)
    have hT_pow : (T : ℝ) * (T : ℝ) ^ p / (T : ℝ) ^ 2 = ((T : ℝ) ^ ((p - 1) / 2)) ^ 2 := by
      rw [← Real.rpow_one_add' hT_pos.le (by linarith [hsc.2.2.1.1] : 1 + p ≠ 0),
        ← Real.rpow_two (T : ℝ), div_eq_mul_inv, ← Real.rpow_neg hT_pos.le,
        ← Real.rpow_add hT_pos, ← Real.rpow_natCast ((T : ℝ) ^ ((p - 1) / 2)) 2,
        ← Real.rpow_mul hT_pos.le]
      congr 1; ring
    have hW_nn : 0 ≤ (P₁ - P_low) / min_eps := div_nonneg (sub_nonneg.2 (hP_low 1)) hmin_pos.le
    refine le_of_sq_le_sq ?_ (by positivity)
    calc ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, stepNormResidual A x y (penaltySeq β₀ ξ p) t) ^ 2
        = (∑ t ∈ Finset.Icc 1 T, stepNormResidual A x y (penaltySeq β₀ ξ p) t) ^ 2 / (T : ℝ) ^ 2
          := by ring
      _ ≤ ((T : ℝ) * (3 * ((P₁ - P_low) / min_eps) * β₀ * (1 + ξ) * (T : ℝ) ^ p)) / (T : ℝ) ^ 2
          := div_le_div_of_nonneg_right (hcs.trans (mul_le_mul_of_nonneg_left hsum_bd hT_pos.le))
              (sq_nonneg _)
      _ = (Real.sqrt (3 * ((P₁ - P_low) / min_eps) * β₀ * (1 + ξ)) *
            (T : ℝ) ^ ((p - 1) / 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by have := hsc.1; positivity), ← hT_pow]; ring
  refine ⟨hsum_sq, hrate, Real.sqrt (3 * ((P₁ - P_low) / min_eps) * β₀ * (1 + ξ)) + 1,
    by positivity, fun T hT ↦ ?_⟩
  set C := Real.sqrt (3 * ((P₁ - P_low) / min_eps) * β₀ * (1 + ξ)) + 1
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have havg : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, stepNormResidual A x y (penaltySeq β₀ ξ p) t ≤
      C * (T : ℝ) ^ ((p - 1) / 2) :=
    (hrate T hT).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith)
      (Real.rpow_nonneg hT_pos.le _))
  refine ⟨havg, ?_⟩
  by_contra hnone; push Not at hnone
  have hlt := Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT⟩⟩ hnone
  have hcard : ((Finset.Icc 1 T).card : ℝ) = (T : ℝ) := by
    exact_mod_cast (show (Finset.Icc 1 T).card = T by rw [Nat.card_Icc]; omega)
  rw [Finset.sum_const, nsmul_eq_mul, hcard, ← lt_div_iff₀' hT_pos] at hlt
  rw [one_div_mul_eq_div] at havg
  linarith

/-- Ergodic and pointwise step-residual convergence to zero for `FADMM-D` (`main.tex:595–601`). -/
theorem remark_5_14_D {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {L_f C_d W_d C_h β₀ ξ θ p χ d_low d_up F_low F_up : ℝ}
    (hδ_bot : ∀ u : X, δ u ≠ ⊥) (hf : IsLSmooth f L_f) (hg : ConvexOn ℝ Set.univ g)
    (hconv_h : ConvexOn ℝ Set.univ h) (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hd : IsDenomRegularD d C_d W_d) (hA : A ≠ 0)
    (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {x : ℕ → X} {y z : ℕ → Y} {lam : ℕ → ℝ}
    (htraj : IsFADMMDTrajectory f δ g A h d L_f W_d β₀ ξ θ p χ x y z lam)
    (hbd : IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up)
    (hpen : IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) C_h)) F_low d_low) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) *
      ∑ t ∈ Finset.Icc 1 T, stepNormResidual A x y (penaltySeq β₀ ξ p) t) atTop (𝓝 0) ∧
    (∀ t : ℕ, ‖x (t + 1) - x t‖ + ‖y (t + 1) - y t‖ + ‖A (x (t + 1)) - y (t + 1)‖ ≤
      β₀⁻¹ * stepNormResidual A x y (penaltySeq β₀ ξ p) t) ∧
    Tendsto (fun t : ℕ ↦
      ‖x (t + 1) - x t‖ + ‖y (t + 1) - y t‖ + ‖A (x (t + 1)) - y (t + 1)‖) atTop (𝓝 0) := by
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  obtain ⟨hsum_sq, _, C, _, hrateC⟩ :=
    theorem_conv_D hδ_bot hf hg hconv_h hC hlip hd hA hsched hβ₀ htraj hbd hpen
  refine ⟨?_, fun t ↦ ?_, ?_⟩
  · have hpow_tend : Tendsto (fun T : ℕ ↦ C * (T : ℝ) ^ ((p - 1) / 2)) atTop (𝓝 0) := by
      simpa [mul_zero] using ((tendsto_rpow_neg_atTop (by linarith [hsc.2.2.1.2] :
        0 < -((p - 1) / 2))).comp tendsto_natCast_atTop_atTop).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_tend
      (Eventually.of_forall fun T ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ by
        rw [stepNormResidual_def]; have := penaltySeq_pos hβ₀ hsc.1.le p t; positivity)) ?_
    filter_upwards [eventually_ge_atTop 1] with T hT; exact (hrateC T hT).1
  · rw [stepNormResidual_def]
    calc ‖x (t + 1) - x t‖ + ‖y (t + 1) - y t‖ + ‖A (x (t + 1)) - y (t + 1)‖
        = 1 * _ := (one_mul _).symm
      _ ≤ (β₀⁻¹ * penaltySeq β₀ ξ p t) * _ :=
          mul_le_mul_of_nonneg_right (inv_mul_penalty_ge_one hβ₀ hsc.1.le t) (by positivity)
      _ = _ := by ring
  · set min_eps := min (epsXD A θ d_up) (min (epsYD ξ χ d_up) (epsZD ξ d_up))
    set P₁ := potentialD f δ g A h d C_h β₀ ξ p χ d_low x y z 1
    set P_low := potentialLowD β₀ χ (dualBound (z 0) C_h) d_low d_up F_low
    have he_nn : ∀ t : ℕ, 0 ≤ stepSqResidual A x y (penaltySeq β₀ ξ p) t := fun t ↦ by
      rw [stepSqResidual_def]; have := penaltySeq_pos hβ₀ hsc.1.le p t; positivity
    have hrange_bd : ∀ N : ℕ, ∑ t ∈ Finset.range N, stepSqResidual A x y (penaltySeq β₀ ξ p) t ≤
        stepSqResidual A x y (penaltySeq β₀ ξ p) 0 + (P₁ - P_low) / min_eps := by
      intro N
      rcases eq_or_ne N 0 with rfl | hN
      · simp only [Finset.range_zero, Finset.sum_empty]
        exact add_nonneg (he_nn 0) ((he_nn 1).trans (by simpa using hsum_sq 1 le_rfl))
      · have hsub : Finset.range N ⊆ insert 0 (Finset.Icc 1 N) := by
          intro k hk
          rcases eq_or_ne k 0 with rfl | hk0
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_Icc.2
              ⟨Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0), (Finset.mem_range.1 hk).le⟩)
        calc ∑ t ∈ Finset.range N, stepSqResidual A x y (penaltySeq β₀ ξ p) t
            ≤ ∑ t ∈ insert 0 (Finset.Icc 1 N), stepSqResidual A x y (penaltySeq β₀ ξ p) t :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ he_nn t
          _ = stepSqResidual A x y (penaltySeq β₀ ξ p) 0 +
                ∑ t ∈ Finset.Icc 1 N, stepSqResidual A x y (penaltySeq β₀ ξ p) t :=
              Finset.sum_insert (by simp)
          _ ≤ _ := add_le_add le_rfl (hsum_sq N (Nat.pos_of_ne_zero hN))
    have hsq_tend : Tendsto (fun t : ℕ ↦ (‖x (t + 1) - x t‖ + ‖y (t + 1) - y t‖ +
        ‖A (x (t + 1)) - y (t + 1)‖) ^ 2) atTop (𝓝 0) := by
      have hupp : Tendsto (fun t : ℕ ↦ (3 * β₀⁻¹) * stepSqResidual A x y (penaltySeq β₀ ξ p) t)
          atTop (𝓝 0) := by
        simpa [mul_zero] using
          (summable_of_sum_range_le he_nn hrange_bd).tendsto_atTop_zero.const_mul (3 * β₀⁻¹)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupp
        (fun t ↦ sq_nonneg _) (fun t ↦ ?_)
      have hsum_nn : 0 ≤ ‖x (t + 1) - x t‖ ^ 2 + ‖y (t + 1) - y t‖ ^ 2 +
          ‖A (x (t + 1)) - y (t + 1)‖ ^ 2 := by positivity
      rw [stepSqResidual_def]
      calc (‖x (t + 1) - x t‖ + ‖y (t + 1) - y t‖ + ‖A (x (t + 1)) - y (t + 1)‖) ^ 2
          ≤ 3 * (1 * (‖x (t + 1) - x t‖ ^ 2 + ‖y (t + 1) - y t‖ ^ 2 +
              ‖A (x (t + 1)) - y (t + 1)‖ ^ 2)) := by
            linarith [three_sq_ge_add_sq ‖x (t + 1) - x t‖ ‖y (t + 1) - y t‖
              ‖A (x (t + 1)) - y (t + 1)‖]
        _ ≤ 3 * ((β₀⁻¹ * penaltySeq β₀ ξ p t) * (‖x (t + 1) - x t‖ ^ 2 +
              ‖y (t + 1) - y t‖ ^ 2 + ‖A (x (t + 1)) - y (t + 1)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (inv_mul_penalty_ge_one hβ₀ hsc.1.le t) hsum_nn) (by norm_num)
        _ = _ := by ring
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun t ↦ Real.sqrt_sq (by positivity)

end ConvergenceAnalysis

end Papers.arxiv_2411_07496
