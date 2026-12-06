module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Alternating Minimization Schemes for Computing Rate-Distortion-Perception
   Functions With f -Divergence Perception Constraints", arXiv:2408.15015v1,
   https://arxiv.org/abs/2408.15015v1, DOI: https://doi.org/10.1109/tit.2025.3604602. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SecondOrder.NewtonKantorovich
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2408_15015.NAMSpectrum

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Newton Approximation Method (NAM): Local Convergence, Algorithm 1, and Counterexample

Formalization of the Newton-based Alternating Minimization (NAM) inner iteration, its local
linear-contractive convergence under $f \in C^2(0, \infty)$, its local quadratic convergence under
$f \in C^3(0, \infty)$ via `PaperLib.Optimization.HasKantorovichConditionOn`, Algorithm 1
stopping error bounds,
and the counterexample refuting global Newton convergence from arbitrary initializations
(`\label{sec: NAM}`, `\label{th: Newton Approximation Method}`, and
`\label{alg: Newton Approximation}` in `main.tex` lines 423–434
and 465–487).

## Main declarations
* `namNewtonStep`, `namNewtonIter`, `namNewtonStep_eq_tauCeti`,
  `not_global_namNewtonIter_tendsto`.
* `contDiffOn_namRootMap`, `nam_local_newton_convergence`, `nam_hasKantorovichConditionOn_near`,
  `nam_local_newton_convergence_quadratic`.
* `namStoppingError`, `namOuterStep`, `namStoppingError_nonneg`,
  `namStoppingError_eq_ramRateUpperBound_sub`, `nam_alg1_ensure_rate_eq_ramRateUpperBound`,
  `nam_alg1_exact_stopping_tolerance`, `nam_alg1_approx_stopping_tolerance`.

## Source correspondence (`main.tex`)
* `\label{th: Newton Approximation Method}` (`lines 423–432`): local Newton convergence to
  `oamNextMarginal` under $f \in C^2(0, \infty)$ (`nam_local_newton_convergence`), and quadratic
  Kantorovich refinement under $f \in C^3(0, \infty)$ (`nam_hasKantorovichConditionOn_near`,
  `nam_local_newton_convergence_quadratic`).
* `\label{alg: Newton Approximation}` (`lines 465–487`): stopping error `namStoppingError` and
  tolerance guarantees on $R_U - R_L$.

## Formalization notes
* In `\label{th: Newton Approximation Method}` (`lines 424–428`), global convergence from
  arbitrary $u^{(0)} \in \mathbb{R}^{|X|}$ (or even from positive PMFs in $(0,\infty)^X$) fails
  (`not_global_namNewtonIter_tendsto`); convergence holds locally around `oamNextMarginal`. -/

public section
noncomputable section

namespace Papers.arxiv_2408_15015

open Filter InformationTheory MeasureTheory PaperLib ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 4. NAM Newton Iteration: Non-Global Convergence Counterexample (`lines 424–428`) -/

private def matrixUnitCLE {X : Type*} [Fintype X] [DecidableEq X]
    (J : Matrix X X ℝ) (hJ : IsUnit J) : (X → ℝ) ≃L[ℝ] (X → ℝ) :=
  have hu : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ
  { (Matrix.toLin' J).toContinuousLinearMap with
    invFun := Matrix.toLin' J⁻¹
    left_inv := fun v ↦ by
      change J⁻¹ *ᵥ (J *ᵥ v) = v
      rw [Matrix.mulVec_mulVec v J⁻¹ J, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    right_inv := fun v ↦ by
      change J *ᵥ (J⁻¹ *ᵥ v) = v
      rw [Matrix.mulVec_mulVec v J J⁻¹, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    continuous_toFun := (Matrix.toLin' J).toContinuousLinearMap.continuous
    continuous_invFun := (Matrix.toLin' J⁻¹).toContinuousLinearMap.continuous }

section NewtonIterDefs
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- One damped-free Newton step
$u \mapsto u - (J_T[h, u])^{-1} T[h, u]$ for `namRootMap`. -/
def namNewtonStep (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) : X → ℝ :=
  u - (namJacobianMatrix d f p_X s_D s_P h u)⁻¹ *ᵥ namRootMap d f p_X s_D s_P h u

/-- Definitional unfolding of `namNewtonStep`. -/
theorem namNewtonStep_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) : namNewtonStep d f p_X s_D s_P h u =
      u - (namJacobianMatrix d f p_X s_D s_P h u)⁻¹ *ᵥ namRootMap d f p_X s_D s_P h u := by rfl

/-- Coordinatewise evaluation of `namNewtonStep`. -/
@[simp, grind =]
theorem namNewtonStep_apply (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) (i : X) :
    namNewtonStep d f p_X s_D s_P h u i =
      u i - ((namJacobianMatrix d f p_X s_D s_P h u)⁻¹ *ᵥ namRootMap d f p_X s_D s_P h u) i := by
  rfl

/-- Newton iterate sequence $u^{(k)}$ produced by iterating `namNewtonStep` from `u₀`. -/
def namNewtonIter (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u₀ : X → ℝ) (k : ℕ) : X → ℝ :=
  (namNewtonStep d f p_X s_D s_P h)^[k] u₀

/-- Definitional unfolding of `namNewtonIter` as iterated `namNewtonStep`. -/
theorem namNewtonIter_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u₀ : X → ℝ) (k : ℕ) :
    namNewtonIter d f p_X s_D s_P h u₀ k = (namNewtonStep d f p_X s_D s_P h)^[k] u₀ := by rfl

/-- Zero-th Newton iterate equals `u₀`. -/
@[simp, grind =]
theorem namNewtonIter_zero (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u₀ : X → ℝ) : namNewtonIter d f p_X s_D s_P h u₀ 0 = u₀ := by
  rw [namNewtonIter_def, Function.iterate_zero_apply]

/-- Stepwise recurrence for `namNewtonIter`. -/
@[simp, grind =]
theorem namNewtonIter_succ (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u₀ : X → ℝ) (k : ℕ) :
    namNewtonIter d f p_X s_D s_P h u₀ (k + 1) =
      namNewtonStep d f p_X s_D s_P h (namNewtonIter d f p_X s_D s_P h u₀ k) := by
  rw [namNewtonIter_def, Function.iterate_succ_apply', ← namNewtonIter_def]

/-- Equivalence between `namNewtonStep` and `Optimization.newtonStep (namRootMap ... h)` on the
positive orthant $(0, \infty)^X$. -/
theorem namNewtonStep_eq_tauCeti {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) (d : X → X → ℝ) {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (s_D : ℝ) {s_P : ℝ} (hsP : 0 ≤ s_P) {h : X → ℝ} (hh_nn : ∀ i, 0 ≤ h i)
    (hh_pos : ∃ i, 0 < h i) {u : X → ℝ} (hu : ∀ i, 0 < u i) :
    namNewtonStep d f p_X s_D s_P h u =
      Optimization.newtonStep (namRootMap d f p_X s_D s_P h) u := by
  have huJ := isUnit_namJacobianMatrix hf_cvx hf_c2 d hp s_D hsP hh_nn hh_pos hu
  have hfderiv : HasFDerivAt (namRootMap d f p_X s_D s_P h)
      (matrixUnitCLE (namJacobianMatrix d f p_X s_D s_P h u) huJ : (X → ℝ) →L[ℝ] (X → ℝ)) u :=
    hasFDerivAt_namRootMap hf_c2 d hp s_D s_P hh_nn hh_pos hu
  unfold Optimization.newtonStep
  rw [hfderiv.fderiv, ContinuousLinearMap.inverse_equiv, namNewtonStep_def]
  rfl

end NewtonIterDefs

section NonGlobalConvergenceCounterexample

private noncomputable def namErr2AF (x : ℝ) : ℝ := Real.exp (-8 * (1 - 1 / (4 * x ^ 2)))
private noncomputable def namErr2AT (x : ℝ) : ℝ := Real.exp (-8 * (1 - 1 / (4 * (1 - x) ^ 2)))
private noncomputable def namErr2Sigma (x : ℝ) : ℝ := namErr2AF x / (namErr2AF x + namErr2AT x)

private noncomputable def namErr2Alpha (x : ℝ) : ℝ :=
  2 * namErr2Sigma x * (1 - namErr2Sigma x) * (2 / x ^ 3 + 2 / (1 - x) ^ 3)

private noncomputable def namErr2Map (x : ℝ) : ℝ :=
  (x * namErr2Alpha x + namErr2Sigma x) / (1 + namErr2Alpha x)

private lemma namErr2Alpha_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < namErr2Alpha x := by
  have hAF : 0 < namErr2AF x := Real.exp_pos _
  have hAT : 0 < namErr2AT x := Real.exp_pos _
  have hσ_pos : 0 < namErr2Sigma x := div_pos hAF (add_pos hAF hAT)
  have hσ_lt1 : namErr2Sigma x < 1 := (div_lt_one (add_pos hAF hAT)).mpr (by linarith)
  exact mul_pos (mul_pos (mul_pos zero_lt_two hσ_pos) (sub_pos.mpr hσ_lt1))
    (add_pos (div_pos zero_lt_two (pow_pos hx0 3))
      (div_pos zero_lt_two (pow_pos (sub_pos.mpr hx1) 3)))

private lemma namErr2Map_step (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
    let d : Bool → Bool → ℝ := fun a b ↦ if a = b then 0 else 1
    let p_X : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ ENNReal.ofReal (1 / 2))
      (bool_pmf_sum_local (by norm_num) (by norm_num) (by norm_num))
    let uvec : ℝ → Bool → ℝ := fun r b ↦ if b then 1 - r else r
    namNewtonStep d f p_X 0 8 (fun y ↦ (p_X y).toReal) (uvec x) = uvec (namErr2Map x) := by
  intro f d p_X uvec
  obtain ⟨hf_cvx, _, hf_c2, hd1, hd2⟩ := quad_gen_props
  have hp_ne : ∀ y : Bool, p_X y ≠ 0 := by rintro (_ | _) <;> simp [p_X]
  have hpB (y : Bool) : (p_X y).toReal = 1 / 2 := by simp [p_X]
  have hu_pos : ∀ b : Bool, 0 < uvec x b := by
    rintro (_ | _) <;> [exact hx0; exact sub_pos.mpr hx1]
  have h1mx_ne : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
  have hg_id (b : ℝ) (hb : b ≠ 0) : fDivDualTilt f (1 / 2) b = 1 - 1 / (4 * b ^ 2) := by
    rw [fDivDualTilt_def, hd1]; dsimp [f]; field_simp [hb]; ring
  have hAF_eq (z : Bool) : rdpfTiltA d f p_X 0 8 (uvec x) z false = namErr2AF x := by
    rw [rdpfTiltA_def, neg_zero, zero_mul, zero_sub, hpB, show uvec x false = x from rfl,
      hg_id x hx0.ne']; dsimp [namErr2AF]; congr 1; ring
  have hAT_eq (z : Bool) : rdpfTiltA d f p_X 0 8 (uvec x) z true = namErr2AT x := by
    rw [rdpfTiltA_def, neg_zero, zero_mul, zero_sub, hpB, show uvec x true = 1 - x from rfl,
      hg_id (1 - x) h1mx_ne]; dsimp [namErr2AT]; congr 1; ring
  have hA_sum_pos : 0 < namErr2AF x + namErr2AT x := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hZ_eq (z : Bool) : ∑ k : Bool, (p_X k).toReal * rdpfTiltA d f p_X 0 8 (uvec x) z k =
      (namErr2AF x + namErr2AT x) / 2 := by
    rw [Fintype.sum_bool, hpB, hpB, hAF_eq, hAT_eq]; ring
  have hcF : rdpfCoeffC d f p_X 0 8 (fun y ↦ (p_X y).toReal) (uvec x) false =
      2 * namErr2Sigma x := by
    rw [rdpfCoeffC_def, Fintype.sum_bool, hpB, hpB, hAF_eq, hAF_eq, hZ_eq, hZ_eq]
    dsimp [namErr2Sigma]; field_simp [hA_sum_pos.ne']; ring
  have hcT : rdpfCoeffC d f p_X 0 8 (fun y ↦ (p_X y).toReal) (uvec x) true =
      2 * (1 - namErr2Sigma x) := by
    rw [rdpfCoeffC_def, Fintype.sum_bool, hpB, hpB, hAT_eq, hAT_eq, hZ_eq, hZ_eq]
    dsimp [namErr2Sigma]; field_simp [hA_sum_pos.ne']; ring
  have hM_eq (i j : Bool) : namMMatrix d f p_X 0 8 (fun y ↦ (p_X y).toReal) (uvec x) i j =
      2 * (if i then 1 - namErr2Sigma x else namErr2Sigma x) *
        (if j then 1 - namErr2Sigma x else namErr2Sigma x) := by
    cases i <;> cases j <;>
      · rw [namMMatrix_apply, Fintype.sum_bool, hZ_eq, hZ_eq, hpB, hpB]
        simp only [hAF_eq, hAT_eq, ↓reduceIte, Bool.false_eq_true]
        dsimp [namErr2Sigma]; field_simp [hA_sum_pos.ne']; ring
  have hα_pos : 0 < namErr2Alpha x := namErr2Alpha_pos hx0 hx1
  have hden_ne : 1 + namErr2Alpha x ≠ 0 := by linarith
  set δ := (x - namErr2Sigma x) / (1 + namErr2Alpha x)
  let w : Bool → ℝ := fun b ↦ if b then -δ else δ
  set J := namJacobianMatrix d f p_X 0 8 (fun y ↦ (p_X y).toReal) (uvec x)
  have hd2' : ∀ t, deriv (deriv f) t = 2 := hd2
  have hJw : J *ᵥ w = namRootMap d f p_X 0 8 (fun y ↦ (p_X y).toReal) (uvec x) := by
    have hmulδ : (1 + namErr2Alpha x) * δ = x - namErr2Sigma x := mul_div_cancel₀ _ hden_ne
    ext b; cases b
    · rw [Matrix.mulVec, dotProduct, Fintype.sum_bool, namRootMap_def]
      dsimp [J, w]; rw [namJacobianMatrix_apply, namJacobianMatrix_apply]
      simp only [Bool.false_eq_true, ↓reduceIte, hcF, hM_eq]
      simp only [hpB, hd2', uvec, Bool.false_eq_true, ↓reduceIte]
      calc _ = (1 + namErr2Alpha x) * δ := by
              dsimp [namErr2Alpha]; field_simp [hx0.ne', h1mx_ne]; ring
        _ = x - 1 / 2 * (2 * namErr2Sigma x) := by rw [hmulδ]; ring
    · rw [Matrix.mulVec, dotProduct, Fintype.sum_bool, namRootMap_def]
      dsimp [J, w]; rw [namJacobianMatrix_apply, namJacobianMatrix_apply]
      simp only [Bool.true_eq_false, ↓reduceIte, hcT, hM_eq]
      simp only [hpB, hd2', uvec, ↓reduceIte]
      calc _ = -((1 + namErr2Alpha x) * δ) := by
              dsimp [namErr2Alpha]; field_simp [hx0.ne', h1mx_ne]; ring
        _ = 1 - x - 1 / 2 * (2 * (1 - namErr2Sigma x)) := by rw [hmulδ]; ring
  have huJ := isUnit_namJacobianMatrix hf_cvx hf_c2.contDiffOn d hp_ne 0 (s_P := 8) (by norm_num)
    (fun _ ↦ ENNReal.toReal_nonneg) ⟨false, by rw [hpB]; norm_num⟩ hu_pos
  have hJinv : J⁻¹ *ᵥ namRootMap d f p_X 0 8 (fun y ↦ (p_X y).toReal) (uvec x) = w := by
    rw [← hJw, Matrix.mulVec_mulVec w J⁻¹ J,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det J).mp huJ), Matrix.one_mulVec]
  rw [namNewtonStep_def, hJinv]
  ext b; cases b <;>
    · simp only [Pi.sub_apply, uvec, w, ↓reduceIte, Bool.false_eq_true]
      dsimp [δ, namErr2Map]; field_simp [hden_ne]; ring

private lemma namErr2Map_symm {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    namErr2Map (1 - x) = 1 - namErr2Map x := by
  have hAF : namErr2AF (1 - x) = namErr2AT x := by simp [namErr2AF, namErr2AT]
  have hAT : namErr2AT (1 - x) = namErr2AF x := by simp [namErr2AF, namErr2AT]
  have hsum : namErr2AT x + namErr2AF x ≠ 0 := (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  have hsum' : namErr2AF x + namErr2AT x ≠ 0 := by rw [add_comm]; exact hsum
  have hσ : namErr2Sigma (1 - x) = 1 - namErr2Sigma x := by
    dsimp [namErr2Sigma]; rw [hAF, hAT]; field_simp [hsum, hsum']; ring
  have hα : namErr2Alpha (1 - x) = namErr2Alpha x := by
    dsimp [namErr2Alpha]; rw [hσ, sub_sub_cancel]; ring
  have hden : 1 + namErr2Alpha x ≠ 0 := (add_pos zero_lt_one (namErr2Alpha_pos hx0 hx1)).ne'
  dsimp [namErr2Map]; rw [hσ, hα]; field_simp [hden]; ring

private lemma namErr2Map_Ioc {x : ℝ} (hx0 : 0 < x) (hx14 : x ≤ 1 / 4) :
    3 / 4 ≤ namErr2Map x ∧ namErr2Map x < 1 := by
  have hx1 : x < 1 := by linarith
  have hAF_pos : 0 < namErr2AF x := Real.exp_pos _
  have hAT_pos : 0 < namErr2AT x := Real.exp_pos _
  have hσ_lt1 : namErr2Sigma x < 1 := (div_lt_one (add_pos hAF_pos hAT_pos)).mpr (by linarith)
  have hα_pos : 0 < namErr2Alpha x := namErr2Alpha_pos hx0 hx1
  have hlt1 : namErr2Map x < 1 := by dsimp [namErr2Map]; rw [div_lt_one (by linarith)]; nlinarith
  set t : ℝ := 2 / x ^ 2 - 2 / (1 - x) ^ 2
  have hdiv2 : 2 / (1 - x) ^ 2 ≤ (2 / 9) / x ^ 2 := by
    simpa [div_eq_mul_inv] using (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2)
      (by positivity) (by nlinarith : 9 * x ^ 2 ≤ (1 - x) ^ 2)).trans_eq (by ring)
  have hid_t : (2 : ℝ) / x ^ 2 - (2 / 9) / x ^ 2 = (16 / 9) / x ^ 2 := by ring
  have ht_lb : (16 / 9 : ℝ) / x ^ 2 ≤ t := by dsimp [t]; linarith
  have ht_nn : 0 ≤ t := le_trans (div_nonneg (by norm_num) (sq_nonneg x)) ht_lb
  have hexp_ge : t ^ 3 / 6 ≤ Real.exp t := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp t ht_nn 3
  have hx3_exp : 59 ≤ x ^ 3 * Real.exp t := by
    have hpow : ((16 / 9 : ℝ) / x ^ 2) ^ 3 / 6 ≤ t ^ 3 / 6 := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg (by norm_num) (sq_nonneg x)) ht_lb 3) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left (hpow.trans hexp_ge) (pow_nonneg hx0.le 3)
    have hid : x ^ 3 * (((16 / 9 : ℝ) / x ^ 2) ^ 3 / 6) = (4096 / 4374 : ℝ) / x ^ 3 := by
      field_simp [hx0.ne']; ring
    have hinv_x3 : 64 ≤ 1 / x ^ 3 := (le_div_iff₀ (pow_pos hx0 3)).mpr (by nlinarith)
    calc (59 : ℝ) ≤ (4096 / 4374 : ℝ) * 64 := by norm_num
      _ ≤ (4096 / 4374 : ℝ) * (1 / x ^ 3) := by gcongr
      _ = x ^ 3 * (((16 / 9 : ℝ) / x ^ 2) ^ 3 / 6) := by rw [hid]; ring
      _ ≤ x ^ 3 * Real.exp t := hmul
  have hAF_eq : namErr2AF x = Real.exp t * namErr2AT x := by
    dsimp [namErr2AF, namErr2AT, t]; rw [← Real.exp_add]; congr 1
    field_simp [hx0.ne', (sub_pos.mpr hx1).ne']; ring
  have h1mσ_le_exp : 1 - namErr2Sigma x ≤ 1 / Real.exp t := by
    rw [show 1 - namErr2Sigma x = 1 / (Real.exp t + 1) by
      dsimp [namErr2Sigma]; rw [hAF_eq]; field_simp [hAT_pos.ne']; ring]
    exact one_div_le_one_div_of_le (Real.exp_pos t) (by linarith)
  have hinv_x2 : 16 ≤ 1 / x ^ 2 := (le_div_iff₀ (sq_pos_of_pos hx0)).mpr (by nlinarith)
  have ht_28 : 28 ≤ t := by
    have : (16 / 9 : ℝ) * 16 ≤ (16 / 9 : ℝ) * (1 / x ^ 2) := by gcongr
    linarith [show (16 / 9 : ℝ) * (1 / x ^ 2) = (16 / 9) / x ^ 2 by ring]
  have h1mσ_le : 1 - namErr2Sigma x ≤ 1 / 29 := h1mσ_le_exp.trans <|
    one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp t])
  have hcube : 2 / x ^ 3 + 2 / (1 - x) ^ 3 ≤ 4 / x ^ 3 := by
    have hdiv := div_le_div_of_nonneg_left zero_le_two (pow_pos hx0 3)
      (pow_le_pow_left₀ hx0.le (by linarith : x ≤ 1 - x) 3)
    linarith [show (2 : ℝ) / x ^ 3 + 2 / x ^ 3 = 4 / x ^ 3 by ring]
  have hα_le : namErr2Alpha x ≤ 8 / 59 := by
    have h1 : namErr2Alpha x ≤ 2 * 1 * (1 / Real.exp t) * (4 / x ^ 3) := by
      dsimp [namErr2Alpha]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hσ_lt1.le zero_le_two)
        h1mσ_le_exp (sub_nonneg.mpr hσ_lt1.le) (by norm_num)) hcube
        (by positivity) (by positivity)
    have hid : 2 * 1 * (1 / Real.exp t) * (4 / x ^ 3) = 8 / (x ^ 3 * Real.exp t) := by ring
    linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 8) (by norm_num) hx3_exp]
  have hge34 : 3 / 4 ≤ namErr2Map x := by
    dsimp [namErr2Map]; rw [le_div_iff₀ (by linarith)]
    linarith [mul_le_mul (by linarith : 3 / 4 - x ≤ 1) hα_le hα_pos.le zero_le_one]
  exact ⟨hge34, hlt1⟩

/-- **Counterexample (`main.tex` lines 424–428)**: Global convergence of `namNewtonIter` from an
arbitrary $u^{(0)} \in \mathbb{R}^{|X|}$ fails even on `Bool` for smooth strictly convex
$f(t) = (t - 1)^2$, uniform $p_X = h = (1/2, 1/2)$, $s_D = 0$, $s_P = 8$, and a strictly positive
initial PMF $u_0 = (1/4, 3/4)$: the iterates alternate between $(0, 1/4]$ and $[3/4, 1)$ forever,
so `namNewtonIter` has no limit and cannot converge to `oamNextMarginal`. -/
theorem not_global_namNewtonIter_tendsto :
    ∃ (f : ℝ → ℝ) (d : Bool → Bool → ℝ) (p_X h u₀ : PMF Bool) (s_D s_P : ℝ),
      ConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0 ∧ ContDiff ℝ 2 f ∧ (∀ x y, 0 ≤ d x y) ∧
      (∀ x, p_X x ≠ 0) ∧ (∀ y, h y ≠ 0) ∧ (∀ y, u₀ y ≠ 0) ∧ 0 ≤ s_D ∧ 0 ≤ s_P ∧
      (¬ ∃ L : Bool → ℝ,
        Tendsto (namNewtonIter d f p_X s_D s_P (fun y ↦ (h y).toReal)
          (fun y ↦ (u₀ y).toReal)) atTop (𝓝 L)) ∧
      ¬ Tendsto (namNewtonIter d f p_X s_D s_P (fun y ↦ (h y).toReal)
          (fun y ↦ (u₀ y).toReal))
        atTop (𝓝 (fun y ↦ (oamNextMarginal d f p_X s_D s_P h y).toReal)) := by
  let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
  obtain ⟨hf_cvx, hf1, hf_c2, _, _⟩ := quad_gen_props
  let d : Bool → Bool → ℝ := fun a b ↦ if a = b then 0 else 1
  have hd_nn : ∀ x y : Bool, 0 ≤ d x y := fun x y ↦ by dsimp [d]; split_ifs <;> norm_num
  let p_X : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ ENNReal.ofReal (1 / 2))
    (bool_pmf_sum_local (by norm_num) (by norm_num) (by norm_num))
  let u₀ : PMF Bool := PMF.ofFintype
    (fun b : Bool ↦ if b then ENNReal.ofReal (3 / 4) else ENNReal.ofReal (1 / 4))
    (bool_pmf_sum_local (by norm_num) (by norm_num) (by norm_num))
  have hp_ne : ∀ y : Bool, p_X y ≠ 0 := by rintro (_ | _) <;> simp [p_X]
  have hu₀_ne : ∀ y : Bool, u₀ y ≠ 0 := by rintro (_ | _) <;> simp [u₀]
  let uvec : ℝ → Bool → ℝ := fun r b ↦ if b then 1 - r else r
  have hu₀_eq : (fun y ↦ (u₀ y).toReal) = uvec (1 / 4) := by
    ext (_ | _) <;> simp [u₀, uvec]; norm_num
  have hinv : ∀ k : ℕ, ∃ x : ℝ,
      namNewtonIter d f p_X 0 8 (fun y ↦ (p_X y).toReal) (fun y ↦ (u₀ y).toReal) k = uvec x ∧
        0 < x ∧ x < 1 ∧ (Even k → x ≤ 1 / 4) ∧ (Odd k → 3 / 4 ≤ x) := by
    intro k; induction k with
    | zero =>
      exact ⟨1 / 4, by rw [namNewtonIter_zero, hu₀_eq], by norm_num, by norm_num,
        fun _ ↦ le_rfl, fun hodd ↦ absurd hodd (by decide)⟩
    | succ k ih =>
      rcases ih with ⟨x, hiter, hx0, hx1, heven, hodd⟩
      refine ⟨namErr2Map x,
        by rw [namNewtonIter_succ, hiter]; exact namErr2Map_step x hx0 hx1, ?_⟩
      rcases Nat.even_or_odd k with hk | hk
      · obtain ⟨h34, hlt1⟩ := namErr2Map_Ioc hx0 (heven hk)
        exact ⟨by linarith, hlt1, fun hev ↦ absurd hk (Nat.even_add_one.mp hev), fun _ ↦ h34⟩
      · obtain ⟨h34', hlt1'⟩ :=
          namErr2Map_Ioc (by linarith) (by linarith [hodd hk] : 1 - x ≤ 1 / 4)
        have hsym := namErr2Map_symm hx0 hx1
        exact ⟨by linarith, by linarith, fun _ ↦ by linarith,
          fun hod ↦ absurd hk (Nat.odd_add_one.mp hod)⟩
  have hno_lim : ¬ ∃ L : Bool → ℝ,
      Tendsto (namNewtonIter d f p_X 0 8 (fun y ↦ (p_X y).toReal)
        (fun y ↦ (u₀ y).toReal)) atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have hLF := (continuous_apply false).continuousAt.tendsto.comp hL
    have hev : ∀ m : ℕ, namNewtonIter d f p_X 0 8 (fun y ↦ (p_X y).toReal)
        (fun y ↦ (u₀ y).toReal) (2 * m) false ≤ 1 / 4 := fun m ↦ by
      rcases hinv (2 * m) with ⟨x, hiter, _, _, he, _⟩; rw [hiter]; exact he ⟨m, by omega⟩
    have hodd_bd : ∀ m : ℕ, 3 / 4 ≤ namNewtonIter d f p_X 0 8 (fun y ↦ (p_X y).toReal)
        (fun y ↦ (u₀ y).toReal) (2 * m + 1) false := fun m ↦ by
      rcases hinv (2 * m + 1) with ⟨x, hiter, _, _, _, ho⟩; rw [hiter]; exact ho ⟨m, rfl⟩
    have hsub : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun _ hn ↦ by omega⟩
    have hsub' : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun _ hn ↦ by omega⟩
    linarith [le_of_tendsto (hLF.comp hsub) (Eventually.of_forall hev),
      ge_of_tendsto (hLF.comp hsub') (Eventually.of_forall hodd_bd)]
  exact ⟨f, d, p_X, p_X, u₀, 0, 8, hf_cvx, hf1, hf_c2, hd_nn, hp_ne, hp_ne, hu₀_ne,
    le_rfl, by norm_num, hno_lim, fun ht ↦ hno_lim ⟨_, ht⟩⟩

end NonGlobalConvergenceCounterexample

/-! ### 5. Local Quadratic Convergence (`\label{th: Newton Approximation Method}`) & Algorithm 1
-/

section LocalConvergenceAndAlgorithm1

section ContDiffAndKantorovich
variable {X : Type*} [Fintype X]

/-- Smoothness `ContDiffOn ℝ 2` of `namRootMap` on $(0, \infty)^X$ when $f \in C^3(0, \infty)$,
$p_X > 0$, $h \ge 0$, and $h \not\equiv 0$. -/
theorem contDiffOn_namRootMap {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (Set.Ioi 0))
    (d : X → X → ℝ) {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0) (s_D s_P : ℝ)
    {h : X → ℝ} (hh_nn : ∀ i, 0 ≤ h i) (hh_pos : ∃ i, 0 < h i) :
    ContDiffOn ℝ 2 (namRootMap d f p_X s_D s_P h) {v : X → ℝ | ∀ i, 0 < v i} := by
  let S : Set (X → ℝ) := {v : X → ℝ | ∀ i, 0 < v i}
  have hf2 : ContDiffOn ℝ 2 f (Set.Ioi 0) := hf.of_le (by norm_num)
  have hdf2 : ContDiffOn ℝ 2 (deriv f) (Set.Ioi 0) := hf.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hcoord (k : X) : ContDiffOn ℝ 2 (fun v : X → ℝ ↦ v k) S :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k).contDiff.contDiffOn
  have hdiv (k : X) : ContDiffOn ℝ 2 (fun v : X → ℝ ↦ (p_X k).toReal / v k) S :=
    contDiffOn_const.div (hcoord k) fun v hv ↦ (hv k).ne'
  have hmap (k : X) : Set.MapsTo (fun v : X → ℝ ↦ (p_X k).toReal / v k) S (Set.Ioi 0) :=
    fun v hv ↦ div_pos (ENNReal.toReal_pos (hp k) (p_X.apply_ne_top k)) (hv k)
  have hA (x k : X) : ContDiffOn ℝ 2 (fun v : X → ℝ ↦ rdpfTiltA d f p_X s_D s_P v x k) S := by
    simp_rw [rdpfTiltA_def, fDivDualTilt_def]
    exact (contDiffOn_const.sub (contDiffOn_const.mul
      ((hf2.comp (hdiv k) (hmap k)).sub ((hdiv k).mul (hdf2.comp (hdiv k) (hmap k)))))).exp
  have hc (i : X) : ContDiffOn ℝ 2 (fun v : X → ℝ ↦ rdpfCoeffC d f p_X s_D s_P h v i) S := by
    simp_rw [rdpfCoeffC_def]
    exact ContDiffOn.sum fun x _ ↦ (contDiffOn_const.mul (hA x i)).div
      (ContDiffOn.sum fun k _ ↦ contDiffOn_const.mul (hA x k))
      fun v _ ↦ (sum_mul_rdpfTiltA_pos_local hh_nn hh_pos d f p_X s_D s_P v x).ne'
  exact contDiffOn_pi.mpr fun i ↦ by
    simp_rw [namRootMap_def]; exact (hcoord i).sub (contDiffOn_const.mul (hc i))

section KantorovichTheorem
variable [MeasurableSpace X] [MeasurableSingletonClass X]

/-- **Local Newton convergence under $C^2$ regularity (`\label{th: Newton Approximation Method}`,
`main.tex` line 424)**: when $f \in C^2(0, \infty)$ is convex with $f(1) = 0$, $p_X, h > 0$,
and $s_P \ge 0$, there exists $\delta > 0$ such that from any $u_0 \in \overline{B}(q^*, \delta)$
the iterates `namNewtonIter ... u₀` remain strictly positive, converge to
`qstar = oamNextMarginal ... h`, and contract geometrically by $1/2$ per step. -/
theorem nam_local_newton_convergence [DecidableEq X] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) (d : X → X → ℝ) {p_X : PMF X}
    (hp : ∀ x, p_X x ≠ 0) (s_D : ℝ) {s_P : ℝ} (hsP : 0 ≤ s_P)
    {h : PMF X} (hh : ∀ y, h y ≠ 0) :
    let qstar : X → ℝ := fun y ↦ (oamNextMarginal d f p_X s_D s_P h y).toReal
    let hr : X → ℝ := fun y ↦ (h y).toReal
    ∃ δ > 0, ∀ u₀ ∈ Metric.closedBall qstar δ,
      (∀ k i, 0 < namNewtonIter d f p_X s_D s_P hr u₀ k i) ∧
      Tendsto (namNewtonIter d f p_X s_D s_P hr u₀) atTop (𝓝 qstar) ∧
      ∀ k : ℕ, ‖namNewtonIter d f p_X s_D s_P hr u₀ k - qstar‖ ≤
        (1 / 2 : ℝ) ^ k * ‖u₀ - qstar‖ := by
  intro qstar hr
  let T := namRootMap d f p_X s_D s_P hr
  have hr_nn : ∀ i, 0 ≤ hr i := fun _ ↦ ENNReal.toReal_nonneg
  obtain ⟨i₀⟩ := h.support_nonempty
  have : Nonempty X := ⟨i₀⟩
  have hr_pos : ∃ i, 0 < hr i := ⟨i₀, ENNReal.toReal_pos (hh i₀) (h.apply_ne_top i₀)⟩
  have hf_diff : DifferentiableOn ℝ f (Set.Ioi 0) := hf_c2.differentiableOn (by norm_num)
  obtain ⟨_, _, hq_ne, _⟩ := oamNextMarginal_spec hf_cvx hf1 hf_diff d (s_D := s_D) hsP hp hh
  have hq_pos : ∀ i, 0 < qstar i := fun i ↦
    ENNReal.toReal_pos (hq_ne i) ((oamNextMarginal d f p_X s_D s_P h).apply_ne_top i)
  have hT_qstar : T qstar = 0 := (namRootMap_oamNextMarginal hf_cvx hf1 hf_diff d hsP hp hh).1
  let r₀ : ℝ := (Finset.univ.inf' Finset.univ_nonempty qstar) / 2
  have hr₀_pos : 0 < r₀ := by
    have := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hq_pos i
    dsimp [r₀]; linarith
  have hball_r₀ : ∀ v ∈ Metric.closedBall qstar r₀, ∀ i, 0 < v i := fun v hv i ↦ by
    have h1 : |v i - qstar i| ≤ r₀ := (norm_le_pi_norm (v - qstar) i).trans
      (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hv)
    have h2 : r₀ ≤ qstar i / 2 :=
      div_le_div_of_nonneg_right (Finset.inf'_le qstar (Finset.mem_univ i)) zero_le_two
    linarith [(abs_le.mp h1).1, hq_pos i]
  let Jmap : (X → ℝ) → ((X → ℝ) →L[ℝ] (X → ℝ)) := fun v ↦
    (Matrix.toLin' (namJacobianMatrix d f p_X s_D s_P hr v)).toContinuousLinearMap
  let Lstar := matrixUnitCLE (namJacobianMatrix d f p_X s_D s_P hr qstar)
    (isUnit_namJacobianMatrix hf_cvx hf_c2 d hp s_D hsP hr_nn hr_pos hq_pos)
  let Linv : (X → ℝ) →L[ℝ] (X → ℝ) := Lstar.symm
  let Cinv : ℝ := 2 * ‖Linv‖ + 1
  have hCinv : 0 < Cinv := by positivity
  let εJ : ℝ := 1 / (8 * Cinv)
  have hεJ : 0 < εJ := by positivity
  have hJ_cont : ContinuousAt Jmap qstar :=
    continuousAt_namJacobianMatrixCLM hf_c2 d hp s_D s_P hr_nn hr_pos hq_pos
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hJ_cont εJ hεJ
  let δ : ℝ := min r₀ (δ₁ / 2)
  have hδ : 0 < δ := lt_min hr₀_pos (half_pos hδ₁)
  have hw_pos : ∀ w ∈ Metric.closedBall qstar δ, ∀ i, 0 < w i := fun w hw ↦
    hball_r₀ w (Metric.closedBall_subset_closedBall (min_le_left _ _) hw)
  have hJ_qstar : Jmap qstar = (Lstar : (X → ℝ) →L[ℝ] (X → ℝ)) := by ext v; rfl
  have hJw_sub : ∀ w ∈ Metric.closedBall qstar δ,
      ‖Jmap w - (Lstar : (X → ℝ) →L[ℝ] (X → ℝ))‖ < εJ := fun w hw ↦ by
    have hw_δ₁ : dist w qstar < δ₁ := (Metric.mem_closedBall.mp hw).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hδ₁))
    simpa only [dist_eq_norm, hJ_qstar] using hball₁ hw_δ₁
  let g : (X → ℝ) → (X → ℝ) := fun w ↦ T w - Lstar w
  have hg_deriv : ∀ w ∈ Metric.closedBall qstar δ,
      HasFDerivAt g (Jmap w - (Lstar : (X → ℝ) →L[ℝ] (X → ℝ))) w := fun w hw ↦
    (hasFDerivAt_namRootMap hf_c2 d hp s_D s_P hr_nn hr_pos (hw_pos w hw)).sub
      Lstar.toContinuousLinearMap.hasFDerivAt
  have hstep_contr : ∀ u ∈ Metric.closedBall qstar δ,
      ‖namNewtonStep d f p_X s_D s_P hr u - qstar‖ ≤ (1 / 2 : ℝ) * ‖u - qstar‖ := by
    intro u hu
    have hu_pos := hw_pos u hu
    have hq_mem : qstar ∈ Metric.closedBall qstar δ := Metric.mem_closedBall_self hδ.le
    have hg_bound : ‖g u - g qstar‖ ≤ εJ * ‖u - qstar‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun w hw ↦ (hg_deriv w hw).differentiableAt)
        (fun w hw ↦ by rw [(hg_deriv w hw).fderiv]; exact (hJw_sub w hw).le)
        (convex_closedBall qstar δ) hq_mem hu
    have huJ := isUnit_namJacobianMatrix hf_cvx hf_c2 d hp s_D hsP hr_nn hr_pos hu_pos
    let Lu := matrixUnitCLE (namJacobianMatrix d f p_X s_D s_P hr u) huJ
    have hJ_u : Jmap u = (Lu : (X → ℝ) →L[ℝ] (X → ℝ)) := by ext v; rfl
    have hinv_star : (Jmap qstar).IsInvertible := ⟨Lstar, hJ_qstar.symm⟩
    have hMnorm : ‖(Jmap qstar).inverse‖ ≤ ‖Linv‖ := by
      rw [hJ_qstar, ContinuousLinearMap.inverse_equiv]
    have hmul_lt : ‖Linv‖ * ‖Jmap u - Jmap qstar‖ < 1 / 2 := by
      have h1 : ‖Linv‖ * ‖Jmap u - Jmap qstar‖ ≤ Cinv * εJ :=
        mul_le_mul (by dsimp [Cinv]; linarith [norm_nonneg Linv])
          (by rw [hJ_qstar]; exact (hJw_sub u hu).le) (norm_nonneg _) hCinv.le
      have h2 : Cinv * εJ = 1 / 8 := by dsimp [εJ]; field_simp [hCinv.ne']
      linarith
    have hinv_u := hinv_star.norm_inverse_le_of_mul_norm_sub_lt hMnorm (by linarith)
    have hLu_symm : ‖(Lu.symm : (X → ℝ) →L[ℝ] (X → ℝ))‖ ≤ Cinv := by
      rw [hJ_u, ContinuousLinearMap.inverse_equiv] at hinv_u
      have hdiv := div_le_div_of_nonneg_left (norm_nonneg Linv) (by norm_num : (0 : ℝ) < 1 / 2)
        (by linarith : 1 / 2 ≤ 1 - ‖Linv‖ * ‖Jmap u - Jmap qstar‖)
      exact hinv_u.trans (hdiv.trans (by dsimp [Cinv]; linarith))
    have hstep_eq : namNewtonStep d f p_X s_D s_P hr u - qstar =
        Lu.symm (((Lu : (X → ℝ) →L[ℝ] (X → ℝ)) - (Lstar : (X → ℝ) →L[ℝ] (X → ℝ))) (u - qstar) -
          (g u - g qstar)) := by
      have hinner : ((Lu : (X → ℝ) →L[ℝ] (X → ℝ)) - (Lstar : (X → ℝ) →L[ℝ] (X → ℝ)))
          (u - qstar) - (g u - g qstar) = Lu (u - qstar) - T u := by
        dsimp [g]
        rw [hT_qstar, sub_apply]
        simp only [ContinuousLinearEquiv.coe_coe, map_sub]
        abel
      rw [hinner, map_sub, ContinuousLinearEquiv.symm_apply_apply, namNewtonStep_def]
      change u - Lu.symm (T u) - qstar = u - qstar - Lu.symm (T u)
      abel
    have hdiff_le :
        ‖((Lu : (X → ℝ) →L[ℝ] (X → ℝ)) - (Lstar : (X → ℝ) →L[ℝ] (X → ℝ))) (u - qstar) -
          (g u - g qstar)‖ ≤ (2 * εJ) * ‖u - qstar‖ := by
      have h1 :
          ‖((Lu : (X → ℝ) →L[ℝ] (X → ℝ)) - (Lstar : (X → ℝ) →L[ℝ] (X → ℝ))) (u - qstar)‖ ≤
            εJ * ‖u - qstar‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (by rw [← hJ_u]; exact (hJw_sub u hu).le) (norm_nonneg _))
      calc _ ≤ ‖((Lu : (X → ℝ) →L[ℝ] (X → ℝ)) - (Lstar : (X → ℝ) →L[ℝ] (X → ℝ))) (u - qstar)‖ +
              ‖g u - g qstar‖ := norm_sub_le _ _
        _ ≤ εJ * ‖u - qstar‖ + εJ * ‖u - qstar‖ := add_le_add h1 hg_bound
        _ = (2 * εJ) * ‖u - qstar‖ := by ring
    calc ‖namNewtonStep d f p_X s_D s_P hr u - qstar‖
        = ‖(Lu.symm : (X → ℝ) →L[ℝ] (X → ℝ)) (((Lu : (X → ℝ) →L[ℝ] (X → ℝ)) -
            (Lstar : (X → ℝ) →L[ℝ] (X → ℝ))) (u - qstar) - (g u - g qstar))‖ := by
          rw [hstep_eq]; rfl
      _ ≤ ‖(Lu.symm : (X → ℝ) →L[ℝ] (X → ℝ))‖ *
            ‖((Lu : (X → ℝ) →L[ℝ] (X → ℝ)) - (Lstar : (X → ℝ) →L[ℝ] (X → ℝ))) (u - qstar) -
              (g u - g qstar)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Cinv * ((2 * εJ) * ‖u - qstar‖) :=
            mul_le_mul hLu_symm hdiff_le (norm_nonneg _) hCinv.le
      _ = (1 / 4 : ℝ) * ‖u - qstar‖ := by dsimp [εJ]; field_simp [hCinv.ne']; ring
      _ ≤ (1 / 2 : ℝ) * ‖u - qstar‖ := by gcongr; norm_num
  refine ⟨δ, hδ, fun u₀ hu₀ ↦ ?_⟩
  have hiter_bd : ∀ k : ℕ, namNewtonIter d f p_X s_D s_P hr u₀ k ∈ Metric.closedBall qstar δ ∧
      ‖namNewtonIter d f p_X s_D s_P hr u₀ k - qstar‖ ≤ (1 / 2 : ℝ) ^ k * ‖u₀ - qstar‖ := by
    intro k; induction k with
    | zero => simpa using hu₀
    | succ k ih =>
      have hstep := hstep_contr _ ih.1
      rw [namNewtonIter_succ]
      refine ⟨Metric.mem_closedBall.mpr ?_, ?_⟩
      · rw [dist_eq_norm]
        have hu_δ : ‖namNewtonIter d f p_X s_D s_P hr u₀ k - qstar‖ ≤ δ := by
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp ih.1
        linarith
      · calc ‖namNewtonStep d f p_X s_D s_P hr (namNewtonIter d f p_X s_D s_P hr u₀ k) -
              qstar‖ ≤ (1 / 2 : ℝ) * ‖namNewtonIter d f p_X s_D s_P hr u₀ k - qstar‖ := hstep
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖u₀ - qstar‖) :=
              mul_le_mul_of_nonneg_left ih.2 (by norm_num)
          _ = (1 / 2 : ℝ) ^ (k + 1) * ‖u₀ - qstar‖ := by rw [pow_succ']; ring
  refine ⟨fun k i ↦ hw_pos _ (hiter_bd k).1 i, ?_, fun k ↦ (hiter_bd k).2⟩
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun k ↦ norm_nonneg _)
    (fun k ↦ (hiter_bd k).2) ?_)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)).mul_const ‖u₀ - qstar‖

/-- Local Kantorovich conditions for `namRootMap` around `oamNextMarginal`
(`\label{th: Newton Approximation Method}`): whenever $f \in C^3(0, \infty)$ is convex with
$f(1) = 0$, $p_X, h > 0$, and $s_P \ge 0$, there exists a neighborhood of `qstar` on which
`Optimization.HasKantorovichConditionOn` holds with $K \eta \le 1 / 4$ and
`kantorovichLimit = qstar`. -/
theorem nam_hasKantorovichConditionOn_near {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf_c3 : ContDiffOn ℝ 3 f (Set.Ioi 0)) (d : X → X → ℝ)
    {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0) (s_D : ℝ) {s_P : ℝ} (hsP : 0 ≤ s_P)
    {h : PMF X} (hh : ∀ y, h y ≠ 0) :
    let qstar : X → ℝ := fun y ↦ (oamNextMarginal d f p_X s_D s_P h y).toReal
    let T := namRootMap d f p_X s_D s_P (fun y ↦ (h y).toReal)
    ∃ (r δ K : ℝ), 0 < r ∧ 0 < δ ∧ δ ≤ r / 2 ∧ 0 < K ∧
      Metric.closedBall qstar r ⊆ {v : X → ℝ | ∀ i, 0 < v i} ∧
      ∀ u₀ ∈ Metric.closedBall qstar δ,
        ∃ (L₀ : (X → ℝ) ≃L[ℝ] (X → ℝ)) (η : ℝ),
          0 ≤ η ∧ K * η ≤ 1 / 4 ∧ Optimization.kantorovichSmallerRoot η K ≤ r / 2 ∧ δ < K⁻¹ ∧
          Optimization.HasKantorovichConditionOn (Metric.closedBall qstar r) u₀ L₀ η K T ∧
          Optimization.kantorovichLimit T u₀ = qstar := by
  classical
  intro qstar T
  let hr : X → ℝ := fun y ↦ (h y).toReal
  have hr_nn : ∀ i, 0 ≤ hr i := fun _ ↦ ENNReal.toReal_nonneg
  obtain ⟨i₀⟩ := h.support_nonempty
  have : Nonempty X := ⟨i₀⟩
  have hr_pos : ∃ i, 0 < hr i := ⟨i₀, ENNReal.toReal_pos (hh i₀) (h.apply_ne_top i₀)⟩
  have hf_diff : DifferentiableOn ℝ f (Set.Ioi 0) := hf_c3.differentiableOn (by norm_num)
  have hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0) := hf_c3.of_le (by norm_num)
  obtain ⟨_, _, hq_ne, _⟩ := oamNextMarginal_spec hf_cvx hf1 hf_diff d (s_D := s_D) hsP hp hh
  have hq_pos : ∀ i, 0 < qstar i := fun i ↦
    ENNReal.toReal_pos (hq_ne i) ((oamNextMarginal d f p_X s_D s_P h).apply_ne_top i)
  have hT_qstar : T qstar = 0 := (namRootMap_oamNextMarginal hf_cvx hf1 hf_diff d hsP hp hh).1
  let S : Set (X → ℝ) := {v : X → ℝ | ∀ i, 0 < v i}
  have hS_open : IsOpen S := by
    rw [show S = ⋂ i : X, (fun v : X → ℝ ↦ v i) ⁻¹' Set.Ioi 0 by ext v; simp [S]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)
  let r₀ : ℝ := (Finset.univ.inf' Finset.univ_nonempty qstar) / 2
  have hr₀_pos : 0 < r₀ := by
    have := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hq_pos i
    dsimp [r₀]; linarith
  have hball_r₀ : Metric.closedBall qstar r₀ ⊆ S := fun v hv i ↦ by
    have h1 : |v i - qstar i| ≤ r₀ := (norm_le_pi_norm (v - qstar) i).trans
      (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hv)
    have h2 : r₀ ≤ qstar i / 2 :=
      div_le_div_of_nonneg_right (Finset.inf'_le qstar (Finset.mem_univ i)) zero_le_two
    linarith [(abs_le.mp h1).1, hq_pos i]
  have hT_c2 : ContDiffOn ℝ 2 T S := contDiffOn_namRootMap hf_c3 d hp s_D s_P hr_nn hr_pos
  have hTf_c1 : ContDiffOn ℝ 1 (fderiv ℝ T) S := hT_c2.fderiv_of_isOpen hS_open (by norm_num)
  obtain ⟨L₁, hL₁⟩ := (hT_c2.mono hball_r₀).exists_lipschitzOnWith (by norm_num)
    (convex_closedBall qstar r₀) (isCompact_closedBall qstar r₀)
  obtain ⟨L₂, hL₂⟩ := (hTf_c1.mono hball_r₀).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall qstar r₀) (isCompact_closedBall qstar r₀)
  let Lstar := matrixUnitCLE (namJacobianMatrix d f p_X s_D s_P hr qstar)
    (isUnit_namJacobianMatrix hf_cvx hf_c2 d hp s_D hsP hr_nn hr_pos hq_pos)
  let Linv : (X → ℝ) →L[ℝ] (X → ℝ) := Lstar.symm
  have hLqstar : fderiv ℝ T qstar = (Lstar : (X → ℝ) →L[ℝ] (X → ℝ)) :=
    (hasFDerivAt_namRootMap hf_c2 d hp s_D s_P hr_nn hr_pos hq_pos).fderiv
  have hinv_star : (fderiv ℝ T qstar).IsInvertible := ⟨Lstar, hLqstar.symm⟩
  let Cinv : ℝ := 2 * ‖Linv‖ + 1
  have hCinv : 0 < Cinv := by positivity
  let K : ℝ := Cinv * ((L₂ : ℝ) + 1)
  have hK : 0 < K := by positivity
  let r : ℝ := min r₀ (1 / (2 * Cinv * ((L₂ : ℝ) + 1)))
  have hr_pos' : 0 < r := lt_min hr₀_pos (by positivity)
  have hr_r₀ : r ≤ r₀ := min_le_left _ _
  let C₁ : ℝ := Cinv * ((L₁ : ℝ) + 1)
  have hC₁ : 0 < C₁ := by positivity
  let δ : ℝ := min (r / 2) (min (1 / (4 * K * C₁)) (min (r / (4 * C₁)) (1 / (2 * K))))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
    (by positivity)))
  refine ⟨r, δ, K, hr_pos', hδ, min_le_left _ _, hK,
    (Metric.closedBall_subset_closedBall hr_r₀).trans hball_r₀, fun u₀ hu₀ ↦ ?_⟩
  have hδ_r2 : δ ≤ r / 2 := min_le_left _ _
  have hu₀_r : u₀ ∈ Metric.closedBall qstar r :=
    Metric.closedBall_subset_closedBall (by linarith) hu₀
  have hu₀_r₀ : u₀ ∈ Metric.closedBall qstar r₀ := Metric.closedBall_subset_closedBall hr_r₀ hu₀_r
  have hsub_star : ‖fderiv ℝ T u₀ - fderiv ℝ T qstar‖ ≤ (L₂ : ℝ) * r := by
    simpa only [dist_eq_norm] using
      (hL₂.norm_sub_le hu₀_r₀ (Metric.mem_closedBall_self hr₀_pos.le)).trans
        (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hu₀_r)
          L₂.coe_nonneg)
  have hMnorm : ‖(fderiv ℝ T qstar).inverse‖ ≤ ‖Linv‖ := by
    rw [hLqstar, ContinuousLinearMap.inverse_equiv]
  have hsmall_le : ‖Linv‖ * ‖fderiv ℝ T u₀ - fderiv ℝ T qstar‖ ≤ 1 / 2 := by
    have hr_bd : r ≤ 1 / (2 * Cinv * ((L₂ : ℝ) + 1)) := min_le_right _ _
    calc _ ≤ Cinv * ((L₂ : ℝ) * r) := mul_le_mul (by linarith) hsub_star (norm_nonneg _) hCinv.le
      _ ≤ Cinv * (((L₂ : ℝ) + 1) * (1 / (2 * Cinv * ((L₂ : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (by linarith) hr_bd hr_pos'.le (by positivity)) hCinv.le
      _ = 1 / 2 := by field_simp [hCinv.ne', (show (L₂ : ℝ) + 1 ≠ 0 by positivity)]
  obtain ⟨L₀, hL₀⟩ := hinv_star.of_mul_norm_sub_lt hMnorm (by linarith)
  have hinv_u₀ := hinv_star.norm_inverse_le_of_mul_norm_sub_lt hMnorm (by linarith)
  let L₀inv : (X → ℝ) →L[ℝ] (X → ℝ) := L₀.symm
  have hL₀_symm : ‖L₀inv‖ ≤ Cinv := by
    have hdiv := div_le_div_of_nonneg_left (norm_nonneg Linv) (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith : 1 / 2 ≤ 1 - ‖Linv‖ * ‖fderiv ℝ T u₀ - fderiv ℝ T qstar‖)
    conv_lhs at hinv_u₀ => rw [← hL₀, ContinuousLinearMap.inverse_equiv]
    exact hinv_u₀.trans (hdiv.trans (by dsimp [Cinv]; linarith))
  let η : ℝ := C₁ * ‖u₀ - qstar‖
  have hη : 0 ≤ η := mul_nonneg hC₁.le (norm_nonneg _)
  have hu₀_dist : ‖u₀ - qstar‖ ≤ δ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hu₀
  have hKη : K * η ≤ 1 / 4 := by
    have hδ1 : δ ≤ 1 / (4 * K * C₁) := (min_le_right _ _).trans (min_le_left _ _)
    calc K * η ≤ K * (C₁ * δ) := by dsimp [η]; gcongr
      _ ≤ K * (C₁ * (1 / (4 * K * C₁))) := by gcongr
      _ = 1 / 4 := by field_simp [hK.ne', hC₁.ne']
  have hsmall_rad : Optimization.kantorovichSmallerRoot η K ≤ r / 2 := by
    have hδ2 : δ ≤ r / (4 * C₁) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (Optimization.kantorovichSmallerRoot_le_two_mul_eta hη hK (by linarith)).trans <|
      calc 2 * η ≤ 2 * (C₁ * δ) := by dsimp [η]; gcongr
        _ ≤ 2 * (C₁ * (r / (4 * C₁))) := by gcongr
        _ = r / 2 := by field_simp [hC₁.ne']; ring
  have hδ_K : δ < K⁻¹ :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt <| by
      rw [← one_div]; exact div_lt_div_of_pos_left zero_lt_one hK (by linarith)
  have hball_sub : Metric.closedBall u₀ (Optimization.kantorovichSmallerRoot η K) ⊆
      Metric.closedBall qstar r := fun x hx ↦ Metric.mem_closedBall.mpr <| by
    have hx1 := Metric.mem_closedBall.mp hx; have hx2 := Metric.mem_closedBall.mp hu₀
    linarith [dist_triangle x u₀ qstar]
  have hkan : Optimization.HasKantorovichConditionOn (Metric.closedBall qstar r) u₀ L₀ η K T := by
    refine ⟨convex_closedBall qstar r, hu₀_r, hη, hK, by linarith, hball_sub,
      fun x hx ↦ (hT_c2.differentiableOn (by norm_num)).differentiableAt
        (hS_open.mem_nhds (hball_r₀ (Metric.closedBall_subset_closedBall hr_r₀ hx))),
      hL₀.symm, ?_, fun x hx y hy ↦ ?_⟩
    · have hTu : ‖T u₀ - T qstar‖ ≤ (L₁ : ℝ) * ‖u₀ - qstar‖ := by
        simpa only [dist_eq_norm] using
          hL₁.norm_sub_le hu₀_r₀ (Metric.mem_closedBall_self hr₀_pos.le)
      calc ‖L₀.symm (T u₀)‖ = ‖L₀inv (T u₀ - T qstar)‖ := by rw [hT_qstar, sub_zero]; rfl
        _ ≤ ‖L₀inv‖ * ‖T u₀ - T qstar‖ := ContinuousLinearMap.le_opNorm L₀inv _
        _ ≤ Cinv * ((L₁ : ℝ) * ‖u₀ - qstar‖) := mul_le_mul hL₀_symm hTu (norm_nonneg _) hCinv.le
        _ ≤ Cinv * (((L₁ : ℝ) + 1) * ‖u₀ - qstar‖) := by gcongr; linarith
        _ = C₁ * ‖u₀ - qstar‖ := by dsimp [C₁]; ring
    · have hDf : ‖fderiv ℝ T y - fderiv ℝ T x‖ ≤ (L₂ : ℝ) * ‖y - x‖ := by
        simpa only [dist_eq_norm] using hL₂.norm_sub_le
          (Metric.closedBall_subset_closedBall hr_r₀ hy)
          (Metric.closedBall_subset_closedBall hr_r₀ hx)
      calc ‖L₀inv.comp (fderiv ℝ T y - fderiv ℝ T x)‖ ≤ ‖L₀inv‖ * ‖fderiv ℝ T y - fderiv ℝ T x‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ Cinv * ((L₂ : ℝ) * ‖y - x‖) := mul_le_mul hL₀_symm hDf (norm_nonneg _) hCinv.le
        _ ≤ Cinv * (((L₂ : ℝ) + 1) * ‖y - x‖) := by gcongr; linarith
        _ = K * ‖y - x‖ := by dsimp [K]; ring
  have hdist_rev : ‖qstar - u₀‖ < K⁻¹ := by rw [norm_sub_rev]; exact hu₀_dist.trans_lt hδ_K
  exact ⟨L₀, η, hη, hKη, hsmall_rad, hδ_K, hkan,
    (hkan.eq_kantorovichLimit_of_apply_eq_zero (Metric.mem_closedBall_self hr_pos'.le) hT_qstar
      (hdist_rev.trans_le (Optimization.inv_le_kantorovichLargerRoot hK))).symm⟩

/-- **Local quadratic convergence under $C^3$ regularity
(`\label{th: Newton Approximation Method}`)**: around `qstar = oamNextMarginal ... h`,
`namNewtonIter ... u₀` stays strictly positive for all `k : ℕ`, converges to `qstar`, and
satisfies the quadratic Kantorovich error bound. -/
theorem nam_local_newton_convergence_quadratic [DecidableEq X] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hf_c3 : ContDiffOn ℝ 3 f (Set.Ioi 0)) (d : X → X → ℝ) {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (s_D : ℝ) {s_P : ℝ} (hsP : 0 ≤ s_P) {h : PMF X} (hh : ∀ y, h y ≠ 0) :
    let qstar : X → ℝ := fun y ↦ (oamNextMarginal d f p_X s_D s_P h y).toReal
    let hr : X → ℝ := fun y ↦ (h y).toReal
    ∃ δ > 0, ∀ u₀ ∈ Metric.closedBall qstar δ,
      (∀ k i, 0 < namNewtonIter d f p_X s_D s_P hr u₀ k i) ∧
      Tendsto (namNewtonIter d f p_X s_D s_P hr u₀) atTop (𝓝 qstar) ∧
      ∃ K η : ℝ, 0 < K ∧ 0 ≤ η ∧ K * η ≤ 1 / 4 ∧
        ∀ k : ℕ, ‖qstar - namNewtonIter d f p_X s_D s_P hr u₀ k‖ ≤
          (2 * (K * η)) ^ (2 ^ k - 1) * (2 * η / 2 ^ k) := by
  intro qstar hr
  obtain ⟨r, δ, K, _, hδ, _, hK, hball_pos, hnear⟩ :=
    nam_hasKantorovichConditionOn_near hf_cvx hf1 hf_c3 d hp s_D hsP hh
  refine ⟨δ, hδ, fun u₀ hu₀ ↦ ?_⟩
  obtain ⟨L₀, η, hη, hKη, _, _, hkan, hlim⟩ := hnear u₀ hu₀
  obtain ⟨i₀⟩ := h.support_nonempty
  have hr_pos : ∃ i, 0 < hr i := ⟨i₀, ENNReal.toReal_pos (hh i₀) (h.apply_ne_top i₀)⟩
  have hiter_eq : ∀ k : ℕ, namNewtonIter d f p_X s_D s_P hr u₀ k =
      Optimization.newtonIter (namRootMap d f p_X s_D s_P hr) u₀ k ∧
      ∀ i, 0 < namNewtonIter d f p_X s_D s_P hr u₀ k i := by
    intro k; induction k with
    | zero =>
      refine ⟨rfl, fun i ↦ ?_⟩
      rw [namNewtonIter_zero]
      exact hball_pos (hkan.closedBall_subset (by simpa using hkan.newtonIter_mem_closedBall 0)) i
    | succ k ih =>
      have heq : namNewtonIter d f p_X s_D s_P hr u₀ (k + 1) =
          Optimization.newtonIter (namRootMap d f p_X s_D s_P hr) u₀ (k + 1) := by
        rw [namNewtonIter_succ, ih.1, Optimization.newtonIter_succ]
        exact namNewtonStep_eq_tauCeti hf_cvx (hf_c3.of_le (by norm_num)) d hp s_D hsP
          (fun _ ↦ ENNReal.toReal_nonneg) hr_pos (by rw [← ih.1]; exact ih.2)
      refine ⟨heq, fun i ↦ ?_⟩
      rw [heq]
      exact hball_pos (hkan.closedBall_subset (hkan.newtonIter_mem_closedBall (k + 1))) i
  have hfun_eq : namNewtonIter d f p_X s_D s_P hr u₀ =
      Optimization.newtonIter (namRootMap d f p_X s_D s_P hr) u₀ := funext fun k ↦ (hiter_eq k).1
  refine ⟨fun k i ↦ (hiter_eq k).2 i, ?_, K, η, hK, hη, hKη, fun k ↦ ?_⟩ <;>
    · dsimp only [qstar]; rw [hfun_eq, ← hlim]
      first | exact hkan.tendsto_newtonIter |
        exact hkan.norm_kantorovichLimit_sub_newtonIter_le_quadratic k

end KantorovichTheorem
end ContDiffAndKantorovich

section Algorithm1Stopping
variable {X : Type*} [Fintype X]

/-- Stopping error $\omega = \log c_{\max}[u, v] - \sum_y u(y) c[u, v](y) \log c[u, v](y)$ from
`\label{alg: Newton Approximation}` (`main.tex` line 476). -/
def namStoppingError (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u : PMF X) (v : X → ℝ) : ℝ :=
  Real.log (rdpfCoeffCMax d f p_X s_D s_P (fun i ↦ (u i).toReal) v) -
    ∑ y : X, (u y).toReal * rdpfCoeffC d f p_X s_D s_P (fun i ↦ (u i).toReal) v y *
      Real.log (rdpfCoeffC d f p_X s_D s_P (fun i ↦ (u i).toReal) v y)

/-- Definitional unfolding of `namStoppingError`. -/
theorem namStoppingError_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u : PMF X) (v : X → ℝ) :
    namStoppingError d f p_X s_D s_P u v =
      Real.log (rdpfCoeffCMax d f p_X s_D s_P (fun i ↦ (u i).toReal) v) -
        ∑ y : X, (u y).toReal * rdpfCoeffC d f p_X s_D s_P (fun i ↦ (u i).toReal) v y *
          Real.log (rdpfCoeffC d f p_X s_D s_P (fun i ↦ (u i).toReal) v y) := by rfl

/-- Exact outer marginal update $q^{(n+1)} = q_Y[q^{(n)}]$ of Algorithm 1
(`\label{alg: Newton Approximation}`). -/
def namOuterStep (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ) (h : PMF X) : PMF X :=
  oamNextMarginal d f p_X s_D s_P h

/-- Definitional unfolding of `namOuterStep`. -/
theorem namOuterStep_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ) (h : PMF X) :
    namOuterStep d f p_X s_D s_P h = oamNextMarginal d f p_X s_D s_P h := by rfl

/-- Nonnegativity $0 \le \omega$ of `namStoppingError`. -/
theorem namStoppingError_nonneg (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u : PMF X) (v : X → ℝ) : 0 ≤ namStoppingError d f p_X s_D s_P u v := by
  rw [namStoppingError_def, sub_nonneg]
  have hsum : ∑ y : X, (u y).toReal * rdpfCoeffC d f p_X s_D s_P (fun i ↦ (u i).toReal) v y *
      Real.log (rdpfCoeffC d f p_X s_D s_P (fun i ↦ (u i).toReal) v y) ≤
      ∑ y : X, (u y).toReal * rdpfCoeffC d f p_X s_D s_P (fun i ↦ (u i).toReal) v y *
        Real.log (rdpfCoeffCMax d f p_X s_D s_P (fun i ↦ (u i).toReal) v) :=
    Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
      (Real.log_le_log (rdpfCoeffC_pos d f p_X s_D s_P u v y)
        (le_rdpfCoeffCMax d f p_X s_D s_P _ v y))
      (mul_nonneg ENNReal.toReal_nonneg (rdpfCoeffC_pos d f p_X s_D s_P u v y).le)
  simpa only [← Finset.sum_mul, sum_mul_rdpfCoeffC_eq_one, one_mul] using hsum

/-- Exact identity `namStoppingError = R_U - R_L`. -/
theorem namStoppingError_eq_ramRateUpperBound_sub (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P D P : ℝ) (u : PMF X) (v : X → ℝ) :
    namStoppingError d f p_X s_D s_P u v =
      ramRateUpperBound d f p_X s_D s_P D P u v - ramRateLowerBound d f p_X s_D s_P D P u v := by
  rw [namStoppingError_def, ramRateUpperBound_def, ramRateLowerBound_def]; ring

section Algorithm1Theorems
variable [MeasurableSpace X] [MeasurableSingletonClass X]

/-- **Algorithm 1 `Ensure` identity (`main.tex` line 484)**: the returned formula
$\tilde{W}[u, v] - s_D D_s - s_P P_s - \sum_y u(y) c(y) \log c(y)$ equals
`ramRateUpperBound = channelMutualInfoNat p_X Qhat`. -/
theorem nam_alg1_ensure_rate_eq_ramRateUpperBound {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (d : X → X → ℝ) {p_X u : PMF X} (hp : ∀ x, p_X x ≠ 0) (hu : ∀ y, u y ≠ 0)
    (s_D s_P : ℝ) {v : X → ℝ} (hv : ∀ y, 0 < v y) :
    let Qhat := rdpfTiltedChannel d f p_X s_D s_P u v
    let qhat := rdpfTiltedMarginal d f p_X s_D s_P u v
    let D_s := expectedDistortion p_X Qhat d
    let P_s := pmfFDivReal f p_X qhat
    ramWFunctional d f p_X s_D s_P u v - s_D * D_s - s_P * P_s -
        ∑ y : X, (u y).toReal * rdpfCoeffC d f p_X s_D s_P (fun i ↦ (u i).toReal) v y *
          Real.log (rdpfCoeffC d f p_X s_D s_P (fun i ↦ (u i).toReal) v y) =
      ramRateUpperBound d f p_X s_D s_P D_s P_s u v ∧
      ramRateUpperBound d f p_X s_D s_P D_s P_s u v = channelMutualInfoNat p_X Qhat :=
  ⟨by rw [ramRateUpperBound_def]; ring,
    (channelMutualInfoNat_eq_ramRateUpperBound hf hf1 d hp hu s_D s_P hv).symm⟩

/-- **Algorithm 1 exact stopping tolerance (`\label{alg: Newton Approximation}`)**: when the outer
iterate `q = namOuterStep ... u` satisfies `namStoppingError < ε`, `ramRateLowerBound` and
`ramRateUpperBound` bracket `rdpfReal p_X d (pmfFDiv f) D P` within `ε`. -/
theorem nam_alg1_exact_stopping_tolerance {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ)
    {p_X u : PMF X} (hp : ∀ x, p_X x ≠ 0) (hu : ∀ y, u y ≠ 0)
    {s_D s_P : ℝ} (hsD : 0 ≤ s_D) (hsP : 0 ≤ s_P) {ε : ℝ} :
    let q := namOuterStep d f p_X s_D s_P u
    let v : X → ℝ := fun y ↦ (q y).toReal
    let Q := oamNextChannel d f p_X s_D s_P u
    let D := expectedDistortion p_X Q d
    let P := pmfFDivReal f p_X q
    namStoppingError d f p_X s_D s_P u v < ε →
      ramRateLowerBound d f p_X s_D s_P D P u v ≤ rdpfReal p_X d (pmfFDiv f) D P ∧
      rdpfReal p_X d (pmfFDiv f) D P ≤ ramRateUpperBound d f p_X s_D s_P D P u v ∧
      ramRateUpperBound d f p_X s_D s_P D P u v -
        ramRateLowerBound d f p_X s_D s_P D P u v < ε := by
  intro q v Q D P hω
  obtain ⟨hlow, hup, _⟩ := oam_rate_bounds hf hf1 hdiff d hp hu hsD hsP
  refine ⟨hlow, hup, ?_⟩
  dsimp only [v, q] at hω; rw [namOuterStep_def] at hω
  rwa [← namStoppingError_eq_ramRateUpperBound_sub]

/-- **Algorithm 1 approximate inner stopping tolerance**: when $f \in C^2(0, \infty)$ is convex
with $f(1) = 0$, $p_X, u > 0$, $s_D, s_P \ge 0$, and $\varepsilon > 0$, any positive approximation
$v$ sufficiently close to `oamNextMarginal ... u` (such as `namNewtonIter ... k` for large $k$)
satisfies $R_L - \varepsilon < R(D, P) \le R_U$ and, when $\omega < \varepsilon$,
$R_U - R(D, P) < 2\varepsilon$. -/
theorem nam_alg1_approx_stopping_tolerance {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) (d : X → X → ℝ)
    {p_X u : PMF X} (hp : ∀ x, p_X x ≠ 0) (hu : ∀ y, u y ≠ 0)
    {s_D s_P : ℝ} (hsD : 0 ≤ s_D) (hsP : 0 ≤ s_P) {ε : ℝ} (hε : 0 < ε) :
    let qstar : X → ℝ := fun y ↦ (oamNextMarginal d f p_X s_D s_P u y).toReal
    ∃ δ > 0, ∀ v ∈ Metric.ball qstar δ,
      (∀ y, 0 < v y) ∧
      let Qhat := rdpfTiltedChannel d f p_X s_D s_P u v
      let qhat := rdpfTiltedMarginal d f p_X s_D s_P u v
      let D := expectedDistortion p_X Qhat d
      let P := pmfFDivReal f p_X qhat
      ramRateLowerBound d f p_X s_D s_P D P u v - ε < rdpfReal p_X d (pmfFDiv f) D P ∧
      rdpfReal p_X d (pmfFDiv f) D P ≤ ramRateUpperBound d f p_X s_D s_P D P u v ∧
      (namStoppingError d f p_X s_D s_P u v < ε →
        ramRateUpperBound d f p_X s_D s_P D P u v - rdpfReal p_X d (pmfFDiv f) D P < 2 * ε) := by
  intro qstar
  have hf_diff : DifferentiableOn ℝ f (Set.Ioi 0) := hf_c2.differentiableOn (by norm_num)
  have hf1_c : ContDiffOn ℝ 1 (deriv f) (Set.Ioi 0) :=
    hf_c2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  obtain ⟨hfp, _, hq_ne, _⟩ := oamNextMarginal_spec hf_cvx hf1 hf_diff d (s_D := s_D) hsP hp hu
  have hq_pos : ∀ i, 0 < qstar i := fun i ↦
    ENNReal.toReal_pos (hq_ne i) ((oamNextMarginal d f p_X s_D s_P u).apply_ne_top i)
  obtain ⟨i₀⟩ := u.support_nonempty
  have : Nonempty X := ⟨i₀⟩
  obtain ⟨_, _, hc_cont⟩ := continuousAt_rdpfTiltA_and_coeffC hf_diff.continuousOn
    hf1_c.continuousOn d hp s_D s_P (fun _ ↦ ENNReal.toReal_nonneg)
    ⟨i₀, ENNReal.toReal_pos (hu i₀) (u.apply_ne_top i₀)⟩ hq_pos
  let qR (v : X → ℝ) (y : X) : ℝ :=
    (u y).toReal * rdpfCoeffC d f p_X s_D s_P (fun i ↦ (u i).toReal) v y
  let bregErr (v : X → ℝ) : ℝ := s_P * ((∑ y : X, qR v y * f ((p_X y).toReal / qR v y)) -
    (∑ y : X, v y * f ((p_X y).toReal / v y)) -
    ∑ y : X, (qR v y - v y) * fDivDualTilt f (p_X y).toReal (v y))
  have hbreg_eq (v : X → ℝ) (hv : ∀ y, 0 < v y) :
      bregErr v = s_P * pmfFDivBregman f p_X (rdpfTiltedMarginal d f p_X s_D s_P u v) v := by
    have hqn : ∀ y, rdpfTiltedMarginal d f p_X s_D s_P u v y ≠ 0 := fun y h0 ↦
      hu y ((rdpfTiltedMarginal_eq_zero_iff d f p_X s_D s_P u v y).mp h0)
    rw [pmfFDivBregman_def, (pmfFDivReal_eq_sum_of_forall_ne_zero hf_cvx hf1 hp hqn).2,
      fDivCoordSum_def]
    simp_rw [rdpfTiltedMarginal_toReal_eq_mul_rdpfCoeffC]; rfl
  have hbreg_qstar : bregErr qstar = 0 := by
    rw [hbreg_eq qstar hq_pos, hfp.symm, pmfFDivBregman_def,
      (pmfFDivReal_eq_sum_of_forall_ne_zero hf_cvx hf1 hp hq_ne).2, fDivCoordSum_def]
    simp [qstar]
  have hbreg_cont : ContinuousAt bregErr qstar := by
    have hqR_c (y : X) : ContinuousAt (fun v ↦ qR v y) qstar := continuousAt_const.mul (hc_cont y)
    have hqR_pos (y : X) : 0 < qR qstar y := mul_pos
      (ENNReal.toReal_pos (hu y) (u.apply_ne_top y)) (rdpfCoeffC_pos d f p_X s_D s_P u qstar y)
    have hpy_pos (y : X) : 0 < (p_X y).toReal := ENNReal.toReal_pos (hp y) (p_X.apply_ne_top y)
    refine continuousAt_const.mul (((continuousAt_sum_finset Finset.univ fun y _ ↦
      (hqR_c y).mul ((hf_diff.continuousOn.continuousAt
        (Ioi_mem_nhds (div_pos (hpy_pos y) (hqR_pos y)))).comp (x := qstar)
        (continuousAt_const.div (hqR_c y) (hqR_pos y).ne'))).sub
      (continuousAt_sum_finset Finset.univ fun y _ ↦
        (continuous_apply y).continuousAt.mul ((hf_diff.continuousOn.continuousAt
          (Ioi_mem_nhds (div_pos (hpy_pos y) (hq_pos y)))).comp (x := qstar)
          (continuousAt_const.div (continuous_apply y).continuousAt (hq_pos y).ne')))).sub
      (continuousAt_sum_finset Finset.univ fun y _ ↦
        ((hqR_c y).sub (continuous_apply y).continuousAt).mul
          (continuousAt_fDivDualTilt_coord hf_diff.continuousOn hf1_c.continuousOn
            (hpy_pos y) y (hq_pos y))))
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hbreg_cont ε hε
  let δ₂ : ℝ := Finset.univ.inf' Finset.univ_nonempty qstar
  have hδ₂ : 0 < δ₂ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hq_pos i
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv ↦ ?_⟩
  have hv_pos : ∀ y, 0 < v y := fun y ↦ by
    have h1 : |v y - qstar y| < δ₂ := lt_of_le_of_lt (norm_le_pi_norm (v - qstar) y)
      (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hv).trans_le (min_le_right _ _))
    linarith [(abs_lt.mp h1).1, Finset.inf'_le qstar (Finset.mem_univ y)]
  have hb_lt : s_P * pmfFDivBregman f p_X (rdpfTiltedMarginal d f p_X s_D s_P u v) v < ε := by
    have hb := hball₁ ((Metric.mem_ball.mp hv).trans_le (min_le_left _ _))
    rw [hbreg_eq v hv_pos, hbreg_qstar, Real.dist_eq, sub_zero] at hb
    exact (le_abs_self _).trans_lt hb
  have hlow := ramRateLowerBound_sub_bregman_le_rdpfReal hf_cvx hf1 hf_diff d hp hu hsD hsP hv_pos
  have hup := (rdpfReal_le_ramRateUpperBound hf_cvx hf1 d hp hu s_D s_P hv_pos).2
  refine ⟨hv_pos, by dsimp only at hlow ⊢; linarith, hup, fun hω ↦ ?_⟩
  rw [namStoppingError_eq_ramRateUpperBound_sub d f p_X s_D s_P
    (expectedDistortion p_X (rdpfTiltedChannel d f p_X s_D s_P u v) d)
    (pmfFDivReal f p_X (rdpfTiltedMarginal d f p_X s_D s_P u v)) u v] at hω
  dsimp only at hlow ⊢; linarith

end Algorithm1Theorems
end Algorithm1Stopping
end LocalConvergenceAndAlgorithm1

end Papers.arxiv_2408_15015
end
