module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youbang Sun, Shixiang Chen, Alfredo Garcia,
   Shahin Shahrampour, "Retraction-Free Decentralized Non-convex Optimization with Orthogonal
   Constraints", arXiv:2405.11590 (v1), https://arxiv.org/abs/2405.11590. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11590.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2405_11590.MeritCalculus

/-!
# Counterexample for Omitted Basin Minimality (`arXiv:2405.11590v1`)

Concrete counterexample on `Matrix (Fin 3) (Fin 1) ℝ` satisfying `IsConnectedMixingNetwork`,
`HasSmoothLocalObjectives`, and `HasLocalRiemannianPL` around `S = {±e₃}` with `f_S^* = 0`,
showing that omitting `HasLocalBasinMinOn` refutes `lem:KL-QG`, `lem:descent_lemma`, and
`lem:bound_y_PL` inside `St(3, 1) ∩ D(S, δ)`.

## Main declarations

* `Papers.arxiv_2405_11590.omittedBasinMinCounterexample`: compactly supported `C³`
  counterexample refuting `lem:KL-QG`, `lem:descent_lemma`, and `lem:bound_y_PL` when
  `HasLocalBasinMinOn` is omitted.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_11590

open Filter Matrix Metric Set Topology
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Shared Network, Isometric Column Bridge, and Calculus Helpers -/

private def eCol {d : ℕ} (a : Fin d) : Matrix (Fin d) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = a then 1 else 0

@[simp]
private theorem eCol_apply {d : ℕ} (a i : Fin d) (j : Fin 1) :
    eCol a i j = if i = a then 1 else 0 := rfl

private theorem frob_inner_eq {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    ⟪A, B⟫_ℝ = ∑ i, ∑ j, A i j * B i j := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]

private theorem frob_norm_sq_eq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frob_inner_eq]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem abs_entry_le_frob_norm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ ‖A‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, frob_norm_sq_eq]
  exact (Finset.single_le_sum (fun b _ ↦ sq_nonneg (A i b)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg (A a b))
      (Finset.mem_univ i))

private def toVec (d : ℕ) (x : Matrix (Fin d) (Fin 1) ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ x i 0

private def ofVec (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ w.ofLp i

private theorem norm_toVec {d : ℕ} (x : Matrix (Fin d) (Fin 1) ℝ) : ‖toVec d x‖ = ‖x‖ := by
  have hsq : ‖toVec d x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, frob_norm_sq_eq]; simp [toVec, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (toVec d x), norm_nonneg x]

private theorem norm_ofVec {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : ‖ofVec d w‖ = ‖w‖ := by
  have h : toVec d (ofVec d w) = w := by ext i; rfl
  rw [← norm_toVec, h]

private theorem inner_ofVec_left {d : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (x : Matrix (Fin d) (Fin 1) ℝ) : ⟪ofVec d w, x⟫_ℝ = ⟪w, toVec d x⟫_ℝ := by
  rw [frob_inner_eq, PiLp.inner_apply]; simp [ofVec, toVec, mul_comm]

private def toVecCLE (d : ℕ) : Matrix (Fin d) (Fin 1) ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := toVec d
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  invFun := ofVec d
  left_inv x := by ext i j; fin_cases j; rfl
  right_inv w := by ext i; rfl
  continuous_toFun := (Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact norm_toVec (x - y)).continuous
  continuous_invFun := (Isometry.of_dist_eq fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact norm_ofVec (u - v)).continuous

@[simp]
private theorem toVecCLE_apply {d : ℕ} (x : Matrix (Fin d) (Fin 1) ℝ) :
    toVecCLE d x = toVec d x := rfl

@[simp]
private theorem toVecCLE_symm_apply {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    (toVecCLE d).symm w = ofVec d w := rfl

private theorem hasGradientAt_comp_toVec {d : ℕ} {G : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : EuclideanSpace ℝ (Fin d)} {x : Matrix (Fin d) (Fin 1) ℝ}
    (hG : HasFDerivAt G (innerSL ℝ w) (toVec d x)) :
    HasGradientAt (fun y ↦ G (toVec d y)) (ofVec d w) x := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Asymptotics.isLittleO_iff.mp
    (hG.isLittleO.comp_tendsto (toVecCLE d).continuous.continuousAt) hc] with y hy
  have hsub : toVec d y - toVec d x = toVec d (y - x) := by ext i; rfl
  simpa only [Function.comp_apply, toVecCLE_apply, hsub, innerSL_apply_apply, ← inner_ofVec_left,
    norm_toVec] using hy

private def projE {d : ℕ} (a : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ w.ofLp a, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun w ↦ by change |w.ofLp a| ≤ 1 * ‖w‖; simpa using PiLp.norm_apply_le w a)

@[simp]
private theorem projE_apply {d : ℕ} (a : Fin d) (w : EuclideanSpace ℝ (Fin d)) :
    projE a w = w.ofLp a := rfl

private theorem hasFDerivAt_projE {d : ℕ} (a : Fin d) (w : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp a) (innerSL ℝ (toVec d (eCol a))) w :=
  (projE a).hasFDerivAt.congr_fderiv <| ContinuousLinearMap.ext fun u ↦ by
    rw [projE_apply, innerSL_apply_apply, PiLp.inner_apply]; simp [toVec, eCol]

private theorem mem_stiefel_col_iff {d : ℕ} (x : Matrix (Fin d) (Fin 1) ℝ) :
    x ∈ Matrix.stiefelMatrixSet (Fin d) (Fin 1) ↔ ∑ i : Fin d, (x i 0) ^ 2 = 1 := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
  refine ⟨fun hx ↦ by simpa [Matrix.mul_apply, sq] using congr_fun (congr_fun hx 0) 0, fun hx ↦ ?_⟩
  ext j₁ j₂; fin_cases j₁; fin_cases j₂; simpa [Matrix.mul_apply, sq] using hx

private theorem norm_gram_sub_one_col {d : ℕ} (x : Matrix (Fin d) (Fin 1) ℝ) :
    ‖xᵀ * x - 1‖ = |(∑ i : Fin d, (x i 0) ^ 2) - 1| := by
  have hsq : ‖xᵀ * x - 1‖ ^ 2 = ((∑ i : Fin d, (x i 0) ^ 2) - 1) ^ 2 := by
    rw [frob_norm_sq_eq]; simp [Matrix.mul_apply, sq]
  simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using congr_arg Real.sqrt hsq

private def twoMix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)

private theorem twoMix_singularValue_one : mixingSecondSingularValue twoMix = 0 := by
  rw [mixingSecondSingularValue_def]
  refine Matrix.singularValue_eq_zero_of_rank_le ?_
  have hmul : twoMix = (Matrix.of fun _ _ : _ ↦ (1 : ℝ)) *
      (Matrix.of fun _ _ : _ ↦ (1 / 2 : ℝ) : Matrix (Fin 1) (Fin 2) ℝ) := by
    ext i j; simp [twoMix, Matrix.mul_apply]
  rw [hmul]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))

private theorem twoMix_connected : IsConnectedMixingNetwork (⊤ : SimpleGraph (Fin 2)) twoMix := by
  rw [isConnectedMixingNetwork_def]
  refine ⟨SimpleGraph.connected_top, by ext i j; rfl, ?_,
    fun _ _ hij hadj ↦ False.elim (hadj (by simpa using hij)), ?_⟩
  · rw [mem_doublyStochastic_iff_sum]
    exact ⟨fun _ _ ↦ by norm_num [twoMix], fun _ ↦ by simp [twoMix], fun _ ↦ by simp [twoMix]⟩
  · rw [twoMix_singularValue_one]; norm_num

private theorem combinedLip_ge_L {n d r : ℕ} {L : ℝ} (γ lam ε : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) : L ≤ combinedLip L γ lam ε f := by
  refine (le_trans ?_ (gradLipBound_le_combinedLip L γ lam ε f))
  rw [gradLipBound_def]; exact le_max_left _ _

private theorem gammaLowerBound_pos {d r : ℕ} {L lam ε : ℝ} (hL : 0 < L) (hlam : 0 < lam)
    (hε34 : ε < 3 / 4) (g : Matrix (Fin d) (Fin r) ℝ → ℝ) : 0 < gammaLowerBound L lam ε g := by
  rw [gammaLowerBound_def]
  have hs : 0 ≤ symGradBound ε g := by
    rw [symGradBound_def]; refine Real.sSup_nonneg ?_; rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _
  have h1 : 0 < 3 - 4 * ε := by linarith
  have h2 : 0 < 1 - ε := by linarith
  have hterm1 : 0 < L * (1 - ε) := mul_pos hL h2
  have hterm3 : 0 ≤ gradLipBound L ε g ^ 2 * ((1 + ε) ^ 2 / (lam * (1 - ε))) := by positivity
  exact mul_pos (div_pos (by norm_num) h1) (by linarith)

private theorem safeStepSize_twoMix_pos {G lam ε Lp : ℝ}
    (hG : 0 ≤ G) (hlam : 0 < lam) (hε0 : 0 < ε) (hε1 : ε < 1) (hLp : 0 < Lp) :
    0 < safeStepSize 2 (mixingSecondSingularValue twoMix) G lam ε Lp := by
  rw [twoMix_singularValue_one, safeStepSize_def]
  have h1m : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have hden1 : 0 < G + lam * ε * (1 + ε) := by
    have : 0 < lam * ε * (1 + ε) := by positivity
    linarith
  have hden2 : 0 < G ^ 2 + lam ^ 2 * (1 + ε) * ε ^ 2 + ε ^ 4 * lam ^ 2 / 16 := by
    have : 0 < lam ^ 2 * (1 + ε) * ε ^ 2 := by positivity
    nlinarith [sq_nonneg G, show 0 ≤ ε ^ 4 * lam ^ 2 / 16 by positivity]
  refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;> positivity


/-! ### 2. Counterexample 3: Omitted Basin Minimality (`HasLocalBasinMinOn`) -/

private def henonS (u v : ℝ) : ℝ := u - (v + 27 * u ^ 2) ^ 2 / 27
private def henonT (u v : ℝ) : ℝ := v + 27 * u ^ 2
private def polyH (s t : ℝ) : ℝ := 100 * s ^ 2 + t ^ 2 * (t ^ 2 - 10 * t + 17)
private def basinF (u v : ℝ) : ℝ := polyH (henonS u v) (henonT u v)
private def polyHs (s : ℝ) : ℝ := 200 * s
private def polyHt (t : ℝ) : ℝ := 2 * t * (2 * t ^ 2 - 15 * t + 17)

private def basinFu (u v : ℝ) : ℝ :=
  polyHs (henonS u v) * (1 - 4 * u * henonT u v) + polyHt (henonT u v) * (54 * u)

private def basinFv (u v : ℝ) : ℝ :=
  polyHs (henonS u v) * (-(2 / 27 : ℝ) * henonT u v) + polyHt (henonT u v)

private theorem inv_jacobian_s (u v : ℝ) :
    basinFu u v - 54 * u * basinFv u v = polyHs (henonS u v) := by
  simp only [basinFu, basinFv]; ring

private theorem inv_jacobian_t (u v : ℝ) :
    (2 / 27 : ℝ) * henonT u v * basinFu u v + (1 - 4 * u * henonT u v) * basinFv u v =
      polyHt (henonT u v) := by simp only [basinFu, basinFv]; ring

private theorem basinF_grad_pos_of_annulus {u v : ℝ}
    (hlo : (1 / 100 : ℝ) ^ 2 ≤ u ^ 2 + v ^ 2) (hhi : u ^ 2 + v ^ 2 ≤ 9 / 16) :
    0 < (basinFu u v) ^ 2 + (basinFv u v) ^ 2 := by
  by_contra hle
  have hFu0 : basinFu u v = 0 := by nlinarith [sq_nonneg (basinFu u v), sq_nonneg (basinFv u v)]
  have hFv0 : basinFv u v = 0 := by nlinarith [sq_nonneg (basinFu u v), sq_nonneg (basinFv u v)]
  have hs0 : henonS u v = 0 := by
    have h := inv_jacobian_s u v; rw [hFu0, hFv0] at h; simp only [polyHs] at h; linarith
  have hht0 : 2 * henonT u v * (2 * (henonT u v) ^ 2 - 15 * henonT u v + 17) = 0 := by
    have h := inv_jacobian_t u v; rw [hFu0, hFv0] at h; simpa [polyHt] using h
  have hus : u = (henonT u v) ^ 2 / 27 := by simp [henonS, henonT] at hs0 ⊢; linarith
  have hvt : v = henonT u v - 27 * u ^ 2 := by simp [henonT]
  generalize henonT u v = t at hht0 hus hvt
  by_cases ht0 : t = 0
  · subst ht0; norm_num at hus; subst hus; norm_num at hvt; subst hvt; nlinarith
  · have hq0 : 2 * t ^ 2 - 15 * t + 17 = 0 :=
      (mul_eq_zero.mp hht0).resolve_left (mul_ne_zero two_ne_zero ht0)
    by_cases ht1 : t ≤ 1
    · nlinarith [sq_nonneg (1 - t)]
    · by_cases ht6 : 6 ≤ t
      · have : 4 / 3 ≤ u := by nlinarith
        nlinarith [sq_nonneg v]
      · by_cases ht75 : 7 / 5 ≤ t
        · nlinarith
        · have : u < 49 / 675 := by nlinarith
          have : 0 ≤ u := by rw [hus]; positivity
          have : 23 / 27 < v := by nlinarith
          nlinarith [sq_nonneg u]

private theorem basinF_inner_pl {u v : ℝ} (hsm : u ^ 2 + v ^ 2 ≤ (1 / 100 : ℝ) ^ 2) :
    0 ≤ basinF u v ∧ basinF u v ≤ (basinFu u v) ^ 2 + (basinFv u v) ^ 2 := by
  have hu : -1 / 100 ≤ u ∧ u ≤ 1 / 100 := ⟨by nlinarith [sq_nonneg v], by nlinarith [sq_nonneg v]⟩
  have hv : -1 / 100 ≤ v ∧ v ≤ 1 / 100 := ⟨by nlinarith [sq_nonneg u], by nlinarith [sq_nonneg u]⟩
  have ht_b : -1 / 50 ≤ henonT u v ∧ henonT u v ≤ 1 / 50 := by
    have hu2 : u ^ 2 ≤ 1 / 10000 := by nlinarith
    exact ⟨by simp only [henonT]; nlinarith [sq_nonneg u], by simp only [henonT]; nlinarith⟩
  have hjs := (inv_jacobian_s u v).symm
  have hjt := (inv_jacobian_t u v).symm
  rw [basinF]
  generalize henonS u v = s at hjs ⊢
  generalize henonT u v = t at ht_b hjt ⊢
  generalize basinFu u v = fu at hjs hjt ⊢
  generalize basinFv u v = fv at hjs hjt ⊢
  have hnn : 0 ≤ polyH s t := by
    simp only [polyH]; have : 0 ≤ t ^ 2 - 10 * t + 17 := by nlinarith [sq_nonneg t]
    nlinarith [sq_nonneg s, sq_nonneg t]
  have hup : polyH s t ≤ 100 * s ^ 2 + 18 * t ^ 2 := by
    simp only [polyH]; have : t ^ 2 - 10 * t + 17 ≤ 18 := by nlinarith
    nlinarith [sq_nonneg t]
  have hcs1 : 40000 * s ^ 2 ≤ 2 * (fu ^ 2 + fv ^ 2) := by
    have h1 : (200 * s) ^ 2 = (fu - 54 * u * fv) ^ 2 := by simp only [polyHs] at hjs; rw [hjs]
    have hu54 : (54 * u) ^ 2 ≤ 1 := by nlinarith
    have h2 : (fu - 54 * u * fv) ^ 2 ≤ (1 + (54 * u) ^ 2) * (fu ^ 2 + fv ^ 2) := by
      nlinarith [sq_nonneg (54 * u * fu + fv)]
    nlinarith [sq_nonneg fu, sq_nonneg fv]
  have hcs2 : 1024 * t ^ 2 ≤ 2 * (fu ^ 2 + fv ^ 2) := by
    have hq : 16 ≤ 2 * t ^ 2 - 15 * t + 17 := by nlinarith [sq_nonneg t]
    have hq2 : 256 ≤ (2 * t ^ 2 - 15 * t + 17) ^ 2 := by nlinarith
    have hlo_t : 1024 * t ^ 2 ≤ (polyHt t) ^ 2 := by simp only [polyHt]; nlinarith [sq_nonneg t]
    rw [hjt] at hlo_t
    have hut : -1 / 5000 ≤ u * t ∧ u * t ≤ 1 / 5000 := ⟨by nlinarith, by nlinarith⟩
    have hc : ((2 / 27 : ℝ) * t) ^ 2 + (1 - 4 * u * t) ^ 2 ≤ 2 := by nlinarith
    have h2 : ((2 / 27 : ℝ) * t * fu + (1 - 4 * u * t) * fv) ^ 2 ≤
        (((2 / 27 : ℝ) * t) ^ 2 + (1 - 4 * u * t) ^ 2) * (fu ^ 2 + fv ^ 2) := by
      nlinarith [sq_nonneg ((1 - 4 * u * t) * fu - (2 / 27 : ℝ) * t * fv)]
    nlinarith [sq_nonneg fu, sq_nonneg fv]
  exact ⟨hnn, by nlinarith⟩

private def basinVecRaw (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  basinF (1000 * w.ofLp 0) (1000 * w.ofLp 1)

private def basinBumpE : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
  ⟨2, 3, by norm_num, by norm_num⟩

private def basinVecG (w : EuclideanSpace ℝ (Fin 3)) : ℝ := basinBumpE w * basinVecRaw w
private def basinG (x : Matrix (Fin 3) (Fin 1) ℝ) : ℝ := basinVecG (toVec 3 x)
private def basinObj : Fin 2 → Matrix (Fin 3) (Fin 1) ℝ → ℝ := fun _ ↦ basinG

private theorem globalObj_basinObj : globalObj basinObj = basinG := by
  ext x; simp [globalObj_def, basinObj]

private theorem contDiff_basinVecG : ContDiff ℝ 3 basinVecG := by
  have hu : ContDiff ℝ 3 (fun w : EuclideanSpace ℝ (Fin 3) ↦ 1000 * w.ofLp 0) :=
    contDiff_const.mul (projE (d := 3) 0).contDiff
  have hv : ContDiff ℝ 3 (fun w : EuclideanSpace ℝ (Fin 3) ↦ 1000 * w.ofLp 1) :=
    contDiff_const.mul (projE (d := 3) 1).contDiff
  have ht : ContDiff ℝ 3 (fun w : EuclideanSpace ℝ (Fin 3) ↦
      henonT (1000 * w.ofLp 0) (1000 * w.ofLp 1)) :=
    hv.add (contDiff_const.mul (hu.pow 2))
  have hs : ContDiff ℝ 3 (fun w : EuclideanSpace ℝ (Fin 3) ↦
      henonS (1000 * w.ofLp 0) (1000 * w.ofLp 1)) :=
    hu.sub ((ht.pow 2).div_const 27)
  exact basinBumpE.contDiff.mul ((contDiff_const.mul (hs.pow 2)).add
    ((ht.pow 2).mul (((ht.pow 2).sub (contDiff_const.mul ht)).add contDiff_const)))

private theorem hasFDerivAt_basinVecRaw (w : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt basinVecRaw
      (innerSL ℝ ((1000 * basinFu (1000 * w.ofLp 0) (1000 * w.ofLp 1)) • toVec 3 (eCol 0) +
        (1000 * basinFv (1000 * w.ofLp 0) (1000 * w.ofLp 1)) • toVec 3 (eCol 1))) w := by
  let u := 1000 * w.ofLp 0; let v := 1000 * w.ofLp 1
  let du := (1000 : ℝ) • innerSL ℝ (toVec 3 (eCol 0))
  let dv := (1000 : ℝ) • innerSL ℝ (toVec 3 (eCol 1))
  have hu : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ 1000 * z.ofLp 0) du w :=
    (hasFDerivAt_projE 0 w).const_mul 1000
  have hv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ 1000 * z.ofLp 1) dv w :=
    (hasFDerivAt_projE 1 w).const_mul 1000
  have hu2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ 27 * (1000 * z.ofLp 0) ^ 2)
      ((54 * u) • du) w := by
    have hc := ((hasDerivAt_pow 2 u).const_mul 27).comp_hasFDerivAt w hu
    exact hc.congr_fderiv <| ContinuousLinearMap.ext fun z ↦ by
      simp only [smul_apply, smul_eq_mul, u]; ring
  have ht : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦
      henonT (1000 * z.ofLp 0) (1000 * z.ofLp 1)) (dv + (54 * u) • du) w := hv.add hu2
  have hs : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦
      henonS (1000 * z.ofLp 0) (1000 * z.ofLp 1))
      (du - ((2 / 27 : ℝ) * henonT u v) • (dv + (54 * u) • du)) w := by
    have hc := hu.sub (((hasDerivAt_pow 2 (henonT u v)).div_const (27 : ℝ)).comp_hasFDerivAt w ht)
    exact hc.congr_fderiv <| ContinuousLinearMap.ext fun z ↦ by
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, u, v, henonT]; ring
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦
      100 * (henonS (1000 * z.ofLp 0) (1000 * z.ofLp 1)) ^ 2)
      (polyHs (henonS u v) • (du - ((2 / 27 : ℝ) * henonT u v) • (dv + (54 * u) • du))) w := by
    have hc := ((hasDerivAt_pow 2 (henonS u v)).const_mul 100).comp_hasFDerivAt w hs
    exact hc.congr_fderiv <| ContinuousLinearMap.ext fun z ↦ by
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, u, v, polyHs]; ring
  have hp1 := hasDerivAt_pow 2 (henonT u v)
  have hp2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 10 * t + 17) (2 * henonT u v - 10) (henonT u v) :=
    ((hp1.sub ((hasDerivAt_id (henonT u v)).const_mul 10)).add_const 17).congr_deriv (by ring)
  have hpt : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (t ^ 2 - 10 * t + 17))
      (polyHt (henonT u v)) (henonT u v) :=
    (hp1.mul hp2).congr_deriv (by simp only [polyHt]; ring)
  have htot := h1.add (hpt.comp_hasFDerivAt w ht)
  exact htot.congr_fderiv <| ContinuousLinearMap.ext fun z ↦ by
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, inner_add_left,
      inner_smul_left, RCLike.conj_to_real, du, dv, u, v, basinFu, basinFv]; ring

private theorem basinVecG_eq_raw_of_norm_le_two {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ ≤ 2) :
    basinVecG w = basinVecRaw w := by
  have hmem : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) basinBumpE.rIn := by
    simpa [basinBumpE, dist_zero_right] using hw
  rw [basinVecG, basinBumpE.one_of_mem_closedBall hmem, one_mul]

private theorem basinG_eq_raw_of_norm_le_two {x : Matrix (Fin 3) (Fin 1) ℝ} (hx : ‖x‖ ≤ 2) :
    basinG x = basinF (1000 * x 0 0) (1000 * x 1 0) :=
  basinVecG_eq_raw_of_norm_le_two (by rwa [norm_toVec])

private theorem gradient_basinG_eq (x : Matrix (Fin 3) (Fin 1) ℝ) :
    gradient basinG x = ofVec 3 (gradient basinVecG (toVec 3 x)) := by
  have hd : DifferentiableAt ℝ basinVecG (toVec 3 x) :=
    (contDiff_basinVecG.differentiable (by norm_num)).differentiableAt
  exact (hasGradientAt_comp_toVec (x := x)
    (hasGradientAt_iff_hasFDerivAt.mp hd.hasGradientAt)).gradient

private theorem contDiff_gradient_basinVecG : ContDiff ℝ 2 (gradient basinVecG) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.contDiff.comp
    (contDiff_basinVecG.fderiv_right (m := 2) (by norm_num))

private theorem continuous_relGrad_basinG :
    Continuous (fun x : Matrix (Fin 3) (Fin 1) ℝ ↦ ‖relGrad basinG x‖) := by
  have hcg : Continuous (gradient basinG) := by
    rw [show gradient basinG = fun x ↦ ofVec 3 (gradient basinVecG (toVec 3 x)) from
      funext gradient_basinG_eq]
    exact (toVecCLE 3).symm.continuous.comp
      (contDiff_gradient_basinVecG.continuous.comp (toVecCLE 3).continuous)
  have hc1 := hcg.matrix_mul continuous_id.matrix_transpose
  have hc2 : Continuous (fun x : Matrix (Fin 3) (Fin 1) ℝ ↦ (gradient basinG x * xᵀ).skewPart) := by
    simp only [Matrix.skewPart_def]
    exact (continuous_const (y := (2 : ℝ)⁻¹)).smul (hc1.sub hc1.matrix_transpose)
  simpa only [relGrad_def, id_eq] using (hc2.matrix_mul continuous_id).norm

private theorem gradient_basinG_of_norm_lt_two {x : Matrix (Fin 3) (Fin 1) ℝ} (hx : ‖x‖ < 2) :
    gradient basinG x =
      (1000 * basinFu (1000 * x 0 0) (1000 * x 1 0)) • eCol 0 +
        (1000 * basinFv (1000 * x 0 0) (1000 * x 1 0)) • eCol 1 := by
  have hw : ‖toVec 3 x‖ < 2 := by rwa [norm_toVec]
  have hev : basinVecG =ᶠ[𝓝 (toVec 3 x)] basinVecRaw := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with w hw'
    exact basinVecG_eq_raw_of_norm_le_two (le_of_lt hw')
  have hg := (hasGradientAt_comp_toVec (x := x)
    ((hasFDerivAt_basinVecRaw (toVec 3 x)).congr_of_eventuallyEq hev)).gradient
  change gradient (fun y ↦ basinVecG (toVec 3 y)) x = _
  rw [hg]; ext a b; fin_cases b; fin_cases a <;> simp [ofVec, toVec, eCol]

private theorem basinObj_exists_smooth :
    ∃ L G : ℝ, HasSmoothLocalObjectives L G (1 / 4) basinObj := by
  have hcd_hessE : ContDiff ℝ 1 (fderiv ℝ (gradient basinVecG)) :=
    contDiff_gradient_basinVecG.fderiv_right (m := 1) (by norm_num)
  have hopen3 : IsOpen {z : EuclideanSpace ℝ (Fin 3) | 3 < ‖z‖} :=
    isOpen_lt continuous_const continuous_norm
  have hgrad_zero : ∀ w : EuclideanSpace ℝ (Fin 3), 3 < ‖w‖ → gradient basinVecG w = 0 := by
    intro w hw
    have hev : basinVecG =ᶠ[𝓝 w] 0 := by
      filter_upwards [hopen3.mem_nhds hw] with z hz
      have hd : basinBumpE.rOut ≤ dist z 0 := by simpa [basinBumpE] using le_of_lt hz
      simp [basinVecG, basinBumpE.zero_of_le_dist hd]
    have hg : HasGradientAt basinVecG 0 w := by
      rw [hasGradientAt_iff_hasFDerivAt, map_zero]
      exact (hasFDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq hev
    exact hg.gradient
  have hhess_zero : ∀ w : EuclideanSpace ℝ (Fin 3), 3 < ‖w‖ →
      fderiv ℝ (gradient basinVecG) w = 0 := fun w hw ↦ by
    have hev : gradient basinVecG =ᶠ[𝓝 w] 0 := by
      filter_upwards [hopen3.mem_nhds hw] with z hz; exact hgrad_zero z hz
    exact ((hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 3)) w).congr_of_eventuallyEq hev).fderiv
  have hK4 : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4) :=
    isCompact_closedBall 0 4
  obtain ⟨w1, -, hw1⟩ := hK4.exists_isMaxOn ⟨0, by simp⟩ hcd_hessE.continuous.norm.continuousOn
  obtain ⟨x3, -, hx3⟩ := (isCompact_closedBall (0 : Matrix (Fin 3) (Fin 1) ℝ) 2).exists_isMaxOn
    ⟨0, by simp⟩ continuous_relGrad_basinG.continuousOn
  let L : ℝ := ‖fderiv ℝ (gradient basinVecG) w1‖ + 1
  refine ⟨L, ‖relGrad basinG x3‖, ?_⟩
  rw [hasSmoothLocalObjectives_def]
  refine ⟨by positivity, norm_nonneg _, fun _ ↦ ?_, ?_, fun _ x hx ↦ ?_⟩
  · rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd : DifferentiableAt ℝ basinVecG (toVec 3 x) :=
        (contDiff_basinVecG.differentiable (by norm_num)).differentiableAt
      have hg := hasGradientAt_comp_toVec (x := x)
        (hasGradientAt_iff_hasFDerivAt.mp hd.hasGradientAt)
      dsimp only [basinObj]
      rw [gradient_basinG_eq x]
      exact hasGradientAt_iff_hasFDerivAt.mp hg
    · have hbnd : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 3))),
          ‖fderiv ℝ (gradient basinVecG) z‖ ≤ L := fun z _ ↦ by
        by_cases hz : ‖z‖ ≤ 4
        · have hm : ‖fderiv ℝ (gradient basinVecG) z‖ ≤ ‖fderiv ℝ (gradient basinVecG) w1‖ :=
            hw1 (by simpa using hz)
          linarith
        · rw [hhess_zero z (by linarith), norm_zero]; positivity
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (contDiff_gradient_basinVecG.differentiable (by norm_num)).differentiableAt)
        hbnd convex_univ (mem_univ (toVec 3 y)) (mem_univ (toVec 3 x))
      have hsub : gradient basinG x - gradient basinG y =
          ofVec 3 (gradient basinVecG (toVec 3 x) - gradient basinVecG (toVec 3 y)) := by
        rw [gradient_basinG_eq, gradient_basinG_eq]; ext a b; rfl
      have hsub_v : toVec 3 x - toVec 3 y = toVec 3 (x - y) := by ext i; rfl
      rw [hsub_v, norm_toVec] at hmv
      simpa only [basinObj, hsub, norm_ofVec] using hmv
  · rw [globalObj_basinObj]
    exact (contDiff_basinVecG.of_le (by norm_num)).comp (toVecCLE 3).contDiff
  · rw [mem_safetyRegion_iff, norm_gram_sub_one_col] at hx
    have hsq : ‖x‖ ^ 2 < 2 ^ 2 := by
      rw [frob_norm_sq_eq]
      have hsum : (∑ i : Fin 3, (x i 0) ^ 2) ≤ 5 / 4 := by linarith [(abs_le.mp hx).2]
      simpa using lt_of_le_of_lt hsum (by norm_num)
    exact hx3 (by simpa using (by nlinarith [norm_nonneg x] : ‖x‖ ≤ 2))

private def xNorth : Matrix (Fin 3) (Fin 1) ℝ := eCol 2
private def xSouth : Matrix (Fin 3) (Fin 1) ℝ := -eCol 2
private def basinMinSet : Set (Matrix (Fin 3) (Fin 1) ℝ) := {xNorth, xSouth}

private theorem xNorth_mem_stiefel : xNorth ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1) := by
  rw [mem_stiefel_col_iff, Fin.sum_univ_three]; simp [xNorth, eCol]

private theorem xSouth_mem_stiefel : xSouth ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1) := by
  rw [mem_stiefel_col_iff, Fin.sum_univ_three]; simp [xSouth, eCol]

private theorem norm_eq_one_of_mem_stiefel_three {x : Matrix (Fin 3) (Fin 1) ℝ}
    (hx : x ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1)) : ‖x‖ = 1 := by
  have hsq : ‖x‖ ^ 2 = 1 := by rw [frob_norm_sq_eq]; simpa using (mem_stiefel_col_iff x).mp hx
  nlinarith [norm_nonneg x]

private theorem stiefel_rot_partial_zero {x : Matrix (Fin 3) (Fin 1) ℝ}
    (hxst : x ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1))
    (hxmin : IsLocalMinOn basinG (Matrix.stiefelMatrixSet (Fin 3) (Fin 1)) x)
    (hx2 : x 2 0 ≠ 0) (a : Fin 3) (ha2 : a ≠ 2) :
    (if a = 0 then basinFu (1000 * x 0 0) (1000 * x 1 0)
      else basinFv (1000 * x 0 0) (1000 * x 1 0)) = 0 := by
  have hx_sum : (x 0 0) ^ 2 + (x 1 0) ^ 2 + (x 2 0) ^ 2 = 1 := by
    simpa [Fin.sum_univ_three] using (mem_stiefel_col_iff x).mp hxst
  have hlt2 : ‖toVec 3 x‖ < 2 := by
    rw [norm_toVec, norm_eq_one_of_mem_stiefel_three hxst]; norm_num
  have hev : basinVecG =ᶠ[𝓝 (toVec 3 x)] basinVecRaw := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt2] with w hw'
    exact basinVecG_eq_raw_of_norm_le_two (le_of_lt hw')
  have hfd := (hasFDerivAt_basinVecRaw (toVec 3 x)).congr_of_eventuallyEq hev
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hxmin
  let b : Fin 3 := if a = 0 then 1 else 0
  let γ : ℝ → Matrix (Fin 3) (Fin 1) ℝ := fun θ ↦
    (x a 0 * Real.cos θ + x 2 0 * Real.sin θ) • eCol a + (x b 0) • eCol b +
      (-x a 0 * Real.sin θ + x 2 0 * Real.cos θ) • eCol 2
  have hγ_st : ∀ θ : ℝ, γ θ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1) := fun θ ↦ by
    rw [mem_stiefel_col_iff, Fin.sum_univ_three]
    fin_cases a
    · simp [γ, b, eCol]; nlinarith [Real.cos_sq_add_sin_sq θ]
    · simp [γ, b, eCol]; nlinarith [Real.cos_sq_add_sin_sq θ]
    · exact False.elim (ha2 rfl)
  have hγ_zero : γ 0 = x := by
    ext i j; fin_cases j; fin_cases a
    · fin_cases i <;> simp [γ, b, eCol]
    · fin_cases i <;> simp [γ, b, eCol]
    · exact False.elim (ha2 rfl)
  have hγ_deriv : HasDerivAt (fun θ ↦ toVec 3 (γ θ))
      (x 2 0 • toVec 3 (eCol a) - x a 0 • toVec 3 (eCol 2)) 0 := by
    have hc1 : HasDerivAt (fun θ ↦ x a 0 * Real.cos θ + x 2 0 * Real.sin θ) (x 2 0) 0 := by
      convert ((Real.hasDerivAt_cos 0).const_mul (x a 0)).add
        ((Real.hasDerivAt_sin 0).const_mul (x 2 0)) using 1; simp
    have hc2 : HasDerivAt (fun θ ↦ -x a 0 * Real.sin θ + x 2 0 * Real.cos θ) (-x a 0) 0 := by
      convert ((Real.hasDerivAt_sin 0).const_mul (-x a 0)).add
        ((Real.hasDerivAt_cos 0).const_mul (x 2 0)) using 1; simp
    have hd := ((hc1.smul_const (toVec 3 (eCol a))).add_const
      (x b 0 • toVec 3 (eCol b))).add (hc2.smul_const (toVec 3 (eCol 2)))
    convert hd using 1
    · ext θ i; simp [γ, toVec]
    · ext i; simp [toVec, sub_eq_add_neg]
  have hloc : IsLocalMin (fun θ ↦ basinG (γ θ)) 0 := by
    have hcont : Continuous γ :=
      ((((continuous_const.mul Real.continuous_cos).add
        (continuous_const.mul Real.continuous_sin)).smul continuous_const).add
        continuous_const).add
        (((continuous_const.mul Real.continuous_sin).add
          (continuous_const.mul Real.continuous_cos)).smul continuous_const)
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [hcont.continuousAt.eventually (hγ_zero.symm ▸ hxmin)] with θ hθ
    simpa [hγ_zero] using hθ (hγ_st θ)
  have hcomp : HasDerivAt (fun θ ↦ basinG (γ θ)) (1000 * x 2 0 *
      (if a = 0 then basinFu (1000 * x 0 0) (1000 * x 1 0)
        else basinFv (1000 * x 0 0) (1000 * x 1 0))) 0 := by
    have hc := (hγ_zero ▸ hfd).comp_hasDerivAt 0 hγ_deriv
    refine hc.congr_deriv ?_
    rw [hγ_zero]
    fin_cases a
    · simp [PiLp.inner_apply, toVec, eCol]; ring
    · simp [PiLp.inner_apply, toVec, eCol]; ring
    · exact False.elim (ha2 rfl)
  exact (mul_eq_zero.mp (hloc.hasDerivAt_eq_zero hcomp)).resolve_left
    (mul_ne_zero (by norm_num) hx2)

private theorem basinG_localMinSet : IsLocalMinSetWithValue basinG basinMinSet 0 := by
  have hval : ∀ z : Matrix (Fin 3) (Fin 1) ℝ, z = xNorth ∨ z = xSouth → basinG z = 0 := by
    rintro z (rfl | rfl)
    · rw [basinG_eq_raw_of_norm_le_two
        (by rw [norm_eq_one_of_mem_stiefel_three xNorth_mem_stiefel]; norm_num)]
      simp [basinF, polyH, henonS, henonT, xNorth, eCol]
    · rw [basinG_eq_raw_of_norm_le_two
        (by rw [norm_eq_one_of_mem_stiefel_three xSouth_mem_stiefel]; norm_num)]
      simp [basinF, polyH, henonS, henonT, xSouth, eCol]
  have hloc : ∀ z : Matrix (Fin 3) (Fin 1) ℝ, z = xNorth ∨ z = xSouth →
      IsLocalMinOn basinG (Matrix.stiefelMatrixSet (Fin 3) (Fin 1)) z := fun z hz ↦ by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 200000)] with y hy hyst
    rw [hval z hz, basinG_eq_raw_of_norm_le_two
      (by rw [norm_eq_one_of_mem_stiefel_three hyst]; norm_num)]
    have hz0 : z 0 0 = 0 ∧ z 1 0 = 0 := by
      rcases hz with rfl | rfl <;> simp [xNorth, xSouth, eCol]
    have hd_lt : ‖y - z‖ < 1 / 200000 := by simpa [dist_eq_norm] using hy
    have hy0 : |y 0 0| < 1 / 200000 := by
      simpa [hz0.1] using lt_of_le_of_lt (abs_entry_le_frob_norm (y - z) 0 0) hd_lt
    have hy1 : |y 1 0| < 1 / 200000 := by
      simpa [hz0.2] using lt_of_le_of_lt (abs_entry_le_frob_norm (y - z) 1 0) hd_lt
    have hsm : (1000 * y 0 0) ^ 2 + (1000 * y 1 0) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
      nlinarith [abs_lt.mp hy0, abs_lt.mp hy1]
    exact (basinF_inner_pl hsm).1
  rw [isLocalMinSetWithValue_def]
  refine ⟨⟨xNorth, Or.inl rfl⟩, Set.Subset.antisymm ?_ ?_⟩
  · rintro x (rfl | rfl)
    · exact ⟨xNorth_mem_stiefel, hloc xNorth (Or.inl rfl), hval xNorth (Or.inl rfl)⟩
    · exact ⟨xSouth_mem_stiefel, hloc xSouth (Or.inr rfl), hval xSouth (Or.inr rfl)⟩
  · rintro x ⟨hxst, hxmin, hx0⟩
    have hx_sum : (x 0 0) ^ 2 + (x 1 0) ^ 2 + (x 2 0) ^ 2 = 1 := by
      simpa [Fin.sum_univ_three] using (mem_stiefel_col_iff x).mp hxst
    rw [basinG_eq_raw_of_norm_le_two
      (by rw [norm_eq_one_of_mem_stiefel_three hxst]; norm_num)] at hx0
    let u := 1000 * x 0 0; let v := 1000 * x 1 0
    have hH0 : 100 * (henonS u v) ^ 2 + (henonT u v) ^ 2 *
        ((henonT u v) ^ 2 - 10 * henonT u v + 17) = 0 := hx0
    have hus : u = henonS u v + (henonT u v) ^ 2 / 27 := by simp [henonS, henonT]
    have hvt : v = henonT u v - 27 * u ^ 2 := by simp [henonT]
    have hx2_ne : x 2 0 ≠ 0 := by
      intro hx2
      have huv : u ^ 2 + v ^ 2 = 1000000 := by simp only [u, v]; nlinarith
      generalize henonS u v = s at hH0 hus
      generalize henonT u v = t at hH0 hus hvt
      by_cases ht0 : t = 0
      · subst ht0; have hs0 : s = 0 := by nlinarith
        subst hs0; nlinarith
      · have hsq_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
        have hq : t ^ 2 - 10 * t + 17 ≤ 0 := by nlinarith [sq_nonneg s]
        have ht_b : 2 < t ∧ t < 8 := ⟨by nlinarith [sq_nonneg (t - 5)],
          by nlinarith [sq_nonneg (t - 5)]⟩
        have hs2 : 100 * s ^ 2 ≤ 8 * t ^ 2 := by nlinarith [sq_nonneg (t - 5)]
        have hs_b : -3 < s ∧ s < 3 := ⟨by nlinarith, by nlinarith⟩
        have hu_b : -3 < u ∧ u < 6 := ⟨by nlinarith [sq_nonneg t], by nlinarith⟩
        have hu2 : u ^ 2 < 36 := by nlinarith
        have hv_b : -970 < v ∧ v < 8 := ⟨by nlinarith, by nlinarith [sq_nonneg u]⟩
        nlinarith
    have hFu0 : basinFu u v = 0 := by
      simpa using stiefel_rot_partial_zero hxst hxmin hx2_ne 0 (by decide)
    have hFv0 : basinFv u v = 0 := by
      simpa using stiefel_rot_partial_zero hxst hxmin hx2_ne 1 (by decide)
    have hs0 : henonS u v = 0 := by
      have h := inv_jacobian_s u v; rw [hFu0, hFv0] at h; simp only [polyHs] at h; linarith
    have ht0 : henonT u v = 0 := by
      have h := inv_jacobian_t u v; rw [hFu0, hFv0] at h
      simp only [polyHt, mul_zero, add_zero] at h
      by_contra htnz
      have h1 : 2 * (henonT u v) ^ 2 - 15 * henonT u v + 17 = 0 :=
        (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero two_ne_zero htnz)
      generalize henonT u v = t at htnz h1 hH0
      have h2 : t ^ 2 - 10 * t + 17 = 0 := by rw [hs0] at hH0; nlinarith [sq_pos_of_ne_zero htnz]
      nlinarith
    have hx00 : x 0 0 = 0 := by rw [hs0, ht0] at hus; simp only [u] at hus; linarith
    have hx10 : x 1 0 = 0 := by
      rw [hs0, ht0] at hus; rw [ht0] at hvt; simp only [u, v] at hus hvt; nlinarith
    rcases sq_eq_one_iff.mp (by nlinarith : (x 2 0) ^ 2 = 1) with hp | hn
    · left; ext i j; fin_cases j; fin_cases i <;> simp [xNorth, eCol, hx00, hx10, hp]
    · right; ext i j; fin_cases j; fin_cases i <;> simp [xSouth, eCol, hx00, hx10, hn]

private theorem relGrad_basinG_stiefel_lower {x : Matrix (Fin 3) (Fin 1) ℝ}
    (hxst : x ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1)) :
    250000 * (x 2 0) ^ 2 *
        ((basinFu (1000 * x 0 0) (1000 * x 1 0)) ^ 2 +
          (basinFv (1000 * x 0 0) (1000 * x 1 0)) ^ 2) ≤
      ‖relGrad basinG x‖ ^ 2 := by
  have hx_sum : (x 0 0) ^ 2 + (x 1 0) ^ 2 + (x 2 0) ^ 2 = 1 := by
    simpa [Fin.sum_univ_three] using (mem_stiefel_col_iff x).mp hxst
  have hlt2 : ‖x‖ < 2 := by rw [norm_eq_one_of_mem_stiefel_three hxst]; norm_num
  rw [relGrad_def, gradient_basinG_of_norm_lt_two hlt2, frob_norm_sq_eq, Fin.sum_univ_three]
  set fu := basinFu (1000 * x 0 0) (1000 * x 1 0)
  set fv := basinFv (1000 * x 0 0) (1000 * x 1 0)
  simp only [Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_three, Matrix.skewPart_apply,
    Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, eCol_apply, smul_eq_mul,
    Fin.isValue, ↓reduceIte, Fin.reduceEq]
  have hid :
      ((2⁻¹ * ((1000 * fu * 1 + 1000 * fv * 0) * x 0 0 -
            (1000 * fu * 1 + 1000 * fv * 0) * x 0 0) * x 0 0 +
          2⁻¹ * ((1000 * fu * 1 + 1000 * fv * 0) * x 1 0 -
            (1000 * fu * 0 + 1000 * fv * 1) * x 0 0) * x 1 0 +
          2⁻¹ * ((1000 * fu * 1 + 1000 * fv * 0) * x 2 0 -
            (1000 * fu * 0 + 1000 * fv * 0) * x 0 0) * x 2 0) ^ 2 +
        (2⁻¹ * ((1000 * fu * 0 + 1000 * fv * 1) * x 0 0 -
            (1000 * fu * 1 + 1000 * fv * 0) * x 1 0) * x 0 0 +
          2⁻¹ * ((1000 * fu * 0 + 1000 * fv * 1) * x 1 0 -
            (1000 * fu * 0 + 1000 * fv * 1) * x 1 0) * x 1 0 +
          2⁻¹ * ((1000 * fu * 0 + 1000 * fv * 1) * x 2 0 -
            (1000 * fu * 0 + 1000 * fv * 0) * x 1 0) * x 2 0) ^ 2) +
        (2⁻¹ * ((1000 * fu * 0 + 1000 * fv * 0) * x 0 0 -
            (1000 * fu * 1 + 1000 * fv * 0) * x 2 0) * x 0 0 +
          2⁻¹ * ((1000 * fu * 0 + 1000 * fv * 0) * x 1 0 -
            (1000 * fu * 0 + 1000 * fv * 1) * x 2 0) * x 1 0 +
          2⁻¹ * ((1000 * fu * 0 + 1000 * fv * 0) * x 2 0 -
            (1000 * fu * 0 + 1000 * fv * 0) * x 2 0) * x 2 0) ^ 2 =
        250000 * ((fu ^ 2 + fv ^ 2) * ((x 0 0) ^ 2 + (x 1 0) ^ 2 + (x 2 0) ^ 2) ^ 2 -
          ((x 0 0) ^ 2 + (x 1 0) ^ 2 + (x 2 0) ^ 2) * (fu * x 0 0 + fv * x 1 0) ^ 2) := by
    ring
  rw [hid, hx_sum]
  have hlag : (fu ^ 2 + fv ^ 2) * 1 ^ 2 - 1 * (fu * x 0 0 + fv * x 1 0) ^ 2 =
      (fu ^ 2 + fv ^ 2) * (1 - (x 0 0) ^ 2 - (x 1 0) ^ 2) + (fu * x 1 0 - fv * x 0 0) ^ 2 := by
    ring
  rw [hlag, show 1 - (x 0 0) ^ 2 - (x 1 0) ^ 2 = (x 2 0) ^ 2 by linarith]
  nlinarith [sq_nonneg (fu * x 1 0 - fv * x 0 0)]

private theorem cthickening_basinMinSet_coords {r : ℝ} (hr : 0 ≤ r)
    {x : Matrix (Fin 3) (Fin 1) ℝ} (hx : x ∈ Metric.cthickening r basinMinSet) :
    (x 0 0) ^ 2 + (x 1 0) ^ 2 ≤ r ^ 2 := by
  rw [basinMinSet, Set.insert_eq xNorth {xSouth}, Metric.cthickening_union,
    Metric.cthickening_singleton xNorth hr, Metric.cthickening_singleton xSouth hr] at hx
  rcases hx with hN | hS
  · have hd := pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using hN) 2
    rw [frob_norm_sq_eq, Fin.sum_univ_three] at hd
    simp only [Fin.sum_univ_one, Matrix.sub_apply, xNorth, eCol_apply, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, sub_zero] at hd
    nlinarith [sq_nonneg (x 2 0 - 1)]
  · have hd := pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using hS) 2
    rw [frob_norm_sq_eq, Fin.sum_univ_three] at hd
    simp only [Fin.sum_univ_one, Matrix.sub_apply, Matrix.neg_apply, xSouth, eCol_apply,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, neg_zero, sub_zero] at hd
    nlinarith [sq_nonneg (x 2 0 - -1)]

private theorem basinG_exists_localPL :
    ∃ μ : ℝ, HasLocalRiemannianPL μ (3 / 8000) 0 basinMinSet basinG := by
  let δ : ℝ := 3 / 8000
  let Kcap : Set (Matrix (Fin 3) (Fin 1) ℝ) :=
    Matrix.stiefelMatrixSet (Fin 3) (Fin 1) ∩ Metric.cthickening (2 * δ) basinMinSet
  let Kann : Set (Matrix (Fin 3) (Fin 1) ℝ) :=
    Kcap ∩ {x | (1 / 100 : ℝ) ^ 2 ≤ (1000 * x 0 0) ^ 2 + (1000 * x 1 0) ^ 2}
  have hKann : IsCompact Kann := by
    have hc0 := (projE (d := 3) 0).continuous.comp (toVecCLE 3).continuous
    have hc1 := (projE (d := 3) 1).continuous.comp (toVecCLE 3).continuous
    exact ((Matrix.isCompact_stiefelMatrixSet (Fin 3) (Fin 1)).inter_right
      Metric.isClosed_cthickening).inter_right
      (isClosed_le continuous_const (((continuous_const.mul hc0).pow 2).add
        ((continuous_const.mul hc1).pow 2)))
  have hrel_ann : ∀ x ∈ Kann, 0 < ‖relGrad basinG x‖ ^ 2 := by
    rintro x ⟨⟨hxst, hxc⟩, hlo⟩
    have hx_sum : (x 0 0) ^ 2 + (x 1 0) ^ 2 + (x 2 0) ^ 2 = 1 := by
      simpa [Fin.sum_univ_three] using (mem_stiefel_col_iff x).mp hxst
    have hxy := cthickening_basinMinSet_coords (by positivity) hxc
    have hx2 : 3 / 4 ≤ (x 2 0) ^ 2 := by simp only [δ] at hxy; nlinarith
    have hhi : (1000 * x 0 0) ^ 2 + (1000 * x 1 0) ^ 2 ≤ 9 / 16 := by
      simp only [δ] at hxy; nlinarith
    have hgp := basinF_grad_pos_of_annulus hlo hhi
    nlinarith [relGrad_basinG_stiefel_lower hxst]
  have hinner : ∀ x ∈ Kcap,
      (1000 * x 0 0) ^ 2 + (1000 * x 1 0) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 →
      |basinG x - 0| ≤ ‖relGrad basinG x‖ ^ 2 := by
    intro x ⟨hxst, hxc⟩ hsm
    have hx_sum : (x 0 0) ^ 2 + (x 1 0) ^ 2 + (x 2 0) ^ 2 = 1 := by
      simpa [Fin.sum_univ_three] using (mem_stiefel_col_iff x).mp hxst
    have hxy := cthickening_basinMinSet_coords (by positivity) hxc
    have hx2 : 3 / 4 ≤ (x 2 0) ^ 2 := by simp only [δ] at hxy; nlinarith
    obtain ⟨hnn, hpl⟩ := basinF_inner_pl hsm
    rw [sub_zero, basinG_eq_raw_of_norm_le_two
      (by rw [norm_eq_one_of_mem_stiefel_three hxst]; norm_num), abs_of_nonneg hnn]
    have hlow := relGrad_basinG_stiefel_lower hxst
    nlinarith [sq_nonneg (basinFu (1000 * x 0 0) (1000 * x 1 0)),
      sq_nonneg (basinFv (1000 * x 0 0) (1000 * x 1 0))]
  rcases Kann.eq_empty_or_nonempty with hEmp | hNe
  · refine ⟨1 / 2, ?_⟩
    rw [hasLocalRiemannianPL_def]
    refine ⟨by norm_num, by positivity, basinG_localMinSet, fun x hx ↦ ?_⟩
    have hsm : (1000 * x 0 0) ^ 2 + (1000 * x 1 0) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
      by_contra hgt
      have hmem : x ∈ Kann := ⟨hx, le_of_not_ge hgt⟩
      rw [hEmp] at hmem; exact hmem
    simpa using hinner x hx hsm
  · obtain ⟨xmin, hxmin_m, hxmin⟩ := hKann.exists_isMinOn hNe
      (continuous_relGrad_basinG.pow 2).continuousOn
    obtain ⟨xmax, -, hxmax⟩ := hKann.exists_isMaxOn hNe
      (contDiff_basinVecG.continuous.comp (toVecCLE 3).continuous).abs.continuousOn
    have hm_pos : 0 < ‖relGrad basinG xmin‖ ^ 2 := hrel_ann xmin hxmin_m
    let Cpl : ℝ := max 1 ((|basinG xmax| + 1) / ‖relGrad basinG xmin‖ ^ 2)
    have hCpl : 0 < Cpl := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    refine ⟨1 / (2 * Cpl), ?_⟩
    rw [hasLocalRiemannianPL_def]
    refine ⟨by positivity, by positivity, basinG_localMinSet, fun x hx ↦ ?_⟩
    rw [show 1 / (2 * (1 / (2 * Cpl))) = Cpl by field_simp]
    by_cases huv : (1 / 100 : ℝ) ^ 2 ≤ (1000 * x 0 0) ^ 2 + (1000 * x 1 0) ^ 2
    · have hlo_x : ‖relGrad basinG xmin‖ ^ 2 ≤ ‖relGrad basinG x‖ ^ 2 := hxmin ⟨hx, huv⟩
      have hup_x : |basinG x| ≤ |basinG xmax| := hxmax ⟨hx, huv⟩
      have hstep : |basinG x| ≤
          ((|basinG xmax| + 1) / ‖relGrad basinG xmin‖ ^ 2) * ‖relGrad basinG x‖ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]; nlinarith [abs_nonneg (basinG xmax)]
      simpa [sub_zero] using hstep.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    · have h1 := hinner x hx (le_of_not_ge huv)
      have hC1 : (1 : ℝ) ≤ Cpl := le_max_left _ _
      exact h1.trans (by nlinarith [sq_nonneg ‖relGrad basinG x‖])

private def xBad : Matrix (Fin 3) (Fin 1) ℝ :=
  (1 / 3000 : ℝ) • eCol 0 + Real.sqrt (1 - 1 / 9000000) • eCol 2

private theorem xBad_mem_stiefel : xBad ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1) := by
  rw [mem_stiefel_col_iff, Fin.sum_univ_three]
  simp only [xBad, Matrix.add_apply, Matrix.smul_apply, eCol_apply, smul_eq_mul, Fin.isValue,
    ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add]
  rw [Real.sq_sqrt (by norm_num)]; norm_num

private theorem xBad_mem_cthickening : xBad ∈ Metric.cthickening (3 / 8000) basinMinSet := by
  rw [basinMinSet, Set.insert_eq xNorth {xSouth}, Metric.cthickening_union,
    Metric.cthickening_singleton xNorth (by norm_num : (0 : ℝ) ≤ 3 / 8000)]
  left; rw [Metric.mem_closedBall, dist_eq_norm]
  have hlo : (1 - 1 / 1000000 : ℝ) ≤ Real.sqrt (1 - 1 / 9000000) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 - 1 / 1000000)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hhi : Real.sqrt (1 - 1 / 9000000) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsq : ‖xBad - xNorth‖ ^ 2 ≤ (3 / 8000 : ℝ) ^ 2 := by
    rw [frob_norm_sq_eq, Fin.sum_univ_three]
    simp only [Fin.sum_univ_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      xBad, xNorth, eCol_apply, smul_eq_mul, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      mul_one, mul_zero, add_zero, zero_add, sub_zero]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

private theorem basinG_xBad : basinG xBad = -36 := by
  rw [basinG_eq_raw_of_norm_le_two
    (by rw [norm_eq_one_of_mem_stiefel_three xBad_mem_stiefel]; norm_num)]
  have hx0 : xBad 0 0 = 1 / 3000 := by simp [xBad, eCol]
  have hx1 : xBad 1 0 = 0 := by simp [xBad, eCol]
  rw [hx0, hx1]; norm_num [basinF, polyH, henonS, henonT]

private theorem landingField_xBad_pos (lam : ℝ) :
    0 < ‖landingField lam (globalObj basinObj) xBad‖ ^ 2 := by
  rw [globalObj_basinObj, landingField_on_stiefel lam basinG xBad_mem_stiefel]
  have hlow := relGrad_basinG_stiefel_lower xBad_mem_stiefel
  have hx0 : xBad 0 0 = 1 / 3000 := by simp [xBad, eCol]
  have hx1 : xBad 1 0 = 0 := by simp [xBad, eCol]
  have hx2 : (xBad 2 0) ^ 2 = 1 - 1 / 9000000 := by
    have h2 : xBad 2 0 = Real.sqrt (1 - 1 / 9000000) := by simp [xBad, eCol]
    rw [h2, Real.sq_sqrt (by norm_num)]
  rw [hx0, hx1, hx2] at hlow
  refine lt_of_lt_of_le ?_ hlow
  norm_num [basinFu, basinFv, polyHs, polyHt, henonS, henonT]

/-- Genuine-carrier counterexample to Lemma 4.8 (`lem:KL-QG`, `root.tex:616-619`), Lemma A.8
(`lem:descent_lemma`, `appendix.tex:235-239`), and Lemma 4.10 (`lem:bound_y_PL`,
`root.tex:646-662` in `arXiv:2405.11590v1`) when local basin minimality (`HasLocalBasinMinOn`) is
omitted: there exist a connected 2-agent mixing network `(G_net, W)`, smooth `C³` objectives `f`
satisfying `HasSmoothLocalObjectives L G (1 / 4) f`, a Stiefel local-minimizer set `S` with value
`0` satisfying `HasLocalRiemannianPL μ δ 0 S (globalObj f)` with `δ ≤ 1`, and a Stiefel point
`x_bad ∈ safetyRegion 3 1 (1 / 4) ∩ cthickening δ S` at which `meritFunc γ (globalObj f) x_bad =
-36 < 0`, violating `HasLocalBasinMinOn` and refuting `lem:KL-QG`, `lem:descent_lemma`, and
`lem:bound_y_PL` for all `lam > 0`, `γ ≥ gammaLowerBound ...`, and `α > 0` (including all safe
step sizes `0 < α ≤ safeStepSize ...`). -/
theorem omittedBasinMinCounterexample :
    ∃ (G_net : SimpleGraph (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ)
      (f : Fin 2 → Matrix (Fin 3) (Fin 1) ℝ → ℝ)
      (S : Set (Matrix (Fin 3) (Fin 1) ℝ)) (x_bad : Matrix (Fin 3) (Fin 1) ℝ) (L G μ δ : ℝ),
      IsConnectedMixingNetwork G_net W ∧ HasSmoothLocalObjectives L G (1 / 4) f ∧
      HasLocalRiemannianPL μ δ 0 S (globalObj f) ∧ δ ≤ 1 ∧
      ¬ HasLocalBasinMinOn δ 0 S (globalObj f) ∧
      x_bad ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1) ∧
      x_bad ∈ safetyRegion 3 1 (1 / 4) ∩ Metric.cthickening δ S ∧
      ∀ (lam γ : ℝ), 0 < lam → gammaLowerBound L lam (1 / 4) (globalObj f) ≤ γ →
        let σW := mixingSecondSingularValue W
        let Lp := combinedLip L γ lam (1 / 4) f
        let hatL := gradLipBound L (1 / 4) (globalObj f)
        let μ' := plMeritFactor μ Lp hatL lam (1 / 4)
        let ρ := meritRho γ lam (1 / 4)
        0 < Lp ∧ 0 < μ' ∧ 0 < ρ ∧ 0 < safeStepSize 2 σW G lam (1 / 4) Lp ∧
        meritFunc γ (globalObj f) x_bad - 0 = -36 ∧
        ¬ (μ' * ρ ^ 2 / 4 * Metric.infDist x_bad S ^ 2 ≤
            meritFunc γ (globalObj f) x_bad - 0) ∧
        ¬ (‖landingField lam (globalObj f) x_bad‖ ^ 2 ≤
            12 * Lp / ρ ^ 2 * (meritFunc γ (globalObj f) x_bad - 0)) ∧
        ∀ α : ℝ, 0 < α →
          let st := drfgtInit lam f x_bad
          let st' := drfgtStep W α lam f st
          netAvg st.x ∈ safetyRegion 3 1 (1 / 4) ∩ Metric.cthickening δ S ∧
          ¬ (‖stackMat st'.y - stackAvg st'.y‖ ^ 2 ≤
              ((1 + σW ^ 2) / 2 + 4 * Lp ^ 2 * α ^ 2 * mixingRatio σW) *
                ‖stackMat st.y - stackAvg st.y‖ ^ 2 +
              96 * (2 : ℝ) * α ^ 2 * Lp ^ 3 / ρ ^ 2 * mixingRatio σW *
                (meritFunc γ (globalObj f) (netAvg st.x) - 0) +
              8 * Lp ^ 2 * mixingRatio σW * (1 + α ^ 2 * Lp ^ 2) *
                ‖stackMat st.x - stackAvg st.x‖ ^ 2) := by
  obtain ⟨L, G, hsmooth⟩ := basinObj_exists_smooth
  obtain ⟨μ, hPL⟩ := basinG_exists_localPL
  have hL : 0 < L := ((hasSmoothLocalObjectives_def L G (1 / 4) basinObj).mp hsmooth).1
  have hG : 0 ≤ G := ((hasSmoothLocalObjectives_def L G (1 / 4) basinObj).mp hsmooth).2.1
  have hμ : 0 < μ := ((hasLocalRiemannianPL_def μ (3 / 8000) 0 basinMinSet basinG).mp hPL).1
  have hxbad_safe : xBad ∈ safetyRegion 3 1 (1 / 4) :=
    stiefelMatrixSet_subset_safetyRegion (by norm_num) xBad_mem_stiefel
  refine ⟨⊤, twoMix, basinObj, basinMinSet, xBad, L, G, μ, 3 / 8000,
    twoMix_connected, hsmooth, by simpa only [globalObj_basinObj] using hPL, by norm_num, ?_,
    xBad_mem_stiefel, ⟨hxbad_safe, xBad_mem_cthickening⟩, fun lam γ hlam hγ ↦ ?_⟩
  · rw [hasLocalBasinMinOn_def, globalObj_basinObj]
    intro hmin
    have h0le := hmin xBad ⟨xBad_mem_stiefel,
      Metric.cthickening_mono (by norm_num : (3 / 8000 : ℝ) ≤ 2 * (3 / 8000))
        basinMinSet xBad_mem_cthickening⟩
    rw [basinG_xBad] at h0le; norm_num at h0le
  · have hLp : 0 < combinedLip L γ lam (1 / 4) basinObj :=
      lt_of_lt_of_le hL (combinedLip_ge_L γ lam (1 / 4) basinObj)
    have hμ' : 0 < plMeritFactor μ (combinedLip L γ lam (1 / 4) basinObj)
        (gradLipBound L (1 / 4) (globalObj basinObj)) lam (1 / 4) := by
      rw [plMeritFactor_def, inv_pos]
      exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hγpos : 0 < γ :=
      lt_of_lt_of_le (gammaLowerBound_pos hL hlam (by norm_num) _) hγ
    have hρ : 0 < meritRho γ lam (1 / 4) := by
      rw [meritRho_def]; refine lt_min (by norm_num) ?_; positivity
    have hmerit : meritFunc γ (globalObj basinObj) xBad - 0 = -36 := by
      rw [sub_zero, meritFunc_eq_on_stiefel γ _ xBad_mem_stiefel, globalObj_basinObj, basinG_xBad]
    refine ⟨hLp, hμ', hρ, safeStepSize_twoMix_pos hG hlam (by norm_num) (by norm_num) hLp,
      hmerit, ?_, ?_, fun α hα ↦ ?_⟩
    · intro hle
      rw [hmerit] at hle
      have hnn : 0 ≤ plMeritFactor μ (combinedLip L γ lam (1 / 4) basinObj)
          (gradLipBound L (1 / 4) (globalObj basinObj)) lam (1 / 4) *
          meritRho γ lam (1 / 4) ^ 2 / 4 * Metric.infDist xBad basinMinSet ^ 2 := by positivity
      linarith
    · intro hle
      have hpos := landingField_xBad_pos lam
      rw [hmerit] at hle
      have : 0 < 12 * combinedLip L γ lam (1 / 4) basinObj / meritRho γ lam (1 / 4) ^ 2 := by
        positivity
      linarith
    · dsimp only
      have havg_x : netAvg (drfgtInit lam basinObj xBad).x = xBad := by ext a b; simp [netAvg_def]
      have havg_y : netAvg (drfgtInit lam basinObj xBad).y = landingField lam basinG xBad := by
        ext a b; simp [netAvg_def, basinObj]
      have hx_diff : stackMat (drfgtInit lam basinObj xBad).x -
          stackAvg (drfgtInit lam basinObj xBad).x = 0 := by
        ext ⟨i, a⟩ b; simp [stackAvg_def, havg_x]
      have hy_diff : stackMat (drfgtInit lam basinObj xBad).y -
          stackAvg (drfgtInit lam basinObj xBad).y = 0 := by
        ext ⟨i, a⟩ b; simp [stackAvg_def, havg_y, basinObj]
      refine ⟨by rw [havg_x]; exact ⟨hxbad_safe, xBad_mem_cthickening⟩, fun hle ↦ ?_⟩
      rw [hx_diff, hy_diff, norm_zero, havg_x, hmerit, twoMix_singularValue_one] at hle
      rw [show mixingRatio 0 = 1 by rw [mixingRatio_def]; norm_num] at hle
      have hpos_coef : 0 < 96 * (2 : ℝ) * α ^ 2 *
          combinedLip L γ lam (1 / 4) basinObj ^ 3 / meritRho γ lam (1 / 4) ^ 2 := by positivity
      have hlhs_nn : 0 ≤ ‖stackMat (drfgtStep twoMix α lam basinObj
            (drfgtInit lam basinObj xBad)).y -
          stackAvg (drfgtStep twoMix α lam basinObj (drfgtInit lam basinObj xBad)).y‖ ^ 2 :=
        sq_nonneg _
      linarith


end Papers.arxiv_2405_11590

end

end
