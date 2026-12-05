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

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2405_11590.MeritCalculus

/-!
# Genuine-Carrier Counterexamples for Warm-Start and Uncoupled Safety (`arXiv:2405.11590v1`)

Concrete counterexamples on `Matrix (Fin 2) (Fin 1) ℝ` satisfying all standing assumptions
(`IsConnectedMixingNetwork`, `HasSmoothLocalObjectives`, and positive safe step sizes),
motivating the initial-state and coupled-safety clarifications in
`Papers/arxiv_2405_11590/README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2405_11590.warmStartHeterogeneousCounterexample`: Algorithm 1 warm-start
  (`drfgtWarmIter`) violates `lem:bound_y` at `k = 1`, and both `drfgtWarmIter` (`K = 2`) and
  `drfgtIter` (`K = 1`) violate `cor:sum_x` and `thm:ergodic` when `‖Y₀ - Ȳ₀‖²` is omitted.
* `Papers.arxiv_2405_11590.uncoupledSingleStepSafetyCounterexample`: a single DRFGT step from
  consensus on `St(2,1)` with tracking-average conservation escapes the `ε / 10` consensus bound
  for every `0 < α ≤ α_safe` unless tracking heterogeneity `‖Y_k - Ȳ_k‖` is bounded simultaneously.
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

private theorem norm_eCol {d : ℕ} (a : Fin d) : ‖eCol a‖ = 1 := by
  have hsq : ‖eCol a‖ ^ 2 = 1 := by rw [frob_norm_sq_eq]; simp
  nlinarith [norm_nonneg (eCol a)]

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

/-! ### 2. Counterexample 1: Warm-Start and Initial Tracking Heterogeneity -/

private def warmObj : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ → ℝ
  | 0, x => Real.sin (x 1 0)
  | 1, x => -Real.sin (x 1 0)

private theorem globalObj_warmObj : globalObj warmObj = fun _ ↦ 0 := by
  ext x; simp [globalObj_def, warmObj]

private theorem hasGradientAt_warmObj (i : Fin 2) (x : Matrix (Fin 2) (Fin 1) ℝ) :
    HasGradientAt (warmObj i)
      ((if i = 0 then Real.cos (x 1 0) else -Real.cos (x 1 0)) • eCol 1) x := by
  fin_cases i
  · have hc := (Real.hasDerivAt_sin ((toVec 2 x).ofLp 1)).comp_hasFDerivAt (toVec 2 x)
      (hasFDerivAt_projE 1 (toVec 2 x))
    have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (w.ofLp 1))
        (innerSL ℝ (Real.cos (x 1 0) • toVec 2 (eCol 1))) (toVec 2 x) :=
      hc.congr_fderiv <| ContinuousLinearMap.ext fun u ↦ by simp [toVec, innerSL_apply_apply]
    have hg := hasGradientAt_comp_toVec (x := x) hd
    have hv : ofVec 2 (Real.cos (x 1 0) • toVec 2 (eCol 1)) =
        (if (0 : Fin 2) = 0 then Real.cos (x 1 0) else -Real.cos (x 1 0)) • eCol 1 := by
      ext a b; fin_cases b; fin_cases a <;> simp [ofVec, toVec]
    rwa [hv] at hg
  · have hc := ((Real.hasDerivAt_sin ((toVec 2 x).ofLp 1)).comp_hasFDerivAt (toVec 2 x)
      (hasFDerivAt_projE 1 (toVec 2 x))).neg
    have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ -Real.sin (w.ofLp 1))
        (innerSL ℝ ((-Real.cos (x 1 0)) • toVec 2 (eCol 1))) (toVec 2 x) :=
      hc.congr_fderiv <| ContinuousLinearMap.ext fun u ↦ by simp [toVec, innerSL_apply_apply]
    have hg := hasGradientAt_comp_toVec (x := x) hd
    have hv : ofVec 2 ((-Real.cos (x 1 0)) • toVec 2 (eCol 1)) =
        (if (1 : Fin 2) = 0 then Real.cos (x 1 0) else -Real.cos (x 1 0)) • eCol 1 := by
      ext a b; fin_cases b; fin_cases a <;> simp [ofVec, toVec]
    rwa [hv] at hg

private theorem gradient_warmObj (i : Fin 2) (x : Matrix (Fin 2) (Fin 1) ℝ) :
    gradient (warmObj i) x =
      (if i = 0 then Real.cos (x 1 0) else -Real.cos (x 1 0)) • eCol 1 :=
  (hasGradientAt_warmObj i x).gradient

private theorem relGrad_col_two_eCol1_norm_sq (c : ℝ) (x : Matrix (Fin 2) (Fin 1) ℝ) :
    ‖((c • eCol 1 * xᵀ).skewPart * x)‖ ^ 2 =
      (1 / 4 : ℝ) * c ^ 2 * (x 0 0) ^ 2 * ((x 0 0) ^ 2 + (x 1 0) ^ 2) := by
  rw [frob_norm_sq_eq, Fin.sum_univ_two]; simp [Matrix.mul_apply, Fin.sum_univ_two, eCol]; ring

private theorem warmObj_smooth : HasSmoothLocalObjectives 1 1 (1 / 2) warmObj := by
  rw [hasSmoothLocalObjectives_def]
  refine ⟨by norm_num, by norm_num, fun i ↦ ?_, ?_, ?_⟩
  · rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [gradient_warmObj]; exact hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_warmObj i x)
    · rw [gradient_warmObj, gradient_warmObj, ← sub_smul, norm_smul, norm_eCol, mul_one, one_mul]
      have hb := (Real.abs_cos_sub_cos_le (x 1 0) (y 1 0)).trans
        (by simpa using abs_entry_le_frob_norm (x - y) 1 0)
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · simpa [Real.norm_eq_abs] using hb
      · simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Real.norm_eq_abs]
        rwa [show -Real.cos (x 1 0) - -Real.cos (y 1 0) = -(Real.cos (x 1 0) - Real.cos (y 1 0))
          by ring, abs_neg]
  · rw [globalObj_warmObj]; exact contDiff_const
  · intro i x hx
    rw [mem_safetyRegion_iff, norm_gram_sub_one_col, Fin.sum_univ_two] at hx
    have hsum : (x 0 0) ^ 2 + (x 1 0) ^ 2 ≤ 3 / 2 := by linarith [(abs_le.mp hx).2]
    have hsq : ‖relGrad (warmObj i) x‖ ^ 2 ≤ 1 ^ 2 := by
      rw [relGrad_def, gradient_warmObj, relGrad_col_two_eCol1_norm_sq]
      have hcos : (if i = 0 then Real.cos (x 1 0) else -Real.cos (x 1 0)) ^ 2 ≤ 1 := by
        fin_cases i <;> simpa using Real.cos_sq_le_one (x 1 0)
      have hprod : (x 0 0) ^ 2 * ((x 0 0) ^ 2 + (x 1 0) ^ 2) ≤ 9 / 4 := by
        nlinarith [sq_nonneg (x 0 0), sq_nonneg (x 1 0)]
      have hp0 : 0 ≤ (x 0 0) ^ 2 * ((x 0 0) ^ 2 + (x 1 0) ^ 2) := by positivity
      nlinarith [sq_nonneg (if i = 0 then Real.cos (x 1 0) else -Real.cos (x 1 0))]
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

private theorem eCol0_mem_stiefel_two :
    (eCol 0 : Matrix (Fin 2) (Fin 1) ℝ) ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
  rw [mem_stiefel_col_iff, Fin.sum_univ_two]; simp [eCol]

private theorem landingField_warmObj_eCol0 (lam : ℝ) (i : Fin 2) :
    landingField lam (warmObj i) (eCol 0) =
      (if i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • eCol 1 := by
  rw [landingField_on_stiefel lam (warmObj i) eCol0_mem_stiefel_two, relGrad_def, gradient_warmObj]
  ext a b; fin_cases b; fin_cases i <;> fin_cases a <;> simp [Matrix.mul_apply, eCol]

/-- Genuine-carrier counterexample to the literal Algorithm 1 warm-start (`root.tex:399`) and
omitted initial tracking heterogeneity in Lemma 4.3 (`lem:bound_y`), Corollary 4.6 (`cor:sum_x`),
and Theorem 4.7 (`thm:ergodic` in `arXiv:2405.11590v1`): on a connected 2-agent mixing network with
`σ_W = 0` and smooth local objectives `f 0 x = sin (x 1 0)`, `f 1 x = -sin (x 1 0)` (`L = 1`,
`G = 1`, `ε = 1 / 2`) initialized at `x₀ ∈ St(2, 1)`, for all `lam > 0`, `γ ≥ gammaLowerBound ...`,
and `α > 0` (including all safe step sizes `0 < α ≤ safeStepSize ...`):
1. Along `drfgtWarmIter`, Lemma 4.3 fails at `k = 1` (`‖Y₁ - Ȳ₁‖² = 1 / 2 > 0`), and at `K = 2`
   `∑_{k=1}^2 ‖X_k - X̄_k‖² = α² / 2 > 0` while both RHS terms `∑ ‖Ȳ_{k-1}‖²` and
   `L(x̄₀) - L(x̄₂)` of `cor:sum_x` and `thm:ergodic` equal `0`.
2. Along `drfgtIter`, at `K = 1`, `‖X₁ - X̄₁‖² = α² / 2 > 0` while `‖Ȳ₀‖² = 0` and
   `L(x̄₀) - L(x̄₁) = 0`, showing the initial heterogeneity term `‖Y₀ - Ȳ₀‖²` is necessary. -/
theorem warmStartHeterogeneousCounterexample :
    ∃ (G_net : SimpleGraph (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ)
      (f : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ → ℝ) (x₀ : Matrix (Fin 2) (Fin 1) ℝ),
      IsConnectedMixingNetwork G_net W ∧ mixingSecondSingularValue W = 0 ∧
      HasSmoothLocalObjectives 1 1 (1 / 2) f ∧
      x₀ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
      ∀ (lam γ : ℝ), 0 < lam → gammaLowerBound 1 lam (1 / 2) (globalObj f) ≤ γ →
        let σW := mixingSecondSingularValue W
        let Lp := combinedLip 1 γ lam (1 / 2) f
        let ρ := meritRho γ lam (1 / 2)
        0 < Lp ∧ 0 < ρ ∧ 0 < safeStepSize 2 σW 1 lam (1 / 2) Lp ∧
        ∀ α : ℝ, 0 < α →
          let stW := fun k ↦ (drfgtWarmIter W α lam f x₀ k).toState
          let stI := drfgtIter W α lam f x₀
          (¬ (‖stackMat (stW 1).y - stackAvg (stW 1).y‖ ^ 2 ≤
              ((1 + σW ^ 2) / 2 + 4 * Lp ^ 2 * α ^ 2 * mixingRatio σW) *
                ‖stackMat (stW 0).y - stackAvg (stW 0).y‖ ^ 2 +
              8 * Lp ^ 2 * mixingRatio σW * ‖stackMat (stW 0).x - stackAvg (stW 0).x‖ ^ 2 +
              4 * Lp ^ 2 * α ^ 2 * mixingRatio σW * ‖stackAvg (stW 0).y‖ ^ 2)) ∧
          (∑ k ∈ Finset.Icc 1 2, ‖stackMat (stW k).x - stackAvg (stW k).x‖ ^ 2 = α ^ 2 / 2 ∧
            ∑ k ∈ Finset.Icc 1 2, ‖stackAvg (stW (k - 1)).y‖ ^ 2 = 0 ∧
            meritFunc γ (globalObj f) (netAvg (stW 0).x) -
              meritFunc γ (globalObj f) (netAvg (stW 2).x) = 0) ∧
          (‖stackMat (stI 1).x - stackAvg (stI 1).x‖ ^ 2 = α ^ 2 / 2 ∧
            ‖stackAvg (stI 0).y‖ ^ 2 = 0 ∧
            meritFunc γ (globalObj f) (netAvg (stI 0).x) -
              meritFunc γ (globalObj f) (netAvg (stI 1).x) = 0) := by
  refine ⟨⊤, twoMix, warmObj, eCol 0, twoMix_connected, twoMix_singularValue_one,
    warmObj_smooth, eCol0_mem_stiefel_two, fun lam γ hlam hγ ↦ ?_⟩
  have hLp : 0 < combinedLip 1 γ lam (1 / 2) warmObj :=
    lt_of_lt_of_le (by norm_num) (combinedLip_ge_L γ lam (1 / 2) warmObj)
  have hγpos : 0 < γ :=
    lt_of_lt_of_le (gammaLowerBound_pos (by norm_num) hlam (by norm_num) _) hγ
  have hρ : 0 < meritRho γ lam (1 / 2) := by
    rw [meritRho_def]; refine lt_min (by norm_num) ?_; positivity
  refine ⟨hLp, hρ, safeStepSize_twoMix_pos (by norm_num) hlam (by norm_num) (by norm_num) hLp,
    fun α _ ↦ ?_⟩
  dsimp only
  let s0 := drfgtWarmIter twoMix α lam warmObj (eCol 0) 0
  let s1 := drfgtWarmStep twoMix α lam warmObj s0
  let s2 := drfgtWarmStep twoMix α lam warmObj s1
  have hw1 : drfgtWarmIter twoMix α lam warmObj (eCol 0) 1 = s1 := drfgtWarmIter_succ _ _ _ _ _ 0
  have hw2 : drfgtWarmIter twoMix α lam warmObj (eCol 0) 2 = s2 := by
    rw [drfgtWarmIter_succ, hw1]
  have hs1_x : ∀ i, s1.x i = eCol 0 := fun i ↦ by ext a b; simp [s1, s0, twoMix]
  have hs1_y : ∀ i, s1.y i = (if i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • eCol 1 := fun i ↦ by
    rw [show s1.y i = _ from drfgtWarmStep_y _ _ _ _ s0 i, hs1_x]
    simp [s0, landingField_warmObj_eCol0]
  have hs2_x : ∀ i, s2.x i =
      eCol 0 - α • ((if i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • eCol 1) := fun i ↦ by
    rw [drfgtWarmStep_x, hs1_y]
    have hsum : (∑ j : Fin 2, twoMix i j • s1.x j) = eCol 0 := by ext a b; simp [hs1_x, twoMix]
    rw [hsum]
  have havg_y1 : netAvg s1.y = 0 := by ext a b; simp [netAvg_def, hs1_y, Fin.sum_univ_two]
  have havg_x0 : netAvg s0.x = eCol 0 := by ext a b; simp [s0, netAvg_def]
  have havg_x1 : netAvg s1.x = eCol 0 := by ext a b; simp [hs1_x, netAvg_def]
  have havg_x2 : netAvg s2.x = eCol 0 := by ext a b; simp [hs2_x, netAvg_def, Fin.sum_univ_two]
  have hy0 : stackMat s0.y = 0 := by ext ⟨i, a⟩ b; simp [s0]
  have hy0_avg : stackAvg s0.y = 0 := by ext ⟨i, a⟩ b; simp [s0, stackAvg_def, netAvg_def]
  have hx0_diff : stackMat s0.x - stackAvg s0.x = 0 := by
    ext ⟨i, a⟩ b; simp [s0, stackAvg_def, havg_x0]
  have hx1_diff : stackMat s1.x - stackAvg s1.x = 0 := by
    ext ⟨i, a⟩ b; simp [hs1_x, stackAvg_def, havg_x1]
  have hy1_avg : stackAvg s1.y = 0 := by ext ⟨i, a⟩ b; simp [stackAvg_def, havg_y1]
  have hy1_norm : ‖stackMat s1.y - stackAvg s1.y‖ ^ 2 = 1 / 2 := by
    rw [hy1_avg, sub_zero, frob_norm_sq_eq]
    simp [Fintype.sum_prod_type, hs1_y, eCol]; norm_num
  have hx2_norm : ‖stackMat s2.x - stackAvg s2.x‖ ^ 2 = α ^ 2 / 2 := by
    rw [frob_norm_sq_eq]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, stackAvg_def, havg_x2, hs2_x, eCol]; ring
  have hI0_y : (drfgtIter twoMix α lam warmObj (eCol 0) 0).y = s1.y := by
    ext i a b; simp [hs1_y, landingField_warmObj_eCol0]
  have hI1_x : (drfgtIter twoMix α lam warmObj (eCol 0) 1).x = s2.x := by
    ext i a b; simp [hs2_x, landingField_warmObj_eCol0, twoMix]
  have hI0_avg_x : netAvg (drfgtIter twoMix α lam warmObj (eCol 0) 0).x = eCol 0 := by
    ext a b; simp [netAvg_def]
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simp only [DRFGTWarmState.toState_y, DRFGTWarmState.toState_x, hw1]
    change ¬ (‖stackMat s1.y - stackAvg s1.y‖ ^ 2 ≤
      _ * ‖stackMat s0.y - stackAvg s0.y‖ ^ 2 + _ * ‖stackMat s0.x - stackAvg s0.x‖ ^ 2 +
        _ * ‖stackAvg s0.y‖ ^ 2)
    rw [hy1_norm, hy0, hy0_avg, hx0_diff, sub_zero, norm_zero]; norm_num
  · rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [DRFGTWarmState.toState_x, hw1, hw2, hx1_diff, norm_zero, hx2_norm]; ring
  · rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Nat.sub_self, DRFGTWarmState.toState_y, hw1]
    change ‖stackAvg s0.y‖ ^ 2 + ‖stackAvg s1.y‖ ^ 2 = 0
    rw [hy0_avg, hy1_avg, norm_zero]; norm_num
  · simp only [DRFGTWarmState.toState_x, hw2]
    change meritFunc γ (globalObj warmObj) (netAvg s0.x) -
      meritFunc γ (globalObj warmObj) (netAvg s2.x) = 0
    rw [havg_x0, havg_x2, sub_self]
  · rw [hI1_x, hx2_norm]
  · rw [hI0_y, hy1_avg, norm_zero]; norm_num
  · rw [hI0_avg_x, hI1_x, havg_x2, sub_self]

/-! ### 3. Counterexample 2: Uncoupled Single-Step Safety in `prop:safe_dist` -/

private def quadSingle (x : Matrix (Fin 2) (Fin 1) ℝ) : ℝ := (1 / 2 : ℝ) * (x 1 0) ^ 2
private def quadObj : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ → ℝ := fun _ ↦ quadSingle

private theorem globalObj_quadObj : globalObj quadObj = quadSingle := by
  ext x; simp [globalObj_def, quadObj]

private theorem hasGradientAt_quadSingle (x : Matrix (Fin 2) (Fin 1) ℝ) :
    HasGradientAt quadSingle ((x 1 0) • eCol 1) x := by
  have hsq : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) ((toVec 2 x).ofLp 1)
      ((toVec 2 x).ofLp 1) := by
    convert ((hasDerivAt_pow 2 ((toVec 2 x).ofLp 1)).const_mul (1 / 2 : ℝ)) using 1; ring
  have hc := hsq.comp_hasFDerivAt (toVec 2 x) (hasFDerivAt_projE 1 (toVec 2 x))
  have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (w.ofLp 1) ^ 2)
      (innerSL ℝ ((x 1 0) • toVec 2 (eCol 1))) (toVec 2 x) :=
    hc.congr_fderiv <| ContinuousLinearMap.ext fun u ↦ by simp [toVec, innerSL_apply_apply]
  have hg : HasGradientAt quadSingle (ofVec 2 ((x 1 0) • toVec 2 (eCol 1))) x :=
    hasGradientAt_comp_toVec hd
  have hv : ofVec 2 ((x 1 0) • toVec 2 (eCol 1)) = (x 1 0) • eCol 1 := by
    ext a b; fin_cases b; simp [ofVec, toVec]
  rwa [hv] at hg

private theorem gradient_quadSingle (x : Matrix (Fin 2) (Fin 1) ℝ) :
    gradient quadSingle x = (x 1 0) • eCol 1 := (hasGradientAt_quadSingle x).gradient

private theorem quadObj_smooth : HasSmoothLocalObjectives 1 1 (1 / 2) quadObj := by
  rw [hasSmoothLocalObjectives_def]
  refine ⟨by norm_num, by norm_num, fun _ ↦ ?_, ?_, ?_⟩
  · rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · simp only [quadObj, gradient_quadSingle]
      exact hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_quadSingle x)
    · simp only [quadObj, gradient_quadSingle, ← sub_smul, norm_smul, norm_eCol, mul_one,
        one_mul, Real.norm_eq_abs]
      simpa using abs_entry_le_frob_norm (x - y) 1 0
  · rw [globalObj_quadObj]
    exact (contDiff_const.mul ((projE (d := 2) 1).contDiff.pow 2)).comp (toVecCLE 2).contDiff
  · intro _ x hx
    rw [mem_safetyRegion_iff, norm_gram_sub_one_col, Fin.sum_univ_two] at hx
    have hsum : (x 0 0) ^ 2 + (x 1 0) ^ 2 ≤ 3 / 2 := by linarith [(abs_le.mp hx).2]
    have hsq : ‖relGrad quadSingle x‖ ^ 2 ≤ 1 ^ 2 := by
      rw [relGrad_def, gradient_quadSingle, relGrad_col_two_eCol1_norm_sq]
      have hab : (x 1 0) ^ 2 * (x 0 0) ^ 2 ≤ 9 / 16 := by
        nlinarith [sq_nonneg ((x 0 0) ^ 2 - (x 1 0) ^ 2), sq_nonneg (x 0 0), sq_nonneg (x 1 0)]
      have hab0 : 0 ≤ (x 1 0) ^ 2 * (x 0 0) ^ 2 := by positivity
      have hs0 : 0 ≤ (x 0 0) ^ 2 + (x 1 0) ^ 2 := by positivity
      nlinarith
    simpa [quadObj] using (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

/-- Genuine-carrier counterexample to the uncoupled single-step statement of Proposition 4.1
(`prop:safe_dist`, `root.tex:442-469` in `arXiv:2405.11590v1`): on a connected 2-agent network
with smooth quadratic local objectives (`L = 1`, `G = 1`, `ε = 1 / 2`, `lam = 1`), for every
`γ : ℝ` and every safe step size `0 < α ≤ safeStepSize 2 σW 1 1 (1 / 2) Lp`, there exists a
network state `st` on `St(2, 1)` with zero consensus error and exact tracking-average
conservation `netAvg st.y = netAvg (fun i ↦ landingField 1 (f i) (st.x i))` whose next iterate
`st' = drfgtStep W α 1 f st` violates `‖X_{k+1} - X̄_{k+1}‖ ≤ ε / 10` (and exits
`safetyRegion 2 1 ε` at agent `0`). -/
theorem uncoupledSingleStepSafetyCounterexample :
    ∃ (G_net : SimpleGraph (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ)
      (f : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ → ℝ),
      IsConnectedMixingNetwork G_net W ∧ HasSmoothLocalObjectives 1 1 (1 / 2) f ∧
      ∀ γ : ℝ,
        let σW := mixingSecondSingularValue W
        let Lp := combinedLip 1 γ 1 (1 / 2) f
        0 < safeStepSize 2 σW 1 1 (1 / 2) Lp ∧
        ∀ α : ℝ, 0 < α → α ≤ safeStepSize 2 σW 1 1 (1 / 2) Lp →
          ∃ st : DRFGTState 2 2 1,
            (∀ i : Fin 2, st.x i ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) ∧
            netAvg st.x ∈ safetyRegion 2 1 ((1 / 2) / 2) ∧
            ‖stackMat st.x - stackAvg st.x‖ ≤ (1 / 2) / 10 ∧
            netAvg st.y = netAvg (fun i ↦ landingField 1 (f i) (st.x i)) ∧
            let st' := drfgtStep W α 1 f st
            ‖stackMat st'.x - stackAvg st'.x‖ = Real.sqrt 2 ∧
            st'.x 0 ∉ safetyRegion 2 1 (1 / 2) ∧
            ¬ (netAvg st'.x ∈ safetyRegion 2 1 ((1 / 2) / 2) ∧
                ‖stackMat st'.x - stackAvg st'.x‖ ≤ (1 / 2) / 10) := by
  refine ⟨⊤, twoMix, quadObj, twoMix_connected, quadObj_smooth, fun γ ↦ ?_⟩
  have hLp : 0 < combinedLip 1 γ 1 (1 / 2) quadObj :=
    lt_of_lt_of_le (by norm_num) (combinedLip_ge_L γ 1 (1 / 2) quadObj)
  refine ⟨safeStepSize_twoMix_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hLp,
    fun α hα _ ↦ ?_⟩
  let st : DRFGTState 2 2 1 :=
    { x := fun _ ↦ eCol 0, y := fun i ↦ (if i = 0 then 1 / α else -(1 / α)) • eCol 1 }
  have havg_x : netAvg st.x = eCol 0 := by ext a b; simp [st, netAvg_def]
  have hland0 : ∀ i : Fin 2, landingField 1 (quadObj i) (eCol 0) = 0 := fun i ↦ by
    rw [landingField_on_stiefel 1 (quadObj i) eCol0_mem_stiefel_two, relGrad_def]
    simp [quadObj, gradient_quadSingle, eCol]
  have hst'_x : ∀ i : Fin 2, (drfgtStep twoMix α 1 quadObj st).x i =
      eCol 0 - (if i = 0 then (1 : ℝ) else -1) • eCol 1 := fun i ↦ by
    have hα0 : α ≠ 0 := hα.ne'
    ext a b; fin_cases b; fin_cases i <;> fin_cases a <;> simp [st, twoMix, eCol, hα0]
  have havg_st'_x : netAvg (drfgtStep twoMix α 1 quadObj st).x = eCol 0 := by
    ext a b; rw [netAvg_def, Fin.sum_univ_two, hst'_x 0, hst'_x 1]; simp; ring
  have hnorm_sq : ‖stackMat (drfgtStep twoMix α 1 quadObj st).x -
      stackAvg (drfgtStep twoMix α 1 quadObj st).x‖ ^ 2 = 2 := by
    rw [frob_norm_sq_eq]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.sub_apply,
      stackAvg_def, stackMat_apply, havg_st'_x, hst'_x]
    simp [eCol]; norm_num
  have hnorm_eq : ‖stackMat (drfgtStep twoMix α 1 quadObj st).x -
      stackAvg (drfgtStep twoMix α 1 quadObj st).x‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
  refine ⟨st, fun _ ↦ eCol0_mem_stiefel_two, ?_, ?_, ?_, hnorm_eq, ?_, ?_⟩
  · rw [havg_x]; exact stiefelMatrixSet_subset_safetyRegion (by norm_num) eCol0_mem_stiefel_two
  · have hdiff : stackMat st.x - stackAvg st.x = 0 := by
      ext ⟨i, a⟩ b; simp [st, stackAvg_def, havg_x]
    rw [hdiff, norm_zero]; norm_num
  · ext a b; simp [st, netAvg_def, hland0, Fin.sum_univ_two]
  · rw [mem_safetyRegion_iff, norm_gram_sub_one_col, Fin.sum_univ_two, hst'_x 0]
    simp [eCol]; norm_num
  · rintro ⟨-, hle⟩; rw [hnorm_eq] at hle
    have hsq2 := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hle 2
    rw [Real.sq_sqrt (by norm_num)] at hsq2; norm_num at hsq2


end Papers.arxiv_2405_11590

end

end
