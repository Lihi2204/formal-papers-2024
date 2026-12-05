module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Bo
   Wang, "Enhanced Barrier-Smoothing Technique for Bilevel Optimization with Nonsmooth
   Mappings", arXiv:2408.09661v1, https://arxiv.org/abs/2408.09661v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09661.SmoothingExistence
public import Papers.arxiv_2408_09661.SubproblemAndArmijo

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Joint Regularity and Non-Trivial EBSA Run Witnesses

Concrete non-degenerate inhabitation witnesses on canonical `EuclideanSpace ℝ` carriers:
1. A strongly regular, ENNAMCQ-regular bilevel program with simultaneously nonempty
   strict-complementarity active, biactive, and inactive lower-level index sets, global
   smoothness/boundedness constants, local KKT solution mapping, uniform inverse bounds, and a
   local minimizer of the single-level reformulation `(SP)`.
2. A non-trivial execution trace of the Enhanced Barrier-Smoothing Algorithm (`IsEBSARun`) taking
   a nonzero descent step (`d_0 ≠ 0`, `x_1 ≠ x_0`) and remaining in `K_1`, `inStationary`, and
   `K_2` along the tail.

## Main declarations

- `Papers.arxiv_2408_09661.exists_joint_regular_witness`: joint witness inhabiting standing
  smoothness, upper regularity, lower smoothness bounds, lower KKT, lower strong regularity,
  extended lower LICQ, ENNAMCQ, uniform inverse bounds, local `(SP)` optimality, and all three
  complementarity regimes simultaneously.
- `Papers.arxiv_2408_09661.exists_nontrivial_isEBSARun`: non-trivial EBSA run witness with a
  strictly nonzero initial upper-level step and infinite `K_1`, stationary, and `K_2` regimes.

## Source correspondence

- `arXiv:2408.09661v1`, Sections 2–4 (joint assumptions and Algorithm 4.1 execution model).
-/

public section

namespace Papers.arxiv_2408_09661

open Filter Topology BigOperators
open scoped Gradient NNReal

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private noncomputable abbrev ep {n : ℕ} (i : Fin n) : Euc n →L[ℝ] ℝ := EuclideanSpace.proj i
private noncomputable abbrev ei {n : ℕ} (i : Fin n) : Euc n := EuclideanSpace.single i 1

private lemma ep_eq_toDual {n : ℕ} (i : Fin n) :
    ep i = InnerProductSpace.toDual ℝ (Euc n) (ei i) := by
  ext v
  simp [ep, ei, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

private lemma norm_sq_eq_sum_ep {n : ℕ} (z : Euc n) :
    ‖z‖ ^ 2 = ∑ i : Fin n, (ep i z) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]; rfl

private lemma contDiff_half_norm_sq {n : ℕ} :
    ContDiff ℝ ⊤ (fun z : Euc n ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
  have heq : (fun z : Euc n ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) =
      fun z ↦ (1 / 2 : ℝ) * ∑ i : Fin n, (ep i z) ^ 2 :=
    funext fun z ↦ by rw [norm_sq_eq_sum_ep]
  rw [heq]
  exact contDiff_const.mul (ContDiff.sum fun i _ ↦ (ep i).contDiff.pow 2)

private lemma hasFDerivAt_half_norm_sq {n : ℕ} (z : Euc n) :
    HasFDerivAt (fun w : Euc n ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)
      (InnerProductSpace.toDual ℝ (Euc n) z) z := by
  have heq : (fun w : Euc n ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) =
      fun w ↦ ∑ i : Fin n, (1 / 2 : ℝ) * (ep i w) ^ 2 :=
    funext fun w ↦ by rw [norm_sq_eq_sum_ep, Finset.mul_sum]
  have hterm : ∀ i ∈ Finset.univ,
      HasFDerivAt (fun w : Euc n ↦ (1 / 2 : ℝ) * (ep i w) ^ 2) (z i • ep i) z := fun i _ ↦ by
    have h1 := ((hasDerivAt_pow 2 (z i)).const_mul (1 / 2 : ℝ)).comp_hasFDerivAt z
      (ep i).hasFDerivAt
    refine h1.congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul, ep, EuclideanSpace.coe_proj, Nat.cast_ofNat]; ring
  have hsum : HasFDerivAt (fun w : Euc n ↦ ∑ i : Fin n, (1 / 2 : ℝ) * (ep i w) ^ 2)
      (InnerProductSpace.toDual ℝ (Euc n) z) z := by
    refine (HasFDerivAt.fun_sum hterm).congr_fderiv ?_
    ext v
    simp only [sum_apply, smul_apply, ep, EuclideanSpace.coe_proj, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  exact heq ▸ hsum

private lemma abs_sub_le_of_deriv_le_one {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hbd : ∀ x, |f' x| ≤ 1) (a b : ℝ) :
    |f a - f b| ≤ |a - b| := by
  have hle : ∀ u v : ℝ, u ≤ v → |f v - f u| ≤ v - u := fun u v huv ↦ by
    have hm := norm_image_sub_le_of_norm_deriv_le_segment' (C := (1 : ℝ))
      (fun x _ ↦ (hf x).hasDerivWithinAt)
      (fun x _ ↦ by simpa only [Real.norm_eq_abs] using hbd x)
      v (Set.right_mem_Icc.mpr huv)
    simpa only [Real.norm_eq_abs, one_mul] using hm
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm (f a) (f b), abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hle a b hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hle b a hba

private lemma abs_sin_sub_sin_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| :=
  abs_sub_le_of_deriv_le_one Real.hasDerivAt_sin Real.abs_cos_le_one a b

private lemma abs_cos_sub_cos_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| :=
  abs_sub_le_of_deriv_le_one Real.hasDerivAt_cos (fun x ↦ by
    rw [abs_neg]; exact Real.abs_sin_le_one x) a b

private lemma norm_diagEuclideanCLM_apply_le {n : ℕ} {a : Fin n → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (ha : ∀ i : Fin n, |a i| ≤ K) (w : Euc n) : ‖diagEuclideanCLM a w‖ ≤ K * ‖w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, mul_pow,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    simp only [diagEuclideanCLM_apply, Real.norm_eq_abs, sq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by simpa [abs_of_nonneg hK] using ha i))
      (sq_nonneg _)

private lemma norm_smulRight_ep_le {n l : ℕ} (a : ℝ) (i : Fin n) (u : Euc l)
    (hu : ‖u‖ ≤ 1) : ‖ContinuousLinearMap.smulRight (a • ep i) u‖ ≤ |a| :=
  ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ by
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs, smul_apply,
      EuclideanSpace.coe_proj, smul_eq_mul, abs_mul]
    calc |a| * |v i| * ‖u‖ ≤ |a| * ‖v‖ * 1 := mul_le_mul
          (mul_le_mul_of_nonneg_left
            (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i) (abs_nonneg _))
          hu (norm_nonneg _) (by positivity)
      _ = |a| * ‖v‖ := mul_one _

private lemma norm_ei_le_one {n : ℕ} (i : Fin n) : ‖ei i‖ ≤ 1 := by
  rw [ei, PiLp.norm_single, norm_one]

/-! ### Part 1: Joint Regularity Witness -/

private noncomputable def witA : BilevelProblem 2 3 3 1 1 where
  upperObj x y := (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖y‖ ^ 2
  upperIneq x _ := WithLp.toLp 2 fun _ : Fin 1 ↦ x 0
  upperEq x _ := WithLp.toLp 2 fun _ : Fin 1 ↦ x 1
  lowerObj _ y := (1 / 2 : ℝ) * ‖y‖ ^ 2 - y 0
  lowerIneq x y := WithLp.toLp 2 fun i : Fin 3 ↦
    if i = 0 then Real.sin (y 0)
    else if i = 1 then Real.sin (y 1) + (1 / 2 : ℝ) * Real.sin (x 0)
    else Real.sin (y 2) - 1

private lemma witA_lowerIneq_0 (x : Euc 2) (y : Euc 3) :
    witA.lowerIneq x y 0 = Real.sin (y 0) := rfl

private lemma witA_lowerIneq_1 (x : Euc 2) (y : Euc 3) :
    witA.lowerIneq x y 1 = Real.sin (y 1) + (1 / 2 : ℝ) * Real.sin (x 0) := rfl

private lemma witA_lowerIneq_2 (x : Euc 2) (y : Euc 3) :
    witA.lowerIneq x y 2 = Real.sin (y 2) - 1 := rfl

private lemma witA_grad_lowerObj (x : Euc 2) (y : Euc 3) :
    ∇ (witA.lowerObj x) y = y - ei 0 := by
  have hf := ((hasFDerivAt_half_norm_sq y).sub (ep 0).hasFDerivAt).congr_fderiv
    (by rw [ep_eq_toDual, ← map_sub] :
      InnerProductSpace.toDual ℝ (Euc 3) y - ep 0 =
        InnerProductSpace.toDual ℝ (Euc 3) (y - ei 0))
  have hf' : HasFDerivAt (witA.lowerObj x) (InnerProductSpace.toDual ℝ (Euc 3) (y - ei 0)) y :=
    hf.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [gradient, hf'.fderiv, LinearIsometryEquiv.symm_apply_apply]

private lemma witA_hasFDerivAt_lowerIneq_coord (x : Euc 2) (y : Euc 3) (i : Fin 3) :
    HasFDerivAt (fun y' : Euc 3 ↦ witA.lowerIneq x y' i) (Real.cos (y i) • ep i) y := by
  fin_cases i
  · exact (Real.hasDerivAt_sin (y 0)).comp_hasFDerivAt y (ep 0).hasFDerivAt
  · exact ((Real.hasDerivAt_sin (y 1)).comp_hasFDerivAt y (ep 1).hasFDerivAt).add_const
      ((1 / 2 : ℝ) * Real.sin (x 0))
  · exact ((Real.hasDerivAt_sin (y 2)).comp_hasFDerivAt y (ep 2).hasFDerivAt).sub_const 1

private lemma witA_grad_lowerIneq (x : Euc 2) (y : Euc 3) (i : Fin 3) :
    ∇ (fun y' ↦ witA.lowerIneq x y' i) y = Real.cos (y i) • ei i := by
  have h1 := (witA_hasFDerivAt_lowerIneq_coord x y i).congr_fderiv
    (by rw [ep_eq_toDual, ← map_smul])
  rw [gradient]; exact (congrArg _ h1.fderiv).trans (LinearIsometryEquiv.symm_apply_apply _ _)

private lemma witA_fderiv_lowerIneq_y (x : Euc 2) (y : Euc 3) :
    fderiv ℝ (witA.lowerIneq x) y = diagEuclideanCLM (fun i : Fin 3 ↦ Real.cos (y i)) := by
  have hg' := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp y
    (hasFDerivAt_pi.mpr (witA_hasFDerivAt_lowerIneq_coord x y))).fderiv
  change fderiv ℝ (witA.lowerIneq x) y = _ at hg'
  rw [hg']; ext v j; simp [diagEuclideanCLM_apply, ep]

private lemma witA_fderiv_lowerIneq_x (x : Euc 2) (y : Euc 3) :
    fderiv ℝ (fun x' ↦ witA.lowerIneq x' y) x =
      ContinuousLinearMap.smulRight (((1 / 2 : ℝ) * Real.cos (x 0)) • ep 0) (ei 1) := by
  have hc : ∀ i : Fin 3, HasFDerivAt (fun x' : Euc 2 ↦ witA.lowerIneq x' y i)
      (if i = 1 then ((1 / 2 : ℝ) * Real.cos (x 0)) • ep 0 else 0) x := fun i ↦ by
    fin_cases i
    · exact (hasFDerivAt_const (Real.sin (y 0)) x).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    · have h1 := (((Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x
          (ep 0).hasFDerivAt).const_mul (1 / 2 : ℝ)).const_add (Real.sin (y 1))
      simpa [witA_lowerIneq_1, smul_smul] using h1
    · exact (hasFDerivAt_const (Real.sin (y 2) - 1) x).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
  have hg' := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp x
    (hasFDerivAt_pi.mpr hc)).fderiv
  change fderiv ℝ (fun x' ↦ witA.lowerIneq x' y) x = _ at hg'
  rw [hg']; ext v j; fin_cases j <;> simp [ei, ep]

private lemma witA_fderiv_grad_lowerIneq_y (x : Euc 2) (y : Euc 3) (i : Fin 3) :
    fderiv ℝ (fun y' ↦ ∇ (fun z ↦ witA.lowerIneq x z i) y') y =
      ContinuousLinearMap.smulRight ((-Real.sin (y i)) • ep i) (ei i) := by
  have hcos := ((Real.hasDerivAt_cos (y i)).comp_hasFDerivAt y (ep i).hasFDerivAt).smul_const
    (ei i)
  rw [show (fun y' ↦ ∇ (fun z ↦ witA.lowerIneq x z i) y') =
      fun y' ↦ (Real.cos ∘ ⇑(ep i)) y' • ei i from funext fun y' ↦ witA_grad_lowerIneq x y' i,
    hcos.fderiv]

private lemma witA_fderiv_grad_lowerObj_y (x : Euc 2) (y : Euc 3) :
    fderiv ℝ (fun y' ↦ ∇ (witA.lowerObj x) y') y = ContinuousLinearMap.id ℝ (Euc 3) := by
  have hfd : HasFDerivAt (fun y' : Euc 3 ↦ y' - ei 0) (ContinuousLinearMap.id ℝ (Euc 3)) y :=
    (hasFDerivAt_id y).sub_const (ei 0)
  rw [show (fun y' ↦ ∇ (witA.lowerObj x) y') = fun y' ↦ y' - ei 0 from
    funext fun y' ↦ witA_grad_lowerObj x y', hfd.fderiv]

private lemma witA_fderiv_grad_lowerObj_x (x : Euc 2) (y : Euc 3) :
    fderiv ℝ (fun x' ↦ ∇ (witA.lowerObj x') y) x = 0 := by
  rw [show (fun x' ↦ ∇ (witA.lowerObj x') y) = fun _ ↦ y - ei 0 from
    funext fun x' ↦ witA_grad_lowerObj x' y]
  simp

private lemma witA_fderiv_grad_lowerIneq_x (i : Fin 3) (x : Euc 2) (y : Euc 3) :
    fderiv ℝ (fun x' ↦ ∇ (fun z ↦ witA.lowerIneq x' z i) y) x = 0 := by
  simp [witA_grad_lowerIneq]

private lemma witA_smooth_and_upperReg :
    witA.HasStandingSmoothness ∧ witA.HasUpperRegularity := by
  let fstP := WithLp.fstL 2 ℝ (Euc 2) (Euc 3)
  let sndP := WithLp.sndL 2 ℝ (Euc 2) (Euc 3)
  have hF : ContDiff ℝ 2 (fun xy : WithLp 2 (Euc 2 × Euc 3) ↦ witA.upperObj xy.ofLp.1 xy.ofLp.2) :=
    ((contDiff_half_norm_sq.comp fstP.contDiff).add
      (contDiff_half_norm_sq.comp sndP.contDiff)).of_le le_top
  have hG : ContDiff ℝ 2
      (fun xy : WithLp 2 (Euc 2 × Euc 3) ↦ witA.upperIneq xy.ofLp.1 xy.ofLp.2) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun _ ↦ ((ep 0).comp fstP).contDiff)).of_le le_top
  have hH : ContDiff ℝ 2
      (fun xy : WithLp 2 (Euc 2 × Euc 3) ↦ witA.upperEq xy.ofLp.1 xy.ofLp.2) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun _ ↦ ((ep 1).comp fstP).contDiff)).of_le le_top
  have hf : ContDiff ℝ 2
      (fun xy : WithLp 2 (Euc 2 × Euc 3) ↦ witA.lowerObj xy.ofLp.1 xy.ofLp.2) :=
    ((contDiff_half_norm_sq.comp sndP.contDiff).sub ((ep 0).comp sndP).contDiff).of_le le_top
  have hg : ContDiff ℝ 2
      (fun xy : WithLp 2 (Euc 2 × Euc 3) ↦ witA.lowerIneq xy.ofLp.1 xy.ofLp.2) := by
    refine ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun i ↦ ?_)).of_le le_top
    fin_cases i
    · change ContDiff ℝ ⊤ fun xy : WithLp 2 (Euc 2 × Euc 3) ↦
        Real.sin (((ep 0).comp sndP) xy)
      exact Real.contDiff_sin.comp ((ep 0).comp sndP).contDiff
    · change ContDiff ℝ ⊤ fun xy : WithLp 2 (Euc 2 × Euc 3) ↦
        Real.sin (((ep 1).comp sndP) xy) + (1 / 2 : ℝ) * Real.sin (((ep 0).comp fstP) xy)
      exact (Real.contDiff_sin.comp ((ep 1).comp sndP).contDiff).add
        (contDiff_const.mul (Real.contDiff_sin.comp ((ep 0).comp fstP).contDiff))
    · change ContDiff ℝ ⊤ fun xy : WithLp 2 (Euc 2 × Euc 3) ↦
        Real.sin (((ep 2).comp sndP) xy) - 1
      exact (Real.contDiff_sin.comp ((ep 2).comp sndP).contDiff).sub contDiff_const
  refine ⟨(witA.hasStandingSmoothness_def).mpr
      ⟨hF.of_le (by norm_num), hG.of_le (by norm_num), hH.of_le (by norm_num), hf, hg⟩,
    (witA.hasUpperRegularity_def).mpr ⟨hF, hG, hH, fun c lam mu hc ↦ ?_⟩⟩
  refine ⟨-(1 / (2 * c)) * lam 0 ^ 2 - (1 / 2 : ℝ) * mu 0 ^ 2, ?_⟩
  rintro _ ⟨⟨x, y⟩, rfl⟩
  dsimp only
  rw [witA.upperAugLagrangian_def]
  simp only [Fin.sum_univ_one]
  have hx_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hG0 : witA.upperIneq x y 0 = x 0 := rfl
  have hH0 : witA.upperEq x y 0 = x 1 := rfl
  have hF0 : witA.upperObj x y = (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖y‖ ^ 2 := rfl
  rw [hF0, hG0, hH0, hx_sq]
  have hdiv : 0 ≤ 1 / (2 * c) := by positivity
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 + mu 0), sq_nonneg (x 1), sq_nonneg ‖y‖,
    sq_nonneg (max (0 : ℝ) (lam 0 + c * x 0)), mul_nonneg hdiv (sq_nonneg (max (0 : ℝ)
      (lam 0 + c * x 0)))]

private lemma witA_hasLowerSmoothnessBounds : witA.HasLowerSmoothnessBounds 10 10 := by
  have hcoord {n : ℕ} (u : Euc n) (i : Fin n) : |u i| ≤ ‖u‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
  rw [witA.hasLowerSmoothnessBounds_def]
  refine ⟨by norm_num, by norm_num, fun xy₁ xy₂ ↦ ?_, fun x y ↦ ?_⟩
  · have hx_le : ‖xy₁.ofLp.1 - xy₂.ofLp.1‖ ≤ ‖xy₁ - xy₂‖ := WithLp.norm_fst_le _ (xy₁ - xy₂)
    have hy_le : ‖xy₁.ofLp.2 - xy₂.ofLp.2‖ ≤ ‖xy₁ - xy₂‖ := WithLp.norm_snd_le _ (xy₁ - xy₂)
    have hcoord_x : |xy₁.ofLp.1 0 - xy₂.ofLp.1 0| ≤ ‖xy₁ - xy₂‖ := by
      simpa [PiLp.sub_apply] using (hcoord (xy₁.ofLp.1 - xy₂.ofLp.1) 0).trans hx_le
    have hcoord_y (i : Fin 3) : |xy₁.ofLp.2 i - xy₂.ofLp.2 i| ≤ ‖xy₁ - xy₂‖ := by
      simpa [PiLp.sub_apply] using (hcoord (xy₁.ofLp.2 - xy₂.ofLp.2) i).trans hy_le
    have hsin_x : |Real.sin (xy₁.ofLp.1 0) - Real.sin (xy₂.ofLp.1 0)| ≤ ‖xy₁ - xy₂‖ :=
      (abs_sin_sub_sin_le _ _).trans hcoord_x
    have hcos_x : |Real.cos (xy₁.ofLp.1 0) - Real.cos (xy₂.ofLp.1 0)| ≤ ‖xy₁ - xy₂‖ :=
      (abs_cos_sub_cos_le _ _).trans hcoord_x
    have hsin_y (i : Fin 3) : |Real.sin (xy₁.ofLp.2 i) - Real.sin (xy₂.ofLp.2 i)| ≤ ‖xy₁ - xy₂‖ :=
      (abs_sin_sub_sin_le _ _).trans (hcoord_y i)
    have hcos_y (i : Fin 3) : |Real.cos (xy₁.ofLp.2 i) - Real.cos (xy₂.ofLp.2 i)| ≤ ‖xy₁ - xy₂‖ :=
      (abs_cos_sub_cos_le _ _).trans (hcoord_y i)
    refine ⟨?_, by simp [witA_fderiv_grad_lowerObj_x], by simp [witA_fderiv_grad_lowerObj_y],
      ?_, ?_, ?_, fun i ↦ by simp [witA_fderiv_grad_lowerIneq_x], fun i ↦ ?_⟩
    · rw [witA_grad_lowerObj, witA_grad_lowerObj, sub_sub_sub_cancel_right]
      linarith [hy_le, norm_nonneg (xy₁ - xy₂)]
    · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_three]
      have h0 : ‖(witA.lowerIneq xy₁.ofLp.1 xy₁.ofLp.2 -
          witA.lowerIneq xy₂.ofLp.1 xy₂.ofLp.2) 0‖ ≤ ‖xy₁ - xy₂‖ := by
        simpa [PiLp.sub_apply, witA_lowerIneq_0, Real.norm_eq_abs] using hsin_y 0
      have h1 : ‖(witA.lowerIneq xy₁.ofLp.1 xy₁.ofLp.2 -
          witA.lowerIneq xy₂.ofLp.1 xy₂.ofLp.2) 1‖ ≤ 2 * ‖xy₁ - xy₂‖ := by
        rw [PiLp.sub_apply, witA_lowerIneq_1, witA_lowerIneq_1, Real.norm_eq_abs]
        calc |Real.sin (xy₁.ofLp.2 1) + (1 / 2 : ℝ) * Real.sin (xy₁.ofLp.1 0) -
              (Real.sin (xy₂.ofLp.2 1) + (1 / 2 : ℝ) * Real.sin (xy₂.ofLp.1 0))|
            = |(Real.sin (xy₁.ofLp.2 1) - Real.sin (xy₂.ofLp.2 1)) +
                (1 / 2 : ℝ) * (Real.sin (xy₁.ofLp.1 0) - Real.sin (xy₂.ofLp.1 0))| := by
              ring_nf
          _ ≤ |Real.sin (xy₁.ofLp.2 1) - Real.sin (xy₂.ofLp.2 1)| +
                |(1 / 2 : ℝ) * (Real.sin (xy₁.ofLp.1 0) - Real.sin (xy₂.ofLp.1 0))| :=
              abs_add_le _ _
          _ ≤ ‖xy₁ - xy₂‖ + (1 / 2 : ℝ) * ‖xy₁ - xy₂‖ := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              linarith [hsin_y 1, hsin_x]
          _ ≤ 2 * ‖xy₁ - xy₂‖ := by linarith [norm_nonneg (xy₁ - xy₂)]
      have h2 : ‖(witA.lowerIneq xy₁.ofLp.1 xy₁.ofLp.2 -
          witA.lowerIneq xy₂.ofLp.1 xy₂.ofLp.2) 2‖ ≤ ‖xy₁ - xy₂‖ := by
        simpa [PiLp.sub_apply, witA_lowerIneq_2, Real.norm_eq_abs] using hsin_y 2
      nlinarith [sq_le_sq₀ (norm_nonneg _) (norm_nonneg (xy₁ - xy₂)) |>.mpr h0,
        sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr h1,
        sq_le_sq₀ (norm_nonneg _) (norm_nonneg (xy₁ - xy₂)) |>.mpr h2,
        sq_nonneg ‖xy₁ - xy₂‖]
    · rw [witA_fderiv_lowerIneq_x, witA_fderiv_lowerIneq_x,
        show ContinuousLinearMap.smulRight (((1 / 2 : ℝ) * Real.cos (xy₁.ofLp.1 0)) • ep 0)
            (ei 1) -
          ContinuousLinearMap.smulRight (((1 / 2 : ℝ) * Real.cos (xy₂.ofLp.1 0)) • ep 0) (ei 1) =
          ContinuousLinearMap.smulRight
            (((1 / 2 : ℝ) * (Real.cos (xy₁.ofLp.1 0) - Real.cos (xy₂.ofLp.1 0))) • ep 0)
            (ei 1) from by
          ext v j; simp only [sub_apply, ContinuousLinearMap.smulRight_apply,
            smul_apply, ep, EuclideanSpace.coe_proj, smul_eq_mul, ei, PiLp.sub_apply,
            PiLp.smul_apply]
          by_cases hj : j = 1 <;> simp [hj]; ring]
      refine (norm_smulRight_ep_le _ 0 (ei 1) (norm_ei_le_one 1)).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [hcos_x, norm_nonneg (xy₁ - xy₂)]
    · rw [witA_fderiv_lowerIneq_y, witA_fderiv_lowerIneq_y]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      rw [show (diagEuclideanCLM (fun i : Fin 3 ↦ Real.cos (xy₁.ofLp.2 i)) -
            diagEuclideanCLM (fun i : Fin 3 ↦ Real.cos (xy₂.ofLp.2 i))) v =
          diagEuclideanCLM (fun i : Fin 3 ↦
            Real.cos (xy₁.ofLp.2 i) - Real.cos (xy₂.ofLp.2 i)) v from by
        ext i; simp [diagEuclideanCLM_apply]; ring]
      exact (norm_diagEuclideanCLM_apply_le (norm_nonneg (xy₁ - xy₂)) hcos_y v).trans
        (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (xy₁ - xy₂)]) (norm_nonneg v))
    · rw [witA_fderiv_grad_lowerIneq_y, witA_fderiv_grad_lowerIneq_y,
        show ContinuousLinearMap.smulRight ((-Real.sin (xy₁.ofLp.2 i)) • ep i) (ei i) -
          ContinuousLinearMap.smulRight ((-Real.sin (xy₂.ofLp.2 i)) • ep i) (ei i) =
          ContinuousLinearMap.smulRight
            ((-(Real.sin (xy₁.ofLp.2 i) - Real.sin (xy₂.ofLp.2 i))) • ep i) (ei i) from by
          ext v j; simp only [sub_apply, ContinuousLinearMap.smulRight_apply,
            smul_apply, ep, EuclideanSpace.coe_proj, smul_eq_mul, ei, PiLp.sub_apply,
            PiLp.smul_apply]
          by_cases hj : j = i <;> simp [hj]; ring]
      refine (norm_smulRight_ep_le _ i (ei i) (norm_ei_le_one i)).trans ?_
      rw [abs_neg]; linarith [hsin_y i, norm_nonneg (xy₁ - xy₂)]
  · refine ⟨by rw [witA_fderiv_grad_lowerObj_x, norm_zero]; norm_num, ?_, ?_, ?_,
      fun i ↦ by rw [witA_fderiv_grad_lowerIneq_x, norm_zero]; norm_num, fun i ↦ ?_⟩
    · rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have h0 : ‖witA.lowerIneq x y 0‖ ≤ 1 := by
        simpa [witA_lowerIneq_0, Real.norm_eq_abs] using Real.abs_sin_le_one (y 0)
      have h1 : ‖witA.lowerIneq x y 1‖ ≤ 2 := by
        rw [witA_lowerIneq_1, Real.norm_eq_abs]
        calc |Real.sin (y 1) + (1 / 2 : ℝ) * Real.sin (x 0)|
            ≤ |Real.sin (y 1)| + |(1 / 2 : ℝ) * Real.sin (x 0)| := abs_add_le _ _
          _ ≤ 1 + (1 / 2 : ℝ) * 1 := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              linarith [Real.abs_sin_le_one (y 1), Real.abs_sin_le_one (x 0)]
          _ ≤ 2 := by norm_num
      have h2 : ‖witA.lowerIneq x y 2‖ ≤ 2 := by
        rw [witA_lowerIneq_2, Real.norm_eq_abs]
        calc |Real.sin (y 2) - 1| ≤ |Real.sin (y 2)| + 1 := by
              simpa using abs_sub (Real.sin (y 2)) 1
          _ ≤ 2 := by linarith [Real.abs_sin_le_one (y 2)]
      nlinarith [sq_le_sq₀ (norm_nonneg _) zero_le_one |>.mpr h0,
        sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2) |>.mpr h1,
        sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2) |>.mpr h2]
    · rw [witA_fderiv_lowerIneq_x]
      refine (norm_smulRight_ep_le _ 0 (ei 1) (norm_ei_le_one 1)).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [Real.abs_cos_le_one (x 0)]
    · rw [witA_fderiv_lowerIneq_y]
      exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦
        norm_diagEuclideanCLM_apply_le (by norm_num)
          (fun i ↦ (Real.abs_cos_le_one (y i)).trans (by norm_num)) v
    · rw [witA_fderiv_grad_lowerIneq_y]
      refine (norm_smulRight_ep_le _ i (ei i) (norm_ei_le_one i)).trans ?_
      rw [abs_neg]; exact (Real.abs_sin_le_one (y i)).trans (by norm_num)

private lemma witA_lowerKKT_SR_LICQ :
    witA.IsLowerKKT 0 0 (ei 0) ∧
    witA.HasLowerStrongRegularity 0 0 (ei 0) ∧
    witA.HasExtendedLowerLICQ 0 0 := by
  have hKKT : witA.IsLowerKKT 0 0 (ei 0) := (witA.isLowerKKT_iff_gradient).mpr
    ⟨fun i ↦ by fin_cases i <;> simp [witA],
     fun i ↦ by fin_cases i <;> simp [ei],
     fun i ↦ by fin_cases i <;> simp [witA, ei],
     by simp [witA_grad_lowerObj, witA_grad_lowerIneq, ei]⟩
  have hSR : witA.HasLowerStrongRegularity 0 0 (ei 0) := by
    rw [witA.hasLowerStrongRegularity_iff, witA.lowerLevelNLP_hasLICQ_iff]
    refine ⟨fun lam _ hsum i ↦ ?_, fun dy _ hdy ↦ ?_⟩
    · have hc := congr_arg (fun z : Euc 3 ↦ z i) hsum
      simp only [Fin.sum_univ_three, witA_grad_lowerIneq, PiLp.zero_apply, Real.cos_zero,
        one_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ei, PiLp.single_apply] at hc
      fin_cases i <;> simpa using hc
    · have hH : witA.lowerLagrangianHessianYY 0 0 (ei 0) dy = dy := by
        simp [BilevelProblem.lowerLagrangianHessianYY_apply, witA_fderiv_grad_lowerObj_y,
          witA_fderiv_grad_lowerIneq_y]
      rw [hH, real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hdy)
  have hExt : witA.HasExtendedLowerLICQ 0 0 := by
    rw [witA.hasExtendedLowerLICQ_iff, Fintype.linearIndependent_iff]
    intro c hsum i
    have hc := congr_arg (fun z : Euc 3 ↦ z i.1) hsum
    simp only [witA_grad_lowerIneq, PiLp.zero_apply, Real.cos_zero, one_smul,
      WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ei,
      PiLp.single_apply] at hc
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by
        have hne : i.1 ≠ j.1 := fun h ↦ hj (Subtype.ext h.symm)
        simp [hne])
      (fun h ↦ absurd (Finset.mem_univ i) h)] at hc
    simpa using hc
  exact ⟨hKKT, hSR, hExt⟩

private lemma witA_hasENNAMCQ : witA.HasENNAMCQ 0 0 (ei 0) := by
  rw [witA.hasENNAMCQ_def]
  intro lam mu _ ⟨V, _, hstat⟩ _
  have hf_gy : fderiv ℝ (witA.upperIneq 0) 0 = 0 := by
    change fderiv ℝ (fun _ : Euc 3 ↦ (0 : Euc 1)) 0 = 0; simp
  have hf_hy : fderiv ℝ (witA.upperEq 0) 0 = 0 := by
    change fderiv ℝ (fun _ : Euc 3 ↦ (0 : Euc 1)) 0 = 0; simp
  simp only [hf_gy, hf_hy, map_zero, zero_apply, add_zero] at hstat
  have hadjG : (fderiv ℝ (fun x ↦ witA.upperIneq x 0) 0).adjoint lam = lam 0 • ei 0 := by
    let LG : Euc 2 →L[ℝ] Euc 1 :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun _ ↦ ep 0)
    have hLG : (fun x ↦ witA.upperIneq x 0) = ⇑LG := by ext x i; fin_cases i; rfl
    rw [hLG, LG.fderiv]
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, Fin.sum_univ_one,
      real_inner_smul_left, ei, EuclideanSpace.inner_single_left]
    simp only [RCLike.inner_apply, conj_trivial, one_mul]
    change v 0 * lam 0 = lam 0 * v 0; ring
  have hadjH : (fderiv ℝ (fun x ↦ witA.upperEq x 0) 0).adjoint mu = mu 0 • ei 1 := by
    let LH : Euc 2 →L[ℝ] Euc 1 :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun _ ↦ ep 1)
    have hLH : (fun x ↦ witA.upperEq x 0) = ⇑LH := by ext x i; fin_cases i; rfl
    rw [hLH, LH.fderiv]
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, Fin.sum_univ_one,
      real_inner_smul_left, ei, EuclideanSpace.inner_single_left]
    simp only [RCLike.inner_apply, conj_trivial, one_mul]
    change v 1 * mu 0 = mu 0 * v 1; ring
  rw [hadjG, hadjH] at hstat
  have h0 := congr_arg (fun z : Euc 2 ↦ z 0) hstat
  have h1 := congr_arg (fun z : Euc 2 ↦ z 1) hstat
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ei, PiLp.single_apply,
    PiLp.zero_apply] at h0 h1
  refine ⟨by ext i; fin_cases i; simpa using h0, by ext j; fin_cases j; simpa using h1⟩

/-- Joint non-degenerate witness showing that all lower-level regularity, upper-level regularity,
uniform inverse, local `(SP)` optimality, and all three complementarity regimes hold together. -/
theorem exists_joint_regular_witness :
    ∃ (P : BilevelProblem 2 3 3 1 1) (xBar : EuclideanSpace ℝ (Fin 2))
      (yBar : EuclideanSpace ℝ (Fin 3)) (uBar : EuclideanSpace ℝ (Fin 3))
      (L C ρBar δ μ : ℝ)
      (ySol : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
      (uSol : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
      0 < L ∧ 0 < C ∧ 0 < ρBar ∧ 0 < δ ∧ 0 < μ ∧
      P.HasStandingSmoothness ∧
      P.HasUpperRegularity ∧
      P.HasLowerSmoothnessBounds L C ∧
      P.IsLowerKKT xBar yBar uBar ∧
      P.HasLowerStrongRegularity xBar yBar uBar ∧
      P.HasExtendedLowerLICQ xBar yBar ∧
      P.HasENNAMCQ xBar yBar uBar ∧
      P.HasUniformInverseBound xBar ySol uSol δ ρBar μ ∧
      ySol xBar = yBar ∧ uSol xBar = uBar ∧
      P.IsLocalMinSP ySol xBar yBar ∧
      (P.activeStrictSet xBar yBar uBar).Nonempty ∧
      (P.biactiveSet xBar yBar uBar).Nonempty ∧
      (P.inactiveSet xBar yBar uBar).Nonempty := by
  obtain ⟨hsmooth, hupper⟩ := witA_smooth_and_upperReg
  obtain ⟨hkkt, hsr, hext⟩ := witA_lowerKKT_SR_LICQ
  obtain ⟨δ₀, hδ₀, _, _, _, ySol, uSol, hval, hLip, _⟩ :=
    witA.exists_local_kkt_solution_mapping hsmooth hkkt hsr
  have hcont : ContinuousAt (fun x ↦ WithLp.toLp 2 (ySol x, uSol x)) 0 :=
    hLip.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hδ₀)
  obtain ⟨δ, hδ, μ, hμ, hinv⟩ := witA.hasUniformInverseBound_of_hasLowerStrongRegularity
    hsmooth hkkt hsr one_pos hval hcont
  have hsp : witA.IsLocalMinSP ySol 0 0 := by
    rw [BilevelProblem.isLocalMinSP_iff]
    refine ⟨hval.1, (BilevelProblem.mem_spFeasibleSet_iff _ _).mpr
        ⟨fun i ↦ by fin_cases i; simp [witA], by ext j; fin_cases j; simp [witA]⟩,
      Filter.Eventually.of_forall fun x ↦ ?_⟩
    change (1 / 2 : ℝ) * ‖(0 : Euc 2)‖ ^ 2 + (1 / 2 : ℝ) * ‖ySol 0‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖ySol x‖ ^ 2
    rw [hval.1, norm_zero]
    norm_num
    positivity
  refine ⟨witA, 0, 0, ei 0, 10, 10, 1, δ, μ, ySol, uSol,
    by norm_num, by norm_num, by norm_num, hδ, hμ,
    hsmooth, hupper, witA_hasLowerSmoothnessBounds, hkkt, hsr, hext, witA_hasENNAMCQ, hinv,
    hval.1, hval.2, hsp,
    ⟨0, by simp [BilevelProblem.mem_activeStrictSet_iff, witA, ei]⟩,
    ⟨1, by simp [BilevelProblem.mem_biactiveSet_iff, witA, ei]⟩,
    ⟨2, by simp [BilevelProblem.mem_inactiveSet_iff, witA, ei]⟩⟩

/-! ### Part 2: Non-Trivial EBSA Run Witness -/

private noncomputable def witB : BilevelProblem 1 1 1 1 1 where
  upperObj x _ := (1 / 2 : ℝ) * ‖x‖ ^ 2
  upperIneq := 0
  upperEq := 0
  lowerObj _ y := (1 / 2 : ℝ) * ‖y‖ ^ 2
  lowerIneq _ _ := WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ)

private noncomputable def cfgB : EBSASettings where
  ε := 1 / 4
  β := 1 / 2
  δ₀ := 1 / 2
  δ₁ := 1 / 2
  δ₂ := 3 / 4
  ρBar := 1 / 2
  lamMax := 1
  muMin := -1
  muMax := 1

private noncomputable def rB (k : ℕ) : ℝ := (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k
private noncomputable def γB (k : ℕ) : ℝ := (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k
private noncomputable def τB (k : ℕ) : ℝ := if k = 0 then (1 / 2 : ℝ) else (1 / 2 : ℝ) ^ k
private noncomputable def εSeqB (k : ℕ) : ℝ := if k = 0 then 1 else (1 / 2 : ℝ) ^ (k - 1)
private noncomputable def xB (k : ℕ) : Euc 1 := if k = 0 then WithLp.toLp 2 fun _ ↦ (1 : ℝ) else 0

private noncomputable def sRec : ℕ → ℝ
  | 0 => 0
  | k + 1 => witB.sbalKappa (rB k) 1 (xB k) 0 (WithLp.toLp 2 fun _ ↦ sRec k) 0

private noncomputable def trB : EBSASequence 1 1 1 1 1 where
  x := xB
  y := fun _ ↦ 0
  yTilde := fun _ ↦ 0
  s := fun k ↦ WithLp.toLp 2 fun _ ↦ sRec k
  sTilde := fun k ↦ match k with
    | 0 => 0
    | k + 1 => WithLp.toLp 2 fun _ ↦ sRec (k + 1)
  r := rB
  ρ := fun _ ↦ 1
  c := fun _ ↦ 1
  γ := γB
  τ := τB
  εSeq := εSeqB
  lam := fun _ ↦ 0
  mu := fun _ ↦ 0
  Vtilde := fun _ ↦ 0
  dDir := fun k ↦ -xB k
  lStep := fun _ ↦ 0
  α := fun _ ↦ 1

private lemma rB_pos (k : ℕ) : 0 < rB k := by
  dsimp only [rB]; positivity

private lemma rB_le (k : ℕ) : rB k ≤ 1 / 8 := by
  dsimp only [rB]
  have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

private lemma sRec_step_bound {n : ℕ} (hn : sRec n ≤ 1 / 4) :
    0 ≤ sRec (n + 1) ∧ sRec (n + 1) ≤ 2 * rB n := by
  have hnn : 0 ≤ sRec (n + 1) :=
    witB.sbalKappa_nonneg (rB_pos n).le one_pos (xB n) 0 (WithLp.toLp 2 fun _ ↦ sRec n) 0
  set sVec : Euc 1 := WithLp.toLp 2 fun _ ↦ sRec n
  have hz_ge : 1 - sRec n ≤ witB.sbalZ (rB n) 1 (xB n) 0 sVec 0 := by
    rw [BilevelProblem.sbalZ_apply]
    have hg0 : witB.lowerIneq (xB n) 0 0 = -1 := rfl
    have hs0 : sVec 0 = sRec n := rfl
    rw [one_mul, hg0, hs0]
    have hsq : 1 - sRec n ≤ Real.sqrt ((sRec n + -1) ^ 2 + 4 * rB n * 1) :=
      Real.le_sqrt_of_sq_le (by nlinarith [rB_pos n])
    linarith
  have hprod : witB.sbalZ (rB n) 1 (xB n) 0 sVec 0 * sRec (n + 1) = rB n := by
    simpa [sRec, sVec] using
      witB.sbalZ_mul_sbalKappa (rB_pos n).le one_pos (xB n) 0 sVec 0
  have hz_half : (1 / 2 : ℝ) ≤ witB.sbalZ (rB n) 1 (xB n) 0 sVec 0 := by linarith
  exact ⟨hnn, by nlinarith [mul_le_mul_of_nonneg_right hz_half hnn]⟩

private lemma sRec_bounds (k : ℕ) :
    0 ≤ sRec k ∧ sRec k ≤ 1 / 4 ∧ sRec (k + 1) ≤ 2 * rB k := by
  have hind : ∀ n : ℕ, 0 ≤ sRec n ∧ sRec n ≤ 1 / 4 := fun n ↦ by
    induction n with
    | zero => simp [sRec]
    | succ n ih =>
      have hs := sRec_step_bound ih.2
      exact ⟨hs.1, hs.2.trans (by linarith [rB_le n])⟩
  exact ⟨(hind k).1, (hind k).2, (sRec_step_bound (hind k).2).2⟩

private lemma trB_inK1 (k : ℕ) : trB.inK1 witB k := by
  rw [EBSASequence.inK1_iff]
  have hpsi0 : witB.sbalPsi (trB.r k) (trB.ρ k) (trB.x k) (trB.y (k + 1)) (trB.s k) 0 =
      sRec (k + 1) - sRec k := by
    rw [BilevelProblem.sbalPsi_apply, witB.sbalZ_add_lowerIneq_eq_sub]
    change witB.sbalKappa (rB k) 1 (xB k) 0 (WithLp.toLp 2 fun _ ↦ sRec k) 0 - 1 * sRec k = _
    simp [sRec]
  have hnorm : ‖witB.sbalPsi (trB.r k) (trB.ρ k) (trB.x k) (trB.y (k + 1)) (trB.s k)‖ =
      |sRec (k + 1) - sRec k| := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    change Real.sqrt (‖witB.sbalPsi (trB.r k) (trB.ρ k) (trB.x k) (trB.y (k + 1))
        (trB.s k) 0‖ ^ 2) = _
    rw [hpsi0, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  rw [hnorm]
  change |sRec (k + 1) - sRec k| ≤ γB k
  have hγ : γB k = 4 * rB k := by dsimp [γB, rB]; ring
  rw [hγ]
  cases k with
  | zero =>
    have hb := sRec_bounds 0
    rw [show sRec 0 = 0 from rfl, sub_zero, abs_of_nonneg (sRec_bounds 1).1]
    linarith [hb.2.2, rB_pos 0]
  | succ m =>
    have hb1 := sRec_bounds (m + 1)
    have hb2 := sRec_bounds (m + 2)
    have hb0 := sRec_bounds m
    have hr_step : rB m = 2 * rB (m + 1) := by dsimp [rB]; rw [pow_succ']; ring
    rw [abs_le]
    exact ⟨by linarith [hb2.1, hb0.2.2, hr_step],
      by linarith [hb1.1, hb1.2.2, rB_pos (m + 1)]⟩

private lemma witB_smooth_and_upperReg :
    witB.HasStandingSmoothness ∧ witB.HasUpperRegularity := by
  let fstP := WithLp.fstL 2 ℝ (Euc 1) (Euc 1)
  let sndP := WithLp.sndL 2 ℝ (Euc 1) (Euc 1)
  have hF : ContDiff ℝ 2 (fun xy : WithLp 2 (Euc 1 × Euc 1) ↦ witB.upperObj xy.ofLp.1 xy.ofLp.2) :=
    (contDiff_half_norm_sq.comp fstP.contDiff).of_le le_top
  have hf : ContDiff ℝ 2 (fun xy : WithLp 2 (Euc 1 × Euc 1) ↦ witB.lowerObj xy.ofLp.1 xy.ofLp.2) :=
    (contDiff_half_norm_sq.comp sndP.contDiff).of_le le_top
  refine ⟨(witB.hasStandingSmoothness_def).mpr
      ⟨hF.of_le (by norm_num), contDiff_const, contDiff_const, hf, contDiff_const⟩,
    (witB.hasUpperRegularity_def).mpr ⟨hF, contDiff_const, contDiff_const, fun c lam mu hc ↦ ?_⟩⟩
  refine ⟨-(1 / (2 * c)) * lam 0 ^ 2, ?_⟩
  rintro _ ⟨⟨x, y⟩, rfl⟩
  dsimp only
  rw [witB.upperAugLagrangian_def]
  simp only [Fin.sum_univ_one]
  have hG0 : witB.upperIneq x y 0 = 0 := rfl
  have hH0 : witB.upperEq x y 0 = 0 := rfl
  have hF0 : witB.upperObj x y = (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl
  rw [hF0, hG0, hH0]
  have hdiv : 0 ≤ 1 / (2 * c) := by positivity
  nlinarith [sq_nonneg ‖x‖, mul_nonneg hdiv (sq_nonneg (max (0 : ℝ) (lam 0 + c * 0)))]

private lemma witB_grad_sq (z : Euc 1) :
    ∇ (fun w : Euc 1 ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) z = z := by
  rw [gradient, (hasFDerivAt_half_norm_sq z).fderiv, LinearIsometryEquiv.symm_apply_apply]

private lemma witB_isEBSARun : witB.IsEBSARun cfgB trB := by
  rw [witB.isEBSARun_def]
  have hphi (k : ℕ) : witB.sbalPhi (trB.r k) (trB.ρ k) (trB.x k) (trB.y (k + 1)) (trB.s k) = 0 := by
    rw [BilevelProblem.sbalPhi_def]
    have hgf : ∇ (witB.lowerObj (trB.x k)) (trB.y (k + 1)) = 0 := by
      change ∇ (fun w : Euc 1 ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) 0 = 0
      exact witB_grad_sq 0
    have hgg : ∀ i : Fin 1,
        ∇ (fun y' ↦ witB.lowerIneq (trB.x k) y' i) (trB.y (k + 1)) = 0 := fun i ↦ by
      fin_cases i
      change ∇ (fun _ : Euc 1 ↦ (-1 : ℝ)) 0 = 0
      simp
    simp [hgf, hgg]
  have hlamBar (k : ℕ) : trB.lamBar cfgB k = 0 := by
    ext i; fin_cases i; simp [EBSASequence.lamBar_apply, trB, cfgB]
  have hmuBar (k : ℕ) : trB.muBar cfgB k = 0 := by
    ext j; fin_cases j; simp [EBSASequence.muBar_apply, trB, cfgB]
  have hV (k : ℕ) : trB.V k = 0 := by
    ext dx; simp [EBSASequence.V_apply, trB]
  have hres (k : ℕ) : witB.upperResidual (trB.lam (k + 1)) (trB.x k) (trB.y (k + 1)) = 0 := by
    simp [BilevelProblem.upperResidual_def, trB, witB]
  have hgradU (k : ℕ) :
      ∇ (fun x' ↦ witB.upperAugLagrangian (trB.c k) (trB.lamBar cfgB k) (trB.muBar cfgB k)
        x' (trB.y (k + 1))) (trB.x k) = xB k := by
    have heq : (fun x' : Euc 1 ↦ witB.upperAugLagrangian (trB.c k) (trB.lamBar cfgB k)
        (trB.muBar cfgB k) x' (trB.y (k + 1))) = fun x' ↦ (1 / 2 : ℝ) * ‖x'‖ ^ 2 := by
      ext x'
      rw [witB.upperAugLagrangian_def, hlamBar, hmuBar]
      simp [witB]
    rw [heq]; exact witB_grad_sq (xB k)
  refine ⟨by norm_num [trB, cfgB, rB, γB, τB, εSeqB],
    fun k ↦ by rw [hphi k, norm_zero]; dsimp [trB, γB]; positivity,
    fun k i ↦ by fin_cases i; simp [trB, sRec],
    fun k hnot ↦ absurd (trB_inK1 k) hnot,
    fun k _ ↦ ?_⟩
  refine ⟨by dsimp [trB, cfgB, γB]; rw [pow_succ'],
    by dsimp [trB, cfgB, rB]; rw [pow_succ']; ring, rfl, rfl, ?_, ?_,
    by norm_num [trB, cfgB], ?_, ?_, ?_, fun l hl ↦ absurd hl (Nat.not_lt_zero l), ?_, ?_⟩
  · have hrhs : witB.sbalOperatorRhs (trB.r k) (trB.ρ k) (trB.x k) (trB.y (k + 1))
        (trB.s (k + 1)) = 0 := by
      ext dx
      have hgf : ∀ y' : Euc 1, (fun x' : Euc 1 ↦ ∇ (witB.lowerObj x') y') = fun _ ↦ y' :=
        fun y' ↦ funext fun _ ↦ witB_grad_sq y'
      have hgg : ∀ (i : Fin 1) (y' : Euc 1),
          (fun x' : Euc 1 ↦ ∇ (fun z ↦ witB.lowerIneq x' z i) y') = 0 := fun i y' ↦ by
        ext x' j; fin_cases i; change (∇ (fun _ : Euc 1 ↦ (-1 : ℝ)) y') j = 0; simp
      have hfxy (u : Euc 1) :
          witB.lowerLagrangianHessianXY (trB.x k) (trB.y (k + 1)) u = 0 := by
        ext v; simp [BilevelProblem.lowerLagrangianHessianXY_apply, hgf, hgg]
      have hgx : fderiv ℝ (fun x' ↦ witB.lowerIneq x' (trB.y (k + 1))) (trB.x k) = 0 := by
        change fderiv ℝ (fun _ : Euc 1 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ)) _ = 0
        simp
      rw [BilevelProblem.sbalOperatorRhs_apply, hfxy, hgx, zero_apply, map_zero, zero_apply]
      rfl
    have hVt : trB.Vtilde k = 0 := rfl
    rw [hrhs, hVt, ContinuousLinearMap.comp_zero, add_zero]
  · rw [hV k, map_zero, zero_apply, add_zero, hgradU k]
    rfl
  · simp only [trB, one_smul, add_neg_cancel]
    cases k <;> rfl
  · rw [hV k, zero_apply, smul_zero, add_zero]
    rfl
  · have haug (x' y' : Euc 1) : witB.upperAugLagrangian 1 0 0 x' y' = (1 / 2 : ℝ) * ‖x'‖ ^ 2 := by
      rw [witB.upperAugLagrangian_def]
      simp [witB]
    rw [show trB.c k = 1 from rfl, hlamBar k, hmuBar k, haug, haug]
    have hx_next : trB.x (k + 1) = 0 := rfl
    rw [hx_next, norm_zero]
    have hnorm : ‖trB.dDir k‖ = ‖xB k‖ := by change ‖-xB k‖ = ‖xB k‖; exact norm_neg _
    have hα : trB.α k = 1 := rfl
    have hδ₀ : cfgB.δ₀ = 1 / 2 := rfl
    rw [hnorm, hα, hδ₀]
    change (1 / 2 : ℝ) * 0 ^ 2 - (1 / 2 : ℝ) * ‖xB k‖ ^ 2 ≤ -1 * (1 / 2 : ℝ) * ‖xB k‖ ^ 2
    linarith
  · intro hd
    cases k with
    | zero =>
      have hn : ‖trB.dDir 0‖ = 1 := by
        rw [show trB.dDir 0 = -WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ) from rfl, norm_neg,
          ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp
      have hτ0 : trB.τ 0 = 1 / 2 := rfl
      linarith
    | succ m =>
      refine ⟨fun i ↦ by rw [hlamBar (m + 1)]; fin_cases i; simp [trB, witB],
        fun j ↦ by rw [hmuBar (m + 1)]; fin_cases j; simp [trB, witB],
        by change (1 / 2 : ℝ) ^ (m + 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 1); rw [pow_succ'],
        fun _ ↦ ⟨by change (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m; rw [pow_succ'],
          rfl⟩,
        fun hnot ↦ absurd (by rw [hres (m + 1)]; change (0 : ℝ) < (1 / 2 : ℝ) ^ m; positivity)
          hnot⟩
  · intro hnot
    cases k with
    | zero => exact ⟨rfl, rfl, by simp [trB, τB], by simp [trB, εSeqB], rfl⟩
    | succ m =>
      have hd0 : ‖trB.dDir (m + 1)‖ = 0 := by change ‖-(0 : Euc 1)‖ = 0; simp
      have hτ_pos : 0 < trB.τ (m + 1) := by change (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1); positivity
      exact absurd (hd0 ▸ hτ_pos) hnot

/-- Concrete non-trivial execution trace of EBSA on a smooth regular bilevel problem exhibiting a
strictly nonzero initial search direction (`d_0 ≠ 0`, `x_1 ≠ x_0`) while satisfying `inK1` at
every step and `inStationary ∧ inK2` from step `1` onward. -/
theorem exists_nontrivial_isEBSARun :
    ∃ (P : BilevelProblem 1 1 1 1 1) (cfg : EBSASettings) (tr : EBSASequence 1 1 1 1 1),
      P.HasStandingSmoothness ∧ P.HasUpperRegularity ∧ cfg.WellFormed ∧ P.IsEBSARun cfg tr ∧
      tr.dDir 0 ≠ 0 ∧ tr.x 1 ≠ tr.x 0 ∧
      (∀ k : ℕ, tr.inK1 P k) ∧ (∀ k : ℕ, 1 ≤ k → tr.inStationary P k ∧ tr.inK2 P k) := by
  obtain ⟨hsmooth, hupper⟩ := witB_smooth_and_upperReg
  have hcfg : cfgB.WellFormed := by rw [EBSASettings.wellFormed_def]; norm_num [cfgB]
  have hd0 : trB.dDir 0 ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun z : Euc 1 ↦ z 0) h; change -(1 : ℝ) = 0 at h0; norm_num at h0
  have hx10 : trB.x 1 ≠ trB.x 0 := fun h ↦ by
    have h0 := congr_arg (fun z : Euc 1 ↦ z 0) h; change (0 : ℝ) = 1 at h0; norm_num at h0
  refine ⟨witB, cfgB, trB, hsmooth, hupper, hcfg, witB_isEBSARun, hd0, hx10, trB_inK1, ?_⟩
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have hd0' : ‖trB.dDir (m + 1)‖ = 0 := by simp [trB, xB]
  have hτ_pos : 0 < trB.τ (m + 1) := by dsimp [trB, τB]; positivity
  have hStat : trB.inStationary witB (m + 1) :=
    (EBSASequence.inStationary_iff).mpr ⟨trB_inK1 (m + 1), hd0' ▸ hτ_pos⟩
  have hres0 : witB.upperResidual (trB.lam (m + 2)) (trB.x (m + 1)) (trB.y (m + 2)) = 0 := by
    simp [BilevelProblem.upperResidual_def, trB, witB]
  have hε_pos : 0 < trB.εSeq (m + 1) := by dsimp [trB, εSeqB]; positivity
  exact ⟨hStat, (EBSASequence.inK2_iff).mpr ⟨hStat, hres0 ▸ hε_pos⟩⟩

end Papers.arxiv_2408_09661
