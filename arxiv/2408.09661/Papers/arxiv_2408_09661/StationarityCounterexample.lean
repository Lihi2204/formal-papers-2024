module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Bo
   Wang, "Enhanced Barrier-Smoothing Technique for Bilevel Optimization with Nonsmooth
   Mappings", arXiv:2408.09661v2, https://arxiv.org/abs/2408.09661v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09661.StationarityConvergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexample to Full-Sequence Accumulation Claim in Theorem 4.5

An explicit 4-periodic smooth, strongly regular, ENNAMCQ-regular EBSA run with bounded iterates,
bounded multipliers, and infinite $K_2$ whose non-$K_2$ accumulation point `(e_0, -e_0)` fails
upper-level feasibility and therefore is not C-stationary.

## Main declarations

- `Papers.arxiv_2408_09661.exists_counterexample_thm_4_5_non_k2_accum`: 4-periodic smooth
  counterexample showing Theorem 4.5 holds along $K_2$-subsequences rather than
  arbitrary accumulation points of $\{(x_k, y_{k+1})\}$.

## Source correspondence

- `arXiv:2408.09661v2`, Section 4.1 (`Theorem \ref{alsta}`, lines 2880-2943).

## Formalization Notes

- In `arXiv:2408.09661v2`, Theorem 4.5 (`\label{alsta}`, lines 2880-2943) asserts C- and
  B-stationarity for *any* accumulation point of $\{(x_k, y_{k+1})\}$, whereas its proof applies
  only to $K_2$-accumulation points; `exists_counterexample_thm_4_5_non_k2_accum` exhibits a
  smooth run satisfying all regularity and boundedness assumptions whose non-$K_2$ accumulation
  point is infeasible.
-/

public section

namespace Papers.arxiv_2408_09661

open Filter Topology BigOperators
open scoped Gradient

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private noncomputable abbrev ep {n : ℕ} (i : Fin n) : Euc n →L[ℝ] ℝ := EuclideanSpace.proj i

private lemma abs_sub_mvt1 {g g' : ℝ → ℝ} (M : ℝ)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hbd : ∀ t, |g' t| ≤ M) (a b : ℝ) :
    |g a - g b| ≤ M * |a - b| := by
  have hle : ∀ u v : ℝ, u ≤ v → |g v - g u| ≤ M * (v - u) := fun u v huv ↦ by
    simpa [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment' (C := M)
      (fun t _ ↦ (hg t).hasDerivWithinAt)
      (fun t _ ↦ by simpa [Real.norm_eq_abs] using hbd t) v (Set.right_mem_Icc.mpr huv)
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm (g a), abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hle a b hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hle b a hba

private noncomputable def ce4E0 : Euc 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)

private lemma ce4E0_norm : ‖ce4E0‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp [ce4E0]

private noncomputable def ce4Problem : BilevelProblem 1 1 1 1 0 where
  upperObj := fun x y ↦ (1 / 2 : ℝ) * (x 0 - y 0) ^ 2
  upperIneq := fun x y ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 2 : ℝ) * ((x 0 - y 0) ^ 2 - 1)
  upperEq := 0
  lowerObj := fun _ y ↦ Real.cos (Real.pi * y 0)
  lowerIneq := fun _ _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ)

private noncomputable def ce4Cfg : EBSASettings where
  ε := 1
  β := 2 / 5
  δ₀ := 1 / 10
  δ₁ := 1 / 2
  δ₂ := 3 / 4
  ρBar := 1 / 2
  lamMax := 1
  muMin := -1
  muMax := 1

private noncomputable def ce4X (k : ℕ) : Euc 1 :=
  if k % 4 = 0 ∨ k % 4 = 1 then ce4E0 else -ce4E0

private noncomputable def ce4YNext (k : ℕ) : Euc 1 :=
  if k % 4 = 0 ∨ k % 4 = 3 then ce4E0 else -ce4E0

private noncomputable def ce4D (k : ℕ) : Euc 1 :=
  if k % 4 = 1 then (-5 : ℝ) • ce4E0 else if k % 4 = 3 then (5 : ℝ) • ce4E0 else 0

private def ce4L (k : ℕ) : ℕ := if Even k then 0 else 1

private noncomputable def ce4Alpha (k : ℕ) : ℝ := if Even k then 1 else (2 / 5 : ℝ)

private noncomputable def ce4R (k : ℕ) : ℝ := (1 / 16 : ℝ) * (1 / 2) ^ k

private noncomputable def ce4Gamma (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

private noncomputable def ce4Tau : ℕ → ℝ
  | 0 => 1 / 2
  | k + 1 => if Even k then (1 / 2 : ℝ) * ce4Tau k else ce4Tau k

private noncomputable def ce4Eps : ℕ → ℝ
  | 0 => 1
  | k + 1 => if Even k then (1 / 2 : ℝ) * ce4Eps k else ce4Eps k

private noncomputable def ce4SRec : ℕ → ℝ
  | 0 => 0
  | k + 1 => ce4Problem.sbalKappa (ce4R k) 1 (ce4X k) (ce4YNext k)
      (WithLp.toLp 2 fun _ ↦ ce4SRec k) 0

private noncomputable def ce4Trace : EBSASequence 1 1 1 1 0 where
  x := ce4X
  y := fun t ↦ match t with | 0 => 0 | k + 1 => ce4YNext k
  yTilde := fun t ↦ match t with | 0 => 0 | k + 1 => ce4YNext k
  s := fun k ↦ WithLp.toLp 2 fun _ ↦ ce4SRec k
  sTilde := fun k ↦ match k with | 0 => 0 | k + 1 => WithLp.toLp 2 fun _ ↦ ce4SRec (k + 1)
  r := ce4R
  ρ := fun _ ↦ 1
  c := fun _ ↦ 1
  γ := ce4Gamma
  τ := ce4Tau
  εSeq := ce4Eps
  lam := fun _ ↦ 0
  mu := fun _ ↦ 0
  Vtilde := fun _ ↦ 0
  dDir := ce4D
  lStep := ce4L
  α := ce4Alpha

private lemma ce4_tau_bd (k : ℕ) : 0 < ce4Tau k ∧ ce4Tau k ≤ 1 / 2 := by
  induction k with
  | zero => simp [ce4Tau]
  | succ k ih => simp only [ce4Tau]; split_ifs <;> constructor <;> linarith

private lemma ce4_eps_pos (k : ℕ) : 0 < ce4Eps k := by
  induction k with
  | zero => simp [ce4Eps]
  | succ k ih => simp only [ce4Eps]; split_ifs <;> linarith

private lemma ce4_grad_f (x y : Euc 1) :
    ∇ (ce4Problem.lowerObj x) y = (-Real.pi * Real.sin (Real.pi * y 0)) • ce4E0 := by
  have h1 : HasFDerivAt (ce4Problem.lowerObj x)
      ((-Real.pi * Real.sin (Real.pi * y 0)) • ep 0) y := by
    have hc := (Real.hasDerivAt_cos (Real.pi * y 0)).comp_hasFDerivAt y
      ((ep 0).hasFDerivAt.const_mul Real.pi)
    refine hc.congr_fderiv ?_
    ext dy; simp only [smul_apply, ep, EuclideanSpace.coe_proj, smul_eq_mul]; ring
  have h2 : (-Real.pi * Real.sin (Real.pi * y 0)) • ep 0 =
      InnerProductSpace.toDual ℝ (Euc 1) ((-Real.pi * Real.sin (Real.pi * y 0)) • ce4E0) := by
    ext dy; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, ce4E0, ep]
  rw [h2] at h1
  exact (hasGradientAt_iff_hasFDerivAt.mpr h1).gradient

private lemma ce4_fd_f_x (x y : Euc 1) :
    fderiv ℝ (fun x' ↦ ∇ (ce4Problem.lowerObj x') y) x = 0 := by
  change fderiv ℝ (fun _ : Euc 1 ↦ ∇ (ce4Problem.lowerObj 0) y) x = 0; simp

private lemma ce4_fd_f_y (x y : Euc 1) :
    fderiv ℝ (fun y' ↦ ∇ (ce4Problem.lowerObj x) y') y =
      (-Real.pi ^ 2 * Real.cos (Real.pi * y 0)) • (ContinuousLinearMap.id ℝ (Euc 1)) := by
  have heq : (fun y' : Euc 1 ↦ ∇ (ce4Problem.lowerObj x) y') =
      fun y' ↦ (-Real.pi * Real.sin (Real.pi * y' 0)) • ce4E0 :=
    funext fun y' ↦ ce4_grad_f x y'
  rw [heq]
  have hs : HasFDerivAt (fun y' : Euc 1 ↦ -Real.pi * Real.sin (Real.pi * y' 0))
      ((-Real.pi ^ 2 * Real.cos (Real.pi * y 0)) • ep 0) y := by
    have h1 := ((Real.hasDerivAt_sin (Real.pi * y 0)).comp_hasFDerivAt y
      ((ep 0).hasFDerivAt.const_mul Real.pi)).const_mul (-Real.pi)
    refine h1.congr_fderiv ?_
    ext dy; simp only [smul_apply, ep, EuclideanSpace.coe_proj, smul_eq_mul]; ring
  refine (hs.smul_const ce4E0).congr_fderiv ?_ |>.fderiv
  ext dy i; fin_cases i; simp [ce4E0, ep]

private lemma ce4_grad_g (x y : Euc 1) (i : Fin 1) :
    ∇ (fun y' ↦ ce4Problem.lowerIneq x y' i) y = 0 := by
  change ∇ (fun _ : Euc 1 ↦ (-1 : ℝ)) y = 0; simp

private lemma ce4_fg_y (x y : Euc 1) : fderiv ℝ (ce4Problem.lowerIneq x) y = 0 := by
  change fderiv ℝ (fun _ : Euc 1 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ)) y = 0; simp

private lemma ce4_fg_x (x y : Euc 1) : fderiv ℝ (fun x' ↦ ce4Problem.lowerIneq x' y) x = 0 := by
  change fderiv ℝ (fun _ : Euc 1 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ)) x = 0; simp

private lemma ce4_smooth : ce4Problem.HasStandingSmoothness := by
  let fstP := WithLp.fstL 2 ℝ (Euc 1) (Euc 1)
  let sndP := WithLp.sndL 2 ℝ (Euc 1) (Euc 1)
  let diff : WithLp 2 (Euc 1 × Euc 1) → ℝ := fun z ↦ ((ep 0).comp fstP) z - ((ep 0).comp sndP) z
  have hdiff : ContDiff ℝ 2 diff :=
    ((ep 0).comp fstP).contDiff.sub ((ep 0).comp sndP).contDiff
  have hF : ContDiff ℝ 2
      (fun xy : WithLp 2 (Euc 1 × Euc 1) ↦ ce4Problem.upperObj xy.ofLp.1 xy.ofLp.2) :=
    contDiff_const.mul (hdiff.pow 2)
  have hG : ContDiff ℝ 1
      (fun xy : WithLp 2 (Euc 1 × Euc 1) ↦ ce4Problem.upperIneq xy.ofLp.1 xy.ofLp.2) := by
    have hcoord : ContDiff ℝ 1 fun xy : WithLp 2 (Euc 1 × Euc 1) ↦
        (1 / 2 : ℝ) * (diff xy ^ 2 - 1) :=
      (contDiff_const.mul ((hdiff.pow 2).sub contDiff_const)).of_le (by norm_num)
    change ContDiff ℝ 1 ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm ∘
        fun xy _ ↦ (1 / 2 : ℝ) * (diff xy ^ 2 - 1))
    exact ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.contDiff).comp
      (contDiff_pi.mpr fun _ ↦ hcoord)
  have hf : ContDiff ℝ 2
      (fun xy : WithLp 2 (Euc 1 × Euc 1) ↦ ce4Problem.lowerObj xy.ofLp.1 xy.ofLp.2) :=
    (Real.contDiff_cos.comp (contDiff_const.mul ((ep 0).comp sndP).contDiff)).of_le le_top
  exact (ce4Problem.hasStandingSmoothness_def).mpr
    ⟨hF.of_le (by norm_num), hG, contDiff_const, hf, contDiff_const⟩

private lemma ce4_upper : ce4Problem.HasUpperRegularity := by
  let fstP := WithLp.fstL 2 ℝ (Euc 1) (Euc 1)
  let sndP := WithLp.sndL 2 ℝ (Euc 1) (Euc 1)
  let diff : WithLp 2 (Euc 1 × Euc 1) → ℝ := fun z ↦ ((ep 0).comp fstP) z - ((ep 0).comp sndP) z
  have hdiff : ContDiff ℝ 2 diff :=
    ((ep 0).comp fstP).contDiff.sub ((ep 0).comp sndP).contDiff
  have hF : ContDiff ℝ 2
      (fun xy : WithLp 2 (Euc 1 × Euc 1) ↦ ce4Problem.upperObj xy.ofLp.1 xy.ofLp.2) :=
    contDiff_const.mul (hdiff.pow 2)
  have hG : ContDiff ℝ 2
      (fun xy : WithLp 2 (Euc 1 × Euc 1) ↦ ce4Problem.upperIneq xy.ofLp.1 xy.ofLp.2) := by
    have hcoord : ContDiff ℝ 2 fun xy : WithLp 2 (Euc 1 × Euc 1) ↦
        (1 / 2 : ℝ) * (diff xy ^ 2 - 1) :=
      contDiff_const.mul ((hdiff.pow 2).sub contDiff_const)
    change ContDiff ℝ 2 ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm ∘
        fun xy _ ↦ (1 / 2 : ℝ) * (diff xy ^ 2 - 1))
    exact ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.contDiff).comp
      (contDiff_pi.mpr fun _ ↦ hcoord)
  refine (ce4Problem.hasUpperRegularity_def).mpr ⟨hF, hG, contDiff_const, fun c lam _ hc ↦ ?_⟩
  refine ⟨-(1 / (2 * c)) * lam 0 ^ 2, ?_⟩
  rintro _ ⟨⟨x, y⟩, rfl⟩
  dsimp only; rw [ce4Problem.upperAugLagrangian_def]
  simp only [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  have hF0 : ce4Problem.upperObj x y = (1 / 2 : ℝ) * (x 0 - y 0) ^ 2 := rfl
  rw [hF0]
  have hdiv : 0 ≤ 1 / (2 * c) := by positivity
  nlinarith [sq_nonneg (x 0 - y 0),
    mul_nonneg hdiv (sq_nonneg (max (0 : ℝ) (lam 0 + c * ce4Problem.upperIneq x y 0)))]

private lemma ce4_lowerBounds : ce4Problem.HasLowerSmoothnessBounds 64 16 := by
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  have hpi2_le : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos]
  have hpi3_le : Real.pi ^ 3 ≤ 64 := by nlinarith [Real.pi_pos]
  rw [ce4Problem.hasLowerSmoothnessBounds_def]
  refine ⟨by norm_num, by norm_num, fun xy₁ xy₂ ↦ ?_, fun x y ↦ ?_⟩
  · have hy_le : |xy₁.ofLp.2 0 - xy₂.ofLp.2 0| ≤ ‖xy₁ - xy₂‖ := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using
        (PiLp.norm_apply_le (xy₁.ofLp.2 - xy₂.ofLp.2) 0).trans (WithLp.norm_snd_le _ (xy₁ - xy₂))
    have hsin_lip : |Real.sin (Real.pi * xy₁.ofLp.2 0) -
        Real.sin (Real.pi * xy₂.ofLp.2 0)| ≤ Real.pi * |xy₁.ofLp.2 0 - xy₂.ofLp.2 0| :=
      abs_sub_mvt1 Real.pi (g := fun t ↦ Real.sin (Real.pi * t))
        (g' := fun t ↦ Real.pi * Real.cos (Real.pi * t)) (fun t ↦ by
          have h := (Real.hasDerivAt_sin (Real.pi * t)).comp t
            ((hasDerivAt_id t).const_mul Real.pi)
          refine h.congr_deriv ?_; simp; ring)
        (fun t ↦ by
          rw [abs_mul, abs_of_pos Real.pi_pos]
          exact mul_le_of_le_one_right Real.pi_pos.le (Real.abs_cos_le_one _))
        (xy₁.ofLp.2 0) (xy₂.ofLp.2 0)
    have hcos_lip : |Real.cos (Real.pi * xy₁.ofLp.2 0) -
        Real.cos (Real.pi * xy₂.ofLp.2 0)| ≤ Real.pi * |xy₁.ofLp.2 0 - xy₂.ofLp.2 0| :=
      abs_sub_mvt1 Real.pi (g := fun t ↦ Real.cos (Real.pi * t))
        (g' := fun t ↦ -Real.pi * Real.sin (Real.pi * t)) (fun t ↦ by
          have h := (Real.hasDerivAt_cos (Real.pi * t)).comp t
            ((hasDerivAt_id t).const_mul Real.pi)
          refine h.congr_deriv ?_; simp; ring)
        (fun t ↦ by
          rw [abs_mul, abs_neg, abs_of_pos Real.pi_pos]
          exact mul_le_of_le_one_right Real.pi_pos.le (Real.abs_sin_le_one _))
        (xy₁.ofLp.2 0) (xy₂.ofLp.2 0)
    refine ⟨?_, by rw [ce4_fd_f_x, ce4_fd_f_x, sub_self, norm_zero]; positivity, ?_,
      by simp [ce4Problem], by rw [ce4_fg_x, ce4_fg_x, sub_self, norm_zero]; positivity,
      by rw [ce4_fg_y, ce4_fg_y, sub_self, norm_zero]; positivity,
      fun i ↦ by simp [ce4_grad_g], fun i ↦ by simp [ce4_grad_g]⟩
    · rw [ce4_grad_f, ce4_grad_f, ← sub_smul _ _ ce4E0, norm_smul, Real.norm_eq_abs,
        ce4E0_norm, mul_one, show (-Real.pi * Real.sin (Real.pi * xy₁.ofLp.2 0)) -
            (-Real.pi * Real.sin (Real.pi * xy₂.ofLp.2 0)) =
          -Real.pi * (Real.sin (Real.pi * xy₁.ofLp.2 0) -
            Real.sin (Real.pi * xy₂.ofLp.2 0)) by ring,
        abs_mul, abs_neg, abs_of_pos Real.pi_pos]
      have h1 : Real.pi * |Real.sin (Real.pi * xy₁.ofLp.2 0) -
          Real.sin (Real.pi * xy₂.ofLp.2 0)| ≤ Real.pi ^ 2 * |xy₁.ofLp.2 0 - xy₂.ofLp.2 0| := by
        nlinarith [Real.pi_pos]
      exact h1.trans (mul_le_mul hpi2_le hy_le (abs_nonneg _) (by norm_num) |>.trans
        (by nlinarith [norm_nonneg (xy₁ - xy₂)]))
    · rw [ce4_fd_f_y, ce4_fd_f_y, ← sub_smul _ _ (ContinuousLinearMap.id ℝ (Euc 1)), norm_smul,
        ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
        show (-Real.pi ^ 2 * Real.cos (Real.pi * xy₁.ofLp.2 0)) -
            (-Real.pi ^ 2 * Real.cos (Real.pi * xy₂.ofLp.2 0)) =
          -Real.pi ^ 2 * (Real.cos (Real.pi * xy₁.ofLp.2 0) -
            Real.cos (Real.pi * xy₂.ofLp.2 0)) by ring,
        abs_mul, abs_neg, abs_of_nonneg (sq_nonneg Real.pi)]
      have h1 : Real.pi ^ 2 * |Real.cos (Real.pi * xy₁.ofLp.2 0) -
          Real.cos (Real.pi * xy₂.ofLp.2 0)| ≤ Real.pi ^ 3 * |xy₁.ofLp.2 0 - xy₂.ofLp.2 0| := by
        nlinarith [sq_nonneg Real.pi]
      exact h1.trans (mul_le_mul hpi3_le hy_le (abs_nonneg _) (by norm_num))
  · refine ⟨by rw [ce4_fd_f_x, norm_zero]; norm_num, ?_,
      by rw [ce4_fg_x, norm_zero]; norm_num, by rw [ce4_fg_y, norm_zero]; norm_num,
      fun i ↦ by simp [ce4_grad_g], fun i ↦ by simp [ce4_grad_g]⟩
    · rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      change Real.sqrt (‖(-1 : ℝ)‖ ^ 2) ≤ 16; norm_num

private lemma ce4_yNext_coord (k : ℕ) : ce4YNext k 0 = 1 ∨ ce4YNext k 0 = -1 := by
  dsimp [ce4YNext]; split_ifs <;> simp [ce4E0]

private lemma ce4_sRec_bound (k : ℕ) : 0 ≤ ce4SRec k ∧ ce4SRec k ≤ (1 / 6 : ℝ) * ce4Gamma k := by
  induction k with
  | zero => simp [ce4SRec, ce4Gamma]
  | succ k ih =>
    have hrk : 0 < ce4R k := by dsimp [ce4R]; positivity
    have hnn : 0 ≤ ce4SRec (k + 1) :=
      ce4Problem.sbalKappa_nonneg hrk.le one_pos (ce4X k) (ce4YNext k)
        (WithLp.toLp 2 fun _ ↦ ce4SRec k) 0
    set sv : Euc 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ ce4SRec k
    have hγ_le1 : ce4Gamma k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hs_le : ce4SRec k ≤ 1 / 6 := ih.2.trans (by linarith)
    have hz_ge : 5 / 6 ≤ ce4Problem.sbalZ (ce4R k) 1 (ce4X k) (ce4YNext k) sv 0 := by
      rw [BilevelProblem.sbalZ_apply]
      have hg0 : ce4Problem.lowerIneq (ce4X k) (ce4YNext k) 0 = -1 := rfl
      have hs0 : sv 0 = ce4SRec k := rfl
      rw [one_mul, hg0, hs0]
      have hsq : 1 - ce4SRec k ≤ Real.sqrt ((ce4SRec k + -1) ^ 2 + 4 * ce4R k * 1) :=
        Real.le_sqrt_of_sq_le (by nlinarith [hrk])
      linarith
    have hprod := ce4Problem.sbalZ_mul_sbalKappa hrk.le one_pos (ce4X k) (ce4YNext k) sv 0
    change ce4Problem.sbalZ (ce4R k) 1 (ce4X k) (ce4YNext k) sv 0 * ce4SRec (k + 1) =
      1 * ce4R k at hprod
    have hstep : ce4SRec (k + 1) ≤ (6 / 5 : ℝ) * ce4R k := by
      nlinarith [mul_le_mul_of_nonneg_right hz_ge hnn]
    have hγ_next : ce4Gamma (k + 1) = (1 / 2 : ℝ) * ce4Gamma k := by
      dsimp [ce4Gamma]; rw [pow_succ']
    have hr_val : ce4R k = (1 / 16 : ℝ) * ce4Gamma k := rfl
    exact ⟨hnn, by linarith⟩

private lemma ce4_inK1 (k : ℕ) : ce4Trace.inK1 ce4Problem k := by
  rw [EBSASequence.inK1_iff]
  have hpsi0 : ce4Problem.sbalPsi (ce4Trace.r k) (ce4Trace.ρ k) (ce4Trace.x k)
      (ce4Trace.y (k + 1)) (ce4Trace.s k) 0 = ce4SRec (k + 1) - ce4SRec k := by
    rw [BilevelProblem.sbalPsi_apply, ce4Problem.sbalZ_add_lowerIneq_eq_sub]
    change ce4Problem.sbalKappa (ce4R k) 1 (ce4X k) (ce4YNext k)
        (WithLp.toLp 2 fun _ ↦ ce4SRec k) 0 - 1 * ce4SRec k = _
    simp [ce4SRec]
  have hnorm : ‖ce4Problem.sbalPsi (ce4Trace.r k) (ce4Trace.ρ k) (ce4Trace.x k)
      (ce4Trace.y (k + 1)) (ce4Trace.s k)‖ = |ce4SRec (k + 1) - ce4SRec k| := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    change Real.sqrt (‖ce4Problem.sbalPsi (ce4Trace.r k) (ce4Trace.ρ k) (ce4Trace.x k)
      (ce4Trace.y (k + 1)) (ce4Trace.s k) 0‖ ^ 2) = _
    rw [hpsi0, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have hb0 := ce4_sRec_bound k
  have hb1 := ce4_sRec_bound (k + 1)
  have hγ_next : ce4Gamma (k + 1) ≤ ce4Gamma k := by
    dsimp [ce4Gamma]; rw [pow_succ']
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
  rw [hnorm]; change |ce4SRec (k + 1) - ce4SRec k| ≤ ce4Gamma k
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

private lemma ce4_d_norm (k : ℕ) :
    (Even k → ce4Trace.dDir k = 0) ∧ (¬ Even k → ‖ce4Trace.dDir k‖ = 5) := by
  have h5norm : ‖(5 : ℝ) • ce4E0‖ = 5 := by
    rw [norm_smul, Real.norm_eq_abs, ce4E0_norm]; norm_num
  have hmod : (k % 4 = 0 ∨ k % 4 = 2) ↔ Even k := by
    rw [Nat.even_iff]; omega
  constructor
  · intro hk
    dsimp [ce4Trace, ce4D]
    rcases hmod.mpr hk with h | h <;> simp [h]
  · intro hnk
    have hm : k % 4 = 1 ∨ k % 4 = 3 := by
      have : ¬ (k % 4 = 0 ∨ k % 4 = 2) := fun h ↦ hnk (hmod.mp h)
      omega
    dsimp [ce4Trace, ce4D]
    rcases hm with h | h
    · simp [h, h5norm]
    · simp [h, h5norm]

private lemma ce4_aug_val (x' y' : Euc 1) : ce4Problem.upperAugLagrangian 1 0 0 x' y' =
    (1 / 2 : ℝ) * (x' 0 - y' 0) ^ 2 +
      (1 / 2 : ℝ) * max (0 : ℝ) ((1 / 2 : ℝ) * ((x' 0 - y' 0) ^ 2 - 1)) ^ 2 := by
  rw [ce4Problem.upperAugLagrangian_def]
  simp only [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    PiLp.zero_apply, zero_add, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, mul_one]
  have hF0 : ce4Problem.upperObj x' y' = (1 / 2 : ℝ) * (x' 0 - y' 0) ^ 2 := rfl
  have hG0 : ce4Problem.upperIneq x' y' 0 = (1 / 2 : ℝ) * ((x' 0 - y' 0) ^ 2 - 1) := rfl
  rw [hF0, hG0]

private lemma ce4_grad_aug_eq (x' y' : Euc 1)
    (hd : (x' 0 - y' 0) ^ 2 = 0 ∨ (x' 0 - y' 0) ^ 2 = 4) :
    ∇ (fun w ↦ ce4Problem.upperAugLagrangian 1 0 0 w y') x' =
      ((x' 0 - y' 0) * (1 + max (0 : ℝ) ((1 / 2 : ℝ) * ((x' 0 - y' 0) ^ 2 - 1)))) • ce4E0 := by
  have heq_f : (fun w : Euc 1 ↦ ce4Problem.upperAugLagrangian 1 0 0 w y') = fun w ↦
      (1 / 2 : ℝ) * (w 0 - y' 0) ^ 2 +
        (1 / 2 : ℝ) * max (0 : ℝ) ((1 / 2 : ℝ) * ((w 0 - y' 0) ^ 2 - 1)) ^ 2 :=
    funext fun w ↦ ce4_aug_val w y'
  rw [heq_f]
  rcases hd with h0 | h4
  · have hx : x' 0 = y' 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have hev : (fun w : Euc 1 ↦ (1 / 2 : ℝ) * (w 0 - y' 0) ^ 2 +
        (1 / 2 : ℝ) * max (0 : ℝ) ((1 / 2 : ℝ) * ((w 0 - y' 0) ^ 2 - 1)) ^ 2) =ᶠ[𝓝 x']
        fun w ↦ (1 / 2 : ℝ) * (w 0 - y' 0) ^ 2 := by
      have hopen : IsOpen {w : Euc 1 | (w 0 - y' 0) ^ 2 < 1} :=
        isOpen_lt (((ep 0).continuous.sub continuous_const).pow 2) continuous_const
      filter_upwards [hopen.mem_nhds (by change (x' 0 - y' 0) ^ 2 < 1; rw [h0]; norm_num)]
        with w hw
      have hle : (1 / 2 : ℝ) * ((w 0 - y' 0) ^ 2 - 1) ≤ 0 := by linarith
      rw [max_eq_left hle]; ring
    have hfd : HasFDerivAt (fun w : Euc 1 ↦ (1 / 2 : ℝ) * (w 0 - y' 0) ^ 2)
        (InnerProductSpace.toDual ℝ (Euc 1) (0 : Euc 1)) x' := by
      have hsq := ((hasDerivAt_pow 2 (x' 0 - y' 0)).const_mul (1 / 2 : ℝ)).comp_hasFDerivAt x'
        ((ep 0).hasFDerivAt.sub_const (y' 0))
      refine hsq.congr_fderiv ?_; ext dw; simp [hx]
    have hg0 := (hasGradientAt_iff_hasFDerivAt.mpr (hfd.congr_of_eventuallyEq hev)).gradient
    rw [hg0, hx, sub_self, zero_mul, zero_smul]
  · have hev : (fun w : Euc 1 ↦ (1 / 2 : ℝ) * (w 0 - y' 0) ^ 2 +
        (1 / 2 : ℝ) * max (0 : ℝ) ((1 / 2 : ℝ) * ((w 0 - y' 0) ^ 2 - 1)) ^ 2) =ᶠ[𝓝 x']
        fun w ↦ (1 / 2 : ℝ) * (w 0 - y' 0) ^ 2 +
          (1 / 8 : ℝ) * ((w 0 - y' 0) ^ 2 - 1) ^ 2 := by
      have hopen : IsOpen {w : Euc 1 | (1 : ℝ) < (w 0 - y' 0) ^ 2} :=
        isOpen_lt continuous_const (((ep 0).continuous.sub continuous_const).pow 2)
      filter_upwards [hopen.mem_nhds (by change (1 : ℝ) < (x' 0 - y' 0) ^ 2; rw [h4]; norm_num)]
        with w hw
      have hge : 0 ≤ (1 / 2 : ℝ) * ((w 0 - y' 0) ^ 2 - 1) := by linarith
      rw [max_eq_right hge]; ring
    have hfd : HasFDerivAt (fun w : Euc 1 ↦ (1 / 2 : ℝ) * (w 0 - y' 0) ^ 2 +
          (1 / 8 : ℝ) * ((w 0 - y' 0) ^ 2 - 1) ^ 2)
        (((5 / 2 : ℝ) * (x' 0 - y' 0)) • ep 0) x' := by
      have h1 := ((hasDerivAt_pow 2 (x' 0 - y' 0)).const_mul (1 / 2 : ℝ)).comp_hasFDerivAt x'
        ((ep 0).hasFDerivAt.sub_const (y' 0))
      have h2 := ((hasDerivAt_pow 2 ((x' 0 - y' 0) ^ 2 - 1)).const_mul
        (1 / 8 : ℝ)).comp_hasFDerivAt x'
        ((((hasDerivAt_pow 2 (x' 0 - y' 0)).comp_hasFDerivAt x'
          ((ep 0).hasFDerivAt.sub_const (y' 0))).sub_const 1))
      refine (h1.add h2).congr_fderiv ?_
      ext dw
      simp only [add_apply, smul_apply, ep, EuclideanSpace.coe_proj, smul_eq_mul,
        Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      calc (1 / 2 : ℝ) * (2 * (x' 0 - y' 0)) * dw 0 +
            (1 / 8 : ℝ) * (2 * ((x' 0 - y' 0) ^ 2 - 1)) * (2 * (x' 0 - y' 0) * dw 0)
          = (x' 0 - y' 0) * (1 + (1 / 2 : ℝ) * ((x' 0 - y' 0) ^ 2 - 1)) * dw 0 := by ring
        _ = (x' 0 - y' 0) * (1 + (1 / 2 : ℝ) * (4 - 1)) * dw 0 := by rw [h4]
        _ = (5 / 2 : ℝ) * (x' 0 - y' 0) * dw 0 := by ring
    have h2 : ((5 / 2 : ℝ) * (x' 0 - y' 0)) • ep 0 =
        InnerProductSpace.toDual ℝ (Euc 1) (((5 / 2 : ℝ) * (x' 0 - y' 0)) • ce4E0) := by
      ext dw; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, ce4E0, ep]
    rw [h2] at hfd
    have hg1 := (hasGradientAt_iff_hasFDerivAt.mpr (hfd.congr_of_eventuallyEq hev)).gradient
    rw [hg1, h4, show (1 / 2 : ℝ) * ((4 : ℝ) - 1) = 3 / 2 by norm_num,
      max_eq_right (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    ring_nf

private lemma ce4_lamBar (k : ℕ) : ce4Trace.lamBar ce4Cfg k = 0 := by
  ext i; fin_cases i; simp [EBSASequence.lamBar_apply, ce4Trace, ce4Cfg]

private lemma ce4_muBar (k : ℕ) : ce4Trace.muBar ce4Cfg k = 0 := by
  ext j; exact Fin.elim0 j

private lemma ce4_armijo_decrease (k : ℕ) :
    ce4Problem.upperAugLagrangian (ce4Trace.c k) (ce4Trace.lamBar ce4Cfg k)
        (ce4Trace.muBar ce4Cfg k) (ce4Trace.x (k + 1)) (ce4Trace.yTilde (k + 1)) -
      ce4Problem.upperAugLagrangian (ce4Trace.c k) (ce4Trace.lamBar ce4Cfg k)
        (ce4Trace.muBar ce4Cfg k) (ce4Trace.x k) (ce4Trace.y (k + 1)) ≤
    -ce4Trace.α k * ce4Cfg.δ₀ * ‖ce4Trace.dDir k‖ ^ 2 := by
  rw [show ce4Trace.c k = 1 from rfl, ce4_lamBar, ce4_muBar, ce4_aug_val, ce4_aug_val]
  let augF (u : ℝ) : ℝ :=
    (1 / 2 : ℝ) * u ^ 2 + (1 / 2 : ℝ) * max 0 ((1 / 2 : ℝ) * (u ^ 2 - 1)) ^ 2
  have hcas : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hcas with h | h | h | h
  · have hkE : Even k := Nat.even_iff.mpr (by omega)
    have hm1 : (k + 1) % 4 = 1 := by omega
    rw [(ce4_d_norm k).1 hkE, norm_zero]
    change augF (ce4X (k + 1) 0 - ce4YNext k 0) - augF (ce4X k 0 - ce4YNext k 0) ≤
      -ce4Alpha k * (1 / 10 : ℝ) * 0 ^ 2
    dsimp [augF, ce4X, ce4YNext]; simp [h, hm1, ce4E0]
  · have hkO : ¬ Even k := by rw [Nat.even_iff]; omega
    have hm1 : (k + 1) % 4 = 2 := by omega
    rw [(ce4_d_norm k).2 hkO]
    change augF (ce4X (k + 1) 0 - ce4YNext k 0) - augF (ce4X k 0 - ce4YNext k 0) ≤
      -ce4Alpha k * (1 / 10 : ℝ) * 5 ^ 2
    dsimp [augF, ce4X, ce4YNext, ce4Alpha]; simp [h, hm1, hkO, ce4E0]; norm_num
  · have hkE : Even k := Nat.even_iff.mpr (by omega)
    have hm1 : (k + 1) % 4 = 3 := by omega
    rw [(ce4_d_norm k).1 hkE, norm_zero]
    change augF (ce4X (k + 1) 0 - ce4YNext k 0) - augF (ce4X k 0 - ce4YNext k 0) ≤
      -ce4Alpha k * (1 / 10 : ℝ) * 0 ^ 2
    dsimp [augF, ce4X, ce4YNext]; simp [h, hm1, ce4E0]
  · have hkO : ¬ Even k := by rw [Nat.even_iff]; omega
    have hm1 : (k + 1) % 4 = 0 := by omega
    rw [(ce4_d_norm k).2 hkO]
    change augF (ce4X (k + 1) 0 - ce4YNext k 0) - augF (ce4X k 0 - ce4YNext k 0) ≤
      -ce4Alpha k * (1 / 10 : ℝ) * 5 ^ 2
    dsimp [augF, ce4X, ce4YNext, ce4Alpha]; simp [h, hm1, hkO, ce4E0]; norm_num

private lemma ce4_armijo_fail (k l : ℕ) (hl : l < ce4Trace.lStep k) :
    -ce4Cfg.β ^ l * ce4Cfg.δ₀ * ‖ce4Trace.dDir k‖ ^ 2 <
      ce4Problem.upperAugLagrangian (ce4Trace.c k) (ce4Trace.lamBar ce4Cfg k)
          (ce4Trace.muBar ce4Cfg k) (ce4Trace.x k + ce4Cfg.β ^ l • ce4Trace.dDir k)
          (ce4Trace.y (k + 1) + ce4Cfg.β ^ l • (ce4Trace.V k) (ce4Trace.dDir k)) -
        ce4Problem.upperAugLagrangian (ce4Trace.c k) (ce4Trace.lamBar ce4Cfg k)
          (ce4Trace.muBar ce4Cfg k) (ce4Trace.x k) (ce4Trace.y (k + 1)) := by
  by_cases hkE : Even k
  · dsimp [ce4Trace, ce4L] at hl; simp [hkE] at hl
  · have hl0 : l = 0 := by dsimp [ce4Trace, ce4L] at hl; simp [hkE] at hl; omega
    subst hl0
    rw [show ce4Trace.c k = 1 from rfl, ce4_lamBar, ce4_muBar, ce4_aug_val, ce4_aug_val,
      (ce4_d_norm k).2 hkE]
    have hVz : (ce4Trace.V k) (ce4Trace.dDir k) = 0 := by
      rw [EBSASequence.V_apply]; simp [ce4Trace]
    rw [hVz, smul_zero, add_zero, pow_zero, one_smul]
    let augF (u : ℝ) : ℝ :=
      (1 / 2 : ℝ) * u ^ 2 + (1 / 2 : ℝ) * max 0 ((1 / 2 : ℝ) * (u ^ 2 - 1)) ^ 2
    change -(2 / 5 : ℝ) ^ (0 : ℕ) * (1 / 10 : ℝ) * 5 ^ 2 <
      augF ((ce4X k + ce4D k) 0 - ce4YNext k 0) - augF (ce4X k 0 - ce4YNext k 0)
    have hm : k % 4 = 1 ∨ k % 4 = 3 := by
      have : ¬ Even k := hkE; rw [Nat.even_iff] at this; omega
    rcases hm with h | h <;> · dsimp [augF, ce4X, ce4YNext, ce4D]; simp [h, ce4E0]; norm_num

private lemma ce4_isEBSARun : ce4Problem.IsEBSARun ce4Cfg ce4Trace := by
  rw [ce4Problem.isEBSARun_def]
  refine ⟨by norm_num [ce4Trace, ce4Cfg, ce4R, ce4Gamma, ce4Tau, ce4Eps], fun k ↦ ?_,
    fun k i ↦ by fin_cases i; simp [ce4Trace, ce4SRec],
    fun k hnK ↦ absurd (ce4_inK1 k) hnK, fun k _ ↦ ?_⟩
  · rw [BilevelProblem.sbalPhi_def]
    have hgf : ∇ (ce4Problem.lowerObj (ce4Trace.x k)) (ce4Trace.y (k + 1)) = 0 := by
      rw [ce4_grad_f]
      rcases ce4_yNext_coord k with h1 | hm1
      · change (-Real.pi * Real.sin (Real.pi * ce4YNext k 0)) • ce4E0 = 0
        rw [h1, mul_one, Real.sin_pi, mul_zero, zero_smul]
      · change (-Real.pi * Real.sin (Real.pi * ce4YNext k 0)) • ce4E0 = 0
        rw [hm1, mul_neg_one, Real.sin_neg, Real.sin_pi, neg_zero, mul_zero, zero_smul]
    simp only [hgf, ce4_grad_g, Fin.sum_univ_one, smul_zero, add_zero, norm_zero]
    dsimp [ce4Trace, ce4Gamma]; positivity
  · refine ⟨by dsimp [ce4Trace, ce4Cfg, ce4Gamma]; rw [pow_succ'],
      by dsimp [ce4Trace, ce4Cfg, ce4R]; rw [pow_succ']; ring, rfl, rfl, ?_, ?_,
      by dsimp [ce4Trace, ce4Cfg, ce4Alpha, ce4L]; split_ifs <;> norm_num, ?_,
      by simp [ce4Trace], ce4_armijo_decrease k, ce4_armijo_fail k, ?_, ?_⟩
    · ext dx : 1
      rw [add_apply, ContinuousLinearMap.comp_apply, BilevelProblem.sbalOperatorRhs_apply,
        BilevelProblem.sbalOperatorB_apply]
      apply WithLp.ofLp_injective 2; ext : 1
      · simp only [WithLp.ofLp_add, Prod.fst_add, WithLp.ofLp_zero, Prod.fst_zero, zero_apply,
          BilevelProblem.lowerLagrangianHessianXY_apply, Fin.sum_univ_one, ce4Trace,
          ce4_fd_f_x, ce4_fg_x, ce4_fg_y, map_zero, add_zero]
        ext i; fin_cases i; simp [ce4_grad_g]
      · simp only [WithLp.ofLp_add, Prod.snd_add, WithLp.ofLp_zero, Prod.snd_zero, zero_apply,
          ce4Trace, ce4_fg_x, ce4_fg_y, map_zero, add_zero]
    · rw [show ce4Trace.c k = 1 from rfl, ce4_lamBar, ce4_muBar]
      have hadj : ((ce4Trace.V k).adjoint)
          (∇ (ce4Problem.upperAugLagrangian 1 0 0 (ce4Trace.x k)) (ce4Trace.y (k + 1))) = 0 := by
        have hVz : ce4Trace.V k = 0 := by ext dx; rw [EBSASequence.V_apply]; simp [ce4Trace]
        rw [hVz, map_zero, zero_apply]
      rw [hadj, add_zero]
      have hd_xy : (ce4Trace.x k 0 - ce4Trace.y (k + 1) 0) ^ 2 = 0 ∨
          (ce4Trace.x k 0 - ce4Trace.y (k + 1) 0) ^ 2 = 4 := by
        change (ce4X k 0 - ce4YNext k 0) ^ 2 = 0 ∨ (ce4X k 0 - ce4YNext k 0) ^ 2 = 4
        dsimp [ce4X, ce4YNext]
        have hcas : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
        rcases hcas with h | h | h | h <;> simp [h, ce4E0] <;> norm_num
      rw [ce4_grad_aug_eq _ _ hd_xy]
      change ce4D k = -(((ce4X k 0 - ce4YNext k 0) * (1 + max (0 : ℝ)
        ((1 / 2 : ℝ) * ((ce4X k 0 - ce4YNext k 0) ^ 2 - 1)))) • ce4E0)
      dsimp [ce4X, ce4YNext, ce4D]
      have hcas : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hcas with h | h | h | h <;> simp [h, ce4E0] <;> norm_num
    · ext i; fin_cases i
      change ce4X (k + 1) 0 = (ce4X k + ce4Alpha k • ce4D k) 0
      have hcas : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hcas with h | h | h | h
      · have hkE : Even k := Nat.even_iff.mpr (by omega)
        have hm1 : (k + 1) % 4 = 1 := by omega
        dsimp [ce4X, ce4Alpha, ce4D]; simp [h, hm1, hkE, ce4E0]
      · have hkO : ¬ Even k := by rw [Nat.even_iff]; omega
        have hm1 : (k + 1) % 4 = 2 := by omega
        dsimp [ce4X, ce4Alpha, ce4D]; simp [h, hm1, hkO, ce4E0]; norm_num
      · have hkE : Even k := Nat.even_iff.mpr (by omega)
        have hm1 : (k + 1) % 4 = 3 := by omega
        dsimp [ce4X, ce4Alpha, ce4D]; simp [h, hm1, hkE, ce4E0]
      · have hkO : ¬ Even k := by rw [Nat.even_iff]; omega
        have hm1 : (k + 1) % 4 = 0 := by omega
        dsimp [ce4X, ce4Alpha, ce4D]; simp [h, hm1, hkO, ce4E0]; norm_num
    · intro hd
      have hkE : Even k := by
        by_contra hnk
        rw [(ce4_d_norm k).2 hnk] at hd
        have hτ : ce4Trace.τ k ≤ 1 / 2 := (ce4_tau_bd k).2
        linarith
      refine ⟨fun i ↦ by
        fin_cases i; rw [ce4_lamBar, PiLp.zero_apply, zero_add]
        change (0 : ℝ) = max 0 (1 * ce4Problem.upperIneq (ce4X k) (ce4YNext k) 0)
        rw [one_mul]
        have hm : k % 4 = 0 ∨ k % 4 = 2 := by rw [Nat.even_iff] at hkE; omega
        rcases hm with h | h <;> [dsimp [ce4X, ce4YNext, ce4Problem];
          dsimp [ce4X, ce4YNext, ce4Problem]] <;> simp [h, ce4E0],
        fun j ↦ Fin.elim0 j,
        by change ce4Tau (k + 1) = (1 / 2 : ℝ) * ce4Tau k; simp [ce4Tau, hkE],
        fun _ ↦ ⟨by change ce4Eps (k + 1) = (1 / 2 : ℝ) * ce4Eps k; simp [ce4Eps, hkE], rfl⟩,
        fun hnr ↦ by
          exfalso; apply hnr
          have hm : k % 4 = 0 ∨ k % 4 = 2 := by rw [Nat.even_iff] at hkE; omega
          have hG : ce4Problem.upperIneq (ce4Trace.x k) (ce4Trace.y (k + 1)) 0 = -1 / 2 := by
            rcases hm with h | h <;> [dsimp [ce4Trace, ce4X, ce4YNext, ce4Problem];
              dsimp [ce4Trace, ce4X, ce4YNext, ce4Problem]] <;> simp [h, ce4E0] <;> norm_num
          have hres0 : ce4Problem.upperResidual (ce4Trace.lam (k + 1)) (ce4Trace.x k)
              (ce4Trace.y (k + 1)) = 0 := by
            refine le_antisymm ((ce4Problem.upperResidual_le_iff le_rfl).mpr
              ⟨fun j ↦ Fin.elim0 j, fun i ↦ ?_⟩) (ce4Problem.upperResidual_nonneg _ _ _)
            fin_cases i
            change |min ((ce4Trace.lam (k + 1)) 0)
              (-ce4Problem.upperIneq (ce4Trace.x k) (ce4Trace.y (k + 1)) 0)| ≤ 0
            rw [show ce4Trace.lam (k + 1) 0 = 0 from rfl, hG]; norm_num
          rw [hres0]; exact ce4_eps_pos k⟩
    · intro hnd
      have hnk : ¬ Even k := fun hkE ↦ hnd (by
        rw [(ce4_d_norm k).1 hkE, norm_zero]; exact (ce4_tau_bd k).1)
      exact ⟨rfl, rfl, by change ce4Tau (k + 1) = ce4Tau k; simp [ce4Tau, hnk],
        by change ce4Eps (k + 1) = ce4Eps k; simp [ce4Eps, hnk], rfl⟩

private lemma ce4_LICQ_all (x y : Euc 1) : ce4Problem.HasExtendedLowerLICQ x y := by
  rw [ce4Problem.hasExtendedLowerLICQ_iff]
  have hempty : IsEmpty {i : Fin 1 // 0 ≤ ce4Problem.lowerIneq x y i} := ⟨fun ⟨i, hi⟩ ↦ by
    fin_cases i; change (0 : ℝ) ≤ -1 at hi; linarith⟩
  exact linearIndependent_empty_type

private lemma ce4_reg_cluster (xBar yBar : EuclideanSpace ℝ (Fin 1))
    (h : ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ ce4Trace.x (φ j)) atTop (𝓝 xBar) ∧
      Tendsto (fun j ↦ ce4Trace.y (φ j + 1)) atTop (𝓝 yBar)) :
    ce4Problem.HasExtendedLowerLICQ xBar yBar ∧
      ∀ uBar : EuclideanSpace ℝ (Fin 1), ce4Problem.IsLowerKKT xBar yBar uBar →
        ce4Problem.HasLowerStrongRegularity xBar yBar uBar ∧
          ce4Problem.HasENNAMCQ xBar yBar uBar := by
  rcases h with ⟨φ, _, _, hy_lim⟩
  refine ⟨ce4_LICQ_all xBar yBar, fun uBar hkkt ↦ ?_⟩
  have hyBar_coord : yBar 0 = 1 ∨ yBar 0 = -1 := by
    have hsq : Tendsto (fun j ↦ (ce4Trace.y (φ j + 1) 0) ^ 2) atTop (𝓝 ((yBar 0) ^ 2)) :=
      (((ep 0).continuous.tendsto yBar).comp hy_lim).pow 2
    have h1 : ∀ j, (ce4Trace.y (φ j + 1) 0) ^ 2 = 1 := fun j ↦ by
      rcases ce4_yNext_coord (φ j) with h | h <;>
        change (ce4YNext (φ j) 0) ^ 2 = 1 <;> rw [h] <;> norm_num
    have heq1 : (yBar 0) ^ 2 = 1 := tendsto_nhds_unique hsq
      (tendsto_const_nhds.congr fun j ↦ (h1 j).symm)
    have hfac : (yBar 0 - 1) * (yBar 0 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h <;> [left; right] <;> linarith
  have huBar : uBar = 0 := by
    rcases ce4Problem.isLowerKKT_iff_gradient.mp hkkt with ⟨_, _, hcompl, _⟩
    ext i; fin_cases i; change uBar 0 = 0
    have hc0 := hcompl 0
    change uBar 0 * (-1 : ℝ) = 0 at hc0
    linarith
  subst huBar
  have hcos_y : Real.cos (Real.pi * yBar 0) = -1 := by
    rcases hyBar_coord with h | h
    · rw [h, mul_one, Real.cos_pi]
    · rw [h, mul_neg_one, Real.cos_neg, Real.cos_pi]
  have hSR : ce4Problem.HasLowerStrongRegularity xBar yBar 0 := by
    rw [ce4Problem.hasLowerStrongRegularity_iff, ce4Problem.lowerLevelNLP_hasLICQ_iff]
    refine ⟨fun lam hsupp _ i ↦ by fin_cases i; exact hsupp 0 (by norm_num [ce4Problem]),
      fun dy _ hdy ↦ ?_⟩
    have hH : ce4Problem.lowerLagrangianHessianYY xBar yBar 0 dy = (Real.pi ^ 2) • dy := by
      simp [BilevelProblem.lowerLagrangianHessianYY_apply, ce4_fd_f_y, hcos_y]
    rw [hH, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos (norm_pos_iff.mpr hdy))
  have hEnn : ce4Problem.HasENNAMCQ xBar yBar 0 := by
    rw [ce4Problem.hasENNAMCQ_def]; intro lam mu hlam ⟨V, hVmem, hVeq⟩ hsum
    simp only [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hsum
    have hGeq : (fderiv ℝ (fun x' ↦ ce4Problem.upperIneq x' yBar) xBar).adjoint lam =
        (lam 0 * (xBar 0 - yBar 0)) • ce4E0 := by
      have hfdG : HasFDerivAt (fun x' ↦ ce4Problem.upperIneq x' yBar)
          (ContinuousLinearMap.smulRight ((xBar 0 - yBar 0) • ep 0) ce4E0) xBar := by
        have h1 : HasFDerivAt (fun x' : Euc 1 ↦ (1 / 2 : ℝ) * ((x' 0 - yBar 0) ^ 2 - 1))
            ((xBar 0 - yBar 0) • ep 0) xBar := by
          have hc := (((hasDerivAt_pow 2 (xBar 0 - yBar 0)).comp_hasFDerivAt xBar
            ((ep 0).hasFDerivAt.sub_const (yBar 0))).sub_const 1).const_mul (1 / 2 : ℝ)
          refine hc.congr_fderiv ?_; ext dx; simp [ep]; ring
        change HasFDerivAt (fun x' ↦ (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm
          (fun _ : Fin 1 ↦ (1 / 2 : ℝ) * ((x' 0 - yBar 0) ^ 2 - 1))) _ xBar
        have hpi := (WithLp.linearEquiv 2 ℝ
          (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp
          xBar (hasFDerivAt_pi.mpr fun _ ↦ h1)
        refine hpi.congr_fderiv ?_; ext dx i; fin_cases i; simp [ce4E0, ep]
      rw [hfdG.fderiv]
      refine ext_inner_right ℝ fun dx ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.smulRight_apply,
        real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_one, PiLp.inner_apply,
        Fin.sum_univ_one]
      simp [ce4E0, ep]; ring
    have hVz : V = 0 := by
      rcases (ce4Problem.mem_clarkePrimalBoundSet_iff).mp hVmem with ⟨VFull, hVF, rfl⟩
      rcases (ce4Problem.mem_clarkeBoundSet_iff).mp hVF with ⟨W, _, e, _, rfl⟩
      have hrhs : ce4Problem.kktOperatorRhs xBar yBar 0 W = 0 := by
        ext dx : 1; apply WithLp.ofLp_injective 2
        rw [BilevelProblem.kktOperatorRhs_apply]
        simp [BilevelProblem.lowerLagrangianHessianXY_apply, ce4_fd_f_x, ce4_fg_x, ce4_grad_g]
      rw [hrhs, ContinuousLinearMap.comp_zero, neg_zero, ContinuousLinearMap.comp_zero]
    have hmu0 : mu = 0 := by ext j; exact Fin.elim0 j
    rw [hVz, map_zero, zero_apply, add_zero, hGeq,
      show (fderiv ℝ (fun x' ↦ ce4Problem.upperEq x' yBar) xBar).adjoint mu = 0 by simp [hmu0],
      add_zero] at hVeq
    have hcoord := congrArg (fun v : Euc 1 ↦ v 0) hVeq
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, show ce4E0 0 = 1 from rfl,
      mul_one] at hcoord
    have hlam0 : lam 0 = 0 := by
      by_cases hxy : xBar 0 = yBar 0
      · have hGneg : ce4Problem.upperIneq xBar yBar 0 = -1 / 2 := by
          change (1 / 2 : ℝ) * ((xBar 0 - yBar 0) ^ 2 - 1) = -1 / 2; rw [hxy]; norm_num
        rw [hGneg] at hsum; linarith [hlam 0]
      · exact (mul_eq_zero.mp hcoord).resolve_right (sub_ne_zero.mpr hxy)
    exact ⟨by ext i; fin_cases i; exact hlam0, hmu0⟩
  exact ⟨hSR, hEnn⟩

/-- Genuine 4-periodic smooth, strongly regular, ENNAMCQ-regular, bounded-iterate,
bounded-multiplier counterexample showing that Theorem 4.5 fails for non-$K_2$
accumulation points even when $K_2$ is infinite and all regularity assumptions hold at every
cluster point. -/
theorem exists_counterexample_thm_4_5_non_k2_accum :
    ∃ (P : BilevelProblem 1 1 1 1 0) (cfg : EBSASettings) (tr : EBSASequence 1 1 1 1 0),
      P.HasStandingSmoothness ∧ P.HasUpperRegularity ∧ P.HasLowerSmoothnessBounds 64 16 ∧
      cfg.WellFormed ∧ P.IsEBSARun cfg tr ∧
      (∀ k : ℕ, ‖WithLp.toLp 2 (tr.x k, tr.y (k + 1))‖ ≤ 2) ∧
      (∀ x y, P.HasExtendedLowerLICQ x y) ∧
      (∀ (xBar yBar : EuclideanSpace ℝ (Fin 1)),
        (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ tr.x (φ j)) atTop (𝓝 xBar) ∧
          Tendsto (fun j ↦ tr.y (φ j + 1)) atTop (𝓝 yBar)) →
        P.HasExtendedLowerLICQ xBar yBar ∧
          ∀ uBar : EuclideanSpace ℝ (Fin 1), P.IsLowerKKT xBar yBar uBar →
            P.HasLowerStrongRegularity xBar yBar uBar ∧ P.HasENNAMCQ xBar yBar uBar) ∧
      Set.Infinite {k | tr.inK2 P k} ∧
      Bornology.IsBounded (Set.range fun k ↦ (tr.lam k, tr.mu k)) ∧
      (∃ (φ : ℕ → ℕ) (xBar yBar : EuclideanSpace ℝ (Fin 1)),
        StrictMono φ ∧
        Tendsto (fun j ↦ tr.x (φ j)) atTop (𝓝 xBar) ∧
        Tendsto (fun j ↦ tr.y (φ j + 1)) atTop (𝓝 yBar) ∧
        ¬ ∃ uBar : EuclideanSpace ℝ (Fin 1), P.IsCStationarySP xBar yBar uBar) := by
  have hK2_even : ∀ n : ℕ, ce4Trace.inK2 ce4Problem (2 * n) := fun n ↦ by
    have hkE : Even (2 * n) := even_two_mul n
    rw [EBSASequence.inK2_iff, EBSASequence.inStationary_iff]
    refine ⟨⟨ce4_inK1 _, by rw [(ce4_d_norm _).1 hkE, norm_zero]; exact (ce4_tau_bd _).1⟩, ?_⟩
    have hm : (2 * n) % 4 = 0 ∨ (2 * n) % 4 = 2 := by omega
    have hG : ce4Problem.upperIneq (ce4Trace.x (2 * n)) (ce4Trace.y (2 * n + 1)) 0 = -1 / 2 := by
      rcases hm with h | h <;> [dsimp [ce4Trace, ce4X, ce4YNext, ce4Problem];
        dsimp [ce4Trace, ce4X, ce4YNext, ce4Problem]] <;> simp [h, ce4E0] <;> norm_num
    have hres0 : ce4Problem.upperResidual (ce4Trace.lam (2 * n + 1)) (ce4Trace.x (2 * n))
        (ce4Trace.y (2 * n + 1)) = 0 := by
      refine le_antisymm ((ce4Problem.upperResidual_le_iff le_rfl).mpr
        ⟨fun j ↦ Fin.elim0 j, fun i ↦ ?_⟩) (ce4Problem.upperResidual_nonneg _ _ _)
      fin_cases i
      change |min ((ce4Trace.lam (2 * n + 1)) 0)
        (-ce4Problem.upperIneq (ce4Trace.x (2 * n)) (ce4Trace.y (2 * n + 1)) 0)| ≤ 0
      rw [show ce4Trace.lam (2 * n + 1) 0 = 0 from rfl, hG]; norm_num
    rw [hres0]; exact ce4_eps_pos (2 * n)
  have hInfK2 : Set.Infinite {k | ce4Trace.inK2 ce4Problem k} :=
    (Set.infinite_range_of_injective fun a b (h : 2 * a = 2 * b) ↦ by omega).mono
      (by rintro _ ⟨n, rfl⟩; exact hK2_even n)
  have hBdd_xy : ∀ k : ℕ, ‖WithLp.toLp 2 (ce4Trace.x k, ce4Trace.y (k + 1))‖ ≤ 2 := fun k ↦ by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have hx1 : ‖ce4Trace.x k‖ = 1 := by
      change ‖ce4X k‖ = 1; dsimp [ce4X]
      split_ifs <;> [exact ce4E0_norm; rw [norm_neg, ce4E0_norm]]
    have hy1 : ‖ce4Trace.y (k + 1)‖ = 1 := by
      change ‖ce4YNext k‖ = 1; dsimp [ce4YNext]
      split_ifs <;> [exact ce4E0_norm; rw [norm_neg, ce4E0_norm]]
    change ‖ce4Trace.x k‖ ^ 2 + ‖ce4Trace.y (k + 1)‖ ^ 2 ≤ 2 ^ 2
    rw [hx1, hy1]; norm_num
  refine ⟨ce4Problem, ce4Cfg, ce4Trace, ce4_smooth, ce4_upper, ce4_lowerBounds,
    by rw [EBSASettings.wellFormed_def]; norm_num [ce4Cfg], ce4_isEBSARun, hBdd_xy,
    ce4_LICQ_all, ce4_reg_cluster, hInfK2,
    (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨0, by rintro _ ⟨k, rfl⟩; simp [ce4Trace]⟩,
    fun j ↦ 4 * j + 1, ce4E0, -ce4E0, fun a b (hab : a < b) ↦ by dsimp; omega, ?_, ?_, ?_⟩
  · exact tendsto_const_nhds.congr fun j ↦ by
      have hm : (4 * j + 1) % 4 = 1 := by omega
      change ce4E0 = ce4X (4 * j + 1); dsimp [ce4X]; simp [hm]
  · exact tendsto_const_nhds.congr fun j ↦ by
      have hm : (4 * j + 1) % 4 = 1 := by omega
      change -ce4E0 = ce4YNext (4 * j + 1); dsimp [ce4YNext]; simp [hm]
  · rintro ⟨uBar, hstat⟩
    have hGn := (ce4Problem.isCStationarySP_def ce4E0 (-ce4E0) uBar).mp hstat |>.1 0
    have hGpos : ce4Problem.upperIneq ce4E0 (-ce4E0) 0 = 3 / 2 := by
      change (1 / 2 : ℝ) * ((ce4E0 0 - (-ce4E0) 0) ^ 2 - 1) = 3 / 2
      simp [ce4E0]; norm_num
    linarith

end Papers.arxiv_2408_09661
