module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeng Sun, Jorge Nocedal, "A Trust-Region
   Algorithm for Noisy Equality Constrained Optimization", arXiv:2411.02665 (v1),
   https://arxiv.org/abs/2411.02665. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02665.OptimalityConvergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Feasibility-Phase Formalization-Note Counterexamples

Compiling Lean 4 counterexamples witnessing source discrepancies in Algorithm 1, Assumption 2,
and the feasibility analysis (Section 3.1–3.2) of `arXiv:2411.02665v1` (`Noisy_BO.tex`),
corresponding to Items 1–6 under `## Formalization Notes` in `Papers/arxiv_2411_02665/README.md`.

## Main declarations

- `counterexample_strict_normal_ball_no_min` (Note 1: open vs closed normal ball, eq. (10));
- `counterexample_penalty_loop_nontermination` (Note 2: `≤` vs `<` in penalty update loop);
- `counterexample_smooth_bddBelow_unbounded_grad` (Note 3: missing `‖g̃_k‖ ≤ M_g` in Assump. 2);
- `counterexample_rescaledMerit_mono_of_neg` (Note 4: Observation 1 requires `f̃ ≥ 0`);
- `counterexample_prop2_Ac_norm_vs_jac_norm` (Note 5: `‖A^* c‖` vs `‖D c‖` in Props. 2, 4);
- `counterexample_cor2_membership_not_imply_noisy_lt` (Note 6: Corollary 2 converse).
-/

public section

open Filter InnerProductSpace Module

namespace Papers.arxiv_2411_02665

section FeasibilityErrata

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)
private abbrev F1 : Type := EuclideanSpace ℝ (Fin 1)

private noncomputable def unitF1 : F1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)

private lemma unitF1_apply : unitF1 0 = 1 := rfl

private lemma norm_unitF1 : ‖unitF1‖ = 1 := by
  have hsq : ‖unitF1‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [unitF1_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma norm_f1_eq_abs (y : F1) : ‖y‖ = |y 0| := by
  have hsq : ‖y‖ ^ 2 = |y 0| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

private lemma norm_e2_coord_le (x : E2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private noncomputable def witnessProj0 : E2 →L[ℝ] F1 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight unitF1

private lemma witnessProj0_apply (x : E2) : (witnessProj0 x) 0 = x 0 := by
  simp [witnessProj0, unitF1_apply]

private lemma norm_witnessProj0_apply (x : E2) : ‖witnessProj0 x‖ = |x 0| := by
  rw [norm_f1_eq_abs, witnessProj0_apply]

private lemma norm_witnessProj0_le_one : ‖witnessProj0‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, norm_witnessProj0_apply]; exact norm_e2_coord_le x 0

private noncomputable def witnessInc1 : F1 →L[ℝ] E2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight (WithLp.toLp 2 ![0, 1])

private lemma witnessInc1_apply_zero (t : F1) : (witnessInc1 t) 0 = 0 := by
  simp [witnessInc1]

private lemma witnessInc1_apply_one (t : F1) : (witnessInc1 t) 1 = t 0 := by
  simp [witnessInc1]

private lemma norm_witnessInc1_apply (t : F1) : ‖witnessInc1 t‖ = ‖t‖ := by
  have hsq : ‖witnessInc1 t‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, witnessInc1_apply_zero, witnessInc1_apply_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def witnessInc0 : F1 →L[ℝ] E2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight (WithLp.toLp 2 ![1, 0])

private lemma witnessProj0_adjoint_eq : witnessProj0.adjoint = witnessInc0 := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, witnessProj0_apply, witnessInc0]

private lemma norm_witnessInc0_unitF1 : ‖witnessInc0 unitF1‖ = 1 := by
  have hsq : ‖witnessInc0 unitF1‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, witnessInc0, unitF1_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma witnessProj0_fullRank (P : NoisyEqualityProblem E2 F1)
    (it : ByrdOmojokunIterate E2) (hA : ∀ k, P.ATilde (it.x k) = witnessProj0) :
    HasFullRankJacobian P it 1 1 where
  sigmaMin_pos := zero_lt_one
  sigmaMin_le_sigmaMax := le_rfl
  singularValues_ge k i hi := by
    have hfin1 : Module.finrank ℝ F1 = 1 := finrank_euclideanSpace_fin
    rw [hfin1] at hi
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    set A : E2 →ₗ[ℝ] F1 := (P.ATilde (it.x k)).toLinearMap
    have hsing := (LinearMap.adjoint A).singularValues_eq_single_of_finrank_eq_one hfin1
      norm_unitF1
    rw [← LinearMap.singularValues_adjoint A, hsing, Finsupp.single_eq_same]
    have hA_eq : LinearMap.adjoint A unitF1 = witnessInc0 unitF1 := by
      have h1 : LinearMap.adjoint A = ((P.ATilde (it.x k)).adjoint : F1 →ₗ[ℝ] E2) := by
        rw [ContinuousLinearMap.adjoint_toLinearMap]
      rw [h1, hA k, witnessProj0_adjoint_eq]; rfl
    rw [hA_eq, norm_witnessInc0_unitF1]
  norm_le k := by rw [hA k]; exact norm_witnessProj0_le_one

private lemma witnessProj0_nullSpace (P : NoisyEqualityProblem E2 F1)
    (hc : ∀ x, fderiv ℝ P.c x = witnessProj0) (hA : ∀ x, P.ATilde x = witnessProj0) :
    HasNullSpaceBasisBound P (fun _ ↦ witnessInc1) (fun _ ↦ witnessInc1) 0 where
  epsZ_nonneg := le_rfl
  Z_isometry _ d := norm_witnessInc1_apply d
  ZTilde_isometry _ d := norm_witnessInc1_apply d
  Z_range x := by
    rw [hc x]
    ext v; constructor
    · rintro ⟨t, rfl⟩
      ext i; fin_cases i; simp [witnessProj0_apply, witnessInc1_apply_zero]
    · intro hv
      have hv0 : v 0 = 0 := by
        have h := congr_arg (fun y : F1 ↦ y 0) hv
        simpa [witnessProj0_apply] using h
      refine ⟨WithLp.toLp 2 ![v 1], ?_⟩
      ext i; fin_cases i
      · simp [witnessInc1_apply_zero, hv0]
      · simp [witnessInc1_apply_one]
  ZTilde_range x := by
    rw [hA x]
    ext v; constructor
    · rintro ⟨t, rfl⟩
      ext i; fin_cases i; simp [witnessProj0_apply, witnessInc1_apply_zero]
    · intro hv
      have hv0 : v 0 = 0 := by
        have h := congr_arg (fun y : F1 ↦ y 0) hv
        simpa [witnessProj0_apply] using h
      refine ⟨WithLp.toLp 2 ![v 1], ?_⟩
      ext i; fin_cases i
      · simp [witnessInc1_apply_zero, hv0]
      · simp [witnessInc1_apply_one]
  deltaZ_bound _ := by rw [sub_self, norm_zero]

private lemma id_fullRank_f1 (P : NoisyEqualityProblem F1 F1) (it : ByrdOmojokunIterate F1)
    (hA : ∀ k, P.ATilde (it.x k) = ContinuousLinearMap.id ℝ F1) :
    HasFullRankJacobian P it 1 1 where
  sigmaMin_pos := zero_lt_one
  sigmaMin_le_sigmaMax := le_rfl
  singularValues_ge k i hi := by
    have hfin1 : Module.finrank ℝ F1 = 1 := finrank_euclideanSpace_fin
    rw [hfin1] at hi
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    have hsing := (ContinuousLinearMap.id ℝ F1 :
      F1 →ₗ[ℝ] F1).singularValues_eq_single_of_finrank_eq_one hfin1 norm_unitF1
    rw [hA k]
    change 1 ≤ (ContinuousLinearMap.id ℝ F1 : F1 →ₗ[ℝ] F1).singularValues 0
    rw [hsing, Finsupp.single_eq_same]
    simp [norm_unitF1]
  norm_le k := by rw [hA k]; exact ContinuousLinearMap.norm_id_le

private lemma zero_id_run_of_epsF_zero (C : ByrdOmojokunConstants)
    (hepsF : C.epsF = 0) (hepsC : C.epsC = 0) (hnu : C.nuInit = 1) (hdel : C.delta0 = 1)
    (P : NoisyEqualityProblem F1 F1) (it : ByrdOmojokunIterate F1)
    (hcT : ∀ k, P.cTilde (it.x k) = 0) (hgT : ∀ k, P.gTilde (it.x k) = 0)
    (hx : ∀ k, it.x k = 0) (hW : ∀ k, it.W k = 0) (hv : ∀ k, it.v k = 0)
    (hp : ∀ k, it.p k = 0) (hnuk : ∀ k, it.nu k = 1)
    (hdelk : ∀ k, it.delta k = (1 / C.tau) ^ k) :
    IsByrdOmojokunRun C P it where
  delta_init := by rw [hdelk 0, pow_zero, hdel]
  W_symm k u v := by simp [hW k]
  v_norm k := by
    rw [hv k, norm_zero, hdelk k]
    exact mul_nonneg C.zeta_pos.le (pow_nonneg (div_nonneg zero_le_one C.tau_pos.le) k)
  v_mem_range_adjoint k := by rw [hv k]; exact Submodule.zero_mem _
  v_opt k v _ := by
    rw [hv k, hcT k, map_zero, zero_add, norm_zero]
    exact norm_nonneg _
  p_eq_lin k := by rw [hp k, hv k]
  p_norm k := by
    rw [hp k, norm_zero, hdelk k]
    exact pow_nonneg (div_nonneg zero_le_one C.tau_pos.le) k
  p_opt k p _ _ := by
    rw [hp k, hgT k, hW k]
    simp [inner_zero_right]
  nu_update k := ⟨0, by
    cases k with
    | zero => rw [pow_zero, one_mul, prevNu_zero, hnu, hnuk 0]
    | succ k => rw [pow_zero, one_mul, prevNu_succ, hnuk k, hnuk (k + 1)],
    by rw [predRed_eq_vpred_sub, vpred_apply, hp k, map_zero, zero_add, hcT k, sub_self,
        mul_zero, hgT k, hW k]; simp,
    fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
  step_update k := Or.inr ⟨by
    have hared : ared P (it.x k) (it.p k) (it.nu k) = 0 := by
      rw [ared_apply, hp k, add_zero, sub_self]
    have hpred : predRed P (it.W k) (it.x k) (it.p k) (it.nu k) = 0 := by
      rw [predRed_eq_vpred_sub, vpred_apply]
      simp [hp k, hcT k, hW k, hgT k]
    rw [relaxedRatio_apply, hared, hpred, hepsF, hepsC]
    simp only [mul_zero, add_zero, div_zero]; exact C.pi0_pos.le,
    by rw [hx (k + 1), hx k],
    by rw [hdelk (k + 1), hdelk k, pow_succ]; ring⟩

private lemma const_linear_smooth_f1 (P : NoisyEqualityProblem F1 F1) (c₀ : ℝ)
    (L : F1 →L[ℝ] F1) (hf : P.f = fun _ ↦ c₀) (hc : P.c = fun y ↦ L y) :
    HasSmoothProblem P 0 0 where
  Lf_nonneg := le_rfl
  Lc_nonneg := le_rfl
  f_diff := by rw [hf]; exact differentiable_const c₀
  c_diff := by rw [hc]; exact L.differentiable
  grad_lip := fun _ _ ↦ by simp [hf, gradient]
  jac_lip := fun u v ↦ by
    have hf' : ∀ y : F1, fderiv ℝ P.c y = L := fun y ↦ by rw [hc]; exact L.hasFDerivAt.fderiv
    rw [hf', hf', sub_self, norm_zero, zero_mul]

private lemma const_id_boundedIterates_f1 (P : NoisyEqualityProblem F1 F1)
    (it : ByrdOmojokunIterate F1) (Mc fMin : ℝ) (hMc : 0 ≤ Mc)
    (hA : ∀ k, P.ATilde (it.x k) = ContinuousLinearMap.id ℝ F1)
    (hW : ∀ k, it.W k = 0) (hc : ∀ k, ‖P.cTilde (it.x k)‖ ≤ Mc)
    (hf : ∀ k, fMin ≤ P.fTilde (it.x k)) :
    HasBoundedIterates P it 1 0 Mc fMin where
  MA_nonneg := zero_le_one
  MW_nonneg := le_rfl
  Mc_nonneg := hMc
  A_bound k := by rw [hA k]; exact ContinuousLinearMap.norm_id_le
  W_bound k := by rw [hW k, norm_zero]
  c_bound := hc
  f_bddBelow := hf

private lemma noiseless_const_f_boundedNoise_f1 (C : ByrdOmojokunConstants)
    (P : NoisyEqualityProblem F1 F1) (c₀ : ℝ) (hf : P.f = fun _ ↦ c₀)
    (hfT : P.fTilde = fun _ ↦ c₀) (hcT : P.cTilde = P.c) (hgT : ∀ x, P.gTilde x = 0)
    (hdeltaA : ∀ x, ‖P.deltaA x‖ ≤ C.epsA) :
    HasBoundedNoise C P where
  deltaF_bound x := by
    rw [NoisyEqualityProblem.deltaF_apply, hf, hfT, sub_self, abs_zero]
    exact C.epsF_nonneg
  deltaC_bound x := by
    rw [NoisyEqualityProblem.deltaC_apply, hcT, sub_self, norm_zero]
    exact C.epsC_nonneg
  deltaG_bound x := by
    rw [NoisyEqualityProblem.deltaG_apply, hgT x, hf]
    have hg0 : gradient (fun _ : F1 ↦ c₀) x = 0 := by simp [gradient]
    rw [hg0, sub_self, norm_zero]
    exact C.epsG_nonneg
  deltaA_bound := hdeltaA

/-- **Formalization Note 1 (`README.md#formalization-notes` §1, `Noisy_BO.tex` `\label{vprobtr}`,
eq. (10), L306)**: Minimizing `‖Ã v + c̃‖` over the strict open ball `‖v‖ < ζ Δ` fails to attain
its infimum (`1`) whenever `ζ Δ = 1`, `Ã = id`, `c̃ = 2`; the closed ball `‖v‖ ≤ ζ Δ` attains the
minimum at `v = -1`. -/
theorem counterexample_strict_normal_ball_no_min :
    ∃ (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (c : EuclideanSpace ℝ (Fin 1)) (r : ℝ), 0 < r ∧
      (∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ < r → r < ‖A v + c‖) ∧
      ∃ vStar : EuclideanSpace ℝ (Fin 1), ‖vStar‖ ≤ r ∧ ‖A vStar + c‖ = r := by
  refine ⟨ContinuousLinearMap.id ℝ F1, (2 : ℝ) • unitF1, 1, zero_lt_one, ?_, -unitF1, ?_, ?_⟩
  · intro v hv
    have htri := norm_sub_le (v + (2 : ℝ) • unitF1) v
    have h2 : ‖(2 : ℝ) • unitF1‖ = 2 := by
      rw [norm_smul, norm_unitF1, mul_one, Real.norm_of_nonneg (by norm_num)]
    rw [add_sub_cancel_left] at htri
    simp only [ContinuousLinearMap.coe_id', id_eq]
    linarith only [hv, htri, h2]
  · rw [norm_neg, norm_unitF1]
  · simp only [ContinuousLinearMap.coe_id', id_eq]
    rw [← neg_one_smul ℝ unitF1, ← add_smul, norm_smul, norm_unitF1]
    norm_num

/-- **Formalization Note 2 (`README.md#formalization-notes` §2, `Noisy_BO.tex` Algorithm 1,
L392)**: Using non-strict `≤` in the penalty update guard `pred_k ≤ π₁ ν_k vpred_k` prevents loop
termination at a stationary iterate with `pred_k = 0` and `vpred_k = 0`, even on a `2D → 1D` problem
satisfying all other fields of `IsByrdOmojokunRun` and Assumptions 1–5 (with
`HasBoundedGradIterates`), whereas strict `<` exits immediately at `m = 0`. -/
theorem counterexample_penalty_loop_nontermination (C : ByrdOmojokunConstants) :
    ∃ (P : NoisyEqualityProblem (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)))
      (it : ByrdOmojokunIterate (EuclideanSpace ℝ (Fin 2)))
      (Z ZTilde : EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2))),
      IsByrdOmojokunRun C P it ∧
      HasSmoothProblem P 0 0 ∧
      HasBoundedIterates P it 1 1 0 0 ∧
      HasBoundedGradIterates P it 0 ∧
      HasBoundedNoise C P ∧
      HasFullRankJacobian P it 1 1 ∧
      HasNullSpaceBasisBound P Z ZTilde 0 ∧
      (∀ m : ℕ, predRed P (it.W 0) (it.x 0) (it.p 0) (C.tau ^ m * C.nuInit) ≤
        C.pi1 * (C.tau ^ m * C.nuInit) * vpred P (it.x 0) (it.p 0)) ∧
      ¬ (predRed P (it.W 0) (it.x 0) (it.p 0) (C.tau ^ 0 * C.nuInit) <
        C.pi1 * (C.tau ^ 0 * C.nuInit) * vpred P (it.x 0) (it.p 0)) := by
  let P : NoisyEqualityProblem E2 F1 := {
    f := fun _ ↦ 0
    c := witnessProj0
    fTilde := fun _ ↦ 0
    cTilde := witnessProj0
    gTilde := fun _ ↦ 0
    ATilde := fun _ ↦ witnessProj0 }
  let it : ByrdOmojokunIterate E2 := {
    x := fun _ ↦ 0
    W := fun _ ↦ ContinuousLinearMap.id ℝ E2
    v := fun _ ↦ 0
    p := fun _ ↦ 0
    nu := fun _ ↦ C.nuInit
    delta := fun k ↦
      if 0 < C.epsF + C.nuInit * C.epsC then C.tau ^ k * C.delta0 else C.delta0 / C.tau ^ k }
  have hc_fderiv : ∀ y : E2, fderiv ℝ P.c y = witnessProj0 :=
    fun _ ↦ witnessProj0.hasFDerivAt.fderiv
  have hdelta_pos : ∀ k : ℕ, 0 < it.delta k := fun k ↦ by
    dsimp only [it]; split_ifs
    · exact mul_pos (pow_pos C.tau_pos k) C.delta0_pos
    · exact div_pos C.delta0_pos (pow_pos C.tau_pos k)
  have hrun : IsByrdOmojokunRun C P it := {
    delta_init := by dsimp only [it]; split_ifs <;> simp
    W_symm := fun _ _ _ ↦ rfl
    v_norm := fun k ↦ by
      simp only [it, norm_zero]; exact mul_nonneg C.zeta_pos.le (hdelta_pos k).le
    v_mem_range_adjoint := fun _ ↦ Submodule.zero_mem _
    v_opt := fun _ _ _ ↦ by simp [it, P]
    p_eq_lin := fun _ ↦ rfl
    p_norm := fun k ↦ by simp only [it, norm_zero]; exact (hdelta_pos k).le
    p_opt := fun _ p _ _ ↦ by
      simp only [it, P, ContinuousLinearMap.coe_id', id_eq, inner_zero_right, mul_zero, zero_add]
      exact mul_nonneg (by norm_num) (real_inner_self_nonneg (x := p))
    nu_update := fun k ↦ ⟨0, by cases k <;> simp [it], by
      rw [predRed_eq_vpred_sub, vpred_apply]; simp [it, P, witnessProj0],
      fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    step_update := fun k ↦ by
      have hared : ared P (it.x k) (it.p k) (it.nu k) = 0 := by
        rw [ared_apply]; simp [it]
      have hpred : predRed P (it.W k) (it.x k) (it.p k) (it.nu k) = 0 := by
        rw [predRed_eq_vpred_sub, vpred_apply]; simp [it, P, witnessProj0]
      by_cases hpos : 0 < C.epsF + C.nuInit * C.epsC
      · left
        refine ⟨?_, by simp [it], ?_⟩
        · rw [relaxedRatio_apply, hared, hpred, zero_add]
          have hnu : it.nu k = C.nuInit := rfl
          have hne : C.xi * (C.epsF + C.nuInit * C.epsC) ≠ 0 :=
            (mul_pos C.xi_pos hpos).ne'
          rw [hnu, div_self hne]
          exact C.pi0_lt_one
        · dsimp only [it]; simp only [hpos, ↓reduceIte, pow_succ']; ring
      · right
        have h0 : C.epsF + C.nuInit * C.epsC = 0 := by
          linarith only [not_lt.mp hpos, C.epsF_nonneg,
            mul_nonneg C.nuInit_pos.le C.epsC_nonneg]
        refine ⟨?_, rfl, ?_⟩
        · rw [relaxedRatio_apply, hared, hpred, show it.nu k = C.nuInit from rfl, h0]
          simp only [mul_zero, add_zero, div_zero]
          exact C.pi0_pos.le
        · dsimp only [it]; simp only [hpos, ↓reduceIte, pow_succ', div_div, mul_comm C.tau] }
  have hsmooth : HasSmoothProblem P 0 0 := {
    Lf_nonneg := le_rfl
    Lc_nonneg := le_rfl
    f_diff := differentiable_const 0
    c_diff := witnessProj0.differentiable
    grad_lip := fun _ _ ↦ by simp [P, gradient]
    jac_lip := fun u v ↦ by rw [hc_fderiv u, hc_fderiv v, sub_self, norm_zero, zero_mul] }
  have hbdd : HasBoundedIterates P it 1 1 0 0 := {
    MA_nonneg := zero_le_one
    MW_nonneg := zero_le_one
    Mc_nonneg := le_rfl
    A_bound := fun _ ↦ norm_witnessProj0_le_one
    W_bound := fun _ ↦ ContinuousLinearMap.norm_id_le
    c_bound := fun _ ↦ by simp [it, P, witnessProj0]
    f_bddBelow := fun _ ↦ by simp [P] }
  have hgrad : HasBoundedGradIterates P it 0 := {
    Mg_nonneg := le_rfl
    g_bound := fun _ ↦ by simp [P] }
  have hnoise : HasBoundedNoise C P := {
    deltaF_bound := fun _ ↦ by
      rw [NoisyEqualityProblem.deltaF_apply]
      change |(0 : ℝ) - 0| ≤ C.epsF
      rw [sub_self, abs_zero]; exact C.epsF_nonneg
    deltaC_bound := fun _ ↦ by
      rw [NoisyEqualityProblem.deltaC_apply]
      change ‖witnessProj0 _ - witnessProj0 _‖ ≤ C.epsC
      rw [sub_self, norm_zero]; exact C.epsC_nonneg
    deltaG_bound := fun x ↦ by
      have hg0 : gradient P.f x = 0 := by simp [P, gradient]
      rw [NoisyEqualityProblem.deltaG_apply, hg0]
      change ‖(0 : E2) - 0‖ ≤ C.epsG
      rw [sub_self, norm_zero]; exact C.epsG_nonneg
    deltaA_bound := fun x ↦ by
      rw [NoisyEqualityProblem.deltaA_apply, hc_fderiv]
      change ‖witnessProj0 - witnessProj0‖ ≤ C.epsA
      rw [sub_self, norm_zero]; exact C.epsA_nonneg }
  refine ⟨P, it, fun _ ↦ witnessInc1, fun _ ↦ witnessInc1, hrun, hsmooth, hbdd, hgrad, hnoise,
    witnessProj0_fullRank P it (fun _ ↦ rfl),
    witnessProj0_nullSpace P hc_fderiv (fun _ ↦ rfl), ?_, ?_⟩
  · intro m; rw [predRed_eq_vpred_sub, vpred_apply]; simp [it, P, witnessProj0]
  · rw [predRed_eq_vpred_sub, vpred_apply]; simp [it, P, witnessProj0]

/-- **Formalization Note 3 (`README.md#formalization-notes` §3, `Noisy_BO.tex` Assumption 2,
L420–423 vs L1498)**: Even on a full `2D → 1D` `IsByrdOmojokunRun` satisfying Assumptions 1, 2
(`HasBoundedIterates`), 3, 4, and 5, both `{‖g̃(x_k)‖}` and `{‖∇ f(x_k)‖}` can be unbounded above.
-/
theorem counterexample_smooth_bddBelow_unbounded_grad :
    ∃ (C : ByrdOmojokunConstants)
      (P : NoisyEqualityProblem (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)))
      (it : ByrdOmojokunIterate (EuclideanSpace ℝ (Fin 2)))
      (Z ZTilde : EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2))),
      IsByrdOmojokunRun C P it ∧
      HasSmoothProblem P 1 0 ∧
      HasBoundedIterates P it 1 1 0 0 ∧
      HasBoundedNoise C P ∧
      HasFullRankJacobian P it 1 1 ∧
      HasNullSpaceBasisBound P Z ZTilde 0 ∧
      (∀ Mg : ℝ, ∃ k, Mg < ‖P.gTilde (it.x k)‖) ∧
      (∀ Mg : ℝ, ∃ k, Mg < ‖gradient P.f (it.x k)‖) := by
  let C : ByrdOmojokunConstants := {
    pi1 := 1 / 2, pi0 := 1 / 4, zeta := 1 / 2, tau := 2, nuInit := 1, delta0 := 1,
    epsF := 1, epsC := 0, epsG := 1, epsA := 0,
    pi1_pos := by norm_num, pi1_lt_one := by norm_num,
    pi0_pos := by norm_num, pi0_lt_one := by norm_num,
    zeta_pos := by norm_num, zeta_lt_one := by norm_num,
    tau_gt_one := by norm_num, nuInit_pos := zero_lt_one, delta0_pos := zero_lt_one,
    epsF_nonneg := zero_le_one, epsC_nonneg := le_rfl, epsG_nonneg := zero_le_one,
    epsA_nonneg := le_rfl }
  let gradF : E2 → E2 := fun x ↦ WithLp.toLp 2 ![x 1, x 0]
  let P : NoisyEqualityProblem E2 F1 := {
    f := fun x ↦ x 0 * x 1
    c := fun x ↦ witnessProj0 x
    fTilde := fun x ↦ x 0 * x 1
    cTilde := fun x ↦ witnessProj0 x
    gTilde := fun x ↦ WithLp.toLp 2 ![x 1, x 0 - 1]
    ATilde := fun _ ↦ witnessProj0 }
  let it : ByrdOmojokunIterate E2 := {
    x := fun k ↦ WithLp.toLp 2 ![0, (k : ℝ)]
    W := fun _ ↦ ContinuousLinearMap.id ℝ E2
    v := fun _ ↦ 0
    p := fun _ ↦ WithLp.toLp 2 ![0, (1 : ℝ)]
    nu := fun _ ↦ 1
    delta := fun k ↦ 2 ^ k }
  have hgrad : ∀ x : E2, HasGradientAt P.f (gradF x) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
    have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
    have hmul := hp0.mul hp1
    have hfn : (fun z : E2 ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z *
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z) = P.f := rfl
    have heq : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x) •
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : E2 →L[ℝ] ℝ) +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x) •
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E2 →L[ℝ] ℝ) =
        (InnerProductSpace.toDual ℝ E2 (gradF x) : E2 →L[ℝ] ℝ) := by
      ext v
      rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp [gradF, dotProduct, Fin.sum_univ_two]; ring
    exact hfn ▸ heq ▸ hmul
  have hg_eq : ∀ x : E2, gradient P.f x = gradF x := fun x ↦ (hgrad x).gradient
  have hc_fderiv : ∀ x : E2, fderiv ℝ P.c x = witnessProj0 :=
    fun _ ↦ witnessProj0.hasFDerivAt.fderiv
  have hcT_it : ∀ k : ℕ, P.cTilde (it.x k) = 0 := fun k ↦ by
    ext i; fin_cases i; change witnessProj0 (WithLp.toLp 2 ![0, (k : ℝ)]) 0 = 0
    rw [witnessProj0_apply]; simp
  have hfT_it : ∀ k : ℕ, P.fTilde (it.x k) = 0 := fun k ↦ by
    change (it.x k) 0 * (it.x k) 1 = 0
    have hx0 : (it.x k) 0 = 0 := rfl
    rw [hx0, zero_mul]
  have hp_norm1 : ‖(WithLp.toLp 2 ![0, (1 : ℝ)] : E2)‖ = 1 := by
    have hsq : ‖(WithLp.toLp 2 ![0, (1 : ℝ)] : E2)‖ ^ 2 = (1 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hxi : C.xi = 8 / 3 := by
    rw [ByrdOmojokunConstants.xi_def]; simp only [C]; norm_num
  have hrun : IsByrdOmojokunRun C P it := {
    delta_init := by simp [it, C]
    W_symm := fun _ _ _ ↦ rfl
    v_norm := fun k ↦ by
      simp only [it, C, norm_zero]; exact mul_nonneg (by norm_num) (by positivity)
    v_mem_range_adjoint := fun _ ↦ Submodule.zero_mem _
    v_opt := fun k _ _ ↦ by
      rw [hcT_it k]; simp only [it, map_zero, zero_add, norm_zero]; exact norm_nonneg _
    p_eq_lin := fun _ ↦ by
      ext i; fin_cases i; simp [it, P, witnessProj0_apply]
    p_norm := fun k ↦ by
      change ‖(WithLp.toLp 2 ![0, (1 : ℝ)] : E2)‖ ≤ (2 : ℝ) ^ k
      rw [hp_norm1]
      exact one_le_pow₀ (by norm_num)
    p_opt := fun k p hp _ ↦ by
      simp only [it, P] at hp ⊢
      have hp0 : p 0 = 0 := by
        have h0 := congr_arg (fun y : F1 ↦ y 0) hp
        simpa [witnessProj0_apply] using h0
      have hin1 : inner ℝ (WithLp.toLp 2 ![0, (1 : ℝ)] : E2)
          (WithLp.toLp 2 ![(k : ℝ), 0 - 1] : E2) = -1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_two]
      have hin2 : inner ℝ (WithLp.toLp 2 ![0, (1 : ℝ)] : E2)
          (WithLp.toLp 2 ![0, (1 : ℝ)] : E2) = 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_two]
      have hinp : inner ℝ p (WithLp.toLp 2 ![(k : ℝ), 0 - 1] : E2) = -p 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_two, hp0]
      have hinpp : inner ℝ p p = p 1 ^ 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_two, hp0]; ring
      change inner ℝ (WithLp.toLp 2 ![0, (1 : ℝ)] : E2)
          (WithLp.toLp 2 ![(k : ℝ), 0 - 1] : E2) +
          (1 / 2 : ℝ) * inner ℝ (WithLp.toLp 2 ![0, (1 : ℝ)] : E2)
            (WithLp.toLp 2 ![0, (1 : ℝ)] : E2) ≤
        inner ℝ p (WithLp.toLp 2 ![(k : ℝ), 0 - 1] : E2) + (1 / 2 : ℝ) * inner ℝ p p
      rw [hin1, hin2, hinp, hinpp]
      nlinarith [sq_nonneg (p 1 - 1)]
    nu_update := fun k ↦ ⟨0, by cases k <;> simp [it, C], by
      have hvp : vpred P (it.x k) (it.p k) = 0 := by
        rw [vpred_apply, hcT_it k]
        have hpA : P.ATilde (it.x k) (it.p k) = 0 := by
          ext i; fin_cases i; simp [it, P, witnessProj0_apply]
        rw [hpA, zero_add, norm_zero, sub_zero]
      simp only [predRed_eq_vpred_sub, hvp, mul_zero, add_zero]
      have hin1 : inner ℝ (WithLp.toLp 2 ![0, (1 : ℝ)] : E2) (P.gTilde (it.x k)) = -1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [it, P, dotProduct, Fin.sum_univ_two]
      have hin2 : inner ℝ (WithLp.toLp 2 ![0, (1 : ℝ)] : E2) (it.W k (it.p k)) = 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [it, dotProduct, Fin.sum_univ_two]
      change 0 ≤ -inner ℝ (WithLp.toLp 2 ![0, (1 : ℝ)] : E2) (P.gTilde (it.x k)) -
        (1 / 2 : ℝ) * inner ℝ (WithLp.toLp 2 ![0, (1 : ℝ)] : E2) (it.W k (it.p k))
      rw [hin1, hin2]; norm_num,
      fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    step_update := fun k ↦ by
      left
      have hxp : it.x k + it.p k = it.x (k + 1) := by
        ext i; fin_cases i
        · simp [it]
        · simp [it]
      have hared : ared P (it.x k) (it.p k) (it.nu k) = 0 := by
        rw [ared_apply, hxp, noisyMeritPhi_apply, noisyMeritPhi_apply, hfT_it k, hfT_it (k + 1),
          hcT_it k, hcT_it (k + 1)]
        simp
      have hpred : predRed P (it.W k) (it.x k) (it.p k) (it.nu k) = 1 / 2 := by
        have hvp : vpred P (it.x k) (it.p k) = 0 := by
          rw [vpred_apply, hcT_it k]
          have hpA : P.ATilde (it.x k) (it.p k) = 0 := by
            ext i; fin_cases i; simp [it, P, witnessProj0_apply]
          rw [hpA, zero_add, norm_zero, sub_zero]
        rw [predRed_eq_vpred_sub, hvp, mul_zero, add_zero]
        have hin1 : inner ℝ (WithLp.toLp 2 ![0, (1 : ℝ)] : E2) (P.gTilde (it.x k)) = -1 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [it, P, dotProduct, Fin.sum_univ_two]
        have hin2 : inner ℝ (WithLp.toLp 2 ![0, (1 : ℝ)] : E2) (it.W k (it.p k)) = 1 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [it, dotProduct, Fin.sum_univ_two]
        change -inner ℝ (WithLp.toLp 2 ![0, (1 : ℝ)] : E2) (P.gTilde (it.x k)) -
          (1 / 2 : ℝ) * inner ℝ (WithLp.toLp 2 ![0, (1 : ℝ)] : E2) (it.W k (it.p k)) = 1 / 2
        rw [hin1, hin2]; norm_num
      refine ⟨?_, hxp.symm, by dsimp only [it, C]; rw [pow_succ']⟩
      rw [relaxedRatio_apply, hared, hpred, hxi]
      dsimp only [it, C]; norm_num }
  have hsmooth : HasSmoothProblem P 1 0 := {
    Lf_nonneg := zero_le_one
    Lc_nonneg := le_rfl
    f_diff := fun x ↦ (hgrad x).differentiableAt
    c_diff := fun _ ↦ witnessProj0.differentiableAt
    grad_lip := fun u v ↦ by
      rw [hg_eq, hg_eq, one_mul]
      have hsq : ‖gradF u - gradF v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, PiLp.sub_apply, gradF, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
        ring_nf; rfl
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    jac_lip := fun u v ↦ by rw [hc_fderiv, hc_fderiv, sub_self, norm_zero, zero_mul] }
  have hbdd : HasBoundedIterates P it 1 1 0 0 := {
    MA_nonneg := zero_le_one
    MW_nonneg := zero_le_one
    Mc_nonneg := le_rfl
    A_bound := fun _ ↦ norm_witnessProj0_le_one
    W_bound := fun _ ↦ ContinuousLinearMap.norm_id_le
    c_bound := fun k ↦ by rw [hcT_it k, norm_zero]
    f_bddBelow := fun k ↦ by rw [hfT_it k] }
  have hnoise : HasBoundedNoise C P := {
    deltaF_bound := fun _ ↦ by simp [NoisyEqualityProblem.deltaF_apply, P, C]
    deltaC_bound := fun _ ↦ by simp [NoisyEqualityProblem.deltaC_apply, P, C]
    deltaG_bound := fun x ↦ by
      rw [NoisyEqualityProblem.deltaG_apply, hg_eq]
      have hsq : ‖P.gTilde x - gradF x‖ ^ 2 = (1 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [P, gradF, Fin.sum_univ_two]
      have hn : ‖P.gTilde x - gradF x‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
      exact hn.le
    deltaA_bound := fun x ↦ by
      rw [NoisyEqualityProblem.deltaA_apply, hc_fderiv]; simp [P, C] }
  refine ⟨C, P, it, fun _ ↦ witnessInc1, fun _ ↦ witnessInc1, hrun, hsmooth, hbdd, hnoise,
    witnessProj0_fullRank P it (fun _ ↦ rfl),
    witnessProj0_nullSpace P hc_fderiv (fun _ ↦ rfl), ?_, ?_⟩
  · intro Mg
    obtain ⟨k, hk⟩ := exists_nat_gt Mg
    refine ⟨k, ?_⟩
    have hsq : ((k : ℝ)) ^ 2 ≤ ‖P.gTilde (it.x k)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [P, it, Fin.sum_univ_two]
    have hle := (sq_le_sq₀ (Nat.cast_nonneg k) (norm_nonneg _)).mp hsq
    linarith only [hk, hle]
  · intro Mg
    obtain ⟨k, hk⟩ := exists_nat_gt Mg
    refine ⟨k, ?_⟩
    have hsq : ‖gradient P.f (it.x k)‖ ^ 2 = ((k : ℝ)) ^ 2 := by
      rw [hg_eq, EuclideanSpace.norm_sq_eq]
      simp [it, gradF, Fin.sum_univ_two]
    have heq := (sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg k)).mp hsq
    linarith only [hk, heq]

/-- **Formalization Note 5 (`README.md#formalization-notes` §5, `Noisy_BO.tex` Propositions 2 and 4,
L1006–1008 & L2038–2040)**: `‖(D c(x_{k₁}))^* c(x_{k₁})‖` and `E_{Ac}^I` do not upper-bound
`‖D c(x_{k₁})‖` or `‖c(x_k)‖ - ‖c(x_{k₁})‖`. In a full-rank `IsByrdOmojokunRun` with
`c(x_{k₁}) = 0` (`‖A^* c‖ = 0`) and `E_{Ac}^I = 1/100`, a unit step `d` increases `‖c‖` by
`1 > (1/100) · ‖d‖ > 0 · ‖d‖`. -/
theorem counterexample_prop2_Ac_norm_vs_jac_norm :
    ∃ (C : ByrdOmojokunConstants)
      (P : NoisyEqualityProblem (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (it : ByrdOmojokunIterate (EuclideanSpace ℝ (Fin 1))),
      IsByrdOmojokunRun C P it ∧
      HasSmoothProblem P 0 0 ∧
      HasBoundedIterates P it 1 0 0 0 ∧
      HasBoundedNoise C P ∧
      HasFullRankJacobian P it 1 1 ∧
      ‖(fderiv ℝ P.c (it.x 0)).adjoint (P.c (it.x 0))‖ = 0 ∧
      feasRegionIBound C 0 0 0 1 0 (it.nu 0) (it.nu 0) (1 / 100) = 1 / 100 ∧
      ∃ d : EuclideanSpace ℝ (Fin 1), ‖d‖ = 1 ∧
        feasRegionIBound C 0 0 0 1 0 (it.nu 0) (it.nu 0) (1 / 100) * ‖d‖ <
          ‖P.c (it.x 0 + d)‖ - ‖P.c (it.x 0)‖ := by
  let C : ByrdOmojokunConstants := {
    pi1 := 1 / 2, pi0 := 1 / 4, zeta := 1 / 2, tau := 2, nuInit := 1, delta0 := 1,
    epsF := 0, epsC := 0, epsG := 0, epsA := 0,
    pi1_pos := by norm_num, pi1_lt_one := by norm_num,
    pi0_pos := by norm_num, pi0_lt_one := by norm_num,
    zeta_pos := by norm_num, zeta_lt_one := by norm_num,
    tau_gt_one := by norm_num, nuInit_pos := zero_lt_one, delta0_pos := zero_lt_one,
    epsF_nonneg := le_rfl, epsC_nonneg := le_rfl, epsG_nonneg := le_rfl, epsA_nonneg := le_rfl }
  let P : NoisyEqualityProblem F1 F1 := {
    f := fun _ ↦ 0, c := fun y ↦ y, fTilde := fun _ ↦ 0, cTilde := fun y ↦ y,
    gTilde := fun _ ↦ 0, ATilde := fun _ ↦ ContinuousLinearMap.id ℝ F1 }
  let it : ByrdOmojokunIterate F1 := {
    x := fun _ ↦ 0, W := fun _ ↦ 0, v := fun _ ↦ 0, p := fun _ ↦ 0,
    nu := fun _ ↦ 1, delta := fun k ↦ (1 / 2 : ℝ) ^ k }
  have hc_id : ∀ y : F1, fderiv ℝ P.c y = ContinuousLinearMap.id ℝ F1 :=
    fun y ↦ (hasFDerivAt_id y).fderiv
  have hrun := zero_id_run_of_epsF_zero C rfl rfl rfl rfl P it (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ by dsimp only [C, it])
  have hsmooth := const_linear_smooth_f1 P 0 (ContinuousLinearMap.id ℝ F1) rfl rfl
  have hbdd := const_id_boundedIterates_f1 P it 0 0 le_rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ by simp [it, P]) (fun _ ↦ by simp [P])
  have hnoise := noiseless_const_f_boundedNoise_f1 C P 0 rfl rfl rfl (fun _ ↦ rfl)
    (fun x ↦ by rw [NoisyEqualityProblem.deltaA_apply, hc_id]; simp [P, C])
  have hfull := id_fullRank_f1 P it (fun _ ↦ rfl)
  have hE1 : feasRegionIBound C 0 0 0 1 0 (it.nu 0) (it.nu 0) (1 / 100) = 1 / 100 := by
    rw [feasRegionIBound_def, feasGamma_def, feasErrorLevel_def, noiseErrorSum_def]
    dsimp only [C, it]
    norm_num
  refine ⟨C, P, it, hrun, hsmooth, hbdd, hnoise, hfull, by simp [it, P], hE1, unitF1, norm_unitF1,
    ?_⟩
  rw [hE1, norm_unitF1, mul_one]
  simp [it, P, norm_unitF1]
  norm_num

/-- **Formalization Note 4 (`README.md#formalization-notes` §4, `Noisy_BO.tex` Observation 1,
L780–785)**: Even under a full `IsByrdOmojokunRun` satisfying Assumptions 1–4, without shifting `f̃`
to be nonnegative, `0 < ν_b ≤ ν_a` fails to imply `Φ̃(x_0, ν_a) ≤ Φ̃(x_0, ν_b)` when `{f̃(x_k)}` is
bounded below by `-1`. -/
theorem counterexample_rescaledMerit_mono_of_neg :
    ∃ (C : ByrdOmojokunConstants)
      (P : NoisyEqualityProblem (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (it : ByrdOmojokunIterate (EuclideanSpace ℝ (Fin 1)))
      (nuA nuB : ℝ),
      IsByrdOmojokunRun C P it ∧
      HasSmoothProblem P 0 0 ∧
      HasBoundedIterates P it 1 0 0 (-1) ∧
      HasBoundedNoise C P ∧
      HasFullRankJacobian P it 1 1 ∧
      0 < nuB ∧ nuB ≤ nuA ∧ (∀ z, -1 ≤ P.fTilde z) ∧
      noisyRescaledMeritPhi P (it.x 0) nuB < noisyRescaledMeritPhi P (it.x 0) nuA := by
  let C : ByrdOmojokunConstants := {
    pi1 := 1 / 2, pi0 := 1 / 4, zeta := 1 / 2, tau := 2, nuInit := 1, delta0 := 1,
    epsF := 0, epsC := 0, epsG := 0, epsA := 0,
    pi1_pos := by norm_num, pi1_lt_one := by norm_num,
    pi0_pos := by norm_num, pi0_lt_one := by norm_num,
    zeta_pos := by norm_num, zeta_lt_one := by norm_num,
    tau_gt_one := by norm_num, nuInit_pos := zero_lt_one, delta0_pos := zero_lt_one,
    epsF_nonneg := le_rfl, epsC_nonneg := le_rfl, epsG_nonneg := le_rfl, epsA_nonneg := le_rfl }
  let P : NoisyEqualityProblem F1 F1 := {
    f := fun _ ↦ -1, c := fun y ↦ y, fTilde := fun _ ↦ -1, cTilde := fun y ↦ y,
    gTilde := fun _ ↦ 0, ATilde := fun _ ↦ ContinuousLinearMap.id ℝ F1 }
  let it : ByrdOmojokunIterate F1 := {
    x := fun _ ↦ 0, W := fun _ ↦ 0, v := fun _ ↦ 0, p := fun _ ↦ 0,
    nu := fun _ ↦ 1, delta := fun k ↦ (1 / 2 : ℝ) ^ k }
  have hc_id : ∀ y : F1, fderiv ℝ P.c y = ContinuousLinearMap.id ℝ F1 :=
    fun y ↦ (hasFDerivAt_id y).fderiv
  have hrun := zero_id_run_of_epsF_zero C rfl rfl rfl rfl P it (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ by dsimp only [C, it])
  have hsmooth := const_linear_smooth_f1 P (-1) (ContinuousLinearMap.id ℝ F1) rfl rfl
  have hbdd := const_id_boundedIterates_f1 P it 0 (-1) le_rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ by simp [it, P]) (fun _ ↦ by simp [P])
  have hnoise := noiseless_const_f_boundedNoise_f1 C P (-1) rfl rfl rfl (fun _ ↦ rfl)
    (fun x ↦ by rw [NoisyEqualityProblem.deltaA_apply, hc_id]; simp [P, C])
  refine ⟨C, P, it, 2, 1, hrun, hsmooth, hbdd, hnoise, id_fullRank_f1 P it (fun _ ↦ rfl),
    zero_lt_one, by norm_num, fun _ ↦ by simp [P], ?_⟩
  rw [noisyRescaledMeritPhi_apply, noisyRescaledMeritPhi_apply]
  simp [it, P]; norm_num

/-- **Formalization Note 6 (`README.md#formalization-notes` §6, `Noisy_BO.tex` Corollary 2,
L1114–1128)**: In a full-rank `IsByrdOmojokunRun` satisfying Assumptions 1–4 (`σ_min = 1`,
`ε_c = 0`, `μ = 1/100`), every iterate `x_k` lies in `C_{Ac}^I(0)`, yet `x_0` violates both the
claimed intermediate inequality `‖Ã_0^* c̃_0‖ < E_v(0) + γ_0` (L1124) and the unaugmented
feasibility bound `‖c(x_0)‖ ≤ (E_v(0) + γ_0)/σ_min + ε_c` (L1117). -/
theorem counterexample_cor2_membership_not_imply_noisy_lt :
    ∃ (C : ByrdOmojokunConstants)
      (P : NoisyEqualityProblem (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (it : ByrdOmojokunIterate (EuclideanSpace ℝ (Fin 1))),
      IsByrdOmojokunRun C P it ∧
      HasSmoothProblem P 0 0 ∧
      HasBoundedIterates P it 1 0 1 0 ∧
      HasBoundedNoise C P ∧
      HasFullRankJacobian P it 1 1 ∧
      (∀ k, it.x k ∈ criticalRegionAcI C P 0 0 0 1 1 (it.nu 0) (it.nu 0) (1 / 100)) ∧
      feasErrorLevel C 1 (it.nu 0) +
          feasGamma C 0 0 0 1 1 (it.nu 0) (it.nu 0) (1 / 100) <
        ‖(P.ATilde (it.x 0)).adjoint (P.cTilde (it.x 0))‖ ∧
      (feasErrorLevel C 1 (it.nu 0) +
          feasGamma C 0 0 0 1 1 (it.nu 0) (it.nu 0) (1 / 100)) / 1 + C.epsC <
        ‖P.c (it.x 0)‖ := by
  let C : ByrdOmojokunConstants := {
    pi1 := 3 / 4, pi0 := 1 / 4, zeta := 3 / 4, tau := 2, nuInit := 1, delta0 := 2,
    epsF := 0, epsC := 0, epsG := 0, epsA := 1 / 5,
    pi1_pos := by norm_num, pi1_lt_one := by norm_num,
    pi0_pos := by norm_num, pi0_lt_one := by norm_num,
    zeta_pos := by norm_num, zeta_lt_one := by norm_num,
    tau_gt_one := by norm_num, nuInit_pos := zero_lt_one, delta0_pos := by norm_num,
    epsF_nonneg := le_rfl, epsC_nonneg := le_rfl, epsG_nonneg := le_rfl,
    epsA_nonneg := by norm_num }
  let P : NoisyEqualityProblem F1 F1 := {
    f := fun _ ↦ 0
    c := fun y ↦ (4 / 5 : ℝ) • y
    fTilde := fun _ ↦ 0
    cTilde := fun y ↦ (4 / 5 : ℝ) • y
    gTilde := fun _ ↦ 0
    ATilde := fun _ ↦ ContinuousLinearMap.id ℝ F1 }
  let it : ByrdOmojokunIterate F1 := {
    x := fun k ↦ ((5 / 4 : ℝ) * (1 / 5 : ℝ) ^ k) • unitF1
    W := fun _ ↦ 0
    v := fun k ↦ -((1 / 5 : ℝ) ^ k • unitF1)
    p := fun k ↦ -((1 / 5 : ℝ) ^ k • unitF1)
    nu := fun _ ↦ 1
    delta := fun k ↦ 2 ^ (k + 1) }
  have hcT_it : ∀ k, P.cTilde (it.x k) = ((1 / 5 : ℝ) ^ k) • unitF1 := fun k ↦ by
    simp only [P, it, smul_smul]; ring_nf
  have hnorm_cT : ∀ k, ‖P.cTilde (it.x k)‖ = (1 / 5 : ℝ) ^ k := fun k ↦ by
    rw [hcT_it k, norm_smul, norm_unitF1, mul_one, Real.norm_of_nonneg (by positivity)]
  have hpow_le : ∀ k : ℕ, (1 / 5 : ℝ) ^ k ≤ 1 := fun k ↦
    pow_le_one₀ (by norm_num) (by norm_num)
  have hpow_pos : ∀ k : ℕ, (0 : ℝ) < (1 / 5 : ℝ) ^ k := fun k ↦ by positivity
  have hdel_ge : ∀ k : ℕ, (2 : ℝ) ≤ it.delta k := fun k ↦ by
    dsimp only [it]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 1 k)
  have hrun : IsByrdOmojokunRun C P it := {
    delta_init := by simp [it, C]
    W_symm := fun _ _ _ ↦ by simp [it]
    v_norm := fun k ↦ by
      have h1 : ‖it.v k‖ = (1 / 5 : ℝ) ^ k := by
        dsimp only [it]
        rw [norm_neg, norm_smul, norm_unitF1, mul_one, Real.norm_of_nonneg (hpow_pos k).le]
      rw [h1]
      exact (hpow_le k).trans (by dsimp only [C]; linarith only [hdel_ge k])
    v_mem_range_adjoint := fun k ↦ ⟨it.v k, by
      dsimp only [P]; rw [ContinuousLinearMap.adjoint_id]; rfl⟩
    v_opt := fun k _ _ ↦ by
      have hz : P.ATilde (it.x k) (it.v k) + P.cTilde (it.x k) = 0 := by
        rw [hcT_it k]; dsimp only [P, it]; rw [ContinuousLinearMap.id_apply, neg_add_cancel]
      rw [hz, norm_zero]
      exact norm_nonneg _
    p_eq_lin := fun _ ↦ rfl
    p_norm := fun k ↦ by
      have h1 : ‖it.p k‖ = (1 / 5 : ℝ) ^ k := by
        dsimp only [it]
        rw [norm_neg, norm_smul, norm_unitF1, mul_one, Real.norm_of_nonneg (hpow_pos k).le]
      rw [h1]
      exact (hpow_le k).trans (by linarith only [hdel_ge k])
    p_opt := fun _ _ _ _ ↦ by simp [P, it]
    nu_update := fun k ↦ ⟨0, by cases k <;> simp [it, C], by
      have hvp : vpred P (it.x k) (it.p k) = (1 / 5 : ℝ) ^ k := by
        rw [vpred_apply, hnorm_cT k]
        have hz : P.ATilde (it.x k) (it.p k) + P.cTilde (it.x k) = 0 := by
          rw [hcT_it k]; dsimp only [P, it]; rw [ContinuousLinearMap.id_apply, neg_add_cancel]
        rw [hz, norm_zero, sub_zero]
      rw [predRed_eq_vpred_sub, hvp]
      have hW0 : it.W k (it.p k) = 0 := rfl
      have hg0 : P.gTilde (it.x k) = 0 := rfl
      have hnu1 : it.nu k = 1 := rfl
      rw [hW0, hg0, hnu1, inner_zero_right, neg_zero, mul_zero, sub_zero, zero_add, one_mul]
      dsimp only [C]; linarith only [hpow_pos k], fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    step_update := fun k ↦ by
      left
      have hx_succ : it.x (k + 1) = it.x k + it.p k := by
        dsimp only [it]
        rw [← neg_one_smul ℝ ((1 / 5 : ℝ) ^ k • unitF1), smul_smul, ← add_smul]
        congr 1; rw [pow_succ]; ring
      have hvp : vpred P (it.x k) (it.p k) = (1 / 5 : ℝ) ^ k := by
        rw [vpred_apply, hnorm_cT k]
        have hz : P.ATilde (it.x k) (it.p k) + P.cTilde (it.x k) = 0 := by
          rw [hcT_it k]; dsimp only [P, it]; rw [ContinuousLinearMap.id_apply, neg_add_cancel]
        rw [hz, norm_zero, sub_zero]
      have hared : ared P (it.x k) (it.p k) (it.nu k) = (4 / 5 : ℝ) * (1 / 5 : ℝ) ^ k := by
        rw [ared_apply, ← hx_succ, noisyMeritPhi_apply, noisyMeritPhi_apply, hnorm_cT k,
          hnorm_cT (k + 1)]
        have hnu1 : it.nu k = 1 := rfl
        rw [hnu1, pow_succ]
        dsimp only [P]
        ring
      have hpred : predRed P (it.W k) (it.x k) (it.p k) (it.nu k) = (1 / 5 : ℝ) ^ k := by
        rw [predRed_eq_vpred_sub, hvp]
        have hW0 : it.W k (it.p k) = 0 := rfl
        have hg0 : P.gTilde (it.x k) = 0 := rfl
        have hnu1 : it.nu k = 1 := rfl
        rw [hW0, hg0, hnu1, inner_zero_right, neg_zero, mul_zero, sub_zero, zero_add, one_mul]
      refine ⟨?_, hx_succ, by dsimp only [it, C]; rw [pow_succ']⟩
      rw [relaxedRatio_apply, hared, hpred]
      have heps0 : C.xi * (C.epsF + it.nu k * C.epsC) = 0 := by dsimp only [C]; ring
      rw [heps0, add_zero, add_zero, mul_div_cancel_right₀ _ (hpow_pos k).ne']
      dsimp only [C]; norm_num }
  let Lc : F1 →L[ℝ] F1 := (4 / 5 : ℝ) • ContinuousLinearMap.id ℝ F1
  have hc_fderiv : ∀ y : F1, fderiv ℝ P.c y = Lc := fun y ↦ Lc.hasFDerivAt.fderiv
  have hsmooth := const_linear_smooth_f1 P 0 Lc rfl rfl
  have hbdd := const_id_boundedIterates_f1 P it 1 0 zero_le_one (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun k ↦ by rw [hnorm_cT k]; exact hpow_le k) (fun _ ↦ by simp [P])
  have hnoise := noiseless_const_f_boundedNoise_f1 C P 0 rfl rfl rfl (fun _ ↦ rfl) fun y ↦ by
    rw [NoisyEqualityProblem.deltaA_apply, hc_fderiv]
    dsimp only [P, Lc]
    have hsub : ContinuousLinearMap.id ℝ F1 - (4 / 5 : ℝ) • ContinuousLinearMap.id ℝ F1 =
        (1 / 5 : ℝ) • ContinuousLinearMap.id ℝ F1 := by ext v; simp; ring
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hle := mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := F1))
      (by norm_num : (0 : ℝ) ≤ 1 / 5)
    dsimp only [C]; linarith only [hle]
  have hev : feasErrorLevel C 1 (it.nu 0) = 128 / 135 := by
    rw [feasErrorLevel_def, ByrdOmojokunConstants.xi_def]
    dsimp only [C, it]; norm_num
  have hgam : feasGamma C 0 0 0 1 1 (it.nu 0) (it.nu 0) (1 / 100) = 1 / 100 := by
    rw [feasGamma_def, hev, noiseErrorSum_def]
    have h0 : C.epsF / it.nu 0 + C.epsC = 0 := by dsimp only [C, it]; norm_num
    rw [h0, mul_zero, zero_div, add_zero, Real.sqrt_sq (by norm_num)]
    norm_num
  have hE1_true : feasRegionIBound C 0 0 0 1 1 (it.nu 0) (it.nu 0) (1 / 100) = 3127 / 2700 := by
    rw [feasRegionIBound_def, hev, hgam]; dsimp only [C]; norm_num
  have hadj_c : Lc.adjoint = Lc := by
    apply ContinuousLinearMap.ext; intro y
    refine ext_inner_left ℝ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp [Lc, inner_smul_left, inner_smul_right]
  have hmem : ∀ k, it.x k ∈ criticalRegionAcI C P 0 0 0 1 1 (it.nu 0) (it.nu 0) (1 / 100) := by
    intro k
    rw [mem_criticalRegionAcI_iff, hE1_true, hc_fderiv, hadj_c]
    have hPc : P.c (it.x k) = (1 / 5 : ℝ) ^ k • unitF1 := hcT_it k
    rw [hPc]
    have hLc_app : Lc ((1 / 5 : ℝ) ^ k • unitF1) = ((4 / 5 : ℝ) * (1 / 5 : ℝ) ^ k) • unitF1 := by
      dsimp only [Lc]; rw [smul_apply, ContinuousLinearMap.id_apply, smul_smul, mul_comm]
    rw [hLc_app, norm_smul, norm_unitF1, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by norm_num) (hpow_pos k).le)]
    have := hpow_le k
    linarith only [this]
  have hAT0 : ‖(P.ATilde (it.x 0)).adjoint (P.cTilde (it.x 0))‖ = 1 := by
    rw [hcT_it 0]; dsimp only [P]
    rw [pow_zero, one_smul, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      norm_unitF1]
  have hc0 : ‖P.c (it.x 0)‖ = 1 := by
    change ‖P.cTilde (it.x 0)‖ = 1
    rw [hnorm_cT 0, pow_zero]
  refine ⟨C, P, it, hrun, hsmooth, hbdd, hnoise, id_fullRank_f1 P it (fun _ ↦ rfl), hmem, ?_, ?_⟩
  · rw [hev, hgam, hAT0]; norm_num
  · rw [hev, hgam, hc0]; dsimp only [C]; norm_num

end FeasibilityErrata

end Papers.arxiv_2411_02665
