module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxence Lamarque, Luke Bhan, Yuanyuan Shi,
   Miroslav Krstic, "Adaptive Neural-Operator Backstepping Control of a Benchmark Hyperbolic
   PDE", arXiv:2401.07862 (v1), https://arxiv.org/abs/2401.07862v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07862.LyapunovStability
public import Papers.arxiv_2401_07862.C1KernelDeepONet

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Adaptive DeepONet Stability (Theorem 4) and Exact Adaptive Control (Theorem 1)

Formalizes the main closed-loop stability theorems of Sections 2 and 4 in Lamarque–Bhan–Shi–Krstic
(`arXiv:2401.07862v1`) under standard Lean axioms:

1. **Theorem 4 (`lyapunov_adaptive_stability_of_deeponet`, `lyapunov_adaptive_stability`)**:
   positivity, decreasing $B$-dependence, and $c \to \infty$ asymptotics of `lyapunovEps0` and
   `lyapunovGamma0`, existence of a single-hidden-layer $C^1$-accurate `Real.tanh` DeepONet,
   parameter boundedness `|βhat| ≤ B`, $\varepsilon$-independent global stability
   `Γ(t) ≤ R * (exp (ρ * Γ(0)) - 1)`, and uniform/pointwise convergence `u(x, t) → 0`.
2. **Theorem 1 (`exact_adaptive_stability`)**: full-state exact adaptive backstepping stability
   without Lipschitz regularity on `β` or `βhat`.

## Main declarations

- `Papers.arxiv_2401_07862.lyapunov_adaptive_stability_of_deeponet`
- `Papers.arxiv_2401_07862.lyapunov_adaptive_stability`
- `Papers.arxiv_2401_07862.exact_adaptive_stability`

## Source correspondence

- Theorem 4 (`\label{thm-main}`, lines 412–478): `lyapunov_adaptive_stability_of_deeponet`,
  `lyapunov_adaptive_stability`.
- Theorem 1 (lines 202–249): `exact_adaptive_stability`.

## Formalization Notes

- Theorem 1 (line 246) writes $K > 0$ for the stability prefactor $R > 0$ in eq. 242.
- Theorem 4 (`\label{thm-main}`, line 463) uses `H` for $\hat{\beta}_t(\cdot, t)$ without stating
  $B \le M$ when $H$ is shared with $\hat{\beta}(\cdot, t)$; `lyapunov_adaptive_stability` makes
  `B ≤ M` explicit alongside $C^1$ branch accuracy.
-/

public section

namespace Papers.arxiv_2401_07862

open MeasureTheory Set Filter Topology intervalIntegral Asymptotics

/-! ### Theorem 4 (`lyapunov_adaptive_stability`) and Theorem 1 (`exact_adaptive_stability`) -/

section Theorem4AndTheorem1

private lemma contDiff_deeponet_branchEval_comp {m p : ℕ} (D : DeepOperator.DeepONet m 1 1 p)
    (k : Fin (1 * p)) : ContDiff ℝ 1
      (fun v : EuclideanSpace ℝ (Fin m) ↦ D.branchEval Real.tanh v.ofLp k) :=
  (contDiff_apply ℝ (fun _ : Fin (1 * p) ↦ ℝ) k).comp
    ((D.contDiff_branchEval (NeuralNetwork.contDiff_tanh (k := 1))).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).contDiff)

private lemma deeponet_evalScalar_fderiv_eq_sum {m p : ℕ} (D : DeepOperator.DeepONet m 1 1 p)
    (v₀ v₁ : EuclideanSpace ℝ (Fin m)) (x : ℝ) :
    fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦
        D.evalScalar Real.tanh v.ofLp (toEuclid1 x)) v₀ v₁ =
      ∑ k : Fin (1 * p),
        fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦ D.branchEval Real.tanh v.ofLp k) v₀ v₁ *
          D.trunkEval Real.tanh (toEuclid1 x) k := by
  have hfun : (fun v : EuclideanSpace ℝ (Fin m) ↦ D.evalScalar Real.tanh v.ofLp (toEuclid1 x)) =
      fun v ↦ ∑ k : Fin (1 * p),
        D.branchEval Real.tanh v.ofLp k * D.trunkEval Real.tanh (toEuclid1 x) k := funext fun v ↦
    D.evalScalar_def Real.tanh v.ofLp (toEuclid1 x)
  have hfd : HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin m) ↦ D.evalScalar Real.tanh v.ofLp (toEuclid1 x))
      (∑ k : Fin (1 * p), D.trunkEval Real.tanh (toEuclid1 x) k • fderiv ℝ
        (fun v : EuclideanSpace ℝ (Fin m) ↦ D.branchEval Real.tanh v.ofLp k) v₀) v₀ := by
    rw [hfun]
    exact HasFDerivAt.fun_sum fun k _ ↦ (((contDiff_deeponet_branchEval_comp D k).differentiable
      one_ne_zero v₀).hasFDerivAt.mul_const _).congr_fderiv (by ext w; simp)
  rw [hfd.fderiv]; simp [mul_comm]

private lemma deeponet_khat_t_continuous_and_bdd {m p : ℕ} (D : DeepOperator.DeepONet m 1 1 p)
    (sensors : Fin m → Icc (0 : ℝ) 1) {βhat βhat_t : ℝ → ℝ → ℝ}
    (hβhat : ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβt_bdd : ∀ T > 0, ∃ Bt : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |βhat_t x t| ≤ Bt) :
    let khat_t : ℝ → ℝ → ℝ := fun x t ↦
      fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦ D.evalScalar Real.tanh v.ofLp (toEuclid1 x))
        (WithLp.toLp 2 (fun j ↦ βhat (sensors j).1 t))
        (WithLp.toLp 2 (fun j ↦ βhat_t (sensors j).1 t))
    (∀ t ≥ 0, Continuous (fun x ↦ khat_t x t)) ∧
    (∀ T > 0, ∃ Kt : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |khat_t x t| ≤ Kt) := by
  intro khat_t
  have htr_cont : ∀ k : Fin (1 * p),
      Continuous (fun x : ℝ ↦ D.trunkEval Real.tanh (toEuclid1 x) k) := fun k ↦
    (continuous_apply k).comp ((D.continuous_trunkEval
      (NeuralNetwork.contDiff_tanh (k := 0)).continuous).comp continuous_toEuclid1)
  refine ⟨fun t _ ↦ ?_, fun T hT ↦ ?_⟩
  · have hsum : (fun x ↦ khat_t x t) = fun x ↦ ∑ k : Fin (1 * p),
        (fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦ D.branchEval Real.tanh v.ofLp k)
          (WithLp.toLp 2 (fun j ↦ βhat (sensors j).1 t))
          (WithLp.toLp 2 (fun j ↦ βhat_t (sensors j).1 t))) *
          D.trunkEval Real.tanh (toEuclid1 x) k := funext fun x ↦
      deeponet_evalScalar_fderiv_eq_sum D _ _ x
    rw [hsum]; fun_prop
  · obtain ⟨Bt, hBt⟩ := hβt_bdd T hT
    let v₀ : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ WithLp.toLp 2 (fun j ↦ βhat (sensors j).1 t)
    have hv₀_cont : ContinuousOn v₀ (Icc (0 : ℝ) T) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp_continuousOn (continuousOn_pi.mpr fun j ↦
        (hβhat.mono (Set.prod_mono Subset.rfl Icc_subset_Ici_self)).comp
          (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦ ⟨(sensors j).2, ht⟩)
    have htr_bdd : ∀ k : Fin (1 * p), ∃ C_tr : ℝ,
        ∀ x ∈ Icc (0 : ℝ) 1, |D.trunkEval Real.tanh (toEuclid1 x) k| ≤ C_tr := fun k ↦ by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (htr_cont k).continuousOn
      exact ⟨C, fun x hx ↦ by simpa [Real.norm_eq_abs] using hC x hx⟩
    have hbr_bdd : ∀ k : Fin (1 * p), ∃ C_br : ℝ, ∀ t ∈ Icc (0 : ℝ) T,
        ‖fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦ D.branchEval Real.tanh v.ofLp k)
          (v₀ t)‖ ≤ C_br := fun k ↦ by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((((contDiff_deeponet_branchEval_comp D k).continuous_fderiv
          one_ne_zero).norm).comp_continuousOn hv₀_cont)
      exact ⟨C, fun t ht ↦ by simpa [Real.norm_eq_abs] using hC t ht⟩
    choose C_tr hC_tr using htr_bdd; choose C_br hC_br using hbr_bdd
    have hv₁_norm : ∀ t ∈ Icc (0 : ℝ) T,
        ‖WithLp.toLp 2 (fun j ↦ βhat_t (sensors j).1 t)‖ ≤ (m : ℝ) * max Bt 0 := fun t ht ↦ by
      have hsq : ‖WithLp.toLp 2 (fun j ↦ βhat_t (sensors j).1 t)‖ ^ 2 ≤
          ((m : ℝ) * max Bt 0) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc ∑ i : Fin m, (WithLp.toLp 2 fun j ↦ βhat_t (sensors j).1 t).ofLp i ^ 2
            ≤ ∑ _j : Fin m, (max Bt 0) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _)
                ((hBt (sensors j).1 (sensors j).2 t ht).trans (le_max_left _ _)) 2
          _ ≤ ((m : ℝ) * max Bt 0) ^ 2 := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
              rcases Nat.eq_zero_or_pos m with rfl | hm_pos
              · simp
              · nlinarith [sq_nonneg (max Bt 0), show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_pos]
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun j ↦ βhat_t (sensors j).1 t)),
        mul_nonneg (Nat.cast_nonneg m) (le_max_right Bt 0)]
    refine ⟨∑ k : Fin (1 * p), max (C_br k) 0 * ((m : ℝ) * max Bt 0) * max (C_tr k) 0,
      fun x hx t ht ↦ ?_⟩
    dsimp [khat_t]; rw [deeponet_evalScalar_fderiv_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul]
    have h1 : |fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦ D.branchEval Real.tanh v.ofLp k)
        (v₀ t) (WithLp.toLp 2 (fun j ↦ βhat_t (sensors j).1 t))| ≤
        max (C_br k) 0 * ((m : ℝ) * max Bt 0) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((hC_br k t ht).trans (le_max_left _ _))
        (hv₁_norm t ht) (norm_nonneg _) (le_max_right _ _))
    exact mul_le_mul h1 ((hC_tr k x hx).trans (le_max_left _ _)) (abs_nonneg _)
      (mul_nonneg (le_max_right _ _) (mul_nonneg (Nat.cast_nonneg m) (le_max_right Bt 0)))

/-- **DeepONet Adaptive Stability for any $C^1$-Accurate DeepONet** (`\label{thm-main}`,
lines 412–478): for any `(m, p, sensors, D)` satisfying the $C^1$ approximation bound `< ε` on
`lipBoundedSet01 M K` with `0 < ε < lyapunovEps0 B c`, `B ≤ M`, `0 < γ < lyapunovGamma0 B c`,
the closed-loop PDE with controller `khat = D.evalScalar Real.tanh ...` and projected update law
satisfies global stability `Γ(t) ≤ R * (exp (ρ * Γ(0)) - 1)` (with `R, ρ > 0` depending only on
`B, c, γ`) and uniform as well as pointwise convergence `u(x, t) → 0`. -/
theorem lyapunov_adaptive_stability_of_deeponet {B c γ : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hγ0 : 0 < γ) (hγ : γ < lyapunovGamma0 B c) :
    ∃ R ρ : ℝ, 0 < R ∧ 0 < ρ ∧
      ∀ {ε M K : ℝ}, 0 < ε → ε < lyapunovEps0 B c → B ≤ M →
        ∀ {m p : ℕ} {sensors : Fin m → Icc (0 : ℝ) 1} {D : DeepOperator.DeepONet m 1 1 p},
        (∀ ⦃α : C(Icc (0 : ℝ) 1, ℝ)⦄, α ∈ lipBoundedSet01 M K →
          ∀ ⦃α₁ : C(Icc (0 : ℝ) 1, ℝ)⦄, α₁ ∈ lipBoundedSet01 M K → ∀ x ∈ Icc (0 : ℝ) 1,
            |exactKernelOp (extend01 α) x - D.evalScalar Real.tanh
              (DeepOperator.scalarSensorEncode (fun j ↦ toEuclid1 (sensors j).1)
                (fun z ↦ extend01 α (z 0))) (toEuclid1 x)| +
            |kernelDerivOp (extend01 α) (extend01 α₁) x -
              fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦
                D.evalScalar Real.tanh v.ofLp (toEuclid1 x))
                (WithLp.toLp 2 (DeepOperator.scalarSensorEncode
                  (fun j ↦ toEuclid1 (sensors j).1) (fun z ↦ extend01 α (z 0))))
                (WithLp.toLp 2 (DeepOperator.scalarSensorEncode
                  (fun j ↦ toEuclid1 (sensors j).1) (fun z ↦ extend01 α₁ (z 0))))| < ε) →
        ∀ {u ux ut βhat : ℝ → ℝ → ℝ} {β : ℝ → ℝ},
        ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) →
        ContinuousOn (Function.uncurry ux) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) →
        ContinuousOn (Function.uncurry ut) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) →
        ContinuousOn β (Icc (0 : ℝ) 1) →
        ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) →
        (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
          HasDerivWithinAt (fun y ↦ u y t) (ux x t) (Icc (0 : ℝ) 1) x) →
        (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
          HasDerivWithinAt (fun s ↦ u x s) (ut x t) (Ici (0 : ℝ)) t) →
        (∀ x ∈ Ico (0 : ℝ) 1, ∀ t ≥ 0, ut x t = ux x t + β x * u 0 t) →
        (∀ t ≥ 0, u 1 t = ∫ y in (0 : ℝ)..1,
          D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t) (toEuclid1 (1 - y)) * u y t) →
        (∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ B) → (∀ x ∈ Icc (0 : ℝ) 1, |βhat x 0| ≤ B) →
        (∀ t ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |βhat x t - βhat y t| ≤ K * |x - y|) →
        (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ βhat x s)
          (projOp B (lyapunovTau γ c
            (fun y ↦ D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t) (toEuclid1 y))
            (fun y ↦ backsteppingOp (fun z ↦ u z t)
              (fun z ↦ D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t) (toEuclid1 z)) y)
            x) (βhat x t)) (Ici (0 : ℝ)) t) →
        (∀ t ≥ 0, ∃ α₁ : C(Icc (0 : ℝ) 1, ℝ), α₁ ∈ lipBoundedSet01 M K ∧
          EqOn (fun x ↦ projOp B (lyapunovTau γ c
              (fun y ↦ D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t) (toEuclid1 y))
              (fun y ↦ backsteppingOp (fun z ↦ u z t)
                (fun z ↦ D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t) (toEuclid1 z)) y)
              x) (βhat x t)) (extend01 α₁) (Icc (0 : ℝ) 1)) →
        (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ B) ∧
        (∀ t ≥ 0, lyapunovStateNormSq (fun x ↦ u x t) β (fun x ↦ βhat x t) ≤
          R * (Real.exp (ρ * lyapunovStateNormSq (fun x ↦ u x 0) β (fun x ↦ βhat x 0)) - 1)) ∧
        (∀ δ > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ x ∈ Icc (0 : ℝ) 1, |u x t| < δ) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun t ↦ u x t) atTop (𝓝 0)) := by
  refine ⟨lyapunovGlobalR γ B, lyapunovGlobalRho γ c B, lyapunovGlobalR_pos hγ0,
    lyapunovGlobalRho_pos hγ0, ?_⟩
  intro ε M K hε0 hε hBM m p sensors D hD_approx u ux ut βhat β hu hux hut hβ hβhat
    hu_dx hu_dt hpde hbc hβ_bdd hβhat0_bdd hβhat_lip hβhat_dt hβhat_t_H
  let khat : ℝ → ℝ → ℝ := fun x t ↦
    D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t) (toEuclid1 x)
  let w : ℝ → ℝ → ℝ := fun x t ↦ backsteppingOp (fun y ↦ u y t) (fun y ↦ khat y t) x
  let βhat_t : ℝ → ℝ → ℝ := fun x t ↦ projOp B (lyapunovTau γ c (fun y ↦ khat y t)
    (fun y ↦ w y t) x) (βhat x t)
  let khat_t : ℝ → ℝ → ℝ := fun x t ↦
    fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦ D.evalScalar Real.tanh v.ofLp (toEuclid1 x))
      (WithLp.toLp 2 (fun j ↦ βhat (sensors j).1 t))
      (WithLp.toLp 2 (fun j ↦ βhat_t (sensors j).1 t))
  have hkhat : ContinuousOn (Function.uncurry khat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    (continuous_deeponet_evalScalar D).comp_continuousOn
      (f := fun q : ℝ × ℝ ↦ (fun j ↦ βhat (sensors j).1 q.2, q.1))
      (ContinuousOn.prodMk (continuousOn_pi.mpr fun j ↦ hβhat.comp
        (continuousOn_const.prodMk continuousOn_snd) fun _ hp ↦ ⟨(sensors j).2, hp.2⟩)
        continuousOn_fst)
  have hw_c : ContinuousOn (Function.uncurry w) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    (hu.sub (continuousOn_halfLineConv_prod_Ici hkhat hu)).congr fun ⟨x, t⟩ _ ↦ by
      dsimp [w]; rw [backsteppingOp_apply]
  have hβt_bdd : ∀ T > 0, ∃ Bt : ℝ,
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |βhat_t x t| ≤ Bt := fun T _ ↦ by
    obtain ⟨Bt, _, hBt⟩ := exists_bound_lyapunovTau hγ0 hc hkhat hw_c T
    exact ⟨Bt, fun x hx t ht ↦ (abs_projOp_le B _ _).trans (hBt x hx t ht)⟩
  obtain ⟨hkhat_t_cont, hkhat_t_bdd⟩ := deeponet_khat_t_continuous_and_bdd D sensors hβhat hβt_bdd
  have hkhat_t_meas : ∀ t ≥ 0,
      AEStronglyMeasurable (fun x ↦ khat_t x t) (volume.restrict (Icc (0 : ℝ) 1)) :=
    fun t ht ↦ (hkhat_t_cont t ht).continuousOn.aestronglyMeasurable measurableSet_Icc
  have hkhat_dt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ khat x s) (khat_t x t) (Ici (0 : ℝ)) t := fun x _ t ht ↦
    hasDerivWithinAt_deeponet_evalScalar_time D sensors
      (fun j ↦ hβhat_dt (sensors j).1 (sensors j).2 t ht) x
  have hβhat_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ B := fun x hx t ht ↦
    abs_le_of_hasDerivWithinAt_projOp hB (hβhat0_bdd x hx) (hβhat_dt x hx) t ht
  have herr_pt : ∀ t ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1,
      |exactKernelOp (fun y ↦ βhat y t) x - khat x t| +
      |kernelDerivOp (fun y ↦ βhat y t) (fun z ↦ βhat_t z t) x - khat_t x t| < ε :=
    fun t ht x hx ↦ by
      let αₜ : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun z ↦ βhat z.1 t,
        (intervalIntegral.continuousOn_slice_left hβhat ht).comp_continuous
          continuous_subtype_val fun z ↦ z.2⟩
      have hαₜ_mem : αₜ ∈ lipBoundedSet01 M K := mem_lipBoundedSet01_iff.mpr
        ⟨fun z ↦ (hβhat_bdd z.1 z.2 t ht).trans hBM, fun z₁ z₂ ↦ hβhat_lip t ht z₁.1 z₁.2 z₂.1 z₂.2⟩
      obtain ⟨α₁, hα₁_mem, hα₁_eq⟩ := hβhat_t_H t ht
      have hαₜ_eq : EqOn (extend01 αₜ) (fun y ↦ βhat y t) (Icc (0 : ℝ) 1) := fun y hy ↦ by
        rw [extend01_of_mem αₜ hy]; rfl
      have henc₀ : DeepOperator.scalarSensorEncode (fun j ↦ toEuclid1 (sensors j).1)
          (fun z ↦ extend01 αₜ (z 0)) = fun j ↦ βhat (sensors j).1 t := funext fun j ↦ by
        rw [DeepOperator.scalarSensorEncode_apply, toEuclid1_apply, hαₜ_eq (sensors j).2]
      have henc₁ : DeepOperator.scalarSensorEncode (fun j ↦ toEuclid1 (sensors j).1)
          (fun z ↦ extend01 α₁ (z 0)) = fun j ↦ βhat_t (sensors j).1 t := funext fun j ↦ by
        rw [DeepOperator.scalarSensorEncode_apply, toEuclid1_apply, (hα₁_eq (sensors j).2).symm]
      have hk_eq := exactKernelOp_congr_Icc (continuousOn_extend01 αₜ) hαₜ_eq hx
      have hkd_eq := kernelDerivOp_congr_Icc (continuousOn_extend01 αₜ) hαₜ_eq hα₁_eq.symm hx
      have hD := hD_approx hαₜ_mem hα₁_mem x hx; rwa [henc₀, henc₁, hk_eq, hkd_eq] at hD
  have hk_acc : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      |exactKernelOp (fun y ↦ βhat y t) x - khat x t| ≤ ε := fun x hx t ht ↦ by
    have := herr_pt t ht x hx
    linarith [abs_nonneg (kernelDerivOp (fun y ↦ βhat y t) (fun z ↦ βhat_t z t) x - khat_t x t)]
  have hkt_pt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      |kernelDerivOp (fun y ↦ βhat y t) (fun z ↦ βhat_t z t) x - khat_t x t| ≤ ε :=
    fun x hx t ht ↦ by
      have := herr_pt t ht x hx
      linarith [abs_nonneg (exactKernelOp (fun y ↦ βhat y t) x - khat x t)]
  obtain ⟨h1, h2, _, _, _, _, _, _, _, _, h11, h12⟩ := lyapunov_stability_of_vdot hB hc hε0.le hε
    hγ0 hγ hu hux hut hkhat hβ hβhat hu_dx hu_dt hkhat_dt hkhat_t_meas hkhat_t_bdd hpde hbc
    hβ_bdd hβhat0_bdd hβhat_dt hk_acc (l2Norm01_khat_t_le_of_pointwise hε0.le hu hkhat hβhat
      hkhat_t_meas hkhat_t_bdd hkt_pt)
  exact ⟨h1, h2, h11, h12⟩

/-- **Theorem 4 (`\label{thm-main}`, lines 412–478): Stability of Approximate DeepONet Adaptive
Backstepping Control**:
establishes positivity, decreasing $B$-dependence, and $c \to \infty$ asymptotics of `lyapunovEps0`
and `lyapunovGamma0`, existence of a single-hidden-layer $C^1$-accurate `Real.tanh` `DeepONet`
(`branch.length = 2`, `trunk.length = 2`) for any `0 < ε < lyapunovEps0 B c`, `B ≤ M`, `0 < K`,
and global stability plus uniform convergence `u(x, t) → 0` with `R, ρ > 0` independent of
`ε, M, K, D, u, β, βhat`. -/
theorem lyapunov_adaptive_stability :
    (∀ {B c : ℝ}, 0 < B → 0 < c → 0 < lyapunovEps0 B c ∧ 0 < lyapunovGamma0 B c) ∧
    (∀ {c : ℝ}, 0 < c → AntitoneOn (fun B ↦ lyapunovEps0 B c) (Ici (0 : ℝ)) ∧
      AntitoneOn (fun B ↦ lyapunovGamma0 B c) (Ici (0 : ℝ))) ∧
    (∀ {B : ℝ}, 0 ≤ B → (fun c ↦ lyapunovEps0 B c) =O[atTop] (fun c ↦ c * Real.exp (-c / 2)) ∧
      (fun c ↦ lyapunovGamma0 B c) =O[atTop] (fun c ↦ Real.exp (-c))) ∧
    (∀ {B c γ : ℝ}, 0 < B → 0 < c → 0 < γ → γ < lyapunovGamma0 B c →
      ∃ R ρ : ℝ, 0 < R ∧ 0 < ρ ∧
        ∀ {ε M K : ℝ}, 0 < ε → ε < lyapunovEps0 B c → B ≤ M → 0 < K →
          ∃ (m p : ℕ) (sensors : Fin m → Icc (0 : ℝ) 1) (D : DeepOperator.DeepONet m 1 1 p),
            D.branch.length = 2 ∧ D.trunk.length = 2 ∧
            (∀ ⦃α : C(Icc (0 : ℝ) 1, ℝ)⦄, α ∈ lipBoundedSet01 M K →
              ∀ ⦃α₁ : C(Icc (0 : ℝ) 1, ℝ)⦄, α₁ ∈ lipBoundedSet01 M K → ∀ x ∈ Icc (0 : ℝ) 1,
                |exactKernelOp (extend01 α) x - D.evalScalar Real.tanh
                  (DeepOperator.scalarSensorEncode (fun j ↦ toEuclid1 (sensors j).1)
                    (fun z ↦ extend01 α (z 0))) (toEuclid1 x)| +
                |kernelDerivOp (extend01 α) (extend01 α₁) x -
                  fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦
                    D.evalScalar Real.tanh v.ofLp (toEuclid1 x))
                    (WithLp.toLp 2 (DeepOperator.scalarSensorEncode
                      (fun j ↦ toEuclid1 (sensors j).1) (fun z ↦ extend01 α (z 0))))
                    (WithLp.toLp 2 (DeepOperator.scalarSensorEncode
                      (fun j ↦ toEuclid1 (sensors j).1) (fun z ↦ extend01 α₁ (z 0))))| < ε) ∧
            ∀ {u ux ut βhat : ℝ → ℝ → ℝ} {β : ℝ → ℝ},
              ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) →
              ContinuousOn (Function.uncurry ux) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) →
              ContinuousOn (Function.uncurry ut) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) →
              ContinuousOn β (Icc (0 : ℝ) 1) →
              ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) →
              (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
                HasDerivWithinAt (fun y ↦ u y t) (ux x t) (Icc (0 : ℝ) 1) x) →
              (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
                HasDerivWithinAt (fun s ↦ u x s) (ut x t) (Ici (0 : ℝ)) t) →
              (∀ x ∈ Ico (0 : ℝ) 1, ∀ t ≥ 0, ut x t = ux x t + β x * u 0 t) →
              (∀ t ≥ 0, u 1 t = ∫ y in (0 : ℝ)..1,
                D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t) (toEuclid1 (1 - y)) *
                  u y t) →
              (∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ B) → (∀ x ∈ Icc (0 : ℝ) 1, |βhat x 0| ≤ B) →
              (∀ t ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
                |βhat x t - βhat y t| ≤ K * |x - y|) →
              (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ βhat x s)
                (projOp B (lyapunovTau γ c
                  (fun y ↦ D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t) (toEuclid1 y))
                  (fun y ↦ backsteppingOp (fun z ↦ u z t)
                    (fun z ↦ D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t)
                      (toEuclid1 z)) y) x) (βhat x t)) (Ici (0 : ℝ)) t) →
              (∀ t ≥ 0, ∃ α₁ : C(Icc (0 : ℝ) 1, ℝ), α₁ ∈ lipBoundedSet01 M K ∧
                EqOn (fun x ↦ projOp B (lyapunovTau γ c
                    (fun y ↦ D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t) (toEuclid1 y))
                    (fun y ↦ backsteppingOp (fun z ↦ u z t)
                      (fun z ↦ D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t)
                        (toEuclid1 z)) y) x) (βhat x t)) (extend01 α₁) (Icc (0 : ℝ) 1)) →
              (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ B) ∧
              (∀ t ≥ 0, lyapunovStateNormSq (fun x ↦ u x t) β (fun x ↦ βhat x t) ≤
                R * (Real.exp (ρ *
                  lyapunovStateNormSq (fun x ↦ u x 0) β (fun x ↦ βhat x 0)) - 1)) ∧
              (∀ δ > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ x ∈ Icc (0 : ℝ) 1, |u x t| < δ) ∧
              (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun t ↦ u x t) atTop (𝓝 0))) := by
  refine ⟨fun hB hc ↦ ⟨lyapunovEps0_pos hB hc, lyapunovGamma0_pos hB hc⟩,
    fun hc ↦ ⟨fun _ h1 _ h2 h12 ↦ antitoneOn_lyapunovEps0_B h1 h12 hc,
      fun _ h1 _ h2 h12 ↦ antitoneOn_lyapunovGamma0_B h1 h12 hc⟩,
    fun hB ↦ ⟨isBigO_lyapunovEps0_atTop hB, isBigO_lyapunovGamma0_atTop hB⟩, ?_⟩
  intro B c γ hB hc hγ0 hγ
  obtain ⟨R, ρ, hR, hρ, hstab⟩ := lyapunov_adaptive_stability_of_deeponet hB hc hγ0 hγ
  refine ⟨R, ρ, hR, hρ, fun {ε M K} hε0 hε hBM _ ↦ ?_⟩
  obtain ⟨m, p, sensors, D, hbr, htr, hD⟩ := exists_c1_deeponet_approx_kernel M K hε0
  exact ⟨m, p, sensors, D, hbr, htr, hD, fun hu hux hut hβ hβhat hu_dx hu_dt hpde hbc hβ_bdd
    hβhat0_bdd hβhat_lip hβhat_dt hβhat_t_H ↦ hstab hε0 hε hBM hD hu hux hut hβ hβhat hu_dx
      hu_dt hpde hbc hβ_bdd hβhat0_bdd hβhat_lip hβhat_dt hβhat_t_H⟩

/-- **Theorem 1 (lines 202–249): Full-State Exact Adaptive Backstepping Stability**:
without assuming Lipschitz regularity of $\beta$ or $\hat{\beta}$, for all $B, c > 0$ and
$\gamma \in (0, \gamma_0(B, c))$ (where $\gamma_0(B, c) = \mathcal{O}_{c \to \infty}(e^{-c})$ is
antitone in $B$), the exact Volterra kernel controller
$\breve{k}(x, t) = \mathcal{K}(\hat{\beta}(\cdot, t))(x)$ yields `|βhat| ≤ B`, global
stability `Γ(t) ≤ R * (exp (ρ * Γ(0)) - 1)`, and uniform/pointwise convergence `u(x, t) → 0`. -/
theorem exact_adaptive_stability :
    (∀ {B c : ℝ}, 0 < B → 0 < c → 0 < lyapunovGamma0 B c) ∧
    (∀ {c : ℝ}, 0 < c → AntitoneOn (fun B ↦ lyapunovGamma0 B c) (Ici (0 : ℝ))) ∧
    (∀ {B : ℝ}, 0 ≤ B → (fun c ↦ lyapunovGamma0 B c) =O[atTop] (fun c ↦ Real.exp (-c))) ∧
    (∀ {B c γ : ℝ}, 0 < B → 0 < c → 0 < γ → γ < lyapunovGamma0 B c →
      ∃ R ρ : ℝ, 0 < R ∧ 0 < ρ ∧
        ∀ {u ux ut βhat : ℝ → ℝ → ℝ} {β : ℝ → ℝ},
          ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) →
          ContinuousOn (Function.uncurry ux) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) →
          ContinuousOn (Function.uncurry ut) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) →
          ContinuousOn β (Icc (0 : ℝ) 1) →
          ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) →
          (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
            HasDerivWithinAt (fun y ↦ u y t) (ux x t) (Icc (0 : ℝ) 1) x) →
          (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
            HasDerivWithinAt (fun s ↦ u x s) (ut x t) (Ici (0 : ℝ)) t) →
          (∀ x ∈ Ico (0 : ℝ) 1, ∀ t ≥ 0, ut x t = ux x t + β x * u 0 t) →
          (∀ t ≥ 0, u 1 t = ∫ y in (0 : ℝ)..1,
            exactKernelOp (fun z ↦ βhat z t) (1 - y) * u y t) →
          (∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ B) → (∀ x ∈ Icc (0 : ℝ) 1, |βhat x 0| ≤ B) →
          (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ βhat x s)
            (projOp B (lyapunovTau γ c (fun y ↦ exactKernelOp (fun z ↦ βhat z t) y)
              (fun y ↦ backsteppingOp (fun z ↦ u z t)
                (fun z ↦ exactKernelOp (fun q ↦ βhat q t) z) y) x) (βhat x t))
            (Ici (0 : ℝ)) t) →
          (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ B) ∧
          (∀ t ≥ 0, lyapunovStateNormSq (fun x ↦ u x t) β (fun x ↦ βhat x t) ≤
            R * (Real.exp (ρ *
              lyapunovStateNormSq (fun x ↦ u x 0) β (fun x ↦ βhat x 0)) - 1)) ∧
          (∀ δ > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ x ∈ Icc (0 : ℝ) 1, |u x t| < δ) ∧
          (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun t ↦ u x t) atTop (𝓝 0))) := by
  refine ⟨fun hB hc ↦ lyapunovGamma0_pos hB hc,
    fun hc _ h1 _ h2 h12 ↦ antitoneOn_lyapunovGamma0_B h1 h12 hc,
    fun hB ↦ isBigO_lyapunovGamma0_atTop hB, ?_⟩
  intro B c γ hB hc hγ0 hγ
  refine ⟨lyapunovGlobalR γ B, lyapunovGlobalRho γ c B, lyapunovGlobalR_pos hγ0,
    lyapunovGlobalRho_pos hγ0, ?_⟩
  intro u ux ut βhat β hu hux hut hβ hβhat hu_dx hu_dt hpde hbc hβ_bdd hβhat0_bdd hβhat_dt
  let kbreve : ℝ → ℝ → ℝ := fun x t ↦ exactKernelOp (fun y ↦ βhat y t) x
  let w : ℝ → ℝ → ℝ := fun x t ↦ backsteppingOp (fun y ↦ u y t) (fun y ↦ kbreve y t) x
  let βhat_t : ℝ → ℝ → ℝ := fun x t ↦
    projOp B (lyapunovTau γ c (fun y ↦ kbreve y t) (fun y ↦ w y t) x) (βhat x t)
  let kbreve_t : ℝ → ℝ → ℝ := fun x t ↦ kernelDerivOp (fun y ↦ βhat y t) (fun y ↦ βhat_t y t) x
  have hkbreve : ContinuousOn (Function.uncurry kbreve) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    continuousOn_exactKernelOp_prod_Ici hβhat
  have hw_c : ContinuousOn (Function.uncurry w) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    (hu.sub (continuousOn_halfLineConv_prod_Ici hkbreve hu)).congr fun ⟨x, t⟩ _ ↦ by
      dsimp [w]; rw [backsteppingOp_apply]
  have hβhat_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ B := fun x hx t ht ↦
    abs_le_of_hasDerivWithinAt_projOp hB (hβhat0_bdd x hx) (hβhat_dt x hx) t ht
  have hβt_meas : ∀ t ≥ 0,
      AEStronglyMeasurable (fun x ↦ βhat_t x t) (volume.restrict (Icc (0 : ℝ) 1)) := fun t ht ↦
    aestronglyMeasurable_projOp B ((continuousOn_lyapunovTau
      (intervalIntegral.continuousOn_slice_left hkbreve ht)
      (intervalIntegral.continuousOn_slice_left hw_c ht)).aestronglyMeasurable measurableSet_Icc)
      ((intervalIntegral.continuousOn_slice_left hβhat ht).aestronglyMeasurable measurableSet_Icc)
  have hβt_bdd : ∀ T > 0, ∃ Bt : ℝ,
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |βhat_t x t| ≤ Bt := fun T _ ↦ by
    obtain ⟨Bt, _, hBt⟩ := exists_bound_lyapunovTau hγ0 hc hkbreve hw_c T
    exact ⟨Bt, fun x hx t ht ↦ (abs_projOp_le B _ _).trans (hBt x hx t ht)⟩
  have hkbreve_dt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ kbreve x s) (kbreve_t x t) (Ici (0 : ℝ)) t := fun x hx t ht ↦
    hasDerivWithinAt_exactKernelOp_time_of_aestronglyMeasurable hB.le hβhat hβhat_bdd
      hβhat_dt hβt_meas hβt_bdd hx ht
  have hkbreve_t_meas : ∀ t ≥ 0,
      AEStronglyMeasurable (fun x ↦ kbreve_t x t) (volume.restrict (Icc (0 : ℝ) 1)) :=
    fun t ht ↦ by
      have hk_m := (intervalIntegral.continuousOn_slice_left hkbreve ht).aestronglyMeasurable
        (μ := volume) measurableSet_Icc
      have hc_m := aestronglyMeasurable_halfLineConv_of_aestronglyMeasurable (hβt_meas t ht) hk_m
      have hfun : (fun x ↦ kbreve_t x t) = fun x ↦ -βhat_t x t + 2 *
          halfLineConv (fun y ↦ βhat_t y t) (fun y ↦ kbreve y t) x -
          halfLineConv (halfLineConv (fun y ↦ βhat_t y t) (fun y ↦ kbreve y t))
            (fun y ↦ kbreve y t) x := funext fun x ↦ by dsimp [kbreve_t]; rw [kernelDerivOp_apply]
      rw [hfun]; exact ((hβt_meas t ht).neg.add (hc_m.const_mul 2)).sub
        (aestronglyMeasurable_halfLineConv_of_aestronglyMeasurable hc_m hk_m)
  have hkbreve_t_bdd : ∀ T > 0, ∃ Kt : ℝ,
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |kbreve_t x t| ≤ Kt := fun T hT ↦ by
    obtain ⟨Bt, hBt⟩ := hβt_bdd T hT; set Bt0 : ℝ := max Bt 0
    refine ⟨Bt0 * (1 + B * Real.exp B * (2 + B * Real.exp B)), fun x hx t ht ↦ ?_⟩
    have hBt_bd : ∀ y ∈ Icc (0 : ℝ) 1, |βhat_t y t| ≤ Bt0 := fun y hy ↦
      (hBt y hy t ht).trans (le_max_left Bt 0)
    have hβt_sq := intervalIntegrable_sq_of_aestronglyMeasurable_bdd (hβt_meas t ht.1) hBt_bd
    have hβt_l2 : l2Norm01 (fun y ↦ βhat_t y t) ≤ Bt0 :=
      l2Norm01_le_of_bdd (le_max_right Bt 0) (hβt_meas t ht.1) hBt_bd
    have hk_pt := abs_kernelDerivOp_le_of_sq hB.le
      (intervalIntegral.continuousOn_slice_left hβhat ht.1)
      (fun y hy ↦ hβhat_bdd y hy t ht.1) (hβt_meas t ht.1) hβt_sq hx
    have h1 := hBt_bd x hx
    have hfac : 0 ≤ B * Real.exp B * (2 + B * Real.exp B) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hβt_l2 hfac]
  obtain ⟨h1, h2, _, _, _, _, _, _, _, _, h11, h12⟩ := lyapunov_stability_of_vdot hB hc le_rfl
    (lyapunovEps0_pos hB hc) hγ0 hγ hu hux hut hkbreve hβ hβhat hu_dx hu_dt hkbreve_dt
    hkbreve_t_meas hkbreve_t_bdd hpde hbc hβ_bdd hβhat0_bdd hβhat_dt
    (fun x _ t _ ↦ by dsimp [kbreve]; simp)
    (fun t _ ↦ by dsimp [kbreve_t, βhat_t, w, kbreve]; simp)
  exact ⟨h1, h2, h11, h12⟩

end Theorem4AndTheorem1

end Papers.arxiv_2401_07862
