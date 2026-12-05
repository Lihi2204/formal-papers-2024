module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Johnston, Nikolaos Makras, Sotirios
   Sabanis, "Taming the Interacting Particle Langevin Algorithm: The Superlinear case",
   arXiv:2403.19587, https://arxiv.org/abs/2403.19587. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19587.MonotoneSDE

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Discrete Euler-Maruyama `L²` and Exit-Probability Bounds for Dissipative Lipschitz SDEs

Discrete-time Euler-Maruyama `L²` moment recursion, geometric-decay and uniform-in-step bounds,
and Kolmogorov maximal-inequality exit-probability bounds for globally Lipschitz, dissipative
additive-noise SDEs `dX_t = ψ(X_t) dt + B dW_t` on `EuclideanSpace ℝ (Fin D)`.

## Main declarations

* `Papers.arxiv_2403_19587.randEuler`,
  `Papers.arxiv_2403_19587.randEuler_def`,
  `Papers.arxiv_2403_19587.isAdditiveNoiseProcess_randEuler`,
  `Papers.arxiv_2403_19587.measurable_uncurry_randEuler`,
  `Papers.arxiv_2403_19587.measurable_uncurry_pathwiseFlow_brownian`.
* `Papers.arxiv_2403_19587.discrete_euler_l2_and_exit`.

## Source correspondence

* `tIPLA_arxiv.tex` (`arXiv:2403.19587`):
  * Section 3.2 (line 241): non-explosion and discrete Euler approximation infrastructure for
    locally Lipschitz dissipative SDEs.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Matrix Metric ProbabilityTheory Set Topology WithLp
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2403_19587

section DiscreteEulerDef

variable {Ω : Type*} {D M : ℕ}

/-- Euler-Maruyama continuous-time interpolation with random initial condition `ξ : Ω → ℝ^D`. -/
def randEuler (h : ℝ) (ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (B : Matrix (Fin D) (Fin M) ℝ) (W : ℝ → Ω → EuclideanSpace ℝ (Fin M))
    (ξ : Ω → EuclideanSpace ℝ (Fin D)) (t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin D) :=
  eulerProcess h ψ B W (ξ ω) t ω

/-- Definitional formula for `randEuler`. -/
theorem randEuler_def (h : ℝ) (ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (B : Matrix (Fin D) (Fin M) ℝ) (W : ℝ → Ω → EuclideanSpace ℝ (Fin M))
    (ξ : Ω → EuclideanSpace ℝ (Fin D)) (t : ℝ) (ω : Ω) :
    randEuler h ψ B W ξ t ω = eulerProcess h ψ B W (ξ ω) t ω := rfl

/-- `randEuler` solves the retarded additive-noise integral equation with delay `eulerGridFloor h`
for `0 < h`. -/
theorem isAdditiveNoiseProcess_randEuler {T h : ℝ} (hh : 0 < h)
    (ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (B : Matrix (Fin D) (Fin M) ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)} (hW0 : ∀ ω, W 0 ω = 0)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (ξ : Ω → EuclideanSpace ℝ (Fin D)) :
    IsAdditiveNoiseProcess T ξ ψ (eulerGridFloor h) B W (randEuler h ψ B W ξ) :=
  isAdditiveNoiseProcess_iff.mpr
    ⟨fun ω ↦ (isAdditiveNoiseProcess_eulerProcess hh ψ B hW0 hW_cont (ξ ω)).continuousOn_path ω,
      fun _t ht ω ↦
        (isAdditiveNoiseProcess_eulerProcess hh ψ B hW0 hW_cont (ξ ω)).eq_add_integral ht ω⟩

end DiscreteEulerDef

section DiscreteEulerAnalysis

variable {Ω : Type*} [MeasurableSpace Ω] {D M : ℕ}

private lemma measurable_randEulerGridState {h : ℝ}
    {ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} (hψ : Measurable ψ)
    (B : Matrix (Fin D) (Fin M) ℝ) {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)}
    (hW_meas : ∀ t, Measurable (W t)) {ξ : Ω → EuclideanSpace ℝ (Fin D)}
    (hξ : Measurable ξ) (k : ℕ) :
    Measurable (fun ω ↦ eulerGridState h ψ B (fun s ↦ W s ω) (ξ ω) k) := by
  induction k with
  | zero => simpa only [eulerGridState_zero] using hξ
  | succ k ih =>
    simp only [eulerGridState_succ]
    exact (ih.add ((hψ.comp ih).const_smul h)).add
      ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.measurable.comp
        ((hW_meas (((k : ℝ) + 1) * h)).sub (hW_meas ((k : ℝ) * h))))

/-- Joint `(t, ω)` measurability of `randEuler h ψ B W ξ` for measurable `ψ`, `W`, and `ξ`. -/
theorem measurable_uncurry_randEuler {h : ℝ}
    {ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} (hψ : Measurable ψ)
    (B : Matrix (Fin D) (Fin M) ℝ) {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)}
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (hW_meas : ∀ t, Measurable (W t))
    {ξ : Ω → EuclideanSpace ℝ (Fin D)} (hξ : Measurable ξ) :
    Measurable (Function.uncurry (randEuler h ψ B W ξ)) := by
  have hW_unc : Measurable (Function.uncurry W) :=
    measurable_uncurry_of_continuous_of_measurable hW_cont hW_meas
  have h_grid_prod :
      Measurable (fun p : ℕ × Ω ↦ eulerGridState h ψ B (fun s ↦ W s p.2) (ξ p.2) p.1) :=
    measurable_from_prod_countable_right fun k ↦
      measurable_randEulerGridState hψ B hW_meas hξ k
  have h_grid := h_grid_prod.comp (((measurable_fst.div_const h).nat_floor).prodMk measurable_snd)
  have h_χ : Measurable (fun p : ℝ × Ω ↦ eulerGridFloor h p.1) :=
    (measurable_eulerGridFloor h).comp measurable_fst
  have hfun : Function.uncurry (randEuler h ψ B W ξ) = fun p : ℝ × Ω ↦
      eulerGridState h ψ B (fun s ↦ W s p.2) (ξ p.2) ⌊p.1 / h⌋₊ +
        (p.1 - eulerGridFloor h p.1) •
          ψ (eulerGridState h ψ B (fun s ↦ W s p.2) (ξ p.2) ⌊p.1 / h⌋₊) +
        Matrix.toEuclideanLin B (W p.1 p.2 - W (eulerGridFloor h p.1) p.2) := by
    ext ⟨t, ω⟩ i; simp [randEuler, eulerProcess_apply, eulerProcessPath_def]
  rw [hfun]
  exact (h_grid.add ((measurable_fst.sub h_χ).smul (hψ.comp h_grid))).add
    ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.measurable.comp
      (hW_unc.sub (hW_unc.comp (h_χ.prodMk measurable_snd))))

/-- Joint `(t, ω)` measurability of `pathwiseFlow ψ (B W) (ξ ω) t` for Lipschitz `ψ`. -/
theorem measurable_uncurry_pathwiseFlow_brownian
    {ξ : Ω → EuclideanSpace ℝ (Fin D)} (hξ_meas : Measurable ξ)
    {ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {K' : ℝ≥0}
    (hψ : LipschitzWith K' ψ) (B : Matrix (Fin D) (Fin M) ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)} {P : Measure Ω} (hW : IsStandardBrownianVec W P) :
    Measurable (Function.uncurry
      (fun t ω ↦ pathwiseFlow ψ (fun s ↦ Matrix.toEuclideanLin B (W s ω)) (ξ ω) t)) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun ω ↦ continuous_pathwiseFlow ψ
      ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path ω))
      (ξ ω))
    (solvesAdditiveSDE_pathwiseFlow hξ_meas hψ B hW).measurable_eval

private lemma integral_toEuclideanLin_brownian_sub_eq_zero {P : Measure Ω}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)} (hW : IsStandardBrownianVec W P)
    (B : Matrix (Fin D) (Fin M) ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ ω, Matrix.toEuclideanLin B (W t ω - W s ω) ∂P = 0 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let L : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
    { toLinearMap := Matrix.toEuclideanLin B
      cont := (Matrix.toEuclideanLin B).continuous_of_finiteDimensional }
  have h1 := (hW.memLp_toEuclideanLin_sub (1 : Matrix (Fin M) (Fin M) ℝ) hs hst
    two_pos).integrable (by simp)
  have hint : Integrable (fun ω ↦ W t ω - W s ω) P := by
    simpa [show ∀ v : EuclideanSpace ℝ (Fin M),
        Matrix.toEuclideanLin (1 : Matrix (Fin M) (Fin M) ℝ) v = v by
      intro v; ext i; simp [Matrix.toEuclideanLin]] using h1
  change ∫ ω, L (W t ω - W s ω) ∂P = 0
  rw [L.integral_comp_comm hint, (hW.hasLaw_sub_smul_stdGaussian hs hst).integral_eq,
    integral_map (by fun_prop) (by fun_prop), MeasureTheory.integral_smul,
    integral_id_stdGaussian, smul_zero, map_zero]

private lemma memLp_lipschitz_comp {P : Measure Ω} [IsProbabilityMeasure P]
    {u : Ω → EuclideanSpace ℝ (Fin D)} (hu : MemLp u 2 P)
    {ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {K' : ℝ≥0}
    (hψ : LipschitzWith K' ψ) : MemLp (fun ω ↦ ψ (u ω)) 2 P := by
  have hdom : ∀ ω, ‖ψ (u ω)‖ ≤ ‖ψ 0‖ + (K' : ℝ) * ‖u ω‖ := fun ω ↦ by
    have h1 := norm_add_le (ψ 0) (ψ (u ω) - ψ 0)
    rw [add_sub_cancel] at h1
    have h2 : ‖ψ (u ω) - ψ 0‖ ≤ (K' : ℝ) * ‖u ω‖ := by
      simpa [dist_eq_norm] using hψ.dist_le_mul (u ω) 0
    linarith
  refine (MemLp.add (memLp_const ‖ψ 0‖) (hu.norm.const_mul (K' : ℝ))).mono'
    (hψ.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (.of_forall fun ω ↦ ?_)
  exact hdom ω

private lemma norm_step_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : E → E} {K' : ℝ≥0} (hψ : LipschitzWith K' ψ) {z₀ : E} {α b h : ℝ} (hh : 0 ≤ h)
    (hdissip : ∀ u, ⟪ψ u, u - z₀⟫_ℝ ≤ -(α / 2) * ‖u - z₀‖ ^ 2 + b) (y : E) :
    let β : ℝ := α - 2 * (K' : ℝ) ^ 2 * h
    ‖(y - z₀) + h • ψ y‖ ^ 2 ≤
      (1 - β * h) * ‖y - z₀‖ ^ 2 + (2 * b + 2 * h * ‖ψ z₀‖ ^ 2) * h := by
  intro β
  have hd := hdissip y
  have hlip : ‖ψ y - ψ z₀‖ ≤ (K' : ℝ) * ‖y - z₀‖ := by
    simpa [dist_eq_norm] using hψ.dist_le_mul y z₀
  have hnorm_y : ‖ψ y‖ ≤ ‖ψ z₀‖ + (K' : ℝ) * ‖y - z₀‖ := by
    have htri := norm_add_le (ψ z₀) (ψ y - ψ z₀)
    have heq : ψ z₀ + (ψ y - ψ z₀) = ψ y := by abel
    rw [heq] at htri; linarith
  have hψ2 : ‖ψ y‖ ^ 2 ≤ 2 * ‖ψ z₀‖ ^ 2 + 2 * (K' : ℝ) ^ 2 * ‖y - z₀‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_y 2
    nlinarith [sq_nonneg (‖ψ z₀‖ - (K' : ℝ) * ‖y - z₀‖)]
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, Real.norm_of_nonneg hh,
    mul_pow]
  have h1 : 2 * (h * ⟪ψ y, y - z₀⟫_ℝ) ≤ -α * h * ‖y - z₀‖ ^ 2 + 2 * b * h := by
    have := mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ 2 * h)
    linarith
  have h2 :
      h ^ 2 * ‖ψ y‖ ^ 2 ≤ 2 * (K' : ℝ) ^ 2 * h ^ 2 * ‖y - z₀‖ ^ 2 + 2 * h ^ 2 * ‖ψ z₀‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hψ2 (sq_nonneg h)
    linarith
  dsimp only [β]; linarith

/-- Discrete Euler-Maruyama `L²` moment bounds (geometric decay and uniform horizon bound) and
Kolmogorov maximal-inequality exit probability bound for globally Lipschitz `b`-dissipative
drift `ψ`. -/
theorem discrete_euler_l2_and_exit
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)}
    {ξ : Ω → EuclideanSpace ℝ (Fin D)} (hξ_meas : Measurable ξ) (hξ : MemLp ξ 2 P)
    (hξW : IndepFun ξ (fun ω (t : ℝ) ↦ W t ω) P)
    {ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {K' : ℝ≥0}
    (hψ : LipschitzWith K' ψ) {z₀ : EuclideanSpace ℝ (Fin D)} {α b h : ℝ}
    (hα : 0 < α) (hh : 0 < h) (hαh : α * h ≤ 1) (hKh : 2 * (K' : ℝ) ^ 2 * h ≤ α / 2)
    (hdissip : ∀ u, ⟪ψ u, u - z₀⟫_ℝ ≤ -(α / 2) * ‖u - z₀‖ ^ 2 + b)
    (B : Matrix (Fin D) (Fin M) ℝ) (hW : IsStandardBrownianVec W P) (N : ℕ) :
    let Y : ℕ → Ω → EuclideanSpace ℝ (Fin D) :=
      fun k ω ↦ eulerGridState h ψ B (fun s ↦ W s ω) (ξ ω) k
    let β : ℝ := α - 2 * (K' : ℝ) ^ 2 * h
    let C_h : ℝ := 2 * b + 2 * h * ‖ψ z₀‖ ^ 2 + Matrix.trace (Bᵀ * B)
    (∀ k ≤ N, MemLp (fun ω ↦ Y k ω - z₀) 2 P) ∧
    (∀ k ≤ N, ∫ ω, ‖Y k ω - z₀‖ ^ 2 ∂P ≤
      (1 - β * h) ^ k * ∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P + (C_h / β) * (1 - (1 - β * h) ^ k)) ∧
    (∀ k ≤ N, ∫ ω, ‖Y k ω - z₀‖ ^ 2 ∂P ≤
      ∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P + (k : ℝ) * h * C_h) ∧
    ∀ {c : ℝ}, 0 < c → ((N : ℝ) * h) * (2 * b + 2 * h * ‖ψ z₀‖ ^ 2) ≤ c ^ 2 / 4 →
      P.real {ω | ∃ k ≤ N, c ^ 2 ≤ ‖Y k ω - z₀‖ ^ 2} ≤
        4 / c ^ 2 * (∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P + Matrix.trace (Bᵀ * B) * ((N : ℝ) * h)) +
        64 / c ^ 4 * (Matrix.trace (Bᵀ * B) * ((N : ℝ) * h) *
          (∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P + 2 * ((N : ℝ) * h) * C_h)) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  intro Y β C_h
  have hb_nn : 0 ≤ b := by
    have hz := hdissip z₀; simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, inner_zero_right, zero_add] at hz; exact hz
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have hβh_nn : 0 ≤ 1 - β * h := by dsimp [β]; nlinarith
  have hβh_le : 1 - β * h ≤ 1 := by nlinarith
  have htr_nn : 0 ≤ Matrix.trace (Bᵀ * B) := trace_transpose_mul_self_nonneg B
  have hCh_nn : 0 ≤ C_h := by dsimp [C_h]; positivity
  let Z : Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin D) ⊕ EuclideanSpace ℝ (Fin M) :=
    fun i ω ↦ @Fin.cases N (fun _ ↦ EuclideanSpace ℝ (Fin D) ⊕ EuclideanSpace ℝ (Fin M))
      (Sum.inl (ξ ω)) (fun j ↦ Sum.inr (W (((j : ℝ) + 1) * h) ω - W ((j : ℝ) * h) ω)) i
  have hZ_ind : iIndepFun Z P := iIndepFun_init_increments hW hξW hh.le N
  have hZ_meas : ∀ i : Fin (N + 1), Measurable (Z i) := fun i ↦ by
    induction i using Fin.cases with
    | zero =>
      dsimp only [Z, Fin.cases_zero]
      exact measurable_inl.comp hξ_meas
    | succ j =>
      dsimp only [Z, Fin.cases_succ]
      exact measurable_inr.comp
        ((hW.measurable_eval (((j : ℝ) + 1) * h)).sub (hW.measurable_eval ((j : ℝ) * h)))
  have hY_pref : ∀ k ≤ N, Measurable[prefixSigma Z k] (Y k) := fun k ↦ by
    induction k with
    | zero =>
      intro _
      have hm0 : Measurable[prefixSigma Z 0] (Z 0) :=
        (measurable_pi_apply (⟨0, by simp⟩ : {i : Fin (N + 1) // i.1 ≤ 0})).comp
          (comap_measurable (fun ω (i : {i : Fin (N + 1) // i.1 ≤ 0}) ↦ Z i.1 ω))
      have heq : Y 0 = fun ω ↦ Sum.elim id (fun _ ↦ (0 : EuclideanSpace ℝ (Fin D))) (Z 0 ω) := by
        ext ω i; simp [Y, Z]
      rw [heq]
      exact (Measurable.sumElim measurable_id measurable_const).comp hm0
    | succ k ih =>
      intro hkN
      let j : Fin N := ⟨k, hkN⟩
      have hYk_m : Measurable[prefixSigma Z (k + 1)] (Y k) :=
        (ih (Nat.le_of_lt hkN)).mono (prefixSigma_mono Z (Nat.le_succ k)) le_rfl
      have hZj_m : Measurable[prefixSigma Z (k + 1)] (Z j.succ) :=
        (measurable_pi_apply (⟨j.succ, by simp [j]⟩ : {i : Fin (N + 1) // i.1 ≤ k + 1})).comp
          (comap_measurable (fun ω (i : {i : Fin (N + 1) // i.1 ≤ k + 1}) ↦ Z i.1 ω))
      have hΔ_eq : (fun ω ↦ W (((k : ℝ) + 1) * h) ω - W ((k : ℝ) * h) ω) =
          fun ω ↦ Sum.elim (fun _ ↦ (0 : EuclideanSpace ℝ (Fin M))) id (Z j.succ ω) := by
        ext ω i; simp [Z, j]
      have hΔ_m : Measurable[prefixSigma Z (k + 1)]
          (fun ω ↦ W (((k : ℝ) + 1) * h) ω - W ((k : ℝ) * h) ω) := by
        rw [hΔ_eq]; exact (Measurable.sumElim measurable_const measurable_id).comp hZj_m
      have heq : Y (k + 1) = fun ω ↦ Y k ω + h • ψ (Y k ω) +
          Matrix.toEuclideanLin B (W (((k : ℝ) + 1) * h) ω - W ((k : ℝ) * h) ω) := by
        ext ω i; simp [Y, eulerGridState_succ]
      rw [heq]
      exact (hYk_m.add ((hψ.continuous.measurable.comp hYk_m).const_smul h)).add
        ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.measurable.comp hΔ_m)
  let η : Fin N → Ω → EuclideanSpace ℝ (Fin D) :=
    fun j ω ↦ Matrix.toEuclideanLin B (W (((j : ℝ) + 1) * h) ω - W ((j : ℝ) * h) ω)
  have hη_meas : ∀ j : Fin N, Measurable[MeasurableSpace.comap (Z j.succ) inferInstance] (η j) :=
    fun j ↦ by
      have heq : η j = fun ω ↦ Matrix.toEuclideanLin B
          (Sum.elim (fun _ ↦ (0 : EuclideanSpace ℝ (Fin M))) id (Z j.succ ω)) := by
        ext ω i; simp [η, Z]
      rw [heq]
      exact ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.measurable.comp
        (Measurable.sumElim measurable_const measurable_id)).comp (comap_measurable (Z j.succ))
  have hη_mem : ∀ j : Fin N, MemLp (η j) 2 P := fun j ↦ by
    have h0 : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j.1) hh.le
    have hst : (j : ℝ) * h ≤ ((j : ℝ) + 1) * h := by nlinarith
    simpa only [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] using
      hW.memLp_toEuclideanLin_sub B h0 hst two_pos
  have hη_zero : ∀ j : Fin N, ∫ ω, η j ω ∂P = 0 := fun j ↦ by
    have h0 : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j.1) hh.le
    have hst : (j : ℝ) * h ≤ ((j : ℝ) + 1) * h := by nlinarith
    exact integral_toEuclideanLin_brownian_sub_eq_zero hW B h0 hst
  have hη_sq : ∀ j : Fin N, ∫ ω, ‖η j ω‖ ^ 2 ∂P = Matrix.trace (Bᵀ * B) * h := fun j ↦ by
    have h0 : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j.1) hh.le
    have hst : (j : ℝ) * h ≤ ((j : ℝ) + 1) * h := by nlinarith
    have hsq := hW.integral_norm_toEuclideanLin_sub_sq B h0 hst
    simpa [η, show (((j : ℝ) + 1) * h - (j : ℝ) * h) = h by ring] using hsq
  have hY_mem : ∀ k ≤ N, MemLp (fun ω ↦ Y k ω - z₀) 2 P := fun k ↦ by
    induction k with
    | zero =>
      intro _
      have heq : (fun ω ↦ Y 0 ω - z₀) = fun ω ↦ ξ ω + (-z₀) := by
        ext ω i; simp [Y, sub_eq_add_neg]
      rw [heq]
      exact hξ.add (memLp_const (-z₀))
    | succ k ih =>
      intro hkN
      let j : Fin N := ⟨k, hkN⟩
      have hYk : MemLp (Y k) 2 P := by
        have heq : Y k = fun ω ↦ (Y k ω - z₀) + z₀ := by ext ω i; simp
        rw [heq]
        exact (ih (Nat.le_of_lt hkN)).add (memLp_const z₀)
      have hψk : MemLp (fun ω ↦ ψ (Y k ω)) 2 P := memLp_lipschitz_comp hYk hψ
      have heq : (fun ω ↦ Y (k + 1) ω - z₀) =
          fun ω ↦ (Y k ω - z₀) + h • ψ (Y k ω) + η j ω := by
        ext ω i; simp [Y, eulerGridState_succ, η, j]; abel
      rw [heq]
      exact ((ih (Nat.le_of_lt hkN)).add (hψk.const_smul h)).add (hη_mem j)
  let v : Fin N → Ω → EuclideanSpace ℝ (Fin D) :=
    fun j ω ↦ (Y j.1 ω - z₀) + h • ψ (Y j.1 ω)
  have hv_meas : ∀ j : Fin N, Measurable[prefixSigma Z j.1] (v j) := fun j ↦
    ((hY_pref j.1 j.isLt.le).sub measurable_const).add
      ((hψ.continuous.measurable.comp (hY_pref j.1 j.isLt.le)).const_smul h)
  have hv_mem : ∀ j : Fin N, MemLp (v j) 2 P := fun j ↦ by
    have hYj : MemLp (Y j.1) 2 P := by
      have heq : Y j.1 = fun ω ↦ (Y j.1 ω - z₀) + z₀ := by ext ω i; simp
      rw [heq]
      exact (hY_mem j.1 j.isLt.le).add (memLp_const z₀)
    exact (hY_mem j.1 j.isLt.le).add ((memLp_lipschitz_comp hYj hψ).const_smul h)
  have h_orth : ∀ j : Fin N, ∫ ω, ⟪v j ω, η j ω⟫_ℝ ∂P = 0 := fun j ↦ by
    have hdisj : Disjoint {i : Fin (N + 1) | i.1 ≤ j.1} {j.succ} :=
      Set.disjoint_singleton_right.mpr fun h ↦ by
        simp only [Set.mem_ofPred_eq, Fin.val_succ] at h; omega
    have hind_sig : Indep (prefixSigma Z j.1) (MeasurableSpace.comap (Z j.succ) inferInstance) P :=
      (hZ_ind.indepFun_set _ _ hdisj hZ_meas).comp measurable_id
        (measurable_pi_apply (⟨j.succ, rfl⟩ : ({j.succ} : Set _)))
    have hind : v j ⟂ᵢ[P] η j :=
      indep_of_indep_of_le hind_sig (hv_meas j).comap_le (hη_meas j).comap_le
    have heq : (fun ω ↦ ⟪v j ω, η j ω⟫_ℝ) = fun ω ↦ innerSL ℝ (v j ω) (η j ω) :=
      funext fun ω ↦ by simp [innerSL_apply_apply]
    rw [heq, hind.integral_bilin ((hv_mem j).integrable one_le_two)
      ((hη_mem j).integrable one_le_two) (innerSL ℝ), hη_zero j, map_zero]
  have hv_sq_int : ∀ j : Fin N, Integrable (fun ω ↦ ‖v j ω‖ ^ 2) P := fun j ↦
    (memLp_two_iff_integrable_sq_norm (hv_mem j).aestronglyMeasurable).mp (hv_mem j)
  have hη_sq_int : ∀ j : Fin N, Integrable (fun ω ↦ ‖η j ω‖ ^ 2) P := fun j ↦
    (memLp_two_iff_integrable_sq_norm (hη_mem j).aestronglyMeasurable).mp (hη_mem j)
  have h_inner_int : ∀ j : Fin N, Integrable (fun ω ↦ 2 * ⟪v j ω, η j ω⟫_ℝ) P := fun j ↦
    (((hv_mem j).norm.integrable_mul (hη_mem j).norm).const_mul 2).mono'
      (((hv_mem j).aestronglyMeasurable.inner (hη_mem j).aestronglyMeasurable).const_mul 2)
      (.of_forall fun ω ↦ by
        simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_two]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two)
  have h_step_eq : ∀ j : Fin N, ∀ ω,
      ‖Y (j.1 + 1) ω - z₀‖ ^ 2 = ‖v j ω‖ ^ 2 + 2 * ⟪v j ω, η j ω⟫_ℝ + ‖η j ω‖ ^ 2 := fun j ω ↦ by
    have heq : Y (j.1 + 1) ω - z₀ = v j ω + η j ω := by
      simp [Y, eulerGridState_succ, v, η]; abel
    rw [heq, norm_add_sq_real]
  have h_step_l2 : ∀ j : Fin N, ∫ ω, ‖Y (j.1 + 1) ω - z₀‖ ^ 2 ∂P ≤
      (1 - β * h) * ∫ ω, ‖Y j.1 ω - z₀‖ ^ 2 ∂P + C_h * h := fun j ↦ by
    have hY_sq : Integrable (fun ω ↦ ‖Y j.1 ω - z₀‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm (hY_mem j.1 j.isLt.le).aestronglyMeasurable).mp
        (hY_mem j.1 j.isLt.le)
    have h_sum_int : ∫ ω, ‖Y (j.1 + 1) ω - z₀‖ ^ 2 ∂P =
        ∫ ω, ‖v j ω‖ ^ 2 ∂P + Matrix.trace (Bᵀ * B) * h := by
      simp_rw [h_step_eq j]
      have hint12 : Integrable (fun ω ↦ ‖v j ω‖ ^ 2 + 2 * ⟪v j ω, η j ω⟫_ℝ) P :=
        (hv_sq_int j).add (h_inner_int j)
      rw [integral_add hint12 (hη_sq_int j), integral_add (hv_sq_int j) (h_inner_int j),
        integral_const_mul, h_orth j, mul_zero, add_zero, hη_sq j]
    have hv_le : ∫ ω, ‖v j ω‖ ^ 2 ∂P ≤
        (1 - β * h) * ∫ ω, ‖Y j.1 ω - z₀‖ ^ 2 ∂P + (2 * b + 2 * h * ‖ψ z₀‖ ^ 2) * h := by
      have hpt : ∀ ω, ‖v j ω‖ ^ 2 ≤
          (1 - β * h) * ‖Y j.1 ω - z₀‖ ^ 2 + (2 * b + 2 * h * ‖ψ z₀‖ ^ 2) * h := fun ω ↦
        norm_step_sq_le hψ hh.le hdissip (Y j.1 ω)
      have hint_rhs : Integrable
          (fun ω ↦ (1 - β * h) * ‖Y j.1 ω - z₀‖ ^ 2 + (2 * b + 2 * h * ‖ψ z₀‖ ^ 2) * h) P :=
        (hY_sq.const_mul (1 - β * h)).add (integrable_const _)
      have hle := integral_mono (hv_sq_int j) hint_rhs hpt
      rw [integral_add (hY_sq.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, smul_eq_mul, probReal_univ, one_mul] at hle
      exact hle
    dsimp [C_h]; linarith
  have h_geom : ∀ k ≤ N, ∫ ω, ‖Y k ω - z₀‖ ^ 2 ∂P ≤
      (1 - β * h) ^ k * ∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P + (C_h / β) * (1 - (1 - β * h) ^ k) := fun k ↦ by
    induction k with
    | zero => intro _; simp [Y]
    | succ k ih =>
      intro hkN
      let j : Fin N := ⟨k, hkN⟩
      have h1 := h_step_l2 j
      have h2 := ih (Nat.le_of_lt hkN)
      have h3 := mul_le_mul_of_nonneg_left h2 hβh_nn
      have hid : (1 - β * h) * ((1 - β * h) ^ k * ∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P +
            (C_h / β) * (1 - (1 - β * h) ^ k)) + C_h * h =
          (1 - β * h) ^ (k + 1) * ∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P +
            (C_h / β) * (1 - (1 - β * h) ^ (k + 1)) := by
        have hβne : β ≠ 0 := hβ_pos.ne'
        field_simp [hβne]; ring
      change ∫ ω, ‖Y (k + 1) ω - z₀‖ ^ 2 ∂P ≤
        (1 - β * h) * ∫ ω, ‖Y k ω - z₀‖ ^ 2 ∂P + C_h * h at h1
      exact h1.trans (by linarith [hid])
  have h_unif : ∀ k ≤ N, ∫ ω, ‖Y k ω - z₀‖ ^ 2 ∂P ≤
      ∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P + (k : ℝ) * h * C_h := fun k ↦ by
    induction k with
    | zero => intro _; simp [Y]
    | succ k ih =>
      intro hkN
      let j : Fin N := ⟨k, hkN⟩
      have h1 := h_step_l2 j
      have h2 := ih (Nat.le_of_lt hkN)
      have h_nonneg : 0 ≤ ∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P + (k : ℝ) * h * C_h :=
        add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      have h3 : (1 - β * h) * ∫ ω, ‖Y k ω - z₀‖ ^ 2 ∂P ≤
          1 * (∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P + (k : ℝ) * h * C_h) :=
        mul_le_mul hβh_le h2 (integral_nonneg fun _ ↦ sq_nonneg _) zero_le_one
      push_cast; linarith
  refine ⟨hY_mem, h_geom, h_unif, fun {c} hc hAc ↦ ?_⟩
  let d : Fin N → Ω → ℝ := fun j ω ↦ ⟪v j ω, η j ω⟫_ℝ
  let M_mart : ℕ → Ω → ℝ := fun k ω ↦ ∑ j : Fin N, if j.1 < k then d j ω else 0
  have hM := martingale_sq_and_kolmogorov_max hZ_ind hZ_meas hv_meas hv_mem hη_meas hη_mem hη_zero
    (fun j ↦ (hη_sq j).le)
  have hM_sq : ∫ ω, M_mart N ω ^ 2 ∂P ≤ Matrix.trace (Bᵀ * B) * ((N : ℝ) * h) *
      (∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P + 2 * ((N : ℝ) * h) * C_h) := by
    have hv_sum : ∑ j : Fin N, ∫ ω, ‖v j ω‖ ^ 2 ∂P ≤
        (N : ℝ) * (∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P + 2 * ((N : ℝ) * h) * C_h) := by
      have h_each : ∀ j : Fin N, ∫ ω, ‖v j ω‖ ^ 2 ∂P ≤
          ∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P + 2 * ((N : ℝ) * h) * C_h := fun j ↦ by
        have hYj_sq : Integrable (fun ω ↦ ‖Y j.1 ω - z₀‖ ^ 2) P :=
          (memLp_two_iff_integrable_sq_norm (hY_mem j.1 j.isLt.le).aestronglyMeasurable).mp
            (hY_mem j.1 j.isLt.le)
        have hv1 : ∫ ω, ‖v j ω‖ ^ 2 ∂P ≤
            (1 - β * h) * ∫ ω, ‖Y j.1 ω - z₀‖ ^ 2 ∂P + (2 * b + 2 * h * ‖ψ z₀‖ ^ 2) * h := by
          have hint_rhs : Integrable
              (fun ω ↦ (1 - β * h) * ‖Y j.1 ω - z₀‖ ^ 2 + (2 * b + 2 * h * ‖ψ z₀‖ ^ 2) * h) P :=
            (hYj_sq.const_mul (1 - β * h)).add (integrable_const _)
          have hle := integral_mono (hv_sq_int j) hint_rhs
            fun ω ↦ norm_step_sq_le hψ hh.le hdissip (Y j.1 ω)
          rw [integral_add (hYj_sq.const_mul _) (integrable_const _), integral_const_mul,
            integral_const, smul_eq_mul, probReal_univ, one_mul] at hle
          exact hle
        have hY1 : (1 - β * h) * ∫ ω, ‖Y j.1 ω - z₀‖ ^ 2 ∂P ≤
            ∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P + (N : ℝ) * h * C_h := by
          have := mul_le_mul hβh_le (h_unif j.1 j.isLt.le)
            (integral_nonneg fun _ ↦ sq_nonneg _) zero_le_one
          have hjn : (j.1 : ℝ) * h ≤ (N : ℝ) * h :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j.isLt.le) hh.le
          nlinarith
        have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero
          (fun h0 ↦ Fin.elim0 (h0 ▸ j)))
        have hhN : h ≤ (N : ℝ) * h := le_mul_of_one_le_left hh.le hN_ge1
        have h2b_le : 2 * b + 2 * h * ‖ψ z₀‖ ^ 2 ≤ C_h := by dsimp [C_h]; linarith
        nlinarith [mul_le_mul h2b_le hhN hh.le hCh_nn]
      calc ∑ j : Fin N, ∫ ω, ‖v j ω‖ ^ 2 ∂P
          ≤ ∑ _j : Fin N, (∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P + 2 * ((N : ℝ) * h) * C_h) :=
            Finset.sum_le_sum fun j _ ↦ h_each j
        _ = (N : ℝ) * (∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P + 2 * ((N : ℝ) * h) * C_h) := by simp [mul_add]
    have hm := hM.2.1
    change ∫ ω, M_mart N ω ^ 2 ∂P ≤ Matrix.trace (Bᵀ * B) * h * ∑ j : Fin N, ∫ ω, ‖v j ω‖ ^ 2 ∂P
      at hm
    calc ∫ ω, M_mart N ω ^ 2 ∂P
        ≤ Matrix.trace (Bᵀ * B) * h *
            ((N : ℝ) * (∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P + 2 * ((N : ℝ) * h) * C_h)) :=
          hm.trans (mul_le_mul_of_nonneg_left hv_sum (mul_nonneg htr_nn hh.le))
      _ = Matrix.trace (Bᵀ * B) * ((N : ℝ) * h) *
            (∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P + 2 * ((N : ℝ) * h) * C_h) := by ring
  have h_pt_k : ∀ ω, ∀ k ≤ N, ‖Y k ω - z₀‖ ^ 2 ≤
      ‖ξ ω - z₀‖ ^ 2 + (k : ℝ) * h * (2 * b + 2 * h * ‖ψ z₀‖ ^ 2) +
        (∑ j : Fin N, if j.1 < k then ‖η j ω‖ ^ 2 else 0) + 2 * M_mart k ω := fun ω k ↦ by
    induction k with
    | zero => intro _; simp [Y, M_mart]
    | succ k ih =>
      intro hkN
      let j₀ : Fin N := ⟨k, hkN⟩
      have hv_pt := norm_step_sq_le hψ hh.le hdissip (Y k ω)
      have h_sum_split : (∑ j : Fin N, if j.1 < k + 1 then ‖η j ω‖ ^ 2 else 0) =
          (∑ j : Fin N, if j.1 < k then ‖η j ω‖ ^ 2 else 0) + ‖η j₀ ω‖ ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        have h1 : (if j₀.1 < k + 1 then ‖η j₀ ω‖ ^ 2 else 0) = ‖η j₀ ω‖ ^ 2 := by simp [j₀]
        have h2 : ∑ j ∈ Finset.univ.erase j₀, (if j.1 < k + 1 then ‖η j ω‖ ^ 2 else 0) =
            ∑ j : Fin N, (if j.1 < k then ‖η j ω‖ ^ 2 else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), show (if j₀.1 < k then
              ‖η j₀ ω‖ ^ 2 else 0) = 0 by simp [j₀], zero_add]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : j.1 ≠ k := Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1
          simp [le_iff_eq_or_lt, hne]
        rw [h1, h2, add_comm]
      have hM_split : M_mart (k + 1) ω = M_mart k ω + d j₀ ω := by
        dsimp only [M_mart]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        have h1 : (if j₀.1 < k + 1 then d j₀ ω else 0) = d j₀ ω := by simp [j₀]
        have h2 : ∑ j ∈ Finset.univ.erase j₀, (if j.1 < k + 1 then d j ω else 0) =
            ∑ j : Fin N, (if j.1 < k then d j ω else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), show (if j₀.1 < k then
              d j₀ ω else 0) = 0 by simp [j₀], zero_add]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : j.1 ≠ k := Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1
          simp [le_iff_eq_or_lt, hne]
        rw [h1, h2, add_comm]
      have h_ih := ih (Nat.le_of_lt hkN)
      have h_y : (1 - β * h) * ‖Y k ω - z₀‖ ^ 2 ≤ ‖Y k ω - z₀‖ ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) hβh_le
      have h_eq := h_step_eq j₀ ω
      change ‖Y (k + 1) ω - z₀‖ ^ 2 = ‖v j₀ ω‖ ^ 2 + 2 * d j₀ ω + ‖η j₀ ω‖ ^ 2 at h_eq
      change ‖v j₀ ω‖ ^ 2 ≤ (1 - β * h) * ‖Y k ω - z₀‖ ^ 2 +
          (2 * b + 2 * h * ‖ψ z₀‖ ^ 2) * h at hv_pt
      push_cast; linarith
  let S_η : Ω → ℝ := fun ω ↦ ∑ j : Fin N, ‖η j ω‖ ^ 2
  have hsub : {ω | ∃ k ≤ N, c ^ 2 ≤ ‖Y k ω - z₀‖ ^ 2} ⊆
      {ω | c ^ 2 / 4 ≤ ‖ξ ω - z₀‖ ^ 2} ∪ {ω | c ^ 2 / 4 ≤ S_η ω} ∪
        {ω | ∃ k ≤ N, c ^ 2 / 8 ≤ |M_mart k ω|} := by
    intro ω ⟨k, hkN, hck⟩
    have hpt := h_pt_k ω k hkN
    have hsum_le : (∑ j : Fin N, if j.1 < k then ‖η j ω‖ ^ 2 else 0) ≤ S_η ω :=
      Finset.sum_le_sum fun j _ ↦ by split_ifs <;> simp
    have hkh : (k : ℝ) * h * (2 * b + 2 * h * ‖ψ z₀‖ ^ 2) ≤ c ^ 2 / 4 := by
      have h1 : (k : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN) hh.le
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hAc
    by_contra hnot
    simp only [mem_union, Set.mem_ofPred_eq, not_or, not_le, not_exists, not_and] at hnot
    have hM_lt := hnot.2 k hkN
    have hM_le : M_mart k ω ≤ |M_mart k ω| := le_abs_self _
    linarith [hnot.1.1, hnot.1.2]
  have hS_int : Integrable S_η P := integrable_finsetSum _ fun j _ ↦ hη_sq_int j
  have hS_sum : ∫ ω, S_η ω ∂P = Matrix.trace (Bᵀ * B) * ((N : ℝ) * h) := by
    simp only [S_η]; rw [integral_finsetSum _ fun j _ ↦ hη_sq_int j]
    simp_rw [hη_sq]; simp; ring
  have hξ_sq_int : Integrable (fun ω ↦ ‖ξ ω - z₀‖ ^ 2) P := by
    have hY0 : MemLp (fun ω ↦ ξ ω - z₀) 2 P := by
      simpa only [Y, eulerGridState_zero] using hY_mem 0 (Nat.zero_le _)
    exact (memLp_two_iff_integrable_sq_norm hY0.aestronglyMeasurable).mp hY0
  have hc2 : 0 < c ^ 2 / 4 := by positivity
  have hc8 : 0 < c ^ 2 / 8 := by positivity
  have hm1 : P.real {ω | c ^ 2 / 4 ≤ ‖ξ ω - z₀‖ ^ 2} ≤
      4 / c ^ 2 * ∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P := by
    have := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hξ_sq_int (c ^ 2 / 4)
    rw [← le_div_iff₀' hc2] at this
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this.trans_eq (by ring)
  have hm2 : P.real {ω | c ^ 2 / 4 ≤ S_η ω} ≤
      4 / c ^ 2 * (Matrix.trace (Bᵀ * B) * ((N : ℝ) * h)) := by
    have := mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun ω ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hS_int (c ^ 2 / 4)
    rw [hS_sum, ← le_div_iff₀' hc2] at this
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this.trans_eq (by ring)
  have hm3 : P.real {ω | ∃ k ≤ N, c ^ 2 / 8 ≤ |M_mart k ω|} ≤
      64 / c ^ 4 * (Matrix.trace (Bᵀ * B) * ((N : ℝ) * h) *
        (∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P + 2 * ((N : ℝ) * h) * C_h)) := by
    have hkol := (hM.2.2 hc8).trans hM_sq
    rw [← le_div_iff₀' (pow_pos hc8 2)] at hkol
    exact hkol.trans_eq (by ring)
  have h_u1 := measureReal_union_le (μ := P)
    ({ω | c ^ 2 / 4 ≤ ‖ξ ω - z₀‖ ^ 2} ∪ {ω | c ^ 2 / 4 ≤ S_η ω})
    {ω | ∃ k ≤ N, c ^ 2 / 8 ≤ |M_mart k ω|}
  have h_u2 := measureReal_union_le (μ := P)
    {ω | c ^ 2 / 4 ≤ ‖ξ ω - z₀‖ ^ 2} {ω | c ^ 2 / 4 ≤ S_η ω}
  have hunion : P.real {ω | ∃ k ≤ N, c ^ 2 ≤ ‖Y k ω - z₀‖ ^ 2} ≤
      P.real {ω | c ^ 2 / 4 ≤ ‖ξ ω - z₀‖ ^ 2} + P.real {ω | c ^ 2 / 4 ≤ S_η ω} +
        P.real {ω | ∃ k ≤ N, c ^ 2 / 8 ≤ |M_mart k ω|} := by
    linarith [measureReal_mono (μ := P) hsub, h_u1, h_u2]
  linarith

end DiscreteEulerAnalysis

end Papers.arxiv_2403_19587

end
end
