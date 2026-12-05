module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tyurin, Kaja Gruntkowska, Peter
   Richtárik, "Freya PAGE: First Optimal Time Complexity for Large-Scale Nonconvex Finite-Sum
   Optimization with Heterogeneous Asynchronous Computations", arXiv:2405.15545,
   https://arxiv.org/abs/2405.15545. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_15545/README.md. -/

public import Papers.arxiv_2405_15545.Assumptions
public import Papers.arxiv_2405_15545.Sampling
public import Papers.arxiv_2405_15545.ParameterOptimization
public import Papers.arxiv_2405_15545.BatchCollection

/-! # Freya SGD: Non-Variance-Reduced Asynchronous Minibatch SGD Without Bounded Variance

Formalization of `Freya SGD` on a real Hilbert space `E`, its guarded stepsize and iteration
complexity via the Khaled–Richtárik weight recursion, asynchronous wall-clock time complexity and
optimal minibatch selection under worker bounds `τ`, and a counterexample on
`EuclideanSpace ℝ (Fin 1)` showing `[n]`-indexed `Δ^*` fails under standard Lean axioms.

## Main declarations
* **Trajectory & distribution**: `Papers.arxiv_2405_15545.freyaSGDState`, `freyaSGDWeight`,
  `freyaSGDWeight_pos`, `Papers.arxiv_2405_15545.freyaSGDPMF`, `deltaStar_sInf_nonneg`.
* **Stepsize & iteration bound**: `Papers.arxiv_2405_15545.sgdIterBound`, `sgdStepsizeENNReal`,
  `Papers.arxiv_2405_15545.sgdStepsize`, `sgdStepsize_eq_min`, `sgdStepsize_pos`,
  `sgdStepsize_bounds`.
* **Iteration & time complexity**: `Papers.arxiv_2405_15545.khaledWeight`,
  `khaled_weight_sum_ge`, `freyaSGD_step_descent`,
  `Papers.arxiv_2405_15545.freyaSGD_iter_complexity`, `freyaSGD_iter_complexity_sInf`,
  `freyaSGD_initial_stationary_of_small_optBatch`, `sgdIterBound_mul_equilTimeReal_le`,
  `freyaSGD_iter_time_le`, `Papers.arxiv_2405_15545.freyaSGD_time_complexity`,
  `Papers.arxiv_2405_15545.freyaSGD_optBatch_time_complexity`.
* **Counterexample**: `Papers.arxiv_2405_15545.not_freyaSGD_stationary_of_worker_deltaStar`.

## Source correspondence
From `neurips_2024.tex` (`arXiv:2405.15545v1`):
* `\label{algorithm:rennala_sgd}`, `\label{ass:local_lower_bound}`: `freyaSGDState`,
  `freyaSGDWeight`, `freyaSGDPMF`, `deltaStar_sInf_nonneg`.
* `\label{thm:sgd}`: `sgdIterBound`, `sgdStepsizeENNReal`, `sgdStepsize`, `sgdStepsize_eq_min`,
  `sgdStepsize_pos`, `sgdStepsize_bounds`, `khaledWeight`, `khaled_weight_sum_ge`,
  `freyaSGD_step_descent`, `freyaSGD_iter_complexity`, `freyaSGD_iter_complexity_sInf`.
* `\label{thm:rennala_sgd_indep}`: `freyaSGD_initial_stationary_of_small_optBatch`,
  `sgdIterBound_mul_equilTimeReal_le`, `freyaSGD_iter_time_le`, `freyaSGD_time_complexity`,
  `freyaSGD_optBatch_time_complexity`.

## Formalization Notes
In `neurips_2024.tex` (`arXiv:2405.15545v1`), Assumption
`\label{ass:local_lower_bound}` writes the component index range in `Δ^*` as `[n]` rather than
`[m]`. Indexing over `[m]` ensures `Δ^* ≥ 0` (`deltaStar_sInf_nonneg`), whereas
`not_freyaSGD_stationary_of_worker_deltaStar` constructs a quadratic finite sum on
`EuclideanSpace ℝ (Fin 1)` (`m = 2`, `n = 1`) satisfying all standing assumptions with exact infima
where the `[n]`-indexed value is `-10 < 0`, yielding a negative stepsize and non-convergence. -/

public section
open Finset
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_15545

section HilbertTrajectory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- `K`-step trajectory of `Freya SGD`: `x_{k+1} = x_k - γ • computeBatchOut f S x_k (ξ k)`. -/
noncomputable def freyaSGDState {m S : ℕ} (f : Fin m → E → ℝ) (γ : ℝ) (x0 : E) {K : ℕ}
    (ξ : Fin K → (Fin S → Fin m)) : Fin (K + 1) → E :=
  Fin.induction x0 (fun k xk ↦ xk - γ • computeBatchOut f S xk (ξ k))
/-- Unfolding equation for `freyaSGDState`. -/
theorem freyaSGDState_def {m S : ℕ} (f : Fin m → E → ℝ) (γ : ℝ) (x0 : E) {K : ℕ}
    (ξ : Fin K → (Fin S → Fin m)) : freyaSGDState f γ x0 ξ =
      Fin.induction x0 (fun k xk ↦ xk - γ • computeBatchOut f S xk (ξ k)) := by rfl
/-- Initial iterate of `freyaSGDState` is `x0`. -/
@[simp, grind =] theorem freyaSGDState_zero {m S : ℕ} (f : Fin m → E → ℝ) (γ : ℝ) (x0 : E) {K : ℕ}
    (ξ : Fin K → (Fin S → Fin m)) : freyaSGDState f γ x0 ξ 0 = x0 := by simp [freyaSGDState]
/-- Step recursion for `freyaSGDState`. -/
@[simp, grind =] theorem freyaSGDState_succ {m S : ℕ} (f : Fin m → E → ℝ) (γ : ℝ) (x0 : E) {K : ℕ}
    (ξ : Fin K → (Fin S → Fin m)) (k : Fin K) : freyaSGDState f γ x0 ξ k.succ =
      freyaSGDState f γ x0 ξ k.castSucc -
        γ • computeBatchOut f S (freyaSGDState f γ x0 ξ k.castSucc) (ξ k) := by simp [freyaSGDState]
private lemma freyaSGDState_congr_prefix {m S K : ℕ} (f : Fin m → E → ℝ) (γ : ℝ) (x0 : E) :
    ∀ (j : Fin (K + 1)) {ξ₁ ξ₂ : Fin K → (Fin S → Fin m)},
      (∀ i : Fin K, i.1 < j.1 → ξ₁ i = ξ₂ i) →
        freyaSGDState f γ x0 ξ₁ j = freyaSGDState f γ x0 ξ₂ j := by
  refine Fin.induction (fun _ ↦ by simp) (fun k ih ξ₁ ξ₂ hpref ↦ ?_)
  simp [ih (ξ₁ := ξ₁) (ξ₂ := ξ₂) fun i hi ↦ hpref i (Nat.lt_succ_of_lt hi),
    hpref k (Nat.lt_succ_self k.1)]
end HilbertTrajectory

/-- Uniform probability weight `((Fintype.card (Fin K → (Fin S → Fin m)) : ℕ) : ℝ)⁻¹`. -/
noncomputable def freyaSGDWeight (m S K : ℕ) : ℝ :=
  ((Fintype.card (Fin K → (Fin S → Fin m)) : ℕ) : ℝ)⁻¹
/-- Unfolding equation for `freyaSGDWeight`. -/
theorem freyaSGDWeight_def (m S K : ℕ) :
    freyaSGDWeight m S K = ((Fintype.card (Fin K → (Fin S → Fin m)) : ℕ) : ℝ)⁻¹ := by rfl
private lemma card_traj_pos {m : ℕ} (hm : 0 < m) (S K : ℕ) :
    0 < Fintype.card (Fin K → (Fin S → Fin m)) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  exact pow_pos (pow_pos hm S) K
/-- Strict positivity of `freyaSGDWeight m S K` when `0 < m`. -/
theorem freyaSGDWeight_pos {m : ℕ} (hm : 0 < m) (S K : ℕ) : 0 < freyaSGDWeight m S K :=
  inv_pos.2 (Nat.cast_pos.2 (card_traj_pos hm S K))
/-- Uniform probability mass function over `K`-step minibatch trajectories (`0 < m`). -/
noncomputable def freyaSGDPMF (m S K : ℕ) (hm : 0 < m) : PMF (Fin K → (Fin S → Fin m)) :=
  PMF.ofFintype (fun _ ↦ ((Fintype.card (Fin K → (Fin S → Fin m)) : ℝ≥0∞))⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.2 (card_traj_pos hm S K).ne') (ENNReal.natCast_ne_top _)])
/-- Evaluation of `freyaSGDPMF` at a trajectory `ξ`. -/
@[simp, grind =] theorem freyaSGDPMF_apply (m S K : ℕ) (hm : 0 < m) (ξ : Fin K → (Fin S → Fin m)) :
    freyaSGDPMF m S K hm ξ = ((Fintype.card (Fin K → (Fin S → Fin m)) : ℝ≥0∞))⁻¹ := by rfl
/-- Componentwise lower bounds imply `BddBelow` and `0 ≤ deltaStar` at the global infimum. -/
theorem deltaStar_sInf_nonneg {E : Type*} [Nonempty E] {m : ℕ} (hm : 0 < m) {f : Fin m → E → ℝ}
    {f_star_comp : Fin m → ℝ} (hlow : IsComponentLowerBounded f f_star_comp) :
    BddBelow (Set.range (TauCeti.finiteSumObj f)) ∧
      0 ≤ deltaStar (sInf (Set.range (TauCeti.finiteSumObj f))) f_star_comp := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm; have hlow' := isComponentLowerBounded_iff.1 hlow
  set B : ℝ := (m : ℝ)⁻¹ * ∑ i : Fin m, f_star_comp i
  have hB_le : ∀ x : E, B ≤ TauCeti.finiteSumObj f x := fun x ↦ by
    rw [TauCeti.finiteSumObj_def]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hlow' i x) (inv_nonneg.2 hm_pos.le)
  refine ⟨⟨B, by rintro _ ⟨x, rfl⟩; exact hB_le x⟩, ?_⟩
  rw [deltaStar_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
  exact sub_nonneg.2 (le_csInf (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hB_le x))

/-- Iteration complexity threshold `K_SGD` of `Freya SGD`. -/
noncomputable def sgdIterBound (S : ℕ) (delta0 L_minus L_max delta_star eps : ℝ) : ℝ :=
  (12 * delta0 * L_minus / eps) *
    max (max (1 - 1 / (S : ℝ)) (12 * L_max * delta0 / ((S : ℝ) * eps)))
      (4 * L_max * delta_star / ((S : ℝ) * eps))
/-- Unfolding equation for `sgdIterBound`. -/
theorem sgdIterBound_def (S : ℕ) (delta0 L_minus L_max delta_star eps : ℝ) :
    sgdIterBound S delta0 L_minus L_max delta_star eps = (12 * delta0 * L_minus / eps) *
      max (max (1 - 1 / (S : ℝ)) (12 * L_max * delta0 / ((S : ℝ) * eps)))
        (4 * L_max * delta_star / ((S : ℝ) * eps)) := by rfl
/-- Extended-real `Freya SGD` stepsize in `ℝ≥0∞`, guarding zero denominators via `a / 0 = ⊤`. -/
noncomputable def sgdStepsizeENNReal (S : ℕ) (delta0 L_minus L_max delta_star eps : ℝ) : ℝ≥0∞ :=
  let K_sgd := sgdIterBound S delta0 L_minus L_max delta_star eps
  min (min (ENNReal.ofReal (Real.sqrt S) / ENNReal.ofReal (Real.sqrt (L_minus * L_max * K_sgd)))
           (1 / ENNReal.ofReal (L_minus * (1 - 1 / (S : ℝ)))))
      (ENNReal.ofReal ((S : ℝ) * eps) / ENNReal.ofReal (4 * L_minus * L_max * delta_star))
/-- Unfolding equation for `sgdStepsizeENNReal`. -/
theorem sgdStepsizeENNReal_def (S : ℕ) (delta0 L_minus L_max delta_star eps : ℝ) :
    sgdStepsizeENNReal S delta0 L_minus L_max delta_star eps =
      let K_sgd := sgdIterBound S delta0 L_minus L_max delta_star eps
      min (min (ENNReal.ofReal (Real.sqrt S) / ENNReal.ofReal (Real.sqrt (L_minus * L_max * K_sgd)))
               (1 / ENNReal.ofReal (L_minus * (1 - 1 / (S : ℝ)))))
          (ENNReal.ofReal ((S : ℝ) * eps) /
            ENNReal.ofReal (4 * L_minus * L_max * delta_star)) := by rfl
/-- Real-valued guarded stepsize `γ` of `Freya SGD`. -/
noncomputable def sgdStepsize (S : ℕ) (delta0 L_minus L_max delta_star eps : ℝ) : ℝ :=
  (sgdStepsizeENNReal S delta0 L_minus L_max delta_star eps).toReal
/-- Unfolding equation for `sgdStepsize`. -/
theorem sgdStepsize_def (S : ℕ) (delta0 L_minus L_max delta_star eps : ℝ) :
    sgdStepsize S delta0 L_minus L_max delta_star eps =
      (sgdStepsizeENNReal S delta0 L_minus L_max delta_star eps).toReal := by rfl
private lemma ofReal_le_div_ofReal {a b c : ℝ} (hb : 0 < b) (h : a * c ≤ b) :
    ENNReal.ofReal a ≤ ENNReal.ofReal b / ENNReal.ofReal c := by
  rcases le_or_gt c 0 with hc | hc
  · rw [ENNReal.ofReal_eq_zero.2 hc, ENNReal.div_zero (ENNReal.ofReal_pos.2 hb).ne']; exact le_top
  · rw [← ENNReal.ofReal_div_of_pos hc]; exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hc).2 h)
private lemma toReal_mul_le_of_le_div (γ : ℝ≥0∞) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hle : γ ≤ ENNReal.ofReal b / ENNReal.ofReal c) : γ.toReal * c ≤ b := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [hb]
  · exact (mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal (div_nonneg hb hc)
      ((ENNReal.ofReal_div_of_pos hc_pos).symm ▸ hle)) hc).trans_eq (div_mul_cancel₀ b hc_pos.ne')
private lemma sgdIterBound_pos {S : ℕ} (hS : 1 ≤ S) {delta0 L_minus L_max : ℝ} (hd0 : 0 < delta0)
    (hLm : 0 < L_minus) (hLmax : 0 < L_max) (delta_star : ℝ) {eps : ℝ} (heps : 0 < eps) :
    0 < sgdIterBound S delta0 L_minus L_max delta_star eps := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.2 hS; rw [sgdIterBound_def]
  exact mul_pos (by positivity) ((by positivity : 0 < 12 * L_max * delta0 / (S * eps)).trans_le
    ((le_max_right _ _).trans (le_max_left _ _)))
private lemma sgdStepsizeENNReal_pos_and_ne_top {S : ℕ} (hS : 1 ≤ S)
    {delta0 L_minus L_max delta_star eps : ℝ} (hd0 : 0 < delta0) (hLm : 0 < L_minus)
    (hLmax : 0 < L_max) (heps : 0 < eps) :
    0 < sgdStepsizeENNReal S delta0 L_minus L_max delta_star eps ∧
      sgdStepsizeENNReal S delta0 L_minus L_max delta_star eps ≠ ⊤ := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.2 hS
  set K_sgd := sgdIterBound S delta0 L_minus L_max delta_star eps
  have hK_pos : 0 < K_sgd := sgdIterBound_pos hS hd0 hLm hLmax delta_star heps
  have hden1 : 0 < Real.sqrt (L_minus * L_max * K_sgd) := Real.sqrt_pos.2 (by positivity)
  have hr1_eq := (ENNReal.ofReal_div_of_pos (x := Real.sqrt S) hden1).symm
  have hr1_pos := hr1_eq ▸ ENNReal.ofReal_pos.2 (div_pos (Real.sqrt_pos.2 hS_pos) hden1)
  rw [sgdStepsizeENNReal_def]
  exact ⟨lt_min (lt_min hr1_pos (ENNReal.div_pos one_ne_zero ENNReal.ofReal_ne_top))
      (ENNReal.div_pos (ENNReal.ofReal_pos.2 (mul_pos hS_pos heps)).ne' ENNReal.ofReal_ne_top),
    (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (hr1_eq ▸ ENNReal.ofReal_lt_top)).ne⟩
/-- When `2 ≤ S` and `0 < delta_star`, `sgdStepsize` equals the minimum of the three real ratios. -/
theorem sgdStepsize_eq_min {S : ℕ} (hS : 2 ≤ S) {delta0 L_minus L_max delta_star eps : ℝ}
    (hd0 : 0 < delta0) (hLm : 0 < L_minus) (hLmax : 0 < L_max) (hds : 0 < delta_star)
    (heps : 0 < eps) : let K_sgd := sgdIterBound S delta0 L_minus L_max delta_star eps
    sgdStepsize S delta0 L_minus L_max delta_star eps =
      min (min (Real.sqrt S / Real.sqrt (L_minus * L_max * K_sgd))
               (1 / (L_minus * (1 - 1 / (S : ℝ)))))
          ((S : ℝ) * eps / (4 * L_minus * L_max * delta_star)) := by
  intro K_sgd; have hS_ge2 : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have hS_pos : (0 : ℝ) < S := by positivity
  have hK_pos : 0 < K_sgd := sgdIterBound_pos (by omega) hd0 hLm hLmax delta_star heps
  have hden1 : 0 < Real.sqrt (L_minus * L_max * K_sgd) := Real.sqrt_pos.2 (by positivity)
  have hden2 : 0 < L_minus * (1 - 1 / (S : ℝ)) :=
    mul_pos hLm (by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hS_ge2])
  have hden3 : 0 < 4 * L_minus * L_max * delta_star := by positivity
  rw [sgdStepsize_def, sgdStepsizeENNReal_def]; dsimp only
  rw [← ENNReal.ofReal_div_of_pos hden1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos hden2,
    ← ENNReal.ofReal_div_of_pos hden3, ← ENNReal.ofReal_min, ← ENNReal.ofReal_min,
    ENNReal.toReal_ofReal (le_min (le_min (by positivity) (by positivity)) (by positivity))]
/-- Strict positivity `0 < sgdStepsize` for `1 ≤ S` and positive `delta0, L_minus, L_max, eps`. -/
theorem sgdStepsize_pos {S : ℕ} (hS : 1 ≤ S) {delta0 L_minus L_max : ℝ} (hd0 : 0 < delta0)
    (hLm : 0 < L_minus) (hLmax : 0 < L_max) (delta_star : ℝ) {eps : ℝ} (heps : 0 < eps) :
    0 < sgdStepsize S delta0 L_minus L_max delta_star eps :=
  let ⟨hpos, htop⟩ := sgdStepsizeENNReal_pos_and_ne_top hS hd0 hLm hLmax heps
  ENNReal.toReal_pos hpos.ne' htop
/-- Key stepsize bounds for `γ = sgdStepsize` and `K_sgd = sgdIterBound`. -/
theorem sgdStepsize_bounds {S : ℕ} (hS : 1 ≤ S) {delta0 L_minus L_max delta_star eps : ℝ}
    (hd0 : 0 < delta0) (hLm : 0 < L_minus) (hLmax : 0 < L_max) (hds : 0 ≤ delta_star)
    (heps : 0 < eps) : let γ := sgdStepsize S delta0 L_minus L_max delta_star eps
    let K_sgd := sgdIterBound S delta0 L_minus L_max delta_star eps
    0 < γ ∧ L_minus * L_max * (γ ^ 2 / (S : ℝ)) * K_sgd ≤ 1 ∧ γ * L_minus * (1 - 1 / (S : ℝ)) ≤ 1 ∧
      γ * L_minus * L_max * (4 * delta_star / (S : ℝ)) ≤ eps ∧
      6 * delta0 / eps ≤ γ * (K_sgd / 2) := by
  intro γ K_sgd; set γE := sgdStepsizeENNReal S delta0 L_minus L_max delta_star eps
  have hγ_eq : γ = γE.toReal := rfl; have hS_pos : (0 : ℝ) < S := Nat.cast_pos.2 hS
  have h1S_nn : 0 ≤ 1 - 1 / (S : ℝ) := sub_nonneg.2 ((div_le_one hS_pos).2 (Nat.one_le_cast.2 hS))
  have hK_pos : 0 < K_sgd := sgdIterBound_pos hS hd0 hLm hLmax delta_star heps
  obtain ⟨hpos, htop⟩ :=
    sgdStepsizeENNReal_pos_and_ne_top (delta_star := delta_star) hS hd0 hLm hLmax heps
  refine ⟨ENNReal.toReal_pos hpos.ne' htop, ?_, ?_, ?_, ?_⟩
  · have hm1 := toReal_mul_le_of_le_div γE (Real.sqrt_nonneg S)
      (Real.sqrt_nonneg (L_minus * L_max * K_sgd))
      (by dsimp [γE]; rw [sgdStepsizeENNReal_def]; exact (min_le_left _ _).trans (min_le_left _ _))
    have hsq := (pow_le_pow_left₀ (mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)) hm1
      2).trans_eq (Real.sq_sqrt hS_pos.le)
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    exact (le_of_eq (show L_minus * L_max * (γ ^ 2 / S) * K_sgd =
      γE.toReal ^ 2 * (L_minus * L_max * K_sgd) / S by rw [hγ_eq]; ring)).trans
      ((div_le_one hS_pos).2 hsq)
  · simpa [hγ_eq, mul_assoc] using toReal_mul_le_of_le_div γE zero_le_one
      (mul_nonneg hLm.le h1S_nn) (by dsimp [γE]; rw [ENNReal.ofReal_one, sgdStepsizeENNReal_def]
                                     exact (min_le_left _ _).trans (min_le_right _ _))
  · have hm3 := toReal_mul_le_of_le_div γE (b := (S : ℝ) * eps)
      (c := 4 * L_minus * L_max * delta_star) (by positivity) (by positivity)
      (by dsimp [γE]; rw [sgdStepsizeENNReal_def]; exact min_le_right _ _)
    exact (le_of_eq (show γ * L_minus * L_max * (4 * delta_star / S) =
      γE.toReal * (4 * L_minus * L_max * delta_star) / S by rw [hγ_eq]; ring)).trans
      ((div_le_iff₀ hS_pos).2 (by linarith))
  · set M := max (max (1 - 1 / (S : ℝ)) (12 * L_max * delta0 / ((S : ℝ) * eps)))
      (4 * L_max * delta_star / ((S : ℝ) * eps))
    have hM2 : 12 * L_max * delta0 / ((S : ℝ) * eps) ≤ M :=
      (le_max_right _ _).trans (le_max_left _ _)
    have hM_pos : 0 < M := (by positivity : 0 < 12 * L_max * delta0 / ((S : ℝ) * eps)).trans_le hM2
    have hK_eq : K_sgd = (12 * delta0 * L_minus / eps) * M := rfl
    have hlow_enn : ENNReal.ofReal (1 / (L_minus * M)) ≤ γE := by
      dsimp [γE]; rw [sgdStepsizeENNReal_def]; refine le_min (le_min ?_ ?_) ?_
      · refine ofReal_le_div_ofReal (Real.sqrt_pos.2 hS_pos) ?_
        have hSM : 12 * L_max * delta0 / eps ≤ (S : ℝ) * M :=
          (div_le_iff₀ heps).2 (by linarith [(div_le_iff₀ (mul_pos hS_pos heps)).1 hM2])
        have hsq : L_minus * L_max * K_sgd ≤ (Real.sqrt S * (L_minus * M)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hS_pos.le, hK_eq]
          exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hSM
            (show 0 ≤ L_minus ^ 2 * M by positivity)).trans_eq (by ring))
        exact (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hsq).trans_eq
          (Real.sqrt_sq (by positivity))) (by positivity)).trans_eq
          (by field_simp [hLm.ne', hM_pos.ne'])
      · rw [← ENNReal.ofReal_one]; refine ofReal_le_div_ofReal zero_lt_one ?_
        exact (le_of_eq (show 1 / (L_minus * M) * (L_minus * (1 - 1 / S)) = (1 - 1 / S) / M by
          field_simp [hLm.ne'])).trans ((div_le_one hM_pos).2 ((le_max_left _ _).trans
          (le_max_left _ _)))
      · refine ofReal_le_div_ofReal (mul_pos hS_pos heps) ?_
        have hmul3 := (div_le_iff₀ (mul_pos hS_pos heps)).1 (le_max_right _ _ : _ ≤ M)
        exact (le_of_eq (show 1 / (L_minus * M) * (4 * L_minus * L_max * delta_star) =
          4 * L_max * delta_star / M by field_simp [hLm.ne'])).trans
          ((div_le_iff₀ hM_pos).2 (by linarith))
    have hle := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top htop).2 hlow_enn
    rw [ENNReal.toReal_ofReal (by positivity)] at hle
    exact (le_of_eq (by rw [hK_eq]; field_simp [hLm.ne', hM_pos.ne', heps.ne']; ring)).trans
      (mul_le_mul_of_nonneg_right hle (by positivity))

/-- Khaled–Richtárik geometric Lyapunov weight `((1 + a)⁻¹) ^ (k + 1)`. -/
noncomputable def khaledWeight (a : ℝ) (k : ℕ) : ℝ := ((1 + a)⁻¹) ^ (k + 1)
/-- Unfolding equation for `khaledWeight`. -/
theorem khaledWeight_def (a : ℝ) (k : ℕ) : khaledWeight a k = ((1 + a)⁻¹) ^ (k + 1) := by rfl
private lemma khaledWeight_pos {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 < khaledWeight a k := by
  rw [khaledWeight_def]; positivity
private lemma mul_sum_khaledWeight {a : ℝ} (ha : 0 ≤ a) (K : ℕ) :
    a * ∑ k ∈ Finset.range K, khaledWeight a k = 1 - ((1 + a)⁻¹) ^ K := by
  have h1a : 1 + a ≠ 0 := by linarith
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih, khaledWeight_def, pow_succ]
    have hstep : a * (1 + a)⁻¹ = 1 - (1 + a)⁻¹ := by field_simp [h1a]; ring
    linear_combination ((1 + a)⁻¹) ^ K * hstep
/-- Khaled–Richtárik geometric weight sum lower bound (`K_sgd / 2 ≤ ∑ k ∈ range K, w k`). -/
theorem khaled_weight_sum_ge {a K_sgd : ℝ} {K : ℕ} (ha : 0 ≤ a) (hK_sgd : 0 < K_sgd)
    (hKK : K_sgd ≤ (K : ℝ)) (haK : a * K_sgd ≤ 1) :
    K_sgd / 2 ≤ ∑ k ∈ Finset.range K, khaledWeight a k := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [khaledWeight_def, add_zero, inv_one, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]; linarith
  · have hbern : 1 + (K : ℝ) * a ≤ (1 + a) ^ K := by
      simpa [mul_comm] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ a) K
    have hK_nn : 0 ≤ (K : ℝ) := hK_sgd.le.trans hKK
    have h1Ka_pos : 0 < 1 + (K : ℝ) * a := by positivity
    have hinv_le := inv_pow (1 + a) K ▸ inv_anti₀ h1Ka_pos hbern
    have hnum_ge : ((K : ℝ) * a) / (1 + (K : ℝ) * a) ≤ 1 - ((1 + a)⁻¹) ^ K := by
      linarith [show 1 - (1 + (K : ℝ) * a)⁻¹ = ((K : ℝ) * a) / (1 + (K : ℝ) * a) by
        field_simp [h1Ka_pos.ne']; ring]
    have hfrac : a * (K_sgd / 2) ≤ ((K : ℝ) * a) / (1 + (K : ℝ) * a) := by
      rw [le_div_iff₀ h1Ka_pos]; linarith [show a * K_sgd ≤ (K : ℝ) * a by nlinarith,
        mul_le_mul_of_nonneg_right haK (mul_nonneg hK_nn ha_pos.le)]
    exact le_of_mul_le_mul_left (hfrac.trans (hnum_ge.trans_eq
      (mul_sum_khaledWeight ha_pos.le K).symm)) ha_pos

section HilbertComplexity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- One-step expected smooth descent inequality for `Freya SGD`. -/
theorem freyaSGD_step_descent {m S : ℕ} (hm : 0 < m) (hS : 1 ≤ S) {f : Fin m → E → ℝ}
    {L_minus f_star : ℝ} {L f_star_comp : Fin m → ℝ} {γ eps : ℝ}
    (hsmooth : IsSmoothLowerBounded f L_minus f_star) (hcomp : IsComponentSmooth f L)
    (hlow : IsComponentLowerBounded f f_star_comp) (hγ : 0 ≤ γ)
    (hγL : γ * L_minus * (1 - 1 / (S : ℝ)) ≤ 1)
    (hγΔ : γ * L_minus * maxSmoothConst hm L * (4 * deltaStar f_star f_star_comp / (S : ℝ)) ≤ eps)
    (x : E) : let a := L_minus * maxSmoothConst hm L * (γ ^ 2 / (S : ℝ))
    (γ / 2) * ‖gradient (TauCeti.finiteSumObj f) x‖ ^ 2 ≤
      (1 + a) * (TauCeti.finiteSumObj f x - f_star) - ((Fintype.card (Fin S → Fin m) : ℝ)⁻¹ *
        ∑ σ : Fin S → Fin m, (TauCeti.finiteSumObj f (x - γ • computeBatchOut f S x σ) - f_star)) +
        γ * eps / 4 := by
  intro a; obtain ⟨hLipF, _⟩ := isSmoothLowerBounded_iff.1 hsmooth
  have hcomp' := isComponentSmooth_iff.1 hcomp; have hS_pos : 0 < S := Nat.zero_lt_one.trans_le hS
  have hSR_pos : (0 : ℝ) < S := Nat.cast_pos.2 hS_pos
  set F := TauCeti.finiteSumObj f; set L_max := maxSmoothConst hm L
  set Δ := deltaStar f_star f_star_comp; set N : ℝ := (Fintype.card (Fin S → Fin m) : ℝ)
  have hN_pos : 0 < N := by dsimp [N]; rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
                            exact_mod_cast pow_pos hm S
  have hd : ∀ i : Fin m, DifferentiableAt ℝ (f i) x :=
    fun i ↦ PaperLib.Optimization.HasLipschitzGrad.differentiable (hcomp' i) x
  have havg_le : N⁻¹ * ∑ σ : Fin S → Fin m, (F (x - γ • computeBatchOut f S x σ) - f_star) ≤
      (F x - f_star) - γ * (N⁻¹ * ∑ σ : Fin S → Fin m, ⟪gradient F x, computeBatchOut f S x σ⟫) +
        (L_minus / 2 * γ ^ 2) * (N⁻¹ * ∑ σ : Fin S → Fin m, ‖computeBatchOut f S x σ‖ ^ 2) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦
      show F (x - γ • computeBatchOut f S x σ) - f_star ≤ (F x - f_star) -
          γ * ⟪gradient F x, computeBatchOut f S x σ⟫ + L_minus / 2 * γ ^ 2 *
          ‖computeBatchOut f S x σ‖ ^ 2 by
        linarith [PaperLib.Optimization.HasLipschitzGrad.apply_sub_smul_le hLipF x
          (computeBatchOut f S x σ) γ])
      (inv_nonneg.2 hN_pos.le)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]; dsimp [N]; field_simp [hN_pos.ne']
  rw [← inner_sum, ← real_inner_smul_right, computeBatchOut_unbiased hm hS_pos hd,
    real_inner_self_eq_norm_sq] at havg_le; have hsq_eq := computeBatchOut_sq_norm_eq hm hS_pos hd
  change N⁻¹ * ∑ σ : Fin S → Fin m, ‖computeBatchOut f S x σ‖ ^ 2 = (1 - (S : ℝ)⁻¹) *
    ‖gradient F x‖ ^ 2 + (S : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (f i) x‖ ^ 2) at hsq_eq
  have hLm_nn : 0 ≤ L_minus := hLipF.nonneg
  have hquad_le : (L_minus / 2 * γ ^ 2) * (N⁻¹ * ∑ σ, ‖computeBatchOut f S x σ‖ ^ 2) ≤
      (L_minus / 2 * γ ^ 2 * (1 - 1 / (S : ℝ))) * ‖gradient F x‖ ^ 2 +
        a * (F x - f_star) + γ * eps / 4 := by
    rw [hsq_eq, show (1 - (S : ℝ)⁻¹) = 1 - 1 / (S : ℝ) by rw [one_div]]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (avg_norm_gradient_sq_le_abc (f_star := f_star) hm hcomp hlow x) (inv_nonneg.2 hSR_pos.le))
      (show 0 ≤ L_minus / 2 * γ ^ 2 by positivity)
    have h2 : (L_minus / 2 * γ ^ 2) * ((S : ℝ)⁻¹ * (2 * L_max * Δ)) ≤ γ * eps / 4 :=
      (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hγΔ
        (show 0 ≤ γ / 4 by positivity)).trans_eq (by ring))
    linarith [show (L_minus / 2 * γ ^ 2) * ((S : ℝ)⁻¹ * (2 * L_max * (F x - f_star))) =
      a * (F x - f_star) by dsimp [a]; ring]
  linarith [mul_le_mul_of_nonneg_right (show γ / 2 ≤ γ - L_minus / 2 * γ ^ 2 * (1 - 1 / (S : ℝ)) by
    linarith [mul_le_mul_of_nonneg_left hγL hγ]) (sq_nonneg ‖gradient F x‖)]
private lemma avg_traj_step_le {m K : ℕ} (hm : 0 < m) (S : ℕ) (f : Fin m → E → ℝ) (γ : ℝ)
    (x0 : E) (k : Fin K) (u v : E → ℝ) (c : ℝ) (hstep : ∀ x : E, u x ≤
      (Fintype.card (Fin S → Fin m) : ℝ)⁻¹ * ∑ σ, v (x - γ • computeBatchOut f S x σ) + c) :
    freyaSGDWeight m S K * ∑ ξ : Fin K → (Fin S → Fin m), u (freyaSGDState f γ x0 ξ k.castSucc) ≤
      freyaSGDWeight m S K *
        ∑ ξ : Fin K → (Fin S → Fin m), v (freyaSGDState f γ x0 ξ k.succ) + c := by
  classical let Rest := {i : Fin K // i ≠ k} → (Fin S → Fin m)
  let e := Equiv.piSplitAt k (fun _ : Fin K ↦ Fin S → Fin m)
  set N_S : ℝ := (Fintype.card (Fin S → Fin m) : ℝ)
  have hNS_pos : 0 < N_S := by
    dsimp [N_S]; rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast pow_pos hm S
  let xBase : Rest → E := fun r ↦ freyaSGDState f γ x0 (e.symm (fun _ ↦ ⟨0, hm⟩, r)) k.castSucc
  have hx_eq : ∀ (σ : Fin S → Fin m) (r : Rest),
      freyaSGDState f γ x0 (e.symm (σ, r)) k.castSucc = xBase r := fun σ r ↦
    freyaSGDState_congr_prefix f γ x0 k.castSucc fun i hi ↦ by
      have hik : i ≠ k := fun h ↦ by subst h; exact Nat.lt_irrefl _ hi
      exact (congr_fun (congr_arg Prod.snd (e.apply_symm_apply (σ, r))) ⟨i, hik⟩).trans
        (congr_fun (congr_arg Prod.snd (e.apply_symm_apply (fun _ ↦ ⟨0, hm⟩, r))) ⟨i, hik⟩).symm
  have hξk : ∀ (σ : Fin S → Fin m) (r : Rest), e.symm (σ, r) k = σ :=
    fun σ r ↦ congr_arg Prod.fst (e.apply_symm_apply (σ, r))
  let Φ : (Fin K → (Fin S → Fin m)) → ℝ := fun ξ ↦
    v (freyaSGDState f γ x0 ξ k.succ) + c - u (freyaSGDState f γ x0 ξ k.castSucc)
  have hr_nn : ∀ r : Rest, 0 ≤ ∑ σ : Fin S → Fin m, Φ (e.symm (σ, r)) := fun r ↦ by
    have hsum : N_S⁻¹ * ∑ σ : Fin S → Fin m, Φ (e.symm (σ, r)) = (N_S⁻¹ * ∑ σ : Fin S → Fin m,
        v (xBase r - γ • computeBatchOut f S (xBase r) σ)) + c - u (xBase r) := by
      dsimp [Φ]; simp_rw [freyaSGDState_succ, hx_eq, hξk]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]; dsimp [N_S]; field_simp [hNS_pos.ne']
    exact nonneg_of_mul_nonneg_right (by rw [hsum]; linarith [hstep (xBase r)]) (inv_pos.2 hNS_pos)
  have htot_nn : 0 ≤ freyaSGDWeight m S K * ∑ ξ : Fin K → (Fin S → Fin m), Φ ξ :=
    mul_nonneg (freyaSGDWeight_pos hm S K).le (by
      rw [← Fintype.sum_equiv e.symm (fun p ↦ Φ (e.symm p)) Φ (fun _ ↦ rfl),
        Fintype.sum_prod_type_right]; exact Finset.sum_nonneg fun r _ ↦ hr_nn r)
  have hconst_w : freyaSGDWeight m S K * ∑ _ξ : Fin K → (Fin S → Fin m), c = c := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, freyaSGDWeight_def, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (card_traj_pos hm S K).ne'), one_mul]
  dsimp only [Φ] at htot_nn
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, mul_add, hconst_w] at htot_nn
  linarith
private lemma sum_fin_sub_succ {K : ℕ} (u : Fin (K + 1) → ℝ) :
    ∑ k : Fin K, (u k.castSucc - u k.succ) = u 0 - u (Fin.last K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]; have hprev := ih (fun j : Fin (K + 1) ↦ u j.castSucc)
    simp only [Fin.castSucc_zero] at hprev; simp_rw [Fin.succ_castSucc]; rw [hprev, Fin.succ_last]
    ring
/-- Iteration complexity of `Freya SGD`: after `K = max ⌈K_SGD⌉ 1` iterations with stepsize
`sgdStepsize`, both the Khaled–Richtárik weighted average and the minimum over `k : Fin K` of
expected squared gradient norms are at most `eps`. -/
theorem freyaSGD_iter_complexity {m S : ℕ} (hm : 0 < m) (hS : 1 ≤ S) {f : Fin m → E → ℝ}
    {L_minus f_star : ℝ} {L f_star_comp : Fin m → ℝ} {x0 : E} {delta0 eps : ℝ}
    (hsmooth : IsSmoothLowerBounded f L_minus f_star) (hcomp : IsComponentSmooth f L)
    (hlow : IsComponentLowerBounded f f_star_comp) (hdelta_star : 0 ≤ deltaStar f_star f_star_comp)
    (hdelta0 : TauCeti.finiteSumObj f x0 - f_star ≤ delta0) (heps : 0 < eps) :
    let L_max := maxSmoothConst hm L; let delta_star := deltaStar f_star f_star_comp
    let K_sgd := sgdIterBound S delta0 L_minus L_max delta_star eps; let K := max (Nat.ceil K_sgd) 1
    let γ := sgdStepsize S delta0 L_minus L_max delta_star eps
    let a := L_minus * L_max * (γ ^ 2 / (S : ℝ))
    ((∑ k : Fin K, khaledWeight a k.1)⁻¹ * ∑ k : Fin K, khaledWeight a k.1 *
        (freyaSGDWeight m S K * ∑ ξ : Fin K → (Fin S → Fin m),
          ‖gradient (TauCeti.finiteSumObj f) (freyaSGDState f γ x0 ξ k.castSucc)‖ ^ 2) ≤ eps) ∧
      ∃ k : Fin K, freyaSGDWeight m S K * ∑ ξ : Fin K → (Fin S → Fin m),
        ‖gradient (TauCeti.finiteSumObj f) (freyaSGDState f γ x0 ξ k.castSucc)‖ ^ 2 ≤ eps := by
  intro L_max delta_star K_sgd K γ a; obtain ⟨hLipF, hlowF⟩ := isSmoothLowerBounded_iff.1 hsmooth
  set F := TauCeti.finiteSumObj f; set G : Fin K → ℝ := fun k ↦ freyaSGDWeight m S K *
    ∑ ξ : Fin K → (Fin S → Fin m), ‖gradient F (freyaSGDState f γ x0 ξ k.castSucc)‖ ^ 2
  have hK1 : 1 ≤ K := le_max_right _ _
  have hLip_max := hcomp.hasLipschitzGrad_finiteSumObj.mono (avgSmoothConst_le_maxSmoothConst hm L)
  have hLm_nn : 0 ≤ L_minus := hLipF.nonneg; have hLmax_nn : 0 ≤ L_max := hLip_max.nonneg
  have hd0_nn : 0 ≤ delta0 := (hsmooth.sub_nonneg x0).trans hdelta0
  have ha_nn : 0 ≤ a := by dsimp [a]; positivity
  have hW_pos : 0 < ∑ k : Fin K, khaledWeight a k.1 :=
    Finset.sum_pos (fun k _ ↦ khaledWeight_pos ha_nn k.1) (Finset.univ_nonempty_iff.2 ⟨⟨0, hK1⟩⟩)
  suffices hweighted : (∑ k : Fin K, khaledWeight a k.1)⁻¹ * ∑ k, khaledWeight a k.1 * G k ≤ eps by
    refine ⟨hweighted, ?_⟩; by_contra! hgt
    have hlt : (∑ k : Fin K, khaledWeight a k.1) * eps < ∑ k, khaledWeight a k.1 * G k := by
      rw [Finset.sum_mul]; exact Finset.sum_lt_sum_of_nonempty
        (Finset.univ_nonempty_iff.2 ⟨⟨0, hK1⟩⟩) fun k _ ↦
          mul_lt_mul_of_pos_left (hgt k) (khaledWeight_pos ha_nn k.1)
    linarith [(inv_mul_le_iff₀ hW_pos).1 hweighted]
  by_cases h0 : TauCeti.HasLipschitzGrad 0 F (gradient F)
  · have hzero : ∀ x : E, ‖gradient F x‖ ^ 2 = 0 := fun x ↦ le_antisymm
      (by linarith [PaperLib.Optimization.HasLipschitzGrad.norm_grad_sq_le_two_mul_sub h0 hlowF x])
      (sq_nonneg _)
    simp [G, hzero, heps.le]
  · have hLm_pos : 0 < L_minus := lt_of_le_of_ne hLm_nn fun h ↦ h0 (h ▸ hLipF)
    have hLmax_pos : 0 < L_max := lt_of_le_of_ne hLmax_nn fun h ↦ h0 (h ▸ hLip_max)
    rcases eq_or_lt_of_le hd0_nn with hd0_zero | hd0_pos
    · have hK_eq1 : K = 1 := by
        have hK0 : K_sgd = 0 := by dsimp [K_sgd]; rw [sgdIterBound_def, ← hd0_zero]; ring
        dsimp [K]; simp [hK0]
      have hgx0 := PaperLib.Optimization.HasLipschitzGrad.norm_grad_sq_le_two_mul_sub hLipF hlowF x0
      have hx0_zero := le_antisymm (by nlinarith) (sq_nonneg ‖gradient F x0‖)
      have hG0 : ∀ k : Fin K, G k = 0 := fun k ↦ by
        dsimp only [G]
        rw [show k.castSucc = 0 from Fin.ext (by simp only [Fin.val_castSucc, Fin.val_zero]; omega)]
        simp [hx0_zero]
      simp [hG0, heps.le]
    · obtain ⟨hγ_pos, haK, hγL, hγΔ, h6⟩ :=
        sgdStepsize_bounds hS hd0_pos hLm_pos hLmax_pos hdelta_star heps
      have hK_sgd_pos : 0 < K_sgd := sgdIterBound_pos hS hd0_pos hLm_pos hLmax_pos _ heps
      have hKK : K_sgd ≤ (K : ℝ) := (Nat.le_ceil K_sgd).trans (Nat.cast_le.2 (le_max_left _ _))
      set D : Fin (K + 1) → ℝ := fun j ↦ freyaSGDWeight m S K *
        ∑ ξ : Fin K → (Fin S → Fin m), (F (freyaSGDState f γ x0 ξ j) - f_star)
      have h1a_pos : 0 < 1 + a := by linarith
      have hstep_w : ∀ k : Fin K, khaledWeight a k.1 * ((γ / 2) * G k) ≤
          (((1 + a)⁻¹) ^ k.1 * D k.castSucc - ((1 + a)⁻¹) ^ (k.1 + 1) * D k.succ) +
            khaledWeight a k.1 * (γ * eps / 4) := fun k ↦ by
        have hst := avg_traj_step_le hm S f γ x0 k
          (fun x ↦ (γ / 2) * ‖gradient F x‖ ^ 2 - (1 + a) * (F x - f_star))
          (fun y ↦ -(F y - f_star)) (γ * eps / 4) fun x ↦ by
            have hd := freyaSGD_step_descent hm hS hsmooth hcomp hlow hγ_pos.le hγL hγΔ x
            dsimp only at hd; rw [Finset.sum_neg_distrib, mul_neg]; linarith
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_neg_distrib,
          mul_sub, mul_neg, mul_left_comm (freyaSGDWeight m S K) (γ / 2),
          mul_left_comm (freyaSGDWeight m S K) (1 + a)] at hst
        have hmul := mul_le_mul_of_nonneg_left
          (show (γ / 2) * G k ≤ (1 + a) * D k.castSucc - D k.succ + γ * eps / 4 by linarith)
          (khaledWeight_pos ha_nn k.1).le
        have hcancel : khaledWeight a k.1 * (1 + a) = ((1 + a)⁻¹) ^ k.1 := by
          rw [khaledWeight_def, pow_succ, mul_assoc, inv_mul_cancel₀ h1a_pos.ne', mul_one]
        rw [mul_add, mul_sub, ← mul_assoc (khaledWeight a k.1) (1 + a), hcancel] at hmul
        nth_rw 2 [khaledWeight_def] at hmul; exact hmul
      have htel : ∑ k : Fin K, (((1 + a)⁻¹) ^ k.1 * D k.castSucc -
          ((1 + a)⁻¹) ^ (k.1 + 1) * D k.succ) = D 0 - ((1 + a)⁻¹) ^ K * D (Fin.last K) := by
        simpa using sum_fin_sub_succ (fun j : Fin (K + 1) ↦ ((1 + a)⁻¹) ^ j.1 * D j)
      have hD0 : D 0 ≤ delta0 := by
        dsimp [D]; rw [Finset.sum_congr rfl fun ξ _ ↦ by rw [freyaSGDState_zero],
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, freyaSGDWeight_def, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 (card_traj_pos hm S K).ne'), one_mul]; exact hdelta0
      have hDK_nn : 0 ≤ ((1 + a)⁻¹) ^ K * D (Fin.last K) :=
        mul_nonneg (by positivity) (mul_nonneg (freyaSGDWeight_pos hm S K).le
          (Finset.sum_nonneg fun ξ _ ↦ hsmooth.sub_nonneg _))
      have hsum_ineq : (γ / 2) * ∑ k : Fin K, khaledWeight a k.1 * G k ≤
          delta0 + (∑ k : Fin K, khaledWeight a k.1) * (γ * eps / 4) := by
        have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hstep_w k
        rw [show ∑ k : Fin K, khaledWeight a k.1 * ((γ / 2) * G k) =
            (γ / 2) * ∑ k : Fin K, khaledWeight a k.1 * G k by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
          Finset.sum_add_distrib, htel, ← Finset.sum_mul] at h1; linarith
      have hW_ge : K_sgd / 2 ≤ ∑ k : Fin K, khaledWeight a k.1 := by
        rw [Fin.sum_univ_eq_sum_range]; exact khaled_weight_sum_ge ha_nn hK_sgd_pos hKK haK
      have hd0_bound : delta0 ≤ (eps / 4) * (γ * ∑ k : Fin K, khaledWeight a k.1) := by
        linarith [(div_le_iff₀ heps).1 (h6.trans (mul_le_mul_of_nonneg_left hW_ge hγ_pos.le))]
      exact (inv_mul_le_iff₀ hW_pos).2 (le_of_mul_le_mul_left (show (γ / 2) *
        ∑ k : Fin K, khaledWeight a k.1 * G k ≤ (γ / 2) * ((∑ k : Fin K, khaledWeight a k.1) * eps)
          by nlinarith [mul_pos hγ_pos hW_pos]) (by positivity))
/-- Unconditional corollary of `freyaSGD_iter_complexity` at `f_star = sInf (Set.range F)`. -/
theorem freyaSGD_iter_complexity_sInf {m S : ℕ} (hm : 0 < m) (hS : 1 ≤ S) {f : Fin m → E → ℝ}
    {L_minus : ℝ} {L f_star_comp : Fin m → ℝ} {x0 : E} {delta0 eps : ℝ}
    (hLip : TauCeti.HasLipschitzGrad L_minus
      (TauCeti.finiteSumObj f) (gradient (TauCeti.finiteSumObj f)))
    (hcomp : IsComponentSmooth f L) (hlow : IsComponentLowerBounded f f_star_comp)
    (hdelta0 : TauCeti.finiteSumObj f x0 - sInf (Set.range (TauCeti.finiteSumObj f)) ≤ delta0)
    (heps : 0 < eps) :
    let f_star := sInf (Set.range (TauCeti.finiteSumObj f)); let L_max := maxSmoothConst hm L
    let delta_star := deltaStar f_star f_star_comp
    let K_sgd := sgdIterBound S delta0 L_minus L_max delta_star eps; let K := max (Nat.ceil K_sgd) 1
    let γ := sgdStepsize S delta0 L_minus L_max delta_star eps
    let a := L_minus * L_max * (γ ^ 2 / (S : ℝ))
    ((∑ k : Fin K, khaledWeight a k.1)⁻¹ * ∑ k : Fin K, khaledWeight a k.1 *
        (freyaSGDWeight m S K * ∑ ξ : Fin K → (Fin S → Fin m),
          ‖gradient (TauCeti.finiteSumObj f) (freyaSGDState f γ x0 ξ k.castSucc)‖ ^ 2) ≤ eps) ∧
      ∃ k : Fin K, freyaSGDWeight m S K * ∑ ξ : Fin K → (Fin S → Fin m),
        ‖gradient (TauCeti.finiteSumObj f) (freyaSGDState f γ x0 ξ k.castSucc)‖ ^ 2 ≤ eps :=
  let ⟨hbdd, hds_nn⟩ := deltaStar_sInf_nonneg hm hlow
  freyaSGD_iter_complexity hm hS
    (isSmoothLowerBounded_iff.2 ⟨hLip, fun x ↦ csInf_le hbdd ⟨x, rfl⟩⟩) hcomp hlow hds_nn hdelta0
    heps
/-- When `(L_max / eps) * (delta0 + delta_star) ≤ 1 / 2`, `x0` is already `eps`-stationary. -/
theorem freyaSGD_initial_stationary_of_small_optBatch {m : ℕ} (hm : 0 < m) {f : Fin m → E → ℝ}
    {L_minus f_star : ℝ} {L f_star_comp : Fin m → ℝ} {x0 : E} {delta0 eps : ℝ}
    (hsmooth : IsSmoothLowerBounded f L_minus f_star) (hcomp : IsComponentSmooth f L)
    (hdelta_star : 0 ≤ deltaStar f_star f_star_comp)
    (hdelta0 : TauCeti.finiteSumObj f x0 - f_star ≤ delta0) (heps : 0 < eps)
    (hsmall : (maxSmoothConst hm L / eps) * (delta0 + deltaStar f_star f_star_comp) ≤ 1 / 2) :
    ‖gradient (TauCeti.finiteSumObj f) x0‖ ^ 2 ≤ eps := by
  obtain ⟨_, hlowF⟩ := isSmoothLowerBounded_iff.1 hsmooth
  have hLip_max := hcomp.hasLipschitzGrad_finiteSumObj.mono (avgSmoothConst_le_maxSmoothConst hm L)
  have hLmax_nn : 0 ≤ maxSmoothConst hm L := hLip_max.nonneg
  have h2 : 2 * maxSmoothConst hm L * (delta0 + deltaStar f_star f_star_comp) ≤ eps :=
    (le_of_eq (by field_simp [heps.ne'])).trans ((mul_le_mul_of_nonneg_left hsmall
      (show 0 ≤ 2 * eps by positivity)).trans_eq (by ring))
  nlinarith [PaperLib.Optimization.HasLipschitzGrad.norm_grad_sq_le_two_mul_sub hLip_max hlowF x0]
private lemma initial_stationary_of_iterBound_lt_one {m S : ℕ} (hm : 0 < m) (hS : 1 ≤ S)
    {f : Fin m → E → ℝ} {L_minus f_star : ℝ} {L : Fin m → ℝ} {x0 : E} {delta0 delta_star eps : ℝ}
    (hsmooth : IsSmoothLowerBounded f L_minus f_star) (hcomp : IsComponentSmooth f L)
    (hdelta0 : TauCeti.finiteSumObj f x0 - f_star ≤ delta0) (heps : 0 < eps)
    (hlt : sgdIterBound S delta0 L_minus (maxSmoothConst hm L) delta_star eps < 1) :
    ‖gradient (TauCeti.finiteSumObj f) x0‖ ^ 2 ≤ eps := by
  by_contra! hgt; obtain ⟨hLipF, hlowF⟩ := isSmoothLowerBounded_iff.1 hsmooth
  set L_max := maxSmoothConst hm L
  have hLip_max := hcomp.hasLipschitzGrad_finiteSumObj.mono (avgSmoothConst_le_maxSmoothConst hm L)
  have hLm_nn : 0 ≤ L_minus := hLipF.nonneg; have hLmax_nn : 0 ≤ L_max := hLip_max.nonneg
  have hg_Lm : eps < 2 * L_minus * delta0 := by
    nlinarith [PaperLib.Optimization.HasLipschitzGrad.norm_grad_sq_le_two_mul_sub hLipF hlowF x0]
  have hg_Lmax : eps < 2 * L_max * delta0 := by
    nlinarith [PaperLib.Optimization.HasLipschitzGrad.norm_grad_sq_le_two_mul_sub hLip_max hlowF x0]
  have hfac1 : 6 < 12 * delta0 * L_minus / eps := (lt_div_iff₀ heps).2 (by linarith)
  have hmax_ge : (1 / 2 : ℝ) ≤ max (max (1 - 1 / (S : ℝ)) (12 * L_max * delta0 / ((S : ℝ) * eps)))
      (4 * L_max * delta_star / ((S : ℝ) * eps)) := by
    rcases eq_or_lt_of_le hS with rfl | hS2
    · refine (le_of_lt ?_).trans ((le_max_right _ _).trans (le_max_left _ _))
      simp only [Nat.cast_one, one_mul]; exact (lt_div_iff₀ heps).2 (by linarith)
    · have hS_ge2 : (2 : ℝ) ≤ S := by exact_mod_cast hS2
      exact (show (1 / 2 : ℝ) ≤ 1 - 1 / (S : ℝ) by
        linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hS_ge2]).trans
        ((le_max_left _ _).trans (le_max_left _ _))
  rw [sgdIterBound_def] at hlt; nlinarith
/-- Product `sgdIterBound * equilTimeReal` is at most `144 * sgdTimeBound`. -/
theorem sgdIterBound_mul_equilTimeReal_le {n S : ℕ} (hn : 0 < n) (hS : 1 ≤ S)
    {delta0 L_minus L_max delta_star eps : ℝ} (hd0 : 0 ≤ delta0) (hLm : 0 ≤ L_minus)
    (hLmax : 0 ≤ L_max) (hds : 0 ≤ delta_star) (heps : 0 < eps) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) :
    sgdIterBound S delta0 L_minus L_max delta_star eps * equilTimeReal hn (S : ℝ) τ ≤
      144 * sgdTimeBound hn (S : ℝ) delta0 L_minus L_max delta_star eps τ := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.2 hS
  have h1S_nn := sub_nonneg.2 ((div_le_one hS_pos).2 (Nat.one_le_cast.2 hS))
  have heq : 12 * ((L_max / (eps * (S : ℝ))) * (delta0 + delta_star)) =
      12 * L_max * delta0 / ((S : ℝ) * eps) + 4 * L_max * delta_star / ((S : ℝ) * eps) +
        8 * L_max * delta_star / ((S : ℝ) * eps) := by field_simp [hS_pos.ne', heps.ne']; ring
  have hmax_le : max (max (1 - 1 / (S : ℝ)) (12 * L_max * delta0 / ((S : ℝ) * eps)))
      (4 * L_max * delta_star / ((S : ℝ) * eps)) ≤
      12 * (1 - 1 / (S : ℝ) + (L_max / (eps * (S : ℝ))) * (delta0 + delta_star)) := by
    have hnn : 0 ≤ 12 * L_max * delta0 / ((S : ℝ) * eps) ∧
      0 ≤ 4 * L_max * delta_star / ((S : ℝ) * eps) ∧
      0 ≤ 8 * L_max * delta_star / ((S : ℝ) * eps) := ⟨by positivity, by positivity, by positivity⟩
    exact max_le (max_le (by linarith) (by linarith)) (by linarith)
  rw [sgdIterBound_def, sgdTimeBound_def]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le (by positivity))
    (equilTimeReal_nonneg hn hS_pos.le hτ)).trans_eq (by ring)
/-- Total wall-clock time of `⌈K_SGD⌉` asynchronous `ComputeBatch` calls when `1 ≤ K_SGD`. -/
theorem freyaSGD_iter_time_le {n S : ℕ} (hn : 0 < n) (hS : 1 ≤ S)
    {delta0 L_minus L_max delta_star eps : ℝ} (hd0 : 0 ≤ delta0) (hLm : 0 ≤ L_minus)
    (hLmax : 0 ≤ L_max) (hds : 0 ≤ delta_star) (heps : 0 < eps)
    (hK1 : 1 ≤ sgdIterBound S delta0 L_minus L_max delta_star eps) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) {d : ℕ → AsyncSchedule n}
    (hd : ∀ k i q, d k i q ≤ ENNReal.ofReal (τ i)) :
    let K_sgd := sgdIterBound S delta0 L_minus L_max delta_star eps
    ∑ k ∈ Finset.range (Nat.ceil K_sgd), (batchFinishTime (d k) S).toReal ≤
      288 * sgdTimeBound hn (S : ℝ) delta0 L_minus L_max delta_star eps τ := by
  intro K_sgd
  have hstep : ∀ k : ℕ, (batchFinishTime (d k) S).toReal ≤ equilTimeReal hn (S : ℝ) τ := fun k ↦ by
    have hsharp := computeBatch_finishTime_le_sharp hn S (hd k)
    rw [← ENNReal.ofReal_natCast S, equilTime_ofReal hn (Nat.cast_nonneg S) hτ] at hsharp
    exact ENNReal.toReal_le_of_le_ofReal (equilTimeReal_nonneg hn (Nat.cast_nonneg S) hτ) hsharp
  have hceil_le : (Nat.ceil K_sgd : ℝ) ≤ 2 * K_sgd := by
    linarith [(Nat.ceil_lt_add_one (zero_le_one.trans hK1)).le]
  exact ((Finset.sum_le_sum fun k (_ : k ∈ Finset.range (Nat.ceil K_sgd)) ↦ hstep k).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])).trans
    ((mul_le_mul_of_nonneg_right hceil_le (equilTimeReal_nonneg hn (Nat.cast_nonneg S) hτ)).trans
      ((le_of_eq (mul_assoc _ _ _)).trans ((mul_le_mul_of_nonneg_left
        (sgdIterBound_mul_equilTimeReal_le hn hS hd0 hLm hLmax hds heps hτ) (by norm_num)).trans_eq
        (by ring))))
/-- End-to-end asynchronous wall-clock time complexity of `Freya SGD` (`≤ 288 * sgdTimeBound`). -/
theorem freyaSGD_time_complexity {n m S : ℕ} (hn : 0 < n) (hm : 0 < m) (hS : 1 ≤ S)
    {f : Fin m → E → ℝ} {L_minus f_star : ℝ} {L f_star_comp : Fin m → ℝ} {x0 : E} {delta0 eps : ℝ}
    (hsmooth : IsSmoothLowerBounded f L_minus f_star) (hcomp : IsComponentSmooth f L)
    (hlow : IsComponentLowerBounded f f_star_comp) (hdelta_star : 0 ≤ deltaStar f_star f_star_comp)
    (hdelta0 : TauCeti.finiteSumObj f x0 - f_star ≤ delta0) (heps : 0 < eps) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) {d : ℕ → AsyncSchedule n}
    (hd : ∀ k i q, d k i q ≤ ENNReal.ofReal (τ i)) :
    let L_max := maxSmoothConst hm L; let delta_star := deltaStar f_star f_star_comp
    let γ := sgdStepsize S delta0 L_minus L_max delta_star eps
    ∃ K : ℕ, (∑ k ∈ Finset.range K, (batchFinishTime (d k) S).toReal ≤
        288 * sgdTimeBound hn (S : ℝ) delta0 L_minus L_max delta_star eps τ) ∧
      ∃ k : Fin (K + 1), freyaSGDWeight m S K * ∑ ξ : Fin K → (Fin S → Fin m),
        ‖gradient (TauCeti.finiteSumObj f) (freyaSGDState f γ x0 ξ k)‖ ^ 2 ≤ eps := by
  intro L_max delta_star γ; obtain ⟨hLipF, _⟩ := isSmoothLowerBounded_iff.1 hsmooth
  have hcomp' := isComponentSmooth_iff.1 hcomp
  set K_sgd := sgdIterBound S delta0 L_minus L_max delta_star eps
  have hd0_nn := (hsmooth.sub_nonneg x0).trans hdelta0; have hLm_nn := hLipF.nonneg
  have hLmax_nn : 0 ≤ L_max := maxSmoothConst_nonneg hm fun i ↦ (hcomp' i).nonneg
  rcases lt_or_ge K_sgd 1 with hlt1 | hge1
  · refine ⟨0, ?_, ⟨0, ?_⟩⟩
    · simp only [Finset.range_zero, Finset.sum_empty]; have hS_pos := Nat.cast_pos (α := ℝ).2 hS
      have h1S_nn := sub_nonneg.2 ((div_le_one hS_pos).2 (Nat.one_le_cast.2 hS))
      have ht_nn := equilTimeReal_nonneg hn hS_pos.le hτ; rw [sgdTimeBound_def]; positivity
    · have hcard1 : Fintype.card (Fin 0 → (Fin S → Fin m)) = 1 := by simp
      rw [freyaSGDWeight_def, hcard1]; simp only [Nat.cast_one, inv_one, one_mul,
        freyaSGDState_zero, Finset.sum_const, Finset.card_univ, hcard1, one_smul]
      exact initial_stationary_of_iterBound_lt_one hm hS hsmooth hcomp hdelta0 heps hlt1
  · refine ⟨Nat.ceil K_sgd,
      freyaSGD_iter_time_le hn hS hd0_nn hLm_nn hLmax_nn hdelta_star heps hge1 hτ hd, ?_⟩
    have hceil_ge1 := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (zero_lt_one.trans_le hge1)).ne'
    have hex := (freyaSGD_iter_complexity hm hS hsmooth hcomp hlow hdelta_star hdelta0 heps).2
    rw [show max (Nat.ceil K_sgd) 1 = Nat.ceil K_sgd from max_eq_left hceil_ge1] at hex
    obtain ⟨k, hk⟩ := hex; exact ⟨k.castSucc, hk⟩
/-- Optimal integer minibatch choice `S = ⌈S^*⌉` for `Freya SGD` when `1 / 2 < S^*`. -/
theorem freyaSGD_optBatch_time_complexity {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {f : Fin m → E → ℝ} {L_minus f_star : ℝ} {L f_star_comp : Fin m → ℝ} {x0 : E} {delta0 eps : ℝ}
    (hsmooth : IsSmoothLowerBounded f L_minus f_star) (hcomp : IsComponentSmooth f L)
    (hlow : IsComponentLowerBounded f f_star_comp) (hdelta_star : 0 ≤ deltaStar f_star f_star_comp)
    (hdelta0 : TauCeti.finiteSumObj f x0 - f_star ≤ delta0) (heps : 0 < eps)
    (hS_star : (1 / 2 : ℝ) < (maxSmoothConst hm L / eps) * (delta0 + deltaStar f_star f_star_comp))
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i) {d : ℕ → AsyncSchedule n}
    (hd : ∀ k i q, d k i q ≤ ENNReal.ofReal (τ i)) :
    let L_max := maxSmoothConst hm L; let delta_star := deltaStar f_star f_star_comp
    let S_star := (L_max / eps) * (delta0 + delta_star); let S : ℕ := Nat.ceil S_star
    let γ := sgdStepsize S delta0 L_minus L_max delta_star eps
    (∃ K : ℕ, (∑ k ∈ Finset.range K, (batchFinishTime (d k) S).toReal ≤
        1728 * ((delta0 * L_minus / eps) * equilTimeReal hn S_star τ)) ∧
      ∃ k : Fin (K + 1), freyaSGDWeight m S K * ∑ ξ : Fin K → (Fin S → Fin m),
        ‖gradient (TauCeti.finiteSumObj f) (freyaSGDState f γ x0 ξ k)‖ ^ 2 ≤ eps) ∧
    (sgdTimeBound hn S_star delta0 L_minus L_max delta_star eps τ ≤
      (2 * delta0 * L_minus / eps) * equilTimeReal hn S_star τ) ∧
    (∀ S' : ℕ, 1 ≤ S' → (1 / 2 : ℝ) * ((delta0 * L_minus / eps) * equilTimeReal hn S_star τ) ≤
      sgdTimeBound hn (S' : ℝ) delta0 L_minus L_max delta_star eps τ) := by
  intro L_max delta_star S_star S γ; obtain ⟨hLipF, _⟩ := isSmoothLowerBounded_iff.1 hsmooth
  have hd0_nn := (hsmooth.sub_nonneg x0).trans hdelta0; have hLm_nn := hLipF.nonneg
  have hS_star_pos : 0 < S_star := (by norm_num : (0 : ℝ) < 1 / 2).trans hS_star
  have hS1 : 1 ≤ S := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hS_star_pos).ne'
  have hSR_pos : (0 : ℝ) < S := Nat.cast_pos.2 hS1; have hle_ceil : S_star ≤ S := Nat.le_ceil _
  have ht_ceil : equilTimeReal hn (S : ℝ) τ ≤ 3 * equilTimeReal hn S_star τ := by
    have hmul := mul_le_mul_of_nonneg_left (div_mul_equilTimeReal_le hn hS_star_pos hle_ceil hτ)
      (div_nonneg hSR_pos.le hS_star_pos.le)
    have h1 : ((S : ℝ) / S_star) * ((S_star / (S : ℝ)) * equilTimeReal hn (S : ℝ) τ) =
        equilTimeReal hn (S : ℝ) τ := by field_simp [hSR_pos.ne', hS_star_pos.ne']
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hS_star_pos).2
      (show (S : ℝ) ≤ 3 * S_star by linarith [(Nat.ceil_lt_add_one hS_star_pos.le).le]))
      (equilTimeReal_nonneg hn hS_star_pos.le hτ)]
  have hT_ceil : sgdTimeBound hn (S : ℝ) delta0 L_minus L_max delta_star eps τ ≤
      6 * ((delta0 * L_minus / eps) * equilTimeReal hn S_star τ) := by
    rw [sgdTimeBound_def]
    have hratio_le1 : (L_max / (eps * (S : ℝ))) * (delta0 + delta_star) ≤ 1 :=
      (show (L_max / (eps * (S : ℝ))) * (delta0 + delta_star) = S_star / (S : ℝ) by
        dsimp [S_star]; field_simp [heps.ne', hSR_pos.ne']) ▸ (div_le_one hSR_pos).2 hle_ceil
    have h1 := mul_le_mul (show 1 - 1 / (S : ℝ) + (L_max / (eps * (S : ℝ))) *
        (delta0 + delta_star) ≤ 2 by linarith [one_div_pos.2 hSR_pos]) ht_ceil
      (equilTimeReal_nonneg hn hSR_pos.le hτ) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left h1 (div_nonneg (mul_nonneg hd0_nn hLm_nn) heps.le)]
  obtain ⟨K, htime, hstat⟩ :=
    freyaSGD_time_complexity hn hm hS1 hsmooth hcomp hlow hdelta_star hdelta0 heps hτ hd
  exact ⟨⟨K, htime.trans (by linarith), hstat⟩,
    sgdTimeBound_opt_le hn hS_star hd0_nn hLm_nn heps hτ,
    fun S' hS' ↦ half_mul_sgdTimeBound_opt_le hn hS' hS_star hd0_nn hLm_nn heps hτ⟩
end HilbertComplexity

private noncomputable def typoQuad : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ
  | ⟨0, _⟩ => fun x ↦ ‖x‖ ^ 2 / 2 + 10 | ⟨1, _⟩ => fun x ↦ ‖x‖ ^ 2 / 2 + (-10)
private lemma hasLipschitzGrad_typoQuad (i : Fin 2) :
    TauCeti.HasLipschitzGrad 1 (typoQuad i) id := by
  obtain ⟨hnn, hfd, hlip⟩ := TauCeti.hasLipschitzGrad_iff.1
    (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 1)))
  fin_cases i <;> exact TauCeti.hasLipschitzGrad_iff.2 ⟨hnn, fun x ↦ (hfd x).add_const _, hlip⟩
private lemma finiteSumObj_typoQuad (x : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.finiteSumObj typoQuad x = ‖x‖ ^ 2 / 2 := by
  rw [TauCeti.finiteSumObj_def, Fin.sum_univ_two]; simp only [typoQuad, Nat.cast_ofNat]; ring
private lemma bddBelow_and_sInf_half_norm_sq_add (c : ℝ) :
    BddBelow (Set.range fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / 2 + c) ∧
      sInf (Set.range fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / 2 + c) = c :=
  let hbdd : BddBelow (Set.range fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / 2 + c) :=
    ⟨c, by rintro _ ⟨x, rfl⟩; linarith [sq_nonneg ‖x‖]⟩
  ⟨hbdd, le_antisymm (csInf_le hbdd ⟨0, by simp⟩)
    (le_csInf (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ by rw [← hx]; linarith [sq_nonneg ‖x‖])⟩
/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` (`m = 2`, `n = 1`) satisfying `IsLargeDataset 2 1`
and all standing assumptions with exact infima: `deltaStar = 0`, whereas `[n]`-indexed `Δ^* = -10`,
making `γ_worker = -1 / 20 < 0` and every iterate satisfy `‖gradient F x_j‖ ^ 2 ≥ 4 > 1`. -/
theorem not_freyaSGD_stationary_of_worker_deltaStar :
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) (x0 : EuclideanSpace ℝ (Fin 1)),
      let f_star := sInf (Set.range (TauCeti.finiteSumObj f))
      let f_star_comp : Fin 2 → ℝ := fun i ↦ sInf (Set.range (f i))
      let delta_star_worker : ℝ := (1 : ℝ)⁻¹ * ∑ i : Fin 1, (f_star - f_star_comp ⟨i.1, by omega⟩)
      let K_sgd_worker : ℝ := sgdIterBound 2 2 1 1 delta_star_worker 1
      let γ_worker := min (min (Real.sqrt 2 / Real.sqrt (1 * 1 * K_sgd_worker))
        (1 / (1 * (1 - 1 / (2 : ℝ))))) ((2 : ℝ) * 1 / (4 * 1 * 1 * delta_star_worker))
      IsLargeDataset 2 1 ∧ BddBelow (Set.range (TauCeti.finiteSumObj f)) ∧
        (∀ i : Fin 2, BddBelow (Set.range (f i))) ∧ IsSmoothLowerBounded f 1 f_star ∧
        IsComponentSmooth f (fun _ : Fin 2 ↦ 1) ∧
        maxSmoothConst (by decide : 0 < 2) (fun _ : Fin 2 ↦ 1) = 1 ∧
        IsComponentLowerBounded f f_star_comp ∧ TauCeti.finiteSumObj f x0 - f_star = 2 ∧
        deltaStar f_star f_star_comp = 0 ∧ delta_star_worker = -10 ∧ γ_worker = -(1 / 20 : ℝ) ∧
        ∀ (K : ℕ) (j : Fin (K + 1)) (ξ : Fin K → (Fin 2 → Fin 2)),
          4 ≤ ‖gradient (TauCeti.finiteSumObj f) (freyaSGDState f γ_worker x0 ξ j)‖ ^ 2 := by
  let x0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (2 : ℝ)
  refine ⟨typoQuad, x0, ?_⟩; have hx0_norm : ‖x0‖ = 2 := by simp [x0]
  have hgrad_i := fun (i : Fin 2) x ↦
    PaperLib.Optimization.HasLipschitzGrad.gradient_eq (hasLipschitzGrad_typoQuad i) x
  have hgrad_F : ∀ x : EuclideanSpace ℝ (Fin 1), gradient (TauCeti.finiteSumObj typoQuad) x = x :=
    fun x ↦ (funext finiteSumObj_typoQuad) ▸
      PaperLib.Optimization.HasLipschitzGrad.gradient_eq
        (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 1))) x
  have hfF : TauCeti.finiteSumObj typoQuad = fun x ↦ ‖x‖ ^ 2 / 2 + 0 :=
    funext fun x ↦ by rw [finiteSumObj_typoQuad, add_zero]
  have hf0_eq : typoQuad 0 = fun x ↦ ‖x‖ ^ 2 / 2 + 10 := rfl
  have hf1_eq : typoQuad 1 = fun x ↦ ‖x‖ ^ 2 / 2 + (-10) := rfl
  obtain ⟨hbdd_F, hf_star⟩ := hfF ▸ bddBelow_and_sInf_half_norm_sq_add 0
  obtain ⟨hbdd_0, hf0_star⟩ := hf0_eq ▸ bddBelow_and_sInf_half_norm_sq_add 10
  obtain ⟨hbdd_1, hf1_star⟩ := hf1_eq ▸ bddBelow_and_sInf_half_norm_sq_add (-10)
  have hbdd_comp : ∀ i : Fin 2, BddBelow (Set.range (typoQuad i)) :=
    fun i ↦ by fin_cases i; exacts [hbdd_0, hbdd_1]
  have hcomp : IsComponentSmooth typoQuad (fun _ ↦ 1) := isComponentSmooth_iff.2 fun i ↦ by
    rw [show gradient (typoQuad i) = id from funext (hgrad_i i)]; exact hasLipschitzGrad_typoQuad i
  have hmax : maxSmoothConst (by decide : 0 < 2) (fun _ : Fin 2 ↦ 1) = 1 :=
    le_antisymm (by rw [maxSmoothConst_def]; exact Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (le_maxSmoothConst (by decide : 0 < 2) (fun _ : Fin 2 ↦ 1) 0)
  have hsmooth_F : IsSmoothLowerBounded typoQuad 1
      (sInf (Set.range (TauCeti.finiteSumObj typoQuad))) := by
    rw [hf_star, isSmoothLowerBounded_iff]; exact ⟨(show avgSmoothConst (fun _ : Fin 2 ↦ (1 : ℝ)) =
      1 by rw [avgSmoothConst_def]; norm_num) ▸ hcomp.hasLipschitzGrad_finiteSumObj,
      fun x ↦ by rw [finiteSumObj_typoQuad]; positivity⟩
  have hlow_comp := isComponentLowerBounded_iff (f := typoQuad).2 fun i x ↦
    csInf_le (hbdd_comp i) ⟨x, rfl⟩
  dsimp only; set dsw : ℝ := (1 : ℝ)⁻¹ * ∑ i : Fin 1,
    (sInf (Set.range (TauCeti.finiteSumObj typoQuad)) - sInf (Set.range (typoQuad ⟨i.1, by omega⟩)))
  have hdsw : dsw = -10 := by dsimp [dsw]; rw [Fin.sum_univ_one, hf_star]; simpa using hf0_star
  set Kw : ℝ := sgdIterBound 2 2 1 1 dsw 1
  have hKw_nn : 0 ≤ Kw := by dsimp [Kw]; rw [sgdIterBound_def, hdsw]; norm_num
  set γw : ℝ := min (min (Real.sqrt 2 / Real.sqrt (1 * 1 * Kw)) (1 / (1 * (1 - 1 / (2 : ℝ)))))
    ((2 : ℝ) * 1 / (4 * 1 * 1 * dsw))
  have hγw : γw = -(1 / 20 : ℝ) := by
    dsimp [γw]; rw [hdsw, show (2 : ℝ) * 1 / (4 * 1 * 1 * (-10 : ℝ)) = -(1 / 20 : ℝ) by norm_num]
    exact min_eq_right
      ((by norm_num : -(1 / 20 : ℝ) ≤ 0).trans (le_min (by positivity) (by norm_num)))
  have hbatch : ∀ (x : EuclideanSpace ℝ (Fin 1)) (σ : Fin 2 → Fin 2),
      computeBatchOut typoQuad 2 x σ = x := fun x _ ↦ by
    rw [computeBatchOut_apply, Fin.sum_univ_two, hgrad_i, hgrad_i, id_eq, ← two_smul ℝ x, smul_smul]
    norm_num
  have htraj : ∀ (K : ℕ) (ξ : Fin K → (Fin 2 → Fin 2)) (j : Fin (K + 1)),
      freyaSGDState typoQuad γw x0 ξ j = ((1 - γw) ^ j.1) • x0 := fun K ξ ↦
    Fin.induction (by simp) fun k ih ↦ by
      rw [freyaSGDState_succ, hbatch, ih, Fin.val_castSucc, Fin.val_succ, pow_succ', smul_smul,
        ← sub_smul]; congr 1; ring
  refine ⟨by simp, hbdd_F, hbdd_comp, hsmooth_F, hcomp, hmax, hlow_comp,
    by rw [hf_star, finiteSumObj_typoQuad, hx0_norm]; norm_num,
    by rw [deltaStar_def, Fin.sum_univ_two, hf_star, hf0_star, hf1_star]; norm_num,
    hdsw, hγw, fun K j ξ ↦ ?_⟩
  rw [hgrad_F, htraj K ξ j, hγw, show (1 - -(1 / 20 : ℝ)) = 21 / 20 by norm_num, norm_smul,
    Real.norm_of_nonneg (by positivity), hx0_norm, mul_pow]
  nlinarith [show (1 : ℝ) ≤ (21 / 20 : ℝ) ^ j.1 from one_le_pow₀ (by norm_num)]
end Papers.arxiv_2405_15545
