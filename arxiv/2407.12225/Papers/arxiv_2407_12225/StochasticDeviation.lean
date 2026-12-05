module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarpour, Zishun Liu, Yongxin Chen,
   "Probabilistic Reachability Analysis of Stochastic Control Systems", arXiv:2407.12225 (v1),
   https://arxiv.org/abs/2407.12225v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12225.ExpectationBound
public import Papers.arxiv_2407_12225.SubGaussianAMGF

import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.MultiDriverIto
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Probabilistic Bound on Stochastic Deviation (`arXiv:2407.12225v1`, Section V-C)

Section V-C of Jafarpour, Liu, and Chen (`arXiv:2407.12225v1`): AMGF exponential bound
`\eqref{eq: E(Phi)<=}`, Theorem 1 (`\label{thm: sto vib}`, `\eqref{eq: thm1}`) in the special case
`c_t ≡ 0` and general case via exponential scaling `\eqref{eq:associate-deterministic_tx}`–
`\eqref{eq:stochastic_tx}`, and time-invariant specialization `\eqref{eq:timeinvariant}`.

## Main declarations

* `Papers.arxiv_2407_12225.expectation_amgf_sub_le_of_zero_rate`: AMGF expectation bound
  `\mathbb{E}[\Phi_{n,\lambda}(X_t - x_t)] \le \exp(\lambda^2 \Psi_t / 2)` for `c_t ≡ 0`.
* `Papers.arxiv_2407_12225.thm_stochastic_deviation_zero_rate`: special case `c_t ≡ 0` of
  Theorem 1.
* `Papers.arxiv_2407_12225.thm_stochastic_deviation`: Theorem 1,
  high-probability stochastic deviation bound `\eqref{eq: thm1}` for arbitrary integrable `c_t`.
* `Papers.arxiv_2407_12225.remark_time_invariant_deviation`,
  `Papers.arxiv_2407_12225.remark_time_invariant_deviation_zero`: Remark V.1
  (`\eqref{eq:timeinvariant}`) for nonzero and zero constant rates.
* `Papers.arxiv_2407_12225.thm_stochastic_deviation_dim_one_zero_rate`,
  `Papers.arxiv_2407_12225.thm_stochastic_deviation_dim_one`,
  `Papers.arxiv_2407_12225.stochDevBound_dim_one_le`: dimension-1 Hoeffding refinement
  (`main.tex:433`).

## Source correspondence

* `main.tex` (`arXiv:2407.12225v1`, Section V-C & `main.tex:433`):
  * `\eqref{eq: E(Phi)<=}`: `expectation_amgf_sub_le_of_zero_rate`.
  * `\label{thm: sto vib}`, `\eqref{eq: thm1}`, `\eqref{eq:associate-deterministic_tx}`,
    `\eqref{eq:stochastic_tx}`: `thm_stochastic_deviation_zero_rate`, `thm_stochastic_deviation`.
  * `\eqref{eq:timeinvariant}`: `remark_time_invariant_deviation`,
    `remark_time_invariant_deviation_zero`.
  * `main.tex:433`: `thm_stochastic_deviation_dim_one_zero_rate`,
    `thm_stochastic_deviation_dim_one`, `stochDevBound_dim_one_le`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory Matrix ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal Pointwise Topology

namespace Papers.arxiv_2407_12225

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Sph (n : ℕ) := Metric.sphere (0 : Euc n) 1

private lemma isPred_det {Ω E : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    [NormedAddCommGroup E] (z : ℝ≥0 → E) (hz : Continuous z) :
    IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ z s) :=
  (show StronglyAdapted ℱ (fun s (_ : Ω) ↦ z s) from
    fun _ ↦ stronglyMeasurable_const).isStronglyPredictable_of_continuous fun _ ↦ hz

private lemma isPred_clm {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Z : ℝ≥0 → Ω → E} (hZ : IsStronglyPredictable ℱ Z) (L : E →L[ℝ] F) :
    IsStronglyPredictable ℱ (fun s ω ↦ L (Z s ω)) :=
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; L.continuous.comp_stronglyMeasurable hZ

private lemma lbi_norm_sq_diff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredIndepPreBrownian ℱ W P} {f : Euc n → Euc p → ℝ≥0 → Euc n}
    {g : ℝ≥0 → Euc n → Matrix (Fin n) (Fin m) ℝ} {u : ℝ≥0 → Euc p} {x₀ : Euc n}
    {x : ℝ≥0 → Euc n} {X : ℝ≥0 → Ω → Euc n} (hx : IsDetTrajectory f u x₀ x)
    (hX : IsStochTrajectory hW f g u x₀ X) (j : Fin m) : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ 2 * ∑ i : Fin n, (X s ω - x s).ofLp i * g s (X s ω) i j) := by
  classical
  have := hW.isProbabilityMeasure
  have hZ_pred : IsStronglyPredictable ℱ (fun s ω ↦ X s ω - x s) :=
    hX.isStronglyPredictable.sub (isPred_det x hx.continuous)
  have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω - x s) :=
    hX.ae_continuous.mono fun _ h ↦ h.sub hx.continuous
  have hsum : ∀ s : Finset (Fin n), LocallyBrownianIntegrable ℱ P
      (fun t ω ↦ ∑ i ∈ s, (X t ω - x t).ofLp i * g t (X t ω) i j) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P)
        (ξ := fun _ ↦ (0 : ℝ))).mpr stronglyMeasurable_zero
    | insert i s' hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact ((hX.locallyBrownianIntegrable_diffusion i j).mul_continuous_predictable
        (isPred_clm hZ_pred (EuclideanSpace.proj (𝕜 := ℝ) i))
        (hZ_cont.mono fun _ hω ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hω)).add ih
  have h2 := (hsum Finset.univ).const_mul 2
  exact h2.congr_prod h2.isStronglyPredictable (fun _ ↦ .of_forall fun _ ↦ rfl)

private lemma ae_quad_drift_int {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredIndepPreBrownian ℱ W P} {f : Euc n → Euc p → ℝ≥0 → Euc n}
    {g : ℝ≥0 → Euc n → Matrix (Fin n) (Fin m) ℝ} {u : ℝ≥0 → Euc p} {x₀ : Euc n}
    {x : ℝ≥0 → Euc n} {X : ℝ≥0 → Ω → Euc n} (hx : IsDetTrajectory f u x₀ x)
    (hX : IsStochTrajectory hW f g u x₀ X) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ 2 * ⟪X s ω - x s, f (X s ω) (u s) s - f (x s) (u s) s⟫_ℝ +
        Matrix.trace ((g s (X s ω))ᵀ * g s (X s ω))) (Set.Iic T) nnvolume := by
  filter_upwards [hX.ae_continuous, hX.ae_integrableOn_drift T,
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      (hX.locallyBrownianIntegrable_diffusion i j).ae_integrableOn_sq] with ω hcX hdrift hgsq
  have hd : IntegrableOn (fun s ↦ f (X s ω) (u s) s - f (x s) (u s) s) (Set.Icc 0 T) nnvolume := by
    rw [IntegrableOn, nnvolume_restrict_Icc_eq_Iic]; exact hdrift.sub (hx.integrableOn T)
  have hcZ := (hcX.sub hx.continuous).continuousOn (s := Set.Icc 0 T)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcZ.norm
  have h1 : IntegrableOn (fun s ↦ 2 * ⟪X s ω - x s, f (X s ω) (u s) s - f (x s) (u s) s⟫_ℝ)
      (Set.Iic T) nnvolume := by
    rw [IntegrableOn, ← nnvolume_restrict_Icc_eq_Iic, ← IntegrableOn]
    refine (hd.norm.const_mul (2 * max M 0)).mono'
      (((hcZ.aestronglyMeasurable measurableSet_Icc).inner hd.aestronglyMeasurable).const_mul 2)
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    have hMs : ‖X s ω - x s‖ ≤ max M 0 :=
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM s hs)).trans (le_max_left M 0)
    nlinarith [abs_real_inner_le_norm (X s ω - x s) (f (X s ω) (u s) s - f (x s) (u s) s),
      norm_nonneg (f (X s ω) (u s) s - f (x s) (u s) s)]
  have h2 : IntegrableOn (fun s ↦ Matrix.trace ((g s (X s ω))ᵀ * g s (X s ω)))
      (Set.Iic T) nnvolume := by
    simp_rw [trace_transpose_mul_self_eq_sum_sq]; rw [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hgsq i j T
  exact h1.add h2

private lemma amgf_drift_bound {n p m : ℕ} [NeZero n]
    {f : Euc n → Euc p → ℝ≥0 → Euc n} {g : ℝ≥0 → Euc n → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (Euc p)} {σ : ℝ≥0 → ℝ} (hA : HasBoundedSystemRates f g 𝒰 (fun _ ↦ 0) σ)
    {u : ℝ≥0 → Euc p} (hu_mem : ∀ τ, u τ ∈ 𝒰) (lam : ℝ) (r : ℝ≥0) (z x_r : Euc n) :
    deriv (amgfRadialProfile n lam) (‖z - x_r‖ ^ 2) *
        (2 * ⟪z - x_r, f z (u r) r - f x_r (u r) r⟫_ℝ + Matrix.trace ((g r z)ᵀ * g r z)) +
      (1 / 2 : ℝ) * deriv (deriv (amgfRadialProfile n lam)) (‖z - x_r‖ ^ 2) *
        (∑ j : Fin m, (2 * ∑ i : Fin n, (z - x_r).ofLp i * g r z i j) ^ 2) ≤
      (lam ^ 2 * (σ r) ^ 2 / 2) * amgf n lam (z - x_r) := by
  let g_rad := amgfRadialProfile n lam
  let v : Euc n := z - x_r
  let col : Fin m → Euc n := fun j ↦ WithLp.toLp 2 (fun i ↦ g r z i j)
  have hinner_col (j : Fin m) : ⟪v, col j⟫_ℝ = ∑ i : Fin n, v.ofLp i * g r z i j := by
    simp [PiLp.inner_apply, col, RCLike.inner_apply, mul_comm]
  have htr : Matrix.trace ((g r z)ᵀ * g r z) = ∑ j : Fin m, ‖col j‖ ^ 2 := by
    rw [trace_transpose_mul_self_eq_sum_sq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [col, Real.norm_eq_abs]
  have hsplit : deriv g_rad (‖v‖ ^ 2) *
        (2 * ⟪v, f z (u r) r - f x_r (u r) r⟫_ℝ + Matrix.trace ((g r z)ᵀ * g r z)) +
      (1 / 2 : ℝ) * deriv (deriv g_rad) (‖v‖ ^ 2) *
        (∑ j : Fin m, (2 * ∑ i : Fin n, v.ofLp i * g r z i j) ^ 2) =
      deriv g_rad (‖v‖ ^ 2) * (2 * ⟪v, f z (u r) r - f x_r (u r) r⟫_ℝ) +
      (1 / 2 : ℝ) * ∑ j : Fin m, (2 * deriv g_rad (‖v‖ ^ 2) * ‖col j‖ ^ 2 +
        4 * deriv (deriv g_rad) (‖v‖ ^ 2) * ⟪v, col j⟫_ℝ ^ 2) := by
    rw [htr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum_sq : (∑ j : Fin m, (2 * ∑ i : Fin n, v.ofLp i * g r z i j) ^ 2) =
        4 * ∑ j : Fin m, ⟪v, col j⟫_ℝ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hinner_col j]; ring
    rw [hsum_sq]; ring
  have hdrift : deriv g_rad (‖v‖ ^ 2) * (2 * ⟪v, f z (u r) r - f x_r (u r) r⟫_ℝ) ≤ 0 := by
    have h1 : 0 ≤ deriv g_rad (‖v‖ ^ 2) := deriv_amgfRadialProfile_nonneg n lam (sq_nonneg _)
    have h2 : ⟪v, f z (u r) r - f x_r (u r) r⟫_ℝ ≤ 0 :=
      (hA.inner_drift_sub_le (t := r) (hu_mem r) z x_r).trans_eq (zero_mul _)
    nlinarith
  have hcol_int (j : Fin m) : Integrable (fun ℓ : Sph n ↦
      lam ^ 2 * ⟪(ℓ : Euc n), col j⟫_ℝ ^ 2 * Real.exp (lam * ⟪(ℓ : Euc n), v⟫_ℝ))
      (uniformSphereMeasure (Euc n)) := by
    refine Integrable.of_bound (by fun_prop) (lam ^ 2 * ‖col j‖ ^ 2 * Real.exp (|lam| * ‖v‖))
      (.of_forall fun ℓ ↦ ?_)
    have hℓ : ‖(ℓ : Euc n)‖ = 1 := mem_sphere_zero_iff_norm.mp ℓ.2
    have hc1 : |⟪(ℓ : Euc n), col j⟫_ℝ| ≤ ‖col j‖ := by
      simpa [hℓ] using abs_real_inner_le_norm (ℓ : Euc n) (col j)
    have hc2 : lam * ⟪(ℓ : Euc n), v⟫_ℝ ≤ |lam| * ‖v‖ := (le_abs_self _).trans <| by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa [hℓ] using abs_real_inner_le_norm (ℓ : Euc n) v)
        (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by simpa using hc1))
      (sq_nonneg _)) (Real.exp_le_exp.mpr hc2) (Real.exp_pos _).le (by positivity)
  have hhess : (1 / 2 : ℝ) * ∑ j : Fin m, (2 * deriv g_rad (‖v‖ ^ 2) * ‖col j‖ ^ 2 +
        4 * deriv (deriv g_rad) (‖v‖ ^ 2) * ⟪v, col j⟫_ℝ ^ 2) ≤
      (lam ^ 2 * (σ r) ^ 2 / 2) * amgf n lam v := by
    dsimp only [g_rad]
    simp_rw [second_deriv_amgfRadialProfile_identity lam v]
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hcol_int j]
    have hmono : (∫ ℓ : Sph n, ∑ j : Fin m,
          lam ^ 2 * ⟪(ℓ : Euc n), col j⟫_ℝ ^ 2 * Real.exp (lam * ⟪(ℓ : Euc n), v⟫_ℝ)
          ∂uniformSphereMeasure (Euc n)) ≤
        ∫ ℓ : Sph n, lam ^ 2 * (σ r) ^ 2 * Real.exp (lam * ⟪(ℓ : Euc n), v⟫_ℝ)
          ∂uniformSphereMeasure (Euc n) := by
      refine integral_mono (integrable_finsetSum Finset.univ fun j _ ↦ hcol_int j)
        ((integrable_exp_mul_inner_uniformSphereMeasure lam v).const_mul _) fun ℓ ↦ ?_
      have hsum_eq : (∑ j : Fin m, lam ^ 2 * ⟪(ℓ : Euc n), col j⟫_ℝ ^ 2 *
            Real.exp (lam * ⟪(ℓ : Euc n), v⟫_ℝ)) =
          lam ^ 2 * (∑ j : Fin m, ⟪(ℓ : Euc n), col j⟫_ℝ ^ 2) *
            Real.exp (lam * ⟪(ℓ : Euc n), v⟫_ℝ) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      have hdiff_le : ∑ j : Fin m, ⟪(ℓ : Euc n), col j⟫_ℝ ^ 2 ≤ (σ r) ^ 2 := by
        have hℓ : ‖(ℓ : Euc n)‖ = 1 := mem_sphere_zero_iff_norm.mp ℓ.2
        have hq := hA.sum_mulVec_diffusion_sq_le r z (ℓ : Euc n)
        rw [hℓ, one_pow, mul_one] at hq
        refine hq.trans_eq' (Finset.sum_congr rfl fun j _ ↦ ?_)
        simp [PiLp.inner_apply, col, RCLike.inner_apply, mul_comm]
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_le (sq_nonneg _))
        (Real.exp_pos _).le
    have hrhs : (∫ ℓ : Sph n, lam ^ 2 * (σ r) ^ 2 * Real.exp (lam * ⟪(ℓ : Euc n), v⟫_ℝ)
          ∂uniformSphereMeasure (Euc n)) = lam ^ 2 * (σ r) ^ 2 * amgf n lam v := by
      rw [integral_const_mul, amgf_def]
    linarith
  linarith

/-- Equation `\eqref{eq: E(Phi)<=}` in the special case `c_t ≡ 0`:
`\mathbb{E}[\Phi_{n,\lambda}(X_t - x_t)] \le \exp(\lambda^2 \Psi_t / 2)`. -/
theorem expectation_amgf_sub_le_of_zero_rate {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} [NeZero n]
    {W : Fin m → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {σ : ℝ≥0 → ℝ}
    (hA : HasBoundedSystemRates f g 𝒰 (fun _ ↦ 0) σ)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} (hu_mem : ∀ τ, u τ ∈ 𝒰)
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory f u x₀ x)
    (hX : IsStochTrajectory hW f g u x₀ X) (lam : ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦ amgf n lam (X t ω - x t)) P ∧
      ∫ ω, amgf n lam (X t ω - x t) ∂P ≤
        Real.exp (lam ^ 2 * varianceFactor (fun _ ↦ 0) σ t / 2) := by
  have := hW.isProbabilityMeasure
  let g_rad := amgfRadialProfile n lam
  have hc2 := contDiff_amgfRadialProfile n lam
  have hd1_cont : Continuous (deriv g_rad) :=
    ((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp hc2).2.2.continuous
  have hd2_cont : Continuous (deriv (deriv g_rad)) :=
    ((contDiff_succ_iff_deriv (n := (0 : WithTop ℕ∞))).mp
      ((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp hc2).2.2).2.2.continuous
  let V : ℝ≥0 → Ω → ℝ := fun s ω ↦ ‖X s ω - x s‖ ^ 2
  let H_V : Fin m → ℝ≥0 → Ω → ℝ :=
    fun j s ω ↦ 2 * ∑ i : Fin n, (X s ω - x s).ofLp i * g s (X s ω) i j
  let b_V : ℝ≥0 → Ω → ℝ := fun s ω ↦ 2 * ⟪X s ω - x s, f (X s ω) (u s) s - f (x s) (u s) s⟫_ℝ +
    Matrix.trace ((g s (X s ω))ᵀ * g s (X s ω))
  have hV_pred : IsStronglyPredictable ℱ V :=
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    (continuous_norm.pow 2).comp_stronglyMeasurable
      (hX.isStronglyPredictable.sub (isPred_det x hx.continuous))
  have hV_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ V s ω) :=
    hX.ae_continuous.mono fun _ hω ↦ (hω.sub hx.continuous).norm.pow 2
  have hH_V_loc := lbi_norm_sq_diff hx hX
  have hV_sde : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, V s ω = V 0 ω + multiLocalItoIntegral hW H_V s ω +
      ∫ r in Set.Iic s, b_V r ω ∂nnvolume := by
    filter_upwards [norm_sq_sub_traj_ito_ae hW hx hX, hX.X_zero_ae_eq] with ω hω h0 s
    rw [show V 0 ω = 0 by simp [V, h0, hx.init_eq], zero_add]; exact hω s
  let Y : ℝ≥0 → Ω → ℝ := fun s ω ↦ g_rad (V s ω)
  let H_Y : Fin m → ℝ≥0 → Ω → ℝ := fun j r ω' ↦ deriv g_rad (V r ω') * H_V j r ω'
  let b_Y : ℝ≥0 → Ω → ℝ := fun r ω ↦ deriv g_rad (V r ω) * b_V r ω +
    (1 / 2) * deriv (deriv g_rad) (V r ω) * (∑ j : Fin m, (H_V j r ω) ^ 2)
  have hY_ito := hW.ito_formula_contDiff_predictable_all_time hX.continuous_driver hc2
    hV_pred hV_cont hH_V_loc (ae_quad_drift_int hx hX) hV_sde
  have hY_eq (s : ℝ≥0) (ω : Ω) : Y s ω = amgf n lam (X s ω - x s) :=
    (amgf_eq_radialProfile_norm_sq lam (X s ω - x s)).symm
  have hY_pred : IsStronglyPredictable ℱ Y :=
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    hc2.continuous.comp_stronglyMeasurable hV_pred
  have hY_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Y s ω) :=
    hV_cont.mono fun _ hω ↦ hc2.continuous.comp hω
  have hH_Y_loc (j : Fin m) : LocallyBrownianIntegrable ℱ P (H_Y j) :=
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    (hH_V_loc j).mul_continuous_predictable (hd1_cont.comp_stronglyMeasurable hV_pred)
      (hV_cont.mono fun _ hω ↦ hd1_cont.comp hω)
  have hb_Y_int (T : ℝ≥0) : ∀ᵐ ω ∂P, IntegrableOn (fun r ↦ b_Y r ω) (Set.Iic T) nnvolume := by
    filter_upwards [hV_cont, ae_quad_drift_int hx hX T, ae_all_iff.mpr fun j ↦
      (hH_V_loc j).ae_integrableOn_sq] with ω hcV hbV hHVsq
    have h1 : IntegrableOn (fun r ↦ deriv g_rad (V r ω) * b_V r ω) (Set.Iic T) nnvolume :=
      (integrableOn_mul_continuousOn_Iic hbV (hd1_cont.comp hcV).continuousOn).congr_fun
        (fun _ _ ↦ mul_comm _ _) measurableSet_Iic
    have hsum_int : IntegrableOn (fun r ↦ ∑ j : Fin m, (H_V j r ω) ^ 2) (Set.Iic T) nnvolume := by
      rw [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]
      exact integrable_finsetSum Finset.univ fun j _ ↦ hHVsq j T
    have h2 : IntegrableOn (fun r ↦ (1 / 2) * deriv (deriv g_rad) (V r ω) *
        (∑ j : Fin m, (H_V j r ω) ^ 2)) (Set.Iic T) nnvolume :=
      (integrableOn_mul_continuousOn_Iic hsum_int
        ((continuous_const.mul (hd2_cont.comp hcV)).continuousOn)).congr_fun
        (fun _ _ ↦ mul_comm _ _) measurableSet_Iic
    exact h1.add h2
  let c_eff : ℝ≥0 → ℝ := fun s ↦ -(lam ^ 2 * (σ s) ^ 2 / 2)
  have hc_eff_int (S : ℝ≥0) : IntegrableOn c_eff (Set.Iic S) nnvolume :=
    (((hA.integrable_sigma_sq S).const_mul (lam ^ 2)).div_const 2).neg
  have hY_exp := hW.exp_integral_mul_semimartingale_all_time hX.continuous_driver hc_eff_int
    (fun s ↦ (hY_pred.stronglyAdapted s).measurable) hY_cont hH_Y_loc hb_Y_int
    (hY_ito.mono fun ω hω s ↦ by
      have hs : Y s ω - Y 0 ω =
          multiLocalItoIntegral hW H_Y s ω + ∫ r in Set.Iic s, b_Y r ω ∂nnvolume := hω s
      linarith)
  let α : ℝ≥0 → ℝ := fun s ↦ Real.exp (∫ r in Set.Iic s, c_eff r ∂nnvolume)
  have hα_eq (s : ℝ≥0) : α s = Real.exp (-(lam ^ 2 * varianceFactor (fun _ ↦ 0) σ s / 2)) := by
    dsimp only [α]
    rw [show (∫ r in Set.Iic s, c_eff r ∂nnvolume) =
        -(lam ^ 2 * varianceFactor (fun _ ↦ 0) σ s / 2) by
      rw [varianceFactor_zero_rate]
      simp only [c_eff, show ∀ r, -(lam ^ 2 * (σ r) ^ 2 / 2) = -(lam ^ 2 / 2) * (σ r) ^ 2 from
        fun _ ↦ by ring, integral_const_mul]
      ring]
  have hα_cont : Continuous α :=
    (Real.continuous_exp.comp ((continuous_const.mul
      (continuous_varianceFactor (fun _ ↦ integrableOn_zero) hA.integrable_sigma_sq)).div_const
      2).neg).congr fun s ↦ (hα_eq s).symm
  let Z : ℝ≥0 → Ω → ℝ := fun s ω ↦ α s * Y s ω
  have hZ_pred : IsStronglyPredictable ℱ Z := (isPred_det α hα_cont).mul hY_pred
  have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Z s ω) := hY_cont.mono fun _ hω ↦ hα_cont.mul hω
  have hZ_le : ∀ᵐ ω ∂P, ∀ s ≤ t, 0 ≤ Z s ω ∧
      Z s ω ≤ 1 + multiLocalItoIntegral hW (fun j r ω' ↦ α r * H_Y j r ω') s ω := by
    filter_upwards [hY_exp, hX.X_zero_ae_eq] with ω hω h0 s _
    have hY_nn : 0 ≤ Y s ω := by
      rw [hY_eq]
      exact zero_le_one.trans (one_le_amgf lam _)
    refine ⟨mul_nonneg (Real.exp_nonneg _) hY_nn, ?_⟩
    have hY0 : Y 0 ω = 1 := by rw [hY_eq, h0, hx.init_eq, sub_self, amgf_zero]
    have hle_drift : ∀ r : ℝ≥0, α r * (c_eff r * Y r ω + b_Y r ω) ≤ 0 := fun r ↦ by
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) ?_
      have hb := amgf_drift_bound hA hu_mem lam r (X r ω) (x r)
      dsimp only [c_eff, Y, b_Y, V, g_rad]
      rw [← amgf_eq_radialProfile_norm_sq]
      linarith
    have hint_np : ∫ r in Set.Iic s, α r * (c_eff r * Y r ω + b_Y r ω) ∂nnvolume ≤ 0 :=
      integral_nonpos hle_drift
    have hs := hω s
    rw [hY0] at hs
    change Z s ω - 1 = _ at hs
    linarith
  obtain ⟨hZt_int, hZt_le⟩ := integrable_and_integral_le_of_le_add_multiLocalItoIntegral hW
    hX.continuous_driver hZ_pred hZ_cont
    (fun j ↦ locallyBrownianIntegrable_mul_continuous hα_cont (hH_Y_loc j)) zero_le_one hZ_le
  have hYt_eq : (fun ω ↦ amgf n lam (X t ω - x t)) = fun ω ↦ (α t)⁻¹ * Z t ω := by
    ext ω; dsimp only [Z]; rw [← hY_eq t ω, ← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne',
      one_mul]
  have hαt_inv : (α t)⁻¹ = Real.exp (lam ^ 2 * varianceFactor (fun _ ↦ 0) σ t / 2) := by
    rw [hα_eq t, ← Real.exp_neg, neg_neg]
  rw [hYt_eq]; refine ⟨hZt_int.const_mul _, ?_⟩
  rw [integral_const_mul, hαt_inv]
  exact (mul_le_mul_of_nonneg_left hZt_le (Real.exp_nonneg _)).trans_eq (mul_one _)

/-- Special case `c_t ≡ 0` of Theorem 1: high-probability stochastic
deviation bound under non-expansive drift (`\mu(D_x f(x, u, t)) \le 0`). -/
theorem thm_stochastic_deviation_zero_rate {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {σ : ℝ≥0 → ℝ}
    (hA : HasBoundedSystemRates f g 𝒰 (fun _ ↦ 0) σ)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} (hu_mem : ∀ τ, u τ ∈ 𝒰)
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory f u x₀ x)
    (hX : IsStochTrajectory hW f g u x₀ X) {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hε : ε ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    P.real {ω | ‖X t ω - x t‖ ≤ stochDevBound (fun _ ↦ 0) σ n δ ε t} ≥ 1 - δ := by
  have := hW.isProbabilityMeasure
  by_cases hn : n = 0
  · subst hn
    have hsub : {ω | ‖X t ω - x t‖ ≤ stochDevBound (fun _ ↦ 0) σ 0 δ ε t} = Set.univ := by
      ext ω; simp [Subsingleton.elim (X t ω) (x t), stochDevBound_nonneg]
    rw [hsub, probReal_univ]; linarith [hδ.1]
  · have : NeZero n := ⟨hn⟩
    have hX_meas : AEMeasurable (fun ω ↦ X t ω - x t) P :=
      (((hX.isStronglyPredictable.stronglyAdapted t).mono (ℱ.le t)).measurable.sub_const
        (x t)).aemeasurable
    let σ_eff : ℝ := Real.sqrt (varianceFactor (fun _ ↦ 0) σ t)
    have hσ_eff : 0 ≤ σ_eff := Real.sqrt_nonneg _
    have hσ_sq : σ_eff ^ 2 = varianceFactor (fun _ ↦ 0) σ t :=
      Real.sq_sqrt (varianceFactor_nonneg _ _ _)
    have hconc := lemma_amgf_to_subgaussian_conc hX_meas hσ_eff
      (fun lam ↦ (expectation_amgf_sub_le_of_zero_rate hW hA hu_mem hx hX lam t).1)
      (fun lam ↦ (expectation_amgf_sub_le_of_zero_rate hW hA hu_mem hx hX lam t).2.trans_eq
        (by rw [hσ_sq])) hδ hε
    have hr : σ_eff * Real.sqrt (eps1 ε * (n : ℝ) + eps2 ε * Real.log (1 / δ)) =
        stochDevBound (fun _ ↦ 0) σ n δ ε t := by
      dsimp only [σ_eff]
      rw [← Real.sqrt_mul (varianceFactor_nonneg _ _ _), stochDevBound_def]
    rwa [hr] at hconc

private lemma integrableOn_smul_continuous_Iic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ≥0 → ℝ} {v : ℝ≥0 → E} {T : ℝ≥0}
    (ha : IntegrableOn a (Set.Iic T) nnvolume) (hv : Continuous v) :
    IntegrableOn (fun s ↦ a s • v s) (Set.Iic T) nnvolume := by
  rw [IntegrableOn, ← nnvolume_restrict_Icc_eq_Iic, ← IntegrableOn] at ha ⊢
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.continuousOn
  refine (ha.norm.const_mul (max M 0)).mono'
    (ha.aestronglyMeasurable.smul (hv.continuousOn.aestronglyMeasurable measurableSet_Icc))
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma integrableOn_continuous_smul_Iic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ≥0 → ℝ} {v : ℝ≥0 → E} {T : ℝ≥0}
    (ha : Continuous a) (hv : IntegrableOn v (Set.Iic T) nnvolume) :
    IntegrableOn (fun s ↦ a s • v s) (Set.Iic T) nnvolume := by
  rw [IntegrableOn, ← nnvolume_restrict_Icc_eq_Iic, ← IntegrableOn] at hv ⊢
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn ha.continuousOn
  refine (hv.norm.const_mul (max M 0)).mono'
    ((ha.continuousOn.aestronglyMeasurable measurableSet_Icc).smul hv.aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma isDetTrajectory_scaled {n p : ℕ}
    {f : Euc n → Euc p → ℝ≥0 → Euc n} {c : ℝ≥0 → ℝ}
    (hc : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume)
    {u : ℝ≥0 → Euc p} {x₀ : Euc n} {x : ℝ≥0 → Euc n} (hx : IsDetTrajectory f u x₀ x) :
    let α : ℝ≥0 → ℝ := fun s ↦ Real.exp (-rateIntegral c s)
    let β : ℝ≥0 → ℝ := fun s ↦ Real.exp (rateIntegral c s)
    let f_tilde : Euc n → Euc p → ℝ≥0 → Euc n := fun z v s ↦ -(c s) • z + α s • f (β s • z) v s
    IsDetTrajectory f_tilde u x₀ (fun s ↦ α s • x s) := by
  intro α β f_tilde
  have hα_cont : Continuous α := Real.continuous_exp.comp (continuous_rateIntegral hc).neg
  have hαβ (s : ℝ≥0) : β s • (α s • x s) = x s := by
    dsimp only [α, β]; rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have hf_eq (s : ℝ≥0) : f_tilde (α s • x s) (u s) s =
      -(c s) • (α s • x s) + α s • f (x s) (u s) s := by
    dsimp only [f_tilde]; rw [hαβ s]
  rw [isDetTrajectory_iff]
  refine ⟨by simp [α, hx.init_eq], hα_cont.smul hx.continuous, fun T ↦ ?_, fun T ↦ ?_⟩
  · refine ((integrableOn_smul_continuous_Iic (hc T).neg (hα_cont.smul hx.continuous)).add
      (integrableOn_continuous_smul_Iic hα_cont (hx.integrableOn T))).congr_fun
      (fun s _ ↦ (hf_eq s).symm) measurableSet_Iic
  · obtain ⟨hx_ac, hx_d⟩ := hx.absolutelyContinuousOnInterval_and_ae_hasDerivAt T
    have hc_ii : IntervalIntegrable (fun r : ℝ ↦ c r.toNNReal) volume 0 (T : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le T.coe_nonneg).mpr
        ((integrableOn_Iic_nnvolume_iff_Icc_volume T).mp (hc T))
    let ψ_real : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, c s.toNNReal
    let α_real : ℝ → ℝ := fun r ↦ Real.exp (-ψ_real r)
    have hψ_ac : AbsolutelyContinuousOnInterval ψ_real 0 (T : ℝ) :=
      hc_ii.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc)
    have hα_ac : AbsolutelyContinuousOnInterval α_real 0 (T : ℝ) :=
      hψ_ac.neg.comp_of_contDiffAt (φ := Real.exp) (fun _ _ ↦ Real.contDiff_exp.contDiffAt)
    have hprod_ac : AbsolutelyContinuousOnInterval (fun r ↦ α_real r • x r.toNNReal) 0 (T : ℝ) :=
      (hα_ac.prodMk hx_ac).comp_of_contDiffAt (φ := fun q : ℝ × Euc n ↦ q.1 • q.2)
        (fun _ _ ↦ contDiff_smul.contDiffAt)
    have hψ_ae := hc_ii.ae_hasDerivAt_integral
    have hα_eq_real : ∀ r : ℝ, 0 ≤ r → α r.toNNReal = α_real r := fun r hr ↦ by
      dsimp only [α, α_real, ψ_real]
      rw [rateIntegral_def, setIntegral_Iic_nnvolume_eq_intervalIntegral, Real.coe_toNNReal r hr]
    have hxt_ac : AbsolutelyContinuousOnInterval (fun r ↦ α r.toNNReal • x r.toNNReal) 0 (T : ℝ) :=
      hprod_ac.congr fun r hr ↦ by
        rw [uIcc_of_le T.coe_nonneg] at hr; rw [hα_eq_real r hr.1]
    have hder : ∀ᵐ r, r ∈ uIoc 0 (T : ℝ) →
        HasDerivAt (fun s ↦ α s.toNNReal • x s.toNNReal)
          (f_tilde (α r.toNNReal • x r.toNNReal) (u r.toNNReal) r.toNNReal) r := by
      rw [uIoc_of_le T.coe_nonneg]
      have hIoc : volume.restrict (Set.Ioc 0 (T : ℝ)) ≤ volume.restrict (Set.Icc 0 (T : ℝ)) :=
        Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl
      have hnot0 : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by simp [ae_iff]
      filter_upwards [hψ_ae, ae_restrict_iff' measurableSet_Ioc |>.mp (ae_mono hIoc hx_d), hnot0]
        with r hrψ hrx hr0 hmem
      have hψd : HasDerivAt ψ_real (c r.toNNReal) r :=
        hrψ (uIoc_subset_uIcc (uIoc_of_le T.coe_nonneg ▸ hmem)) 0 left_mem_uIcc
      have hαd : HasDerivAt α_real (-(c r.toNNReal) * α_real r) r :=
        hψd.neg.exp.congr_deriv (by simp [α_real, mul_comm])
      have hprod_d := hαd.smul (hrx hmem)
      have hcongr : (fun s : ℝ ↦ α s.toNNReal • x s.toNNReal) =ᶠ[𝓝 r]
          fun s ↦ α_real s • x s.toNNReal := by
        filter_upwards [Ioi_mem_nhds hmem.1] with s hs
        rw [hα_eq_real s hs.le]
      refine (hprod_d.congr_of_eventuallyEq hcongr).congr_deriv ?_
      rw [hf_eq, hα_eq_real r hmem.1.le, smul_smul, neg_mul, neg_smul, add_comm]
    have hftc := hxt_ac.integral_eq_sub_of_ae_hasDerivAt hder
    rw [setIntegral_Iic_nnvolume_eq_intervalIntegral (fun s ↦ f_tilde (α s • x s) (u s) s) T,
      hftc]
    simp only [Real.toNNReal_coe, Real.toNNReal_zero, show α 0 = 1 by simp [α], hx.init_eq,
      one_smul, add_sub_cancel]

private lemma isStochTrajectory_scaled {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {f : Euc n → Euc p → ℝ≥0 → Euc n}
    {g : ℝ≥0 → Euc n → Matrix (Fin n) (Fin m) ℝ} {c : ℝ≥0 → ℝ}
    (hc : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume) {u : ℝ≥0 → Euc p} {x₀ : Euc n}
    {X : ℝ≥0 → Ω → Euc n} (hX : IsStochTrajectory hW f g u x₀ X) :
    let α : ℝ≥0 → ℝ := fun s ↦ Real.exp (-rateIntegral c s)
    let β : ℝ≥0 → ℝ := fun s ↦ Real.exp (rateIntegral c s)
    let f_tilde : Euc n → Euc p → ℝ≥0 → Euc n := fun z v s ↦ -(c s) • z + α s • f (β s • z) v s
    let g_tilde : ℝ≥0 → Euc n → Matrix (Fin n) (Fin m) ℝ := fun s z ↦ α s • g s (β s • z)
    IsStochTrajectory hW f_tilde g_tilde u x₀ (fun s ω ↦ α s • X s ω) := by
  intro α β f_tilde g_tilde
  have := hW.isProbabilityMeasure
  have hα_cont : Continuous α := Real.continuous_exp.comp (continuous_rateIntegral hc).neg
  have hαβ_vec (s : ℝ≥0) (v : Euc n) : β s • (α s • v) = v := by
    dsimp only [α, β]; rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have hf_eq (s : ℝ≥0) (ω : Ω) : f_tilde (α s • X s ω) (u s) s =
      -(c s) • (α s • X s ω) + α s • f (X s ω) (u s) s := by
    dsimp only [f_tilde]; rw [hαβ_vec s (X s ω)]
  have hg_eq (s : ℝ≥0) (ω : Ω) (i : Fin n) (j : Fin m) :
      g_tilde s (α s • X s ω) i j = α s * g s (X s ω) i j := by
    dsimp only [g_tilde]; rw [hαβ_vec s (X s ω), Matrix.smul_apply, smul_eq_mul]
  refine ⟨hX.continuous_driver, ?_, hX.ae_continuous.mono fun _ hω ↦ hα_cont.smul hω,
    fun i j ↦ ?_, fun T ↦ ?_, ?_⟩
  · let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (isPred_det α hα_cont).smul hX.isStronglyPredictable
  · simpa only [hg_eq] using
      locallyBrownianIntegrable_mul_continuous hα_cont (hX.locallyBrownianIntegrable_diffusion i j)
  · filter_upwards [hX.ae_continuous, hX.ae_integrableOn_drift T] with ω hcX hdrift
    exact ((integrableOn_smul_continuous_Iic (hc T).neg (hα_cont.smul hcX)).add
      (integrableOn_continuous_smul_Iic hα_cont hdrift)).congr_fun
      (fun s _ ↦ (hf_eq s ω).symm) measurableSet_Iic
  · have hcoord (i : Fin n) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        (α t • X t ω).ofLp i = x₀.ofLp i +
          multiLocalItoIntegral hW (fun j s ω' ↦ g_tilde s (α s • X s ω') i j) t ω +
          ∫ s in Set.Iic t, (f_tilde (α s • X s ω) (u s) s).ofLp i ∂nnvolume := by
      let Z : ℝ≥0 → Ω → ℝ := fun s ω ↦ (X s ω).ofLp i
      have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Z s ω) :=
        hX.ae_continuous.mono fun _ hω ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hω
      have hZ_sde : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Z t ω = Z 0 ω +
          multiLocalItoIntegral hW (fun j s ω' ↦ g s (X s ω') i j) t ω +
          ∫ s in Set.Iic t, (f (X s ω) (u s) s).ofLp i ∂nnvolume := by
        filter_upwards [hX.ae_eq_sde, hX.X_zero_ae_eq] with ω hsde h0 t
        have := hsde t i; rwa [show Z 0 ω = x₀.ofLp i by simp [Z, h0]]
      have hZ_exp := hW.exp_integral_mul_semimartingale_all_time hX.continuous_driver
        (c := fun s ↦ -c s) (fun S ↦ (hc S).neg)
        (fun s ↦ ((isPred_clm hX.isStronglyPredictable
          (EuclideanSpace.proj (𝕜 := ℝ) i)).stronglyAdapted s).measurable)
        hZ_cont (hX.locallyBrownianIntegrable_diffusion i)
        (fun T ↦ (hX.ae_integrableOn_drift T).mono fun ω hω ↦
          (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hω.integrable)
        hZ_sde
      simp only [EuclideanSpace.coe_proj] at hZ_exp
      filter_upwards [hZ_exp, hX.X_zero_ae_eq] with ω hω h0 t
      have ht := hω t
      have hα_exp (s : ℝ≥0) : Real.exp (∫ u in Set.Iic s, -c u ∂nnvolume) = α s := by
        dsimp only [α]; rw [integral_neg, rateIntegral_def]
      simp_rw [hα_exp] at ht
      have heq_f : (fun s ↦ α s * (-c s * Z s ω + (f (X s ω) (u s) s).ofLp i)) =
          fun s ↦ (f_tilde (α s • X s ω) (u s) s).ofLp i := by
        ext s; rw [hf_eq s ω]; simp [Z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have heq_g : (fun j s ω' ↦ α s * g s (X s ω') i j) =
          fun j s ω' ↦ g_tilde s (α s • X s ω') i j := by
        ext j s ω'; exact (hg_eq s ω' i j).symm
      rw [heq_f, heq_g, h0] at ht
      simpa [PiLp.smul_apply, smul_eq_mul, add_assoc] using eq_add_of_sub_eq' ht
    exact ae_all_iff.mpr hcoord |>.mono fun ω hω t i ↦ hω i t

private lemma hasBoundedSystemRates_scaled {n p m : ℕ} [NeZero n]
    {f : Euc n → Euc p → ℝ≥0 → Euc n} {g : ℝ≥0 → Euc n → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (Euc p)} {c σ : ℝ≥0 → ℝ} (hA : HasBoundedSystemRates f g 𝒰 c σ) :
    let α : ℝ≥0 → ℝ := fun s ↦ Real.exp (-rateIntegral c s)
    let β : ℝ≥0 → ℝ := fun s ↦ Real.exp (rateIntegral c s)
    let f_tilde : Euc n → Euc p → ℝ≥0 → Euc n := fun z v s ↦ -(c s) • z + α s • f (β s • z) v s
    let g_tilde : ℝ≥0 → Euc n → Matrix (Fin n) (Fin m) ℝ := fun s z ↦ α s • g s (β s • z)
    HasBoundedSystemRates f_tilde g_tilde 𝒰 (fun _ ↦ 0) (fun s ↦ α s * σ s) := by
  intro α β f_tilde g_tilde
  have hα_cont : Continuous α :=
    Real.continuous_exp.comp (continuous_rateIntegral hA.integrable_c).neg
  have hdiff : ∀ z, ∀ v ∈ 𝒰, ∀ s : ℝ≥0, DifferentiableAt ℝ (fun w ↦ f_tilde w v s) z := by
    intro z v hv s
    have h1 : DifferentiableAt ℝ (fun w : Euc n ↦ -(c s) • w) z :=
      differentiableAt_id.const_smul (-(c s))
    have h2 : DifferentiableAt ℝ (fun w : Euc n ↦ α s • f (β s • w) v s) z :=
      ((hA.diff_x (β s • z) v hv s).comp z (differentiableAt_id.const_smul (β s))).const_smul
        (α s)
    exact h1.add h2
  refine ⟨hdiff, fun _ ↦ integrableOn_zero, fun T ↦ ?_, fun T ↦ ?_, fun s ↦ ?_, fun s z ↦ ?_⟩
  · exact (integrableOn_mul_continuousOn_Iic (hA.integrable_sigma T)
      hα_cont.continuousOn).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Iic
  · exact (integrableOn_mul_continuousOn_Iic (hA.integrable_sigma_sq T)
      (hα_cont.pow 2).continuousOn).congr_fun
      (fun s _ ↦ by dsimp only [Pi.pow_apply]; ring) measurableSet_Iic
  · have hm : ∀ z, ∀ v ∈ 𝒰, matrixMeasure (jacobianMatrix (fun w ↦ f_tilde w v s) z) ≤ 0 := by
      refine (lemma_matrix_measure (fun z v hv ↦ hdiff z v hv s)).mpr ?_
      intro z₁ z₂ v hv
      have hαβ : α s * β s = 1 := by
        dsimp only [α, β]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hβ_pos : 0 < β s := Real.exp_pos _
      have hd : f_tilde z₁ v s - f_tilde z₂ v s =
          -(c s) • (z₁ - z₂) + α s • (f (β s • z₁) v s - f (β s • z₂) v s) := by
        dsimp only [f_tilde]; rw [smul_sub, smul_sub]; abel
      rw [hd, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, zero_mul]
      have hsub : z₁ - z₂ = α s • (β s • z₁ - β s • z₂) := by
        rw [← smul_sub, smul_smul, hαβ, one_smul]
      have hle : ⟪β s • z₁ - β s • z₂, f (β s • z₁) v s - f (β s • z₂) v s⟫_ℝ ≤
          c s * ‖β s • z₁ - β s • z₂‖ ^ 2 := hA.inner_drift_sub_le (t := s) hv _ _
      have hnorm : ‖β s • z₁ - β s • z₂‖ ^ 2 = (β s) ^ 2 * ‖z₁ - z₂‖ ^ 2 := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hβ_pos.le, mul_pow]
      have hinner : α s * ⟪z₁ - z₂, f (β s • z₁) v s - f (β s • z₂) v s⟫_ℝ =
          (α s) ^ 2 * ⟪β s • z₁ - β s • z₂, f (β s • z₁) v s - f (β s • z₂) v s⟫_ℝ := by
        conv_lhs => rw [hsub, real_inner_smul_left]
        rw [← mul_assoc, sq]
      rw [hinner]
      have hle2 := mul_le_mul_of_nonneg_left (hle.trans_eq (by rw [hnorm])) (sq_nonneg (α s))
      have hcoeff : (α s) ^ 2 * (c s * ((β s) ^ 2 * ‖z₁ - z₂‖ ^ 2)) = c s * ‖z₁ - z₂‖ ^ 2 := by
        calc (α s) ^ 2 * (c s * ((β s) ^ 2 * ‖z₁ - z₂‖ ^ 2))
          _ = (α s * β s) ^ 2 * (c s * ‖z₁ - z₂‖ ^ 2) := by ring
          _ = c s * ‖z₁ - z₂‖ ^ 2 := by rw [hαβ, one_pow, one_mul]
      linarith
    exact fun v hv z ↦ hm z v hv
  · dsimp only [g_tilde]
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
      mul_pow, ← smul_smul]
    exact smul_le_smul_of_nonneg_left (hA.diffusion_le s (β s • z)) (sq_nonneg (α s))

/-- Theorem 1 (`\label{thm: sto vib}`, `\eqref{eq: thm1}`): high-probability stochastic deviation
bound `P(‖X_t - x_t‖ ≤ \sqrt{\Psi_t (\varepsilon_1 n + \varepsilon_2 \log(1/\delta))}) ≥ 1 - \delta`
for arbitrary locally integrable matrix-measure rate bound `c_t`. -/
theorem thm_stochastic_deviation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c σ : ℝ≥0 → ℝ}
    (hA : HasBoundedSystemRates f g 𝒰 c σ)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} (hu_mem : ∀ τ, u τ ∈ 𝒰)
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory f u x₀ x)
    (hX : IsStochTrajectory hW f g u x₀ X) {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hε : ε ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    P.real {ω | ‖X t ω - x t‖ ≤ stochDevBound c σ n δ ε t} ≥ 1 - δ := by
  have := hW.isProbabilityMeasure
  by_cases hn : n = 0
  · subst hn
    have hsub : {ω | ‖X t ω - x t‖ ≤ stochDevBound c σ 0 δ ε t} = Set.univ := by
      ext ω; simp [Subsingleton.elim (X t ω) (x t), stochDevBound_nonneg]
    rw [hsub, probReal_univ]; linarith [hδ.1]
  · have : NeZero n := ⟨hn⟩
    let α : ℝ≥0 → ℝ := fun s ↦ Real.exp (-rateIntegral c s)
    let β : ℝ≥0 → ℝ := fun s ↦ Real.exp (rateIntegral c s)
    let f_tilde : Euc n → Euc p → ℝ≥0 → Euc n := fun z v s ↦ -(c s) • z + α s • f (β s • z) v s
    let g_tilde : ℝ≥0 → Euc n → Matrix (Fin n) (Fin m) ℝ := fun s z ↦ α s • g s (β s • z)
    have hconc := thm_stochastic_deviation_zero_rate hW (hasBoundedSystemRates_scaled hA) hu_mem
      (isDetTrajectory_scaled hA.integrable_c hx) (isStochTrajectory_scaled hW hA.integrable_c hX)
      hδ hε t
    have hvf : Real.exp (2 * rateIntegral c t) *
        varianceFactor (fun _ ↦ 0) (fun s ↦ α s * σ s) t = varianceFactor c σ t := by
      rw [varianceFactor_zero_rate, varianceFactor_def]
      congr 1; refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
      dsimp only [α]
      rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * -rateIntegral c s = -2 * rateIntegral c s by
        ring, mul_comm]
    have hrad : β t * stochDevBound (fun _ ↦ 0) (fun s ↦ α s * σ s) n δ ε t =
        stochDevBound c σ n δ ε t := by
      have hβ_sqrt : β t = Real.sqrt (Real.exp (2 * rateIntegral c t)) := by
        dsimp only [β]
        rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_nat_mul,
          show (2 : ℕ) * rateIntegral c t = 2 * rateIntegral c t by norm_num]
      rw [hβ_sqrt, stochDevBound_def, ← Real.sqrt_mul (Real.exp_pos _).le, ← mul_assoc, hvf,
        ← stochDevBound_def]
    have hset : {ω | ‖α t • X t ω - α t • x t‖ ≤
          stochDevBound (fun _ ↦ 0) (fun s ↦ α s * σ s) n δ ε t} =
        {ω | ‖X t ω - x t‖ ≤ stochDevBound c σ n δ ε t} := by
      ext ω; simp only [Set.mem_ofPred_eq, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (show 0 ≤ α t from (Real.exp_pos _).le)]
      have hαβ : α t * β t = 1 := by
        dsimp only [α, β]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      constructor
      · intro h
        calc ‖X t ω - x t‖
          _ = β t * (α t * ‖X t ω - x t‖) := by rw [← mul_assoc, mul_comm (β t), hαβ, one_mul]
          _ ≤ β t * stochDevBound (fun _ ↦ 0) (fun s ↦ α s * σ s) n δ ε t :=
              mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
          _ = stochDevBound c σ n δ ε t := hrad
      · intro h
        have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ α t from (Real.exp_pos _).le)
        rw [← hrad, ← mul_assoc, hαβ, one_mul] at h'
        exact h'
    rwa [hset] at hconc

/-- Remark V.1 (`\eqref{eq:timeinvariant}`): closed-form specialization of Theorem 1 for
time-invariant nonzero rate `c_t ≡ c ≠ 0` and diffusion `σ_t ≡ σ`. -/
theorem remark_time_invariant_deviation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c σ : ℝ} (hc : c ≠ 0)
    (hA : HasBoundedSystemRates f g 𝒰 (fun _ ↦ c) (fun _ ↦ σ))
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} (hu_mem : ∀ τ, u τ ∈ 𝒰)
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory f u x₀ x)
    (hX : IsStochTrajectory hW f g u x₀ X) {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hε : ε ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    P.real {ω | ‖X t ω - x t‖ ≤
      Real.sqrt (σ ^ 2 * (Real.exp (2 * c * (t : ℝ)) - 1) / (2 * c) *
        (eps1 ε * (n : ℝ) + eps2 ε * Real.log (1 / δ)))} ≥ 1 - δ := by
  have h := thm_stochastic_deviation hW hA hu_mem hx hX hδ hε t
  rwa [stochDevBound_def, varianceFactor_const_of_ne_zero hc σ t] at h

/-- Time-invariant zero-rate (`c_t ≡ 0`, `\sigma_t ≡ \sigma`) specialization of Theorem 1. -/
theorem remark_time_invariant_deviation_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {σ : ℝ}
    (hA : HasBoundedSystemRates f g 𝒰 (fun _ ↦ 0) (fun _ ↦ σ))
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} (hu_mem : ∀ τ, u τ ∈ 𝒰)
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory f u x₀ x)
    (hX : IsStochTrajectory hW f g u x₀ X) {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hε : ε ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    P.real {ω | ‖X t ω - x t‖ ≤
      Real.sqrt (σ ^ 2 * (t : ℝ) * (eps1 ε * (n : ℝ) + eps2 ε * Real.log (1 / δ)))} ≥ 1 - δ := by
  have h := thm_stochastic_deviation hW hA hu_mem hx hX hδ hε t
  rwa [stochDevBound_def, varianceFactor_zero_const σ t] at h

/-- Dimension-1 Hoeffding refinement (`main.tex:433`) of Theorem 1 for `c_t ≡ 0`:
`P(‖X_t - x_t‖ ≤ \sqrt{\Psi_t (2 \log 2 + 2 \log(1/\delta))}) ≥ 1 - δ`. -/
theorem thm_stochastic_deviation_dim_one_zero_rate {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {p m : ℕ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    {f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin 1)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {σ : ℝ≥0 → ℝ}
    (hA : HasBoundedSystemRates f g 𝒰 (fun _ ↦ 0) σ)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} (hu_mem : ∀ τ, u τ ∈ 𝒰)
    {x₀ : EuclideanSpace ℝ (Fin 1)} {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} (hx : IsDetTrajectory f u x₀ x)
    (hX : IsStochTrajectory hW f g u x₀ X) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    P.real {ω | ‖X t ω - x t‖ ≤
      Real.sqrt (varianceFactor (fun _ ↦ 0) σ t *
        (2 * Real.log 2 * 1 + 2 * Real.log (1 / δ)))} ≥ 1 - δ := by
  have := hW.isProbabilityMeasure
  have hX_meas : AEMeasurable (fun ω ↦ X t ω - x t) P :=
    (((hX.isStronglyPredictable.stronglyAdapted t).mono (ℱ.le t)).measurable.sub_const
      (x t)).aemeasurable
  let σ_eff : ℝ := Real.sqrt (varianceFactor (fun _ ↦ 0) σ t)
  have hσ_eff : 0 ≤ σ_eff := Real.sqrt_nonneg _
  have hσ_sq : σ_eff ^ 2 = varianceFactor (fun _ ↦ 0) σ t :=
    Real.sq_sqrt (varianceFactor_nonneg _ _ _)
  have hconc := lemma_amgf_to_subgaussian_conc_dim_one hX_meas hσ_eff
    (fun lam ↦ (expectation_amgf_sub_le_of_zero_rate hW hA hu_mem hx hX lam t).1)
    (fun lam ↦ (expectation_amgf_sub_le_of_zero_rate hW hA hu_mem hx hX lam t).2.trans_eq
      (by rw [hσ_sq])) hδ
  have hr : σ_eff * Real.sqrt (2 * Real.log 2 * 1 + 2 * Real.log (1 / δ)) =
      Real.sqrt (varianceFactor (fun _ ↦ 0) σ t *
        (2 * Real.log 2 * 1 + 2 * Real.log (1 / δ))) := by
    dsimp only [σ_eff]; rw [← Real.sqrt_mul (varianceFactor_nonneg _ _ _)]
  rwa [hr] at hconc

/-- Dimension-1 Hoeffding refinement (`main.tex:433`) of Theorem 1
for arbitrary locally integrable rate bound `c_t`. -/
theorem thm_stochastic_deviation_dim_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {p m : ℕ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    {f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin 1)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c σ : ℝ≥0 → ℝ}
    (hA : HasBoundedSystemRates f g 𝒰 c σ)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} (hu_mem : ∀ τ, u τ ∈ 𝒰)
    {x₀ : EuclideanSpace ℝ (Fin 1)} {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} (hx : IsDetTrajectory f u x₀ x)
    (hX : IsStochTrajectory hW f g u x₀ X) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    P.real {ω | ‖X t ω - x t‖ ≤
      Real.sqrt (varianceFactor c σ t * (2 * Real.log 2 * 1 + 2 * Real.log (1 / δ)))} ≥
      1 - δ := by
  have := hW.isProbabilityMeasure
  let α : ℝ≥0 → ℝ := fun s ↦ Real.exp (-rateIntegral c s)
  let β : ℝ≥0 → ℝ := fun s ↦ Real.exp (rateIntegral c s)
  let r0 : ℝ := Real.sqrt (varianceFactor (fun _ ↦ 0) (fun s ↦ α s * σ s) t *
    (2 * Real.log 2 * 1 + 2 * Real.log (1 / δ)))
  let rt : ℝ := Real.sqrt (varianceFactor c σ t * (2 * Real.log 2 * 1 + 2 * Real.log (1 / δ)))
  have hconc : P.real {ω | ‖α t • X t ω - α t • x t‖ ≤ r0} ≥ 1 - δ :=
    thm_stochastic_deviation_dim_one_zero_rate hW (hasBoundedSystemRates_scaled hA)
      hu_mem (isDetTrajectory_scaled hA.integrable_c hx)
      (isStochTrajectory_scaled hW hA.integrable_c hX) hδ t
  have hvf : Real.exp (2 * rateIntegral c t) *
      varianceFactor (fun _ ↦ 0) (fun s ↦ α s * σ s) t = varianceFactor c σ t := by
    rw [varianceFactor_zero_rate, varianceFactor_def]
    congr 1; refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
    dsimp only [α]
    rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * -rateIntegral c s = -2 * rateIntegral c s by
      ring, mul_comm]
  have hrad : β t * r0 = rt := by
    have hβ_sqrt : β t = Real.sqrt (Real.exp (2 * rateIntegral c t)) := by
      dsimp only [β]
      rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_nat_mul,
        show (2 : ℕ) * rateIntegral c t = 2 * rateIntegral c t by norm_num]
    dsimp only [r0, rt]; rw [hβ_sqrt, ← Real.sqrt_mul (Real.exp_pos _).le, ← mul_assoc, hvf]
  have hset : {ω | ‖α t • X t ω - α t • x t‖ ≤ r0} = {ω | ‖X t ω - x t‖ ≤ rt} := by
    ext ω; simp only [Set.mem_ofPred_eq, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (show 0 ≤ α t from (Real.exp_pos _).le)]
    have hαβ : α t * β t = 1 := by
      dsimp only [α, β]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    constructor
    · intro h
      calc ‖X t ω - x t‖
        _ = β t * (α t * ‖X t ω - x t‖) := by rw [← mul_assoc, mul_comm (β t), hαβ, one_mul]
        _ ≤ β t * r0 := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
        _ = rt := hrad
    · intro h
      have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ α t from (Real.exp_pos _).le)
      rw [← hrad, ← mul_assoc, hαβ, one_mul] at h'; exact h'
  change 1 - δ ≤ P.real {ω | ‖X t ω - x t‖ ≤ rt}
  rwa [← hset]

/-- Comparison showing the 1D Hoeffding radius improves on `stochDevBound c σ 1 δ ε t` for
all `δ, ε ∈ (0, 1)`. -/
theorem stochDevBound_dim_one_le (c σ : ℝ≥0 → ℝ) {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hε : ε ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    Real.sqrt (varianceFactor c σ t * (2 * Real.log 2 * 1 + 2 * Real.log (1 / δ))) ≤
      stochDevBound c σ 1 δ ε t := by
  rw [stochDevBound_def]; apply Real.sqrt_le_sqrt
  refine mul_le_mul_of_nonneg_left ?_ (varianceFactor_nonneg c σ t)
  have h1 := (two_mul_log_two_lt_eps1 hε).le
  have h2 := (two_lt_eps2 hε).le
  have hlogd : 0 ≤ Real.log (1 / δ) := (Real.log_pos (one_lt_one_div hδ.1 hδ.2)).le
  nlinarith

end Papers.arxiv_2407_12225
end

