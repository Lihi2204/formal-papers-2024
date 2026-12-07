module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Peter Benner, "Iterative
   approximations of periodic trajectories for nonlinear systems with discontinuous inputs",
   arXiv:2401.00310 (v4), https://arxiv.org/abs/2401.00310v4, DOI:
   https://doi.org/10.1109/LCSYS.2025.3579409. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2401_00310.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Simple Iteration Method for Nonlinear Boundary Value Problems

This module formalizes the periodic extension and linear periodic uniqueness results of Section 1
and the simple iteration method of Section 2 of Zuyev and Benner (`arXiv:2401.00310v4`):

- Periodic extension $\tilde x : \mathbb{R} \to \mathbb{R}^n$ of a trajectory on $[0, \tau]$
  (`periodicExtendTraj`) and existence and uniqueness of periodic Carathéodory solutions in the
  linear case $g \equiv 0$ under nonresonance assumption $(A1)$ (`linearPeriodicSolution`,
  `existsUnique_linear_periodic_caratheodorySolution`).
- Fixed-point characterization of Carathéodory solutions satisfying the general affine boundary
  condition $\mathcal{B}(x) = \beta$ via the generating operator $\mathcal{F}$
  (`boundaryValue_picardBoundaryOperator`,
  `isCaratheodorySolution_and_satisfiesAffineBC_iff_fixedPoint`).
- Assumptions $(A2)$, $(A3)$, $(A4)$ (`HasExpGrowthBound`, `HasJacobianBoundOn`,
  `simpleIterContractionFactor`), the linearized operators $c'_x$ and $\mathcal{F}'(x)$ in
  (2.5)–(2.6) (`volterraLinearTrajCLM`, `boundaryConstDerivCLM`, `picardBoundaryDerivCLM`), their
  operator norm bounds, Fréchet differentiability of $\mathcal{F}$
  (`hasFDerivAt_picardBoundaryOperator`), and the Lipschitz contraction bound on $X_{D'}$.
- **Theorem 2.1** (`existsUnique_solution_and_tendsto_simpleIterSeq`): convergence of the simple
  iteration sequence $x^{(k)} = \mathcal{F}(x^{(k-1)})$ to the unique Carathéodory solution of
  (1.1), (2.1) in $X_{D'}$.
- **Remarks 2.2 and 2.3**: characterization of the first iteration $x^{(1)}$ starting from
  $x^{(0)} \equiv 0$ (`first_simpleIter_zero_is_linear_solution`) and specialization to the
  periodic boundary functional $\mathcal{B}(x) = x(\tau) - x(0)$ with $\|\mathcal{B}\|_0 = 1$
  and equations (2.7)–(2.8).
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2401_00310

/-! ### Section 1: Periodic Extension and Linear Periodic Boundary Value Problem -/

/-- The $\tau$-periodic extension $\tilde x : \mathbb{R} \to \mathbb{R}^n$ of a trajectory
$x \in C([0, \tau]; \mathbb{R}^n)$ for $\tau > 0$, defined by
$\tilde x(t) = x(\mathrm{fract}(t / \tau)\, \tau)$. -/
noncomputable def periodicExtendTraj {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (x : TrajSpace n τ) :
    ℝ → StateVec n :=
  fun t ↦ trajAt hτ.le x (Int.fract (t / τ) * τ)

theorem periodicExtendTraj_def {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (x : TrajSpace n τ) :
    periodicExtendTraj hτ x = fun t ↦ trajAt hτ.le x (Int.fract (t / τ) * τ) := by rfl

@[simp]
theorem periodicExtendTraj_apply {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (x : TrajSpace n τ) (t : ℝ) :
    periodicExtendTraj hτ x t = trajAt hτ.le x (Int.fract (t / τ) * τ) := by rfl

/-- The extended trajectory $\tilde x$ is $\tau$-periodic on $\mathbb{R}$. -/
theorem periodicExtendTraj_periodic {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (x : TrajSpace n τ) :
    Function.Periodic (periodicExtendTraj hτ x) τ := by
  intro t
  simp only [periodicExtendTraj_apply, add_div, div_self hτ.ne', Int.fract_add_one]

/-- On $[0, \tau)$, the periodic extension $\tilde x$ coincides with `trajAt hτ.le x`. -/
theorem periodicExtendTraj_eq_on_Ico {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (x : TrajSpace n τ) {t : ℝ}
    (ht : t ∈ Set.Ico 0 τ) :
    periodicExtendTraj hτ x t = trajAt hτ.le x t := by
  have h0 : 0 ≤ t / τ := div_nonneg ht.1 hτ.le
  have h1 : t / τ < 1 := (div_lt_one hτ).mpr ht.2
  have hfract : Int.fract (t / τ) = t / τ := Int.fract_eq_self.mpr ⟨h0, h1⟩
  rw [periodicExtendTraj_apply, hfract, div_mul_cancel₀ t hτ.ne']

/-- If $x(\tau) = x(0)$, the periodic extension $\tilde x$ coincides with $x$ on the full closed
interval $[0, \tau]$. -/
theorem periodicExtendTraj_eq_on_Icc {n : ℕ} {τ : ℝ} (hτ : 0 < τ) {x : TrajSpace n τ}
    (hper : SatisfiesPeriodicBC hτ.le x) {t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    periodicExtendTraj hτ x t = x ⟨t, ht⟩ := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · simp only [periodicExtendTraj_apply, div_self hτ.ne', Int.fract_one, zero_mul,
      trajAt_zero_time]
    exact (satisfiesPeriodicBC_iff.mp hper).symm.trans
      (congrArg x (Subtype.ext (coe_finalTime hτ.le)))
  · rw [periodicExtendTraj_eq_on_Ico hτ x ⟨ht.1, hlt⟩, trajAt_of_mem hτ.le x ht]

/-- If $x \in C([0, \tau]; \mathbb{R}^n)$ satisfies $x(\tau) = x(0)$, then its $\tau$-periodic
extension $\tilde x : \mathbb{R} \to \mathbb{R}^n$ is continuous on $\mathbb{R}$. -/
theorem continuous_periodicExtendTraj {n : ℕ} {τ : ℝ} (hτ : 0 < τ) {x : TrajSpace n τ}
    (hper : SatisfiesPeriodicBC hτ.le x) :
    Continuous (periodicExtendTraj hτ x) := by
  have hIcc0 : ContinuousOn (periodicExtendTraj hτ x) (Set.Icc 0 τ) :=
    (continuous_trajAt hτ.le x).continuousOn.congr fun t ht ↦ by
      rw [periodicExtendTraj_eq_on_Icc hτ hper ht, trajAt_of_mem hτ.le x ht]
  have hshift (k : ℤ) :
      ContinuousOn (periodicExtendTraj hτ x) (Set.Icc ((k : ℝ) * τ) (((k : ℝ) + 1) * τ)) := by
    have hcomp : ContinuousOn (fun t : ℝ ↦ periodicExtendTraj hτ x (t - (k : ℝ) * τ))
        (Set.Icc ((k : ℝ) * τ) (((k : ℝ) + 1) * τ)) :=
      hIcc0.comp (continuous_id.sub continuous_const).continuousOn fun t ht ↦
        ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
    refine hcomp.congr fun t _ ↦ ?_
    simpa [sub_add_cancel] using (periodicExtendTraj_periodic hτ x).int_mul k (t - (k : ℝ) * τ)
  rw [continuous_iff_continuousAt]
  intro t
  let k : ℤ := ⌊t / τ⌋
  have h1 : ContinuousOn (periodicExtendTraj hτ x)
      (Set.Icc (((k - 1 : ℤ) : ℝ) * τ) ((k : ℝ) * τ)) := by
    simpa [Int.cast_sub, Int.cast_one, sub_add_cancel] using hshift (k - 1)
  have hunion := ContinuousOn.union_of_isClosed h1 (hshift k) isClosed_Icc isClosed_Icc
  have hkt_le : (k : ℝ) * τ ≤ t := (le_div_iff₀ hτ).mp (Int.floor_le (t / τ))
  have ht_lt : t < ((k : ℝ) + 1) * τ := (div_lt_iff₀ hτ).mp (Int.lt_floor_add_one (t / τ))
  have hIcc_union :
      Set.Icc (((k - 1 : ℤ) : ℝ) * τ) (((k : ℝ) + 1) * τ) ⊆
        Set.Icc (((k - 1 : ℤ) : ℝ) * τ) ((k : ℝ) * τ) ∪
          Set.Icc ((k : ℝ) * τ) (((k : ℝ) + 1) * τ) := fun s hs ↦
    (le_total s ((k : ℝ) * τ)).imp (fun hle ↦ ⟨hs.1, hle⟩) (fun hge ↦ ⟨hge, hs.2⟩)
  refine (hunion.mono hIcc_union).continuousAt (Icc_mem_nhds ?_ ht_lt)
  rw [Int.cast_sub, Int.cast_one]; linarith

private lemma intervalIntegrable_exp_clm_apply {n : ℕ} {lo hi : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) {f : ℝ → StateVec n}
    (hf : IntegrableOn f (Set.Icc lo hi) volume) (t : ℝ) {a b : ℝ}
    (ha : a ∈ Set.Icc lo hi) (hb : b ∈ Set.Icc lo hi) :
    IntervalIntegrable (fun s ↦ matExpCLM A (t - s) (f s)) volume a b := by
  have hcont : Continuous (fun s ↦ matExpCLM A (t - s)) :=
    (continuous_matExpCLM A).comp (continuous_const.sub continuous_id)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := lo) (b := hi)).exists_bound_of_continuousOn
    (f := fun s ↦ matExpCLM A (t - s)) hcont.continuousOn
  have hint_Icc : IntegrableOn (fun s ↦ matExpCLM A (t - s) (f s)) (Set.Icc lo hi) volume := by
    refine Integrable.mono' (g := fun s ↦ C * ‖f s‖) (hf.norm.const_mul C) ?_ ?_
    · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hcont.aestronglyMeasurable.prodMk hf.aestronglyMeasurable)
    · rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun s hs ↦ ?_
      exact ((matExpCLM A (t - s)).le_opNorm (f s)).trans
        (mul_le_mul_of_nonneg_right (hC s hs) (norm_nonneg (f s)))
  exact (hint_Icc.mono_set (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

/-- If $x \in C([0, \tau]; \mathbb{R}^n)$ satisfies equation (1.3) on $[0, \tau]$ with
$x(\tau) = x(0)$ and $\tilde u : \mathbb{R} \to \mathbb{R}^n$ is a $\tau$-periodic extension
agreeing with $u$ on $[0, \tau)$, then the $\tau$-periodic extension $\tilde x$ satisfies
equation (1.3) with input $\tilde u$ for all $t \in \mathbb{R}$. -/
theorem periodicExtendTraj_eq_variationOfConstants {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {A : Matrix (Fin n) (Fin n) ℝ} {g : StateVec n → StateVec n}
    {u u_ext : ℝ → StateVec n} {x : TrajSpace n τ}
    (hsol : IsVariationOfConstantsSolution hτ.le A g u x)
    (hper : SatisfiesPeriodicBC hτ.le x)
    (hu_per : Function.Periodic u_ext τ)
    (hu_eq : ∀ s ∈ Set.Ico 0 τ, u_ext s = u s)
    (t : ℝ) :
    periodicExtendTraj hτ x t =
      matCLM (matExp A t) (periodicExtendTraj hτ x 0) +
        ∫ s in (0 : ℝ)..t,
          matCLM (matExp A (t - s)) (g (periodicExtendTraj hτ x s) + u_ext s) := by
  let f : ℝ → StateVec n := fun s ↦ g (trajAt hτ.le x s) + u s
  let f_ext : ℝ → StateVec n := fun s ↦ g (periodicExtendTraj hτ x s) + u_ext s
  let x₀ : StateVec n := x (initTime hτ.le)
  have hvoc := isVariationOfConstantsSolution_def hτ.le A g u x ▸ hsol
  have hint : IntegrableOn (fun s ↦ g (trajAt hτ.le x s) + u s) (Set.Icc 0 τ) volume := hvoc.1
  have hsol_eq := hvoc.2
  have hf_per : Function.Periodic f_ext τ := fun s ↦ by
    dsimp [f_ext]; rw [periodicExtendTraj_periodic hτ x s, hu_per s]
  have hf_eq_Ico : ∀ s ∈ Set.Ico 0 τ, f_ext s = f s := fun s hs ↦ by
    dsimp [f_ext, f]; rw [periodicExtendTraj_eq_on_Ico hτ x hs, hu_eq s hs]
  have hne_τ : ∀ᵐ s : ℝ ∂volume, s ≠ τ := by rw [ae_iff]; simp
  have hint_ext0 : IntegrableOn f_ext (Set.Icc 0 τ) volume := by
    refine hint.congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hne_τ] with s hs hmem
    exact (hf_eq_Ico s ⟨hmem.1, lt_of_le_of_ne hmem.2 hs⟩).symm
  have hcell : ∀ k : ℤ,
      IntervalIntegrable f_ext volume ((k : ℝ) * τ) (((k + 1 : ℤ) : ℝ) * τ) := fun k ↦ by
    have h0 := ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ.le).mpr hint_ext0).comp_sub_right
      ((k : ℝ) * τ)
    have hfun : (fun s ↦ f_ext (s - (k : ℝ) * τ)) = f_ext := funext fun s ↦ by
      simpa [sub_add_cancel] using (hf_per.int_mul k (s - (k : ℝ) * τ)).symm
    rw [hfun, zero_add] at h0
    simpa [Int.cast_add, Int.cast_one, add_mul, one_mul, add_comm] using h0
  have hspan : ∀ (k : ℤ) (m : ℕ),
      IntervalIntegrable f_ext volume ((k : ℝ) * τ) (((k + m : ℤ) : ℝ) * τ) := fun k m ↦ by
    induction m with
    | zero => simp
    | succ m ih => exact ih.trans (by simpa [Int.cast_add, add_assoc] using hcell (k + m))
  have hint_exp (c a b : ℝ) :
      IntervalIntegrable (fun s ↦ matExpCLM A (c - s) (f_ext s)) volume a b := by
    let k₁ : ℤ := ⌊min a b / τ⌋
    let k₂ : ℤ := ⌈max a b / τ⌉
    have hk₁ : (k₁ : ℝ) * τ ≤ min a b := (le_div_iff₀ hτ).mp (Int.floor_le _)
    have hk₂ : max a b ≤ (k₂ : ℝ) * τ := (div_le_iff₀ hτ).mp (Int.le_ceil _)
    have hle : (k₁ : ℝ) * τ ≤ (k₂ : ℝ) * τ := hk₁.trans (min_le_max.trans hk₂)
    have hk_eq : k₁ + ((k₂ - k₁).toNat : ℤ) = k₂ := by
      have : k₁ ≤ k₂ := Int.cast_le.mp (le_of_mul_le_mul_right hle hτ); omega
    exact intervalIntegrable_exp_clm_apply A
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp (hk_eq ▸ hspan k₁ (k₂ - k₁).toNat))
      c ⟨hk₁.trans (min_le_left _ _), (le_max_left _ _).trans hk₂⟩
        ⟨hk₁.trans (min_le_right _ _), (le_max_right _ _).trans hk₂⟩
  let I : ℤ → StateVec n := fun k ↦
    matExpCLM A ((k : ℝ) * τ) x₀ +
      ∫ s in (0 : ℝ)..((k : ℝ) * τ), matExpCLM A ((k : ℝ) * τ - s) (f_ext s)
  have hshift_eq (k : ℤ) (r : ℝ) :
      matExpCLM A ((k : ℝ) * τ + r) x₀ +
        ∫ s in (0 : ℝ)..((k : ℝ) * τ + r), matExpCLM A ((k : ℝ) * τ + r - s) (f_ext s) =
        matExpCLM A r (I k) + ∫ s in (0 : ℝ)..r, matExpCLM A (r - s) (f_ext s) := by
    let T : ℝ := (k : ℝ) * τ
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_exp (T + r) 0 T) (hint_exp (T + r) T (T + r))]
    have h1 : ∫ s in (0 : ℝ)..T, matExpCLM A (T + r - s) (f_ext s) =
        matExpCLM A r (∫ s in (0 : ℝ)..T, matExpCLM A (T - s) (f_ext s)) := by
      rw [← (matExpCLM A r).intervalIntegral_comp_comm (hint_exp T 0 T)]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        rw [← matExpCLM_add_apply, show r + (T - s) = T + r - s by ring]
    have h2 : ∫ s in T..(T + r), matExpCLM A (T + r - s) (f_ext s) =
        ∫ s in (0 : ℝ)..r, matExpCLM A (r - s) (f_ext s) := by
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun s ↦ matExpCLM A (T + r - s) (f_ext s)) T (a := (0 : ℝ)) (b := r)
      rw [zero_add, add_comm r T] at hcomp; rw [← hcomp]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        rw [show T + r - (s + T) = r - s by ring, hf_per.int_mul k s]
    rw [h1, h2, ← add_assoc, add_comm T r, matExpCLM_add_apply, ← map_add]
  have hperiod : matExpCLM A τ x₀ + ∫ s in (0 : ℝ)..τ, matExpCLM A (τ - s) (f_ext s) = x₀ := by
    have hτ_eq := hsol_eq (finalTime hτ.le)
    rw [satisfiesPeriodicBC_iff.mp hper, coe_finalTime] at hτ_eq
    have hcongr : ∫ s in (0 : ℝ)..τ, matExpCLM A (τ - s) (f_ext s) =
        ∫ s in (0 : ℝ)..τ, matExpCLM A (τ - s) (f s) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne_τ] with s hs hmem
      rw [Set.uIoc_of_le hτ.le] at hmem
      rw [hf_eq_Ico s ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hs⟩]
    rw [hcongr, ← hτ_eq]
  have hIk (k : ℤ) : I k = x₀ := by
    refine Int.induction_on k (by simp [I, matExpCLM_zero]) (fun m ih ↦ ?_) (fun m ih ↦ ?_)
    · have hcast : (((m : ℤ) + 1 : ℤ) : ℝ) * τ = ((m : ℤ) : ℝ) * τ + τ := by push_cast; ring
      dsimp only [I]; rw [hcast]; exact (hshift_eq (m : ℤ) τ).trans (by rw [ih, hperiod])
    · have hcast : ((-(m : ℤ) - 1 : ℤ) : ℝ) * τ + τ = ((-(m : ℤ) : ℤ) : ℝ) * τ := by
        push_cast; ring
      have h1 : I (-(m : ℤ)) =
          matExpCLM A τ (I (-(m : ℤ) - 1)) +
            ∫ s in (0 : ℝ)..τ, matExpCLM A (τ - s) (f_ext s) := by
        dsimp only [I]; rw [← hcast]; exact hshift_eq (-(m : ℤ) - 1) τ
      have hEq := add_right_cancel (h1.symm.trans (ih.trans hperiod.symm))
      simpa [matExpCLM_neg_apply_self] using congrArg (matExpCLM A (-τ)) hEq
  let k : ℤ := ⌊t / τ⌋
  let r : ℝ := Int.fract (t / τ) * τ
  have hr0 : 0 ≤ r := mul_nonneg (Int.fract_nonneg _) hτ.le
  have hr_lt : r < τ := by simpa using mul_lt_mul_of_pos_right (Int.fract_lt_one (t / τ)) hτ
  have ht_eq : (k : ℝ) * τ + r = t := by
    rw [← add_mul, Int.floor_add_fract, div_mul_cancel₀ t hτ.ne']
  have hx0_ext : periodicExtendTraj hτ x 0 = x₀ := by
    simp [periodicExtendTraj_apply, trajAt_zero_time, x₀]
  simp only [← matExpCLM_def, hx0_ext]
  change periodicExtendTraj hτ x t =
    matExpCLM A t x₀ + ∫ s in (0 : ℝ)..t, matExpCLM A (t - s) (f_ext s)
  have hcongr_r : ∫ s in (0 : ℝ)..r, matExpCLM A (r - s) (f_ext s) =
      ∫ s in (0 : ℝ)..r, matExpCLM A (r - s) (f s) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hr0] at hs; rw [hf_eq_Ico s ⟨hs.1, hs.2.trans_lt hr_lt⟩]
  rw [← ht_eq, hshift_eq k r, hIk k, hcongr_r, ht_eq, periodicExtendTraj_apply,
    trajAt_of_mem hτ.le x ⟨hr0, hr_lt.le⟩]
  exact hsol_eq ⟨r, ⟨hr0, hr_lt.le⟩⟩

private lemma volterra_traj_isCaratheodorySolution {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n) (u : ℝ → StateVec n)
    (x₀ : StateVec n) {x : TrajSpace n τ}
    (hint : IntegrableOn (fun s ↦ g (trajAt hτ x s) + u s) (Set.Icc 0 τ) volume)
    (hx : x = expTrajCLM A x₀ + volterraForcingTraj hτ A (fun s ↦ g (trajAt hτ x s) + u s)) :
    IsCaratheodorySolution hτ A g u x := by
  rw [isCaratheodorySolution_iff_isVariationOfConstantsSolution,
    isVariationOfConstantsSolution_def]
  refine ⟨hint, fun t ↦ ?_⟩
  have hx0 : x (initTime hτ) = x₀ := by
    rw [hx, ContinuousMap.add_apply, volterraForcingTraj_initTime, add_zero,
      expTrajCLM_apply, coe_initTime, matExpCLM_zero, ContinuousLinearMap.id_apply]
  have hxt : x t = ((expTrajCLM A x₀ +
      volterraForcingTraj hτ A (fun s ↦ g (trajAt hτ x s) + u s)) : TrajSpace n τ) t :=
    congrArg (fun y : TrajSpace n τ ↦ y t) hx
  rw [hxt, ContinuousMap.add_apply, expTrajCLM_apply, hx0,
    volterraForcingTraj_apply_of_integrableOn hτ A hint t]

private lemma periodicInitialValue_zero_nonlinear {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (u : ℝ → StateVec n) (x : TrajSpace n τ) :
    periodicInitialValue hτ A 0 u x = periodicInitialValue hτ A 0 u 0 := by
  rw [periodicInitialValue_def, periodicInitialValue_def]
  rfl

/-- Explicit $\tau$-periodic Carathéodory solution of the linear system $\dot x = A x + u(t)$
($g \equiv 0$) on $[0, \tau]$ with initial value given by formula (1.4). -/
noncomputable def linearPeriodicSolution {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (u : ℝ → StateVec n) : TrajSpace n τ :=
  expTrajCLM A (periodicInitialValue hτ A 0 u 0) + volterraForcingTraj hτ A u

theorem linearPeriodicSolution_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (u : ℝ → StateVec n) :
    linearPeriodicSolution hτ A u =
      expTrajCLM A (periodicInitialValue hτ A 0 u 0) + volterraForcingTraj hτ A u := by rfl

@[simp]
theorem linearPeriodicSolution_initTime {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (u : ℝ → StateVec n) :
    linearPeriodicSolution hτ A u (initTime hτ) = periodicInitialValue hτ A 0 u 0 := by
  change expTrajCLM A (periodicInitialValue hτ A 0 u 0) (initTime hτ) +
    volterraForcingTraj hτ A u (initTime hτ) = _
  rw [volterraForcingTraj_initTime, add_zero, expTrajCLM_apply, coe_initTime,
    matExpCLM_zero, ContinuousLinearMap.id_apply]

/-- For $g \equiv 0$ and any admissible control $u \in L^\infty([0, \tau]; \mathbb{R}^n)$, under
assumption $(A1)$, `linearPeriodicSolution` is a Carathéodory solution of (1.1) satisfying the
periodic boundary condition (1.2) and initial value formula (1.4). -/
theorem isCaratheodorySolution_linearPeriodicSolution {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin n) (Fin n) ℝ} {u : ℝ → StateVec n}
    (hA1 : HasNonresonantPeriod A τ) (hu : IsAdmissibleControl τ u) :
    IsCaratheodorySolution hτ A 0 u (linearPeriodicSolution hτ A u) ∧
      SatisfiesPeriodicBC hτ (linearPeriodicSolution hτ A u) ∧
      linearPeriodicSolution hτ A u (initTime hτ) =
        periodicInitialValue hτ A 0 u (linearPeriodicSolution hτ A u) := by
  have hint0 : IntegrableOn (fun s ↦ (0 : StateVec n → StateVec n)
      (trajAt hτ (linearPeriodicSolution hτ A u) s) + u s) (Set.Icc 0 τ) volume := by
    simpa using hu.integrableOn
  have hfeq : (fun s ↦ (0 : StateVec n → StateVec n)
      (trajAt hτ (linearPeriodicSolution hτ A u) s) + u s) = u := by
    ext s; simp
  have hsol : IsCaratheodorySolution hτ A 0 u (linearPeriodicSolution hτ A u) := by
    refine volterra_traj_isCaratheodorySolution hτ A 0 u (periodicInitialValue hτ A 0 u 0)
      hint0 ?_
    rw [hfeq, linearPeriodicSolution_def]
  refine ⟨hsol, ?_, ?_⟩
  · rw [satisfiesPeriodicBC_iff, linearPeriodicSolution_initTime]
    let x₀ := periodicInitialValue hτ A 0 u 0
    change expTrajCLM A x₀ (finalTime hτ) + volterraForcingTraj hτ A u (finalTime hτ) = x₀
    rw [expTrajCLM_apply, coe_finalTime,
      volterraForcingTraj_apply_of_integrableOn hτ A hu.integrableOn (finalTime hτ),
      coe_finalTime]
    have h_inv : matCLM (matExp A (-τ) - 1) x₀ =
        ∫ s in (0 : ℝ)..τ, matExpCLM A (-s) (u s) := by
      dsimp only [x₀]
      rw [periodicInitialValue_def, ← matCLM_mul_apply,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hasNonresonantPeriod_iff.mp hA1)),
        matCLM_one, ContinuousLinearMap.id_apply]
      simp
    have h_exp_x0 : matExpCLM A (-τ) x₀ - x₀ =
        ∫ s in (0 : ℝ)..τ, matExpCLM A (-s) (u s) := by
      simpa [matCLM_sub, matCLM_one, matExpCLM_def] using h_inv
    have hint_u : IntervalIntegrable (fun s ↦ matExpCLM A (-s) (u s)) volume 0 τ := by
      have h1 := intervalIntegrable_exp_clm_apply A hu.integrableOn 0
        (Set.left_mem_Icc.mpr hτ) (Set.right_mem_Icc.mpr hτ)
      simpa [zero_sub] using h1
    have hpull : ∫ s in (0 : ℝ)..τ, matExpCLM A (τ - s) (u s) =
        matExpCLM A τ (∫ s in (0 : ℝ)..τ, matExpCLM A (-s) (u s)) := by
      rw [← (matExpCLM A τ).intervalIntegral_comp_comm hint_u]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← matExpCLM_add_apply, sub_eq_add_neg]
    rw [hpull, ← h_exp_x0, map_sub, matExpCLM_apply_neg_self, add_sub_cancel]
  · rw [linearPeriodicSolution_initTime]
    exact (periodicInitialValue_zero_nonlinear hτ A u _).symm

/-- **Existence and uniqueness of periodic Carathéodory solutions in the linear case
($g \equiv 0$)** (Section 1, p. 2): if assumption $(A1)$ holds, then for any
$u \in L^\infty([0, \tau]; \mathbb{R}^n)$, the linear system $\dot x = A x + u(t)$ has a unique
Carathéodory solution on $[0, \tau]$ satisfying $x(\tau) = x(0)$. -/
theorem existsUnique_linear_periodic_caratheodorySolution {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin n) (Fin n) ℝ} {u : ℝ → StateVec n}
    (hA1 : HasNonresonantPeriod A τ) (hu : IsAdmissibleControl τ u) :
    ∃! x : TrajSpace n τ, IsCaratheodorySolution hτ A 0 u x ∧ SatisfiesPeriodicBC hτ x := by
  refine ⟨linearPeriodicSolution hτ A u,
    ⟨(isCaratheodorySolution_linearPeriodicSolution hτ hA1 hu).1,
      (isCaratheodorySolution_linearPeriodicSolution hτ hA1 hu).2.1⟩, ?_⟩
  rintro y ⟨hysol, hyper⟩
  have hy0 : y (initTime hτ) = periodicInitialValue hτ A 0 u 0 := by
    rw [init_eq_periodicInitialValue_of_periodic_solution hτ hA1 hysol hyper,
      periodicInitialValue_zero_nonlinear]
  have hy_voc_all :=
    (isCaratheodorySolution_iff_isVariationOfConstantsSolution hτ A 0 u y).mp hysol
  rw [isVariationOfConstantsSolution_def] at hy_voc_all
  have hy_voc := hy_voc_all.2
  ext t
  rw [hy_voc t, hy0, linearPeriodicSolution_def, ContinuousMap.add_apply, expTrajCLM_apply,
    volterraForcingTraj_apply_of_integrableOn hτ A hu.integrableOn t]
  simp

/-! ### Section 2: Fixed-Point Equivalence for the Picard Boundary Operator -/

/-- If $\det(\mathcal{B}_\tau) \neq 0$, then every image $\mathcal{F}(x)$ of the generating operator
(2.3)–(2.4) satisfies the affine boundary condition $\mathcal{B}(\mathcal{F}(x)) = \beta$. -/
theorem boundaryValue_picardBoundaryOperator {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (β : StateVec n)
    (x : TrajSpace n τ) (hB : (boundaryMatrix B A).det ≠ 0) :
    SatisfiesAffineBC B β (picardBoundaryOperator hτ B A g u β x) := by
  rw [satisfiesAffineBC_iff, picardBoundaryOperator_def, map_add,
    ← matCLM_boundaryMatrix_apply, boundaryConstFunctional_def, ← map_sub,
    ← matCLM_mul_apply, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),
    matCLM_one, ContinuousLinearMap.id_apply, sub_add_cancel]

/-- **Fixed-point characterization of the boundary value problem (1.1), (2.1)**:
assuming $\det(\mathcal{B}_\tau) \neq 0$ and $s \mapsto g(x(s)) + u(s)$ is integrable on
$[0, \tau]$, $x$ is a Carathéodory solution of (1.1) satisfying $\mathcal{B}(x) = \beta$ if and
only if $\mathcal{F}(x) = x$. -/
theorem isCaratheodorySolution_and_satisfiesAffineBC_iff_fixedPoint {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (β : StateVec n)
    (x : TrajSpace n τ) (hB : (boundaryMatrix B A).det ≠ 0)
    (hint : IntegrableOn (fun s ↦ g (trajAt hτ x s) + u s) (Set.Icc 0 τ) volume) :
    IsCaratheodorySolution hτ A g u x ∧ SatisfiesAffineBC B β x ↔
      picardBoundaryOperator hτ B A g u β x = x := by
  constructor
  · rintro ⟨hsol, hbc⟩
    have hvoc_all :=
      (isCaratheodorySolution_iff_isVariationOfConstantsSolution hτ A g u x).mp hsol
    rw [isVariationOfConstantsSolution_def] at hvoc_all
    have hvoc := hvoc_all.2
    have hx_split : x = expTrajCLM A (x (initTime hτ)) +
        volterraForcingTraj hτ A (fun s ↦ g (trajAt hτ x s) + u s) := by
      ext t
      rw [hvoc t, ContinuousMap.add_apply, expTrajCLM_apply,
        volterraForcingTraj_apply_of_integrableOn hτ A hint t]
    have hBx : B x = matCLM (boundaryMatrix B A) (x (initTime hτ)) +
        B (volterraForcingTraj hτ A (fun s ↦ g (trajAt hτ x s) + u s)) := by
      conv_lhs => rw [hx_split]
      rw [map_add, matCLM_boundaryMatrix_apply]
    rw [satisfiesAffineBC_iff.mp hbc] at hBx
    have hB_init : matCLM (boundaryMatrix B A) (x (initTime hτ)) =
        β - B (volterraForcingTraj hτ A (fun s ↦ g (trajAt hτ x s) + u s)) :=
      eq_sub_of_add_eq hBx.symm
    have hinit_eq : boundaryConstFunctional hτ B A g u β x = x (initTime hτ) := by
      rw [boundaryConstFunctional_def, ← map_sub, ← hB_init, ← matCLM_mul_apply,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB), matCLM_one,
        ContinuousLinearMap.id_apply]
    rw [picardBoundaryOperator_def, hinit_eq, ← hx_split]
  · intro hfp
    refine ⟨?_, ?_⟩
    · refine volterra_traj_isCaratheodorySolution hτ A g u
        (boundaryConstFunctional hτ B A g u β x) hint ?_
      rw [← picardBoundaryOperator_def, hfp]
    · rw [← hfp]
      exact boundaryValue_picardBoundaryOperator hτ B A g u β x hB

/-! ### Domain Sets $X_D$, Assumptions $(A2)$–$(A4)$, and Linearized Operators (2.5)–(2.6) -/

/-- If $D \subset \mathbb{R}^n$ is closed, then $X_D = \{x \in X \mid \forall t,\, x(t) \in D\}$
is closed in $X = C([0, \tau]; \mathbb{R}^n)$. -/
theorem isClosed_setOf_trajectoryInDomain {n : ℕ} {τ : ℝ} {D : Set (StateVec n)}
    (hD : IsClosed D) :
    IsClosed {x : TrajSpace n τ | TrajectoryInDomain D x} := by
  have heq : {x : TrajSpace n τ | TrajectoryInDomain D x} =
      ⋂ t : TimeInterval τ, (evalTrajCLM t) ⁻¹' D := by
    ext x
    simp [trajectoryInDomain_iff]
  rw [heq]
  exact isClosed_iInter fun t ↦ hD.preimage (evalTrajCLM t).continuous

/-- If $D \subset \mathbb{R}^n$ is convex, then $X_D = \{x \in X \mid \forall t,\, x(t) \in D\}$
is convex in $X = C([0, \tau]; \mathbb{R}^n)$. -/
theorem convex_setOf_trajectoryInDomain {n : ℕ} {τ : ℝ} {D : Set (StateVec n)}
    (hD : Convex ℝ D) :
    Convex ℝ {x : TrajSpace n τ | TrajectoryInDomain D x} := by
  intro x hx y hy a b ha hb hab
  rw [Set.mem_ofPred_eq, trajectoryInDomain_iff]
  intro t
  exact hD (trajectoryInDomain_iff.mp hx t) (trajectoryInDomain_iff.mp hy t) ha hb hab

/-- Exponential growth bound in assumption $(A2)$:
$M \ge 1$, $\omega > 0$, and $\|e^{tA}\| \le M e^{\omega |t|}$ for all $t \in [-\tau, \tau]$. -/
def HasExpGrowthBound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (τ M ω : ℝ) : Prop :=
  1 ≤ M ∧ 0 < ω ∧ ∀ t ∈ Set.Icc (-τ) τ, ‖matExp A t‖ ≤ M * Real.exp (ω * |t|)

theorem hasExpGrowthBound_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (τ M ω : ℝ) :
    HasExpGrowthBound A τ M ω =
      (1 ≤ M ∧ 0 < ω ∧ ∀ t ∈ Set.Icc (-τ) τ, ‖matExp A t‖ ≤ M * Real.exp (ω * |t|)) := by rfl

@[simp]
theorem hasExpGrowthBound_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {τ M ω : ℝ} :
    HasExpGrowthBound A τ M ω ↔
      1 ≤ M ∧ 0 < ω ∧ ∀ t ∈ Set.Icc (-τ) τ, ‖matExp A t‖ ≤ M * Real.exp (ω * |t|) := by rfl

/-- Jacobian regularity and norm bound in assumption $(A2)$:
$L \ge 0$, $g'$ is continuous on $D$, and at every $\xi \in D$, $g$ has Fréchet derivative
$g'(\xi)$ within $D$ with $\|g'(\xi)\| \le L$. -/
def HasJacobianBoundOn {n : ℕ} (D : Set (StateVec n)) (g : StateVec n → StateVec n)
    (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ContinuousOn g' D ∧
    ∀ ξ ∈ D, HasFDerivWithinAt g (matCLM (g' ξ)) D ξ ∧ ‖g' ξ‖ ≤ L

theorem hasJacobianBoundOn_def {n : ℕ} (D : Set (StateVec n)) (g : StateVec n → StateVec n)
    (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ) (L : ℝ) :
    HasJacobianBoundOn D g g' L =
      (0 ≤ L ∧ ContinuousOn g' D ∧
        ∀ ξ ∈ D, HasFDerivWithinAt g (matCLM (g' ξ)) D ξ ∧ ‖g' ξ‖ ≤ L) := by rfl

@[simp]
theorem hasJacobianBoundOn_iff {n : ℕ} {D : Set (StateVec n)} {g : StateVec n → StateVec n}
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} {L : ℝ} :
    HasJacobianBoundOn D g g' L ↔
      0 ≤ L ∧ ContinuousOn g' D ∧
        ∀ ξ ∈ D, HasFDerivWithinAt g (matCLM (g' ξ)) D ξ ∧ ‖g' ξ‖ ≤ L := by rfl

theorem HasJacobianBoundOn.continuousOn_nonlinearity {n : ℕ} {D : Set (StateVec n)}
    {g : StateVec n → StateVec n} {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (h : HasJacobianBoundOn D g g' L) :
    ContinuousOn g D :=
  fun ξ hξ ↦ ((h.2.2 ξ hξ).1).continuousWithinAt

/-- Mean-value Lipschitz estimate on any convex subset $D' \subseteq D$: under assumption $(A2)$,
$\|g(\xi_1) - g(\xi_2)\| \le L \|\xi_1 - \xi_2\|$ for all $\xi_1, \xi_2 \in D'$. -/
theorem HasJacobianBoundOn.norm_sub_le {n : ℕ} {D D' : Set (StateVec n)}
    {g : StateVec n → StateVec n} {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (h : HasJacobianBoundOn D g g' L) (hD'_sub : D' ⊆ D) (hD'_conv : Convex ℝ D')
    {ξ₁ ξ₂ : StateVec n} (hξ₁ : ξ₁ ∈ D') (hξ₂ : ξ₂ ∈ D') :
    ‖g ξ₁ - g ξ₂‖ ≤ L * ‖ξ₁ - ξ₂‖ := by
  exact hD'_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := g) (f' := fun ξ ↦ matCLM (g' ξ))
    (fun ξ hξ ↦ ((h.2.2 ξ (hD'_sub hξ)).1).mono hD'_sub)
    (fun ξ hξ ↦ (norm_matCLM (g' ξ)).trans_le (h.2.2 ξ (hD'_sub hξ)).2)
    hξ₂ hξ₁

theorem HasJacobianBoundOn.continuous_comp_trajAt {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {D D' : Set (StateVec n)} {g : StateVec n → StateVec n}
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (h : HasJacobianBoundOn D g g' L) (hD'_sub : D' ⊆ D)
    {x : TrajSpace n τ} (hx : TrajectoryInDomain D' x) :
    Continuous (fun s ↦ g (trajAt hτ x s)) :=
  h.continuousOn_nonlinearity.comp_continuous (continuous_trajAt hτ x) fun s ↦
    hD'_sub (hx.trajAt_mem hτ s)

theorem HasJacobianBoundOn.integrableOn_add_control {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {D D' : Set (StateVec n)} {g : StateVec n → StateVec n}
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} {L : ℝ} {u : ℝ → StateVec n}
    (h : HasJacobianBoundOn D g g' L) (hD'_sub : D' ⊆ D)
    {x : TrajSpace n τ} (hx : TrajectoryInDomain D' x) (hu : IsAdmissibleControl τ u) :
    IntegrableOn (fun s ↦ g (trajAt hτ x s) + u s) (Set.Icc 0 τ) volume :=
  ((h.continuous_comp_trajAt hτ hD'_sub hx).continuousOn.integrableOn_Icc).add hu.integrableOn

/-- Contraction factor
$q = \frac{L M (e^{\omega \tau} - 1)}{\omega}
(1 + M \|\mathcal{B}_\tau^{-1}\| e^{\omega \tau} \|\mathcal{B}\|_0)$ from assumption $(A4)$. -/
noncomputable def simpleIterContractionFactor {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ) (L M ω : ℝ) : ℝ :=
  (L * M * (Real.exp (ω * τ) - 1) *
    (1 + M * ‖(boundaryMatrix B A)⁻¹‖ * Real.exp (ω * τ) * restrictedBoundaryNorm hτ B)) / ω

theorem simpleIterContractionFactor_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ) (L M ω : ℝ) :
    simpleIterContractionFactor hτ B A L M ω =
      (L * M * (Real.exp (ω * τ) - 1) *
        (1 + M * ‖(boundaryMatrix B A)⁻¹‖ * Real.exp (ω * τ) *
          restrictedBoundaryNorm hτ B)) / ω := by rfl

theorem simpleIterContractionFactor_nonneg {n : ℕ} {τ L M ω : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hL : 0 ≤ L) (hM : 1 ≤ M) (hω : 0 < ω) :
    0 ≤ simpleIterContractionFactor hτ B A L M ω := by
  rw [simpleIterContractionFactor]
  have hM0 : 0 ≤ M := by linarith
  have hexp : 0 ≤ Real.exp (ω * τ) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hω.le hτ))
  have hB0 : 0 ≤ restrictedBoundaryNorm hτ B := restrictedBoundaryNorm_nonneg hτ B
  positivity

private lemma integral_exp_omega_sub {ω : ℝ} (hω : 0 < ω) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, Real.exp (ω * (t - s))) = (Real.exp (ω * t) - 1) / ω := by
  have hd : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun r ↦ -Real.exp (ω * (t - r)) / ω) (Real.exp (ω * (t - s))) s :=
    fun s _ ↦ by
      have h1 : HasDerivAt (fun r ↦ ω * (t - r)) (-ω) s := by
        simpa using ((hasDerivAt_id s).const_sub t).const_mul ω
      have h2 := (h1.exp.neg).div_const ω
      simpa [mul_div_cancel_right₀ _ hω.ne'] using h2
  have hint : IntervalIntegrable (fun s ↦ Real.exp (ω * (t - s))) volume 0 t :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
  ring

private lemma norm_expTrajCLM_apply_le {n : ℕ} {τ M ω : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA2 : HasExpGrowthBound A τ M ω) (ξ₀ : StateVec n) :
    ‖(expTrajCLM A ξ₀ : TrajSpace n τ)‖ ≤ M * Real.exp (ω * τ) * ‖ξ₀‖ := by
  rcases hA2 with ⟨hM, hω, hexp⟩
  have hM0 : 0 ≤ M := by linarith
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  rw [expTrajCLM_apply]
  have ht_mem : (t : ℝ) ∈ Set.Icc (-τ) τ := ⟨by linarith [t.2.1, hτ], t.2.2⟩
  have h1 : ‖matExpCLM A (t : ℝ)‖ ≤ M * Real.exp (ω * τ) := by
    rw [norm_matExpCLM]
    refine (hexp (t : ℝ) ht_mem).trans ?_
    rw [abs_of_nonneg t.2.1]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 hω.le)) hM0
  exact ((matExpCLM A (t : ℝ)).le_opNorm ξ₀).trans
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg ξ₀))

private lemma norm_volterraForcingTraj_le {n : ℕ} {τ M ω C : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA2 : HasExpGrowthBound A τ M ω)
    {f : ℝ → StateVec n} (hf : IntegrableOn f (Set.Icc 0 τ) volume)
    (hC : 0 ≤ C) (hbnd : ∀ s ∈ Set.Icc 0 τ, ‖f s‖ ≤ C) :
    ‖volterraForcingTraj hτ A f‖ ≤ (M * (Real.exp (ω * τ) - 1) / ω) * C := by
  rcases hA2 with ⟨hM, hω, hexp⟩
  have hM0 : 0 ≤ M := by linarith
  have hexp_nonneg : 0 ≤ Real.exp (ω * τ) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hω.le hτ))
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  rw [volterraForcingTraj_apply_of_integrableOn hτ A hf t]
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have htτ : (t : ℝ) ≤ τ := t.2.2
  have hint_lhs : IntervalIntegrable
      (fun s ↦ ‖matExpCLM A ((t : ℝ) - s) (f s)‖) volume 0 (t : ℝ) :=
    (intervalIntegrable_exp_clm_apply A hf (t : ℝ)
      (Set.left_mem_Icc.mpr hτ) t.2).norm
  have hint_rhs : IntervalIntegrable
      (fun s ↦ M * C * Real.exp (ω * ((t : ℝ) - s))) volume 0 (t : ℝ) :=
    (continuous_const.mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable 0 (t : ℝ)
  calc ‖∫ s in (0 : ℝ)..(t : ℝ), matExpCLM A ((t : ℝ) - s) (f s)‖
      ≤ ∫ s in (0 : ℝ)..(t : ℝ), ‖matExpCLM A ((t : ℝ) - s) (f s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht0
    _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), M * C * Real.exp (ω * ((t : ℝ) - s)) := by
        refine intervalIntegral.integral_mono_on ht0 hint_lhs hint_rhs fun s hs ↦ ?_
        have hs_mem : s ∈ Set.Icc 0 τ := ⟨hs.1, hs.2.trans htτ⟩
        have hts_mem : (t : ℝ) - s ∈ Set.Icc (-τ) τ :=
          ⟨by linarith [hs.2, ht0, htτ], by linarith [hs.1, htτ]⟩
        have hts_nonneg : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hs.2
        have h1 : ‖matExpCLM A ((t : ℝ) - s)‖ ≤ M * Real.exp (ω * ((t : ℝ) - s)) := by
          rw [norm_matExpCLM]
          simpa [abs_of_nonneg hts_nonneg] using hexp ((t : ℝ) - s) hts_mem
        calc ‖matExpCLM A ((t : ℝ) - s) (f s)‖
            ≤ ‖matExpCLM A ((t : ℝ) - s)‖ * ‖f s‖ := (matExpCLM A ((t : ℝ) - s)).le_opNorm (f s)
          _ ≤ (M * Real.exp (ω * ((t : ℝ) - s))) * C :=
              mul_le_mul h1 (hbnd s hs_mem) (norm_nonneg _) (by positivity)
          _ = M * C * Real.exp (ω * ((t : ℝ) - s)) := by ring
    _ = M * C * ((Real.exp (ω * (t : ℝ)) - 1) / ω) := by
        rw [intervalIntegral.integral_const_mul, integral_exp_omega_sub hω (t : ℝ)]
    _ ≤ M * C * ((Real.exp (ω * τ) - 1) / ω) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine div_le_div_of_nonneg_right ?_ hω.le
        exact sub_le_sub_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htτ hω.le)) 1
    _ = (M * (Real.exp (ω * τ) - 1) / ω) * C := by ring

/-- Linearized Volterra trajectory $t \mapsto \int_0^t e^{(t-s)A} g'(x(s)) \delta x(s)\,ds$
appearing in equations (2.5)–(2.6). -/
noncomputable def volterraLinearTraj {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x δx : TrajSpace n τ) : TrajSpace n τ :=
  volterraForcingTraj hτ A (fun s ↦ matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s))

theorem volterraLinearTraj_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x δx : TrajSpace n τ) :
    volterraLinearTraj hτ A g' x δx =
      volterraForcingTraj hτ A (fun s ↦ matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s)) := by rfl

@[simp]
theorem volterraLinearTraj_initTime {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x δx : TrajSpace n τ) :
    volterraLinearTraj hτ A g' x δx (initTime hτ) = 0 :=
  volterraForcingTraj_initTime hτ A _

/-- **Equation (2.6)**: linearized boundary functional
$c'_x(\delta x) = -\mathcal{B}_\tau^{-1} \mathcal{B}\left(\int_0^t e^{(t-s)A} g'(x(s))
\delta x(s)\,ds\right)$. -/
noncomputable def boundaryConstDeriv {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ)
    (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ) (x δx : TrajSpace n τ) : StateVec n :=
  -matCLM (boundaryMatrix B A)⁻¹ (B (volterraLinearTraj hτ A g' x δx))

theorem boundaryConstDeriv_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ)
    (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ) (x δx : TrajSpace n τ) :
    boundaryConstDeriv hτ B A g' x δx =
      -matCLM (boundaryMatrix B A)⁻¹ (B (volterraLinearTraj hτ A g' x δx)) := by rfl

/-- **Equation (2.5)**: Fréchet derivative action
$\mathcal{F}'(x)(\delta x)(t) = e^{tA} c'_x(\delta x) + \int_0^t e^{(t-s)A} g'(x(s))
\delta x(s)\,ds$. -/
noncomputable def picardBoundaryDeriv {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ)
    (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ) (x δx : TrajSpace n τ) : TrajSpace n τ :=
  expTrajCLM A (boundaryConstDeriv hτ B A g' x δx) + volterraLinearTraj hτ A g' x δx

theorem picardBoundaryDeriv_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ)
    (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ) (x δx : TrajSpace n τ) :
    picardBoundaryDeriv hτ B A g' x δx =
      expTrajCLM A (boundaryConstDeriv hτ B A g' x δx) + volterraLinearTraj hτ A g' x δx := by rfl

private lemma integrableOn_matCLM_g'_apply {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} {x : TrajSpace n τ}
    (hcont : Continuous (fun s ↦ g' (trajAt hτ x s))) (δx : TrajSpace n τ) :
    IntegrableOn (fun s ↦ matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s))
      (Set.Icc 0 τ) volume := by
  have hmat : Continuous (matCLM (n := n)) := by
    have heq : (matCLM (n := n)) = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) :=
      funext matCLM_def
    rw [heq]
    exact Matrix.continuous_toEuclideanCLM
  exact ((hmat.comp hcont).clm_apply (continuous_trajAt hτ δx)).continuousOn.integrableOn_Icc

/-- Norm bound on the linearized Volterra integral term in the proof of Theorem 2.1:
$\left\|\int_0^t e^{(t-s)A} g'(x(s)) \delta x(s)\,ds\right\|_X \le
\frac{L M (e^{\omega \tau} - 1)}{\omega} \|\delta x\|$. -/
theorem norm_volterraLinearTraj_le {n : ℕ} {τ L M ω : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin n) (Fin n) ℝ} {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hA2 : HasExpGrowthBound A τ M ω) (hL : 0 ≤ L)
    (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (hbnd : ∀ s ∈ Set.Icc 0 τ, ‖g' (trajAt hτ x s)‖ ≤ L) (δx : TrajSpace n τ) :
    ‖volterraLinearTraj hτ A g' x δx‖ ≤ (L * M * (Real.exp (ω * τ) - 1) / ω) * ‖δx‖ := by
  have h1 := norm_volterraForcingTraj_le hτ hA2
    (integrableOn_matCLM_g'_apply hτ hcont δx)
    (mul_nonneg hL (norm_nonneg δx)) fun s hs ↦ by
      calc ‖matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s)‖
          ≤ ‖matCLM (g' (trajAt hτ x s))‖ * ‖trajAt hτ δx s‖ :=
            (matCLM (g' (trajAt hτ x s))).le_opNorm _
        _ ≤ L * ‖δx‖ := by
            rw [norm_matCLM]
            exact mul_le_mul (hbnd s hs) (norm_trajAt_le hτ δx s) (norm_nonneg _) hL
  exact h1.trans_eq (by ring)

/-- Norm bound on $c'_x(\delta x)$ in the proof of Theorem 2.1 under
$\det(\mathcal{B}_\tau) \neq 0$:
$\|c'_x(\delta x)\| \le \|\mathcal{B}_\tau^{-1}\| \cdot \|\mathcal{B}\|_0
\frac{L M (e^{\omega \tau} - 1)}{\omega} \|\delta x\|$. -/
theorem norm_boundaryConstDeriv_le {n : ℕ} {τ L M ω : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) {A : Matrix (Fin n) (Fin n) ℝ}
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} {x : TrajSpace n τ}
    (hB : (boundaryMatrix B A).det ≠ 0)
    (hA2 : HasExpGrowthBound A τ M ω) (hL : 0 ≤ L)
    (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (hbnd : ∀ s ∈ Set.Icc 0 τ, ‖g' (trajAt hτ x s)‖ ≤ L) (δx : TrajSpace n τ) :
    ‖boundaryConstDeriv hτ B A g' x δx‖ ≤
      ‖(boundaryMatrix B A)⁻¹‖ * restrictedBoundaryNorm hτ B *
        ((L * M * (Real.exp (ω * τ) - 1) / ω) * ‖δx‖) := by
  have hunit : IsUnit (boundaryMatrix B A).det := isUnit_iff_ne_zero.mpr hB
  have hmul : matCLM (boundaryMatrix B A) (boundaryConstDeriv hτ B A g' x δx) =
      -B (volterraLinearTraj hτ A g' x δx) := by
    rw [boundaryConstDeriv_def, map_neg, ← matCLM_mul_apply,
      Matrix.mul_nonsing_inv _ hunit, matCLM_one, ContinuousLinearMap.id_apply]
  have hc_eq : boundaryConstDeriv hτ B A g' x δx = matCLM (boundaryMatrix B A)⁻¹
      (matCLM (boundaryMatrix B A) (boundaryConstDeriv hτ B A g' x δx)) := by
    rw [← matCLM_mul_apply, Matrix.nonsing_inv_mul _ hunit, matCLM_one,
      ContinuousLinearMap.id_apply]
  rw [hc_eq, hmul, map_neg, norm_neg]
  calc ‖matCLM (boundaryMatrix B A)⁻¹ (B (volterraLinearTraj hτ A g' x δx))‖
      ≤ ‖(boundaryMatrix B A)⁻¹‖ * ‖B (volterraLinearTraj hτ A g' x δx)‖ := by
        rw [← norm_matCLM (boundaryMatrix B A)⁻¹]
        exact (matCLM (boundaryMatrix B A)⁻¹).le_opNorm _
    _ ≤ ‖(boundaryMatrix B A)⁻¹‖ *
          (restrictedBoundaryNorm hτ B * ((L * M * (Real.exp (ω * τ) - 1) / ω) * ‖δx‖)) :=
        mul_le_mul_of_nonneg_left ((norm_apply_le_restrictedBoundaryNorm_mul hτ B
          (volterraLinearTraj_initTime hτ A g' x δx)).trans (mul_le_mul_of_nonneg_left
            (norm_volterraLinearTraj_le hτ hA2 hL hcont hbnd δx)
            (restrictedBoundaryNorm_nonneg hτ B))) (norm_nonneg _)
    _ = ‖(boundaryMatrix B A)⁻¹‖ * restrictedBoundaryNorm hτ B *
          ((L * M * (Real.exp (ω * τ) - 1) / ω) * ‖δx‖) := by ring

/-- **Fréchet derivative norm estimate in the proof of Theorem 2.1** under
$\det(\mathcal{B}_\tau) \neq 0$:
$\|\mathcal{F}'(x)(\delta x)\| \le
\frac{L M (e^{\omega \tau} - 1)}{\omega} (1 + M \|\mathcal{B}_\tau^{-1}\| e^{\omega \tau}
\|\mathcal{B}\|_0) \|\delta x\|$. -/
theorem norm_picardBoundaryDeriv_le {n : ℕ} {τ L M ω : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) {A : Matrix (Fin n) (Fin n) ℝ}
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} {x : TrajSpace n τ}
    (hB : (boundaryMatrix B A).det ≠ 0)
    (hA2 : HasExpGrowthBound A τ M ω) (hL : 0 ≤ L)
    (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (hbnd : ∀ s ∈ Set.Icc 0 τ, ‖g' (trajAt hτ x s)‖ ≤ L) (δx : TrajSpace n τ) :
    ‖picardBoundaryDeriv hτ B A g' x δx‖ ≤
      simpleIterContractionFactor hτ B A L M ω * ‖δx‖ := by
  have hM0 : 0 ≤ M := by linarith [hA2.1]
  rw [picardBoundaryDeriv_def]
  calc ‖expTrajCLM A (boundaryConstDeriv hτ B A g' x δx) + volterraLinearTraj hτ A g' x δx‖
      ≤ ‖expTrajCLM A (boundaryConstDeriv hτ B A g' x δx)‖ +
          ‖volterraLinearTraj hτ A g' x δx‖ := norm_add_le _ _
    _ ≤ M * Real.exp (ω * τ) * ‖boundaryConstDeriv hτ B A g' x δx‖ +
          (L * M * (Real.exp (ω * τ) - 1) / ω) * ‖δx‖ :=
        add_le_add (norm_expTrajCLM_apply_le hτ hA2 _)
          (norm_volterraLinearTraj_le hτ hA2 hL hcont hbnd δx)
    _ ≤ M * Real.exp (ω * τ) *
          (‖(boundaryMatrix B A)⁻¹‖ * restrictedBoundaryNorm hτ B *
            ((L * M * (Real.exp (ω * τ) - 1) / ω) * ‖δx‖)) +
          (L * M * (Real.exp (ω * τ) - 1) / ω) * ‖δx‖ :=
        add_le_add_left
          (mul_le_mul_of_nonneg_left
            (norm_boundaryConstDeriv_le hτ B hB hA2 hL hcont hbnd δx) (by positivity))
          _
    _ = simpleIterContractionFactor hτ B A L M ω * ‖δx‖ := by
        rw [simpleIterContractionFactor_def]; ring

private lemma exists_bound_matExpCLM {n : ℕ} {τ : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ E₀ : ℝ, 0 ≤ E₀ ∧
      ∀ t ∈ Set.Icc 0 τ, ∀ s ∈ Set.Icc 0 τ, ‖matExpCLM A (t - s)‖ ≤ E₀ := by
  obtain ⟨E, hE⟩ := (isCompact_Icc (a := -τ) (b := τ)).exists_bound_of_continuousOn
    (continuous_matExpCLM A).continuousOn
  refine ⟨max E 0, le_max_right _ _, fun t ht s hs ↦ (hE (t - s) ?_).trans (le_max_left _ _)⟩
  exact ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩

private lemma norm_volterraForcingTraj_le_of_bound {n : ℕ} {τ E₀ C : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hE₀ : 0 ≤ E₀)
    (hA_bnd : ∀ t ∈ Set.Icc 0 τ, ∀ s ∈ Set.Icc 0 τ, ‖matExpCLM A (t - s)‖ ≤ E₀)
    {f : ℝ → StateVec n} (hf : IntegrableOn f (Set.Icc 0 τ) volume)
    (hC : 0 ≤ C) (hbnd : ∀ s ∈ Set.Icc 0 τ, ‖f s‖ ≤ C) :
    ‖volterraForcingTraj hτ A f‖ ≤ τ * E₀ * C := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  rw [volterraForcingTraj_apply_of_integrableOn hτ A hf t]
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have htτ : (t : ℝ) ≤ τ := t.2.2
  have hint_lhs : IntervalIntegrable
      (fun s ↦ ‖matExpCLM A ((t : ℝ) - s) (f s)‖) volume 0 (t : ℝ) :=
    (intervalIntegrable_exp_clm_apply A hf (t : ℝ) (Set.left_mem_Icc.mpr hτ) t.2).norm
  calc ‖∫ s in (0 : ℝ)..(t : ℝ), matExpCLM A ((t : ℝ) - s) (f s)‖
      ≤ ∫ s in (0 : ℝ)..(t : ℝ), ‖matExpCLM A ((t : ℝ) - s) (f s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht0
    _ ≤ ∫ _s in (0 : ℝ)..(t : ℝ), (E₀ * C) := by
        refine intervalIntegral.integral_mono_on ht0 hint_lhs intervalIntegrable_const
          fun s hs ↦ ?_
        have hs_mem : s ∈ Set.Icc 0 τ := ⟨hs.1, hs.2.trans htτ⟩
        exact ((matExpCLM A ((t : ℝ) - s)).le_opNorm (f s)).trans
          (mul_le_mul (hA_bnd (t : ℝ) t.2 s hs_mem) (hbnd s hs_mem) (norm_nonneg _) hE₀)
    _ = (t : ℝ) * (E₀ * C) := by simp; ring
    _ ≤ τ * (E₀ * C) := mul_le_mul_of_nonneg_right htτ (mul_nonneg hE₀ hC)
    _ = τ * E₀ * C := by ring

/-- Bounded linear operator $\delta x \mapsto \left(t \mapsto \int_0^t e^{(t-s)A} g'(x(s))
\delta x(s)\,ds\right)$ on $X = C([0, \tau]; \mathbb{R}^n)$ when $s \mapsto g'(x(s))$ is
continuous (and $0$ otherwise). -/
noncomputable def volterraLinearTrajCLM {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x : TrajSpace n τ) : TrajSpace n τ →L[ℝ] TrajSpace n τ := by
  classical
  exact if hcont : Continuous (fun s ↦ g' (trajAt hτ x s)) then
    LinearMap.mkContinuous
      { toFun := volterraLinearTraj hτ A g' x
        map_add' := fun δx₁ δx₂ ↦ by
          have h1 := integrableOn_matCLM_g'_apply hτ hcont δx₁
          have h2 := integrableOn_matCLM_g'_apply hτ hcont δx₂
          have h12 := integrableOn_matCLM_g'_apply hτ hcont (δx₁ + δx₂)
          ext t : 1
          rw [ContinuousMap.add_apply, volterraLinearTraj_def, volterraLinearTraj_def,
            volterraLinearTraj_def, volterraForcingTraj_apply_of_integrableOn hτ A h12 t,
            volterraForcingTraj_apply_of_integrableOn hτ A h1 t,
            volterraForcingTraj_apply_of_integrableOn hτ A h2 t]
          have hi₁ := intervalIntegrable_exp_clm_apply A h1 (t : ℝ)
            (Set.left_mem_Icc.mpr hτ) t.2
          have hi₂ := intervalIntegrable_exp_clm_apply A h2 (t : ℝ)
            (Set.left_mem_Icc.mpr hτ) t.2
          rw [← intervalIntegral.integral_add hi₁ hi₂]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          simp [trajAt_add, map_add]
        map_smul' := fun c δx ↦ by
          have h1 := integrableOn_matCLM_g'_apply hτ hcont δx
          have hc := integrableOn_matCLM_g'_apply hτ hcont (c • δx)
          ext t : 1
          simp only [RingHom.id_apply, ContinuousMap.smul_apply]
          rw [volterraLinearTraj_def, volterraLinearTraj_def,
            volterraForcingTraj_apply_of_integrableOn hτ A hc t,
            volterraForcingTraj_apply_of_integrableOn hτ A h1 t,
            ← intervalIntegral.integral_smul]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          simp [trajAt_smul, map_smul] }
      (τ * (exists_bound_matExpCLM (τ := τ) A).choose *
        max ((isCompact_Icc (a := (0 : ℝ)) (b := τ)).exists_bound_of_continuousOn
          hcont.continuousOn).choose 0)
      (fun δx ↦ by
        set E₀ := (exists_bound_matExpCLM (τ := τ) A).choose
        have hE₀ := (exists_bound_matExpCLM (τ := τ) A).choose_spec
        set L₀ := ((isCompact_Icc (a := (0 : ℝ)) (b := τ)).exists_bound_of_continuousOn
          hcont.continuousOn).choose
        have hL₀ := ((isCompact_Icc (a := (0 : ℝ)) (b := τ)).exists_bound_of_continuousOn
          hcont.continuousOn).choose_spec
        have hL_nn : 0 ≤ max L₀ 0 := le_max_right _ _
        have h1 := norm_volterraForcingTraj_le_of_bound hτ A hE₀.1 hE₀.2
          (integrableOn_matCLM_g'_apply hτ hcont δx) (mul_nonneg hL_nn (norm_nonneg δx))
          fun s hs ↦ by
            calc ‖matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s)‖
                ≤ ‖matCLM (g' (trajAt hτ x s))‖ * ‖trajAt hτ δx s‖ :=
                  (matCLM (g' (trajAt hτ x s))).le_opNorm _
              _ ≤ max L₀ 0 * ‖δx‖ := by
                  rw [norm_matCLM]
                  exact mul_le_mul ((hL₀ s hs).trans (le_max_left _ _))
                    (norm_trajAt_le hτ δx s) (norm_nonneg _) hL_nn
        exact h1.trans_eq (by ring))
  else 0

theorem volterraLinearTrajCLM_apply_of_continuous {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (δx : TrajSpace n τ) :
    volterraLinearTrajCLM hτ A g' x δx = volterraLinearTraj hτ A g' x δx := by
  unfold volterraLinearTrajCLM
  rw [dite_eq_left_of_eq_true (eq_true hcont)]
  rfl

/-- **Equation (2.6) as a bounded linear operator**:
$c'_x : X \to \mathbb{R}^n$. -/
noncomputable def boundaryConstDerivCLM {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ)
    (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ) (x : TrajSpace n τ) :
    TrajSpace n τ →L[ℝ] StateVec n :=
  -((matCLM (boundaryMatrix B A)⁻¹).comp (B.comp (volterraLinearTrajCLM hτ A g' x)))

theorem boundaryConstDerivCLM_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ)
    (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ) (x : TrajSpace n τ) :
    boundaryConstDerivCLM hτ B A g' x =
      -((matCLM (boundaryMatrix B A)⁻¹).comp (B.comp (volterraLinearTrajCLM hτ A g' x))) := by rfl

theorem boundaryConstDerivCLM_apply_of_continuous {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ)
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} {x : TrajSpace n τ}
    (hcont : Continuous (fun s ↦ g' (trajAt hτ x s))) (δx : TrajSpace n τ) :
    boundaryConstDerivCLM hτ B A g' x δx = boundaryConstDeriv hτ B A g' x δx := by
  rw [boundaryConstDerivCLM_def, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, volterraLinearTrajCLM_apply_of_continuous hτ A hcont δx,
    boundaryConstDeriv_def]

/-- **Equation (2.5) as a bounded linear operator**:
$\mathcal{F}'(x) : X \to X$. -/
noncomputable def picardBoundaryDerivCLM {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ)
    (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ) (x : TrajSpace n τ) :
    TrajSpace n τ →L[ℝ] TrajSpace n τ :=
  (expTrajCLM A).comp (boundaryConstDerivCLM hτ B A g' x) + volterraLinearTrajCLM hτ A g' x

theorem picardBoundaryDerivCLM_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ)
    (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ) (x : TrajSpace n τ) :
    picardBoundaryDerivCLM hτ B A g' x =
      (expTrajCLM A).comp (boundaryConstDerivCLM hτ B A g' x) +
        volterraLinearTrajCLM hτ A g' x := by rfl

theorem picardBoundaryDerivCLM_apply_of_continuous {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ)
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} {x : TrajSpace n τ}
    (hcont : Continuous (fun s ↦ g' (trajAt hτ x s))) (δx : TrajSpace n τ) :
    picardBoundaryDerivCLM hτ B A g' x δx = picardBoundaryDeriv hτ B A g' x δx := by
  rw [picardBoundaryDerivCLM_def, add_apply, ContinuousLinearMap.comp_apply,
    boundaryConstDerivCLM_apply_of_continuous hτ B A hcont δx,
    volterraLinearTrajCLM_apply_of_continuous hτ A hcont δx, picardBoundaryDeriv_def]

/-- Operator norm bound $\|\mathcal{F}'(x)\| \le q$ on the bounded linear operator
`picardBoundaryDerivCLM` under $\det(\mathcal{B}_\tau) \neq 0$ and assumption $(A2)$. -/
theorem opNorm_picardBoundaryDerivCLM_le {n : ℕ} {τ L M ω : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) {A : Matrix (Fin n) (Fin n) ℝ}
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} {x : TrajSpace n τ}
    (hB : (boundaryMatrix B A).det ≠ 0)
    (hA2 : HasExpGrowthBound A τ M ω) (hL : 0 ≤ L)
    (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (hbnd : ∀ s ∈ Set.Icc 0 τ, ‖g' (trajAt hτ x s)‖ ≤ L) :
    ‖picardBoundaryDerivCLM hτ B A g' x‖ ≤ simpleIterContractionFactor hτ B A L M ω := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (simpleIterContractionFactor_nonneg hτ B A hL hA2.1 hA2.2.1) fun δx ↦ ?_
  rw [picardBoundaryDerivCLM_apply_of_continuous hτ B A hcont δx]
  exact norm_picardBoundaryDeriv_le hτ B hB hA2 hL hcont hbnd δx

private lemma exists_compact_nbhd_subset_of_isOpen {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {D : Set (StateVec n)} (hD_open : IsOpen D)
    {x : TrajSpace n τ} (hx : TrajectoryInDomain D x) :
    ∃ K : Set (StateVec n), IsCompact K ∧ K ⊆ D ∧
      ∃ δ > 0, ∀ t : TimeInterval τ, Metric.closedBall (x t) δ ⊆ K := by
  have hball : ∀ t : TimeInterval τ,
      ∃ r > 0, Metric.closedBall (x t) (2 * r) ⊆ D := by
    intro t
    obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hD_open (x t) (trajectoryInDomain_iff.mp hx t)
    refine ⟨R / 3, by positivity, fun y hy ↦ hsub ?_⟩
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    linarith
  choose r hr_pos hr_sub using hball
  obtain ⟨s, hs⟩ := (isCompact_range x.continuous).elim_finite_subcover
    (fun t : TimeInterval τ ↦ Metric.ball (x t) (r t))
    (fun _ ↦ Metric.isOpen_ball)
    (fun ξ ⟨t, ht⟩ ↦ Set.mem_iUnion.mpr ⟨t, ht ▸ Metric.mem_ball_self (hr_pos t)⟩)
  have hs_ne : s.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hmem := hs ⟨initTime hτ, rfl⟩
    simp [hempty] at hmem
  refine ⟨⋃ t ∈ s, Metric.closedBall (x t) (2 * r t),
    s.isCompact_biUnion fun t _ ↦ isCompact_closedBall _ _,
    Set.iUnion₂_subset fun t _ ↦ hr_sub t,
    s.inf' hs_ne r, (Finset.lt_inf'_iff hs_ne).mpr fun t _ ↦ hr_pos t, ?_⟩
  intro t y hy
  obtain ⟨t₀, ht₀s, ht₀⟩ := Set.mem_iUnion₂.mp (hs ⟨t, rfl⟩)
  refine Set.mem_iUnion₂.mpr ⟨t₀, ht₀s, ?_⟩
  rw [Metric.mem_closedBall] at hy ⊢
  rw [Metric.mem_ball] at ht₀
  have hδ_le : s.inf' hs_ne r ≤ r t₀ := Finset.inf'_le r ht₀s
  linarith [dist_triangle y (x t) (x t₀)]

/-! ### Contraction Bound for $\mathcal{F}$ and Theorem 2.1 -/

private lemma volterraForcingTraj_sub {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {f₁ f₂ : ℝ → StateVec n}
    (hf₁ : IntegrableOn f₁ (Set.Icc 0 τ) volume)
    (hf₂ : IntegrableOn f₂ (Set.Icc 0 τ) volume) :
    volterraForcingTraj hτ A f₁ - volterraForcingTraj hτ A f₂ =
      volterraForcingTraj hτ A (fun s ↦ f₁ s - f₂ s) := by
  have hsub : IntegrableOn (fun s ↦ f₁ s - f₂ s) (Set.Icc 0 τ) volume := hf₁.sub hf₂
  ext t : 1
  rw [ContinuousMap.sub_apply, volterraForcingTraj_apply_of_integrableOn hτ A hf₁ t,
    volterraForcingTraj_apply_of_integrableOn hτ A hf₂ t,
    volterraForcingTraj_apply_of_integrableOn hτ A hsub t]
  have hi₁ := intervalIntegrable_exp_clm_apply A hf₁ (t : ℝ) (Set.left_mem_Icc.mpr hτ) t.2
  have hi₂ := intervalIntegrable_exp_clm_apply A hf₂ (t : ℝ) (Set.left_mem_Icc.mpr hτ) t.2
  rw [← intervalIntegral.integral_sub hi₁ hi₂]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [map_sub]

private lemma hasFDerivAt_volterraForcing_comp {n : ℕ} {τ L : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {D : Set (StateVec n)} (hD_open : IsOpen D)
    {g : StateVec n → StateVec n} {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ → StateVec n} (hA2_jac : HasJacobianBoundOn D g g' L)
    (hu : IsAdmissibleControl τ u) {x : TrajSpace n τ} (hx : TrajectoryInDomain D x) :
    HasFDerivAt (fun y ↦ volterraForcingTraj hτ A (fun s ↦ g (trajAt hτ y s) + u s))
      (volterraLinearTrajCLM hτ A g' x) x := by
  have hcont_g' : Continuous (fun s ↦ g' (trajAt hτ x s)) :=
    hA2_jac.2.1.comp_continuous (continuous_trajAt hτ x) fun s ↦ hx.trajAt_mem hτ s
  obtain ⟨K, hK_comp, hK_sub, δ, hδ_pos, hK_ball⟩ :=
    exists_compact_nbhd_subset_of_isOpen hτ hD_open hx
  obtain ⟨E₀, hE₀_nn, hE₀_bnd⟩ := exists_bound_matExpCLM (τ := τ) A
  have hunif : UniformContinuousOn g' K :=
    hK_comp.uniformContinuousOn_of_continuous (hA2_jac.2.1.mono hK_sub)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set Mfac : ℝ := τ * E₀ + 1
  have hMfac : 0 < Mfac := by positivity
  have hε : 0 < c / Mfac := div_pos hc hMfac
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp hunif (c / Mfac) hε
  filter_upwards [Metric.ball_mem_nhds (0 : TrajSpace n τ) (lt_min hδ_pos hη_pos)] with h hh
  have hh_lt : ‖h‖ < min δ η := by simpa using hh
  have hh_δ : ‖h‖ ≤ δ := hh_lt.le.trans (min_le_left _ _)
  have hh_η : ‖h‖ < η := hh_lt.trans_le (min_le_right _ _)
  have hxh_dom : TrajectoryInDomain D (x + h) := by
    rw [trajectoryInDomain_iff]
    intro t
    have hdist : dist ((x + h) t) (x t) ≤ δ := by
      rw [ContinuousMap.add_apply, dist_eq_norm, add_sub_cancel_left]
      exact (ContinuousMap.norm_coe_le_norm h t).trans hh_δ
    exact hK_sub (hK_ball t (Metric.mem_closedBall.mpr hdist))
  have hint_xh := hA2_jac.integrableOn_add_control hτ Set.Subset.rfl hxh_dom hu
  have hint_x := hA2_jac.integrableOn_add_control hτ Set.Subset.rfl hx hu
  have hint_sub : IntegrableOn
      (fun s ↦ g (trajAt hτ (x + h) s) + u s - (g (trajAt hτ x s) + u s))
      (Set.Icc 0 τ) volume := hint_xh.sub hint_x
  have hint_lin := integrableOn_matCLM_g'_apply hτ hcont_g' h
  rw [volterraForcingTraj_sub hτ A hint_xh hint_x,
    volterraLinearTrajCLM_apply_of_continuous hτ A hcont_g' h, volterraLinearTraj_def,
    volterraForcingTraj_sub hτ A hint_sub hint_lin]
  have hbound : ‖volterraForcingTraj hτ A (fun s ↦
      (g (trajAt hτ (x + h) s) + u s - (g (trajAt hτ x s) + u s)) -
        matCLM (g' (trajAt hτ x s)) (trajAt hτ h s))‖ ≤ τ * E₀ * (c / Mfac * ‖h‖) := by
    refine norm_volterraForcingTraj_le_of_bound hτ A hE₀_nn hE₀_bnd
      (hint_sub.sub hint_lin) (mul_nonneg hε.le (norm_nonneg h)) fun s hs ↦ ?_
    let t : TimeInterval τ := ⟨s, hs⟩
    rw [trajAt_add, trajAt_of_mem hτ x hs, trajAt_of_mem hτ h hs]
    have hBs_sub : Metric.closedBall (x t) ‖h‖ ⊆ K :=
      (Metric.closedBall_subset_closedBall hh_δ).trans (hK_ball t)
    have hxt_K : x t ∈ K := hK_ball t (Metric.mem_closedBall_self hδ_pos.le)
    let φ : StateVec n → StateVec n := fun ξ ↦ g ξ - matCLM (g' (x t)) ξ
    have hφ_deriv : ∀ ξ ∈ Metric.closedBall (x t) ‖h‖,
        HasFDerivWithinAt φ (matCLM (g' ξ) - matCLM (g' (x t)))
          (Metric.closedBall (x t) ‖h‖) ξ := fun ξ hξ ↦
      ((hA2_jac.2.2 ξ (hK_sub (hBs_sub hξ))).1.mono (hBs_sub.trans hK_sub)).sub
        (matCLM (g' (x t))).hasFDerivWithinAt
    have hφ_norm : ∀ ξ ∈ Metric.closedBall (x t) ‖h‖,
        ‖matCLM (g' ξ) - matCLM (g' (x t))‖ ≤ c / Mfac := fun ξ hξ ↦ by
      rw [matCLM_def, matCLM_def, ← map_sub, ← matCLM_def, norm_matCLM, ← dist_eq_norm]
      exact (hη ξ (hBs_sub hξ) (x t) hxt_K ((Metric.mem_closedBall.mp hξ).trans_lt hh_η)).le
    have hxt_mem : x t ∈ Metric.closedBall (x t) ‖h‖ := Metric.mem_closedBall_self (norm_nonneg h)
    have hxht_mem : x t + h t ∈ Metric.closedBall (x t) ‖h‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact ContinuousMap.norm_coe_le_norm h t
    have hmvt := (convex_closedBall (x t) ‖h‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hφ_deriv hφ_norm hxt_mem hxht_mem
    have heq : (g (x t + h t) + u s - (g (x t) + u s)) - matCLM (g' (x t)) (h t) =
        φ (x t + h t) - φ (x t) := by
      simp only [φ, map_add]; abel
    rw [heq]
    calc ‖φ (x t + h t) - φ (x t)‖
        ≤ c / Mfac * ‖x t + h t - x t‖ := hmvt
      _ = c / Mfac * ‖h t‖ := by rw [add_sub_cancel_left]
      _ ≤ c / Mfac * ‖h‖ := mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm h t) hε.le
  calc _ ≤ τ * E₀ * (c / Mfac * ‖h‖) := hbound
    _ ≤ Mfac * (c / Mfac * ‖h‖) := by
        have : τ * E₀ ≤ Mfac := by simp [Mfac]
        exact mul_le_mul_of_nonneg_right this (mul_nonneg hε.le (norm_nonneg h))
    _ = c * ‖h‖ := by field_simp [hMfac.ne']

/-- **Fréchet differentiability of the Picard boundary operator $\mathcal{F}$ (equations (2.5)–(2.6)
in the proof of Theorem 2.1)**: on an open domain $D \subseteq \mathbb{R}^n$, under
$\det(\mathcal{B}_\tau) \neq 0$, assumption $(A2)$, and admissibility of $u$, $\mathcal{F}$ is
Fréchet differentiable at every $x \in X_D$ with derivative
`picardBoundaryDerivCLM hτ B A g' x`. -/
theorem hasFDerivAt_picardBoundaryOperator {n : ℕ} {τ L : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ)
    {D : Set (StateVec n)} (hD_open : IsOpen D)
    {g : StateVec n → StateVec n} {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ → StateVec n} (β : StateVec n)
    (hB : (boundaryMatrix B A).det ≠ 0)
    (hA2_jac : HasJacobianBoundOn D g g' L) (hu : IsAdmissibleControl τ u)
    {x : TrajSpace n τ} (hx : TrajectoryInDomain D x) :
    HasFDerivAt (picardBoundaryOperator hτ B A g u β)
      (picardBoundaryDerivCLM hτ B A g' x) x := by
  let c₀ : TrajSpace n τ := expTrajCLM A (matCLM (boundaryMatrix B A)⁻¹ β)
  let T : TrajSpace n τ →L[ℝ] TrajSpace n τ :=
    ContinuousLinearMap.id ℝ (TrajSpace n τ) -
      (expTrajCLM A).comp ((matCLM (boundaryMatrix B A)⁻¹).comp B)
  have hF_eq : picardBoundaryOperator hτ B A g u β =
      fun y ↦ c₀ + T (volterraForcingTraj hτ A (fun s ↦ g (trajAt hτ y s) + u s)) := by
    ext y t : 2
    have hbc := satisfiesAffineBC_iff.mp (boundaryValue_picardBoundaryOperator hτ B A g u β y hB)
    rw [picardBoundaryOperator_def, map_add, ← matCLM_boundaryMatrix_apply] at hbc
    have hc_eq : boundaryConstFunctional hτ B A g u β y =
        matCLM (boundaryMatrix B A)⁻¹
          (β - B (volterraForcingTraj hτ A (fun s ↦ g (trajAt hτ y s) + u s))) := by
      rw [← eq_sub_of_add_eq hbc, ← matCLM_mul_apply,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB), matCLM_one,
        ContinuousLinearMap.id_apply]
    rw [picardBoundaryOperator_def, hc_eq, map_sub, map_sub]
    simp only [c₀, T, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      ContinuousMap.add_apply, ContinuousMap.sub_apply]
    abel
  have hT_comp : T.comp (volterraLinearTrajCLM hτ A g' x) = picardBoundaryDerivCLM hτ B A g' x := by
    ext δx t : 2
    rw [picardBoundaryDerivCLM_def, boundaryConstDerivCLM_def]
    simp only [T, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
      add_apply, neg_apply, map_neg, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.neg_apply]
    abel
  rw [hF_eq, ← hT_comp]
  exact (T.hasFDerivAt.comp x
    (hasFDerivAt_volterraForcing_comp hτ A hD_open hA2_jac hu hx)).const_add c₀

/-- **Lipschitz contraction estimate for the Picard boundary operator $\mathcal{F}$ on $X_{D'}$**:
under $\det(\mathcal{B}_\tau) \neq 0$, assumption $(A2)$, and convexity of $D' \subseteq D$,
$\|\mathcal{F}(x) - \mathcal{F}(y)\| \le q \|x - y\|$ for all $x, y \in X_{D'}$. -/
theorem norm_picardBoundaryOperator_sub_le {n : ℕ} {τ L M ω : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) {A : Matrix (Fin n) (Fin n) ℝ}
    {D D' : Set (StateVec n)} {g : StateVec n → StateVec n}
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} {u : ℝ → StateVec n} (β : StateVec n)
    (hB : (boundaryMatrix B A).det ≠ 0)
    (hD'_sub : D' ⊆ D) (hD'_conv : Convex ℝ D')
    (hA2_exp : HasExpGrowthBound A τ M ω) (hA2_jac : HasJacobianBoundOn D g g' L)
    (hu : IsAdmissibleControl τ u)
    {x y : TrajSpace n τ} (hx : TrajectoryInDomain D' x) (hy : TrajectoryInDomain D' y) :
    ‖picardBoundaryOperator hτ B A g u β x - picardBoundaryOperator hτ B A g u β y‖ ≤
      simpleIterContractionFactor hτ B A L M ω * ‖x - y‖ := by
  have hL : 0 ≤ L := hA2_jac.1
  have hM0 : 0 ≤ M := by linarith [hA2_exp.1]
  have hint_x := hA2_jac.integrableOn_add_control hτ hD'_sub hx hu
  have hint_y := hA2_jac.integrableOn_add_control hτ hD'_sub hy hu
  let Δg : ℝ → StateVec n := fun s ↦ g (trajAt hτ x s) - g (trajAt hτ y s)
  have hΔg_eq : (fun s ↦ (g (trajAt hτ x s) + u s) - (g (trajAt hτ y s) + u s)) = Δg := by
    ext s; exact add_sub_add_right_eq_sub _ _ _
  have hint_Δg : IntegrableOn Δg (Set.Icc 0 τ) volume := by
    rw [← hΔg_eq]; exact hint_x.sub hint_y
  have hv_sub : volterraForcingTraj hτ A (fun s ↦ g (trajAt hτ x s) + u s) -
      volterraForcingTraj hτ A (fun s ↦ g (trajAt hτ y s) + u s) =
      volterraForcingTraj hτ A Δg := by
    rw [volterraForcingTraj_sub hτ A hint_x hint_y, hΔg_eq]
  have hv_norm : ‖volterraForcingTraj hτ A Δg‖ ≤
      (L * M * (Real.exp (ω * τ) - 1) / ω) * ‖x - y‖ := by
    have h1 := norm_volterraForcingTraj_le hτ hA2_exp hint_Δg
      (mul_nonneg hL (norm_nonneg (x - y))) fun s _ ↦ by
        calc ‖g (trajAt hτ x s) - g (trajAt hτ y s)‖
            ≤ L * ‖trajAt hτ x s - trajAt hτ y s‖ :=
              hA2_jac.norm_sub_le hD'_sub hD'_conv (hx.trajAt_mem hτ s) (hy.trajAt_mem hτ s)
          _ ≤ L * ‖x - y‖ := by
              rw [← trajAt_sub]
              exact mul_le_mul_of_nonneg_left (norm_trajAt_le hτ (x - y) s) hL
    exact h1.trans_eq (by ring)
  have hF_sub : picardBoundaryOperator hτ B A g u β x -
      picardBoundaryOperator hτ B A g u β y =
      expTrajCLM A
        (boundaryConstFunctional hτ B A g u β x - boundaryConstFunctional hτ B A g u β y) +
      volterraForcingTraj hτ A Δg := by
    rw [picardBoundaryOperator_def, picardBoundaryOperator_def, add_sub_add_comm, ← map_sub,
      hv_sub]
  have hc_sub : boundaryConstFunctional hτ B A g u β x -
      boundaryConstFunctional hτ B A g u β y =
      -matCLM (boundaryMatrix B A)⁻¹ (B (volterraForcingTraj hτ A Δg)) := by
    have hBx := satisfiesAffineBC_iff.mp (boundaryValue_picardBoundaryOperator hτ B A g u β x hB)
    have hBy := satisfiesAffineBC_iff.mp (boundaryValue_picardBoundaryOperator hτ B A g u β y hB)
    have hBsub : matCLM (boundaryMatrix B A)
        (boundaryConstFunctional hτ B A g u β x - boundaryConstFunctional hτ B A g u β y) =
        -B (volterraForcingTraj hτ A Δg) := by
      have h0 : B (picardBoundaryOperator hτ B A g u β x) -
          B (picardBoundaryOperator hτ B A g u β y) = 0 := by rw [hBx, hBy, sub_self]
      rw [← map_sub, hF_sub, map_add, ← matCLM_boundaryMatrix_apply] at h0
      exact eq_neg_of_add_eq_zero_left h0
    rw [← map_neg, ← hBsub, ← matCLM_mul_apply,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB), matCLM_one,
      ContinuousLinearMap.id_apply]
  have hc_norm : ‖boundaryConstFunctional hτ B A g u β x -
      boundaryConstFunctional hτ B A g u β y‖ ≤
      ‖(boundaryMatrix B A)⁻¹‖ * restrictedBoundaryNorm hτ B *
        ((L * M * (Real.exp (ω * τ) - 1) / ω) * ‖x - y‖) := by
    rw [hc_sub, norm_neg]
    calc ‖matCLM (boundaryMatrix B A)⁻¹ (B (volterraForcingTraj hτ A Δg))‖
        ≤ ‖(boundaryMatrix B A)⁻¹‖ * ‖B (volterraForcingTraj hτ A Δg)‖ := by
          rw [← norm_matCLM (boundaryMatrix B A)⁻¹]
          exact (matCLM (boundaryMatrix B A)⁻¹).le_opNorm _
      _ ≤ ‖(boundaryMatrix B A)⁻¹‖ *
            (restrictedBoundaryNorm hτ B * ((L * M * (Real.exp (ω * τ) - 1) / ω) * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left ((norm_apply_le_restrictedBoundaryNorm_mul hτ B
            (volterraForcingTraj_initTime hτ A Δg)).trans (mul_le_mul_of_nonneg_left hv_norm
              (restrictedBoundaryNorm_nonneg hτ B))) (norm_nonneg _)
      _ = ‖(boundaryMatrix B A)⁻¹‖ * restrictedBoundaryNorm hτ B *
            ((L * M * (Real.exp (ω * τ) - 1) / ω) * ‖x - y‖) := by ring
  rw [hF_sub]
  calc ‖expTrajCLM A
          (boundaryConstFunctional hτ B A g u β x - boundaryConstFunctional hτ B A g u β y) +
          volterraForcingTraj hτ A Δg‖
      ≤ M * Real.exp (ω * τ) *
          ‖boundaryConstFunctional hτ B A g u β x - boundaryConstFunctional hτ B A g u β y‖ +
          (L * M * (Real.exp (ω * τ) - 1) / ω) * ‖x - y‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_expTrajCLM_apply_le hτ hA2_exp _) hv_norm)
    _ ≤ M * Real.exp (ω * τ) * (‖(boundaryMatrix B A)⁻¹‖ * restrictedBoundaryNorm hτ B *
          ((L * M * (Real.exp (ω * τ) - 1) / ω) * ‖x - y‖)) +
          (L * M * (Real.exp (ω * τ) - 1) / ω) * ‖x - y‖ :=
        add_le_add_left (mul_le_mul_of_nonneg_left hc_norm (by positivity)) _
    _ = simpleIterContractionFactor hτ B A L M ω * ‖x - y‖ := by
        rw [simpleIterContractionFactor_def]; ring

/-- **Theorem 2.1**: under $\det(\mathcal{B}_\tau) \neq 0$, closedness and
convexity of $D' \subseteq D$, and assumptions $(A2)$, $(A3)$, and $(A4)$, for any initial
approximation $x^{(0)} \in X_{D'}$, the simple iteration sequence
$x^{(k)} = \mathcal{F}(x^{(k-1)})$ converges as $k \to \infty$ to a limit $x^* \in X_{D'}$, which
is the unique Carathéodory solution of the boundary value problem (1.1), (2.1) in $X_{D'}$. -/
theorem existsUnique_solution_and_tendsto_simpleIterSeq {n : ℕ} {τ L M ω : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) {A : Matrix (Fin n) (Fin n) ℝ}
    {D D' : Set (StateVec n)} {g : StateVec n → StateVec n}
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} {u : ℝ → StateVec n} (β : StateVec n)
    (hB : (boundaryMatrix B A).det ≠ 0)
    (hD'_sub : D' ⊆ D) (hD'_closed : IsClosed D') (hD'_conv : Convex ℝ D')
    (hA2_exp : HasExpGrowthBound A τ M ω) (hA2_jac : HasJacobianBoundOn D g g' L)
    (hA3 : ∀ x, TrajectoryInDomain D' x →
      TrajectoryInDomain D' (picardBoundaryOperator hτ B A g u β x))
    (hA4 : simpleIterContractionFactor hτ B A L M ω < 1)
    (hu : IsAdmissibleControl τ u)
    {x₀ : TrajSpace n τ} (hx₀ : TrajectoryInDomain D' x₀) :
    ∃ x_star : TrajSpace n τ,
      TrajectoryInDomain D' x_star ∧
      IsCaratheodorySolution hτ A g u x_star ∧
      SatisfiesAffineBC B β x_star ∧
      (∀ y : TrajSpace n τ, TrajectoryInDomain D' y →
        IsCaratheodorySolution hτ A g u y → SatisfiesAffineBC B β y → y = x_star) ∧
      Tendsto (simpleIterSeq hτ B A g u β x₀) atTop (𝓝 x_star) := by
  let S : Set (TrajSpace n τ) := {x | TrajectoryInDomain D' x}
  have hS_closed : IsClosed S := isClosed_setOf_trajectoryInDomain hD'_closed
  have : CompleteSpace S := hS_closed.completeSpace_coe
  have : Nonempty S := ⟨⟨x₀, hx₀⟩⟩
  let q_nn : NNReal :=
    ⟨simpleIterContractionFactor hτ B A L M ω,
      simpleIterContractionFactor_nonneg hτ B A hA2_jac.1 hA2_exp.1 hA2_exp.2.1⟩
  let F_sub : S → S := fun x ↦ ⟨picardBoundaryOperator hτ B A g u β x.1, hA3 x.1 x.2⟩
  have hcontract : ContractingWith q_nn F_sub := by
    refine ⟨hA4, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact norm_picardBoundaryOperator_sub_le hτ B β hB hD'_sub hD'_conv hA2_exp hA2_jac hu x.2 y.2
  let x_star_sub : S := ContractingWith.fixedPoint F_sub hcontract
  let x_star : TrajSpace n τ := x_star_sub.1
  have hfp : picardBoundaryOperator hτ B A g u β x_star = x_star :=
    congrArg Subtype.val hcontract.fixedPoint_isFixedPt
  have hsol_star := (isCaratheodorySolution_and_satisfiesAffineBC_iff_fixedPoint hτ B A g u β x_star
    hB (hA2_jac.integrableOn_add_control hτ hD'_sub x_star_sub.2 hu)).mpr hfp
  have hiter_eq : ∀ k : ℕ, (F_sub^[k] ⟨x₀, hx₀⟩).1 = simpleIterSeq hτ B A g u β x₀ k := fun k ↦ by
    induction k with
    | zero => simp [simpleIterSeq_zero]
    | succ k ih =>
      rw [Function.iterate_succ_apply', simpleIterSeq_succ]
      exact congrArg (picardBoundaryOperator hτ B A g u β) ih
  have htend : Tendsto (simpleIterSeq hτ B A g u β x₀) atTop (𝓝 x_star) :=
    ((continuous_subtype_val.tendsto x_star_sub).comp
      (hcontract.tendsto_iterate_fixedPoint ⟨x₀, hx₀⟩)).congr hiter_eq
  refine ⟨x_star, x_star_sub.2, hsol_star.1, hsol_star.2, fun y hy_mem hy_sol hy_bc ↦ ?_, htend⟩
  have hy_fp := (isCaratheodorySolution_and_satisfiesAffineBC_iff_fixedPoint hτ B A g u β y hB
    (hA2_jac.integrableOn_add_control hτ hD'_sub hy_mem hu)).mp ⟨hy_sol, hy_bc⟩
  exact congrArg Subtype.val
    (hcontract.fixedPoint_unique (x := ⟨y, hy_mem⟩) (Subtype.ext hy_fp))

/-- Uniqueness of the Carathéodory solution of the boundary value problem (1.1), (2.1) in
$X_{D'}$ under the hypotheses of Theorem 2.1. -/
theorem unique_solution_in_domain_of_contraction {n : ℕ} {τ L M ω : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) {A : Matrix (Fin n) (Fin n) ℝ}
    {D D' : Set (StateVec n)} {g : StateVec n → StateVec n}
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} {u : ℝ → StateVec n} (β : StateVec n)
    (hB : (boundaryMatrix B A).det ≠ 0)
    (hD'_sub : D' ⊆ D) (hD'_conv : Convex ℝ D')
    (hA2_exp : HasExpGrowthBound A τ M ω) (hA2_jac : HasJacobianBoundOn D g g' L)
    (hA4 : simpleIterContractionFactor hτ B A L M ω < 1)
    (hu : IsAdmissibleControl τ u)
    {x y : TrajSpace n τ} (hx : TrajectoryInDomain D' x) (hy : TrajectoryInDomain D' y)
    (hx_sol : IsCaratheodorySolution hτ A g u x) (hx_bc : SatisfiesAffineBC B β x)
    (hy_sol : IsCaratheodorySolution hτ A g u y) (hy_bc : SatisfiesAffineBC B β y) :
    x = y := by
  have hfx := (isCaratheodorySolution_and_satisfiesAffineBC_iff_fixedPoint hτ B A g u β x hB
    (hA2_jac.integrableOn_add_control hτ hD'_sub hx hu)).mp ⟨hx_sol, hx_bc⟩
  have hfy := (isCaratheodorySolution_and_satisfiesAffineBC_iff_fixedPoint hτ B A g u β y hB
    (hA2_jac.integrableOn_add_control hτ hD'_sub hy hu)).mp ⟨hy_sol, hy_bc⟩
  have hle :=
    norm_picardBoundaryOperator_sub_le hτ B β hB hD'_sub hD'_conv hA2_exp hA2_jac hu hx hy
  rw [hfx, hfy] at hle
  have h0 : ‖x - y‖ ≤ 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-! ### Remarks 2.2 and 2.3 -/

/-- **Remark 2.2**: when starting from the zero initial function $x^{(0)} \equiv 0$, the first
simple iteration $x^{(1)} = \mathcal{F}(0)$ is a Carathéodory solution of the linear system
$\dot x^{(1)} = A x^{(1)} + u(t) + g(0)$ satisfying $\mathcal{B}(x^{(1)}) = \beta$. -/
theorem first_simpleIter_zero_is_linear_solution {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) {u : ℝ → StateVec n} (β : StateVec n)
    (hB : (boundaryMatrix B A).det ≠ 0) (hu : IsAdmissibleControl τ u) :
    IsCaratheodorySolution hτ A 0 (fun t ↦ g 0 + u t)
      (simpleIterSeq hτ B A g u β 0 1) ∧
    SatisfiesAffineBC B β (simpleIterSeq hτ B A g u β 0 1) := by
  have hint : IntegrableOn (fun s ↦ (0 : StateVec n → StateVec n)
      (trajAt hτ (simpleIterSeq hτ B A g u β 0 1) s) + (g 0 + u s)) (Set.Icc 0 τ) volume := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ g 0) (Set.Icc 0 τ) volume :=
      continuousOn_const.integrableOn_Icc
    have hadd : IntegrableOn (fun s ↦ g 0 + u s) (Set.Icc 0 τ) volume :=
      hconst.add hu.integrableOn
    simpa only [Pi.zero_apply, zero_add] using hadd
  refine ⟨?_, ?_⟩
  · refine volterra_traj_isCaratheodorySolution hτ A 0 (fun t ↦ g 0 + u t)
      (boundaryConstFunctional hτ B A g u β 0) hint ?_
    simp [simpleIterSeq_succ, simpleIterSeq_zero, picardBoundaryOperator_def]
  · rw [simpleIterSeq_succ, simpleIterSeq_zero]
    exact boundaryValue_picardBoundaryOperator hτ B A g u β 0 hB

/-- **Remark 2.3 (boundary matrix for periodic BC)**: for $\mathcal{B}(x) = x(\tau) - x(0)$,
$\mathcal{B}_\tau = e^{\tau A} - I$. -/
theorem boundaryMatrix_periodicBoundaryFunctional {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    boundaryMatrix (periodicBoundaryFunctional hτ) A = matExp A τ - 1 := by
  rw [← matFromCLM_matCLM (boundaryMatrix (periodicBoundaryFunctional hτ) A),
    ← matFromCLM_matCLM (matExp A τ - 1)]
  congr 1
  ext ξ₀ : 1
  rw [matCLM_boundaryMatrix_apply, periodicBoundaryFunctional_apply, expTrajCLM_apply,
    expTrajCLM_apply, coe_finalTime, coe_initTime, matExpCLM_zero,
    ContinuousLinearMap.id_apply, matCLM_sub, sub_apply, matCLM_one,
    ContinuousLinearMap.id_apply, matExpCLM_def]

/-- **Remark 2.3 (equivalence of $\det(\mathcal{B}_\tau) \neq 0$ and $(A1)$)**: for
$\mathcal{B}(x) = x(\tau) - x(0)$, nonsingularity of $\mathcal{B}_\tau$ is equivalent to $(A1)$
($\det(e^{-\tau A} - I) \neq 0$). -/
theorem det_boundaryMatrix_periodicBoundaryFunctional_ne_zero_iff {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (boundaryMatrix (periodicBoundaryFunctional hτ) A).det ≠ 0 ↔ HasNonresonantPeriod A τ := by
  rw [boundaryMatrix_periodicBoundaryFunctional, hasNonresonantPeriod_iff]
  have hfac : matExp A τ - 1 = -(matExp A τ * (matExp A (-τ) - 1)) := by
    rw [mul_sub, matExp_mul_neg_self, mul_one, neg_sub]
  have hexp_unit : IsUnit (matExp A τ).det := by
    refine isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (b := (matExp A (-τ)).det) ?_)
    rw [← Matrix.det_mul, matExp_mul_neg_self, Matrix.det_one]
  rw [hfac, Matrix.det_neg, Matrix.det_mul]
  constructor
  · intro h h0
    apply h
    rw [h0, mul_zero, mul_zero]
  · intro h
    refine mul_ne_zero (pow_ne_zero _ (by norm_num))
      (mul_ne_zero hexp_unit.ne_zero h)

/-- **Remark 2.3 (upper bound $\|\mathcal{B}\|_0 \le 1$)**: for $\mathcal{B}(x) = x(\tau) - x(0)$,
the restricted operator norm on $\mathring{X}$ satisfies $\|\mathcal{B}\|_0 \le 1$. -/
theorem restrictedBoundaryNorm_periodicBoundaryFunctional_le_one {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) :
    restrictedBoundaryNorm hτ (periodicBoundaryFunctional (n := n) hτ) ≤ 1 := by
  rw [restrictedBoundaryNorm_def]
  refine csSup_le ⟨0, ⟨0, Submodule.zero_mem _, by simp, by simp⟩⟩ ?_
  rintro r ⟨x, hx0, hx1, rfl⟩
  rw [mem_zeroInitSubspace_iff] at hx0
  rw [periodicBoundaryFunctional_apply, hx0, sub_zero]
  exact (ContinuousMap.norm_coe_le_norm x (finalTime hτ)).trans hx1

/-- **Remark 2.3 (exact restricted norm $\|\mathcal{B}\|_0 = 1$)**: for $n > 0$ and $\tau > 0$,
the periodic boundary functional $\mathcal{B}(x) = x(\tau) - x(0)$ has restricted norm
$\|\mathcal{B}\|_0 = 1$ on $\mathring{X}$. -/
theorem restrictedBoundaryNorm_periodicBoundaryFunctional {n : ℕ} {τ : ℝ}
    (hn : 0 < n) (hτ : 0 < τ) :
    restrictedBoundaryNorm hτ.le (periodicBoundaryFunctional (n := n) hτ.le) = 1 := by
  refine le_antisymm (restrictedBoundaryNorm_periodicBoundaryFunctional_le_one hτ.le) ?_
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : StateVec n := EuclideanSpace.single i₀ 1
  have he₀ : ‖e₀‖ = 1 := by
    simp [e₀, PiLp.norm_single]
  let x : TrajSpace n τ :=
    ⟨fun t ↦ ((t : ℝ) / τ) • e₀,
      ((continuous_subtype_val.div_const τ).smul continuous_const)⟩
  have hx0 : x ∈ zeroInitSubspace n τ hτ.le := by
    rw [mem_zeroInitSubspace_iff]
    change (((initTime hτ.le : TimeInterval τ) : ℝ) / τ) • e₀ = 0
    simp [coe_initTime]
  have hx_norm : ‖x‖ ≤ 1 := by
    refine (ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ ?_
    change ‖((t : ℝ) / τ) • e₀‖ ≤ 1
    rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_nonneg (div_nonneg t.2.1 hτ.le)]
    exact (div_le_one hτ).mpr t.2.2
  have hBx : ‖periodicBoundaryFunctional hτ.le x‖ = 1 := by
    rw [periodicBoundaryFunctional_apply]
    change ‖(((finalTime hτ.le : TimeInterval τ) : ℝ) / τ) • e₀ -
      (((initTime hτ.le : TimeInterval τ) : ℝ) / τ) • e₀‖ = 1
    rw [coe_finalTime, coe_initTime, zero_div, zero_smul, sub_zero, div_self hτ.ne', one_smul, he₀]
  rw [restrictedBoundaryNorm_def]
  refine le_csSup ?_ ⟨x, hx0, hx_norm, hBx.symm⟩
  refine ⟨‖periodicBoundaryFunctional (n := n) hτ.le‖, ?_⟩
  rintro r ⟨z, -, hz1, rfl⟩
  exact ((periodicBoundaryFunctional hτ.le).le_opNorm z).trans
    (mul_le_of_le_one_right (norm_nonneg _) hz1)

private lemma inv_matExp_sub_one_mul_matExp {n : ℕ} {τ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA1 : HasNonresonantPeriod A τ) :
    -(matExp A τ - 1)⁻¹ * matExp A τ = (matExp A (-τ) - 1)⁻¹ := by
  have hu : IsUnit (matExp A (-τ) - 1).det :=
    isUnit_iff_ne_zero.mpr (hasNonresonantPeriod_iff.mp hA1)
  have hinv_eq : (matExp A τ - 1)⁻¹ = -(matExp A (-τ) - 1)⁻¹ * matExp A (-τ) := by
    refine Matrix.inv_eq_left_inv (A := matExp A τ - 1)
      (B := -(matExp A (-τ) - 1)⁻¹ * matExp A (-τ)) ?_
    calc (-(matExp A (-τ) - 1)⁻¹ * matExp A (-τ)) * (matExp A τ - 1)
        = -(matExp A (-τ) - 1)⁻¹ * (matExp A (-τ) * (matExp A τ - 1)) := by
          rw [Matrix.mul_assoc]
      _ = -(matExp A (-τ) - 1)⁻¹ * (1 - matExp A (-τ)) := by
          rw [mul_sub, matExp_neg_mul_self, mul_one]
      _ = (matExp A (-τ) - 1)⁻¹ * (matExp A (-τ) - 1) := by
          rw [neg_mul, ← mul_neg, neg_sub]
      _ = 1 := Matrix.nonsing_inv_mul _ hu
  rw [hinv_eq, ← neg_mul, neg_neg, Matrix.mul_assoc, matExp_neg_mul_self, Matrix.mul_one]

private lemma periodicBoundary_pull_exp {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA1 : HasNonresonantPeriod A τ) {f : ℝ → StateVec n}
    (hf : IntegrableOn f (Set.Icc 0 τ) volume) :
    matCLM (-(matExp A τ - 1)⁻¹) (∫ s in (0 : ℝ)..τ, matExpCLM A (τ - s) (f s)) =
      matCLM (matExp A (-τ) - 1)⁻¹ (∫ s in (0 : ℝ)..τ, matExpCLM A (-s) (f s)) := by
  have hint_s : IntervalIntegrable (fun s ↦ matExpCLM A (-s) (f s)) volume 0 τ := by
    simpa [zero_sub] using intervalIntegrable_exp_clm_apply A hf 0
      (Set.left_mem_Icc.mpr hτ) (Set.right_mem_Icc.mpr hτ)
  have hpull : ∫ s in (0 : ℝ)..τ, matExpCLM A (τ - s) (f s) =
      matExpCLM A τ (∫ s in (0 : ℝ)..τ, matExpCLM A (-s) (f s)) := by
    rw [← (matExpCLM A τ).intervalIntegral_comp_comm hint_s]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [← matExpCLM_add_apply, sub_eq_add_neg]
  rw [hpull, matExpCLM_def, ← matCLM_mul_apply, inv_matExp_sub_one_mul_matExp hA1]

/-- **Remark 2.3, equation (2.7)**: for the periodic boundary condition
$\mathcal{B}(x) = x(\tau) - x(0)$ and $\beta = 0$, under assumption $(A1)$, the functional $c(x)$
in (2.4) reduces to $c(x) = (e^{-\tau A} - I)^{-1} \int_0^\tau e^{-sA} [g(x(s)) + u(s)]\,ds$. -/
theorem boundaryConstFunctional_periodicBoundaryFunctional_eq {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin n) (Fin n) ℝ} (g : StateVec n → StateVec n) (u : ℝ → StateVec n)
    (x : TrajSpace n τ) (hA1 : HasNonresonantPeriod A τ)
    (hint : IntegrableOn (fun s ↦ g (trajAt hτ x s) + u s) (Set.Icc 0 τ) volume) :
    boundaryConstFunctional hτ (periodicBoundaryFunctional hτ) A g u 0 x =
      periodicInitialValue hτ A g u x := by
  rw [boundaryConstFunctional_def, periodicInitialValue_def, map_zero, zero_sub,
    boundaryMatrix_periodicBoundaryFunctional, periodicBoundaryFunctional_apply,
    volterraForcingTraj_initTime, sub_zero,
    volterraForcingTraj_apply_of_integrableOn hτ A hint (finalTime hτ), coe_finalTime,
    ← neg_apply, ← matCLM_neg]
  exact periodicBoundary_pull_exp hτ hA1 hint

/-- **Remark 2.3, equation (2.8)**: for the periodic boundary condition
$\mathcal{B}(x) = x(\tau) - x(0)$, under assumption $(A1)$, the linearized functional
$c'_x(\delta x)$ in (2.6) reduces to
$c'_x(\delta x) = (e^{-\tau A} - I)^{-1} \int_0^\tau e^{-sA} g'(x(s)) \delta x(s)\,ds$. -/
theorem boundaryConstDeriv_periodicBoundaryFunctional_eq {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin n) (Fin n) ℝ} {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hA1 : HasNonresonantPeriod A τ)
    (hcont : Continuous (fun s ↦ g' (trajAt hτ x s))) (δx : TrajSpace n τ) :
    boundaryConstDeriv hτ (periodicBoundaryFunctional hτ) A g' x δx =
      matCLM (matExp A (-τ) - 1)⁻¹
        (∫ s in (0 : ℝ)..τ,
          matExpCLM A (-s) (matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s))) := by
  have hint := integrableOn_matCLM_g'_apply hτ hcont δx
  rw [boundaryConstDeriv_def, volterraLinearTraj_def, boundaryMatrix_periodicBoundaryFunctional,
    periodicBoundaryFunctional_apply, volterraForcingTraj_initTime, sub_zero,
    volterraForcingTraj_apply_of_integrableOn hτ A hint (finalTime hτ), coe_finalTime,
    ← neg_apply, ← matCLM_neg]
  exact periodicBoundary_pull_exp hτ hA1 hint

end Papers.arxiv_2401_00310
