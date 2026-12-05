module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tobias Breiten, Shubhaditya Burela, and
Philipp Schulze, "Optimal control for a class of linear transport-dominated systems via the
shifted proper orthogonal decomposition", arXiv:2412.18950 (arXiv:2412.18950v1, 2024-12-25),
https://arxiv.org/abs/2412.18950v1. Original paper copyright (c) 2024 Tobias Breiten,
Shubhaditya Burela, and Philipp Schulze, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors or licensor is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Optimization.Control.MaximumPrinciple.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Continuous PDE Tracking Control, Periodic Advection, and Gaussian Control Shapes

Formalization of the continuous PDE tracking optimal control framework of Section 1 and the
Gaussian spatial control shapes of Section 5 of Breiten, Burela, and Schulze
(`arXiv:2412.18950v1`):

1. **Gaussian control shapes (`gaussianControlShape`, `gaussianMaskLp`, `shapeControlOp`,
   `gaussianMaskControlOp`)**: pointwise masks, `L^2([0, ℓ])` lifting, bounded finite-rank control
   synthesis, and exact Hilbert-space adjoint integral formula.
2. **Continuous tracking optimal control (`continuousTrackingCost`, `pdePeriodicC1Domain`,
   `pdeAdvectionOp`, `pdeAdvectionAdj`, `IsPdeStateSol`, `IsPdeAdjointSol`, `pdeReducedGrad`,
   `IsPdeOptimalitySystem`)**: domain-compatible state and adjoint equations, periodic advection
   `-v ∂_x` integration by parts, adjoint sensitivity, exact quadratic expansion, directional
   derivative, stationarity equivalence, global and strict convex optimality, control uniqueness,
   and a concrete non-degenerate periodic trigonometric advection witness.

## Main declarations

- Gaussian control synthesis: `gaussianControlShape`, `gaussianMaskLp`, `gaussianMaskLp_ne_zero`,
  `shapeControlOp`, `adjoint_shapeControlOp_apply`, `gaussianMaskControlOp`,
  `adjoint_gaussianMaskControlOp_apply`.
- Periodic advection on `L^2([0, ℓ])`: `integral_neg_mul_deriv_mul_eq_of_periodic`,
  `pdePeriodicC1Domain`, `pdeAdvectionOp`, `pdeAdvectionAdj`, `coeFn_pdeAdvectionOp`,
  `inner_pdeAdvectionOp_eq`.
- Continuous tracking optimality: `continuousTrackingCost`, `IsPdeStateSol`, `IsPdeAdjointSol`,
  `pdeReducedGrad`, `IsPdeOptimalitySystem`, `pde_adjoint_sensitivity_eq`,
  `continuousTrackingCost_quadratic_expansion`, `hasDerivAt_continuousTrackingCost`,
  `pde_first_order_necessity_iff`, `continuousTrackingCost_le_of_isPdeOptimalitySystem`,
  `continuousTrackingCost_lt_of_isPdeOptimalitySystem`,
  `continuousTrackingCost_eq_of_isPdeOptimalitySystem_imp`,
  `exists_nontrivial_pdeAdvection_optimality_witness`.

## Source correspondence

`arXiv:2412.18950v1` (`template.tex`):
- Eq. `(1)`: `IsPdeStateSol`,
  `pdePeriodicC1Domain`, `pdeAdvectionOp`.
- Eq. `(2)`: `continuousTrackingCost`.
- Eq. `(3)`: `IsPdeAdjointSol`,
  `pdeReducedGrad`, `IsPdeOptimalitySystem`,
  `pdeAdvectionAdj`, `inner_pdeAdvectionOp_eq`.
- Eq. `(28)`: `gaussianControlShape`,
  `gaussianMaskLp`, `shapeControlOp`,
  `gaussianMaskControlOp`, `adjoint_gaussianMaskControlOp_apply`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2412_18950

/-! ### 0. Shared integration, continuity, and calculus helpers -/

private lemma continuousOn_eq_zero_of_Ioo {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {a b : ℝ} (hab : a < b) (hcont : ContinuousOn f (Icc a b))
    (hIoo : ∀ t ∈ Ioo a b, f t = 0) : ∀ t ∈ Icc a b, f t = 0 := by
  have hcl : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
  intro t ht
  have himg := (hcl.symm ▸ hcont).image_closure ⟨t, hcl.symm ▸ ht, rfl⟩
  have hsub : f '' Ioo a b ⊆ {(0 : E)} := fun _ ⟨s, hs, hsq⟩ ↦ hsq ▸ hIoo s hs
  exact Set.mem_singleton_iff.mp
    (((isClosed_singleton (x := (0 : E))).closure_eq ▸ closure_mono hsub) himg)

private lemma subinterval_pos_of_continuousOn_ne {f : ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Ioo a b) (hcont : ContinuousOn f (Icc a b)) (hpos : 0 < f t) :
    ∃ c d : ℝ, c < d ∧ Ioo c d ⊆ Ioo a b ∧ ∀ y ∈ Ioo c d, 0 < f y := by
  obtain ⟨r, _, hr⟩ := Metric.continuousAt_iff.mp
    ((hcont t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2)) (f t / 2)
    (half_pos hpos)
  refine ⟨max a (t - r / 2), min b (t + r / 2),
    lt_trans (max_lt ht.1 (by linarith)) (lt_min ht.2 (by linarith)),
    fun y hy ↦ ⟨(le_max_left _ _).trans_lt hy.1, hy.2.trans_le (min_le_left _ _)⟩,
    fun y hy ↦ ?_⟩
  have hdiff := @hr y (by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1, le_max_right a (t - r / 2)],
      by linarith [hy.2, min_le_right b (t + r / 2)]⟩)
  rw [Real.dist_eq, abs_lt] at hdiff; linarith

private lemma zero_on_Icc_of_nonneg_integral_eq_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hnn : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hint : ∫ t in a..b, f t = 0) : ∀ t ∈ Icc a b, f t = 0 := by
  refine continuousOn_eq_zero_of_Ioo hab hcont fun t ht ↦ ?_; by_contra hne
  obtain ⟨c, d, hcd, hsub, hpos_on⟩ := subinterval_pos_of_continuousOn_ne ht hcont
    (lt_of_le_of_ne (hnn t (Ioo_subset_Icc_self ht)) (Ne.symm hne))
  have hnonneg_ae : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (uIoc a b)] f := by
    rw [uIoc_of_le hab.le]
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ hnn y (Ioc_subset_Icc_self hy)
  have hint_pos : 0 < ∫ y in a..b, f y := by
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnonneg_ae
      (hcont.intervalIntegrable_of_Icc hab.le)]
    exact ⟨hab, ((Measure.measure_Ioo_pos volume).mpr hcd).trans_le (measure_mono fun y hy ↦
      ⟨Function.mem_support.mpr (hpos_on y hy).ne', Ioo_subset_Ioc_self (hsub hy)⟩)⟩
  linarith

private lemma ae_eq_Icc_continuousOn_eq {ℓ : ℝ} (hℓ : 0 < ℓ) {φ₁ φ₂ : ℝ → ℝ}
    (h1 : ContinuousOn φ₁ (Icc 0 ℓ)) (h2 : ContinuousOn φ₂ (Icc 0 ℓ))
    (hae : φ₁ =ᵐ[volume.restrict (Icc 0 ℓ)] φ₂) : ∀ x ∈ Icc 0 ℓ, φ₁ x = φ₂ x := by
  refine fun x hx ↦ sub_eq_zero.mp (continuousOn_eq_zero_of_Ioo hℓ (h1.sub h2) (fun t ht ↦ ?_) x hx)
  by_contra hne
  obtain ⟨c, d, hcd, hsub, hpos⟩ := subinterval_pos_of_continuousOn_ne ht (h1.sub h2).abs
    (abs_pos.mpr hne)
  have hnull : (volume.restrict (Icc (0 : ℝ) ℓ)) (Ioo c d) = 0 :=
    measure_mono_null (s := Ioo c d) (t := {y | φ₁ y ≠ φ₂ y})
      (fun y hy heq ↦ (hpos y hy).ne' (by simp [heq])) (ae_iff.mp hae)
  rw [Measure.restrict_apply measurableSet_Ioo,
    inter_eq_self_of_subset_left (hsub.trans Ioo_subset_Icc_self)] at hnull
  exact ((Measure.measure_Ioo_pos volume).mpr hcd).ne' hnull

private lemma hasDerivAt_quad_zero (c₀ c₁ c₂ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c₀ + s * c₁ + s ^ 2 * c₂) c₁ 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c₀ + s * c₁) c₁ 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const c₁).const_add c₀
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * c₂) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const c₂
  simpa using h1.fun_add h2

private lemma memLp_two_of_continuousOn_Ioc {H : Type*} [NormedAddCommGroup H]
    {t_f : ℝ} (htf : 0 ≤ t_f) {y : ℝ → H} (hy : ContinuousOn y (Icc 0 t_f)) :
    MemLp y 2 (volume.restrict (Ioc 0 t_f)) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t_f)) := ⟨by simp [Real.volume_Ioc]⟩
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr htf) hy.norm
  refine MemLp.of_bound
    ((hy.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) ‖y t₀‖ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hmax (Ioc_subset_Icc_self ht)

/-! ### 1. Gaussian Control Shapes and Finite-Rank Control Synthesis -/

section GaussianControlShapes

/-- Pointwise Gaussian control shape `exp (-4 * (x - L * (k_1 + 1) / n_c)^2)` for `0`-indexed
`k : Fin n_c` corresponding to `1`-indexed `k_1 = (k : ℝ) + 1 ∈ {1, …, n_c}`. -/
noncomputable def gaussianControlShape (L : ℝ) (n_c : ℕ) (k : Fin n_c) (x : ℝ) : ℝ :=
  Real.exp (-4 * (x - L * ((k : ℝ) + 1 + 1) / (n_c : ℝ)) ^ 2)

/-- Definitional unfolding of `gaussianControlShape`. -/
theorem gaussianControlShape_def (L : ℝ) (n_c : ℕ) (k : Fin n_c) :
    gaussianControlShape L n_c k =
      fun x ↦ Real.exp (-4 * (x - L * ((k : ℝ) + 1 + 1) / (n_c : ℝ)) ^ 2) := by
  ext x; rw [gaussianControlShape]

@[simp, grind =]
lemma gaussianControlShape_apply (L : ℝ) (n_c : ℕ) (k : Fin n_c) (x : ℝ) :
    gaussianControlShape L n_c k x =
      Real.exp (-4 * (x - L * ((k : ℝ) + 1 + 1) / (n_c : ℝ)) ^ 2) := by rw [gaussianControlShape]

/-- Positivity of `gaussianControlShape`. -/
theorem gaussianControlShape_pos (L : ℝ) (n_c : ℕ) (k : Fin n_c) (x : ℝ) :
    0 < gaussianControlShape L n_c k x := by rw [gaussianControlShape_apply]; exact Real.exp_pos _

/-- Upper bound `≤ 1` for `gaussianControlShape`. -/
theorem gaussianControlShape_le_one (L : ℝ) (n_c : ℕ) (k : Fin n_c) (x : ℝ) :
    gaussianControlShape L n_c k x ≤ 1 := by
  rw [gaussianControlShape_apply, Real.exp_le_one_iff]
  nlinarith [sq_nonneg (x - L * ((k : ℝ) + 1 + 1) / (n_c : ℝ))]

/-- Continuity of `gaussianControlShape`. -/
theorem continuous_gaussianControlShape (L : ℝ) (n_c : ℕ) (k : Fin n_c) :
    Continuous (gaussianControlShape L n_c k) := by
  rw [gaussianControlShape_def]
  exact Real.continuous_exp.comp (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))

/-- Square-integrability of `gaussianControlShape` on `[0, ℓ]`. -/
theorem memLp_gaussianControlShape (L ℓ : ℝ) (n_c : ℕ) (k : Fin n_c) :
    MemLp (gaussianControlShape L n_c k) 2 (volume.restrict (Icc 0 ℓ)) := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) ℓ)) := ⟨by simp [Real.volume_Icc]⟩
  refine MemLp.of_bound (continuous_gaussianControlShape L n_c k).aestronglyMeasurable 1 ?_
  filter_upwards with x; rw [Real.norm_of_nonneg (gaussianControlShape_pos L n_c k x).le]
  exact gaussianControlShape_le_one L n_c k x

/-- `L^2([0, ℓ])` element of the `k`-th Gaussian control shape `gaussianControlShape`. -/
noncomputable def gaussianMaskLp (L ℓ : ℝ) (n_c : ℕ) (k : Fin n_c) :
    Lp ℝ 2 (volume.restrict (Icc 0 ℓ)) :=
  (memLp_gaussianControlShape L ℓ n_c k).toLp (gaussianControlShape L n_c k)

/-- Almost-everywhere equality between `gaussianMaskLp` and `gaussianControlShape` on `[0, ℓ]`. -/
theorem coeFn_gaussianMaskLp (L ℓ : ℝ) (n_c : ℕ) (k : Fin n_c) :
    (gaussianMaskLp L ℓ n_c k : ℝ → ℝ) =ᵐ[volume.restrict (Icc 0 ℓ)]
      gaussianControlShape L n_c k := by
  rw [gaussianMaskLp]; exact MemLp.coeFn_toLp (memLp_gaussianControlShape L ℓ n_c k)

/-- Non-vanishing of `gaussianMaskLp` for `0 < ℓ`. -/
theorem gaussianMaskLp_ne_zero (L : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (n_c : ℕ) (k : Fin n_c) :
    gaussianMaskLp L ℓ n_c k ≠ 0 := by
  intro hzero
  have hae : gaussianControlShape L n_c k =ᵐ[volume.restrict (Icc 0 ℓ)] 0 :=
    (coeFn_gaussianMaskLp L ℓ n_c k).symm.trans (hzero ▸ Lp.coeFn_zero ℝ 2 _)
  have hres : (volume.restrict (Icc (0 : ℝ) ℓ)) (Ioo 0 ℓ) = 0 :=
    measure_mono_null (s := Ioo 0 ℓ) (t := {x | gaussianControlShape L n_c k x ≠ 0})
      (fun x _ ↦ (gaussianControlShape_pos L n_c k x).ne') (ae_iff.mp hae)
  rw [Measure.restrict_apply measurableSet_Ioo,
    inter_eq_self_of_subset_left Ioo_subset_Icc_self] at hres
  exact ((Measure.measure_Ioo_pos volume).mpr hℓ).ne' hres

/-- Bounded linear control synthesis operator `u ↦ ∑ k, u k • shapes k`. -/
noncomputable def shapeControlOp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {n_c : ℕ} (shapes : Fin n_c → H) : EuclideanSpace ℝ (Fin n_c) →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∑ k : Fin n_c, u k • shapes k
      map_add' := fun u v ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
    (∑ k : Fin n_c, ‖shapes k‖)
    (fun u ↦ by
      refine (norm_sum_le (Finset.univ : Finset (Fin n_c)) fun k ↦ u k • shapes k).trans ?_
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [norm_smul, mul_comm ‖shapes k‖]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le u k) (norm_nonneg _))

/-- Definitional characterization of `shapeControlOp`. -/
theorem shapeControlOp_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {n_c : ℕ} (shapes : Fin n_c → H) :
    (shapeControlOp shapes : EuclideanSpace ℝ (Fin n_c) → H) =
      fun u ↦ ∑ k : Fin n_c, u k • shapes k := by
  ext u; rw [shapeControlOp, LinearMap.mkContinuous_apply]; rfl

@[simp, grind =]
lemma shapeControlOp_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {n_c : ℕ} (shapes : Fin n_c → H) (u : EuclideanSpace ℝ (Fin n_c)) :
    shapeControlOp shapes u = ∑ k : Fin n_c, u k • shapes k := by
  rw [shapeControlOp, LinearMap.mkContinuous_apply]; rfl

/-- Coordinate formula for the Hilbert-space adjoint of `shapeControlOp`. -/
@[simp]
theorem adjoint_shapeControlOp_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {n_c : ℕ} (shapes : Fin n_c → H) (v : H) (k : Fin n_c) :
    (shapeControlOp shapes).adjoint v k = inner ℝ (shapes k) v := by
  classical
  have hid := ContinuousLinearMap.adjoint_inner_right (shapeControlOp shapes)
    (EuclideanSpace.single k (1 : ℝ)) v
  rw [shapeControlOp_apply] at hid
  have hlhs : ∑ j : Fin n_c, (EuclideanSpace.single k (1 : ℝ) j) • shapes j = shapes k := by
    rw [Finset.sum_eq_single k]
    · simp [EuclideanSpace.single]
    · intro j _ hjk; simp [EuclideanSpace.single, hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hlhs, EuclideanSpace.inner_single_left] at hid; simpa using hid

/-- Bounded linear Gaussian control operator on `[0, ℓ]` synthesizing `n_c` Gaussian masks. -/
noncomputable def gaussianMaskControlOp (L ℓ : ℝ) (n_c : ℕ) :
    EuclideanSpace ℝ (Fin n_c) →L[ℝ] Lp ℝ 2 (volume.restrict (Icc 0 ℓ)) :=
  shapeControlOp (gaussianMaskLp L ℓ n_c)

@[simp, grind =]
lemma gaussianMaskControlOp_apply (L ℓ : ℝ) (n_c : ℕ) (u : EuclideanSpace ℝ (Fin n_c)) :
    gaussianMaskControlOp L ℓ n_c u = ∑ k : Fin n_c, u k • gaussianMaskLp L ℓ n_c k := by
  rw [gaussianMaskControlOp, shapeControlOp_apply]

/-- Integral formula for the Hilbert-space adjoint of `gaussianMaskControlOp`. -/
theorem adjoint_gaussianMaskControlOp_apply (L ℓ : ℝ) (n_c : ℕ)
    (v : Lp ℝ 2 (volume.restrict (Icc 0 ℓ))) (k : Fin n_c) :
    (gaussianMaskControlOp L ℓ n_c).adjoint v k =
      ∫ x in Icc 0 ℓ, gaussianControlShape L n_c k x * v x := by
  rw [gaussianMaskControlOp, adjoint_shapeControlOp_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_gaussianMaskLp L ℓ n_c k] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]

end GaussianControlShapes

/-! ### 2. Continuous Tracking Control, Periodic Advection, and Adjoint Optimality -/

section ContinuousTrackingControl

/-- Continuous tracking cost `(1 / 2) * ∫ t in 0..t_f, (‖y t - y_d t‖^2 + μ * ‖u t‖^2)`. -/
noncomputable def continuousTrackingCost {H : Type*} [NormedAddCommGroup H] {n_c : ℕ}
    (t_f μ : ℝ) (y y_d : ℝ → H) (u : ℝ → EuclideanSpace ℝ (Fin n_c)) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f, (‖y t - y_d t‖ ^ 2 + μ * ‖u t‖ ^ 2)

/-- Definitional unfolding of `continuousTrackingCost`. -/
theorem continuousTrackingCost_def {H : Type*} [NormedAddCommGroup H] {n_c : ℕ}
    (t_f μ : ℝ) (y y_d : ℝ → H) (u : ℝ → EuclideanSpace ℝ (Fin n_c)) :
    continuousTrackingCost t_f μ y y_d u =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f, (‖y t - y_d t‖ ^ 2 + μ * ‖u t‖ ^ 2) := by
  rw [continuousTrackingCost]

@[simp, grind =]
lemma continuousTrackingCost_apply {H : Type*} [NormedAddCommGroup H] {n_c : ℕ}
    (t_f μ : ℝ) (y y_d : ℝ → H) (u : ℝ → EuclideanSpace ℝ (Fin n_c)) :
    continuousTrackingCost t_f μ y y_d u =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f, (‖y t - y_d t‖ ^ 2 + μ * ‖u t‖ ^ 2) := by
  rw [continuousTrackingCost]

/-- Nonnegativity of `continuousTrackingCost` for `0 ≤ t_f` and `0 ≤ μ`. -/
theorem continuousTrackingCost_nonneg {H : Type*} [NormedAddCommGroup H] {n_c : ℕ}
    {t_f μ : ℝ} (htf : 0 ≤ t_f) (hμ : 0 ≤ μ) (y y_d : ℝ → H)
    (u : ℝ → EuclideanSpace ℝ (Fin n_c)) : 0 ≤ continuousTrackingCost t_f μ y y_d u := by
  rw [continuousTrackingCost_apply]
  exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg htf fun t _ ↦
    add_nonneg (sq_nonneg _) (mul_nonneg hμ (sq_nonneg _)))

/-! #### Concrete periodic advection operator `-v ∂_x` on `L^2([0, ℓ])` -/

/-- Integration-by-parts identity for `-v ∂_x` under periodic boundary values `f a = f b`,
`g a = g b`. -/
theorem integral_neg_mul_deriv_mul_eq_of_periodic (v : ℝ) {a b : ℝ} (hab : a ≤ b)
    {f f' g g' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hf' : IntervalIntegrable f' volume a b) (hg' : IntervalIntegrable g' volume a b)
    (hpf : f a = f b) (hpg : g a = g b) :
    ∫ x in a..b, (-v * f' x) * g x = ∫ x in a..b, f x * (v * g' x) := by
  have hu : uIcc a b = Icc a b := uIcc_of_le hab
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (hu ▸ hf) (hu ▸ hg) hf' hg'
  rw [show f b * g b - f a * g a = 0 by rw [hpf, hpg, sub_self], zero_sub] at hibp
  have hlhs : ∫ x in a..b, (-v * f' x) * g x = (-v) * ∫ x in a..b, f' x * g x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hrhs : ∫ x in a..b, f x * (v * g' x) = v * ∫ x in a..b, f x * g' x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hlhs, hrhs, hibp]; ring

/-- Submodule of `Lp ℝ 2 (volume.restrict (Icc 0 ℓ))` admitting a periodic `C¹` representative
on `[0, ℓ]` with `φ 0 = φ ℓ`. -/
def pdePeriodicC1Domain (ℓ : ℝ) : Submodule ℝ (Lp ℝ 2 (volume.restrict (Icc 0 ℓ))) where
  carrier := {f | ∃ φ φ' : ℝ → ℝ, (f : ℝ → ℝ) =ᵐ[volume.restrict (Icc 0 ℓ)] φ ∧
    φ 0 = φ ℓ ∧ (∀ x ∈ Icc 0 ℓ, HasDerivAt φ (φ' x) x) ∧ ContinuousOn φ' (Icc 0 ℓ)}
  zero_mem' := ⟨0, 0, Lp.coeFn_zero ℝ 2 _, rfl, fun _ _ ↦ hasDerivAt_const _ _, continuousOn_const⟩
  add_mem' := by
    rintro f g ⟨φ, φ', hf, hfp, hfd, hfc⟩ ⟨ψ, ψ', hg, hgp, hgd, hgc⟩
    refine ⟨φ + ψ, φ' + ψ', ?_, by simp [hfp, hgp], fun x hx ↦ (hfd x hx).add (hgd x hx),
      hfc.add hgc⟩
    filter_upwards [Lp.coeFn_add f g, hf, hg] with x h1 h2 h3
    simp only [Pi.add_apply] at h1 ⊢; rw [h1, h2, h3]
  smul_mem' := by
    rintro c f ⟨φ, φ', hf, hfp, hfd, hfc⟩
    refine ⟨c • φ, c • φ', ?_, by simp [hfp], fun x hx ↦ (hfd x hx).const_mul c, hfc.const_smul c⟩
    filter_upwards [Lp.coeFn_smul c f, hf] with x h1 h2
    simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢; rw [h1, h2]

private lemma deriv_ae_eq_of_periodicC1_rep {ℓ : ℝ} {φ₁ φ₁' φ₂ φ₂' : ℝ → ℝ}
    (h1d : ∀ x ∈ Icc 0 ℓ, HasDerivAt φ₁ (φ₁' x) x) (h1c : ContinuousOn φ₁' (Icc 0 ℓ))
    (h2d : ∀ x ∈ Icc 0 ℓ, HasDerivAt φ₂ (φ₂' x) x) (h2c : ContinuousOn φ₂' (Icc 0 ℓ))
    (hae : φ₁ =ᵐ[volume.restrict (Icc 0 ℓ)] φ₂) :
    φ₁' =ᵐ[volume.restrict (Icc 0 ℓ)] φ₂' := by
  rcases le_or_gt ℓ 0 with hℓ | hℓ
  · have hμ0 : volume.restrict (Icc (0 : ℝ) ℓ) = 0 := by
      rcases lt_or_eq_of_le hℓ with hlt | rfl
      · simp [Icc_eq_empty (not_le.mpr hlt)]
      · simp
    rw [Filter.EventuallyEq, ae_iff, hμ0]; rfl
  · have heq := ae_eq_Icc_continuousOn_eq hℓ
      (fun x hx ↦ (h1d x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (h2d x hx).continuousAt.continuousWithinAt) hae
    have hIoo : ∀ x ∈ Ioo 0 ℓ, φ₁' x = φ₂' x := fun x hx ↦ by
      have hev : φ₂ =ᶠ[nhds x] φ₁ :=
        Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
          (heq y (Ioo_subset_Icc_self hy)).symm
      exact ((h1d x (Ioo_subset_Icc_self hx)).congr_of_eventuallyEq hev).unique
        (h2d x (Ioo_subset_Icc_self hx))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact sub_eq_zero.mp (continuousOn_eq_zero_of_Ioo hℓ (h1c.sub h2c)
      (fun y hy ↦ sub_eq_zero.mpr (hIoo y hy)) x hx)

private lemma memLp_continuousOn_Icc {ℓ : ℝ} (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 ℓ)) :
    MemLp g 2 (volume.restrict (Icc 0 ℓ)) := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) ℓ)) := ⟨by simp [Real.volume_Icc]⟩
  rcases le_or_gt 0 ℓ with hℓ | hℓ
  · obtain ⟨x₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hℓ) hg.norm
    refine MemLp.of_bound (hg.aestronglyMeasurable measurableSet_Icc) ‖g x₀‖ ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hmax hx
  · rw [Icc_eq_empty (not_le.mpr hℓ), Measure.restrict_empty]
    exact MemLp.of_bound (aestronglyMeasurable_zero_measure g) 0 (by simp)

private noncomputable def pdeAdvectionApply (v ℓ : ℝ) (f : pdePeriodicC1Domain ℓ) :
    Lp ℝ 2 (volume.restrict (Icc 0 ℓ)) := by
  classical
  let φ' := Classical.choose (Classical.choose_spec f.2)
  have h := Classical.choose_spec (Classical.choose_spec f.2)
  exact (memLp_continuousOn_Icc (fun x ↦ -v * φ' x) (h.2.2.2.const_mul (-v))).toLp
    (fun x ↦ -v * φ' x)

private lemma coeFn_pdeAdvectionApply (v ℓ : ℝ) (f : pdePeriodicC1Domain ℓ) {φ φ' : ℝ → ℝ}
    (hfae : ((f : Lp ℝ 2 (volume.restrict (Icc 0 ℓ))) : ℝ → ℝ) =ᵐ[volume.restrict (Icc 0 ℓ)] φ)
    (hfd : ∀ x ∈ Icc 0 ℓ, HasDerivAt φ (φ' x) x) (hfc : ContinuousOn φ' (Icc 0 ℓ)) :
    (pdeAdvectionApply v ℓ f : ℝ → ℝ) =ᵐ[volume.restrict (Icc 0 ℓ)] fun x ↦ -v * φ' x := by
  classical
  rw [pdeAdvectionApply]
  let ψ' := Classical.choose (Classical.choose_spec f.2)
  have hs := Classical.choose_spec (Classical.choose_spec f.2)
  have hcoe := MemLp.coeFn_toLp
    (memLp_continuousOn_Icc (fun x ↦ -v * ψ' x) (hs.2.2.2.const_mul (-v)))
  have hderiv_eq := deriv_ae_eq_of_periodicC1_rep hs.2.2.1 hs.2.2.2 hfd hfc (hs.1.symm.trans hfae)
  filter_upwards [hcoe, hderiv_eq] with x h1 h2; rw [h1, show ψ' x = φ' x from h2]

private noncomputable def pdeAdvectionOnDomain (v ℓ : ℝ) :
    pdePeriodicC1Domain ℓ →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Icc 0 ℓ)) where
  toFun := pdeAdvectionApply v ℓ
  map_add' f g := by
    classical
    obtain ⟨φf, φf', hsf1, _, hsf3, hsf4⟩ := f.2; obtain ⟨φg, φg', hsg1, _, hsg3, hsg4⟩ := g.2
    have hsum_ae : ((↑(f + g) : Lp ℝ 2 (volume.restrict (Icc 0 ℓ))) : ℝ → ℝ) =ᵐ[
        volume.restrict (Icc 0 ℓ)] (φf + φg) := by
      filter_upwards [Lp.coeFn_add (f : Lp ℝ 2 _) (g : Lp ℝ 2 _), hsf1, hsg1] with x h1 h2 h3
      exact h1.trans (congrArg₂ (· + ·) h2 h3)
    apply Lp.ext
    filter_upwards [coeFn_pdeAdvectionApply v ℓ (f + g) hsum_ae
        (fun x hx ↦ (hsf3 x hx).add (hsg3 x hx)) (hsf4.add hsg4),
      Lp.coeFn_add (pdeAdvectionApply v ℓ f) (pdeAdvectionApply v ℓ g),
      coeFn_pdeAdvectionApply v ℓ f hsf1 hsf3 hsf4,
      coeFn_pdeAdvectionApply v ℓ g hsg1 hsg3 hsg4] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]; ring
  map_smul' c f := by
    classical
    obtain ⟨φf, φf', hsf1, _, hsf3, hsf4⟩ := f.2
    have hsm_ae : ((↑(c • f) : Lp ℝ 2 (volume.restrict (Icc 0 ℓ))) : ℝ → ℝ) =ᵐ[
        volume.restrict (Icc 0 ℓ)] (c • φf) := by
      filter_upwards [Lp.coeFn_smul c (f : Lp ℝ 2 _), hsf1] with x h1 h2
      exact h1.trans (congrArg (c * ·) h2)
    apply Lp.ext
    filter_upwards [coeFn_pdeAdvectionApply v ℓ (c • f) hsm_ae
        (fun x hx ↦ (hsf3 x hx).const_mul c) (hsf4.const_smul c),
      Lp.coeFn_smul c (pdeAdvectionApply v ℓ f),
      coeFn_pdeAdvectionApply v ℓ f hsf1 hsf3 hsf4] with x h1 h2 h3
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢; rw [h1, h2, h3]; ring

/-- Linear periodic advection operator `-v ∂_x` on `L^2([0, ℓ])`. -/
noncomputable def pdeAdvectionOp (v ℓ : ℝ) :
    Lp ℝ 2 (volume.restrict (Icc 0 ℓ)) →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Icc 0 ℓ)) := by
  classical
  let D := pdePeriodicC1Domain ℓ
  exact (pdeAdvectionOnDomain v ℓ).comp (Submodule.projectionOnto D
    (Classical.choose (exists_isCompl D)) (Classical.choose_spec (exists_isCompl D)))

/-- Formal adjoint `+v ∂_x` of `pdeAdvectionOp`. -/
noncomputable def pdeAdvectionAdj (v ℓ : ℝ) :
    Lp ℝ 2 (volume.restrict (Icc 0 ℓ)) →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Icc 0 ℓ)) :=
  pdeAdvectionOp (-v) ℓ

/-- Pointwise a.e. action of `pdeAdvectionOp` on `pdePeriodicC1Domain ℓ`. -/
theorem coeFn_pdeAdvectionOp (v ℓ : ℝ) {f : Lp ℝ 2 (volume.restrict (Icc 0 ℓ))}
    (hf : f ∈ pdePeriodicC1Domain ℓ) {φ φ' : ℝ → ℝ}
    (hfae : (f : ℝ → ℝ) =ᵐ[volume.restrict (Icc 0 ℓ)] φ)
    (hfd : ∀ x ∈ Icc 0 ℓ, HasDerivAt φ (φ' x) x) (hfc : ContinuousOn φ' (Icc 0 ℓ)) :
    (pdeAdvectionOp v ℓ f : ℝ → ℝ) =ᵐ[volume.restrict (Icc 0 ℓ)] fun x ↦ -v * φ' x := by
  classical
  let D := pdePeriodicC1Domain ℓ
  have happly : pdeAdvectionOp v ℓ f = pdeAdvectionApply v ℓ ⟨f, hf⟩ := by
    rw [pdeAdvectionOp, LinearMap.comp_apply,
      Submodule.projectionOnto_apply_left (Classical.choose_spec (exists_isCompl D)) ⟨f, hf⟩]; rfl
  rw [happly]; exact coeFn_pdeAdvectionApply v ℓ ⟨f, hf⟩ hfae hfd hfc

/-- Domain adjoint compatibility `⟪(-v ∂_x) f, g⟫ = ⟪f, (+v ∂_x) g⟫` on `pdePeriodicC1Domain ℓ`.
-/
theorem inner_pdeAdvectionOp_eq (v : ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {f g : Lp ℝ 2 (volume.restrict (Icc 0 ℓ))}
    (hf : f ∈ pdePeriodicC1Domain ℓ) (hg : g ∈ pdePeriodicC1Domain ℓ) :
    inner ℝ (pdeAdvectionOp v ℓ f) g = inner ℝ f (pdeAdvectionAdj v ℓ g) := by
  obtain ⟨φ, φ', hfae, hfp, hfd, hfc⟩ := hf; obtain ⟨ψ, ψ', hgae, hgp, hgd, hgc⟩ := hg
  have hf_op := coeFn_pdeAdvectionOp v ℓ ⟨φ, φ', hfae, hfp, hfd, hfc⟩ hfae hfd hfc
  have hg_adj := coeFn_pdeAdvectionOp (-v) ℓ ⟨ψ, ψ', hgae, hgp, hgd, hgc⟩ hgae hgd hgc
  rw [L2.inner_def, L2.inner_def]
  have h1 : ∫ x in Icc 0 ℓ, ⟪pdeAdvectionOp v ℓ f x, g x⟫ =
      ∫ x in (0 : ℝ)..ℓ, (-v * φ' x) * ψ x := by
    rw [intervalIntegral.integral_of_le hℓ, ← integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [hf_op, hgae] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
  have h2 : ∫ x in Icc 0 ℓ, ⟪f x, pdeAdvectionAdj v ℓ g x⟫ =
      ∫ x in (0 : ℝ)..ℓ, φ x * (v * ψ' x) := by
    rw [intervalIntegral.integral_of_le hℓ, ← integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [hfae, hg_adj] with x hx1 hx2
    rw [pdeAdvectionAdj, hx1, hx2, RCLike.inner_apply, conj_trivial, neg_neg, mul_comm]
  rw [h1, h2]
  exact integral_neg_mul_deriv_mul_eq_of_periodic v hℓ hfd hgd
    (hfc.intervalIntegrable_of_Icc hℓ) (hgc.intervalIntegrable_of_Icc hℓ) hfp hgp

/-! #### Continuous PDE State, Adjoint, and Optimality Theory -/

/-- Continuous linear state trajectory `y'(t) = A_op (y t) + B_op (u t)` in `D_y`, `y 0 = y₀`. -/
def IsPdeStateSol {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n_c : ℕ}
    (D_y : Submodule ℝ H) (A_op : H →ₗ[ℝ] H) (B_op : EuclideanSpace ℝ (Fin n_c) →L[ℝ] H)
    (y₀ : H) (t_f : ℝ) (y : ℝ → H) (u : ℝ → EuclideanSpace ℝ (Fin n_c)) : Prop :=
  y 0 = y₀ ∧ ContinuousOn y (Icc 0 t_f) ∧ ContinuousOn u (Icc 0 t_f) ∧
    (∀ t ∈ Icc 0 t_f, y t ∈ D_y) ∧ IntervalIntegrable (fun t ↦ A_op (y t)) volume 0 t_f ∧
    ∀ t ∈ Icc 0 t_f, HasDerivAt y (A_op (y t) + B_op (u t)) t

/-- Definitional characterization of `IsPdeStateSol`. -/
theorem isPdeStateSol_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n_c : ℕ}
    (D_y : Submodule ℝ H) (A_op : H →ₗ[ℝ] H) (B_op : EuclideanSpace ℝ (Fin n_c) →L[ℝ] H)
    (y₀ : H) (t_f : ℝ) (y : ℝ → H) (u : ℝ → EuclideanSpace ℝ (Fin n_c)) :
    IsPdeStateSol D_y A_op B_op y₀ t_f y u =
      (y 0 = y₀ ∧ ContinuousOn y (Icc 0 t_f) ∧ ContinuousOn u (Icc 0 t_f) ∧
        (∀ t ∈ Icc 0 t_f, y t ∈ D_y) ∧ IntervalIntegrable (fun t ↦ A_op (y t)) volume 0 t_f ∧
        ∀ t ∈ Icc 0 t_f, HasDerivAt y (A_op (y t) + B_op (u t)) t) := by rw [IsPdeStateSol]

@[simp, grind =]
lemma isPdeStateSol_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n_c : ℕ}
    {D_y : Submodule ℝ H} {A_op : H →ₗ[ℝ] H} {B_op : EuclideanSpace ℝ (Fin n_c) →L[ℝ] H}
    {y₀ : H} {t_f : ℝ} {y : ℝ → H} {u : ℝ → EuclideanSpace ℝ (Fin n_c)} :
    IsPdeStateSol D_y A_op B_op y₀ t_f y u ↔
      y 0 = y₀ ∧ ContinuousOn y (Icc 0 t_f) ∧ ContinuousOn u (Icc 0 t_f) ∧
        (∀ t ∈ Icc 0 t_f, y t ∈ D_y) ∧ IntervalIntegrable (fun t ↦ A_op (y t)) volume 0 t_f ∧
        ∀ t ∈ Icc 0 t_f, HasDerivAt y (A_op (y t) + B_op (u t)) t := by rw [IsPdeStateSol]

/-- Bounded-operator constructor for `IsPdeStateSol` with `D_y = ⊤`. -/
theorem IsPdeStateSol.of_continuousLinearMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n_c : ℕ} (A : H →L[ℝ] H)
    (B_op : EuclideanSpace ℝ (Fin n_c) →L[ℝ] H) (y₀ : H) {t_f : ℝ} (htf : 0 ≤ t_f)
    {y : ℝ → H} {u : ℝ → EuclideanSpace ℝ (Fin n_c)}
    (hy₀ : y 0 = y₀) (hy_cont : ContinuousOn y (Icc 0 t_f)) (hu_cont : ContinuousOn u (Icc 0 t_f))
    (hderiv : ∀ t ∈ Icc 0 t_f, HasDerivAt y (A (y t) + B_op (u t)) t) :
    IsPdeStateSol ⊤ A.toLinearMap B_op y₀ t_f y u := by
  rw [isPdeStateSol_iff]
  exact ⟨hy₀, hy_cont, hu_cont, fun _ _ ↦ trivial,
    (A.continuous.comp_continuousOn hy_cont).intervalIntegrable_of_Icc (μ := volume) htf, hderiv⟩

/-- Scaling a continuous PDE state trajectory scales its initial state and control. -/
theorem IsPdeStateSol.smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n_c : ℕ}
    {D_y : Submodule ℝ H} {A_op : H →ₗ[ℝ] H} {B_op : EuclideanSpace ℝ (Fin n_c) →L[ℝ] H}
    {y₀ : H} {t_f : ℝ} {y : ℝ → H} {u : ℝ → EuclideanSpace ℝ (Fin n_c)}
    (hy : IsPdeStateSol D_y A_op B_op y₀ t_f y u) (s : ℝ) :
    IsPdeStateSol D_y A_op B_op (s • y₀) t_f (s • y) (s • u) := by
  rw [isPdeStateSol_iff] at hy ⊢; rcases hy with ⟨h0, hc, huc, hdom, hint, hd⟩
  refine ⟨by simp [h0], hc.const_smul s, huc.const_smul s,
    fun t ht ↦ D_y.smul_mem s (hdom t ht), ?_, fun t ht ↦ ?_⟩
  · have h_eq : (fun t ↦ A_op ((s • y) t)) = s • fun t ↦ A_op (y t) := by ext t; simp [map_smul]
    rw [h_eq]; exact hint.smul s
  · simpa only [Pi.smul_apply, map_smul, smul_add] using (hd t ht).const_smul s

/-- Subtracting two continuous PDE state trajectories yields a homogeneous perturbation. -/
theorem IsPdeStateSol.sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n_c : ℕ}
    {D_y : Submodule ℝ H} {A_op : H →ₗ[ℝ] H} {B_op : EuclideanSpace ℝ (Fin n_c) →L[ℝ] H}
    {y₀ : H} {t_f : ℝ} {y y' : ℝ → H} {u u' : ℝ → EuclideanSpace ℝ (Fin n_c)}
    (hy' : IsPdeStateSol D_y A_op B_op y₀ t_f y' u')
    (hy : IsPdeStateSol D_y A_op B_op y₀ t_f y u) :
    IsPdeStateSol D_y A_op B_op 0 t_f (y' - y) (u' - u) := by
  rw [isPdeStateSol_iff] at hy hy' ⊢
  rcases hy' with ⟨h0', hc', huc', hdom', hint', hd'⟩; rcases hy with ⟨h0, hc, huc, hdom, hint, hd⟩
  refine ⟨by simp [h0', h0], hc'.sub hc, huc'.sub huc,
    fun t ht ↦ D_y.sub_mem (hdom' t ht) (hdom t ht), ?_, fun t ht ↦ ?_⟩
  · simpa only [Pi.sub_apply, map_sub] using hint'.sub hint
  · convert (hd' t ht).sub (hd t ht) using 1; simp only [Pi.sub_apply, map_sub]; abel

/-- Continuous backward adjoint trajectory `-λ'(t) = A_adj (λ t) + y t - y_d t`, `λ t_f = 0`. -/
def IsPdeAdjointSol {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D_lam : Submodule ℝ H) (A_adj : H →ₗ[ℝ] H) (y_d : ℝ → H) (t_f : ℝ)
    (y lam : ℝ → H) : Prop :=
  lam t_f = 0 ∧ ContinuousOn lam (Icc 0 t_f) ∧ (∀ t ∈ Icc 0 t_f, lam t ∈ D_lam) ∧
    IntervalIntegrable (fun t ↦ A_adj (lam t)) volume 0 t_f ∧
    ∀ t ∈ Icc 0 t_f, HasDerivAt lam (-(A_adj (lam t) + (y t - y_d t))) t

/-- Definitional characterization of `IsPdeAdjointSol`. -/
theorem isPdeAdjointSol_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D_lam : Submodule ℝ H) (A_adj : H →ₗ[ℝ] H) (y_d : ℝ → H) (t_f : ℝ) (y lam : ℝ → H) :
    IsPdeAdjointSol D_lam A_adj y_d t_f y lam =
      (lam t_f = 0 ∧ ContinuousOn lam (Icc 0 t_f) ∧ (∀ t ∈ Icc 0 t_f, lam t ∈ D_lam) ∧
        IntervalIntegrable (fun t ↦ A_adj (lam t)) volume 0 t_f ∧
        ∀ t ∈ Icc 0 t_f, HasDerivAt lam (-(A_adj (lam t) + (y t - y_d t))) t) := by
  rw [IsPdeAdjointSol]

@[simp, grind =]
lemma isPdeAdjointSol_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D_lam : Submodule ℝ H} {A_adj : H →ₗ[ℝ] H} {y_d : ℝ → H} {t_f : ℝ} {y lam : ℝ → H} :
    IsPdeAdjointSol D_lam A_adj y_d t_f y lam ↔
      lam t_f = 0 ∧ ContinuousOn lam (Icc 0 t_f) ∧ (∀ t ∈ Icc 0 t_f, lam t ∈ D_lam) ∧
        IntervalIntegrable (fun t ↦ A_adj (lam t)) volume 0 t_f ∧
        ∀ t ∈ Icc 0 t_f, HasDerivAt lam (-(A_adj (lam t) + (y t - y_d t))) t := by
  rw [IsPdeAdjointSol]

/-- Bounded-operator constructor for `IsPdeAdjointSol` with `D_lam = ⊤`. -/
theorem IsPdeAdjointSol.of_continuousLinearMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →L[ℝ] H) (y_d : ℝ → H)
    {t_f : ℝ} (htf : 0 ≤ t_f) {y lam : ℝ → H}
    (hlam_tf : lam t_f = 0) (hlam_cont : ContinuousOn lam (Icc 0 t_f))
    (hderiv : ∀ t ∈ Icc 0 t_f, HasDerivAt lam (-(A.adjoint (lam t) + (y t - y_d t))) t) :
    IsPdeAdjointSol ⊤ A.adjoint.toLinearMap y_d t_f y lam := by
  rw [isPdeAdjointSol_iff]
  exact ⟨hlam_tf, hlam_cont, fun _ _ ↦ trivial,
    (A.adjoint.continuous.comp_continuousOn hlam_cont).intervalIntegrable_of_Icc (μ := volume) htf,
    hderiv⟩

/-- Reduced gradient `μ • u t + B_op.adjoint (λ t)` for the continuous tracking problem. -/
noncomputable def pdeReducedGrad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {n_c : ℕ} (B_op : EuclideanSpace ℝ (Fin n_c) →L[ℝ] H)
    (μ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n_c)) (lam : ℝ → H) (t : ℝ) :
    EuclideanSpace ℝ (Fin n_c) :=
  μ • u t + B_op.adjoint (lam t)

/-- Definitional unfolding of `pdeReducedGrad`. -/
theorem pdeReducedGrad_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {n_c : ℕ} (B_op : EuclideanSpace ℝ (Fin n_c) →L[ℝ] H)
    (μ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n_c)) (lam : ℝ → H) :
    pdeReducedGrad B_op μ u lam = fun t ↦ μ • u t + B_op.adjoint (lam t) := by
  ext t; rw [pdeReducedGrad]

@[simp, grind =]
lemma pdeReducedGrad_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {n_c : ℕ} (B_op : EuclideanSpace ℝ (Fin n_c) →L[ℝ] H)
    (μ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n_c)) (lam : ℝ → H) (t : ℝ) :
    pdeReducedGrad B_op μ u lam t = μ • u t + B_op.adjoint (lam t) := by rw [pdeReducedGrad]

/-- First-order optimality system for the continuous tracking optimal control problem. -/
def IsPdeOptimalitySystem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {n_c : ℕ} (D_y D_lam : Submodule ℝ H)
    (A_op A_adj : H →ₗ[ℝ] H) (B_op : EuclideanSpace ℝ (Fin n_c) →L[ℝ] H)
    (y₀ : H) (y_d : ℝ → H) (μ t_f : ℝ)
    (y lam : ℝ → H) (u : ℝ → EuclideanSpace ℝ (Fin n_c)) : Prop :=
  IsPdeStateSol D_y A_op B_op y₀ t_f y u ∧ IsPdeAdjointSol D_lam A_adj y_d t_f y lam ∧
    ∀ t ∈ Icc 0 t_f, pdeReducedGrad B_op μ u lam t = 0

/-- Definitional unfolding of `IsPdeOptimalitySystem`. -/
theorem isPdeOptimalitySystem_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {n_c : ℕ} (D_y D_lam : Submodule ℝ H)
    (A_op A_adj : H →ₗ[ℝ] H) (B_op : EuclideanSpace ℝ (Fin n_c) →L[ℝ] H)
    (y₀ : H) (y_d : ℝ → H) (μ t_f : ℝ)
    (y lam : ℝ → H) (u : ℝ → EuclideanSpace ℝ (Fin n_c)) :
    IsPdeOptimalitySystem D_y D_lam A_op A_adj B_op y₀ y_d μ t_f y lam u =
      (IsPdeStateSol D_y A_op B_op y₀ t_f y u ∧ IsPdeAdjointSol D_lam A_adj y_d t_f y lam ∧
        ∀ t ∈ Icc 0 t_f, pdeReducedGrad B_op μ u lam t = 0) := by rw [IsPdeOptimalitySystem]

@[simp, grind =]
lemma isPdeOptimalitySystem_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {n_c : ℕ} {D_y D_lam : Submodule ℝ H}
    {A_op A_adj : H →ₗ[ℝ] H} {B_op : EuclideanSpace ℝ (Fin n_c) →L[ℝ] H}
    {y₀ : H} {y_d : ℝ → H} {μ t_f : ℝ}
    {y lam : ℝ → H} {u : ℝ → EuclideanSpace ℝ (Fin n_c)} :
    IsPdeOptimalitySystem D_y D_lam A_op A_adj B_op y₀ y_d μ t_f y lam u ↔
      IsPdeStateSol D_y A_op B_op y₀ t_f y u ∧ IsPdeAdjointSol D_lam A_adj y_d t_f y lam ∧
        ∀ t ∈ Icc 0 t_f, pdeReducedGrad B_op μ u lam t = 0 := by rw [IsPdeOptimalitySystem]

private lemma intervalIntegrable_of_memLp_two {H : Type*} [NormedAddCommGroup H]
    {t_f : ℝ} (htf : 0 ≤ t_f) {f : ℝ → H} (hf : MemLp f 2 (volume.restrict (Ioc 0 t_f))) :
    IntervalIntegrable f volume 0 t_f := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t_f)) := ⟨by simp [Real.volume_Ioc]⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htf]; exact hf.integrable one_le_two

private lemma intervalIntegrable_inner_memLp_continuousOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {t_f : ℝ} (htf : 0 ≤ t_f) {f g : ℝ → H}
    (hf : IntervalIntegrable f volume 0 t_f) (hg : ContinuousOn g (Icc 0 t_f)) :
    IntervalIntegrable (fun t ↦ inner ℝ (f t) (g t)) volume 0 t_f := by
  refine (hf.norm.continuousOn_mul ((uIcc_of_le htf).symm ▸ hg.norm)).mono_fun' ?_
    (.of_forall fun t ↦ (norm_inner_le_norm (f t) (g t)).trans_eq (mul_comm _ _))
  exact continuous_inner.comp_aestronglyMeasurable₂ hf.aestronglyMeasurable_restrict_uIoc
    ((hg.mono (uIoc_of_le htf ▸ Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc)

/-- **Continuous adjoint sensitivity identity**:
`∫ t in 0..t_f, ⟪y t - y_d t, δy t⟫ = ∫ t in 0..t_f, ⟪B_op.adjoint (lam t), δu t⟫`. -/
theorem pde_adjoint_sensitivity_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {n_c : ℕ} {D_y D_lam : Submodule ℝ H}
    {A_op A_adj : H →ₗ[ℝ] H}
    (hadj : ∀ v ∈ D_y, ∀ w ∈ D_lam, inner ℝ (A_op v) w = inner ℝ v (A_adj w))
    {B_op : EuclideanSpace ℝ (Fin n_c) →L[ℝ] H}
    {y y_d lam δy : ℝ → H} {δu : ℝ → EuclideanSpace ℝ (Fin n_c)} {t_f : ℝ}
    (htf : 0 ≤ t_f) (hy_cont : ContinuousOn y (Icc 0 t_f))
    (hyd_mem : MemLp y_d 2 (volume.restrict (Ioc 0 t_f)))
    (hδy : IsPdeStateSol D_y A_op B_op 0 t_f δy δu)
    (hlam : IsPdeAdjointSol D_lam A_adj y_d t_f y lam) :
    ∫ t in (0 : ℝ)..t_f, inner ℝ (y t - y_d t) (δy t) =
      ∫ t in (0 : ℝ)..t_f, inner ℝ (B_op.adjoint (lam t)) (δu t) := by
  obtain ⟨hδy0, hδy_cont, hδu_cont, hδy_dom, hAδy_int, hδy_deriv⟩ := isPdeStateSol_iff.mp hδy
  obtain ⟨hlam_tf, hlam_cont, hlam_dom, hAlam_int, hlam_deriv⟩ := isPdeAdjointSol_iff.mp hlam
  have hBδu_int : IntervalIntegrable (fun t ↦ B_op (δu t)) volume 0 t_f :=
    ((B_op.continuous.comp_continuousOn hδu_cont).congr (fun _ _ ↦ rfl)).intervalIntegrable_of_Icc
      (μ := volume) htf
  have hy_sub_yd_int : IntervalIntegrable (fun t ↦ y t - y_d t) volume 0 t_f :=
    (hy_cont.intervalIntegrable_of_Icc (μ := volume) htf).sub
      (intervalIntegrable_of_memLp_two htf hyd_mem)
  have hibp : ∫ t in (0 : ℝ)..t_f,
      (inner ℝ (lam t) (A_op (δy t) + B_op (δu t)) +
        inner ℝ (-(A_adj (lam t) + (y t - y_d t))) (δy t)) = 0 := by
    convert intervalIntegral.integral_inner_add_eq_sub_of_hasDerivAt_off_finset
      (F := ∅) htf hδy_cont hlam_cont (hAδy_int.add hBδu_int) (hAlam_int.add hy_sub_yd_int).neg
      (fun t ht ↦ hδy_deriv t (Ioo_subset_Icc_self ht.1))
      (fun t ht ↦ hlam_deriv t (Ioo_subset_Icc_self ht.1)) using 1
    simp [hlam_tf, hδy0]
  have hcongr : ∫ t in (0 : ℝ)..t_f,
      (inner ℝ (lam t) (A_op (δy t) + B_op (δu t)) +
        inner ℝ (-(A_adj (lam t) + (y t - y_d t))) (δy t)) =
      ∫ t in (0 : ℝ)..t_f,
        (inner ℝ (B_op.adjoint (lam t)) (δu t) - inner ℝ (y t - y_d t) (δy t)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le htf] at ht
    have hswap : inner ℝ (lam t) (A_op (δy t)) = inner ℝ (A_adj (lam t)) (δy t) := by
      rw [real_inner_comm, hadj (δy t) (hδy_dom t ht) (lam t) (hlam_dom t ht), real_inner_comm]
    rw [inner_add_right, inner_neg_left, inner_add_left, hswap,
      ← ContinuousLinearMap.adjoint_inner_left]; ring
  have hleft_int : IntervalIntegrable (fun t ↦ inner ℝ (B_op.adjoint (lam t)) (δu t))
      volume 0 t_f :=
    (((B_op.adjoint.continuous.comp_continuousOn hlam_cont).congr (fun _ _ ↦ rfl)).inner (𝕜 := ℝ)
      hδu_cont).intervalIntegrable_of_Icc (μ := volume) htf
  rw [hcongr, intervalIntegral.integral_sub hleft_int
    (intervalIntegrable_inner_memLp_continuousOn htf hy_sub_yd_int hδy_cont)] at hibp
  linarith

/-- **Exact quadratic expansion** of `continuousTrackingCost` along `(δy, δu)`. -/
theorem continuousTrackingCost_quadratic_expansion {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n_c : ℕ} {D_y D_lam : Submodule ℝ H}
    {A_op A_adj : H →ₗ[ℝ] H}
    (hadj : ∀ v ∈ D_y, ∀ w ∈ D_lam, inner ℝ (A_op v) w = inner ℝ v (A_adj w))
    {B_op : EuclideanSpace ℝ (Fin n_c) →L[ℝ] H}
    {y y_d lam δy : ℝ → H} {u δu : ℝ → EuclideanSpace ℝ (Fin n_c)} {μ t_f : ℝ}
    (htf : 0 ≤ t_f) (hy_cont : ContinuousOn y (Icc 0 t_f)) (hu_cont : ContinuousOn u (Icc 0 t_f))
    (hyd_mem : MemLp y_d 2 (volume.restrict (Ioc 0 t_f)))
    (hδy : IsPdeStateSol D_y A_op B_op 0 t_f δy δu)
    (hlam : IsPdeAdjointSol D_lam A_adj y_d t_f y lam) :
    continuousTrackingCost t_f μ (y + δy) y_d (u + δu) =
      continuousTrackingCost t_f μ y y_d u +
        (∫ t in (0 : ℝ)..t_f, inner ℝ (pdeReducedGrad B_op μ u lam t) (δu t)) +
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f, (‖δy t‖ ^ 2 + μ * ‖δu t‖ ^ 2) := by
  have hδy' := isPdeStateSol_iff.mp hδy; have hlam' := isPdeAdjointSol_iff.mp hlam
  have hint_y_yd : IntervalIntegrable (fun t ↦ ‖y t - y_d t‖ ^ 2) volume 0 t_f :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htf).mpr
      ((memLp_two_of_continuousOn_Ioc htf hy_cont).sub hyd_mem).norm.integrable_sq
  have hint_u : IntervalIntegrable (fun t ↦ μ * ‖u t‖ ^ 2) volume 0 t_f :=
    ((hu_cont.norm.pow 2).const_mul μ).intervalIntegrable_of_Icc (μ := volume) htf
  have hint_δy : IntervalIntegrable (fun t ↦ ‖δy t‖ ^ 2) volume 0 t_f :=
    (hδy'.2.1.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) htf
  have hint_δu : IntervalIntegrable (fun t ↦ μ * ‖δu t‖ ^ 2) volume 0 t_f :=
    ((hδy'.2.2.1.norm.pow 2).const_mul μ).intervalIntegrable_of_Icc (μ := volume) htf
  have hint_cross_y := intervalIntegrable_inner_memLp_continuousOn htf
    ((hy_cont.intervalIntegrable_of_Icc (μ := volume) htf).sub
      (intervalIntegrable_of_memLp_two htf hyd_mem)) hδy'.2.1
  have hint_u_du : IntervalIntegrable (fun t ↦ inner ℝ (μ • u t) (δu t)) volume 0 t_f :=
    ((hu_cont.const_smul μ).inner (𝕜 := ℝ) hδy'.2.2.1).intervalIntegrable_of_Icc (μ := volume) htf
  have hint_B_du : IntervalIntegrable (fun t ↦ inner ℝ (B_op.adjoint (lam t)) (δu t))
      volume 0 t_f :=
    (((B_op.adjoint.continuous.comp_continuousOn hlam'.2.1).congr (fun _ _ ↦ rfl)).inner (𝕜 := ℝ)
      hδy'.2.2.1).intervalIntegrable_of_Icc (μ := volume) htf
  have h_adj := pde_adjoint_sensitivity_eq hadj htf hy_cont hyd_mem hδy hlam
  have hpt : ∀ t : ℝ, ‖(y + δy) t - y_d t‖ ^ 2 + μ * ‖(u + δu) t‖ ^ 2 =
      (‖y t - y_d t‖ ^ 2 + μ * ‖u t‖ ^ 2) +
        2 * (inner ℝ (y t - y_d t) (δy t) + inner ℝ (μ • u t) (δu t)) +
        (‖δy t‖ ^ 2 + μ * ‖δu t‖ ^ 2) := fun t ↦ by
    have h1 : ‖(y + δy) t - y_d t‖ ^ 2 =
        ‖y t - y_d t‖ ^ 2 + 2 * inner ℝ (y t - y_d t) (δy t) + ‖δy t‖ ^ 2 := by
      rw [show (y + δy) t - y_d t = (y t - y_d t) + δy t by dsimp; abel, norm_add_sq_real]
    rw [h1, Pi.add_apply, norm_add_sq_real (u t) (δu t), inner_smul_left, RCLike.conj_to_real]; ring
  rw [continuousTrackingCost_apply, continuousTrackingCost_apply,
    intervalIntegral.integral_congr (fun t _ ↦ hpt t),
    intervalIntegral.integral_add ((hint_y_yd.add hint_u).add
      ((hint_cross_y.add hint_u_du).const_mul 2)) (hint_δy.add hint_δu),
    intervalIntegral.integral_add (hint_y_yd.add hint_u)
      ((hint_cross_y.add hint_u_du).const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_cross_y hint_u_du,
    h_adj, show (∫ t in (0 : ℝ)..t_f, inner ℝ (pdeReducedGrad B_op μ u lam t) (δu t)) =
      (∫ t in (0 : ℝ)..t_f, inner ℝ (μ • u t) (δu t)) +
        ∫ t in (0 : ℝ)..t_f, inner ℝ (B_op.adjoint (lam t)) (δu t) by
      rw [← intervalIntegral.integral_add hint_u_du hint_B_du]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        simp only [pdeReducedGrad_apply, inner_add_left]]
  ring

/-- **Directional derivative** of `continuousTrackingCost` at `s = 0` along `(δy, δu)`. -/
theorem hasDerivAt_continuousTrackingCost {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n_c : ℕ} {D_y D_lam : Submodule ℝ H}
    {A_op A_adj : H →ₗ[ℝ] H}
    (hadj : ∀ v ∈ D_y, ∀ w ∈ D_lam, inner ℝ (A_op v) w = inner ℝ v (A_adj w))
    {B_op : EuclideanSpace ℝ (Fin n_c) →L[ℝ] H}
    {y y_d lam δy : ℝ → H} {u δu : ℝ → EuclideanSpace ℝ (Fin n_c)} {μ t_f : ℝ}
    (htf : 0 ≤ t_f) (hy_cont : ContinuousOn y (Icc 0 t_f)) (hu_cont : ContinuousOn u (Icc 0 t_f))
    (hyd_mem : MemLp y_d 2 (volume.restrict (Ioc 0 t_f)))
    (hδy : IsPdeStateSol D_y A_op B_op 0 t_f δy δu)
    (hlam : IsPdeAdjointSol D_lam A_adj y_d t_f y lam) :
    HasDerivAt (fun s : ℝ ↦ continuousTrackingCost t_f μ (y + s • δy) y_d (u + s • δu))
      (∫ t in (0 : ℝ)..t_f, inner ℝ (pdeReducedGrad B_op μ u lam t) (δu t)) 0 := by
  let c₀ := continuousTrackingCost t_f μ y y_d u
  let c₁ := ∫ t in (0 : ℝ)..t_f, inner ℝ (pdeReducedGrad B_op μ u lam t) (δu t)
  let c₂ := (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f, (‖δy t‖ ^ 2 + μ * ‖δu t‖ ^ 2)
  have hquad : (fun s : ℝ ↦ continuousTrackingCost t_f μ (y + s • δy) y_d (u + s • δu)) =
      fun s : ℝ ↦ c₀ + s * c₁ + s ^ 2 * c₂ := by
    ext s
    have hsmul := hδy.smul s; rw [smul_zero] at hsmul
    have h1 : (∫ t in (0 : ℝ)..t_f, inner ℝ (pdeReducedGrad B_op μ u lam t) ((s • δu) t)) =
        s * c₁ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by simp only [Pi.smul_apply, inner_smul_right]
    have h2 : (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f, (‖(s • δy) t‖ ^ 2 + μ * ‖(s • δu) t‖ ^ 2) =
        s ^ 2 * c₂ := by
      have hint : ∫ t in (0 : ℝ)..t_f, (‖(s • δy) t‖ ^ 2 + μ * ‖(s • δu) t‖ ^ 2) =
          s ^ 2 * ∫ t in (0 : ℝ)..t_f, (‖δy t‖ ^ 2 + μ * ‖δu t‖ ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ ↦ by
          simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      dsimp only [c₂]; rw [hint]; ring
    rw [continuousTrackingCost_quadratic_expansion hadj htf hy_cont hu_cont hyd_mem hsmul hlam,
      h1, h2]
  rw [hquad]; exact hasDerivAt_quad_zero c₀ c₁ c₂

/-- **First-order stationarity equivalence** in Hilbert space for `0 < t_f`. -/
theorem pde_first_order_necessity_iff {n_c : ℕ} {t_f : ℝ} (htf : 0 < t_f)
    {g : ℝ → EuclideanSpace ℝ (Fin n_c)} (hg : ContinuousOn g (Icc 0 t_f)) :
    (∀ δu : ℝ → EuclideanSpace ℝ (Fin n_c), ContinuousOn δu (Icc 0 t_f) →
      ∫ t in (0 : ℝ)..t_f, inner ℝ (g t) (δu t) = 0) ↔ ∀ t ∈ Icc 0 t_f, g t = 0 := by
  refine ⟨fun h t ht ↦ ?_, fun hg0 δu _ ↦ ?_⟩
  · have hnorm : ∫ s in (0 : ℝ)..t_f, ‖g s‖ ^ 2 = 0 := by
      simpa only [real_inner_self_eq_norm_sq] using h g hg
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (zero_on_Icc_of_nonneg_integral_eq_zero htf
      (hg.norm.pow 2) (fun _ _ ↦ sq_nonneg _) hnorm t ht))
  · trans ∫ _ in (0 : ℝ)..t_f, (0 : ℝ)
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le htf.le] at ht; rw [hg0 t ht, inner_zero_left]
    · exact intervalIntegral.integral_zero

private lemma pde_grad_integral_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {n_c : ℕ} {B_op : EuclideanSpace ℝ (Fin n_c) →L[ℝ] H}
    {μ t_f : ℝ} (htf : 0 ≤ t_f) {u δu : ℝ → EuclideanSpace ℝ (Fin n_c)} {lam : ℝ → H}
    (hgrad : ∀ t ∈ Icc 0 t_f, pdeReducedGrad B_op μ u lam t = 0) :
    (∫ t in (0 : ℝ)..t_f, inner ℝ (pdeReducedGrad B_op μ u lam t) (δu t)) = 0 := by
  trans ∫ _ in (0 : ℝ)..t_f, (0 : ℝ)
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le htf] at ht; rw [hgrad t ht, inner_zero_left]
  · exact intervalIntegral.integral_zero

/-- **Global convex sufficiency** for the continuous optimal control system. -/
theorem continuousTrackingCost_le_of_isPdeOptimalitySystem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n_c : ℕ} {D_y D_lam : Submodule ℝ H}
    {A_op A_adj : H →ₗ[ℝ] H}
    (hadj : ∀ v ∈ D_y, ∀ w ∈ D_lam, inner ℝ (A_op v) w = inner ℝ v (A_adj w))
    {B_op : EuclideanSpace ℝ (Fin n_c) →L[ℝ] H}
    {y₀ : H} {y_d y lam y' : ℝ → H} {u u' : ℝ → EuclideanSpace ℝ (Fin n_c)} {μ t_f : ℝ}
    (htf : 0 ≤ t_f) (hμ : 0 ≤ μ) (hyd_mem : MemLp y_d 2 (volume.restrict (Ioc 0 t_f)))
    (hopt : IsPdeOptimalitySystem D_y D_lam A_op A_adj B_op y₀ y_d μ t_f y lam u)
    (hy' : IsPdeStateSol D_y A_op B_op y₀ t_f y' u') :
    continuousTrackingCost t_f μ y y_d u ≤ continuousTrackingCost t_f μ y' y_d u' := by
  obtain ⟨hy, hlam, hgrad⟩ := isPdeOptimalitySystem_iff.mp hopt
  have hy_st := isPdeStateSol_iff.mp hy
  have hexp := continuousTrackingCost_quadratic_expansion hadj htf (μ := μ)
    hy_st.2.1 hy_st.2.2.1 hyd_mem (hy'.sub hy) hlam
  have hgrad0 := pde_grad_integral_zero htf (δu := u' - u) hgrad
  rw [show y + (y' - y) = y' by abel, show u + (u' - u) = u' by abel, hgrad0, add_zero] at hexp
  rw [hexp]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg htf
    fun t _ ↦ add_nonneg (sq_nonneg _) (mul_nonneg hμ (sq_nonneg _))))

/-- **Strict convex optimality** for the continuous optimal control system (`0 < t_f`, `0 < μ`). -/
theorem continuousTrackingCost_lt_of_isPdeOptimalitySystem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n_c : ℕ} {D_y D_lam : Submodule ℝ H}
    {A_op A_adj : H →ₗ[ℝ] H}
    (hadj : ∀ v ∈ D_y, ∀ w ∈ D_lam, inner ℝ (A_op v) w = inner ℝ v (A_adj w))
    {B_op : EuclideanSpace ℝ (Fin n_c) →L[ℝ] H}
    {y₀ : H} {y_d y lam y' : ℝ → H} {u u' : ℝ → EuclideanSpace ℝ (Fin n_c)} {μ t_f : ℝ}
    (htf : 0 < t_f) (hμ : 0 < μ) (hyd_mem : MemLp y_d 2 (volume.restrict (Ioc 0 t_f)))
    (hopt : IsPdeOptimalitySystem D_y D_lam A_op A_adj B_op y₀ y_d μ t_f y lam u)
    (hy' : IsPdeStateSol D_y A_op B_op y₀ t_f y' u')
    (hdiff : 0 < ∫ t in (0 : ℝ)..t_f, ‖u' t - u t‖ ^ 2) :
    continuousTrackingCost t_f μ y y_d u < continuousTrackingCost t_f μ y' y_d u' := by
  obtain ⟨hy, hlam, hgrad⟩ := isPdeOptimalitySystem_iff.mp hopt
  have hy_st := isPdeStateSol_iff.mp hy
  have hδy := hy'.sub hy; have hδy_st := isPdeStateSol_iff.mp hδy
  have hexp := continuousTrackingCost_quadratic_expansion hadj htf.le (μ := μ)
    hy_st.2.1 hy_st.2.2.1 hyd_mem hδy hlam
  have hgrad0 := pde_grad_integral_zero htf.le (δu := u' - u) hgrad
  have hint_y : IntervalIntegrable (fun t ↦ ‖(y' - y) t‖ ^ 2) volume 0 t_f :=
    (hδy_st.2.1.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) htf.le
  have hint_u : IntervalIntegrable (fun t ↦ μ * ‖(u' - u) t‖ ^ 2) volume 0 t_f :=
    ((hδy_st.2.2.1.norm.pow 2).const_mul μ).intervalIntegrable_of_Icc (μ := volume) htf.le
  rw [show y + (y' - y) = y' by abel, show u + (u' - u) = u' by abel, hgrad0, add_zero,
    intervalIntegral.integral_add hint_y hint_u] at hexp
  have hpos_y : 0 ≤ ∫ t in (0 : ℝ)..t_f, ‖(y' - y) t‖ ^ 2 :=
    intervalIntegral.integral_nonneg htf.le fun t _ ↦ sq_nonneg _
  have hpos_u : 0 < ∫ t in (0 : ℝ)..t_f, μ * ‖(u' - u) t‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul]; exact mul_pos hμ hdiff
  rw [hexp]; exact lt_add_of_pos_right _ (mul_pos (by norm_num) (by linarith))

/-- **Optimal control uniqueness** for the continuous system (`0 < t_f`, `0 < μ`). -/
theorem continuousTrackingCost_eq_of_isPdeOptimalitySystem_imp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n_c : ℕ} {D_y D_lam : Submodule ℝ H}
    {A_op A_adj : H →ₗ[ℝ] H}
    (hadj : ∀ v ∈ D_y, ∀ w ∈ D_lam, inner ℝ (A_op v) w = inner ℝ v (A_adj w))
    {B_op : EuclideanSpace ℝ (Fin n_c) →L[ℝ] H}
    {y₀ : H} {y_d y lam y' : ℝ → H} {u u' : ℝ → EuclideanSpace ℝ (Fin n_c)} {μ t_f : ℝ}
    (htf : 0 < t_f) (hμ : 0 < μ) (hyd_mem : MemLp y_d 2 (volume.restrict (Ioc 0 t_f)))
    (hopt : IsPdeOptimalitySystem D_y D_lam A_op A_adj B_op y₀ y_d μ t_f y lam u)
    (hy' : IsPdeStateSol D_y A_op B_op y₀ t_f y' u')
    (heq : continuousTrackingCost t_f μ y' y_d u' = continuousTrackingCost t_f μ y y_d u) :
    ∀ t ∈ Icc 0 t_f, u' t = u t := by
  have hy_st := isPdeStateSol_iff.mp (isPdeOptimalitySystem_iff.mp hopt).1
  have hy'_st := isPdeStateSol_iff.mp hy'
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..t_f, ‖u' t - u t‖ ^ 2 :=
    intervalIntegral.integral_nonneg htf.le fun t _ ↦ sq_nonneg _
  have hzero : ∫ t in (0 : ℝ)..t_f, ‖u' t - u t‖ ^ 2 = 0 := by
    by_contra hne
    exact (continuousTrackingCost_lt_of_isPdeOptimalitySystem hadj htf hμ hyd_mem hopt hy'
      (lt_of_le_of_ne hnonneg (Ne.symm hne))).ne heq.symm
  intro t ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (zero_on_Icc_of_nonneg_integral_eq_zero htf ((hy'_st.2.2.1.sub hy_st.2.2.1).norm.pow 2)
      (fun _ _ ↦ sq_nonneg _) hzero t ht)))

/-! #### Concrete non-degenerate periodic advection witness -/

private lemma hasDerivAt_sin_two_pi (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t))
      (2 * Real.pi * Real.cos (2 * Real.pi * x)) x := by
  have h : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) x :=
    ((hasDerivAt_id' x).const_mul (2 * Real.pi)).congr_deriv (mul_one _)
  exact ((Real.hasDerivAt_sin (2 * Real.pi * x)).scomp x h).congr_deriv (by
    simp only [smul_eq_mul, mul_comm])

private lemma hasDerivAt_cos_two_pi (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (2 * Real.pi * t))
      (-(2 * Real.pi * Real.sin (2 * Real.pi * x))) x := by
  have h : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) x :=
    ((hasDerivAt_id' x).const_mul (2 * Real.pi)).congr_deriv (mul_one _)
  exact ((Real.hasDerivAt_cos (2 * Real.pi * x)).scomp x h).congr_deriv (by
    simp only [smul_eq_mul, mul_neg, mul_comm])

private noncomputable def trigSinLp : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  (memLp_continuousOn_Icc (fun x ↦ Real.sin (2 * Real.pi * x))
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).toLp
    (fun x ↦ Real.sin (2 * Real.pi * x))

private noncomputable def trigCosLp : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  (memLp_continuousOn_Icc (fun x ↦ Real.cos (2 * Real.pi * x))
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).toLp
    (fun x ↦ Real.cos (2 * Real.pi * x))

private lemma trigLp_ne_zero {f : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))}
    {φ : ℝ → ℝ} (hae : (f : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] φ)
    (hcont : ContinuousOn φ (Icc 0 1)) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 1) (hφ : φ x₀ ≠ 0) :
    f ≠ 0 := by
  intro h0
  have hae0 : φ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := hae.symm.trans (h0 ▸ Lp.coeFn_zero ℝ 2 _)
  obtain ⟨c, d, hcd, hsub, hpos⟩ :=
    subinterval_pos_of_continuousOn_ne hx₀ hcont.abs (abs_pos.mpr hφ)
  have hnull : (volume.restrict (Icc (0 : ℝ) 1)) (Ioo c d) = 0 :=
    measure_mono_null (s := Ioo c d) (t := {y | φ y ≠ 0})
      (fun y hy hy0 ↦ (hpos y hy).ne' (by simp [hy0])) (ae_iff.mp hae0)
  rw [Measure.restrict_apply measurableSet_Ioo,
    inter_eq_self_of_subset_left (hsub.trans Ioo_subset_Icc_self)] at hnull
  exact ((Measure.measure_Ioo_pos volume).mpr hcd).ne' hnull

private lemma inner_trigSinLp_trigCosLp : inner ℝ trigSinLp trigCosLp = 0 := by
  rw [L2.inner_def]
  have h1 : ∫ x in Icc (0 : ℝ) 1, ⟪trigSinLp x, trigCosLp x⟫ =
      ∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_continuousOn_Icc (fun x ↦ Real.sin (2 * Real.pi * x))
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn),
      MemLp.coeFn_toLp (memLp_continuousOn_Icc (fun x ↦ Real.cos (2 * Real.pi * x))
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)]
      with x hx1 hx2
    rw [show (trigSinLp : ℝ → ℝ) x = Real.sin (2 * Real.pi * x) from hx1,
      show (trigCosLp : ℝ → ℝ) x = Real.cos (2 * Real.pi * x) from hx2,
      RCLike.inner_apply, conj_trivial, mul_comm]
  rw [h1]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.sin (2 * Real.pi * t) ^ 2 / (4 * Real.pi))
        (Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x)) x := fun x _ ↦ by
    convert ((hasDerivAt_sin_two_pi x).pow 2).div_const (4 * Real.pi) using 1
    field_simp [Real.pi_ne_zero]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1)]
  simp [Real.sin_two_pi]

private lemma pdeAdvection_trig_eq (v : ℝ) {f g : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))}
    (hf : f ∈ pdePeriodicC1Domain 1) {φ φ' ψ : ℝ → ℝ}
    (hfae : (f : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] φ)
    (hfd : ∀ x ∈ Icc 0 1, HasDerivAt φ (φ' x) x) (hfc : ContinuousOn φ' (Icc 0 1))
    (hgae : (g : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] ψ)
    {c : ℝ} (hc : ∀ x, -v * φ' x = c * ψ x) : pdeAdvectionOp v 1 f = c • g := by
  apply Lp.ext
  filter_upwards [coeFn_pdeAdvectionOp v 1 hf hfae hfd hfc, Lp.coeFn_smul c g, hgae]
    with x hx1 hx2 hx3
  rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3, hc x]

/-- Concrete non-degenerate continuous optimality witness for `-∂_x` on `L^2([0, 1])`. -/
theorem exists_nontrivial_pdeAdvection_optimality_witness :
    ∃ (B_op : EuclideanSpace ℝ (Fin 2) →L[ℝ] Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)))
      (y₀ : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)))
      (y_d y lam : ℝ → Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)))
      (u : ℝ → EuclideanSpace ℝ (Fin 2)),
      y₀ ≠ 0 ∧ pdeAdvectionOp 1 1 y₀ ≠ 0 ∧ u 0 ≠ 0 ∧ lam 0 ≠ 0 ∧
      IsPdeOptimalitySystem (pdePeriodicC1Domain 1) (pdePeriodicC1Domain 1)
        (pdeAdvectionOp 1 1) (pdeAdvectionAdj 1 1) B_op y₀ y_d 1 1 y lam u := by
  let shapes : Fin 2 → Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    fun i ↦ if i.val = 0 then trigSinLp else trigCosLp
  let B_op := shapeControlOp shapes
  let α : ℝ := ‖trigSinLp‖ ^ 2; let β : ℝ := ‖trigCosLp‖ ^ 2
  have hsin_coe : (trigSinLp : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun x ↦ Real.sin (2 * Real.pi * x) := MemLp.coeFn_toLp _
  have hcos_coe : (trigCosLp : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun x ↦ Real.cos (2 * Real.pi * x) := MemLp.coeFn_toLp _
  have hcos_cont : ContinuousOn (fun x ↦ 2 * Real.pi * Real.cos (2 * Real.pi * x)) (Icc 0 1) :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).continuousOn
  have hsin_cont : ContinuousOn (fun x ↦ -(2 * Real.pi * Real.sin (2 * Real.pi * x))) (Icc 0 1) :=
    (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).neg.continuousOn
  have hsin_dom : trigSinLp ∈ pdePeriodicC1Domain 1 :=
    ⟨_, _, hsin_coe, by simp [Real.sin_two_pi], fun x _ ↦ hasDerivAt_sin_two_pi x, hcos_cont⟩
  have hcos_dom : trigCosLp ∈ pdePeriodicC1Domain 1 :=
    ⟨_, _, hcos_coe, by simp [Real.cos_two_pi], fun x _ ↦ hasDerivAt_cos_two_pi x, hsin_cont⟩
  have hsin_ne : trigSinLp ≠ 0 := trigLp_ne_zero hsin_coe
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
    (x₀ := 1 / 4) (by norm_num) (by
      rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      exact one_ne_zero)
  have hcos_ne : trigCosLp ≠ 0 := trigLp_ne_zero hcos_coe
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
    (x₀ := 1 / 2) (by norm_num) (by
      rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]; norm_num)
  have hα_pos : 0 < α := sq_pos_of_pos (norm_pos_iff.mpr hsin_ne)
  have hβ_pos : 0 < β := sq_pos_of_pos (norm_pos_iff.mpr hcos_ne)
  have hop_sin : pdeAdvectionOp 1 1 trigSinLp = (-(2 * Real.pi)) • trigCosLp :=
    pdeAdvection_trig_eq 1 hsin_dom hsin_coe (fun x _ ↦ hasDerivAt_sin_two_pi x) hcos_cont
      hcos_coe (fun x ↦ by ring)
  have hadj_sin : pdeAdvectionAdj 1 1 trigSinLp = (2 * Real.pi) • trigCosLp :=
    pdeAdvection_trig_eq (-1) hsin_dom hsin_coe (fun x _ ↦ hasDerivAt_sin_two_pi x) hcos_cont
      hcos_coe (fun x ↦ by ring)
  have hadj_cos : pdeAdvectionAdj 1 1 trigCosLp = (-(2 * Real.pi)) • trigSinLp :=
    pdeAdvection_trig_eq (-1) hcos_dom hcos_coe (fun x _ ↦ hasDerivAt_cos_two_pi x) hsin_cont
      hsin_coe (fun x ↦ by ring)
  let y : ℝ → Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) := fun t ↦ (1 - t) ^ 2 • trigSinLp
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[-2 * (1 - t), 2 * Real.pi * (1 - t) ^ 2]
  let lam : ℝ → Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    fun t ↦ (2 * (1 - t) / α) • trigSinLp + (-(2 * Real.pi * (1 - t) ^ 2 / β)) • trigCosLp
  let lam' : ℝ → Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    fun t ↦ (-(2 / α)) • trigSinLp + (4 * Real.pi * (1 - t) / β) • trigCosLp
  let y_d : ℝ → Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    fun t ↦ y t + pdeAdvectionAdj 1 1 (lam t) + lam' t
  refine ⟨B_op, trigSinLp, y_d, y, lam, u, hsin_ne, ?_, ?_, ?_, ?_⟩
  · rw [hop_sin]
    exact smul_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)) hcos_ne
  · intro hu0; have h0 := congr_fun (congr_arg WithLp.ofLp hu0) 0; simp [u] at h0
  · intro hlam0
    have h0 : inner ℝ trigSinLp (lam 0) = 0 := by rw [hlam0, inner_zero_right]
    have hcalc : inner ℝ trigSinLp (lam 0) = 2 := by
      simp only [lam, sub_zero, one_pow, mul_one, inner_add_right, inner_smul_right,
        inner_trigSinLp_trigCosLp, mul_zero, add_zero, real_inner_self_eq_norm_sq]
      change 2 / α * α = 2; field_simp [hα_pos.ne']
    linarith
  · rw [isPdeOptimalitySystem_iff, isPdeStateSol_iff, isPdeAdjointSol_iff]
    refine ⟨⟨by simp [y],
        (((continuous_const.sub continuous_id).pow 2).smul continuous_const).continuousOn,
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_const.mul (continuous_const.sub continuous_id)
          · exact continuous_const.mul ((continuous_const.sub continuous_id).pow 2))).continuousOn,
        fun _ _ ↦ (pdePeriodicC1Domain 1).smul_mem _ hsin_dom, ?_, ?_⟩,
      ⟨by simp [lam],
        (((continuous_const.mul (continuous_const.sub continuous_id)).div_const α).smul
          continuous_const).add
          ((((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).div_const
            β).neg).smul continuous_const) |>.continuousOn,
        fun _ _ ↦ (pdePeriodicC1Domain 1).add_mem
          ((pdePeriodicC1Domain 1).smul_mem _ hsin_dom)
          ((pdePeriodicC1Domain 1).smul_mem _ hcos_dom), ?_, ?_⟩, ?_⟩
    · rw [show (fun t ↦ pdeAdvectionOp 1 1 (y t)) =
          fun t ↦ (-2 * Real.pi * (1 - t) ^ 2) • trigCosLp by
        funext t; simp only [y, map_smul, hop_sin, smul_smul]; congr 1; ring]
      exact (((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).smul
        continuous_const).continuousOn).intervalIntegrable_of_Icc zero_le_one
    · intro t _
      have hd_poly : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (-2 * (1 - t)) t := by
        have h := ((hasDerivAt_id' t).const_sub 1).pow 2; convert h using 1; ring
      convert hd_poly.smul_const trigSinLp using 1
      simp only [y, B_op, shapeControlOp_apply, map_smul, hop_sin, Fin.sum_univ_two, u, shapes]
      norm_num; module
    · rw [show (fun t ↦ pdeAdvectionAdj 1 1 (lam t)) =
          fun t ↦ (2 * (1 - t) / α) • ((2 * Real.pi) • trigCosLp) +
            (-(2 * Real.pi * (1 - t) ^ 2 / β)) • (-(2 * Real.pi)) • trigSinLp by
        funext t; simp only [lam, map_add, map_smul, hadj_sin, hadj_cos]]
      exact ((((continuous_const.mul (continuous_const.sub continuous_id)).div_const α).smul
        continuous_const).add
          ((((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).div_const
            β).neg).smul continuous_const)).continuousOn.intervalIntegrable_of_Icc zero_le_one
    · intro t _
      have hd1 : HasDerivAt (fun s : ℝ ↦ 2 * (1 - s) / α) (-(2 / α)) t := by
        have h := (((hasDerivAt_id' t).const_sub 1).const_mul 2).div_const α
        convert h using 1; ring
      have hd2 : HasDerivAt (fun s : ℝ ↦ -(2 * Real.pi * (1 - s) ^ 2 / β))
          (4 * Real.pi * (1 - t) / β) t := by
        have h := (((((hasDerivAt_id' t).const_sub 1).pow 2).const_mul
          (2 * Real.pi)).div_const β).neg
        convert h using 1; ring
      convert (hd1.smul_const trigSinLp).add (hd2.smul_const trigCosLp) using 1
      simp only [y_d, lam']; abel
    · intro t _; ext k
      rw [pdeReducedGrad_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul,
        adjoint_shapeControlOp_apply]
      fin_cases k
      · simp only [shapes, lam, inner_add_right, inner_smul_right, u]; norm_num
        rw [inner_trigSinLp_trigCosLp]
        change -(2 * (1 - t)) + (2 * (1 - t) / α * α + -(2 * Real.pi * (1 - t) ^ 2 / β * 0)) = 0
        field_simp [hα_pos.ne']; ring
      · simp only [shapes, lam, inner_add_right, inner_smul_right, u]; norm_num
        rw [real_inner_comm trigSinLp trigCosLp, inner_trigSinLp_trigCosLp]
        change 2 * Real.pi * (1 - t) ^ 2 +
          (2 * (1 - t) / α * 0 + -(2 * Real.pi * (1 - t) ^ 2 / β * β)) = 0
        field_simp [hβ_pos.ne']; ring

end ContinuousTrackingControl

end Papers.arxiv_2412_18950

end
