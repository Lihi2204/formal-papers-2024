module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaorong Sun, Jun Zheng, Guchuan Zhu,
   "Finite-time input-to-state stability for infinite-dimensional systems", arXiv:2408.10378
   (v1), https://arxiv.org/abs/2408.10378. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10378.Interpolation
public import Papers.arxiv_2408_10378.ParabolicWellPosedness
public import Papers.arxiv_2408_10378.SemilinearWellPosedness

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# FTISS and Settling-Time Assessment for Sublinear Parabolic PDEs (`Theorem 3` & `Remark 3`)

Formalizes Section 3.2 and Section 3.3 of Sun, Zheng, and Zhu (`arXiv:2408.10378v1`) under standard
Lean axioms, combining the $W^{1,2}_{[0]}(0, 1)$ interpolation inequality (`Corollary 1` in
`Interpolation`), the mixed Dirichlet–Neumann Laplacian semigroup (`Lemma 1` in `MixedLaplacian`),
well-posedness of the sublinear parabolic PDE (`Proposition 1` in `ParabolicWellPosedness`), and the
abstract Hilbert-space semilinear FTISS theorem (`Theorem 2` and `Remark 1` in `SemilinearFTISS` and
`SemilinearWellPosedness`):

1. **Domain-to-interpolation bridge & structural dissipativity (`\eqref{t1}`–`\eqref{epsilon}`)**:
   every `w ∈ D(A)` lifts into `w1pLeftZeroSubmodule 2`, and for every `k > 0`, `r ∈ (0, 1)`, and
   `ε ∈ (0, 1 / (2 √k))`, `(mixedLaplacianSemigroup, id, parabolicNonlinearity k r)` satisfies
   `\eqref{ro}` (`IsSemilinearStructuralBound`) with `b = 16 k ε / (3 + r)`, `c = 2`,
   `τ = (3 + r) / 2`, and `ζ = id`.
2. **Theorem 3 (`\label{prop}`)**: `V(w) = ‖w‖_{L^2(0, 1)}^2` is an FTISS Lyapunov functional for
   `parabolicControlFlow k r hk hr`, and system `\eqref{sys}` / `\eqref{sys'}` is FTISS in the
   spatial $L^2(0, 1)$ norm (both at the `ControlFlow` level and trajectory-wise).
3. **Remark 3 (`\label{Rem-2}`, `\eqref{12}`)**: in the absence of disturbances (`‖f‖ = 0`), every
   mild trajectory reaches `0` in finite time at most
   `T_* ≤ (3 + r) / (2 √k (1 - r)) * ‖w₀‖_{L^2(0, 1)} ^ ((1 - r) / 2)`.
4. **Section 3.3 simulation non-vacuity (`\label{Simulation}`)**: instantiates the concrete
   benchmark parameters `r = 3 / 5` (`0.6`), `k = 2`, non-zero initial profile
   `w₀(y) = A₁ √(y + 1/2) sin(3 π y + π / 2)` (`A₁ = 5`), and non-zero distributed disturbance
   `f(y, t) = A₂ sin(y + 12 t + 6)` (`A₂ = 20`) on `L2UnitInterval`, verifying joint
   satisfiability of all hypotheses of Proposition 1, Theorem 3, and Remark 3.

## Main declarations

* `Papers.«arxiv-2408.10378».w22LowerOrderL_mixedLaplacianLift_mem_w1pLeftZeroSubmodule`: Sobolev
  bridge `D(A) → W^{1,2}_{[0]}(0, 1)`.
* `Papers.«arxiv-2408.10378».parabolic_isSemilinearStructuralBound`: verification of `\eqref{ro}`
  for `\eqref{sys'}` whenever `0 < ε < 1 / (2 √k)` (`\eqref{epsilon}`).
* `Papers.«arxiv-2408.10378».parabolicControlFlow_isFTISS` and
  `Papers.«arxiv-2408.10378».parabolicMildSolution_ftiss_bound`: Theorem 3 (`\label{prop}`).
* `Papers.«arxiv-2408.10378».parabolicControlFlow_settlingTime_le` and
  `Papers.«arxiv-2408.10378».parabolicMildSolution_settlingTime_le`: Remark 3 (`\label{Rem-2}`,
  `\eqref{12}`).
* `Papers.«arxiv-2408.10378».simulationInitProfile`,
  `Papers.«arxiv-2408.10378».simulationDisturbanceBCF`, and
  `Papers.«arxiv-2408.10378».simulationSection33_nonvacuity`: Section 3.3 concrete witness.

## Source correspondence

Reference: `ftiss.tex`, Section 3.2–3.3 (lines 1184–1539).

* **Theorem 3** (`\label{prop}`, `\eqref{t1}`–`\eqref{epsilon}`, lines 1186–1188, 1393–1465):
  `parabolic_isSemilinearStructuralBound`, `parabolicControlFlow_isFTISS`,
  `parabolicMildSolution_ftiss_bound`.
* **Remark 3** (`\label{Rem-2}`, `\eqref{12}`, lines 1466–1474):
  `parabolicControlFlow_settlingTime_le`, `parabolicMildSolution_settlingTime_le`.
* **Section 3.3** (`\label{Simulation}`, lines 1475–1539): `simulationInitProfile`,
  `simulationDisturbanceBCF`, `simulationSection33_nonvacuity`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal InnerProductSpace BoundedContinuousFunction

namespace Papers.arxiv_2408_10378

/-! ### 1. Bridge from `mixedLaplacian.domain` to $W^{1,2}_{[0]}(0, 1)$ & Structural Bound -/

/-- Every `w ∈ D(A)` lifts via `w22LowerOrderL ∘ mixedLaplacianLift` into the left-zero Sobolev
space `w1pLeftZeroSubmodule 2` ($W^{1,2}_{[0]}(0, 1)$). -/
theorem w22LowerOrderL_mixedLaplacianLift_mem_w1pLeftZeroSubmodule
    (w : mixedLaplacian.domain) :
    w22LowerOrderL (mixedLaplacianLift w) ∈ w1pLeftZeroSubmodule 2 := by
  rw [mem_w1pLeftZeroSubmodule_iff, leftTraceL_def, ContinuousLinearMap.comp_apply]
  exact leftTrace_w22LowerOrderL_mixedLaplacianLift w

/-- Energy-interpolation inequality on `mixedLaplacian.domain`: for `w ∈ D(A)`, `0 < k`,
`r ∈ (0, 1)`, and `0 < ε`,
`-2 k ∫_{(0,1)} |w|^{1+r} ≤ -(16 k ε / (3 + r)) ‖w‖^{(3+r)/2} + 8 k ε² ‖w_y‖²`. -/
theorem neg_two_mul_integral_rpow_le_on_mixedLaplacian_domain
    (w : mixedLaplacian.domain) {k r ε : ℝ} (hk : 0 < k) (hr : r ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    -2 * k * (∫ y in Ioo (0 : ℝ) 1, |(w : L2UnitInterval) y| ^ (1 + r)) ≤
      -(16 * k * ε / (3 + r)) * ‖(w : L2UnitInterval)‖ ^ ((3 + r) / 2) +
        8 * k * ε ^ 2 * ‖TauCeti.W1p.gradient (w22LowerOrderL (mixedLaplacianLift w))‖ ^ 2 := by
  let v : TauCeti.W1p volume unitIntervalOpen 2 := w22LowerOrderL (mixedLaplacianLift w)
  have hv_mem : v ∈ w1pLeftZeroSubmodule 2 :=
    w22LowerOrderL_mixedLaplacianLift_mem_w1pLeftZeroSubmodule w
  have hv_val : TauCeti.W1p.value v = (w : L2UnitInterval) := by
    dsimp only [v]
    rw [value_w22LowerOrderL, value_mixedLaplacianLift]
  have hinterp := norm_value_rpow_le_gradient_sq_add_setIntegral hv_mem hr.1 hr.2 hε
  rw [hv_val] at hinterp
  have h3r_pos : 0 < 3 + r := by linarith [hr.1]
  have hfac_pos : 0 < 16 * k * ε / (3 + r) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hinterp hfac_pos.le
  have h_alg1 : (16 * k * ε / (3 + r)) * ((3 + r) * ε / 2) = 8 * k * ε ^ 2 := by
    field_simp [h3r_pos.ne']
    ring
  have h_alg2 : (16 * k * ε / (3 + r)) * ((3 + r) / (8 * ε)) = 2 * k := by
    field_simp [h3r_pos.ne', hε.ne']
    ring
  set I_w := ∫ y in Ioo (0 : ℝ) 1, |(w : L2UnitInterval) y| ^ (1 + r)
  set G_w := ‖TauCeti.W1p.gradient v‖ ^ 2
  set N_w := ‖(w : L2UnitInterval)‖ ^ ((3 + r) / 2)
  have hexpand : (16 * k * ε / (3 + r)) * ((3 + r) * ε / 2 * G_w + (3 + r) / (8 * ε) * I_w) =
      8 * k * ε ^ 2 * G_w + 2 * k * I_w := by
    calc (16 * k * ε / (3 + r)) * ((3 + r) * ε / 2 * G_w + (3 + r) / (8 * ε) * I_w)
        = ((16 * k * ε / (3 + r)) * ((3 + r) * ε / 2)) * G_w +
            ((16 * k * ε / (3 + r)) * ((3 + r) / (8 * ε))) * I_w := by ring
      _ = 8 * k * ε ^ 2 * G_w + 2 * k * I_w := by rw [h_alg1, h_alg2]
  rw [hexpand] at hmul
  linarith

/-- **Parabolic structural dissipativity**: for `0 < k`, `r ∈ (0, 1)`, and
`ε ∈ (0, 1 / (2 √k))`, `(mixedLaplacianSemigroup, id, parabolicNonlinearity k r)` satisfies
`IsSemilinearStructuralBound` with `P = id`, `ζ = id`, `b = 16 k ε / (3 + r)`, `c = 2`, and
`τ = (3 + r) / 2`. -/
theorem parabolic_isSemilinearStructuralBound
    {Uc : Type*} [NormedAddCommGroup Uc] [FunLike Uc ℝ≥0 L2UnitInterval]
    (h_eval : ∀ (f : Uc) (t : ℝ≥0), ‖f t‖ ≤ ‖f‖)
    {k r ε : ℝ} (hk : 0 < k) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hε : ε ∈ Ioo (0 : ℝ) (1 / (2 * Real.sqrt k))) :
    IsSemilinearStructuralBound (Uc := Uc) mixedLaplacianSemigroup
      (ContinuousLinearMap.id ℝ L2UnitInterval) (parabolicNonlinearity k r)
      id (16 * k * ε / (3 + r)) 2 ((3 + r) / 2) := by
  have h3r_pos : 0 < 3 + r := by linarith [hr.1]
  have hb_pos : 0 < 16 * k * ε / (3 + r) := by positivity [hε.1]
  have hτ_mem : (3 + r) / 2 ∈ Ioo (1 : ℝ) 2 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  rw [isSemilinearStructuralBound_iff]
  refine ⟨ODE.isClassK_id, hb_pos, zero_lt_two, hτ_mem, fun t _ x hx f ↦ ?_⟩
  have hx_dom : x ∈ mixedLaplacian.domain := by
    rwa [← mixedLaplacianSemigroup_generator, mixedLaplacianSemigroup.generator_domain]
  let w : mixedLaplacian.domain := ⟨x, hx_dom⟩
  have hgen_eq : mixedLaplacianSemigroup.generator
      ⟨x, mixedLaplacianSemigroup.generator_domain.symm ▸ hx⟩ = mixedLaplacian w := by
    have h_eq : ∀ {A B : L2UnitInterval →ₗ.[ℝ] L2UnitInterval} (h : A = B) (ha : x ∈ A.domain)
        (hb : x ∈ B.domain), A ⟨x, ha⟩ = B ⟨x, hb⟩ := fun h _ _ ↦ by cases h; rfl
    exact h_eq mixedLaplacianSemigroup_generator _ hx_dom
  -- `\eqref{t1}`: `2 ⟨A w, w⟩ = -2 ‖w_y‖²`
  have ht1 : 2 * ⟪ContinuousLinearMap.id ℝ L2UnitInterval
      (mixedLaplacianSemigroup.generator
        ⟨x, mixedLaplacianSemigroup.generator_domain.symm ▸ hx⟩), x⟫_ℝ =
      -2 * ‖TauCeti.W1p.gradient (w22LowerOrderL (mixedLaplacianLift w))‖ ^ 2 := by
    rw [ContinuousLinearMap.id_apply, hgen_eq]
    exact two_mul_inner_mixedLaplacian_self w
  -- `\eqref{t2}`: `2 ⟨-k |w|^{r-1} w + f(t), w⟩ ≤ -2 k ∫ |w|^{1+r} + 2 ‖f‖ ‖w‖`
  have ht2 : 2 * ⟪parabolicNonlinearity k r t x (f t.toNNReal),
      ContinuousLinearMap.id ℝ L2UnitInterval x⟫_ℝ ≤
      -2 * k * (∫ y in Ioo (0 : ℝ) 1, |x y| ^ (1 + r)) + 2 * ‖x‖ * ‖f‖ := by
    rw [ContinuousLinearMap.id_apply, parabolicNonlinearity_apply, inner_add_left,
      inner_neg_left, inner_smul_left, RCLike.conj_to_real, inner_sublinearNemytskii_self hr x]
    have hfx : ⟪f t.toNNReal, x⟫_ℝ ≤ ‖x‖ * ‖f‖ := by
      calc ⟪f t.toNNReal, x⟫_ℝ ≤ ‖f t.toNNReal‖ * ‖x‖ := real_inner_le_norm (f t.toNNReal) x
        _ ≤ ‖f‖ * ‖x‖ := mul_le_mul_of_nonneg_right (h_eval f t.toNNReal) (norm_nonneg x)
        _ = ‖x‖ * ‖f‖ := mul_comm _ _
    linarith
  -- `\eqref{t3}` from Corollary 1
  have ht3 := neg_two_mul_integral_rpow_le_on_mixedLaplacian_domain w hk hr hε.1
  -- `\eqref{epsilon}`: `0 < ε < 1 / (2 √k)` implies `-2 + 8 k ε² ≤ 0`
  have hk_sqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have h_two_sqrt : 2 * Real.sqrt k * ε < 1 := by
    have := (lt_div_iff₀' (mul_pos zero_lt_two hk_sqrt_pos)).mp hε.2
    linarith
  have h_sq_lt : (2 * Real.sqrt k * ε) ^ 2 < 1 ^ 2 :=
    sq_lt_sq.mpr (by
      rw [abs_of_pos (mul_pos (mul_pos zero_lt_two hk_sqrt_pos) hε.1), abs_one]
      exact h_two_sqrt)
  have h_eps_coeff : -2 + 8 * k * ε ^ 2 < 0 := by
    have hexp : (2 * Real.sqrt k * ε) ^ 2 = 4 * Real.sqrt k ^ 2 * ε ^ 2 := by ring
    rw [hexp, Real.sq_sqrt hk.le] at h_sq_lt
    linarith
  have hgrad_nonpos : (-2 + 8 * k * ε ^ 2) *
      ‖TauCeti.W1p.gradient (w22LowerOrderL (mixedLaplacianLift w))‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg h_eps_coeff.le (sq_nonneg _)
  rw [ht1]
  change -2 * ‖TauCeti.W1p.gradient (w22LowerOrderL (mixedLaplacianLift w))‖ ^ 2 +
      2 * ⟪parabolicNonlinearity k r t x (f t.toNNReal),
        ContinuousLinearMap.id ℝ L2UnitInterval x⟫_ℝ ≤
      -(16 * k * ε / (3 + r)) * ‖x‖ ^ ((3 + r) / 2) + 2 * ‖x‖ * ‖f‖
  change -2 * k * (∫ y in Ioo (0 : ℝ) 1, |x y| ^ (1 + r)) ≤
      -(16 * k * ε / (3 + r)) * ‖x‖ ^ ((3 + r) / 2) +
        8 * k * ε ^ 2 * ‖TauCeti.W1p.gradient (w22LowerOrderL (mixedLaplacianLift w))‖ ^ 2 at ht3
  linarith

/-! ### 2. Theorem 3 (`\label{prop}`) and Remark 3 (`\label{Rem-2}`, `\eqref{12}`) -/

private theorem nontrivial_l2UnitInterval : Nontrivial L2UnitInterval := by
  obtain ⟨w, hw, _, _⟩ := exists_ne_zero_mixedLaplacian_inner_neg
  exact ⟨⟨(w : L2UnitInterval), 0, hw⟩⟩

private theorem norm_id_l2UnitInterval :
    ‖ContinuousLinearMap.id ℝ L2UnitInterval‖ = 1 := by
  have : Nontrivial L2UnitInterval := nontrivial_l2UnitInterval
  exact ContinuousLinearMap.norm_id

/-- **Parabolic FTISS**: for every `k > 0` and `r ∈ (0, 1)`, `V(w) = ‖w‖_{L^2(0, 1)}^2` is an
FTISS Lyapunov functional for `parabolicControlFlow k r hk hr`, and the sublinear parabolic PDE
system is FTISS in the spatial $L^2(0, 1)$ norm with respect to distributed in-domain disturbances
`f ∈ BC(ℝ≥0; L^2(0, 1))`. -/
theorem parabolicControlFlow_isFTISS {k r : ℝ} (hk : 0 < k) (hr : r ∈ Ioo (0 : ℝ) 1) :
    IsFTISSLyapunovFunctional (parabolicControlFlow k r hk hr) (fun w ↦ ‖w‖ ^ 2) ∧
      (parabolicControlFlow k r hk hr).IsFTISS := by
  let ε : ℝ := 1 / (4 * Real.sqrt k)
  have hk_sqrt : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have hε_mem : ε ∈ Ioo (0 : ℝ) (1 / (2 * Real.sqrt k)) := by
    refine ⟨by positivity, ?_⟩
    dsimp only [ε]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hro := parabolic_isSemilinearStructuralBound (Uc := ℝ≥0 →ᵇ L2UnitInterval)
    (fun f t ↦ BoundedContinuousFunction.norm_coe_le_norm f t) hk hr hε_mem
  have hΞ_cont : ContinuousOn (fun p : ℝ × L2UnitInterval × L2UnitInterval ↦
      parabolicNonlinearity k r p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ univ) :=
    (continuous_parabolicNonlinearity k hr).continuousOn
  have hth2 := theorem2_isFTISS_of_structuralBound mixedLaplacianSemigroup
    (isCoerciveOperatorWith_id_one (X := L2UnitInterval))
    (isPositiveOperator_id (X := L2UnitInterval))
    hro hΞ_cont (isMildFlow_parabolicControlFlow hk hr) (fun f ↦ f.continuous)
  have hV_eq : (fun w : L2UnitInterval ↦ ⟪ContinuousLinearMap.id ℝ L2UnitInterval w, w⟫_ℝ) =
      fun w ↦ ‖w‖ ^ 2 := by
    ext w
    rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  rwa [hV_eq] at hth2

/-- **Trajectory-level parabolic FTISS**: there exist `β ∈ GKL` and `γ ∈ K` such that every mild
solution `w` of the sublinear parabolic PDE on `[0, ∞)` driven by `f : ℝ≥0 →ᵇ L2UnitInterval`
satisfies `‖w t‖ ≤ β ‖w₀‖ t + γ ‖f‖` for all `t ≥ 0`. -/
theorem parabolicMildSolution_ftiss_bound {k r : ℝ} (hk : 0 < k) (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ), IsClassGKL β ∧ ODE.IsClassK γ ∧
      ∀ (w₀ : L2UnitInterval) (f : ℝ≥0 →ᵇ L2UnitInterval) {w : ℝ → L2UnitInterval},
        IsSemilinearMildSolution mixedLaplacianSemigroup
          (fun s u ↦ parabolicNonlinearity k r s u (f s.toNNReal)) w₀ w →
          ∀ {t : ℝ}, 0 ≤ t → ‖w t‖ ≤ β ‖w₀‖ t + γ ‖f‖ := by
  let ε : ℝ := 1 / (4 * Real.sqrt k)
  have hk_sqrt : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have hε_mem : ε ∈ Ioo (0 : ℝ) (1 / (2 * Real.sqrt k)) :=
    ⟨by positivity, one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
  have hro := parabolic_isSemilinearStructuralBound (Uc := ℝ≥0 →ᵇ L2UnitInterval)
    (fun f t ↦ BoundedContinuousFunction.norm_coe_le_norm f t) hk hr hε_mem
  have hΞ_cont : ContinuousOn (fun p : ℝ × L2UnitInterval × L2UnitInterval ↦
      parabolicNonlinearity k r p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ univ) :=
    (continuous_parabolicNonlinearity k hr).continuousOn
  obtain ⟨β, γ, hβ, hγ, hbd⟩ := theorem2_mildSolution_ftiss_bound mixedLaplacianSemigroup
    (isCoerciveOperatorWith_id_one (X := L2UnitInterval))
    (isPositiveOperator_id (X := L2UnitInterval)) hro hΞ_cont
  exact ⟨β, γ, hβ, hγ, fun w₀ f _ hw _ ht ↦ hbd w₀ f f.continuous hw ht⟩

/-- **Disturbance-free parabolic settling-time bound**: in the absence of disturbances (`‖f‖ = 0`),
the settling time of `parabolicControlFlow k r hk hr` satisfies
`T_* ≤ (3 + r) / (2 √k (1 - r)) * ‖w₀‖_{L^2(0, 1)} ^ ((1 - r) / 2)`, i.e., for every `t : ℝ≥0`
at least that bound, `(parabolicControlFlow k r hk hr).phi t w₀ f = 0`. -/
theorem parabolicControlFlow_settlingTime_le {k r : ℝ} (hk : 0 < k) (hr : r ∈ Ioo (0 : ℝ) 1)
    (w₀ : L2UnitInterval) {f : ℝ≥0 →ᵇ L2UnitInterval} (hf : ‖f‖ = 0)
    {t : ℝ≥0}
    (ht : (3 + r) / (2 * Real.sqrt k * (1 - r)) * ‖w₀‖ ^ ((1 - r) / 2) ≤ (t : ℝ)) :
    (parabolicControlFlow k r hk hr).phi t w₀ f = 0 := by
  let Tstar : ℝ := (3 + r) / (2 * Real.sqrt k * (1 - r)) * ‖w₀‖ ^ ((1 - r) / 2)
  have hk_sqrt : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
  have h3r : 0 < 3 + r := by linarith [hr.1]
  have hΞ_cont : ContinuousOn (fun p : ℝ × L2UnitInterval × L2UnitInterval ↦
      parabolicNonlinearity k r p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ univ) :=
    (continuous_parabolicNonlinearity k hr).continuousOn
  have h_eps_settle : ∀ (s : ℝ≥0) {ε : ℝ}, ε ∈ Ioo (0 : ℝ) (1 / (2 * Real.sqrt k)) →
      (3 + r) / (4 * k * ε * (1 - r)) * ‖w₀‖ ^ ((1 - r) / 2) ≤ (s : ℝ) →
      (parabolicControlFlow k r hk hr).phi s w₀ f = 0 := by
    intro s ε hε hs
    have hro := parabolic_isSemilinearStructuralBound (Uc := ℝ≥0 →ᵇ L2UnitInterval)
      (fun g t ↦ BoundedContinuousFunction.norm_coe_le_norm g t) hk hr hε
    refine remark1_settlingTime_le mixedLaplacianSemigroup
      (isCoerciveOperatorWith_id_one (X := L2UnitInterval))
      (isPositiveOperator_id (X := L2UnitInterval))
      hro hΞ_cont (isMildFlow_parabolicControlFlow hk hr) (fun g ↦ g.continuous) w₀ hf ?_
    rw [norm_id_l2UnitInterval, Real.one_rpow, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq, ← Real.rpow_two ‖w₀‖, ← Real.rpow_mul (norm_nonneg w₀)]
    have hexp : (2 : ℝ) * (1 - (3 + r) / 2 / 2) = (1 - r) / 2 := by ring
    have hcoeff : 2 * 1 / ((2 - (3 + r) / 2) * (16 * k * ε / (3 + r))) =
        (3 + r) / (4 * k * ε * (1 - r)) := by
      have hε0 : ε ≠ 0 := hε.1.ne'
      rw [show (2 : ℝ) - (3 + r) / 2 = (1 - r) / 2 by ring]
      field_simp [hk.ne', hε0, h1mr.ne', h3r.ne']
      norm_num
    rw [hexp, hcoeff]
    exact hs
  rcases eq_or_lt_of_le (norm_nonneg w₀) with hw0 | hw_pos
  · have h0 : (3 + r) / (4 * k * (1 / (4 * Real.sqrt k)) * (1 - r)) *
        ‖w₀‖ ^ ((1 - r) / 2) ≤ (t : ℝ) := by
      rw [← hw0, Real.zero_rpow (by positivity), mul_zero]
      exact t.coe_nonneg
    exact h_eps_settle t ⟨by positivity,
      one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩ h0
  · have hTstar_pos : 0 < Tstar := by
      dsimp only [Tstar]
      have : 0 < ‖w₀‖ ^ ((1 - r) / 2) := Real.rpow_pos_of_pos hw_pos _
      positivity
    have h_zero_gt : ∀ s : ℝ≥0, Tstar < (s : ℝ) →
        (parabolicControlFlow k r hk hr).phi s w₀ f = 0 := by
      intro s hs
      have hs_pos : 0 < (s : ℝ) := hTstar_pos.trans hs
      let ε_max : ℝ := 1 / (2 * Real.sqrt k)
      have hε_max_pos : 0 < ε_max := by positivity
      -- Choose `ε ∈ (Tstar / s * ε_max, ε_max)` via `θ * ε_max`
      let θ : ℝ := (max (1 / 2) (Tstar / (s : ℝ)) + 1) / 2
      have hθ_lt1 : θ < 1 := by
        have hlt : max (1 / 2) (Tstar / (s : ℝ)) < 1 :=
          max_lt (by norm_num) ((div_lt_one hs_pos).mpr hs)
        dsimp only [θ]; linarith
      have hθ_pos : 0 < θ := by
        have : (1 / 2 : ℝ) ≤ max (1 / 2) (Tstar / (s : ℝ)) := le_max_left _ _
        dsimp only [θ]; linarith
      have hθ_ge : Tstar / (s : ℝ) ≤ θ := by
        have h1 : Tstar / (s : ℝ) ≤ max (1 / 2) (Tstar / (s : ℝ)) := le_max_right _ _
        have h2 : max (1 / 2) (Tstar / (s : ℝ)) < 1 :=
          max_lt (by norm_num) ((div_lt_one hs_pos).mpr hs)
        dsimp only [θ]; linarith
      let ε : ℝ := θ * ε_max
      have hε_mem : ε ∈ Ioo 0 ε_max :=
        ⟨mul_pos hθ_pos hε_max_pos, mul_lt_of_lt_one_left hε_max_pos hθ_lt1⟩
      have h_4k_emax : 4 * k * ε_max = 2 * Real.sqrt k := by
        dsimp only [ε_max]
        have hk_sq : k = Real.sqrt k ^ 2 := (Real.sq_sqrt hk.le).symm
        field_simp [hk_sqrt.ne']
        nlinarith [Real.sq_sqrt hk.le]
      have h_lhs_eq : (3 + r) / (4 * k * ε * (1 - r)) * ‖w₀‖ ^ ((1 - r) / 2) =
          Tstar / θ := by
        dsimp only [ε, Tstar]
        have h4ke : 4 * k * (θ * ε_max) * (1 - r) = θ * (2 * Real.sqrt k * (1 - r)) := by
          calc 4 * k * (θ * ε_max) * (1 - r) = θ * ((4 * k * ε_max) * (1 - r)) := by ring
            _ = θ * (2 * Real.sqrt k * (1 - r)) := by rw [h_4k_emax]
        rw [h4ke]
        field_simp [hθ_pos.ne', hk_sqrt.ne', h1mr.ne']
      refine h_eps_settle s hε_mem ?_
      rw [h_lhs_eq, div_le_iff₀ hθ_pos]
      have := (div_le_iff₀ hs_pos).mp hθ_ge
      linarith
    rcases lt_or_eq_of_le ht with hgt | heq
    · exact h_zero_gt t hgt
    · let seq : ℕ → ℝ≥0 := fun n ↦ t + 1 / ((n : ℝ≥0) + 1)
      have hseq_gt : ∀ n : ℕ, Tstar < (seq n : ℝ) := fun n ↦ by
        rw [show Tstar = (t : ℝ) from heq]
        simp only [seq, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
        exact lt_add_of_pos_right _ (by positivity)
      have hseq_tend : Tendsto seq atTop (𝓝 t) := by
        rw [← NNReal.tendsto_coe]
        have h0 := (tendsto_const_nhds (x := (t : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h0
        exact h0.congr fun n ↦ by simp [seq, one_div]
      have hphi_tend : Tendsto (fun n ↦ (parabolicControlFlow k r hk hr).phi (seq n) w₀ f)
          atTop (𝓝 ((parabolicControlFlow k r hk hr).phi t w₀ f)) :=
        ((parabolicControlFlow k r hk hr).continuous_phi w₀ f).continuousAt.tendsto.comp hseq_tend
      have hphi_zero : Tendsto (fun n ↦ (parabolicControlFlow k r hk hr).phi (seq n) w₀ f)
          atTop (𝓝 (0 : L2UnitInterval)) :=
        tendsto_const_nhds.congr fun n ↦ (h_zero_gt (seq n) (hseq_gt n)).symm
      exact tendsto_nhds_unique hphi_tend hphi_zero

/-- **Trajectory-level disturbance-free parabolic settling-time bound**: every mild solution `w`
of the unforced sublinear parabolic PDE on `[0, ∞)` vanishes for all
`t ≥ (3 + r) / (2 √k (1 - r)) * ‖w₀‖ ^ ((1 - r) / 2)`. -/
theorem parabolicMildSolution_settlingTime_le {k r : ℝ} (hk : 0 < k) (hr : r ∈ Ioo (0 : ℝ) 1)
    (w₀ : L2UnitInterval) {w : ℝ → L2UnitInterval}
    (hw : IsSemilinearMildSolution mixedLaplacianSemigroup
      (fun s u ↦ parabolicNonlinearity k r s u 0) w₀ w)
    {t : ℝ} (ht : (3 + r) / (2 * Real.sqrt k * (1 - r)) * ‖w₀‖ ^ ((1 - r) / 2) ≤ t) :
    w t = 0 := by
  have ht_nn : 0 ≤ t := by
    refine le_trans ?_ ht
    have hk_sqrt : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
    have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
    have h3r : 0 < 3 + r := by linarith [hr.1]
    have hpow : 0 ≤ ‖w₀‖ ^ ((1 - r) / 2) := Real.rpow_nonneg (norm_nonneg _) _
    positivity
  have hm_flow := (isMildFlow_iff.mp (isMildFlow_parabolicControlFlow hk hr)) w₀ 0
  have heq := parabolicMildSolution_unique hk.le hr (0 : ℝ≥0 →ᵇ L2UnitInterval).continuous
    hw hm_flow ht_nn
  rw [heq]
  exact parabolicControlFlow_settlingTime_le hk hr w₀ norm_zero
    (by simpa only [Real.coe_toNNReal t ht_nn] using ht)

/-! ### 3. Section 3.3 Numerical Benchmark Non-Vacuity (`r = 3 / 5`, `k = 2`) -/

private theorem memLp_of_continuous_bounded {g : ℝ → ℝ} (hg : Continuous g)
    {M : ℝ} (hM : ∀ y : ℝ, |g y| ≤ M) :
    MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 1
  exact MemLp.of_bound hg.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hM y)

private def simulationInitFun (A₁ : ℝ) (y : ℝ) : ℝ :=
  A₁ * Real.sqrt ((projIcc 0 1 zero_le_one y : ℝ) + 1 / 2) *
    Real.sin (3 * Real.pi * (projIcc 0 1 zero_le_one y : ℝ) + Real.pi / 2)

private theorem memLp_simulationInitFun (A₁ : ℝ) :
    MemLp (simulationInitFun A₁) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hg_cont : Continuous (simulationInitFun A₁) :=
    (continuous_const.mul (Real.continuous_sqrt.comp
      ((continuous_subtype_val.comp continuous_projIcc).add continuous_const))).mul
      (Real.continuous_sin.comp ((continuous_const.mul
        (continuous_subtype_val.comp continuous_projIcc)).add continuous_const))
  refine memLp_of_continuous_bounded hg_cont (M := |A₁| * 2) fun y ↦ ?_
  dsimp only [simulationInitFun]
  have hy1 : (projIcc 0 1 zero_le_one y : ℝ) ≤ 1 := (projIcc 0 1 zero_le_one y).2.2
  have hsqrt_le : Real.sqrt ((projIcc 0 1 zero_le_one y : ℝ) + 1 / 2) ≤ 2 := by
    calc Real.sqrt ((projIcc 0 1 zero_le_one y : ℝ) + 1 / 2)
        ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc |A₁| * Real.sqrt ((projIcc 0 1 zero_le_one y : ℝ) + 1 / 2) *
          |Real.sin (3 * Real.pi * (projIcc 0 1 zero_le_one y : ℝ) + Real.pi / 2)|
      ≤ |A₁| * 2 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (abs_nonneg A₁))
          (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
    _ = |A₁| * 2 := mul_one _

/-- Benchmark initial datum profile: `w₀(y) = A₁ * √(y + 1/2) * sin(3 π y + π / 2)` on `(0, 1)`
as an element of `L2UnitInterval`. -/
def simulationInitProfile (A₁ : ℝ) : L2UnitInterval :=
  (memLp_simulationInitFun A₁).toLp (simulationInitFun A₁)

/-- Almost-everywhere evaluation of `simulationInitProfile A₁` on `(0, 1)`:
`y ↦ A₁ * √(y + 1/2) * sin(3 π y + π / 2)`. -/
theorem simulationInitProfile_coeFn (A₁ : ℝ) :
    ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) 1),
      simulationInitProfile A₁ y =
        A₁ * Real.sqrt (y + 1 / 2) * Real.sin (3 * Real.pi * y + Real.pi / 2) := by
  filter_upwards [(memLp_simulationInitFun A₁).coeFn_toLp,
    ae_restrict_mem measurableSet_Ioo] with y hy hyIoo
  rw [show simulationInitProfile A₁ y = (memLp_simulationInitFun A₁).toLp (simulationInitFun A₁) y
    from rfl, hy]
  simp [simulationInitFun, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hyIoo)]

/-- For any `A₁ ≠ 0`, `simulationInitProfile A₁` is a non-zero initial state in `L2UnitInterval`. -/
theorem simulationInitProfile_ne_zero {A₁ : ℝ} (hA₁ : A₁ ≠ 0) :
    simulationInitProfile A₁ ≠ 0 := by
  intro h0
  let h : ℝ → ℝ := fun y ↦ A₁ * Real.sqrt (y + 1 / 2) * Real.sin (3 * Real.pi * y + Real.pi / 2)
  have hh_cont : Continuous h :=
    (continuous_const.mul (Real.continuous_sqrt.comp (continuous_id.add continuous_const))).mul
      (Real.continuous_sin.comp ((continuous_const.mul continuous_id).add continuous_const))
  have hae : h =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    filter_upwards [simulationInitProfile_coeFn A₁,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with y hy hz
    dsimp only [h]
    rw [← hy, h0, hz]
  have h_eq : EqOn h 0 (Ioo 0 1) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hh_cont.continuousOn continuousOn_const
  have hval := h_eq (show (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
  dsimp only [h, Pi.zero_apply] at hval
  have hangle : 3 * Real.pi * (1 / 3 : ℝ) + Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
  have hsin : Real.sin (3 * Real.pi * (1 / 3 : ℝ) + Real.pi / 2) = -1 := by
    rw [hangle, Real.sin_add_pi_div_two, Real.cos_pi]
  rw [hsin] at hval
  have hsqrt_pos : 0 < Real.sqrt ((1 / 3 : ℝ) + 1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  exact hA₁ (by nlinarith)

private def sinUnitL2 : L2UnitInterval :=
  (memLp_of_continuous_bounded Real.continuous_sin Real.abs_sin_le_one).toLp Real.sin

private def cosUnitL2 : L2UnitInterval :=
  (memLp_of_continuous_bounded Real.continuous_cos Real.abs_cos_le_one).toLp Real.cos

/-- Benchmark distributed disturbance `f(t)(y) = A₂ * sin(y + 12 t + 6)` as a bounded continuous
control in `ℝ≥0 →ᵇ L2UnitInterval`. -/
def simulationDisturbanceBCF (A₂ : ℝ) : ℝ≥0 →ᵇ L2UnitInterval :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun t : ℝ≥0 ↦
      (A₂ * Real.cos (12 * (t : ℝ) + 6)) • sinUnitL2 +
        (A₂ * Real.sin (12 * (t : ℝ) + 6)) • cosUnitL2,
      (((continuous_const.mul (Real.continuous_cos.comp
        ((continuous_const.mul NNReal.continuous_coe).add continuous_const))).smul
        continuous_const).add
        ((continuous_const.mul (Real.continuous_sin.comp
          ((continuous_const.mul NNReal.continuous_coe).add continuous_const))).smul
          continuous_const))⟩
    (2 * (|A₂| * (‖sinUnitL2‖ + ‖cosUnitL2‖)))
    (fun s t ↦ by
      have hnorm : ∀ τ : ℝ≥0,
          ‖(A₂ * Real.cos (12 * (τ : ℝ) + 6)) • sinUnitL2 +
            (A₂ * Real.sin (12 * (τ : ℝ) + 6)) • cosUnitL2‖ ≤
          |A₂| * (‖sinUnitL2‖ + ‖cosUnitL2‖) := fun τ ↦ by
        have h1 : ‖(A₂ * Real.cos (12 * (τ : ℝ) + 6)) • sinUnitL2‖ ≤ |A₂| * ‖sinUnitL2‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (abs_nonneg A₂) (Real.abs_cos_le_one _)) (norm_nonneg _)
        have h2 : ‖(A₂ * Real.sin (12 * (τ : ℝ) + 6)) • cosUnitL2‖ ≤ |A₂| * ‖cosUnitL2‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (abs_nonneg A₂) (Real.abs_sin_le_one _)) (norm_nonneg _)
        calc ‖(A₂ * Real.cos (12 * (τ : ℝ) + 6)) • sinUnitL2 +
                (A₂ * Real.sin (12 * (τ : ℝ) + 6)) • cosUnitL2‖
            ≤ ‖(A₂ * Real.cos (12 * (τ : ℝ) + 6)) • sinUnitL2‖ +
                ‖(A₂ * Real.sin (12 * (τ : ℝ) + 6)) • cosUnitL2‖ := norm_add_le _ _
          _ ≤ |A₂| * ‖sinUnitL2‖ + |A₂| * ‖cosUnitL2‖ := add_le_add h1 h2
          _ = |A₂| * (‖sinUnitL2‖ + ‖cosUnitL2‖) := by ring
      rw [dist_eq_norm]
      calc ‖((A₂ * Real.cos (12 * (s : ℝ) + 6)) • sinUnitL2 +
              (A₂ * Real.sin (12 * (s : ℝ) + 6)) • cosUnitL2) -
            ((A₂ * Real.cos (12 * (t : ℝ) + 6)) • sinUnitL2 +
              (A₂ * Real.sin (12 * (t : ℝ) + 6)) • cosUnitL2)‖
          ≤ ‖(A₂ * Real.cos (12 * (s : ℝ) + 6)) • sinUnitL2 +
              (A₂ * Real.sin (12 * (s : ℝ) + 6)) • cosUnitL2‖ +
            ‖(A₂ * Real.cos (12 * (t : ℝ) + 6)) • sinUnitL2 +
              (A₂ * Real.sin (12 * (t : ℝ) + 6)) • cosUnitL2‖ := norm_sub_le _ _
        _ ≤ |A₂| * (‖sinUnitL2‖ + ‖cosUnitL2‖) + |A₂| * (‖sinUnitL2‖ + ‖cosUnitL2‖) :=
            add_le_add (hnorm s) (hnorm t)
        _ = 2 * (|A₂| * (‖sinUnitL2‖ + ‖cosUnitL2‖)) := by ring)

/-- Almost-everywhere spatial evaluation of `simulationDisturbanceBCF A₂ t` on `(0, 1)`:
`y ↦ A₂ * sin(y + 12 t + 6)`. -/
theorem simulationDisturbanceBCF_coeFn (A₂ : ℝ) (t : ℝ≥0) :
    ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) 1),
      simulationDisturbanceBCF A₂ t y = A₂ * Real.sin (y + 12 * (t : ℝ) + 6) := by
  have hadd := Lp.coeFn_add ((A₂ * Real.cos (12 * (t : ℝ) + 6)) • sinUnitL2)
    ((A₂ * Real.sin (12 * (t : ℝ) + 6)) • cosUnitL2)
  have hs1 := Lp.coeFn_smul (A₂ * Real.cos (12 * (t : ℝ) + 6)) sinUnitL2
  have hs2 := Lp.coeFn_smul (A₂ * Real.sin (12 * (t : ℝ) + 6)) cosUnitL2
  have hsin := MemLp.coeFn_toLp
    (memLp_of_continuous_bounded Real.continuous_sin Real.abs_sin_le_one)
  have hcos := MemLp.coeFn_toLp
    (memLp_of_continuous_bounded Real.continuous_cos Real.abs_cos_le_one)
  filter_upwards [hadd, hs1, hs2, hsin, hcos] with y hy h1 h2 hsy hcy
  change (((A₂ * Real.cos (12 * (t : ℝ) + 6)) • sinUnitL2 +
    (A₂ * Real.sin (12 * (t : ℝ) + 6)) • cosUnitL2 : L2UnitInterval) : ℝ → ℝ) y = _
  rw [hy, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    show sinUnitL2 y = Real.sin y from hsy, show cosUnitL2 y = Real.cos y from hcy]
  rw [show y + 12 * (t : ℝ) + 6 = y + (12 * (t : ℝ) + 6) by ring,
    Real.sin_add y (12 * (t : ℝ) + 6)]
  ring

/-- At `A₂ = 0`, `simulationDisturbanceBCF 0 = 0`. -/
@[simp]
theorem simulationDisturbanceBCF_zero : simulationDisturbanceBCF 0 = 0 := by
  ext t
  simp [simulationDisturbanceBCF]

/-- For any `A₂ ≠ 0`, `simulationDisturbanceBCF A₂ ≠ 0`. -/
theorem simulationDisturbanceBCF_ne_zero {A₂ : ℝ} (hA₂ : A₂ ≠ 0) :
    simulationDisturbanceBCF A₂ ≠ 0 := by
  intro h0
  have ht0 : simulationDisturbanceBCF A₂ 0 = 0 := by rw [h0]; rfl
  let g : ℝ → ℝ := fun y ↦ A₂ * Real.sin (y + 6)
  have hg_cont : Continuous g :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_id.add continuous_const))
  have hae : g =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    filter_upwards [simulationDisturbanceBCF_coeFn A₂ 0,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with y hy hz
    dsimp only [g]
    have hy' : simulationDisturbanceBCF A₂ 0 y = A₂ * Real.sin (y + 6) := by
      simpa using hy
    rw [← hy', ht0, hz]
  have h_eq : EqOn g 0 (Ioo 0 1) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hg_cont.continuousOn continuousOn_const
  have hsin_half : Real.sin ((1 / 2 : ℝ) + 6) = 0 := by
    have hv := h_eq (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
    dsimp only [g, Pi.zero_apply] at hv
    exact (mul_eq_zero.mp hv).resolve_left hA₂
  have hderiv_g : HasDerivAt g (A₂ * Real.cos ((1 / 2 : ℝ) + 6)) (1 / 2) := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y + 6) 1 (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).add_const (6 : ℝ)
    simpa [g] using (h1.sin).const_mul A₂
  have hderiv_zero : HasDerivAt g 0 (1 / 2) :=
    (hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num)) fun y hy ↦ h_eq hy)
  have hcos_half : Real.cos ((1 / 2 : ℝ) + 6) = 0 :=
    (mul_eq_zero.mp (hderiv_g.unique hderiv_zero)).resolve_left hA₂
  have hid := Real.sin_sq_add_cos_sq ((1 / 2 : ℝ) + 6)
  rw [hsin_half, hcos_half] at hid
  norm_num at hid

/-- **Concrete Parabolic Benchmark Non-Vacuity**: for `k = 2` and `r = 3 / 5`, with initial datum
`w₀ = simulationInitProfile 5` and distributed disturbance `f = simulationDisturbanceBCF 20`,
`w₀ ≠ 0`, `f ≠ 0`, the parabolic control flow is FTISS in `L2UnitInterval` with Lyapunov
functional `V(w) = ‖w‖^2`, and in the disturbance-free case (`A₂ = 0`) the trajectory from `w₀`
settles to `0` at the positive finite time `T_* = 9 / (2 √2) * ‖w₀‖ ^ (1 / 5) > 0`. -/
theorem simulationSection33_nonvacuity :
    let hk : (0 : ℝ) < 2 := zero_lt_two
    let hr : (3 / 5 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let w₀ : L2UnitInterval := simulationInitProfile 5
    let f : ℝ≥0 →ᵇ L2UnitInterval := simulationDisturbanceBCF 20
    let T_bound : ℝ≥0 :=
      ⟨(3 + (3 / 5 : ℝ)) / (2 * Real.sqrt 2 * (1 - (3 / 5 : ℝ))) *
          ‖w₀‖ ^ ((1 - (3 / 5 : ℝ)) / 2), by positivity⟩
    w₀ ≠ 0 ∧
      f ≠ 0 ∧
      IsFTISSLyapunovFunctional (parabolicControlFlow 2 (3 / 5) hk hr) (fun w ↦ ‖w‖ ^ 2) ∧
      (parabolicControlFlow 2 (3 / 5) hk hr).IsFTISS ∧
      0 < (T_bound : ℝ) ∧
      (parabolicControlFlow 2 (3 / 5) hk hr).phi T_bound w₀ (simulationDisturbanceBCF 0) = 0 := by
  intro hk hr w₀ f T_bound
  have hw₀ : w₀ ≠ 0 := simulationInitProfile_ne_zero (by norm_num)
  have hf : f ≠ 0 := simulationDisturbanceBCF_ne_zero (by norm_num)
  have hftiss := parabolicControlFlow_isFTISS hk hr
  have hT_pos : 0 < (T_bound : ℝ) := by
    change 0 < (3 + (3 / 5 : ℝ)) / (2 * Real.sqrt 2 * (1 - (3 / 5 : ℝ))) *
      ‖w₀‖ ^ ((1 - (3 / 5 : ℝ)) / 2)
    have hnorm_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
    have hpow_pos : 0 < ‖w₀‖ ^ ((1 - (3 / 5 : ℝ)) / 2) := Real.rpow_pos_of_pos hnorm_pos _
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    positivity
  have hsettle :
      (parabolicControlFlow 2 (3 / 5) hk hr).phi T_bound w₀ (simulationDisturbanceBCF 0) = 0 := by
    refine parabolicControlFlow_settlingTime_le hk hr w₀ ?_ le_rfl
    rw [simulationDisturbanceBCF_zero, norm_zero]
  exact ⟨hw₀, hf, hftiss.1, hftiss.2, hT_pos, hsettle⟩

end Papers.arxiv_2408_10378

