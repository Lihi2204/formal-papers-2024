module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiajie Chen, Joseph Nakao, Jing-Mei Qiu,
   Yang Yang, "A high-order Eulerian-Lagrangian Runge-Kutta finite volume (EL-RK-FV) method for
   scalar nonlinear conservation laws", arXiv:2405.09835, https://arxiv.org/abs/2405.09835.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.FiniteVolume.WeakConservation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Space-Time Characteristic Conservation, Rankine–Hugoniot Speeds, and Analytical Benchmarks

Formalization of the space-time Eulerian–Lagrangian conservation theory, Rankine–Hugoniot interface
velocities, modified Lax–Friedrichs numerical fluxes, forward characteristic intersection criteria,
and exact analytical benchmarks for Jiajie Chen, Joseph Nakao, Jing-Mei Qiu, and Yang Yang,
*A high-order Eulerian-Lagrangian Runge-Kutta finite volume (EL-RK-FV) method for scalar nonlinear
conservation laws* (`arXiv:2405.09835`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2405_09835`:

- **Classical conservation laws and nonuniform cell averages**:
  `IsClassicalConservationOn`, `isClassicalConservationOn_const`,
  `not_isClassicalConservationOn_step`, `not_isClassicalConservationOn_burgersFlux_step`,
  `isWeakConservationSolution_of_isClassicalConservationOn`, `nonuniformCellAvg`,
  `nonuniformCellAvg_const`, `sub_mul_nonuniformCellAvg`, `nonuniformCellAvg_mem_Icc`,
  `nonuniformCellAvg_eq_cellAverageInt`.
- **Rankine–Hugoniot interface velocity and Burgers' flux**:
  `rankineHugoniotSpeed`, `rankineHugoniotSpeed_self`, `rankineHugoniotSpeed_of_ne`,
  `rankineHugoniotSpeed_symm`, `mul_rankineHugoniotSpeed_eq_sub`, `rankineHugoniotSpeed_mem_Icc`,
  `tendsto_rankineHugoniotSpeed_diag`, `burgersFlux`, `hasDerivAt_burgersFlux`,
  `deriv_burgersFlux`, `strictConvexOn_burgersFlux`, `rankineHugoniotSpeed_burgersFlux`.
- **Modified flux, modified Lax–Friedrichs flux, and moving-cell space-time conservation**:
  `modifiedFlux`, `modifiedFlux_rankineHugoniotSpeed_eq`,
  `modifiedFlux_burgersFlux_rankineHugoniot`, `modifiedFlux_linearAdvection_self`,
  `modifiedLaxFriedrichsFlux`, `modifiedLaxFriedrichsFlux_self`,
  `modifiedLaxFriedrichsFlux_mono_left`, `modifiedLaxFriedrichsFlux_anti_right`,
  `backwardLinearChar`, `forwardLinearChar`, `downstreamNode`, `twoStepDownstreamNode`,
  `hasDerivWithinAt_movingCellIntegral_conservation`, `derivWithin_movingCellIntegral_conservation`,
  `movingCellIntegral_next_eq`, `hasDerivWithinAt_forwardLinearChar_conservation`,
  `hasDerivWithinAt_backwardLinearChar_conservation`, `forwardLinearChar_integral_next_eq`,
  `backwardLinearChar_integral_next_eq`.
- **Forward characteristic intersection and Burgers troubled-cell thresholds**:
  `exists_mem_Ioo_forwardLinearChar_eq_iff`, `forall_mem_Icc_forwardLinearChar_lt_iff`,
  `burgers_downstream_sub_eq`, `burgers_troubledTypeI_bound_of_intersect`,
  `burgers_twoStep_downstream_sub_eq`, `burgers_twoStep_bound_of_intersect`.
- **Exact analytical benchmarks and characteristic-constancy repair**:
  `varCoeffExactSol`, `varCoeffExactSol_eq_sin_two_arctan`, `varCoeffExactSol_periodic`,
  `varCoeffExactSol_zero_right`, `varCoeffExactSol_pos`, `varCoeffExactSol_pde`,
  `burgers_modifiedFlux_along_exactChar_eq`, `not_burgers_modifiedFlux_along_exactChar_eq_zero`,
  `hasDerivAt_burgers_modifiedFlux_along_exactChar_zero`, `burgersRiemannShockInit`,
  `burgersRiemannRarefactionInit`, `rankineHugoniotSpeed_burgers_four_zero`,
  `burgersRiemannShock_integral_conservation`, `burgersRiemannShockInit_intersect_of_half_dx_lt_dt`,
  `monotone_burgersRiemannRarefactionInit`, `burgersRiemannRarefactionInit_forwardLinearChar_lt`.

## Source correspondence

- `sec_ELRKFV_backward.tex`:
  - `\label{eq: scalar1d}`: `IsClassicalConservationOn`, `isClassicalConservationOn_const`,
    `not_isClassicalConservationOn_step`, `isWeakConservationSolution_of_isClassicalConservationOn`.
  - `\label{eq:avg}`: `nonuniformCellAvg`, `nonuniformCellAvg_const`, `sub_mul_nonuniformCellAvg`,
    `nonuniformCellAvg_mem_Icc`, `nonuniformCellAvg_eq_cellAverageInt`.
  - `\label{eq: RHjump}`: `rankineHugoniotSpeed`, `rankineHugoniotSpeed_symm`,
    `mul_rankineHugoniotSpeed_eq_sub`, `rankineHugoniotSpeed_mem_Icc`,
    `tendsto_rankineHugoniotSpeed_diag`.
  - `\label{eq: backward_semidiscrete}`: `modifiedFlux`, `modifiedLaxFriedrichsFlux`,
    `backwardLinearChar`, `hasDerivWithinAt_backwardLinearChar_conservation`,
    `backwardLinearChar_integral_next_eq`.
- `sec_ELRKFV_forward.tex`:
  - `\label{eq: forward_characteristics}`: `forwardLinearChar`, `downstreamNode`,
    `exists_mem_Ioo_forwardLinearChar_eq_iff`, `forall_mem_Icc_forwardLinearChar_lt_iff`.
  - `\label{defn: troubledcell}` & `\label{eq: troubledcell_type1}`:
    `burgers_downstream_sub_eq`, `burgers_troubledTypeI_bound_of_intersect`.
  - `\label{defn: troubledcell_higherorder}` (lines 228–239): `twoStepDownstreamNode`,
    `burgers_twoStep_downstream_sub_eq`, `burgers_twoStep_bound_of_intersect`.
  - `\label{eq: forward_semidiscrete}` & `\label{eq: forwardEuler}`:
    `hasDerivWithinAt_movingCellIntegral_conservation`,
    `derivWithin_movingCellIntegral_conservation`, `movingCellIntegral_next_eq`,
    `hasDerivWithinAt_forwardLinearChar_conservation`, `forwardLinearChar_integral_next_eq`.
- `sec_numerics.tex`:
  - `\label{eq: varcoeff}`: `varCoeffExactSol`, `varCoeffExactSol_eq_sin_two_arctan`,
    `varCoeffExactSol_periodic`, `varCoeffExactSol_zero_right`, `varCoeffExactSol_pos`,
    `varCoeffExactSol_pde`.
  - `\label{eq: burgers}` (line 82): `burgersFlux`, `strictConvexOn_burgersFlux`,
    `rankineHugoniotSpeed_burgersFlux`, `burgers_modifiedFlux_along_exactChar_eq`,
    `not_burgers_modifiedFlux_along_exactChar_eq_zero`,
    `hasDerivAt_burgers_modifiedFlux_along_exactChar_zero`.
  - `\label{eq: 1DRiemann_shock}`: `burgersRiemannShockInit`,
    `rankineHugoniotSpeed_burgers_four_zero`, `burgersRiemannShock_integral_conservation`,
    `burgersRiemannShockInit_intersect_of_half_dx_lt_dt`.
  - `\label{eq: 1DRiemann_rarefaction}`: `burgersRiemannRarefactionInit`,
    `monotone_burgersRiemannRarefactionInit`,
    `burgersRiemannRarefactionInit_forwardLinearChar_lt`.

## Formalization notes

- **Modified Burgers flux (`sec_numerics.tex`, Example 4.2, Eq. (4.4), line 82)**: For smooth
  pre-shock Burgers' solutions evolved along exact forward characteristics
  $\tilde{x}(t) = x_0 + u_0 (t - t^n)$
  with $u(\tilde{x}(t), t) = u_0$, the prose asserts that the modified flux vanishes identically
  ($F_{j_{\mathrm{new}} + 1/2}(t) = 0$). In fact
  $F(t) = \frac{1}{2} u_0^2 - u_0 \cdot u_0 = -\frac{1}{2} u_0^2$
  (`burgers_modifiedFlux_along_exactChar_eq`), which equals $-1/2 \neq 0$ for the benchmark datum
  $u_0(\pi / 2) = \sin(\pi / 2) = 1$ (`not_burgers_modifiedFlux_along_exactChar_eq_zero`). What
  vanishes identically is the *time derivative* $\frac{\mathrm{d}}{\mathrm{d}t} F(t) = 0$
  (`hasDerivAt_burgers_modifiedFlux_along_exactChar_zero`), explaining why consistent Runge–Kutta
  time integrators incur zero temporal truncation error along exact characteristics.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace Papers.arxiv_2405_09835

open NumericalAnalysis NumericalAnalysis.FiniteVolume PaperLib.NumericalAnalysis.FiniteVolume

/-! ### 1. Classical 1D Scalar Conservation Laws and Nonuniform Cell Averages -/

section ClassicalAndCellAverage

/-- Pointwise classical solution predicate for the 1D scalar conservation law
$u_t + f(u)_x = 0$ on a space-time product $X \times T \subseteq \mathbb{R} \times \mathbb{R}$,
guarded with `UniqueDiffOn ℝ X` and `UniqueDiffOn ℝ T` so relative derivatives are uniquely
determined. -/
def IsClassicalConservationOn (f : ℝ → ℝ) (X T : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  UniqueDiffOn ℝ X ∧ UniqueDiffOn ℝ T ∧
    ∀ x ∈ X, ∀ t ∈ T,
      DifferentiableWithinAt ℝ (fun τ ↦ u x τ) T t ∧
      DifferentiableWithinAt ℝ (fun y ↦ f (u y t)) X x ∧
      derivWithin (fun τ ↦ u x τ) T t + derivWithin (fun y ↦ f (u y t)) X x = 0

theorem isClassicalConservationOn_def (f : ℝ → ℝ) (X T : Set ℝ) (u : ℝ → ℝ → ℝ) :
    IsClassicalConservationOn f X T u =
      (UniqueDiffOn ℝ X ∧ UniqueDiffOn ℝ T ∧
        ∀ x ∈ X, ∀ t ∈ T,
          DifferentiableWithinAt ℝ (fun τ ↦ u x τ) T t ∧
          DifferentiableWithinAt ℝ (fun y ↦ f (u y t)) X x ∧
          derivWithin (fun τ ↦ u x τ) T t + derivWithin (fun y ↦ f (u y t)) X x = 0) :=
  rfl

@[simp, grind =]
theorem isClassicalConservationOn_iff {f : ℝ → ℝ} {X T : Set ℝ} {u : ℝ → ℝ → ℝ} :
    IsClassicalConservationOn f X T u ↔
      UniqueDiffOn ℝ X ∧ UniqueDiffOn ℝ T ∧
        ∀ x ∈ X, ∀ t ∈ T,
          DifferentiableWithinAt ℝ (fun τ ↦ u x τ) T t ∧
          DifferentiableWithinAt ℝ (fun y ↦ f (u y t)) X x ∧
          derivWithin (fun τ ↦ u x τ) T t + derivWithin (fun y ↦ f (u y t)) X x = 0 :=
  Iff.rfl

/-- Every constant state $u(x, t) = c$ is a classical conservation solution on any product of
nondegenerate compact intervals $[A, B] \times [t_1, t_2]$ ($A < B$, $t_1 < t_2$). -/
theorem isClassicalConservationOn_const (f : ℝ → ℝ) (c : ℝ) {A B t₁ t₂ : ℝ}
    (hAB : A < B) (ht₁₂ : t₁ < t₂) :
    IsClassicalConservationOn f (Icc A B) (Icc t₁ t₂) (fun _ _ ↦ c) := by
  refine ⟨uniqueDiffOn_Icc hAB, uniqueDiffOn_Icc ht₁₂, fun x hx t ht ↦ ?_⟩
  refine ⟨differentiableWithinAt_const c, differentiableWithinAt_const (f c), ?_⟩
  rw [(hasDerivWithinAt_const t (Icc t₁ t₂) c).derivWithin (uniqueDiffOn_Icc ht₁₂ t ht),
    (hasDerivWithinAt_const x (Icc A B) (f c)).derivWithin (uniqueDiffOn_Icc hAB x hx), add_zero]

/-- A stationary spatial Heaviside step $(x, t) \mapsto \mathbf{1}_{(-\infty, 0]}(x)$ is not a
classical solution of $u_t + f(u)_x = 0$ on $[-1, 1] \times [0, 1]$ whenever $f(1) \neq f(0)$. -/
theorem not_isClassicalConservationOn_step {f : ℝ → ℝ} (hf : f 1 ≠ f 0) :
    ¬ IsClassicalConservationOn f (Icc (-1) 1) (Icc 0 1)
      (fun x _ ↦ if x ≤ 0 then 1 else 0) := by
  intro hclass
  have hx0 : (0 : ℝ) ∈ Icc (-1) 1 := ⟨by norm_num, by norm_num⟩
  have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hcont : ContinuousWithinAt (fun y : ℝ ↦ f (if y ≤ 0 then 1 else 0)) (Icc (-1) 1) 0 :=
    (hclass.2.2 0 hx0 0 ht0).2.1.continuousWithinAt
  have hseq_nhds : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hseq_mem : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / ((n : ℝ) + 1) ∈ Icc (-1 : ℝ) 1 :=
    Eventually.of_forall fun n ↦ by
      have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      exact ⟨by linarith, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (by positivity)⟩
  have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[Icc (-1) 1] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hseq_nhds, hseq_mem⟩
  have hlim1 : Tendsto (fun n : ℕ ↦ f (if (1 : ℝ) / ((n : ℝ) + 1) ≤ 0 then 1 else 0))
      atTop (𝓝 (f 1)) := by
    have hc := hcont.tendsto.comp hseq
    simpa only [Function.comp_def, le_refl, ↓reduceIte] using hc
  have hlim0 : Tendsto (fun n : ℕ ↦ f (if (1 : ℝ) / ((n : ℝ) + 1) ≤ 0 then 1 else 0))
      atTop (𝓝 (f 0)) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    split_ifs with hle
    · linarith
    · rfl
  exact hf (tendsto_nhds_unique hlim1 hlim0)

/-- Every globally $C^1$ solution satisfying `IsClassicalConservationOn f univ (Ici 0) u` with a
$C^1$ flux $f$ induces a 1D weak conservation solution (`IsWeakConservationSolution` on
`Fin 1 → ℝ`). -/
theorem isWeakConservationSolution_of_isClassicalConservationOn
    {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 f)
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hclass : IsClassicalConservationOn f univ (Ici 0) u) :
    IsWeakConservationSolution (fun (s : ℝ) (_ : Fin 1) ↦ f s)
      (fun x : Fin 1 → ℝ ↦ u (x 0) 0)
      (fun t (x : Fin 1 → ℝ) ↦ u (x 0) t) := by
  have hf1 : ContDiff ℝ 1 (fun (s : ℝ) (_ : Fin 1) ↦ f s) := contDiff_pi.mpr fun _ ↦ hf
  have hu1 : ContDiff ℝ 1 (Function.uncurry fun t (x : Fin 1 → ℝ) ↦ u (x 0) t) := by
    have heq : (Function.uncurry fun t (x : Fin 1 → ℝ) ↦ u (x 0) t) =
        fun p : ℝ × (Fin 1 → ℝ) ↦ Function.uncurry u (p.2 0, p.1) := rfl
    rw [heq]
    exact hu.comp
      (((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp contDiff_snd).prodMk contDiff_fst)
  refine isWeakConservationSolution_of_classical hf1 hu1 fun t ht x ↦ ?_
  have ht_mem : t ∈ Ici (0 : ℝ) := ht
  have hpde := (hclass.2.2 (x 0) (mem_univ _) t ht_mem).2.2
  have hux_diff : DifferentiableAt ℝ (fun s ↦ u (x 0) s) t :=
    (hu.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero t
  have hdt : derivWithin (fun τ ↦ u (x 0) τ) (Ici 0) t = deriv (fun s ↦ u (x 0) s) t :=
    hux_diff.hasDerivAt.hasDerivWithinAt.derivWithin (hclass.2.1 t ht_mem)
  have hdx : derivWithin (fun y ↦ f (u y t)) univ (x 0) = deriv (fun y ↦ f (u y t)) (x 0) :=
    congrFun derivWithin_univ (x 0)
  have hsum : (∑ i : Fin 1, deriv (fun r ↦ f (u (Function.update x i r 0) t)) (x i)) =
      deriv (fun r ↦ f (u r t)) (x 0) := by simp
  rw [hsum, ← hdt, ← hdx]
  exact hpde

/-- Exact cell average $\tilde{u}_{[a, b]} = \frac{1}{b - a}\int_a^b u(x)\,\mathrm{d}x$ over a
general (possibly nonuniform) interval $[a, b]$. -/
noncomputable def nonuniformCellAvg (a b : ℝ) (u : ℝ → ℝ) : ℝ :=
  (b - a)⁻¹ * ∫ x in a..b, u x

theorem nonuniformCellAvg_def (a b : ℝ) (u : ℝ → ℝ) :
    nonuniformCellAvg a b u = (b - a)⁻¹ * ∫ x in a..b, u x :=
  rfl

@[simp, grind =]
theorem nonuniformCellAvg_zero (a b : ℝ) :
    nonuniformCellAvg a b (fun _ ↦ 0) = 0 := by
  simp [nonuniformCellAvg]

@[simp, grind =]
theorem nonuniformCellAvg_same (a : ℝ) (u : ℝ → ℝ) :
    nonuniformCellAvg a a u = 0 := by
  simp [nonuniformCellAvg]

/-- On any nondegenerate interval ($a \neq b$), `nonuniformCellAvg` preserves constants. -/
theorem nonuniformCellAvg_const {a b : ℝ} (hab : a ≠ b) (c : ℝ) :
    nonuniformCellAvg a b (fun _ ↦ c) = c := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [nonuniformCellAvg_def, intervalIntegral.integral_const, smul_eq_mul, inv_mul_cancel_left₀ hba]

/-- Multiplying `nonuniformCellAvg a b u` by the cell length $b - a \neq 0$ recovers the cell
integral $\int_a^b u(x)\,\mathrm{d}x$. -/
theorem sub_mul_nonuniformCellAvg {a b : ℝ} (hab : a ≠ b) (u : ℝ → ℝ) :
    (b - a) * nonuniformCellAvg a b u = ∫ x in a..b, u x := by
  rw [nonuniformCellAvg_def, mul_inv_cancel_left₀ (sub_ne_zero.mpr hab.symm)]

/-- Range preservation (`maximum principle`) for `nonuniformCellAvg`: if $a < b$, $u$ is
interval-integrable on $[a, b]$, and $m \le u(x) \le M$ on $[a, b]$, then
$m \le \tilde{u}_{[a, b]} \le M$. -/
theorem nonuniformCellAvg_mem_Icc {a b m M : ℝ} {u : ℝ → ℝ} (hab : a < b)
    (hint : IntervalIntegrable u volume a b)
    (hbd : ∀ x ∈ Icc a b, m ≤ u x ∧ u x ≤ M) :
    nonuniformCellAvg a b u ∈ Icc m M := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hlo : (b - a) * m ≤ ∫ x in a..b, u x := by
    simpa [smul_eq_mul] using intervalIntegral.integral_mono_on hab.le
      intervalIntegrable_const hint fun x hx ↦ (hbd x hx).1
  have hhi : (∫ x in a..b, u x) ≤ (b - a) * M := by
    simpa [smul_eq_mul] using intervalIntegral.integral_mono_on hab.le
      hint intervalIntegrable_const fun x hx ↦ (hbd x hx).2
  rw [nonuniformCellAvg_def, mem_Icc]
  constructor
  · calc m = (b - a)⁻¹ * ((b - a) * m) := (inv_mul_cancel_left₀ hba.ne' m).symm
      _ ≤ (b - a)⁻¹ * ∫ x in a..b, u x := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hba.le)
  · calc (b - a)⁻¹ * ∫ x in a..b, u x
        ≤ (b - a)⁻¹ * ((b - a) * M) := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hba.le)
      _ = M := inv_mul_cancel_left₀ hba.ne' M

/-- On the $j$-th cell $[x_{j - 1/2}, x_{j + 1/2}]$ of a uniform grid, `nonuniformCellAvg`
coincides identically with `cellAverageInt`. -/
@[simp, grind =]
theorem nonuniformCellAvg_eq_cellAverageInt (dx : ℝ) (u : ℝ → ℝ) (j : ℤ) :
    nonuniformCellAvg (cellLeftEdge dx j) (cellRightEdge dx j) u = cellAverageInt dx u j := by
  rw [nonuniformCellAvg_def, cellAverageInt_def, cellRightEdge_sub_cellLeftEdge, smul_eq_mul]

end ClassicalAndCellAverage

/-! ### 2. Rankine–Hugoniot Interface Velocity and Burgers' Flux -/

section RankineHugoniotAndBurgers

/-- Rankine–Hugoniot interface velocity $\nu(u_L, u_R)$, equal to the secant slope
$\frac{f(u_R) - f(u_L)}{u_R - u_L}$ when $u_L \neq u_R$ and to the characteristic speed $f'(u_L)$
when $u_L = u_R$. -/
noncomputable def rankineHugoniotSpeed (f f' : ℝ → ℝ) (uL uR : ℝ) : ℝ :=
  if uL = uR then f' uL else (f uR - f uL) / (uR - uL)

theorem rankineHugoniotSpeed_def (f f' : ℝ → ℝ) (uL uR : ℝ) :
    rankineHugoniotSpeed f f' uL uR =
      if uL = uR then f' uL else (f uR - f uL) / (uR - uL) :=
  rfl

@[simp, grind =]
theorem rankineHugoniotSpeed_self (f f' : ℝ → ℝ) (u : ℝ) :
    rankineHugoniotSpeed f f' u u = f' u := by
  simp [rankineHugoniotSpeed]

/-- Off the diagonal ($u_L \neq u_R$), `rankineHugoniotSpeed` evaluates to the Rankine–Hugoniot
secant quotient $(f(u_R) - f(u_L)) / (u_R - u_L)$. -/
theorem rankineHugoniotSpeed_of_ne (f f' : ℝ → ℝ) {uL uR : ℝ} (h : uL ≠ uR) :
    rankineHugoniotSpeed f f' uL uR = (f uR - f uL) / (uR - uL) := by
  simp [rankineHugoniotSpeed, h]

/-- Unconditional symmetry of `rankineHugoniotSpeed`: swapping $u_L$ and $u_R$ preserves the
Rankine–Hugoniot speed for all $u_L, u_R \in \mathbb{R}$. -/
theorem rankineHugoniotSpeed_symm (f f' : ℝ → ℝ) (uL uR : ℝ) :
    rankineHugoniotSpeed f f' uL uR = rankineHugoniotSpeed f f' uR uL := by
  rcases eq_or_ne uL uR with rfl | hne
  · rfl
  · rw [rankineHugoniotSpeed_of_ne f f' hne, rankineHugoniotSpeed_of_ne f f' hne.symm,
      ← neg_sub (f uL) (f uR), ← neg_sub uL uR, neg_div_neg_eq]

/-- Unconditional Rankine–Hugoniot jump identity: $(u_R - u_L)\,\nu(u_L, u_R) = f(u_R) - f(u_L)$
for all $u_L, u_R \in \mathbb{R}$. -/
@[simp, grind =]
theorem mul_rankineHugoniotSpeed_eq_sub (f f' : ℝ → ℝ) (uL uR : ℝ) :
    (uR - uL) * rankineHugoniotSpeed f f' uL uR = f uR - f uL := by
  rcases eq_or_ne uL uR with rfl | hne
  · simp
  · rw [rankineHugoniotSpeed_of_ne f f' hne, mul_div_cancel₀ _ (sub_ne_zero.mpr hne.symm)]

/-- Mean-value wave-speed bounds: if $f$ has derivative $f'$ on the unordered interval between
$u_L$ and $u_R$ with $m \le f'(\xi) \le M$, then `rankineHugoniotSpeed f f' uL uR ∈ Icc m M`. -/
theorem rankineHugoniotSpeed_mem_Icc {f f' : ℝ → ℝ} {uL uR m M : ℝ}
    (hf : ∀ ξ ∈ uIcc uL uR, HasDerivAt f (f' ξ) ξ)
    (hbd : ∀ ξ ∈ uIcc uL uR, m ≤ f' ξ ∧ f' ξ ≤ M) :
    rankineHugoniotSpeed f f' uL uR ∈ Icc m M := by
  rcases lt_trichotomy uL uR with hlt | rfl | hgt
  · rw [uIcc_of_lt hlt] at hf hbd
    have hcont : ContinuousOn f (Icc uL uR) := fun ξ hξ ↦ (hf ξ hξ).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont
      fun ξ hξ ↦ hf ξ (Ioo_subset_Icc_self hξ)
    rw [rankineHugoniotSpeed_of_ne f f' hlt.ne, ← hslope]
    exact hbd c (Ioo_subset_Icc_self hc)
  · rw [rankineHugoniotSpeed_self]
    exact hbd uL left_mem_uIcc
  · rw [rankineHugoniotSpeed_symm]
    rw [uIcc_comm] at hf hbd
    have hcont : ContinuousOn f (Icc uR uL) := fun ξ hξ ↦
      (hf ξ (uIcc_of_lt hgt ▸ hξ)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt hcont
      fun ξ hξ ↦ hf ξ (uIcc_of_lt hgt ▸ Ioo_subset_Icc_self hξ)
    rw [rankineHugoniotSpeed_of_ne f f' hgt.ne, ← hslope]
    exact hbd c (uIcc_of_lt hgt ▸ Ioo_subset_Icc_self hc)

/-- Diagonal continuity of `rankineHugoniotSpeed`: if `HasDerivAt f (f' u₀) u₀`, then
`u ↦ rankineHugoniotSpeed f f' u₀ u` converges to `f' u₀` as $u \to u_0$. -/
theorem tendsto_rankineHugoniotSpeed_diag {f f' : ℝ → ℝ} {u₀ : ℝ}
    (hf : HasDerivAt f (f' u₀) u₀) :
    Tendsto (rankineHugoniotSpeed f f' u₀) (𝓝 u₀) (𝓝 (f' u₀)) := by
  rw [← rankineHugoniotSpeed_self f f' u₀]
  refine continuousAt_iff_punctured_nhds.mpr ?_
  rw [rankineHugoniotSpeed_self]
  refine (hasDerivAt_iff_tendsto_slope.mp hf).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [mem_compl_singleton_iff] at hu
  rw [slope_def_field, rankineHugoniotSpeed_of_ne f f' hu.symm]

/-- Inviscid Burgers' quadratic flux $f(u) = u^2 / 2$. -/
noncomputable def burgersFlux (u : ℝ) : ℝ :=
  u ^ 2 / 2

theorem burgersFlux_def (u : ℝ) : burgersFlux u = u ^ 2 / 2 :=
  rfl

@[simp, grind =]
theorem burgersFlux_zero : burgersFlux 0 = 0 := by
  simp [burgersFlux]

/-- Pointwise derivative of `burgersFlux`: $f'(u) = u$. -/
theorem hasDerivAt_burgersFlux (u : ℝ) : HasDerivAt burgersFlux u u :=
  ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)

/-- The derivative function of `burgersFlux` is the identity map `id`. -/
@[simp, grind =]
theorem deriv_burgersFlux : deriv burgersFlux = id :=
  funext fun u ↦ (hasDerivAt_burgersFlux u).deriv

/-- Strict convexity of `burgersFlux` on all of $\mathbb{R}$. -/
theorem strictConvexOn_burgersFlux : StrictConvexOn ℝ univ burgersFlux := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [burgersFlux_def, smul_eq_mul]
  have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have hdiff : a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (a * x + b * y) ^ 2 / 2 =
      a * b * (x - y) ^ 2 / 2 := by
    calc a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (a * x + b * y) ^ 2 / 2
        = (a + b) * (a * x ^ 2 + b * y ^ 2) / 2 - (a * x + b * y) ^ 2 / 2 := by
            rw [hab, one_mul]; ring
      _ = a * b * (x - y) ^ 2 / 2 := by ring
  linarith [div_pos (mul_pos (mul_pos ha hb) hsq) two_pos]

/-- Unconditional Rankine–Hugoniot speed for Burgers' equation:
$\nu(u_L, u_R) = \frac{1}{2}(u_L + u_R)$ for all $u_L, u_R \in \mathbb{R}$. -/
@[simp, grind =]
theorem rankineHugoniotSpeed_burgersFlux (uL uR : ℝ) :
    rankineHugoniotSpeed burgersFlux id uL uR = (uL + uR) / 2 := by
  rcases eq_or_ne uL uR with rfl | hne
  · rw [rankineHugoniotSpeed_self, id_eq]; ring
  · rw [rankineHugoniotSpeed_of_ne _ _ hne, burgersFlux_def, burgersFlux_def]
    have hfac : uR ^ 2 / 2 - uL ^ 2 / 2 = (uL + uR) / 2 * (uR - uL) := by ring
    rw [hfac, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne.symm)]

/-- Non-solution witness specialized to `burgersFlux`: the stationary unit Heaviside step is not a
classical Burgers solution on $[-1, 1] \times [0, 1]$. -/
theorem not_isClassicalConservationOn_burgersFlux_step :
    ¬ IsClassicalConservationOn burgersFlux (Icc (-1) 1) (Icc 0 1)
      (fun x _ ↦ if x ≤ 0 then 1 else 0) :=
  not_isClassicalConservationOn_step (by rw [burgersFlux_def, burgersFlux_def]; norm_num)

end RankineHugoniotAndBurgers

/-! ### 3. Modified Flux, Modified Lax–Friedrichs Flux, and Space-Time Conservation -/

section ModifiedFluxAndConservation

/-- Eulerian–Lagrangian modified flux $F(u; \nu) = f(u) - \nu u$ across a moving interface of
velocity $\nu$. -/
def modifiedFlux (f : ℝ → ℝ) (ν u : ℝ) : ℝ :=
  f u - ν * u

theorem modifiedFlux_def (f : ℝ → ℝ) (ν u : ℝ) :
    modifiedFlux f ν u = f u - ν * u :=
  rfl

@[simp, grind =]
theorem modifiedFlux_zero_speed (f : ℝ → ℝ) (u : ℝ) :
    modifiedFlux f 0 u = f u := by
  simp [modifiedFlux]

/-- Unconditional Rankine–Hugoniot flux-continuity identity: at the Rankine–Hugoniot speed
$\nu = \nu(u_L, u_R)$, the left and right modified fluxes agree ($F(u_L; \nu) = F(u_R; \nu)$) for
all $u_L, u_R \in \mathbb{R}$. -/
theorem modifiedFlux_rankineHugoniotSpeed_eq (f f' : ℝ → ℝ) (uL uR : ℝ) :
    modifiedFlux f (rankineHugoniotSpeed f f' uL uR) uL =
      modifiedFlux f (rankineHugoniotSpeed f f' uL uR) uR := by
  rw [modifiedFlux_def, modifiedFlux_def]
  linarith [mul_rankineHugoniotSpeed_eq_sub f f' uL uR]

/-- For Burgers' flux at the Rankine–Hugoniot speed $\frac{1}{2}(u_L + u_R)$, the modified flux
equals $-\frac{1}{2} u_L u_R$. -/
@[simp, grind =]
theorem modifiedFlux_burgersFlux_rankineHugoniot (uL uR : ℝ) :
    modifiedFlux burgersFlux ((uL + uR) / 2) uL = -(uL * uR) / 2 := by
  rw [modifiedFlux_def, burgersFlux_def]; ring

/-- For linear advection $f(u) = c u$ traced at the exact wave speed $\nu = c$, the modified flux
vanishes identically. -/
@[simp, grind =]
theorem modifiedFlux_linearAdvection_self (c u : ℝ) :
    modifiedFlux (fun v ↦ c * v) c u = 0 := by
  rw [modifiedFlux_def]; ring

/-- Lax–Friedrichs numerical flux applied to the Eulerian–Lagrangian modified flux
$F(u; \nu) = f(u) - \nu u$ with dissipation parameter $\alpha$. -/
noncomputable def modifiedLaxFriedrichsFlux (α : ℝ) (f : ℝ → ℝ) (ν uL uR : ℝ) : ℝ :=
  laxFriedrichsFlux (modifiedFlux f ν) α uL uR

theorem modifiedLaxFriedrichsFlux_def (α : ℝ) (f : ℝ → ℝ) (ν uL uR : ℝ) :
    modifiedLaxFriedrichsFlux α f ν uL uR =
      laxFriedrichsFlux (modifiedFlux f ν) α uL uR :=
  rfl

/-- Explicit algebraic formula for `modifiedLaxFriedrichsFlux`. -/
theorem modifiedLaxFriedrichsFlux_eq (α : ℝ) (f : ℝ → ℝ) (ν uL uR : ℝ) :
    modifiedLaxFriedrichsFlux α f ν uL uR =
      ((f uL - ν * uL) + (f uR - ν * uR) - α * (uR - uL)) / 2 := by
  rw [modifiedLaxFriedrichsFlux_def, laxFriedrichsFlux_def, modifiedFlux_def, modifiedFlux_def]
  simp only [smul_eq_mul]
  ring

/-- Consistency of `modifiedLaxFriedrichsFlux`: $\hat{F}(u, u; \nu) = F(u; \nu)$. -/
@[simp, grind =]
theorem modifiedLaxFriedrichsFlux_self (α : ℝ) (f : ℝ → ℝ) (ν u : ℝ) :
    modifiedLaxFriedrichsFlux α f ν u u = modifiedFlux f ν u :=
  laxFriedrichsFlux_self (modifiedFlux f ν) α u

/-- Left-argument monotonicity of `modifiedLaxFriedrichsFlux` whenever $|f'(\xi) - \nu| \le \alpha$
across $[u_{L,1}, u_{L,2}]$. -/
theorem modifiedLaxFriedrichsFlux_mono_left {α ν uL₁ uL₂ : ℝ} {f f' : ℝ → ℝ} (uR : ℝ)
    (hu : uL₁ ≤ uL₂)
    (hf : ∀ ξ ∈ Icc uL₁ uL₂, HasDerivAt f (f' ξ) ξ)
    (hα : ∀ ξ ∈ Icc uL₁ uL₂, |f' ξ - ν| ≤ α) :
    modifiedLaxFriedrichsFlux α f ν uL₁ uR ≤ modifiedLaxFriedrichsFlux α f ν uL₂ uR := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn f (Icc uL₁ uL₂) :=
      fun ξ hξ ↦ (hf ξ hξ).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont
      fun ξ hξ ↦ hf ξ (Ioo_subset_Icc_self hξ)
    have hsub : f uL₂ - f uL₁ = f' ξ * (uL₂ - uL₁) :=
      (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope |>.symm
    have hlo : -α ≤ f' ξ - ν := (abs_le.mp (hα ξ (Ioo_subset_Icc_self hξ))).1
    rw [modifiedLaxFriedrichsFlux_eq, modifiedLaxFriedrichsFlux_eq]
    have hdiff : ((f uL₂ - ν * uL₂) + (f uR - ν * uR) - α * (uR - uL₂)) / 2 -
        ((f uL₁ - ν * uL₁) + (f uR - ν * uR) - α * (uR - uL₁)) / 2 =
        (f' ξ - ν + α) * (uL₂ - uL₁) / 2 := by
      linear_combination hsub / 2
    nlinarith

/-- Right-argument antitonicity of `modifiedLaxFriedrichsFlux` whenever
$|f'(\xi) - \nu| \le \alpha$ across $[u_{R,1}, u_{R,2}]$. -/
theorem modifiedLaxFriedrichsFlux_anti_right {α ν uR₁ uR₂ : ℝ} {f f' : ℝ → ℝ} (uL : ℝ)
    (hu : uR₁ ≤ uR₂)
    (hf : ∀ ξ ∈ Icc uR₁ uR₂, HasDerivAt f (f' ξ) ξ)
    (hα : ∀ ξ ∈ Icc uR₁ uR₂, |f' ξ - ν| ≤ α) :
    modifiedLaxFriedrichsFlux α f ν uL uR₂ ≤ modifiedLaxFriedrichsFlux α f ν uL uR₁ := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn f (Icc uR₁ uR₂) :=
      fun ξ hξ ↦ (hf ξ hξ).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont
      fun ξ hξ ↦ hf ξ (Ioo_subset_Icc_self hξ)
    have hsub : f uR₂ - f uR₁ = f' ξ * (uR₂ - uR₁) :=
      (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope |>.symm
    have hhi : f' ξ - ν ≤ α := (abs_le.mp (hα ξ (Ioo_subset_Icc_self hξ))).2
    rw [modifiedLaxFriedrichsFlux_eq, modifiedLaxFriedrichsFlux_eq]
    have hdiff : ((f uL - ν * uL) + (f uR₁ - ν * uR₁) - α * (uR₁ - uL)) / 2 -
        ((f uL - ν * uL) + (f uR₂ - ν * uR₂) - α * (uR₂ - uL)) / 2 =
        (α - (f' ξ - ν)) * (uR₂ - uR₁) / 2 := by
      linear_combination -hsub / 2
    nlinarith

/-- Linear backward approximate characteristic $\tilde{x}(t) = x^* - \nu\,(t^{n+1} - t)$ passing
through $x^*$ at time $t^{n+1}$ with velocity $\nu$. -/
def backwardLinearChar (xStar tNext ν t : ℝ) : ℝ :=
  xStar - ν * (tNext - t)

theorem backwardLinearChar_def (xStar tNext ν t : ℝ) :
    backwardLinearChar xStar tNext ν t = xStar - ν * (tNext - t) :=
  rfl

@[simp, grind =]
theorem backwardLinearChar_at_next (xStar tNext ν : ℝ) :
    backwardLinearChar xStar tNext ν tNext = xStar := by
  simp [backwardLinearChar]

@[simp, grind =]
theorem backwardLinearChar_sub_dt (xStar tNext ν dt : ℝ) :
    backwardLinearChar xStar tNext ν (tNext - dt) = xStar - ν * dt := by
  rw [backwardLinearChar_def]; ring

theorem backwardLinearChar_at_curr (xStar tCurr dt ν : ℝ) :
    backwardLinearChar xStar (tCurr + dt) ν tCurr = xStar - ν * dt := by
  rw [backwardLinearChar_def]; ring

/-- Time derivative of `backwardLinearChar`: $\tilde{x}'(t) = \nu$. -/
theorem hasDerivAt_backwardLinearChar (xStar tNext ν t : ℝ) :
    HasDerivAt (backwardLinearChar xStar tNext ν) ν t :=
  ((hasDerivAt_const t xStar).sub
    (((hasDerivAt_const t tNext).sub (hasDerivAt_id' t)).const_mul ν)).congr_deriv (by ring)

/-- Linear forward approximate characteristic $\tilde{x}(t) = x_{\mathrm{node}} + \nu\,(t - t^n)$
originating at $x_{\mathrm{node}}$ at time $t^n$ with velocity $\nu$. -/
def forwardLinearChar (xNode tCurr ν t : ℝ) : ℝ :=
  xNode + ν * (t - tCurr)

theorem forwardLinearChar_def (xNode tCurr ν t : ℝ) :
    forwardLinearChar xNode tCurr ν t = xNode + ν * (t - tCurr) :=
  rfl

/-- Single-step downstream characteristic node $x^* = x_{\mathrm{node}} + \nu\,\Delta t$. -/
def downstreamNode (xNode ν dt : ℝ) : ℝ :=
  xNode + ν * dt

theorem downstreamNode_def (xNode ν dt : ℝ) :
    downstreamNode xNode ν dt = xNode + ν * dt :=
  rfl

@[simp, grind =]
theorem downstreamNode_zero_dt (xNode ν : ℝ) :
    downstreamNode xNode ν 0 = xNode := by
  simp [downstreamNode]

/-- Two-step downstream characteristic node $x^{**} = x_{\mathrm{node}} + 2\nu\,\Delta t$ used to
detect characteristic intersections across multi-stage SSP Runge–Kutta steps. -/
def twoStepDownstreamNode (xNode ν dt : ℝ) : ℝ :=
  xNode + 2 * ν * dt

theorem twoStepDownstreamNode_def (xNode ν dt : ℝ) :
    twoStepDownstreamNode xNode ν dt = xNode + 2 * ν * dt :=
  rfl

@[simp, grind =]
theorem twoStepDownstreamNode_zero_dt (xNode ν : ℝ) :
    twoStepDownstreamNode xNode ν 0 = xNode := by
  simp [twoStepDownstreamNode]

theorem twoStepDownstreamNode_eq_downstreamNode (xNode ν dt : ℝ) :
    twoStepDownstreamNode xNode ν dt = downstreamNode xNode ν (2 * dt) := by
  rw [twoStepDownstreamNode_def, downstreamNode_def]; ring

@[simp, grind =]
theorem forwardLinearChar_at_curr (xNode tCurr ν : ℝ) :
    forwardLinearChar xNode tCurr ν tCurr = xNode := by
  simp [forwardLinearChar]

@[simp, grind =]
theorem forwardLinearChar_add_dt (xNode tCurr ν dt : ℝ) :
    forwardLinearChar xNode tCurr ν (tCurr + dt) = downstreamNode xNode ν dt := by
  rw [forwardLinearChar_def, downstreamNode_def]; ring

theorem forwardLinearChar_add_two_dt (xNode tCurr ν dt : ℝ) :
    forwardLinearChar xNode tCurr ν (tCurr + 2 * dt) = twoStepDownstreamNode xNode ν dt := by
  rw [forwardLinearChar_def, twoStepDownstreamNode_def]; ring

/-- Time derivative of `forwardLinearChar`: $\tilde{x}'(t) = \nu$. -/
theorem hasDerivAt_forwardLinearChar (xNode tCurr ν t : ℝ) :
    HasDerivAt (forwardLinearChar xNode tCurr ν) ν t :=
  ((hasDerivAt_const t xNode).add
    (((hasDerivAt_id' t).sub (hasDerivAt_const t tCurr)).const_mul ν)).congr_deriv (by ring)

private lemma integral_ut_eq_neg_sub_flux {f : ℝ → ℝ} {u ut : ℝ → ℝ → ℝ}
    {A B t₁ t₂ a b t : ℝ}
    (hut : ContinuousOn (Function.uncurry ut) (Icc A B ×ˢ Icc t₁ t₂))
    (hderiv_x : ∀ x ∈ Icc A B, ∀ τ ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun y ↦ f (u y τ)) (-ut x τ) (Icc A B) x)
    (ha : a ∈ Icc A B) (hb : b ∈ Icc A B) (ht : t ∈ Icc t₁ t₂) :
    (∫ x in a..b, ut x t) = -(f (u b t) - f (u a t)) := by
  have hsub : uIcc a b ⊆ Icc A B := uIcc_subset_Icc ha hb
  have hcont_g : ContinuousOn (fun y ↦ f (u y t)) (uIcc a b) :=
    fun y hy ↦ ((hderiv_x y (hsub hy) t ht).mono hsub).continuousWithinAt
  have hderiv_g : ∀ y ∈ Ioo (min a b) (max a b),
      HasDerivWithinAt (fun ξ ↦ f (u ξ t)) (-ut y t) (Ioi y) y := by
    intro y hy
    have hyA : A < y := lt_of_le_of_lt (le_min ha.1 hb.1) hy.1
    have hyB : y < B := lt_of_lt_of_le hy.2 (max_le ha.2 hb.2)
    exact ((hderiv_x y ⟨hyA.le, hyB.le⟩ t ht).hasDerivAt
      (Icc_mem_nhds hyA hyB)).hasDerivWithinAt
  have hint_ut : IntervalIntegrable (fun y ↦ -ut y t) volume a b :=
    (intervalIntegral.intervalIntegrable_slice_left hut ha hb ht).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont_g hderiv_g hint_ut
  rw [intervalIntegral.integral_neg] at hftc
  linarith

/-- Semi-discrete moving-cell space-time conservation identity: if $u, u_t$ are jointly continuous
on $[A, B] \times [t_1, t_2]$ with $\partial_t u = u_t$ and $\partial_x (f(u)) = -u_t$, and the
moving cell endpoints $x_L(t), x_R(t) \in [A, B]$ have derivatives $\nu_L, \nu_R$ within
$[t_1, t_2]$ at $t_0$, then $t \mapsto \int_{x_L(t)}^{x_R(t)} u(x, t)\,\mathrm{d}x$ has derivative
$-\bigl(F(u(x_R(t_0), t_0); \nu_R) - F(u(x_L(t_0), t_0); \nu_L)\bigr)$ within $[t_1, t_2]$ at
$t_0$. -/
theorem hasDerivWithinAt_movingCellIntegral_conservation {f : ℝ → ℝ} {u ut : ℝ → ℝ → ℝ}
    {xL xR : ℝ → ℝ} {A B t₁ t₂ t₀ νL νR : ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc A B ×ˢ Icc t₁ t₂))
    (hut : ContinuousOn (Function.uncurry ut) (Icc A B ×ˢ Icc t₁ t₂))
    (hderiv_t : ∀ x ∈ Icc A B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ u x τ) (ut x t) (Icc t₁ t₂) t)
    (hderiv_x : ∀ x ∈ Icc A B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun y ↦ f (u y t)) (-ut x t) (Icc A B) x)
    (ht₀ : t₀ ∈ Icc t₁ t₂)
    (hxL_mem : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, xL t ∈ Icc A B)
    (hxR_mem : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, xR t ∈ Icc A B)
    (hxL : HasDerivWithinAt xL νL (Icc t₁ t₂) t₀)
    (hxR : HasDerivWithinAt xR νR (Icc t₁ t₂) t₀) :
    HasDerivWithinAt (fun t ↦ ∫ x in xL t..xR t, u x t)
      (-(modifiedFlux f νR (u (xR t₀) t₀) - modifiedFlux f νL (u (xL t₀) t₀)))
      (Icc t₁ t₂) t₀ := by
  have hleib := intervalIntegral.hasDerivWithinAt_integral_of_continuousOn
    hu hut hderiv_t ht₀ hxL_mem hxR_mem hxL hxR
  have hftc := integral_ut_eq_neg_sub_flux hut hderiv_x
    (hxL_mem.self_of_nhdsWithin ht₀) (hxR_mem.self_of_nhdsWithin ht₀) ht₀
  refine hleib.congr_deriv ?_
  rw [hftc, modifiedFlux_def, modifiedFlux_def]
  ring

/-- Guarded `derivWithin` formulation of semi-discrete moving-cell space-time conservation on a
nondegenerate time interval $[t_1, t_2]$ ($t_1 < t_2$). -/
theorem derivWithin_movingCellIntegral_conservation {f : ℝ → ℝ} {u ut : ℝ → ℝ → ℝ}
    {xL xR : ℝ → ℝ} {A B t₁ t₂ t₀ νL νR : ℝ} (ht₁₂ : t₁ < t₂)
    (hu : ContinuousOn (Function.uncurry u) (Icc A B ×ˢ Icc t₁ t₂))
    (hut : ContinuousOn (Function.uncurry ut) (Icc A B ×ˢ Icc t₁ t₂))
    (hderiv_t : ∀ x ∈ Icc A B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ u x τ) (ut x t) (Icc t₁ t₂) t)
    (hderiv_x : ∀ x ∈ Icc A B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun y ↦ f (u y t)) (-ut x t) (Icc A B) x)
    (ht₀ : t₀ ∈ Icc t₁ t₂)
    (hxL_mem : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, xL t ∈ Icc A B)
    (hxR_mem : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, xR t ∈ Icc A B)
    (hxL : HasDerivWithinAt xL νL (Icc t₁ t₂) t₀)
    (hxR : HasDerivWithinAt xR νR (Icc t₁ t₂) t₀) :
    derivWithin (fun t ↦ ∫ x in xL t..xR t, u x t) (Icc t₁ t₂) t₀ =
      -(modifiedFlux f νR (u (xR t₀) t₀) - modifiedFlux f νL (u (xL t₀) t₀)) :=
  (hasDerivWithinAt_movingCellIntegral_conservation hu hut hderiv_t hderiv_x ht₀
    hxL_mem hxR_mem hxL hxR).derivWithin (uniqueDiffOn_Icc ht₁₂ t₀ ht₀)

/-- Integrated space-time moving-cell conservation law over $[t_1, t_2]$ ($t_1 \le t_2$):
$$\int_{x_L(t_2)}^{x_R(t_2)} u(x, t_2)\,\mathrm{d}x
  = \int_{x_L(t_1)}^{x_R(t_1)} u(x, t_1)\,\mathrm{d}x
  - \int_{t_1}^{t_2} \bigl(F(u(x_R(t), t); \nu_R) - F(u(x_L(t), t); \nu_L)\bigr)\,\mathrm{d}t.$$ -/
theorem movingCellIntegral_next_eq {f : ℝ → ℝ} {u ut : ℝ → ℝ → ℝ}
    {xL xR : ℝ → ℝ} {A B t₁ t₂ νL νR : ℝ} (ht₁₂ : t₁ ≤ t₂)
    (hu : ContinuousOn (Function.uncurry u) (Icc A B ×ˢ Icc t₁ t₂))
    (hut : ContinuousOn (Function.uncurry ut) (Icc A B ×ˢ Icc t₁ t₂))
    (hderiv_t : ∀ x ∈ Icc A B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ u x τ) (ut x t) (Icc t₁ t₂) t)
    (hderiv_x : ∀ x ∈ Icc A B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun y ↦ f (u y t)) (-ut x t) (Icc A B) x)
    (hxL_mem : MapsTo xL (Icc t₁ t₂) (Icc A B))
    (hxR_mem : MapsTo xR (Icc t₁ t₂) (Icc A B))
    (hxL : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt xL νL (Icc t₁ t₂) t)
    (hxR : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt xR νR (Icc t₁ t₂) t) :
    (∫ x in xL t₂..xR t₂, u x t₂) =
      (∫ x in xL t₁..xR t₁, u x t₁) -
        ∫ t in t₁..t₂, (modifiedFlux f νR (u (xR t) t) - modifiedFlux f νL (u (xL t) t)) := by
  have hxL_cont : ContinuousOn xL (Icc t₁ t₂) := fun t ht ↦ (hxL t ht).continuousWithinAt
  have hxR_cont : ContinuousOn xR (Icc t₁ t₂) := fun t ht ↦ (hxR t ht).continuousWithinAt
  have hG_deriv : ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ ∫ x in xL τ..xR τ, u x τ)
        (-(modifiedFlux f νR (u (xR t) t) - modifiedFlux f νL (u (xL t) t))) (Icc t₁ t₂) t :=
    fun t ht ↦ hasDerivWithinAt_movingCellIntegral_conservation hu hut hderiv_t hderiv_x ht
      (eventually_mem_nhdsWithin.mono fun _ hτ ↦ hxL_mem hτ)
      (eventually_mem_nhdsWithin.mono fun _ hτ ↦ hxR_mem hτ)
      (hxL t ht) (hxR t ht)
  have hG_cont : ContinuousOn (fun τ ↦ ∫ x in xL τ..xR τ, u x τ) (Icc t₁ t₂) :=
    fun t ht ↦ (hG_deriv t ht).continuousWithinAt
  have hflux_cont : ContinuousOn
      (fun t ↦ modifiedFlux f νR (u (xR t) t) - modifiedFlux f νL (u (xL t) t)) (Icc t₁ t₂) := by
    have h1 : ContinuousOn (fun t ↦ u (xR t) t * νR) (Icc t₁ t₂) :=
      (hu.comp (hxR_cont.prodMk continuousOn_id) fun t ht ↦ ⟨hxR_mem ht, ht⟩).mul
        continuousOn_const
    have h2 : ContinuousOn (fun t ↦ u (xL t) t * νL) (Icc t₁ t₂) :=
      (hu.comp (hxL_cont.prodMk continuousOn_id) fun t ht ↦ ⟨hxL_mem ht, ht⟩).mul
        continuousOn_const
    have h3 : ContinuousOn (fun t ↦ ∫ x in xL t..xR t, ut x t) (Icc t₁ t₂) :=
      intervalIntegral.continuousOn_integral_of_continuousOn hut hxL_cont hxR_cont hxL_mem hxR_mem
    refine ((h1.sub h2).add h3).neg.congr fun t ht ↦ ?_
    dsimp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
    rw [integral_ut_eq_neg_sub_flux hut hderiv_x (hxL_mem ht) (hxR_mem ht) ht,
      modifiedFlux_def, modifiedFlux_def]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht₁₂ hG_cont
    (fun t ht ↦ ((hG_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    (hflux_cont.intervalIntegrable_of_Icc ht₁₂).neg
  rw [intervalIntegral.integral_neg] at hftc
  linarith

private lemma mapsTo_forwardLinearChar {xNode t₁ dt ν A B : ℝ}
    (hx₀ : xNode ∈ Icc A B) (hxStar : downstreamNode xNode ν dt ∈ Icc A B) :
    MapsTo (forwardLinearChar xNode t₁ ν) (Icc t₁ (t₁ + dt)) (Icc A B) := by
  intro t ht
  rw [forwardLinearChar_def]
  rw [downstreamNode_def] at hxStar
  rcases le_or_gt 0 ν with hν | hν <;> constructor <;> nlinarith [ht.1, ht.2, hx₀.1, hx₀.2,
    hxStar.1, hxStar.2]

private lemma mapsTo_backwardLinearChar {xStar t₂ dt ν A B : ℝ}
    (hxUp : xStar - ν * dt ∈ Icc A B) (hxStar : xStar ∈ Icc A B) :
    MapsTo (backwardLinearChar xStar t₂ ν) (Icc (t₂ - dt) t₂) (Icc A B) := by
  intro t ht
  rw [backwardLinearChar_def]
  rcases le_or_gt 0 ν with hν | hν <;> constructor <;> nlinarith [ht.1, ht.2, hxUp.1, hxUp.2,
    hxStar.1, hxStar.2]

/-- Semi-discrete conservation specialized to forward linear characteristics
$\tilde{x}_L(t) = x_L + \nu_L(t - t^n)$ and $\tilde{x}_R(t) = x_R + \nu_R(t - t^n)$ on
$[t^n, t^n + \Delta t]$. -/
theorem hasDerivWithinAt_forwardLinearChar_conservation {f : ℝ → ℝ} {u ut : ℝ → ℝ → ℝ}
    {A B tCurr dt t₀ xL xR νL νR : ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc A B ×ˢ Icc tCurr (tCurr + dt)))
    (hut : ContinuousOn (Function.uncurry ut) (Icc A B ×ˢ Icc tCurr (tCurr + dt)))
    (hderiv_t : ∀ x ∈ Icc A B, ∀ t ∈ Icc tCurr (tCurr + dt),
      HasDerivWithinAt (fun τ ↦ u x τ) (ut x t) (Icc tCurr (tCurr + dt)) t)
    (hderiv_x : ∀ x ∈ Icc A B, ∀ t ∈ Icc tCurr (tCurr + dt),
      HasDerivWithinAt (fun y ↦ f (u y t)) (-ut x t) (Icc A B) x)
    (ht₀ : t₀ ∈ Icc tCurr (tCurr + dt))
    (hxL₀ : xL ∈ Icc A B) (hxLStar : downstreamNode xL νL dt ∈ Icc A B)
    (hxR₀ : xR ∈ Icc A B) (hxRStar : downstreamNode xR νR dt ∈ Icc A B) :
    HasDerivWithinAt
      (fun t ↦ ∫ x in forwardLinearChar xL tCurr νL t..forwardLinearChar xR tCurr νR t, u x t)
      (-(modifiedFlux f νR (u (forwardLinearChar xR tCurr νR t₀) t₀) -
          modifiedFlux f νL (u (forwardLinearChar xL tCurr νL t₀) t₀)))
      (Icc tCurr (tCurr + dt)) t₀ :=
  hasDerivWithinAt_movingCellIntegral_conservation hu hut hderiv_t hderiv_x ht₀
    (eventually_mem_nhdsWithin.mono fun _ ht ↦ mapsTo_forwardLinearChar hxL₀ hxLStar ht)
    (eventually_mem_nhdsWithin.mono fun _ ht ↦ mapsTo_forwardLinearChar hxR₀ hxRStar ht)
    (hasDerivAt_forwardLinearChar xL tCurr νL t₀).hasDerivWithinAt
    (hasDerivAt_forwardLinearChar xR tCurr νR t₀).hasDerivWithinAt

/-- Integrated space-time conservation along forward linear characteristics from $I_j = [x_L, x_R]$
at $t^n$ to the downstream cell $I_j^* = [x_L^*, x_R^*]$ at $t^n + \Delta t$ ($\Delta t \ge 0$). -/
theorem forwardLinearChar_integral_next_eq {f : ℝ → ℝ} {u ut : ℝ → ℝ → ℝ}
    {A B tCurr dt xL xR νL νR : ℝ} (hdt : 0 ≤ dt)
    (hu : ContinuousOn (Function.uncurry u) (Icc A B ×ˢ Icc tCurr (tCurr + dt)))
    (hut : ContinuousOn (Function.uncurry ut) (Icc A B ×ˢ Icc tCurr (tCurr + dt)))
    (hderiv_t : ∀ x ∈ Icc A B, ∀ t ∈ Icc tCurr (tCurr + dt),
      HasDerivWithinAt (fun τ ↦ u x τ) (ut x t) (Icc tCurr (tCurr + dt)) t)
    (hderiv_x : ∀ x ∈ Icc A B, ∀ t ∈ Icc tCurr (tCurr + dt),
      HasDerivWithinAt (fun y ↦ f (u y t)) (-ut x t) (Icc A B) x)
    (hxL₀ : xL ∈ Icc A B) (hxLStar : downstreamNode xL νL dt ∈ Icc A B)
    (hxR₀ : xR ∈ Icc A B) (hxRStar : downstreamNode xR νR dt ∈ Icc A B) :
    (∫ x in downstreamNode xL νL dt..downstreamNode xR νR dt, u x (tCurr + dt)) =
      (∫ x in xL..xR, u x tCurr) -
        ∫ t in tCurr..(tCurr + dt),
          (modifiedFlux f νR (u (forwardLinearChar xR tCurr νR t) t) -
            modifiedFlux f νL (u (forwardLinearChar xL tCurr νL t) t)) := by
  simpa using movingCellIntegral_next_eq (by linarith) hu hut hderiv_t hderiv_x
    (mapsTo_forwardLinearChar hxL₀ hxLStar) (mapsTo_forwardLinearChar hxR₀ hxRStar)
    (fun t _ ↦ (hasDerivAt_forwardLinearChar xL tCurr νL t).hasDerivWithinAt)
    (fun t _ ↦ (hasDerivAt_forwardLinearChar xR tCurr νR t).hasDerivWithinAt)

/-- Semi-discrete conservation specialized to backward linear characteristics
$\tilde{x}_L(t) = x_L^* - \nu_L(t^{n+1} - t)$ and
$\tilde{x}_R(t) = x_R^* - \nu_R(t^{n+1} - t)$ on $[t^{n+1} - \Delta t, t^{n+1}]$. -/
theorem hasDerivWithinAt_backwardLinearChar_conservation {f : ℝ → ℝ} {u ut : ℝ → ℝ → ℝ}
    {A B tNext dt t₀ xLStar xRStar νL νR : ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc A B ×ˢ Icc (tNext - dt) tNext))
    (hut : ContinuousOn (Function.uncurry ut) (Icc A B ×ˢ Icc (tNext - dt) tNext))
    (hderiv_t : ∀ x ∈ Icc A B, ∀ t ∈ Icc (tNext - dt) tNext,
      HasDerivWithinAt (fun τ ↦ u x τ) (ut x t) (Icc (tNext - dt) tNext) t)
    (hderiv_x : ∀ x ∈ Icc A B, ∀ t ∈ Icc (tNext - dt) tNext,
      HasDerivWithinAt (fun y ↦ f (u y t)) (-ut x t) (Icc A B) x)
    (ht₀ : t₀ ∈ Icc (tNext - dt) tNext)
    (hxLUp : xLStar - νL * dt ∈ Icc A B) (hxLStar : xLStar ∈ Icc A B)
    (hxRUp : xRStar - νR * dt ∈ Icc A B) (hxRStar : xRStar ∈ Icc A B) :
    HasDerivWithinAt
      (fun t ↦ ∫ x in backwardLinearChar xLStar tNext νL t..backwardLinearChar xRStar tNext νR t,
        u x t)
      (-(modifiedFlux f νR (u (backwardLinearChar xRStar tNext νR t₀) t₀) -
          modifiedFlux f νL (u (backwardLinearChar xLStar tNext νL t₀) t₀)))
      (Icc (tNext - dt) tNext) t₀ :=
  hasDerivWithinAt_movingCellIntegral_conservation hu hut hderiv_t hderiv_x ht₀
    (eventually_mem_nhdsWithin.mono fun _ ht ↦ mapsTo_backwardLinearChar hxLUp hxLStar ht)
    (eventually_mem_nhdsWithin.mono fun _ ht ↦ mapsTo_backwardLinearChar hxRUp hxRStar ht)
    (hasDerivAt_backwardLinearChar xLStar tNext νL t₀).hasDerivWithinAt
    (hasDerivAt_backwardLinearChar xRStar tNext νR t₀).hasDerivWithinAt

/-- Integrated space-time conservation along backward linear characteristics from the upstream
traceback cell $[x_L^* - \nu_L \Delta t, x_R^* - \nu_R \Delta t]$ at $t^{n+1} - \Delta t$ to the
target cell $[x_L^*, x_R^*]$ at $t^{n+1}$ ($\Delta t \ge 0$). -/
theorem backwardLinearChar_integral_next_eq {f : ℝ → ℝ} {u ut : ℝ → ℝ → ℝ}
    {A B tNext dt xLStar xRStar νL νR : ℝ} (hdt : 0 ≤ dt)
    (hu : ContinuousOn (Function.uncurry u) (Icc A B ×ˢ Icc (tNext - dt) tNext))
    (hut : ContinuousOn (Function.uncurry ut) (Icc A B ×ˢ Icc (tNext - dt) tNext))
    (hderiv_t : ∀ x ∈ Icc A B, ∀ t ∈ Icc (tNext - dt) tNext,
      HasDerivWithinAt (fun τ ↦ u x τ) (ut x t) (Icc (tNext - dt) tNext) t)
    (hderiv_x : ∀ x ∈ Icc A B, ∀ t ∈ Icc (tNext - dt) tNext,
      HasDerivWithinAt (fun y ↦ f (u y t)) (-ut x t) (Icc A B) x)
    (hxLUp : xLStar - νL * dt ∈ Icc A B) (hxLStar : xLStar ∈ Icc A B)
    (hxRUp : xRStar - νR * dt ∈ Icc A B) (hxRStar : xRStar ∈ Icc A B) :
    (∫ x in xLStar..xRStar, u x tNext) =
      (∫ x in (xLStar - νL * dt)..(xRStar - νR * dt), u x (tNext - dt)) -
        ∫ t in (tNext - dt)..tNext,
          (modifiedFlux f νR (u (backwardLinearChar xRStar tNext νR t) t) -
            modifiedFlux f νL (u (backwardLinearChar xLStar tNext νL t) t)) := by
  simpa using movingCellIntegral_next_eq (by linarith) hu hut hderiv_t hderiv_x
    (mapsTo_backwardLinearChar hxLUp hxLStar) (mapsTo_backwardLinearChar hxRUp hxRStar)
    (fun t _ ↦ (hasDerivAt_backwardLinearChar xLStar tNext νL t).hasDerivWithinAt)
    (fun t _ ↦ (hasDerivAt_backwardLinearChar xRStar tNext νR t).hasDerivWithinAt)

end ModifiedFluxAndConservation

/-! ### 4. Forward Characteristic Non-Intersection and Burgers Shock Thresholds -/

section CharacteristicIntersection

/-- Exact criterion for interior forward-characteristic intersection: for ordered nodes
$x_L < x_R$ and positive time step $\Delta t > 0$, the linear characteristics intersect at some
intermediate time $t \in (t^n, t^n + \Delta t)$ if and only if $x_R^* - x_L^* < 0$. -/
theorem exists_mem_Ioo_forwardLinearChar_eq_iff {xL xR νL νR dt : ℝ} (tCurr : ℝ)
    (hx : xL < xR) (hdt : 0 < dt) :
    (∃ t ∈ Ioo tCurr (tCurr + dt),
        forwardLinearChar xL tCurr νL t = forwardLinearChar xR tCurr νR t) ↔
      downstreamNode xR νR dt - downstreamNode xL νL dt < 0 := by
  rw [downstreamNode_def, downstreamNode_def]
  constructor
  · rintro ⟨t, ⟨ht₁, ht₂⟩, heq⟩
    rw [forwardLinearChar_def, forwardLinearChar_def] at heq
    nlinarith
  · intro hlt
    have hν : 0 < νL - νR := by nlinarith
    refine ⟨tCurr + (xR - xL) / (νL - νR), ⟨?_, ?_⟩, ?_⟩
    · linarith [div_pos (sub_pos.mpr hx) hν]
    · have hdiv : (xR - xL) / (νL - νR) < dt := (div_lt_iff₀ hν).mpr (by linarith)
      linarith
    · rw [forwardLinearChar_def, forwardLinearChar_def]
      field_simp [hν.ne']
      ring

/-- Exact criterion for strict forward-characteristic separation on the closed slab
$[t^n, t^n + \Delta t]$: for $x_L < x_R$ and $\Delta t \ge 0$, $\tilde{x}_L(t) < \tilde{x}_R(t)$
holds for all $t \in [t^n, t^n + \Delta t]$ if and only if $0 < x_R^* - x_L^*$. -/
theorem forall_mem_Icc_forwardLinearChar_lt_iff {xL xR νL νR dt : ℝ} (tCurr : ℝ)
    (hx : xL < xR) (hdt : 0 ≤ dt) :
    (∀ t ∈ Icc tCurr (tCurr + dt),
        forwardLinearChar xL tCurr νL t < forwardLinearChar xR tCurr νR t) ↔
      0 < downstreamNode xR νR dt - downstreamNode xL νL dt := by
  constructor
  · intro h
    have hmem : tCurr + dt ∈ Icc tCurr (tCurr + dt) := ⟨by linarith, le_rfl⟩
    have hlt := h (tCurr + dt) hmem
    simpa only [forwardLinearChar_add_dt, sub_pos] using hlt
  · intro hpos t ht
    rw [downstreamNode_def, downstreamNode_def] at hpos
    rw [forwardLinearChar_def, forwardLinearChar_def]
    rcases le_or_gt 0 (νR - νL) with hν | hν <;> nlinarith [ht.1, ht.2]

/-- Single-step downstream cell-width identity for Burgers' equation on a uniform mesh:
$x_{j + 1/2}^* - x_{j - 1/2}^* = \Delta x + \frac{\Delta t}{2}(u_{j + 1} - u_{j - 1})$. -/
theorem burgers_downstream_sub_eq (dx dt : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    downstreamNode (cellRightEdge dx j)
      (rankineHugoniotSpeed burgersFlux id (u j) (u (j + 1))) dt -
    downstreamNode (cellLeftEdge dx j)
      (rankineHugoniotSpeed burgersFlux id (u (j - 1)) (u j)) dt =
      dx + dt / 2 * (u (j + 1) - u (j - 1)) := by
  rw [downstreamNode_def, downstreamNode_def, rankineHugoniotSpeed_burgersFlux,
    rankineHugoniotSpeed_burgersFlux]
  linarith [cellRightEdge_sub_cellLeftEdge dx j]

/-- Type-I Burgers troubled-cell jump bound from single-step characteristic intersection: if
$\lambda > 0$, $0 < \Delta t \le \lambda\,\Delta x$, and $x_{j + 1/2}^* - x_{j - 1/2}^* < 0$, then
$u_{j + 1} + \frac{2\Delta x}{\Delta t} < u_{j - 1}$ and
$u_{j + 1} + \frac{2}{\lambda} \le u_{j + 1} + \frac{2\Delta x}{\Delta t}$. -/
theorem burgers_troubledTypeI_bound_of_intersect {dx dt lam : ℝ} {u : ℤ → ℝ} {j : ℤ}
    (hlam : 0 < lam) (hdt : 0 < dt) (hcfl : dt ≤ lam * dx)
    (hint : downstreamNode (cellRightEdge dx j)
        (rankineHugoniotSpeed burgersFlux id (u j) (u (j + 1))) dt -
      downstreamNode (cellLeftEdge dx j)
        (rankineHugoniotSpeed burgersFlux id (u (j - 1)) (u j)) dt < 0) :
    u (j + 1) + 2 * dx / dt < u (j - 1) ∧
      u (j + 1) + 2 / lam ≤ u (j + 1) + 2 * dx / dt := by
  rw [burgers_downstream_sub_eq] at hint
  constructor
  · have h1 : 2 * dx < dt * (u (j - 1) - u (j + 1)) := by linarith
    have h2 : 2 * dx / dt < u (j - 1) - u (j + 1) := (div_lt_iff₀ hdt).mpr (by linarith)
    linarith
  · have hdiv : 2 / lam ≤ 2 * dx / dt := by
      rw [div_le_div_iff₀ hlam hdt]
      linarith
    linarith

/-- Two-step downstream cell-width identity for Burgers' equation on a uniform mesh:
$x_{j + 1/2}^{**} - x_{j - 1/2}^{**} = \Delta x + \Delta t\,(u_{j + 1} - u_{j - 1})$. -/
theorem burgers_twoStep_downstream_sub_eq (dx dt : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    twoStepDownstreamNode (cellRightEdge dx j)
      (rankineHugoniotSpeed burgersFlux id (u j) (u (j + 1))) dt -
    twoStepDownstreamNode (cellLeftEdge dx j)
      (rankineHugoniotSpeed burgersFlux id (u (j - 1)) (u j)) dt =
      dx + dt * (u (j + 1) - u (j - 1)) := by
  rw [twoStepDownstreamNode_def, twoStepDownstreamNode_def, rankineHugoniotSpeed_burgersFlux,
    rankineHugoniotSpeed_burgersFlux]
  linarith [cellRightEdge_sub_cellLeftEdge dx j]

/-- Higher-order SSP Runge–Kutta two-step Burgers troubled-cell jump bound: if $\lambda > 0$,
$0 < \Delta t \le \lambda\,\Delta x$, and $x_{j + 1/2}^{**} - x_{j - 1/2}^{**} < 0$, then
$u_{j + 1} + \frac{\Delta x}{\Delta t} < u_{j - 1}$ and
$u_{j + 1} + \frac{1}{\lambda} \le u_{j + 1} + \frac{\Delta x}{\Delta t}$. -/
theorem burgers_twoStep_bound_of_intersect {dx dt lam : ℝ} {u : ℤ → ℝ} {j : ℤ}
    (hlam : 0 < lam) (hdt : 0 < dt) (hcfl : dt ≤ lam * dx)
    (hint : twoStepDownstreamNode (cellRightEdge dx j)
        (rankineHugoniotSpeed burgersFlux id (u j) (u (j + 1))) dt -
      twoStepDownstreamNode (cellLeftEdge dx j)
        (rankineHugoniotSpeed burgersFlux id (u (j - 1)) (u j)) dt < 0) :
    u (j + 1) + dx / dt < u (j - 1) ∧
      u (j + 1) + 1 / lam ≤ u (j + 1) + dx / dt := by
  rw [burgers_twoStep_downstream_sub_eq] at hint
  constructor
  · have h1 : dx < dt * (u (j - 1) - u (j + 1)) := by linarith
    have h2 : dx / dt < u (j - 1) - u (j + 1) := (div_lt_iff₀ hdt).mpr (by linarith)
    linarith
  · have hdiv : 1 / lam ≤ dx / dt := by
      rw [div_le_div_iff₀ hlam hdt]
      linarith
    linarith

end CharacteristicIntersection

/-! ### 5. Exact Analytical Benchmarks and Characteristic-Constancy Repair -/

section AnalyticalBenchmarks

/-- Smooth global exact solution
$u(x, t) = \frac{e^{-t}}{\cos^2(x / 2) + e^{-2 t} \sin^2(x / 2)}$ of the variable-coefficient
conservation law $u_t + (\sin(x)\,u)_x = 0$ with $u(x, 0) = 1$. -/
noncomputable def varCoeffExactSol (x t : ℝ) : ℝ :=
  Real.exp (-t) / (Real.cos (x / 2) ^ 2 + Real.exp (-2 * t) * Real.sin (x / 2) ^ 2)

theorem varCoeffExactSol_def (x t : ℝ) :
    varCoeffExactSol x t =
      Real.exp (-t) / (Real.cos (x / 2) ^ 2 + Real.exp (-2 * t) * Real.sin (x / 2) ^ 2) :=
  rfl

private lemma varCoeffExactSol_denom_pos (x t : ℝ) :
    0 < Real.cos (x / 2) ^ 2 + Real.exp (-2 * t) * Real.sin (x / 2) ^ 2 := by
  by_cases hc : Real.cos (x / 2) = 0
  · have hs : Real.sin (x / 2) ^ 2 = 1 := by
      linarith [Real.cos_sq_add_sin_sq (x / 2), show Real.cos (x / 2) ^ 2 = 0 by simp [hc]]
    rw [hc, hs]; simp [Real.exp_pos]
  · have hc_pos : 0 < Real.cos (x / 2) ^ 2 := sq_pos_of_ne_zero hc
    have hs_nonneg : 0 ≤ Real.exp (-2 * t) * Real.sin (x / 2) ^ 2 := by positivity
    linarith

/-- Strict positivity of `varCoeffExactSol` on all of $\mathbb{R} \times \mathbb{R}$. -/
theorem varCoeffExactSol_pos (x t : ℝ) : 0 < varCoeffExactSol x t :=
  div_pos (Real.exp_pos (-t)) (varCoeffExactSol_denom_pos x t)

/-- Initial-value identity $u(x, 0) = 1$ for `varCoeffExactSol`. -/
@[simp, grind =]
theorem varCoeffExactSol_zero_right (x : ℝ) : varCoeffExactSol x 0 = 1 := by
  rw [varCoeffExactSol_def]
  simp [Real.cos_sq_add_sin_sq]

/-- Spatial $2\pi$-periodicity of `varCoeffExactSol`. -/
theorem varCoeffExactSol_periodic (x t : ℝ) :
    varCoeffExactSol (x + 2 * Real.pi) t = varCoeffExactSol x t := by
  have harg : (x + 2 * Real.pi) / 2 = x / 2 + Real.pi := by ring
  rw [varCoeffExactSol_def, varCoeffExactSol_def, harg, Real.cos_add_pi, Real.sin_add_pi]
  ring

/-- Away from zeros of $\sin(x)$, `varCoeffExactSol` agrees with the arctangent formula
$\sin(2 \arctan(e^{-t} \tan(x / 2))) / \sin(x)$. -/
theorem varCoeffExactSol_eq_sin_two_arctan {x : ℝ} (t : ℝ) (hsin : Real.sin x ≠ 0) :
    varCoeffExactSol x t =
      Real.sin (2 * Real.arctan (Real.exp (-t) * Real.tan (x / 2))) / Real.sin x := by
  have hx2 : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    conv_lhs => rw [show x = 2 * (x / 2) by ring]
    exact Real.sin_two_mul (x / 2)
  have hsin_half : Real.sin (x / 2) ≠ 0 := by
    intro hs; apply hsin; rw [hx2, hs]; ring
  have hcos_half : Real.cos (x / 2) ≠ 0 := by
    intro hc; apply hsin; rw [hx2, hc]; ring
  set w : ℝ := Real.exp (-t) * Real.tan (x / 2)
  have h1w : 0 < 1 + w ^ 2 := by positivity
  have hsin2 : Real.sin (2 * Real.arctan w) = 2 * w / (1 + w ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    calc 2 * (w / √(1 + w ^ 2)) * (1 / √(1 + w ^ 2))
        = 2 * w / (√(1 + w ^ 2) * √(1 + w ^ 2)) := by ring
      _ = 2 * w / (1 + w ^ 2) := by rw [Real.mul_self_sqrt h1w.le]
  have hden : Real.cos (x / 2) ^ 2 + Real.exp (-2 * t) * Real.sin (x / 2) ^ 2 ≠ 0 :=
    (varCoeffExactSol_denom_pos x t).ne'
  rw [hsin2, hx2, varCoeffExactSol_def]
  dsimp only [w]
  rw [Real.tan_eq_sin_div_cos]
  have hexp_sq : Real.exp (-t) ^ 2 = Real.exp (-(t * 2)) := by
    rw [sq, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  field_simp [hcos_half, hsin_half, hden, h1w.ne']
  rw [hexp_sq]

/-- Global classical conservation law $u_t + (\sin(x)\,u)_x = 0$ on $\mathbb{R} \times \mathbb{R}$
for `varCoeffExactSol`. -/
theorem varCoeffExactSol_pde (x t : ℝ) :
    let D := Real.cos (x / 2) ^ 2 + Real.exp (-2 * t) * Real.sin (x / 2) ^ 2
    let ut := Real.exp (-t) * (Real.exp (-2 * t) * Real.sin (x / 2) ^ 2 - Real.cos (x / 2) ^ 2) /
      D ^ 2
    HasDerivAt (fun τ ↦ varCoeffExactSol x τ) ut t ∧
      HasDerivAt (fun y ↦ Real.sin y * varCoeffExactSol y t) (-ut) x ∧
      deriv (fun τ ↦ varCoeffExactSol x τ) t +
        deriv (fun y ↦ Real.sin y * varCoeffExactSol y t) x = 0 := by
  dsimp only
  set c : ℝ := Real.cos (x / 2)
  set s : ℝ := Real.sin (x / 2)
  set D : ℝ := c ^ 2 + Real.exp (-2 * t) * s ^ 2
  have hD : D ≠ 0 := (varCoeffExactSol_denom_pos x t).ne'
  have hd_exp1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t :=
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg).congr_deriv (by ring)
  have hd_exp2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-2 * τ)) (-2 * Real.exp (-2 * t)) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ -2 * τ) (-2) t :=
      ((hasDerivAt_id' t).const_mul (-2 : ℝ)).congr_deriv (by ring)
    exact ((Real.hasDerivAt_exp (-2 * t)).comp t hlin).congr_deriv (by ring)
  have hd_D_t : HasDerivAt (fun τ : ℝ ↦ c ^ 2 + Real.exp (-2 * τ) * s ^ 2)
      ((-2 * Real.exp (-2 * t)) * s ^ 2) t :=
    (hd_exp2.mul_const (s ^ 2)).const_add (c ^ 2)
  have hd_time : HasDerivAt (fun τ ↦ varCoeffExactSol x τ)
      (Real.exp (-t) * (Real.exp (-2 * t) * s ^ 2 - c ^ 2) / D ^ 2) t :=
    (hd_exp1.div hd_D_t hD).congr_deriv (by dsimp only [D]; ring)
  have hd_half : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2) x :=
    ((hasDerivAt_id' x).div_const 2).congr_deriv (by ring)
  have hd_cos_sq : HasDerivAt (fun y : ℝ ↦ Real.cos (y / 2) ^ 2) (-c * s) x := by
    refine (HasDerivAt.fun_pow (HasDerivAt.cos hd_half) 2).congr_deriv ?_
    change ((2 : ℕ) : ℝ) * c ^ 1 * (-s * (1 / 2)) = -c * s
    push_cast
    ring
  have hd_sin_sq : HasDerivAt (fun y : ℝ ↦ Real.sin (y / 2) ^ 2) (c * s) x := by
    refine (HasDerivAt.fun_pow (HasDerivAt.sin hd_half) 2).congr_deriv ?_
    change ((2 : ℕ) : ℝ) * s ^ 1 * (c * (1 / 2)) = c * s
    push_cast
    ring
  have hd_D_x : HasDerivAt
      (fun y : ℝ ↦ Real.cos (y / 2) ^ 2 + Real.exp (-2 * t) * Real.sin (y / 2) ^ 2)
      ((Real.exp (-2 * t) - 1) * c * s) x :=
    (hd_cos_sq.add (hd_sin_sq.const_mul (Real.exp (-2 * t)))).congr_deriv (by ring)
  have hd_num_x : HasDerivAt (fun y : ℝ ↦ Real.sin y * Real.exp (-t))
      (Real.cos x * Real.exp (-t)) x :=
    (Real.hasDerivAt_sin x).mul_const (Real.exp (-t))
  have hsin_x : Real.sin x = 2 * s * c := by
    conv_lhs => rw [show x = 2 * (x / 2) by ring]
    simpa [c, s] using Real.sin_two_mul (x / 2)
  have hcos_x : Real.cos x = c ^ 2 - s ^ 2 := by
    conv_lhs => rw [show x = 2 * (x / 2) by ring]
    simpa [c, s] using Real.cos_two_mul' (x / 2)
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (x / 2)
  have hd_space : HasDerivAt (fun y ↦ Real.sin y * varCoeffExactSol y t)
      (-(Real.exp (-t) * (Real.exp (-2 * t) * s ^ 2 - c ^ 2) / D ^ 2)) x := by
    have hq : HasDerivAt (fun y ↦ Real.sin y * varCoeffExactSol y t) _ x :=
      (hd_num_x.div hd_D_x hD).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by
          change Real.sin y * varCoeffExactSol y t =
            Real.sin y * Real.exp (-t) /
              (Real.cos (y / 2) ^ 2 + Real.exp (-2 * t) * Real.sin (y / 2) ^ 2)
          rw [varCoeffExactSol_def, mul_div_assoc])
    refine hq.congr_deriv ?_
    rw [hsin_x, hcos_x]
    dsimp only [D]
    have hnum : (c ^ 2 - s ^ 2) * Real.exp (-t) * (c ^ 2 + Real.exp (-2 * t) * s ^ 2) -
        2 * s * c * Real.exp (-t) * ((Real.exp (-2 * t) - 1) * c * s) =
        Real.exp (-t) * (c ^ 2 - Real.exp (-2 * t) * s ^ 2) * (c ^ 2 + s ^ 2) := by ring
    rw [hnum, hcs_sq, mul_one]
    ring
  refine ⟨hd_time, hd_space, ?_⟩
  rw [hd_time.deriv, hd_space.deriv, add_neg_cancel]

/-- Along an exact forward characteristic $\tilde{x}(t) = x_0 + u_0 (t - t^n)$ of Burgers' equation
where $u(\tilde{x}(t), t) = u_0$, the modified flux evaluates to $-u_0^2 / 2$. -/
theorem burgers_modifiedFlux_along_exactChar_eq {u : ℝ → ℝ → ℝ} {x₀ tCurr u₀ t : ℝ}
    (hu : u (forwardLinearChar x₀ tCurr u₀ t) t = u₀) :
    modifiedFlux burgersFlux u₀ (u (forwardLinearChar x₀ tCurr u₀ t) t) = -u₀ ^ 2 / 2 := by
  rw [hu, modifiedFlux_def, burgersFlux_def]; ring

/-- Erratum disproof: for the smooth initial datum $u_0(x) = \sin(x)$ at $x_0 = \pi / 2$
($u_0 = \sin(\pi / 2) = 1$), the modified Burgers flux along the exact forward characteristic
equals $-1 / 2 \neq 0$, refuting the literal prose claim that the modified flux vanishes. -/
theorem not_burgers_modifiedFlux_along_exactChar_eq_zero :
    modifiedFlux burgersFlux (Real.sin (Real.pi / 2)) (Real.sin (Real.pi / 2)) = -1 / 2 ∧
      modifiedFlux burgersFlux (Real.sin (Real.pi / 2)) (Real.sin (Real.pi / 2)) ≠ 0 := by
  rw [Real.sin_pi_div_two, modifiedFlux_def, burgersFlux_def]
  norm_num

/-- Sharp repaired constancy theorem: along any exact forward Burgers characteristic where
$u(\tilde{x}(t), t) = u_0$ for all $t$, the modified flux has identically zero time derivative
everywhere. -/
theorem hasDerivAt_burgers_modifiedFlux_along_exactChar_zero {u : ℝ → ℝ → ℝ}
    {x₀ tCurr u₀ : ℝ}
    (hu : ∀ t : ℝ, u (forwardLinearChar x₀ tCurr u₀ t) t = u₀) (t₀ : ℝ) :
    HasDerivAt
      (fun t ↦ modifiedFlux burgersFlux u₀ (u (forwardLinearChar x₀ tCurr u₀ t) t))
      0 t₀ := by
  have heq : (fun t ↦ modifiedFlux burgersFlux u₀ (u (forwardLinearChar x₀ tCurr u₀ t) t)) =
      fun _ ↦ -u₀ ^ 2 / 2 :=
    funext fun t ↦ burgers_modifiedFlux_along_exactChar_eq (hu t)
  rw [heq]
  exact hasDerivAt_const t₀ (-u₀ ^ 2 / 2)

/-- Discontinuous Riemann shock initial datum for Burgers' equation: $u_0(x) = 4$ for $x \le 0$ and
$u_0(x) = 0$ for $x > 0$. -/
noncomputable def burgersRiemannShockInit (x : ℝ) : ℝ :=
  if x ≤ 0 then 4 else 0

theorem burgersRiemannShockInit_def (x : ℝ) :
    burgersRiemannShockInit x = if x ≤ 0 then 4 else 0 :=
  rfl

@[simp, grind =]
theorem burgersRiemannShockInit_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    burgersRiemannShockInit x = 4 := by
  simp [burgersRiemannShockInit, hx]

@[simp, grind =]
theorem burgersRiemannShockInit_of_pos {x : ℝ} (hx : 0 < x) :
    burgersRiemannShockInit x = 0 := by
  simp [burgersRiemannShockInit, not_le.mpr hx]

/-- Discontinuous Riemann rarefaction initial datum for Burgers' equation: $u_0(x) = -2$ for
$x \le 0$ and $u_0(x) = 2$ for $x > 0$. -/
noncomputable def burgersRiemannRarefactionInit (x : ℝ) : ℝ :=
  if x ≤ 0 then -2 else 2

theorem burgersRiemannRarefactionInit_def (x : ℝ) :
    burgersRiemannRarefactionInit x = if x ≤ 0 then -2 else 2 :=
  rfl

@[simp, grind =]
theorem burgersRiemannRarefactionInit_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    burgersRiemannRarefactionInit x = -2 := by
  simp [burgersRiemannRarefactionInit, hx]

@[simp, grind =]
theorem burgersRiemannRarefactionInit_of_pos {x : ℝ} (hx : 0 < x) :
    burgersRiemannRarefactionInit x = 2 := by
  simp [burgersRiemannRarefactionInit, not_le.mpr hx]

/-- Exact Rankine–Hugoniot propagation speed $\nu = 2$ of the $(4, 0)$ Burgers shock. -/
theorem rankineHugoniotSpeed_burgers_four_zero :
    rankineHugoniotSpeed burgersFlux id 4 0 = 2 := by
  rw [rankineHugoniotSpeed_burgersFlux]; norm_num

private lemma integral_step_four_zero {a s b : ℝ} (has : a ≤ s) (hsb : s ≤ b) :
    (∫ x in a..b, (if x ≤ s then (4 : ℝ) else 0)) = 4 * (s - a) := by
  have heq1 : EqOn (fun x : ℝ ↦ if x ≤ s then (4 : ℝ) else 0) (fun _ ↦ 4) (uIoc a s) := by
    rw [uIoc_of_le has]
    intro x hx
    simp only [hx.2, ↓reduceIte]
  have heq2 : EqOn (fun x : ℝ ↦ if x ≤ s then (4 : ℝ) else 0) (fun _ ↦ 0) (uIoc s b) := by
    rw [uIoc_of_le hsb]
    intro x hx
    simp only [not_le.mpr hx.1, ↓reduceIte]
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ if x ≤ s then (4 : ℝ) else 0) volume a s :=
    intervalIntegrable_const.congr heq1.symm
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ if x ≤ s then (4 : ℝ) else 0) volume s b :=
    intervalIntegrable_const.congr heq2.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    intervalIntegral.integral_congr_ae (Eventually.of_forall heq1),
    intervalIntegral.integral_congr_ae (Eventually.of_forall heq2)]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Exact integral Rankine–Hugoniot mass balance on $[-\pi, \pi]$ for the propagating Burgers shock
$u(x, t) = 4 \cdot \mathbf{1}_{(-\infty, 2 t]}(x)$ whenever $0 \le t$ and $2 t \le \pi$. -/
theorem burgersRiemannShock_integral_conservation {t : ℝ} (ht : 0 ≤ t) (htpi : 2 * t ≤ Real.pi) :
    (∫ x in (-Real.pi)..Real.pi, (if x ≤ 2 * t then (4 : ℝ) else 0)) -
      (∫ x in (-Real.pi)..Real.pi, burgersRiemannShockInit x) =
      -(burgersFlux 0 - burgersFlux 4) * t := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 := integral_step_four_zero (a := -Real.pi) (s := 2 * t) (b := Real.pi)
    (by linarith) htpi
  have h2 := integral_step_four_zero (a := -Real.pi) (s := 0) (b := Real.pi)
    (by linarith) hpi.le
  simp_rw [burgersRiemannShockInit_def]
  rw [h1, h2, burgersFlux_def, burgersFlux_def]
  ring

/-- For the Burgers Riemann shock initial datum `burgersRiemannShockInit` on a uniform grid of mesh
width $\Delta x > 0$, whenever $\Delta t > \Delta x / 2$, the forward Rankine–Hugoniot
characteristics originating from the boundaries of cell $0$ intersect strictly inside
$(t^n, t^n + \Delta t)$. -/
theorem burgersRiemannShockInit_intersect_of_half_dx_lt_dt {dx dt : ℝ} (tCurr : ℝ)
    (hdx : 0 < dx) (hdt : dx / 2 < dt) :
    let u := cellAverageInt dx burgersRiemannShockInit
    ∃ t ∈ Ioo tCurr (tCurr + dt),
      forwardLinearChar (cellLeftEdge dx 0) tCurr
        (rankineHugoniotSpeed burgersFlux id (u (-1)) (u 0)) t =
      forwardLinearChar (cellRightEdge dx 0) tCurr
        (rankineHugoniotSpeed burgersFlux id (u 0) (u 1)) t := by
  dsimp only
  have hdt_pos : 0 < dt := by linarith
  rw [exists_mem_Ioo_forwardLinearChar_eq_iff tCurr (cellLeftEdge_lt_cellRightEdge hdx 0) hdt_pos]
  have hsub := burgers_downstream_sub_eq dx dt (cellAverageInt dx burgersRiemannShockInit) 0
  rw [zero_add, zero_sub] at hsub
  rw [hsub]
  have hu_neg1 : cellAverageInt dx burgersRiemannShockInit (-1) = 4 := by
    rw [cellAverageInt_def]
    have hle : cellLeftEdge dx (-1) ≤ cellRightEdge dx (-1) :=
      (cellLeftEdge_lt_cellRightEdge hdx (-1)).le
    have heq : EqOn burgersRiemannShockInit (fun _ ↦ 4)
        (uIoc (cellLeftEdge dx (-1)) (cellRightEdge dx (-1))) := by
      rw [uIoc_of_le hle]
      intro x hx
      refine burgersRiemannShockInit_of_nonpos (hx.2.trans ?_)
      rw [cellRightEdge_def]; push_cast; linarith
    rw [intervalIntegral.integral_congr_ae (Eventually.of_forall heq),
      intervalIntegral.integral_const, cellRightEdge_sub_cellLeftEdge, smul_eq_mul, smul_eq_mul,
      inv_mul_cancel_left₀ hdx.ne']
  have hu_pos1 : cellAverageInt dx burgersRiemannShockInit 1 = 0 := by
    rw [cellAverageInt_def]
    have hle : cellLeftEdge dx 1 ≤ cellRightEdge dx 1 :=
      (cellLeftEdge_lt_cellRightEdge hdx 1).le
    have heq : EqOn burgersRiemannShockInit (fun _ ↦ 0)
        (uIoc (cellLeftEdge dx 1) (cellRightEdge dx 1)) := by
      rw [uIoc_of_le hle]
      intro x hx
      refine burgersRiemannShockInit_of_pos (lt_of_le_of_lt ?_ hx.1)
      rw [cellLeftEdge_def]; push_cast; linarith
    rw [intervalIntegral.integral_congr_ae (Eventually.of_forall heq)]
    simp
  rw [hu_neg1, hu_pos1]
  linarith

/-- Spatial monotonicity of the Burgers Riemann rarefaction datum `burgersRiemannRarefactionInit`.
-/
theorem monotone_burgersRiemannRarefactionInit : Monotone burgersRiemannRarefactionInit := by
  intro x y hxy
  by_cases hy : y ≤ 0
  · rw [burgersRiemannRarefactionInit_of_nonpos (hxy.trans hy),
      burgersRiemannRarefactionInit_of_nonpos hy]
  · rw [burgersRiemannRarefactionInit_of_pos (not_le.mp hy)]
    by_cases hx : x ≤ 0
    · rw [burgersRiemannRarefactionInit_of_nonpos hx]; norm_num
    · rw [burgersRiemannRarefactionInit_of_pos (not_le.mp hx)]

private lemma monotone_cellAverageInt_of_monotone {dx : ℝ} {u₀ : ℝ → ℝ}
    (hdx : 0 < dx) (hu₀ : Monotone u₀) :
    Monotone (cellAverageInt dx u₀) := by
  refine monotone_int_of_le_succ fun j ↦ ?_
  rw [cellAverageInt_def, cellAverageInt_def, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hdx.le)
  have hL : cellLeftEdge dx (j + 1) = cellLeftEdge dx j + dx := by
    rw [cellLeftEdge_def, cellLeftEdge_def, Int.cast_add, Int.cast_one]; ring
  have hR : cellRightEdge dx (j + 1) = cellRightEdge dx j + dx := by
    rw [cellRightEdge_def, cellRightEdge_def, Int.cast_add, Int.cast_one]; ring
  rw [hL, hR, ← intervalIntegral.integral_comp_add_right u₀ dx]
  exact intervalIntegral.integral_mono (cellLeftEdge_lt_cellRightEdge hdx j).le
    hu₀.intervalIntegrable
    (hu₀.comp (monotone_id.add_const dx)).intervalIntegrable
    fun x ↦ hu₀ (by linarith)

/-- Unconditional forward-characteristic non-intersection for `burgersRiemannRarefactionInit`:
for every mesh width $\Delta x > 0$, every time step $\Delta t \ge 0$ (arbitrarily large CFL),
every cell $j \in \mathbb{Z}$, and every $t \in [t^n, t^n + \Delta t]$, the left and right forward
Rankine–Hugoniot characteristics remain strictly ordered ($\tilde{x}_{j - 1/2}(t) <
\tilde{x}_{j + 1/2}(t)$). -/
theorem burgersRiemannRarefactionInit_forwardLinearChar_lt {dx dt : ℝ} (tCurr : ℝ)
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (j : ℤ) :
    let u := cellAverageInt dx burgersRiemannRarefactionInit
    ∀ t ∈ Icc tCurr (tCurr + dt),
      forwardLinearChar (cellLeftEdge dx j) tCurr
        (rankineHugoniotSpeed burgersFlux id (u (j - 1)) (u j)) t <
      forwardLinearChar (cellRightEdge dx j) tCurr
        (rankineHugoniotSpeed burgersFlux id (u j) (u (j + 1))) t := by
  dsimp only
  rw [forall_mem_Icc_forwardLinearChar_lt_iff tCurr (cellLeftEdge_lt_cellRightEdge hdx j) hdt,
    burgers_downstream_sub_eq]
  have hmono := monotone_cellAverageInt_of_monotone hdx monotone_burgersRiemannRarefactionInit
  have hle : cellAverageInt dx burgersRiemannRarefactionInit (j - 1) ≤
      cellAverageInt dx burgersRiemannRarefactionInit (j + 1) :=
    hmono (by omega)
  nlinarith

end AnalyticalBenchmarks

end Papers.arxiv_2405_09835
