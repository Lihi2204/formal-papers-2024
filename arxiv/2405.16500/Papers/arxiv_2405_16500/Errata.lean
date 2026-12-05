module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sushil Chhetri, Krishna Kiran Vamsi Dasu, K
   N Kavya, Sharath B N, Uma Shankar S, Somashekar N, Vineet Kumar Chadda, "Optimal Intervention
   Strategies and Cost-effectiveness Analysis study of Tuberculosis with reference to TPT,
   Malnutrition and Diabetes Management", arXiv:2405.16500, https://arxiv.org/abs/2405.16500.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16500.Defs
public import Papers.arxiv_2405_16500.Model
public import Papers.arxiv_2405_16500.CostEffectiveness
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compiled-Source Discrepancy Witnesses for `arXiv:2405.16500`

This module formalizes exact counterexamples and mathematical discrepancies identified against the
compiled text of `main.tex` (`arXiv:2405.16500`), instantiated on
the paper's genuine epidemiological parameters (`table2TBParams`), state trajectories
(`EuclideanSpace ℝ (Fin 5)`), initial vectors (`table2ScaledInitialState`, `table2InitialState`),
control objective weights (`table2CostWeights`), Pontryagin Hamiltonian, and 2025 cost-effectiveness
tables, proved under standard Lean axioms.

## Main declarations

- **Section 2.1 (`\label{th1}`)**: `tbNaiveRegion`, `tbNaiveRegion_def`, `mem_tbNaiveRegion_iff`,
  `tbNaiveRegion_unbounded`, `tbNaiveRegion_not_positivelyInvariant`,
  `table2_totalPop_deriv_strict_ineq`, `table2_globalSolution_ne_exp_formula`,
  `table2_totalPop_ne_exp_formula`.
- **Section 2.2 (`E_0`)**: `tbDriftVF_table2DFE_coord2_pos`.
- **Section 2.4 (next-generation matrix sign)**: `table2_ngm_largest_eigenvalue_zero`,
  `table2_ngm_sign_discrepancy`.
- **Section 2.5 (`\label{th2}`, `\label{th3}`)**: `th2_discontinuous_counterexample`,
  `th3_full_domain_counterexample`.
- **Section 3.2 (`\label{eq:sec11equ44}`)**: `tbPaperAdjointTT_RHS`, `tbPaperAdjointTT_RHS_def`,
  `tbPaperAdjointTT_RHS_apply`, `hasDerivAt_pontryaginHamiltonian_coord3`,
  `table2_adjointTT_discrepancy`.
- **Section 4 (initial population, pseudo-prevalence, incidence)**: `table2InitialState_sum_eq`,
  `table2_incidence_factor365_and_mismatch`.
- **Section 5 (scaled 2025 CEA tables)**: `table_2025_cea_discrepancies`.

## Source correspondence

- Section 2.1 (`main.tex:228-257`, `\label{th1}`): omission of componentwise nonnegativity from
  `Ω` leaves the set unbounded and not positively invariant; integrating `dN/dt ≤ b - ω N` yields
  an inequality rather than `N(t) = b/ω + C e^{-ω t}`.
- Section 2.2 (`main.tex:261-264`): at `E_0 = (b/(λ_1+μ_1), 0, 0, 0, 0)`, the third drift
  component (`dT_d/dt`) equals `2524611 / 8380 > 0` for `table2TBParams`.
- Section 2.4 (`main.tex:314-317`): with the paper's `dI/dt = F + V` sign convention, `F_j V_j⁻¹`
  at `E_0` has largest eigenvalue `0` rather than `R_0 > 1`, whereas `-F_j V_j⁻¹` attains `R_0`.
- Section 2.5 (`main.tex:329-344`, `\label{th2}`, `\label{th3}`): `\label{th2}` omits `t`-continuity
  of `f`, admitting no solution for `f(t, x) = if t < 0 then -1 else 1`; `\label{th3}` claims
  existence on the full box `|t - t_0| ≤ a`, which fails on `|t| ≤ 1, ‖x - x_0‖ ≤ 1` at
  `table2ScaledInitialState`.
- Section 3.2 (`main.tex:548`, `\label{eq:sec11equ44}`): the stated `λ_{T_t}` adjoint equation
  omits `+ λ_{T_d} λ_6` inside the negated braces, differing from `-∂H/∂T_t` by `-891 / 10000`
  at `lam = e_2`, `u = 0`.
- Section 4 (`main.tex:627-638, 848, 856`): the Table 2 compartment sum is `1125152820 ≠ 1.1e9`,
  the stated incidence formulas at line 848 and line 856 differ by a factor of `365`, and none of
  the four formula/denominator combinations equals `183.5 / 100000`.
- Section 5 (`main.tex:1139-1140, 1161-1167, 1180, 1190`): the unrounded scaled `TPT_MN` averted
  cases is `< 1.2992` (printed `1.2999`), the unrounded `TPT_MN_D` ICER is `< 1.19` (printed
  `1.190`), and the ICER computed directly from the printed rounded entries is `81 / 68 > 1.19`.
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_2405_16500

/-! ## §2.1 Naive Upper-Bound Region, Positive Invariance, and Total Population -/

section Section2_1

/-- Naive feasible set `{x | ∑ i, x i ≤ p.b / p.omega}` omitting componentwise nonnegativity. -/
def tbNaiveRegion (p : TBParams) : Set (EuclideanSpace ℝ (Fin 5)) :=
  {x | ∑ i, x i ≤ p.b / p.omega}

/-- Defining equality for `tbNaiveRegion`. -/
theorem tbNaiveRegion_def (p : TBParams) :
    tbNaiveRegion p = {x | ∑ i, x i ≤ p.b / p.omega} := rfl

/-- Coordinatewise membership characterization for `tbNaiveRegion`. -/
@[simp, grind =]
theorem mem_tbNaiveRegion_iff {p : TBParams} {x : EuclideanSpace ℝ (Fin 5)} :
    x ∈ tbNaiveRegion p ↔ ∑ i, x i ≤ p.b / p.omega := Iff.rfl

/-- Without componentwise nonnegativity, `tbNaiveRegion table2TBParams` is unbounded in norm. -/
theorem tbNaiveRegion_unbounded :
    ∀ R : ℝ, ∃ x ∈ tbNaiveRegion table2TBParams, R < ‖x‖ := by
  intro R
  let x : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![-(|R| + 1), |R| + 1, 0, 0, 0]
  refine ⟨x, ?_, ?_⟩
  · rw [mem_tbNaiveRegion_iff, Fin.sum_univ_five]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons,
      Matrix.head_cons, table2TBParams_b, table2TBParams_omega]
    norm_num
  · have hk := PiLp.norm_apply_le x 1
    rw [Real.norm_eq_abs] at hk
    have hx1 : x 1 = |R| + 1 := rfl
    rw [hx1, abs_of_pos (by positivity)] at hk
    linarith [le_abs_self R]

/-- Without componentwise nonnegativity, `tbNaiveRegion table2TBParams` is not positively
invariant under local `C¹` solutions of `x' = tbDriftVF table2TBParams (x t)`. -/
theorem tbNaiveRegion_not_positivelyInvariant :
    ∃ x₀ ∈ tbNaiveRegion table2TBParams, ∃ x : ℝ → EuclideanSpace ℝ (Fin 5), ∃ δ > 0,
      ContDiffOn ℝ 1 x (Icc (-δ) δ) ∧ x 0 = x₀ ∧
      (∀ t ∈ Ioo (-δ) δ, HasDerivAt x (tbDriftVF table2TBParams (x t)) t) ∧
      ∃ t ∈ Ioo 0 δ, x t ∉ tbNaiveRegion table2TBParams := by
  let x₀ : EuclideanSpace ℝ (Fin 5) :=
    WithLp.toLp 2 ![table2TBParams.b / table2TBParams.omega + 1000, 0, -1000, 0, 0]
  have hx₀_sum : ∑ i, x₀ i = table2TBParams.b / table2TBParams.omega := by
    rw [Fin.sum_univ_five]
    change (table2TBParams.b / table2TBParams.omega + 1000) + 0 + (-1000) + 0 + 0 = _
    ring
  have hx₀_mem : x₀ ∈ tbNaiveRegion table2TBParams := by
    rw [mem_tbNaiveRegion_iff, hx₀_sum]
  have hx₀_drift_pos : 0 < ∑ i, tbDriftVF table2TBParams x₀ i := by
    rw [tbDriftVF_sum]
    have h0 : x₀ 0 = table2TBParams.b / table2TBParams.omega + 1000 := rfl
    have h1 : x₀ 1 = 0 := rfl
    have h2 : x₀ 2 = -1000 := rfl
    have h3 : x₀ 3 = 0 := rfl
    have h4 : x₀ 4 = 0 := rfl
    rw [h0, h1, h2, h3, h4]
    simp only [table2TBParams_b, table2TBParams_omega, table2TBParams_mu1, table2TBParams_mu2,
      table2TBParams_mu3, table2TBParams_sigma, table2TBParams_mu4, table2TBParams_mu5]
    norm_num
  obtain ⟨δ, hδ_pos, -, x, hx_c1, hx0, -, -, hx_deriv, -⟩ :=
    tbUncontrolled_local_existence_uniqueness table2TBParams 0 x₀ zero_lt_one zero_lt_one
  simp only [zero_sub, zero_add] at hx_c1 hx_deriv
  refine ⟨x₀, hx₀_mem, x, δ, hδ_pos, hx_c1, hx0, hx_deriv, ?_⟩
  let S : ℝ → ℝ := fun t ↦ ∑ i, x t i
  have hS_deriv : HasDerivAt S (∑ i, tbDriftVF table2TBParams x₀ i) 0 := by
    have hx_at0 : HasDerivAt x (tbDriftVF table2TBParams x₀) 0 := by
      simpa only [hx0] using hx_deriv 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt 0 hx_at0
  have hslope : Tendsto (slope S 0) (𝓝[Ioi 0] 0)
      (𝓝 (∑ i, tbDriftVF table2TBParams x₀ i)) :=
    (hasDerivAt_iff_tendsto_slope.mp hS_deriv).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))
  have hev_pos : ∀ᶠ t in 𝓝[Ioi 0] 0, 0 < slope S 0 t :=
    hslope.eventually (Ioi_mem_nhds hx₀_drift_pos)
  have hev_Ioo : ∀ᶠ t in 𝓝[Ioi 0] 0, t ∈ Ioo 0 δ :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hδ_pos))
      fun _ ht ↦ ⟨ht.1, ht.2⟩
  obtain ⟨t, ht_Ioo, ht_pos⟩ := (hev_Ioo.and hev_pos).exists
  have hSt_gt : S 0 < S t := by
    rw [slope_def_field, sub_zero, lt_div_iff₀ ht_Ioo.1, zero_mul] at ht_pos
    linarith
  refine ⟨t, ht_Ioo, ?_⟩
  rw [mem_tbNaiveRegion_iff, not_le]
  have hS0 : S 0 = table2TBParams.b / table2TBParams.omega := by
    simp only [S, hx0, hx₀_sum]
  linarith

/-- At `table2ScaledInitialState`, the exact total-population drift rate is strictly below
`b - ω * N(0)` because `μ₂, μ₃ + σ, μ₄ > ω` and the corresponding compartments are positive. -/
theorem table2_totalPop_deriv_strict_ineq :
    ∑ i, tbDriftVF table2TBParams table2ScaledInitialState i <
      table2TBParams.b - table2TBParams.omega * ∑ i, table2ScaledInitialState i := by
  rw [tbDriftVF_sum, Fin.sum_univ_five]
  simp only [table2ScaledInitialState_apply_0, table2ScaledInitialState_apply_1,
    table2ScaledInitialState_apply_2, table2ScaledInitialState_apply_3,
    table2ScaledInitialState_apply_4, table2TBParams_b, table2TBParams_omega,
    table2TBParams_mu1, table2TBParams_mu2, table2TBParams_mu3, table2TBParams_sigma,
    table2TBParams_mu4, table2TBParams_mu5]
  norm_num

/-- Any global ODE solution starting at `table2ScaledInitialState` cannot satisfy the integrated
equality `∑ i, x t i = b / ω + C * Real.exp (-ω * t)` on `[0, ∞)` for any constant `C : ℝ`. -/
theorem table2_globalSolution_ne_exp_formula {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hx : ODE.IsGlobalODESolutionIci (fun _ y ↦ tbDriftVF table2TBParams y)
      table2ScaledInitialState x) (C : ℝ) :
    ¬ ∀ t ≥ 0, ∑ i, x t i =
      table2TBParams.b / table2TBParams.omega + C * Real.exp (-table2TBParams.omega * t) := by
  intro hC
  let p := table2TBParams
  let S : ℝ → ℝ := fun t ↦ ∑ i, x t i
  let g : ℝ → ℝ := fun t ↦ p.b / p.omega + C * Real.exp (-p.omega * t)
  have hC0 : ∑ i, x 0 i = p.b / p.omega + C := by
    simpa only [mul_zero, Real.exp_zero, mul_one] using hC 0 le_rfl
  rw [hx.apply_zero] at hC0
  have hS_deriv : HasDerivWithinAt S (∑ i, tbDriftVF p table2ScaledInitialState i) (Ici 0) 0 := by
    have hx0 := hx.hasDerivWithinAt (mem_Ici.mpr le_rfl)
    rw [hx.apply_zero] at hx0
    refine HasDerivWithinAt.fun_sum fun i _ ↦ ?_
    exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivWithinAt 0 hx0
  have hg_deriv : HasDerivAt g (-p.omega * C) 0 := by
    have hexp : HasDerivAt (fun t ↦ Real.exp (-p.omega * t))
        (Real.exp (-p.omega * 0) * (-p.omega)) 0 := by
      simpa only [mul_one] using ((hasDerivAt_id' 0).const_mul (-p.omega)).exp
    have hmul : HasDerivAt g (C * (Real.exp (-p.omega * 0) * (-p.omega))) 0 :=
      (hexp.const_mul C).const_add (p.b / p.omega)
    refine hmul.congr_deriv ?_
    simp only [mul_zero, Real.exp_zero, one_mul]
    ring
  have hS_deriv' : HasDerivWithinAt S (-p.omega * C) (Ici 0) 0 := by
    refine hg_deriv.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hC t ht
    · simpa only [g, S, hx.apply_zero, mul_zero, Real.exp_zero, mul_one] using hC0
  have heq : ∑ i, tbDriftVF p table2ScaledInitialState i = -p.omega * C :=
    (hS_deriv.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hS_deriv'.derivWithin (uniqueDiffWithinAt_Ici 0))
  have hω : p.omega ≠ 0 := table2TBParams_strictPos.omega_pos.ne'
  have hval : -p.omega * C = p.b - p.omega * ∑ i, table2ScaledInitialState i := by
    have hC_eq : C = ∑ i, table2ScaledInitialState i - p.b / p.omega := by linarith
    rw [hC_eq]
    field_simp
    ring
  linarith [table2_totalPop_deriv_strict_ineq]

/-- The unique global ODE solution from `table2_existsUnique_globalSolution` starting at
`table2ScaledInitialState` cannot satisfy `∑ i, x t i = b / ω + C * Real.exp (-ω * t)` on
`[0, ∞)` for any constant `C : ℝ`. -/
theorem table2_totalPop_ne_exp_formula :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 5),
      ODE.IsGlobalODESolutionIci (fun _ y ↦ tbDriftVF table2TBParams y)
        table2ScaledInitialState x ∧
      (∀ t ≥ 0, x t ∈ tbFeasibleRegion table2TBParams) ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin 5),
        ODE.IsGlobalODESolutionIci (fun _ z ↦ tbDriftVF table2TBParams z)
          table2ScaledInitialState y → EqOn y x (Ici 0)) ∧
      ∀ C : ℝ, ¬ ∀ t ≥ 0, ∑ i, x t i =
        table2TBParams.b / table2TBParams.omega + C * Real.exp (-table2TBParams.omega * t) := by
  obtain ⟨x, hx, hx_feas, hx_uniq⟩ := table2_existsUnique_globalSolution
  exact ⟨x, hx, hx_feas, hx_uniq, table2_globalSolution_ne_exp_formula hx⟩

end Section2_1

/-! ## §2.2 Disease-Free Equilibrium Candidate (`E₀`) -/

section Section2_2

/-- At the candidate equilibrium `tbDFE table2TBParams`, the active-TB drift coordinate (`T_d`,
index `2`) equals `2524611 / 8380 > 0`, so `tbDriftVF table2TBParams (tbDFE table2TBParams) ≠ 0`. -/
theorem tbDriftVF_table2DFE_coord2_pos :
    tbDriftVF table2TBParams (tbDFE table2TBParams) 2 = 2524611 / 8380 ∧
      0 < tbDriftVF table2TBParams (tbDFE table2TBParams) 2 ∧
      tbDriftVF table2TBParams (tbDFE table2TBParams) ≠ 0 := by
  have hval : tbDriftVF table2TBParams (tbDFE table2TBParams) 2 = 2524611 / 8380 := by
    rw [tbDriftVF_apply_2, tbDFE_apply_0, tbDFE_apply_1, tbDFE_apply_2, tbDFE_apply_3,
      tbDFE_apply_4]
    simp only [table2TBParams_lambda1, table2TBParams_b, table2TBParams_mu1]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num, tbDriftVF_table2DFE_ne_zero⟩

end Section2_2

/-! ## §2.4 Next-Generation Matrix Sign -/

section Section2_4

/-- For `table2TBParams`, the next-generation product `F_j V_j⁻¹` has greatest real eigenvalue
`0` (because its eigenvalues are `{-tbBasicReprodNum table2TBParams, 0}`). -/
theorem table2_ngm_largest_eigenvalue_zero :
    IsGreatest {μ : ℝ | Module.End.HasEigenvalue (Matrix.toLin'
      (tbNextGenF table2TBParams (tbDFE table2TBParams 0) *
        (tbNextGenV table2TBParams)⁻¹)) μ} 0 := by
  have hp := table2TBParams_strictPos
  rw [tbNextGenV_inv_eq_inv (add_pos hp.lambda3_pos hp.mu2_pos).ne' (tbNextGenDet2_pos hp).ne']
  exact isGreatest_eigenvalue_tbNextGenF_mul_tbNextGenV_inv_at_tbDFE
    (tbBasicReprodNum_nonneg table2TBParams_nonneg)

/-- Summary of the next-generation matrix sign discrepancy for `table2TBParams`: `F_j V_j⁻¹`
has greatest eigenvalue `0`, whereas `tbBasicReprodNum table2TBParams > 1` and is attained as the
greatest eigenvalue of the negated matrix `-F_j V_j⁻¹`. -/
theorem table2_ngm_sign_discrepancy :
    IsGreatest {μ : ℝ | Module.End.HasEigenvalue (Matrix.toLin'
      (tbNextGenF table2TBParams (tbDFE table2TBParams 0) *
        (tbNextGenV table2TBParams)⁻¹)) μ} 0 ∧
      1 < tbBasicReprodNum table2TBParams ∧
      IsGreatest {μ : ℝ | Module.End.HasEigenvalue (Matrix.toLin'
        (-(tbNextGenF table2TBParams (tbDFE table2TBParams 0) *
          (tbNextGenV table2TBParams)⁻¹))) μ}
        (tbBasicReprodNum table2TBParams) :=
  ⟨table2_ngm_largest_eigenvalue_zero, table2BasicReprodNum_gt_one,
    table2_isGreatest_eigenvalue_neg_ngm⟩

end Section2_4

/-! ## §2.5 Local Existence-Uniqueness Hypotheses and Existence Domain -/

section Section2_5

/-- Discontinuous-in-`t` counterexample to local ODE existence without `t`-continuity: the
function `f(t, u) = if t < 0 then -1 else 1` is globally `1`-Lipschitz in `u`, yet for every
`δ > 0` admits no continuous solution on `[-δ, δ]` with `x 0 = 0` and `x'(t) = f(t, x(t))` on
`(-δ, δ)`. -/
theorem th2_discontinuous_counterexample :
    let f : ℝ → ℝ → ℝ := fun t _ ↦ if t < 0 then (-1 : ℝ) else 1
    (∀ t ∈ Icc (-1 : ℝ) 1, ∀ u ∈ closedBall (0 : ℝ) 1, ∀ v ∈ closedBall (0 : ℝ) 1,
      ‖f t u - f t v‖ ≤ 1 * ‖u - v‖) ∧
    ∀ δ > 0, ¬ ∃ x : ℝ → ℝ,
      ContinuousOn x (Icc (-δ) δ) ∧ x 0 = 0 ∧
      ∀ t ∈ Ioo (-δ) δ, HasDerivAt x (f t (x t)) t := by
  intro f
  refine ⟨fun t _ u _ v _ ↦ by
    dsimp only [f]
    rw [sub_self, norm_zero, one_mul]
    exact norm_nonneg _, ?_⟩
  rintro δ hδ ⟨x, hx_cont, hx0, hx_deriv⟩
  have h0_deriv : HasDerivAt x 1 0 := by
    have h0 := hx_deriv 0 ⟨neg_lt_zero.mpr hδ, hδ⟩
    simpa only [f, lt_self_iff_false, ite_false] using h0
  have hslope_lim : Tendsto (slope x 0) (𝓝[Iio 0] 0) (𝓝 1) :=
    (hasDerivAt_iff_tendsto_slope.mp h0_deriv).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt (mem_Iio.mp ht))
  have hev_neg1 : ∀ᶠ t in 𝓝[Iio 0] 0, slope x 0 t = -1 := by
    have hIoo : Ioo (-δ) 0 ∈ 𝓝[Iio 0] 0 :=
      Filter.mem_of_superset (inter_mem_nhdsWithin (Iio 0) (Ioi_mem_nhds (neg_lt_zero.mpr hδ)))
        fun _ ht ↦ ⟨ht.2, ht.1⟩
    filter_upwards [hIoo] with t ht
    have hmvt := exists_hasDerivAt_eq_slope x (fun _ ↦ (-1 : ℝ)) ht.2
      (hx_cont.mono (Icc_subset_Icc ht.1.le hδ.le)) fun s hs ↦ by
        have hs' : s ∈ Ioo (-δ) δ := ⟨ht.1.trans hs.1, hs.2.trans hδ⟩
        simpa only [f, hs.2, ite_true] using hx_deriv s hs'
    obtain ⟨c, -, hc⟩ := hmvt
    rw [slope_def_field]
    have hne : t - 0 ≠ 0 := sub_ne_zero.mpr ht.2.ne
    have hne' : 0 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
    have hsub : (x t - x 0) / (t - 0) = (x 0 - x t) / (0 - t) := by
      field_simp
      ring
    rw [hsub, ← hc]
  have heq : (1 : ℝ) = -1 :=
    tendsto_nhds_unique hslope_lim (tendsto_const_nhds.congr' (hev_neg1.mono fun _ ht ↦ ht.symm))
  norm_num at heq

/-- Full-domain existence counterexample: for `table2TBParams` on `|t| ≤ 1`,
`‖x - table2ScaledInitialState‖ ≤ 1`, no solution `x` can remain inside
`closedBall table2ScaledInitialState 1` across the whole interval `[-1, 1]`. -/
theorem th3_full_domain_counterexample :
    ¬ ∃ x : ℝ → EuclideanSpace ℝ (Fin 5),
      ContinuousOn x (Icc (-1 : ℝ) 1) ∧ x 0 = table2ScaledInitialState ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, x t ∈ closedBall table2ScaledInitialState 1) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt x (tbDriftVF table2TBParams (x t)) t) := by
  rintro ⟨x, hx_cont, hx0, hx_ball, hx_deriv⟩
  have hdrift_lt : ∀ y ∈ closedBall table2ScaledInitialState 1,
      tbDriftVF table2TBParams y 0 < -2 := by
    intro y hy
    rw [mem_closedBall_iff_norm] at hy
    have hy0_bound : |y 0 - table2ScaledInitialState 0| ≤ 1 := by
      have hk := PiLp.norm_apply_le (y - table2ScaledInitialState) 0
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using hk.trans hy
    have hy1_bound : |y 1 - table2ScaledInitialState 1| ≤ 1 := by
      have hk := PiLp.norm_apply_le (y - table2ScaledInitialState) 1
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using hk.trans hy
    rw [abs_le] at hy0_bound hy1_bound
    have hy0_ge : (75569 : ℝ) ≤ y 0 := by
      linarith [hy0_bound.1, table2ScaledInitialState_apply_0]
    have hy1_ge : (3442 : ℝ) ≤ y 1 := by
      linarith [hy1_bound.1, table2ScaledInitialState_apply_1]
    rw [tbDriftVF_apply_0]
    simp only [table2TBParams_b, table2TBParams_lambda1, table2TBParams_mu1,
      table2TBParams_lambda2]
    nlinarith
  have hcoord_cont : ContinuousOn (fun t ↦ x t 0) (Icc (0 : ℝ) (1 / 2)) :=
    (EuclideanSpace.proj 0).continuous.comp_continuousOn (hx_cont.mono (by
      intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  have hcoord_deriv : ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (fun s ↦ x s 0) (tbDriftVF table2TBParams (x t) 0) t := fun t ht ↦ by
    have hdx := hx_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (EuclideanSpace.proj 0).hasFDerivAt.comp_hasDerivAt t hdx
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ x t 0)
    (fun t ↦ tbDriftVF table2TBParams (x t) 0) (by norm_num : (0 : ℝ) < 1 / 2)
    hcoord_cont hcoord_deriv
  have hc_ball : x c ∈ closedBall table2ScaledInitialState 1 :=
    hx_ball c ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩
  have hslope_lt : (x (1 / 2) 0 - x 0 0) / (1 / 2 - 0) < -2 := by
    rw [← hc_eq]; exact hdrift_lt (x c) hc_ball
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 1 / 2 - 0)] at hslope_lt
  have hhalf_ball : x (1 / 2) ∈ closedBall table2ScaledInitialState 1 :=
    hx_ball (1 / 2) ⟨by norm_num, by norm_num⟩
  have h0_bound : |x (1 / 2) 0 - table2ScaledInitialState 0| ≤ 1 := by
    have hk := PiLp.norm_apply_le (x (1 / 2) - table2ScaledInitialState) 0
    rw [mem_closedBall_iff_norm] at hhalf_ball
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using hk.trans hhalf_ball
  rw [hx0] at hslope_lt
  linarith [(abs_le.mp h0_bound).1]

end Section2_5

/-! ## §3.2 Adjoint Equation for `λ_{T_t}` (`\label{eq:sec11equ44}`) -/

section Section3_2

/-- Right-hand side of the printed adjoint equation for `dλ_{T_t}/dt` (omitting `λ_{T_d} λ_6`). -/
def tbPaperAdjointTT_RHS (p : TBParams) (u : Fin 9 → ℝ) (lam : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  -(1 - lam 3 * (p.lambda5 + p.lambda6 + u 2 + u 5 + u 8 + p.mu4) + lam 4 * p.lambda5)

/-- Defining equality for `tbPaperAdjointTT_RHS`. -/
theorem tbPaperAdjointTT_RHS_def (p : TBParams) (u : Fin 9 → ℝ)
    (lam : EuclideanSpace ℝ (Fin 5)) :
    tbPaperAdjointTT_RHS p u lam =
      -(1 - lam 3 * (p.lambda5 + p.lambda6 + u 2 + u 5 + u 8 + p.mu4) + lam 4 * p.lambda5) := rfl

/-- Evaluation formula for `tbPaperAdjointTT_RHS`. -/
@[simp, grind =]
theorem tbPaperAdjointTT_RHS_apply (p : TBParams) (u : Fin 9 → ℝ)
    (lam : EuclideanSpace ℝ (Fin 5)) :
    tbPaperAdjointTT_RHS p u lam =
      -(1 - lam 3 * (p.lambda5 + p.lambda6 + u 2 + u 5 + u 8 + p.mu4) + lam 4 * p.lambda5) := rfl

/-- Exact partial derivative of the Pontryagin Hamiltonian with respect to the `T_t` compartment
(coordinate `3`): `-∂H/∂T_t` equals `tbPaperAdjointTT_RHS p u lam - lam 2 * p.lambda6`. -/
theorem hasDerivAt_pontryaginHamiltonian_coord3 (p : TBParams) (w : CostWeights)
    (x lam : EuclideanSpace ℝ (Fin 5)) (u : Fin 9 → ℝ) :
    HasDerivAt
      (fun s ↦ Dynamics.pontryaginHamiltonian (fun _ y v ↦ tbControlledVF p v y)
        (fun _ y v ↦ tbLagrangian w y v) 0 (WithLp.toLp 2 ![x 0, x 1, x 2, s, x 4]) lam u)
      (-(tbPaperAdjointTT_RHS p u lam - lam 2 * p.lambda6)) (x 3) := by
  let a : ℝ := w.A1 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) +
    w.A2 * (u 3 ^ 2 + u 4 ^ 2 + u 5 ^ 2) + w.A3 * (u 6 ^ 2 + u 7 ^ 2 + u 8 ^ 2) +
    x 1 + x 2 +
    lam 0 * (p.b - (p.lambda1 + p.mu1) * x 0 - p.lambda2 * x 1 * x 0) +
    lam 1 * (p.lambda2 * x 1 * x 0 - (p.lambda3 + u 0 + u 3 + u 6 + p.mu2) * x 1) +
    lam 2 * (p.lambda1 * x 0 + p.lambda3 * x 1 -
      (p.lambda4 + u 1 + u 4 + u 7 + p.mu3 + p.sigma) * x 2 + p.lambda7 * x 4) +
    lam 3 * (p.lambda4 * x 2) -
    lam 4 * ((p.lambda7 + p.mu5) * x 4)
  let c : ℝ := -(tbPaperAdjointTT_RHS p u lam - lam 2 * p.lambda6)
  have heq : (fun s ↦ Dynamics.pontryaginHamiltonian (fun _ y v ↦ tbControlledVF p v y)
      (fun _ y v ↦ tbLagrangian w y v) 0 (WithLp.toLp 2 ![x 0, x 1, x 2, s, x 4]) lam u) =
      fun s ↦ c * s + a := by
    funext s
    rw [Dynamics.pontryaginHamiltonian_apply, tbLagrangian_apply, PiLp.inner_apply,
      Fin.sum_univ_five]
    simp only [RCLike.inner_apply, conj_trivial, tbControlledVF_apply_0, tbControlledVF_apply_1,
      tbControlledVF_apply_2, tbControlledVF_apply_3, tbControlledVF_apply_4,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    dsimp only [a, c]
    rw [tbPaperAdjointTT_RHS_apply]
    ring
  rw [heq]
  simpa only [mul_one, add_zero] using ((hasDerivAt_id' (x 3)).const_mul c).add_const a

/-- Concrete witness of the `λ_{T_t}` adjoint discrepancy: at `table2TBParams`,
`table2CostWeights`, `table2ScaledInitialState`, `u = 0`, and `lam = EuclideanSpace.single 2 1`,
`-∂H/∂T_t` differs from `tbPaperAdjointTT_RHS` by `-891 / 10000 ≠ 0`. -/
theorem table2_adjointTT_discrepancy :
    let H : ℝ → ℝ := fun s ↦
      Dynamics.pontryaginHamiltonian (fun _ y v ↦ tbControlledVF table2TBParams v y)
        (fun _ y v ↦ tbLagrangian table2CostWeights y v) 0
        (WithLp.toLp 2 ![table2ScaledInitialState 0, table2ScaledInitialState 1,
          table2ScaledInitialState 2, s, table2ScaledInitialState 4])
        (EuclideanSpace.single 2 1) 0
    ∃ d : ℝ, HasDerivAt H d (table2ScaledInitialState 3) ∧
      -d - tbPaperAdjointTT_RHS table2TBParams 0 (EuclideanSpace.single 2 1) = -891 / 10000 ∧
      -d - tbPaperAdjointTT_RHS table2TBParams 0 (EuclideanSpace.single 2 1) ≠ 0 := by
  intro H
  refine ⟨-(tbPaperAdjointTT_RHS table2TBParams 0 (EuclideanSpace.single 2 1) -
      (EuclideanSpace.single (2 : Fin 5) (1 : ℝ)) 2 * table2TBParams.lambda6),
    hasDerivAt_pontryaginHamiltonian_coord3 table2TBParams table2CostWeights
      table2ScaledInitialState (EuclideanSpace.single 2 1) 0, ?_, ?_⟩
  · have hlam2 : (EuclideanSpace.single (2 : Fin 5) (1 : ℝ)) 2 = 1 := by simp
    rw [hlam2, table2TBParams_lambda6]
    ring
  · have hlam2 : (EuclideanSpace.single (2 : Fin 5) (1 : ℝ)) 2 = 1 := by simp
    rw [hlam2, table2TBParams_lambda6]
    norm_num

end Section3_2

/-! ## §4 Initial Population `N(0)`, Pseudo-Prevalence, and Incidence -/

section Section4

/-- The sum of the five unscaled initial compartment populations in `table2InitialState` is
`1125152820`, differing from `11 * 10 ^ 8`. -/
theorem table2InitialState_sum_eq :
    ∑ i, table2InitialState i = 1125152820 ∧ ∑ i, table2InitialState i ≠ 11 * 10 ^ 8 := by
  rw [Fin.sum_univ_five]
  simp only [table2InitialState_apply_0, table2InitialState_apply_1, table2InitialState_apply_2,
    table2InitialState_apply_3, table2InitialState_apply_4]
  constructor <;> norm_num

/-- `annualIncidence` divides by `N(0) * 365` whereas `pseudoPrevalence` divides by `N(0)`,
differing by a factor of `365`; moreover, none of the four combinations (`pseudoPrevalence` vs
`annualIncidence`, with `N(0) = 1.1 × 10^9` vs `∑ i, table2InitialState i`) equals
`183.5 / 100000`. -/
theorem table2_incidence_factor365_and_mismatch :
    annualIncidence (11 * 10 ^ 8)
        (table2InitialState 1 + table2InitialState 2 + table2InitialState 3) * 365 =
      pseudoPrevalence (11 * 10 ^ 8) table2InitialState ∧
    annualIncidence (11 * 10 ^ 8)
        (table2InitialState 1 + table2InitialState 2 + table2InitialState 3) ≠
      pseudoPrevalence (11 * 10 ^ 8) table2InitialState ∧
    pseudoPrevalence (11 * 10 ^ 8) table2InitialState ≠ (1835 / 10) / 100000 ∧
    annualIncidence (11 * 10 ^ 8)
        (table2InitialState 1 + table2InitialState 2 + table2InitialState 3) ≠
      (1835 / 10) / 100000 ∧
    pseudoPrevalence (∑ i, table2InitialState i) table2InitialState ≠ (1835 / 10) / 100000 ∧
    annualIncidence (∑ i, table2InitialState i)
        (table2InitialState 1 + table2InitialState 2 + table2InitialState 3) ≠
      (1835 / 10) / 100000 := by
  rw [table2InitialState_sum_eq.1]
  simp only [annualIncidence_apply, pseudoPrevalence_apply, table2InitialState_apply_1,
    table2InitialState_apply_2, table2InitialState_apply_3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

end Section4

/-! ## §5 Cost-Effectiveness Scaled 2025 Tables -/

section Section5

/-- Combined exact rational discrepancies in the scaled 2025 cost-effectiveness tables:
1. Unrounded scaled averted cases for `TPT_MN` is `< 1.2992` (hence `≠ 1.2999` as printed).
2. Unrounded scaled ICER for `TPT_MN_D` vs `TPT_MN` equals `173066624518748 / 151227389836385`,
   which is strictly below the `1.19` threshold.
3. Computing ICER directly from the printed rounded coordinates `(1.0113, 1.2999)` and
   `(1.0356, 1.3203)` yields `81 / 68`, strictly exceeding `1.19`. -/
theorem table_2025_cea_discrepancies :
    tbStrategyScaledAverted .TPT_MN < 12992 / 10000 ∧
    tbStrategyScaledAverted .TPT_MN ≠ 12999 / 10000 ∧
    tbStrategyScaledICER .TPT_MN_D = 173066624518748 / 151227389836385 ∧
    tbStrategyScaledICER .TPT_MN_D < 119 / 100 ∧
    icer (10113 / 10000) (12999 / 10000) (10356 / 10000) (13203 / 10000) = 81 / 68 ∧
    (119 : ℝ) / 100 < 81 / 68 := by
  refine ⟨tbStrategyScaledAverted_tpt_mn_lt_printed, ?_, tbStrategyScaledICER_tpt_mn_d_eq, ?_,
    rounded_table_tpt_mn_d_icer_eq, cet_lt_rounded_table_tpt_mn_d_icer.1⟩
  · linarith [tbStrategyScaledAverted_tpt_mn_lt_printed]
  · exact tbStrategyScaledICER_tpt_mn_d_lt_cet

end Section5

end Papers.arxiv_2405_16500
