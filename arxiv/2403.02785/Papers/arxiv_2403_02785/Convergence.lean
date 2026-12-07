module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo Gomes, "A
   Fully-discrete Semi-Lagrangian scheme for a price formation MFG model", arXiv:2403.02785 (v2),
   https://arxiv.org/abs/2403.02785. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02785.DiscreteWeakSolutions
public import Papers.arxiv_2403_02785.ResidualPairings
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Convergence of Discrete Weak Solutions (`Proposition 7.7` and `Remark 7.8`)

This module formalizes Section 7.2 (`Proposition 7.7` `\label{prop:convergence}` and `Remark 7.8`,
lines 1586–1666) of `arXiv:2403.02785v2` under standard Lean axioms:

1. **Subsequential convergence (`prop_convergence_rescaled`, `prop_convergence_of_estimates`,
   `prop_convergence_rescaled_of_discreteMFGSolution`, `prop_convergence`)**: combining
   Arzelà–Ascoli compactness of `interpGridValue` and `stepGridValue`, Prokhorov compactness of
   `discreteSpacetimeMeasure`, $L^\infty([0, T])$ weak-* compactness of `stepGridPrice`, smooth
   cutoff extensions of $D_+^b$ tests, and Section 7.2 consistency, establishes subsequential
   convergence to `IsContinuousWeakMFGSolution H Q mBar uBar T R μ u ϖ` (with spacetime mass
   `μ Set.univ = ENNReal.ofReal T`) directly from the standing assumptions plus CFL `ρ_n / h_n ≤ C₀`
   and discrete initial quadrature mass (`prop_convergence`), as well as for arbitrary bounded
   `IsDiscreteWeakMFGSolution`s (`prop_convergence_of_estimates`). Unconditional continuous
   existence from all six standing assumptions is completed in
   `Papers.arxiv_2403_02785.ContinuousExistence`
   (`exists_isContinuousWeakMFGSolution_of_assumptions`).
2. **Whole-sequence uniform convergence (`remark_whole_sequence_uniform_convergence`,
   `remark_whole_sequence_uniform_convergence_of_unique_limit`,
   `exists_whole_sequence_uniform_convergence_witness`)**: upgrades subsequential uniform
   convergence on compact sets to full-sequence uniform convergence when the continuous limit is
   unique (`Remark 7.8`), with an explicit non-constant witness.
3. **Proposition 7.7 errata counterexamples (`prop_convergence_cfl_counterexample`,
   `prop_convergence_weak_boundary_blowup_counterexample`, `bumpDensity_grid_mass_ne_one`)**:
   explicit genuine-carrier counterexamples showing why raw `.tex` Proposition 7.7 requires
   boundary-slice control on `u_{i,0}`, the CFL condition `ρ_n / h_n ≤ C₀`, and discrete
   quadrature mass normalization.

## Source correspondence

* Section 7.2, Proposition `\label{prop:convergence}` (lines 1586–1660): `prop_convergence`,
  `prop_convergence_rescaled_of_discreteMFGSolution`, `prop_convergence_of_estimates`,
  `prop_convergence_rescaled`.
* Section 7.2, Remark 7.8 (lines 1662–1666): `remark_whole_sequence_uniform_convergence`,
  `remark_whole_sequence_uniform_convergence_of_unique_limit`,
  `exists_whole_sequence_uniform_convergence_witness`.

## Formalization Notes

* See `README.md#formalization-notes` §7: in `arXiv:2403.02785v2`, Proposition 7.7
  (lines 1586–1660) omits (i) control of the unconstrained boundary slice `u^n_{i,0}` on raw
  `IsDiscreteWeakMFGSolution`s (`prop_convergence_weak_boundary_blowup_counterexample`), (ii) the
  CFL hypothesis `ρ_n / h_n ≤ C₀` required by Lemma 5.5 (`prop_convergence_cfl_counterexample`), and
  (iii) discrete initial quadrature mass `∑_i mBar(i ρ_n) ρ_n = 1` vs `∫ mBar = 1`
  (`bumpDensity_grid_mass_ne_one`). Adding CFL, discrete quadrature normalization, and
  `IsDiscreteMFGSolution` (or `cSeq n * mBar` rescaling in `ContinuousExistence`) repairs the
  theorem without extra bound hypotheses (`prop_convergence`).
-/

public section

namespace Papers.arxiv_2403_02785

open MeasureTheory
open scoped ENNReal NNReal Topology

/-! ### Convergence of Discrete Weak Solutions (`Proposition 7.7` and `Remark 7.8`) -/

/-- **Subsequential convergence with asymptotically normalized initial mass** (used both for exact
`mBar` in `prop_convergence` and for grid-mass-normalized initial data `cSeq n * mBar`, `cSeq → 1`,
in `exists_isContinuousWeakMFGSolution_of_assumptions`). -/
theorem prop_convergence_rescaled {l₀ V uBar mBar Q : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ C_data T R C_m M_ϖ L_x : ℝ} {ρ h : ℕ → ℝ} {N M_x : ℕ → ℕ}
    {mSeq uSeq : ℕ → ℕ → ℤ → ℝ} {ϖSeq : ℕ → ℕ → ℝ} {cSeq : ℕ → ℝ}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hBdd2 : HasBoundedSecondDerivatives V uBar mBar C_data) (hQ : IsC1SupplyOn Q T)
    (hR : 0 < R) (hCm : 0 ≤ C_m) (hMϖ : 0 ≤ M_ϖ) (hLx : 0 ≤ L_x)
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T)
    (hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0)) (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    (hratio : Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0))
    (hc_lim : Filter.Tendsto cSeq Filter.atTop (nhds 1))
    (hw_sol : ∀ n, IsDiscreteWeakMFGSolution l₀ V Q (fun x ↦ cSeq n * mBar x) uBar
      (ρ n) (h n) (M_x n) (N n) (mSeq n) (uSeq n) (ϖSeq n))
    (hm_supp : ∀ n, ∀ k < N n, ∀ i : ℤ, R < |gridX (ρ n) i| → mSeq n k i = 0)
    (hm_mass : ∀ n, ∀ k < N n, (∑' i : ℤ, mSeq n k i * ρ n) ≤ C_m)
    (hϖ_bd : ∀ n, ∀ k < N n, |ϖSeq n k| ≤ M_ϖ)
    (hu_lip : ∀ n, ∀ k ≤ N n, ∀ i j : ℤ,
      |uSeq n k i - uSeq n k j| ≤ L_x * |gridX (ρ n) i - gridX (ρ n) j|)
    (hu_box : ∀ R₀ ≥ 0, ∃ C_u ≥ 0, ∃ L_t ≥ 0, ∀ n,
      (∀ k ≤ N n, ∀ i : ℤ, |gridX (ρ n) i| ≤ R₀ + 2 → |uSeq n k i| ≤ C_u) ∧
      (∀ k < N n, ∀ i : ℤ, |gridX (ρ n) i| ≤ R₀ + 2 →
        |uSeq n k i - uSeq n (k + 1) i| ≤ L_t * h n)) :
    ∃ (φ : ℕ → ℕ) (μ : Measure (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ),
      StrictMono φ ∧ IsFiniteMeasure μ ∧ μ ((Set.Icc (-R) R ×ˢ Set.Icc 0 T)ᶜ) = 0 ∧
      Continuous (Function.uncurry u) ∧ Measurable ϖ ∧ (∀ t : ℝ, |ϖ t| ≤ M_ϖ) ∧
      (∀ g : ℝ × ℝ → ℝ, Continuous g → Filter.Tendsto
        (fun n ↦ ∫ z : ℝ × ℝ, g z
          ∂discreteSpacetimeMeasure (ρ (φ n)) (h (φ n)) T (N (φ n)) (mSeq (φ n)))
        Filter.atTop (nhds (∫ z : ℝ × ℝ, g z ∂μ))) ∧
      (∀ K > 0, ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ x ∈ Set.Icc (-K) K, ∀ t ∈ Set.Icc 0 T,
        |interpGridValue (ρ (φ n)) (h (φ n)) (N (φ n)) (uSeq (φ n)) x t - u x t| < ε ∧
        |stepGridValue (ρ (φ n)) (h (φ n)) (N (φ n)) (uSeq (φ n)) x t - u x t| < ε) ∧
      (∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 T) → Filter.Tendsto
        (fun n ↦ ∫ t in (0 : ℝ)..T, g t * stepGridPrice (h (φ n)) (N (φ n)) (ϖSeq (φ n)) t)
        Filter.atTop (nhds (∫ t in (0 : ℝ)..T, g t * ϖ t))) ∧
      IsContinuousWeakMFGSolution H Q mBar uBar T R μ u ϖ := by
  have hT : 0 < T := hQ.1
  obtain ⟨φ₁, u, hφ₁_mono, hu_cont, hu_bd, hu_unif, hu_grid⟩ :=
    exists_subseq_tendsto_interpGridValue hT hLx hρ hh hNh hρ0 hh0 hu_lip hu_box
  have hm_nn : ∀ n, ∀ k ≤ N n, ∀ i : ℤ, 0 ≤ mSeq n k i := fun n ↦ by
    have hw := hw_sol n; rw [isDiscreteWeakMFGSolution_iff] at hw; exact hw.2.2.1.1
  obtain ⟨φ₂, μ, hφ₂_mono, hμ_fin, hμ_compl, hmeas_int, hmeas_sum⟩ :=
    exists_subseq_tendsto_discreteSpacetimeMeasure hT hR hCm
      (fun n ↦ hρ (φ₁ n)) (fun n ↦ hh (φ₁ n)) (fun n ↦ hNh (φ₁ n))
      (hρ0.comp hφ₁_mono.tendsto_atTop) (hh0.comp hφ₁_mono.tendsto_atTop)
      (fun n k hk i ↦ hm_nn (φ₁ n) k hk.le i)
      (fun n ↦ hm_supp (φ₁ n)) (fun n ↦ hm_mass (φ₁ n))
  obtain ⟨φ₃, ϖ, hφ₃_mono, hϖ_meas, hϖ_lim_bd, hprice⟩ :=
    exists_subseq_tendsto_stepGridPrice hT hMϖ
      (fun n ↦ hh (φ₁ (φ₂ n))) (fun n ↦ hNh (φ₁ (φ₂ n)))
      (hh0.comp (hφ₁_mono.comp hφ₂_mono).tendsto_atTop) (fun n ↦ hϖ_bd (φ₁ (φ₂ n)))
  let φ : ℕ → ℕ := fun n ↦ φ₁ (φ₂ (φ₃ n))
  have hprice_int : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 T) → Filter.Tendsto
      (fun n ↦ ∫ t in (0 : ℝ)..T, g t * stepGridPrice (h (φ n)) (N (φ n)) (ϖSeq (φ n)) t)
      Filter.atTop (nhds (∫ t in (0 : ℝ)..T, g t * ϖ t)) :=
    fun g hg ↦ (hprice g hg).1
  have hprice_sum : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 T) → Filter.Tendsto
      (fun n ↦ ∑ k ∈ Finset.range (N (φ n)), h (φ n) * (g (gridT (h (φ n)) k) * ϖSeq (φ n) k))
      Filter.atTop (nhds (∫ t in (0 : ℝ)..T, g t * ϖ t)) :=
    fun g hg ↦ (hprice g hg).2
  have hφ_mono : StrictMono φ := (hφ₁_mono.comp hφ₂_mono).comp hφ₃_mono
  have hφ₂₃_top : Filter.Tendsto (fun n ↦ φ₂ (φ₃ n)) Filter.atTop Filter.atTop :=
    (hφ₂_mono.comp hφ₃_mono).tendsto_atTop
  have hρ' : ∀ n, 0 < ρ (φ n) := fun n ↦ hρ (φ n)
  have hh' : ∀ n, 0 < h (φ n) := fun n ↦ hh (φ n)
  have hNh' : ∀ n, (N (φ n) : ℝ) * h (φ n) = T := fun n ↦ hNh (φ n)
  have hρ0' : Filter.Tendsto (fun n ↦ ρ (φ n)) Filter.atTop (nhds 0) :=
    hρ0.comp hφ_mono.tendsto_atTop
  have hh0' : Filter.Tendsto (fun n ↦ h (φ n)) Filter.atTop (nhds 0) :=
    hh0.comp hφ_mono.tendsto_atTop
  have hratio' : Filter.Tendsto (fun n ↦ (ρ (φ n)) ^ 2 / h (φ n)) Filter.atTop (nhds 0) :=
    hratio.comp hφ_mono.tendsto_atTop
  have hmeas_int' : ∀ g : ℝ × ℝ → ℝ, Continuous g → Filter.Tendsto
      (fun n ↦ ∫ z : ℝ × ℝ, g z
        ∂discreteSpacetimeMeasure (ρ (φ n)) (h (φ n)) T (N (φ n)) (mSeq (φ n)))
      Filter.atTop (nhds (∫ z : ℝ × ℝ, g z ∂μ)) := fun g hg ↦
    (hmeas_int g hg).comp hφ₃_mono.tendsto_atTop
  have hmeas_sum' : ∀ g : ℝ × ℝ → ℝ, Continuous g → Filter.Tendsto
      (fun n ↦ ∑ k ∈ Finset.range (N (φ n)), h (φ n) *
        (ρ (φ n) * ∑' i : ℤ, g (gridX (ρ (φ n)) i, gridT (h (φ n)) k) * mSeq (φ n) k i))
      Filter.atTop (nhds (∫ z : ℝ × ℝ, g z ∂μ)) := fun g hg ↦
    (hmeas_sum g hg).comp hφ₃_mono.tendsto_atTop
  have hu_unif' : ∀ K > 0, ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      ∀ x ∈ Set.Icc (-K) K, ∀ t ∈ Set.Icc 0 T,
        |interpGridValue (ρ (φ n)) (h (φ n)) (N (φ n)) (uSeq (φ n)) x t - u x t| < ε ∧
        |stepGridValue (ρ (φ n)) (h (φ n)) (N (φ n)) (uSeq (φ n)) x t - u x t| < ε :=
    fun K hK ε hε ↦ hφ₂₃_top.eventually (hu_unif K hK ε hε)
  have hu_grid' : ∀ K > 0, ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ k ≤ N (φ n), ∀ i : ℤ,
      |gridX (ρ (φ n)) i| ≤ K →
        |uSeq (φ n) k i - u (gridX (ρ (φ n)) i) (gridT (h (φ n)) k)| < ε :=
    fun K hK ε hε ↦ hφ₂₃_top.eventually (hu_grid K hK ε hε)
  refine ⟨φ, μ, u, ϖ, hφ_mono, hμ_fin, hμ_compl, hu_cont, hϖ_meas, hϖ_lim_bd,
    hmeas_int', hu_unif', hprice_int, hT, hR, hμ_fin, hμ_compl, hu_cont.measurable, hu_bd,
    hϖ_meas, ⟨M_ϖ, fun t _ ↦ hϖ_lim_bd t⟩, ?_⟩
  intro R_T mT uT ϖT hwT
  have hRT : 0 < R_T := hwT.2.1
  let B : ℝ := max R R_T + 2
  have hB_ge : R_T + 1 ≤ B := by dsimp [B]; linarith [le_max_right R R_T]
  let uHat : ℝ → ℝ → ℝ := cutoffSmoothTestValue uBar B uT
  obtain ⟨hwHat, _, hpair_eq, M_glob, _, huHat_bds⟩ := cutoffSmoothTestValue_spec hwT
    hBdd2.2.1 (fun x ↦ (hBdd2.2.2.2.2 x).2.2.1) (fun x ↦ (hBdd2.2.2.2.2 x).2.2.2.1) hB_ge
  have huHat_dx : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |deriv (fun y ↦ uHat y t) x| ≤ M_glob :=
    fun t ht x ↦ (huHat_bds t ht x).1
  obtain ⟨R_α, hRα0, hsel⟩ := exists_sampled_isRelaxedControlSelection hLeg hwHat.2.2.2.1
    hwHat.2.2.2.2.1 hT huHat_dx hρ' hh' hNh'
  have hB_supp : μ ((Set.Icc (-(B - 1)) (B - 1) ×ˢ Set.Icc 0 T)ᶜ) = 0 := by
    refine measure_mono_null ?_ hμ_compl
    intro ⟨x, t⟩ hz hmem
    exact hz ⟨⟨by dsimp [B]; linarith [hmem.1.1, le_max_left R R_T],
      by dsimp [B]; linarith [hmem.1.2, le_max_left R R_T]⟩, hmem.2⟩
  rw [← hpair_eq H Q μ u ϖ hB_supp]
  let αSel : ℕ → ℕ → ℤ → ℝ := fun n k i ↦ slMinSelector l₀ V (ρ (φ n)) (h (φ n))
    (ϖT (gridT (h (φ n)) k)) (fun j ↦ uHat (gridX (ρ (φ n)) j) (gridT (h (φ n)) (k + 1))) i
  let μT : ℕ → ℕ → ℤ → ProbabilityMeasure ℝ := fun n ↦ diracControlSelection (αSel n)
  let m₀ : ℕ → ℕ → ℤ → ℝ := fun n k i ↦ mT (gridX (ρ (φ n)) i) (gridT (h (φ n)) k)
  let uHatG : ℕ → ℕ → ℤ → ℝ := fun n k i ↦ uHat (gridX (ρ (φ n)) i) (gridT (h (φ n)) k)
  let ϖTG : ℕ → ℕ → ℝ := fun n k ↦ ϖT (gridT (h (φ n)) k)
  have hm₀_supp : ∀ n l, ∀ j : ℤ, R_T < |gridX (ρ (φ n)) j| → m₀ n l j = 0 :=
    fun n l j hj ↦ hwT.2.2.2.2.2.2.2.2 _ _ hj
  have h1_hj := tendsto_discreteHJRes_smooth_pairing hLeg hBdd2.1.continuous
    hwHat.2.2.1.continuous hwHat.2.2.2.2.2.2.2.2 hRT hwHat.2.2.2.1 hwHat.2.2.2.2.1 hT
    huHat_dx hρ' hh' hNh' hρ0' hh0' hratio' fun n ↦ (hsel n).1
  have h2_hj := tendsto_discreteHJRes_measure_pairing hLeg hBdd2.1.continuous
    hwHat.2.2.2.1 hwHat.2.2.2.2.1 hT hCm huHat_dx hρ' hh' hNh' hρ0' hh0' hratio'
    (fun n ↦ (hsel n).1) (fun n k hk i ↦ hm_nn (φ n) k hk.le i)
    (fun n ↦ hm_supp (φ n)) (fun n ↦ hm_mass (φ n)) hmeas_sum'
  have h3_fp := tendsto_discreteFPRes_smooth_pairing (v := uHat) hLeg hwHat.2.2.1
    hwHat.2.2.2.2.2.2.2.2 hRT hwHat.2.2.2.1 hwHat.2.2.2.2.1 hT huHat_dx hwHat.2.2.2.1
    hρ' hh' hNh' hρ0' hh0' hratio' fun n ↦ (hsel n).1
  have h4_fp := tendsto_discreteFPRes_gridLipschitz_pairing hLeg hwHat.2.2.1
    hwHat.2.2.2.2.2.2.2.2 hRT hwHat.2.2.2.1 hwHat.2.2.2.2.1 hT huHat_dx hρ' hh' hNh'
    hρ0' hh0' hratio' (fun n ↦ (hsel n).1) (fun n ↦ hu_lip (φ n)) hu_grid' hu_cont
  let G_bal : ℝ → ℝ := continuousBalResidual H Q mT uHat ϖT
  have hG_cont : ContinuousOn G_bal (Set.Icc 0 T) := continuousOn_continuousBalResidual
    hLeg hQ.continuousOn hwHat.2.2.1.continuous hwHat.2.2.2.2.2.2.2.2 hRT hwHat.2.2.2.1
    hwHat.2.2.2.2.1
  obtain ⟨M₀_ϖT, hM₀_ϖT⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 T)
    hwHat.2.2.2.2.1.continuous.continuousOn
  let M_ϖT : ℝ := max M₀_ϖT 0; have hMϖT0 : 0 ≤ M_ϖT := le_max_right _ _
  have h5_bal : Filter.Tendsto (fun n ↦ ∑ k ∈ Finset.range (N (φ n)), h (φ n) *
      ((discreteBalRes Q (ρ (φ n)) (h (φ n)) (m₀ n) (μT n) k / h (φ n)) * ϖTG n k))
      Filter.atTop (nhds (∫ t in (0 : ℝ)..T, G_bal t * ϖT t)) := by
    refine tendsto_riemann_sum_Icc hT (hG_cont.mul hwHat.2.2.2.2.1.continuous.continuousOn)
      hh' hNh' hh0' fun ε hε ↦ ?_
    filter_upwards [uniform_discreteBalRes_consistency hLeg hwHat.2.2.1.continuous
      hwHat.2.2.2.2.2.2.2.2 hRT hwHat.2.2.2.1 hwHat.2.2.2.2.1 hT huHat_dx hρ' hh' hNh'
      hρ0' hh0' hratio' (fun n ↦ (hsel n).1) (div_pos hε (by positivity : 0 < M_ϖT + 1))]
      with n hbn k hk
    have hϖ_k : |ϖT (gridT (h (φ n)) k)| ≤ M_ϖT :=
      (by simpa [Real.norm_eq_abs] using hM₀_ϖT _ (gridT_mem_Icc (hh' n) (hNh' n) hk.le) :
        |ϖT _| ≤ M₀_ϖT).trans (le_max_left _ _)
    rw [← sub_mul, abs_mul]
    exact (mul_le_mul (hbn k hk).le hϖ_k (abs_nonneg _) (by positivity)).trans_lt
      (by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith)
  have h6_bal := tendsto_discreteBalRes_price_pairing hLeg hQ.continuousOn hwHat.2.2.1.continuous
    hwHat.2.2.2.2.2.2.2.2 hRT hwHat.2.2.2.1 hwHat.2.2.2.2.1 hT hMϖ huHat_dx hρ' hh' hNh'
    hρ0' hh0' hratio' (fun n ↦ (hsel n).1) (fun n ↦ hϖ_bd (φ n)) hprice_sum
  have h7_Q : Filter.Tendsto (fun n ↦ ∑ k ∈ Finset.range (N (φ n)), h (φ n) *
      (Q (gridT (h (φ n)) k) * ϖTG n k)) Filter.atTop
      (nhds (∫ t in (0 : ℝ)..T, Q t * ϖT t)) :=
    tendsto_riemann_sum_Icc hT (hQ.continuousOn.mul hwHat.2.2.2.2.1.continuous.continuousOn)
      hh' hNh' hh0' fun ε hε ↦ Filter.Eventually.of_forall fun _ _ _ ↦ by
        simpa only [ϖTG, sub_self, abs_zero] using hε
  have h8_Q := hprice_sum Q hQ.continuousOn
  have hc' : Filter.Tendsto (fun n ↦ cSeq (φ n)) Filter.atTop (nhds 1) :=
    hc_lim.comp hφ_mono.tendsto_atTop
  have hcomb_lim : Filter.Tendsto (fun n ↦
      cSeq (φ n) * (∑ k ∈ Finset.range (N (φ n)), h (φ n) * (ρ (φ n) * ∑' i : ℤ,
        (discreteHJRes l₀ V (ρ (φ n)) (h (φ n)) (uHatG n) (ϖTG n) (μT n) k i / h (φ n)) *
          m₀ n k i)) -
      (∑ k ∈ Finset.range (N (φ n)), h (φ n) * (ρ (φ n) * ∑' i : ℤ,
        (discreteHJRes l₀ V (ρ (φ n)) (h (φ n)) (uHatG n) (ϖTG n) (μT n) k i / h (φ n)) *
          mSeq (φ n) k i)) +
      (cSeq (φ n) * (∑ k ∈ Finset.range (N (φ n)), h (φ n) * (ρ (φ n) * ∑' i : ℤ,
        (discreteFPRes (ρ (φ n)) (h (φ n)) (m₀ n) (μT n) k i / h (φ n)) * uHatG n (k + 1) i)) -
      cSeq (φ n) * (∑ k ∈ Finset.range (N (φ n)), h (φ n) * (ρ (φ n) * ∑' i : ℤ,
        (discreteFPRes (ρ (φ n)) (h (φ n)) (m₀ n) (μT n) k i / h (φ n)) *
          uSeq (φ n) (k + 1) i))) +
      (cSeq (φ n) * (∑ k ∈ Finset.range (N (φ n)), h (φ n) *
        ((discreteBalRes Q (ρ (φ n)) (h (φ n)) (m₀ n) (μT n) k / h (φ n)) * ϖTG n k)) -
      cSeq (φ n) * (∑ k ∈ Finset.range (N (φ n)), h (φ n) *
        ((discreteBalRes Q (ρ (φ n)) (h (φ n)) (m₀ n) (μT n) k / h (φ n)) * ϖSeq (φ n) k)) +
      ((1 - cSeq (φ n)) * (∑ k ∈ Finset.range (N (φ n)), h (φ n) *
        (Q (gridT (h (φ n)) k) * ϖTG n k)) -
      (1 - cSeq (φ n)) * (∑ k ∈ Finset.range (N (φ n)), h (φ n) *
        (Q (gridT (h (φ n)) k) * ϖSeq (φ n) k)))))
      Filter.atTop (nhds (continuousWeakPairing H Q T μ u ϖ mT uHat ϖT)) := by
    have hlim := ((((hc'.mul h1_hj).sub h2_hj).add ((hc'.mul h3_fp).sub (hc'.mul h4_fp))).add
      (((hc'.mul h5_bal).sub (hc'.mul h6_bal)).add
        ((((tendsto_const_nhds (x := (1 : ℝ))).sub hc').mul h7_Q).sub
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hc').mul h8_Q))))
    obtain ⟨hfp_cont, hfp_supp⟩ := continuous_continuousFPResidual_and_supp hLeg hwHat.2.2.1
      hwHat.2.2.2.2.2.2.2.2 hwHat.2.2.2.1 hwHat.2.2.2.2.1
    have hI_cont : ∀ f : ℝ → ℝ → ℝ, Continuous (Function.uncurry f) →
        Continuous (fun t : ℝ ↦ ∫ x : ℝ, continuousFPResidual H mT uHat ϖT x t * f x t) :=
      fun f hf ↦ by
        rw [show (fun t : ℝ ↦ ∫ x : ℝ, continuousFPResidual H mT uHat ϖT x t * f x t) =
          fun t ↦ ∫ x in (-R_T - 1)..(R_T + 1), continuousFPResidual H mT uHat ϖT x t * f x t from
          funext fun t ↦ integral_real_eq_intervalIntegral_of_support hRT.le
            fun x hx ↦ by rw [hfp_supp t x hx, zero_mul]]
        exact continuous_intervalIntegral_swap (hfp_cont.mul hf)
    have hfp_sub : (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousFPResidual H mT uHat ϖT x t * uHat x t) -
        (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousFPResidual H mT uHat ϖT x t * u x t) =
        ∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousFPResidual H mT uHat ϖT x t * (uHat x t - u x t) := by
      rw [← intervalIntegral.integral_sub
        ((hI_cont uHat hwHat.2.2.2.1.continuous).intervalIntegrable 0 T)
        ((hI_cont u hu_cont).intervalIntegrable 0 T)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hint1 : IntervalIntegrable
          (fun x ↦ continuousFPResidual H mT uHat ϖT x t * uHat x t) volume (-R_T - 1) (R_T + 1) :=
        ((hfp_cont.comp (continuous_id'.prodMk continuous_const)).mul
          (hwHat.2.2.2.1.continuous.comp
            (continuous_id'.prodMk continuous_const))).intervalIntegrable _ _
      have hint2 : IntervalIntegrable
          (fun x ↦ continuousFPResidual H mT uHat ϖT x t * u x t) volume (-R_T - 1) (R_T + 1) :=
        ((hfp_cont.comp (continuous_id'.prodMk continuous_const)).mul
          (hu_cont.comp (continuous_id'.prodMk continuous_const))).intervalIntegrable _ _
      rw [integral_real_eq_intervalIntegral_of_support hRT.le
          (fun x hx ↦ by rw [hfp_supp t x hx, zero_mul]),
        integral_real_eq_intervalIntegral_of_support hRT.le
          (fun x hx ↦ by rw [hfp_supp t x hx, zero_mul]),
        integral_real_eq_intervalIntegral_of_support hRT.le
          (fun x hx ↦ by rw [hfp_supp t x hx, zero_mul]),
        ← intervalIntegral.integral_sub hint1 hint2]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    have hbal_sub : (∫ t in (0 : ℝ)..T, G_bal t * ϖT t) - (∫ t in (0 : ℝ)..T, G_bal t * ϖ t) =
        ∫ t in (0 : ℝ)..T, G_bal t * (ϖT t - ϖ t) := by
      have hint1 : IntervalIntegrable (fun t ↦ G_bal t * ϖT t) volume 0 T :=
        (hG_cont.mul hwHat.2.2.2.2.1.continuous.continuousOn).intervalIntegrable_of_Icc hT.le
      have hint2 : IntervalIntegrable (fun t ↦ G_bal t * ϖ t) volume 0 T :=
        intervalIntegrable_mul_of_continuousOn_of_bounded hT hG_cont hϖ_meas
          (fun t _ ↦ hϖ_lim_bd t)
      rw [← intervalIntegral.integral_sub hint1 hint2]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    have heq_target :
        1 * (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousHJResidual H uHat ϖT x t * mT x t) -
        (∫ z : ℝ × ℝ, continuousHJResidual H uHat ϖT z.1 z.2 ∂μ) +
        (1 * (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousFPResidual H mT uHat ϖT x t * uHat x t) -
          1 * (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousFPResidual H mT uHat ϖT x t * u x t)) +
        (1 * (∫ t in (0 : ℝ)..T, G_bal t * ϖT t) - 1 * (∫ t in (0 : ℝ)..T, G_bal t * ϖ t) +
          ((1 - 1) * (∫ t in (0 : ℝ)..T, Q t * ϖT t) -
            (1 - 1) * (∫ t in (0 : ℝ)..T, Q t * ϖ t))) =
        continuousWeakPairing H Q T μ u ϖ mT uHat ϖT := by
      rw [continuousWeakPairing_def]; dsimp only [G_bal]
      rw [one_mul, one_mul, one_mul, one_mul, one_mul, sub_self, zero_mul, zero_mul, sub_zero,
        add_zero, hfp_sub, hbal_sub]
    rwa [heq_target] at hlim
  refine ge_of_tendsto hcomb_lim ?_
  filter_upwards [(tendsto_order.mp hc').1 (1 / 2) (by norm_num),
    (tendsto_order.mp hρ0').2 1 zero_lt_one,
    (tendsto_order.mp (show Filter.Tendsto (fun n ↦ h (φ n) * R_α) Filter.atTop (nhds 0) by
      simpa using hh0'.mul_const R_α)).2 1 zero_lt_one]
    with n hc_gt hρ1 hhR
  have hc0 : 0 ≤ cSeq (φ n) := by linarith
  let M_T : ℕ := Nat.ceil (R_T / ρ (φ n))
  let mTn : ℕ → ℤ → ℝ := fun k i ↦ cSeq (φ n) * m₀ n k i
  have hmTn : IsCompactGridDensity M_T (N (φ n)) mTn := by
    refine ⟨fun k hk i ↦ mul_nonneg hc0
        (hwHat.2.2.2.2.2.2.2.1 _ (gridT_mem_Icc (hh' n) (hNh' n) hk) _),
      fun k _ i hi ↦ ?_⟩
    have hi1 : (M_T : ℝ) + 1 ≤ |(i : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast (by omega : (M_T : ℤ) + 1 ≤ |i|)
    have hgt : R_T < |gridX (ρ (φ n)) i| := by
      rw [gridX_apply, abs_mul, abs_of_pos (hρ' n)]
      nlinarith [(div_le_iff₀ (hρ' n)).mp (Nat.le_ceil (R_T / ρ (φ n)))]
    dsimp only [mTn, m₀]; rw [hwT.2.2.2.2.2.2.2.2 _ _ hgt, mul_zero]
  have hmTn0 : ∀ i : ℤ, mTn 0 i = cSeq (φ n) * mBar (gridX (ρ (φ n)) i) := fun i ↦ by
    dsimp only [mTn, m₀]; rw [show gridT (h (φ n)) 0 = 0 by simp [gridT_apply], hwT.2.2.2.2.2.1]
  have huHatN : ∀ i : ℤ, uHatG n (N (φ n)) i = uBar (gridX (ρ (φ n)) i) := fun i ↦ by
    dsimp only [uHatG, uHat]; rw [gridT_apply, hNh' n, hwHat.2.2.2.2.2.2.1]
  have huHat_lip : ∀ k ≤ N (φ n), ∀ i j : ℤ,
      |uHatG n k i - uHatG n k j| ≤ M_glob * |gridX (ρ (φ n)) i - gridX (ρ (φ n)) j| :=
    fun k hk i j ↦ slice_lip_of_deriv_bound hwHat.2.2.2.1 huHat_dx
      (gridT_mem_Icc (hh' n) (hNh' n) hk) _ _
  have hvar : 0 ≤ discreteMFGPairing l₀ V Q (ρ (φ n)) (h (φ n)) (N (φ n))
      mTn (uHatG n) (ϖTG n) (μT n) (fun k i ↦ mTn k i - mSeq (φ n) k i)
      (fun k i ↦ uHatG n k i - uSeq (φ n) k i) (fun k ↦ ϖTG n k - ϖSeq (φ n) k) / h (φ n) := by
    have hw := hw_sol (φ n); rw [isDiscreteWeakMFGSolution_iff] at hw
    exact div_nonneg (hw.2.2.2.2.2.2 M_T M_glob mTn (uHatG n) (ϖTG n) (μT n)
      hmTn hmTn0 huHatN huHat_lip (hsel n).1) (hh' n).le
  rw [discreteMFGPairing_def, mul_div_cancel_left₀ _ (hh' n).ne', Finset.sum_add_distrib,
    Finset.sum_add_distrib] at hvar
  have hhj_eq : (∑ k ∈ Finset.range (N (φ n)),
      ρ (φ n) * ∑' i : ℤ,
        discreteHJRes l₀ V (ρ (φ n)) (h (φ n)) (uHatG n) (ϖTG n) (μT n) k i *
          (mTn k i - mSeq (φ n) k i)) =
      cSeq (φ n) * (∑ k ∈ Finset.range (N (φ n)), h (φ n) * (ρ (φ n) * ∑' i : ℤ,
        (discreteHJRes l₀ V (ρ (φ n)) (h (φ n)) (uHatG n) (ϖTG n) (μT n) k i / h (φ n)) *
          m₀ n k i)) -
      (∑ k ∈ Finset.range (N (φ n)), h (φ n) * (ρ (φ n) * ∑' i : ℤ,
        (discreteHJRes l₀ V (ρ (φ n)) (h (φ n)) (uHatG n) (ϖTG n) (μT n) k i / h (φ n)) *
          mSeq (φ n) k i)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN := Finset.mem_range.mp hk
    let R_mx := max R R_T
    rw [tsum_eq_sum_ceil_Icc (hρ' n) (R := R_mx) _ (fun i hi ↦ by
        dsimp only [mTn]
        rw [hm₀_supp n k i (lt_of_le_of_lt (le_max_right _ _) hi),
          hm_supp (φ n) k hkN i (lt_of_le_of_lt (le_max_left _ _) hi), mul_zero, sub_self,
          mul_zero]),
      tsum_eq_sum_ceil_Icc (hρ' n) (R := R_mx) _ (fun i hi ↦ by
        rw [hm₀_supp n k i (lt_of_le_of_lt (le_max_right _ _) hi), mul_zero]),
      tsum_eq_sum_ceil_Icc (hρ' n) (R := R_mx) _ (fun i hi ↦ by
        rw [hm_supp (φ n) k hkN i (lt_of_le_of_lt (le_max_left _ _) hi), mul_zero])]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [mTn]; have hh_ne := (hh' n).ne'; field_simp
  have hfp_eq : (∑ k ∈ Finset.range (N (φ n)),
      ρ (φ n) * ∑' i : ℤ,
        discreteFPRes (ρ (φ n)) (h (φ n)) mTn (μT n) k i *
          (uHatG n (k + 1) i - uSeq (φ n) (k + 1) i)) =
      cSeq (φ n) * (∑ k ∈ Finset.range (N (φ n)), h (φ n) * (ρ (φ n) * ∑' i : ℤ,
        (discreteFPRes (ρ (φ n)) (h (φ n)) (m₀ n) (μT n) k i / h (φ n)) * uHatG n (k + 1) i)) -
      cSeq (φ n) * (∑ k ∈ Finset.range (N (φ n)), h (φ n) * (ρ (φ n) * ∑' i : ℤ,
        (discreteFPRes (ρ (φ n)) (h (φ n)) (m₀ n) (μT n) k i / h (φ n)) *
          uSeq (φ n) (k + 1) i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN := Finset.mem_range.mp hk
    have hfp0_supp : ∀ i : ℤ, R_T + 2 < |gridX (ρ (φ n)) i| →
        discreteFPRes (ρ (φ n)) (h (φ n)) (m₀ n) (μT n) k i = 0 := fun i hi ↦
      discreteFPRes_dirac_eq_zero_of_abs_gt (hρ' n) hρ1.le (hh' n).le hhR.le
        (fun l _ j hj ↦ hm₀_supp n l j hj) (fun j ↦ (hsel n).2 k hkN j) hkN hi
    have hfp1_supp : ∀ i : ℤ, R_T + 2 < |gridX (ρ (φ n)) i| →
        discreteFPRes (ρ (φ n)) (h (φ n)) mTn (μT n) k i = 0 := fun i hi ↦ by
      dsimp only [mTn]
      rw [discreteFPRes_smul (hρ' n) (fun l _ j hj ↦ hm₀_supp n l j hj) hkN i, hfp0_supp i hi,
        mul_zero]
    rw [tsum_eq_sum_ceil_Icc (hρ' n) (R := R_T + 2) _
        (fun i hi ↦ by rw [hfp1_supp i hi, zero_mul]),
      tsum_eq_sum_ceil_Icc (hρ' n) (R := R_T + 2) _
        (fun i hi ↦ by rw [hfp0_supp i hi, zero_div, zero_mul]),
      tsum_eq_sum_ceil_Icc (hρ' n) (R := R_T + 2) _
        (fun i hi ↦ by rw [hfp0_supp i hi, zero_div, zero_mul])]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [mTn]
    rw [discreteFPRes_smul (hρ' n) (fun l _ j hj ↦ hm₀_supp n l j hj) hkN i]
    have hh_ne := (hh' n).ne'; field_simp
  have hbal_eq : (∑ k ∈ Finset.range (N (φ n)),
      discreteBalRes Q (ρ (φ n)) (h (φ n)) mTn (μT n) k * (ϖTG n k - ϖSeq (φ n) k)) =
      cSeq (φ n) * (∑ k ∈ Finset.range (N (φ n)), h (φ n) *
        ((discreteBalRes Q (ρ (φ n)) (h (φ n)) (m₀ n) (μT n) k / h (φ n)) * ϖTG n k)) -
      cSeq (φ n) * (∑ k ∈ Finset.range (N (φ n)), h (φ n) *
        ((discreteBalRes Q (ρ (φ n)) (h (φ n)) (m₀ n) (μT n) k / h (φ n)) * ϖSeq (φ n) k)) +
      ((1 - cSeq (φ n)) * (∑ k ∈ Finset.range (N (φ n)), h (φ n) *
        (Q (gridT (h (φ n)) k) * ϖTG n k)) -
      (1 - cSeq (φ n)) * (∑ k ∈ Finset.range (N (φ n)), h (φ n) *
        (Q (gridT (h (φ n)) k) * ϖSeq (φ n) k))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hh_ne := (hh' n).ne'
    calc discreteBalRes Q (ρ (φ n)) (h (φ n)) mTn (μT n) k * (ϖTG n k - ϖSeq (φ n) k)
        = h (φ n) * ((discreteBalRes Q (ρ (φ n)) (h (φ n)) mTn (μT n) k / h (φ n)) *
            (ϖTG n k - ϖSeq (φ n) k)) := by field_simp
      _ = _ := by
          dsimp only [mTn]
          rw [discreteBalRes_smul_div (hρ' n) hh_ne (fun j hj ↦ hm₀_supp n k j hj)]; ring
  linarith

/-- **Proposition 7.7 (Estimate-Explicit Form for Arbitrary Discrete Weak Solutions)**: any
sequence of `IsDiscreteWeakMFGSolution`s satisfying uniform compact-support, mass, price, spatial
Lipschitz, and local space-time regularity bounds along meshes `(ρ_n, h_n) → 0` with
`ρ_n ^ 2 / h_n → 0` admits a convergent subsequence solving `IsContinuousWeakMFGSolution`. Because
raw `IsDiscreteWeakMFGSolution`s leave `u_{i,0}` unconstrained and Proposition 7.7 in
`arXiv:2403.02785v2` omits the CFL condition `ρ_n / h_n ≤ C₀` and discrete initial quadrature mass
normalization (see `README.md#formalization-notes` §7), those uniform bounds do not follow for raw
weak solutions
without the repairs formalized in `prop_convergence`. -/
theorem prop_convergence_of_estimates {l₀ V uBar mBar Q : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ C_data T R C_m M_ϖ L_x : ℝ} {ρ h : ℕ → ℝ} {N M_x : ℕ → ℕ}
    {mSeq uSeq : ℕ → ℕ → ℤ → ℝ} {ϖSeq : ℕ → ℕ → ℝ}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hBdd2 : HasBoundedSecondDerivatives V uBar mBar C_data) (hQ : IsC1SupplyOn Q T)
    (hR : 0 < R) (hCm : 0 ≤ C_m) (hMϖ : 0 ≤ M_ϖ) (hLx : 0 ≤ L_x)
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T)
    (hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0)) (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    (hratio : Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0))
    (hw_sol : ∀ n, IsDiscreteWeakMFGSolution l₀ V Q mBar uBar (ρ n) (h n) (M_x n) (N n)
      (mSeq n) (uSeq n) (ϖSeq n))
    (hm_supp : ∀ n, ∀ k < N n, ∀ i : ℤ, R < |gridX (ρ n) i| → mSeq n k i = 0)
    (hm_mass : ∀ n, ∀ k < N n, (∑' i : ℤ, mSeq n k i * ρ n) ≤ C_m)
    (hϖ_bd : ∀ n, ∀ k < N n, |ϖSeq n k| ≤ M_ϖ)
    (hu_lip : ∀ n, ∀ k ≤ N n, ∀ i j : ℤ,
      |uSeq n k i - uSeq n k j| ≤ L_x * |gridX (ρ n) i - gridX (ρ n) j|)
    (hu_box : ∀ R₀ ≥ 0, ∃ C_u ≥ 0, ∃ L_t ≥ 0, ∀ n,
      (∀ k ≤ N n, ∀ i : ℤ, |gridX (ρ n) i| ≤ R₀ + 2 → |uSeq n k i| ≤ C_u) ∧
      (∀ k < N n, ∀ i : ℤ, |gridX (ρ n) i| ≤ R₀ + 2 →
        |uSeq n k i - uSeq n (k + 1) i| ≤ L_t * h n)) :
    ∃ (φ : ℕ → ℕ) (μ : Measure (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ),
      StrictMono φ ∧ IsFiniteMeasure μ ∧ μ ((Set.Icc (-R) R ×ˢ Set.Icc 0 T)ᶜ) = 0 ∧
      Continuous (Function.uncurry u) ∧ Measurable ϖ ∧ (∀ t : ℝ, |ϖ t| ≤ M_ϖ) ∧
      (∀ g : ℝ × ℝ → ℝ, Continuous g → Filter.Tendsto
        (fun n ↦ ∫ z : ℝ × ℝ, g z
          ∂discreteSpacetimeMeasure (ρ (φ n)) (h (φ n)) T (N (φ n)) (mSeq (φ n)))
        Filter.atTop (nhds (∫ z : ℝ × ℝ, g z ∂μ))) ∧
      (∀ K > 0, ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ x ∈ Set.Icc (-K) K, ∀ t ∈ Set.Icc 0 T,
        |interpGridValue (ρ (φ n)) (h (φ n)) (N (φ n)) (uSeq (φ n)) x t - u x t| < ε ∧
        |stepGridValue (ρ (φ n)) (h (φ n)) (N (φ n)) (uSeq (φ n)) x t - u x t| < ε) ∧
      (∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 T) → Filter.Tendsto
        (fun n ↦ ∫ t in (0 : ℝ)..T, g t * stepGridPrice (h (φ n)) (N (φ n)) (ϖSeq (φ n)) t)
        Filter.atTop (nhds (∫ t in (0 : ℝ)..T, g t * ϖ t))) ∧
      IsContinuousWeakMFGSolution H Q mBar uBar T R μ u ϖ :=
  prop_convergence_rescaled (cSeq := fun _ ↦ 1) hLeg hBdd2 hQ hR hCm hMϖ hLx hρ hh hNh
    hρ0 hh0 hratio tendsto_const_nhds
    (fun n ↦ by simpa only [one_mul] using hw_sol n) hm_supp hm_mass hϖ_bd hu_lip hu_box

private lemma slValueGrid_abs_le_on_Icc_explicit {l₀ V uBar : ℝ → ℝ}
    {κ T ρ h M_ϖ R : ℝ} {Lv Lu : NNReal} {N : ℕ} (hT : (N : ℝ) * h = T)
    (hl₀ : IsUniformlyConvexCost l₀ κ) (hData : HasLipschitzConvexData V uBar Lv Lu)
    (hρ : 0 < ρ) (hh : 0 < h) (hV_bdd : BddBelow (Set.range V)) (ϖ : ℕ → ℝ)
    (hϖ : ∀ k < N, |ϖ k| ≤ M_ϖ) (hR : 0 ≤ R) :
    let cV := hV_bdd.some
    let M₀ := |deriv l₀ 0| + max M_ϖ 0 + ((Lu : ℝ) + T * (Lv : ℝ))
    let C_ub := |uBar 0| + (Lu : ℝ) * R + T * (|l₀ 0| + |V 0| + (Lv : ℝ) * R)
    let C_lb := |uBar 0| + (Lu : ℝ) * R + T * (|cV| + |l₀ 0| + M₀ ^ 2 / (2 * κ))
    ∀ k ≤ N, ∀ i : ℤ, |gridX ρ i| ≤ R → |slValueGrid l₀ V uBar ρ h N ϖ k i| ≤ max C_ub C_lb := by
  intro cV M₀ C_ub C_lb k hk i hiR
  have hκ : 0 < κ := hl₀.2.1
  have hT0 : 0 ≤ T := by rw [← hT]; exact mul_nonneg (Nat.cast_nonneg N) hh.le
  have h_ub := slValueGrid_le_zero_control N hl₀ hData hρ hh ϖ k hk i
  have h_lb := slValueGrid_ge_linear_lower N hl₀ hData hρ hh hV_bdd ϖ hϖ k hk i
  have hu_abs : |uBar (gridX ρ i)| ≤ |uBar 0| + (Lu : ℝ) * R := by
    have hd := hData.2.2.1.dist_le_mul (gridX ρ i) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at hd
    have h1 := (abs_le.mp hd).2
    have h2 : (Lu : ℝ) * |gridX ρ i| ≤ (Lu : ℝ) * R :=
      mul_le_mul_of_nonneg_left hiR (NNReal.coe_nonneg Lu)
    have h3 := abs_sub_abs_le_abs_sub (uBar (gridX ρ i)) (uBar 0)
    linarith [abs_nonneg (uBar 0), le_abs_self (uBar 0)]
  have hV_abs : |V (gridX ρ i)| ≤ |V 0| + (Lv : ℝ) * R := by
    have hd := hData.1.dist_le_mul (gridX ρ i) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at hd
    have h1 := (abs_le.mp hd).2
    have h2 : (Lv : ℝ) * |gridX ρ i| ≤ (Lv : ℝ) * R :=
      mul_le_mul_of_nonneg_left hiR (NNReal.coe_nonneg Lv)
    have h3 := abs_sub_abs_le_abs_sub (V (gridX ρ i)) (V 0)
    linarith [abs_nonneg (V 0), le_abs_self (V 0)]
  have hdt_le : ((N - k : ℕ) : ℝ) * h ≤ T := by
    rw [← hT]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N k)) hh.le
  have hdt_nn : 0 ≤ ((N - k : ℕ) : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
  have h_upper : slValueGrid l₀ V uBar ρ h N ϖ k i ≤ C_ub := by
    have hsum_le : l₀ 0 + V (gridX ρ i) ≤ |l₀ 0| + |V 0| + (Lv : ℝ) * R := by
      linarith [le_abs_self (l₀ 0), le_abs_self (V (gridX ρ i))]
    have hmul_le : ((N - k : ℕ) : ℝ) * h * (l₀ 0 + V (gridX ρ i)) ≤
        T * (|l₀ 0| + |V 0| + (Lv : ℝ) * R) := by
      rcases le_total 0 (l₀ 0 + V (gridX ρ i)) with hpos | hneg
      · exact mul_le_mul hdt_le hsum_le hpos (by positivity)
      · exact (mul_nonpos_of_nonneg_of_nonpos hdt_nn hneg).trans (by positivity)
    have hu_le : uBar (gridX ρ i) ≤ |uBar 0| + (Lu : ℝ) * R := (le_abs_self _).trans hu_abs
    dsimp only [C_ub]; linarith
  have h_lower : -C_lb ≤ slValueGrid l₀ V uBar ρ h N ϖ k i := by
    have hu_ge : -(|uBar 0| + (Lu : ℝ) * R) ≤ uBar 0 - (Lu : ℝ) * |gridX ρ i| := by
      have h1 : -(uBar 0) ≤ |uBar 0| := neg_le_abs (uBar 0)
      have h2 : (Lu : ℝ) * |gridX ρ i| ≤ (Lu : ℝ) * R :=
        mul_le_mul_of_nonneg_left hiR (NNReal.coe_nonneg Lu)
      linarith
    have hterm_ge : -(|cV| + |l₀ 0| + M₀ ^ 2 / (2 * κ)) ≤ cV + l₀ 0 - M₀ ^ 2 / (2 * κ) := by
      linarith [neg_abs_le cV, neg_abs_le (l₀ 0)]
    have hmul_ge : -(T * (|cV| + |l₀ 0| + M₀ ^ 2 / (2 * κ))) ≤
        ((N - k : ℕ) : ℝ) * h * (cV + l₀ 0 - M₀ ^ 2 / (2 * κ)) := by
      have hpos : 0 ≤ |cV| + |l₀ 0| + M₀ ^ 2 / (2 * κ) := by positivity
      have h1 : -(((N - k : ℕ) : ℝ) * h * (|cV| + |l₀ 0| + M₀ ^ 2 / (2 * κ))) ≤
          ((N - k : ℕ) : ℝ) * h * (cV + l₀ 0 - M₀ ^ 2 / (2 * κ)) := by
        nlinarith [mul_le_mul_of_nonneg_left hterm_ge hdt_nn]
      have h2 : ((N - k : ℕ) : ℝ) * h * (|cV| + |l₀ 0| + M₀ ^ 2 / (2 * κ)) ≤
          T * (|cV| + |l₀ 0| + M₀ ^ 2 / (2 * κ)) :=
        mul_le_mul_of_nonneg_right hdt_le hpos
      linarith
    rw [hT] at h_lb
    dsimp only [C_lb, M₀, cV] at hmul_ge ⊢
    linarith
  exact abs_le.mpr ⟨by linarith [le_max_right C_ub C_lb], h_upper.trans (le_max_left C_ub C_lb)⟩

private lemma discreteMFG_uniform_estimates {l₀ V uBar mBar Q : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ RBar T C₀ : ℝ} {Lv Lu : NNReal} {ρ h : ℕ → ℝ} {N : ℕ → ℕ}
    {mSeq uSeq αSeq : ℕ → ℕ → ℤ → ℝ} {ϖSeq : ℕ → ℕ → ℝ} {cSeq : ℕ → ℝ}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ) (hData : HasLipschitzConvexData V uBar Lv Lu)
    (hQ : IsC1SupplyOn Q T) (hmBar : IsCompactlySupportedProbDensity mBar RBar) (hC₀ : 0 ≤ C₀)
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T)
    (hCFL : ∀ n, ρ n / h n ≤ C₀) (hc_pos : ∀ n, 0 < cSeq n)
    (hmBar_mass : ∀ n, (∑' i : ℤ, (cSeq n * mBar (gridX (ρ n) i)) * ρ n) = 1)
    (hsol : ∀ n, IsDiscreteMFGSolution H l₀ V uBar (fun x ↦ cSeq n * mBar x) Q T
      (ρ n) (h n) (N n) (mSeq n) (uSeq n) (αSeq n) (ϖSeq n)) :
    ∃ (M_ϖ L_x R_lim : ℝ) (M_x : ℕ → ℕ),
      0 ≤ M_ϖ ∧ 0 ≤ L_x ∧ 0 < R_lim ∧
      (∀ n, IsDiscreteWeakMFGSolution l₀ V Q (fun x ↦ cSeq n * mBar x) uBar
        (ρ n) (h n) (M_x n) (N n) (mSeq n) (uSeq n) (ϖSeq n)) ∧
      (∀ n, ∀ k ≤ N n, (∀ i : ℤ, 0 ≤ mSeq n k i) ∧ (∑' i : ℤ, mSeq n k i * ρ n) = 1) ∧
      (∀ n, ∀ k < N n, ∀ i : ℤ, R_lim < |gridX (ρ n) i| → mSeq n k i = 0) ∧
      (∀ n, ∀ k < N n, |ϖSeq n k| ≤ M_ϖ) ∧
      (∀ n, ∀ k ≤ N n, ∀ i j : ℤ,
        |uSeq n k i - uSeq n k j| ≤ L_x * |gridX (ρ n) i - gridX (ρ n) j|) ∧
      (∀ R₀ ≥ 0, ∃ C_u ≥ 0, ∃ L_t ≥ 0, ∀ n,
        (∀ k ≤ N n, ∀ i : ℤ, |gridX (ρ n) i| ≤ R₀ + 2 → |uSeq n k i| ≤ C_u) ∧
        (∀ k < N n, ∀ i : ℤ, |gridX (ρ n) i| ≤ R₀ + 2 →
          |uSeq n k i - uSeq n (k + 1) i| ≤ L_t * h n)) := by
  have hT : 0 < T := hQ.1
  have hRBar : 0 < RBar := hmBar.1
  have hκ : 0 < κ := hLeg.1.2.1
  let mBar_n : ℕ → ℝ → ℝ := fun n x ↦ cSeq n * mBar x
  have hmBar_nn : ∀ n x, 0 ≤ mBar_n n x := fun n x ↦ mul_nonneg (hc_pos n).le (hmBar.2.1 x)
  have hmBar_sum : ∀ n, Summable (fun i : ℤ ↦ mBar_n n (gridX (ρ n) i)) := fun n ↦ by
    refine summable_of_ne_finset_zero
      (s := Finset.Icc (-(Nat.ceil (RBar / ρ n) : ℤ)) (Nat.ceil (RBar / ρ n) : ℤ)) fun i hi ↦ ?_
    have hi_gt : (Nat.ceil (RBar / ρ n) : ℤ) < |i| :=
      not_le.mp fun hle ↦ hi (Finset.mem_Icc.mpr (abs_le.mp hle))
    have hj1 : (Nat.ceil (RBar / ρ n) : ℝ) + 1 ≤ |(i : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast (by omega : (Nat.ceil (RBar / ρ n) : ℤ) + 1 ≤ |i|)
    have hgt : RBar < |gridX (ρ n) i| := by
      rw [gridX_apply, abs_mul, abs_of_pos (hρ n)]
      nlinarith [(div_le_iff₀ (hρ n)).mp (Nat.le_ceil (RBar / ρ n))]
    dsimp only [mBar_n]; rw [hmBar.eq_zero_of_abs_gt hgt, mul_zero]
  have hmass : ∀ n, ∀ k ≤ N n, (∀ i : ℤ, 0 ≤ mSeq n k i) ∧ (∑' i : ℤ, mSeq n k i * ρ n) = 1 :=
    fun n k hk ↦ by
      have hm := (hsol n).m_nonneg_and_mass_one (hmBar_nn n) (hmBar_sum n) (hmBar_mass n) hk
      exact ⟨hm.1, hm.2.2⟩
  choose M_x _ hw_sol using fun n ↦
    (hsol n).isDiscreteWeakMFGSolution hLeg hData (hmBar_nn n) fun x hx ↦ by
      rw [hmBar.eq_zero_of_abs_gt hx, mul_zero]
  obtain ⟨C_Q, _, hQ_bd⟩ := hQ.exists_bound
  let L_x : ℝ := (Lu : ℝ) + T * (Lv : ℝ)
  have hLx0 : 0 ≤ L_x := by positivity
  let M_ϖ : ℝ := max (|deriv l₀ (-C_Q)| + L_x) (|deriv l₀ C_Q| + L_x)
  have hMϖ0 : 0 ≤ M_ϖ := le_trans (add_nonneg (abs_nonneg _) hLx0) (le_max_left _ _)
  have hϖ_bd : ∀ n, ∀ k < N n, |ϖSeq n k| ≤ M_ϖ := fun n k hk ↦
    abs_price_le_of_discreteMFGSolution (hsol n) hLeg hData (hmBar_nn n) (hmBar_sum n)
      (hmBar_mass n) (fun k' hk' ↦ hQ_bd _ (gridT_mem_Icc (hh n) (hNh n) hk'.le)) k hk
  have hu_lip : ∀ n, ∀ k ≤ N n, ∀ i j : ℤ,
      |uSeq n k i - uSeq n k j| ≤ L_x * |gridX (ρ n) i - gridX (ρ n) j| := fun n k hk i j ↦ by
    rw [(hsol n).u_eq_slValueGrid hk i, (hsol n).u_eq_slValueGrid hk j]
    exact slValueGrid_gridLipschitz_horizon (hNh n) hLeg.1 hData (hρ n) (hh n) (ϖSeq n) hk i j
  have hu_box : ∀ R₀ ≥ 0, ∃ C_u ≥ 0, ∃ L_t ≥ 0, ∀ n,
      (∀ k ≤ N n, ∀ i : ℤ, |gridX (ρ n) i| ≤ R₀ + 2 → |uSeq n k i| ≤ C_u) ∧
      (∀ k < N n, ∀ i : ℤ, |gridX (ρ n) i| ≤ R₀ + 2 →
        |uSeq n k i - uSeq n (k + 1) i| ≤ L_t * h n) := by
    intro R₀ hR₀
    let R₁ : ℝ := R₀ + 2
    let cV : ℝ := hLeg.2.1.some
    let M₀ : ℝ := |deriv l₀ 0| + max M_ϖ 0 + L_x
    let C_ub : ℝ := |uBar 0| + (Lu : ℝ) * R₁ + T * (|l₀ 0| + |V 0| + (Lv : ℝ) * R₁)
    let C_lb : ℝ := |uBar 0| + (Lu : ℝ) * R₁ + T * (|cV| + |l₀ 0| + M₀ ^ 2 / (2 * κ))
    let C_star := (2 * (L_x + |deriv l₀ 0| + M_ϖ)) / κ
    let L_t := |l₀ 0| + |V 0| + (Lv : ℝ) * R₁ +
      (L_x + |deriv l₀ 0| + M_ϖ) * C_star + (κ / 2) * C_star ^ 2
    refine ⟨max C_ub C_lb, by positivity, L_t, by positivity, fun n ↦ ⟨fun k hk i hi ↦ ?_,
      fun k hk i hi ↦ ?_⟩⟩
    · rw [(hsol n).u_eq_slValueGrid hk i]
      exact slValueGrid_abs_le_on_Icc_explicit (hNh n) hLeg.1 hData (hρ n) (hh n) hLeg.2.1
        (ϖSeq n) (hϖ_bd n) (by linarith) k hk i hi
    · rw [(hsol n).u_eq_slValueGrid hk.le i, (hsol n).u_eq_slValueGrid (Nat.succ_le_of_lt hk) i]
      exact abs_slValueGrid_step_sub_le (hNh n) hLeg.1 hData (hρ n) (hh n) (ϖSeq n) (hϖ_bd n)
        hk hi
  let C_star : ℝ := (2 * (L_x + |deriv l₀ 0| + M_ϖ)) / κ
  have hC_star0 : 0 ≤ C_star := by positivity
  let R_lim : ℝ := RBar + T * (C_star + C₀)
  have hR_lim_pos : 0 < R_lim := by positivity
  have hm_supp : ∀ n, ∀ k < N n, ∀ i : ℤ, R_lim < |gridX (ρ n) i| → mSeq n k i = 0 :=
    fun n k hk i hi ↦ by
      have hα_bd : ∀ k' < N n, ∀ j : ℤ, |αSeq n k' j| ≤ C_star := fun k' hk' j ↦
        (abs_optimalControl_le_of_slMinimizerSet hLeg.1 (hρ n) (hh n)
          (hu_lip n (k' + 1) (Nat.succ_le_of_lt hk'))
          ((hsol n).2.2.2.2.2.2.1 k' hk' j)).trans
          (div_le_div_of_nonneg_right (by linarith [hϖ_bd n k' hk']) hκ.le)
      rw [(hsol n).m_eq_slDensityGrid hk.le i]
      exact slDensityGrid_compact_support (hρ n) (hh n) (hNh n) hC_star0 (hCFL n)
        (fun x hx ↦ by rw [hmBar.eq_zero_of_abs_gt hx, mul_zero])
        hα_bd hk.le hi
  exact ⟨M_ϖ, L_x, R_lim, M_x, hMϖ0, hLx0, hR_lim_pos, hw_sol, hmass, hm_supp, hϖ_bd, hu_lip,
    hu_box⟩

/-- **Subsequential convergence for `IsDiscreteMFGSolution`s with asymptotically normalized initial
quadrature mass**: derives all uniform support, mass, price, and space-time value estimates directly
from the standing assumptions plus CFL `ρ_n / h_n ≤ C₀`, yields a continuous weak MFG solution
with total spacetime mass `μ Set.univ = ENNReal.ofReal T`, and feeds both `prop_convergence` and
`ContinuousExistence.exists_isContinuousWeakMFGSolution_of_assumptions`. -/
theorem prop_convergence_rescaled_of_discreteMFGSolution {l₀ V uBar mBar Q : ℝ → ℝ}
    {H : ℝ → ℝ → ℝ} {κ C_data RBar T C₀ : ℝ} {Lv Lu : NNReal} {ρ h : ℕ → ℝ} {N : ℕ → ℕ}
    {mSeq uSeq αSeq : ℕ → ℕ → ℤ → ℝ} {ϖSeq : ℕ → ℕ → ℝ} {cSeq : ℕ → ℝ}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hBdd2 : HasBoundedSecondDerivatives V uBar mBar C_data)
    (hData : HasLipschitzConvexData V uBar Lv Lu) (hQ : IsC1SupplyOn Q T)
    (hmBar : IsCompactlySupportedProbDensity mBar RBar) (hC₀ : 0 ≤ C₀)
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T)
    (hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0)) (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    (hratio : Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0))
    (hCFL : ∀ n, ρ n / h n ≤ C₀) (hc_pos : ∀ n, 0 < cSeq n)
    (hc_lim : Filter.Tendsto cSeq Filter.atTop (nhds 1))
    (hmBar_mass : ∀ n, (∑' i : ℤ, (cSeq n * mBar (gridX (ρ n) i)) * ρ n) = 1)
    (hsol : ∀ n, IsDiscreteMFGSolution H l₀ V uBar (fun x ↦ cSeq n * mBar x) Q T
      (ρ n) (h n) (N n) (mSeq n) (uSeq n) (αSeq n) (ϖSeq n)) :
    ∃ (φ : ℕ → ℕ) (R_lim M_ϖ : ℝ) (μ : Measure (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ),
      0 < R_lim ∧ 0 ≤ M_ϖ ∧ StrictMono φ ∧ IsFiniteMeasure μ ∧
      μ ((Set.Icc (-R_lim) R_lim ×ˢ Set.Icc 0 T)ᶜ) = 0 ∧ μ Set.univ = ENNReal.ofReal T ∧
      Continuous (Function.uncurry u) ∧ Measurable ϖ ∧ (∀ t : ℝ, |ϖ t| ≤ M_ϖ) ∧
      (∀ g : ℝ × ℝ → ℝ, Continuous g → Filter.Tendsto
        (fun n ↦ ∫ z : ℝ × ℝ, g z
          ∂discreteSpacetimeMeasure (ρ (φ n)) (h (φ n)) T (N (φ n)) (mSeq (φ n)))
        Filter.atTop (nhds (∫ z : ℝ × ℝ, g z ∂μ))) ∧
      (∀ K > 0, ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ x ∈ Set.Icc (-K) K, ∀ t ∈ Set.Icc 0 T,
        |interpGridValue (ρ (φ n)) (h (φ n)) (N (φ n)) (uSeq (φ n)) x t - u x t| < ε ∧
        |stepGridValue (ρ (φ n)) (h (φ n)) (N (φ n)) (uSeq (φ n)) x t - u x t| < ε) ∧
      (∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 T) → Filter.Tendsto
        (fun n ↦ ∫ t in (0 : ℝ)..T, g t * stepGridPrice (h (φ n)) (N (φ n)) (ϖSeq (φ n)) t)
        Filter.atTop (nhds (∫ t in (0 : ℝ)..T, g t * ϖ t))) ∧
      IsContinuousWeakMFGSolution H Q mBar uBar T R_lim μ u ϖ := by
  have hT : 0 < T := hQ.1
  obtain ⟨M_ϖ, L_x, R_lim, M_x, hMϖ0, hLx0, hR_lim_pos, hw_sol, hmass, hm_supp, hϖ_bd,
    hu_lip, hu_box⟩ := discreteMFG_uniform_estimates hLeg hData hQ hmBar hC₀ hρ hh hNh hCFL
      hc_pos hmBar_mass hsol
  have hm_mass : ∀ n, ∀ k < N n, (∑' i : ℤ, mSeq n k i * ρ n) ≤ 1 :=
    fun n k hk ↦ (hmass n k hk.le).2.le
  obtain ⟨φ, μ, u, ϖ, hφ_mono, hμ_fin, hμ_supp, hu_cont, hϖ_meas, hϖ_lim_bd,
    hmeas_int, hu_unif, hprice_int, hweak_sol⟩ :=
    prop_convergence_rescaled hLeg hBdd2 hQ hR_lim_pos zero_le_one hMϖ0 hLx0 hρ hh hNh
      hρ0 hh0 hratio hc_lim hw_sol hm_supp hm_mass hϖ_bd hu_lip hu_box
  have hμ_real : Measure.real μ Set.univ = T := by
    have h1 := hmeas_int (fun _ ↦ (1 : ℝ)) continuous_const
    have hconst : (fun n ↦ ∫ z : ℝ × ℝ, (1 : ℝ)
          ∂discreteSpacetimeMeasure (ρ (φ n)) (h (φ n)) T (N (φ n)) (mSeq (φ n))) =
        fun _ ↦ T := funext fun n ↦ by
      have huniv := discreteSpacetimeMeasure_univ_eq (hρ (φ n)) (hh (φ n)) hT (hNh (φ n))
        (fun k hk i ↦ (hmass (φ n) k hk.le).1 i) (hm_supp (φ n))
      have hsum_eq : ∑ k ∈ Finset.range (N (φ n)),
          h (φ n) * ∑' i : ℤ, mSeq (φ n) k i * ρ (φ n) = T := by
        rw [Finset.sum_congr rfl fun k hk ↦ by
            rw [(hmass (φ n) k (Finset.mem_range.mp hk).le).2, mul_one],
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, hNh (φ n)]
      rw [hsum_eq] at huniv
      rw [integral_const, smul_eq_mul, mul_one, Measure.real, huniv, ENNReal.toReal_ofReal hT.le]
    rw [hconst] at h1
    have hμ_int : (∫ z : ℝ × ℝ, (1 : ℝ) ∂μ) = Measure.real μ Set.univ := by
      rw [integral_const, smul_eq_mul, mul_one]
    rw [hμ_int] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hμ_univ : μ Set.univ = ENNReal.ofReal T := by
    rw [← hμ_real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)]
  exact ⟨φ, R_lim, M_ϖ, μ, u, ϖ, hR_lim_pos, hMϖ0, hφ_mono, hμ_fin, hμ_supp, hμ_univ,
    hu_cont, hϖ_meas, hϖ_lim_bd, hmeas_int, hu_unif, hprice_int, hweak_sol⟩

/-- **Proposition 7.7** of `arXiv:2403.02785v2` (repaired formulation):
under the standing assumptions (`IsLegendreMFGHamiltonian`, `HasBoundedSecondDerivatives`,
`HasLipschitzConvexData`, `IsC1SupplyOn`, `IsCompactlySupportedProbDensity`), the CFL condition
`ρ_n / h_n ≤ C₀` (`README.md#formalization-notes` §7), and discrete initial quadrature mass
`∑' i, mBar (gridX (ρ n) i) * ρ n = 1`, any sequence of discrete Semi-Lagrangian solutions
`IsDiscreteMFGSolution` along meshes `(ρ_n, h_n) → 0` with `ρ_n ^ 2 / h_n → 0` admits a common
strictly monotone subsequence converging weakly as spacetime measures (to mass `ENNReal.ofReal T`),
uniformly on compact subsets for values, and weak-* for prices to a continuous Minty weak
solution `IsContinuousWeakMFGSolution`. Note `HasHamiltonianDerivBounds` is used upstream in
Section 6 (`exists_isDiscreteMFGSolution`) and in `ContinuousExistence` to construct such solutions
without discrete quadrature normalization. -/
theorem prop_convergence {l₀ V uBar mBar Q : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ C_data RBar T C₀ : ℝ} {Lv Lu : NNReal} {ρ h : ℕ → ℝ} {N : ℕ → ℕ}
    {mSeq uSeq αSeq : ℕ → ℕ → ℤ → ℝ} {ϖSeq : ℕ → ℕ → ℝ}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hBdd2 : HasBoundedSecondDerivatives V uBar mBar C_data)
    (hData : HasLipschitzConvexData V uBar Lv Lu) (hQ : IsC1SupplyOn Q T)
    (hmBar : IsCompactlySupportedProbDensity mBar RBar) (hC₀ : 0 ≤ C₀)
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T)
    (hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0)) (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    (hratio : Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0))
    (hCFL : ∀ n, ρ n / h n ≤ C₀)
    (hmBar_mass : ∀ n, (∑' i : ℤ, mBar (gridX (ρ n) i) * ρ n) = 1)
    (hsol : ∀ n, IsDiscreteMFGSolution H l₀ V uBar mBar Q T
      (ρ n) (h n) (N n) (mSeq n) (uSeq n) (αSeq n) (ϖSeq n)) :
    ∃ (φ : ℕ → ℕ) (R_lim M_ϖ : ℝ) (μ : Measure (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ),
      0 < R_lim ∧ 0 ≤ M_ϖ ∧ StrictMono φ ∧ IsFiniteMeasure μ ∧
      μ ((Set.Icc (-R_lim) R_lim ×ˢ Set.Icc 0 T)ᶜ) = 0 ∧ μ Set.univ = ENNReal.ofReal T ∧
      Continuous (Function.uncurry u) ∧ Measurable ϖ ∧ (∀ t : ℝ, |ϖ t| ≤ M_ϖ) ∧
      (∀ g : ℝ × ℝ → ℝ, Continuous g → Filter.Tendsto
        (fun n ↦ ∫ z : ℝ × ℝ, g z
          ∂discreteSpacetimeMeasure (ρ (φ n)) (h (φ n)) T (N (φ n)) (mSeq (φ n)))
        Filter.atTop (nhds (∫ z : ℝ × ℝ, g z ∂μ))) ∧
      (∀ K > 0, ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ x ∈ Set.Icc (-K) K, ∀ t ∈ Set.Icc 0 T,
        |interpGridValue (ρ (φ n)) (h (φ n)) (N (φ n)) (uSeq (φ n)) x t - u x t| < ε ∧
        |stepGridValue (ρ (φ n)) (h (φ n)) (N (φ n)) (uSeq (φ n)) x t - u x t| < ε) ∧
      (∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 T) → Filter.Tendsto
        (fun n ↦ ∫ t in (0 : ℝ)..T, g t * stepGridPrice (h (φ n)) (N (φ n)) (ϖSeq (φ n)) t)
        Filter.atTop (nhds (∫ t in (0 : ℝ)..T, g t * ϖ t))) ∧
      IsContinuousWeakMFGSolution H Q mBar uBar T R_lim μ u ϖ :=
  prop_convergence_rescaled_of_discreteMFGSolution (cSeq := fun _ ↦ 1) hLeg hBdd2 hData hQ
    hmBar hC₀ hρ hh hNh hρ0 hh0 hratio hCFL (fun _ ↦ zero_lt_one) tendsto_const_nhds
    (fun n ↦ by simpa only [one_mul] using hmBar_mass n)
    (fun n ↦ by simpa only [one_mul] using hsol n)

/-- **Remark 7.8 (Whole-sequence uniform convergence under limit uniqueness)**: if every
subsequential compact-uniform continuous limit agrees with `u` on `ℝ × [0, T]`, then the whole
sequences `interpGridValue` and `stepGridValue` converge uniformly to `u` on every compact box
`[-K, K] × [0, T]`. -/
theorem remark_whole_sequence_uniform_convergence {T L_x : ℝ} {ρ h : ℕ → ℝ} {N : ℕ → ℕ}
    {uSeq : ℕ → ℕ → ℤ → ℝ} {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hLx : 0 ≤ L_x)
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T)
    (hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0)) (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    (hu_lip : ∀ n, ∀ k ≤ N n, ∀ i j : ℤ,
      |uSeq n k i - uSeq n k j| ≤ L_x * |gridX (ρ n) i - gridX (ρ n) j|)
    (hu_box : ∀ R₀ ≥ 0, ∃ C_u ≥ 0, ∃ L_t ≥ 0, ∀ n,
      (∀ k ≤ N n, ∀ i : ℤ, |gridX (ρ n) i| ≤ R₀ + 2 → |uSeq n k i| ≤ C_u) ∧
      (∀ k < N n, ∀ i : ℤ, |gridX (ρ n) i| ≤ R₀ + 2 → |uSeq n k i - uSeq n (k + 1) i| ≤ L_t * h n))
    (hunique : ∀ (ψ : ℕ → ℕ) (v : ℝ → ℝ → ℝ), StrictMono ψ → Continuous (Function.uncurry v) →
      (∀ K > 0, ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ x ∈ Set.Icc (-K) K, ∀ t ∈ Set.Icc 0 T,
        |interpGridValue (ρ (ψ n)) (h (ψ n)) (N (ψ n)) (uSeq (ψ n)) x t - v x t| < ε) →
      ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, v x t = u x t) :
    ∀ K > 0, ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ x ∈ Set.Icc (-K) K, ∀ t ∈ Set.Icc 0 T,
      |interpGridValue (ρ n) (h n) (N n) (uSeq n) x t - u x t| < ε ∧
      |stepGridValue (ρ n) (h n) (N n) (uSeq n) x t - u x t| < ε := by
  intro K hK ε hε
  by_contra hnot
  have hbad : ∀ M : ℕ, ∃ n ≥ M, ∃ x ∈ Set.Icc (-K) K, ∃ t ∈ Set.Icc 0 T,
      ε ≤ |interpGridValue (ρ n) (h n) (N n) (uSeq n) x t - u x t| ∨
      ε ≤ |stepGridValue (ρ n) (h n) (N n) (uSeq n) x t - u x t| := by
    intro M
    have hnot' : ¬ ∀ᶠ n in Filter.atTop, ∀ x ∈ Set.Icc (-K) K, ∀ t ∈ Set.Icc 0 T,
        |interpGridValue (ρ n) (h n) (N n) (uSeq n) x t - u x t| < ε ∧
        |stepGridValue (ρ n) (h n) (N n) (uSeq n) x t - u x t| < ε := hnot
    rw [Filter.not_eventually] at hnot'
    obtain ⟨n, hnM, hnx⟩ := (Filter.frequently_atTop.mp hnot') M
    push Not at hnx
    rcases hnx with ⟨x, hx, t, ht, hbad_x⟩
    refine ⟨n, hnM, x, hx, t, ht, ?_⟩
    by_cases h1 : ε ≤ |interpGridValue (ρ n) (h n) (N n) (uSeq n) x t - u x t|
    · exact Or.inl h1
    · exact Or.inr (hbad_x (not_le.mp h1))
  let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hbad 0)) fun _ prev ↦
    Classical.choose (hbad (prev + 1))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    (Classical.choose_spec (hbad (ψ k + 1))).1
  have hψ_bad : ∀ k, ∃ x ∈ Set.Icc (-K) K, ∃ t ∈ Set.Icc 0 T,
      ε ≤ |interpGridValue (ρ (ψ k)) (h (ψ k)) (N (ψ k)) (uSeq (ψ k)) x t - u x t| ∨
      ε ≤ |stepGridValue (ρ (ψ k)) (h (ψ k)) (N (ψ k)) (uSeq (ψ k)) x t - u x t| := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (hbad 0)).2
    | succ k => exact (Classical.choose_spec (hbad (ψ k + 1))).2
  obtain ⟨σ, v, hσ_mono, hv_cont, _, hv_unif, _⟩ :=
    exists_subseq_tendsto_interpGridValue hT hLx (fun k ↦ hρ (ψ k)) (fun k ↦ hh (ψ k))
      (fun k ↦ hNh (ψ k)) (hρ0.comp hψ_mono.tendsto_atTop) (hh0.comp hψ_mono.tendsto_atTop)
      (fun k ↦ hu_lip (ψ k)) fun R₀ hR₀ ↦ by
        obtain ⟨C_u, hCu, L_t, hLt, hbox⟩ := hu_box R₀ hR₀
        exact ⟨C_u, hCu, L_t, hLt, fun k ↦ hbox (ψ k)⟩
  have hvu : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, v x t = u x t :=
    hunique (ψ ∘ σ) v (hψ_mono.comp hσ_mono) hv_cont fun K' hK' ε' hε' ↦
      (hv_unif K' hK' ε' hε').mono fun k hk x hx t ht ↦ (hk x hx t ht).1
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hv_unif K hK ε hε)
  rcases hψ_bad (σ N₀) with ⟨x, hx, t, ht, hfail | hfail⟩
  · have h1 := (hN₀ N₀ le_rfl x hx t ht).1
    rw [hvu x t ht] at h1; linarith
  · have h2 := (hN₀ N₀ le_rfl x hx t ht).2
    rw [hvu x t ht] at h2; linarith

private lemma smoothSpatialCutoff_zero_probDensity_and_grid_mass :
    IsCompactlySupportedProbDensity (smoothSpatialCutoff 0) 1 ∧
      (∃ C_sc > 0, ContDiff ℝ 2 (smoothSpatialCutoff 0) ∧
        ∀ x : ℝ, |iteratedDeriv 2 (smoothSpatialCutoff 0) x| ≤ C_sc) ∧
      (∀ M : ℕ, 0 < M →
        (∑' i : ℤ, smoothSpatialCutoff 0 (gridX ((M : ℝ)⁻¹) i) * (M : ℝ)⁻¹) = 1) := by
  let f : ℝ → ℝ := smoothSpatialCutoff 0
  have hf_c2 : ContDiff ℝ 2 f := contDiff_two_smoothSpatialCutoff 0
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := smoothSpatialCutoff_nonneg 0
  have hf_supp_gt : ∀ x : ℝ, 1 ≤ |x| → f x = 0 := fun x hx ↦
    smoothSpatialCutoff_of_add_one_le_abs (B := 0) (by linarith)
  have hf_supp_Icc : Function.support f ⊆ Set.Icc (-1 : ℝ) 1 := fun x hx ↦
    abs_le.mp (le_of_not_gt fun hgt ↦ hx (hf_supp_gt x hgt.le))
  have hf_supp_Ioc : Function.support f ⊆ Set.Ioc (-1 : ℝ) 1 := fun x hx ↦ by
    have hlt : |x| < 1 := not_le.mp fun hle ↦ hx (hf_supp_gt x hle)
    exact ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩
  have hf_int : MeasureTheory.Integrable f :=
    hf_c2.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hf_supp_Icc)
  have hf_mass : ∫ x : ℝ, f x = 1 := by
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hf_supp_Ioc,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hf_c2.continuous.intervalIntegrable (-1) 0) (hf_c2.continuous.intervalIntegrable 0 1)]
    have hshift : (∫ x in (-1 : ℝ)..0, f x) = ∫ x in (0 : ℝ)..1, f (x - 1) := by
      rw [intervalIntegral.integral_comp_sub_right f 1]; norm_num
    have hf_sub_cont : Continuous (fun x : ℝ ↦ f (x - 1)) :=
      hf_c2.continuous.comp (continuous_id'.sub continuous_const)
    rw [hshift, ← intervalIntegral.integral_add
      (hf_sub_cont.intervalIntegrable 0 1) (hf_c2.continuous.intervalIntegrable 0 1),
      intervalIntegral.integral_congr (fun x hx ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hx
        exact smoothSpatialCutoff_zero_add_sub_one hx.1 hx.2 :
          Set.EqOn (fun x ↦ f (x - 1) + f x) (fun _ ↦ 1) (Set.uIcc 0 1))]
    norm_num
  have hprob : IsCompactlySupportedProbDensity f 1 :=
    ⟨zero_lt_one, hf_nn, hf_supp_Icc, hf_int, hf_mass⟩
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-1 : ℝ) 1)
    (hf_c2.continuous_iteratedDeriv 2 le_rfl).continuousOn
  have hd2_bd : ∀ x : ℝ, |iteratedDeriv 2 f x| ≤ max M₂ 1 := fun x ↦ by
    by_cases hx : |x| ≤ 1
    · exact (Real.norm_eq_abs _ ▸ hM₂ x (abs_le.mp hx)).trans (le_max_left M₂ 1)
    · have hU : IsOpen {y : ℝ | 1 < |y|} := isOpen_lt continuous_const continuous_abs
      have hd1 : ∀ y : ℝ, 1 < |y| → deriv f y = 0 := fun y hy ↦ by
        have hev1 : f =ᶠ[nhds y] fun _ : ℝ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ hf_supp_gt z hz.le
        rw [Filter.EventuallyEq.deriv_eq hev1, deriv_const']
      have hev2 : deriv f =ᶠ[nhds x] fun _ : ℝ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hU.mem_nhds (not_le.mp hx)) hd1
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
        Filter.EventuallyEq.deriv_eq hev2, deriv_const', abs_zero]
      exact zero_le_one.trans (le_max_right M₂ 1)
  refine ⟨hprob, ⟨max M₂ 1, lt_of_lt_of_le zero_lt_one (le_max_right M₂ 1), hf_c2, hd2_bd⟩,
    fun M hM ↦ ?_⟩
  let ρ : ℝ := (M : ℝ)⁻¹
  have hρ : 0 < ρ := inv_pos.mpr (Nat.cast_pos.mpr hM)
  have hzero_out : ∀ i : ℤ, i ∉ Finset.Ico (-(M : ℤ)) (M : ℤ) → f (gridX ρ i) * ρ = 0 := by
    intro i hi
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hi
    have hge1 : 1 ≤ |gridX ρ i| := by
      rw [gridX_apply, abs_mul, abs_of_pos hρ]
      rcases hi with hlt | hge
      · have hle : (M : ℤ) ≤ |i| := by rw [abs_of_neg (by omega)]; omega
        have : (M : ℝ) ≤ |(i : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hle
        calc (1 : ℝ) = (M : ℝ) * ρ := (mul_inv_cancel₀ (Nat.cast_pos.mpr hM).ne').symm
          _ ≤ |(i : ℝ)| * ρ := mul_le_mul_of_nonneg_right this hρ.le
      · have hle : (M : ℤ) ≤ |i| := by rw [abs_of_nonneg (by omega)]; omega
        have : (M : ℝ) ≤ |(i : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hle
        calc (1 : ℝ) = (M : ℝ) * ρ := (mul_inv_cancel₀ (Nat.cast_pos.mpr hM).ne').symm
          _ ≤ |(i : ℝ)| * ρ := mul_le_mul_of_nonneg_right this hρ.le
    rw [hf_supp_gt _ hge1, zero_mul]
  rw [tsum_eq_sum hzero_out, ← Finset.sum_mul,
    show Finset.Ico (-(M : ℤ)) (M : ℤ) = Finset.Ico (-(M : ℤ)) 0 ∪ Finset.Ico 0 (M : ℤ) from
      (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ 0 _)]
  have hpos_sum : ∑ i ∈ Finset.Ico 0 (M : ℤ), f (gridX ρ i) =
      ∑ r ∈ Finset.range M, f ((r : ℝ) * ρ) := by
    symm
    refine Finset.sum_bij (fun r _ ↦ (r : ℤ))
      (fun r hr ↦ Finset.mem_Ico.mpr
        ⟨Int.natCast_nonneg r, Int.ofNat_lt.mpr (Finset.mem_range.mp hr)⟩)
      (fun _ _ _ _ h ↦ Int.ofNat.inj h)
      (fun i hi ↦ ⟨i.toNat, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega),
        by have := Finset.mem_Ico.mp hi; omega⟩)
      (fun r _ ↦ by simp [gridX_apply])
  have hneg_sum : ∑ i ∈ Finset.Ico (-(M : ℤ)) 0, f (gridX ρ i) =
      ∑ r ∈ Finset.range M, f ((r : ℝ) * ρ - 1) := by
    symm
    refine Finset.sum_bij (fun r _ ↦ (r : ℤ) - (M : ℤ))
      (fun r hr ↦ Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hr; omega))
      (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ ⟨(i + (M : ℤ)).toNat,
        Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega),
        by have := Finset.mem_Ico.mp hi; omega⟩)
      (fun r _ ↦ by
        rw [gridX_apply, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_mul,
          mul_inv_cancel₀ (Nat.cast_pos.mpr hM).ne', sub_eq_add_neg])
  rw [hneg_sum, hpos_sum, ← Finset.sum_add_distrib]
  have hpair_one : ∀ r ∈ Finset.range M, f ((r : ℝ) * ρ - 1) + f ((r : ℝ) * ρ) = 1 := fun r hr ↦ by
    have hr0 : 0 ≤ (r : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg r) hρ.le
    have hr1 : (r : ℝ) * ρ ≤ 1 := by
      calc (r : ℝ) * ρ ≤ (M : ℝ) * ρ :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hr).le) hρ.le
        _ = 1 := mul_inv_cancel₀ (Nat.cast_pos.mpr hM).ne'
    exact smoothSpatialCutoff_zero_add_sub_one hr0 hr1
  rw [Finset.sum_congr rfl hpair_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    mul_inv_cancel₀ (Nat.cast_pos.mpr hM).ne']

/-- **Remark 7.8 (Standing-Assumption Whole-Sequence Convergence under Limit Uniqueness)**:
under the hypotheses of `prop_convergence`, if any two continuous compact-uniform subsequential
limits of `interpGridValue (ρ n) (h n) (N n) (uSeq n)` agree on `ℝ × [0, T]`, then there is a
continuous Minty weak solution `(R₀, μ₀, u₀, ϖ₀)` with `μ₀ Set.univ = ENNReal.ofReal T` to which
the entire sequences `interpGridValue` and `stepGridValue` converge uniformly on every compact box
`[-K, K] × [0, T]`. -/
theorem remark_whole_sequence_uniform_convergence_of_unique_limit {l₀ V uBar mBar Q : ℝ → ℝ}
    {H : ℝ → ℝ → ℝ} {κ C_data RBar T C₀ : ℝ} {Lv Lu : NNReal} {ρ h : ℕ → ℝ} {N : ℕ → ℕ}
    {mSeq uSeq αSeq : ℕ → ℕ → ℤ → ℝ} {ϖSeq : ℕ → ℕ → ℝ}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hBdd2 : HasBoundedSecondDerivatives V uBar mBar C_data)
    (hData : HasLipschitzConvexData V uBar Lv Lu) (hQ : IsC1SupplyOn Q T)
    (hmBar : IsCompactlySupportedProbDensity mBar RBar) (hC₀ : 0 ≤ C₀)
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T)
    (hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0)) (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    (hratio : Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0))
    (hCFL : ∀ n, ρ n / h n ≤ C₀)
    (hmBar_mass : ∀ n, (∑' i : ℤ, mBar (gridX (ρ n) i) * ρ n) = 1)
    (hsol : ∀ n, IsDiscreteMFGSolution H l₀ V uBar mBar Q T
      (ρ n) (h n) (N n) (mSeq n) (uSeq n) (αSeq n) (ϖSeq n))
    (hunique : ∀ (ψ₁ ψ₂ : ℕ → ℕ) (u₁ u₂ : ℝ → ℝ → ℝ),
      StrictMono ψ₁ → StrictMono ψ₂ → Continuous (Function.uncurry u₁) →
      Continuous (Function.uncurry u₂) →
      (∀ K > 0, ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ x ∈ Set.Icc (-K) K, ∀ t ∈ Set.Icc 0 T,
        |interpGridValue (ρ (ψ₁ n)) (h (ψ₁ n)) (N (ψ₁ n)) (uSeq (ψ₁ n)) x t - u₁ x t| < ε) →
      (∀ K > 0, ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ x ∈ Set.Icc (-K) K, ∀ t ∈ Set.Icc 0 T,
        |interpGridValue (ρ (ψ₂ n)) (h (ψ₂ n)) (N (ψ₂ n)) (uSeq (ψ₂ n)) x t - u₂ x t| < ε) →
      ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, u₁ x t = u₂ x t) :
    ∃ (R₀ : ℝ) (μ₀ : Measure (ℝ × ℝ)) (u₀ : ℝ → ℝ → ℝ) (ϖ₀ : ℝ → ℝ),
      0 < R₀ ∧ μ₀ Set.univ = ENNReal.ofReal T ∧ Continuous (Function.uncurry u₀) ∧
      IsContinuousWeakMFGSolution H Q mBar uBar T R₀ μ₀ u₀ ϖ₀ ∧
      (∀ K > 0, ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ x ∈ Set.Icc (-K) K, ∀ t ∈ Set.Icc 0 T,
        |interpGridValue (ρ n) (h n) (N n) (uSeq n) x t - u₀ x t| < ε ∧
        |stepGridValue (ρ n) (h n) (N n) (uSeq n) x t - u₀ x t| < ε) := by
  obtain ⟨φ, R₀, _, μ₀, u₀, ϖ₀, hR₀_pos, _, hφ_mono, _, _, hμ₀_univ, hu₀_cont, _, _, _, hu₀_unif,
      _, hw₀⟩ :=
    prop_convergence hLeg hBdd2 hData hQ hmBar hC₀ hρ hh hNh hρ0 hh0 hratio hCFL hmBar_mass hsol
  obtain ⟨_, L_x, _, _, _, hLx, _, _, _, _, _, hu_lip, hu_box⟩ :=
    discreteMFG_uniform_estimates (cSeq := fun _ ↦ 1) hLeg hData hQ hmBar hC₀ hρ hh hNh hCFL
      (fun _ ↦ zero_lt_one) (fun n ↦ by simpa only [one_mul] using hmBar_mass n)
      (fun n ↦ by simpa only [one_mul] using hsol n)
  refine ⟨R₀, μ₀, u₀, ϖ₀, hR₀_pos, hμ₀_univ, hu₀_cont, hw₀, ?_⟩
  exact remark_whole_sequence_uniform_convergence hQ.1 hLx hρ hh hNh hρ0 hh0 hu_lip hu_box
    fun ψ v hψ hv_cont hv_lim ↦
      hunique ψ φ v u₀ hψ hφ_mono hv_cont hu₀_cont hv_lim
        fun K hK ε hε ↦ (hu₀_unif K hK ε hε).mono fun n hn x hx t ht ↦ (hn x hx t ht).1

/-- Joint non-vacuity witness for `prop_convergence` and
`remark_whole_sequence_uniform_convergence_of_unique_limit`: on non-constant `mBar`, non-constant
`uBar x = x`, nonzero `Q ≡ -1`, `V ≡ 0`, and `l₀ = quadCost` on meshes `ρ n = h n = (n + 1)⁻¹`,
all standing hypotheses, CFL, discrete quadrature mass, `IsDiscreteMFGSolution`, and
subsequential limit uniqueness hold jointly with limit `u₀ x t = x - (1 - t) / 2`. -/
theorem exists_whole_sequence_uniform_convergence_witness :
    ∃ (l₀ V uBar mBar Q : ℝ → ℝ) (H : ℝ → ℝ → ℝ) (κ C_data RBar T C₀ : ℝ) (Lv Lu : NNReal)
      (ρ h : ℕ → ℝ) (N : ℕ → ℕ) (mSeq uSeq αSeq : ℕ → ℕ → ℤ → ℝ) (ϖSeq : ℕ → ℕ → ℝ),
      mBar 0 ≠ mBar 1 ∧ uBar 0 ≠ uBar 1 ∧
      IsLegendreMFGHamiltonian l₀ V H κ ∧ HasBoundedSecondDerivatives V uBar mBar C_data ∧
      HasLipschitzConvexData V uBar Lv Lu ∧ IsC1SupplyOn Q T ∧
      IsCompactlySupportedProbDensity mBar RBar ∧ 0 ≤ C₀ ∧
      (∀ n, 0 < ρ n) ∧ (∀ n, 0 < h n) ∧ (∀ n, (N n : ℝ) * h n = T) ∧
      Filter.Tendsto ρ Filter.atTop (nhds 0) ∧ Filter.Tendsto h Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0) ∧
      (∀ n, ρ n / h n ≤ C₀) ∧
      (∀ n, (∑' i : ℤ, mBar (gridX (ρ n) i) * ρ n) = 1) ∧
      (∀ n, IsDiscreteMFGSolution H l₀ V uBar mBar Q T
        (ρ n) (h n) (N n) (mSeq n) (uSeq n) (αSeq n) (ϖSeq n)) ∧
      (∀ (ψ₁ ψ₂ : ℕ → ℕ) (u₁ u₂ : ℝ → ℝ → ℝ),
        StrictMono ψ₁ → StrictMono ψ₂ → Continuous (Function.uncurry u₁) →
        Continuous (Function.uncurry u₂) →
        (∀ K > 0, ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ x ∈ Set.Icc (-K) K, ∀ t ∈ Set.Icc 0 T,
          |interpGridValue (ρ (ψ₁ n)) (h (ψ₁ n)) (N (ψ₁ n)) (uSeq (ψ₁ n)) x t - u₁ x t| < ε) →
        (∀ K > 0, ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ x ∈ Set.Icc (-K) K, ∀ t ∈ Set.Icc 0 T,
          |interpGridValue (ρ (ψ₂ n)) (h (ψ₂ n)) (N (ψ₂ n)) (uSeq (ψ₂ n)) x t - u₂ x t| < ε) →
        ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, u₁ x t = u₂ x t) := by
  let l₀ := quadCost
  let V : ℝ → ℝ := fun _ ↦ 0
  let uBar : ℝ → ℝ := fun x ↦ x
  let mBar := smoothSpatialCutoff 0
  let Q : ℝ → ℝ := fun _ ↦ -1
  let H := legendreHamiltonian l₀ V
  obtain ⟨hmBar_prob, ⟨M₂, hM₂_pos, hmBar_c2, hmBar_d2⟩, hgrid_mass⟩ :=
    smoothSpatialCutoff_zero_probDensity_and_grid_mass
  have hmBar_nc : mBar 0 ≠ mBar 1 := by
    dsimp only [mBar]
    rw [smoothSpatialCutoff_of_abs_le (B := 0) (by norm_num),
      smoothSpatialCutoff_of_add_one_le_abs (B := 0) (by norm_num)]
    norm_num
  have huBar_nc : uBar 0 ≠ uBar 1 := by norm_num [uBar]
  have hLeg : IsLegendreMFGHamiltonian l₀ V H 1 :=
    ⟨isUniformlyConvexCost_quadCost, ⟨0, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩, fun _ _ ↦ rfl⟩
  have hBdd2 : HasBoundedSecondDerivatives V uBar mBar (max M₂ 1) := by
    refine ⟨contDiff_const, contDiff_id, hmBar_c2, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun x ↦ ?_⟩
    have hv1 : deriv V x = 0 := by simp [V]
    have hv2 : iteratedDeriv 2 V x = 0 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]; simp [V]
    have hu1 : deriv uBar x = 1 := by simp [uBar]
    have hu2 : iteratedDeriv 2 uBar x = 0 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]; simp [uBar]
    refine ⟨?_, ?_, ?_, ?_, (hmBar_d2 x).trans (le_max_left _ _)⟩
    · rw [hv1, abs_zero]; positivity
    · rw [hv2, abs_zero]; positivity
    · rw [hu1, abs_one]; exact le_max_right M₂ 1
    · rw [hu2, abs_zero]; positivity
  have hData : HasLipschitzConvexData V uBar 0 1 :=
    ⟨LipschitzWith.const' 0, convexOn_const 0 convex_univ, LipschitzWith.id,
      convexOn_id convex_univ⟩
  have hQ : IsC1SupplyOn Q 1 := ⟨zero_lt_one, contDiffOn_const⟩
  let N : ℕ → ℕ := fun n ↦ n + 1
  let h : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹
  let ρ : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹
  have hN_pos : ∀ n, 0 < N n := fun n ↦ Nat.succ_pos n
  have hh : ∀ n, 0 < h n := fun n ↦ inv_pos.mpr (by positivity)
  have hρ : ∀ n, 0 < ρ n := fun n ↦ inv_pos.mpr (by positivity)
  have hNh : ∀ n, (N n : ℝ) * h n = 1 := fun n ↦
    mul_inv_cancel₀ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)
  have hh0 : Filter.Tendsto h Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  have hratio : Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0) :=
    hh0.congr fun n ↦ by dsimp only [ρ, h]; rw [sq, mul_div_cancel_right₀ _ (hh n).ne']
  have hCFL : ∀ n, ρ n / h n ≤ 1 := fun n ↦ (div_self (hh n).ne').le
  have hmBar_mass : ∀ n, (∑' i : ℤ, mBar (gridX (ρ n) i) * ρ n) = 1 := fun n ↦
    hgrid_mass (n + 1) (Nat.succ_pos n)
  have hmBar_sum : ∀ n, Summable (fun i : ℤ ↦ mBar (gridX (ρ n) i)) := fun n ↦ by
    refine summable_of_ne_finset_zero
      (s := Finset.Icc (-(Nat.ceil (1 / ρ n) : ℤ)) (Nat.ceil (1 / ρ n) : ℤ)) fun i hi ↦ ?_
    have hi_gt : (Nat.ceil (1 / ρ n) : ℤ) < |i| :=
      not_le.mp fun hle ↦ hi (Finset.mem_Icc.mpr (abs_le.mp hle))
    have hj1 : (Nat.ceil (1 / ρ n) : ℝ) + 1 ≤ |(i : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast (by omega : (Nat.ceil (1 / ρ n) : ℤ) + 1 ≤ |i|)
    have hgt : 1 < |gridX (ρ n) i| := by
      rw [gridX_apply, abs_mul, abs_of_pos (hρ n)]
      nlinarith [(div_le_iff₀ (hρ n)).mp (Nat.le_ceil (1 / ρ n))]
    exact hmBar_prob.eq_zero_of_abs_gt hgt
  let mSeq : ℕ → ℕ → ℤ → ℝ := fun n k i ↦ mBar (gridX (ρ n) (i + (k : ℤ)))
  let uSeq : ℕ → ℕ → ℤ → ℝ := fun n k i ↦ gridX (ρ n) i - ((N n - k : ℕ) : ℝ) * h n / 2
  let αSeq : ℕ → ℕ → ℤ → ℝ := fun _ _ _ ↦ -1
  let ϖSeq : ℕ → ℕ → ℝ := fun _ _ ↦ 0
  have hslObj : ∀ n, ∀ k < N n, ∀ i : ℤ, ∀ α : ℝ,
      slObjective l₀ V (ρ n) (h n) (ϖSeq n k) (uSeq n (k + 1)) i α =
        uSeq n k i + h n * ((α + 1) ^ 2 / 2) := fun n k hk i α ↦ by
    have huNext_eq : uSeq n (k + 1) =
        fun j ↦ 1 * gridX (ρ n) j + (-(((N n - (k + 1) : ℕ) : ℝ) * h n / 2)) :=
      funext fun j ↦ by dsimp only [uSeq]; ring
    rw [slObjective_apply, huNext_eq, p1Interp_affine (hρ n), charFoot_apply]
    have hN_sub : ((N n - k : ℕ) : ℝ) = ((N n - (k + 1) : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : N n - k = N n - (k + 1) + 1)
    dsimp only [l₀, V, ϖSeq, uSeq]
    simp only [quadCost_apply, zero_mul, add_zero, hN_sub]; ring
  have hsol : ∀ n, IsDiscreteMFGSolution H l₀ V uBar mBar Q 1
      (ρ n) (h n) (N n) (mSeq n) (uSeq n) (αSeq n) (ϖSeq n) := fun n ↦ by
    refine ⟨hρ n, hh n, hN_pos n, hNh n, fun i ↦ by simp [uSeq, uBar],
      fun k hk i ↦ ?_, fun k hk i ↦ ?_, fun i ↦ by simp [mSeq], fun k _ i ↦ ?_, fun k _ ↦ ?_⟩
    · rw [slStepOp_apply]; symm; apply IsLeast.csInf_eq; refine ⟨⟨-1, ?_⟩, ?_⟩
      · rw [hslObj n k hk i (-1)]; norm_num
      · rintro _ ⟨α, rfl⟩; rw [hslObj n k hk i α]
        exact le_add_of_nonneg_right (mul_nonneg (hh n).le (div_nonneg (sq_nonneg _) zero_le_two))
    · dsimp only [αSeq]; intro β
      rw [hslObj n k hk i (-1), hslObj n k hk i β]
      norm_num; exact mul_nonneg (hh n).le (div_nonneg (sq_nonneg _) zero_le_two)
    · have hterm : ∀ j : ℤ, p1Basis (ρ n) i (charFoot (ρ n) (h n) j (αSeq n k j)) *
          mSeq n k j = if j = i + 1 then mSeq n k (i + 1) else 0 := fun j ↦ by
        have hcf : charFoot (ρ n) (h n) j (αSeq n k j) = gridX (ρ n) (j - 1) := by
          dsimp only [αSeq]
          rw [charFoot_apply, gridX_apply, gridX_apply, Int.cast_sub, Int.cast_one,
            show h n = ρ n from rfl]
          ring
        rw [hcf, p1Basis_gridX (hρ n)]
        by_cases hj : j = i + 1
        · subst hj; simp
        · have hne : i ≠ j - 1 := by omega
          simp [hj, hne]
      refine ⟨summable_of_ne_finset_zero (s := {i + 1}) fun j hj ↦ ?_, ?_⟩
      · rw [hterm j, ite_eq_right_iff]; exact fun h0 ↦ (Finset.mem_singleton.not.mp hj h0).elim
      · rw [slTransportStep_apply]; simp_rw [hterm, tsum_ite_eq]
        dsimp only [mSeq]; congr 2; omega
    · rw [isPriceUpdateStep_self_iff hLeg]
      have hm_sum : Summable (fun i : ℤ ↦ mSeq n k i * ρ n) :=
        (Equiv.addRight (k : ℤ)).summable_iff.mpr ((hmBar_sum n).mul_right (ρ n))
      have hm_mass : (∑' i : ℤ, mSeq n k i * ρ n) = 1 :=
        ((Equiv.addRight (k : ℤ)).tsum_eq fun i : ℤ ↦ mBar (gridX (ρ n) i) * ρ n).trans
          (hmBar_mass n)
      have hfun : (fun i : ℤ ↦ αSeq n k i * mSeq n k i * ρ n) =
          fun i : ℤ ↦ -(mSeq n k i * ρ n) := funext fun i ↦ by dsimp only [αSeq]; ring
      rw [hfun]
      exact ⟨hm_sum.neg, by dsimp only [Q]; rw [tsum_neg, hm_mass]⟩
  have hinterp_eq : ∀ n, ∀ x : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      interpGridValue (ρ n) (h n) (N n) (uSeq n) x t = x - (1 - t) / 2 := fun n x t ht ↦ by
    have hp1 : ∀ k ≤ N n, p1Interp (ρ n) (uSeq n k) x =
        x - ((N n - k : ℕ) : ℝ) * h n / 2 := fun k _ ↦ by
      have hu_eq : uSeq n k =
          fun j ↦ 1 * gridX (ρ n) j + (-(((N n - k : ℕ) : ℝ) * h n / 2)) :=
        funext fun j ↦ by dsimp only [uSeq]; ring
      rw [hu_eq, p1Interp_affine (hρ n)]; ring
    rw [interpGridValue_def]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [ite_eq_left_iff.mpr (fun hneg ↦ absurd le_rfl hneg),
        hp1 0 (Nat.zero_le _), Nat.sub_zero, hNh n]; ring
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
    · rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr ht_pos)),
        ite_eq_left_iff.mpr (fun hneg ↦ absurd (hNh n).le hneg),
        hp1 (N n) le_rfl, Nat.sub_self]; norm_num
    rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr ht_pos)),
      ite_eq_right_iff.mpr (fun hle ↦ absurd ((hNh n).symm.trans_le hle) (not_le.mpr ht_lt1))]
    dsimp only
    set k := Nat.floor (t / h n)
    have hk_lt : k < N n := by
      rw [Nat.floor_lt (div_nonneg ht_pos.le (hh n).le), div_lt_iff₀ (hh n), hNh n]; exact ht_lt1
    have hN_sub : ((N n - k : ℕ) : ℝ) = ((N n - (k + 1) : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : N n - k = N n - (k + 1) + 1)
    have hk_sum : ((N n - (k + 1) : ℕ) : ℝ) + (k : ℝ) + 1 = (N n : ℝ) := by
      exact_mod_cast (by omega : N n - (k + 1) + k + 1 = N n)
    have hN_split : (((N n - (k + 1) : ℕ) : ℝ) + 1) * h n + (k : ℝ) * h n = 1 := by
      calc (((N n - (k + 1) : ℕ) : ℝ) + 1) * h n + (k : ℝ) * h n
          = (((N n - (k + 1) : ℕ) : ℝ) + (k : ℝ) + 1) * h n := by ring
        _ = (N n : ℝ) * h n := by rw [hk_sum]
        _ = 1 := hNh n
    rw [hp1 k hk_lt.le, hp1 (k + 1) (Nat.succ_le_of_lt hk_lt), hN_sub]
    have hh_ne := (hh n).ne'
    field_simp; nlinarith [hN_split]
  have hlimit_eq : ∀ (ψ : ℕ → ℕ) (v : ℝ → ℝ → ℝ),
      (∀ K > 0, ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ x ∈ Set.Icc (-K) K, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |interpGridValue (ρ (ψ n)) (h (ψ n)) (N (ψ n)) (uSeq (ψ n)) x t - v x t| < ε) →
      ∀ x : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, v x t = x - (1 - t) / 2 := by
    intro ψ v hv x t ht
    refine eq_of_abs_sub_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (abs_nonneg _))
    let K : ℝ := |x| + 1
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hv K (by positivity) ε hε)
    have h1 := hM M le_rfl x (abs_le.mp (by dsimp [K]; linarith [abs_nonneg x])) t ht
    rw [hinterp_eq (ψ M) x t ht, abs_sub_comm] at h1
    linarith
  refine ⟨l₀, V, uBar, mBar, Q, H, 1, max M₂ 1, 1, 1, 1, 0, 1, ρ, h, N, mSeq, uSeq, αSeq, ϖSeq,
    hmBar_nc, huBar_nc, hLeg, hBdd2, hData, hQ, hmBar_prob, zero_le_one, hρ, hh, hNh, hh0, hh0,
    hratio, hCFL, hmBar_mass, hsol, fun ψ₁ ψ₂ u₁ u₂ _ _ _ _ hu₁ hu₂ x t ht ↦ ?_⟩
  rw [hlimit_eq ψ₁ u₁ hu₁ x t ht, hlimit_eq ψ₂ u₂ hu₂ x t ht]

/-! ### Proposition 7.7 Errata Counterexamples (`README.md#formalization-notes` §7) -/

/-- **Proposition 7.7 Counterexample (1): Unconstrained boundary slice `u_{i,0}` on raw weak
solutions (`README.md#formalization-notes` §7)**: on genuine fixed data satisfying all six standing
assumptions, CFL
`ρ_n / h_n ≤ 1`, and exact discrete quadrature mass `∑_i mBar(i ρ_n) ρ_n = 1` for all `n`,
shifting `u_{i,0}` by `n` yields a sequence of `IsDiscreteWeakMFGSolution`s preserving uniform
compact support, unit mass, price bounds, and global spatial Lipschitz continuity, yet
`|uSeq n 0 0| → ∞` and no subsequence of `stepGridValue` or `interpGridValue` converges uniformly
on `[-1, 1] × [0, T]`. -/
theorem prop_convergence_weak_boundary_blowup_counterexample :
    ∃ (l₀ V uBar mBar Q : ℝ → ℝ) (H : ℝ → ℝ → ℝ) (κ θ C_H C_data RBar T : ℝ)
      (Lv Lu : NNReal) (ρ h : ℕ → ℝ) (N M_x : ℕ → ℕ)
      (mSeq uSeq : ℕ → ℕ → ℤ → ℝ) (ϖSeq : ℕ → ℕ → ℝ),
      IsLegendreMFGHamiltonian l₀ V H κ ∧ HasHamiltonianDerivBounds H θ C_H ∧
      HasBoundedSecondDerivatives V uBar mBar C_data ∧ HasLipschitzConvexData V uBar Lv Lu ∧
      IsC1SupplyOn Q T ∧ IsCompactlySupportedProbDensity mBar RBar ∧
      (∀ n, 0 < ρ n) ∧ (∀ n, 0 < h n) ∧ (∀ n, 0 < N n) ∧ (∀ n, (N n : ℝ) * h n = T) ∧
      Filter.Tendsto ρ Filter.atTop (nhds 0) ∧ Filter.Tendsto h Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0) ∧
      (∀ n, ρ n / h n ≤ 1) ∧
      (∀ n, (∑' i : ℤ, mBar (gridX (ρ n) i) * ρ n) = 1) ∧
      (∀ n, IsDiscreteWeakMFGSolution l₀ V Q mBar uBar (ρ n) (h n) (M_x n) (N n)
        (mSeq n) (uSeq n) (ϖSeq n)) ∧
      (∃ R > 0, ∀ n, ∀ k < N n, ∀ i : ℤ, R < |gridX (ρ n) i| → mSeq n k i = 0) ∧
      (∀ n, ∀ k < N n, (∑' i : ℤ, mSeq n k i * ρ n) ≤ 1) ∧
      (∃ M_ϖ ≥ 0, ∀ n, ∀ k < N n, |ϖSeq n k| ≤ M_ϖ) ∧
      (∃ L_x ≥ 0, ∀ n, ∀ k ≤ N n, ∀ i j : ℤ,
        |uSeq n k i - uSeq n k j| ≤ L_x * |gridX (ρ n) i - gridX (ρ n) j|) ∧
      Filter.Tendsto (fun n ↦ |uSeq n 0 0|) Filter.atTop Filter.atTop ∧
      (∀ φ : ℕ → ℕ, StrictMono φ → ∀ u : ℝ → ℝ → ℝ,
        ¬ (∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc 0 T,
          |stepGridValue (ρ (φ n)) (h (φ n)) (N (φ n)) (uSeq (φ n)) x t - u x t| < ε) ∧
        ¬ (∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc 0 T,
          |interpGridValue (ρ (φ n)) (h (φ n)) (N (φ n)) (uSeq (φ n)) x t - u x t| < ε)) := by
  obtain ⟨l₀, V, uBar, _, Q, H, κ, θ, C_H, C_old, _, T, Lv, Lu,
    _, _, _, _, hLeg, hH, hBdd2_old, hData, hQ, _⟩ := exists_joint_nondegenerate_assumptions
  let mBar := smoothSpatialCutoff 0
  obtain ⟨hmBar_prob, ⟨M₂, hM₂_pos, hmBar_c2, hmBar_d2⟩, hgrid_mass⟩ :=
    smoothSpatialCutoff_zero_probDensity_and_grid_mass
  let C_sc : ℝ := max C_old M₂
  have hBdd2 : HasBoundedSecondDerivatives V uBar mBar C_sc := by
    rcases hBdd2_old with ⟨hVc2, huc2, _, _, hbd⟩
    refine ⟨hVc2, huc2, hmBar_c2, lt_of_lt_of_le hM₂_pos (le_max_right C_old M₂), fun x ↦ ?_⟩
    exact ⟨(hbd x).1.trans (le_max_left _ _), (hbd x).2.1.trans (le_max_left _ _),
      (hbd x).2.2.1.trans (le_max_left _ _), (hbd x).2.2.2.1.trans (le_max_left _ _),
      (hmBar_d2 x).trans (le_max_right _ _)⟩
  have hT : 0 < T := hQ.1
  let M_scale : ℕ := max 1 (Nat.ceil T⁻¹)
  have hM_scale_pos : 0 < M_scale := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hTM_ge_one : 1 ≤ T * (M_scale : ℝ) := by
    have h1 : T⁻¹ ≤ (M_scale : ℝ) := (Nat.le_ceil T⁻¹).trans (Nat.cast_le.mpr (le_max_right _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 hT.le
    rwa [mul_inv_cancel₀ hT.ne'] at h2
  let N : ℕ → ℕ := fun n ↦ n + 1
  let h : ℕ → ℝ := fun n ↦ T * ((n + 1 : ℕ) : ℝ)⁻¹
  let ρ : ℕ → ℝ := fun n ↦ ((M_scale * (n + 1) ^ 2 : ℕ) : ℝ)⁻¹
  have hN_pos : ∀ n, 0 < N n := fun n ↦ Nat.succ_pos n
  have hh : ∀ n, 0 < h n := fun n ↦ mul_pos hT (inv_pos.mpr (by positivity))
  have hρ : ∀ n, 0 < ρ n := fun n ↦ inv_pos.mpr (by positivity)
  have hNh : ∀ n, (N n : ℝ) * h n = T := fun n ↦ by
    dsimp only [N, h]
    rw [mul_left_comm, mul_inv_cancel₀ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0), mul_one]
  have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  have hh0 : Filter.Tendsto h Filter.atTop (nhds 0) := by
    simpa [h] using hinv.const_mul T
  have hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun n : ℕ ↦ (M_scale : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ)⁻¹) ^ 2)
        Filter.atTop (nhds 0) := by
      simpa using (hinv.pow 2).const_mul (M_scale : ℝ)⁻¹
    exact hsq.congr fun n ↦ by dsimp only [ρ]; push_cast; field_simp
  have hratio : Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0) := by
    have hcub : Filter.Tendsto (fun n : ℕ ↦
        (T⁻¹ * ((M_scale : ℝ) ^ 2)⁻¹) * (((n + 1 : ℕ) : ℝ)⁻¹) ^ 3) Filter.atTop (nhds 0) := by
      simpa using (hinv.pow 3).const_mul _
    refine hcub.congr fun n ↦ ?_
    dsimp only [h, ρ]; push_cast
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (M_scale : ℝ) ≠ 0 := by positivity
    have h3 : T ≠ 0 := hT.ne'
    field_simp
  have hCFL : ∀ n, ρ n / h n ≤ 1 := fun n ↦ by
    have heq : ρ n / h n = (T * (M_scale : ℝ) * ((n : ℝ) + 1))⁻¹ := by
      dsimp only [h, ρ]; push_cast
      have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (M_scale : ℝ) ≠ 0 := by positivity
      have h3 : T ≠ 0 := hT.ne'
      field_simp
    rw [heq]; refine inv_le_one_of_one_le₀ ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have hmBar_mass : ∀ n, (∑' i : ℤ, mBar (gridX (ρ n) i) * ρ n) = 1 := fun n ↦
    hgrid_mass (M_scale * (n + 1) ^ 2) (by positivity)
  have hmBar_sum : ∀ n, Summable (fun i : ℤ ↦ mBar (gridX (ρ n) i)) := fun n ↦ by
    refine summable_of_ne_finset_zero
      (s := Finset.Icc (-(Nat.ceil (1 / ρ n) : ℤ)) (Nat.ceil (1 / ρ n) : ℤ)) fun i hi ↦ ?_
    have hi_gt : (Nat.ceil (1 / ρ n) : ℤ) < |i| :=
      not_le.mp fun hle ↦ hi (Finset.mem_Icc.mpr (abs_le.mp hle))
    have hj1 : (Nat.ceil (1 / ρ n) : ℝ) + 1 ≤ |(i : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast (by omega : (Nat.ceil (1 / ρ n) : ℤ) + 1 ≤ |i|)
    have hgt : 1 < |gridX (ρ n) i| := by
      rw [gridX_apply, abs_mul, abs_of_pos (hρ n)]
      nlinarith [(div_le_iff₀ (hρ n)).mp (Nat.le_ceil (1 / ρ n))]
    exact hmBar_prob.eq_zero_of_abs_gt hgt
  choose mSeq uSeq αSeq ϖSeq hsol _ _ hmass using fun n ↦
    exists_isDiscreteMFGSolution (Q := Q) (T := T) hLeg hH hData (hρ n) (hh n)
      (hN_pos n) (hNh n) hmBar_prob.2.1 (hmBar_sum n) (hmBar_mass n)
  obtain ⟨M_ϖ, L_x, R_lim, M_x, hMϖ0, hLx0, hR_lim_pos, hw_sol, hmass', hm_supp, hϖ_bd, hu_lip,
    _⟩ := discreteMFG_uniform_estimates (cSeq := fun _ ↦ 1) hLeg hData hQ hmBar_prob zero_le_one
      hρ hh hNh (fun n ↦ hCFL n) (fun _ ↦ zero_lt_one)
      (fun n ↦ by simpa only [one_mul] using hmBar_mass n)
      (fun n ↦ by simpa only [one_mul] using hsol n)
  let uSeq' : ℕ → ℕ → ℤ → ℝ := fun n k i ↦ if k = 0 then uSeq n 0 i + (n : ℝ) else uSeq n k i
  have hw_sol' : ∀ n, IsDiscreteWeakMFGSolution l₀ V Q mBar uBar (ρ n) (h n) (M_x n) (N n)
      (mSeq n) (uSeq' n) (ϖSeq n) := fun n ↦ by
    have hwn := hw_sol n
    simp only [one_mul] at hwn
    refine isDiscreteWeakMFGSolution_congr_interior hwn
      (by rw [isDiscreteWeakMFGSolution_iff] at hwn; exact hwn.2.2.1)
      (by rw [isDiscreteWeakMFGSolution_iff] at hwn; exact hwn.2.2.2.1)
      (by rw [isDiscreteWeakMFGSolution_iff] at hwn; exact hwn.2.2.2.2.1)
      ⟨L_x, fun k hk i j ↦ ?_⟩ (fun _ _ _ ↦ rfl)
      (fun k hk _ i ↦ by simp [uSeq', hk.ne'])
    dsimp only [uSeq']; split_ifs
    · simpa only [add_sub_add_right_eq_sub] using hu_lip n 0 (Nat.zero_le _) i j
    · exact hu_lip n k hk i j
  have hu'_lip : ∀ n, ∀ k ≤ N n, ∀ i j : ℤ,
      |uSeq' n k i - uSeq' n k j| ≤ L_x * |gridX (ρ n) i - gridX (ρ n) j| := fun n k hk i j ↦ by
    dsimp only [uSeq']; split_ifs
    · simpa only [add_sub_add_right_eq_sub] using hu_lip n 0 (Nat.zero_le _) i j
    · exact hu_lip n k hk i j
  let cV : ℝ := hLeg.2.1.some
  let M₀ : ℝ := |deriv l₀ 0| + max M_ϖ 0 + ((Lu : ℝ) + T * (Lv : ℝ))
  let C_ub : ℝ := |uBar 0| + (Lu : ℝ) * 0 + T * (|l₀ 0| + |V 0| + (Lv : ℝ) * 0)
  let C_lb : ℝ := |uBar 0| + (Lu : ℝ) * 0 + T * (|cV| + |l₀ 0| + M₀ ^ 2 / (2 * κ))
  let C₀_val : ℝ := max C_ub C_lb
  have hu0_bd : ∀ n, |uSeq n 0 0| ≤ C₀_val := fun n ↦ by
    rw [(hsol n).u_eq_slValueGrid (Nat.zero_le _) 0]
    exact slValueGrid_abs_le_on_Icc_explicit (hNh n) hLeg.1 hData (hρ n) (hh n) hLeg.2.1
      (ϖSeq n) (hϖ_bd n) le_rfl 0 (Nat.zero_le _) 0 (by simp [gridX_apply])
  have hblowup : Filter.Tendsto (fun n ↦ |uSeq' n 0 0|) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨Nat.ceil (max B 0 + C₀_val), fun n hn ↦ ?_⟩
    have hn_ge : max B 0 + C₀_val ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    have hdiff : |(n : ℝ) + uSeq n 0 0| ≥ (n : ℝ) - |uSeq n 0 0| := by
      have htri := abs_add_le ((n : ℝ) + uSeq n 0 0) (-uSeq n 0 0)
      rw [show ((n : ℝ) + uSeq n 0 0) + -uSeq n 0 0 = (n : ℝ) by ring,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), abs_neg] at htri
      linarith
    dsimp only [uSeq']; simp only [ite_true]
    rw [add_comm (uSeq n 0 0) (n : ℝ)]
    linarith [hu0_bd n, le_max_left B 0]
  have hstep_at0 : ∀ n, stepGridValue (ρ n) (h n) (N n) (uSeq' n) 0 0 = uSeq' n 0 0 := fun n ↦ by
    rw [stepGridValue_apply,
      ite_eq_left_iff.mpr fun hneg ↦ absurd ⟨le_rfl, (hNh n).symm ▸ hT⟩ hneg]
    simp
  have hinterp_at0 : ∀ n, interpGridValue (ρ n) (h n) (N n) (uSeq' n) 0 0 = uSeq' n 0 0 :=
    fun n ↦ by
      rw [interpGridValue_def, ite_eq_left_iff.mpr fun hneg ↦ absurd le_rfl hneg,
        ← gridX_zero (ρ n), p1Interp_gridX (hρ n)]
  refine ⟨l₀, V, uBar, mBar, Q, H, κ, θ, C_H, C_sc, 1, T, Lv, Lu, ρ, h, N, M_x, mSeq, uSeq',
    ϖSeq, hLeg, hH, hBdd2, hData, hQ, hmBar_prob, hρ, hh, hN_pos, hNh, hρ0, hh0, hratio, hCFL,
    hmBar_mass, hw_sol', ⟨R_lim, hR_lim_pos, hm_supp⟩,
    fun n k hk ↦ (hmass' n k hk.le).2.le, ⟨M_ϖ, hMϖ0, hϖ_bd⟩, ⟨L_x, hLx0, hu'_lip⟩, hblowup, ?_⟩
  intro φ hφ u
  refine ⟨fun hconv ↦ ?_, fun hconv ↦ ?_⟩
  · obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hconv 1 zero_lt_one)
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
      ((hblowup.comp hφ.tendsto_atTop).eventually_ge_atTop (|u 0 0| + 2))
    let m := max N₁ N₂
    have h1 := hN₁ m (le_max_left _ _) 0 ⟨by norm_num, by norm_num⟩ 0 ⟨le_rfl, hT.le⟩
    have h2 := hN₂ m (le_max_right _ _)
    dsimp only [Function.comp_apply] at h2
    rw [hstep_at0 (φ m)] at h1
    linarith [abs_sub_abs_le_abs_sub (uSeq' (φ m) 0 0) (u 0 0)]
  · obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hconv 1 zero_lt_one)
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
      ((hblowup.comp hφ.tendsto_atTop).eventually_ge_atTop (|u 0 0| + 2))
    let m := max N₁ N₂
    have h1 := hN₁ m (le_max_left _ _) 0 ⟨by norm_num, by norm_num⟩ 0 ⟨le_rfl, hT.le⟩
    have h2 := hN₂ m (le_max_right _ _)
    dsimp only [Function.comp_apply] at h2
    rw [hinterp_at0 (φ m)] at h1
    linarith [abs_sub_abs_le_abs_sub (uSeq' (φ m) 0 0) (u 0 0)]

private lemma slDensityGrid_nonneg_of_nonneg {mBar : ℝ → ℝ} {ρ h : ℝ} (α : ℕ → ℤ → ℝ)
    (hmBar_nn : ∀ x : ℝ, 0 ≤ mBar x) (k : ℕ) (i : ℤ) :
    0 ≤ slDensityGrid mBar ρ h α k i := by
  induction k generalizing i with
  | zero => rw [slDensityGrid_zero]; exact hmBar_nn _
  | succ k ih =>
      rw [slDensityGrid_succ, slTransportStep_apply]
      exact tsum_nonneg fun j ↦ mul_nonneg (p1Basis_nonneg _ _ _) (ih j)

/-- **Proposition 7.7 Counterexample (2): Missing CFL condition `ρ_n / h_n ≤ C₀`
(`README.md#formalization-notes` §7)**:
the mesh sequence `ρ_n = (n + 1)^{-2}`, `h_n = (n + 1)^{-3}`, `N_n = (n + 1)^3` (`T = 1`)
satisfies `ρ_n → 0`, `h_n → 0`, `N_n h_n = 1`, and `ρ_n^2 / h_n = (n + 1)^{-1} → 0`, yet
`ρ_n / h_n = n + 1 → ∞`, so Lemma 5.5's CFL condition fails and even under constant bounded
control `α ≡ 1` on `mBar = bumpDensity` the forward density support escapes every `[-R, R]`. -/
theorem prop_convergence_cfl_counterexample :
    let ρ : ℕ → ℝ := fun n ↦ (((n + 1) ^ 2 : ℕ) : ℝ)⁻¹
    let h : ℕ → ℝ := fun n ↦ (((n + 1) ^ 3 : ℕ) : ℝ)⁻¹
    let N : ℕ → ℕ := fun n ↦ (n + 1) ^ 3
    (∀ n, 0 < ρ n) ∧ (∀ n, 0 < h n) ∧ (∀ n, 0 < N n) ∧ (∀ n, (N n : ℝ) * h n = 1) ∧
      Filter.Tendsto ρ Filter.atTop (nhds 0) ∧ Filter.Tendsto h Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n ↦ ρ n / h n) Filter.atTop Filter.atTop ∧
      (∀ R : ℝ, ∃ n : ℕ, ∃ i : ℤ,
        R < |gridX (ρ n) i| ∧ 0 < slDensityGrid bumpDensity (ρ n) (h n) (fun _ _ ↦ 1) (N n) i) := by
  intro ρ h N
  have hρ : ∀ n, 0 < ρ n := fun n ↦ inv_pos.mpr (by positivity)
  have hh : ∀ n, 0 < h n := fun n ↦ inv_pos.mpr (by positivity)
  have hN : ∀ n, 0 < N n := fun n ↦ by dsimp only [N]; positivity
  have hNh : ∀ n, (N n : ℝ) * h n = 1 := fun n ↦
    mul_inv_cancel₀ (by positivity : (((n + 1) ^ 3 : ℕ) : ℝ) ≠ 0)
  have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  have hinv2 : Filter.Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹) ^ 2) Filter.atTop (nhds 0) := by
    simpa using hinv.pow 2
  have hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0) :=
    hinv2.congr fun n ↦ by dsimp only [ρ]; push_cast; field_simp
  have hinv3 : Filter.Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹) ^ 3) Filter.atTop (nhds 0) := by
    simpa using hinv.pow 3
  have hh0 : Filter.Tendsto h Filter.atTop (nhds 0) :=
    hinv3.congr fun n ↦ by dsimp only [h]; push_cast; field_simp
  have hratio0 : Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0) :=
    hinv.congr fun n ↦ by
      dsimp only [ρ, h]; push_cast
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
  have hcfl_inf : Filter.Tendsto (fun n ↦ ρ n / h n) Filter.atTop Filter.atTop := by
    have heq : (fun n ↦ ρ n / h n) = fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) := funext fun n ↦ by
      dsimp only [ρ, h]; push_cast
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    rw [heq]; exact tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
  refine ⟨hρ, hh, hN, hNh, hρ0, hh0, hratio0, hcfl_inf, fun R ↦ ?_⟩
  let n : ℕ := max 1 (Nat.ceil R + 1)
  have hn1 : 1 ≤ n := le_max_left 1 _
  have hh_lt_ρ : h n < ρ n := by
    dsimp only [ρ, h]
    exact inv_strictAnti₀ (by positivity)
      (by exact_mod_cast (by nlinarith : (n + 1) ^ 2 < (n + 1) ^ 3))
  have hp_pos : ∀ k : ℕ, 0 < slDensityGrid bumpDensity (ρ n) (h n) (fun _ _ ↦ 1) k (k : ℤ) := by
    intro k
    induction k with
    | zero =>
        change 0 < slDensityGrid bumpDensity (ρ n) (h n) (fun _ _ ↦ 1) 0 (0 : ℤ)
        rw [slDensityGrid_zero, gridX_zero, bumpDensity_apply]; norm_num
    | succ k ih =>
        rw [slDensityGrid_succ, slTransportStep_apply]
        have hfin : Summable (fun j : ℤ ↦
            p1Basis (ρ n) (↑(k + 1)) (charFoot (ρ n) (h n) j 1) *
              slDensityGrid bumpDensity (ρ n) (h n) (fun _ _ ↦ 1) k j) := by
          refine summable_of_ne_finset_zero
            (s := Finset.Icc ((k : ℤ) - 2) ((k : ℤ) + 3)) fun j hj ↦ ?_
          rw [Finset.mem_Icc, not_and_or, not_le] at hj
          have hdist : ρ n ≤ |charFoot (ρ n) (h n) j 1 - gridX (ρ n) (↑(k + 1))| := by
            rw [charFoot_apply, mul_one, gridX_apply, gridX_apply]
            have hdiff : (j : ℝ) * ρ n + h n - ((↑(k + 1) : ℤ) : ℝ) * ρ n =
                ((j : ℝ) - (k : ℝ) - 1) * ρ n + h n := by push_cast; ring
            rw [hdiff]
            rcases hj with hlo | hhi
            · have : (j : ℝ) - (k : ℝ) - 1 ≤ -4 := by
                exact_mod_cast (by omega : j - (k : ℤ) - 1 ≤ -4)
              have hneg : ((j : ℝ) - (k : ℝ) - 1) * ρ n + h n ≤ -3 * ρ n := by
                nlinarith [hρ n, hh n, hh_lt_ρ]
              exact (by linarith [hρ n] : ρ n ≤ -(((j : ℝ) - (k : ℝ) - 1) * ρ n + h n)).trans
                (neg_le_abs _)
            · have : 3 ≤ (j : ℝ) - (k : ℝ) - 1 := by
                exact_mod_cast (by omega : (3 : ℤ) ≤ j - (k : ℤ) - 1)
              have hpos : 3 * ρ n ≤ ((j : ℝ) - (k : ℝ) - 1) * ρ n + h n := by
                nlinarith [hρ n, hh n]
              exact (by linarith [hρ n] : ρ n ≤ ((j : ℝ) - (k : ℝ) - 1) * ρ n + h n).trans
                (le_abs_self _)
          rw [p1Basis_eq_zero_of_abs_ge (hρ n) hdist, zero_mul]
        have hbasis_k : 0 < p1Basis (ρ n) (↑(k + 1)) (charFoot (ρ n) (h n) (k : ℤ) 1) := by
          rw [p1Basis_pos_iff (hρ n), charFoot_apply, mul_one, gridX_apply, gridX_apply]
          have hdiff : ((k : ℤ) : ℝ) * ρ n + h n - (((k + 1 : ℕ) : ℤ) : ℝ) * ρ n = h n - ρ n :=
            by push_cast; ring
          rw [hdiff, abs_of_nonpos (sub_nonpos.mpr hh_lt_ρ.le)]; linarith [hh n]
        refine hfin.tsum_pos (fun j ↦ mul_nonneg (p1Basis_nonneg _ _ _)
          (slDensityGrid_nonneg_of_nonneg _ isCompactlySupportedProbDensity_bumpDensity.2.1 k j))
          (k : ℤ) (mul_pos hbasis_k ih)
  refine ⟨n, (N n : ℤ), ?_, hp_pos (N n)⟩
  have hx_eq : gridX (ρ n) (N n : ℤ) = (n : ℝ) + 1 := by
    rw [gridX_apply, Int.cast_natCast]; dsimp only [N, ρ]; push_cast
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [hx_eq, abs_of_pos (by positivity)]
  have hn_ceil : (Nat.ceil R + 1 : ℕ) ≤ n := le_max_right 1 _
  have : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
  have : ((Nat.ceil R + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_ceil
  push_cast at *; linarith

/-- **Proposition 7.7 Counterexample (3): Continuous vs. discrete quadrature mass
(`README.md#formalization-notes` §7)**: `bumpDensity` satisfies
`IsCompactlySupportedProbDensity bumpDensity 1`
(`∫ x, bumpDensity x = 1`), yet its unit-step discrete quadrature mass
`(∑' i : ℤ, bumpDensity (gridX 1 i) * 1)` equals `35 / 32 ≠ 1`. -/
theorem bumpDensity_grid_mass_ne_one :
    IsCompactlySupportedProbDensity bumpDensity 1 ∧
      (∑' i : ℤ, bumpDensity (gridX 1 i) * 1) ≠ 1 := by
  refine ⟨isCompactlySupportedProbDensity_bumpDensity, ?_⟩
  have hsingle : (∑' i : ℤ, bumpDensity (gridX 1 i) * 1) = bumpDensity (gridX 1 0) * 1 :=
    tsum_eq_single (0 : ℤ) fun i hi ↦ by
      have hi1 : 1 ≤ |(i : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi
      simp only [gridX_apply, mul_one, bumpDensity_apply, not_lt.mpr hi1, ite_false]
  rw [hsingle, gridX_zero, bumpDensity_apply]
  norm_num

end Papers.arxiv_2403_02785
