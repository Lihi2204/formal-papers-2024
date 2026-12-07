module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyi Wei, Yangshuai Wang, Kai Jiang, Lei
   Zhang, "Amplitude Expansion Phase Field Crystal (APFC) Modeling based Efficient Dislocation
   Simulations using Fourier Pseudospectral Method", arXiv:2410.22720 (v3),
   https://arxiv.org/abs/2410.22720, DOI: https://doi.org/10.1007/s10915-026-03376-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2410_22720.EquilibriumAmplitude
public import Papers.arxiv_2410_22720.ParabolicSemigroup
import PaperLib.Analysis.PDE.EllipticAnalytic.ConcentricH2
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Local Space-Time Analyticity, Characteristic Counterexample, and Long-Time Regimes

Main regularity results, characteristic initial-surface counterexample, and long-time analyticity
assumption for the fourth-order parabolic Amplitude Expansion Phase Field Crystal (APFC) system
of `arXiv:2410.22720v3` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_22720.apfc_local_spacetime_analytic`: corrected Theorem 1 (`thm:analytic`)
  giving local-in-time existence of a periodic classical APFC solution on `ℝ^d × [0, T_*)` that is
  jointly real-analytic on `ℝ^d × (0, T_*)`, instantiated unconditionally for the 2D triangular
  (`apfc_local_spacetime_analytic_tri`) and 3D BCC (`apfc_local_spacetime_analytic_bcc`) models.
- `Papers.arxiv_2410_22720.apfcPrincipalSymbol4`, `apfc_initial_surface_characteristic`,
  `apfc_not_spacetime_analytic_at_zero`, `apfc_no_analytic_solution_across_zero`: counterexample
  showing `{t = 0}` is characteristic for the fourth-order parabolic APFC operator and constructing
  `2π`-periodic real-analytic initial data whose classical solution fails to be jointly analytic
  at `t = 0`.
- `Papers.arxiv_2410_22720.ApfcPosTimeAnalytic`, `apfcPosTimeAnalytic_of_linear_dissipative`,
  `triEquilibriumSol`, `bccEquilibriumSol`, `blowupSol`: Assumption 1 (`assumption`),
  unconditional global `t > 0` analyticity in the linear dissipative regime and for crystalline
  equilibrium states, and finite-time blow-up when `v < 0`.

## Source correspondence

- `thm:analytic` (`template.tex`, lines 264-269): `apfc_local_spacetime_analytic`,
  `apfc_local_spacetime_analytic_tri`, `apfc_local_spacetime_analytic_bcc`.
- `thm:analytic` characteristic erratum (`template.tex`, lines 261-269):
  `apfcPrincipalSymbol4`, `apfc_initial_surface_characteristic`,
  `apfc_not_spacetime_analytic_at_zero`, `apfc_no_analytic_solution_across_zero`.
- `remark:analyticity` and `assumption` (`template.tex`, lines 271-281): `ApfcPosTimeAnalytic`,
  `apfcPosTimeAnalytic_of_linear_dissipative`, `triEquilibriumSol`, `bccEquilibriumSol`,
  `blowupSol_isApfcSolutionOn`, `blowupSol_tendsto_atTop`, `blowupSol_no_classical_extension`.
-/

public section

namespace Papers.arxiv_2410_22720

open scoped InnerProductSpace Laplacian Topology
open NumericalAnalysis

private lemma apfcSigmaOp_const {d : ℕ} (k : EuclideanSpace ℝ (Fin d)) (c : ℂ) :
    apfcSigmaOp k (fun _ ↦ c) = 0 := by
  ext x
  rw [apfcSigmaOp_apply, InnerProductSpace.laplacian_const]
  simp

private lemma apfcSigmaOp_iter_two_const {d : ℕ} (k : EuclideanSpace ℝ (Fin d)) (c : ℂ)
    (r : EuclideanSpace ℝ (Fin d)) :
    apfcSigmaOp k (apfcSigmaOp k (fun _ ↦ c)) r = 0 := by
  rw [apfcSigmaOp_const, apfcSigmaOp_apply,
    show (0 : EuclideanSpace ℝ (Fin d) → ℂ) = fun _ ↦ 0 from rfl,
    InnerProductSpace.laplacian_const]
  simp

private lemma isTwoPiPeriodic_cos_zero {d : ℕ} [NeZero d] :
    IsTwoPiPeriodic (fun r : EuclideanSpace ℝ (Fin d) ↦ (Real.cos (r 0) : ℂ)) := by
  rw [isTwoPiPeriodic_iff]
  intro x m
  have hx0 : (x + WithLp.toLp 2 (fun i ↦ 2 * Real.pi * (m i : ℝ))) 0 =
      x 0 + (m 0 : ℝ) * (2 * Real.pi) := by
    simp; ring
  rw [hx0, Real.cos_add_int_mul_two_pi]

private lemma analyticOnNhd_cos_zero {d : ℕ} [NeZero d] :
    AnalyticOnNhd ℝ (fun r : EuclideanSpace ℝ (Fin d) ↦ (Real.cos (r 0) : ℂ)) Set.univ := by
  intro x _
  have hcos : AnalyticAt ℝ Real.cos (x 0) := Real.analyticOnNhd_cos (x 0) (Set.mem_univ _)
  have hproj : AnalyticAt ℝ (fun r : EuclideanSpace ℝ (Fin d) ↦ r 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)).analyticAt x
  have hreal : AnalyticAt ℝ (fun r : EuclideanSpace ℝ (Fin d) ↦ Real.cos (r 0)) x :=
    hcos.comp (f := fun r : EuclideanSpace ℝ (Fin d) ↦ r 0) hproj
  exact (Complex.ofRealCLM.analyticAt (Real.cos (x 0))).comp
    (f := fun r : EuclideanSpace ℝ (Fin d) ↦ Real.cos (r 0)) hreal

/-! ### Section 1: Local Space-Time Analyticity Theorem (Theorem 1) -/

/-- Corrected Theorem 1 (`thm:analytic`): for any APFC parameters with `0 ≤ Bₓ`, any crystal
symmetry `S` with polynomial Wirtinger potential (`PolynomialSymmetry p S`), and any `2π`-periodic
real-analytic initial amplitudes `η₀ : Fin M → ℝ^d → ℂ`, there exist `T_* > 0` and a periodic
classical solution `η` on `ℝ^d × [0, T_*)` that is continuous on `ℝ^d × [0, T_*)` and jointly
real-analytic in `(r, t)` on `ℝ^d × (0, T_*)`. -/
theorem apfc_local_spacetime_analytic {p : PfcCoefficients} (hbX : 0 ≤ p.bX)
    {d M : ℕ} {S : CrystalSymmetry d M} (hpoly : PolynomialSymmetry p S)
    {η₀ : Fin M → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ j, IsTwoPiPeriodic (η₀ j))
    (hana : ∀ j, AnalyticOnNhd ℝ (η₀ j) Set.univ) :
    ∃ (T_star : ℝ) (η : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ),
      0 < T_star ∧
      (∀ j r, η j r 0 = η₀ j r) ∧
      (∀ j, ∀ t ∈ Set.Ico 0 T_star, IsTwoPiPeriodic (fun r ↦ η j r t)) ∧
      (∀ j, ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ η j q.1 q.2)
        (Set.univ ×ˢ Set.Ico 0 T_star)) ∧
      IsApfcSolutionOn p S Set.univ (Set.Ico 0 T_star) η ∧
      (∀ j, AnalyticOnNhd ℝ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ η j q.1 q.2)
        (Set.univ ×ˢ Set.Ioo 0 T_star)) := by
  have hex : ∀ j : Fin M, ∃ σ > 0, WienerSummable σ (torusFourierCoeff (η₀ j)) ∧
      ∀ r : EuclideanSpace ℝ (Fin d), fourierEval (torusFourierCoeff (η₀ j)) r = η₀ j r :=
    fun j ↦ exists_wienerSummable_torusFourierCoeff_of_analytic (hper j) (hana j)
  by_cases hM : M = 0
  · subst hM
    refine ⟨1, fun j ↦ Fin.elim0 j, zero_lt_one, fun j ↦ Fin.elim0 j,
      fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, ?_, fun j ↦ Fin.elim0 j⟩
    rw [isApfcSolutionOn_iff]
    intro j
    exact Fin.elim0 j
  · let _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hM)
    choose σj hσj_pos hc₀ hη₀_eval using hex
    let σ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty σj
    have hσ₀_pos : 0 < σ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦ hσj_pos j
    have hc₀_unif : ∀ j : Fin M, WienerSummable σ₀ (torusFourierCoeff (η₀ j)) :=
      fun j ↦ (hc₀ j).mono (Finset.inf'_le σj (Finset.mem_univ j))
    obtain ⟨T_star, a, w, hT_pos, hw_nn, hw_sum, ha0, ha_cont, ha_diff, ha_bd, ha_sol⟩ :=
      exists_apfc_holomorphic_modes hbX hpoly hσ₀_pos hc₀_unif
    let η : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ :=
      fun j r t ↦ fourierEval (fun m ↦ a j m (t : ℂ)) r
    refine ⟨T_star, η, hT_pos, ?_, ?_, ?_, ?_, ?_⟩
    · intro j r
      have h0 : (fun m ↦ a j m ((0 : ℝ) : ℂ)) = torusFourierCoeff (η₀ j) := by
        ext m; exact ha0 j m
      dsimp only [η]
      rw [h0, hη₀_eval j r]
    · intro j t _
      exact isTwoPiPeriodic_fourierEval (fun m ↦ a j m (t : ℂ))
    · intro j
      have hmaj : Summable (w j) := by
        refine Summable.of_nonneg_of_le (hw_nn j) (fun m ↦ ?_) (hw_sum j)
        exact le_mul_of_one_le_left (hw_nn j m)
          (Real.one_le_exp (mul_nonneg hσ₀_pos.le (freqL1Norm_nonneg m)))
      dsimp only [η]
      simp_rw [fourierEval_apply]
      refine continuousOn_tsum
        (f := fun m (q : EuclideanSpace ℝ (Fin d) × ℝ) ↦ a j m (q.2 : ℂ) * planeWave m q.1)
        (fun m ↦ ?_) hmaj fun m q hq ↦ ?_
      · have h1 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ a j m (q.2 : ℂ))
            (Set.univ ×ˢ Set.Ico 0 T_star) :=
          (ha_cont j m).comp (Complex.continuous_ofReal.comp continuous_snd).continuousOn
            fun q hq ↦ ofReal_mem_halfDisk ⟨hq.2.1, hq.2.2.le⟩
        have h2 : Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ planeWave m q.1) :=
          (continuous_planeWave m).comp continuous_fst
        exact h1.mul h2.continuousOn
      · rw [norm_mul, norm_planeWave, mul_one]
        exact ha_bd j m (q.2 : ℂ) (ofReal_mem_halfDisk ⟨hq.2.1, hq.2.2.le⟩)
    · rw [isApfcSolutionOn_iff]
      intro j
      refine ⟨fun t ht ↦ ?_, fun r _ t ht ↦ ?_⟩
      · have hwt : WienerSummable σ₀ (fun m ↦ a j m (t : ℂ)) := by
          rw [wienerSummable_iff]
          exact Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
            (fun m ↦ mul_le_mul_of_nonneg_left
              (ha_bd j m (t : ℂ) (ofReal_mem_halfDisk ⟨ht.1, ht.2.le⟩)) (Real.exp_nonneg _))
            (hw_sum j)
        exact (contDiff_fourierEval hσ₀_pos hwt (n := (4 : ℕ))).contDiffOn
      · exact ha_sol j r t ht
    · intro j
      exact analyticOnNhd_spacetime_fourierEval hσ₀_pos (isOpen_openHalfDisk T_star)
        (fun _ ht ↦ ofReal_mem_openHalfDisk ht) (hw_nn j) (hw_sum j) (ha_diff j)
        fun m τ hτ ↦ ha_bd j m τ (openHalfDisk_subset_halfDisk T_star hτ)

/-- Concrete unconditional instantiation of Theorem 1 for the benchmark 2D triangular APFC model
with non-constant `2π`-periodic real-analytic initial data `cos(r_0)`. -/
theorem apfc_local_spacetime_analytic_tri :
    let η₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℂ :=
      fun _ r ↦ (Real.cos (r 0) : ℂ)
    ∃ (T_star : ℝ) (η : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ → ℂ),
      0 < T_star ∧
      (∀ j r, η j r 0 = η₀ j r) ∧
      (∀ j, ∀ t ∈ Set.Ico 0 T_star, IsTwoPiPeriodic (fun r ↦ η j r t)) ∧
      (∀ j, ContinuousOn (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ η j q.1 q.2)
        (Set.univ ×ˢ Set.Ico 0 T_star)) ∧
      IsApfcSolutionOn benchmarkPfc triCrystalSymmetry Set.univ (Set.Ico 0 T_star) η ∧
      (∀ j, AnalyticOnNhd ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ η j q.1 q.2)
        (Set.univ ×ˢ Set.Ioo 0 T_star)) := by
  exact apfc_local_spacetime_analytic (p := benchmarkPfc) (by norm_num)
    (polynomialSymmetry_tri benchmarkPfc) (fun _ ↦ isTwoPiPeriodic_cos_zero)
    (fun _ ↦ analyticOnNhd_cos_zero)

/-- Concrete unconditional instantiation of Theorem 1 for the benchmark 3D BCC APFC model with
non-constant `2π`-periodic real-analytic initial data `cos(r_0)`. -/
theorem apfc_local_spacetime_analytic_bcc :
    let η₀ : Fin 6 → EuclideanSpace ℝ (Fin 3) → ℂ :=
      fun _ r ↦ (Real.cos (r 0) : ℂ)
    ∃ (T_star : ℝ) (η : Fin 6 → EuclideanSpace ℝ (Fin 3) → ℝ → ℂ),
      0 < T_star ∧
      (∀ j r, η j r 0 = η₀ j r) ∧
      (∀ j, ∀ t ∈ Set.Ico 0 T_star, IsTwoPiPeriodic (fun r ↦ η j r t)) ∧
      (∀ j, ContinuousOn (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ η j q.1 q.2)
        (Set.univ ×ˢ Set.Ico 0 T_star)) ∧
      IsApfcSolutionOn benchmarkPfc bccCrystalSymmetry Set.univ (Set.Ico 0 T_star) η ∧
      (∀ j, AnalyticOnNhd ℝ (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ η j q.1 q.2)
        (Set.univ ×ˢ Set.Ioo 0 T_star)) := by
  exact apfc_local_spacetime_analytic (p := benchmarkPfc) (by norm_num)
    (polynomialSymmetry_bcc benchmarkPfc) (fun _ ↦ isTwoPiPeriodic_cos_zero)
    (fun _ ↦ analyticOnNhd_cos_zero)

/-! ### Section 2: Characteristic `{t = 0}` Hyperplane and Linear Semigroup Helpers -/

/-- Fourth-order spatial principal symbol `‖k‖² Bₓ ‖ξ‖⁴` of the APFC linear operator
`∂_t + ‖k‖² Bₓ (Δ + 2i k · ∇)²` in space-time covector `(ξ, τ) ∈ ℝ^d × ℝ`. -/
noncomputable def apfcPrincipalSymbol4 (p : PfcCoefficients) {d : ℕ}
    (k ξ : EuclideanSpace ℝ (Fin d)) (_τ : ℝ) : ℝ :=
  ‖k‖ ^ 2 * p.bX * ‖ξ‖ ^ 4

theorem apfcPrincipalSymbol4_def (p : PfcCoefficients) {d : ℕ}
    (k ξ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    apfcPrincipalSymbol4 p k ξ τ = ‖k‖ ^ 2 * p.bX * ‖ξ‖ ^ 4 := by
  rfl

@[simp]
theorem apfcPrincipalSymbol4_apply (p : PfcCoefficients) {d : ℕ}
    (k ξ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    apfcPrincipalSymbol4 p k ξ τ = ‖k‖ ^ 2 * p.bX * ‖ξ‖ ^ 4 := by
  rfl

/-- The initial hyperplane `{t = 0}` (normal covector `(ξ, τ) = (0, 1)`) is characteristic for the
fourth-order parabolic APFC operator for every parameter choice and wavevector. -/
theorem apfc_initial_surface_characteristic (p : PfcCoefficients) {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d)) :
    apfcPrincipalSymbol4 p k 0 1 = 0 := by
  simp [apfcPrincipalSymbol4_apply]

private lemma linear_dissipative_isApfcSolutionOn {p : PfcCoefficients} (hbX : 0 ≤ p.bX)
    (hv : p.coeffV = 0) {d M : ℕ} {S : CrystalSymmetry d M}
    (hsym : ∀ j z, S.symVarDeriv p j z = 0) {σ : ℝ} (hσ : 0 < σ)
    {c₀ : Fin M → (Fin d → ℤ) → ℂ} (hc₀ : ∀ j, WienerSummable σ (c₀ j)) :
    IsApfcSolutionOn p S Set.univ (Set.Ici 0)
      (fun j r t ↦ fourierEval
        (fun m ↦ Complex.exp (-(apfcDecayRate p (S.wavevec j) m : ℂ) * (t : ℂ)) * c₀ j m) r) := by
  let η : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ := fun j r t ↦
    fourierEval
      (fun m ↦ Complex.exp (-(apfcDecayRate p (S.wavevec j) m : ℂ) * (t : ℂ)) * c₀ j m) r
  have hexp_le : ∀ (j : Fin M) (m : Fin d → ℤ) (s : ℝ), 0 ≤ s →
      ‖Complex.exp (-(apfcDecayRate p (S.wavevec j) m : ℂ) * (s : ℂ))‖ ≤
        Real.exp (‖S.wavevec j‖ ^ 2 * |p.bZero| * s) := by
    intro j m s hs
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (-(apfcDecayRate p (S.wavevec j) m : ℂ) * (s : ℂ)).re =
        -apfcDecayRate p (S.wavevec j) m * s := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre]
    have hge := neg_norm_sq_mul_abs_le_apfcDecayRate hbX (S.wavevec j) m
    nlinarith
  have hmode_wiener : ∀ (j : Fin M) (σ' t : ℝ), σ' ≤ σ → 0 ≤ t →
      WienerSummable σ'
        (fun m ↦ Complex.exp (-(apfcDecayRate p (S.wavevec j) m : ℂ) * (t : ℂ)) * c₀ j m) := by
    intro j σ' t hσ' ht
    have hc := (hc₀ j).mono hσ'
    rw [wienerSummable_iff] at hc ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      (fun m ↦ ?_) (hc.mul_left (Real.exp (‖S.wavevec j‖ ^ 2 * |p.bZero| * t)))
    rw [norm_mul]
    calc
      Real.exp (σ' * freqL1Norm m) *
          (‖Complex.exp (-(apfcDecayRate p (S.wavevec j) m : ℂ) * (t : ℂ))‖ * ‖c₀ j m‖)
        ≤ Real.exp (σ' * freqL1Norm m) *
            (Real.exp (‖S.wavevec j‖ ^ 2 * |p.bZero| * t) * ‖c₀ j m‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hexp_le j m t ht) (norm_nonneg _)) (Real.exp_nonneg _)
      _ = Real.exp (‖S.wavevec j‖ ^ 2 * |p.bZero| * t) *
            (Real.exp (σ' * freqL1Norm m) * ‖c₀ j m‖) := by ring
  rw [isApfcSolutionOn_iff]
  intro j
  refine ⟨fun t ht ↦ ?_, fun r _ t ht ↦ ?_⟩
  · exact (contDiff_fourierEval hσ (hmode_wiener j σ t le_rfl ht) (n := (4 : ℕ))).contDiffOn
  · let T : ℝ := t + 1
    have hT_pos : 0 < T := by linarith [show (0 : ℝ) ≤ t from ht]
    have ht_icc : t ∈ Set.Icc 0 T := ⟨ht, by linarith⟩
    let clamp : ℝ → ℝ := fun y ↦ max 0 (min T y)
    have hclamp_mem : ∀ y, clamp y ∈ Set.Icc 0 T := fun y ↦
      ⟨le_max_left _ _, max_le hT_pos.le (min_le_left _ _)⟩
    have hclamp_id : ∀ y ∈ Set.Icc 0 T, clamp y = y := fun y hy ↦ by
      simp [clamp, min_eq_right hy.2, max_eq_right hy.1]
    have hrate_sum : Summable (fun m : Fin d → ℤ ↦
        |apfcDecayRate p (S.wavevec j) m| * ‖c₀ j m‖) := by
      have h1 := wienerSummable_apfcSigmaSymbol_mul (half_lt_self hσ) (S.wavevec j) (hc₀ j)
      have h2 := (wienerSummable_apfcSigmaSymbol_mul (half_lt_self (half_pos hσ))
        (S.wavevec j) h1).summable_norm (half_pos (half_pos hσ)).le
      have h0 := (hc₀ j).summable_norm hσ.le
      refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))
        (fun m ↦ ?_) ((h0.mul_left (‖S.wavevec j‖ ^ 2 * |p.bZero|)).add
          (h2.mul_left (‖S.wavevec j‖ ^ 2 * p.bX)))
      have h2m : ‖(apfcSigmaSymbol (S.wavevec j) m : ℂ) *
          ((apfcSigmaSymbol (S.wavevec j) m : ℂ) * c₀ j m)‖ =
          apfcSigmaSymbol (S.wavevec j) m ^ 2 * ‖c₀ j m‖ := by
        rw [norm_mul, norm_mul, ← mul_assoc, Complex.norm_real, Real.norm_eq_abs, ← sq, sq_abs]
      rw [h2m, apfcDecayRate_apply, abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc
        ‖S.wavevec j‖ ^ 2 * |p.bZero + p.bX * apfcSigmaSymbol (S.wavevec j) m ^ 2| * ‖c₀ j m‖
          ≤ ‖S.wavevec j‖ ^ 2 * (|p.bZero| + |p.bX * apfcSigmaSymbol (S.wavevec j) m ^ 2|) *
              ‖c₀ j m‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)) (norm_nonneg _)
        _ = ‖S.wavevec j‖ ^ 2 * |p.bZero| * ‖c₀ j m‖ +
              ‖S.wavevec j‖ ^ 2 * p.bX * (apfcSigmaSymbol (S.wavevec j) m ^ 2 * ‖c₀ j m‖) := by
            rw [abs_of_nonneg (mul_nonneg hbX (sq_nonneg _))]; ring
    let C_T : ℝ := Real.exp (‖S.wavevec j‖ ^ 2 * |p.bZero| * T)
    let u : (Fin d → ℤ) → ℝ := fun m ↦ C_T * (|apfcDecayRate p (S.wavevec j) m| * ‖c₀ j m‖)
    have hu : Summable u := hrate_sum.mul_left C_T
    let g : (Fin d → ℤ) → ℝ → ℂ := fun m y ↦
      c₀ j m * planeWave m r + ∫ s in (0 : ℝ)..y,
        -(apfcDecayRate p (S.wavevec j) m : ℂ) *
          (Complex.exp (-(apfcDecayRate p (S.wavevec j) m : ℂ) * (clamp s : ℂ)) *
            c₀ j m * planeWave m r)
    have hg_cont : ∀ m, Continuous (fun s : ℝ ↦
        -(apfcDecayRate p (S.wavevec j) m : ℂ) *
          (Complex.exp (-(apfcDecayRate p (S.wavevec j) m : ℂ) * (clamp s : ℂ)) *
            c₀ j m * planeWave m r)) := by
      intro m
      have hcl : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
      exact continuous_const.mul (((Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp hcl))).mul continuous_const).mul
        continuous_const)
    have hg_deriv : ∀ (m : Fin d → ℤ) (y : ℝ),
        HasDerivAt (g m)
          (-(apfcDecayRate p (S.wavevec j) m : ℂ) *
            (Complex.exp (-(apfcDecayRate p (S.wavevec j) m : ℂ) * (clamp y : ℂ)) *
              c₀ j m * planeWave m r)) y := by
      intro m y
      have hi : HasDerivAt (fun z : ℝ ↦ ∫ s in (0 : ℝ)..z,
          -(apfcDecayRate p (S.wavevec j) m : ℂ) *
            (Complex.exp (-(apfcDecayRate p (S.wavevec j) m : ℂ) * (clamp s : ℂ)) *
              c₀ j m * planeWave m r))
          (-(apfcDecayRate p (S.wavevec j) m : ℂ) *
            (Complex.exp (-(apfcDecayRate p (S.wavevec j) m : ℂ) * (clamp y : ℂ)) *
              c₀ j m * planeWave m r)) y :=
        intervalIntegral.integral_hasDerivAt_right ((hg_cont m).intervalIntegrable _ _)
          (hg_cont m).aestronglyMeasurable.stronglyMeasurableAtFilter (hg_cont m).continuousAt
      exact hi.const_add _
    have hg_bound : ∀ (m : Fin d → ℤ) (y : ℝ),
        ‖-(apfcDecayRate p (S.wavevec j) m : ℂ) *
          (Complex.exp (-(apfcDecayRate p (S.wavevec j) m : ℂ) * (clamp y : ℂ)) *
            c₀ j m * planeWave m r)‖ ≤ u m := by
      intro m y
      have hcy := hclamp_mem y
      have hexp_cy :
          ‖Complex.exp (-(apfcDecayRate p (S.wavevec j) m : ℂ) * (clamp y : ℂ))‖ ≤ C_T := by
        refine (hexp_le j m (clamp y) hcy.1).trans (Real.exp_le_exp.mpr ?_)
        exact mul_le_mul_of_nonneg_left hcy.2 (by positivity)
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        norm_planeWave, mul_one]
      dsimp only [u]
      calc
        |apfcDecayRate p (S.wavevec j) m| *
            (‖Complex.exp (-(apfcDecayRate p (S.wavevec j) m : ℂ) * (clamp y : ℂ))‖ *
              ‖c₀ j m‖)
          ≤ |apfcDecayRate p (S.wavevec j) m| * (C_T * ‖c₀ j m‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_cy (norm_nonneg _))
              (abs_nonneg _)
        _ = C_T * (|apfcDecayRate p (S.wavevec j) m| * ‖c₀ j m‖) := by ring
    have hg_sum0 : Summable (fun m : Fin d → ℤ ↦ g m 0) :=
      (summable_planeWave_mul ((hc₀ j).summable hσ.le) r).congr fun m ↦ by simp [g]
    have htsum_d := (hasDerivAt_tsum hu hg_deriv hg_bound hg_sum0 t).hasDerivWithinAt
      (s := Set.Ici 0)
    rw [hclamp_id t ht_icc] at htsum_d
    have hg_eq : ∀ (m : Fin d → ℤ) (s : ℝ), s ∈ Set.Icc 0 T →
        g m s = Complex.exp (-(apfcDecayRate p (S.wavevec j) m : ℂ) * (s : ℂ)) *
          c₀ j m * planeWave m r := by
      intro m s hs
      dsimp only [g]
      let fexp : ℝ → ℂ := fun y ↦
        Complex.exp (-(apfcDecayRate p (S.wavevec j) m : ℂ) * (y : ℂ)) * c₀ j m * planeWave m r
      have hfexp_cont : Continuous fexp :=
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          continuous_const).mul continuous_const
      have hfexp_deriv : ∀ x : ℝ, HasDerivAt fexp
          (-(apfcDecayRate p (S.wavevec j) m : ℂ) *
            (Complex.exp (-(apfcDecayRate p (S.wavevec j) m : ℂ) * (x : ℂ)) *
              c₀ j m * planeWave m r)) x := by
        intro x
        have h1 : HasDerivAt (fun y : ℝ ↦ -(apfcDecayRate p (S.wavevec j) m : ℂ) * (y : ℂ))
            (-(apfcDecayRate p (S.wavevec j) m : ℂ)) x := by
          simpa [mul_one] using
            (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul
              (-(apfcDecayRate p (S.wavevec j) m : ℂ))
        exact ((h1.cexp.mul_const (c₀ j m)).mul_const (planeWave m r)).congr_deriv (by ring)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
        hfexp_cont.continuousOn
        (fun x hx ↦ by
          have hx_T : x ∈ Set.Icc 0 T := ⟨hx.1.le, hx.2.le.trans hs.2⟩
          rw [hclamp_id x hx_T]
          exact hfexp_deriv x)
        ((hg_cont m).intervalIntegrable 0 s)
      rw [hftc]
      simp [fexp]
    have hcongr_nhds : (fun s : ℝ ↦ ∑' m : Fin d → ℤ, g m s) =ᶠ[𝓝[Set.Ici 0] t]
        fun s : ℝ ↦ η j r s := by
      have hmem : Set.Ico 0 T ∈ 𝓝[Set.Ici 0] t := by
        have hio : Set.Iio T ∈ 𝓝 t := Iio_mem_nhds (by linarith : t < T)
        refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) hio) fun s hs ↦ ?_
        exact ⟨hs.1, hs.2⟩
      refine Filter.eventuallyEq_of_mem hmem fun s hs ↦ ?_
      change ∑' m : Fin d → ℤ, g m s = fourierEval
        (fun m ↦ Complex.exp (-(apfcDecayRate p (S.wavevec j) m : ℂ) * (s : ℂ)) * c₀ j m) r
      rw [fourierEval_apply]
      exact tsum_congr fun m ↦ hg_eq m s ⟨hs.1, hs.2.le⟩
    have htsum_d' := htsum_d.congr_of_eventuallyEq hcongr_nhds.symm (by
      dsimp only [η]
      rw [fourierEval_apply]
      exact tsum_congr fun m ↦ (hg_eq m t ht_icc).symm)
    have hrhs_eq : (∑' m : Fin d → ℤ, -(apfcDecayRate p (S.wavevec j) m : ℂ) *
        (Complex.exp (-(apfcDecayRate p (S.wavevec j) m : ℂ) * (t : ℂ)) *
          c₀ j m * planeWave m r)) = apfcRhs p S (fun l x ↦ η l x t) j r := by
      have hut := hmode_wiener j σ t le_rfl ht
      have hsig2 := apfcSigmaOp_iter_two_fourierEval hσ (S.wavevec j) hut r
      have hs0 := hut.summable hσ.le
      have hsx : Summable (fun m : Fin d → ℤ ↦
          ((apfcSigmaSymbol (S.wavevec j) m ^ 2 : ℝ) : ℂ) *
            (Complex.exp (-(apfcDecayRate p (S.wavevec j) m : ℂ) * (t : ℂ)) * c₀ j m)) := by
        have h1 := wienerSummable_apfcSigmaSymbol_mul (half_lt_self hσ) (S.wavevec j) hut
        refine ((wienerSummable_apfcSigmaSymbol_mul (half_lt_self (half_pos hσ))
          (S.wavevec j) h1).summable (half_pos (half_pos hσ)).le).congr fun m ↦ ?_
        push_cast; ring
      have hlin_eval :
          fourierEval (fun m ↦ -(apfcDecayRate p (S.wavevec j) m : ℂ) *
            (Complex.exp (-(apfcDecayRate p (S.wavevec j) m : ℂ) * (t : ℂ)) * c₀ j m)) r =
          -((‖S.wavevec j‖ ^ 2 : ℝ) : ℂ) *
            ((p.bZero : ℂ) * η j r t +
              (p.bX : ℂ) * apfcSigmaOp (S.wavevec j)
                (apfcSigmaOp (S.wavevec j) (fun x ↦ η j x t)) r) := by
        dsimp only [η]
        rw [hsig2, ← fourierEval_const_mul, ← fourierEval_const_mul,
          ← fourierEval_add (hs0.mul_left _) (hsx.mul_left _) r, ← fourierEval_const_mul]
        congr 1; ext m
        simp only [Pi.add_apply, apfcDecayRate_apply]
        push_cast; ring
      have hlin_sum_eq : (∑' m : Fin d → ℤ, -(apfcDecayRate p (S.wavevec j) m : ℂ) *
          (Complex.exp (-(apfcDecayRate p (S.wavevec j) m : ℂ) * (t : ℂ)) *
            c₀ j m * planeWave m r)) =
          fourierEval (fun m ↦ -(apfcDecayRate p (S.wavevec j) m : ℂ) *
            (Complex.exp (-(apfcDecayRate p (S.wavevec j) m : ℂ) * (t : ℂ)) * c₀ j m)) r := by
        rw [fourierEval_apply]
        exact tsum_congr fun m ↦ by ring
      rw [hlin_sum_eq, hlin_eval, apfcRhs_apply, apfcVarDeriv_apply, hsym, hv]
      simp only [Complex.ofReal_zero]
      ring
    rwa [hrhs_eq] at htsum_d'

private lemma linear_dissipative_analyticOnNhd {p : PfcCoefficients} (hbX : 0 ≤ p.bX)
    {d M : ℕ} (S : CrystalSymmetry d M) {σ : ℝ} (hσ : 0 < σ)
    {c₀ : Fin M → (Fin d → ℤ) → ℂ} (hc₀ : ∀ j, WienerSummable σ (c₀ j)) :
    ∀ j : Fin M, AnalyticOnNhd ℝ
      (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        fourierEval
          (fun m ↦ Complex.exp (-(apfcDecayRate p (S.wavevec j) m : ℂ) * (q.2 : ℂ)) * c₀ j m)
          q.1)
      (Set.univ ×ˢ Set.Ioi 0) := by
  intro j q hq
  let T : ℝ := q.2 + 1
  have hq_mem : q ∈ Set.univ ×ˢ Set.Ioo 0 T := ⟨trivial, hq.2, by linarith⟩
  let A : ℝ := ‖S.wavevec j‖ ^ 2 * |p.bZero|
  have hA : 0 ≤ A := by positivity
  let w : (Fin d → ℤ) → ℝ := fun m ↦ Real.exp (A * T) * ‖c₀ j m‖
  have hw_nn : ∀ m, 0 ≤ w m := fun m ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hw_sum : Summable (fun m : Fin d → ℤ ↦ Real.exp (σ * freqL1Norm m) * w m) := by
    have hc := wienerSummable_iff.mp (hc₀ j)
    refine (hc.mul_left (Real.exp (A * T))).congr fun m ↦ ?_
    dsimp only [w]; ring
  let a : (Fin d → ℤ) → ℂ → ℂ := fun m τ ↦
    Complex.exp (-(apfcDecayRate p (S.wavevec j) m : ℂ) * τ) * c₀ j m
  have ha_diff : ∀ m, DifferentiableOn ℂ (a m) (openHalfDisk T) := fun m ↦
    (((differentiable_id (𝕜 := ℂ)).const_mul _).cexp.mul (differentiable_const _)).differentiableOn
  have ha_bd : ∀ m, ∀ τ ∈ openHalfDisk T, ‖a m τ‖ ≤ w m := by
    intro m τ hτ
    rw [mem_openHalfDisk_iff] at hτ
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have hre : (-(apfcDecayRate p (S.wavevec j) m : ℂ) * τ).re =
        -apfcDecayRate p (S.wavevec j) m * τ.re := by
      rw [← Complex.ofReal_neg, Complex.re_ofReal_mul]
    rw [hre]
    have hge := neg_norm_sq_mul_abs_le_apfcDecayRate hbX (S.wavevec j) m
    have hτ_re : τ.re ≤ T := (Complex.re_le_norm τ).trans hτ.2.le
    exact (mul_le_mul_of_nonneg_right (by linarith) hτ.1.le).trans
      (mul_le_mul_of_nonneg_left hτ_re hA)
  have hana := analyticOnNhd_spacetime_fourierEval hσ (isOpen_openHalfDisk T)
    (fun _ ht ↦ ofReal_mem_openHalfDisk ht) hw_nn hw_sum ha_diff ha_bd
  exact hana q hq_mem

/-! ### Section 3: Concrete Characteristic Counterexample at `{t = 0}` -/

/-- Linear 1D APFC parameter set `(B₀, Bₓ, γ, v) = (0, 1, 0, 0)` for the characteristic `{t = 0}`
non-analyticity counterexample. -/
noncomputable def charCounterexamplePfc : PfcCoefficients :=
  ⟨0, 1, 0, 0⟩

theorem charCounterexamplePfc_def : charCounterexamplePfc = ⟨0, 1, 0, 0⟩ := by rfl

/-- Linear 1D single-mode crystal symmetry (`d = 1`, `M = 1`, `k₀ = e₀`, `f^s = 0`). -/
noncomputable def charCounterexampleSymmetry : CrystalSymmetry 1 1 where
  wavevec _ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  symPotential _ _ := 0
  symVarDeriv _ _ _ := 0

@[simp]
theorem charCounterexampleSymmetry_wavevec (j : Fin 1) :
    charCounterexampleSymmetry.wavevec j = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  rfl

@[simp]
theorem charCounterexampleSymmetry_symVarDeriv (p : PfcCoefficients) (j : Fin 1)
    (z : Fin 1 → ℂ) :
    charCounterexampleSymmetry.symVarDeriv p j z = 0 := by
  rfl

/-- Analytic `2π`-periodic initial Fourier modes `c₀(m) = exp(-m₀)` for `m₀ ≥ 1` and `0`
otherwise, lying in `ℓ¹_{1/2}(ℤ)`. -/
noncomputable def charCounterexampleMode (_j : Fin 1) (m : Fin 1 → ℤ) : ℂ :=
  if 1 ≤ m 0 then (Real.exp (-(m 0 : ℝ)) : ℂ) else 0

theorem charCounterexampleMode_apply (j : Fin 1) (m : Fin 1 → ℤ) :
    charCounterexampleMode j m = if 1 ≤ m 0 then (Real.exp (-(m 0 : ℝ)) : ℂ) else 0 := by
  rfl

/-- Fourth-order damping rate `μ_m` for the 1D characteristic counterexample. -/
noncomputable def charCounterexampleRate (m : Fin 1 → ℤ) : ℝ :=
  apfcDecayRate charCounterexamplePfc (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) m

theorem charCounterexampleRate_def (m : Fin 1 → ℤ) :
    charCounterexampleRate m =
      apfcDecayRate charCounterexamplePfc (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) m := by
  rfl

private lemma charModeRate_nonneg (m : Fin 1 → ℤ) : 0 ≤ charCounterexampleRate m := by
  rw [charCounterexampleRate_def, apfcDecayRate_apply, charCounterexamplePfc_def]
  change 0 ≤ _ * (0 + 1 * _)
  positivity

private lemma charModeRate_ge_pow4 {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) ^ 4) ≤ charCounterexampleRate (fun _ ↦ (k : ℤ)) := by
  rw [charCounterexampleRate_def, apfcDecayRate_apply, charCounterexamplePfc_def]
  have hkn : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
  have hsig : apfcSigmaSymbol (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (fun _ ↦ (k : ℤ)) =
      -((k : ℝ) ^ 2 + 2 * (k : ℝ)) := by
    simp [apfcSigmaSymbol_apply]
  rw [hkn, hsig]
  simp only [one_pow, one_mul, zero_add, neg_sq]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  nlinarith [sq_nonneg ((k : ℝ) ^ 2 + 2 * (k : ℝ))]

/-- Initial `2π`-periodic real-analytic amplitude field for the characteristic counterexample. -/
noncomputable def charCounterexampleInit : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ :=
  fun j ↦ fourierEval (charCounterexampleMode j)

theorem charCounterexampleInit_def :
    charCounterexampleInit = fun j ↦ fourierEval (charCounterexampleMode j) := by
  rfl

/-- Exact global classical solution `η(r, t) = ∑_{m ≥ 1} e^{-m - μ_m t + i m r₀}` on `ℝ × [0, ∞)`
evolving from `charCounterexampleInit`. -/
noncomputable def charCounterexampleSol : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ → ℂ :=
  fun j r t ↦
    fourierEval
      (fun m ↦ Complex.exp (-(charCounterexampleRate m : ℂ) * (t : ℂ)) * charCounterexampleMode j m)
      r

theorem charCounterexampleSol_def :
    charCounterexampleSol =
      fun j r (t : ℝ) ↦ fourierEval
        (fun m ↦
          Complex.exp (-(charCounterexampleRate m : ℂ) * (t : ℂ)) * charCounterexampleMode j m)
        r := by
  rfl

private lemma wienerSummable_charCounterexampleMode :
    WienerSummable (1 / 2) (charCounterexampleMode 0) := by
  rw [wienerSummable_iff]
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    (fun m ↦ ?_) (summable_exp_neg_mul_freqL1Norm (d := 1) (δ := 1 / 2) (by norm_num))
  have hfl : freqL1Norm m = |(m 0 : ℝ)| := by simp [freqL1Norm_def]
  by_cases hm : 1 ≤ m 0
  · have hm_pos : (0 : ℝ) ≤ (m 0 : ℝ) := by exact_mod_cast le_trans zero_le_one hm
    have hnorm : ‖charCounterexampleMode 0 m‖ = Real.exp (-(m 0 : ℝ)) := by
      simp [charCounterexampleMode_apply, hm, Complex.norm_exp]
    rw [hnorm, hfl, abs_of_nonneg hm_pos, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  · have h0 : charCounterexampleMode 0 m = 0 := by
      simp [charCounterexampleMode_apply, hm]
    rw [h0, norm_zero, mul_zero]
    exact Real.exp_nonneg _

theorem charCounterexampleInit_periodic (j : Fin 1) :
    IsTwoPiPeriodic (charCounterexampleInit j) := by
  rw [charCounterexampleInit_def]
  exact isTwoPiPeriodic_fourierEval (charCounterexampleMode j)

theorem charCounterexampleInit_analytic (j : Fin 1) :
    AnalyticOnNhd ℝ (charCounterexampleInit j) Set.univ := by
  fin_cases j
  rw [charCounterexampleInit_def]
  exact analyticOnNhd_fourierEval (by norm_num) wienerSummable_charCounterexampleMode

theorem charCounterexampleSol_zero (j : Fin 1) (r : EuclideanSpace ℝ (Fin 1)) :
    charCounterexampleSol j r 0 = charCounterexampleInit j r := by
  rw [charCounterexampleSol_def, charCounterexampleInit_def]
  simp [fourierEval_apply]

theorem charCounterexampleSol_periodic (j : Fin 1) (t : ℝ) :
    IsTwoPiPeriodic (fun r ↦ charCounterexampleSol j r t) := by
  rw [charCounterexampleSol_def]
  exact isTwoPiPeriodic_fourierEval _

/-- `charCounterexampleSol` is a global classical solution of the linear APFC PDE on `ℝ × [0, ∞)`
evolving from `charCounterexampleInit`. -/
theorem charCounterexampleSol_isApfcSolutionOn :
    IsApfcSolutionOn charCounterexamplePfc charCounterexampleSymmetry Set.univ (Set.Ici 0)
      charCounterexampleSol := by
  have hsol := linear_dissipative_isApfcSolutionOn (p := charCounterexamplePfc) (by
    rw [charCounterexamplePfc_def]; norm_num) (by rw [charCounterexamplePfc_def])
    (S := charCounterexampleSymmetry) (fun _ _ ↦ rfl) (σ := 1 / 2) (by norm_num)
    (c₀ := charCounterexampleMode) fun j ↦ by
      fin_cases j; exact wienerSummable_charCounterexampleMode
  have heq :
      (fun j r (t : ℝ) ↦ fourierEval (fun m ↦
        Complex.exp (-(apfcDecayRate charCounterexamplePfc
          (charCounterexampleSymmetry.wavevec j) m : ℂ) * (t : ℂ)) *
        charCounterexampleMode j m) r) = charCounterexampleSol := by
    ext j r t
    rw [charCounterexampleSol_def]
    simp only [charCounterexampleRate_def, charCounterexampleSymmetry_wavevec]
  rwa [heq] at hsol

/-- `charCounterexampleSol` is jointly real-analytic on `ℝ × (0, ∞)`. -/
theorem charCounterexampleSol_analyticOn_pos :
    ∀ j : Fin 1, AnalyticOnNhd ℝ
      (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ charCounterexampleSol j q.1 q.2)
      (Set.univ ×ˢ Set.Ioi 0) := by
  have hana := linear_dissipative_analyticOnNhd (p := charCounterexamplePfc) (by
    rw [charCounterexamplePfc_def]; norm_num) charCounterexampleSymmetry (σ := 1 / 2) (by norm_num)
    (c₀ := charCounterexampleMode) fun j ↦ by
      fin_cases j; exact wienerSummable_charCounterexampleMode
  intro j
  have heq :
      (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ fourierEval (fun m ↦
        Complex.exp (-(apfcDecayRate charCounterexamplePfc
          (charCounterexampleSymmetry.wavevec j) m : ℂ) * (q.2 : ℂ)) *
        charCounterexampleMode j m) q.1) =
      fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ charCounterexampleSol j q.1 q.2 := by
    ext q
    rw [charCounterexampleSol_def]
    simp only [charCounterexampleRate_def, charCounterexampleSymmetry_wavevec]
  simpa only [heq] using hana j

private lemma charRate_pow_mul_exp_le {n : ℕ} {t0 : ℝ} (ht0 : 0 < t0) :
    Summable (fun m : Fin 1 → ℤ ↦
      Real.exp (-(charCounterexampleRate m * (t0 / 2))) *
        (charCounterexampleRate m ^ n * ‖charCounterexampleMode 0 m‖)) := by
  have hbd : ∀ u : ℝ, 0 ≤ u → u ^ n * Real.exp (-u) ≤ (Nat.factorial n : ℝ) := by
    intro u hu
    have hpoly : u ^ n / (Nat.factorial n : ℝ) ≤ Real.exp u :=
      Real.pow_div_factorial_le_exp u hu n
    have hfn : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
    have hmul : u ^ n ≤ (Nat.factorial n : ℝ) * Real.exp u := by
      rw [mul_comm]
      exact (div_le_iff₀ hfn).mp hpoly
    calc
      u ^ n * Real.exp (-u) ≤ ((Nat.factorial n : ℝ) * Real.exp u) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg _)
      _ = (Nat.factorial n : ℝ) * (Real.exp u * Real.exp (-u)) := by ring
      _ = (Nat.factorial n : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  set M : ℝ := (2 / t0) ^ n * (Nat.factorial n : ℝ)
  have hsum := (wienerSummable_charCounterexampleMode.summable_norm (by norm_num)).mul_left M
  refine Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (Real.exp_nonneg _)
      (mul_nonneg (pow_nonneg (charModeRate_nonneg m) n) (norm_nonneg _)))
    (fun m ↦ ?_) hsum
  set u : ℝ := charCounterexampleRate m * (t0 / 2)
  have hu : 0 ≤ u := mul_nonneg (charModeRate_nonneg m) (by linarith)
  have hpow : charCounterexampleRate m ^ n = (2 / t0) ^ n * u ^ n := by
    have ht0_ne : t0 ≠ 0 := ht0.ne'
    dsimp [u]
    rw [← mul_pow]
    congr 1
    field_simp [ht0_ne]
  calc
    Real.exp (-u) * (charCounterexampleRate m ^ n * ‖charCounterexampleMode 0 m‖)
      = (2 / t0) ^ n * (u ^ n * Real.exp (-u)) * ‖charCounterexampleMode 0 m‖ := by
        rw [hpow]; ring
    _ ≤ (2 / t0) ^ n * (Nat.factorial n : ℝ) * ‖charCounterexampleMode 0 m‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hbd u hu) (by positivity)) (norm_nonneg _)
    _ = M * ‖charCounterexampleMode 0 m‖ := rfl

private lemma iteratedDeriv_charSol_zero {t0 : ℝ} (ht0 : 0 < t0) (n : ℕ) :
    iteratedDeriv n (fun s : ℝ ↦ charCounterexampleSol 0 0 s) t0 =
      ∑' m : Fin 1 → ℤ, (-charCounterexampleRate m : ℂ) ^ n *
        Complex.exp (-(charCounterexampleRate m : ℂ) * (t0 : ℂ)) * charCounterexampleMode 0 m := by
  have heq : ∀ n : ℕ, ∀ t ∈ Set.Ioi (t0 / 2),
      iteratedDeriv n (fun s : ℝ ↦ charCounterexampleSol 0 0 s) t =
        ∑' m : Fin 1 → ℤ, (-charCounterexampleRate m : ℂ) ^ n *
          Complex.exp (-(charCounterexampleRate m : ℂ) * (t : ℂ)) * charCounterexampleMode 0 m := by
    intro k
    induction k with
    | zero =>
      intro t _
      simp only [iteratedDeriv_zero, charCounterexampleSol_def, fourierEval_apply,
        planeWave_apply_zero, mul_one, pow_zero, one_mul]
    | succ k ih =>
      intro t ht
      let r₁ : ℝ := t0 / 2
      let clamp : ℝ → ℝ := fun y ↦ max r₁ y
      let f : (Fin 1 → ℤ) → ℝ → ℂ := fun m y ↦
        (-charCounterexampleRate m : ℂ) ^ k *
          Complex.exp (-(charCounterexampleRate m : ℂ) * (y : ℂ)) * charCounterexampleMode 0 m
      let g : (Fin 1 → ℤ) → ℝ → ℂ := fun m y ↦
        f m r₁ + ∫ s in r₁..y,
          (-charCounterexampleRate m : ℂ) ^ (k + 1) *
            Complex.exp (-(charCounterexampleRate m : ℂ) * (clamp s : ℂ)) *
              charCounterexampleMode 0 m
      have hterm_cont : ∀ m, Continuous (fun s : ℝ ↦
          (-charCounterexampleRate m : ℂ) ^ (k + 1) *
            Complex.exp (-(charCounterexampleRate m : ℂ) * (clamp s : ℂ)) *
              charCounterexampleMode 0 m) := by
        intro m
        have hcl : Continuous clamp := continuous_const.max continuous_id
        exact (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp hcl)))).mul continuous_const
      have hg_deriv : ∀ (m : Fin 1 → ℤ) (y : ℝ),
          HasDerivAt (g m)
            ((-charCounterexampleRate m : ℂ) ^ (k + 1) *
              Complex.exp (-(charCounterexampleRate m : ℂ) * (clamp y : ℂ)) *
                charCounterexampleMode 0 m)
            y := by
        intro m y
        have hi : HasDerivAt (fun z : ℝ ↦ ∫ s in r₁..z,
            (-charCounterexampleRate m : ℂ) ^ (k + 1) *
              Complex.exp (-(charCounterexampleRate m : ℂ) * (clamp s : ℂ)) *
                charCounterexampleMode 0 m)
            ((-charCounterexampleRate m : ℂ) ^ (k + 1) *
              Complex.exp (-(charCounterexampleRate m : ℂ) * (clamp y : ℂ)) *
                charCounterexampleMode 0 m) y :=
          intervalIntegral.integral_hasDerivAt_right ((hterm_cont m).intervalIntegrable _ _)
            (hterm_cont m).aestronglyMeasurable.stronglyMeasurableAtFilter
            (hterm_cont m).continuousAt
        exact hi.const_add _
      have hu : Summable (fun m : Fin 1 → ℤ ↦
          Real.exp (-(charCounterexampleRate m * (t0 / 2))) *
            (charCounterexampleRate m ^ (k + 1) * ‖charCounterexampleMode 0 m‖)) :=
        charRate_pow_mul_exp_le ht0
      have hg_bound : ∀ (m : Fin 1 → ℤ) (y : ℝ),
          ‖(-charCounterexampleRate m : ℂ) ^ (k + 1) *
            Complex.exp (-(charCounterexampleRate m : ℂ) * (clamp y : ℂ)) *
              charCounterexampleMode 0 m‖ ≤
            Real.exp (-(charCounterexampleRate m * (t0 / 2))) *
              (charCounterexampleRate m ^ (k + 1) * ‖charCounterexampleMode 0 m‖) := by
        intro m y
        have hcy : r₁ ≤ clamp y := le_max_left r₁ y
        rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (charModeRate_nonneg m), Complex.norm_exp]
        have hre : (-(charCounterexampleRate m : ℂ) * (clamp y : ℂ)).re =
            -(charCounterexampleRate m * clamp y) := by
          simp [Complex.mul_re]
        rw [hre]
        have hexp_le : Real.exp (-(charCounterexampleRate m * clamp y)) ≤
            Real.exp (-(charCounterexampleRate m * (t0 / 2))) :=
          Real.exp_le_exp.mpr
            (neg_le_neg (mul_le_mul_of_nonneg_left hcy (charModeRate_nonneg m)))
        calc
          charCounterexampleRate m ^ (k + 1) * Real.exp (-(charCounterexampleRate m * clamp y)) *
              ‖charCounterexampleMode 0 m‖
            ≤ charCounterexampleRate m ^ (k + 1) *
                Real.exp (-(charCounterexampleRate m * (t0 / 2))) *
                ‖charCounterexampleMode 0 m‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (charModeRate_nonneg m) _))
                (norm_nonneg _)
          _ = Real.exp (-(charCounterexampleRate m * (t0 / 2))) *
                (charCounterexampleRate m ^ (k + 1) * ‖charCounterexampleMode 0 m‖) := by ring
      have hg_sum0 : Summable (fun m : Fin 1 → ℤ ↦ g m r₁) := by
        have h1 : Summable (fun m : Fin 1 → ℤ ↦
            Real.exp (-(charCounterexampleRate m * (t0 / 2))) *
              (charCounterexampleRate m ^ k * ‖charCounterexampleMode 0 m‖)) :=
          charRate_pow_mul_exp_le ht0
        refine Summable.of_norm_bounded h1 fun m ↦ ?_
        simp only [g, intervalIntegral.integral_same, add_zero, f]
        rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (charModeRate_nonneg m), Complex.norm_exp]
        have hre : (-(charCounterexampleRate m : ℂ) * (r₁ : ℂ)).re =
            -(charCounterexampleRate m * (t0 / 2)) := by
          simp [Complex.mul_re, r₁]
        rw [hre]; exact le_of_eq (by ring)
      have htsum_d := hasDerivAt_tsum hu hg_deriv hg_bound hg_sum0 t
      have hg_eq : ∀ (m : Fin 1 → ℤ) (s : ℝ), r₁ ≤ s → g m s = f m s := by
        intro m s hs
        dsimp only [g]
        have hf_cont : Continuous (f m) := by
          dsimp only [f]
          exact (continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))).mul continuous_const
        have hf_deriv : ∀ x : ℝ, HasDerivAt (f m)
            ((-charCounterexampleRate m : ℂ) ^ (k + 1) *
              Complex.exp (-(charCounterexampleRate m : ℂ) * (x : ℂ)) *
                charCounterexampleMode 0 m) x := by
          intro x
          have h1 : HasDerivAt (fun y : ℝ ↦ -(charCounterexampleRate m : ℂ) * (y : ℂ))
              (-(charCounterexampleRate m : ℂ)) x := by
            simpa [mul_one] using
              (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-(charCounterexampleRate m : ℂ))
          have h2 := ((h1.cexp.const_mul ((-charCounterexampleRate m : ℂ) ^ k)).mul_const
            (charCounterexampleMode 0 m))
          refine h2.congr_deriv ?_
          rw [pow_succ]; ring
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hf_cont.continuousOn
          (fun x hx ↦ by
            have hcl : clamp x = x := max_eq_right hx.1.le
            rw [hcl]; exact hf_deriv x)
          ((hterm_cont m).intervalIntegrable r₁ s)
        rw [hftc, add_sub_cancel]
      have hev : (fun s : ℝ ↦ ∑' m : Fin 1 → ℤ, g m s) =ᶠ[𝓝 t]
          iteratedDeriv k (fun s : ℝ ↦ charCounterexampleSol 0 0 s) := by
        filter_upwards [(isOpen_Ioi.mem_nhds ht)] with s hs
        rw [ih s hs]
        exact tsum_congr fun m ↦ hg_eq m s hs.le
      have hd := (htsum_d.congr_of_eventuallyEq hev.symm).deriv
      have hcl_t : clamp t = t := max_eq_right ht.le
      rw [hcl_t] at hd
      rw [iteratedDeriv_succ, hd]
  exact heq n t0 (half_lt_self ht0)

private lemma charSol_iteratedDeriv_lower_bound {t0 : ℝ} (ht0 : 0 < t0) (n k : ℕ) (hk : 1 ≤ k) :
    Real.exp (-(k : ℝ) - charCounterexampleRate (fun _ ↦ (k : ℤ)) * t0) * ((k : ℝ) ^ (4 * n)) ≤
      ‖iteratedDeriv n (fun s : ℝ ↦ charCounterexampleSol 0 0 s) t0‖ := by
  let m₀ : Fin 1 → ℤ := fun _ ↦ (k : ℤ)
  have heq := iteratedDeriv_charSol_zero ht0 n
  have hsum : Summable (fun m : Fin 1 → ℤ ↦
      ((-1 : ℂ) ^ n * ((-charCounterexampleRate m : ℂ) ^ n *
        Complex.exp (-(charCounterexampleRate m : ℂ) * (t0 : ℂ)) *
          charCounterexampleMode 0 m))) := by
    refine Summable.mul_left ((-1 : ℂ) ^ n)
      (Summable.of_norm_bounded (charRate_pow_mul_exp_le (n := n) ht0) fun m ↦ ?_)
    rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (charModeRate_nonneg m), Complex.norm_exp]
    have hre : (-(charCounterexampleRate m : ℂ) * (t0 : ℂ)).re =
        -(charCounterexampleRate m * t0) := by
      simp [Complex.mul_re]
    rw [hre]
    have hexp_le : Real.exp (-(charCounterexampleRate m * t0)) ≤
        Real.exp (-(charCounterexampleRate m * (t0 / 2))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith)
        (charModeRate_nonneg m)))
    calc
      charCounterexampleRate m ^ n * Real.exp (-(charCounterexampleRate m * t0)) *
          ‖charCounterexampleMode 0 m‖
        ≤ charCounterexampleRate m ^ n * Real.exp (-(charCounterexampleRate m * (t0 / 2))) *
            ‖charCounterexampleMode 0 m‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (charModeRate_nonneg m) _))
            (norm_nonneg _)
      _ = Real.exp (-(charCounterexampleRate m * (t0 / 2))) *
            (charCounterexampleRate m ^ n * ‖charCounterexampleMode 0 m‖) := by ring
  have hre_nonneg : ∀ m : Fin 1 → ℤ,
      0 ≤ (((-1 : ℂ) ^ n * ((-charCounterexampleRate m : ℂ) ^ n *
        Complex.exp (-(charCounterexampleRate m : ℂ) * (t0 : ℂ)) *
          charCounterexampleMode 0 m))).re := by
    intro m
    have hmul_eq : (-1 : ℂ) ^ n * ((-charCounterexampleRate m : ℂ) ^ n *
        Complex.exp (-(charCounterexampleRate m : ℂ) * (t0 : ℂ)) * charCounterexampleMode 0 m) =
        ((charCounterexampleRate m ^ n * Real.exp (-(charCounterexampleRate m * t0)) : ℝ) : ℂ) *
          charCounterexampleMode 0 m := by
      have hneg : (-1 : ℂ) ^ n * (-charCounterexampleRate m : ℂ) ^ n =
          ((charCounterexampleRate m ^ n : ℝ) : ℂ) := by
        rw [← mul_pow]; simp
      have hexp : Complex.exp (-(charCounterexampleRate m : ℂ) * (t0 : ℂ)) =
          ((Real.exp (-(charCounterexampleRate m * t0)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; simp [mul_comm]
      calc
        (-1 : ℂ) ^ n * ((-charCounterexampleRate m : ℂ) ^ n *
            Complex.exp (-(charCounterexampleRate m : ℂ) * (t0 : ℂ)) *
              charCounterexampleMode 0 m)
          = ((-1 : ℂ) ^ n * (-charCounterexampleRate m : ℂ) ^ n) *
              Complex.exp (-(charCounterexampleRate m : ℂ) * (t0 : ℂ)) *
                charCounterexampleMode 0 m := by ring
        _ = ((charCounterexampleRate m ^ n * Real.exp (-(charCounterexampleRate m * t0)) : ℝ) : ℂ) *
              charCounterexampleMode 0 m := by rw [hneg, hexp]; push_cast; ring
    rw [hmul_eq, charCounterexampleMode_apply]
    by_cases hm : 1 ≤ m 0
    · simp only [hm, ↓reduceIte]
      have : (((charCounterexampleRate m ^ n *
          Real.exp (-(charCounterexampleRate m * t0)) : ℝ) : ℂ) *
          (Real.exp (-(m 0 : ℝ)) : ℂ)).re =
          charCounterexampleRate m ^ n * Real.exp (-(charCounterexampleRate m * t0)) *
            Real.exp (-(m 0 : ℝ)) := by
        norm_cast
      rw [this]
      exact mul_nonneg (mul_nonneg (pow_nonneg (charModeRate_nonneg m) n) (Real.exp_nonneg _))
        (Real.exp_nonneg _)
    · simp [hm]
  have hre_sum : Summable (fun m : Fin 1 → ℤ ↦
      (((-1 : ℂ) ^ n * ((-charCounterexampleRate m : ℂ) ^ n *
        Complex.exp (-(charCounterexampleRate m : ℂ) * (t0 : ℂ)) *
          charCounterexampleMode 0 m))).re) :=
    Complex.reCLM.summable hsum
  have hterm_m0 :
      (((-1 : ℂ) ^ n * ((-charCounterexampleRate m₀ : ℂ) ^ n *
        Complex.exp (-(charCounterexampleRate m₀ : ℂ) * (t0 : ℂ)) *
          charCounterexampleMode 0 m₀))).re =
        Real.exp (-(k : ℝ) - charCounterexampleRate m₀ * t0) * charCounterexampleRate m₀ ^ n := by
    have hmul_eq : (-1 : ℂ) ^ n * ((-charCounterexampleRate m₀ : ℂ) ^ n *
        Complex.exp (-(charCounterexampleRate m₀ : ℂ) * (t0 : ℂ)) *
          charCounterexampleMode 0 m₀) =
        ((charCounterexampleRate m₀ ^ n * Real.exp (-(charCounterexampleRate m₀ * t0)) : ℝ) : ℂ) *
          (Real.exp (-(k : ℝ)) : ℂ) := by
      have hneg : (-1 : ℂ) ^ n * (-charCounterexampleRate m₀ : ℂ) ^ n =
          ((charCounterexampleRate m₀ ^ n : ℝ) : ℂ) := by
        rw [← mul_pow]; simp
      have hexp : Complex.exp (-(charCounterexampleRate m₀ : ℂ) * (t0 : ℂ)) =
          ((Real.exp (-(charCounterexampleRate m₀ * t0)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; simp [mul_comm]
      have hm₀_val : charCounterexampleMode 0 m₀ = (Real.exp (-(k : ℝ)) : ℂ) := by
        rw [charCounterexampleMode_apply]
        have hk' : (1 : ℤ) ≤ m₀ 0 := by dsimp [m₀]; exact_mod_cast hk
        simp [m₀, hk']
      calc
        (-1 : ℂ) ^ n * ((-charCounterexampleRate m₀ : ℂ) ^ n *
            Complex.exp (-(charCounterexampleRate m₀ : ℂ) * (t0 : ℂ)) *
              charCounterexampleMode 0 m₀)
          = ((-1 : ℂ) ^ n * (-charCounterexampleRate m₀ : ℂ) ^ n) *
              Complex.exp (-(charCounterexampleRate m₀ : ℂ) * (t0 : ℂ)) *
                charCounterexampleMode 0 m₀ := by ring
        _ = ((charCounterexampleRate m₀ ^ n *
              Real.exp (-(charCounterexampleRate m₀ * t0)) : ℝ) : ℂ) *
              (Real.exp (-(k : ℝ)) : ℂ) := by
            rw [hneg, hexp, hm₀_val]; push_cast; ring
    rw [hmul_eq]
    have hre : (((charCounterexampleRate m₀ ^ n *
        Real.exp (-(charCounterexampleRate m₀ * t0)) : ℝ) : ℂ) *
        (Real.exp (-(k : ℝ)) : ℂ)).re =
        (charCounterexampleRate m₀ ^ n * Real.exp (-(charCounterexampleRate m₀ * t0))) *
          Real.exp (-(k : ℝ)) := by
      norm_cast
    rw [hre, sub_eq_add_neg, Real.exp_add]
    ring
  have hpow4 : (k : ℝ) ^ (4 * n) ≤ charCounterexampleRate m₀ ^ n := by
    have hge := charModeRate_ge_pow4 hk
    have hpow := pow_le_pow_left₀ (by positivity) hge n
    simpa [pow_mul, m₀] using hpow
  calc
    Real.exp (-(k : ℝ) - charCounterexampleRate m₀ * t0) * ((k : ℝ) ^ (4 * n))
      ≤ Real.exp (-(k : ℝ) - charCounterexampleRate m₀ * t0) * charCounterexampleRate m₀ ^ n :=
        mul_le_mul_of_nonneg_left hpow4 (Real.exp_nonneg _)
    _ = (((-1 : ℂ) ^ n * ((-charCounterexampleRate m₀ : ℂ) ^ n *
          Complex.exp (-(charCounterexampleRate m₀ : ℂ) * (t0 : ℂ)) *
            charCounterexampleMode 0 m₀))).re :=
        hterm_m0.symm
    _ ≤ ∑' m : Fin 1 → ℤ, (((-1 : ℂ) ^ n * ((-charCounterexampleRate m : ℂ) ^ n *
          Complex.exp (-(charCounterexampleRate m : ℂ) * (t0 : ℂ)) *
            charCounterexampleMode 0 m))).re :=
        hre_sum.le_tsum m₀ fun m _ ↦ hre_nonneg m
    _ = (((-1 : ℂ) ^ n * iteratedDeriv n (fun s : ℝ ↦ charCounterexampleSol 0 0 s) t0)).re := by
        rw [heq, ← tsum_mul_left, ← Complex.re_tsum hsum]
    _ ≤ ‖(-1 : ℂ) ^ n * iteratedDeriv n (fun s : ℝ ↦ charCounterexampleSol 0 0 s) t0‖ :=
        Complex.re_le_norm _
    _ = ‖iteratedDeriv n (fun s : ℝ ↦ charCounterexampleSol 0 0 s) t0‖ := by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- Any function `g : ℝ → ℂ` agreeing with `t ↦ charCounterexampleSol 0 0 t` on `(0, δ)` (`δ > 0`)
fails to be real-analytic at `t = 0`. -/
theorem apfc_not_spacetime_analytic_at_zero {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℂ}
    (hg : ∀ t ∈ Set.Ioo 0 δ, g t = charCounterexampleSol 0 0 t) :
    ¬ AnalyticAt ℝ g 0 := by
  intro hg_ana
  obtain ⟨r₀, hr₀, C₀, hC₀, B, hB_ge, hball⟩ :=
    TauCeti.PDE.exists_norm_iteratedFDeriv_le_factorial_of_analyticAt hg_ana
  let C : ℝ := C₀ + 1
  have hC_pos : 0 < C := by linarith
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge
  let r : NNReal := ⟨B⁻¹, inv_nonneg.mpr hB_pos.le⟩
  have hr_pos : 0 < r := by exact_mod_cast inv_pos.mpr hB_pos
  have hderiv_bd : ∀ n : ℕ,
      ‖iteratedDeriv n g 0‖ ≤ C * ((r : ℝ)⁻¹) ^ n * (Nat.factorial n : ℝ) := by
    intro n
    have h0 := hball n 0 (Metric.mem_ball_self hr₀)
    have hid : iteratedDeriv n g 0 = iteratedFDeriv ℝ n g 0 (fun _ : Fin n ↦ (1 : ℝ)) :=
      iteratedDeriv_eq_iteratedFDeriv
    rw [hid]
    have hnorm : ‖iteratedFDeriv ℝ n g 0 (fun _ : Fin n ↦ (1 : ℝ))‖ ≤
        ‖iteratedFDeriv ℝ n g 0‖ * ∏ _i : Fin n, ‖(1 : ℝ)‖ :=
      ContinuousMultilinearMap.le_opNorm _ _
    simp only [norm_one, Finset.prod_const_one, mul_one] at hnorm
    have hr_inv : (r : ℝ)⁻¹ = B := by change (B⁻¹)⁻¹ = B; rw [inv_inv]
    rw [hr_inv]
    have hCB : C₀ * B ^ n * (Nat.factorial n : ℝ) ≤ C * B ^ n * (Nat.factorial n : ℝ) := by
      have hC_le : C₀ ≤ C := by linarith
      gcongr
    exact (hnorm.trans h0).trans hCB
  have hlow : ∀ (n k : ℕ), 1 ≤ k →
      Real.exp (-(k : ℝ)) * ((k : ℝ) ^ (4 * n)) ≤ ‖iteratedDeriv n g 0‖ := by
    intro n k hk
    have hcd : ContDiffAt ℝ (n : ℕ) g 0 := hg_ana.contDiffAt
    have hcont_fderiv : ContinuousAt (iteratedFDeriv ℝ n g) 0 :=
      hcd.continuousAt_iteratedFDeriv le_rfl
    have heval : Continuous (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ℝ) ℂ ↦
        T (fun _ ↦ (1 : ℝ))) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ ℝ) ℂ (fun _ ↦ (1 : ℝ))).continuous
    have hcont_iter : ContinuousAt (iteratedDeriv n g) 0 := by
      have heq_f : iteratedDeriv n g =
          fun x ↦ iteratedFDeriv ℝ n g x (fun _ : Fin n ↦ (1 : ℝ)) := by
        ext x; exact iteratedDeriv_eq_iteratedFDeriv
      rw [heq_f]
      exact heval.continuousAt.comp hcont_fderiv
    have hnorm_tend : Filter.Tendsto (fun t : ℝ ↦ ‖iteratedDeriv n g t‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖iteratedDeriv n g 0‖) :=
      (continuous_norm.continuousAt.comp hcont_iter).tendsto.mono_left nhdsWithin_le_nhds
    have hlhs_tend : Filter.Tendsto
        (fun t : ℝ ↦ Real.exp (-(k : ℝ) - charCounterexampleRate (fun _ ↦ (k : ℤ)) * t) *
          ((k : ℝ) ^ (4 * n)))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-(k : ℝ)) * ((k : ℝ) ^ (4 * n)))) := by
      have hcont_l : Continuous (fun t : ℝ ↦
          Real.exp (-(k : ℝ) - charCounterexampleRate (fun _ ↦ (k : ℤ)) * t) *
            ((k : ℝ) ^ (4 * n))) :=
        (Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul continuous_id))).mul
          continuous_const
      simpa [mul_zero, sub_zero] using
        (hcont_l.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hev_le : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        Real.exp (-(k : ℝ) - charCounterexampleRate (fun _ ↦ (k : ℤ)) * t) *
          ((k : ℝ) ^ (4 * n)) ≤
          ‖iteratedDeriv n g t‖ := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
      have hloc : g =ᶠ[𝓝 t] fun s ↦ charCounterexampleSol 0 0 s :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hg
      rw [(hloc.iteratedDeriv n).eq_of_nhds]
      exact charSol_iteratedDeriv_lower_bound ht.1 n k hk
    exact le_of_tendsto_of_tendsto hlhs_tend hnorm_tend hev_le
  have hbound_all : ∀ (n k : ℕ), 1 ≤ k →
      Real.exp (-(k : ℝ)) * ((k : ℝ) ^ (4 * n)) ≤ C * ((r : ℝ)⁻¹) ^ n * (Nat.factorial n : ℝ) :=
    fun n k hk ↦ (hlow n k hk).trans (hderiv_bd n)
  have hdiag : ∀ m : ℕ, 1 ≤ m →
      ((r : ℝ) * (m : ℝ) ^ 3) ^ m ≤ C * Real.exp (m : ℝ) := by
    intro m hm1
    have hbm := hbound_all m m hm1
    have hfac_le : (Nat.factorial m : ℝ) ≤ (m : ℝ) ^ m := by
      exact_mod_cast Nat.factorial_le_pow m
    have hr_pos' : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr_pos
    have hmul_e : (m : ℝ) ^ (4 * m) ≤ C * Real.exp (m : ℝ) * ((r : ℝ)⁻¹) ^ m * (m : ℝ) ^ m := by
      have hexp_pos : 0 < Real.exp (m : ℝ) := Real.exp_pos _
      calc
        (m : ℝ) ^ (4 * m)
          = Real.exp (m : ℝ) * (Real.exp (-(m : ℝ)) * (m : ℝ) ^ (4 * m)) := by
            rw [← mul_assoc, Real.exp_neg, mul_inv_cancel₀ hexp_pos.ne', one_mul]
        _ ≤ Real.exp (m : ℝ) * (C * ((r : ℝ)⁻¹) ^ m * (Nat.factorial m : ℝ)) :=
            mul_le_mul_of_nonneg_left hbm hexp_pos.le
        _ ≤ Real.exp (m : ℝ) * (C * ((r : ℝ)⁻¹) ^ m * (m : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hfac_le (mul_nonneg hC_pos.le (by positivity)))
              hexp_pos.le
        _ = C * Real.exp (m : ℝ) * ((r : ℝ)⁻¹) ^ m * (m : ℝ) ^ m := by ring
    have hdiv_pos : 0 < ((r : ℝ)⁻¹) ^ m * (m : ℝ) ^ m := by positivity
    have hlhs_eq : (m : ℝ) ^ (4 * m) = ((r : ℝ) * (m : ℝ) ^ 3) ^ m *
        (((r : ℝ)⁻¹) ^ m * (m : ℝ) ^ m) := by
      calc
        (m : ℝ) ^ (4 * m) = (1 : ℝ) ^ m * (m : ℝ) ^ (3 * m + m) := by
          rw [one_pow, one_mul, show 4 * m = 3 * m + m by omega]
        _ = ((r : ℝ) * (r : ℝ)⁻¹) ^ m * (m : ℝ) ^ (3 * m + m) := by
          rw [mul_inv_cancel₀ hr_pos'.ne']
        _ = ((r : ℝ) * (m : ℝ) ^ 3) ^ m * (((r : ℝ)⁻¹) ^ m * (m : ℝ) ^ m) := by
          rw [pow_add]; ring
    rw [hlhs_eq, mul_assoc (C * Real.exp (m : ℝ))] at hmul_e
    exact le_of_mul_le_mul_right hmul_e hdiv_pos
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (((C + 1) * Real.exp 1) / (r : ℝ)))
  have hm1 : 1 ≤ m := by exact_mod_cast (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hm))
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hgt_rat : ((C + 1) * Real.exp 1) / (r : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hr_pos' : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr_pos
  have hm_cubed : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
    have h1 : (m : ℝ) ^ 1 ≤ (m : ℝ) ^ 3 := pow_le_pow_right₀ hm_ge1 (by norm_num)
    simpa using h1
  have hbase_lt : (C + 1) * Real.exp 1 < (r : ℝ) * (m : ℝ) ^ 3 := by
    have h1 : (C + 1) * Real.exp 1 < (r : ℝ) * (m : ℝ) := (div_lt_iff₀' hr_pos').mp hgt_rat
    exact h1.trans_le (mul_le_mul_of_nonneg_left hm_cubed hr_pos'.le)
  have hpow_lt : ((C + 1) * Real.exp 1) ^ m < ((r : ℝ) * (m : ℝ) ^ 3) ^ m :=
    pow_lt_pow_left₀ hbase_lt (by positivity) (by omega)
  have hC_le : C * Real.exp (m : ℝ) ≤ ((C + 1) * Real.exp 1) ^ m := by
    have hexp_m : Real.exp (m : ℝ) = Real.exp 1 ^ m := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hC1 : C ≤ (C + 1) ^ m := by
      have h1 : C + 1 ≤ (C + 1) ^ m := le_self_pow₀ (by linarith) (by omega)
      linarith
    rw [mul_pow, hexp_m]
    exact mul_le_mul_of_nonneg_right hC1 (pow_nonneg (Real.exp_nonneg 1) m)
  linarith [hdiag m hm1]

/-- Joint space-time real-analyticity of `charCounterexampleSol` fails at `(0, 0)`. -/
theorem apfc_spacetime_sol_not_analytic_at_zero :
    ¬ AnalyticAt ℝ (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ charCounterexampleSol 0 q.1 q.2)
      ((0 : EuclideanSpace ℝ (Fin 1)), (0 : ℝ)) := by
  intro hana
  let inrCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℝ :=
    ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) ℝ
  have hg_ana : AnalyticAt ℝ (fun t : ℝ ↦ charCounterexampleSol 0 0 t) 0 := by
    have hcomp := hana.comp (inrCLM.analyticAt 0)
    exact hcomp.congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact apfc_not_spacetime_analytic_at_zero zero_lt_one (fun _ _ ↦ rfl) hg_ana

/-- No classical solution `η` on `ℝ × (-δ, δ)` matching `charCounterexampleSol` on `ℝ × (0, δ)`
(for example via forward uniqueness from `t = 0`) can be jointly real-analytic at `(0, 0)`. -/
theorem apfc_no_analytic_solution_across_zero {δ : ℝ} (hδ : 0 < δ)
    {η : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ → ℂ}
    (hmatch : ∀ r t, t ∈ Set.Ioo 0 δ → η 0 r t = charCounterexampleSol 0 r t) :
    ¬ AnalyticAt ℝ (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ η 0 q.1 q.2)
      ((0 : EuclideanSpace ℝ (Fin 1)), (0 : ℝ)) := by
  intro hana
  let inrCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℝ :=
    ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) ℝ
  have hg_ana : AnalyticAt ℝ (fun t : ℝ ↦ η 0 0 t) 0 := by
    have hcomp := hana.comp (inrCLM.analyticAt 0)
    exact hcomp.congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact apfc_not_spacetime_analytic_at_zero hδ (fun t ht ↦ hmatch 0 t ht) hg_ana

/-! ### Section 4: Assumption 1 (`ApfcPosTimeAnalytic`), Equilibrium Solutions, and Blow-Up -/

/-- Assumption 1 (`assumption`): `η` remains jointly real-analytic in space and time `(r, t)` on
`ℝ^d × (0, ∞)`. -/
def ApfcPosTimeAnalytic {d M : ℕ} (η : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ) : Prop :=
  ∀ j : Fin M, AnalyticOnNhd ℝ
    (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ η j q.1 q.2) (Set.univ ×ˢ Set.Ioi 0)

theorem apfcPosTimeAnalytic_def {d M : ℕ} (η : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ) :
    ApfcPosTimeAnalytic η = ∀ j : Fin M, AnalyticOnNhd ℝ
      (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ η j q.1 q.2) (Set.univ ×ˢ Set.Ioi 0) := by
  rfl

@[simp]
theorem apfcPosTimeAnalytic_iff {d M : ℕ} (η : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ) :
    ApfcPosTimeAnalytic η ↔ ∀ j : Fin M, AnalyticOnNhd ℝ
      (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ η j q.1 q.2) (Set.univ ×ˢ Set.Ioi 0) := by
  rfl

/-- Global `t > 0` analyticity (Assumption 1) holds unconditionally in the linear dissipative
regime (`0 ≤ Bₓ`, `v = 0`, `δf^s / δη_j* = 0`) for every `2π`-periodic real-analytic initial
datum. -/
theorem apfcPosTimeAnalytic_of_linear_dissipative {p : PfcCoefficients} (hbX : 0 ≤ p.bX)
    (hv : p.coeffV = 0) {d M : ℕ} {S : CrystalSymmetry d M}
    (hsym : ∀ j z, S.symVarDeriv p j z = 0)
    {η₀ : Fin M → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ j, IsTwoPiPeriodic (η₀ j))
    (hana : ∀ j, AnalyticOnNhd ℝ (η₀ j) Set.univ) :
    ∃ η : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ,
      (∀ j r, η j r 0 = η₀ j r) ∧
      (∀ j, ∀ t : ℝ, 0 ≤ t → IsTwoPiPeriodic (fun r ↦ η j r t)) ∧
      IsApfcSolutionOn p S Set.univ (Set.Ici 0) η ∧
      ApfcPosTimeAnalytic η := by
  have hex : ∀ j : Fin M, ∃ σ > 0, WienerSummable σ (torusFourierCoeff (η₀ j)) ∧
      ∀ r : EuclideanSpace ℝ (Fin d), fourierEval (torusFourierCoeff (η₀ j)) r = η₀ j r :=
    fun j ↦ exists_wienerSummable_torusFourierCoeff_of_analytic (hper j) (hana j)
  by_cases hM : M = 0
  · subst hM
    refine ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, ?_, ?_⟩
    · rw [isApfcSolutionOn_iff]; intro j; exact Fin.elim0 j
    · rw [apfcPosTimeAnalytic_iff]; intro j; exact Fin.elim0 j
  · let _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hM)
    choose σj hσj_pos hc₀ hη₀_eval using hex
    let σ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty σj
    have hσ₀_pos : 0 < σ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦ hσj_pos j
    have hc₀_unif : ∀ j : Fin M, WienerSummable σ₀ (torusFourierCoeff (η₀ j)) :=
      fun j ↦ (hc₀ j).mono (Finset.inf'_le σj (Finset.mem_univ j))
    let η : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ := fun j r t ↦
      fourierEval
        (fun m ↦ Complex.exp (-(apfcDecayRate p (S.wavevec j) m : ℂ) * (t : ℂ)) *
          torusFourierCoeff (η₀ j) m) r
    refine ⟨η, ?_, ?_, ?_, ?_⟩
    · intro j r
      dsimp only [η]
      simpa using hη₀_eval j r
    · intro j t _
      exact isTwoPiPeriodic_fourierEval _
    · exact linear_dissipative_isApfcSolutionOn hbX hv hsym hσ₀_pos hc₀_unif
    · rw [apfcPosTimeAnalytic_iff]
      exact linear_dissipative_analyticOnNhd hbX S hσ₀_pos hc₀_unif

/-- Constant-in-space-and-time 2D triangular equilibrium solution
`η_j(r, t) = triEquilibriumAmp benchmarkPfc`. -/
noncomputable def triEquilibriumSol : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ → ℂ :=
  fun _ _ _ ↦ (triEquilibriumAmp benchmarkPfc : ℂ)

theorem triEquilibriumSol_def :
    triEquilibriumSol = fun _ _ _ ↦ (triEquilibriumAmp benchmarkPfc : ℂ) := by
  rfl

theorem triEquilibriumSol_isApfcSolutionOn :
    IsApfcSolutionOn benchmarkPfc triCrystalSymmetry Set.univ (Set.Ici 0) triEquilibriumSol := by
  have hv : benchmarkPfc.coeffV ≠ 0 := by simp [benchmarkPfc_coeffV]
  have hdisc : 15 * benchmarkPfc.coeffV * benchmarkPfc.bZero ≤ benchmarkPfc.gamma ^ 2 := by
    simp [benchmarkPfc_coeffV, benchmarkPfc_bZero, benchmarkPfc_gamma]; norm_num
  rw [isApfcSolutionOn_iff]
  intro j
  refine ⟨fun _ _ ↦ contDiffOn_const, fun r _ t _ ↦ ?_⟩
  have hderiv : HasDerivWithinAt (fun s : ℝ ↦ triEquilibriumSol j r s) 0 (Set.Ici 0) t := by
    simpa [triEquilibriumSol_def] using
      (hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (triEquilibriumAmp benchmarkPfc : ℂ))
  have hrhs0 : apfcRhs benchmarkPfc triCrystalSymmetry
      (fun l x ↦ triEquilibriumSol l x t) j r = 0 := by
    rw [apfcRhs_apply]
    change -((‖triCrystalSymmetry.wavevec j‖ ^ 2 : ℝ) : ℂ) *
      apfcVarDeriv benchmarkPfc triCrystalSymmetry
        (fun _ _ ↦ (triEquilibriumAmp benchmarkPfc : ℂ)) j r = 0
    rw [apfcVarDeriv_triCrystalSymmetry_equilibriumAmp benchmarkPfc hv hdisc j r, mul_zero]
  rwa [hrhs0]

theorem triEquilibriumSol_analytic : ApfcPosTimeAnalytic triEquilibriumSol := by
  rw [apfcPosTimeAnalytic_iff]
  intro j
  simp only [triEquilibriumSol_def]
  exact analyticOnNhd_const

/-- Constant-in-space-and-time 3D BCC equilibrium solution
`η_j(r, t) = bccEquilibriumAmp benchmarkPfc`. -/
noncomputable def bccEquilibriumSol : Fin 6 → EuclideanSpace ℝ (Fin 3) → ℝ → ℂ :=
  fun _ _ _ ↦ (bccEquilibriumAmp benchmarkPfc : ℂ)

theorem bccEquilibriumSol_def :
    bccEquilibriumSol = fun _ _ _ ↦ (bccEquilibriumAmp benchmarkPfc : ℂ) := by
  rfl

theorem bccEquilibriumSol_isApfcSolutionOn :
    IsApfcSolutionOn benchmarkPfc bccCrystalSymmetry Set.univ (Set.Ici 0) bccEquilibriumSol := by
  have hv : benchmarkPfc.coeffV ≠ 0 := by simp [benchmarkPfc_coeffV]
  have hdisc : 45 * benchmarkPfc.coeffV * benchmarkPfc.bZero ≤ 4 * benchmarkPfc.gamma ^ 2 := by
    simp [benchmarkPfc_coeffV, benchmarkPfc_bZero, benchmarkPfc_gamma]; norm_num
  rw [isApfcSolutionOn_iff]
  intro j
  refine ⟨fun _ _ ↦ contDiffOn_const, fun r _ t _ ↦ ?_⟩
  have hderiv : HasDerivWithinAt (fun s : ℝ ↦ bccEquilibriumSol j r s) 0 (Set.Ici 0) t := by
    simpa [bccEquilibriumSol_def] using
      (hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (bccEquilibriumAmp benchmarkPfc : ℂ))
  have hrhs0 : apfcRhs benchmarkPfc bccCrystalSymmetry
      (fun l x ↦ bccEquilibriumSol l x t) j r = 0 := by
    rw [apfcRhs_apply]
    change -((‖bccCrystalSymmetry.wavevec j‖ ^ 2 : ℝ) : ℂ) *
      apfcVarDeriv benchmarkPfc bccCrystalSymmetry
        (fun _ _ ↦ (bccEquilibriumAmp benchmarkPfc : ℂ)) j r = 0
    rw [apfcVarDeriv_bccCrystalSymmetry_equilibriumAmp benchmarkPfc hv hdisc j r, mul_zero]
  rwa [hrhs0]

theorem bccEquilibriumSol_analytic : ApfcPosTimeAnalytic bccEquilibriumSol := by
  rw [apfcPosTimeAnalytic_iff]
  intro j
  simp only [bccEquilibriumSol_def]
  exact analyticOnNhd_const

/-- Negative-quartic parameter choice `(B₀, Bₓ, γ, v) = (0, 1, 0, -1/3)` demonstrating finite-time
blow-up when the dissipative quartic sign `v ≥ 0` in Remark 3 is violated. -/
noncomputable def blowupPfc : PfcCoefficients :=
  ⟨0, 1, 0, -(1 / 3)⟩

theorem blowupPfc_def : blowupPfc = ⟨0, 1, 0, -(1 / 3)⟩ := by rfl

/-- Single-mode 1D symmetry `(d = 1, M = 1, k₀ = e₀, f^s = 0)` used for finite-time blow-up. -/
noncomputable def blowupSymmetry : CrystalSymmetry 1 1 :=
  charCounterexampleSymmetry

/-- Explicit spatially homogeneous blow-up solution `η₀(r, t) = (1 - 2t)^{-1/2}` on `[0, 1/2)`. -/
noncomputable def blowupSol : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ → ℂ :=
  fun _ _ t ↦ ((Real.sqrt (1 - 2 * t))⁻¹ : ℂ)

theorem blowupSol_def : blowupSol = fun _ _ (t : ℝ) ↦ ((Real.sqrt (1 - 2 * t))⁻¹ : ℂ) := by
  rfl

theorem blowupSol_isApfcSolutionOn :
    IsApfcSolutionOn blowupPfc blowupSymmetry Set.univ (Set.Ico 0 (1 / 2)) blowupSol := by
  rw [isApfcSolutionOn_iff]
  intro j
  obtain rfl : j = 0 := Subsingleton.elim j 0
  refine ⟨fun _ _ ↦ contDiffOn_const, fun r _ t ht ↦ ?_⟩
  have h12 : 0 < 1 - 2 * t := by linarith [ht.2]
  have hs_ne : Real.sqrt (1 - 2 * t) ≠ 0 := (Real.sqrt_pos.mpr h12).ne'
  have hd_lin : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)).congr_deriv (by ring)
  have hd_sqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - 2 * s))
      ((1 / (2 * Real.sqrt (1 - 2 * t))) * (-2)) t :=
    (Real.hasDerivAt_sqrt h12.ne').comp t hd_lin
  have hd_inv : HasDerivAt (fun s : ℝ ↦ (Real.sqrt (1 - 2 * s))⁻¹)
      (-((1 / (2 * Real.sqrt (1 - 2 * t))) * (-2)) / (Real.sqrt (1 - 2 * t)) ^ 2) t :=
    hd_sqrt.inv hs_ne
  have hderiv_val : -((1 / (2 * Real.sqrt (1 - 2 * t))) * (-2)) / (Real.sqrt (1 - 2 * t)) ^ 2 =
      ((Real.sqrt (1 - 2 * t))⁻¹) ^ 3 := by
    field_simp [hs_ne]
  have hd_c : HasDerivWithinAt (fun s : ℝ ↦ blowupSol 0 r s)
      ((((Real.sqrt (1 - 2 * t))⁻¹) ^ 3 : ℝ) : ℂ) (Set.Ico 0 (1 / 2)) t := by
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd_inv).hasDerivWithinAt
      (s := Set.Ico 0 (1 / 2))
    have heq : (fun s : ℝ ↦ Complex.ofRealCLM ((Real.sqrt (1 - 2 * s))⁻¹)) =
        fun s : ℝ ↦ blowupSol 0 r s := by
      ext s; simp [blowupSol_def, Complex.ofRealCLM_apply]
    dsimp only [Function.comp_def] at h1
    rw [heq] at h1
    refine h1.congr_deriv ?_
    rw [Complex.ofRealCLM_apply, hderiv_val]
  have hrhs_val : apfcRhs blowupPfc blowupSymmetry (fun l x ↦ blowupSol l x t) 0 r =
      ((((Real.sqrt (1 - 2 * t))⁻¹) ^ 3 : ℝ) : ℂ) := by
    have hsig : apfcSigmaOp (blowupSymmetry.wavevec 0)
        (apfcSigmaOp (blowupSymmetry.wavevec 0) (fun x ↦ blowupSol 0 x t)) r = 0 :=
      apfcSigmaOp_iter_two_const (blowupSymmetry.wavevec 0)
        (blowupSol 0 r t) r
    have hk : ‖blowupSymmetry.wavevec 0‖ = 1 := by
      rw [blowupSymmetry, charCounterexampleSymmetry_wavevec]; simp
    have hamp : amplitudeSq (fun l : Fin 1 ↦ blowupSol l r t) =
        2 * ((Real.sqrt (1 - 2 * t))⁻¹) ^ 2 := by
      rw [amplitudeSq_apply]
      simp [blowupSol_def, Complex.norm_real, Real.norm_eq_abs]
    have hsym : blowupSymmetry.symVarDeriv blowupPfc 0 (fun l : Fin 1 ↦ blowupSol l r t) = 0 := by
      rfl
    rw [apfcRhs_apply, apfcVarDeriv_apply, hk, hsig, hamp, hsym]
    simp only [blowupSol_def, blowupPfc_def, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    push_cast
    ring
  rw [← hrhs_val] at hd_c
  exact hd_c

theorem blowupSol_tendsto_atTop :
    Filter.Tendsto (fun t : ℝ ↦ ‖blowupSol 0 0 t‖) (𝓝[<] (1 / 2 : ℝ)) Filter.atTop := by
  have hnorm : (fun t : ℝ ↦ ‖blowupSol 0 0 t‖) = fun t : ℝ ↦ (Real.sqrt (1 - 2 * t))⁻¹ := by
    ext t
    dsimp only [blowupSol]
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [hnorm]
  refine tendsto_inv_nhdsGT_zero.comp ?_
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun t : ℝ ↦ Real.sqrt (1 - 2 * t)) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).sqrt
    have h0 : Real.sqrt (1 - 2 * (1 / 2 : ℝ)) = 0 := by norm_num
    have htend : Filter.Tendsto (fun t : ℝ ↦ Real.sqrt (1 - 2 * t)) (𝓝 (1 / 2 : ℝ)) (𝓝 0) := by
      simpa [h0] using hcont.tendsto (1 / 2 : ℝ)
    exact htend.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t < 1 / 2 := ht
    exact Real.sqrt_pos.mpr (by linarith)

/-- No spatially homogeneous classical solution on `[0, 1/2]` with `η(0, 0) = 1` can exist in
the `v = -1/3` negative-quartic regime (because `w(t) = ‖η(0, t)‖²` satisfies `w' = 2 w²`, forcing
`(w(t))⁻¹ = 1 - 2t` on `[0, 1/2]` and `0 = (w(1/2))⁻¹ > 0`, contradiction). -/
theorem blowupSol_no_classical_extension :
    ¬ ∃ η : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ → ℂ,
      η 0 0 0 = 1 ∧
      (∀ r t, η 0 r t = η 0 0 t) ∧
      IsApfcSolutionOn blowupPfc blowupSymmetry Set.univ (Set.Icc 0 (1 / 2)) η := by
  rintro ⟨η, h0, hconst, hsol⟩
  rw [isApfcSolutionOn_iff] at hsol
  have hderiv := (hsol 0).2 0 trivial
  let z : ℝ → ℂ := fun t ↦ η 0 0 t
  have hz_deriv : ∀ t ∈ Set.Icc 0 (1 / 2 : ℝ),
      HasDerivWithinAt z ((z t) * (‖z t‖ ^ 2 : ℂ)) (Set.Icc 0 (1 / 2 : ℝ)) t := by
    intro t ht
    have ht_deriv := hderiv t ht
    have heq_rhs : apfcRhs blowupPfc blowupSymmetry (fun l x ↦ η l x t) 0 0 =
        z t * (‖z t‖ ^ 2 : ℂ) := by
      have hsig : apfcSigmaOp (blowupSymmetry.wavevec 0)
          (apfcSigmaOp (blowupSymmetry.wavevec 0) (fun x ↦ η 0 x t)) 0 = 0 := by
        have hx : (fun y ↦ η 0 y t) = fun _ ↦ z t := by ext y; exact hconst y t
        rw [hx]
        exact apfcSigmaOp_iter_two_const (blowupSymmetry.wavevec 0) (z t) 0
      have hk : ‖blowupSymmetry.wavevec 0‖ = 1 := by
        rw [blowupSymmetry, charCounterexampleSymmetry_wavevec]; simp
      have hamp : amplitudeSq (fun l : Fin 1 ↦ η l 0 t) = 2 * ‖z t‖ ^ 2 := by
        rw [amplitudeSq_apply]; simp [z]
      have hnorm0 : ‖η 0 0 t‖ ^ 2 = ‖z t‖ ^ 2 := rfl
      have hsym : blowupSymmetry.symVarDeriv blowupPfc 0 (fun l : Fin 1 ↦ η l 0 t) = 0 := by rfl
      have hz_eq : η 0 0 t = z t := rfl
      rw [apfcRhs_apply, apfcVarDeriv_apply, hk, hsig, hamp, hnorm0, hsym, hz_eq]
      simp only [blowupPfc_def]
      push_cast
      ring
    rwa [heq_rhs] at ht_deriv
  let w : ℝ → ℝ := fun t ↦ ‖z t‖ ^ 2
  have hw_deriv : ∀ t ∈ Set.Icc 0 (1 / 2 : ℝ),
      HasDerivWithinAt w (2 * w t ^ 2) (Set.Icc 0 (1 / 2 : ℝ)) t := by
    intro t ht
    have hre_d : HasDerivWithinAt (fun s : ℝ ↦ (z s).re) ((z t).re * ‖z t‖ ^ 2)
        (Set.Icc 0 (1 / 2 : ℝ)) t := by
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hz_deriv t ht)
      refine h1.congr_deriv ?_
      simp [Complex.reCLM_apply, Complex.mul_re, ← Complex.ofReal_pow]
    have him_d : HasDerivWithinAt (fun s : ℝ ↦ (z s).im) ((z t).im * ‖z t‖ ^ 2)
        (Set.Icc 0 (1 / 2 : ℝ)) t := by
      have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t (hz_deriv t ht)
      refine h1.congr_deriv ?_
      simp [Complex.imCLM_apply, Complex.mul_im, ← Complex.ofReal_pow]
    have hw_eq : w = fun s : ℝ ↦ (z s).re * (z s).re + (z s).im * (z s).im := by
      ext s; dsimp [w]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [hw_eq]
    refine ((hre_d.mul hre_d).add (him_d.mul him_d)).congr_deriv ?_
    have hnsq : (z t).re * (z t).re + (z t).im * (z t).im = ‖z t‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    dsimp [w]
    rw [← hnsq]
    ring
  have hw0 : w 0 = 1 := by simp [w, z, h0]
  have hw_cont : ContinuousOn w (Set.Icc 0 (1 / 2 : ℝ)) := fun t ht ↦
    (hw_deriv t ht).continuousWithinAt
  have hw_mono : MonotoneOn w (Set.Icc 0 (1 / 2 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2 : ℝ)) hw_cont ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hw_deriv x ⟨hx.1.le, hx.2.le⟩).differentiableWithinAt.mono interior_subset
    · intro x hx
      rw [interior_Icc] at hx
      have hxd := (hw_deriv x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
      rw [hxd.deriv]
      positivity
  have hw_pos : ∀ t ∈ Set.Icc 0 (1 / 2 : ℝ), 0 < w t := fun t ht ↦ by
    have h1 := hw_mono ⟨le_rfl, by norm_num⟩ ht ht.1
    linarith [hw0]
  let q : ℝ → ℝ := fun t ↦ (w t)⁻¹ + 2 * t
  have hq_deriv : ∀ t ∈ Set.Icc 0 (1 / 2 : ℝ),
      HasDerivWithinAt q 0 (Set.Icc 0 (1 / 2 : ℝ)) t := by
    intro t ht
    have hinv := (hw_deriv t ht).inv (hw_pos t ht).ne'
    have h2t : HasDerivWithinAt (fun s : ℝ ↦ 2 * s) 2 (Set.Icc 0 (1 / 2 : ℝ)) t :=
      ((hasDerivAt_id t).const_mul 2).hasDerivWithinAt.congr_deriv (by ring)
    have hadd := hinv.add h2t
    have h0' : -(2 * w t ^ 2) / w t ^ 2 + 2 = 0 := by
      have hwne : w t ≠ 0 := (hw_pos t ht).ne'
      field_simp [hwne]
      ring
    rwa [h0'] at hadd
  have hq_const : q (1 / 2 : ℝ) = q 0 := by
    refine constant_of_has_deriv_right_zero (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      (fun t ht ↦ (hq_deriv t ht).continuousWithinAt) (fun x hx ↦ ?_)
      (1 / 2 : ℝ) ⟨by norm_num, le_rfl⟩
    have hx_mem : x ∈ Set.Icc 0 (1 / 2 : ℝ) := ⟨hx.1, hx.2.le⟩
    refine (hq_deriv x hx_mem).mono_of_mem_nhdsWithin ?_
    exact Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici x) (Iio_mem_nhds hx.2))
      fun y hy ↦ ⟨hx.1.trans hy.1, hy.2.le⟩
  have hw_half_pos : 0 < w (1 / 2 : ℝ) := hw_pos (1 / 2 : ℝ) ⟨by norm_num, le_rfl⟩
  dsimp [q] at hq_const
  rw [hw0] at hq_const
  have hinv_zero : (w (1 / 2 : ℝ))⁻¹ = 0 := by linarith
  exact (inv_pos.mpr hw_half_pos).ne' hinv_zero

end Papers.arxiv_2410_22720
