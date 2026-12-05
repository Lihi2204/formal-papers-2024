module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurizio Ceseri, Roberto Natalini, Mario
   Pezzella, "An Integro-Differential Model of Cadmium Yellow Photodegradation",
   arXiv:2411.06997v2, https://arxiv.org/abs/2411.06997v2, DOI: https://doi.org/10.1137/24m1709704.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06997.PredictorCorrector

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2411_06997.WellPosedness

/-!
# Counterexamples for Errata in the Cadmium Yellow Photodegradation Model and Discretization

Compiling counterexamples under standard Lean axioms establishing the four errata in Sections 2
and 3 of Maurizio Ceseri, Roberto Natalini, and Mario Pezzella, *An Integro-differential Model of
Cadmium Yellow Photodegradation*
(`Ceseri_Natalini_Pezzella_Preprint.tex`). Every counterexample
satisfies all remaining original hypotheses of the informal claim it refutes.

## Main declarations

- **Erratum 1 (dimensional-to-dimensionless Beer–Lambert discrepancy)**:
  `exists_isDimSolution_not_isDimSolutionLiteral`.
- **Erratum 2 (time-monotonicity sign hypothesis and zero-irradiance accumulator)**:
  `exists_not_antitone_pcLiteralSol`,
  `pcGamma_zero_irradiance`,
  `pcLiteralGamma_zero_irradiance`.
- **Erratum 3 (first-order surface boundary error of the literal Predictor–Corrector scheme)**:
  `exists_contDiff_not_pcLiteralSol_quadratic_bound`.
- **Erratum 4 ($C^1$ quadrature barrier for the repaired Predictor–Corrector scheme)**:
  `exists_contDiff_one_irradiance_not_pcSol_quadratic_bound`,
  `exists_contDiff_one_absorpG_not_pcSol_quadratic_bound`.

## Source correspondence

- Section 2 (`\label{sec:M_Model}`, `\eqref{eq:5}`, `line 172`) and Subsection 2.1
  (`\label{subsec:Adim_Model}`, `\eqref{eqref:parametri_ADIM}`,
  `\eqref{eq:Continuous_model:ADIM}`–`\eqref{eq:Adimensional_I}`, `lines 185–214`): dimensional
  vs. dimensionless equations (`exists_isDimSolution_not_isDimSolutionLiteral`).
- Section 3 (`\label{sec:Num_Method}`, `\eqref{eq:PC method ADIM}`, `lines 227–240`; positivity
  and monotonicity theorem and proof, `lines 244–249`): literal Predictor–Corrector monotonicity
  and accumulator positivity (`exists_not_antitone_pcLiteralSol`, `pcGamma_zero_irradiance`,
  `pcLiteralGamma_zero_irradiance`).
- Subsection 3.1 (Theorem `\ref{thm:convergence}`, `lines 254–260`): global second-order error
  bound $\Theta (\Delta z^2 + \Delta t^2 + \Delta\lambda^2)$
  (`exists_contDiff_not_pcLiteralSol_quadratic_bound`,
  `exists_contDiff_one_irradiance_not_pcSol_quadratic_bound`,
  `exists_contDiff_one_absorpG_not_pcSol_quadratic_bound`).

## Formalization notes

- **Note 1 (spurious $\mu$ in Equation (2.2), `line 172`)**: Inserting $\mu$ inside the
  dimensional Beer–Lambert exponential before $\mu = L c^{\mathrm{ref}}
  \varepsilon_g^{\mathrm{ref}}$ is defined in Equation (2.3) (`line 187`) causes
  literal rescaling to produce attenuation $\mu^2$ rather than $\mu$. Whenever $\mu \ne 1$
  (witnessed at $\mu = 2$ with strictly positive physical scales and constant positive
  real-analytic profiles), the classical solution of `IsDimSolution` rescales to
  `IsContinuousSolution` with parameter $\mu$ yet fails `IsDimSolutionLiteral`
  (`exists_isDimSolution_not_isDimSolutionLiteral`).
- **Note 2 (missing sign hypothesis $\xi w(z_j) \ge 0$ and strict inequality typo
  $\gamma_{n+1}^j > 0$ in Theorem 3.1, `lines 244–249`)**: Assuming only $I(\lambda) \ge 0$ on
  $[0, 1]$ allows
  $\xi w(z_j) < 0$, for which `pcLiteralSol` strictly increases in time
  (`exists_not_antitone_pcLiteralSol`). Furthermore, $I \equiv 0$ satisfies $I(\lambda) \ge 0$ on
  $[0, 1]$ while yielding $\gamma_{n+1}^j = 0$ (`pcGamma_zero_irradiance`,
  `pcLiteralGamma_zero_irradiance`), refuting the proof's strict claim $\gamma_{n+1}^j > 0$
  (`line 248`).
- **Note 3 (degenerate $j = 0$ spatial sum in Equation (3.2), `lines 231–232`,
  breaking Theorem 3.2)**: At $j = 0$, the literal formula
  $(\Delta z / 2)(c_n^0 + 2 \sum_{r=1}^{j-1} c_n^r + c_n^j)$ evaluates to $\Delta z \cdot c_n^0$
  instead of $0$, creating an $\Omega(\Delta z)$ surface error that prevents quadratic convergence
  of `pcLiteralSol` even for constant strictly positive real-analytic data
  (`exists_contDiff_not_pcLiteralSol_quadratic_bound`).
- **Note 4 (insufficient $C^1$ regularity in Theorem 3.2, `lines 254–260`)**:
  Even after repairing the $j = 0$ boundary sum (`pcSol`), $I \in C^1([0, 1])$ does not yield an
  $O(\Delta z^2 + \Delta t^2 + \Delta\lambda^2)$ error bound: a periodic lacunary $C^1$ profile
  produces an $\Omega(\Delta\lambda^{3/2})$ trapezoidal quadrature error along $N_\lambda = 4^m$,
  refuting quadratic convergence both when $I \in C^1([0, 1])$ with constant positive real-analytic
  $w, \varepsilon_\nu, \varepsilon_g$ (`exists_contDiff_one_irradiance_not_pcSol_quadratic_bound`)
  and when $I, w, \varepsilon_\nu$ are constant real-analytic while $\varepsilon_g \in C^1([0, 1])$
  (`exists_contDiff_one_absorpG_not_pcSol_quadratic_bound`).
-/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped BigOperators ContDiff

namespace Papers.arxiv_2411_06997

noncomputable section

/-! ### 1. Erratum 1: Dimensional-to-Dimensionless Beer–Lambert Discrepancy -/

/-- Strictly positive physical parameters and constant strictly positive real-analytic profiles for
which the classical dimensional solution `c` satisfies `IsDimSolution` and rescales via `adimConc`
to `IsContinuousSolution` with optical depth `adimMu L c_ref ε_g_ref`, yet fails the literal
printed dimensional equation `IsDimSolutionLiteral (adimMu L c_ref ε_g_ref)`. -/
theorem exists_isDimSolution_not_isDimSolutionLiteral :
    ∃ (L T_max lam_m lam_M A E_a R_gas temp c_ref w_ref ε_c_ref ε_g_ref I_ref : ℝ)
      (w I₀ ε_c ε_g : ℝ → ℝ) (c : ℝ → ℝ → ℝ),
      0 < L ∧ 0 < T_max ∧ 0 < lam_m ∧ lam_m < lam_M ∧
        0 < A ∧ 0 < E_a ∧ 0 < R_gas ∧ 0 < temp ∧
        0 < c_ref ∧ 0 < w_ref ∧ 0 < ε_c_ref ∧ 0 < ε_g_ref ∧ 0 < I_ref ∧
        ContDiff ℝ ⊤ w ∧ ContDiff ℝ ⊤ I₀ ∧ ContDiff ℝ ⊤ ε_c ∧ ContDiff ℝ ⊤ ε_g ∧
        (∀ z, 0 < w z) ∧ (∀ lam, 0 < I₀ lam) ∧ (∀ lam, 0 < ε_c lam) ∧ (∀ lam, 0 < ε_g lam) ∧
        IsDimSolution L T_max lam_m lam_M A E_a R_gas temp c_ref I_ref w I₀ ε_c ε_g c ∧
        IsContinuousSolution (adimXi lam_m lam_M w_ref T_max A E_a R_gas temp)
          (adimMu L c_ref ε_g_ref) (adimWater L w_ref w) (adimIrradiance lam_m lam_M I_ref I₀)
          (adimAbsorpDiff (adimNu ε_c_ref ε_g_ref) (adimAbsorpC lam_m lam_M ε_c_ref ε_c)
            (adimAbsorpG lam_m lam_M ε_g_ref ε_g))
          (adimAbsorpG lam_m lam_M ε_g_ref ε_g) (adimConc L T_max c_ref c) ∧
        ¬ IsDimSolutionLiteral (adimMu L c_ref ε_g_ref)
          L T_max lam_m lam_M A E_a R_gas temp c_ref I_ref w I₀ ε_c ε_g c := by
  let f1 : ℝ → ℝ := fun _ ↦ 1
  let f0 : ℝ → ℝ := fun _ ↦ 0
  let c_tilde : ℝ → ℝ → ℝ := continuousSol 1 2 f1 f1 f0 f1
  let c : ℝ → ℝ → ℝ := dimConc 2 1 1 c_tilde
  have hxi : adimXi 1 2 1 1 (Real.exp 1) 1 1 1 = 1 := by
    rw [adimXi_def]
    have hexp : Real.exp 1 * Real.exp (-1 / (1 * 1 : ℝ)) = 1 := by
      rw [← Real.exp_add]; norm_num
    linarith
  have hmu : adimMu 2 1 1 = 2 := by norm_num [adimMu_def]
  have hw_eq : adimWater 2 1 f1 = f1 := by ext z; simp [adimWater_def, f1]
  have hI_eq : adimIrradiance 1 2 1 f1 = f1 := by ext lam; simp [adimIrradiance_def, f1]
  have hg_eq : adimAbsorpG 1 2 1 f1 = f1 := by ext lam; simp [adimAbsorpG_def, f1]
  have hc_eq : adimAbsorpC 1 2 1 f1 = f1 := by ext lam; simp [adimAbsorpC_def, f1]
  have hdiff_eq : adimAbsorpDiff (adimNu 1 1) f1 f1 = f0 := by
    ext lam; norm_num [adimAbsorpDiff_def, adimNu_def, f1, f0]
  have hadim_c : adimConc 2 1 1 c = c_tilde :=
    adimConc_dimConc two_ne_zero one_ne_zero one_ne_zero c_tilde
  have hcont_sol : IsContinuousSolution 1 2 f1 f1 f0 f1 c_tilde :=
    isContinuousSolution_continuousSol continuousOn_const continuousOn_const
      continuousOn_const continuousOn_const
  have hcont_rescaled :
      IsContinuousSolution (adimXi 1 2 1 1 (Real.exp 1) 1 1 1) (adimMu 2 1 1)
        (adimWater 2 1 f1) (adimIrradiance 1 2 1 f1)
        (adimAbsorpDiff (adimNu 1 1) (adimAbsorpC 1 2 1 f1) (adimAbsorpG 1 2 1 f1))
        (adimAbsorpG 1 2 1 f1) (adimConc 2 1 1 c) := by
    rwa [hxi, hmu, hw_eq, hI_eq, hc_eq, hg_eq, hdiff_eq, hadim_c]
  have hdim_sol : IsDimSolution 2 1 1 2 (Real.exp 1) 1 1 1 1 1 f1 f1 f1 f1 c :=
    (isDimSolution_iff_isContinuousSolution_adimConc zero_lt_two zero_lt_one
      one_ne_zero one_ne_zero one_ne_zero one_ne_zero).mpr hcont_rescaled
  refine ⟨2, 1, 1, 2, Real.exp 1, 1, 1, 1, 1, 1, 1, 1, 1, f1, f1, f1, f1, c,
    zero_lt_two, zero_lt_one, zero_lt_one, one_lt_two,
    Real.exp_pos 1, zero_lt_one, zero_lt_one, zero_lt_one,
    zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    contDiff_const, contDiff_const, contDiff_const, contDiff_const,
    fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
    hdim_sol, hcont_rescaled, fun hlit ↦ ?_⟩
  have hcont4 : IsContinuousSolution 1 4 f1 f1 f0 f1 c_tilde := by
    have h := (isDimSolutionLiteral_iff_isContinuousSolution_adimConc (w_ref := 1)
      (ε_c_ref := 1) (ε_g_ref := 1) zero_lt_two zero_lt_one
      one_ne_zero one_ne_zero one_ne_zero one_ne_zero).mp hlit
    rwa [hxi, hmu, show (2 : ℝ) * 2 = 4 by norm_num, hw_eq, hI_eq, hc_eq, hg_eq, hdiff_eq,
      hadim_c] at h
  have h1_mem : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have h0_mem : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hd2 := hcont_sol.hasDerivWithinAt h1_mem h0_mem
  have hd4 := hcont4.hasDerivWithinAt h1_mem h0_mem
  rw [hcont_sol.init h1_mem] at hd2 hd4
  have hint2 : (∫ l in (0 : ℝ)..1,
      eilersPeeters (adimIntensity 2 f1 f0 f1 l 1 (∫ ζ in (0 : ℝ)..1, c_tilde ζ 0))) =
      eilersPeeters (Real.exp (-2)) := by simp [adimIntensity_def, f1, f0]
  have hint4 : (∫ l in (0 : ℝ)..1,
      eilersPeeters (adimIntensity 4 f1 f0 f1 l 1 (∫ ζ in (0 : ℝ)..1, c_tilde ζ 0))) =
      eilersPeeters (Real.exp (-4)) := by simp [adimIntensity_def, f1, f0]
  rw [hint2] at hd2
  rw [hint4] at hd4
  have heq := (uniqueDiffOn_Icc (zero_lt_one' ℝ) 0 h0_mem).eq_deriv (Icc (0 : ℝ) 1) hd4 hd2
  have hlt : eilersPeeters (Real.exp (-4)) < eilersPeeters (Real.exp (-2)) :=
    strictMonoOn_eilersPeeters_Icc
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by norm_num)⟩
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by norm_num)⟩
      (Real.exp_lt_exp.mpr (by norm_num))
  dsimp only [f1] at heq
  linarith

/-! ### 2. Erratum 2: Time-Monotonicity Sign Hypothesis and Zero-Irradiance Accumulator -/

/-- Under identically zero surface irradiance $I \equiv 0$ (which satisfies $0 \le I(\lambda)$ for
all $\lambda \in [0, 1]$), the repaired corrector wavelength accumulator `pcGamma` vanishes. -/
@[simp, grind =]
theorem pcGamma_zero_irradiance (ξ μ : ℝ) (w ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam : ℕ)
    (u : ℕ → ℝ) (j : ℕ) :
    pcGamma ξ μ w (fun _ ↦ 0) ε_ν ε_g N_z N_t N_lam u j = 0 := by
  rw [pcGamma_def]; simp [pcBeta_def, adimIntensity_def]

/-- Under identically zero surface irradiance $I \equiv 0$ (which satisfies $0 \le I(\lambda)$ for
all $\lambda \in [0, 1]$), the literal corrector wavelength accumulator `pcLiteralGamma` vanishes.
-/
@[simp, grind =]
theorem pcLiteralGamma_zero_irradiance (ξ μ : ℝ) (w ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam : ℕ)
    (u : ℕ → ℝ) (j : ℕ) :
    pcLiteralGamma ξ μ w (fun _ ↦ 0) ε_ν ε_g N_z N_t N_lam u j = 0 := by
  rw [pcLiteralGamma_def]; simp [pcLiteralBeta_def, adimIntensity_def]

/-- Positive parameters, positive mesh counts, and real-analytic profiles with $I(\lambda) \ge 0$ on
$[0, 1]$ for which the literal Predictor–Corrector sequence `n ↦ pcLiteralSol ... n j` is not
antitone because $\xi w(z_j) < 0$. -/
theorem exists_not_antitone_pcLiteralSol :
    ∃ (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (N_z N_t N_lam j : ℕ),
      0 < N_z ∧ 0 < N_t ∧ 0 < N_lam ∧ j ≤ N_z ∧ 0 < ξ ∧ 0 < μ ∧
        ContDiff ℝ ⊤ w ∧ ContDiff ℝ ⊤ I ∧ ContDiff ℝ ⊤ ε_ν ∧ ContDiff ℝ ⊤ ε_g ∧
        (∀ lam ∈ Icc 0 1, 0 ≤ I lam) ∧
        ¬ Antitone (fun n ↦ pcLiteralSol ξ μ w I ε_ν ε_g N_z N_t N_lam n j) := by
  let wn : ℝ → ℝ := fun _ ↦ -1
  let f1 : ℝ → ℝ := fun _ ↦ 1
  refine ⟨1, 1, wn, f1, f1, f1, 1, 1, 1, 0,
    Nat.one_pos, Nat.one_pos, Nat.one_pos, Nat.zero_le 1, zero_lt_one, zero_lt_one,
    contDiff_const, contDiff_const, contDiff_const, contDiff_const,
    fun _ _ ↦ zero_le_one, fun hant ↦ ?_⟩
  have hle : pcLiteralSol 1 1 wn f1 f1 f1 1 1 1 1 0 ≤ 1 := hant (Nat.zero_le 1)
  have hb0_pos :
      0 < eilersPeeters (pcLiteralBeta 1 f1 f1 f1 1 1 (pcLiteralSol 1 1 wn f1 f1 f1 1 1 1 0) 0 0) :=
    eilersPeeters_pos_iff.mpr (by rw [pcLiteralBeta_def]; exact adimIntensity_pos zero_lt_one)
  have hgamma_pos :
      0 < pcLiteralGamma 1 1 wn f1 f1 f1 1 1 1 (pcLiteralSol 1 1 wn f1 f1 f1 1 1 1 0) 0 := by
    rw [pcLiteralGamma_def]; dsimp only
    rw [Finset.Ico_self, Finset.sum_empty]
    have hnn : ∀ u : ℕ → ℝ, ∀ l : ℕ, 0 ≤ eilersPeeters (pcLiteralBeta 1 f1 f1 f1 1 1 u 0 l) :=
      fun _ _ ↦ eilersPeeters_nonneg_iff.mpr (pcLiteralBeta_nonneg zero_le_one)
    linarith [hnn (pcPredStep 1 1 wn f1 f1 f1 1 1 1 (pcLiteralSol 1 1 wn f1 f1 f1 1 1 1 0)) 0,
      hnn (pcLiteralSol 1 1 wn f1 f1 f1 1 1 1 0) 1,
      hnn (pcPredStep 1 1 wn f1 f1 f1 1 1 1 (pcLiteralSol 1 1 wn f1 f1 f1 1 1 1 0)) 1]
  have hgt : 1 < pcLiteralSol 1 1 wn f1 f1 f1 1 1 1 1 0 := by
    rw [pcLiteralSol_succ_eq_exp, pcLiteralSol_zero, one_mul, meshStep_one, Real.one_lt_exp_iff]
    dsimp only [wn]; linarith
  linarith

/-! ### 3. Erratum 3: Non-Quadratic Convergence of the Literal Scheme on Smooth Positive Data -/

private lemma exp_neg_le_one_sub_half {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Real.exp (-z) ≤ 1 - z / 2 := by
  have hprod : Real.exp (-z) * (1 + z) ≤ 1 := by
    calc Real.exp (-z) * (1 + z)
        ≤ Real.exp (-z) * Real.exp z :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp z]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith [show 1 ≤ (1 - z / 2) * (1 + z) by nlinarith]

private lemma eilersPeeters_le_four_fifths_sub {y : ℝ} (hy0 : 0 ≤ y) (hy_half : y ≤ 1 / 2) :
    eilersPeeters y ≤ 4 / 5 - (1 / 2) * (1 / 2 - y) := by
  rw [eilersPeeters_def, div_le_iff₀ (by positivity : 0 < y ^ 2 + 1)]
  have hfact : (4 / 5 - (1 / 2) * (1 / 2 - y)) * (y ^ 2 + 1) - 2 * y =
      (1 / 2 - y) * (11 / 10 - (4 / 5) * y - y ^ 2 / 2) := by ring
  have hq : 0 ≤ 11 / 10 - (4 / 5) * y - y ^ 2 / 2 := by nlinarith [sq_nonneg y]
  linarith [mul_nonneg (sub_nonneg.mpr hy_half) hq]

/-- Constant strictly positive real-analytic data on $[0, 1]$ and its classical solution `c` for
which the literal Predictor–Corrector scheme `pcLiteralSol` admits no second-order error bound
$\Theta (\Delta z^2 + \Delta t^2 + \Delta\lambda^2)$, due to an $\Omega(\Delta z)$ discrepancy at
the illuminated surface $j = 0$. -/
theorem exists_contDiff_not_pcLiteralSol_quadratic_bound :
    ∃ (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (c : ℝ → ℝ → ℝ),
      0 < ξ ∧ 0 < μ ∧
        ContDiffOn ℝ ⊤ w (Icc 0 1) ∧ ContDiffOn ℝ ⊤ I (Icc 0 1) ∧
        ContDiffOn ℝ ⊤ ε_ν (Icc 0 1) ∧ ContDiffOn ℝ ⊤ ε_g (Icc 0 1) ∧
        (∀ z ∈ Icc 0 1, 0 < w z) ∧ (∀ lam ∈ Icc 0 1, 0 < I lam) ∧
        (∀ lam ∈ Icc 0 1, 0 < ε_ν lam) ∧ (∀ lam ∈ Icc 0 1, 0 < ε_g lam) ∧
        IsContinuousSolution ξ μ w I ε_ν ε_g c ∧
        ¬ ∃ Θ > 0, ∀ N_z > 0, ∀ N_t > 0, ∀ N_lam > 0, ∀ j ≤ N_z, ∀ n ≤ N_t,
          |c (meshNode N_z j) (meshNode N_t n) -
            pcLiteralSol ξ μ w I ε_ν ε_g N_z N_t N_lam n j| ≤
            Θ * (meshStep N_z ^ 2 + meshStep N_t ^ 2 + meshStep N_lam ^ 2) := by
  let f1 : ℝ → ℝ := fun _ ↦ 1
  let fhalf : ℝ → ℝ := fun _ ↦ 1 / 2
  let c : ℝ → ℝ → ℝ := continuousSol 1 1 f1 fhalf f1 f1
  have hvie : IsVIESolution 1 1 f1 fhalf f1 f1 c :=
    isVIESolution_continuousSol continuousOn_const continuousOn_const
      continuousOn_const continuousOn_const
  have hcont : IsContinuousSolution 1 1 f1 fhalf f1 f1 c :=
    isContinuousSolution_continuousSol continuousOn_const continuousOn_const
      continuousOn_const continuousOn_const
  have hF_half : eilersPeeters (1 / 2) = 4 / 5 := by norm_num [eilersPeeters_def]
  have hc01 : c 0 1 = Real.exp (-4 / 5) := by
    rw [hvie.surface_eq ⟨zero_le_one, le_rfl⟩]
    dsimp only [f1, fhalf]
    rw [hF_half, intervalIntegral.integral_const, smul_eq_mul]
    congr 1; ring
  refine ⟨1, 1, f1, fhalf, f1, f1, c, zero_lt_one, zero_lt_one,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    fun _ _ ↦ zero_lt_one, fun _ _ ↦ by norm_num [fhalf],
    fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, hcont, ?_⟩
  rintro ⟨Θ, _, hbound⟩
  let r : ℝ := Real.exp (-2)
  have hr_pos : 0 < r := Real.exp_pos (-2)
  let c₀ : ℝ := Real.exp (-4 / 5) * (r / 8)
  have hc₀_pos : 0 < c₀ := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (3 * Θ / c₀)
  let N : ℕ := N₀ + 1
  have hN_pos : 0 < N := Nat.succ_pos N₀
  have hN_gt : 3 * Θ < (N : ℝ) * c₀ :=
    (div_lt_iff₀ hc₀_pos).mp (hN₀.trans_le (by exact_mod_cast Nat.le_succ N₀))
  let h : ℝ := meshStep N
  have hh_pos : 0 < h := meshStep_pos hN_pos
  have hh_le_one : h ≤ 1 := by
    rw [show h = 1 / (N : ℝ) from meshStep_def N]
    exact div_le_one_of_le₀ (by exact_mod_cast hN_pos) (Nat.cast_nonneg N)
  have hNh : (N : ℝ) * h = 1 := natCast_mul_meshStep hN_pos
  let u : ℕ → ℕ → ℝ := pcLiteralSol 1 1 f1 fhalf f1 f1 N N N
  have hgamma_eq : ∀ v : ℕ → ℝ,
      (h / 2) * pcLiteralGamma 1 1 f1 fhalf f1 f1 N N N v 0 =
        eilersPeeters ((1 / 2) * Real.exp (-(h * v 0))) +
          eilersPeeters ((1 / 2) * Real.exp (-(h * pcPredStep 1 1 f1 fhalf f1 f1 N N N v 0))) := by
    intro v
    have hb : ∀ w_vec : ℕ → ℝ, ∀ l : ℕ,
        pcLiteralBeta 1 fhalf f1 f1 N N w_vec 0 l = (1 / 2) * Real.exp (-(h * w_vec 0)) := by
      intro w_vec l; rw [pcLiteralBeta_zero_space]; dsimp only [fhalf, f1, h]; ring_nf
    rw [pcLiteralGamma_def]; simp_rw [hb]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hN_pos, Nat.cast_one]
    linear_combination
      (eilersPeeters ((1 / 2) * Real.exp (-(h * v 0))) +
        eilersPeeters ((1 / 2) * Real.exp (-(h * pcPredStep 1 1 f1 fhalf f1 f1 N N N v 0)))) * hNh
  have hgamma_le_two : ∀ v : ℕ → ℝ,
      (h / 2) * pcLiteralGamma 1 1 f1 fhalf f1 f1 N N N v 0 ≤ 2 := fun v ↦ by
    rw [hgamma_eq v]
    linarith [eilersPeeters_le_one ((1 / 2) * Real.exp (-(h * v 0))),
      eilersPeeters_le_one ((1 / 2) * Real.exp (-(h * pcPredStep 1 1 f1 fhalf f1 f1 N N N v 0)))]
  have hu_e1 : ∀ m ≤ N, Real.exp (-1) ≤ u m 0 := by
    intro m hm
    have hm_le : (m : ℝ) * h ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hh_pos.le).trans_eq hNh
    have hstep_ge : ∀ k ∈ Finset.range m,
        -(h / 2) * (h / 2) * 1 * f1 (meshNode N 0) *
          pcLiteralGamma 1 1 f1 fhalf f1 f1 N N N (u k) 0 ≥ -h := fun k _ ↦ by
      have hk := hgamma_le_two (u k); dsimp only [f1]; nlinarith
    dsimp only [u]
    rw [pcLiteralSol_eq_exp_sum, Finset.mul_sum]
    refine Real.exp_le_exp.mpr ?_
    have hsum := Finset.sum_le_sum hstep_ge
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    linarith
  have hu_le_one : ∀ m : ℕ, u m 0 ≤ 1 :=
    pcLiteralSol_le_one (fun _ _ ↦ by norm_num [fhalf]) (by norm_num [f1])
  have hp_bounds : ∀ m < N,
      r ≤ pcPredStep 1 1 f1 fhalf f1 f1 N N N (u m) 0 ∧
        pcPredStep 1 1 f1 fhalf f1 f1 N N N (u m) 0 ≤ 1 := by
    intro m hm
    have hum_pos : 0 < u m 0 := pcLiteralSol_pos 1 1 f1 fhalf f1 f1 N N N m 0
    have hpred_eq : pcPredStep 1 1 f1 fhalf f1 f1 N N N (u m) 0 =
        u m 0 * Real.exp (-(4 / 5) * h) := by
      rw [pcPredStep_def]; simp_rw [pcAlpha_zero_space]; dsimp only [fhalf, f1]
      rw [hF_half, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      refine congrArg (u m 0 * Real.exp ·) ?_
      change -h * h * 1 * 1 * ((N : ℝ) * (4 / 5)) = -(4 / 5) * h
      linear_combination -(4 / 5) * h * hNh
    rw [hpred_eq]
    refine ⟨?_, (mul_le_of_le_one_right hum_pos.le
      (Real.exp_le_one_iff.mpr (by linarith))).trans (hu_le_one m)⟩
    calc r = Real.exp (-1) * Real.exp (-1) := by dsimp only [r]; rw [← Real.exp_add]; norm_num
      _ ≤ u m 0 * Real.exp (-(4 / 5) * h) :=
          mul_le_mul (hu_e1 m hm.le) (Real.exp_le_exp.mpr (by linarith))
            (Real.exp_pos _).le hum_pos.le
  have hF_upper : ∀ x : ℝ, r ≤ x → x ≤ 1 →
      eilersPeeters ((1 / 2) * Real.exp (-(h * x))) ≤ 4 / 5 - (r / 8) * h := by
    intro x hxr hx1
    have hx_nn : 0 ≤ x := hr_pos.le.trans hxr
    have hhx1 : h * x ≤ 1 := (mul_le_mul hh_le_one hx1 hx_nn zero_le_one).trans_eq (one_mul 1)
    have hexp_ub : Real.exp (-(h * x)) ≤ 1 - h * r / 2 :=
      (exp_neg_le_one_sub_half (mul_nonneg hh_pos.le hx_nn) hhx1).trans (by nlinarith)
    set y : ℝ := (1 / 2) * Real.exp (-(h * x))
    have hy0 : 0 ≤ y := by positivity
    have hy_ub : y ≤ 1 / 2 - (r / 4) * h := by dsimp only [y]; linarith
    linarith [eilersPeeters_le_four_fifths_sub hy0 (by nlinarith : y ≤ 1 / 2)]
  have hstep_lb : ∀ m ∈ Finset.range N,
      -(h / 2) * (h / 2) * 1 * f1 (meshNode N 0) *
        pcLiteralGamma 1 1 f1 fhalf f1 f1 N N N (u m) 0 ≥ -(4 / 5) * h + (r / 8) * h ^ 2 := by
    intro m hm
    have hm_lt : m < N := Finset.mem_range.mp hm
    have hr_le_e1 : r ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
    have hu_b := hF_upper (u m 0) (hr_le_e1.trans (hu_e1 m hm_lt.le)) (hu_le_one m)
    have hp_b := hF_upper _ (hp_bounds m hm_lt).1 (hp_bounds m hm_lt).2
    have hsum_ub : (h / 2) * pcLiteralGamma 1 1 f1 fhalf f1 f1 N N N (u m) 0 ≤
        8 / 5 - (r / 4) * h := by rw [hgamma_eq (u m)]; linarith
    dsimp only [f1]; nlinarith
  have huN_lb : Real.exp (-4 / 5) + c₀ * h ≤ pcLiteralSol 1 1 f1 fhalf f1 f1 N N N N 0 := by
    have hsum_lb :
        ∑ m ∈ Finset.range N,
          (-(h / 2) * (h / 2) * 1 * f1 (meshNode N 0) *
            pcLiteralGamma 1 1 f1 fhalf f1 f1 N N N (u m) 0) ≥ -4 / 5 + (r / 8) * h := by
      calc ∑ m ∈ Finset.range N, _
          ≥ ∑ _m ∈ Finset.range N, (-(4 / 5) * h + (r / 8) * h ^ 2) :=
            Finset.sum_le_sum hstep_lb
        _ = -4 / 5 + (r / 8) * h := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            linear_combination (-(4 / 5) + (r / 8) * h) * hNh
    have hexp_lb : Real.exp (-4 / 5 + (r / 8) * h) ≤ pcLiteralSol 1 1 f1 fhalf f1 f1 N N N N 0 := by
      rw [pcLiteralSol_eq_exp_sum, Finset.mul_sum]; exact Real.exp_le_exp.mpr hsum_lb
    calc Real.exp (-4 / 5) + c₀ * h
        = Real.exp (-4 / 5) * (1 + (r / 8) * h) := by dsimp only [c₀]; ring
      _ ≤ Real.exp (-4 / 5) * Real.exp ((r / 8) * h) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((r / 8) * h)])
            (Real.exp_pos _).le
      _ = Real.exp (-4 / 5 + (r / 8) * h) := (Real.exp_add _ _).symm
      _ ≤ pcLiteralSol 1 1 f1 fhalf f1 f1 N N N N 0 := hexp_lb
  have herr := hbound N hN_pos N hN_pos N hN_pos 0 (Nat.zero_le N) N le_rfl
  rw [meshNode_zero, meshNode_self hN_pos, hc01] at herr
  have herr_lb : c₀ * h ≤ |Real.exp (-4 / 5) - pcLiteralSol 1 1 f1 fhalf f1 f1 N N N N 0| := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [mul_nonneg hc₀_pos.le hh_pos.le])]; linarith
  have hquad : c₀ * h ≤ 3 * Θ * h ^ 2 := by
    calc c₀ * h ≤ |Real.exp (-4 / 5) - pcLiteralSol 1 1 f1 fhalf f1 f1 N N N N 0| := herr_lb
      _ ≤ Θ * (h ^ 2 + h ^ 2 + h ^ 2) := herr
      _ = 3 * Θ * h ^ 2 := by ring
  have hlin : c₀ ≤ 3 * Θ * h := by nlinarith
  have hN_le : c₀ * (N : ℝ) ≤ 3 * Θ := by
    calc c₀ * (N : ℝ) ≤ (3 * Θ * h) * (N : ℝ) := mul_le_mul_of_nonneg_right hlin (Nat.cast_nonneg N)
      _ = 3 * Θ * ((N : ℝ) * h) := by ring
      _ = 3 * Θ := by rw [hNh, mul_one]
  linarith

/-! ### 4. Erratum 4: Lacunary $C^1$ Function and Failure of Quadratic Convergence for `pcSol` -/

private def lacunaryTerm (k : ℕ) (x : ℝ) : ℝ :=
  (1 / 8 : ℝ) ^ k * Real.cos (2 * Real.pi * (4 : ℝ) ^ k * x)

private def lacunaryCos (x : ℝ) : ℝ :=
  1 / 4 + (1 / 8) * ∑' k : ℕ, lacunaryTerm k x

private lemma summable_one_eighth_pow : Summable (fun k : ℕ ↦ (1 / 8 : ℝ) ^ k) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma tsum_one_eighth_pow : (∑' k : ℕ, (1 / 8 : ℝ) ^ k) = 8 / 7 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private lemma abs_lacunaryTerm_le (k : ℕ) (x : ℝ) :
    |lacunaryTerm k x| ≤ (1 / 8 : ℝ) ^ k := by
  dsimp only [lacunaryTerm]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

private lemma summable_lacunaryTerm (x : ℝ) : Summable (fun k : ℕ ↦ lacunaryTerm k x) :=
  Summable.of_norm_bounded summable_one_eighth_pow fun k ↦ by
    rw [Real.norm_eq_abs]; exact abs_lacunaryTerm_le k x

private lemma lacunaryCos_mem_Icc (x : ℝ) : lacunaryCos x ∈ Icc (3 / 28) (11 / 28) := by
  have h_upper : (∑' k : ℕ, lacunaryTerm k x) ≤ 8 / 7 := by
    rw [← tsum_one_eighth_pow]
    exact (summable_lacunaryTerm x).tsum_le_tsum
      (fun k ↦ (le_abs_self _).trans (abs_lacunaryTerm_le k x)) summable_one_eighth_pow
  have h_lower : -(8 / 7 : ℝ) ≤ ∑' k : ℕ, lacunaryTerm k x := by
    have hneg_sum : (∑' k : ℕ, -((1 / 8 : ℝ) ^ k)) = -(8 / 7) := by
      rw [tsum_neg, tsum_one_eighth_pow]
    rw [← hneg_sum]
    exact summable_one_eighth_pow.neg.tsum_le_tsum
      (fun k ↦ (abs_le.mp (abs_lacunaryTerm_le k x)).1) (summable_lacunaryTerm x)
  dsimp only [lacunaryCos]
  exact ⟨by linarith, by linarith⟩

private lemma contDiff_one_lacunaryCos : ContDiff ℝ 1 lacunaryCos := by
  let g' : ℕ → ℝ → ℝ := fun k x ↦
    -(2 * Real.pi * (1 / 2 : ℝ) ^ k) * Real.sin (2 * Real.pi * (4 : ℝ) ^ k * x)
  let u : ℕ → ℝ := fun k ↦ 2 * Real.pi * (1 / 2 : ℝ) ^ k
  have hu : Summable u :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 * Real.pi)
  have hg_deriv : ∀ k : ℕ, ∀ x : ℝ, HasDerivAt (lacunaryTerm k) (g' k x) x := fun k x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * (4 : ℝ) ^ k * y)
        (2 * Real.pi * (4 : ℝ) ^ k) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * (4 : ℝ) ^ k)
    refine (hlin.cos.const_mul ((1 / 8 : ℝ) ^ k)).congr_deriv ?_
    dsimp only [g']
    have hpow : (1 / 8 : ℝ) ^ k * (4 : ℝ) ^ k = (1 / 2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    linear_combination -2 * Real.pi * Real.sin (2 * Real.pi * (4 : ℝ) ^ k * x) * hpow
  have hg'_bound : ∀ k : ℕ, ∀ x : ℝ, ‖g' k x‖ ≤ u k := fun k x ↦ by
    dsimp only [g', u]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hsum_deriv : ∀ x : ℝ,
      HasDerivAt (fun y ↦ ∑' k : ℕ, lacunaryTerm k y) (∑' k : ℕ, g' k x) x :=
    hasDerivAt_tsum hu hg_deriv hg'_bound (summable_lacunaryTerm 0)
  have hdiff : Differentiable ℝ (fun y ↦ ∑' k : ℕ, lacunaryTerm k y) :=
    fun x ↦ (hsum_deriv x).differentiableAt
  have hderiv_eq : deriv (fun y ↦ ∑' k : ℕ, lacunaryTerm k y) = fun x ↦ ∑' k : ℕ, g' k x :=
    funext fun x ↦ (hsum_deriv x).deriv
  have hg'_cont : ∀ k : ℕ, Continuous (g' k) := fun k ↦
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hcont_deriv : Continuous (deriv (fun y ↦ ∑' k : ℕ, lacunaryTerm k y)) := by
    rw [hderiv_eq]; exact continuous_tsum hg'_cont hu hg'_bound
  exact contDiff_const.add (contDiff_const.mul (contDiff_one_iff_deriv.mpr ⟨hdiff, hcont_deriv⟩))

private lemma integral_lacunaryCos : (∫ x in (0 : ℝ)..1, lacunaryCos x) = 1 / 4 := by
  let G : ℕ → ℝ → ℝ := fun k x ↦
    ((1 / 8 : ℝ) ^ k / (2 * Real.pi * (4 : ℝ) ^ k)) * Real.sin (2 * Real.pi * (4 : ℝ) ^ k * x)
  let S : ℝ → ℝ := fun x ↦ ∑' k : ℕ, G k x
  have hG_deriv : ∀ k : ℕ, ∀ x : ℝ, HasDerivAt (G k) (lacunaryTerm k x) x := fun k x ↦ by
    have hne : 2 * Real.pi * (4 : ℝ) ^ k ≠ 0 := by positivity
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * (4 : ℝ) ^ k * y)
        (2 * Real.pi * (4 : ℝ) ^ k) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * (4 : ℝ) ^ k)
    refine (hlin.sin.const_mul ((1 / 8 : ℝ) ^ k / (2 * Real.pi * (4 : ℝ) ^ k))).congr_deriv ?_
    dsimp only [lacunaryTerm]; field_simp [hne]
  have hG0 : ∀ k : ℕ, G k 0 = 0 := fun k ↦ by simp [G]
  have hG1 : ∀ k : ℕ, G k 1 = 0 := fun k ↦ by
    dsimp only [G]
    have harg : 2 * Real.pi * (4 : ℝ) ^ k * 1 = ((2 * 4 ^ k : ℕ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [harg, Real.sin_nat_mul_pi, mul_zero]
  have hS_deriv : ∀ x : ℝ, HasDerivAt S (∑' k : ℕ, lacunaryTerm k x) x :=
    hasDerivAt_tsum summable_one_eighth_pow hG_deriv
      (fun k x ↦ by rw [Real.norm_eq_abs]; exact abs_lacunaryTerm_le k x)
      (summable_zero.congr fun k ↦ (hG0 k).symm)
  have htsum_cont : Continuous (fun x ↦ ∑' k : ℕ, lacunaryTerm k x) :=
    continuous_tsum
      (fun _ ↦ continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
      summable_one_eighth_pow
      (fun k x ↦ by rw [Real.norm_eq_abs]; exact abs_lacunaryTerm_le k x)
  have hint_tsum : (∫ x in (0 : ℝ)..1, ∑' k : ℕ, lacunaryTerm k x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hS_deriv x)
      (htsum_cont.intervalIntegrable 0 1)]
    dsimp only [S]; simp_rw [hG1, hG0, tsum_zero, sub_self]
  change (∫ x in (0 : ℝ)..1, ((1 / 4 : ℝ) + (1 / 8) * ∑' k : ℕ, lacunaryTerm k x)) = 1 / 4
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((htsum_cont.intervalIntegrable 0 1).const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hint_tsum]
  norm_num

private lemma sum_lacunaryTerm_eq_zero_of_lt {m k : ℕ} (hkm : k < m) :
    (∑ l ∈ Finset.range (4 ^ m), lacunaryTerm k (meshNode (4 ^ m) l)) = 0 := by
  let s : ℕ := 2 * 4 ^ (m - 1 - k)
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hdecomp : 4 ^ m = 2 * 4 ^ k * s := by
    have hexp : m = k + 1 + (m - 1 - k) := by omega
    conv_lhs => rw [hexp]
    dsimp only [s]; rw [pow_add, pow_add, pow_one]; ring
  let f : ℕ → ℝ := fun l ↦ Real.cos (2 * Real.pi * (4 : ℝ) ^ k * meshNode (4 ^ m) l)
  let σ : ℕ → ℕ := fun l ↦ if (l / s) % 2 = 0 then l + s else l - s
  have hσ_def : ∀ x : ℕ, σ x = if (x / s) % 2 = 0 then x + s else x - s := fun _ ↦ rfl
  have hs_le_of_odd : ∀ l : ℕ, ¬ (l / s) % 2 = 0 → s ≤ l := fun l hpar ↦ by
    have hq_pos : 1 ≤ l / s := by
      rcases Nat.eq_zero_or_pos (l / s) with h0 | hpos
      · exact absurd (by simp [h0]) hpar
      · exact hpos
    have hmul : s ≤ s * (l / s) := by simpa using Nat.mul_le_mul_left s hq_pos
    have hdiv_mod := Nat.div_add_mod l s
    omega
  have hphase_step : 2 * Real.pi * (4 : ℝ) ^ k * ((s : ℝ) * meshStep (4 ^ m)) = Real.pi := by
    rw [meshStep_def, show ((4 ^ m : ℕ) : ℝ) = 2 * (4 : ℝ) ^ k * (s : ℝ) by exact_mod_cast hdecomp]
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
    have h4k_ne : (4 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hs_ne, h4k_ne]
  have hσ_mem : ∀ l ∈ Finset.range (4 ^ m), σ l ∈ Finset.range (4 ^ m) := by
    intro l hl
    rw [Finset.mem_range] at hl ⊢
    have hdiv_lt : l / s < 2 * 4 ^ k := Nat.div_lt_of_lt_mul (by linarith [hdecomp])
    have hmod_lt : l % s < s := Nat.mod_lt l hs_pos
    have hdiv_mod := Nat.div_add_mod l s
    rw [hσ_def]
    split_ifs with hpar
    · have hq1 : l / s + 2 ≤ 2 * 4 ^ k := by omega
      have hmul : s * (l / s + 2) ≤ s * (2 * 4 ^ k) := Nat.mul_le_mul_left s hq1
      have hexp_s : s * (l / s + 2) = s * (l / s) + 2 * s := by ring
      have hcomm_s : s * (2 * 4 ^ k) = 4 ^ m := by linarith [hdecomp]
      omega
    · have hs_le := hs_le_of_odd l hpar
      omega
  have hσ_inv : ∀ l ∈ Finset.range (4 ^ m), σ (σ l) = l := by
    intro l _
    rw [hσ_def l]
    split_ifs with hpar
    · have hdiv_add : (l + s) / s = l / s + 1 := Nat.add_div_right l hs_pos
      have hpar' : ¬ ((l + s) / s) % 2 = 0 := by rw [hdiv_add]; omega
      rw [hσ_def]
      simp only [hpar', ↓reduceIte]
      omega
    · have hs_le : s ≤ l := hs_le_of_odd l hpar
      have hdiv_sub : (l - s) / s + 1 = l / s := by
        have h := (Nat.add_div_right (l - s) hs_pos).symm
        rwa [Nat.sub_add_cancel hs_le] at h
      have hpar' : ((l - s) / s) % 2 = 0 := by omega
      rw [hσ_def]
      simp only [hpar', ↓reduceIte, Nat.sub_add_cancel hs_le]
  have hf_neg : ∀ l ∈ Finset.range (4 ^ m), f (σ l) = -f l := by
    intro l _
    dsimp only [f]
    rw [hσ_def]
    split_ifs with hpar
    · have harg : 2 * Real.pi * (4 : ℝ) ^ k * meshNode (4 ^ m) (l + s) =
          2 * Real.pi * (4 : ℝ) ^ k * meshNode (4 ^ m) l + Real.pi := by
        rw [meshNode_def, meshNode_def, Nat.cast_add]; linear_combination hphase_step
      rw [harg, Real.cos_add_pi]
    · have hs_le : s ≤ l := hs_le_of_odd l hpar
      have harg : 2 * Real.pi * (4 : ℝ) ^ k * meshNode (4 ^ m) (l - s) =
          2 * Real.pi * (4 : ℝ) ^ k * meshNode (4 ^ m) l - Real.pi := by
        rw [meshNode_def, meshNode_def, Nat.cast_sub hs_le]; linear_combination -hphase_step
      rw [harg, Real.cos_sub_pi]
  have hsum_f : (∑ l ∈ Finset.range (4 ^ m), f l) = 0 := by
    have hbij : (∑ l ∈ Finset.range (4 ^ m), f (σ l)) = ∑ l ∈ Finset.range (4 ^ m), f l :=
      Finset.sum_nbij' σ σ hσ_mem hσ_mem hσ_inv hσ_inv fun _ _ ↦ rfl
    have hneg_sum : (∑ l ∈ Finset.range (4 ^ m), f (σ l)) = -∑ l ∈ Finset.range (4 ^ m), f l := by
      rw [Finset.sum_congr rfl hf_neg, Finset.sum_neg_distrib]
    linarith
  have hpull : (∑ l ∈ Finset.range (4 ^ m), lacunaryTerm k (meshNode (4 ^ m) l)) =
      (1 / 8 : ℝ) ^ k * ∑ l ∈ Finset.range (4 ^ m), f l := by
    dsimp only [lacunaryTerm, f]; rw [Finset.mul_sum]
  rw [hpull, hsum_f, mul_zero]

private lemma sum_lacunaryTerm_eq_of_le {m k : ℕ} (hmk : m ≤ k) :
    (∑ l ∈ Finset.range (4 ^ m), lacunaryTerm k (meshNode (4 ^ m) l)) =
      ((4 ^ m : ℕ) : ℝ) * (1 / 8 : ℝ) ^ k := by
  have hterm : ∀ l : ℕ, lacunaryTerm k (meshNode (4 ^ m) l) = (1 / 8 : ℝ) ^ k := fun l ↦ by
    dsimp only [lacunaryTerm]
    have h4m_ne : (4 : ℝ) ^ m ≠ 0 := by positivity
    have hpow : (4 : ℝ) ^ k = (4 : ℝ) ^ (k - m) * (4 : ℝ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hmk]
    have harg : 2 * Real.pi * (4 : ℝ) ^ k * meshNode (4 ^ m) l =
        ((4 ^ (k - m) * l : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [meshNode_def, meshStep_def, Nat.cast_pow, Nat.cast_ofNat, hpow]
      push_cast; field_simp [h4m_ne]
    rw [harg, Real.cos_nat_mul_two_pi, mul_one]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma compositeTrapezoidal_lacunaryCos_pow (m : ℕ) :
    intervalIntegral.compositeTrapezoidal lacunaryCos 0 1 (4 ^ m) =
      1 / 4 + (1 / 7) * (1 / 8 : ℝ) ^ m := by
  set N : ℕ := 4 ^ m
  have hN : 0 < N := by dsimp only [N]; positivity
  have hper : lacunaryCos 1 = lacunaryCos 0 := by
    dsimp only [lacunaryCos]
    congr 3; ext k; dsimp only [lacunaryTerm]
    have harg : 2 * Real.pi * (4 : ℝ) ^ k * 1 = ((4 ^ k : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [mul_zero, Real.cos_zero, harg, Real.cos_nat_mul_two_pi]
  have htrap : intervalIntegral.compositeTrapezoidal lacunaryCos 0 1 N =
      meshStep N * ∑ l ∈ Finset.range N, lacunaryCos (meshNode N l) := by
    rw [compositeTrapezoidal_unit_eq_meshStep hN, meshNode_zero, meshNode_self hN, hper]
    have hsplit := Finset.sum_range_eq_add_Ico (fun l ↦ lacunaryCos (meshNode N l)) hN
    rw [meshNode_zero] at hsplit
    linear_combination -meshStep N * hsplit
  rw [htrap]
  change meshStep N *
    ∑ l ∈ Finset.range N, ((1 / 4 : ℝ) + (1 / 8) * ∑' k : ℕ, lacunaryTerm k (meshNode N l)) = _
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
    ← Summable.tsum_finsetSum (fun l _ ↦ summable_lacunaryTerm (meshNode N l))]
  have hsum_comm : Summable (fun k : ℕ ↦ ∑ l ∈ Finset.range N, lacunaryTerm k (meshNode N l)) :=
    summable_sum fun l _ ↦ summable_lacunaryTerm (meshNode N l)
  rw [← hsum_comm.sum_add_tsum_nat_add m]
  have hhead : (∑ k ∈ Finset.range m, ∑ l ∈ Finset.range N, lacunaryTerm k (meshNode N l)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ sum_lacunaryTerm_eq_zero_of_lt (Finset.mem_range.mp hk)
  have htail : (∑' j : ℕ, ∑ l ∈ Finset.range N, lacunaryTerm (j + m) (meshNode N l)) =
      (N : ℝ) * ((8 / 7) * (1 / 8 : ℝ) ^ m) := by
    have hcongr : (fun j : ℕ ↦ ∑ l ∈ Finset.range N, lacunaryTerm (j + m) (meshNode N l)) =
        fun j : ℕ ↦ ((N : ℝ) * (1 / 8 : ℝ) ^ m) * (1 / 8 : ℝ) ^ j := by
      ext j; rw [sum_lacunaryTerm_eq_of_le (Nat.le_add_left m j), pow_add]; ring
    rw [hcongr, tsum_mul_left, tsum_one_eighth_pow]; ring
  rw [hhead, zero_add, htail]
  linear_combination ((1 / 4 : ℝ) + (1 / 7) * (1 / 8 : ℝ) ^ m) * natCast_mul_meshStep hN

private lemma natCast_lt_two_pow (m : ℕ) : (m : ℝ) < (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]

private lemma not_quadratic_bound_of_lacunary_exp {Θ : ℝ}
    (hF : ∀ m : ℕ,
      |Real.exp (-1 / 4) -
        Real.exp (-intervalIntegral.compositeTrapezoidal lacunaryCos 0 1 (4 ^ m))| ≤
        Θ * (meshStep (4 ^ m) ^ 2 + meshStep (4 ^ m) ^ 2 + meshStep (4 ^ m) ^ 2)) :
    False := by
  let κ : ℝ := Real.exp (-1) / 7
  have hκ_pos : 0 < κ := by positivity
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (3 * Θ / κ)
  have hm_lt : 3 * Θ < (m : ℝ) * κ := (div_lt_iff₀ hκ_pos).mp hm_gt
  have hspec := hF m
  rw [compositeTrapezoidal_lacunaryCos_pow m] at hspec
  set δ : ℝ := (1 / 7) * (1 / 8 : ℝ) ^ m
  have hδ_nn : 0 ≤ δ := by positivity
  have hδ_le : δ ≤ 3 / 4 := by
    have hpow : (1 / 8 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [δ]; linarith
  have hexp_diff : κ * (1 / 8 : ℝ) ^ m ≤
      |Real.exp (-1 / 4) - Real.exp (-(1 / 4 + δ))| := by
    have hle_exp : Real.exp (-(1 / 4 + δ)) ≤ Real.exp (-1 / 4) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hle_exp)]
    have hfact : Real.exp (-1 / 4) - Real.exp (-(1 / 4 + δ)) =
        Real.exp (-(1 / 4 + δ)) * (Real.exp δ - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add, show -(1 / 4 + δ) + δ = -1 / 4 by ring]
    rw [hfact]
    have hbase : Real.exp (-1) ≤ Real.exp (-(1 / 4 + δ)) := Real.exp_le_exp.mpr (by linarith)
    have hinc : δ ≤ Real.exp δ - 1 := by linarith [Real.add_one_le_exp δ]
    calc κ * (1 / 8 : ℝ) ^ m = Real.exp (-1) * δ := by dsimp only [κ, δ]; ring
      _ ≤ Real.exp (-(1 / 4 + δ)) * (Real.exp δ - 1) :=
          mul_le_mul hbase hinc hδ_nn (Real.exp_pos _).le
  have hstep_sq : meshStep (4 ^ m) ^ 2 = (1 / 8 : ℝ) ^ m * (1 / 2 : ℝ) ^ m := by
    rw [meshStep_def, Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow, ← pow_mul,
      show (4 : ℝ) ^ (m * 2) = (16 : ℝ) ^ m by rw [mul_comm, pow_mul]; norm_num,
      one_div, ← inv_pow, ← mul_pow]
    norm_num
  have hcomb : κ * (1 / 8 : ℝ) ^ m ≤ 3 * Θ * ((1 / 8 : ℝ) ^ m * (1 / 2 : ℝ) ^ m) := by
    calc κ * (1 / 8 : ℝ) ^ m
        ≤ |Real.exp (-1 / 4) - Real.exp (-(1 / 4 + δ))| := hexp_diff
      _ ≤ Θ * (meshStep (4 ^ m) ^ 2 + meshStep (4 ^ m) ^ 2 + meshStep (4 ^ m) ^ 2) := hspec
      _ = 3 * Θ * ((1 / 8 : ℝ) ^ m * (1 / 2 : ℝ) ^ m) := by rw [hstep_sq]; ring
  have h8_pos : (0 : ℝ) < (1 / 8 : ℝ) ^ m := by positivity
  have hhalf : κ ≤ 3 * Θ * (1 / 2 : ℝ) ^ m :=
    le_of_mul_le_mul_right (by linarith) h8_pos
  have hpow2 : κ * (2 : ℝ) ^ m ≤ 3 * Θ := by
    have hcancel : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    calc κ * (2 : ℝ) ^ m
        ≤ (3 * Θ * (1 / 2 : ℝ) ^ m) * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hhalf (by positivity)
      _ = 3 * Θ * ((1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m) := by ring
      _ = 3 * Θ := by rw [hcancel, mul_one]
  linarith [mul_lt_mul_of_pos_left (natCast_lt_two_pow m) hκ_pos]

private lemma eilersPeetersInv_lacunaryCos_mem_Ioo (x : ℝ) :
    eilersPeetersInv (lacunaryCos x) ∈ Ioo 0 1 := by
  have hmem := lacunaryCos_mem_Icc x
  rw [eilersPeetersInv_def]
  have hden_pos : 0 < 1 + Real.sqrt (1 - lacunaryCos x ^ 2) := by positivity
  have hden_ge : 1 ≤ 1 + Real.sqrt (1 - lacunaryCos x ^ 2) :=
    le_add_of_nonneg_right (Real.sqrt_nonneg _)
  exact ⟨div_pos (by linarith [hmem.1]) hden_pos,
    (div_lt_one hden_pos).mpr (by linarith [hmem.2])⟩

private lemma eilersPeeters_eilersPeetersInv_lacunaryCos (x : ℝ) :
    eilersPeeters (eilersPeetersInv (lacunaryCos x)) = lacunaryCos x := by
  have hmem := lacunaryCos_mem_Icc x
  exact eilersPeeters_eilersPeetersInv ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

private lemma contDiffOn_one_eilersPeetersInv_lacunaryCos :
    ContDiffOn ℝ 1 (fun lam ↦ eilersPeetersInv (lacunaryCos lam)) (Icc 0 1) := by
  refine (contDiffOn_eilersPeetersInv (n := 1) (a := 1 / 2) (by norm_num)).comp
    contDiff_one_lacunaryCos.contDiffOn fun lam _ ↦ ?_
  have hmem := lacunaryCos_mem_Icc lam
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Positive parameters, strictly positive $C^1$ surface irradiance $I$ on $[0, 1]$, constant
strictly positive real-analytic profiles $w, \varepsilon_\nu, \varepsilon_g$, and classical solution
`c` for which the repaired Predictor–Corrector scheme `pcSol` admits no quadratic global error
bound $\Theta (\Delta z^2 + \Delta t^2 + \Delta\lambda^2)$. -/
theorem exists_contDiff_one_irradiance_not_pcSol_quadratic_bound :
    ∃ (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (c : ℝ → ℝ → ℝ),
      0 < ξ ∧ 0 < μ ∧
        ContDiffOn ℝ 1 I (Icc 0 1) ∧ ContDiffOn ℝ ⊤ w (Icc 0 1) ∧
        ContDiffOn ℝ ⊤ ε_ν (Icc 0 1) ∧ ContDiffOn ℝ ⊤ ε_g (Icc 0 1) ∧
        (∀ z ∈ Icc 0 1, 0 < w z) ∧ (∀ lam ∈ Icc 0 1, 0 < I lam) ∧
        (∀ lam ∈ Icc 0 1, 0 < ε_ν lam) ∧ (∀ lam ∈ Icc 0 1, 0 < ε_g lam) ∧
        IsContinuousSolution ξ μ w I ε_ν ε_g c ∧
        ¬ ∃ Θ > 0, ∀ N_z > 0, ∀ N_t > 0, ∀ N_lam > 0, ∀ j ≤ N_z, ∀ n ≤ N_t,
          |c (meshNode N_z j) (meshNode N_t n) -
            pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam n j| ≤
            Θ * (meshStep N_z ^ 2 + meshStep N_t ^ 2 + meshStep N_lam ^ 2) := by
  let f1 : ℝ → ℝ := fun _ ↦ 1
  let I : ℝ → ℝ := fun lam ↦ eilersPeetersInv (lacunaryCos lam)
  have hI_cd : ContDiffOn ℝ 1 I (Icc 0 1) := contDiffOn_one_eilersPeetersInv_lacunaryCos
  let c : ℝ → ℝ → ℝ := continuousSol 1 1 f1 I f1 f1
  have hvie : IsVIESolution 1 1 f1 I f1 f1 c :=
    isVIESolution_continuousSol continuousOn_const hI_cd.continuousOn
      continuousOn_const continuousOn_const
  have hcont : IsContinuousSolution 1 1 f1 I f1 f1 c :=
    isContinuousSolution_continuousSol continuousOn_const hI_cd.continuousOn
      continuousOn_const continuousOn_const
  have hFI : (fun lam ↦ eilersPeeters (I lam)) = lacunaryCos :=
    funext eilersPeeters_eilersPeetersInv_lacunaryCos
  have hc01 : c 0 1 = Real.exp (-1 / 4) := by
    rw [hvie.surface_eq ⟨zero_le_one, le_rfl⟩, hFI, integral_lacunaryCos]
    dsimp only [f1]; congr 1; ring
  refine ⟨1, 1, f1, I, f1, f1, c, zero_lt_one, zero_lt_one,
    hI_cd, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    fun _ _ ↦ zero_lt_one, fun lam _ ↦ (eilersPeetersInv_lacunaryCos_mem_Ioo lam).1,
    fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, hcont, ?_⟩
  rintro ⟨Θ, _, hbound⟩
  refine not_quadratic_bound_of_lacunary_exp (Θ := Θ) fun m ↦ ?_
  have hN : 0 < 4 ^ m := by positivity
  have hspec := hbound (4 ^ m) hN (4 ^ m) hN (4 ^ m) hN 0 (Nat.zero_le _) (4 ^ m) le_rfl
  rw [meshNode_zero, meshNode_self hN, hc01, pcSol_zero_space_eq_exp 1 1 f1 I f1 f1 (4 ^ m) (4 ^ m)
    hN (4 ^ m), meshNode_self hN, hFI] at hspec
  dsimp only [f1] at hspec
  simpa using hspec

/-- Positive parameters, constant real-analytic profiles $w, I, \varepsilon_\nu$ on $[0, 1]$ with
$w > 0$, $I > 0$, $\varepsilon_\nu \ge 0$, strictly positive $C^1$ sulfate absorptivity
$\varepsilon_g$ on $[0, 1]$, and classical solution `c` for which the repaired Predictor–Corrector
scheme `pcSol` admits no quadratic global error bound
$\Theta (\Delta z^2 + \Delta t^2 + \Delta\lambda^2)$. -/
theorem exists_contDiff_one_absorpG_not_pcSol_quadratic_bound :
    ∃ (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (c : ℝ → ℝ → ℝ),
      0 < ξ ∧ 0 < μ ∧
        ContDiffOn ℝ ⊤ w (Icc 0 1) ∧ ContDiffOn ℝ ⊤ I (Icc 0 1) ∧
        ContDiffOn ℝ ⊤ ε_ν (Icc 0 1) ∧ ContDiffOn ℝ 1 ε_g (Icc 0 1) ∧
        (∀ z ∈ Icc 0 1, 0 < w z) ∧ (∀ lam ∈ Icc 0 1, 0 < I lam) ∧
        (∀ lam ∈ Icc 0 1, 0 ≤ ε_ν lam) ∧ (∀ lam ∈ Icc 0 1, 0 < ε_g lam) ∧
        IsContinuousSolution ξ μ w I ε_ν ε_g c ∧
        ¬ ∃ Θ > 0, ∀ N_z > 0, ∀ N_t > 0, ∀ N_lam > 0, ∀ j ≤ N_z, ∀ n ≤ N_t,
          |c (meshNode N_z j) (meshNode N_t n) -
            pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam n j| ≤
            Θ * (meshStep N_z ^ 2 + meshStep N_t ^ 2 + meshStep N_lam ^ 2) := by
  let f1 : ℝ → ℝ := fun _ ↦ 1
  let f0 : ℝ → ℝ := fun _ ↦ 0
  let ε_g : ℝ → ℝ := fun lam ↦ -Real.log (eilersPeetersInv (lacunaryCos lam))
  have hε_g_cd : ContDiffOn ℝ 1 ε_g (Icc 0 1) :=
    (contDiffOn_one_eilersPeetersInv_lacunaryCos.log fun lam _ ↦
      (eilersPeetersInv_lacunaryCos_mem_Ioo lam).1.ne').neg
  have hε_g_pos : ∀ lam : ℝ, 0 < ε_g lam := fun lam ↦ by
    have hmem := eilersPeetersInv_lacunaryCos_mem_Ioo lam
    exact neg_pos.mpr (Real.log_neg hmem.1 hmem.2)
  have hadim_one : ∀ lam m : ℝ,
      eilersPeeters (adimIntensity 1 f1 f0 ε_g lam 1 m) = lacunaryCos lam := fun lam m ↦ by
    have hpos := (eilersPeetersInv_lacunaryCos_mem_Ioo lam).1
    rw [adimIntensity_def]; dsimp only [f1, f0, ε_g]
    rw [zero_mul, zero_add, one_mul, one_mul, neg_one_mul, neg_neg, Real.exp_log hpos,
      eilersPeeters_eilersPeetersInv_lacunaryCos]
  let c : ℝ → ℝ → ℝ := continuousSol 1 1 f1 f1 f0 ε_g
  have hvie : IsVIESolution 1 1 f1 f1 f0 ε_g c :=
    isVIESolution_continuousSol continuousOn_const continuousOn_const
      continuousOn_const hε_g_cd.continuousOn
  have hcont : IsContinuousSolution 1 1 f1 f1 f0 ε_g c :=
    isContinuousSolution_continuousSol continuousOn_const continuousOn_const
      continuousOn_const hε_g_cd.continuousOn
  have hc11 : c 1 1 = Real.exp (-1 / 4) := by
    rw [hvie.eq_exp ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩]
    have hrate : ∀ τ : ℝ, wavelengthRate 1 f1 f0 ε_g 1 (∫ ζ in (0 : ℝ)..1, c ζ τ) = 1 / 4 :=
      fun τ ↦ by rw [wavelengthRate_def]; simp_rw [hadim_one]; exact integral_lacunaryCos
    simp_rw [hrate, intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [f1]; congr 1; ring
  refine ⟨1, 1, f1, f1, f0, ε_g, c, zero_lt_one, zero_lt_one,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, hε_g_cd,
    fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one,
    fun _ _ ↦ le_rfl, fun lam _ ↦ hε_g_pos lam, hcont, ?_⟩
  rintro ⟨Θ, _, hbound⟩
  refine not_quadratic_bound_of_lacunary_exp (Θ := Θ) fun m ↦ ?_
  set N : ℕ := 4 ^ m
  have hN : 0 < N := by dsimp only [N]; positivity
  have hpc : pcSol 1 1 f1 f1 f0 ε_g N N N N N =
      Real.exp (-intervalIntegral.compositeTrapezoidal lacunaryCos 0 1 N) := by
    have hgamma : ∀ k : ℕ, (meshStep N / 2) *
        pcGamma 1 1 f1 f1 f0 ε_g N N N (pcSol 1 1 f1 f1 f0 ε_g N N N k) N =
        2 * intervalIntegral.compositeTrapezoidal lacunaryCos 0 1 N := fun k ↦ by
      rw [meshStep_div_two_mul_pcGamma_eq_compositeTrapezoidal 1 1 f1 f1 f0 ε_g N N hN _ N,
        meshNode_self hN]
      simp_rw [hadim_one]; ring
    rw [pcSol_eq_exp_sum, meshNode_self hN]
    refine congrArg Real.exp ?_
    have hpull : ∀ k ∈ Finset.range N,
        -(meshStep N / 2) * (meshStep N / 2) * 1 * f1 1 *
          pcGamma 1 1 f1 f1 f0 ε_g N N N (pcSol 1 1 f1 f1 f0 ε_g N N N k) N =
        -meshStep N * intervalIntegral.compositeTrapezoidal lacunaryCos 0 1 N := by
      intro k _; dsimp only [f1]; linear_combination -(meshStep N / 2) * hgamma k
    rw [Finset.mul_sum, Finset.sum_congr rfl hpull, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    linear_combination
      -intervalIntegral.compositeTrapezoidal lacunaryCos 0 1 N * natCast_mul_meshStep hN
  have hspec := hbound N hN N hN N hN N le_rfl N le_rfl
  rw [meshNode_self hN, hc11, hpc] at hspec
  exact hspec

end

end Papers.arxiv_2411_06997
