module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20650.LebesgueLocalization

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Uniform Convexity Lemmas for Closed-Loop Mean-Field BSDE Maps (Lemma 4.2)

This module formalizes the fluctuation and repaired mean uniform-convexity estimates of Lemma 4.2
(`\label{lemma: uniform convex}`, `\eqref{eq: uniform convex}`, `lines 1215–1265`) from Section 4
of Wencan Wang and Huanjun Zhang, *Indefinite linear quadratic control of mean-field backward
stochastic differential equation* (`arXiv:2412.20650v1`), under standard Lean axioms:

- **Fluctuation uniform convexity (`\eqref{eq: uniform convex}` part 1, `lines 1216, 1222–1242`)**:
  `lemma_uniform_convex_fluct`.
- **Repaired mean uniform convexity (`lines 1217, 1243–1263`)**:
  - `lemma_uniform_convex_mean_of_zero_CTilde` recovers the exact statement of Lemma 4.2 part 2
    when `\widetilde{C} = C + \widehat{C} = 0` a.e. on `[0, T]`.
  - `lemma_uniform_convex_mean_with_z` proves the uniform convexity inequality for the mean pair
    `(\mathbb{E}[z] - \widetilde{\Theta}_1 \mathbb{E}[y], \mathbb{E}[u] -
    \widetilde{\Theta}_2 \mathbb{E}[y])` under general bounded coefficients `c`, which supplies
    the mean coercivity needed in `Theorem 4.1` (see `Sufficiency.lean` and
    `erratum2_lemma4_2_mean_counterexample`).

## Main declarations

- `Papers.arxiv_2412_20650.lemma_uniform_convex_fluct`,
- `Papers.arxiv_2412_20650.lemma_uniform_convex_mean_of_zero_CTilde`,
- `Papers.arxiv_2412_20650.lemma_uniform_convex_mean_with_z`.

## Source correspondence & errata

- `main.tex` (`arXiv:2412.20650v1`):
  - Section 4 (`\label{lemma: uniform convex}`, `\eqref{eq: uniform convex}`, `lines 1215–1265`).
- As detailed in `Sufficiency.lean` (`erratum2_lemma4_2_mean_counterexample`), Lemma 4.2 part 2 as
  printed at `line 1217` fails when `\widetilde{C} \neq 0`;
  `lemma_uniform_convex_mean_of_zero_CTilde` and `lemma_uniform_convex_mean_with_z` provide the
  exact valid versions.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

section UniformConvexity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-! ### 1. Fluctuation Uniform Convexity (`\eqref{eq: uniform convex}` Part 1) -/

private lemma expectedProcess_const_fun [IsProbabilityMeasure P] {d : ℕ}
    (f : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    expectedProcess P (fun s _ ↦ f s) t = f t := by
  rw [expectedProcess_apply, integral_const, probReal_univ, one_smul]

private lemma integral_expectedProcess_sq_eq_energy [IsProbabilityMeasure P] {T : ℝ≥0} {d : ℕ}
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hv : MemProgressiveL2 ℱ P T v) :
    ∫ t, ‖expectedProcess P v t‖ ^ 2 ∂(timeMeasure T) =
      expectedTimeEnergy P T (fun t _ ↦ expectedProcess P v t) := by
  have hint := integrable_norm_sq_prod hv.expectedProcess
  rw [expectedTimeEnergy_def, integral_prod _ hint]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- **Lemma 4.2, Part 1 (`\eqref{eq: uniform convex}`, `lines 1216, 1222–1242` of `main.tex`)**:
uniform convexity of the closed-loop fluctuation feedback map
`u ↦ u - Θ(y - \mathbb{E}[y])` on `\mathcal{L}^2_\mathbb{F}(0, T; \mathbb{R}^m)` for any
`\Theta \in \mathcal{L}^\infty(0, T; \mathbb{R}^{m \times n})`. -/
theorem lemma_uniform_convex_fluct (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} (hc : IsBoundedCoeffs T c)
    {Θ : ℝ → Matrix (Fin m) (Fin n) ℝ} (hΘ : MemDetLinfty T Θ) :
    ∃ γ > 0, ∀ {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
      {y z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)},
      MemProgressiveL2 ℱ P T u →
      IsStateBSDESol hSW.isFilteredPreBrownian T c 0 0 u y z →
      γ * expectedTimeEnergy P T u ≤ expectedTimeEnergy P T
        (fun t ω ↦ u t ω - matVecMul (Θ (t : ℝ)) (y t ω - expectedProcess P y t)) := by
  have := hSW.isProbabilityMeasure
  let cΘ : MeanFieldCoeffs n m :=
    ⟨fun t ↦ c.A t + c.B t * Θ t, fun t ↦ c.AHat t - c.B t * Θ t, c.B, c.BHat, c.C, c.CHat⟩
  have hcΘ : IsBoundedCoeffs T cΘ :=
    ⟨hc.1.add (hc.2.2.1.mul hΘ), hc.2.1.sub (hc.2.2.1.mul hΘ),
      hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2⟩
  obtain ⟨K, hK0, hK⟩ := exists_energy_bound_isStateBSDESol (ℱ := ℱ) (P := P) hcΘ
  obtain ⟨CΘ, hCΘ0, hCΘ⟩ := hΘ.exists_ae_norm_le
  refine ⟨(2 + 8 * CΘ ^ 2 * K)⁻¹, by positivity, fun {u y z} hu hsol ↦ ?_⟩
  let w : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) :=
    fun t ω ↦ u t ω - matVecMul (Θ (t : ℝ)) (y t ω - expectedProcess P y t)
  have hY_p := hsol.1.memProgressiveL2
  have hw_p : MemProgressiveL2 ℱ P T w := hu.sub ((hY_p.sub hY_p.expectedProcess).matVecMul hΘ)
  have hew : expectedProcess P w =ᵐ[timeMeasure T] expectedProcess P u := by
    filter_upwards [ae_memLp_two_of_memProgressiveL2 hu,
      ae_memLp_two_of_memProgressiveL2 hY_p] with t hut hyt
    have iu := hut.integrable one_le_two
    have iy : Integrable (fun ω ↦ y t ω - expectedProcess P y t) P :=
      (hyt.integrable one_le_two).sub (integrable_const _)
    have im : Integrable (fun ω ↦ matVecMul (Θ (t : ℝ)) (y t ω - expectedProcess P y t)) P := by
      simpa only [matVecCLM_apply] using (matVecCLM (Θ (t : ℝ))).integrable_comp iy
    have h0 : ∫ ω, (y t ω - expectedProcess P y t) ∂P = 0 := by
      rw [integral_sub (hyt.integrable one_le_two) (integrable_const _), integral_const,
        probReal_univ, one_smul, expectedProcess_apply, sub_self]
    have hm0 : ∫ ω, matVecMul (Θ (t : ℝ)) (y t ω - expectedProcess P y t) ∂P = 0 := by
      simpa only [matVecCLM_apply, h0, map_zero] using
        (matVecCLM (Θ (t : ℝ))).integral_comp_comm iy
    rw [expectedProcess_apply, expectedProcess_apply]
    dsimp only [w]
    rw [integral_sub iu im, hm0, sub_zero]
  have hsolΘ : IsStateBSDESol hSW.isFilteredPreBrownian T cΘ 0 0 w y z := by
    obtain ⟨Y₀, hito⟩ := hsol.2.2.2
    have hdrift_eq :
        Function.uncurry
            (meanFieldBSDEDrift P c.A c.AHat c.C c.CHat (stateBSDEInhomog P c 0 u) y z) =ᵐ[
            (timeMeasure T).prod P]
          Function.uncurry
            (meanFieldBSDEDrift P cΘ.A cΘ.AHat cΘ.C cΘ.CHat (stateBSDEInhomog P cΘ 0 w) y z) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hew] with p hp
      simp only [Function.uncurry, meanFieldBSDEDrift_apply, stateBSDEInhomog_apply, cΘ,
        Pi.zero_apply, add_zero, hp]
      simp only [w, add_matVecMul, sub_matVecMul, matVecMul_sub, matVecMul_matVecMul]
      abel
    have hdrift_p : MemProgressiveL2 ℱ P T
        (meanFieldBSDEDrift P cΘ.A cΘ.AHat cΘ.C cΘ.CHat (stateBSDEInhomog P cΘ 0 w) y z) :=
      memProgressiveL2_meanFieldBSDEDrift hcΘ.1 hcΘ.2.1 hcΘ.2.2.2.2.1 hcΘ.2.2.2.2.2
        (memProgressiveL2_stateBSDEInhomog ⟨hcΘ, memProgressiveL2_zero ℱ P T⟩ hw_p) hY_p hsol.2.1
    exact ⟨hsol.1, hsol.2.1, hsol.2.2.1, Y₀, hito.congr hito.memAtTimeL2_init .rfl hdrift_p
      hdrift_eq hito.memProgressiveL2_diffusion .rfl hsol.1.1 hsol.1.2.1 fun _ _ ↦ .rfl⟩
  have hEy_bd : expectedTimeEnergy P T y ≤ K * expectedTimeEnergy P T w := by
    have h1 := (hK hSW.ae_continuous (memProgressiveL2_zero ℱ P T) hw_p hsolΘ).1
    have hnn1 : 0 ≤ ∫ ω, (sSup ((fun t ↦ ‖y t ω‖) '' Icc 0 T)) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ expectedTimeEnergy P T z := expectedTimeEnergy_nonneg P T z
    have h01 : ∫ ω, ‖(0 : Ω → EuclideanSpace ℝ (Fin n)) ω‖ ^ 2 ∂P = 0 := by simp
    have h02 : expectedTimeEnergy P T (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) = 0 := by simp
    rw [h01, h02, zero_add, zero_add] at h1
    linarith
  have hu_ae : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), ‖u p.1 p.2‖ ^ 2 ≤
      2 * ‖w p.1 p.2‖ ^ 2 + 4 * CΘ ^ 2 * (‖y p.1 p.2‖ ^ 2 + ‖expectedProcess P y p.1‖ ^ 2) := by
    have hCΘ_t := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
      (ae_timeMeasure_of_ae_Icc hCΘ)
    filter_upwards [hCΘ_t] with p hp
    have hu_eq : u p.1 p.2 =
        w p.1 p.2 + matVecMul (Θ (p.1 : ℝ)) (y p.1 p.2 - expectedProcess P y p.1) := by
      dsimp only [w]; abel
    have h1 : ‖u p.1 p.2‖ ^ 2 ≤ 2 * ‖w p.1 p.2‖ ^ 2 +
        2 * ‖matVecMul (Θ (p.1 : ℝ)) (y p.1 p.2 - expectedProcess P y p.1)‖ ^ 2 := by
      rw [hu_eq]
      have htr := pow_le_pow_left₀ (norm_nonneg _)
        (norm_add_le (w p.1 p.2)
          (matVecMul (Θ (p.1 : ℝ)) (y p.1 p.2 - expectedProcess P y p.1))) 2
      nlinarith [sq_nonneg (‖w p.1 p.2‖ -
        ‖matVecMul (Θ (p.1 : ℝ)) (y p.1 p.2 - expectedProcess P y p.1)‖)]
    have h2 : ‖matVecMul (Θ (p.1 : ℝ)) (y p.1 p.2 - expectedProcess P y p.1)‖ ^ 2 ≤
        CΘ ^ 2 * ‖y p.1 p.2 - expectedProcess P y p.1‖ ^ 2 := by
      have hm := (norm_matVecMul_le (Θ (p.1 : ℝ)) (y p.1 p.2 - expectedProcess P y p.1)).trans
        (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
      calc ‖matVecMul (Θ (p.1 : ℝ)) (y p.1 p.2 - expectedProcess P y p.1)‖ ^ 2
          ≤ (CΘ * ‖y p.1 p.2 - expectedProcess P y p.1‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hm 2
        _ = CΘ ^ 2 * ‖y p.1 p.2 - expectedProcess P y p.1‖ ^ 2 := by ring
    have h3 : ‖y p.1 p.2 - expectedProcess P y p.1‖ ^ 2 ≤
        2 * (‖y p.1 p.2‖ ^ 2 + ‖expectedProcess P y p.1‖ ^ 2) := by
      have hm := pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_le (y p.1 p.2) (expectedProcess P y p.1)) 2
      nlinarith [sq_nonneg (‖y p.1 p.2‖ - ‖expectedProcess P y p.1‖)]
    nlinarith [sq_nonneg CΘ]
  have iu := integrable_norm_sq_prod hu
  have iw := integrable_norm_sq_prod hw_p
  have iy := integrable_norm_sq_prod hY_p
  have iey := integrable_norm_sq_prod hY_p.expectedProcess
  have iy_add : Integrable (fun p : ℝ≥0 × Ω ↦
      ‖y p.1 p.2‖ ^ 2 + ‖expectedProcess P y p.1‖ ^ 2) ((timeMeasure T).prod P) := iy.add iey
  have irhs : Integrable (fun p : ℝ≥0 × Ω ↦
      2 * ‖w p.1 p.2‖ ^ 2 + 4 * CΘ ^ 2 * (‖y p.1 p.2‖ ^ 2 + ‖expectedProcess P y p.1‖ ^ 2))
      ((timeMeasure T).prod P) :=
    (iw.const_mul 2).add (iy_add.const_mul (4 * CΘ ^ 2))
  have hint_le : expectedTimeEnergy P T u ≤ 2 * expectedTimeEnergy P T w +
      4 * CΘ ^ 2 * (expectedTimeEnergy P T y +
        expectedTimeEnergy P T (fun t _ ↦ expectedProcess P y t)) := by
    rw [expectedTimeEnergy_def]
    refine (integral_mono_ae iu irhs hu_ae).trans_eq ?_
    rw [integral_add (iw.const_mul 2) (iy_add.const_mul (4 * CΘ ^ 2)), integral_const_mul,
      integral_const_mul, integral_add iy iey]
    simp only [expectedTimeEnergy_def]
  have hEy_mean : expectedTimeEnergy P T (fun t _ ↦ expectedProcess P y t) ≤
      expectedTimeEnergy P T y := by
    rw [← integral_expectedProcess_sq_eq_energy hY_p]
    exact expectedTimeEnergy_expectedProcess_le hY_p
  have hcomb : expectedTimeEnergy P T u ≤ (2 + 8 * CΘ ^ 2 * K) * expectedTimeEnergy P T w := by
    nlinarith [sq_nonneg CΘ]
  calc (2 + 8 * CΘ ^ 2 * K)⁻¹ * expectedTimeEnergy P T u
      ≤ (2 + 8 * CΘ ^ 2 * K)⁻¹ * ((2 + 8 * CΘ ^ 2 * K) * expectedTimeEnergy P T w) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = expectedTimeEnergy P T w := by
        rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-! ### 2. Repaired Lemma 4.2 Part 2: Mean Uniform Convexity -/

private lemma expectedProcess_meanFieldBSDEDrift_zero_ae [IsProbabilityMeasure P] {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {y z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hy : MemProgressiveL2 ℱ P T y) (hz : MemProgressiveL2 ℱ P T z)
    (hu : MemProgressiveL2 ℱ P T u) :
    ∀ᵐ t ∂(timeMeasure T),
      expectedProcess P (meanFieldBSDEDrift P c.A c.AHat c.C c.CHat (stateBSDEInhomog P c 0 u)
        y z) t =
        matVecMul (c.ATilde (t : ℝ)) (expectedProcess P y t) +
          matVecMul (c.CTilde (t : ℝ)) (expectedProcess P z t) +
          matVecMul (c.BTilde (t : ℝ)) (expectedProcess P u t) := by
  filter_upwards [ae_memLp_two_of_memProgressiveL2 hy, ae_memLp_two_of_memProgressiveL2 hz,
    ae_memLp_two_of_memProgressiveL2 hu] with t hyt hzt hut
  have iy := hyt.integrable one_le_two; have iz := hzt.integrable one_le_two
  have iu := hut.integrable one_le_two
  have mM {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) {v : Ω → EuclideanSpace ℝ (Fin l)}
      (hv : Integrable v P) : Integrable (fun ω ↦ matVecMul M (v ω)) P := by
    simpa only [matVecCLM_apply] using (matVecCLM M).integrable_comp hv
  have eM {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) {v : Ω → EuclideanSpace ℝ (Fin l)}
      (hv : Integrable v P) : ∫ ω, matVecMul M (v ω) ∂P = matVecMul M (∫ ω, v ω ∂P) := by
    simpa only [matVecCLM_apply] using (matVecCLM M).integral_comp_comm hv
  have a1 := mM (c.A (t : ℝ)) iy
  have a2 : Integrable (fun _ : Ω ↦ matVecMul (c.AHat (t : ℝ)) (∫ ω', y t ω' ∂P)) P :=
    integrable_const _
  have a3 := mM (c.C (t : ℝ)) iz
  have a4 : Integrable (fun _ : Ω ↦ matVecMul (c.CHat (t : ℝ)) (∫ ω', z t ω' ∂P)) P :=
    integrable_const _
  have a5 := mM (c.B (t : ℝ)) iu
  have a6 : Integrable (fun _ : Ω ↦ matVecMul (c.BHat (t : ℝ)) (∫ ω', u t ω' ∂P)) P :=
    integrable_const _
  have a12 : Integrable (fun ω ↦ matVecMul (c.A (t : ℝ)) (y t ω) +
      matVecMul (c.AHat (t : ℝ)) (∫ ω', y t ω' ∂P)) P := a1.add a2
  have a123 : Integrable (fun ω ↦ matVecMul (c.A (t : ℝ)) (y t ω) +
      matVecMul (c.AHat (t : ℝ)) (∫ ω', y t ω' ∂P) + matVecMul (c.C (t : ℝ)) (z t ω)) P :=
    a12.add a3
  have a1234 : Integrable (fun ω ↦ matVecMul (c.A (t : ℝ)) (y t ω) +
      matVecMul (c.AHat (t : ℝ)) (∫ ω', y t ω' ∂P) + matVecMul (c.C (t : ℝ)) (z t ω) +
      matVecMul (c.CHat (t : ℝ)) (∫ ω', z t ω' ∂P)) P := a123.add a4
  have a56 : Integrable (fun ω ↦ matVecMul (c.B (t : ℝ)) (u t ω) +
      matVecMul (c.BHat (t : ℝ)) (∫ ω', u t ω' ∂P)) P := a5.add a6
  simp only [expectedProcess_apply, meanFieldBSDEDrift_apply, stateBSDEInhomog_apply,
    Pi.zero_apply, add_zero]
  rw [integral_add a1234 a56, integral_add a123 a4, integral_add a12 a3, integral_add a1 a2,
    integral_add a5 a6, eM _ iy, eM _ iz, eM _ iu]
  simp only [integral_const, probReal_univ, one_smul, MeanFieldCoeffs.ATilde_apply,
    MeanFieldCoeffs.BTilde_apply, MeanFieldCoeffs.CTilde_apply, add_matVecMul]
  abel

private lemma integrable_expectedProcess_norm_sq [IsProbabilityMeasure P] {T : ℝ≥0} {d : ℕ}
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hv : MemProgressiveL2 ℱ P T v) :
    Integrable (fun t : ℝ≥0 ↦ ‖expectedProcess P v t‖ ^ 2) (timeMeasure T) := by
  have h1 : Integrable (fun p : ℝ≥0 × Ω ↦ ‖expectedProcess P v p.1‖ ^ 2)
      ((timeMeasure T).prod P) := integrable_norm_sq_prod hv.expectedProcess
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h1.integral_prod_left

private lemma exists_mean_energy_bound_of_isStateBSDESol (hSW : IsStandardWienerFiltration ℱ W P)
    {T : ℝ≥0} {c : MeanFieldCoeffs n m} (hc : IsBoundedCoeffs T c)
    {C_CT : ℝ} (hC_CT0 : 0 ≤ C_CT)
    (hC_CT : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ‖c.CTilde t‖ ≤ C_CT)
    {ΘTilde₁ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hΘ₁ : MemDetLinfty T ΘTilde₁)
    {ΘTilde₂ : ℝ → Matrix (Fin m) (Fin n) ℝ} (hΘ₂ : MemDetLinfty T ΘTilde₂) :
    ∃ Kz Mu : ℝ, 0 ≤ Kz ∧ 0 < Mu ∧
      ∀ {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {y z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)},
        MemProgressiveL2 ℱ P T u →
        IsStateBSDESol hSW.isFilteredPreBrownian T c 0 0 u y z →
        ∫ t, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T) ≤
          Kz * C_CT ^ 2 * ∫ t, ‖expectedProcess P z t -
            matVecMul (ΘTilde₁ (t : ℝ)) (expectedProcess P y t)‖ ^ 2 ∂(timeMeasure T) +
          Mu * ∫ t, ‖expectedProcess P u t -
            matVecMul (ΘTilde₂ (t : ℝ)) (expectedProcess P y t)‖ ^ 2 ∂(timeMeasure T) := by
  have := hSW.isProbabilityMeasure
  have hAcl_mem : MemDetLinfty T (fun t ↦ c.ATilde t + c.CTilde t * ΘTilde₁ t +
      c.BTilde t * ΘTilde₂ t) :=
    (hc.memDetLinfty_ATilde.add (hc.memDetLinfty_CTilde.mul hΘ₁)).add
      (hc.memDetLinfty_BTilde.mul hΘ₂)
  obtain ⟨L_A, hLA0, hLA⟩ := hAcl_mem.exists_ae_norm_le
  obtain ⟨L_B, hLB0, hLB⟩ := hc.memDetLinfty_BTilde.exists_ae_norm_le
  obtain ⟨L_Θ2, hLΘ20, hLΘ2⟩ := hΘ₂.exists_ae_norm_le
  let K : ℝ := 4 * L_Θ2 ^ 2 * (T : ℝ) ^ 2 * Real.exp (2 * L_A * (T : ℝ))
  let Mu : ℝ := 2 + K * L_B ^ 2
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K, Mu, hK0, by positivity, fun {u y z} hu hsol ↦ ?_⟩
  have hY_p := hsol.1.memProgressiveL2; have hZ_p := hsol.2.1
  let w₁ : ℝ≥0 → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ expectedProcess P z t - matVecMul (ΘTilde₁ (t : ℝ)) (expectedProcess P y t)
  let w₂ : ℝ≥0 → EuclideanSpace ℝ (Fin m) :=
    fun t ↦ expectedProcess P u t - matVecMul (ΘTilde₂ (t : ℝ)) (expectedProcess P y t)
  have hw₁_p : MemProgressiveL2 ℱ P T (fun t _ ↦ w₁ t) :=
    hZ_p.expectedProcess.sub (hY_p.expectedProcess.matVecMul hΘ₁)
  have hw₂_p : MemProgressiveL2 ℱ P T (fun t _ ↦ w₂ t) :=
    hu.expectedProcess.sub (hY_p.expectedProcess.matVecMul hΘ₂)
  have hw₁_int_t : Integrable (fun t ↦ ‖w₁ t‖) (timeMeasure T) := by
    have h1 : Integrable (fun p : ℝ≥0 × Ω ↦ ‖w₁ p.1‖) ((timeMeasure T).prod P) :=
      (memLp_one_iff_integrable.mp (hw₁_p.2.mono_exponent one_le_two)).norm
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h1.integral_prod_left
  have hw₂_int_t : Integrable (fun t ↦ ‖w₂ t‖) (timeMeasure T) := by
    have h1 : Integrable (fun p : ℝ≥0 × Ω ↦ ‖w₂ p.1‖) ((timeMeasure T).prod P) :=
      (memLp_one_iff_integrable.mp (hw₂_p.2.mono_exponent one_le_two)).norm
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h1.integral_prod_left
  have hw₁_sq : Integrable (fun t ↦ ‖w₁ t‖ ^ 2) (timeMeasure T) := by
    simpa only [expectedProcess_const_fun] using integrable_expectedProcess_norm_sq hw₁_p
  have hw₂_sq : Integrable (fun t ↦ ‖w₂ t‖ ^ 2) (timeMeasure T) := by
    simpa only [expectedProcess_const_fun] using integrable_expectedProcess_norm_sq hw₂_p
  let C₀ : ℝ := ∫ t, (C_CT * ‖w₁ t‖ + L_B * ‖w₂ t‖) ∂(timeMeasure T)
  have hC₀_Icc : C₀ = ∫ s in (0 : ℝ)..(T : ℝ),
      (C_CT * ‖w₁ s.toNNReal‖ + L_B * ‖w₂ s.toNNReal‖) := by
    dsimp only [C₀]
    rw [integral_timeMeasure_eq_setIntegral, ← intervalIntegral.integral_of_le T.coe_nonneg]
  have hC₀_int : IntegrableOn (fun s : ℝ ↦ C_CT * ‖w₁ s.toNNReal‖ + L_B * ‖w₂ s.toNNReal‖)
      (Ioc (0 : ℝ) T) := by
    have h_sum : Integrable (fun t ↦ C_CT * ‖w₁ t‖ + L_B * ‖w₂ t‖) (timeMeasure T) :=
      (hw₁_int_t.const_mul C_CT).add (hw₂_int_t.const_mul L_B)
    have h_map : Integrable ((fun s : ℝ ↦ C_CT * ‖w₁ s.toNNReal‖ + L_B * ‖w₂ s.toNNReal‖) ∘
        ((↑) : ℝ≥0 → ℝ)) (timeMeasure T) := by
      simpa only [Function.comp_def, Real.toNNReal_coe] using h_sum
    rwa [← NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff,
      map_coe_timeMeasure T] at h_map
  obtain ⟨Y₀, hito⟩ := hsol.2.2.2
  let drift := meanFieldBSDEDrift P c.A c.AHat c.C c.CHat (stateBSDEInhomog P c 0 u) y z
  have hdrift_ae : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      expectedProcess P drift s.toNNReal =
        matVecMul (c.ATilde s + c.CTilde s * ΘTilde₁ s + c.BTilde s * ΘTilde₂ s)
          (expectedProcess P y s.toNNReal) +
        matVecMul (c.CTilde s) (w₁ s.toNNReal) + matVecMul (c.BTilde s) (w₂ s.toNNReal) := by
    have htm := expectedProcess_meanFieldBSDEDrift_zero_ae (c := c) hY_p hZ_p hu
    have hmap : ∀ᵐ s : ℝ ∂Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure T),
        expectedProcess P drift s.toNNReal =
          matVecMul (c.ATilde s + c.CTilde s * ΘTilde₁ s + c.BTilde s * ΘTilde₂ s)
            (expectedProcess P y s.toNNReal) +
          matVecMul (c.CTilde s) (w₁ s.toNNReal) + matVecMul (c.BTilde s) (w₂ s.toNNReal) := by
      refine NNReal.isClosedEmbedding_coe.measurableEmbedding.ae_map_iff.mpr
        (htm.mono fun t ht ↦ ?_)
      simp only [Real.toNNReal_coe, drift] at ht ⊢
      rw [ht]
      simp only [w₁, w₂, add_matVecMul, matVecMul_sub, matVecMul_matVecMul]
      abel
    rwa [map_coe_timeMeasure T, Measure.restrict_congr_set Ioc_ae_eq_Icc] at hmap
  have hEy_T : expectedProcess P y T = 0 := by
    rw [expectedProcess_apply, integral_congr_ae hsol.2.2.1, Pi.zero_def, integral_zero]
  have hEy_int : Integrable (fun s : ℝ ↦ expectedProcess P drift s.toNNReal)
      (volume.restrict (Icc (0 : ℝ) T)) := by
    have h1 : Integrable (fun p : ℝ≥0 × Ω ↦ expectedProcess P drift p.1)
        ((timeMeasure T).prod P) :=
      memLp_one_iff_integrable.mp
        (hito.memProgressiveL2_drift.expectedProcess.2.mono_exponent one_le_two)
    have h2 : Integrable (fun t : ℝ≥0 ↦ expectedProcess P drift t) (timeMeasure T) := by
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul, one_smul] using
        h1.integral_prod_left
    have h3 : Integrable ((fun s : ℝ ↦ expectedProcess P drift s.toNNReal) ∘ ((↑) : ℝ≥0 → ℝ))
        (timeMeasure T) := by simpa only [Function.comp_def, Real.toNNReal_coe] using h2
    rw [← NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff,
      map_coe_timeMeasure T, Measure.restrict_congr_set Ioc_ae_eq_Icc] at h3
    exact h3
  have hEy_cont : ContinuousOn (fun t : ℝ ↦ ‖expectedProcess P y t.toNNReal‖) (Icc (0 : ℝ) T) :=
    ((continuousOn_expectedProcess hsol.1).comp continuous_real_toNNReal.continuousOn
      fun t ht ↦ ⟨zero_le, by simpa using Real.toNNReal_le_toNNReal ht.2⟩).norm
  have hgron_le : ∀ t ∈ Icc (0 : ℝ) T,
      ‖expectedProcess P y t.toNNReal‖ ≤ C₀ +
        ∫ s in t..(T : ℝ), L_A * ‖expectedProcess P y s.toNNReal‖ := by
    intro t ht
    have heq_t := expectedProcess_eq_add_intervalIntegral_of_isVecItoProcessOn hSW.ae_continuous
      hito ht
    have heq_T := expectedProcess_eq_add_intervalIntegral_of_isVecItoProcessOn hSW.ae_continuous
      hito ⟨T.coe_nonneg, le_rfl⟩
    rw [Real.toNNReal_coe, hEy_T] at heq_T
    have hsplit : (∫ s in (0 : ℝ)..t, expectedProcess P drift s.toNNReal) +
        (∫ s in t..(T : ℝ), expectedProcess P drift s.toNNReal) =
        ∫ s in (0 : ℝ)..(T : ℝ), expectedProcess P drift s.toNNReal :=
      intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hEy_int.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
          (hEy_int.mono_measure (Measure.restrict_mono (Icc_subset_Icc_left ht.1) le_rfl)))
    have hsub_eq : expectedProcess P y t.toNNReal =
        -(∫ s in t..(T : ℝ), expectedProcess P drift s.toNNReal) := by
      have hsum0 : expectedProcess P y t.toNNReal +
          ∫ s in t..(T : ℝ), expectedProcess P drift s.toNNReal = 0 := by
        rw [heq_t, add_assoc, hsplit, ← heq_T]
      exact eq_neg_of_add_eq_zero_left hsum0
    have hsub_icc : Ioc t (T : ℝ) ⊆ Icc (0 : ℝ) T :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)
    have hbd_ae : ∀ᵐ s ∂volume.restrict (Ioc t (T : ℝ)),
        ‖expectedProcess P drift s.toNNReal‖ ≤
          L_A * ‖expectedProcess P y s.toNNReal‖ +
            (C_CT * ‖w₁ s.toNNReal‖ + L_B * ‖w₂ s.toNNReal‖) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_icc hdrift_ae,
        ae_restrict_of_ae_restrict_of_subset hsub_icc hLA,
        ae_restrict_of_ae_restrict_of_subset hsub_icc hC_CT,
        ae_restrict_of_ae_restrict_of_subset hsub_icc hLB] with s hs hLAs hCs hLBs
      rw [hs]
      calc ‖matVecMul (c.ATilde s + c.CTilde s * ΘTilde₁ s + c.BTilde s * ΘTilde₂ s)
              (expectedProcess P y s.toNNReal) +
            matVecMul (c.CTilde s) (w₁ s.toNNReal) + matVecMul (c.BTilde s) (w₂ s.toNNReal)‖
          ≤ ‖matVecMul (c.ATilde s + c.CTilde s * ΘTilde₁ s + c.BTilde s * ΘTilde₂ s)
              (expectedProcess P y s.toNNReal)‖ +
            ‖matVecMul (c.CTilde s) (w₁ s.toNNReal)‖ +
            ‖matVecMul (c.BTilde s) (w₂ s.toNNReal)‖ :=
            (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ ≤ L_A * ‖expectedProcess P y s.toNNReal‖ + C_CT * ‖w₁ s.toNNReal‖ +
              L_B * ‖w₂ s.toNNReal‖ := by
            gcongr
            · exact (norm_matVecMul_le _ _).trans (mul_le_mul_of_nonneg_right hLAs (norm_nonneg _))
            · exact (norm_matVecMul_le _ _).trans (mul_le_mul_of_nonneg_right hCs (norm_nonneg _))
            · exact (norm_matVecMul_le _ _).trans (mul_le_mul_of_nonneg_right hLBs (norm_nonneg _))
        _ = L_A * ‖expectedProcess P y s.toNNReal‖ +
              (C_CT * ‖w₁ s.toNNReal‖ + L_B * ‖w₂ s.toNNReal‖) := by ring
    have hi_norm : IntegrableOn (fun s : ℝ ↦ ‖expectedProcess P drift s.toNNReal‖)
        (Ioc t (T : ℝ)) :=
      (hEy_int.mono_measure (Measure.restrict_mono hsub_icc le_rfl)).norm
    have hi1 : IntegrableOn (fun s : ℝ ↦ L_A * ‖expectedProcess P y s.toNNReal‖) (Ioc t (T : ℝ)) :=
      ((hEy_cont.mono (Icc_subset_Icc_left ht.1)).const_mul L_A).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hi2 := hC₀_int.mono_set (Ioc_subset_Ioc_left ht.1)
    have hnorm_le := calc ‖expectedProcess P y t.toNNReal‖
        = ‖∫ s in t..(T : ℝ), expectedProcess P drift s.toNNReal‖ := by rw [hsub_eq, norm_neg]
      _ ≤ ∫ s in t..(T : ℝ), ‖expectedProcess P drift s.toNNReal‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.2
      _ = ∫ s in Ioc t (T : ℝ), ‖expectedProcess P drift s.toNNReal‖ :=
          intervalIntegral.integral_of_le ht.2
      _ ≤ ∫ s in Ioc t (T : ℝ), (L_A * ‖expectedProcess P y s.toNNReal‖ +
            (C_CT * ‖w₁ s.toNNReal‖ + L_B * ‖w₂ s.toNNReal‖)) :=
          setIntegral_mono_ae_restrict hi_norm (hi1.add hi2) hbd_ae
      _ = (∫ s in t..(T : ℝ), L_A * ‖expectedProcess P y s.toNNReal‖) +
            ∫ s in t..(T : ℝ), (C_CT * ‖w₁ s.toNNReal‖ + L_B * ‖w₂ s.toNNReal‖) := by
          rw [integral_add hi1 hi2, ← intervalIntegral.integral_of_le ht.2,
            ← intervalIntegral.integral_of_le ht.2]
    have hC₀_mono : ∫ s in t..(T : ℝ), (C_CT * ‖w₁ s.toNNReal‖ + L_B * ‖w₂ s.toNNReal‖) ≤ C₀ := by
      rw [hC₀_Icc, intervalIntegral.integral_of_le ht.2,
        intervalIntegral.integral_of_le T.coe_nonneg]
      exact setIntegral_mono_set hC₀_int (.of_forall fun _ ↦ add_nonneg
        (mul_nonneg hC_CT0 (norm_nonneg _)) (mul_nonneg hLB0 (norm_nonneg _)))
        (Eventually.of_forall (Ioc_subset_Ioc_left ht.1))
    linarith
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right hEy_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (.of_forall fun _ ↦ hLA0) hgron_le
  have hEy_sup_sq : ∀ t ≤ T, ‖expectedProcess P y t‖ ^ 2 ≤
      Real.exp (2 * L_A * (T : ℝ)) * C₀ ^ 2 := fun t ht ↦ by
    have h1 := hgron (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
    rw [Real.toNNReal_coe] at h1
    have hexp_le : Real.exp (∫ _ in (t : ℝ)..(T : ℝ), L_A) ≤ Real.exp (L_A * (T : ℝ)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      exact Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ (t : ℝ) from t.coe_nonneg])
    have hC₀0 : 0 ≤ C₀ := integral_nonneg fun _ ↦ add_nonneg
      (mul_nonneg hC_CT0 (norm_nonneg _)) (mul_nonneg hLB0 (norm_nonneg _))
    have h2 : ‖expectedProcess P y t‖ ≤ C₀ * Real.exp (L_A * (T : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_left hexp_le hC₀0)
    calc ‖expectedProcess P y t‖ ^ 2
        ≤ (C₀ * Real.exp (L_A * (T : ℝ))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = Real.exp (2 * L_A * (T : ℝ)) * C₀ ^ 2 := by
          rw [mul_pow, sq (Real.exp (L_A * (T : ℝ))), ← Real.exp_add,
            show L_A * (T : ℝ) + L_A * (T : ℝ) = 2 * L_A * (T : ℝ) by ring]; ring
  have hC₀_sq_le : C₀ ^ 2 ≤ (T : ℝ) * (2 * C_CT ^ 2 * ∫ t, ‖w₁ t‖ ^ 2 ∂(timeMeasure T) +
      2 * L_B ^ 2 * ∫ t, ‖w₂ t‖ ^ 2 ∂(timeMeasure T)) := by
    have hC₀_set :
        C₀ = ∫ t in Ioc (0 : ℝ≥0) T, (C_CT * ‖w₁ t‖ + L_B * ‖w₂ t‖) ∂(timeMeasure T) := by
      dsimp only [C₀]
      rw [← integral_indicator measurableSet_Ioc]
      exact integral_congr_ae ((ae_timeMeasure_mem_Ioc T).mono fun t ht ↦
        (Set.indicator_of_mem ht (fun s ↦ C_CT * ‖w₁ s‖ + L_B * ‖w₂ s‖)).symm)
    have hsq_int : Integrable (fun t ↦ (C_CT * ‖w₁ t‖ + L_B * ‖w₂ t‖) ^ 2) (timeMeasure T) := by
      have hi1 := hw₁_sq.const_mul (2 * C_CT ^ 2)
      have hi2 := hw₂_sq.const_mul (2 * L_B ^ 2)
      refine (hi1.add hi2).mono' ((hw₁_int_t.const_mul C_CT |>.add
        (hw₂_int_t.const_mul L_B)).aestronglyMeasurable.pow 2) (.of_forall fun t ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (C_CT * ‖w₁ t‖ - L_B * ‖w₂ t‖)]
    have hh_int : Integrable (fun t ↦ C_CT * ‖w₁ t‖ + L_B * ‖w₂ t‖) (timeMeasure T) :=
      (hw₁_int_t.const_mul C_CT).add (hw₂_int_t.const_mul L_B)
    have hcs := sq_setIntegral_Ioc_real_le_of_integrable (T := T) zero_le le_rfl
      hh_int.integrableOn hsq_int.integrableOn
    rw [← hC₀_set, NNReal.coe_zero, sub_zero] at hcs
    have h_mono : ∫ t in Ioc (0 : ℝ≥0) T, (C_CT * ‖w₁ t‖ + L_B * ‖w₂ t‖) ^ 2 ∂(timeMeasure T) ≤
        2 * C_CT ^ 2 * ∫ t, ‖w₁ t‖ ^ 2 ∂(timeMeasure T) +
          2 * L_B ^ 2 * ∫ t, ‖w₂ t‖ ^ 2 ∂(timeMeasure T) := by
      calc ∫ t in Ioc (0 : ℝ≥0) T, (C_CT * ‖w₁ t‖ + L_B * ‖w₂ t‖) ^ 2 ∂(timeMeasure T)
          ≤ ∫ t, (C_CT * ‖w₁ t‖ + L_B * ‖w₂ t‖) ^ 2 ∂(timeMeasure T) :=
            setIntegral_le_integral hsq_int (.of_forall fun _ ↦ sq_nonneg _)
        _ ≤ ∫ t, (2 * C_CT ^ 2 * ‖w₁ t‖ ^ 2 + 2 * L_B ^ 2 * ‖w₂ t‖ ^ 2) ∂(timeMeasure T) :=
            integral_mono hsq_int ((hw₁_sq.const_mul _).add (hw₂_sq.const_mul _)) fun t ↦ by
              nlinarith [sq_nonneg (C_CT * ‖w₁ t‖ - L_B * ‖w₂ t‖)]
        _ = 2 * C_CT ^ 2 * ∫ t, ‖w₁ t‖ ^ 2 ∂(timeMeasure T) +
              2 * L_B ^ 2 * ∫ t, ‖w₂ t‖ ^ 2 ∂(timeMeasure T) := by
            rw [integral_add (hw₁_sq.const_mul _) (hw₂_sq.const_mul _), integral_const_mul,
              integral_const_mul]
    exact hcs.trans (mul_le_mul_of_nonneg_left h_mono T.coe_nonneg)
  have hEy_int_le : ∫ t, ‖expectedProcess P y t‖ ^ 2 ∂(timeMeasure T) ≤
      (T : ℝ) ^ 2 * Real.exp (2 * L_A * (T : ℝ)) *
        (2 * C_CT ^ 2 * ∫ t, ‖w₁ t‖ ^ 2 ∂(timeMeasure T) +
          2 * L_B ^ 2 * ∫ t, ‖w₂ t‖ ^ 2 ∂(timeMeasure T)) := by
    have hm_T : (timeMeasure T).real univ = (T : ℝ) := by simp [Measure.real_def]
    have hconst_le : ∫ t, ‖expectedProcess P y t‖ ^ 2 ∂(timeMeasure T) ≤
        (T : ℝ) * (Real.exp (2 * L_A * (T : ℝ)) * C₀ ^ 2) := by
      calc ∫ t, ‖expectedProcess P y t‖ ^ 2 ∂(timeMeasure T)
          ≤ ∫ _ : ℝ≥0, Real.exp (2 * L_A * (T : ℝ)) * C₀ ^ 2 ∂(timeMeasure T) := by
            refine integral_mono_ae (integrable_expectedProcess_norm_sq hY_p)
              (integrable_const _) ?_
            exact (ae_timeMeasure_mem_Ioc T).mono fun t ht ↦ hEy_sup_sq t ht.2
        _ = (T : ℝ) * (Real.exp (2 * L_A * (T : ℝ)) * C₀ ^ 2) := by
            rw [integral_const, hm_T, smul_eq_mul]
    calc ∫ t, ‖expectedProcess P y t‖ ^ 2 ∂(timeMeasure T)
        ≤ (T : ℝ) * (Real.exp (2 * L_A * (T : ℝ)) * C₀ ^ 2) := hconst_le
      _ ≤ (T : ℝ) * (Real.exp (2 * L_A * (T : ℝ)) * ((T : ℝ) *
            (2 * C_CT ^ 2 * ∫ t, ‖w₁ t‖ ^ 2 ∂(timeMeasure T) +
              2 * L_B ^ 2 * ∫ t, ‖w₂ t‖ ^ 2 ∂(timeMeasure T)))) := by gcongr
      _ = (T : ℝ) ^ 2 * Real.exp (2 * L_A * (T : ℝ)) * (2 * C_CT ^ 2 *
            ∫ t, ‖w₁ t‖ ^ 2 ∂(timeMeasure T) + 2 * L_B ^ 2 * ∫ t, ‖w₂ t‖ ^ 2 ∂(timeMeasure T)) := by
          ring
  have hEu_int_le : ∫ t, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T) ≤
      2 * ∫ t, ‖w₂ t‖ ^ 2 ∂(timeMeasure T) +
        2 * L_Θ2 ^ 2 * ∫ t, ‖expectedProcess P y t‖ ^ 2 ∂(timeMeasure T) := by
    have hΘ_tm := ae_timeMeasure_of_ae_Icc hLΘ2
    have h_ae : ∀ᵐ t ∂(timeMeasure T), ‖expectedProcess P u t‖ ^ 2 ≤
        2 * ‖w₂ t‖ ^ 2 + 2 * L_Θ2 ^ 2 * ‖expectedProcess P y t‖ ^ 2 := by
      filter_upwards [hΘ_tm] with t ht
      have heq : expectedProcess P u t =
          w₂ t + matVecMul (ΘTilde₂ (t : ℝ)) (expectedProcess P y t) := by
        dsimp only [w₂]; abel
      have h1 : ‖expectedProcess P u t‖ ^ 2 ≤ 2 * ‖w₂ t‖ ^ 2 +
          2 * ‖matVecMul (ΘTilde₂ (t : ℝ)) (expectedProcess P y t)‖ ^ 2 := by
        rw [heq]
        have htr := pow_le_pow_left₀ (norm_nonneg _)
          (norm_add_le (w₂ t) (matVecMul (ΘTilde₂ (t : ℝ)) (expectedProcess P y t))) 2
        nlinarith [sq_nonneg (‖w₂ t‖ - ‖matVecMul (ΘTilde₂ (t : ℝ)) (expectedProcess P y t)‖)]
      have h2 : ‖matVecMul (ΘTilde₂ (t : ℝ)) (expectedProcess P y t)‖ ^ 2 ≤
          L_Θ2 ^ 2 * ‖expectedProcess P y t‖ ^ 2 := by
        have hm := (norm_matVecMul_le (ΘTilde₂ (t : ℝ)) (expectedProcess P y t)).trans
          (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
        calc ‖matVecMul (ΘTilde₂ (t : ℝ)) (expectedProcess P y t)‖ ^ 2
            ≤ (L_Θ2 * ‖expectedProcess P y t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hm 2
          _ = L_Θ2 ^ 2 * ‖expectedProcess P y t‖ ^ 2 := by ring
      linarith
    have i1 := integrable_expectedProcess_norm_sq hu
    have i2 : Integrable (fun t ↦ 2 * ‖w₂ t‖ ^ 2 +
        2 * L_Θ2 ^ 2 * ‖expectedProcess P y t‖ ^ 2) (timeMeasure T) :=
      (hw₂_sq.const_mul 2).add ((integrable_expectedProcess_norm_sq hY_p).const_mul
        (2 * L_Θ2 ^ 2))
    refine (integral_mono_ae i1 i2 h_ae).trans_eq ?_
    rw [integral_add (hw₂_sq.const_mul 2)
        ((integrable_expectedProcess_norm_sq hY_p).const_mul (2 * L_Θ2 ^ 2)),
      integral_const_mul, integral_const_mul]
  calc ∫ t, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T)
      ≤ 2 * ∫ t, ‖w₂ t‖ ^ 2 ∂(timeMeasure T) +
          2 * L_Θ2 ^ 2 * ∫ t, ‖expectedProcess P y t‖ ^ 2 ∂(timeMeasure T) := hEu_int_le
    _ ≤ 2 * ∫ t, ‖w₂ t‖ ^ 2 ∂(timeMeasure T) +
          2 * L_Θ2 ^ 2 * ((T : ℝ) ^ 2 * Real.exp (2 * L_A * (T : ℝ)) *
            (2 * C_CT ^ 2 * ∫ t, ‖w₁ t‖ ^ 2 ∂(timeMeasure T) +
              2 * L_B ^ 2 * ∫ t, ‖w₂ t‖ ^ 2 ∂(timeMeasure T))) := by gcongr
    _ = K * C_CT ^ 2 * ∫ t, ‖w₁ t‖ ^ 2 ∂(timeMeasure T) +
          Mu * ∫ t, ‖w₂ t‖ ^ 2 ∂(timeMeasure T) := by
        dsimp only [Mu, K]; ring

/-- **Repaired Lemma 4.2, Part 2 (`\eqref{eq: uniform convex}` part 2 when `\widetilde{C} = 0`)**:
recovering the exact statement claimed at `line 1217` of `main.tex` whenever
`C + \widehat{C} = 0` a.e. on `[0, T]`. -/
theorem lemma_uniform_convex_mean_of_zero_CTilde (hSW : IsStandardWienerFiltration ℱ W P)
    {T : ℝ≥0} {c : MeanFieldCoeffs n m} (hc : IsBoundedCoeffs T c)
    (hcCT : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), c.CTilde t = 0)
    {ΘTilde : ℝ → Matrix (Fin m) (Fin n) ℝ} (hΘ : MemDetLinfty T ΘTilde) :
    ∃ γ > 0, ∀ {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
      {y z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)},
      MemProgressiveL2 ℱ P T u →
      IsStateBSDESol hSW.isFilteredPreBrownian T c 0 0 u y z →
      γ * ∫ t, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T) ≤
        ∫ t, ‖expectedProcess P u t -
          matVecMul (ΘTilde (t : ℝ)) (expectedProcess P y t)‖ ^ 2 ∂(timeMeasure T) := by
  obtain ⟨Kz, Mu, _, hMu, hbd⟩ := exists_mean_energy_bound_of_isStateBSDESol hSW hc
    (C_CT := 0) le_rfl (hcCT.mono fun t ht ↦ by rw [ht, norm_zero]) (memDetLinfty_zero T) hΘ
  refine ⟨Mu⁻¹, by positivity, fun {u y z} hu hsol ↦ ?_⟩
  have h1 := hbd hu hsol
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
    zero_add] at h1
  calc Mu⁻¹ * ∫ t, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T)
      ≤ Mu⁻¹ * (Mu * ∫ t, ‖expectedProcess P u t -
          matVecMul (ΘTilde (t : ℝ)) (expectedProcess P y t)‖ ^ 2 ∂(timeMeasure T)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ∫ t, ‖expectedProcess P u t -
          matVecMul (ΘTilde (t : ℝ)) (expectedProcess P y t)‖ ^ 2 ∂(timeMeasure T) := by
        rw [← mul_assoc, inv_mul_cancel₀ hMu.ne', one_mul]

/-- **Repaired Lemma 4.2, Part 2 for general bounded coefficients (`lines 1217, 1387–1395`)**:
uniform convexity of the mean pair
`(\mathbb{E}[z] - \widetilde{\Theta}_1 \mathbb{E}[y],`
`\mathbb{E}[u] - \widetilde{\Theta}_2 \mathbb{E}[y])`
for any `\widetilde{\Theta}_1 \in \mathcal{L}^\infty(0, T; \mathbb{R}^{n \times n})` and
`\widetilde{\Theta}_2 \in \mathcal{L}^\infty(0, T; \mathbb{R}^{m \times n})`. -/
theorem lemma_uniform_convex_mean_with_z (hSW : IsStandardWienerFiltration ℱ W P)
    {T : ℝ≥0} {c : MeanFieldCoeffs n m} (hc : IsBoundedCoeffs T c)
    {ΘTilde₁ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hΘ₁ : MemDetLinfty T ΘTilde₁)
    {ΘTilde₂ : ℝ → Matrix (Fin m) (Fin n) ℝ} (hΘ₂ : MemDetLinfty T ΘTilde₂) :
    ∃ γ > 0, ∀ {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
      {y z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)},
      MemProgressiveL2 ℱ P T u →
      IsStateBSDESol hSW.isFilteredPreBrownian T c 0 0 u y z →
      γ * ∫ t, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T) ≤
        ∫ t, ‖expectedProcess P z t -
            matVecMul (ΘTilde₁ (t : ℝ)) (expectedProcess P y t)‖ ^ 2 ∂(timeMeasure T) +
          ∫ t, ‖expectedProcess P u t -
            matVecMul (ΘTilde₂ (t : ℝ)) (expectedProcess P y t)‖ ^ 2 ∂(timeMeasure T) := by
  obtain ⟨C_CT, hC_CT0, hC_CT⟩ := hc.memDetLinfty_CTilde.exists_ae_norm_le
  obtain ⟨Kz, Mu, hKz0, hMu, hbd⟩ :=
    exists_mean_energy_bound_of_isStateBSDESol hSW hc hC_CT0 hC_CT hΘ₁ hΘ₂
  let M : ℝ := max (Kz * C_CT ^ 2) Mu
  have hM_pos : 0 < M := lt_of_lt_of_le hMu (le_max_right _ _)
  refine ⟨M⁻¹, by positivity, fun {u y z} hu hsol ↦ ?_⟩
  have h1 := hbd hu hsol
  have hz_nn : 0 ≤ ∫ t, ‖expectedProcess P z t -
      matVecMul (ΘTilde₁ (t : ℝ)) (expectedProcess P y t)‖ ^ 2 ∂(timeMeasure T) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hu_nn : 0 ≤ ∫ t, ‖expectedProcess P u t -
      matVecMul (ΘTilde₂ (t : ℝ)) (expectedProcess P y t)‖ ^ 2 ∂(timeMeasure T) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : ∫ t, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T) ≤
      M * (∫ t, ‖expectedProcess P z t -
          matVecMul (ΘTilde₁ (t : ℝ)) (expectedProcess P y t)‖ ^ 2 ∂(timeMeasure T) +
        ∫ t, ‖expectedProcess P u t -
          matVecMul (ΘTilde₂ (t : ℝ)) (expectedProcess P y t)‖ ^ 2 ∂(timeMeasure T)) := by
    calc ∫ t, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T)
        ≤ Kz * C_CT ^ 2 * ∫ t, ‖expectedProcess P z t -
            matVecMul (ΘTilde₁ (t : ℝ)) (expectedProcess P y t)‖ ^ 2 ∂(timeMeasure T) +
          Mu * ∫ t, ‖expectedProcess P u t -
            matVecMul (ΘTilde₂ (t : ℝ)) (expectedProcess P y t)‖ ^ 2 ∂(timeMeasure T) := h1
      _ ≤ M * ∫ t, ‖expectedProcess P z t -
            matVecMul (ΘTilde₁ (t : ℝ)) (expectedProcess P y t)‖ ^ 2 ∂(timeMeasure T) +
          M * ∫ t, ‖expectedProcess P u t -
            matVecMul (ΘTilde₂ (t : ℝ)) (expectedProcess P y t)‖ ^ 2 ∂(timeMeasure T) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = M * (∫ t, ‖expectedProcess P z t -
            matVecMul (ΘTilde₁ (t : ℝ)) (expectedProcess P y t)‖ ^ 2 ∂(timeMeasure T) +
          ∫ t, ‖expectedProcess P u t -
            matVecMul (ΘTilde₂ (t : ℝ)) (expectedProcess P y t)‖ ^ 2 ∂(timeMeasure T)) := by ring
  calc M⁻¹ * ∫ t, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T)
      ≤ M⁻¹ * (M * (∫ t, ‖expectedProcess P z t -
            matVecMul (ΘTilde₁ (t : ℝ)) (expectedProcess P y t)‖ ^ 2 ∂(timeMeasure T) +
          ∫ t, ‖expectedProcess P u t -
            matVecMul (ΘTilde₂ (t : ℝ)) (expectedProcess P y t)‖ ^ 2 ∂(timeMeasure T))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ∫ t, ‖expectedProcess P z t -
            matVecMul (ΘTilde₁ (t : ℝ)) (expectedProcess P y t)‖ ^ 2 ∂(timeMeasure T) +
          ∫ t, ‖expectedProcess P u t -
            matVecMul (ΘTilde₂ (t : ℝ)) (expectedProcess P y t)‖ ^ 2 ∂(timeMeasure T) := by
        rw [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]

end UniformConvexity

end Papers.arxiv_2412_20650

end
