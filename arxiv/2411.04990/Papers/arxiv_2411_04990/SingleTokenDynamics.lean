module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Yury Polyanskiy, Philippe
   Rigollet, "Clustering in Causal Attention Masking", arXiv:2411.04990 (v1),
   https://arxiv.org/abs/2411.04990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04990.SingleTokenLinear

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Papers.arxiv_2411_04990.SingleTokenSpectral
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Top-Spectral Convergence Rates for Single-Token Causal Attention Dynamics

Asymptotic convergence rates for a single token evolving under the projected linear ODE
`x'(t) = tangentProj (x t) (matrixToCLM V (x t))` on the unit sphere `S^{d-1}`, built atop the
linear flow representation (`SingleTokenLinear`) and spectral Jordan-block decomposition
(`SingleTokenSpectral`).

## Main declarations

- `Papers.«arxiv-2411.04990».single_token_asymptotic_rates`: uniform-spherical almost-everywhere
  exponential convergence `≤ C₁ exp(-c₁ t)` to `L' ∩ S^{d-1}` and inverse-linear convergence
  `≤ C₂ t⁻¹` to `L ∩ S^{d-1}` with independent positive constants `C₁, c₁, C₂ > 0`.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2411.04990v1`),
Section 3 (`Lemma \ref{lemma1}`, repaired with independent constants; see
`SingleTokenCounterexample` for the full-measure counterexample to a single shared constant).
-/

public section

namespace Papers.arxiv_2411_04990

open Filter MeasureTheory Metric Real Set Topology TauCeti
open scoped BigOperators InnerProductSpace Matrix TensorProduct

section SingleTokenRates

private instance instFiniteDimensionalComplexification (d : ℕ) :
    FiniteDimensional ℂ (Complexification (EuclideanSpace ℝ (Fin d))) :=
  (tensorEquivComplexification (EuclideanSpace ℝ (Fin d))).finiteDimensional

private lemma singleToken_sub_term_bound {d : ℕ} (hd : 0 < d)
    (V : Matrix (Fin d) (Fin d) ℝ)
    (P : ℂ → Complexification (EuclideanSpace ℝ (Fin d)) →ₗ[ℂ]
      Complexification (EuclideanSpace ℝ (Fin d)))
    (hP_mem : ∀ μ z, P μ z ∈
      Module.End.maxGenEigenspace (matrixToCLM V).complexify.toLinearMap μ)
    (v₀ : Complexification (EuclideanSpace ℝ (Fin d)))
    {gap : ℝ} (hgap_pos : 0 < gap)
    {μ : ℂ} (hμ_le : μ.re ≤ topEigenRealPart hd V - gap) :
    ∃ C_μ > 0, ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp ((t : ℂ) • (matrixToCLM V).complexify) (P μ v₀)‖ ≤
        C_μ * Real.exp ((topEigenRealPart hd V - gap / 2) * t) := by
  let E := EuclideanSpace ℝ (Fin d)
  let ℂE := Complexification E
  let Aℂ := (matrixToCLM V).complexify
  let T : Module.End ℂ ℂE := Aℂ.toLinearMap
  let lamMax := topEigenRealPart hd V
  have hd_kill : ((Aℂ - μ • (1 : ℂE →L[ℂ] ℂE)) ^ d) (P μ v₀) = 0 := by
    have hmem : P μ v₀ ∈ T.maxGenEigenspace μ := hP_mem μ v₀
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank] at hmem
    have hfin : Module.finrank ℂ ℂE = d := by
      rw [← (tensorEquivComplexification E).finrank_eq, Module.finrank_baseChange,
        finrank_euclideanSpace_fin]
    rw [hfin, Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hmem
    exact (clm_sub_smul_pow_apply Aℂ μ d (P μ v₀)).trans hmem
  have hj_bound : ∀ j : ℕ, ∃ M_j > 0, ∀ t : ℝ, 0 ≤ t →
      (t ^ j / (j.factorial : ℝ)) * Real.exp (-(gap / 2) * t) *
        ‖((T - μ • 1) ^ j) (P μ v₀)‖ ≤ M_j := by
    intro j
    obtain ⟨M, _, hM⟩ := exists_bound_pow_mul_exp_neg (by positivity : 0 < gap / 2) j
    refine ⟨(M / (j.factorial : ℝ)) * ‖((T - μ • 1) ^ j) (P μ v₀)‖ + 1, by positivity,
      fun t ht ↦ ?_⟩
    have hMj := hM t ht
    calc
      (t ^ j / (j.factorial : ℝ)) * Real.exp (-(gap / 2) * t) * ‖((T - μ • 1) ^ j) (P μ v₀)‖
          = ((t ^ j * Real.exp (-(gap / 2) * t)) / (j.factorial : ℝ)) *
              ‖((T - μ • 1) ^ j) (P μ v₀)‖ := by ring
      _ ≤ (M / (j.factorial : ℝ)) * ‖((T - μ • 1) ^ j) (P μ v₀)‖ := by gcongr
      _ ≤ (M / (j.factorial : ℝ)) * ‖((T - μ • 1) ^ j) (P μ v₀)‖ + 1 := by linarith
  choose M hM_pos hM using hj_bound
  refine ⟨(∑ j ∈ Finset.range d, M j) + 1, by
    have hnn : 0 ≤ ∑ j ∈ Finset.range d, M j := Finset.sum_nonneg fun j _ ↦ (hM_pos j).le
    linarith, fun t ht ↦ ?_⟩
  rw [exp_smul_apply_of_pow_eq_zero Aℂ hd_kill (t : ℂ), norm_smul, Complex.norm_exp,
    show (μ * (t : ℂ)).re = μ.re * t by simp]
  have hsum_le : ‖∑ j ∈ Finset.range d,
      ((t : ℂ) ^ j / (j.factorial : ℂ)) • (((Aℂ - μ • 1) ^ j) (P μ v₀))‖ ≤
      (∑ j ∈ Finset.range d, M j) * Real.exp ((gap / 2) * t) := by
    calc
      ‖∑ j ∈ Finset.range d,
          ((t : ℂ) ^ j / (j.factorial : ℂ)) • (((Aℂ - μ • 1) ^ j) (P μ v₀))‖
          ≤ ∑ j ∈ Finset.range d,
              ‖((t : ℂ) ^ j / (j.factorial : ℂ)) • (((Aℂ - μ • 1) ^ j) (P μ v₀))‖ :=
            norm_sum_le _ _
      _ = ∑ j ∈ Finset.range d,
              (t ^ j / (j.factorial : ℝ)) * ‖((T - μ • 1) ^ j) (P μ v₀)‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [norm_smul, norm_div, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg ht, Complex.norm_natCast, clm_sub_smul_pow_apply]
            rfl
      _ ≤ ∑ j ∈ Finset.range d, M j * Real.exp ((gap / 2) * t) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hMj := hM j t ht
            have hexp_mul : Real.exp (-(gap / 2) * t) * Real.exp ((gap / 2) * t) = 1 := by
              rw [← Real.exp_add]; simp
            calc
              (t ^ j / (j.factorial : ℝ)) * ‖((T - μ • 1) ^ j) (P μ v₀)‖
                  = (t ^ j / (j.factorial : ℝ)) * ‖((T - μ • 1) ^ j) (P μ v₀)‖ *
                      (Real.exp (-(gap / 2) * t) * Real.exp ((gap / 2) * t)) := by
                        rw [hexp_mul, mul_one]
              _ = ((t ^ j / (j.factorial : ℝ)) * Real.exp (-(gap / 2) * t) *
                      ‖((T - μ • 1) ^ j) (P μ v₀)‖) * Real.exp ((gap / 2) * t) := by ring
              _ ≤ M j * Real.exp ((gap / 2) * t) := by gcongr
      _ = (∑ j ∈ Finset.range d, M j) * Real.exp ((gap / 2) * t) := by rw [Finset.sum_mul]
  have hexp_le : Real.exp (μ.re * t) ≤ Real.exp ((lamMax - gap) * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hμ_le ht)
  have hexp_prod : Real.exp ((lamMax - gap) * t) * Real.exp ((gap / 2) * t) =
      Real.exp ((lamMax - gap / 2) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    Real.exp (μ.re * t) * ‖∑ j ∈ Finset.range d,
        ((t : ℂ) ^ j / (j.factorial : ℂ)) • (((Aℂ - μ • 1) ^ j) (P μ v₀))‖
        ≤ Real.exp ((lamMax - gap) * t) *
            ((∑ j ∈ Finset.range d, M j) * Real.exp ((gap / 2) * t)) := by gcongr
    _ = (∑ j ∈ Finset.range d, M j) * Real.exp ((lamMax - gap / 2) * t) := by
          rw [← mul_assoc, mul_comm (Real.exp ((lamMax - gap) * t)), mul_assoc, hexp_prod]
    _ ≤ ((∑ j ∈ Finset.range d, M j) + 1) * Real.exp ((lamMax - gap / 2) * t) := by
          gcongr; linarith

private lemma singleToken_z_sub_bound {d : ℕ} (hd : 0 < d)
    (V : Matrix (Fin d) (Fin d) ℝ)
    (P : ℂ → Complexification (EuclideanSpace ℝ (Fin d)) →ₗ[ℂ]
      Complexification (EuclideanSpace ℝ (Fin d)))
    (hP_mem : ∀ μ z, P μ z ∈
      Module.End.maxGenEigenspace (matrixToCLM V).complexify.toLinearMap μ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ gap > 0, ∃ C_sub > 0, ∀ t : ℝ, 0 ≤ t →
      ‖singleTokenZSub hd V P x₀ t‖ ≤ C_sub * Real.exp ((topEigenRealPart hd V - gap / 2) * t) := by
  let lamMax := topEigenRealPart hd V
  let S_sub := (complexEigenvalues V).filter fun μ ↦ μ.re < lamMax
  let v₀ := Complexification.ofReal x₀
  let Aℂ := (matrixToCLM V).complexify
  let gap : ℝ := if h : S_sub.Nonempty then lamMax - S_sub.sup' h Complex.re else 1
  have hgap_pos : 0 < gap := by
    by_cases hne : S_sub.Nonempty
    · simp only [gap, hne, ↓reduceDIte]
      obtain ⟨μ, hμ, hμeq⟩ := S_sub.exists_mem_eq_sup' hne Complex.re
      have hlt : μ.re < lamMax := (Finset.mem_filter.mp hμ).2
      linarith [hμeq]
    · simp only [gap, hne, ↓reduceDIte]
      norm_num
  have hterm : ∀ μ ∈ S_sub, ∃ C_μ > 0, ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp ((t : ℂ) • Aℂ) (P μ v₀)‖ ≤ C_μ * Real.exp ((lamMax - gap / 2) * t) :=
    fun μ hμ ↦ singleToken_sub_term_bound hd V P hP_mem v₀ hgap_pos (by
      have hne : S_sub.Nonempty := ⟨μ, hμ⟩
      simp only [gap, hne, ↓reduceDIte]
      have hsup := Finset.le_sup' Complex.re hμ
      linarith)
  choose C_μ hC_μ_pos hC_μ using fun μ : S_sub ↦ hterm μ.1 μ.2
  refine ⟨gap, hgap_pos, (∑ μ : S_sub, C_μ μ) + 1, by
    have hnn : 0 ≤ ∑ μ : S_sub, C_μ μ := Finset.sum_nonneg fun μ _ ↦ (hC_μ_pos μ).le
    linarith, fun t ht ↦ ?_⟩
  rw [singleTokenZSub_def]
  change ‖NormedSpace.exp ((t : ℂ) • Aℂ) (∑ μ ∈ S_sub, P μ v₀)‖ ≤ _
  simp only [map_sum]
  calc
    ‖∑ μ ∈ S_sub, NormedSpace.exp ((t : ℂ) • Aℂ) (P μ v₀)‖
        ≤ ∑ μ ∈ S_sub, ‖NormedSpace.exp ((t : ℂ) • Aℂ) (P μ v₀)‖ := norm_sum_le _ _
    _ = ∑ μ : S_sub, ‖NormedSpace.exp ((t : ℂ) • Aℂ) (P μ.1 v₀)‖ :=
        (Finset.sum_coe_sort S_sub _).symm
    _ ≤ ∑ μ : S_sub, C_μ μ * Real.exp ((lamMax - gap / 2) * t) :=
        Finset.sum_le_sum fun μ _ ↦ hC_μ μ t ht
    _ = (∑ μ : S_sub, C_μ μ) * Real.exp ((lamMax - gap / 2) * t) := (Finset.sum_mul _ _ _).symm
    _ ≤ ((∑ μ : S_sub, C_μ μ) + 1) * Real.exp ((lamMax - gap / 2) * t) := by
        gcongr; linarith

private lemma singleToken_z_rem_bound {d : ℕ} (hd : 0 < d)
    (V : Matrix (Fin d) (Fin d) ℝ)
    (P : ℂ → Complexification (EuclideanSpace ℝ (Fin d)) →ₗ[ℂ]
      Complexification (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ C_rem ≥ 0, ∀ t : ℝ, 1 ≤ t →
      ‖singleTokenZRem hd V P x₀ t‖ ≤
        C_rem * Real.exp (topEigenRealPart hd V * t) *
          t ^ (maxTopJordanBlockSize hd V - 1 - 1) := by
  let T := (matrixToCLM V).complexify.toLinearMap
  let lamMax := topEigenRealPart hd V
  let S_top := (complexEigenvalues V).filter fun μ ↦ μ.re = lamMax
  let ν := maxTopJordanBlockSize hd V - 1
  let v₀ := Complexification.ofReal x₀
  by_cases hν0 : ν = 0
  · refine ⟨0, le_rfl, fun t _ ↦ ?_⟩
    rw [singleTokenZRem_def]
    simp [show maxTopJordanBlockSize hd V - 1 = 0 from hν0]
  · have hν_pos : 0 < ν := Nat.pos_of_ne_zero hν0
    let C_rem : ℝ := ∑ μ ∈ S_top, ∑ j ∈ Finset.range ν,
      (j.factorial : ℝ)⁻¹ * ‖((T - μ • 1) ^ j) (P μ v₀)‖
    refine ⟨C_rem, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity,
      fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := by linarith
    rw [singleTokenZRem_def]
    change ‖∑ μ ∈ S_top, Complex.exp (μ * (t : ℂ)) •
        ∑ j ∈ Finset.range ν, ((t : ℂ) ^ j / (j.factorial : ℂ)) •
          (((T - μ • 1) ^ j) (P μ v₀))‖ ≤ C_rem * Real.exp (lamMax * t) * t ^ (ν - 1)
    calc
      ‖∑ μ ∈ S_top, Complex.exp (μ * (t : ℂ)) •
          ∑ j ∈ Finset.range ν, ((t : ℂ) ^ j / (j.factorial : ℂ)) •
            (((T - μ • 1) ^ j) (P μ v₀))‖
          ≤ ∑ μ ∈ S_top, ‖Complex.exp (μ * (t : ℂ)) •
              ∑ j ∈ Finset.range ν,
                ((t : ℂ) ^ j / (j.factorial : ℂ)) • (((T - μ • 1) ^ j) (P μ v₀))‖ :=
            norm_sum_le _ _
      _ = ∑ μ ∈ S_top, Real.exp (lamMax * t) *
              ‖∑ j ∈ Finset.range ν,
                ((t : ℂ) ^ j / (j.factorial : ℂ)) • (((T - μ • 1) ^ j) (P μ v₀))‖ := by
            refine Finset.sum_congr rfl fun μ hμ ↦ ?_
            have hμ_re : μ.re = lamMax := (Finset.mem_filter.mp hμ).2
            rw [norm_smul, Complex.norm_exp, show (μ * (t : ℂ)).re = lamMax * t by simp [hμ_re]]
      _ ≤ ∑ μ ∈ S_top, Real.exp (lamMax * t) *
              ∑ j ∈ Finset.range ν,
                ‖((t : ℂ) ^ j / (j.factorial : ℂ)) • (((T - μ • 1) ^ j) (P μ v₀))‖ := by
            gcongr with μ _
            exact norm_sum_le _ _
      _ ≤ ∑ μ ∈ S_top, Real.exp (lamMax * t) *
              ∑ j ∈ Finset.range ν,
                (t ^ (ν - 1) * ((j.factorial : ℝ)⁻¹ * ‖((T - μ • 1) ^ j) (P μ v₀)‖)) := by
            gcongr with μ _ j hj
            have hj_lt : j < ν := Finset.mem_range.mp hj
            have hpow_le : t ^ j ≤ t ^ (ν - 1) := pow_le_pow_right₀ ht (by omega)
            simp only [norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0,
              Complex.norm_natCast]
            rw [div_eq_mul_inv, mul_comm (t ^ j), mul_assoc]
            calc
              (j.factorial : ℝ)⁻¹ * (t ^ j * ‖((T - μ • 1) ^ j) (P μ v₀)‖)
                  = t ^ j * ((j.factorial : ℝ)⁻¹ * ‖((T - μ • 1) ^ j) (P μ v₀)‖) := by ring
              _ ≤ t ^ (ν - 1) * ((j.factorial : ℝ)⁻¹ * ‖((T - μ • 1) ^ j) (P μ v₀)‖) := by
                  gcongr
      _ = C_rem * Real.exp (lamMax * t) * t ^ (ν - 1) := by
            simp only [C_rem, ← Finset.mul_sum]
            ring

private lemma singleToken_norm_lower_bound {d : ℕ}
    (y z_top_re u_re : ℝ → EuclideanSpace ℝ (Fin d))
    (z_sub z_rem : ℝ → Complexification (EuclideanSpace ℝ (Fin d)))
    {lamMax : ℝ} {ν : ℕ} {gap m₀ C_sub C_rem : ℝ}
    (hgap_pos : 0 < gap) (hm₀_pos : 0 < m₀)
    (hy_ofReal : ∀ t : ℝ,
      Complexification.ofReal (y t) = Complexification.ofReal (z_top_re t) + z_sub t)
    (hz_top_split : ∀ t : ℝ,
      Complexification.ofReal (z_top_re t) =
        (Real.exp (lamMax * t) * (t ^ ν / (ν.factorial : ℝ))) •
          Complexification.ofReal (u_re t) + z_rem t)
    (hν0_rem : ν = 0 → ∀ t : ℝ, z_rem t = 0)
    (hm₀_bound : ∀ t : ℝ, m₀ ≤ ‖u_re t‖)
    (hz_sub_le : ∀ t ≥ 0, ‖z_sub t‖ ≤ C_sub * Real.exp ((lamMax - gap / 2) * t))
    (hz_rem_le : ∀ t ≥ 1, ‖z_rem t‖ ≤ C_rem * Real.exp (lamMax * t) * t ^ (ν - 1)) :
    let a₀ := m₀ / (ν.factorial : ℝ)
    ∃ T₀ ≥ 1, ∀ t : ℝ, T₀ ≤ t → (a₀ / 2) * Real.exp (lamMax * t) * t ^ ν ≤ ‖y t‖ := by
  intro a₀
  have ha₀_pos : 0 < a₀ := div_pos hm₀_pos (Nat.cast_pos.mpr (Nat.factorial_pos ν))
  have hsub_tend : Tendsto (fun t : ℝ ↦ C_sub * Real.exp (-(gap / 2) * t)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < gap / 2))).const_mul C_sub
    simpa [mul_zero] using h
  have hev_sub : ∀ᶠ t : ℝ in atTop, C_sub * Real.exp (-(gap / 2) * t) ≤ a₀ / 4 :=
    hsub_tend (Iic_mem_nhds (by positivity))
  have hev_rem : ∀ᶠ t : ℝ in atTop, C_rem * t⁻¹ ≤ a₀ / 4 := by
    have h := tendsto_inv_atTop_zero.const_mul C_rem
    rw [mul_zero] at h
    exact h (Iic_mem_nhds (by positivity))
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hev_sub
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp hev_rem
  let T₀ : ℝ := max 1 (max R₁ R₂)
  refine ⟨T₀, le_max_left _ _, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left 1 (max R₁ R₂)).trans ht
  have ht0 : 0 ≤ t := by linarith
  have hsub_eq : C_sub * Real.exp ((lamMax - gap / 2) * t) =
      (C_sub * Real.exp (-(gap / 2) * t)) * Real.exp (lamMax * t) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hz_sub_small : ‖z_sub t‖ ≤ (a₀ / 4) * Real.exp (lamMax * t) * t ^ ν := by
    have hsub_c := hR₁ t ((le_max_left R₁ R₂).trans ((le_max_right 1 _).trans ht))
    have h1pow : 1 ≤ t ^ ν := one_le_pow₀ ht1
    calc
      ‖z_sub t‖ ≤ C_sub * Real.exp ((lamMax - gap / 2) * t) := hz_sub_le t ht0
      _ = (C_sub * Real.exp (-(gap / 2) * t)) * Real.exp (lamMax * t) := hsub_eq
      _ ≤ (a₀ / 4) * Real.exp (lamMax * t) := by gcongr
      _ = (a₀ / 4) * Real.exp (lamMax * t) * 1 := (mul_one _).symm
      _ ≤ (a₀ / 4) * Real.exp (lamMax * t) * t ^ ν := by gcongr
  have hz_rem_small : ‖z_rem t‖ ≤ (a₀ / 4) * Real.exp (lamMax * t) * t ^ ν := by
    by_cases hν0 : ν = 0
    · rw [hν0_rem hν0 t, norm_zero]
      positivity
    · have hν_pos : 0 < ν := Nat.pos_of_ne_zero hν0
      have hrem_c := hR₂ t ((le_max_right R₁ R₂).trans ((le_max_right 1 _).trans ht))
      have hpow_split : t ^ (ν - 1) = t⁻¹ * t ^ ν := by
        calc
          t ^ (ν - 1) = (t⁻¹ * t) * t ^ (ν - 1) := by
            rw [inv_mul_cancel₀ (by linarith : t ≠ 0), one_mul]
          _ = t⁻¹ * (t ^ (ν - 1) * t) := by ring
          _ = t⁻¹ * t ^ ν := by rw [← pow_succ, Nat.sub_add_cancel hν_pos]
      calc
        ‖z_rem t‖ ≤ C_rem * Real.exp (lamMax * t) * t ^ (ν - 1) := hz_rem_le t ht1
        _ = (C_rem * t⁻¹) * Real.exp (lamMax * t) * t ^ ν := by rw [hpow_split]; ring
        _ ≤ (a₀ / 4) * Real.exp (lamMax * t) * t ^ ν := by gcongr
  have hlead : a₀ * Real.exp (lamMax * t) * t ^ ν ≤
      ‖(Real.exp (lamMax * t) * (t ^ ν / (ν.factorial : ℝ))) •
        Complexification.ofReal (u_re t)‖ := by
    have hsc_nn : 0 ≤ Real.exp (lamMax * t) * (t ^ ν / (ν.factorial : ℝ)) := by positivity
    rw [norm_smul, Real.norm_of_nonneg hsc_nn, Complexification.norm_ofReal]
    have hu_ge := hm₀_bound t
    calc
      a₀ * Real.exp (lamMax * t) * t ^ ν
          = (Real.exp (lamMax * t) * (t ^ ν / (ν.factorial : ℝ))) * m₀ := by
            simp only [a₀]; ring
      _ ≤ (Real.exp (lamMax * t) * (t ^ ν / (ν.factorial : ℝ))) * ‖u_re t‖ := by gcongr
  have htri : ‖(Real.exp (lamMax * t) * (t ^ ν / (ν.factorial : ℝ))) •
      Complexification.ofReal (u_re t)‖ ≤
      ‖Complexification.ofReal (y t)‖ + ‖z_rem t‖ + ‖z_sub t‖ := by
    have heq : (Real.exp (lamMax * t) * (t ^ ν / (ν.factorial : ℝ))) •
        Complexification.ofReal (u_re t) =
        Complexification.ofReal (y t) - z_rem t - z_sub t := by
      rw [hy_ofReal, hz_top_split]
      abel
    rw [heq]
    calc
      ‖Complexification.ofReal (y t) - z_rem t - z_sub t‖
          ≤ ‖Complexification.ofReal (y t) - z_rem t‖ + ‖z_sub t‖ := norm_sub_le _ _
      _ ≤ (‖Complexification.ofReal (y t)‖ + ‖z_rem t‖) + ‖z_sub t‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ = ‖Complexification.ofReal (y t)‖ + ‖z_rem t‖ + ‖z_sub t‖ := by ring
  rw [Complexification.norm_ofReal] at htri
  linarith

private lemma singleToken_exp_rate {d : ℕ}
    {L_real : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hL_real_ne_bot : L_real ≠ ⊥)
    (x : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y z_top_re : ℝ → EuclideanSpace ℝ (Fin d))
    (z_sub : ℝ → Complexification (EuclideanSpace ℝ (Fin d)))
    {lamMax : ℝ} {ν : ℕ} {gap a₀ C_sub T₀ : ℝ}
    (hgap_pos : 0 < gap) (ha₀_pos : 0 < a₀) (hC_sub_pos : 0 < C_sub) (hT₀_1 : 1 ≤ T₀)
    (hx_eq : ∀ t : ℝ, y t ≠ 0 ∧ (x t : EuclideanSpace ℝ (Fin d)) = ‖y t‖⁻¹ • y t)
    (hy_ofReal : ∀ t : ℝ,
      Complexification.ofReal (y t) = Complexification.ofReal (z_top_re t) + z_sub t)
    (hz_top_mem : ∀ t : ℝ, z_top_re t ∈ L_real)
    (hz_sub_le : ∀ t ≥ 0, ‖z_sub t‖ ≤ C_sub * Real.exp ((lamMax - gap / 2) * t))
    (hy_norm_ge : ∀ t : ℝ, T₀ ≤ t → (a₀ / 2) * Real.exp (lamMax * t) * t ^ ν ≤ ‖y t‖) :
    ∃ C₁ > 0, ∀ t ≥ 0, sphereSubspaceDist L_real (x t) ≤ C₁ * Real.exp (-(gap / 2) * t) := by
  let C₁' : ℝ := 2 * Real.pi * (C_sub / (a₀ / 2))
  let C₁ : ℝ := max C₁' (Real.pi * Real.exp ((gap / 2) * T₀))
  refine ⟨C₁, by positivity, fun t ht ↦ ?_⟩
  by_cases htT₀ : T₀ ≤ t
  · have ht1 : 1 ≤ t := hT₀_1.trans htT₀
    have hpow1 : 1 ≤ t ^ ν := one_le_pow₀ ht1
    have hnorm_ge : (a₀ / 2) * Real.exp (lamMax * t) ≤ ‖y t‖ := by
      calc
        (a₀ / 2) * Real.exp (lamMax * t)
            = (a₀ / 2) * Real.exp (lamMax * t) * 1 := (mul_one _).symm
        _ ≤ (a₀ / 2) * Real.exp (lamMax * t) * t ^ ν := by gcongr
        _ ≤ ‖y t‖ := hy_norm_ge t htT₀
    have hdiff_le : ‖y t - z_top_re t‖ ≤ C_sub * Real.exp ((lamMax - gap / 2) * t) := by
      have hre_sub : Complexification.ofReal (y t - z_top_re t) = z_sub t := by
        have hlin : Complexification.ofReal (y t - z_top_re t) =
            Complexification.ofReal (y t) - Complexification.ofReal (z_top_re t) := by
          apply Complexification.ext <;> simp
        rw [hlin, hy_ofReal t]
        abel
      rw [← Complexification.norm_ofReal (y t - z_top_re t), hre_sub]
      exact hz_sub_le t ht
    have hdist := sphereSubspaceDist_le_mul_norm_div hL_real_ne_bot (hx_eq t).1 (hz_top_mem t)
      (x t) (hx_eq t).2
    have hden_pos : 0 < (a₀ / 2) * Real.exp (lamMax * t) := by positivity
    have hfrac : ‖y t - z_top_re t‖ / ‖y t‖ ≤ (C_sub / (a₀ / 2)) * Real.exp (-(gap / 2) * t) := by
      calc
        ‖y t - z_top_re t‖ / ‖y t‖
            ≤ (C_sub * Real.exp ((lamMax - gap / 2) * t)) /
                ((a₀ / 2) * Real.exp (lamMax * t)) :=
              div_le_div₀ (by positivity) hdiff_le hden_pos hnorm_ge
        _ = (C_sub / (a₀ / 2)) * Real.exp (-(gap / 2) * t) := by
              have hexp_eq : Real.exp ((lamMax - gap / 2) * t) =
                  Real.exp (lamMax * t) * Real.exp (-(gap / 2) * t) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [hexp_eq]
              have hexp_ne : Real.exp (lamMax * t) ≠ 0 := Real.exp_ne_zero _
              field_simp [hexp_ne]
    calc
      sphereSubspaceDist L_real (x t)
          ≤ 2 * Real.pi * (‖y t - z_top_re t‖ / ‖y t‖) := hdist
      _ ≤ 2 * Real.pi * ((C_sub / (a₀ / 2)) * Real.exp (-(gap / 2) * t)) := by gcongr
      _ = C₁' * Real.exp (-(gap / 2) * t) := by simp only [C₁']; ring
      _ ≤ C₁ * Real.exp (-(gap / 2) * t) := by gcongr; exact le_max_left _ _
  · have ht_lt : t < T₀ := not_le.mp htT₀
    have hexp_ge : 1 ≤ Real.exp ((gap / 2) * (T₀ - t)) := Real.one_le_exp (by positivity)
    have hexp_mul : Real.exp ((gap / 2) * T₀) * Real.exp (-(gap / 2) * t) =
        Real.exp ((gap / 2) * (T₀ - t)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      sphereSubspaceDist L_real (x t)
          ≤ Real.pi := sphereSubspaceDist_le_pi_of_ne_bot hL_real_ne_bot (x t)
      _ = Real.pi * 1 := (mul_one _).symm
      _ ≤ Real.pi * Real.exp ((gap / 2) * (T₀ - t)) := by gcongr
      _ = (Real.pi * Real.exp ((gap / 2) * T₀)) * Real.exp (-(gap / 2) * t) := by
          rw [mul_assoc, hexp_mul]
      _ ≤ C₁ * Real.exp (-(gap / 2) * t) := by gcongr; exact le_max_right _ _

private lemma singleToken_lin_rate {d : ℕ}
    {L_jordan : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hL_jordan_ne_bot : L_jordan ≠ ⊥)
    (x : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y z_top_re u_re : ℝ → EuclideanSpace ℝ (Fin d))
    (z_sub z_rem : ℝ → Complexification (EuclideanSpace ℝ (Fin d)))
    {lamMax : ℝ} {ν : ℕ} {gap a₀ C_sub C_rem T₀ : ℝ}
    (hgap_pos : 0 < gap) (ha₀_pos : 0 < a₀) (hC_sub_pos : 0 < C_sub) (hC_rem_nn : 0 ≤ C_rem)
    (hT₀_1 : 1 ≤ T₀)
    (hx_eq : ∀ t : ℝ, y t ≠ 0 ∧ (x t : EuclideanSpace ℝ (Fin d)) = ‖y t‖⁻¹ • y t)
    (hy_ofReal : ∀ t : ℝ,
      Complexification.ofReal (y t) = Complexification.ofReal (z_top_re t) + z_sub t)
    (hz_top_split : ∀ t : ℝ,
      Complexification.ofReal (z_top_re t) =
        (Real.exp (lamMax * t) * (t ^ ν / (ν.factorial : ℝ))) •
          Complexification.ofReal (u_re t) + z_rem t)
    (hν0_rem : ν = 0 → ∀ t : ℝ, z_rem t = 0)
    (hu_mem_jordan : ∀ t : ℝ, u_re t ∈ L_jordan)
    (hz_sub_le : ∀ t ≥ 0, ‖z_sub t‖ ≤ C_sub * Real.exp ((lamMax - gap / 2) * t))
    (hz_rem_le : ∀ t ≥ 1, ‖z_rem t‖ ≤ C_rem * Real.exp (lamMax * t) * t ^ (ν - 1))
    (hy_norm_ge : ∀ t : ℝ, T₀ ≤ t → (a₀ / 2) * Real.exp (lamMax * t) * t ^ ν ≤ ‖y t‖) :
    ∃ C₂ > 0, ∀ t > 0, sphereSubspaceDist L_jordan (x t) ≤ C₂ * t⁻¹ := by
  let E := EuclideanSpace ℝ (Fin d)
  let M_sub : ℝ :=
    Classical.choose (exists_bound_pow_mul_exp_neg (by positivity : 0 < gap / 2) 1)
  have hM_sub_spec :=
    Classical.choose_spec (exists_bound_pow_mul_exp_neg (by positivity : 0 < gap / 2) 1)
  have hM_sub_pos : 0 < M_sub := hM_sub_spec.1
  let C₂' : ℝ := 2 * Real.pi * ((C_sub * M_sub + C_rem) / (a₀ / 2))
  let C₂ : ℝ := max C₂' (Real.pi * T₀) + 1
  refine ⟨C₂, by positivity, fun t ht_pos ↦ ?_⟩
  by_cases htT₀ : T₀ ≤ t
  · have ht1 : 1 ≤ t := hT₀_1.trans htT₀
    have ht0 : 0 ≤ t := ht_pos.le
    let w_lead : E := (Real.exp (lamMax * t) * (t ^ ν / (ν.factorial : ℝ))) • u_re t
    have hw_lead_mem : w_lead ∈ L_jordan := L_jordan.smul_mem _ (hu_mem_jordan t)
    have hdiff_ofReal : Complexification.ofReal (y t - w_lead) = z_rem t + z_sub t := by
      have h1 := hy_ofReal t
      rw [hz_top_split t] at h1
      have h2 : Complexification.ofReal w_lead =
          (Real.exp (lamMax * t) * (t ^ ν / (ν.factorial : ℝ))) •
            Complexification.ofReal (u_re t) := by
        apply Complexification.ext <;> simp [w_lead]
      have hlin : Complexification.ofReal (y t - w_lead) =
          Complexification.ofReal (y t) - Complexification.ofReal w_lead := by
        apply Complexification.ext <;> simp
      rw [hlin, h1, h2]
      abel
    have hsub_est : ‖z_sub t‖ ≤ C_sub * M_sub * Real.exp (lamMax * t) * t ^ ν * t⁻¹ := by
      have hMt : t ^ 1 * Real.exp (-(gap / 2) * t) ≤ M_sub := hM_sub_spec.2 t ht0
      have hMt' : Real.exp (-(gap / 2) * t) ≤ M_sub * t⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ ht_pos]
        simpa [mul_comm] using hMt
      have hpow1 : (1 : ℝ) ≤ t ^ ν := one_le_pow₀ ht1
      have hexp_eq : Real.exp ((lamMax - gap / 2) * t) =
          Real.exp (-(gap / 2) * t) * Real.exp (lamMax * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        ‖z_sub t‖ ≤ C_sub * Real.exp ((lamMax - gap / 2) * t) := hz_sub_le t ht0
        _ = C_sub * Real.exp (-(gap / 2) * t) * Real.exp (lamMax * t) := by
            rw [hexp_eq, mul_assoc]
        _ ≤ C_sub * (M_sub * t⁻¹) * Real.exp (lamMax * t) := by gcongr
        _ = C_sub * M_sub * Real.exp (lamMax * t) * 1 * t⁻¹ := by ring
        _ ≤ C_sub * M_sub * Real.exp (lamMax * t) * t ^ ν * t⁻¹ := by gcongr
    have hrem_est : ‖z_rem t‖ ≤ C_rem * Real.exp (lamMax * t) * t ^ ν * t⁻¹ := by
      by_cases hν0 : ν = 0
      · rw [hν0_rem hν0 t, norm_zero]
        positivity
      · have hν_pos : 0 < ν := Nat.pos_of_ne_zero hν0
        have hpow_split : t ^ (ν - 1) = t ^ ν * t⁻¹ := by
          calc
            t ^ (ν - 1) = t ^ (ν - 1) * (t * t⁻¹) := by
              rw [mul_inv_cancel₀ ht_pos.ne', mul_one]
            _ = (t ^ (ν - 1) * t) * t⁻¹ := by ring
            _ = t ^ ν * t⁻¹ := by rw [← pow_succ, Nat.sub_add_cancel hν_pos]
        calc
          ‖z_rem t‖ ≤ C_rem * Real.exp (lamMax * t) * t ^ (ν - 1) := hz_rem_le t ht1
          _ = C_rem * Real.exp (lamMax * t) * t ^ ν * t⁻¹ := by rw [hpow_split]; ring
    have hdiff_norm : ‖y t - w_lead‖ ≤
        (C_sub * M_sub + C_rem) * Real.exp (lamMax * t) * t ^ ν * t⁻¹ := by
      rw [← Complexification.norm_ofReal (y t - w_lead), hdiff_ofReal]
      calc
        ‖z_rem t + z_sub t‖ ≤ ‖z_rem t‖ + ‖z_sub t‖ := norm_add_le _ _
        _ ≤ C_rem * Real.exp (lamMax * t) * t ^ ν * t⁻¹ +
              C_sub * M_sub * Real.exp (lamMax * t) * t ^ ν * t⁻¹ :=
            add_le_add hrem_est hsub_est
        _ = (C_sub * M_sub + C_rem) * Real.exp (lamMax * t) * t ^ ν * t⁻¹ := by ring
    have hdist := sphereSubspaceDist_le_mul_norm_div hL_jordan_ne_bot (hx_eq t).1 hw_lead_mem
      (x t) (hx_eq t).2
    have hden_pos : 0 < (a₀ / 2) * Real.exp (lamMax * t) * t ^ ν := by positivity
    have hfrac : ‖y t - w_lead‖ / ‖y t‖ ≤ ((C_sub * M_sub + C_rem) / (a₀ / 2)) * t⁻¹ := by
      calc
        ‖y t - w_lead‖ / ‖y t‖
            ≤ ((C_sub * M_sub + C_rem) * Real.exp (lamMax * t) * t ^ ν * t⁻¹) /
                ((a₀ / 2) * Real.exp (lamMax * t) * t ^ ν) :=
              div_le_div₀ (by positivity) hdiff_norm hden_pos (hy_norm_ge t htT₀)
        _ = ((C_sub * M_sub + C_rem) / (a₀ / 2)) * t⁻¹ := by
              have hexp_ne : Real.exp (lamMax * t) ≠ 0 := Real.exp_ne_zero _
              have hpow_ne : t ^ ν ≠ 0 := pow_ne_zero ν ht_pos.ne'
              field_simp [hexp_ne, hpow_ne]
    calc
      sphereSubspaceDist L_jordan (x t)
          ≤ 2 * Real.pi * (‖y t - w_lead‖ / ‖y t‖) := hdist
      _ ≤ 2 * Real.pi * (((C_sub * M_sub + C_rem) / (a₀ / 2)) * t⁻¹) := by gcongr
      _ = C₂' * t⁻¹ := by simp only [C₂']; ring
      _ ≤ C₂ * t⁻¹ := by
          gcongr
          exact (le_max_left C₂' (Real.pi * T₀)).trans (le_add_of_nonneg_right zero_le_one)
  · have ht_lt : t < T₀ := not_le.mp htT₀
    have h1_le : 1 ≤ T₀ * t⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ ht_pos]
      linarith
    calc
      sphereSubspaceDist L_jordan (x t)
          ≤ Real.pi := sphereSubspaceDist_le_pi_of_ne_bot hL_jordan_ne_bot (x t)
      _ = Real.pi * 1 := (mul_one _).symm
      _ ≤ Real.pi * (T₀ * t⁻¹) := by gcongr
      _ = (Real.pi * T₀) * t⁻¹ := by ring
      _ ≤ C₂ * t⁻¹ := by
          gcongr
          exact (le_max_right C₂' (Real.pi * T₀)).trans (le_add_of_nonneg_right zero_le_one)

/-- Repaired asymptotic convergence theorem for a single token evolving under the projected
linear ODE `x'(t) = tangentProj (x t) (matrixToCLM V (x t))`: for uniform-spherical almost every
initial condition `x₀`, the trajectory converges exponentially fast to `L' ∩ S^{d-1}` and at rate
`O(t⁻¹)` to `L ∩ S^{d-1}`, with independent constants `C₁, c₁, C₂ > 0`. -/
theorem single_token_asymptotic_rates {d : ℕ} (hd : 0 < d) (V : Matrix (Fin d) (Fin d) ℝ) :
    ∀ᵐ (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)),
      ∀ x : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        x 0 = x₀ →
        (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (x s : EuclideanSpace ℝ (Fin d)))
          (tangentProj (x t : EuclideanSpace ℝ (Fin d))
            (matrixToCLM V (x t : EuclideanSpace ℝ (Fin d)))) t) →
        ∃ C₁ > 0, ∃ c₁ > 0, ∃ C₂ > 0,
          (∀ t ≥ 0, sphereSubspaceDist (topRealPartSubspace hd V) (x t) ≤
            C₁ * Real.exp (-c₁ * t)) ∧
          (∀ t > 0, sphereSubspaceDist (topJordanBlockSubspace hd V) (x t) ≤ C₂ * t⁻¹) := by
  let E := EuclideanSpace ℝ (Fin d)
  let ℂE := Complexification E
  let A : E →L[ℝ] E := matrixToCLM V
  obtain ⟨P, hP_mem, hP_same, hP_ne, _, hP_sum, hP_unique⟩ :=
    singleToken_exists_spectral_proj V
  have hae := singleToken_ae_top_jordan_ne_zero hd V P hP_same
  filter_upwards [hae] with x₀ hx₀_exists x hx0 hderiv
  obtain ⟨μ₁, hμ₁_top, hw₁_ne⟩ := hx₀_exists
  let y : ℝ → E := fun t ↦ NormedSpace.exp (t • A) (x₀ : E)
  have hx_eq : ∀ t : ℝ, y t ≠ 0 ∧ (x t : E) = ‖y t‖⁻¹ • y t :=
    fun t ↦ single_token_ode_eq_normalize_exp A hx0 hderiv t
  let lamMax : ℝ := topEigenRealPart hd V
  let S_top : Finset ℂ := (complexEigenvalues V).filter fun μ ↦ μ.re = lamMax
  let S_sub : Finset ℂ := (complexEigenvalues V).filter fun μ ↦ μ.re < lamMax
  let ν : ℕ := maxTopJordanBlockSize hd V - 1
  let v₀ : ℂE := Complexification.ofReal (x₀ : E)
  have hS_split : complexEigenvalues V = S_top ∪ S_sub := by
    ext μ
    simp only [S_top, S_sub, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hμ
      rcases lt_or_eq_of_le (re_le_topEigenRealPart hd hμ) with hlt | heq
      · exact Or.inr ⟨hμ, hlt⟩
      · exact Or.inl ⟨hμ, heq⟩
    · rintro (⟨hμ, _⟩ | ⟨hμ, _⟩) <;> exact hμ
  have hS_disj : Disjoint S_top S_sub := by
    rw [Finset.disjoint_left]
    intro μ h1 h2
    simp only [S_top, S_sub, Finset.mem_filter] at h1 h2
    linarith
  have hP_conj := singleToken_P_conj V P hP_mem hP_sum hP_unique
  obtain ⟨hz_top_real, hz_top_mem, hz_top_split⟩ :=
    singleToken_z_top_mem_and_split hd V P hP_mem hP_conj (x₀ : E)
  obtain ⟨hu_real, hu_mem_jordan, ⟨m₀, hm₀_pos, hm₀_re⟩, hL_jordan_ne_bot, hL_real_ne_bot⟩ :=
    singleToken_u_jordan_and_lb hd V P hP_mem hP_same hP_ne hP_conj (x₀ : E) hμ₁_top hw₁_ne
  have hy_ofReal : ∀ t : ℝ,
      Complexification.ofReal (y t) =
        Complexification.ofReal (singleTokenZTop hd V P (x₀ : E) t).re +
          singleTokenZSub hd V P (x₀ : E) t := fun t ↦ by
    have hv₀_split : v₀ = ∑ μ ∈ S_top, P μ v₀ + ∑ μ ∈ S_sub, P μ v₀ := by
      conv_lhs => rw [← hP_sum v₀, hS_split, Finset.sum_union hS_disj]
    have h1 : Complexification.ofReal (y t) =
        singleTokenZTop hd V P (x₀ : E) t + singleTokenZSub hd V P (x₀ : E) t := by
      rw [singleTokenZTop_def, singleTokenZSub_def]
      change Complexification.ofReal (NormedSpace.exp (t • A) (x₀ : E)) =
        NormedSpace.exp ((t : ℂ) • A.complexify) (∑ μ ∈ S_top, P μ v₀) +
        NormedSpace.exp ((t : ℂ) • A.complexify) (∑ μ ∈ S_sub, P μ v₀)
      rw [← exp_complexify_ofReal, ← map_add, ← hv₀_split]
    rwa [← hz_top_real t]
  have hz_top_split' : ∀ t : ℝ,
      Complexification.ofReal (singleTokenZTop hd V P (x₀ : E) t).re =
        (Real.exp (lamMax * t) * (t ^ ν / (ν.factorial : ℝ))) •
          Complexification.ofReal (singleTokenU hd V P (x₀ : E) t).re +
          singleTokenZRem hd V P (x₀ : E) t := fun t ↦ by
    rw [← hz_top_real t, ← hu_real t]
    exact hz_top_split t
  have hν0_rem : ν = 0 → ∀ t : ℝ, singleTokenZRem hd V P (x₀ : E) t = 0 := fun hν0 t ↦ by
    rw [singleTokenZRem_def]
    simp [show maxTopJordanBlockSize hd V - 1 = 0 from hν0]
  obtain ⟨gap, hgap_pos, C_sub, hC_sub_pos, hz_sub_le⟩ :=
    singleToken_z_sub_bound hd V P hP_mem (x₀ : E)
  obtain ⟨C_rem, hC_rem_nn, hz_rem_le⟩ := singleToken_z_rem_bound hd V P (x₀ : E)
  let a₀ : ℝ := m₀ / (ν.factorial : ℝ)
  have ha₀_pos : 0 < a₀ := div_pos hm₀_pos (Nat.cast_pos.mpr (Nat.factorial_pos ν))
  obtain ⟨T₀, hT₀_1, hy_norm_ge⟩ := singleToken_norm_lower_bound y
    (fun t ↦ (singleTokenZTop hd V P (x₀ : E) t).re)
    (fun t ↦ (singleTokenU hd V P (x₀ : E) t).re)
    (singleTokenZSub hd V P (x₀ : E)) (singleTokenZRem hd V P (x₀ : E))
    hgap_pos hm₀_pos hy_ofReal hz_top_split' hν0_rem hm₀_re hz_sub_le hz_rem_le
  obtain ⟨C₁, hC₁_pos, hexp⟩ := singleToken_exp_rate hL_real_ne_bot x y
    (fun t ↦ (singleTokenZTop hd V P (x₀ : E) t).re) (singleTokenZSub hd V P (x₀ : E))
    hgap_pos ha₀_pos hC_sub_pos hT₀_1 hx_eq hy_ofReal hz_top_mem hz_sub_le hy_norm_ge
  obtain ⟨C₂, hC₂_pos, hlin⟩ := singleToken_lin_rate hL_jordan_ne_bot x y
    (fun t ↦ (singleTokenZTop hd V P (x₀ : E) t).re)
    (fun t ↦ (singleTokenU hd V P (x₀ : E) t).re)
    (singleTokenZSub hd V P (x₀ : E)) (singleTokenZRem hd V P (x₀ : E))
    hgap_pos ha₀_pos hC_sub_pos hC_rem_nn hT₀_1 hx_eq hy_ofReal
    hz_top_split' hν0_rem hu_mem_jordan hz_sub_le hz_rem_le hy_norm_ge
  exact ⟨C₁, hC₁_pos, gap / 2, by positivity, C₂, hC₂_pos, hexp, hlin⟩

end SingleTokenRates

end Papers.arxiv_2411_04990
