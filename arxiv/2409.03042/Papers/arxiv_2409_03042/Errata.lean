module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debora A. F. Albanez, Maicon Jose
   Benvenutti, Samuel Little, Jing Tian, "Parameter Analysis in Continuous Data Assimilation for
   Various Turbulence Models", arXiv:2409.03042 (v1), https://arxiv.org/abs/2409.03042. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03042.BardinaError
public import Papers.arxiv_2409_03042.NSAlphaError

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Counterexamples and Discrepancies in `arXiv:2409.03042v1`

This module formalizes witnesses for the compiled mathematical and typographical discrepancies
documented in `README.md#formalization-notes`:

* `Papers.«arxiv-2409.03042».erratum1_interpolant_L2_counterexample`: genuine PDE-trajectory
  counterexample showing that both `Theorem \ref{teoBardina}` (`\eqref{error}`) and
  `Theorem \ref{teoNSalpha}` (`\eqref{teo22}`) fail when the interpolant condition `\eqref{Ih}`
  is read literally with $\|\varphi\|_{L^2}^2$ (`09-03.tex:112`) rather than
  $\|\nabla \varphi\|_{L^2}^2$ (`09-03.tex:495`, `634`, `640`) on $[0, 10\pi]^3$.
* `Papers.«arxiv-2409.03042».erratum2_nsAlpha_helmholtz_DPrime_counterexample`: genuine
  `VVelField (2 * Real.pi) 0` counterexample disproving the intermediate proof step
  `09-03.tex:433` ($\|(I + \alpha^2 A)^{-1} w\| \le (4\pi^2 \alpha^2)^{-1} \|w\|_{D'}$).
* `Papers.«arxiv-2409.03042».erratum2_nsAlpha_lem7_coeff_gap`: algebraic comparison showing that
  the coefficient $c^2 / (16\pi^4)$ printed in `Lemma \ref{lem7}` (`09-03.tex:420-421`) is
  strictly smaller than the proof-derived `gnConst ^ 4` (not a PDE-trajectory disproof).
* `Papers.«arxiv-2409.03042».erratum3_bardina_M2_formula_gap`: algebraic comparison on nonzero
  `u₀ : VVelField (2 * Real.pi) 2` showing that the literal printed `M_2` formula
  (`09-03.tex:469`, using $\alpha^2$ and $(1, 3)$ on $F_\infty^2$) is strictly smaller than the
  proof-derived upper bound `bardinaErrorConstM2` (not a PDE-trajectory disproof).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_03042

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Interval RealInnerProductSpace

private def sampleMode : TauCeti.PDE.Mode3 := ![1, 0, 0]

private def sampleHat (k : TauCeti.PDE.Mode3) (j : Fin 3) : ℂ :=
  if (k = sampleMode ∨ k = -sampleMode) ∧ j = 1 then 1 else 0

private theorem sampleMode_ne_zero : sampleMode ≠ 0 := by decide

private theorem neg_sampleMode_ne_zero : -sampleMode ≠ 0 := by decide

private theorem sampleMode_ne_neg : sampleMode ≠ -sampleMode := by decide

private theorem cubeFreqSq_sampleMode_eq (L : ℝ) :
    cubeFreqSq L sampleMode = (2 * Real.pi / L) ^ 2 := by
  rw [cubeFreqSq_eq, Fin.sum_univ_three]
  have h0 : cubeFreq L sampleMode 0 = 2 * Real.pi / L := by simp [cubeFreq_eq, sampleMode]
  have h1 : cubeFreq L sampleMode 1 = 0 := by simp [cubeFreq_eq, sampleMode]
  have h2 : cubeFreq L sampleMode 2 = 0 := by simp [cubeFreq_eq, sampleMode]
  rw [h0, h1, h2]
  ring

private theorem modeVecNormSq_sampleHat_pos :
    modeVecNormSq (sampleHat sampleMode) = 1 := by
  simp [modeVecNormSq_def, sampleHat, Fin.sum_univ_three]

private theorem modeVecNormSq_sampleHat_neg :
    modeVecNormSq (sampleHat (-sampleMode)) = 1 := by
  simp [modeVecNormSq_def, sampleHat, Fin.sum_univ_three]

private theorem modeVecNormSq_sampleHat_eq_zero {k : TauCeti.PDE.Mode3}
    (hk : k ∉ ({sampleMode, -sampleMode} : Finset TauCeti.PDE.Mode3)) :
    modeVecNormSq (sampleHat k) = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  simp [modeVecNormSq_def, sampleHat, hk.1, hk.2]

private def shearField (L s : ℝ) : VVelField L s where
  hat := sampleHat
  zero_mean := by
    ext j
    simp [sampleHat, sampleMode_ne_zero.symm, neg_sampleMode_ne_zero.symm]
  herm k j := by
    have hiff : ((-k = sampleMode ∨ -k = -sampleMode) ∧ j = 1) ↔
        ((k = sampleMode ∨ k = -sampleMode) ∧ j = 1) := by
      constructor
      · intro hn; refine ⟨?_, hn.2⟩
        rcases hn.1 with h1 | h2
        · right; exact neg_eq_iff_eq_neg.mp h1
        · left; exact neg_injective h2
      · intro h; refine ⟨?_, h.2⟩
        rcases h.1 with h1 | h2
        · right; rw [h1]
        · left; rw [h2, neg_neg]
    dsimp only [sampleHat]
    split_ifs with hneg h_k h_k
    · simp only [map_one]
    · exact absurd (hiff.mp hneg) h_k
    · exact absurd (hiff.mpr h_k) hneg
    · simp only [map_zero]
  div_free k := by
    rw [Fin.sum_univ_three]
    have h0 : sampleHat k 0 = 0 := by simp [sampleHat]
    have h2 : sampleHat k 2 = 0 := by simp [sampleHat]
    have h1 : (cubeFreq L k 1 : ℂ) * sampleHat k 1 = 0 := by
      by_cases hk : k = sampleMode ∨ k = -sampleMode
      · rcases hk with rfl | rfl <;> simp [cubeFreq_eq, sampleMode]
      · simp [sampleHat, hk]
    rw [h0, h2, mul_zero, mul_zero, add_zero, zero_add, h1]
  summable_sobolev := by
    refine summable_of_ne_finset_zero (s := {sampleMode, -sampleMode}) fun k hk ↦ ?_
    rw [modeVecNormSq_sampleHat_eq_zero hk, mul_zero]

private theorem normSobolevSq_shearField (L s : ℝ) :
    normSobolevSq L s (shearField L s) = L ^ 3 * (2 * cubeFreqSq L sampleMode ^ s) := by
  rw [normSobolevSq_def]
  have hsum : (∑' k : TauCeti.PDE.Mode3,
      cubeFreqSq L k ^ s * modeVecNormSq ((shearField L s).hat k)) =
      ∑ k ∈ ({sampleMode, -sampleMode} : Finset TauCeti.PDE.Mode3),
        cubeFreqSq L k ^ s * modeVecNormSq ((shearField L s).hat k) := by
    refine tsum_eq_sum fun k hk ↦ ?_
    change cubeFreqSq L k ^ s * modeVecNormSq (sampleHat k) = 0
    rw [modeVecNormSq_sampleHat_eq_zero hk, mul_zero]
  rw [hsum, Finset.sum_pair sampleMode_ne_neg]
  change L ^ 3 * (cubeFreqSq L sampleMode ^ s * modeVecNormSq (sampleHat sampleMode) +
     cubeFreqSq L (-sampleMode) ^ s * modeVecNormSq (sampleHat (-sampleMode))) = _
  rw [cubeFreqSq_neg, modeVecNormSq_sampleHat_pos, modeVecNormSq_sampleHat_neg]
  ring

private theorem innerH_shear_smul {L : ℝ} (a b : ℝ) :
    innerH L (a • shearField L 0) (b • shearField L 0) = a * b * (L ^ 3 * 2) := by
  rw [innerH_def, innerSobolev_smul_left, innerSobolev_comm, innerSobolev_smul_left,
    innerSobolev_self, normSobolevSq_shearField]
  simp only [Real.rpow_zero]
  ring

private theorem bilinearBModes_shear_smul (L a b s₁ s₂ : ℝ) :
    bilinearBModes L (a • shearField L s₁).hat (b • shearField L s₂).hat = 0 := by
  have hconv : convectModes L (a • shearField L s₁).hat (b • shearField L s₂).hat = 0 := by
    ext k j
    simp only [convectModes_def, TauCeti.PDE.fourierConv_def, VVelField.smul_hat, Pi.zero_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hz : ∀ m : TauCeti.PDE.Mode3,
        (a : ℂ) * (shearField L s₁).hat m l *
          (Complex.I * (cubeFreq L (k - m) l : ℂ) *
            ((b : ℂ) * (shearField L s₂).hat (k - m) j)) = 0 := by
      intro m
      by_cases hl : l = 1
      · subst hl
        by_cases hm : k - m = sampleMode ∨ k - m = -sampleMode
        · have hcf : cubeFreq L (k - m) 1 = 0 := by
            rcases hm with h | h <;> simp [h, cubeFreq_eq, sampleMode]
          rw [hcf]; simp
        · have hx : sampleHat (k - m) j = 0 := by simp [sampleHat, hm]
          change ((a : ℂ) * sampleHat m 1) *
            (Complex.I * (cubeFreq L (k - m) 1 : ℂ) * ((b : ℂ) * sampleHat (k - m) j)) = 0
          rw [hx]; simp
      · have hx : sampleHat m l = 0 := by simp [sampleHat, hl]
        change ((a : ℂ) * sampleHat m l) * _ = 0
        rw [hx]; simp
    simp_rw [hz, tsum_zero]
  rw [bilinearBModes_def, hconv, lerayProjModes_zero_seq]

private theorem bilinearBTildeModes_shear_smul (L a b s₁ s₂ : ℝ) :
    bilinearBTildeModes L (a • shearField L s₁).hat (b • shearField L s₂).hat = 0 := by
  have hcurl01 : ∀ m, ∀ c : Fin 3, c = 0 ∨ c = 1 →
      curlModes L (b • shearField L s₂).hat m c = 0 := by
    intro m c hc
    have hx0 : sampleHat m 0 = 0 := by simp [sampleHat]
    have hx2 : sampleHat m 2 = 0 := by simp [sampleHat]
    have hf12 : (m = sampleMode ∨ m = -sampleMode) →
        cubeFreq L m 1 = 0 ∧ cubeFreq L m 2 = 0 := fun hm ↦ by
      rcases hm with rfl | rfl <;> simp [cubeFreq_eq, sampleMode]
    rcases hc with rfl | rfl
    · simp only [curlModes_def, VVelField.smul_hat]
      by_cases hm : m = sampleMode ∨ m = -sampleMode
      · obtain ⟨hf1, hf2⟩ := hf12 hm
        change Complex.I * ((cubeFreq L m 1 : ℂ) * ((b : ℂ) * sampleHat m 2) -
          (cubeFreq L m 2 : ℂ) * ((b : ℂ) * sampleHat m 1)) = 0
        rw [hf1, hf2]; simp
      · have hx1 : sampleHat m 1 = 0 := by simp [sampleHat, hm]
        change Complex.I * ((cubeFreq L m 1 : ℂ) * ((b : ℂ) * sampleHat m 2) -
          (cubeFreq L m 2 : ℂ) * ((b : ℂ) * sampleHat m 1)) = 0
        rw [hx1, hx2]; simp
    · simp only [curlModes_def, VVelField.smul_hat]
      change Complex.I * ((cubeFreq L m 2 : ℂ) * ((b : ℂ) * sampleHat m 0) -
        (cubeFreq L m 0 : ℂ) * ((b : ℂ) * sampleHat m 2)) = 0
      rw [hx0, hx2]; simp
  have hrot12 : ∀ k, ∀ j : Fin 3, j = 1 ∨ j = 2 →
      rotConvModes L (a • shearField L s₁).hat (b • shearField L s₂).hat k j = 0 := by
    intro k j hj
    have hx0 : ∀ m, (a • shearField L s₁).hat m 0 = 0 := fun m ↦ by
      change (a : ℂ) * sampleHat m 0 = 0; simp [sampleHat]
    have hx2 : ∀ m, (a • shearField L s₁).hat m 2 = 0 := fun m ↦ by
      change (a : ℂ) * sampleHat m 2 = 0; simp [sampleHat]
    rcases hj with rfl | rfl
    · simp [rotConvModes_def, TauCeti.PDE.fourierConv_def, hx0, hx2]
    · simp [rotConvModes_def, TauCeti.PDE.fourierConv_def, hx0, hcurl01 _ 0 (Or.inl rfl)]
  have hrot0 : ∀ k, k 1 ≠ 0 ∨ k 2 ≠ 0 →
      rotConvModes L (a • shearField L s₁).hat (b • shearField L s₂).hat k 0 = 0 := by
    intro k hk
    simp only [rotConvModes_def, TauCeti.PDE.fourierConv_def, VVelField.smul_hat]
    have h2 : ∀ m : TauCeti.PDE.Mode3, (a : ℂ) * (shearField L s₁).hat m 2 *
        curlModes L (b • shearField L s₂).hat (k - m) 1 = 0 := fun m ↦ by
      change (a : ℂ) * sampleHat m 2 * _ = 0; simp [sampleHat]
    simp_rw [h2, tsum_zero, sub_zero, neg_eq_zero]
    have hz : ∀ m : TauCeti.PDE.Mode3, (a : ℂ) * (shearField L s₁).hat m 1 *
        curlModes L (b • shearField L s₂).hat (k - m) 2 = 0 := by
      intro m
      by_cases hm : m = sampleMode ∨ m = -sampleMode
      · by_cases hkm : k - m = sampleMode ∨ k - m = -sampleMode
        · exfalso
          have hm12 : m 1 = 0 ∧ m 2 = 0 := by rcases hm with rfl | rfl <;> simp [sampleMode]
          have hkm12 : (k - m) 1 = 0 ∧ (k - m) 2 = 0 := by
            rcases hkm with h | h <;> rw [h] <;> simp [sampleMode]
          rcases hk with h | h
          · exact h (by have := hkm12.1; rw [Pi.sub_apply, hm12.1, sub_zero] at this; exact this)
          · exact h (by have := hkm12.2; rw [Pi.sub_apply, hm12.2, sub_zero] at this; exact this)
        · have hc : curlModes L (b • shearField L s₂).hat (k - m) 2 = 0 := by
            simp only [curlModes_def, VVelField.smul_hat]
            have h0 : sampleHat (k - m) 0 = 0 := by simp [sampleHat]
            have h1 : sampleHat (k - m) 1 = 0 := by simp [sampleHat, hkm]
            change Complex.I * ((cubeFreq L (k - m) 0 : ℂ) * ((b : ℂ) * sampleHat (k - m) 1) -
              (cubeFreq L (k - m) 1 : ℂ) * ((b : ℂ) * sampleHat (k - m) 0)) = 0
            rw [h0, h1]; simp
          rw [hc, mul_zero]
      · have hx1 : sampleHat m 1 = 0 := by simp [sampleHat, hm]
        change (a : ℂ) * sampleHat m 1 * _ = 0; rw [hx1, mul_zero, zero_mul]
    simp_rw [hz, tsum_zero]
  ext k j
  rw [bilinearBTildeModes_def]
  by_cases hk0 : k = 0
  · subst hk0; simp [lerayProjModes_zero]
  · simp only [lerayProjModes_def, hk0, ↓reduceIte, Pi.zero_apply]
    set F := rotConvModes L (a • shearField L s₁).hat (b • shearField L s₂).hat
    by_cases hk12 : k 1 = 0 ∧ k 2 = 0
    · have hk_x : k 0 ≠ 0 :=
        fun h0 ↦ hk0 (funext fun i ↦ by fin_cases i <;> simp [h0, hk12.1, hk12.2])
      have hk0C : ((k 0 : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.mpr hk_x)
      have hdot : ∑ l : Fin 3, F k l * (k l : ℂ) = F k 0 * (k 0 : ℂ) := by
        rw [Fin.sum_univ_three, hk12.1, hk12.2]; simp
      have hnorm : ((∑ l : Fin 3, (k l : ℝ) ^ 2 : ℝ) : ℂ) = (k 0 : ℂ) ^ 2 := by
        rw [Fin.sum_univ_three, hk12.1, hk12.2]; push_cast; ring
      rw [hdot, hnorm]
      fin_cases j
      · change F k 0 - ((F k 0 * (k 0 : ℂ)) / (k 0 : ℂ) ^ 2) * (k 0 : ℂ) = 0
        field_simp [hk0C]; ring
      · change F k 1 - ((F k 0 * (k 0 : ℂ)) / (k 0 : ℂ) ^ 2) * (k 1 : ℂ) = 0
        simp [hrot12 k 1 (Or.inl rfl), hk12.1]
      · change F k 2 - ((F k 0 * (k 0 : ℂ)) / (k 0 : ℂ) ^ 2) * (k 2 : ℂ) = 0
        simp [hrot12 k 2 (Or.inr rfl), hk12.2]
    · have hk_ne : k 1 ≠ 0 ∨ k 2 ≠ 0 := not_and_or.mp hk12
      have hF0 : F k 0 = 0 := hrot0 k hk_ne
      have hF1 : F k 1 = 0 := hrot12 k 1 (Or.inl rfl)
      have hF2 : F k 2 = 0 := hrot12 k 2 (Or.inr rfl)
      have hdot : ∑ l : Fin 3, F k l * (k l : ℂ) = 0 := by
        rw [Fin.sum_univ_three, hF0, hF1, hF2]; simp
      rw [hdot, zero_div, zero_mul, sub_zero]
      fin_cases j <;> assumption

/-- Erratum 1 PDE counterexample (`\eqref{Ih}`, `09-03.tex:112` vs `495`, `634`, `640`): reading
`\eqref{Ih}` literally with $\|\varphi\|_{L^2}^2$ instead of $\|\nabla \varphi\|_{L^2}^2$
satisfies all parameter, forcing, and interpolant hypotheses of `Theorem \ref{teoBardina}` and
`Theorem \ref{teoNSalpha}` on $\Omega = [0, 10\pi]^3$ ($\lambda_1 = 1/25$) with
$I_h = -\mathrm{id}$, $u = 0$, $f = 0$, $\nu = \alpha = \beta = 1$, $\eta = 1/16$, $c_1 = 4$,
$c_2 = 1/100$, $h = 1$, yet nonzero assimilated solutions $w_B, w_N$ grow exponentially and
violate both `\eqref{error}` and `\eqref{teo22}` at $t = 1$. -/
theorem erratum1_interpolant_L2_counterexample :
    ∃ (L ν α β η c₁ c₂ h F_sq : ℝ) (hL : 0 < L)
      (I_h : VVelField L 2 →ₗ[ℝ] VVelField L 0)
      (f : ℝ → VVelField L 0)
      (u₀ w₀ : VVelField L 2)
      (u wB wN : ℝ → VVelField L 2)
      (u_t wB_t wN_t : ℝ → VVelField L 0),
      0 < ν ∧ 0 < α ∧ 0 < β ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < h ∧
      (∀ φ : VVelField L 2,
        normHSq L (I_h φ - φ.embed hL zero_le_two) ≤
          c₁ * h ^ 2 * normHSq L (φ.embed hL zero_le_two) +
            c₂ * h ^ 4 * normDASq L φ) ∧
      IsForceBound L f F_sq ∧
      (27 * gnConst ^ 4 / 16) * ((3 / ν) ^ 3) * (refBoundM1 L ν α hL u₀ F_sq ^ 2 / α ^ 4) < η ∧
      2 * η * c₁ * h ^ 2 < ν ∧
      2 * η * c₂ * h ^ 4 < ν * β ^ 2 ∧
      (576 * gnConst ^ 8 * refBoundM1 L ν α hL u₀ F_sq ^ 2) / (α ^ 4 * ν ^ 3) < η ∧
      η * c₁ * h ^ 2 + (η ^ 2 * c₁ * β ^ 2 * h ^ 2) / ν +
        (432 * gnConst ^ 8 * β ^ 2 * refBoundM1 L ν α hL u₀ F_sq ^ 2) / (ν ^ 3 * α ^ 4) -
        η * β ^ 2 < 11 * ν / 16 ∧
      η * c₂ * h ^ 4 + (η ^ 2 * β ^ 2 * c₂ * h ^ 4) / ν < (ν / 4) * β ^ 2 ∧
      IsBardinaSol L ν α u₀ f u u_t ∧
      IsBardinaCDASol L ν β η I_h w₀ f u wB wB_t ∧
      IsNSAlphaSol L ν α u₀ f u u_t ∧
      IsNSAlphaCDASol L ν β η I_h w₀ f u wN wN_t ∧
      ∃ t ≥ 0,
        Real.exp (-(lambda1 L * ν / 2) * t) *
          (normHSq L ((w₀ - u₀).embed hL zero_le_two) +
            β ^ 2 * normVSq L ((w₀ - u₀).embed hL one_le_two)) +
        ((2 * Real.exp 1) / (Real.exp (1 / 2 : ℝ) - 1)) *
          ((|β ^ 2 - α ^ 2| ^ 2 / β ^ 2) * bardinaErrorConstM2 L ν α F_sq hL u₀) <
        normHSq L ((wB t - u t).embed hL zero_le_two) +
          β ^ 2 * normVSq L ((wB t - u t).embed hL one_le_two) ∧
        Real.exp (-(lambda1 L * ν / 2) * t) *
          (normHSq L ((w₀ - u₀).embed hL zero_le_two) +
            β ^ 2 * normVSq L ((w₀ - u₀).embed hL one_le_two)) +
        ((2 * Real.exp 1) / (Real.exp (1 / 2 : ℝ) - 1)) *
          ((|β ^ 2 - α ^ 2| ^ 2 / β ^ 2) * nsAlphaErrorConstM3 L ν α F_sq hL u₀) <
        normHSq L ((wN t - u t).embed hL zero_le_two) +
          β ^ 2 * normVSq L ((wN t - u t).embed hL one_le_two) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set L : ℝ := 10 * Real.pi
  have hL : 0 < L := by positivity
  have hlam : lambda1 L = 1 / 25 := by
    rw [lambda1_def]; dsimp only [L]; field_simp [Real.pi_ne_zero]; norm_num
  have hcf : cubeFreqSq L sampleMode = 1 / 25 := by
    rw [cubeFreqSq_sampleMode_eq]; dsimp only [L]; field_simp [Real.pi_ne_zero]; norm_num
  set e₂ : VVelField L 2 := shearField L 2
  set e₀ : VVelField L 0 := shearField L 0
  set E : ℝ := L ^ 3 * 2
  have hE : 0 < E := by positivity
  let I_h : VVelField L 2 →ₗ[ℝ] VVelField L 0 :=
    { toFun := fun φ ↦ -(φ.embed hL zero_le_two)
      map_add' := fun φ ψ ↦ by ext k j; simp; ring
      map_smul' := fun r φ ↦ by ext k j; simp }
  set rB : ℝ := 209 / 10400
  set rN : ℝ := 9 / 400
  let φB : ℝ → ℝ := fun t ↦ Real.exp (rB * t)
  let φB' : ℝ → ℝ := fun t ↦ rB * Real.exp (rB * t)
  let φN : ℝ → ℝ := fun t ↦ Real.exp (rN * t)
  let φN' : ℝ → ℝ := fun t ↦ rN * Real.exp (rN * t)
  have hφB_deriv : ∀ t : ℝ, HasDerivAt φB (φB' t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s ↦ rB * s) rB t := by
      simpa using (hasDerivAt_id t).const_mul rB
    exact ((Real.hasDerivAt_exp (rB * t)).comp t hlin).congr_deriv (mul_comm _ _)
  have hφN_deriv : ∀ t : ℝ, HasDerivAt φN (φN' t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s ↦ rN * s) rN t := by
      simpa using (hasDerivAt_id t).const_mul rN
    exact ((Real.hasDerivAt_exp (rN * t)).comp t hlin).congr_deriv (mul_comm _ _)
  have hnormH_smul : ∀ c : ℝ, normHSq L ((c • e₂).embed hL zero_le_two) = c ^ 2 * E := fun c ↦ by
    have heq : (c • e₂).embed hL zero_le_two = c • e₀ := by ext k j; rfl
    rw [heq, normHSq_def, ← innerSobolev_self, innerSobolev_smul_left,
      innerSobolev_comm, innerSobolev_smul_left, innerSobolev_self, normSobolevSq_shearField]
    simp only [Real.rpow_zero]; ring
  have hnormV_smul : ∀ c : ℝ,
      normVSq L ((c • e₂).embed hL one_le_two) = c ^ 2 * ((1 / 25 : ℝ) * E) := fun c ↦ by
    have heq : (c • e₂).embed hL one_le_two = c • shearField L 1 := by ext k j; rfl
    rw [heq, normVSq_def, ← innerSobolev_self, innerSobolev_smul_left,
      innerSobolev_comm, innerSobolev_smul_left, innerSobolev_self, normSobolevSq_shearField,
      hcf]
    simp only [Real.rpow_one]; ring
  have hstokes_smul : ∀ c : ℝ, stokesOp L (c • e₂) = ((1 / 25 : ℝ) * c) • e₀ := fun c ↦ by
    ext k j
    simp only [stokesOp_hat, VVelField.smul_hat]
    change (cubeFreqSq L k : ℂ) * ((c : ℂ) * sampleHat k j) =
      (((1 / 25 : ℝ) * c : ℝ) : ℂ) * sampleHat k j
    by_cases hk : k = sampleMode ∨ k = -sampleMode
    · have hcfk : cubeFreqSq L k = 1 / 25 := by
        rcases hk with rfl | rfl
        · exact hcf
        · rw [cubeFreqSq_neg, hcf]
      rw [hcfk]; push_cast; ring
    · have hx : sampleHat k j = 0 := by simp [sampleHat, hk]
      rw [hx]; simp
  have hzero := zero_solutions_inhabited L 1 1 1 (1 / 16 : ℝ) I_h
  have hM1 : refBoundM1 L 1 1 hL 0 0 = 0 := by
    rw [refBoundM1_def]
    have h0 : (0 : VVelField L 2).embed hL zero_le_two = 0 := by ext k j; rfl
    have h1 : (0 : VVelField L 2).embed hL one_le_two = 0 := by ext k j; rfl
    rw [h0, h1, normHSq_zero, normVSq_zero]; norm_num
  have hmode_deriv : ∀ {ψ ψ' : ℝ → ℝ}, (∀ t, HasDerivAt ψ (ψ' t) t) →
      ∀ t ≥ 0, ∀ k j, HasDerivAt (fun s ↦ (ψ s • e₂).hat k j) ((ψ' t • e₀).hat k j) t := by
    intro ψ ψ' hψ t _ k j
    have heq : (fun s ↦ (ψ s • e₂).hat k j) = fun s ↦ (ψ s : ℂ) * sampleHat k j := by ext s; rfl
    rw [heq]
    exact ((hψ t).ofReal_comp).mul_const (sampleHat k j)
  have hdiff_deriv : ∀ {ψ ψ' : ℝ → ℝ}, (∀ t, HasDerivAt ψ (ψ' t) t) →
      ∀ (hL' : 0 < L) {u_t' : ℝ → VVelField L 0},
        (∀ t ≥ 0, ∀ k j,
          HasDerivAt (fun _ : ℝ ↦ (0 : VVelField L 2).hat k j) ((u_t' t).hat k j) t) →
        ∀ t ≥ 0, HasDerivAt
          (fun s ↦ normHSq L ((ψ s • e₂ - 0).embed hL' zero_le_two) +
            (1 : ℝ) ^ 2 * normVSq L ((ψ s • e₂ - 0).embed hL' one_le_two))
          (2 * (innerH L (ψ' t • e₀ - u_t' t) ((ψ t • e₂ - 0).embed hL' zero_le_two) +
            (1 : ℝ) ^ 2 * innerH L (ψ' t • e₀ - u_t' t) (stokesOp L (ψ t • e₂ - 0)))) t := by
    intro ψ ψ' hψ hL' u_t' hu_deriv t ht
    have hut0 : u_t' t = 0 := by
      ext k j; exact (hu_deriv t ht k j).unique (hasDerivAt_const t _)
    have hfun : (fun s ↦ normHSq L ((ψ s • e₂ - 0).embed hL' zero_le_two) +
          (1 : ℝ) ^ 2 * normVSq L ((ψ s • e₂ - 0).embed hL' one_le_two)) =
        fun s ↦ ((26 / 25 : ℝ) * E) * ψ s ^ 2 := by
      ext s
      have h0 : (ψ s • e₂ - 0).embed hL' zero_le_two = (ψ s • e₂).embed hL zero_le_two := by
        ext k j; simp
      have h1 : (ψ s • e₂ - 0).embed hL' one_le_two = (ψ s • e₂).embed hL one_le_two := by
        ext k j; simp
      rw [h0, h1, hnormH_smul, hnormV_smul]; ring
    have hrhs : 2 * (innerH L (ψ' t • e₀ - u_t' t) ((ψ t • e₂ - 0).embed hL' zero_le_two) +
          (1 : ℝ) ^ 2 * innerH L (ψ' t • e₀ - u_t' t) (stokesOp L (ψ t • e₂ - 0))) =
        ((26 / 25 : ℝ) * E) * (2 * ψ t * ψ' t) := by
      have h0 : (ψ t • e₂ - 0).embed hL' zero_le_two = ψ t • e₀ := by
        rw [sub_zero]; ext k j; rfl
      have hsub : ψ t • e₂ - 0 = ψ t • e₂ := sub_zero _
      rw [hut0, sub_zero, h0, hsub, hstokes_smul, innerH_shear_smul, innerH_shear_smul]
      ring
    rw [hfun, hrhs]
    convert ((hψ t).pow 2).const_mul ((26 / 25 : ℝ) * E) using 1
    ring
  have hdiff_deriv_int : ∀ {ψ ψ' : ℝ → ℝ}, Continuous ψ → Continuous ψ' →
      ∀ (hL' : 0 < L) {u_t' : ℝ → VVelField L 0},
        (∀ t ≥ 0, ∀ k j,
          HasDerivAt (fun _ : ℝ ↦ (0 : VVelField L 2).hat k j) ((u_t' t).hat k j) t) →
        ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable
          (fun s ↦ 2 * (innerH L (ψ' s • e₀ - u_t' s) ((ψ s • e₂ - 0).embed hL' zero_le_two) +
            (1 : ℝ) ^ 2 * innerH L (ψ' s • e₀ - u_t' s) (stokesOp L (ψ s • e₂ - 0))))
          volume a b := by
    intro ψ ψ' hψc hψ'c hL' u_t' hu_deriv a b ha hab
    have hcont : Continuous fun s ↦ 2 * ((26 / 25 : ℝ) * E) * ψ s * ψ' s := by fun_prop
    refine (intervalIntegrable_congr fun s hs ↦ ?_).mp (hcont.intervalIntegrable a b)
    have hs0 : 0 ≤ s := by rw [Set.uIoc_of_le hab] at hs; exact ha.trans hs.1.le
    have hut0 : u_t' s = 0 := by
      ext k j; exact (hu_deriv s hs0 k j).unique (hasDerivAt_const s _)
    have h0 : (ψ s • e₂ - 0).embed hL' zero_le_two = ψ s • e₀ := by
      rw [sub_zero]; ext k j; rfl
    have hsub : ψ s • e₂ - 0 = ψ s • e₂ := sub_zero _
    rw [hut0, sub_zero, h0, hsub, hstokes_smul, innerH_shear_smul, innerH_shear_smul]
    ring
  have hleray_neg : ∀ c : ℝ, ∀ k j, lerayProjModes (-(c • e₀)).hat k j = (-(c • e₀)).hat k j :=
    fun c k j ↦ lerayProjModes_of_div_free hL (-(c • e₀)).zero_mean (-(c • e₀)).div_free k j
  refine ⟨L, 1, 1, 1, 1 / 16, 4, 1 / 100, 1, 0, hL, I_h, fun _ ↦ 0, 0, e₂, fun _ ↦ 0,
    fun t ↦ φB t • e₂, fun t ↦ φN t • e₂, fun _ ↦ 0, fun t ↦ φB' t • e₀, fun t ↦ φN' t • e₀,
    zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, by norm_num, zero_lt_one,
    ?_, ⟨le_rfl, fun _ _ ↦ by simp⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    hzero.1, ?_, hzero.2.1, ?_, 1, zero_le_one, ?_, ?_⟩
  · intro φ
    have hsub : I_h φ - φ.embed hL zero_le_two = (-2 : ℝ) • φ.embed hL zero_le_two := by
      ext k j; change -(φ.hat k j) - φ.hat k j = ((-2 : ℝ) : ℂ) * φ.hat k j; push_cast; ring
    have hnorm : normHSq L ((-2 : ℝ) • φ.embed hL zero_le_two) =
        4 * normHSq L (φ.embed hL zero_le_two) := by
      rw [normHSq_def, ← innerSobolev_self, innerSobolev_smul_left,
        innerSobolev_comm, innerSobolev_smul_left, innerSobolev_self, ← normHSq_def]
      ring
    rw [hsub, hnorm]
    have hda := normDASq_nonneg hL.le φ
    linarith
  · rw [hM1]; norm_num
  · norm_num
  · norm_num
  · rw [hM1]; norm_num
  · rw [hM1]; norm_num
  · norm_num
  · refine ⟨by simp [φB], hmode_deriv hφB_deriv, hdiff_deriv hφB_deriv,
      hdiff_deriv_int (continuous_iff_continuousAt.mpr fun t ↦ (hφB_deriv t).continuousAt)
        (by dsimp only [φB']; fun_prop), fun t _ k j ↦ ?_⟩
    have hB0 := congrFun (congrFun (bilinearBModes_shear_smul L (φB t) (φB t) 2 2) k) j
    simp only [Pi.zero_apply] at hB0
    rw [hB0, add_zero]
    have hIh_sub : I_h (φB t • e₂) - I_h 0 = -(φB t • e₀) := by
      rw [map_zero, sub_zero]; ext k' j'; rfl
    rw [hIh_sub, hleray_neg]
    by_cases hk : k = sampleMode ∨ k = -sampleMode
    · have hcfk : cubeFreqSq L k = 1 / 25 := by
        rcases hk with rfl | rfl
        · exact hcf
        · rw [cubeFreqSq_neg, hcf]
      rw [hcfk]
      change ((1 + 1 ^ 2 * (1 / 25 : ℝ) : ℝ) : ℂ) * ((φB' t : ℂ) * sampleHat k j) +
        ((1 * (1 / 25) * (1 + 1 ^ 2 * (1 / 25 : ℝ)) : ℝ) : ℂ) * ((φB t : ℂ) * sampleHat k j) =
        0 - ((1 / 16 : ℝ) : ℂ) * -((φB t : ℂ) * sampleHat k j)
      have hide : (1 + (1 / 25 : ℝ)) * φB' t + (1 / 25) * (1 + 1 / 25) * φB t =
          (1 / 16 : ℝ) * φB t := by
        dsimp only [φB, φB', rB]; ring
      have hideC := congrArg (fun x : ℝ ↦ (x : ℂ) * sampleHat k j) hide
      push_cast at hideC ⊢
      linear_combination hideC
    · have hx : sampleHat k j = 0 := by simp [sampleHat, hk]
      simp [e₂, e₀, shearField, hx]
  · refine ⟨by simp [φN], hmode_deriv hφN_deriv, hdiff_deriv hφN_deriv,
      hdiff_deriv_int (continuous_iff_continuousAt.mpr fun t ↦ (hφN_deriv t).continuousAt)
        (by dsimp only [φN']; fun_prop), fun hL' t _ k j ↦ ?_⟩
    have hz : ((φN t • e₂).embed hL' zero_le_two) + (1 : ℝ) ^ 2 • stokesOp L (φN t • e₂) =
        (φN t * (26 / 25 : ℝ)) • e₀ := by
      ext k' j'
      have hs := congrArg (fun v : VVelField L 0 ↦ v.hat k' j') (hstokes_smul (φN t))
      simp only [VVelField.add_hat, VVelField.embed_hat, VVelField.smul_hat] at hs ⊢
      rw [hs]
      have hhat : e₂.hat k' j' = e₀.hat k' j' := rfl
      rw [hhat]; push_cast; ring
    rw [hz]
    have hB0 := congrFun (congrFun
      (bilinearBTildeModes_shear_smul L (φN t) (φN t * (26 / 25 : ℝ)) 2 0) k) j
    simp only [Pi.zero_apply] at hB0
    rw [hB0, add_zero]
    have hIh_sub : I_h (φN t • e₂) - I_h 0 = -(φN t • e₀) := by
      rw [map_zero, sub_zero]; ext k' j'; rfl
    rw [hIh_sub, hleray_neg]
    by_cases hk : k = sampleMode ∨ k = -sampleMode
    · have hcfk : cubeFreqSq L k = 1 / 25 := by
        rcases hk with rfl | rfl
        · exact hcf
        · rw [cubeFreqSq_neg, hcf]
      rw [hcfk]
      change ((1 + 1 ^ 2 * (1 / 25 : ℝ) : ℝ) : ℂ) * ((φN' t : ℂ) * sampleHat k j) +
        ((1 * (1 / 25) * (1 + 1 ^ 2 * (1 / 25 : ℝ)) : ℝ) : ℂ) * ((φN t : ℂ) * sampleHat k j) =
        0 - (((1 / 16 : ℝ) * (1 + 1 ^ 2 * (1 / 25 : ℝ)) : ℝ) : ℂ) * -((φN t : ℂ) * sampleHat k j)
      have hide : (1 + (1 / 25 : ℝ)) * φN' t + (1 / 25) * (1 + 1 / 25) * φN t =
          ((1 / 16 : ℝ) * (1 + 1 / 25)) * φN t := by
        dsimp only [φN, φN', rN]; ring
      have hideC := congrArg (fun x : ℝ ↦ (x : ℂ) * sampleHat k j) hide
      push_cast at hideC ⊢
      linear_combination hideC
    · have hx : sampleHat k j = 0 := by simp [sampleHat, hk]
      simp [e₂, e₀, shearField, hx]
  · have hlhs : normHSq L ((φB 1 • e₂ - 0).embed hL zero_le_two) +
        (1 : ℝ) ^ 2 * normVSq L ((φB 1 • e₂ - 0).embed hL one_le_two) =
        Real.exp (2 * rB) * ((26 / 25 : ℝ) * E) := by
      have hsub : φB 1 • e₂ - 0 = φB 1 • e₂ := sub_zero _
      rw [hsub, hnormH_smul, hnormV_smul]
      have hexp2 : φB 1 ^ 2 = Real.exp (2 * rB) := by
        dsimp only [φB]; rw [mul_one, sq, ← Real.exp_add]; ring_nf
      rw [hexp2]; ring
    have hrhs0 : normHSq L ((e₂ - 0).embed hL zero_le_two) +
        (1 : ℝ) ^ 2 * normVSq L ((e₂ - 0).embed hL one_le_two) = (26 / 25 : ℝ) * E := by
      have hsub : e₂ - 0 = (1 : ℝ) • e₂ := by rw [sub_zero, one_smul]
      rw [hsub, hnormH_smul, hnormV_smul]; ring
    rw [hlhs, hrhs0, hlam]
    have hzero_err : ((2 * Real.exp 1) / (Real.exp (1 / 2 : ℝ) - 1)) *
        ((|(1 : ℝ) ^ 2 - 1 ^ 2| ^ 2 / 1 ^ 2) * bardinaErrorConstM2 L 1 1 0 hL 0) = 0 := by
      norm_num
    rw [hzero_err, add_zero, show -(1 / 25 * 1 / 2 : ℝ) * 1 = -1 / 50 by ring]
    exact mul_lt_mul_of_pos_right (Real.exp_strictMono (by norm_num)) (by positivity)
  · have hlhs : normHSq L ((φN 1 • e₂ - 0).embed hL zero_le_two) +
        (1 : ℝ) ^ 2 * normVSq L ((φN 1 • e₂ - 0).embed hL one_le_two) =
        Real.exp (2 * rN) * ((26 / 25 : ℝ) * E) := by
      have hsub : φN 1 • e₂ - 0 = φN 1 • e₂ := sub_zero _
      rw [hsub, hnormH_smul, hnormV_smul]
      have hexp2 : φN 1 ^ 2 = Real.exp (2 * rN) := by
        dsimp only [φN]; rw [mul_one, sq, ← Real.exp_add]; ring_nf
      rw [hexp2]; ring
    have hrhs0 : normHSq L ((e₂ - 0).embed hL zero_le_two) +
        (1 : ℝ) ^ 2 * normVSq L ((e₂ - 0).embed hL one_le_two) = (26 / 25 : ℝ) * E := by
      have hsub : e₂ - 0 = (1 : ℝ) • e₂ := by rw [sub_zero, one_smul]
      rw [hsub, hnormH_smul, hnormV_smul]; ring
    rw [hlhs, hrhs0, hlam]
    have hzero_err : ((2 * Real.exp 1) / (Real.exp (1 / 2 : ℝ) - 1)) *
        ((|(1 : ℝ) ^ 2 - 1 ^ 2| ^ 2 / 1 ^ 2) * nsAlphaErrorConstM3 L 1 1 0 hL 0) = 0 := by
      norm_num
    rw [hzero_err, add_zero, show -(1 / 25 * 1 / 2 : ℝ) * 1 = -1 / 50 by ring]
    exact mul_lt_mul_of_pos_right (Real.exp_strictMono (by norm_num)) (by positivity)

/-- Erratum 2 proof-step counterexample (`09-03.tex:433`): the inequality
$\|(I + \alpha^2 A)^{-1} w\|_{L^2} \le \frac{1}{4\pi^2 \alpha^2} \|w\|_{D'}$ used in the proof
of `Lemma \ref{lem7}` fails on a nonzero periodic velocity field $w \in \dot{V}_0$ on
$[0, 2\pi]^3$ at $\alpha = 1$ (contradicting `\eqref{inequality-1}`, which has $\alpha^{-2}$
without the $1/(4\pi^2)$ factor). -/
theorem erratum2_nsAlpha_helmholtz_DPrime_counterexample :
    ∃ (L α : ℝ) (hL : 0 < L) (hα : α ≠ 0) (w : VVelField L 0),
      (1 / (4 * Real.pi ^ 2 * α ^ 2)) ^ 2 *
        normDPrimeSq L (w.embed hL (by norm_num : (-2 : ℝ) ≤ 0)) <
      normHSq L ((helmholtzInv hα w).embed hL zero_le_two) := by
  have hL : (0 : ℝ) < 2 * Real.pi := by have := Real.pi_pos; positivity
  refine ⟨2 * Real.pi, 1, hL, one_ne_zero, shearField (2 * Real.pi) 0, ?_⟩
  have hcf : cubeFreqSq (2 * Real.pi) sampleMode = 1 := by
    rw [cubeFreqSq_sampleMode_eq]; field_simp [Real.pi_ne_zero]
  have hdp : normDPrimeSq (2 * Real.pi)
      ((shearField (2 * Real.pi) 0).embed hL (by norm_num : (-2 : ℝ) ≤ 0)) =
      (2 * Real.pi) ^ 3 * 2 := by
    rw [normDPrimeSq_def]
    have heq : (shearField (2 * Real.pi) 0).embed hL (by norm_num : (-2 : ℝ) ≤ 0) =
        shearField (2 * Real.pi) (-2) := by ext k j; rfl
    rw [heq, normSobolevSq_shearField, hcf]; norm_num
  have hhelm : normHSq (2 * Real.pi)
      ((helmholtzInv one_ne_zero (shearField (2 * Real.pi) 0)).embed hL zero_le_two) =
      (1 / 4 : ℝ) * ((2 * Real.pi) ^ 3 * 2) := by
    have heq : (helmholtzInv one_ne_zero (shearField (2 * Real.pi) 0)).embed hL zero_le_two =
        (1 / 2 : ℝ) • shearField (2 * Real.pi) 0 := by
      ext k j
      simp only [VVelField.embed_hat, helmholtzInv_hat, VVelField.smul_hat]
      by_cases hk : k = sampleMode ∨ k = -sampleMode
      · have hcfk : cubeFreqSq (2 * Real.pi) k = 1 := by
          rcases hk with rfl | rfl
          · exact hcf
          · rw [cubeFreqSq_neg, hcf]
        rw [hcfk]; norm_num
      · have hx : sampleHat k j = 0 := by simp [sampleHat, hk]
        change ((1 + 1 ^ 2 * cubeFreqSq (2 * Real.pi) k : ℝ) : ℂ)⁻¹ * sampleHat k j =
          ((1 / 2 : ℝ) : ℂ) * sampleHat k j
        rw [hx, mul_zero, mul_zero]
    rw [heq, normHSq_def, ← innerSobolev_self, innerSobolev_smul_left,
      innerSobolev_comm, innerSobolev_smul_left, innerSobolev_self, normSobolevSq_shearField]
    simp only [Real.rpow_zero]; ring
  rw [hdp, hhelm]
  have hpi4 : 4 < 16 * Real.pi ^ 4 := by
    have h2 : 2 ≤ Real.pi := Real.two_le_pi
    have hsq : 4 ≤ Real.pi ^ 2 := by nlinarith
    have h4 : 16 ≤ Real.pi ^ 4 := by nlinarith
    linarith
  have hinv_lt : (1 / (4 * Real.pi ^ 2 * (1 : ℝ) ^ 2)) ^ 2 < 1 / 4 := by
    have heq : (1 / (4 * Real.pi ^ 2 * (1 : ℝ) ^ 2)) ^ 2 = (16 * Real.pi ^ 4)⁻¹ := by ring
    rw [heq]
    exact (inv_lt_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hE : 0 < (2 * Real.pi) ^ 3 * 2 := by positivity
  nlinarith

/-- Erratum 2 coefficient comparison (`Lemma \ref{lem7}`, `09-03.tex:420-421`): the nonlinear
coefficient $c^2 / (16\pi^4)$ propagated from `09-03.tex:433`–`434` is strictly smaller than
the proof-derived `gnConst ^ 4` used in `nsAlpha_time_deriv_integral_bound` and
`Theorem \ref{teoNSalpha}` (`09-03.tex:550-552`) (algebraic coefficient comparison; no
`IsNSAlphaSol` trajectory disproof is claimed). -/
theorem erratum2_nsAlpha_lem7_coeff_gap :
    gnConst ^ 2 / (16 * Real.pi ^ 4) < gnConst ^ 4 := by
  have hgn1 : 1 < gnConst := by
    rw [gnConst_def]
    have := agmonConst_pos
    have hrt : 0 ≤ Real.sqrt (Real.sqrt sobolevSixConst) := Real.sqrt_nonneg _
    linarith
  have hpi : 1 < 16 * Real.pi ^ 4 := by
    have h1 : 1 < Real.pi := by linarith [Real.two_le_pi]
    have h2 : 1 < Real.pi ^ 2 := by nlinarith
    have h4 : 1 < Real.pi ^ 4 := by nlinarith
    linarith
  have h1 : gnConst ^ 2 / (16 * Real.pi ^ 4) < gnConst ^ 2 :=
    div_lt_self (sq_pos_of_pos (by linarith)) hpi
  have h2 : gnConst ^ 2 < gnConst ^ 4 := by
    have hsq : 1 < gnConst ^ 2 := by nlinarith
    nlinarith [sq_nonneg gnConst]
  linarith

/-- Erratum 3 upper-bound formula comparison (`Theorem \ref{teoBardina}`, `09-03.tex:469`,
`526-530`): compares the literal printed $M_2$ expression of `09-03.tex:469` (with $\alpha^2$
instead of $\alpha^8$ and undistributed `(1, 3)` instead of `(3, 13/2)` on $F_\infty^2$) against
the proof-derived `bardinaErrorConstM2` on nonzero $u_0 \in \dot{V}_2$, showing strict gap both
at $\alpha = 1/2, F_\infty^2 = 0$ and at $\alpha = 1, F_\infty^2 = 1$ (algebraic upper-bound
discrepancy; not a PDE-trajectory counterexample to `\eqref{error}`). -/
theorem erratum3_bardina_M2_formula_gap :
    let M2_printed := fun (L ν α F_sq : ℝ) (hL : 0 < L) (u₀ : VVelField L 2) ↦
      let M1 := refBoundM1 L ν α hL u₀ F_sq
      (7 * M1) / α ^ 2 +
        (81 / 256 : ℝ) * ((gnConst ^ 16 * M1 ^ 5) / (ν ^ 8 * α ^ 2 * lambda1 L)) +
        (1 / (ν ^ 2 * lambda1 L) + 3 / (ν ^ 2 * lambda1 L ^ 2 * α ^ 2)) * F_sq
    (∃ (L ν α F_sq : ℝ) (hL : 0 < L) (u₀ : VVelField L 2),
      0 < ν ∧ 0 < α ∧ u₀ ≠ 0 ∧ F_sq = 0 ∧
      M2_printed L ν α F_sq hL u₀ < bardinaErrorConstM2 L ν α F_sq hL u₀) ∧
    (∃ (L ν α F_sq : ℝ) (hL : 0 < L) (u₀ : VVelField L 2),
      0 < ν ∧ 0 < α ∧ u₀ ≠ 0 ∧ 0 < F_sq ∧
      M2_printed L ν α F_sq hL u₀ < bardinaErrorConstM2 L ν α F_sq hL u₀) := by
  have hL : (0 : ℝ) < 2 * Real.pi := by have := Real.pi_pos; positivity
  have hlam : lambda1 (2 * Real.pi) = 1 := by
    rw [lambda1_def]; field_simp [Real.pi_ne_zero]; norm_num
  have hcf : cubeFreqSq (2 * Real.pi) sampleMode = 1 := by
    rw [cubeFreqSq_sampleMode_eq]; field_simp [Real.pi_ne_zero]
  have hne : shearField (2 * Real.pi) 2 ≠ 0 := by
    intro h
    have hpt := congrArg (fun v : VVelField (2 * Real.pi) 2 ↦ v.hat sampleMode 1) h
    simp [shearField, sampleHat] at hpt
  have h0_norm : normHSq (2 * Real.pi) ((shearField (2 * Real.pi) 2).embed hL zero_le_two) =
      (2 * Real.pi) ^ 3 * 2 := by
    rw [normHSq_def]
    have heq : (shearField (2 * Real.pi) 2).embed hL zero_le_two = shearField (2 * Real.pi) 0 := by
      ext k j; rfl
    rw [heq, normSobolevSq_shearField]; norm_num
  refine ⟨⟨2 * Real.pi, 1, 1 / 2, 0, hL, shearField (2 * Real.pi) 2,
      zero_lt_one, by norm_num, hne, rfl, ?_⟩,
    ⟨2 * Real.pi, 1, 1, 1, hL, shearField (2 * Real.pi) 2,
      zero_lt_one, zero_lt_one, hne, zero_lt_one, ?_⟩⟩
  · dsimp only
    rw [bardinaErrorConstM2_def, hlam]
    have hM1 : 0 < refBoundM1 (2 * Real.pi) 1 (1 / 2) hL (shearField (2 * Real.pi) 2) 0 := by
      rw [refBoundM1_def, h0_norm]
      have := normVSq_nonneg hL.le ((shearField (2 * Real.pi) 2).embed hL one_le_two)
      positivity
    have hc := gnConst_pos
    set M1 := refBoundM1 (2 * Real.pi) 1 (1 / 2) hL (shearField (2 * Real.pi) 2) 0
    have h_inv_lt : ((1 / 2 : ℝ) ^ 2)⁻¹ < ((1 / 2 : ℝ) ^ 8)⁻¹ := by norm_num
    have hpos : 0 < (81 / 256 : ℝ) * (gnConst ^ 16 * M1 ^ 5) := by positivity
    have hmain : (81 / 256 : ℝ) * (gnConst ^ 16 * M1 ^ 5 / ((1 : ℝ) ^ 8 * (1 / 2) ^ 2 * 1)) <
        (81 / 256 : ℝ) * (gnConst ^ 16 * M1 ^ 5 / ((1 : ℝ) ^ 8 * (1 / 2) ^ 8 * 1)) := by
      calc (81 / 256 : ℝ) * (gnConst ^ 16 * M1 ^ 5 / ((1 : ℝ) ^ 8 * (1 / 2) ^ 2 * 1))
          = (81 / 256 : ℝ) * (gnConst ^ 16 * M1 ^ 5) * ((1 / 2 : ℝ) ^ 2)⁻¹ := by ring
        _ < (81 / 256 : ℝ) * (gnConst ^ 16 * M1 ^ 5) * ((1 / 2 : ℝ) ^ 8)⁻¹ :=
            mul_lt_mul_of_pos_left h_inv_lt hpos
        _ = (81 / 256 : ℝ) * (gnConst ^ 16 * M1 ^ 5 / ((1 : ℝ) ^ 8 * (1 / 2) ^ 8 * 1)) := by ring
    linarith
  · dsimp only
    rw [bardinaErrorConstM2_def, hlam]
    linarith

end Papers.arxiv_2409_03042
