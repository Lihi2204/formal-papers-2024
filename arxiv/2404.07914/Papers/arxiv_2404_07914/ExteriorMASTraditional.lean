module

/- Source paper attribution (adapted work):
   Adapted from: Georgios D. Kolezas, George Fikioris, and John A. Roumeliotis,
   "Convergence, divergence, and inherent oscillations in MFS solutions of
   two-dimensional Laplace-Neumann problems", arXiv:2404.07914 (2024-04-11),
   https://arxiv.org/abs/2404.07914. Copyright (c) 2024 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2404_07914.ExteriorMASBounded

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2404_07914.PoissonIntegrals

/-!
# Exterior Circular MAS with Traditional Fundamental Solutions (`arXiv:2404.07914`)

This module formalizes the traditional-fundamental-solution MAS potential, collocation system,
DFT diagonalization, and exact current shift relation of Section 5 (`\label{MAStrad}`, lines
426–454) of Georgios D. Kolezas, George Fikioris, and John A. Roumeliotis, *Convergence,
divergence, and inherent oscillations in MFS solutions of two-dimensional Laplace-Neumann problems*
(`arXiv:2404.07914v1`).

## Main declarations

* **Traditional MAS potential (`\eqref{Asc3}`)**:
  `Papers.arxiv_2404_07914.extTradMASPotential`,
  `Papers.arxiv_2404_07914.extTradMASPotential_polar`,
  `Papers.arxiv_2404_07914.harmonicOnNhd_extTradMASPotential`,
  `Papers.arxiv_2404_07914.tendsto_extTradMASPotential_sub_log_cocompact`.
* **Collocation system and DFT (`\eqref{sys2}`, `\eqref{bmprime}`,
  `\eqref{Im-prime}`–`\eqref{I0-prime}`)**:
  `Papers.arxiv_2404_07914.extTradSysFirstRow`,
  `Papers.arxiv_2404_07914.extTradSysFirstRow_eq_add_one`,
  `Papers.arxiv_2404_07914.extTradMASPotential_neumannCollocation_iff`,
  `Papers.arxiv_2404_07914.circDFT_extTradSysFirstRow_eq`,
  `Papers.arxiv_2404_07914.extTradCurrentDFT`, `Papers.arxiv_2404_07914.extTradCurrent`,
  `Papers.arxiv_2404_07914.extTradSys_eq_iff`,
  `Papers.arxiv_2404_07914.extTradCurrent_eq_extBoundedCurrent_add`,
  `Papers.arxiv_2404_07914.sum_extTradCurrent`.

## Source correspondence

`ex_article.tex`:
* Section 5 (`\eqref{Asc3}`–`\eqref{I0-prime}`, lines 426–454):
  `extTradMASPotential`, `extTradSysFirstRow`, `extTradMASPotential_neumannCollocation_iff`,
  `circDFT_extTradSysFirstRow_eq`, `extTradCurrentDFT`, `extTradCurrent`, `extTradSys_eq_iff`,
  `extTradCurrent_eq_cosine_sum_of_odd`, `extTradCurrent_eq_extBoundedCurrent_add`,
  `sum_extTradCurrent`.
-/

@[expose] public section

namespace Papers.arxiv_2404_07914

open scoped BigOperators Real Topology

open Complex Filter InnerProductSpace

/-! ### Section 1: Traditional MAS Potential (`\eqref{Asc3}`) and System (`\eqref{sys2}`) -/

section TraditionalSetup

/-- Traditional MAS scattered vector potential `A'^{sc}_{z,N}` (`\eqref{Asc3}`):
`μ₀ * ∑ ℓ, Ivec ℓ * (G(z - z_ℓ) + (2π)⁻¹ * log dref)` with `G = TauCeti.planarNewtonianKernel`. -/
noncomputable def extTradMASPotential (N : ℕ) (μ₀ raux dref : ℝ) (Ivec : Fin N → ℝ)
    (z : ℂ) : ℝ :=
  μ₀ * ∑ ℓ : Fin N, Ivec ℓ *
    (TauCeti.planarNewtonianKernel (z - polarToComplex raux (masAngle N ℓ)) +
      (2 * Real.pi)⁻¹ * Real.log dref)

/-- Definitional expansion of `Papers.arxiv_2404_07914.extTradMASPotential`. -/
theorem extTradMASPotential_def (N : ℕ) (μ₀ raux dref : ℝ) (Ivec : Fin N → ℝ) (z : ℂ) :
    extTradMASPotential N μ₀ raux dref Ivec z =
      μ₀ * ∑ ℓ : Fin N, Ivec ℓ *
        (TauCeti.planarNewtonianKernel (z - polarToComplex raux (masAngle N ℓ)) +
          (2 * Real.pi)⁻¹ * Real.log dref) := rfl

/-- Evaluation formula for `Papers.arxiv_2404_07914.extTradMASPotential`. -/
@[simp, grind =]
theorem extTradMASPotential_apply (N : ℕ) (μ₀ raux dref : ℝ) (Ivec : Fin N → ℝ) (z : ℂ) :
    extTradMASPotential N μ₀ raux dref Ivec z =
      μ₀ * ∑ ℓ : Fin N, Ivec ℓ *
        (TauCeti.planarNewtonianKernel (z - polarToComplex raux (masAngle N ℓ)) +
          (2 * Real.pi)⁻¹ * Real.log dref) := rfl

/-- Polar representation `\eqref{Asc3}` of `extTradMASPotential` for `0 < dref` away from the
auxiliary sources. -/
theorem extTradMASPotential_polar {N : ℕ} {μ₀ raux dref ρ φ : ℝ} {Ivec : Fin N → ℝ}
    (hdref : 0 < dref)
    (hne : ∀ ℓ : Fin N, polarToComplex ρ φ ≠ polarToComplex raux (masAngle N ℓ)) :
    extTradMASPotential N μ₀ raux dref Ivec (polarToComplex ρ φ) =
      -(μ₀ / (2 * Real.pi)) * ∑ ℓ : Fin N, Ivec ℓ *
        Real.log (Real.sqrt (ρ ^ 2 + raux ^ 2 - 2 * ρ * raux * Real.cos (φ - masAngle N ℓ)) /
          dref) := by
  rw [extTradMASPotential_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hdist_pos : 0 < ‖polarToComplex ρ φ - polarToComplex raux (masAngle N ℓ)‖ :=
    norm_sub_pos_iff.mpr (hne ℓ)
  rw [norm_polarToComplex_sub_polarToComplex] at hdist_pos
  rw [TauCeti.planarNewtonianKernel_def, norm_polarToComplex_sub_polarToComplex,
    Real.log_div hdist_pos.ne' hdref.ne']
  ring

private lemma harmonicOnNhd_finset_sum' {ι E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (t : Finset ι) (f : ι → E → F) (hf : ∀ i ∈ t, HarmonicOnNhd (f i) s) :
    HarmonicOnNhd (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      have hsub : HarmonicOnNhd (fun x ↦ f a x + ∑ i ∈ t, f i x) s :=
        (hf a (Finset.mem_insert_self a t)).add
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      simpa [Finset.sum_insert ha] using hsub

/-- For `0 ≤ raux`, `extTradMASPotential` is harmonic on `{z : ℂ | raux < ‖z‖}` for every `N`. -/
theorem harmonicOnNhd_extTradMASPotential (N : ℕ) (μ₀ : ℝ) {raux : ℝ} (hraux : 0 ≤ raux)
    (dref : ℝ) (Ivec : Fin N → ℝ) :
    HarmonicOnNhd (extTradMASPotential N μ₀ raux dref Ivec) {z : ℂ | raux < ‖z‖} := by
  have hterm : ∀ ℓ ∈ (Finset.univ : Finset (Fin N)),
      HarmonicOnNhd (fun w : ℂ ↦ Ivec ℓ *
          (TauCeti.planarNewtonianKernel (w - polarToComplex raux (masAngle N ℓ)) +
            (2 * Real.pi)⁻¹ * Real.log dref)) {z : ℂ | raux < ‖z‖} := fun ℓ _ z hz ↦ by
    have hz_gt : raux < ‖z‖ := hz
    have hzne : z ≠ polarToComplex raux (masAngle N ℓ) := fun heq ↦ by
      have hn : ‖z‖ = raux := by rw [heq, norm_polarToComplex_of_nonneg hraux]
      linarith
    exact ((TauCeti.harmonicAt_planarNewtonianKernel_sub hzne).add
      (harmonicAt_const _)).const_smul
  have hsum := (harmonicOnNhd_finset_sum' Finset.univ _ hterm).const_smul (c := μ₀)
  have hfun : (μ₀ • fun w : ℂ ↦ ∑ ℓ : Fin N, Ivec ℓ *
      (TauCeti.planarNewtonianKernel (w - polarToComplex raux (masAngle N ℓ)) +
        (2 * Real.pi)⁻¹ * Real.log dref)) = extTradMASPotential N μ₀ raux dref Ivec := by
    ext z; simp
  rwa [hfun] at hsum

/-- Logarithmic asymptotics at infinity for `extTradMASPotential`: for `0 < dref`,
`A'^{sc}_{z,N}(z) + (μ₀ / (2π)) * (∑ ℓ, Ivec ℓ) * log (‖z‖ / dref) → 0` as `z → ∞`. -/
theorem tendsto_extTradMASPotential_sub_log_cocompact (N : ℕ) (μ₀ : ℝ) {raux dref : ℝ}
    (hraux : 0 ≤ raux) (hdref : 0 < dref) (Ivec : Fin N → ℝ) :
    Tendsto (fun z : ℂ ↦ extTradMASPotential N μ₀ raux dref Ivec z +
        (μ₀ / (2 * Real.pi)) * (∑ ℓ : Fin N, Ivec ℓ) * Real.log (‖z‖ / dref))
      (cocompact ℂ) (𝓝 0) := by
  have hbase := tendsto_extBoundedMASPotential_cocompact N μ₀ raux Ivec
  have hev : (fun z : ℂ ↦ extTradMASPotential N μ₀ raux dref Ivec z +
        (μ₀ / (2 * Real.pi)) * (∑ ℓ : Fin N, Ivec ℓ) * Real.log (‖z‖ / dref)) =ᶠ[cocompact ℂ]
      extBoundedMASPotential N μ₀ raux Ivec := by
    have hgt : ∀ᶠ z : ℂ in cocompact ℂ, raux < ‖z‖ :=
      tendsto_norm_cocompact_atTop.eventually_gt_atTop raux
    filter_upwards [hgt] with z hz_raux
    have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt hraux hz_raux
    have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
    have hne : ∀ ℓ : Fin N, z ≠ polarToComplex raux (masAngle N ℓ) := fun ℓ heq ↦ by
      have hn : ‖z‖ = raux := by rw [heq, norm_polarToComplex_of_nonneg hraux]
      linarith
    rw [extBoundedMASPotential_traditional_add_origin hdref hz0 hne, extTradMASPotential_def]
    have hterm : ∀ ℓ : Fin N,
        Ivec ℓ * (TauCeti.planarNewtonianKernel (z - polarToComplex raux (masAngle N ℓ)) +
            (2 * Real.pi)⁻¹ * Real.log dref) =
          -(2 * Real.pi)⁻¹ *
            (Ivec ℓ * Real.log (‖z - polarToComplex raux (masAngle N ℓ)‖ / dref)) :=
      fun ℓ ↦ by
        have hn : 0 < ‖z - polarToComplex raux (masAngle N ℓ)‖ := norm_sub_pos_iff.mpr (hne ℓ)
        rw [TauCeti.planarNewtonianKernel_def, Real.log_div hn.ne' hdref.ne']
        ring
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  exact hbase.congr' hev.symm

/-- First row `B'_p = B_p + 1` of the symmetric circulant matrix for traditional fundamental
solutions (`\eqref{sys2}`). -/
noncomputable def extTradSysFirstRow (N : ℕ) (rcyl raux : ℝ) (p : Fin N) : ℝ :=
  (rcyl ^ 2 - rcyl * raux * Real.cos (masAngle N p)) /
    (rcyl ^ 2 + raux ^ 2 - 2 * rcyl * raux * Real.cos (masAngle N p))

/-- Definitional expansion of `Papers.arxiv_2404_07914.extTradSysFirstRow`. -/
theorem extTradSysFirstRow_def (N : ℕ) (rcyl raux : ℝ) (p : Fin N) :
    extTradSysFirstRow N rcyl raux p =
      (rcyl ^ 2 - rcyl * raux * Real.cos (masAngle N p)) /
        (rcyl ^ 2 + raux ^ 2 - 2 * rcyl * raux * Real.cos (masAngle N p)) := rfl

/-- Evaluation formula for `Papers.arxiv_2404_07914.extTradSysFirstRow`. -/
@[simp, grind =]
theorem extTradSysFirstRow_apply (N : ℕ) (rcyl raux : ℝ) (p : Fin N) :
    extTradSysFirstRow N rcyl raux p =
      (rcyl ^ 2 - rcyl * raux * Real.cos (masAngle N p)) /
        (rcyl ^ 2 + raux ^ 2 - 2 * rcyl * raux * Real.cos (masAngle N p)) := rfl

/-- Exact relation `B'_p = B_p + 1` between the traditional and bounded first rows. -/
theorem extTradSysFirstRow_eq_add_one (N : ℕ) (rcyl raux : ℝ) (p : Fin N) :
    extTradSysFirstRow N rcyl raux p = extBoundedSysFirstRow N rcyl raux p + 1 := by
  rw [extTradSysFirstRow_apply, extBoundedSysFirstRow_apply]; ring

/-- Evenness `B'_{-p} = B'_p` of `extTradSysFirstRow`. -/
theorem extTradSysFirstRow_neg {N : ℕ} [NeZero N] (rcyl raux : ℝ) (p : Fin N) :
    extTradSysFirstRow N rcyl raux (-p) = extTradSysFirstRow N rcyl raux p := by
  rw [extTradSysFirstRow_eq_add_one, extTradSysFirstRow_eq_add_one, extBoundedSysFirstRow_neg]

private lemma cos_sub_masAngle_eq {N : ℕ} [NeZero N] (p ℓ : Fin N) :
    Real.cos (masAngle N p - masAngle N ℓ) = Real.cos (masAngle N (ℓ - p)) := by
  rw [← Real.cos_neg (masAngle N p - masAngle N ℓ), neg_sub]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  by_cases hle : (p : ℕ) ≤ (ℓ : ℕ)
  · rw [masAngle_def, masAngle_def, masAngle_def, Fin.coe_sub_iff_le.mpr hle, Nat.cast_sub hle]
    congr 1; field_simp [hN]
  · have hlt : (ℓ : ℕ) < (p : ℕ) := lt_of_not_ge hle
    have hleN : (p : ℕ) ≤ N + (ℓ : ℕ) := by omega
    rw [masAngle_def, masAngle_def, masAngle_def, Fin.coe_sub_iff_lt.mpr hlt,
      Nat.cast_sub hleN, Nat.cast_add,
      show 2 * Real.pi * ((N : ℝ) + (ℓ : ℝ) - (p : ℝ)) / (N : ℝ) =
        2 * Real.pi * (ℓ : ℝ) / (N : ℝ) - 2 * Real.pi * (p : ℝ) / (N : ℝ) + 2 * Real.pi by
          field_simp [hN]; ring,
      Real.cos_add_two_pi]

private lemma radialDeriv_extTradMASPotential {N : ℕ} [NeZero N] {μ₀ raux rcyl dref : ℝ}
    (hraux : 0 < raux) (hrcyl : raux < rcyl) (Ivec : Fin N → ℝ) (p : Fin N) :
    fderiv ℝ (extTradMASPotential N μ₀ raux dref Ivec)
        (polarToComplex rcyl (masAngle N p))
        (Complex.exp ((masAngle N p : ℂ) * Complex.I)) =
      -(μ₀ / (2 * Real.pi * rcyl)) *
        Matrix.mulVec (Matrix.rowCirculant (extTradSysFirstRow N rcyl raux)) Ivec p := by
  have hrcyl_pos : 0 < rcyl := lt_trans hraux hrcyl
  set z : ℂ := polarToComplex rcyl (masAngle N p)
  have hzne : ∀ ℓ : Fin N, z ≠ polarToComplex raux (masAngle N ℓ) := fun ℓ heq ↦ by
    have hnorm := congrArg norm heq
    rw [norm_polarToComplex_of_nonneg hrcyl_pos.le, norm_polarToComplex_of_nonneg hraux.le] at hnorm
    linarith
  have hhas : HasFDerivAt (extTradMASPotential N μ₀ raux dref Ivec)
      (μ₀ • ∑ ℓ : Fin N, Ivec ℓ •
        ((-(2 * Real.pi)⁻¹ * (‖z - polarToComplex raux (masAngle N ℓ)‖ ^ 2)⁻¹) •
            innerSL ℝ (z - polarToComplex raux (masAngle N ℓ)))) z := by
    have hfun : (fun w : ℂ ↦ μ₀ * ∑ ℓ : Fin N, Ivec ℓ *
        (TauCeti.planarNewtonianKernel (w - polarToComplex raux (masAngle N ℓ)) +
          (2 * Real.pi)⁻¹ * Real.log dref)) = extTradMASPotential N μ₀ raux dref Ivec :=
      funext fun w ↦ (extTradMASPotential_def N μ₀ raux dref Ivec w).symm
    rw [← hfun]
    refine HasFDerivAt.const_mul (HasFDerivAt.fun_sum fun ℓ _ ↦ HasFDerivAt.const_mul ?_ _) _
    exact (TauCeti.hasFDerivAt_planarNewtonianKernel_sub (hzne ℓ)).add_const _
  rw [hhas.fderiv]
  simp only [smul_apply, sum_apply, smul_eq_mul, innerSL_apply_apply]
  change μ₀ * ∑ ℓ : Fin N, Ivec ℓ * (-(2 * Real.pi)⁻¹ *
      (‖z - polarToComplex raux (masAngle N ℓ)‖ ^ 2)⁻¹ *
      inner ℝ (z - polarToComplex raux (masAngle N ℓ))
        (Complex.exp ((masAngle N p : ℂ) * Complex.I))) =
    -(μ₀ / (2 * Real.pi * rcyl)) * ∑ ℓ : Fin N,
      Matrix.rowCirculant (extTradSysFirstRow N rcyl raux) p ℓ * Ivec ℓ
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Matrix.rowCirculant_apply, extTradSysFirstRow_apply]
  have hinnerℓ : inner ℝ (z - polarToComplex raux (masAngle N ℓ))
      (Complex.exp ((masAngle N p : ℂ) * Complex.I)) =
      rcyl - raux * Real.cos (masAngle N (ℓ - p)) := by
    dsimp only [z]
    rw [Complex.inner]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
      polarToComplex_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero, zero_mul, add_zero]
    have h1 := Real.sin_sq_add_cos_sq (masAngle N p)
    have hsub := Real.cos_sub (masAngle N p) (masAngle N ℓ)
    calc Real.cos (masAngle N p) *
          (rcyl * Real.cos (masAngle N p) - raux * Real.cos (masAngle N ℓ)) -
          Real.sin (masAngle N p) *
            -(rcyl * Real.sin (masAngle N p) - raux * Real.sin (masAngle N ℓ))
        = rcyl * (Real.sin (masAngle N p) ^ 2 + Real.cos (masAngle N p) ^ 2) -
            raux * (Real.cos (masAngle N p) * Real.cos (masAngle N ℓ) +
              Real.sin (masAngle N p) * Real.sin (masAngle N ℓ)) := by ring
      _ = rcyl - raux * Real.cos (masAngle N p - masAngle N ℓ) := by rw [h1, ← hsub]; ring
      _ = rcyl - raux * Real.cos (masAngle N (ℓ - p)) := by rw [cos_sub_masAngle_eq]
  have hnormℓ : ‖z - polarToComplex raux (masAngle N ℓ)‖ ^ 2 =
      rcyl ^ 2 + raux ^ 2 - 2 * rcyl * raux * Real.cos (masAngle N (ℓ - p)) := by
    dsimp only [z]
    rw [norm_polarToComplex_sub_polarToComplex, cos_sub_masAngle_eq, Real.sq_sqrt]
    have hsq : 0 ≤ (rcyl - raux) ^ 2 := by positivity
    have hle : 2 * rcyl * raux * Real.cos (masAngle N (ℓ - p)) ≤ 2 * rcyl * raux :=
      mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)
    nlinarith
  have hden : rcyl ^ 2 + raux ^ 2 - 2 * rcyl * raux * Real.cos (masAngle N (ℓ - p)) ≠ 0 := by
    have hsq : 0 < (rcyl - raux) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hrcyl.ne')
    have hle : 2 * rcyl * raux * Real.cos (masAngle N (ℓ - p)) ≤ 2 * rcyl * raux :=
      mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)
    nlinarith
  rw [hinnerℓ, hnormℓ]
  field_simp [hrcyl_pos.ne', hden, Real.pi_ne_zero]

/-- Collocation equivalence (`\eqref{sys2}`): for `μ₀ ≠ 0` and `0 < raux < rcyl < rfil`, the
Neumann boundary condition for `extTradMASPotential` at `(rcyl, 2π p / N)` holds if and only if
`Matrix.mulVec (Matrix.rowCirculant (extTradSysFirstRow N rcyl raux)) Ivec =
extBoundedSysRhs N I rcyl rfil` (independent of `dref`). -/
theorem extTradMASPotential_neumannCollocation_iff {N : ℕ} [NeZero N]
    {μ₀ I raux rcyl rfil dref : ℝ} (hμ : μ₀ ≠ 0) (hraux : 0 < raux) (h1 : raux < rcyl)
    (h2 : rcyl < rfil) (Ivec : Fin N → ℝ) :
    (∀ p : Fin N,
      fderiv ℝ (extTradMASPotential N μ₀ raux dref Ivec) (polarToComplex rcyl (masAngle N p))
          (Complex.exp ((masAngle N p : ℂ) * Complex.I)) =
        -fderiv ℝ (extIncidentPotential μ₀ I rfil dref) (polarToComplex rcyl (masAngle N p))
          (Complex.exp ((masAngle N p : ℂ) * Complex.I))) ↔
      Matrix.mulVec (Matrix.rowCirculant (extTradSysFirstRow N rcyl raux)) Ivec =
        extBoundedSysRhs N I rcyl rfil := by
  have hrcyl_pos : 0 < rcyl := lt_trans hraux h1
  have hrfil_pos : 0 < rfil := lt_trans hrcyl_pos h2
  have hc : -(μ₀ / (2 * Real.pi * rcyl)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero hμ (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      hrcyl_pos.ne'))
  have hrhs : ∀ p : Fin N,
      -fderiv ℝ (extIncidentPotential μ₀ I rfil dref) (polarToComplex rcyl (masAngle N p))
          (Complex.exp ((masAngle N p : ℂ) * Complex.I)) =
        -(μ₀ / (2 * Real.pi * rcyl)) * extBoundedSysRhs N I rcyl rfil p := fun p ↦ by
    have hne : polarToComplex rcyl (masAngle N p) ≠ (rfil : ℂ) :=
      polarToComplex_ne_ofReal_of_abs_ne (by
        rw [abs_of_pos hrcyl_pos, abs_of_pos hrfil_pos]; exact h2.ne) _
    rw [radialDeriv_extIncidentPotential hne, extBoundedSysRhs_apply]
    field_simp [hrcyl_pos.ne', Real.pi_ne_zero]
  simp_rw [radialDeriv_extTradMASPotential hraux h1 Ivec, hrhs, mul_right_inj' hc, funext_iff]

/-- Exact closed-form DFT `\eqref{bmprime}` of `B'_p`:
`B'^{(0)} = 1 / (1 - (raux / rcyl) ^ N)` and `B'^{(m)} = B^{(m)}` for `m.val ≠ 0`. -/
theorem circDFT_extTradSysFirstRow_eq {N : ℕ} [NeZero N] {rcyl raux : ℝ}
    (hraux : 0 ≤ raux) (hlt : raux < rcyl) (m : ZMod N) :
    circDFT N (fun p ↦ (extTradSysFirstRow N rcyl raux ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m =
      if m.val = 0 then
        ((1 / (1 - (raux / rcyl) ^ N) : ℝ) : ℂ)
      else
        (((1 / 2 : ℝ) * (((raux / rcyl) ^ (N - m.val) + (raux / rcyl) ^ m.val) /
          (1 - (raux / rcyl) ^ N)) : ℝ) : ℂ) := by
  have hrcyl : 0 < rcyl := lt_of_le_of_lt hraux hlt
  have h1b : 1 - (raux / rcyl) ^ N ≠ 0 := by
    have hr1 : raux / rcyl < 1 := (div_lt_one hrcyl).mpr hlt
    have : (raux / rcyl) ^ N < 1 :=
      pow_lt_one₀ (div_nonneg hraux hrcyl.le) hr1 (NeZero.ne N)
    linarith
  have hadd : (fun p : ZMod N ↦ (extTradSysFirstRow N rcyl raux ⟨p.val, ZMod.val_lt p⟩ : ℂ)) =
      (fun p : ZMod N ↦ (extBoundedSysFirstRow N rcyl raux ⟨p.val, ZMod.val_lt p⟩ : ℂ)) +
        fun _ : ZMod N ↦ (1 : ℂ) := by
    ext p; rw [Pi.add_apply, extTradSysFirstRow_eq_add_one, Complex.ofReal_add, Complex.ofReal_one]
  have hdft_one : circDFT N (fun _ : ZMod N ↦ (1 : ℂ)) m = if m.val = 0 then 1 else 0 := by
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [circDFT_eq_sum_range]
    have hsum_neg : ∑ p ∈ Finset.range N, (1 : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * (m.val : ℂ) * (p : ℂ) / (N : ℂ))) =
        ∑ p ∈ Finset.range N,
          Complex.exp (2 * Real.pi * Complex.I * ((-(m.val : ℤ) : ℤ) : ℂ) *
            (p : ℂ) / (N : ℂ)) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [one_mul]; congr 1; push_cast; ring
    rw [hsum_neg, sum_exp_two_pi_mul_I_div (N := N) (-(m.val : ℤ))]
    have hdvd : (N : ℤ) ∣ -(m.val : ℤ) ↔ m.val = 0 := by
      rw [dvd_neg, Int.natCast_dvd_natCast]
      exact ⟨fun h ↦ Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt m), fun h ↦ by simp [h]⟩
    by_cases hm0 : m.val = 0
    · simp only [hm0, ↓reduceIte]
      have hdvd0 : (N : ℤ) ∣ -(0 : ℤ) := by simp
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by simp) h), inv_mul_cancel₀ hN]
    · simp only [hm0, ↓reduceIte]
      have hndvd : ¬(N : ℤ) ∣ -(m.val : ℤ) := mt hdvd.mp hm0
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hndvd), mul_zero]
  rw [hadd, circDFT_apply, map_add, Pi.add_apply, mul_add]
  change circDFT N (fun p ↦ (extBoundedSysFirstRow N rcyl raux ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m +
      circDFT N (fun _ : ZMod N ↦ (1 : ℂ)) m = _
  rw [circDFT_extBoundedSysFirstRow_eq hraux hlt m, hdft_one]
  by_cases hm0 : m.val = 0
  · simp only [hm0, ↓reduceIte]
    exact_mod_cast (show (raux / rcyl) ^ N / (1 - (raux / rcyl) ^ N) + 1 =
      1 / (1 - (raux / rcyl) ^ N) by field_simp [h1b]; ring)
  · simp only [hm0, ↓reduceIte, add_zero]

/-- Strict positivity of `Re(B'^{(m)})` for `0 < raux < rcyl`. -/
theorem circDFT_extTradSysFirstRow_re_pos {N : ℕ} [NeZero N] {rcyl raux : ℝ}
    (hraux : 0 < raux) (hlt : raux < rcyl) (m : ZMod N) :
    0 < (circDFT N
      (fun p ↦ (extTradSysFirstRow N rcyl raux ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m).re := by
  have hrcyl : 0 < rcyl := lt_trans hraux hlt
  have hr_pos : 0 < raux / rcyl := div_pos hraux hrcyl
  have hr_lt : raux / rcyl < 1 := (div_lt_one hrcyl).mpr hlt
  have hden : 0 < 1 - (raux / rcyl) ^ N := sub_pos.mpr (pow_lt_one₀ hr_pos.le hr_lt (NeZero.ne N))
  rw [circDFT_extTradSysFirstRow_eq hraux.le hlt m]
  split_ifs
  · rw [Complex.ofReal_re]; exact div_pos one_pos hden
  · rw [Complex.ofReal_re]; positivity

/-- Strict positivity of every eigenvalue `circEigenvalue (extTradSysFirstRow N rcyl raux) m`
for `0 < raux < rcyl`. -/
theorem circEigenvalue_extTradSysFirstRow_pos {N : ℕ} [NeZero N] {rcyl raux : ℝ}
    (hraux : 0 < raux) (hlt : raux < rcyl) (m : Fin N) :
    0 < circEigenvalue (extTradSysFirstRow N rcyl raux) m := by
  rw [circEigenvalue_apply]
  exact mul_pos (Nat.cast_pos.mpr (NeZero.pos N))
    (circDFT_extTradSysFirstRow_re_pos hraux hlt _)

end TraditionalSetup

/-! ### Section 2: Exact Traditional MAS Currents and Relation to Bounded Currents -/

section TraditionalCurrents

/-- Exact DFT coefficient `I'^{(m)}` (`\eqref{I0-prime}` and `\eqref{Im-prime}`) of the MAS
currents with traditional fundamental solutions. -/
noncomputable def extTradCurrentDFT (N : ℕ) (I raux rcyl rfil : ℝ)
    (m : ZMod N) : ℝ :=
  if m.val = 0 then
    (I / (N : ℝ)) * ((rcyl / rfil) ^ N * (1 - (raux / rcyl) ^ N)) / (1 - (rcyl / rfil) ^ N)
  else
    extBoundedCurrentDFT N I raux rcyl rfil m

/-- Definitional expansion of `Papers.arxiv_2404_07914.extTradCurrentDFT`. -/
theorem extTradCurrentDFT_def (N : ℕ) (I raux rcyl rfil : ℝ) (m : ZMod N) :
    extTradCurrentDFT N I raux rcyl rfil m =
      if m.val = 0 then
        (I / (N : ℝ)) * ((rcyl / rfil) ^ N * (1 - (raux / rcyl) ^ N)) / (1 - (rcyl / rfil) ^ N)
      else
        extBoundedCurrentDFT N I raux rcyl rfil m := rfl

/-- Evaluation of `extTradCurrentDFT` at `m = 0` (`\eqref{I0-prime}`). -/
@[simp, grind =]
theorem extTradCurrentDFT_zero (N : ℕ) (I raux rcyl rfil : ℝ) :
    extTradCurrentDFT N I raux rcyl rfil 0 =
      (I / (N : ℝ)) * ((rcyl / rfil) ^ N * (1 - (raux / rcyl) ^ N)) / (1 - (rcyl / rfil) ^ N) := by
  simp [extTradCurrentDFT_def]

/-- Exact equality `I'^{(m)} = I^{(m)}` (`\eqref{Im-prime}`) for `m.val ≠ 0`. -/
theorem extTradCurrentDFT_of_val_ne_zero (N : ℕ) (I raux rcyl rfil : ℝ)
    {m : ZMod N} (hm : m.val ≠ 0) :
    extTradCurrentDFT N I raux rcyl rfil m = extBoundedCurrentDFT N I raux rcyl rfil m := by
  simp only [extTradCurrentDFT_def, hm, ↓reduceIte]

/-- Evenness `I'^{(-m)} = I'^{(m)}` of `extTradCurrentDFT`. -/
theorem extTradCurrentDFT_neg {N : ℕ} [NeZero N] (I raux rcyl rfil : ℝ) (m : ZMod N) :
    extTradCurrentDFT N I raux rcyl rfil (-m) = extTradCurrentDFT N I raux rcyl rfil m := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hm_val_ne : m.val ≠ 0 := fun h ↦ hm0 ((ZMod.val_eq_zero m).mp h)
    have hneg_ne : -m ≠ 0 := neg_ne_zero.mpr hm0
    have hneg_val_ne : (-m).val ≠ 0 := fun h ↦ hneg_ne ((ZMod.val_eq_zero (-m)).mp h)
    rw [extTradCurrentDFT_of_val_ne_zero N I raux rcyl rfil hneg_val_ne,
      extTradCurrentDFT_of_val_ne_zero N I raux rcyl rfil hm_val_ne, extBoundedCurrentDFT_neg]

private lemma ofReal_extTradCurrentDFT_eq_ratio {N : ℕ} [NeZero N] (I : ℝ) {raux rcyl rfil : ℝ}
    (hraux : 0 < raux) (h1 : raux < rcyl) (h2 : rcyl < rfil) (m : ZMod N) :
    (extTradCurrentDFT N I raux rcyl rfil m : ℂ) =
      circDFT N (fun p ↦ (extBoundedSysRhs N I rcyl rfil ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m /
        ((N : ℂ) *
          circDFT N
            (fun p ↦ (extTradSysFirstRow N rcyl raux ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m) := by
  have hrcyl : 0 < rcyl := lt_trans hraux h1
  have hrfil : 0 < rfil := lt_trans hrcyl h2
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hb_pos : 0 < raux / rcyl := div_pos hraux hrcyl
  have hb_lt : raux / rcyl < 1 := (div_lt_one hrcyl).mpr h1
  have ha_lt : rcyl / rfil < 1 := (div_lt_one hrfil).mpr h2
  have ha_nn : 0 ≤ rcyl / rfil := div_nonneg hrcyl.le hrfil.le
  have h1b : 1 - (raux / rcyl) ^ N ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hb_pos.le hb_lt (NeZero.ne N))).ne'
  have h1a : 1 - (rcyl / rfil) ^ N ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ ha_nn ha_lt (NeZero.ne N))).ne'
  rw [circDFT_extBoundedSysRhs_eq I hrcyl h2 m, circDFT_extTradSysFirstRow_eq hraux.le h1 m]
  by_cases hm0 : m.val = 0
  · simp only [hm0, ↓reduceIte, extTradCurrentDFT_def]
    exact_mod_cast (by field_simp [hN_ne, h1a, h1b])
  · simp only [hm0, ↓reduceIte, extTradCurrentDFT_of_val_ne_zero N I raux rcyl rfil hm0,
      extBoundedCurrentDFT_of_val_ne_zero I raux rcyl rfil hm0]
    have hsum_pos : (raux / rcyl) ^ (N - m.val) + (raux / rcyl) ^ m.val ≠ 0 := by positivity
    exact_mod_cast (by field_simp [hN_ne, hsum_pos, h1a, h1b])

/-- Exact MAS currents `I'_ℓ` solving the traditional-fundamental-solution collocation system
`\eqref{sys2}`. -/
noncomputable def extTradCurrent (N : ℕ) [NeZero N] (I raux rcyl rfil : ℝ)
    (ℓ : Fin N) : ℝ :=
  (circIDFT N (fun m ↦ (extTradCurrentDFT N I raux rcyl rfil m : ℂ)) (finToZMod N ℓ)).re

/-- Definitional expansion of `Papers.arxiv_2404_07914.extTradCurrent`. -/
theorem extTradCurrent_def (N : ℕ) [NeZero N] (I raux rcyl rfil : ℝ) (ℓ : Fin N) :
    extTradCurrent N I raux rcyl rfil ℓ =
      (circIDFT N (fun m ↦ (extTradCurrentDFT N I raux rcyl rfil m : ℂ))
        (finToZMod N ℓ)).re := rfl

/-- Complex inverse-DFT representation of `extTradCurrent`. -/
theorem extTradCurrent_eq_circIDFT (N : ℕ) [NeZero N] (I raux rcyl rfil : ℝ) (ℓ : Fin N) :
    (extTradCurrent N I raux rcyl rfil ℓ : ℂ) =
      circIDFT N (fun m ↦ (extTradCurrentDFT N I raux rcyl rfil m : ℂ)) (finToZMod N ℓ) := by
  have him : (circIDFT N (fun m ↦ (extTradCurrentDFT N I raux rcyl rfil m : ℂ))
      (finToZMod N ℓ)).im = 0 := by
    refine circIDFT_im_eq_zero_of_conj_neg (fun m ↦ ?_) (finToZMod N ℓ)
    rw [Complex.star_def, Complex.conj_ofReal, extTradCurrentDFT_neg]
  exact Complex.ext rfl him.symm

/-- DFT inversion identity: the `circDFT` of `extTradCurrent` equals `extTradCurrentDFT`. -/
theorem circDFT_extTradCurrent (N : ℕ) [NeZero N] (I raux rcyl rfil : ℝ) (m : ZMod N) :
    circDFT N (fun p ↦ (extTradCurrent N I raux rcyl rfil ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m =
      (extTradCurrentDFT N I raux rcyl rfil m : ℂ) := by
  have hfun : (fun p : ZMod N ↦
      (extTradCurrent N I raux rcyl rfil ⟨p.val, ZMod.val_lt p⟩ : ℂ)) =
      circIDFT N (fun k ↦ (extTradCurrentDFT N I raux rcyl rfil k : ℂ)) := by
    ext p; rw [extTradCurrent_eq_circIDFT, finToZMod_mk_val]
  rw [hfun, circDFT_circIDFT]

/-- Unique solvability of the traditional-fundamental-solution circulant system `\eqref{sys2}` for
`0 < raux < rcyl < rfil`. -/
theorem extTradSys_eq_iff {N : ℕ} [NeZero N] {I raux rcyl rfil : ℝ}
    (hraux : 0 < raux) (h1 : raux < rcyl) (h2 : rcyl < rfil) (Ivec : Fin N → ℝ) :
    Matrix.mulVec (Matrix.rowCirculant (extTradSysFirstRow N rcyl raux)) Ivec =
        extBoundedSysRhs N I rcyl rfil ↔
      Ivec = extTradCurrent N I raux rcyl rfil := by
  have hB_ne : ∀ m : ZMod N,
      circDFT N (fun p ↦ (extTradSysFirstRow N rcyl raux ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m ≠ 0 :=
    fun m h0 ↦ (circDFT_extTradSysFirstRow_re_pos hraux h1 m).ne'
      (by rw [h0, Complex.zero_re])
  rw [rowCirculant_mulVec_eq_iff_circDFT_real (extTradSysFirstRow_neg rcyl raux) hB_ne]
  have hsol : (fun ℓ : Fin N ↦ (circIDFT N (fun m ↦
      circDFT N (fun p ↦ (extBoundedSysRhs N I rcyl rfil ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m /
        ((N : ℂ) * circDFT N
          (fun p ↦ (extTradSysFirstRow N rcyl raux ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m))
      (finToZMod N ℓ)).re) = extTradCurrent N I raux rcyl rfil := by
    ext ℓ; rw [extTradCurrent_def]; congr 2; funext m
    exact (ofReal_extTradCurrentDFT_eq_ratio I hraux h1 h2 m).symm
  rw [hsol]

/-- Real cosine-sum formula for `extTradCurrent` when `N` is odd. -/
theorem extTradCurrent_eq_cosine_sum_of_odd {N : ℕ} [NeZero N] (hN : Odd N)
    (I raux rcyl rfil : ℝ) (ℓ : Fin N) :
    extTradCurrent N I raux rcyl rfil ℓ =
      extTradCurrentDFT N I raux rcyl rfil 0 +
        2 * ∑ m ∈ Finset.Icc 1 ((N - 1) / 2),
          extTradCurrentDFT N I raux rcyl rfil (m : ZMod N) *
            Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ)) := by
  rw [extTradCurrent_def,
    circIDFT_ofReal_re_eq_cosine_sum_of_odd hN (extTradCurrentDFT_neg I raux rcyl rfil),
    val_finToZMod]

/-- Exact shift identity `I'_ℓ = I_ℓ + (I'^{(0)} - I^{(0)})` linking the traditional and bounded
MAS currents. -/
theorem extTradCurrent_eq_extBoundedCurrent_add {N : ℕ} [NeZero N]
    (I raux rcyl rfil : ℝ) (ℓ : Fin N) :
    extTradCurrent N I raux rcyl rfil ℓ =
      extBoundedCurrent N I raux rcyl rfil ℓ +
        (extTradCurrentDFT N I raux rcyl rfil 0 -
          extBoundedCurrentDFT N I raux rcyl rfil 0) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, Complex.ofReal_sub, extTradCurrent_eq_circIDFT,
    extBoundedCurrent_eq_circIDFT]
  have hdiff : (fun m : ZMod N ↦ (extTradCurrentDFT N I raux rcyl rfil m : ℂ)) =
      (fun m : ZMod N ↦ (extBoundedCurrentDFT N I raux rcyl rfil m : ℂ)) +
        (fun m : ZMod N ↦ if m = 0 then
          ((extTradCurrentDFT N I raux rcyl rfil 0 -
            extBoundedCurrentDFT N I raux rcyl rfil 0 : ℝ) : ℂ) else 0) := by
    ext m
    by_cases hm : m = 0
    · subst hm; simp
    · have hm_val : m.val ≠ 0 := fun h ↦ hm ((ZMod.val_eq_zero m).mp h)
      simp [hm, extTradCurrentDFT_of_val_ne_zero N I raux rcyl rfil hm_val]
  rw [hdiff, circIDFT_apply, map_add, Pi.add_apply, mul_add]
  change circIDFT N (fun m ↦ (extBoundedCurrentDFT N I raux rcyl rfil m : ℂ)) (finToZMod N ℓ) +
      circIDFT N (fun m ↦ if m = 0 then
        ((extTradCurrentDFT N I raux rcyl rfil 0 -
          extBoundedCurrentDFT N I raux rcyl rfil 0 : ℝ) : ℂ) else 0) (finToZMod N ℓ) = _
  congr 1
  rw [circIDFT_eq_sum_range]
  have hzero : ∑ m ∈ Finset.range N, (if (m : ZMod N) = 0 then
        ((extTradCurrentDFT N I raux rcyl rfil 0 -
          extBoundedCurrentDFT N I raux rcyl rfil 0 : ℝ) : ℂ) else 0) *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
        ((finToZMod N ℓ).val : ℂ) / (N : ℂ)) =
      ((extTradCurrentDFT N I raux rcyl rfil 0 -
        extBoundedCurrentDFT N I raux rcyl rfil 0 : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single 0]
    · have h0z : ((0 : ℕ) : ZMod N) = 0 := Nat.cast_zero
      simp [h0z]
    · intro m hm hne
      have hm_lt : m < N := Finset.mem_range.mp hm
      have hm0 : ((m : ℕ) : ZMod N) ≠ 0 := fun h ↦ hne (by
        simpa [ZMod.val_natCast_of_lt hm_lt] using congrArg ZMod.val h)
      simp [hm0]
    · intro h0
      exact absurd (Finset.mem_range.mpr (NeZero.pos N)) h0
  rw [hzero, Complex.ofReal_sub]

/-- Total traditional MAS current equals `N * I'^{(0)}`. -/
theorem sum_extTradCurrent (N : ℕ) [NeZero N] (I raux rcyl rfil : ℝ) :
    ∑ ℓ : Fin N, extTradCurrent N I raux rcyl rfil ℓ =
      (N : ℝ) * extTradCurrentDFT N I raux rcyl rfil 0 := by
  apply Complex.ofReal_injective
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hc := circDFT_extTradCurrent (N := N) I raux rcyl rfil 0
  rw [circDFT_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hc
  have hmul := congrArg (fun z : ℂ ↦ (N : ℂ) * z) hc
  rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul] at hmul
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, ← hmul]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hℓ_cast : ((ℓ : ℕ) : ZMod N).val = ℓ.val := ZMod.val_natCast_of_lt ℓ.isLt
  have hfin : (⟨((ℓ : ℕ) : ZMod N).val, ZMod.val_lt ((ℓ : ℕ) : ZMod N)⟩ : Fin N) = ℓ :=
    Fin.ext hℓ_cast
  have hzero : ZMod.val (0 : ZMod N) = 0 := ZMod.val_zero
  rw [hfin, hzero]
  simp

end TraditionalCurrents

end Papers.arxiv_2404_07914
