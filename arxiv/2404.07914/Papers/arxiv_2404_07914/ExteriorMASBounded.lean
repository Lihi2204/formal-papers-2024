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

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Papers.arxiv_2404_07914.CirculantDFT
public import Papers.arxiv_2404_07914.ExteriorProblem

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2404_07914.PoissonIntegrals

/-!
# Exterior Circular MAS with Bounded Fundamental Solutions (`arXiv:2404.07914`)

This module formalizes Sections 4.1, 4.2 (Case 3), 4.4, 6 (`N = 81` parameters), and Appendix B
of Georgios D. Kolezas, George Fikioris, and John A. Roumeliotis, *Convergence, divergence, and
inherent oscillations in MFS solutions of two-dimensional Laplace-Neumann problems*
(`arXiv:2404.07914v1`). Large-`N` current asymptotics (Cases 1–2) and potential convergence
appear in `Papers.arxiv_2404_07914.ExteriorMASBoundedAsymptotics`.

## Main declarations

* **Bounded-fundamental-solution MAS potential (`\eqref{Asc1}`–`\eqref{Asc2}`)**:
  `Papers.arxiv_2404_07914.masAngle`, `Papers.arxiv_2404_07914.extBoundedMASPotential`,
  `Papers.arxiv_2404_07914.extBoundedMASPotential_polar`,
  `Papers.arxiv_2404_07914.extBoundedMASPotential_traditional_add_origin`,
  `Papers.arxiv_2404_07914.harmonicOnNhd_extBoundedMASPotential`,
  `Papers.arxiv_2404_07914.tendsto_extBoundedMASPotential_cocompact`.
* **Collocation circulant system (`\eqref{sys1}`, `\eqref{Bl}`, `\eqref{Dp}`)**:
  `Papers.arxiv_2404_07914.extBoundedSysFirstRow`, `Papers.arxiv_2404_07914.extBoundedSysRhs`,
  `Papers.arxiv_2404_07914.extBoundedSysFirstRow_neg`,
  `Papers.arxiv_2404_07914.extBoundedSysRhs_neg`,
  `Papers.arxiv_2404_07914.extBoundedMASPotential_neumannCollocation_iff`.
* **Appendix B DFT evaluation and exact MAS currents (`\eqref{Bm1}`–`\eqref{Iell-cosines}`)**:
  `Papers.arxiv_2404_07914.sum_bilateral_zmod_geom`,
  `Papers.arxiv_2404_07914.hasSum_circDFT_extBoundedSysFirstRow`,
  `Papers.arxiv_2404_07914.circDFT_extBoundedSysFirstRow_eq`,
  `Papers.arxiv_2404_07914.hasSum_circDFT_extBoundedSysRhs`,
  `Papers.arxiv_2404_07914.circDFT_extBoundedSysRhs_eq`,
  `Papers.arxiv_2404_07914.extBoundedCurrentDFT`, `Papers.arxiv_2404_07914.extBoundedCurrent`,
  `Papers.arxiv_2404_07914.extBoundedSys_eq_iff`,
  `Papers.arxiv_2404_07914.extBoundedCurrent_eq_cosine_sum_of_odd`.
* **Critical radius exact identity, condition number (`\eqref{condition-number-kappa}`),
  and Section 6 witness**:
  `Papers.arxiv_2404_07914.extBoundedCurrent_critical`,
  `Papers.arxiv_2404_07914.extBoundedMASPotential_critical`,
  `Papers.arxiv_2404_07914.l2CondNumber_extBoundedSys_eq`,
  `Papers.arxiv_2404_07914.tendsto_l2CondNumber_extBoundedSys`,
  `Papers.arxiv_2404_07914.extBoundedMAS_sectionSix_witness`.

## Source correspondence

`ex_article.tex`:
* Section 4.1 (`\eqref{Asc1}`–`\eqref{Iell-cosines}`) and Appendix B (`\eqref{Im1}`–`\eqref{Bm1}`):
  `extBoundedMASPotential`, `extBoundedSysFirstRow`, `extBoundedSysRhs`,
  `extBoundedMASPotential_neumannCollocation_iff`, `circDFT_extBoundedSysFirstRow_eq`,
  `circDFT_extBoundedSysRhs_eq`, `extBoundedCurrentDFT`, `extBoundedCurrent`,
  `extBoundedSys_eq_iff`, `extBoundedCurrent_eq_cosine_sum_of_odd`.
* Section 4.2 Case 3 (`raux = rcri`, `\eqref{obtain-exact-solution}`):
  `extBoundedCurrent_critical`, `extBoundedMASPotential_critical`.
* Section 4.4 (`\eqref{condition-number-kappa}`) and Section 6 (`N = 81` parameters):
  `l2CondNumber_extBoundedSys_eq`, `tendsto_l2CondNumber_extBoundedSys`,
  `extBoundedMAS_sectionSix_witness`.

## Formalization Notes

* None in the declarations of this module (see `CirculantDFT.lean` for the `N`-scaling note in
  Section 4.4 and `ExteriorMASBoundedAsymptotics.lean` for the Section 4.2 oscillatory note).
-/

@[expose] public section

namespace Papers.arxiv_2404_07914

open scoped BigOperators Real Topology

open Complex Filter InnerProductSpace

/-! ### Section 1: Bounded-Fundamental-Solution MAS Potential (`\eqref{Asc1}`–`\eqref{Asc2}`) -/

section BoundedPotential

/-- Auxiliary source angle `2π ℓ / N` for `ℓ : Fin N`. -/
noncomputable def masAngle (N : ℕ) (ℓ : Fin N) : ℝ :=
  2 * Real.pi * (ℓ : ℝ) / (N : ℝ)

/-- Definitional expansion of `Papers.arxiv_2404_07914.masAngle`. -/
theorem masAngle_def (N : ℕ) (ℓ : Fin N) :
    masAngle N ℓ = 2 * Real.pi * (ℓ : ℝ) / (N : ℝ) := rfl

/-- Evaluation formula for `Papers.arxiv_2404_07914.masAngle`. -/
@[simp, grind =]
theorem masAngle_apply (N : ℕ) (ℓ : Fin N) :
    masAngle N ℓ = 2 * Real.pi * (ℓ : ℝ) / (N : ℝ) := rfl

/-- MAS scattered vector potential `A_{z,N}^{sc}` with bounded fundamental solutions
`\eqref{Asc1}`: `μ₀ * ∑ ℓ, Ivec ℓ * (G(z - z_ℓ) - G(z))`, where `G = TauCeti.planarNewtonianKernel`
and `z_ℓ = polarToComplex raux (2π ℓ / N)`. -/
noncomputable def extBoundedMASPotential (N : ℕ) (μ₀ raux : ℝ) (Ivec : Fin N → ℝ)
    (z : ℂ) : ℝ :=
  μ₀ * ∑ ℓ : Fin N, Ivec ℓ *
    (TauCeti.planarNewtonianKernel (z - polarToComplex raux (masAngle N ℓ)) -
      TauCeti.planarNewtonianKernel z)

/-- Definitional expansion of `Papers.arxiv_2404_07914.extBoundedMASPotential`. -/
theorem extBoundedMASPotential_def (N : ℕ) (μ₀ raux : ℝ) (Ivec : Fin N → ℝ) (z : ℂ) :
    extBoundedMASPotential N μ₀ raux Ivec z =
      μ₀ * ∑ ℓ : Fin N, Ivec ℓ *
        (TauCeti.planarNewtonianKernel (z - polarToComplex raux (masAngle N ℓ)) -
          TauCeti.planarNewtonianKernel z) := rfl

/-- Evaluation formula for `Papers.arxiv_2404_07914.extBoundedMASPotential`. -/
@[simp, grind =]
theorem extBoundedMASPotential_apply (N : ℕ) (μ₀ raux : ℝ) (Ivec : Fin N → ℝ) (z : ℂ) :
    extBoundedMASPotential N μ₀ raux Ivec z =
      μ₀ * ∑ ℓ : Fin N, Ivec ℓ *
        (TauCeti.planarNewtonianKernel (z - polarToComplex raux (masAngle N ℓ)) -
          TauCeti.planarNewtonianKernel z) := rfl

/-- Polar representation `\eqref{Asc1}`–`\eqref{Rl}` of `extBoundedMASPotential` for `0 < ρ`
and `polarToComplex ρ φ` distinct from all auxiliary source positions. -/
theorem extBoundedMASPotential_polar {N : ℕ} {μ₀ raux ρ φ : ℝ} {Ivec : Fin N → ℝ}
    (hρ : 0 < ρ) (hne : ∀ ℓ : Fin N, polarToComplex ρ φ ≠ polarToComplex raux (masAngle N ℓ)) :
    extBoundedMASPotential N μ₀ raux Ivec (polarToComplex ρ φ) =
      -(μ₀ / (2 * Real.pi)) * ∑ ℓ : Fin N, Ivec ℓ *
        Real.log (Real.sqrt (ρ ^ 2 + raux ^ 2 - 2 * ρ * raux * Real.cos (φ - masAngle N ℓ)) /
          ρ) := by
  rw [extBoundedMASPotential_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hdist_pos : 0 < ‖polarToComplex ρ φ - polarToComplex raux (masAngle N ℓ)‖ :=
    norm_sub_pos_iff.mpr (hne ℓ)
  rw [norm_polarToComplex_sub_polarToComplex] at hdist_pos
  rw [TauCeti.planarNewtonianKernel_def, TauCeti.planarNewtonianKernel_def,
    norm_polarToComplex_sub_polarToComplex, norm_polarToComplex_of_nonneg hρ.le,
    Real.log_div hdist_pos.ne' hρ.ne']
  ring

/-- Traditional-plus-origin decomposition `\eqref{Asc2}`: `extBoundedMASPotential` equals the
traditional MAS superposition with reference distance `dref` plus an auxiliary current
`I_N = -∑ ℓ, Ivec ℓ` at the origin `z = 0` (so the total current vanishes). -/
theorem extBoundedMASPotential_traditional_add_origin {N : ℕ} {μ₀ raux dref : ℝ}
    {Ivec : Fin N → ℝ} {z : ℂ} (hdref : 0 < dref) (hz0 : z ≠ 0)
    (hne : ∀ ℓ : Fin N, z ≠ polarToComplex raux (masAngle N ℓ)) :
    extBoundedMASPotential N μ₀ raux Ivec z =
      -(μ₀ / (2 * Real.pi)) * ∑ ℓ : Fin N, Ivec ℓ *
          Real.log (‖z - polarToComplex raux (masAngle N ℓ)‖ / dref) +
        (μ₀ / (2 * Real.pi)) * (∑ ℓ : Fin N, Ivec ℓ) * Real.log (‖z‖ / dref) := by
  have hnormz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hterm : ∀ ℓ : Fin N,
      Ivec ℓ * (TauCeti.planarNewtonianKernel (z - polarToComplex raux (masAngle N ℓ)) -
          TauCeti.planarNewtonianKernel z) =
        -(2 * Real.pi)⁻¹ * (Ivec ℓ * Real.log (‖z - polarToComplex raux (masAngle N ℓ)‖ / dref)) +
          (2 * Real.pi)⁻¹ * (Ivec ℓ * Real.log (‖z‖ / dref)) := fun ℓ ↦ by
    have hnormℓ : 0 < ‖z - polarToComplex raux (masAngle N ℓ)‖ := norm_sub_pos_iff.mpr (hne ℓ)
    rw [TauCeti.planarNewtonianKernel_def, TauCeti.planarNewtonianKernel_def,
      Real.log_div hnormℓ.ne' hdref.ne', Real.log_div hnormz.ne' hdref.ne']
    ring
  rw [extBoundedMASPotential_def]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

private lemma harmonicOnNhd_finset_sum {ι E F : Type*} [NormedAddCommGroup E]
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

/-- For `0 ≤ raux`, `extBoundedMASPotential` is harmonic on the exterior region
`{z : ℂ | raux < ‖z‖}` for every finite `N`. -/
theorem harmonicOnNhd_extBoundedMASPotential (N : ℕ) (μ₀ : ℝ) {raux : ℝ} (hraux : 0 ≤ raux)
    (Ivec : Fin N → ℝ) :
    HarmonicOnNhd (extBoundedMASPotential N μ₀ raux Ivec) {z : ℂ | raux < ‖z‖} := by
  have hterm : ∀ ℓ ∈ (Finset.univ : Finset (Fin N)),
      HarmonicOnNhd (fun w : ℂ ↦ Ivec ℓ *
          (TauCeti.planarNewtonianKernel (w - polarToComplex raux (masAngle N ℓ)) -
            TauCeti.planarNewtonianKernel w)) {z : ℂ | raux < ‖z‖} := fun ℓ _ z hz ↦ by
    have hz_gt : raux < ‖z‖ := hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt hraux hz_gt)
    have hzne : z ≠ polarToComplex raux (masAngle N ℓ) := fun heq ↦ by
      have hn : ‖z‖ = raux := by rw [heq, norm_polarToComplex_of_nonneg hraux]
      linarith
    exact ((TauCeti.harmonicAt_planarNewtonianKernel_sub hzne).sub
      (TauCeti.harmonicAt_planarNewtonianKernel hz0)).const_smul
  have hsum := (harmonicOnNhd_finset_sum Finset.univ _ hterm).const_smul (c := μ₀)
  have hfun : (μ₀ • fun w : ℂ ↦ ∑ ℓ : Fin N, Ivec ℓ *
      (TauCeti.planarNewtonianKernel (w - polarToComplex raux (masAngle N ℓ)) -
        TauCeti.planarNewtonianKernel w)) = extBoundedMASPotential N μ₀ raux Ivec := by
    ext z; simp
  rwa [hfun] at hsum

private lemma tendsto_finset_sum' {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (t : Finset ι) (f : ι → α → M) (a : ι → M)
    (hf : ∀ i ∈ t, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ t, f i x) l (𝓝 (∑ i ∈ t, a i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i t hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i t)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Decay at infinity (`A_{z,N}^{sc}(z) → 0` as `z → ∞`) for every finite `N`. -/
theorem tendsto_extBoundedMASPotential_cocompact (N : ℕ) (μ₀ raux : ℝ) (Ivec : Fin N → ℝ) :
    Tendsto (extBoundedMASPotential N μ₀ raux Ivec) (cocompact ℂ) (𝓝 0) := by
  have hsum : Tendsto (fun z : ℂ ↦ ∑ ℓ : Fin N, Ivec ℓ *
      (TauCeti.planarNewtonianKernel (z - polarToComplex raux (masAngle N ℓ)) -
        TauCeti.planarNewtonianKernel z)) (cocompact ℂ) (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _ℓ : Fin N, (0 : ℝ) by simp]
    exact tendsto_finset_sum' Finset.univ _ _ fun ℓ _ ↦ by
      simpa only [mul_zero] using
        (TauCeti.tendsto_planarNewtonianKernel_sub_sub_cocompact
          (polarToComplex raux (masAngle N ℓ))).const_mul (Ivec ℓ)
  have hfun : extBoundedMASPotential N μ₀ raux Ivec =
      fun z : ℂ ↦ μ₀ * ∑ ℓ : Fin N, Ivec ℓ *
        (TauCeti.planarNewtonianKernel (z - polarToComplex raux (masAngle N ℓ)) -
          TauCeti.planarNewtonianKernel z) :=
    funext fun z ↦ extBoundedMASPotential_def N μ₀ raux Ivec z
  rw [hfun, show (0 : ℝ) = μ₀ * 0 by ring]
  exact hsum.const_mul μ₀

end BoundedPotential

/-! ### Section 2: Collocation System (`\eqref{sys1}`–`\eqref{Dp}`) and Appendix B DFT -/

section CollocationAndDFT

/-- First row `B_p` (`\eqref{Bl}`) of the symmetric circulant matrix for bounded fundamental
solutions. -/
noncomputable def extBoundedSysFirstRow (N : ℕ) (rcyl raux : ℝ) (p : Fin N) : ℝ :=
  (rcyl ^ 2 - rcyl * raux * Real.cos (masAngle N p)) /
    (rcyl ^ 2 + raux ^ 2 - 2 * rcyl * raux * Real.cos (masAngle N p)) - 1

/-- Definitional expansion of `Papers.arxiv_2404_07914.extBoundedSysFirstRow`. -/
theorem extBoundedSysFirstRow_def (N : ℕ) (rcyl raux : ℝ) (p : Fin N) :
    extBoundedSysFirstRow N rcyl raux p =
      (rcyl ^ 2 - rcyl * raux * Real.cos (masAngle N p)) /
        (rcyl ^ 2 + raux ^ 2 - 2 * rcyl * raux * Real.cos (masAngle N p)) - 1 := rfl

/-- Evaluation formula for `Papers.arxiv_2404_07914.extBoundedSysFirstRow`. -/
@[simp, grind =]
theorem extBoundedSysFirstRow_apply (N : ℕ) (rcyl raux : ℝ) (p : Fin N) :
    extBoundedSysFirstRow N rcyl raux p =
      (rcyl ^ 2 - rcyl * raux * Real.cos (masAngle N p)) /
        (rcyl ^ 2 + raux ^ 2 - 2 * rcyl * raux * Real.cos (masAngle N p)) - 1 := rfl

/-- Right-hand side vector `D_p` (`\eqref{Dp}`) of the exterior circular MAS collocation system. -/
noncomputable def extBoundedSysRhs (N : ℕ) (I rcyl rfil : ℝ) (p : Fin N) : ℝ :=
  -I * ((rcyl ^ 2 - rcyl * rfil * Real.cos (masAngle N p)) /
    (rcyl ^ 2 + rfil ^ 2 - 2 * rcyl * rfil * Real.cos (masAngle N p)))

/-- Definitional expansion of `Papers.arxiv_2404_07914.extBoundedSysRhs`. -/
theorem extBoundedSysRhs_def (N : ℕ) (I rcyl rfil : ℝ) (p : Fin N) :
    extBoundedSysRhs N I rcyl rfil p =
      -I * ((rcyl ^ 2 - rcyl * rfil * Real.cos (masAngle N p)) /
        (rcyl ^ 2 + rfil ^ 2 - 2 * rcyl * rfil * Real.cos (masAngle N p))) := rfl

/-- Evaluation formula for `Papers.arxiv_2404_07914.extBoundedSysRhs`. -/
@[simp, grind =]
theorem extBoundedSysRhs_apply (N : ℕ) (I rcyl rfil : ℝ) (p : Fin N) :
    extBoundedSysRhs N I rcyl rfil p =
      -I * ((rcyl ^ 2 - rcyl * rfil * Real.cos (masAngle N p)) /
        (rcyl ^ 2 + rfil ^ 2 - 2 * rcyl * rfil * Real.cos (masAngle N p))) := rfl

private lemma cos_masAngle_neg {N : ℕ} [NeZero N] (p : Fin N) :
    Real.cos (masAngle N (-p)) = Real.cos (masAngle N p) := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  · have hlt : (p : ℕ) < N := p.isLt
    have hp_pos : 0 < (p : ℕ) := Nat.pos_of_ne_zero fun h ↦ hp0 (Fin.ext h)
    have hval : ((-p : Fin N) : ℕ) = N - (p : ℕ) := by
      rw [Fin.val_neg' p, Nat.mod_eq_of_lt (by omega)]
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [masAngle_def, masAngle_def, hval, Nat.cast_sub hlt.le,
      show 2 * Real.pi * ((N : ℝ) - (p : ℝ)) / (N : ℝ) =
        2 * Real.pi - 2 * Real.pi * (p : ℝ) / (N : ℝ) by field_simp [hN],
      Real.cos_two_pi_sub]

/-- Evenness `B_{-p} = B_p` of the bounded-fundamental-solution circulant first row. -/
theorem extBoundedSysFirstRow_neg {N : ℕ} [NeZero N] (rcyl raux : ℝ) (p : Fin N) :
    extBoundedSysFirstRow N rcyl raux (-p) = extBoundedSysFirstRow N rcyl raux p := by
  simp only [extBoundedSysFirstRow_apply, cos_masAngle_neg]

/-- Evenness `D_{-p} = D_p` of the exterior circular collocation right-hand side. -/
theorem extBoundedSysRhs_neg {N : ℕ} [NeZero N] (I rcyl rfil : ℝ) (p : Fin N) :
    extBoundedSysRhs N I rcyl rfil (-p) = extBoundedSysRhs N I rcyl rfil p := by
  simp only [extBoundedSysRhs_apply, cos_masAngle_neg]

private lemma inner_polarToComplex_sub_polarToComplex_exp (ρ₁ φ₁ ρ₂ φ₂ : ℝ) :
    inner ℝ (polarToComplex ρ₁ φ₁ - polarToComplex ρ₂ φ₂)
        (Complex.exp ((φ₁ : ℂ) * Complex.I)) =
      ρ₁ - ρ₂ * Real.cos (φ₁ - φ₂) := by
  rw [Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
    polarToComplex_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero, zero_mul, add_zero]
  have h1 := Real.sin_sq_add_cos_sq φ₁
  have hsub := Real.cos_sub φ₁ φ₂
  calc Real.cos φ₁ * (ρ₁ * Real.cos φ₁ - ρ₂ * Real.cos φ₂) -
        Real.sin φ₁ * -(ρ₁ * Real.sin φ₁ - ρ₂ * Real.sin φ₂)
      = ρ₁ * (Real.sin φ₁ ^ 2 + Real.cos φ₁ ^ 2) -
          ρ₂ * (Real.cos φ₁ * Real.cos φ₂ + Real.sin φ₁ * Real.sin φ₂) := by ring
    _ = ρ₁ - ρ₂ * Real.cos (φ₁ - φ₂) := by rw [h1, ← hsub]; ring

private lemma norm_sq_polarToComplex_sub_polarToComplex (ρ₁ φ₁ ρ₂ φ₂ : ℝ) :
    ‖polarToComplex ρ₁ φ₁ - polarToComplex ρ₂ φ₂‖ ^ 2 =
      ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos (φ₁ - φ₂) := by
  rw [norm_polarToComplex_sub_polarToComplex, Real.sq_sqrt]
  have h1 := Real.sin_sq_add_cos_sq φ₁
  have h2 := Real.sin_sq_add_cos_sq φ₂
  have hsub := Real.cos_sub φ₁ φ₂
  have hnn : 0 ≤ (ρ₁ * Real.cos φ₁ - ρ₂ * Real.cos φ₂) ^ 2 +
      (ρ₁ * Real.sin φ₁ - ρ₂ * Real.sin φ₂) ^ 2 := by positivity
  have halg : (ρ₁ * Real.cos φ₁ - ρ₂ * Real.cos φ₂) ^ 2 +
      (ρ₁ * Real.sin φ₁ - ρ₂ * Real.sin φ₂) ^ 2 =
      ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos (φ₁ - φ₂) := by
    calc (ρ₁ * Real.cos φ₁ - ρ₂ * Real.cos φ₂) ^ 2 +
          (ρ₁ * Real.sin φ₁ - ρ₂ * Real.sin φ₂) ^ 2
        = ρ₁ ^ 2 * (Real.sin φ₁ ^ 2 + Real.cos φ₁ ^ 2) +
          ρ₂ ^ 2 * (Real.sin φ₂ ^ 2 + Real.cos φ₂ ^ 2) -
          2 * ρ₁ * ρ₂ * (Real.cos φ₁ * Real.cos φ₂ + Real.sin φ₁ * Real.sin φ₂) := by ring
      _ = ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos (φ₁ - φ₂) := by rw [h1, h2, ← hsub]; ring
  linarith

private lemma cos_masAngle_sub_eq {N : ℕ} [NeZero N] (ℓ p : Fin N) :
    Real.cos (masAngle N p - masAngle N ℓ) = Real.cos (masAngle N (ℓ - p)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [← Real.cos_neg (masAngle N p - masAngle N ℓ), neg_sub, masAngle_def, masAngle_def]
  by_cases hle : (p : ℕ) ≤ (ℓ : ℕ)
  · have hval : ((ℓ - p : Fin N) : ℕ) = (ℓ : ℕ) - (p : ℕ) := Fin.coe_sub_iff_le.mpr hle
    rw [masAngle_def, hval, Nat.cast_sub hle]; congr 1; field_simp [hN]
  · have hlt : (ℓ : ℕ) < (p : ℕ) := lt_of_not_ge hle
    have hval : ((ℓ - p : Fin N) : ℕ) = N + (ℓ : ℕ) - (p : ℕ) := Fin.coe_sub_iff_lt.mpr hlt
    have hleN : (p : ℕ) ≤ N + (ℓ : ℕ) := by omega
    rw [masAngle_def, hval, Nat.cast_sub hleN, Nat.cast_add,
      show 2 * Real.pi * ((N : ℝ) + (ℓ : ℝ) - (p : ℝ)) / (N : ℝ) =
        2 * Real.pi * (ℓ : ℝ) / (N : ℝ) - 2 * Real.pi * (p : ℝ) / (N : ℝ) + 2 * Real.pi by
          field_simp [hN]; ring,
      Real.cos_add_two_pi]

private lemma radialDeriv_extBoundedMASPotential {N : ℕ} [NeZero N] {μ₀ raux rcyl : ℝ}
    (hraux : 0 < raux) (hrcyl : raux < rcyl) (Ivec : Fin N → ℝ) (p : Fin N) :
    fderiv ℝ (extBoundedMASPotential N μ₀ raux Ivec)
        (polarToComplex rcyl (masAngle N p))
        (Complex.exp ((masAngle N p : ℂ) * Complex.I)) =
      -(μ₀ / (2 * Real.pi * rcyl)) *
        Matrix.mulVec (Matrix.rowCirculant (extBoundedSysFirstRow N rcyl raux)) Ivec p := by
  have hrcyl_pos : 0 < rcyl := lt_trans hraux hrcyl
  set z : ℂ := polarToComplex rcyl (masAngle N p)
  have hz0 : z ≠ 0 := polarToComplex_ne_zero hrcyl_pos.ne' _
  have hzne : ∀ ℓ : Fin N, z ≠ polarToComplex raux (masAngle N ℓ) := fun ℓ heq ↦ by
    have hnorm := congrArg norm heq
    rw [norm_polarToComplex_of_nonneg hrcyl_pos.le, norm_polarToComplex_of_nonneg hraux.le] at hnorm
    linarith
  have hhas : HasFDerivAt (extBoundedMASPotential N μ₀ raux Ivec)
      (μ₀ • ∑ ℓ : Fin N, Ivec ℓ •
        ((-(2 * Real.pi)⁻¹ * (‖z - polarToComplex raux (masAngle N ℓ)‖ ^ 2)⁻¹) •
            innerSL ℝ (z - polarToComplex raux (masAngle N ℓ)) -
          (-(2 * Real.pi)⁻¹ * (‖z‖ ^ 2)⁻¹) • innerSL ℝ z)) z := by
    have hfun : (fun w : ℂ ↦ μ₀ * ∑ ℓ : Fin N, Ivec ℓ *
        (TauCeti.planarNewtonianKernel (w - polarToComplex raux (masAngle N ℓ)) -
          TauCeti.planarNewtonianKernel w)) = extBoundedMASPotential N μ₀ raux Ivec :=
      funext fun w ↦ (extBoundedMASPotential_def N μ₀ raux Ivec w).symm
    rw [← hfun]
    refine HasFDerivAt.const_mul (HasFDerivAt.fun_sum fun ℓ _ ↦ HasFDerivAt.const_mul ?_ _) _
    exact (TauCeti.hasFDerivAt_planarNewtonianKernel_sub (hzne ℓ)).sub
      (TauCeti.hasFDerivAt_planarNewtonianKernel hz0)
  rw [hhas.fderiv]
  simp only [smul_apply, sum_apply, sub_apply, smul_eq_mul, innerSL_apply_apply]
  change μ₀ * ∑ ℓ : Fin N, Ivec ℓ * (-(2 * Real.pi)⁻¹ *
      (‖z - polarToComplex raux (masAngle N ℓ)‖ ^ 2)⁻¹ *
      inner ℝ (z - polarToComplex raux (masAngle N ℓ))
        (Complex.exp ((masAngle N p : ℂ) * Complex.I)) -
      -(2 * Real.pi)⁻¹ * (‖z‖ ^ 2)⁻¹ *
      inner ℝ z (Complex.exp ((masAngle N p : ℂ) * Complex.I))) =
    -(μ₀ / (2 * Real.pi * rcyl)) * ∑ ℓ : Fin N,
      Matrix.rowCirculant (extBoundedSysFirstRow N rcyl raux) p ℓ * Ivec ℓ
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Matrix.rowCirculant_apply]
  have hnormz : ‖z‖ ^ 2 = rcyl ^ 2 := by rw [norm_polarToComplex_of_nonneg hrcyl_pos.le]
  have hinnerz : inner ℝ z (Complex.exp ((masAngle N p : ℂ) * Complex.I)) = rcyl := by
    dsimp only [z]
    simpa [polarToComplex_def] using
      inner_polarToComplex_sub_polarToComplex_exp rcyl (masAngle N p) 0 0
  have hinnerℓ : inner ℝ (z - polarToComplex raux (masAngle N ℓ))
      (Complex.exp ((masAngle N p : ℂ) * Complex.I)) =
      rcyl - raux * Real.cos (masAngle N (ℓ - p)) := by
    rw [inner_polarToComplex_sub_polarToComplex_exp, cos_masAngle_sub_eq]
  have hnormℓ : ‖z - polarToComplex raux (masAngle N ℓ)‖ ^ 2 =
      rcyl ^ 2 + raux ^ 2 - 2 * rcyl * raux * Real.cos (masAngle N (ℓ - p)) := by
    rw [norm_sq_polarToComplex_sub_polarToComplex, cos_masAngle_sub_eq]
  rw [hnormz, hinnerz, hinnerℓ, hnormℓ, extBoundedSysFirstRow_apply]
  have hden : rcyl ^ 2 + raux ^ 2 - 2 * rcyl * raux * Real.cos (masAngle N (ℓ - p)) ≠ 0 := by
    have hsq : 0 < (rcyl - raux) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hrcyl.ne')
    have hle : 2 * rcyl * raux * Real.cos (masAngle N (ℓ - p)) ≤ 2 * rcyl * raux * 1 :=
      mul_le_mul_of_nonneg_left (Real.cos_le_one _) (by positivity)
    linarith [show rcyl ^ 2 + raux ^ 2 - 2 * rcyl * raux * Real.cos (masAngle N (ℓ - p)) ≥
      (rcyl - raux) ^ 2 by nlinarith]
  field_simp [hrcyl_pos.ne', hden, Real.pi_ne_zero]
  ring

/-- Collocation equivalence (`\eqref{sys1}`): for `μ₀ ≠ 0` and `0 < raux < rcyl < rfil`, the
Neumann boundary condition for `extBoundedMASPotential` at the `N` equispaced collocation points
`(rcyl, 2π p / N)` holds if and only if
`Matrix.mulVec (Matrix.rowCirculant (extBoundedSysFirstRow N rcyl raux)) Ivec =
extBoundedSysRhs N I rcyl rfil`. -/
theorem extBoundedMASPotential_neumannCollocation_iff {N : ℕ} [NeZero N]
    {μ₀ I raux rcyl rfil dref : ℝ} (hμ : μ₀ ≠ 0) (hraux : 0 < raux) (h1 : raux < rcyl)
    (h2 : rcyl < rfil) (Ivec : Fin N → ℝ) :
    (∀ p : Fin N,
      fderiv ℝ (extBoundedMASPotential N μ₀ raux Ivec) (polarToComplex rcyl (masAngle N p))
          (Complex.exp ((masAngle N p : ℂ) * Complex.I)) =
        -fderiv ℝ (extIncidentPotential μ₀ I rfil dref) (polarToComplex rcyl (masAngle N p))
          (Complex.exp ((masAngle N p : ℂ) * Complex.I))) ↔
      Matrix.mulVec (Matrix.rowCirculant (extBoundedSysFirstRow N rcyl raux)) Ivec =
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
  simp_rw [radialDeriv_extBoundedMASPotential hraux h1 Ivec, hrhs, mul_right_inj' hc, funext_iff]

/-- Bilateral geometric series summation over `{n : ℤ // n ≠ 0}` restricted to congruence classes
`N ∣ n + m.val` in `ZMod N`, for `0 ≤ r < 1`. -/
theorem sum_bilateral_zmod_geom {N : ℕ} [NeZero N] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (m : ZMod N) :
    HasSum (fun n : {n : ℤ // n ≠ 0} ↦
        if (N : ℤ) ∣ n.1 + (m.val : ℤ) then ((r ^ n.1.natAbs : ℝ) : ℂ) else 0)
      (if m.val = 0 then
        ((2 * (r ^ N / (1 - r ^ N)) : ℝ) : ℂ)
      else
        (((r ^ (N - m.val) + r ^ m.val) / (1 - r ^ N) : ℝ) : ℂ)) := by
  have hrN_lt : r ^ N < 1 := pow_lt_one₀ hr0 hr1 (NeZero.ne N)
  have hnorm_rN : ‖((r ^ N : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 N)]; exact hrN_lt
  have hgeom : ∀ c : ℝ, HasSum (fun q : ℕ ↦ ((c : ℂ) * ((r ^ N : ℝ) : ℂ) ^ q))
      ((c / (1 - r ^ N) : ℝ) : ℂ) := fun c ↦ by
    convert (hasSum_geometric_of_norm_lt_one hnorm_rN).mul_left (c : ℂ) using 1
    push_cast; rw [div_eq_mul_inv]
  by_cases hm0 : m.val = 0
  · simp only [hm0, ↓reduceIte]
    let f0 : {n : ℤ // n ≠ 0} → ℂ := fun n ↦
      if (N : ℤ) ∣ n.1 + (0 : ℤ) then ((r ^ n.1.natAbs : ℝ) : ℂ) else 0
    let e0 : {q : ℤ // q ≠ 0} → {n : ℤ // n ≠ 0} := fun q ↦
      ⟨q.1 * (N : ℤ), mul_ne_zero q.2 (Int.natCast_ne_zero.mpr (NeZero.ne N))⟩
    have he0_inj : Function.Injective e0 := fun a b hab ↦
      Subtype.ext (mul_right_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne N))
        (congrArg Subtype.val hab))
    have he0_range : ∀ n : {n : ℤ // n ≠ 0}, n ∉ Set.range e0 → f0 n = 0 := fun n hnot ↦ by
      dsimp only [f0]; rw [add_zero, ite_eq_right_iff]; rintro ⟨q, hq⟩
      have hq0 : q ≠ 0 := fun h0 ↦ n.2 (by rw [hq, h0, mul_zero])
      exact False.elim (hnot ⟨⟨q, hq0⟩, Subtype.ext (by dsimp only [e0]; linarith)⟩)
    have hpos : HasSum (fun q : ℕ ↦ f0 (e0 ⟨(q : ℤ) + 1, by omega⟩))
        ((r ^ N / (1 - r ^ N) : ℝ) : ℂ) := by
      refine (hgeom (r ^ N)).congr_fun fun q ↦ ?_
      have hd : (N : ℤ) ∣ ((q : ℤ) + 1) * (N : ℤ) + (0 : ℤ) := ⟨(q : ℤ) + 1, by ring⟩
      have hna : (((q : ℤ) + 1) * (N : ℤ)).natAbs = N * (q + 1) := by
        have : 0 ≤ ((q : ℤ) + 1) * (N : ℤ) := by positivity
        zify; rw [abs_of_nonneg this]; ring
      dsimp only [f0, e0]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd h), hna, pow_mul, pow_succ']
      push_cast; ring
    have hneg : HasSum (fun q : ℕ ↦ f0 (e0 ⟨-((q : ℤ) + 1), by omega⟩))
        ((r ^ N / (1 - r ^ N) : ℝ) : ℂ) := by
      refine (hgeom (r ^ N)).congr_fun fun q ↦ ?_
      have hd : (N : ℤ) ∣ -((q : ℤ) + 1) * (N : ℤ) + (0 : ℤ) := ⟨-((q : ℤ) + 1), by ring⟩
      have hna : (-((q : ℤ) + 1) * (N : ℤ)).natAbs = N * (q + 1) := by
        have hle : -((q : ℤ) + 1) * (N : ℤ) ≤ 0 := by
          have : (0 : ℤ) ≤ (q : ℤ) + 1 := by omega
          nlinarith
        zify; rw [abs_of_nonpos hle]; ring
      dsimp only [f0, e0]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd h), hna, pow_mul, pow_succ']
      push_cast; ring
    let esum : ℕ ⊕ ℕ ≃ {q : ℤ // q ≠ 0} :=
      { toFun := Sum.elim (fun k ↦ ⟨(k : ℤ) + 1, by omega⟩) (fun k ↦ ⟨-((k : ℤ) + 1), by omega⟩)
        invFun := fun n ↦ if 0 < n.1 then Sum.inl (n.1.natAbs - 1) else Sum.inr (n.1.natAbs - 1)
        left_inv := fun x ↦ by
          cases x with
          | inl k => dsimp; split_ifs <;> [congr 1; omega]
          | inr k => dsimp; split_ifs <;> [omega; congr 1]
        right_inv := fun n ↦ by
          ext; rcases n with ⟨n, hn⟩; dsimp; split_ifs with h <;> simp <;> omega }
    have hsum_q : HasSum (fun q : {q : ℤ // q ≠ 0} ↦ f0 (e0 q))
        ((2 * (r ^ N / (1 - r ^ N)) : ℝ) : ℂ) := by
      have h := esum.hasSum_iff.mp (HasSum.sum (f := (fun q ↦ f0 (e0 q)) ∘ esum) hpos hneg)
      convert h using 1; push_cast; ring
    simpa [f0] using (he0_inj.hasSum_iff he0_range).mp hsum_q
  · simp only [hm0, ↓reduceIte]
    have hm_pos : 0 < m.val := Nat.pos_of_ne_zero hm0
    have hm_lt : m.val < N := ZMod.val_lt m
    let f1 : {n : ℤ // n ≠ 0} → ℂ := fun n ↦
      if (N : ℤ) ∣ n.1 + (m.val : ℤ) then ((r ^ n.1.natAbs : ℝ) : ℂ) else 0
    let e1 : ℤ → {n : ℤ // n ≠ 0} := fun q ↦
      ⟨q * (N : ℤ) - (m.val : ℤ), fun h0 ↦ by
        have := Nat.le_of_dvd hm_pos (Int.ofNat_dvd.mp ⟨q, by linarith⟩); omega⟩
    have he1_inj : Function.Injective e1 := fun a b hab ↦
      mul_right_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne N)) (by
        have hsub : a * (N : ℤ) - (m.val : ℤ) = b * (N : ℤ) - (m.val : ℤ) :=
          congrArg Subtype.val hab
        linarith)
    have he1_range : ∀ n : {n : ℤ // n ≠ 0}, n ∉ Set.range e1 → f1 n = 0 := fun n hnot ↦ by
      dsimp only [f1]; rw [ite_eq_right_iff]; rintro ⟨q, hq⟩
      exact False.elim (hnot ⟨q, Subtype.ext (by linarith)⟩)
    have hpos : HasSum (fun q : ℕ ↦ f1 (e1 ((q : ℤ) + 1)))
        ((r ^ (N - m.val) / (1 - r ^ N) : ℝ) : ℂ) := by
      refine (hgeom (r ^ (N - m.val))).congr_fun fun q ↦ ?_
      have hd : (N : ℤ) ∣ ((q : ℤ) + 1) * (N : ℤ) - (m.val : ℤ) + (m.val : ℤ) :=
        ⟨(q : ℤ) + 1, by ring⟩
      have hna : (((q : ℤ) + 1) * (N : ℤ) - (m.val : ℤ)).natAbs = N - m.val + N * q := by
        have : 0 ≤ ((q : ℤ) + 1) * (N : ℤ) - (m.val : ℤ) := by nlinarith
        zify; rw [abs_of_nonneg this, Nat.cast_sub hm_lt.le]; ring
      dsimp only [f1, e1]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd h), hna, pow_add, pow_mul]
      push_cast; rfl
    have hneg : HasSum (fun q : ℕ ↦ f1 (e1 (-(q : ℤ))))
        ((r ^ m.val / (1 - r ^ N) : ℝ) : ℂ) := by
      refine (hgeom (r ^ m.val)).congr_fun fun q ↦ ?_
      have hd : (N : ℤ) ∣ -(q : ℤ) * (N : ℤ) - (m.val : ℤ) + (m.val : ℤ) := ⟨-(q : ℤ), by ring⟩
      have hna : (-(q : ℤ) * (N : ℤ) - (m.val : ℤ)).natAbs = m.val + N * q := by
        have : -(q : ℤ) * (N : ℤ) - (m.val : ℤ) ≤ 0 := by nlinarith
        zify; rw [abs_of_nonpos this]; ring
      dsimp only [f1, e1]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd h), hna, pow_add, pow_mul]
      push_cast; rfl
    let eℤ : ℕ ⊕ ℕ ≃ ℤ :=
      { toFun := Sum.elim (fun q ↦ (q : ℤ) + 1) (fun q ↦ -(q : ℤ))
        invFun := fun z ↦ if 0 < z then Sum.inl (z.natAbs - 1) else Sum.inr z.natAbs
        left_inv := fun x ↦ by
          cases x with
          | inl q => dsimp; split_ifs <;> [congr 1; omega]
          | inr q => dsimp; split_ifs with h <;> [omega; rw [Int.natAbs_neg, Int.natAbs_natCast]]
        right_inv := fun z ↦ by
          dsimp; split_ifs with hz
          · have hposz : 0 < z.natAbs := Int.natAbs_pos.mpr hz.ne'
            have hnat : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz.le
            simp only [Sum.elim_inl]; omega
          · simpa using (Int.eq_neg_natAbs_of_nonpos (not_lt.mp hz)).symm }
    have hsum_q : HasSum (fun q : ℤ ↦ f1 (e1 q))
        (((r ^ (N - m.val) + r ^ m.val) / (1 - r ^ N) : ℝ) : ℂ) := by
      have h := eℤ.hasSum_iff.mp (HasSum.sum (f := (fun q ↦ f1 (e1 q)) ∘ eℤ) hpos hneg)
      convert h using 1; push_cast; ring
    exact (he1_inj.hasSum_iff he1_range).mp hsum_q

private lemma hasSum_bilateral_neg_equiv {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f : {n : ℤ // n ≠ 0} → α} {a : α}
    (hf : HasSum (fun n : {n : ℤ // n ≠ 0} ↦ f ⟨-n.1, neg_ne_zero.mpr n.2⟩) a) :
    HasSum f a := by
  let e : {n : ℤ // n ≠ 0} ≃ {n : ℤ // n ≠ 0} :=
    { toFun := fun n ↦ ⟨-n.1, neg_ne_zero.mpr n.2⟩
      invFun := fun n ↦ ⟨-n.1, neg_ne_zero.mpr n.2⟩
      left_inv := fun n ↦ Subtype.ext (neg_neg n.1)
      right_inv := fun n ↦ Subtype.ext (neg_neg n.1) }
  exact e.hasSum_iff.mp hf

private lemma hasSum_circDFT_of_bilateral {N : ℕ} [NeZero N] (c r : ℝ) (α : Fin N → ℝ)
    (hα : ∀ p ∈ Finset.range N,
      HasSum (fun n : {n : ℤ // n ≠ 0} ↦
          ((c : ℂ) * ((r : ℂ) ^ n.1.natAbs)) *
            Complex.exp ((n.1 : ℂ) * (2 * Real.pi * (p : ℝ) / (N : ℝ)) * Complex.I))
        (α ⟨(p : ZMod N).val, ZMod.val_lt (p : ZMod N)⟩ : ℂ))
    (m : ZMod N) :
    HasSum (fun n : {n : ℤ // n ≠ 0} ↦
        if (N : ℤ) ∣ n.1 + (m.val : ℤ) then ((c * r ^ n.1.natAbs : ℝ) : ℂ) else 0)
      (circDFT N (fun p ↦ (α ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hterm : ∀ p ∈ Finset.range N,
      HasSum (fun n : {n : ℤ // n ≠ 0} ↦
          ((c : ℂ) * ((r : ℂ) ^ n.1.natAbs)) *
            Complex.exp ((n.1 : ℂ) * (2 * Real.pi * (p : ℝ) / (N : ℝ)) * Complex.I) *
            Complex.exp (-(2 * Real.pi * Complex.I * (m.val : ℂ) * (p : ℂ) / (N : ℂ))))
        ((α ⟨(p : ZMod N).val, ZMod.val_lt (p : ZMod N)⟩ : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * (m.val : ℂ) * (p : ℂ) / (N : ℂ)))) :=
    fun p hp ↦ (hα p hp).mul_right _
  have hsum := (hasSum_sum hterm).mul_left ((N : ℂ)⁻¹)
  rw [show (N : ℂ)⁻¹ * ∑ p ∈ Finset.range N,
      (α ⟨(p : ZMod N).val, ZMod.val_lt _⟩ : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * (m.val : ℂ) * (p : ℂ) / (N : ℂ))) =
      circDFT N (fun p ↦ (α ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m by rw [circDFT_eq_sum_range]] at hsum
  refine hasSum_bilateral_neg_equiv (hsum.congr_fun fun n ↦ ?_)
  have hsum_exp :
      (N : ℂ)⁻¹ * ∑ p ∈ Finset.range N,
          ((c : ℂ) * ((r : ℂ) ^ n.1.natAbs)) *
            Complex.exp ((n.1 : ℂ) * (2 * Real.pi * (p : ℝ) / (N : ℝ)) * Complex.I) *
            Complex.exp (-(2 * Real.pi * Complex.I * (m.val : ℂ) * (p : ℂ) / (N : ℂ))) =
        ((c : ℂ) * ((r : ℂ) ^ n.1.natAbs)) *
          ((N : ℂ)⁻¹ * ∑ p ∈ Finset.range N,
            Complex.exp (2 * Real.pi * Complex.I * ((n.1 - (m.val : ℤ) : ℤ) : ℂ) *
              (p : ℂ) / (N : ℂ))) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hexp :
        Complex.exp ((n.1 : ℂ) * (2 * Real.pi * (p : ℝ) / (N : ℝ)) * Complex.I) *
            Complex.exp (-(2 * Real.pi * Complex.I * (m.val : ℂ) * (p : ℂ) / (N : ℂ))) =
          Complex.exp (2 * Real.pi * Complex.I * ((n.1 - (m.val : ℤ) : ℤ) : ℂ) *
            (p : ℂ) / (N : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (N : ℂ)⁻¹ * (((c : ℂ) * ((r : ℂ) ^ n.1.natAbs)) *
            Complex.exp ((n.1 : ℂ) * (2 * Real.pi * (p : ℝ) / (N : ℝ)) * Complex.I) *
            Complex.exp (-(2 * Real.pi * Complex.I * (m.val : ℂ) * (p : ℂ) / (N : ℂ))))
        = (c : ℂ) * ((r : ℂ) ^ n.1.natAbs) * ((N : ℂ)⁻¹ *
            (Complex.exp ((n.1 : ℂ) * (2 * Real.pi * (p : ℝ) / (N : ℝ)) * Complex.I) *
              Complex.exp (-(2 * Real.pi * Complex.I * (m.val : ℂ) * (p : ℂ) / (N : ℂ))))) := by
            ring
      _ = _ := by rw [hexp]
  rw [hsum_exp, sum_exp_two_pi_mul_I_div (N := N) (n.1 - (m.val : ℤ))]
  have hdvd : (N : ℤ) ∣ -n.1 + (m.val : ℤ) ↔ (N : ℤ) ∣ n.1 - (m.val : ℤ) := by
    rw [show -n.1 + (m.val : ℤ) = -(n.1 - (m.val : ℤ)) by ring, dvd_neg]
  by_cases hdiv : (N : ℤ) ∣ n.1 - (m.val : ℤ)
  · simp only [hdiv, hdvd.mpr hdiv, ↓reduceIte, inv_mul_cancel₀ hN, mul_one, Int.natAbs_neg]
    push_cast; rfl
  · simp only [hdiv, show ¬(N : ℤ) ∣ -n.1 + (m.val : ℤ) from fun h ↦ hdiv (hdvd.mp h),
      ↓reduceIte, mul_zero]

/-- Appendix B bilateral series formula `\eqref{Bm1}` for the DFT of `B_p`. -/
theorem hasSum_circDFT_extBoundedSysFirstRow {N : ℕ} [NeZero N] {rcyl raux : ℝ}
    (hraux : 0 ≤ raux) (hlt : raux < rcyl) (m : ZMod N) :
    HasSum (fun n : {n : ℤ // n ≠ 0} ↦
        if (N : ℤ) ∣ n.1 + (m.val : ℤ) then
          (((1 / 2 : ℝ) * (raux / rcyl) ^ n.1.natAbs : ℝ) : ℂ)
        else 0)
      (circDFT N (fun p ↦ (extBoundedSysFirstRow N rcyl raux ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m) := by
  have hrcyl : 0 < rcyl := lt_of_le_of_lt hraux hlt
  refine hasSum_circDFT_of_bilateral (1 / 2) (raux / rcyl) (extBoundedSysFirstRow N rcyl raux)
    (fun p hp ↦ ?_) m
  have hp_lt : p < N := Finset.mem_range.mp hp
  have hmk : (⟨(p : ZMod N).val, ZMod.val_lt (p : ZMod N)⟩ : Fin N) = ⟨p, hp_lt⟩ :=
    Fin.ext (ZMod.val_natCast_of_lt hp_lt)
  have hden : rcyl ^ 2 + raux ^ 2 -
      2 * rcyl * raux * Real.cos (2 * Real.pi * (p : ℝ) / (N : ℝ)) ≠ 0 := by
    have hsq : 0 < (rcyl - raux) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne')
    have hle : 2 * rcyl * raux * Real.cos (2 * Real.pi * (p : ℝ) / (N : ℝ)) ≤ 2 * rcyl * raux * 1 :=
      mul_le_mul_of_nonneg_left (Real.cos_le_one _) (by positivity)
    linarith [show rcyl ^ 2 + raux ^ 2 -
      2 * rcyl * raux * Real.cos (2 * Real.pi * (p : ℝ) / (N : ℝ)) ≥ (rcyl - raux) ^ 2 by nlinarith]
  have heq_B : (extBoundedSysFirstRow N rcyl raux ⟨(p : ZMod N).val, ZMod.val_lt _⟩ : ℂ) =
      (((rcyl - raux * Real.cos (2 * Real.pi * (p : ℝ) / (N : ℝ))) /
        (rcyl ^ 2 + raux ^ 2 - 2 * rcyl * raux * Real.cos (2 * Real.pi * (p : ℝ) / (N : ℝ))) -
        1 / rcyl : ℝ) : ℂ) * (rcyl : ℂ) := by
    rw [hmk, extBoundedSysFirstRow_apply, masAngle_def]
    exact_mod_cast (by field_simp [hrcyl.ne', hden])
  rw [heq_B]
  refine ((hasSum_poissonRatio_gt hraux hlt (2 * Real.pi * (p : ℝ) / (N : ℝ))).mul_right
    (rcyl : ℂ)).congr_fun fun n ↦ ?_
  have hcoeff : ((1 / (2 * rcyl) : ℝ) : ℂ) * (rcyl : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    exact_mod_cast (by field_simp [hrcyl.ne'])
  rw [mul_comm _ (rcyl : ℂ), ← mul_assoc, ← mul_assoc, ← hcoeff]
  push_cast; ring

/-- Appendix B exact closed-form DFT `\eqref{Bm_exact}` of `B_p`. -/
theorem circDFT_extBoundedSysFirstRow_eq {N : ℕ} [NeZero N] {rcyl raux : ℝ}
    (hraux : 0 ≤ raux) (hlt : raux < rcyl) (m : ZMod N) :
    circDFT N (fun p ↦ (extBoundedSysFirstRow N rcyl raux ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m =
      if m.val = 0 then
        (((raux / rcyl) ^ N / (1 - (raux / rcyl) ^ N) : ℝ) : ℂ)
      else
        (((1 / 2 : ℝ) * (((raux / rcyl) ^ (N - m.val) + (raux / rcyl) ^ m.val) /
          (1 - (raux / rcyl) ^ N)) : ℝ) : ℂ) := by
  have hrcyl : 0 < rcyl := lt_of_le_of_lt hraux hlt
  have h1 := hasSum_circDFT_extBoundedSysFirstRow hraux hlt m
  have h2 := (sum_bilateral_zmod_geom (N := N) (div_nonneg hraux hrcyl.le)
    ((div_lt_one hrcyl).mpr hlt) m).mul_left ((1 / 2 : ℝ) : ℂ)
  have h2' : HasSum (fun n : {n : ℤ // n ≠ 0} ↦
      if (N : ℤ) ∣ n.1 + (m.val : ℤ) then
        (((1 / 2 : ℝ) * (raux / rcyl) ^ n.1.natAbs : ℝ) : ℂ)
      else 0)
      (((1 / 2 : ℝ) : ℂ) * if m.val = 0 then
        ((2 * ((raux / rcyl) ^ N / (1 - (raux / rcyl) ^ N)) : ℝ) : ℂ)
      else
        ((((raux / rcyl) ^ (N - m.val) + (raux / rcyl) ^ m.val) /
          (1 - (raux / rcyl) ^ N) : ℝ) : ℂ)) := by
    refine h2.congr_fun fun n ↦ ?_
    split_ifs <;> simp
  rw [h1.unique h2']
  split_ifs <;> push_cast <;> ring

/-- Strict positivity of `Re(B^{(m)})` for `0 < raux < rcyl`. -/
theorem circDFT_extBoundedSysFirstRow_re_pos {N : ℕ} [NeZero N] {rcyl raux : ℝ}
    (hraux : 0 < raux) (hlt : raux < rcyl) (m : ZMod N) :
    0 < (circDFT N
      (fun p ↦ (extBoundedSysFirstRow N rcyl raux ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m).re := by
  have hrcyl : 0 < rcyl := lt_trans hraux hlt
  have hr_pos : 0 < raux / rcyl := div_pos hraux hrcyl
  have hr_lt : raux / rcyl < 1 := (div_lt_one hrcyl).mpr hlt
  have hden : 0 < 1 - (raux / rcyl) ^ N := sub_pos.mpr (pow_lt_one₀ hr_pos.le hr_lt (NeZero.ne N))
  rw [circDFT_extBoundedSysFirstRow_eq hraux.le hlt m]
  split_ifs
  · rw [Complex.ofReal_re]; exact div_pos (pow_pos hr_pos N) hden
  · rw [Complex.ofReal_re]; positivity

/-- Strict positivity of every eigenvalue `circEigenvalue (extBoundedSysFirstRow N rcyl raux) m`
for `0 < raux < rcyl`. -/
theorem circEigenvalue_extBoundedSysFirstRow_pos {N : ℕ} [NeZero N] {rcyl raux : ℝ}
    (hraux : 0 < raux) (hlt : raux < rcyl) (m : Fin N) :
    0 < circEigenvalue (extBoundedSysFirstRow N rcyl raux) m := by
  rw [circEigenvalue_apply]
  exact mul_pos (Nat.cast_pos.mpr (NeZero.pos N))
    (circDFT_extBoundedSysFirstRow_re_pos hraux hlt _)

/-- Appendix B bilateral series formula `\eqref{Dm1}` for the DFT of `D_p`. -/
theorem hasSum_circDFT_extBoundedSysRhs {N : ℕ} [NeZero N] (I : ℝ) {rcyl rfil : ℝ}
    (hrcyl : 0 < rcyl) (hlt : rcyl < rfil) (m : ZMod N) :
    HasSum (fun n : {n : ℤ // n ≠ 0} ↦
        if (N : ℤ) ∣ n.1 + (m.val : ℤ) then
          (((I / 2 : ℝ) * (rcyl / rfil) ^ n.1.natAbs : ℝ) : ℂ)
        else 0)
      (circDFT N (fun p ↦ (extBoundedSysRhs N I rcyl rfil ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m) := by
  refine hasSum_circDFT_of_bilateral (I / 2) (rcyl / rfil) (extBoundedSysRhs N I rcyl rfil)
    (fun p hp ↦ ?_) m
  have hp_lt : p < N := Finset.mem_range.mp hp
  have hmk : (⟨(p : ZMod N).val, ZMod.val_lt (p : ZMod N)⟩ : Fin N) = ⟨p, hp_lt⟩ :=
    Fin.ext (ZMod.val_natCast_of_lt hp_lt)
  have heq_D : (extBoundedSysRhs N I rcyl rfil ⟨(p : ZMod N).val, ZMod.val_lt _⟩ : ℂ) =
      (((rcyl - rfil * Real.cos (2 * Real.pi * (p : ℝ) / (N : ℝ))) /
        (rcyl ^ 2 + rfil ^ 2 - 2 * rcyl * rfil * Real.cos (2 * Real.pi * (p : ℝ) / (N : ℝ))) :
          ℝ) : ℂ) * ((-I * rcyl : ℝ) : ℂ) := by
    rw [hmk, extBoundedSysRhs_apply, masAngle_def]
    exact_mod_cast (by ring)
  rw [heq_D]
  refine ((hasSum_poissonRatio_lt hrcyl hlt (2 * Real.pi * (p : ℝ) / (N : ℝ))).mul_right
    ((-I * rcyl : ℝ) : ℂ)).congr_fun fun n ↦ ?_
  have hcoeff : ((-(1 / (2 * rcyl)) : ℝ) : ℂ) * ((-I * rcyl : ℝ) : ℂ) = ((I / 2 : ℝ) : ℂ) := by
    exact_mod_cast (by field_simp [hrcyl.ne'])
  rw [mul_comm _ ((-I * rcyl : ℝ) : ℂ), ← mul_assoc, ← mul_assoc, ← hcoeff]
  push_cast; ring

/-- Appendix B exact closed-form DFT `\eqref{Dm_exact}` of `D_p`. -/
theorem circDFT_extBoundedSysRhs_eq {N : ℕ} [NeZero N] (I : ℝ) {rcyl rfil : ℝ}
    (hrcyl : 0 < rcyl) (hlt : rcyl < rfil) (m : ZMod N) :
    circDFT N (fun p ↦ (extBoundedSysRhs N I rcyl rfil ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m =
      if m.val = 0 then
        ((I * ((rcyl / rfil) ^ N / (1 - (rcyl / rfil) ^ N)) : ℝ) : ℂ)
      else
        (((I / 2 : ℝ) * (((rcyl / rfil) ^ (N - m.val) + (rcyl / rfil) ^ m.val) /
          (1 - (rcyl / rfil) ^ N)) : ℝ) : ℂ) := by
  have h1 := hasSum_circDFT_extBoundedSysRhs I hrcyl hlt m
  have h2 := (sum_bilateral_zmod_geom (N := N) (div_nonneg hrcyl.le (lt_trans hrcyl hlt).le)
    ((div_lt_one (lt_trans hrcyl hlt)).mpr hlt) m).mul_left ((I / 2 : ℝ) : ℂ)
  have h2' : HasSum (fun n : {n : ℤ // n ≠ 0} ↦
      if (N : ℤ) ∣ n.1 + (m.val : ℤ) then
        (((I / 2 : ℝ) * (rcyl / rfil) ^ n.1.natAbs : ℝ) : ℂ)
      else 0)
      (((I / 2 : ℝ) : ℂ) * if m.val = 0 then
        ((2 * ((rcyl / rfil) ^ N / (1 - (rcyl / rfil) ^ N)) : ℝ) : ℂ)
      else
        ((((rcyl / rfil) ^ (N - m.val) + (rcyl / rfil) ^ m.val) /
          (1 - (rcyl / rfil) ^ N) : ℝ) : ℂ)) := by
    refine h2.congr_fun fun n ↦ ?_
    split_ifs <;> simp
  rw [h1.unique h2']
  split_ifs <;> push_cast <;> ring

/-- Exact DFT coefficient `I^{(m)}` (`\eqref{I0_exact}`–`\eqref{Im_exact}`) of the MAS currents
with bounded fundamental solutions. -/
noncomputable def extBoundedCurrentDFT (N : ℕ) (I raux rcyl rfil : ℝ)
    (m : ZMod N) : ℝ :=
  if m.val = 0 then
    (I / (N : ℝ)) * ((rcyl / rfil) ^ N * (1 - (raux / rcyl) ^ N)) /
      ((raux / rcyl) ^ N * (1 - (rcyl / rfil) ^ N))
  else
    (I / (N : ℝ)) * (((rcyl / rfil) ^ (N - m.val) + (rcyl / rfil) ^ m.val) *
      (1 - (raux / rcyl) ^ N)) /
      (((raux / rcyl) ^ (N - m.val) + (raux / rcyl) ^ m.val) * (1 - (rcyl / rfil) ^ N))

/-- Definitional expansion of `Papers.arxiv_2404_07914.extBoundedCurrentDFT`. -/
theorem extBoundedCurrentDFT_def (N : ℕ) (I raux rcyl rfil : ℝ) (m : ZMod N) :
    extBoundedCurrentDFT N I raux rcyl rfil m =
      if m.val = 0 then
        (I / (N : ℝ)) * ((rcyl / rfil) ^ N * (1 - (raux / rcyl) ^ N)) /
          ((raux / rcyl) ^ N * (1 - (rcyl / rfil) ^ N))
      else
        (I / (N : ℝ)) * (((rcyl / rfil) ^ (N - m.val) + (rcyl / rfil) ^ m.val) *
          (1 - (raux / rcyl) ^ N)) /
          (((raux / rcyl) ^ (N - m.val) + (raux / rcyl) ^ m.val) * (1 - (rcyl / rfil) ^ N)) :=
  rfl

/-- Evaluation of `extBoundedCurrentDFT` at `m = 0` (`\eqref{I0_exact}`). -/
@[simp, grind =]
theorem extBoundedCurrentDFT_zero (N : ℕ) (I raux rcyl rfil : ℝ) :
    extBoundedCurrentDFT N I raux rcyl rfil 0 =
      (I / (N : ℝ)) * ((rcyl / rfil) ^ N * (1 - (raux / rcyl) ^ N)) /
        ((raux / rcyl) ^ N * (1 - (rcyl / rfil) ^ N)) := by
  simp [extBoundedCurrentDFT_def]

/-- Evaluation of `extBoundedCurrentDFT` at `m.val ≠ 0` (`\eqref{Im_exact}`). -/
theorem extBoundedCurrentDFT_of_val_ne_zero {N : ℕ} (I raux rcyl rfil : ℝ)
    {m : ZMod N} (hm : m.val ≠ 0) :
    extBoundedCurrentDFT N I raux rcyl rfil m =
      (I / (N : ℝ)) * (((rcyl / rfil) ^ (N - m.val) + (rcyl / rfil) ^ m.val) *
        (1 - (raux / rcyl) ^ N)) /
        (((raux / rcyl) ^ (N - m.val) + (raux / rcyl) ^ m.val) *
          (1 - (rcyl / rfil) ^ N)) := by
  simp only [extBoundedCurrentDFT_def, hm, ↓reduceIte]

/-- Evenness `I^{(-m)} = I^{(m)}` of `extBoundedCurrentDFT`. -/
theorem extBoundedCurrentDFT_neg {N : ℕ} [NeZero N] (I raux rcyl rfil : ℝ) (m : ZMod N) :
    extBoundedCurrentDFT N I raux rcyl rfil (-m) = extBoundedCurrentDFT N I raux rcyl rfil m := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hm_val_ne : m.val ≠ 0 := fun h ↦ hm0 ((ZMod.val_eq_zero m).mp h)
    have hneg_ne : -m ≠ 0 := neg_ne_zero.mpr hm0
    have hneg_val_ne : (-m).val ≠ 0 := fun h ↦ hneg_ne ((ZMod.val_eq_zero (-m)).mp h)
    have hneg_val : (-m).val = N - m.val := by simp [ZMod.neg_val, hm0]
    have hm_lt : m.val < N := ZMod.val_lt m
    rw [extBoundedCurrentDFT_of_val_ne_zero _ _ _ _ hneg_val_ne,
      extBoundedCurrentDFT_of_val_ne_zero _ _ _ _ hm_val_ne, hneg_val,
      Nat.sub_sub_self hm_lt.le]
    ring_nf

private lemma ofReal_extBoundedCurrentDFT_eq_ratio {N : ℕ} [NeZero N] (I : ℝ) {raux rcyl rfil : ℝ}
    (hraux : 0 < raux) (h1 : raux < rcyl) (h2 : rcyl < rfil) (m : ZMod N) :
    (extBoundedCurrentDFT N I raux rcyl rfil m : ℂ) =
      circDFT N (fun p ↦ (extBoundedSysRhs N I rcyl rfil ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m /
        ((N : ℂ) *
          circDFT N
            (fun p ↦ (extBoundedSysFirstRow N rcyl raux ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m) := by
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
  rw [circDFT_extBoundedSysRhs_eq I hrcyl h2 m, circDFT_extBoundedSysFirstRow_eq hraux.le h1 m]
  by_cases hm0 : m.val = 0
  · simp only [hm0, ↓reduceIte, extBoundedCurrentDFT_def]
    have hbN : (raux / rcyl) ^ N ≠ 0 := (pow_pos hb_pos N).ne'
    exact_mod_cast (by field_simp [hN_ne, hbN, h1a, h1b])
  · simp only [hm0, ↓reduceIte, extBoundedCurrentDFT_of_val_ne_zero _ _ _ _ hm0]
    have hsum_pos : (raux / rcyl) ^ (N - m.val) + (raux / rcyl) ^ m.val ≠ 0 := by positivity
    exact_mod_cast (by field_simp [hN_ne, hsum_pos, h1a, h1b])

/-- Exact MAS currents `I_ℓ` (`\eqref{Iell}`) solving the bounded-fundamental-solution collocation
system. -/
noncomputable def extBoundedCurrent (N : ℕ) [NeZero N] (I raux rcyl rfil : ℝ)
    (ℓ : Fin N) : ℝ :=
  (circIDFT N (fun m ↦ (extBoundedCurrentDFT N I raux rcyl rfil m : ℂ)) (finToZMod N ℓ)).re

/-- Definitional expansion of `Papers.arxiv_2404_07914.extBoundedCurrent`. -/
theorem extBoundedCurrent_def (N : ℕ) [NeZero N] (I raux rcyl rfil : ℝ) (ℓ : Fin N) :
    extBoundedCurrent N I raux rcyl rfil ℓ =
      (circIDFT N (fun m ↦ (extBoundedCurrentDFT N I raux rcyl rfil m : ℂ))
        (finToZMod N ℓ)).re := rfl

/-- Complex inverse-DFT representation `\eqref{Iell}` of `extBoundedCurrent`. -/
theorem extBoundedCurrent_eq_circIDFT (N : ℕ) [NeZero N] (I raux rcyl rfil : ℝ) (ℓ : Fin N) :
    (extBoundedCurrent N I raux rcyl rfil ℓ : ℂ) =
      circIDFT N (fun m ↦ (extBoundedCurrentDFT N I raux rcyl rfil m : ℂ)) (finToZMod N ℓ) := by
  have him : (circIDFT N (fun m ↦ (extBoundedCurrentDFT N I raux rcyl rfil m : ℂ))
      (finToZMod N ℓ)).im = 0 := by
    refine circIDFT_im_eq_zero_of_conj_neg (fun m ↦ ?_) (finToZMod N ℓ)
    rw [Complex.star_def, Complex.conj_ofReal, extBoundedCurrentDFT_neg]
  exact Complex.ext rfl him.symm

/-- DFT inversion identity: the `circDFT` of `extBoundedCurrent` equals `extBoundedCurrentDFT`. -/
theorem circDFT_extBoundedCurrent (N : ℕ) [NeZero N] (I raux rcyl rfil : ℝ) (m : ZMod N) :
    circDFT N (fun p ↦ (extBoundedCurrent N I raux rcyl rfil ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m =
      (extBoundedCurrentDFT N I raux rcyl rfil m : ℂ) := by
  have hfun : (fun p : ZMod N ↦
      (extBoundedCurrent N I raux rcyl rfil ⟨p.val, ZMod.val_lt p⟩ : ℂ)) =
      circIDFT N (fun k ↦ (extBoundedCurrentDFT N I raux rcyl rfil k : ℂ)) := by
    ext p; rw [extBoundedCurrent_eq_circIDFT, finToZMod_mk_val]
  rw [hfun, circDFT_circIDFT]

/-- Unique solvability (`\eqref{Iell}`–`\eqref{Im_exact}`) of the bounded-fundamental-solution
circulant system for `0 < raux < rcyl < rfil`. -/
theorem extBoundedSys_eq_iff {N : ℕ} [NeZero N] {I raux rcyl rfil : ℝ}
    (hraux : 0 < raux) (h1 : raux < rcyl) (h2 : rcyl < rfil) (Ivec : Fin N → ℝ) :
    Matrix.mulVec (Matrix.rowCirculant (extBoundedSysFirstRow N rcyl raux)) Ivec =
        extBoundedSysRhs N I rcyl rfil ↔
      Ivec = extBoundedCurrent N I raux rcyl rfil := by
  have hB_ne : ∀ m : ZMod N,
      circDFT N (fun p ↦ (extBoundedSysFirstRow N rcyl raux ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m ≠ 0 :=
    fun m h0 ↦ (circDFT_extBoundedSysFirstRow_re_pos hraux h1 m).ne'
      (by rw [h0, Complex.zero_re])
  rw [rowCirculant_mulVec_eq_iff_circDFT_real (extBoundedSysFirstRow_neg rcyl raux) hB_ne]
  have hsol : (fun ℓ : Fin N ↦ (circIDFT N (fun m ↦
      circDFT N (fun p ↦ (extBoundedSysRhs N I rcyl rfil ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m /
        ((N : ℂ) * circDFT N
          (fun p ↦ (extBoundedSysFirstRow N rcyl raux ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m))
      (finToZMod N ℓ)).re) = extBoundedCurrent N I raux rcyl rfil := by
    ext ℓ; rw [extBoundedCurrent_def]; congr 2; funext m
    exact (ofReal_extBoundedCurrentDFT_eq_ratio I hraux h1 h2 m).symm
  rw [hsol]

/-- Real cosine-sum formula `\eqref{Iell-cosines}` for `extBoundedCurrent` when `N` is odd. -/
theorem extBoundedCurrent_eq_cosine_sum_of_odd {N : ℕ} [NeZero N] (hN : Odd N)
    (I raux rcyl rfil : ℝ) (ℓ : Fin N) :
    extBoundedCurrent N I raux rcyl rfil ℓ =
      extBoundedCurrentDFT N I raux rcyl rfil 0 +
        2 * ∑ m ∈ Finset.Icc 1 ((N - 1) / 2),
          extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N) *
            Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ)) := by
  rw [extBoundedCurrent_def,
    circIDFT_ofReal_re_eq_cosine_sum_of_odd hN (extBoundedCurrentDFT_neg I raux rcyl rfil),
    val_finToZMod]

end CollocationAndDFT

/-! ### Section 3: Critical Radius Identity, Condition Number, and Witness -/

section ConditioningAndCritical

/-- Case 3 (critical radius `raux = rcri`): for every `N ≥ 1`, the exact MAS currents satisfy
`I_ℓ = I` at `ℓ = 0` and `I_ℓ = 0` for `ℓ ≠ 0`. -/
theorem extBoundedCurrent_critical {N : ℕ} [NeZero N] (I : ℝ) {rcyl rfil : ℝ}
    (hrcyl : 0 < rcyl) (hlt : rcyl < rfil) (ℓ : Fin N) :
    extBoundedCurrent N I (criticalRadius rcyl rfil) rcyl rfil ℓ =
      if ℓ = 0 then I else 0 := by
  have hrfil : 0 < rfil := lt_trans hrcyl hlt
  have heq_ab : criticalRadius rcyl rfil / rcyl = rcyl / rfil := by
    rw [criticalRadius_def]; field_simp [hrcyl.ne', hrfil.ne']
  have ha_lt : rcyl / rfil < 1 := (div_lt_one hrfil).mpr hlt
  have ha_nn : 0 ≤ rcyl / rfil := div_nonneg hrcyl.le hrfil.le
  have h1a : 1 - (rcyl / rfil) ^ N ≠ 0 := (sub_pos.mpr (pow_lt_one₀ ha_nn ha_lt (NeZero.ne N))).ne'
  have haN : (rcyl / rfil) ^ N ≠ 0 := (pow_pos (div_pos hrcyl hrfil) N).ne'
  have hdft : ∀ m : ZMod N,
      (extBoundedCurrentDFT N I (criticalRadius rcyl rfil) rcyl rfil m : ℂ) =
        ((I / (N : ℝ) : ℝ) : ℂ) := fun m ↦ by
    congr 1
    rw [extBoundedCurrentDFT_def, heq_ab]
    split_ifs with hm0
    · field_simp [haN, h1a]
    · have hsum : (rcyl / rfil) ^ (N - m.val) + (rcyl / rfil) ^ m.val ≠ 0 := by positivity
      field_simp [hsum, h1a]
  apply Complex.ofReal_injective
  rw [extBoundedCurrent_eq_circIDFT]
  simp_rw [hdft, circIDFT_eq_sum_range]
  have hsum_exp : ∑ m ∈ Finset.range N,
        ((I / (N : ℝ) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((finToZMod N ℓ).val : ℂ) / (N : ℂ)) =
      ((I : ℂ) / (N : ℂ)) * ∑ m ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * (((ℓ.val : ℤ) : ℂ)) * (m : ℂ) / (N : ℂ)) := by
    rw [Finset.mul_sum, val_finToZMod]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Complex.ofReal_div, Complex.ofReal_natCast]
    congr 1; congr 2; push_cast; ring
  rw [hsum_exp]
  have hortho := sum_exp_two_pi_mul_I_div (N := N) (ℓ.val : ℤ)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum_eq : ∑ m ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * ((ℓ.val : ℤ) : ℂ) * (m : ℂ) / (N : ℂ)) =
      (N : ℂ) * if (N : ℤ) ∣ (ℓ.val : ℤ) then 1 else 0 := by
    rw [hortho]; split_ifs <;> simp
  rw [hsum_eq]
  have hdvd : (N : ℤ) ∣ (ℓ.val : ℤ) ↔ ℓ = 0 := by
    rw [Int.natCast_dvd_natCast]
    exact ⟨fun h ↦ Fin.ext (Nat.eq_zero_of_dvd_of_lt h ℓ.isLt), fun h ↦ by simp [h]⟩
  by_cases hℓ : ℓ = 0
  · simp [hℓ, div_mul_cancel₀ _ hN_ne]
  · simp [hℓ, mt hdvd.mp hℓ]

/-- Case 3 exact potential identity (`raux = rcri`, `\eqref{obtain-exact-solution}`): for every
`N ≥ 1`, `extBoundedMASPotential` with `raux = rcri` and `extBoundedCurrent` equals
`extExactScatteredPotential` identically on `ℂ`. -/
theorem extBoundedMASPotential_critical {N : ℕ} [NeZero N] (μ₀ I : ℝ) {rcyl rfil : ℝ}
    (hrcyl : 0 < rcyl) (hlt : rcyl < rfil) (z : ℂ) :
    extBoundedMASPotential N μ₀ (criticalRadius rcyl rfil)
        (extBoundedCurrent N I (criticalRadius rcyl rfil) rcyl rfil) z =
      extExactScatteredPotential μ₀ I rcyl rfil z := by
  rw [extBoundedMASPotential_def, extExactScatteredPotential_def]
  have hterm : ∀ ℓ : Fin N,
      extBoundedCurrent N I (criticalRadius rcyl rfil) rcyl rfil ℓ *
          (TauCeti.planarNewtonianKernel
              (z - polarToComplex (criticalRadius rcyl rfil) (masAngle N ℓ)) -
            TauCeti.planarNewtonianKernel z) =
        if ℓ = 0 then
          I * (TauCeti.planarNewtonianKernel (z - (criticalRadius rcyl rfil : ℂ)) -
            TauCeti.planarNewtonianKernel z)
        else 0 := fun ℓ ↦ by
    rw [extBoundedCurrent_critical I hrcyl hlt ℓ]
    split_ifs with hℓ
    · subst hℓ; simp
    · ring
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Exact `ℓ₂` condition number `\eqref{condition-number-kappa}` of the bounded-fundamental-solution
MAS matrix for `N ≥ 2` and `0 < raux < rcyl`:
`l2CondNumber (rowCirculant (extBoundedSysFirstRow N rcyl raux)) = (b ^ (N - 1) + b) / (2 * b ^ N)`
where `b = raux / rcyl`. -/
theorem l2CondNumber_extBoundedSys_eq {N : ℕ} (hN : 2 ≤ N) {rcyl raux : ℝ}
    (hraux : 0 < raux) (hlt : raux < rcyl) :
    have : NeZero N := ⟨by omega⟩
    (Matrix.rowCirculant (extBoundedSysFirstRow N rcyl raux)).l2CondNumber =
      ((raux / rcyl) ^ (N - 1) + (raux / rcyl)) / (2 * (raux / rcyl) ^ N) := by
  intro _
  have hrcyl : 0 < rcyl := lt_trans hraux hlt
  set b : ℝ := raux / rcyl
  have hb0 : 0 < b := div_pos hraux hrcyl
  have hb1 : b < 1 := (div_lt_one hrcyl).mpr hlt
  have h1b : 0 < 1 - b ^ N := sub_pos.mpr (pow_lt_one₀ hb0.le hb1 (by omega))
  have heven := extBoundedSysFirstRow_neg (N := N) rcyl raux
  have hne : ∀ m : Fin N, circEigenvalue (extBoundedSysFirstRow N rcyl raux) m ≠ 0 := fun m ↦
    (circEigenvalue_extBoundedSysFirstRow_pos hraux hlt m).ne'
  have heig0 : circEigenvalue (extBoundedSysFirstRow N rcyl raux) 0 =
      (N : ℝ) * (b ^ N / (1 - b ^ N)) := by
    rw [circEigenvalue_apply, Fin.val_zero, Nat.cast_zero,
      circDFT_extBoundedSysFirstRow_eq hraux.le hlt 0,
      ite_eq_left_iff.mpr (fun h ↦ absurd (ZMod.val_zero (n := N)) h), Complex.ofReal_re]
  have heig_pos : ∀ {m : Fin N}, m ≠ 0 →
      circEigenvalue (extBoundedSysFirstRow N rcyl raux) m =
        (N : ℝ) * ((1 / 2 : ℝ) * ((b ^ (N - m.val) + b ^ m.val) / (1 - b ^ N))) := fun {m} hm ↦ by
    have hm_val : ((m : ℕ) : ZMod N).val = m.val := ZMod.val_natCast_of_lt m.isLt
    have hm_ne : ((m : ℕ) : ZMod N).val ≠ 0 := by rw [hm_val]; exact Fin.val_ne_of_ne hm
    rw [circEigenvalue_apply, circDFT_extBoundedSysFirstRow_eq hraux.le hlt ((m : ℕ) : ZMod N),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hm_ne), hm_val, Complex.ofReal_re]
  have heig_nonneg : ∀ m : Fin N,
      0 < circEigenvalue (extBoundedSysFirstRow N rcyl raux) m :=
    fun m ↦ circEigenvalue_extBoundedSysFirstRow_pos hraux hlt m
  have h1_lt : (1 : ℕ) < N := by omega
  let m1 : Fin N := ⟨1, h1_lt⟩
  have hm1_ne : m1 ≠ 0 := by simp [m1, Fin.ext_iff]
  have heig1 : circEigenvalue (extBoundedSysFirstRow N rcyl raux) m1 =
      (N : ℝ) * ((1 / 2 : ℝ) * ((b ^ (N - 1) + b) / (1 - b ^ N))) := by
    simpa [m1] using heig_pos hm1_ne
  have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hinf : Finset.inf' Finset.univ Finset.univ_nonempty
        (fun m : Fin N ↦ |circEigenvalue (extBoundedSysFirstRow N rcyl raux) m|) =
      (N : ℝ) * (b ^ N / (1 - b ^ N)) := by
    refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun m _ ↦ ?_)
    · rw [← heig0, ← abs_of_pos (heig_nonneg 0)]
      exact Finset.inf'_le (fun m : Fin N ↦ |circEigenvalue (extBoundedSysFirstRow N rcyl raux) m|)
        (Finset.mem_univ 0)
    · rw [abs_of_pos (heig_nonneg m)]
      by_cases hm0 : m = 0
      · subst hm0; rw [heig0]
      · rw [heig_pos hm0]
        refine mul_le_mul_of_nonneg_left ?_ hN_nonneg
        have hle1 : b ^ N ≤ b ^ (N - m.val) := pow_le_pow_of_le_one hb0.le hb1.le (by omega)
        have hle2 : b ^ N ≤ b ^ m.val := pow_le_pow_of_le_one hb0.le hb1.le m.isLt.le
        rw [← mul_div_assoc, div_le_div_iff_of_pos_right h1b]; linarith
  have hsup : Finset.sup' Finset.univ Finset.univ_nonempty
        (fun m : Fin N ↦ |circEigenvalue (extBoundedSysFirstRow N rcyl raux) m|) =
      (N : ℝ) * ((1 / 2 : ℝ) * ((b ^ (N - 1) + b) / (1 - b ^ N))) := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun m _ ↦ ?_) ?_
    · rw [abs_of_pos (heig_nonneg m)]
      by_cases hm0 : m = 0
      · subst hm0; rw [heig0]
        refine mul_le_mul_of_nonneg_left ?_ hN_nonneg
        have hle1 : b ^ N ≤ b ^ (N - 1) := pow_le_pow_of_le_one hb0.le hb1.le (by omega)
        have hle2 : b ^ N ≤ b := by
          simpa using pow_le_pow_of_le_one hb0.le hb1.le (by omega : 1 ≤ N)
        rw [← mul_div_assoc, div_le_div_iff_of_pos_right h1b]; linarith
      · rw [heig_pos hm0]
        refine mul_le_mul_of_nonneg_left ?_ hN_nonneg
        have hk1 : 1 ≤ m.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hm0)
        have hfac : 0 ≤ b * (1 - b ^ (m.val - 1)) * (1 - b ^ (N - 1 - m.val)) := by
          have hbm1 : b ^ (m.val - 1) ≤ 1 := pow_le_one₀ hb0.le hb1.le
          have hbm2 : b ^ (N - 1 - m.val) ≤ 1 := pow_le_one₀ hb0.le hb1.le
          exact mul_nonneg (mul_nonneg hb0.le (by linarith)) (by linarith)
        have hdiff : b ^ (N - 1) + b - (b ^ (N - m.val) + b ^ m.val) =
            b * (1 - b ^ (m.val - 1)) * (1 - b ^ (N - 1 - m.val)) := by
          have h1' : b * b ^ (m.val - 1) = b ^ m.val := by
            rw [← pow_succ', Nat.sub_add_cancel hk1]
          have h2' : b * b ^ (N - 1 - m.val) = b ^ (N - m.val) := by
            rw [← pow_succ', show N - 1 - m.val + 1 = N - m.val by omega]
          have h3' : b * b ^ (m.val - 1) * b ^ (N - 1 - m.val) = b ^ (N - 1) := by
            rw [h1', ← pow_add, show m.val + (N - 1 - m.val) = N - 1 by omega]
          linarith [show b * (1 - b ^ (m.val - 1)) * (1 - b ^ (N - 1 - m.val)) =
            b - b * b ^ (m.val - 1) - b * b ^ (N - 1 - m.val) +
              b * b ^ (m.val - 1) * b ^ (N - 1 - m.val) by ring]
        have hle_num : b ^ (N - m.val) + b ^ m.val ≤ b ^ (N - 1) + b := by linarith
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle_num h1b.le) (by norm_num)
    · rw [← heig1, ← abs_of_pos (heig_nonneg m1)]
      exact Finset.le_sup' (fun m : Fin N ↦ |circEigenvalue (extBoundedSysFirstRow N rcyl raux) m|)
        (Finset.mem_univ m1)
  rw [l2CondNumber_rowCirculant_eq heven hne, hsup, hinf]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN_ne, h1b.ne']

/-- Large-`N` asymptotic `\eqref{condition-number-kappa}` for the condition number:
`l2CondNumber / ((1 / 2) * (rcyl / raux) ^ (N - 1)) → 1` as `N → ∞`. -/
theorem tendsto_l2CondNumber_extBoundedSys {rcyl raux : ℝ}
    (hraux : 0 < raux) (hlt : raux < rcyl) :
    Tendsto (fun N : ℕ ↦
        (Matrix.rowCirculant (extBoundedSysFirstRow (N + 2) rcyl raux)).l2CondNumber /
          ((1 / 2 : ℝ) * (rcyl / raux) ^ (N + 1)))
      atTop (𝓝 1) := by
  have hrcyl : 0 < rcyl := lt_trans hraux hlt
  set b : ℝ := raux / rcyl
  have hb0 : 0 < b := div_pos hraux hrcyl
  have hb1 : b < 1 := (div_lt_one hrcyl).mpr hlt
  have hhb : |b| < 1 := by rw [abs_of_pos hb0]; exact hb1
  have heq : (fun N : ℕ ↦
      (Matrix.rowCirculant (extBoundedSysFirstRow (N + 2) rcyl raux)).l2CondNumber /
        ((1 / 2 : ℝ) * (rcyl / raux) ^ (N + 1))) =
      fun N : ℕ ↦ 1 + b ^ N := by
    funext N
    rw [l2CondNumber_extBoundedSys_eq (by omega : 2 ≤ N + 2) hraux hlt]
    change ((b ^ (N + 2 - 1) + b) / (2 * b ^ (N + 2))) / ((1 / 2) * (rcyl / raux) ^ (N + 1)) =
      1 + b ^ N
    rw [show N + 2 - 1 = N + 1 by omega, show rcyl / raux = b⁻¹ by dsimp only [b]; rw [inv_div],
      inv_pow, show N + 2 = (N + 1) + 1 by omega, pow_succ b (N + 1), pow_succ b N]
    field_simp [hb0.ne', (pow_pos hb0 N).ne']; ring
  rw [heq]
  simpa using tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hhb)

/-- Section 6 (`N = 81`, `\cref{figure_numerical_1}`) intended-domain witness verifying the
unphysical regime (`raux = 5.5 < rcri = 6.4 < rcyl = 8 < rfil = 10`), exact collocation
solvability, `l2CondNumber_extBoundedSys_eq`, and `κ > 4 * 10 ^ 12`. -/
theorem extBoundedMAS_sectionSix_witness :
    let rcyl : ℝ := 8
    let rfil : ℝ := 10
    let raux : ℝ := 11 / 2
    0 < raux ∧ raux < criticalRadius rcyl rfil ∧ criticalRadius rcyl rfil < rcyl ∧
      rcyl < rfil ∧
      (∀ I : ℝ, Matrix.mulVec (Matrix.rowCirculant (extBoundedSysFirstRow 81 rcyl raux))
          (extBoundedCurrent 81 I raux rcyl rfil) = extBoundedSysRhs 81 I rcyl rfil) ∧
      (Matrix.rowCirculant (extBoundedSysFirstRow 81 rcyl raux)).l2CondNumber =
        ((11 / 16 : ℝ) ^ 80 + 11 / 16) / (2 * (11 / 16 : ℝ) ^ 81) ∧
      4 * 10 ^ 12 < (Matrix.rowCirculant (extBoundedSysFirstRow 81 rcyl raux)).l2CondNumber := by
  intro rcyl rfil raux
  have hcri : criticalRadius rcyl rfil = 32 / 5 := by rw [criticalRadius_def]; norm_num [rcyl, rfil]
  have hraux : 0 < raux := by norm_num [raux]
  have h1 : raux < rcyl := by norm_num [raux, rcyl]
  have h2 : rcyl < rfil := by norm_num [rcyl, rfil]
  have hcond : (Matrix.rowCirculant (extBoundedSysFirstRow 81 rcyl raux)).l2CondNumber =
      ((11 / 16 : ℝ) ^ 80 + 11 / 16) / (2 * (11 / 16 : ℝ) ^ 81) := by
    rw [l2CondNumber_extBoundedSys_eq (by omega) hraux h1]
    norm_num [raux, rcyl]
  refine ⟨hraux, by rw [hcri]; norm_num [raux], by rw [hcri]; norm_num [rcyl], h2,
    fun I ↦ (extBoundedSys_eq_iff hraux h1 h2 _).mpr rfl, hcond, ?_⟩
  rw [hcond]
  norm_num

end ConditioningAndCritical

end Papers.arxiv_2404_07914
