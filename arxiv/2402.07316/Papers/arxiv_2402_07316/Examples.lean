module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Zbarsky, "Bounds on Growth and
   Impossibility of Collapse for Point Vortex Systems", arXiv:2402.07316,
   https://arxiv.org/abs/2402.07316. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07316.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Examples and Special Point-Vortex Solutions

Formalization of the concrete examples, relative equilibria, self-similar spiraling solutions,
and non-scaling obstruction from Sections 1 and 2 of `arXiv:2402.07316`:

* **One-vortex systems**: constant trajectories are global solutions, and every solution on a
  convex time interval is constant (`isPointVortexSolOn_one_const`,
  `eq_const_of_isPointVortexSolOn_one`).
* **Two-vortex systems**: co-rotating pair (`isPointVortexSolOn_twoVortexPair`) and translating
  dipole (`isPointVortexSolOn_twoVortexDipole`), linear growth (`norm_sub_twoVortexDipole`) and
  failure of `NoTranslationCondition` (`not_noTranslationCondition_dipole`), constant separation
  (`norm_sub_eq_of_isPointVortexSolOn_two`), and linear/circular orbits
  (`isLinearOrbit_of_isPointVortexSolOn_two`, `isCircularOrbit_of_isPointVortexSolOn_two`).
* **Equilateral three-vortex relative equilibrium**: arbitrary-mass equilateral configurations
  (`equilateralThreeVortex`, `isPointVortexSolOn_equilateralThreeVortex`).
* **Self-similar expansion and collapse**: `selfSimilarMasses = ![1, 1, -(1 / 2)]` and
  `selfSimilarConfig` violate `NoSpiralCondition` while satisfying `NoTranslationCondition`,
  yielding `√t` expansion (`selfSimilarExpandSol`) and finite-time collapse
  (`selfSimilarCollapseSol`, plus reflected collapse via `IsPointVortexSolOn.conj`).
* **Energy obstruction**: when `∑_{i < j} m_i m_j ≠ 0` (including under `NoSpiralCondition` for
  `n ≥ 2`), any self-similar scaling factor is constant (`no_selfSimilar_of_sum_prod_ne_zero`,
  `no_selfSimilar_spiral_ansatz`, `no_selfSimilar_of_noSpiralCondition`).

## Source correspondence

Compiled source `pointvorticesedited.tex` (`arXiv:2402.07316`):
* Section 1 (L151, L155): 1-vortex, 2-vortex orbits, equilateral 3-vortex relative equilibrium.
* Section 2 (`\label{sec:examples}`, L222–236): dipole, self-similar expansion/collapse, and
  energy obstruction when `∑_{i < j} m_i m_j ≠ 0`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_07316

open Filter Function Real Set
open scoped InnerProductSpace Topology

/-! ### Kernel Algebraic Helpers and Conjugation Symmetry -/

section Helpers

private lemma eq_of_hasDerivWithinAt_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {J : Set ℝ} (hJ : Convex ℝ J) (hf : ∀ t ∈ J, HasDerivWithinAt f 0 J t)
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) : f a = f b := by
  have h := hJ.norm_image_sub_le_of_norm_hasDerivWithin_le hf (C := 0) (fun _ _ ↦ by simp) ha hb
  simpa [sub_eq_zero, eq_comm] using h

private lemma vortexKernel_eq_inv_normSq_mul (z : ℂ) :
    vortexKernel z = ((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹ * (Complex.I * z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [vortexKernel_eq_I_div_conj]
    have hmul : (z * star z : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.normSq_eq_norm_sq, Complex.ofReal_pow] using Complex.mul_conj z
    have hzn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hst : (star z : ℂ) ≠ 0 := star_ne_zero.mpr hz
    rw [← hmul]; field_simp

private lemma vortexKernel_conj (z : ℂ) : vortexKernel (star z) = -star (vortexKernel z) := by
  rw [vortexKernel_eq_I_div_conj, vortexKernel_eq_I_div_conj, star_star]
  simp only [Complex.star_def, map_div₀, Complex.conj_I, starRingEnd_self_apply, neg_div, neg_neg]

private lemma vortexKernel_mul_of_real_exp (r θ : ℝ) (z : ℂ) :
    vortexKernel ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * z) =
      ((r : ℂ)⁻¹ * Complex.exp (Complex.I * (θ : ℂ))) * vortexKernel z := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hu_star : star (Complex.exp (Complex.I * (θ : ℂ))) =
        Complex.exp (-Complex.I * (θ : ℂ)) := by
      change (starRingEnd ℂ) (Complex.exp (Complex.I * (θ : ℂ))) = _
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hu_eq : star (Complex.exp (Complex.I * (θ : ℂ))) =
        (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ := by
      rw [hu_star, ← Complex.exp_neg]; congr 1; ring
    have hsr : star (r : ℂ) = (r : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    rw [vortexKernel_eq_I_div_conj, vortexKernel_eq_I_div_conj]
    simp only [star_mul]
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have hexp : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    rw [hsr, hu_eq]
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · have hzs : star z ≠ 0 := star_ne_zero.mpr hz; field_simp

private lemma vortexVelocity_conj {ι : Type*} [Fintype ι] (m : ι → ℝ) (x : ι → ℂ) (j : ι) :
    vortexVelocity (-m) (fun k ↦ star (x k)) j = star (vortexVelocity m x j) := by
  simp only [vortexVelocity_apply, Pi.neg_apply, Complex.real_smul, star_sum, star_mul,
    ← star_sub]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [vortexKernel_conj, Complex.star_def, Complex.conj_ofReal]; push_cast; ring

/-- Complex conjugation symmetry (reflection across the real axis): if $x$ solves the system
for masses $m$, then $t \mapsto \overline{x(t)}$ solves it for $-m$. -/
theorem IsPointVortexSolOn.conj {ι : Type*} [Fintype ι] {m : ι → ℝ} {J : Set ℝ}
    {x : ℝ → ι → ℂ} (hx : IsPointVortexSolOn m J x) :
    IsPointVortexSolOn (-m) J (fun t j ↦ star (x t j)) := by
  rw [isPointVortexSolOn_iff]
  refine ⟨fun t ht j k hjk h ↦ hx.pairwise_ne ht hjk (star_injective h), fun t ht j ↦ ?_⟩
  have hcomp := (Complex.conjCLE.hasFDerivAt).comp_hasDerivWithinAt t (hx.hasDerivWithinAt ht j)
  refine hcomp.congr_deriv ?_
  change star (vortexVelocity m (x t) j) = vortexVelocity (-m) (fun k ↦ star (x t k)) j
  exact (vortexVelocity_conj m (x t) j).symm

/-- Combined reflection and time-reversal symmetry: $t \mapsto \overline{x(t_0 - t)}$ preserves
the masses $m$. -/
theorem IsPointVortexSolOn.conj_reverse {ι : Type*} [Fintype ι] {m : ι → ℝ} {J : Set ℝ}
    {x : ℝ → ι → ℂ} (hx : IsPointVortexSolOn m J x) (t₀ : ℝ) :
    IsPointVortexSolOn m ((fun t ↦ t₀ - t) ⁻¹' J) (fun t j ↦ star (x (t₀ - t) j)) := by
  simpa only [neg_neg] using (hx.reverse t₀).conj

end Helpers

/-! ### Section 1: One-Vortex Stationary Solutions -/

section OneVortex

/-- Any single-vortex configuration has vanishing velocity. -/
theorem vortexVelocity_one_eq_zero (m : Fin 1 → ℝ) (x : Fin 1 → ℂ) (j : Fin 1) :
    vortexVelocity m x j = 0 := by
  rw [vortexVelocity_apply, Finset.univ_unique, Finset.sum_singleton,
    Subsingleton.elim (default : Fin 1) j, sub_self, vortexKernel_zero, smul_zero]

/-- Any constant trajectory of a single vortex is a global point-vortex solution on `univ`. -/
theorem isPointVortexSolOn_one_const (m : Fin 1 → ℝ) (c : ℂ) :
    IsPointVortexSolOn m univ (fun _ _ ↦ c) := by
  rw [isPointVortexSolOn_iff]
  refine ⟨fun _ _ j k hjk ↦ absurd (Subsingleton.elim j k) hjk, fun t _ j ↦ ?_⟩
  rw [vortexVelocity_one_eq_zero]
  exact (hasDerivAt_const t c).hasDerivWithinAt

/-- Every single-vortex solution on a convex time interval is constant. -/
theorem eq_const_of_isPointVortexSolOn_one {m : Fin 1 → ℝ} {J : Set ℝ} (hJ : Convex ℝ J)
    {x : ℝ → Fin 1 → ℂ} (hx : IsPointVortexSolOn m J x) {t₀ t : ℝ} (ht₀ : t₀ ∈ J)
    (ht : t ∈ J) : x t = x t₀ := by
  ext j
  have hderiv : ∀ s ∈ J, HasDerivWithinAt (fun u ↦ x u j) 0 J s := fun s hs ↦ by
    simpa only [vortexVelocity_one_eq_zero] using hx.hasDerivWithinAt hs j
  exact eq_of_hasDerivWithinAt_zero hJ hderiv ht ht₀

end OneVortex

/-! ### Sections 1 & 2: Two-Vortex Circular Orbits, Linear Orbits, and Dipole Growth -/

section TwoVortex

/-- The co-rotating antipodal pair `TauCeti.PDE.twoVortexPair (2 * π * m) R` solves the equal-mass
two-vortex system `(m, m)` on all of `ℝ`. -/
theorem isPointVortexSolOn_twoVortexPair (m : ℝ) {R : ℝ} (hR : 0 < R) :
    IsPointVortexSolOn (fun _ : Fin 2 ↦ m) univ
      (TauCeti.PDE.twoVortexPair (2 * Real.pi * m) R) :=
  isPointVortexSolOn_iff_kirchhoff.mpr
    (TauCeti.PDE.isKirchhoffVortexTrajectoryOn_twoVortexPair (2 * Real.pi * m) hR)

/-- Each vortex in `twoVortexPair` stays on the circle of radius `R` around the origin. -/
theorem norm_twoVortexPair (γ : ℝ) {R : ℝ} (hR : 0 < R) (t : ℝ) (j : Fin 2) :
    ‖TauCeti.PDE.twoVortexPair γ R t j‖ = R := by
  fin_cases j <;> simp [norm_circleMap_zero, abs_of_pos hR]

/-- The counter-rotating translating dipole `TauCeti.PDE.twoVortexDipole (2 * π * m) R` solves
the opposite-mass two-vortex system `(m, -m)` on all of `ℝ`. -/
theorem isPointVortexSolOn_twoVortexDipole (m : ℝ) {R : ℝ} (hR : 0 < R) :
    IsPointVortexSolOn ![m, -m] univ (TauCeti.PDE.twoVortexDipole (2 * Real.pi * m) R) := by
  rw [isPointVortexSolOn_iff_kirchhoff]
  have hΓ : (fun k : Fin 2 ↦ 2 * Real.pi * (![m, -m] : Fin 2 → ℝ) k) =
      ![2 * Real.pi * m, -(2 * Real.pi * m)] := by
    ext k; fin_cases k <;> simp [mul_neg]
  rw [hΓ]
  exact TauCeti.PDE.isKirchhoffVortexTrajectoryOn_twoVortexDipole (2 * Real.pi * m) hR

/-- Exact linear displacement formula for the translating dipole:
`‖z_j(t) - z_j(0)‖ = (|m| / (2 * R)) * |t|`. -/
theorem norm_sub_twoVortexDipole (m : ℝ) {R : ℝ} (hR : 0 < R) (t : ℝ) (j : Fin 2) :
    ‖TauCeti.PDE.twoVortexDipole (2 * Real.pi * m) R t j -
        TauCeti.PDE.twoVortexDipole (2 * Real.pi * m) R 0 j‖ =
      (|m| / (2 * R)) * |t| := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hR' : R ≠ 0 := hR.ne'
  have hdiff : Complex.ofReal (2 * Real.pi * m * t / (4 * Real.pi * R)) -
      Complex.ofReal (2 * Real.pi * m * 0 / (4 * Real.pi * R)) =
      Complex.ofReal (m * t / (2 * R)) := by
    rw [mul_zero, zero_div, Complex.ofReal_zero, sub_zero]; congr 1; field_simp; ring
  have hnorm : ‖Complex.ofReal (m * t / (2 * R))‖ = (|m| / (2 * R)) * |t| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * R)]
    ring
  fin_cases j
  · change ‖TauCeti.PDE.twoVortexDipole (2 * Real.pi * m) R t 0 -
        TauCeti.PDE.twoVortexDipole (2 * Real.pi * m) R 0 0‖ = _
    simp only [TauCeti.PDE.twoVortexDipole_apply_zero]
    exact (congrArg norm (by linear_combination hdiff)).trans hnorm
  · change ‖TauCeti.PDE.twoVortexDipole (2 * Real.pi * m) R t 1 -
        TauCeti.PDE.twoVortexDipole (2 * Real.pi * m) R 0 1‖ = _
    simp only [TauCeti.PDE.twoVortexDipole_apply_one]
    exact (congrArg norm (by linear_combination hdiff)).trans hnorm

/-- A dipole `(m, -m)` fails `NoTranslationCondition`. -/
theorem not_noTranslationCondition_dipole (m : ℝ) : ¬ NoTranslationCondition ![m, -m] := by
  intro h; rw [noTranslationCondition_iff] at h
  exact h Finset.univ Finset.univ_nonempty (by simp [Fin.sum_univ_two])

/-- In any two-vortex solution on a convex time interval, the inter-vortex distance
`‖x t 0 - x t 1‖` is constant in time. -/
theorem norm_sub_eq_of_isPointVortexSolOn_two {m : Fin 2 → ℝ} {J : Set ℝ} (hJ : Convex ℝ J)
    {x : ℝ → Fin 2 → ℂ} (hx : IsPointVortexSolOn m J x) {t₀ t : ℝ} (ht₀ : t₀ ∈ J)
    (ht : t ∈ J) : ‖x t 0 - x t 1‖ = ‖x t₀ 0 - x t₀ 1‖ := by
  have hderiv : ∀ s ∈ J, HasDerivWithinAt (fun u ↦ ‖x u 0 - x u 1‖ ^ 2) 0 J s := fun s hs ↦ by
    have hdsub : HasDerivWithinAt (fun u ↦ x u 0 - x u 1)
        ((m 0 + m 1) • vortexKernel (x s 0 - x s 1)) J s := by
      refine ((hx.hasDerivWithinAt hs 0).fun_sub (hx.hasDerivWithinAt hs 1)).congr_deriv ?_
      simp only [vortexVelocity_apply, Fin.sum_univ_two, sub_self, vortexKernel_zero, smul_zero,
        zero_add, add_zero]
      rw [vortexKernel_sub_comm (x s 1) (x s 0), smul_neg, sub_neg_eq_add, ← add_smul,
        add_comm (m 1) (m 0)]
    have hnorm2 : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2) (2 • innerSL ℝ (x s 0 - x s 1))
        (x s 0 - x s 1) := by
      simpa only [id_eq, one_apply_eq_self, one_smul, ContinuousLinearMap.comp_id] using
        (hasFDerivAt_id (x s 0 - x s 1)).norm_sq
    refine (hnorm2.comp_hasDerivWithinAt s hdsub).congr_deriv ?_
    simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
      real_inner_smul_right, inner_self_vortexKernel, mul_zero]
  have hsq := eq_of_hasDerivWithinAt_zero hJ hderiv ht ht₀
  have h0 : 0 ≤ ‖x t 0 - x t 1‖ := norm_nonneg _
  have h1 : 0 ≤ ‖x t₀ 0 - x t₀ 1‖ := norm_nonneg _
  nlinarith

/-- Any two-vortex solution on a convex time interval with zero total mass `m 0 + m 1 = 0`
follows a uniform linear orbit. -/
theorem isLinearOrbit_of_isPointVortexSolOn_two {m : Fin 2 → ℝ} (hm : m 0 + m 1 = 0)
    {J : Set ℝ} (hJ : Convex ℝ J) {x : ℝ → Fin 2 → ℂ} (hx : IsPointVortexSolOn m J x)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) (j : Fin 2) :
    x t j = x t₀ j + (t - t₀) • vortexVelocity m (x t₀) j := by
  have hm1 : m 1 = -m 0 := by linarith
  have hvel : ∀ s ∈ J, vortexVelocity m (x s) j = vortexVelocity m (x t₀) j := fun s hs ↦ by
    rcases eq_or_ne (m 0) 0 with hm0 | hm0
    · have hm1z : m 1 = 0 := by linarith
      simp [vortexVelocity_apply, Fin.sum_univ_two, hm0, hm1z]
    · have himp := hx.linearImpulse_eq hJ hs ht₀
      simp only [linearImpulse_apply, Fin.sum_univ_two, hm1, neg_smul, ← sub_eq_add_neg,
        ← smul_sub] at himp
      have hdiff : x s 0 - x s 1 = x t₀ 0 - x t₀ 1 := smul_right_injective ℂ hm0 himp
      have hdiff' : x s 1 - x s 0 = x t₀ 1 - x t₀ 0 := by linear_combination -hdiff
      fin_cases j
      · change vortexVelocity m (x s) 0 = vortexVelocity m (x t₀) 0
        simp only [vortexVelocity_apply, Fin.sum_univ_two, sub_self, vortexKernel_zero,
          smul_zero, zero_add]
        rw [hdiff]
      · change vortexVelocity m (x s) 1 = vortexVelocity m (x t₀) 1
        simp only [vortexVelocity_apply, Fin.sum_univ_two, sub_self, vortexKernel_zero,
          smul_zero, add_zero]
        rw [hdiff']
  have hderiv : ∀ s ∈ J,
      HasDerivWithinAt (fun u ↦ x u j - (u - t₀) • vortexVelocity m (x t₀) j) 0 J s :=
    fun s hs ↦ by
      have hid : HasDerivWithinAt (fun u : ℝ ↦ u - t₀) 1 J s :=
        ((hasDerivAt_id s).sub_const t₀).hasDerivWithinAt
      have hline : HasDerivWithinAt (fun u : ℝ ↦ (u - t₀) • vortexVelocity m (x t₀) j)
          (vortexVelocity m (x t₀) j) J s := by
        simpa only [one_smul] using hid.smul_const (vortexVelocity m (x t₀) j)
      have hxs := (hx.hasDerivWithinAt hs j).congr_deriv (hvel s hs)
      simpa only [sub_self] using hxs.fun_sub hline
  have heq := eq_of_hasDerivWithinAt_zero hJ hderiv ht ht₀
  simp only [sub_self, zero_smul, sub_zero] at heq
  exact eq_add_of_sub_eq heq

/-- Any two-vortex solution on a convex time interval with nonzero total mass `m 0 + m 1 ≠ 0`
moves on exact circular orbits centered at `centerOfMass m (x t₀)`. -/
theorem isCircularOrbit_of_isPointVortexSolOn_two {m : Fin 2 → ℝ} (hm : m 0 + m 1 ≠ 0)
    {J : Set ℝ} (hJ : Convex ℝ J) {x : ℝ → Fin 2 → ℂ} (hx : IsPointVortexSolOn m J x)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) (j : Fin 2) :
    x t j = centerOfMass m (x t₀) +
      Complex.exp (Complex.I * (((m 0 + m 1) / ‖x t₀ 0 - x t₀ 1‖ ^ 2 * (t - t₀) : ℝ) : ℂ)) *
        (x t₀ j - centerOfMass m (x t₀)) := by
  let L : ℝ := ‖x t₀ 0 - x t₀ 1‖
  let ω : ℝ := (m 0 + m 1) / L ^ 2
  have hne₀ : x t₀ 0 - x t₀ 1 ≠ 0 := sub_ne_zero.mpr (hx.pairwise_ne ht₀ (by decide))
  have hL2 : (L : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hne₀).ne')
  have hsep : ∀ s ∈ J, ‖x s 0 - x s 1‖ = L :=
    fun s hs ↦ norm_sub_eq_of_isPointVortexSolOn_two hJ hx ht₀ hs
  have hdiff_eq : x t 0 - x t 1 =
      Complex.exp (Complex.I * ((ω * (t - t₀) : ℝ) : ℂ)) * (x t₀ 0 - x t₀ 1) := by
    have hderiv : ∀ s ∈ J, HasDerivWithinAt
        (fun u ↦ Complex.exp (-Complex.I * ((ω * (u - t₀) : ℝ) : ℂ)) * (x u 0 - x u 1))
        0 J s := fun s hs ↦ by
      have hid : HasDerivAt (fun u : ℝ ↦ u - t₀) 1 s := (hasDerivAt_id s).sub_const t₀
      have hlin : HasDerivAt (fun u : ℝ ↦ ω * (u - t₀)) ω s := by
        simpa only [mul_one] using hid.const_mul ω
      have harg : HasDerivWithinAt (fun u : ℝ ↦ -Complex.I * ((ω * (u - t₀) : ℝ) : ℂ))
          (-Complex.I * (ω : ℂ)) J s := by
        simpa only [Function.comp_def] using
          (hlin.ofReal_comp.const_mul (-Complex.I)).hasDerivWithinAt
      have hexp : HasDerivWithinAt
          (fun u : ℝ ↦ Complex.exp (-Complex.I * ((ω * (u - t₀) : ℝ) : ℂ)))
          (Complex.exp (-Complex.I * ((ω * (s - t₀) : ℝ) : ℂ)) * (-Complex.I * (ω : ℂ)))
          J s :=
        (Complex.hasDerivAt_exp _).comp_hasDerivWithinAt s harg
      have hsub : HasDerivWithinAt (fun u ↦ x u 0 - x u 1)
          (Complex.I * (ω : ℂ) * (x s 0 - x s 1)) J s := by
        have hdsub : HasDerivWithinAt (fun u ↦ x u 0 - x u 1)
            ((m 0 + m 1) • vortexKernel (x s 0 - x s 1)) J s := by
          refine ((hx.hasDerivWithinAt hs 0).fun_sub (hx.hasDerivWithinAt hs 1)).congr_deriv ?_
          simp only [vortexVelocity_apply, Fin.sum_univ_two, sub_self, vortexKernel_zero,
            smul_zero, zero_add, add_zero]
          rw [vortexKernel_sub_comm (x s 1) (x s 0), smul_neg, sub_neg_eq_add, ← add_smul,
            add_comm (m 1) (m 0)]
        refine hdsub.congr_deriv ?_
        rw [vortexKernel_eq_inv_normSq_mul, hsep s hs, Complex.real_smul]
        simp only [ω]; push_cast; field_simp
      refine (hexp.fun_mul hsub).congr_deriv ?_; ring
    have heq := eq_of_hasDerivWithinAt_zero hJ hderiv ht ht₀
    simp only [sub_self, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul] at heq
    have hmul := congrArg (fun z ↦ Complex.exp (Complex.I * ((ω * (t - t₀) : ℝ) : ℂ)) * z) heq
    rw [← mul_assoc, ← Complex.exp_add] at hmul
    have hadd : Complex.I * ((ω * (t - t₀) : ℝ) : ℂ) +
        -Complex.I * ((ω * (t - t₀) : ℝ) : ℂ) = 0 := by ring
    simpa only [hadd, Complex.exp_zero, one_mul] using hmul
  have hsumc : (m 0 : ℂ) + (m 1 : ℂ) ≠ 0 := by exact_mod_cast hm
  have hsplit : ∀ s ∈ J,
      (m 0 + m 1 : ℂ) * (x s 0 - centerOfMass m (x t₀)) = (m 1 : ℂ) * (x s 0 - x s 1) ∧
      (m 0 + m 1 : ℂ) * (x s 1 - centerOfMass m (x t₀)) = -(m 0 : ℂ) * (x s 0 - x s 1) := by
    intro s hs
    have hcms := hx.centerOfMass_eq hJ hs ht₀
    conv_lhs at hcms =>
      rw [centerOfMass_apply, linearImpulse_apply]
      simp only [Fin.sum_univ_two, Complex.real_smul]
    have himp : (m 0 : ℂ) * x s 0 + (m 1 : ℂ) * x s 1 =
        ((m 0 : ℂ) + (m 1 : ℂ)) * centerOfMass m (x t₀) := by
      rw [← hcms]; push_cast; field_simp
    constructor <;> linear_combination himp
  let u : ℂ := Complex.exp (Complex.I * ((ω * (t - t₀) : ℝ) : ℂ))
  have hdiff_u : x t 0 - x t 1 = u * (x t₀ 0 - x t₀ 1) := hdiff_eq
  fin_cases j
  · change x t 0 = centerOfMass m (x t₀) + u * (x t₀ 0 - centerOfMass m (x t₀))
    have hid : ((m 0 : ℂ) + (m 1 : ℂ)) *
        (x t 0 - centerOfMass m (x t₀) - u * (x t₀ 0 - centerOfMass m (x t₀))) = 0 := by
      linear_combination (hsplit t ht).1 + (m 1 : ℂ) * hdiff_u - u * (hsplit t₀ ht₀).1
    linear_combination (mul_eq_zero.mp hid).resolve_left hsumc
  · change x t 1 = centerOfMass m (x t₀) + u * (x t₀ 1 - centerOfMass m (x t₀))
    have hid : ((m 0 : ℂ) + (m 1 : ℂ)) *
        (x t 1 - centerOfMass m (x t₀) - u * (x t₀ 1 - centerOfMass m (x t₀))) = 0 := by
      linear_combination (hsplit t ht).2 - (m 0 : ℂ) * hdiff_u - u * (hsplit t₀ ht₀).2
    linear_combination (mul_eq_zero.mp hid).resolve_left hsumc

end TwoVortex

/-! ### Section 1: Arbitrary-Mass Equilateral Three-Vortex Relative Equilibrium -/

section EquilateralThreeVortex

/-- Relative-equilibrium trajectory for three vortices at vertices `a` of an equilateral triangle
of side length `L`: uniform translation if `∑ m i = 0`, and rigid rotation about `centerOfMass`
with angular speed `(∑ m i) / L^2` if `∑ m i ≠ 0`. -/
def equilateralThreeVortex (m : Fin 3 → ℝ) (a : Fin 3 → ℂ) (L : ℝ) (t : ℝ) : Fin 3 → ℂ :=
  if ∑ i, m i = 0 then
    fun j ↦ a j - (t : ℂ) * (Complex.I / (L : ℂ) ^ 2 * linearImpulse m a)
  else
    fun j ↦ centerOfMass m a +
      Complex.exp (Complex.I * (((∑ i, m i) / L ^ 2 * t : ℝ) : ℂ)) * (a j - centerOfMass m a)

/-- Definitional unfolding of `equilateralThreeVortex`. -/
theorem equilateralThreeVortex_def (m : Fin 3 → ℝ) (a : Fin 3 → ℂ) (L : ℝ) (t : ℝ) :
    equilateralThreeVortex m a L t =
      if ∑ i, m i = 0 then
        fun j ↦ a j - (t : ℂ) * (Complex.I / (L : ℂ) ^ 2 * linearImpulse m a)
      else
        fun j ↦ centerOfMass m a +
          Complex.exp (Complex.I * (((∑ i, m i) / L ^ 2 * t : ℝ) : ℂ)) *
            (a j - centerOfMass m a) := by rfl

/-- Evaluation of `equilateralThreeVortex` when `∑ i, m i = 0`. -/
theorem equilateralThreeVortex_of_sum_eq_zero {m : Fin 3 → ℝ} (hm : ∑ i, m i = 0)
    (a : Fin 3 → ℂ) (L : ℝ) (t : ℝ) (j : Fin 3) :
    equilateralThreeVortex m a L t j =
      a j - (t : ℂ) * (Complex.I / (L : ℂ) ^ 2 * linearImpulse m a) := by
  simp [equilateralThreeVortex_def, hm]

/-- Evaluation of `equilateralThreeVortex` when `∑ i, m i ≠ 0`. -/
theorem equilateralThreeVortex_of_sum_ne_zero {m : Fin 3 → ℝ} (hm : ∑ i, m i ≠ 0)
    (a : Fin 3 → ℂ) (L : ℝ) (t : ℝ) (j : Fin 3) :
    equilateralThreeVortex m a L t j =
      centerOfMass m a +
        Complex.exp (Complex.I * (((∑ i, m i) / L ^ 2 * t : ℝ) : ℂ)) *
          (a j - centerOfMass m a) := by
  simp [equilateralThreeVortex_def, hm]

/-- At `t = 0`, `equilateralThreeVortex m a L 0 = a`. -/
@[simp, grind =]
theorem equilateralThreeVortex_zero (m : Fin 3 → ℝ) (a : Fin 3 → ℂ) (L : ℝ) :
    equilateralThreeVortex m a L 0 = a := by
  ext j
  by_cases hm : ∑ i, m i = 0
  · simp [equilateralThreeVortex_of_sum_eq_zero hm]
  · simp [equilateralThreeVortex_of_sum_ne_zero hm]

/-- The equilateral side length `L` is preserved at all times `t` along
`equilateralThreeVortex m a L`. -/
theorem equilateralThreeVortex_norm_sub {m : Fin 3 → ℝ} {a : Fin 3 → ℂ} {L : ℝ}
    (heq : ∀ j k : Fin 3, j ≠ k → ‖a j - a k‖ = L) (t : ℝ) {j k : Fin 3} (hjk : j ≠ k) :
    ‖equilateralThreeVortex m a L t j - equilateralThreeVortex m a L t k‖ = L := by
  by_cases hm : ∑ i, m i = 0
  · simp only [equilateralThreeVortex_of_sum_eq_zero hm, sub_sub_sub_cancel_right]
    exact heq j k hjk
  · simp only [equilateralThreeVortex_of_sum_ne_zero hm]
    have hsub :
        (centerOfMass m a +
          Complex.exp (Complex.I * (((∑ i, m i) / L ^ 2 * t : ℝ) : ℂ)) *
            (a j - centerOfMass m a)) -
        (centerOfMass m a +
          Complex.exp (Complex.I * (((∑ i, m i) / L ^ 2 * t : ℝ) : ℂ)) *
            (a k - centerOfMass m a)) =
        Complex.exp (Complex.I * (((∑ i, m i) / L ^ 2 * t : ℝ) : ℂ)) * (a j - a k) := by ring
    rw [hsub, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    exact heq j k hjk

private lemma vortexVelocity_equilateral {m : Fin 3 → ℝ} {b : Fin 3 → ℂ} {L : ℝ}
    (heq : ∀ j k : Fin 3, j ≠ k → ‖b j - b k‖ = L) (j : Fin 3) :
    vortexVelocity m b j =
      (Complex.I / (L : ℂ) ^ 2) * (((∑ k : Fin 3, m k : ℝ) : ℂ) * b j - linearImpulse m b) := by
  rw [vortexVelocity_apply]
  have hterm : ∀ k : Fin 3,
      m k • vortexKernel (b j - b k) = (Complex.I / (L : ℂ) ^ 2) * ((m k : ℂ) * (b j - b k)) :=
    fun k ↦ by
      rcases eq_or_ne j k with rfl | hjk
      · simp
      · rw [vortexKernel_eq_inv_normSq_mul, heq j k hjk, Complex.real_smul]; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, mul_sub]
  simp only [linearImpulse_apply, Complex.real_smul, Finset.sum_sub_distrib, ← Finset.sum_mul]
  push_cast; rw [mul_sub]

/-- **Three-vortex equilateral triangle relative equilibrium**: for any masses `m : Fin 3 → ℝ`
and any equilateral triangle `a : Fin 3 → ℂ` of side length `L > 0`,
`equilateralThreeVortex m a L` solves the point-vortex ODE on `univ`. -/
theorem isPointVortexSolOn_equilateralThreeVortex (m : Fin 3 → ℝ) {a : Fin 3 → ℂ} {L : ℝ}
    (hL : 0 < L) (heq : ∀ j k : Fin 3, j ≠ k → ‖a j - a k‖ = L) :
    IsPointVortexSolOn m univ (equilateralThreeVortex m a L) := by
  rw [isPointVortexSolOn_iff]
  refine ⟨fun t _ j k hjk h ↦ ?_, fun t _ j ↦ ?_⟩
  · have hnorm := equilateralThreeVortex_norm_sub (m := m) heq t hjk
    rw [h, sub_self, norm_zero] at hnorm; linarith
  · rw [hasDerivWithinAt_univ]
    have heqt : ∀ u v : Fin 3, u ≠ v →
        ‖equilateralThreeVortex m a L t u - equilateralThreeVortex m a L t v‖ = L :=
      fun u v huv ↦ equilateralThreeVortex_norm_sub heq t huv
    by_cases hm : ∑ i, m i = 0
    · have hlin : HasDerivAt (fun s : ℝ ↦ equilateralThreeVortex m a L s j)
          (-(Complex.I / (L : ℂ) ^ 2 * linearImpulse m a)) t := by
        simp_rw [equilateralThreeVortex_of_sum_eq_zero hm]
        have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
        simpa only [one_mul, zero_sub] using (hasDerivAt_const t (a j)).fun_sub
          (hid.mul_const (Complex.I / (L : ℂ) ^ 2 * linearImpulse m a))
      refine hlin.congr_deriv ?_
      rw [vortexVelocity_equilateral heqt j]
      have himp : linearImpulse m (equilateralThreeVortex m a L t) = linearImpulse m a := by
        simp only [linearImpulse_apply, equilateralThreeVortex_of_sum_eq_zero hm,
          Complex.real_smul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        have hmc : (∑ i : Fin 3, (m i : ℂ)) = 0 := by exact_mod_cast hm
        rw [hmc, zero_mul, sub_zero]
      rw [hm, Complex.ofReal_zero, zero_mul, zero_sub, himp]; ring
    · let ω : ℝ := (∑ i, m i) / L ^ 2
      have hrot : HasDerivAt (fun s : ℝ ↦ equilateralThreeVortex m a L s j)
          ((Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * (Complex.I * (ω : ℂ))) *
            (a j - centerOfMass m a)) t := by
        simp_rw [equilateralThreeVortex_of_sum_ne_zero hm]
        have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
        have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
          simpa only [mul_one] using hid.const_mul ω
        have harg : HasDerivAt (fun s : ℝ ↦ Complex.I * ((ω * s : ℝ) : ℂ))
            (Complex.I * (ω : ℂ)) t := by
          simpa only [Function.comp_def] using hlin.ofReal_comp.const_mul Complex.I
        have hadd := (hasDerivAt_const t (centerOfMass m a)).fun_add
          (((Complex.hasDerivAt_exp _).comp t harg).mul_const (a j - centerOfMass m a))
        simpa only [ω, zero_add, Function.comp_def] using hadd
      refine hrot.congr_deriv ?_
      rw [vortexVelocity_equilateral heqt j]
      have himp : linearImpulse m (equilateralThreeVortex m a L t) =
          ((∑ i, m i : ℝ) : ℂ) * centerOfMass m a := by
        simp only [linearImpulse_apply, equilateralThreeVortex_of_sum_ne_zero hm,
          Complex.real_smul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        have hsum_diff : (∑ k : Fin 3, (m k : ℂ) * (a k - centerOfMass m a)) = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, centerOfMass_apply,
            linearImpulse_apply, Complex.real_smul]
          have hmc : (∑ i, m i : ℂ) ≠ 0 := by exact_mod_cast hm
          push_cast; field_simp; ring
        have hzero : (∑ i : Fin 3, (m i : ℂ) *
            (Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * (a i - centerOfMass m a))) = 0 := by
          calc _ = Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) *
                  ∑ i : Fin 3, (m i : ℂ) * (a i - centerOfMass m a) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
            _ = 0 := by rw [hsum_diff, mul_zero]
        rw [Finset.sum_mul, hzero, add_zero, ← Finset.sum_mul]; push_cast; rfl
      rw [himp, equilateralThreeVortex_of_sum_ne_zero hm]
      have hL2 : (L : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL.ne')
      simp only [ω]; push_cast; field_simp; ring

end EquilateralThreeVortex

/-! ### Section 2: Self-Similar Expanding and Collapsing Three-Vortex Solutions -/

section SelfSimilarThreeVortex

/-- Masses `[1, 1, -1/2]` of the explicit self-similarly spiraling three-vortex system. -/
def selfSimilarMasses : Fin 3 → ℝ := ![1, 1, -(1 / 2)]

/-- Definitional unfolding of `selfSimilarMasses`. -/
theorem selfSimilarMasses_def : selfSimilarMasses = ![1, 1, -(1 / 2)] := by rfl

/-- Mass of vortex `0` in `selfSimilarMasses`. -/
@[simp, grind =]
theorem selfSimilarMasses_apply_zero : selfSimilarMasses 0 = 1 := by rfl

/-- Mass of vortex `1` in `selfSimilarMasses`. -/
@[simp, grind =]
theorem selfSimilarMasses_apply_one : selfSimilarMasses 1 = 1 := by rfl

/-- Mass of vortex `2` in `selfSimilarMasses`. -/
@[simp, grind =]
theorem selfSimilarMasses_apply_two : selfSimilarMasses 2 = -(1 / 2) := by rfl

/-- Negated masses `![-1, -1, 1 / 2]` for the time-reversed collapsing solution. -/
theorem neg_selfSimilarMasses_eq : -selfSimilarMasses = ![-1, -1, 1 / 2] := by
  ext j; fin_cases j <;> simp

/-- Initial positions `[1, -1 + i √2, 2 i √2]` of the self-similar three-vortex system. -/
def selfSimilarConfig : Fin 3 → ℂ :=
  ![1, -1 + Complex.I * Real.sqrt 2, 2 * Complex.I * Real.sqrt 2]

/-- Definitional unfolding of `selfSimilarConfig`. -/
theorem selfSimilarConfig_def :
    selfSimilarConfig = ![1, -1 + Complex.I * Real.sqrt 2, 2 * Complex.I * Real.sqrt 2] := by rfl

/-- Initial position of vortex `0` in `selfSimilarConfig`. -/
@[simp, grind =]
theorem selfSimilarConfig_apply_zero : selfSimilarConfig 0 = 1 := by rfl

/-- Initial position of vortex `1` in `selfSimilarConfig`. -/
@[simp, grind =]
theorem selfSimilarConfig_apply_one :
    selfSimilarConfig 1 = -1 + Complex.I * Real.sqrt 2 := by rfl

/-- Initial position of vortex `2` in `selfSimilarConfig`. -/
@[simp, grind =]
theorem selfSimilarConfig_apply_two :
    selfSimilarConfig 2 = 2 * Complex.I * Real.sqrt 2 := by rfl

/-- The pairwise mass-product sum `∑_{i < j} m_i m_j` vanishes for `selfSimilarMasses`. -/
theorem sum_prod_selfSimilarMasses :
    (∑ i : Fin 3, ∑ j : Fin 3, if i < j then selfSimilarMasses i * selfSimilarMasses j else 0) =
      0 := by
  simp only [Fin.sum_univ_three]; norm_num

/-- Consequently, `selfSimilarMasses` violates `NoSpiralCondition`. -/
theorem not_noSpiralCondition_selfSimilarMasses : ¬ NoSpiralCondition selfSimilarMasses := by
  intro h; rw [noSpiralCondition_iff] at h
  have hsingle := h 3 (fun i ↦ ({i} : Finset (Fin 3))) (by decide)
    (fun i ↦ Finset.singleton_nonempty i) (fun i j hij ↦ Finset.disjoint_singleton.mpr hij)
  simp only [subsetMass_apply, Finset.sum_singleton] at hsingle
  exact hsingle sum_prod_selfSimilarMasses

/-- On the other hand, `selfSimilarMasses` satisfies `NoTranslationCondition`. -/
theorem noTranslationCondition_selfSimilarMasses : NoTranslationCondition selfSimilarMasses := by
  rw [noTranslationCondition_iff]
  intro S hS
  have hcases : ∀ T : Finset (Fin 3), T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {2} ∨
      T = {0, 1} ∨ T = {0, 2} ∨ T = {1, 2} ∨ T = {0, 1, 2} := by decide
  rcases hcases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp at hS
  · simp
  · simp
  · simp
  · simp
  · simp; norm_num
  · simp; norm_num
  · simp; norm_num

private lemma norm_sq_selfSimilarConfig_zero_one :
    ‖selfSimilarConfig 0 - selfSimilarConfig 1‖ ^ 2 = 6 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [selfSimilarConfig_apply_zero, selfSimilarConfig_apply_one, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma norm_sq_selfSimilarConfig_zero_two :
    ‖selfSimilarConfig 0 - selfSimilarConfig 2‖ ^ 2 = 9 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [selfSimilarConfig_apply_zero, selfSimilarConfig_apply_two, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma norm_sq_selfSimilarConfig_one_two :
    ‖selfSimilarConfig 1 - selfSimilarConfig 2‖ ^ 2 = 3 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [selfSimilarConfig_apply_one, selfSimilarConfig_apply_two, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The initial configuration `selfSimilarConfig` is pairwise distinct. -/
theorem pairwise_ne_selfSimilarConfig :
    Pairwise fun j k : Fin 3 ↦ selfSimilarConfig j ≠ selfSimilarConfig k := by
  have hne : ∀ {a b : ℂ}, ‖a - b‖ ^ 2 ≠ 0 → a ≠ b := fun hnz h ↦ by
    rw [h, sub_self, norm_zero] at hnz; exact hnz (by norm_num)
  intro j k hjk
  fin_cases j <;> fin_cases k <;> dsimp at hjk ⊢
  · exact absurd rfl hjk
  · exact hne (by rw [norm_sq_selfSimilarConfig_zero_one]; norm_num)
  · exact hne (by rw [norm_sq_selfSimilarConfig_zero_two]; norm_num)
  · exact (hne (by rw [norm_sq_selfSimilarConfig_zero_one]; norm_num)).symm
  · exact absurd rfl hjk
  · exact hne (by rw [norm_sq_selfSimilarConfig_one_two]; norm_num)
  · exact (hne (by rw [norm_sq_selfSimilarConfig_zero_two]; norm_num)).symm
  · exact (hne (by rw [norm_sq_selfSimilarConfig_one_two]; norm_num)).symm
  · exact absurd rfl hjk

/-- At `selfSimilarConfig`, every vortex velocity equals `(√2 + 5i) / 18` times its position. -/
theorem vortexVelocity_selfSimilarConfig (j : Fin 3) :
    vortexVelocity selfSimilarMasses selfSimilarConfig j =
      ((Real.sqrt 2 + 5 * Complex.I) / 18) * selfSimilarConfig j := by
  have h01 := norm_sq_selfSimilarConfig_zero_one
  have h02 := norm_sq_selfSimilarConfig_zero_two
  have h12 := norm_sq_selfSimilarConfig_one_two
  have h10 : ‖selfSimilarConfig 1 - selfSimilarConfig 0‖ ^ 2 = 6 := by
    simpa only [norm_sub_rev] using h01
  have h20 : ‖selfSimilarConfig 2 - selfSimilarConfig 0‖ ^ 2 = 9 := by
    simpa only [norm_sub_rev] using h02
  have h21 : ‖selfSimilarConfig 2 - selfSimilarConfig 1‖ ^ 2 = 3 := by
    simpa only [norm_sub_rev] using h12
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  fin_cases j
  · dsimp
    rw [vortexVelocity_apply, Fin.sum_univ_three]
    simp only [selfSimilarMasses_apply_zero, selfSimilarMasses_apply_one,
      selfSimilarMasses_apply_two, Complex.real_smul, sub_self,
      vortexKernel_zero, smul_zero, zero_add]
    rw [vortexKernel_eq_inv_normSq_mul, vortexKernel_eq_inv_normSq_mul, h01, h02]
    simp only [selfSimilarConfig_apply_zero, selfSimilarConfig_apply_one,
      selfSimilarConfig_apply_two]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  · dsimp
    rw [vortexVelocity_apply, Fin.sum_univ_three]
    simp only [selfSimilarMasses_apply_zero, selfSimilarMasses_apply_one,
      selfSimilarMasses_apply_two, Complex.real_smul, sub_self,
      vortexKernel_zero, smul_zero]
    rw [vortexKernel_eq_inv_normSq_mul, vortexKernel_eq_inv_normSq_mul, h10, h12]
    simp only [selfSimilarConfig_apply_zero, selfSimilarConfig_apply_one,
      selfSimilarConfig_apply_two]
    push_cast; ring_nf; rw [Complex.I_sq, hsq2]; ring
  · dsimp
    rw [vortexVelocity_apply, Fin.sum_univ_three]
    simp only [selfSimilarMasses_apply_zero, selfSimilarMasses_apply_one,
      selfSimilarMasses_apply_two, Complex.real_smul, sub_self,
      vortexKernel_zero, smul_zero, add_zero]
    rw [vortexKernel_eq_inv_normSq_mul, vortexKernel_eq_inv_normSq_mul, h20, h21]
    simp only [selfSimilarConfig_apply_zero, selfSimilarConfig_apply_one,
      selfSimilarConfig_apply_two]
    push_cast; ring_nf; rw [Complex.I_sq, hsq2]; ring

/-- Explicit self-similarly expanding three-vortex trajectory:
`z_j(t) = √(1 + (√2 / 9) t) • (exp(i (5 / (2 √2)) log(1 + (√2 / 9) t)) * a_j)`. -/
def selfSimilarExpandSol (t : ℝ) (j : Fin 3) : ℂ :=
  Real.sqrt (1 + Real.sqrt 2 / 9 * t) •
    (Complex.exp (Complex.I * ((5 / (2 * Real.sqrt 2) *
      Real.log (1 + Real.sqrt 2 / 9 * t) : ℝ) : ℂ)) * selfSimilarConfig j)

/-- Definitional unfolding of `selfSimilarExpandSol`. -/
theorem selfSimilarExpandSol_def (t : ℝ) (j : Fin 3) :
    selfSimilarExpandSol t j =
      Real.sqrt (1 + Real.sqrt 2 / 9 * t) •
        (Complex.exp (Complex.I * ((5 / (2 * Real.sqrt 2) *
          Real.log (1 + Real.sqrt 2 / 9 * t) : ℝ) : ℂ)) * selfSimilarConfig j) := by rfl

/-- Evaluation formula for `selfSimilarExpandSol`. -/
@[simp, grind =]
theorem selfSimilarExpandSol_apply (t : ℝ) (j : Fin 3) :
    selfSimilarExpandSol t j =
      Real.sqrt (1 + Real.sqrt 2 / 9 * t) •
        (Complex.exp (Complex.I * ((5 / (2 * Real.sqrt 2) *
          Real.log (1 + Real.sqrt 2 / 9 * t) : ℝ) : ℂ)) * selfSimilarConfig j) := by rfl

/-- At `t = 0`, `selfSimilarExpandSol` recovers `selfSimilarConfig`. -/
@[simp, grind =]
theorem selfSimilarExpandSol_zero : selfSimilarExpandSol 0 = selfSimilarConfig := by
  ext j; simp

/-- Exact `√t` scaling of pairwise distances along `selfSimilarExpandSol`. -/
theorem norm_sub_selfSimilarExpandSol (t : ℝ) (i j : Fin 3) :
    ‖selfSimilarExpandSol t i - selfSimilarExpandSol t j‖ =
      Real.sqrt (1 + Real.sqrt 2 / 9 * t) * ‖selfSimilarConfig i - selfSimilarConfig j‖ := by
  simp only [selfSimilarExpandSol_apply, Complex.real_smul, ← mul_sub]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_exp_I_mul_ofReal, one_mul]

/-- Exact `√t` growth of each vortex position along `selfSimilarExpandSol`. -/
theorem norm_selfSimilarExpandSol (t : ℝ) (j : Fin 3) :
    ‖selfSimilarExpandSol t j‖ =
      Real.sqrt (1 + Real.sqrt 2 / 9 * t) * ‖selfSimilarConfig j‖ := by
  simp only [selfSimilarExpandSol_apply, Complex.real_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp_I_mul_ofReal, one_mul]

/-- Asymptotic `~ √t` growth rate: `‖selfSimilarExpandSol t j‖ / √t → √(√2 / 9) * ‖a_j‖`. -/
theorem tendsto_norm_selfSimilarExpandSol_div_sqrt (j : Fin 3) :
    Tendsto (fun t ↦ ‖selfSimilarExpandSol t j‖ / Real.sqrt t) atTop
      (𝓝 (Real.sqrt (Real.sqrt 2 / 9) * ‖selfSimilarConfig j‖)) := by
  have hev : ∀ᶠ t : ℝ in atTop,
      ‖selfSimilarExpandSol t j‖ / Real.sqrt t =
        Real.sqrt (1 / t + Real.sqrt 2 / 9) * ‖selfSimilarConfig j‖ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [norm_selfSimilarExpandSol]
    have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hsplit : Real.sqrt (1 + Real.sqrt 2 / 9 * t) =
        Real.sqrt (1 / t + Real.sqrt 2 / 9) * Real.sqrt t := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 1 / t + Real.sqrt 2 / 9)]
      congr 1; field_simp
    rw [hsplit]; field_simp
  refine (tendsto_congr' hev).mpr ?_
  have hlim : Tendsto (fun t : ℝ ↦ 1 / t + Real.sqrt 2 / 9) atTop (𝓝 (0 + Real.sqrt 2 / 9)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  rw [zero_add] at hlim
  exact (Real.continuous_sqrt.continuousAt.tendsto.comp hlim).mul tendsto_const_nhds

/-- On `Ioi (-9 / √2)`, `selfSimilarExpandSol` solves the point-vortex ODE for
`selfSimilarMasses`. -/
theorem isPointVortexSolOn_selfSimilarExpandSol_Ioi :
    IsPointVortexSolOn selfSimilarMasses (Ioi (-9 / Real.sqrt 2)) selfSimilarExpandSol := by
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  have hpos_on : ∀ t ∈ Ioi (-9 / Real.sqrt 2), 0 < 1 + Real.sqrt 2 / 9 * t := fun t ht ↦ by
    have hmul := mul_lt_mul_of_pos_left (mem_Ioi.mp ht) (by positivity : 0 < Real.sqrt 2 / 9)
    have hval : Real.sqrt 2 / 9 * (-9 / Real.sqrt 2) = -1 := by field_simp
    linarith
  rw [isPointVortexSolOn_iff]
  refine ⟨fun t ht j k hjk h ↦ ?_, fun t ht j ↦ ?_⟩
  · have hnorm := norm_sub_selfSimilarExpandSol t j k
    rw [h, sub_self, norm_zero] at hnorm
    exact mul_ne_zero (Real.sqrt_pos.mpr (hpos_on t ht)).ne'
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (pairwise_ne_selfSimilarConfig hjk))) hnorm.symm
  · have hu_pos := hpos_on t ht
    have hu_ne : 1 + Real.sqrt 2 / 9 * t ≠ 0 := hu_pos.ne'
    let r : ℝ := Real.sqrt (1 + Real.sqrt 2 / 9 * t)
    let θ : ℝ := 5 / (2 * Real.sqrt 2) * Real.log (1 + Real.sqrt 2 / 9 * t)
    have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
    have hr_sq : r ^ 2 = 1 + Real.sqrt 2 / 9 * t := Real.sq_sqrt hu_pos.le
    have hu_deriv : HasDerivAt (fun s : ℝ ↦ 1 + Real.sqrt 2 / 9 * s) (Real.sqrt 2 / 9) t := by
      have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
      simpa only [mul_one, zero_add] using
        (hasDerivAt_const t (1 : ℝ)).fun_add (hid.const_mul (Real.sqrt 2 / 9))
    have hr_deriv : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + Real.sqrt 2 / 9 * s))
        (Real.sqrt 2 / (18 * r)) t := by
      refine ((Real.hasDerivAt_sqrt hu_ne).comp t hu_deriv).congr_deriv ?_
      dsimp only [r]; field_simp; ring
    have hlog_deriv : HasDerivAt (fun s : ℝ ↦ Real.log (1 + Real.sqrt 2 / 9 * s))
        (Real.sqrt 2 / (9 * r ^ 2)) t := by
      refine ((Real.hasDerivAt_log hu_ne).comp t hu_deriv).congr_deriv ?_
      rw [← hr_sq]; field_simp
    have hθ_deriv : HasDerivAt
        (fun s : ℝ ↦ 5 / (2 * Real.sqrt 2) * Real.log (1 + Real.sqrt 2 / 9 * s))
        (5 / (18 * r ^ 2)) t := by
      refine (hlog_deriv.const_mul (5 / (2 * Real.sqrt 2))).congr_deriv ?_; field_simp; ring
    have hexp_deriv :=
      (Complex.hasDerivAt_exp _).comp t (hθ_deriv.ofReal_comp.const_mul Complex.I)
    have hprod_deriv := (hr_deriv.ofReal_comp.fun_mul hexp_deriv).mul_const (selfSimilarConfig j)
    have hd_full : HasDerivAt (fun s ↦ selfSimilarExpandSol s j)
        ((((Real.sqrt 2 / (18 * r) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
          (r : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) *
            (Complex.I * ((5 / (18 * r ^ 2) : ℝ) : ℂ)))) * selfSimilarConfig j) t := by
      simpa only [selfSimilarExpandSol_apply, Complex.real_smul, Function.comp_def,
        mul_assoc] using hprod_deriv
    refine hd_full.hasDerivWithinAt.congr_deriv ?_
    have hvel : vortexVelocity selfSimilarMasses (selfSimilarExpandSol t) j =
        ((r : ℂ)⁻¹ * Complex.exp (Complex.I * (θ : ℂ))) *
          (((Real.sqrt 2 + 5 * Complex.I) / 18) * selfSimilarConfig j) := by
      rw [← vortexVelocity_selfSimilarConfig j, vortexVelocity_apply, vortexVelocity_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [selfSimilarExpandSol_apply, Complex.real_smul, ← mul_sub]
      rw [← mul_assoc, vortexKernel_mul_of_real_exp]; ring
    rw [hvel]
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
    push_cast; field_simp

/-- On `[0, ∞)`, `selfSimilarExpandSol` is a global forward self-similarly expanding
point-vortex solution for `selfSimilarMasses`. -/
theorem isPointVortexSolOn_selfSimilarExpandSol :
    IsPointVortexSolOn selfSimilarMasses (Ici 0) selfSimilarExpandSol :=
  isPointVortexSolOn_selfSimilarExpandSol_Ioi.mono fun _ (ht : 0 ≤ _) ↦
    lt_of_lt_of_le (div_neg_of_neg_of_pos (by norm_num) (by positivity) : -9 / Real.sqrt 2 < 0) ht

/-- Time-reversed self-similarly collapsing trajectory `t ↦ selfSimilarExpandSol (-t)` on
`[0, 9 / √2)`. -/
def selfSimilarCollapseSol (t : ℝ) (j : Fin 3) : ℂ := selfSimilarExpandSol (-t) j

/-- Definitional unfolding of `selfSimilarCollapseSol`. -/
theorem selfSimilarCollapseSol_def (t : ℝ) (j : Fin 3) :
    selfSimilarCollapseSol t j = selfSimilarExpandSol (-t) j := by rfl

/-- Evaluation formula for `selfSimilarCollapseSol`. -/
@[simp, grind =]
theorem selfSimilarCollapseSol_apply (t : ℝ) (j : Fin 3) :
    selfSimilarCollapseSol t j = selfSimilarExpandSol (-t) j := by rfl

/-- At `t = 0`, `selfSimilarCollapseSol` starts at `selfSimilarConfig`. -/
@[simp, grind =]
theorem selfSimilarCollapseSol_zero : selfSimilarCollapseSol 0 = selfSimilarConfig := by
  ext j; simp

/-- Reversing time turns `selfSimilarExpandSol` into a point-vortex solution for
`-selfSimilarMasses = ![-1, -1, 1 / 2]` on `[0, 9 / √2)`. -/
theorem isPointVortexSolOn_selfSimilarCollapseSol :
    IsPointVortexSolOn (-selfSimilarMasses) (Ico 0 (9 / Real.sqrt 2)) selfSimilarCollapseSol := by
  have hrev := isPointVortexSolOn_selfSimilarExpandSol_Ioi.reverse 0
  have hfun : (fun t ↦ selfSimilarExpandSol (0 - t)) = selfSimilarCollapseSol := by
    ext t j; simp [zero_sub]
  rw [hfun] at hrev
  refine hrev.mono fun t ht ↦ ?_
  change -9 / Real.sqrt 2 < 0 - t
  have hneg : (-9 : ℝ) / Real.sqrt 2 = -(9 / Real.sqrt 2) := by ring
  linarith [ht.2]

/-- Reflecting across the real axis and reversing time gives a collapsing solution for
`selfSimilarMasses` on `[0, 9 / √2)`. -/
theorem isPointVortexSolOn_conj_selfSimilarCollapseSol :
    IsPointVortexSolOn selfSimilarMasses (Ico 0 (9 / Real.sqrt 2))
      (fun t j ↦ star (selfSimilarCollapseSol t j)) := by
  simpa only [neg_neg] using isPointVortexSolOn_selfSimilarCollapseSol.conj

/-- Finite-time collapse at `T = 9 / √2`: all inter-vortex distances tend to `0` as
`t → (9 / √2)⁻`. -/
theorem tendsto_norm_sub_selfSimilarCollapseSol (i j : Fin 3) :
    Tendsto (fun t ↦ ‖selfSimilarCollapseSol t i - selfSimilarCollapseSol t j‖)
      (𝓝[<] (9 / Real.sqrt 2)) (𝓝 0) := by
  simp_rw [selfSimilarCollapseSol_apply, norm_sub_selfSimilarExpandSol]
  have hval : 1 + Real.sqrt 2 / 9 * (-(9 / Real.sqrt 2)) = 0 := by
    have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; ring
  have hlin : Tendsto (fun t : ℝ ↦ 1 + Real.sqrt 2 / 9 * (-t)) (𝓝 (9 / Real.sqrt 2)) (𝓝 0) :=
    hval ▸ tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id.neg)
  have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (1 + Real.sqrt 2 / 9 * (-t)))
      (𝓝 (9 / Real.sqrt 2)) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hlin
  exact tendsto_nhdsWithin_of_tendsto_nhds
    (by simpa only [zero_mul] using hsqrt.mul tendsto_const_nhds)

/-- Finite-time collapse of the reflected solution `(t, j) ↦ star (selfSimilarCollapseSol t j)`
with original masses `selfSimilarMasses` as `t → (9 / √2)⁻`. -/
theorem tendsto_norm_sub_conj_selfSimilarCollapseSol (i j : Fin 3) :
    Tendsto (fun t ↦ ‖star (selfSimilarCollapseSol t i) - star (selfSimilarCollapseSol t j)‖)
      (𝓝[<] (9 / Real.sqrt 2)) (𝓝 0) := by
  have hnorm : ∀ t : ℝ, ‖star (selfSimilarCollapseSol t i) - star (selfSimilarCollapseSol t j)‖ =
      ‖selfSimilarCollapseSol t i - selfSimilarCollapseSol t j‖ := fun t ↦ by
    rw [← star_sub, norm_star]
  simp_rw [hnorm]
  exact tendsto_norm_sub_selfSimilarCollapseSol i j

end SelfSimilarThreeVortex

/-! ### Section 2: Energy Obstruction to Self-Similar Scaling -/

section NonScalingObstruction

/-- **Impossibility of non-constant self-similar scaling when `∑_{i < j} m_i m_j ≠ 0`**: by
conservation of `vortexEnergy`, any positive scaling factor `r t` satisfying
`‖x t i - x t j‖ = r t * ‖a i - a j‖` on a convex time set `J` must be constant on `J`. -/
theorem no_selfSimilar_of_sum_prod_ne_zero {n : ℕ} {m : Fin n → ℝ}
    (hm : (∑ i : Fin n, ∑ j : Fin n, if i < j then m i * m j else 0) ≠ 0)
    {a : Fin n → ℂ} (ha : Pairwise fun i j ↦ a i ≠ a j)
    {J : Set ℝ} (hJ : Convex ℝ J) {r : ℝ → ℝ} (hr : ∀ t ∈ J, 0 < r t)
    {x : ℝ → Fin n → ℂ} (hx : IsPointVortexSolOn m J x)
    (hscale : ∀ t ∈ J, ∀ i j : Fin n, ‖x t i - x t j‖ = r t * ‖a i - a j‖) :
    ∀ t₁ ∈ J, ∀ t₂ ∈ J, r t₁ = r t₂ := by
  let S : ℝ := ∑ i : Fin n, ∑ j : Fin n, if i < j then m i * m j else 0
  have henergy : ∀ t ∈ J, vortexEnergy m (x t) = S * Real.log (r t) + vortexEnergy m a := by
    intro t ht
    rw [vortexEnergy_fin_eq, vortexEnergy_fin_eq]
    have hsplit : (∑ i : Fin n, ∑ j : Fin n,
        if i < j then m i * m j * Real.log ‖x t i - x t j‖ else 0) =
        ∑ i : Fin n, ∑ j : Fin n,
          ((if i < j then m i * m j * Real.log (r t) else 0) +
            (if i < j then m i * m j * Real.log ‖a i - a j‖ else 0)) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij
      · have hapos : 0 < ‖a i - a j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ha hij.ne))
        rw [hscale t ht i j, Real.log_mul (hr t ht).ne' hapos.ne']; ring
      · ring
    rw [hsplit]; simp_rw [Finset.sum_add_distrib]; congr 1
    simp only [S, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  intro t₁ ht₁ t₂ ht₂
  have heq := hx.vortexEnergy_eq hJ ht₁ ht₂
  rw [henergy t₁ ht₁, henergy t₂ ht₂] at heq
  have hlog : Real.log (r t₁) = Real.log (r t₂) := mul_left_cancel₀ hm (by linarith)
  have hexp := congrArg Real.exp hlog
  rwa [Real.exp_log (hr t₁ ht₁), Real.exp_log (hr t₂ ht₂)] at hexp

/-- Specialization of `no_selfSimilar_of_sum_prod_ne_zero` to a spiraling-translating ansatz
`x t j = (r t : ℂ) * exp (i θ t) * a j + c t`. -/
theorem no_selfSimilar_spiral_ansatz {n : ℕ} {m : Fin n → ℝ}
    (hm : (∑ i : Fin n, ∑ j : Fin n, if i < j then m i * m j else 0) ≠ 0)
    {a : Fin n → ℂ} (ha : Pairwise fun i j ↦ a i ≠ a j)
    {J : Set ℝ} (hJ : Convex ℝ J) {r θ : ℝ → ℝ} {c : ℝ → ℂ} (hr : ∀ t ∈ J, 0 < r t)
    {x : ℝ → Fin n → ℂ} (hx : IsPointVortexSolOn m J x)
    (hansatz : ∀ t ∈ J, ∀ j : Fin n,
      x t j = (r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)) * a j + c t) :
    ∀ t₁ ∈ J, ∀ t₂ ∈ J, r t₁ = r t₂ := by
  refine no_selfSimilar_of_sum_prod_ne_zero hm ha hJ hr hx fun t ht i j ↦ ?_
  rw [hansatz t ht i, hansatz t ht j]
  have hsub : ((r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)) * a i + c t) -
      ((r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)) * a j + c t) =
      (r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)) * (a i - a j) := by ring
  rw [hsub, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr t ht).le,
    Complex.norm_exp_I_mul_ofReal, mul_one]

/-- For `n ≥ 2`, `NoSpiralCondition m` implies `∑_{i < j} m_i m_j ≠ 0` via singleton
subsets `{i}`. -/
theorem sum_prod_ne_zero_of_noSpiralCondition {n : ℕ} (hn : 2 ≤ n) {m : Fin n → ℝ}
    (hm : NoSpiralCondition m) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j then m i * m j else 0) ≠ 0 := by
  rw [noSpiralCondition_iff] at hm
  have hsingle := hm n (fun i ↦ ({i} : Finset (Fin n))) hn
    (fun i ↦ Finset.singleton_nonempty i) (fun i j hij ↦ Finset.disjoint_singleton.mpr hij)
  simpa only [subsetMass_apply, Finset.sum_singleton] using hsingle

/-- Under `NoSpiralCondition` (with `n ≥ 2`), no non-constant self-similar scaling solution can
exist on any convex time interval. -/
theorem no_selfSimilar_of_noSpiralCondition {n : ℕ} (hn : 2 ≤ n) {m : Fin n → ℝ}
    (hm : NoSpiralCondition m) {a : Fin n → ℂ} (ha : Pairwise fun i j ↦ a i ≠ a j)
    {J : Set ℝ} (hJ : Convex ℝ J) {r : ℝ → ℝ} (hr : ∀ t ∈ J, 0 < r t)
    {x : ℝ → Fin n → ℂ} (hx : IsPointVortexSolOn m J x)
    (hscale : ∀ t ∈ J, ∀ i j : Fin n, ‖x t i - x t j‖ = r t * ‖a i - a j‖) :
    ∀ t₁ ∈ J, ∀ t₂ ∈ J, r t₁ = r t₂ :=
  no_selfSimilar_of_sum_prod_ne_zero (sum_prod_ne_zero_of_noSpiralCondition hn hm) ha hJ hr hx
    hscale

end NonScalingObstruction

end Papers.arxiv_2402_07316

end
