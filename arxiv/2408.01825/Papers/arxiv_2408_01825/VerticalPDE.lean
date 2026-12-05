module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "On a planar random motion with asymptotically correlated components", arXiv:2408.01825,
   https://arxiv.org/abs/2408.01825. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.IntervalFourier
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.TelegraphKernel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2408_01825.InteriorCharFunc
public import Papers.arxiv_2408_01825.InteriorPDE

import PaperLib.Analysis.Calculus.PlanarPartial
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.LinearCombination

/-!
# Section 4 Vertical Occupation Time PDE, Density, and Characteristic Function

Formalization of Section 4 (*Time spent moving in vertical direction*) of Marchione and
Orsingher, *On a planar random motion with asymptotically correlated components*
(`arXiv:2408.01825`):

* Coordinate partial derivatives `partialS`, `partialTimeV`, the first-order directional system
  `SatisfiesVerticalDirSystem`, and its elimination to the
  second-order hyperbolic PDE operator `verticalPdeOp`;
* The vertical occupation density `verticalTimeDensity` (`\label{verticaldistrthm}`, Eq.
  `\label{hdef}`), its pointwise relation to `Real.telegraphKernel`, verification that it
  solves `verticalPdeOp = 0`, its exact `[0, t]` integral, and
  uniqueness of its Bessel linear combination coefficients `(A, B) = (λ, 1)`;
* The vertical characteristic function formula `verticalChfFormula` (Theorem 8,
  Eq. `\label{verticalchf}`), verification of its second-order ODE,
  and the hydrodynamic limits as `λ → +∞`.

## Main declarations

* `Papers.arxiv_2408_01825.partialS`, `Papers.arxiv_2408_01825.partialTimeV`,
  `Papers.arxiv_2408_01825.SatisfiesVerticalDirSystem`,
  `Papers.arxiv_2408_01825.verticalPdeOp`,
  `Papers.arxiv_2408_01825.satisfiesVerticalDirSystem_imp_verticalPde`: Section 4 PDE
  elimination (`\label{verticaldiffeqs}` to `\label{hpde}`).
* `Papers.arxiv_2408_01825.verticalTimeDensity`,
  `Papers.arxiv_2408_01825.verticalTimeDensity_eq_bessel`,
  `Papers.arxiv_2408_01825.verticalTimeDensity_sub_two_mul_telegraphKernel`,
  `Papers.arxiv_2408_01825.verticalTimeDensity_solves_verticalPde`,
  `Papers.arxiv_2408_01825.verticalTimeDensityGen`,
  `Papers.arxiv_2408_01825.integral_verticalTimeDensityGen`,
  `Papers.arxiv_2408_01825.verticalTimeDensity_unique_coeffs`,
  `Papers.arxiv_2408_01825.integral_verticalTimeDensity`: Theorem 7 and normalization integral.
* `Papers.arxiv_2408_01825.verticalChfFormula`,
  `Papers.arxiv_2408_01825.verticalChfFormula_eq_div`,
  `Papers.arxiv_2408_01825.verticalChfFormula_solves_ode`,
  `Papers.arxiv_2408_01825.tendsto_verticalPdeOp_div_lam`,
  `tendsto_verticalChfFormula_hydrodynamic`: Theorem 8, ODE, and hydrodynamic limits.

## Source correspondence

* `MarchioneOrsingher_-_Arxiv.tex` (`arXiv:2408.01825`, Section 4):
  - Eqs. `\label{verticaldiffeqs}`, `\label{hpde}`: `SatisfiesVerticalDirSystem`,
    `verticalPdeOp`, `satisfiesVerticalDirSystem_imp_verticalPde`.
  - Theorem 7, Eqs. `\label{hdef}`, `\label{s(t-s)besselintegral}`: `verticalTimeDensity`,
    `verticalTimeDensity_solves_verticalPde`, `integral_verticalTimeDensityGen`,
    `verticalTimeDensity_unique_coeffs`, `integral_verticalTimeDensity`.
  - Theorem 8, Eqs. `\label{verticalchf}`,
    `\label{gpdelimit}`: `verticalChfFormula`, `verticalChfFormula_eq_div`,
    `verticalChfFormula_solves_ode`, `tendsto_verticalPdeOp_div_lam`,
    `tendsto_verticalChfFormula_hydrodynamic`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology
open scoped ContDiff

namespace Papers.arxiv_2408_01825

/-! ### 1. Vertical first-order system and PDE -/

/-- Partial derivative with respect to the vertical occupation variable `s` on `ℝ × ℝ`. -/
def partialS (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun s ↦ u (s, q.2)) q.1

/-- Definitional unfolding of `partialS`. -/
theorem partialS_def (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partialS u q = deriv (fun s ↦ u (s, q.2)) q.1 := rfl

/-- Partial derivative with respect to the time variable `t` on `ℝ × ℝ`. -/
def partialTimeV (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun t ↦ u (q.1, t)) q.2

/-- Definitional unfolding of `partialTimeV`. -/
theorem partialTimeV_def (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partialTimeV u q = deriv (fun t ↦ u (q.1, t)) q.2 := rfl

/-- First-order system satisfied on an open set `U ⊆ ℝ × ℝ` by the
horizontal-state and vertical-state occupation densities `h_0(s, t)` and `h_1(s, t)`. -/
def SatisfiesVerticalDirSystem (lam : ℝ) (U : Set (ℝ × ℝ)) (h0 h1 : ℝ × ℝ → ℝ) : Prop :=
  ∀ q ∈ U,
    partialTimeV h0 q = lam * (h1 q - h0 q) ∧
      partialTimeV h1 q = -partialS h1 q + lam * (h0 q - h1 q)

/-- Definitional unfolding of `SatisfiesVerticalDirSystem`. -/
theorem satisfiesVerticalDirSystem_def (lam : ℝ) (U : Set (ℝ × ℝ)) (h0 h1 : ℝ × ℝ → ℝ) :
    SatisfiesVerticalDirSystem lam U h0 h1 ↔
      ∀ q ∈ U,
        partialTimeV h0 q = lam * (h1 q - h0 q) ∧
          partialTimeV h1 q = -partialS h1 q + lam * (h0 q - h1 q) := Iff.rfl

/-- Second-order hyperbolic differential operator for the vertical occupation
density `h = h_0 + h_1`: `(∂²/∂t² + ∂²/(∂s ∂t) + 2 λ ∂/∂t + λ ∂/∂s) h`. -/
def verticalPdeOp (lam : ℝ) (h : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  partialTimeV (partialTimeV h) q + partialS (partialTimeV h) q +
    2 * lam * partialTimeV h q + lam * partialS h q

/-- Definitional unfolding of `verticalPdeOp`. -/
theorem verticalPdeOp_def (lam : ℝ) (h : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    verticalPdeOp lam h q =
      partialTimeV (partialTimeV h) q + partialS (partialTimeV h) q +
        2 * lam * partialTimeV h q + lam * partialS h q := rfl

private lemma partialS_eq_partialFst : partialS = _root_.partialFst := rfl

private lemma partialTimeV_eq_partialSnd : partialTimeV = _root_.partialSnd := rfl

/-- Elimination from the first-order directional occupation system to
the second-order hyperbolic PDE for `h = h_0 + h_1`. -/
theorem satisfiesVerticalDirSystem_imp_verticalPde {lam : ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {h0 h1 : ℝ × ℝ → ℝ}
    (hh0 : ContDiffOn ℝ 2 h0 U) (hh1 : ContDiffOn ℝ 2 h1 U)
    (hsys : SatisfiesVerticalDirSystem lam U h0 h1) {q : ℝ × ℝ} (hq : q ∈ U) :
    verticalPdeOp lam (fun x ↦ h0 x + h1 x) q = 0 := by
  rw [verticalPdeOp_def, partialS_eq_partialFst, partialTimeV_eq_partialSnd]
  have hh0_1 : ContDiffOn ℝ 1 h0 U := hh0.of_le (by decide)
  have hh1_1 : ContDiffOn ℝ 1 h1 U := hh1.of_le (by decide)
  have hdt1 : ContDiffOn ℝ 1 (_root_.partialSnd h1) U := hh1.partialSnd hU
  have hds1 : ContDiffOn ℝ 1 (_root_.partialFst h1) U := hh1.partialFst hU
  have heq_t0 : EqOn (_root_.partialSnd h0) (fun x ↦ lam * (h1 x - h0 x)) U :=
    fun x hx ↦ (hsys x hx).1
  have heq_t1 : EqOn (_root_.partialSnd h1)
      (fun x ↦ -_root_.partialFst h1 x + lam * (h0 x - h1 x)) U :=
    fun x hx ↦ (hsys x hx).2
  have heq_sum : EqOn (_root_.partialSnd fun x ↦ h0 x + h1 x)
      (fun x ↦ -_root_.partialFst h1 x) U := by
    intro x hx
    rw [ContDiffOn.partialSnd_add hh0_1 hh1_1 hU hx, heq_t0 hx, heq_t1 hx]
    ring
  have hss1 : _root_.partialFst (_root_.partialFst h1) q =
      -_root_.partialFst (_root_.partialSnd h1) q +
        lam * (_root_.partialFst h0 q - _root_.partialFst h1 q) := by
    have heq_s1 : EqOn (_root_.partialFst h1)
        (fun x ↦ -_root_.partialSnd h1 x + lam * (h0 x - h1 x)) U :=
      fun x hx ↦ by linarith [heq_t1 hx]
    rw [partialFst_congrOn hU hq heq_s1,
      ContDiffOn.partialFst_add hdt1.neg (contDiffOn_const.mul (hh0_1.sub hh1_1)) hU hq,
      partialFst_neg]
    simp only [← smul_eq_mul, partialFst_const_smul]
    rw [ContDiffOn.partialFst_sub hh0_1 hh1_1 hU hq]
  rw [partialSnd_congrOn hU hq heq_sum, partialSnd_neg,
    partialFst_congrOn hU hq heq_sum, partialFst_neg,
    hss1, partialFst_partialSnd_eq_partialSnd_partialFst hU hh1 hq,
    ContDiffOn.partialSnd_add hh0_1 hh1_1 hU hq,
    ContDiffOn.partialFst_add hh0_1 hh1_1 hU hq,
    heq_t0 hq, heq_t1 hq]
  ring

/-! ### 2. Vertical occupation density and `[0, t]` normalization -/

/-- Continuous-part density `h(s, t)` of the vertical occupation time `T(t)` on `s ∈ (0, t)`
(`\label{verticaldistrthm}`, Eq. `\label{hdef}`). -/
def verticalTimeDensity (lam s t : ℝ) : ℝ :=
  Real.exp (-lam * t) *
    (lam * Real.besselI 0 (2 * lam * Real.sqrt (s * (t - s))) +
      deriv (fun τ ↦ Real.besselI 0 (2 * lam * Real.sqrt (s * (τ - s)))) t)

/-- Definitional unfolding of `verticalTimeDensity`. -/
theorem verticalTimeDensity_def (lam s t : ℝ) :
    verticalTimeDensity lam s t =
      Real.exp (-lam * t) *
        (lam * Real.besselI 0 (2 * lam * Real.sqrt (s * (t - s))) +
          deriv (fun τ ↦ Real.besselI 0 (2 * lam * Real.sqrt (s * (τ - s)))) t) := rfl

private lemma hasDerivAt_besselI_zero_mul_sub (lam : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    HasDerivAt (fun τ ↦ Real.besselI 0 (2 * lam * Real.sqrt (s * (τ - s))))
      ((lam * s / Real.sqrt (s * (t - s))) *
        Real.besselI 1 (2 * lam * Real.sqrt (s * (t - s)))) t := by
  have hpos : 0 < s * (t - s) := mul_pos hs (sub_pos.mpr hst)
  have hlin : HasDerivAt (fun τ : ℝ ↦ s * (τ - s)) s t := by
    simpa using ((hasDerivAt_id t).sub_const s).const_mul s
  have harg : HasDerivAt (fun τ : ℝ ↦ 2 * lam * Real.sqrt (s * (τ - s)))
      (lam * s / Real.sqrt (s * (t - s))) t := by
    refine ((hlin.sqrt hpos.ne').const_mul (2 * lam)).congr_deriv ?_
    field_simp [(Real.sqrt_pos.mpr hpos).ne']
  exact ((Real.hasDerivAt_besselI_zero _).comp t harg).congr_deriv (by ring)

/-- Explicit Bessel evaluation of `verticalTimeDensity` on the open interval `0 < s < t`. -/
theorem verticalTimeDensity_eq_bessel (lam : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    verticalTimeDensity lam s t =
      Real.exp (-lam * t) *
        (lam * Real.besselI 0 (2 * lam * Real.sqrt (s * (t - s))) +
          (lam * s / Real.sqrt (s * (t - s))) *
            Real.besselI 1 (2 * lam * Real.sqrt (s * (t - s)))) := by
  rw [verticalTimeDensity_def, (hasDerivAt_besselI_zero_mul_sub lam hs hst).deriv]

/-- Pointwise discrepancy between `verticalTimeDensity lam s t` and the shifted 1D telegraph
kernel `2 * Real.telegraphKernel lam 1 t (2 * s - t)` on `0 < s < t` (vanishing at `s = t / 2`). -/
theorem verticalTimeDensity_sub_two_mul_telegraphKernel (lam : ℝ) {s t : ℝ}
    (hs : 0 < s) (hst : s < t) :
    verticalTimeDensity lam s t - 2 * Real.telegraphKernel lam 1 t (2 * s - t) =
      Real.exp (-lam * t) *
        (lam * (s - t / 2) / Real.sqrt (s * (t - s))) *
        Real.besselI 1 (2 * lam * Real.sqrt (s * (t - s))) := by
  have hpos : 0 < s * (t - s) := mul_pos hs (sub_pos.mpr hst)
  have hrad : Real.sqrt ((1 * t) ^ 2 - (2 * s - t) ^ 2) = 2 * Real.sqrt (s * (t - s)) := by
    rw [show (1 * t) ^ 2 - (2 * s - t) ^ 2 = 4 * (s * (t - s)) by ring,
      Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [verticalTimeDensity_eq_bessel lam hs hst, Real.telegraphKernel_def, hrad]
  have hs_ne : Real.sqrt (s * (t - s)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [show lam / 1 * (2 * Real.sqrt (s * (t - s))) = 2 * lam * Real.sqrt (s * (t - s)) by ring,
    show -(lam * t) = -lam * t by ring]
  field_simp [hs_ne]
  ring

/-- At the midpoint `s = t / 2` (`0 < t`), `verticalTimeDensity` agrees identically with
`2 * Real.telegraphKernel lam 1 t 0`. -/
theorem verticalTimeDensity_midpoint_eq_two_mul_telegraphKernel (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    verticalTimeDensity lam (t / 2) t = 2 * Real.telegraphKernel lam 1 t 0 := by
  have h := verticalTimeDensity_sub_two_mul_telegraphKernel lam (half_pos ht) (half_lt_self ht)
  rw [show 2 * (t / 2) - t = 0 by ring] at h
  simp only [sub_self, mul_zero, zero_div] at h
  linarith

private lemma hasDerivAt_besselI_one {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (Real.besselI 1) (Real.besselI 0 x - (1 / x) * Real.besselI 1 x) x := by
  have hd1 := Real.hasDerivAt_besselI 1 hx
  have hrec := Real.besselI_sub_besselI 1 hx
  norm_num at hrec hd1
  refine hd1.congr_deriv ?_
  field_simp [hx] at hrec ⊢
  linarith

private lemma verticalPdeOp_besselI0_base (lam : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    let W0 : ℝ × ℝ → ℝ := fun q ↦
      Real.exp (-lam * q.2) * Real.besselI 0 (2 * lam * Real.sqrt (q.1 * (q.2 - q.1)))
    verticalPdeOp lam W0 (s, t) = 0 := by
  intro W0
  rcases eq_or_ne lam 0 with rfl | hlam
  · have hW0 : W0 = fun _ ↦ 1 := by ext q; simp [W0]
    simp [verticalPdeOp_def, hW0, partialS_def, partialTimeV_def]
  · rw [verticalPdeOp_def, partialS_eq_partialFst, partialTimeV_eq_partialSnd]
    let Ω : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2}
    have hΩ : IsOpen Ω :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_snd)
    have hq : (s, t) ∈ Ω := ⟨hs, hst⟩
    let Q : ℝ × ℝ → ℝ := fun q ↦ q.1 * (q.2 - q.1)
    let R : ℝ × ℝ → ℝ := fun q ↦ 2 * lam * Real.sqrt (Q q)
    let U : ℝ × ℝ → ℝ := fun q ↦ Real.besselI 0 (R q)
    let E : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-lam * q.2)
    have hQ_pos : ∀ x ∈ Ω, 0 < Q x := fun _ hx ↦ mul_pos hx.1 (sub_pos.mpr hx.2)
    have hR_ne : ∀ x ∈ Ω, R x ≠ 0 := fun x hx ↦
      mul_ne_zero (mul_ne_zero two_ne_zero hlam) (Real.sqrt_pos.mpr (hQ_pos x hx)).ne'
    have hU_t : ∀ x ∈ Ω,
        _root_.partialSnd U x = (lam * x.1 / Real.sqrt (Q x)) * Real.besselI 1 (R x) := fun _ hx ↦
      (hasDerivAt_besselI_zero_mul_sub lam hx.1 hx.2).deriv
    have hU_s : ∀ x ∈ Ω,
        _root_.partialFst U x =
          (lam * (x.2 - 2 * x.1) / Real.sqrt (Q x)) * Real.besselI 1 (R x) := by
      intro x hx
      have hlin : HasDerivAt (fun ξ : ℝ ↦ ξ * (x.2 - ξ)) (x.2 - 2 * x.1) x.1 := by
        refine ((hasDerivAt_id x.1).fun_mul
          ((hasDerivAt_const x.1 x.2).fun_sub (hasDerivAt_id x.1))).congr_deriv ?_
        simp only [id_eq]; ring
      have harg : HasDerivAt (fun ξ : ℝ ↦ 2 * lam * Real.sqrt (ξ * (x.2 - ξ)))
          (lam * (x.2 - 2 * x.1) / Real.sqrt (Q x)) x.1 := by
        refine ((hlin.sqrt (hQ_pos x hx).ne').const_mul (2 * lam)).congr_deriv ?_
        dsimp only [Q]
        rw [show 2 * lam * ((x.2 - 2 * x.1) / (2 * Real.sqrt (x.1 * (x.2 - x.1)))) =
          (2 / 2) * (lam * (x.2 - 2 * x.1) / Real.sqrt (x.1 * (x.2 - x.1))) by ring]
        norm_num
      exact (((Real.hasDerivAt_besselI_zero _).comp x.1 harg).congr_deriv (by ring)).deriv
    have hU_tt : _root_.partialSnd (_root_.partialSnd U) (s, t) =
        (lam * s / Real.sqrt (Q (s, t))) ^ 2 *
            (Real.besselI 0 (R (s, t)) - (1 / R (s, t)) * Real.besselI 1 (R (s, t))) -
          (lam * s ^ 2 / (2 * Q (s, t) * Real.sqrt (Q (s, t)))) * Real.besselI 1 (R (s, t)) := by
      rw [partialSnd_congrOn hΩ hq hU_t, partialSnd_def]
      dsimp only [Q, R]
      have hpos := hQ_pos (s, t) hq
      have hs_pos : 0 < Real.sqrt (s * (t - s)) := Real.sqrt_pos.mpr hpos
      have hQ_t : HasDerivAt (fun τ : ℝ ↦ s * (τ - s)) s t := by
        simpa using ((hasDerivAt_id t).sub_const s).const_mul s
      have hsq_t : HasDerivAt (fun τ : ℝ ↦ Real.sqrt (s * (τ - s)))
          (s / (2 * Real.sqrt (s * (t - s)))) t := hQ_t.sqrt hpos.ne'
      have hR_t : HasDerivAt (fun τ : ℝ ↦ 2 * lam * Real.sqrt (s * (τ - s)))
          (lam * s / Real.sqrt (s * (t - s))) t := by
        refine (hsq_t.const_mul (2 * lam)).congr_deriv ?_
        field_simp [hs_pos.ne']
      have hcoeff : HasDerivAt (fun τ : ℝ ↦ lam * s / Real.sqrt (s * (τ - s)))
          (-(lam * s ^ 2 / (2 * (s * (t - s)) * Real.sqrt (s * (t - s))))) t := by
        refine ((hsq_t.inv hs_pos.ne').const_mul (lam * s)).congr_deriv ?_
        have hsq2 : Real.sqrt (s * (t - s)) ^ 2 = s * (t - s) := Real.sq_sqrt hpos.le
        field_simp [hs_pos.ne', hpos.ne']
        nlinarith [hsq2]
      have hI1 := (hasDerivAt_besselI_one (hR_ne (s, t) hq)).comp t hR_t
      have hprod := hcoeff.fun_mul hI1
      dsimp only [Function.comp_def] at hprod
      rw [hprod.deriv]
      dsimp only [R, Q]
      ring
    have hU_st : _root_.partialFst (_root_.partialSnd U) (s, t) =
        (lam * s / Real.sqrt (Q (s, t))) * (lam * (t - 2 * s) / Real.sqrt (Q (s, t))) *
            (Real.besselI 0 (R (s, t)) - (1 / R (s, t)) * Real.besselI 1 (R (s, t))) +
          (lam * s * t / (2 * Q (s, t) * Real.sqrt (Q (s, t)))) * Real.besselI 1 (R (s, t)) := by
      rw [partialFst_congrOn hΩ hq hU_t, partialFst_def]
      dsimp only [Q, R]
      have hpos := hQ_pos (s, t) hq
      have hs_pos : 0 < Real.sqrt (s * (t - s)) := Real.sqrt_pos.mpr hpos
      have hQ_s : HasDerivAt (fun ξ : ℝ ↦ ξ * (t - ξ)) (t - 2 * s) s := by
        refine ((hasDerivAt_id s).fun_mul
          ((hasDerivAt_const s t).fun_sub (hasDerivAt_id s))).congr_deriv ?_
        simp only [id_eq]; ring
      have hsq_s : HasDerivAt (fun ξ : ℝ ↦ Real.sqrt (ξ * (t - ξ)))
          ((t - 2 * s) / (2 * Real.sqrt (s * (t - s)))) s := hQ_s.sqrt hpos.ne'
      have hR_s : HasDerivAt (fun ξ : ℝ ↦ 2 * lam * Real.sqrt (ξ * (t - ξ)))
          (lam * (t - 2 * s) / Real.sqrt (s * (t - s))) s := by
        refine (hsq_s.const_mul (2 * lam)).congr_deriv ?_
        field_simp [hs_pos.ne']
      have hcoeff : HasDerivAt (fun ξ : ℝ ↦ lam * ξ / Real.sqrt (ξ * (t - ξ)))
          (lam * s * t / (2 * (s * (t - s)) * Real.sqrt (s * (t - s)))) s := by
        have hnum : HasDerivAt (fun ξ : ℝ ↦ lam * ξ) lam s := by
          simpa using (hasDerivAt_id s).const_mul lam
        refine (hnum.div hsq_s hs_pos.ne').congr_deriv ?_
        have hsq2 : Real.sqrt (s * (t - s)) ^ 2 = s * (t - s) := Real.sq_sqrt hpos.le
        field_simp [hs_pos.ne', hpos.ne']
        nlinarith [hsq2]
      have hI1 := (hasDerivAt_besselI_one (hR_ne (s, t) hq)).comp s hR_s
      have hprod := hcoeff.fun_mul hI1
      dsimp only [Function.comp_def] at hprod
      rw [hprod.deriv]
      dsimp only [R, Q]
      ring
    have hW0_t : ∀ x ∈ Ω, _root_.partialSnd W0 x = E x * (_root_.partialSnd U x - lam * U x) := by
      intro x hx
      rw [partialSnd_def]
      have hE : HasDerivAt (fun τ : ℝ ↦ Real.exp (-lam * τ)) (-lam * E x) x.2 := by
        have hlin : HasDerivAt (fun τ : ℝ ↦ -lam * τ) (-lam) x.2 := by
          simpa using (hasDerivAt_id x.2).const_mul (-lam)
        exact ((Real.hasDerivAt_exp _).comp x.2 hlin).congr_deriv (mul_comm _ _)
      have hU1 : HasDerivAt (fun τ : ℝ ↦ U (x.1, τ)) (_root_.partialSnd U x) x.2 :=
        (hasDerivAt_besselI_zero_mul_sub lam hx.1 hx.2).congr_deriv (hU_t x hx).symm
      rw [(hE.fun_mul hU1).deriv]
      dsimp only [E, U]
      ring
    have hW0_s : _root_.partialFst W0 (s, t) = E (s, t) * _root_.partialFst U (s, t) := by
      rw [partialFst_def]
      have hU1 : HasDerivAt (fun ξ : ℝ ↦ U (ξ, t)) (_root_.partialFst U (s, t)) s := by
        have hlin : HasDerivAt (fun ξ : ℝ ↦ ξ * (t - ξ)) (t - 2 * s) s := by
          refine ((hasDerivAt_id s).fun_mul
            ((hasDerivAt_const s t).fun_sub (hasDerivAt_id s))).congr_deriv ?_
          simp only [id_eq]; ring
        have harg : HasDerivAt (fun ξ : ℝ ↦ 2 * lam * Real.sqrt (ξ * (t - ξ)))
            (lam * (t - 2 * s) / Real.sqrt (Q (s, t))) s := by
          refine ((hlin.sqrt (hQ_pos (s, t) hq).ne').const_mul (2 * lam)).congr_deriv ?_
          dsimp only [Q]
          field_simp [(Real.sqrt_pos.mpr (hQ_pos (s, t) hq)).ne']
        exact ((Real.hasDerivAt_besselI_zero _).comp s harg).congr_deriv
          (by rw [hU_s (s, t) hq]; ring)
      rw [(hU1.const_mul (E (s, t))).deriv]
    have hU_sm : ContDiffOn ℝ ∞ U Ω := by
      have hb0 : ContDiff ℝ ∞ (Real.besselI 0) := by
        simpa using Real.contDiff_besselI_int 0
      have hQ_sm : ContDiffOn ℝ ∞ Q Ω :=
        (contDiff_fst.mul (contDiff_snd.sub contDiff_fst)).contDiffOn
      exact hb0.comp_contDiffOn (contDiffOn_const.mul (hQ_sm.sqrt fun x hx ↦ (hQ_pos x hx).ne'))
    have hE_sm : ContDiffOn ℝ ∞ E Ω := (by fun_prop : ContDiff ℝ ∞ E).contDiffOn
    have hU2 : ContDiffOn ℝ 2 U Ω := hU_sm.of_le (by simp)
    have hUt_sm : ContDiffOn ℝ 1 (_root_.partialSnd U) Ω := hU2.partialSnd hΩ
    have hU1 : ContDiffOn ℝ 1 U Ω := hU_sm.of_le (by simp)
    have hE1 : ContDiffOn ℝ 1 E Ω := hE_sm.of_le (by simp)
    have hW0_tt : _root_.partialSnd (_root_.partialSnd W0) (s, t) =
        E (s, t) * (_root_.partialSnd (_root_.partialSnd U) (s, t) -
          2 * lam * _root_.partialSnd U (s, t) + lam ^ 2 * U (s, t)) := by
      have hEt : _root_.partialSnd E (s, t) = -lam * E (s, t) := by
        rw [partialSnd_def]
        have hlin : HasDerivAt (fun τ : ℝ ↦ -lam * τ) (-lam) t := by
          simpa using (hasDerivAt_id t).const_mul (-lam)
        exact (((Real.hasDerivAt_exp _).comp t hlin).congr_deriv (mul_comm _ _)).deriv
      rw [partialSnd_congrOn hΩ hq hW0_t,
        ContDiffOn.partialSnd_mul hE1 (hUt_sm.sub (contDiffOn_const.mul hU1)) hΩ hq,
        ContDiffOn.partialSnd_sub hUt_sm (contDiffOn_const.mul hU1) hΩ hq, hEt]
      simp only [← smul_eq_mul, partialSnd_const_smul]
      simp only [smul_eq_mul]
      ring
    have hW0_st : _root_.partialFst (_root_.partialSnd W0) (s, t) =
        E (s, t) * (_root_.partialFst (_root_.partialSnd U) (s, t) -
          lam * _root_.partialFst U (s, t)) := by
      have hEs : _root_.partialFst E (s, t) = 0 := by simp [partialFst_def, E]
      rw [partialFst_congrOn hΩ hq hW0_t,
        ContDiffOn.partialFst_mul hE1 (hUt_sm.sub (contDiffOn_const.mul hU1)) hΩ hq,
        ContDiffOn.partialFst_sub hUt_sm (contDiffOn_const.mul hU1) hΩ hq, hEs]
      simp only [← smul_eq_mul, partialFst_const_smul]
      simp only [smul_eq_mul]
      ring
    rw [hW0_tt, hW0_st, hW0_t (s, t) hq, hW0_s, hU_tt, hU_st, hU_s (s, t) hq]
    have hpos := hQ_pos (s, t) hq
    have hs_ne : Real.sqrt (Q (s, t)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsq2 : Real.sqrt (Q (s, t)) ^ 2 = Q (s, t) := Real.sq_sqrt hpos.le
    have hQ_eq : Q (s, t) = s * (t - s) := rfl
    have hR_eq : R (s, t) = 2 * lam * Real.sqrt (Q (s, t)) := rfl
    rw [hR_eq]
    field_simp [hlam, hs_ne, hpos.ne']
    rw [show Real.sqrt (Q (s, t)) ^ 3 = Real.sqrt (Q (s, t)) ^ 2 * Real.sqrt (Q (s, t)) by ring,
      hsq2, hQ_eq]
    dsimp only [U, R, Q]
    ring

/-- The vertical occupation density `verticalTimeDensity` solves the second-order PDE
`\label{hpde}` on the open simplex `0 < s < t`. -/
theorem verticalTimeDensity_solves_verticalPde (lam : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    verticalPdeOp lam (fun q ↦ verticalTimeDensity lam q.1 q.2) (s, t) = 0 := by
  rw [verticalPdeOp_def, partialS_eq_partialFst, partialTimeV_eq_partialSnd]
  let Ω : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2}
  have hΩ : IsOpen Ω :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_snd)
  have hq : (s, t) ∈ Ω := ⟨hs, hst⟩
  let W0 : ℝ × ℝ → ℝ := fun q ↦
    Real.exp (-lam * q.2) * Real.besselI 0 (2 * lam * Real.sqrt (q.1 * (q.2 - q.1)))
  have hW0_sm : ContDiffOn ℝ ∞ W0 Ω := by
    have hb0 : ContDiff ℝ ∞ (Real.besselI 0) := by
      simpa using Real.contDiff_besselI_int 0
    have hQ_sm : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ q.1 * (q.2 - q.1)) Ω :=
      (contDiff_fst.mul (contDiff_snd.sub contDiff_fst)).contDiffOn
    have hE_sm : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ Real.exp (-lam * q.2)) Ω :=
      (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ Real.exp (-lam * q.2)).contDiffOn
    exact hE_sm.mul (hb0.comp_contDiffOn (contDiffOn_const.mul
      (hQ_sm.sqrt fun _ hx ↦ (mul_pos hx.1 (sub_pos.mpr hx.2)).ne')))
  have hW0_t : ∀ x ∈ Ω, _root_.partialSnd W0 x =
      -lam * W0 x + Real.exp (-lam * x.2) *
        deriv (fun τ ↦ Real.besselI 0 (2 * lam * Real.sqrt (x.1 * (τ - x.1)))) x.2 := by
    intro x hx
    rw [partialSnd_def]
    have hE : HasDerivAt (fun τ : ℝ ↦ Real.exp (-lam * τ)) (-lam * Real.exp (-lam * x.2)) x.2 := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ -lam * τ) (-lam) x.2 := by
        simpa using (hasDerivAt_id x.2).const_mul (-lam)
      exact ((Real.hasDerivAt_exp _).comp x.2 hlin).congr_deriv (mul_comm _ _)
    have hB : HasDerivAt (fun τ ↦ Real.besselI 0 (2 * lam * Real.sqrt (x.1 * (τ - x.1))))
        (deriv (fun τ ↦ Real.besselI 0 (2 * lam * Real.sqrt (x.1 * (τ - x.1)))) x.2) x.2 :=
      (hasDerivAt_besselI_zero_mul_sub lam hx.1 hx.2).deriv ▸
        hasDerivAt_besselI_zero_mul_sub lam hx.1 hx.2
    rw [(hE.fun_mul hB).deriv]
    dsimp only [W0]
    ring
  have hdens_eq : EqOn (fun q ↦ verticalTimeDensity lam q.1 q.2)
      (fun q ↦ 2 * lam * W0 q + _root_.partialSnd W0 q) Ω := by
    intro x hx
    dsimp only
    rw [verticalTimeDensity_def, hW0_t x hx]
    dsimp only [W0]
    ring
  have hW0_1 : ContDiffOn ℝ 1 W0 Ω := hW0_sm.of_le (by simp)
  have hW0_2 : ContDiffOn ℝ 2 W0 Ω := hW0_sm.of_le (by simp)
  have hW0_3 : ContDiffOn ℝ 3 W0 Ω := hW0_sm.of_le (by simp)
  have hW0_t1 : ContDiffOn ℝ 1 (_root_.partialSnd W0) Ω := hW0_2.partialSnd hΩ
  have hW0_t2 : ContDiffOn ℝ 2 (_root_.partialSnd W0) Ω := hW0_3.partialSnd hΩ
  have hL_W0 : EqOn (verticalPdeOp lam W0) (fun _ ↦ 0) Ω :=
    fun _ hx ↦ verticalPdeOp_besselI0_base lam hx.1 hx.2
  have hL_dtW0 : verticalPdeOp lam (_root_.partialSnd W0) (s, t) = 0 := by
    have h0 : _root_.partialSnd (verticalPdeOp lam W0) (s, t) = 0 := by
      rw [partialSnd_congrOn hΩ hq hL_W0, partialSnd_const]
    have h12 := (hW0_t2.partialSnd hΩ : ContDiffOn ℝ 1 _ Ω).add
      (hW0_t2.partialFst hΩ : ContDiffOn ℝ 1 _ Ω)
    have h123 := h12.add ((contDiffOn_const (c := 2 * lam)).mul hW0_t1)
    have hs1 : ContDiffOn ℝ 1 (_root_.partialFst W0) Ω := hW0_2.partialFst hΩ
    have hL_exp : _root_.partialSnd (verticalPdeOp lam W0) (s, t) =
        verticalPdeOp lam (_root_.partialSnd W0) (s, t) := by
      change _root_.partialSnd (fun x ↦ _root_.partialSnd (_root_.partialSnd W0) x +
          _root_.partialFst (_root_.partialSnd W0) x +
          2 * lam * _root_.partialSnd W0 x + lam * _root_.partialFst W0 x) (s, t) =
        _root_.partialSnd (_root_.partialSnd (_root_.partialSnd W0)) (s, t) +
          _root_.partialFst (_root_.partialSnd (_root_.partialSnd W0)) (s, t) +
          2 * lam * _root_.partialSnd (_root_.partialSnd W0) (s, t) +
          lam * _root_.partialFst (_root_.partialSnd W0) (s, t)
      rw [ContDiffOn.partialSnd_add h123 (contDiffOn_const.mul hs1) hΩ hq,
        ContDiffOn.partialSnd_add h12 (contDiffOn_const.mul hW0_t1) hΩ hq,
        ContDiffOn.partialSnd_add (hW0_t2.partialSnd hΩ) (hW0_t2.partialFst hΩ) hΩ hq,
        partialFst_partialSnd_eq_partialSnd_partialFst hΩ hW0_t2 hq,
        partialFst_partialSnd_eq_partialSnd_partialFst hΩ hW0_2 hq]
      simp only [← smul_eq_mul, partialSnd_const_smul]
    linarith
  have h1_eq : EqOn (_root_.partialSnd fun q ↦ verticalTimeDensity lam q.1 q.2)
      (fun x ↦
        2 * lam * _root_.partialSnd W0 x + _root_.partialSnd (_root_.partialSnd W0) x) Ω := by
    intro x hx
    rw [partialSnd_congrOn hΩ hx hdens_eq,
      ContDiffOn.partialSnd_add (contDiffOn_const.mul hW0_1) hW0_t1 hΩ hx]
    simp only [← smul_eq_mul, partialSnd_const_smul]
  have hs1_eq : EqOn (_root_.partialFst fun q ↦ verticalTimeDensity lam q.1 q.2)
      (fun x ↦
        2 * lam * _root_.partialFst W0 x + _root_.partialFst (_root_.partialSnd W0) x) Ω := by
    intro x hx
    rw [partialFst_congrOn hΩ hx hdens_eq,
      ContDiffOn.partialFst_add (contDiffOn_const.mul hW0_1) hW0_t1 hΩ hx]
    simp only [← smul_eq_mul, partialFst_const_smul]
  rw [partialSnd_congrOn hΩ hq h1_eq,
    ContDiffOn.partialSnd_add (contDiffOn_const.mul hW0_t1) (hW0_t2.partialSnd hΩ) hΩ hq,
    partialFst_congrOn hΩ hq h1_eq,
    ContDiffOn.partialFst_add (contDiffOn_const.mul hW0_t1) (hW0_t2.partialSnd hΩ) hΩ hq,
    h1_eq hq, hs1_eq hq]
  simp only [← smul_eq_mul, partialSnd_const_smul, partialFst_const_smul]
  have hbase := verticalPdeOp_besselI0_base lam hs hst
  dsimp only at hbase
  rw [verticalPdeOp_def, partialS_eq_partialFst, partialTimeV_eq_partialSnd] at hbase hL_dtW0
  simp only [smul_eq_mul]
  linear_combination 2 * lam * hbase + hL_dtW0

/-- Two-parameter Bessel linear combination:
`e^{-λ t} [A I_0(2 λ √(s(t - s))) + B ∂/∂t I_0(2 λ √(s(t - s)))]`. -/
def verticalTimeDensityGen (lam A B s t : ℝ) : ℝ :=
  Real.exp (-lam * t) *
    (A * Real.besselI 0 (2 * lam * Real.sqrt (s * (t - s))) +
      B * deriv (fun τ ↦ Real.besselI 0 (2 * lam * Real.sqrt (s * (τ - s)))) t)

/-- Definitional unfolding of `verticalTimeDensityGen`. -/
theorem verticalTimeDensityGen_def (lam A B s t : ℝ) :
    verticalTimeDensityGen lam A B s t =
      Real.exp (-lam * t) *
        (A * Real.besselI 0 (2 * lam * Real.sqrt (s * (t - s))) +
          B * deriv (fun τ ↦ Real.besselI 0 (2 * lam * Real.sqrt (s * (τ - s)))) t) := rfl

private lemma integral_besselI_one_odd_div_sqrt (a K : ℝ) :
    ∫ u in (-a)..a,
      (u / Real.sqrt (a ^ 2 - u ^ 2)) * Real.besselI 1 (K * Real.sqrt (a ^ 2 - u ^ 2)) = 0 := by
  let g : ℝ → ℝ := fun u ↦
    (u / Real.sqrt (a ^ 2 - u ^ 2)) * Real.besselI 1 (K * Real.sqrt (a ^ 2 - u ^ 2))
  have hneg : ∫ u in (-a)..a, g (-u) = -∫ u in (-a)..a, g u := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [g]
    rw [neg_sq]
    ring
  have hcomp := intervalIntegral.integral_comp_neg (a := -a) (b := a) g
  rw [neg_neg] at hcomp
  linarith

/-- Exact `[0, t]` normalization integral of the two-parameter
Bessel density `verticalTimeDensityGen lam A B s t` for `0 < lam` and `0 < t`. -/
theorem integral_verticalTimeDensityGen {lam : ℝ} (hlam : 0 < lam) (A B : ℝ)
    {t : ℝ} (ht : 0 < t) :
    ∫ s in (0 : ℝ)..t, verticalTimeDensityGen lam A B s t =
      Real.exp (-lam * t) *
        ((B / 2 + A / (2 * lam)) * Real.exp (lam * t) +
          (B / 2 - A / (2 * lam)) * Real.exp (-lam * t) - B) := by
  let a : ℝ := t / 2
  have ha : 0 < a := half_pos ht
  have hcongr : ∫ s in (0 : ℝ)..t, verticalTimeDensityGen lam A B s t =
      ∫ s in (0 : ℝ)..t, Real.exp (-lam * t) *
        (A * Real.besselI 0 (2 * lam * Real.sqrt (s * (t - s))) +
          B * ((lam * s / Real.sqrt (s * (t - s))) *
            Real.besselI 1 (2 * lam * Real.sqrt (s * (t - s))))) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le ht.le]
    filter_upwards [Ioo_ae_eq_Ioc (μ := volume) (a := 0) (b := t)] with s hs hmem
    have hs' : s ∈ Ioo 0 t := hs.mpr hmem
    rw [verticalTimeDensityGen_def, (hasDerivAt_besselI_zero_mul_sub lam hs'.1 hs'.2).deriv]
  rw [hcongr, intervalIntegral.integral_const_mul]
  congr 1
  have hshift := intervalIntegral.integral_comp_add_right
    (fun s : ℝ ↦ A * Real.besselI 0 (2 * lam * Real.sqrt (s * (t - s))) +
      B * ((lam * s / Real.sqrt (s * (t - s))) *
        Real.besselI 1 (2 * lam * Real.sqrt (s * (t - s)))))
    a (a := -a) (b := a)
  rw [show -a + a = 0 by ring, show a + a = t by dsimp [a]; ring] at hshift
  rw [← hshift]
  let f0 : ℝ → ℝ := fun u ↦ A * Real.besselI 0 ((2 * lam) * Real.sqrt (a ^ 2 - u ^ 2))
  let f1 : ℝ → ℝ := fun u ↦ (B / 2) *
    (((2 * lam) * a / Real.sqrt (a ^ 2 - u ^ 2)) *
      Real.besselI 1 ((2 * lam) * Real.sqrt (a ^ 2 - u ^ 2)))
  let f2 : ℝ → ℝ := fun u ↦ (B * lam) *
    ((u / Real.sqrt (a ^ 2 - u ^ 2)) *
      Real.besselI 1 ((2 * lam) * Real.sqrt (a ^ 2 - u ^ 2)))
  have hf0_int : IntervalIntegrable f0 volume (-a) a := by
    have hb0 : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
    exact (by fun_prop : Continuous f0).intervalIntegrable (-a) a
  have hf1_int : IntervalIntegrable f1 volume (-a) a :=
    (Real.intervalIntegrable_besselI_one_div_sqrt a (2 * lam)).const_mul (B / 2)
  have hf2_int : IntervalIntegrable f2 volume (-a) a := by
    have hdom : IntervalIntegrable
        (fun u : ℝ ↦ (|B| / 2) *
          (((2 * lam) * a / Real.sqrt (a ^ 2 - u ^ 2)) *
            Real.besselI 1 ((2 * lam) * Real.sqrt (a ^ 2 - u ^ 2)))) volume (-a) a :=
      (Real.intervalIntegrable_besselI_one_div_sqrt a (2 * lam)).const_mul (|B| / 2)
    refine hdom.mono_fun ?_ ?_
    · have hb1 : Measurable (Real.besselI 1) := by
        simpa using (Real.continuous_besselI_natCast 1).measurable
      have hrad : Measurable fun u : ℝ ↦ Real.sqrt (a ^ 2 - u ^ 2) :=
        (by fun_prop : Continuous fun u : ℝ ↦ Real.sqrt (a ^ 2 - u ^ 2)).measurable
      exact ((measurable_id.div hrad).mul (hb1.comp (measurable_const.mul hrad))).const_mul
        (B * lam) |>.aestronglyMeasurable
    · rw [uIoc_of_le (by linarith : -a ≤ a)]
      refine ae_restrict_of_ae_eq_of_ae_restrict
        (Ioo_ae_eq_Ioc (μ := volume) (a := -a) (b := a)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hau : 0 < a ^ 2 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have hs_pos : 0 < Real.sqrt (a ^ 2 - u ^ 2) := Real.sqrt_pos.mpr hau
      have hI1_pos : 0 < Real.besselI 1 ((2 * lam) * Real.sqrt (a ^ 2 - u ^ 2)) :=
        Real.besselI_pos (by norm_num) (by positivity)
      have hu_abs : |u| ≤ a := abs_le.mpr ⟨hu.1.le, hu.2.le⟩
      have hdom_nonneg : 0 ≤ (|B| / 2) *
          (((2 * lam) * a / Real.sqrt (a ^ 2 - u ^ 2)) *
            Real.besselI 1 ((2 * lam) * Real.sqrt (a ^ 2 - u ^ 2))) :=
        mul_nonneg (by positivity) (mul_nonneg (by positivity) hI1_pos.le)
      calc ‖f2 u‖ = |B| * lam * (|u| / Real.sqrt (a ^ 2 - u ^ 2)) *
              Real.besselI 1 ((2 * lam) * Real.sqrt (a ^ 2 - u ^ 2)) := by
            dsimp only [f2]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hlam,
              abs_of_pos hs_pos, abs_of_pos hI1_pos]
            ring
        _ ≤ |B| * lam * (a / Real.sqrt (a ^ 2 - u ^ 2)) *
              Real.besselI 1 ((2 * lam) * Real.sqrt (a ^ 2 - u ^ 2)) := by gcongr
        _ = ‖(|B| / 2) *
              (((2 * lam) * a / Real.sqrt (a ^ 2 - u ^ 2)) *
                Real.besselI 1 ((2 * lam) * Real.sqrt (a ^ 2 - u ^ 2)))‖ := by
            rw [Real.norm_eq_abs, abs_of_nonneg hdom_nonneg]
            ring
  have hpoint : ∫ u in (-a)..a,
      (A * Real.besselI 0 (2 * lam * Real.sqrt ((u + a) * (t - (u + a)))) +
        B * ((lam * (u + a) / Real.sqrt ((u + a) * (t - (u + a)))) *
          Real.besselI 1 (2 * lam * Real.sqrt ((u + a) * (t - (u + a)))))) =
      ∫ u in (-a)..a, (f0 u + f1 u + f2 u) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hquad : (u + a) * (t - (u + a)) = a ^ 2 - u ^ 2 := by dsimp [a]; ring
    dsimp only [f0, f1, f2]
    rw [hquad]
    ring
  rw [hpoint, intervalIntegral.integral_add (hf0_int.add hf1_int) hf2_int,
    intervalIntegral.integral_add hf0_int hf1_int]
  dsimp only [f0, f1, f2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    Real.integral_besselI_zero_sqrt_sq_sub_sq ha (by positivity : 2 * lam ≠ 0),
    Real.integral_besselI_one_div_sqrt_sq_sub_sq ha (2 * lam),
    integral_besselI_one_odd_div_sqrt a (2 * lam)]
  have h2la : (2 * lam) * a = lam * t := by dsimp [a]; ring
  rw [h2la]
  field_simp [hlam.ne']
  ring

/-- Requiring the `[0, t]` normalization `∫_0^t h(s, t) ds = 1 - e^{-λ t}` for all `t > 0`
uniquely forces `A = λ` and `B = 1` in `verticalTimeDensityGen lam A B s t`. -/
theorem verticalTimeDensity_unique_coeffs {lam A B : ℝ} (hlam : 0 < lam)
    (hmass : ∀ t : ℝ, 0 < t →
      ∫ s in (0 : ℝ)..t, verticalTimeDensityGen lam A B s t = 1 - Real.exp (-lam * t)) :
    A = lam ∧ B = 1 := by
  let c1 : ℝ := B / 2 + A / (2 * lam) - 1
  let c2 : ℝ := B / 2 - A / (2 * lam)
  let c0 : ℝ := 1 - B
  have hpoly : ∀ k : ℕ, 1 ≤ k →
      c1 * (Real.exp 1 ^ k) ^ 2 + c0 * Real.exp 1 ^ k + c2 = 0 := by
    intro k hk
    have ht : 0 < (k : ℝ) / lam := div_pos (by exact_mod_cast hk) hlam
    have h1 := hmass ((k : ℝ) / lam) ht
    rw [integral_verticalTimeDensityGen hlam A B ht] at h1
    have hlt : lam * ((k : ℝ) / lam) = (k : ℝ) := mul_div_cancel₀ _ hlam.ne'
    rw [hlt] at h1
    have hexp_k : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_neg_k : Real.exp (-(k : ℝ)) = (Real.exp 1 ^ k)⁻¹ := by
      rw [Real.exp_neg, hexp_k]
    have h2 : (B / 2 + A / (2 * lam)) * Real.exp (k : ℝ) +
        (B / 2 - A / (2 * lam)) * Real.exp (-(k : ℝ)) - B = Real.exp (k : ℝ) - 1 := by
      have hmul := congrArg (fun x ↦ Real.exp (k : ℝ) * x) h1
      rw [← mul_assoc, ← Real.exp_add, neg_mul, hlt, add_neg_cancel, Real.exp_zero, one_mul,
        mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      exact hmul
    rw [hexp_k, hexp_neg_k] at h2
    have hpow_ne : Real.exp 1 ^ k ≠ 0 := pow_ne_zero k (Real.exp_ne_zero 1)
    dsimp only [c1, c2, c0]
    field_simp [hpow_ne] at h2 ⊢
    linarith
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  set x : ℝ := Real.exp 1
  have hq1 := hpoly 1 (by decide)
  have hq2 := hpoly 2 (by decide)
  have hq3 := hpoly 3 (by decide)
  have hx1 : x ^ 2 - x ≠ 0 := by nlinarith
  have hx2 : x ^ 3 - x ^ 2 ≠ 0 := by
    have : 0 < x ^ 2 * (x - 1) := by positivity
    linarith
  have hx3 : x ^ 3 - x ≠ 0 := by
    have : 0 < x * (x - 1) * (x + 1) := by positivity
    linarith
  have hc1 : c1 = 0 := by
    have hd1 : c1 * (x ^ 2 - x) * (x ^ 2 + x) + c0 * (x ^ 2 - x) = 0 := by
      linear_combination hq2 - hq1
    have hd2 : c1 * (x ^ 3 - x ^ 2) * (x ^ 3 + x ^ 2) + c0 * (x ^ 3 - x ^ 2) = 0 := by
      linear_combination hq3 - hq2
    have hlin1 : c1 * (x ^ 2 + x) + c0 = 0 := mul_right_cancel₀ hx1 (by linear_combination hd1)
    have hlin2 : c1 * (x ^ 3 + x ^ 2) + c0 = 0 := mul_right_cancel₀ hx2 (by linear_combination hd2)
    exact mul_right_cancel₀ hx3 (by linear_combination hlin2 - hlin1)
  have hc0 : c0 = 0 := by
    have h12 : c0 * (x ^ 2 - x) = 0 := by
      linear_combination hq2 - hq1 - hc1 * ((x ^ 2) ^ 2 - x ^ 2)
    exact mul_right_cancel₀ hx1 (by linear_combination h12)
  have hB : B = 1 := by dsimp only [c0] at hc0; linarith
  have hA : A = lam := by
    dsimp only [c1] at hc1
    rw [hB] at hc1
    field_simp [hlam.ne'] at hc1
    linarith
  exact ⟨hA, hB⟩

/-- Total continuous-component probability mass `∫_0^t h(s, t) ds = 1 - e^{-λ t}` for `λ > 0`
and `t > 0`. -/
theorem integral_verticalTimeDensity {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    ∫ s in (0 : ℝ)..t, verticalTimeDensity lam s t = 1 - Real.exp (-lam * t) := by
  have heq : (fun s ↦ verticalTimeDensity lam s t) =
      fun s ↦ verticalTimeDensityGen lam lam 1 s t := by
    ext s; simp [verticalTimeDensity_def, verticalTimeDensityGen_def]
  rw [heq, integral_verticalTimeDensityGen hlam lam 1 ht]
  field_simp [hlam.ne']
  have hexp_cancel : Real.exp (-(lam * t)) * Real.exp (lam * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination (2 : ℝ) * hexp_cancel

/-! ### 3. Vertical characteristic function, ODE, and hydrodynamic limit -/

/-- Exact characteristic function `E[e^{i α T(t)}]` (`\label{italo70}`, Eq. `\label{verticalchf}`)
of the vertical occupation time `T(t)`, written via `telegraphChfFactor` so that the removable
singularity at `4 λ² - α² = 0` is resolved smoothly. -/
def verticalChfFormula (lam alpha t : ℝ) : ℂ :=
  Complex.exp (Complex.I * alpha * (t / 2) - (lam : ℂ) * t) *
    telegraphChfFactor (lam : ℂ)
      (Complex.sqrt (4 * (lam : ℂ) ^ 2 - (alpha : ℂ) ^ 2) / 2) t

/-- Definitional unfolding of `verticalChfFormula`. -/
theorem verticalChfFormula_def (lam alpha t : ℝ) :
    verticalChfFormula lam alpha t =
      Complex.exp (Complex.I * alpha * (t / 2) - (lam : ℂ) * t) *
        telegraphChfFactor (lam : ℂ)
          (Complex.sqrt (4 * (lam : ℂ) ^ 2 - (alpha : ℂ) ^ 2) / 2) t := rfl

/-- When `4 λ² - α² ≠ 0`, `verticalChfFormula` matches the literal square-root quotient formula
`\label{verticalchf}` of Theorem 8. -/
theorem verticalChfFormula_eq_div {lam alpha : ℝ}
    (hdisc : 4 * (lam : ℂ) ^ 2 - (alpha : ℂ) ^ 2 ≠ 0) (t : ℝ) :
    verticalChfFormula lam alpha t =
      (1 / 2 : ℂ) * (1 + 2 * (lam : ℂ) / Complex.sqrt (4 * (lam : ℂ) ^ 2 - (alpha : ℂ) ^ 2)) *
          Complex.exp (Complex.I * (alpha / 2) * t - (lam : ℂ) * t +
            (1 / 2 : ℂ) * Complex.sqrt (4 * (lam : ℂ) ^ 2 - (alpha : ℂ) ^ 2) * t) +
        (1 / 2 : ℂ) * (1 - 2 * (lam : ℂ) / Complex.sqrt (4 * (lam : ℂ) ^ 2 - (alpha : ℂ) ^ 2)) *
          Complex.exp (Complex.I * (alpha / 2) * t - (lam : ℂ) * t -
            (1 / 2 : ℂ) * Complex.sqrt (4 * (lam : ℂ) ^ 2 - (alpha : ℂ) ^ 2) * t) := by
  set S : ℂ := Complex.sqrt (4 * (lam : ℂ) ^ 2 - (alpha : ℂ) ^ 2)
  have hS : S ≠ 0 := by
    intro h0
    have hsq : S ^ 2 = 4 * (lam : ℂ) ^ 2 - (alpha : ℂ) ^ 2 :=
      Complex.sq_sqrt (4 * (lam : ℂ) ^ 2 - (alpha : ℂ) ^ 2)
    rw [h0] at hsq
    exact hdisc (by linear_combination -hsq)
  have hz : S / 2 ≠ 0 := div_ne_zero hS two_ne_zero
  rw [verticalChfFormula_def, telegraphChfFactor_eq_div hz t]
  have he1 : Complex.I * alpha * (t / 2) - (lam : ℂ) * t + (S / 2) * t =
      Complex.I * (alpha / 2) * t - (lam : ℂ) * t + (1 / 2 : ℂ) * S * t := by ring
  have he2 : Complex.I * alpha * (t / 2) - (lam : ℂ) * t + -(S / 2) * t =
      Complex.I * (alpha / 2) * t - (lam : ℂ) * t - (1 / 2 : ℂ) * S * t := by ring
  calc Complex.exp (Complex.I * alpha * (t / 2) - (lam : ℂ) * t) *
        ((1 / 2 : ℂ) * ((1 + (lam : ℂ) / (S / 2)) * Complex.exp ((S / 2) * t) +
          (1 - (lam : ℂ) / (S / 2)) * Complex.exp (-(S / 2) * t)))
      = (1 / 2 : ℂ) * (1 + (lam : ℂ) / (S / 2)) *
          (Complex.exp (Complex.I * alpha * (t / 2) - (lam : ℂ) * t) *
            Complex.exp ((S / 2) * t)) +
        (1 / 2 : ℂ) * (1 - (lam : ℂ) / (S / 2)) *
          (Complex.exp (Complex.I * alpha * (t / 2) - (lam : ℂ) * t) *
            Complex.exp (-(S / 2) * t)) := by ring
    _ = _ := by
      rw [← Complex.exp_add, ← Complex.exp_add, he1, he2]
      field_simp [hS]

private lemma hasDerivAt_telegraphChfFactor_local (mu z : ℂ) (t : ℝ) :
    HasDerivAt (telegraphChfFactor mu z)
      (z * Complex.sinh (z * t) + mu * Complex.cosh (z * t)) t := by
  by_cases hz : z = 0
  · subst hz
    have hfun : telegraphChfFactor mu 0 = fun s : ℝ ↦ 1 + mu * (s : ℂ) := by
      ext s; simp [telegraphChfFactor_def]
    rw [hfun]
    simpa using ((hasDerivAt_const t (1 : ℂ)).fun_add
      ((Complex.ofRealCLM.hasDerivAt).const_mul mu))
  · have hfun : telegraphChfFactor mu z = fun s : ℝ ↦
        Complex.cosh (z * s) + (mu / z) * Complex.sinh (z * s) := by
      ext s; simp [telegraphChfFactor_def, hz, div_eq_mul_inv, mul_left_comm, mul_comm]
    rw [hfun]
    have hinner : HasDerivAt (fun s : ℝ ↦ z * (s : ℂ)) z t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z
    have hcosh := (Complex.hasDerivAt_cosh (z * t)).comp t hinner
    have hsinh := (Complex.hasDerivAt_sinh (z * t)).comp t hinner
    refine (hcosh.fun_add (hsinh.const_mul (mu / z))).congr_deriv ?_
    field_simp [hz]

private lemma hasDerivAt_telegraphChfFactor_deriv_local (mu z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ z * Complex.sinh (z * s) + mu * Complex.cosh (z * s))
      (z ^ 2 * telegraphChfFactor mu z t) t := by
  have hinner : HasDerivAt (fun s : ℝ ↦ z * (s : ℂ)) z t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z
  have hsinh := (Complex.hasDerivAt_sinh (z * t)).comp t hinner
  have hcosh := (Complex.hasDerivAt_cosh (z * t)).comp t hinner
  refine ((hsinh.const_mul z).fun_add (hcosh.const_mul mu)).congr_deriv ?_
  by_cases hz : z = 0
  · subst hz; simp [telegraphChfFactor_def]
  · simp only [telegraphChfFactor_def, hz, ↓reduceIte]
    field_simp [hz]

/-- The vertical occupation characteristic function `verticalChfFormula` satisfies the
second-order ODE and initial conditions `\label{verticalchfode}` for all `λ, α ∈ ℝ`. -/
theorem verticalChfFormula_solves_ode (lam alpha : ℝ) :
    (∀ t : ℝ,
      deriv (deriv (verticalChfFormula lam alpha)) t +
        (2 * (lam : ℂ) - Complex.I * alpha) * deriv (verticalChfFormula lam alpha) t -
        Complex.I * lam * alpha * verticalChfFormula lam alpha t = 0) ∧
      verticalChfFormula lam alpha 0 = 1 ∧
      deriv (verticalChfFormula lam alpha) 0 = Complex.I * alpha / 2 := by
  set c : ℂ := Complex.I * (alpha / 2) - (lam : ℂ)
  set z : ℂ := Complex.sqrt (4 * (lam : ℂ) ^ 2 - (alpha : ℂ) ^ 2) / 2
  set u : ℝ → ℂ := telegraphChfFactor (lam : ℂ) z
  set u' : ℝ → ℂ := fun t ↦ z * Complex.sinh (z * t) + (lam : ℂ) * Complex.cosh (z * t)
  set e : ℝ → ℂ := fun t ↦ Complex.exp (c * t)
  have hfn : verticalChfFormula lam alpha = fun t ↦ e t * u t := by
    ext t
    rw [verticalChfFormula_def]
    dsimp only [e, u, c]
    congr 2; ring
  have he : ∀ t : ℝ, HasDerivAt e (c * e t) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    exact ((Complex.hasDerivAt_exp _).comp t hlin).congr_deriv (mul_comm _ _)
  have hu : ∀ t : ℝ, HasDerivAt u (u' t) t := hasDerivAt_telegraphChfFactor_local (lam : ℂ) z
  have hu' : ∀ t : ℝ, HasDerivAt u' (z ^ 2 * u t) t :=
    hasDerivAt_telegraphChfFactor_deriv_local (lam : ℂ) z
  set g1 : ℝ → ℂ := fun t ↦ e t * (c * u t + u' t)
  set g2 : ℝ → ℂ := fun t ↦ e t * ((c ^ 2 + z ^ 2) * u t + 2 * c * u' t)
  have hg1 : ∀ t : ℝ, HasDerivAt (verticalChfFormula lam alpha) (g1 t) t := by
    intro t; rw [hfn]
    refine ((he t).fun_mul (hu t)).congr_deriv ?_
    dsimp only [g1]; ring
  have hg2 : ∀ t : ℝ, HasDerivAt g1 (g2 t) t := by
    intro t
    have h := (he t).fun_mul (((hu t).const_mul c).fun_add (hu' t))
    refine h.congr_deriv ?_
    dsimp only [g2]; ring
  have hd1 : deriv (verticalChfFormula lam alpha) = g1 := funext fun t ↦ (hg1 t).deriv
  have hd2 : deriv (deriv (verticalChfFormula lam alpha)) = g2 := by
    rw [hd1]; exact funext fun t ↦ (hg2 t).deriv
  have hz2 : z ^ 2 = (lam : ℂ) ^ 2 - (alpha : ℂ) ^ 2 / 4 := by
    dsimp only [z]
    rw [div_pow, Complex.sq_sqrt]
    ring
  refine ⟨fun t ↦ ?_, ?_, ?_⟩
  · rw [hd2, hd1, hfn]
    dsimp only [g2, g1, c]
    rw [hz2]
    linear_combination e t * u t * (-1 / 4 : ℂ) * (alpha : ℂ) ^ 2 * Complex.I_sq
  · rw [hfn]
    simp [e, u, telegraphChfFactor_def]
  · rw [hd1]
    dsimp only [g1, e, u, u', c]
    simp [telegraphChfFactor_def]
    ring

/-- Hydrodynamic PDE limit: dividing the vertical PDE operator by `λ` and
letting `λ → +∞` yields the deterministic transport operator `2 ∂_t h + ∂_s h`. -/
theorem tendsto_verticalPdeOp_div_lam (h : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    Tendsto (fun lam : ℝ ↦ (1 / lam) * verticalPdeOp lam h q) atTop
      (𝓝 (2 * partialTimeV h q + partialS h q)) := by
  let A : ℝ := partialTimeV (partialTimeV h) q + partialS (partialTimeV h) q
  let B : ℝ := 2 * partialTimeV h q + partialS h q
  have hev : ∀ᶠ lam : ℝ in atTop, (1 / lam) * verticalPdeOp lam h q = lam⁻¹ * A + B := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [verticalPdeOp_def]
    dsimp only [A, B]
    field_simp [hlam.ne']
    ring
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  simpa [B] using (tendsto_inv_atTop_zero.mul_const A).add_const B

/-- Hydrodynamic characteristic function limit: for every `t > 0` and
`α ∈ ℝ`, `E[e^{i α T(t)}] → e^{i α t / 2}` as `λ → +∞`, showing that `T(t) → t / 2` in
distribution. -/
theorem tendsto_verticalChfFormula_hydrodynamic {t : ℝ} (ht : 0 < t) (alpha : ℝ) :
    Tendsto (fun lam : ℝ ↦ verticalChfFormula lam alpha t) atTop
      (𝓝 (Complex.exp (Complex.I * alpha * (t / 2)))) := by
  let L : ℝ := |alpha| / 2 + 1
  have hL : 0 < L := by positivity
  have hdisc_pos : ∀ {lam : ℝ}, L ≤ lam → 0 < 4 * lam ^ 2 - alpha ^ 2 := by
    intro lam hlam
    have h1 : |alpha| < 2 * lam := by dsimp [L] at hlam; linarith
    have h2 : alpha ^ 2 < (2 * lam) ^ 2 := by nlinarith [abs_nonneg alpha, sq_abs alpha]
    linarith
  have hratio_sqrt : Tendsto (fun lam : ℝ ↦ Real.sqrt (1 - alpha ^ 2 / (4 * lam ^ 2)))
      atTop (𝓝 1) := by
    have hsub : Tendsto (fun lam : ℝ ↦ 1 - alpha ^ 2 / (4 * lam ^ 2)) atTop (𝓝 1) := by
      have hden : Tendsto (fun lam : ℝ ↦ 4 * lam ^ 2) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop (by decide))
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop hden :
          Tendsto (fun lam : ℝ ↦ alpha ^ 2 / (4 * lam ^ 2)) atTop (𝓝 0))
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hsub
  have hcoef_pos : Tendsto
      (fun lam : ℝ ↦ 1 + 2 * (lam : ℂ) / (Real.sqrt (4 * lam ^ 2 - alpha ^ 2) : ℂ))
      atTop (𝓝 2) := by
    have hreal : Tendsto (fun lam : ℝ ↦ 1 + 2 * lam / Real.sqrt (4 * lam ^ 2 - alpha ^ 2))
        atTop (𝓝 2) := by
      have hev : ∀ᶠ lam : ℝ in atTop,
          1 + 2 * lam / Real.sqrt (4 * lam ^ 2 - alpha ^ 2) =
            1 + (Real.sqrt (1 - alpha ^ 2 / (4 * lam ^ 2)))⁻¹ := by
        filter_upwards [eventually_ge_atTop L] with lam hlam
        have hlam_pos : 0 < lam := lt_of_lt_of_le hL hlam
        have hd := hdisc_pos hlam
        have h1m : 0 < 1 - alpha ^ 2 / (4 * lam ^ 2) := by
          rw [sub_pos, div_lt_one (by positivity)]; linarith
        have hfac : Real.sqrt (4 * lam ^ 2 - alpha ^ 2) =
            (2 * lam) * Real.sqrt (1 - alpha ^ 2 / (4 * lam ^ 2)) := by
          rw [show 4 * lam ^ 2 - alpha ^ 2 = (2 * lam) ^ 2 * (1 - alpha ^ 2 / (4 * lam ^ 2)) by
              field_simp [hlam_pos.ne']; ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        rw [hfac]
        have hs_ne : Real.sqrt (1 - alpha ^ 2 / (4 * lam ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr h1m).ne'
        field_simp [hlam_pos.ne', hs_ne]
      refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
      simpa [one_add_one_eq_two] using
        (tendsto_const_nhds (x := (1 : ℝ))).add (hratio_sqrt.inv₀ one_ne_zero)
    have hC := (Complex.continuous_ofReal.tendsto 2).comp hreal
    refine hC.congr fun lam ↦ ?_
    simp [Complex.ofReal_add, Complex.ofReal_div]
  have hcoef_neg : Tendsto
      (fun lam : ℝ ↦ 1 - 2 * (lam : ℂ) / (Real.sqrt (4 * lam ^ 2 - alpha ^ 2) : ℂ))
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (2 : ℂ))).sub hcoef_pos
    simpa [sub_self] using h.congr fun lam ↦ by ring
  have hexp_plus : Tendsto
      (fun lam : ℝ ↦
        Complex.exp (((Real.sqrt (4 * lam ^ 2 - alpha ^ 2) / 2 - lam : ℝ) : ℂ) * t))
      atTop (𝓝 1) := by
    have hdiff_zero : Tendsto (fun lam : ℝ ↦ Real.sqrt (4 * lam ^ 2 - alpha ^ 2) / 2 - lam)
        atTop (𝓝 0) := by
      have hden : Tendsto (fun lam : ℝ ↦ Real.sqrt (4 * lam ^ 2 - alpha ^ 2) / 2 + lam)
          atTop atTop := by
        refine tendsto_atTop_mono (fun lam : ℝ ↦ ?_) tendsto_id
        have hnonneg : 0 ≤ Real.sqrt (4 * lam ^ 2 - alpha ^ 2) / 2 := by positivity
        dsimp only [id_eq]; linarith
      have hquot : Tendsto
          (fun lam : ℝ ↦ (-alpha ^ 2 / 4) / (Real.sqrt (4 * lam ^ 2 - alpha ^ 2) / 2 + lam))
          atTop (𝓝 0) := tendsto_const_nhds.div_atTop hden
      refine Tendsto.congr' ?_ hquot
      filter_upwards [eventually_ge_atTop L] with lam hlam
      have hlam_pos : 0 < lam := lt_of_lt_of_le hL hlam
      have hd := hdisc_pos hlam
      have hsum2 : Real.sqrt (4 * lam ^ 2 - alpha ^ 2) + lam * 2 ≠ 0 := by
        have : 0 ≤ Real.sqrt (4 * lam ^ 2 - alpha ^ 2) := Real.sqrt_nonneg _
        linarith
      have hsq : Real.sqrt (4 * lam ^ 2 - alpha ^ 2) ^ 2 = 4 * lam ^ 2 - alpha ^ 2 :=
        Real.sq_sqrt hd.le
      field_simp [hsum2]
      nlinarith [hsq]
    have harg : Tendsto
        (fun lam : ℝ ↦ ((Real.sqrt (4 * lam ^ 2 - alpha ^ 2) / 2 - lam : ℝ) : ℂ) * t)
        atTop (𝓝 0) := by
      simpa using ((Complex.continuous_ofReal.tendsto 0).comp hdiff_zero).mul_const (t : ℂ)
    simpa [Function.comp_def] using (Complex.continuous_exp.tendsto 0).comp harg
  have hexp_minus : Tendsto
      (fun lam : ℝ ↦
        Complex.exp (((-Real.sqrt (4 * lam ^ 2 - alpha ^ 2) / 2 - lam : ℝ) : ℂ) * t))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_le : ∀ᶠ lam : ℝ in atTop,
        ‖Complex.exp (((-Real.sqrt (4 * lam ^ 2 - alpha ^ 2) / 2 - lam : ℝ) : ℂ) * t)‖ ≤
          Real.exp (-lam * t) := by
      filter_upwards [eventually_ge_atTop L] with lam _
      have hre : (((-Real.sqrt (4 * lam ^ 2 - alpha ^ 2) / 2 - lam : ℝ) : ℂ) * t).re =
          (-Real.sqrt (4 * lam ^ 2 - alpha ^ 2) / 2 - lam) * t := by norm_cast
      rw [Complex.norm_exp, hre, Real.exp_le_exp]
      have hnonneg : 0 ≤ Real.sqrt (4 * lam ^ 2 - alpha ^ 2) := Real.sqrt_nonneg _
      nlinarith
    have hupper : Tendsto (fun lam : ℝ ↦ Real.exp (-lam * t)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun lam : ℝ ↦ (-t) * lam) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ht) tendsto_id
      refine (Real.tendsto_exp_atBot.comp hlin).congr fun lam ↦ ?_
      dsimp only [Function.comp_def]; congr 1; ring
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_le hupper
  have hev_formula : ∀ᶠ lam : ℝ in atTop,
      verticalChfFormula lam alpha t =
        Complex.exp (Complex.I * alpha * (t / 2)) *
          ((1 / 2 : ℂ) * (1 + 2 * (lam : ℂ) / (Real.sqrt (4 * lam ^ 2 - alpha ^ 2) : ℂ)) *
              Complex.exp (((Real.sqrt (4 * lam ^ 2 - alpha ^ 2) / 2 - lam : ℝ) : ℂ) * t) +
            (1 / 2 : ℂ) * (1 - 2 * (lam : ℂ) / (Real.sqrt (4 * lam ^ 2 - alpha ^ 2) : ℂ)) *
              Complex.exp (((-Real.sqrt (4 * lam ^ 2 - alpha ^ 2) / 2 - lam : ℝ) : ℂ) * t)) := by
    filter_upwards [eventually_ge_atTop L] with lam hlam
    have hd := hdisc_pos hlam
    have hdC : 4 * (lam : ℂ) ^ 2 - (alpha : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hd.ne'
    have hsqrtC : Complex.sqrt (4 * (lam : ℂ) ^ 2 - (alpha : ℂ) ^ 2) =
        (Real.sqrt (4 * lam ^ 2 - alpha ^ 2) : ℂ) := by
      have hcast : ((4 * lam ^ 2 - alpha ^ 2 : ℝ) : ℂ) = 4 * (lam : ℂ) ^ 2 - (alpha : ℂ) ^ 2 := by
        push_cast; rfl
      rw [← hcast, Complex.sqrt_of_nonneg (by exact_mod_cast hd.le), Complex.ofReal_re]
    rw [verticalChfFormula_eq_div hdC t, hsqrtC]
    have he1 : Complex.I * (alpha / 2) * t - (lam : ℂ) * t +
        (1 / 2 : ℂ) * (Real.sqrt (4 * lam ^ 2 - alpha ^ 2) : ℂ) * t =
        Complex.I * alpha * (t / 2) +
          ((Real.sqrt (4 * lam ^ 2 - alpha ^ 2) / 2 - lam : ℝ) : ℂ) * t := by
      push_cast; ring
    have he2 : Complex.I * (alpha / 2) * t - (lam : ℂ) * t -
        (1 / 2 : ℂ) * (Real.sqrt (4 * lam ^ 2 - alpha ^ 2) : ℂ) * t =
        Complex.I * alpha * (t / 2) +
          ((-Real.sqrt (4 * lam ^ 2 - alpha ^ 2) / 2 - lam : ℝ) : ℂ) * t := by
      push_cast; ring
    rw [he1, he2, Complex.exp_add, Complex.exp_add]
    ring
  refine Tendsto.congr' (hev_formula.mono fun _ h ↦ h.symm) ?_
  have hbracket : Tendsto
      (fun lam : ℝ ↦
        (1 / 2 : ℂ) * (1 + 2 * (lam : ℂ) / (Real.sqrt (4 * lam ^ 2 - alpha ^ 2) : ℂ)) *
            Complex.exp (((Real.sqrt (4 * lam ^ 2 - alpha ^ 2) / 2 - lam : ℝ) : ℂ) * t) +
          (1 / 2 : ℂ) * (1 - 2 * (lam : ℂ) / (Real.sqrt (4 * lam ^ 2 - alpha ^ 2) : ℂ)) *
            Complex.exp (((-Real.sqrt (4 * lam ^ 2 - alpha ^ 2) / 2 - lam : ℝ) : ℂ) * t))
      atTop (𝓝 1) := by
    have h1 := ((tendsto_const_nhds (x := (1 / 2 : ℂ))).mul hcoef_pos).mul hexp_plus
    have h2 := ((tendsto_const_nhds (x := (1 / 2 : ℂ))).mul hcoef_neg).mul hexp_minus
    simpa using h1.add h2
  simpa using hbracket.const_mul (Complex.exp (Complex.I * alpha * (t / 2)))

end Papers.arxiv_2408_01825

end
