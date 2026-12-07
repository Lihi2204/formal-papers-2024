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

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.TelegraphKernel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2408_01825.InteriorCharFunc
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.Calculus.PlanarPartial
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.IntervalFourier
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.LinearCombination

/-!
# Section 3 Boundary Forward System, Second-Order PDE, Density, and Characteristic Function

Formalization of the boundary analysis on the top-right edge `X(t) + Y(t) = c t` (`|η| < c t`)
in Section 3 of Marchione and Orsingher, *On a planar random motion with asymptotically correlated
components* (`arXiv:2408.01825`):

* Coordinate partial derivatives `partialEta` and `partialTime2D` on `(η, t) : ℝ × ℝ`, the
  first-order directional boundary system, the second-order boundary PDE, and their elimination
  (`satisfiesBoundaryDirSystem_imp_boundaryPde`);
* The exact boundary density `boundarySideDensity`, its identification with
  the damped one-dimensional telegraph kernel `Real.telegraphKernel` at velocity `c / 2` and
  intensity `λ p`, verification that it solves Eq. (27), the general Bessel-combination
  integral Eq. (35), unique coefficient determination `A = λ p / (4 c)` and
  `B = 1 / (4 c)`, and total interior edge mass `(1 / 2) e^{-λ t (1 - p)} - (1 / 2) e^{-λ t}`;
* The boundary characteristic function `boundaryChfFormula`, verification
  that it solves the second-order ODE with its initial data at `t = 0`,
  and its relation to the Fourier transform of `boundarySideDensity` plus the two vertex atoms.

## Main declarations

* `Papers.arxiv_2408_01825.partialEta`, `Papers.arxiv_2408_01825.partialTime2D`:
  coordinate partial derivatives on `(η, t) : ℝ × ℝ`.
* `Papers.arxiv_2408_01825.SatisfiesBoundaryDirSystem`,
  `Papers.arxiv_2408_01825.boundaryPdeOp`,
  `Papers.arxiv_2408_01825.satisfiesBoundaryDirSystem_imp_boundaryPde`:
  boundary first-order PDE system and second-order PDE.
* `Papers.arxiv_2408_01825.boundarySideDensity`,
  `Papers.arxiv_2408_01825.boundarySideDensity_eq_telegraphKernel`,
  `Papers.arxiv_2408_01825.boundarySideDensity_solves_boundaryPde`:
  exact boundary density and classical PDE verification.
* `Papers.arxiv_2408_01825.boundarySideDensityGen`,
  `Papers.arxiv_2408_01825.integral_boundarySideDensity_gen`,
  `Papers.arxiv_2408_01825.boundarySideDensity_unique_coeffs`,
  `Papers.arxiv_2408_01825.integral_boundarySideDensity`:
  general Bessel-series integral, coefficient uniqueness, and
  total boundary density mass.
* `Papers.arxiv_2408_01825.boundaryChfFormula`,
  `Papers.arxiv_2408_01825.boundaryChfFormula_eq_div`,
  `Papers.arxiv_2408_01825.boundaryChfFormula_solves_ode`,
  `Papers.arxiv_2408_01825.integral_cexp_mul_boundarySideDensity_add_atoms`:
  boundary characteristic function, ODE, and
  Fourier transform identity.

## Source correspondence

* `MarchioneOrsingher_-_Arxiv.tex` (`arXiv:2408.01825`, Section 3):
  - Eq. (26): `SatisfiesBoundaryDirSystem`.
  - Eq. (27): `boundaryPdeOp`, `satisfiesBoundaryDirSystem_imp_boundaryPde`.
  - Theorem 5, Eqs. (28), (35):
    `boundarySideDensity`, `boundarySideDensityGen`, `integral_boundarySideDensity_gen`,
    `boundarySideDensity_unique_coeffs`, `integral_boundarySideDensity`.
  - Theorem 6, Eqs. (36), (37):
    `boundaryChfFormula`, `boundaryChfFormula_eq_div`, `boundaryChfFormula_solves_ode`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2408_01825

/-! ### 1. Boundary directional PDE system and second-order PDE -/

/-- Partial derivative with respect to the edge coordinate `η` of a scalar field
`(η, t) ↦ u (η, t)`. -/
def partialEta (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun η ↦ u (η, q.2)) q.1

/-- Definitional unfolding of `partialEta`. -/
theorem partialEta_def (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partialEta u q = deriv (fun η ↦ u (η, q.2)) q.1 := by rfl

/-- Partial derivative with respect to time `t` of a scalar field `(η, t) ↦ u (η, t)`. -/
def partialTime2D (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun t ↦ u (q.1, t)) q.2

/-- Definitional unfolding of `partialTime2D`. -/
theorem partialTime2D_def (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partialTime2D u q = deriv (fun t ↦ u (q.1, t)) q.2 := by rfl

private lemma partialEta_eq_partialFst : partialEta = _root_.partialFst := rfl

private lemma partialTime2D_eq_partialSnd : partialTime2D = _root_.partialSnd := rfl

/-- First-order directional boundary PDE system satisfied by the directional
boundary densities `g_0, g_1` on an open set `U ⊆ ℝ × ℝ`. -/
def SatisfiesBoundaryDirSystem (lam p c : ℝ) (U : Set (ℝ × ℝ))
    (g0 g1 : ℝ × ℝ → ℝ) : Prop :=
  ∀ q ∈ U,
    partialTime2D g0 q = -c * partialEta g0 q + lam * p * g1 q - lam * g0 q ∧
    partialTime2D g1 q = c * partialEta g1 q + lam * p * g0 q - lam * g1 q

/-- Definitional unfolding of `SatisfiesBoundaryDirSystem`. -/
theorem satisfiesBoundaryDirSystem_def (lam p c : ℝ) (U : Set (ℝ × ℝ))
    (g0 g1 : ℝ × ℝ → ℝ) :
    SatisfiesBoundaryDirSystem lam p c U g0 g1 ↔
      ∀ q ∈ U,
        partialTime2D g0 q = -c * partialEta g0 q + lam * p * g1 q - lam * g0 q ∧
        partialTime2D g1 q = c * partialEta g1 q + lam * p * g0 q - lam * g1 q := by
  exact Iff.rfl

/-- Second-order boundary PDE operator:
`∂²g/∂t² + 2 λ ∂g/∂t - c² ∂²g/∂η² + λ² (1 - p²) g`. -/
def boundaryPdeOp (lam p c : ℝ) (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  partialTime2D (partialTime2D g) q + 2 * lam * partialTime2D g q -
    c ^ 2 * partialEta (partialEta g) q + lam ^ 2 * (1 - p ^ 2) * g q

/-- Definitional unfolding of `boundaryPdeOp`. -/
theorem boundaryPdeOp_def (lam p c : ℝ) (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    boundaryPdeOp lam p c g q =
      partialTime2D (partialTime2D g) q + 2 * lam * partialTime2D g q -
        c ^ 2 * partialEta (partialEta g) q + lam ^ 2 * (1 - p ^ 2) * g q := by rfl

/-- Elimination from the first-order directional boundary system to the
second-order hyperbolic boundary PDE for `g = g_0 + g_1`. -/
theorem satisfiesBoundaryDirSystem_imp_boundaryPde {lam p c : ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {g0 g1 : ℝ × ℝ → ℝ}
    (hg0 : ContDiffOn ℝ 2 g0 U) (hg1 : ContDiffOn ℝ 2 g1 U)
    (hsys : SatisfiesBoundaryDirSystem lam p c U g0 g1) :
    ∀ q ∈ U, boundaryPdeOp lam p c (fun x ↦ g0 x + g1 x) q = 0 := by
  intro q hq
  rw [boundaryPdeOp_def, partialEta_eq_partialFst, partialTime2D_eq_partialSnd]
  have hg0_1 : ContDiffOn ℝ 1 g0 U := hg0.of_le (by decide)
  have hg1_1 : ContDiffOn ℝ 1 g1 U := hg1.of_le (by decide)
  have hg0_eta : ContDiffOn ℝ 1 (_root_.partialFst g0) U := hg0.partialFst hU
  have hg1_eta : ContDiffOn ℝ 1 (_root_.partialFst g1) U := hg1.partialFst hU
  have hg0_t : ContDiffOn ℝ 1 (_root_.partialSnd g0) U := hg0.partialSnd hU
  have hg1_t : ContDiffOn ℝ 1 (_root_.partialSnd g1) U := hg1.partialSnd hU
  let rhs0 : ℝ × ℝ → ℝ := fun x ↦ -c * _root_.partialFst g0 x + lam * p * g1 x - lam * g0 x
  let rhs1 : ℝ × ℝ → ℝ := fun x ↦ c * _root_.partialFst g1 x + lam * p * g0 x - lam * g1 x
  have heq0 : EqOn (_root_.partialSnd g0) rhs0 U := fun x hx ↦ (hsys x hx).1
  have heq1 : EqOn (_root_.partialSnd g1) rhs1 U := fun x hx ↦ (hsys x hx).2
  have hgt : _root_.partialSnd (fun x ↦ g0 x + g1 x) q =
      _root_.partialSnd g0 q + _root_.partialSnd g1 q :=
    ContDiffOn.partialSnd_add hg0_1 hg1_1 hU hq
  have hgtt : _root_.partialSnd (_root_.partialSnd (fun x ↦ g0 x + g1 x)) q =
      _root_.partialSnd (_root_.partialSnd g0) q + _root_.partialSnd (_root_.partialSnd g1) q := by
    have hsum : EqOn (_root_.partialSnd (fun x ↦ g0 x + g1 x))
        (fun x ↦ _root_.partialSnd g0 x + _root_.partialSnd g1 x) U :=
      fun x hx ↦ ContDiffOn.partialSnd_add hg0_1 hg1_1 hU hx
    rw [partialSnd_congrOn hU hq hsum, ContDiffOn.partialSnd_add hg0_t hg1_t hU hq]
  have hgee : _root_.partialFst (_root_.partialFst (fun x ↦ g0 x + g1 x)) q =
      _root_.partialFst (_root_.partialFst g0) q + _root_.partialFst (_root_.partialFst g1) q := by
    have hsum : EqOn (_root_.partialFst (fun x ↦ g0 x + g1 x))
        (fun x ↦ _root_.partialFst g0 x + _root_.partialFst g1 x) U :=
      fun x hx ↦ ContDiffOn.partialFst_add hg0_1 hg1_1 hU hx
    rw [partialFst_congrOn hU hq hsum, ContDiffOn.partialFst_add hg0_eta hg1_eta hU hq]
  have hg0_tt : _root_.partialSnd (_root_.partialSnd g0) q =
      -c * _root_.partialSnd (_root_.partialFst g0) q + lam * p * _root_.partialSnd g1 q -
        lam * _root_.partialSnd g0 q := by
    rw [partialSnd_congrOn hU hq heq0]
    dsimp only [rhs0]
    rw [ContDiffOn.partialSnd_sub ((contDiffOn_const.mul hg0_eta).add (contDiffOn_const.mul hg1_1))
        (contDiffOn_const.mul hg0_1) hU hq,
      ContDiffOn.partialSnd_add (contDiffOn_const.mul hg0_eta) (contDiffOn_const.mul hg1_1) hU hq]
    simp only [← smul_eq_mul, partialSnd_const_smul]
  have hg1_tt : _root_.partialSnd (_root_.partialSnd g1) q =
      c * _root_.partialSnd (_root_.partialFst g1) q + lam * p * _root_.partialSnd g0 q -
        lam * _root_.partialSnd g1 q := by
    rw [partialSnd_congrOn hU hq heq1]
    dsimp only [rhs1]
    rw [ContDiffOn.partialSnd_sub ((contDiffOn_const.mul hg1_eta).add (contDiffOn_const.mul hg0_1))
        (contDiffOn_const.mul hg1_1) hU hq,
      ContDiffOn.partialSnd_add (contDiffOn_const.mul hg1_eta) (contDiffOn_const.mul hg0_1) hU hq]
    simp only [← smul_eq_mul, partialSnd_const_smul]
  have hg0_et : _root_.partialFst (_root_.partialSnd g0) q =
      -c * _root_.partialFst (_root_.partialFst g0) q + lam * p * _root_.partialFst g1 q -
        lam * _root_.partialFst g0 q := by
    rw [partialFst_congrOn hU hq heq0]
    dsimp only [rhs0]
    rw [ContDiffOn.partialFst_sub ((contDiffOn_const.mul hg0_eta).add (contDiffOn_const.mul hg1_1))
        (contDiffOn_const.mul hg0_1) hU hq,
      ContDiffOn.partialFst_add (contDiffOn_const.mul hg0_eta) (contDiffOn_const.mul hg1_1) hU hq]
    simp only [← smul_eq_mul, partialFst_const_smul]
  have hg1_et : _root_.partialFst (_root_.partialSnd g1) q =
      c * _root_.partialFst (_root_.partialFst g1) q + lam * p * _root_.partialFst g0 q -
        lam * _root_.partialFst g1 q := by
    rw [partialFst_congrOn hU hq heq1]
    dsimp only [rhs1]
    rw [ContDiffOn.partialFst_sub ((contDiffOn_const.mul hg1_eta).add (contDiffOn_const.mul hg0_1))
        (contDiffOn_const.mul hg1_1) hU hq,
      ContDiffOn.partialFst_add (contDiffOn_const.mul hg1_eta) (contDiffOn_const.mul hg0_1) hU hq]
    simp only [← smul_eq_mul, partialFst_const_smul]
  have hcomm0 : _root_.partialSnd (_root_.partialFst g0) q =
      _root_.partialFst (_root_.partialSnd g0) q :=
    (partialFst_partialSnd_eq_partialSnd_partialFst hU hg0 hq).symm
  have hcomm1 : _root_.partialSnd (_root_.partialFst g1) q =
      _root_.partialFst (_root_.partialSnd g1) q :=
    (partialFst_partialSnd_eq_partialSnd_partialFst hU hg1 hq).symm
  have h0 := (hsys q hq).1
  have h1 := (hsys q hq).2
  rw [partialTime2D_eq_partialSnd, partialEta_eq_partialFst] at h0 h1
  rw [hgtt, hgt, hgee, hg0_tt, hg1_tt, hcomm0, hcomm1, hg0_et, hg1_et, h0, h1]
  ring

/-! ### 2. Boundary probability density, PDE verification, and normalization -/

/-- Exact boundary probability density `g(η, t)` on the open edge
`|η| < c t` of the top-right boundary `X(t) + Y(t) = c t`. -/
def boundarySideDensity (lam p c η t : ℝ) : ℝ :=
  (Real.exp (-lam * t) / (4 * c)) *
    (lam * p * Real.besselI 0 (lam * p / c * Real.sqrt ((c * t) ^ 2 - η ^ 2)) +
      deriv (fun τ ↦ Real.besselI 0 (lam * p / c * Real.sqrt ((c * τ) ^ 2 - η ^ 2))) t)

/-- Definitional unfolding of `boundarySideDensity`. -/
theorem boundarySideDensity_def (lam p c η t : ℝ) :
    boundarySideDensity lam p c η t =
      (Real.exp (-lam * t) / (4 * c)) *
        (lam * p * Real.besselI 0 (lam * p / c * Real.sqrt ((c * t) ^ 2 - η ^ 2)) +
          deriv (fun τ ↦ Real.besselI 0 (lam * p / c * Real.sqrt ((c * τ) ^ 2 - η ^ 2))) t) := by
  rfl

private lemma sqrt_half_cone {c t η : ℝ} (hc : 0 < c) (ht : 0 < t) (hη : |η| < c * t) :
    Real.sqrt (((c / 2) * t) ^ 2 - (η / 2) ^ 2) = Real.sqrt ((c * t) ^ 2 - η ^ 2) / 2 := by
  have hsq : 0 ≤ (c * t) ^ 2 - η ^ 2 := by
    have hct : 0 < c * t := mul_pos hc ht
    nlinarith [sq_abs η, abs_nonneg η, hη, hct]
  have hid : ((c / 2) * t) ^ 2 - (η / 2) ^ 2 = ((c * t) ^ 2 - η ^ 2) / 2 ^ 2 := by ring
  rw [hid, Real.sqrt_div hsq, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]

/-- Identification of `boundarySideDensity` with the damped one-dimensional telegraph kernel
`Real.telegraphKernel (lam * p) (c / 2) t (η / 2)` inside the open light cone `|η| < c t`. -/
theorem boundarySideDensity_eq_telegraphKernel {lam p c η t : ℝ}
    (hc : 0 < c) (ht : 0 < t) (hη : |η| < c * t) :
    boundarySideDensity lam p c η t =
      (1 / 4 : ℝ) * Real.exp (-lam * t * (1 - p)) *
        Real.telegraphKernel (lam * p) (c / 2) t (η / 2) := by
  have hc' : c ≠ 0 := hc.ne'
  have hct : 0 < c * t := mul_pos hc ht
  have hsq_pos : 0 < (c * t) ^ 2 - η ^ 2 := by
    nlinarith [sq_abs η, abs_nonneg η, hη, hct]
  have hs_ne : Real.sqrt ((c * t) ^ 2 - η ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
  have hderiv :
      deriv (fun τ ↦ Real.besselI 0 (lam * p / c * Real.sqrt ((c * τ) ^ 2 - η ^ 2))) t =
        ((lam * p / c) * c ^ 2 * t / Real.sqrt ((c * t) ^ 2 - η ^ 2)) *
          Real.besselI 1 ((lam * p / c) * Real.sqrt ((c * t) ^ 2 - η ^ 2)) :=
    (Real.hasDerivAt_besselI_zero_sqrt_cone (lam * p / c) hc' ht (by rwa [abs_of_pos hc])).deriv
  rw [boundarySideDensity_def, hderiv, Real.telegraphKernel_def, sqrt_half_cone hc ht hη]
  have harg : (lam * p) / (c / 2) * (Real.sqrt ((c * t) ^ 2 - η ^ 2) / 2) =
      (lam * p / c) * Real.sqrt ((c * t) ^ 2 - η ^ 2) := by
    field_simp [hc']
  have hexp : Real.exp (-lam * t * (1 - p)) * Real.exp (-((lam * p) * t)) =
      Real.exp (-lam * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [harg]
  calc
    Real.exp (-lam * t) / (4 * c) *
        (lam * p * Real.besselI 0 (lam * p / c * Real.sqrt ((c * t) ^ 2 - η ^ 2)) +
          lam * p / c * c ^ 2 * t / Real.sqrt ((c * t) ^ 2 - η ^ 2) *
            Real.besselI 1 (lam * p / c * Real.sqrt ((c * t) ^ 2 - η ^ 2)))
      = (1 / 4 : ℝ) * (Real.exp (-lam * t * (1 - p)) * Real.exp (-((lam * p) * t))) *
          (1 / (2 * (c / 2))) *
          (lam * p * Real.besselI 0 (lam * p / c * Real.sqrt ((c * t) ^ 2 - η ^ 2)) +
            lam * p * (c / 2) * t / (Real.sqrt ((c * t) ^ 2 - η ^ 2) / 2) *
              Real.besselI 1 (lam * p / c * Real.sqrt ((c * t) ^ 2 - η ^ 2))) := by
        rw [hexp]; field_simp [hc', hs_ne]
    _ = (1 / 4 : ℝ) * Real.exp (-lam * t * (1 - p)) *
          (Real.exp (-((lam * p) * t)) / (2 * (c / 2)) *
            (lam * p * Real.besselI 0 (lam * p / c * Real.sqrt ((c * t) ^ 2 - η ^ 2)) +
              lam * p * (c / 2) * t / (Real.sqrt ((c * t) ^ 2 - η ^ 2) / 2) *
                Real.besselI 1 (lam * p / c * Real.sqrt ((c * t) ^ 2 - η ^ 2)))) := by
        ring

/-- Inside the open light cone `0 < t`, `|η| < c t` (`0 < c`), the boundary density
`boundarySideDensity lam p c` is a classical solution to the boundary PDE. -/
theorem boundarySideDensity_solves_boundaryPde {lam p c η t : ℝ}
    (hc : 0 < c) (ht : 0 < t) (hη : |η| < c * t) :
    boundaryPdeOp lam p c (fun q ↦ boundarySideDensity lam p c q.1 q.2) (η, t) = 0 := by
  let Ω : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2 ∧ |q.1| < c * q.2}
  have hΩ : IsOpen Ω :=
    (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_abs.comp continuous_fst) (continuous_const.mul continuous_snd))
  have hq : (η, t) ∈ Ω := ⟨ht, hη⟩
  set μ : ℝ := lam * p
  set v : ℝ := c / 2
  set α : ℝ := lam * (1 - p)
  have hv : 0 < v := half_pos hc
  let w : ℝ × ℝ → ℝ := fun q ↦ Real.telegraphKernel μ v q.2 (q.1 / 2)
  have hw_sm : ContDiffOn ℝ ⊤ w Ω := by
    have hmap : MapsTo (fun q : ℝ × ℝ ↦ (q.2, q.1 / 2)) Ω
        {r : ℝ × ℝ | 0 < r.1 ∧ |r.2| < v * r.1} := by
      intro q hq'
      refine ⟨hq'.1, ?_⟩
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      dsimp only [v]
      linarith [hq'.2]
    exact (Real.contDiffOn_telegraphKernel μ hv).comp
      (by fun_prop : ContDiff ℝ ⊤ fun q : ℝ × ℝ ↦ (q.2, q.1 / 2)).contDiffOn hmap
  let E : ℝ × ℝ → ℝ := fun q ↦ (1 / 4 : ℝ) * Real.exp (-α * q.2)
  let F : ℝ × ℝ → ℝ := fun q ↦ E q * w q
  have hE_sm : ContDiffOn ℝ ⊤ E Ω := (by fun_prop : ContDiff ℝ ⊤ E).contDiffOn
  have heq_F : EqOn (fun q ↦ boundarySideDensity lam p c q.1 q.2) F Ω := by
    intro q hq'
    dsimp only
    rw [boundarySideDensity_eq_telegraphKernel hc hq'.1 hq'.2]
    dsimp only [F, E, w, α, μ, v]
    congr 2
    ring
  have hE_t : ∀ q : ℝ × ℝ, _root_.partialSnd E q = -α * E q := by
    intro q
    dsimp only [_root_.partialSnd, E]
    have hlin : HasDerivAt (fun τ : ℝ ↦ -α * τ) (-α) q.2 := by
      simpa using (hasDerivAt_id q.2).const_mul (-α)
    rw [((hlin.exp).const_mul (1 / 4 : ℝ)).deriv]
    ring
  have hE_e : ∀ q : ℝ × ℝ, _root_.partialFst E q = 0 := fun q ↦
    partialFst_const ((1 / 4 : ℝ) * Real.exp (-α * q.2)) q
  have hF_t_eq :
      EqOn (_root_.partialSnd F) (fun q ↦ E q * (_root_.partialSnd w q - α * w q)) Ω := by
    intro q hq'
    rw [ContDiffOn.partialSnd_mul (hE_sm.of_le le_top) (hw_sm.of_le le_top) hΩ hq', hE_t q]
    ring
  have hF_tt : _root_.partialSnd (_root_.partialSnd F) (η, t) =
      E (η, t) * (_root_.partialSnd (_root_.partialSnd w) (η, t) -
        2 * α * _root_.partialSnd w (η, t) + α ^ 2 * w (η, t)) := by
    have hwt_sm : ContDiffOn ℝ 1 (_root_.partialSnd w) Ω :=
      (hw_sm.partialSnd hΩ).of_le le_top
    rw [partialSnd_congrOn hΩ hq hF_t_eq,
      ContDiffOn.partialSnd_mul (hE_sm.of_le le_top)
        (hwt_sm.sub (contDiffOn_const.mul (hw_sm.of_le le_top))) hΩ hq,
      ContDiffOn.partialSnd_sub hwt_sm (contDiffOn_const.mul (hw_sm.of_le le_top)) hΩ hq,
      hE_t (η, t)]
    simp only [← smul_eq_mul, partialSnd_const_smul]
    ring
  have hF_e_eq : EqOn (_root_.partialFst F) (fun q ↦ E q * _root_.partialFst w q) Ω := by
    intro q hq'
    rw [ContDiffOn.partialFst_mul (hE_sm.of_le le_top) (hw_sm.of_le le_top) hΩ hq', hE_e q]
    ring
  have hF_ee : _root_.partialFst (_root_.partialFst F) (η, t) =
      E (η, t) * _root_.partialFst (_root_.partialFst w) (η, t) := by
    have hwe_sm : ContDiffOn ℝ 1 (_root_.partialFst w) Ω :=
      (hw_sm.partialFst hΩ).of_le le_top
    rw [partialFst_congrOn hΩ hq hF_e_eq,
      ContDiffOn.partialFst_mul (hE_sm.of_le le_top) hwe_sm hΩ hq, hE_e (η, t)]
    ring
  have hw_t : _root_.partialSnd w (η, t) =
      deriv (fun τ ↦ Real.telegraphKernel μ v τ (η / 2)) t := rfl
  have hw_tt : _root_.partialSnd (_root_.partialSnd w) (η, t) =
      deriv (deriv (fun τ ↦ Real.telegraphKernel μ v τ (η / 2))) t := rfl
  have hw_e : ∀ x : ℝ, |x| < c * t → _root_.partialFst w (x, t) =
      (1 / 2 : ℝ) * deriv (Real.telegraphKernel μ v t) (x / 2) := by
    intro x hx
    dsimp only [_root_.partialFst, w]
    have hhalf_x : |x / 2| < v * t := by
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; dsimp only [v]; linarith
    have hcone_open : IsOpen {r : ℝ × ℝ | 0 < r.1 ∧ |r.2| < v * r.1} :=
      (isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) (continuous_const.mul continuous_fst))
    have hk_diff : DifferentiableAt ℝ (Real.telegraphKernel μ v t) (x / 2) :=
      (Real.contDiffOn_telegraphKernel μ hv).differentiableAt_snd
        hcone_open le_top (p := (t, x / 2)) ⟨ht, hhalf_x⟩
    have hlin : HasDerivAt (fun ξ : ℝ ↦ ξ / 2) (1 / 2 : ℝ) x := by
      simpa using (hasDerivAt_id x).div_const (2 : ℝ)
    change deriv ((Real.telegraphKernel μ v t) ∘ fun ξ : ℝ ↦ ξ / 2) x = _
    rw [(hk_diff.hasDerivAt.comp x hlin).deriv]
    ring
  have hw_ee : _root_.partialFst (_root_.partialFst w) (η, t) =
      (1 / 4 : ℝ) * deriv (deriv (Real.telegraphKernel μ v t)) (η / 2) := by
    have hwe_sm : ContDiffOn ℝ 1 (_root_.partialFst w) Ω :=
      (hw_sm.partialFst hΩ).of_le le_top
    have hdk_diff : DifferentiableAt ℝ (deriv (Real.telegraphKernel μ v t)) (η / 2) := by
      have hslice :
          DifferentiableAt ℝ (fun u : ℝ ↦ 2 * _root_.partialFst w (2 * u, t)) (η / 2) := by
        have hcomp : ContDiffOn ℝ 1 (fun u : ℝ ↦ _root_.partialFst w (2 * u, t))
            {u : ℝ | |u| < v * t} :=
          hwe_sm.comp (by fun_prop : ContDiff ℝ 1 fun u : ℝ ↦ (2 * u, t)).contDiffOn
            (fun (u : ℝ) (hu : |u| < v * t) ↦ by
              refine (⟨ht, ?_⟩ : (2 * u, t) ∈ Ω)
              rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
              dsimp only [v] at hu; linarith)
        have hopen_u : IsOpen {u : ℝ | |u| < v * t} := isOpen_lt continuous_abs continuous_const
        have hhalf_η : |η / 2| < v * t := by
          rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; dsimp only [v]; linarith
        exact ((hcomp.differentiableOn one_ne_zero _ hhalf_η).differentiableAt
          (hopen_u.mem_nhds hhalf_η)).const_mul 2
      have hev_u : (fun u : ℝ ↦ deriv (Real.telegraphKernel μ v t) u) =ᶠ[𝓝 (η / 2)]
          fun u ↦ 2 * _root_.partialFst w (2 * u, t) := by
        have hopen_u : IsOpen {u : ℝ | |u| < v * t} := isOpen_lt continuous_abs continuous_const
        have hhalf_η : |η / 2| < v * t := by
          rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; dsimp only [v]; linarith
        filter_upwards [hopen_u.mem_nhds hhalf_η] with u hu
        have h2u : |2 * u| < c * t := by
          rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]; dsimp only [v] at hu; linarith
        rw [hw_e (2 * u) h2u, mul_div_cancel_left₀ u (two_ne_zero (α := ℝ))]
        ring
      exact hslice.congr_of_eventuallyEq hev_u
    have hev_x : (fun x : ℝ ↦ _root_.partialFst w (x, t)) =ᶠ[𝓝 η]
        fun x ↦ (1 / 2 : ℝ) * deriv (Real.telegraphKernel μ v t) (x / 2) := by
      have hopen_x : IsOpen {x : ℝ | |x| < c * t} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen_x.mem_nhds hη] with x hx
      exact hw_e x hx
    change deriv (fun x : ℝ ↦ _root_.partialFst w (x, t)) η = _
    rw [hev_x.deriv_eq]
    have hlin : HasDerivAt (fun ξ : ℝ ↦ ξ / 2) (1 / 2 : ℝ) η := by
      simpa using (hasDerivAt_id η).div_const (2 : ℝ)
    change deriv (((1 / 2 : ℝ) • deriv (Real.telegraphKernel μ v t)) ∘ fun ξ : ℝ ↦ ξ / 2) η = _
    rw [(((hdk_diff.hasDerivAt.const_smul (1 / 2 : ℝ)).comp η hlin)).deriv]
    simp only [smul_eq_mul]
    ring
  rw [boundaryPdeOp_def, partialEta_eq_partialFst, partialTime2D_eq_partialSnd]
  have h1_t : _root_.partialSnd (fun q ↦ boundarySideDensity lam p c q.1 q.2) (η, t) =
      _root_.partialSnd F (η, t) := partialSnd_congrOn hΩ hq heq_F
  have h2_tt : _root_.partialSnd (_root_.partialSnd (fun q ↦ boundarySideDensity lam p c q.1 q.2))
      (η, t) = _root_.partialSnd (_root_.partialSnd F) (η, t) := by
    have h1_eq : EqOn (_root_.partialSnd (fun q ↦ boundarySideDensity lam p c q.1 q.2))
        (_root_.partialSnd F) Ω := fun r hr ↦ partialSnd_congrOn hΩ hr heq_F
    exact partialSnd_congrOn hΩ hq h1_eq
  have h2_ee : _root_.partialFst (_root_.partialFst (fun q ↦ boundarySideDensity lam p c q.1 q.2))
      (η, t) = _root_.partialFst (_root_.partialFst F) (η, t) := by
    have h1_eq : EqOn (_root_.partialFst (fun q ↦ boundarySideDensity lam p c q.1 q.2))
        (_root_.partialFst F) Ω := fun r hr ↦ partialFst_congrOn hΩ hr heq_F
    exact partialFst_congrOn hΩ hq h1_eq
  have hhalf_abs : |η / 2| < v * t := by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; dsimp only [v]; linarith
  have hpde := Real.telegraphKernel_pde μ hv ht hhalf_abs
  have heq_q : boundarySideDensity lam p c (η, t).1 (η, t).2 = F (η, t) := heq_F hq
  rw [h2_tt, h1_t, h2_ee, heq_q, hF_tt, hF_t_eq hq, hF_ee, hw_tt, hw_t, hw_ee]
  have hcoef1 : 2 * (lam - α) = 2 * μ := by dsimp only [α, μ]; ring
  have hcoef0 : α ^ 2 - 2 * lam * α + lam ^ 2 * (1 - p ^ 2) = 0 := by dsimp only [α]; ring
  calc
    E (η, t) * (deriv (deriv (fun τ ↦ Real.telegraphKernel μ v τ (η / 2))) t -
        2 * α * deriv (fun τ ↦ Real.telegraphKernel μ v τ (η / 2)) t + α ^ 2 * w (η, t)) +
      2 * lam * (E (η, t) * (deriv (fun τ ↦ Real.telegraphKernel μ v τ (η / 2)) t - α * w (η, t))) -
      c ^ 2 * (E (η, t) * ((1 / 4 : ℝ) * deriv (deriv (Real.telegraphKernel μ v t)) (η / 2))) +
      lam ^ 2 * (1 - p ^ 2) * (E (η, t) * w (η, t))
      = E (η, t) * (deriv (deriv (fun τ ↦ Real.telegraphKernel μ v τ (η / 2))) t +
          2 * (lam - α) * deriv (fun τ ↦ Real.telegraphKernel μ v τ (η / 2)) t -
          v ^ 2 * deriv (deriv (Real.telegraphKernel μ v t)) (η / 2) +
          (α ^ 2 - 2 * lam * α + lam ^ 2 * (1 - p ^ 2)) * w (η, t)) := by
        dsimp only [v]; ring
    _ = E (η, t) * (deriv (deriv (fun τ ↦ Real.telegraphKernel μ v τ (η / 2))) t +
          2 * μ * deriv (fun τ ↦ Real.telegraphKernel μ v τ (η / 2)) t -
          v ^ 2 * deriv (deriv (Real.telegraphKernel μ v t)) (η / 2)) := by
        rw [hcoef1, hcoef0]; ring
    _ = 0 := by rw [hpde, mul_zero]

/-- General two-parameter Bessel family solving the boundary PDE prior to fixing `A` and `B`
from the total interior edge mass. -/
def boundarySideDensityGen (lam p c A B η t : ℝ) : ℝ :=
  Real.exp (-lam * t) *
    (A * Real.besselI 0 (lam * p / c * Real.sqrt ((c * t) ^ 2 - η ^ 2)) +
      B * deriv (fun τ ↦ Real.besselI 0 (lam * p / c * Real.sqrt ((c * τ) ^ 2 - η ^ 2))) t)

/-- Definitional unfolding of `boundarySideDensityGen`. -/
theorem boundarySideDensityGen_def (lam p c A B η t : ℝ) :
    boundarySideDensityGen lam p c A B η t =
      Real.exp (-lam * t) *
        (A * Real.besselI 0 (lam * p / c * Real.sqrt ((c * t) ^ 2 - η ^ 2)) +
          B * deriv (fun τ ↦ Real.besselI 0 (lam * p / c * Real.sqrt ((c * τ) ^ 2 - η ^ 2))) t) :=
  by rfl

/-- Total edge integral Eq. (35) of the general Bessel solution
`boundarySideDensityGen` over `η ∈ (-c t, c t)` for `0 < lam`, `0 < p`, `0 < c`, `0 < t`. -/
theorem integral_boundarySideDensity_gen {lam p c : ℝ}
    (hlam : 0 < lam) (hp : 0 < p) (hc : 0 < c) {t : ℝ} (ht : 0 < t) (A B : ℝ) :
    ∫ η in (-(c * t))..(c * t), boundarySideDensityGen lam p c A B η t =
      Real.exp (-lam * t) *
        ((B * c + A * c / (lam * p)) * Real.exp (lam * p * t) +
          (B * c - A * c / (lam * p)) * Real.exp (-lam * p * t) - 2 * B * c) := by
  set a : ℝ := c * t
  set K : ℝ := lam * p / c
  have ha : 0 < a := mul_pos hc ht
  have hK : K ≠ 0 := by dsimp only [K]; positivity
  have hlam' : lam ≠ 0 := hlam.ne'
  have hp' : p ≠ 0 := hp.ne'
  have hc' : c ≠ 0 := hc.ne'
  have hKa : K * a = lam * p * t := by dsimp only [K, a]; field_simp [hc']
  let f0 : ℝ → ℝ := fun η ↦ Real.besselI 0 (K * Real.sqrt (a ^ 2 - η ^ 2))
  let f1 : ℝ → ℝ := fun η ↦ (K * a / Real.sqrt (a ^ 2 - η ^ 2)) *
    Real.besselI 1 (K * Real.sqrt (a ^ 2 - η ^ 2))
  let df : ℝ → ℝ := fun η ↦
    deriv (fun τ ↦ Real.besselI 0 (K * Real.sqrt ((c * τ) ^ 2 - η ^ 2))) t
  have hf0_int : IntervalIntegrable f0 volume (-a) a := by
    have hb0 : Continuous (Real.besselI (0 : ℝ)) := by
      simpa using Real.continuous_besselI_natCast 0
    have hcont : Continuous f0 :=
      hb0.comp (continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))))
    exact hcont.intervalIntegrable (-a) a
  have hf1_int : IntervalIntegrable f1 volume (-a) a :=
    Real.intervalIntegrable_besselI_one_div_sqrt a K
  have hdf_eq : ∀ η ∈ Ioo (-a) a, df η = c * f1 η := by
    intro η hη
    have habs : |η| < |c| * t := by
      rw [abs_of_pos hc, abs_lt]
      exact ⟨hη.1, hη.2⟩
    have hd := (Real.hasDerivAt_besselI_zero_sqrt_cone K hc' ht habs).deriv
    dsimp only [df, f1, a]
    rw [hd]
    ring
  have hae_ne : ∀ᵐ η : ℝ, η ≠ a := by
    rw [ae_iff]; simp
  have hdf_int : IntervalIntegrable df volume (-a) a := by
    refine (hf1_int.const_mul c).congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae_ne] with η hne hη
    rw [uIoc_of_le (by linarith : -a ≤ a)] at hη
    exact (hdf_eq η ⟨hη.1, lt_of_le_of_ne hη.2 hne⟩).symm
  have hind_df : ∫ η in (-a)..a, df η = c * ∫ η in (-a)..a, f1 η := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_ne] with η hne hη
    rw [uIoc_of_le (by linarith : -a ≤ a)] at hη
    exact hdf_eq η ⟨hη.1, lt_of_le_of_ne hη.2 hne⟩
  have hfun : (fun η ↦ boundarySideDensityGen lam p c A B η t) =
      fun η ↦ Real.exp (-lam * t) * (A * f0 η + B * df η) := by
    ext η; dsimp only [boundarySideDensityGen, f0, df, K, a]
  change ∫ η in (-a)..a, boundarySideDensityGen lam p c A B η t = _
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hf0_int.const_mul A) (hdf_int.const_mul B),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hind_df]
  have hI0 : ∫ η in (-a)..a, f0 η = (Real.exp (K * a) - Real.exp (-(K * a))) / K :=
    Real.integral_besselI_zero_sqrt_sq_sub_sq ha hK
  have hI1 : ∫ η in (-a)..a, f1 η = Real.exp (K * a) + Real.exp (-(K * a)) - 2 :=
    Real.integral_besselI_one_div_sqrt_sq_sub_sq ha K
  rw [hI0, hI1, hKa]
  dsimp only [K]
  field_simp [hlam', hp', hc']
  ring

/-- Uniqueness of the coefficients `A = λ p / (4 c)` and `B = 1 / (4 c)` obtained by matching
the general integral Eq. (35) against the total interior edge probability
`(1 / 2) e^{-λ t (1 - p)} - (1 / 2) e^{-λ t}` for all `t > 0`. -/
theorem boundarySideDensity_unique_coeffs {lam p c A B : ℝ}
    (hlam : 0 < lam) (hp : 0 < p) (hc : 0 < c)
    (hmatch : ∀ t : ℝ, 0 < t →
      ∫ η in (-(c * t))..(c * t), boundarySideDensityGen lam p c A B η t =
        (1 / 2 : ℝ) * Real.exp (-lam * t * (1 - p)) - (1 / 2 : ℝ) * Real.exp (-lam * t)) :
    A = lam * p / (4 * c) ∧ B = 1 / (4 * c) := by
  have hlam' : lam ≠ 0 := hlam.ne'
  have hp' : p ≠ 0 := hp.ne'
  have hc' : c ≠ 0 := hc.ne'
  have hlp : 0 < lam * p := mul_pos hlam hp
  set α : ℝ := B * c + A * c / (lam * p) - 1 / 2
  set β : ℝ := B * c - A * c / (lam * p)
  set γ : ℝ := 1 / 2 - 2 * B * c
  have hcomb : ∀ t : ℝ, 0 < t →
      α * Real.exp (lam * p * t) + β * Real.exp (-(lam * p * t)) + γ = 0 := by
    intro t ht
    have h1 := hmatch t ht
    rw [integral_boundarySideDensity_gen hlam hp hc ht A B] at h1
    have h2 := congrArg (fun x ↦ Real.exp (lam * t) * x) h1
    have hexp1 : Real.exp (lam * t) * Real.exp (-lam * t) = 1 := by
      rw [← Real.exp_add, show lam * t + -lam * t = 0 by ring, Real.exp_zero]
    have hexp2 : Real.exp (lam * t) * Real.exp (-lam * t * (1 - p)) = Real.exp (lam * p * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2' : (B * c + A * c / (lam * p)) * Real.exp (lam * p * t) +
        (B * c - A * c / (lam * p)) * Real.exp (-lam * p * t) - 2 * B * c =
        (1 / 2 : ℝ) * Real.exp (lam * p * t) - 1 / 2 := by
      have hlhs : Real.exp (lam * t) * (Real.exp (-lam * t) *
          ((B * c + A * c / (lam * p)) * Real.exp (lam * p * t) +
            (B * c - A * c / (lam * p)) * Real.exp (-lam * p * t) - 2 * B * c)) =
          (B * c + A * c / (lam * p)) * Real.exp (lam * p * t) +
            (B * c - A * c / (lam * p)) * Real.exp (-lam * p * t) - 2 * B * c := by
        rw [← mul_assoc, hexp1, one_mul]
      have hrhs : Real.exp (lam * t) * ((1 / 2 : ℝ) * Real.exp (-lam * t * (1 - p)) -
          (1 / 2 : ℝ) * Real.exp (-lam * t)) = (1 / 2 : ℝ) * Real.exp (lam * p * t) - 1 / 2 := by
        calc
          Real.exp (lam * t) * ((1 / 2 : ℝ) * Real.exp (-lam * t * (1 - p)) -
              (1 / 2 : ℝ) * Real.exp (-lam * t))
            = (1 / 2 : ℝ) * (Real.exp (lam * t) * Real.exp (-lam * t * (1 - p))) -
                (1 / 2 : ℝ) * (Real.exp (lam * t) * Real.exp (-lam * t)) := by ring
          _ = (1 / 2 : ℝ) * Real.exp (lam * p * t) - 1 / 2 := by rw [hexp2, hexp1, mul_one]
      rw [← hlhs, ← hrhs]; exact h2
    dsimp only [α, β, γ]
    rw [show -(lam * p * t) = -lam * p * t by ring]
    linear_combination h2'
  have hlim_exp : ∀ k : ℝ, 0 < k → Tendsto (fun t : ℝ ↦ Real.exp (-k * t)) atTop (𝓝 0) := by
    intro k hk
    have hneg : Tendsto (fun t : ℝ ↦ -k * t) atTop atBot := by
      have h1 : Tendsto (fun t : ℝ ↦ -(k * t)) atTop atBot :=
        Filter.tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hk tendsto_id)
      simpa only [neg_mul] using h1
    exact Real.tendsto_exp_atBot.comp hneg
  have hlim1 := hlim_exp (lam * p) hlp
  have hlim2 := hlim_exp (2 * lam * p) (by positivity)
  have hα : α = 0 := by
    have hev : (fun t : ℝ ↦ α + β * Real.exp (-2 * lam * p * t) +
        γ * Real.exp (-lam * p * t)) =ᶠ[atTop] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have h0 := congrArg (fun x ↦ Real.exp (-lam * p * t) * x) (hcomb t ht)
      rw [mul_zero] at h0
      have hexp0 : Real.exp (-lam * p * t) * Real.exp (lam * p * t) = 1 := by
        rw [← Real.exp_add, show -lam * p * t + lam * p * t = 0 by ring, Real.exp_zero]
      have hexp2 : Real.exp (-lam * p * t) * Real.exp (-(lam * p * t)) =
          Real.exp (-2 * lam * p * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        α + β * Real.exp (-2 * lam * p * t) + γ * Real.exp (-lam * p * t)
          = α * (Real.exp (-lam * p * t) * Real.exp (lam * p * t)) +
              β * (Real.exp (-lam * p * t) * Real.exp (-(lam * p * t))) +
              γ * Real.exp (-lam * p * t) := by rw [hexp0, mul_one, hexp2]
        _ = Real.exp (-lam * p * t) *
              (α * Real.exp (lam * p * t) + β * Real.exp (-(lam * p * t)) + γ) := by ring
        _ = 0 := h0
    have htend : Tendsto (fun t : ℝ ↦ α + β * Real.exp (-2 * lam * p * t) +
        γ * Real.exp (-lam * p * t)) atTop (𝓝 (α + β * 0 + γ * 0)) := by
      have h2' : Tendsto (fun t : ℝ ↦ β * Real.exp (-2 * lam * p * t)) atTop (𝓝 (β * 0)) := by
        convert hlim2.const_mul β using 2 with t; ring
      have h1' : Tendsto (fun t : ℝ ↦ γ * Real.exp (-lam * p * t)) atTop (𝓝 (γ * 0)) := by
        convert hlim1.const_mul γ using 2 with t; ring
      exact ((tendsto_const_nhds (x := α)).add h2').add h1'
    linarith [tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)]
  have hγ : γ = 0 := by
    have hev : (fun t : ℝ ↦ β * Real.exp (-lam * p * t) + γ) =ᶠ[atTop] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have h0 := hcomb t ht
      rw [hα, zero_mul, zero_add] at h0
      simpa [neg_mul] using h0
    have htend : Tendsto (fun t : ℝ ↦ β * Real.exp (-lam * p * t) + γ) atTop (𝓝 (β * 0 + γ)) := by
      have h1' : Tendsto (fun t : ℝ ↦ β * Real.exp (-lam * p * t)) atTop (𝓝 (β * 0)) := by
        convert hlim1.const_mul β using 2 with t; ring
      exact h1'.add (tendsto_const_nhds (x := γ))
    linarith [tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)]
  have hB : B = 1 / (4 * c) := by dsimp only [γ] at hγ; field_simp [hc'] at hγ ⊢; linarith
  have hA : A = lam * p / (4 * c) := by
    dsimp only [α] at hα; rw [hB] at hα; field_simp [hlam', hp', hc'] at hα ⊢; linarith
  exact ⟨hA, hB⟩

/-- Total interior probability mass of `boundarySideDensity` on `(-c t, c t)` equals
`(1 / 2) e^{-λ t (1 - p)} - (1 / 2) e^{-λ t}`. -/
theorem integral_boundarySideDensity {lam p c : ℝ}
    (hlam : 0 < lam) (hp : 0 < p) (hc : 0 < c) {t : ℝ} (ht : 0 < t) :
    ∫ η in (-(c * t))..(c * t), boundarySideDensity lam p c η t =
      (1 / 2 : ℝ) * Real.exp (-lam * t * (1 - p)) - (1 / 2 : ℝ) * Real.exp (-lam * t) := by
  have hlam' : lam ≠ 0 := hlam.ne'
  have hp' : p ≠ 0 := hp.ne'
  have hc' : c ≠ 0 := hc.ne'
  have hfun : (fun η ↦ boundarySideDensity lam p c η t) =
      fun η ↦ boundarySideDensityGen lam p c (lam * p / (4 * c)) (1 / (4 * c)) η t := by
    ext η; dsimp only [boundarySideDensity, boundarySideDensityGen]; ring
  rw [hfun, integral_boundarySideDensity_gen hlam hp hc ht]
  have hc1 : (1 / (4 * c)) * c + (lam * p / (4 * c)) * c / (lam * p) = 1 / 2 := by
    field_simp [hlam', hp', hc']; ring
  have hc2 : (1 / (4 * c)) * c - (lam * p / (4 * c)) * c / (lam * p) = 0 := by
    field_simp [hlam', hp', hc']; ring
  have hc3 : 2 * (1 / (4 * c)) * c = 1 / 2 := by
    field_simp [hc']; ring
  rw [hc1, hc2, hc3, zero_mul, add_zero, mul_sub, ← mul_assoc,
    mul_comm (Real.exp (-lam * t)) (1 / 2 : ℝ), mul_assoc, ← Real.exp_add,
    show -lam * t + lam * p * t = -lam * t * (1 - p) by ring]

/-! ### 3. Boundary characteristic function ODE and
formula -/

/-- Explicit boundary characteristic function (Theorem 6, Eq. (36)) on the top-right edge
`X(t) + Y(t) = c t` (including the two vertex atoms at `(c t, 0)` and `(0, c t)`). -/
def boundaryChfFormula (lam p c alpha t : ℝ) : ℂ :=
  (1 / 2 : ℂ) * Complex.exp (-(lam : ℂ) * t) *
    telegraphChfFactor ((lam : ℂ) * p)
      (Complex.sqrt (((lam : ℂ) * p) ^ 2 - ((alpha : ℂ) * c) ^ 2)) t

/-- Definitional unfolding of `boundaryChfFormula`. -/
theorem boundaryChfFormula_def (lam p c alpha t : ℝ) :
    boundaryChfFormula lam p c alpha t =
      (1 / 2 : ℂ) * Complex.exp (-(lam : ℂ) * t) *
        telegraphChfFactor ((lam : ℂ) * p)
          (Complex.sqrt (((lam : ℂ) * p) ^ 2 - ((alpha : ℂ) * c) ^ 2)) t := by rfl

/-- When `λ² p² - α² c² ≠ 0`, `boundaryChfFormula` matches the literal square-root quotient
expression Eq. (36) of Theorem 6. -/
theorem boundaryChfFormula_eq_div {lam p c alpha : ℝ}
    (hR : ((lam : ℂ) * p) ^ 2 - ((alpha : ℂ) * c) ^ 2 ≠ 0) (t : ℝ) :
    boundaryChfFormula lam p c alpha t =
      (Complex.exp (-(lam : ℂ) * t) / 4) *
        ((1 + (lam : ℂ) * p / Complex.sqrt (((lam : ℂ) * p) ^ 2 - ((alpha : ℂ) * c) ^ 2)) *
            Complex.exp (t * Complex.sqrt (((lam : ℂ) * p) ^ 2 - ((alpha : ℂ) * c) ^ 2)) +
          (1 - (lam : ℂ) * p / Complex.sqrt (((lam : ℂ) * p) ^ 2 - ((alpha : ℂ) * c) ^ 2)) *
            Complex.exp (-t * Complex.sqrt (((lam : ℂ) * p) ^ 2 - ((alpha : ℂ) * c) ^ 2))) := by
  set R : ℂ := Complex.sqrt (((lam : ℂ) * p) ^ 2 - ((alpha : ℂ) * c) ^ 2)
  have hR0 : R ≠ 0 := by
    intro hzero
    apply hR
    have hsq := Complex.sq_sqrt (((lam : ℂ) * p) ^ 2 - ((alpha : ℂ) * c) ^ 2)
    rw [← hsq]
    change R ^ 2 = 0
    rw [hzero]
    ring
  rw [boundaryChfFormula_def]
  change (1 / 2 : ℂ) * Complex.exp (-(lam : ℂ) * t) *
      telegraphChfFactor ((lam : ℂ) * p) R t = _
  rw [telegraphChfFactor_eq_div hR0 t,
    show R * (t : ℂ) = (t : ℂ) * R by ring,
    show -R * (t : ℂ) = -(t : ℂ) * R by ring]
  ring

private lemma hasDerivAt_telegraphChfFactor_local (mu z : ℂ) (t : ℝ) :
    HasDerivAt (telegraphChfFactor mu z)
      (z * Complex.sinh (z * t) + mu * Complex.cosh (z * t)) t := by
  by_cases hz : z = 0
  · subst hz
    have hfun : telegraphChfFactor mu 0 = fun s : ℝ ↦ 1 + mu * (s : ℂ) := by
      ext s; simp [telegraphChfFactor_def]
    rw [hfun]
    simpa using ((hasDerivAt_const t (1 : ℂ)).fun_add ((Complex.ofRealCLM.hasDerivAt).const_mul mu))
  · have hfun : telegraphChfFactor mu z = fun s : ℝ ↦
        Complex.cosh (z * s) + (mu / z) * Complex.sinh (z * s) := by
      ext s; simp [telegraphChfFactor_def, hz, div_eq_mul_inv, mul_left_comm, mul_comm]
    rw [hfun]
    have hinner : HasDerivAt (fun s : ℝ ↦ z * (s : ℂ)) z t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z
    refine (((Complex.hasDerivAt_cosh (z * t)).comp t hinner).fun_add
      (((Complex.hasDerivAt_sinh (z * t)).comp t hinner).const_mul (mu / z))).congr_deriv ?_
    field_simp [hz]

private lemma hasDerivAt_telegraphChfFactor_deriv_local (mu z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ z * Complex.sinh (z * s) + mu * Complex.cosh (z * s))
      (z ^ 2 * telegraphChfFactor mu z t) t := by
  have hinner : HasDerivAt (fun s : ℝ ↦ z * (s : ℂ)) z t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z
  refine ((((Complex.hasDerivAt_sinh (z * t)).comp t hinner).const_mul z).fun_add
    (((Complex.hasDerivAt_cosh (z * t)).comp t hinner).const_mul mu)).congr_deriv ?_
  by_cases hz : z = 0
  · subst hz; simp [telegraphChfFactor_def]
  · simp only [telegraphChfFactor_def, hz, ↓reduceIte]; field_simp [hz]

/-- `boundaryChfFormula` satisfies the second-order boundary characteristic ODE together with
both initial conditions at `t = 0`. -/
theorem boundaryChfFormula_solves_ode (lam p c alpha : ℝ) :
    let f : ℝ → ℂ := boundaryChfFormula lam p c alpha
    (∀ t : ℝ,
      deriv (deriv f) t + 2 * (lam : ℂ) * deriv f t +
        ((c : ℂ) ^ 2 * (alpha : ℂ) ^ 2 + (lam : ℂ) ^ 2 * (1 - (p : ℂ) ^ 2)) * f t = 0) ∧
      f 0 = 1 / 2 ∧
      deriv f 0 = -(lam : ℂ) * (1 - p) / 2 := by
  intro f
  set mu : ℂ := (lam : ℂ) * p
  set R : ℂ := Complex.sqrt (((lam : ℂ) * p) ^ 2 - ((alpha : ℂ) * c) ^ 2)
  set e : ℝ → ℂ := fun t ↦ (1 / 2 : ℂ) * Complex.exp (-(lam : ℂ) * t)
  set u : ℝ → ℂ := telegraphChfFactor mu R
  set u' : ℝ → ℂ := fun t ↦ R * Complex.sinh (R * t) + mu * Complex.cosh (R * t)
  have hf_eq : f = fun t ↦ e t * u t := funext fun t ↦ boundaryChfFormula_def lam p c alpha t
  have he : ∀ t, HasDerivAt e (-(lam : ℂ) * e t) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ -(lam : ℂ) * (s : ℂ)) (-(lam : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(lam : ℂ))
    refine (((Complex.hasDerivAt_exp (-(lam : ℂ) * t)).comp t hlin).const_mul
      (1 / 2 : ℂ)).congr_deriv ?_
    dsimp only [e]; ring
  have hu := hasDerivAt_telegraphChfFactor_local mu R
  have hu' := hasDerivAt_telegraphChfFactor_deriv_local mu R
  set f1 : ℝ → ℂ := fun t ↦ e t * (u' t - (lam : ℂ) * u t)
  set f2 : ℝ → ℂ := fun t ↦ e t * ((R ^ 2 + (lam : ℂ) ^ 2) * u t - 2 * (lam : ℂ) * u' t)
  have hf1 : ∀ t, HasDerivAt f (f1 t) t := fun t ↦ by
    rw [hf_eq]; refine ((he t).mul (hu t)).congr_deriv ?_; dsimp only [f1]; ring
  have hf2 : ∀ t, HasDerivAt f1 (f2 t) t := fun t ↦ by
    refine ((he t).mul ((hu' t).sub ((hu t).const_mul (lam : ℂ)))).congr_deriv ?_
    dsimp only [f2, u', u, Pi.sub_apply]; ring
  have hd1 : deriv f = f1 := funext fun t ↦ (hf1 t).deriv
  have hd2 : deriv (deriv f) = f2 := by rw [hd1]; exact funext fun t ↦ (hf2 t).deriv
  have hR2 : R ^ 2 = ((lam : ℂ) * p) ^ 2 - ((alpha : ℂ) * c) ^ 2 :=
    Complex.sq_sqrt (((lam : ℂ) * p) ^ 2 - ((alpha : ℂ) * c) ^ 2)
  refine ⟨fun t ↦ ?_, ?_, ?_⟩
  · rw [hd2, hd1, hf_eq]; dsimp only [f2, f1]
    have hfac : e t * ((R ^ 2 + (lam : ℂ) ^ 2) * u t - 2 * (lam : ℂ) * u' t) +
        2 * (lam : ℂ) * (e t * (u' t - (lam : ℂ) * u t)) +
        ((c : ℂ) ^ 2 * (alpha : ℂ) ^ 2 + (lam : ℂ) ^ 2 * (1 - (p : ℂ) ^ 2)) * (e t * u t) =
        e t * u t * (R ^ 2 - (lam : ℂ) ^ 2 +
          (c : ℂ) ^ 2 * (alpha : ℂ) ^ 2 + (lam : ℂ) ^ 2 * (1 - (p : ℂ) ^ 2)) := by ring
    rw [hfac, hR2]; ring
  · rw [hf_eq]; simp [e, u, telegraphChfFactor_def]
  · rw [hd1]; dsimp only [f1]; simp [e, u, u', telegraphChfFactor_def, mu]; ring

/-- Fourier transform of `boundarySideDensity` on `(-c t, c t)` plus the two vertex atoms
`(1 / 4) e^{-λ t} (e^{i α c t} + e^{-i α c t}) = (1 / 2) e^{-λ t} cos(α c t)` equals
`boundaryChfFormula lam p c alpha t`. -/
theorem integral_cexp_mul_boundarySideDensity_add_atoms {lam p c : ℝ}
    (hc : 0 < c) {t : ℝ} (ht : 0 < t) (alpha : ℝ)
    (hR : ((lam : ℂ) * p) ^ 2 - ((alpha : ℂ) * c) ^ 2 ≠ 0) :
    (∫ η in (-(c * t))..(c * t),
        Complex.exp ((alpha : ℂ) * η * Complex.I) * (boundarySideDensity lam p c η t : ℂ)) +
      (1 / 2 : ℂ) * Complex.exp (-(lam : ℂ) * t) * Complex.cos ((alpha : ℂ) * c * t) =
      boundaryChfFormula lam p c alpha t := by
  set μ : ℝ := lam * p
  set v : ℝ := c / 2
  set R : ℂ := Complex.sqrt (((lam : ℂ) * p) ^ 2 - ((alpha : ℂ) * c) ^ 2)
  have hv : 0 < v := half_pos hc
  have hR2 : R ^ 2 = (μ : ℂ) ^ 2 - (((2 * alpha : ℝ) : ℂ) * v) ^ 2 := by
    dsimp only [R, μ, v]; rw [Complex.sq_sqrt]; push_cast; ring
  have hR0 : R ≠ 0 := by
    intro hzero; apply hR
    have hsq := Complex.sq_sqrt (((lam : ℂ) * p) ^ 2 - ((alpha : ℂ) * c) ^ 2)
    rw [← hsq]; change R ^ 2 = 0; rw [hzero]; ring
  have hae_ne : ∀ᵐ η : ℝ, η ≠ 2 * (v * t) := by rw [ae_iff]; simp
  have hcongr : (∫ η in (-(c * t))..(c * t),
        Complex.exp ((alpha : ℂ) * η * Complex.I) * (boundarySideDensity lam p c η t : ℂ)) =
      (1 / 4 : ℂ) * Complex.exp (-(lam : ℂ) * t * (1 - p)) *
        ∫ η in (-(2 * (v * t)))..(2 * (v * t)),
          Complex.exp (((2 * alpha : ℝ) : ℂ) * (η / 2) * Complex.I) *
            (Real.telegraphKernel μ v t (η / 2) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul,
      show -(c * t) = -(2 * (v * t)) by dsimp only [v]; ring,
      show c * t = 2 * (v * t) by dsimp only [v]; ring]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_ne] with η hne hη
    rw [uIoc_of_le (by linarith [mul_pos hv ht] : -(2 * (v * t)) ≤ 2 * (v * t))] at hη
    have habs : |η| < c * t := by
      rw [abs_lt]; have hct : 2 * (v * t) = c * t := by dsimp only [v]; ring
      exact ⟨by linarith [hη.1], by linarith [lt_of_le_of_ne hη.2 hne]⟩
    rw [boundarySideDensity_eq_telegraphKernel hc ht habs]; dsimp only [μ, v]; push_cast; ring
  have hdiv := intervalIntegral.integral_comp_div
    (fun u : ℝ ↦ Complex.exp (((2 * alpha : ℝ) : ℂ) * u * Complex.I) *
      (Real.telegraphKernel μ v t u : ℂ)) (two_ne_zero (α := ℝ))
    (a := -(2 * (v * t))) (b := 2 * (v * t))
  rw [neg_div, mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ)), real_smul] at hdiv
  have hft := Real.integral_cexp_mul_telegraphKernel μ hv ht (2 * alpha) hR2 hR0
  push_cast at hcongr hdiv hft
  rw [hcongr, hdiv, hft, boundaryChfFormula_def]
  change (1 / 4 : ℂ) * Complex.exp (-(lam : ℂ) * t * (1 - p)) *
      (2 * (Complex.exp (-((μ : ℂ) * t)) *
        (Complex.cosh ((t : ℂ) * R) + (μ : ℂ) / R * Complex.sinh ((t : ℂ) * R) -
          Complex.cos (2 * (alpha : ℂ) * v * t)))) +
      (1 / 2 : ℂ) * Complex.exp (-(lam : ℂ) * t) * Complex.cos ((alpha : ℂ) * c * t) =
    (1 / 2 : ℂ) * Complex.exp (-(lam : ℂ) * t) * telegraphChfFactor ((lam : ℂ) * p) R t
  simp only [telegraphChfFactor_def, hR0, ↓reduceIte]
  have hexp : Complex.exp (-(lam : ℂ) * t * (1 - p)) * Complex.exp (-((μ : ℂ) * t)) =
      Complex.exp (-(lam : ℂ) * t) := by
    rw [← Complex.exp_add]; congr 1; dsimp only [μ]; push_cast; ring
  have hcos : Complex.cos (2 * (alpha : ℂ) * v * t) = Complex.cos ((alpha : ℂ) * c * t) := by
    congr 1; dsimp only [v]; push_cast; ring
  rw [hcos, show (R * (t : ℂ)) = (t : ℂ) * R by ring]
  calc
    (1 / 4 : ℂ) * Complex.exp (-(lam : ℂ) * t * (1 - p)) *
        (2 * (Complex.exp (-((μ : ℂ) * t)) *
          (Complex.cosh ((t : ℂ) * R) + (μ : ℂ) / R * Complex.sinh ((t : ℂ) * R) -
            Complex.cos ((alpha : ℂ) * c * t)))) +
        (1 / 2 : ℂ) * Complex.exp (-(lam : ℂ) * t) * Complex.cos ((alpha : ℂ) * c * t)
      = (1 / 2 : ℂ) * (Complex.exp (-(lam : ℂ) * t * (1 - p)) * Complex.exp (-((μ : ℂ) * t))) *
          (Complex.cosh ((t : ℂ) * R) + (μ : ℂ) * (Complex.sinh ((t : ℂ) * R) / R)) +
          (1 / 2 : ℂ) * (Complex.exp (-(lam : ℂ) * t) -
            Complex.exp (-(lam : ℂ) * t * (1 - p)) * Complex.exp (-((μ : ℂ) * t))) *
            Complex.cos ((alpha : ℂ) * c * t) := by ring
    _ = (1 / 2 : ℂ) * Complex.exp (-(lam : ℂ) * t) *
          (Complex.cosh ((t : ℂ) * R) + ((lam : ℂ) * p) * (Complex.sinh ((t : ℂ) * R) / R)) := by
        rw [hexp]; dsimp only [μ]; push_cast; ring

end Papers.arxiv_2408_01825
