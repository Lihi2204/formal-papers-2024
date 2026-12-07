module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Basquens, Antonio Lasanta, Emanuel
   Mompó, Valle Varo, Eduardo J. S. Villaseñor, "Spacetime symmetries and geometric diffusion",
   arXiv:2403.12270 (v2), https://arxiv.org/abs/2403.12270, DOI:
   https://doi.org/10.1088/1751-8121/ad5a57. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md and
   README.md#formalization-notes.
-/

public import Papers.arxiv_2403_12270.ExactSpacetimeMetrics
public import Papers.arxiv_2403_12270.NariaiAndBertottiKasner

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Exact Lorentzian Manifold Instances & Relativistic Fokker–Planck Bridges
(Nariai & Bertotti–Kasner)

Specializes the general 4D diagonal Lorentzian metric and mass-shell coordinate engine
(`DiagonalSpacetimeMetrics.lean`, `DiagonalMassShellBridge.lean`, and helpers in
`ExactSpacetimeMetrics.lean`) to the Nariai and Bertotti–Kasner spacetimes studied in Section 4.3
(Eqs. (24)–(25)) of Basquens, Lasanta, Mompó, Varo, and Villaseñor (`arXiv:2403.12270v2`), equipping
each with genuine `ContMDiffNondegenerateMetric`, `IsLorentzianMetric 3`, `TimeOrientation`,
`Orientation`, and `RestrictedFrameFiber` structures and proving bidirectional bridges between the
intrinsic geometric `SatisfiesMassShellFokkerPlanck` PDE and the Section 4.3 coordinate /
symmetry-reduced PDEs:

1. **Nariai (`nariaiMetric`, Section 4.3, Eq. (24))**:
   - `nariai_geometricFP_to_coordinateFP_at`, `nariai_geometricFP_to_coordinateFP`,
     `nariai_geometricFP_to_reduced` (yielding `SatisfiesNariaiReducedFPOf`), and
     `nariai_coordinateFP_to_geometricFP`.
2. **Bertotti–Kasner (`bertottiKasnerMetric`, Section 4.3, Eq. (25))**:
   - `bertottiKasner_geometricFP_to_coordinateFP_at`, `bertottiKasner_geometricFP_to_coordinateFP`,
     `bertottiKasner_geometricFP_to_reduced` (yielding `SatisfiesBertottiKasnerReducedFPOf`), and
     `bertottiKasner_coordinateFP_to_geometricFP`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Set
open Topology TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal Manifold Matrix Papers.arxiv_2403_12270

namespace Papers.arxiv_2403_12270

/-! ### 1. Nariai Spacetime (Section 4.3, Eq. (24)) -/

section ExactNariai

/-- Coordinate domain `{x | sin x₂ ≠ 0}` of the `(t, x, θ, φ)` charts for Nariai and
Bertotti–Kasner spacetimes. -/
@[expose] def nariaiDomain : TopologicalSpace.Opens (Fin 4 → ℝ) where
  carrier := {x | Real.sin (x 2) ≠ 0}
  is_open' := isOpen_ne_fun (Real.continuous_sin.comp (continuous_apply 2)) continuous_const

/-- Diagonal metric coefficients `(1, Λ⁻¹ cosh²(√Λ t), Λ⁻¹, Λ⁻¹ sin²θ)` of Nariai spacetime. -/
@[expose] def nariaiCoeffs (Λ : ℝ) : Fin 4 → (Fin 4 → ℝ) → ℝ :=
  ![fun _ ↦ 1, fun x ↦ Real.cosh (Real.sqrt Λ * x 0) ^ 2 / Λ, fun _ ↦ Λ⁻¹,
    fun x ↦ Real.sin (x 2) ^ 2 / Λ]

private lemma nariaiCoeffs_0 (Λ : ℝ) (x : Fin 4 → ℝ) : nariaiCoeffs Λ 0 x = 1 := rfl
private lemma nariaiCoeffs_1 (Λ : ℝ) (x : Fin 4 → ℝ) :
    nariaiCoeffs Λ 1 x = Real.cosh (Real.sqrt Λ * x 0) ^ 2 / Λ := rfl
private lemma nariaiCoeffs_2 (Λ : ℝ) (x : Fin 4 → ℝ) : nariaiCoeffs Λ 2 x = Λ⁻¹ := rfl
private lemma nariaiCoeffs_3 (Λ : ℝ) (x : Fin 4 → ℝ) :
    nariaiCoeffs Λ 3 x = Real.sin (x 2) ^ 2 / Λ := rfl

private lemma nariaiCoeffs_smooth (Λ : ℝ) (K : Fin 4) :
    ContDiffOn ℝ ∞ (nariaiCoeffs Λ K) nariaiDomain := by
  fin_cases K
  · exact contDiffOn_const
  · exact (((Real.contDiff_cosh.comp (contDiff_const.mul (diagProj 0).contDiff)).pow 2).div_const
      Λ).contDiffOn
  · exact contDiffOn_const
  · exact (((Real.contDiff_sin.comp (diagProj 2).contDiff).pow 2).div_const Λ).contDiffOn

private lemma nariaiCoeffs_pos {Λ : ℝ} (hΛ : 0 < Λ) (K : Fin 4) (x : Fin 4 → ℝ)
    (hx : x ∈ nariaiDomain) :
    0 < nariaiCoeffs Λ K x := by
  change Real.sin (x 2) ≠ 0 at hx
  fin_cases K
  · norm_num [nariaiCoeffs]
  · exact div_pos (sq_pos_of_pos (Real.cosh_pos _)) hΛ
  · exact inv_pos.mpr hΛ
  · exact div_pos (sq_pos_of_ne_zero hx) hΛ

/-- Smooth nondegenerate Lorentzian metric of Nariai spacetime on `nariaiDomain`. -/
def nariaiMetric {Λ : ℝ} (hΛ : 0 < Λ) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := nariaiDomain) :=
  diagLorentzMetric nariaiDomain (nariaiCoeffs Λ) (nariaiCoeffs_smooth Λ) (nariaiCoeffs_pos hΛ)

/-- Lorentzian signature `IsLorentzianMetric 3` of `nariaiMetric`. -/
theorem isLorentzianMetric_nariaiMetric {Λ : ℝ} (hΛ : 0 < Λ) :
    IsLorentzianMetric 3 (nariaiMetric hΛ) :=
  isLorentzianMetric_diagLorentzMetric nariaiDomain (nariaiCoeffs Λ)
    (nariaiCoeffs_smooth Λ) (nariaiCoeffs_pos hΛ)

/-- Future time orientation `∂_t` of `nariaiMetric`. -/
def nariaiTimeOrientation {Λ : ℝ} (hΛ : 0 < Λ) :
    TimeOrientation (nariaiMetric hΛ) :=
  diagLorentzTimeOrientation nariaiDomain (nariaiCoeffs Λ)
    (nariaiCoeffs_smooth Λ) (nariaiCoeffs_pos hΛ)

/-- Coordinate orientation of `nariaiDomain`. -/
def nariaiOrientation :
    TauCeti.Manifold.Orientation 𝓘(ℝ, Fin 4 → ℝ) nariaiDomain (Fin 4) :=
  diagLorentzOrientation nariaiDomain

/-- Normalized coordinate restricted frame at `x ∈ nariaiDomain`. -/
def nariaiRestrictedFrame {Λ : ℝ} (hΛ : 0 < Λ) (x : nariaiDomain) :
    RestrictedFrameFiber (isLorentzianMetric_nariaiMetric hΛ)
      (nariaiTimeOrientation hΛ) nariaiOrientation x :=
  diagLorentzRestrictedFrame nariaiDomain (nariaiCoeffs Λ)
    (nariaiCoeffs_smooth Λ) (nariaiCoeffs_pos hΛ) x

/-- Identification of `diagMassShellTimeVel` with `nariaiTimeVel`. -/
theorem nariai_diagTimeVel_eq (Λ m : ℝ) (x : Fin 4 → ℝ) (w : Fin 3 → ℝ) :
    diagMassShellTimeVel (nariaiCoeffs Λ) m x w =
      nariaiTimeVel m Λ (x 0) (x 2) (w 0) (w 1) (w 2) := by
  have hntv : nariaiTimeVel m Λ (x 0) (x 2) (w 0) (w 1) (w 2) =
      Real.sqrt (m ^ 2 + (Real.cosh (Real.sqrt Λ * x 0) ^ 2 / Λ) * w 0 ^ 2 +
        Λ⁻¹ * (w 1 ^ 2 + Real.sin (x 2) ^ 2 * w 2 ^ 2)) := rfl
  rw [diagMassShellTimeVel_def, hntv]
  simp only [Fin.sum_univ_three, Fin.isValue]
  rw [show Fin.natAdd 1 (0 : Fin 3) = 1 from rfl, show Fin.natAdd 1 (1 : Fin 3) = 2 from rfl,
    show Fin.natAdd 1 (2 : Fin 3) = 3 from rfl,
    nariaiCoeffs_0, div_one, nariaiCoeffs_1, nariaiCoeffs_2, nariaiCoeffs_3]
  congr 1; ring

/-- Spatial Christoffel quadratic contractions `Γ^k_{μν} v^μ v^ν` (`k = 1, 2, 3`) of Nariai
spacetime. -/
theorem nariai_diagChristoffel_spatial {Λ : ℝ} (hΛ : 0 < Λ) {x : Fin 4 → ℝ}
    (hx : x ∈ nariaiDomain) (v : Fin 4 → ℝ) :
    let t := x 0
    let θ := x 2
    diagChristoffel (nariaiCoeffs Λ) x v v 1 =
        2 * Real.sqrt Λ * Real.tanh (Real.sqrt Λ * t) * v 0 * v 1 ∧
      diagChristoffel (nariaiCoeffs Λ) x v v 2 = -(Real.sin θ * Real.cos θ * v 3 ^ 2) ∧
      diagChristoffel (nariaiCoeffs Λ) x v v 3 = 2 * v 2 * v 3 * (Real.cos θ / Real.sin θ) := by
  intro t θ
  have hΛ_ne : Λ ≠ 0 := hΛ.ne'
  have hch_ne : Real.cosh (Real.sqrt Λ * t) ≠ 0 := (Real.cosh_pos _).ne'
  have hsin : Real.sin θ ≠ 0 := hx
  have hdch2 : HasDerivAt (fun r : ℝ ↦ Real.cosh (Real.sqrt Λ * r) ^ 2 / Λ)
      (2 * Real.cosh (Real.sqrt Λ * t) * (Real.sinh (Real.sqrt Λ * t) * Real.sqrt Λ) / Λ) t := by
    have harg : HasDerivAt (fun r : ℝ ↦ Real.sqrt Λ * r) (Real.sqrt Λ) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt Λ)
    have hc : HasDerivAt (fun r : ℝ ↦ Real.cosh (Real.sqrt Λ * r))
        (Real.sinh (Real.sqrt Λ * t) * Real.sqrt Λ) t :=
      (Real.hasDerivAt_cosh _).comp t harg
    convert (hc.pow 2).div_const Λ using 1; ring
  have hdsin2 : HasDerivAt (fun u : ℝ ↦ Real.sin u ^ 2 / Λ)
      (2 * Real.sin θ * Real.cos θ / Λ) θ := by
    convert ((Real.hasDerivAt_sin θ).pow 2).div_const Λ using 1; ring
  have hA0 : ∀ a, fderiv ℝ (nariaiCoeffs Λ 0) x a = 0 := fun a ↦ by
    change fderiv ℝ (Function.const (Fin 4 → ℝ) (1 : ℝ)) x a = 0; rw [fderiv_const]; rfl
  have hA2 : ∀ a, fderiv ℝ (nariaiCoeffs Λ 2) x a = 0 := fun a ↦ by
    change fderiv ℝ (Function.const (Fin 4 → ℝ) Λ⁻¹) x a = 0; rw [fderiv_const]; rfl
  have hA1 : ∀ a, fderiv ℝ (nariaiCoeffs Λ 1) x a =
      (2 * Real.cosh (Real.sqrt Λ * t) * (Real.sinh (Real.sqrt Λ * t) * Real.sqrt Λ) / Λ) *
        a 0 := fun a ↦ by
    change fderiv ℝ (fun y : Fin 4 → ℝ ↦ Real.cosh (Real.sqrt Λ * y 0) ^ 2 / Λ) x a = _
    exact fderiv_comp_coord4_apply 0 x a hdch2
  have hA3 : ∀ a, fderiv ℝ (nariaiCoeffs Λ 3) x a =
      (2 * Real.sin θ * Real.cos θ / Λ) * a 2 := fun a ↦ by
    change fderiv ℝ (fun y : Fin 4 → ℝ ↦ Real.sin (y 2) ^ 2 / Λ) x a = _
    exact fderiv_comp_coord4_apply 2 x a hdsin2
  refine ⟨?_, ?_, ?_⟩
  · rw [diagChristoffel_apply, Fin.sum_univ_four]
    simp only [Fin.isValue, hA0, hA1, hA2, hA3, diagStdVec_apply, Pi.single_apply,
      minkowskiSign_def, Fin.reduceEq, ite_true, ite_false]
    rw [nariaiCoeffs_1, Real.tanh_eq_sinh_div_cosh]
    field_simp [hΛ_ne, hch_ne]; ring
  · rw [diagChristoffel_apply, Fin.sum_univ_four]
    simp only [Fin.isValue, hA0, hA1, hA2, hA3, diagStdVec_apply, Pi.single_apply,
      minkowskiSign_def, Fin.reduceEq, ite_true, ite_false]
    rw [nariaiCoeffs_2]
    field_simp [hΛ_ne]; ring
  · rw [diagChristoffel_apply, Fin.sum_univ_four]
    simp only [Fin.isValue, hA0, hA1, hA2, hA3, diagStdVec_apply, Pi.single_apply,
      minkowskiSign_def, Fin.reduceEq, ite_true, ite_false]
    rw [nariaiCoeffs_3, show x 2 = θ from rfl]
    field_simp [hΛ_ne, hsin]; ring

private lemma nariai_diagCoord_pointwise_iff
    {m σ Λ : ℝ} (hΛ : 0 < Λ) {x : Fin 4 → ℝ} (hx : x ∈ nariaiDomain) (w : Fin 3 → ℝ)
    {f₇ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hx_diff : DifferentiableAt ℝ (fun y ↦ coord4From7 f₇ y w) x)
    (hw_c2 : ContDiffAt ℝ 2 (fun w' ↦ coord4From7 f₇ x w') w) :
    let v := diagFullVel (nariaiCoeffs Λ) m x w
    let f_coord := coord4From7 f₇
    ((diagMassShellTimeVel (nariaiCoeffs Λ) m x w *
        fderiv ℝ (fun y ↦ f_coord y w) x (diagStdVec 0) +
        ∑ i : Fin 3, w i * fderiv ℝ (fun y ↦ f_coord y w) x (diagStdVec (Fin.natAdd 1 i))) -
        ∑ i : Fin 3, diagChristoffel (nariaiCoeffs Λ) x v v (Fin.natAdd 1 i) *
          fderiv ℝ (fun w' ↦ f_coord x w') w (Pi.single i 1) =
      (σ ^ 2 / 2) *
        ((∑ i : Fin 3, ∑ j : Fin 3,
          ((if i = j then (1 : ℝ) else 0) / nariaiCoeffs Λ (Fin.natAdd 1 i) x +
            w i * w j / m ^ 2) *
            fderiv ℝ (fun w' ↦ fderiv ℝ (f_coord x) w' (Pi.single j 1)) w (Pi.single i 1)) +
          ∑ i : Fin 3, (3 * w i / m ^ 2) * fderiv ℝ (f_coord x) w (Pi.single i 1))) ↔
    (nariaiGeodesicSprayOf m Λ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) (w 2) =
      (σ ^ 2 / 2) *
        nariaiVerticalLaplacianOf m Λ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) (w 2)) := by
  intro v f_coord
  have h1 : 1 / nariaiCoeffs Λ 1 x = Λ / Real.cosh (Real.sqrt Λ * x 0) ^ 2 := by
    rw [nariaiCoeffs_1, one_div_div]
  have h2 : 1 / nariaiCoeffs Λ 2 x = Λ := by rw [nariaiCoeffs_2, one_div, inv_inv]
  have h3 : 1 / nariaiCoeffs Λ 3 x = Λ / Real.sin (x 2) ^ 2 := by
    rw [nariaiCoeffs_3, one_div_div]
  have hlap := diagVerticalLaplacian_fin3_eq_curried (m := m) h1 h2 h3
    (f₇ (x 0) (x 1) (x 2) (x 3)) w hw_c2
  have hlap' :
      (∑ i : Fin 3, ∑ j : Fin 3,
        ((if i = j then (1 : ℝ) else 0) / nariaiCoeffs Λ (Fin.natAdd 1 i) x +
          w i * w j / m ^ 2) *
          fderiv ℝ (fun w' ↦ fderiv ℝ (f_coord x) w' (Pi.single j 1)) w (Pi.single i 1)) +
        ∑ i : Fin 3, (3 * w i / m ^ 2) * fderiv ℝ (f_coord x) w (Pi.single i 1) =
      nariaiVerticalLaplacianOf m Λ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) (w 2) := by
    have heqA : (fun i : Fin 3 ↦ nariaiCoeffs Λ (Fin.natAdd 1 i) x) =
        ![nariaiCoeffs Λ 1 x, nariaiCoeffs Λ 2 x, nariaiCoeffs Λ 3 x] := by
      ext i; fin_cases i <;> rfl
    have hhlap :
        (∑ i : Fin 3, ∑ j : Fin 3,
          ((if i = j then (1 : ℝ) else 0) / nariaiCoeffs Λ (Fin.natAdd 1 i) x +
            w i * w j / m ^ 2) *
            fderiv ℝ (fun w' ↦ fderiv ℝ (f_coord x) w' (Pi.single j 1)) w (Pi.single i 1)) +
          ∑ i : Fin 3, (3 * w i / m ^ 2) * fderiv ℝ (f_coord x) w (Pi.single i 1) =
        (Λ / Real.cosh (Real.sqrt Λ * x 0) ^ 2 + w 0 ^ 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) z (w 1) (w 2)) u) (w 0) +
          (Λ + w 1 ^ 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) z (w 2)) u) (w 1) +
          (Λ / Real.sin (x 2) ^ 2 + w 2 ^ 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) z) u) (w 2) +
          (2 * w 0 * w 1 / m ^ 2) *
            deriv (fun u ↦ deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) u z (w 2)) (w 1)) (w 0) +
          (2 * w 0 * w 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) u (w 1) z) (w 2)) (w 0) +
          (2 * w 1 * w 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) u z) (w 2)) (w 1) +
          (3 * w 0 / m ^ 2) * deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) z (w 1) (w 2)) (w 0) +
          (3 * w 1 / m ^ 2) * deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) z (w 2)) (w 1) +
          (3 * w 2 / m ^ 2) * deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) z) (w 2) := by
      have hcongr : ∀ i : Fin 3, nariaiCoeffs Λ (Fin.natAdd 1 i) x =
          ![nariaiCoeffs Λ 1 x, nariaiCoeffs Λ 2 x, nariaiCoeffs Λ 3 x] i :=
        fun i ↦ congrFun heqA i
      simp_rw [hcongr]
      exact hlap
    exact hhlap
  have hsp := diagCoord7_spray_eq (A := nariaiCoeffs Λ) (m := m) hx_diff
    (hw_c2.differentiableAt (by decide))
  obtain ⟨hG1, hG2, hG3⟩ := nariai_diagChristoffel_spatial hΛ hx v
  have hv0 : v 0 = nariaiTimeVel m Λ (x 0) (x 2) (w 0) (w 1) (w 2) := by
    simp only [v, diagFullVel_zero, nariai_diagTimeVel_eq]
  have hv1 : v 1 = w 0 := diagFullVel_natAdd _ _ _ _ 0
  have hv2 : v 2 = w 1 := diagFullVel_natAdd _ _ _ _ 1
  have hv3 : v 3 = w 2 := diagFullVel_natAdd _ _ _ _ 2
  have hn_sp : nariaiGeodesicSprayOf m Λ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) (w 2) =
      nariaiTimeVel m Λ (x 0) (x 2) (w 0) (w 1) (w 2) *
          (deriv (fun s ↦ f₇ s (x 1) (x 2) (x 3) (w 0) (w 1) (w 2)) (x 0) -
            2 * Real.sqrt Λ * Real.tanh (Real.sqrt Λ * x 0) * w 0 *
              deriv (fun ux ↦ f₇ (x 0) (x 1) (x 2) (x 3) ux (w 1) (w 2)) (w 0)) +
        w 0 * deriv (fun y' ↦ f₇ (x 0) y' (x 2) (x 3) (w 0) (w 1) (w 2)) (x 1) +
        w 1 * deriv (fun θ' ↦ f₇ (x 0) (x 1) θ' (x 3) (w 0) (w 1) (w 2)) (x 2) +
        w 2 * deriv (fun φ' ↦ f₇ (x 0) (x 1) (x 2) φ' (w 0) (w 1) (w 2)) (x 3) +
        Real.sin (x 2) * Real.cos (x 2) * w 2 ^ 2 *
          deriv (fun vθ' ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) vθ' (w 2)) (w 1) -
        2 * w 1 * w 2 * (Real.cos (x 2) / Real.sin (x 2)) *
          deriv (fun vφ' ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) vφ') (w 2) := rfl
  rw [hlap', hsp, nariai_diagTimeVel_eq, hG1, hG2, hG3, hv0, hv1, hv2, hv3, hn_sp]
  have hs_eq : (nariaiTimeVel m Λ (x 0) (x 2) (w 0) (w 1) (w 2) *
        deriv (fun s ↦ f₇ s (x 1) (x 2) (x 3) (w 0) (w 1) (w 2)) (x 0) +
      w 0 * deriv (fun y' ↦ f₇ (x 0) y' (x 2) (x 3) (w 0) (w 1) (w 2)) (x 1) +
      w 1 * deriv (fun θ' ↦ f₇ (x 0) (x 1) θ' (x 3) (w 0) (w 1) (w 2)) (x 2) +
      w 2 * deriv (fun φ' ↦ f₇ (x 0) (x 1) (x 2) φ' (w 0) (w 1) (w 2)) (x 3)) -
    (2 * Real.sqrt Λ * Real.tanh (Real.sqrt Λ * x 0) *
        nariaiTimeVel m Λ (x 0) (x 2) (w 0) (w 1) (w 2) * w 0 *
        deriv (fun u₀ ↦ f₇ (x 0) (x 1) (x 2) (x 3) u₀ (w 1) (w 2)) (w 0) +
      -(Real.sin (x 2) * Real.cos (x 2) * w 2 ^ 2) *
        deriv (fun u₁ ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) u₁ (w 2)) (w 1) +
      2 * w 1 * w 2 * (Real.cos (x 2) / Real.sin (x 2)) *
        deriv (fun u₂ ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) u₂) (w 2)) =
    nariaiTimeVel m Λ (x 0) (x 2) (w 0) (w 1) (w 2) *
        (deriv (fun s ↦ f₇ s (x 1) (x 2) (x 3) (w 0) (w 1) (w 2)) (x 0) -
          2 * Real.sqrt Λ * Real.tanh (Real.sqrt Λ * x 0) * w 0 *
            deriv (fun ux ↦ f₇ (x 0) (x 1) (x 2) (x 3) ux (w 1) (w 2)) (w 0)) +
      w 0 * deriv (fun y' ↦ f₇ (x 0) y' (x 2) (x 3) (w 0) (w 1) (w 2)) (x 1) +
      w 1 * deriv (fun θ' ↦ f₇ (x 0) (x 1) θ' (x 3) (w 0) (w 1) (w 2)) (x 2) +
      w 2 * deriv (fun φ' ↦ f₇ (x 0) (x 1) (x 2) φ' (w 0) (w 1) (w 2)) (x 3) +
      Real.sin (x 2) * Real.cos (x 2) * w 2 ^ 2 *
        deriv (fun vθ' ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) vθ' (w 2)) (w 1) -
      2 * w 1 * w 2 * (Real.cos (x 2) / Real.sin (x 2)) *
        deriv (fun vφ' ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) vφ') (w 2) := by ring
  rw [hs_eq]

/-- Pointwise Nariai forward bridge at any `C²` point. -/
theorem nariai_geometricFP_to_coordinateFP_at
    {m σ Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ)
    {f : TotalSpace (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (M := nariaiDomain)) → ℝ}
    (t x θ φ vx vθ vφ : ℝ) (hsin : Real.sin θ ≠ 0)
    (hf_c2 : ContDiffAt ℝ 2 (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
        diagFlat nariaiDomain f p.1 p.2)
      (![t, x, θ, φ], diagFullVel (nariaiCoeffs Λ) m ![t, x, θ, φ] ![vx, vθ, vφ]))
    (hfp : SatisfiesMassShellFokkerPlanck
      (hg := isLorentzianMetric_nariaiMetric hΛ)
      (τ_or := nariaiTimeOrientation hΛ) (o := nariaiOrientation)
      (nariaiMetric hΛ) m σ f) :
    let f₇ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := coord7From4
      (fun y w' ↦ diagFlat nariaiDomain f y (diagFullVel (nariaiCoeffs Λ) m y w'))
    nariaiGeodesicSprayOf m Λ f₇ t x θ φ vx vθ vφ =
      (σ ^ 2 / 2) * nariaiVerticalLaplacianOf m Λ f₇ t x θ φ vx vθ vφ := by
  intro f₇
  let y₀ : Fin 4 → ℝ := ![t, x, θ, φ]
  let w₀ : Fin 3 → ℝ := ![vx, vθ, vφ]
  have hy_mem : y₀ ∈ nariaiDomain := hsin
  let x₀ : nariaiDomain := ⟨y₀, hy_mem⟩
  have hu_pde := diagLorentz_massShell_pde_at (nariaiCoeffs_smooth Λ) (nariaiCoeffs_pos hΛ) hm
    x₀ w₀ hf_c2 hfp
  have hf_coord : coord4From7 f₇ = fun y w' ↦ diagFlat nariaiDomain f y
      (diagFullVel (nariaiCoeffs Λ) m y w') := by
    funext y w'
    change diagFlat nariaiDomain f ![y 0, y 1, y 2, y 3]
        (diagFullVel (nariaiCoeffs Λ) m ![y 0, y 1, y 2, y 3] ![w' 0, w' 1, w' 2]) = _
    rw [fin4_vec4_eq, fin3_vec3_eq]
  have hfull_b : ContDiffAt ℝ 2 (fun y ↦ diagFullVel (nariaiCoeffs Λ) m y w₀) y₀ :=
    (contDiffAt_diagFullVel_base (nariaiCoeffs_smooth Λ) (nariaiCoeffs_pos hΛ) hm
      x₀ w₀).of_le (by simp)
  have hfull_v : ContDiffAt ℝ 2 (fun w' ↦ diagFullVel (nariaiCoeffs Λ) m y₀ w') w₀ :=
    (contDiff_diagFullVel_vel (nariaiCoeffs_pos hΛ) hm x₀).contDiffAt.of_le (by simp)
  have hdx : DifferentiableAt ℝ (fun y ↦ coord4From7 f₇ y w₀) y₀ := by
    rw [hf_coord]
    exact (hf_c2.differentiableAt (by decide)).comp y₀
      (differentiableAt_id.prodMk (hfull_b.differentiableAt (by decide)))
  have hwc2 : ContDiffAt ℝ 2 (fun w' ↦ coord4From7 f₇ y₀ w') w₀ := by
    rw [hf_coord]; exact hf_c2.comp w₀ (contDiffAt_const.prodMk hfull_v)
  rw [← hf_coord] at hu_pde
  have hpt := (nariai_diagCoord_pointwise_iff hΛ hy_mem w₀ hdx hwc2).mp hu_pde
  simpa only [y₀, w₀, vec4_0, vec4_1, vec4_2, vec4_3, vec3_0, vec3_1, vec3_2] using hpt

/-- **Nariai forward bridge**: any `C²` intrinsic geometric solution on `nariaiMetric` restricts
to `SatisfiesNariaiFokkerPlanckOf`. -/
theorem nariai_geometricFP_to_coordinateFP
    {m σ Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ)
    {f : TotalSpace (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (M := nariaiDomain)) → ℝ}
    (hf_c2 : ∀ x ∈ nariaiDomain, ∀ w : Fin 3 → ℝ,
      ContDiffAt ℝ 2 (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ diagFlat nariaiDomain f p.1 p.2)
        (x, diagFullVel (nariaiCoeffs Λ) m x w))
    (hfp : SatisfiesMassShellFokkerPlanck
      (hg := isLorentzianMetric_nariaiMetric hΛ)
      (τ_or := nariaiTimeOrientation hΛ) (o := nariaiOrientation)
      (nariaiMetric hΛ) m σ f) :
    SatisfiesNariaiFokkerPlanckOf m σ Λ
      (coord7From4 (fun y w' ↦ diagFlat nariaiDomain f y
        (diagFullVel (nariaiCoeffs Λ) m y w'))) :=
  fun t x θ φ vx vθ vφ hsin ↦
    nariai_geometricFP_to_coordinateFP_at hm hΛ t x θ φ vx vθ vφ hsin
      (hf_c2 ![t, x, θ, φ] hsin ![vx, vθ, vφ]) hfp

/-- **Nariai geometric symmetry reduction**: any `(𝔰𝔩(2, ℝ) ⊕ 𝔰𝔬(3))`-invariant `C²` intrinsic
solution `f` on `nariaiMetric` solves `SatisfiesNariaiReducedFPOf m σ Λ F`. -/
theorem nariai_geometricFP_to_reduced
    {m σ Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ)
    (F : ℝ → ℝ → ℝ → ℝ) (hF : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2))
    {f : TotalSpace (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (M := nariaiDomain)) → ℝ}
    (hf_c2 : ∀ x ∈ nariaiDomain, ∀ w : Fin 3 → ℝ,
      ContDiffAt ℝ 2 (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ diagFlat nariaiDomain f p.1 p.2)
        (x, diagFullVel (nariaiCoeffs Λ) m x w))
    (hf_symm : ∀ t x θ φ vx vθ vφ, Real.sin θ ≠ 0 →
      diagFlat nariaiDomain f ![t, x, θ, φ]
          (diagFullVel (nariaiCoeffs Λ) m ![t, x, θ, φ] ![vx, vθ, vφ]) =
        F t (nariaiKillingConserved3 Λ t vx) (deSitterSphereAngMom Λ θ vθ vφ))
    (hfp : SatisfiesMassShellFokkerPlanck
      (hg := isLorentzianMetric_nariaiMetric hΛ)
      (τ_or := nariaiTimeOrientation hΛ) (o := nariaiOrientation)
      (nariaiMetric hΛ) m σ f) :
    SatisfiesNariaiReducedFPOf m σ Λ F := by
  refine nariai_symmetric_fp_reduction hm hΛ F hF ?_
  intro t x θ φ vx vθ vφ hsin
  have h0 := nariai_geometricFP_to_coordinateFP hm hΛ hf_c2 hfp t x θ φ vx vθ vφ hsin
  let g₇ := coord7From4 (fun y w' ↦ diagFlat nariaiDomain f y
    (diagFullVel (nariaiCoeffs Λ) m y w'))
  have hU_sin : {θ' : ℝ | Real.sin θ' ≠ 0} ∈ 𝓝 θ :=
    (isOpen_ne_fun Real.continuous_sin continuous_const).mem_nhds hsin
  have hev_θ : (fun θ' ↦ g₇ t x θ' φ vx vθ vφ) =ᶠ[𝓝 θ]
      fun θ' ↦ F t (nariaiKillingConserved3 Λ t vx) (deSitterSphereAngMom Λ θ' vθ vφ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hU_sin, fun θ' hθ' ↦ hf_symm t x θ' φ vx vθ vφ hθ'⟩
  have hev_t : (fun s ↦ g₇ s x θ φ vx vθ vφ) =ᶠ[𝓝 t]
      fun s ↦ F s (nariaiKillingConserved3 Λ s vx) (deSitterSphereAngMom Λ θ vθ vφ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.univ, Filter.univ_mem, fun s _ ↦ hf_symm s x θ φ vx vθ vφ hsin⟩
  have hev_x : (fun y ↦ g₇ t y θ φ vx vθ vφ) =ᶠ[𝓝 x]
      fun _ ↦ F t (nariaiKillingConserved3 Λ t vx) (deSitterSphereAngMom Λ θ vθ vφ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.univ, Filter.univ_mem, fun y _ ↦ hf_symm t y θ φ vx vθ vφ hsin⟩
  have hev_φ : (fun φ' ↦ g₇ t x θ φ' vx vθ vφ) =ᶠ[𝓝 φ]
      fun _ ↦ F t (nariaiKillingConserved3 Λ t vx) (deSitterSphereAngMom Λ θ vθ vφ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.univ, Filter.univ_mem, fun φ' _ ↦ hf_symm t x θ φ' vx vθ vφ hsin⟩
  have hev_vx : (fun ux ↦ g₇ t x θ φ ux vθ vφ) =ᶠ[𝓝 vx]
      fun ux ↦ F t (nariaiKillingConserved3 Λ t ux) (deSitterSphereAngMom Λ θ vθ vφ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.univ, Filter.univ_mem, fun ux _ ↦ hf_symm t x θ φ ux vθ vφ hsin⟩
  have hev_vθ : (fun vθ' ↦ g₇ t x θ φ vx vθ' vφ) =ᶠ[𝓝 vθ]
      fun vθ' ↦ F t (nariaiKillingConserved3 Λ t vx) (deSitterSphereAngMom Λ θ vθ' vφ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.univ, Filter.univ_mem, fun vθ' _ ↦ hf_symm t x θ φ vx vθ' vφ hsin⟩
  have hev_vφ : (fun vφ' ↦ g₇ t x θ φ vx vθ vφ') =ᶠ[𝓝 vφ]
      fun vφ' ↦ F t (nariaiKillingConserved3 Λ t vx) (deSitterSphereAngMom Λ θ vθ vφ') :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.univ, Filter.univ_mem, fun vφ' _ ↦ hf_symm t x θ φ vx vθ vφ' hsin⟩
  have hdv_vx : (fun u ↦ deriv (fun w ↦ g₇ t x θ φ w vθ vφ) u) =
      fun u ↦ deriv (fun w ↦ F t (nariaiKillingConserved3 Λ t w)
        (deSitterSphereAngMom Λ θ vθ vφ)) u := by
    funext u; congr 1; funext w; exact hf_symm t x θ φ w vθ vφ hsin
  have hdv_vθ : (fun u ↦ deriv (fun w ↦ g₇ t x θ φ vx w vφ) u) =
      fun u ↦ deriv (fun w ↦ F t (nariaiKillingConserved3 Λ t vx)
        (deSitterSphereAngMom Λ θ w vφ)) u := by
    funext u; congr 1; funext w; exact hf_symm t x θ φ vx w vφ hsin
  have hdv_vφ : (fun u ↦ deriv (fun w ↦ g₇ t x θ φ vx vθ w) u) =
      fun u ↦ deriv (fun w ↦ F t (nariaiKillingConserved3 Λ t vx)
        (deSitterSphereAngMom Λ θ vθ w)) u := by
    funext u; congr 1; funext w; exact hf_symm t x θ φ vx vθ w hsin
  have hdv_vx_vθ : (fun u ↦ deriv (fun w ↦ g₇ t x θ φ u w vφ) vθ) =
      fun u ↦ deriv (fun w ↦ F t (nariaiKillingConserved3 Λ t u)
        (deSitterSphereAngMom Λ θ w vφ)) vθ := by
    funext u; congr 1; funext w; exact hf_symm t x θ φ u w vφ hsin
  have hdv_vx_vφ : (fun u ↦ deriv (fun w ↦ g₇ t x θ φ u vθ w) vφ) =
      fun u ↦ deriv (fun w ↦ F t (nariaiKillingConserved3 Λ t u)
        (deSitterSphereAngMom Λ θ vθ w)) vφ := by
    funext u; congr 1; funext w; exact hf_symm t x θ φ u vθ w hsin
  have hdv_vθ_vφ : (fun u ↦ deriv (fun w ↦ g₇ t x θ φ vx u w) vφ) =
      fun u ↦ deriv (fun w ↦ F t (nariaiKillingConserved3 Λ t vx)
        (deSitterSphereAngMom Λ θ u w)) vφ := by
    funext u; congr 1; funext w; exact hf_symm t x θ φ vx u w hsin
  have hsp_eq (A : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
      nariaiGeodesicSprayOf m Λ A t x θ φ vx vθ vφ =
        nariaiTimeVel m Λ t θ vx vθ vφ *
            (deriv (fun s ↦ A s x θ φ vx vθ vφ) t -
              2 * Real.sqrt Λ * Real.tanh (Real.sqrt Λ * t) * vx *
                deriv (fun ux ↦ A t x θ φ ux vθ vφ) vx) +
          vx * deriv (fun y ↦ A t y θ φ vx vθ vφ) x +
          vθ * deriv (fun θ' ↦ A t x θ' φ vx vθ vφ) θ +
          vφ * deriv (fun φ' ↦ A t x θ φ' vx vθ vφ) φ +
          Real.sin θ * Real.cos θ * vφ ^ 2 * deriv (fun vθ' ↦ A t x θ φ vx vθ' vφ) vθ -
          2 * vθ * vφ * (Real.cos θ / Real.sin θ) *
            deriv (fun vφ' ↦ A t x θ φ vx vθ vφ') vφ := rfl
  have hlap_eq (A : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
      nariaiVerticalLaplacianOf m Λ A t x θ φ vx vθ vφ =
        (Λ / Real.cosh (Real.sqrt Λ * t) ^ 2 + vx ^ 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun w ↦ A t x θ φ w vθ vφ) u) vx +
          (Λ + vθ ^ 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun w ↦ A t x θ φ vx w vφ) u) vθ +
          (Λ / Real.sin θ ^ 2 + vφ ^ 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun w ↦ A t x θ φ vx vθ w) u) vφ +
          (2 * vx * vθ / m ^ 2) *
            deriv (fun u ↦ deriv (fun w ↦ A t x θ φ u w vφ) vθ) vx +
          (2 * vx * vφ / m ^ 2) *
            deriv (fun u ↦ deriv (fun w ↦ A t x θ φ u vθ w) vφ) vx +
          (2 * vθ * vφ / m ^ 2) *
            deriv (fun u ↦ deriv (fun w ↦ A t x θ φ vx u w) vφ) vθ +
          (3 * vx / m ^ 2) * deriv (fun w ↦ A t x θ φ w vθ vφ) vx +
          (3 * vθ / m ^ 2) * deriv (fun w ↦ A t x θ φ vx w vφ) vθ +
          (3 * vφ / m ^ 2) * deriv (fun w ↦ A t x θ φ vx vθ w) vφ := rfl
  simpa only [hsp_eq, hlap_eq, g₇, hev_t.deriv_eq, hev_x.deriv_eq, hev_θ.deriv_eq, hev_φ.deriv_eq,
    hev_vx.deriv_eq, hev_vθ.deriv_eq, hev_vφ.deriv_eq, hdv_vx, hdv_vθ, hdv_vφ, hdv_vx_vθ,
    hdv_vx_vφ, hdv_vθ_vφ] using h0

/-- **Nariai converse bridge**: any `C²` coordinate solution `f₇` of `SatisfiesNariaiFokkerPlanckOf`
lifts to `SatisfiesMassShellFokkerPlanck` on `nariaiMetric`. -/
theorem nariai_coordinateFP_to_geometricFP
    {m σ Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ)
    {f₇ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf_c2 : ContDiffOn ℝ 2
      (fun q : (Fin 4 → ℝ) × (Fin 3 → ℝ) ↦ coord4From7 f₇ q.1 q.2)
      ((nariaiDomain : Set (Fin 4 → ℝ)) ×ˢ Set.univ))
    (hfp : SatisfiesNariaiFokkerPlanckOf m σ Λ f₇) :
    SatisfiesMassShellFokkerPlanck
      (hg := isLorentzianMetric_nariaiMetric hΛ)
      (τ_or := nariaiTimeOrientation hΛ) (o := nariaiOrientation)
      (nariaiMetric hΛ) m σ (diagCoordExtension nariaiDomain (coord4From7 f₇)) := by
  refine diagCoord_to_satisfiesMassShellFokkerPlanck
    (nariaiCoeffs_smooth Λ) (nariaiCoeffs_pos hΛ) hm hf_c2 ?_
  intro x hx w
  have hmem : (x, w) ∈ (nariaiDomain : Set (Fin 4 → ℝ)) ×ˢ (Set.univ : Set (Fin 3 → ℝ)) :=
    ⟨hx, trivial⟩
  have hopen : IsOpen ((nariaiDomain : Set (Fin 4 → ℝ)) ×ˢ (Set.univ : Set (Fin 3 → ℝ))) :=
    nariaiDomain.isOpen.prod isOpen_univ
  have hc2_pt : ContDiffAt ℝ 2 (fun q : (Fin 4 → ℝ) × (Fin 3 → ℝ) ↦ coord4From7 f₇ q.1 q.2)
      (x, w) := hf_c2.contDiffAt (hopen.mem_nhds hmem)
  have hx_diff : DifferentiableAt ℝ (fun y ↦ coord4From7 f₇ y w) x :=
    ((hc2_pt.comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide))
  have hw_c2 : ContDiffAt ℝ 2 (fun w' ↦ coord4From7 f₇ x w') w :=
    hc2_pt.comp w (contDiffAt_const.prodMk contDiffAt_id)
  exact (nariai_diagCoord_pointwise_iff hΛ hx w hx_diff hw_c2).mpr
    (hfp (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) (w 2) hx)

end ExactNariai

/-! ### 2. Bertotti–Kasner Spacetime (Section 4.3, Eq. (25)) -/

section ExactBertottiKasner

/-- Diagonal metric coefficients `(1, e^{2√Λ t}, Λ⁻¹, Λ⁻¹ sin²θ)` of Bertotti–Kasner
spacetime. -/
@[expose] def bertottiKasnerCoeffs (Λ : ℝ) : Fin 4 → (Fin 4 → ℝ) → ℝ :=
  ![fun _ ↦ 1, fun x ↦ Real.exp (2 * Real.sqrt Λ * x 0), fun _ ↦ Λ⁻¹,
    fun x ↦ Real.sin (x 2) ^ 2 / Λ]

private lemma bertottiKasnerCoeffs_0 (Λ : ℝ) (x : Fin 4 → ℝ) :
    bertottiKasnerCoeffs Λ 0 x = 1 := rfl
private lemma bertottiKasnerCoeffs_1 (Λ : ℝ) (x : Fin 4 → ℝ) :
    bertottiKasnerCoeffs Λ 1 x = Real.exp (2 * Real.sqrt Λ * x 0) := rfl
private lemma bertottiKasnerCoeffs_2 (Λ : ℝ) (x : Fin 4 → ℝ) :
    bertottiKasnerCoeffs Λ 2 x = Λ⁻¹ := rfl
private lemma bertottiKasnerCoeffs_3 (Λ : ℝ) (x : Fin 4 → ℝ) :
    bertottiKasnerCoeffs Λ 3 x = Real.sin (x 2) ^ 2 / Λ := rfl

private lemma bertottiKasnerCoeffs_smooth (Λ : ℝ) (K : Fin 4) :
    ContDiffOn ℝ ∞ (bertottiKasnerCoeffs Λ K) nariaiDomain := by
  fin_cases K
  · exact contDiffOn_const
  · exact (Real.contDiff_exp.comp (contDiff_const.mul (diagProj 0).contDiff)).contDiffOn
  · exact contDiffOn_const
  · exact (((Real.contDiff_sin.comp (diagProj 2).contDiff).pow 2).div_const Λ).contDiffOn

private lemma bertottiKasnerCoeffs_pos {Λ : ℝ} (hΛ : 0 < Λ) (K : Fin 4) (x : Fin 4 → ℝ)
    (hx : x ∈ nariaiDomain) :
    0 < bertottiKasnerCoeffs Λ K x := by
  change Real.sin (x 2) ≠ 0 at hx
  fin_cases K
  · norm_num [bertottiKasnerCoeffs]
  · exact Real.exp_pos _
  · exact inv_pos.mpr hΛ
  · exact div_pos (sq_pos_of_ne_zero hx) hΛ

/-- Smooth nondegenerate Lorentzian metric of Bertotti–Kasner spacetime on `nariaiDomain`. -/
def bertottiKasnerMetric {Λ : ℝ} (hΛ : 0 < Λ) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := nariaiDomain) :=
  diagLorentzMetric nariaiDomain (bertottiKasnerCoeffs Λ)
    (bertottiKasnerCoeffs_smooth Λ) (bertottiKasnerCoeffs_pos hΛ)

/-- Lorentzian signature `IsLorentzianMetric 3` of `bertottiKasnerMetric`. -/
theorem isLorentzianMetric_bertottiKasnerMetric {Λ : ℝ} (hΛ : 0 < Λ) :
    IsLorentzianMetric 3 (bertottiKasnerMetric hΛ) :=
  isLorentzianMetric_diagLorentzMetric nariaiDomain (bertottiKasnerCoeffs Λ)
    (bertottiKasnerCoeffs_smooth Λ) (bertottiKasnerCoeffs_pos hΛ)

/-- Future time orientation `∂_t` of `bertottiKasnerMetric`. -/
def bertottiKasnerTimeOrientation {Λ : ℝ} (hΛ : 0 < Λ) :
    TimeOrientation (bertottiKasnerMetric hΛ) :=
  diagLorentzTimeOrientation nariaiDomain (bertottiKasnerCoeffs Λ)
    (bertottiKasnerCoeffs_smooth Λ) (bertottiKasnerCoeffs_pos hΛ)

/-- Normalized coordinate restricted frame at `x ∈ nariaiDomain` for `bertottiKasnerMetric`. -/
def bertottiKasnerRestrictedFrame {Λ : ℝ} (hΛ : 0 < Λ) (x : nariaiDomain) :
    RestrictedFrameFiber (isLorentzianMetric_bertottiKasnerMetric hΛ)
      (bertottiKasnerTimeOrientation hΛ) nariaiOrientation x :=
  diagLorentzRestrictedFrame nariaiDomain (bertottiKasnerCoeffs Λ)
    (bertottiKasnerCoeffs_smooth Λ) (bertottiKasnerCoeffs_pos hΛ) x

/-- Identification of `diagMassShellTimeVel` with `bertottiKasnerTimeVel`. -/
theorem bertottiKasner_diagTimeVel_eq (Λ m : ℝ) (x : Fin 4 → ℝ) (w : Fin 3 → ℝ) :
    diagMassShellTimeVel (bertottiKasnerCoeffs Λ) m x w =
      bertottiKasnerTimeVel m Λ (x 0) (x 2) (w 0) (w 1) (w 2) := by
  have hbktv : bertottiKasnerTimeVel m Λ (x 0) (x 2) (w 0) (w 1) (w 2) =
      Real.sqrt (m ^ 2 + Real.exp (2 * Real.sqrt Λ * x 0) * w 0 ^ 2 +
        Λ⁻¹ * (w 1 ^ 2 + Real.sin (x 2) ^ 2 * w 2 ^ 2)) := rfl
  rw [diagMassShellTimeVel_def, hbktv]
  simp only [Fin.sum_univ_three, Fin.isValue]
  rw [show Fin.natAdd 1 (0 : Fin 3) = 1 from rfl, show Fin.natAdd 1 (1 : Fin 3) = 2 from rfl,
    show Fin.natAdd 1 (2 : Fin 3) = 3 from rfl,
    bertottiKasnerCoeffs_0, div_one, bertottiKasnerCoeffs_1, bertottiKasnerCoeffs_2,
    bertottiKasnerCoeffs_3]
  congr 1; ring

/-- Spatial Christoffel quadratic contractions `Γ^k_{μν} v^μ v^ν` (`k = 1, 2, 3`) of
Bertotti–Kasner spacetime. -/
theorem bertottiKasner_diagChristoffel_spatial {Λ : ℝ} (hΛ : 0 < Λ) {x : Fin 4 → ℝ}
    (hx : x ∈ nariaiDomain) (v : Fin 4 → ℝ) :
    let θ := x 2
    diagChristoffel (bertottiKasnerCoeffs Λ) x v v 1 = 2 * Real.sqrt Λ * v 0 * v 1 ∧
      diagChristoffel (bertottiKasnerCoeffs Λ) x v v 2 = -(Real.sin θ * Real.cos θ * v 3 ^ 2) ∧
      diagChristoffel (bertottiKasnerCoeffs Λ) x v v 3 =
        2 * v 2 * v 3 * (Real.cos θ / Real.sin θ) := by
  intro θ
  have hΛ_ne : Λ ≠ 0 := hΛ.ne'
  have hexp_ne : Real.exp (2 * Real.sqrt Λ * x 0) ≠ 0 := Real.exp_ne_zero _
  have hsin : Real.sin θ ≠ 0 := hx
  have hdexp : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * Real.sqrt Λ * r))
      (Real.exp (2 * Real.sqrt Λ * x 0) * (2 * Real.sqrt Λ)) (x 0) := by
    have harg : HasDerivAt (fun r : ℝ ↦ 2 * Real.sqrt Λ * r) (2 * Real.sqrt Λ) (x 0) := by
      simpa using (hasDerivAt_id (x 0)).const_mul (2 * Real.sqrt Λ)
    exact (Real.hasDerivAt_exp _).comp (x 0) harg
  have hdsin2 : HasDerivAt (fun u : ℝ ↦ Real.sin u ^ 2 / Λ)
      (2 * Real.sin θ * Real.cos θ / Λ) θ := by
    convert ((Real.hasDerivAt_sin θ).pow 2).div_const Λ using 1; ring
  have hA0 : ∀ a, fderiv ℝ (bertottiKasnerCoeffs Λ 0) x a = 0 := fun a ↦ by
    change fderiv ℝ (Function.const (Fin 4 → ℝ) (1 : ℝ)) x a = 0; rw [fderiv_const]; rfl
  have hA2 : ∀ a, fderiv ℝ (bertottiKasnerCoeffs Λ 2) x a = 0 := fun a ↦ by
    change fderiv ℝ (Function.const (Fin 4 → ℝ) Λ⁻¹) x a = 0; rw [fderiv_const]; rfl
  have hA1 : ∀ a, fderiv ℝ (bertottiKasnerCoeffs Λ 1) x a =
      (Real.exp (2 * Real.sqrt Λ * x 0) * (2 * Real.sqrt Λ)) * a 0 := fun a ↦ by
    change fderiv ℝ (fun y : Fin 4 → ℝ ↦ Real.exp (2 * Real.sqrt Λ * y 0)) x a = _
    exact fderiv_comp_coord4_apply 0 x a hdexp
  have hA3 : ∀ a, fderiv ℝ (bertottiKasnerCoeffs Λ 3) x a =
      (2 * Real.sin θ * Real.cos θ / Λ) * a 2 := fun a ↦ by
    change fderiv ℝ (fun y : Fin 4 → ℝ ↦ Real.sin (y 2) ^ 2 / Λ) x a = _
    exact fderiv_comp_coord4_apply 2 x a hdsin2
  refine ⟨?_, ?_, ?_⟩
  · rw [diagChristoffel_apply, Fin.sum_univ_four]
    simp only [Fin.isValue, hA0, hA1, hA2, hA3, diagStdVec_apply, Pi.single_apply,
      minkowskiSign_def, Fin.reduceEq, ite_true, ite_false]
    rw [bertottiKasnerCoeffs_1]
    field_simp [hexp_ne]; ring
  · rw [diagChristoffel_apply, Fin.sum_univ_four]
    simp only [Fin.isValue, hA0, hA1, hA2, hA3, diagStdVec_apply, Pi.single_apply,
      minkowskiSign_def, Fin.reduceEq, ite_true, ite_false]
    rw [bertottiKasnerCoeffs_2]
    field_simp [hΛ_ne]; ring
  · rw [diagChristoffel_apply, Fin.sum_univ_four]
    simp only [Fin.isValue, hA0, hA1, hA2, hA3, diagStdVec_apply, Pi.single_apply,
      minkowskiSign_def, Fin.reduceEq, ite_true, ite_false]
    rw [bertottiKasnerCoeffs_3, show x 2 = θ from rfl]
    field_simp [hΛ_ne, hsin]; ring

private lemma bertottiKasner_diagCoord_pointwise_iff
    {m σ Λ : ℝ} (hΛ : 0 < Λ) {x : Fin 4 → ℝ} (hx : x ∈ nariaiDomain) (w : Fin 3 → ℝ)
    {f₇ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hx_diff : DifferentiableAt ℝ (fun y ↦ coord4From7 f₇ y w) x)
    (hw_c2 : ContDiffAt ℝ 2 (fun w' ↦ coord4From7 f₇ x w') w) :
    let v := diagFullVel (bertottiKasnerCoeffs Λ) m x w
    let f_coord := coord4From7 f₇
    ((diagMassShellTimeVel (bertottiKasnerCoeffs Λ) m x w *
        fderiv ℝ (fun y ↦ f_coord y w) x (diagStdVec 0) +
        ∑ i : Fin 3, w i * fderiv ℝ (fun y ↦ f_coord y w) x (diagStdVec (Fin.natAdd 1 i))) -
        ∑ i : Fin 3, diagChristoffel (bertottiKasnerCoeffs Λ) x v v (Fin.natAdd 1 i) *
          fderiv ℝ (fun w' ↦ f_coord x w') w (Pi.single i 1) =
      (σ ^ 2 / 2) *
        ((∑ i : Fin 3, ∑ j : Fin 3,
          ((if i = j then (1 : ℝ) else 0) / bertottiKasnerCoeffs Λ (Fin.natAdd 1 i) x +
            w i * w j / m ^ 2) *
            fderiv ℝ (fun w' ↦ fderiv ℝ (f_coord x) w' (Pi.single j 1)) w (Pi.single i 1)) +
          ∑ i : Fin 3, (3 * w i / m ^ 2) * fderiv ℝ (f_coord x) w (Pi.single i 1))) ↔
    (bertottiKasnerGeodesicSprayOf m Λ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) (w 2) =
      (σ ^ 2 / 2) *
        bertottiKasnerVerticalLaplacianOf m Λ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) (w 2)) := by
  intro v f_coord
  have h1 : 1 / bertottiKasnerCoeffs Λ 1 x = Real.exp (-2 * Real.sqrt Λ * x 0) := by
    rw [bertottiKasnerCoeffs_1, one_div, ← Real.exp_neg]; congr 1; ring
  have h2 : 1 / bertottiKasnerCoeffs Λ 2 x = Λ := by rw [bertottiKasnerCoeffs_2, one_div, inv_inv]
  have h3 : 1 / bertottiKasnerCoeffs Λ 3 x = Λ / Real.sin (x 2) ^ 2 := by
    rw [bertottiKasnerCoeffs_3, one_div_div]
  have hlap := diagVerticalLaplacian_fin3_eq_curried (m := m) h1 h2 h3
    (f₇ (x 0) (x 1) (x 2) (x 3)) w hw_c2
  have hlap' :
      (∑ i : Fin 3, ∑ j : Fin 3,
        ((if i = j then (1 : ℝ) else 0) / bertottiKasnerCoeffs Λ (Fin.natAdd 1 i) x +
          w i * w j / m ^ 2) *
          fderiv ℝ (fun w' ↦ fderiv ℝ (f_coord x) w' (Pi.single j 1)) w (Pi.single i 1)) +
        ∑ i : Fin 3, (3 * w i / m ^ 2) * fderiv ℝ (f_coord x) w (Pi.single i 1) =
      bertottiKasnerVerticalLaplacianOf m Λ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) (w 2) := by
    have heqA : (fun i : Fin 3 ↦ bertottiKasnerCoeffs Λ (Fin.natAdd 1 i) x) =
        ![bertottiKasnerCoeffs Λ 1 x, bertottiKasnerCoeffs Λ 2 x,
          bertottiKasnerCoeffs Λ 3 x] := by ext i; fin_cases i <;> rfl
    have hhlap :
        (∑ i : Fin 3, ∑ j : Fin 3,
          ((if i = j then (1 : ℝ) else 0) / bertottiKasnerCoeffs Λ (Fin.natAdd 1 i) x +
            w i * w j / m ^ 2) *
            fderiv ℝ (fun w' ↦ fderiv ℝ (f_coord x) w' (Pi.single j 1)) w (Pi.single i 1)) +
          ∑ i : Fin 3, (3 * w i / m ^ 2) * fderiv ℝ (f_coord x) w (Pi.single i 1) =
        (Real.exp (-2 * Real.sqrt Λ * x 0) + w 0 ^ 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) z (w 1) (w 2)) u) (w 0) +
          (Λ + w 1 ^ 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) z (w 2)) u) (w 1) +
          (Λ / Real.sin (x 2) ^ 2 + w 2 ^ 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) z) u) (w 2) +
          (2 * w 0 * w 1 / m ^ 2) *
            deriv (fun u ↦ deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) u z (w 2)) (w 1)) (w 0) +
          (2 * w 0 * w 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) u (w 1) z) (w 2)) (w 0) +
          (2 * w 1 * w 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) u z) (w 2)) (w 1) +
          (3 * w 0 / m ^ 2) * deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) z (w 1) (w 2)) (w 0) +
          (3 * w 1 / m ^ 2) * deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) z (w 2)) (w 1) +
          (3 * w 2 / m ^ 2) * deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) z) (w 2) := by
      have hcongr : ∀ i : Fin 3, bertottiKasnerCoeffs Λ (Fin.natAdd 1 i) x =
          ![bertottiKasnerCoeffs Λ 1 x, bertottiKasnerCoeffs Λ 2 x,
            bertottiKasnerCoeffs Λ 3 x] i := fun i ↦ congrFun heqA i
      simp_rw [hcongr]
      exact hlap
    exact hhlap
  have hsp := diagCoord7_spray_eq (A := bertottiKasnerCoeffs Λ) (m := m) hx_diff
    (hw_c2.differentiableAt (by decide))
  obtain ⟨hG1, hG2, hG3⟩ := bertottiKasner_diagChristoffel_spatial hΛ hx v
  have hv0 : v 0 = bertottiKasnerTimeVel m Λ (x 0) (x 2) (w 0) (w 1) (w 2) := by
    simp only [v, diagFullVel_zero, bertottiKasner_diagTimeVel_eq Λ]
  have hv1 : v 1 = w 0 := diagFullVel_natAdd _ _ _ _ 0
  have hv2 : v 2 = w 1 := diagFullVel_natAdd _ _ _ _ 1
  have hv3 : v 3 = w 2 := diagFullVel_natAdd _ _ _ _ 2
  have hbk_sp :
      bertottiKasnerGeodesicSprayOf m Λ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) (w 2) =
        bertottiKasnerTimeVel m Λ (x 0) (x 2) (w 0) (w 1) (w 2) *
            (deriv (fun u ↦ f₇ u (x 1) (x 2) (x 3) (w 0) (w 1) (w 2)) (x 0) -
              2 * Real.sqrt Λ * w 0 *
                deriv (fun ur ↦ f₇ (x 0) (x 1) (x 2) (x 3) ur (w 1) (w 2)) (w 0)) +
          w 0 * deriv (fun r' ↦ f₇ (x 0) r' (x 2) (x 3) (w 0) (w 1) (w 2)) (x 1) +
          w 1 * deriv (fun θ' ↦ f₇ (x 0) (x 1) θ' (x 3) (w 0) (w 1) (w 2)) (x 2) +
          w 2 * deriv (fun φ' ↦ f₇ (x 0) (x 1) (x 2) φ' (w 0) (w 1) (w 2)) (x 3) +
          Real.sin (x 2) * Real.cos (x 2) * w 2 ^ 2 *
            deriv (fun vθ' ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) vθ' (w 2)) (w 1) -
          2 * w 1 * w 2 * (Real.cos (x 2) / Real.sin (x 2)) *
            deriv (fun vφ' ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) vφ') (w 2) := rfl
  rw [hlap', hsp, bertottiKasner_diagTimeVel_eq Λ, hG1, hG2, hG3, hv0, hv1, hv2, hv3, hbk_sp]
  have hs_eq : (bertottiKasnerTimeVel m Λ (x 0) (x 2) (w 0) (w 1) (w 2) *
        deriv (fun s ↦ f₇ s (x 1) (x 2) (x 3) (w 0) (w 1) (w 2)) (x 0) +
      w 0 * deriv (fun r' ↦ f₇ (x 0) r' (x 2) (x 3) (w 0) (w 1) (w 2)) (x 1) +
      w 1 * deriv (fun θ' ↦ f₇ (x 0) (x 1) θ' (x 3) (w 0) (w 1) (w 2)) (x 2) +
      w 2 * deriv (fun φ' ↦ f₇ (x 0) (x 1) (x 2) φ' (w 0) (w 1) (w 2)) (x 3)) -
    (2 * Real.sqrt Λ * bertottiKasnerTimeVel m Λ (x 0) (x 2) (w 0) (w 1) (w 2) * w 0 *
        deriv (fun u₀ ↦ f₇ (x 0) (x 1) (x 2) (x 3) u₀ (w 1) (w 2)) (w 0) +
      -(Real.sin (x 2) * Real.cos (x 2) * w 2 ^ 2) *
        deriv (fun u₁ ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) u₁ (w 2)) (w 1) +
      2 * w 1 * w 2 * (Real.cos (x 2) / Real.sin (x 2)) *
        deriv (fun u₂ ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) u₂) (w 2)) =
    bertottiKasnerTimeVel m Λ (x 0) (x 2) (w 0) (w 1) (w 2) *
        (deriv (fun u ↦ f₇ u (x 1) (x 2) (x 3) (w 0) (w 1) (w 2)) (x 0) -
          2 * Real.sqrt Λ * w 0 *
            deriv (fun ur ↦ f₇ (x 0) (x 1) (x 2) (x 3) ur (w 1) (w 2)) (w 0)) +
      w 0 * deriv (fun r' ↦ f₇ (x 0) r' (x 2) (x 3) (w 0) (w 1) (w 2)) (x 1) +
      w 1 * deriv (fun θ' ↦ f₇ (x 0) (x 1) θ' (x 3) (w 0) (w 1) (w 2)) (x 2) +
      w 2 * deriv (fun φ' ↦ f₇ (x 0) (x 1) (x 2) φ' (w 0) (w 1) (w 2)) (x 3) +
      Real.sin (x 2) * Real.cos (x 2) * w 2 ^ 2 *
        deriv (fun vθ' ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) vθ' (w 2)) (w 1) -
      2 * w 1 * w 2 * (Real.cos (x 2) / Real.sin (x 2)) *
        deriv (fun vφ' ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) vφ') (w 2) := by ring
  rw [hs_eq]

/-- Pointwise Bertotti–Kasner forward bridge at any `C²` point. -/
theorem bertottiKasner_geometricFP_to_coordinateFP_at
    {m σ Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ)
    {f : TotalSpace (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (M := nariaiDomain)) → ℝ}
    (t r θ φ vr vθ vφ : ℝ) (hsin : Real.sin θ ≠ 0)
    (hf_c2 : ContDiffAt ℝ 2 (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
        diagFlat nariaiDomain f p.1 p.2)
      (![t, r, θ, φ], diagFullVel (bertottiKasnerCoeffs Λ) m ![t, r, θ, φ] ![vr, vθ, vφ]))
    (hfp : SatisfiesMassShellFokkerPlanck
      (hg := isLorentzianMetric_bertottiKasnerMetric hΛ)
      (τ_or := bertottiKasnerTimeOrientation hΛ) (o := nariaiOrientation)
      (bertottiKasnerMetric hΛ) m σ f) :
    let f₇ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := coord7From4
      (fun y w' ↦ diagFlat nariaiDomain f y (diagFullVel (bertottiKasnerCoeffs Λ) m y w'))
    bertottiKasnerGeodesicSprayOf m Λ f₇ t r θ φ vr vθ vφ =
      (σ ^ 2 / 2) * bertottiKasnerVerticalLaplacianOf m Λ f₇ t r θ φ vr vθ vφ := by
  intro f₇
  let y₀ : Fin 4 → ℝ := ![t, r, θ, φ]
  let w₀ : Fin 3 → ℝ := ![vr, vθ, vφ]
  have hy_mem : y₀ ∈ nariaiDomain := hsin
  let x₀ : nariaiDomain := ⟨y₀, hy_mem⟩
  have hu_pde := diagLorentz_massShell_pde_at (bertottiKasnerCoeffs_smooth Λ)
    (bertottiKasnerCoeffs_pos hΛ) hm x₀ w₀ hf_c2 hfp
  have hf_coord : coord4From7 f₇ = fun y w' ↦ diagFlat nariaiDomain f y
      (diagFullVel (bertottiKasnerCoeffs Λ) m y w') := by
    funext y w'
    change diagFlat nariaiDomain f ![y 0, y 1, y 2, y 3]
        (diagFullVel (bertottiKasnerCoeffs Λ) m ![y 0, y 1, y 2, y 3] ![w' 0, w' 1, w' 2]) = _
    rw [fin4_vec4_eq, fin3_vec3_eq]
  have hfull_b : ContDiffAt ℝ 2 (fun y ↦ diagFullVel (bertottiKasnerCoeffs Λ) m y w₀) y₀ :=
    (contDiffAt_diagFullVel_base (bertottiKasnerCoeffs_smooth Λ) (bertottiKasnerCoeffs_pos hΛ) hm
      x₀ w₀).of_le (by simp)
  have hfull_v : ContDiffAt ℝ 2 (fun w' ↦ diagFullVel (bertottiKasnerCoeffs Λ) m y₀ w') w₀ :=
    (contDiff_diagFullVel_vel (bertottiKasnerCoeffs_pos hΛ) hm x₀).contDiffAt.of_le (by simp)
  have hdx : DifferentiableAt ℝ (fun y ↦ coord4From7 f₇ y w₀) y₀ := by
    rw [hf_coord]
    exact (hf_c2.differentiableAt (by decide)).comp y₀
      (differentiableAt_id.prodMk (hfull_b.differentiableAt (by decide)))
  have hwc2 : ContDiffAt ℝ 2 (fun w' ↦ coord4From7 f₇ y₀ w') w₀ := by
    rw [hf_coord]; exact hf_c2.comp w₀ (contDiffAt_const.prodMk hfull_v)
  rw [← hf_coord] at hu_pde
  have hpt := (bertottiKasner_diagCoord_pointwise_iff hΛ hy_mem w₀ hdx hwc2).mp hu_pde
  simpa only [y₀, w₀, vec4_0, vec4_1, vec4_2, vec4_3, vec3_0, vec3_1, vec3_2] using hpt

/-- **Bertotti–Kasner forward bridge**: any `C²` intrinsic geometric solution on
`bertottiKasnerMetric` restricts to `SatisfiesBertottiKasnerFokkerPlanckOf`. -/
theorem bertottiKasner_geometricFP_to_coordinateFP
    {m σ Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ)
    {f : TotalSpace (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (M := nariaiDomain)) → ℝ}
    (hf_c2 : ∀ x ∈ nariaiDomain, ∀ w : Fin 3 → ℝ,
      ContDiffAt ℝ 2 (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ diagFlat nariaiDomain f p.1 p.2)
        (x, diagFullVel (bertottiKasnerCoeffs Λ) m x w))
    (hfp : SatisfiesMassShellFokkerPlanck
      (hg := isLorentzianMetric_bertottiKasnerMetric hΛ)
      (τ_or := bertottiKasnerTimeOrientation hΛ) (o := nariaiOrientation)
      (bertottiKasnerMetric hΛ) m σ f) :
    SatisfiesBertottiKasnerFokkerPlanckOf m σ Λ
      (coord7From4 (fun y w' ↦ diagFlat nariaiDomain f y
        (diagFullVel (bertottiKasnerCoeffs Λ) m y w'))) :=
  fun t r θ φ vr vθ vφ hsin ↦
    bertottiKasner_geometricFP_to_coordinateFP_at hm hΛ t r θ φ vr vθ vφ hsin
      (hf_c2 ![t, r, θ, φ] hsin ![vr, vθ, vφ]) hfp

/-- **Bertotti–Kasner geometric symmetry reduction (Eq. (25))**: any
`(𝔰𝔩(2, ℝ) ⊕ 𝔰𝔬(3))`-invariant `C²` intrinsic solution `f` on `bertottiKasnerMetric` solves
`SatisfiesBertottiKasnerReducedFPOf`. -/
theorem bertottiKasner_geometricFP_to_reduced
    {m σ Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ)
    (F : ℝ → ℝ → ℝ → ℝ) (hF : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2))
    {f : TotalSpace (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (M := nariaiDomain)) → ℝ}
    (hf_c2 : ∀ x ∈ nariaiDomain, ∀ w : Fin 3 → ℝ,
      ContDiffAt ℝ 2 (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ diagFlat nariaiDomain f p.1 p.2)
        (x, diagFullVel (bertottiKasnerCoeffs Λ) m x w))
    (hf_symm : ∀ t r θ φ vr vθ vφ, Real.sin θ ≠ 0 →
      diagFlat nariaiDomain f ![t, r, θ, φ]
          (diagFullVel (bertottiKasnerCoeffs Λ) m ![t, r, θ, φ] ![vr, vθ, vφ]) =
        F t (bertottiKasnerMomentum Λ t vr) (deSitterSphereAngMom Λ θ vθ vφ))
    (hfp : SatisfiesMassShellFokkerPlanck
      (hg := isLorentzianMetric_bertottiKasnerMetric hΛ)
      (τ_or := bertottiKasnerTimeOrientation hΛ) (o := nariaiOrientation)
      (bertottiKasnerMetric hΛ) m σ f) :
    SatisfiesBertottiKasnerReducedFPOf m σ Λ F := by
  refine bertottiKasner_symmetric_fp_reduction hm hΛ F hF ?_
  intro t r θ φ vr vθ vφ hsin
  have h0 := bertottiKasner_geometricFP_to_coordinateFP hm hΛ hf_c2 hfp t r θ φ vr vθ vφ hsin
  let g₇ := coord7From4 (fun y w' ↦ diagFlat nariaiDomain f y
    (diagFullVel (bertottiKasnerCoeffs Λ) m y w'))
  have hU_sin : {θ' : ℝ | Real.sin θ' ≠ 0} ∈ 𝓝 θ :=
    (isOpen_ne_fun Real.continuous_sin continuous_const).mem_nhds hsin
  have hev_θ : (fun θ' ↦ g₇ t r θ' φ vr vθ vφ) =ᶠ[𝓝 θ]
      fun θ' ↦ F t (bertottiKasnerMomentum Λ t vr) (deSitterSphereAngMom Λ θ' vθ vφ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hU_sin, fun θ' hθ' ↦ hf_symm t r θ' φ vr vθ vφ hθ'⟩
  have hev_t : (fun s ↦ g₇ s r θ φ vr vθ vφ) =ᶠ[𝓝 t]
      fun s ↦ F s (bertottiKasnerMomentum Λ s vr) (deSitterSphereAngMom Λ θ vθ vφ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.univ, Filter.univ_mem, fun s _ ↦ hf_symm s r θ φ vr vθ vφ hsin⟩
  have hev_r : (fun r' ↦ g₇ t r' θ φ vr vθ vφ) =ᶠ[𝓝 r]
      fun _ ↦ F t (bertottiKasnerMomentum Λ t vr) (deSitterSphereAngMom Λ θ vθ vφ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.univ, Filter.univ_mem, fun r' _ ↦ hf_symm t r' θ φ vr vθ vφ hsin⟩
  have hev_φ : (fun φ' ↦ g₇ t r θ φ' vr vθ vφ) =ᶠ[𝓝 φ]
      fun _ ↦ F t (bertottiKasnerMomentum Λ t vr) (deSitterSphereAngMom Λ θ vθ vφ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.univ, Filter.univ_mem, fun φ' _ ↦ hf_symm t r θ φ' vr vθ vφ hsin⟩
  have hev_vr : (fun vr' ↦ g₇ t r θ φ vr' vθ vφ) =ᶠ[𝓝 vr]
      fun vr' ↦ F t (bertottiKasnerMomentum Λ t vr') (deSitterSphereAngMom Λ θ vθ vφ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.univ, Filter.univ_mem, fun vr' _ ↦ hf_symm t r θ φ vr' vθ vφ hsin⟩
  have hev_vθ : (fun vθ' ↦ g₇ t r θ φ vr vθ' vφ) =ᶠ[𝓝 vθ]
      fun vθ' ↦ F t (bertottiKasnerMomentum Λ t vr) (deSitterSphereAngMom Λ θ vθ' vφ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.univ, Filter.univ_mem, fun vθ' _ ↦ hf_symm t r θ φ vr vθ' vφ hsin⟩
  have hev_vφ : (fun vφ' ↦ g₇ t r θ φ vr vθ vφ') =ᶠ[𝓝 vφ]
      fun vφ' ↦ F t (bertottiKasnerMomentum Λ t vr) (deSitterSphereAngMom Λ θ vθ vφ') :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.univ, Filter.univ_mem, fun vφ' _ ↦ hf_symm t r θ φ vr vθ vφ' hsin⟩
  have hdv_vr : (fun u ↦ deriv (fun w ↦ g₇ t r θ φ w vθ vφ) u) =
      fun u ↦ deriv (fun w ↦ F t (bertottiKasnerMomentum Λ t w)
        (deSitterSphereAngMom Λ θ vθ vφ)) u := by
    funext u; congr 1; funext w; exact hf_symm t r θ φ w vθ vφ hsin
  have hdv_vθ : (fun u ↦ deriv (fun w ↦ g₇ t r θ φ vr w vφ) u) =
      fun u ↦ deriv (fun w ↦ F t (bertottiKasnerMomentum Λ t vr)
        (deSitterSphereAngMom Λ θ w vφ)) u := by
    funext u; congr 1; funext w; exact hf_symm t r θ φ vr w vφ hsin
  have hdv_vφ : (fun u ↦ deriv (fun w ↦ g₇ t r θ φ vr vθ w) u) =
      fun u ↦ deriv (fun w ↦ F t (bertottiKasnerMomentum Λ t vr)
        (deSitterSphereAngMom Λ θ vθ w)) u := by
    funext u; congr 1; funext w; exact hf_symm t r θ φ vr vθ w hsin
  have hdv_vr_vθ : (fun u ↦ deriv (fun w ↦ g₇ t r θ φ u w vφ) vθ) =
      fun u ↦ deriv (fun w ↦ F t (bertottiKasnerMomentum Λ t u)
        (deSitterSphereAngMom Λ θ w vφ)) vθ := by
    funext u; congr 1; funext w; exact hf_symm t r θ φ u w vφ hsin
  have hdv_vr_vφ : (fun u ↦ deriv (fun w ↦ g₇ t r θ φ u vθ w) vφ) =
      fun u ↦ deriv (fun w ↦ F t (bertottiKasnerMomentum Λ t u)
        (deSitterSphereAngMom Λ θ vθ w)) vφ := by
    funext u; congr 1; funext w; exact hf_symm t r θ φ u vθ w hsin
  have hdv_vθ_vφ : (fun u ↦ deriv (fun w ↦ g₇ t r θ φ vr u w) vφ) =
      fun u ↦ deriv (fun w ↦ F t (bertottiKasnerMomentum Λ t vr)
        (deSitterSphereAngMom Λ θ u w)) vφ := by
    funext u; congr 1; funext w; exact hf_symm t r θ φ vr u w hsin
  have hsp_eq (A : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
      bertottiKasnerGeodesicSprayOf m Λ A t r θ φ vr vθ vφ =
        bertottiKasnerTimeVel m Λ t θ vr vθ vφ *
            (deriv (fun u ↦ A u r θ φ vr vθ vφ) t -
              2 * Real.sqrt Λ * vr * deriv (fun ur ↦ A t r θ φ ur vθ vφ) vr) +
          vr * deriv (fun r' ↦ A t r' θ φ vr vθ vφ) r +
          vθ * deriv (fun θ' ↦ A t r θ' φ vr vθ vφ) θ +
          vφ * deriv (fun φ' ↦ A t r θ φ' vr vθ vφ) φ +
          Real.sin θ * Real.cos θ * vφ ^ 2 * deriv (fun vθ' ↦ A t r θ φ vr vθ' vφ) vθ -
          2 * vθ * vφ * (Real.cos θ / Real.sin θ) *
            deriv (fun vφ' ↦ A t r θ φ vr vθ vφ') vφ := rfl
  have hlap_eq (A : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
      bertottiKasnerVerticalLaplacianOf m Λ A t r θ φ vr vθ vφ =
        (Real.exp (-2 * Real.sqrt Λ * t) + vr ^ 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun w ↦ A t r θ φ w vθ vφ) u) vr +
          (Λ + vθ ^ 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun w ↦ A t r θ φ vr w vφ) u) vθ +
          (Λ / Real.sin θ ^ 2 + vφ ^ 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun w ↦ A t r θ φ vr vθ w) u) vφ +
          (2 * vr * vθ / m ^ 2) *
            deriv (fun u ↦ deriv (fun w ↦ A t r θ φ u w vφ) vθ) vr +
          (2 * vr * vφ / m ^ 2) *
            deriv (fun u ↦ deriv (fun w ↦ A t r θ φ u vθ w) vφ) vr +
          (2 * vθ * vφ / m ^ 2) *
            deriv (fun u ↦ deriv (fun w ↦ A t r θ φ vr u w) vφ) vθ +
          (3 * vr / m ^ 2) * deriv (fun w ↦ A t r θ φ w vθ vφ) vr +
          (3 * vθ / m ^ 2) * deriv (fun w ↦ A t r θ φ vr w vφ) vθ +
          (3 * vφ / m ^ 2) * deriv (fun w ↦ A t r θ φ vr vθ w) vφ := rfl
  simpa only [hsp_eq, hlap_eq, g₇, hev_t.deriv_eq, hev_r.deriv_eq, hev_θ.deriv_eq, hev_φ.deriv_eq,
    hev_vr.deriv_eq, hev_vθ.deriv_eq, hev_vφ.deriv_eq, hdv_vr, hdv_vθ, hdv_vφ, hdv_vr_vθ,
    hdv_vr_vφ, hdv_vθ_vφ] using h0

/-- **Bertotti–Kasner converse bridge**: any `C²` coordinate solution `f₇` of
`SatisfiesBertottiKasnerFokkerPlanckOf` lifts to `SatisfiesMassShellFokkerPlanck` on
`bertottiKasnerMetric`. -/
theorem bertottiKasner_coordinateFP_to_geometricFP
    {m σ Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ)
    {f₇ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf_c2 : ContDiffOn ℝ 2
      (fun q : (Fin 4 → ℝ) × (Fin 3 → ℝ) ↦ coord4From7 f₇ q.1 q.2)
      ((nariaiDomain : Set (Fin 4 → ℝ)) ×ˢ Set.univ))
    (hfp : SatisfiesBertottiKasnerFokkerPlanckOf m σ Λ f₇) :
    SatisfiesMassShellFokkerPlanck
      (hg := isLorentzianMetric_bertottiKasnerMetric hΛ)
      (τ_or := bertottiKasnerTimeOrientation hΛ) (o := nariaiOrientation)
      (bertottiKasnerMetric hΛ) m σ (diagCoordExtension nariaiDomain (coord4From7 f₇)) := by
  refine diagCoord_to_satisfiesMassShellFokkerPlanck
    (bertottiKasnerCoeffs_smooth Λ) (bertottiKasnerCoeffs_pos hΛ) hm hf_c2 ?_
  intro x hx w
  have hmem : (x, w) ∈ (nariaiDomain : Set (Fin 4 → ℝ)) ×ˢ (Set.univ : Set (Fin 3 → ℝ)) :=
    ⟨hx, trivial⟩
  have hopen : IsOpen ((nariaiDomain : Set (Fin 4 → ℝ)) ×ˢ (Set.univ : Set (Fin 3 → ℝ))) :=
    nariaiDomain.isOpen.prod isOpen_univ
  have hc2_pt : ContDiffAt ℝ 2 (fun q : (Fin 4 → ℝ) × (Fin 3 → ℝ) ↦ coord4From7 f₇ q.1 q.2)
      (x, w) := hf_c2.contDiffAt (hopen.mem_nhds hmem)
  have hx_diff : DifferentiableAt ℝ (fun y ↦ coord4From7 f₇ y w) x :=
    ((hc2_pt.comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide))
  have hw_c2 : ContDiffAt ℝ 2 (fun w' ↦ coord4From7 f₇ x w') w :=
    hc2_pt.comp w (contDiffAt_const.prodMk contDiffAt_id)
  exact (bertottiKasner_diagCoord_pointwise_iff hΛ hx w hx_diff hw_c2).mpr
    (hfp (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) (w 2) hx)

end ExactBertottiKasner

end Papers.arxiv_2403_12270
