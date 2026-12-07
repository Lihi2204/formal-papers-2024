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

public import Papers.arxiv_2403_12270.DiagonalSpacetimeMetrics

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Universal Mass-Shell Coordinate Bridge for Diagonal Lorentzian Metrics

This module lifts the general 4D diagonal Lorentzian metric engine (`DiagonalSpacetimeMetrics.lean`)
to the mass-shell bundle `U^m U` (`m > 0`), establishing:

1. Coordinate mass-shell velocity `diagMassShellTimeVel`, full 4-velocity `diagFullVel`, and the
   recovery identity `massShellVel_recover`.
2. Universal geodesic spray derivative identity `massShellGeodesicSprayDeriv_diagLorentzMetric`
   via the Christoffel metric-compatibility cancellation `diag_geodesicSpray_timeVel_identity`.
3. Universal vertical Laplacian coordinate identity `massShellVerticalLaplacian_diagLorentzMetric`.
4. Bidirectional Fokker–Planck coordinate bridges `satisfiesMassShellFokkerPlanck_to_diagCoord` and
   `diagCoord_to_satisfiesMassShellFokkerPlanck` (`ExactSpacetimeMetrics.lean` specializes these
   to Flat FLRW, Exterior Schwarzschild, Nariai, and Bertotti–Kasner).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Set
open Topology TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal Manifold Matrix Papers.arxiv_2403_12270

namespace Papers.arxiv_2403_12270

/-! ### 2. Universal Mass-Shell Coordinate Bridge for Diagonal Lorentzian Metrics -/

section DiagMassShellBridge

/-- Coordinate mass-shell temporal velocity `v⁰(x, w) = √((m² + ∑_i A_{1+i}(x) w_i²) / A_0(x))`
for the diagonal metric `diagLorentzMetric`. -/
@[expose] def diagMassShellTimeVel
    (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (m : ℝ) (x : Fin 4 → ℝ) (w : Fin 3 → ℝ) : ℝ :=
  Real.sqrt ((m ^ 2 + ∑ i : Fin 3, A (Fin.natAdd 1 i) x * (w i) ^ 2) / A 0 x)

theorem diagMassShellTimeVel_def
    (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (m : ℝ) (x : Fin 4 → ℝ) (w : Fin 3 → ℝ) :
    diagMassShellTimeVel A m x w =
      Real.sqrt ((m ^ 2 + ∑ i : Fin 3, A (Fin.natAdd 1 i) x * (w i) ^ 2) / A 0 x) := rfl

/-- Full 4-velocity `(v⁰(x, w), w_1, w_2, w_3) ∈ Fin 4 → ℝ` on `U^m_x U`. -/
@[expose] def diagFullVel
    (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (m : ℝ) (x : Fin 4 → ℝ) (w : Fin 3 → ℝ) : Fin 4 → ℝ :=
  prependCoord (diagMassShellTimeVel A m x w) w

/-- Flattened `(Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ` view of `f : TU → ℝ` (zero outside `U`). -/
@[expose] def diagFlat
    (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (f : TotalSpace (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (M := U)) → ℝ)
    (x v : Fin 4 → ℝ) : ℝ :=
  @dite ℝ (x ∈ (U : Set (Fin 4 → ℝ))) (Classical.propDecidable _)
    (fun hx ↦ f ⟨⟨x, hx⟩, v⟩) (fun _ ↦ 0)

theorem diagFlat_of_mem
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {f : TotalSpace (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (M := U)) → ℝ}
    {x : Fin 4 → ℝ} (hx : x ∈ U) (v : Fin 4 → ℝ) :
    diagFlat U f x v = f ⟨⟨x, hx⟩, v⟩ := by
  rw [diagFlat]
  split_ifs with h
  · rfl
  · exact absurd hx h

/-- Canonical tangent-bundle extension `⟨x, v⟩ ↦ g_coord x.1 (v₁, v₂, v₃)` of a coordinate
distribution `g_coord : (Fin 4 → ℝ) → (Fin 3 → ℝ) → ℝ`. -/
@[expose] def diagCoordExtension
    (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (g_coord : (Fin 4 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (p : TotalSpace (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (M := U))) : ℝ :=
  g_coord p.1.1 (fun i : Fin 3 ↦ (p.2 : Fin 4 → ℝ) (Fin.natAdd 1 i))

@[simp]
theorem diagCoordExtension_diagFullVel
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (m : ℝ)
    (g_coord : (Fin 4 → ℝ) → (Fin 3 → ℝ) → ℝ) (x : U) (w : Fin 3 → ℝ) :
    diagCoordExtension U g_coord ⟨x, diagFullVel A m x.1 w⟩ = g_coord x.1 w := by
  simp only [diagCoordExtension, diagFullVel, prependCoord_natAdd]

theorem diagMassShellTimeVel_arg_pos
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ} {m : ℝ} (hm : 0 < m)
    {x : Fin 4 → ℝ} (hAx : ∀ K : Fin 4, 0 < A K x) (w : Fin 3 → ℝ) :
    0 < (m ^ 2 + ∑ i : Fin 3, A (Fin.natAdd 1 i) x * (w i) ^ 2) / A 0 x := by
  refine div_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos hm) ?_) (hAx 0)
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hAx _).le (sq_nonneg _)

theorem diagMassShellTimeVel_pos
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ} {m : ℝ} (hm : 0 < m)
    {x : Fin 4 → ℝ} (hAx : ∀ K : Fin 4, 0 < A K x) (w : Fin 3 → ℝ) :
    0 < diagMassShellTimeVel A m x w :=
  Real.sqrt_pos.mpr (diagMassShellTimeVel_arg_pos hm hAx w)

theorem diagMassShellTimeVel_sq
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ} {m : ℝ} (hm : 0 < m)
    {x : Fin 4 → ℝ} (hAx : ∀ K : Fin 4, 0 < A K x) (w : Fin 3 → ℝ) :
    A 0 x * (diagMassShellTimeVel A m x w) ^ 2 =
      m ^ 2 + ∑ i : Fin 3, A (Fin.natAdd 1 i) x * (w i) ^ 2 := by
  rw [diagMassShellTimeVel, Real.sq_sqrt (diagMassShellTimeVel_arg_pos hm hAx w).le]
  field_simp [(hAx 0).ne']

@[simp]
theorem diagFullVel_zero
    (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (m : ℝ) (x : Fin 4 → ℝ) (w : Fin 3 → ℝ) :
    diagFullVel A m x w 0 = diagMassShellTimeVel A m x w := rfl

@[simp]
theorem diagFullVel_natAdd
    (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (m : ℝ) (x : Fin 4 → ℝ) (w : Fin 3 → ℝ) (i : Fin 3) :
    diagFullVel A m x w (Fin.natAdd 1 i) = w i :=
  prependCoord_natAdd _ w i

theorem diagFullVel_eq_massShellCoordHomeomorph
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA_sm : ∀ K : Fin 4, ContDiffOn ℝ ∞ (A K) U)
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x)
    {m : ℝ} (hm : 0 < m) (x : U) (w : Fin 3 → ℝ) :
    let w_on : Fin 3 → ℝ := fun i ↦ Real.sqrt (A (Fin.natAdd 1 i) x.1) * w i
    ((massShellCoordHomeomorph
      (isLorentzianMetric_diagLorentzMetric U A hA_sm hA_pos)
      (diagFrameRaw_isOrthochronousFrame U A hA_sm hA_pos x) hm w_on).1 : Fin 4 → ℝ) =
      diagFullVel A m x.1 w := by
  intro w_on
  funext ⟨k, hk⟩
  change ((diagFrameEquiv U A hA_pos x
    (prependCoord (massShellTimeCoord m w_on) w_on) :
      TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) : Fin 4 → ℝ) ⟨k, hk⟩ =
    diagFullVel A m x.1 w ⟨k, hk⟩
  rw [diagFrameEquiv_apply]
  rcases k with _ | k
  · have h0 : (⟨0, hk⟩ : Fin 4) = 0 := rfl
    rw [h0, diagFullVel_zero, diagMassShellTimeVel, prependCoord_zero, massShellTimeCoord_def]
    have hsum : (∑ i : Fin 3, (w_on i) ^ 2) =
        ∑ i : Fin 3, A (Fin.natAdd 1 i) x.1 * (w i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [w_on]
      rw [mul_pow, Real.sq_sqrt (hA_pos _ x.1 x.2).le]
    have hinv_sqrt : (Real.sqrt (A 0 x.1))⁻¹ = Real.sqrt ((A 0 x.1)⁻¹) :=
      (Real.sqrt_inv (A 0 x.1)).symm
    rw [hsum, hinv_sqrt, ← Real.sqrt_mul (inv_nonneg.mpr (hA_pos 0 x.1 x.2).le)]
    congr 1
    ring
  · let j : Fin 3 := ⟨k, by omega⟩
    have hj : (⟨k + 1, hk⟩ : Fin 4) = Fin.natAdd 1 j := Fin.ext (Nat.add_comm k 1)
    rw [hj, prependCoord_natAdd, diagFullVel_natAdd]
    dsimp only [w_on]
    field_simp [(Real.sqrt_pos.mpr (hA_pos _ x.1 x.2)).ne']

theorem massShellVel_recover
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA_sm : ∀ K : Fin 4, ContDiffOn ℝ ∞ (A K) U)
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x)
    {m : ℝ} (hm : 0 < m)
    (u : RestrictedFrameBundle
      (isLorentzianMetric_diagLorentzMetric U A hA_sm hA_pos)
      (diagLorentzTimeOrientation U A hA_sm hA_pos)
      (diagLorentzOrientation U)) :
    let v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) u.1 := m • frameBasisVec u 0
    let w : Fin 3 → ℝ := fun i ↦ (v : Fin 4 → ℝ) (Fin.natAdd 1 i)
    (v : Fin 4 → ℝ) = diagFullVel A m u.1.1 w := by
  intro v w
  have hg_vv : diagLorentzMetric U A hA_sm hA_pos u.1 v v = -(m ^ 2) := by
    dsimp only [v]
    rw [map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul,
      g_frameBasisVec u 0 0, minkowskiMetricMatrix_def, Matrix.diagonal_apply]
    simp [minkowskiSign_zero]
    ring
  have hfut : diagLorentzMetric U A hA_sm hA_pos u.1
      (diagLorentzTimeOrientation U A hA_sm hA_pos u.1) v < 0 := by
    have h0 :=
      ((isFutureTimelikeVector_iff (diagLorentzTimeOrientation U A hA_sm hA_pos) u.1
        (frameBasisVec u 0)).mp (futureTimelike_frameBasisVec_zero u)).2
    dsimp only [v]
    rw [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hm h0
  rw [diagLorentzMetric_apply, Finset.sum_eq_single (0 : Fin 4)] at hfut
  · simp only [diagLorentzTimeOrientation_apply, diagStdVec_apply, Pi.single_eq_same,
      mul_one, minkowskiSign_zero, neg_one_mul] at hfut
    have hv0_pos : 0 < (v : Fin 4 → ℝ) 0 := by
      nlinarith [hA_pos 0 u.1.1 u.1.2]
    rw [diagLorentzMetric_apply, Fin.sum_univ_four] at hg_vv
    have hm0 : minkowskiSign 3 0 = -1 := minkowskiSign_zero 3
    have hm1 : minkowskiSign 3 (Fin.natAdd 1 (0 : Fin 3)) = 1 := minkowskiSign_natAdd 3 0
    have hm2 : minkowskiSign 3 (Fin.natAdd 1 (1 : Fin 3)) = 1 := minkowskiSign_natAdd 3 1
    have hm3 : minkowskiSign 3 (Fin.natAdd 1 (2 : Fin 3)) = 1 := minkowskiSign_natAdd 3 2
    rw [hm0] at hg_vv
    have h1 : (1 : Fin 4) = Fin.natAdd 1 (0 : Fin 3) := Fin.ext (by simp)
    have h2 : (2 : Fin 4) = Fin.natAdd 1 (1 : Fin 3) := Fin.ext (by simp)
    have h3 : (3 : Fin 4) = Fin.natAdd 1 (2 : Fin 3) := Fin.ext (by simp)
    rw [h1, hm1, h2, hm2, h3, hm3] at hg_vv
    have hv0_sq : ((v : Fin 4 → ℝ) 0) ^ 2 =
        (m ^ 2 + ∑ i : Fin 3, A (Fin.natAdd 1 i) u.1.1 * (w i) ^ 2) / A 0 u.1.1 := by
      have hsum3 : (∑ i : Fin 3, A (Fin.natAdd 1 i) u.1.1 * (w i) ^ 2) =
          A (Fin.natAdd 1 (0 : Fin 3)) u.1.1 * (v (Fin.natAdd 1 (0 : Fin 3))) ^ 2 +
            A (Fin.natAdd 1 (1 : Fin 3)) u.1.1 * (v (Fin.natAdd 1 (1 : Fin 3))) ^ 2 +
            A (Fin.natAdd 1 (2 : Fin 3)) u.1.1 * (v (Fin.natAdd 1 (2 : Fin 3))) ^ 2 := by
        simp only [Fin.sum_univ_three, w]
      have hA0_ne : A 0 u.1.1 ≠ 0 := (hA_pos 0 u.1.1 u.1.2).ne'
      rw [hsum3]
      field_simp [hA0_ne]
      linarith
    have hv0_eq : (v : Fin 4 → ℝ) 0 = diagMassShellTimeVel A m u.1.1 w := by
      rw [diagMassShellTimeVel, ← hv0_sq, Real.sqrt_sq hv0_pos.le]
    funext ⟨k, hk⟩
    rcases k with _ | k
    · exact hv0_eq
    · let j : Fin 3 := ⟨k, by omega⟩
      have hj : (⟨k + 1, hk⟩ : Fin 4) = Fin.natAdd 1 j := Fin.ext (Nat.add_comm k 1)
      rw [hj, diagFullVel_natAdd]
  · intro K _ hK
    simp only [diagLorentzTimeOrientation_apply, diagStdVec_apply, Pi.single_eq_of_ne hK,
      mul_zero, zero_mul]
  · intro hm'; exact absurd (Finset.mem_univ (0 : Fin 4)) hm'

/-- Coordinate derivative along `diagStdVec K` expressed as a 1D `deriv` along `Function.update`. -/
theorem fderiv_diagStdVec_eq_deriv
    {h : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} (K : Fin 4)
    (hh : DifferentiableAt ℝ h x) :
    fderiv ℝ h x (diagStdVec K) = deriv (fun s ↦ h (Function.update x K s)) (x K) := by
  have hu : HasDerivAt (fun s : ℝ ↦ Function.update x K s) (diagStdVec K) (x K) := by
    have heq : (fun s : ℝ ↦ Function.update x K s) = fun s ↦ x + (s - x K) • diagStdVec K := by
      funext s; funext L
      by_cases hL : L = K
      · subst hL; simp [diagStdVec_apply]
      · simp [Function.update_of_ne hL, diagStdVec_apply, Pi.single_eq_of_ne hL]
    rw [heq]
    simpa using ((hasDerivAt_id (x K)).sub_const (x K)).smul_const (diagStdVec K)
      |>.const_add x
  have hc : HasFDerivAt h (fderiv ℝ h x) (Function.update x K (x K)) := by
    simpa [Function.update_eq_self] using hh.hasFDerivAt
  exact (hc.comp_hasDerivAt (x K) hu).deriv.symm

/-- Spatial coordinate derivative along `Pi.single i 1` expressed as a 1D `deriv`. -/
theorem fderiv_single_fin3_eq_deriv
    {h : (Fin 3 → ℝ) → ℝ} {w : Fin 3 → ℝ} (i : Fin 3)
    (hh : DifferentiableAt ℝ h w) :
    fderiv ℝ h w (Pi.single i 1) = deriv (fun s ↦ h (Function.update w i s)) (w i) := by
  have hu : HasDerivAt (fun s : ℝ ↦ Function.update w i s) (Pi.single i 1) (w i) := by
    have heq : (fun s : ℝ ↦ Function.update w i s) =
        fun s ↦ w + (s - w i) • (Pi.single i 1 : Fin 3 → ℝ) := by
      funext s; funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    rw [heq]
    simpa using ((hasDerivAt_id (w i)).sub_const (w i)).smul_const (Pi.single i (1 : ℝ))
      |>.const_add w
  have hc : HasFDerivAt h (fderiv ℝ h w) (Function.update w i (w i)) := by
    simpa [Function.update_eq_self] using hh.hasFDerivAt
  exact (hc.comp_hasDerivAt (w i) hu).deriv.symm

theorem contDiffAt_diagMassShellTimeVel_base
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA_sm : ∀ K : Fin 4, ContDiffOn ℝ ∞ (A K) U)
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x)
    {m : ℝ} (hm : 0 < m) (x : U) (w : Fin 3 → ℝ) :
    ContDiffAt ℝ ∞ (fun y ↦ diagMassShellTimeVel A m y w) x.1 := by
  have hnum : ContDiffOn ℝ ∞
      (fun y ↦ m ^ 2 + ∑ i : Fin 3, A (Fin.natAdd 1 i) y * (w i) ^ 2) U :=
    contDiffOn_const.add (ContDiffOn.sum fun i _ ↦ (hA_sm _).mul contDiffOn_const)
  have harg : ContDiffOn ℝ ∞
      (fun y ↦ (m ^ 2 + ∑ i : Fin 3, A (Fin.natAdd 1 i) y * (w i) ^ 2) / A 0 y) U :=
    hnum.div (hA_sm 0) fun y hy ↦ (hA_pos 0 y hy).ne'
  exact (harg.contDiffAt (U.isOpen.mem_nhds x.2)).sqrt
    (diagMassShellTimeVel_arg_pos hm (fun K ↦ hA_pos K x.1 x.2) w).ne'

theorem contDiff_diagMassShellTimeVel_vel
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x)
    {m : ℝ} (hm : 0 < m) (x : U) :
    ContDiff ℝ ∞ (fun w' : Fin 3 → ℝ ↦ diagMassShellTimeVel A m x.1 w') := by
  have harg : ContDiff ℝ ∞
      (fun w' : Fin 3 → ℝ ↦
        (m ^ 2 + ∑ i : Fin 3, A (Fin.natAdd 1 i) x.1 * (w' i) ^ 2) / A 0 x.1) :=
    (contDiff_const.add (ContDiff.sum fun i _ ↦
      contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).pow 2))).div_const (A 0 x.1)
  exact harg.sqrt fun w' ↦
    (diagMassShellTimeVel_arg_pos hm (fun K ↦ hA_pos K x.1 x.2) w').ne'

theorem contDiffAt_diagFullVel_base
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA_sm : ∀ K : Fin 4, ContDiffOn ℝ ∞ (A K) U)
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x)
    {m : ℝ} (hm : 0 < m) (x : U) (w : Fin 3 → ℝ) :
    ContDiffAt ℝ ∞ (fun y ↦ diagFullVel A m y w) x.1 := by
  refine contDiffAt_pi.2 fun ⟨k, hk⟩ ↦ ?_
  rcases k with _ | k
  · exact contDiffAt_diagMassShellTimeVel_base hA_sm hA_pos hm x w
  · exact (contDiffAt_const (c := w ⟨k, by omega⟩)).congr_of_eventuallyEq <|
      Filter.Eventually.of_forall fun y ↦ by
        dsimp only
        let j : Fin 3 := ⟨k, by omega⟩
        have hj : (⟨k + 1, hk⟩ : Fin 4) = Fin.natAdd 1 j := Fin.ext (Nat.add_comm k 1)
        rw [hj, diagFullVel_natAdd]

theorem contDiff_diagFullVel_vel
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x)
    {m : ℝ} (hm : 0 < m) (x : U) :
    ContDiff ℝ ∞ (fun w' : Fin 3 → ℝ ↦ diagFullVel A m x.1 w') := by
  refine contDiff_pi.2 fun ⟨k, hk⟩ ↦ ?_
  rcases k with _ | k
  · exact contDiff_diagMassShellTimeVel_vel hA_pos hm x
  · let j : Fin 3 := ⟨k, by omega⟩
    have hj : (⟨k + 1, hk⟩ : Fin 4) = Fin.natAdd 1 j := Fin.ext (Nat.add_comm k 1)
    have heq : (fun w' : Fin 3 → ℝ ↦ diagFullVel A m x.1 w' ⟨k + 1, hk⟩) = fun w' ↦ w' j := by
      funext w'; rw [hj, diagFullVel_natAdd]
    rw [heq]
    exact contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) j

private lemma fderiv_diagMassShellTimeVel_base_eq
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA_sm : ∀ K : Fin 4, ContDiffOn ℝ ∞ (A K) U)
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x)
    {m : ℝ} (hm : 0 < m) (x : U) (w : Fin 3 → ℝ) (a : Fin 4 → ℝ) :
    2 * A 0 x.1 * diagMassShellTimeVel A m x.1 w *
        fderiv ℝ (fun y ↦ diagMassShellTimeVel A m y w) x.1 a =
      (∑ i : Fin 3, fderiv ℝ (A (Fin.natAdd 1 i)) x.1 a * (w i) ^ 2) -
        fderiv ℝ (A 0) x.1 a * (diagMassShellTimeVel A m x.1 w) ^ 2 := by
  have hev : (fun y ↦ A 0 y * (diagMassShellTimeVel A m y w) ^ 2) =ᶠ[𝓝 x.1]
      fun y ↦ m ^ 2 + ∑ i : Fin 3, A (Fin.natAdd 1 i) y * (w i) ^ 2 := by
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    exact diagMassShellTimeVel_sq hm (fun K ↦ hA_pos K y hy) w
  have hA_diff : ∀ K : Fin 4, DifferentiableAt ℝ (A K) x.1 := fun K ↦
    ((hA_sm K).contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  have hv0_diff : DifferentiableAt ℝ (fun y ↦ diagMassShellTimeVel A m y w) x.1 :=
    (contDiffAt_diagMassShellTimeVel_base hA_sm hA_pos hm x w).differentiableAt (by simp)
  have hL : HasFDerivAt (fun y ↦ A 0 y * (diagMassShellTimeVel A m y w) ^ 2)
      ((A 0 x.1 • (2 * diagMassShellTimeVel A m x.1 w) •
          fderiv ℝ (fun y ↦ diagMassShellTimeVel A m y w) x.1) +
        (diagMassShellTimeVel A m x.1 w) ^ 2 • fderiv ℝ (A 0) x.1) x.1 :=
    (hA_diff 0).hasFDerivAt.mul ((hv0_diff.hasFDerivAt.pow 2).congr_fderiv (by simp [pow_one]))
  have hR : HasFDerivAt (fun y ↦ m ^ 2 + ∑ i : Fin 3, A (Fin.natAdd 1 i) y * (w i) ^ 2)
      (∑ i : Fin 3, (w i) ^ 2 • fderiv ℝ (A (Fin.natAdd 1 i)) x.1) x.1 := by
    have h0 : HasFDerivAt (fun _ : Fin 4 → ℝ ↦ m ^ 2) (0 : (Fin 4 → ℝ) →L[ℝ] ℝ) x.1 :=
      hasFDerivAt_const (m ^ 2) x.1
    have hsum : HasFDerivAt
        (fun y : Fin 4 → ℝ ↦ ∑ i : Fin 3, A (Fin.natAdd 1 i) y * (w i) ^ 2)
        (∑ i : Fin 3, (w i) ^ 2 • fderiv ℝ (A (Fin.natAdd 1 i)) x.1) x.1 :=
      HasFDerivAt.fun_sum fun i _ ↦ (hA_diff (Fin.natAdd 1 i)).hasFDerivAt.mul_const ((w i) ^ 2)
    simpa using h0.fun_add hsum
  have hfeq := hev.fderiv_eq (𝕜 := ℝ)
  rw [hL.fderiv, hR.fderiv] at hfeq
  have hap := congrFun (congrArg DFunLike.coe hfeq) a
  rw [add_apply, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hap
  have hsum_ap : (∑ i : Fin 3, ((w i) ^ 2 • fderiv ℝ (A (Fin.natAdd 1 i)) x.1) a) =
      ∑ i : Fin 3, fderiv ℝ (A (Fin.natAdd 1 i)) x.1 a * (w i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_apply, smul_eq_mul, mul_comm]
  rw [hsum_ap] at hap
  linarith

private lemma fderiv_diagMassShellTimeVel_vel_single
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x)
    {m : ℝ} (hm : 0 < m) (x : U) (w : Fin 3 → ℝ) (i : Fin 3) :
    2 * A 0 x.1 * diagMassShellTimeVel A m x.1 w *
        fderiv ℝ (diagMassShellTimeVel A m x.1) w (Pi.single i 1) =
      2 * A (Fin.natAdd 1 i) x.1 * w i := by
  have heq : (fun w' : Fin 3 → ℝ ↦ A 0 x.1 * (diagMassShellTimeVel A m x.1 w') ^ 2) =
      fun w' ↦ m ^ 2 + ∑ j : Fin 3, A (Fin.natAdd 1 j) x.1 * (w' j) ^ 2 := by
    funext w'
    exact diagMassShellTimeVel_sq hm (fun K ↦ hA_pos K x.1 x.2) w'
  have hv0_diff : DifferentiableAt ℝ (diagMassShellTimeVel A m x.1) w :=
    (contDiff_diagMassShellTimeVel_vel hA_pos hm x).differentiable (by simp) w
  have hL : HasFDerivAt (fun w' ↦ A 0 x.1 * (diagMassShellTimeVel A m x.1 w') ^ 2)
      ((A 0 x.1 * (2 * diagMassShellTimeVel A m x.1 w)) •
        fderiv ℝ (diagMassShellTimeVel A m x.1) w) w := by
    simpa [smul_smul, mul_assoc] using
      ((hv0_diff.hasFDerivAt.pow 2).const_mul (A 0 x.1))
  have hR : HasFDerivAt
      (fun w' : Fin 3 → ℝ ↦ m ^ 2 + ∑ j : Fin 3, A (Fin.natAdd 1 j) x.1 * (w' j) ^ 2)
      (∑ j : Fin 3, (A (Fin.natAdd 1 j) x.1 * (2 * w j)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) w := by
    have h0 : HasFDerivAt (fun _ : Fin 3 → ℝ ↦ m ^ 2) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) w :=
      hasFDerivAt_const (m ^ 2) w
    have hsum : HasFDerivAt
        (fun w' : Fin 3 → ℝ ↦ ∑ j : Fin 3, A (Fin.natAdd 1 j) x.1 * (w' j) ^ 2)
        (∑ j : Fin 3, (A (Fin.natAdd 1 j) x.1 * (2 * w j)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) w := by
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      let pj : (Fin 3 → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j
      have hpj : HasFDerivAt (fun w' : Fin 3 → ℝ ↦ pj w') pj w := pj.hasFDerivAt
      have hj := (hpj.pow 2).const_mul (A (Fin.natAdd 1 j) x.1)
      simpa [pj, smul_smul, pow_one] using hj
    simpa using h0.fun_add hsum
  have hfeq : fderiv ℝ (fun w' ↦ A 0 x.1 * (diagMassShellTimeVel A m x.1 w') ^ 2) w =
      fderiv ℝ (fun w' ↦ m ^ 2 + ∑ j : Fin 3, A (Fin.natAdd 1 j) x.1 * (w' j) ^ 2) w := by
    rw [heq]
  rw [hL.fderiv, hR.fderiv] at hfeq
  have hap := congrFun (congrArg DFunLike.coe hfeq) (Pi.single i 1)
  simp only [smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply] at hap
  rw [Finset.sum_eq_single i] at hap
  · simp only [Pi.single_eq_same, mul_one] at hap; linarith
  · intro j _ hji; rw [Pi.single_eq_of_ne hji]; ring
  · intro hm'; exact absurd (Finset.mem_univ i) hm'

private lemma diag_geodesicSpray_timeVel_identity
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA_sm : ∀ K : Fin 4, ContDiffOn ℝ ∞ (A K) U)
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x)
    {m : ℝ} (hm : 0 < m) (x : U) (w : Fin 3 → ℝ) :
    let v := diagFullVel A m x.1 w
    fderiv ℝ (fun y ↦ diagMassShellTimeVel A m y w) x.1 v -
        ∑ i : Fin 3,
          diagChristoffel A x.1 v v (Fin.natAdd 1 i) *
            fderiv ℝ (diagMassShellTimeVel A m x.1) w (Pi.single i 1) =
      -(diagChristoffel A x.1 v v 0) := by
  intro v
  have hv0_pos : 0 < diagMassShellTimeVel A m x.1 w :=
    diagMassShellTimeVel_pos hm (fun K ↦ hA_pos K x.1 x.2) w
  have hA0_pos : 0 < A 0 x.1 := hA_pos 0 x.1 x.2
  have hden_ne : 2 * A 0 x.1 * diagMassShellTimeVel A m x.1 w ≠ 0 := by positivity
  have hbase := fderiv_diagMassShellTimeVel_base_eq hA_sm hA_pos hm x w v
  have hvel : ∀ i : Fin 3,
      2 * A 0 x.1 * diagMassShellTimeVel A m x.1 w *
          (diagChristoffel A x.1 v v (Fin.natAdd 1 i) *
            fderiv ℝ (diagMassShellTimeVel A m x.1) w (Pi.single i 1)) =
        2 * A (Fin.natAdd 1 i) x.1 * w i * diagChristoffel A x.1 v v (Fin.natAdd 1 i) := by
    intro i
    calc 2 * A 0 x.1 * diagMassShellTimeVel A m x.1 w *
          (diagChristoffel A x.1 v v (Fin.natAdd 1 i) *
            fderiv ℝ (diagMassShellTimeVel A m x.1) w (Pi.single i 1))
        = diagChristoffel A x.1 v v (Fin.natAdd 1 i) *
            (2 * A 0 x.1 * diagMassShellTimeVel A m x.1 w *
              fderiv ℝ (diagMassShellTimeVel A m x.1) w (Pi.single i 1)) := by ring
      _ = _ := by
        rw [fderiv_diagMassShellTimeVel_vel_single hA_pos hm x w i]
        ring
  have hcomp := diagChristoffel_compat hA_sm hA_pos x v v v
  rw [fderiv_diagBilin_apply hA_sm x.2, diagBilin_apply, diagBilin_apply] at hcomp
  have hbilin_eq :
      (∑ K : Fin 4, minkowskiSign 3 K * fderiv ℝ (A K) x.1 v * v K * v K) =
        2 * (-A 0 x.1 * diagChristoffel A x.1 v v 0 * diagMassShellTimeVel A m x.1 w +
          ∑ i : Fin 3,
            A (Fin.natAdd 1 i) x.1 * diagChristoffel A x.1 v v (Fin.natAdd 1 i) * w i) := by
    have hL : (∑ K : Fin 4, minkowskiSign 3 K * A K x.1 * diagChristoffel A x.1 v v K * v K) =
        -A 0 x.1 * diagChristoffel A x.1 v v 0 * diagMassShellTimeVel A m x.1 w +
          ∑ i : Fin 3,
            A (Fin.natAdd 1 i) x.1 * diagChristoffel A x.1 v v (Fin.natAdd 1 i) * w i := by
      rw [Fin.sum_univ_four, minkowskiSign_zero,
        show (1 : Fin 4) = Fin.natAdd 1 (0 : Fin 3) from Fin.ext (by simp), minkowskiSign_natAdd,
        show (2 : Fin 4) = Fin.natAdd 1 (1 : Fin 3) from Fin.ext (by simp), minkowskiSign_natAdd,
        show (3 : Fin 4) = Fin.natAdd 1 (2 : Fin 3) from Fin.ext (by simp), minkowskiSign_natAdd,
        Fin.sum_univ_three]
      simp only [v, diagFullVel_zero, diagFullVel_natAdd]
      ring
    have hR : (∑ K : Fin 4, minkowskiSign 3 K * A K x.1 * v K * diagChristoffel A x.1 v v K) =
        -A 0 x.1 * diagChristoffel A x.1 v v 0 * diagMassShellTimeVel A m x.1 w +
          ∑ i : Fin 3,
            A (Fin.natAdd 1 i) x.1 * diagChristoffel A x.1 v v (Fin.natAdd 1 i) * w i := by
      rw [Fin.sum_univ_four, minkowskiSign_zero,
        show (1 : Fin 4) = Fin.natAdd 1 (0 : Fin 3) from Fin.ext (by simp), minkowskiSign_natAdd,
        show (2 : Fin 4) = Fin.natAdd 1 (1 : Fin 3) from Fin.ext (by simp), minkowskiSign_natAdd,
        show (3 : Fin 4) = Fin.natAdd 1 (2 : Fin 3) from Fin.ext (by simp), minkowskiSign_natAdd,
        Fin.sum_univ_three]
      simp only [v, diagFullVel_zero, diagFullVel_natAdd]
      ring
    linarith
  have hbilin_L :
      (∑ K : Fin 4, minkowskiSign 3 K * fderiv ℝ (A K) x.1 v * v K * v K) =
        (∑ i : Fin 3, fderiv ℝ (A (Fin.natAdd 1 i)) x.1 v * (w i) ^ 2) -
          fderiv ℝ (A 0) x.1 v * (diagMassShellTimeVel A m x.1 w) ^ 2 := by
    rw [Fin.sum_univ_four, minkowskiSign_zero,
      show (1 : Fin 4) = Fin.natAdd 1 (0 : Fin 3) from Fin.ext (by simp), minkowskiSign_natAdd,
      show (2 : Fin 4) = Fin.natAdd 1 (1 : Fin 3) from Fin.ext (by simp), minkowskiSign_natAdd,
      show (3 : Fin 4) = Fin.natAdd 1 (2 : Fin 3) from Fin.ext (by simp), minkowskiSign_natAdd,
      Fin.sum_univ_three]
    simp only [v, diagFullVel_zero, diagFullVel_natAdd]
    ring
  have hmul :
      2 * A 0 x.1 * diagMassShellTimeVel A m x.1 w *
        (fderiv ℝ (fun y ↦ diagMassShellTimeVel A m y w) x.1 v -
          ∑ i : Fin 3,
            diagChristoffel A x.1 v v (Fin.natAdd 1 i) *
              fderiv ℝ (diagMassShellTimeVel A m x.1) w (Pi.single i 1)) =
        2 * A 0 x.1 * diagMassShellTimeVel A m x.1 w * (-(diagChristoffel A x.1 v v 0)) := by
    rw [mul_sub, hbase, Finset.mul_sum]
    simp_rw [hvel]
    have hsum_c :
        (∑ i : Fin 3,
          2 * A (Fin.natAdd 1 i) x.1 * w i * diagChristoffel A x.1 v v (Fin.natAdd 1 i)) =
          2 * ∑ i : Fin 3,
            A (Fin.natAdd 1 i) x.1 * diagChristoffel A x.1 v v (Fin.natAdd 1 i) * w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_c]
    linarith [hbilin_eq, hbilin_L]
  exact mul_left_cancel₀ hden_ne hmul

/-- **Universal diagonal geodesic spray coordinate identity (`𝓛_{L_m} f`)**:
for any `f : TU → ℝ` chart-differentiable at `(x.1, diagFullVel A m x.1 w)`,
`(𝓛_{L_m} f)(x, v)` agrees with the coordinate mass-shell spray applied to
`f_coord y w' := diagFlat U f y (diagFullVel A m y w')`. -/
theorem massShellGeodesicSprayDeriv_diagLorentzMetric
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA_sm : ∀ K : Fin 4, ContDiffOn ℝ ∞ (A K) U)
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x)
    {m : ℝ} (hm : 0 < m)
    (f : TotalSpace (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (M := U)) → ℝ)
    (x : U) (w : Fin 3 → ℝ)
    (hf_diff : DifferentiableAt ℝ
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ diagFlat U f p.1 p.2)
      (x.1, diagFullVel A m x.1 w)) :
    let v := diagFullVel A m x.1 w
    let f_coord : (Fin 4 → ℝ) → (Fin 3 → ℝ) → ℝ :=
      fun y w' ↦ diagFlat U f y (diagFullVel A m y w')
    massShellGeodesicSprayDeriv (diagLorentzMetric U A hA_sm hA_pos) f ⟨x, v⟩ =
      (diagMassShellTimeVel A m x.1 w * fderiv ℝ (fun y ↦ f_coord y w) x.1 (diagStdVec 0) +
        ∑ i : Fin 3, w i * fderiv ℝ (fun y ↦ f_coord y w) x.1 (diagStdVec (Fin.natAdd 1 i))) -
        ∑ i : Fin 3,
          diagChristoffel A x.1 v v (Fin.natAdd 1 i) *
            fderiv ℝ (fun w' ↦ f_coord x.1 w') w (Pi.single i 1) := by
  intro v f_coord
  let g := diagLorentzMetric U A hA_sm hA_pos
  have hf_base : DifferentiableAt ℝ (fun y ↦ diagFlat U f y v) x.1 := by
    have hg : (fun y : Fin 4 → ℝ ↦ diagFlat U f y v) =
        (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ diagFlat U f p.1 p.2) ∘ fun y ↦ (y, v) := rfl
    rw [hg]
    exact hf_diff.comp x.1 (differentiableAt_id.prodMk (differentiableAt_const v))
  have hf_vel : DifferentiableAt ℝ (fun z ↦ diagFlat U f x.1 z) v := by
    have hg : (fun z : Fin 4 → ℝ ↦ diagFlat U f x.1 z) =
        (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ diagFlat U f p.1 p.2) ∘ fun z ↦ (x.1, z) := rfl
    rw [hg]
    exact hf_diff.comp v ((differentiableAt_const x.1).prodMk differentiableAt_id)
  have hspray_raw :
      massShellGeodesicSprayDeriv g f ⟨x, v⟩ =
        fderiv ℝ (fun y ↦ diagFlat U f y v) x.1 v -
          fderiv ℝ (fun z ↦ diagFlat U f x.1 z) v (diagChristoffel A x.1 v v) := by
    have hclm :
        (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x).continuousLinearMapAt
          ℝ x (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) = v := opens_trivializationAt_clmAt U x v
    have hm1 : (fun y : U ↦ f ⟨y, (trivializationAt (Fin 4 → ℝ)
        (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x).symmL ℝ y v⟩) =
        fun y : U ↦ diagFlat U f y.1 v := by
      funext y
      rw [opens_trivializationAt_symmL U x y v, diagFlat_of_mem y.2 v]
    have hm2 : (fun z : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x ↦ f ⟨x, z⟩) =
        fun z : Fin 4 → ℝ ↦ diagFlat U f x.1 z := by
      funext z; exact (diagFlat_of_mem x.2 z).symm
    have hbase_eq :
        mvfderiv 𝓘(ℝ, Fin 4 → ℝ)
          (fun y : U ↦ f ⟨y, (trivializationAt (Fin 4 → ℝ)
            (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x).symmL ℝ y v⟩) x v =
          fderiv ℝ (fun y ↦ diagFlat U f y v) x.1 v := by
      let vt : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := v
      change mvfderiv 𝓘(ℝ, Fin 4 → ℝ) _ x vt = _
      rw [hm1, mvfderiv_apply_eq_mfderiv_apply]
      have hsub : HasMFDerivAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
          (Subtype.val : U → Fin 4 → ℝ) x (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) := by
        refine ⟨continuous_subtype_val.continuousAt, ?_⟩
        rw [opens_extChartAt_apply]
        have hev : (writtenInExtChartAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) x
            (Subtype.val : U → Fin 4 → ℝ)) =ᶠ[𝓝 x.1] id := by
          filter_upwards [U.isOpen.mem_nhds x.2] with z hz
          change (((chartAt (Fin 4 → ℝ) x).symm z : U) : Fin 4 → ℝ) = z
          rw [opens_chart_symm_coe U x hz]
        exact (hasFDerivWithinAt_id (x.1 : Fin 4 → ℝ)
          (Set.range (𝓘(ℝ, Fin 4 → ℝ)))).congr_of_eventuallyEq
          (hev.filter_mono nhdsWithin_le_nhds) hev.eq_of_nhds
      have hcomp : HasMFDerivAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ) (fun y : U ↦ diagFlat U f y.1 v) x
          ((fderiv ℝ (fun y ↦ diagFlat U f y v) x.1).comp
            (ContinuousLinearMap.id ℝ (Fin 4 → ℝ))) :=
        hf_base.hasFDerivAt.hasMFDerivAt.comp x hsub
      rw [hcomp.mfderiv]
      rfl
    have hvel_eq :
        fderiv ℝ (fun z : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x ↦ f ⟨x, z⟩) v
          ((0 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) -
            ((trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x).symmL ℝ x
              (christoffelMap (Module.finBasis ℝ (Fin 4 → ℝ))
                (g.leviCivitaConnection.isCovariantDerivativeOn
                  (s := (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x).baseSet))
                x v v))) =
          -(fderiv ℝ (fun z ↦ diagFlat U f x.1 z) v (diagChristoffel A x.1 v v)) := by
      rw [opens_trivializationAt_symmL U x x,
        christoffelMap_diagLorentzMetric hA_sm hA_pos x v v]
      have hm2' : (fun z : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x ↦ f ⟨x, z⟩) =
          fun z : Fin 4 → ℝ ↦ diagFlat U f x.1 z := hm2
      change fderiv ℝ (fun z : Fin 4 → ℝ ↦ f ⟨x, z⟩) v
          ((0 : Fin 4 → ℝ) - diagChristoffel A x.1 v v) = _
      rw [zero_sub]
      have hfun : (fun z : Fin 4 → ℝ ↦ f ⟨x, z⟩) = fun z : Fin 4 → ℝ ↦ diagFlat U f x.1 z := hm2'
      rw [hfun]
      exact (fderiv ℝ (fun z ↦ diagFlat U f x.1 z) v).map_neg (diagChristoffel A x.1 v v)
    rw [massShellGeodesicSprayDeriv_def, observerDirectionalDeriv_def, geodesicSprayVec_def]
    dsimp only
    rw [hclm, hbase_eq, hvel_eq, ← sub_eq_add_neg]
  have hv0_base : DifferentiableAt ℝ (fun y ↦ diagMassShellTimeVel A m y w) x.1 :=
    (contDiffAt_diagMassShellTimeVel_base hA_sm hA_pos hm x w).differentiableAt (by simp)
  have hfull_base : DifferentiableAt ℝ (fun y ↦ diagFullVel A m y w) x.1 :=
    (contDiffAt_diagFullVel_base hA_sm hA_pos hm x w).differentiableAt (by simp)
  have hcomp_base : HasFDerivAt (fun y ↦ f_coord y w)
      ((fderiv ℝ (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ diagFlat U f p.1 p.2) (x.1, v)).comp
        ((ContinuousLinearMap.id ℝ (Fin 4 → ℝ)).prod
          (fderiv ℝ (fun y ↦ diagFullVel A m y w) x.1))) x.1 := by
    have hg : (fun y ↦ f_coord y w) =
        (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ diagFlat U f p.1 p.2) ∘
          fun y ↦ (y, diagFullVel A m y w) := rfl
    rw [hg]
    exact HasFDerivAt.comp x.1 hf_diff.hasFDerivAt
      ((hasFDerivAt_id x.1).prodMk hfull_base.hasFDerivAt)
  have hDf_base :
      fderiv ℝ (fun y ↦ f_coord y w) x.1 v =
        fderiv ℝ (fun y ↦ diagFlat U f y v) x.1 v +
          fderiv ℝ (fun z ↦ diagFlat U f x.1 z) v
            (fderiv ℝ (fun y ↦ diagMassShellTimeVel A m y w) x.1 v • diagStdVec 0) := by
    rw [hcomp_base.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply]
    have hfull_ap :
        fderiv ℝ (fun y ↦ diagFullVel A m y w) x.1 v =
          fderiv ℝ (fun y ↦ diagMassShellTimeVel A m y w) x.1 v • diagStdVec 0 := by
      let Df : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ := fun K ↦
        if K = 0 then fderiv ℝ (fun y ↦ diagMassShellTimeVel A m y w) x.1 else 0
      have hv0_pi : HasFDerivAt (fun y K ↦ diagFullVel A m y w K)
          (ContinuousLinearMap.pi Df) x.1 := by
        rw [hasFDerivAt_pi]
        intro ⟨k, hk⟩
        rcases k with _ | k
        · have h00 : (⟨0, hk⟩ : Fin 4) = 0 := rfl
          simpa [Df, h00, diagFullVel_zero] using hv0_base.hasFDerivAt
        · let j : Fin 3 := ⟨k, by omega⟩
          have hj : (⟨k + 1, hk⟩ : Fin 4) = Fin.natAdd 1 j := Fin.ext (Nat.add_comm k 1)
          have hne0 : Fin.natAdd 1 j ≠ (0 : Fin 4) := fun h ↦ by
            have := congrArg Fin.val h; dsimp [Fin.natAdd] at this; omega
          have heqj : (fun y ↦ diagFullVel A m y w ⟨k + 1, hk⟩) = fun _ ↦ w j := by
            funext y; rw [hj, diagFullVel_natAdd]
          rw [heqj]
          simpa [Df, hj, hne0] using hasFDerivAt_const (𝕜 := ℝ) (w j) x.1
      have hpi_eq : ContinuousLinearMap.pi Df =
          (fderiv ℝ (fun y ↦ diagMassShellTimeVel A m y w) x.1).smulRight (diagStdVec 0) := by
        ext u ⟨k, hk⟩
        rcases k with _ | k
        · have h00 : (⟨0, hk⟩ : Fin 4) = 0 := rfl
          simp [Df, h00, diagStdVec_apply]
        · let j : Fin 3 := ⟨k, by omega⟩
          have hj : (⟨k + 1, hk⟩ : Fin 4) = Fin.natAdd 1 j := Fin.ext (Nat.add_comm k 1)
          have hne0 : Fin.natAdd 1 j ≠ (0 : Fin 4) := fun h ↦ by
            have := congrArg Fin.val h; dsimp [Fin.natAdd] at this; omega
          simp [Df, hj, hne0, diagStdVec_apply]
      rw [hpi_eq] at hv0_pi
      have hv0_full : HasFDerivAt (fun y ↦ diagFullVel A m y w)
          ((fderiv ℝ (fun y ↦ diagMassShellTimeVel A m y w) x.1).smulRight (diagStdVec 0)) x.1 :=
        hv0_pi
      rw [hv0_full.fderiv, ContinuousLinearMap.smulRight_apply]
    rw [hfull_ap]
    have hprod_sum :
        (v, fderiv ℝ (fun y ↦ diagMassShellTimeVel A m y w) x.1 v • diagStdVec 0) =
          ((v, (0 : Fin 4 → ℝ)) : (Fin 4 → ℝ) × (Fin 4 → ℝ)) +
            ((0 : Fin 4 → ℝ),
              fderiv ℝ (fun y ↦ diagMassShellTimeVel A m y w) x.1 v • diagStdVec 0) :=
      by ext <;> simp
    rw [hprod_sum, map_add]
    congr 1
    · have hb_fn : (fun y ↦ diagFlat U f y v) =
          (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ diagFlat U f p.1 p.2) ∘ fun y ↦ (y, v) := rfl
      have hb : HasFDerivAt (fun y ↦ diagFlat U f y v)
          ((fderiv ℝ (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ diagFlat U f p.1 p.2) (x.1, v)).comp
            (ContinuousLinearMap.inl ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))) x.1 := by
        rw [hb_fn]
        exact (HasFDerivAt.comp x.1 hf_diff.hasFDerivAt
          ((hasFDerivAt_id x.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) v x.1))).congr_fderiv
          (by ext; simp [v])
      rw [hb.fderiv]; rfl
    · have hv_fn : (fun z ↦ diagFlat U f x.1 z) =
          (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ diagFlat U f p.1 p.2) ∘ fun z ↦ (x.1, z) := rfl
      have hv : HasFDerivAt (fun z ↦ diagFlat U f x.1 z)
          ((fderiv ℝ (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ diagFlat U f p.1 p.2) (x.1, v)).comp
            (ContinuousLinearMap.inr ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))) v := by
        rw [hv_fn]
        exact (HasFDerivAt.comp v hf_diff.hasFDerivAt
          ((hasFDerivAt_const (𝕜 := ℝ) x.1 v).prodMk (hasFDerivAt_id v))).congr_fderiv
          (by ext; simp [v])
      rw [hv.fderiv]; rfl
  have hv0_vel : Differentiable ℝ (diagMassShellTimeVel A m x.1) :=
    (contDiff_diagMassShellTimeVel_vel hA_pos hm x).differentiable (by simp)
  have hfull_vel : DifferentiableAt ℝ (fun w' ↦ diagFullVel A m x.1 w') w :=
    (contDiff_diagFullVel_vel hA_pos hm x).differentiable (by simp) w
  have hDf_vel : ∀ i : Fin 3,
      fderiv ℝ (fun w' ↦ f_coord x.1 w') w (Pi.single i 1) =
        fderiv ℝ (fun z ↦ diagFlat U f x.1 z) v
          (fderiv ℝ (diagMassShellTimeVel A m x.1) w (Pi.single i 1) • diagStdVec 0 +
            diagStdVec (Fin.natAdd 1 i)) := by
    intro i
    have hcomp_v : HasFDerivAt (fun w' ↦ f_coord x.1 w')
        ((fderiv ℝ (fun z ↦ diagFlat U f x.1 z) v).comp
          (fderiv ℝ (fun w' ↦ diagFullVel A m x.1 w') w)) w := by
      have hg : (fun w' ↦ f_coord x.1 w') =
          (fun z ↦ diagFlat U f x.1 z) ∘ (fun w' ↦ diagFullVel A m x.1 w') := rfl
      rw [hg]
      exact HasFDerivAt.comp w hf_vel.hasFDerivAt hfull_vel.hasFDerivAt
    rw [hcomp_v.fderiv, ContinuousLinearMap.comp_apply]
    congr 1
    let Df_v : Fin 4 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
      Fin.cases (fderiv ℝ (diagMassShellTimeVel A m x.1) w)
        (fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j)
    have hv_pi : HasFDerivAt (fun w' K ↦ diagFullVel A m x.1 w' K)
        (ContinuousLinearMap.pi Df_v) w := by
      rw [hasFDerivAt_pi]
      refine Fin.cases ?_ ?_
      · simp only [Df_v, Fin.cases_zero]
        exact (hv0_vel w).hasFDerivAt
      · intro j₀
        simp only [Df_v, Fin.cases_succ]
        have hsj : Fin.succ j₀ = Fin.natAdd 1 j₀ := Fin.ext (Nat.add_comm j₀.1 1)
        have heqj : (fun w' ↦ diagFullVel A m x.1 w' (Fin.succ j₀)) = fun w' ↦ w' j₀ := by
          funext w'; rw [hsj, diagFullVel_natAdd]
        rw [heqj]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j₀).hasFDerivAt
    have hv_pi_eq : ContinuousLinearMap.pi Df_v =
        (fderiv ℝ (diagMassShellTimeVel A m x.1) w).smulRight (diagStdVec 0) +
          ∑ j : Fin 3,
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).smulRight
              (diagStdVec (Fin.natAdd 1 j)) := by
      ext u K
      refine Fin.cases ?_ ?_ K
      · simp only [ContinuousLinearMap.pi_apply, Df_v, Fin.cases_zero,
          ContinuousLinearMap.proj_apply, add_apply,
          ContinuousLinearMap.smulRight_apply, FunLike.coe_sum, Finset.sum_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hne0 : ∀ j : Fin 3, Fin.natAdd 1 j ≠ (0 : Fin 4) := fun j h ↦ by
          have := congrArg Fin.val h; dsimp [Fin.natAdd] at this; omega
        rw [diagStdVec_apply, Pi.single_eq_same, mul_one]
        have hsum0 : (∑ j : Fin 3, u j * diagStdVec (Fin.natAdd 1 j) 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            simp [diagStdVec_apply, Pi.single_eq_of_ne (hne0 j).symm]
        rw [hsum0, add_zero]
      · intro j₀
        have hsj : Fin.succ j₀ = Fin.natAdd 1 j₀ := Fin.ext (Nat.add_comm j₀.1 1)
        have hne0 : Fin.natAdd 1 j₀ ≠ (0 : Fin 4) := fun h ↦ by
          have := congrArg Fin.val h; dsimp [Fin.natAdd] at this; omega
        simp only [ContinuousLinearMap.pi_apply, Df_v, Fin.cases_succ,
          ContinuousLinearMap.proj_apply, add_apply, ContinuousLinearMap.smulRight_apply,
          FunLike.coe_sum, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          diagStdVec_apply]
        rw [hsj, Pi.single_eq_of_ne hne0, mul_zero, zero_add, Finset.sum_eq_single j₀]
        · simp
        · intro j _ hjj
          have hnej : Fin.natAdd 1 j ≠ Fin.natAdd 1 j₀ :=
            fun h ↦ hjj (Fin.natAdd_injective 3 1 h)
          rw [Pi.single_eq_of_ne hnej.symm, mul_zero]
        · intro hm'; exact absurd (Finset.mem_univ j₀) hm'
    rw [hv_pi_eq] at hv_pi
    have hv_full : HasFDerivAt (fun w' ↦ diagFullVel A m x.1 w')
        ((fderiv ℝ (diagMassShellTimeVel A m x.1) w).smulRight (diagStdVec 0) +
          ∑ j : Fin 3,
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).smulRight
              (diagStdVec (Fin.natAdd 1 j))) w := hv_pi
    rw [hv_full.fderiv, add_apply, ContinuousLinearMap.smulRight_apply,
      FunLike.coe_sum, Finset.sum_apply]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
        Pi.single_eq_of_ne hji, zero_smul]
    · intro hm'; exact absurd (Finset.mem_univ i) hm'
  have hv_exp : v = diagMassShellTimeVel A m x.1 w • diagStdVec 0 +
      ∑ i : Fin 3, w i • diagStdVec (Fin.natAdd 1 i) := by
    have hne0 : ∀ i : Fin 3, Fin.natAdd 1 i ≠ (0 : Fin 4) := fun i h ↦ by
      have := congrArg Fin.val h; dsimp [Fin.natAdd] at this; omega
    ext ⟨k, hk⟩
    rcases k with _ | k
    · have h00 : (⟨0, hk⟩ : Fin 4) = 0 := rfl
      rw [h00, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      have hsum0 : (∑ c : Fin 3, (w c • diagStdVec (Fin.natAdd 1 c)) 0) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ by
          rw [Pi.smul_apply, smul_eq_mul, diagStdVec_apply, Pi.single_eq_of_ne (hne0 c).symm,
            mul_zero]
      rw [hsum0, add_zero]
      simp [v, diagFullVel_zero, diagStdVec_apply]
    · let j : Fin 3 := ⟨k, by omega⟩
      have hj : (⟨k + 1, hk⟩ : Fin 4) = Fin.natAdd 1 j := Fin.ext (Nat.add_comm k 1)
      rw [hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        diagStdVec_apply, Pi.single_eq_of_ne (hne0 j), mul_zero, zero_add]
      rw [Finset.sum_eq_single j]
      · simp [v, diagFullVel_natAdd, diagStdVec_apply]
      · intro i _ hij
        have hne : Fin.natAdd 1 i ≠ Fin.natAdd 1 j := fun h ↦ hij (Fin.natAdd_injective 3 1 h)
        simp [diagStdVec_apply, Pi.single_eq_of_ne hne.symm]
      · intro hm'; exact absurd (Finset.mem_univ j) hm'
  have hchr_exp : diagChristoffel A x.1 v v =
      diagChristoffel A x.1 v v 0 • diagStdVec 0 +
        ∑ i : Fin 3, diagChristoffel A x.1 v v (Fin.natAdd 1 i) • diagStdVec (Fin.natAdd 1 i) := by
    have hne0 : ∀ i : Fin 3, Fin.natAdd 1 i ≠ (0 : Fin 4) := fun i h ↦ by
      have := congrArg Fin.val h; dsimp [Fin.natAdd] at this; omega
    ext ⟨k, hk⟩
    rcases k with _ | k
    · have h00 : (⟨0, hk⟩ : Fin 4) = 0 := rfl
      rw [h00, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      have hsum0 : (∑ c : Fin 3, (diagChristoffel A x.1 v v (Fin.natAdd 1 c) •
          diagStdVec (Fin.natAdd 1 c)) 0) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ by
          rw [Pi.smul_apply, smul_eq_mul, diagStdVec_apply, Pi.single_eq_of_ne (hne0 c).symm,
            mul_zero]
      rw [hsum0, add_zero]
      simp [diagStdVec_apply]
    · let j : Fin 3 := ⟨k, by omega⟩
      have hj : (⟨k + 1, hk⟩ : Fin 4) = Fin.natAdd 1 j := Fin.ext (Nat.add_comm k 1)
      rw [hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        diagStdVec_apply, Pi.single_eq_of_ne (hne0 j), mul_zero, zero_add]
      rw [Finset.sum_eq_single j]
      · simp [diagStdVec_apply]
      · intro i _ hij
        have hne : Fin.natAdd 1 i ≠ Fin.natAdd 1 j := fun h ↦ hij (Fin.natAdd_injective 3 1 h)
        simp [diagStdVec_apply, Pi.single_eq_of_ne hne.symm]
      · intro hm'; exact absurd (Finset.mem_univ j) hm'
  have hbase_expand :
      fderiv ℝ (fun y ↦ f_coord y w) x.1 v =
        diagMassShellTimeVel A m x.1 w * fderiv ℝ (fun y ↦ f_coord y w) x.1 (diagStdVec 0) +
          ∑ i : Fin 3, w i * fderiv ℝ (fun y ↦ f_coord y w) x.1 (diagStdVec (Fin.natAdd 1 i)) := by
    conv_lhs => rw [hv_exp, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [← hbase_expand, hspray_raw, hDf_base]
  simp only [hDf_vel, map_add, map_smul, smul_eq_mul]
  have hchr_vel :
      fderiv ℝ (fun z ↦ diagFlat U f x.1 z) v (diagChristoffel A x.1 v v) =
        diagChristoffel A x.1 v v 0 * fderiv ℝ (fun z ↦ diagFlat U f x.1 z) v (diagStdVec 0) +
          ∑ i : Fin 3, diagChristoffel A x.1 v v (Fin.natAdd 1 i) *
            fderiv ℝ (fun z ↦ diagFlat U f x.1 z) v (diagStdVec (Fin.natAdd 1 i)) := by
    conv_lhs => rw [hchr_exp, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [hchr_vel]
  have hid := diag_geodesicSpray_timeVel_identity hA_sm hA_pos hm x w
  dsimp only at hid
  simp only [_root_.mul_add, Finset.sum_add_distrib]
  have hfactor :
      (∑ i : Fin 3, diagChristoffel A x.1 v v (Fin.natAdd 1 i) *
        (fderiv ℝ (diagMassShellTimeVel A m x.1) w (Pi.single i 1) *
          fderiv ℝ (fun z ↦ diagFlat U f x.1 z) v (diagStdVec 0))) =
        (∑ i : Fin 3, diagChristoffel A x.1 v v (Fin.natAdd 1 i) *
          fderiv ℝ (diagMassShellTimeVel A m x.1) w (Pi.single i 1)) *
          fderiv ℝ (fun z ↦ diagFlat U f x.1 z) v (diagStdVec 0) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfactor]
  have hcomb :
      fderiv ℝ (fun y ↦ diagMassShellTimeVel A m y w) x.1 v *
          fderiv ℝ (fun z ↦ diagFlat U f x.1 z) v (diagStdVec 0) -
        (∑ i : Fin 3, diagChristoffel A x.1 v v (Fin.natAdd 1 i) *
          fderiv ℝ (diagMassShellTimeVel A m x.1) w (Pi.single i 1)) *
          fderiv ℝ (fun z ↦ diagFlat U f x.1 z) v (diagStdVec 0) =
        -(diagChristoffel A x.1 v v 0 *
          fderiv ℝ (fun z ↦ diagFlat U f x.1 z) v (diagStdVec 0)) := by
    calc _ = (fderiv ℝ (fun y ↦ diagMassShellTimeVel A m y w) x.1 v -
            ∑ i : Fin 3, diagChristoffel A x.1 v v (Fin.natAdd 1 i) *
              fderiv ℝ (diagMassShellTimeVel A m x.1) w (Pi.single i 1)) *
            fderiv ℝ (fun z ↦ diagFlat U f x.1 z) v (diagStdVec 0) := by ring
      _ = _ := by rw [hid]; ring
  linarith

/-- **Universal diagonal vertical Laplacian coordinate identity (`Δ^{\mathrm{ver}}_m f`)**:
for any restricted frame `u ∈ SO⁺(U)` with `m • u(e_0) = diagFullVel A m u.1.1 w` and `f` twice
differentiable along the fiber at `u`, `massShellVerticalLaplacian m f u` equals the explicit
coordinate elliptic-drift operator on
`f_coord w' := diagFlat U f u.1.1 (diagFullVel A m u.1.1 w')`. -/
theorem massShellVerticalLaplacian_diagLorentzMetric
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA_sm : ∀ K : Fin 4, ContDiffOn ℝ ∞ (A K) U)
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x)
    {m : ℝ} (hm : 0 < m)
    (f : TotalSpace (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (M := U)) → ℝ)
    (u : RestrictedFrameBundle
      (isLorentzianMetric_diagLorentzMetric U A hA_sm hA_pos)
      (diagLorentzTimeOrientation U A hA_sm hA_pos)
      (diagLorentzOrientation U))
    (w : Fin 3 → ℝ)
    (hvel : (m • frameBasisVec u 0 : Fin 4 → ℝ) = diagFullVel A m u.1.1 w)
    (hf_c2 : ContDiffAt ℝ 2 (fun z : Fin 4 → ℝ ↦ diagFlat U f u.1.1 z)
      (diagFullVel A m u.1.1 w)) :
    let f_coord : (Fin 3 → ℝ) → ℝ := fun w' ↦ diagFlat U f u.1.1 (diagFullVel A m u.1.1 w')
    massShellVerticalLaplacian m f u =
      (∑ i : Fin 3, ∑ j : Fin 3,
        ((if i = j then (1 : ℝ) else 0) / A (Fin.natAdd 1 i) u.1.1 + w i * w j / m ^ 2) *
          fderiv ℝ (fun w' ↦ fderiv ℝ f_coord w' (Pi.single j 1)) w (Pi.single i 1)) +
        ∑ i : Fin 3, (3 * w i / m ^ 2) * fderiv ℝ f_coord w (Pi.single i 1) := by
  intro f_coord
  let g := diagLorentzMetric U A hA_sm hA_pos
  let x := u.1
  let w_on : Fin 3 → ℝ := fun i ↦ Real.sqrt (A (Fin.natAdd 1 i) x.1) * w i
  let v_ms : MassShellFiber (diagLorentzTimeOrientation U A hA_sm hA_pos) m x :=
    massShellCoordHomeomorph
      (isLorentzianMetric_diagLorentzMetric U A hA_sm hA_pos)
      (diagFrameRaw_isOrthochronousFrame U A hA_sm hA_pos x) hm w_on
  let u_w := boostToMassShellFrame hm (diagLorentzRestrictedFrame U A hA_sm hA_pos x) v_ms
  have hv_eq : (v_ms.1 : Fin 4 → ℝ) = diagFullVel A m x.1 w :=
    diagFullVel_eq_massShellCoordHomeomorph hA_sm hA_pos hm x w
  have huw_vel : m • frameBasisVec u_w 0 = v_ms.1 :=
    boostToMassShellFrame_vel hm (diagLorentzRestrictedFrame U A hA_sm hA_pos x) v_ms
  have hf_c2_u : ContDiffAt ℝ 2 (fun z : Fin 4 → ℝ ↦ f ⟨u.1, z⟩) (m • frameBasisVec u 0) := by
    have hfn : (fun z : Fin 4 → ℝ ↦ f ⟨u.1, z⟩) = fun z ↦ diagFlat U f x.1 z := by
      funext z; exact (diagFlat_of_mem x.2 z).symm
    rw [hfn, hvel]
    exact hf_c2
  have hf_c2_w : ContDiffAt ℝ 2 (fun z : Fin 4 → ℝ ↦ f ⟨u_w.1, z⟩) v_ms.1 := by
    have hfn : (fun z : Fin 4 → ℝ ↦ f ⟨u_w.1, z⟩) = fun z ↦ diagFlat U f x.1 z := by
      funext z; exact (diagFlat_of_mem x.2 z).symm
    change ContDiffAt ℝ 2 (fun z : Fin 4 → ℝ ↦ f ⟨u_w.1, z⟩) (v_ms.1 : Fin 4 → ℝ)
    rw [hfn, hv_eq]
    exact hf_c2
  have hinv_eq :
      massShellVerticalLaplacian m f u = massShellVerticalLaplacian m f u_w := by
    refine massShellVerticalLaplacian_eq_of_vel hm u u_w rfl ?_ f ?_
    · change (m • frameBasisVec u 0 : Fin 4 → ℝ) = (m • frameBasisVec u_w 0 : Fin 4 → ℝ)
      rw [hvel, huw_vel, hv_eq]
    · rw [huw_vel]
      exact hf_c2_w
  rw [hinv_eq, massShellVerticalLaplacian_coord_eq u_w
    (diagFrameRaw_isOrthochronousFrame U A hA_sm hA_pos u_w.1) hm w_on huw_vel f hf_c2_w]
  let S_inv : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      (Real.sqrt (A (Fin.natAdd 1 i) x.1))⁻¹ •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have hS_inv_apply : ∀ y i, S_inv y i = (Real.sqrt (A (Fin.natAdd 1 i) x.1))⁻¹ * y i := by
    intro y i; simp [S_inv]
  have hS_inv_won : S_inv w_on = w := by
    ext i
    rw [hS_inv_apply]
    dsimp only [w_on]
    field_simp [(Real.sqrt_pos.mpr (hA_pos _ x.1 x.2)).ne']
  have hf_on_eq :
      (fun y : Fin 3 → ℝ ↦ f ⟨u_w.1,
        (massShellCoordHomeomorph
          (isLorentzianMetric_diagLorentzMetric U A hA_sm hA_pos)
          (diagFrameRaw_isOrthochronousFrame U A hA_sm hA_pos u_w.1) hm y).1⟩) =
        fun y ↦ f_coord (S_inv y) := by
    funext y
    change f ⟨x, (massShellCoordHomeomorph
      (isLorentzianMetric_diagLorentzMetric U A hA_sm hA_pos)
      (diagFrameRaw_isOrthochronousFrame U A hA_sm hA_pos x) hm y).1⟩ = f_coord (S_inv y)
    have hwon : y = fun i ↦ Real.sqrt (A (Fin.natAdd 1 i) x.1) * S_inv y i := by
      ext i; rw [hS_inv_apply]; field_simp [(Real.sqrt_pos.mpr (hA_pos _ x.1 x.2)).ne']
    conv_lhs => rw [hwon]
    rw [diagFullVel_eq_massShellCoordHomeomorph hA_sm hA_pos hm x (S_inv y)]
    exact (diagFlat_of_mem x.2 _).symm
  rw [hf_on_eq]
  have hf_coord_c2 : ContDiffAt ℝ 2 f_coord w :=
    hf_c2.comp w ((contDiff_diagFullVel_vel hA_pos hm x).contDiffAt.of_le (by simp))
  have hf_coord_c2_nhds : ∀ᶠ w' in 𝓝 w, ContDiffAt ℝ 2 f_coord w' :=
    hf_coord_c2.eventually (by simp)
  have hf_diff_nhds : ∀ᶠ w' in 𝓝 w, DifferentiableAt ℝ f_coord w' := by
    filter_upwards [hf_coord_c2_nhds] with w' hw'
    exact hw'.differentiableAt (by simp)
  have hS_cont : Continuous S_inv := S_inv.continuous
  have hderiv1 : ∀ᶠ y in 𝓝 w_on, ∀ j : Fin 3,
      fderiv ℝ (fun y' ↦ f_coord (S_inv y')) y (Pi.single j 1) =
        (Real.sqrt (A (Fin.natAdd 1 j) x.1))⁻¹ *
          fderiv ℝ f_coord (S_inv y) (Pi.single j 1) := by
    have hnh : ∀ᶠ y in 𝓝 w_on, DifferentiableAt ℝ f_coord (S_inv y) := by
      rw [← hS_inv_won] at hf_diff_nhds
      exact hS_cont.continuousAt hf_diff_nhds
    filter_upwards [hnh] with y hy j
    have hcomp : HasFDerivAt (fun y' ↦ f_coord (S_inv y'))
        ((fderiv ℝ f_coord (S_inv y)).comp S_inv) y :=
      hy.hasFDerivAt.comp y S_inv.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    have hSj : S_inv (Pi.single j 1) =
        (Real.sqrt (A (Fin.natAdd 1 j) x.1))⁻¹ • (Pi.single j 1 : Fin 3 → ℝ) := by
      ext k
      rw [hS_inv_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = j
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    rw [hSj, map_smul, smul_eq_mul]
  have hd1_pt : ∀ j : Fin 3,
      fderiv ℝ (fun y' ↦ f_coord (S_inv y')) w_on (Pi.single j 1) =
        (Real.sqrt (A (Fin.natAdd 1 j) x.1))⁻¹ *
          fderiv ℝ f_coord w (Pi.single j 1) := by
    have h0 := hderiv1.self_of_nhds
    rw [hS_inv_won] at h0
    exact h0
  have hderiv2 : ∀ i j : Fin 3,
      fderiv ℝ (fun y' ↦ fderiv ℝ (fun y'' ↦ f_coord (S_inv y'')) y' (Pi.single j 1))
          w_on (Pi.single i 1) =
        (Real.sqrt (A (Fin.natAdd 1 i) x.1))⁻¹ *
          ((Real.sqrt (A (Fin.natAdd 1 j) x.1))⁻¹ *
            fderiv ℝ (fun w' ↦ fderiv ℝ f_coord w' (Pi.single j 1)) w (Pi.single i 1)) := by
    intro i j
    have hev_j : (fun y' ↦ fderiv ℝ (fun y'' ↦ f_coord (S_inv y'')) y' (Pi.single j 1)) =ᶠ[𝓝 w_on]
        fun y' ↦ (Real.sqrt (A (Fin.natAdd 1 j) x.1))⁻¹ *
          fderiv ℝ f_coord (S_inv y') (Pi.single j 1) := by
      filter_upwards [hderiv1] with y hy
      exact hy j
    rw [hev_j.fderiv_eq]
    have hfd_diff : DifferentiableAt ℝ (fun w' ↦ fderiv ℝ f_coord w' (Pi.single j 1)) w := by
      have hfderiv_c1 : ContDiffAt ℝ 1 (fderiv ℝ f_coord) w :=
        hf_coord_c2.fderiv_right (by norm_num)
      exact ((hfderiv_c1.clm_apply contDiffAt_const).differentiableAt (by simp))
    have hfd_c2 : HasFDerivAt
        (fun y' ↦ (Real.sqrt (A (Fin.natAdd 1 j) x.1))⁻¹ *
          fderiv ℝ f_coord (S_inv y') (Pi.single j 1))
        ((Real.sqrt (A (Fin.natAdd 1 j) x.1))⁻¹ •
          ((fderiv ℝ (fun w' ↦ fderiv ℝ f_coord w' (Pi.single j 1)) w).comp S_inv)) w_on := by
      have hfd_w :
          DifferentiableAt ℝ (fun w' ↦ fderiv ℝ f_coord w' (Pi.single j 1)) (S_inv w_on) := by
        rwa [hS_inv_won]
      have h0 := (HasFDerivAt.comp w_on hfd_w.hasFDerivAt S_inv.hasFDerivAt).const_mul
        (Real.sqrt (A (Fin.natAdd 1 j) x.1))⁻¹
      simpa [hS_inv_won] using h0
    rw [hfd_c2.fderiv, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    have hSi : S_inv (Pi.single i 1) =
        (Real.sqrt (A (Fin.natAdd 1 i) x.1))⁻¹ • (Pi.single i 1 : Fin 3 → ℝ) := by
      ext k
      rw [hS_inv_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = i
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    rw [hSi, map_smul, smul_eq_mul]
    ring
  simp_rw [hderiv2, hd1_pt, massShellInvMetric_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hi_ne : Real.sqrt (A (Fin.natAdd 1 i) x.1) ≠ 0 :=
      (Real.sqrt_pos.mpr (hA_pos _ x.1 x.2)).ne'
    have hj_ne : Real.sqrt (A (Fin.natAdd 1 j) x.1) ≠ 0 :=
      (Real.sqrt_pos.mpr (hA_pos _ x.1 x.2)).ne'
    have hsq_i : Real.sqrt (A (Fin.natAdd 1 i) x.1) ^ 2 = A (Fin.natAdd 1 i) x.1 :=
      Real.sq_sqrt (hA_pos _ x.1 x.2).le
    let F2 := fderiv ℝ (fun w' ↦ fderiv ℝ f_coord w' (Pi.single j 1)) w (Pi.single i 1)
    change massShellInvMetric m w_on i j * _ = _
    rw [massShellInvMetric_def]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, w_on]
      calc (1 + Real.sqrt (A (Fin.natAdd 1 i) x.1) * w i *
              (Real.sqrt (A (Fin.natAdd 1 i) x.1) * w i) / m ^ 2) *
            ((Real.sqrt (A (Fin.natAdd 1 i) x.1))⁻¹ *
              ((Real.sqrt (A (Fin.natAdd 1 i) x.1))⁻¹ * F2))
          = (((Real.sqrt (A (Fin.natAdd 1 i) x.1) ^ 2)⁻¹ + w i * w i / m ^ 2 *
              (Real.sqrt (A (Fin.natAdd 1 i) x.1) ^ 2 *
                (Real.sqrt (A (Fin.natAdd 1 i) x.1) ^ 2)⁻¹))) * F2 := by ring
        _ = (1 / A (Fin.natAdd 1 i) x.1 + w i * w i / m ^ 2) * F2 := by
          rw [hsq_i]; field_simp [(hA_pos _ x.1 x.2).ne']
    · simp only [hij, ↓reduceIte, zero_add, w_on]
      calc (Real.sqrt (A (Fin.natAdd 1 i) x.1) * w i *
              (Real.sqrt (A (Fin.natAdd 1 j) x.1) * w j) / m ^ 2) *
            ((Real.sqrt (A (Fin.natAdd 1 i) x.1))⁻¹ *
              ((Real.sqrt (A (Fin.natAdd 1 j) x.1))⁻¹ * F2))
          = (0 / A (Fin.natAdd 1 i) x.1 + w i * w j / m ^ 2 *
              ((Real.sqrt (A (Fin.natAdd 1 i) x.1) * (Real.sqrt (A (Fin.natAdd 1 i) x.1))⁻¹) *
                (Real.sqrt (A (Fin.natAdd 1 j) x.1) *
                  (Real.sqrt (A (Fin.natAdd 1 j) x.1))⁻¹))) * F2 := by ring
        _ = (0 / A (Fin.natAdd 1 i) x.1 + w i * w j / m ^ 2) * F2 := by
          rw [mul_inv_cancel₀ hi_ne, mul_inv_cancel₀ hj_ne, mul_one, mul_one]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_ne : Real.sqrt (A (Fin.natAdd 1 j) x.1) ≠ 0 :=
      (Real.sqrt_pos.mpr (hA_pos _ x.1 x.2)).ne'
    let F1 := fderiv ℝ f_coord w (Pi.single j 1)
    dsimp only [w_on]
    calc ((3 : ℕ) : ℝ) / m ^ 2 *
          (Real.sqrt (A (Fin.natAdd 1 j) x.1) * w j *
            ((Real.sqrt (A (Fin.natAdd 1 j) x.1))⁻¹ * F1))
        = (3 * w j / m ^ 2) *
            (Real.sqrt (A (Fin.natAdd 1 j) x.1) * (Real.sqrt (A (Fin.natAdd 1 j) x.1))⁻¹) * F1 := by
          norm_num; ring
      _ = (3 * w j / m ^ 2) * F1 := by rw [mul_inv_cancel₀ hj_ne, mul_one]

/-- Coordinate Fokker–Planck PDE `L_m f_coord = (σ² / 2) Δ^{\mathrm{ver}}_m f_coord` on
`(U, diagLorentzMetric A)`. -/
@[expose] def DiagFokkerPlanckCoord
    (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (m σ : ℝ)
    (f_coord : (Fin 4 → ℝ) → (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ x ∈ U, ∀ w : Fin 3 → ℝ,
    let v := diagFullVel A m x w
    (diagMassShellTimeVel A m x w * fderiv ℝ (fun y ↦ f_coord y w) x (diagStdVec 0) +
        ∑ i : Fin 3, w i * fderiv ℝ (fun y ↦ f_coord y w) x (diagStdVec (Fin.natAdd 1 i))) -
        ∑ i : Fin 3,
          diagChristoffel A x v v (Fin.natAdd 1 i) *
            fderiv ℝ (fun w' ↦ f_coord x w') w (Pi.single i 1) =
      (σ ^ 2 / 2) *
        ((∑ i : Fin 3, ∑ j : Fin 3,
          ((if i = j then (1 : ℝ) else 0) / A (Fin.natAdd 1 i) x + w i * w j / m ^ 2) *
            fderiv ℝ (fun w' ↦ fderiv ℝ (f_coord x) w' (Pi.single j 1)) w (Pi.single i 1)) +
          ∑ i : Fin 3, (3 * w i / m ^ 2) * fderiv ℝ (f_coord x) w (Pi.single i 1))

/-- Forward bridge: any `C²` geometric solution `f : TU → ℝ` of `SatisfiesMassShellFokkerPlanck`
on `(U, diagLorentzMetric A)` restricts to a solution of `DiagFokkerPlanckCoord`. -/
theorem satisfiesMassShellFokkerPlanck_to_diagCoord
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA_sm : ∀ K : Fin 4, ContDiffOn ℝ ∞ (A K) U)
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x)
    {m σ : ℝ} (hm : 0 < m)
    {f : TotalSpace (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (M := U)) → ℝ}
    (hf_c2 : ∀ x ∈ U, ∀ w : Fin 3 → ℝ,
      ContDiffAt ℝ 2 (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ diagFlat U f p.1 p.2)
        (x, diagFullVel A m x w))
    (hfp : SatisfiesMassShellFokkerPlanck
      (hg := isLorentzianMetric_diagLorentzMetric U A hA_sm hA_pos)
      (τ_or := diagLorentzTimeOrientation U A hA_sm hA_pos)
      (o := diagLorentzOrientation U)
      (diagLorentzMetric U A hA_sm hA_pos) m σ f) :
    DiagFokkerPlanckCoord U A m σ
      (fun y w' ↦ diagFlat U f y (diagFullVel A m y w')) := by
  intro x hx w
  let x₀ : U := ⟨x, hx⟩
  let w_on : Fin 3 → ℝ := fun i ↦ Real.sqrt (A (Fin.natAdd 1 i) x) * w i
  let v_ms : MassShellFiber (diagLorentzTimeOrientation U A hA_sm hA_pos) m x₀ :=
    massShellCoordHomeomorph
      (isLorentzianMetric_diagLorentzMetric U A hA_sm hA_pos)
      (diagFrameRaw_isOrthochronousFrame U A hA_sm hA_pos x₀) hm w_on
  let u := boostToMassShellFrame hm (diagLorentzRestrictedFrame U A hA_sm hA_pos x₀) v_ms
  have hvel : (m • frameBasisVec u 0 : Fin 4 → ℝ) = diagFullVel A m x₀.1 w := by
    rw [boostToMassShellFrame_vel]
    exact diagFullVel_eq_massShellCoordHomeomorph hA_sm hA_pos hm x₀ w
  have hf_diff : DifferentiableAt ℝ
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ diagFlat U f p.1 p.2)
      (x₀.1, diagFullVel A m x₀.1 w) :=
    (hf_c2 x hx w).differentiableAt (by simp)
  have hf_fib : ContDiffAt ℝ 2 (fun z : Fin 4 → ℝ ↦ diagFlat U f x₀.1 z)
      (diagFullVel A m x₀.1 w) :=
    (hf_c2 x hx w).comp (diagFullVel A m x₀.1 w)
      ((contDiffAt_const (c := x₀.1)).prodMk contDiffAt_id)
  have hfp_u := hfp u
  have hm_eq : (⟨u.1, m • frameBasisVec u 0⟩ :
      TotalSpace (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (M := U))) =
      ⟨x₀, diagFullVel A m x₀.1 w⟩ := by
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    exact hvel
  rw [hm_eq] at hfp_u
  rw [massShellGeodesicSprayDeriv_diagLorentzMetric hA_sm hA_pos hm f x₀ w hf_diff,
    massShellVerticalLaplacian_diagLorentzMetric hA_sm hA_pos hm f u w hvel hf_fib] at hfp_u
  exact hfp_u

/-- Converse bridge: any `C²` coordinate solution `g_coord` of `DiagFokkerPlanckCoord` lifts via
`diagCoordExtension` to a solution of the intrinsic `SatisfiesMassShellFokkerPlanck` on
`(U, diagLorentzMetric A)`. -/
theorem diagCoord_to_satisfiesMassShellFokkerPlanck
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA_sm : ∀ K : Fin 4, ContDiffOn ℝ ∞ (A K) U)
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x)
    {m σ : ℝ} (hm : 0 < m)
    {g_coord : (Fin 4 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hg_c2 : ContDiffOn ℝ 2 (fun q : (Fin 4 → ℝ) × (Fin 3 → ℝ) ↦ g_coord q.1 q.2)
      ((U : Set (Fin 4 → ℝ)) ×ˢ Set.univ))
    (hfp : DiagFokkerPlanckCoord U A m σ g_coord) :
    SatisfiesMassShellFokkerPlanck
      (hg := isLorentzianMetric_diagLorentzMetric U A hA_sm hA_pos)
      (τ_or := diagLorentzTimeOrientation U A hA_sm hA_pos)
      (o := diagLorentzOrientation U)
      (diagLorentzMetric U A hA_sm hA_pos) m σ (diagCoordExtension U g_coord) := by
  intro u
  let x := u.1
  let w : Fin 3 → ℝ := fun i ↦ ((m • frameBasisVec u 0 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    Fin 4 → ℝ) (Fin.natAdd 1 i)
  have hvel : (m • frameBasisVec u 0 : Fin 4 → ℝ) = diagFullVel A m x.1 w :=
    massShellVel_recover hA_sm hA_pos hm u
  have hm_eq : (⟨u.1, m • frameBasisVec u 0⟩ :
      TotalSpace (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (M := U))) =
      ⟨x, diagFullVel A m x.1 w⟩ := TotalSpace.ext rfl (heq_of_eq hvel)
  let ext_prod : (Fin 4 → ℝ) × (Fin 4 → ℝ) → (Fin 4 → ℝ) × (Fin 3 → ℝ) :=
    fun p ↦ (p.1, fun i : Fin 3 ↦ p.2 (Fin.natAdd 1 i))
  have hext_c2 : ContDiff ℝ ∞ ext_prod :=
    contDiff_fst.prodMk
      (contDiff_pi.2 fun i ↦
        (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) (Fin.natAdd 1 i)).comp contDiff_snd)
  have hcomp_c2 : ContDiffAt ℝ 2
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ g_coord p.1 (fun i ↦ p.2 (Fin.natAdd 1 i)))
      (x.1, diagFullVel A m x.1 w) := by
    have hmem : ext_prod (x.1, diagFullVel A m x.1 w) ∈
        ((U : Set (Fin 4 → ℝ)) ×ˢ (Set.univ : Set (Fin 3 → ℝ))) := ⟨x.2, trivial⟩
    have hopen : IsOpen ((U : Set (Fin 4 → ℝ)) ×ˢ (Set.univ : Set (Fin 3 → ℝ))) :=
      U.isOpen.prod isOpen_univ
    exact (hg_c2.contDiffAt (hopen.mem_nhds hmem)).comp
      (x.1, diagFullVel A m x.1 w) (hext_c2.contDiffAt.of_le (by simp))
  have hev_flat :
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ diagFlat U (diagCoordExtension U g_coord) p.1 p.2)
        =ᶠ[𝓝 (x.1, diagFullVel A m x.1 w)]
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ g_coord p.1 (fun i ↦ p.2 (Fin.natAdd 1 i))) := by
    have hmem_p : (x.1, diagFullVel A m x.1 w) ∈ (U : Set (Fin 4 → ℝ)) ×ˢ Set.univ :=
      ⟨x.2, trivial⟩
    filter_upwards [(U.isOpen.prod isOpen_univ).mem_nhds hmem_p] with p hp
    rw [diagFlat_of_mem hp.1]
    rfl
  have hflat_c2 : ContDiffAt ℝ 2
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ diagFlat U (diagCoordExtension U g_coord) p.1 p.2)
      (x.1, diagFullVel A m x.1 w) :=
    hcomp_c2.congr_of_eventuallyEq hev_flat
  have hflat_diff : DifferentiableAt ℝ
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ diagFlat U (diagCoordExtension U g_coord) p.1 p.2)
      (x.1, diagFullVel A m x.1 w) :=
    hflat_c2.differentiableAt (by simp)
  have hflat_fib : ContDiffAt ℝ 2
      (fun z : Fin 4 → ℝ ↦ diagFlat U (diagCoordExtension U g_coord) x.1 z)
      (diagFullVel A m x.1 w) :=
    hflat_c2.comp (diagFullVel A m x.1 w) ((contDiffAt_const (c := x.1)).prodMk contDiffAt_id)
  rw [hm_eq,
    massShellGeodesicSprayDeriv_diagLorentzMetric hA_sm hA_pos hm
      (diagCoordExtension U g_coord) x w hflat_diff,
    massShellVerticalLaplacian_diagLorentzMetric hA_sm hA_pos hm
      (diagCoordExtension U g_coord) u w hvel hflat_fib]
  have hev_base :
      (fun y ↦ diagFlat U (diagCoordExtension U g_coord) y (diagFullVel A m y w)) =ᶠ[𝓝 x.1]
        fun y ↦ g_coord y w := by
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    rw [diagFlat_of_mem hy, diagCoordExtension_diagFullVel]
  have heq_vel :
      (fun w' ↦ diagFlat U (diagCoordExtension U g_coord) x.1 (diagFullVel A m x.1 w')) =
        g_coord x.1 := by
    funext w'
    rw [diagFlat_of_mem x.2, diagCoordExtension_diagFullVel]
  rw [hev_base.fderiv_eq, heq_vel]
  exact hfp x.1 x.2 w

end DiagMassShellBridge

end Papers.arxiv_2403_12270
