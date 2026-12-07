module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. B. Wiegmann, "Multivalued
   Wess-Zumino-Novikov Functional and Chiral Anomaly in Hydrodynamics", arXiv:2403.19909 (v4),
   https://arxiv.org/abs/2403.19909. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19909.CartanHamilton
public import Papers.arxiv_2403_19909.HelicityAnomaly
public import Papers.arxiv_2403_19909.PhaseSpaceWZN
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Stokes

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity

/-!
# Stokes Boundary, Schouten Identity, and WZN Equations of Motion (`arXiv:2403.19909v4`)

Under standard Lean axioms, this module formalizes the geometric and dynamical results of
`arXiv:2403.19909v4` (Sections 1, 7–10):
- Stokes boundary realization of the multivalued Hopf–Novikov functional on a 5-manifold with
  boundary, contact phase-space volume and positivity (`[Footnote3]`), Erratum 7
  witness for the `(k / 4) H_+` factor in `\label{37}`, and general even-dimensional exterior
  derivative of `anomalousCurrentForm`.
- The 4D Schouten trace identity (`\la{392}`, `\label{46}` derivation), Erratum 8 index-collision
  witness on `main.tex:701`, `Θ`-cancellation in Carter's canonical equation, and full WZN Euler
  and stress-tensor equations (`\la{46}`, `\la{47}`) in both directions (`wzn_euler_of_carter` and
  `carter_of_wzn_euler`).
-/

public section

namespace Papers.arxiv_2403_19909

open PaperLib PaperLib.Dynamics MeasureTheory TauCeti
open scoped ContDiff Manifold

/-! ### 1. Novikov multivalued functional on a 5-manifold with boundary -/

section BoundaryStokes

private theorem isCompact_tsupport_wznFourForm {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (Θ : SmoothForm I M ℝ 0) (Ω : SmoothForm I M ℝ 2)
    (hcΘ : IsCompact (_root_.tsupport (α := E [⋀^Fin 0]→L[ℝ] ℝ) Θ.1)) :
    IsCompact (_root_.tsupport (α := E [⋀^Fin 4]→L[ℝ] ℝ) (wznFourForm Θ Ω).1) :=
  hcΘ.of_isClosed_subset (_root_.isClosed_tsupport _) <| by
    rw [wznFourForm_def, SmoothForm.coe_wedge, RoughForm.wedge_def]
    exact RoughForm.tsupport_wedgeWith_subset_left (ContinuousLinearMap.mul ℝ ℝ) Θ.1
      (SmoothForm.wedge Ω Ω).1

section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 5) M]
  [IsManifold (𝓡∂ 5) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **Stokes boundary realization of the multivalued Novikov functional** (`\label{34}`,
`main.tex:645-653`): if `π ∧ dπ ∧ dπ = dΦ` globally on an oriented 5-manifold with boundary `M`
and `Φ` has compact support, then `∫_M π ∧ dπ ∧ dπ = ∫_{∂M} Φ`. -/
theorem integralTopForm_hopfNovikovForm_eq_boundary
    (o : Manifold.Orientation (𝓡∂ 5) M (Fin 5)) (π : SmoothForm (𝓡∂ 5) M ℝ 1)
    (Φ : SmoothForm (𝓡∂ 5) M ℝ 4) (hΦ : hopfNovikovForm π = mextDerivₗ (𝓡∂ 5) 4 Φ)
    (hc : IsCompact (_root_.tsupport
      (α := (EuclideanSpace ℝ (Fin 5)) [⋀^Fin 4]→L[ℝ] ℝ) Φ.1)) :
    integralTopForm o (hopfNovikovForm π).1 =
      integralTopForm (boundaryOrientation o) (boundaryRestriction Φ.1) := by
  rw [hΦ, mextDerivₗ_apply]
  exact integralTopForm_mextDeriv o (Φ.isSmoothForm.of_le (by simp)) hc

/-- **Cylinder boundary realization (`\label{34}`, `main.tex:645-659`)**: for a
smooth map `proj : M → B` to a `< 5`-dimensional manifold `B` and `π = proj^* p + dΘ`, the 5D
Hopf–Novikov integral equals `∫_{∂M} wznFourForm Θ (proj^* dp)` with exact coefficient `1`. -/
theorem integralTopForm_hopfNovikovForm_cylinder_eq_boundary
    {E' H' B : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace B]
    [ChartedSpace H' B] [IsManifold I' ∞ B] (hdimB : Module.finrank ℝ E' < 5)
    (o : Manifold.Orientation (𝓡∂ 5) M (Fin 5)) (proj : M → B)
    (hproj : ContMDiff (𝓡∂ 5) I' ∞ proj) (p : SmoothForm I' B ℝ 1)
    (Θ : SmoothForm (𝓡∂ 5) M ℝ 0)
    (hc : IsCompact (_root_.tsupport (α := (EuclideanSpace ℝ (Fin 5)) [⋀^Fin 4]→L[ℝ] ℝ)
      (wznFourForm Θ (SmoothForm.mpullback proj hproj (mextDerivₗ I' 1 p))).1)) :
    integralTopForm o
        (hopfNovikovForm (SmoothForm.mpullback proj hproj p + mextDerivₗ (𝓡∂ 5) 0 Θ)).1 =
      integralTopForm (boundaryOrientation o) (boundaryRestriction
        (wznFourForm Θ (SmoothForm.mpullback proj hproj (mextDerivₗ I' 1 p))).1) :=
  integralTopForm_hopfNovikovForm_eq_boundary o _ _
    (hopfNovikovForm_cylinder_eq_mextDerivₗ_wznFourForm hdimB proj hproj p Θ) hc

/-- Compactly supported chiral phase `Θ` variant of
`integralTopForm_hopfNovikovForm_cylinder_eq_boundary`. -/
theorem integralTopForm_hopfNovikovForm_cylinder_eq_boundary_of_compact_phase
    {E' H' B : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace B]
    [ChartedSpace H' B] [IsManifold I' ∞ B] (hdimB : Module.finrank ℝ E' < 5)
    (o : Manifold.Orientation (𝓡∂ 5) M (Fin 5)) (proj : M → B)
    (hproj : ContMDiff (𝓡∂ 5) I' ∞ proj) (p : SmoothForm I' B ℝ 1)
    (Θ : SmoothForm (𝓡∂ 5) M ℝ 0)
    (hcΘ : IsCompact (_root_.tsupport
      (α := (EuclideanSpace ℝ (Fin 5)) [⋀^Fin 0]→L[ℝ] ℝ) Θ.1)) :
    integralTopForm o
        (hopfNovikovForm (SmoothForm.mpullback proj hproj p + mextDerivₗ (𝓡∂ 5) 0 Θ)).1 =
      integralTopForm (boundaryOrientation o) (boundaryRestriction
        (wznFourForm Θ (SmoothForm.mpullback proj hproj (mextDerivₗ I' 1 p))).1) :=
  integralTopForm_hopfNovikovForm_cylinder_eq_boundary hdimB o proj hproj p Θ
    (isCompact_tsupport_wznFourForm Θ _ hcΘ)

/-- **Primitive independence on `M` with boundary (`main.tex:651-656`)**: any two compactly
supported 4-form primitives `Φ₁, Φ₂` of `hopfNovikovForm π` have identical boundary integrals. -/
theorem integralTopForm_boundaryRestriction_primitive_unique
    (o : Manifold.Orientation (𝓡∂ 5) M (Fin 5)) (π : SmoothForm (𝓡∂ 5) M ℝ 1)
    (Φ₁ Φ₂ : SmoothForm (𝓡∂ 5) M ℝ 4)
    (hΦ₁ : mextDerivₗ (𝓡∂ 5) 4 Φ₁ = hopfNovikovForm π)
    (hΦ₂ : mextDerivₗ (𝓡∂ 5) 4 Φ₂ = hopfNovikovForm π)
    (hc₁ : IsCompact (_root_.tsupport
      (α := (EuclideanSpace ℝ (Fin 5)) [⋀^Fin 4]→L[ℝ] ℝ) Φ₁.1))
    (hc₂ : IsCompact (_root_.tsupport
      (α := (EuclideanSpace ℝ (Fin 5)) [⋀^Fin 4]→L[ℝ] ℝ) Φ₂.1)) :
    integralTopForm (boundaryOrientation o) (boundaryRestriction Φ₁.1) =
      integralTopForm (boundaryOrientation o) (boundaryRestriction Φ₂.1) := by
  rw [← integralTopForm_hopfNovikovForm_eq_boundary o π Φ₁ hΦ₁.symm hc₁,
    ← integralTopForm_hopfNovikovForm_eq_boundary o π Φ₂ hΦ₂.symm hc₂]

/-- **Boundary gauge-shift inflow (`main.tex:674`)**: shifting `π ↦ π + dΘ` (with compactly
supported `π, Θ`) changes the 5D Hopf–Novikov integral on `M` by the boundary WZN integral. -/
theorem integralTopForm_hopfNovikovForm_gauge_shift_boundary
    (o : Manifold.Orientation (𝓡∂ 5) M (Fin 5)) (π : SmoothForm (𝓡∂ 5) M ℝ 1)
    (Θ : SmoothForm (𝓡∂ 5) M ℝ 0)
    (hcπ : IsCompact (_root_.tsupport
      (α := (EuclideanSpace ℝ (Fin 5)) [⋀^Fin 1]→L[ℝ] ℝ) π.1))
    (hcΘ : IsCompact (_root_.tsupport
      (α := (EuclideanSpace ℝ (Fin 5)) [⋀^Fin 0]→L[ℝ] ℝ) Θ.1)) :
    integralTopForm o (hopfNovikovForm (π + mextDerivₗ (𝓡∂ 5) 0 Θ)).1 -
        integralTopForm o (hopfNovikovForm π).1 =
      integralTopForm (boundaryOrientation o)
        (boundaryRestriction (wznFourForm Θ (mextDerivₗ (𝓡∂ 5) 1 π)).1) := by
  let ψ := wznFourForm Θ (mextDerivₗ (𝓡∂ 5) 1 π)
  have hcψ : IsCompact (_root_.tsupport
      (α := (EuclideanSpace ℝ (Fin 5)) [⋀^Fin 4]→L[ℝ] ℝ) ψ.1) :=
    isCompact_tsupport_wznFourForm Θ (mextDerivₗ (𝓡∂ 5) 1 π) hcΘ
  have hcπ5 : IsCompact (_root_.tsupport
      (α := (EuclideanSpace ℝ (Fin 5)) [⋀^Fin 5]→L[ℝ] ℝ) (hopfNovikovForm π).1) :=
    hcπ.of_isClosed_subset (_root_.isClosed_tsupport _) <| by
      rw [hopfNovikovForm_def, SmoothForm.coe_wedge, RoughForm.wedge_def]
      exact RoughForm.tsupport_wedgeWith_subset_left (ContinuousLinearMap.mul ℝ ℝ) π.1
        (SmoothForm.wedge (mextDerivₗ (𝓡∂ 5) 1 π) (mextDerivₗ (𝓡∂ 5) 1 π)).1
  rw [show (hopfNovikovForm (π + mextDerivₗ (𝓡∂ 5) 0 Θ)).1 =
      (mextDerivₗ (𝓡∂ 5) 4 ψ).1 + (hopfNovikovForm π).1 by
    rw [hopfNovikovForm_add_exact_eq_mextDerivₗ_wznFourForm π Θ, add_comm,
      SmoothForm.add_toRoughForm],
    integralTopForm_add o ((mextDerivₗ (𝓡∂ 5) 4 ψ).isSmoothForm.of_le (by simp))
      ((hopfNovikovForm π).isSmoothForm.of_le (by simp))
      (by rw [mextDerivₗ_apply]; exact RoughForm.isCompact_tsupport_mextDeriv hcψ) hcπ5,
    add_sub_cancel_right, mextDerivₗ_apply]
  exact integralTopForm_mextDeriv o (ψ.isSmoothForm.of_le (by simp)) hcψ

end

/-- On a closed oriented 5-manifold `M`, two smooth 1-forms differing by `dΘ` have identical
Hopf–Novikov integrals `H` (`main.tex:623`). -/
theorem integralTopForm_hopfNovikovForm_gauge_invariant_closed {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
    (o : Manifold.Orientation I M (Fin 5)) (π : SmoothForm I M ℝ 1)
    (Θ : SmoothForm I M ℝ 0) :
    integralTopForm o (hopfNovikovForm (π + mextDerivₗ I 0 Θ)).1 =
      integralTopForm o (hopfNovikovForm π).1 :=
  integralTopForm_hopfNovikovForm_gauge_invariant o π Θ
    (_root_.isClosed_tsupport _).isCompact (_root_.isClosed_tsupport _).isCompact

end BoundaryStokes

/-! ### 2. Contact phase-space volume and positivity (`[Footnote3]`, `main.tex:627-628`) -/

section ContactPhaseSpaceVolume

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I 2 N]

/-- On a 5-manifold, a contact 1-form `π` has nowhere-vanishing `hopfNovikovForm π`
(`[Footnote3]`, `main.tex:1138-1140`). -/
theorem hopfNovikovForm_ne_zero_of_isContactForm (hdim : Module.finrank ℝ E = 5)
    {π : SmoothForm I N ℝ 1} (hπ : π.IsContactForm) (x : N) :
    (hopfNovikovForm π).1 x ≠ 0 :=
  (phaseSpace_contact_iff_hopfNovikovForm_ne_zero hdim π).mp hπ x

omit [FiniteDimensional ℝ E] in
/-- `hopfNovikovForm π` equals the canonical contact volume 5-form `π ∧ (dπ)^2` as rough forms. -/
theorem hopfNovikovForm_toRoughForm_eq_contactVolume (π : SmoothForm I N ℝ 1) :
    (hopfNovikovForm π).1 = (SmoothForm.wedge π ((mextDerivₗ I 1 π).wedgePow 2)).1 := by
  rw [hopfNovikovForm_eq_wedge_wedgePow]

/-- On a 5-manifold with contact form `π`, `hopfNovikovForm π` is strictly positive on every
tangent basis positively oriented for `hπ.volumeOrientation`. -/
private theorem hopfNovikovForm_pos_on_volumeOrientation (hdim : Module.finrank ℝ E = 5)
    {π : SmoothForm I N ℝ 1} (hπ : π.IsContactForm) {x : N}
    (b : Module.Basis (Fin 5) ℝ (TangentSpace I x))
    (hb : b.orientation =
      Manifold.Orientation.orientationAt (hπ.volumeOrientation (by omega : Module.finrank ℝ E =
        2 * 2 + 1)) x) :
    0 < (hopfNovikovForm π).1 x b := by
  rw [hopfNovikovForm_toRoughForm_eq_contactVolume]
  exact (hπ.orientation_eq_orientationAt_volumeOrientation_iff (n := 2) (by omega) b).mp hb

/-- **Phase-space volume nonnegativity (`main.tex:627-628`)**: on a 5-manifold with contact form
`π`, `∫ hopfNovikovForm π ≥ 0` under any orientation coherent with `hπ.volumeOrientation`. -/
theorem integralTopForm_hopfNovikovForm_contact_nonneg (hdim : Module.finrank ℝ E = 5)
    {π : SmoothForm I N ℝ 1} (hπ : π.IsContactForm)
    (o : Manifold.Orientation I N (Fin 5))
    (ho : ∀ x : N, o.orientationAt x =
      (hπ.volumeOrientation (by omega : Module.finrank ℝ E = 2 * 2 + 1)).orientationAt x) :
    0 ≤ integralTopForm o (hopfNovikovForm π).1 :=
  integralTopForm_nonneg o fun x c hc ↦
    (hopfNovikovForm_pos_on_volumeOrientation hdim hπ c (hc.trans (ho x))).le

/-- **Contact phase-space volume positivity (`main.tex:627-628`)**: on a nonempty compact
5-manifold with contact form `π`, `∫ hopfNovikovForm π > 0` under `hπ.volumeOrientation`. -/
theorem integralTopForm_hopfNovikovForm_contact_pos [CompactSpace N] [Nonempty N]
    (hdim : Module.finrank ℝ E = 5) {π : SmoothForm I N ℝ 1} (hπ : π.IsContactForm)
    (o : Manifold.Orientation I N (Fin 5))
    (ho : ∀ x : N, o.orientationAt x =
      (hπ.volumeOrientation (by omega : Module.finrank ℝ E = 2 * 2 + 1)).orientationAt x) :
    0 < integralTopForm o (hopfNovikovForm π).1 := by
  let x₀ : N := Classical.arbitrary N
  let b : Module.Basis (Fin 5) ℝ E := Module.finBasisOfFinrankEq ℝ E hdim
  let b₀ : Module.Basis (Fin 5) ℝ (TangentSpace I x₀) :=
    b.adjustToOrientation (o.orientationAt x₀)
  have hb₀ : b₀.orientation = o.orientationAt x₀ :=
    b.orientation_adjustToOrientation (o.orientationAt x₀)
  exact integralTopForm_pos o ((hopfNovikovForm π).isSmoothForm.of_le bot_le)
    (_root_.isClosed_tsupport _).isCompact
    (fun x c hc ↦ (hopfNovikovForm_pos_on_volumeOrientation hdim hπ c (hc.trans (ho x))).le)
    ⟨x₀, b₀, hb₀, hopfNovikovForm_pos_on_volumeOrientation hdim hπ b₀ (hb₀.trans (ho x₀))⟩

end ContactPhaseSpaceVolume

/-! ### 3. Refutation of `(k / 4) H_+` in `\label{37}` (`main.tex:667`) -/

section WZNHamiltonFactor

/-- On a 5D cylinder `π5 = ∂Θ5 + proj^* p`, `(k / 2) * (π5 ∧ (dπ5)^2)_{01234}` equals
`(k / 4) * (∂_4 Θ5) * Ω_{μν} {}^*Ω^{μν}`, matching the `Θ`-coefficient in `wznActionDensity`. -/
theorem half_k_hopfNovikov5_cylinder_eq (Θ5 : (Fin 5 → ℝ) → ℝ) (hΘ5 : ContDiff ℝ ∞ Θ5)
    (p : (Fin 4 → ℝ) → Fin 4 → ℝ) (hp : ContDiff ℝ ∞ p)
    (π5 : (Fin 5 → ℝ) → Fin 5 → ℝ) (hπ5 : ContDiff ℝ ∞ π5)
    (hπ_cast : ∀ y (j : Fin 4),
      π5 y j.castSucc = partialDeriv j.castSucc Θ5 y + p (fun i ↦ y i.castSucc) j)
    (hπ_last : ∀ y, π5 y 4 = partialDeriv 4 Θ5 y) (k : ℝ) (y : Fin 5 → ℝ) :
    (k / 2 : ℝ) * (hopfNovikovForm (coordOneForm π5 hπ5)).1 y (fun i ↦ Pi.single i 1) =
      (k / 4 : ℝ) * partialDeriv 4 Θ5 y *
        dualContract (curl4 p (fun i ↦ y i.castSucc)) (curl4 p (fun i ↦ y i.castSucc)) := by
  rw [hopfNovikov5_cylinder_eq Θ5 hΘ5 p hp π5 hπ5 hπ_cast hπ_last y]
  ring

/-- The literal factor `(k / 4) H_+` in `\label{37}` (`main.tex:667`) produces `(k / 8)` on
`(∂_4 Θ5) * Ω_{μν} {}^*Ω^{μν}`, half the required WZN coefficient `(k / 4)`. -/
theorem quarter_k_hopfNovikov5_cylinder_eq (Θ5 : (Fin 5 → ℝ) → ℝ) (hΘ5 : ContDiff ℝ ∞ Θ5)
    (p : (Fin 4 → ℝ) → Fin 4 → ℝ) (hp : ContDiff ℝ ∞ p)
    (π5 : (Fin 5 → ℝ) → Fin 5 → ℝ) (hπ5 : ContDiff ℝ ∞ π5)
    (hπ_cast : ∀ y (j : Fin 4),
      π5 y j.castSucc = partialDeriv j.castSucc Θ5 y + p (fun i ↦ y i.castSucc) j)
    (hπ_last : ∀ y, π5 y 4 = partialDeriv 4 Θ5 y) (k : ℝ) (y : Fin 5 → ℝ) :
    (k / 4 : ℝ) * (hopfNovikovForm (coordOneForm π5 hπ5)).1 y (fun i ↦ Pi.single i 1) =
      (k / 8 : ℝ) * partialDeriv 4 Θ5 y *
        dualContract (curl4 p (fun i ↦ y i.castSucc)) (curl4 p (fun i ↦ y i.castSucc)) := by
  rw [hopfNovikov5_cylinder_eq Θ5 hΘ5 p hp π5 hπ5 hπ_cast hπ_last y]
  ring

/-- **Erratum 7 witness 3 (`main.tex:667`)**: with `k = 1`, `p = (-u₁, 0, -u₃, 0)`,
and `Θ5 y = y 4`, `(k / 2) * (π5 ∧ (dπ5)^2)_{01234} = 1` matches `wznActionDensity`, whereas the
literal `(k / 4)` factor gives `1 / 2 ≠ 1`. -/
theorem erratum_wzn_hamilton_quarter_factor :
    ∃ (Θ5 : (Fin 5 → ℝ) → ℝ) (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
      (π5 : (Fin 5 → ℝ) → Fin 5 → ℝ) (hπ5 : ContDiff ℝ ∞ π5),
      ContDiff ℝ ∞ Θ5 ∧ ContDiff ℝ ∞ p ∧
      (∀ y (j : Fin 4),
        π5 y j.castSucc = partialDeriv j.castSucc Θ5 y + p (fun i ↦ y i.castSucc) j) ∧
      (∀ y, π5 y 4 = partialDeriv 4 Θ5 y) ∧
      ((1 : ℝ) / 2) * (hopfNovikovForm (coordOneForm π5 hπ5)).1 0 (fun i ↦ Pi.single i 1) = 1 ∧
      ((1 : ℝ) / 4) * (hopfNovikovForm (coordOneForm π5 hπ5)).1 0 (fun i ↦ Pi.single i 1) =
        1 / 2 ∧
      ((1 : ℝ) / 4) * (hopfNovikovForm (coordOneForm π5 hπ5)).1 0 (fun i ↦ Pi.single i 1) ≠
        ((1 : ℝ) / 4) * partialDeriv 4 Θ5 0 * dualContract (curl4 p 0) (curl4 p 0) := by
  let Θ5 : (Fin 5 → ℝ) → ℝ := fun y ↦ y 4
  let p : (Fin 4 → ℝ) → Fin 4 → ℝ := fun u ↦ ![-u 1, 0, -u 3, 0]
  let π5 : (Fin 5 → ℝ) → Fin 5 → ℝ := fun y ↦ ![-y 1, 0, -y 3, 0, 1]
  have hΘ5 : ContDiff ℝ ∞ Θ5 := (contDiff_pi.mp contDiff_id) (4 : Fin 5)
  have hp : ContDiff ℝ ∞ p := contDiff_pi.mpr fun i ↦ by
    fin_cases i <;> first | exact contDiff_const | exact ((contDiff_pi.mp contDiff_id) _).neg
  have hπ5 : ContDiff ℝ ∞ π5 := contDiff_pi.mpr fun i ↦ by
    fin_cases i <;> first | exact contDiff_const | exact ((contDiff_pi.mp contDiff_id) _).neg
  have hpdΘ (a : Fin 5) (y : Fin 5 → ℝ) : partialDeriv a Θ5 y = if a = 4 then 1 else 0 := by
    dsimp only [Θ5]; split_ifs with h
    · subst h; exact partialDeriv_coord_self _ _
    · exact partialDeriv_coord_of_ne h y
  have hcast (y : Fin 5 → ℝ) (j : Fin 4) :
      π5 y j.castSucc = partialDeriv j.castSucc Θ5 y + p (fun i ↦ y i.castSucc) j := by
    rw [hpdΘ j.castSucc y, ite_eq_right_iff.mpr fun h ↦
      absurd (by exact h : j.castSucc = Fin.last 4) (Fin.castSucc_ne_last j), zero_add]
    fin_cases j <;> rfl
  have hlast (y : Fin 5 → ℝ) : π5 y 4 = partialDeriv 4 Θ5 y := by
    rw [hpdΘ 4 y, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; rfl
  have hdc : dualContract (curl4 p 0) (curl4 p 0) = 4 := by
    have hpd0 (i : Fin 4) : partialDeriv i (fun u ↦ p u 0) 0 = if i = 1 then -1 else 0 := by
      change partialDeriv i (fun u : Fin 4 → ℝ ↦ -u 1) 0 = _
      split_ifs with h
      · subst h; rw [partialDeriv_neg, partialDeriv_coord_self]
      · rw [partialDeriv_neg, partialDeriv_coord_of_ne h, neg_zero]
    have hpd2 (i : Fin 4) : partialDeriv i (fun u ↦ p u 2) 0 = if i = 3 then -1 else 0 := by
      change partialDeriv i (fun u : Fin 4 → ℝ ↦ -u 3) 0 = _
      split_ifs with h
      · subst h; rw [partialDeriv_neg, partialDeriv_coord_self]
      · rw [partialDeriv_neg, partialDeriv_coord_of_ne h, neg_zero]
    have hpd1 (i : Fin 4) : partialDeriv i (fun u ↦ p u 1) 0 = 0 := partialDeriv_const i 0 0
    have hpd3 (i : Fin 4) : partialDeriv i (fun u ↦ p u 3) 0 = 0 := partialDeriv_const i 0 0
    have h0132 : leviCivita4 0 1 3 2 = -1 := by rw [leviCivita4_swap23, leviCivita4_0123]
    have h1023 : leviCivita4 1 0 2 3 = -1 := by rw [leviCivita4_swap01, leviCivita4_0123]
    have h1032 : leviCivita4 1 0 3 2 = 1 := by rw [leviCivita4_swap01, h0132, neg_neg]
    have h2301 : leviCivita4 2 3 0 1 = 1 := by rw [leviCivita4_swap_pairs, leviCivita4_0123]
    have h2310 : leviCivita4 2 3 1 0 = -1 := by rw [leviCivita4_swap_pairs, h1023]
    have h3201 : leviCivita4 3 2 0 1 = -1 := by rw [leviCivita4_swap_pairs, h0132]
    have h3210 : leviCivita4 3 2 1 0 = 1 := by rw [leviCivita4_swap_pairs, h1032]
    rw [dualContract_apply, Fin.sum_univ_four]
    simp_rw [dualTensor_apply, Fin.sum_univ_four, curl4_apply, hpd0, hpd1, hpd2, hpd3]; norm_num
    rw [h0132, h1023, h1032, h2301, h2310, h3201, h3210]; norm_num
  have h1 := half_k_hopfNovikov5_cylinder_eq Θ5 hΘ5 p hp π5 hπ5 hcast hlast 1 0
  have h2 := quarter_k_hopfNovikov5_cylinder_eq Θ5 hΘ5 p hp π5 hπ5 hcast hlast 1 0
  rw [hpdΘ 4 0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    show (fun i : Fin 4 ↦ (0 : Fin 5 → ℝ) i.castSucc) = 0 from rfl, hdc] at h1 h2
  refine ⟨Θ5, p, π5, hπ5, hΘ5, hp, hcast, hlast, by linarith, by linarith, ?_⟩
  rw [h2, hpdΘ 4 0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hdc]; norm_num

end WZNHamiltonFactor

/-! ### 4. General even-dimensional exterior derivative (`main.tex:300-303`) -/

section EvenDimExteriorDerivative

private theorem mextDeriv_wedgePow_mextDerivₗ {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M] (p : SmoothForm I M ℝ 1) :
    ∀ n : ℕ, mextDeriv ((mextDerivₗ I 1 p).wedgePow n).1 = 0
  | 0 => by
    ext x v
    have h0 : ((mextDerivₗ I 1 p).wedgePow 0).1 =
        (SmoothForm.ofFunction (I := I) (M := M) (1 : C^∞⟮I, M; ℝ⟯)).1 := by
      ext y w
      rw [SmoothForm.wedgePow_apply, ContinuousAlternatingMap.wedgePow_zero_apply,
        SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
      rfl
    have hv : v = ![v 0] := funext fun j ↦ by fin_cases j; rfl
    rw [h0, hv, SmoothForm.coe_ofFunction, mextDeriv_ofFunction_apply,
      show ⇑(1 : C^∞⟮I, M; ℝ⟯) = fun _ ↦ (1 : ℝ) from rfl, mfderiv_const]; rfl
  | n + 1 => by
    ext x v
    rw [SmoothForm.wedgePow_succ, SmoothForm.coe_wedge, SmoothForm.mextDeriv_wedge_apply,
      mextDeriv_wedgePow_mextDerivₗ p n, RoughForm.wedge_zero_left,
      show mextDeriv (mextDerivₗ I 1 p).1 = 0 by
        rw [mextDerivₗ_apply, SmoothForm.mextDeriv_mextDeriv],
      RoughForm.wedge_zero_right]
    simp only [Pi.zero_apply, ContinuousAlternatingMap.coe_zero, smul_zero, add_zero]

private theorem wedge_twoForm_wedgePow {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (phi : SmoothForm I M ℝ 2) (n : ℕ) (x : M)
    (v : Fin (2 + (1 + 1) * n) → TangentSpace I x) :
    (SmoothForm.wedge phi (phi.wedgePow n)).1 x v =
      (phi.wedgePow (n + 1)).1 x (v ∘ Fin.cast (by omega)) := by
  rw [SmoothForm.wedge_comm, Even.neg_one_pow ⟨(1 + 1) * n, by ring⟩, one_smul,
    SmoothForm.wedgePow_succ]

private theorem mextDerivₗ_anomalousCurrentForm_succ {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M] (k : ℝ) (n : ℕ) (p : SmoothForm I M ℝ 1) :
    mextDerivₗ I (1 + 2 * n) (anomalousCurrentForm k (n + 1) p) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (by omega)
        ((k / (Nat.factorial (n + 1) : ℝ)) • (mextDerivₗ I 1 p).wedgePow (n + 1)) := by
  apply Subtype.ext; ext x v
  rw [SmoothForm.cast_apply, Submodule.coe_smul, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, anomalousCurrentForm_def]
  change (mextDerivₗ I (1 + 2 * n)
      ((k / (Nat.factorial (n + 1) : ℝ)) •
        SmoothForm.wedge p ((mextDerivₗ I 1 p).wedgePow n))).1 x v = _
  rw [SmoothForm.mextDerivₗ_smul, Submodule.coe_smul, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, mextDerivₗ_apply, SmoothForm.coe_wedge,
    SmoothForm.mextDeriv_wedge_apply, mextDeriv_wedgePow_mextDerivₗ p n,
    RoughForm.wedge_zero_right]
  simp only [Pi.zero_apply, ContinuousAlternatingMap.coe_zero, smul_zero, add_zero]
  congr 1
  rw [← mextDerivₗ_apply, ← SmoothForm.coe_wedge]
  change (SmoothForm.wedge (mextDerivₗ I 1 p) ((mextDerivₗ I 1 p).wedgePow n)).1 x
      (v ∘ Fin.cast _) = _
  rw [wedge_twoForm_wedgePow]; rfl

/-- **Even-dimensional exterior derivative (`main.tex:300-303`)**: for every `m ≥ 1`,
`d ((k / m!) p ∧ (dp)^{m - 1}) = (k / m!) (dp)^m` (up to the degree cast `1 + 2 * (m - 1) + 1 =
2 * m`). -/
theorem mextDerivₗ_anomalousCurrentForm {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] (k : ℝ) {m : ℕ} (hm : 1 ≤ m) (p : SmoothForm I M ℝ 1) :
    mextDerivₗ I (1 + 2 * (m - 1)) (anomalousCurrentForm k m p) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (by omega)
        ((k / (Nat.factorial m : ℝ)) • (mextDerivₗ I 1 p).wedgePow m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  exact mextDerivₗ_anomalousCurrentForm_succ k n p

/-- Pointwise evaluation form of `mextDerivₗ_anomalousCurrentForm` (`main.tex:300-303`). -/
theorem mextDerivₗ_anomalousCurrentForm_apply {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M] (k : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (p : SmoothForm I M ℝ 1) (x : M) (v : Fin (1 + 2 * (m - 1) + 1) → TangentSpace I x) :
    (mextDerivₗ I (1 + 2 * (m - 1)) (anomalousCurrentForm k m p)).1 x v =
      ((k / (Nat.factorial m : ℝ)) • (mextDerivₗ I 1 p).wedgePow m).1 x
        (v ∘ Fin.cast (by omega)) := by
  rw [mextDerivₗ_anomalousCurrentForm k hm p, SmoothForm.cast_apply]

end EvenDimExteriorDerivative

/-! ### 5. Four-dimensional Schouten trace identity (`main.tex:695-701`, `\la{392}`) -/

section SchoutenTrace

private theorem sum_mul_ite_eq (f : Fin 4 → ℝ) (ν : Fin 4) :
    (∑ x : Fin 4, f x * (if x = ν then (1 : ℝ) else 0)) = f ν := by
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem sum3_move_last_to_front (f : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, f a b c) =
      ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, f a b c := by
  have h1 (a : Fin 4) :
      (∑ b : Fin 4, ∑ c : Fin 4, f a b c) = ∑ c : Fin 4, ∑ b : Fin 4, f a b c :=
    Finset.sum_comm
  simp_rw [h1]
  exact Finset.sum_comm

private theorem sum4_move_first_to_last (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d) =
      ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ a : Fin 4, f a b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm

private theorem sum4_move_second_to_last (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d) =
      ∑ a : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4, f a b c d := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm

private theorem sum4_move_third_to_last (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, ∑ c : Fin 4, f a b c d :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private theorem eight_mul_sum_dualTensor_mul {Ω : Fin 4 → Fin 4 → ℝ}
    (hΩ : ∀ a b, Ω b a = -Ω a b) (lam ν : Fin 4) :
    8 * ∑ μ : Fin 4, dualTensor Ω lam μ * Ω μ ν +
      (if lam = ν then 2 * dualContract Ω Ω else 0) = 0 := by
  let X : Fin 4 → ℝ := fun z ↦ if z = ν then 1 else 0
  have hsum : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ μ : Fin 4,
      (leviCivita4 lam α β γ * X μ + leviCivita4 α β γ μ * X lam +
        leviCivita4 β γ μ lam * X α + leviCivita4 γ μ lam α * X β +
        leviCivita4 μ lam α β * X γ) * (Ω α β * Ω γ μ)) = 0 :=
    Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦
      Finset.sum_eq_zero fun γ _ ↦ Finset.sum_eq_zero fun μ _ ↦ by
        rw [leviCivita4_schouten X lam α β γ μ, zero_mul]
  have hrhs (z : Fin 4) : 2 * (dualTensor Ω lam z * Ω z ν) =
      ∑ a : Fin 4, ∑ b : Fin 4, leviCivita4 lam z a b * Ω a b * Ω z ν := by
    rw [dualTensor_apply, mul_assoc (1 / 2 : ℝ), ← mul_assoc (2 : ℝ),
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul]
    simp_rw [Finset.sum_mul]
  have ht1 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ μ : Fin 4,
      leviCivita4 lam α β γ * X μ * (Ω α β * Ω γ μ)) =
      2 * ∑ γ : Fin 4, dualTensor Ω lam γ * Ω γ ν := by
    have hre : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ μ : Fin 4,
        leviCivita4 lam α β γ * X μ * (Ω α β * Ω γ μ)) =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          ∑ μ : Fin 4, (leviCivita4 lam α β γ * (Ω α β * Ω γ μ)) * X μ :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hre]; dsimp only [X]; simp_rw [sum_mul_ite_eq _ ν]
    rw [sum3_move_last_to_front, Finset.mul_sum]; simp_rw [hrhs]
    refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun α _ ↦
      Finset.sum_congr rfl fun β _ ↦ ?_
    rw [leviCivita4_swap23 lam α γ β, leviCivita4_swap12 lam γ α β]; ring
  have ht2 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ μ : Fin 4,
      leviCivita4 α β γ μ * X lam * (Ω α β * Ω γ μ)) =
      if lam = ν then 2 * dualContract Ω Ω else 0 := by
    have hdc : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ μ : Fin 4,
        leviCivita4 α β γ μ * X lam * (Ω α β * Ω γ μ)) =
        X lam * (2 * dualContract Ω Ω) := by
      rw [sum4_move_first_to_last, sum4_move_first_to_last, dualContract_apply]
      simp_rw [dualTensor_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun μ _ ↦
        Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      rw [leviCivita4_swap_pairs γ μ α β]; ring
    rw [hdc]; dsimp only [X]; split_ifs <;> ring
  have ht3 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ μ : Fin 4,
      leviCivita4 β γ μ lam * X α * (Ω α β * Ω γ μ)) =
      2 * ∑ β : Fin 4, dualTensor Ω lam β * Ω β ν := by
    rw [sum4_move_first_to_last]
    have hre : (∑ β : Fin 4, ∑ γ : Fin 4, ∑ μ : Fin 4, ∑ α : Fin 4,
        leviCivita4 β γ μ lam * X α * (Ω α β * Ω γ μ)) =
        ∑ β : Fin 4, ∑ γ : Fin 4, ∑ μ : Fin 4,
          ∑ α : Fin 4, (leviCivita4 β γ μ lam * (Ω α β * Ω γ μ)) * X α :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hre]; dsimp only [X]; simp_rw [sum_mul_ite_eq _ ν]
    rw [Finset.mul_sum]; simp_rw [hrhs]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦
      Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [leviCivita4_cycle4 lam β γ μ, hΩ β ν]; ring
  have ht4 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ μ : Fin 4,
      leviCivita4 γ μ lam α * X β * (Ω α β * Ω γ μ)) =
      2 * ∑ α : Fin 4, dualTensor Ω lam α * Ω α ν := by
    rw [sum4_move_second_to_last]
    have hre : (∑ α : Fin 4, ∑ γ : Fin 4, ∑ μ : Fin 4, ∑ β : Fin 4,
        leviCivita4 γ μ lam α * X β * (Ω α β * Ω γ μ)) =
        ∑ α : Fin 4, ∑ γ : Fin 4, ∑ μ : Fin 4,
          ∑ β : Fin 4, (leviCivita4 γ μ lam α * (Ω α β * Ω γ μ)) * X β :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hre]; dsimp only [X]; simp_rw [sum_mul_ite_eq _ ν]
    rw [Finset.mul_sum]; simp_rw [hrhs]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun γ _ ↦
      Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [leviCivita4_swap_pairs lam α γ μ]; ring
  have ht5 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ μ : Fin 4,
      leviCivita4 μ lam α β * X γ * (Ω α β * Ω γ μ)) =
      2 * ∑ μ : Fin 4, dualTensor Ω lam μ * Ω μ ν := by
    rw [sum4_move_third_to_last]
    have hre : (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ γ : Fin 4,
        leviCivita4 μ lam α β * X γ * (Ω α β * Ω γ μ)) =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4,
          ∑ γ : Fin 4, (leviCivita4 μ lam α β * (Ω α β * Ω γ μ)) * X γ :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hre]; dsimp only [X]; simp_rw [sum_mul_ite_eq _ ν]
    rw [sum3_move_last_to_front, Finset.mul_sum]; simp_rw [hrhs]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun α _ ↦
      Finset.sum_congr rfl fun β _ ↦ ?_
    rw [leviCivita4_swap01 lam μ α β, hΩ ν μ]; ring
  simp_rw [add_mul, Finset.sum_add_distrib] at hsum
  rw [ht1, ht2, ht3, ht4, ht5] at hsum
  linarith

/-- Off-diagonal vanishing of `∑ μ, dualTensor Ω lam μ * Ω μ ν` for any antisymmetric `Ω`
(`main.tex:700-701`). -/
theorem dualTensor_mul_antisymm_eq_off_diag {Ω : Fin 4 → Fin 4 → ℝ}
    (hΩ : ∀ a b, Ω b a = -Ω a b) {lam ν : Fin 4} (hne : lam ≠ ν) :
    ∑ μ : Fin 4, dualTensor Ω lam μ * Ω μ ν = 0 := by
  have h := eight_mul_sum_dualTensor_mul hΩ lam ν
  rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hne] at h; linarith

/-- **4D Schouten trace identity (`main.tex:700-701`)**: for any antisymmetric `Ω`,
`4 * ∑ μ, {}^*Ω^{λμ} Ω_{μν} = -δ^λ_ν Ω_{αβ} {}^*Ω^{αβ}`. -/
theorem four_mul_sum_dualTensor_mul {Ω : Fin 4 → Fin 4 → ℝ}
    (hΩ : ∀ a b, Ω b a = -Ω a b) (lam ν : Fin 4) :
    4 * ∑ μ : Fin 4, dualTensor Ω lam μ * Ω μ ν =
      if lam = ν then -dualContract Ω Ω else 0 := by
  have h := eight_mul_sum_dualTensor_mul hΩ lam ν
  by_cases heq : lam = ν
  · subst heq; simp only [↓reduceIte] at h ⊢; linarith
  · simp only [heq, ↓reduceIte] at h ⊢; linarith

/-- Trace identity `∑ α μ, {}^*Ω^{αμ} Ω_{μα} = -Ω ⋅ {}^*Ω`. -/
theorem sum_trace_dualTensor_mul {Ω : Fin 4 → Fin 4 → ℝ} (hΩ : ∀ a b, Ω b a = -Ω a b) :
    (∑ α : Fin 4, ∑ μ : Fin 4, dualTensor Ω α μ * Ω μ α) = -dualContract Ω Ω := by
  have h : 4 * ∑ α : Fin 4, ∑ μ : Fin 4, dualTensor Ω α μ * Ω μ α = 4 * (-dualContract Ω Ω) := by
    rw [Finset.mul_sum]; simp_rw [four_mul_sum_dualTensor_mul hΩ]
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

/-- Trace form of `main.tex:701`:
`4 * ∑ μ, {}^*Ω^{λμ} Ω_{μν} = δ^λ_ν ∑ α μ, {}^*Ω^{αμ} Ω_{μα}`. -/
theorem four_mul_sum_dualTensor_mul_eq_trace {Ω : Fin 4 → Fin 4 → ℝ}
    (hΩ : ∀ a b, Ω b a = -Ω a b) (lam ν : Fin 4) :
    4 * ∑ μ : Fin 4, dualTensor Ω lam μ * Ω μ ν =
      if lam = ν then ∑ α : Fin 4, ∑ μ : Fin 4, dualTensor Ω α μ * Ω μ α else 0 := by
  rw [four_mul_sum_dualTensor_mul hΩ, sum_trace_dualTensor_mul hΩ]

/-- First-index contraction `∑ μ, {}^*Ω^{μλ} Ω_{μν} = (1 / 4) δ^λ_ν (Ω ⋅ {}^*Ω)`. -/
theorem sum_dualTensor_swap_mul {Ω : Fin 4 → Fin 4 → ℝ}
    (hΩ : ∀ a b, Ω b a = -Ω a b) (lam ν : Fin 4) :
    ∑ μ : Fin 4, dualTensor Ω μ lam * Ω μ ν =
      if lam = ν then (1 / 4 : ℝ) * dualContract Ω Ω else 0 := by
  have h : ∑ μ : Fin 4, dualTensor Ω μ lam * Ω μ ν =
      -∑ μ : Fin 4, dualTensor Ω lam μ * Ω μ ν := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ by rw [dualTensor_antisymm]; ring
  have h4 := four_mul_sum_dualTensor_mul hΩ lam ν
  by_cases heq : lam = ν
  · subst heq; simp only [↓reduceIte] at h4 ⊢; linarith
  · simp only [heq, ↓reduceIte] at h4 ⊢; linarith

/-- **Erratum 8 (`main.tex:701`)**: in `4 (^*Ω^{λμ} Ω_{μν}) = δ^λ_ν (^*Ω^{λμ} Ω_{μλ})`,
if `λ` on the RHS is held fixed rather than traced over `λ`, the identity fails (`-4 ≠ -1`). -/
theorem erratum_schouten_index_collision :
    ∃ Ω : Fin 4 → Fin 4 → ℝ, (∀ a b, Ω b a = -Ω a b) ∧
      4 * ∑ μ : Fin 4, dualTensor Ω 0 μ * Ω μ 0 = -4 ∧
      ∑ μ : Fin 4, dualTensor Ω 0 μ * Ω μ 0 = -1 ∧
      4 * ∑ μ : Fin 4, dualTensor Ω 0 μ * Ω μ 0 ≠
        ∑ μ : Fin 4, dualTensor Ω 0 μ * Ω μ 0 := by
  let Ω : Fin 4 → Fin 4 → ℝ := fun a b ↦
    if (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3) then 1
    else if (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 2) then -1 else 0
  have hΩ : ∀ a b, Ω b a = -Ω a b := fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [Ω]
  have hdt : dualTensor Ω 0 1 = 1 := by
    rw [dualTensor_apply, Fin.sum_univ_four]; simp_rw [Fin.sum_univ_four]
    have h0132 : leviCivita4 0 1 3 2 = -1 := by rw [leviCivita4_swap23, leviCivita4_0123]
    simp only [Ω, leviCivita4_eq_zero_02, leviCivita4_eq_zero_03, leviCivita4_eq_zero_12,
      leviCivita4_eq_zero_13, leviCivita4_eq_zero_23, leviCivita4_0123, h0132]
    norm_num
  have hsum : ∑ μ : Fin 4, dualTensor Ω 0 μ * Ω μ 0 = -1 := by
    rw [Fin.sum_univ_four, dualTensor_diag, hdt]
    have h02 : Ω 2 0 = 0 := by norm_num [Ω]
    have h03 : Ω 3 0 = 0 := by norm_num [Ω]
    have h10 : Ω 1 0 = -1 := by norm_num [Ω]
    rw [h02, h03, h10]; ring
  exact ⟨Ω, hΩ, by rw [hsum]; norm_num, hsum, by rw [hsum]; norm_num⟩

end SchoutenTrace

/-! ### 6. `Θ`-cancellation in Carter's canonical equation (`main.tex:691-704`) -/

section ThetaCancellation

/-- Contraction of the deformed WZN flow field `𝒥` against any antisymmetric `Ω`
(`main.tex:694-702`): `𝒥^μ Ω_{μν} = n^μ Ω_{μν} + (k / 4) (Ω ⋅ {}^*Ω) ∂_ν Θ`. -/
theorem flowFieldWZN_contract_vorticity (n : (Fin 4 → ℝ) → Fin 4 → ℝ)
    {Ω : Fin 4 → Fin 4 → ℝ} (hΩ : ∀ a b, Ω b a = -Ω a b) (Θ : (Fin 4 → ℝ) → ℝ)
    (k : ℝ) (x : Fin 4 → ℝ) (ν : Fin 4) :
    ∑ μ : Fin 4, flowFieldWZN n (fun _ ↦ Ω) Θ k x μ * Ω μ ν =
      ∑ μ : Fin 4, n x μ * Ω μ ν + (k / 4 : ℝ) * dualContract Ω Ω * partialDeriv ν Θ x := by
  simp_rw [flowFieldWZN_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hlin : (∑ α : Fin 4, ∑ μ : Fin 4, k * (dualTensor Ω μ α * partialDeriv α Θ x) * Ω μ ν) =
      k * ∑ α : Fin 4, (∑ μ : Fin 4, dualTensor Ω μ α * Ω μ ν) * partialDeriv α Θ x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ ↦ by ring
  rw [hlin]
  simp_rw [sum_dualTensor_swap_mul hΩ, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [↓reduceIte]
  ring

/-- Divergence preservation `div4 (flowFieldWZN n Ω Θ k) x = div4 n x` for charged vorticity
`Ω = vorticityTensor p (curl4 A)` (`main.tex:692`). -/
theorem div4_flowFieldWZN_vorticityTensor_eq_div4 {n p A : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {Θ : (Fin 4 → ℝ) → ℝ} (k : ℝ) {x : Fin 4 → ℝ} (hn : DifferentiableAt ℝ n x)
    (hp : ContDiffAt ℝ 2 p x) (hA : ContDiffAt ℝ 2 A x) (hΘ : ContDiffAt ℝ 2 Θ x) :
    div4 (flowFieldWZN n (vorticityTensor p (curl4 A)) Θ k) x = div4 n x := by
  have hev : flowFieldWZN n (vorticityTensor p (curl4 A)) Θ k =ᶠ[nhds x]
      flowFieldWZN n (curl4 (fun y ρ ↦ p y ρ + A y ρ)) Θ k := by
    have hpd := (hp.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    have hAd := (hA.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    filter_upwards [hpd, hAd] with y hyp hyA
    ext μ
    simp only [flowFieldWZN_apply]
    have hΩ : vorticityTensor p (curl4 A) y = curl4 (fun z ρ ↦ p z ρ + A z ρ) y :=
      funext fun a ↦ funext fun b ↦ vorticityTensor_canonical hyp hyA a b
    rw [hΩ]
  rw [div4_def, divergence_congr_eventuallyEq hev, ← div4_def]
  exact div4_flowFieldWZN_eq_div4 k hn (hp.add hA) hΘ

/-- **Chiral phase cancellation (`main.tex:694-704`)**: under `div4 n = -(k / 4) Ω ⋅ {}^*Ω` and
`div4 𝒥 = div4 n`, all `∂Θ` terms cancel identically between `𝒥^μ Ω_{μν}` and the rocket term
`(p_ν + ∂_ν Θ) div4 𝒥`. -/
theorem carter_wzn_theta_cancellation {n p π : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {Ω : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {Θ : (Fin 4 → ℝ) → ℝ} {k : ℝ} {x : Fin 4 → ℝ}
    (hΩ : ∀ a b, Ω x b a = -Ω x a b)
    (hdivn : div4 n x = -(k / 4 : ℝ) * dualContract (Ω x) (Ω x))
    (hdivJ : div4 (flowFieldWZN n Ω Θ k) x = div4 n x)
    (hπ : ∀ ν, π x ν = p x ν + partialDeriv ν Θ x) (ν : Fin 4) :
    ∑ μ : Fin 4, flowFieldWZN n Ω Θ k x μ * Ω x μ ν + π x ν * div4 (flowFieldWZN n Ω Θ k) x =
      ∑ μ : Fin 4, n x μ * Ω x μ ν + p x ν * div4 n x := by
  have hc := flowFieldWZN_contract_vorticity n hΩ Θ k x ν
  simp only [flowFieldWZN_apply] at hc ⊢
  rw [hc, hdivJ, hπ ν, hdivn]
  ring

end ThetaCancellation

/-! ### 7. Full WZN equations of motion `\la{46}`, `\la{47}`, and variational principle -/

section WZNEquationsOfMotion

private lemma contDiffAt_proj_comp {m : WithTop ℕ∞} {v : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {x : Fin 4 → ℝ} (hv : ContDiffAt ℝ m v x) (μ : Fin 4) :
    ContDiffAt ℝ m (fun y ↦ v y μ) x :=
  contDiffAt_pi.mp hv μ

private lemma contDiffAt_partialDeriv_order {m : ℕ} {f : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f x) (μ : Fin 4) :
    ContDiffAt ℝ m (partialDeriv μ f) x := by
  have hfn : partialDeriv μ f = fun y ↦ fderiv ℝ f y (Pi.single μ (1 : ℝ)) :=
    funext fun y ↦ partialDeriv_apply μ f y
  rw [hfn]
  exact ((hf.fderiv_right (m := (m : ℕ∞)) (by norm_cast)).clm_apply contDiffAt_const)

private lemma contDiffAt_particleDensity_two {nVec : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hn : ContDiffAt ℝ 2 nVec x) (htime : IsTimelikeCurrent (nVec x)) :
    ContDiffAt ℝ 2 (fun y ↦ particleDensity (nVec y)) x := by
  simp_rw [particleDensity_apply, minkowskiDot_def]
  have hsum : ContDiffAt ℝ 2
      (fun y ↦ -∑ μ : Fin 4, minkowskiSign μ * (nVec y μ * nVec y μ)) x :=
    (ContDiffAt.sum fun μ _ ↦ contDiffAt_const.mul
      ((contDiffAt_proj_comp hn μ).mul (contDiffAt_proj_comp hn μ))).neg
  exact hsum.sqrt
    (by simpa only [minkowskiDot_def] using ((isTimelikeCurrent_iff _).mp htime).ne')

private lemma contDiffAt_isoEnthalpy_two {eps : ℝ → ℝ → ℝ} {r₀ s₀ : ℝ}
    (heps : ContDiffAt ℝ 3 (Function.uncurry eps) (r₀, s₀)) :
    ContDiffAt ℝ 2 (Function.uncurry (isoEnthalpy eps)) (r₀, s₀) := by
  have hcongr : Function.uncurry (isoEnthalpy eps) =ᶠ[nhds (r₀, s₀)]
      fun q ↦ fderiv ℝ (Function.uncurry eps) q (1, 0) :=
    (heps.eventually (by norm_num)).mono fun q hq ↦ by
      have hl : HasDerivAt (fun r : ℝ ↦ (r, q.2)) (1, 0) q.1 :=
        (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)
      rw [Function.uncurry_apply_pair, isoEnthalpy_apply]
      exact ((hq.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.1 hl).deriv
  have hd : ContDiffAt ℝ 2 (fun q ↦ fderiv ℝ (Function.uncurry eps) q (1, 0)) (r₀, s₀) :=
    (heps.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  exact hd.congr_of_eventuallyEq hcongr

private lemma continuous_isoTemperature {eps : ℝ → ℝ → ℝ}
    (heps : ContDiff ℝ 2 (Function.uncurry eps)) :
    Continuous (Function.uncurry (isoTemperature eps)) := by
  have hcongr : Function.uncurry (isoTemperature eps) =
      fun q ↦ fderiv ℝ (Function.uncurry eps) q (0, 1) := by
    ext ⟨r, s⟩
    have hl : HasDerivAt (fun t : ℝ ↦ (r, t)) (0, 1) s :=
      (hasDerivAt_const s r).prodMk (hasDerivAt_id' s)
    rw [Function.uncurry_apply_pair, isoTemperature_apply]
    exact (((heps.differentiable (by norm_num)) (r, s)).hasFDerivAt.comp_hasDerivAt s hl).deriv
  rw [hcongr]
  exact (heps.continuous_fderiv (by norm_num)).clm_apply continuous_const

private lemma contDiffAt_isoMomentum_two {eps : ℝ → ℝ → ℝ}
    {nVec : (Fin 4 → ℝ) → Fin 4 → ℝ} {S : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (heps : ContDiffAt ℝ 3 (Function.uncurry eps) (particleDensity (nVec x), S x))
    (hn : ContDiffAt ℝ 2 nVec x) (hS : ContDiffAt ℝ 2 S x)
    (htime : IsTimelikeCurrent (nVec x)) :
    ContDiffAt ℝ 2 (fun y ↦ isoMomentum eps (S y) (nVec y)) x := by
  have hr := contDiffAt_particleDensity_two hn htime
  have hw : ContDiffAt ℝ 2 (fun y ↦ isoEnthalpy eps (particleDensity (nVec y)) (S y)) x := by
    change ContDiffAt ℝ 2
      (Function.uncurry (isoEnthalpy eps) ∘ fun y ↦ (particleDensity (nVec y), S y)) x
    exact (contDiffAt_isoEnthalpy_two heps).comp x (hr.prodMk hS)
  refine contDiffAt_pi.mpr fun μ ↦ ?_
  simp_rw [isoMomentum_apply, lowerIndex_apply, fourVelocity_apply, div_eq_mul_inv]
  exact hw.mul (contDiffAt_const.mul
    ((contDiffAt_proj_comp hn μ).mul (hr.inv (particleDensity_ne_zero htime))))

private lemma contDiffAt_curl4_one {p : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hp : ContDiffAt ℝ 2 p x) (μ ν : Fin 4) :
    ContDiffAt ℝ 1 (fun y ↦ curl4 p y μ ν) x := by
  simp_rw [curl4_apply]
  exact (contDiffAt_partialDeriv_order (m := 1) (contDiffAt_proj_comp hp ν) μ).sub
    (contDiffAt_partialDeriv_order (m := 1) (contDiffAt_proj_comp hp μ) ν)

private lemma contDiff_flowFieldWZN_one {n p : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {Θ : (Fin 4 → ℝ) → ℝ} (k : ℝ) (hn : ContDiff ℝ 1 n) (hp : ContDiff ℝ 2 p)
    (hΘ : ContDiff ℝ 2 Θ) :
    ContDiff ℝ 1 (flowFieldWZN n (curl4 p) Θ k) := by
  rw [contDiff_iff_contDiffAt]; intro x
  refine contDiffAt_pi.mpr fun μ ↦ ?_
  simp_rw [flowFieldWZN_apply, dualTensor_apply]
  refine (contDiffAt_proj_comp hn.contDiffAt μ).add (contDiffAt_const.mul
    (ContDiffAt.sum fun ν _ ↦ (contDiffAt_const.mul (ContDiffAt.sum fun l _ ↦
      ContDiffAt.sum fun s _ ↦ contDiffAt_const.mul
        (contDiffAt_curl4_one hp.contDiffAt l s))).mul
      (contDiffAt_partialDeriv_order (m := 1) hΘ.contDiffAt ν)))

private lemma div4_noetherCurrent_add_grad {n p A : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {Θ : (Fin 4 → ℝ) → ℝ} (k : ℝ) {x : Fin 4 → ℝ} (hn : DifferentiableAt ℝ n x)
    (hp : ContDiffAt ℝ 2 p x) (hA : ContDiffAt ℝ 2 A x) (hΘ : ContDiffAt ℝ 2 Θ x) :
    div4 (noetherCurrent n (fun y μ ↦ p y μ + A y μ + partialDeriv μ Θ y) k) x = div4 n x +
      (k / 4 : ℝ) *
        dualContract (vorticityTensor p (curl4 A) x) (vorticityTensor p (curl4 A) x) := by
  let q : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y μ ↦ p y μ + A y μ
  let G : (Fin 4 → ℝ) → Fin 4 → ℝ :=
    fun y μ ↦ (k / 2 : ℝ) * ∑ ν : Fin 4, partialDeriv ν Θ y * dualTensor (curl4 q y) μ ν
  have hq : ContDiffAt ℝ 2 q x := hp.add hA
  have hqd := (hq.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hΘd := hΘ.eventually (by norm_num)
  have hev : noetherCurrent n (fun y μ ↦ p y μ + A y μ + partialDeriv μ Θ y) k =ᶠ[nhds x]
      fun y μ ↦ noetherCurrent n q k y μ + G y μ := by
    filter_upwards [hqd, hΘd] with y hyq hyΘ
    ext μ
    exact noetherCurrent_gauge_shift n k hyq hyΘ μ
  have hI : DifferentiableAt ℝ (noetherCurrent n q k) x := by
    simp_rw [noetherCurrent_def, helicityCurrent_apply]
    rw [differentiableAt_pi]
    intro μ; refine (differentiableAt_pi.mp hn μ).add ((DifferentiableAt.fun_sum fun ν _ ↦
      DifferentiableAt.fun_sum fun l _ ↦ DifferentiableAt.fun_sum fun s _ ↦
      (((contDiffAt_proj_comp hq ν).differentiableAt (by norm_num)).fun_mul
        (differentiableAt_partialDeriv (contDiffAt_proj_comp hq s) l)).const_mul _).const_mul _)
  have hG : DifferentiableAt ℝ G x := by
    rw [differentiableAt_pi]
    intro μ; refine (DifferentiableAt.fun_sum fun ν _ ↦
      (differentiableAt_partialDeriv hΘ ν).fun_mul ?_).const_mul _
    simp_rw [dualTensor_apply, curl4_apply]
    exact (DifferentiableAt.fun_sum fun l _ ↦ DifferentiableAt.fun_sum fun s _ ↦
      ((differentiableAt_partialDeriv (contDiffAt_proj_comp hq s) l).sub
        (differentiableAt_partialDeriv (contDiffAt_proj_comp hq l) s)).const_mul _).const_mul _
  rw [div4_def, divergence_congr_eventuallyEq hev,
    show (fun y μ ↦ noetherCurrent n q k y μ + G y μ) = fun y ↦ noetherCurrent n q k y + G y
      from rfl,
    divergence_add hI hG, ← div4_def, ← div4_def,
    div4_gauge_shift_eq_zero_at k hq hΘ, add_zero, div4_noetherCurrent_eq k hn hq]
  have hΩ : curl4 q x = vorticityTensor p (curl4 A) x := funext fun μ ↦ funext fun ν ↦
    (vorticityTensor_canonical (hp.differentiableAt (by norm_num))
      (hA.differentiableAt (by norm_num)) μ ν).symm
  rw [hΩ]

/-- **WZN Euler & stress-energy equations from Carter's equation** (`\la{46}`, `\la{47}`,
`main.tex:687-717`): under `div4 (noetherCurrent n π k) = 0`, `𝒥 = flowFieldWZN n Ω Θ k`, and
Carter's canonical equation with covariant momentum `π - A = p + ∂Θ`, all `Θ` terms cancel to give
`\eq{C}`, `\la{46}`, and `\la{47}`. -/
theorem wzn_euler_of_carter {eps : ℝ → ℝ → ℝ}
    {nVec A J : (Fin 4 → ℝ) → Fin 4 → ℝ} {S Θ : (Fin 4 → ℝ) → ℝ} (k : ℝ) {x : Fin 4 → ℝ}
    (heps : ContDiffAt ℝ 3 (Function.uncurry eps) (particleDensity (nVec x), S x))
    (hn : ContDiffAt ℝ 2 nVec x) (hS : ContDiffAt ℝ 2 S x) (hA : ContDiffAt ℝ 2 A x)
    (hΘ : ContDiffAt ℝ 2 Θ x) (htime : IsTimelikeCurrent (nVec x))
    (hnoether :
      div4 (noetherCurrent nVec (fun y μ ↦
        isoMomentum eps (S y) (nVec y) μ + A y μ + partialDeriv μ Θ y) k) x = 0)
    (hJ : ∀ y μ,
      J y μ = flowFieldWZN nVec (vorticityTensor (fun z ↦ isoMomentum eps (S z) (nVec z))
        (curl4 A)) Θ k y μ)
    (hcarter : ∀ ν : Fin 4,
      let p := fun y ↦ isoMomentum eps (S y) (nVec y)
      let π := fun y μ ↦ p y μ + A y μ + partialDeriv μ Θ y
      let πS := isoTemperature eps (particleDensity (nVec x)) (S x)
      ∑ μ : Fin 4, J x μ * curl4 π x μ ν + (π x ν - A x ν) * div4 J x =
        πS * partialDeriv ν S x) :
    let p := fun y ↦ isoMomentum eps (S y) (nVec y)
    let P := fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)
    let πS := isoTemperature eps (particleDensity (nVec x)) (S x)
    let Ω := vorticityTensor p (curl4 A)
    (div4 nVec x = -(k / 4 : ℝ) * dualContract (Ω x) (Ω x)) ∧
    (∀ ν : Fin 4, ∑ μ : Fin 4, nVec x μ * Ω x μ ν + p x ν * div4 nVec x =
      πS * partialDeriv ν S x) ∧
    (∀ ν : Fin 4, tensorDiv4 (stressTensor nVec p P) x ν =
      ∑ lam : Fin 4, curl4 A x ν lam * nVec x lam) := by
  intro p P πS Ω
  have hnd : DifferentiableAt ℝ nVec x := hn.differentiableAt (by norm_num)
  have hSd : DifferentiableAt ℝ S x := hS.differentiableAt (by norm_num)
  have hp2 : ContDiffAt ℝ 2 p x := contDiffAt_isoMomentum_two heps hn hS htime
  have hpd : DifferentiableAt ℝ p x := hp2.differentiableAt (by norm_num)
  have hAd : DifferentiableAt ℝ A x := hA.differentiableAt (by norm_num)
  have hnoet :=
    div4_noetherCurrent_add_grad (n := nVec) (p := p) (A := A) (Θ := Θ) k hnd hp2 hA hΘ
  rw [hnoether] at hnoet
  have hdivn : div4 nVec x = -(k / 4 : ℝ) * dualContract (Ω x) (Ω x) := by linarith
  have hJeq : J = flowFieldWZN nVec Ω Θ k := funext fun y ↦ funext fun μ ↦ hJ y μ
  have hΩ_skew : ∀ a b, Ω x b a = -Ω x a b := fun a b ↦ by
    simp only [Ω, vorticityTensor_apply, curl4_apply]; ring
  have heuler : ∀ ν : Fin 4,
      ∑ μ : Fin 4, nVec x μ * Ω x μ ν + p x ν * div4 nVec x = πS * partialDeriv ν S x := by
    intro ν
    have hc : ∑ μ : Fin 4, J x μ *
        curl4 (fun y α ↦ p y α + A y α + partialDeriv α Θ y) x μ ν +
        (p x ν + A x ν + partialDeriv ν Θ x - A x ν) * div4 J x =
        πS * partialDeriv ν S x := hcarter ν
    have hcurlπ : ∀ μ, curl4 (fun y α ↦ p y α + A y α + partialDeriv α Θ y) x μ ν = Ω x μ ν := by
      intro μ
      change curl4 (fun y α ↦ (p + A) y α + partialDeriv α Θ y) x μ ν = Ω x μ ν
      rw [curl4_add_partialDeriv (hpd.add hAd) hΘ μ ν]
      exact (vorticityTensor_canonical hpd hAd μ ν).symm
    simp_rw [hcurlπ] at hc
    rw [hJeq] at hc
    have hcancel := carter_wzn_theta_cancellation
      (p := p) (π := fun y a ↦ p y a + A y a + partialDeriv a Θ y - A y a)
      hΩ_skew hdivn (div4_flowFieldWZN_vorticityTensor_eq_div4 k hnd hp2 hA hΘ)
      (fun a ↦ by ring) ν
    rw [hcancel] at hc
    exact hc
  refine ⟨hdivn, heuler, fun ν ↦ ?_⟩
  exact (thermo_euler_equiv_stress_divergence (heps.of_le (by norm_num)) hnd hSd htime
    (fun μ lam ↦ curl4_antisymm A x lam μ)).mp (heuler ν)

/-- Neutral specialization (`A = 0`) of `wzn_euler_of_carter` (`\la{46}`, `\la{47}` at
`A = 0`). -/
theorem wzn_euler_of_carter_zeroA {eps : ℝ → ℝ → ℝ}
    {nVec J : (Fin 4 → ℝ) → Fin 4 → ℝ} {S Θ : (Fin 4 → ℝ) → ℝ} (k : ℝ) {x : Fin 4 → ℝ}
    (heps : ContDiffAt ℝ 3 (Function.uncurry eps) (particleDensity (nVec x), S x))
    (hn : ContDiffAt ℝ 2 nVec x) (hS : ContDiffAt ℝ 2 S x) (hΘ : ContDiffAt ℝ 2 Θ x)
    (htime : IsTimelikeCurrent (nVec x))
    (hnoether :
      div4 (noetherCurrent nVec (fun y μ ↦
        isoMomentum eps (S y) (nVec y) μ + partialDeriv μ Θ y) k) x = 0)
    (hJ : ∀ y μ,
      J y μ = flowFieldWZN nVec (curl4 (fun z ↦ isoMomentum eps (S z) (nVec z))) Θ k y μ)
    (hcarter : ∀ ν : Fin 4,
      let p := fun y ↦ isoMomentum eps (S y) (nVec y)
      let π := fun y μ ↦ p y μ + partialDeriv μ Θ y
      let πS := isoTemperature eps (particleDensity (nVec x)) (S x)
      ∑ μ : Fin 4, J x μ * curl4 π x μ ν + π x ν * div4 J x = πS * partialDeriv ν S x) :
    let p := fun y ↦ isoMomentum eps (S y) (nVec y)
    let P := fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)
    let πS := isoTemperature eps (particleDensity (nVec x)) (S x)
    (div4 nVec x = -(k / 4 : ℝ) * dualContract (curl4 p x) (curl4 p x)) ∧
    (∀ ν : Fin 4, ∑ μ : Fin 4, nVec x μ * curl4 p x μ ν + p x ν * div4 nVec x =
      πS * partialDeriv ν S x) ∧
    (∀ ν : Fin 4, tensorDiv4 (stressTensor nVec p P) x ν = 0) := by
  have hvort0 : vorticityTensor (fun z ↦ isoMomentum eps (S z) (nVec z)) (curl4 0) =
      curl4 (fun z ↦ isoMomentum eps (S z) (nVec z)) := by
    ext y μ ν
    simp only [vorticityTensor_apply, curl4_apply, Pi.zero_apply, partialDeriv_const, sub_self,
      add_zero]
  have hres := wzn_euler_of_carter (A := 0) k heps hn hS contDiffAt_const hΘ htime
    (by simpa only [Pi.zero_apply, add_zero] using hnoether)
    (by simpa only [hvort0] using hJ)
    (fun ν ↦ by simpa only [Pi.zero_apply, add_zero, sub_zero] using hcarter ν)
  dsimp only at hres
  rw [hvort0] at hres
  refine ⟨hres.1, hres.2.1, fun ν ↦ ?_⟩
  simpa only [curl4_apply, Pi.zero_apply, partialDeriv_const, sub_self, zero_mul,
    Finset.sum_const_zero] using hres.2.2 ν

/-- **Converse to `wzn_euler_of_carter`**: `\eq{C}`, `\la{47}`, and `𝒥 = flowFieldWZN` imply
Noether conservation `div4 I = 0`, `\la{46}`, and Carter's canonical equation. -/
theorem carter_of_wzn_euler {eps : ℝ → ℝ → ℝ}
    {nVec A J : (Fin 4 → ℝ) → Fin 4 → ℝ} {S Θ : (Fin 4 → ℝ) → ℝ} (k : ℝ) {x : Fin 4 → ℝ}
    (heps : ContDiffAt ℝ 3 (Function.uncurry eps) (particleDensity (nVec x), S x))
    (hn : ContDiffAt ℝ 2 nVec x) (hS : ContDiffAt ℝ 2 S x) (hA : ContDiffAt ℝ 2 A x)
    (hΘ : ContDiffAt ℝ 2 Θ x) (htime : IsTimelikeCurrent (nVec x))
    (hJ : ∀ y μ,
      J y μ = flowFieldWZN nVec (vorticityTensor (fun z ↦ isoMomentum eps (S z) (nVec z))
        (curl4 A)) Θ k y μ)
    (hdivn :
      let p := fun y ↦ isoMomentum eps (S y) (nVec y)
      let Ω := vorticityTensor p (curl4 A)
      div4 nVec x = -(k / 4 : ℝ) * dualContract (Ω x) (Ω x))
    (htensor : ∀ ν : Fin 4,
      let p := fun y ↦ isoMomentum eps (S y) (nVec y)
      let P := fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)
      tensorDiv4 (stressTensor nVec p P) x ν = ∑ lam : Fin 4, curl4 A x ν lam * nVec x lam) :
    let p := fun y ↦ isoMomentum eps (S y) (nVec y)
    let π := fun y μ ↦ p y μ + A y μ + partialDeriv μ Θ y
    let πS := isoTemperature eps (particleDensity (nVec x)) (S x)
    let Ω := vorticityTensor p (curl4 A)
    (div4 (noetherCurrent nVec π k) x = 0) ∧
    (∀ ν : Fin 4, ∑ μ : Fin 4, nVec x μ * Ω x μ ν + p x ν * div4 nVec x =
      πS * partialDeriv ν S x) ∧
    (∀ ν : Fin 4, ∑ μ : Fin 4, J x μ * curl4 π x μ ν + (π x ν - A x ν) * div4 J x =
      πS * partialDeriv ν S x) := by
  intro p π πS Ω
  have hnd : DifferentiableAt ℝ nVec x := hn.differentiableAt (by norm_num)
  have hSd : DifferentiableAt ℝ S x := hS.differentiableAt (by norm_num)
  have hp2 : ContDiffAt ℝ 2 p x := contDiffAt_isoMomentum_two heps hn hS htime
  have hpd : DifferentiableAt ℝ p x := hp2.differentiableAt (by norm_num)
  have hAd : DifferentiableAt ℝ A x := hA.differentiableAt (by norm_num)
  have hnoet : div4 (noetherCurrent nVec π k) x = 0 := by
    rw [div4_noetherCurrent_add_grad (n := nVec) (p := p) (A := A) (Θ := Θ) k hnd hp2 hA hΘ,
      hdivn]; ring
  have heuler : ∀ ν : Fin 4,
      ∑ μ : Fin 4, nVec x μ * Ω x μ ν + p x ν * div4 nVec x = πS * partialDeriv ν S x := fun ν ↦
    (thermo_euler_equiv_stress_divergence (heps.of_le (by norm_num)) hnd hSd htime
      (fun μ lam ↦ curl4_antisymm A x lam μ)).mpr (htensor ν)
  have hJeq : J = flowFieldWZN nVec Ω Θ k := funext fun y ↦ funext fun μ ↦ hJ y μ
  have hΩ_skew : ∀ a b, Ω x b a = -Ω x a b := fun a b ↦ by
    simp only [Ω, vorticityTensor_apply, curl4_apply]; ring
  refine ⟨hnoet, heuler, fun ν ↦ ?_⟩
  have hcancel := carter_wzn_theta_cancellation
    (p := p) (π := fun y a ↦ p y a + A y a + partialDeriv a Θ y - A y a)
    hΩ_skew hdivn (div4_flowFieldWZN_vorticityTensor_eq_div4 k hnd hp2 hA hΘ)
    (fun a ↦ by ring) ν
  have hcurlπ : ∀ μ, curl4 π x μ ν = Ω x μ ν := fun μ ↦ by
    change curl4 (fun y α ↦ (p + A) y α + partialDeriv α Θ y) x μ ν = Ω x μ ν
    rw [curl4_add_partialDeriv (hpd.add hAd) hΘ μ ν]
    exact (vorticityTensor_canonical hpd hAd μ ν).symm
  simp_rw [hcurlπ]
  dsimp only [π]
  rw [hJeq, hcancel]
  exact heuler ν

/-- Neutral specialization (`A = 0`) of `carter_of_wzn_euler`. -/
theorem carter_of_wzn_euler_zeroA {eps : ℝ → ℝ → ℝ}
    {nVec J : (Fin 4 → ℝ) → Fin 4 → ℝ} {S Θ : (Fin 4 → ℝ) → ℝ} (k : ℝ) {x : Fin 4 → ℝ}
    (heps : ContDiffAt ℝ 3 (Function.uncurry eps) (particleDensity (nVec x), S x))
    (hn : ContDiffAt ℝ 2 nVec x) (hS : ContDiffAt ℝ 2 S x) (hΘ : ContDiffAt ℝ 2 Θ x)
    (htime : IsTimelikeCurrent (nVec x))
    (hJ : ∀ y μ,
      J y μ = flowFieldWZN nVec (curl4 (fun z ↦ isoMomentum eps (S z) (nVec z))) Θ k y μ)
    (hdivn :
      let p := fun y ↦ isoMomentum eps (S y) (nVec y)
      div4 nVec x = -(k / 4 : ℝ) * dualContract (curl4 p x) (curl4 p x))
    (htensor : ∀ ν : Fin 4,
      let p := fun y ↦ isoMomentum eps (S y) (nVec y)
      let P := fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)
      tensorDiv4 (stressTensor nVec p P) x ν = 0) :
    let p := fun y ↦ isoMomentum eps (S y) (nVec y)
    let π := fun y μ ↦ p y μ + partialDeriv μ Θ y
    let πS := isoTemperature eps (particleDensity (nVec x)) (S x)
    (div4 (noetherCurrent nVec π k) x = 0) ∧
    (∀ ν : Fin 4, ∑ μ : Fin 4, nVec x μ * curl4 p x μ ν + p x ν * div4 nVec x =
      πS * partialDeriv ν S x) ∧
    (∀ ν : Fin 4, ∑ μ : Fin 4, J x μ * curl4 π x μ ν + π x ν * div4 J x =
      πS * partialDeriv ν S x) := by
  have hvort0 : vorticityTensor (fun z ↦ isoMomentum eps (S z) (nVec z)) (curl4 0) =
      curl4 (fun z ↦ isoMomentum eps (S z) (nVec z)) := by
    ext y μ ν
    simp only [vorticityTensor_apply, curl4_apply, Pi.zero_apply, partialDeriv_const, sub_self,
      add_zero]
  have hres := carter_of_wzn_euler (A := 0) k heps hn hS contDiffAt_const hΘ htime
    (by simpa only [hvort0] using hJ)
    (by simpa only [hvort0] using hdivn)
    (fun ν ↦ by simpa only [curl4_apply, Pi.zero_apply, partialDeriv_const, sub_self, zero_mul,
      Finset.sum_const_zero] using htensor ν)
  dsimp only at hres
  rw [hvort0] at hres
  exact ⟨by simpa only [Pi.zero_apply, add_zero] using hres.1, hres.2.1,
    fun ν ↦ by simpa only [Pi.zero_apply, add_zero, sub_zero] using hres.2.2 ν⟩

end WZNEquationsOfMotion

end Papers.arxiv_2403_19909
