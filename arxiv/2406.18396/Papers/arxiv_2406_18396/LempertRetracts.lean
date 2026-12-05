module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Ghosh, Włodzimierz Zwonek,
   "Holomorphic retracts in the Lie ball and the tetrablock", arXiv:2406.18396 (v1),
   https://arxiv.org/abs/2406.18396. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18396.Basic

import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.Submanifold.Dimension
import TauCeti.Analysis.Analytic.Submanifold.Transport
import TauCeti.Analysis.Calculus.TangentCone.Chart
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Rigidity
import TauCeti.Analysis.Complex.HolomorphicFunctions.Bounded

/-!
# Holomorphic Retracts in Lempert Domains and Complex Submanifold Structure

This module formalizes the foundational theory of holomorphic retracts, annulus fixed-point
counterexamples, Cartan linearization to connected complex submanifolds, complex geodesics in
Lempert domains, tautness of bounded convex domains, and one-dimensional retracts / extension sets /
Lempert submanifolds from Gargi Ghosh and Włodzimierz Zwonek, *"Holomorphic retracts in the Lie
ball and the tetrablock"* (`arXiv:2406.18396v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_18396.retract_eq_fixedPointsOn`, `Papers.arxiv_2406_18396.annulus`,
  `Papers.arxiv_2406_18396.annulus_neg_fixedPointsOn_empty`,
  `Papers.arxiv_2406_18396.annulus_inv_fixedPointsOn_not_isPreconnected`.
* `Papers.arxiv_2406_18396.IsHolomorphicRetraction.tangentSpaceAt_eq_range_fderiv`,
  `Papers.arxiv_2406_18396.IsHolomorphicRetract.exists_isComplexSubmanifold`,
  `Papers.arxiv_2406_18396.IsComplexSubmanifold.dim_unique`,
  `Papers.arxiv_2406_18396.IsComplexSubmanifold.finrank_tangentSpaceAt`,
  `Papers.arxiv_2406_18396.IsComplexSubmanifold.eqOn_of_eventuallyEq`.
* `Papers.arxiv_2406_18396.isTautSet_of_isBounded_convex`,
  `Papers.arxiv_2406_18396.IsLempertDomain.exists_isComplexGeodesic_of_ne`,
  `Papers.arxiv_2406_18396.IsHolomorphicRetract.exists_isComplexGeodesic_of_ne`,
  `Papers.arxiv_2406_18396.IsHolomorphicRetract.isWeaklyTotallyGeodesic_iff_nontrivial`,
  `Papers.arxiv_2406_18396.IsHolomorphicRetract.exists_isComplexGeodesic_eq`.
* `Papers.arxiv_2406_18396.IsHolomorphicRetract.isExtensionSet`,
  `Papers.arxiv_2406_18396.IsHolomorphicRetract.isLempertSubmanifold`,
  `Papers.arxiv_2406_18396.eqOn_comp_retraction_of_unique_normalizedLeftInverse`,
  `Papers.arxiv_2406_18396.eqOn_comp_retraction_of_unique_leftInverse`.

## Source correspondence

* `main.tex` (Section 1.2, lines 404–420): Lempert domains,
  complex geodesics, left-inverse normalization, fixed points, annuli, and Cartan linearization.
* `main.tex` (Remark 1.3, line 423; Proposition 1.4, line 434;
  Proposition 1.5, line 443; Proposition 1.6, line 447): weak total geodesicity, 1D retracts as
  complex geodesics, extension sets and Lempert submanifolds, and unique left inverses.

## Formalization Notes

* On `main.tex` line 418 (`arXiv:2406.18396v1`), for $F(\lambda) = -\lambda$ on the open annulus
  $A(0; 1/r, r)$ ($r > 1$), $0 \notin A(0; 1/r, r)$ so $\mathrm{Fix}(F) = \emptyset$ (which is
  not connected under the standard nonemptiness convention, hence not a retract of the annulus),
  while $F(\lambda) = \lambda^{-1}$ on $A(0; 1/r, r)$ has the nonempty disconnected fixed-point
  set $\{-1, 1\}$. Both maps are formalized below.
-/

@[expose] public section

open Asymptotics Filter Function Metric Set Topology
open scoped BoundedContinuousFunction ComplexConjugate

namespace Papers.arxiv_2406_18396

/-! ### 1. Retracts, Fixed Points, and Annulus Counterexamples -/

section RetractPreliminaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Every holomorphic retraction fixes its image pointwise, maps into `D`, and has image equal to
`fixedPointsOn D R`. -/
theorem IsHolomorphicRetraction.image_eq_fixedPointsOn {D : Set E} {R : E → E}
    (hR : IsHolomorphicRetraction D R) :
    R '' D = fixedPointsOn D R ∧ R '' D ⊆ D ∧ EqOn R id (R '' D) := by
  refine ⟨Subset.antisymm ?_ ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨hR.2.1 hz, hR.2.2 z hz⟩
  · rintro z ⟨hz, hRz⟩; exact ⟨z, hz, hRz⟩
  · rintro _ ⟨z, hz, rfl⟩; exact hR.2.1 hz
  · rintro _ ⟨z, hz, rfl⟩; exact hR.2.2 z hz

/-- Characterization of a holomorphic retract `V = R(D)` in terms of `fixedPointsOn D R` and
pointwise identity `R|_V = id`. -/
theorem retract_eq_fixedPointsOn {D V : Set E} {R : E → E}
    (hdiff : DifferentiableOn ℂ R D) (hmaps : MapsTo R D D) :
    (IsHolomorphicRetraction D R ∧ R '' D = V) ↔
      (V ⊆ D ∧ R '' D ⊆ V ∧ EqOn R id V ∧ V = fixedPointsOn D R) := by
  constructor
  · rintro ⟨hR, rfl⟩
    obtain ⟨hfix, hsub, hid⟩ := hR.image_eq_fixedPointsOn
    exact ⟨hsub, Subset.rfl, hid, hfix⟩
  · rintro ⟨hVD, himV, hid, -⟩
    refine ⟨⟨hdiff, hmaps, fun z hz ↦ hid (himV (mem_image_of_mem R hz))⟩, Subset.antisymm himV ?_⟩
    exact fun w hw ↦ ⟨w, hVD hw, hid hw⟩

/-- Every holomorphic retract of `D` is contained in `D`. -/
theorem IsHolomorphicRetract.subset {D V : Set E} (hV : IsHolomorphicRetract D V) : V ⊆ D := by
  obtain ⟨R, hR, rfl⟩ := hV; exact hR.image_eq_fixedPointsOn.2.1

/-- Every holomorphic retract of a connected set `D` is connected. -/
theorem IsHolomorphicRetract.isConnected {D V : Set E} (hD : IsConnected D)
    (hV : IsHolomorphicRetract D V) : IsConnected V := by
  obtain ⟨R, hR, rfl⟩ := hV; exact hD.image R hR.1.continuousOn

/-- Every continuous `ℂ`-linear retraction on `D` is a holomorphic retraction on `D`. -/
theorem IsLinearRetractionOn.isHolomorphicRetraction {D : Set E} {L : E →L[ℂ] E}
    (hL : IsLinearRetractionOn D L) : IsHolomorphicRetraction D L :=
  ⟨L.differentiable.differentiableOn, hL.1, hL.2⟩

/-- Every linear retract of `D` is a holomorphic retract of `D`. -/
theorem IsLinearRetractOn.isHolomorphicRetract {D V : Set E} (hV : IsLinearRetractOn D V) :
    IsHolomorphicRetract D V := by
  obtain ⟨L, hL, rfl⟩ := hV; exact ⟨L, hL.isHolomorphicRetraction, rfl⟩

/-- Every singleton `{w₀}` inside a nonempty `D` is a holomorphic retract of `D`. -/
theorem isHolomorphicRetract_singleton {D : Set E} {w₀ : E} (hw₀ : w₀ ∈ D) (hne : D.Nonempty) :
    IsHolomorphicRetract D {w₀} := by
  obtain ⟨z₀, hz₀⟩ := hne
  refine ⟨fun _ ↦ w₀, ⟨differentiableOn_const w₀, fun _ _ ↦ hw₀, fun _ _ ↦ rfl⟩, ?_⟩
  ext x; simp only [mem_image, mem_singleton_iff]
  exact ⟨by rintro ⟨_, -, rfl⟩; rfl, fun h ↦ ⟨z₀, hz₀, h.symm⟩⟩

end RetractPreliminaries

section AnnulusCounterexample

/-- The open planar annulus $A(0; r_1, r_2) = \{\lambda \in \mathbb{C} : r_1 < \|\lambda\| < r_2\}$
centered at the origin. -/
def annulus (r₁ r₂ : ℝ) : Set ℂ := {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}

/-- Definitional unfolding of `annulus`. -/
lemma annulus_def (r₁ r₂ : ℝ) : annulus r₁ r₂ = {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} := rfl

@[simp, grind =]
lemma mem_annulus_iff {r₁ r₂ : ℝ} {z : ℂ} : z ∈ annulus r₁ r₂ ↔ r₁ < ‖z‖ ∧ ‖z‖ < r₂ := Iff.rfl

/-- Every open planar annulus `annulus r₁ r₂` is an open subset of `ℂ`. -/
theorem isOpen_annulus (r₁ r₂ : ℝ) : IsOpen (annulus r₁ r₂) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- For `0 ≤ r₁ < r₂`, the open planar annulus `annulus r₁ r₂` is connected. -/
theorem isConnected_annulus {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hlt : r₁ < r₂) :
    IsConnected (annulus r₁ r₂) := by
  let S : Set (ℝ × ℝ) := Ioo r₁ r₂ ×ˢ univ
  let γ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hγ_cont : Continuous γ := by fun_prop
  have himg : γ '' S = annulus r₁ r₂ := by
    ext z
    simp only [mem_image, S, mem_prod, mem_Ioo, mem_univ, and_true, Prod.exists, mem_annulus_iff]
    refine ⟨?_, fun ⟨hz₁, hz₂⟩ ↦ ⟨‖z‖, z.arg, ⟨hz₁, hz₂⟩, ?_⟩⟩
    · rintro ⟨ρ, θ, ⟨hρ₁, hρ₂⟩, rfl⟩
      have hρ_pos : 0 < ρ := hr₁.trans_lt hρ₁
      have hnorm : ‖γ (ρ, θ)‖ = ρ := by
        simp [γ, Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ_pos]
      rw [hnorm]; exact ⟨hρ₁, hρ₂⟩
    · simp [γ]
  exact himg ▸ ((isConnected_Ioo hlt).prod isConnected_univ).image γ hγ_cont.continuousOn

/-- On `annulus (1 / r) r` (`1 < r`), negation `z ↦ -z` is a holomorphic self-map whose fixed-point
set in the annulus is empty, hence neither connected nor a holomorphic retract. -/
theorem annulus_neg_fixedPointsOn_empty {r : ℝ} (hr : 1 < r) :
    DifferentiableOn ℂ (fun z : ℂ ↦ -z) (annulus (1 / r) r) ∧
      MapsTo (fun z : ℂ ↦ -z) (annulus (1 / r) r) (annulus (1 / r) r) ∧
      fixedPointsOn (annulus (1 / r) r) (fun z : ℂ ↦ -z) = ∅ ∧
      ¬ IsConnected (fixedPointsOn (annulus (1 / r) r) (fun z : ℂ ↦ -z)) ∧
      ¬ IsHolomorphicRetract (annulus (1 / r) r)
        (fixedPointsOn (annulus (1 / r) r) (fun z : ℂ ↦ -z)) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hinv_lt : 1 / r < r := ((div_lt_one hr_pos).mpr hr).trans hr
  have hempty : fixedPointsOn (annulus (1 / r) r) (fun z : ℂ ↦ -z) = ∅ := by
    ext z; simp only [mem_fixedPointsOn_iff, mem_annulus_iff, mem_empty_iff_false, iff_false]
    rintro ⟨⟨h1, -⟩, hneg⟩
    have hz0 : z = 0 := by linear_combination -hneg / 2
    rw [hz0, norm_zero] at h1; linarith [one_div_pos.mpr hr_pos]
  have hnot_conn : ¬ IsConnected (fixedPointsOn (annulus (1 / r) r) (fun z : ℂ ↦ -z)) := by
    rw [hempty]; rintro ⟨⟨_, ⟨⟩⟩, -⟩
  refine ⟨differentiable_neg.differentiableOn, fun z hz ↦ by simpa using hz, hempty, hnot_conn,
    fun hret ↦ hnot_conn (hret.isConnected (isConnected_annulus (by positivity) hinv_lt))⟩

/-- On `annulus (1 / r) r` (`1 < r`), inversion `z ↦ z⁻¹` is a holomorphic self-map with nonempty
two-point fixed-point set `{-1, 1}`. -/
theorem annulus_inv_fixedPointsOn_eq {r : ℝ} (hr : 1 < r) :
    DifferentiableOn ℂ Inv.inv (annulus (1 / r) r) ∧
      MapsTo Inv.inv (annulus (1 / r) r) (annulus (1 / r) r) ∧
      fixedPointsOn (annulus (1 / r) r) Inv.inv = {(-1 : ℂ), (1 : ℂ)} := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hinv_lt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hne : ∀ z ∈ annulus (1 / r) r, z ≠ 0 := fun z hz h0 ↦ by
    rw [mem_annulus_iff, h0, norm_zero] at hz; linarith [one_div_pos.mpr hr_pos]
  refine ⟨fun z hz ↦ (differentiableAt_inv (hne z hz)).differentiableWithinAt, fun z hz ↦ ?_, ?_⟩
  · rw [mem_annulus_iff] at hz ⊢
    have hzn : 0 < ‖z‖ := (one_div_pos.mpr hr_pos).trans hz.1
    rw [norm_inv, one_div]
    exact ⟨(inv_lt_inv₀ hr_pos hzn).mpr hz.2, (inv_lt_comm₀ hr_pos hzn).mp (by simpa using hz.1)⟩
  · ext z
    simp only [mem_fixedPointsOn_iff, mem_annulus_iff, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨hz, hinv⟩ ↦ ?_, ?_⟩
    · have hsq : z ^ 2 = 1 := by
        calc z ^ 2 = z * z := sq z
          _ = z⁻¹ * z := by rw [hinv]
          _ = 1 := inv_mul_cancel₀ (hne z hz)
      exact (sq_eq_one_iff.mp hsq).symm
    · rintro (rfl | rfl) <;> simp [one_div, hinv_lt, hr]

/-- The nonempty fixed-point set of `z ↦ z⁻¹` on `annulus (1 / r) r` (`1 < r`) is not preconnected,
hence not a holomorphic retract of the annulus. -/
theorem annulus_inv_fixedPointsOn_not_isPreconnected {r : ℝ} (hr : 1 < r) :
    (fixedPointsOn (annulus (1 / r) r) Inv.inv).Nonempty ∧
      ¬ IsPreconnected (fixedPointsOn (annulus (1 / r) r) Inv.inv) ∧
      ¬ IsHolomorphicRetract (annulus (1 / r) r) (fixedPointsOn (annulus (1 / r) r) Inv.inv) := by
  obtain ⟨-, -, hfix⟩ := annulus_inv_fixedPointsOn_eq hr
  have hnot_pre : ¬ IsPreconnected ({(-1 : ℂ), (1 : ℂ)} : Set ℂ) := fun hpre ↦ by
    obtain ⟨z, -, hzU, hzV⟩ := hpre {z : ℂ | z.re < 0} {z : ℂ | 0 < z.re}
      (isOpen_lt Complex.continuous_re continuous_const)
      (isOpen_lt continuous_const Complex.continuous_re)
      (by rintro z (rfl | rfl) <;> simp) ⟨-1, Or.inl rfl, by simp⟩ ⟨1, Or.inr rfl, by simp⟩
    linarith [show z.re < 0 from hzU, show 0 < z.re from hzV]
  rw [hfix]
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hinv_lt : 1 / r < r := ((div_lt_one hr_pos).mpr hr).trans hr
  exact ⟨⟨-1, Or.inl rfl⟩, hnot_pre, fun hret ↦
    hnot_pre (hret.isConnected (isConnected_annulus (by positivity) hinv_lt)).isPreconnected⟩

end AnnulusCounterexample

/-! ### 2. Complex Submanifold Structure, Tangent Spaces, and Identity Principle -/

section SubmanifoldStructure

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- At any fixed point `z ∈ fixedPointsOn D G` of a complex-differentiable map on an open set `D`,
`fderiv ℂ G z` fixes every vector of `tangentSpaceAt (fixedPointsOn D G) z`. -/
theorem fderiv_eq_self_of_mem_tangentSpaceAt_fixedPointsOn {D : Set E} (hD : IsOpen D) {G : E → E}
    (hG : DifferentiableOn ℂ G D) {z : E} (hz : z ∈ fixedPointsOn D G)
    {v : E} (hv : v ∈ tangentSpaceAt (fixedPointsOn D G) z) :
    fderiv ℂ G z v = v := by
  let M := fixedPointsOn D G
  have hG_at : HasFDerivAt G (fderiv ℂ G z) z :=
    (hG.differentiableAt (hD.mem_nhds hz.1)).hasFDerivAt
  have hsub_at : HasFDerivWithinAt (fun y ↦ y - G y)
      (ContinuousLinearMap.id ℂ E - fderiv ℂ G z) M z :=
    ((hasFDerivAt_id z).sub hG_at).hasFDerivWithinAt
  have hcone : ∀ u ∈ tangentConeAt ℂ M z, (ContinuousLinearMap.id ℂ E - fderiv ℂ G z) u = 0 := by
    intro u hu
    have himg : (fun y ↦ y - G y) '' M ⊆ ({0} : Set E) := by
      rintro _ ⟨y, hy, rfl⟩; simp [hy.2]
    have hmem := tangentConeAt_mono himg (hsub_at.mapsTo_tangent_cone hu)
    rw [sub_eq_zero.mpr hz.2.symm, show ({0} : Set E) = ((⊥ : Submodule ℂ E) : Set E) by ext; simp,
      Submodule.tangentConeAt_eq ⊥ isClosed_singleton (Submodule.zero_mem ⊥)] at hmem
    exact Submodule.mem_bot ℂ |>.mp hmem
  have hker : tangentSpaceAt M z ≤ LinearMap.ker
      ((ContinuousLinearMap.id ℂ E - fderiv ℂ G z) : E →ₗ[ℂ] E) :=
    Submodule.span_le.mpr fun u hu ↦ LinearMap.mem_ker.mpr (hcone u hu)
  exact (sub_eq_zero.mp (LinearMap.mem_ker.mp (hker hv))).symm

/-- For any holomorphic retraction `R` on an open set `D` and `z ∈ R '' D`, `fderiv ℂ R z` is
idempotent. -/
theorem IsHolomorphicRetraction.fderiv_comp_self {D : Set E} (hD : IsOpen D) {R : E → E}
    (hR : IsHolomorphicRetraction D R) {z : E} (hz : z ∈ R '' D) :
    (fderiv ℂ R z).comp (fderiv ℂ R z) = fderiv ℂ R z := by
  obtain ⟨-, hsub, hid⟩ := hR.image_eq_fixedPointsOn
  have hzD : z ∈ D := hsub hz
  have hev : R ∘ R =ᶠ[𝓝 z] R := eventuallyEq_of_mem (hD.mem_nhds hzD) fun y hy ↦ hR.2.2 y hy
  have hR_at : HasFDerivAt R (fderiv ℂ R z) z :=
    (hR.1.differentiableAt (hD.mem_nhds hzD)).hasFDerivAt
  have hR_at' : HasFDerivAt R (fderiv ℂ R z) (R z) := by rwa [hid hz]
  exact ((hR_at'.comp z hR_at).congr_of_eventuallyEq hev.symm).fderiv.symm

/-- At every point `z ∈ R '' D` of a holomorphic retract of an open set `D`, the complex tangent
cone `tangentConeAt ℂ (R '' D) z` equals `((fderiv ℂ R z : E →ₗ[ℂ] E).range : Set E)`. -/
theorem IsHolomorphicRetraction.tangentConeAt_eq_range_fderiv {D : Set E} (hD : IsOpen D)
    {R : E → E} (hR : IsHolomorphicRetraction D R) {z : E} (hz : z ∈ R '' D) :
    tangentConeAt ℂ (R '' D) z = (LinearMap.range (fderiv ℂ R z : E →ₗ[ℂ] E) : Set E) := by
  obtain ⟨hfix, hsub, hid⟩ := hR.image_eq_fixedPointsOn
  have hzD : z ∈ D := hsub hz
  have hidem := hR.fderiv_comp_self hD hz
  refine Subset.antisymm (fun v hv ↦ ?_) ?_
  · have hv_ts : v ∈ tangentSpaceAt (fixedPointsOn D R) z := by
      rw [← hfix, tangentSpaceAt_def]; exact Submodule.subset_span hv
    exact ⟨v, fderiv_eq_self_of_mem_tangentSpaceAt_fixedPointsOn hD hR.1 (hfix ▸ hz) hv_ts⟩
  · rintro _ ⟨u, rfl⟩
    let v := fderiv ℂ R z u
    have hfv : fderiv ℂ R z v = v := DFunLike.congr_fun hidem u
    have hlin : HasDerivAt (fun t : ℂ ↦ z + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z
    have hR_at : HasFDerivAt R (fderiv ℂ R z) (z + (0 : ℂ) • v) := by
      simpa using (hR.1.differentiableAt (hD.mem_nhds hzD)).hasFDerivAt
    have hγ_der : HasDerivAt (fun t : ℂ ↦ R (z + t • v)) v 0 := by
      change HasDerivAt (R ∘ fun t : ℂ ↦ z + t • v) v 0
      simpa [hfv] using hR_at.comp_hasDerivAt 0 hlin
    have hγ_mem : ∀ᶠ t in 𝓝 (0 : ℂ), R (z + t • v) ∈ R '' D := by
      filter_upwards [hlin.continuousAt.preimage_mem_nhds (by simpa using hD.mem_nhds hzD)]
        with t ht
      exact mem_image_of_mem R ht
    simpa [hid hz] using hγ_der.mem_tangentConeAt hγ_mem

/-- At every point `z ∈ R '' D` of a holomorphic retract of an open set `D`,
`tangentSpaceAt (R '' D) z = LinearMap.range (fderiv ℂ R z : E →ₗ[ℂ] E)`. -/
theorem IsHolomorphicRetraction.tangentSpaceAt_eq_range_fderiv {D : Set E} (hD : IsOpen D)
    {R : E → E} (hR : IsHolomorphicRetraction D R) {z : E} (hz : z ∈ R '' D) :
    tangentSpaceAt (R '' D) z = LinearMap.range (fderiv ℂ R z : E →ₗ[ℂ] E) := by
  rw [tangentSpaceAt_def, hR.tangentConeAt_eq_range_fderiv hD hz, Submodule.span_eq]

private lemma exists_isAnalyticChart_retract_coord {n : ℕ} {D : Set (Fin n → ℂ)} (hD : IsOpen D)
    {R : (Fin n → ℂ) → (Fin n → ℂ)} (hR : IsHolomorphicRetraction D R) {w : Fin n → ℂ}
    (hw : w ∈ R '' D) :
    ∃ e : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ),
      w ∈ e.source ∧
        TauCeti.IsAnalyticChart
          (Module.finrank ℂ (LinearMap.range (fderiv ℂ R w : (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ)))
          (R '' D) e := by
  obtain ⟨-, hsub, hid⟩ := hR.image_eq_fixedPointsOn
  have hwD : w ∈ D := hsub hw
  have hRw : R w = w := hid hw
  have hR_an : AnalyticOnNhd ℂ R D := hR.1.analyticOnNhd_of_finiteDimensional hD
  have hidem := hR.fderiv_comp_self hD hw
  let W : Submodule ℂ (Fin n → ℂ) := LinearMap.range (fderiv ℂ R w : (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ)
  let d : ℕ := Module.finrank ℂ W
  let ιW : (Fin d → ℂ) ≃L[ℂ] W := (Module.finBasis ℂ W).equivFun.symm.toContinuousLinearEquiv
  let ι : (Fin d → ℂ) →L[ℂ] (Fin n → ℂ) := W.subtypeL.comp (ιW : (Fin d → ℂ) →L[ℂ] W)
  let p : (Fin d → ℂ) → (Fin n → ℂ) := fun u ↦ R (w + ι u)
  have hp0 : p 0 = w := by simp [p, hRw]
  have hp_an : AnalyticAt ℂ p 0 :=
    (hR_an w hwD).comp_of_eq (analyticAt_const.add (ι.analyticAt 0)) (by simp)
  have hLW_id : ∀ y ∈ W, fderiv ℂ R w y = y := by
    rintro _ ⟨v, rfl⟩; exact DFunLike.congr_fun hidem v
  have hp_der : HasFDerivAt p ι 0 := by
    have h1 : HasFDerivAt (fun u : Fin d → ℂ ↦ w + ι u) ι 0 := ι.hasFDerivAt.const_add w
    have h2 : HasFDerivAt R (fderiv ℂ R w) (w + ι 0) := by
      simpa using (hR_an w hwD).differentiableAt.hasFDerivAt
    exact (h2.comp 0 h1).congr_fderiv (ContinuousLinearMap.ext fun u ↦ hLW_id (ι u) (ιW u).2)
  have hinj : Injective (fderiv ℂ p 0) := by
    rw [hp_der.fderiv]; exact fun _ _ h ↦ ιW.injective (Subtype.ext h)
  have hT : ∀ᶠ u in 𝓝 (0 : Fin d → ℂ), p u ∈ R '' D := by
    filter_upwards [(continuous_const.add ι.continuous).continuousAt.preimage_mem_nhds
      (by simpa using hD.mem_nhds hwD)] with u hu
    exact mem_image_of_mem R hu
  have hstrict : HasStrictFDerivAt R (fderiv ℂ R w) w := (hR_an w hwD).hasStrictFDerivAt
  obtain ⟨δ, hδ_pos, hδ_prop⟩ :=
    Metric.eventually_nhds_iff.mp (hstrict.isLittleO.def (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨δD, hδD_pos, -⟩ := Metric.isOpen_iff.mp hD w hwD
  let ρ : ℝ := min (δ / 2) δD
  have hρ_pos : 0 < ρ := lt_min (half_pos hδ_pos) hδD_pos
  let projW : (Fin n → ℂ) →L[ℂ] W :=
    (fderiv ℂ R w).codRestrict W fun x ↦ LinearMap.mem_range_self _ x
  let q : (Fin n → ℂ) → (Fin d → ℂ) := fun y ↦ ιW.symm (projW (y - w))
  have hq_inj : InjOn q (R '' D ∩ ball w ρ) := fun y₁ hy₁ y₂ hy₂ hqeq ↦ by
    have hLw_eq : fderiv ℂ R w (y₁ - y₂) = 0 := by
      have h2 : fderiv ℂ R w (y₁ - w) = fderiv ℂ R w (y₂ - w) :=
        congrArg Subtype.val (ιW.symm.injective hqeq)
      calc fderiv ℂ R w (y₁ - y₂) = fderiv ℂ R w ((y₁ - w) - (y₂ - w)) := by congr 1; abel
        _ = 0 := by rw [map_sub, h2, sub_self]
    have hprod : dist (y₁, y₂) (w, w) < δ := by
      rw [Prod.dist_eq]
      exact max_lt ((mem_ball.mp hy₁.2).trans_le ((min_le_left _ _).trans (half_le_self hδ_pos.le)))
        ((mem_ball.mp hy₂.2).trans_le ((min_le_left _ _).trans (half_le_self hδ_pos.le)))
    have hbound := hδ_prop hprod
    simp only [hid hy₁.1, hid hy₂.1, id_eq, hLw_eq, sub_zero] at hbound
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (by linarith [norm_nonneg (y₁ - y₂)]) (norm_nonneg _)))
  have hqp_an : AnalyticAt ℂ (q ∘ p) 0 :=
    (((ιW.symm : W →L[ℂ] (Fin d → ℂ)).comp projW).analyticAt _).comp (hp_an.sub analyticAt_const)
  have hqp_der : fderiv ℂ (q ∘ p) 0 =
      (ContinuousLinearEquiv.refl ℂ (Fin d → ℂ) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) := by
    let Q : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ) := (ιW.symm : W →L[ℂ] (Fin d → ℂ)).comp projW
    have hQ : HasFDerivAt q Q (p 0) := by
      simpa [q, Q, Function.comp_def] using
        (Q.hasFDerivAt (x := p 0 - w)).comp (p 0) ((hasFDerivAt_id (p 0)).sub_const w)
    rw [(hQ.comp 0 hp_der).fderiv]; apply ContinuousLinearMap.ext; intro u
    have hval : (⟨fderiv ℂ R w (ι u), LinearMap.mem_range_self _ _⟩ : W) = ιW u :=
      Subtype.ext (hLW_id (ι u) (ιW u).2)
    change ιW.symm ⟨fderiv ℂ R w (ι u), LinearMap.mem_range_self _ _⟩ = u
    rw [hval, ιW.symm_apply_apply]
  have himage : ∀ V₀ ∈ 𝓝 (0 : Fin d → ℂ), p '' V₀ ∈ 𝓝[R '' D] (p 0) := fun V₀ hV₀ ↦ by
    have hp_pre : p ⁻¹' ball w ρ ∈ 𝓝 (0 : Fin d → ℂ) := hp_an.continuousAt.preimage_mem_nhds
      (by rw [hp0]; exact isOpen_ball.mem_nhds (mem_ball_self hρ_pos))
    have hD_pre : (fun u : Fin d → ℂ ↦ w + ι u) ⁻¹' D ∈ 𝓝 (0 : Fin d → ℂ) :=
      (continuous_const.add ι.continuous).continuousAt.preimage_mem_nhds
        (by simpa using hD.mem_nhds hwD)
    obtain ⟨Θ, hΘ, h0Θ, hΘ_sub, -, -⟩ :=
      hqp_an.exists_openPartialHomeomorph (L := ContinuousLinearEquiv.refl ℂ (Fin d → ℂ))
        hqp_der (Filter.inter_mem hV₀ (Filter.inter_mem hp_pre hD_pre))
    have hq_cont : Continuous q := by fun_prop
    have h0_tgt : (0 : Fin d → ℂ) ∈ Θ.target := by
      have hqp0 : (q ∘ p) 0 = 0 := by simp [q, hp0]
      rw [← hqp0, ← hΘ]; exact Θ.map_source h0Θ
    rw [mem_nhdsWithin]
    refine ⟨ball w ρ ∩ q ⁻¹' Θ.target, isOpen_ball.inter (Θ.open_target.preimage hq_cont),
      by rw [hp0]; exact ⟨mem_ball_self hρ_pos, by simpa [q] using h0_tgt⟩, ?_⟩
    rintro y ⟨⟨hy_ball, hy_qt⟩, hy_im⟩
    let u : Fin d → ℂ := Θ.symm (q y)
    obtain ⟨hu_V₀, hu_pball, hu_D⟩ := hΘ_sub (Θ.map_target hy_qt)
    have hqpu : q (p u) = q y := by change (q ∘ p) u = q y; rw [← hΘ, Θ.right_inv hy_qt]
    exact ⟨u, hu_V₀, hq_inj ⟨mem_image_of_mem R hu_D, hu_pball⟩ ⟨hy_im, hy_ball⟩ hqpu⟩
  obtain ⟨e, hwe, he, -, -⟩ :=
    TauCeti.exists_isAnalyticChart_of_injective_fderiv hp_an hinj hT himage
  exact ⟨e, hp0 ▸ hwe, he⟩

/-- Every holomorphic retract `V` of an open connected domain `D` in a finite-dimensional complex
normed space `E` is a connected `k`-dimensional complex-analytic submanifold for some
`k ≤ Module.finrank ℂ E`. -/
theorem IsHolomorphicRetract.exists_isComplexSubmanifold [FiniteDimensional ℂ E]
    {D V : Set E} (hD_open : IsOpen D) (hD_conn : IsConnected D)
    (hV : IsHolomorphicRetract D V) :
    ∃ k ≤ Module.finrank ℂ E, IsComplexSubmanifold k V := by
  obtain ⟨R, hR, rfl⟩ := hV
  let n := Module.finrank ℂ E
  let L : E ≃L[ℂ] (Fin n → ℂ) := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let D' : Set (Fin n → ℂ) := L '' D
  let R' : (Fin n → ℂ) → (Fin n → ℂ) := L ∘ R ∘ L.symm
  have hD'_open : IsOpen D' := L.toHomeomorph.isOpenMap D hD_open
  have hR' : IsHolomorphicRetraction D' R' := by
    refine ⟨L.differentiable.comp_differentiableOn
        (hR.1.comp L.symm.differentiable.differentiableOn ?_), ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; simpa using hz
    · rintro _ ⟨z, hz, rfl⟩; exact ⟨R z, hR.2.1 hz, by simp [R']⟩
    · rintro _ ⟨z, hz, rfl⟩; simp [R', hR.2.2 z hz]
  have himg_eq : L '' (R '' D) = R' '' D' := by
    ext y; simp only [mem_image, D', R', Function.comp_apply]
    exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨L z, ⟨z, hz, rfl⟩, by simp⟩,
      by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨R z, ⟨z, hz, rfl⟩, by simp⟩⟩
  have hV_conn : IsConnected (R '' D) := IsHolomorphicRetract.isConnected hD_conn ⟨R, hR, rfl⟩
  have hV'_conn : IsConnected (R' '' D') := himg_eq ▸ hV_conn.image L L.continuous.continuousOn
  obtain ⟨w₀, hw₀⟩ := hV'_conn.nonempty
  let dFun : (Fin n → ℂ) → ℕ := fun w ↦
    Module.finrank ℂ (LinearMap.range (fderiv ℂ R' w : (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ))
  let k := dFun w₀
  have hk_le : k ≤ n := (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℂ)
  have hchart_dim := fun w hw ↦ exists_isAnalyticChart_retract_coord hD'_open hR' (w := w) hw
  have hloc_const : IsLocallyConstant (fun x : (R' '' D') ↦ dFun x.1) := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro x
    obtain ⟨e_x, hxe, he_x⟩ := hchart_dim x.1 x.2
    filter_upwards [(e_x.open_source.preimage continuous_subtype_val).mem_nhds hxe] with y hy
    obtain ⟨e_y, hye, he_y⟩ := hchart_dim y.1 y.2
    let U := e_x.source ∩ e_y.source
    have hU : IsOpen U := e_x.open_source.inter e_y.open_source
    have hyU : y.1 ∈ (R' '' D') ∩ U := ⟨y.2, hy, hye⟩
    have hsub_x : TauCeti.IsAnalyticSubmanifold (dFun x.1) ((R' '' D') ∩ U) :=
      ⟨⟨y.1, hyU⟩, (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℂ),
        fun z hz ↦ ⟨e_x.restrOpen U hU, ⟨hz.2.1, hz.2⟩, he_x.restrOpen_inter hU⟩⟩
    have hsub_y : TauCeti.IsAnalyticSubmanifold (dFun y.1) ((R' '' D') ∩ U) :=
      ⟨⟨y.1, hyU⟩, (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℂ),
        fun z hz ↦ ⟨e_y.restrOpen U hU, ⟨hz.2.2, hz.2⟩, he_y.restrOpen_inter hU⟩⟩
    exact hsub_y.dim_eq hsub_x
  have : PreconnectedSpace (R' '' D') := Subtype.preconnectedSpace hV'_conn.isPreconnected
  refine ⟨k, hk_le, hV_conn, n, L, himg_eq ▸ ⟨⟨w₀, hw₀⟩, hk_le, fun w hw ↦ ?_⟩⟩
  obtain ⟨e, hwe, he⟩ := hchart_dim w hw
  have hdeq : dFun w = k := hloc_const.apply_eq_of_preconnectedSpace ⟨w, hw⟩ ⟨w₀, hw₀⟩
  change TauCeti.IsAnalyticChart (dFun w) (R' '' D') e at he
  exact ⟨e, hwe, hdeq ▸ he⟩

/-- Uniqueness of complex dimension for `IsComplexSubmanifold`. -/
theorem IsComplexSubmanifold.dim_unique {k₁ k₂ : ℕ} {M : Set E}
    (h₁ : IsComplexSubmanifold k₁ M) (h₂ : IsComplexSubmanifold k₂ M) : k₁ = k₂ := by
  obtain ⟨-, n₁, L₁, hS₁⟩ := h₁; obtain ⟨-, n₂, L₂, hS₂⟩ := h₂
  have heq : L₂ '' M = (L₁.symm.trans L₂) '' (L₁ '' M) := by rw [← image_comp]; ext; simp
  exact (heq ▸ hS₁.image_continuousLinearEquiv (L₁.symm.trans L₂)).dim_eq hS₂

/-- At every point `w ∈ M` of a `k`-dimensional complex submanifold `M ⊆ E`, the complex tangent
space `tangentSpaceAt M w` has complex dimension `k`. -/
theorem IsComplexSubmanifold.finrank_tangentSpaceAt {k : ℕ} {M : Set E}
    (hM : IsComplexSubmanifold k M) {w : E} (hw : w ∈ M) :
    Module.finrank ℂ (tangentSpaceAt M w) = k := by
  obtain ⟨-, n, L, hSM⟩ := hM
  obtain ⟨e, hwe, he⟩ := hSM.exists_isAnalyticChart (L w) (mem_image_of_mem L hw)
  obtain ⟨A, hA⟩ := e.exists_hasFDerivAt_of_chart hwe (he.analyticOnNhd _ hwe).differentiableAt
    (he.analyticOnNhd_symm _ (e.map_source hwe)).differentiableAt
  let S_coord : Submodule ℂ (Fin n → ℂ) := LinearMap.range (TauCeti.firstCoords ℂ k n :
    (Fin k → ℂ) →ₗ[ℂ] Fin n → ℂ)
  have hS_set : (S_coord : Set (Fin n → ℂ)) =
      {y : Fin n → ℂ | ∀ i : Fin n, k ≤ i.val → y i = 0} := by
    ext y; simp only [S_coord, SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      mem_ofPred_eq]
    exact ⟨by rintro ⟨u, rfl⟩ i hi; exact TauCeti.firstCoords_apply_of_le u hi,
      fun hy ↦ ⟨TauCeti.firstCoords ℂ n k y, TauCeti.firstCoords_firstCoords_of_forall hy⟩⟩
  have hslice : TauCeti.IsSliceChart e (S_coord : Set (Fin n → ℂ)) (L '' M) :=
    TauCeti.isSliceChart_iff.mpr fun y hy ↦ by rw [hS_set]; exact he.mem_iff hy
  have hfin_S : Module.finrank ℂ S_coord = k := by
    have hinj : Injective (TauCeti.firstCoords ℂ k n) := fun u₁ u₂ h ↦ by
      simpa [TauCeti.firstCoords_firstCoords_of_le hSM.le] using
        congrArg (TauCeti.firstCoords ℂ n k) h
    simpa [S_coord] using
      (LinearEquiv.ofInjective (TauCeti.firstCoords ℂ k n).toLinearMap hinj).finrank_eq.symm
  have hcone_L : L '' tangentConeAt ℂ M w = tangentConeAt ℂ (L '' M) (L w) :=
    TauCeti.image_tangentConeAt_eq_of_preimage_eq (Φ := L.toHomeomorph) (A := L)
      (preimage_image_eq M L.injective) L.hasFDerivAt
  have hspan_L : Submodule.map L.toLinearEquiv.toLinearMap (tangentSpaceAt M w) =
      Submodule.span ℂ (tangentConeAt ℂ (L '' M) (L w)) := by
    rw [tangentSpaceAt_def, Submodule.map_span, ← hcone_L]; rfl
  calc Module.finrank ℂ (tangentSpaceAt M w)
      = Module.finrank ℂ (Submodule.map L.toLinearEquiv.toLinearMap (tangentSpaceAt M w)) :=
        (LinearEquiv.finrank_map_eq L.toLinearEquiv _).symm
    _ = Module.finrank ℂ S_coord := by
        rw [hspan_L]; exact hslice.finrank_span_tangentConeAt S_coord.isClosed_of_finiteDimensional
          hwe (mem_image_of_mem L hw) hA
    _ = k := hfin_S

/-- Any ambient holomorphic function on an open neighborhood `D ⊇ M` in finite dimensions restricts
to an intrinsic holomorphic function `HolomorphicOnSubmanifold k f M`. -/
theorem DifferentiableOn.holomorphicOnSubmanifold [CompleteSpace F]
    {k : ℕ} {D M : Set E} {f : E → F} (hD : IsOpen D) (hMD : M ⊆ D)
    (hM : IsComplexSubmanifold k M) (hf : DifferentiableOn ℂ f D) :
    HolomorphicOnSubmanifold k f M := by
  obtain ⟨-, n, L, hSM⟩ := hM
  have hfL_an : AnalyticOnNhd ℂ (f ∘ L.symm) (L '' D) :=
    (hf.comp L.symm.differentiable.differentiableOn (by rintro _ ⟨z, hz, rfl⟩; simpa using hz)
      ).analyticOnNhd_of_finiteDimensional (L.toHomeomorph.isOpenMap D hD)
  exact ⟨n, L, (hfL_an.mono (image_mono hMD)).analyticOnSubmanifold hSM⟩

/-- **Identity Principle on Connected Complex Submanifolds**: if `M ⊆ E` is a connected
`k`-dimensional complex submanifold, `f, g : E → F` satisfy `HolomorphicOnSubmanifold k _ M`, and
`f` agrees with `g` on a relative neighborhood of `w₀ ∈ M`, then `EqOn f g M`. -/
theorem IsComplexSubmanifold.eqOn_of_eventuallyEq
    {k : ℕ} {M : Set E} (hM : IsComplexSubmanifold k M)
    {f g : E → F} (hf : HolomorphicOnSubmanifold k f M) (hg : HolomorphicOnSubmanifold k g M)
    {w₀ : E} (hw₀ : w₀ ∈ M) (hev : f =ᶠ[𝓝[M] w₀] g) :
    EqOn f g M := by
  obtain ⟨hM_conn, n, L, hSM⟩ := hM
  have hfL : TauCeti.AnalyticOnSubmanifold k (f ∘ L.symm) (L '' M) := by
    obtain ⟨n₁, L₁, hf₁⟩ := hf
    rw [show L '' M = (L₁.symm.trans L) '' (L₁ '' M) by rw [← image_comp]; ext; simp]
    simpa [Function.comp_def] using hf₁.comp_symm_continuousLinearEquiv (L₁.symm.trans L)
  have hgL : TauCeti.AnalyticOnSubmanifold k (g ∘ L.symm) (L '' M) := by
    obtain ⟨n₂, L₂, hg₂⟩ := hg
    rw [show L '' M = (L₂.symm.trans L) '' (L₂ '' M) by rw [← image_comp]; ext; simp]
    simpa [Function.comp_def] using hg₂.comp_symm_continuousLinearEquiv (L₂.symm.trans L)
  let Z : Set M := {x : M | f =ᶠ[𝓝[M] x.1] g}
  have hZ_open : IsOpen Z := isOpen_iff_mem_nhds.mpr fun x hx ↦ by
    obtain ⟨U, hU, hxU, hfgU⟩ := mem_nhdsWithin.mp hx
    filter_upwards [(hU.preimage continuous_subtype_val).mem_nhds hxU] with y hy
    exact eventually_nhdsWithin_iff.mpr
      (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hzU hzM ↦ hfgU ⟨hzU, hzM⟩)
  have hZ_closed : IsClosed Z := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro x hx_not
    obtain ⟨e, hxe, he⟩ := hSM.exists_isAnalyticChart (L x.1) (mem_image_of_mem L x.2)
    let u₀ : Fin k → ℂ := TauCeti.firstCoords ℂ n k (e (L x.1))
    let F_c : (Fin k → ℂ) → F := fun u ↦ (f ∘ L.symm) (e.symm (TauCeti.firstCoords ℂ k n u))
    let G_c : (Fin k → ℂ) → F := fun u ↦ (g ∘ L.symm) (e.symm (TauCeti.firstCoords ℂ k n u))
    have hu₀_mem : u₀ ∈ TauCeti.firstCoords ℂ k n ⁻¹' e.target := by
      change TauCeti.firstCoords ℂ k n u₀ ∈ e.target
      rw [he.firstCoords_firstCoords_apply hxe (mem_image_of_mem L x.2)]; exact e.map_source hxe
    obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp
      (e.open_target.preimage (TauCeti.firstCoords ℂ k n).continuous) u₀ hu₀_mem
    let W_amb : Set E := L ⁻¹' (e.source ∩ e ⁻¹' ((TauCeti.firstCoords ℂ n k) ⁻¹' ball u₀ r))
    have hW_amb : IsOpen W_amb :=
      (e.isOpen_inter_preimage (isOpen_ball.preimage (TauCeti.firstCoords ℂ n k).continuous)
        ).preimage L.continuous
    have hxW : x.1 ∈ W_amb := ⟨hxe, mem_ball_self hr_pos⟩
    filter_upwards [(hW_amb.preimage continuous_subtype_val).mem_nhds hxW] with y hy hyZ
    apply hx_not; let u₁ : Fin k → ℂ := TauCeti.firstCoords ℂ n k (e (L y.1))
    have hparam_cont :
        ContinuousAt (fun u : Fin k → ℂ ↦ L.symm (e.symm (TauCeti.firstCoords ℂ k n u))) u₁ :=
      L.symm.continuous.continuousAt.comp ((e.continuousAt_symm (by
        rw [he.firstCoords_firstCoords_apply hy.1 (mem_image_of_mem L y.2)]
        exact e.map_source hy.1)).comp (TauCeti.firstCoords ℂ k n).continuous.continuousAt)
    have hparam_pt : L.symm (e.symm (TauCeti.firstCoords ℂ k n u₁)) = y.1 := by
      rw [he.symm_firstCoords_firstCoords_apply hy.1 (mem_image_of_mem L y.2), L.symm_apply_apply]
    have htend : Tendsto (fun u : Fin k → ℂ ↦ L.symm (e.symm (TauCeti.firstCoords ℂ k n u)))
        (𝓝 u₁) (𝓝[M] y.1) := tendsto_nhdsWithin_iff.mpr ⟨hparam_pt ▸ hparam_cont.tendsto, by
      filter_upwards [he.eventually_symm_firstCoords_mem hy.1 (mem_image_of_mem L y.2)] with u hu
      obtain ⟨z, hz, hLz⟩ := hu.2; simpa [← hLz] using hz⟩
    have hFG_ball : EqOn F_c G_c (ball u₀ r) :=
      ((hfL.analyticOnNhd he hSM.le).mono hball_sub).eqOn_of_preconnected_of_eventuallyEq
        ((hgL.analyticOnNhd he hSM.le).mono hball_sub) (convex_ball u₀ r).isPreconnected hy.2
        (htend.eventually hyZ)
    refine eventually_nhdsWithin_iff.mpr
      (Filter.eventually_of_mem (hW_amb.mem_nhds hxW) fun z hzW hzM ↦ ?_)
    have hsymm : L.symm (e.symm (TauCeti.firstCoords ℂ k n
        (TauCeti.firstCoords ℂ n k (e (L z))))) = z := by
      rw [he.symm_firstCoords_firstCoords_apply hzW.1 (mem_image_of_mem L hzM), L.symm_apply_apply]
    simpa [F_c, G_c, Function.comp_apply, hsymm] using hFG_ball hzW.2
  have : PreconnectedSpace M := Subtype.preconnectedSpace hM_conn.isPreconnected
  have hZ_univ : Z = univ :=
    (isClopen_iff.mp ⟨hZ_closed, hZ_open⟩).resolve_left (Set.Nonempty.ne_empty ⟨⟨w₀, hw₀⟩, hev⟩)
  exact fun z hz ↦ (show (⟨z, hz⟩ : M) ∈ Z from hZ_univ ▸ mem_univ _).self_of_nhdsWithin hz

end SubmanifoldStructure

/-! ### 3. Complex Geodesics, Schwarz–Pick, Left-Inverse Normalization, and Lempert Domains -/

section GeodesicsAndLempert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Every normalized left inverse `F` (`(F ∘ f)|_𝔻 = id`) is a left inverse. -/
theorem IsNormalizedLeftInverse.isLeftInverse {D : Set E} {f : ℂ → E} {F : E → ℂ}
    (hF : IsNormalizedLeftInverse D f F) : IsLeftInverse D f F :=
  ⟨hF.1, hF.2.1, Complex.IsBiholomorphicOn.of_inv
    (DifferentiableOn.congr differentiableOn_id hF.2.2) differentiableOn_id
    (fun _ hz ↦ (hF.2.2 hz).symm ▸ hz) (mapsTo_id _)
    (fun _ hz ↦ hF.2.2 hz) (fun _ hz ↦ hF.2.2 hz)⟩

/-- Reparametrization of a complex geodesic and its left inverse by biholomorphic automorphisms of
`ball (0 : ℂ) 1` so that `(a ∘ F) ∘ (f ∘ b) = id` on `ball (0 : ℂ) 1` and `(f ∘ b) 0 = f ζ₀`. -/
theorem exists_reparam_isNormalizedLeftInverse {D : Set E} {f : ℂ → E} {F : E → ℂ}
    (hf : Complex.IsHolomorphicDisc D f) (hF : IsLeftInverse D f F)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ ball (0 : ℂ) 1) :
    ∃ a b : ℂ → ℂ,
      Complex.IsBiholomorphicOn a (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      Complex.IsBiholomorphicOn b (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      b 0 = ζ₀ ∧ Complex.IsHolomorphicDisc D (f ∘ b) ∧
      IsNormalizedLeftInverse D (f ∘ b) (a ∘ F) := by
  have hζ_norm : ‖ζ₀‖ < 1 := mem_ball_zero_iff.mp hζ₀
  have hneg_norm : ‖-ζ₀‖ < 1 := by simpa using hζ_norm
  let b : ℂ → ℂ := fun ζ ↦ (ζ - (-ζ₀)) / (1 - starRingEnd ℂ (-ζ₀) * ζ)
  let binv : ℂ → ℂ := fun ζ ↦ (ζ - ζ₀) / (1 - starRingEnd ℂ ζ₀ * ζ)
  have hb_bihol : Complex.IsBiholomorphicOn b (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    Complex.IsBiholomorphicOn.of_inv
      (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg_norm)
      (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hζ_norm)
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg_norm)
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hζ_norm)
      (fun ζ hζ ↦ by simpa [b, binv] using
        TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hneg_norm hζ)
      (fun ζ hζ ↦ by simpa [b, binv] using
        TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hζ_norm hζ)
  obtain ⟨a, ha_bihol, hleft, -⟩ := (hF.2.2.comp hb_bihol).exists_symm
  obtain ⟨ha_diff, ha_bij, -⟩ := Complex.isBiholomorphicOn_iff.mp ha_bihol
  obtain ⟨hb_diff, hb_bij, -⟩ := Complex.isBiholomorphicOn_iff.mp hb_bihol
  exact ⟨a, b, ha_bihol, hb_bihol, by simp [b], hf.comp_unitDisc hb_diff hb_bij.mapsTo,
    ⟨ha_diff.comp hF.1 hF.2.1, ha_bij.mapsTo.comp hF.2.1, fun ζ hζ ↦ hleft hζ⟩⟩

/-- Any left inverse `F` of a complex geodesic `f` can be post-composed with a biholomorphic
automorphism `a` of `ball (0 : ℂ) 1` so that `a ∘ F` is a normalized left inverse of `f`. -/
theorem IsLeftInverse.exists_automorphism_normalized {D : Set E} {f : ℂ → E} {F : E → ℂ}
    (hF : IsLeftInverse D f F) :
    ∃ a : ℂ → ℂ, Complex.IsBiholomorphicOn a (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      IsNormalizedLeftInverse D f (a ∘ F) := by
  obtain ⟨a, ha, hleft, -⟩ := hF.2.2.exists_symm
  obtain ⟨ha_diff, ha_bij, -⟩ := Complex.isBiholomorphicOn_iff.mp ha
  exact ⟨a, ha, ha_diff.comp hF.1 hF.2.1, ha_bij.mapsTo.comp hF.2.1, fun ζ hζ ↦ hleft hζ⟩

/-- Every complex geodesic `f : 𝔻 → D` is injective on `ball (0 : ℂ) 1`. -/
theorem IsComplexGeodesic.injOn {D : Set E} {f : ℂ → E} (hf : IsComplexGeodesic D f) :
    InjOn f (ball (0 : ℂ) 1) := by
  obtain ⟨-, F, hF⟩ := hf; obtain ⟨-, hbij, -⟩ := Complex.isBiholomorphicOn_iff.mp hF.2.2
  exact fun _ hz₁ _ hz₂ heq ↦ hbij.injOn hz₁ hz₂ (congrArg F heq)

/-- **Schwarz–Pick contraction ($c_D \le k_D$)**: if `z, w ∈ D` are joined by a Kobayashi chain,
`poincareCaratheodoryDistOn D z w ≤ Complex.kobayashiDistOn D z w`. -/
theorem poincareCaratheodoryDistOn_le_kobayashiDistOn {D : Set E} {z w : E}
    (hz : z ∈ D) (hw : w ∈ D) (hne : Nonempty (Complex.KobayashiChain D z w)) :
    poincareCaratheodoryDistOn D z w ≤ Complex.kobayashiDistOn D z w := by
  have hc_le : Complex.caratheodoryDistOn D z w ≤ Real.tanh (Complex.kobayashiDistOn D z w) :=
    Complex.caratheodoryDistOn_le fun F hFd hFm ↦ by
      have hcontr := Complex.kobayashiDistOn_map_le hFd hFm hne
      rw [Complex.kobayashiDistOn_unitDisc (hFm hz) (hFm hw), TauCeti.hyperbolicDist_def,
        ← Real.artanh_tanh (Complex.kobayashiDistOn D z w)] at hcontr
      exact (Real.artanh_le_artanh_iff
        ⟨by linarith [TauCeti.pseudoHyperbolicExpr_nonneg (F z) (F w)],
          TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hFm hz) (hFm hw)⟩
        ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).mp hcontr
  rw [poincareCaratheodoryDistOn_def, ← Real.artanh_tanh (Complex.kobayashiDistOn D z w)]
  exact Real.artanh_le_artanh (by linarith [Complex.caratheodoryDistOn_nonneg hz hw])
    (Real.tanh_lt_one _) hc_le

/-- Whenever a holomorphic disc in `D` joins `z` to `w`,
`poincareCaratheodoryDistOn D z w ≤ Complex.lempertDistOn D z w`. -/
theorem poincareCaratheodoryDistOn_le_lempertDistOn {D : Set E} {z w : E}
    (hne : ∃ (φ : ℂ → E) (r : ℝ), Complex.IsHolomorphicDisc D φ ∧ r ∈ Ico (0 : ℝ) 1 ∧
      φ 0 = z ∧ φ (r : ℂ) = w) :
    poincareCaratheodoryDistOn D z w ≤ Complex.lempertDistOn D z w := by
  obtain ⟨φ, r, hφ, ⟨hr0, hr1⟩, rfl, rfl⟩ := hne
  have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1
  exact (poincareCaratheodoryDistOn_le_kobayashiDistOn (hφ.2 (mem_ball_self zero_lt_one))
    (hφ.2 hr_ball) ⟨Complex.KobayashiChain.single ⟨φ, r, hφ, hr0, hr1⟩⟩).trans
    (Complex.kobayashiDistOn_le_lempertDistOn ⟨φ, r, hφ, ⟨hr0, hr1⟩, rfl, rfl⟩)

lemma caratheodoryDistOn_lt_one_of_open_conn [FiniteDimensional ℂ E] {D : Set E}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) {z w : E} (hz : z ∈ D) (hw : w ∈ D) :
    Complex.caratheodoryDistOn D z w < 1 := by
  obtain ⟨F, -, hFm, -, hFn⟩ :=
    Complex.exists_caratheodory_extremal_open hD_open hD_conn.isPreconnected hw hz
  rw [Complex.caratheodoryDistOn_comm, ← hFn]; exact mem_ball_zero_iff.mp (hFm hw)

lemma caratheodoryDistOn_le_norm_div_ball [FiniteDimensional ℂ E] {D : Set E}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) {y z : E} {δ : ℝ} (hδ : 0 < δ)
    (hball : ball y δ ⊆ D) (hz : z ∈ ball y δ) :
    Complex.caratheodoryDistOn D y z ≤ ‖z - y‖ / δ := by
  obtain ⟨c, -⟩ := Complex.exists_kobayashiChain_of_ball_subset hδ hball hz
  have htot := (poincareCaratheodoryDistOn_le_kobayashiDistOn (hball (mem_ball_self hδ))
    (hball hz) ⟨c⟩).trans (Complex.kobayashiDistOn_le_artanh_div hδ hball hz)
  exact (Real.artanh_le_artanh_iff
    ⟨by linarith [Complex.caratheodoryDistOn_nonneg (hball (mem_ball_self hδ)) (hball hz)],
      caratheodoryDistOn_lt_one_of_open_conn hD_open hD_conn (hball (mem_ball_self hδ)) (hball hz)⟩
    ⟨by linarith [div_nonneg (norm_nonneg (z - y)) hδ.le],
      (div_lt_one hδ).mpr (by simpa [mem_ball, dist_eq_norm] using hz)⟩).mp htot

private lemma tendsto_eval_of_tendstoUniformlyOn {α β : Type*} [TopologicalSpace α] [MetricSpace β]
    {F : ℕ → α → β} {g : α → β} {s : Set α} {θ : ℕ → ℕ} {z₀ : α} {z : ℕ → α}
    (hunif : TendstoUniformlyOn F g atTop s) (hθ : Tendsto θ atTop atTop) (hg : ContinuousAt g z₀)
    (hz : Tendsto z atTop (𝓝 z₀)) (hmem : ∀ n, z n ∈ s) :
    Tendsto (fun n ↦ F (θ n) (z n)) atTop (𝓝 (g z₀)) :=
  Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      (hθ.eventually (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε)))
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hg.tendsto.comp hz) (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have h1 := hN₁ n (le_of_max_le_left hn) (z n) (hmem n); rw [dist_comm] at h1
    have h2 : dist (g (z n)) (g z₀) < ε / 2 := hN₂ n (le_of_max_le_right hn)
    exact (dist_triangle _ (g (z n)) _).trans_lt (by linarith)

private lemma exists_subseq_tendstoUniformlyOn_unitDisc [ProperSpace E]
    {φ : ℕ → ℂ → E} (hφ_diff : ∀ m, DifferentiableOn ℂ (φ m) (ball (0 : ℂ) 1))
    {B : ℝ} (hφ_bdd : ∀ m, ∀ ζ ∈ ball (0 : ℂ) 1, ‖φ m ζ‖ ≤ B) :
    ∃ (ψ : ℕ → ℕ) (g : ℂ → E), StrictMono ψ ∧ DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      ∀ r : ℝ, 0 < r → r < 1 →
        TendstoUniformlyOn (fun m ↦ φ (ψ m)) g atTop (closedBall (0 : ℂ) r) := by
  let U : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) 1, isOpen_ball⟩
  let rad : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hrad_lt : ∀ k, rad k < 1 := fun k ↦ by
    dsimp [rad]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
  let Uk : ℕ → TopologicalSpace.Opens ℂ := fun k ↦ ⟨ball (0 : ℂ) (rad k), isOpen_ball⟩
  have hcl_sub : ∀ k, closure ((Uk k : Set ℂ)) ⊆ U := fun k ↦
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (hrad_lt k))
  let B' : ℝ := max B 0
  let H : ℕ → TauCeti.boundedHolomorphicFunctions E U := fun m ↦
    TauCeti.BoundedHolomorphicFunctions.of U (φ m) (hφ_diff m) B'
      fun ζ hζ ↦ (hφ_bdd m ζ hζ).trans (le_max_left B 0)
  have hH_mem : ∀ m, H m ∈ closedBall (0 : TauCeti.boundedHolomorphicFunctions E U) B' := fun m ↦ by
    rw [mem_closedBall_zero_iff]; change ‖(H m : U →ᵇ E)‖ ≤ B'
    refine (BoundedContinuousFunction.norm_le (le_max_right B 0)).mpr fun z ↦ ?_
    rw [TauCeti.BoundedHolomorphicFunctions.of_apply]
    exact (hφ_bdd m z.1 z.2).trans (le_max_left B 0)
  let Tk : ∀ k, TauCeti.boundedHolomorphicFunctions E U →L[ℂ]
      TauCeti.boundedHolomorphicFunctions E (Uk k) := fun k ↦
    TauCeti.BoundedHolomorphicFunctions.restrict (subset_closure.trans (hcl_sub k))
  have hK_cpt : IsCompact (Set.pi univ fun k ↦ closure (Tk k '' closedBall 0 B')) :=
    isCompact_univ_pi fun k ↦
      (TauCeti.BoundedHolomorphicFunctions.isCompactOperator_restrict_of_isCompact_closure
        isBounded_ball.isCompact_closure (hcl_sub k)).isCompact_closure_image_closedBall B'
  obtain ⟨g_lim, -, ψ, hψ, hlim⟩ := hK_cpt.tendsto_subseq
    (x := fun m k ↦ Tk k (H m)) fun m k _ ↦ subset_closure ⟨H m, hH_mem m, rfl⟩
  have hunif_k : ∀ k, TendstoUniformlyOn (fun m ↦ φ (ψ m))
      (TauCeti.BoundedHolomorphicFunctions.extend (g_lim k)) atTop (ball (0 : ℂ) (rad k)) := by
    intro k
    have hk_lim : Tendsto (fun m ↦ ((Tk k (H (ψ m)) :
        TauCeti.boundedHolomorphicFunctions E (Uk k)) : Uk k →ᵇ E))
        atTop (𝓝 (g_lim k : Uk k →ᵇ E)) :=
      continuous_subtype_val.continuousAt.tendsto.comp ((continuous_apply k).tendsto _ |>.comp hlim)
    have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hk_lim
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have hL : (fun m (z : Uk k) ↦ φ (ψ m) z.1) =
        fun m (z : Uk k) ↦ ((Tk k (H (ψ m)) : Uk k →ᵇ E) z) := funext fun m ↦ funext fun z ↦
      ((TauCeti.BoundedHolomorphicFunctions.restrict_apply _ (H (ψ m)) z).trans
        (TauCeti.BoundedHolomorphicFunctions.of_apply _ _ _ _ _)).symm
    have hR : (TauCeti.BoundedHolomorphicFunctions.extend (g_lim k) ∘
        (Subtype.val : Uk k → ℂ)) = (g_lim k : Uk k →ᵇ E) :=
      funext fun z ↦ TauCeti.BoundedHolomorphicFunctions.extend_apply (g_lim k) z
    exact hL.symm ▸ hR.symm ▸ hu
  have hidx_lt : ∀ r < (1 : ℝ), r < rad ⌊1 / (1 - r)⌋₊ := fun r hr ↦ by
    let d : ℝ := (⌊1 / (1 - r)⌋₊ : ℝ) + 2
    have hgt : 1 / (1 - r) < d := (Nat.lt_floor_add_one _).trans (by dsimp [d]; linarith)
    have hlt : 1 / d < 1 - r := (div_lt_iff₀ (by positivity : 0 < d)).mpr
      (((div_lt_iff₀ (sub_pos.mpr hr)).mp hgt).trans_eq (mul_comm d (1 - r)))
    dsimp [rad, d] at hlt ⊢; linarith
  let g : ℂ → E := fun ζ ↦ TauCeti.BoundedHolomorphicFunctions.extend (g_lim ⌊1 / (1 - ‖ζ‖)⌋₊) ζ
  have hg_eq : ∀ k, EqOn g (TauCeti.BoundedHolomorphicFunctions.extend (g_lim k))
      (ball (0 : ℂ) (rad k)) := fun k ζ hζ ↦
    tendsto_nhds_unique ((hunif_k ⌊1 / (1 - ‖ζ‖)⌋₊).tendsto_at
      (mem_ball_zero_iff.mpr (hidx_lt ‖ζ‖ ((mem_ball_zero_iff.mp hζ).trans (hrad_lt k)))))
      ((hunif_k k).tendsto_at hζ)
  refine ⟨ψ, g, hψ, fun ζ hζ ↦ ?_, fun r _ hr1 ↦ ?_⟩
  · let k := ⌊1 / (1 - ‖ζ‖)⌋₊
    have hζk : ζ ∈ ball (0 : ℂ) (rad k) :=
      mem_ball_zero_iff.mpr (hidx_lt ‖ζ‖ (mem_ball_zero_iff.mp hζ))
    exact (((TauCeti.BoundedHolomorphicFunctions.differentiableOn_extend
      (g_lim k)).differentiableAt (isOpen_ball.mem_nhds hζk)).congr_of_eventuallyEq
      ((hg_eq k).eventuallyEq_of_mem (isOpen_ball.mem_nhds hζk))).differentiableWithinAt
  · exact ((hunif_k ⌊1 / (1 - r)⌋₊).congr_right (hg_eq _).symm).mono
      (closedBall_subset_ball (hidx_lt r hr1))

/-- Every bounded convex open subset `D` of a finite-dimensional complex normed space `E` is taut
(`IsTautSet D`). -/
theorem isTautSet_of_isBounded_convex [FiniteDimensional ℂ E] {D : Set E}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D) :
    IsTautSet D := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  intro φ hφ; rw [or_iff_not_imp_right]; intro hnot_div; push Not at hnot_div
  obtain ⟨K, hKD, hKcpt, r₀, hr₀_pos, hr₀_lt, hfreq⟩ := hnot_div
  have hfreq' : ∃ᶠ m in atTop, ∃ ζ ∈ closedBall (0 : ℂ) r₀, φ m ζ ∈ K :=
    hfreq.mono fun m hm ↦ by
      obtain ⟨_, ⟨ζ, hζ, rfl⟩, hyK⟩ := Set.not_disjoint_iff.mp hm; exact ⟨ζ, hζ, hyK⟩
  obtain ⟨α, hα, hα_hit⟩ := Filter.extraction_of_frequently_atTop hfreq'
  choose ζ_seq hζ_mem hφ_memK using hα_hit
  obtain ⟨B, hB⟩ := hD_bdd.subset_closedBall (0 : E)
  obtain ⟨ψ, g, hψ, hg_diff, hg_unif⟩ := exists_subseq_tendstoUniformlyOn_unitDisc
    (fun n ↦ (hφ (α n)).1) fun n ζ hζ ↦ by
      simpa [mem_closedBall_zero_iff] using hB ((hφ (α n)).2 hζ)
  obtain ⟨ζ₀, hζ₀_cl, θ, hθ, hζ_tend⟩ := (isCompact_closedBall (0 : ℂ) r₀).tendsto_subseq
    (x := fun k ↦ ζ_seq (ψ k)) fun k ↦ hζ_mem (ψ k)
  have hζ₀_ball : ζ₀ ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr₀_lt hζ₀_cl
  have heval₀ : Tendsto (fun j ↦ φ (α (ψ (θ j))) (ζ_seq (ψ (θ j)))) atTop (𝓝 (g ζ₀)) :=
    tendsto_eval_of_tendstoUniformlyOn (F := fun m ↦ φ (α (ψ m))) (hg_unif r₀ hr₀_pos hr₀_lt)
      hθ.tendsto_atTop (hg_diff.differentiableAt (isOpen_ball.mem_nhds hζ₀_ball)).continuousAt
      hζ_tend fun j ↦ hζ_mem (ψ (θ j))
  have hw₀_D : g ζ₀ ∈ D := hKD (hKcpt.isClosed.mem_of_tendsto heval₀
    (Eventually.of_forall fun j ↦ hφ_memK (ψ (θ j))))
  refine ⟨α ∘ ψ, g, hα.comp hψ, ⟨hg_diff, fun ζ hζ ↦ ?_⟩, hg_unif⟩
  have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  let r_max : ℝ := max ((1 + ‖ζ‖) / 2) r₀
  have hrmax_pos : 0 < r_max := hr₀_pos.trans_le (le_max_right _ _)
  have hrmax_lt : r_max < 1 := max_lt (by linarith) hr₀_lt
  have hx_tend : Tendsto (fun k ↦ φ (α (ψ k)) ζ) atTop (𝓝 (g ζ)) :=
    (hg_unif r_max hrmax_pos hrmax_lt).tendsto_at
      (mem_closedBall_zero_iff.mpr ((by linarith : ‖ζ‖ ≤ (1 + ‖ζ‖) / 2).trans (le_max_left _ _)))
  have hy_tend : Tendsto (fun k ↦ φ (α (ψ k)) ζ₀) atTop (𝓝 (g ζ₀)) :=
    (hg_unif r_max hrmax_pos hrmax_lt).tendsto_at
      (closedBall_subset_closedBall (le_max_right _ _) hζ₀_cl)
  have hgζ_cl : g ζ ∈ closure D :=
    mem_closure_of_tendsto hx_tend (Eventually.of_forall fun k ↦ (hφ (α (ψ k))).2 hζ)
  by_contra hgζ_not
  have hdiv := Complex.tendsto_kobayashiDistOn_atTop_of_mem_frontier hD_open hD_conv
    ⟨hgζ_cl, by rwa [hD_open.interior_eq]⟩ hw₀_D (fun k ↦ (hφ (α (ψ k))).2 hζ) hx_tend
  obtain ⟨δ, hδ_pos, hball_w⟩ := Metric.isOpen_iff.mp hD_open (g ζ₀) hw₀_D
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp
    ((hy_tend.eventually (isOpen_ball.mem_nhds (mem_ball_self (half_pos hδ_pos)))).and
      ((Filter.tendsto_atTop.mp hdiv) (TauCeti.hyperbolicDist ζ ζ₀ + Real.artanh (1 / 2) + 1)))
  obtain ⟨hy_in, hge⟩ := hk₀ k₀ le_rfl
  have hstep1 : Complex.kobayashiDistOn D (φ (α (ψ k₀)) ζ) (φ (α (ψ k₀)) ζ₀) ≤
      TauCeti.hyperbolicDist ζ ζ₀ := by
    obtain ⟨c₀, -⟩ := Complex.exists_kobayashiChain_unitDisc hζ hζ₀_ball
    exact (Complex.kobayashiDistOn_map_le (hφ (α (ψ k₀))).1 (hφ (α (ψ k₀))).2 ⟨c₀⟩).trans_eq
      (Complex.kobayashiDistOn_unitDisc hζ hζ₀_ball)
  have hstep2 : Complex.kobayashiDistOn D (φ (α (ψ k₀)) ζ₀) (g ζ₀) ≤ Real.artanh (1 / 2) := by
    rw [Complex.kobayashiDistOn_comm]
    refine (Complex.kobayashiDistOn_le_artanh_div hδ_pos hball_w
      (ball_subset_ball (half_le_self hδ_pos.le) hy_in)).trans ?_
    have hy_norm : ‖φ (α (ψ k₀)) ζ₀ - g ζ₀‖ < δ / 2 := by simpa [mem_ball, dist_eq_norm] using hy_in
    have hnn : 0 ≤ ‖φ (α (ψ k₀)) ζ₀ - g ζ₀‖ / δ := div_nonneg (norm_nonneg _) hδ_pos.le
    exact Real.artanh_le_artanh (by linarith) (by norm_num)
      ((div_lt_iff₀ hδ_pos).mpr (by linarith)).le
  have htri := Complex.kobayashiDistOn_triangle
    (Complex.nonempty_kobayashiChain_of_isOpen_convex hD_open hD_conv
      ((hφ (α (ψ k₀))).2 hζ) ((hφ (α (ψ k₀))).2 hζ₀_ball))
    (Complex.nonempty_kobayashiChain_of_isOpen_convex hD_open hD_conv
      ((hφ (α (ψ k₀))).2 hζ₀_ball) hw₀_D)
  linarith

private lemma exists_holomorphicDisc_joining [FiniteDimensional ℂ E] {D : Set E}
    (hD : IsLempertDomain D) {z w : E} (hz : z ∈ D) (hw : w ∈ D) :
    ∃ (φ : ℂ → E) (r : ℝ), Complex.IsHolomorphicDisc D φ ∧ r ∈ Ico (0 : ℝ) 1 ∧
      φ 0 = z ∧ φ (r : ℂ) = w := by
  obtain ⟨hD_open, hD_conn, hD_taut, hD_eq⟩ := hD
  let G : Set E := {y ∈ D | ∃ (φ : ℂ → E) (r : ℝ), Complex.IsHolomorphicDisc D φ ∧
    r ∈ Ico (0 : ℝ) 1 ∧ φ 0 = z ∧ φ (r : ℂ) = y}
  have hzG : z ∈ G := ⟨hz, fun _ ↦ z, 0, Complex.isHolomorphicDisc_const hz,
    ⟨le_rfl, zero_lt_one⟩, rfl, rfl⟩
  have hG_open : IsOpen G :=
    isOpen_iff_mem_nhds.mpr fun w₀ ⟨hw₀D, φ₀, r₀, hφ₀, hr₀, hφ₀_0, hφ₀_r⟩ ↦ by
    rcases eq_or_lt_of_le hr₀.1 with rfl | hr₀_pos
    · have hw₀z : w₀ = z := by simpa [hφ₀_0] using hφ₀_r.symm
      subst hw₀z; obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hD_open w₀ hw₀D
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ_pos)] with y hy
      refine ⟨hball hy, ?_⟩
      by_cases hyw : y = w₀
      · subst hyw; exact ⟨fun _ ↦ y, 0, Complex.isHolomorphicDisc_const hw₀D,
          ⟨le_rfl, zero_lt_one⟩, rfl, rfl⟩
      · have hpos : 0 < ‖y - w₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyw)
        have hlt : ‖y - w₀‖ < δ := by simpa [mem_ball, dist_eq_norm] using hy
        let v : E := (δ / ‖y - w₀‖) • (y - w₀)
        have hv_norm : ‖v‖ = δ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hδ_pos hpos),
            div_mul_cancel₀ _ hpos.ne']
        refine ⟨fun ζ ↦ w₀ + ζ • v, ‖y - w₀‖ / δ,
          ⟨((differentiable_const w₀).add (differentiable_id.smul_const v)).differentiableOn,
            fun ζ hζ ↦ hball ?_⟩,
          ⟨div_nonneg hpos.le hδ_pos.le, (div_lt_one hδ_pos).mpr hlt⟩, by simp, ?_⟩
        · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hv_norm]
          nlinarith [mem_ball_zero_iff.mp hζ]
        · simp only [Complex.coe_smul, v, smul_smul]
          rw [show ‖y - w₀‖ / δ * (δ / ‖y - w₀‖) = 1 by field_simp [hδ_pos.ne', hpos.ne'],
            one_smul, add_sub_cancel]
    · let s₀ : ℝ := (1 + r₀) / 2
      have hs₀_gt : r₀ < s₀ := by dsimp [s₀]; linarith [hr₀.2]
      have hs₀_lt : s₀ < 1 := by dsimp [s₀]; linarith [hr₀.2]
      have hs₀_pos : 0 < s₀ := hr₀_pos.trans hs₀_gt
      let t₀ : ℝ := r₀ / s₀
      have ht₀_pos : 0 < t₀ := div_pos hr₀_pos hs₀_pos
      have ht₀_lt : t₀ < 1 := (div_lt_one hs₀_pos).mpr hs₀_gt
      have hK_cpt : IsCompact (φ₀ '' closedBall (0 : ℂ) s₀) :=
        (isCompact_closedBall (0 : ℂ) s₀).image_of_continuousOn
          (hφ₀.1.continuousOn.mono (closedBall_subset_ball hs₀_lt))
      obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric hK_cpt (c := fun _ : Unit ↦ D)
        (fun _ ↦ hD_open) <| by
        rw [iUnion_const]; rintro _ ⟨ζ, hζ, rfl⟩; exact hφ₀.2 (closedBall_subset_ball hs₀_lt hζ)
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (mul_pos ht₀_pos hδ_pos))] with y hy
      have hy_dist : ‖y - w₀‖ < t₀ * δ := by simpa [mem_ball, dist_eq_norm] using hy
      let φ : ℂ → E := fun ξ ↦ φ₀ ((s₀ : ℂ) * ξ) + (ξ / (t₀ : ℂ)) • (y - w₀)
      have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) D := fun ξ hξ ↦ by
        have hξ_lt : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ
        have hsξ : (s₀ : ℂ) * ξ ∈ closedBall (0 : ℂ) s₀ := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs₀_pos.le]
          nlinarith
        obtain ⟨_, hb⟩ := hδ _ (mem_image_of_mem φ₀ hsξ)
        apply hb; rw [mem_ball, dist_eq_norm]
        simp only [φ, add_sub_cancel_left, norm_smul, norm_div, Complex.norm_real,
          Real.norm_of_nonneg ht₀_pos.le]
        rw [div_mul_eq_mul_div, div_lt_iff₀ ht₀_pos]
        exact (mul_le_mul_of_nonneg_right hξ_lt.le (norm_nonneg _)).trans_lt (by linarith)
      have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
        (hφ₀.1.comp (differentiable_id.const_mul (s₀ : ℂ)).differentiableOn fun ξ hξ ↦ by
          rw [mem_ball_zero_iff] at hξ ⊢
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs₀_pos.le]; nlinarith).add
          ((differentiable_id.div_const (t₀ : ℂ)).smul_const (y - w₀)).differentiableOn
      have hφ_t₀ : φ (t₀ : ℂ) = y := by
        have hmul : (s₀ : ℂ) * (t₀ : ℂ) = (r₀ : ℂ) := by
          dsimp [t₀]; push_cast; exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs₀_pos.ne')
        simp [φ, hmul, div_self (Complex.ofReal_ne_zero.mpr ht₀_pos.ne'), hφ₀_r]
      exact ⟨hφ_t₀ ▸ hφ_maps (by rw [mem_ball_zero_iff, Complex.norm_real,
          Real.norm_of_nonneg ht₀_pos.le]; exact ht₀_lt),
        φ, t₀, ⟨hφ_diff, hφ_maps⟩, ⟨ht₀_pos.le, ht₀_lt⟩, by simp [φ, hφ₀_0], hφ_t₀⟩
  have hG_closed : IsClosed (Subtype.val ⁻¹' G : Set D) :=
    IsSeqClosed.isClosed fun y_seq y_lim hy_mem hy_tendsto ↦ by
      have hw_tend : Tendsto (fun m ↦ (y_seq m).1) atTop (𝓝 y_lim.1) :=
        continuous_subtype_val.continuousAt.tendsto.comp hy_tendsto
      have hstep : ∀ m : ℕ, ∃ (φ : ℂ → E) (r : ℝ), Complex.IsHolomorphicDisc D φ ∧
          r ∈ Ico (0 : ℝ) 1 ∧ φ 0 = z ∧ φ (r : ℂ) = (y_seq m).1 ∧
          Real.artanh r < poincareCaratheodoryDistOn D z (y_seq m).1 + 1 := fun m ↦ by
        obtain ⟨-, φ₀, r₀, hφ₀, hr₀, h0, hr⟩ := hy_mem m
        have hlt : Complex.lempertDistOn D z (y_seq m).1 <
            poincareCaratheodoryDistOn D z (y_seq m).1 + 1 := by
          rw [hD_eq z hz (y_seq m).1 (y_seq m).2]; linarith
        rw [Complex.lempertDistOn_def] at hlt
        obtain ⟨_, ⟨φ, r, hφ, hr_mem, hφ0, hφr, rfl⟩, hbd⟩ :=
          flip exists_lt_of_csInf_lt hlt ⟨Real.artanh r₀, φ₀, r₀, hφ₀, hr₀, h0, hr, rfl⟩
        exact ⟨φ, r, hφ, hr_mem, hφ0, hφr, hbd⟩
      choose φ_m r_m hφ_m hr_m hφ0_m hφr_m hbd_m using hstep
      have hc_lt := caratheodoryDistOn_lt_one_of_open_conn hD_open hD_conn hz y_lim.2
      obtain ⟨δ, hδ_pos, hball_y⟩ := Metric.isOpen_iff.mp hD_open y_lim.1 y_lim.2
      let c_mid : ℝ := (1 + Complex.caratheodoryDistOn D z y_lim.1) / 2
      have hc_mid_lt : c_mid < 1 := by dsimp [c_mid]; linarith
      obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hw_tend.eventually (isOpen_ball.mem_nhds
        (mem_ball_self (lt_min hδ_pos (mul_pos hδ_pos (by linarith :
          0 < (1 - Complex.caratheodoryDistOn D z y_lim.1) / 2))))))
      let M_bd : ℝ := Real.artanh c_mid + 1; let R_rad : ℝ := (1 + Real.tanh M_bd) / 2
      have hR_pos : 0 < R_rad := by dsimp [R_rad]; linarith [Real.neg_one_lt_tanh M_bd]
      have hR_lt : R_rad < 1 := by dsimp [R_rad]; linarith [Real.tanh_lt_one M_bd]
      have hr_le : ∀ k : ℕ, r_m (k + m₀) ≤ R_rad := fun k ↦ by
        have hmem_b := hm₀ (k + m₀) (Nat.le_add_left m₀ k)
        have h_step := caratheodoryDistOn_le_norm_div_ball hD_open hD_conn hδ_pos hball_y
          (ball_subset_ball (min_le_left _ _) hmem_b)
        have h_small : ‖(y_seq (k + m₀)).1 - y_lim.1‖ <
            δ * ((1 - Complex.caratheodoryDistOn D z y_lim.1) / 2) := by
          simpa [mem_ball, dist_eq_norm] using ball_subset_ball (min_le_right _ _) hmem_b
        have h_cara_le : Complex.caratheodoryDistOn D z (y_seq (k + m₀)).1 < c_mid := by
          have htri := Complex.caratheodoryDistOn_triangle hz y_lim.2 (y_seq (k + m₀)).2
          have hquo := (div_lt_iff₀ hδ_pos).mpr (by linarith :
            ‖(y_seq (k + m₀)).1 - y_lim.1‖ < ((1 - Complex.caratheodoryDistOn D z y_lim.1) / 2) * δ)
          dsimp [c_mid]; linarith
        have h_art_le : Real.artanh (r_m (k + m₀)) ≤ Real.artanh (Real.tanh M_bd) := by
          rw [Real.artanh_tanh]
          have hp_le := Real.artanh_le_artanh
            (by linarith [Complex.caratheodoryDistOn_nonneg hz (y_seq (k + m₀)).2])
            hc_mid_lt h_cara_le.le
          rw [← poincareCaratheodoryDistOn_def] at hp_le; dsimp [M_bd]; linarith [hbd_m (k + m₀)]
        have ht := (Real.artanh_le_artanh_iff ⟨by linarith [(hr_m (k + m₀)).1], (hr_m (k + m₀)).2⟩
          ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).mp h_art_le
        dsimp [R_rad]; linarith [Real.tanh_lt_one M_bd]
      rcases hD_taut (fun k ↦ φ_m (k + m₀)) (fun k ↦ hφ_m (k + m₀)) with
        ⟨ψ, g, hψ, hg_disc, hg_unif⟩ | hdiv
      · obtain ⟨r_lim, hr_lim_mem, θ, hθ, hr_tend⟩ := isCompact_Icc.tendsto_subseq
          (x := fun k ↦ r_m (ψ k + m₀)) fun k ↦ ⟨(hr_m _).1, hr_le (ψ k)⟩
        have hg0 : g 0 = z := by
          have hunif0 := (hg_unif R_rad hR_pos hR_lt).tendsto_at (mem_closedBall_self hR_pos.le)
          simp only [hφ0_m] at hunif0; exact tendsto_nhds_unique hunif0 tendsto_const_nhds
        have hgr : g (r_lim : ℂ) = y_lim.1 := by
          have heval : Tendsto (fun j ↦ φ_m (ψ (θ j) + m₀) (r_m (ψ (θ j) + m₀) : ℂ))
              atTop (𝓝 (g (r_lim : ℂ))) :=
            tendsto_eval_of_tendstoUniformlyOn (F := fun m ↦ φ_m (ψ m + m₀))
              (hg_unif R_rad hR_pos hR_lt) hθ.tendsto_atTop
              (hg_disc.1.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hR_lt (by
                rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_lim_mem.1]
                exact hr_lim_mem.2)))).continuousAt
              (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tend) fun j ↦ by
                rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (hr_m _).1]
                exact hr_le (ψ (θ j))
          simp_rw [hφr_m] at heval
          exact tendsto_nhds_unique heval
            (hw_tend.comp ((StrictMono.add_const (hψ.comp hθ) m₀).tendsto_atTop))
        exact ⟨y_lim.2, g, r_lim, hg_disc, ⟨hr_lim_mem.1, hr_lim_mem.2.trans_lt hR_lt⟩, hg0, hgr⟩
      · exfalso
        obtain ⟨k, hk⟩ := (hdiv {z} (singleton_subset_iff.mpr hz) isCompact_singleton
          R_rad hR_pos hR_lt).exists
        exact Set.disjoint_left.mp hk ⟨0, mem_closedBall_self hR_pos.le, hφ0_m (k + m₀)⟩ rfl
  have : PreconnectedSpace D := Subtype.preconnectedSpace hD_conn.isPreconnected
  have hG_univ : (Subtype.val ⁻¹' G : Set D) = univ :=
    (isClopen_iff.mp ⟨hG_closed, hG_open.preimage continuous_subtype_val⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨⟨z, hz⟩, hzG⟩)
  exact (show (⟨w, hw⟩ : D) ∈ (Subtype.val ⁻¹' G : Set D) from hG_univ ▸ mem_univ _).2

/-- **Existence of Complex Geodesics in Lempert Domains**: for any two distinct points `z ≠ w` in a
Lempert domain `D ⊆ E` (`[FiniteDimensional ℂ E]`), there exist a holomorphic disc `f : 𝔻 → D`, a
normalized left inverse `F : D → 𝔻`, and `r ∈ (0, 1)` such that `f 0 = z`, `f r = w`, and
`poincareCaratheodoryDistOn D z w = Real.artanh r`. -/
theorem IsLempertDomain.exists_isComplexGeodesic_of_ne [FiniteDimensional ℂ E] {D : Set E}
    (hD : IsLempertDomain D) {z w : E} (hz : z ∈ D) (hw : w ∈ D) (hzw : z ≠ w) :
    ∃ (f : ℂ → E) (F : E → ℂ) (r : ℝ),
      Complex.IsHolomorphicDisc D f ∧ IsNormalizedLeftInverse D f F ∧
      r ∈ Ioo (0 : ℝ) 1 ∧ f 0 = z ∧ f (r : ℂ) = w ∧
      poincareCaratheodoryDistOn D z w = Real.artanh r := by
  obtain ⟨φ₀, r₀, hφ₀, hr₀, hφ₀_0, hφ₀_r⟩ := exists_holomorphicDisc_joining hD hz hw
  obtain ⟨hD_open, hD_conn, hD_taut, hD_eq⟩ := hD
  obtain ⟨F₀, hF₀_diff, hF₀_maps, hF₀_z, hF₀_norm⟩ :=
    Complex.exists_caratheodory_extremal_open hD_open hD_conn.isPreconnected hw hz
  let r : ℝ := Complex.caratheodoryDistOn D z w
  have hr_nn : 0 ≤ r := Complex.caratheodoryDistOn_nonneg hz hw
  have hr_lt : r < 1 := by
    dsimp [r]; rw [Complex.caratheodoryDistOn_comm, ← hF₀_norm]
    exact mem_ball_zero_iff.mp (hF₀_maps hw)
  have hstep : ∀ m : ℕ, ∃ (φ : ℂ → E) (s : ℝ), Complex.IsHolomorphicDisc D φ ∧
      s ∈ Ico (0 : ℝ) 1 ∧ φ 0 = z ∧ φ (s : ℂ) = w ∧
      Real.artanh s < Real.artanh r + 1 / ((m : ℝ) + 1) := fun m ↦ by
    have hlt : Complex.lempertDistOn D z w < Real.artanh r + 1 / ((m : ℝ) + 1) := by
      rw [hD_eq z hz w hw, poincareCaratheodoryDistOn_def]
      linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
    rw [Complex.lempertDistOn_def] at hlt
    obtain ⟨_, ⟨φ, s, hφ, hs, h0, hsr, rfl⟩, hbd⟩ :=
      flip exists_lt_of_csInf_lt hlt ⟨Real.artanh r₀, φ₀, r₀, hφ₀, hr₀, hφ₀_0, hφ₀_r, rfl⟩
    exact ⟨φ, s, hφ, hs, h0, hsr, hbd⟩
  choose φ_m s_m hφ_m hs_m hφ0_m hφs_m hbd_m using hstep
  have hs_ge : ∀ m : ℕ, r ≤ s_m m := fun m ↦ (Real.artanh_le_artanh_iff ⟨by linarith, hr_lt⟩
    ⟨by linarith [(hs_m m).1], (hs_m m).2⟩).mp <| by
      rw [← poincareCaratheodoryDistOn_def, ← hD_eq z hz w hw, Complex.lempertDistOn_def]
      exact csInf_le ⟨0, by rintro _ ⟨_, s, -, hs, -, -, rfl⟩; exact Real.artanh_nonneg hs.1⟩
        ⟨φ_m m, s_m m, hφ_m m, hs_m m, hφ0_m m, hφs_m m, rfl⟩
  have hs_tend : Tendsto s_m atTop (𝓝 r) := by
    have hadd : Tendsto (fun m : ℕ ↦ Real.artanh r + 1 / ((m : ℝ) + 1))
        atTop (𝓝 (Real.artanh r)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := Real.artanh r)).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    have ht := (Real.continuous_tanh.tendsto (Real.artanh r)).comp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
        (fun m ↦ Real.artanh_le_artanh (by linarith) (hs_m m).2 (hs_ge m)) fun m ↦ (hbd_m m).le)
    rw [Real.tanh_artanh ⟨by linarith, hr_lt⟩] at ht
    exact ht.congr fun m ↦ Real.tanh_artanh ⟨by linarith [(hs_m m).1], (hs_m m).2⟩
  let R_rad : ℝ := (1 + r) / 2
  have hR_gt : r < R_rad := by dsimp [R_rad]; linarith
  have hR_lt : R_rad < 1 := by dsimp [R_rad]; linarith
  have hR_pos : 0 < R_rad := hr_nn.trans_lt hR_gt
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hs_tend.eventually (gt_mem_nhds hR_gt))
  rcases hD_taut (fun k ↦ φ_m (k + m₀)) (fun k ↦ hφ_m (k + m₀)) with
    ⟨ψ, f, hψ, hf_disc, hf_unif⟩ | hdiv
  · have hf0 : f 0 = z := by
      have hunif0 := (hf_unif R_rad hR_pos hR_lt).tendsto_at (mem_closedBall_self hR_pos.le)
      simp only [hφ0_m] at hunif0; exact tendsto_nhds_unique hunif0 tendsto_const_nhds
    have hfr : f (r : ℂ) = w := by
      have heval : Tendsto (fun k ↦ φ_m (ψ k + m₀) (s_m (ψ k + m₀) : ℂ)) atTop (𝓝 (f (r : ℂ))) :=
        tendsto_eval_of_tendstoUniformlyOn (F := fun m ↦ φ_m (ψ m + m₀))
          (hf_unif R_rad hR_pos hR_lt) tendsto_id
          (hf_disc.1.differentiableAt (isOpen_ball.mem_nhds (by
            rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_nn]
            exact hr_lt))).continuousAt
          (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (hs_tend.comp ((StrictMono.add_const hψ m₀).tendsto_atTop)))
          fun k ↦ by
            rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (hs_m _).1]
            exact (hm₀ (ψ k + m₀) (Nat.le_add_left m₀ _)).le
      simp_rw [hφs_m] at heval; exact tendsto_nhds_unique heval tendsto_const_nhds
    have hr_pos : 0 < r := (eq_or_lt_of_le hr_nn).resolve_left fun h0 ↦
      hzw (by rw [← hf0, ← hfr, ← h0, Complex.ofReal_zero])
    have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_nn]; exact hr_lt
    obtain ⟨c, hc_norm, hc_eq⟩ := Complex.eqOn_mul_of_norm_eq_of_mapsTo_unitDisc
      (hF₀_diff.comp hf_disc.1 hf_disc.2) (hF₀_maps.comp hf_disc.2) (by simp [hf0, hF₀_z]) hr_ball
      (Complex.ofReal_ne_zero.mpr hr_pos.ne') (by
        simp only [Function.comp_apply, hfr, hF₀_norm, Complex.caratheodoryDistOn_comm D w z,
          Complex.norm_real, Real.norm_of_nonneg hr_nn]; rfl)
    refine ⟨f, fun y ↦ c⁻¹ * F₀ y, r, hf_disc, ⟨hF₀_diff.const_mul c⁻¹,
      fun y hy ↦ by rw [mem_ball_zero_iff]; simpa [norm_mul, hc_norm] using
        mem_ball_zero_iff.mp (hF₀_maps hy),
      fun ζ hζ ↦ by change c⁻¹ * (F₀ ∘ f) ζ = ζ
                    rw [hc_eq hζ, inv_mul_cancel_left₀ (fun h ↦ by simp [h] at hc_norm)]⟩,
      ⟨hr_pos, hr_lt⟩, hf0, hfr, rfl⟩
  · exfalso; obtain ⟨k, hk⟩ := (hdiv {z} (singleton_subset_iff.mpr hz) isCompact_singleton
      R_rad hR_pos hR_lt).exists
    exact Set.disjoint_left.mp hk ⟨0, mem_closedBall_self hR_pos.le, hφ0_m (k + m₀)⟩ rfl

/-- On any Lempert domain `D` (`[FiniteDimensional ℂ E]`), `Complex.kobayashiDistOn D z w =
poincareCaratheodoryDistOn D z w` and `poincareCaratheodoryDistOn D z w = 0 ↔ z = w`. -/
theorem IsLempertDomain.poincareCaratheodoryDistOn_eq_zero_iff [FiniteDimensional ℂ E]
    {D : Set E} (hD : IsLempertDomain D) {z w : E} (hz : z ∈ D) (hw : w ∈ D) :
    Complex.kobayashiDistOn D z w = poincareCaratheodoryDistOn D z w ∧
      (poincareCaratheodoryDistOn D z w = 0 ↔ z = w) := by
  obtain ⟨φ₀, r₀, hφ₀, ⟨hr₀_nn, hr₀_lt⟩, h0, hr⟩ := exists_holomorphicDisc_joining hD hz hw
  refine ⟨le_antisymm ((Complex.kobayashiDistOn_le_lempertDistOn
      ⟨φ₀, r₀, hφ₀, ⟨hr₀_nn, hr₀_lt⟩, h0, hr⟩).trans_eq (hD.2.2.2 z hz w hw))
    (poincareCaratheodoryDistOn_le_kobayashiDistOn hz hw
      ⟨h0 ▸ hr ▸ Complex.KobayashiChain.single ⟨φ₀, r₀, hφ₀, hr₀_nn, hr₀_lt⟩⟩),
    ⟨fun h0' ↦ ?_, fun h ↦ by subst h; simp [poincareCaratheodoryDistOn_def]⟩⟩
  by_contra hne
  obtain ⟨-, -, r, -, -, ⟨hr_pos, hr_lt⟩, -, -, hdist⟩ :=
    hD.exists_isComplexGeodesic_of_ne hz hw hne
  rcases Real.artanh_eq_zero_iff.mp (h0' ▸ hdist).symm with h | h | h <;> linarith

end GeodesicsAndLempert

/-! ### 4. Weak Total Geodesicity, One-Dimensional Retracts, Extension Sets, and Left Inverses -/

section RetractGeodesicsAndLempert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- If `R` is a holomorphic retraction on `D` and `f : 𝔻 → D` is a complex geodesic joining two
distinct points of `R '' D`, then `R ∘ f` is a complex geodesic in `D` lying inside `R '' D` and
sharing the same left inverse `F`. -/
theorem IsHolomorphicRetraction.comp_isComplexGeodesic {D : Set E} {R : E → E}
    (hR : IsHolomorphicRetraction D R) {f : ℂ → E} {F : E → ℂ}
    (hf : Complex.IsHolomorphicDisc D f) (hF : IsLeftInverse D f F)
    {ζ₁ ζ₂ : ℂ} (hζ₁ : ζ₁ ∈ ball (0 : ℂ) 1) (hζ₂ : ζ₂ ∈ ball (0 : ℂ) 1) (hζ_ne : ζ₁ ≠ ζ₂)
    (hw₁ : f ζ₁ ∈ R '' D) (hw₂ : f ζ₂ ∈ R '' D) :
    Complex.IsHolomorphicDisc D (R ∘ f) ∧ IsLeftInverse D (R ∘ f) F ∧
      (R ∘ f) '' ball (0 : ℂ) 1 ⊆ R '' D ∧ (R ∘ f) ζ₁ = f ζ₁ ∧ (R ∘ f) ζ₂ = f ζ₂ := by
  obtain ⟨-, -, hid⟩ := hR.image_eq_fixedPointsOn
  have hRf_disc : Complex.IsHolomorphicDisc D (R ∘ f) := hf.comp_map hR.1 hR.2.1
  have hRf_ζ₁ : (R ∘ f) ζ₁ = f ζ₁ := hid hw₁
  have hRf_ζ₂ : (R ∘ f) ζ₂ = f ζ₂ := hid hw₂
  have hFRf_diff := hF.1.comp hRf_disc.1 hRf_disc.2
  have hFRf_maps := hF.2.1.comp hRf_disc.2
  have heq_FRf : TauCeti.pseudoHyperbolicExpr ((F ∘ (R ∘ f)) ζ₁) ((F ∘ (R ∘ f)) ζ₂) =
      TauCeti.pseudoHyperbolicExpr ζ₁ ζ₂ := by
    change TauCeti.pseudoHyperbolicExpr (F ((R ∘ f) ζ₁)) (F ((R ∘ f) ζ₂)) = _
    rw [hRf_ζ₁, hRf_ζ₂, ← Complex.caratheodoryDistOn_unitDisc (hF.2.1 (hf.2 hζ₁))
      (hF.2.1 (hf.2 hζ₂)), show F (f ζ₁) = (F ∘ f) ζ₁ from rfl, show F (f ζ₂) = (F ∘ f) ζ₂ from rfl,
      Complex.caratheodoryDistOn_of_isBiholomorphicOn hF.2.2 hζ₁ hζ₂,
      Complex.caratheodoryDistOn_unitDisc hζ₁ hζ₂]
  obtain ⟨g_inv, hg_diff, hg_maps, hleft, hright⟩ :=
    TauCeti.exists_differentiableOn_mapsTo_invOn_of_pseudoHyperbolicExpr_map_eq
      hFRf_diff hFRf_maps hζ₁ hζ₂ hζ_ne heq_FRf
  exact ⟨hRf_disc, ⟨hF.1, hF.2.1,
      Complex.IsBiholomorphicOn.of_inv hFRf_diff hg_diff hFRf_maps hg_maps hleft hright⟩,
    fun _ ⟨ζ, hζ, h⟩ ↦ h ▸ mem_image_of_mem R (hf.2 hζ), hRf_ζ₁, hRf_ζ₂⟩

/-- Any two distinct points `w ≠ z` of a holomorphic retract `V` of a Lempert domain `D`
(`[FiniteDimensional ℂ E]`) are joined by a complex geodesic in `D` whose image lies in `V`. -/
theorem IsHolomorphicRetract.exists_isComplexGeodesic_of_ne [FiniteDimensional ℂ E]
    {D V : Set E} (hD : IsLempertDomain D) (hV : IsHolomorphicRetract D V)
    {w z : E} (hw : w ∈ V) (hz : z ∈ V) (hwz : w ≠ z) :
    ∃ (f : ℂ → E) (r : ℝ), IsComplexGeodesic D f ∧ r ∈ Ioo (0 : ℝ) 1 ∧
      f '' ball (0 : ℂ) 1 ⊆ V ∧ f 0 = w ∧ f (r : ℂ) = z ∧
      poincareCaratheodoryDistOn D w z = Real.artanh r := by
  obtain ⟨R, hR, rfl⟩ := hV; have hsub := hR.image_eq_fixedPointsOn.2.1
  obtain ⟨f₀, F₀, r, hf₀_disc, hF₀_norm, hr_mem, hf₀_0, hf₀_r, hdist⟩ :=
    hD.exists_isComplexGeodesic_of_ne (hsub hw) (hsub hz) hwz
  have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_mem.1.le]; exact hr_mem.2
  obtain ⟨hRf_disc, hRf_inv, hRf_im, hRf_0, hRf_r⟩ := hR.comp_isComplexGeodesic hf₀_disc
    hF₀_norm.isLeftInverse (mem_ball_self zero_lt_one) hr_ball
    (Complex.ofReal_ne_zero.mpr hr_mem.1.ne').symm (hf₀_0 ▸ hw) (hf₀_r ▸ hz)
  exact ⟨R ∘ f₀, r, ⟨hRf_disc, F₀, hRf_inv⟩, hr_mem, hRf_im,
    hRf_0.trans hf₀_0, hRf_r.trans hf₀_r, hdist⟩

/-- A holomorphic retract `V` of a Lempert domain `D` (`[FiniteDimensional ℂ E]`) satisfies
`IsWeaklyTotallyGeodesic D V` if and only if `V.Nontrivial`. -/
theorem IsHolomorphicRetract.isWeaklyTotallyGeodesic_iff_nontrivial [FiniteDimensional ℂ E]
    {D V : Set E} (hD : IsLempertDomain D) (hV : IsHolomorphicRetract D V) :
    IsWeaklyTotallyGeodesic D V ↔ V.Nontrivial := by
  constructor
  · rintro ⟨-, hgeo⟩; obtain ⟨w₀, hw₀⟩ := (hV.isConnected hD.2.1).nonempty
    obtain ⟨f, hf_geo, hf_sub, -, -⟩ := hgeo w₀ hw₀ w₀ hw₀
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    exact ⟨f 0, hf_sub (mem_image_of_mem f h0), f (1 / 2), hf_sub (mem_image_of_mem f hhalf),
      fun heq ↦ (by norm_num : (0 : ℂ) ≠ 1 / 2) (hf_geo.injOn h0 hhalf heq)⟩
  · intro hnt; refine ⟨hV.subset, fun w hw z hz ↦ ?_⟩
    by_cases hwz : w = z
    · subst hwz; obtain ⟨z', hz', hne⟩ := hnt.exists_ne w
      obtain ⟨f, -, hf_geo, -, hf_im, hf0, -, -⟩ :=
        hV.exists_isComplexGeodesic_of_ne hD hw hz' hne.symm
      exact ⟨f, hf_geo, hf_im, ⟨0, mem_ball_self zero_lt_one, hf0⟩,
        ⟨0, mem_ball_self zero_lt_one, hf0⟩⟩
    · obtain ⟨f, r, hf_geo, hr, hf_im, hf0, hfr, -⟩ :=
        hV.exists_isComplexGeodesic_of_ne hD hw hz hwz
      exact ⟨f, hf_geo, hf_im, ⟨0, mem_ball_self zero_lt_one, hf0⟩,
        ⟨(r : ℂ), by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
                     exact hr.2, hfr⟩⟩

/-- Every positive-dimensional (`1 ≤ k`) holomorphic retract `V` of a Lempert domain `D` is weakly
totally geodesic (`IsWeaklyTotallyGeodesic D V`). -/
theorem IsHolomorphicRetract.isWeaklyTotallyGeodesic_of_pos_dim [FiniteDimensional ℂ E]
    {k : ℕ} (hk : 1 ≤ k) {D V : Set E} (hD : IsLempertDomain D)
    (hV : IsHolomorphicRetract D V) (hsub : IsComplexSubmanifold k V) :
    IsWeaklyTotallyGeodesic D V := by
  rw [hV.isWeaklyTotallyGeodesic_iff_nontrivial hD]
  by_contra hnot; rw [Set.not_nontrivial_iff] at hnot
  obtain ⟨w₀, hw₀⟩ := hsub.1.nonempty
  have hsing : V = {w₀} := Subset.antisymm (fun x hx ↦ hnot hx hw₀) (singleton_subset_iff.mpr hw₀)
  have hsub0 : IsComplexSubmanifold 0 V := by
    obtain ⟨hconn, n, L, -⟩ := hsub
    exact ⟨hconn, n, L, hsing ▸ image_singleton (f := L) (a := w₀) ▸
      TauCeti.isAnalyticSubmanifold_singleton (L w₀)⟩
  have hk0 : k = 0 := IsComplexSubmanifold.dim_unique hsub hsub0; omega

/-- No singleton `{w₀}` satisfies `IsWeaklyTotallyGeodesic D {w₀}`. -/
theorem not_isWeaklyTotallyGeodesic_singleton (D : Set E) (w₀ : E) :
    ¬ IsWeaklyTotallyGeodesic D {w₀} := by
  rintro ⟨-, hgeo⟩; obtain ⟨f, hf_geo, hf_im, -, -⟩ := hgeo w₀ rfl w₀ rfl
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have h1 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  exact (by norm_num : (0 : ℂ) ≠ 1 / 2) (hf_geo.injOn h0 h1
    ((mem_singleton_iff.mp (hf_im (mem_image_of_mem f h0))).trans
      (mem_singleton_iff.mp (hf_im (mem_image_of_mem f h1))).symm))

/-- **One-Dimensional Holomorphic Retracts of Lempert Domains are Complex Geodesics**: if `D ⊆ E`
(`[FiniteDimensional ℂ E]`) is a Lempert domain and `V` is a `1`-dimensional holomorphic retract
of `D`, then `V = f '' ball (0 : ℂ) 1` for some complex geodesic `f` in `D`. -/
theorem IsHolomorphicRetract.exists_isComplexGeodesic_eq [FiniteDimensional ℂ E]
    {D V : Set E} (hD : IsLempertDomain D) (hV : IsHolomorphicRetract D V)
    (hV_dim : IsComplexSubmanifold 1 V) :
    ∃ f : ℂ → E, IsComplexGeodesic D f ∧ f '' ball (0 : ℂ) 1 = V := by
  have hwtg := hV.isWeaklyTotallyGeodesic_of_pos_dim le_rfl hD hV_dim
  obtain ⟨w₀, hw₀⟩ := hV_dim.1.nonempty
  obtain ⟨f₀, ⟨hf₀_disc, F₀, hF₀_inv⟩, hf₀_im, -, -⟩ := hwtg.2 w₀ hw₀ w₀ hw₀
  obtain ⟨a, -, hF_norm⟩ := hF₀_inv.exists_automorphism_normalized
  let F := a ∘ F₀; have hf₀_geo : IsComplexGeodesic D f₀ := ⟨hf₀_disc, F, hF_norm.isLeftInverse⟩
  let S : Set E := f₀ '' ball (0 : ℂ) 1
  refine ⟨f₀, hf₀_geo, ?_⟩
  have hS_eq : S = {x ∈ V | f₀ (F x) = x} := Subset.antisymm
    (by rintro _ ⟨ζ, hζ, rfl⟩; exact ⟨hf₀_im (mem_image_of_mem f₀ hζ),
      by change f₀ ((F ∘ f₀) ζ) = f₀ ζ; rw [hF_norm.2.2 hζ]; rfl⟩)
    (fun x ⟨hxV, hfx⟩ ↦ ⟨F x, hF_norm.2.1 (hV.subset hxV), hfx⟩)
  have hS_closed : IsClosed (Subtype.val ⁻¹' S : Set V) := by
    rw [show (Subtype.val ⁻¹' S : Set V) = {x : V | f₀ (F x.1) = x.1} by ext x; simp [hS_eq]]
    have hF_cont : Continuous (fun x : V ↦ F x.1) :=
      hF_norm.1.continuousOn.comp_continuous continuous_subtype_val fun x ↦ hV.subset x.2
    exact isClosed_eq
      (hf₀_disc.1.continuousOn.comp_continuous hF_cont fun x ↦ hF_norm.2.1 (hV.subset x.2))
      continuous_subtype_val
  have hS_open : IsOpen (Subtype.val ⁻¹' S : Set V) := by
    obtain ⟨-, n, L, hSV⟩ := hV_dim
    rw [isOpen_iff_mem_nhds]; rintro ⟨x, hxV⟩ ⟨ζ₀, hζ₀, rfl⟩
    obtain ⟨e, hxe, he⟩ := hSV.exists_isAnalyticChart (L (f₀ ζ₀)) (mem_image_of_mem L hxV)
    let U_disc : Set ℂ := ball (0 : ℂ) 1 ∩ (L ∘ f₀) ⁻¹' e.source
    have hU_open : IsOpen U_disc :=
      (L.continuous.comp_continuousOn hf₀_disc.1.continuousOn).isOpen_inter_preimage
        isOpen_ball e.open_source
    let π₀ : (Fin n → ℂ) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (0 : Fin 1)).comp (TauCeti.firstCoords ℂ n 1)
    let g : ℂ → ℂ := fun ζ ↦ π₀ (e (L (f₀ ζ)))
    have hg_diff : DifferentiableOn ℂ g U_disc := fun ζ hζ ↦
      (π₀.differentiableAt.comp _ ((he.analyticOnNhd _ hζ.2).differentiableAt.comp _
        (L.differentiableAt.comp _
          (hf₀_disc.1.differentiableAt (isOpen_ball.mem_nhds hζ.1))))).differentiableWithinAt
    have hg_inj : InjOn g U_disc := fun ζ₁ hζ₁ ζ₂ hζ₂ hgeq ↦ by
      have hfc : TauCeti.firstCoords ℂ n 1 (e (L (f₀ ζ₁))) =
          TauCeti.firstCoords ℂ n 1 (e (L (f₀ ζ₂))) := by ext i; rw [Fin.eq_zero i]; exact hgeq
      have hLf : L (f₀ ζ₁) = L (f₀ ζ₂) := by
        rw [← he.symm_firstCoords_firstCoords_apply (show L (f₀ ζ₁) ∈ e.source from hζ₁.2)
            (mem_image_of_mem L (hf₀_im (mem_image_of_mem f₀ hζ₁.1))), hfc,
          he.symm_firstCoords_firstCoords_apply (show L (f₀ ζ₂) ∈ e.source from hζ₂.2)
            (mem_image_of_mem L (hf₀_im (mem_image_of_mem f₀ hζ₂.1)))]
      exact hf₀_geo.injOn hζ₁.1 hζ₂.1 (L.injective hLf)
    have hg_open : IsOpen (g '' U_disc) :=
      TauCeti.isOpen_image_of_differentiableOn_of_injOn hU_open hg_diff hg_inj
    let N_amb : Set E := L ⁻¹' (e.source ∩ e ⁻¹' (π₀ ⁻¹' (g '' U_disc)))
    have hN_open : IsOpen N_amb :=
      (e.isOpen_inter_preimage (hg_open.preimage π₀.continuous)).preimage L.continuous
    filter_upwards [(hN_open.preimage continuous_subtype_val).mem_nhds
      ⟨hxe, mem_image_of_mem g ⟨hζ₀, hxe⟩⟩] with y hy
    obtain ⟨ζ, hζ, hgζ⟩ := hy.2
    have hfc : TauCeti.firstCoords ℂ n 1 (e (L (f₀ ζ))) =
        TauCeti.firstCoords ℂ n 1 (e (L y.1)) := by ext i; rw [Fin.eq_zero i]; exact hgζ
    have hLy : L (f₀ ζ) = L y.1 := by
      rw [← he.symm_firstCoords_firstCoords_apply (show L (f₀ ζ) ∈ e.source from hζ.2)
          (mem_image_of_mem L (hf₀_im (mem_image_of_mem f₀ hζ.1))), hfc,
        he.symm_firstCoords_firstCoords_apply hy.1 (mem_image_of_mem L y.2)]
    exact ⟨ζ, hζ.1, L.injective hLy⟩
  have : PreconnectedSpace V := Subtype.preconnectedSpace hV_dim.1.isPreconnected
  have hS_univ : (Subtype.val ⁻¹' S : Set V) = univ :=
    (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨⟨f₀ 0, hf₀_im (mem_image_of_mem f₀ (mem_ball_self zero_lt_one))⟩,
        0, mem_ball_self zero_lt_one, rfl⟩)
  exact Subset.antisymm hf₀_im fun y hy ↦ show (⟨y, hy⟩ : V) ∈ _ from hS_univ ▸ mem_univ _

/-- Precomposing an intrinsic holomorphic function on `R '' D` with a holomorphic retraction `R`
on an open set `D` produces an ambient holomorphic function on `D`. -/
theorem HolomorphicOnSubmanifold.comp_retraction {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {k : ℕ} {D : Set E} (hD : IsOpen D) {R : E → E}
    (hR : IsHolomorphicRetraction D R) {f : E → F}
    (hf : HolomorphicOnSubmanifold k f (R '' D)) :
    DifferentiableOn ℂ (f ∘ R) D := by
  intro z hz; obtain ⟨n, L, hfL⟩ := hf
  obtain ⟨U, hU, hLRz_U, g, hg_an, hfg⟩ :=
    hfL.exists_analyticAt_eqOn (mem_image_of_mem L (mem_image_of_mem R hz))
  have hR_at : DifferentiableAt ℂ R z := hR.1.differentiableAt (hD.mem_nhds hz)
  have hnhds : D ∩ (L ∘ R) ⁻¹' U ∈ 𝓝 z := Filter.inter_mem (hD.mem_nhds hz)
    ((L.continuous.continuousAt.comp hR_at.continuousAt).preimage_mem_nhds (hU.mem_nhds hLRz_U))
  have hev : f ∘ R =ᶠ[𝓝 z] g ∘ L ∘ R := Filter.eventually_of_mem hnhds fun x hx ↦ by
    simpa [Function.comp_apply] using hfg ⟨mem_image_of_mem L (mem_image_of_mem R hx.1), hx.2⟩
  exact ((hg_an.differentiableAt.comp z (L.differentiableAt.comp z hR_at)).congr_of_eventuallyEq
    hev).differentiableWithinAt

/-- Every holomorphic retract `M` of an open set `D` is a norm-preserving bounded holomorphic
extension set (`IsExtensionSet k D M`), via `F = f ∘ R`. -/
theorem IsHolomorphicRetract.isExtensionSet {k : ℕ} {D M : Set E} (hD : IsOpen D)
    (hM : IsHolomorphicRetract D M) : IsExtensionSet k D M := by
  obtain ⟨R, hR, rfl⟩ := hM; obtain ⟨-, hsub, hid⟩ := hR.image_eq_fixedPointsOn
  exact ⟨hsub, fun f hf _ ↦ ⟨f ∘ R, hf.comp_retraction hD hR,
    fun w hw ↦ by simp [Function.comp_apply, hid hw],
    congrArg sSup (image_comp (fun w ↦ ‖f w‖) R D)⟩⟩

/-- On any `k`-dimensional holomorphic retract `M` of an open set `D`,
`submanifoldCaratheodoryDist k M` agrees with `poincareCaratheodoryDistOn D`, and
`Complex.lempertDistOn M` agrees with `Complex.lempertDistOn D`. -/
theorem IsHolomorphicRetract.submanifoldCaratheodory_and_lempert_eq
    {k : ℕ} {D M : Set E} (hD : IsOpen D) (hM : IsHolomorphicRetract D M)
    (hM_sub : IsComplexSubmanifold k M) {z w : E} (hz : z ∈ M) (hw : w ∈ M) :
    submanifoldCaratheodoryDist k M z w = poincareCaratheodoryDistOn D z w ∧
      Complex.lempertDistOn M z w = Complex.lempertDistOn D z w := by
  obtain ⟨R, hR, rfl⟩ := hM; obtain ⟨-, hsub, hid⟩ := hR.image_eq_fixedPointsOn
  refine ⟨?_, ?_⟩
  · rw [submanifoldCaratheodoryDist_def, poincareCaratheodoryDistOn_def,
      Complex.caratheodoryDistOn_def]
    congr 2; ext r; simp only [mem_ofPred_eq]; exact ⟨
      by rintro ⟨F, hF_holo, hF_maps, rfl⟩
         exact ⟨F ∘ R, hF_holo.comp_retraction hD hR,
           fun x hx ↦ hF_maps (mem_image_of_mem R hx), by simp [hid hz, hid hw]⟩,
      by rintro ⟨G, hG_diff, hG_maps, rfl⟩
         exact ⟨G, DifferentiableOn.holomorphicOnSubmanifold hD hsub hM_sub hG_diff,
           hG_maps.mono_left hsub, rfl⟩⟩
  · rw [Complex.lempertDistOn_def, Complex.lempertDistOn_def]
    congr 1; ext d; simp only [mem_ofPred_eq]; exact ⟨
      by rintro ⟨φ, r, hφ, hr, h0, h1, rfl⟩
         exact ⟨φ, r, ⟨hφ.1, hφ.2.mono_right hsub⟩, hr, h0, h1, rfl⟩,
      by rintro ⟨φ, r, hφ, hr, h0, h1, rfl⟩
         exact ⟨R ∘ φ, r, ⟨hR.1.comp hφ.1 hφ.2, fun ζ hζ ↦ mem_image_of_mem R (hφ.2 hζ)⟩,
           hr, by simp [h0, hid hz], by simp [h1, hid hw], rfl⟩⟩

/-- Every holomorphic retract `M` of a taut set `D` is taut (`IsTautSet M`). -/
theorem IsHolomorphicRetract.isTautSet {D M : Set E} (hD : IsTautSet D)
    (hM : IsHolomorphicRetract D M) : IsTautSet M := by
  obtain ⟨R, hR, rfl⟩ := hM; obtain ⟨hfix, hsub, -⟩ := hR.image_eq_fixedPointsOn
  intro φ hφ
  rcases hD φ (fun m ↦ ⟨(hφ m).1, (hφ m).2.mono_right hsub⟩) with
    ⟨ψ, g, hψ, hg_disc, hg_unif⟩ | hdiv
  · refine Or.inl ⟨ψ, g, hψ, ⟨hg_disc.1, fun ζ hζ ↦ ?_⟩, hg_unif⟩
    have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    let r : ℝ := (1 + ‖ζ‖) / 2
    have htend : Tendsto (fun m ↦ φ (ψ m) ζ) atTop (𝓝 (g ζ)) :=
      (hg_unif r (by dsimp [r]; linarith [norm_nonneg ζ]) (by dsimp [r]; linarith)).tendsto_at
        (by rw [mem_closedBall_zero_iff]; dsimp [r]; linarith)
    have hR_tend : Tendsto (fun m ↦ R (φ (ψ m) ζ)) atTop (𝓝 (R (g ζ))) :=
      (hR.1.continuousOn (g ζ) (hg_disc.2 hζ)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨htend, Eventually.of_forall fun m ↦ hsub ((hφ (ψ m)).2 hζ)⟩)
    simp_rw [show ∀ m, R (φ (ψ m) ζ) = φ (ψ m) ζ from fun m ↦
      ((hfix ▸ (hφ (ψ m)).2 hζ : φ (ψ m) ζ ∈ fixedPointsOn D R)).2] at hR_tend
    rw [hfix]; exact ⟨hg_disc.2 hζ, tendsto_nhds_unique hR_tend htend⟩
  · exact Or.inr fun K hKM hKcpt r hr0 hr1 ↦ hdiv K (hKM.trans hsub) hKcpt r hr0 hr1

/-- **Holomorphic Retracts of Lempert Domains are Lempert Submanifolds**: every `k`-dimensional
holomorphic retract `M` of a Lempert domain `D ⊆ E` satisfies `IsLempertSubmanifold k M`. -/
theorem IsHolomorphicRetract.isLempertSubmanifold
    {k : ℕ} {D M : Set E} (hD : IsLempertDomain D) (hM : IsHolomorphicRetract D M)
    (hM_sub : IsComplexSubmanifold k M) : IsLempertSubmanifold k M := by
  refine ⟨hM_sub, hM.isTautSet hD.2.2.1, fun z hz w hw ↦ ?_⟩
  obtain ⟨hcara, hlemp⟩ := hM.submanifoldCaratheodory_and_lempert_eq hD.1 hM_sub hz hw
  have hsub := hM.subset; rw [hlemp, hcara, hD.2.2.2 z (hsub hz) w (hsub hw)]

/-- **Uniqueness of Normalized Left Inverse Forces $F \circ R = F$**: if `R` is a holomorphic
retraction on `D`, `f` is a holomorphic disc in `D` with image inside `R '' D`, and `F` is the
unique normalized left inverse of `f` on `D`, then `EqOn (F ∘ R) F D`. -/
theorem eqOn_comp_retraction_of_unique_normalizedLeftInverse {D : Set E} {R : E → E}
    (hR : IsHolomorphicRetraction D R) {f : ℂ → E} {F : E → ℂ}
    (hf_im : f '' ball (0 : ℂ) 1 ⊆ R '' D) (hF : IsNormalizedLeftInverse D f F)
    (huniq : ∀ G : E → ℂ, IsNormalizedLeftInverse D f G → EqOn G F D) :
    EqOn (F ∘ R) F D := by
  obtain ⟨-, -, hid⟩ := hR.image_eq_fixedPointsOn
  refine huniq (F ∘ R) ⟨hF.1.comp hR.1 hR.2.1, hF.2.1.comp hR.2.1, fun ζ hζ ↦ ?_⟩
  change F (R (f ζ)) = ζ; rw [hid (hf_im (mem_image_of_mem f hζ))]; exact hF.2.2 hζ

/-- **Uniqueness of Left Inverse up to Disc Automorphisms Forces $F \circ R = F$**: if every left
inverse `G` of `f` on `D` has the form `a ∘ F` for a biholomorphic automorphism `a` of
`ball (0 : ℂ) 1`, and `f '' ball (0 : ℂ) 1 ⊆ R '' D`, then `EqOn (F ∘ R) F D`. -/
theorem eqOn_comp_retraction_of_unique_leftInverse {D : Set E} {R : E → E}
    (hR : IsHolomorphicRetraction D R) {f : ℂ → E} {F : E → ℂ}
    (hf_im : f '' ball (0 : ℂ) 1 ⊆ R '' D) (hF : IsLeftInverse D f F)
    (huniq : ∀ G : E → ℂ, IsLeftInverse D f G →
      ∃ a : ℂ → ℂ, Complex.IsBiholomorphicOn a (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
        EqOn G (a ∘ F) D) :
    EqOn (F ∘ R) F D := by
  obtain ⟨-, hsub, hid⟩ := hR.image_eq_fixedPointsOn
  have heq_f : EqOn ((F ∘ R) ∘ f) (F ∘ f) (ball (0 : ℂ) 1) := fun ζ hζ ↦ by
    change F (R (f ζ)) = F (f ζ); rw [hid (hf_im (mem_image_of_mem f hζ))]; rfl
  obtain ⟨hFf_d, hFf_bij, g, hg_d, hleft, hright⟩ := Complex.isBiholomorphicOn_iff.mp hF.2.2
  have hFR_inv : IsLeftInverse D f (F ∘ R) := ⟨hF.1.comp hR.1 hR.2.1, hF.2.1.comp hR.2.1,
    Complex.isBiholomorphicOn_iff.mpr ⟨hFf_d.congr heq_f, hFf_bij.congr heq_f.symm, g, hg_d,
      fun ζ hζ ↦ by rw [heq_f hζ]; exact hleft hζ, fun w hw ↦ by
        obtain ⟨ζ, hζ, rfl⟩ := hFf_bij.surjOn hw
        have hgz : g ((F ∘ f) ζ) ∈ ball (0 : ℂ) 1 := by rw [hleft hζ]; exact hζ
        change ((F ∘ R) ∘ f) (g ((F ∘ f) ζ)) = (F ∘ f) ζ; rw [heq_f hgz]; exact hright hw⟩⟩
  obtain ⟨a, -, ha_eq⟩ := huniq (F ∘ R) hFR_inv
  have ha_id : EqOn a id (ball (0 : ℂ) 1) := fun w hw ↦ by
    obtain ⟨ζ, hζ, rfl⟩ := hFf_bij.surjOn hw
    have hfζ_M : f ζ ∈ R '' D := hf_im (mem_image_of_mem f hζ)
    simpa [Function.comp_apply, hid hfζ_M] using (ha_eq (hsub hfζ_M)).symm
  exact fun z hz ↦ (ha_eq hz).trans (ha_id (hF.2.1 hz))

end RetractGeodesicsAndLempert

end Papers.arxiv_2406_18396
