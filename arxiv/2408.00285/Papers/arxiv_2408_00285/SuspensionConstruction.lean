module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Liang, Xiankun Ren, Wenxiang Sun,
   Edson Vargas, "On the phenomenon of topological chaos and statistical triviality",
   arXiv:2408.00285, https://arxiv.org/abs/2408.00285, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129229. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00285.Defs
public import Papers.arxiv_2408_00285.MinimalBallBound
public import Papers.arxiv_2408_00285.SmoothBump
public import Papers.arxiv_2408_00285.TimeReparam
public import TauCeti.Geometry.Manifold.Instances.MappingTorus
public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import TauCeti.Geometry.Manifold.VectorField.MappingTorus
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Metrizable.Urysohn
import Papers.arxiv_2408_00285.AttractingCenter
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.MappingTorus.LocalProduct

/-!
# Smooth Suspension Manifolds and Topologically Chaotic, Statistically Trivial Flows

Formalizes Section 3, Step 1 of `arXiv:2408.00285` in `Papers.«arxiv-2408.00285»` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): suspension topology and minimality
(`GeneralSuspension`), Condition (H), `suspensionReturnTime`, and disintegration
(`ConditionHAndReturnTime`), and the 5D Riemannian suspension `SuspensionManifold` with
`stepOneVectorField` (`FiveDimConstruction`).

## Source correspondence
* `main.tex`, lines 439–466: `compactSpace_smoothMappingTorus`,
  `connectedSpace_smoothMappingTorus`, `suspensionTimeSection`, `toFlow_suspensionTimeSection`,
  `dense_orbit_smoothMappingTorus_flow`, `SatisfiesConditionH`.
* Lines 558–575 (`\label{sufficientcondition}`): `suspensionReturnTime`,
  `exists_ergodic_disintegration_smoothMappingTorus`,
  `ergodicFlowMeasures_eq_singleton_dirac_of_lintegral_returnTime_eq_top`,
  `invariantFlowMeasures_eq_singleton_dirac_of_lintegral_returnTime_eq_top`.
* Lines 517–595: `SuspensionManifold`, `stepOneNormalRadius`, `stepOneChart`, `stepOneBeta`,
  `stepOneAlpha`, `stepOneVectorField`, `lintegral_returnTime_stepOneAlpha_eq_top`,
  `isTopChaoticStatTrivial_stepOneVectorField`, `mem_chaoticStatTrivialSet_stepOneVectorField`.
-/

public section
noncomputable section
namespace Papers.arxiv_2408_00285
open Bundle ContMDiffSection Filter Flow Function MeasureTheory Metric Set TauCeti Topology
  TopologicalSpace
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

/-! ### 1. General smooth suspension topology, time vector field, and minimality -/

section GeneralSuspension
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
private lemma diffeomorph_toHomeomorph_zpow_apply (φ : M ≃ₘ^n⟮I, I⟯ M) (k : ℤ) (x : M) :
    (φ.toHomeomorph ^ k) x = (φ ^ k) x := by
  have hpow : ∀ (ψ : M ≃ₘ^n⟮I, I⟯ M) (m : ℕ) (y : M), (ψ.toHomeomorph ^ m) y = (ψ ^ m) y := by
    intro ψ m y; induction m generalizing y with
    | zero => rfl
    | succ m ih => rw [pow_succ', pow_succ', Homeomorph.mul_apply, Diffeomorph.mul_apply, ih]; rfl
  cases k with
  | ofNat m => simpa [Int.ofNat_eq_natCast] using hpow φ m x
  | negSucc m => rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]; exact hpow φ.symm _ x
/-- The smooth mapping torus `SmoothMappingTorus φ` over a compact manifold is compact. -/
theorem compactSpace_smoothMappingTorus [CompactSpace M] (φ : M ≃ₘ^n⟮I, I⟯ M) :
    CompactSpace (SmoothMappingTorus φ) :=
  ⟨(Subset.antisymm (subset_univ _) fun z _ ↦ by
    obtain ⟨⟨t, x⟩, rfl⟩ := SmoothMappingTorus.uncurry_mk_surjective φ z
    exact ⟨(Int.fract t, (φ ^ ⌊t⌋) x), ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, trivial⟩,
      by simp [← SmoothMappingTorus.mk_add_intCast, Int.fract_add_floor]⟩ :
    uncurry (SmoothMappingTorus.mk φ) '' (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) = univ) ▸
    (isCompact_Icc.prod isCompact_univ).image (SmoothMappingTorus.continuous_uncurry_mk φ)⟩
/-- The smooth mapping torus `SmoothMappingTorus φ` over a connected space is connected. -/
theorem connectedSpace_smoothMappingTorus [ConnectedSpace M] (φ : M ≃ₘ^n⟮I, I⟯ M) :
    ConnectedSpace (SmoothMappingTorus φ) :=
  (SmoothMappingTorus.uncurry_mk_surjective φ).connectedSpace
    (SmoothMappingTorus.continuous_uncurry_mk φ)
/-- If `I` is boundaryless, `SmoothMappingTorus φ` is boundaryless over `𝓘(ℝ).prod I`. -/
theorem boundarylessManifold_smoothMappingTorus [T2Space M] [LocallyCompactSpace M]
    [I.Boundaryless] (φ : M ≃ₘ^n⟮I, I⟯ M) :
    BoundarylessManifold (𝓘(ℝ).prod I) (SmoothMappingTorus φ) := inferInstance
/-- Minimality of `φ` on `M` implies minimality of `SmoothMappingTorus.flow φ`. -/
theorem dense_orbit_smoothMappingTorus_flow (φ : M ≃ₘ^n⟮I, I⟯ M)
    (hmin : ∀ x : M, Dense (range fun k : ℤ ↦ (φ ^ k) x)) (z : SmoothMappingTorus φ) :
    Dense ((SmoothMappingTorus.flow φ).orbit z) := by
  obtain ⟨⟨t₀, x₀⟩, rfl⟩ := SmoothMappingTorus.uncurry_mk_surjective φ z; intro w
  obtain ⟨⟨s, y⟩, rfl⟩ := SmoothMappingTorus.uncurry_mk_surjective φ w
  change SmoothMappingTorus.mk φ s y ∈ _
  refine closure_mono ?_ (mem_closure_image ((SmoothMappingTorus.continuous_uncurry_mk φ).comp
    (continuous_const.prodMk continuous_id)).continuousAt (hmin x₀ y))
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; refine ⟨s + (k : ℝ) - t₀, ?_⟩
  change SmoothMappingTorus.flow φ (s + (k : ℝ) - t₀) (SmoothMappingTorus.mk φ t₀ x₀) = _
  rw [SmoothMappingTorus.flow_mk, show t₀ + (s + (k : ℝ) - t₀) = s + (k : ℝ) by ring,
    SmoothMappingTorus.mk_add_intCast]
/-- Minimality of `φ` on an infinite Hausdorff space implies orbit-map injectivity of the flow. -/
theorem injective_smoothMappingTorus_flow_of_minimal [T2Space M] [Infinite M] (φ : M ≃ₘ^n⟮I, I⟯ M)
    (hmin : ∀ x : M, Dense (range fun k : ℤ ↦ (φ ^ k) x)) (z : SmoothMappingTorus φ) :
    Injective (fun t : ℝ ↦ SmoothMappingTorus.flow φ t z) := by
  obtain ⟨⟨t₀, x₀⟩, rfl⟩ := SmoothMappingTorus.uncurry_mk_surjective φ z; intro t₁ t₂ h
  let ψ := SmoothMappingTorus.flow φ; let z₀ := SmoothMappingTorus.mk φ t₀ x₀
  have hfix : IsFixedPt (ψ (t₁ - t₂)) z₀ := by
    change ψ (t₁ - t₂) z₀ = z₀
    rw [sub_eq_add_neg, add_comm, ψ.map_add, show ψ t₁ z₀ = ψ t₂ z₀ from h, ← ψ.map_add,
      neg_add_cancel, ψ.map_zero_apply]
  obtain ⟨k, hk_eq, hk_fix⟩ := (SmoothMappingTorus.isFixedPt_flow_mk_iff φ).mp hfix; by_contra hne
  exact zpow_apply_ne_self_of_minimal φ.toHomeomorph (fun x ↦ by
      simpa only [diffeomorph_toHomeomorph_zpow_apply] using hmin x) x₀
    (fun hk0 ↦ hne (sub_eq_zero.mp (by simpa [hk0] using hk_eq)))
    ((diffeomorph_toHomeomorph_zpow_apply φ k x₀).trans hk_fix)
section SmoothVectorField
variable [T2Space M] [LocallyCompactSpace M] [IsManifold I ∞ M]
/-- `SmoothMappingTorus.timeVectorField φ` bundled as a $C^\infty$ tangent section. -/
def suspensionTimeSection (φ : M ≃ₘ⟮I, I⟯ M) :
    Cₛ^∞⟮𝓘(ℝ).prod I; ℝ × E, (TangentSpace (𝓘(ℝ).prod I) : SmoothMappingTorus φ → Type _)⟯ :=
  ⟨SmoothMappingTorus.timeVectorField φ, SmoothMappingTorus.contMDiff_timeVectorField φ⟩
lemma suspensionTimeSection_def (φ : M ≃ₘ⟮I, I⟯ M) :
    suspensionTimeSection φ = ⟨SmoothMappingTorus.timeVectorField φ,
      SmoothMappingTorus.contMDiff_timeVectorField φ⟩ := by rfl
@[simp, grind =] lemma suspensionTimeSection_apply (φ : M ≃ₘ⟮I, I⟯ M) (z : SmoothMappingTorus φ) :
    suspensionTimeSection φ z = SmoothMappingTorus.timeVectorField φ z := by rfl
/-- `suspensionTimeSection φ` is nowhere vanishing. -/
theorem suspensionTimeSection_ne_zero (φ : M ≃ₘ⟮I, I⟯ M) (z : SmoothMappingTorus φ) :
    suspensionTimeSection φ z ≠ 0 := fun h0 ↦ by
  have hproj := SmoothMappingTorus.mfderiv_proj_timeVectorField φ z
  rw [← suspensionTimeSection_apply, h0, ContinuousLinearMap.map_zero] at hproj
  have h01 : (0 : ℝ) = 1 := hproj; exact zero_ne_one h01
/-- The global flow `toFlow (suspensionTimeSection φ)` agrees with `SmoothMappingTorus.flow φ`. -/
theorem toFlow_suspensionTimeSection [CompleteSpace E] [CompactSpace M] [I.Boundaryless]
    (φ : M ≃ₘ⟮I, I⟯ M) :
    let _ : CompactSpace (SmoothMappingTorus φ) := compactSpace_smoothMappingTorus φ
    toFlow (suspensionTimeSection φ) (le_top : 1 ≤ (⊤ : ℕ∞)) = SmoothMappingTorus.flow φ := by
  intro _; ext t z; simpa [(SmoothMappingTorus.flow φ).map_zero_apply z] using
    toFlow_eq_of_isMIntegralCurve (suspensionTimeSection φ) (le_top : 1 ≤ (⊤ : ℕ∞))
      (SmoothMappingTorus.isMIntegralCurve_flow φ z) t
/-- The stationary set of `toFlow (suspensionTimeSection φ) le_top` is empty. -/
theorem stationarySet_suspensionTimeSection [CompleteSpace E] [CompactSpace M] [I.Boundaryless]
    (φ : M ≃ₘ⟮I, I⟯ M) :
    let _ : CompactSpace (SmoothMappingTorus φ) := compactSpace_smoothMappingTorus φ
    (toFlow (suspensionTimeSection φ) (le_top : 1 ≤ (⊤ : ℕ∞))).stationarySet = ∅ := by
  intro _; rw [stationarySet_toFlow]; ext z; simpa using suspensionTimeSection_ne_zero φ z
end SmoothVectorField
end GeneralSuspension

/-! ### 2. Condition (H), return time $\gamma(x)$, disintegration, and Dirac equilibria -/

section ConditionHAndReturnTime
/-- **Condition (H)** at $p$: $\alpha(p) = 0$, $0 < \alpha \le 1$ off $p$, and $\alpha = 1$
outside an open neighborhood of $p$. -/
def SatisfiesConditionH {Ω : Type*} [TopologicalSpace Ω] (p : Ω) (α : Ω → ℝ) : Prop :=
  α p = 0 ∧ (∀ q ≠ p, 0 < α q) ∧ (∀ q, α q ≤ 1) ∧ ∃ V : Set Ω, IsOpen V ∧ p ∈ V ∧ ∀ q ∉ V, α q = 1
lemma satisfiesConditionH_def {Ω : Type*} [TopologicalSpace Ω] (p : Ω) (α : Ω → ℝ) :
    SatisfiesConditionH p α = (α p = 0 ∧ (∀ q ≠ p, 0 < α q) ∧ (∀ q, α q ≤ 1) ∧
      ∃ V : Set Ω, IsOpen V ∧ p ∈ V ∧ ∀ q ∉ V, α q = 1) := by rfl
@[simp, grind =] lemma satisfiesConditionH_iff {Ω : Type*} [TopologicalSpace Ω] {p : Ω}
    {α : Ω → ℝ} : SatisfiesConditionH p α ↔ α p = 0 ∧ (∀ q ≠ p, 0 < α q) ∧ (∀ q, α q ≤ 1) ∧
      ∃ V : Set Ω, IsOpen V ∧ p ∈ V ∧ ∀ q ∉ V, α q = 1 := by rfl
section ReturnTime
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
/-- Return time $\gamma \colon M \to \mathbb{R}_{\ge 0}^\infty$ from $[0, x]$ to
$[0, \varphi(x)]$. -/
def suspensionReturnTime (φ : M ≃ₘ^n⟮I, I⟯ M) (x₀ : M) (α : SmoothMappingTorus φ → ℝ)
    (x : M) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (x = x₀ ∨ φ x = x₀) (Classical.propDecidable _) ⊤
    (∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal ((α (SmoothMappingTorus.mk φ s x))⁻¹) ∂volume)
lemma suspensionReturnTime_def (φ : M ≃ₘ^n⟮I, I⟯ M) (x₀ : M) (α : SmoothMappingTorus φ → ℝ) :
    suspensionReturnTime φ x₀ α = fun x ↦ @ite ℝ≥0∞ (x = x₀ ∨ φ x = x₀)
      (Classical.propDecidable _) ⊤ (∫⁻ s in Icc (0 : ℝ) 1,
        ENNReal.ofReal ((α (SmoothMappingTorus.mk φ s x))⁻¹) ∂volume) := by rfl
lemma suspensionReturnTime_apply (φ : M ≃ₘ^n⟮I, I⟯ M) (x₀ : M) (α : SmoothMappingTorus φ → ℝ)
    (x : M) : suspensionReturnTime φ x₀ α x =
      @ite ℝ≥0∞ (x = x₀ ∨ φ x = x₀) (Classical.propDecidable _) ⊤
        (∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal ((α (SmoothMappingTorus.mk φ s x))⁻¹) ∂volume) :=
  by rfl
/-- At $x = x_0$ or $\varphi(x) = x_0$, `suspensionReturnTime` equals $\top$. -/
theorem suspensionReturnTime_of_eq_or_apply_eq (φ : M ≃ₘ^n⟮I, I⟯ M) (x₀ : M)
    (α : SmoothMappingTorus φ → ℝ) {x : M} (hx : x = x₀ ∨ φ x = x₀) :
    suspensionReturnTime φ x₀ α x = ⊤ :=
  suspensionReturnTime_apply φ x₀ α x ▸
    (@ite_eq_left_iff _ _ (Classical.propDecidable _)).mpr fun hnot ↦ (hnot hx).elim
/-- Away from $x_0$ and $\varphi^{-1}(x_0)$, `suspensionReturnTime` is the $[0, 1]$ integral. -/
theorem suspensionReturnTime_of_ne (φ : M ≃ₘ^n⟮I, I⟯ M) (x₀ : M) (α : SmoothMappingTorus φ → ℝ)
    {x : M} (hx : x ≠ x₀) (hφx : φ x ≠ x₀) : suspensionReturnTime φ x₀ α x =
      ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal ((α (SmoothMappingTorus.mk φ s x))⁻¹) ∂volume := by
  rw [suspensionReturnTime_apply, @ite_eq_right_iff _ _ (Classical.propDecidable _)]
  rintro (rfl | h); exacts [(hx rfl).elim, (hφx h).elim]
/-- Borel measurability of `suspensionReturnTime φ x₀ α`. -/
theorem measurable_suspensionReturnTime [T1Space M] [MeasurableSpace M] [BorelSpace M]
    (φ : M ≃ₘ^n⟮I, I⟯ M) [MeasurableSpace (SmoothMappingTorus φ)]
    [BorelSpace (SmoothMappingTorus φ)] (x₀ : M) {α : SmoothMappingTorus φ → ℝ}
    (hα : Measurable α) : Measurable (suspensionReturnTime φ x₀ α) :=
  @Measurable.ite M ℝ≥0∞ _ _ _ _ (fun x : M ↦ x = x₀ ∨ φ x = x₀)
    (fun _ ↦ Classical.propDecidable _) ((measurableSet_singleton x₀).union
      ((measurableSet_singleton x₀).preimage φ.continuous.measurable)) measurable_const
    ((ENNReal.measurable_ofReal.comp (hα.comp
      (SmoothMappingTorus.continuous_uncurry_mk φ).measurable).inv).lintegral_prod_left'
      (μ := volume.restrict (Icc (0 : ℝ) 1)))
/-- Points $[0, x]$ off the orbit of $[0, x_0]$ satisfy $x \ne x_0$, $\varphi(x) \ne x_0$,
and $\alpha > 0$. -/
theorem ne_and_pos_of_mk_zero_notMem_orbit (φ : M ≃ₘ^n⟮I, I⟯ M) {x₀ x : M}
    {α : SmoothMappingTorus φ → ℝ} (hH : SatisfiesConditionH (SmoothMappingTorus.mk φ 0 x₀) α)
    (horb : SmoothMappingTorus.mk φ 0 x ∉
      (SmoothMappingTorus.flow φ).orbit (SmoothMappingTorus.mk φ 0 x₀)) :
    x ≠ x₀ ∧ φ x ≠ x₀ ∧ ∀ s : ℝ, 0 < α (SmoothMappingTorus.mk φ s x) :=
  ⟨fun h ↦ horb ⟨0, h ▸ (SmoothMappingTorus.flow φ).map_zero_apply _⟩, fun hφx ↦ horb ⟨-1, by
      change SmoothMappingTorus.flow φ (-1) (SmoothMappingTorus.mk φ 0 x₀) = _
      rw [← hφx, ← SmoothMappingTorus.mk_add_one, SmoothMappingTorus.flow_mk]; ring_nf⟩,
    fun s ↦ hH.2.1 _ fun heq ↦ horb ⟨-s, by
      change SmoothMappingTorus.flow φ (-s) (SmoothMappingTorus.mk φ 0 x₀) = _
      rw [← heq, SmoothMappingTorus.flow_mk, add_neg_cancel]⟩⟩
/-- Outside the orbit of $[0, x_0]$, `suspensionReturnTime` equals
`ofReal (integralReparam ...)`. -/
theorem suspensionReturnTime_eq_ofReal_integralReparam (φ : M ≃ₘ^n⟮I, I⟯ M) {x₀ x : M}
    {α : SmoothMappingTorus φ → ℝ} (hα_cont : Continuous α)
    (hH : SatisfiesConditionH (SmoothMappingTorus.mk φ 0 x₀) α)
    (horb : SmoothMappingTorus.mk φ 0 x ∉
      (SmoothMappingTorus.flow φ).orbit (SmoothMappingTorus.mk φ 0 x₀)) :
    suspensionReturnTime φ x₀ α x = ENNReal.ofReal
      (integralReparam (SmoothMappingTorus.flow φ) α (SmoothMappingTorus.mk φ 0 x) 1) := by
  obtain ⟨hx, hφx, hpos⟩ := ne_and_pos_of_mk_zero_notMem_orbit φ hH horb
  rw [suspensionReturnTime_of_ne φ x₀ α hx hφx, integralReparam_apply,
    intervalIntegral.integral_of_le zero_le_one]
  have hcont_inv : Continuous (fun s : ℝ ↦ (α (SmoothMappingTorus.mk φ s x))⁻¹) :=
    (hα_cont.comp ((SmoothMappingTorus.continuous_uncurry_mk φ).comp
      (continuous_id.prodMk continuous_const))).inv₀ fun s ↦ (hpos s).ne'
  simp_rw [show ∀ u : ℝ, SmoothMappingTorus.flow φ u (SmoothMappingTorus.mk φ 0 x) =
    SmoothMappingTorus.mk φ u x from fun u ↦ by rw [SmoothMappingTorus.flow_mk, zero_add]]
  rw [ofReal_integral_eq_lintegral_ofReal hcont_inv.integrableOn_Ioc
    (Filter.Eventually.of_forall fun u ↦ inv_nonneg.mpr (hpos u).le),
    setLIntegral_congr Ioc_ae_eq_Icc]
/-- Along a regular orbit through $[0, x]$, `integralReparam` flow reaches $[0, \varphi(x)]$. -/
theorem toFlow_smul_returnTime_mk_zero [CompleteSpace E] [T2Space M] [CompactSpace M]
    [IsManifold I ∞ M] [I.Boundaryless] (φ : M ≃ₘ⟮I, I⟯ M) {x₀ x : M}
    (α : C^∞⟮𝓘(ℝ).prod I, SmoothMappingTorus φ; 𝓘(ℝ), ℝ⟯)
    (hH : SatisfiesConditionH (SmoothMappingTorus.mk φ 0 x₀) α)
    (horb : SmoothMappingTorus.mk φ 0 x ∉
      (SmoothMappingTorus.flow φ).orbit (SmoothMappingTorus.mk φ 0 x₀)) :
    let _ : CompactSpace (SmoothMappingTorus φ) := compactSpace_smoothMappingTorus φ
    toFlow (α • suspensionTimeSection φ) (le_top : 1 ≤ (⊤ : ℕ∞))
      (integralReparam (SmoothMappingTorus.flow φ) α (SmoothMappingTorus.mk φ 0 x) 1)
      (SmoothMappingTorus.mk φ 0 x) = SmoothMappingTorus.mk φ 0 (φ x) := by
  let _ : CompactSpace (SmoothMappingTorus φ) := compactSpace_smoothMappingTorus φ
  obtain ⟨_, _, hpos⟩ := ne_and_pos_of_mk_zero_notMem_orbit φ hH horb
  have hflow_eq := toFlow_suspensionTimeSection φ
  have hstep := toFlow_smul_integralReparam α (suspensionTimeSection φ) (le_top : 1 ≤ (⊤ : ℕ∞))
    (x := SmoothMappingTorus.mk φ 0 x) (fun u ↦ by
      rw [hflow_eq, SmoothMappingTorus.flow_mk, zero_add]; exact hpos u) (fun _ ↦ hH.2.2.1 _) 1
  rw [hflow_eq] at hstep; exact hstep.trans (SmoothMappingTorus.flow_one_mk φ 0 x)
end ReturnTime

section SuspensionDisintegration
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
private lemma exists_measurable_invMk [MeasurableSpace M] [BorelSpace M] (φ : M ≃ₘ^n⟮I, I⟯ M)
    [MeasurableSpace (SmoothMappingTorus φ)] [BorelSpace (SmoothMappingTorus φ)] :
    ∃ invMk : SmoothMappingTorus φ → ℝ × M, Measurable invMk ∧
      (∀ z, (invMk z).1 ∈ Ico (0 : ℝ) 1) ∧
      (∀ z, SmoothMappingTorus.mk φ (invMk z).1 (invMk z).2 = z) ∧
      (∀ s ∈ Ico (0 : ℝ) 1, ∀ x : M, invMk (SmoothMappingTorus.mk φ s x) = (s, x)) := by
  classical
  let F₀ : Set (SmoothMappingTorus φ) := SmoothMappingTorus.proj φ ⁻¹' {(0 : UnitAddCircle)}
  let hmt := SmoothMappingTorus.homeomorphMappingTorus φ
  let e₀ : M ≃ₜ F₀ := (SmoothMappingTorus.isClosedEmbedding_mk φ 0).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (SmoothMappingTorus.range_mk φ 0))
  have hcyl : range (hmt.symm ∘ fun p : M × Ioo (0 : ℝ) (0 + 1) ↦
      MappingTorus.mk φ.toHomeomorph.symm p.1 p.2.1) = F₀ᶜ := by
    rw [range_comp, MappingTorus.range_mk_Ioo φ.toHomeomorph.symm 0]
    ext z; simp [Homeomorph.symm_apply_eq,
      SmoothMappingTorus.proj_homeomorphMappingTorus, F₀, hmt]
  let e₁ : (M × Ioo (0 : ℝ) (0 + 1)) ≃ₜ ↥F₀ᶜ := (hmt.symm.isOpenEmbedding.comp
    (MappingTorus.isOpenEmbedding_mk_Ioo φ.toHomeomorph.symm 0)).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hcyl)
  let invMk : SmoothMappingTorus φ → ℝ × M := fun z ↦
    if hz : z ∈ F₀ then (0, e₀.symm ⟨z, hz⟩) else ((e₁.symm ⟨z, hz⟩).2.1, (e₁.symm ⟨z, hz⟩).1)
  have hmem : ∀ z, (invMk z).1 ∈ Ico (0 : ℝ) 1 := fun z ↦ by
    by_cases hz : z ∈ F₀ <;> simp only [invMk, hz, ↓reduceDIte]
    exacts [⟨le_rfl, zero_lt_one⟩,
      ⟨(e₁.symm ⟨z, hz⟩).2.2.1.le, by linarith [(e₁.symm ⟨z, hz⟩).2.2.2]⟩]
  have hright : ∀ z, SmoothMappingTorus.mk φ (invMk z).1 (invMk z).2 = z := fun z ↦ by
    by_cases hz : z ∈ F₀ <;> simp only [invMk, hz, ↓reduceDIte]
    · exact congrArg Subtype.val (e₀.apply_symm_apply ⟨z, hz⟩)
    · have h := congrArg Subtype.val (e₁.apply_symm_apply ⟨z, hz⟩)
      rwa [show ∀ p : M × Ioo (0 : ℝ) (0 + 1), (e₁ p : SmoothMappingTorus φ) =
        SmoothMappingTorus.mk φ p.2.1 p.1 from
        fun p ↦ SmoothMappingTorus.homeomorphMappingTorus_symm_mk φ p.1 p.2.1] at h
  refine ⟨invMk, Measurable.dite (continuous_const.prodMk e₀.symm.continuous).measurable
    ((continuous_subtype_val.comp (continuous_snd.comp e₁.symm.continuous)).prodMk
      (continuous_fst.comp e₁.symm.continuous)).measurable
    (isClosed_singleton.preimage (SmoothMappingTorus.continuous_proj φ)).measurableSet,
    hmem, hright, fun s hs x ↦ ?_⟩
  obtain ⟨k, hs_eq, hx_eq⟩ := (SmoothMappingTorus.mk_eq_mk_iff φ).mp
    (hright (SmoothMappingTorus.mk φ s x))
  have hmem_sx := hmem (SmoothMappingTorus.mk φ s x)
  obtain rfl : k = 0 := by
    have : -1 < k ∧ k < 1 := ⟨by exact_mod_cast (by linarith [hmem_sx.1, hs.2] : (-1 : ℝ) < k),
      by exact_mod_cast (by linarith [hmem_sx.2, hs.1] : (k : ℝ) < 1)⟩; omega
  exact Prod.ext (by simpa using hs_eq) (by simpa using hx_eq)
private lemma interval_measure_eq_linear {m₁ : Measure ℝ} [IsFiniteMeasure m₁] {c : ℝ≥0∞}
    (hm_shift : ∀ {t d : ℝ}, 0 ≤ t → 0 ≤ d → t + d ≤ 1 → m₁ (Ico t (t + d)) = m₁ (Ico 0 d))
    (hm_Ico01 : m₁ (Ico (0 : ℝ) 1) = c) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    m₁ (Ico (0 : ℝ) r) = ENNReal.ofReal r * c := by
  rcases eq_or_lt_of_le hr1 with rfl | _
  · simp [hm_Ico01]
  have hrat_mul : ∀ {N : ℕ} (_ : 1 ≤ N) (k : ℕ), k ≤ N → m₁ (Ico (0 : ℝ) ((k : ℝ) / N)) =
      (k : ℝ≥0∞) * m₁ (Ico (0 : ℝ) (1 / (N : ℝ))) := fun {N} _ k ↦ by
    have hN_pos : (0 : ℝ) < N := by positivity
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk1; have hadd : ((k + 1 : ℕ) : ℝ) / N = (k : ℝ) / N + 1 / N := by push_cast; ring
      rw [hadd, ← Ico_union_Ico_eq_Ico (by positivity) (le_add_of_nonneg_right (by positivity)),
        measure_union Ico_disjoint_Ico_same measurableSet_Ico, ih (Nat.le_of_succ_le hk1),
        hm_shift (by positivity) (by positivity)
          (hadd ▸ (div_le_one hN_pos).mpr (by exact_mod_cast hk1))]
      push_cast; ring
  let g : ℝ → ℝ := fun s ↦ (m₁ (Ico 0 s)).toReal
  have hg_mono : Monotone g := fun _ _ hab ↦
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Ico_subset_Ico_right hab))
  have hrat_g : ∀ {N : ℕ}, 1 ≤ N → ∀ k ≤ N, (N : ℝ) * g (k / N) = k * c.toReal :=
    fun {N} hN1 k hkN ↦ by
    have h1 := congrArg ENNReal.toReal (hrat_mul hN1 k hkN)
    have h2 := congrArg ENNReal.toReal (hrat_mul hN1 N le_rfl)
    rw [div_self (by positivity), hm_Ico01] at h2
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1 h2
    dsimp only [g]; rw [h1, h2]; ring
  have hreal_eq : g r = r * c.toReal := by
    by_contra hne; have hd_pos : 0 < |g r - r * c.toReal| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (c.toReal / |g r - r * c.toReal|)
    let N := max N₀ 1; have hN1 : 1 ≤ N := le_max_right N₀ 1
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
    let k := ⌊r * N⌋₊; have hk_lt : k < N := (Nat.floor_lt (by positivity)).mpr (by nlinarith)
    have hlow : (k : ℝ) * c.toReal ≤ N * g r := hrat_g hN1 k hk_lt.le ▸
      mul_le_mul_of_nonneg_left (hg_mono ((div_le_iff₀ hN_pos).mpr
        (Nat.floor_le (by positivity)))) hN_pos.le
    have hhigh : (N : ℝ) * g r ≤ (k + 1 : ℝ) * c.toReal := by
      rw [show ((k : ℝ) + 1) * c.toReal = ((k + 1 : ℕ) : ℝ) * c.toReal by push_cast; rfl,
        ← hrat_g hN1 (k + 1) hk_lt]
      exact mul_le_mul_of_nonneg_left (hg_mono (by
        push_cast; exact ((lt_div_iff₀ hN_pos).mpr (Nat.lt_floor_add_one (r * N))).le)) hN_pos.le
    have habs : (N : ℝ) * |g r - r * c.toReal| ≤ c.toReal := by
      rw [← abs_of_pos hN_pos, ← abs_mul, abs_le]
      constructor <;> nlinarith [ENNReal.toReal_nonneg (a := c),
        Nat.floor_le (a := r * N) (by positivity), Nat.lt_floor_add_one (r * N)]
    nlinarith [(div_lt_iff₀ hd_pos).mp hN₀, (by exact_mod_cast le_max_left N₀ 1 : (N₀ : ℝ) ≤ N)]
  dsimp only [g] at hreal_eq; rw [← ENNReal.ofReal_toReal (measure_ne_top m₁ _), hreal_eq,
    ENNReal.ofReal_mul hr0, ENNReal.ofReal_toReal (hm_Ico01 ▸ measure_ne_top m₁ _)]
/-- Every ergodic probability measure $\nu$ of `SmoothMappingTorus.flow φ` disintegrates into
Lebesgue measure on $[0, 1)$ times an ergodic probability measure $\mu$ of $\varphi$. -/
theorem exists_ergodic_disintegration_smoothMappingTorus [MeasurableSpace M] [BorelSpace M]
    (φ : M ≃ₘ^n⟮I, I⟯ M) [MeasurableSpace (SmoothMappingTorus φ)]
    [BorelSpace (SmoothMappingTorus φ)] {ν : Measure (SmoothMappingTorus φ)}
    (hν : IsErgodicProbMeasure (SmoothMappingTorus.flow φ) ν) :
    ∃ μ : Measure M, IsProbabilityMeasure μ ∧ Ergodic ⇑φ μ ∧
      ∀ ⦃F : SmoothMappingTorus φ → ℝ≥0∞⦄, Measurable F → ∫⁻ z, F z ∂ν =
        ∫⁻ x, (∫⁻ s in Ico (0 : ℝ) 1, F (SmoothMappingTorus.mk φ s x) ∂volume) ∂μ := by
  have _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  obtain ⟨invMk, hmeas_inv, hmem_inv, hright_inv, hleft_inv⟩ := exists_measurable_invMk φ
  let ψ := SmoothMappingTorus.flow φ
  let lam : Measure (ℝ × M) := Measure.map invMk ν
  let μ : Measure M := Measure.map (Prod.snd ∘ invMk) ν
  have hmeas_snd_inv : Measurable (Prod.snd ∘ invMk) := measurable_snd.comp hmeas_inv
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hmeas_snd_inv MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hμ_apply : ∀ {B : Set M}, MeasurableSet B → μ B = ν (invMk ⁻¹' (Ico (0 : ℝ) 1 ×ˢ B)) :=
    fun hB ↦ by rw [Measure.map_apply hmeas_snd_inv hB]; congr 1; ext z; simp [hmem_inv z]
  have hμ_mp : MeasurePreserving ⇑φ μ μ := ⟨φ.continuous.measurable, Measure.ext fun B hB ↦ by
    rw [Measure.map_apply φ.continuous.measurable hB,
      hμ_apply (hB.preimage φ.continuous.measurable), hμ_apply hB,
      show invMk ⁻¹' (Ico (0 : ℝ) 1 ×ˢ (⇑φ ⁻¹' B)) = (ψ 1) ⁻¹' (invMk ⁻¹' (Ico (0 : ℝ) 1 ×ˢ B)) by
        ext z; have hz : ψ 1 z = SmoothMappingTorus.mk φ (invMk z).1 (φ (invMk z).2) := by
          conv_lhs => rw [← hright_inv z]
          rw [SmoothMappingTorus.flow_mk, SmoothMappingTorus.mk_add_one]
        simp only [mem_preimage, mem_prod, hz, hleft_inv _ (hmem_inv z) _]]
    exact hν.isInvariantProbMeasure.measure_preimage_eq 1
      ((measurableSet_Ico.prod hB).preimage hmeas_inv)⟩
  have hμ_erg : Ergodic ⇑φ μ := Ergodic.of_preimage_eq hμ_mp fun B hB hB_inv ↦ by
    have hnat : ∀ (m : ℕ) (x : M), (φ ^ m) x ∈ B ↔ x ∈ B := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => intro x; rw [pow_succ', Diffeomorph.mul_apply, ← mem_preimage, hB_inv, ih]
    have hzpow_mem : ∀ (k : ℤ) (x : M), (φ ^ k) x ∈ B ↔ x ∈ B := fun k x ↦ by
      cases k with
      | ofNat m => simpa [Int.ofNat_eq_natCast] using hnat m x
      | negSucc m => exact (hnat (m + 1) _).symm.trans (by
          rw [← zpow_natCast, ← Diffeomorph.mul_apply, ← zpow_add]; simp [Int.negSucc_eq])
    have hEB_inv : IsInvariant ψ ((Prod.snd ∘ invMk) ⁻¹' B) := fun t z hz ↦ by
      have hz_mk : ψ t z = SmoothMappingTorus.mk φ (Int.fract ((invMk z).1 + t))
          ((φ ^ ⌊(invMk z).1 + t⌋) (invMk z).2) := by
        conv_lhs => rw [← hright_inv z, SmoothMappingTorus.flow_mk,
          ← Int.fract_add_floor ((invMk z).1 + t), SmoothMappingTorus.mk_add_intCast]
      change (invMk (ψ t z)).2 ∈ B
      rw [hz_mk, hleft_inv _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _, hzpow_mem]; exact hz
    rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ, prob_compl_eq_zero_iff hB,
      Measure.map_apply hmeas_snd_inv hB]
    exact hν.eq_zero_or_one (hB.preimage hmeas_snd_inv) hEB_inv
  have hinv_flow : ∀ {w : SmoothMappingTorus φ} {t : ℝ}, (invMk w).1 + t ∈ Ico (0 : ℝ) 1 →
      invMk (ψ t w) = ((invMk w).1 + t, (invMk w).2) := fun {w t} hmem ↦ by
    rw [show ψ t w = SmoothMappingTorus.mk φ ((invMk w).1 + t) (invMk w).2 by
      conv_lhs => rw [← hright_inv w]; exact SmoothMappingTorus.flow_mk φ t _ _, hleft_inv _ hmem]
  have hlam_rect : ∀ {A : Set ℝ} {B : Set M}, MeasurableSet A → MeasurableSet B →
      lam (A ×ˢ B) = (volume.restrict (Ico (0 : ℝ) 1)) A * μ B := fun {A B} hA hB ↦ by
    let m₁ : Measure ℝ := Measure.map Prod.fst (lam.restrict (univ ×ˢ B))
    let m₂ : Measure ℝ := μ B • volume.restrict (Ico (0 : ℝ) 1)
    have hm₁_apply : ∀ {S : Set ℝ}, MeasurableSet S → m₁ S = ν (invMk ⁻¹' (S ×ˢ B)) :=
      fun {S} hS ↦ by
      rw [Measure.map_apply measurable_fst hS,
        Measure.restrict_apply (hS.preimage measurable_fst),
        show Prod.fst ⁻¹' S ∩ univ ×ˢ B = S ×ˢ B by ext ⟨s, x⟩; simp,
        Measure.map_apply hmeas_inv (hS.prod hB)]
    have _ : IsFiniteMeasure m₁ := ⟨(hm₁_apply MeasurableSet.univ).symm ▸ measure_lt_top ν _⟩
    have hm₁_shift : ∀ {t d : ℝ}, 0 ≤ t → 0 ≤ d → t + d ≤ 1 → m₁ (Ico t (t + d)) = m₁ (Ico 0 d) :=
      fun {t d} ht hd htd ↦ by
      rw [hm₁_apply measurableSet_Ico, hm₁_apply measurableSet_Ico,
        show invMk ⁻¹' (Ico t (t + d) ×ˢ B) = (ψ (-t)) ⁻¹' (invMk ⁻¹' (Ico 0 d ×ˢ B)) by
        ext z; simp only [mem_preimage, mem_prod, mem_Ico]; refine ⟨fun ⟨h, hx⟩ ↦ ?_, fun hw ↦ ?_⟩
        · rw [hinv_flow ⟨by linarith, by linarith⟩]; exact ⟨⟨by linarith, by linarith⟩, hx⟩
        · have hz : z = ψ t (ψ (-t) z) := by rw [← ψ.map_add, add_neg_cancel, ψ.map_zero_apply]
          rw [hz, hinv_flow ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩]
          exact ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, hw.2⟩]
      exact hν.isInvariantProbMeasure.measure_preimage_eq (-t)
        ((measurableSet_Ico.prod hB).preimage hmeas_inv)
    have hm_eq : m₁ = m₂ := Measure.ext_of_Ico m₁ m₂ fun a b _ ↦ by
      have hm₁_inter : m₁ (Ico a b) = m₁ (Ico a b ∩ Ico 0 1) := by
        rw [hm₁_apply measurableSet_Ico, hm₁_apply (measurableSet_Ico.inter measurableSet_Ico)]
        congr 1; ext z; simp [hmem_inv z]
      rw [hm₁_inter, show m₂ (Ico a b) = μ B * volume (Ico a b ∩ Ico (0 : ℝ) 1) by
        simp [m₂, Measure.restrict_apply measurableSet_Ico], Ico_inter_Ico]
      let u := max a 0; let v := min b 1; rcases le_or_gt v u with hvu | huv
      · rw [Ico_eq_empty hvu.not_gt]; simp
      · have hu0 : 0 ≤ u := le_max_right a 0; have hv1 : v ≤ 1 := min_le_right b 1
        have hI01 : m₁ (Ico (0 : ℝ) 1) = μ B :=
          (hm₁_apply measurableSet_Ico).trans (hμ_apply hB).symm
        have hadd := measure_union (μ := m₁) Ico_disjoint_Ico_same measurableSet_Ico
          (s₁ := Ico (0 : ℝ) u) (s₂ := Ico u v)
        rw [Ico_union_Ico_eq_Ico hu0 huv.le,
          interval_measure_eq_linear hm₁_shift hI01 (hu0.trans huv.le) hv1,
          interval_measure_eq_linear hm₁_shift hI01 hu0 (huv.le.trans hv1), add_comm] at hadd
        rw [ENNReal.eq_sub_of_add_eq' (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (measure_ne_top μ B)) hadd.symm, Real.volume_Ico, ENNReal.ofReal_sub v hu0,
          mul_comm (μ B), ENNReal.sub_mul (fun _ _ ↦ measure_ne_top μ B)]
    have heval := congrArg (fun m : Measure ℝ ↦ m A) hm_eq
    rw [hm₁_apply hA, ← Measure.map_apply hmeas_inv (hA.prod hB)] at heval
    simpa [m₂, _root_.smul_apply, smul_eq_mul, mul_comm] using heval
  have hlam_eq : lam = (volume.restrict (Ico (0 : ℝ) 1)).prod μ :=
    (Measure.prod_eq fun A B hA hB ↦ hlam_rect hA hB).symm
  refine ⟨μ, hμ_prob, hμ_erg, fun F hF ↦ ?_⟩
  have hF_mk : Measurable (fun p : ℝ × M ↦ F (SmoothMappingTorus.mk φ p.1 p.2)) :=
    hF.comp (SmoothMappingTorus.continuous_uncurry_mk φ).measurable
  dsimp only [lam] at hlam_eq
  rw [show ∫⁻ z, F z ∂ν = ∫⁻ z, F (SmoothMappingTorus.mk φ (invMk z).1 (invMk z).2) ∂ν from
      lintegral_congr fun z ↦ by rw [hright_inv z],
    ← lintegral_map hF_mk hmeas_inv, hlam_eq]
  exact lintegral_prod_symm _ hF_mk.aemeasurable
end SuspensionDisintegration

section SufficientCondition
private lemma measure_orbit_eq_zero_of_injective {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    [MeasurableSpace Z] [BorelSpace Z] {ϕ : Flow ℝ Z} {μ : Measure Z}
    (hμ : IsInvariantProbMeasure ϕ μ) {q : Z} (hinj : Injective (fun s : ℝ ↦ ϕ s q)) :
    μ (ϕ.orbit q) = 0 := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure; let Φ : ℝ → Z := fun s ↦ ϕ s q
  let A : ℤ → Set Z := fun k ↦ Φ '' Ioc (k : ℝ) ((k : ℝ) + 1)
  have hA_meas : ∀ k : ℤ, MeasurableSet (A k) := fun k ↦ by
    rw [show A k = Φ '' Icc (k : ℝ) ((k : ℝ) + 1) \ {Φ k} by
      ext z; simp only [A, mem_image, mem_Ioc, Set.mem_sdiff, mem_Icc, mem_singleton_iff]
      exact ⟨fun ⟨s, ⟨h1, h2⟩, hs⟩ ↦ ⟨⟨s, ⟨h1.le, h2⟩, hs⟩, fun h ↦ h1.ne' (hinj (hs.trans h))⟩,
        fun ⟨⟨s, ⟨h1, h2⟩, hs⟩, hne⟩ ↦
          ⟨s, ⟨lt_of_le_of_ne h1 (fun h ↦ hne (hs ▸ h ▸ rfl)), h2⟩, hs⟩⟩]
    exact (isCompact_Icc.image (ϕ.continuous continuous_id
      continuous_const)).isClosed.measurableSet.diff isClosed_singleton.measurableSet
  have hA_const : ∀ k : ℤ, μ (A k) = μ (A 0) := fun k ↦ by
    rw [show A k = ϕ (k : ℝ) '' A 0 by
      ext z; simp only [A, Int.cast_zero, zero_add, mem_image, mem_Ioc]
      exact ⟨fun ⟨u, ⟨h1, h2⟩, hu⟩ ↦ ⟨Φ (u - k), ⟨u - k, ⟨by linarith, by linarith⟩, rfl⟩,
          by dsimp only [Φ]; rw [← ϕ.map_add, add_sub_cancel]; exact hu⟩,
        fun ⟨_, ⟨s, ⟨h1, h2⟩, rfl⟩, hs⟩ ↦
          ⟨s + k, ⟨by linarith, by linarith⟩, by dsimp only [Φ]; rw [add_comm, ϕ.map_add, hs]⟩⟩,
      hμ.measure_image_eq (k : ℝ) (hA_meas 0)]
  have hA0_zero : μ (A 0) = 0 := by
    let B : ℕ → Set Z := fun m ↦ A (m : ℤ)
    have hdisj : Pairwise (Disjoint on B) := fun i j hij ↦ disjoint_left.mpr fun _ ⟨s₁, hs₁, h1⟩
        ⟨s₂, hs₂, h2⟩ ↦ by
      obtain rfl := hinj (h1.trans h2.symm); rcases lt_or_gt_of_ne hij with hlt | hgt
      · linarith [hs₁.2, hs₂.1, (show ((i : ℤ) : ℝ) + 1 ≤ ((j : ℤ) : ℝ) by exact_mod_cast hlt)]
      · linarith [hs₂.2, hs₁.1, (show ((j : ℤ) : ℝ) + 1 ≤ ((i : ℤ) : ℝ) by exact_mod_cast hgt)]
    by_contra hne; exact ENNReal.one_ne_top (top_unique ((show (∑' m : ℕ, μ (B m)) = ⊤ by
      simp_rw [show ∀ m : ℕ, μ (B m) = μ (A 0) from fun m ↦ hA_const (m : ℤ)]
      exact ENNReal.tsum_const_eq_top_of_ne_zero hne) ▸
      (measure_iUnion hdisj fun m ↦ hA_meas (m : ℤ)) ▸ prob_le_one))
  exact measure_mono_null (fun _ ⟨s, hs⟩ ↦ by
    by_cases heq : (⌊s⌋ : ℝ) = s
    · exact mem_iUnion.mpr ⟨⌊s⌋ - 1, s, ⟨by simp; linarith, by simp; linarith⟩, hs⟩
    · exact mem_iUnion.mpr ⟨⌊s⌋, s, ⟨lt_of_le_of_ne (Int.floor_le s) heq,
        (Int.lt_floor_add_one s).le⟩, hs⟩)
    (measure_iUnion_null fun k ↦ (hA_const k).trans hA0_zero)
private lemma exists_pos_ray_reparam {g : ℝ → ℝ} (hg_diff : ContDiff ℝ 1 g) (hg0 : g 0 = 0)
    (hg_pos : ∀ u ≠ 0, 0 < g u) (hg_le : ∀ u, g u ≤ 1) :
    ∃ σ : ℝ → ℝ, (∀ s, 0 < σ s) ∧ StrictMono σ ∧ σ 0 = 1 ∧
      (∀ s, HasDerivAt σ (g (σ s)) s) ∧ range σ = Ioi 0 := by
  have hinv_contOn : ContinuousOn (fun u : ℝ ↦ (g u)⁻¹) (Ioi 0) :=
    hg_diff.continuous.continuousOn.inv₀ fun u hu ↦ (hg_pos u (ne_of_gt hu)).ne'
  have hint_on : ∀ {a b : ℝ}, 0 < a → 0 < b →
      IntervalIntegrable (fun u : ℝ ↦ (g u)⁻¹) volume a b := fun ha hb ↦
    (hinv_contOn.mono fun _ (hu : _ ∈ uIcc _ _) ↦
      lt_of_lt_of_le (lt_min ha hb) hu.1).intervalIntegrable
  let Θ : ℝ → ℝ := fun t ↦ ∫ u in (1 : ℝ)..t, (g u)⁻¹
  have hΘ_deriv : ∀ {t : ℝ}, 0 < t → HasDerivAt Θ (g t)⁻¹ t := fun ht ↦
    intervalIntegral.integral_hasDerivAt_right (hint_on zero_lt_one ht)
      hg_diff.continuous.measurable.inv.stronglyMeasurable.stronglyMeasurableAtFilter
      (hinv_contOn.continuousAt (isOpen_Ioi.mem_nhds ht))
  have hΘ_mono : StrictMonoOn Θ (Ioi 0) := strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun _ ht ↦ (hΘ_deriv ht).continuousAt.continuousWithinAt) fun t ht ↦ by
      rw [interior_Ioi] at ht; rw [(hΘ_deriv ht).deriv]; exact inv_pos.mpr (hg_pos t ht.ne')
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    ((hg_diff.continuous_deriv le_rfl).norm.continuousOn)
  let C : ℝ := max M₀ 1; have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hg_lip : ∀ u ∈ Ioc (0 : ℝ) 1, g u ≤ C * u := fun u hu ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ hg_diff.differentiable one_ne_zero x) (fun x (hx : x ∈ Icc 0 u) ↦
        (hM₀ (mem_image_of_mem _ ⟨hx.1, hx.2.trans hu.2⟩)).trans (le_max_left M₀ 1))
      (convex_Icc 0 u) (left_mem_Icc.mpr hu.1.le) (right_mem_Icc.mpr hu.1.le)
    rwa [hg0, sub_zero, sub_zero, Real.norm_of_nonneg (hg_pos u hu.1.ne').le,
      Real.norm_of_nonneg hu.1.le] at hmvt
  let Θ_sub : Ioi (0 : ℝ) → ℝ := fun t ↦ Θ t.1
  have hΘ_sub_surj : Surjective Θ_sub := fun y ↦ by
    let b : ℝ := max 1 (y + 1); have hb_ge1 : 1 ≤ b := le_max_left 1 (y + 1)
    have hΘb : y ≤ Θ b := by
      have h1 := intervalIntegral.integral_mono_on hb_ge1 intervalIntegrable_const
        (hint_on zero_lt_one (lt_of_lt_of_le zero_lt_one hb_ge1)) fun u hu ↦
        (one_le_inv₀ (hg_pos u (lt_of_lt_of_le zero_lt_one hu.1).ne')).mpr (hg_le u)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
      linarith [le_max_right 1 (y + 1)]
    let K : ℝ := max 0 ((-y + 1) * C); let a : ℝ := Real.exp (-K)
    have ha_pos : 0 < a := Real.exp_pos _
    have ha_le1 : a ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [le_max_left 0 ((-y + 1) * C)])
    have hcont_cu : IntervalIntegrable (fun u : ℝ ↦ (C * u)⁻¹) volume a 1 := by
      refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ha_le1]
      exact (continuousOn_const.mul continuousOn_id).inv₀ fun x hx ↦
        mul_ne_zero hC_pos.ne' (lt_of_lt_of_le ha_pos hx.1).ne'
    have hΘa : Θ a ≤ y := by
      have hlog_int : ∫ u in a..1, (C * u)⁻¹ = C⁻¹ * K := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ by
            rw [uIcc_of_le ha_le1] at hu
            convert (Real.hasDerivAt_log (lt_of_lt_of_le ha_pos hu.1).ne').const_mul C⁻¹ using 1
            rw [mul_inv]) hcont_cu, Real.log_one, mul_zero, zero_sub, Real.log_exp,
          mul_neg, neg_neg]
      have hmono_log := intervalIntegral.integral_mono_on ha_le1 hcont_cu
        (hint_on ha_pos zero_lt_one) fun u hu ↦
        inv_anti₀ (hg_pos u (lt_of_lt_of_le ha_pos hu.1).ne')
          (hg_lip u ⟨lt_of_lt_of_le ha_pos hu.1, hu.2⟩)
      have hKC : -y + 1 ≤ C⁻¹ * K := by
        rw [inv_mul_eq_div, le_div_iff₀ hC_pos]; exact le_max_right 0 ((-y + 1) * C)
      linarith [intervalIntegral.integral_symm (μ := volume) a 1 (f := fun u ↦ (g u)⁻¹)]
    obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc (ha_le1.trans hb_ge1)
      (fun t ht ↦ (hΘ_deriv (lt_of_lt_of_le ha_pos ht.1)).continuousAt.continuousWithinAt)
      ⟨hΘa, hΘb⟩
    exact ⟨⟨t, lt_of_lt_of_le ha_pos ht_mem.1⟩, ht_eq⟩
  let e : Ioi (0 : ℝ) ≃o ℝ := StrictMono.orderIsoOfSurjective (f := Θ_sub)
    (fun x y hxy ↦ hΘ_mono x.2 y.2 hxy) hΘ_sub_surj
  let σ : ℝ → ℝ := fun s ↦ (e.symm s).1; have hσ_pos : ∀ s, 0 < σ s := fun s ↦ (e.symm s).2
  refine ⟨σ, hσ_pos, fun _ _ hs ↦ e.symm.strictMono hs, congrArg Subtype.val (e.symm_apply_eq.mpr
    (show 0 = e ⟨1, (zero_lt_one : (1 : ℝ) ∈ Ioi 0)⟩ by change (0 : ℝ) = Θ 1; simp [Θ])),
    fun s ↦ ?_, ?_⟩
  · have hd := HasDerivAt.of_local_left_inverse
      (continuous_subtype_val.comp e.symm.toHomeomorph.continuous).continuousAt
      (hΘ_deriv (hσ_pos s)) (inv_ne_zero (hg_pos (σ s) (hσ_pos s).ne').ne')
      (Filter.Eventually.of_forall fun u ↦ e.apply_symm_apply u)
    rwa [inv_inv] at hd
  · ext t; simp only [mem_range, mem_Ioi]; exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ hσ_pos s,
      fun ht ↦ ⟨e ⟨t, ht⟩, by change (e.symm (e ⟨t, ht⟩)).1 = t; rw [e.symm_apply_apply]⟩⟩
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
omit [MeasurableSpace M] [BorelSpace M] in
private lemma stationarySet_toFlow_smul_suspensionTimeSection (φ : M ≃ₘ⟮I, I⟯ M) (x₀ : M)
    (α : C^∞⟮𝓘(ℝ).prod I, SmoothMappingTorus φ; 𝓘(ℝ), ℝ⟯)
    (hH : SatisfiesConditionH (SmoothMappingTorus.mk φ 0 x₀) α) :
    let _ : CompactSpace (SmoothMappingTorus φ) := compactSpace_smoothMappingTorus φ
    (toFlow (α • suspensionTimeSection φ) (le_top : 1 ≤ (⊤ : ℕ∞))).stationarySet =
      {SmoothMappingTorus.mk φ 0 x₀} := by
  intro _; rw [stationarySet_toFlow_smul, stationarySet_suspensionTimeSection φ, union_empty]
  ext q; simp only [mem_ofPred_eq, mem_singleton_iff]
  exact ⟨fun h0 ↦ by_contra fun hne ↦ (hH.2.1 q hne).ne' h0, fun hqp ↦ hqp ▸ hH.1⟩
omit [MeasurableSpace M] [BorelSpace M] in
private lemma measure_orbit_basepoint_eq_zero_of_ne_dirac [Infinite M] (φ : M ≃ₘ⟮I, I⟯ M)
    (hmin : ∀ x : M, Dense (range fun k : ℤ ↦ (φ ^ k) x))
    [MeasurableSpace (SmoothMappingTorus φ)] [BorelSpace (SmoothMappingTorus φ)] (x₀ : M)
    (α : C^∞⟮𝓘(ℝ).prod I, SmoothMappingTorus φ; 𝓘(ℝ), ℝ⟯)
    (hH : SatisfiesConditionH (SmoothMappingTorus.mk φ 0 x₀) α)
    {μ : Measure (SmoothMappingTorus φ)} :
    let _ : CompactSpace (SmoothMappingTorus φ) := compactSpace_smoothMappingTorus φ
    let p := SmoothMappingTorus.mk φ 0 x₀
    IsErgodicProbMeasure (toFlow (α • suspensionTimeSection φ) (le_top : 1 ≤ (⊤ : ℕ∞))) μ →
      μ ≠ Measure.dirac p → μ ((SmoothMappingTorus.flow φ).orbit p) = 0 := by
  intro _ p hμ hne_dirac; have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let X₀ := suspensionTimeSection φ; let ψ := SmoothMappingTorus.flow φ
  let ϕ := toFlow (α • X₀) (le_top : 1 ≤ (⊤ : ℕ∞))
  have hflow_X₀ : toFlow X₀ (le_top : 1 ≤ (⊤ : ℕ∞)) = ψ := toFlow_suspensionTimeSection φ
  have hμ_p : μ {p} = 0 := by
    rcases hμ.eq_zero_or_one (measurableSet_singleton p)
      (stationarySet_toFlow_smul_suspensionTimeSection φ x₀ α hH ▸ ϕ.isInvariant_stationarySet)
      with h0 | h1
    · exact h0
    · refine (hne_dirac (Measure.ext fun B hB ↦ ?_)).elim
      rw [← measure_inter_add_sdiff B (measurableSet_singleton p), measure_mono_null
        (sdiff_subset_compl B {p}) ((prob_compl_eq_zero_iff (measurableSet_singleton p)).mpr h1),
        add_zero, Measure.dirac_apply' p hB]
      by_cases hpB : p ∈ B <;> simp [hpB, h1, inter_singleton_eq_empty.mpr]
  have hinj_ψ := injective_smoothMappingTorus_flow_of_minimal φ hmin p
  let g : ℝ → ℝ := fun u ↦ α (ψ u p)
  have hg_cdiff : ContDiff ℝ 1 g := (contMDiff_iff_contDiff.mp (α.contMDiff.comp
    ((SmoothMappingTorus.contMDiff_uncurry_flow φ).comp
      (contMDiff_id.prodMk contMDiff_const)))).of_le
    (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hg0 : g 0 = 0 := by change α (ψ 0 p) = 0; rw [ψ.map_zero_apply]; exact hH.1
  have hg_pos : ∀ u ≠ 0, 0 < g u := fun u hu ↦
    hH.2.1 (ψ u p) fun h ↦ hu (hinj_ψ (h.trans (ψ.map_zero_apply p).symm))
  have hg_le : ∀ u, g u ≤ 1 := fun u ↦ hH.2.2.1 (ψ u p)
  obtain ⟨σ₁, _, hσ₁_mono, _, hσ₁_deriv, hσ₁_range⟩ :=
    exists_pos_ray_reparam hg_cdiff hg0 hg_pos hg_le
  obtain ⟨σ₂_raw, _, hσ₂_raw_mono, _, hσ₂_raw_deriv, hσ₂_raw_range⟩ := exists_pos_ray_reparam
    (hg_cdiff.comp contDiff_neg) (by simp [hg0]) (fun u hu ↦ hg_pos (-u) (neg_ne_zero.mpr hu))
    (fun u ↦ hg_le (-u))
  let σ₂ : ℝ → ℝ := fun s ↦ -σ₂_raw (-s)
  have hσ₂_mono : StrictMono σ₂ := fun _ _ hab ↦ neg_lt_neg (hσ₂_raw_mono (neg_lt_neg hab))
  have hσ₂_deriv : ∀ s : ℝ, HasDerivAt σ₂ (g (σ₂ s)) s := fun s ↦ by
    convert ((hσ₂_raw_deriv (-s)).scomp s (hasDerivAt_id s).neg).neg using 1 <;> [rfl; simp [σ₂]]
  have hσ₂_range : range σ₂ = Iio 0 := by
    ext t; simp only [σ₂, mem_range, mem_Iio]; refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ht ↦ ?_⟩
    · linarith [mem_Ioi.mp (hσ₂_raw_range ▸ ⟨-s, rfl⟩ : σ₂_raw (-s) ∈ Ioi 0)]
    · obtain ⟨u, hu⟩ : -t ∈ range σ₂_raw := hσ₂_raw_range.symm ▸ neg_pos.mpr ht
      exact ⟨-u, by simp [hu]⟩
  have htraj : ∀ (σ : ℝ → ℝ), (∀ s, HasDerivAt σ (g (σ s)) s) →
      ∀ s : ℝ, ϕ s (ψ (σ 0) p) = ψ (σ s) p := fun σ hderiv s ↦ by
    let γ : ℝ → SmoothMappingTorus φ := fun u ↦ ψ (σ u) p
    have hic : IsMIntegralCurve γ (α • X₀) := fun u ↦ by
      have hX := isMIntegralCurve_toFlow X₀ (le_top : 1 ≤ (⊤ : ℕ∞)) p (σ u); rw [hflow_X₀] at hX
      have hL : ((1 : ℝ →L[ℝ] ℝ).smulRight (X₀ (γ u))).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (α (γ u))) =
          (1 : ℝ →L[ℝ] ℝ).smulRight ((α • X₀) (γ u)) := by ext1; simp
      exact hL ▸ HasMFDerivAt.comp u hX (hderiv u).hasFDerivAt.hasMFDerivAt
    exact toFlow_eq_of_isMIntegralCurve (α • X₀) (le_top : 1 ≤ (⊤ : ℕ∞)) hic s
  have horb_zero : ∀ (σ : ℝ → ℝ), StrictMono σ → (∀ s, HasDerivAt σ (g (σ s)) s) →
      μ (ϕ.orbit (ψ (σ 0) p)) = 0 := fun σ hmono hderiv ↦
    measure_orbit_eq_zero_of_injective hμ.isInvariantProbMeasure fun s₁ s₂ hs ↦
      hmono.injective (hinj_ψ ((htraj σ hderiv s₁).symm.trans (hs.trans (htraj σ hderiv s₂))))
  have horb_decomp : ψ.orbit p ⊆ {p} ∪ ϕ.orbit (ψ (σ₁ 0) p) ∪ ϕ.orbit (ψ (σ₂ 0) p) := by
    rintro _ ⟨t, rfl⟩; rcases lt_trichotomy t 0 with ht | rfl | ht
    · obtain ⟨s, rfl⟩ : t ∈ range σ₂ := hσ₂_range.symm ▸ ht
      exact Or.inr ⟨s, htraj σ₂ hσ₂_deriv s⟩
    · exact Or.inl (Or.inl (ψ.map_zero_apply p))
    · obtain ⟨s, rfl⟩ : t ∈ range σ₁ := hσ₁_range.symm ▸ ht
      exact Or.inl (Or.inr ⟨s, htraj σ₁ hσ₁_deriv s⟩)
  exact measure_mono_null horb_decomp (measure_union_null
    (measure_union_null hμ_p (horb_zero σ₁ hσ₁_mono hσ₁_deriv))
    (horb_zero σ₂ hσ₂_mono hσ₂_deriv))
/-- **Sufficient condition for statistical triviality** (ergodic version): divergence of $\gamma$
against non-atomic ergodic measures of $\varphi$ forces `ergodicFlowMeasures` to `{dirac p}`. -/
theorem ergodicFlowMeasures_eq_singleton_dirac_of_lintegral_returnTime_eq_top [Infinite M]
    (φ : M ≃ₘ⟮I, I⟯ M) (hmin : ∀ x : M, Dense (range fun k : ℤ ↦ (φ ^ k) x))
    [MeasurableSpace (SmoothMappingTorus φ)] [BorelSpace (SmoothMappingTorus φ)] (x₀ : M)
    (α : C^∞⟮𝓘(ℝ).prod I, SmoothMappingTorus φ; 𝓘(ℝ), ℝ⟯)
    (hH : SatisfiesConditionH (SmoothMappingTorus.mk φ 0 x₀) α)
    (hdiv : ∀ (μ : Measure M) [IsProbabilityMeasure μ] [NullSingletonClass μ],
      Ergodic ⇑φ μ → ∫⁻ y, suspensionReturnTime φ x₀ α y ∂μ = ⊤) :
    let _ : CompactSpace (SmoothMappingTorus φ) := compactSpace_smoothMappingTorus φ
    ergodicFlowMeasures (toFlow (α • suspensionTimeSection φ) (le_top : 1 ≤ (⊤ : ℕ∞))) =
      {Measure.dirac (SmoothMappingTorus.mk φ 0 x₀)} := by
  let _ : CompactSpace (SmoothMappingTorus φ) := compactSpace_smoothMappingTorus φ
  let p := SmoothMappingTorus.mk φ 0 x₀; let X₀ := suspensionTimeSection φ
  let ψ := SmoothMappingTorus.flow φ; let ϕ := toFlow (α • X₀) (le_top : 1 ≤ (⊤ : ℕ∞))
  have hflow_X₀ : toFlow X₀ (le_top : 1 ≤ (⊤ : ℕ∞)) = ψ := toFlow_suspensionTimeSection φ
  refine Subset.antisymm (fun μ_tilde hμ_tilde ↦ ?_) (singleton_subset_iff.mpr (by
    rw [dirac_mem_ergodicFlowMeasures_iff, stationarySet_toFlow_smul]; exact Or.inl hH.1))
  rw [mem_singleton_iff]; by_contra hne_dirac
  let Ω' : Set (SmoothMappingTorus φ) := (ψ.orbit p)ᶜ
  have horb_meas : MeasurableSet (ψ.orbit p) := by
    rw [show ψ.orbit p = ⋃ N : ℕ, (fun t : ℝ ↦ ψ t p) '' Icc (-(N : ℝ)) (N : ℝ) by
      ext z; simp only [mem_orbit_iff, mem_iUnion, mem_image, mem_Icc]
      exact ⟨fun ⟨t, ht⟩ ↦ let ⟨N, hN⟩ := exists_nat_ge |t|; ⟨N, t, abs_le.mp hN, ht⟩,
        fun ⟨_, t, _, ht⟩ ↦ ⟨t, ht⟩⟩]
    exact MeasurableSet.iUnion fun _ ↦
      (isCompact_Icc.image (ψ.continuous continuous_id continuous_const)).isClosed.measurableSet
  have hΩ'_ψ : IsInvariant ψ Ω' := isInvariant_compl_iff.mpr (ψ.isInvariant_orbit p)
  have hα_pos_Ω' : ∀ q ∈ Ω', 0 < α q := fun q hq ↦
    hH.2.1 q fun hqp ↦ hq (hqp ▸ ⟨0, ψ.map_zero_apply p⟩)
  have hreparam : ∀ q ∈ Ω', ∀ t : ℝ, ϕ (integralReparam ψ α q t) q = ψ t q := fun q hq t ↦ by
    have hstep := toFlow_smul_integralReparam α X₀ (le_top : 1 ≤ (⊤ : ℕ∞))
      (fun u ↦ by rw [hflow_X₀]; exact hα_pos_Ω' _ (hΩ'_ψ u hq)) (fun _ ↦ hH.2.2.1 _) t
    rwa [hflow_X₀] at hstep
  have hμ_compl : μ_tilde Ω'ᶜ = 0 := compl_compl (ψ.orbit p) ▸
    measure_orbit_basepoint_eq_zero_of_ne_dirac φ hmin x₀ α hH hμ_tilde hne_dirac
  have _ : IsProbabilityMeasure μ_tilde := hμ_tilde.isProbabilityMeasure
  let ν := μ_tilde.withDensity (fun q ↦ ENNReal.ofReal (α q))
  have _ : IsFiniteMeasure ν := isFiniteMeasure_withDensity_of_le_one hH.2.2.1
  have hν_ne_zero : ν univ ≠ 0 :=
    withDensity_univ_ne_zero_of_pos α.contMDiff.continuous hα_pos_Ω' hμ_compl
  let ν₀ : Measure (SmoothMappingTorus φ) := (ν univ)⁻¹ • ν
  have hν₀_erg : IsErgodicProbMeasure ψ ν₀ :=
    isErgodicProbMeasure_smul_withDensity_of_timeChange α.contMDiff.continuous hH.2.2.1
      horb_meas.compl hΩ'_ψ hα_pos_Ω' hreparam hμ_tilde hμ_compl
  have hF_meas : Measurable (fun q : SmoothMappingTorus φ ↦ ENNReal.ofReal ((α q)⁻¹)) :=
    ENNReal.measurable_ofReal.comp α.contMDiff.continuous.measurable.inv
  have hint_ν : ∫⁻ q, ENNReal.ofReal ((α q)⁻¹) ∂ν = 1 := by
    have hw_meas : Measurable (fun q : SmoothMappingTorus φ ↦ ENNReal.ofReal (α q)) :=
      ENNReal.measurable_ofReal.comp α.contMDiff.continuous.measurable
    have hae : (fun q ↦ ENNReal.ofReal (α q) * ENNReal.ofReal ((α q)⁻¹)) =ᵐ[μ_tilde]
        fun _ ↦ 1 := by
      rw [Filter.EventuallyEq, ae_iff]; refine measure_mono_null (fun q hq ↦ ?_) hμ_compl
      by_contra hq_not; have hpos := hα_pos_Ω' q (not_not.mp hq_not)
      exact hq (by
        rw [← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one])
    dsimp only [ν]; rw [lintegral_withDensity_eq_lintegral_mul₀ hw_meas.aemeasurable
      hF_meas.aemeasurable]
    change ∫⁻ q, ENNReal.ofReal (α q) * ENNReal.ofReal ((α q)⁻¹) ∂μ_tilde = 1
    rw [lintegral_congr_ae hae, lintegral_const, one_mul, measure_univ]
  obtain ⟨μ, hμ_prob, hμ_erg, hdisint⟩ :=
    exists_ergodic_disintegration_smoothMappingTorus φ hν₀_erg
  have _ : NullSingletonClass μ := nullSingletonClass_of_minimal_ergodic φ.toHomeomorph
    (fun x ↦ by simpa only [diffeomorph_toHomeomorph_zpow_apply] using hmin x) hμ_erg
  have hae_ret : suspensionReturnTime φ x₀ α =ᵐ[μ] fun x : M ↦
      ∫⁻ s in Ico (0 : ℝ) 1, ENNReal.ofReal ((α (SmoothMappingTorus.mk φ s x))⁻¹) ∂volume := by
    rw [Filter.EventuallyEq, ae_iff]; refine measure_mono_null (fun x hx ↦ ?_)
      (measure_union_null (measure_singleton x₀) (measure_singleton (φ.symm x₀)))
    by_contra hnot; simp only [mem_union, mem_singleton_iff, not_or] at hnot
    exact hx ((suspensionReturnTime_of_ne φ x₀ α hnot.1
      (fun h ↦ hnot.2 (by rw [← h, φ.symm_apply_apply]))).trans
      (setLIntegral_congr Ico_ae_eq_Icc.symm))
  have hint_eq : ∫⁻ x, suspensionReturnTime φ x₀ α x ∂μ = (ν univ)⁻¹ := by
    rw [lintegral_congr_ae hae_ret, ← hdisint hF_meas]; dsimp only [ν₀]
    rw [lintegral_smul_measure, hint_ν, smul_eq_mul, mul_one]
  exact (ENNReal.inv_ne_top.mpr hν_ne_zero) (hint_eq ▸ hdiv μ hμ_erg)
/-- **Sufficient condition for statistical triviality** (full invariant-measure version). -/
theorem invariantFlowMeasures_eq_singleton_dirac_of_lintegral_returnTime_eq_top
    [SecondCountableTopology M] [Infinite M] (φ : M ≃ₘ⟮I, I⟯ M)
    (hmin : ∀ x : M, Dense (range fun k : ℤ ↦ (φ ^ k) x))
    [MeasurableSpace (SmoothMappingTorus φ)] [BorelSpace (SmoothMappingTorus φ)] (x₀ : M)
    (α : C^∞⟮𝓘(ℝ).prod I, SmoothMappingTorus φ; 𝓘(ℝ), ℝ⟯)
    (hH : SatisfiesConditionH (SmoothMappingTorus.mk φ 0 x₀) α)
    (hdiv : ∀ (μ : Measure M) [IsProbabilityMeasure μ] [NullSingletonClass μ],
      Ergodic ⇑φ μ → ∫⁻ y, suspensionReturnTime φ x₀ α y ∂μ = ⊤) :
    let _ : CompactSpace (SmoothMappingTorus φ) := compactSpace_smoothMappingTorus φ
    invariantFlowMeasures (toFlow (α • suspensionTimeSection φ) (le_top : 1 ≤ (⊤ : ℕ∞))) =
      {Measure.dirac (SmoothMappingTorus.mk φ 0 x₀)} := by
  let _ : CompactSpace (SmoothMappingTorus φ) := compactSpace_smoothMappingTorus φ
  let _ : MetricSpace (SmoothMappingTorus φ) := metrizableSpaceMetric (SmoothMappingTorus φ)
  exact invariantFlowMeasures_eq_singleton_dirac_of_isAttractingCenter_singleton
    (by rw [stationarySet_toFlow_smul]; exact Or.inl hH.1)
    (isAttractingCenter_singleton_of_ergodicFlowMeasures_eq_singleton_dirac
      (ergodicFlowMeasures_eq_singleton_dirac_of_lintegral_returnTime_eq_top
        φ hmin x₀ α hH hdiv)).2
end SufficientCondition
end ConditionHAndReturnTime

/-! ### 3. Explicit 5-dimensional smooth Riemannian suspension manifold and Step 1 vector field -/

section FlowConjugationBridge
private lemma isTopChaoticStatTrivial_of_homeomorph_conj {N₁ N₂ : Type*} [TopologicalSpace N₁]
    [MeasurableSpace N₁] [BorelSpace N₁] [TopologicalSpace N₂] [T1Space N₂]
    [MeasurableSpace N₂] [BorelSpace N₂] (e : N₁ ≃ₜ N₂) {ϕ₁ : Flow ℝ N₁} {ϕ₂ : Flow ℝ N₂}
    (hconj : ∀ t x, e (ϕ₁ t x) = ϕ₂ t (e x)) {p₁ : N₁} (hdense₁ : ∃ x₁ : N₁, Dense (ϕ₁.orbit x₁))
    (hstat₁ : ϕ₁.stationarySet = {p₁}) (herg₁ : ergodicFlowMeasures ϕ₁ = {Measure.dirac p₁}) :
    IsTopChaoticStatTrivial ϕ₂ ∧ ϕ₂.stationarySet = {e p₁} ∧
      ergodicFlowMeasures ϕ₂ = {Measure.dirac (e p₁)} := by
  have hdense₂ : ∃ x₂ : N₂, Dense (ϕ₂.orbit x₂) := by
    obtain ⟨x₁, hx₁⟩ := hdense₁; refine ⟨e x₁, ?_⟩
    rw [show ϕ₂.orbit (e x₁) = e '' ϕ₁.orbit x₁ by
      ext y; exact ⟨fun ⟨t, ht⟩ ↦ ⟨ϕ₁ t x₁, ⟨t, rfl⟩, ht ▸ hconj t x₁⟩,
        fun ⟨_, ⟨t, rfl⟩, hy⟩ ↦ ⟨t, hy ▸ (hconj t x₁).symm⟩⟩]
    exact e.surjective.denseRange.dense_image e.continuous hx₁
  have hstat₂ : ϕ₂.stationarySet = {e p₁} := by
    ext y; obtain ⟨x, rfl⟩ := e.surjective y
    simp only [mem_stationarySet_iff, isStationaryPt_iff, mem_singleton_iff, e.injective.eq_iff]
    rw [show (∀ t : ℝ, ϕ₂ t (e x) = e x) ↔ x ∈ ϕ₁.stationarySet by
      simp only [← hconj, e.injective.eq_iff, mem_stationarySet_iff, isStationaryPt_iff],
      hstat₁, mem_singleton_iff]
  have herg₂ : ergodicFlowMeasures ϕ₂ = {Measure.dirac (e p₁)} := by
    refine Subset.antisymm (fun μ₂ hμ₂ ↦ ?_) (singleton_subset_iff.mpr
      (dirac_mem_ergodicFlowMeasures_iff.mpr (hstat₂ ▸ mem_singleton _)))
    have _ : IsProbabilityMeasure μ₂ := hμ₂.isProbabilityMeasure
    let μ₁ : Measure N₁ := Measure.map e.symm μ₂
    have hmeas_symm := e.symm.continuous.measurable; have hmeas_e := e.continuous.measurable
    have hμ₁_prob : IsProbabilityMeasure μ₁ :=
      ⟨by rw [Measure.map_apply hmeas_symm MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hμ₁_inv : IsInvariantProbMeasure ϕ₁ μ₁ :=
      (isInvariantProbMeasure_iff_measurePreserving).mpr ⟨hμ₁_prob, fun t ↦
        ⟨(ϕ₁.continuous_toFun t).measurable, by
          have hmp₂ :=
            (isInvariantProbMeasure_iff_measurePreserving.mp hμ₂.isInvariantProbMeasure).2 t
          rw [Measure.map_map (ϕ₁.continuous_toFun t).measurable hmeas_symm,
            show ϕ₁ t ∘ e.symm = e.symm ∘ ϕ₂ t by ext y; apply e.injective; simp [hconj],
            ← Measure.map_map hmeas_symm hmp₂.measurable, hmp₂.map_eq]⟩⟩
    have hμ₁_erg : IsErgodicProbMeasure ϕ₁ μ₁ := ⟨hμ₁_inv, fun B hB hB_inv ↦ by
      rw [Measure.map_apply hmeas_symm hB]
      refine hμ₂.eq_zero_or_one (hB.preimage hmeas_symm) fun t y hy ↦ ?_
      obtain ⟨x, rfl⟩ := e.surjective y; rw [mem_preimage, ← hconj t x, e.symm_apply_apply]
      exact hB_inv t (by simpa using hy)⟩
    have hμ₁_eq : μ₁ = Measure.dirac p₁ := mem_singleton_iff.mp (herg₁ ▸ hμ₁_erg)
    rw [mem_singleton_iff, show μ₂ = Measure.map e μ₁ by
      rw [Measure.map_map hmeas_e hmeas_symm, e.self_comp_symm, Measure.map_id],
      hμ₁_eq, Measure.map_dirac' hmeas_e p₁]
  exact ⟨⟨hdense₂, e p₁, hstat₂, herg₂⟩, hstat₂, herg₂⟩
end FlowConjugationBridge

section FiveDimConstruction
/-- Model vector space $\mathbb{R} \times \mathbb{R}^4$ of the 5D suspension manifold. -/
abbrev suspensionModelSpace : Type := ℝ × (Fin 4 → ℝ)
/-- Boundaryless model with corners $\mathcal{I}(\mathbb{R}) \times \mathcal{I}(\mathbb{R})^4$. -/
abbrev suspensionModel : ModelWithCorners ℝ suspensionModelSpace
    (ModelProd ℝ (ModelPi fun _ : Fin 4 ↦ ℝ)) := 𝓘(ℝ).prod (ModelWithCorners.pi fun _ ↦ 𝓘(ℝ))
/-- Smooth mapping torus of `liouvilleTranslationDiffeomorph 4 ∞` over `UnitAddTorus (Fin 4)`. -/
abbrev BaseSuspension : Type := SmoothMappingTorus (liouvilleTranslationDiffeomorph 4 ∞)
private abbrev f₄ := liouvilleTranslationDiffeomorph 4 ∞
private abbrev hmin_f₄ := dense_range_zpow_toHomeomorph_liouvilleTranslationDiffeomorph 4 ∞
/-- Chosen $C^\infty$ Riemannian metric on `BaseSuspension`. -/
def suspensionMetric : ContMDiffRiemannianMetric suspensionModel ∞ suspensionModelSpace
    (TangentSpace suspensionModel : BaseSuspension → Type _) :=
  let _ : CompactSpace BaseSuspension := compactSpace_smoothMappingTorus f₄
  Classical.choice (nonempty_contMDiffRiemannianMetric (IB := suspensionModel) (n := (⊤ : ℕ∞))
    (B := BaseSuspension) (F := suspensionModelSpace)
    (E := (TangentSpace suspensionModel : BaseSuspension → Type _)))
/-- The 5-dimensional compact connected boundaryless smooth Riemannian suspension manifold. -/
abbrev SuspensionManifold : Type := WithMetric suspensionMetric
private abbrev toΩ := WithMetric.toWithMetric suspensionMetric
scoped instance instCompactSpaceSuspensionManifold : CompactSpace SuspensionManifold :=
  let _ : CompactSpace BaseSuspension := compactSpace_smoothMappingTorus f₄
  (WithMetric.homeomorph suspensionMetric).symm.compactSpace
scoped instance instConnectedSpaceSuspensionManifold : ConnectedSpace SuspensionManifold :=
  let _ : ConnectedSpace (UnitAddTorus (Fin 4)) := unitAddTorus_connectedSpace_fin_four
  let _ : ConnectedSpace BaseSuspension := connectedSpace_smoothMappingTorus f₄
  (WithMetric.homeomorph suspensionMetric).symm.surjective.connectedSpace
    (WithMetric.homeomorph suspensionMetric).symm.continuous
scoped instance instT2SpaceSuspensionManifold : T2Space SuspensionManifold :=
  (WithMetric.homeomorph suspensionMetric).isEmbedding.t2Space
scoped instance instSecondCountableSuspensionManifold :
    SecondCountableTopology SuspensionManifold :=
  (WithMetric.homeomorph suspensionMetric).secondCountableTopology
/-- Riemannian distance metric space structure on `SuspensionManifold`. -/
scoped instance instMetricSpaceSuspensionManifold : MetricSpace SuspensionManifold :=
  TauCeti.MetricSpace.ofRiemannianMetric suspensionModel SuspensionManifold
scoped instance instIsRiemannianManifoldSuspensionManifold :
    IsRiemannianManifold suspensionModel SuspensionManifold := ⟨fun _ _ ↦ rfl⟩
/-- The model vector space of `SuspensionManifold` has real dimension $5$. -/
theorem finrank_suspensionModelSpace : Module.finrank ℝ suspensionModelSpace = 5 := by
  simp [suspensionModelSpace]
/-- Every tangent space of `SuspensionManifold` has real dimension $5$. -/
theorem finrank_tangentSpace_suspensionManifold (q : SuspensionManifold) :
    Module.finrank ℝ (TangentSpace suspensionModel q) = 5 := finrank_suspensionModelSpace
/-- Basepoint singularity $p = [0, 0] \in \Omega$ of the suspension vector field. -/
def stepOneSingularity : SuspensionManifold := WithMetric.toWithMetric suspensionMetric
  (SmoothMappingTorus.mk (liouvilleTranslationDiffeomorph 4 ∞) 0 0)
lemma stepOneSingularity_def : stepOneSingularity = WithMetric.toWithMetric suspensionMetric
    (SmoothMappingTorus.mk (liouvilleTranslationDiffeomorph 4 ∞) 0 0) := by rfl
/-- Nowhere-vanishing $C^\infty$ suspension time vector field $X_0$ on `SuspensionManifold`. -/
def stepOneBaseVectorField : Cₛ^∞⟮suspensionModel; suspensionModelSpace,
    (TangentSpace suspensionModel : SuspensionManifold → Type _)⟯ where
  toFun z := suspensionTimeSection (liouvilleTranslationDiffeomorph 4 ∞) z.ofWithMetric
  contMDiff_toFun := (((WithMetric.contMDiff_toWithMetric (g := suspensionMetric)
    (k := ∞)).contMDiff_tangentMap le_rfl).comp ((suspensionTimeSection f₄).contMDiff.comp
      WithMetric.contMDiff_ofWithMetric)).congr fun _ ↦ by
    simp only [Function.comp_apply, tangentMap, WithMetric.mfderiv_toWithMetric_apply]
@[simp, grind =] lemma stepOneBaseVectorField_apply (z : SuspensionManifold) :
    stepOneBaseVectorField z =
      suspensionTimeSection (liouvilleTranslationDiffeomorph 4 ∞) z.ofWithMetric := by rfl
/-- `stepOneBaseVectorField` is nowhere vanishing on `SuspensionManifold`. -/
theorem stepOneBaseVectorField_ne_zero (z : SuspensionManifold) : stepOneBaseVectorField z ≠ 0 :=
  stepOneBaseVectorField_apply z ▸ suspensionTimeSection_ne_zero f₄ z.ofWithMetric
private lemma toFlow_smul_stepOneBaseVectorField_conj
    (α : C^∞⟮suspensionModel, SuspensionManifold; 𝓘(ℝ), ℝ⟯) (t : ℝ) (y : BaseSuspension) :
    let _ : CompactSpace BaseSuspension := compactSpace_smoothMappingTorus f₄
    let α₀ : C^∞⟮suspensionModel, BaseSuspension; 𝓘(ℝ), ℝ⟯ :=
      α.comp ⟨toΩ, WithMetric.contMDiff_toWithMetric⟩
    (WithMetric.homeomorph suspensionMetric).symm
      (toFlow (α₀ • suspensionTimeSection f₄) (le_top : 1 ≤ (⊤ : ℕ∞)) t y) =
      toFlow (α • stepOneBaseVectorField) (le_top : 1 ≤ (⊤ : ℕ∞)) t
        ((WithMetric.homeomorph suspensionMetric).symm y) := by
  intro _ α₀; simp only [WithMetric.coe_homeomorph_symm]
  let γ₀ : ℝ → BaseSuspension := fun s ↦
    toFlow (α₀ • suspensionTimeSection f₄) (le_top : 1 ≤ (⊤ : ℕ∞)) s y
  have hic : IsMIntegralCurve (fun s ↦ toΩ (γ₀ s)) (α • stepOneBaseVectorField) := fun s ↦ by
    have hcomp := (WithMetric.hasMFDerivAt_toWithMetric (g := suspensionMetric) (γ₀ s)).comp s
      (isMIntegralCurve_toFlow (α₀ • suspensionTimeSection f₄) (le_top : 1 ≤ (⊤ : ℕ∞)) y s)
    have hL : (ContinuousLinearMap.id ℝ (TangentSpace suspensionModel (γ₀ s))).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((α₀ • suspensionTimeSection f₄) (γ₀ s))) =
        (1 : ℝ →L[ℝ] ℝ).smulRight ((α • stepOneBaseVectorField) (toΩ (γ₀ s))) := by
      rw [ContinuousLinearMap.id_comp]; congr 1
      simp only [ContMDiffSection.smul_apply, stepOneBaseVectorField_apply]; rfl
    exact hL ▸ hcomp
  simpa [γ₀] using (toFlow_eq_of_isMIntegralCurve (α • stepOneBaseVectorField)
    (le_top : 1 ≤ (⊤ : ℕ∞)) hic t).symm
/-! #### Normal coordinate chart $(V, \tilde{V}, \xi)$ and smooth radial cutoff lifter -/
/-- Geodesic normal radius $r_0 > 0$ around `stepOneSingularity` on `SuspensionManifold`. -/
def stepOneNormalRadius : ℝ := (TauCeti.Manifold.exists_isNormalDomain_ball
  (I := suspensionModel) (M := SuspensionManifold) stepOneSingularity).choose / 2
/-- Positivity $0 < r_0$ of `stepOneNormalRadius`. -/
theorem stepOneNormalRadius_pos : 0 < stepOneNormalRadius := half_pos
  (TauCeti.Manifold.exists_isNormalDomain_ball
    (I := suspensionModel) (M := SuspensionManifold) stepOneSingularity).choose_spec.1
/-- The tangent ball $B(0, 2 r_0)$ at `stepOneSingularity` is a Riemannian normal domain. -/
theorem isNormalDomain_stepOneSingularity_two_mul :
    TauCeti.Manifold.IsNormalDomain suspensionModel SuspensionManifold stepOneSingularity
      (ball 0 (2 * stepOneNormalRadius)) := by
  rw [show 2 * stepOneNormalRadius = (TauCeti.Manifold.exists_isNormalDomain_ball
    (I := suspensionModel) (M := SuspensionManifold) stepOneSingularity).choose by
    rw [stepOneNormalRadius]; ring]
  exact (TauCeti.Manifold.exists_isNormalDomain_ball
    (I := suspensionModel) (M := SuspensionManifold) stepOneSingularity).choose_spec.2
/-- Orthonormal linear isometry identifying $T_p\Omega$ with $\mathbb{R}^5$. -/
def stepOneTangentLinearIsometry :
    TangentSpace suspensionModel stepOneSingularity ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 5) :=
  ((stdOrthonormalBasis ℝ (TangentSpace suspensionModel stepOneSingularity)).reindex
    (finCongr (finrank_tangentSpace_suspensionManifold stepOneSingularity))).repr
/-- Rescaled geodesic normal coordinate map $\xi \colon \Omega \to \mathbb{R}^5$. -/
def stepOneChart (q : SuspensionManifold) : EuclideanSpace ℝ (Fin 5) :=
  stepOneNormalRadius⁻¹ • stepOneTangentLinearIsometry (TauCeti.Manifold.riemannianLog
    suspensionModel SuspensionManifold stepOneSingularity (ball 0 (2 * stepOneNormalRadius)) q)
lemma stepOneChart_def (q : SuspensionManifold) : stepOneChart q =
    stepOneNormalRadius⁻¹ • stepOneTangentLinearIsometry (TauCeti.Manifold.riemannianLog
      suspensionModel SuspensionManifold stepOneSingularity
      (ball 0 (2 * stepOneNormalRadius)) q) := by rfl
/-- For $r \le 2 r_0$, $\exp_p(B(0, r)) = B_\Omega(p, r)$. -/
theorem image_riemannianExp_ball_stepOneSingularity {r : ℝ}
    (hr_le : r ≤ 2 * stepOneNormalRadius) :
    TauCeti.Manifold.riemannianExp suspensionModel SuspensionManifold stepOneSingularity ''
        ball 0 r = ball stepOneSingularity r := by
  rw [isNormalDomain_stepOneSingularity_two_mul.image_riemannianExp_ball (ball_subset_ball hr_le)]
  ext q; simp [mem_ball]
/-- `stepOneChart` maps `stepOneSingularity` to $0 \in \mathbb{R}^5$. -/
@[simp, grind =] theorem stepOneChart_self : stepOneChart stepOneSingularity = 0 := by
  rw [stepOneChart_def, isNormalDomain_stepOneSingularity_two_mul.riemannianLog_self,
    LinearIsometryEquiv.map_zero, smul_zero]
/-- `stepOneChart` is $C^\infty$ on $\tilde{V} = B_\Omega(p, 2 r_0)$. -/
theorem contMDiffOn_stepOneChart : ContMDiffOn suspensionModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ∞
    stepOneChart (ball stepOneSingularity (2 * stepOneNormalRadius)) := by
  rw [← image_riemannianExp_ball_stepOneSingularity le_rfl]
  exact ((stepOneTangentLinearIsometry.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    ).const_smul stepOneNormalRadius⁻¹).contMDiff.comp_contMDiffOn
    isNormalDomain_stepOneSingularity_two_mul.contMDiffOn_riemannianLog
/-- On $\tilde{V} = B_\Omega(p, 2 r_0)$, $\|\xi(q)\| = d_\Omega(p, q) / r_0$. -/
theorem norm_stepOneChart_eq_of_mem_ball {q : SuspensionManifold}
    (hq : q ∈ ball stepOneSingularity (2 * stepOneNormalRadius)) :
    ‖stepOneChart q‖ = dist stepOneSingularity q / stepOneNormalRadius := by
  rw [← image_riemannianExp_ball_stepOneSingularity le_rfl] at hq; obtain ⟨v, hv, rfl⟩ := hq
  rw [stepOneChart_def, isNormalDomain_stepOneSingularity_two_mul.riemannianLog_riemannianExp hv,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr stepOneNormalRadius_pos.le),
    LinearIsometryEquiv.norm_map, div_eq_inv_mul,
    isNormalDomain_stepOneSingularity_two_mul.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv]
/-- `stepOneChart` is injective on $\tilde{V} = B_\Omega(p, 2 r_0)$. -/
theorem injOn_stepOneChart :
    InjOn stepOneChart (ball stepOneSingularity (2 * stepOneNormalRadius)) := by
  rw [← image_riemannianExp_ball_stepOneSingularity le_rfl]; intro q₁ hq₁ q₂ hq₂ heq
  rw [← TauCeti.Manifold.riemannianExp_riemannianLog hq₁,
    ← TauCeti.Manifold.riemannianExp_riemannianLog hq₂, stepOneTangentLinearIsometry.injective
      (smul_right_injective _ (inv_ne_zero stepOneNormalRadius_pos.ne') heq)]
private lemma image_stepOneChart_ball_mul {ρ : ℝ} (hρ_le : ρ ≤ 2) :
    stepOneChart '' ball stepOneSingularity (ρ * stepOneNormalRadius) = ball 0 ρ := by
  let r₀ := stepOneNormalRadius; have hr0 := stepOneNormalRadius_pos
  ext x; simp only [mem_image, mem_ball, dist_zero_right]; refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨q, hq, rfl⟩
    rw [norm_stepOneChart_eq_of_mem_ball (ball_subset_ball (by nlinarith) hq), div_lt_iff₀ hr0]
    simpa [mem_ball, dist_comm] using hq
  · let v := stepOneTangentLinearIsometry.symm (r₀ • x)
    have hv_norm : ‖v‖ = r₀ * ‖x‖ := by
      rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg hr0.le]
    have hv2 : v ∈ ball 0 (2 * r₀) := by rw [mem_ball, dist_zero_right]; nlinarith
    exact ⟨TauCeti.Manifold.riemannianExp suspensionModel SuspensionManifold stepOneSingularity v,
      by rw [dist_comm,
        isNormalDomain_stepOneSingularity_two_mul.dist_riemannianExp_eq_of_mem_ball
          Subset.rfl hv2]; nlinarith,
      by rw [stepOneChart_def,
        isNormalDomain_stepOneSingularity_two_mul.riemannianLog_riemannianExp hv2]
         simp [v, r₀, inv_smul_smul₀ hr0.ne']⟩
/-- `stepOneChart` maps $B_\Omega(p, r_0)$ onto $B^5(1)$ and $B_\Omega(p, 2 r_0)$ onto
$B^5(2)$. -/
theorem image_stepOneChart_V_and_Vtilde :
    stepOneChart '' ball stepOneSingularity stepOneNormalRadius = ball 0 1 ∧
      stepOneChart '' ball stepOneSingularity (2 * stepOneNormalRadius) = ball 0 2 :=
  ⟨by simpa only [one_mul] using image_stepOneChart_ball_mul (ρ := 1) (by norm_num),
    image_stepOneChart_ball_mul (ρ := 2) le_rfl⟩
/-- Lifts a $C^\infty$ cutoff $w \colon \mathbb{R}^5 \to \mathbb{R}$ ($w = 1$ off $B^5(1)$) to
`SuspensionManifold`. -/
def liftSuspensionRadialCutoff (w : EuclideanSpace ℝ (Fin 5) → ℝ) (hw_smooth : ContDiff ℝ ∞ w)
    (hw_one : ∀ x, 1 ≤ ‖x‖ → w x = 1) : C^∞⟮suspensionModel, SuspensionManifold; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun q ↦ @ite ℝ (q ∈ ball stepOneSingularity (2 * stepOneNormalRadius))
      (Classical.propDecidable _) (w (stepOneChart q)) 1,
    fun q₀ ↦ by
      classical
      let p := stepOneSingularity; let r₀ := stepOneNormalRadius
      by_cases hq₀ : q₀ ∈ ball p (2 * r₀)
      · refine ((hw_smooth.contMDiff.comp_contMDiffOn contMDiffOn_stepOneChart).contMDiffAt
          (isOpen_ball.mem_nhds hq₀)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ball.mem_nhds hq₀] with q hq
        exact @ite_eq_left_iff _ _ (Classical.propDecidable _) |>.mpr fun hnot ↦ (hnot hq).elim
      · have hq₀_W : q₀ ∈ (closedBall p r₀)ᶜ := by
          simp only [mem_compl_iff, mem_ball, mem_closedBall, not_lt, not_le] at hq₀ ⊢
          linarith [stepOneNormalRadius_pos]
        refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hq₀_W] with q hq
        refine (@ite_eq_right_iff _ _ (Classical.propDecidable _)).mpr fun hqV₂ ↦ hw_one _ ?_
        rw [norm_stepOneChart_eq_of_mem_ball hqV₂, one_le_div stepOneNormalRadius_pos, dist_comm]
        exact le_of_lt (by simpa [mem_compl_iff, mem_closedBall] using hq)⟩
lemma liftSuspensionRadialCutoff_apply (w : EuclideanSpace ℝ (Fin 5) → ℝ)
    (hw_smooth : ContDiff ℝ ∞ w) (hw_one : ∀ x, 1 ≤ ‖x‖ → w x = 1) (q : SuspensionManifold) :
    liftSuspensionRadialCutoff w hw_smooth hw_one q =
      @ite ℝ (q ∈ ball stepOneSingularity (2 * stepOneNormalRadius))
        (Classical.propDecidable _) (w (stepOneChart q)) 1 := by rfl
/-- On $\tilde{V} = B_\Omega(p, 2 r_0)$, `liftSuspensionRadialCutoff` evaluates to
$w(\xi(q))$. -/
theorem liftSuspensionRadialCutoff_of_mem_ball (w : EuclideanSpace ℝ (Fin 5) → ℝ)
    (hw_smooth : ContDiff ℝ ∞ w) (hw_one : ∀ x, 1 ≤ ‖x‖ → w x = 1) {q : SuspensionManifold}
    (hq : q ∈ ball stepOneSingularity (2 * stepOneNormalRadius)) :
    liftSuspensionRadialCutoff w hw_smooth hw_one q = w (stepOneChart q) :=
  liftSuspensionRadialCutoff_apply w hw_smooth hw_one q ▸
    (@ite_eq_left_iff _ _ (Classical.propDecidable _)).mpr fun hnot ↦ (hnot hq).elim
/-- Outside $V = B_\Omega(p, r_0)$, `liftSuspensionRadialCutoff` is identically $1$. -/
theorem liftSuspensionRadialCutoff_of_notMem_ball (w : EuclideanSpace ℝ (Fin 5) → ℝ)
    (hw_smooth : ContDiff ℝ ∞ w) (hw_one : ∀ x, 1 ≤ ‖x‖ → w x = 1) {q : SuspensionManifold}
    (hq : q ∉ ball stepOneSingularity stepOneNormalRadius) :
    liftSuspensionRadialCutoff w hw_smooth hw_one q = 1 := by
  classical
  rw [liftSuspensionRadialCutoff_apply]
  by_cases hq2 : q ∈ ball stepOneSingularity (2 * stepOneNormalRadius)
  · rw [@ite_eq_left_iff _ _ (Classical.propDecidable _) |>.mpr fun hnot ↦ (hnot hq2).elim]
    exact hw_one _ (by rw [norm_stepOneChart_eq_of_mem_ball hq2,
      one_le_div stepOneNormalRadius_pos, dist_comm]; simpa [mem_ball] using hq)
  · exact (@ite_eq_right_iff _ _ (Classical.propDecidable _)).mpr fun h ↦ (hq2 h).elim
/-- At `stepOneSingularity`, `liftSuspensionRadialCutoff` evaluates to $w(0)$. -/
@[simp] theorem liftSuspensionRadialCutoff_singularity (w : EuclideanSpace ℝ (Fin 5) → ℝ)
    (hw_smooth : ContDiff ℝ ∞ w) (hw_one : ∀ x, 1 ≤ ‖x‖ → w x = 1) :
    liftSuspensionRadialCutoff w hw_smooth hw_one stepOneSingularity = w 0 := by
  rw [liftSuspensionRadialCutoff_of_mem_ball w hw_smooth hw_one
    (mem_ball_self (by linarith [stepOneNormalRadius_pos])), stepOneChart_self]
/-- A lifted Euclidean cutoff vanishing only at $0$ satisfies Condition (H) at $p$. -/
theorem satisfiesConditionH_liftSuspensionRadialCutoff (w : EuclideanSpace ℝ (Fin 5) → ℝ)
    (hw_smooth : ContDiff ℝ ∞ w) (hw_one : ∀ x, 1 ≤ ‖x‖ → w x = 1) (hw0 : w 0 = 0)
    (hw_pos : ∀ x ≠ 0, 0 < w x) (hw_le : ∀ x, w x ≤ 1) :
    SatisfiesConditionH stepOneSingularity (liftSuspensionRadialCutoff w hw_smooth hw_one) := by
  let p := stepOneSingularity; let r₀ := stepOneNormalRadius
  have hsub : ball p r₀ ⊆ ball p (2 * r₀) :=
    ball_subset_ball (by linarith [stepOneNormalRadius_pos])
  refine ⟨by simp [hw0], fun q hq ↦ ?_, fun q ↦ ?_, ball p r₀, isOpen_ball,
    mem_ball_self stepOneNormalRadius_pos,
    fun q hq ↦ liftSuspensionRadialCutoff_of_notMem_ball w hw_smooth hw_one hq⟩
  · by_cases hq2 : q ∈ ball p (2 * r₀)
    · rw [liftSuspensionRadialCutoff_of_mem_ball w hw_smooth hw_one hq2]
      refine hw_pos _ fun h0 ↦ hq ?_; have hnorm : ‖stepOneChart q‖ = 0 := by rw [h0, norm_zero]
      rw [norm_stepOneChart_eq_of_mem_ball hq2, div_eq_zero_iff] at hnorm
      exact (dist_eq_zero.mp (hnorm.resolve_right stepOneNormalRadius_pos.ne')).symm
    · rw [liftSuspensionRadialCutoff_of_notMem_ball w hw_smooth hw_one (fun h1 ↦ hq2 (hsub h1))]
      exact zero_lt_one
  · by_cases hq2 : q ∈ ball p (2 * r₀)
    · rw [liftSuspensionRadialCutoff_of_mem_ball w hw_smooth hw_one hq2]; exact hw_le _
    · rw [liftSuspensionRadialCutoff_of_notMem_ball w hw_smooth hw_one (fun h1 ↦ hq2 (hsub h1))]
/-! #### Rapid-decay parameters, `stepOneAlpha`, and `stepOneVectorField` -/
private lemma exists_stepOne_tube_radii (i : ℕ) :
    ∃ ε l : ℝ, 0 < ε ∧ 0 < l ∧ l < 1 / 2 ∧ ∀ s ∈ Icc (1 - l) 1, ∀ x ∈ ball (f₄.symm 0) ε,
      toΩ (SmoothMappingTorus.mk f₄ s x) ∈
        ball stepOneSingularity (stepOneNormalRadius / ((i : ℝ) + 2)) := by
  let mkΩ : ℝ × UnitAddTorus (Fin 4) → SuspensionManifold :=
    fun q ↦ toΩ (SmoothMappingTorus.mk f₄ q.1 q.2)
  have hpt : mkΩ (1, f₄.symm 0) = stepOneSingularity := by
    dsimp only [mkΩ, stepOneSingularity, toΩ]; congr 1
    calc SmoothMappingTorus.mk f₄ 1 (f₄.symm 0)
        = SmoothMappingTorus.mk f₄ (0 + 1) (f₄.symm 0) := by ring_nf
      _ = SmoothMappingTorus.mk f₄ 0 0 := by
        rw [SmoothMappingTorus.mk_add_one, f₄.apply_symm_apply]
  let B : Set SuspensionManifold :=
    ball stepOneSingularity (stepOneNormalRadius / ((i : ℝ) + 2))
  have hcont : Continuous mkΩ :=
    WithMetric.continuous_toWithMetric.comp (SmoothMappingTorus.continuous_uncurry_mk f₄)
  have hopen : IsOpen (mkΩ ⁻¹' B) := isOpen_ball.preimage hcont
  have hmem0 : (1, f₄.symm 0) ∈ mkΩ ⁻¹' B := by
    rw [mem_preimage, hpt]; exact mem_ball_self (div_pos stepOneNormalRadius_pos (by positivity))
  obtain ⟨U₁, U₂, hU₁_open, hU₂_open, h1U₁, hxU₂, hprod⟩ :=
    isOpen_prod_iff.mp hopen 1 (f₄.symm 0) hmem0
  obtain ⟨d₁, hd₁_pos, hball₁⟩ := Metric.mem_nhds_iff.mp (hU₁_open.mem_nhds h1U₁)
  obtain ⟨ε, hε_pos, hball₂⟩ := Metric.mem_nhds_iff.mp (hU₂_open.mem_nhds hxU₂)
  refine ⟨ε, min (d₁ / 2) (1 / 4), hε_pos, lt_min (half_pos hd₁_pos) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num),
    fun s hs x hx ↦ @hprod (s, x) ⟨hball₁ ?_, hball₂ hx⟩⟩
  have hld₁ : min (d₁ / 2) (1 / 4) ≤ d₁ / 2 := min_le_left _ _
  rw [mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hs.1, hd₁_pos], by linarith [hs.2, hd₁_pos]⟩
private def stepOneTubeEps (i : ℕ) : ℝ := (exists_stepOne_tube_radii i).choose
private def stepOneTubeLen (i : ℕ) : ℝ := (exists_stepOne_tube_radii i).choose_spec.choose
private lemma stepOneTubeEps_pos (i : ℕ) : 0 < stepOneTubeEps i :=
  (exists_stepOne_tube_radii i).choose_spec.choose_spec.1
private lemma stepOneTubeLen_pos (i : ℕ) : 0 < stepOneTubeLen i :=
  (exists_stepOne_tube_radii i).choose_spec.choose_spec.2.1
private lemma stepOneTubeLen_lt_half (i : ℕ) : stepOneTubeLen i < 1 / 2 :=
  (exists_stepOne_tube_radii i).choose_spec.choose_spec.2.2.1
private lemma stepOneTube_mem_ball (i : ℕ) {s : ℝ} (hs : s ∈ Icc (1 - stepOneTubeLen i) 1)
    {x : UnitAddTorus (Fin 4)} (hx : x ∈ ball (f₄.symm 0) (stepOneTubeEps i)) :
    toΩ (SmoothMappingTorus.mk f₄ s x) ∈
      ball stepOneSingularity (stepOneNormalRadius / ((i : ℝ) + 2)) :=
  (exists_stepOne_tube_radii i).choose_spec.choose_spec.2.2.2 s hs x hx
private def stepOneBallDelta (i : ℕ) : ℝ :=
  1 / (minimalBallDenominator f₄.toHomeomorph hmin_f₄ (stepOneTubeEps_pos i) : ℝ)
private lemma stepOneBallDelta_pos (i : ℕ) : 0 < stepOneBallDelta i :=
  one_div_pos.mpr (by exact_mod_cast
    minimalBallDenominator_pos f₄.toHomeomorph hmin_f₄ (stepOneTubeEps_pos i))
/-- Rapid-decay sequence $\beta \colon \mathbb{N} \to (0, \infty)$ near `stepOneSingularity`. -/
def stepOneBeta : ℕ → ℝ
  | 0 => 1
  | i + 1 => min (stepOneBeta i / 2) (stepOneTubeLen i * stepOneBallDelta i / ((i : ℝ) + 1))
/-- Positivity of `stepOneBeta k` for every $k \in \mathbb{N}$. -/
theorem stepOneBeta_pos : ∀ k : ℕ, 0 < stepOneBeta k
  | 0 => zero_lt_one
  | i + 1 => lt_min (half_pos (stepOneBeta_pos i))
      (div_pos (mul_pos (stepOneTubeLen_pos i) (stepOneBallDelta_pos i)) (by positivity))
/-- `stepOneBeta` is strictly decreasing on $\mathbb{N}$. -/
theorem stepOneBeta_strictAnti : StrictAnti stepOneBeta :=
  strictAnti_nat_of_succ_lt fun k ↦ (min_le_left _ _).trans_lt (half_lt_self (stepOneBeta_pos k))
private def stepOneEuclideanCutoff : EuclideanSpace ℝ (Fin 5) → ℝ :=
  (exists_contDiff_rapidDecayCutoff 5 (β := stepOneBeta) rfl stepOneBeta_strictAnti
    stepOneBeta_pos).choose
private lemma stepOneEuclideanCutoff_spec :
    ContDiff ℝ ∞ stepOneEuclideanCutoff ∧ (∀ x, stepOneEuclideanCutoff x ∈ Icc 0 1) ∧
    (∀ x, stepOneEuclideanCutoff x = 0 ↔ x = 0) ∧
    (∀ (i : ℕ) (x : EuclideanSpace ℝ (Fin 5)),
      x ∈ ball 0 (1 / ((i : ℝ) + 1)) → |stepOneEuclideanCutoff x| ≤ stepOneBeta i) ∧
    (∀ x, 1 ≤ ‖x‖ → stepOneEuclideanCutoff x = 1) := by
  obtain ⟨h1, h2, h3, h4, h5, -, -, -⟩ := (exists_contDiff_rapidDecayCutoff 5
    (β := stepOneBeta) rfl stepOneBeta_strictAnti stepOneBeta_pos).choose_spec
  exact ⟨h1, h2, h3, h4, h5⟩
/-- Smooth rapid-decay scalar multiplier $\alpha \in C^\infty(\Omega, [0, 1])$. -/
def stepOneAlpha : C^∞⟮suspensionModel, SuspensionManifold; 𝓘(ℝ), ℝ⟯ :=
  liftSuspensionRadialCutoff stepOneEuclideanCutoff stepOneEuclideanCutoff_spec.1
    stepOneEuclideanCutoff_spec.2.2.2.2
/-- `stepOneAlpha` satisfies Condition (H) at `stepOneSingularity`. -/
theorem satisfiesConditionH_stepOneAlpha : SatisfiesConditionH stepOneSingularity stepOneAlpha :=
  satisfiesConditionH_liftSuspensionRadialCutoff stepOneEuclideanCutoff
    stepOneEuclideanCutoff_spec.1 stepOneEuclideanCutoff_spec.2.2.2.2
    ((stepOneEuclideanCutoff_spec.2.2.1 0).mpr rfl)
    (fun x hx ↦ lt_of_le_of_ne (stepOneEuclideanCutoff_spec.2.1 x).1
      (Ne.symm fun h0 ↦ hx ((stepOneEuclideanCutoff_spec.2.2.1 x).mp h0)))
    (fun x ↦ (stepOneEuclideanCutoff_spec.2.1 x).2)
/-- For every $q \in \Omega$, `stepOneAlpha q ∈ [0, 1]`. -/
theorem stepOneAlpha_mem_Icc (q : SuspensionManifold) : stepOneAlpha q ∈ Icc 0 1 := by
  by_cases hq : q = stepOneSingularity
  · rw [hq, satisfiesConditionH_stepOneAlpha.1]; exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨(satisfiesConditionH_stepOneAlpha.2.1 q hq).le,
      satisfiesConditionH_stepOneAlpha.2.2.1 q⟩
private lemma stepOneAlpha_le_stepOneBeta_of_mem_ball (i : ℕ) {q : SuspensionManifold}
    (hq : q ∈ ball stepOneSingularity (stepOneNormalRadius / ((i : ℝ) + 2))) :
    stepOneAlpha q ≤ stepOneBeta (i + 1) := by
  have hdiv : stepOneNormalRadius / ((i : ℝ) + 2) ≤ stepOneNormalRadius :=
    div_le_self stepOneNormalRadius_pos.le (by linarith [i.cast_nonneg (α := ℝ)])
  have hq2 : q ∈ ball stepOneSingularity (2 * stepOneNormalRadius) :=
    ball_subset_ball (by linarith [stepOneNormalRadius_pos]) hq
  have hξ_ball : stepOneChart q ∈
      ball (0 : EuclideanSpace ℝ (Fin 5)) (1 / (((i + 1 : ℕ) : ℝ) + 1)) := by
    rw [mem_ball, dist_zero_right, norm_stepOneChart_eq_of_mem_ball hq2]
    convert div_lt_div_of_pos_right (by simpa [mem_ball, dist_comm] using hq :
      dist stepOneSingularity q < stepOneNormalRadius / ((i : ℝ) + 2)) stepOneNormalRadius_pos
      using 1
    push_cast; field_simp [stepOneNormalRadius_pos.ne']; ring
  have habs := stepOneEuclideanCutoff_spec.2.2.2.1 (i + 1) (stepOneChart q) hξ_ball
  rw [← liftSuspensionRadialCutoff_of_mem_ball stepOneEuclideanCutoff
    stepOneEuclideanCutoff_spec.1 stepOneEuclideanCutoff_spec.2.2.2.2 hq2] at habs
  exact (le_abs_self _).trans habs
/-- The $C^\infty$ vector field $Y = \alpha \bullet X_0$ on `SuspensionManifold`. -/
def stepOneVectorField : Cₛ^∞⟮suspensionModel; suspensionModelSpace,
    (TangentSpace suspensionModel : SuspensionManifold → Type _)⟯ :=
  stepOneAlpha • stepOneBaseVectorField
lemma stepOneVectorField_def :
    stepOneVectorField = stepOneAlpha • stepOneBaseVectorField := by rfl
@[simp, grind =] lemma stepOneVectorField_apply (q : SuspensionManifold) :
    stepOneVectorField q = stepOneAlpha q • stepOneBaseVectorField q := by
  rw [stepOneVectorField_def]; simp
/-- The zero locus of `stepOneVectorField` is `{stepOneSingularity}`. -/
theorem zeroLocus_stepOneVectorField :
    {q : SuspensionManifold | stepOneVectorField q = 0} = {stepOneSingularity} := by
  ext q; simp only [mem_ofPred_eq, stepOneVectorField_apply, smul_eq_zero,
    stepOneBaseVectorField_ne_zero q, or_false, mem_singleton_iff]
  exact ⟨fun h0 ↦ by_contra fun hne ↦ (satisfiesConditionH_stepOneAlpha.2.1 q hne).ne' h0,
    fun hq ↦ hq ▸ satisfiesConditionH_stepOneAlpha.1⟩
/-- Norm bound $\|Y(q)\| \le \beta_{i+1}\,\sup_\Omega \|X_0\|$ on
$B_\Omega(p, r_0 / (i + 2))$. -/
theorem norm_stepOneVectorField_le_on_ball (i : ℕ) {q : SuspensionManifold}
    (hq : q ∈ ball stepOneSingularity (stepOneNormalRadius / ((i : ℝ) + 2))) :
    ‖stepOneVectorField q‖ ≤ stepOneBeta (i + 1) *
      sSup (range fun z : SuspensionManifold ↦ ‖stepOneBaseVectorField z‖) := by
  have hcont_norm : Continuous (fun z : SuspensionManifold ↦ ‖stepOneBaseVectorField z‖) :=
    (continuous_norm_bundle suspensionModelSpace
      (TangentSpace suspensionModel : SuspensionManifold → Type _)).comp
      stepOneBaseVectorField.contMDiff.continuous
  rw [stepOneVectorField_apply, norm_smul, Real.norm_of_nonneg (stepOneAlpha_mem_Icc q).1]
  exact mul_le_mul (stepOneAlpha_le_stepOneBeta_of_mem_ball i hq)
    (le_csSup (isCompact_range hcont_norm).bddAbove ⟨q, rfl⟩) (norm_nonneg _)
    (stepOneBeta_pos (i + 1)).le
/-- Divergence $\int \gamma\,\mathrm{d}\tau = \infty$ for every invariant probability measure
$\tau$ of `liouvilleTranslationDiffeomorph 4 ∞`. -/
theorem lintegral_returnTime_stepOneAlpha_eq_top {τ : Measure (UnitAddTorus (Fin 4))}
    [IsProbabilityMeasure τ] (hτ : MeasurePreserving ⇑(liouvilleTranslationDiffeomorph 4 ∞) τ τ) :
    ∫⁻ y, suspensionReturnTime (liouvilleTranslationDiffeomorph 4 ∞) 0
      (fun z ↦ stepOneAlpha (WithMetric.toWithMetric suspensionMetric z)) y ∂τ = ⊤ := by
  let α₀ : BaseSuspension → ℝ := fun z ↦ stepOneAlpha (toΩ z)
  let mk := SmoothMappingTorus.mk f₄
  have hpointwise : ∀ (i : ℕ), ∀ x ∈ ball (f₄.symm 0) (stepOneTubeEps i),
      ENNReal.ofReal (((i : ℝ) + 1) / stepOneBallDelta i) ≤ suspensionReturnTime f₄ 0 α₀ x := by
    intro i x hx; let l := stepOneTubeLen i; let δ := stepOneBallDelta i
    let β := stepOneBeta (i + 1); by_cases hsing : x = 0 ∨ f₄ x = 0
    · rw [suspensionReturnTime_of_eq_or_apply_eq f₄ 0 α₀ hsing]; exact le_top
    · push Not at hsing; rw [suspensionReturnTime_of_ne f₄ 0 α₀ hsing.1 hsing.2]
      have hl_pos := stepOneTubeLen_pos i; have hl_lt := stepOneTubeLen_lt_half i
      have hδ_pos := stepOneBallDelta_pos i
      have hint_sub : ∫⁻ _ in Icc (1 - l) 1, ENNReal.ofReal β⁻¹ ∂volume ≤
          ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal ((α₀ (mk s x))⁻¹) ∂volume :=
        (setLIntegral_mono' measurableSet_Icc fun s hs ↦ by
          have hq_ne : toΩ (mk s x) ≠ stepOneSingularity := fun hq_eq ↦ by
            obtain ⟨k, hs_eq, hx_eq⟩ := (SmoothMappingTorus.mk_eq_mk_iff f₄).mp
              (WithMetric.toWithMetric_injective suspensionMetric hq_eq)
            rw [zero_add] at hs_eq
            have h1 : 0 < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith [hs.1])
            have h2 : k ≤ 1 := by exact_mod_cast (show (k : ℝ) ≤ 1 by linarith [hs.2])
            obtain rfl : k = 1 := by omega
            apply hsing.2; rw [hx_eq]; change f₄ ((f₄ ^ (-1 : ℤ)) 0) = 0
            rw [zpow_neg_one]; exact f₄.apply_symm_apply 0
          exact ENNReal.ofReal_le_ofReal (inv_anti₀ (satisfiesConditionH_stepOneAlpha.2.1 _ hq_ne)
            (stepOneAlpha_le_stepOneBeta_of_mem_ball i (stepOneTube_mem_ball i hs hx)))).trans
          (lintegral_mono' (Measure.restrict_mono (Icc_subset_Icc_left (by linarith)) le_rfl)
            le_rfl)
      rw [setLIntegral_const, Real.volume_Icc, show (1 : ℝ) - (1 - l) = l by ring,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (stepOneBeta_pos (i + 1)).le)] at hint_sub
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hint_sub
      calc ((i : ℝ) + 1) / δ
          = l / (l * δ / ((i : ℝ) + 1)) := by
            have hl0 : l ≠ 0 := hl_pos.ne'; have hδ0 : δ ≠ 0 := hδ_pos.ne'
            field_simp [hl0, hδ0]
        _ ≤ l / β := div_le_div_of_nonneg_left hl_pos.le (stepOneBeta_pos (i + 1))
          (min_le_right _ _)
        _ = β⁻¹ * l := by ring
  have hfor_all_i : ∀ i : ℕ,
      ENNReal.ofReal ((i : ℝ) + 1) ≤ ∫⁻ y, suspensionReturnTime f₄ 0 α₀ y ∂τ := fun i ↦ by
    let δ := stepOneBallDelta i; let ε := stepOneTubeEps i
    have hL_pos := minimalBallDenominator_pos f₄.toHomeomorph hmin_f₄ (stepOneTubeEps_pos i)
    have hτ_ball : ENNReal.ofReal δ ≤ τ (ball (f₄.symm 0) ε) := by
      dsimp only [δ]; rw [stepOneBallDelta, ENNReal.ofReal_div_of_pos (by exact_mod_cast hL_pos),
        ENNReal.ofReal_one, ENNReal.ofReal_natCast]
      exact one_div_minimalBallDenominator_le_measure_ball f₄.toHomeomorph hmin_f₄
        (stepOneTubeEps_pos i) hτ (f₄.symm 0)
    have hset_le := (setLIntegral_mono' (μ := τ) isOpen_ball.measurableSet
      (hpointwise i)).trans (setLIntegral_le_lintegral _ _)
    rw [setLIntegral_const] at hset_le; have hδ_pos := stepOneBallDelta_pos i
    calc ENNReal.ofReal ((i : ℝ) + 1)
        = ENNReal.ofReal (((i : ℝ) + 1) / δ) * ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hδ_pos.ne']
      _ ≤ ENNReal.ofReal (((i : ℝ) + 1) / δ) * τ (ball (f₄.symm 0) ε) := by gcongr
      _ ≤ ∫⁻ y, suspensionReturnTime f₄ 0 α₀ y ∂τ := hset_le
  by_contra htop; obtain ⟨N, hN⟩ := exists_nat_gt (∫⁻ y, suspensionReturnTime f₄ 0 α₀ y ∂τ).toReal
  have hle := ENNReal.toReal_mono htop (hfor_all_i N)
  rw [ENNReal.toReal_ofReal (by positivity)] at hle; linarith
private lemma exists_non_orbit_point_fin_four :
    ∃ y : UnitAddTorus (Fin 4), ∀ k : ℤ, y ≠ (f₄ ^ k) 0 := by
  let S : Set (UnitAddTorus (Fin 4)) := range fun k : ℤ ↦ (f₄ ^ k) 0
  have _ : NullSingletonClass (volume : Measure (UnitAddTorus (Fin 4))) :=
    nullSingletonClass_of_invariant_liouvilleTranslationDiffeomorph_fin_four ∞
      (measurePreserving_liouvilleTranslationDiffeomorph_volume 4 ∞)
  have hS_zero : volume S = 0 :=
    (show S = ⋃ k : ℤ, ({(f₄ ^ k) 0} : Set (UnitAddTorus (Fin 4))) by ext; simp [S, eq_comm]) ▸
      measure_iUnion_null fun _ ↦ measure_singleton _
  obtain ⟨y, hy⟩ := by_contra fun hempty : ¬Sᶜ.Nonempty ↦ one_ne_zero
    (measure_univ (μ := (volume : Measure (UnitAddTorus (Fin 4)))) ▸
      ((compl_empty_iff.mp (not_nonempty_iff_eq_empty.mp hempty)) ▸ hS_zero))
  exact ⟨y, fun k hk ↦ hy ⟨k, hk.symm⟩⟩
/-- `toFlow stepOneVectorField` is topologically chaotic and statistically trivial, with unique
stationary point `stepOneSingularity` and unique invariant measure $\delta_p$. -/
theorem isTopChaoticStatTrivial_stepOneVectorField :
    IsTopChaoticStatTrivial (toFlow stepOneVectorField (le_top : 1 ≤ (⊤ : ℕ∞))) ∧
      (toFlow stepOneVectorField (le_top : 1 ≤ (⊤ : ℕ∞))).stationarySet = {stepOneSingularity} ∧
      ergodicFlowMeasures (toFlow stepOneVectorField (le_top : 1 ≤ (⊤ : ℕ∞))) =
        {Measure.dirac stepOneSingularity} ∧
      invariantFlowMeasures (toFlow stepOneVectorField (le_top : 1 ≤ (⊤ : ℕ∞))) =
        {Measure.dirac stepOneSingularity} := by
  let _ : Infinite (UnitAddTorus (Fin 4)) := unitAddTorus_infinite_fin_four
  let _ : CompactSpace BaseSuspension := compactSpace_smoothMappingTorus f₄
  let _ : MeasurableSpace BaseSuspension := borel BaseSuspension
  have _ : BorelSpace BaseSuspension := ⟨rfl⟩
  let α₀ : C^∞⟮suspensionModel, BaseSuspension; 𝓘(ℝ), ℝ⟯ :=
    stepOneAlpha.comp ⟨toΩ, WithMetric.contMDiff_toWithMetric⟩
  let p₀ : BaseSuspension := SmoothMappingTorus.mk f₄ 0 0
  have hH₀ : SatisfiesConditionH p₀ α₀ := by
    obtain ⟨h0, hpos, hle, V, hV_open, hpV, hV_one⟩ := satisfiesConditionH_stepOneAlpha
    exact ⟨h0, fun q hq ↦ hpos _ (fun h ↦ hq (WithMetric.toWithMetric_injective _ h)),
      fun q ↦ hle _, toΩ ⁻¹' V, hV_open.preimage WithMetric.continuous_toWithMetric, hpV,
      fun q hq ↦ hV_one _ hq⟩
  have hmin_f := dense_range_zpow_liouvilleTranslationDiffeomorph 4 ∞
  have herg₀ : ergodicFlowMeasures
      (toFlow (α₀ • suspensionTimeSection f₄) (le_top : 1 ≤ (⊤ : ℕ∞))) = {Measure.dirac p₀} :=
    ergodicFlowMeasures_eq_singleton_dirac_of_lintegral_returnTime_eq_top f₄ hmin_f 0 α₀ hH₀
      fun μ _ _ hμ_erg ↦ lintegral_returnTime_stepOneAlpha_eq_top hμ_erg.toMeasurePreserving
  have hdense₀ : ∃ z₀ : BaseSuspension,
      Dense ((toFlow (α₀ • suspensionTimeSection f₄) (le_top : 1 ≤ (⊤ : ℕ∞))).orbit z₀) := by
    obtain ⟨y₁, hy₁⟩ := exists_non_orbit_point_fin_four
    let z₀ : BaseSuspension := SmoothMappingTorus.mk f₄ 0 y₁
    have hz₀_not_orb : z₀ ∉ (SmoothMappingTorus.flow f₄).orbit p₀ := fun ⟨s, hs⟩ ↦ by
      change SmoothMappingTorus.flow f₄ s p₀ = z₀ at hs
      rw [SmoothMappingTorus.flow_mk, zero_add] at hs
      exact hy₁ _ ((SmoothMappingTorus.exists_mk_eq_mk_iff f₄).mp ⟨s, hs⟩).choose_spec.symm
    obtain ⟨_, _, hpos⟩ := ne_and_pos_of_mk_zero_notMem_orbit f₄ hH₀ hz₀_not_orb
    have hflow_X₀ := toFlow_suspensionTimeSection f₄; refine ⟨z₀, ?_⟩
    rw [orbit_toFlow_smul_eq α₀ (suspensionTimeSection f₄) (le_top : 1 ≤ (⊤ : ℕ∞))
      (fun u ↦ by rw [hflow_X₀, SmoothMappingTorus.flow_mk, zero_add]; exact hpos u)
      (fun _ ↦ hH₀.2.2.1 _), hflow_X₀]
    exact dense_orbit_smoothMappingTorus_flow f₄ hmin_f z₀
  obtain ⟨htop, hstat, herg⟩ := isTopChaoticStatTrivial_of_homeomorph_conj
    (WithMetric.homeomorph suspensionMetric).symm
    (toFlow_smul_stepOneBaseVectorField_conj stepOneAlpha) hdense₀
    (stationarySet_toFlow_smul_suspensionTimeSection f₄ 0 α₀ hH₀) herg₀
  have hp_eq : (WithMetric.homeomorph suspensionMetric).symm p₀ = stepOneSingularity := by
    rw [WithMetric.coe_homeomorph_symm, stepOneSingularity_def]
  rw [hp_eq] at hstat herg; rw [← stepOneVectorField_def] at htop hstat herg
  exact ⟨htop, hstat, herg,
    invariantFlowMeasures_eq_singleton_dirac_of_isAttractingCenter_singleton
      (hstat ▸ mem_singleton _)
      (isAttractingCenter_singleton_of_ergodicFlowMeasures_eq_singleton_dirac herg).2⟩
/-- Restricts any $C^\infty$ tangent vector field to $C^r$ ($r \in \mathbb{N}_\infty$). -/
def restrictCrSection {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*}
    [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B]
    [ChartedSpace HB B] [IsManifold IB 1 B] (X : Cₛ^∞⟮IB; EB, (TangentSpace IB : B → Type _)⟯)
    (r : ℕ∞) : Cₛ^(r : ℕ∞ω)⟮IB; EB, (TangentSpace IB : B → Type _)⟯ :=
  ⟨X, X.contMDiff.of_le (WithTop.coe_le_coe.mpr le_top)⟩
@[simp, grind =] lemma restrictCrSection_apply {EB : Type*} [NormedAddCommGroup EB]
    [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
    (X : Cₛ^∞⟮IB; EB, (TangentSpace IB : B → Type _)⟯) (r : ℕ∞) (x : B) :
    restrictCrSection X r x = X x := by rfl
/-- Restricting a $C^\infty$ vector field to $C^r$ ($1 \le r$) leaves `toFlow` unchanged. -/
theorem toFlow_restrictCrSection {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [CompleteSpace EB] {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [CompactSpace B]
    [BoundarylessManifold IB B] [IsManifold IB 1 B]
    (X : Cₛ^∞⟮IB; EB, (TangentSpace IB : B → Type _)⟯) {r : ℕ∞} (hr : 1 ≤ r) :
    toFlow (restrictCrSection X r) hr = toFlow X (le_top : 1 ≤ (⊤ : ℕ∞)) := by
  ext t x; simpa using toFlow_eq_of_isMIntegralCurve (restrictCrSection X r) hr
    (isMIntegralCurve_toFlow X (le_top : 1 ≤ (⊤ : ℕ∞)) x) t
/-- For every $1 \le r$, `restrictCrSection stepOneVectorField r` lies in
$\mathcal{T}^r(\Omega)$. -/
theorem mem_chaoticStatTrivialSet_stepOneVectorField {r : ℕ∞} (hr : 1 ≤ r) :
    restrictCrSection stepOneVectorField r ∈
      chaoticStatTrivialSet (I := suspensionModel) (M := SuspensionManifold) hr := by
  rw [mem_chaoticStatTrivialSet_iff, toFlow_restrictCrSection stepOneVectorField hr]
  exact isTopChaoticStatTrivial_stepOneVectorField.1
end FiveDimConstruction
end Papers.arxiv_2408_00285
end
