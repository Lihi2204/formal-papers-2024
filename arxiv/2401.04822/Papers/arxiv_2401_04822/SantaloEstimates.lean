module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Otis Chodosh, Ian Ruohoniemi, "On
   minimizers in the liquid drop model", arXiv:2401.04822, https://arxiv.org/abs/2401.04822.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.LiquidDrop.Variational
public import PaperLib.Geometry.SmoothBoundary.ChordMoments

import PaperLib.Analysis.Calculus.LiquidDrop.RegularityExistence
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Santaló's Kinematic Formula and Isoperimetric-Type Coulomb Energy Estimates

Complete formalization (under standard Lean axioms) of Section 4 and Appendix A of O. Chodosh and I.
Ruohoniemi,
*On minimizers in the liquid drop model*, relating bulk and boundary Coulomb energies of compact
smooth-boundary domains `Ω ⊆ ℝ³` to their volume and De Giorgi perimeter via Santaló's formula:

1. **Boundary Coulomb interaction `D^∂(Ω)`**:
   extended-nonnegative and real-valued boundary Coulomb interactions
   `boundaryCoulombInteractionENNReal` and `boundaryCoulombInteraction`, surface-measure
   integrability of `PaperLib.LiquidDrop.newtonianPotential`, Fubini product representation on
   `Ω × ∂Ω`, and
   exact closed-ball evaluation `16 * π ^ 2 / 3 * R ^ 4`.
2. **Santaló's kinematic formula, power-chord moments, and volume identity (`n ≥ 2`)**:
   measure pushforward of the forward ray map `((x, σ), t) ↦ (x + t • σ, σ)` on
   `{(u, t) | t ∈ (0, closedChordLength Ω u)}`, product-measure and cosine-weighted kinematic
   identities on `Ω × S^{n-1}`, the `(α + 1)` power-chord moment formula (`α > -1`), and the
   Crofton–Santaló volume identity in general dimension `n ≥ 2` and in `ℝ³`.
3. **Coulomb chord-moment bounds and isoperimetric-type inequalities in `ℝ³`**:
   polar-coordinate pointwise lower bounds on `PaperLib.LiquidDrop.newtonianPotential Ω`, the cubic
   inward
   chord-moment bound `∫ u, closedChordLength Ω u ^ 3 ∂inwardBundleMeasure (interior Ω) ≤ 12 D(Ω)`,
   the quadratic boundary chord-moment bound
   `∫ u in inwardSphereBundle (interior Ω), closedChordLength Ω u ^ 2 ≤ 2 D^∂(Ω)`, the strict bulk
   inequality `|Ω| ^ 3 < (3 / (16 * π)) * P(Ω) ^ 2 * D(Ω)` on nonempty compact smooth-boundary
   domains, and the sharp boundary inequality `|Ω| ^ 2 ≤ (1 / (12 * π)) * P(Ω) * D^∂(Ω)` together
   with its `iff` round-ball equality characterization.

## Main declarations

* `Papers.arxiv_2401_04822.boundaryCoulombInteractionENNReal`,
  `Papers.arxiv_2401_04822.boundaryCoulombInteraction`,
  `Papers.arxiv_2401_04822.integrable_newtonianPotential_surfaceMeasure`,
  `Papers.arxiv_2401_04822.ofReal_boundaryCoulombInteraction`,
  `Papers.arxiv_2401_04822.boundaryCoulombInteractionENNReal_toReal`,
  `Papers.arxiv_2401_04822.integral_prod_inv_norm_sub_eq_boundaryCoulombInteraction`,
  `Papers.arxiv_2401_04822.boundaryCoulombInteraction_closedBall`.
* `Papers.arxiv_2401_04822.map_rayParam_closedChordLength_inwardBundleMeasure`,
  `Papers.arxiv_2401_04822.santalo_integral_sphereBundle`,
  `Papers.arxiv_2401_04822.santalo_closedChordLength_rpow`,
  `Papers.arxiv_2401_04822.santalo_volume_closedChordLength`,
  `Papers.arxiv_2401_04822.santalo_volume_closedChordLength_three`.
* `Papers.arxiv_2401_04822.half_setIntegral_chordLength_sq_le_newtonianPotential`,
  `Papers.arxiv_2401_04822.half_setIntegral_hemisphere_chordLength_sq_le_newtonianPotential`,
  `Papers.arxiv_2401_04822.integral_closedChordLength_pow_three_le_coulombEnergyReal`,
  `Papers.arxiv_2401_04822.setIntegral_closedChordLength_sq_le_boundaryCoulombInteraction`,
  `Papers.arxiv_2401_04822.volume_real_pow_three_lt_mul_perimeter_sq_coulombEnergyReal`,
  `Papers.arxiv_2401_04822.volume_real_sq_le_mul_perimeter_boundaryCoulombInteraction`,
  `Papers.arxiv_2401_04822.volume_real_sq_eq_mul_perimeter_boundaryCoulombInteraction_iff`.

## Source correspondence

* `Chodosh_Ruohoniemi_-_Liquid_Drop.tex`:
  - Section `\ref{sec:santalo}` (lines 431–558) and Appendix `\ref{proof:stantalo}` (lines 695–718)
  - Equation `\eqref{eq:D-partial}` (`boundaryCoulombInteractionENNReal`,
    `boundaryCoulombInteraction`, `boundaryCoulombInteractionENNReal_toReal`,
    `integral_prod_inv_norm_sub_eq_boundaryCoulombInteraction`,
    `boundaryCoulombInteraction_closedBall`)
  - Theorem `\ref{theo:santalo}` and Appendix `\ref{proof:stantalo}`
    (`map_rayParam_closedChordLength_inwardBundleMeasure`, `santalo_integral_sphereBundle`)
  - Proposition `\ref{prop:santalo-ell}` (`santalo_closedChordLength_rpow`)
  - Corollary `\ref{coro:volume-santalo}` (`santalo_volume_closedChordLength`,
    `santalo_volume_closedChordLength_three`)
  - Lemma `\ref{lemm:D-est}` (`integral_closedChordLength_pow_three_le_coulombEnergyReal`)
  - Unlabelled boundary second-moment lemma, lines 531–543
    (`half_setIntegral_hemisphere_chordLength_sq_le_newtonianPotential`,
    `setIntegral_closedChordLength_sq_le_boundaryCoulombInteraction`)
  - Theorem `\ref{theo:est-for-R3-LD}`, `\eqref{eq:P-D-main-ineq}` and
    `\eqref{eq:P-bdry-D-main-ineq}`
    (`volume_real_pow_three_lt_mul_perimeter_sq_coulombEnergyReal`,
    `volume_real_sq_le_mul_perimeter_boundaryCoulombInteraction`,
    `volume_real_sq_eq_mul_perimeter_boundaryCoulombInteraction_iff`)

-/

public section

noncomputable section

namespace Papers.arxiv_2401_04822

open Bornology Filter Function MeasureTheory Metric Module PaperLib.LiquidDrop Set TauCeti
  TauCeti.PDE
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Boundary Coulomb Interaction and Surface Integrability -/

section BoundaryCoulombInteraction

/-- Extended-nonnegative boundary Coulomb interaction
`∫⁻ x, (∫⁻ y in Ω, (‖x - y‖ₑ)⁻¹) ∂surfaceMeasure (interior Ω)` of `Ω ⊆ ℝ³`. -/
def boundaryCoulombInteractionENNReal (Ω : Set (EuclideanSpace ℝ (Fin 3))) : ℝ≥0∞ :=
  ∫⁻ x, (∫⁻ y in Ω, (‖x - y‖ₑ)⁻¹) ∂surfaceMeasure (interior Ω)

/-- Definitional unfolding of `boundaryCoulombInteractionENNReal`. -/
theorem boundaryCoulombInteractionENNReal_def (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    boundaryCoulombInteractionENNReal Ω =
      ∫⁻ x, (∫⁻ y in Ω, (‖x - y‖ₑ)⁻¹) ∂surfaceMeasure (interior Ω) := by
  rw [boundaryCoulombInteractionENNReal]

@[simp, grind =]
theorem boundaryCoulombInteractionENNReal_empty :
    boundaryCoulombInteractionENNReal (∅ : Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
  simp [boundaryCoulombInteractionENNReal_def, surfaceMeasure_def]

/-- Real-valued boundary Coulomb interaction
`∫ x, newtonianPotential Ω x ∂surfaceMeasure (interior Ω)` of `Ω ⊆ ℝ³`. -/
def boundaryCoulombInteraction (Ω : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  ∫ x, newtonianPotential Ω x ∂surfaceMeasure (interior Ω)

/-- Definitional unfolding of `boundaryCoulombInteraction`. -/
theorem boundaryCoulombInteraction_def (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    boundaryCoulombInteraction Ω =
      ∫ x, newtonianPotential Ω x ∂surfaceMeasure (interior Ω) := by
  rw [boundaryCoulombInteraction]

@[simp, grind =]
theorem boundaryCoulombInteraction_empty :
    boundaryCoulombInteraction (∅ : Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
  simp [boundaryCoulombInteraction_def, surfaceMeasure_def]

/-- Nonnegativity of `boundaryCoulombInteraction Ω` for every subset `Ω ⊆ ℝ³`. -/
theorem boundaryCoulombInteraction_nonneg (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    0 ≤ boundaryCoulombInteraction Ω := by
  rw [boundaryCoulombInteraction_def]
  exact integral_nonneg fun x ↦ newtonianPotential_nonneg Ω x

/-- Iterated Bochner integral form of `boundaryCoulombInteraction Ω`. -/
theorem boundaryCoulombInteraction_eq_integral_setIntegral
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    ∫ x, (∫ y in Ω, ‖x - y‖⁻¹) ∂surfaceMeasure (interior Ω) =
      boundaryCoulombInteraction Ω := by
  simp_rw [boundaryCoulombInteraction_def, newtonianPotential_def]

/-- On any compact smooth-boundary domain `Ω ⊆ ℝ³`, `newtonianPotential Ω` is integrable with
respect to `surfaceMeasure (interior Ω)`. -/
theorem integrable_newtonianPotential_surfaceMeasure
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) :
    Integrable (newtonianPotential Ω) (surfaceMeasure (interior Ω)) := by
  have : IsFiniteMeasure (surfaceMeasure (interior Ω)) :=
    isFiniteMeasure_surfaceMeasure (by decide) hΩ.isSmoothBoundedDomain_interior
  have hm : NullMeasurableSet Ω volume := hΩ.isClosed.measurableSet.nullMeasurableSet
  have hfin : volume Ω ≠ ⊤ := hΩ.isBounded.measure_lt_top.ne
  refine Integrable.of_mem_Icc 0 (2 * Real.pi * ballRadiusOfVolume (volume.real Ω) ^ 2)
    (continuous_newtonianPotential hfin).aemeasurable
    (Eventually.of_forall fun x ↦ ⟨newtonianPotential_nonneg Ω x,
      newtonianPotential_le_two_pi_mul_ballRadiusOfVolume_sq hm hfin x⟩)

/-- Coercion `ENNReal.ofReal (boundaryCoulombInteraction Ω) = boundaryCoulombInteractionENNReal Ω`
for any compact smooth-boundary domain `Ω ⊆ ℝ³`. -/
theorem ofReal_boundaryCoulombInteraction
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) :
    ENNReal.ofReal (boundaryCoulombInteraction Ω) = boundaryCoulombInteractionENNReal Ω := by
  have hm : NullMeasurableSet Ω volume := hΩ.isClosed.measurableSet.nullMeasurableSet
  have hfin : volume Ω ≠ ⊤ := hΩ.isBounded.measure_lt_top.ne
  rw [boundaryCoulombInteraction_def, boundaryCoulombInteractionENNReal_def,
    ofReal_integral_eq_lintegral_ofReal (integrable_newtonianPotential_surfaceMeasure hΩ)
      (Eventually.of_forall (newtonianPotential_nonneg Ω))]
  exact lintegral_congr fun x ↦ ofReal_newtonianPotential hm hfin x

/-- Finiteness of `boundaryCoulombInteractionENNReal Ω` on any compact smooth-boundary domain
`Ω ⊆ ℝ³`. -/
theorem boundaryCoulombInteractionENNReal_ne_top
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) :
    boundaryCoulombInteractionENNReal Ω ≠ ⊤ := by
  rw [← ofReal_boundaryCoulombInteraction hΩ]
  exact ENNReal.ofReal_ne_top

/-- Equivalence `(boundaryCoulombInteractionENNReal Ω).toReal = boundaryCoulombInteraction Ω` for
any compact smooth-boundary domain `Ω ⊆ ℝ³`. -/
theorem boundaryCoulombInteractionENNReal_toReal
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) :
    (boundaryCoulombInteractionENNReal Ω).toReal = boundaryCoulombInteraction Ω := by
  rw [← ofReal_boundaryCoulombInteraction hΩ,
    ENNReal.toReal_ofReal (boundaryCoulombInteraction_nonneg Ω)]

/-- Joint integrability of the Coulomb kernel `(y, x) ↦ ‖y - x‖⁻¹` on
`(volume.restrict Ω).prod (surfaceMeasure (interior Ω))` for any compact smooth-boundary domain
`Ω ⊆ ℝ³`. -/
theorem integrable_inv_norm_sub_prod_surfaceMeasure
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ ‖p.1 - p.2‖⁻¹)
      ((volume.restrict Ω).prod (surfaceMeasure (interior Ω))) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hΩ.isBounded.measure_lt_top]⟩
  have : IsFiniteMeasure (surfaceMeasure (interior Ω)) :=
    isFiniteMeasure_surfaceMeasure (by decide) hΩ.isSmoothBoundedDomain_interior
  have hm_k : Measurable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ ‖p.1 - p.2‖⁻¹) :=
    (continuous_fst.sub continuous_snd).norm.measurable.inv
  refine ⟨hm_k.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ inv_nonneg.mpr (norm_nonneg _))]
  have hm_ek : Measurable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        ENNReal.ofReal ‖p.1 - p.2‖⁻¹) :=
    ENNReal.measurable_ofReal.comp hm_k
  rw [lintegral_prod_symm _ hm_ek.aemeasurable]
  have hlt := (boundaryCoulombInteractionENNReal_ne_top hΩ).lt_top
  rw [boundaryCoulombInteractionENNReal_def] at hlt
  refine lt_of_le_of_lt
    (lintegral_mono (g := fun x ↦ ∫⁻ y in Ω, (‖x - y‖ₑ)⁻¹) fun x ↦ lintegral_mono fun y ↦ ?_) hlt
  dsimp only
  rw [norm_sub_rev]
  rcases eq_or_ne ‖x - y‖ 0 with h0 | hne
  · simp [h0]
  · rw [ENNReal.ofReal_inv_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)), ofReal_norm]

/-- Fubini double-integral representation of `boundaryCoulombInteraction Ω` over `Ω × ∂Ω` for any
compact smooth-boundary domain `Ω ⊆ ℝ³`. -/
theorem integral_prod_inv_norm_sub_eq_boundaryCoulombInteraction
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) :
    ∫ p, ‖p.1 - p.2‖⁻¹ ∂(volume.restrict Ω).prod (surfaceMeasure (interior Ω)) =
      boundaryCoulombInteraction Ω := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hΩ.isBounded.measure_lt_top]⟩
  have : IsFiniteMeasure (surfaceMeasure (interior Ω)) :=
    isFiniteMeasure_surfaceMeasure (by decide) hΩ.isSmoothBoundedDomain_interior
  rw [integral_prod_symm _ (integrable_inv_norm_sub_prod_surfaceMeasure hΩ),
    boundaryCoulombInteraction_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  rw [newtonianPotential_def]
  exact setIntegral_congr_fun hΩ.isClosed.measurableSet fun y _ ↦ by rw [norm_sub_rev]

/-- Exact evaluation of `boundaryCoulombInteraction` on a closed Euclidean ball
`Metric.closedBall c R` (`R ≥ 0`) in `ℝ³`:
`boundaryCoulombInteraction (Metric.closedBall c R) = 16 * π ^ 2 / 3 * R ^ 4`. -/
theorem boundaryCoulombInteraction_closedBall
    (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 ≤ R) :
    boundaryCoulombInteraction (Metric.closedBall c R) = 16 * Real.pi ^ 2 / 3 * R ^ 4 := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have hint : interior (Metric.closedBall c 0) = ∅ := by
      rw [Metric.closedBall_zero]
      exact interior_singleton c
    rw [boundaryCoulombInteraction_def, hint]
    simp [surfaceMeasure_def]
  · have hB : IsCompactSmoothDomain (Metric.closedBall c R) :=
      isCompactSmoothDomain_closedBall c hR_pos
    have : IsFiniteMeasure (surfaceMeasure (Metric.closedBall c R)) := by
      rw [← hB.surfaceMeasure_interior]
      exact isFiniteMeasure_surfaceMeasure (by decide) hB.isSmoothBoundedDomain_interior
    rw [boundaryCoulombInteraction_def, hB.surfaceMeasure_interior]
    have hae : (fun x ↦ newtonianPotential (Metric.closedBall c R) x)
        =ᵐ[surfaceMeasure (Metric.closedBall c R)]
        fun _ ↦ 4 * Real.pi / 3 * R ^ 2 := by
      filter_upwards [ae_surfaceMeasure_frontier (Metric.closedBall c R)] with x hx
      rw [frontier_closedBall_eq_sphere (by decide) c hR_pos] at hx
      have hx_norm : ‖x - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hx
      rw [newtonianPotential_closedBall_of_ge hR_pos.le (by rw [hx_norm]), hx_norm]
      field_simp [hR_pos.ne']
    have hsurf_real :
        (surfaceMeasure (Metric.closedBall c R)).real Set.univ = 4 * Real.pi * R ^ 2 := by
      rw [measureReal_def, ← hB.surfaceMeasure_interior,
        ← perimeter_eq_surfaceMeasure (by decide) hB,
        perimeter_closedBall_fin_three c hR_pos.le,
        ENNReal.toReal_ofReal (by positivity)]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, hsurf_real]
    ring

/-- Exact evaluation of `boundaryCoulombInteractionENNReal` on a closed Euclidean ball
`Metric.closedBall c R` (`R ≥ 0`) in `ℝ³`. -/
theorem boundaryCoulombInteractionENNReal_closedBall
    (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 ≤ R) :
    boundaryCoulombInteractionENNReal (Metric.closedBall c R) =
      ENNReal.ofReal (16 * Real.pi ^ 2 / 3 * R ^ 4) := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have hint : interior (Metric.closedBall c 0) = ∅ := by
      rw [Metric.closedBall_zero]
      exact interior_singleton c
    rw [boundaryCoulombInteractionENNReal_def, hint]
    simp [surfaceMeasure_def]
  · rw [← ofReal_boundaryCoulombInteraction (isCompactSmoothDomain_closedBall c hR_pos),
      boundaryCoulombInteraction_closedBall c hR_pos.le]

end BoundaryCoulombInteraction

/-! ### 2. Santaló's Formula, Power-Chord Moments, and Volume Identity (`n ≥ 2`) -/

section SantaloFormula

variable {n : ℕ}

/-- Measure-pushforward form of Santaló's kinematic formula on a compact smooth-boundary domain
`Ω ⊆ ℝⁿ` (`n ≥ 2`): pushing forward `((inwardBundleMeasure (interior Ω)).prod volume)` restricted
to `{(u, t) | t ∈ (0, closedChordLength Ω u)}` along `((x, σ), t) ↦ (x + t • σ, σ)` yields
`(volume.restrict Ω).prod (unitSphereMeasure n)`. -/
theorem map_rayParam_closedChordLength_inwardBundleMeasure (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω) :
    Measure.map (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ ↦
        (p.1.1 + p.2 • p.1.2, p.1.2))
      (((inwardBundleMeasure (interior Ω)).prod volume).restrict
        {p | p.2 ∈ Set.Ioo 0 (closedChordLength Ω p.1)}) =
      (volume.restrict Ω).prod (unitSphereMeasure n) := by
  have : IsFiniteMeasure (inwardBundleMeasure (interior Ω)) :=
    isFiniteMeasure_inwardBundleMeasure hn hΩ.isSmoothBoundedDomain_interior
  have hae_fst :
      ∀ᵐ p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ
        ∂(inwardBundleMeasure (interior Ω)).prod volume,
        closedChordLength Ω p.1 = chordLength (interior Ω) p.1 :=
    Measure.quasiMeasurePreserving_fst.ae
      (hΩ.ae_inwardBundleMeasure_closedChordLength_eq_chordLength_interior hn)
  have hae_dom :
      ({p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ |
          p.2 ∈ Set.Ioo 0 (closedChordLength Ω p.1)} : Set _)
        =ᵐ[(inwardBundleMeasure (interior Ω)).prod volume]
      {p | p.2 ∈ Set.Ioo 0 (chordLength (interior Ω) p.1)} := by
    filter_upwards [hae_fst] with p hp
    simp [hp]
  rw [Measure.restrict_congr_set hae_dom,
    map_rayParamMap_inwardBundleMeasure hn hΩ.isSmoothBoundedDomain_interior,
    hΩ.volume_restrict_interior_eq hn]

/-- Product-measure and explicit cosine-weighted Santaló kinematic formula on the unit-sphere
bundle `Ω × S^{n-1}` of a compact smooth-boundary domain `Ω ⊆ ℝⁿ` (`n ≥ 2`). -/
theorem santalo_integral_sphereBundle {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → F}
    (hf : IntegrableOn f (Ω ×ˢ Set.univ) (volume.prod (unitSphereMeasure n))) :
    (∫ u in Ω ×ˢ Set.univ, f u ∂volume.prod (unitSphereMeasure n) =
        ∫ u, (∫ t in Set.Ioo 0 (closedChordLength Ω u), f (u.1 + t • u.2, u.2) ∂volume)
          ∂inwardBundleMeasure (interior Ω)) ∧
      (∫ u in Ω ×ˢ Set.univ, f u ∂volume.prod (unitSphereMeasure n) =
        ∫ u in inwardSphereBundle (interior Ω),
          ⟪u.2, inwardUnitNormal (interior Ω) u.1⟫_ℝ •
            (∫ t in Set.Ioo 0 (closedChordLength Ω u), f (u.1 + t • u.2, u.2) ∂volume)
          ∂(surfaceMeasure (interior Ω)).prod (unitSphereMeasure n)) := by
  have hprod : (volume.prod (unitSphereMeasure n)).restrict (Ω ×ˢ Set.univ) =
      (volume.restrict Ω).prod (unitSphereMeasure n) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hf' : Integrable f ((volume.restrict Ω).prod (unitSphereMeasure n)) := by
    rwa [IntegrableOn, hprod] at hf
  have h1 : ∫ u in Ω ×ˢ Set.univ, f u ∂volume.prod (unitSphereMeasure n) =
      ∫ u, (∫ t in Set.Ioo 0 (closedChordLength Ω u), f (u.1 + t • u.2, u.2) ∂volume)
        ∂inwardBundleMeasure (interior Ω) := by
    rw [hprod, integral_prod _ hf']
    exact hΩ.santalo_integral_closedChordLength hn hf'
  refine ⟨h1, ?_⟩
  rw [h1, integral_inwardBundleMeasure hn hΩ.isSmoothBoundedDomain_interior]

/-- Santaló power-chord moment identity on `Ω × S^{n-1}` for any compact smooth-boundary domain
`Ω ⊆ ℝⁿ` (`n ≥ 2`) and exponent `-1 < α`. -/
theorem santalo_closedChordLength_rpow (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {α : ℝ} (hα : -1 < α) :
    ∫ u in Ω ×ˢ Set.univ, closedChordLength Ω u ^ α
        ∂volume.prod (unitSphereMeasure n) =
      (α + 1)⁻¹ *
        ∫ u, closedChordLength Ω u ^ (α + 1) ∂inwardBundleMeasure (interior Ω) := by
  obtain ⟨hint_lhs, -, heq⟩ := hΩ.santalo_integral_rpow_closedChordLength hn hα
  have hprod : (volume.prod (unitSphereMeasure n)).restrict (Ω ×ˢ Set.univ) =
      (volume.restrict Ω).prod (unitSphereMeasure n) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hprod, integral_prod _ hint_lhs, heq]

/-- Crofton–Santaló volume identity on a compact smooth-boundary domain `Ω ⊆ ℝⁿ` (`n ≥ 2`):
`(unitSphereMeasure n Set.univ).toReal * volume.real Ω` equals the inward-bundle integral of
`closedChordLength Ω`. -/
theorem santalo_volume_closedChordLength (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω) :
    (unitSphereMeasure n Set.univ).toReal * volume.real Ω =
      ∫ u, closedChordLength Ω u ∂inwardBundleMeasure (interior Ω) := by
  rw [← measureReal_def, hΩ.santalo_volume_eq_integral_closedChordLength hn]

/-- Three-dimensional Crofton–Santaló volume identity on a compact smooth-boundary domain `Ω ⊆ ℝ³`:
`4 * π * volume.real Ω = ∫ u, closedChordLength Ω u ∂inwardBundleMeasure (interior Ω)`. -/
theorem santalo_volume_closedChordLength_three
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) :
    4 * Real.pi * volume.real Ω =
      ∫ u, closedChordLength Ω u ∂inwardBundleMeasure (interior Ω) :=
  hΩ.santalo_volume_eq_integral_closedChordLength_three

end SantaloFormula

/-! ### 3. Polar Pointwise Lower Bounds and Coulomb Chord-Moment Estimates in `ℝ³` -/

section CoulombChordMoments

private lemma chordLength_interior_le_diam
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    {u : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} (hu2 : ‖u.2‖ = 1) :
    chordLength (interior Ω) u ≤ Metric.diam Ω := by
  calc chordLength (interior Ω) u
      ≤ closedChordLength (closure (interior Ω)) u :=
        chordLength_le_closedChordLength_closure hΩ.isSmoothBoundedDomain_interior.isBounded u
    _ = closedChordLength Ω u := by rw [hΩ.closure_interior]
    _ ≤ Metric.diam Ω := closedChordLength_le_diam hΩ.isClosed hΩ.isBounded (u := u) hu2

private lemma setLIntegral_Ioo_id {L : ℝ} (hL : 0 ≤ L) :
    ∫⁻ r in Set.Ioo (0 : ℝ) L, ENNReal.ofReal r = ENNReal.ofReal (L ^ 2 / 2) := by
  have hint : IntegrableOn (fun r : ℝ ↦ r) (Set.Ioo 0 L) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) L)) :=
      ⟨by simp [Real.volume_Ioo]⟩
    refine Integrable.of_mem_Icc 0 L measurable_id.aemeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact ⟨hr.1.le, hr.2.le⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hr ↦ hr.1.le),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL,
    integral_id, zero_pow two_ne_zero, sub_zero]

private lemma integrable_chordLength_sq_unitSphereMeasure
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun σ ↦ chordLength (interior Ω) (x, σ) ^ 2) (unitSphereMeasure 3) := by
  have hm_dir : Measurable (fun σ : EuclideanSpace ℝ (Fin 3) ↦
      chordLength (interior Ω) (x, σ) ^ 2) :=
    ((measurable_chordLength isOpen_interior hΩ.isSmoothBoundedDomain_interior.isBounded).comp
      (measurable_const.prodMk measurable_id)).pow_const 2
  refine Integrable.of_mem_Icc 0 (Metric.diam Ω ^ 2) hm_dir.aemeasurable ?_
  filter_upwards [ae_unitSphereMeasure_norm_eq_one 3] with σ hσ
  exact ⟨sq_nonneg _,
    pow_le_pow_left₀ (chordLength_nonneg _ _) (chordLength_interior_le_diam hΩ (u := (x, σ)) hσ) 2⟩

/-- Polar-coordinate lower bound on `newtonianPotential Ω x` along any direction subset `S ⊆ ℝ³`
for a compact smooth-boundary domain `Ω ⊆ ℝ³`. -/
theorem half_setIntegral_chordLength_sq_le_newtonianPotential
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    (x : EuclideanSpace ℝ (Fin 3)) (S : Set (EuclideanSpace ℝ (Fin 3))) :
    (1 / 2 : ℝ) *
        ∫ σ in S, chordLength (interior Ω) (x, σ) ^ 2 ∂unitSphereMeasure 3 ≤
      newtonianPotential Ω x := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ :=
    (interior Ω).indicator fun y ↦ (‖x - y‖ₑ)⁻¹
  have hg_meas : Measurable g :=
    ((continuous_const.sub continuous_id).eNorm.measurable.inv).indicator
      isOpen_interior.measurableSet
  have hgx_meas : Measurable fun z : EuclideanSpace ℝ (Fin 3) ↦ g (x + z) :=
    hg_meas.comp (measurable_const_add x)
  let H : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ := fun σ ↦
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * g (x + r • σ)
  have hH_meas : Measurable H := by
    have hk : Measurable fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        (Set.Ioi (0 : ℝ)).indicator (fun r ↦ ENNReal.ofReal (r ^ 2) * g (x + r • p.1)) p.2 :=
      Measurable.indicator
        ((ENNReal.measurable_ofReal.comp (measurable_snd.pow_const 2)).mul
          (hg_meas.comp (measurable_const.add (measurable_snd.smul measurable_fst))))
        (measurableSet_Ioi.preimage measurable_snd)
    simpa [H, lintegral_indicator measurableSet_Ioi] using hk.lintegral_prod_right'
  have hunit : unitSphereMeasure 3 =
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.map (↑) := by
    rw [unitSphereMeasure_def,
      show (3 - 1 : ℕ) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 by
        rw [finrank_euclideanSpace_fin],
      TauCeti.euclideanHausdorffMeasure_restrict_sphere]
  have hpolar : ∫⁻ y in interior Ω, (‖x - y‖ₑ)⁻¹ = ∫⁻ σ, H σ ∂unitSphereMeasure 3 := by
    rw [← lintegral_indicator isOpen_interior.measurableSet,
      ← lintegral_add_left_eq_self g x,
      TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hgx_meas,
      show finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 by
        rw [finrank_euclideanSpace_fin],
      hunit, (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).lintegral_map]
  have hrad_le : ∀ᵐ σ ∂(unitSphereMeasure 3).restrict S,
      ENNReal.ofReal (chordLength (interior Ω) (x, σ) ^ 2 / 2) ≤ H σ := by
    filter_upwards [ae_restrict_of_ae (ae_unitSphereMeasure_norm_eq_one 3)] with σ hσ
    let L := chordLength (interior Ω) (x, σ)
    calc ENNReal.ofReal (L ^ 2 / 2)
        = ∫⁻ r in Set.Ioo (0 : ℝ) L, ENNReal.ofReal r :=
          (setLIntegral_Ioo_id (chordLength_nonneg _ _)).symm
      _ = ∫⁻ r in Set.Ioo (0 : ℝ) L, ENNReal.ofReal (r ^ 2) * g (x + r • σ) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
          have hmem : x + r • σ ∈ interior Ω :=
            mem_domain_of_lt_chordLength hΩ.isSmoothBoundedDomain_interior.isBounded hr.1 hr.2
          have hnorm : ‖x - (x + r • σ)‖ = r := by
            rw [sub_add_cancel_left, norm_neg, norm_smul, hσ, mul_one,
              Real.norm_of_nonneg hr.1.le]
          dsimp only [g]
          rw [indicator_of_mem hmem, ← ofReal_norm, hnorm, ← ENNReal.ofReal_inv_of_pos hr.1,
            ← ENNReal.ofReal_mul (sq_nonneg r),
            show r ^ 2 * r⁻¹ = r by field_simp [hr.1.ne']]
      _ ≤ H σ := lintegral_mono_set fun r hr ↦ hr.1
  have hm_Ω : NullMeasurableSet Ω volume := hΩ.isClosed.measurableSet.nullMeasurableSet
  have hlint_le :
      ∫⁻ σ in S, ENNReal.ofReal (chordLength (interior Ω) (x, σ) ^ 2 / 2) ∂unitSphereMeasure 3 ≤
        ENNReal.ofReal (newtonianPotential Ω x) := by
    calc ∫⁻ σ in S, ENNReal.ofReal (chordLength (interior Ω) (x, σ) ^ 2 / 2) ∂unitSphereMeasure 3
        ≤ ∫⁻ σ in S, H σ ∂unitSphereMeasure 3 := lintegral_mono_ae hrad_le
      _ ≤ ∫⁻ σ, H σ ∂unitSphereMeasure 3 := setLIntegral_le_lintegral S H
      _ = ∫⁻ y in interior Ω, (‖x - y‖ₑ)⁻¹ := hpolar.symm
      _ ≤ ∫⁻ y in Ω, (‖x - y‖ₑ)⁻¹ := lintegral_mono_set interior_subset
      _ = ENNReal.ofReal (newtonianPotential Ω x) :=
          (ofReal_newtonianPotential hm_Ω hΩ.isBounded.measure_lt_top.ne x).symm
  have hint_S : IntegrableOn (fun σ ↦ chordLength (interior Ω) (x, σ) ^ 2 / 2) S
      (unitSphereMeasure 3) :=
    ((integrable_chordLength_sq_unitSphereMeasure hΩ x).div_const 2).integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal hint_S
    (Eventually.of_forall fun _ ↦ div_nonneg (sq_nonneg _) zero_le_two)] at hlint_le
  have hreal := (ENNReal.ofReal_le_ofReal_iff (newtonianPotential_nonneg Ω x)).mp hlint_le
  have hdiv_pt : (fun σ ↦ chordLength (interior Ω) (x, σ) ^ 2 / 2) =
      fun σ ↦ (1 / 2 : ℝ) * chordLength (interior Ω) (x, σ) ^ 2 :=
    funext fun _ ↦ by ring
  rw [hdiv_pt, integral_const_mul] at hreal
  exact hreal

/-- Pointwise inward-hemisphere chord-length lower bound on `newtonianPotential Ω x` for any
compact smooth-boundary domain `Ω ⊆ ℝ³`. -/
theorem half_setIntegral_hemisphere_chordLength_sq_le_newtonianPotential
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (1 / 2 : ℝ) *
        ∫ σ in {σ | 0 < ⟪σ, inwardUnitNormal (interior Ω) x⟫_ℝ},
          chordLength (interior Ω) (x, σ) ^ 2 ∂unitSphereMeasure 3 ≤
      newtonianPotential Ω x :=
  half_setIntegral_chordLength_sq_le_newtonianPotential hΩ x
    {σ | 0 < ⟪σ, inwardUnitNormal (interior Ω) x⟫_ℝ}

/-- Cubic inward chord-moment upper bound in terms of the bulk Coulomb energy `D(Ω)` on any compact
smooth-boundary domain `Ω ⊆ ℝ³`:
`∫ u, closedChordLength Ω u ^ 3 ∂inwardBundleMeasure (interior Ω) ≤ 12 * coulombEnergyReal Ω`. -/
theorem integral_closedChordLength_pow_three_le_coulombEnergyReal
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) :
    ∫ u, closedChordLength Ω u ^ 3 ∂inwardBundleMeasure (interior Ω) ≤
      12 * coulombEnergyReal Ω := by
  have hm_Ω : NullMeasurableSet Ω volume := hΩ.isClosed.measurableSet.nullMeasurableSet
  have hfin_Ω : volume Ω ≠ ⊤ := hΩ.isBounded.measure_lt_top.ne
  obtain ⟨hint_prod, -, hsant⟩ :=
    santalo_integral_rpow_chordLength (by decide) hΩ.isSmoothBoundedDomain_interior
      (by norm_num : (-1 : ℝ) < 2)
  have hint_prod_sq : Integrable (fun p ↦ chordLength (interior Ω) p ^ 2)
      ((volume.restrict (interior Ω)).prod (unitSphereMeasure 3)) :=
    hint_prod.congr (Eventually.of_forall fun p ↦ Real.rpow_two (chordLength (interior Ω) p))
  have hint_x : Integrable
      (fun x ↦ (1 / 2 : ℝ) * ∫ σ, chordLength (interior Ω) (x, σ) ^ 2 ∂unitSphereMeasure 3)
      (volume.restrict (interior Ω)) :=
    hint_prod_sq.integral_prod_left.const_mul (1 / 2 : ℝ)
  have hint_pot : IntegrableOn (newtonianPotential Ω) (interior Ω) volume :=
    (integrableOn_newtonianPotential hm_Ω hfin_Ω hm_Ω hfin_Ω).mono_set interior_subset
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 3),
      (1 / 2 : ℝ) * ∫ σ, chordLength (interior Ω) (x, σ) ^ 2 ∂unitSphereMeasure 3 ≤
        newtonianPotential Ω x := fun x ↦ by
    simpa using half_setIntegral_chordLength_sq_le_newtonianPotential hΩ x Set.univ
  have hint_ineq := integral_mono hint_x hint_pot hpt
  have hlhs :
      ∫ x in interior Ω,
          (1 / 2 : ℝ) * ∫ σ, chordLength (interior Ω) (x, σ) ^ 2 ∂unitSphereMeasure 3 ∂volume =
        (1 / 6 : ℝ) * ∫ u, closedChordLength Ω u ^ 3 ∂inwardBundleMeasure (interior Ω) := by
    have hpow2 : ∀ x : EuclideanSpace ℝ (Fin 3),
        (∫ σ, chordLength (interior Ω) (x, σ) ^ 2 ∂unitSphereMeasure 3) =
          ∫ σ, chordLength (interior Ω) (x, σ) ^ (2 : ℝ) ∂unitSphereMeasure 3 := fun x ↦
      integral_congr_ae (Eventually.of_forall fun σ ↦
        (Real.rpow_two (chordLength (interior Ω) (x, σ))).symm)
    have hpow3 : (fun u ↦ chordLength (interior Ω) u ^ ((2 : ℝ) + 1))
        =ᵐ[inwardBundleMeasure (interior Ω)] fun u ↦ closedChordLength Ω u ^ 3 := by
      filter_upwards
        [hΩ.ae_inwardBundleMeasure_closedChordLength_eq_chordLength_interior (by decide)] with u hu
      rw [← hu, show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
    rw [integral_const_mul]
    simp_rw [hpow2]
    rw [hsant, integral_congr_ae hpow3]
    ring
  have hrhs : ∫ x in interior Ω, newtonianPotential Ω x ∂volume = 2 * coulombEnergyReal Ω := by
    rw [hΩ.volume_restrict_interior_eq (by decide),
      setIntegral_newtonianPotential hm_Ω hfin_Ω hm_Ω hfin_Ω,
      ← two_mul_coulombEnergy Ω, ENNReal.toReal_mul, ENNReal.toReal_ofNat, coulombEnergyReal_def]
  linarith

private lemma ae_inwardSphereBundle_of_ae_inwardBundleMeasure
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    {P : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → Prop}
    (hP : ∀ᵐ u ∂inwardBundleMeasure (interior Ω), P u) :
    ∀ᵐ u ∂((surfaceMeasure (interior Ω)).prod (unitSphereMeasure 3)).restrict
        (inwardSphereBundle (interior Ω)), P u := by
  rw [inwardBundleMeasure_def] at hP
  have hm_w : Measurable (fun u : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ENNReal.ofReal ⟪u.2, inwardUnitNormal (interior Ω) u.1⟫_ℝ) :=
    ENNReal.measurable_ofReal.comp
      (measurable_inner_inwardUnitNormal (by decide) hΩ.isSmoothBoundedDomain_interior)
  rw [ae_withDensity_iff hm_w] at hP
  filter_upwards [hP, ae_restrict_mem
    (measurableSet_inwardSphereBundle (by decide) hΩ.isSmoothBoundedDomain_interior)] with u hu hmem
  exact hu (ENNReal.ofReal_pos.mpr (mem_inwardSphereBundle_iff.mp hmem).2.2).ne'

private lemma ae_eq_inwardSphereBundle_of_ae_eq_inwardBundleMeasure
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    {f g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hfg : f =ᵐ[inwardBundleMeasure (interior Ω)] g) :
    f =ᵐ[((surfaceMeasure (interior Ω)).prod (unitSphereMeasure 3)).restrict
        (inwardSphereBundle (interior Ω))] g :=
  ae_inwardSphereBundle_of_ae_inwardBundleMeasure hΩ (hfg.mono fun _ hu ↦ hu)

private lemma ae_inwardSphereBundle_closedChordLength_eq_chordLength_interior
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) :
    closedChordLength Ω
      =ᵐ[((surfaceMeasure (interior Ω)).prod (unitSphereMeasure 3)).restrict
          (inwardSphereBundle (interior Ω))]
      chordLength (interior Ω) :=
  ae_eq_inwardSphereBundle_of_ae_eq_inwardBundleMeasure hΩ
    (hΩ.ae_inwardBundleMeasure_closedChordLength_eq_chordLength_interior (by decide))

private lemma integrable_and_setIntegral_inwardSphereBundle_eq_hemisphere
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : IntegrableOn g (inwardSphereBundle (interior Ω))
      ((surfaceMeasure (interior Ω)).prod (unitSphereMeasure 3))) :
    Integrable
        (fun x ↦ ∫ σ in {σ | 0 < ⟪σ, inwardUnitNormal (interior Ω) x⟫_ℝ},
          g (x, σ) ∂unitSphereMeasure 3)
        (surfaceMeasure (interior Ω)) ∧
      ∫ u in inwardSphereBundle (interior Ω), g u
          ∂(surfaceMeasure (interior Ω)).prod (unitSphereMeasure 3) =
        ∫ x, (∫ σ in {σ | 0 < ⟪σ, inwardUnitNormal (interior Ω) x⟫_ℝ},
          g (x, σ) ∂unitSphereMeasure 3) ∂surfaceMeasure (interior Ω) := by
  have : IsFiniteMeasure (surfaceMeasure (interior Ω)) :=
    isFiniteMeasure_surfaceMeasure (by decide) hΩ.isSmoothBoundedDomain_interior
  have hm_U : MeasurableSet (inwardSphereBundle (interior Ω)) :=
    measurableSet_inwardSphereBundle (by decide) hΩ.isSmoothBoundedDomain_interior
  have hg_ind : Integrable ((inwardSphereBundle (interior Ω)).indicator g)
      ((surfaceMeasure (interior Ω)).prod (unitSphereMeasure 3)) :=
    (integrable_indicator_iff hm_U).mpr hg
  have hae_slice :
      (fun x ↦ ∫ σ, (inwardSphereBundle (interior Ω)).indicator g (x, σ) ∂unitSphereMeasure 3)
        =ᵐ[surfaceMeasure (interior Ω)]
      fun x ↦ ∫ σ in {σ | 0 < ⟪σ, inwardUnitNormal (interior Ω) x⟫_ℝ},
        g (x, σ) ∂unitSphereMeasure 3 := by
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    let Hx : Set (EuclideanSpace ℝ (Fin 3)) := {σ | 0 < ⟪σ, inwardUnitNormal (interior Ω) x⟫_ℝ}
    have hm_Hx : MeasurableSet Hx :=
      (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
    rw [← integral_indicator hm_Hx]
    refine integral_congr_ae ?_
    filter_upwards [ae_unitSphereMeasure_mem_sphere 3] with σ hσ
    by_cases hpos : σ ∈ Hx
    · have hmem : (x, σ) ∈ inwardSphereBundle (interior Ω) :=
        (mem_inwardSphereBundle_iff (u := (x, σ))).mpr ⟨hx, hσ, hpos⟩
      rw [indicator_of_mem hmem, indicator_of_mem hpos]
    · have hnot : (x, σ) ∉ inwardSphereBundle (interior Ω) :=
        fun hm ↦ hpos ((mem_inwardSphereBundle_iff (u := (x, σ))).mp hm).2.2
      rw [indicator_of_notMem hnot, indicator_of_notMem hpos]
  refine ⟨hg_ind.integral_prod_left.congr hae_slice, ?_⟩
  rw [← integral_indicator hm_U, integral_prod _ hg_ind]
  exact integral_congr_ae hae_slice

private lemma integrableOn_chordLength_sq_inwardSphereBundle
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) :
    IntegrableOn (fun u ↦ chordLength (interior Ω) u ^ 2)
      (inwardSphereBundle (interior Ω))
      ((surfaceMeasure (interior Ω)).prod (unitSphereMeasure 3)) := by
  have : IsFiniteMeasure (surfaceMeasure (interior Ω)) :=
    isFiniteMeasure_surfaceMeasure (by decide) hΩ.isSmoothBoundedDomain_interior
  have hm_U : MeasurableSet (inwardSphereBundle (interior Ω)) :=
    measurableSet_inwardSphereBundle (by decide) hΩ.isSmoothBoundedDomain_interior
  have hm_ch : Measurable (fun u ↦ chordLength (interior Ω) u ^ 2) :=
    (measurable_chordLength isOpen_interior hΩ.isSmoothBoundedDomain_interior.isBounded).pow_const 2
  refine Integrable.of_mem_Icc 0 (Metric.diam Ω ^ 2) hm_ch.aemeasurable ?_
  filter_upwards [ae_restrict_mem hm_U] with u hu
  have hu2 : ‖u.2‖ = 1 := by simpa using (mem_inwardSphereBundle_iff.mp hu).2.1
  exact ⟨sq_nonneg _, pow_le_pow_left₀ (chordLength_nonneg _ _)
    (chordLength_interior_le_diam hΩ (u := u) hu2) 2⟩

private lemma setIntegral_chordLength_sq_le_boundaryCoulombInteraction
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) :
    ∫ u in inwardSphereBundle (interior Ω), chordLength (interior Ω) u ^ 2
        ∂(surfaceMeasure (interior Ω)).prod (unitSphereMeasure 3) ≤
      2 * boundaryCoulombInteraction Ω := by
  obtain ⟨hint_hem, heq_hem⟩ := integrable_and_setIntegral_inwardSphereBundle_eq_hemisphere hΩ
    (integrableOn_chordLength_sq_inwardSphereBundle hΩ)
  rw [heq_hem, boundaryCoulombInteraction_def, ← integral_const_mul]
  exact integral_mono hint_hem ((integrable_newtonianPotential_surfaceMeasure hΩ).const_mul 2)
    fun x ↦ by linarith [half_setIntegral_hemisphere_chordLength_sq_le_newtonianPotential hΩ x]

/-- Quadratic boundary chord-moment upper bound in terms of `boundaryCoulombInteraction Ω`
(`D^∂(Ω)`) on any compact smooth-boundary domain `Ω ⊆ ℝ³`. -/
theorem setIntegral_closedChordLength_sq_le_boundaryCoulombInteraction
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) :
    ∫ u in inwardSphereBundle (interior Ω), closedChordLength Ω u ^ 2
        ∂(surfaceMeasure (interior Ω)).prod (unitSphereMeasure 3) ≤
      2 * boundaryCoulombInteraction Ω := by
  have hae_sq := (ae_inwardSphereBundle_closedChordLength_eq_chordLength_interior hΩ).mono
    fun u hu ↦ congrArg (· ^ 2) hu
  rw [integral_congr_ae hae_sq]
  exact setIntegral_chordLength_sq_le_boundaryCoulombInteraction hΩ

end CoulombChordMoments

/-! ### 4. Bulk and Boundary Isoperimetric-Type Inequalities and Round-Ball Rigidity in `ℝ³` -/

section MainInequalities

private lemma unitSphereMeasure_three_ball_pos {σ₀ : EuclideanSpace ℝ (Fin 3)}
    (hσ₀ : σ₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {r : ℝ} (hr : 0 < r) :
    0 < unitSphereMeasure 3 (Metric.ball σ₀ r) := by
  have heq : unitSphereMeasure 3 =
      surfaceMeasure (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    rw [unitSphereMeasure_def, surfaceMeasure_def, frontier_ball 0 one_ne_zero]
  rw [heq]
  exact surfaceMeasure_ball_pos (by decide) (isSmoothBoundedDomain_ball 0 one_pos)
    (by rwa [frontier_ball 0 one_ne_zero]) hr

private lemma exists_circumscribing_frontier_point
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) (hne : Ω.Nonempty) :
    ∃ z₀ ∈ interior Ω, ∃ x_max ∈ frontier (interior Ω),
      0 < ‖x_max - z₀‖ ∧ ∀ y ∈ Ω, ‖y - z₀‖ ≤ ‖x_max - z₀‖ := by
  obtain ⟨z₀, hz₀⟩ := hΩ.nonempty_interior_iff.mpr hne
  obtain ⟨x_max, hx_mem, hx_max⟩ :=
    hΩ.isCompact.exists_isMaxOn hne (continuous_id.sub continuous_const).norm.continuousOn
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hy₀_mem : z₀ + (r₀ / 2) • e₀ ∈ Ω :=
    interior_subset (hr₀_ball (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀_norm, mul_one,
        Real.norm_of_nonneg (half_pos hr₀_pos).le]
      exact half_lt_self hr₀_pos))
  have hR_pos : 0 < ‖x_max - z₀‖ := by
    have hle : ‖(z₀ + (r₀ / 2) • e₀) - z₀‖ ≤ ‖x_max - z₀‖ := isMaxOn_iff.mp hx_max _ hy₀_mem
    rw [add_sub_cancel_left, norm_smul, he₀_norm, mul_one,
      Real.norm_of_nonneg (half_pos hr₀_pos).le] at hle
    linarith
  have hx_not_int : x_max ∉ interior Ω := by
    intro hx_int
    obtain ⟨η, hη_pos, hη_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x_max hx_int
    let ε := η / (2 * ‖x_max - z₀‖)
    have hε_pos : 0 < ε := div_pos hη_pos (mul_pos two_pos hR_pos)
    let y₁ := x_max + ε • (x_max - z₀)
    have hy₁_mem : y₁ ∈ Ω := by
      refine interior_subset (hη_ball ?_)
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε_pos.le]
      have hmul : ε * ‖x_max - z₀‖ = η / 2 := by dsimp only [ε]; field_simp [hR_pos.ne']
      linarith
    have hy₁_le : ‖y₁ - z₀‖ ≤ ‖x_max - z₀‖ := isMaxOn_iff.mp hx_max y₁ hy₁_mem
    have hy₁_eq : y₁ - z₀ = (1 + ε) • (x_max - z₀) := by
      dsimp only [y₁]; rw [add_smul, one_smul]; abel
    rw [hy₁_eq, norm_smul, Real.norm_of_nonneg (by positivity)] at hy₁_le
    nlinarith
  have hx_fr : x_max ∈ frontier (interior Ω) := by
    rw [hΩ.frontier_interior, hΩ.frontier_eq_diff]
    exact ⟨hx_mem, hx_not_int⟩
  exact ⟨z₀, hz₀, x_max, hx_fr, hR_pos, fun y hy ↦ isMaxOn_iff.mp hx_max y hy⟩

private lemma volume_real_and_perimeter_pos_of_nonempty
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) (hne : Ω.Nonempty) :
    0 < volume.real Ω ∧ 0 < (TauCeti.perimeter volume ⊤ Ω).toReal := by
  obtain ⟨z₀, hz₀, x_max, hx_fr, -, -⟩ := exists_circumscribing_frontier_point hΩ hne
  have hvol_pos : 0 < volume.real Ω := by
    refine ENNReal.toReal_pos ?_ hΩ.isBounded.measure_lt_top.ne
    exact ((isOpen_interior.measure_pos volume ⟨z₀, hz₀⟩).trans_le
      (measure_mono interior_subset)).ne'
  have hper_pos : 0 < (TauCeti.perimeter volume ⊤ Ω).toReal := by
    rw [perimeter_eq_surfaceMeasure (by decide) hΩ]
    refine ENNReal.toReal_pos ?_
      (surfaceMeasure_lt_top (by decide) hΩ.isSmoothBoundedDomain_interior).ne
    exact ((surfaceMeasure_ball_pos (by decide) hΩ.isSmoothBoundedDomain_interior hx_fr one_pos)
      |>.trans_le (measure_mono (subset_univ _))).ne'
  exact ⟨hvol_pos, hper_pos⟩

private lemma exists_unit_orth_nonneg_inner
    (ν a : EuclideanSpace ℝ (Fin 3)) (hν : ‖ν‖ = 1) :
    ∃ w : EuclideanSpace ℝ (Fin 3), ‖w‖ = 1 ∧ ⟪w, ν⟫_ℝ = 0 ∧ 0 ≤ ⟪a, w⟫_ℝ := by
  have hν0 : ν ≠ 0 := fun h ↦ by rw [h, norm_zero] at hν; norm_num at hν
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := (ℝ ∙ ν)ᗮ
  have hdim : 0 < finrank ℝ K := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ν)
    rw [finrank_span_singleton hν0, finrank_euclideanSpace_fin] at hadd
    change 1 + finrank ℝ K = 3 at hadd
    omega
  have : Nontrivial K := Module.nontrivial_of_finrank_pos (R := ℝ) hdim
  obtain ⟨u, hu_ne⟩ := exists_ne (0 : K)
  have hu_coe_ne : (u : EuclideanSpace ℝ (Fin 3)) ≠ 0 := Subtype.coe_injective.ne hu_ne
  let w₁ : EuclideanSpace ℝ (Fin 3) :=
    ‖(u : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (u : EuclideanSpace ℝ (Fin 3))
  have hw₁_norm : ‖w₁‖ = 1 := norm_smul_inv_norm hu_coe_ne
  have hw₁_orth : ⟪w₁, ν⟫_ℝ = 0 := by
    rw [real_inner_smul_left,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.2, mul_zero]
  rcases le_total 0 ⟪a, w₁⟫_ℝ with hnn | hnp
  · exact ⟨w₁, hw₁_norm, hw₁_orth, hnn⟩
  · refine ⟨-w₁, by simp [hw₁_norm], by simp [hw₁_orth], ?_⟩
    rw [inner_neg_right]
    linarith

private lemma exists_inward_direction_exceeding_radius
    (ν₀ a : EuclideanSpace ℝ (Fin 3)) (hν₀ : ‖ν₀‖ = 1) (ha : 0 < ‖a‖) {K : ℝ} (hK : 0 < K) :
    ∃ σ₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      0 < ⟪σ₀, ν₀⟫_ℝ ∧ ‖a‖ < ‖a + K • σ₀‖ := by
  obtain ⟨w, hw_norm, hw_orth, hw_inner⟩ := exists_unit_orth_nonneg_inner ν₀ a hν₀
  let R := ‖a‖
  have hR_ne : R ≠ 0 := ha.ne'
  let t : ℝ := K / (4 * R)
  have ht_pos : 0 < t := div_pos hK (mul_pos (by norm_num) ha)
  let v₀ : EuclideanSpace ℝ (Fin 3) := w + t • ν₀
  have hv₀_sq : ‖v₀‖ ^ 2 = 1 + t ^ 2 := by
    rw [norm_add_sq_real, hw_norm, real_inner_smul_right, hw_orth, norm_smul, hν₀,
      Real.norm_of_nonneg ht_pos.le]
    ring
  have hv₀_ge_one : 1 ≤ ‖v₀‖ := by nlinarith [norm_nonneg v₀, sq_nonneg t]
  have hv₀_pos : 0 < ‖v₀‖ := zero_lt_one.trans_le hv₀_ge_one
  let σ₀ : EuclideanSpace ℝ (Fin 3) := ‖v₀‖⁻¹ • v₀
  have hσ₀_norm : ‖σ₀‖ = 1 := norm_smul_inv_norm (norm_ne_zero_iff.mp hv₀_pos.ne')
  refine ⟨σ₀, by simp [hσ₀_norm], ?_, ?_⟩
  · dsimp only [σ₀, v₀]
    rw [real_inner_smul_left, inner_add_left, hw_orth, zero_add, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hν₀, one_pow, mul_one]
    exact mul_pos (inv_pos.mpr hv₀_pos) ht_pos
  · have hcs := neg_le_of_abs_le (abs_real_inner_le_norm a ν₀)
    rw [hν₀, mul_one] at hcs
    have hlin_inner : -(K / 4) ≤ ⟪a, v₀⟫_ℝ := by
      dsimp only [v₀]
      rw [inner_add_right, real_inner_smul_right]
      have htr : t * R = K / 4 := by dsimp only [t]; field_simp [hR_ne]
      have haR : ‖a‖ = R := rfl
      nlinarith
    have hinv_le : ‖v₀‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv₀_ge_one
    have hinv_pos : 0 < ‖v₀‖⁻¹ := inv_pos.mpr hv₀_pos
    have hsq_gt : R ^ 2 < ‖a + K • σ₀‖ ^ 2 := by
      rw [norm_add_sq_real, show ‖a‖ = R from rfl, real_inner_smul_right,
        norm_smul, hσ₀_norm, mul_one, Real.norm_of_nonneg hK.le, real_inner_smul_right]
      have h2 : -(K / 4) ≤ ‖v₀‖⁻¹ * ⟪a, v₀⟫_ℝ := by
        calc -(K / 4) ≤ -(K / 4) * ‖v₀‖⁻¹ := by nlinarith
          _ = ‖v₀‖⁻¹ * -(K / 4) := by ring
          _ ≤ ‖v₀‖⁻¹ * ⟪a, v₀⟫_ℝ := mul_le_mul_of_nonneg_left hlin_inner hinv_pos.le
      nlinarith [sq_pos_of_pos hK]
    by_contra! hle
    linarith [pow_le_pow_left₀ (norm_nonneg _) hle 2]

private lemma exists_mem_of_measure_ne_zero_of_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : μ s ≠ 0) {P : α → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∃ x ∈ s, P x := by
  by_contra! h
  exact hs (measure_mono_null (fun x hx ↦ h x hx) (ae_iff.mp hP))

private lemma measure_inter_pos_of_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A F : Set α} (hA : 0 < μ A) (hF : ∀ᵐ x ∂μ, x ∈ F) :
    0 < μ (A ∩ F) := by
  have h0 : μ (A \ F) = 0 := measure_mono_null (fun _ hx ↦ hx.2) (ae_iff.mp hF)
  have hsub : A ⊆ (A ∩ F) ∪ (A \ F) := fun x hx ↦
    (em (x ∈ F)).elim (fun hxF ↦ Or.inl ⟨hx, hxF⟩) (fun hxF ↦ Or.inr ⟨hx, hxF⟩)
  have hle : μ A ≤ μ (A ∩ F) + μ (A \ F) := (measure_mono hsub).trans (measure_union_le _ _)
  rw [h0, add_zero] at hle
  exact hA.trans_le hle

private lemma not_ae_inwardBundleMeasure_chordLength_eq_const
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) (hne : Ω.Nonempty)
    {K : ℝ} (hK : 0 < K) :
    ¬ (chordLength (interior Ω) =ᵐ[inwardBundleMeasure (interior Ω)] fun _ ↦ K) := by
  intro hae
  have hae_U := ae_eq_inwardSphereBundle_of_ae_eq_inwardBundleMeasure hΩ hae
  obtain ⟨z₀, -, x_max, hx_fr, hR_pos, hmax⟩ := exists_circumscribing_frontier_point hΩ hne
  let R := ‖x_max - z₀‖
  let ν₀ := inwardUnitNormal (interior Ω) x_max
  have hν₀ : ‖ν₀‖ = 1 := norm_inwardUnitNormal (by decide) hΩ.isSmoothBoundedDomain_interior hx_fr
  obtain ⟨σ₀, hσ₀_sph, hσ₀_inner, hfar_sub⟩ :=
    exists_inward_direction_exceeding_radius ν₀ (x_max - z₀) hν₀ hR_pos hK
  have hσ₀_norm : ‖σ₀‖ = 1 := by simpa using hσ₀_sph
  have hfar_at : R < ‖(x_max + K • σ₀) - z₀‖ := by
    rwa [show (x_max + K • σ₀) - z₀ = (x_max - z₀) + K • σ₀ by abel]
  let ε_far := ‖(x_max + K • σ₀) - z₀‖ - R
  have hε_far_pos : 0 < ε_far := sub_pos.mpr hfar_at
  let δ₁ := ε_far / (2 * (1 + K))
  have hδ₁_pos : 0 < δ₁ := div_pos hε_far_pos (by positivity)
  have hcont_ν := continuousOn_inwardUnitNormal (by decide) hΩ.isSmoothBoundedDomain_interior
    x_max hx_fr
  rw [Metric.continuousWithinAt_iff] at hcont_ν
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hcont_ν (⟪σ₀, ν₀⟫_ℝ / 3) (by linarith)
  let δ := min δ₁ (min δ₂ (⟪σ₀, ν₀⟫_ℝ / 3))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min hδ₂_pos (by linarith))
  let S₁ := Metric.ball x_max δ ∩ frontier (interior Ω)
  let S₂ := Metric.ball σ₀ δ ∩ Metric.sphere 0 1
  have hS_sub_U : S₁ ×ˢ S₂ ⊆ inwardSphereBundle (interior Ω) := by
    rintro ⟨x, σ⟩ ⟨⟨hx_ball, hx_f⟩, ⟨hσ_ball, hσ_s⟩⟩
    refine (mem_inwardSphereBundle_iff (u := (x, σ))).mpr ⟨hx_f, hσ_s, ?_⟩
    have hx_dist : dist x x_max < δ₂ :=
      (hx_ball : dist x x_max < δ).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hν_close : ‖inwardUnitNormal (interior Ω) x - ν₀‖ < ⟪σ₀, ν₀⟫_ℝ / 3 := by
      simpa [dist_eq_norm, ν₀] using hδ₂ hx_f hx_dist
    have hσ_close : ‖σ - σ₀‖ < ⟪σ₀, ν₀⟫_ℝ / 3 := by
      simpa [dist_eq_norm] using
        (hσ_ball : dist σ σ₀ < δ).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hsplit_in :
        ⟪σ, inwardUnitNormal (interior Ω) x⟫_ℝ =
          ⟪σ₀, ν₀⟫_ℝ + ⟪σ - σ₀, inwardUnitNormal (interior Ω) x⟫_ℝ +
            ⟪σ₀, inwardUnitNormal (interior Ω) x - ν₀⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right]; ring
    have he1 : -‖σ - σ₀‖ ≤ ⟪σ - σ₀, inwardUnitNormal (interior Ω) x⟫_ℝ := by
      have h := neg_le_of_abs_le (abs_real_inner_le_norm (σ - σ₀)
        (inwardUnitNormal (interior Ω) x))
      rwa [norm_inwardUnitNormal (by decide) hΩ.isSmoothBoundedDomain_interior hx_f, mul_one] at h
    have he2 : -‖inwardUnitNormal (interior Ω) x - ν₀‖ ≤
        ⟪σ₀, inwardUnitNormal (interior Ω) x - ν₀⟫_ℝ := by
      have h := neg_le_of_abs_le (abs_real_inner_le_norm σ₀
        (inwardUnitNormal (interior Ω) x - ν₀))
      rwa [hσ₀_norm, one_mul] at h
    linarith
  have hS_meas : MeasurableSet (S₁ ×ˢ S₂) :=
    (measurableSet_ball.inter isClosed_frontier.measurableSet).prod
      (measurableSet_ball.inter isClosed_sphere.measurableSet)
  have hS_pos :
      0 < (((surfaceMeasure (interior Ω)).prod (unitSphereMeasure 3)).restrict
        (inwardSphereBundle (interior Ω))) (S₁ ×ˢ S₂) := by
    rw [Measure.restrict_apply hS_meas, inter_eq_self_of_subset_left hS_sub_U, Measure.prod_prod]
    exact ENNReal.mul_pos
      (measure_inter_pos_of_ae
        (surfaceMeasure_ball_pos (by decide) hΩ.isSmoothBoundedDomain_interior hx_fr hδ_pos)
        (ae_surfaceMeasure_frontier (interior Ω))).ne'
      (measure_inter_pos_of_ae (unitSphereMeasure_three_ball_pos hσ₀_sph hδ_pos)
        (ae_unitSphereMeasure_mem_sphere 3)).ne'
  obtain ⟨u, ⟨⟨hu1_ball, hu1_fr⟩, ⟨hu2_ball, -⟩⟩, huK⟩ :=
    exists_mem_of_measure_ne_zero_of_ae hS_pos.ne' hae_U
  have hu1_Ω : u.1 ∈ Ω := by
    rw [hΩ.frontier_interior] at hu1_fr
    exact hΩ.frontier_subset hu1_fr
  have hK_le_cl : K ≤ closedChordLength Ω u := by
    calc K = chordLength (interior Ω) u := huK.symm
      _ ≤ closedChordLength (closure (interior Ω)) u :=
          chordLength_le_closedChordLength_closure hΩ.isSmoothBoundedDomain_interior.isBounded u
      _ = closedChordLength Ω u := by rw [hΩ.closure_interior]
  have hle_R : ‖(u.1 + K • u.2) - z₀‖ ≤ R :=
    hmax _ (mem_of_le_closedChordLength hΩ.isClosed hΩ.isBounded hu1_Ω hK.le hK_le_cl)
  have hd1 : ‖x_max - u.1‖ < δ₁ := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact (hu1_ball : dist u.1 x_max < δ).trans_le (min_le_left _ _)
  have hd2 : ‖σ₀ - u.2‖ < δ₁ := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact (hu2_ball : dist u.2 σ₀ < δ).trans_le (min_le_left _ _)
  have hdiff : ‖((x_max + K • σ₀) - z₀) - ((u.1 + K • u.2) - z₀)‖ < ε_far := by
    have heq : ((x_max + K • σ₀) - z₀) - ((u.1 + K • u.2) - z₀) =
        (x_max - u.1) + K • (σ₀ - u.2) := by rw [smul_sub]; abel
    rw [heq]
    have htri := norm_add_le (x_max - u.1) (K • (σ₀ - u.2))
    rw [norm_smul, Real.norm_of_nonneg hK.le] at htri
    have h1K : (1 + K) * δ₁ = ε_far / 2 := by
      dsimp only [δ₁]
      field_simp [(by positivity : 1 + K ≠ 0)]
    nlinarith
  have hrev := norm_sub_norm_le ((x_max + K • σ₀) - z₀) ((u.1 + K • u.2) - z₀)
  dsimp only [ε_far] at hdiff
  linarith

/-- Strict bulk isoperimetric-type Coulomb inequality on any nonempty compact smooth-boundary domain
`Ω ⊆ ℝ³`:
`(volume.real Ω) ^ 3 < (3 / (16 * π)) * (perimeter volume ⊤ Ω).toReal ^ 2 * coulombEnergyReal Ω`. -/
theorem volume_real_pow_three_lt_mul_perimeter_sq_coulombEnergyReal
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) (hne : Ω.Nonempty) :
    (volume.real Ω) ^ 3 <
      3 / (16 * Real.pi) * (TauCeti.perimeter volume ⊤ Ω).toReal ^ 2 * coulombEnergyReal Ω := by
  have : IsFiniteMeasure (surfaceMeasure (interior Ω)) :=
    isFiniteMeasure_surfaceMeasure (by decide) hΩ.isSmoothBoundedDomain_interior
  have : IsFiniteMeasure (inwardBundleMeasure (interior Ω)) :=
    isFiniteMeasure_inwardBundleMeasure (by decide) hΩ.isSmoothBoundedDomain_interior
  obtain ⟨hV_pos, hP_pos⟩ := volume_real_and_perimeter_pos_of_nonempty hΩ hne
  let V := volume.real Ω
  let P := (TauCeti.perimeter volume ⊤ Ω).toReal
  have hP_ne : P ≠ 0 := hP_pos.ne'
  let K := 4 * V / P
  have hK_pos : 0 < K := div_pos (by positivity) hP_pos
  let μ := inwardBundleMeasure (interior Ω)
  let ℓ := closedChordLength Ω
  have hμ_univ : μ.real Set.univ = Real.pi * P := by
    have h1 := integral_inwardBundleMeasure_fst_three hΩ.isSmoothBoundedDomain_interior
      (integrable_const (1 : ℝ))
    simp only [integral_const, smul_eq_mul, mul_one] at h1
    rw [h1, measureReal_def, ← perimeter_eq_surfaceMeasure (by decide) hΩ]
  have hℓ_int : Integrable ℓ μ := by
    obtain ⟨-, hint1, -⟩ :=
      hΩ.santalo_integral_rpow_closedChordLength (by decide) (by norm_num : (-1 : ℝ) < 0)
    exact hint1.congr (Eventually.of_forall fun u ↦ by simp [ℓ])
  have hℓ3_int : Integrable (fun u ↦ ℓ u ^ 3) μ := by
    obtain ⟨-, hint3, -⟩ :=
      hΩ.santalo_integral_rpow_closedChordLength (by decide) (by norm_num : (-1 : ℝ) < 2)
    exact hint3.congr (Eventually.of_forall fun u ↦ by
      dsimp only [ℓ]
      rw [show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast])
  have hℓ_mean : ∫ u, ℓ u ∂μ = 4 * Real.pi * V :=
    (santalo_volume_closedChordLength_three hΩ).symm
  let φ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun u ↦ (ℓ u - K) ^ 2 * (ℓ u + 2 * K)
  have hφ_eq : ∀ u, φ u = ℓ u ^ 3 - K ^ 3 - 3 * K ^ 2 * (ℓ u - K) := fun u ↦ by ring
  have hφ_int : Integrable φ μ := by
    refine (((hℓ3_int.sub (integrable_const (K ^ 3))).sub
      ((hℓ_int.sub (integrable_const K)).const_mul (3 * K ^ 2)))).congr ?_
    exact Eventually.of_forall fun u ↦ (hφ_eq u).symm
  have hφ_nn : ∀ u, 0 ≤ φ u := fun u ↦
    mul_nonneg (sq_nonneg _) (by linarith [closedChordLength_nonneg Ω u])
  have hφ_int_val : ∫ u, φ u ∂μ = (∫ u, ℓ u ^ 3 ∂μ) - Real.pi * P * K ^ 3 := by
    simp_rw [hφ_eq]
    rw [integral_sub (f := fun u ↦ ℓ u ^ 3 - K ^ 3) (g := fun u ↦ 3 * K ^ 2 * (ℓ u - K))
        (hℓ3_int.sub (integrable_const (K ^ 3)))
        ((hℓ_int.sub (integrable_const K)).const_mul (3 * K ^ 2)),
      integral_sub (f := fun u ↦ ℓ u ^ 3) (g := fun _ ↦ K ^ 3)
        hℓ3_int (integrable_const (K ^ 3)),
      integral_const, smul_eq_mul, hμ_univ,
      integral_const_mul,
      integral_sub (f := ℓ) (g := fun _ ↦ K) hℓ_int (integrable_const K),
      hℓ_mean, integral_const, smul_eq_mul, hμ_univ]
    have hPK : P * K = 4 * V := by dsimp only [K]; field_simp [hP_ne]
    calc (∫ u, ℓ u ^ 3 ∂μ) - Real.pi * P * K ^ 3 -
          3 * K ^ 2 * (4 * Real.pi * V - Real.pi * P * K)
        = (∫ u, ℓ u ^ 3 ∂μ) - Real.pi * P * K ^ 3 -
          3 * K ^ 2 * (4 * Real.pi * V - Real.pi * (P * K)) := by ring
      _ = (∫ u, ℓ u ^ 3 ∂μ) - Real.pi * P * K ^ 3 := by rw [hPK]; ring
  have hφ_pos : 0 < ∫ u, φ u ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg hφ_nn) fun h0 ↦ ?_
    have hae0 : φ =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hφ_nn hφ_int).mp h0.symm
    have hae_K : chordLength (interior Ω) =ᵐ[μ] fun _ ↦ K := by
      filter_upwards
        [hae0, hΩ.ae_inwardBundleMeasure_closedChordLength_eq_chordLength_interior (by decide)]
        with u hu0 hu_eq
      have hpos2 : 0 < ℓ u + 2 * K := by linarith [closedChordLength_nonneg Ω u]
      have hsq0 : (ℓ u - K) ^ 2 = 0 :=
        (mul_eq_zero.mp (hu0 : (ℓ u - K) ^ 2 * (ℓ u + 2 * K) = 0)).resolve_right hpos2.ne'
      exact hu_eq.symm.trans (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    exact not_ae_inwardBundleMeasure_chordLength_eq_const hΩ hne hK_pos hae_K
  have h12 : ∫ u, ℓ u ^ 3 ∂μ ≤ 12 * coulombEnergyReal Ω :=
    integral_closedChordLength_pow_three_le_coulombEnergyReal hΩ
  have hstrict : Real.pi * P * K ^ 3 < 12 * coulombEnergyReal Ω := by linarith
  have hPK3 : (Real.pi * P * K ^ 3) * (P ^ 2 / (64 * Real.pi)) = V ^ 3 := by
    dsimp only [K]
    field_simp [hP_ne, Real.pi_ne_zero]
    ring
  have hmul := mul_lt_mul_of_pos_right hstrict (by positivity : 0 < P ^ 2 / (64 * Real.pi))
  rw [hPK3] at hmul
  calc V ^ 3 < 12 * coulombEnergyReal Ω * (P ^ 2 / (64 * Real.pi)) := hmul
    _ = 3 / (16 * Real.pi) * P ^ 2 * coulombEnergyReal Ω := by
        field_simp [Real.pi_ne_zero]; ring

private lemma quadratic_inwardSphereBundle_identity
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) (hne : Ω.Nonempty) :
    let V := volume.real Ω
    let P := (TauCeti.perimeter volume ⊤ Ω).toReal
    let R := 3 * V / P
    (24 * Real.pi * V ^ 2 / P) +
        ∫ u in inwardSphereBundle (interior Ω),
          (chordLength (interior Ω) u - 2 * R * ⟪u.2, inwardUnitNormal (interior Ω) u.1⟫_ℝ) ^ 2
          ∂(surfaceMeasure (interior Ω)).prod (unitSphereMeasure 3) =
      ∫ u in inwardSphereBundle (interior Ω), chordLength (interior Ω) u ^ 2
        ∂(surfaceMeasure (interior Ω)).prod (unitSphereMeasure 3) := by
  intro V P R
  have : IsFiniteMeasure (surfaceMeasure (interior Ω)) :=
    isFiniteMeasure_surfaceMeasure (by decide) hΩ.isSmoothBoundedDomain_interior
  obtain ⟨-, hP_pos⟩ := volume_real_and_perimeter_pos_of_nonempty hΩ hne
  have hP_ne : P ≠ 0 := hP_pos.ne'
  let U := inwardSphereBundle (interior Ω)
  let νp := (surfaceMeasure (interior Ω)).prod (unitSphereMeasure 3)
  let ℓ := chordLength (interior Ω)
  let c : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun u ↦ ⟪u.2, inwardUnitNormal (interior Ω) u.1⟫_ℝ
  have hm_U : MeasurableSet U :=
    measurableSet_inwardSphereBundle (by decide) hΩ.isSmoothBoundedDomain_interior
  have hm_ℓ : Measurable ℓ :=
    measurable_chordLength isOpen_interior hΩ.isSmoothBoundedDomain_interior.isBounded
  have hm_c : Measurable c :=
    measurable_inner_inwardUnitNormal (by decide) hΩ.isSmoothBoundedDomain_interior
  have hint_ℓ2 : IntegrableOn (fun u ↦ ℓ u ^ 2) U νp :=
    integrableOn_chordLength_sq_inwardSphereBundle hΩ
  have hint_cℓ : IntegrableOn (fun u ↦ c u * ℓ u) U νp := by
    refine Integrable.of_mem_Icc 0 (Metric.diam Ω) (hm_c.mul hm_ℓ).aemeasurable ?_
    filter_upwards [ae_restrict_mem hm_U] with u hu
    rw [mem_inwardSphereBundle_iff] at hu
    have hu2 : ‖u.2‖ = 1 := by simpa using hu.2.1
    have hc_le : c u ≤ 1 := by
      have hcs := real_inner_le_norm u.2 (inwardUnitNormal (interior Ω) u.1)
      rwa [hu2, one_mul,
        norm_inwardUnitNormal (by decide) hΩ.isSmoothBoundedDomain_interior hu.1] at hcs
    exact ⟨mul_nonneg hu.2.2.le (chordLength_nonneg _ _),
      (mul_le_of_le_one_left (chordLength_nonneg _ _) hc_le).trans
        (chordLength_interior_le_diam hΩ (u := u) hu2)⟩
  have hint_c2 : IntegrableOn (fun u ↦ c u ^ 2) U νp := by
    refine Integrable.of_mem_Icc 0 1 (hm_c.pow_const 2).aemeasurable ?_
    filter_upwards [ae_restrict_mem hm_U] with u hu
    rw [mem_inwardSphereBundle_iff] at hu
    have hu2 : ‖u.2‖ = 1 := by simpa using hu.2.1
    have hcs := real_inner_le_norm u.2 (inwardUnitNormal (interior Ω) u.1)
    rw [hu2, one_mul,
      norm_inwardUnitNormal (by decide) hΩ.isSmoothBoundedDomain_interior hu.1] at hcs
    exact ⟨sq_nonneg _, by nlinarith [hu.2.2]⟩
  have hcℓ_val : ∫ u in U, c u * ℓ u ∂νp = 4 * Real.pi * V := by
    have h1 := integral_inwardBundleMeasure (by decide) hΩ.isSmoothBoundedDomain_interior ℓ
    simp_rw [smul_eq_mul] at h1
    rw [← h1, santalo_volume_eq_integral_chordLength_three hΩ.isSmoothBoundedDomain_interior,
      hΩ.volume_real_interior_eq (by decide)]
  have hc2_val : ∫ u in U, c u ^ 2 ∂νp = 2 * Real.pi / 3 * P := by
    have h1 := setIntegral_inwardSphereBundle_mul_inner_sq_three hΩ.isSmoothBoundedDomain_interior
      (integrable_const (1 : ℝ))
    simp only [one_mul, integral_const, smul_eq_mul, mul_one] at h1
    rw [h1, measureReal_def, ← perimeter_eq_surfaceMeasure (by decide) hΩ]
  have hexp : ∀ u, (ℓ u - 2 * R * c u) ^ 2 =
      (ℓ u ^ 2 - 4 * R * (c u * ℓ u)) + 4 * R ^ 2 * c u ^ 2 := fun u ↦ by ring
  change (24 * Real.pi * V ^ 2 / P) + ∫ u in U, (ℓ u - 2 * R * c u) ^ 2 ∂νp =
    ∫ u in U, ℓ u ^ 2 ∂νp
  simp_rw [hexp]
  rw [integral_add (f := fun u ↦ ℓ u ^ 2 - 4 * R * (c u * ℓ u)) (g := fun u ↦ 4 * R ^ 2 * c u ^ 2)
      (Integrable.sub hint_ℓ2 (hint_cℓ.const_mul (4 * R))) (hint_c2.const_mul (4 * R ^ 2)),
    integral_sub (f := fun u ↦ ℓ u ^ 2) (g := fun u ↦ 4 * R * (c u * ℓ u))
      hint_ℓ2 (hint_cℓ.const_mul (4 * R)),
    integral_const_mul, integral_const_mul, hcℓ_val, hc2_val]
  dsimp only [R]
  field_simp [hP_ne]
  ring

/-- Boundary isoperimetric-type Coulomb inequality on any compact smooth-boundary domain `Ω ⊆ ℝ³`:
`(volume.real Ω) ^ 2 ≤ (1 / (12 * π)) * (perimeter volume ⊤ Ω).toReal *
  boundaryCoulombInteraction Ω`. -/
theorem volume_real_sq_le_mul_perimeter_boundaryCoulombInteraction
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) :
    (volume.real Ω) ^ 2 ≤
      1 / (12 * Real.pi) * (TauCeti.perimeter volume ⊤ Ω).toReal *
        boundaryCoulombInteraction Ω := by
  by_cases hne : Ω.Nonempty
  · obtain ⟨-, hP_pos⟩ := volume_real_and_perimeter_pos_of_nonempty hΩ hne
    have hid := quadratic_inwardSphereBundle_identity hΩ hne
    have hsq_nn : 0 ≤ ∫ u in inwardSphereBundle (interior Ω),
        (chordLength (interior Ω) u -
          2 * (3 * volume.real Ω / (TauCeti.perimeter volume ⊤ Ω).toReal) *
            ⟪u.2, inwardUnitNormal (interior Ω) u.1⟫_ℝ) ^ 2
        ∂(surfaceMeasure (interior Ω)).prod (unitSphereMeasure 3) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hub := setIntegral_chordLength_sq_le_boundaryCoulombInteraction hΩ
    have hle : 24 * Real.pi * (volume.real Ω) ^ 2 / (TauCeti.perimeter volume ⊤ Ω).toReal ≤
        2 * boundaryCoulombInteraction Ω := by linarith
    have hfac_pos : 0 < (TauCeti.perimeter volume ⊤ Ω).toReal / (24 * Real.pi) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hle hfac_pos.le
    have hlhs :
        (24 * Real.pi * (volume.real Ω) ^ 2 / (TauCeti.perimeter volume ⊤ Ω).toReal) *
          ((TauCeti.perimeter volume ⊤ Ω).toReal / (24 * Real.pi)) = (volume.real Ω) ^ 2 := by
      field_simp [hP_pos.ne', Real.pi_ne_zero]
    rw [hlhs] at hmul
    calc (volume.real Ω) ^ 2
        ≤ 2 * boundaryCoulombInteraction Ω *
            ((TauCeti.perimeter volume ⊤ Ω).toReal / (24 * Real.pi)) := hmul
      _ = 1 / (12 * Real.pi) * (TauCeti.perimeter volume ⊤ Ω).toReal *
            boundaryCoulombInteraction Ω := by
          field_simp [Real.pi_ne_zero]; ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma eq_closedBall_of_frontier_hemisphere_rigidity
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀_fr : x₀ ∈ frontier (interior Ω))
    {R : ℝ} (hR_pos : 0 < R)
    (hae_chord : ∀ᵐ σ ∂(unitSphereMeasure 3).restrict
      {σ | 0 < ⟪σ, inwardUnitNormal (interior Ω) x₀⟫_ℝ},
      chordLength (interior Ω) (x₀, σ) = 2 * R * ⟪σ, inwardUnitNormal (interior Ω) x₀⟫_ℝ)
    (hpot_eq : 2 * newtonianPotential Ω x₀ =
      ∫ σ in {σ | 0 < ⟪σ, inwardUnitNormal (interior Ω) x₀⟫_ℝ},
        chordLength (interior Ω) (x₀, σ) ^ 2 ∂unitSphereMeasure 3) :
    Ω = Metric.closedBall (x₀ + R • inwardUnitNormal (interior Ω) x₀) R := by
  let ν₀ := inwardUnitNormal (interior Ω) x₀
  have hν₀ : ‖ν₀‖ = 1 :=
    norm_inwardUnitNormal (by decide) hΩ.isSmoothBoundedDomain_interior hx₀_fr
  let c₀ := x₀ + R • ν₀
  have hx₀_norm : ‖x₀ - c₀‖ = R := by
    dsimp only [c₀]
    rw [sub_add_cancel_left, norm_neg, norm_smul, hν₀, mul_one, Real.norm_of_nonneg hR_pos.le]
  have hx₀_sph : x₀ ∈ Metric.sphere c₀ R := by simpa [mem_sphere, dist_eq_norm] using hx₀_norm
  let H₀ : Set (EuclideanSpace ℝ (Fin 3)) := {σ | 0 < ⟪σ, ν₀⟫_ℝ}
  have hball_sub_Ω : Metric.ball c₀ R ⊆ Ω := by
    intro y hy
    have hyx₀ : y ≠ x₀ := fun heqy ↦ by
      rw [heqy, mem_ball, dist_eq_norm, hx₀_norm] at hy
      exact lt_irrefl R hy
    let r := ‖y - x₀‖
    have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hyx₀)
    let σ_y := r⁻¹ • (y - x₀)
    have hσy_norm : ‖σ_y‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr hyx₀)
    have hσy_sph : σ_y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by simp [hσy_norm]
    have hy_eq : x₀ + r • σ_y = y := by
      dsimp only [σ_y]
      rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, add_sub_cancel]
    have hr_lt : r < 2 * R * ⟪σ_y, ν₀⟫_ℝ := by
      have hy_norm : ‖y - c₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hy
      have hsq_lt : ‖y - c₀‖ ^ 2 < R ^ 2 :=
        sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hR_pos])
      have hsub_eq : y - c₀ = -(R • ν₀) + r • σ_y := by
        rw [← hy_eq]; dsimp only [c₀]; abel
      rw [hsub_eq, norm_add_sq_real, norm_neg, norm_smul, hν₀, mul_one,
        Real.norm_of_nonneg hR_pos.le, real_inner_smul_right, inner_neg_left,
        real_inner_smul_left, norm_smul, hσy_norm, mul_one,
        Real.norm_of_nonneg hr_pos.le, real_inner_comm σ_y ν₀] at hsq_lt
      nlinarith
    rw [← hΩ.isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    let W : Set (EuclideanSpace ℝ (Fin 3)) :=
      {σ | r < 2 * R * ⟪σ, ν₀⟫_ℝ} ∩ Metric.ball σ_y (ε / r)
    have hW_open : IsOpen W :=
      (isOpen_lt continuous_const
        (continuous_const.mul (continuous_id.inner continuous_const))).inter isOpen_ball
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hW_open σ_y
      ⟨hr_lt, mem_ball_self (div_pos hε hr_pos)⟩
    have hball_H₀ : Metric.ball σ_y δ ⊆ H₀ := fun σ hσ ↦ by
      have hlt : r < 2 * R * ⟪σ, ν₀⟫_ℝ := (hδ_sub hσ).1
      change 0 < ⟪σ, ν₀⟫_ℝ
      nlinarith
    have hpos_cap : 0 < ((unitSphereMeasure 3).restrict H₀) (Metric.ball σ_y δ) := by
      rw [Measure.restrict_apply measurableSet_ball, inter_eq_self_of_subset_left hball_H₀]
      exact unitSphereMeasure_three_ball_pos hσy_sph hδ_pos
    obtain ⟨σ, hσ_ball, hσ_eq⟩ := exists_mem_of_measure_ne_zero_of_ae hpos_cap.ne' hae_chord
    obtain ⟨hr_lt_σ, hσ_dist⟩ := hδ_sub hσ_ball
    have hmem_int : x₀ + r • σ ∈ interior Ω :=
      mem_domain_of_lt_chordLength hΩ.isSmoothBoundedDomain_interior.isBounded hr_pos
        (hr_lt_σ.trans_eq hσ_eq.symm)
    refine ⟨x₀ + r • σ, interior_subset hmem_int, ?_⟩
    rw [← hy_eq, dist_eq_norm,
      show (x₀ + r • σ_y) - (x₀ + r • σ) = r • (σ_y - σ) by rw [smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg hr_pos.le, norm_sub_rev, mul_comm]
    exact (lt_div_iff₀ hr_pos).mp (by simpa [mem_ball, dist_eq_norm] using hσ_dist)
  have hball_sub_int : Metric.ball c₀ R ⊆ interior Ω := interior_maximal hball_sub_Ω isOpen_ball
  have hpot_x₀ : newtonianPotential Ω x₀ = 4 * Real.pi / 3 * R ^ 2 := by
    have hcongr_sq : ∀ᵐ σ ∂(unitSphereMeasure 3).restrict H₀,
        chordLength (interior Ω) (x₀, σ) ^ 2 = 4 * R ^ 2 * ⟪σ, ν₀⟫_ℝ ^ 2 := by
      filter_upwards [hae_chord] with σ hσ
      rw [hσ]; ring
    have h2 := hpot_eq
    rw [integral_congr_ae hcongr_sq, integral_const_mul,
      setIntegral_hemisphere_inner_sq_three hν₀] at h2
    linarith
  have hpot_ball_x₀ : newtonianPotential (Metric.closedBall c₀ R) x₀ =
      4 * Real.pi / 3 * R ^ 2 := by
    rw [newtonianPotential_closedBall_of_ge hR_pos.le (by rw [hx₀_norm]), hx₀_norm]
    field_simp [hR_pos.ne']
  let W_ext := interior Ω \ Metric.closedBall c₀ R
  have hW_open : IsOpen W_ext := isOpen_interior.sdiff isClosed_closedBall
  have hW_int_eq : (interior Ω ∩ Metric.closedBall c₀ R : Set _) =ᵐ[volume]
      Metric.closedBall c₀ R := by
    have hsub1 : (interior Ω ∩ Metric.closedBall c₀ R : Set _) ≤ᵐ[volume] Metric.closedBall c₀ R :=
      Eventually.of_forall inter_subset_right
    have hsub2 :
        (Metric.closedBall c₀ R : Set _) ≤ᵐ[volume] interior Ω ∩ Metric.closedBall c₀ R := by
      filter_upwards [closedBall_ae_eq_ball_fin_three c₀ R] with x hx hmem
      exact ⟨hball_sub_int (hx.mp hmem), hmem⟩
    exact hsub1.antisymm hsub2
  have hm_Ω : NullMeasurableSet Ω volume := hΩ.isClosed.measurableSet.nullMeasurableSet
  have hk_int : IntegrableOn (fun y ↦ ‖x₀ - y‖⁻¹) (interior Ω) volume :=
    (integrableOn_inv_norm_sub_of_volume_ne_top hm_Ω hΩ.isBounded.measure_lt_top.ne x₀).mono_set
      interior_subset
  have hpot_split : newtonianPotential Ω x₀ =
      newtonianPotential (Metric.closedBall c₀ R) x₀ + ∫ y in W_ext, ‖x₀ - y‖⁻¹ := by
    rw [← newtonianPotential_congr_ae (hΩ.ae_interior_eq (by decide)) x₀,
      newtonianPotential_def, ← inter_union_sdiff (interior Ω) (Metric.closedBall c₀ R),
      setIntegral_union disjoint_inf_sdiff
        (isOpen_interior.measurableSet.diff isClosed_closedBall.measurableSet)
        (hk_int.mono_set inter_subset_left) (hk_int.mono_set sdiff_subset),
      setIntegral_congr_set hW_int_eq, ← newtonianPotential_def]
  have hae_W0 : ∀ᵐ y ∂volume.restrict W_ext, ‖x₀ - y‖⁻¹ = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ inv_nonneg.mpr (norm_nonneg _))
      (hk_int.mono_set sdiff_subset)).mp (by linarith)
  have hW_empty : W_ext = ∅ := by
    by_contra hne_W
    obtain ⟨y₁, hy₁⟩ := Set.nonempty_iff_ne_empty.mpr hne_W
    have hpos_W : 0 < (volume.restrict W_ext) W_ext := by
      rw [Measure.restrict_apply_self]
      exact hW_open.measure_pos volume ⟨y₁, hy₁⟩
    obtain ⟨y₂, hy₂_mem, hy₂_inv0⟩ := exists_mem_of_measure_ne_zero_of_ae hpos_W.ne' hae_W0
    have hy₂_eq : x₀ = y₂ := sub_eq_zero.mp (norm_eq_zero.mp (inv_eq_zero.mp hy₂_inv0))
    exact hy₂_mem.2 (hy₂_eq ▸ sphere_subset_closedBall hx₀_sph)
  refine Subset.antisymm ?_ ?_
  · calc Ω = closure (interior Ω) := hΩ.closure_interior.symm
      _ ⊆ closure (Metric.closedBall c₀ R) := closure_mono (Set.sdiff_eq_empty.mp hW_empty)
      _ = Metric.closedBall c₀ R := isClosed_closedBall.closure_eq
  · calc Metric.closedBall c₀ R = closure (Metric.ball c₀ R) := (closure_ball c₀ hR_pos.ne').symm
      _ ⊆ closure (interior Ω) := closure_mono hball_sub_int
      _ = Ω := hΩ.closure_interior

private lemma ae_hemisphere_chordLength_eq_of_integral_sq_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀_fr : x₀ ∈ frontier (interior Ω))
    {R : ℝ} (hR_pos : 0 < R)
    (h0 : ∫ σ in {σ | 0 < ⟪σ, inwardUnitNormal (interior Ω) x₀⟫_ℝ},
      (chordLength (interior Ω) (x₀, σ) -
        2 * R * ⟪σ, inwardUnitNormal (interior Ω) x₀⟫_ℝ) ^ 2 ∂unitSphereMeasure 3 = 0) :
    ∀ᵐ σ ∂(unitSphereMeasure 3).restrict {σ | 0 < ⟪σ, inwardUnitNormal (interior Ω) x₀⟫_ℝ},
      chordLength (interior Ω) (x₀, σ) = 2 * R * ⟪σ, inwardUnitNormal (interior Ω) x₀⟫_ℝ := by
  let ν₀ : EuclideanSpace ℝ (Fin 3) := inwardUnitNormal (interior Ω) x₀
  have hν₀ : ‖ν₀‖ = 1 :=
    norm_inwardUnitNormal (by decide) hΩ.isSmoothBoundedDomain_interior hx₀_fr
  have hm1 : Measurable (fun σ : EuclideanSpace ℝ (Fin 3) ↦ chordLength (interior Ω) (x₀, σ)) :=
    (measurable_chordLength isOpen_interior hΩ.isSmoothBoundedDomain_interior.isBounded).comp
      (measurable_const.prodMk measurable_id)
  have hm2 : Measurable (fun σ : EuclideanSpace ℝ (Fin 3) ↦ 2 * R * ⟪σ, ν₀⟫_ℝ) :=
    (continuous_const.mul
      (continuous_id.inner (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 3) ↦ ν₀)))
      |>.measurable
  have hint : IntegrableOn
      (fun σ : EuclideanSpace ℝ (Fin 3) ↦
        (chordLength (interior Ω) (x₀, σ) - 2 * R * ⟪σ, ν₀⟫_ℝ) ^ 2)
      {σ | 0 < ⟪σ, ν₀⟫_ℝ} (unitSphereMeasure 3) := by
    refine (Integrable.of_mem_Icc 0 ((Metric.diam Ω + 2 * R) ^ 2)
      ((hm1.sub hm2).pow_const 2).aemeasurable ?_).integrableOn
    filter_upwards [ae_unitSphereMeasure_norm_eq_one 3] with σ hσ
    have hℓ_le := chordLength_interior_le_diam hΩ (u := (x₀, σ)) hσ
    have hcs := abs_real_inner_le_norm σ ν₀
    rw [hσ, hν₀, mul_one] at hcs
    have habs : |chordLength (interior Ω) (x₀, σ) - 2 * R * ⟪σ, ν₀⟫_ℝ| ≤ Metric.diam Ω + 2 * R :=
      abs_le.mpr ⟨by nlinarith [chordLength_nonneg (interior Ω) (x₀, σ), abs_le.mp hcs,
          Metric.diam_nonneg (s := Ω)],
        by nlinarith [abs_le.mp hcs]⟩
    exact ⟨sq_nonneg _, sq_le_sq.mpr (by
      rwa [abs_of_nonneg (by positivity : 0 ≤ Metric.diam Ω + 2 * R)])⟩
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp h0
  filter_upwards [hae0] with σ hσ0
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hσ0)

/-- Equality characterization in the boundary Coulomb isoperimetric-type inequality on nonempty
compact smooth-boundary domains `Ω ⊆ ℝ³`: equality holds if and only if `Ω` is a closed Euclidean
ball of positive radius. -/
theorem volume_real_sq_eq_mul_perimeter_boundaryCoulombInteraction_iff
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) (hne : Ω.Nonempty) :
    (volume.real Ω) ^ 2 =
        1 / (12 * Real.pi) * (TauCeti.perimeter volume ⊤ Ω).toReal *
          boundaryCoulombInteraction Ω ↔
      ∃ (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ), 0 < R ∧ Ω = Metric.closedBall c R := by
  constructor
  · intro heq
    have : IsFiniteMeasure (surfaceMeasure (interior Ω)) :=
      isFiniteMeasure_surfaceMeasure (by decide) hΩ.isSmoothBoundedDomain_interior
    obtain ⟨hV_pos, hP_pos⟩ := volume_real_and_perimeter_pos_of_nonempty hΩ hne
    let V := volume.real Ω
    let P := (TauCeti.perimeter volume ⊤ Ω).toReal
    have hP_ne : P ≠ 0 := hP_pos.ne'
    let R := 3 * V / P
    have hR_pos : 0 < R := div_pos (by positivity) hP_pos
    have hid := quadratic_inwardSphereBundle_identity hΩ hne
    have hub := setIntegral_chordLength_sq_le_boundaryCoulombInteraction hΩ
    have hsq_nn : 0 ≤ ∫ u in inwardSphereBundle (interior Ω),
        (chordLength (interior Ω) u -
          2 * R * ⟪u.2, inwardUnitNormal (interior Ω) u.1⟫_ℝ) ^ 2
        ∂(surfaceMeasure (interior Ω)).prod (unitSphereMeasure 3) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h24 : 24 * Real.pi * V ^ 2 / P = 2 * boundaryCoulombInteraction Ω := by
      have heq' : V ^ 2 = 1 / (12 * Real.pi) * P * boundaryCoulombInteraction Ω := heq
      rw [div_eq_iff hP_ne, heq']
      field_simp [Real.pi_ne_zero]; ring
    have hsq_zero : ∫ u in inwardSphereBundle (interior Ω),
        (chordLength (interior Ω) u -
          2 * R * ⟪u.2, inwardUnitNormal (interior Ω) u.1⟫_ℝ) ^ 2
        ∂(surfaceMeasure (interior Ω)).prod (unitSphereMeasure 3) = 0 := by linarith
    have hub_eq : ∫ u in inwardSphereBundle (interior Ω), chordLength (interior Ω) u ^ 2
        ∂(surfaceMeasure (interior Ω)).prod (unitSphereMeasure 3) =
        2 * boundaryCoulombInteraction Ω := by linarith
    have hm_U : MeasurableSet (inwardSphereBundle (interior Ω)) :=
      measurableSet_inwardSphereBundle (by decide) hΩ.isSmoothBoundedDomain_interior
    let g_err : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ := fun u ↦
      (chordLength (interior Ω) u - 2 * R * ⟪u.2, inwardUnitNormal (interior Ω) u.1⟫_ℝ) ^ 2
    have hg_err_int : IntegrableOn g_err (inwardSphereBundle (interior Ω))
        ((surfaceMeasure (interior Ω)).prod (unitSphereMeasure 3)) := by
      have hm_g : Measurable g_err :=
        ((measurable_chordLength isOpen_interior hΩ.isSmoothBoundedDomain_interior.isBounded).sub
          ((measurable_inner_inwardUnitNormal (by decide)
            hΩ.isSmoothBoundedDomain_interior).const_mul (2 * R))).pow_const 2
      refine Integrable.of_mem_Icc 0 ((Metric.diam Ω + 2 * R) ^ 2) hm_g.aemeasurable ?_
      filter_upwards [ae_restrict_mem hm_U] with u hu
      rw [mem_inwardSphereBundle_iff] at hu
      have hu2 : ‖u.2‖ = 1 := by simpa using hu.2.1
      have hℓ_le := chordLength_interior_le_diam hΩ (u := u) hu2
      have hc_le : ⟪u.2, inwardUnitNormal (interior Ω) u.1⟫_ℝ ≤ 1 := by
        have hcs := real_inner_le_norm u.2 (inwardUnitNormal (interior Ω) u.1)
        rwa [hu2, one_mul,
          norm_inwardUnitNormal (by decide) hΩ.isSmoothBoundedDomain_interior hu.1] at hcs
      have habs : |chordLength (interior Ω) u -
          2 * R * ⟪u.2, inwardUnitNormal (interior Ω) u.1⟫_ℝ| ≤ Metric.diam Ω + 2 * R :=
        abs_le.mpr ⟨by nlinarith [chordLength_nonneg (interior Ω) u, Metric.diam_nonneg (s := Ω)],
          by nlinarith [hu.2.2]⟩
      exact ⟨sq_nonneg _, sq_le_sq.mpr (by
        rwa [abs_of_nonneg (by positivity : 0 ≤ Metric.diam Ω + 2 * R)])⟩
    obtain ⟨hA_int, hA_eq⟩ :=
      integrable_and_setIntegral_inwardSphereBundle_eq_hemisphere hΩ hg_err_int
    have hA_ae : (fun x ↦ ∫ σ in {σ | 0 < ⟪σ, inwardUnitNormal (interior Ω) x⟫_ℝ},
        g_err (x, σ) ∂unitSphereMeasure 3) =ᵐ[surfaceMeasure (interior Ω)] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hA_int).mp
        (hA_eq.symm.trans hsq_zero)
    obtain ⟨hint_hem_sq, heq_hem_sq⟩ :=
      integrable_and_setIntegral_inwardSphereBundle_eq_hemisphere hΩ
        (integrableOn_chordLength_sq_inwardSphereBundle hΩ)
    let B : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
      2 * newtonianPotential Ω x -
        ∫ σ in {σ | 0 < ⟪σ, inwardUnitNormal (interior Ω) x⟫_ℝ},
          chordLength (interior Ω) (x, σ) ^ 2 ∂unitSphereMeasure 3
    have hB_nn : ∀ x, 0 ≤ B x := fun x ↦ by
      dsimp only [B]
      linarith [half_setIntegral_hemisphere_chordLength_sq_le_newtonianPotential hΩ x]
    have hB_int : Integrable B (surfaceMeasure (interior Ω)) :=
      ((integrable_newtonianPotential_surfaceMeasure hΩ).const_mul 2).sub hint_hem_sq
    have hB_zero_int : ∫ x, B x ∂surfaceMeasure (interior Ω) = 0 := by
      rw [integral_sub ((integrable_newtonianPotential_surfaceMeasure hΩ).const_mul 2) hint_hem_sq,
        integral_const_mul, ← boundaryCoulombInteraction_def, ← heq_hem_sq, hub_eq, sub_self]
    have hB_ae : B =ᵐ[surfaceMeasure (interior Ω)] 0 :=
      (integral_eq_zero_iff_of_nonneg hB_nn hB_int).mp hB_zero_int
    have hsurf_ne : surfaceMeasure (interior Ω) ≠ 0 := fun h0 ↦ by
      have hP0 : P = 0 := by
        dsimp only [P]
        rw [perimeter_eq_surfaceMeasure (by decide) hΩ, h0]; simp
      exact hP_ne hP0
    have : NeZero (surfaceMeasure (interior Ω)) := ⟨hsurf_ne⟩
    obtain ⟨x₀, hx₀_fr, hA_x₀, hB_x₀⟩ :=
      ((ae_surfaceMeasure_frontier (interior Ω)).and (hA_ae.and hB_ae)).exists
    exact ⟨x₀ + R • inwardUnitNormal (interior Ω) x₀, R, hR_pos,
      eq_closedBall_of_frontier_hemisphere_rigidity hΩ hx₀_fr hR_pos
        (ae_hemisphere_chordLength_eq_of_integral_sq_eq_zero hΩ hx₀_fr hR_pos hA_x₀)
        (sub_eq_zero.mp hB_x₀)⟩
  · rintro ⟨c, R, hR_pos, hΩ_eq⟩
    rw [hΩ_eq]
    have hvol : volume.real (Metric.closedBall c R) = 4 / 3 * Real.pi * R ^ 3 := by
      rw [measureReal_def,
        measure_congr (closedBall_ae_eq_ball_fin_three c R),
        volume_ball_fin_three_of_nonneg c hR_pos.le,
        ENNReal.toReal_ofReal (by positivity)]
      ring
    have hper : (TauCeti.perimeter volume ⊤ (Metric.closedBall c R)).toReal =
        4 * Real.pi * R ^ 2 := by
      rw [perimeter_closedBall_fin_three c hR_pos.le, ENNReal.toReal_ofReal (by positivity)]
    rw [hvol, hper, boundaryCoulombInteraction_closedBall c hR_pos.le]
    field_simp [Real.pi_ne_zero]
    ring

end MainInequalities

end Papers.arxiv_2401_04822
